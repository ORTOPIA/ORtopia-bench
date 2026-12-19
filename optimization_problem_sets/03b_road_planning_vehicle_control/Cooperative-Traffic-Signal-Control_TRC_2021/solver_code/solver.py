"""P364: explicit, finite-storage traffic MDP and cooperative tabular Q learning.

Original SUMO city maps are unavailable. This executable defines the completed
mesoscopic environment, not an alleged reconstruction of observed city traffic.
No finite learning run is certified as a globally optimal policy.
"""
import json, math, random, hashlib, heapq, time
from collections import deque
from pathlib import Path
import numpy as np
from selected_model_check import check_actions, check_state, check_terminal


def canonical_hash(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()


class Network:
    def __init__(self, case):
        self.case=case; self.net=case['completed_network']; self.edges=self.net['edges']
        self.n=len(self.net['coordinates']); self.m=len(self.edges)
        self.groups=case['agent_configuration']['agent_regions']; self.A=len(self.groups)
        self.region=[0]*self.n
        for g in self.groups:
            for v in g['intersections']: self.region[v]=g['agent_id']
        self.ins=[[] for _ in range(self.n)]; self.outs=[[] for _ in range(self.n)]
        self.eid={}
        for e,z in enumerate(self.edges):
            self.ins[z['to']].append(e); self.outs[z['from']].append(e)
            self.eid[z['from'],z['to']]=e
        self.capacity=[z['storage_vehicles'] for z in self.edges]
        self.travel=[z['free_flow_seconds'] for z in self.edges]
        self.speed=[z['speed_limit_m_s'] for z in self.edges]
        self.area=[z['length_m']*z['lanes'] for z in self.edges]
        self.phase=[z['phase_at_destination'] for z in self.edges]
        self.centroids=[]
        for g in self.groups:
            xy=[self.net['coordinates'][v] for v in g['intersections']]
            self.centroids.append([sum(p[k] for p in xy)/len(xy) for k in (0,1)])
        self.dist=[[math.dist(a,b) for b in self.centroids] for a in self.centroids]
        k=case['agent_configuration']['k_nearest_neighbors']
        self.neighbors=[sorted([j for j in range(self.A) if i!=j],key=lambda j:(self.dist[i][j],j))[:k] for i in range(self.A)]
        self.paths={}
        for origin in range(self.n):
            dist={origin:0.}; prev={}; heap=[(0.,origin)]
            while heap:
                cost,v=heapq.heappop(heap)
                if cost>dist[v]+1e-9: continue
                for e in self.outs[v]:
                    w=self.edges[e]['to']; nc=cost+self.edges[e]['length_m']
                    if nc<dist.get(w,math.inf)-1e-9:
                        dist[w]=nc;prev[w]=(v,e);heapq.heappush(heap,(nc,w))
            for dest in range(self.n):
                if dest==origin: continue
                route=[];v=dest
                while v!=origin:
                    v,e=prev[v];route.append(e)
                self.paths[origin,dest]=tuple(route[::-1])
        self.cp=case['control_parameters'];self.duration=case['traffic_flow']['simulation_duration']
        self.interval=self.cp['control_interval'];assert self.duration%self.interval==0
        if self.cp['num_preset_phases']!=4 or any(type(v) is not int or v<=0 for v in self.travel+self.capacity): raise ValueError('Selected model requires four phases and positive integer travel/storage')
        if any(type(e['lanes']) is not int or e['lanes']<=0 or e['length_m']<=0 for e in self.edges): raise ValueError('Invalid link capacity/length')
        if sorted(v for g in self.groups for v in g['intersections'])!=list(range(self.n)): raise ValueError('Agent regions must partition nodes')

    def demand(self, seed):
        rng=np.random.default_rng(seed); T=self.duration
        multipliers=np.array(self.case['traffic_flow']['origin_rate_multipliers'])
        # Each origin's within-episode average stays exactly at its specified rate.
        t=np.arange(T)[:,None]; phases=np.arange(self.n)[None,:]*.27
        profile=1+.23*np.sin(2*np.pi*t/T+phases)+.13*np.sin(4*np.pi*t/T+.6)
        profile/=profile.mean(axis=0)
        rates=self.case['traffic_flow']['entry_rate_per_lane_per_second']*multipliers[None,:]*profile
        counts=rng.poisson(rates);events=[[] for _ in range(T)]
        for t0,o in zip(*np.nonzero(counts)):
            for _ in range(int(counts[t0,o])):
                d=int(rng.integers(self.n-1));d+=d>=o
                events[int(t0)].append(self.paths[int(o),d])
        return events


class Environment:
    def __init__(self,N,seed):
        self.N=N;self.events=N.demand(seed);self.t=0
        self.active_transit={};self.finished=set();self.full_constraint_checks=0;self.last_releases=[]
        self.q=[deque() for _ in range(N.m)];self.backlog=[deque() for _ in range(N.m)]
        self.moving=[0]*N.m;self.occ=[0]*N.m
        self.arrivals=[[] for _ in range(N.duration+max(N.travel)+2)]
        self.route=[];self.pos=[];self.birth=[];self.wait=[];self.qenter=[]
        self.generated=0;self.completed=0;self.completed_wait=0.;self.completed_travel=0.
        self.phase=[v%4 for v in range(N.n)];self.age=[0]*N.n;self.started=[0]*N.n
        self.until=[-1]*N.n;self.pending=[0]*N.n;self.desired=self.phase.copy()
        self.mode=[0]*N.A;self.last_action=[0]*N.A
        self.green_records=[];self.clearance_records=[]
        self.wait_integral=0;self.external_wait_integral=0;self.max_backlog=0
        self.max_storage_violation=0;self.max_conservation_error=0;self.spillback=0
        self.moves=0;self.sampled_queues=[];self.generated_digest=canonical_hash(self.events)

    def snapshot(self):
        N=self.N;qn=[sum(len(self.q[e]) for e in N.ins[v]) for v in range(N.n)]
        regionq=[sum(qn[v] for v in g['intersections']) for g in N.groups]
        def level(q):return 0 if q<=5 else 1 if q<=10 else 2
        local=[];flow=[]
        for i,g in enumerate(N.groups):
            rank=sorted(g['intersections'],key=lambda v:(-qn[v],v))
            local.append((level(regionq[i]),rank[0],level(qn[rank[0]]),rank[1],level(qn[rank[1]]),self.last_action[i]))
            # Density is vehicles / (length * lanes); average speed includes stopped cars.
            f=0.
            for v in g['intersections']:
                es=N.ins[v];space=sum(N.area[e] for e in es)
                f+=sum(self.moving[e]*N.speed[e] for e in es)/space
            flow.append(f/len(g['intersections']))
        joint=[tuple(x for j in [i]+N.neighbors[i] for x in local[j]) for i in range(N.A)]
        return joint,regionq,flow

    def choose_modes(self,actions):
        N=self.N;check_actions(actions,N.A);self.mode=list(actions);self.last_action=list(actions)
        for v in range(N.n):
            if actions[N.region[v]]==0:
                e=max(N.ins[v],key=lambda e:(self.occ[e]/N.area[e],-e))
                self.desired[v]=N.phase[e]

    def transition(self,v,target,reason):
        N=self.N; t=self.t
        if target==self.phase[v] or not 0<=target<4: raise ValueError('Switch must choose a different legal phase')
        self.green_records.append([v,self.started[v],t,self.phase[v],reason])
        assert N.cp['phase_min_duration']<=t-self.started[v]<=N.cp['phase_max_duration']
        self.pending[v]=target
        self.until[v]=t+N.cp['yellow_duration']+N.cp['all_red_duration']
        self.clearance_records.append([v,t,self.until[v],N.cp['yellow_duration'],N.cp['all_red_duration']])

    def step(self):
        N=self.N;t=self.t;self.last_releases=[]
        for route in self.events[t]:
            vid=self.generated;self.generated+=1
            self.route.append(route);self.pos.append(0);self.birth.append(t);self.wait.append(0.);self.qenter.append(t)
            self.backlog[route[0]].append(vid)
        for e in range(N.m):
            while self.backlog[e] and self.occ[e]<N.capacity[e]:
                vid=self.backlog[e].popleft();self.wait[vid]+=t-self.birth[vid]
                self.occ[e]+=1;self.moving[e]+=1;self.arrivals[t+N.travel[e]].append((e,vid));self.active_transit[vid]=(e,t+N.travel[e])
        for e,vid in self.arrivals[t]:
            if self.active_transit.pop(vid,None)!=(e,t):raise ValueError('Transit travel-time recurrence')
            self.moving[e]-=1;self.q[e].append(vid);self.qenter[vid]=t
        for v in range(N.n):
            if self.until[v]>=0:
                if t<self.until[v]:continue
                self.phase[v]=self.pending[v];self.age[v]=0;self.started[v]=t;self.until[v]=-1
            current=self.phase[v];age=t-self.started[v];target=current;reason=''
            if age>=N.cp['phase_max_duration']:
                candidates=[e for e in N.ins[v] if N.phase[e]!=current]
                e=max(candidates,key=lambda e:(self.occ[e]/N.area[e],-e))
                target=N.phase[e];reason='maximum_green'
            elif age>=N.cp['phase_min_duration']:
                if self.mode[N.region[v]]==1 and age>=self.N.case['completed_periodic_green_seconds']:
                    target=(current+1)%4;reason='periodic'
                elif self.mode[N.region[v]]==0 and self.desired[v]!=current:
                    target=self.desired[v];reason='pheromone'
            if target!=current:self.transition(v,target,reason)
        # Deterministically rotate node processing order; no vehicle can traverse two links in one second.
        for v in [(t+j)%N.n for j in range(N.n)]:
            if self.until[v]>=0:continue
            for e in N.ins[v]:
                if N.phase[e]!=self.phase[v] or t%2:continue
                # 1 vehicle / 2 seconds / lane; finite downstream storage causes spillback.
                for _ in range(N.edges[e]['lanes']):
                    if not self.q[e]:break
                    vid=self.q[e][0];p=self.pos[vid]+1;route=self.route[vid]
                    if p<len(route) and self.occ[route[p]]>=N.capacity[route[p]]:
                        self.spillback+=1;break
                    self.last_releases.append((e,vid))
                    self.q[e].popleft();self.occ[e]-=1;self.wait[vid]+=t-self.qenter[vid];self.moves+=1
                    if p==len(route):
                        if vid in self.finished or self.pos[vid]!=len(route)-1:raise ValueError('Duplicate/premature completed vehicle')
                        self.finished.add(vid)
                        self.completed+=1;self.completed_wait+=self.wait[vid];self.completed_travel+=t-self.birth[vid]
                    else:
                        e2=route[p];self.pos[vid]=p;self.occ[e2]+=1;self.moving[e2]+=1
                        self.arrivals[t+N.travel[e2]].append((e2,vid));self.active_transit[vid]=(e2,t+N.travel[e2])
        nw=sum(len(q) for q in self.q);external=sum(len(q) for q in self.backlog)
        self.wait_integral+=nw;self.external_wait_integral+=external;self.max_backlog=max(self.max_backlog,external)
        # Independent cardinality accounting includes generated-but-unadmitted vehicles.
        active=sum(len(q) for q in self.q)+sum(self.moving)
        self.max_conservation_error=max(self.max_conservation_error,abs(self.generated-self.completed-active-external))
        self.max_storage_violation=max(self.max_storage_violation,max(self.occ[e]-N.capacity[e] for e in range(N.m)))
        assert all(self.occ[e]==len(self.q[e])+self.moving[e] for e in range(N.m))
        check_state(self)
        self.t+=1

    def metrics(self, trace):
        N=self.N;T=N.duration//N.interval
        full=check_terminal(self)
        if self.t!=N.duration or len(self.sampled_queues)!=T or len(trace)!=T:raise ValueError('Incomplete evaluation trajectory')
        sample_sum=sum(sum(q) for q in self.sampled_queues)
        result={'objective_average_queue_per_agent':sample_sum/(N.A*T),
                'sampled_queue_sum':sample_sum,'objective_denominator':N.A*T,
                'generated_vehicles':self.generated,'completed_vehicles':self.completed,
                'remaining_on_network':sum(self.occ),'remaining_at_origins':sum(map(len,self.backlog)),
                'maximum_external_queue':self.max_backlog,'spillback_attempts':self.spillback,
                'network_wait_vehicle_seconds':self.wait_integral,'external_wait_vehicle_seconds':self.external_wait_integral,
                'all_demand_accumulated_wait_seconds_per_generated_vehicle':(self.wait_integral+self.external_wait_integral)/max(1,self.generated),
                'mean_wait_completed_vehicles_seconds':self.completed_wait/max(1,self.completed),
                'mean_travel_completed_vehicles_seconds':self.completed_travel/max(1,self.completed),
                'demand_sha256':self.generated_digest,'control_steps':T,
                'validation':{**full,'conservation_max_error':self.max_conservation_error,'maximum_storage_violation':self.max_storage_violation,
                              'completed_green_min_seconds':min((r[2]-r[1] for r in self.green_records),default=None),
                              'completed_green_max_seconds':max((r[2]-r[1] for r in self.green_records),default=None),
                              'clearance_duration_violations':sum(r[2]-r[1]!=r[3]+r[4] for r in self.clearance_records),
                              'objective_recomputed_from_queue_trace':sample_sum/(N.A*len(self.sampled_queues)),
                              'queue_nonnegative':all(q>=0 for qs in self.sampled_queues for q in qs)},
                'queue_trace_by_agent':self.sampled_queues,'action_trace':trace}
        assert result['validation']['conservation_max_error']==0 and result['validation']['maximum_storage_violation']==0
        return result


def episode(N,Q,seed,policy_seed,sign,training,params,forced_actions=None,baseline=None):
    env=Environment(N,seed);rng=random.Random(policy_seed);trace=[];update_checks=[]
    joint,queues,oldflow=env.snapshot();prev=[0]*N.A
    for step in range(N.duration//N.interval):
        if time.monotonic() >= params.get('_deadline',math.inf):
            raise TimeoutError('Shared input solve budget reached')
        keys=[joint[i]+(sum(prev[j] for j in N.neighbors[i]),) for i in range(N.A)]
        if forced_actions is not None: actions=list(forced_actions[step])
        elif baseline is not None: actions=[baseline]*N.A
        else:
            actions=[]
            for i in range(N.A):
                vals=Q[i].get(keys[i],[0.,0.]);delta=max(-60,min(60,sign*params['beta']*(vals[1]-vals[0])))
                prob1=1/(1+math.exp(-delta));actions.append(int(rng.random()<prob1))
        trace.append(actions);env.choose_modes(actions)
        for _ in range(N.interval):env.step()
        nextjoint,queues,flow=env.snapshot();env.sampled_queues.append(queues)
        local=[1 if a>b+1e-12 else -1 if a<b-1e-12 else 0 for a,b in zip(flow,oldflow)]
        rewards=[local[i]+sum(local[j]/N.dist[i][j] for j in N.neighbors[i]) for i in range(N.A)]
        if training:
            for i in range(N.A):
                nextkey=nextjoint[i]+(sum(actions[j] for j in N.neighbors[i]),)
                vals=Q[i].setdefault(keys[i],[0.,0.]);old=vals[actions[i]]
                target=rewards[i]+(0 if step==N.duration//N.interval-1 else params['gamma']*max(Q[i].get(nextkey,[0.,0.])))
                vals[actions[i]]=old+params['alpha']*(target-old)
                residual=abs(vals[actions[i]]-((1-params['alpha'])*old+params['alpha']*target))
                if not math.isfinite(vals[actions[i]]) or residual>1e-9:raise ValueError('Every-step Q update equation')
                if step<3:update_checks.append({'agent':i,'step':step,'old':old,'reward':rewards[i],'target':target,'new':vals[actions[i]],'formula_residual':abs(vals[actions[i]]-((1-params['alpha'])*old+params['alpha']*target))})
        joint=nextjoint;oldflow=flow;prev=actions
    out=env.metrics(trace);out['seed']=seed;out['policy_seed']=policy_seed;out['q_update_checks']=update_checks
    return out


def summarize(episodes):
    values=[e['objective_average_queue_per_agent'] for e in episodes]
    return {'status':'feasible_simulated_policy','objective':sum(values)/len(values),'objective_unit':'queued vehicles per agent per control observation',
            'episode_objectives':values,'sample_standard_deviation':float(np.std(values,ddof=1)) if len(values)>1 else None,
            'reported_optimal':False,'bound':None,'gap':None,'episodes':episodes}


def solve(data, time_limit=3600):
    """All scenarios share one input-file wall-clock budget; retain every scenario."""
    settings=dict(data['completed_learning']); results=[]
    if not math.isfinite(time_limit) or time_limit<=0:raise ValueError('Positive finite solve budget required')
    input_started=time.monotonic();input_deadline=input_started+min(3600.,time_limit)
    for c,case in enumerate(data['experimental_scenarios']):
        started=time.monotonic();allocated=max(0.,input_deadline-started)/(len(data['experimental_scenarios'])-c);params=dict(settings);params['_deadline']=min(input_deadline,started+allocated)
        observed_episode_seconds=[];training_budget_limited=False
        N=Network(case);Q=[{} for _ in range(N.A)];curve=[];episodes=[];timed_out=False
        if 'policy_layout' in case:
            import signal_policy_grid
            Q=signal_policy_grid.tables(N)
        seeds=[params['seed']+c*100000+50000+j for j in range(params['evaluation_episodes'])]
        try:
            for k in range(params['training_episodes']):
                if observed_episode_seconds and params['_deadline']-time.monotonic() <= max(observed_episode_seconds)*(2*params['evaluation_episodes']+1)*1.25:
                    training_budget_limited=True;break
                episode_started=time.monotonic()
                seed=params['seed']+c*100000+k
                e=episode(N,Q,seed,seed+700000,1,True,params)
                observed_episode_seconds.append(time.monotonic()-episode_started)
                curve.append({'episode':k+1,'queue_objective':e['objective_average_queue_per_agent'],
                              'conservation_error':e['validation']['conservation_max_error'],
                              'storage_violation':e['validation']['maximum_storage_violation'],
                              'q_update_checks':e['q_update_checks']})
            for seed in seeds:
                e=episode(N,Q,seed,seed+700000,1,False,params)
                replay=episode(N,Q,seed,seed+700000,1,False,params,forced_actions=e['action_trace'])
                keys=['generated_vehicles','completed_vehicles','remaining_on_network',
                      'remaining_at_origins','sampled_queue_sum','network_wait_vehicle_seconds',
                      'external_wait_vehicle_seconds']
                e['validation']['same_code_action_replay_exact_match']=all(e[k]==replay[k] for k in keys)
                assert e['validation']['same_code_action_replay_exact_match']
                episodes.append(e)
        except TimeoutError:
            timed_out=True
        policy=[{'agent':i,'values':[{'state_and_neighbor_action_count':list(key),'q':val}
                 for key,val in sorted(q.items())]} for i,q in enumerate(Q)]
        if 'policy_layout' in case:policy=[table.export(i) for i,table in enumerate(Q)]
        policy_document={'policy':policy,'policy_sign':1,'beta':params['beta'],'alpha':params['alpha'],'gamma':params['gamma']}
        result=summarize(episodes) if episodes else {'status':'time_limit_without_policy_evaluation',
                         'objective':None,'episodes':[],'reported_optimal':False,'bound':None,'gap':None}
        result.update(name=case['name'],status=('time_limit_feasible_policy' if timed_out else 'feasible_policy_evaluated')
                      if episodes else 'time_limit_without_policy_evaluation',
                      training_curve=curve,policy=policy_document,
                      policy_sha256=canonical_hash(policy_document),
                      allocated_scenario_seconds=allocated,shared_input_time_limit_seconds=min(3600.,time_limit),elapsed_seconds=time.monotonic()-started,training_episodes_requested=params['training_episodes'],training_episodes_completed=len(curve),training_budget_limited=training_budget_limited,
                      primary_sign=1,evaluation_complete=len(episodes)==params['evaluation_episodes'])
        results.append(result)
        result['validation']={'passed':bool(episodes) and result['evaluation_complete'] and all(e['validation']['passed'] for e in episodes), 'complete_for_selected_tex':bool(episodes) and result['evaluation_complete'], 'evaluation_episodes_checked':len(episodes), 'all_recorded_training_episodes_checked':len(curve)}
        print(json.dumps({'scenario':case['name'],'status':result['status'],'objective':result['objective'],
                          'episodes':len(episodes)},ensure_ascii=False),flush=True)
    return {'status':'completed' if all(x['evaluation_complete'] for x in results) else 'time_limit',
            'scenarios':results,'validation':{'passed':bool(results) and len(results)==len(data['experimental_scenarios']) and all(r['validation']['passed'] for r in results),'complete_for_selected_tex':bool(results) and all(r['validation']['passed'] for r in results),'scenarios_checked':len(results)},'reported_optimal':False,'bound':None,'gap':None,
            'algorithm':'cooperative tabular Q-learning and positive Boltzmann sampling; not Gurobi',
            'objective_scope':'Actual empirical mean over the recorded evaluation episodes; no expected-optimum claim',
            'time_limit_seconds':min(3600.,time_limit),'runtime_seconds':time.monotonic()-input_started}


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--instance',required=True);ap.add_argument('--output',required=True);args=ap.parse_args()
    answer=solve(json.loads(Path(args.instance).read_text(encoding='utf-8-sig')))
    Path(args.output).write_text(json.dumps(answer,ensure_ascii=False,indent=2),encoding='utf-8')
