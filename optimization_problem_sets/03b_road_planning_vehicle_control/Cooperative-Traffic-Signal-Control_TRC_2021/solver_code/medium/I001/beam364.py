"""P0364 traffic. Joint fixed-seed policy beam over all test episodes.
At each repeated state intersect allowed intervals of the single softmax
probability shared by all occurrences. A final fresh replay uses only the
resulting policy, never a forced action trace.
"""
from pathlib import Path
from collections import deque
from fractions import Fraction
import itertools,random,time,math,json,heapq,sys
from traffic364 import Compact,store

class Sim(Compact):
    def __init__(self,N,seed,intern):
        self.N=N;self.events=N.demand(seed);self.intern=intern
        assert N.interval==10 and all(e['lanes']==1 for e in N.edges)
        self.order=[[(t+v)%N.n for v in range(N.n)]for t in range(N.duration)]
        rng=random.Random(seed+700000)
        self.uniform=[[rng.random()for _ in range(N.A)]for _ in range(N.duration//N.interval)]
        self.admissible=list(itertools.product((0,1),repeat=N.A))
    def start(self):
        N=self.N;empty=((),)*N.m
        return (empty,empty,((),)*max(N.travel),tuple(i%4 for i in range(N.n)),(0,)*N.n,(-1,)*N.n,(0,)*N.n,(0,)*N.A)
    def transition(self,x,k,a):
        N=self.N;t0=k*10;q,back,pending,phase,started,until,nxt,prev=x
        q=[deque(r) for r in q];back=[deque(r)for r in back];pending=[list(r)for r in pending]
        phase=list(phase);started=list(started);until=list(until);nxt=list(nxt)
        occ=list(map(len,q));capacity=N.capacity;V=range(N.n);E=range(N.m)
        for y in pending:
            for rt in y:occ[rt[0]]+=1
        choose=lambda it:max(it,key=lambda e:(occ[e]/N.area[e],-e))
        desired=[N.phase[choose(ii)]for ii in N.ins]
        cp=N.cp
        for t in range(t0,t0+10):
            for rt in self.events[t]:back[rt[0]].append(rt)
            for e in E:
                while back[e]and occ[e]<capacity[e]:
                    if N.travel[e]==len(pending):pending.append([])
                    pending[N.travel[e]].append(back[e].popleft());occ[e]+=1
            for rt in pending[0]:q[rt[0]].append(rt)
            if len(pending)==max(N.travel):pending.append([])
            pending.pop(0)
            for v in V:
                if until[v]>=0:
                    if t<until[v]:continue
                    phase[v]=nxt[v];started[v]=t;until[v]=-1
                age=t-started[v];current=phase[v];target=current
                if age>=cp['phase_max_duration']:
                    target=N.phase[choose(e for e in N.ins[v]if N.phase[e]!=current)]
                elif age>=cp['phase_min_duration']:
                    if a[N.region[v]]==1 and age>=N.case['completed_periodic_green_seconds']:target=(current+1)%4
                    elif a[N.region[v]]==0:target=desired[v]
                if target!=current:
                    nxt[v]=target;until[v]=t+cp['yellow_duration']+cp['all_red_duration']
            if t%2:continue
            for v in self.order[t]:
                if until[v]>=0:continue
                for e in N.ins[v]:
                    if N.phase[e]==phase[v]and q[e]:
                        rt=q[e][0]
                        if len(rt)>1:
                            if occ[rt[1]]>=capacity[rt[1]]:continue
                            occ[rt[1]]+=1;pending[N.travel[rt[1]]-1].append(rt[1:])
                        q[e].popleft();occ[e]-=1
        return (tuple(map(tuple,q)),tuple(map(tuple,back)),tuple(map(tuple,pending)),tuple(phase),tuple(started),tuple(until),tuple(nxt),a)

def save(data,N,seeds,intern,intervals,trace,score):
    import solver
    config=data['completed_learning'];case=N.case
    tables=[{}for i in range(N.A)]
    for (i,key),ix in intern.items():
        if ix in intervals:
            l,h=intervals[ix];u=(l+h)*.5
            assert 0<u<1 and l<u<h
            tables[i][key]=[0.,math.log(u/(1-u))/config['beta']]
    episodes=[solver.episode(N,tables,s,s+700000,1,False,config)for s in seeds]
    assert all(ep['validation']['passed'] for ep in episodes)
    assert tuple(tuple(a)for e in episodes for a in e['action_trace'])==trace
    assert sum(e['sampled_queue_sum']for e in episodes)==score
    policy=dict(policy=[dict(agent=i,values=[dict(state_and_neighbor_action_count=list(k),q=v)for k,v in sorted(tab.items())])for i,tab in enumerate(tables)],policy_sign=1,beta=config['beta'],alpha=config['alpha'],gamma=config['gamma'])
    summary=solver.summarize(episodes)
    summary.update(policy=policy,policy_sha256=solver.canonical_hash(policy),name=case['name'],primary_sign=1,evaluation_complete=True)
    witness=dict(status='completed',scenarios=[summary])
    sys.path.insert(0,str(Path(solver.__file__).resolve().parents[1]/'feasibility_checker'))
    import classic
    check=classic._traffic_policy(solver,data,witness)
    assert check['passed'],check
    store('candidate.json',witness);store('validation.json',check)
    return str(Fraction(score,len(seeds)*N.A*(N.duration//N.interval)))

def optimize(data,N,seeds,deadline):
    intern={};sims=[Sim(N,seed,intern)for seed in seeds];T=N.duration//N.interval
    best=10**16;answer={}
    windows=[(40,.25,.125),(140,.6,.24),(240,.3,.36)]
    for width,wq,wt in windows:
        pool=[(None,{},0,())];total=0
        for e,sim in enumerate(sims):
            pool=[(sim.start(),old,score,trace)for _,old,score,trace in pool]
            for k in range(T):
                if time.monotonic()>deadline-40:return answer
                out=[];seen=set();counter=0
                for st,old,cost,trace in pool:
                    keys=sim.keys(st);uni=sim.uniform[k]
                    for a in sim.admissible:
                        iv=old.copy()
                        for idx,u,action in zip(keys,uni,a):
                            l,h=iv.get(idx,(0,1))
                            if action:l=max(l,u)
                            else:h=min(h,u)
                            if l>=h:break
                            iv[idx]=(l,h)
                        else:
                            state=sim.transition(st,k,a)
                            q=sum(map(len,state[0]));val=cost+q
                            merit=val+wq*q+wt*sum(map(len,state[2]))
                            rep=(state,hash(tuple(iv.items())))
                            if rep in seen:continue
                            seen.add(rep);counter+=1
                            out.append((merit,counter,state,iv,val,trace))
                pool=[(s,iv,cost,trace+(s[-1],))for _,_,s,iv,cost,trace in heapq.nsmallest(width,out)]
                total+=counter
            print('beam',width,'episode',e,'states',total,'best',min(r[2]for r in pool),flush=True)
        _,iv,cost,trace=min(pool,key=lambda r:r[2])
        if cost<best:
            answer=dict(upper_bound=save(data,N,seeds,intern,iv,trace,cost))
            print('verified upper',answer,flush=True);best=cost
    return answer

