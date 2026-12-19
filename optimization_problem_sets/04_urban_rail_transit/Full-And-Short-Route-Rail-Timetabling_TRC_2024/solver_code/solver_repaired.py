"""P158: full-size scenario evaluation and bounded timetable/pattern search.

The input defines the explicit repaired OD-flow branch, not literal equation
equivalence to the incomplete extracted 02 file. No global optimum is claimed.
"""
import argparse,json,time,math
import numpy as np

from pathlib import Path as _CheckPath
import importlib.util as _check_import
_check_spec=_check_import.spec_from_file_location(__name__+'_model_constraints',_CheckPath(__file__).with_name('model_constraints.py'))
_check=_check_import.module_from_spec(_check_spec);_check_spec.loader.exec_module(_check)

from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def matching(data,starts,patterns):
    n=data['n']; off=np.asarray(data['offsets']); dwell=np.asarray(data['dwell'])
    counts=[len(s) for s in starts]; services=[]
    for x in range(2):
        a,b=data['short_sections'][x]
        for r,t in enumerate(starts[x]):
            short=bool(patterns[x][r]); first=a if short else 0; last=b if short else n-1
            services.append((x,r,short,t+off[x,first]-dwell[x,first],t+off[x,last],first,last))
    edges=[]
    for u,(x,r,short,aa,dd,first,last) in enumerate(services):
        for v,(y,s,other,bb,ee,origin,dest) in enumerate(services):
            # Both independent/mixed inequalities occur in 02. Retain their
            # intersection: equal service type, same physical turnaround point.
            if x==y or short!=other or last!=n-1-origin:continue
            gap=bb-dd
            if data['turn_min']-1e-9<=gap<=data['turn_max']+1e-9:
                edges.append((u,v))
    m=len(services)
    graph=csr_matrix((np.ones(len(edges)),([a for a,b in edges],[b for a,b in edges])),shape=(m,m))
    match=maximum_bipartite_matching(graph,perm_type='column')
    connections=[{'from':int(u),'to':int(v),'turn_time':services[int(v)][3]-services[u][4]} for u,v in enumerate(match) if v>=0]
    fleet=m-len(connections)
    # Unmatched short services use original source Eq18/19 depot/deadhead rule.
    pred={e['to'] for e in connections};succ={e['from'] for e in connections}
    depot=set(data['depot_stations'])
    actual=[]
    for u,s in enumerate(services):
        x,r,short,aa,dd,a,b=s
        physical=lambda i:i if x==0 else n-1-i
        s1=a if not short or u in pred or physical(a) in depot else 0
        s2=b if not short or u in succ or physical(b) in depot else n-1
        actual.append({'direction':x,'train':r,'short':short,'passenger_start':a,'passenger_end':b,
                       'physical_start':s1,'physical_end':s2,
                       'arrival_start':float(starts[x][r]+off[x,s1]-dwell[x,s1]),
                       'departure_end':float(starts[x][r]+off[x,s2])})
    return fleet,connections,actual


def cumulative_at(cumulative,edges,values):
    # cumulative has [time-edge,origin,destination]; one query per train.
    indexes=np.searchsorted(edges,values,side='right')-1
    indexes=np.clip(indexes,0,len(edges)-2)
    f=np.clip((values-edges[indexes])/(edges[indexes+1]-edges[indexes]),0,1)
    ans=cumulative[indexes]+f[:,None]*(cumulative[indexes+1]-cumulative[indexes])
    ans[values<=edges[0]]=0
    ans[values>=edges[-1]]=cumulative[-1]
    return ans


def load_direction(data,scenario,x,starts,pattern,trace=False):
    n=data['n']; k=len(starts); cap=data['capacity']; a,b=data['short_sections'][x]
    offsets=np.asarray(data['offsets'][x]); departure=np.asarray(starts)[:,None]+offsets
    arrivals=np.asarray(scenario['od_by_slot'][x],dtype=float)
    cumulative=np.concatenate([np.zeros((1,n,n)),np.cumsum(arrivals,axis=0)],axis=0)
    edges=np.asarray(data['slot_edges'],dtype=float)
    onboard=np.zeros((k,n)); delivered=0.; queue_final=0.; transfers=0.; z2=0.; z1=0.
    initial_external=float(arrivals.sum()); maxload=0.; maxres=0.; minstate=0.; events=[]
    # OD vectors retain destination identities through the transfer, fixing the
    # extracted aggregate recurrences that duplicate/drop type-II passengers.
    for i in range(n):
        dest_alight=onboard[:,i].copy(); onboard[:,i]=0.; delivered+=float(dest_alight.sum())
        transfer_off=np.zeros((k,n))
        if i==b:
            transfer_off[pattern]=onboard[pattern]
            onboard[pattern]=0.
            transfers+=float(transfer_off.sum())
        before=onboard.sum(axis=1); theta_before=before/cap
        total=cumulative_at(cumulative[:,i,:],edges,departure[:,i])
        new=np.diff(np.concatenate([np.zeros((1,n)),total]),axis=0)
        queues=np.zeros((3,n)) # direct, wait-for-full, willing-to-transfer
        next_full=np.full(k,-1,dtype=int); nxt=-1
        for r in range(k-1,-1,-1):
            next_full[r]=nxt
            if not pattern[r]:nxt=r
        for r in range(k):
            q_before=queues.sum(axis=0).copy()
            g=new[r]; type1=np.zeros(n); type2=g.copy(); xi=0.
            if a<=i<b:
                type1[i+1:b+1]=g[i+1:b+1];type2[i+1:b+1]=0
                if pattern[r] and next_full[r]>=0:
                    diff=data['choice_k1']*(theta_before[next_full[r]]-theta_before[r])
                    xi=data['choice_k2']/(1+math.exp(-max(-700,min(700,float(diff)))))
            queues[0]+=type1;queues[1]+=(1-xi)*type2;queues[2]+=xi*type2
            queues[1]+=transfer_off[r]
            served=(not pattern[r]) or a<=i<b
            use=[0,2] if pattern[r] else [0,1,2]
            if not served or i==n-1:use=[]
            eligible=float(queues[use].sum()) if use else 0.
            board=min(max(0.,cap-before[r]),eligible)
            boarded=np.zeros(n);boarding_by_class=np.zeros((3,n))
            if eligible>0:
                fraction=board/eligible
                for c in use:
                    part=queues[c]*fraction;boarding_by_class[c]=part;boarded+=part;queues[c]-=part
            onboard[r]+=boarded
            load=float(onboard[r].sum());maxload=max(maxload,load)
            residual=float(np.max(np.abs(q_before+g+transfer_off[r]-boarded-queues.sum(axis=0))))
            maxres=max(maxres,residual,abs(load-before[r]-board));minstate=min(minstate,float(queues.min()),float(onboard[r].min()))
            stranded=eligible-board;z2+=stranded
            if i<n-1:
                theta=load/cap
                z1+=max(0.,theta-data['load_ub'])+data['underload_weight']*max(0.,data['load_lb']-theta)
            if trace:
                events.append({'direction':x,'train':r,'station':i,'departure':float(departure[r,i]),
                  'new_arrivals':float(g.sum()),'destination_alighting':float(dest_alight[r]),
                  'transfer_alighting':float(transfer_off[r].sum()),'load_before':float(before[r]),
                  'xi':xi,'next_full':int(next_full[r]),'eligible_waiting':eligible,'boarded':board,
                  'load_after':load,'stranded_eligible':stranded,'queue_after':float(queues.sum()),
                  'queue_residual':residual,'boarded_by_class':boarding_by_class.tolist()})
        # Arrivals after the final departure are kept in the final queue.
        queue_final+=float(queues.sum()+cumulative[-1,i,:].sum()-total[-1].sum())
    remaining_onboard=float(onboard.sum())
    residual=abs(initial_external-delivered-queue_final-remaining_onboard)
    return {'Z1':z1,'Z2':z2,'external_arrivals':initial_external,'delivered':delivered,
            'final_queues':queue_final,'remaining_onboard':remaining_onboard,'transfers':transfers,
            'max_load':maxload,'min_state':minstate,'max_flow_residual':max(maxres,residual),
            'events':events if trace else None}


def evaluate(data,starts,patterns,trace=False):
    fleet,links,services=matching(data,starts,patterns)
    if fleet>data['fleet_limit']:return None
    scenario_results=[];objective=0.
    weights=np.asarray(data['weights']);normal=np.asarray(data['normalizers'])
    for s in data['scenarios']:
        directions=[load_direction(data,s,x,starts[x],patterns[x],trace) for x in range(2)]
        components=[sum(d['Z1'] for d in directions),sum(d['Z2'] for d in directions),fleet]
        z=float(np.dot(weights,np.asarray(components)/normal)/weights.sum())
        objective+=s['probability']*z
        scenario_results.append({'name':s['name'],'probability':s['probability'],'objective_value':z,
                                 'components':components,'directions':directions})
    return {'objective_value':objective,'fleet_used':fleet,'connections':links,'services':services,
            'scenario_solutions':scenario_results}


def validate(data,result,starts,patterns):
    violations=[];maxres=0.
    for x in range(2):
        gaps=np.diff(starts[x])
        if gaps.size and (gaps.min()<data['head_min']-1e-6 or gaps.max()>data['head_max']+1e-6):violations.append('headway')
        for r,t in enumerate(starts[x]):
            lo,hi=data['departure_bounds'][x][r]
            if not lo-1e-6<=t<=hi+1e-6:violations.append('period_bound')
    outgoing=set();incoming=set()
    for e in result['connections']:
        u,v=e['from'],e['to'];ss=result['services'][u];tt=result['services'][v]
        if u in outgoing or v in incoming:violations.append('matching_degree')
        outgoing.add(u);incoming.add(v)
        px=lambda s,i:i if s['direction']==0 else data['n']-1-i
        if ss['short']!=tt['short'] or px(ss,ss['physical_end'])!=px(tt,tt['physical_start']):violations.append('turnaround_location')
        gap=tt['arrival_start']-ss['departure_end']
        if gap<data['turn_min']-1e-6 or gap>data['turn_max']+1e-6:violations.append('turnaround_time')
    if result['fleet_used']>data['fleet_limit']:violations.append('fleet')
    objective=0.
    for s in result['scenario_solutions']:
        rec=[0.,0.,result['fleet_used']]
        for d in s['directions']:
            maxres=max(maxres,d['max_flow_residual'])
            if d['max_load']>data['capacity']+1e-6 or d['min_state']<-1e-6:violations.append('capacity_or_nonnegative')
            if d['remaining_onboard']>1e-6:violations.append('unfinished_train')
            events={(e['train'],e['station']):e for e in d['events']}
            for e in d['events']:
                board=min(data['capacity']-e['load_before'],e['eligible_waiting'])
                maxres=max(maxres,abs(board-e['boarded']),abs(e['load_after']-e['load_before']-e['boarded']))
                if e['xi'] and e['next_full']>=0:
                    future=events[(e['next_full'],e['station'])]
                    val=data['choice_k2']/(1+math.exp(data['choice_k1']*(e['load_before']-future['load_before'])/data['capacity']))
                    maxres=max(maxres,abs(val-e['xi']))
                rec[1]+=e['stranded_eligible']
                if e['station']<data['n']-1:
                    theta=e['load_after']/data['capacity']
                    rec[0]+=max(0.,theta-data['load_ub'])+data['underload_weight']*max(0.,data['load_lb']-theta)
        maxres=max(maxres,max(abs(a-b) for a,b in zip(rec,s['components'])))
        objective+=s['probability']*sum(w*z/j for w,z,j in zip(data['weights'],rec,data['normalizers']))/sum(data['weights'])
    maxres=max(maxres,abs(objective-result['objective_value']))
    if maxres>1e-5:violations.append('recurrence_or_objective')
    return {'passed':not violations,'violations':violations,'max_residual':maxres,
            'recomputed_objective':objective,'scope':'every train/station/scenario; boarding, logit, OD conservation, timetable and physical vehicle chains; not original literal02 equivalence'}


def construct_departures(data):
    """Build an initial timetable from time windows and headway bounds only."""
    head_min, head_max = float(data['head_min']), float(data['head_max'])
    if not (math.isfinite(head_min) and math.isfinite(head_max)
            and 0 < head_min <= head_max):
        raise ValueError('Invalid headway bounds')
    if len(data['departure_bounds']) != 2:
        raise ValueError('Departure bounds must cover both directions')
    starts = []
    for raw in data['departure_bounds']:
        bounds = np.asarray(raw, dtype=float)
        if (bounds.ndim != 2 or bounds.shape[1] != 2 or not len(bounds)
                or not np.isfinite(bounds).all()
                or (bounds[:, 0] > bounds[:, 1]).any()):
            raise ValueError('Invalid departure windows')
        lower, upper = bounds[:, 0].copy(), bounds[:, 1].copy()
        # Successor-feasible intervals preserve all possible future headways.
        for i in range(len(bounds) - 2, -1, -1):
            lower[i] = max(lower[i], lower[i + 1] - head_max)
            upper[i] = min(upper[i], upper[i + 1] - head_min)
        if (lower > upper).any():
            raise ValueError('Departure windows admit no headway-feasible timetable')
        # Spread services sharing the same period window over that period.
        # These are search targets; the forward projection enforces feasibility.
        preferred = np.empty(len(bounds))
        first = 0
        while first < len(bounds):
            end = first + 1
            while end < len(bounds) and np.array_equal(bounds[end], bounds[first]):
                end += 1
            spacing = np.clip((bounds[first, 1] - bounds[first, 0]) / (end - first),
                              head_min, head_max)
            preferred[first:end] = bounds[first, 0] + spacing * np.arange(end - first)
            first = end
        direction = np.empty(len(bounds))
        direction[0] = np.clip(preferred[0], lower[0], upper[0])
        for i in range(1, len(bounds)):
            lo = max(lower[i], direction[i - 1] + head_min)
            hi = min(upper[i], direction[i - 1] + head_max)
            if lo > hi:
                raise ValueError('No feasible successor departure')
            direction[i] = np.clip(preferred[i], lo, hi)
        starts.append(direction)
    return starts


def solve_peak_rail(d,time_limit):
    import time,numpy as np
    start=time.monotonic();starts=construct_departures(d);patterns=[np.zeros(len(v),bool) for v in starts]
    fares=np.asarray([s['od_by_slot'] for s in d['scenarios']]);evaluations=0
    def evaluate(starts,patterns):
        nonlocal evaluations
        fleet,links,services=matching(d,starts,patterns)
        if fleet>d['fleet_limit']:return None
        components,_,_= _check.rail_batch(d,starts,patterns,'proportional',population=fares)
        grouped=np.column_stack((components,np.full(len(components),fleet)))
        costs=(grouped/np.array(d['normalizers']))@np.array(d['weights'])/sum(d['weights'])
        objective=float(np.dot(costs,[s['probability'] for s in d['scenarios']]))
        plan=dict(departures=[list(s) for s in starts],short_patterns=[p.astype(int).tolist() for p in patterns],
                  services=services,connections=links,fleet_used=fleet,boarding_rule='proportional',boarding_overrides=[])
        evaluations+=1
        return objective,plan,grouped
    best=evaluate(starts,patterns)
    if best is None:raise ValueError('All-through timetable exceeds published fleet limit')
    baseline=float(best[0]);basecomp=best[2].tolist()
    for modulus,selected in ((3,[1]),(5,[1,3]),(2,[0])):
        if time.monotonic()-start>time_limit*.65:break
        p=[np.isin(np.arange(len(s))%modulus,selected) for s in starts]
        for px in p:px[-1]=False
        trial=evaluate(starts,p)
        if trial and trial[0]<best[0]-1e-10:best=trial;patterns=p
    rng=np.random.default_rng(d['seed'])
    for iteration in range(8):
        if time.monotonic()-start>time_limit*.8:break
        candidate=[s.copy() for s in starts];p=[a.copy() for a in patterns]
        x=int(rng.integers(2));j=int(rng.integers(max(1,len(candidate[x])-1)))
        if iteration%5==4:p[x][j]=not p[x][j]
        else:
            candidate[x][j]+=d['search_step']*(1 if iteration%2 else -1)
            lo,hi=d['departure_bounds'][x][j];gaps=np.diff(candidate[x])
            if not lo<=candidate[x][j]<=hi or np.any(gaps<d['head_min']-1e-8) or np.any(gaps>d['head_max']+1e-8):continue
        trial=evaluate(candidate,p)
        if trial and trial[0]<best[0]-1e-10:best=trial;starts=candidate;patterns=p
    obj,plan,components=best
    result=dict(status='feasible_heuristic',objective=obj,objective_value=obj,best_bound=None,gap=None,global_optimality_proven=False,
                rail_boarding_plan=_check.pack_rail(plan),fleet_used=plan['fleet_used'],baseline_components=basecomp,
                baseline_objective=baseline,evaluations=evaluations,scenario_count=len(d['scenarios']),gurobi_used=False,
                method='Bounded common timetable and short-pattern search, exact vehicle matching, and batchwise original OD/class boarding equations.')
    result['validation']=_check.peak_rail_check(d,result)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    count=result['validation']['source_boarding_coordinates']
    result['solver_metadata']=dict(native_optimizer_used=False,variables_lower_bound=count,constraints_lower_bound=count,
        dimension_basis='All three explicit B[scenario,direction,train,origin,destination,class] variables and their queue upper bounds for forward OD pairs. Selectable counts additionally require observed feasible exchange margins.')
    return result


def solve(data,time_limit=3600):
    if data.get('peak_day_boarding_layout'):return solve_peak_rail(data,time_limit)
    time_limit=3600
    starttime=time.monotonic();starts=construct_departures(data)
    full=[np.zeros(len(v),bool) for v in starts];patterns=[p.copy() for p in full]
    best=evaluate(data,starts,patterns);evaluations=1;history=[]
    if best is None:raise ValueError('Baseline timetable violates finite fleet bound')
    baseline=best['objective_value'];baseline_components=[s['components'] for s in best['scenario_solutions']]
    # Restricted discrete neighborhood; all services, all stations, all scenarios
    # remain present. Restriction affects proof of optimality, not input size.
    for modulus,selected in [(3,[1]),(5,[1,3]),(2,[0])]:
        proposal=[]
        for x,s in enumerate(starts):
            p=np.array([r%modulus in selected for r in range(len(s))]);p[-1]=False
            proposal.append(p)
        trial=evaluate(data,starts,proposal);evaluations+=1
        history.append({'candidate':'short_pattern_'+str((modulus,selected)),'objective':trial['objective_value'] if trial else None})
        if trial and trial['objective_value']<best['objective_value']-1e-10:best=trial;patterns=proposal
        if time.monotonic()-starttime>time_limit*.65:break
    rng=np.random.default_rng(data['seed'])
    maxiter=30 if max(map(len,starts))<50 else 8
    for iteration in range(maxiter):
        if time.monotonic()-starttime>time_limit*.8:break
        candidate=[s.copy() for s in starts];p=[v.copy() for v in patterns]
        x=int(rng.integers(2));r=int(rng.integers(max(1,len(candidate[x])-1)))
        if iteration%5==4:
            p[x][r]=not p[x][r]
        else:
            step=data['search_step']*(1 if iteration%2 else -1)
            candidate[x][r]+=step
            lo,hi=data['departure_bounds'][x][r]
            if candidate[x][r]<lo or candidate[x][r]>hi:continue
            gaps=np.diff(candidate[x])
            if (gaps<data['head_min']-1e-8).any() or (gaps>data['head_max']+1e-8).any():continue
        trial=evaluate(data,candidate,p);evaluations+=1
        if trial and trial['objective_value']<best['objective_value']-1e-10:
            best=trial;starts=candidate;patterns=p
            history.append({'iteration':iteration,'objective':best['objective_value']})
    result=evaluate(data,starts,patterns,True)
    result.update({'status':'feasible_heuristic','method':'bounded timetable/pattern search + exact bipartite vehicle matching + nonlinear logit OD-flow loading',
                   'global_optimality_proven':False,'gurobi_used':False,'evaluations':evaluations,
                   'baseline_objective':baseline,'baseline_components':baseline_components,'search_history':history,
                   'departures':[s.tolist() for s in starts],'short_patterns':[p.astype(int).tolist() for p in patterns],
                   'station_count':data['n'],'service_counts':list(map(len,starts)),
                   'scenario_count':len(data['scenarios']),'elapsed_seconds':time.monotonic()-starttime,
                   'model_basis':'current 02_mathematical_model.tex; full OD conservation model'})
    result['validation']=_check.check_solution(data,result)
    if not result['validation']['passed']:result['status']='validation_failed'
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args()
    with open(a.instance,encoding='utf-8-sig') as f:data=json.load(f)
    result=solve(data,a.time_limit)
    with open(a.output,'w',encoding='utf-8') as f:json.dump(result,f,ensure_ascii=False,indent=2,allow_nan=False)
    print(json.dumps({k:result[k] for k in ['status','objective_value','fleet_used','service_counts','scenario_count','elapsed_seconds','validation']},ensure_ascii=False))
