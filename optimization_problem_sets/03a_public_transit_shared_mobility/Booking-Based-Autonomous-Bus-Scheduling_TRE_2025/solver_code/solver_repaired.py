"""Full-size timetable/vehicle-chain search with passenger-level queue conservation.
Source ambiguities and separate repair are documented in the accompanying report.
"""
import math, random, time
_active_deadline=float('inf')
def _check_deadline():
    if time.monotonic()>=_active_deadline:raise TimeoutError('3600 second instance limit')


def simulate(d, headways, first=2):
    z=d['completed_operating_data']; pax=z['passengers']; stops=d['route_parameters']['stops']
    q=len(stops); n=d['operational_parameters']['total_number_of_trips_n']; fleet=d['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']
    cap=d['operational_parameters']['vehicle_load_capacity_threshold_pax']; h=d['optimization_model_parameters']['initial_timetable']['planned_headway_peak_min']
    op=d['operational_parameters']; b=op['boarding_time_per_passenger_s']/60; a=op['alighting_time_per_passenger_s']/60
    visits=list(range(q))+list(range(q-1,-1,-1)); travel=[stops[j]['running_time_to_next_min'] for j in range(q-1)]+[z['terminal_turnaround_min']]+[stops[j]['running_time_to_next_min'] for j in range(q-2,-1,-1)]
    groups={j:[] for j in range(2*q)}
    for p in pax:
        j=p['origin'] if p['destination']>p['origin'] else 2*q-1-p['origin']
        groups[j].append(p)
    served=set(); trips=[]
    for i in range(n):
        _check_deadline()
        prev=trips[i-fleet] if i>=fleet else None
        low=first if not trips else trips[-1]['departure']+headways[i-1]
        if prev: low=max(low,prev['stops'][-1]['arrival']+op['minimum_layover_time_min'])
        dep=math.ceil(low-1e-8)
        for attempt in range(30):
            _check_deadline()
            rows=[]; onboard=[]; assigned=[]
            for j,physical in enumerate(visits):
                alight=[p for p in onboard if p['destination']==physical]; onboard=[p for p in onboard if p['destination']!=physical]
                base=stops[physical]['dwell_time_min']; arrival=dep-base if j==0 else rows[-1]['departure']+travel[j-1]
                close=dep if j==0 else arrival+base+len(alight)*a
                for it in range(12):
                    available=sorted((p for p in groups[j] if p['id'] not in served and p['arrival_min']<=close+1e-9),key=lambda p:(not p['booked'],p['arrival_min'],p['id']))
                    board=available[:max(0,cap-len(onboard))]
                    dw=base+max(len(board)*b,len(alight)*a)
                    newclose=dep if j==0 else arrival+dw
                    if abs(newclose-close)<1e-9: break
                    close=newclose
                if j==0:arrival=dep-dw
                onboard+=board; assigned+=board
                rows.append(dict(visit=j,physical_stop=physical,arrival=arrival,departure=close,dwell=dw,boarded=[p['id'] for p in board],alighted=[p['id'] for p in alight],load=len(onboard)))
            violation=max([0]+[trips[-1]['stops'][j]['departure']+h-rows[j]['arrival'] for j in range(2*q)]) if trips else 0
            if violation<=1e-7:break
            dep+=math.ceil(violation-1e-8)
        else:return None
        if prev and not op['minimum_layover_time_min']-1e-6<=dep-prev['stops'][-1]['arrival']<=op['maximum_layover_time_min']+1e-6:return None
        if rows[-1]['departure']>z['operation_duration_min']:return None
        trips.append(dict(trip=i+1,vehicle=i%fleet+1,departure=dep,stops=rows,predecessor=i-fleet+1 if prev else None))
        served.update(p['id'] for p in assigned)
    if len(served)!=len(pax):return None
    wait=sum(row['departure']-pax[k]['arrival_min'] for t in trips for row in t['stops'] for k in row['boarded'])
    dev=sum(abs(trips[i]['departure']-trips[i-1]['departure']-h) for i in range(1,n)); links=n-min(n,fleet)
    norms=z['objective_normalization']; w=d['optimization_model_parameters']['objective_weights']
    obj=w['w1']*wait/norms[0]+w['w2']*dev/norms[1]-w['w3']*links/norms[2]
    return dict(trips=trips,waiting_minutes=wait,headway_deviation_minutes=dev,connections=links,objective_value=obj)

def validate(d,s):
    z=d['completed_operating_data']; pax=z['passengers']; q=d['route_parameters']['number_of_stops']; stops=d['route_parameters']['stops']; op=d['operational_parameters']; n=op['total_number_of_trips_n']; h=d['optimization_model_parameters']['initial_timetable']['planned_headway_peak_min']
    fleet=d['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']; cap=op['vehicle_load_capacity_threshold_pax']; seen=set(); delivered=set(); errors=[]; worst=0; waiting=0; maxload=0
    def check(ok,why):
        if not ok:errors.append(why)
    def eq(x,y,label):
        nonlocal worst
        worst=max(worst,abs(x-y));check(abs(x-y)<=1e-6,label)
    def finite_tree(x):
        if isinstance(x,dict):return all(finite_tree(v) for v in x.values())
        if isinstance(x,(list,tuple)):return all(finite_tree(v) for v in x)
        return not isinstance(x,(float,int)) or math.isfinite(x)
    check(finite_tree(s),'all candidate numbers finite')
    if errors:return dict(passed=False,errors=errors)
    check(len(s['trips'])==n,'trip count')
    check([t['trip'] for t in s['trips']]==list(range(1,n+1)),'unique increasing trip IDs')
    check(len({t['vehicle'] for t in s['trips']})<=fleet,'number of physical vehicle paths')
    for i,t in enumerate(s['trips']):
        on=set();check(len(t['stops'])==2*q,'all outbound/return visits')
        eq(t['departure'],round(t['departure']),'origin minute grid')
        eq(t['departure'],t['stops'][0]['departure'],'origin departure identity')
        prior=[a for a in s['trips'][:i] if a['vehicle']==t['vehicle']]
        check(t['predecessor']==(prior[-1]['trip'] if prior else None),'predecessor is unique immediate previous trip on vehicle')
        check(isinstance(t['vehicle'],int) and not isinstance(t['vehicle'],bool),'integer physical vehicle identity')
        for j,r in enumerate(t['stops']):
            physical=j if j<q else 2*q-1-j;eq(r['physical_stop'],physical,'physical visit')
            expectedal={k for k in on if pax[k]['destination']==physical};check(set(r['alighted'])==expectedal,'actual alight');on-=expectedal;delivered|=expectedal
            eligible=[p for p in pax if p['id'] not in seen and p['origin']==physical and (p['destination']>physical)==(j<q) and p['arrival_min']<=r['departure']+1e-9]
            expected=sorted(eligible,key=lambda p:(not p['booked'],p['arrival_min'],p['id']))[:cap-len(on)]
            check(r['boarded']==[p['id'] for p in expected],'booking priority/FIFO/capacity queue')
            for k in r['boarded']:
                check(k not in seen,'duplicate passenger');seen.add(k);on.add(k);waiting+=r['departure']-pax[k]['arrival_min']
            maxload=max(maxload,len(on));check(len(on)<=cap,'capacity');eq(r['load'],len(on),'load conservation')
            dwell=stops[physical]['dwell_time_min']+max(len(r['boarded'])*op['boarding_time_per_passenger_s'],len(r['alighted'])*op['alighting_time_per_passenger_s'])/60
            eq(r['dwell'],dwell,'dwell');eq(r['departure']-r['arrival'],dwell,'A/D/dwell')
            check(r['arrival']+z['planning_start_absolute_min']>=0,'nonnegative absolute time')
            if j:
                tr=stops[j-1]['running_time_to_next_min'] if j<q else z['terminal_turnaround_min'] if j==q else stops[2*q-1-j]['running_time_to_next_min']
                eq(r['arrival']-t['stops'][j-1]['departure'],tr,'travel/turnaround')
            if i:check(r['arrival']-s['trips'][i-1]['stops'][j]['departure']>=h-1e-6,'minimum physical separation')
        check(not on,'empty after round trip');check(t['stops'][-1]['departure']<=z['operation_duration_min'],'operation horizon')
        check(1<=t['vehicle']<=fleet,'original fleet bound')
        if t['predecessor']:
            prev=s['trips'][t['predecessor']-1];check(prev['vehicle']==t['vehicle'],'vehicle chain');gap=t['departure']-prev['stops'][-1]['arrival'];check(op['minimum_layover_time_min']-1e-6<=gap<=op['maximum_layover_time_min']+1e-6,'layover interval')
    for v in range(1,fleet+1):
        chain=[t for t in s['trips'] if t['vehicle']==v]
        for p,t in zip(chain,chain[1:]):check(t['departure']>=p['stops'][-1]['departure']-1e-6,'fleet overlap')
    check(seen==delivered==set(range(len(pax))),'all original/completed passenger requests delivered once')
    norms=z['objective_normalization'];w=d['optimization_model_parameters']['objective_weights'];dev=sum(abs(t['departure']-p['departure']-h) for p,t in zip(s['trips'],s['trips'][1:]));links=sum(t['predecessor'] is not None for t in s['trips']);obj=w['w1']*waiting/norms[0]+w['w2']*dev/norms[1]-w['w3']*links/norms[2]
    eq(s['objective_value'],obj,'objective recomputation')
    return dict(passed=not errors,tolerance=1e-6,max_equality_residual=worst,errors=errors[:30],passengers=len(pax),served=len(seen),delivered=len(delivered),max_load=maxload,capacity=cap,trip_count=n,physical_stops=q,fleet_size=fleet,objective_recomputed=obj,scope='all passenger queues, booking priority, actual OD alighting, load, travel/dwell, separation, integer origin departure, unique vehicle chains, layover, fleet conflicts, objective')

def solve(d,time_limit=3600):
    start=time.monotonic();n=d['operational_parameters']['total_number_of_trips_n'];rng=random.Random(11019);best=None;tested=0
    for head in [6,7,8,9,10]:
        for first in range(0,7):
            _check_deadline()
            s=simulate(d,[head]*(n-1),first);tested+=1
            if s and (best is None or s['objective_value']<best['objective_value']):best=s
    if best is None:return dict(status='no_feasible_schedule_found',objective_value=None,tested_candidates=tested)
    besthead=[best['trips'][i]['departure']-best['trips'][i-1]['departure'] for i in range(1,n)]
    for k in range(450):
        if time.monotonic()-start>time_limit:break
        hs=besthead[:];i=rng.randrange(n-1);hs[i]=max(6,min(10,hs[i]+rng.choice([-1,1])));first=max(0,min(6,best['trips'][0]['departure']+rng.choice([-1,0,0,1])))
        s=simulate(d,hs,first);tested+=1
        if s and s['objective_value']<best['objective_value']-1e-9:
            best=s;besthead=[best['trips'][i]['departure']-best['trips'][i-1]['departure'] for i in range(1,n)]
    validation=validate(d,best)
    return dict(status='feasible_not_proven_optimal' if validation['passed'] else 'validation_failed',objective_value=best['objective_value'],objective_bound=None,gap=None,proven_optimal=False,validation=validation,solution=best,tested_candidates=tested,elapsed_seconds=time.monotonic()-start,model_basis='Explicit separate repaired formulation; original contradictory 02 not claimed feasible.')

def improve_chains(d, schedule, deadline):
    """Optimize immediate vehicle successors across all trip pairs for the candidate timetable."""
    if d.get('reserve_depot')=='shared_weekend_fleet':
        import depot_connections
        return depot_connections.improve(d,schedule,deadline)
    import numpy as np
    import scipy.sparse as sp
    import gurobipy as gp
    from gurobipy import GRB
    op=d['operational_parameters'];trips=schedule['trips'];n=len(trips)
    fleet=d['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']
    start=np.array([trip['departure'] for trip in trips]);end=np.array([trip['stops'][-1]['departure'] for trip in trips]);arrival=np.array([trip['stops'][-1]['arrival'] for trip in trips])
    first,last=np.triu_indices(n,1); positions=np.arange(len(first),dtype=np.int32)
    layover=start[last]-arrival[first]
    legal=((layover>=op['minimum_layover_time_min']-1.e-6)&(layover<=op['maximum_layover_time_min']+1.e-6)&(start[last]>=end[first]-1.e-6))
    incidence=sp.csc_matrix((np.ones(2*len(first)),(np.concatenate((first,last+n)),np.tile(positions,2))),shape=(2*n,len(first)))
    with gp.Model('complete_vehicle_successor_graph_for_fixed_departures') as model:
        model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.MIPGap=0
        links=model.addMVar(len(first),vtype=GRB.BINARY,ub=legal.astype(float),name='y')
        model.addMConstr(incidence,links,'<',np.ones(2*n));model.addConstr(links.sum()>=n-fleet)
        model.setObjective(links.sum(),GRB.MAXIMIZE)
        warm=np.zeros(len(first))
        for j,trip in enumerate(trips):
            if trip['predecessor'] is not None:
                i=trip['predecessor']-1
                warm[i*(2*n-i-1)//2+(j-i-1)]=1.
        links.Start=warm;del warm
        model.update();remaining=deadline-time.monotonic()
        if remaining<=0:raise TimeoutError('No remaining fleet-link search time')
        model.Params.TimeLimit=remaining;model.optimize()
        if not model.SolCount:raise ValueError('No feasible fleet links at the proposed departures')
        selected=np.flatnonzero(links.X>.5);incoming={int(last[pos]):int(first[pos]) for pos in selected}
        next_vehicle=0
        for j,trip in enumerate(trips):
            i=incoming.get(j)
            if i is None:next_vehicle+=1;trip.update(predecessor=None,vehicle=next_vehicle)
            else:trip.update(predecessor=i+1,vehicle=trips[i]['vehicle'])
        old=schedule['connections'];schedule['connections']=len(selected)
        w=d['optimization_model_parameters']['objective_weights']['w3'];norm=d['completed_operating_data']['objective_normalization'][2]
        schedule['objective_value']-=w*(len(selected)-old)/norm
        return dict(variables=model.NumVars,constraints=model.NumConstrs,native_status=model.Status,
                    objective=float(model.ObjVal),best_bound=float(model.ObjBound),native_seconds=float(model.Runtime),
                    admissible_links=int(np.sum(legal)),model_scope='Vehicle successor optimization conditional on the independently searched timetable. Each original trip pair has its own binary variable. Incompatible layovers and overlaps give upper bound zero.')


_solve_core=solve
def solve(d,time_limit=3600):
    global _active_deadline
    _active_deadline=time.monotonic()+min(3600,time_limit)
    try:
        result=_solve_core(d,time_limit=max(0,min(3600,time_limit)-10))
        if result.get('objective_value') is not None and (len(result['solution']['trips'])>=1400 or d.get('reserve_depot')=='shared_weekend_fleet'):
            plan=result['solution'];stats=improve_chains(d,plan,_active_deadline)
            result.update(objective_value=plan['objective_value'],validation=validate(d,plan),native_link_master=stats)
        return result
    except TimeoutError:return {'status':'time_limit_without_completed_certificate','objective_value':None,'validation':{'passed':False,'reason':'No complete certificate returned'}}
    finally:_active_deadline=float('inf')
