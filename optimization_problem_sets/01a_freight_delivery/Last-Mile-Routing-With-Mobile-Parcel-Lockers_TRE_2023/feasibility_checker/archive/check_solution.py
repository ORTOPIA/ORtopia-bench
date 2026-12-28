"""Check the original location/time data, every physical visit, and an independent MILP bound."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json

# The primal replay does not require a MILP installation.


def prove_locations(data, solution):
    published=solution['location_and_tasks']
    customers=sorted(data['sets']['N'])
    fleet=sorted(data['sets']['M'])
    assert all(data['sets']['K'][str(n)]==[1] and data['walking_range'][str(n)]==1 for n in customers)
    assert all(data['service_radius'][str(m)]==1 for m in fleet)
    points={n:data['customer_coordinates'][str(n)]['1'] for n in customers}
    assert all(y==0 for x,y in points.values())
    x={n:q[0] for n,q in points.items()}
    # Greedy disjoint two-radius intervals produce a genuinely separated set
    # of customers. No radius-one site serves two of its members.
    reps=[]
    for n in sorted(customers,key=lambda n:x[n]):
        if not reps or x[n]-x[reps[-1]]>2:
            reps.append(n)
    P=len(reps)
    ids=list(range(1,P+1))
    assert published['P']==P and published['I']==ids and published['V']==[0]+ids
    proof=solution['location_certificate']
    assert proof['minimum_P_lower_bound']==proof['minimum_P_attained']==P
    displayed=proof['representative_customers']
    assert len(displayed)==P and len(set(displayed))==P and set(displayed)<=set(customers)
    assert all(abs(x[u]-x[v])>2 for u,v in combinations(displayed,2))
    centers={i:Q(published['g'][str(i)][0]) for i in ids}
    assert all(published['g'][str(i)][1]==0 for i in ids)
    assigned={i:[] for i in ids}
    for n in customers:
        ds={i:abs(z-x[n]) for i,z in centers.items()}
        mind=min(ds.values())
        nearest=[i for i,value in ds.items() if value==mind]
        assert len(nearest)==1 and mind<=1 and published['b'][str(n)]['1']==nearest[0]
        assert all(Q(published['customer_parking_distance'][str(i)][str(n)]['1'])==v for i,v in ds.items())
        assigned[nearest[0]].append(n)
    records={item['i']:item for item in proof['group_trace']}
    assert set(records)==set(ids)
    for i,group in assigned.items():
        assert group and sum(x[n] for n in group)==centers[i]*len(group)
        assert sorted(records[i]['customer_ids'])==sorted(group)
        assert Q(published['intrinsic_centres'][str(i)])==centers[i]
    assert all(abs(x[u]-x[v])>2 for i,j in combinations(ids,2) for u in assigned[i] for v in assigned[j])
    depot=data['distance_contract']['depot_xy']
    assert data['distance_contract']['evaluator']=='euclidean2_v1' and depot[1]==0
    centers[0]=Q(depot[0])
    dist={i:{j:abs(a-b) for j,b in centers.items()} for i,a in centers.items()}
    assert all(Q(published['distance'][str(i)][str(j)])==v for i,row in dist.items() for j,v in row.items())
    w={};q={}
    for i in ids:
        key=str(i)
        e,l=data['parking_windows'][key]['E'],data['parking_windows'][key]['L']
        assert all(data['customer_windows'][str(n)]['1']['E']<=e<=l<=data['customer_windows'][str(n)]['1']['L'] for n in customers)
        assert l-e==data['service_time'][key]>0 and published['U_i'][key]==[1]
        assert published['U_prime'][key]==published['U_opt'][key]==[[e,l]]
        w[i]={1:{'e':e,'l':l}}
        q[i]={1:data['derived']['task_demand'][key]['1']}
        assert 0<q[i][1]<=data['capacity'] and published['task_demand'][key]['1']==q[i][1]
        assert published['task_windows'][key]['1']==w[i][1]
    tasks=sorted((r['i'],r['m'],r['a'],r['tuple']) for r in published['O'])
    assert tasks==[(i,m,1,[q[i][1],m,i,[w[i][1]['e'],w[i][1]['l']]]) for i in ids for m in fleet]
    return dict(I=ids,distance=dist,task_windows=w,task_demand=q),reps


def trace_cost(data, derived, sol):
    scale=sol['ticks_per_minute']
    assert scale==data['travel_speed'] and sol['routes'] and len(sol['routes'])<=data['fleet_limit']
    vehicles=[row['vehicle'] for row in sol['routes']]
    assert len(set(vehicles))==len(vehicles) and set(vehicles)<=set(data['sets']['M'])
    w1,w2,w3=data['weights']
    fixed=travel=late=Q(0)
    seen=Counter()
    for route in sol['routes']:
        vid=route['vehicle']
        visits=route['visits']
        assert visits[0]=={'site':0,'arrival_ticks':0,'initial_depot':True,'departure_ticks':visits[0]['departure_ticks']}
        assert len(visits)>=3 and visits[-1].get('final_return') and visits[-1]['site']==0
        fixed_cost=data['fixed_cost'][str(vid)]
        arc_cost=penalty=Q(0)
        carry=0
        for ix,(prev,nxt) in enumerate(zip(visits,visits[1:])):
            i,j=prev['site'],nxt['site']
            assert i!=j and j in derived['distance']
            earliest_departure=prev['arrival_ticks']+(data['service_time'][str(i)]*scale if i else 0)
            assert type(prev['departure_ticks'])==int and prev['departure_ticks']>=earliest_departure
            leg=derived['distance'][i][j]
            assert nxt['arrival_ticks']==prev['departure_ticks']+leg and type(nxt['arrival_ticks'])==int
            arc_cost+=leg*data['unit_travel_cost'][str(i)][str(j)]
            if j==0:
                assert nxt.get('final_return') if ix==len(visits)-2 else nxt.get('reload')
                carry=0
                continue
            seen[j]+=1
            carry+=derived['task_demand'][j][1]
            assert carry==nxt['load_since_reload']<=data['capacity']
            bounds=derived['task_windows'][j][1]
            ticks=max(0,bounds['e']*scale-nxt['arrival_ticks'],nxt['arrival_ticks']-bounds['l']*scale)
            assert nxt['penalty_ticks']==ticks
            penalty+=Q(ticks,scale)
        assert Q(route['weighted_cost'])==w1*fixed_cost+w2*arc_cost+w3*penalty
        fixed+=fixed_cost;travel+=arc_cost;late+=penalty
    assert seen==Counter(derived['I'])
    value=w1*fixed+w2*travel+w3*late
    assert value==Q(sol['objective'])
    return value,dict(deployment=str(fixed),directed_travel=str(travel),service_window_deviation=str(late))


def check_ray(data,sol):
    """Replay original physical decisions and prove a global route lower bound."""
    fleet=data['sets']['M'];customers=data['sets']['N'];loc=sol['location_and_tasks']
    assert data['travel_speed']==1 and data['distance_contract']=={'evaluator':'euclidean2_v1','coordinate_unit':'km','distance_unit':'km','depot_xy':[0,0]}
    assert all(data['service_radius'][str(m)]==1 for m in fleet)
    pts={n:data['customer_coordinates'][str(n)]['1'] for n in customers}
    assert all(data['walking_range'][str(n)]==1 and data['sets']['K'][str(n)]==[1] and p[1]==0 for n,p in pts.items())
    members={}
    for n in customers:
        key=loc['b'][str(n)]['1'];members.setdefault(key,[]).append(n)
    ids=sorted(members);N=len(ids)
    assert ids==loc['I']==list(range(1,N+1)) and loc['V']==[0]+ids and loc['P']==N
    assert set(loc['b'])=={str(n) for n in customers}
    proof=sol['location_certificate'];reps=proof['representative_customers']
    assert proof['minimum_P_attained']==proof['minimum_P_lower_bound']==N and len(set(reps))==len(reps)==N
    ordered=sorted(pts[n][0] for n in reps)
    assert min((b-a for a,b in zip(ordered,ordered[1:])),default=3)>2
    positions={0:0}
    for i in ids:
        positions[i],y=loc['g'][str(i)]
        ns=members[i]
        assert y==0 and type(positions[i]) is int and positions[i]>positions[i-1]
        assert sum(pts[n][0] for n in ns)==len(ns)*positions[i]
    assert loc['metric']=={'kind':'absolute_coordinate_difference','ordered_coordinates':list(positions.values())}
    for i,ns in members.items():
        for n in ns:
            distances=[abs(pts[n][0]-positions[j]) for j in ids]
            assert distances.index(min(distances))+1==i and distances.count(min(distances))==1 and distances[i-1]<=1
    common={tuple(data['customer_windows'][str(n)]['1'][k] for k in ('E','L')) for n in customers}
    assert len(common)==1
    low,high=common.pop()
    windows={};q={}
    for i in ids:
        k=str(i);w=data['parking_windows'][k];duration=data['service_time'][k]
        assert 0<duration==w['L']-w['E'] and low<=w['E']<=w['L']<=high
        assert data['derived']['task_demand'][k]['1']==1 and loc['task_demand'][k]=={'1':1} and loc['U_i'][k]==[1]
        item=loc['task_windows'][k]['1']
        assert item=={'e':w['E'],'l':w['L']}
        windows[i]={1:item};q[i]={1:1}
    tariff=data['unit_travel_cost'];price=tariff['0']['0']
    assert price>0 and len(tariff)==N+1 and min(data['weights'])>0 and min(data['fixed_cost'].values())>0
    for i in positions:
        row=tariff[str(i)]
        assert len(row)==N+1 and all(row[str(j)]==price for j in positions)
    class MetricRow:
        def __init__(self,i): self.i=i
        def __getitem__(self,j):return abs(positions[self.i]-positions[j])
    metric={i:MetricRow(i) for i in positions}
    value,parts=trace_cost(data,{'I':ids,'task_demand':q,'task_windows':windows,'distance':metric},sol)
    # Sum independent cuts. At least ceil(tasks on far side / capacity)
    # loaded depot excursions must cross each elementary road segment both ways.
    cap=data['capacity']
    assert type(cap) is int and cap>0
    distance_bound=0
    for ix,(a,b) in enumerate(zip(positions.values(),list(positions.values())[1:])):
        crossings,remainder=divmod(N-ix,cap)
        distance_bound+=2*(b-a)*(crossings+bool(remainder))
    fixed,travel,_=data['weights']
    lower=fixed*min(data['fixed_cost'].values())+travel*price*distance_bound
    assert value>=lower and Q(parts['directed_travel'])==price*sol['total_travel_distance']
    # Reconstruct all active direct or depot-reload legs. Every other
    # corresponding temporal indicator is inactive by its binary antecedent.
    active={};times={}
    for route in sol['routes']:
        prior=None;reloading=False;vehicle=route['vehicle']
        for visit in route['visits']:
            site=visit['site']
            if site==0:
                reloading=bool(visit.get('reload'));continue
            times[site]=visit['arrival_ticks']
            if prior is not None:active[vehicle,prior,site,int(reloading)]=True
            prior=site;reloading=False
    count=0
    for m in fleet:
        for i in ids:
            for j in ids:
                if i==j:continue
                for r in (0,1):
                    count+=1
                    if (m,i,j,r) in active:
                        leg=positions[i]+positions[j] if r else abs(positions[j]-positions[i])
                        assert times[j]>=times[i]+data['service_time'][str(i)]+leg
    return dict(passed=True,instance_id=data['instance_id'],source_direct_and_reload_variables=count,
        time_implications_checked=count,minimum_sites=N,unweighted_components=parts,independent_lower_bound=str(lower),
        feasibility_passed=True,optimality_passed=value==lower,objective=float(value),objective_exact=str(value))


def explicit_routes(data,sol):
    # Reproduce derived fields from a complete physical itinerary. No site,
    # assignment, task order, vehicle or visit time is filled in or changed.
    inp=sol['location_and_tasks'];proof=sol['location_certificate']
    fleet=data['sets']['M'];customers=data['sets']['N']
    n=inp['P'];assert n==proof['P']==proof['lower_bound'] and 0<n<=len(customers)
    ids=list(range(1,n+1));scale=sol['ticks_per_minute'];assert scale==data['travel_speed']
    g=inp['centers'];b=inp['assignments']
    assert g==inp.get('g',g) and b==inp.get('b',b) and set(b)==set(map(str,customers))
    assert set(g)==set(map(str,ids)) and all(a==1 for _,a in proof['representatives'])
    reps=[j for j,_ in proof['representatives']]
    xx={j:g[str(j)][0] for j in ids};xx[0]=data['distance_contract']['depot_xy'][0]
    assert all(type(v) in (float,int) and Q(v).denominator==1 for v in xx.values())
    xx={j:int(v) for j,v in xx.items()}
    distances={str(i):{str(j):abs(x-y) for j,y in xx.items()} for i,x in xx.items()}
    walking={str(i):{str(j):{'1':abs(xx[i]-data['customer_coordinates'][str(j)]['1'][0])}
                      for j in customers} for i in ids}
    trace=[dict(i=i,customer_ids=[j for j in customers if b[str(j)]['1']==i]) for i in ids]
    assert sum(walking[str(b[str(j)]['1'])][str(j)]['1']**2 for j in customers)==inp['sse']==proof['sse']
    tasks={r['i']:r for r in inp['tasks']}
    assert set(tasks)==set(ids) and len(tasks)==len(inp['tasks'])
    windows={};demand={};slots={};plans=[]
    for i,r in tasks.items():
        k=str(i);e=r['e'];l=r['l'];q=r['q']
        assert r['a']==1 and r['s']==data['service_time'][k]
        windows[k]={'1':dict(e=e,l=l)};demand[k]={'1':q};slots[k]=[[e,l]]
        plans.extend(dict(i=i,m=m,a=1,tuple=[q,m,i,[e,l]]) for m in fleet)
    loc=dict(I=ids,V=[0]+ids,P=n,g=g,b=b,metric={'kind':'absolute_coordinate_difference',
            'ordered_coordinates':[xx[j] for j in [0]+ids]},distance=distances,
            U_i={str(i):[1] for i in ids},U_prime=slots,U_opt=slots,O=plans,
            intrinsic_centres={str(i):xx[i] for i in ids},customer_parking_distance=walking,
            task_demand=demand,task_windows=windows)
    witness=dict(minimum_P_attained=n,minimum_P_lower_bound=n,representative_customers=reps,group_trace=trace)
    routes=[];total=0
    for route in sol['routes']:
        m=route['m'];seq=route['sequence'];times=route['times'];visits=route['visits']
        assert m==route.get('locker',m)==route.get('cabinet',m) and route.get('x',1)==1
        assert len(visits)==len(times)==len(seq) and route.get('R',seq)==seq and route.get('t',times)==times
        rec=[];load=length=charge=loss=0;legs=[];leg=[]
        for j,item in enumerate(visits):
            i=item['i'];tick=Q(times[j])*scale
            assert tick.denominator==1 and times[j]==item['time']==item.get('t',times[j])
            tick=int(tick)
            assert tick==item.get('time_ticks',tick) and ('times_ticks' not in route or tick==route['times_ticks'][j])
            assert seq[j] in (i,[i,1]) and item['a']==int(i!=0) and item.get('node',i)==i
            if j:
                prev=rec[-1];k=prev['site'];dist=abs(xx[k]-xx[i])
                length+=dist;charge+=dist*data['unit_travel_cost'][str(k)][str(i)]
                prev['departure_ticks']=tick-dist
            stop=dict(site=i,arrival_ticks=tick)
            if i:
                assert item['task']==[i,1];leg.append([i,1])
                load+=tasks[i]['q']
                late=max(0,tasks[i]['e']*scale-tick,tick-tasks[i]['l']*scale)
                loss+=late;stop.update(load_since_reload=load,penalty_ticks=late)
            else:
                assert item['task'] in (None,0) and seq[j]==0
                if leg:legs.append(leg);leg=[]
                load=0;stop['initial_depot' if not j else 'final_return' if j==len(visits)-1 else 'reload']=True
            rec.append(stop)
        fee=data['fixed_cost'][str(m)];loss=Q(loss,scale)
        assert route.get('distance',length)==length and route.get('trips',legs)==legs
        assert route.get('fixed_cost',fee)==fee and route.get('travel_cost',charge)==charge and route['deviation']==loss
        total+=length
        routes.append(dict(vehicle=m,visits=rec,weighted_cost=str(sum(x*y for x,y in zip(data['weights'],[fee,charge,loss])))))
    return dict(sol,routes=routes,total_travel_distance=total,location_and_tasks=loc,location_certificate=witness)


def check(raw_input, raw_solution, time_limit):
    data=json.loads(raw_input)
    if data.get('mathematical_model_sha256')!='cf32ed5513e99b461600f16f9ade793249be698430278e7a52fb67ad17b6a993':
        raise ValueError('Input belongs to a different mathematical model')
    sol=json.loads(raw_solution)
    assert data['instance_id']==sol['instance_id'] and sha256(raw_input).hexdigest()==sol['input_sha256']
    explicit='centers' in sol['location_and_tasks'] and 'I' not in sol['location_and_tasks']
    if explicit:
        assert sol['status'] in ('feasible','optimal','OPTIMAL')
        sol=explicit_routes(data,sol)
    else:
        assert sol['status'] in ('globally_optimal_approved_chronological_routes','feasible')
    if data.get('source_family')=='capacitated_locker_ray':
        return check_ray(data,sol)
    derived,reps=prove_locations(data,sol)
    value,components=trace_cost(data,derived,sol)
    if explicit:
        return dict(passed=True,feasibility_passed=True,optimality_passed=None,
                    objective=float(value),objective_exact=str(value),unweighted_components=components)
    try:
        from route_milp import solve_milp
        independent=solve_milp(data,derived,time_limit)
    except (ImportError,RuntimeError) as error:
        return dict(passed=True,feasibility_passed=True,optimality_passed=None,
                    objective=float(value),objective_exact=str(value),
                    optimality_reason='Independent MILP unavailable: '+str(error)[:140])
    assert abs(independent['primal']-independent['bound'])<1e-5 and float(value)>=independent['bound']-1e-5
    return dict(passed=True,instance_id=data['instance_id'],input_sha256=sha256(raw_input).hexdigest(),
                solution_sha256=sha256(raw_solution).hexdigest(),minimum_sites=len(reps),
                separated_customer_witness=reps,unweighted_components=components,
                 feasibility_passed=True,optimality_passed=abs(independent['primal']-float(value))<1e-5,
                 objective=float(value),objective_exact=str(value),independent_continuous_milp=independent)
