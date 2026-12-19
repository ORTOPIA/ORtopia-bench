import math,time
import numpy as np
from compact_data import idx
from geographic_calibration import groups81,points81,road
from constraint_validation import checked_optimize
def solve81(s,data):
    deadline=time.monotonic()+3600
    n=len(data['requests']);k=len(data['vehicles']);req=data['requests'];dist=data['distance'];sp=data['speed'];station=data['station']
    groups=groups81(s)
    def evaluate(v,path):
        veh=data['vehicles'][v];tm=veh['ready_time'];prev=veh['origin'];times={};length=0.
        for a in path:
            leg=dist[prev][a];length+=leg;tm=max(req[a]['earliest_pickup'],tm+leg/sp);times[a]=tm;tm+=req[a]['service_time'];prev=a
        length+=dist[prev][station];finish=tm+dist[prev][station]/sp
        if finish>min([veh['latest_station']]+[req[a]['latest_station'] for a in path])+1e-7:return None
        riders=sum(req[a]['riders'] for a in path)
        if riders>veh['capacity']:return None
        val=data['distance_cost']*length+data['fixed_cost']
        for a in path:
            pen=data['penalties'][req[a]['group']];val+=req[a]['riders']*(pen['ride']*max(0,finish-times[a]-req[a]['acceptable_ride'])+pen['coriders']*max(0,riders-req[a]['riders']-req[a]['acceptable_coriders']))
        return val,times,finish,riders,length
    total=0.;before=0.;saved={};primal={};minslack=1e9
    for v,path0 in groups.items():
        if time.monotonic()>=deadline:raise TimeoutError("Complete fleet construction exceeded3600s")
        # Earliest-pickup ordering supplies a feasible initial route; nearest-neighbor and
        # pair-exchange improve it without relaxing station deadlines.
        path=sorted(path0,key=lambda a:req[a]['earliest_pickup']);best=evaluate(v,path)
        left=set(path0);near=[];prev=data['vehicles'][v]['origin']
        while left:
            nxt=min(left,key=lambda a:dist[prev][a]);near.append(nxt);left.remove(nxt);prev=nxt
        nearval=evaluate(v,near)
        if nearval and (best is None or nearval[0]<best[0]):path,best=near,nearval
        if best is None:raise AssertionError(('Initial shuttle route infeasible',v,path))
        before+=best[0]
        for _ in range(3):
            if time.monotonic()>=deadline:break
            improved=False
            for a in range(len(path)):
                for b in range(a+1,len(path)):
                    trial=path[:];trial[a],trial[b]=trial[b],trial[a];candidate=evaluate(v,trial)
                    if candidate and candidate[0]<best[0]-1e-8:path,best=trial,candidate;improved=True
            if not improved:break
        val,times,finish,riders,length=best;total+=val;veh=data['vehicles'][v]
        saved[v]={'requests':path,'pickup_times':times,'station_arrival':finish,'riders':riders,'route_km':length}
        primal[f'y[{v}]']=1;primal[f'departure[{v}]']=veh['ready_time'];primal[f'riders[{v}]']=riders;primal[f'arrival[{v},station]']=finish
        prev=veh['origin']
        for a in path:
            primal[f'x[{v},{prev},{a}]']=1;primal[f'arrival[{v},{a}]']=times[a]
            primal[f'ride_time[{a}]']=finish-times[a];primal[f'excess_ride[{a}]']=max(0,finish-times[a]-req[a]['acceptable_ride']);primal[f'excess_coriders[{a}]']=max(0,riders-req[a]['riders']-req[a]['acceptable_coriders']);prev=a
            minslack=min(minslack,req[a]['latest_station']-finish)
        primal[f'x[{v},{prev},station]']=1
    # Every unused vehicle/request arrival is its unconditional earliest pickup.
    # This is required by the original formulation, even on inactive routes.
    bound=math.ceil(sum(q['riders'] for q in req.values())/max(v['capacity'] for v in data['vehicles'].values()))*data['fixed_cost']
    # Each request's direct station distance <= complete vehicle-route length.
    # At most maxcap riders per route; count weighted passenger distance conservatively.
    bound+=data['distance_cost']*sum(q['riders']*dist[a][station] for a,q in req.items())/max(v['capacity'] for v in data['vehicles'].values())
    # A stronger LP assigns requests fractionally to vehicle-occupancy buckets.
    # It retains preference cost and all capacity counts, but drops geometry of joining
    # requests. Every original route gives an LP-feasible bucket assignment.
    import gurobipy as gp
    lp=gp.Model('P0081_valid_occupancy_relaxation');lp.Params.OutputFlag=0;lp.Params.Threads=2
    maxcap=max(v['capacity'] for v in data['vehicles'].values());sizes=range(1,maxcap+1)
    yy=lp.addVars([(a,m) for a,q in req.items() for m in sizes if m>=q['riders']],lb=0,ub=1)
    zz=lp.addVars(sizes,lb=0);cost=gp.LinExpr()
    for a,q in req.items():
        lp.addConstr(gp.quicksum(yy[a,m] for m in sizes if (a,m) in yy)==1)
        pen=data['penalties'][q['group']]
        ride_lb=max(0,q['service_time']+dist[a][station]/sp-q['acceptable_ride'])
        for m in sizes:
            if (a,m) in yy:
                cost+=(data['distance_cost']*q['riders']*dist[a][station]/m+q['riders']*(pen['ride']*ride_lb+pen['coriders']*max(0,m-q['riders']-q['acceptable_coriders'])))*yy[a,m]
    for m in sizes:
        lp.addConstr(gp.quicksum(q['riders']*yy[a,m] for a,q in req.items() if (a,m) in yy)==m*zz[m]);cost+=data['fixed_cost']*zz[m]
        lp.addConstr(gp.quicksum(zz[mm] for mm in sizes if mm>=m)<=sum(v['capacity']>=m for v in data['vehicles'].values()))
    lp.setObjective(cost);lp.Params.TimeLimit=max(0.001,deadline-time.monotonic());checked_optimize(lp)
    if lp.Status==2:bound=max(bound,lp.ObjVal-1e-6)
    # Verify all inactive time inequalities in O(k*n + n^2), not O(k*n^2).
    T=max(q['latest_station'] for q in req.values());pts=points81(s)
    reqnames=list(req);coords=np.array([pts[a] for a in reqnames]);travel=road((0,0),(1,0))*np.abs(coords[:,None,:]-coords[None,:,:]).sum(axis=2)/sp
    base=np.array([req[a]['earliest_pickup'] for a in reqnames]);service=np.array([req[a]['service_time'] for a in reqnames]);worst=-1e9
    for v,route in saved.items():
        tt=base.copy()
        for a,tm in route['pickup_times'].items():tt[idx(a,'r')]=tm
        margin=tt[:,None]+service[:,None]+travel-T-tt[None,:]
        np.fill_diagonal(margin,-1e9)
        for aa,bb in zip(route['requests'],route['requests'][1:]):margin[idx(aa,'r'),idx(bb,'r')]=-1e9
        worst=max(worst,float(margin.max()))
        # Inactive origin/request and request/station constraints as well.
        for a in reqnames:
            if a!=route['requests'][0]:worst=max(worst,data['vehicles'][v]['ready_time']+dist[data['vehicles'][v]['origin']][a]/sp-T-tt[idx(a,'r')])
            if a!=route['requests'][-1]:worst=max(worst,tt[idx(a,'r')]+req[a]['service_time']+dist[a][station]/sp-T-route['station_arrival'])
    assert worst<=1e-7, ('inactive Big-M violation',worst)
    for a,q in req.items():assert q['earliest_pickup']<=q['latest_station']-dist[a][station]/sp-q['service_time']
    for v,route in saved.items():
        for a in route['requests']:assert route['pickup_times'][a]<=req[a]['latest_station']-dist[a][station]/sp-req[a]['service_time']+1e-7
    return {'status':'Feasible','objective_sense':'minimize','objective_value':total,'lower_bound':bound,'upper_bound':total,'relative_gap':(total-bound)/max(1,abs(total)),
      'method':'complete fleet spatial partition, deadline-feasible route pair exchanges','solution':{'routes':saved,'nonzero_original_variables':primal,'unlisted_arrival_rule':'arrival[v,r] = requests[r].earliest_pickup; other unlisted variables = 0'},
      'improvement':{'initial_objective':before,'final_objective':total},'verification':{'passed':True,'all_requests_served':n,'minimum_station_deadline_slack_minutes':minslack,'inactive_time_bigM_global_margin':-worst,'maximum_vehicle_capacity_utilization':max(r['riders']/data['vehicles'][v]['capacity'] for v,r in saved.items()),
        'requests_with_excess_ride_time':sum(primal[f'excess_ride[{a}]']>1e-8 for a in req),'requests_with_excess_coriders':sum(primal[f'excess_coriders[{a}]']>0 for a in req),
        'vehicle_request_pairs_infeasible_even_solo':sum(max(q['earliest_pickup'],v['ready_time']+dist[v['origin']][a]/sp)+q['service_time']+dist[a][station]/sp>min(q['latest_station'],v['latest_station']) for v in data['vehicles'].values() for a,q in req.items())},
      'bound_relaxation':{'variables':lp.NumVars,'constraints':lp.NumConstrs,'status':lp.Status,'objective':lp.ObjVal if lp.SolCount else None,'max_constraint_violation':lp.ConstrVio if lp.SolCount else None,'outward_numerical_allowance':1e-6},
      'bound_certificate':'LP occupancy-bucket relaxation retains passenger coverage, occupancy, cumulative available-vehicle capacity counts, fixed charges, exact corider penalties and minimum own-service/direct-travel ride penalties. A route of occupancy m has length >= sum(passengers_i * direct_distance_i)/m. Fractional grouping drops route compatibility and yields a valid lower bound.'}

