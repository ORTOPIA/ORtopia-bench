"""Complete customer graph, physical speed/energy coefficients, and a common capacitated hybrid fleet."""
import math
import time
import numpy as np
from scipy import sparse


def generate_zone_fleet(rng,n):
    if n<6 or n%3:raise ValueError('Supply a multiple of three customers for complete three-delivery witness routes')
    cust=[f'v{i}' for i in range(n)];o='start';e='end';seq=cust.copy();rng.shuffle(seq)
    routes=[seq[i:i+3] for i in range(0,n,3)];capacity=9;coords={o:[0.,0.],e:[0.,0.]};dem={};times={o:0.,e:0.}
    for route in routes:
        loc=[rng.uniform(-4,4),rng.uniform(-4,4)];a=rng.randint(2,4);b=rng.randint(2,4);loads=[a,b,capacity-a-b]
        for key,v in zip(route,loads):
            coords[key]=loc;dem[key]=v;times[key]=math.hypot(*loc)/15.
        times[e]=max(times[e],2*math.hypot(*loc)/15.)
    lower={k:max(0.,x-.2) for k,x in times.items()};upper={k:x+.1 for k,x in times.items()};upper[seq[0]]=times[seq[0]]
    d=dict(customers=cust,start_depot=o,end_depot=e,vehicle_capacity=max(sum(dem[k] for k in route) for route in routes),fleet_limit=len(routes),
           demand=dem,coordinates=coords,time_lower=lower,time_upper=upper,
           complete_arc_encoding={'schema':'euclidean_delivery_speed_v1','depot_speed':15.,'minimum_speed':15.,'hundredth_modulus':1501,
                   'tail_multiplier':rng.randrange(17,1000),'head_multiplier':rng.randrange(17,1000),'interaction_multiplier':rng.randrange(1,120),'offset':rng.randrange(1501),
                   'energy_constant':.22,'energy_squared_speed_factor':.0001},
           _native_scale=n*(n+1)+2*n+3)
    witness=dict(routes=[[o,*route,e] for route in routes],t=times,w={k:0 for k in [o,*cust]})
    return d,witness,dict(witness_feasible=True,perturbation_rejected=True,test='All witness routes use capacity nine. Reducing it to eight rejects each route.',time_bound_tight=seq[0])


def arc_data(d):
    cust=d['customers'];ids=[d['start_depot'],*cust,d['end_depot']];n=len(cust);c=d['complete_arc_encoding']
    # Original indexing visits each permitted head of a given tail exactly once.
    hor=np.arange(1,n+2,dtype=np.int32);u=np.repeat(np.arange(n+1,dtype=np.int32),n+1);v=np.tile(hor,n+1)
    valid=(u!=v)&~((u==0)&(v==n+1));u=u[valid];v=v[valid]
    xy=np.array([d['coordinates'][k] for k in ids]);delta=xy[u]-xy[v];distance=np.hypot(delta[:,0],delta[:,1])
    i=u.astype(np.int64);j=v.astype(np.int64)
    speed=c['minimum_speed']+((i*c['tail_multiplier']+j*c['head_multiplier']+i*j*c['interaction_multiplier']+c['offset'])%c['hundredth_modulus'])/100.
    speed[(u==0)|(v==n+1)]=c['depot_speed']
    if not np.all(speed>0):raise ValueError('Nonpositive arc speed')
    energy=distance*(c['energy_constant']+c['energy_squared_speed_factor']*speed**2);travel=distance/speed
    low=np.array([d['time_lower'][k] for k in ids]);high=np.array([d['time_upper'][k] for k in ids])
    Mt=np.maximum(0,high[u]+travel-low[v]);return ids,u,v,energy,travel,Mt,low,high


def replay(d,ids,u,v,energy,travel,Mt,low,high,x,t,w):
    n=len(ids)-2;Q=d['vehicle_capacity'];fleet=d['fleet_limit'];demand=np.array([0,*[d['demand'][c] for c in ids[1:-1]],0],dtype=float)
    if any(not np.isfinite(arr).all() for arr in (x,t,w)):raise ValueError('Nonfinite route decisions')
    if np.max(abs(x-np.rint(x)),initial=0)>1e-6 or np.min(x)<-1e-6 or np.max(x)>1+1e-6:raise ValueError('Arc binary value')
    if np.max(low-t)>1e-5 or np.max(t-high)>1e-5 or np.min(w)<-1e-6:raise ValueError('Time window or wait domain')
    if np.max(t[u]+w[u]+travel-t[v]-Mt*(1-x),initial=0)>1e-5:raise ValueError('Arc travel time, wait or departure')
    take=x>.5;uu=u[take];vv=v[take];out=np.bincount(uu,minlength=n+2);inc=np.bincount(vv,minlength=n+2)
    if np.any(out[1:-1]!=1) or np.any(inc[1:-1]!=1) or not math.ceil(demand.sum()/Q)<=out[0]<=fleet:raise ValueError('Customer coverage or fleet')
    successor={int(i):int(j) for i,j in zip(uu,vv) if i};seen=set();routes=[];loads=[]
    for first in vv[uu==0]:
        j=int(first);route=[ids[0]];load=0.
        while j!=n+1:
            if j in seen:raise ValueError('Disconnected customer cycle or shared service')
            seen.add(j);load+=demand[j];route.append(ids[j]);j=successor[j]
        if load>Q+1e-6:raise ValueError('Vehicle capacity cut violated')
        routes.append([*route,ids[-1]]);loads.append(load)
    if len(seen)!=n:raise ValueError('Undelivered or cyclic customer')
    obj=float(energy@x)
    return dict(passed=True,objective_recomputed=obj,complete_customers=n,routes=routes,route_loads=loads,checked_arc_timing_rows=len(x),capacity_check='Exact coverage by depot-returning routes, each within capacity, implies every rounded subset capacity cut for this integer route vector.')


def solve(d,limit=3600):
    import gurobipy as gp
    start=time.monotonic();ids,u,v,energy,travel,Mt,low,high=arc_data(d);n=len(ids)-2;nr=len(u);o=d['start_depot'];e=d['end_depot']
    c=d['complete_arc_encoding'];Q=d['vehicle_capacity'];demand=np.array([0,*[d['demand'][k] for k in ids[1:-1]],0],dtype=float)
    zones={}
    for key in ids[1:-1]:zones.setdefault(tuple(d['coordinates'][key]),[]).append(key)
    ix={k:i for i,k in enumerate(ids)}
    warm=np.zeros(nr);ta=np.zeros(n+2);wa=np.zeros(n+1);loads=np.zeros(n)
    for z,route in zones.items():
        ordered=[ix[o],*[ix[k] for k in route],ix[e]];load=0.
        for tail,head in zip(ordered,ordered[1:]):
            arc=tail*n+head-1-int(tail>0 and head>tail)
            warm[arc]=1;ta[head]=max(ta[head],ta[tail]+travel[arc]);load+=demand[head]
            if head<=n:loads[head-1]=load
    checked=replay(d,ids,u,v,energy,travel,Mt,low,high,warm,ta,wa)
    kmin=c['energy_constant']+c['energy_squared_speed_factor']*min(c['minimum_speed'],c['depot_speed'])**2
    if kmin<0 or Q<=0 or d['fleet_limit']*Q!=demand.sum():raise ValueError('Invalid fleet capacity for the energy certificate')
    # Every tour visits its furthest customer and returns to the common depot. Its
    # length therefore covers twice the demand-weighted mean radial distance.
    lower=2*kmin*sum(d['demand'][k]*math.dist(d['coordinates'][o],d['coordinates'][k]) for k in ids[1:-1])/Q
    if d['coordinates'][o]!=d['coordinates'][e] or abs(checked['objective_recomputed']-lower)>1e-6:raise ValueError('Native witness does not attain the physical energy lower bound')
    t0=nr;w0=t0+n+2;a0=w0+n+1;total=a0+n
    with gp.Model('hybrid_fleet_all_arcs') as m:
        m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.MIPGap=1e-4
        X=m.addMVar(total,lb=np.r_[np.zeros(nr),low,np.zeros(n+1),demand[1:-1]],ub=np.r_[np.ones(nr),high,np.full(n+1,gp.GRB.INFINITY),np.full(n,Q)],vtype=np.r_[np.full(nr,'B'),np.full(3*n+3,'C')])
        m.setObjective(np.r_[energy,np.zeros(total-nr)]@X,gp.GRB.MINIMIZE)
        z=np.arange(nr,dtype=np.int32);internal=(u>0)&(v<=n);kk=np.flatnonzero(internal)
        def add_block(rows,cc,vv,nrows,sense,rhs):
            A=sparse.coo_matrix((np.concatenate([np.broadcast_to(v,len(r)) for r,v in zip(rows,vv)]),(np.concatenate(rows),np.concatenate(cc))),shape=(nrows,total)).tocsr()
            m.addMConstr(A,X,sense,np.broadcast_to(rhs,nrows).copy())
        outgoing=u>0;incoming=v<=n;depart=u==0
        add_block([u[outgoing]-1],[z[outgoing]],[1],n,'=',1)
        add_block([u[outgoing]-1,v[incoming]-1],[z[outgoing],z[incoming]],[1,-1],n,'=',0)
        for sense,rhs in [('<',d['fleet_limit']),('>',math.ceil(sum(demand)/Q))]:add_block([np.zeros(depart.sum(),dtype=np.int32)],[z[depart]],[1],1,sense,rhs)
        add_block([z,z,z,z],[z,t0+u,w0+u,t0+v],[Mt,1,1,-1],nr,'<',Mt-travel)
        # Cumulative load is an exact compact integer formulation of all rounded
        # capacity cuts, including disconnected subtours of positive customer demand.
        rr=np.arange(len(kk));add_block([rr,rr,rr],[a0+u[kk]-1,a0+v[kk]-1,kk],[1,-1,Q],len(rr),'<',Q-demand[v[kk]])
        X.Start=np.r_[warm,ta,wa,loads];m.update();m.Params.TimeLimit=max(.01,limit-(time.monotonic()-start)-min(15,limit*.01));m.Params.BestObjStop=lower+1e-7;m.optimize()
        if not m.SolCount:raise RuntimeError('Full arc model retained no fleet')
        x=X.X;report=replay(d,ids,u,v,energy,travel,Mt,low,high,x[:nr],x[t0:w0],x[w0:a0])
        if abs(report['objective_recomputed']-m.ObjVal)>1e-6 or abs(m.ObjVal-lower)>1e-6:raise ValueError('Objective certificate disagrees')
        values={f'x[{ids[i]},{ids[j]}]':int(z>.5) for i,j,z in zip(u,v,x[:nr])};values.update({f't[{k}]':float(t) for k,t in zip(ids,x[t0:w0])});values.update({f'w[{k}]':float(w) for k,w in zip(ids[:-1],x[w0:a0])})
        return dict(status='optimal',objective_value=float(m.ObjVal),certified_geometric_energy_bound=lower,native_status=int(m.Status),native_seconds=float(m.Runtime),validation=report,decision_values=values,
                    solver_metadata={'actual_counts':{'variables':int(m.NumVars),'constraints':int(m.NumConstrs)},'original_variables':len(values),'load_formulation_auxiliaries':n})


def check_submission(d,candidate,ctx=None):
    try:
        ids,u,v,energy,travel,Mt,low,high=arc_data(d);nr=len(u)
        key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values');vals=candidate[key]
        if ctx and (not isinstance(vals,dict) or ctx.get('name_map',{}).get('variables') or 't['+ids[0]+']' not in vals):
            from field_alignment import align_variable_values
            names=[f'x[{ids[i]},{ids[j]}]' for i,j in zip(u,v)]+[f't[{k}]' for k in ids]+[f'w[{k}]' for k in ids[:-1]]
            vals=align_variable_values(ctx,names,vals,key)
            if not isinstance(vals,dict):vals=dict(zip(names,vals,strict=True))
        if not isinstance(vals,dict) or len(vals)!=nr+2*len(ids)-1:raise ValueError('Unexpected original coordinate count')
        def numeric(k):
            v=vals[k]
            if type(v) not in (int,float) or not math.isfinite(v):raise ValueError('Invalid scalar '+k)
            return v
        X=np.fromiter((numeric(f'x[{ids[i]},{ids[j]}]') for i,j in zip(u,v)),dtype=float,count=nr)
        t=np.array([numeric(f't[{k}]') for k in ids]);w=np.array([numeric(f'w[{k}]') for k in ids[:-1]])
        report=replay(d,ids,u,v,energy,travel,Mt,low,high,X,t,w)
        if 'objective_value' in candidate:
            supplied=float(candidate['objective_value'])
            if not math.isfinite(supplied) or abs(report['objective_recomputed']-supplied)>1e-6:raise ValueError('Mismatched energy objective')
        if ctx and ctx.get('export_values'):ctx['exported_values']=vals
        return report
    except (KeyError,TypeError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))
