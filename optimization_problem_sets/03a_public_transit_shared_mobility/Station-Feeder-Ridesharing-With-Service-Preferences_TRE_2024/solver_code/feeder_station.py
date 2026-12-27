def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

"""Single-station feeder model. Vehicle assignment, routing, and service preferences share one fleet."""
def feeder_arrays(d):
    import numpy as np
    req=d['requests'];veh=d['vehicles'];keys=list(req);fleet=list(veh);n=len(keys);k=len(fleet);station=d['station']
    def vr(field):return np.asarray([float(veh[v][field]) for v in fleet])
    def rr(field):return np.asarray([float(req[r][field]) for r in keys])
    dist=d['distance'];raw=np.asarray([[dist[r][j] for j in keys+[station]] for r in keys],float)
    org=np.asarray([[dist[veh[v]['origin']][j] for j in keys] for v in fleet],float)
    if d['speed']<=0 or np.any(raw<0) or np.any(org<0):raise ValueError('Invalid travel data')
    p=rr('riders');cap=vr('capacity');T=max(rr('latest_station'));speed=d['speed']
    ride=np.asarray([d['penalties'][req[r]['group']]['ride'] for r in keys]);co=np.asarray([d['penalties'][req[r]['group']]['coriders'] for r in keys])
    src=np.r_[np.full(n,-1),np.repeat(np.arange(n),n)].astype(np.int32);dst=np.tile(np.arange(n,dtype=np.int32),n+1);dst[n:]+=dst[n:]>=src[n:]
    return dict(keys=keys,fleet=fleet,origin=[veh[v]['origin'] for v in fleet],station=station,n=n,k=k,src=src,dst=dst,raw=raw,org=org,service=rr('service_time'),p=p,cap=cap,ready=vr('ready_time'),end=vr('latest_station'),earliest=rr('earliest_pickup'),latest=rr('latest_station'),T=T,speed=speed,accepted=rr('acceptable_ride'),acceptable=rr('acceptable_coriders'),ride=ride,co=co,distance_cost=d['distance_cost'],fixed_cost=d['fixed_cost'])

def feeder_schedule(a,k,route):
    import numpy as np
    n=a['n'];T=a['T'];s=a['service'];sp=a['speed'];dist=a['raw']/sp;origin=a['org'][k]/sp
    if sum(a['p'][route])>a['cap'][k]+1e-8:return
    dt=a['ready'][k];arrival=np.r_[np.maximum(a['earliest'],dt+origin-T),0.]
    for j in range(n+2):
        old=arrival.copy()
        arrival[:-1]=np.maximum(arrival[:-1],np.max(old[:n,None]+s[:,None]+dist[:,:n]-T,axis=0))
        arrival[-1]=max(arrival[-1],float(max(old[:-1]+s+dist[:,-1]-T)))
        t=dt
        for h,i in enumerate(route):
            t=max(arrival[i],t+(origin[i] if h==0 else s[route[h-1]]+dist[route[h-1],i]));arrival[i]=t
        if route:arrival[-1]=max(arrival[-1],t+s[route[-1]]+dist[route[-1],-1])
        if np.max(arrival-old)<1e-9:break
    if np.any(arrival[:-1]>a['latest']-dist[:,-1]-s+1e-7) or arrival[-1]>a['end'][k]+1e-7 or (route and arrival[-1]>min(a['latest'][route])+1e-7):return
    return arrival

def feeder_route_heuristic(a,routes):
    import numpy as np
    def score(k,r):
        if sum(a['p'][r])>a['cap'][k] or not r:return float('inf') if r else 0.
        t=a['ready'][k];at={};length=a['org'][k,r[0]]+sum(a['raw'][i,j] for i,j in zip(r,r[1:]))+a['raw'][r[-1],-1]
        for h,i in enumerate(r):t=max(a['earliest'][i],t+(a['org'][k,i] if h==0 else a['raw'][r[h-1],i])/a['speed']);at[i]=t;t+=a['service'][i]
        end=t+a['raw'][r[-1],-1]/a['speed']
        if end>min(a['end'][k],min(a['latest'][r]))+1e-8:return float('inf')
        riders=sum(a['p'][r]);return a['distance_cost']*length+a['fixed_cost']+sum(a['p'][i]*(a['ride'][i]*max(0,end-at[i]-a['accepted'][i])+a['co'][i]*max(0,riders-a['p'][i]-a['acceptable'][i])) for i in r)
    base=[list(r) for r in routes];values=[score(k,r) for k,r in enumerate(base)]
    for k,r in enumerate(base):
        if score(k,r[::-1])<values[k]:base[k]=r[::-1];values[k]=score(k,base[k])
    for sweep in range(3):
        changed=False
        for k,left in enumerate(base):
            for l in range(k):
                left=base[k];right=base[l];best=values[k]+values[l];found=None
                for i in range(len(left)):
                    for j in range(len(right)):
                        if a['p'][left[i]]!=a['p'][right[j]]:continue
                        u=left.copy();v=right.copy();u[i],v[j]=v[j],u[i]
                        ru=min((u,u[::-1]),key=lambda r:score(k,r));rv=min((v,v[::-1]),key=lambda r:score(l,r));cu=score(k,ru);cv=score(l,rv)
                        if cu+cv<best-1e-8:found=(ru,rv,cu,cv);best=cu+cv
                if found:
                    base[k],base[l],values[k],values[l]=found;changed=True
        if not changed:break
    return base

def feeder_make_point(a,routes):
    import numpy as np
    k=a['k'];n=a['n'];names=a['keys'];fleet=a['fleet'];w=[];seen=set();total=0.;ride=np.zeros(n);excess=np.zeros(n);cor=np.zeros(n)
    for v,route in enumerate(routes):
        if any(i in seen or not 0<=i<n for i in route) or len(set(route))!=len(route):raise ValueError('Repeated or invalid pickup')
        seen.update(route);arr=feeder_schedule(a,v,route)
        if arr is None:raise ValueError('Route violates a station deadline or a pickup bound')
        passengers=sum(a['p'][route]);dt=a['ready'][v];distance=0.
        if route:distance=a['org'][v,route[0]]+sum(a['raw'][i,j] for i,j in zip(route,route[1:]))+a['raw'][route[-1],-1]
        total+=a['distance_cost']*distance+a['fixed_cost']*bool(route)
        for i in route:
            ride[i]=max(0.,arr[-1]-arr[i]);excess[i]=max(0.,ride[i]-a['accepted'][i]);cor[i]=max(0.,passengers-a['p'][i]-a['acceptable'][i])
        w.append(dict(route=[names[i] for i in route],arrival=arr.tolist(),departure=float(dt),riders=float(passengers),used=int(bool(route))))
    if len(w)!=k or len(seen)!=n:raise ValueError('Every request must be picked up once')
    total+=float(a['p']@(a['ride']*excess+a['co']*cor))
    return dict(vehicles=w,ride_time=ride.tolist(),excess_ride=excess.tolist(),excess_coriders=cor.tolist()),total

def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def feeder_check(d,candidate):
    return _check_reported_objective(candidate, _audit_feeder_check(d,candidate))


def _audit_feeder_check(d,candidate):
    import numpy as np
    try:
        a=feeder_arrays(d);n=a['n'];k=a['k'];keys=a['keys'];fleet=a['fleet'];station=a['station'];idx={r:i for i,r in enumerate(keys)};s=a['src'];e=a['dst'];size=len(s);T=a['T'];P=sum(a['p']);violation=0.;total=0.;coverage=np.zeros(n)
        dec=candidate.get('decision_values',candidate.get('variables'));point=candidate.get('feeder_schedule')
        if dec is not None:
            def global_family(name):return np.asarray([dec[f'{name}[{r}]'] for r in keys],float)
            ride=global_family('ride_time');z=global_family('excess_ride');co=global_family('excess_coriders')
        else:ride,z,co=(np.asarray(point[f],float) for f in ('ride_time','excess_ride','excess_coriders'))
        if any(v.shape!=(n,) for v in (ride,z,co)) or (dec is None and len(point['vehicles'])!=k):raise ValueError('Incorrect number of vehicles or passenger preference variables')
        def maxv(x):
            nonlocal violation
            vec=np.asarray(x,dtype=float)
            if not np.isfinite(vec).all():raise ValueError('Nonfinite decision')
            if vec.size:violation=max(violation,float(vec.max()))
        def integer(x):maxv(np.abs(x-np.rint(x)))
        maxv(-ride);maxv(-z);maxv(-co);integer(co);maxv(ride-a['accepted']-z)
        for v,label in enumerate(fleet):
            if dec is not None:
                nodes=keys+[station];orig=a['origin'][v]
                x=np.fromiter((dec[f'x[{label},{orig if i==-1 else keys[i]},{nodes[j]}]'] for i,j in zip(s,e)),float,count=size)
                arr=np.asarray([dec[f'arrival[{label},{j}]'] for j in nodes],float);dt=float(dec[f'departure[{label}]']);rho=float(dec[f'riders[{label}]']);use=float(dec[f'y[{label}]'])
            else:
                w=point['vehicles'][v];r=[idx[key] for key in w['route']];x=np.zeros(size);arr=np.asarray(w['arrival'],float);dt=float(w['departure']);rho=float(w['riders']);use=float(w['used'])
                if r:
                    x[r[0]]=1
                    for u,j in zip(r,r[1:]+[n]):
                        if j==u:raise ValueError('Self arc')
                        x[n+u*n+j-int(j>u)]=1
            if arr.shape!=(n+1,):raise ValueError('Incorrect arrival array')
            integer(x);maxv(-x);maxv(x-1);maxv(-arr);maxv(-dt);maxv(-rho);integer(rho);integer(use);maxv(-use);maxv(use-1)
            b=x[n:].reshape(n,n).sum(axis=1);incoming=np.bincount(e,weights=x,minlength=n+1);coverage+=b;maxv(abs(incoming[:-1]-b));maxv(abs(use-sum(x[:n])));maxv(abs(use-incoming[-1]));maxv(abs(rho-a['p']@b));maxv(rho-a['cap'][v]);maxv(rho-a['p']-a['acceptable']-P*(1-b)-co)
            maxv(a['earliest']-arr[:-1]);maxv(arr[:-1]-a['latest']+a['raw'][:,-1]/a['speed']+a['service']);maxv(arr[-1]-a['latest']-T*(1-b));maxv(arr[-1]-arr[:-1]-T*(1-b)-ride);maxv(arr[-1]-a['end'][v]);maxv(a['ready'][v]-dt)
            costs=np.r_[a['org'][v],a['raw'][s[n:],e[n:]]];times=np.r_[np.full(n,dt),arr[s[n:]]+a['service'][s[n:]]];maxv(times+costs/a['speed']-T*(1-x)-arr[e]);total+=a['distance_cost']*(costs@x)+a['fixed_cost']*use
        maxv(abs(coverage-1));total+=a['p']@(a['ride']*z+a['co']*co)
        return dict(passed=violation<=1e-5,method='all_source_arcs_pickup_and_nonpickup_times_vehicle_and_shared_station_preference_rows',objective_recomputed=float(total),max_violation=violation,variables=k*(size+n+4)+3*n,constraints=k*(size+6*n+6)+2*n)
    except (IndexError,KeyError,ValueError,TypeError) as exc:return dict(passed=False,method='all_original_feeder_rows',error=str(exc))

def solve_feeder_station(d,time_limit=3600):
    import numpy as np,os,time,gurobipy as gp
    from scipy import sparse
    from scipy.optimize import linear_sum_assignment
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    a=feeder_arrays(d);n=a['n'];k=a['k'];A=len(a['src']);s=a['src'];e=a['dst'];T=a['T'];p=a['p'];P=sum(p);ar=np.arange(A,dtype=np.int32);ids=np.arange(n,dtype=np.int32);block=A+2*n+4;glob=k*block;nvar=glob+3*n+1
    ix={r:i for i,r in enumerate(a['keys'])};original=[[ix[r] for r in rr] for rr in d['paired_routes']];improved=feeder_route_heuristic(a,original)
    candidates=[]
    for routes in (original,improved):
        try:candidates.append(feeder_make_point(a,routes))
        except ValueError:pass
    if not candidates:raise ValueError('No feasible native paired or exchanged route start')
    point,upper=min(candidates,key=lambda row:row[1]);lower=0.
    if abs(P-sum(a['cap']))<1e-9 and min(p)>0:
        # Full vehicle occupancy follows from total seats equalling total riders.
        # Every request and origin has one outgoing arc. Each request is entered once,
        # and one copy of the station terminates each used vehicle's route.
        dd=np.empty((n+k,n+k));dd[:n,:n]=a['raw'][:,:n];np.fill_diagonal(dd[:n,:n],np.inf)
        dd[:n,n:]=a['raw'][:,n:];dd[n:,:n]=a['org'];dd[n:,n:]=np.inf;i,j=linear_sum_assignment(dd);travel=dd[i,j].sum()
        riders=np.repeat(np.arange(n),p.astype(int));seats=np.repeat(np.arange(k),a['cap'].astype(int));pen=(a['co'][:,None]*np.maximum(0,a['cap'][None,:]-p[:,None]-a['acceptable'][:,None]))[riders[:,None],seats]
        ii,jj=linear_sum_assignment(pen);lower=a['fixed_cost']*k+travel*a['distance_cost']+pen[ii,jj].sum()+sum(p*a['ride']*np.maximum(0,a['service']+a['raw'][:,n]/a['speed']-a['accepted']))
    if lower>upper+1e-6:raise ValueError('Lower bound exceeds incumbent')
    # Per vehicle include one b column per request for the original outgoing arc sum.
    row_block=A+7*n+6;nr=2*n+k*row_block+1;rows=[];cols=[];values=[]
    def term(rr,cc,value):
        rr,cc,value=np.broadcast_arrays(rr,cc,value);rows.append(rr.astype(np.int32,copy=False).ravel());cols.append(cc.astype(np.int32,copy=False).ravel());values.append(value.astype(float,copy=False).ravel())
    lb=np.zeros(nvar);ub=np.full(nvar,gp.GRB.INFINITY);vt=np.full(nvar,b'C');rhs=np.zeros(nr);senses=np.full(nr,b'<');warm=np.zeros(nvar);obj=np.zeros(nvar);obj[-1]=1;lb[-1]=max(0,lower-1e-7)
    rhs[:n]=1;senses[:n]=b'=';rhs[n:2*n]=a['accepted'];term(n+ids,glob+ids,1);term(n+ids,glob+n+ids,-1);term(nr-1,glob+n+ids,p*a['ride']);term(nr-1,glob+2*n+ids,p*a['co']);term(nr-1,nvar-1,-1);senses[-1]=b'=';vt[glob+2*n:glob+3*n]=b'I'
    for h in range(k):
        off=h*block;arcs=off+ar;y=off+A;dt=y+1;rho=y+2;tt=y+3;b=tt+n+1;r=2*n+h*row_block;w=point['vehicles'][h];route=[ix[name] for name in w['route']]
        vt[off:off+A+1]=b'B';ub[off:off+A+1]=1;vt[rho]=b'I';ub[b:b+n]=1
        warm[y]=w['used'];warm[dt]=w['departure'];warm[rho]=w['riders'];warm[tt:tt+n+1]=w['arrival'];warm[b+np.asarray(route,dtype=int)]=1
        if route:
            warm[off+route[0]]=1
            for i,j in zip(route,route[1:]+[n]):warm[off+n+i*n+j-int(j>i)]=1
        term(ids,b+ids,1);term(r+s[n:],arcs[n:],1);term(r+ids,b+ids,-1);senses[r:r+n]=b'=';r+=n
        mask=e<n;term(r+e[mask],arcs[mask],1);term(r+ids,b+ids,-1);senses[r:r+n]=b'=';r+=n
        term(r+ids,rho,1);term(r+ids,b+ids,P);term(r+ids,glob+2*n+ids,-1);rhs[r:r+n]=p+a['acceptable']+P;r+=n
        term(r+ids,tt+ids,-1);rhs[r:r+n]=-a['earliest'];r+=n
        term(r+ids,tt+ids,1);rhs[r:r+n]=a['latest']-a['raw'][:,-1]/a['speed']-a['service'];r+=n
        term(r+ids,tt+n,1);term(r+ids,b+ids,T);rhs[r:r+n]=a['latest']+T;r+=n
        term(r+ids,tt+n,1);term(r+ids,tt+ids,-1);term(r+ids,b+ids,T);term(r+ids,glob+ids,-1);rhs[r:r+n]=T;r+=n
        term(r,y,1);term(r,arcs[:n],-1);senses[r]=b'=';r+=1
        term(r,y,1);term(r,arcs[e==n],-1);senses[r]=b'=';r+=1
        term(r,rho,1);term(r,b+ids,-p);senses[r]=b'=';r+=1
        term(r,rho,1);rhs[r]=a['cap'][h];r+=1
        term(r,tt+n,1);rhs[r]=a['end'][h];r+=1
        term(r,dt,-1);rhs[r]=-a['ready'][h];r+=1
        costs=np.r_[a['org'][h],a['raw'][s[n:],e[n:]]];time_cost=costs/a['speed'];time_cost[n:]+=a['service'][s[n:]]
        term(r+ar,arcs,T);term(r+ar,tt+e,-1);term(r+ar[:n],dt,1);term(r+ar[n:],tt+s[n:],1);rhs[r:r+A]=T-time_cost
        term(nr-1,arcs,costs*a['distance_cost']);term(nr-1,y,a['fixed_cost'])
    warm[glob:glob+3*n]=np.r_[point['ride_time'],point['excess_ride'],point['excess_coriders']];warm[-1]=upper
    mat=sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,nvar)).tocsc();del rows,cols,values
    activity=mat@warm;fail=np.abs(activity-rhs);le=senses==b'<';fail[le]=activity[le]-rhs[le]
    if max(fail)>1e-5:raise ValueError(('invalid native warm start',int(fail.argmax()),max(fail)))
    del activity,fail,le
    memory=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',memory['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nvar,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=senses,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,lb,ub,vt,rhs,senses;m.setAttr('Start',warm);del warm;m.Params.MIPGap=0;m.Params.Method=1;m.Params.NodefileStart=.5;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(30.,limit*.07));m.optimize()
            if not m.SolCount:raise ValueError(('No native feeder incumbent',m.Status))
            val=np.asarray(m.getAttr('X'));objective=m.ObjVal;bound=max(lower,m.ObjBound);md=dict(actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),raw_status=m.Status,native_incumbents=m.SolCount,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=memory,total_solve_limit_seconds=limit,native_objective=objective,remaining_gurobi_limit=m.Params.TimeLimit,native_best_bound=m.ObjBound)
    vehicles=[]
    for h in range(k):
        off=h*block;y=off+A;values=val[off:off+A];used=np.where(values>.5)[0];nexts=dict(zip(s[used],e[used]));route=[];cur=-1
        while cur in nexts:
            cur=nexts.pop(cur)
            if cur==n:break
            route.append(a['keys'][cur])
        if len(nexts) or (len(route)>0 and cur!=n):raise ValueError('Unexpected disconnected or cyclic native route')
        vehicles.append(dict(route=route,arrival=val[y+3:y+4+n].tolist(),departure=float(val[y+1]),riders=float(val[y+2]),used=int(round(val[y]))))
    out_point=dict(vehicles=vehicles,ride_time=val[glob:glob+n].tolist(),excess_ride=val[glob+n:glob+2*n].tolist(),excess_coriders=val[glob+2*n:glob+3*n].tolist())
    result=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=max(0.,objective-bound)/max(1.,abs(objective)),feeder_schedule=out_point,solver_metadata=md,independent_assignment_lower_bound=lower)
    result['validation']=feeder_check(d,result)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    return result
