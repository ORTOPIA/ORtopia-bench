"""Complete route master for a single depot and a connected cycle of customer stops."""
def parcel_cycle_instance(rng,n):
    if type(n) is not int or n<4:raise ValueError('At least four customer stops are required')
    return dict(route_generation='single_depot_customer_cycle_v2',stops=n,shared_vehicles=n,dedicated_vehicles=1,vehicle_capacity=1,
        warehouse_to_stop_time=rng.randint(6,12),order_compensation=rng.randint(18,23),detour_compensation=1,
        depot_leg_base_cost=rng.randint(7,11),dedicated_fixed_fee=rng.randint(1,4),discounted_stop=rng.randrange(n),
        best_dedicated_discount=rng.randint(5,7),terminal_detour_rates=[rng.randint(1,5) for _ in range(12)],
        order_cost_offsets=[rng.randint(1,6) for _ in range(11)],ordinary_dedicated_discounts=[-2,0,1,2],
        order_window='All parcels are ready at time zero and due at the warehouse-to-stop time R.',
        trip_window='Shared car k can reach the warehouse at zero and must reach stop k by R+1. The dedicated car must return by 2R.',
        travel_metric='A single connected wheel: every depot spoke has time R; adjacent stops have time one; all other travel times are shortest-path lengths.',
        arc_cost_rule='Shared car k has identical origin-to-depot cost in each participating route, and a direct baseline equal to that cost plus the depot-leg base. The warehouse leg to j costs this base plus the order offset for j; a ring hop into k costs its terminal detour rate. Dedicated outward/return arc costs each equal one half of the order compensation plus offset minus discount minus its fixed fee.')

def parcel_cycle_arrays(data):
    import numpy as np
    n=data['stops'];R=data['warehouse_to_stop_time']
    if data.get('route_generation')!='single_depot_customer_cycle_v2' or type(n) is not int or n<4 or data['shared_vehicles']!=n or data['dedicated_vehicles']!=1 or data['vehicle_capacity']!=1:
        raise ValueError('Invalid connected single-depot route layout')
    if type(R) is not int or R<2 or data['detour_compensation']!=1:raise ValueError('Invalid spoke time or detour compensation')
    groups=[data[k] for k in ('order_cost_offsets','terminal_detour_rates','ordinary_dedicated_discounts')]
    if any(not isinstance(g,list) or not g or any(type(z) is not int for z in g) for g in groups):raise ValueError('Invalid cost groups')
    fav=data['discounted_stop'];bonus=data['best_dedicated_discount'];i=np.arange(n,dtype=np.int32)
    if type(fav) is not int or not 0<=fav<n or type(bonus) is not int or not bonus>max(0,max(groups[2])):raise ValueError('Invalid dedicated discount')
    base=data['order_compensation']+np.asarray(groups[0],dtype=np.int32)[i%len(groups[0])]
    detour=np.asarray(groups[1],dtype=np.int32)[i%len(groups[1])]
    savings=np.asarray(groups[2],dtype=np.int32)[i%len(groups[2])];savings[fav]=bonus
    if np.min(detour)<=0 or np.min(base-savings)<=data['dedicated_fixed_fee']:raise ValueError('Nonpositive travel costs')
    return i,base,detour,savings

def parcel_cycle_vectors(data,policy):
    import base64,zlib,numpy as np
    n=data['stops']
    if set(policy)!={'shared','dedicated_order'}:raise ValueError('Provide the complete shared and dedicated route decisions')
    spec=policy['shared'];ded=policy['dedicated_order']
    if type(ded) is not int or not -1<=ded<n:raise ValueError('Dedicated order must be -1 or an existing parcel')
    if not isinstance(spec,dict):raise ValueError('Missing shared routes')
    if set(spec)=={'default','overrides'}:
        default=spec['default'];changes=spec['overrides']
        if type(default) is not int or not 0<=default<=3 or not isinstance(changes,list):raise ValueError('Invalid default route code')
        ans=np.full(n,default,dtype=np.uint8);seen=set()
        for row in changes:
            if not isinstance(row,list) or len(row)!=2 or any(type(v) is not int for v in row):raise ValueError('Expected [vehicle,route]')
            j,c=row
            if not 0<=j<n or not 0<=c<=3 or j in seen:raise ValueError('Repeated vehicle or unknown route')
            seen.add(j);ans[j]=c
    elif set(spec)=={'u8_zlib_base64'}:
        read=zlib.decompressobj();raw=read.decompress(base64.b64decode(spec['u8_zlib_base64'],validate=True),n+1)
        if len(raw)!=n or not read.eof or read.unused_data:raise ValueError('Expected exactly one route per shared vehicle')
        ans=np.frombuffer(raw,dtype=np.uint8)
    else:raise ValueError('Unknown complete vehicle route encoding')
    if np.max(ans)>3:raise ValueError('Nonexistent shared route or personal deadline violation')
    return ans,ded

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


def parcel_cycle_check(data,result):
    return _check_reported_objective(result, _audit_parcel_cycle_check(data,result))


def _audit_parcel_cycle_check(data,result):
    import json,zlib,numpy as np
    try:
        if 'ring_route_plan' not in result and any(k in result for k in ('variables','decision_values')):result=parcel_named_plan(data,result)
        i,base,detour,savings=parcel_cycle_arrays(data);n=len(i);pol=result['ring_route_plan']
        pol=json.loads(pol) if isinstance(pol,str) else pol;code,ded=parcel_cycle_vectors(data,pol)
        active=code!=0;vehicle=i[active];order=(vehicle+code[active].astype(np.int32)-2)%n
        coverage=np.bincount(order,minlength=n)
        if ded>=0:coverage[ded]+=1
        if not np.all(coverage==1):raise ValueError('Each order must be delivered exactly once by the complete fleet')
        delta=np.abs(order-vehicle);distance=np.minimum(delta,n-delta)
        R=data['warehouse_to_stop_time']
        if np.any(R+distance>R+1):raise ValueError('Personal destination deadline violated')
        # Shared original cost is route cost minus the personal direct commute
        # plus the per-order compensation. Rebuild physical route expenses.
        to_depot=1+(vehicle%3);direct=to_depot+data['depot_leg_base_cost']
        delivery_leg=data['depot_leg_base_cost']+(base[order]-data['order_compensation'])
        shared_cost=data['detour_compensation']*(to_depot+delivery_leg+distance*detour[vehicle]-direct)+data['order_compensation']
        amt=int(np.sum(shared_cost,dtype=np.int64))
        if ded>=0:
            fixed=data['dedicated_fixed_fee'];half=(int(base[ded])-int(savings[ded])-fixed)/2
            if half<=0:raise ValueError('Invalid dedicated route cost')
            amt+=int(half+half+fixed)
        return dict(passed=True,method='complete parcel coverage, driver finish times, all five route-master groups and original physical costs',
                    variables=5*n,constraints=3*n+2,nonredundant_order_and_shared_vehicle_rows=2*n,
                    direct_route_choices=5*n,objective_recomputed=amt,max_constraint_residual=0,certified_global_lowest_cost=int(base.sum(dtype=np.int64))-int(np.max(savings)))
    except (ValueError,KeyError,TypeError,IndexError,OverflowError,zlib.error) as e:return dict(passed=False,violations=[str(e)])

def parcel_named_plan(data,result):
    import base64,json,zlib,numpy as np
    if sum(k in result for k in ('variables','decision_values','ring_route_plan'))!=1:raise ValueError('Provide a single vehicle route representation')
    values=result.get('variables',result.get('decision_values'));n=data['stops']
    if not isinstance(values,dict) or len(values)!=5*n:raise ValueError('Every source route variable must be supplied')
    selected=np.full(n,255,dtype=np.uint8);dedicated=-1
    for key,value in values.items():
        if type(value) not in (int,float) or value not in (0,1) or not key.startswith('route[') or not key.endswith(']'):
            raise ValueError('Expected an original binary route[v,r] value')
        v,code=key[6:-1].split(',');c=int(code)
        if str(c)!=code:raise ValueError('Noncanonical route number')
        if v=='D0':
            if not 0<=c<n:raise ValueError('Unknown dedicated parcel route')
            if value:
                if dedicated>=0:raise ValueError('The dedicated car cannot take two routes')
                dedicated=c
        elif v.startswith('S'):
            k=int(v[1:])
            if str(k)!=v[1:] or not 0<=k<n or not 0<=c<4:raise ValueError('Unknown shared route identifier')
            if value:
                if selected[k]!=255:raise ValueError('A shared car cannot take two routes')
                selected[k]=c
        else:raise ValueError('Unknown vehicle')
    if np.any(selected==255):raise ValueError('Every shared driver must choose a route')
    policy={'shared':{'u8_zlib_base64':base64.b64encode(zlib.compress(selected.tobytes())).decode()},'dedicated_order':dedicated}
    return dict(ring_route_plan=json.dumps(policy,separators=(',',':')),objective_value=result.get('objective_value',result.get('objective')))

def parcel_cycle_solve(data,time_limit=3600):
    import base64,json,os,time,zlib,numpy as np,gurobipy as gp
    started=time.monotonic();deadline=min(started+time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    i,base,detour,discount=parcel_cycle_arrays(data);n=len(i);fav=data['discounted_stop']
    lower=int(base.sum(dtype=np.int64))-int(discount.max())
    # Columns are grouped by four shared route codes, followed by dedicated
    # single-order routes. Rows (21) through (25) are loaded in source order.
    col=np.empty(5*n+1,dtype=np.int32);col[:n+1]=np.arange(n+1,dtype=np.int32)
    col[n+1:]=n+3*np.arange(1,4*n+1,dtype=np.int32)
    row=np.empty(13*n,dtype=np.int32);row[:n]=n+i
    for j,d in enumerate((-1,0,1)):
        triples=row[n+3*j*n:n+3*(j+1)*n].reshape(n,3)
        triples[:,0]=(i+d)%n;triples[:,1]=n+i;triples[:,2]=2*n+1+i
    triples=row[10*n:].reshape(n,3);triples[:,0]=i;triples[:,1]=2*n;triples[:,2]=3*n+1
    obj=np.empty(5*n);obj[:n]=0.;obj[n:2*n]=np.roll(base,1)+detour;obj[2*n:3*n]=base;obj[3*n:4*n]=np.roll(base,-1)+detour;obj[4*n:]=base-discount
    start=np.zeros(5*n);start[2*n:3*n]=1;start[2*n+fav]=0;start[fav]=1;start[4*n+fav]=1
    sense=np.full(3*n+2,b'<');sense[:2*n]=b'='
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']);env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
        env.start()
        with gp.loadModel(env=env,numvars=5*n,numconstrs=3*n+2,obj=obj,vtype=np.full(5*n,b'B'),sense=sense,rhs=np.ones(3*n+2),constr_csc=(np.ones(13*n),row,col)) as model:
            del obj,row,col,triples,sense
            model.setAttr('Start',start);del start
            model.Params.TimeLimit=max(.001,deadline-time.monotonic()-2);model.Params.BestObjStop=lower+1e-6;model.optimize()
            if not model.SolCount:raise RuntimeError('No original route selection returned by Gurobi')
            raw=np.asarray(model.getAttr('X')).reshape(5,n)
            if np.max(abs(raw-np.rint(raw)))>1e-7 or np.max(abs(raw[:4].sum(axis=0)-1))>1e-7 or raw[4].sum()>1.0000001:raise ValueError('Native route assignment is not integral')
            codes=np.argmax(raw[:4],axis=0).astype(np.uint8);ded=np.flatnonzero(raw[4]>.5)
            counts=dict(variables=model.NumVars,constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs)
            if counts!=dict(variables=5*n,constraints=3*n+2,matrix_nonzeros=13*n):raise ArithmeticError('Native route matrix counts are inconsistent')
            meta=dict(actual_counts=counts,raw_status=model.Status,solver_runtime=model.Runtime,peak_allocated_GB=model.MaxMemUsed)
            objval=model.ObjVal
    policy=json.dumps({'shared':{'u8_zlib_base64':base64.b64encode(zlib.compress(codes.tobytes())).decode()},'dedicated_order':int(ded[0]) if ded.size else -1},separators=(',',':'))
    sol=dict(status='Optimal' if abs(objval-lower)<1e-5 else 'feasible_not_proven_optimal',objective_value=objval,certified_lower_bound=lower,best_bound=lower,
             mip_gap=abs(objval-lower)/max(1.,abs(objval)),ring_route_plan=policy,native_status=meta['raw_status'],native_seconds=meta['solver_runtime'],
             solver_metadata=meta,optimality_certificate='Shared service costs at least the own-stop cost of each parcel. The single dedicated vehicle can replace at most one shared trip; its saving is at most the largest original dedicated discount. Dedicated service of that parcel and own shared service elsewhere attains the bound.')
    sol['validation']=parcel_cycle_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
