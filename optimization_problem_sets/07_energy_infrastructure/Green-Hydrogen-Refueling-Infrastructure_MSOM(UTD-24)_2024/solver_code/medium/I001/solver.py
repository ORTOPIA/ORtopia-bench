from __future__ import annotations
import json
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

def _read_json_object(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(handle)

def _load_input_data():
    if len(sys.argv) > 1:
        return _read_json_object(sys.argv[1])
    return json.load(sys.stdin)

def _lookup(mapping, key, field_name):
    if key in mapping:
        return mapping[key]
    string_key = str(key)
    if string_key in mapping:
        return mapping[string_key]
    raise KeyError(f"Missing key {key!r} in {field_name}.")

def _require_list(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, list) or not value_obj:
        raise ValueError(f"{field_name} must be a non-empty list.")
    return value_obj

def _require_dict(data, field_name):
    value_obj = data.get(field_name)
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary.")
    return value_obj

def _optional_dict(data, field_name):
    value_obj = data.get(field_name, {})
    if value_obj is None:
        return {}
    if not isinstance(value_obj, dict):
        raise ValueError(f"{field_name} must be a dictionary when provided.")
    return value_obj

def _status_name(status_code):
    statuses = {
        GRB.OPTIMAL: "optimal",
        GRB.INFEASIBLE: "infeasible",
        GRB.UNBOUNDED: "unbounded",
        GRB.INF_OR_UNBD: "inf_or_unbd",
        GRB.TIME_LIMIT: "time_limit",
        GRB.SUBOPTIMAL: "suboptimal",
    }
    return statuses.get(status_code, str(status_code))

def _new_model(name):
    try:
        model = gp.Model(name)
    except gp.GurobiError as exc:
        raise RuntimeError(
            "Failed to initialize Gurobi. Check the local license or WLS credentials in this environment."
        ) from exc
    model.Params.TimeLimit = 3600
    model.Params.OutputFlag = 0
    model.Params.Threads = 2
    return model

def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current

def _trip_key(pair_trip, i, j):
    if pair_trip:
        return _lookup(pair_trip, f"{i},{j}", "pair_trip")
    return f"{i},{j},{i}"

def _route_length(route_length, trip, route):
    try:
        trip_block = _lookup(route_length, trip, "l_r")
        if isinstance(trip_block, dict):
            return float(_lookup(trip_block, route, "l_r"))
    except KeyError:
        pass
    return float(_lookup(route_length, route, "l_r"))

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

"""Green-hydrogen network with the generator's one-route trips and rank-one covariance."""
def hydrogen_instance(r,n):
    import numpy as np
    D=np.array([[r.randint(1,5) for j in range(n)] for i in range(n)]);N=np.array([[r.randint(1,3) for j in range(n)] for i in range(n)]);mu=np.array([[r.randint(1,3) for j in range(n)] for i in range(n)]);opening=[r.randint(1,3) for i in range(n)];transport=[[r.randint(1,3) for i in range(n)] for m in range(2)]
    return dict(hydrogen_network=dict(sites=n,distance=D.tolist(),trip_weights=N.tolist(),served_demand=mu.tolist(),refueling_cost=opening,transport_costs=transport,coverage_target=.7,covariance='cyclic diagonal-minus-successor contrast',production='renewable node n0, single line to node n1')) ,dict(open_every_site=True,serve_every_origin_trip=True,plant='n0',source='all-served calibrated operations'),dict(binding_site_capacities=n,witness_total_hydrogen=int(N.sum()),covariance_factor_nonzero=True)

def electrolyser_instance(r,m,n=200):
    data,witness,audit=hydrogen_instance(r,n);p=data['hydrogen_network']
    p.pop('transport_costs')
    p.update(production='single renewable hub and connected distributed electrolysers',
        grid=dict(production_nodes=m,station_xy=[[r.uniform(0,50),r.uniform(0,50)] for i in range(n)],
                  electrolyser_xy=[[r.uniform(0,50),r.uniform(0,50)] for k in range(m)],
                  line_unit_cost=[r.uniform(.25,.70) for k in range(m-1)],line_susceptance=[r.uniform(.85,1.4) for k in range(m-1)],
                  renewable_capacity=.93*sum(map(sum,p['trip_weights'])),transport_cost_rule='0.7 + 0.08 times Euclidean distance'))
    witness.update(plant='distributed electrolysers',electricity='one finite renewable hub; grid imports available at original price')
    audit.update(connected_production_nodes=m,station_destinations=n,physical_supply_pairs=m*n)
    return data,witness,audit


def star_data(data):
    import numpy as np
    p=data['hydrogen_network'];g=p['grid'];n=p['sites'];m=g['production_nodes']
    d,w,mu,op=(np.asarray(p[k],dtype=float) for k in ('distance','trip_weights','served_demand','refueling_cost'))
    b=np.asarray(g['line_susceptance'],float);line=np.asarray(g['line_unit_cost'],float)
    if 'explicit_transport_costs' in g:tr=np.asarray(g['explicit_transport_costs'],float)
    else:
        a=np.asarray(g['electrolyser_xy'],float);z=np.asarray(g['station_xy'],float)
        if a.shape!=(m,2) or z.shape!=(n,2):raise ValueError('Invalid physical supply coordinates')
        tr=.7+.08*np.hypot(a[:,0,None]-z[:,0],a[:,1,None]-z[:,1])
    if p['coverage_target']!=.7 or p['covariance']!='cyclic diagonal-minus-successor contrast':raise ValueError('Invalid station risk or coverage')
    if m<2 or n<2 or d.shape!=w.shape or w.shape!=mu.shape or d.shape!=(n,n) or op.shape!=(n,) or tr.shape!=(m,n) or b.shape!=(m-1,) or line.shape!=b.shape:raise ValueError('Invalid grid or station axes')
    if any(not np.isfinite(v).all() or v.min()<=0 for v in (d,w,mu,op,tr,b,line)) or np.max(line)>=2 or not 0<g['renewable_capacity']<=w.sum():raise ValueError('Invalid supply costs, capacities or trip data')
    return n,m,d,w,mu,op,tr,b,line,g['renewable_capacity']


def star_shipments(value,m,n):
    import numpy as np,base64,zlib
    if isinstance(value,dict):
        if set(value)!={'encoding','bytes'} or value['encoding']!='row-major-f64-le-zlib':raise ValueError('Invalid physical shipment matrix encoding')
        stream=zlib.decompressobj();raw=stream.decompress(base64.b64decode(value['bytes'],validate=True),8*m*n+1)
        if not stream.eof or stream.unused_data or len(raw)!=8*m*n:raise ValueError('Invalid shipment matrix length')
        f=np.frombuffer(raw,dtype='<f8').reshape(m,n)
    else:f=np.asarray(value)
    if f.shape!=(m,n) or f.dtype.kind not in 'ifu' or not np.isfinite(f).all():raise ValueError('Invalid physical producer–station rates')
    return f


def star_pack(f):
    import base64,zlib,numpy as np
    return dict(encoding='row-major-f64-le-zlib',bytes=base64.b64encode(zlib.compress(np.asarray(f,dtype='<f8').tobytes(),5)).decode())


def star_dimensions(n,m):
    return dict(variables=8*n+7*n*n+2*n**3+5*m+2*(m-1)+m*n,
                constraints=7*n**3+14*n*n+13*n+4*m+3*(m-1)+1)


def station_actions(parts,q,phi):
    import numpy as np
    n,m,d,w,mu,op,tr,b,line,G=parts;x=phi.diagonal().copy();D=w.sum(1)*q
    a=(mu*phi).sum(1)-x;diff=x-phi[np.arange(n),(np.arange(n)+1)%n]
    return dict(x=x,q=q,y=D,D=D,uc=x,v=x,alpha=a,beta=diff**2+a**2,phi=phi,
        wr=np.broadcast_to(x[:,None],(n,n)),w0=np.broadcast_to(1-x[:,None],(n,n)),kappa=np.broadcast_to(q[:,None],(n,n)),
        lam=d+(1-x[:,None]),pi=np.broadcast_to(1-x[:,None],(n,n)),psi=np.zeros((n,n)))


def star_dispatch(parts,station,f,renew):
    import numpy as np
    n,m,d,w,mu,op,tr,b,line,G=parts;pc=f.sum(1);ph=np.zeros(m);ph[0]=renew.sum();pl=renew[1:]
    node=dict(z=pc,pc=pc,ph=ph,pi_node=pc-renew,theta=np.r_[0.,-pl/b],uline=pl.copy(),pline=pl)
    plan={key:value.tolist() for key,value in {**station,**node}.items()};plan.update(encoding='connected-producer-station-flows-v1',f=star_pack(f))
    return plan


def star_check(data,sol,tol=1e-5):
    import numpy as np,zlib
    try:
        parts=star_data(data);n,m,d,w,mu,op,tr,b,line,G=parts;p=sol['hydrogen_decisions']
        if p['encoding']!='connected-producer-station-flows-v1':raise ValueError('Unknown distributed power dispatch')
        shapes={**dict.fromkeys(('x','q','y','D','uc','v','alpha','beta'),(n,)),**dict.fromkeys(('phi','wr','w0','kappa','lam','pi','psi'),(n,n)),
                **dict.fromkeys(('z','pc','ph','pi_node','theta'),(m,)),**dict.fromkeys(('uline','pline'),(m-1,))}
        a={k:np.asarray(p[k]) for k in shapes}
        if any(v.shape!=shapes[k] or v.dtype.kind not in 'ifu' or not np.isfinite(v).all() for k,v in a.items()):raise ValueError('Invalid network decisions')
        f=star_shipments(p['f'],m,n);I=np.arange(n);J=(I+1)%n;M=2+d.max();err={}
        def le(name,*items):
            err[name]=max(float(np.max(x,initial=0.)) for x in items)
        x,q,y,D,uc,v,A,B,phi,wr,w0,kap,lam,pi,psi=(a[k] for k in ('x','q','y','D','uc','v','alpha','beta','phi','wr','w0','kappa','lam','pi','psi'))
        z,pc,ph,imp,theta,limit,flow=(a[k] for k in ('z','pc','ph','pi_node','theta','uline','pline'))
        le('domains',*[-a[k] for k in a if k not in ('alpha','theta','pline','lam')],-f,q-1,kap-1)
        for fam in ('x','uc','v','phi','wr','w0'):le(fam+'_binary',abs(a[fam]-np.rint(a[fam])),a[fam]-1)
        off=~np.eye(n,dtype=bool);rhs=d*wr+(d+1)*(w0+phi);le('M2–M5',q-x,abs(phi[I,I]-x),(rhs-2*d-1)[off],(d-rhs)[off])
        served=(mu*phi).sum(1);contrast=phi[I,I]-phi[I,J]
        le('M6–M9',uc-served,served-mu.sum(1)*uc-1,A*A-q*B,contrast*contrast-(1-q)*B)
        le('M10–M14',abs(A-v*(served-1)),abs(B-contrast**2-v*(served-1)**2),v-x,v-uc,x+uc-1-v)
        # Binary phi and v determine both cubic products uniquely. If an original
        # dense product array is supplied, check it rather than dropping it.
        for name in ('delta','epsilon'):
            if name in p:
                if len(p[name])!=n:raise ValueError('Invalid product array')
                residual=0.
                for i,plane in enumerate(p[name]):
                    ar=np.asarray(plane);expected=phi[i,:,None]*phi[i,None,:]*(v[i] if name=='epsilon' else 1.)
                    if ar.shape!=(n,n) or ar.dtype.kind not in 'ifu' or not np.isfinite(ar).all():raise ValueError('Invalid product entries')
                    residual=max(residual,float(abs(ar-expected).max()))
                le(name,residual)
        tw=d*w
        le('M15–M18',abs(D-(w*kap).sum(1)),-kap,kap-q[:,None],kap-wr,q[:,None]+wr-1-kap,D-y,y-w.sum(1)*x,.7*((1-q)*tw.sum(1)).sum()-.3*(tw*kap).sum())
        le('M19–M24',abs(flow-b*(theta[0]-theta[1:])),abs(pc-ph-imp+np.r_[flow.sum(),-flow]),pc-z,ph-np.r_[G,np.zeros(m-1)],abs(flow)-limit,abs(pc-f.sum(1)),abs(D-f.sum(0)))
        le('M25–M28',abs(wr+w0-1),wr-x[:,None],psi-pi,psi-M*x[:,None],pi-M*(1-x[:,None])-psi,lam-pi-d,lam-d-1,d*wr+(d+1)*w0-lam+psi)
        obj=float(op@y+z.sum()+line@limit+ph.sum()+3*imp.sum()+(tr*f).sum())
        observed=sol.get('objective_value',sol.get('objective',obj))
        if type(observed) not in (int,float) or not np.isfinite(observed):raise ValueError('The reported objective must be finite')
        le('M1 objective',abs(obj-observed))
        return dict(passed=max(err.values())<=tol,residuals=err,objective_recomputed=obj,method='All original M1–M35; unique product matrices evaluated algebraically and every physical supply rate, power line and nodal balance checked.',**star_dimensions(n,m))
    except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,zlib.error) as exc:return dict(passed=False,violations=[str(exc)],method='original green-electricity and terminal shipment replay')

def native_star_transport(parts,D,seconds):
    import numpy as np,gurobipy as gp,time
    n,m,d,w,mu,op,tr,b,line,G=parts;k=m*n;nv=k+m
    # With identical grid-import prices and positive investment cost, shipping
    # imported electricity across a spoke cannot improve the objective.
    # r[m] is renewable power consumed locally at m. The optimal original
    # line flow and purchased capacity are r[m] on every non-hub spoke.
    ind=np.empty(2*k+2*m,dtype=np.int32)
    ind[:2*k:2]=np.tile(np.arange(n,dtype=np.int32),m)
    ind[1:2*k:2]=n+np.repeat(np.arange(m,dtype=np.int32),n)
    ind[2*k::2]=n+np.arange(m);ind[2*k+1::2]=n+m
    vals=np.ones(2*nv);vals[1:2*k:2]=-1
    obj=np.r_[tr.ravel()+4,np.r_[0.,line]-2];rhs=np.r_[D,np.zeros(m),G];sense=np.r_[np.full(n,b'='),np.full(m+1,b'<')]
    env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
    try:
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=obj,lb=np.zeros(nv),ub=np.full(nv,gp.GRB.INFINITY),
                  vtype=np.full(nv,b'C'),sense=sense,rhs=rhs,constr_csc=(vals,ind,np.arange(0,2*nv+1,2,dtype=np.int32))) as model:
            model.Params.TimeLimit=max(.01,seconds());model.Params.Method=1
            # For the common case in which total station demand fits the finite
            # green supply, the cheapest delivered green route is independently
            # primal/dual optimal. Pass both vectors as an LP warm start.
            if D.sum()<=G+1e-8:
                incremental=np.r_[0.,line];rates=tr+2+incremental[:,None];chosen=rates.argmin(axis=0)
                flow=np.zeros((m,n));flow[chosen,np.arange(n)]=D;r=flow.sum(1)
                yp=rates.min(0);yr=-2+incremental
                model.Params.LPWarmStart=2;model.setAttr('PStart',np.r_[flow.ravel(),r]);model.setAttr('DStart',np.r_[yp,yr,0.])
            model.optimize()
            if not model.SolCount:raise ValueError('No native feasible producer–station dispatch')
            primal=np.asarray(model.getAttr('X'));f=primal[:k].reshape(m,n);ren=primal[k:]
            metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status,runtime_seconds=model.Runtime,
                          physical_shipment_columns=k,renewable_allocation_columns=m,transport_objective=model.ObjVal)
    finally:env.dispose()
    return f,ren,metadata


def solve_star_network(data,limit=3600):
    """Solve the joint station-risk / shared-renewable market exactly."""
    import math
    import os
    import time
    import gurobipy as gp
    import numpy as np

    started=time.monotonic()
    deadline=min(started+min(limit,3600),float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    parts=star_data(data)
    n,m,d,w,mu,op,tr,b,line,G=parts
    if (mu<1).any() or not np.equal(mu,np.rint(mu)).all():
        raise ValueError('Exact station-risk option enumeration requires the original positive integer served demands')

    # In the source route dual, opening a station makes psi=pi and
    # lambda-psi<=distance. Hence the dummy route cannot be chosen, and all its
    # origin trips share q; a closed station has q=0. For open stations the two
    # cones force q=a^2/(a^2+1) at contrast one and q=1 at contrast zero. The
    # option DP enumerates every attainable served-demand sum for these cases.
    options=[hydrogen_options(mu[i],i) for i in range(n)]
    coverage=(w*d).sum(axis=1)
    demand=w.sum(axis=1)
    fairness=.7*coverage.sum()

    # A shipment is either supplied with renewable hub power or local imports.
    # Eliminating flows of imported power on a spoke never hurts because
    # import prices are identical, and each producer has no throughput ceiling.
    # Thus each station's two supply modes independently use their cheapest
    # actual producer, subject only to the original shared renewable cap.
    green_rates=tr+2+np.r_[0.,line][:,None]
    green_producers=green_rates.argmin(axis=0)
    import_producers=tr.argmin(axis=0)
    sites=np.arange(n)
    green=green_rates[green_producers,sites]
    imported=tr[import_producers,sites]+4
    benefits=imported-green
    if (benefits<=0).any():raise ValueError('Expected cheaper renewable procurement')
    full_green_cost=op+green
    choice=np.zeros(n,dtype=int)
    remaining=fairness
    for i in np.argsort(full_green_cost*demand/coverage):
        if remaining<=0:break
        row=options[i]
        best=next((j for j,(q,_) in enumerate(row) if coverage[i]*q>=remaining),len(row)-1)
        choice[i]=best
        remaining-=coverage[i]*row[best][0]

    def dispatch(selection):
        fractions=np.array([options[i][j][0] for i,j in enumerate(selection)])
        loads=fractions*demand
        use=np.zeros(n)
        left=G
        for i in np.argsort(-benefits):
            use[i]=max(0.,min(loads[i],left))
            left-=use[i]
        objective=float((op+imported)@loads-benefits@use)
        return fractions,use,objective

    q,use,objective=dispatch(choice)
    warm_choice=choice.copy()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0)
        env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.Model('joint_station_and_shared_renewable_grid',env=env) as model:
            model.Params.MIPGap=0.
            model.Params.MIPGapAbs=0.
            model.Params.IntFeasTol=1.e-9
            model.Params.FeasibilityTol=1.e-8
            model.Params.NodefileStart=.25
            renewable=model.addMVar(n,lb=0.,ub=demand,obj=-benefits)
            renewable.Start=use
            selectors=[]
            terms=[]
            for i,row in enumerate(options):
                fractions=np.array([q for q,_ in row])
                selector=model.addMVar(len(row),vtype='B',obj=(op[i]+imported[i])*demand[i]*fractions)
                selector.Start=(np.arange(len(row))==choice[i]).astype(float)
                selectors.append(selector)
                model.addConstr(selector.sum()==1)
                model.addConstr(renewable[i]<=demand[i]*(fractions@selector))
                terms.append((coverage[i]*fractions@selector).item())
            model.addConstr(gp.quicksum(terms)>=fairness)
            model.addConstr(renewable.sum()<=G)
            model.update()
            native_started=time.monotonic()
            model.Params.TimeLimit=max(0.,deadline-native_started)
            model.optimize()
            native_returned=time.monotonic()
            native_status=int(model.Status)
            try:bound=float(model.ObjBound)
            except (AttributeError,gp.GurobiError):bound=float('-inf')
            if model.SolCount:
                new_choice=np.array([int(v.X.argmax()) for v in selectors])
                trial_q,trial_use,trial_obj=dispatch(new_choice)
                if coverage@trial_q>=fairness-1.e-7 and trial_obj<=objective+1.e-7:
                    choice,q,use,objective=new_choice,trial_q,trial_use,trial_obj
            native=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                        raw_status=native_status,runtime_seconds=float(model.Runtime),
                        native_time_limit_seconds=float(model.Params.TimeLimit),native_started_monotonic=native_started,
                        native_returned_monotonic=native_returned,peak_allocated_GB=float(model.MaxMemUsed))

    phi=np.array([[(options[i][choice[i]][1]>>j)&1 for j in range(n)] for i in range(n)],dtype=float)
    station=station_actions(parts,q,phi)
    flow=np.zeros((m,n))
    np.add.at(flow,(green_producers,sites),use)
    np.add.at(flow,(import_producers,sites),station['D']-use)
    allocation=np.bincount(green_producers,weights=use,minlength=m)
    plan=star_dispatch(parts,station,flow,allocation)
    verified=star_check(data,dict(hydrogen_decisions=plan,objective_value=objective))
    if not verified['passed']:raise ValueError(verified)
    obj=verified['objective_recomputed']
    # Independently relax station fractions and remove renewable scarcity to
    # obtain a finite lower bound even if Gurobi cannot report one.
    missing=fairness
    fractional=0.
    for i in np.argsort(full_green_cost*demand/coverage):
        if missing<=0:break
        fraction=min(1.,missing/coverage[i])
        fractional+=full_green_cost[i]*demand[i]*fraction
        missing-=coverage[i]*fraction
    certified=math.isfinite(bound) and abs(bound)<gp.GRB.INFINITY and math.isclose(bound,obj,abs_tol=1.e-6,rel_tol=1.e-12)
    proven=native_status==gp.GRB.OPTIMAL and certified
    bound=obj if proven else max(fractional-1.e-8*max(1.,abs(fractional)),bound if bound<=obj else -math.inf)
    counts=star_dimensions(n,m)
    native.update(full_model_optimality_proven=proven,
                  native_termination_reason={gp.GRB.OPTIMAL:'global_optimality_proof' if proven else 'inconsistent_native_proof',
                                             gp.GRB.TIME_LIMIT:'instance_time_limit',gp.GRB.MEM_LIMIT:'native_memory_limit'}.get(native_status,'native_stop'),
                  full_source_variables=counts['variables'],full_source_constraints=counts['constraints'],
                  source_physical_shipment_columns=m*n,pre_substitution_product_variables=2*n**3,
                  native_formulation='exact joint station risk and shared renewable procurement',
                  enumerated_station_risk_choices=sum(map(len,options)),
                  changed_station_risk_choices=int(np.count_nonzero(warm_choice!=choice)),
                  renewable_capacity=G,renewable_consumption=float(use.sum()),
                  total_solve_limit_seconds=limit,total_runtime_seconds=time.monotonic()-started)
    return dict(status='optimal' if proven else 'feasible_with_bound',objective_value=obj,best_bound=bound,
                mip_gap=max(0.,obj-bound)/max(1.,abs(obj)),solver_metadata=native,
                hydrogen_decisions=plan,validation=verified,
                method='Exact joint source-station choices and shared renewable grid, with all original shipment and risk decisions reconstructed and replayed.')


def hydrogen_arrays(data):
    import numpy as np
    p=data['hydrogen_network'];n=p['sites'];D,W,mu,op,tr=(np.asarray(p[k]) for k in ('distance','trip_weights','served_demand','refueling_cost','transport_costs'))
    if p.get('coverage_target')!=.7 or p.get('covariance')!='cyclic diagonal-minus-successor contrast' or p.get('production')!='renewable node n0, single line to node n1':raise ValueError('Unsupported compact hydrogen network specification')
    if n<2 or not (D.shape==W.shape==mu.shape==(n,n) and op.shape==(n,) and tr.shape==(2,n)) or min(D.min(),W.min(),mu.min())<1:raise ValueError('Invalid station, trip or demand dimensions/values')
    return n,D,W,mu,op,tr

def hydrogen_options(mu,i):
    import numpy as np
    n=len(mu);next_i=(i+1)%n;available=[j for j in range(n) if j!=i and j!=next_i];poss={int(mu[i]):1<<i}
    for j in available:
        a=int(mu[j]);new={v+a:bits|(1<<j) for v,bits in poss.items()};poss.update(new)
    opts={0.:0,1.:(1<<i)|(1<<next_i)}
    for v,bits in poss.items():
        a=(v-1)**2;q=a/(1.+a)
        if q>0:opts[q]=bits
    return list(sorted(opts.items()))

def hydrogen_master(parts,duration=30,exact_deadline=None):
    import gurobipy as gp,numpy as np,time,os
    n,D,W,mu,op,tr=parts;load=W.sum(axis=1);trip=(W*D).sum(axis=1);unit=op+1+np.minimum(1+tr[0],2+tr[1]);cost=unit*load;fair=.7*trip.sum();opts=[hydrogen_options(mu[i],i) for i in range(n)];order=np.argsort(cost/trip);frac=0.;need=fair;choose=np.zeros(n,dtype=int)
    for i in order:
        if need<=0:break
        last=min(1.,need/trip[i]);frac+=cost[i]*last;need-=trip[i]*last;choose[i]=next((j for j,(q,_) in enumerate(opts[i]) if q+1.e-13>=last),len(opts[i])-1)
    inc=sum(cost[i]*opts[i][choose[i]][0] for i in range(n));upper=inc;lower=float(frac);blocks=[];t=time.monotonic()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1)
        if exact_deadline is not None and os.environ.get('BENCHMARK_SOLVER_LOG'):
            env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.Model(env=env) as m:
            m.Params.TimeLimit=duration;m.Params.MIPGap=3.e-5;m.Params.NumericFocus=1
            if exact_deadline is not None:
                m.Params.MIPGap=0.
                m.Params.MIPGapAbs=0.
            coeff=[];weights=[]
            for i,row in enumerate(opts):
                qs=np.array([q for q,_ in row]);v=m.addMVar(len(row),vtype='B',obj=cost[i]*qs);blocks.append(v);m.addConstr(v.sum()==1);coeff.append(trip[i]*qs@v);initial=np.zeros(len(row));initial[choose[i]]=1;v.Start=initial
            m.addConstr(gp.quicksum(c.item() for c in coeff)>=fair)
            started=time.monotonic()
            if exact_deadline is not None:
                m.Params.TimeLimit=max(0.,exact_deadline-started)
            m.optimize()
            returned=time.monotonic()
            bound=m.ObjBound
            status=m.Status
            current=dict(raw_status=int(status),raw_native_bound=float(bound),runtime_seconds=float(m.Runtime),
                         actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),
                         mip_gap_tolerance=float(m.Params.MIPGap),native_time_limit_seconds=float(m.Params.TimeLimit),
                         native_started_monotonic=started,native_returned_monotonic=returned)
            if m.SolCount:
                win=np.array([int(v.X.argmax()) for v in blocks]);q=np.array([opts[i][j][0] for i,j in enumerate(win)])
                if trip@q>=fair-1e-7 and cost@q<upper:choose=win;upper=float(cost@q)
            if abs(bound)<gp.GRB.INFINITY:lower=max(lower,float(bound))
    q=np.array([opts[i][j][0] for i,j in enumerate(choose)]);phi=np.zeros((n,n));
    for i,j in enumerate(choose):
        bits=opts[i][j][1];phi[i]=[(bits>>k)&1 for k in range(n)]
    return q,phi,dict(lower_bound=lower-1e-8*max(1.,abs(lower)),feasible_cost=upper,fractional_cover_bound=frac,master_status=status,master_seconds=time.monotonic()-t,**({'complete_master_native':current} if exact_deadline is not None else {}),method='The two conic rows force the service fraction from demand and rank-one contrast. Enumerate attainable demand sums per station and choose one fraction per station in a single shared coverage knapsack. A min-cost renewable production and transmission path gives each station’s marginal supply cost.')
def hydrogen_layout(n):
    import numpy as np
    end=0;indices={}
    def add(names,shape):
        nonlocal end
        size=int(np.prod(shape))
        for name in names.split():indices[name]=np.arange(end,end+size,dtype=np.int32).reshape(shape);end+=size
    add('x q y D uc v alpha beta',(n,));add('phi',(n,n));add('delta epsilon',(n,n,n));add('z pc ph pi_node theta',(2,));add('uline pline',(1,));add('f',(2,n));add('wr w0 kappa lam pi psi',(n,n));return indices,end

def hydrogen_cost(parts,ix,nv):
    import numpy as np
    n,d,w,mu,op,tr=parts;c=np.zeros(nv);c[ix['y']]=op;c[ix['z']]=1;c[ix['uline']]=1;c[ix['ph']]=1;c[ix['pi_node']]=3;c[ix['f']]=tr;return c

def hydraulic_point(parts,q,phi,ix,nv):
    import numpy as np
    n,d,w,mu,op,tr=parts;x=phi.diagonal().copy();load=w.sum(axis=1)*q;v=np.zeros(nv);v[ix['x']]=v[ix['uc']]=v[ix['v']]=x;v[ix['q']]=q;v[ix['D']]=v[ix['y']]=load;v[ix['phi']]=phi;delta=phi[:,:,None]*phi[:,None,:];v[ix['delta']]=delta;v[ix['epsilon']]=delta*x[:,None,None];diff=x-phi[np.arange(n),(np.arange(n)+1)%n];a=(phi*mu).sum(axis=1)-x;v[ix['alpha']]=a;v[ix['beta']]=diff**2+a**2
    take=(2+tr[1]<1+tr[0]);f=np.stack((load*(1-take),load*take));pc=f.sum(axis=1);v[ix['f']]=f;v[ix['z']]=v[ix['pc']]=pc;v[ix['ph'][0]]=pc.sum();v[ix['uline']]=v[ix['pline']]=v[ix['theta'][0]]=pc[1];v[ix['wr']]=x[:,None];v[ix['w0']]=1-x[:,None];v[ix['kappa']]=q[:,None];v[ix['lam']]=d+(1-x[:,None]);v[ix['pi']]=1-x[:,None];return v

def hydrogen_matrix(p,ix,nv,lower):
    import numpy as np
    from scipy import sparse
    n,d,w,mu,op,tr=p;I=np.arange(n);J=(I+1)%n;E=(n,);G=(n,n);H=(n,n,n);M=2+d.max();x,q,y,D,uc,v,a,b,phi,delta,eps,z,pc,ph,pi,theta,ul,pl,f,wr,w0,kap,lam,u,psi=(ix[k] for k in ('x','q','y','D','uc','v','alpha','beta','phi','delta','epsilon','z','pc','ph','pi_node','theta','uline','pline','f','wr','w0','kappa','lam','pi','psi'));rr=[];cc=[];vv=[];right=[];senses=[];start=0
    def term(row,col,val):
        ra,ca,va=np.broadcast_arrays(row,col,val);rr.append(ra.astype(np.int32,copy=False).ravel());cc.append(ca.astype(np.int32,copy=False).ravel());vv.append(va.astype(float,copy=False).ravel())
    def row(shape,sense,rhs,*terms):
        nonlocal start
        size=int(np.prod(shape));r=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        for col,val in terms:term(r,col,val)
        right.append(np.broadcast_to(rhs,shape).astype(float,copy=False).ravel());senses.append(np.full(size,sense));return r
    row(E,b'<',0,(q,1),(x,-1));row(E,b'=',0,(phi[I,I],1),(x,-1));ii,jj=np.where(~np.eye(n,dtype=bool));dd=d[ii,jj];pair=(len(dd),)
    for sign,rhs in ((b'<',2*dd+1),(b'>',dd)):row(pair,sign,rhs,(wr[ii,jj],dd),(w0[ii,jj],dd+1),(phi[ii,jj],dd+1))
    r=row(E,b'<',0,(uc,1));term(r[:,None],phi,-mu);r=row(E,b'<',1,(uc,-mu.sum(axis=1)));term(r[:,None],phi,mu)
    r=row(E,b'=',0,(a,1),(v,1));term(r[:,None],eps[:,I,I],-mu)
    r=row(E,b'=',0,(b,1),(v,-1),(delta[I,I,I],-1),(delta[I,I,J],1),(delta[I,J,I],1),(delta[I,J,J],-1));term(r[:,None,None],eps,-mu[:,:,None]*mu[:,None,:]);term(r[:,None],eps[:,I,I],2*mu)
    row(E,b'<',0,(v,1),(x,-1));row(E,b'<',0,(v,1),(uc,-1));row(E,b'>',-1,(v,1),(x,-1),(uc,-1));row(E,b'<',0,(D,1),(y,-1));row(E,b'<',0,(y,1),(x,-w.sum(axis=1)))
    left,rightp=phi[:,:,None],phi[:,None,:];row(H,b'<',0,(delta,1),(left,-1));row(H,b'<',0,(delta,1),(rightp,-1));row(H,b'>',-1,(delta,1),(left,-1),(rightp,-1));row(H,b'<',0,(eps,1),(v[:,None,None],-1));row(H,b'<',0,(eps,1),(left,-1));row(H,b'<',0,(eps,1),(rightp,-1));row(H,b'>',-2,(eps,1),(v[:,None,None],-1),(left,-1),(rightp,-1))
    r=row(E,b'=',0,(D,1));term(r[:,None],kap,-w);row(G,b'>',0,(kap,1));row(G,b'<',0,(kap,1),(q[:,None],-1));row(G,b'<',0,(kap,1),(wr,-1));row(G,b'>',-1,(kap,1),(q[:,None],-1),(wr,-1));tw=d*w;r=row((1,),b'>',.7*tw.sum());term(r,kap,.3*tw);term(r,q,.7*tw.sum(axis=1));row((1,),b'=',0,(pl,1),(theta[0],-1),(theta[1],1));row((1,),b'<',0,(pl,-1),(ul,-1));row((1,),b'<',0,(pl,1),(ul,-1));row((2,),b'=',0,(pl,np.array([1,-1])),(pc,1),(ph,-1),(pi,-1));row((2,),b'<',0,(pc,1),(z,-1));row((2,),b'<',np.array([w.sum(),0]),(ph,1));r=row((2,),b'=',0,(pc,1));term(r[:,None],f,-1);row(E,b'=',0,(D,1),(f[0],-1),(f[1],-1));row(G,b'=',1,(wr,1),(w0,1));row(G,b'<',0,(wr,1),(x[:,None],-1));row(G,b'<',0,(psi,1),(u,-1));row(G,b'<',0,(psi,1),(x[:,None],-M));row(G,b'>',-M,(psi,1),(u,-1),(x[:,None],-M));row(G,b'<',d,(lam,1),(u,-1));row(G,b'<',d+1,(lam,1));row(G,b'<',0,(wr,d),(w0,d+1),(lam,-1),(psi,1))
    c=hydrogen_cost(p,ix,nv);nonzero=np.flatnonzero(c);r=row((1,),b'=',0,(nv,1));term(r,nonzero,-c[nonzero]);nv+=1;mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(start,nv)).tocsc();mat.eliminate_zeros();vt=np.full(nv,b'C');ub=np.full(nv,np.inf);lb=np.zeros(nv);lb[-1]=lower;c=np.zeros(nv);c[-1]=1
    for key in ('x','uc','v','phi','delta','epsilon','wr','w0'):vt[ix[key]]=b'B';ub[ix[key]]=1
    ub[q]=ub[kap]=1
    for key in ('alpha','theta','pline','lam'):lb[ix[key]]=-np.inf
    return mat,np.concatenate(right),np.concatenate(senses),c,lb,ub,vt

def hydrogen_named(p,ix,nv,vals):
    import numpy as np
    n=p[0];I=[f'i{i}' for i in range(n)];N=['n0','n1'];out={};node={'z':'z','pc':'p_c','ph':'p_h','pi_node':'p_i','theta':'theta'};site={'x':'x','q':'q','y':'y','D':'D','uc':'ucover','v':'v','alpha':'alpha','beta':'beta'}
    if not isinstance(vals,dict) or len(vals)!=nv:raise ValueError('Incomplete network solution')
    for g,k in site.items():out[g]=np.array([vals[k+'_'+i] for i in I])
    for g,k in node.items():out[g]=np.array([vals[k+'_'+j] for j in N]);
    out['f']=np.array([[vals[f'f_{m}_{i}'] for i in I] for m in N]);out['uline']=np.array([vals['uline_n0_n1']]);out['pline']=np.array([vals['p_n0_n1']]);out['phi']=np.array([[vals[f'phi_{i}_{j}'] for j in I] for i in I]);
    for g in ('delta','epsilon'):out[g]=np.array([[[vals[f'{g}_{i}_{j}_{k}'] for k in I] for j in I] for i in I]);
    def rt(g,i,j):
        trip='T'+i+'_'+j;route='r'+trip
        return {'wr':f'w_{trip}_{route}','w0':f'w_{trip}_0','kappa':f'kappa_{trip}_{route}','lam':f'lambda_{trip}','pi':f'pi_{route}_{i}','psi':f'psi_{route}_{i}'}[g]
    for g in ('wr','w0','kappa','lam','pi','psi'):out[g]=np.array([[vals[rt(g,i,j)] for j in I] for i in I])
    return out

def hydrogen_check(data,sol,tol=1.e-5):
    if data['hydrogen_network'].get('grid'):return star_check(data,sol,tol)
    import numpy as np
    p=hydrogen_arrays(data);n,d,w,mu,op,tr=p;ix,nv=hydrogen_layout(n);m=sol.get('hydrogen_decisions');arr={k:np.asarray(m[k],dtype=float) for k in ix} if m is not None else hydrogen_named(p,ix,nv,sol.get('decision_values',sol.get('variables')))
    if any(a.shape!=ix[k].shape or not np.isfinite(a).all() for k,a in arr.items()):raise ValueError('Invalid network decision shape or nonfinite value')
    x,q,y,D,uc,v,a,b,phi,delta,eps,z,pc,ph,pi,theta,ul,pl,f,wr,w0,kap,lam,u,psi=(arr[k] for k in ('x','q','y','D','uc','v','alpha','beta','phi','delta','epsilon','z','pc','ph','pi_node','theta','uline','pline','f','wr','w0','kappa','lam','pi','psi'));I=np.arange(n);J=(I+1)%n;off=~np.eye(n,dtype=bool);M=2+d.max();rows=0;rep={}
    def add(key,*items):
        nonlocal rows
        for item in items:
            ar=np.asarray(item);rep[key]=max(rep.get(key,0.),float(ar.max(initial=0)));rows+=ar.size
    add('site_open',q-x,abs(phi[I,I]-x));rhs=d*wr+(d+1)*(w0+phi);add('trip distance',(rhs-d-1-d)[off],(d-rhs)[off]);served=(mu*phi).sum(axis=1);add('coverage indicator',uc-served,served-mu.sum(axis=1)*uc-1);contrast=phi[I,I]-phi[I,J];add('rotated cones',a*a-q*b,contrast**2-(1-q)*b);add('risk mean',abs(a-(mu*eps[:,I,I]).sum(axis=1)+v));var=delta[I,I,I]-delta[I,I,J]-delta[I,J,I]+delta[I,J,J];add('risk variance',abs(b-var-np.einsum('ij,ik,ijk->i',mu,mu,eps)-v+2*(mu*eps[:,I,I]).sum(axis=1)));add('open and covered',v-x,v-uc,x+uc-1-v);add('capacity',D-y,y-w.sum(axis=1)*x);l,r=phi[:,:,None],phi[:,None,:];add('pair products',delta-l,delta-r,l+r-1-delta);add('covered pair products',eps-v[:,None,None],eps-l,eps-r,v[:,None,None]+l+r-2-eps);add('hydrogen demand',abs(D-(w*kap).sum(axis=1)));add('route fraction',-kap,kap-q[:,None],kap-wr,q[:,None]+wr-1-kap);tw=d*w;add('fairness',.7*((1-q)*(tw.sum(axis=1))).sum()-.3*(tw*kap).sum());add('electrical line',abs(pl-theta[0]+theta[1]),-pl-ul,pl-ul);add('network power',abs(np.array([pl[0],-pl[0]])+pc-ph-pi),pc-z,ph-np.array([w.sum(),0]),abs(pc-f.sum(axis=1)));add('delivery',abs(D-f.sum(axis=0)));add('route eligibility and dual',abs(wr+w0-1),wr-x[:,None],psi-u,psi-M*x[:,None],u-M*(1-x[:,None])-psi,lam-u-d,lam-d-1,d*wr+(d+1)*w0-lam+psi)
    dom=0.
    for key,ar in arr.items():
        if key not in ('alpha','theta','pline','lam'):dom=max(dom,float(-ar.min()))
        if key in ('x','uc','v','phi','delta','epsilon','wr','w0'):dom=max(dom,float(abs(ar-np.rint(ar)).max()),float(ar.max()-1))
        if key in ('q','kappa'):dom=max(dom,float(ar.max()-1))
    obj=float(op@y+z.sum()+ul.sum()+ph.sum()+3*pi.sum()+(tr*f).sum());rep['domain']=dom;rep['objective']=abs(obj-sol.get('objective_value',sol.get('objective')));return dict(passed=bool(max(rep.values())<=tol),variables=nv,constraints=rows,residuals=rep,objective_recomputed=obj,method='every original site-trip linking, rank-one risk cone, product, renewable power flow, route primal-dual condition, and objective')

def hydrogen_master_option_audit(parts):
    """Check that every station's attainable service fraction has a retained pattern."""
    n, distances, weights, served, opening, transport = parts
    if not ((served == served.astype('int64')).all()
            and (distances >= 1).all() and (weights >= 1).all()
            and (opening >= 0).all() and (transport >= 0).all()):
        raise ValueError('The compact proof needs positive integral demands and nonnegative costs')
    checked = 0
    for i in range(n):
        after = (i+1) % n
        sums = 1 << int(served[i, i])
        for j in range(n):
            if j not in (i, after):
                sums |= sums << int(served[i, j])
        expected = {0., 1.}
        for demand in range(sums.bit_length()):
            if sums & (1 << demand):
                squared = (demand-1)**2
                expected.add(squared / (squared+1.))
        representatives = hydrogen_options(served[i], i)
        if {fraction for fraction, _ in representatives} != expected:
            raise ValueError(f'Incomplete compact station patterns for {i}')
        for fraction, bits in representatives:
            if fraction == 0 and bits == 0:
                continue
            if not bits & (1 << i):
                raise ValueError(f'Station {i} pattern has no diagonal opening')
            if bits & (1 << after):
                mapped = 1.
            else:
                demand = sum(int(served[i, j]) for j in range(n) if bits & (1 << j))
                squared = (demand-1)**2
                mapped = squared / (squared+1.)
            if fraction != mapped:
                raise ValueError(f'Station {i} pattern has the wrong service fraction')
        checked += len(representatives)
    return checked


def solve_hydrogen_complete_master(data, deadline):
    import time, math
    parts = hydrogen_arrays(data)
    n = parts[0]
    ix, nv = hydrogen_layout(n)
    checked_patterns = hydrogen_master_option_audit(parts)
    q, phi, certificate = hydrogen_master(parts, 3600., exact_deadline=deadline)
    values = hydraulic_point(parts, q, phi, ix, nv)
    objective = float(hydrogen_cost(parts, ix, nv) @ values)
    metadata = certificate['complete_master_native']
    closed = metadata['raw_status'] == 2
    raw_bound = metadata['raw_native_bound']
    bound = min(objective, raw_bound) if math.isfinite(raw_bound) else certificate['lower_bound']
    metadata.update(
        source_patterns_audited=checked_patterns,
        full_model_proof=closed,
        proof_scope='All original fixed-covariance station, route, coverage, and renewable network variables',
    )
    certificate.update(
        full_model_justification=(
            'The diagonal site binary equals the opening flag. A closed site supplies zero. '
            'At an open site the route primal and dual rows force every trip onto the cheaper path. '
            'The two rank-one quadratic rows pin its service fraction to one when the successor '
            'is selected, and otherwise to (served-1)^2/(1+(served-1)^2). '
            'Subset-sum coverage verifies every possible fraction. A shared covering row imposes '
            'the complete system target. The single renewable source has capacity for all trips, '
            'and the minimum source or downstream route cost gives the exact linear supply cost.'
        ),
    )
    certificate.pop('complete_master_native')
    solution = dict(
        status='optimal' if closed else 'feasible_not_proven_optimal',
        objective_value=objective,
        best_bound=bound,
        mip_gap=max(0., objective-bound)/max(1., abs(objective)),
        independent_bound=certificate,
        solver_metadata=metadata,
        hydrogen_decisions={key: values[positions].tolist() for key, positions in ix.items()},
    )
    solution['validation'] = hydrogen_check(data, solution)
    if not solution['validation']['passed']:
        raise ValueError(solution['validation'])
    return solution


def solve_hydrogen_network(data,limit=3600):
    if data['hydrogen_network'].get('grid'):return solve_star_network(data,limit)
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));
    if os.getenv('BENCHMARK_P0034_COMPLETE_MASTER')=='1':
        return solve_hydrogen_complete_master(data,deadline)
    p=hydrogen_arrays(data);n=p[0];ix,nv=hydrogen_layout(n);q,phi,proof=hydrogen_master(p,min(55.,max(.1,deadline-time.monotonic()-30)));initial=hydraulic_point(p,q,phi,ix,nv);lower=proof['lower_bound'];obj0=float(hydrogen_cost(p,ix,nv)@initial);initial=np.r_[initial,obj0];mat,rhs,sense,c,lb,ub,vt=hydrogen_matrix(p,ix,nv,lower);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt
            def var(idx):return m.getVarByName('C'+str(int(idx)))
            for i in range(n):
                a,bb,qq=var(ix['alpha'][i]),var(ix['beta'][i]),var(ix['q'][i]);contrast=var(ix['phi'][i,i])-var(ix['phi'][i,(i+1)%n]);m.addQConstr(a*a<=qq*bb);m.addQConstr(contrast*contrast<=(1-qq)*bb)
            m.update();m.setAttr('Start',initial)
            m.Params.MIPGap=0.;m.Params.MIPGapAbs=0.;m.Params.NodefileStart=.25
            native_started=time.monotonic()
            m.Params.TimeLimit=max(0.,deadline-native_started);m.optimize();native_returned=time.monotonic();native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else initial;bound=max(lower,m.ObjBound) if abs(m.ObjBound)<gp.GRB.INFINITY else lower;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs+m.NumQConstrs),quadratic_rows=m.NumQConstrs,nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),native_time_limit_seconds=m.Params.TimeLimit,native_started_monotonic=native_started,native_returned_monotonic=native_returned)
    def export(v):
        objective=float(c@v);return dict(status='optimal' if native and md['raw_status']==2 and v is not initial else 'feasible_not_proven_optimal',objective_value=objective,best_bound=bound,mip_gap=abs(objective-bound)/max(1.,abs(objective)),independent_bound=proof,solver_metadata=md,hydrogen_decisions={k:v[j].tolist() for k,j in ix.items()})
    sol=export(v);sol['validation']=hydrogen_check(data,sol)
    if not sol['validation']['passed']:sol=export(initial);sol['validation']=hydrogen_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def solve(data):
    start_time = time_module.time()
    if "hydrogen_network" in data:return solve_hydrogen_network(data)

    I = _require_list(data, "I")
    N = _require_list(data, "N")
    T = _require_list(data, "T")
    L = _require_list(data, "L")
    R_t = _require_dict(data, "R_t")
    S_tr = _require_dict(data, "S_tr")
    o_t = _require_dict(data, "o(t)")
    pair_trip = _optional_dict(data, "pair_trip")

    c_i_r = _require_dict(data, "c_i^r")
    c_m_p = _require_dict(data, "c_m^p")
    c_mn_u = _require_dict(data, "c_mn^u")
    c_m_h = _require_dict(data, "c_m^h")
    c_m_i = _require_dict(data, "c_m^i")
    c_mi_t = _require_dict(data, "c_mi^t")
    mu_ij = _require_dict(data, "mu_ij")
    b_i = _require_dict(data, "b_i")
    d_ij = _require_dict(data, "d_ij")
    sigma_cov = _require_dict(data, "sigma_(ij1)(ij2)")
    Sigma_i_sqrt = _require_dict(data, "Sigma_i_sqrt")
    Y_i = _require_dict(data, "Y_i")
    N_t_weight = _require_dict(data, "N_t")
    eta_rk = _require_dict(data, "eta_rk")
    route_length = _require_dict(data, "l_r")
    bar_l_t = _require_dict(data, "bar_l_t")
    s_t = _require_dict(data, "s_t")
    b_mn = _require_dict(data, "b_mn")
    g_m_h = _require_dict(data, "g_m^h")
    M_big = float(data["M"])
    gamma = float(data["gamma"])
    Gamma = float(data["Gamma"])
    xi = float(data["xi"])
    tau = float(data["tau"])
    rho = float(data["rho"])

    arcs = []
    for arc in L:
        if not isinstance(arc, (list, tuple)) or len(arc) != 2:
            raise ValueError("Each element of L must be an arc (m,n).")
        arcs.append((arc[0], arc[1]))

    trips_by_origin = {i: [] for i in I}
    for t in T:
        origin = _lookup(o_t, t, "o(t)")
        if origin not in I:
            raise ValueError(f"Trip {t} has origin outside I")
        trips_by_origin[origin].append(t)
    trips_for_product = data.get("T_i",trips_by_origin)
    for i in I:
        if any(t not in T for t in _lookup(trips_for_product,i,"T_i")):
            raise ValueError("T_i contains unknown trips")

    import math
    for i in I:
        rows = _lookup(Sigma_i_sqrt,i,"Sigma_i_sqrt")
        for j1 in I:
            for j2 in I:
                product=sum(float(_lookup(row,j1,"Sigma_i_sqrt"))*float(_lookup(row,j2,"Sigma_i_sqrt")) for row in rows.values())
                target=float(_dig(sigma_cov,[i,j1,j2],"sigma_(ij1)(ij2)"))
                if not math.isclose(product,target,rel_tol=1e-8,abs_tol=1e-10):
                    raise ValueError("Sigma_i_sqrt transpose-product differs from covariance")
    model = _new_model("Single_Level_MISOCP")
    model.ModelSense = GRB.MINIMIZE

    x = {i: model.addVar(vtype=GRB.BINARY, name=f"x_{i}") for i in I}
    q = {i: model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"q_{i}") for i in I}
    y = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"y_{i}") for i in I}
    D = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"D_{i}") for i in I}
    phi = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"phi_{i}_{j}") for i in I for j in I}
    u_cover = {i: model.addVar(vtype=GRB.BINARY, name=f"ucover_{i}") for i in I}
    v_link = {i: model.addVar(vtype=GRB.BINARY, name=f"v_{i}") for i in I}
    alpha = {i: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"alpha_{i}") for i in I}
    beta = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"beta_{i}") for i in I}
    delta = {(i, j1, j2): model.addVar(vtype=GRB.BINARY, name=f"delta_{i}_{j1}_{j2}") for i in I for j1 in I for j2 in I}
    epsilon = {(i, j1, j2): model.addVar(vtype=GRB.BINARY, name=f"epsilon_{i}_{j1}_{j2}") for i in I for j1 in I for j2 in I}
    z = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"z_{m}") for m in N}
    p_c = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_c_{m}") for m in N}
    p_h = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_h_{m}") for m in N}
    p_i_var = {m: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_i_{m}") for m in N}
    theta = {m: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"theta_{m}") for m in N}
    u_line = {(m, n): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"uline_{m}_{n}") for (m, n) in arcs}
    p_line = {(m, n): model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"p_{m}_{n}") for (m, n) in arcs}
    f = {(m, i): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_{m}_{i}") for m in N for i in I}
    w_route = {(t, r): model.addVar(vtype=GRB.BINARY, name=f"w_{t}_{r}") for t in T for r in _lookup(R_t, t, "R_t")}
    w_zero = {t: model.addVar(vtype=GRB.BINARY, name=f"w_{t}_0") for t in T}
    kappa = {(t, r): model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"kappa_{t}_{r}") for t in T for r in _lookup(R_t, t, "R_t")}
    lambda_t = {t: model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f"lambda_{t}") for t in T}
    # The fixed model indexes pi and psi by (r,k), not by (t,r,k).
    route_facilities = {(r,k) for t in T for r in _lookup(R_t,t,"R_t")
                        for k in _dig(S_tr,[t,r],"S_tr")}
    pi_shared = {(r,k):model.addVar(lb=0.0,name=f"pi_{r}_{k}") for r,k in route_facilities}
    psi_shared = {(r,k):model.addVar(lb=0.0,name=f"psi_{r}_{k}") for r,k in route_facilities}
    pi_var = {(t,r,k):pi_shared[r,k] for t in T for r in _lookup(R_t,t,"R_t")
              for k in _dig(S_tr,[t,r],"S_tr")}
    psi = {(t,r,k):psi_shared[r,k] for t in T for r in _lookup(R_t,t,"R_t")
           for k in _dig(S_tr,[t,r],"S_tr")}

    model.setObjective(
        gp.quicksum(float(_lookup(c_i_r, i, "c_i^r")) * y[i] for i in I)
        + gp.quicksum(float(_lookup(c_m_p, m, "c_m^p")) * z[m] for m in N)
        + gp.quicksum(float(_dig(c_mn_u, [m, n], "c_mn^u")) * u_line[(m, n)] for (m, n) in arcs)
        + xi * tau * gp.quicksum(float(_lookup(c_m_h, m, "c_m^h")) * p_h[m] + float(_lookup(c_m_i, m, "c_m^i")) * p_i_var[m] for m in N)
        + xi * gp.quicksum(float(_dig(c_mi_t, [m, i], "c_mi^t")) * f[(m, i)] for m in N for i in I)
    )

    for i in I:
        model.addConstr(q[i] <= x[i])

    for i in I:
        for j in I:
            if i == j:
                model.addConstr(phi[(i, i)] == x[i])
                continue
            trip = _trip_key(pair_trip, i, j)
            routes = _lookup(R_t, trip, "R_t")
            lhs = gp.quicksum(_route_length(route_length, trip, r) * w_route[(trip, r)] for r in routes)
            bar_l_value = float(_lookup(bar_l_t, trip, "bar_l_t"))
            model.addConstr(lhs + bar_l_value * (w_zero[trip] + phi[(i, j)] - 1.0) <= (1.0 + gamma) * float(_dig(d_ij, [i, j], "d_ij")))
            model.addConstr((1.0 + gamma) * float(_dig(d_ij, [i, j], "d_ij")) <= lhs + bar_l_value * (w_zero[trip] + phi[(i, j)]))

    for i in I:
        served_expr = gp.quicksum(float(_dig(mu_ij, [i, j], "mu_ij")) * phi[(i, j)] for j in I)
        mu_sum = sum(float(_dig(mu_ij, [i, j], "mu_ij")) for j in I)
        model.addConstr(float(_lookup(b_i, i, "b_i")) * u_cover[i] <= served_expr)
        model.addConstr(served_expr <= mu_sum * u_cover[i] + float(_lookup(b_i, i, "b_i")))

        model.addQConstr((q[i] + beta[i]) * (q[i] + beta[i]) >= (q[i] - beta[i]) * (q[i] - beta[i]) + 4.0 * alpha[i] * alpha[i])

        soc_tail = gp.QuadExpr()
        sigma_rows = _lookup(Sigma_i_sqrt, i, "Sigma_i_sqrt")
        for row_key, row_vals in sigma_rows.items():
            if not isinstance(row_vals, dict):
                raise ValueError("Each Sigma_i_sqrt[i][row] must be a dictionary over j.")
            comp = gp.quicksum(float(_lookup(row_vals, j, "Sigma_i_sqrt")) * phi[(i, j)] for j in I)
            soc_tail += 4.0 * comp * comp
        model.addQConstr((1.0 - q[i] + beta[i]) * (1.0 - q[i] + beta[i]) >= (1.0 - q[i] - beta[i]) * (1.0 - q[i] - beta[i]) + soc_tail)

        model.addConstr(
            alpha[i] == gp.quicksum(float(_dig(mu_ij, [i, j], "mu_ij")) * epsilon[(i, j, j)] for j in I) - float(_lookup(b_i, i, "b_i")) * v_link[i]
        )
        model.addConstr(
            beta[i]
            == gp.quicksum(float(_dig(sigma_cov, [i, j1, j2], "sigma_(ij1)(ij2)")) * delta[(i, j1, j2)] for j1 in I for j2 in I)
            + gp.quicksum(
                float(_dig(mu_ij, [i, j1], "mu_ij")) * float(_dig(mu_ij, [i, j2], "mu_ij")) * epsilon[(i, j1, j2)]
                for j1 in I
                for j2 in I
            )
            + float(_lookup(b_i, i, "b_i")) * float(_lookup(b_i, i, "b_i")) * v_link[i]
            - 2.0 * float(_lookup(b_i, i, "b_i")) * gp.quicksum(float(_dig(mu_ij, [i, j], "mu_ij")) * epsilon[(i, j, j)] for j in I)
        )

        model.addConstr(v_link[i] <= x[i])
        model.addConstr(v_link[i] <= u_cover[i])
        model.addConstr(v_link[i] >= x[i] + u_cover[i] - 1.0)

        model.addConstr(D[i] <= y[i])
        model.addConstr(y[i] <= float(_lookup(Y_i, i, "Y_i")) * x[i])

    for i in I:
        for j1 in I:
            for j2 in I:
                model.addConstr(delta[(i, j1, j2)] <= phi[(i, j1)])
                model.addConstr(delta[(i, j1, j2)] <= phi[(i, j2)])
                model.addConstr(delta[(i, j1, j2)] >= phi[(i, j1)] + phi[(i, j2)] - 1.0)

                model.addConstr(epsilon[(i, j1, j2)] <= v_link[i])
                model.addConstr(epsilon[(i, j1, j2)] <= phi[(i, j1)])
                model.addConstr(epsilon[(i, j1, j2)] <= phi[(i, j2)])
                model.addConstr(epsilon[(i, j1, j2)] >= v_link[i] + phi[(i, j1)] + phi[(i, j2)] - 2.0)

    for i in I:
        model.addConstr(
            D[i]
            == gp.quicksum(
                float(_lookup(N_t_weight, t, "N_t")) * float(_dig(eta_rk, [t, r, i], "eta_rk")) * kappa[(t, r)]
                for t in T
                for r in _lookup(R_t, t, "R_t")
            )
        )

    for i in I:
        for t in _lookup(trips_for_product,i,"T_i"):
            for r in _lookup(R_t, t, "R_t"):
                model.addConstr(kappa[(t, r)] >= 0.0)
                model.addConstr(kappa[(t, r)] <= q[i])
                model.addConstr(kappa[(t, r)] <= w_route[(t, r)])
                model.addConstr(kappa[(t, r)] >= q[i] + w_route[(t, r)] - 1.0)

    lhs_fair = (1.0 - Gamma) * gp.quicksum(
        float(_lookup(N_t_weight, t, "N_t"))
        * gp.quicksum(_route_length(route_length, t, r) * kappa[(t, r)] for r in _lookup(R_t, t, "R_t"))
        for i in I
        for t in trips_by_origin[i]
    )
    rhs_fair = Gamma * gp.quicksum(
        (1.0 - q[i]) * gp.quicksum(float(_lookup(s_t, t, "s_t")) * float(_lookup(N_t_weight, t, "N_t")) for t in trips_by_origin[i])
        for i in I
    )
    model.addConstr(lhs_fair >= rhs_fair)

    for (m, n) in arcs:
        model.addConstr(p_line[(m, n)] == float(_dig(b_mn, [m, n], "b_mn")) * (theta[m] - theta[n]))
        model.addConstr(-u_line[(m, n)] <= p_line[(m, n)])
        model.addConstr(p_line[(m, n)] <= u_line[(m, n)])

    for m in N:
        model.addConstr(
            gp.quicksum(p_line[(mm, nn)] for (mm, nn) in arcs if mm == m) + p_c[m]
            == gp.quicksum(p_line[(mm, nn)] for (mm, nn) in arcs if nn == m) + p_h[m] + p_i_var[m]
        )
        model.addConstr(p_c[m] <= z[m])
        model.addConstr(p_h[m] <= float(_lookup(g_m_h, m, "g_m^h")))
        model.addConstr(tau * p_c[m] == rho * gp.quicksum(f[(m, i)] for i in I))

    for i in I:
        model.addConstr(D[i] == gp.quicksum(f[(m, i)] for m in N))

    for t in T:
        routes = _lookup(R_t, t, "R_t")
        model.addConstr(gp.quicksum(w_route[(t, r)] for r in routes) + w_zero[t] == 1.0)
        for r in routes:
            reachable = _lookup(_lookup(S_tr, t, "S_tr"), r, "S_tr")
            for k in reachable:
                model.addConstr(w_route[(t, r)] <= x[k])
                model.addConstr(psi[(t, r, k)] <= pi_var[(t, r, k)])
                model.addConstr(psi[(t, r, k)] <= M_big * x[k])
                model.addConstr(psi[(t, r, k)] >= pi_var[(t, r, k)] - M_big * (1.0 - x[k]))
            model.addConstr(_route_length(route_length, t, r) >= lambda_t[t] - gp.quicksum(pi_var[(t, r, k)] for k in reachable))
        model.addConstr(float(_lookup(bar_l_t, t, "bar_l_t")) >= lambda_t[t])
        model.addConstr(
            gp.quicksum(_route_length(route_length, t, r) * w_route[(t, r)] for r in routes) + float(_lookup(bar_l_t, t, "bar_l_t")) * w_zero[t]
            <= lambda_t[t] - gp.quicksum(psi[(t, r, k)] for r in routes for k in _lookup(_lookup(S_tr, t, "S_tr"), r, "S_tr"))
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_i": {str(i): (x[i].X if has_solution else None) for i in I},
        "q_i": {str(i): (q[i].X if has_solution else None) for i in I},
        "y_i": {str(i): (y[i].X if has_solution else None) for i in I},
        "z_m": {str(m): (z[m].X if has_solution else None) for m in N},
    }

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
