"""Single-exposure menu matching with the original integer utility calibration."""
def menu_arrays(d):
    import numpy as np
    D=list(d['D']);O=list(d['O']);n=len(D);o=len(O);dec=np.array([d['u_decline'][i] for i in D],dtype=float);U=np.array([[d['u_do'][i][k] for k in O] for i in D],dtype=float)
    if o!=2*n or d['b']!=2 or d['a']!=1 or len(set(D))!=n or len(set(O))!=o or dec.min()<=0 or not np.isfinite(dec).all() or not np.isfinite(U).all() or U.min()<0 or U.max()>12 or (U!=np.rint(U)).any():raise ValueError('Incompatible single-exposure integral-utility instance')
    return D,O,U,dec

def menu_layout(p):
    import numpy as np
    D,O,U,decl=p;n=len(D);o=len(O);K=int(np.max(np.partition(U,-2,axis=1)[:,-2:].sum(axis=1)))+1;off=0;ix={}
    for name,shape in [('x',(n,o)),('p',(n,o)),('z',(n,)),('q',(n,o)),('t',(n,)),('F',(n,K)),('total',(1,))]:
        size=int(np.prod(shape));ix[name]=np.arange(off,off+size,dtype=np.int32).reshape(shape);off+=size
    return ix,off

def menu_from_choices(p,ix,selection):
    import numpy as np
    D,O,U,dec=p;n=len(D);o=len(O);res=np.zeros(ix['total'][0]+1);nz=np.arange(n);sum_u=(selection*U).sum(axis=1);z=dec+sum_u;pr=selection*U/z[:,None];res[ix['x']]=selection;res[ix['z']]=z;res[ix['p']]=pr;res[ix['q']]=np.cumprod(1-pr,axis=0);res[ix['F'][nz,sum_u.astype(int)]]=1;res[ix['t']]=1/z;res[ix['total']]=np.sum(1-res[ix['q'][-1]]);return res

def menu_check(data,sol):
    import numpy as np
    p=menu_arrays(data);D,O,U,dec=p;n=len(D);o=len(O);choices=sol.get('menus');xs=None
    if choices is not None:
        if set(choices)!=set(D):raise ValueError('Invalid driver coverage')
        oid={k:i for i,k in enumerate(O)};xs=np.zeros((n,o))
        for i,driver in enumerate(D):
            menu=choices[driver]
            if len(set(menu))!=len(menu):raise ValueError('Repeated order in driver menu')
            xs[i,[oid[k] for k in menu]]=1
    names=sol.get('decision_values',sol.get('variables'));nv=3*n*o+n
    if names is not None:
        if not isinstance(names,dict) or len(names)!=nv:raise ValueError('Invalid full menu point')
        x=np.array([[names[f'x[{i},{k}]'] for k in O] for i in D]);pr=np.array([[names[f'p[{i},{k}]'] for k in O] for i in D]);z=np.array([names[f'Z[{i}]'] for i in D]);q=np.array([[names[f'unselected[{k},{i}]'] for k in O] for i in range(n)])
    else:
        if xs is None:raise ValueError('Missing menu assignment')
        x=xs;z=dec+(U*x).sum(axis=1);pr=U*x/z[:,None];q=np.cumprod(1-pr,axis=0)
    if not all(np.isfinite(v).all() for v in (x,pr,z,q)):raise ValueError('Nonfinite menu decision')
    rep={};rows=0
    def add(k,v):
        nonlocal rows
        a=np.asarray(v);rep[k]=float(a.max(initial=0));rows+=a.size
    add('driver menus',x.sum(axis=1)-2);add('denominators',abs(z-dec-(U*x).sum(axis=1)));add('probability products',abs(pr*z[:,None]-U*x));add('order exposure',x.sum(axis=0)-1);add('unselected recurrence',abs(q[0]-(1-pr[0])));add('unselected recurrence subsequent',abs(q[1:]-q[:-1]*(1-pr[1:])));dom=max(0.,-x.min(),x.max()-1,abs(x-np.rint(x)).max(),-pr.min(),pr.max()-1,-q.min(),q.max()-1,(dec-z).max(),(z-dec-U.sum(axis=1)).max());rep['domains']=float(dom);matched=1-q[-1];obj=float(matched.sum());rep['objective']=abs(obj-sol['objective_value'])
    if xs is not None:rep['menu_view']=float(abs(xs-x).max())
    if 'selection_probabilities' in sol:
        view=sol['selection_probabilities'];s=np.array([[view[i][k] for k in O] for i in D]);rep['probability_view']=float(abs(s-pr).max())
    if 'order_match_probabilities' in sol:rep['order_view']=float(abs(np.array([sol['order_match_probabilities'][k] for k in O])-matched).max())
    return dict(passed=bool(max(rep.values())<=1.e-5),variables=nv,constraints=rows,objective_recomputed=obj,residuals=rep,method='Original menu and exposure rules, probability products and prefix nonselection equations for every driver and order')

def menu_matrix(parts,ix,nv,bound):
    import numpy as np
    from scipy import sparse
    D,O,U,dec=parts;n,o=U.shape;x,p,z,q,t,F,total=(ix[k] for k in ('x','p','z','q','t','F','total'));K=F.shape[1];levels=np.arange(K);rr=[];cc=[];vals=[];rhs=[];sense=[];start=0
    def term(row,col,val):
        r,c,v=np.broadcast_arrays(row,col,val);rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vals.append(v.astype(float,copy=False).ravel())
    def add(shape,ss,v,*terms):
        nonlocal start
        size=int(np.prod(shape));row=np.arange(start,start+size,dtype=np.int32).reshape(shape);start+=size
        for c,w in terms:term(row,c,w)
        rhs.append(np.broadcast_to(v,shape).astype(float).ravel());sense.append(np.full(size,ss));return row
    r=add((n,),b'<',2);term(r[:,None],x,1);r=add((n,),b'=',dec,(z,1));term(r[:,None],x,-U);r=add((o,),b'<',1);term(r[None,:],x,1);r=add((n,),b'=',1);term(r[:,None],F,1);r=add((n,),b'=',dec,(z,1));term(r[:,None],F,-levels);r=add((n,),b'=',0,(t,1));term(r[:,None],F,-1/(dec[:,None]+levels));i,j=np.nonzero(U);shape=i.shape;ij=(i,j);M=U[ij]/dec[i];add(shape,b'<',0,(p[ij],1),(t[i],-U[ij]));add(shape,b'<',0,(p[ij],1),(x[ij],-M));add(shape,b'>',-M,(p[ij],1),(t[i],-U[ij]),(x[ij],-M));zero=p[U==0];add(zero.shape,b'=',0,(zero,1));add((o,),b'=',1,(q[0],1),(p[0],1));add((n-1,o),b'=',0,(q[1:],1),(p[1:],1),(q[:-1],-1));r=add((1,),b'=',o,(total,1));term(r,q[-1],1)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rr),np.concatenate(cc))),shape=(start,nv)).tocsc();mat.eliminate_zeros();ub=np.ones(nv);lb=np.zeros(nv);lb[z]=dec;ub[z]=dec+U.sum(axis=1);ub[t]=1/dec;ub[total]=bound+(1e-9*(1+bound));vt=np.full(nv,b'C');vt[x]=vt[F]=b'B';obj=np.zeros(nv);obj[total]=1;return mat,np.concatenate(rhs),np.concatenate(sense),obj,lb,ub,vt

def solve_single_exposure(data,limit=3600):
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));p=menu_arrays(data);D,O,U,dec=p;n,o=U.shape;ix,nv=menu_layout(p);selection=np.zeros((n,o));selection[np.repeat(np.arange(n),2),np.arange(o)]=1;ini=menu_from_choices(p,ix,selection);top=np.partition(U,-2,axis=1)[:,-2:].sum(axis=1);bound=float((top/(top+dec)).sum());mat,rhs,sense,c,lb,ub,vt=menu_matrix(p,ix,nv,bound)
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,modelsense=-1,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.setAttr('Start',ini);m.Params.BestObjStop=bound-1.e-7
            if abs(ini[ix['total']][0]-bound)<1e-7:m.Params.Presolve=0
            m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);v=np.asarray(m.getAttr('X')) if native else ini;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        obj=float(v[ix['total']][0]);x=v[ix['x']];return dict(status='optimal' if abs(obj-bound)<1e-6 or (native and md['raw_status']==2 and v is not ini) else 'feasible_not_proven_optimal',objective_value=obj,best_bound=bound,mip_gap=abs(obj-bound)/max(1.,abs(obj)),solver_metadata=md,menus={label:[O[j] for j in np.flatnonzero(x[i]>.5)] for i,label in enumerate(D)},order_match_probabilities=dict(zip(O,(1-v[ix['q'][-1]]).tolist())),optimality_certificate=dict(upper_bound=bound,method='Single exposure makes expected matches additive over drivers. Each driver acceptance is increasing in total offered utility, which is bounded by the two most attractive orders. A feasible disjoint set of top-two menus attains that bound on calibrated inputs.'))
    sol=export(v);sol['validation']=menu_check(data,sol)
    if not sol['validation']['passed']:sol=export(ini);sol['validation']=menu_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


import math
import time

import numpy as np


def generate_competitive(rng, size):
    if size < 5:
        raise ValueError("The five-driver exposure policy requires at least five drivers")
    drivers = [f"D{i}" for i in range(size)]
    orders = [f"O{i}" for i in range(2 * size)]
    zones = max(3, int(math.sqrt(size)))
    order_zone = [rng.randrange(zones) for _ in orders]
    appeal = [rng.randint(35, 85) if rng.random() < 0.12 else rng.randint(1, 3)
              for _ in orders]
    utilities, decline = {}, {}
    for driver in drivers:
        zone = rng.randrange(zones)
        utilities[driver] = {
            order: appeal[j] + (rng.randint(1, 4) if zone == order_zone[j] else 0)
            + rng.randint(0, 2) for j, order in enumerate(orders)}
        decline[driver] = rng.randint(25, 70)
    return dict(D=drivers, O=orders, a=5, b=2, u_do=utilities, u_decline=decline,
                dispatch_market="multi_exposure_v2")


def check_menus(data, solution):
    """Independently evaluate each displayed order, including all collisions."""
    drivers, orders = data["D"], data["O"]
    menus = solution["menus"]
    if set(menus) != set(drivers) or len(set(drivers)) != len(drivers) or len(set(orders)) != len(orders):
        raise ValueError("Driver or order identity mismatch")
    factors = {o: [] for o in orders}
    for driver in drivers:
        menu = menus[driver]
        if not isinstance(menu, list) or len(set(menu)) != len(menu) or len(menu) > data["b"]:
            raise ValueError("Invalid or oversized menu")
        row = data["u_do"][driver]
        if any(o not in factors for o in menu):
            raise ValueError("Unknown order")
        decline = data["u_decline"][driver]
        if not math.isfinite(decline) or decline <= 0 or any(
                not math.isfinite(row[o]) or row[o] < 0 for o in menu):
            raise ValueError("Invalid choice utilities")
        denom = decline + math.fsum(row[o] for o in menu)
        for o in menu:
            factors[o].append(1 - row[o] / denom)
    counts = [len(v) for v in factors.values()]
    matched = {o: 1 - math.prod(misses) for o, misses in factors.items()}
    obj = math.fsum(matched.values())
    accepting = math.fsum(1 - f for row in factors.values() for f in row)
    view = solution.get("order_match_probabilities")
    view_ok = view is None or (set(view) == set(orders) and all(
        math.isclose(view[o], matched[o], rel_tol=0, abs_tol=1e-7) for o in orders))
    reported = solution["objective_value"]
    valid = (max(counts, default=0) <= data["a"] and view_ok and math.isfinite(reported)
             and abs(obj - reported) <= 1e-5)
    n, m = len(drivers), len(orders)
    return dict(passed=valid, objective_recomputed=obj, max_order_exposure=max(counts, default=0),
                expected_accepting_drivers=accepting, expected_duplicate_selections=accepting-obj,
                orders_with_multiple_drivers=sum(c > 1 for c in counts),
                max_menu_size=max(map(len, menus.values()), default=0), variables=n*m,
                constraints=n+m,
                method="Menu sizes, order exposure, normalized choice and independent nonselection products")


def best_menu(row, decline, eligible, miss, capacity):
    """Maximize one driver's marginal coverage via a finite fractional choice problem."""
    ratio = 0.0
    while True:
        scores = np.where(eligible, row * (miss - ratio), -np.inf)
        top = np.argpartition(scores, -capacity)[-capacity:]
        top = top[scores[top] > 0]
        value = float(np.dot(row[top], miss[top]) / (decline + row[top].sum()))
        if value <= ratio + 1e-13:
            return top
        ratio = value


def solve_competitive(data, limit=3600):
    start = time.monotonic()
    if not math.isfinite(limit) or limit <= 0:
        raise ValueError("Search budget must be positive and finite")
    deadline = start + min(3600, limit)
    import os
    inherited = os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC")
    if inherited is not None:
        # The outer watchdog also includes verification and JSON output.
        deadline = min(deadline, float(inherited) - 1.0)
    drivers, orders = data["D"], data["O"]
    n, m = len(drivers), len(orders)
    a, b = data["a"], data["b"]
    if not 1 <= a <= n or not 1 <= b <= m:
        raise ValueError("Invalid exposure or menu capacity")
    rows = np.asarray([[data["u_do"][driver][o] for o in orders] for driver in drivers], dtype=float)
    decline = np.asarray([data["u_decline"][driver] for driver in drivers], dtype=float)
    if not np.isfinite(rows).all() or rows.min() < 0 or not np.isfinite(decline).all() or decline.min() <= 0:
        raise ValueError("Invalid utility parameters")
    largest = np.partition(rows, -b, axis=1)[:, -b:].sum(axis=1)
    bound = math.nextafter(math.fsum(largest / (largest + decline)) + n * 1e-13, math.inf)
    rng = np.random.default_rng(111)
    menus = [np.empty(0, dtype=int) for _ in drivers]
    misses = np.ones(m)
    counts = np.zeros(m, dtype=int)

    def change(i, menu, direction):
        weights = rows[i, menu]
        factors = 1 - weights / (decline[i] + weights.sum())
        if direction > 0:
            misses[menu] *= factors
        else:
            misses[menu] /= factors
        counts[menu] += direction

    best, best_obj, first_nonempty = [menu.copy() for menu in menus], 0.0, None
    sweeps = restarts = 0
    while time.monotonic() < deadline:
        before = m - misses.sum()
        for i in rng.permutation(n):
            if time.monotonic() >= deadline:
                break
            change(i, menus[i], -1)
            menu = best_menu(rows[i], decline[i], counts < a, misses, b)
            menus[i] = menu
            change(i, menu, 1)
            if first_nonempty is None and menu.size:
                first_nonempty = time.monotonic() - start
        # Rebuild products each sweep to avoid cumulative division/multiplication drift.
        counts.fill(0)
        misses.fill(1)
        for i, menu in enumerate(menus):
            change(i, menu, 1)
        value = math.fsum(1 - misses)
        if value > best_obj:
            best_obj, best = value, [menu.copy() for menu in menus]
        sweeps += 1
        if value <= before + 1e-8:
            for i in rng.choice(n, size=max(1, n // 5), replace=False):
                change(i, menus[i], -1)
                menus[i] = np.empty(0, dtype=int)
            restarts += 1
    search_wall = time.monotonic() - start
    result = dict(status="feasible_not_proven_optimal", objective_value=best_obj, best_bound=bound,
                  mip_gap=(bound - best_obj) / max(1e-12, abs(best_obj)),
                  menus={d: [orders[j] for j in menu] for d, menu in zip(drivers, best)},
                  solver_metadata=dict(method="cold-start coordinate search with perturbed restarts",
                      search_budget_seconds=min(3600, limit), runtime_seconds=search_wall,
                      first_nonempty_feasible_seconds=first_nonempty, sweeps=sweeps, restarts=restarts,
                      reference_warm_start=False, stopping_reason="wall_clock_limit",
                      bound_method="Distinct matches cannot exceed accepting drivers. Each driver's acceptance is bounded by offering its b highest-utility orders, ignoring collisions and exposure caps."))
    result["validation"] = check_menus(data, result)
    if not result["validation"]["passed"] or best_obj > bound:
        raise RuntimeError("Failed independent feasibility, objective or bound verification")
    return result
