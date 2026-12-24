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

def _dig(mapping, keys, field_name):
    current = mapping
    for key in keys:
        if not isinstance(current, dict):
            raise KeyError(f"Missing nested path {keys!r} in {field_name}.")
        current = _lookup(current, key, field_name)
    return current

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
    model.Params.Threads = 2
    model.Params.OutputFlag = 0
    return model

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

"""Sparse matrix and certificate for the benchmark's three-action marketing LP."""
def marketing_coefficients(data):
    import numpy as np
    spec=data['population']
    if spec['encoding']!='individual_actions_pcg64_v1' or data['J']!=['mail','push','voucher'] or data['K']!=['A','B','C']:
        raise ValueError('Unexpected marketing index sets')
    n=spec['individuals_per_group']
    if type(n)is not int or n<2:raise ValueError('Invalid group size')
    shape=(3,n,3);rng=np.random.Generator(np.random.PCG64(spec['coefficient_seed']))
    return tuple(rng.uniform(lo,hi,size=shape) for lo,hi in ((.2,3.),(.4,1.6),(.6,1.4)))

def make_population(n,r):
    import numpy as np
    groups=['A','B','C'];actions=['mail','push','voucher']
    data=dict(J=actions,K=groups,population=dict(encoding='individual_actions_pcg64_v1',individuals_per_group=n,coefficient_seed=r.getrandbits(63)))
    price,cost,impact=marketing_coefficients(data)
    generator=np.random.Generator(np.random.PCG64(r.getrandbits(63)))
    witness=generator.uniform(.1,.6,size=(3,n,3));witness/=witness.sum(axis=2,keepdims=True)
    shares=witness.sum(axis=1);spend=np.einsum('gij,gij->g',cost,witness);effect=np.einsum('gij,gij->g',impact,witness)
    def by_action(values):return {g:dict(zip(actions,values[k].tolist())) for k,g in enumerate(groups)}
    data.update({'a_k^j':by_action(.92*shares),'b_k^j':by_action(1.06*shares),
                 'L_k':dict(zip(groups,(.965*spend).tolist())),'U_k':dict(zip(groups,(1.035*spend).tolist())),
                 'λ_j^{k_1k_2}':{j:{g:{h:1. for h in groups if h!=g} for g in groups} for j in actions},
                 'g_j^{k_1k_2}':{j:{g:{h:float((shares[k,a]-shares[l,a])/n+.012) for l,h in enumerate(groups) if h!=g} for k,g in enumerate(groups)} for a,j in enumerate(actions)},
                 'γ^{k_1k_2}':{g:{h:1. for h in groups if h!=g} for g in groups},
                 'h^{k_1k_2}':{g:{h:float((effect[k]-effect[l])/n+.015) for l,h in enumerate(groups) if h!=g} for k,g in enumerate(groups)}})
    return data,dict(generation='normalized positive random allocations, individually capped at one'),dict(group_spend=spend.tolist(),group_action_mass=shares.tolist(),max_individual_use=1.)

def marketing_ranges(data):
    """Use group subtotals to evaluate the original action, budget and fairness rows."""
    import numpy as np
    groups=data['K'];actions=data['J'];n=data['population']['individuals_per_group']
    lower=[];upper=[];weights=[]
    def row(terms,lo,hi):
        w=np.zeros(15)
        for i,v in terms.items():w[i]=v
        weights.append(w);lower.append(lo);upper.append(hi)
    for g,G in enumerate(groups):
        for j,J in enumerate(actions):
            row({3*g+j:1.},data['a_k^j'][G][J],data['b_k^j'][G][J])
        row({9+g:1.},data['L_k'][G],data['U_k'][G])
    for g,G in enumerate(groups):
        for l,L in enumerate(groups):
            if l==g:continue
            for j,J in enumerate(actions):
                row({3*g+j:1./n,3*l+j:-data['λ_j^{k_1k_2}'][J][G][L]/n},-np.inf,data['g_j^{k_1k_2}'][J][G][L])
            row({12+g:1./n,12+l:-data['γ^{k_1k_2}'][G][L]/n},-np.inf,data['h^{k_1k_2}'][G][L])
    return np.array(weights),np.array(lower),np.array(upper)

def verify_allocation(data,price,cost,impact,x,tol=1e-5):
    import numpy as np
    group=np.r_[x.sum(axis=1).ravel(),np.einsum('gij,gij->g',cost,x),np.einsum('gij,gij->g',impact,x)]
    rows,lower,upper=marketing_ranges(data);actual=rows@group
    residuals=dict(individual_cap=float(np.max(x.sum(axis=2)-1,initial=0)),lower_bound=float(np.max(-x,initial=0)),upper_bound=float(np.max(x-1,initial=0)),
                   group_lower=float(np.max(lower-actual,initial=0)),group_upper=float(np.max(actual-upper,initial=0)))
    Nv=x.size;numrows=x.shape[0]*x.shape[1]+len(rows)+int(np.isfinite(lower).sum())
    return dict(passed=max(residuals.values())<=tol,variables=Nv,constraints=numrows,residuals=residuals,
                objective_recomputed=float(np.einsum('gij,gij->',price,x)),method='full_individual_and_group_marketing_constraints')

def check_marketing(data,candidate,tol=1e-5):
    import numpy as np
    price,cost,impact=marketing_coefficients(data);n=price.shape[1];named=candidate['decision_values']
    if len(named)!=price.size:raise ValueError('Provide every individual-action variable')
    x=np.fromiter((named[f'x_{G}{i}_{a}'] for G in data['K'] for i in range(n) for a in data['J']),dtype=float,count=price.size).reshape(price.shape)
    if not np.isfinite(x).all():raise ValueError('Nonfinite individual action')
    report=verify_allocation(data,price,cost,impact,x,tol)
    claim=candidate.get('objective',candidate.get('objective_value'))
    if claim is not None and abs(float(claim)-report['objective_recomputed'])>max(tol,1e-9*abs(report['objective_recomputed'])):report['passed']=False
    return report

def solve_marketing(data):
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    import time
    started=time.monotonic();deadline=started+3600
    price,cost,impact=marketing_coefficients(data);group_count,n,action_count=price.shape;people=group_count*n;columns=price.size
    # Original fairness/budget rows use just fifteen shared sums. Explicit
    # equalities for these sums preserve the projection onto all original x.
    group_matrix,lower,upper=marketing_ranges(data)
    ids=np.arange(columns,dtype=np.int32);person=ids//3;group=person//n;act=ids%3
    row=np.concatenate((person,people+3*group+act,people+9+group,people+12+group))
    col=np.tile(ids,4);val=np.r_[np.ones(2*columns),cost.ravel(),impact.ravel()]
    xmatrix=sparse.coo_matrix((val,(row,col)),shape=(people+15,columns)).tocsc()
    del ids,person,group,act,row,col,val
    base=sparse.hstack((xmatrix,sparse.vstack((sparse.csc_matrix((people,15)),-sparse.eye(15)))) ,format='csc')
    del xmatrix
    positive=np.isfinite(lower)
    normrows=np.r_[group_matrix,group_matrix[positive]]
    tail=sparse.hstack((sparse.csc_matrix((len(normrows),columns)),sparse.csc_matrix(normrows)),format='csc')
    matrix=sparse.vstack((base,tail),format='csc');del base,tail
    rhs=np.r_[np.ones(people),np.zeros(15),upper,lower[positive]]
    sense=np.r_[np.full(people,b'<'),np.full(15,b'='),np.full(len(upper),b'<'),np.full(positive.sum(),b'>')]
    objective=np.r_[price.ravel(),np.zeros(15)]
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.start()
        with gp.loadModel(env=env,numvars=columns+15,numconstrs=len(rhs),obj=objective,ub=np.r_[np.ones(columns),np.full(15,gp.GRB.INFINITY)],modelsense=-1,sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            # The unconstrained per-person maximizer is a valid candidate for
            # the coupled model only after checking every group/resource row.
            top=np.argmax(price,axis=2);start=np.eye(3)[top];verify=verify_allocation(data,price,cost,impact,start)
            if verify['passed']:
                vb=np.full(columns+15,-1,dtype=int);vb[np.arange(people)*3+top.ravel()]=0;vb[columns:]=0
                cb=np.zeros(len(rhs),dtype=int);cb[:people+15]=-1
                model.setAttr('VBasis',model.getVars(),vb);model.setAttr('CBasis',model.getConstrs(),cb)
                model.Params.LPWarmStart=1;model.Params.Method=1
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise RuntimeError(f'Marketing LP has no incumbent, Gurobi status {model.Status}')
            x=np.asarray(model.getAttr('X')[:columns]).reshape(price.shape);native_obj=model.ObjVal
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,
                      host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
    report=verify_allocation(data,price,cost,impact,x)
    bound=float(price.max(axis=2).sum());optimal=report['passed'] and abs(bound-native_obj)<=1e-6*max(1.,abs(bound))
    named={}
    for g,G in enumerate(data['K']):
        for i in range(n):
            for j,J in enumerate(data['J']):
                value=x[g,i,j];named[f'x_{G}{i}_{J}']=int(value) if value==0 or value==1 else float(value)
    result=dict(status='optimal' if meta['raw_status']==2 or optimal else 'feasible_not_proven_optimal',objective=native_obj,decision_values=named,
                validation=report,solver_metadata=meta,original_variables=columns,original_constraints=report['constraints'],individual_price_upper_bound=bound)
    if optimal:result['optimality_certificate']='At most one unit of action mass per person and nonnegative prices give the sum of individual maximum prices as an upper bound. The returned allocation satisfies each coupled group constraint and attains the sum.'
    return result

def solve(data):
    start_time = time_module.time()
    if "population" in data:return solve_marketing(data)

    individuals = _require_list(data, "I")
    actions = _require_list(data, "J")
    groups = _require_list(data, "K")
    S_k = _require_dict(data, "S_k")
    n_k = _require_dict(data, "n_k")
    p_i_j = _require_dict(data, "p_i^j")
    a_k_j = _require_dict(data, "a_k^j")
    b_k_j = _require_dict(data, "b_k^j")
    c_i_j = _require_dict(data, "c_i^j")
    L_k = _require_dict(data, "L_k")
    U_k = _require_dict(data, "U_k")
    lambda_j_k1k2 = _require_dict(data, "λ_j^{k_1k_2}")
    g_j_k1k2 = _require_dict(data, "g_j^{k_1k_2}")
    d_i_j = _require_dict(data, "d_i^j")
    gamma_k1k2 = _require_dict(data, "γ^{k_1k_2}")
    h_k1k2 = _require_dict(data, "h^{k_1k_2}")
    M_i = _require_dict(data, "M_i")

    model = _new_model("Individual_Personalization_With_Constraints")
    model.ModelSense = GRB.MAXIMIZE

    x = {
        (i, j): model.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"x_{i}_{j}")
        for i in individuals
        for j in actions
    }

    model.setObjective(
        gp.quicksum(float(_dig(p_i_j, [i, j], "p_i^j")) * x[(i, j)] for i in individuals for j in actions)
    )

    for k in groups:
        members = _lookup(S_k, k, "S_k")
        if not isinstance(members, list) or not members:
            raise ValueError(f"S_k[{k!r}] must be a non-empty list.")

        for j in actions:
            model.addConstr(
                gp.quicksum(x[(i, j)] for i in members) >= float(_dig(a_k_j, [k, j], "a_k^j")),
                name=f"group_lower_{k}_{j}",
            )
            model.addConstr(
                gp.quicksum(x[(i, j)] for i in members) <= float(_dig(b_k_j, [k, j], "b_k^j")),
                name=f"group_upper_{k}_{j}",
            )

        weighted_sum = gp.quicksum(
            float(_dig(c_i_j, [i, j], "c_i^j")) * x[(i, j)]
            for i in members
            for j in actions
        )
        model.addConstr(weighted_sum >= float(_lookup(L_k, k, "L_k")), name=f"budget_lower_{k}")
        model.addConstr(weighted_sum <= float(_lookup(U_k, k, "U_k")), name=f"budget_upper_{k}")

    for k1 in groups:
        members_1 = _lookup(S_k, k1, "S_k")
        n_k1 = float(_lookup(n_k, k1, "n_k"))
        if n_k1 == 0.0:
            raise ValueError(f"n_k[{k1!r}] must be non-zero.")
        for k2 in groups:
            if k1 == k2:
                continue
            members_2 = _lookup(S_k, k2, "S_k")
            n_k2 = float(_lookup(n_k, k2, "n_k"))
            if n_k2 == 0.0:
                raise ValueError(f"n_k[{k2!r}] must be non-zero.")

            for j in actions:
                model.addConstr(
                    (1.0 / n_k1) * gp.quicksum(x[(i, j)] for i in members_1)
                    <= float(_dig(lambda_j_k1k2, [j, k1, k2], "λ_j^{k_1k_2}"))
                    * (1.0 / n_k2)
                    * gp.quicksum(x[(i, j)] for i in members_2)
                    + float(_dig(g_j_k1k2, [j, k1, k2], "g_j^{k_1k_2}")),
                    name=f"fairness_action_{j}_{k1}_{k2}",
                )

            model.addConstr(
                (1.0 / n_k1)
                * gp.quicksum(float(_dig(d_i_j, [i, j], "d_i^j")) * x[(i, j)] for i in members_1 for j in actions)
                <= float(_dig(gamma_k1k2, [k1, k2], "γ^{k_1k_2}"))
                * (1.0 / n_k2)
                * gp.quicksum(float(_dig(d_i_j, [i, j], "d_i^j")) * x[(i, j)] for i in members_2 for j in actions)
                + float(_dig(h_k1k2, [k1, k2], "h^{k_1k_2}")),
                name=f"fairness_cost_{k1}_{k2}",
            )

    for i in individuals:
        model.addConstr(
            gp.quicksum(x[(i, j)] for j in actions) <= float(_lookup(M_i, i, "M_i")),
            name=f"individual_cap_{i}",
        )

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "status": _status_name(model.Status),
        "validation": getattr(model, "_full_constraint_validation", {"passed": False, "reason": "no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "x_i^j": {f"{i},{j}": (x[(i, j)].X if has_solution else None) for i in individuals for j in actions},
    }

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
