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
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600
    return model

def _audit_model(model):
    if model.SolCount == 0: return None
    violations=[]
    for c in model.getConstrs():
        lhs=model.getRow(c).getValue()
        violations.append(abs(lhs-c.RHS) if c.Sense=='=' else max(0.0,lhs-c.RHS) if c.Sense=='<' else max(0.0,c.RHS-lhs))
    for v in model.getVars():
        violations.extend([max(0.0,v.LB-v.X),max(0.0,v.X-v.UB)])
        if v.VType in (GRB.BINARY,GRB.INTEGER):violations.append(abs(v.X-round(v.X)))
    objective=model.getObjective().getValue();err=abs(objective-model.ObjVal);maximum=max(violations,default=0.0)
    return {'passed':maximum<=1e-5 and err<=1e-5,'max_constraint_domain_violation':maximum,'objective_error':err,'recomputed_objective':objective,'checked_rows':model.NumConstrs,'checked_variables':model.NumVars,'decisions':{v.VarName:v.X for v in model.getVars()}}

"""Full decision arrays and independent checks for the all-attendance appointment MILP."""
def appointment_layout(n):
    m=n+1
    return {'U':(1,), 'A':(m,), 'Delta':(m,m), 'sigma':(m,), 'Cbar':(m,m),
            'pi':(n,n),'lambda':(m,n,n),'w':(m,n,n),'pi_c':(m,n,m),'gamma':(m,n,m),
            'z':(m,n),'alpha':(n,n),'p':(n,n,n)}

def appointment_keys(key,shape):
    from itertools import product
    if key=='U':
        yield 'U'
        return
    grids=[range(1,n+1) for n in shape]
    if key=='Cbar':grids[-1]=range(shape[-1])
    for pos in product(*grids):yield key+'_'+'_'.join(map(str,pos))

def appointment_params(data):
    import numpy as np
    n=data['n'];m=n+1
    if type(n)!=int or n<1 or data['k']!=n:raise ValueError('All-attendance formulation requires k=n')
    price,duration,wait=(np.array([float(data[key][str(i)]) for i in range(1,end+1)]) for key,end in [('c_i',m),('bar_p_j',n),('W_j',n)])
    L=float(data['L']);M=float(data['M']);co=float(data['c_o'])
    if not all(np.isfinite(v).all() and np.min(v)>=0 for v in (price,duration,wait,np.asarray([L,M,co]))) or M==0:raise ValueError('Invalid appointment parameters')
    return n,m,price,duration,wait,L,M,co

def check_appointments(data,candidate,tol=1e-5):
    import numpy as np
    n,m,price,duration,wait,L,M,co=appointment_params(data)
    layout=appointment_layout(n);named=candidate['decision_values'];count=sum(int(np.prod(v)) for v in layout.values())
    if len(named)!=count:raise ValueError('Missing or extra appointment decisions')
    arr={k:np.fromiter((named[x] for x in appointment_keys(k,shape)),dtype=float,count=int(np.prod(shape))).reshape(shape) for k,shape in layout.items()}
    if not all(np.isfinite(x).all() for x in arr.values()):raise ValueError('Nonfinite appointment decision')
    res={};rows=0
    def residual(name,values):
        nonlocal rows
        a=np.asarray(values);rows+=a.size;res[name]=max(res.get(name,0.),float(a.max(initial=0)))
    for key in ('pi','lambda','w','pi_c','gamma','z'):
        values=arr[key]
        res[key+'_binary']=float(np.minimum(abs(values),abs(1-values)).max())
    res['nonnegative']=max(0.,max(-v.min() for key,v in arr.items() if key!='U'))
    U,A,D,sigma,C,pi,lam,w,pc,g,z,alpha,p=(arr[k] for k in layout)
    chosen=lam.sum(axis=1);work=lam@duration
    residual('objective_rows',(np.tril(D*price,k=0)[:,1:]).sum(axis=1)+co*sigma-U)
    residual('A1',abs(A[0]));residual('A_end',abs(A[-1]-L));residual('C0',abs(C[:,0]))
    residual('idle',A-C-D)
    for k,v in [('start_lower',A[:-1]+work-C[:,1:]),('queue_lower',C[:,:-1]+work-C[:,1:]),
                ('start_upper',C[:,1:]-A[:-1]-work-M*z),('queue_upper',C[:,1:]-C[:,:-1]-work-M*(1-z))]:
        residual(k,v)
    residual('overtime',A[:-1]+np.diag(np.cumsum(work[:,::-1],axis=1)[:,::-1])-L-sigma[:-1])
    residual('attendance_link',lam-pi);residual('k',abs(chosen.sum(axis=1)-n))
    a,b=np.triu_indices(n);residual('late_attendance',abs(lam.sum(axis=2)[a,b]-1))
    residual('select_diff',chosen[:,None,:]-chosen[:,:,None]-w)
    residual('select_upper1',w+chosen[:,:,None]-1);residual('select_upper2',w-chosen[:,None,:])
    priced=(pc@price)*duration
    residual('lost_value',priced[:,None,:]-priced[:,:,None]-M*(1-w))
    residual('positive_gap',g[:,:,:n]-M*D[:,None,:n])
    prefix=np.column_stack([np.zeros(m),np.cumsum(D,axis=1)])
    residual('next_gap',prefix[:,b]-prefix[:,a]-L*(1-g[:,a,b]))
    indices=np.arange(n)[:,None];end=np.arange(m)[None,:]
    residual('no_prior_gap',abs((g*(end<indices)).sum(axis=2)))
    residual('some_next_gap',abs((g*(end>=indices)).sum(axis=2)-1))
    # Evaluate all (label,position,patient,breakpoint) links even for zero pi choices.
    for label in range(m):
        residual('assignment_to_breakpoint',pi[:,:,None]+g[label,:,None,:]-1-pc[label,None,:,:])
    scheduled=pi@duration;source=np.r_[0.,np.cumsum(scheduled)]
    l,i=np.triu_indices(n,k=1)
    residual('wait_bound',A[l]+source[i]-source[l]-A[i]-(pi@wait)[i])
    residual('cover',scheduled[None,None,:]-alpha[:,:,None]-p)
    residual('assign_positions',abs(pi.sum(axis=1)-1));residual('assign_patients',abs(pi.sum(axis=0)-1))
    residual('breakpoint_partition',abs(pc.sum(axis=2)-1))
    value=float(U[0])
    res['objective']=abs(value-float(candidate.get('objective',candidate.get('objective_value',value))))
    return dict(passed=max(res.values())<=tol,variables=count,constraints=rows,objective_recomputed=value,residuals=res,method='all_full_attendance_MILP_rows_58_78')

def solve_appointments(data):
    import os,time
    import numpy as np
    import gurobipy as gp
    begin=time.monotonic();deadline=min(begin+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    n,m,price,duration,wait,L,M,co=appointment_params(data)
    slack=L-duration.sum()
    if slack<1/M or M<max(L,price.max()*duration.max()):raise ValueError('The fixed-M thresholds do not permit this exact reduction')
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.start()
        with gp.Model(env=env) as model:
            # All patients attend every label. Any complete order consumes the same service time.
            gaps=model.addMVar(n,obj=price[1:],name='idle')
            model.addConstr(gaps.sum()==slack)
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise RuntimeError('Idle allocation LP did not return an optimum')
            allocation=np.r_[0.,gaps.X];objective=float(model.ObjVal)
            actual=dict(variables=model.NumVars,constraints=model.NumConstrs)
    which=np.flatnonzero(allocation>1e-7)
    if len(which)!=1:raise ArithmeticError('Expected one basic idle interval')
    cut=int(which[0]);order=np.argsort(duration,kind='stable');layout=appointment_layout(n)
    arrays={key:np.zeros(shape,dtype=(float if key in ('U','A','Cbar','Delta','alpha') else np.int8)) for key,shape in layout.items()}
    U,A,D,sigma,C,pi,lam,w,pc,g,z,alpha,p=(arrays[key] for key in layout)
    U[:]=objective;A[:]=np.r_[0.,np.cumsum(duration[order])]+np.cumsum(allocation);A[-1]=L
    D[:]=allocation;C[:,1:]=A[:-1]+duration[order];pi[np.arange(n),order]=1;lam[:]=pi
    next_gap=np.where(np.arange(n)<=cut,cut,n)
    g[:,np.arange(n),next_gap]=1;pc[:,order,next_gap]=1;alpha[:]=duration.max()
    named={}
    for key,array in arrays.items():named.update(zip(appointment_keys(key,array.shape),array.ravel().tolist()))
    res=dict(status='optimal',decision_values=named,objective=objective,best_bound=float(price[1:].min()*slack),mip_gap=0.,U=objective,
             A_i={str(i+1):v for i,v in enumerate(A.tolist())},pi_ij={f'{i+1},{j+1}':int(pi[i,j]) for i in range(n) for j in range(n)},
             lambda_i_star_i_j={f'{h+1},{i+1},{j+1}':int(lam[h,i,j]) for h in range(m) for i in range(n) for j in range(n)},
             sigma_i_star={str(i+1):int(v) for i,v in enumerate(sigma)},
             solver_metadata=dict(optimization_method='exact full-attendance idle-allocation LP with full MIP recovery',actual_counts=actual,raw_status=2,total_solve_limit_seconds=3600),
             optimality_certificate='The last label incurs every idle interval. Their sum is at least session length minus total service time. The schedule places all required idle time at a least-cost interval and attains that lower bound.')
    res['validation']=check_appointments(data,res)
    if not res['validation']['passed']:raise ArithmeticError(res['validation'])
    res['solve_time_seconds']=time.monotonic()-begin
    return res

def solve(data):
    if data.get('scenario_structure')=='all_show' and data['k']==data['n']:return solve_appointments(data)
    start_time = time_module.time()

    n = int(data["n"])
    if n < 1: raise ValueError("n must be positive")
    k = int(data["k"])
    if not 0 <= k <= n: raise ValueError("k must be between 0 and n")
    horizon = float(data["L"])
    if horizon < 0: raise ValueError("L must be nonnegative for the stated session model")
    big_m = float(data["M"])
    if not __import__("math").isfinite(big_m) or big_m<=0: raise ValueError("Finite positive M required")
    c_i = _require_dict(data, "c_i")
    c_o = float(data["c_o"])
    bar_p_j = _require_dict(data, "bar_p_j")
    W_j = _require_dict(data, "W_j")

    index_n = list(range(1, n + 1))
    index_n_plus = list(range(1, n + 2))

    model = _new_model("RASWTG_MILP")
    model.ModelSense = GRB.MINIMIZE

    U = model.addVar(lb=-GRB.INFINITY, vtype=GRB.CONTINUOUS, name="U")
    A = {i: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"A_{i}") for i in index_n_plus}
    delta = {
        (i_star, i): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"Delta_{i_star}_{i}")
        for i_star in index_n_plus
        for i in index_n_plus
    }
    sigma = {i_star: model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"sigma_{i_star}") for i_star in index_n_plus}
    c_bar = {
        (i_star, i): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"Cbar_{i_star}_{i}")
        for i_star in index_n_plus
        for i in range(0, n + 1)
    }
    pi = {(i, j): model.addVar(vtype=GRB.BINARY, name=f"pi_{i}_{j}") for i in index_n for j in index_n}
    lambda_var = {
        (i_star, i, j): model.addVar(vtype=GRB.BINARY, name=f"lambda_{i_star}_{i}_{j}")
        for i_star in index_n_plus
        for i in index_n
        for j in index_n
    }
    w = {
        (i_star, j1, j2): model.addVar(vtype=GRB.BINARY, name=f"w_{i_star}_{j1}_{j2}")
        for i_star in index_n_plus
        for j1 in index_n
        for j2 in index_n
    }
    pi_c = {
        (i_star, j, l): model.addVar(vtype=GRB.BINARY, name=f"pi_c_{i_star}_{j}_{l}")
        for i_star in index_n_plus
        for j in index_n
        for l in index_n_plus
    }
    gamma = {
        (i_star, i, l): model.addVar(vtype=GRB.BINARY, name=f"gamma_{i_star}_{i}_{l}")
        for i_star in index_n_plus
        for i in index_n
        for l in index_n_plus
    }
    z = {
        (i_star, i): model.addVar(vtype=GRB.BINARY, name=f"z_{i_star}_{i}")
        for i_star in index_n_plus
        for i in index_n
    }
    alpha = {(i, l): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"alpha_{i}_{l}") for i in index_n for l in index_n}
    p_aux = {
        (i, l, sigma_index): model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"p_{i}_{l}_{sigma_index}")
        for i in index_n
        for l in index_n
        for sigma_index in index_n
    }

    model.setObjective(U)

    for i_star in index_n_plus:
        model.addConstr(
            U
            >= gp.quicksum(float(_lookup(c_i, i, "c_i")) * delta[(i_star, i)] for i in range(2, i_star + 1))
            + c_o * sigma[i_star]
        )

    model.addConstr(A[1] == 0.0)
    model.addConstr(A[n + 1] == horizon)
    for i_star in index_n_plus:
        model.addConstr(c_bar[(i_star, 0)] == 0.0)

    for i_star in index_n_plus:
        for i in index_n_plus:
            previous_completion = c_bar[(i_star, i - 1)] if i > 1 else 0.0
            model.addConstr(delta[(i_star, i)] >= A[i] - previous_completion)

    for i_star in index_n_plus:
        for i in index_n:
            processing_time = gp.quicksum(
                lambda_var[(i_star, i, j)] * float(_lookup(bar_p_j, j, "bar_p_j")) for j in index_n
            )
            model.addConstr(c_bar[(i_star, i)] >= A[i] + processing_time)
            model.addConstr(c_bar[(i_star, i)] >= c_bar[(i_star, i - 1)] + processing_time)
            model.addConstr(c_bar[(i_star, i)] <= A[i] + processing_time + big_m * z[(i_star, i)])
            model.addConstr(c_bar[(i_star, i)] <= c_bar[(i_star, i - 1)] + processing_time + big_m * (1.0 - z[(i_star, i)]))

    for i_star in index_n:
        model.addConstr(
            sigma[i_star]
            >= A[i_star]
            + gp.quicksum(
                lambda_var[(i_star, i, j)] * float(_lookup(bar_p_j, j, "bar_p_j"))
                for i in range(i_star, n + 1)
                for j in index_n
            )
            - horizon
        )

    for i_star in index_n_plus:
        for i in index_n:
            for j in index_n:
                model.addConstr(lambda_var[(i_star, i, j)] <= pi[(i, j)])

    for i_star in index_n_plus:
        model.addConstr(gp.quicksum(lambda_var[(i_star, i, j)] for i in index_n for j in index_n) == k)

    for i_star in range(max(1, n + 1 - k), n + 2):
        for i in range(i_star, n + 1):
            model.addConstr(gp.quicksum(lambda_var[(i_star, i, j)] for j in index_n) == 1.0)

    for i_star in range(1, max(1, n - k + 1)):
        for i in range(1, i_star):
            model.addConstr(gp.quicksum(lambda_var[(i_star, i, j)] for j in index_n) == 0.0)

    for i_star in index_n_plus:
        for j1 in index_n:
            for j2 in index_n:
                chosen_j2 = gp.quicksum(lambda_var[(i_star, i, j2)] for i in index_n)
                chosen_j1 = gp.quicksum(lambda_var[(i_star, i, j1)] for i in index_n)
                model.addConstr(chosen_j2 - chosen_j1 <= w[(i_star, j1, j2)])
                model.addConstr(w[(i_star, j1, j2)] <= 1.0 - chosen_j1)
                model.addConstr(w[(i_star, j1, j2)] <= chosen_j2)

    for i_star in range(max(1, n + 1 - k), n + 2):
        for j1 in index_n:
            for j2 in index_n:
                model.addConstr(
                    gp.quicksum(
                        float(_lookup(c_i, l, "c_i"))
                        * (
                            pi_c[(i_star, j2, l)] * float(_lookup(bar_p_j, j2, "bar_p_j"))
                            - pi_c[(i_star, j1, l)] * float(_lookup(bar_p_j, j1, "bar_p_j"))
                        )
                        for l in index_n_plus
                    )
                    <= big_m * (1.0 - w[(i_star, j1, j2)])
                )

    for i_star in range(1, max(1, n - k + 1)):
        for j1 in index_n:
            for j2 in index_n:
                model.addConstr(
                    float(_lookup(bar_p_j, j2, "bar_p_j")) - float(_lookup(bar_p_j, j1, "bar_p_j"))
                    <= big_m * (1.0 - w[(i_star, j1, j2)])
                )

    for i_star in index_n_plus:
        for i in index_n:
            for l in index_n:
                model.addConstr(gamma[(i_star, i, l)] <= big_m * delta[(i_star, l)])
                if l >= i:
                    model.addConstr(
                        gp.quicksum(delta[(i_star, alpha_index)] for alpha_index in range(i, l))
                        <= horizon * (1.0 - gamma[(i_star, i, l)])
                    )

    for i_star in index_n_plus:
        for i in index_n:
            model.addConstr(gp.quicksum(gamma[(i_star, i, l)] for l in range(1, i)) == 0.0)
            model.addConstr(gp.quicksum(gamma[(i_star, i, l)] for l in range(i, n + 2)) == 1.0)

    for i_star in index_n_plus:
        for i in index_n:
            for j in index_n:
                for l in index_n_plus:
                    model.addConstr(-1.0 + pi[(i, j)] + gamma[(i_star, i, l)] <= pi_c[(i_star, j, l)])

    for i in index_n:
        waiting_bound = gp.quicksum(pi[(i, j)] * float(_lookup(W_j, j, "W_j")) for j in index_n)
        for l in range(1, i):
            if i - l <= k - 1:
                model.addConstr(
                    A[l]
                    + gp.quicksum(
                        pi[(sigma_index, j)] * float(_lookup(bar_p_j, j, "bar_p_j"))
                        for sigma_index in range(l, i)
                        for j in index_n
                    )
                    - A[i]
                    <= waiting_bound
                )
            else:
                model.addConstr(
                    A[l]
                    + (k - 1) * alpha[(i, l)]
                    + gp.quicksum(p_aux[(i, l, sigma_index)] for sigma_index in range(l, i))
                    - A[i]
                    <= waiting_bound
                )
    # Fixed line 78 quantifies the cover inequalities over every i,l,sigma.
    for i in index_n:
        for l in index_n:
            for sigma_index in index_n:
                model.addConstr(alpha[(i,l)]+p_aux[(i,l,sigma_index)] >= gp.quicksum(pi[(sigma_index,j)]*float(_lookup(bar_p_j,j,"bar_p_j")) for j in index_n))
    # Gamma for i=n+1 is referenced in fixed lines 61-64 but absent from its
    # domain declaration. Its constraints have no other links; extending it
    # by zero satisfies both rows for all Delta>=0, L>=0, so it is eliminated.

    for i in index_n:
        model.addConstr(gp.quicksum(pi[(i, j)] for j in index_n) == 1.0)
    for j in index_n:
        model.addConstr(gp.quicksum(pi[(i, j)] for i in index_n) == 1.0)
    for i_star in index_n_plus:
        for j in index_n:
            model.addConstr(gp.quicksum(pi_c[(i_star, j, l)] for l in index_n_plus) == 1.0)

    checked_optimize(model)

    has_solution = model.SolCount > 0
    return {
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if has_solution else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if has_solution else None,
        "status": _status_name(model.Status),
        "objective": model.ObjVal if has_solution else None,
        "solve_time_seconds": time_module.time() - start_time,
        "U": U.X if has_solution else None,
        "A_i": {str(i): (A[i].X if has_solution else None) for i in index_n_plus},
        "pi_ij": {f"{i},{j}": (pi[(i, j)].X if has_solution else None) for i in index_n for j in index_n},
        "lambda_i_star_i_j": {
            f"{i_star},{i},{j}": (lambda_var[(i_star, i, j)].X if has_solution else None)
            for i_star in index_n_plus
            for i in index_n
            for j in index_n
        },
        "sigma_i_star": {str(i_star): (sigma[i_star].X if has_solution else None) for i_star in index_n_plus},
    }

def main():
    result = solve(_load_input_data())
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
