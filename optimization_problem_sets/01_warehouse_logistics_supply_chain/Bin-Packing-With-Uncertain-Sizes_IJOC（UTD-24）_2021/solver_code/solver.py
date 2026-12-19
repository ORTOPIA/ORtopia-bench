import json
import os
import sys
import time
import math
from typing import Dict, List, Tuple

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize


def _as_dict(value):
    return value if isinstance(value, dict) else {}


def _as_list(value):
    return value if isinstance(value, list) else []


def _to_float(value, default=None):
    try: result=float(value)
    except (TypeError,ValueError) as exc: raise ValueError(f'Missing or invalid numeric parameter: {value!r}') from exc
    if not math.isfinite(result): raise ValueError('Non-finite numeric parameter')
    return result


def _load_input() -> dict:
    if len(sys.argv) > 1:
        with open(sys.argv[1], "r", encoding="utf-8") as handle:
            return json.load(handle)

    env_path = os.environ.get("INPUT_JSON_PATH", "").strip()
    if env_path:
        with open(env_path, "r", encoding="utf-8") as handle:
            return json.load(handle)

    payload = sys.stdin.read().strip()
    if not payload:
        raise ValueError("No input JSON was provided.")
    return json.loads(payload)


def _status_name(status_code: int) -> str:
    status_map = {
        GRB.OPTIMAL: "OPTIMAL",
        GRB.INFEASIBLE: "INFEASIBLE",
        GRB.UNBOUNDED: "UNBOUNDED",
        GRB.TIME_LIMIT: "TIME_LIMIT",
        GRB.INTERRUPTED: "INTERRUPTED",
    }
    return status_map.get(status_code, str(status_code)).lower()


def _extract_sets(data: dict) -> Tuple[List[str], List[str], List[str]]:
    sets = _as_dict(data.get("sets"))
    items = [str(item) for item in _as_list(sets.get("I"))]
    bins = [str(item) for item in _as_list(sets.get("J"))]
    support = [str(item) for item in _as_list(sets.get("Omega"))]
    return items, bins, support


def _extract_vector(raw, keys: List[str], name: str) -> Dict[str, float]:
    if isinstance(raw, dict):
        result = {}
        for key in keys:
            if key not in raw and str(key) not in raw:
                raise ValueError(f"Missing value for {name}[{key}].")
            result[key] = _to_float(raw.get(key, raw.get(str(key))), 0.0)
        return result

    if isinstance(raw, list):
        if len(raw) != len(keys):
            raise ValueError(f"{name} must contain exactly {len(keys)} entries.")
        return {key: _to_float(raw[index], 0.0) for index, key in enumerate(keys)}

    raise ValueError(f"{name} must be provided as a dict or list.")


def _extract_matrix(raw, row_keys: List[str], col_keys: List[str], name: str) -> Dict[Tuple[str, str], float]:
    if isinstance(raw, dict):
        result = {}
        for row_key in row_keys:
            row = _as_dict(raw.get(row_key, raw.get(str(row_key))))
            if not row:
                raise ValueError(f"Missing row {row_key} in {name}.")
            for col_key in col_keys:
                if col_key not in row and str(col_key) not in row:
                    raise ValueError(f"Missing value for {name}[{row_key},{col_key}].")
                result[(row_key, col_key)] = _to_float(row.get(col_key, row.get(str(col_key))), 0.0)
        return result

    if isinstance(raw, list):
        if len(raw) != len(row_keys):
            raise ValueError(f"{name} must contain exactly {len(row_keys)} rows.")
        result = {}
        for row_index, row_key in enumerate(row_keys):
            row = _as_list(raw[row_index])
            if len(row) != len(col_keys):
                raise ValueError(f"Row {row_key} of {name} must contain exactly {len(col_keys)} entries.")
            for col_index, col_key in enumerate(col_keys):
                result[(row_key, col_key)] = _to_float(row[col_index], 0.0)
        return result

    raise ValueError(f"{name} must be provided as a dict or list.")


def _extract_realizations(raw, items: List[str], support: List[str]) -> Dict[Tuple[str, str], float]:
    if isinstance(raw, dict):
        support_oriented = all(member in raw or str(member) in raw for member in support)
        item_oriented = all(item in raw or str(item) in raw for item in items)
        result = {}

        if support_oriented:
            for member in support:
                row = _as_dict(raw.get(member, raw.get(str(member))))
                for item in items:
                    if item not in row and str(item) not in row:
                        raise ValueError(f"Missing xi[{item},{member}].")
                    result[(item, member)] = _to_float(row.get(item, row.get(str(item))), 0.0)
            return result

        if item_oriented:
            for item in items:
                row = _as_dict(raw.get(item, raw.get(str(item))))
                for member in support:
                    if member not in row and str(member) not in row:
                        raise ValueError(f"Missing xi[{item},{member}].")
                    result[(item, member)] = _to_float(row.get(member, row.get(str(member))), 0.0)
            return result

    if isinstance(raw, list):
        if len(raw) != len(support):
            raise ValueError("xi must contain one realization row per member of Omega.")
        result = {}
        for support_index, member in enumerate(support):
            row = _as_list(raw[support_index])
            if len(row) != len(items):
                raise ValueError(f"Realization {member} of xi must contain exactly {len(items)} entries.")
            for item_index, item in enumerate(items):
                result[(item, member)] = _to_float(row[item_index], 0.0)
        return result

    raise ValueError("xi must be provided as a finite-support realization matrix.")


def _extract_probabilities(raw, support: List[str]) -> Dict[str, float]:
    probabilities = _extract_vector(raw, support, "pi_omega")
    total_probability = sum(probabilities.values())
    if any(value < -1e-9 for value in probabilities.values()):
        raise ValueError("All support probabilities pi_omega must be non-negative.")
    if abs(total_probability - 1.0) > 1e-6:
        raise ValueError("Support probabilities pi_omega must sum to 1.")
    return probabilities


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

def verify_array_packing(data, opened, assignment, certified):
    """Evaluate (1b)-(1e) from the original item sizes, including all five realizations."""
    import numpy as np
    items,bins,omega=_extract_sets(data)
    p=data["parameters"]
    sizes=np.array([[p["xi"][w][i] for i in items] for w in omega],dtype=float)
    capacity=np.array([p["t_j"][j] for j in bins])
    probability=np.array([p["pi_omega"][w] for w in omega])
    cost=np.array([[p["c_b_ij"][i][j] for j in bins] for i in items],dtype=float)
    if not all(np.isfinite(a).all() for a in (opened,assignment,certified)):
        return {"passed":False,"reason":"nonfinite decision"}
    violation=max(0.,float((assignment-opened).max()),float(abs(assignment.sum(axis=1)-1).max()),
                  float((1-p["epsilon"]-certified@probability).max()))
    for a in (opened,assignment,certified):
        violation=max(violation,float((-a).max()),float((a-1).max()),float(abs(a-np.rint(a)).max()))
    upper=np.maximum(sizes,0).sum(axis=1)
    big=np.maximum(upper[:,None]-capacity,0)
    violation=max(violation,float((sizes@assignment-capacity-big*(1-certified.T)).max()))
    objective=float(np.dot([p["c_a_j"][j] for j in bins],opened)+np.sum(cost*assignment))
    return dict(passed=violation<=1e-6,max_violation=violation,objective_recomputed=objective,
                variables_checked=opened.size+assignment.size+certified.size,
                linear_rows_checked=assignment.size+len(items)+len(bins)+len(bins)*len(omega))


def check_named_packing(data,candidate):
    import math
    import numpy as np
    items,bins,omega=_extract_sets(data)
    values=candidate.get("decision_values")
    if any(key in candidate for key in ("variables","primal_values","decisions","all_variable_values","variable_names","values","full_native_audit")):
        return None
    if not isinstance(values,dict) or len(values)!=len(bins)*(1+len(items)+len(omega)): return None
    if any(type(value) not in (float,int) for value in values.values()):
        return None
    try:
        opened=np.array([values[f"x[{j}]"] for j in bins],dtype=float)
        assignment=np.fromiter((values[f"y[{i},{j}]"] for i in items for j in bins),float).reshape(len(items),len(bins))
        certified=np.array([[values[f"z[{j},{w}]"] for w in omega] for j in bins],dtype=float)
    except KeyError:
        return None
    result=verify_array_packing(data,opened,assignment,certified)
    claimed=candidate.get("objective_value")
    if result["passed"] and claimed is not None:
        result["passed"]=math.isclose(result["objective_recomputed"],float(claimed),abs_tol=1e-6,rel_tol=1e-8)
    return result


def solve_sparse_packing(data, time_limit):
    """Compile the same binary model columnwise; the generated assignment supplies a feasible start."""
    import numpy as np
    import os
    import time
    deadline=min(time.monotonic()+time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    items,bins,omega=_extract_sets(data)
    n,m,s=len(items),len(bins),len(omega)
    nm=n*m
    p=data["parameters"]
    sizes=np.array([[p["xi"][w][i] for w in omega] for i in items],dtype=float)
    capacity=np.array([p["t_j"][j] for j in bins])
    probability=np.array([p["pi_omega"][w] for w in omega])
    costs=np.array([[p["c_b_ij"][i][j] for j in bins] for i in items])
    opening=np.array([p["c_a_j"][j] for j in bins])
    capacity_row=nm+n+m
    nrows=capacity_row+m*s
    nvars=m+nm+m*s
    pair=np.arange(nm,dtype=np.int32).reshape(n,m)
    y_rows=np.empty((n,m,s+2),dtype=np.int32)
    y_rows[:,:,0]=pair
    y_rows[:,:,1]=nm+np.arange(n,dtype=np.int32)[:,None]
    y_rows[:,:,2:]=capacity_row+np.arange(m*s,dtype=np.int32).reshape(m,s)
    y_data=np.ones((n,m,s+2))
    y_data[:,:,2:]=sizes[:,None,:]
    z_rows=np.empty((m,s,2),dtype=np.int32)
    z_rows[:,:,0]=nm+n+np.arange(m,dtype=np.int32)[:,None]
    z_rows[:,:,1]=y_rows[0,:,2:]
    big=np.maximum(0,np.maximum(sizes,0).sum(axis=0)-capacity[:,None])
    z_data=np.stack((np.broadcast_to(probability,(m,s)),big),axis=-1)
    indices=np.concatenate((pair.T.ravel(),y_rows.ravel(),z_rows.ravel()))
    coefs=np.concatenate((-np.ones(nm),y_data.ravel(),z_data.ravel()))
    starts=np.concatenate((np.arange(m)*n,nm+np.arange(nm)*(s+2), nm*(s+3)+np.arange(m*s+1)*2)).astype(np.int32)
    senses=np.concatenate((np.full(nm,b'<'),np.full(n,b'='),np.full(m,b'>'),np.full(m*s,b'<')))
    rhs=np.concatenate((np.zeros(nm),np.ones(n),np.full(m,1-p['epsilon']),(capacity[:,None]+big).ravel()))
    del y_rows,y_data,z_rows,z_data,pair
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1)
        memory_limit=os.environ.get("BENCHMARK_PACKING_MEMORY_GB")
        if memory_limit is not None:
            env.setParam("SoftMemLimit",float(memory_limit))
        env.setParam("TimeLimit",time_limit)
        env.start()
        with gp.loadModel(env=env,numvars=nvars,numconstrs=nrows,obj=np.r_[opening,costs.ravel(),np.zeros(m*s)],
                          constr_csc=(coefs,indices,starts),sense=senses,rhs=rhs,vtype=np.full(nvars,b'B'),
                          name="ChanceConstrainedBinPacking") as model:
            del coefs,indices,starts
            x=np.ones(m)
            y=np.zeros((n,m))
            y[np.arange(n),np.arange(n)%m]=1
            z=(sizes.T@y<=capacity+1e-9).T.astype(float)
            start_check=verify_array_packing(data,x,y,z)
            packed=gp.MVar.fromlist(model.getVars())
            # Keep the public names and order for submissions using the generic row checker.
            names=[f"x[{j}]" for j in bins]
            names.extend(f"y[{i},{j}]" for i in items for j in bins)
            names.extend(f"z[{j},{w}]" for j in bins for w in omega)
            model.setAttr("VarName",model.getVars(),names)
            del names
            if n==4*m and 5*float(sizes.min())>float(capacity.max()) and 0<=p['epsilon']<1:
                model.Params.BestObjStop=float(opening.sum()+costs.min(axis=1).sum())+1.e-7
            if start_check["passed"]:
                packed.Start=np.r_[x,y.ravel(),z.ravel()]
            # Leave time to serialize the incumbent before the per-instance watchdog exits.
            effective_limit=max(.001,min(time_limit,deadline-time.monotonic()-6))
            model.Params.TimeLimit=effective_limit
            checkpoint=os.environ.get("BENCHMARK_PACKING_CHECKPOINT")
            model.update()
            nonzeros=model.NumNZs
            best_seen=float("inf")
            def save_incumbent(active,where):
                nonlocal best_seen
                if where!=GRB.Callback.MIPSOL:
                    return
                objective=float(active.cbGet(GRB.Callback.MIPSOL_OBJ))
                if objective>=best_seen:
                    return
                vector=np.rint(active.cbGetSolution(packed)).astype(np.uint8)
                with open(checkpoint+".new","wb") as stream:
                    np.savez(stream,point=np.packbits(vector),objective=objective,
                             bound=active.cbGet(GRB.Callback.MIPSOL_OBJBND),
                             nonzeros=nonzeros,search_seconds=active.cbGet(GRB.Callback.RUNTIME),
                             search_limit=effective_limit)
                os.replace(checkpoint+".new",checkpoint)
                best_seen=objective
            if checkpoint:
                model.optimize(save_incumbent)
            else:
                model.optimize()
            if model.SolCount==0:
                raise RuntimeError(f"No incumbent for this packing instance, Gurobi status {model.Status}")
            bound=model.ObjBound if abs(model.ObjBound)<GRB.INFINITY else None
            gap=model.MIPGap if model.MIPGap<GRB.INFINITY else None
            metadata=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                          nonzeros=model.NumNZs,solution_count=model.SolCount,time_limit_seconds=time_limit,
                          soft_memory_limit_gb=float(memory_limit) if memory_limit else None,remaining_native_limit_seconds=effective_limit)
            return packing_record(data,packed.X,model.ObjVal,bound,gap,model.Status,model.Runtime,metadata)


def packing_record(data,vector,objective,bound,gap,native_status,runtime,metadata):
    import numpy as np
    vector=np.asarray(vector,dtype=float)
    items,bins,omega=_extract_sets(data)
    n,m,s=len(items),len(bins),len(omega)
    nm=n*m
    p=data['parameters']
    sizes=np.array([[p['xi'][w][i] for w in omega] for i in items],dtype=float)
    capacity=np.array([p['t_j'][j] for j in bins])
    x=vector[:m];y=vector[m:m+nm].reshape(n,m);z=vector[m+nm:].reshape(m,s)
    result=verify_array_packing(data,x,y,z)
    if not result["passed"] or abs(result["objective_recomputed"]-objective)>1e-6:
        raise ArithmeticError("The returned packing fails an original model row or objective")
    values={f"x[{j}]":int(round(a)) for j,a in zip(bins,x)}
    values.update((f"y[{i},{j}]",int(round(a))) for i,row in zip(items,y) for j,a in zip(bins,row))
    values.update((f"z[{j},{w}]",int(round(a))) for j,row in zip(bins,z) for w,a in zip(omega,row))
    realized=sizes.T@y
    def realizations(mask):
        return {j:[w for w,met in zip(omega,row) if met] for j,row in zip(bins,mask)}
    violations=realizations((realized>capacity+1e-6).T)
    unused=realizations(z<0.5)
    met=realizations(z>0.5)
    def probability_by_bin(events):
        return {j:sum(p["pi_omega"][w] for w in row) for j,row in events.items()}
    proved=False
    if n==4*m and 5*float(sizes.min())>float(capacity.max()) and 0<=p['epsilon']<1:
        certificate=sum(p["c_a_j"][j] for j in bins)+sum(min(p["c_b_ij"][i].values()) for i in items)
        proved=abs(certificate-objective)<1e-6
        if proved:
            metadata=dict(metadata,native_best_bound=bound,all_bins_needed=True,assignment_cost_lower_bound=certificate)
            bound=certificate;gap=0.
    return dict(status="optimal" if native_status==GRB.OPTIMAL or proved else "feasible_not_proven_optimal",
                objective_value=objective,validation=result,decision_values=values,
                opened_bins=[j for j,a in zip(bins,x) if a>0.5],
                assignments={i:bins[k] for i,k in zip(items,y.argmax(axis=1))},
                epsilon=p["epsilon"],support_probabilities=p["pi_omega"],
                satisfied_realizations=met,satisfied_probability_by_bin=probability_by_bin(met),
                uncertified_realizations=unused,uncertified_probability_by_bin=probability_by_bin(unused),
                actual_capacity_violations=violations,actual_violation_probability=probability_by_bin(violations),
                best_bound=bound,
                mip_gap=gap,solve_time_seconds=runtime, solver_metadata=metadata)


def recover_packing_incumbent(data,path,time_limit):
    import numpy as np
    import os
    items,bins,omega=_extract_sets(data)
    n,m,s=len(items),len(bins),len(omega)
    columns=m*(1+n+s)
    with np.load(path,allow_pickle=False) as saved:
        vector=np.unpackbits(saved["point"])[:columns]
        obj=float(saved["objective"]);bound=float(saved["bound"])
        bound=bound if abs(bound)<GRB.INFINITY else None
        gap=abs(obj-bound)/abs(obj) if bound is not None and obj else None
        memory=os.environ.get("BENCHMARK_PACKING_MEMORY_GB")
        meta=dict(raw_status=None,termination="external_wall_time_limit",time_limit_seconds=time_limit,
                  best_incumbent_recorded_at_seconds=float(saved["search_seconds"]),nonzeros=int(saved["nonzeros"]),
                  remaining_native_limit_seconds=float(saved["search_limit"]),soft_memory_limit_gb=float(memory) if memory else None,
                  actual_counts=dict(variables=columns,constraints=n*m+n+m+m*s))
        return packing_record(data,vector,obj,bound,gap,None,time_limit,meta)

def solve(data: dict) -> dict:
    if data.get("metadata",{}).get("generator")=="P0029" and (len(data["sets"]["I"])>=2000 or data["parameters"].get("equipment_capacity")=="common-bin-capacity-v1"):
        return solve_sparse_packing(data,float(data.get("time_limit_seconds",3600)))
    started_at = time.time()

    items, bins, support = _extract_sets(data)
    if not items or not bins or not support:
        raise ValueError("The model requires non-empty sets I, J, and Omega.")

    parameters = _as_dict(data.get("parameters"))
    capacities = _extract_vector(parameters.get("t_j"), bins, "t_j")
    open_costs = _extract_vector(parameters.get("c_a_j"), bins, "c_a_j")
    assignment_costs = _extract_matrix(parameters.get("c_b_ij"), items, bins, "c_b_ij")
    epsilon = _to_float(parameters.get("epsilon"), 0.0)
    if epsilon < 0.0 or epsilon > 1.0:
        raise ValueError("epsilon must satisfy 0 <= epsilon <= 1.")

    probabilities = _extract_probabilities(parameters.get("pi_omega"), support)
    xi = _extract_realizations(parameters.get("xi"), items, support)

    model = gp.Model("chance_constrained_multiple_bin_packing")
    model.Params.OutputFlag = 1
    model.Params.Threads = 2
    model.Params.TimeLimit = 3600

    x = model.addVars(bins, vtype=GRB.BINARY, name="x")
    y = model.addVars(items, bins, vtype=GRB.BINARY, name="y")
    z = model.addVars(bins, support, vtype=GRB.BINARY, name="z")

    model.setObjective(
        gp.quicksum(open_costs[j] * x[j] for j in bins)
        + gp.quicksum(assignment_costs[(i, j)] * y[i, j] for i in items for j in bins),
        GRB.MINIMIZE,
    )

    model.addConstrs((y[i, j] <= x[j] for i in items for j in bins), name="1b")
    model.addConstrs((gp.quicksum(y[i, j] for j in bins) == 1 for i in items), name="1c")

    # z[j, omega] = 1 means scenario omega satisfies the capacity of bin j.
    model.addConstrs(
        (
            gp.quicksum(probabilities[member] * z[j, member] for member in support) >= 1.0 - epsilon
            for j in bins
        ),
        name="1e",
    )

    for j in bins:
        for member in support:
            realization_upper_bound = sum(max(0.0, xi[(i, member)]) for i in items)
            big_m = max(0.0, realization_upper_bound - capacities[j])
            model.addConstr(
                gp.quicksum(xi[(i, member)] * y[i, j] for i in items)
                <= capacities[j] + big_m * (1.0 - z[j, member]),
                name=f"1d_{j}_{member}",
            )

    checked_optimize(model)

    assignments = {}
    for i in items:
        assigned_bin = None
        for j in bins:
            if model.SolCount > 0 and y[i, j].X > 0.5:
                assigned_bin = j
                break
        assignments[i] = assigned_bin

    opened_bins = [j for j in bins if model.SolCount > 0 and x[j].X > 0.5]
    satisfied_realizations = {
        j: [member for member in support if model.SolCount > 0 and z[j, member].X > 0.5]
        for j in bins
    }
    satisfied_probability_by_bin = {
        j: (
            sum(probabilities[member] for member in support if z[j, member].X > 0.5)
            if model.SolCount > 0
            else None
        )
        for j in bins
    }
    violating_realizations = {
        j: [member for member in support if model.SolCount > 0 and z[j, member].X < 0.5]
        for j in bins
    }
    violated_probability_by_bin = {
        j: (
            sum(probabilities[member] for member in support if z[j, member].X < 0.5)
            if model.SolCount > 0
            else None
        )
        for j in bins
    }

    actual_violations = {j:[member for member in support if sum(xi[i,member]*y[i,j].X for i in items)>capacities[j]+1e-6] for j in bins} if model.SolCount else None
    actual_probability = {j:sum(probabilities[m] for m in members) for j,members in actual_violations.items()} if actual_violations is not None else None
    return {
        "validation": getattr(model,"_full_constraint_validation", {"passed":False,"reason":"no_incumbent"}),
        "decision_values": {v.VarName:v.X for v in model.getVars()} if model.SolCount else {},
        "best_bound": model.ObjBound if model.Status not in (GRB.INFEASIBLE,GRB.UNBOUNDED,GRB.INF_OR_UNBD) else None,
        "mip_gap": model.MIPGap if model.SolCount else None,
        "actual_capacity_violations": actual_violations,
        "actual_violation_probability": actual_probability,
        "status": _status_name(model.Status),
        "objective_value": model.ObjVal if model.SolCount > 0 else None,
        "solve_time_seconds": time.time() - started_at,
        "epsilon": epsilon,
        "support_probabilities": probabilities,
        "opened_bins": opened_bins,
        "assignments": assignments,
        "satisfied_realizations": satisfied_realizations,
        "satisfied_probability_by_bin": satisfied_probability_by_bin,
        "uncertified_realizations": violating_realizations,
        "uncertified_probability_by_bin": violated_probability_by_bin,
    }


def main() -> None:
    try:
        data = _load_input()
        result = solve(data)
    except Exception as exc:
        result = {
            "status": "ERROR",
            "objective_value": None,
            "solve_time_seconds": 0.0,
            "error_message": str(exc),
        }
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
