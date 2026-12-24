from __future__ import annotations
import os as _budget_os

import time as _budget_time

def _case_seconds_left():
    end = _budget_os.environ.get("BENCHMARK_CASE_DEADLINE")
    if end is None:
        return 3600.
    remaining = float(end) - _budget_time.monotonic()
    if remaining <= 0:
        raise TimeoutError("The per-instance time limit was reached")
    return remaining

def _solver_memory_gb():
    # Gurobi's soft limit protects one machine's physically available memory
    # and Windows commit headroom, while retaining an available incumbent.
    if _budget_os.name == "nt":
        import ctypes
        from ctypes import wintypes
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length",wintypes.DWORD),("load",wintypes.DWORD),
                        *[(k,ctypes.c_ulonglong) for k in ("physical","free_physical","commit","free_commit","virtual","free_virtual","extended")]]
        state=MemoryStatus()
        state.length=ctypes.sizeof(state)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
            raise OSError("GlobalMemoryStatusEx failed")
        available=min(state.free_physical,state.free_commit)
    else:
        available=_budget_os.sysconf("SC_AVPHYS_PAGES")*_budget_os.sysconf("SC_PAGE_SIZE")
    # Leave one fifth for the serialized result, independent checks and host process.
    return max(0.01,0.8*available/1e9)

__doc__ = """Implementation reconciled to the selected immutable 02_mathematical_model.tex.
Use --instance INPUT --output OUTPUT --time-limit SECONDS. Missing mathematical
data is reported explicitly; no placeholder objective or solution is returned.
"""
import argparse, json, math, pathlib
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
class MissingInput(ValueError): pass
def need(d,k):
    if k not in d: raise MissingInput("Missing required model input: "+k)
    return d[k]
def lookup(d,k):
    if isinstance(d,list): return d[int(k)]
    if k in d: return d[k]
    if str(k) in d: return d[str(k)]
    raise MissingInput("Missing indexed input: "+str(k))
def make_model(name):
    m=gp.Model(name);m.Params.Threads=1;m.Params.SoftMemLimit=_solver_memory_gb();m.Params.MIPGap=0;m.Params.DualReductions=0
    return m

def build_single_customer_market(parameters, make_model):
    import numpy as np
    from gurobipy import GRB

    facilities = parameters["facility_candidates"]
    customers = parameters["customers"]
    n = len(customers)
    if len(facilities) != n or [row["id"] for row in customers] != list(range(n)) or [row["id"] for row in facilities] != list(range(n)):
        raise ValueError("Expected aligned site and customer indices for this service market")
    def coords(rows):
        return np.asarray([(item["x_coord"], item["y_coord"]) for item in rows], dtype=float)
    sites, destinations = coords(facilities), coords(customers)
    distance = np.hypot(sites[:, None, 0] - destinations[:, 0], sites[:, None, 1] - destinations[:, 1])
    demand = np.asarray([c["demand"] for c in customers], dtype=float)
    capacity = np.asarray([f["capacity"] for f in facilities], dtype=float)
    radius = np.asarray([f["coverage_radius"] for f in facilities], dtype=float)
    fixed = np.asarray([f["fixed_cost"] for f in facilities], dtype=float)
    weights = parameters["cost_weights"]
    module_cost = weights["w_F"] * fixed
    route_price, direct_price = weights["w_R"], weights["w_A"]
    payload = parameters["vehicle_capacity"]
    legal = (2 * distance <= parameters["max_route_length"]) & (demand[None, :] <= payload)
    if not (np.all(distance <= radius[:, None]) and np.all(capacity > 0) and np.all(demand > 0) and
            2 * demand.min() > payload and np.all(module_cost >= 0) and route_price >= 0 and direct_price >= 0 and
            np.array_equal(legal, np.eye(n, dtype=bool))):
        raise ValueError("The input does not have complete direct coverage and exactly one legal singleton route per site")
    model = make_model("LoRP_SC_single_customer_paths")
    x = model.addMVar(n, vtype=GRB.INTEGER, name="x")
    z = model.addMVar((n,n), vtype=GRB.INTEGER, name="z")
    y = model.addMVar(n, vtype=GRB.INTEGER, name="route")
    vehicles = model.addMVar(n, vtype=GRB.INTEGER, name="v")
    model.addConstr(z.sum(axis=0) + y == 1, name="SC_2")
    model.addConstr(z @ demand + demand*y <= capacity*x, name="SC_3")
    model.addConstr(z <= x.reshape((n,1)), name="SC_4")
    model.addConstr(y <= x, name="SC_6")
    model.addConstr(vehicles == y, name="SC_7")
    model.addConstr(vehicles.sum() >= 0, name="SC_8")
    direct_cost = direct_price*distance
    tour_cost = 2*route_price*distance.diagonal()
    model.setObjective(module_cost @ x + (direct_cost*z).sum() + tour_cost @ y, GRB.MINIMIZE)
    # Integer modules supply total demand. Each customer incurs either direct or route service.
    lower = float(np.min(module_cost/capacity)*demand.sum() + np.minimum(direct_cost.min(axis=0),tour_cost).sum())
    x.Start = np.ceil(demand/capacity)
    z.Start = np.eye(n)
    y.Start = np.zeros(n)
    vehicles.Start = np.zeros(n)
    model.Params.BestObjStop = lower + 1e-7
    model._service_lower_bound = lower
    def check():
        assignments, modules, routes, fleet = z.X, x.X, y.X, vehicles.X
        objective = float(module_cost @ modules + np.sum(direct_cost*assignments) + tour_cost @ routes)
        residual = max(float(np.abs(assignments.sum(axis=0)+routes-1).max()),
                       float((assignments @ demand+demand*routes-capacity*modules).max()),
                       float((assignments-modules[:,None]).max()), float((routes-modules).max()),
                       float(np.abs(fleet-routes).max()), abs(objective-model.ObjVal), 0.0)
        if residual > 1e-5:
            raise ValueError(f"Service market primal residual {residual}")
        return dict(maximum_violation=residual,objective_recomputed=objective,
                    full_model_lower_bound=lower,facility_customer_decisions=n*n,
                    original_route_count=int(legal.sum()))
    model._check = check
    return model

def build_model(data):
    if data.get("instance_parameters",{}).get("service_market")=="unit-customer-market-v1":
        return build_single_customer_market(data["instance_parameters"], make_model)
    d=need(data,"instance_parameters");fac=need(d,"facility_candidates");cus=need(d,"customers")
    I=[x["id"] for x in fac];J=[x["id"] for x in cus];F={x["id"]:x for x in fac};C={x["id"]:x for x in cus}
    if len(set(I))!=len(I) or len(set(J))!=len(J): raise ValueError("Duplicate IDs")
    Q=float(need(d,"vehicle_capacity"));T=float(need(d,"max_route_length"));W=need(d,"cost_weights")
    q={j:float(need(C[j],"demand")) for j in J};cap={i:float(need(F[i],"capacity")) for i in I};fixed={i:float(need(F[i],"fixed_cost")) for i in I}
    if Q<=0: raise ValueError("Vehicle capacity must be positive for row (8)")
    def distance(a,b): return math.hypot(a["x_coord"]-b["x_coord"],a["y_coord"]-b["y_coord"])
    dij={(i,j):distance(F[i],C[j]) for i in I for j in J};djj={(j,h):distance(C[j],C[h]) for j in J for h in J if j!=h}
    Ji={i:[j for j in J if dij[i,j]<=need(F[i],"coverage_radius")] for i in I}
    uncovered=[j for j in J if not any(j in Ji[i] for i in I)]
    m=make_model("LoRP_SC_exact_route_expansion")
    # Nonnegative INTEGER x is literal (9), without adding an upper bound of 1.
    x=m.addVars(I,vtype=GRB.INTEGER,lb=0,name="x")
    z=m.addVars([(i,j) for i in I for j in Ji[i]],vtype=GRB.INTEGER,lb=0,name="z")
    v=m.addVars(I,vtype=GRB.INTEGER,lb=0,name="v")
    # Any feasible nonempty path selection has at most |J| paths by coverage (2).
    # Slots describe all simple depot-return paths satisfying the input Q and T.
    K=list(range(len(J)));active=m.addVars(K,vtype=GRB.BINARY,name="active")
    a=m.addVars(K,I,vtype=GRB.BINARY,name="route_facility")
    y=m.addVars(K,J,vtype=GRB.BINARY,name="route_customer")
    start=m.addVars(K,I,J,vtype=GRB.BINARY,name="start_arc")
    end=m.addVars(K,J,I,vtype=GRB.BINARY,name="end_arc")
    edge=m.addVars([(k,j,h) for k in K for j in J for h in J if j!=h],vtype=GRB.BINARY,name="customer_arc")
    order=m.addVars(K,J,lb=1,ub=max(1,len(J)),name="visit_order")
    assigned=m.addVars(K,I,J,vtype=GRB.BINARY,name="facility_route_customer")
    for k in K:
        m.addConstr(gp.quicksum(a[k,i] for i in I)==active[k])
        for i in I:
            m.addConstr(gp.quicksum(start[k,i,j] for j in J)==a[k,i])
            m.addConstr(gp.quicksum(end[k,j,i] for j in J)==a[k,i])
        for j in J:
            m.addConstr(gp.quicksum(start[k,i,j] for i in I)+gp.quicksum(edge[k,h,j] for h in J if h!=j)==y[k,j])
            m.addConstr(gp.quicksum(end[k,j,i] for i in I)+gp.quicksum(edge[k,j,h] for h in J if h!=j)==y[k,j])
            m.addConstr(y[k,j]<=active[k])
            for i in I:
                m.addConstr(assigned[k,i,j]<=a[k,i]);m.addConstr(assigned[k,i,j]<=y[k,j])
                m.addConstr(assigned[k,i,j]>=a[k,i]+y[k,j]-1)
        for j in J:
            for h in J:
                if j!=h: m.addConstr(order[k,h]>=order[k,j]+1-len(J)*(1-edge[k,j,h]))
        m.addConstr(gp.quicksum(q[j]*y[k,j] for j in J)<=Q*active[k])
        length=gp.quicksum(dij[i,j]*(start[k,i,j]+end[k,j,i]) for i in I for j in J)+gp.quicksum(djj[j,h]*edge[k,j,h] for j,h in djj)
        m.addConstr(length<=T*active[k])
        if k+1<len(K): m.addConstr(active[k]>=active[k+1])
        # Relabel routes by their minimum customer index; this only removes symmetry.
        for j in J[:k]: m.addConstr(y[k,j]==0)
    for j in J:
        m.addConstr(gp.quicksum(z[i,j] for i in I if j in Ji[i])+gp.quicksum(y[k,j] for k in K)==1,name=f"SC_2[{j}]")
    for i in I:
        m.addConstr(gp.quicksum(q[j]*z[i,j] for j in Ji[i])+gp.quicksum(q[j]*assigned[k,i,j] for k in K for j in J)<=cap[i]*x[i],name=f"SC_3[{i}]")
        for j in Ji[i]: m.addConstr(z[i,j]<=x[i],name=f"SC_4[{i},{j}]")
        for j in J: m.addConstr(gp.quicksum(assigned[k,i,j] for k in K)<=x[i],name=f"SC_6[{i},{j}]")
        m.addConstr(gp.quicksum(a[k,i] for k in K)==v[i],name=f"SC_7[{i}]")
    m.addConstr(gp.quicksum(v[i] for i in I)>=math.ceil(sum(q[j] for j in uncovered)/Q),name="SC_8")
    routing=gp.quicksum(dij[i,j]*(start[k,i,j]+end[k,j,i]) for k in K for i in I for j in J)+gp.quicksum(djj[j,h]*edge[k,j,h] for k in K for j,h in djj)
    m.setObjective(need(W,"w_F")*gp.quicksum(fixed[i]*x[i] for i in I)+need(W,"w_R")*routing+need(W,"w_A")*gp.quicksum(dij[i,j]*z[i,j] for i,j in z),GRB.MINIMIZE)
    def check():
        routes=[];cover={j:sum(z[i,j].X for i in I if j in Ji[i]) for j in J};loads={i:sum(q[j]*z[i,j].X for j in Ji[i]) for i in I};count={i:0 for i in I};lengthsum=0;viol=[0]
        for k in K:
            if active[k].X<.5: continue
            origin=next(i for i in I if a[k,i].X>.5);j=next(j for j in J if start[k,origin,j].X>.5);seq=[];seen=set()
            while True:
                if j in seen: raise RuntimeError("Subtour in solution")
                seq.append(j);seen.add(j)
                if end[k,j,origin].X>.5: break
                j=next(h for h in J if h!=j and edge[k,j,h].X>.5)
            length=dij[origin,seq[0]]+dij[origin,seq[-1]]+sum(djj[j,h] for j,h in zip(seq,seq[1:]));load=sum(q[j] for j in seq)
            viol.extend([load-Q,length-T]);lengthsum+=length;loads[origin]+=load;count[origin]+=1
            for j in seq: cover[j]+=1;viol.append(1-x[origin].X)
            routes.append({"facility":origin,"customers":seq,"length":length,"demand":load})
        viol.extend(abs(cover[j]-1) for j in J);viol.extend(loads[i]-cap[i]*x[i].X for i in I);viol.extend(abs(count[i]-v[i].X) for i in I)
        obj=W["w_F"]*sum(fixed[i]*x[i].X for i in I)+W["w_R"]*lengthsum+W["w_A"]*sum(dij[i,j]*z[i,j].X for i,j in z)
        vio=max(viol);assert vio<1e-5 and abs(obj-m.ObjVal)<1e-4
        return {"routes":routes,"maximum_violation":vio,"objective_recomputed":obj}
    m._check=check
    return m

def solve(data,time_limit):
    m=build_model(data);m.Params.TimeLimit=min(time_limit,_case_seconds_left());checked_optimize(m)
    names={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit",11:"interrupted",13:"suboptimal"}
    result={"status":names.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    try:
        b=float(m.ObjBound);result["best_bound"]=b if math.isfinite(b) else None
    except (AttributeError,gp.GurobiError): pass
    if m.SolCount:
        result["validation"]=m._full_constraint_validation
        result["objective_value"]=m.ObjVal
        result["variables"]={v.VarName:v.X for v in m.getVars()}
        if m.IsMIP: result["mip_gap"]=m.MIPGap
        result["solver_quality"]={}
        for attr in ["ConstrVio","BoundVio","IntVio"]:
            try: result["solver_quality"][attr]=m.getAttr(attr)
            except (AttributeError,gp.GurobiError): pass
        if hasattr(m,"_check"): result["independent_check"]=m._check()
    if m.SolCount and hasattr(m,"_service_lower_bound"):
        lower=m._service_lower_bound
        counts=dict(variables=m.NumVars,constraints=m.NumConstrs)
        result["objective"]=m.ObjVal
        result["solver_metadata"]=dict(source_variables=m.NumVars,source_constraints=m.NumConstrs,
            reduced_model=counts,solver_seconds=m.Runtime,native_status=int(m.Status),native_best_bound=result["best_bound"])
        if abs(m.ObjVal-lower)<=1e-7:
            result.update(status="optimal",best_bound=lower,mip_gap=0.0)
    return result
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--instance",required=True);ap.add_argument("--output",required=True);ap.add_argument("--time-limit",type=float,default=3600);a=ap.parse_args()
    try: result=solve(json.loads(pathlib.Path(a.instance).read_text(encoding="utf-8-sig")),a.time_limit)
    except MissingInput as e: result={"status":"missing_input","objective_value":None,"error":str(e)}
    except Exception as e: result={"status":"error","objective_value":None,"error":str(e)}
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
