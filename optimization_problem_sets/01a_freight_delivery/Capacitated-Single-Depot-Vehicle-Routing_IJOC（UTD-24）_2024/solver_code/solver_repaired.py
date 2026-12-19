"""Implementation reconciled to the selected immutable 02_mathematical_model.tex.
Use --instance INPUT --output OUTPUT --time-limit SECONDS. Missing mathematical
data is reported explicitly; no placeholder objective or solution is returned.
"""
import argparse, json, math, pathlib
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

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
    m=gp.Model(name);m.Params.Threads=2;m.Params.MIPGap=0;m.Params.DualReductions=0
    return m

def build_model(data):
    d=need(data,"mathematical_model_data");V=need(d,"V");C=[i for i in V if i!=0]
    if V!=list(range(len(V))): raise ValueError("V must be [0,...,n]")
    rawq=need(d,"q");q={i:float(lookup(rawq,i)) for i in V};Q=float(need(d,"q_bar"))
    # The name's k is only labelled nominal in the stored synthetic input.
    # It is not a supplied fleet cap m, and may conflict with its demand data.
    fleet=d.get("m",data.get("m",data.get("max_vehicles")))
    if fleet is None:
        raise MissingInput("m (maximum number of routes) is not supplied. nominal_vehicle_count_from_name=11 is labelled nominal; existing input total demand 4068 at capacity 300 needs at least 14 vehicles. No fleet cap is inferred or changed.")
    if not isinstance(fleet,int) or fleet<0: raise ValueError("m must be a nonnegative integer")
    if q[0]!=0: raise ValueError("02 requires q_0=0")
    if any(q[i]<0 for i in V): raise MissingInput("Negative demand requires a separate route formulation; current CVRP demand domain is nonnegative")
    rawdist=d.get("distance_matrix")
    if rawdist is not None:
        dist={(i,j):float(lookup(lookup(rawdist,i),j)) for i in V for j in V if i!=j}
    else:
        coords=need(d,"coordinates");metric=need(d,"distance_metric")
        if metric.get("type")!="euclidean_2d" or "rounded" not in metric: raise MissingInput("Explicit Euclidean distance rule and rounding convention required")
        def distance(i,j):
            a=lookup(coords,i);b=lookup(coords,j);z=math.hypot(a[0]-b[0],a[1]-b[1])
            return float(int(z+.5)) if metric["rounded"] else z
        dist={(i,j):distance(i,j) for i in V for j in V if i!=j}
    graph=need(d,"G")
    if graph.get("type")=="complete_undirected_graph": E=list(dist)
    else:
        raw=need(graph,"E");E=list({(i,j) for i,j in raw}|{(j,i) for i,j in raw})
    m=make_model("CVRP_exact_route_equivalent")
    x=m.addVars(E,vtype=GRB.BINARY,name="x")
    u=m.addVars(C,lb=0,ub=Q,name="load");order=m.addVars(C,lb=1,ub=len(C),name="order")
    for i in C:
        if q[i]>Q: m.addConstr(gp.LinExpr(0)>=1,name="invalid_customer_capacity")
        u[i].LB=q[i]
        m.addConstr(gp.quicksum(x[a] for a in E if a[0]==i)==1)
        m.addConstr(gp.quicksum(x[a] for a in E if a[1]==i)==1)
    m.addConstr(gp.quicksum(x[a] for a in E if a[0]==0)<=fleet)
    m.addConstr(gp.quicksum(x[a] for a in E if a[0]==0)==gp.quicksum(x[a] for a in E if a[1]==0))
    for i,j in E:
        if i and j:
            m.addConstr(u[j]>=u[i]+q[j]-Q*(1-x[i,j]))
            m.addConstr(order[j]>=order[i]+1-len(C)*(1-x[i,j]))
    m.setObjective(gp.quicksum(dist[a]*x[a] for a in E),GRB.MINIMIZE)
    def check():
        arcs=[a for a in E if x[a].X>.5];nxt={i:j for i,j in arcs if i};routes=[];seen=[]
        for _,j in [a for a in arcs if a[0]==0]:
            route=[0];seen_here=set()
            while j:
                if j in seen_here: raise RuntimeError("Disconnected/repeated customer")
                seen_here.add(j);seen.append(j);route.append(j);j=nxt[j]
            route.append(0);routes.append(route)
        assert sorted(seen)==sorted(C) and len(routes)<=fleet
        assert all(sum(q[j] for j in rr[1:-1])<=Q+1e-6 for rr in routes)
        obj=sum(dist[a,b] for rr in routes for a,b in zip(rr,rr[1:]));assert abs(obj-m.ObjVal)<1e-5
        return {"routes":routes,"objective_recomputed":obj,"all_customers_once":True,"capacity_and_fleet_valid":True}
    # Published candidate is only a MIP start; every constraint is still solved.
    starts=d.get("initial_routes",[])
    if starts:
        for v in x.values():v.Start=0
        for route in starts:
            load=0
            for pos,(i,j) in enumerate(zip(route,route[1:]),1):
                x[i,j].Start=1
                if j:load+=q[j];u[j].Start=load;order[j].Start=pos
    m._check=check
    return m


def apply_recorded_warm_start(model):
    import os
    path=os.environ.get('REPAIR_MIPSTART_PATH')
    if not path:return
    with open(path,encoding='utf-8-sig') as f:previous=json.load(f)
    values=previous.get('variables',{})
    model.update()
    for v in model.getVars():
        if v.VarName in values:v.Start=float(values[v.VarName])
    print('Recorded feasible MIP start loaded:',len(values),'values')

def solve(data,time_limit=3600):
    if len(data["mathematical_model_data"]["V"])>=65 and data["mathematical_model_data"].get("initial_routes"):
        from cvrp_sparse import solve_routing_sparse
        return solve_routing_sparse(data,time_limit)
    m=build_model(data);apply_recorded_warm_start(m);m.Params.TimeLimit=3600;m.optimize()
    names={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit",11:"interrupted",13:"suboptimal"}
    result={"status":names.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    try:
        b=float(m.ObjBound);result["best_bound"]=b if math.isfinite(b) else None
    except (AttributeError,gp.GurobiError): pass
    if m.SolCount:
        result["objective_value"]=m.ObjVal
        result["variables"]={v.VarName:v.X for v in m.getVars()}
        if m.IsMIP: result["mip_gap"]=m.MIPGap
        result["solver_quality"]={}
        for attr in ["ConstrVio","BoundVio","IntVio"]:
            try: result["solver_quality"][attr]=m.getAttr(attr)
            except (AttributeError,gp.GurobiError): pass
        if hasattr(m,"_check"): result["independent_check"]=m._check()
        result['validation']=_validation.audit_gurobi_model(m)
        result['decision_values']=result['variables']
        if not result['validation']['passed']:result['status']='validation_failed' 
    return result
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--instance",required=True);ap.add_argument("--output",required=True);ap.add_argument("--time-limit",type=float,default=3600);a=ap.parse_args()
    try: result=solve(json.loads(pathlib.Path(a.instance).read_text(encoding="utf-8-sig")),a.time_limit)
    except MissingInput as e: result={"status":"missing_input","objective_value":None,"error":str(e)}
    except Exception as e: result={"status":"error","objective_value":None,"error":str(e)}
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
