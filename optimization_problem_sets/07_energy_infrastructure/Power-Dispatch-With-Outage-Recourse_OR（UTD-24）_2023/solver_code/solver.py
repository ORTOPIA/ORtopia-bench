"""Exact implementation of the fixed eight-variable quadratic program in 02."""
import argparse, hashlib, json, pathlib
import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize
FIXED={"generators":[1,2,3],"cases":[0,1],"demand":1,"base_upper":[1,1,0.25],"contingency_generator3_upper":0.25,"base_quadratic":[1,1,1],"base_generator3_linear":2,"shortage_quadratic":10,"shortage_linear":3}
def solve(data,time_limit):
    if data.get("dispatch_formulation")=="single_bus_sparse_outage_grid_v1":
        from outage_grid import solve_outage_grid
        return solve_outage_grid(data,time_limit)
    if data.get("fixed_model_data") != FIXED:
        raise ValueError("This selected model has fixed numerical data; fixed_model_data must equal FIXED exactly.")
    m=gp.Model("three_generator_single_contingency");m.Params.Threads=2;m.Params.TimeLimit=time_limit
    m.Params.OptimalityTol=1e-9;m.Params.FeasibilityTol=1e-9;m.Params.BarConvTol=1e-12
    p=m.addVars([1,2,3],[0,1],lb=-GRB.INFINITY,name="p")
    sigma=m.addVar(lb=0,name="sigma_1");delta=m.addVar(lb=-GRB.INFINITY,name="delta_1")
    for g,ub in zip([1,2,3],FIXED["base_upper"]):
        p[g,0].LB=0;p[g,0].UB=ub
    p[3,1].LB=0;p[3,1].UB=0.25
    m.addConstr(sum(p[g,0] for g in [1,2,3])==1,"base_balance")
    m.addConstr(p[1,1]==0,"outage");m.addConstr(p[2,1]==p[2,0],"unchanged_generator2")
    m.addConstr(p[3,1]==p[3,0]+delta,"response")
    m.addConstr(sum(p[g,1] for g in [1,2,3])+sigma==1,"contingency_balance")
    m.setObjective(sum(p[g,0]*p[g,0] for g in [1,2,3])+2*p[3,0]+10*sigma*sigma+3*sigma,GRB.MINIMIZE)
    checked_optimize(m)
    statuses={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit"}
    out={"status":statuses.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    if m.SolCount:
        out["validation"]=m._full_constraint_validation
        x={(g,k):p[g,k].X for g in [1,2,3] for k in [0,1]};s=sigma.X;d=delta.X
        obj=sum(x[g,0]**2 for g in [1,2,3])+2*x[3,0]+10*s*s+3*s
        eq=[sum(x[g,0] for g in [1,2,3])-1,x[1,1],x[2,1]-x[2,0],x[3,1]-x[3,0]-d,sum(x[g,1] for g in [1,2,3])+s-1]
        bounds=[-s,-x[3,1],x[3,1]-0.25]+[-x[g,0] for g in [1,2,3]]+[x[g,0]-ub for g,ub in zip([1,2,3],[1,1,.25])]
        vio=max([abs(v) for v in eq]+bounds+[0])
        out.update(objective_value=m.ObjVal,best_bound=m.ObjVal if m.Status==2 else None,mip_gap=0.0 if m.Status==2 else None,variables={v.VarName:v.X for v in m.getVars()},independent_check={"maximum_violation":vio,"objective_recomputed":obj,"objective_error":abs(obj-m.ObjVal)})
        if vio>1e-7 or abs(obj-m.ObjVal)>1e-7: raise RuntimeError("Independent constraint/objective check failed")
    return out
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--instance",required=True);ap.add_argument("--output",required=True);ap.add_argument("--time-limit",type=float,default=3600);a=ap.parse_args()
    try: result=solve(json.loads(pathlib.Path(a.instance).read_text(encoding="utf-8-sig")),a.time_limit)
    except Exception as e: result={"status":"error","objective_value":None,"error":str(e)}
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
