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
    m=gp.Model(name);m.Params.Threads=2;m.Params.MIPGap=0;m.Params.DualReductions=0
    return m

def build_model(data):
    F={x["id"]:x for x in need(data,"fleets")};L={x["id"]:x for x in need(data,"lines")};S={x["id"]:x for x in need(data,"stations")};K={x["id"]:x for x in need(data,"commodities")}
    ins={k:need(lookup(data["commodity_station_mapping"],k),"in_stations") for k in K};outs={k:need(lookup(data["commodity_station_mapping"],k),"out_stations") for k in K}
    lin={l:list(need(L[l],"in_stations")) for l in L}
    lout={l:list(need(L[l],"out_stations")) for l in L}
    for l in L:
        order=L[l]["stations"]
        if set(lin[l]) & set(lout[l]) or not set(lin[l]+lout[l]) <= set(order):
            raise MissingInput("Line loading and unloading stops must be explicit and disjoint")
        if lin[l] and lout[l] and max(order.index(s) for s in lin[l]) >= min(order.index(t) for t in lout[l]):
            raise MissingInput("All loading stops must precede unloading stops on each directed line")

    keys=[(k,l,s,t) for k in K for l in L for s in ins[k] if s in lin[l] for t in outs[k] if t in lout[l]]
    # Explicit ordered/disjoint per-line sets ensure every allowed pair uses transit.
    m=make_model("selected_freight_path_flow");x=m.addVars(list(S),vtype=GRB.BINARY,name="x");y=m.addVars(list(L),vtype=GRB.BINARY,name="y");z=m.addVars(list(F),vtype=GRB.BINARY,name="z");flow=m.addVars(keys,vtype=GRB.INTEGER,lb=0,name="w")
    m.addConstr(gp.quicksum(S[s]["cost"]*x[s] for s in S)+gp.quicksum(L[l]["cost"]*y[l] for l in L)+gp.quicksum(F[f]["cost"]*z[f] for f in F)<=need(data,"budget"),name="budget")
    m.addConstr(gp.quicksum(x.values())<=need(data,"max_stations"));m.addConstr(gp.quicksum(y.values())<=need(data,"max_lines"));m.addConstr(gp.quicksum(z.values())<=need(data,"max_fleets"))
    for l in L:
        m.addConstr(y[l]<=z[need(L[l],"required_fleet")]);m.addConstr(y[l]<=gp.quicksum(x[s] for s in lin[l]));m.addConstr(y[l]<=gp.quicksum(x[s] for s in lout[l]))
    for s in S:m.addConstr(x[s]<=gp.quicksum(y[l] for l in L if s in L[l]["stations"]))
    for f in F:m.addConstr(z[f]<=gp.quicksum(y[l] for l in L if L[l]["required_fleet"]==f))
    for k in K:m.addConstr(gp.quicksum(flow[key] for key in keys if key[0]==k)<=K[k]["demand"])
    for l in L:m.addConstr(gp.quicksum(flow[key] for key in keys if key[1]==l)<=L[l]["capacity"]*y[l])
    for s in S:m.addConstr(gp.quicksum((int(key[2]==s)+int(key[3]==s))*flow[key] for key in keys)<=S[s]["capacity"]*x[s])
    m.setObjective(gp.quicksum(flow.values()),GRB.MAXIMIZE)
    def check():
        used={key:flow[key].X for key in keys};viol=[0]
        viol.extend(sum(used[key] for key in keys if key[0]==k)-K[k]["demand"] for k in K)
        viol.extend(sum(used[key] for key in keys if key[1]==l)-L[l]["capacity"]*y[l].X for l in L)
        viol.extend(sum((int(key[2]==s)+int(key[3]==s))*used[key] for key in keys)-S[s]["capacity"]*x[s].X for s in S)
        assert max(viol)<1e-6 and abs(sum(used.values())-m.ObjVal)<1e-6
        return {"objective_recomputed":sum(used.values()),"maximum_flow_violation":max(viol),"flows":[{"index":list(k),"value":v} for k,v in used.items() if v>1e-8]}
    m._check=check;return m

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
    return result
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--instance",required=True);ap.add_argument("--output",required=True);ap.add_argument("--time-limit",type=float,default=3600);a=ap.parse_args()
    try: result=solve(json.loads(pathlib.Path(a.instance).read_text(encoding="utf-8-sig")),a.time_limit)
    except MissingInput as e: result={"status":"missing_input","objective_value":None,"error":str(e)}
    except Exception as e: result={"status":"error","objective_value":None,"error":str(e)}
    pathlib.Path(a.output).write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False),encoding="utf-8")
