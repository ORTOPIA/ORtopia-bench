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
    d=data.get("model_data",data)
    keys=["K","V","A","source","sink","D","A_plus","A_minus","C1","C2","E_max"]
    missing=[k for k in keys if k not in d]
    if missing: raise MissingInput("Exact02 network data missing: "+", ".join(missing)+". Legacy headway arcs are time bounds, not enumerated conflict-cover subsets C1/C2; missing virtual-source arcs and energy must not be filled with zero.")
    K=d["K"];V=d["V"];rows=d["A"];ids=[need(x,"id") for x in rows]
    if len(set(ids))!=len(ids): raise ValueError("Duplicate arc IDs")
    arcs={a["id"]:a for a in rows}
    for a in rows:
        for key in ["from","to","c","e"]: need(a,key)
        if a["from"] not in V or a["to"] not in V: raise ValueError("Arc endpoint outside V")
    m=make_model("exact_multicommodity_electric_bus_network");x=m.addVars(K,ids,vtype=GRB.BINARY,name="x")
    for k in K:
        m.addConstr(gp.quicksum(x[k,i] for i,a in arcs.items() if a["from"]==d["source"])==1,name=f"2[{k}]")
        m.addConstr(gp.quicksum(x[k,i] for i,a in arcs.items() if a["to"]==d["sink"])==1,name=f"3[{k}]")
        for u in V:
            if u not in [d["source"],d["sink"]]:
                m.addConstr(gp.quicksum(x[k,i] for i,a in arcs.items() if a["from"]==u)==gp.quicksum(x[k,i] for i,a in arcs.items() if a["to"]==u),name=f"4[{k},{u}]")
        for dep in d["D"]: m.addConstr(gp.quicksum(x[k,i] for i in lookup(d["A_plus"],dep))==gp.quicksum(x[k,i] for i in lookup(d["A_minus"],dep)),name=f"5[{k},{dep}]")
        m.addConstr(gp.quicksum(a["e"]*x[k,i] for i,a in arcs.items())<=d["E_max"],name=f"6[{k}]")
    for j,C in enumerate(d["C1"]): m.addConstr(gp.quicksum(x[k,i] for k in K for i in C)<=1,name=f"7[{j}]")
    for j,C in enumerate(d["C2"]): m.addConstr(gp.quicksum(x[k,i] for k in K for i in C)>=1,name=f"8[{j}]")
    m.setObjective(gp.quicksum(-a["c"]*x[k,i] for k in K for i,a in arcs.items()),GRB.MAXIMIZE)
    return m

"""Independent evaluation of exported model rows at the returned point."""
import math

def check_model(m):
    violations=[];max_relative=0.;max_absolute=0.;counts={'linear':0,'quadratic':0,'general':0,'domain':0}
    def assess(lhs,rhs,sense,name):
        nonlocal max_relative,max_absolute
        v=max(0.,lhs-rhs) if sense=='<' else max(0.,rhs-lhs) if sense=='>' else abs(lhs-rhs)
        rel=v/(1+abs(lhs)+abs(rhs));max_relative=max(max_relative,rel);max_absolute=max(max_absolute,v)
        if not math.isfinite(lhs) or rel>1e-6:violations.append({'name':name,'lhs':lhs,'rhs':rhs,'violation':v})
    def linear(e):return e.getConstant()+sum(e.getCoeff(i)*e.getVar(i).X for i in range(e.size()))
    def quadratic(e):return linear(e.getLinExpr())+sum(e.getCoeff(i)*e.getVar1(i).X*e.getVar2(i).X for i in range(e.size()))
    for v in m.getVars():
        counts['domain']+=1
        if v.LB>-1e90:assess(v.X,v.LB,'>',v.VarName+' LB')
        if v.UB<1e90:assess(v.X,v.UB,'<',v.VarName+' UB')
        if v.VType in 'BI':assess(v.X,round(v.X),'=',v.VarName+' integer')
    for c in m.getConstrs():
        counts['linear']+=1;assess(linear(m.getRow(c)),c.RHS,c.Sense,c.ConstrName)
    for c in m.getQConstrs():
        counts['quadratic']+=1;assess(quadratic(m.getQCRow(c)),c.QCRHS,c.QCSense,c.QCName)
    unchecked=[]
    for c in m.getGenConstrs():
        typ=c.GenConstrType;counts['general']+=1
        if typ==2:
            a,b=m.getGenConstrAbs(c);assess(a.X,abs(b.X),'=',c.GenConstrName)
        elif typ in [0,1]:
            a,b,k=(m.getGenConstrMax(c) if typ==0 else m.getGenConstrMin(c));vals=[v.X for v in b]+[k]
            assess(a.X,(max(vals) if typ==0 else min(vals)),'=',c.GenConstrName)
        elif typ==7:
            bv,bval,expr,sense,rhs=m.getGenConstrIndicator(c)
            if abs(bv.X-bval)<1e-5:assess(linear(expr),rhs,sense,c.GenConstrName)
        else:unchecked.append({'name':c.GenConstrName,'type':typ})
    obj=m.getObjective();value=quadratic(obj) if hasattr(obj,'getLinExpr') else linear(obj)
    assess(value,m.ObjVal,'=','objective')
    return {'passed':not violations and not unchecked,'counts':counts,'max_relative_violation':max_relative,'max_absolute_violation':max_absolute,'objective_recomputed':value,'violations':violations[:30],'unchecked_general_constraints':unchecked}

def solve(data,time_limit):
    m=build_model(data);m.Params.TimeLimit=min(time_limit,_case_seconds_left());checked_optimize(m)
    names={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit",11:"interrupted",13:"suboptimal"}
    result={"status":names.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    try:
        b=float(m.ObjBound);result["best_bound"]=b if math.isfinite(b) else None
    except (AttributeError,gp.GurobiError): pass
    if m.SolCount:
        result["objective_value"]=m.ObjVal
        result["validation"]=m._full_constraint_validation
        result["legacy_validation"]=check_model(m)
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
