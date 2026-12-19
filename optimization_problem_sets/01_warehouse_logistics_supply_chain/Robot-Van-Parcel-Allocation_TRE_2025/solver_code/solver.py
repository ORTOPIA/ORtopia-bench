"""Implementation reconciled to the selected immutable 02_mathematical_model.tex.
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
    P=need(data,"P");Z=need(data,"Z");R=need(data,"R_z");zone=need(data,"package_zone");dist=need(data,"distance_matrix")
    weights=need(data,"weight_kg");sizes=need(data,"size_measure");mW=need(data,"m_W");mM=need(data,"m_M")
    large={p:lookup(weights,p)>mW or lookup(sizes,p)>mM for p in P}
    cT=need(data,"c_T");cR=need(data,"c_R");fcT=need(data,"fc_T");fcR=need(data,"fc_R")
    if fcT is None or fcR is None: raise MissingInput("Separate fc_T/fc_R, or an explicitly common c_F, required")
    Q_R=need(data,"Q_R");Q_T=need(data,"Q_T");D=need(data,"D_max")
    def dvalue(p,q):
        row=lookup(dist,p)
        if p==q and isinstance(row,dict) and q not in row and str(q) not in row: return 0
        return lookup(row,q)
    m=make_model("literal_robot_truck_assignment");xt=m.addVars(P,vtype=GRB.BINARY,name="xT");xr=m.addVars([(p,z,r) for p in P for z in Z for r in R[z]],vtype=GRB.BINARY,name="xR");zr=m.addVars([(z,r) for z in Z for r in R[z]],vtype=GRB.BINARY,name="zR");yt=m.addVar(lb=1,vtype=GRB.INTEGER,name="yT")
    for p in P:
        for other_zone in Z:
            if other_zone != zone[p]:
                for r in R[other_zone]:m.addConstr(xr[p,other_zone,r]==0,name=f"zone_domain[{p},{other_zone},{r}]")
        m.addConstr(gp.quicksum(xr[p,zone[p],r] for r in R[zone[p]])+xt[p]==1,name=f"1[{p}]")
        if large[p]:m.addConstr(xt[p]==1,name=f"2[{p}]")
    for z in Z:
        for r in R[z]:
            m.addConstr(gp.quicksum(xr[p,z,r] for p in P if zone[p]==z)<=Q_R*zr[z,r],name=f"3[{z},{r}]")
            for p in P:
                for q in P:
                    # Supplied diagonal values are respected; absent diagonals use the distance convention d_pp=0.
                    dpq=dvalue(p,q)
                    if dpq>D:m.addConstr(xr[p,z,r]+xr[q,z,r]<=1,name=f"5[{p},{q},{z},{r}]")
    m.addConstr(gp.quicksum(xt.values())+gp.quicksum(zr.values())<=Q_T*yt,name="4")
    m.setObjective(cT*gp.quicksum(xt.values())+cR*gp.quicksum(xr.values())+fcT*yt+(fcR+cT)*gp.quicksum(zr.values()),GRB.MINIMIZE)
    def check():
        vio=[0,1-yt.X]+[abs(xt[p].X+sum(xr[p,zone[p],r].X for r in R[zone[p]])-1) for p in P]
        vio.extend(sum(xr[p,z,r].X for p in P if zone[p]==z)-Q_R*zr[z,r].X for z in Z for r in R[z]);vio.append(sum(v.X for v in xt.values())+sum(v.X for v in zr.values())-Q_T*yt.X)
        for z in Z:
            for r in R[z]:
                for p in P:
                    for q in P:
                        if dvalue(p,q)>D:vio.append(xr[p,z,r].X+xr[q,z,r].X-1)
        obj=cT*sum(v.X for v in xt.values())+cR*sum(v.X for v in xr.values())+fcT*yt.X+(fcR+cT)*sum(v.X for v in zr.values())
        assert max(vio)<1e-6 and abs(obj-m.ObjVal)<1e-6
        return {"maximum_violation":max(vio),"objective_recomputed":obj,"fc_T":fcT,"fc_R":fcR,"fixed_cost_mapping":"explicit separate fixed costs fc_T and fc_R; source Table 4"}
    m._check=check;return m

"""Per-instance native solve deadline, shared by building, retries and solver children."""
import os as _budget_os
import time as _budget_time


def _begin_case_budget(seconds):
    if not 0 < seconds <= 3600:
        raise ValueError("The per-instance time limit must be in (0, 3600] seconds")
    _budget_os.environ["BENCHMARK_CASE_DEADLINE"] = str(_budget_time.monotonic() + seconds)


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


def solve(data,time_limit):
    if data.get("distance_encoding")=="absolute_position_v1":
        from robot_assignment import solve_matrix
        _begin_case_budget(time_limit)
        return solve_matrix(data,_case_seconds_left,_solver_memory_gb)
    m=build_model(data);m.Params.TimeLimit=time_limit;checked_optimize(m)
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
