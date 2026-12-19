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
    s=need(data,"sets");d=need(data,"parameters");A=s["A"];C=s["C"];CD=s["CD"];CS=s["CS"];V=s["V"];N=[tuple(e) for e in s["N"]]
    # Hospital capacity keys explicitly identify the hospital set when CH is omitted.
    CH=need(s,"CH")
    uq=d["demand_U"];lq=d["demand_L"];lsq=d["capacity_hospital"];tsup=need(d,"total_supply")
    m=make_model("literal_disaster_relief_network")
    U=m.addVars(A,C,C,lb=0,name="UZ");LZ=m.addVars(C,C,lb=0,vtype=GRB.INTEGER,name="LZ")
    for o in C:
        for p in C:
            if (o,p) not in N:
                LZ[o,p].UB=0
                for a in A: U[a,o,p].UB=0
    UD=m.addVars(A,CD,lb=0,name="UDEV");LD=m.addVars(CD,lb=0,name="LDEV");SUP=m.addVars(A,CS,lb=0,name="SUP")
    Y=m.addVars([(o,p,v) for o,p in N for v in V],lb=0,vtype=GRB.INTEGER,name="Y")
    for a in A:
        for o in CD:m.addConstr(gp.quicksum(U[a,p,o]-U[a,o,p] for p in C)+UD[a,o]==uq[a][o],name=f"1[{a},{o}]")
        for o in CS:m.addConstr(gp.quicksum(-U[a,p,o]+U[a,o,p] for p in C)<=SUP[a,o],name=f"3[{a},{o}]")
        m.addConstr(gp.quicksum(UD[a,o] for o in CD)==max(sum(uq[a][o] for o in CD)-tsup[a],0),name=f"5[{a}]")
        m.addConstr(gp.quicksum(SUP[a,o] for o in CS)<=tsup[a],name=f"7[{a}]")
    for o in CD:m.addConstr(gp.quicksum(-LZ[p,o]+LZ[o,p] for p in C)+LD[o]==lq[o],name=f"2[{o}]")
    for o in CH:m.addConstr(gp.quicksum(LZ[p,o]-LZ[o,p] for p in C)<=lsq[o],name=f"4[{o}]")
    m.addConstr(gp.quicksum(LD[o] for o in CD)==max(sum(lq[o] for o in CD)-sum(lsq[o] for o in CH),0),name="6")
    for o,p in N:
        m.addConstr(gp.quicksum(U[a,o,p] for a in A)<=gp.quicksum(d["vehicle_capacity_U"][v]*Y[o,p,v] for v in V),name=f"8a[{o},{p}]")
        m.addConstr(LZ[o,p]<=gp.quicksum(d["vehicle_capacity_L"][v]*Y[o,p,v] for v in V),name=f"8b[{o},{p}]")
    for v in V:
        for o in CD:m.addConstr(gp.quicksum(Y[o,p,v] for p in C if (o,p) in N)==gp.quicksum(Y[p,o,v] for p in C if (p,o) in N),name=f"9[{o},{v}]")
        m.addConstr(gp.quicksum(Y[o,p,v] for o,p in N if o in set(CS)|set(CH))<=d["vehicle_availability"][v],name=f"10[{v}]")
    m.setObjective(gp.quicksum(d["travel_time"][o][p]*Y[o,p,v] for o,p in N for v in V),GRB.MINIMIZE)
    return m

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
    if data.get("transport_encoding")=="one_depot_two_hospitals":
        from relief_network import solve_relief
        _begin_case_budget(min(time_limit,_case_seconds_left()))
        return solve_relief(data,_case_seconds_left,_solver_memory_gb)
    m=build_model(data);m.Params.TimeLimit=time_limit;checked_optimize(m,)
    names={2:"optimal",3:"infeasible",4:"infeasible_or_unbounded",5:"unbounded",9:"time_limit",11:"interrupted",13:"suboptimal"}
    result={"status":names.get(m.Status,str(m.Status)),"objective_value":None,"best_bound":None,"mip_gap":None,"variables":{},"runtime_seconds":m.Runtime}
    try:
        b=float(m.ObjBound);result["best_bound"]=b if math.isfinite(b) else None
    except (AttributeError,gp.GurobiError): pass
    if m.SolCount:
        result["objective_value"]=m.ObjVal
        result["validation"]=m._full_constraint_validation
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
