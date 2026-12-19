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
    d=data.get("model_data",data)
    keys=["B_L","B_D","B_T","P_N","P_U","K","I","z","beta","gamma","capacity","trip_cost","v_min","v_max","distance","current_stop","current_time","previous_stop_time","remaining_distance","turnaround","boarding_time","alighting_time","tau_max","T_W","M","w1","w2","w3","fixed_assignment"]
    missing=[k for k in keys if k not in d]
    if missing: raise MissingInput("Selected02 requires "+", ".join(missing)+". Current sample is an algorithm-performance summary, not a numeric vehicle/passenger instance.")
    BL=d["B_L"];BD=d["B_D"];BT=d["B_T"];B=BL+BD+BT;PN=d["P_N"];PU=d["P_U"];P=PN+PU;K=range(1,d["K"]+1);I=range(1,d["I"]+1);last=d["I"];M=d["M"];now=d["current_time"]
    if len(set(B))!=len(B) or len(set(P))!=len(P): raise ValueError("State sets must be disjoint")
    m=make_model("literal_fixed_bus_model")
    alpha=m.addVars(B,K,vtype=GRB.BINARY,name="alpha");x=m.addVars(B,K,P,vtype=GRB.BINARY,name="x")
    arr=m.addVars(B,K,I,lb=0,name="t");dep=m.addVars(B,K,I,lb=0,name="bar_t");load=m.addVars(B,K,I,lb=0,name="y");dwell=m.addVars(B,K,I,lb=0,name="Delta_t")
    tp=m.addVars(P,lb=0,name="t_p");bp=m.addVars(P,lb=0,name="bar_t_p");psi=m.addVar(lb=0,name="Psi")
    def par(name,k): return lookup(d[name],k)
    def coef(name,p,i): return lookup(lookup(d[name],p),i)
    def board(b,k,i,ps): return gp.quicksum(x[b,k,p]*coef("beta",p,i)*par("z",p) for p in ps)
    def alight(b,k,i): return gp.quicksum(x[b,k,p]*coef("gamma",p,i)*par("z",p) for p in P)
    def prev(b,i): return lookup(lookup(d["previous_stop_time"],b),i)
    for p in PN: m.addConstr(bp[p]-par("requested_pickup",p)<=psi,name="1c")
    for b in BL: m.addConstr(arr[b,1,1]>=max(now,prev(b,last)+d["turnaround"]),name="2a")
    for b in BT:
        cur=par("current_stop",b);gap=arr[b,1,cur]-now
        m.addConstr(gap>=par("remaining_distance",b)/par("v_max",b),name="2b_lower");m.addConstr(gap<=par("remaining_distance",b)/par("v_min",b),name="2b_upper")
    for b in BD:
        cur=par("current_stop",b)
        # Eliminating Delta_t_min=max(board,alight) in its only upper-bound use is exact.
        m.addConstr(dep[b,1,cur]>=now,name="2d_now")
        m.addConstr(dep[b,1,cur]>=prev(b,cur)+d["boarding_time"]*board(b,1,cur,P),name="2cd_board")
        m.addConstr(dep[b,1,cur]>=prev(b,cur)+d["alighting_time"]*alight(b,1,cur),name="2cd_alight")
        m.addConstr(dep[b,1,cur]<=prev(b,cur)+d["tau_max"],name="2d_upper")
    for b in B:
        for k in K:
            if k<d["K"]:m.addConstr(alpha[b,k+1]<=alpha[b,k],name="3a");m.addConstr(arr[b,k+1,1]>=dep[b,k,last]+d["turnaround"],name="5b")
            if b in BL or k>1:m.addConstr(alpha[b,k]<=gp.quicksum(x[b,k,p] for p in P),name="3b")
            else:m.addConstr(alpha[b,k]==1,name="3c")
    for p in P:
        m.addConstr(gp.quicksum(x[b,k,p] for b in B for k in K)==1,name="4a")
        for b in B:
            for k in K:m.addConstr(x[b,k,p]<=alpha[b,k],name="4b")
    for p in PU:
        b,k=par("fixed_assignment",p);m.addConstr(x[b,k,p]==1,name="4c");m.addConstr(tp[p]>=now,name="5j")
    for b in BD+BT:
        for p in PN:m.addConstr(x[b,1,p]<=1-sum(coef("beta",p,i) for i in range(1,par("current_stop",b))),name="4d")
    for b in B:
        for k in K:
            start=1 if b in BL or k>1 else par("current_stop",b)
            for i in range(start,last+1):m.addConstr(load[b,k,i]<=par("capacity",b),name="4e")
            m.addConstr(load[b,k,1]==board(b,k,1,P),name="4f")
            for i in range(2,last):m.addConstr(load[b,k,i]-load[b,k,i-1]==board(b,k,i,P)-alight(b,k,i),name="4g")
            m.addConstr(load[b,k,last]==0,name="4h")
            if b in BL or k>1:
                m.addConstr(arr[b,k,1]>=now-M*(1-alpha[b,k]),name="5a_lower")
                m.addConstr(arr[b,k,1]<=d["T_W"]+now+M*(1-alpha[b,k]),name="5a_upper")
            dwell_start=start+1 if b in BD and k==1 else start
            for i in range(dwell_start,last+1):
                m.addConstr(dep[b,k,i]-arr[b,k,i]==dwell[b,k,i],name="5c")
                m.addConstr(dwell[b,k,i]>=d["boarding_time"]*board(b,k,i,PN),name="5d_board")
                m.addConstr(dwell[b,k,i]>=d["alighting_time"]*alight(b,k,i),name="5d_alight")
                m.addConstr(dwell[b,k,i]<=M*(board(b,k,i,PN)+alight(b,k,i)),name="5e")
                m.addConstr(dwell[b,k,i]<=d["tau_max"],name="5f")
            for i in range(start,last):
                gap=arr[b,k,i+1]-dep[b,k,i]
                m.addConstr(gap>=par("distance",i)/par("v_max",b),name="5g_lower");m.addConstr(gap<=par("distance",i)/par("v_min",b),name="5g_upper")
            for i in range(start,last+1):
                for p in PN:
                    relax=M*(2-coef("beta",p,i)-x[b,k,p]);m.addConstr(bp[p]-arr[b,k,i]>=-relax,name="5h_lower");m.addConstr(bp[p]-arr[b,k,i]<=relax,name="5h_upper")
                for p in P:
                    relax=M*(2-coef("gamma",p,i)-x[b,k,p]);m.addConstr(tp[p]-arr[b,k,i]>=-relax,name="5i_lower");m.addConstr(tp[p]-arr[b,k,i]<=relax,name="5i_upper")
    for p in PN:m.addConstr(bp[p]>=par("requested_pickup",p),name="5k_requested_pickup")
    m.setObjective(d["w1"]*gp.quicksum(par("z",p)*(bp[p]-par("requested_pickup",p)) for p in PN)+d["w2"]*gp.quicksum(par("z",p)*(tp[p]-bp[p]) for p in P)+d["w3"]*gp.quicksum(alpha[b,k]*par("trip_cost",b) for b in B for k in K),GRB.MINIMIZE)
    for p in PU:m.addConstr(bp[p]==par("historical_pickup",p),name='historical_pickup')
    for b in BD:m.addConstr(arr[b,1,par('current_stop',b)]==prev(b,par('current_stop',b)),name='current_arrival')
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
    if data.get("shuttle_encoding")=="single_departure_fleet_market":
        from shuttle_market import optimize_shuttle
        _begin_case_budget(min(time_limit,_case_seconds_left()))
        return optimize_shuttle(data,_case_seconds_left,_solver_memory_gb)
    m=build_model(data);m.Params.TimeLimit=time_limit;checked_optimize(m)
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
