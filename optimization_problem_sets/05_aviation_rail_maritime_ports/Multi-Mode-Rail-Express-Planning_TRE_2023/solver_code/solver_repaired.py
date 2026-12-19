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
    if 'model_data' not in data:raise MissingInput('需要明确02参数M,l_kr,c1,c6,t5,N/O/D/I、全K与K_y^1/2/3；输入为3场景且装卸费和等待费按模式/货类变化，与02单一c1/c6不一致，预留车厢的按车厢公里费也不能直接当按吨公里c2。s1/s2/s3均缺同样映射。')
    d=data['model_data'];Y=need(d,'Y');K=need(d,'K');R=need(d,'R');N=need(d,'N');O=need(d,'O');D=need(d,'D');I=need(d,'I')
    k1=need(d,'K1');k2=need(d,'K2');k3=need(d,'K3');M=need(d,'M')
    fields={f:need(d,f) for f in ['p','q','a','u1','u2','u3','u4','w','l','c1','c2','c3','c4','c5','c6','d1','d2','t1','t2','t3','t4','t5','t6','t7']}
    def a(f,*ix):
        z=fields[f]
        for i in ix:z=lookup(z,i)
        return z
    def K1(y):return lookup(k1,y)
    def K2(y):return lookup(k2,y)
    def K3(y):return lookup(k3,y)
    def join(*sets):return list(dict.fromkeys(v for s in sets for v in s))
    U=join(N,O);W=join(N,D);OD=join(O,D);KK2=join(*(K2(y) for y in Y));KK3=join(*(K3(y) for y in Y))
    m=make_model('P353_fixed02');m.Params.NonConvex=2
    alpha=m.addVars(Y,K,R,lb=0,name='alpha');delta=m.addVars(Y,K,R,vtype=GRB.BINARY,name='delta')
    beta=m.addVars(KK2,lb=1,ub=3,vtype=GRB.INTEGER,name='beta');gamma=m.addVars(KK3,vtype=GRB.BINARY,name='gamma');theta=m.addVars(KK3,lb=0,name='theta')
    keys=[(y,k,r,i) for y in Y for k in K3(y) for r in R for i in I]
    zeta=m.addVars(keys,vtype=GRB.BINARY,name='zeta');order=m.addVars(keys,lb=1,vtype=GRB.INTEGER,name='iota')
    eta=m.addVars([(y,k,r,i,j) for y in Y for k in K3(y) for r in R for i in I for j in I],vtype=GRB.BINARY,name='eta')
    obj=gp.quicksum((a('p',r)-2*a('c1'))*alpha[y,k,r] for y in Y for k in K for r in R)
    obj-=gp.quicksum(a('c2',k)*a('d1',k)*alpha[y,k,r] for y in Y for k in K2(y) for r in R)
    obj-=gp.quicksum(a('c3')*beta[k] for y in Y for k in K2(y))
    obj-=gp.quicksum(a('c2',k)*a('d2',i,j)*alpha[y,k,r]*eta[y,k,r,i,j] for y in Y for k in K3(y) for r in R for i in U for j in W)
    obj-=gp.quicksum(a('c4',k)*gamma[k] for y in Y for k in K3(y))
    obj-=gp.quicksum(a('c5',r)*(a('q',y,r)-gp.quicksum(alpha[y,k,r] for k in K)) for y in Y for r in R)
    obj-=gp.quicksum(a('c6')*delta[y,k,r]*(a('t2',k)-a('t1',r)) for y in Y for k in join(K1(y),K2(y)) for r in R)
    obj-=gp.quicksum(a('c6')*delta[y,k,r]*(theta[k]-a('t1',r)) for y in Y for k in K3(y) for r in R)
    m.setObjective(obj,GRB.MAXIMIZE)
    for y in Y:
        for r in R:m.addConstr(gp.quicksum(alpha[y,k,r] for k in K)<=a('q',y,r),name=f'row2_{y}_{r}')
        for k in K:
            for r in R:m.addConstr(alpha[y,k,r]<=M*delta[y,k,r],name=f'row3_{y}_{k}_{r}')
        for k in join(K1(y),K3(y)):m.addConstr(gp.quicksum(alpha[y,k,r] for r in R)<=a('u2',k),name=f'row5_{y}_{k}')
        for k in join(K1(y),K2(y)):
            for i in OD:m.addConstr(gp.quicksum(a('a',y,i)*alpha[y,k,r] for r in R)<=a('t3',k,i)*a('w',i),name=f'row6_{y}_{k}_{i}')
            for r in R:
                m.addConstr(delta[y,k,r]*(a('t1',r)-a('t2',k))<=0,name=f'row7_{y}_{k}_{r}')
                m.addConstr((a('t2',k)+a('t4',k)+2*a('t5')*alpha[y,k,r])*a('l',k,r)<=a('t7',r),name=f'row8_{y}_{k}_{r}')
        for k in K2(y):
            m.addConstr(gp.quicksum(alpha[y,k,r] for r in R)<=a('u3')*beta[k],name=f'row11_{y}_{k}')
            for r in R:m.addConstr(delta[y,k,r]<=beta[k],name=f'row9_{y}_{k}_{r}')
        for k in K3(y):
            for r in R:
                m.addConstr(delta[y,k,r]<=gamma[k],name=f'row12_{y}_{k}_{r}')
                m.addConstr(delta[y,k,r]*(a('t1',r)-theta[k])<=0,name=f'row13_{y}_{k}_{r}')
                for i in O:m.addConstr(gp.quicksum(eta[y,k,r,i,j] for j in N)==a('a',y,i),name=f'row14_{y}_{k}_{r}_{i}')
                for j in D:m.addConstr(gp.quicksum(eta[y,k,r,i,j] for i in N)==a('a',y,j),name=f'row15_{y}_{k}_{r}_{j}')
                for i in N:
                    m.addConstr(gp.quicksum(eta[y,k,r,j,i] for j in U)==zeta[y,k,r,i],name=f'row16_{y}_{k}_{r}_{i}')
                    m.addConstr(gp.quicksum(eta[y,k,r,i,j] for j in W)==zeta[y,k,r,i],name=f'row17_{y}_{k}_{r}_{i}')
                    for j in N:m.addConstr(order[y,k,r,i]-M*(1-eta[y,k,r,i,j])+1<=order[y,k,r,j],name=f'row18_{y}_{k}_{r}_{i}_{j}')
                m.addConstr(theta[k]+gp.quicksum(a('t6',i,j)*eta[y,k,r,i,j] for i in U for j in W)+2*a('t5')*alpha[y,k,r]<=a('t7',r),name=f'row19_{y}_{k}_{r}')
    for i in OD:m.addConstr(gp.quicksum(a('a',y,i)*alpha[y,k,r] for y in Y for k in K for r in R)<=a('u1',i),name=f'row4_{i}')
    for i in I:
        for j in I:m.addConstr(gp.quicksum(alpha[y,k,r]*eta[y,k,r,i,j] for y in Y for k in K3(y) for r in R)<=a('u4',i,j),name=f'row20_{i}_{j}')
    for y in Y:
        eligible=set(K1(y)+K2(y)+K3(y))
        for k in K:
            for r in R:
                if k not in eligible:
                    m.addConstr(alpha[y,k,r]==0,name='OD_eligibility');m.addConstr(delta[y,k,r]==0)
                elif k in K1(y)+K2(y) and not a('l',k,r):
                    m.addConstr(alpha[y,k,r]==0,name='deadline_eligibility');m.addConstr(delta[y,k,r]==0)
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
    if data.get("cargo_encoding")=="two_tonne_rail_classes":
        from rail_market import optimize_rail
        _begin_case_budget(min(time_limit,_case_seconds_left()))
        return optimize_rail(data,_case_seconds_left,_solver_memory_gb)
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
