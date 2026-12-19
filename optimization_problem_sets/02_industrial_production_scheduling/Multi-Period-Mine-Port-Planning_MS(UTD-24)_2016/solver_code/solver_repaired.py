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
    d=need(data,'model_data');M=need(d,'mines');P=need(d,'ports');L=need(d,'granularities');Q=need(d,'attributes');T=need(d,'T');periods=list(range(1,T+1))
    candidates=need(d,'candidates');products=need(d,'products');f=need(d,'f');g=need(d,'g')
    fields={k:need(d,k) for k in ['TR','beta1','beta2','lambda','capacity','P','production','composition','lower_quality','upper_quality']}
    def a(k,*ix):
        z=fields[k]
        for i in ix:z=lookup(z,i)
        return z
    def C(m):return lookup(candidates,m)
    def N(p,l):return lookup(lookup(products,p),l)
    for t in periods:
        if not 1<=lookup(f,t)<=t or not t<=lookup(g,t)<=T:raise MissingInput('Invalid routing window endpoint')
    W=[(t,tp) for t in periods for tp in periods if tp<=t and (lookup(f,t)<=tp or t<=lookup(g,tp))]
    m=make_model('P215_fixed02');s=m.addVars([(v,j) for v in M for j in C(v)],vtype=GRB.BINARY,name='s')
    keys=[(p,l,n,v,j,t,tp) for p in P for l in L for n in N(p,l) for v in M for j in C(v) for t,tp in W]
    r=m.addVars(keys,lb=0,name='r');quality=[(p,l,n,q,t) for p in P for l in L for n in N(p,l) for q in Q for t in periods]
    zp=m.addVars(quality,lb=-GRB.INFINITY,name='zplus');zm=m.addVars(quality,lb=-GRB.INFINITY,name='zminus');dp=m.addVars(quality,lb=0,name='dplus');dm=m.addVars(quality,lb=0,name='dminus')
    m.setObjective(a('beta1')*a('TR')*gp.quicksum(a('lambda',q)*(dp[p,l,n,q,t]+dm[p,l,n,q,t]) for p,l,n,q,t in quality)-T*a('beta2')*gp.quicksum(s[v,j]*a('P',v,j) for v in M for j in C(v)))
    for v in M:
        m.addConstr(gp.quicksum(s[v,j] for j in C(v))==1,name=f'selection_{v}')
        for j in C(v):
            for l in L:
                for tp in periods:m.addConstr(a('TR')*gp.quicksum(r[p,l,n,v,j,t,tp] for p in P for n in N(p,l) for t in range(tp,lookup(g,tp)+1))==s[v,j]*a('production',v,j,l,tp),name=f'production_{v}_{j}_{l}_{tp}')
    for p in P:
        for t in periods:m.addConstr(a('TR')*gp.quicksum(r[p,l,n,v,j,t,tp] for l in L for n in N(p,l) for v in M for j in C(v) for tp in range(lookup(f,t),t+1))<=a('capacity',p,t),name=f'capacity_{p}_{t}')
    for p,l,n,q,t in quality:
        k=(p,l,n,q,t);qty=gp.quicksum(r[p,l,n,v,j,t,tp] for v in M for j in C(v) for tp in range(lookup(f,t),t+1))
        content=gp.quicksum(r[p,l,n,v,j,t,tp]*a('composition',v,j,l,q,tp) for v in M for j in C(v) for tp in range(lookup(f,t),t+1))
        m.addConstr(zp[k]==content-a('upper_quality',p,l,n,q,t)*qty);m.addConstr(zm[k]==a('lower_quality',p,l,n,q,t)*qty-content)
        m.addGenConstrMax(dp[k],[zp[k]],constant=0,name='positive_upper');m.addGenConstrMax(dm[k],[zm[k]],constant=0,name='positive_lower')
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
    if "mine_population" in data:
        from mine_blend import solve_mine_population
        return solve_mine_population(data,time_limit)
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
