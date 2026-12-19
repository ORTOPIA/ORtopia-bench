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
    d=need(data,'model_data');V=need(d,'V');VP=need(d,'V_plus');VM=need(d,'V_minus');V0=need(d,'V_zero');S=VP+VM
    if len(set(VP+VM+V0))!=len(VP+VM+V0) or set(VP+VM+V0)!=set(V):raise MissingInput('Node sets must partition V')
    arcs=need(d,'arcs');A=[a['id'] for a in arcs];info={a['id']:a for a in arcs};pipes=need(d,'pipes');res=need(d,'resistors');B=list(dict.fromkeys(pipes+res))
    pb=need(d,'pressure_bounds');nb=need(d,'nodal_flow_bounds');ab=need(d,'arc_flow_bounds');fs=need(d,'objective_components')
    if len(fs)!=5:raise MissingInput('Exactly five objective expressions are required')
    m=make_model('P213_fixed02');m.Params.NonConvex=2
    p={i:m.addVar(lb=lookup(pb,i)[0],ub=lookup(pb,i)[1],name=f'p[{i}]') for i in V}
    qn={i:m.addVar(lb=lookup(nb,i)[0],ub=lookup(nb,i)[1],name=f'q_node[{i}]') for i in S}
    qa={i:m.addVar(lb=lookup(ab,i)[0],ub=lookup(ab,i)[1],name=f'q_arc[{i}]') for i in A}
    t=m.addVars(B,lb=0,name='t');r=m.addVars(B,lb=-GRB.INFINITY,name='r')
    diff=m.addVars(res,lb=-GRB.INFINITY,name='d');w=m.addVars(res,lb=0,name='w');h=m.addVars(res,lb=-GRB.INFINITY,name='h')
    for i in V:m.addConstr(gp.quicksum(qa[a] for a in A if info[a]['tail']==i)-gp.quicksum(qa[a] for a in A if info[a]['head']==i)==(qn[i] if i in S else 0),name=f'balance_{i}')
    for a in B:m.addGenConstrAbs(t[a],qa[a],name=f'flowabs_{a}');m.addConstr(r[a]==t[a]*qa[a],name=f'flowproduct_{a}')
    for a in pipes:
        i=info[a]['tail'];j=info[a]['head'];m.addConstr(p[j]*p[j]==need(info[a],'c1')*p[i]*p[i]-need(info[a],'c2')*r[a],name=f'pipe_{a}')
    for a in res:
        i=info[a]['tail'];j=info[a]['head'];m.addConstr(diff[a]==p[i]-p[j],name=f'difference_{a}');m.addGenConstrAbs(w[a],diff[a],name=f'pressureabs_{a}');m.addConstr(h[a]==w[a]*diff[a],name=f'pressureproduct_{a}');m.addConstr(p[i]*p[i]-p[j]*p[j]+h[a]==2*need(info[a],'c')*r[a],name=f'resistor_{a}')
    def expr(z):
        if isinstance(z,(int,float)):return z
        if 'var' in z:return lookup({'p':p,'q_node':qn,'q_arc':qa}[z['var']],z['id'])
        op=need(z,'op');args=[expr(v) for v in need(z,'args')]
        if op=='add':return sum(args)
        if op=='sub':return args[0]-args[1]
        if op=='mul':
            v=1
            for q in args:v=v*q
            return v
        if op=='div':return args[0]/args[1]
        if op=='pow':return args[0]**args[1]
        if op=='neg':return -args[0]
        if op in ['sin','cos','tan','exp','log','log2','log10','sqrt','logistic','tanh']:return getattr(gp.nlfunc,op)(args[0])
        if op=='abs':
            v=m.addVar(lb=-GRB.INFINITY);u=m.addVar(lb=0);m.addConstr(v==args[0]);m.addGenConstrAbs(u,v);return u
        raise MissingInput('Unsupported expression operator: '+op+'; extend this expression adapter to the supplied mathematical function; no surrogate formula is used.')
    expressions=[]
    for f in fs:
        v=expr(f)
        if isinstance(v,gp.NLExpr):
            a=m.addVar(lb=-GRB.INFINITY);m.addGenConstrNL(a,v);v=a
        expressions.append(v)
    m.setObjective(sum(expressions),GRB.MINIMIZE)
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
    if 'gas_chain' in data:
        from gas_chain import solve_gas_chain
        return solve_gas_chain(data,time_limit)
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
