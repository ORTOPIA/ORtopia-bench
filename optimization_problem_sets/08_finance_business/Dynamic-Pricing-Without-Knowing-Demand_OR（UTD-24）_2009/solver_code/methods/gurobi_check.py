"""Gurobi extensive form and a separately assembled fixed-policy evaluation LP."""
import gurobipy as gp
from gurobipy import GRB
from finite_model import PRICES,data


def full(d,seed_policy,time_limit):
    x,B,P,J=data(d);m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1
    m.Params.TimeLimit=time_limit;m.Params.MIPGap=1e-9;m.Params.MIPGapAbs=1e-10
    m.Params.FeasibilityTol=1e-9;m.Params.IntFeasTol=1e-9
    eta=m.addVar(lb=0,ub=1.,name="guaranteed_ratio")
    terms=[gp.LinExpr(),gp.LinExpr()]
    def build(t,k,lik,reach,inc):
        if t==len(B) or not k:return None
        y=m.addVars(3,vtype=GRB.BINARY);m.addConstr(y.sum()==reach)
        node=[]
        for a in range(3):
            chosen=inc is not None and inc[0]==a
            y[a].Start=1 if chosen else 0
            sold=min(B[t],k);q=[P[i][t][a] for i in (0,1)]
            for i in (0,1):
                if a<2:terms[i].addTerms(float(lik[i]*q[i]*PRICES[a]*sold/J[i]),y[a])
            no=build(t+1,k,[lik[i]*(1-q[i]) for i in (0,1)],y[a],inc[1] if chosen else None)
            yes=build(t+1,k-sold,[lik[i]*q[i] for i in (0,1)],y[a],inc[2] if chosen else None) if a<2 else None
            node.append((y[a],no,yes))
        return node
    from fractions import Fraction
    tree=build(0,x,[Fraction(1),Fraction(1)],1,seed_policy)
    for i in (0,1):m.addConstr(eta<=terms[i])
    m.setObjective(eta,GRB.MAXIMIZE);m.optimize()
    if not m.SolCount:raise RuntimeError(f"No feasible policy, Gurobi status {m.Status}")
    def decode(tree):
        if tree is None:return None
        a=next(a for a,(v,_,_) in enumerate(tree) if v.X>0.5)
        _,no,yes=tree[a]
        return [a,decode(no),decode(yes)]
    pi=decode(tree)
    record={"status_code":m.Status,"status":"OPTIMAL" if m.Status==GRB.OPTIMAL else "FEASIBLE",
            "variables":m.NumVars,"structural_rows":m.NumConstrs,"binary":m.NumBinVars,
            "minimax_regret_incumbent":1-m.ObjVal,"minimax_regret_bound":1-m.ObjBound,
            "solver_seconds":m.Runtime,"eta_relative_mip_gap":m.MIPGap,"version":list(gp.gurobi.version())}
    assert (m.NumVars,m.NumConstrs)==(d["size_count"]["variables"],d["size_count"]["structural_rows"])
    m.dispose()
    return pi,record

def fixed_policy(d,pi):
    x,B,P,J=data(d)
    m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1
    def rec(node,t,k):
        if t==len(B) or not k:return [0.,0.]
        a=node[0];sold=min(k,B[t])
        no=rec(node[1],t+1,k)
        yes=rec(node[2],t+1,k-sold) if a<2 else [0.,0.]
        v=m.addVars(2,lb=0)
        for i in (0,1):
            q=float(P[i][t][a])
            m.addConstr(v[i]==(1-q)*no[i]+q*(PRICES[a]*sold/float(J[i])+yes[i]))
        return list(v.values())
    roots=rec(pi,0,x)
    z=m.addVar(lb=0,ub=1)
    for v in roots:m.addConstr(z<=v)
    m.setObjective(z,GRB.MAXIMIZE);m.optimize()
    if m.Status!=GRB.OPTIMAL:raise RuntimeError("Policy LP failed")
    out={"status":"OPTIMAL","model":"policy evaluation only","variables":m.NumVars,"structural_rows":m.NumConstrs,
         "expected_normalized_revenues":[v.X for v in roots],"guaranteed_ratio":m.ObjVal,"solver_seconds":m.Runtime}
    m.dispose();return out
