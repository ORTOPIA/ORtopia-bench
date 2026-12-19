"""Original inner maximization with native binary indicators and exact outer cost."""
import itertools, math
from fractions import Fraction as Q
import gurobipy as gp
from gurobipy import GRB
def model_for(data,X,env,seconds):
    m=gp.Model("independent_original_9_indicator",env=env)
    m.Params.Threads=2
    m.Params.TimeLimit=seconds
    m.Params.MIPGap=0
    m.Params.MIPGapAbs=0
    m.Params.FeasibilityTol=1e-9
    m.Params.IntFeasTol=1e-9
    m.Params.OptimalityTol=1e-9
    ns=data["sets"]["sites"]; n=len(ns);r=len(data["sets"]["items"]);ell=len(data["sets"]["levels"]);arcs=data["sets"]["arcs"]
    su=data["support"];c=data["cost"];cap=data["capacity"]
    def x(f,*i):
        return X[f+"["+",".join(map(str,i))+"]"]
    def bit():
        return m.addVar(vtype=GRB.BINARY)
    def and_(a,b):
        t=bit();m.addGenConstrAnd(t,[a,b]);return t
    def gate(a,y):
        z=m.addVar(lb=min(0.,y.LB),ub=max(0.,y.UB))
        m.addGenConstrIndicator(a,True,z==y);m.addGenConstrIndicator(a,False,z==0)
        return z
    q={(i,l):bit() for i,l in itertools.product(range(n),range(ell))}
    beta={};G={};psi={};eta={}
    for t,i in itertools.product(range(r),range(n)):
        beta[t,i]=m.addVar(lb=-c["holding"][t],ub=c["shortage"][t])
        G[t,i]=m.addVar(lb=data["derived"]["Gamma_lower"][t][i],ub=0.)
        m.addConstr(beta[t,i]+G[t,i]<=c["procurement"][t])
    for e,(u,w) in enumerate(arcs):
        i,j=ns.index(u),ns.index(w)
        exact=min([Q(0)]+[(Q(c["transport"][t][e])-Q(c["holding"][t])-Q(c["shortage"][t]))/Q(cap["arc_per_unit"][t]) for t in range(r) if cap["arc_per_unit"][t]>0])
        bound=float(exact)
        if Q(bound)>exact:bound=math.nextafter(bound,-math.inf)
        psi[e]=m.addVar(lb=bound,ub=0)
        eta[e]=m.addVar(lb=bound,ub=0)
        for t in range(r):
            m.addConstr(-beta[t,i]+beta[t,j]+cap["arc_per_unit"][t]*(psi[e]+eta[e])<=c["transport"][t][e])
    m.update()
    H=gp.LinExpr()
    for i in range(n):
        H-=gp.quicksum(x("z",t,i)*beta[t,i] for t in range(r))
        for l in range(ell):
            active=q[i,l];selectrho=bit();bothrho=and_(active,selectrho)
            lo,hi=(su["rho"][s][i][l] for s in ("lower","upper"))
            H-=x("gamma",i,l)*(lo+(hi-lo)*selectrho)+x("lambda",i,l)*active
            for t in range(r):
                b=beta[t,i]
                qb=gate(active,b)
                H+=x("z",t,i)*((1-lo)*qb-(hi-lo)*gate(bothrho,b))
                for family,dual,outer in (("d",b,"alpha"),("M",G[t,i],"phi")):
                    select=bit();qb2=qb if family=="d" else gate(active,dual)
                    a,upper=(su[family][s][t][i][l] for s in ("lower","upper"))
                    H+=a*qb2+(upper-a)*gate(and_(active,select),dual)
                    H-=x(outer,t,i,l)*(a+(upper-a)*select)
    for e,(u,w) in enumerate(arcs):
        i,j=ns.index(u),ns.index(w);nom=cap["nominal"][e]
        H+=nom*(psi[e]+eta[e])
        for l in range(ell):
            sel=bit()
            lo,hi=(su["V"][s][e][l] for s in ("lower","upper"))
            H-=x("tau",e,l)*(lo+(hi-lo)*sel)
            for node,dual in ((i,psi[e]),(j,eta[e])):
                H+=(lo-nom)*gate(q[node,l],dual)+(hi-lo)*gate(and_(q[node,l],sel),dual)
    m.setObjective(H,GRB.MAXIMIZE)
    return m

def original_outer(data,X):
    s=data["sets"];c=data["cost"];cap=data["capacity"];mu=data["mean"]
    n,r,ell,h=map(len,(s["sites"],s["items"],s["levels"],s["arcs"]))
    def val(f,*i):
        return Q(X[f+"["+",".join(map(str,i))+"]"])
    obj=Q(X["delta"])
    for i,site in enumerate(s["sites"]):
        idx=s["nodes"].index(site)
        o=val("o",i);assert o in (0,1)
        stock=[val("z",t,i) for t in range(r)]
        assert all(z>=0 for z in stock)
        assert sum(Q(cap["storage_per_unit"][t])*stock[t] for t in range(r))<=Q(cap["storage"][idx])*o
        obj+=Q(c["open"][idx])*o+sum(Q(c["acquisition"][t])*stock[t] for t in range(r))
    for family,mean,shape in (("alpha","d",(r,n,ell)),("phi","M",(r,n,ell)),("gamma","rho",(n,ell)),("lambda","q",(n,ell)),("tau","V",(h,ell))):
        for index in itertools.product(*(range(a) for a in shape)):
            coeff=mu[mean]
            for j in index:coeff=coeff[j]
            obj+=Q(coeff)*val(family,*index)
    assert len(X)==n+r*n+2*r*n*ell+2*n*ell+h*ell+1
    return obj

def epigraph_bound(data,x):
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with model_for(data,x,env,180) as inner:
            inner.optimize()
            return float(inner.ObjBound) if inner.Status==GRB.OPTIMAL else None
