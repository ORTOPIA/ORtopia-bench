"""Stream an extensive form into in-memory CSC arrays. No matrix file is written."""
from time import perf_counter
import numpy as np
import math
from numba import njit
import gurobipy as gp
from gurobipy import GRB
from finite_model import data


@njit
def matrix(n,x,B,P,J):
    H=len(B);rows=np.empty(8*n+1,np.int32);val=np.empty(8*n+1)
    ptr=np.empty(3*n+2,np.int32);children=np.full((n,5),-1,np.int32)
    t=np.empty(n,np.int8);stock=np.empty(n,np.int64);prob=np.empty((n,2))
    t[0]=0;stock[0]=x;prob[0,0]=prob[0,1]=1.;tail=1;at=0
    for h in range(n):
        stage=t[h];k=stock[h]; sold=min(k,B[stage])
        for a in range(3):
            ptr[3*h+a]=at;rows[at]=h;val[at]=1;at+=1
            if stage+1<H:
                for signal in range(2 if a<2 else 1):
                    next_stock=k-sold if signal else k
                    if not next_stock:continue
                    child=tail;tail+=1
                    children[h,2*a+signal]=child
                    t[child]=stage+1;stock[child]=next_stock
                    for i in range(2):
                        q=P[i,stage,a];prob[child,i]=prob[h,i]*(q if signal else 1-q)
                    rows[at]=child;val[at]=-1.;at+=1
            if a<2:
                price=6 if a==0 else 10
                for i in range(2):
                    rows[at]=n+i;val[at]=-prob[h,i]*P[i,stage,a]*price*sold/J[i];at+=1
    ptr[3*n]=at
    for i in range(2):
        rows[at]=n+i;val[at]=1;at+=1
    ptr[3*n+1]=at
    if tail!=n or at!=len(rows):raise ValueError("Incorrect independently counted tree size")
    return children,val,rows,ptr


def sparse_full(d,pi,time_limit,mem_gb=2.5):
    start=perf_counter()
    x,B,Q,J=data(d);n=d["size_count"]["reachable_nonterminal_histories"]
    kids,v,ind,ptr=matrix(n,x,np.array(B,np.int64),np.array(Q,float),np.array(J,float))
    env=gp.Env(empty=True);env.setParam("OutputFlag",0);env.setParam("Threads",1);env.start()
    N=3*n+1; obj=np.zeros(N);obj[-1]=1
    vt=np.full(N,"B",dtype="S1");vt[-1]="C"
    se=np.full(n+2,"=",dtype="S1");se[-2:]="<"
    rhs=np.zeros(n+2);rhs[0]=1
    m=gp.loadModel(env=env,numvars=N,numconstrs=n+2,modelsense=GRB.MAXIMIZE,
                   obj=obj,vtype=vt,ub=np.ones(N),sense=se,rhs=rhs,constr_csc=(v,ind,ptr),name="complete_pricing_tree")
    del v,ind,ptr,obj,vt,se,rhs
    m.Params.Threads=1;m.Params.TimeLimit=time_limit;m.Params.SoftMemLimit=mem_gb
    m.Params.MIPGap=1e-8;m.Params.MIPGapAbs=1e-9;m.Params.IntFeasTol=1e-9;m.Params.FeasibilityTol=1e-9
    # A feasible pure strategy visits at most 2^H histories. Set its warm start
    # sparsely using a compact file, even in a model with millions of variables.
    from tempfile import TemporaryDirectory
    from pathlib import Path
    def starts(h,p):
        if p is None:return
        a=p[0];yield 3*h+a
        for observation in range(1+(a<2)):
            if p[1+observation] is not None:yield from starts(kids[h,2*a+observation],p[1+observation])
    with TemporaryDirectory() as temp:
        f=Path(temp)/"policy.mst";f.write_text("# feasible policy\n"+"".join(f"C{i} 1\n" for i in starts(0,pi)),encoding="ascii")
        m.read(str(f))
    build_time=perf_counter()-start;m.optimize()
    stat={GRB.OPTIMAL:"OPTIMAL",GRB.TIME_LIMIT:"TIME_LIMIT",GRB.MEM_LIMIT:"MEM_LIMIT"}.get(m.Status,str(m.Status))
    result={"status":stat,"status_code":m.Status,"variables":m.NumVars,"structural_rows":m.NumConstrs,
            "binary":m.NumBinVars,"nonzeros":m.NumNZs,"solver_seconds":m.Runtime,"build_seconds":build_time,
            "solutions":m.SolCount,"minimax_regret_bound":1-m.ObjBound if abs(m.ObjBound)<2 else None,
            "soft_memory_limit_gb":mem_gb,"version":list(gp.gurobi.version()),"max_memory_gb":m.MaxMemUsed}
    if m.SolCount:
        result.update(minimax_regret_incumbent=1-m.ObjVal,eta_relative_mip_gap=m.MIPGap if math.isfinite(m.MIPGap) else None)
        sol=m.getAttr("X")
        def extract(h):
            if h<0:return None
            a=next(a for a in range(3) if sol[3*h+a]>0.5)
            return [a,extract(kids[h,2*a]),extract(kids[h,2*a+1]) if a<2 else None]
        pi=extract(0)
    m.dispose();env.dispose()
    return pi,result
