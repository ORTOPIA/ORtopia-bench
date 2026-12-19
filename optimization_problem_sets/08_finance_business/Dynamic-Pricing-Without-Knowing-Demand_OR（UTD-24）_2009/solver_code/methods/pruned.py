"""Exact incumbent-preserving pruning using weighted-policy opportunity costs and outward rounding."""
from fractions import Fraction as F
from math import inf,nextafter
import numpy as np
from numba import njit
import gurobipy as gp
from gurobipy import GRB
from finite_model import data,PRICES
from policy_dp import up

def down(q):
    v=float(q)
    return nextafter(v,-inf) if F(v)>q else v

@njit
def pruning(N,x,B,pl,ph,nl,nh,wlo,whi,inc):
    H=len(B)
    kids=np.full((N,5),-1,np.int32);tt=np.empty(N,np.int8);kk=np.empty(N,np.int64)
    lo=np.empty((N,2));hi=np.empty((N,2));elo=np.zeros((N,3));ehi=np.zeros((N,3))
    tt[0]=0;kk[0]=x;tail=1
    for h in range(N):
        t=tt[h];k=kk[h];sold=min(k,B[t])
        for a in range(3):
            price=6 if a==0 else 10 if a==1 else 0
            for sig in range(2 if a<2 else 1):
                child=-1
                k1=k-sig*sold
                if k1 and t+1<H:
                    child=tail;tail+=1;kids[h,2*a+sig]=child;tt[child]=t+1;kk[child]=k1
                for i in range(2):
                    l=wlo[a,i] if h==0 else lo[h,i];u=whi[a,i] if h==0 else hi[h,i]
                    if a!=2:
                        l=max(0.,np.nextafter(l*(pl[i,t,a] if sig else nl[i,t,a]),-np.inf))
                        u=np.nextafter(u*(ph[i,t,a] if sig else nh[i,t,a]),np.inf)
                    if child>=0:lo[child,i]=l;hi[child,i]=u
                    if sig==1:
                        elo[h,a]=max(0.,np.nextafter(elo[h,a]+max(0.,np.nextafter(l*(price*sold),-np.inf)),-np.inf))
                        ehi[h,a]=np.nextafter(ehi[h,a]+np.nextafter(u*(price*sold),np.inf),np.inf)
    if tail!=N:raise ValueError("Tree count mismatch")
    vl=np.zeros(N);vh=np.zeros(N)
    for h in range(N-1,-1,-1):
        for a in range(3):
            for sig in range(2 if a<2 else 1):
                ch=kids[h,2*a+sig]
                if ch>=0:
                    elo[h,a]=max(0.,np.nextafter(elo[h,a]+vl[ch],-np.inf))
                    ehi[h,a]=np.nextafter(ehi[h,a]+vh[ch],np.inf)
            vl[h]=max(vl[h],elo[h,a]);vh[h]=max(vh[h],ehi[h,a])
    remaining=np.full(N,-np.inf);keep=np.zeros((N,3),np.bool_)
    for h in range(N):
        if h and remaining[h]<0:continue
        for a in range(3):
            if h==0:
                slack=np.nextafter(ehi[0,a]-inc,np.inf)
            else:
                loss=max(0.,np.nextafter(vl[h]-ehi[h,a],-np.inf))
                slack=np.nextafter(remaining[h]-loss,np.inf)
            if slack<0:continue
            keep[h,a]=True
            for sig in range(2 if a<2 else 1):
                c=kids[h,2*a+sig]
                if c>=0:remaining[c]=slack
    return kids,keep,ehi[0]


def optimize(d,pi,priors,incumbent,timelimit):
    x,B,qs,jd=data(d)
    def arr(upper,signal):
        fn=up if upper else down
        return np.array([[[fn(q if signal else 1-q) for q in row] for row in law] for law in qs])
    loww=[];highw=[]
    for r in priors:
        a=F(r["dual_prior"]);w=[a/jd[0],(1-a)/jd[1]]
        loww.append(list(map(down,w)));highw.append(list(map(up,w)))
    N=d["size_count"]["reachable_nonterminal_histories"]
    kids,keep,rootbound=pruning(N,x,np.array(B,np.int64),arr(False,True),arr(True,True),
                                arr(False,False),arr(True,False),np.array(loww),np.array(highw),down(1-incumbent))
    surviving=int(np.count_nonzero(np.any(keep,axis=1)))
    info={"surviving_histories":surviving,"surviving_actions":int(keep.sum()),"full_histories":N,
          "initial_regret_upper":float(incumbent),"prior_weighted_reward_upper_by_root":rootbound.tolist(),
          "proof":"For each root action the nonnegative Bellman losses telescope to the difference from the prior-weighted best return. Accumulated losses on any selected history path cannot exceed this difference. Only actions that would violate the incumbent under rigorously outward-rounded losses are discarded. Single feasible actions substitute their ancestor reach variable."}
    if surviving>250000:
        info["status"]="NOT_BUILT_SIZE";return pi,info
    m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.SoftMemLimit=2.5;m.Params.TimeLimit=timelimit
    m.Params.MIPGap=1e-8;m.Params.MIPGapAbs=1e-9;m.Params.FeasibilityTol=1e-9;m.Params.IntFeasTol=1e-9
    eta=m.addVar(lb=0,ub=1.);terms=[gp.LinExpr(),gp.LinExpr()];choice={}
    def visit(h,t,k,w,reach,inc):
        actions=np.flatnonzero(keep[h]).tolist()
        if not actions:raise ArithmeticError("Unreachable action mask")
        if len(actions)>1:
            y=m.addVars(actions,vtype=GRB.BINARY);m.addConstr(y.sum()==reach)
            choice[h]=y
        else:y={actions[0]:reach}
        for a in actions:
            chosen=inc is not None and inc[0]==a
            if len(actions)>1:y[a].Start=int(chosen)
            q=[float(qs[i][t][a]) for i in (0,1)]
            sold=min(k,B[t])
            if a<2:
                for i in (0,1):terms[i]+=w[i]*q[i]*PRICES[a]*sold/float(jd[i])*y[a]
            for sig in range(2 if a<2 else 1):
                ch=kids[h,2*a+sig]
                if ch>=0:
                    ww=[w[i]*(q[i] if sig else 1-q[i]) for i in (0,1)]
                    visit(ch,t+1,k-sig*sold,ww,y[a],inc[1+sig] if chosen else None)
    visit(0,0,x,[1.,1.],1,pi)
    for term in terms:m.addConstr(eta<=term)
    m.setObjective(eta,GRB.MAXIMIZE);m.optimize()
    info.update(status={GRB.OPTIMAL:"OPTIMAL",GRB.TIME_LIMIT:"TIME_LIMIT",GRB.MEM_LIMIT:"MEM_LIMIT"}.get(m.Status,str(m.Status)),
                status_code=m.Status,variables=m.NumVars,structural_rows=m.NumConstrs,solver_seconds=m.Runtime,
                best_guarantee_relative_gap=m.MIPGap if m.SolCount and np.isfinite(m.MIPGap) else None,
                maximum_memory_gb=m.MaxMemUsed,
                lower_regret_bound=1-m.ObjBound if abs(m.ObjBound)<2 else None)
    if m.SolCount:
        def extract(h):
            if h<0:return None
            a=next((a for a,v in choice[h].items() if v.X>.5)) if h in choice else int(np.flatnonzero(keep[h])[0])
            return [a,extract(kids[h,2*a]),extract(kids[h,2*a+1]) if a<2 else None]
        pi=extract(0);info["attained_regret"]=1-m.ObjVal
    m.dispose();return pi,info
