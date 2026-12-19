"""Bayesian dynamic programming, outward-rounded risk bounds and exact policy replay."""
from fractions import Fraction as F
from math import inf,nextafter
import numpy as np
from numba import njit
from finite_model import PRICES,data,evaluate


@njit
def rank(t,x,w0,w1,B,P,force):
    if t==len(B) or x==0:
        return 0.,0.,-1
    bs=min(x,B[t]); best=-1.; action=-1; result0=0.; result1=0.
    for a in range(3):
        if force>=0 and force!=a: continue
        q0=P[0,t,a];q1=P[1,t,a]
        n0,n1,_=rank(t+1,x,w0*(1.-q0),w1*(1.-q1),B,P,-1)
        if a<2:
            u0,u1,_=rank(t+1,x-bs,w0*q0,w1*q1,B,P,-1)
            amount=bs*(6. if a==0 else 10.)
            g0=(1.-q0)*n0+q0*(amount+u0)
            g1=(1.-q1)*n1+q1*(amount+u1)
        else:
            g0=n0;g1=n1
        score=w0*g0+w1*g1
        if score>best:
            best=score;action=a;result0=g0;result1=g1
    return result0,result1,action


@njit
def upper(t,x,w0,w1,B,Pupper,Pno,force):
    # Every operand is nonnegative. Round each product and sum toward +infinity.
    if t==len(B) or x==0: return 0.
    best=0.;bs=min(x,B[t])
    for a in range(3):
        if force>=0 and a!=force: continue
        if a==2:
            value=upper(t+1,x,w0,w1,B,Pupper,Pno,-1)
        else:
            u0=np.nextafter(w0*Pupper[0,t,a],np.inf);u1=np.nextafter(w1*Pupper[1,t,a],np.inf)
            v0=np.nextafter(w0*Pno[0,t,a],np.inf);v1=np.nextafter(w1*Pno[1,t,a],np.inf)
            earn=np.nextafter(np.nextafter(u0+u1,np.inf)*(bs*(6 if a==0 else 10)),np.inf)
            yes=upper(t+1,x-bs,u0,u1,B,Pupper,Pno,-1)
            no=upper(t+1,x,v0,v1,B,Pupper,Pno,-1)
            value=np.nextafter(np.nextafter(earn+yes,np.inf)+no,np.inf)
        best=max(value,best)
    return best


def up(f):
    x=float(f)
    return nextafter(x,inf) if F(x)<f else x


def solve_dual(d,rounds=12):
    x,B,Q,J=data(d);B=np.array(B,dtype=np.int64);P=np.array(Q,dtype=float)
    Py=np.array([[[up(q) for q in row] for row in qs] for qs in Q])
    Pn=np.array([[[up(1-q) for q in row] for row in qs] for qs in Q])
    def tree(t,k,w,v,force=-1):
        if t==len(B) or k==0:return None
        _,_,a=rank(t,k,w,v,B,P,force)
        q0,q1=P[:,t,a]
        no=tree(t+1,k,w*(1-q0),v*(1-q1))
        yes=tree(t+1,k-min(k,int(B[t])),w*q0,v*q1) if a<2 else None
        return [a,no,yes]
    candidates=[]; certs=[]
    for root in range(3):
        left,right=F(0),F(1);tried={}
        def trial(alpha):
            if alpha not in tried:
                v0,v1,_=rank(0,x,float(alpha/J[0]),float((1-alpha)/J[1]),B,P,root)
                r0=v0/float(J[0]);r1=v1/float(J[1]);mix=float(alpha)*r0+(1-float(alpha))*r1
                tried[alpha]=(mix,min(r0,r1),r0-r1)
            return tried[alpha]
        trial(left);trial(right)
        if tried[left][2]<0 and tried[right][2]>0:
            for _ in range(rounds):
                mid=(left+right)/2
                if trial(mid)[2]>0:right=mid
                else:left=mid
        prior=min(tried,key=lambda a:tried[a][0])
        ceiling=upper(0,x,up(prior/J[0]),up((1-prior)/J[1]),B,Py,Pn,root)
        certs.append({"root_action":root,"dual_prior":str(prior),"upper_guaranteed_revenue_ratio":ceiling})
        best=max(tried,key=lambda a:tried[a][1])
        pi=tree(0,x,float(best/J[0]),float((1-best)/J[1]),root)
        revenue,ratios=evaluate(pi,d)
        candidates.append((min(ratios),pi,ratios))
    guaranteed,pi,ratios=max(candidates,key=lambda z:z[0])
    regret_hi=1-guaranteed
    regret_lo=max(F(0),1-F(max(c["upper_guaranteed_revenue_ratio"] for c in certs)))
    if regret_lo>regret_hi: raise ArithmeticError("Risk bound exceeds feasible-policy regret")
    return pi,ratios,regret_lo,regret_hi,certs
