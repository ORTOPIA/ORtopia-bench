"""Original infinite-horizon reference-price revenue, periodic feasible policies and Bellman upper bounds."""
from fractions import Fraction as F
import numpy as np

PARENT='fcfb1c10cfaf564beb1e07db9a851508fae074e7b18b0a648419d9c2e5437bd4'
METHOD='infinite_reference_price_bellman_bounds'
UNIT=1<<20


def parameters(d):
    return tuple(F(d[k]) for k in ('upper_price','initial_reference','demand_intercept','base_slope','gain_slope','loss_slope','memory','discount'))


def lower(d,cycle,prefix=()):
    """At each cycle phase select the best fixed affine revenue minorant, integrate its infinite tail."""
    U,r,B,A,G,L,alpha,gamma=parameters(d);value=F(0);weight=F(1)
    if not cycle or any(not 0<=j<=UNIT for j in [*cycle,*prefix]):raise ValueError('Infeasible infinite price policy')
    for tick in prefix:
        p=tick*U/UNIT;value+=weight*p*(B-A*p+max(G*(r-p),L*(r-p)))
        r=alpha*r+(1-alpha)*p;weight*=gamma
    prices=[t*U/UNIT for t in cycle];k=len(prices);s=F(0)
    for p in prices:s=alpha*s+(1-alpha)*p
    s/=1-alpha**k;displacement=r-s;g=gamma**k;ar=alpha**k
    for j,p in enumerate(prices):
        pooled_reference=s/(1-g)+alpha**j*displacement/(1-ar*g)
        taste=pooled_reference-p/(1-g)
        value+=weight*gamma**j*p*((B-A*p)/(1-g)+max(G*taste,L*taste))
        s=alpha*s+(1-alpha)*p
    return value


def upper(d,slopes):
    U,r,B,A,G,L,alpha,gamma=parameters(d)
    if not slopes or list(slopes)!=sorted(slopes):raise ValueError('The piecewise-linear potential must be convex')
    n=len(slopes);s=[F(int(x),UNIT) for x in slopes];step=U/n
    knots=[step*i for i in range(n+1)];v=[F(0)]
    for y in s:v.append(v[-1]+step*y)
    planes=[(q,v[i]-knots[i]*q) for i,q in enumerate(s)];peak=None
    for i,state in enumerate(knots):
        for eta in (G,L):
            for h,j in planes:
                lin=B+eta*state+gamma*h*(1-alpha);quad=A+eta;clip=min(U,max(F(0),lin/(2*quad)))
                val=clip*(lin-quad*clip)+gamma*(h*alpha*state+j)-v[i]
                if peak is None or val>peak:peak=val
    w=max(h*r+j for h,j in planes)
    return w+peak/(1-gamma),peak


def iterate(d,slopes,steps=8):
    """Relative value iteration supplies candidate potentials; certificates cover the continuous action set."""
    U,r,B,A,G,L,alpha,gamma=map(float,parameters(d));s=np.array(slopes,float)/UNIT
    n=len(s);dx=U/n;x=np.linspace(0,U,n+1)
    for _ in range(steps):
        y=np.r_[0,np.cumsum(s)*dx];ix=y[:-1]-s*x[:-1];z=np.full(n+1,-np.inf)
        for eta in (G,L):
            q=B+eta*x[:,None]+gamma*(1-alpha)*s[None,:]
            p=np.clip(q/(2*(A+eta)),0,U)
            t=p*(q-(A+eta)*p)+gamma*(alpha*x[:,None]*s[None,:]+ix[None,:])
            z=np.maximum(z,np.max(t,axis=1))
        s=np.maximum.accumulate(np.diff(z)/dx)
    return list(map(int,np.maximum.accumulate(np.rint(s*UNIT)).astype('i8')))


def trajectory(d,slopes,length):
    U,r,B,A,G,L,alpha,gamma=map(float,parameters(d));s=np.array(slopes,float)/UNIT
    n=len(s);x=np.linspace(0,U,n+1);v=np.r_[0,np.cumsum(s)*(U/n)];b=v[:-1]-s*x[:-1]
    path=[]
    for _ in range(length):
        best=None
        for eta in (G,L):
            h=B+eta*r+gamma*(1-alpha)*s;p=np.clip(h/(2*(A+eta)),0,U)
            score=p*(h-(A+eta)*p)+gamma*(s*alpha*r+b);i=score.argmax()
            if best is None or score[i]>best[0]:best=score[i],p[i]
        tick=max(0,min(UNIT,round(best[1]*UNIT/U)));path.append(tick)
        r=alpha*r+(1-alpha)*tick*U/UNIT
    return path
