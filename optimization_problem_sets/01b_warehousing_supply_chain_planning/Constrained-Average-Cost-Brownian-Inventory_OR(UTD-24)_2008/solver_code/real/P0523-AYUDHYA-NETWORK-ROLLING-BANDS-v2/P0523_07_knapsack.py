"""Positive stationary-density order plus outward-padded box bounds."""
from common import *
from numba import njit
import numpy as np
d=read(CASE/'public/instance.json')
rows=d['reviews']
n=len(rows)
mu=np.array([A/120e8 for b,t,A,B in rows])
var=np.array([(B-A*A/120)/119e16 for b,t,A,B in rows])
beta=2*mu/var
keys={t:i for i,t in enumerate(d['pool'])}
day=np.array([keys[t]for b,t,A,B in rows])
pool=np.array(list(d['pool'].values()))/1000
cap=np.array([d['caps'][b]for b,t,A,B in rows],dtype=np.int64)
prev=np.array([i for i in range(1,n)if rows[i][0]==rows[i-1][0]])
x=np.array(incumbent()['decisions']).reshape(n,3)/1000
x[:,2]-=x[:,1]
@njit
def ls(x):
    if abs(x)<.01:
        a=x*x
        return a*(1/6+a*(-1/180+a*(1/2835-a/37800)))
    return math.log(math.sinh(x)/x)
@njit
def zeta(b,q,Q,s):
    return b*(Q+(s-q)/2)+ls(b*q/2)-ls(b*s/2)
@njit
def base(a,b,q,Q,s):
    w=zeta(b,q,Q,s)
    I=Q+s/2-1/b+(Q+(s-q)/2)/math.expm1(w)
    m=a/math.expm1(w)
    up=-a/math.expm1(-w)
    return I*(3000/73)+m*1168/q+up*(1168/s+300)

@njit
def polish(X,indices,prev,nxt,cap,mu,beta,res,step):
    m=len(indices)
    room=res
    for j in indices:room-=X[j,1]+X[j,2]
    span=5
    opts=2*span+1
    diffs=np.array([-2*step,-step,0,step,2*step],np.int64)
    W=2*step*m
    prevval=np.full(2*W+1,1.e30)
    prevval[W]=0.
    chosen=np.zeros((m,2*W+1,3),np.int64)
    for k,i in enumerate(indices):
        lo=np.array([1,1,1],np.int64)
        hi=np.array([cap[i,0],cap[i,2],cap[i,1]],np.int64)
        bnd=np.array([200,500,400],np.int64)
        for h in (prev[i],nxt[i]):
            if h>=0:
                lo=np.maximum(lo,X[h]-bnd)
                hi=np.minimum(hi,X[h]+bnd)
        nxtval=np.full(2*W+1,1.e30)
        for ds in diffs:
            best=1.e30
            q0=0;g0=0;s0=0
            S=X[i,1]+X[i,2]+ds
            if S>cap[i,2]:continue
            for dz in diffs:
                g=X[i,1]+dz
                s=S-g
                if not (lo[1]<=g<=hi[1] and lo[2]<=s<=hi[2]):continue
                for dq in diffs:
                    q=X[i,0]+dq
                    if q>g or q<lo[0] or q>hi[0]:continue
                    cost=base(mu[i],beta[i],q*.001,g*.001,s*.001)
                    for h in (prev[i],nxt[i]):
                        if h>=0:cost+=.0001*((q-X[h,0])**2+(g-X[h,1])**2+(s-X[h,2])**2)
                    if cost<best:best=cost;q0=q;g0=g;s0=s
            if best>1.e20:continue
            for w in range(0,2*W+1,step):
                u=w+ds
                if 0<=u<=2*W and prevval[w]+best<nxtval[u]:
                    nxtval[u]=prevval[w]+best
                    chosen[k,u,0]=q0;chosen[k,u,1]=g0;chosen[k,u,2]=s0
        prevval=nxtval
    t=np.argmin(prevval[:W+room+1])
    if prevval[t]>1.e20:raise RuntimeError('missing old point')
    moved=0
    for k in range(m-1,-1,-1):
        i=indices[k]
        q,g,s=chosen[k,t]
        t-=(g+s-X[i,1]-X[i,2])
        if q!=X[i,0]or g!=X[i,1]or s!=X[i,2]:moved+=1
        X[i,0]=q;X[i,1]=g;X[i,2]=s
    return moved
p=incumbent()
X=np.array(p['decisions'],dtype=np.int64).reshape(n,3)
X[:,2]-=X[:,1]
P=np.full(n,-1,dtype=np.int64)
N=np.full(n,-1,dtype=np.int64)
P[prev]=prev-1;N[prev-1]=prev
indices=[np.flatnonzero(day==j)for j in range(len(pool))]
for step in (16,8,4,2,1):
    for turn in range(6):
        if remaining()<30:sys.exit()
        total=0
        for t in (range(len(pool))if turn%2==0 else reversed(range(len(pool)))):
            total+=polish(X,indices[t],P,N,cap,mu,beta,int(round(pool[t]*1000)),step)
        if total==0:break
    print(step,turn,total)
z=X.copy();z[:,2]+=z[:,1]
p['decisions']=z.ravel().tolist()
submit(p,'Exact daily joint integer neighborhood knapsack reallocation, 16-to-1 thousand THB')
