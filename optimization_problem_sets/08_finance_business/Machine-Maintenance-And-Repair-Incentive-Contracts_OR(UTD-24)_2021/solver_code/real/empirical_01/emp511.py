"""Continuous full-effort contract: renewal contract and an independently
separated global set of concave supersolution inequalities."""
import numpy as np
import math,time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from solve import store

def contract(u,d,r,R,cu,cd,b,h,salvage,N=3200):
    # Up promises b+x, down promises x. Jump sizes -b, +h implement IC.
    # At a jump the post-jump amount is split into a rounded-down next
    # promise and immediate nonnegative cash. At the up cap pay its
    # positive drift continuously. At down zero terminate. The two
    # no-event ODEs are w'=rw+ub and w'=rw-dh, respectively.
    top=d*h/r
    x=np.linspace(0,top,N+1)
    U=b+x
    assert h>b
    repair=np.minimum(N,np.searchsorted(U,x+h,side='right')-1)
    assert min(repair)>=0
    du=((U[:-1]+u*b/r)/(U[1:]+u*b/r))**((r+u)/r)
    dd=((top-x[1:])/(top-x[:-1]))**((r+d)/r)
    # At down top wait at zero drift for repair.
    down=np.full(N+1,salvage[1])
    for _ in range(75):
        a=(R-cu+u*down)/(r+u)
        up=a.copy()
        for i in range(N-1,-1,-1):
            up[i]+=du[i]*(up[i+1]-a[i])
        k=(-cd+d*up[repair])/(r+d)
        y=np.empty_like(x);y[0]=salvage[1]
        for i in range(1,N):
            y[i]=k[i-1]+dd[i-1]*(y[i-1]-k[i-1])
        y[-1]=k[-1]
        err=float(max(abs(y-down)))
        down=y
        if err<1.e-9:break
    # A back-and-forth cycle is discounted by at most this factor.
    rho=u*d/((r+u)*(r+d))
    idx=int((up-U).argmax())
    return float(up[idx]-U[idx]-err/(1-rho)-1.e-6),dict(start=float(U[idx]),
        top_down=top,up_shift=b,repair_jump=h,steps=N,iteration_error=err,
        rule='pay event excess over the lower adjacent-knot promise, reflect up at cap, terminate at down zero')

def envelope(u,d,r,R,cu,cd,b,h,base,end):
    # C_j(x) bounds total surplus. For each active affine segment
    # a+s*x require (r+m)a >= net + m sup_y (C_other(y)-s*y).
    # IC restricts y<=x-b (up), y>=x+h (down). Concavity covers
    # termination lotteries; monotonicity covers immediate transfers.
    # Endpoint separation over all knots is exact for these piecewise
    # linear functions. The constant tail covers unbounded promises.
    T=490.;N=490;step=T/N
    grid=np.linspace(0,T,N+1)
    cols=2*(N+1)+1
    row=[];col=[];val=[];rhs=[]
    idx=lambda j,i:j*(N+1)+i
    def add(coords,bound):
        for k,a in coords:row.append(len(rhs));col.append(k);val.append(a)
        rhs.append(bound)
    rows=[]
    for j,(m,net) in enumerate(((u,R-cu),(d,-cd))):
        for i,t in enumerate(grid):
            k=idx(j,i)
            if i<N:add([(k,1),(k+1,-1)],0.)
            if 0<i<N:add([(k-1,1),(k,-2),(k+1,1)],0.)
            if j==0:add([(k,1),(cols-1,-1)],t)
            if j==0 and i<N and grid[i+1]<b:continue
            if j==0:lim=T if i==N else grid[i+1]-b
            else:lim=t+h
            rows.append((j,i,m,net,float(lim)))
    present=set()
    def constraint(j,i,m,net,y):
        ident=(j,i,y)
        if ident in present:return 0
        present.add(ident)
        k=idx(j,i)
        lo=min(N-1,int(y/step));a=min(1.,y/step-lo)
        z=((r+m)*grid[i]-m*y)/step if i<N else 0.
        # Scale by 1/r to keep the residual in value units.
        add([(k,(-r-m-z)/r),(k+int(i<N),z/r),
             (idx(1-j,lo),m*(1-a)/r),(idx(1-j,lo+1),m*a/r)],-net/r)
        return 1
    for j,i,m,net,lim in rows:
        constraint(j,i,m,net,lim)
        constraint(j,i,m,net,0. if j==0 else max(T,lim))
    best=np.inf
    for iteration in range(60):
        mat=coo_matrix((val,(row,col)),shape=(len(rhs),cols)).tocsr()
        lp=linprog([0.]*(cols-1)+[1.],A_ub=mat,b_ub=rhs,
            bounds=[(base[0],None)]*(N+1)+[(base[1],None)]*(N+1)+[(base[0],None)],
            method='highs',options={'time_limit':max(2.,min(30.,end-time.monotonic()-6))})
        if not lp.success:
            if not np.isfinite(best):raise ValueError(lp.message)
            break
        V=lp.x[:-1].reshape(2,N+1).copy()
        S=np.minimum.accumulate(np.maximum(0.,np.diff(V,axis=1)),axis=1)/step
        V[:,1:]=V[:,0,None]+step*np.cumsum(S,axis=1)
        added=0
        pad=max(0.,base[0]-V[0,0],base[1]-V[1,0])
        for j,i,m,net,lim in rows:
            s=S[j,i] if i<N else 0.
            choices=V[1-j]-s*grid
            peak=grid[int(choices.argmax())]
            y=min(peak,lim) if j==0 else max(peak,lim)
            # When y>T the opposite envelope is constant.
            violation=(net+m*(np.interp(y,grid,V[1-j])-s*y)-(r+m)*(V[j,i]-s*grid[i]))/r
            pad=max(pad,violation)
            if violation>1.e-6:added+=constraint(j,i,m,net,float(y))
        ub=float(max(V[0]-grid)+pad+1.e-4)
        if ub<best:
            best=ub
            store('surplus.json',dict(values=V.tolist(),step=step,vertical_lift=float(pad+1.e-4),
                                      separated_rows=len(present)))
        if not added or time.monotonic()>end-5:break
    return best

def go(c,fn,end):
    r,R,cu,cd=[c[k]for k in ('r','R','c_up','c_down')]
    u,d,v,e=[c[k] for k in ('up_to_down_effort','down_to_up_effort','up_to_down_shirk','down_to_up_shirk')]
    b=cu/(v-u);h=cd/(d-e)
    base=R/r*np.array([r+e,e])/(r+v+e)
    lo,rule=contract(u,d,r,R,cu,cd,b,h,base)
    store('renewal_contract.json',rule)
    hi=envelope(u,d,r,R,cu,cd,b,h,base,end)
    assert lo<=hi
    return dict(lower_bound=lo,upper_bound=hi,method='full-effort promise renewal with reflected cap; all-jump concave envelope separation')

