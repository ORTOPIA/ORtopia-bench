"""Continuous matching control (33)-(37). D=1, the volume-scaled
rank-specific conditional mean, and the instance linear interpolation.
No extrapolation past count 24 is needed for the upper, and even
arbitrary nonnegative distances and probabilities in [0,1] are covered
by the lower bound outside that range.

Write x for demand count, A for arrival count rate, L for the common
minimum pooling interval, y=1/volume, d=distance/volume. Then
    x'=A-x*p/tau
    g=x*p*d/tau + A*y*tau/2 + x*y*(1-p).
For any weights w_i>0 with sum A*w=sum A*y/2 the waiting term may be
replaced by A*(y*L/2+w*(tau-L)), since tau is common. For each zone
use a continuous piecewise linear storage F with chosen cell slopes b:
    g/A + b*x'/A >= y*L/2 + b + x*y*(1-p)/A
                        + f(x*p*(d-b)/A)
where f(u)=min_{tau>=L} u/tau+w*(tau-L) is increasing concave.
The right side is enclosed for every count cell and radius interval.
Sum, integrate, telescope. Count x>=m(t)=A L+(x0-A L) exp(-t/L),
and x(T)-m(T)=int exp(-(T-t)/L) x*(1/L-p/tau) dt. Thus after
charging F(x(T))-F(m(T)) <= 0.5*(x(T)-m(T)), the terminal cost
allows an additional running term >=1.5 exp(-(T-t)/L) x*(1-p)/L.
"""
import math,time
import numpy as np
from scipy.special import betainc
from solve import store

def ranks(m,n):
    w=np.zeros(m)
    k=np.arange(1,m+1,dtype=float)
    for i in range(1,m+1):
        t=(i-1)/n
        q=t**np.arange(i)
        q[:-1]*=1-t
        w[:i]+=q/m
    assert min(w)>0 and abs(sum(w)-1)<1e-11
    return w,k

def at(m,e,r):
    w,k=ranks(m,m+e)
    n=m+e
    j=k[:,None]
    p=betainc(j,n+1-j,r)
    numer=betainc(j+1,n+1-j,r)
    c=np.divide(numer,p,out=np.zeros_like(numer),where=p>0)
    return w@p,(w*k/(2*(n+1)))@c

def table(e,nr):
    # Each rank CDF and each rank-conditioned truncated distance
    # increases with the radius. The limiting distance at r=0 is zero.
    r=np.linspace(0,1,nr+1)
    tab=[at(i,e,r) for i in range(1,25)]
    p=np.stack([np.zeros_like(r)]+[q[0] for q in tab])
    d=np.stack([np.zeros_like(r)]+[q[1] for q in tab])
    assert np.abs(p[1:,-1]-1).max()<1e-11
    return p,d

def interp(tab,x):
    j=np.minimum(23,x.astype(int))
    u=(x-j)[:,None]
    return (1-u)*tab[j]+u*tab[j+1]

def Hmin(u,w,L):
    return u/L-np.maximum(0,np.sqrt(np.maximum(u,0)/w)-L)**2*w/L

def pick(A,L,y,w,p,d,x):
    # Choose a potential using a coarse sample. Its quality is checked
    # separately with enclosures, not by assuming sampling is exact.
    dh=d.shape[1]-1
    use=np.arange(0,dh+1,max(1,dh//120))
    ps=interp(p[:,use],x)
    ds=interp(d[:,use],x)
    m=x[:,None]/A
    u=m*ps
    Z=m*y*(1-ps)
    row=np.arange(len(x))
    lo=np.full(len(x),-.65)
    hi=np.full(len(x),.48)
    for _ in range(15):
        b=(lo+hi)/2
        q=u*(ds-b[:,None])
        j=(Z+Hmin(q,w,L)).argmin(1)
        tau=np.maximum(L,np.sqrt(np.maximum(0.,q[row,j])/w))
        inc=u[row,j]<=tau
        lo[inc]=b[inc]
        hi[~inc]=b[~inc]
    return (lo+hi)/2

def grid(A,L):
    s=A*L
    # Split at every integer count. Slopes outside [s,24] are
    # independent of any density extrapolation.
    def sub(a,b,c):
        return np.linspace(a,b,int(round((b-a)*c))+1)
    v=np.unique(np.r_[s,sub(1,3,84),sub(3,6,40),sub(6,9,14),sub(9,15,4),sub(15,24,1)])
    return v[v>=s]

def prep(A,L,p,d):
    x=grid(A,L)
    ps,ds=interp(p,x),interp(d,x)
    # An interpolated probability lies between the endpoint values at
    # the left and right radii, respectively. Widen for roundoff.
    pl=np.maximum(0.,np.minimum(ps[1:,:-1],ps[:-1,:-1])-2.e-11)
    ph=np.minimum(1.,np.maximum(ps[1:,1:],ps[:-1,1:])+2.e-11)
    dl=np.maximum(0.,np.minimum(ds[1:,:-1],ds[:-1,:-1])-2.e-11)
    xl=x[:-1,None]/A
    return x,dl,xl*pl,x[1:,None]*ph/A,xl*(1-ph)

def bound(m,e,T,L,y,w,p,d,z):
    A=m/4.
    s=A*L
    x,dl,ul,uh,t=z
    b=pick(A,L,y,w,p,d,.5*(x[:-1]+x[1:]))
    D=dl-b[:,None]
    base=b[:,None]+y*t+Hmin(np.where(D>=0,ul,uh)*D,w,L)
    # Beyond 24 use d>=0, any p in [0,1]. For nonpositive b
    # both direct cost terms are increasing in x and have a lower
    # envelope at p=0 or p=1.
    tail=np.linspace(-1.,0.,1201)
    val=tail+np.minimum(24*y/A,Hmin(-24*tail/A,w,L))
    outside=float(val.max())
    # Include additional terminal term by grouping expected time to go.
    n=640
    ts=np.linspace(0,T,n+1)
    xmin=s+(m-s)*np.exp(-ts/L)
    ix=np.maximum(0,np.searchsorted(x,xmin[1:],side='right')-1)
    factor=1.5*np.exp((ts[:-1]-T)/L)
    cert=np.full(n,-np.inf)
    for c in [0.,.0075,.035,.18,.65,1.2]:
        mat=(base+(c/L)*t).min(1)
        suff=np.minimum.accumulate(np.r_[mat,outside][::-1])[::-1]
        mask=factor>=c
        cert[mask]=np.maximum(cert[mask],suff[ix[mask]])
    F=float(b@np.maximum(0,np.minimum(m,x[1:])-np.maximum(xmin[-1],x[:-1])))
    return float(e+2*xmin[-1]+A*T*(cert.mean()+y*L/2)+F-1.e-7*T)

def upper(m,e,T,L,y,p,d,cache):
    A=m/4.
    s=A*L
    def full(x):return s+(m-s)*np.exp(-x/L)
    # Exact integral for full radius: subtract limiting flow first,
    # then integrate (x*d(x)-s*d(s))/(x-s) over the traversed cells.
    tab=d[:,-1]
    ds=np.interp(s,np.arange(len(tab)),tab)
    def anti(x):
        v=0.
        for j in range(int(math.floor(s)),m):
            lo=max(j,s)
            hi=np.clip(x,lo,j+1)
            a=tab[j+1]-tab[j]
            b=tab[j]-a*j
            v=v+(hi-lo)*(a*(hi+lo)/2+b+a*s)
            if lo>s:
                v+=s*(a*s+b-ds)*np.log((hi-s)/(lo-s))
        return v
    base=e+A*T*y*L/2
    best=float(base+2*full(T)+s*ds*T/L+anti(m)-anti(full(T)))
    plan={'policy':'full'}
    # Full radius to a target, keep it exactly with the unique
    # interpolated-p radius at x, then full radius to the horizon.
    x=np.linspace(s+1.e-5,m,201)
    x=x[x>=full(T)]
    if not len(x):return best+1.e-7*T,plan
    start=-L*np.log((x-s)/(m-s))
    a=np.zeros_like(x)
    b=np.ones_like(x)
    groups=[(j,np.flatnonzero(x.astype(int)==j)) for j in range(1,m+1)]
    def rad(r):
        out=np.zeros((2,len(r)))
        for j,idx in groups:
            if not len(idx):continue
            u=(x[idx]-j)[None,:]
            out[:,idx]=(1-u)*np.array(at(j,e,r[idx]))+u*np.array(at(j+1,e,r[idx]))
        return out
    if not cache:
        for _ in range(49):
            mid=(a+b)/2
            under=x*rad(mid)[0]<s
            a[under]=mid[under]
            b[~under]=mid[~under]
        val=rad(b)
        cache.extend([b,val])
    b,val=cache
    assert np.max(abs(x*val[0]-s))<1e-9
    tt=np.minimum((T-start)[:,None],np.linspace(0,min(12.,T),81)[None,:])
    hold=np.maximum(0.,T-start[:,None]-tt)
    finish=s+(x[:,None]-s)*np.exp(-tt/L)
    cost=base+2*finish+s*ds*(T-hold)/L+anti(m)-anti(finish)
    cost+=hold*(A*val[1]+y*(x-s))[:,None]
    i,j=np.unravel_index(np.argmin(cost),cost.shape)
    if cost[i,j]<best:
        best=float(cost[i,j])
        plan=dict(policy='full-hold-full',state=float(x[i]),radius_rule='unique root p(x,r)*x=A*L',
                  radius_approx=float(b[i]),enter=float(start[i]),final_duration=float(tt[i,j]))
    return best+1.e-7*T,plan

def refine(d,tier,fn,end):
    assert d['dimension']==1 and d['density_grid']=='counts 1 through 24; linear interpolation'
    zones=d['zones']
    T=d['horizon']
    m=np.array([s['initial_demand_count'] for s in zones])
    e=np.array([s['excess_supply_count'] for s in zones])
    y=np.array([8./s['volume_eighths'] for s in zones])
    L=4/min(m)
    assert min(m)==3 and set(m)<=set(range(3,7)) and set(e)<=set(range(1,7))
    pooled=float(m@y/m.sum()/2)
    gamma=.55
    lower=np.zeros(len(m))
    uppercost=np.zeros(len(m))
    rules={}
    for gap in sorted(set(e)):
        p,dtab=table(int(gap),960)
        for count in sorted(set(m)):
            indices=np.flatnonzero((e==gap)&(m==count))
            if not len(indices):continue
            A=count/4
            z=prep(A,L,p,dtab)
            # For fixed controls the relaxed zones have cost affine in
            # y, since w=(1-gamma)*y/2+gamma*pooled. Their optimal value
            # is concave. Thus interpolate bounds on y from below.
            prices=np.unique(y[indices])
            if len(prices)>15:prices=np.geomspace(min(prices),max(prices),16)
            lows=[bound(int(count),int(gap),T,L,a,(1-gamma)*a/2+gamma*pooled,p,dtab,z) for a in prices]
            lower[indices]=np.interp(y[indices],prices,lows)
            # The radius choices for a given count/gap do not depend on
            # the volume. Cache the numerical radius evaluations.
            cache=[]
            for i in indices:
                uppercost[i],rule=upper(int(count),int(gap),T,L,y[i],p,dtab,cache)
                rules[int(i)]=rule
            assert min(uppercost[indices]-lower[indices])>=0
    store('matching.json',dict(tau=float(L),rules=rules,gamma=gamma,
          lower=lower.tolist(),upper=uppercost.tolist(),pooled=pooled))
    return dict(lower_bound=float(sum(lower)),upper_bound=float(sum(uppercost)),
                method='continuous matching storage-function bounds; shared minimum pooling, full-hold-full controls',
                scope='volume-scaled D=1 rank-specific moment; supplied linear interpolation for counts 1..24')

