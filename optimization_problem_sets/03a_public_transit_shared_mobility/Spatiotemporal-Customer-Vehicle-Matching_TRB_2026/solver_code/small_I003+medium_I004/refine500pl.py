"""Additional time-dependent lower certificates for P0500 generated data.
Use OR_ALG=matching-time-500 through late/solve.py. The empirical file
does not specify count interpolation and is intentionally excluded.

Let m be the initial count, A=m/4, L the common minimum period,
y=1/volume. Reallocate the shared waiting coefficient to w_i subject
to sum A_i*w_i=sum A_i*y_i/2, keeping the constant L term unchanged.
Use the storage
 F(t,x)=eta*x+q(t)*x, q=(2-eta)*exp((t-T)/L),
or use a continuous piecewise-linear spatial storage with cell slopes
eta_j<=eta and value eta*x_min(T) at the reachable terminal floor.
Beyond count 24 take a slope <=eta. In the displayed generator replace
eta by the local slope, keeping q(t) fixed.
At the horizon F(T,x)<=2x. Since x'=A-xp/tau, stage cost plus dF/dt
is at least A*[yL/2 + eta + q] plus the minimum of
 x*y*(1-p)+x*q/L+Hmin(x*p*(d-eta-q),A*w,L),
 Hmin(u,B,L)=min_{tau>=L} u/tau+B*(tau-L).
This is nondecreasing in d, concave in each of p,x separately, and
concave in q. We take the four corners in x,p using the exact radius
and count enclosures, then interpolate lower certificates in q. The
time-integrated q terms are exact, and x>=A L+(m-A L) exp(-t/L).
For x>=24 use arbitrary d>=0,p in [0,1], dropping q*x*(1/L-p/tau)
which is nonnegative. The whole lower bound is valid per zone at fixed
w. Compare sums only for complete common-multiplier passes.
"""
import math,time
import numpy as np
import refine500 as base
from solve import store

def prepare(m,L,p,d,N):
    s=m*L/4
    X=np.unique(np.r_[s,np.linspace(1,7,6*N+1),np.linspace(7,12,5*(N//4)+1),
                     np.linspace(12,24,12*(N//8)+1)])
    X=X[X>=s]
    P=base.interp(p,X);D=base.interp(d,X)
    pl=np.maximum(0.,np.minimum(P[1:,:-1],P[:-1,:-1])-1e-10)
    ph=np.minimum(1.,np.maximum(P[1:,1:],P[:-1,1:])+1e-10)
    dl=np.maximum(0.,np.minimum(D[1:,:-1],D[:-1,:-1])-1e-10)
    return X,pl,ph,dl

def value(m,gap,T,L,y,w,b,prep,stop):
    X,pl,ph,dl=prep
    A=m/4.;s=A*L
    B=A*w
    b=np.broadcast_to(np.asarray(b),len(X)-1)
    eta=float(np.max(b));bc=b[:,None]
    # Beyond count 24 replace the spatial slope, preserving continuity.
    tails=np.linspace(-1.,min(eta,0.),200)
    tail=np.max(A*tails+np.minimum(24*y,base.Hmin(-24*tails,B,L)))
    if m+A*T<24.:tail=1e100
    # At q >= max(d-b), tau=L and the best corner is affine in q.
    qmax=max(0.,float(np.max(dl-bc)))
    q=np.unique(np.r_[qmax*np.linspace(0.,1.,21)**2,2-eta])
    C=np.empty((len(q),len(X)))
    for i,q0 in enumerate(q):
        if time.monotonic()>stop:raise TimeoutError
        cost=np.full(len(X)-1,1.e100)
        for pr in (pl,ph):
            U=pr*(dl-bc-q0)
            Z=y*(1-pr)+q0/L
            for x in (X[:-1,None],X[1:,None]):
                cost=np.minimum(cost,np.min(x*Z+base.Hmin(x*U,B,L),axis=1))
        C[i]=np.minimum.accumulate(np.r_[A*b+cost,tail][::-1])[::-1]
    ts=np.linspace(0,T,32769)
    q0=(2-eta)*np.exp((ts[:-1]-T)/L)
    f=s+(m-s)*np.exp(-ts[1:]/L)
    # monotonicity in q at any fixed x,p,tau allows left endpoints.
    k=np.maximum(0,np.searchsorted(X,f-1.e-11)-1)
    t=np.maximum(0,np.searchsorted(q,q0)-1)
    portion=(q0-q[t])/(q[t+1]-q[t])
    mean=np.mean(C[t,k]*(1.-portion)+C[t+1,k]*portion)
    return gap+T*(A*y*L/2+mean)+2*f[-1]+float(b@np.maximum(0.,np.minimum(m,X[1:])-np.maximum(f[-1],X[:-1])))-2.e-8*T

def refine(d,tier,fn,end):
    assert tier in ('small','medium','large')
    assert d['dimension']==1 and d['density_grid']=='counts 1 through 24; linear interpolation'
    Z=d['zones'];T=d['horizon']
    m=np.array([a['initial_demand_count'] for a in Z],int)
    gap=np.array([a['excess_supply_count'] for a in Z],int)
    y=np.array([8./a['volume_eighths'] for a in Z])
    assert min(m)==3 and max(m)<=6 and min(gap)>=1
    L=4./min(m)
    pooled=(m@y)/sum(m)/2
    upper=np.full(len(Z),np.inf)
    plans={}
    groups=[(int(e),int(a),np.flatnonzero((gap==e)&(m==a))) for e in sorted(set(gap))for a in sorted(set(m)) if np.any((gap==e)&(m==a))]
    for e,a,ids in groups:
        p,r=base.table(e,96)
        cache=[]
        for i in ids:upper[i],plans[int(i)]=base.upper(a,e,T,L,y[i],p,r,cache)
    hi=math.fsum(upper)
    best=-math.inf
    stop=end-12
    try:
        for N in (16,32,56,88,120):
            for gamma in ((.55,0.,1.) if N<=32 else (.55,0.)):
                tic=time.monotonic()
                vals=np.empty(len(Z));detail=[]
                for e,a,ids in groups:
                    if time.monotonic()>stop:raise TimeoutError
                    p,r=base.table(e,6*N)
                    prep=prepare(a,L,p,r,N)
                    grid=np.unique(y[ids])
                    if len(grid)>15:grid=np.geomspace(min(grid),max(grid),15)
                    scores=[]
                    for yy in grid:
                        w=yy*(1-gamma)/2+gamma*pooled
                        X,pl,ph,dl=prep
                        A=a/4.
                        z=(X,dl,X[:-1,None]*pl/A,X[1:,None]*ph/A,X[:-1,None]*(1-ph)/A)
                        static=base.bound(a,e,T,L,yy,w,p,r,z)
                        slopes=base.pick(A,L,yy,w,p,r,.5*(X[:-1]+X[1:]))
                        tries=[(slopes,'potential'),(0.,'zero')]
                        if tier=='small':
                            tries.extend([(v,str(v)) for v in (.03,.065,.11,-.035,.16)])
                        else:
                            tries.extend([(.5*slopes,'half'),(np.minimum(.06,slopes),'clipped')])
                        out=[(static,'original-scaled')]
                        out.extend((value(a,e,T,L,yy,w,b,prep,stop),label)for b,label in tries)
                        v,b=max(out)
                        scores.append(v)
                        detail.append([a,e,float(yy),float(v),b])
                    # The infimum over controls of an affine function of
                    # y and w is concave along this common gamma segment.
                    vals[ids]=np.interp(y[ids],grid,scores)
                lo=math.fsum(vals)
                print('time envelope',N,gamma,lo,hi,round(time.monotonic()-tic,2),flush=True)
                assert lo<=hi
                if lo>best:
                    best=lo
                    store('time_envelope.json',dict(gamma=gamma,pooled=pooled,resolution=N,
                        lower=vals.tolist(),upper=upper.tolist(),rules=plans,witness=detail))
    except TimeoutError:pass
    assert math.isfinite(best)
    return dict(lower_bound=best,upper_bound=hi,method='moving linear storage with coupled waiting coefficients and exact terminal exponential')

if __name__=='__main__':
    import sys,hashlib,json,os
    from pathlib import Path
    name,src,dest,sec=sys.argv[1:]
    assert name in ('P0500-small','P0500-medium','P0500-large')
    raw=Path(src).read_bytes()
    meta=json.loads((Path(os.environ['OR_ROOT'])/'jobs.json').read_bytes())[name]
    sig=hashlib.sha256(raw).hexdigest()
    assert sig==meta['sha'][0]
    ans=refine(json.loads(raw),name.split('-')[1],Path(src),time.monotonic()+float(sec)-3.)
    ans.update(instance_sha256=sig,case_key=name,inputs=meta['sha'])
    Path(dest).write_text(json.dumps(ans,allow_nan=False))
    print(ans,flush=True)

