"""P0077 registered large-instance feasibility checks."""

import math
import numpy as np
import reroute77

DEN = 2**48

EPS = np.finfo(float).eps

class Model:
    def __init__(self, desc, arrays):
        self.D, self.A, self.S = reroute77.matrices(desc, arrays)
        self.S = np.vstack([self.S, self.S.sum(axis=0)])
        self.n, self.q = self.D.shape
        self.rho = desc['rho']
        self.h = desc['periods']
        mean = arrays['mean']
        self.cost = (mean[:, :, None] * arrays['beta']).reshape(self.n, -1)
        local = desc['local_bound'] * mean.ravel()
        period = desc['period_bound'] * mean.sum(axis=1)
        self.b = np.r_[local, local, period, period, desc['total_upper'] * mean.sum()]
        self.index = self.cost.shape[1] * np.arange(self.n, dtype='int32')
        self.baseline = self.cost.min(axis=1).sum()

def guarded_sum(x):
    """Enclose the exact real sum of the supplied IEEE coefficients."""
    flat=np.asarray(x,dtype=float).ravel()
    # Each length-64 block has at most 63 additions, regardless of NumPy's
    # reduction order. math.fsum accumulates the block totals to within one ulp.
    cut=(len(flat)//64)*64
    partial=np.sum(flat[:cut].reshape(-1,64),axis=1)
    v=math.fsum([math.fsum(partial),math.fsum(flat[cut:])])
    mag=math.fsum([math.fsum(np.abs(flat[:cut]).reshape(-1,64).sum(axis=1)),
                   math.fsum(np.abs(flat[cut:]))])
    return v, 72*EPS*mag+1e-290

def guarded_dot(a,b):
    prod=np.asarray(a)*np.asarray(b)
    v,e=guarded_sum(prod)
    # The sum's envelope already counts magnitudes; cover each rounded product.
    return v, e*1.1+1e-290

def replay(model,z,w,m):
    """Verify a feasible shock and route/box dual with outward error bounds.

    Target coefficients are the native IEEE costs, assembled AD and SD entries,
    and caps actually passed into the original SOCP; no solver quality flag enters.
    """
    if (z.shape!=(model.q,) or w.shape!=model.cost.shape or m.shape!=model.b.shape or
        w.dtype.kind not in 'iu' or np.any(w<0) or np.any(w>DEN) or
        np.any(w.sum(axis=1)!=DEN) or not np.isfinite(z).all() or
        not np.isfinite(m).all() or np.any(m<0)):
        raise ValueError('Infeasible witness domain')
    norm2,error=guarded_dot(z,z)
    if np.nextafter(norm2+error,np.inf)>np.nextafter(model.rho**2,-np.inf):
        raise ValueError('Shock violates ball')
    for source,allowed in ((model.D,model.b[:model.n]),(model.S[:-1],model.b[2*model.n:2*model.n+model.h])):
        v=source@z
        error=(2*model.q+8)*EPS*(abs(source)@abs(z))+1e-290
        if np.any(np.nextafter(abs(v)+error,np.inf)>allowed):raise ValueError('Shock violates box')
    v,e=guarded_dot(model.S[-1],z)
    if np.nextafter(v+e,np.inf)>model.b[-1]:raise ValueError('Shock violates total bound')
    # All prices per market are evaluated with a conservative sparse
    # row-dot error before taking the minimum. Each row has <= q coefficients.
    prices=model.cost+(model.A@z).reshape(model.cost.shape)
    noise=(2*model.q+12)*EPS*((abs(model.A)@abs(z)).reshape(model.cost.shape)+abs(model.cost))+1e-290
    lo,le=guarded_sum(np.nextafter(prices-noise,-np.inf).min(axis=1))
    p=w.astype(float)/DEN
    base,be=guarded_dot(model.cost,p)
    caps,ce=guarded_dot(model.b,m)
    AT=model.A.tocsc();DT=model.D.tocsc()
    upper_abs=np.empty(model.q)
    n,h=model.n,model.h
    for i in range(model.q):
        la=slice(AT.indptr[i],AT.indptr[i+1]);ld=slice(DT.indptr[i],DT.indptr[i+1])
        adj=DT.indices[ld]
        terms=[guarded_dot(AT.data[la],p.ravel()[AT.indices[la]]),
               guarded_dot(-DT.data[ld],m[adj]),guarded_dot(DT.data[ld],m[n+adj]),
               guarded_dot(-model.S[:-1,i],m[2*n:2*n+h]),
               guarded_dot(model.S[:-1,i],m[2*n+h:2*n+2*h]),
               guarded_dot(-model.S[-1:,i],m[-1:])]
        v,err=guarded_sum([x[0] for x in terms])
        upper_abs[i]=np.nextafter(abs(v)+err+math.fsum(x[1] for x in terms),np.inf)
    norm2,ne=guarded_dot(upper_abs,upper_abs)
    risk=np.nextafter(model.rho*np.nextafter(math.sqrt(np.nextafter(norm2+ne,np.inf)),np.inf),np.inf)
    upper,err=guarded_sum([base,be,caps,ce,risk])
    lower=float(np.nextafter(lo-le,-np.inf))
    upper=float(np.nextafter(upper+err,np.inf))
    if not np.isfinite([lower,upper]).all() or lower>upper:raise ValueError('Inconsistent enclosed bounds')
    return dict(passed=True,lower_bound=lower,upper_bound=upper,objective=upper,
                global_optimum_proved=False,absolute_gap=upper-lower,
                verified_markets=n,verified_uncertainty_inequalities=len(m),
                coefficient_target='native SOCP matrix and objective in IEEE binary64')
