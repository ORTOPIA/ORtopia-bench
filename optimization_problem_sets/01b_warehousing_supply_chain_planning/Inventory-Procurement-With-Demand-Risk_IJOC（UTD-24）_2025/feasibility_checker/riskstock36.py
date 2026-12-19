"""P0036 registered large-instance feasibility checks."""

import numpy as np

def lower_tail(margin,eps):
    a=np.sort(np.maximum(margin,0));mass=eps*len(a);k=int(mass)
    return float((a[:k].sum()+(mass-k)*a[k])/len(a))

def verify(d,a,s):
    obs=a['demand'];N,K=obs.shape;x=s['stock'];z=np.unpackbits(s['accepted'],count=N);r=s['s'];y=s['y'];g=float(s['gamma']);eps=d['epsilon'];tol=2e-5
    margin=(x-obs).min(axis=1);radius=lower_tail(margin,eps)
    ok=(x.min()>=-tol and np.all(x<=a['cap']+tol) and g>=-tol and r.min()>=-tol and y.max()<=tol
        and np.all(r<=np.where(z>0,margin,0.)+tol) and np.all(y+g<=r+tol)
        and z.sum()>=N-int(np.floor(N*eps))+1 and eps*g+y.mean()>=d['radius']-tol and radius>=d['radius']-tol)
    return dict(passed=bool(ok),objective=float(a['cost']@x),verified_wasserstein_radius=radius)
