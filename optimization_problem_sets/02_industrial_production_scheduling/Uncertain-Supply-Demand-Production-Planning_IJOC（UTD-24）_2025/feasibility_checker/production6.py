"""P0006 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    x=s['production'];high=s['high'];selected=s['chosen'];w=s['sales'];tol=1e-5
    z=np.sum(a['yield_rate']*x[:,None,None,:],axis=3);o=z-w
    p=np.arange(len(x));pr=a['prob'][p,selected]
    ok=(np.all(x+tol>=high*a['threshold']) and np.all(x<=np.where(high,a['maximum'],a['threshold'])+tol)
        and np.all(x.sum(axis=0)<=a['budget']+tol) and np.array_equal(high.astype('i1'),a['pattern'][selected])
        and np.min(w)>=-tol and np.all(w<=a['demand']+tol) and np.min(o)>=-tol)
    revenue=np.sum(pr*(a['price'][:,None]*w[p,selected]+a['discount'][:,None]*o[p,selected]))
    return dict(passed=bool(ok),objective=float(revenue-np.sum(a['cost']*x)))
