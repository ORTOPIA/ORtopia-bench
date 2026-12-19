"""P0082 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    D=a['demand'];n=len(D);I=s['inventory'];Q=s['regular'];E=s['emergency']
    previous=np.vstack((a['initial'],I[np.arange(n-1)//2]))
    ok=(all(np.issubdtype(v.dtype,np.integer) and v.min()>=0 for v in (I,Q,E))
        and np.all(I<=a['stock_limit']) and np.all(E<=D+a['stock_limit']) and np.all(Q.sum(axis=1)<=a['capacity'])
        and np.array_equal(I+D,previous+Q+E))
    local=(I*a['holding']+Q*a['regular_price']+E*a['emergency_price']).sum(axis=1)
    # Accumulate conditional costs up the tree to check the objective without
    # reusing the forward node masses used in native objective construction.
    br=a['branch']
    for t in range(d['stages']-2,-1,-1):
        h=np.arange(2**t-1,2**(t+1)-1)
        local[h]+=br[h]*local[2*h+1]+(1-br[h])*local[2*h+2]
    return dict(passed=bool(ok),objective=float(local[0]))
