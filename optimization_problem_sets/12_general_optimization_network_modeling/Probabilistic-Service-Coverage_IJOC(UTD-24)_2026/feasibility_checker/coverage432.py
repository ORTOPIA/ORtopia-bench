"""P0432 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n=len(a['price'])
    buy,covered,events=(np.unpackbits(s[k],count=n).astype(bool) for k in ('buy','covered','events'))
    supplied=buy[a['service']].any(axis=1)
    actual=supplied[a['requirements']].all(axis=1)
    ok=np.all(~covered|supplied) and np.all(~events|covered[a['requirements']].all(axis=1)) and a['mass'][events].sum()>=1-d['epsilon']-1e-8
    return dict(passed=bool(ok),joint_service_probability=float(a['mass'][actual].sum()),objective=float(a['price'][buy].sum()))
