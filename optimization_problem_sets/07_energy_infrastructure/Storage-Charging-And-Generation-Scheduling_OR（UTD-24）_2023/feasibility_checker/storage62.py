"""P0062 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    p=s['charge'];g=s['discharge'];inventory=s['inventory'];T=len(p);tol=2e-5
    u=np.unpackbits(s['on_charge'],count=T);v=np.unpackbits(s['on_discharge'],count=T);prev=np.r_[d['initial'],inventory[:-1]]
    ok=(np.all(u+v<=1) and np.all((p>=d['pmin']*u-tol)&(p<=d['pmax']*u+tol))
        and np.all((g>=d['gmin']*v-tol)&(g<=d['gmax']*v+tol))
        and np.allclose(inventory,prev+d['alpha']*p-d['beta']*g,atol=tol,rtol=0)
        and np.all(prev+d['alpha']*p<=d['ceiling']+tol) and np.all(prev-d['beta']*g>=d['floor']-tol)
        and abs(inventory[-1]-d['terminal'])<=tol)
    return dict(passed=bool(ok),objective=float(a['sell']@g-a['buy']@p))
