"""P0542 registered large-instance feasibility checks."""

from itertools import product
import numpy as np

def words(d):
    return (w for k in range(d['max_checked_length']+1) for w in product(range(len(d['scales'])),repeat=k))

def verify(d,a,s):
    x=s['initial_config'];g,w,b,perm=(a[k] for k in ('group','weights','budget','permutation'))
    peak=float('-inf')
    # Replay physical trajectories, including rows omitted by box dominance.
    for word in words(d):
        y=x
        for k in word:y=d['scales'][k]*y[perm[k]]
        peak=max(peak,float(np.max((w*y[g]).sum(axis=1)-b)))
    ok=peak<=2e-5 and x.min()>=-2e-5 and x.max()<=1+2e-5 and max(d['scales'])**3<b.min()
    return dict(passed=bool(ok),objective=float(-a['benefit']@x),worst_resource_violation=peak)
