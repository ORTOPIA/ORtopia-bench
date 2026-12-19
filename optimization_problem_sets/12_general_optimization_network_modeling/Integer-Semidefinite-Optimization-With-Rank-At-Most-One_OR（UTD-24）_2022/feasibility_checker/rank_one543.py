"""P0543 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    n=d['order'];left,right=np.triu_indices(n,k=1);bits=np.unpackbits(s['bits'],count=n).astype('i2')
    signs=2*bits-1;cross=np.unpackbits(s['disagreement'],count=len(left))
    ok=np.array_equal(cross,bits[left]!=bits[right]) and all(np.all(np.bincount(group,weights=signs)==0) for group in a['group'].T)
    return dict(passed=bool(ok),objective=float(a['bond']@(signs[left]*signs[right])))
