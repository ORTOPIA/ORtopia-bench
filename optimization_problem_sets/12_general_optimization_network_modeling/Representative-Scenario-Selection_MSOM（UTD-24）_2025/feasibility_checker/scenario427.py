"""P0427 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    v=a['observations'];w=s['weights'];c=s['centers'];g=a['groups']
    grouped=np.zeros_like(s['probability']);np.add.at(grouped,g,w);grouped/=np.bincount(g)[:,None]
    ok=np.min(w)>=-2e-5 and np.min(c)>=-2e-5 and np.max(np.abs(w.sum(axis=1)-1))<=2e-5 and np.allclose(grouped,s['probability'],atol=2e-5)
    total=0.
    for j in range(len(c)):total+=np.dot(w[:,j],np.sum((v-c[j])**2,axis=1))
    return dict(passed=bool(ok),objective=float(total))
