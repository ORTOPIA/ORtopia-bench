"""P0099 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    mask=s['rules'];n=len(a['label'])
    pred=np.zeros(n,dtype=bool)
    for rule in mask:
        pred|=~np.any(rule[a['missing']],axis=1)
    stored=np.unpackbits(s['prediction'],count=n).astype(bool)
    ok=np.array_equal(pred,stored) and np.all(mask.sum(axis=1)<=d['max_width'])
    return dict(passed=bool(ok),objective=float(a['weight'][pred==a['label']].sum()),misclassified=int(np.count_nonzero(pred!=a['label'])))
