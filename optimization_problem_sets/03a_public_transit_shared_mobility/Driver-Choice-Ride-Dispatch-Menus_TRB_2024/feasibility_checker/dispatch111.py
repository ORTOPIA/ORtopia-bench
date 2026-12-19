"""P0111 registered large-instance feasibility checks."""

import numpy as np

def verify(d,data,s):
    u=data['utility'];n,m=u.shape;idx=s['offers'];i,j=np.divmod(idx,m);q=u[i,j].astype(float)
    totals=data['decline']+np.bincount(i,weights=q,minlength=n);p=q/totals[i]
    value=-np.expm1(np.bincount(j,weights=np.log1p(-p),minlength=m)).sum()
    return dict(passed=bool(np.all(np.bincount(i,minlength=n)<=d['b']) and np.all(np.bincount(j,minlength=m)<=d['a']) and len(np.unique(idx))==len(idx)),objective=float(value))
