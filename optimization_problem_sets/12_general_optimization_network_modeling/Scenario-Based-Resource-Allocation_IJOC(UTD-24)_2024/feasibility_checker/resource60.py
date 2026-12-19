"""P0060 registered large-instance feasibility checks."""

import numpy as np

def coefficients(a):
    axis=a['axis'];m=len(axis);zero=np.zeros(m)
    for w,coef,shift in ((axis,zero,zero),(-axis,zero,zero),(a['extra'][0],a['slope'][0],a['delta'][0].sum(axis=1)),
                         (a['extra'][1],-a['slope'][1],a['delta'][1].sum(axis=1))):
        yield w,coef,shift-np.sum(w*a['observed'],axis=1)

def epigraph(a,x,beta):
    local=x[a['ids']]
    return np.maximum.reduce([np.sum(w*local,axis=1)-rate*beta+offset for w,rate,offset in coefficients(a)])

def verify(d,a,s):
    if s['allocation'].shape!=a['cost'].shape or s['beta'].size!=1 or s['rho'].shape!=(len(a['axis']),):
        return dict(passed=False)
    x=s['allocation'].astype(float);beta=float(s['beta'].item());rho=s['rho'].astype(float);minimum=epigraph(a,x,beta)
    violation=max(float(max(0,-x.min(),-beta)),float(np.max(minimum-rho)),abs(a['cost']@x-d['budget'])/max(1,d['budget']))
    return dict(passed=bool(violation<=1e-5),objective=float(-a['benefit']@x+d['theta']*beta+rho.sum()),largest_residual=float(violation))
