"""P0045 registered large-instance feasibility checks."""

import numpy as np

def scores(a,x):
    group=a['group'];k=int(group.max())+1
    count=np.bincount(group.ravel(),minlength=k)
    matrix=np.c_[x,np.sum(x*a['cost'],axis=1),np.sum(x*a['effect'],axis=1)]
    result=np.zeros((k,5))
    for col in group.T:
        np.add.at(result,col,matrix)
    return result/count[:,None]

def verify(d,a,s):
    x=s['action'];y=scores(a,x);tol=1e-5
    abuse=max(float(-x.min()),float(x.max()-1),float(np.max(x.sum(axis=1)-1)),float(np.max(a['low']-y[:,:3])),
              float(np.max(y[:,:3]-a['high'])),float(np.max(a['mincost']-y[:,3])),float(np.max(y[:,3]-a['maxcost'])))
    mask=~np.eye(len(y),dtype=bool)
    for h in range(3):
        residual=y[:,h,None]-a['lambda_'][:,:,h]*y[None,:,h]-a['margin'][:,:,h]
        abuse=max(abuse,float(residual[mask].max()))
    effect=y[:,4,None]-a['gamma']*y[None,:,4]-a['allow']
    abuse=max(abuse,float(effect[mask].max()))
    return dict(passed=bool(abuse<=tol),maximum_residual=abuse,objective=float(np.sum(x*a['propensity'])))
