"""P0449 registered large-instance feasibility checks."""

import numpy as np

def layout(a):
    n=a['supply'].shape[1];i,j,k=np.nonzero(a['demand'])
    origin=np.r_[np.repeat(np.arange(n),n),i].astype('i4');dest=np.r_[np.tile(np.arange(n),n),j].astype('i4')
    cost=np.column_stack([np.r_[a['empty'][t].ravel(),a['loaded'][t,i,j,k]] for t in range(2)]).T.copy()
    return origin,dest,cost,a['demand'][i,j,k]

def verify(d,a,s):
    n=d['locations'];org,dst,cost,cap=layout(a)
    x=np.asarray(s['dispatch']);stock=np.asarray(s['post_stock']);z=np.asarray(s['segment_flow'])
    if x.shape!=cost.shape or stock.shape!=(2,n) or z.shape!=a['slope'].shape:
        return dict(passed=False,objective=0.)
    if any(not np.isfinite(v).all() for v in (x,stock,z)) or np.max(np.abs(x-np.rint(x)))>1.e-5:
        return dict(passed=False,objective=0.)
    x=np.rint(x).astype('i8');left=x[:,n*n:].sum(axis=0)
    ok=bool(np.all(left<=cap) and np.min(x)>=0 and np.all(z>=-1.e-5) and np.all(z<=a['width'][:,None,:]+1.e-5))
    physical=0;segment_cost=float((z*a['slope']).sum())
    for t in range(2):
        source=np.zeros(n,dtype='i8');end=np.zeros_like(source)
        np.add.at(source,org,x[t]);np.add.at(end,dst,x[t]);remain=end.copy()
        ok &= np.array_equal(source,a['supply'][t]) and np.max(np.abs(end-stock[t]))<=1.e-5 and np.max(np.abs(end-z[t].sum(axis=1)))<=1.e-5
        for h,width in enumerate(a['width'][t]):
            take=np.minimum(remain,width);physical+=int(take@a['slope'][t,:,h]);remain-=take
    transport=int(np.sum(x*cost));physical_obj=transport+physical
    return dict(passed=bool(ok and abs(segment_cost-physical)<=.02),objective=physical_obj,vehicle_dispatch_cost=transport,
                continuation_cost=physical,loaded_dispatch_by_type=x[:,n*n:].sum(axis=1).tolist(),
                shared_caps_used_by_both=int(np.sum(np.all(x[:,n*n:]>0,axis=0))))
