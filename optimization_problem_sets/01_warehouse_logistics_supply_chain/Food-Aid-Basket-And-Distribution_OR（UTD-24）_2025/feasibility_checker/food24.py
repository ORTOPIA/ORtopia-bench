"""P0024 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    x=s['basket'];feed=s['feed'];flow=s['flow'];N,E,K=flow.shape;tol=1e-5
    mass=a['population']*d['days']/d['grams_per_tonne']
    shipment=flow.sum(axis=1);inbound=np.zeros_like(feed);origin=a['origin']
    for k in range(K):inbound[:,k]=np.bincount(origin[:,1:].ravel()-1,weights=flow[:,1:,k].ravel(),minlength=len(feed))
    pred=d['intercept']+a['readout']@np.maximum(0,a['hinge_weights']@x+a['hinge_bias'])
    group=np.array([x[a['categories']==i].sum() for i in range(len(a['category_upper']))])
    buy=feed.sum(axis=0)+flow[:,0,:].sum(axis=0)
    ok=(np.allclose(x[:2],[5,20],atol=tol,rtol=0) and np.all((x>=-tol)&(x<=a['upper']+tol))
        and np.all(a['nutrition']@x>=a['requirements']-tol) and pred>=d['threshold']-tol
        and np.all((group>=a['category_lower']-tol)&(group<=a['category_upper']+tol))
        and min(feed.min(),flow.min())>=-tol and np.allclose(inbound,feed,atol=tol,rtol=1e-8)
        and np.allclose(shipment,mass[:,None]*x,rtol=1e-7,atol=tol) and np.all(flow.sum(axis=2)<=a['capacity']+tol)
        and np.all(feed.sum(axis=1)<=a['feeder_capacity']+tol) and np.all(buy<=a['stock']+tol))
    obj=buy@a['supplier_price']+np.sum(feed*a['feeder_price'])+np.sum(flow*a['tariff'])
    return dict(passed=bool(ok),objective=float(obj),palatability=float(pred))
