"""P0322 registered large-instance feasibility checks."""

import numpy as np

def layout(d):
    n,k,v=d['demand_sites'],d['aid_types'],d['vehicle_types']
    gi,mid,he=d['depot_roads'],d['regional_roads'],d['hospital_roads']
    return [(k,gi+mid),(mid+he,),(v,gi+mid+he),(k,n),(n,),(k,d['depots'])]

def verify(d,a,s):
    n,k,v=d['demand_sites'],d['aid_types'],d['vehicle_types'];ns,nh=d['depots'],d['hospitals']
    names=('goods','casualties','trips','unmet_goods','unmet_patients','release')
    arr=[s[key] for key in names]
    if any(val.shape!=sh or not np.isfinite(val).all() for val,sh in zip(arr,layout(d))):
        return dict(passed=False,objective=0.)
    U,L,Y,DU,DL,Su=arr;tail,head=a['tail'],a['head'];e=len(tail);gi=d['depot_roads'];gs=gi+d['regional_roads']
    err=max(0.,max(float(-w.min()) for w in arr),float(np.max(abs(L-np.rint(L)))),float(np.max(abs(Y-np.rint(Y)))))
    def le(z):
        nonlocal err
        err=max(err,float(np.max(z,initial=0)))
    def net(x,begin,end):
        return np.bincount(head[begin:end],x,minlength=n+ns+nh)-np.bincount(tail[begin:end],x,minlength=n+ns+nh)
    for g in range(k):
        f=net(U[g],0,gs)
        le(abs(f[:n]+DU[g]-a['demand'][g]));le(-f[n:n+ns]-Su[g])
    f=net(L,gi,e);le(abs(-f[:n]+DL-a['injured']));le(f[n+ns:]-a['beds'])
    le(abs(DU.sum(axis=1)-np.maximum(a['demand'].sum(axis=1)-a['supply'],0)))
    le(abs(DL.sum()-max(0,a['injured'].sum()-a['beds'].sum())));le(Su.sum(axis=1)-a['supply'])
    le(U.sum(axis=0)-a['aid_capacity']@Y[:,:gs]);le(L-a['patient_capacity']@Y[:,gi:])
    for trips in Y:le(abs(net(trips,0,e)[:n]))
    le(Y[:,:gi].sum(axis=1)-a['fleet'])
    return dict(passed=err<=1e-5,objective=float((Y*a['time']).sum()),max_violation=err)
