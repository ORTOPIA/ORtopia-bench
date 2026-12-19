"""P0215 registered large-instance feasibility checks."""

import numpy as np

def routes(a):
    M,J,L,T=a['tons'].shape;B=len(a['port']);lots=np.arange(M*J*L*T,dtype='i4')
    product=[];shipment=[];order=[];period=lots%T
    for delay in (0,1):
        active=lots[period+delay<T]
        for b in range(B):
            order.append(active);product.append(np.full(len(active),b,dtype='i4'));shipment.append(active%T+delay)
    return np.concatenate(order),np.concatenate(product),np.concatenate(shipment)

def verify(d,a,s):
    v=a['tons'];M,J,L,T=v.shape;lot,b,t=routes(a);w=s['tons_shipped'];p=s['plan'];dev=s['deviation'];B=len(a['port']);Q=len(a['penalty'])
    if np.any((p<0)|(p>=J)) or np.any(w<-1e-5):return dict(passed=False,objective=0.)
    mass=np.bincount(lot,weights=w,minlength=v.size).reshape(v.shape)
    expect=v*(np.arange(J)[None,:,None,None]==p[:,None,None,None])
    business=(b*L+lot//T%L)*T+t
    delivered=np.bincount(business,weights=w,minlength=B*L*T).reshape(B,L,T)
    ports=np.zeros_like(a['cap']);np.add.at(ports,a['port'],delivered.sum(axis=1))
    assays=a['assay'].reshape(-1,Q)
    blend=np.stack([np.bincount(business,weights=w*assays[lot,qi],minlength=B*L*T).reshape(B,L,T) for qi in range(Q)],axis=-1)
    penalties=np.maximum(0,np.stack((blend-delivered[...,None]*a['hi'],delivered[...,None]*a['lo']-blend)))
    ok=np.max(np.abs(mass-expect))<=2e-5 and np.all(ports<=a['cap']+2e-5) and np.all(dev>=penalties-2e-5)
    base=T*d['weight_value']*a['value'][np.arange(M),p].sum()
    return dict(passed=bool(ok),objective=float((dev@a['penalty']).sum()-base),physical_cost=float((penalties@a['penalty']).sum()-base))
