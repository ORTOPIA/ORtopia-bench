"""P0030 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    S,T,n=a['demand'].shape;K=d['fleet'];src,dst=np.nonzero(a['travel']>0);visit=s['visit'];arc=s['arc'];tol=2e-5
    ok=bool(np.all(visit[:,:,1:].sum(axis=1)<=1))
    for t in range(T):
        for k in range(K):
            nodes=np.flatnonzero(visit[t,k]);edges=np.flatnonzero(arc[t,k])
            if not len(nodes) and not len(edges):continue
            if not len(nodes) or nodes[0]!=0 or sorted(src[edges])!=list(nodes) or sorted(dst[edges])!=list(nodes):ok=False;continue
            nxt=dict(zip(src[edges],dst[edges]));current=0;seen=set()
            while current not in seen:seen.add(current);current=nxt[current]
            if current!=0 or seen!=set(nodes):ok=False
        for k in range(K-1):
            ok=ok and tuple(visit[t,k].tolist())>=tuple(visit[t,k+1].tolist())
    demand=a['demand'];I=s['inventory'];q=s['delivery'];p=s['production'];e=s['shortage']
    old=np.concatenate((np.broadcast_to(a['initial'],(S,1,n+1)),I[:,:-1,:]),axis=1)
    remaining=np.cumsum(demand[:,::-1,:],axis=1)[:,::-1,:]
    ok=ok and all(arr.min()>=-tol for arr in (I,q,p,e))
    ok=ok and np.allclose(old[:,:,0]+p,I[:,:,0]+q.sum(axis=(2,3)),atol=tol,rtol=0)
    ok=ok and np.allclose(old[:,:,1:]+q.sum(axis=2)+e,demand+I[:,:,1:],atol=tol,rtol=0)
    ok=ok and np.all(I[:,:,0]<=a['storage'][0]+tol) and np.all(I[:,:,1:]+demand<=a['storage'][1:]+tol)
    ok=ok and np.all(p<=s['setup']*np.minimum(d['production_capacity'],remaining.sum(axis=2))+tol)
    ok=ok and np.all(q.sum(axis=3)<=d['vehicle_capacity']*visit[None,:,:,0]+tol)
    M=np.minimum(remaining,np.minimum(a['storage'][1:],d['vehicle_capacity']))
    ok=ok and np.all(q<=M[:,:,None,:]*visit[None,:,:,1:]+tol)
    fixed=s['setup'].sum()*d['setup_cost']+(arc*a['travel'][src,dst]).sum()
    rec=p*d['production_cost']+I@a['holding']+e@a['penalty']
    return dict(passed=bool(ok),objective=float(fixed+a['probability']@rec.sum(axis=1)),expected_unmet_demand=float(a['probability']@e.sum(axis=(1,2))))
