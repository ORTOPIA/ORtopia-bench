"""P0077 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def matrices(d,a):
    h,k=a['mean'].shape
    n=h*k
    q=d['factors']
    D=sparse.csr_matrix((a['loading'].ravel(),a['factor'].ravel(),np.arange(0,3*n+1,3,dtype=np.int32)),shape=(n,q))
    N=d['stations']
    def group(i,j):
        return i*(N-1)+j-(j>i)
    R=a['beta'].shape[2]
    # Route risk acts on the first physical leg. Each following leg
    # carries this itinerary's transfer coefficient.
    rows=[np.arange(k)*R]
    cols=[np.arange(k)]
    values=[a['route_risk'][:,0]]
    for j in range(R-1):
        path=np.arange(k)*R+1+j
        via=a['via'][:,j]
        extra=(a['second_via'][:,j] if 'second_via' in a else np.full(k,-1))
        two=extra>=0
        rows.extend([path,path,path[two]])
        cols.extend([group(a['origin'],via),
                     group(via,np.where(two,extra,a['dest'])),
                     group(extra[two],a['dest'][two])])
        values.extend([a['route_risk'][:,j+1],a['transfer_risk'],a['transfer_risk'][two]])
    G=sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),
                        shape=(k*R,k)).tocsr()
    AD=sparse.vstack([G@D[t*k:(t+1)*k] for t in range(h)],format='csr')
    SD=np.stack([np.asarray(D[t*k:(t+1)*k].sum(axis=0)).ravel() for t in range(h)])
    return D,AD,SD

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    h,k=a['mean'].shape;q=d['factors']
    p,u1,u2,v1,v2,g,y,r=(s[key] for key in ('shares','u1','u2','v1','v2','u3','y','norm'))
    if tuple(v.shape for v in (p,u1,u2,v1,v2,g,y,r))!=((h,k,a['beta'].shape[2]),(h*k,),(h*k,),(h,),(h,),(1,),(q,),(1,)) or not all(np.isfinite(v).all() for v in (p,u1,u2,v1,v2,g,y,r)):
        return dict(passed=False,objective=0.)
    p,u1,u2,v1,v2,g,y,r=(v.astype(float,copy=False) for v in (p,u1,u2,v1,v2,g,y,r))
    peak=0.
    def le(v):
        nonlocal peak
        peak=max(peak,float(np.max(v,initial=0.)))
    for v in (p,u1,u2,v1,v2,g,r):le(-v)
    le(abs(p.sum(axis=2)-1));le(p-1)
    ix=np.full((d['stations'],d['stations']),-1,dtype=np.int32)
    ix[a['origin'],a['dest']]=np.arange(k)
    physical=p[:,:,0]*a['route_risk'][None,:,0]
    for j in range(p.shape[2]-1):
        via=a['via'][:,j]
        extra=(a['second_via'][:,j] if 'second_via' in a else np.full(k,-1))
        two=extra>=0
        first=ix[a['origin'],via]
        second=ix[via,np.where(two,extra,a['dest'])]
        third=ix[extra[two],a['dest'][two]]
        for t in range(h):
            physical[t]+=np.bincount(first,weights=p[t,:,j+1]*a['route_risk'][:,j+1],minlength=k)
            physical[t]+=np.bincount(second,weights=p[t,:,j+1]*a['transfer_risk'],minlength=k)
            physical[t]+=np.bincount(third,weights=p[t,two,j+1]*a['transfer_risk'][two],minlength=k)
    balanced=physical-(u1-u2).reshape(h,k)-(v1-v2)[:,None]-g[0]
    projected=np.bincount(a['factor'].ravel(),weights=(a['loading']*balanced.ravel()[:,None]).ravel(),minlength=q)
    # Native row residuals and physical recomputation use different sum orders.
    le(abs(projected-y))
    le(np.linalg.norm(y)-r[0])
    # A tight norm is required for the archived equality at the saved point.
    le(r[0]-np.linalg.norm(y))
    mean=a['mean'].ravel()
    obj=float((p*a['beta']*a['mean'][:,:,None]).sum()+d['rho']*np.linalg.norm(y)+
              d['local_bound']*(mean@(u1+u2))+d['period_bound']*(a['mean'].sum(1)@(v1+v2))+d['total_upper']*mean.sum()*g[0])
    return dict(passed=bool(peak<=max(1e-5,1e-8*np.linalg.norm(y))),objective=obj,max_violation=peak)
