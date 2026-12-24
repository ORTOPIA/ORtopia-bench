"""Robust route-share counterpart with correlated travel demand and cross-route exposure."""
import numpy as np
from scipy import sparse
from core import csc_model




def matrices(d,a):
    h,k=a['mean'].shape
    n=h*k
    q=d['factors']
    D=sparse.csr_matrix((a['loading'].ravel(),a['factor'].ravel(),np.arange(0,3*n+1,3,dtype=np.int32)),shape=(n,q))
    N=d['stations']
    def group(i,j):
        return i*(N-1)+j-(j>i)
    # Path row r=0 uses its own market. Each transfer row responds to demand
    # on both actual OD legs of the chosen transfer, with unequal load factors.
    g=np.arange(k,dtype=np.int32)
    g1=group(a['origin'][:,None],a['via'])
    g2=group(a['via'],a['dest'][:,None])
    ids=np.empty((k,5),dtype=np.int32)
    ids[:,0]=g
    ids[:,1::2]=g1;ids[:,2::2]=g2
    coef=np.empty((k,5))
    coef[:,0]=a['route_risk'][:,0]
    coef[:,1::2]=a['route_risk'][:,1:]
    coef[:,2::2]=a['transfer_risk'][:,None]
    G=sparse.csr_matrix((coef.ravel(),ids.ravel(),np.r_[0,np.cumsum(np.tile([1,2,2],k),dtype=np.int32)]),shape=(k*3,k))
    AD=sparse.vstack([G@D[t*k:(t+1)*k] for t in range(h)],format='csr')
    SD=np.stack([np.asarray(D[t*k:(t+1)*k].sum(axis=0)).ravel() for t in range(h)])
    return D,AD,SD


def structure(d,a):
    h,k=a['mean'].shape
    limit=d['local_bound']*a['mean'].ravel()
    return dict(distinct_market_itineraries=bool(len(set(zip(a['origin'].tolist(),a['dest'].tolist())))==k and np.all(a['via'][:,0]!=a['via'][:,1])),
                competing_cross_market_risks=bool(np.all(a['via']!=a['origin'][:,None]) and np.all(a['via']!=a['dest'][:,None]) and np.ptp(a['route_risk'])>.5),
                correlated_signed_shocks=bool(np.any(a['loading']<0) and np.any(a['loading']>0) and np.unique(a['factor']).size>=7),
                binding_box_directions=bool(np.all(d['rho']*np.linalg.norm(a['loading'],axis=1)>limit)),
                nonredundant_period_and_total_bounds=bool(0<d['total_upper']<d['period_bound']<d['local_bound'] and h>1),
                mixed_nominal_path_preferences=bool(np.unique(np.argmin(a['beta'],axis=2)).size==3))


def dimensions(d,a):
    h,k=a['mean'].shape
    n=h*k
    return 5*n+2*h+2+d['factors'],n+d['factors']+1


def build(env,d,a):
    h,k=a['mean'].shape
    n=h*k;q=d['factors']
    D,AD,SD=matrices(d,a)
    # Rows (28g) after substituting (28b)-(28f). Columns are p, u1, u2,
    # v1, v2, u3, residual y1 and its nonnegative Euclidean norm epigraph.
    core_eq=sparse.hstack((AD.T,-D.T,D.T,-SD.T,SD.T,-SD.sum(0)[:,None],-sparse.eye(q),sparse.csc_matrix((q,1))),format='csr')
    width=core_eq.shape[1]
    nominal=sparse.csr_matrix((np.ones(3*n),np.arange(3*n,dtype=np.int32),np.arange(0,3*n+1,3,dtype=np.int32)),shape=(n,width))
    mat=sparse.vstack((nominal,core_eq),format='csr')
    del AD,D,core_eq,nominal
    mean=a['mean'].ravel()
    day=a['mean'].sum(axis=1)
    price=(a['mean'][:,:,None]*a['beta']).ravel()
    obj=np.r_[price,d['local_bound']*mean,d['local_bound']*mean,d['period_bound']*day,d['period_bound']*day,d['total_upper']*mean.sum(),np.zeros(q),d['rho']]
    ub=np.full(width,1e100);ub[:3*n]=1
    lb=np.zeros(width);lb[-q-1:-1]=-1e100
    model=csc_model(env,mat,obj,np.full(n+q,b'='),np.r_[np.ones(n),np.zeros(q)],np.full(width,b'C'),ub,lb=lb)
    # The frozen reference uses a norm equality. Its strictly positive
    # objective coefficient makes the convex Lorentz epigraph exact at optimum.
    ix=np.arange(width-q-1,width,dtype=np.int32)
    Q=sparse.coo_matrix((np.r_[np.ones(q),-1.],(ix,ix)),shape=(width,width)).tocsr()
    model.addMQConstr(Q,None,'<',0.)
    model.Params.BarQCPConvTol=1e-9
    def reader(x):
        return dict(shares=x[:3*n].reshape(h,k,3),u1=x[3*n:4*n],u2=x[4*n:5*n],
                    v1=x[5*n:5*n+h],v2=x[5*n+h:5*n+2*h],u3=x[-q-2:-q-1],y=x[-q-1:-1],norm=x[-1:])
    return model,None,reader


def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    h,k=a['mean'].shape;q=d['factors']
    p,u1,u2,v1,v2,g,y,r=(s[key] for key in ('shares','u1','u2','v1','v2','u3','y','norm'))
    if tuple(v.shape for v in (p,u1,u2,v1,v2,g,y,r))!=((h,k,3),(h*k,),(h*k,),(h,),(h,),(1,),(q,),(1,)) or not all(np.isfinite(v).all() for v in (p,u1,u2,v1,v2,g,y,r)):
        return dict(passed=False,objective=0.)
    peak=0.
    def le(v):
        nonlocal peak
        peak=max(peak,float(np.max(v,initial=0.)))
    for v in (p,u1,u2,v1,v2,g,r):le(-v)
    le(abs(p.sum(axis=2)-1));le(p-1)
    ix=np.full((d['stations'],d['stations']),-1,dtype=np.int32)
    ix[a['origin'],a['dest']]=np.arange(k)
    physical=p[:,:,0]*a['route_risk'][None,:,0]
    for j in range(2):
        first=ix[a['origin'],a['via'][:,j]]
        second=ix[a['via'][:,j],a['dest']]
        for t in range(h):
            physical[t]+=np.bincount(first,weights=p[t,:,j+1]*a['route_risk'][:,j+1],minlength=k)
            physical[t]+=np.bincount(second,weights=p[t,:,j+1]*a['transfer_risk'],minlength=k)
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
