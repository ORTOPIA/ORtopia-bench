"""Risk-aware routing under the archived finite positive-part surrogate."""
import numpy as np
from scipy import sparse
from core import csc_model




def roads(a):
    xy=a['xy']
    tail,head=(v.astype(np.int32) for v in np.nonzero(~np.eye(len(xy),dtype=bool)))
    delta=xy[head]-xy[tail]
    direction=np.where(abs(delta[:,0])>=abs(delta[:,1]),delta[:,0]<0,2+(delta[:,1]<0))
    district=(xy[tail,0]>=.5).astype(np.int32)+2*(xy[tail,1]>=.5)
    bucket=4*district+direction
    base=np.hypot(delta[:,0],delta[:,1])+a['handling'][head]
    return tail,head,bucket,base


def structure(d,a):
    _,_,cells,base=roads(a)
    n=d['customers']
    k=d['vehicles']
    cap=d['capacity']
    # For list scheduling arbitrary demands across k trucks, the last job
    # assigned to any truck starts below the average; this guarantees a packing.
    return dict(two_dimensional=bool(np.linalg.matrix_rank(a['xy']-a['xy'].mean(axis=0))==2),
                complete_noncollinear_roads=bool(len(base)==n*(n+1) and np.unique(base).size>n),
                multiple_capacity_limited_routes=bool(cap<a['demand'].sum() and cap>=a['demand'].mean()),
                capacity_feasible=bool(cap>=a['demand'].sum()/k+(k-1)/k*np.max(a['demand'])),
                nonproportional_weather=bool(np.linalg.matrix_rank(a['severity'][:,np.unique(cells)])>=3),
                heterogeneous_hinges=bool(np.ptp(a['intercept'])>.1*d['tau'] and np.all(a['demand']>0)))


def dimensions(d):
    n,k,t=d['customers'],d['vehicles'],d['scenarios']
    return (k*n*(n+1)+n+16*k+2*k*t,
            n+k*(n+2)+n*(n-1)+k-1+16*k+3*k*t)


def build(env,d,a):
    n,k,t=d['customers'],d['vehicles'],d['scenarios']
    tail,head,bucket,base=roads(a)
    m=len(base)
    edge=np.arange(k*m,dtype=np.int32).reshape(k,m)
    load=k*m+np.arange(n,dtype=np.int32)
    exposure=load[-1]+1+np.arange(16*k,dtype=np.int32).reshape(k,16)
    risk=exposure[-1,-1]+1+np.arange(k*t,dtype=np.int32).reshape(k,t)
    active=risk[-1,-1]+1+np.arange(k*t,dtype=np.int32).reshape(k,t)
    nv,nr=dimensions(d)
    R,C,V=[],[],[]

    def put(rr,cc,v=1.):
        rr,cc,v=np.broadcast_arrays(rr,cc,v)
        R.append(rr.astype(np.int32,copy=False).ravel())
        C.append(cc.astype(np.int32,copy=False).ravel())
        V.append(v.astype(float,copy=False).ravel())

    sense=np.full(nr,b'=')
    rhs=np.zeros(nr)
    outgoing=tail>0
    incoming=head>0
    for x in edge:
        put(tail[outgoing]-1,x[outgoing])
    rhs[:n]=1
    row=n
    # At most one tour per truck, including the possibility of no service.
    for x in edge:
        put(row+tail[outgoing]-1,x[outgoing])
        put(row+head[incoming]-1,x[incoming],-1)
        row+=n
        put(row,x[~outgoing])
        put(row,x[~incoming],-1)
        row+=1
        put(row,x[~outgoing])
        sense[row]=b'<'
        rhs[row]=1
        row+=1
    internal=outgoing&incoming
    src,dst=tail[internal]-1,head[internal]-1
    idx=row+np.arange(len(src),dtype=np.int32)
    Q=d['capacity']
    put(idx,load[src])
    put(idx,load[dst],-1)
    for x in edge:
        put(idx,x[internal],Q)
    sense[idx]=b'<'
    rhs[idx]=Q-a['demand'][dst]
    row+=len(src)
    for h in range(1,k):
        # Comparing customer counts suffices: a used truck uses one extra arc.
        put(row,edge[h,outgoing])
        put(row,edge[h-1,outgoing],-1)
        sense[row]=b'<'
        row+=1
    for x,z in zip(edge,exposure):
        put(row+bucket,x,base)
        put(row+np.arange(16),z,-1)
        row+=16
    trip_max=(min(n,Q//int(min(a['demand'])))+1)*max(base)
    offset=a['intercept']-d['tau']
    low=np.maximum(-offset,0.)
    high=np.maximum(trip_max*a['severity'].max(axis=1)+offset,0.)
    for z,u,h in zip(exposure,risk,active):
        idx=row+np.arange(t,dtype=np.int32)
        put(idx[:,None],z[None,:],a['severity'])
        put(idx,u,-1)
        rhs[idx]=-offset
        sense[idx]=b'<'
        idx=idx+t
        put(idx[:,None],z[None,:],-a['severity'])
        put(idx,u)
        put(idx,h,low)
        rhs[idx]=offset+low
        sense[idx]=b'<'
        idx=idx+t
        put(idx,u)
        put(idx,h,-high)
        sense[idx]=b'<'
        row+=3*t
    assert row==nr and int(active[-1,-1])+1==nv
    mat=sparse.coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(nr,nv))
    R.clear()
    C.clear()
    V.clear()
    lb=np.zeros(nv)
    ub=np.ones(nv)
    lb[load]=a['demand']
    ub[load]=Q
    ub[exposure]=trip_max
    ub[risk]=high
    types=np.full(nv,b'C')
    types[edge]=b'B'
    types[active]=b'B'
    cost=np.zeros(nv)
    cost[risk]=d['rho']/(t+1)
    model=csc_model(env,mat,cost,sense,rhs,types,ub,lb=lb)
    def reader(result):
        # Store the selected routes sparsely and check integrality before rounding.
        which,link=np.nonzero(result[edge]>.5)
        dis=max(float(abs(result[x]-np.rint(result[x])).max(initial=0)) for x in edge)
        return dict(truck=which,tail=tail[link],head=head[link],u=result[risk],
                    binary_error=np.array([dis]))
    return model,None,reader


def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n,k,t=d['customers'],d['vehicles'],d['scenarios']
    truck,left,right,u=(s[key] for key in ('truck','tail','head','u'))
    if (u.shape!=(k,t) or not np.isfinite(u).all() or not np.isfinite(s['binary_error']).all() or
            max(s['binary_error'])>1e-5 or not len(truck)==len(left)==len(right) or
            any(v.ndim!=1 or not np.issubdtype(v.dtype,np.integer) for v in (truck,left,right)) or
            any(np.any((v<0)|(v>n)) for v in (left,right)) or np.any((truck<0)|(truck>=k)) or np.any(left==right)):
        return dict(passed=False,objective=0.)
    seen=set()
    lengths=[]
    value=np.empty((k,t))
    for vehicle in range(k):
        selected=truck==vehicle
        source,target=left[selected],right[selected]
        succ=dict(zip(source.tolist(),target.tolist()))
        order=[]
        now=0
        while now in succ:
            now=succ.pop(now)
            if now==0:
                break
            if now in seen:
                return dict(passed=False,objective=0.,reason='duplicate customer')
            seen.add(now)
            order.append(now)
        if (now!=0 or succ or len(source)!=len(order)+bool(order) or
                sum(a['demand'][z-1] for z in order)>d['capacity']):
            return dict(passed=False,objective=0.,reason='invalid depot tour or capacity')
        lengths.append(len(order))
        affine=np.array(a['intercept']-d['tau'],copy=True)
        for i,j in zip(source,target):
            dx,dy=a['xy'][j]-a['xy'][i]
            direction=int(dx<0) if abs(dx)>=abs(dy) else 2+int(dy<0)
            district=int(a['xy'][i,0]>=.5)+2*int(a['xy'][i,1]>=.5)
            affine+=(np.hypot(dx,dy)+a['handling'][j])*a['severity'][:,4*district+direction]
        value[vehicle]=np.maximum(affine,0.)
    err=float(np.max(abs(value-u)))
    return dict(passed=bool(len(seen)==n and not any(np.diff(lengths)>0) and err<=1e-5),
                objective=float(value.sum()*d['rho']/(t+1)),max_violation=err)
