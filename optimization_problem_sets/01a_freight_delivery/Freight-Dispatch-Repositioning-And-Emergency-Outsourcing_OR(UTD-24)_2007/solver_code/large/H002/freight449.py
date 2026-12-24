"""Exact one-epoch dispatch with observed load caps and a supplied convex fleet continuation."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    dist=np.linalg.norm(a['coordinates'][:,None,:]-a['coordinates'][None,:,:],axis=2)
    usable=a['demand'].sum(axis=2)>0
    distcut=np.quantile(dist[usable],.65)
    far=a['loaded_cost'][(dist>=distcut)&usable]
    return dict(nontrivial_source_supplies=bool(np.all(a['supply']>0)),
                scarce_source_supply=bool(np.all(a['supply']<a['demand'].sum(axis=(1,2)))),
                all_destinations_share_fleet=bool(np.all(usable.sum(axis=1)==d['locations']-1)),
                profitable_long_lanes=bool(far.min()<0),
                distinct_station_values=bool(np.all(np.diff(a['slope'],axis=1)>0) and np.unique(a['slope'],axis=0).shape[0]==d['locations']),
                continuation_covers_full_fleet=bool(np.sum(a['width'])==a['supply'].sum()))


def layout(a):
    n=len(a['supply'])
    i,j,k=np.nonzero(a['demand'])
    origin=np.r_[np.repeat(np.arange(n),n),i].astype('i4')
    dest=np.r_[np.tile(np.arange(n),n),j].astype('i4')
    return origin,dest,np.r_[a['empty_cost'].ravel(),a['loaded_cost'][i,j,k]],a['demand'][i,j,k]


def build(env,d,a):
    n=d['locations'];origin,dest,dispatch,demand=layout(a)
    edges=len(origin);units=len(a['width']);stock=edges+np.arange(n,dtype='i4')
    e=np.arange(edges,dtype='i4');z=edges+n+np.arange(n*units,dtype='i4')
    rr=np.r_[origin,n+dest,n+np.arange(n),2*n+np.arange(n),2*n+np.repeat(np.arange(n),units),
             3*n+np.arange(len(demand)+len(z))].astype('i4')
    cc=np.r_[e,e,stock,stock,z,e[n*n:],z].astype('i4')
    values=np.r_[np.ones(2*edges),-np.ones(n),np.ones(n),-np.ones(len(z)),np.ones(len(demand)+len(z))]
    nrow=3*n+len(demand)+len(z);ncol=edges+n+len(z)
    matrix=sparse.coo_matrix((values,(rr,cc)),shape=(nrow,ncol)).tocsc()
    del rr,cc,values
    model=csc_model(env,matrix,np.r_[dispatch,np.zeros(n),a['slope'].ravel()],
                    np.r_[np.full(3*n,b'='),np.full(nrow-3*n,b'<')],
                    np.r_[a['supply'],np.zeros(2*n),demand,np.tile(a['width'],n)],np.full(ncol,b'C'))
    # With integer capacities and supply the node-arc flow LP is integral.
    # Bounds are the actual observed per-lane loads in the printed Eq. 15.
    model.Params.Method=1
    def read(raw):
        out=dict(dispatch=raw[:edges],stock=raw[stock],segments=raw[z].reshape(n,units),
                 claims_optimal=np.asarray(int(model.Status==2),dtype='i4'))
        if model.Status==2:
            out['node_dual']=np.rint(np.asarray(model.getAttr('Pi')[:3*n])).astype('i8')
        return out
    return model,None,read


def verify(d,a,s):
    n=d['locations'];origin,dest,cost,cap=layout(a)
    x=np.asarray(s['dispatch']);r=np.asarray(s['stock']);z=np.asarray(s['segments'])
    if x.shape!=(len(cost),) or r.shape!=(n,) or z.shape!=a['slope'].shape:
        return dict(passed=False,objective=0.)
    if any(not np.isfinite(v).all() or np.max(np.abs(v-np.rint(v)))>1.e-5 for v in (x,r,z)):
        return dict(passed=False,objective=0.)
    x,r,z=(np.rint(v).astype('i8') for v in (x,r,z))
    out=np.zeros(n,dtype='i8');incoming=np.zeros_like(out)
    np.add.at(out,origin,x);np.add.at(incoming,dest,x)
    valid=(np.min(x)>=0 and np.min(z)>=0 and np.min(r)>=0 and np.all(x[n*n:]<=cap)
           and np.all(z<=a['width']) and np.array_equal(out,a['supply'])
           and np.array_equal(r,incoming) and np.array_equal(r,z.sum(axis=1)))
    objective=int(x@cost+(z*a['slope']).sum())
    info=dict(passed=bool(valid),objective=objective)
    if int(s['claims_optimal']):
        dual=np.asarray(s['node_dual'])
        if dual.shape!=(3*n,) or dual.dtype.kind!='i':return dict(passed=False,objective=objective)
        u,v,w=dual.reshape(3,n)
        red=cost.astype('i8')-u[origin]-v[dest]
        rs=a['slope']+w[:,None]
        # Lagrange relaxation of the balance equations, with all capacity
        # bounds retained. Each bounded flow independently contributes
        # upper_capacity*min(0,reduced_cost); an unbounded arc requires rc>=0.
        finite=np.all(red[:n*n]>=0) and np.all(v-w>=0)
        lower=int(u@a['supply']+np.minimum(red[n*n:],0)@cap
                  +(np.minimum(rs,0)*a['width']).sum())
        info.update(passed=bool(valid and finite and lower==objective),global_integer_certificate=bool(valid and finite and lower==objective),
                    integer_lower_bound=lower,integer_upper_bound=objective)
    return info
