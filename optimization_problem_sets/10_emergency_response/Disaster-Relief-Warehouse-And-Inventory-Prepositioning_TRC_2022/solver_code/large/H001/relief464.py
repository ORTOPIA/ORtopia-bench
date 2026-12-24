"""P0464 full moment-constrained DRO on a relief corridor, with exact endpoint projection."""
import numpy as np
from scipy import sparse
from core import csc_model




def endpoint_indices(d):
    n,t,e=d['sites'],d['items'],d['roads']
    base=n;block=np.arange(n*t,dtype='int32').reshape(n,t)
    demand=base+block;purchase=base+n*t+block;survival=base+2*n*t+np.arange(n,dtype='int32')
    road=base+2*n*t+n+np.arange(e,dtype='int32')
    return demand,purchase,survival,road


def catalog(d,a):
    n,t,e=d['sites'],d['items'],d['roads'];src,dst=a['road'].T;k=len(a['mean'])
    D,P,R,V=endpoint_indices(d);pieces=[]
    for mask in range(1<<n):
        q=(mask>>np.arange(n))&1
        hit=q.astype(bool);down=hit[src]|hit[dst]
        active=np.r_[D[hit].ravel(),P[hit].ravel(),R[hit],V[down]]
        num=1<<len(active);rows=np.arange(num,dtype='int32')[:,None]
        z=np.full((num,k),-1,dtype='int8')
        z[:,:n]=q;z[:,active]=(rows>>np.arange(len(active)))&1
        pieces.append(z)
    return np.concatenate(pieces)


def physical(d,a,Z):
    n=d['sites'];q=Z[:,:n].astype(bool);D,P,R,V=endpoint_indices(d);src,dst=a['road'].T
    def at(index,low,high):return low+(high-low)*np.maximum(0,Z[:,index])
    demand=q[:,:,None]*at(D,a['demand_lo'],a['demand_hi'])
    purchase=q[:,:,None]*at(P,a['procure_lo'],a['procure_hi'])
    survival=np.where(q,at(R,a['rho_lo'],a['rho_hi']),1)
    limit=np.where(q[:,src]|q[:,dst],at(V,a['road_lo'],a['road_hi']),a['nominal'])
    return demand,purchase,survival,limit


def structure(d,a):
    n,t=d['sites'],d['items'];lohi=[('demand_lo','demand_hi'),('procure_lo','procure_hi'),('rho_lo','rho_hi'),('road_lo','road_hi')]
    out=dict(all_candidates_have_finite_capacity=bool(np.all(a['space']>0) and np.all(a['opening']>0)),
             full_support_intervals=bool(all(np.all(a[lo]<a[hi]) for lo,hi in lohi) and np.all(a['road_hi']<a['nominal']) and np.all(a['rho_hi']<1)),
             interior_moments=bool(np.all((a['mean']>0)&(a['mean']<1))),
             connected_relief_corridor=bool(np.array_equal(a['road'],np.array([(i,i+1) for i in range(n-1)]))),
             feasible_cost_order=bool(np.all(a['unmet']>a['buy']) and np.all(a['buy']>a['acquire']) and np.all(a['hold']>0)),
             no_answers_in_inputs=not any(k in a for k in ('solution','policy','start','worst_distribution')))
    if n>=3:
        out.update(no_two_atom_law_can_match_hit_means=len(set(a['mean'][:n]))>=3,
                   multiple_items_share_storage_and_roads=bool(t>1 and np.all(a['volume']>0) and np.all(a['handling']>0)),
                   high_demands_exceed_local_warehouse_space=bool(np.all(a['demand_hi']@a['volume']>a['space'])))
    return out


def dimensions(d,a,Z):
    S=len(Z);n,t,e=d['sites'],d['items'],d['roads'];k=len(a['mean'])
    return n+n*t+1+k+(k-n)+S*(n*t+e*t), n+(k-n)+S*(e+3*n*t+1)


def matrix(d,a,Z):
    n,t,e=d['sites'],d['items'],d['roads'];S=len(Z);k=len(a['mean'])
    v=0
    def alloc(shape):
        nonlocal v
        size=int(np.prod(shape));ids=np.arange(v,v+size,dtype='int32').reshape(shape);v+=size;return ids
    opening=alloc((n,));stock=alloc((n,t));delta=alloc((1,));lam=alloc((k,));neg=alloc((k-n,))
    flow=alloc((S,e,t));cost=alloc((S,n,t))
    ids=dict(opening=opening,stock=stock,delta=delta,moment_price=lam,inactive_price=neg,flow=flow,local_cost=cost)
    lb=np.zeros(v);ub=np.full(v,1e100);types=np.full(v,b'C',dtype='S1')
    ub[opening]=1;types[opening]=b'B';lb[delta]=-1e100;lb[lam]=-1e100;lb[neg]=-1e100;ub[neg]=0
    obj=np.zeros(v);obj[opening]=a['opening'];obj[stock]=a['acquire'];obj[lam]=a['mean'];obj[delta]=1
    rhs=[];sign=[];mats=[]
    def add(rows,b,*terms):
        rr=[];cc=[];vv=[]
        for r,c,val in terms:
            r,c,val=np.broadcast_arrays(r,c,val);rr.append(r.ravel());cc.append(c.ravel());vv.append(val.ravel())
        b=np.broadcast_to(b,(rows,))
        x=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rows,v)).tocsr()
        x.eliminate_zeros();mats.append(x);rhs.append(b);sign.append(np.full(rows,b'<',dtype='S1'))
    sr=np.arange(n,dtype='int32')
    add(n,0,(sr[:,None],stock,a['volume']),(sr,opening,-a['space']))
    rr=np.arange(k-n,dtype='int32')
    add(k-n,0,(rr,neg,1),(rr,lam[n:],-1))
    demand,purchase,survival,road=physical(d,a,Z)
    rid=np.arange(S*e,dtype='int32').reshape(S,e)
    add(S*e,road.ravel(),(rid[:,:,None],flow,a['handling']))
    rid=np.arange(S*n*t,dtype='int32').reshape(S,n,t);src,dst=a['road'].T
    # Net need = demand - surviving stock - imports + exports; its exact recourse
    # cost is the max of holding, procurement and residual-shortage affine pieces.
    for slope,offset in ((-a['hold'],0),(a['buy'],0),(a['unmet'],-(a['unmet']-a['buy'])*purchase)):
        parts=[(rid,cost,-1),(rid,stock,-survival[:,:,None]*slope),
               (rid[:,src,:],flow,slope),(rid[:,dst,:],flow,-slope)]
        add(S*n*t,(-slope*demand-offset).ravel(),*parts)
    sr=np.arange(S,dtype='int32');r1,c1=np.nonzero(Z==1);r0,c0=np.nonzero(Z<0)
    add(S,0.,(sr,delta,-1),(sr[:,None,None],cost,1),(sr[:,None,None],flow,a['trans']),
        (r1,lam[c1],-1),(r0,neg[c0-n],-1))
    return sparse.vstack(mats,format='csr'),obj,np.concatenate(sign),np.concatenate(rhs),types,lb,ub,ids


def build(env,d,a):
    Z=catalog(d,a);A,c,s,b,vt,lb,ub,ids=matrix(d,a,Z)
    model=csc_model(env,A,c,s,b,vt,lb=lb,ub=ub)
    return model,None,lambda x:{name:x[idx] for name,idx in ids.items()}


def verify(d,a,s):
    bad=dict(passed=False);Z=catalog(d,a);n,t,e=d['sites'],d['items'],d['roads'];S=len(Z);k=len(a['mean']);tol=3e-5
    shapes=dict(opening=(n,),stock=(n,t),delta=(1,),moment_price=(k,),inactive_price=(k-n,),flow=(S,e,t),local_cost=(S,n,t))
    if any(name not in s or s[name].shape!=shape or not np.isfinite(s[name]).all() for name,shape in shapes.items()):return bad
    op,stock,delta,lam,neg,flow,cost=(np.asarray(s[name]) for name in shapes)
    if np.any(np.abs(op-np.rint(op))>1e-5) or np.any((op< -tol)|(op>1+tol)) or np.any(stock< -tol) or np.any(stock@a['volume']>a['space']*op+tol):return bad
    if np.any(neg>np.minimum(0,lam[n:])+tol) or np.any(flow< -tol):return bad
    demand,purchase,survival,road=physical(d,a,Z)
    if np.any(flow@a['handling']>road+tol):return bad
    balance=demand-stock[None,:,:]*survival[:,:,None]
    for edge,(i,j) in enumerate(a['road']):
        balance[:,i]+=flow[:,edge];balance[:,j]-=flow[:,edge]
    procure=np.minimum(np.maximum(balance,0),purchase);short=np.maximum(balance-procure,0);excess=np.maximum(-balance,0)
    physical_cost=procure*a['buy']+short*a['unmet']+excess*a['hold']
    if np.any(cost+tol<physical_cost):return bad
    budget=delta[0]+(Z==1)@lam+(Z[:,n:]<0)@neg
    used=cost.sum(axis=(1,2))+(flow*a['trans']).sum(axis=(1,2))
    if np.any(budget+tol<used):return bad
    objective=a['opening']@op+(stock*a['acquire']).sum()+a['mean']@lam+delta[0]
    return dict(passed=True,objective=float(objective),verified_damage_states=len(Z),covered_joint_vertices=1<<k,open_warehouses=int(np.rint(op).sum()))
