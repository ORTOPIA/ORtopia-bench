"""Shared depot routes with bounded scenario-specific bicycle imbalances."""
import numpy as np
from scipy import sparse
from core import csc_model




def diagnostic(d,a):
    n=len(a['target']);cost=a['cost'];q=a['q'].astype('i4');mass=a['probability'];truck=d['truck']
    rate=d['epsilon']*cost[cost>0].min()
    single_lb=np.min(np.where(cost>0,cost,np.inf),axis=1).sum()
    single_lb+=rate*mass@np.maximum(0,np.abs(q.sum(axis=1))-truck)
    solo=cost[0,1:].sum()+cost[1:,0].sum();improvement=0.
    for i in range(n):
        for j in range(i):
            loss=np.where(q[:,i]*q[:,j]>0,np.maximum(0,np.abs(q[:,i]+q[:,j])-truck),0)
            saved=cost[j+1,0]+cost[0,i+1]-cost[j+1,i+1]
            improvement=max(improvement,saved-rate*(mass@loss))
    return float(single_lb-solo),float(improvement)


def structure(d,a):
    q=a['q'];extra=a['capacity']-a['target']
    solo_better,merge_better=diagnostic(d,a)
    return dict(distinct_joint_shocks=bool(len(np.unique(q,axis=0))==len(q)),
                depot_trips_can_serve_one_station=bool(np.abs(q).max()<=d['truck']),
                station_adjustments_can_absorb_local_imbalance=bool(np.min(np.minimum(np.ceil(d['delta']*a['capacity']),np.minimum(extra,a['target'])))>=np.abs(q).max()),
                every_travel_only_optimum_has_one_tour=bool(np.all(a['cost'][1:,0,None]+a['cost'][0,None,1:]>a['cost'][1:,1:])),
                travel_only_tour_strictly_suboptimal=bool(solo_better>1e-7),
                one_trip_per_station_strictly_suboptimal=bool(merge_better>1e-7))


def build(env,d,a):
    n=len(a['target']);S=len(a['q']);src,dst=np.nonzero(a['cost']>0);E=len(src);ei=np.arange(E)
    def select(nodes):
        keep=nodes>0
        return sparse.coo_matrix((np.ones(keep.sum()),(nodes[keep]-1,ei[keep])),shape=(n,E)).tocsr()
    out,into=select(src),select(dst);off=(src>0)&(dst>0)
    pair_select=sparse.eye(E,format='csr')[off];rank=(out-into).T.tocsr()[off]
    I=sparse.eye(S,format='csr');all_arcs=sparse.eye(E,format='csr')
    region=sparse.eye(S*n,format='csr')
    mat=sparse.bmat([[into,None,None,None,None],[out,None,None,None,None],
         [n*pair_select,rank,None,None,None],
         [-d['truck']*sparse.kron(np.ones((S,1)),all_arcs),None,sparse.eye(S*E),None,None],
         [None,None,sparse.kron(I,out-into),-region,region]],format='csr')
    sense=np.r_[np.full(2*n,b'='),np.full(off.sum()+S*E,b'<'),np.full(S*n,b'=')]
    rhs=np.r_[np.ones(2*n),np.full(off.sum(),n-1),np.zeros(S*E),a['q'].ravel()]
    short=np.minimum(np.ceil(d['delta']*a['capacity']),a['target'])
    excess=np.minimum(np.ceil(d['delta']*a['capacity']),a['capacity']-a['target'])
    upper=np.r_[np.ones(E),np.full(n,n-1),np.full(S*E,d['truck']),np.tile(short,S),np.tile(excess,S)]
    rate=d['epsilon']*a['cost'][src,dst].min();pen=np.repeat(a['probability'],n)*rate
    c=np.r_[a['cost'][src,dst],np.zeros(n+S*E),pen,pen]
    model=csc_model(env,mat,c,sense,rhs,np.r_[np.full(E,b'B'),np.full(len(c)-E,b'C')],ub=upper);model.Params.Method=1
    def reader(raw):
        if np.max(np.abs(raw[:E]-np.rint(raw[:E])))>1.1e-5:raise ValueError('Fractional route')
        j=E+n;f=raw[j:j+S*E].reshape(S,E);sv=raw[j+S*E:].reshape(2,S,n)
        return dict(route=raw[:E]>.5,flow=f,minus=sv[0],plus=sv[1])
    return model,None,reader


def verify(d,a,s):
    src,dst=np.nonzero(a['cost']>0);selected=s['route'];n=len(a['target'])
    f=s['flow'];minus=s['minus'];plus=s['plus'];tol=1e-5
    chosen=np.flatnonzero(selected);rn=src[chosen];cn=dst[chosen]
    indeg=np.bincount(cn,minlength=n+1);outdeg=np.bincount(rn,minlength=n+1)
    ok=(np.all(indeg[1:]==1) and np.all(outdeg[1:]==1) and indeg[0]==outdeg[0])
    covered=set();next_stop={int(i):int(j) for i,j in zip(rn,cn) if i}
    for last in cn[rn==0]:
        while last and last not in covered:
            covered.add(last);last=next_stop.get(last,-1)
            if last<0:break
        if last!=0:ok=False
    ok=ok and len(covered)==n and np.min(f)>=-tol and np.all(f<=d['truck']*selected+tol)
    for j in range(1,n+1):
        balance=f[:,src==j].sum(axis=1)-f[:,dst==j].sum(axis=1)
        ok=ok and np.allclose(balance,a['q'][:,j-1]+minus[:,j-1]-plus[:,j-1],rtol=0,atol=tol)
    allowed=np.ceil(d['delta']*a['capacity'])
    ok=ok and np.min(minus)>=-tol and np.min(plus)>=-tol and np.all(minus<=np.minimum(allowed,a['target'])+tol) and np.all(plus<=np.minimum(allowed,a['capacity']-a['target'])+tol)
    distance=a['cost'][rn,cn].sum();units=a['probability']@(minus+plus).sum(axis=1)
    value=distance+d['epsilon']*a['cost'][src,dst].min()*units
    return dict(passed=bool(ok),objective=float(value),depot_departures=int(outdeg[0]),expected_inventory_deviation=float(units))
