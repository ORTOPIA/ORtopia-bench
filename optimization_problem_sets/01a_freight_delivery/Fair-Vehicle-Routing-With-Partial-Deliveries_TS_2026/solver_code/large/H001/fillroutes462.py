"""Directed routing under the paper's IID stochastic collective fill criterion."""
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy import sparse
from core import csc_model


@lru_cache(maxsize=64)
def fill_certificate(support, weights, capacity, target):
    """Bracket the paper's allocation recursion without assuming divisible units."""
    law=[(d,Fraction(w,sum(weights))) for d,w in zip(support,weights)]
    goal=Fraction(target)
    # Serving an integral amount gives a feasible policy for both allocation domains.
    prev=[sum(p*min(Fraction(q,d),1) for d,p in law) for q in range(capacity+1)]
    # Dropping the unit-fill cap and allowing fractional allocations upper-bounds
    # the whole value function by q*g. Equalizing x/d and g*(q-x) yields this
    # recursion even when the two upper-bound lines intersect outside the domain.
    g=sum(p/d for d,p in law)
    for k in range(1,capacity+2):
        next_g=sum(p*g/(1+d*g) for d,p in law)
        if prev[-1]>=goal and capacity*next_g<goal:
            return k,prev[-1],capacity*next_g
        if prev[-1]<goal:
            break
        prev=[sum(p*max(min(Fraction(x,d),prev[q-x]) for x in range(min(d,q)+1))
                  for d,p in law) for q in range(capacity+1)]
        g=next_g
    raise ValueError('The fill-rate brackets did not classify the limiting route lengths')


def limit(d):
    return fill_certificate(tuple(d['demand_support']),tuple(d['probability_weights']),
                            d['capacity'],d['target_fill'])


def travel(dx,dy):
    # The support function of a triangle gives a directed metric on the plane.
    return np.maximum.reduce((2*dx+dy,-dx+2*dy,-dx-2*dy))




def structure(d,a):
    n=d['customers'];k,lower,upper=limit(d)
    x,y,cost=a['x'],a['y'],a['cost']
    # A complete feasible cover by routes with capacity for k stops. This cover
    # is only used to check structure; it is never passed to the optimizer.
    stripe=x[1:]//max(1,16000//max(1,int(np.sqrt(n/k))))
    order=np.lexsort((np.where(stripe%2,y[1:],-y[1:]),stripe))+1
    boundary=np.arange(0,n,k)
    ends=np.minimum(boundary+k,n)-1
    following=np.ones(n-1,dtype=bool)
    following[ends[:-1]]=False
    value=int(cost[0,order[boundary]].sum()+cost[order[ends],0].sum()
              +cost[order[:-1][following],order[1:][following]].sum())
    dx=x[1:]-x[0];dy=y[1:]-y[0]
    two_stop_sum=int((travel(dx,dy)+travel(-dx,-dy)).sum())
    return dict(unique_locations=len(np.unique(np.column_stack((x,y)),axis=0))==n+1,
                complete_non_ring_graph=int(np.count_nonzero(cost))==n*(n+1),
                asymmetric_costs=bool(np.any(cost!=cost.T)),
                uncertain_partial_fills=(d['capacity']>max(d['demand_support']) and len(d['demand_support'])>2),
                capacity_classified=(k>=3 and lower>=Fraction(d['target_fill'])>upper),
                longer_routes_economically_relevant=bool(n<100 or 2*value<two_stop_sum))


def arc_index(n):
    u=np.repeat(np.arange(n+1,dtype='i4'),n)
    v=np.tile(np.arange(n,dtype='i4'),n+1)
    v+=v>=u
    return u,v


def build(env,d,a):
    n=d['customers'];k=limit(d)[0];u,v=arc_index(n)
    e=len(u);i=np.arange(e,dtype='i4');out=u!=0;inc=v!=0;both=out&inc
    h=np.arange(np.count_nonzero(both),dtype='i4')+2*n
    rows=np.concatenate([u[out]-1,n+v[inc]-1,h,h,h])
    cols=np.concatenate([i[out],i[inc],i[both],e+u[both]-1,e+v[both]-1])
    coefficients=np.r_[np.ones(2*n*n),np.full(len(h),k),np.ones(len(h)),-np.ones(len(h))]
    mat=sparse.coo_matrix((coefficients,(rows,cols)),shape=(2*n+len(h),e+n))
    model=csc_model(env,mat,np.r_[a['cost'][u,v],np.zeros(n)],
                    np.r_[np.full(2*n,b'='),np.full(len(h),b'<')],
                    np.r_[np.ones(2*n),np.full(len(h),k-1)],
                    np.r_[np.full(e,b'B'),np.full(n,b'C')],
                    ub=np.r_[np.ones(e),np.full(n,k)],lb=np.r_[np.zeros(e),np.ones(n)])
    def read(solution):
        edge=np.flatnonzero(solution[:e]>.5)
        return {'tail':u[edge],'head':v[edge]}
    return model,None,read


def verify(d,a,solution):
    n=d['customers'];k=limit(d)[0]
    u,v=solution['tail'],solution['head']
    if (u.shape!=v.shape or u.ndim!=1 or np.any(u<0) or np.any(v<0) or
            np.any(u>n) or np.any(v>n) or np.any(u==v)):
        return dict(passed=False,objective=0)
    if not (np.all(np.bincount(u,minlength=n+1)[1:]==1) and np.all(np.bincount(v,minlength=n+1)[1:]==1)):
        return dict(passed=False,objective=0)
    successor=np.empty(n+1,dtype='i4');successor[u[u!=0]]=v[u!=0]
    visited=np.zeros(n+1,dtype=bool);routes=v[u==0]
    for first in routes:
        i=first;length=0
        while i and not visited[i] and length<k:
            visited[i]=True;length+=1;i=successor[i]
        if i:
            return dict(passed=False,objective=0)
    return dict(passed=bool(np.all(visited[1:])),objective=int(a['cost'][u,v].sum()),routes=len(routes),
                maximum_admissible_stops=k)
