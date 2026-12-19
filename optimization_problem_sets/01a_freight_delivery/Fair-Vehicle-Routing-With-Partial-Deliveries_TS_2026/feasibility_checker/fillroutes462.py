"""P0462 registered large-instance feasibility checks."""

from fractions import Fraction
from functools import lru_cache
import numpy as np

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
