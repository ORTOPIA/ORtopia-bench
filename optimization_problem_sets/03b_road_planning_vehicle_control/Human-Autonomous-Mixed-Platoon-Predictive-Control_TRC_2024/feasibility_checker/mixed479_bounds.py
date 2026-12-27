"""P0479 registered large-instance feasibility checks."""

from fractions import Fraction as F
import numpy as np
from mixed479_exact import human

def dot(x,y):
    x=x.reshape(-1);y=y.reshape(-1)
    limit=int(np.abs(x).max(initial=0))*int(np.abs(y).max(initial=0))
    if limit==0:return 0
    block=min(len(x),(2**61)//limit)
    if not block:return sum(int(a)*int(b) for a,b in zip(x,y))
    return sum(int(x[k:k+block]@y[k:k+block]) for k in range(0,len(x),block))

def terms(d,a,v,D):
    if (not isinstance(D,int) or D<64 or D>1<<24 or D%64 or v.dtype.kind!='i' or v.shape!=(d['horizon']+1,d['platoon_size'])
            or np.any(np.abs(v.astype('i8'))>96*D) or not np.array_equal(v[0],a['initial'].astype('i8')*(D//64))):
        raise ValueError('Invalid dyadic trajectory')
    x=v.astype('i8');dt=np.diff(x,axis=0);lead=x[1:,0]-a['reference'].astype('i8')*(D//64);neighbor=np.diff(x[1:],axis=1)
    return x,dt,lead,neighbor

def gaps(d,a,x,D):
    # Four times the true AV spacing surplus, measured in units 1/D.
    initial=-np.diff(a['position'].astype('i8'))*(D//64)-4*d['safe_distance']*D
    return initial+np.cumsum(-np.diff(x[:-1],axis=1),axis=0,dtype='i8')

def primal(d,a,v,D,post=None):
    x,dt,lead,adj=terms(d,a,v,D)
    r,q,b=d['weights'];cost=16*r*dot(dt,dt)+q*dot(lead,lead)+b*dot(adj,adj)
    surplus=gaps(d,a,x,D)
    if (x.min()<D*d['minimum_speed'] or x.max()>D*d['maximum_speed'] or 4*dt.min()<D*d['min_acceleration'] or 4*dt.max()>D*d['max_acceleration']
            or (-np.diff(a['position'].astype('i8'))<256*d['safe_distance']).any() or surplus.min()<0):raise ValueError('AV dynamics, limits or safety row failed')
    h=human(d,x[:,-1],D,post)
    if h['certainly_violated_stages']:
        raise ValueError(f"Human chance constraint violated at {h['certainly_violated_stages']} stages even using optimistic bounds")
    if not h['all_stages_certified']:
        raise ArithmeticError(f"Human chance constraint unresolved at {h['uncertified_stages']} stages; no violation certified")
    return F(cost,D**2),h
