"""Primal lifted-dynamics replay and rational global QP minorant with spacing prices."""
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
    if not h['all_stages_certified']:raise ValueError('Uncertified human chance constraint')
    return F(cost,D**2),h


def lower(d,a,v,D,price):
    x,dt,lead,adj=terms(d,a,v,D);n,m=v.shape;n-=1
    if price.dtype.kind not in 'iu' or price.shape!=(n,m-1) or price.min()<0 or price.max()>4*D:raise ValueError('Invalid AV spacing multipliers')
    lam=price.astype('i8');r,q,b=d['weights']
    val=16*r*dot(dt,dt)+q*dot(lead,lead)+b*dot(adj,adj)-dot(lam,gaps(d,a,x,D))
    grad=(32*r)*dt;grad[:-1]-=(32*r)*dt[1:]
    grad[:,0]+=2*q*lead;grad[:,:-1]-=2*b*adj;grad[:,1:]+=2*b*adj
    cum=np.cumsum(lam[:0:-1],axis=0,dtype='i8')[::-1]
    grad[:-1,:-1]-=cum;grad[:-1,1:]+=cum
    # ||x||² <= N(N+1)/2 * ||Dx||² for perturbations with fixed x(0).
    # Minimizing the linearized Lagrangian plus this quadratic gives a bound
    # for every feasible trajectory, including its nonlinear trained human dynamics.
    residual=dot(grad,grad)
    return F(val,D**2)-F(residual*n*(n+1),128*r*D**2)


def replay_lower(d,a,v,D,price):
    x,_,_,_=terms(d,a,v,D);n,m=d['horizon'],d['platoon_size']
    if price.shape!=(n,m-1) or price.dtype.kind not in 'iu' or price.min()<0 or price.max()>4*D:raise ValueError('Invalid rational dual prices')
    R,Q,B=d['weights'];val=0;res=0
    gap=(-np.diff(a['position'].astype('i8'))-256*d['safe_distance'])*(D//64)
    future=price.sum(axis=0,dtype='i8')
    for t in range(1,n+1):
        y=x[t];prev=x[t-1];diff=y-prev;side=y[:-1]-y[1:];err=int(y[0])-int(a['reference'][t-1])*(D//64)
        lam=price[t-1].astype('i8');gap=gap+prev[:-1]-prev[1:];future-=lam
        val+=16*R*dot(diff,diff)+Q*err**2+B*dot(side,side)-dot(lam,gap)
        temp=32*R*(diff if t==n else diff+y-x[t+1])
        temp[0]+=2*Q*err;force=2*B*side-future;temp[:-1]+=force;temp[1:]-=force;res+=dot(temp,temp)
    return F(val,D**2)-F(n*(n+1)*res,128*R*D**2)
