"""Heterogeneous adverse-event contracts with a common resource and zonal capacity."""
import numpy as np
from scipy import sparse
from core import csc_model
B=2**20




def zone(d):return np.arange(d['agents'],dtype='i4')//d['agents_per_zone']


def structure(d,a):
    n=d['agents'];b=a['beta_numerator'];qq=d['flow_ticks'];z=zone(d)
    zero_floor=float(b.min()/B-d['agent_revenue']/d['rho'])
    return dict(positive_mandatory_payment_lower=zero_floor>0,heterogeneous_effort_tradeoffs=len(np.unique(b))==n,
       positive_effort_and_shirking_rates=bool(np.all(a['effort_reduction8']>0)) and d['lambda_effort']>0,
       active_points_needed=int(np.ceil(qq/a['point_capacity_ticks'].max()))>1,
       regional_caps_nonredundant=bool(np.any(np.bincount(z,weights=a['point_capacity_ticks'])>a['zone_capacity_ticks'])),
       single_shared_unit=bool(a['zone_capacity_ticks'].sum()>qq),bounded_promises=bool(np.all(a['promise_ceiling_ticks']>0)))


def build(env,d,a):
    n=d['agents'];z=d['zones'];i=np.arange(n,dtype='i4');region=zone(d);x=i;h=i+n;w=i+2*n;total=d['flow_ticks']
    # Exact necessary first-state constraints of EVERY predictable, continuous-time
    # contract. The separate physical search evaluates complete admissible policies.
    row=np.r_[np.zeros(n,'i4'),1+region,1+z+i,1+z+i,1+z+n+i,1+z+n+i]
    col=np.r_[x,x,h,x,w,h];coef=np.r_[np.ones(3*n),-a['beta_numerator']/B,np.ones(n),-np.ones(n)]
    mat=sparse.coo_matrix((coef,(row,col)),shape=(1+z+2*n,3*n)).tocsr()
    rhs=np.r_[n,a['zone_capacity_ticks']*(n/total),np.zeros(2*n)]
    sense=np.r_[np.full(1,b'='),np.full(z,b'<'),np.full(2*n,b'>')]
    upper=np.r_[a['point_capacity_ticks']*(n/total),np.full(n,np.inf),a['promise_ceiling_ticks']*(n/total)]
    model=csc_model(env,mat,np.r_[np.zeros(2*n),-np.ones(n)/n],sense,rhs,np.full(3*n,b'C'),ub=upper,maximize=True)
    model.ObjCon=6;model.Params.Method=1;model.update()
    return model,None,lambda raw:dict(n_times_initial_resource=raw[x],n_times_jump=raw[h],n_times_promise=raw[w])


def verify(d,a,sol):
    n=d['agents'];x,h,w=[np.asarray(sol[s]) for s in ('n_times_initial_resource','n_times_jump','n_times_promise')]
    if any(v.shape!=(n,) or not np.isfinite(v).all() for v in (x,h,w)):return dict(passed=False,objective=0)
    scale=n/d['flow_ticks'];err=max(0.,-x.min(),abs(x.sum()/n-1),np.max(x-a['point_capacity_ticks']*scale),np.max(a['beta_numerator']/B*x-h),
       np.max(h-w),np.max(w-a['promise_ceiling_ticks']*scale),np.max(np.bincount(zone(d),weights=x)-a['zone_capacity_ticks']*scale))
    return dict(passed=bool(err<1e-5),objective=6-float(w.sum())/n,maximum_necessary_constraint_violation=float(err),
                scope='Upper relaxation from IR after every own event and instantaneous IC. Full feasible contracts are independently evaluated.')


def budget_search(d,a,root,model):
    from prevention508_bounds import search
    return search(d,a,root,model)


def replay_budget(root,d,a,solution):
    from prevention508_bounds import replay
    return replay(d,a,solution)
