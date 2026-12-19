"""P0506 registered large-instance feasibility checks."""

import numpy as np

Q=65536

A=4096

def physical(a):
    z=a['server_weight4']/4;z1=1-z;ya,yb=(a['class_workload2']/2).T;share=a['second_class_fraction4']/4
    t=a['local_cost_scale'].astype('f8');c=a['row_scale'];alpha=1-a['external_loss4096']/A;yk=np.stack((ya,yb),axis=1)
    zext=np.where(a['external_processing_server']==0,z,z1);idx=np.arange(len(z))
    next_y=np.roll(yk,-1,axis=0)[idx,a['external_consumption_class']]
    ext=zext/next_y*alpha*t/np.roll(t,-1)
    rates=np.stack((z/ya,z1/ya,z1/yb,z/yb*a['internal_efficiency8']/8,ext),axis=1)
    flow=np.stack((rates[:,0],rates[:,1]*(1-share),rates[:,2]*share),axis=1)
    lam=np.stack((flow[:,0]+flow[:,1],flow[:,2]),axis=1)
    return yk,z,z1,t,c,zext,alpha,rates,flow,lam

def moments(a):
    y,z,z1,t,c,zext,alpha,rates,flow,lam=physical(a)
    bm=flow*a['service_variation4'][:,:3]/4
    variance=lam*a['arrival_variation4']/4+np.stack((bm[:,0]+bm[:,1],bm[:,2]),axis=1)
    drift=t*np.sum(y*(lam*a['rate_offset32']/32),axis=1);var=t*t*np.sum(y*y*variance,axis=1)
    # All primitives, rates, and the following scaled Brownian moments are dyadic.
    scale=lambda v:np.rint(v*Q).astype(np.int64)
    dm,vv=scale(drift),scale(var)
    if not np.array_equal(dm/Q,drift) or not np.array_equal(vv/Q,var):raise ValueError('Nonintegral moment representation')
    return dm,vv,A-a['external_loss4096'].astype('i8')

def structure(d,a):
    y,z,z1,t,c,zext,alpha,rates,flow,lam=physical(a);m,var,_=moments(a)
    zz=np.stack((z,z1),axis=1);weights=np.where(a['least_cost_class'][:,None]==np.arange(2),1,1+a['other_holding_premium4'][:,None]/4)
    holding=t[:,None]*y*weights;diagonal=c*zext;nxt=(np.arange(len(t))+1)%len(t)
    other=np.roll(c,-1)*rates[:,4]*y[nxt,a['external_consumption_class']]
    return dict(connected_strongly_cyclic=(len(t)>1 and len(np.unique(nxt))==len(t)),
       positive_unique_interior_basic_workload=bool(np.all(flow>0) and np.array_equal(np.sum(y*lam,axis=1),np.ones(len(t)))),
       positive_strict_nonbasic_dual_slacks=bool(np.all(z-y[:,1]*rates[:,3]>0) and np.all(t*zext*(1-alpha)>0)),
       original_holding_lift=bool(np.array_equal(np.min(holding/(c[:,None]*y),axis=1),t/c)),
       weighted_cost_increasing_controls=bool(np.array_equal(diagonal*t/c-other*np.roll(t/c,-1),t*zext*(1-alpha))),
       strictly_positive_brownian_variances=bool(np.all(var>0)),all_external_columns_active=bool(np.all(other>0)),
       heterogeneous_primitive_rates=bool(np.ptp(rates)>0),genuine_finite_network=(d['classes']==2*len(t) and d['service_activities']==5*len(t)))

def root_bounds(m,v):
    n=m*m+2*Q*v;q=np.sqrt(n.astype('f8')).astype('i8');q-=q*q>n
    if np.any(q*q>n) or np.any((q+1)*(q+1)<=n):raise ValueError('Unbracketed Brownian root')
    return (q-m)//2,-np.floor_divide(-(q+(q*q!=n)-m),2)
