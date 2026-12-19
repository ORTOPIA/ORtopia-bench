"""P0490 registered large-instance feasibility checks."""

import numpy as np

def layout(d,a):
    T,L=d['horizon'],d['lead'];width=len(a['demand'])
    # Index i=0,...,T-1 is the charged period; its delivery was ordered
    # before observing the last L demands. Orders through i=L are deterministic.
    nq=[width**max(0,i-L) for i in range(T)]
    ns=[width**(i+1) for i in range(T)]
    oq=np.r_[0,np.cumsum(nq)].astype('i4')
    si=oq[-1]+np.r_[0,np.cumsum(ns)].astype('i4')
    return nq,ns,oq,si

def verify(d,a,s):
    dem=a['demand'];mass=a['probability'];orders=s['order']
    nq,ns,oq,si=layout(d,a)
    if len(orders)!=oq[-1] or np.any(~np.isfinite(orders)) or np.any(orders< -2e-5) or np.any(orders>dem[-1]+2e-5):
        return dict(passed=False,objective=0.)
    stock=np.zeros(1);prob=np.ones(1);total=0.;lost=0.;held=0.
    for i,level in enumerate(ns):
        # Direct stochastic operation: receive the precommitted pipeline
        # delivery, then observe demand and bill either holding or lost sales.
        arrival=np.repeat(orders[oq[i]:oq[i+1]],len(stock)//nq[i])
        net=stock[:,None]+arrival[:,None]-dem[None,:]
        stock=np.maximum(net.ravel(),0.);short=np.maximum(-net.ravel(),0.)
        prob=(prob[:,None]*mass[None,:]).ravel()
        held+=prob@stock;lost+=prob@short
    total=d['holding']*held+d['penalty']*lost
    return dict(passed=bool(np.isfinite(total)),objective=float(total),expected_held=float(held),expected_lost=float(lost))
