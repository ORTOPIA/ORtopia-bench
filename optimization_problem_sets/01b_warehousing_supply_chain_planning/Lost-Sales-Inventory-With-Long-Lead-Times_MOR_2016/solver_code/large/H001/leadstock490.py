"""Finite-horizon lost sales: continuous nonanticipative orders with a real pipeline."""
import numpy as np
from scipy import sparse
from core import csc_model




def structure(d,a):
    z=a['demand'];p=a['probability']
    return dict(multiperiod_pipeline=bool(1<d['lead']<d['horizon']-1),
                many_nonequidistant_demands=bool(len(z)>=3 and np.ptp(np.diff(z))>.1),
                real_continuous_order_space=bool(np.all(np.diff(z)>0) and np.any(np.abs(z-np.rint(z))>1.e-3)),
                positive_holding_and_shortage_prices=bool(d['holding']>0 and d['penalty']>0),
                full_iid_branching=bool(np.all(p>0) and abs(p.sum()-1.)<1e-12 and np.ptp(p)>0))


def layout(d,a):
    T,L=d['horizon'],d['lead'];width=len(a['demand'])
    # Index i=0,...,T-1 is the charged period; its delivery was ordered
    # before observing the last L demands. Orders through i=L are deterministic.
    nq=[width**max(0,i-L) for i in range(T)]
    ns=[width**(i+1) for i in range(T)]
    oq=np.r_[0,np.cumsum(nq)].astype('i4')
    si=oq[-1]+np.r_[0,np.cumsum(ns)].astype('i4')
    return nq,ns,oq,si


def build(env,d,a):
    T=d['horizon'];L=d['lead'];dem=a['demand'];mass=a['probability'];b=len(dem)
    nq,ns,oq,si=layout(d,a);numvars=int(si[-1]);nrows=int(si[-1]-oq[-1])
    row=[];col=[];coef=[];rhs=np.empty(nrows);cost=np.empty(numvars);upper=np.full(numvars,np.inf)
    upper[:oq[-1]]=dem[-1]
    probabilities=[np.ones(1)]
    for i,level in enumerate(ns):
        # Histories are ordered lexicographically. Emit an exact row for
        # physical post-demand inventory at every distinct charged history.
        child=np.arange(level,dtype='i4')
        r0=si[i]-oq[-1];rr=r0+child
        row.extend((rr,rr));col.extend((si[i]+child,oq[i]+child//(level//nq[i])))
        coef.extend((np.ones(level),-np.ones(level)))
        if i:
            row.append(rr);col.append(si[i-1]+child//b);coef.append(-np.ones(level))
        rhs[r0:r0+level]=-dem[child%b]
        pr=(probabilities[-1][:,None]*mass[None,:]).ravel()
        probabilities.append(pr)
        cost[si[i]:si[i+1]]=(d['holding']+(d['penalty'] if i==T-1 else 0.))*pr
        cost[oq[i]:oq[i+1]]=-d['penalty']*probabilities[max(0,i-L)]
    # N_child=I_child-I_parent-q+D. In expected total cost the two inventory
    # terms telescope. For fixed orders every inventory coefficient is strictly
    # positive, and smaller inventory only relaxes descendant lower bounds.
    # Thus the componentwise minimal feasible stocks recover the exact
    # positive-part loss process; no binary approximation is involved.
    A=sparse.coo_matrix((np.concatenate(coef),(np.concatenate(row),np.concatenate(col))),
                        shape=(nrows,numvars)).tocsc()
    del row,col,coef,probabilities
    model=csc_model(env,A,cost,np.full(nrows,b'>'),rhs,np.full(numvars,b'C'),ub=upper)
    model.ObjCon=float(T*d['penalty']*(mass@dem));model.Params.Method=1;model.Params.OptimalityTol=1.e-9
    # An order exceeding the maximum one-period demand can be deferred to
    # the next order (whose information includes the current history) without
    # reducing sales. At the last delivery it is pure leftover inventory.
    def read(raw):
        return dict(order=raw[:oq[-1]])
    return model,None,read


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
