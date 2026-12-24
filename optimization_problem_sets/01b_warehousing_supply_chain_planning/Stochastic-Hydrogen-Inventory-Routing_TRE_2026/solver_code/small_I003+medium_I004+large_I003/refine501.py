"""Infinite-day DIRP (9). Station Bellman dual + implementable renewal/fill policy.

Customer mass balance rewrites cost as
  K + sum_i E[truck fee_i + h*x'_i - (lost-external_price)*a_i]
plus any supplier holding above the unavoidable minimum. K includes lost
penalty times mean demand, minus revenue on mean exogenous supply, plus
supplier holding on mean min(supply,capacity). All balance errors telescope
away. The capacity-clipped supply bounds mean shipments because cells
cannot take more than residual supplier capacity. Quantities are real.
"""
import math
import numpy as np
from scipy.stats import binom
from solve import store

def station_dual(l,h,p,C,U,inv,net,fees,shadow,weight):
    # Allow the largest station capacity of this demand type.
    # For x,y=x+a real the residual is piecewise affine with cells cut by
    # x=i, y=j, y-x=k*C. All vertices integral. Every integer number of
    # trucks is covered by checking the cheapest count at each vertex.
    # For each fee, any potential gives a lower bound via minimum residual.
    # Interpolate the potential across fees, preserving all inequalities.
    grid=np.linspace(float(min(fees)),float(max(fees))+1.e-9,81)
    x=np.arange(U+1)
    lo=(x-l).clip(0)
    hi=(x-h).clip(0)
    mult=(x[None,:]-x[:,None])
    G=((mult+C-1)//C)[None,:,:]*grid[:,None,None]-(net-shadow)*mult[None,:,:]
    G[:,mult<0]=np.inf
    V=np.zeros((len(grid),U+1))
    for _ in range(220):
        sc=p*(inv*lo+V[:,lo])+(1-p)*(inv*hi+V[:,hi])
        nxt=(G+sc[:,None,:]).min(2)
        delta=nxt-V
        if np.max(np.ptp(delta,axis=1))<1.e-10:break
        V+=.55*(delta-delta[:,:1])
    return float(weight@np.interp(fees,grid,delta.min(1)))

def renewal(l,h,p,C,inv):
    # P(remaining inventory positive after j future daily demands),
    # and expected total holding charge for this full dispatch.
    stock=np.zeros(C+1)
    stock[C]=1.
    ps=[]
    H=0.
    for i in range(C):
        x=np.arange(C+1)
        stock=p*np.bincount((x-l).clip(0),weights=stock,minlength=C+1)+(1-p)*np.bincount((x-h).clip(0),weights=stock,minlength=C+1)
        ps.append(stock[1:].sum())
        H+=inv*(stock@x)
    assert abs(ps[-1])<1.e-12
    return np.array(ps[:-1]),H

def pp(y,v):
    return .5*(y+np.sqrt(y*y+np.maximum(v,0.)))

def loss_small(prob,D,w,P,n):
    # Given virtual requests X in a stationary day, the remaining number
    # of slots is R=(D-X)^+. Conditional on the request history the B
    # stations blocked by past deliveries are dominated by independent
    # Binomial(R_{-j},P_j). For the increasing convex excess loss, the
    # conditional expectation is supermodular in R: each extra slot adds
    # an independent nonnegative Bernoulli. Averaging D preserves
    # supermodularity in the X's (all coordinates reverse). Hence the
    # comonotone X coupling bounds expected loss from above, by pairwise
    # rearrangement / uncrossing. No independence of X across days assumed.
    result=np.zeros(n+1)
    for x,pr in enumerate(prob):
        if pr<1.e-16:continue
        R=np.maximum(0,D-x)
        B=np.bincount(R,weights=w)
        for p in P:
            if not p:continue
            b=np.zeros(max(R)+1)
            for r,u in zip(R,w):
                b[:r+1]+=u*binom.pmf(np.arange(r+1),r,p)
            B=np.convolve(B,b)
        tail=(B[::-1].cumsum().cumsum())[::-1]
        k=min(n+1,len(tail)-1)
        result[:k]+=pr*tail[1:k+1]
    return result+1.e-9

def loss_large(M,V,D,w,P,n):
    # Condition on the 6 independent supply regimes. R=(D-X)^+
    # has variance <= Var X (1-Lipschitz), and the one-sided mean
    # bound pp(D-M,V) follows by Cauchy. Conditional binomial noise
    # is centered. Bound all remaining covariances by Cauchy.
    k=1+len(P)
    bits=(np.arange(2**k)[:,None]>>np.arange(k))&1
    prob=np.prod(w[bits],axis=1)
    R=pp(D-M,V)[bits]
    mean=R@np.r_[1.,P]
    var=V*(1+sum(P))**2+R[:,1:]@(P*(1-P))
    stride=max(1,n//2400)
    idx=np.arange(0,n+1,stride)
    loss=prob@pp(mean[:,None]-idx[None,:],var[:,None])
    return loss[np.arange(n+1)//stride]+1.e-8

def plan(rho,F,P,net,C,D,w):
    # Warm up to empty inventory (strictly positive daily demand).
    # Group A: virtual independent stationary full-refill-on-empty
    # renewals; follow requests in ascending F order while slots last.
    # Skips leave physical stock <= virtual. Group B: fill remaining
    # slots from empty customers in ascending F order.
    n=len(F)
    assert np.all(F[1:]>=F[:-1]) and min(rho)>0
    gain=C*net-F
    assert min(gain)>0
    weights=np.r_[gain[:-1]-gain[1:],gain[-1]]
    M=np.r_[0.,np.cumsum(rho)]
    V=np.r_[0.,np.cumsum(rho*(1-rho))]
    load=float(D@w)
    virt=load-pp(D[None,:]-M[:,None],V[:,None])@w
    best=(-1.,None,None)
    prob=np.array([1.])
    if n<200:
        kset=range(n)
    else:
        kset=sorted(set(int(x) for x in np.searchsorted(M,np.linspace(.70*D[0],1.05*D[1],37)) if x<n))
    for k in kset:
        if n<200:
            if k:
                prob=np.convolve(prob,[1-rho[k-1],rho[k-1]])
            virt[k]=sum(u*(prob@np.minimum(d,np.arange(k+1))) for d,u in zip(D,w))
            loss=loss_small(prob,D,w,P,n-k)
        else:
            loss=loss_large(M[k],V[k],D,w,P,n-k)
        serviced=np.empty(n)
        serviced[:k]=virt[1:k+1]
        # Every prefix with t B customers has missed at most
        # (current R + all preceding B blocked - t)^+ dispatches.
        serviced[k:]=load-loss[1:]
        np.maximum(serviced,0,out=serviced)
        np.maximum.accumulate(serviced,out=serviced)
        value=float(weights@serviced)
        if value>best[0]:
            best=(value,int(k),float(serviced[-1]))
    return best

def refine(d,tier,fn,end):
    c=d['column_data']
    n=d['n']
    U,L,H,p8=[np.asarray(c[x],int) for x in ('inventory_capacity','low_demand','high_demand','p_low_eighths')]
    C=d['truck_capacity']
    y=d['external_price']
    ell=d['loss_penalty']
    net=ell-y
    fee=d['fixed_cost']+np.asarray(c['distance_numerator'],float)*d['twice_cost_per_distance']/n
    supply=np.asarray(d['supply'])
    av=np.minimum(d['supplier_capacity'],supply)
    weights=np.array(d['supply_quarters'],float)/4
    slots=np.minimum(d['fleet'],av//C)
    assert C==6 and min(U)>=C and min(L)>0 and len(L)==n and max(U)<=10
    assert slots[0]<slots[1]==slots[2] and np.all(weights==[.25,.5,.25])
    D=slots[:2]
    w=np.array([.25,.75])
    K=float(ell*(L*p8+H*(8-p8)).sum()/8-y*(weights@supply)+d['holding_supplier']*(weights@av))
    fee2=fee.copy()
    rho=np.zeros(n)
    P=np.zeros(C-1)
    rows=[]
    label=1000*L+10*H+p8
    for j in np.unique(label):
        idx=np.flatnonzero(label==j)
        l,h,p=L[idx[0]],H[idx[0]],p8[idx[0]]/8.
        assert np.all(L[idx]==l) and np.all(H[idx]==h) and np.all(p8[idx]==p*8)
        ps,hc=renewal(l,h,p,C,d['holding_customer'])
        rho[idx]=1/(1+ps.sum())
        fee2[idx]+=hc
        np.maximum(P,ps,out=P)
        ff,counts=np.unique(fee[idx],return_counts=True)
        rows.append((int(l),int(h),float(p),int(max(U[idx])),ff,counts))
    # Maximize the dual near the threshold suggested by the
    # unconstrained full-refill renewal relaxation.
    idx=np.argsort(fee2,kind='stable')
    F=fee2[idx]
    rho=rho[idx]
    r=int(np.searchsorted(np.cumsum(rho),(weights@av)/C))
    guess=net-F[min(r,n-1)]/C
    best=(-float('inf'),None)
    for a in [0.,-.08,.08,-.025,.025]:
        shadow=max(0.,guess+a)
        lower=K-shadow*(weights@av)+sum(station_dual(l,h,p,C,u,d['holding_customer'],
                net,f,shadow,count) for l,h,p,u,f,count in rows)
        best=max(best,(float(lower),float(shadow)))
    benefit,k,served=plan(rho,F,P,net,C,D,w)
    upper=K-benefit
    eps=1.e-7*n
    assert best[0]<=upper+eps
    store('dispatch_policy.json',dict(sort='ascending transport+expected full-truck holding, site tie break',
        virtual_prefix=k,residual='dispatch to empty sites in same order',unshipped='sell all remaining stock',
        warmup='no deliveries for max inventory days, initialize independent stationary virtual renewals',
        shadow=best[1],setup_constant=K,service_floor=served,benefit_floor=benefit,survival_cap=P.tolist()))
    return dict(lower_bound=best[0]-eps,upper_bound=float(upper+eps),
      method='station Bellman shadow on continuous inventory; stationary renewal priority plus empty-site fill and blocked-count bound',
      scope='original infinite-horizon day average (9)')

