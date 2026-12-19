"""P0456 registered large-instance feasibility checks."""

from fractions import Fraction as F
from itertools import product
import numpy as np

def moment_law(mean,sd,cross,Q,root):
    # Reconstruct equality in Cauchy at the submitted order, after optimization.
    # E[P |D-Q|] <= sqrt(676 E[(D-Q)^2]). There is no frozen atom support.
    c=F(26)/(sd*root);moment2=sd**2+(mean-Q)**2
    law=[]
    for sign in (-1,1):
        a=(24/c+sign*(mean-Q))/2
        b=(moment2+sign*(cross-24*Q)/c)/2
        if min(a,b)<=0:raise ValueError('Infeasible Cauchy equality law')
        distance=b/a
        law.append((a*a/b,c*distance,Q+sign*distance))
    law.append((1-sum(w for w,p,d in law),F(0),Q))
    if not all(w>0 and min(p,d)>=0 for w,p,d in law):raise ValueError('Nonphysical ambiguity law')
    moments=tuple(sum(w*p**i*d**j for w,p,d in law) for i,j in ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2)))
    if moments!=(1,24,mean,676,cross,mean**2+sd**2):raise ValueError('Joint moments disagree')
    return sum(w*p*min(Q,d) for w,p,d in law)

def supplier_optimal(mean,sigma,cost,cross,s,gamma,at):
    # For an alternate x>0, 2x(1+x²)[S(s)-S(x)] is a quartic.
    # Prove its exact factorization and the sign of the remaining quadratic.
    A=(1+cost)*sigma;C=(25-cost)*sigma/s**2
    B=2*at+2*(1+cost)*mean-gamma*(26*mean+cross)+2*s*A
    if not (at>0 and A>0 and C>0 and (B>=0 or 4*A*C>B*B)):return False
    for x in (1,2,3,4,5):
        num=((25-cost)-(1+cost)*x*x)*(sigma*x*x+2*mean*x-sigma)
        num+=gamma*x*(26*mean*(x*x-1)-52*sigma*x+cross*(1+x*x))
        if 2*x*(1+x*x)*at-num!=(x-s)**2*(A*x*x+B*x+C):return False
    return True

def contracts(d,a,levels,segments):
    ids=a['market_type'];n=len(ids)
    if d['markets']!=n or levels.shape!=(n,) or levels.dtype.kind not in 'iu' or np.any((levels<42)|(levels>100)):
        raise ValueError('Invalid contract schedule')
    types=list(product(*d['moment_type_axes']))
    if a["warehouse_end"].shape != (2,n) or np.any(ids<0) or np.any(ids>=len(types)):
        raise ValueError("Unknown market or warehouse endpoint")
    if segments not in (16,64,128,256):raise ValueError('Unrecognized bound partition')
    k=levels.astype('i8')
    counts=np.bincount(ids.astype('i8')*59+k-42,minlength=len(types)*59).reshape(-1,59)
    lo=0;upper=0;exact_profit=F(0)
    for t,(mean,sigma,cost,cor) in enumerate(types):
        cross=24*mean+sigma*cor
        for p,h in enumerate(counts[t]):
            if not h:continue
            s=F(42+p,100);ratio=(s-1/s)/2;root=(s+1/s)/2
            Q=mean+sigma*ratio
            w=12-13*ratio/root
            # Equations (48)-(51): dPi/dw=-Q, dQ/dw=-sigma*root^3/13.
            retailer=(w-cost)*sigma*root**3/(13*Q)
            if not 0<retailer<1:raise ValueError('Unimplementable share')
            gross_profit=(12-w)*mean-13*sigma/root+F(cross,2)
            if moment_law(mean,sigma,cross,Q,root)-w*Q!=gross_profit:
                raise ValueError('Unrestricted worst-case revenue does not match')
            actual=retailer*gross_profit
            if not supplier_optimal(mean,sigma,cost,cross,s,1-retailer,
                                    (w-cost)*Q+(1-retailer)*gross_profit):
                raise ValueError('Supplier can change its wholesale price')
            exact_profit+=int(h)*actual
            lo+=int(h)*(actual*65536).__floor__()
        if not counts[t].any():continue
        # Each rectangle bounds (1-gamma) and Pi separately over the entire
        # price interval, including the two endpoint contracts of (21).
        upper_cell=0
        for cell in range(segments):
            L=F(5*cell,2*segments);R=F(5*(cell+1),2*segments)
            wl=12-13*(R**2-1)/(R**2+1);wh=12-13*(L**2-1)/(L**2+1)
            if wh<cost:continue
            rlo=min(26*L/(1+L*L),26*R/(1+R*R))
            pi=max(F(0),(12-wl)*mean+F(cross,2)-sigma*rlo)
            order=mean+sigma*(L-1/L)/2 if L else 0
            share=F(1)
            if order>0 and rlo:share=min(share,(wh-cost)*sigma*169/(rlo**3*order))
            upper_cell=max(upper_cell,(65536*share*pi).__ceil__())
        upper+=int(counts[t].sum())*upper_cell
    typ=np.asarray(types,dtype='i8')[ids]
    mu=typ[:,0];sd=typ[:,1]
    for edge,other in enumerate(a['warehouse_end']):
        K=100*(mu+mu[other])-a['margin'][edge]*(sd+sd[other])
        # Cross-multiply both positive denominators, independently assemble both orders.
        def order_num(b):return 200*mu[b]*k[b]+sd[b]*(k[b]**2-10000)
        left=order_num(slice(None))*k[other]+order_num(other)*k
        if np.any(left>2*K*k*k[other]):raise ValueError('Capacity exceeded')
    if not 0<=lo<=exact_profit*65536<=upper:raise ValueError('Bounds disagree')
    return dict(passed=True,lower_ticks=lo,upper_ticks=upper,lower_bound=lo/65536,upper_bound=upper/65536,
                exact_feasible_profit=str(exact_profit),global_optimum_proved=lo==upper,
                witness_markets=n,independently_checked_shared_facilities=2*n,segments=segments)


def verify(d,a,s,instance,scratch):
    if set(s) != {"levels"}:
        raise ValueError("Submit contract levels")
    checked = contracts(d, a, s["levels"], 16)
    return dict(passed=True, category="verified", feasibility_passed=True, objective=float(F(checked['exact_feasible_profit'])),
                verification_scope="generated_instance")
