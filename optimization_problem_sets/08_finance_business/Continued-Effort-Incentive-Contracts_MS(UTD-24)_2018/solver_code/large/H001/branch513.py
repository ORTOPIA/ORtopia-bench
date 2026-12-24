"""P0513 general IC contracts, original overlapping pair capacities.
Per-project x=continuation utility/beta. Principal payoff is
5R+beta*(v(x)-x). Put B=2(R/beta-1). For a concave nondecreasing
upper function v, check on every segment with slope s that
 (5-2x)s+8v(x)>=B-x+7v(x+1).
Indeed IC requires postarrival promise plus immediate cash y>=x+1 in
beta units. Concavity gives v(y)-s*(y-x-1)<=v(x+1); any payment reduces
continuation surplus weakly. At termination the baseline surplus is 0.
The agent promise is nonnegative (he may always shirk). For x>=2.5
use a constant tail >=B-2.5.
"""
import numpy as np
import math,time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from solve import store
K=200
M=K*5//2
Q=512
P=24*Q

def upper(B):
    # Fix v(0)>=0, concavity and monotonicity. A grid aligned with
    # the jump of one leaves affine residuals; check both ends.
    row=[];col=[];coef=[];rhs=[]
    def add(terms,b):
        for i,r in terms:row.append(len(rhs));col.append(i);coef.append(r)
        rhs.append(b)
    for i in range(M):
        add([(i,1),(i+1,-1)],0.)
        if i:add([(i-1,1),(i,-2),(i+1,1)],0.)
        for j in (i,i+1):
            f=5*K-2*j
            add([(i,f),(i+1,-f),(j,-8),(min(M,j+K),7)],j/K-B)
    add([(M,-1)],2.5-B)
    A=coo_matrix((coef,(row,col)),shape=(len(rhs),M+1)).tocsr()
    sol=linprog(np.ones(M+1),A_ub=A,b_ub=rhs,method='highs')
    assert sol.success
    # Rebuild a concave monotone spline, and vertically lift by the
    # independently recomputed worst residual on the entire domain.
    slope=np.minimum.accumulate(np.maximum(0.,np.diff(sol.x)*K))
    v=np.r_[max(0.,sol.x[0]),max(0.,sol.x[0])+slope.cumsum()/K]
    lift=max(0.,B-2.5-v[-1])
    for j in (np.arange(M),np.arange(1,M+1)):
        residual=B-j/K+7*v[np.minimum(M,j+K)]-8*v[j]-(5-2*j/K)*slope
        lift=max(lift,max(residual))
    v+=lift+1.e-6
    return v,slope

def lower(cap):
    # Contract at grid state x_i. Until the next arrival or lower grid
    # knot the state evolves exactly via x'=2x-5. At an arrival reset to
    # z=min(x_{i-1}+1,cap/K) and pay x(t)+1-z immediately. This is
    # nonnegative and implements the IC jump exactly. Terminate at zero.
    # The constant cap 2.5 when used is a fixed point of the no-event ODE.
    i=np.arange(1,cap+1)
    jump=np.minimum(cap,i-1+K)
    ratio=(M-i)/(M-i+1.)
    q=ratio**4   # exp(-(7+1)*duration)
    a=(1-q)/8
    b=(2.5-i/K)*(1-ratio**3)/6
    mat=coo_matrix((np.r_[np.ones(cap+1),-q,-7*a],
        (np.r_[np.arange(cap+1),i,i],np.r_[np.arange(cap+1),i-1,jump])),shape=(cap+1,cap+1)).tocsc()
    rhs=np.zeros((cap+1,2));rhs[i]=np.column_stack((a,b-2.5*a))
    value=spsolve(mat,rhs)
    # Check the event recurrence. Although one-step row sums can
    # approach one in a fine grid, the inverse is bounded by 1/min(a).
    err=np.abs(mat@value-rhs).max()
    assert min(a)>0 and err*16/min(a)<1.e-6
    return value

def go(d,arr,end):
    assert d['effort_intensity']==7 and d['baseline_intensity']==5 and d['agent_discount']==2
    assert d['principal_discount']==1 and d['money_unit']==1000000
    r=arr['revenue'].astype(np.int64);beta=arr['beta'].astype(np.int64);cap=arr['cap'].astype(np.int64)
    n=len(r)
    assert np.all(beta%K==0) and n%2==0 and min(r-5*beta)>=0
    # Upper B rounded UP to its next 1/32 tick. Lower always uses
    # exact project B; the actual strategy fixes just the jump cap by bin.
    ID=((2*(r-5*beta)*32+beta-1)//beta).astype(np.int32)
    B=2*(r/beta-1)
    assert np.all(B<=8+ID/32.+1.e-12)
    m=int(max(ID))+1
    V=np.empty((m,M+1));inv=np.empty((m,P+1),np.int16)
    promise=np.empty(m,np.int32)
    contract=np.zeros((m,M+1,2))
    for j in range(m):
        V[j],s=upper(8+j/32)
        assert s[0]<P/Q and min(s)>=0 and np.all(np.diff(s)<=1.e-12)
        inv[j]=np.searchsorted(-s,-1-np.arange(P+1)/Q,side='left')
        promise[j]=max(1,int(np.sum(s>1.e-6)))
        contract[j,:promise[j]+1]=lower(int(promise[j]))
    # Nonnegative prices per original adjacent-pair facility. Find a
    # near-minimizer by even/odd edge sweeps. ANY prices yield an upper
    # bound, as the adjusted affine pieces are maximized at grid knots.
    prices=np.zeros(n,np.int32);unit=beta//K
    weight=np.arange(n)
    besthi=np.inf;bestlo=-np.inf
    denom=n*d['money_unit']
    def evaluate():
        nonlocal bestlo,besthi
        s=prices+np.roll(prices,1)
        i=inv[ID,np.minimum(P,s)].astype(np.int32)
        w=i*unit
        up=(5*r+beta*V[ID,i]-(1+s/Q)*w+prices/Q*cap).sum()/denom
        if up<besthi:
            besthi=float(up)
            np.savez_compressed('price_upper.npz',prices=prices,values=V)
        # Feasible issuing utilities in integer grid ticks. Repair
        # excess pair usage, then monotonically fill available slack.
        target=inv[ID,0].astype(np.int32)
        for k in (0,1):
            a=weight[k::2];b=(a+1)%n
            ex=np.maximum(0.,w[a]+w[b]-cap[a])
            share=np.minimum(w[a],np.maximum(ex-w[b],.5*ex))
            i[a]-=np.ceil(share/unit[a]).astype(np.int32)
            i[b]-=np.ceil((ex-share)/unit[b]).astype(np.int32)
            w=i*unit
        for k in (0,1):
            spare=cap-w-np.roll(w,-1)
            add=np.minimum(spare,np.roll(spare,1))//unit
            i[k::2]=np.minimum(target[k::2],i[k::2]+add[k::2])
            w=i*unit
        i=np.minimum(i,promise[ID]);w=i*unit
        assert min(i)>=0 and max(w+np.roll(w,-1)-cap)<=0
        Vlo=contract[ID,i,0]*B+contract[ID,i,1]
        lo=float((5*r+beta*Vlo-w).sum()/denom)
        if lo>bestlo:
            bestlo=lo
            np.savez_compressed('promise_contract.npz',initial_ticks=i,cap_ticks=promise,
                B_group=ID,coefficients=contract)
        print('contract interval',bestlo,besthi,flush=True)
    for round in range(18):
        for parity in (0,1):
            a=weight[parity::2];b=(a+1)%n
            first=prices[(a-1)%n];last=prices[b]
            u=unit[a];v=unit[b];ia=ID[a];ib=ID[b];limit=cap[a]
            lo=np.full(len(a),-1,np.int32);hi=np.full(len(a),P,np.int32)
            for _ in range(14):
                mid=(hi+lo)//2
                f=inv[ia,np.minimum(P,np.maximum(0,first+mid))]*u
                g=inv[ib,np.minimum(P,np.maximum(0,last+mid))]*v
                high=f+g<=limit
                hi[high]=np.maximum(0,mid[high])
                lo[~high]=mid[~high]
            prices[a]=hi
        if round in (0,1,3,6,11,17):
            evaluate()
            if besthi-bestlo<=.0015*abs(besthi) or time.monotonic()+15>end:break
    assert bestlo<=besthi
    store('proof.json',dict(grid=K,price_unit=Q,beta_ratio_denominator=32,cap_parameter='B=2*(R/beta-1)',
       recurrence='stop at 0; reset at arrival from (i-1,i] to min(i-1+K,cap) and immediately pay remaining bonus',
       active_domain='general unequal-discount contracts and all original pair capital constraints'))
    return dict(lower_bound=bestlo-1.e-5,upper_bound=besthi+1.e-5,
       method='IC event-triggered continuous promise contracts; global concave HJB supersolutions with cyclic capital prices')

