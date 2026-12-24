"""Finite-time two-server learning policy. Unknown payoffs are evaluator-only.

Pilot arrivals choose by fair coins. At switch T estimate differences
from the first n_i *completed* rewards on each line. If unavailable use 0.
Fill the first server's fixed target by descending estimated differences,
breaking ties by the public index. Use independent thinning at the one
possible fractional class. Continue until the measurement horizon.

For true margin m=delta-price in the target-capacity problem, regret is
R=sum_i w_i |m_i| |z_i-z*_i|. Empirical optimality yields
 (1-eta) R <= sum_i w_i (adverse estimation error_i - eta |m_i|)^+ .
On complete pilot lines adverse error is the centered sum of 2n_i
independent Bernoullis divided by n_i. For the convex stop-loss cost,
replacing two probabilities by their average raises expected cost (the
coefficient of their product is a nonnegative second difference).
Iteration gives binomial domination at their average probability.

The first n rewards can be coupled to virtual independent streams. Charge
a deterministic error of at most 2 per missing line, with no conditioning
on whether all other classes are complete. Pilot FIFO preserves independent
class labels given the completion count. A Poisson lower-tail and stationary
M/M/1 bound ensure at least (T-1)*sum(w)/2 completions except with probability
p0. Conditional on that many independent labels, apply Chernoff per class.
Expected backlog at horizon is bounded by the pilot backlog plus stationary
workload of a fixed-rate post-pilot M/M/1 via common potential completions.
"""
import math,time
import numpy as np
from fractions import Fraction as F
from scipy.special import betainc
from solve import store

def score_quantities(w,delta,capacity):
    order=np.argsort(-delta)
    q=order[int(np.searchsorted(np.cumsum(w[order]),capacity,side='right'))]
    return int(delta[q])

def statistics(w,delta,price,Q,group):
    # Nonnegative stop-loss expectation within each group is bounded by
    # taking the largest Bernoulli probability in the group for the trials
    # and the smallest for centering. Never a discretization assumption.
    out=[]
    for rate in (1,2,3):
        for sign in (-1,1):
            mask=(w==rate)&((delta>=price)==(sign==1))
            t=(delta[mask]-price)*sign
            bins=t//group
            count=np.bincount(bins)
            idx=np.flatnonzero(count)
            start=(idx*group)/float(Q)
            p=.5*(1-sign*price/Q-start)
            out.append((int(rate),start,p,rate*count[idx],group/float(Q)))
    return out

def risk(hist,ns,eta):
    total=0.
    for rate,dist,p,mass,width in hist:
        n=ns[rate-1];N=2*n
        # A larger margin decreases the adverse binomial probability.
        threshold=n*(2*p-width+eta*dist)
        k=threshold.astype(np.int64)
        assert min(k)>0 and max(k)<N-1
        term=N*p*betainc(k,N-k,p)-threshold*betainc(k+1,N-k,p)
        total+=float(mass@np.maximum(0.,term/n))
    return total/(1-eta)

def go(d,a,end,hidden):
    w=a['arrivals'].astype(np.int64)
    x=hidden['unknown_line_0'].astype(np.int64)
    y=hidden['unknown_line_1'].astype(np.int64)
    Q=int(d['payoff_denominator']);H=int(d['measurement_time'])
    mu=list(map(F,d['server_rate']))
    cap=[u-F(d['epsilon']) for u in mu]
    W=int(w.sum())
    assert W%2==0 and all(W//2<q for q in cap)
    b=W//2
    tau=score_quantities(w,x-y,int(cap[0]))
    assert tau>=0 and np.all(y>0)
    upper=F(int(w@np.maximum(x-tau,y))+tau*cap[0],Q)
    pilot=F(int(w@(x+y)),2*Q)
    # Optimize the absolute load reserve using a small set of public choices.
    options=[]
    for reserve in (1,2,3,4,6,8,10,12,15,20,30,50,100):
        C=int(cap[0])-reserve
        if W-C>=cap[1]:continue
        price=score_quantities(w,x-y,C)
        exact=F(int(w@np.maximum(x-price,y))+price*C,Q)
        debt=sum(F(b,u-b)+F(t,u-t) for t,u in zip((C,W-C),mu))
        options.append((exact-debt/H,C,price,exact,debt))
    _,C,price,target,debt=max(options)
    assert target<=upper and target>pilot
    best=0.
    def check(T,hist,eta,sigma):
        nonlocal best,detail
        # Chernoff + equilibrium queue-tail bound, one per server.
        p0=2*math.exp(-b/(8*T))+sum((float(b/u))**(b//2) for u in mu)
        ns=[];loss=0.
        for rate in (1,2,3):
            expected=(T-1)*rate/2
            n=int(expected-sigma*math.sqrt(expected))
            assert n>0
            ns.append(n)
            missing=p0+2*math.exp(-.5*((expected-n)**2)/expected)
            loss+=2*missing*mass_by_rate[rate]
        regret=risk(hist,ns,eta)+loss/(1-eta)+.001
        rate=float(target)-regret
        lb=(T*float(pilot)+(H-T)*rate-float(debt))/H-.001
        if lb>best:
            best=lb
            detail=dict(pilot_seconds=int(T),required_completions=ns,eta=eta,
                target_rate_first_server=C,pilot_value=float(pilot),capacity_value=float(target),
                finite_time_sorting_regret=regret,terminal_unfinished_cost=float(debt),
                missing_loss_bound=loss)
    detail={}
    mass_by_rate=np.bincount(w,weights=w)
    for group in (1024,64,8):
        if best and end-time.monotonic()<30:break
        hist=statistics(w,x-y,price,Q,group)
        if group==1024:
            todo=[(t,.5,6.5) for t in range(800,4801,200)]
        elif group==64:
            t=detail['pilot_seconds']
            todo=[(v,a,6.5) for v in range(t-300,t+301,50) for a in (.48,.50,.52)]
        else:
            t=detail['pilot_seconds'];e=detail['eta']
            todo=[(t+dt,e,s) for s in (6.5,6.25,6.,5.75) for dt in (0,-25,25)]
        for t,e,s in todo:
            if best and end-time.monotonic()<10:break
            check(t,hist,e,s)
    assert 0<best<float(upper)
    store('learning_policy.json',detail)
    return dict(lower_bound=best,upper_bound=float(upper)+1.e-6,
        method='causal empirical capacity sorting with binomial stop-loss, Poisson/FIFO and unfinished-service debits')

