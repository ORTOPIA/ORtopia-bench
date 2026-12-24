"""Full-history pairing contracts and a first-jump profit ceiling.

For pair (i,j) allocate a fixed amount y to the currently active member.
An event at the active member swaps service; any other event leaves this pair
unchanged. Actions and flow pay use the pre-event state. Agent i's inactive
and active promises are beta_i*y/4 and 5*beta_i*y/4. At effort intensity
1/4, active pay is (3*beta_i/2-Ra)*y per unit time and inactive pay is zero.
These nonnegative predictable rates solve both promise-keeping equations;
the own jump loss is exactly beta_i*x_i in both states. Product policies
across pairs are implementable after any history. The verification checks
all caps for both roles without enumerating the product state space.

For every admissible contract IR after agent i's event implies
W_i >= H_ii >= beta_i X_i. At the initial state the principal's profit is
6-sum W_i. Minimizing required promises over the initial resource, site, and
zone caps therefore yields a rigorous upper bound. This argument applies to
all contracts, including those outside the pairing family.
"""
import time
import numpy as np
from core import save
import prevention508 as case
B=case.B


def allocate(cost,cap,region,zone_cap,total):
    # Truncate the ordered supply in each region at its regional saturation
    # point, then take the globally cheapest remaining supply. The same
    # exchange argument holds for continuous quantities and integral caps.
    order=np.lexsort((cost,region));sorted_cap=cap[order].astype('i8');zones=region[order]
    prefix=np.r_[np.int64(0),np.cumsum(sorted_cap)[:-1]];begin=np.r_[True,zones[1:]!=zones[:-1]]
    bias=np.zeros(len(zone_cap),'i8');bias[zones[begin]]=prefix[begin]
    supply=np.empty(len(cost),'i8');supply[order]=np.minimum(sorted_cap,np.maximum(0,zone_cap[zones]-prefix+bias[zones]))
    order=np.argsort(cost,kind='stable');available=supply[order];prior=np.r_[np.int64(0),np.cumsum(available)[:-1]]
    amount=np.empty(len(cost),'i8');amount[order]=np.minimum(available,np.maximum(0,total-prior))
    if int(amount.sum())!=total:raise ValueError('Public regional capacities cannot cover this candidate')
    return amount


def global_upper(d,a):
    total=d['flow_ticks'];beta=a['beta_numerator'].astype('i8')
    # Round each nonintegral Wbar/beta upper bound up to enlarge the relaxation.
    cap=np.minimum(a['point_capacity_ticks'],(a['promise_ceiling_ticks'].astype('i8')*B+beta-1)//beta)
    amount=allocate(beta,cap,case.zone(d),a['zone_capacity_ticks'],total)
    return 6*(4*B*total)-4*int((beta*amount).sum())


def pairing(d,a,rng,j,best=None):
    n=d['agents'];k=d['agents_per_zone'];z=d['zones'];ids=np.arange(n,dtype='i4').reshape(z,k)
    if best is not None and j%3:
        ids=best.reshape(z,k).copy()
        steps=max(1,k//(2+2*(j%13)));ix=rng.integers(0,k,(z,steps));bx=rng.integers(0,k,(z,steps));rows=np.arange(z)
        for p,b in zip(ix.T,bx.T):ids[rows,p],ids[rows,b]=ids[rows,b].copy(),ids[rows,p].copy()
        return ids.ravel()
    beta=a['beta_numerator'].reshape(z,k)/B;cap=a['point_capacity_ticks'].reshape(z,k)/1024;prom=a['promise_ceiling_ticks'].reshape(z,k)/(1024*beta)
    weights=[(1,0,0),(0,1,0),(0,0,1),(1,-.5,.4),(.1,1,-.3),(1,1,0)]
    p,q,r=weights[(j//3)%len(weights)];score=p*beta+q*cap+r*prom
    if j:score+=rng.uniform(-1,1,(z,k))*(.02+.03*(j%13))
    order=np.take_along_axis(ids,np.argsort(score,axis=1),axis=1)
    if j%5==0:
        return np.stack((order[:,:k//2],order[:,k//2:][:,::-1]),axis=2).ravel()
    return order.ravel()


def contract(d,a,pair,amount=None,verify=False):
    n=d['agents'];total=d['flow_ticks'];den=4*B*total
    if pair.shape!=(n,) or pair.dtype.kind not in 'iu' or np.min(pair)<0 or np.max(pair)>=n:raise ValueError('Pair identifiers')
    if verify and not np.array_equal(np.sort(pair),np.arange(n,dtype='i4')):raise ValueError('The public matching does not partition the agents')
    a0=pair[::2];a1=pair[1::2];zone=a0//d['agents_per_zone']
    if np.any(zone!=a1//d['agents_per_zone']):raise ValueError('Cross-zone pair would require an all-states cap proof')
    beta=a['beta_numerator'].astype('i8');b0=beta[a0];b1=beta[a1];cost=b0+b1+4*np.minimum(b0,b1)
    cap=np.minimum(a['point_capacity_ticks'].astype('i8'),(4*B*a['promise_ceiling_ticks'].astype('i8'))//(5*beta))
    limits=np.minimum(cap[a0],cap[a1])
    if amount is None:amount=allocate(cost,limits,zone,a['zone_capacity_ticks'],total)
    if amount.shape!=a0.shape or amount.dtype.kind not in 'iu' or int(amount.sum())!=total or amount.min()<0 or np.any(amount>limits):raise ValueError('Inadmissible resource or promise bound')
    by_zone=np.zeros(d['zones'],'i8');np.add.at(by_zone,zone,amount)
    if np.any(by_zone>a['zone_capacity_ticks']):raise ValueError('Regional constraint')
    # Evaluate the expected payments a second way: active members have
    # discounted occupancy 5/6, partners 1/6 when both full-effort rates = 1/4.
    low=6*den-int((cost*amount).sum())
    active=np.minimum(b0,b1);other=np.maximum(b0,b1)
    payment24=int(((5*(6*active-B)+(6*other-B))*amount).sum())
    if 6*low!=int(6*(23*den//4)-payment24):raise ValueError('Promise and discounted cash-flow values differ')
    return low,amount.astype('i4'),dict(positive_service_pairs=int(np.sum(amount>0)),saturated_regions=int(np.sum(by_zone==a['zone_capacity_ticks'])),
            positive_payment_floor_numerator=int(beta.min()-B//4),positive_payment_floor_denominator=B)


def replay(d,a,sol):
    if sol is None:return dict(passed=False)
    lo,_,info=contract(d,a,sol['public_pairing'],sol['pair_service_ticks'],verify=True);hi=global_upper(d,a);den=4*B*d['flow_ticks']
    return dict(passed=lo<=hi,objective=lo/den,lower_bound=lo/den,upper_bound=hi/den,lower_ticks=lo,upper_ticks=hi,denominator=den,
                lower_source='Feasible predictable two-state pair contracts; both jump incentives, value promises, flow payments and all history-dependent resource caps verified.',
                upper_source='All-contract own-event incentive and participation bound with a zonal continuous allocation relaxation.',
                model_scope='Heterogeneous incentive coefficients and site/zone capacities; objective over all promised-utility contracts under full effort.',**info)


def search(d,a,root,model):
    model.Params.TimeLimit=min(300.,model.Params.TimeLimit);rng=np.random.default_rng(508779);j=0;best=None;score=None
    upper=global_upper(d,a);den=4*B*d['flow_ticks']
    def step():
        nonlocal j,best,score
        pair=pairing(d,a,rng,j,best);value,x,_=contract(d,a,pair)
        if score is None or value>score:
            best=pair;score=value
            with (root/'budget-checkpoint.pending').open('wb') as f:np.savez(f,__objective__=score/den,public_pairing=best,pair_service_ticks=x)
            (root/'budget-checkpoint.pending').replace(root/'budget-checkpoint.npz')
        j+=1;save(root/'algorithm-progress.json',dict(complete_public_contracts=j,lower_ticks=score,upper_ticks=upper,time=time.time()))
    def run(when):
        if when=='before':step();return
        while True:step()
    return run
