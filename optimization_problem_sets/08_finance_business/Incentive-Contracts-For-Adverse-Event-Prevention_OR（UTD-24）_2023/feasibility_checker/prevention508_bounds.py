"""P0508 registered large-instance feasibility checks."""

import numpy as np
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

def contract(d,a,pair,amount):
    n=d['agents'];total=d['flow_ticks'];den=4*B*total
    if pair.shape!=(n,) or pair.dtype.kind not in 'iu' or np.min(pair)<0 or np.max(pair)>=n:raise ValueError('Pair identifiers')
    if not np.array_equal(np.sort(pair),np.arange(n,dtype='i4')):raise ValueError('The public matching does not partition the agents')
    a0=pair[::2];a1=pair[1::2];zone=a0//d['agents_per_zone']
    if np.any(zone!=a1//d['agents_per_zone']):raise ValueError('Cross-zone pair would require an all-states cap proof')
    beta=a['beta_numerator'].astype('i8');b0=beta[a0];b1=beta[a1];cost=b0+b1+4*np.minimum(b0,b1)
    cap=np.minimum(a['point_capacity_ticks'].astype('i8'),(4*B*a['promise_ceiling_ticks'].astype('i8'))//(5*beta))
    limits=np.minimum(cap[a0],cap[a1])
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
    lo,_,info=contract(d,a,sol['public_pairing'],sol['pair_service_ticks']);hi=global_upper(d,a);den=4*B*d['flow_ticks']
    return dict(passed=lo<=hi,objective=lo/den,lower_bound=lo/den,upper_bound=hi/den,lower_ticks=lo,upper_ticks=hi,denominator=den,
                lower_source='Feasible predictable two-state pair contracts; both jump incentives, value promises, flow payments and all history-dependent resource caps verified.',
                upper_source='All-contract own-event incentive and participation bound with a zonal continuous allocation relaxation.',
                model_scope='Heterogeneous incentive coefficients and site/zone capacities; objective over all promised-utility contracts under full effort.',**info)
