"""Full-policy enclosure and executable posted-price policy for uniform willingness to pay.

The buyer count is independent of all pricing decisions. In each time block
the upper recursion reveals this count but not the buyers' valuations. It
rounds credited revenue upward and bounds the sale probability over every
continuous price interval. The lower policy uses only observed sales, revenue
and the current time block. Integer rounding and omitted Poisson mass are
directed outwards throughout. See the accompanying proof.
"""
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np

PROB_UNIT = 1 << 36
SPLIT = 1 << 18


@lru_cache(maxsize=None)
def poisson_lower_masses(mean):
    """Integer lower bounds on each probability, with a rigorously bounded tail."""
    weights = [F(1)]
    for k in range(1, 4096):
        weights.append(weights[-1] * mean / k)
        if k > mean + 1:
            tail = weights[-1] * mean / (k+1) / (1-mean/(k+2))
            if tail * (1 << 50) < sum(weights):
                break
    else:
        raise ValueError('Subdivide the time block further')
    total_upper = sum(weights) + tail
    masses = [int(w*PROB_UNIT//total_upper) for w in weights]
    while not masses[-1]:
        masses.pop()
    return masses


def scale_integer(value):
    q = F(value)
    if q.denominator != 1:
        raise ArithmeticError('Value is not exactly representable at this scale')
    return q.numerator


def action_step(values, capacity, levels, upper=False, return_policy=False):
    """One potential buyer, either a grid-price feasible choice or an outer relaxation."""
    out = values.copy()
    actions = np.full(values.shape, levels, dtype=np.uint16) if return_policy else None
    for sold in range(capacity):
        width = sold*levels+1
        base = values[sold,:width]
        best = np.zeros(width, dtype=np.int64)
        start = 1 if upper else 0
        for j in range(start,levels+1):
            advantage = values[sold+1,j:j+width]-base
            numerator = (levels-j+int(upper))*advantage
            if return_policy:
                better = numerator > best
                actions[sold,:width][better] = j
            np.maximum(best, numerator, out=best)
        out[sold,:width] += (best + (levels-1 if upper else 0)) // levels
    return out,actions


def fixed_action_step(values, actions, capacity, levels):
    out = values.copy()
    for sold in range(capacity):
        width=sold*levels+1
        j=actions[sold,:width].astype(np.int64)
        gain=values[sold+1,np.arange(width)+j]-values[sold,:width]
        out[sold,:width]+=(gain*(levels-j))//levels
    return out


def block(upper,lower,mean,capacity,levels,reward_min,reward_max):
    masses=poisson_lower_masses(mean)
    # Use a causal quote table from the midpoint look-ahead. The table never
    # depends on the buyer count subsequently realized in this time block.
    forecast=lower
    for _ in range(int(mean/2)):
        forecast,_=action_step(forecast,capacity,levels)
    _,actions=action_step(forecast,capacity,levels,return_policy=True)
    missing=PROB_UNIT-sum(masses)
    hi_a=np.full(upper.shape,(missing//SPLIT)*reward_max,dtype=np.int64)
    hi_b=np.full(upper.shape,(missing%SPLIT)*reward_max,dtype=np.int64)
    lo_a=np.full(lower.shape,(missing//SPLIT)*reward_min,dtype=np.int64)
    lo_b=np.full(lower.shape,(missing%SPLIT)*reward_min,dtype=np.int64)
    for k,w in enumerate(masses):
        if k:
            upper,_=action_step(upper,capacity,levels,upper=True)
            lower=fixed_action_step(lower,actions,capacity,levels)
        hi_a+=(w//SPLIT)*upper
        hi_b+=(w%SPLIT)*upper
        lo_a+=(w//SPLIT)*lower
        lo_b+=(w%SPLIT)*lower
    upper=hi_a//SPLIT+((hi_a%SPLIT)*SPLIT+hi_b+PROB_UNIT-1)//PROB_UNIT
    lower=lo_a//SPLIT+((lo_a%SPLIT)*SPLIT+lo_b)//PROB_UNIT
    return upper,lower,actions


def solve(source, policy_file, levels=32, mean_limit=16):
    raw=source.read_bytes()
    d=json.loads(raw,parse_float=F)
    c=d['C'];horizon=d['T'];limit=F(d['p_bar']);rate=F(d['Lambda'])
    if (type(c) is not int or c<1 or d['F']['family']!='uniform' or limit<=0 or
            rate<=0 or horizon<=0 or not 1<=mean_limit<=32 or not 2<=levels<=256):
        raise ValueError('Unsupported input or resolution')
    times=sorted({0,*d['sales_target_times'],*d['revenue_target_times'],horizon})
    if not all(len(d[k])==len(times) for k in ('zeta','xi')):
        raise ValueError('Milestone dates or target dimensions do not match')
    if any(len(d[k])!=len(times)-1 for k in ('beta_1','beta_2')):
        raise ValueError('Penalty vector size mismatch')
    step=limit/levels
    constants=[step,*[F(x)*y for x,y in zip(d['beta_1'], d['xi'][1:])],
               *[F(x)*y for x,y in zip(d['beta_2'],d['zeta'][1:])],
               *[F(x)*step for x in d['beta_2']],*d['beta_1']]
    if any(x<0 for x in constants):raise ValueError('Expected nonnegative target penalties')
    scale=math.lcm(1<<16,*(F(x).denominator for x in constants))
    reward_max=scale_integer(c*limit*scale)
    reward_min=-sum(scale_integer((F(a)*x+F(b)*z)*scale) for a,x,b,z in
                    zip(d['beta_1'],d['xi'][1:],d['beta_2'],d['zeta'][1:]))
    numblocks=sum(math.ceil(rate*(v-u)/mean_limit) for u,v in zip(times,times[1:]))
    # A directed round-off can lose at most one value tick per buyer/mixture.
    # Bound all int64 intermediates, including unreachable rectangular entries.
    magnitude=reward_max-reward_min+numblocks*4096+100
    if magnitude * (4097*SPLIT) + 2*PROB_UNIT >= (1<<62):
        raise ValueError('Value or Poisson accumulation exceeds certified int64 capacity')
    revenue=np.arange(c*levels+1,dtype=np.int64)*scale_integer(step*scale)
    lower=np.tile(revenue,(c+1,1));upper=lower.copy()
    actions=[];boundaries=[]
    for i in range(len(times)-1,0,-1):
        target=F(d['zeta'][i]);b2=F(d['beta_2'][i-1])
        revenue_penalty=np.maximum(0,scale_integer(b2*target*scale)
                                     -np.arange(len(revenue))*scale_integer(b2*step*scale))
        for sold in range(c+1):
            width=sold*levels+1
            sales_penalty=scale_integer(max(0,F(d['xi'][i])-sold)*d['beta_1'][i-1]*scale)
            for table in (lower,upper):
                table[sold,:width]-=sales_penalty+revenue_penalty[:width]
        delta=F(times[i]-times[i-1])
        nblocks=math.ceil(rate*delta/mean_limit)
        mean=rate*delta/nblocks
        for j in range(nblocks):
            upper,lower,ac=block(upper,lower,mean,c,levels,reward_min,reward_max)
            if upper[0,0]<lower[0,0]:raise ArithmeticError('Interval inverted')
            actions.append(ac)
            boundaries.append(str(times[i]-delta*(j+1)/nblocks))
    np.savez_compressed(policy_file,quotes=np.asarray(actions[::-1]),start_times=boundaries[::-1],
                        levels=levels,price_step=str(step),capacity=c,horizon=horizon)
    lo,hi=F(int(lower[0,0]),scale),F(int(upper[0,0]),scale)
    return dict(instance_id=d['metadata']['instance_id'],input_sha256=hashlib.sha256(raw).hexdigest(),
                policy_sha256=hashlib.sha256(policy_file.read_bytes()).hexdigest(),
                method='continuous_price_full_policy_poisson_information_relaxation',
                lower=str(lo),upper=str(hi),absolute_gap_upper=str(hi-lo),
                display=[float(lo),float(hi)],levels=levels,time_blocks=numblocks)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('policy',type=Path);ap.add_argument('report',type=Path)
    ap.add_argument('--levels',type=int,default=32);ap.add_argument('--mean-limit',type=int,default=16)
    args=ap.parse_args()
    answer=solve(args.input,args.policy,args.levels,args.mean_limit)
    args.report.write_text(json.dumps(answer,indent=2),encoding='utf8')
    print(answer['display'])
