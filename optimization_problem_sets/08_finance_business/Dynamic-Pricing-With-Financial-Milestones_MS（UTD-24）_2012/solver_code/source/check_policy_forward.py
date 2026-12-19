"""Independently enclose a stored policy's return by propagating the initial distribution forward."""
import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

MASS = 1 << 46
SPLIT = 1 << 18
DEN = SPLIT**2


def lower_weights(mean):
    # Normalize about the mode; the omitted unnormalized geometric tail is
    # charged to the missing probability rather than rounded to a point value.
    mode = int(mean)
    values = [F(1)] * (mode+1)
    for k in range(mode,0,-1):
        values[k-1] = values[k] * k / mean
    k = mode
    while True:
        k += 1
        values.append(values[-1]*mean/k)
        tail = values[-1]*mean/(k+1)/(1-mean/(k+2))
        if tail*DEN**2 <= 1:break
    z = sum(values)+tail
    return [int(v*DEN//z) for v in values]


def floor_product(mass,w):
    a,b=mass//SPLIT,mass%SPLIT
    c,d=divmod(w,SPLIT)
    cross=a*d+b*c
    return a*c+cross//SPLIT+((cross%SPLIT)*SPLIT+b*d)//DEN


def check(ip,policy,certificate):
    raw=ip.read_bytes()
    data=json.loads(raw,parse_float=F)
    dual=json.loads(certificate.read_bytes())
    binding=hashlib.sha256(raw).hexdigest()
    if binding!=dual['input_sha256'] or data['F']['family']!='uniform':
        raise ValueError('The proposed upper bound is for another problem')
    c=data['C'];prices=data['p_bar'];T=data['T'];rate=data['Lambda']
    with np.load(policy,allow_pickle=False) as z:
        M=int(z['levels']);dt_price=F(str(z['price_step'].item()))
        times=[F(str(x)) for x in z['start_times']]+[F(T)]
        quotes=z['quotes']
        if not (M<=256 and M>0 and dt_price*M==prices and c==int(z['capacity'])
                and T==int(z['horizon']) and times[0]==0 and times==sorted(set(times))
                and quotes.shape==(len(times)-1,c+1,c*M+1) and quotes.dtype.kind=='u'
                and int(quotes.max())<=M):
            raise ValueError('Invalid executable price table')
    targets=sorted({0,*data['sales_target_times'],*data['revenue_target_times'],T})
    if not set(targets)<=set(times):
        raise ValueError('A policy time block spans a milestone')
    dist=np.zeros((c+1,c*M+1),dtype=np.int64);dist[0,0]=MASS
    pnl_lo=pnl_hi=F(0)
    cache={}
    for block,ac in enumerate(quotes):
        mean=(times[block+1]-times[block])*rate
        if mean<=0 or mean>32:raise ValueError('Incompatible uniformization interval')
        if mean not in cache:cache[mean]=lower_weights(mean)
        weights=cache[mean];mix=np.zeros_like(dist);state=dist
        for count,w in enumerate(weights):
            if count:
                following=np.zeros_like(state);following[c]=state[c]
                for s in range(c):
                    width=s*M+1; mass=state[s,:width]; j=ac[s,:width].astype(np.int64)
                    following[s,:width]+=mass*j//M
                    dest=np.arange(width)+j
                    np.add.at(following[s+1],dest,mass*(M-j)//M)
                state=following
            if w:mix+=floor_product(state,w)
        if not (0<=int(mix.sum())<=int(dist.sum())<=MASS):
            raise ArithmeticError('Probability accounting failed')
        dist=mix
        end=times[block+1]
        if end in targets[1:]:
            i=targets.index(end); a=data['beta_1'][i-1]; b=data['beta_2'][i-1]
            xi,zeta=data['xi'][i],data['zeta'][i]
            missing=MASS-int(dist.sum())
            max_penalty=a*xi+b*zeta
            known=F(0)
            for s,r in zip(*dist.nonzero()):
                penalty=a*max(0,xi-int(s))+b*max(0,zeta-int(r)*dt_price)
                known+=int(dist[s,r])*penalty
            pnl_hi-=known/MASS
            pnl_lo-=(known+missing*max_penalty)/MASS
    rev=sum(int(dist[s,r])*int(r) for s,r in zip(*dist.nonzero()))*dt_price
    pnl_lo+=rev/MASS
    pnl_hi+=(rev+(MASS-int(dist.sum()))*c*F(prices))/MASS
    # Separate audit of the deterministic revenue/quantity dual. Evaluate the
    # price quadratic at both endpoints and its stationary point, on each segment.
    a=list(map(F,dual['sales_multipliers']));b=list(map(F,dual['revenue_multipliers']))
    eta=F(dual['capacity_multiplier'])
    if (eta<0 or len(a)!=len(targets)-1 or len(b)!=len(a)
            or any(not 0<=x<=y for x,y in zip(a+b,data['beta_1']+data['beta_2']))):
        raise ValueError('Invalid dual prices')
    ub=eta*c-sum(x*y for x,y in zip(a,data['xi'][1:]))-sum(x*y for x,y in zip(b,data['zeta'][1:]))
    for k,(t0,t1) in enumerate(zip(targets,targets[1:])):
        revenue_factor=1+sum(b[k:]); qty_factor=sum(a[k:])-eta
        p0=(F(prices)-qty_factor/revenue_factor)/2
        candidates=[F(0),F(prices)]+([p0] if 0<p0<prices else [])
        ub+=(t1-t0)*max(rate*(1-p/F(prices))*(revenue_factor*p+qty_factor) for p in candidates)
    if ub!=F(dual['proven_upper']) or pnl_lo>pnl_hi or pnl_lo>ub:
        raise ArithmeticError('Policy or dual proof inconsistent')
    return dict(instance_id=data['metadata']['instance_id'],input_sha256=binding,
                policy_sha256=hashlib.sha256(policy.read_bytes()).hexdigest(),
                mass_lost=str(F(MASS-int(dist.sum()),MASS)),policy_lower=str(pnl_lo),
                policy_upper=str(pnl_hi),global_upper=str(ub),absolute_gap_upper=str(ub-pnl_lo))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for field in ('input','policy','dual','output'):ap.add_argument(field,type=Path)
    args=ap.parse_args()
    report=check(args.input,args.policy,args.dual)
    with args.output.open('x',encoding='utf8') as f:json.dump(report,f,indent=2)
