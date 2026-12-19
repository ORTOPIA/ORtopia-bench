#!/usr/bin/env python3
"""P0488 · 具有随机到货和销售流失的有限期库存订货问题

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, small, medium=False):
    lead, periods, maximum = (2,256,3) if small else (3,1024,5) if medium else (4,9216,7)
    # Private simulator randomness is never passed to a policy. Store only
    # the realized exogenous sequences, not the underlying distribution.
    demand_max = maximum+2
    lower = rng.uniform(0.12,0.37)*maximum
    desc=dict(lead=lead,periods=periods,algorithm="Algorithm 1 replay uses exact sqrt(T), ceil epoch lengths and burn-in, truncates the final epoch, kappa2=1 for diagnostics only. No confidence bound is asserted.",maximum_order=maximum,demand_max=demand_max,
              supply_lower=lower,supply_upper=maximum,
              information="Unknown independent iid laws. Orders range continuously over [0,maximum_order]. Only the evaluator reads private arrays and the generation seed.",
              objective="Expected total holding and lost-sales cost (1) over independent replications.",
              supply="Receipt is min(maturing order, hidden capacity).",
              paper_difference="Synthetic continuous bounded laws. A replication is a feedback experiment. No optimality or learning guarantee.")
    return desc,dict(costs=np.array([rng.integers(100,301),rng.integers(700,1101)],dtype='i4'))


def generate_oracle(rng,d,a):
    """The evaluation harness must supply an independent private RNG."""
    n=d['periods']
    lo,hi=d['supply_lower'],d['supply_upper']
    while True:
        dx,dy=rng.uniform(1.1,2.5),rng.uniform(1.3,2.8)
        cx,cy=rng.uniform(1,2.5),rng.uniform(1.,2.5)
        demand_mean=d['demand_max']*dx/(dx+dy)
        supply_mean=lo+(hi-lo)*cx/(cx+cy)
        if demand_mean>supply_mean+.05*hi:
            break
    x=rng.beta(dx,dy,n)*d['demand_max']
    c=lo+(hi-lo)*rng.beta(cx,cy,n)
    return dict(demands=x,capacities=c,private_shapes=np.array([dx,dy,cx,cy]))


class EliminationPolicy:
    """Observe sales and receipts only. Reconstruct each lower order's
    inventory and eliminate by (8) before the next epoch starts."""
    def __init__(self,d,a,kappa2=1.):
        import math
        self.n,self.start=1,1
        self.T,self.L=d['periods'],d['lead']
        self.kappa2=kappa2
        self.warm=math.ceil(kappa2*max(math.log(self.T),2*self.L))
        self.h,self.b=map(float,a['costs'])
        self.active=np.linspace(0,d['maximum_order'],1+math.isqrt(self.T))
        self.sizes=[len(self.active)]
        self.reset()

    def reset(self):
        import math
        self.end=self.start+math.ceil(self.kappa2*max(4**(self.n+1)*math.log(self.T),3*self.L))
        self.total=np.zeros_like(self.active)
        self.count=0
        self.simulated=None

    def __call__(self,public,t,stock,pipeline,receipt,prior_sales):
        if t==self.end:
            if not self.count:
                raise ValueError('No post-burn-in observations')
            mean=self.total/self.count
            self.active=self.active[mean<=min(mean)+(self.h+self.b)*2**(-self.n-1)]
            self.sizes.append(len(self.active))
            self.start=t
            self.n+=1
            self.reset()
        if t>=self.start+self.L:
            if self.simulated is None:
                self.simulated=np.full_like(self.active,stock)
            else:
                self.simulated=np.maximum(0,self.simulated+self.previous_supply-prior_sales) if stock>0 else np.zeros_like(self.active)
            supplied=np.minimum(self.active,receipt)
            if t>=self.start+self.warm:
                self.total+=self.h*self.simulated-self.b*supplied
                self.count+=1
            self.previous_supply=supplied
        return float(self.active[-1])


def replay(d,a,policy,oracle):
    """Evaluate a nonanticipative policy on one private path. Never reveal lost sales."""
    stock=total=0.
    pipeline=[0.]*d['lead']
    prior_sales=None
    h,b=map(float,a['costs'])
    public={k:d[k] for k in ('periods','lead','maximum_order','supply_lower','supply_upper','demand_max')}
    public.update(holding=h,lost_sales=b)
    for t in range(d['periods']):
        receipt=min(pipeline[0],float(oracle['capacities'][t]))
        order=float(policy(public.copy(),t+1,stock,tuple(pipeline),receipt,prior_sales))
        if not 0<=order<=d['maximum_order']:
            raise ValueError('Order outside the continuous domain')
        demand=float(oracle['demands'][t])
        prior_sales=min(stock+receipt,demand)
        stock=stock+receipt-prior_sales
        total+=h*stock+b*(demand-prior_sales)
        pipeline=pipeline[1:]+[order]
    return total


def structure(d,a):
    return dict(private_laws=set(a)=={"costs"},
                variable_supply=0<d['supply_lower']<d['supply_upper']==d['maximum_order'],
                adaptive_horizon=d['periods']>2*d['lead'],
                positive_costs=bool(a['costs'][1]>a['costs'][0]>0))


PROBLEM = "P0488"
EXTENSION = False
SCOPE = "未知分布下的连续订货和截尾反馈"
DIFFERENCE = ""
RETIRED_OPTIONS = {}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
