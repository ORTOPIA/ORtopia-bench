#!/usr/bin/env python3
"""Draw service, travel, demand and observed-state inputs for the D-ALP."""

import random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positive_dyadic_pmf(rng, count):
    """Positive integer composition of 128 with a minimum of eight per cell."""
    remainder = 128 - 8 * count
    cuts = [0] + sorted(rng.sample(range(1, remainder), count - 1)) + [remainder]
    units = [8 + cuts[i + 1] - cuts[i] for i in range(count)]
    require(sum(units) == 128 and min(units) > 0, 'PMF construction failed')
    return [u / 128 for u in units]


def generate(seed,scale="large"):
    r=random.Random(seed)
    b,K,L={'small':(1,2,2),'medium':(2,2,3),'large':(3,3,4)}[scale]
    def mat(f):
        return [[f(k,l) for l in range(L)] for k in range(K)]
    def tensor(f):
        return [mat(lambda k,l:f(k,l,t)) for t in range(2)]
    pos=[(0,0)]+r.sample([(x,y) for x in range(1,14) for y in range(1,14)],L)
    travel=[[ (abs(x-i)+abs(y-j))*(1+(x+y)/64)/64 for i,j in pos] for x,y in pos]
    service=[r.randint(20,44)/64 for _ in range(K)]
    p=[r.randint(32,96)/128 for _ in range(K)]
    law=mat(lambda k,l:dict(family='finite_pmf',probabilities=positive_dyadic_pmf(r,b+1)))
    w=dict(rejection=r.randint(12,48)/16,diversion=r.randint(8,40)/16,
           overtime=r.randint(6,32)/16,travel=r.randint(4,24)/16)
    eps=r.randint(4,16)/64
    x=tensor(lambda k,l,t:[0,0] if t else [r.randint(1,b),r.randint(1,2*b)])
    mu=mat(lambda k,l:sum(j*q for j,q in enumerate(law[k][l]['probabilities'])))
    duration=sum(sum(row)*service[k] for k,slab in enumerate(x[0]) for row in slab)
    day=duration+sum(travel[i][(i+1)%(L+1)] for i in range(L+1))
    cache=dict(T=2, expected_visits=[1+v for v in p],
               continuation_probability=[[1,v] for v in p],arrival_mean=mu,
               R=[w['rejection']*(1+v)*e for v,e in zip(p,service)],
               Z=[w['diversion']*e for e in service],U=w['overtime'],Q=w['travel'],
               relevance_x=tensor(lambda k,l,t:[0,0] if t else [eps,eps]),
               relevance_y=mu,transition_expectation=dict(operator='equation_19'),
               immediate_cost=dict(operator='equation_14'))
    return dict(K=K,L=L,h=[1]*K,first_visit_target=[2]*K,max_visits=[2]*K,
                x_max=tensor(lambda k,l,t:[0,0] if t else [b,2*b]),y_max=mat(lambda *_:b),
                service_time=service,travel_time=travel,M=8*b*K*L,
                visit_count_pmf=[[0,1-v,v] for v in p],arrival_laws=law,
                gamma=r.randint(32,51)/64,weights=w,epsilon=eps,
                observed_state=dict(x=x,y=mat(lambda *_:r.randint(1,b))),
                shift_length=day*.94,overtime_limit=day*.12,derived=cache),{}


PROBLEM = "P0452"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
