"""Seeded two-class, two-server heavy-traffic family, equations (2.1)–(2.16)."""
from fractions import Fraction as F
import math
import random


def _group(seq):
    return {"arrival": seq[:2], "service": [seq[2:4], seq[4:]]}


def _draw(r, n):
    # Denominators cancel to powers of two in both rate and endpoint data.
    factors = [25*j for j in r.sample(range(12, 23), 2)]
    alpha = [F(a, 256) for a in factors]
    u = r.randint(8, 17)
    beta = [F(u, 25), F(25-u, 25)]
    # Preserve EXACT binary representation after JSON conversion. For
    # both endpoints, beta_0*x_0=z and beta_1*x_1=load-z. Reject any
    # numerator for which simplifying x_0 or x_1 leaves an odd factor.
    def exact_endpoints(m):
        for z in (max(0, m-64*(25-u)),min(m,64*u)):
            for den in (F(z,64*u).denominator,F(m-z,64*(25-u)).denominator):
                if den & (den-1):
                    return False
        return True
    possible=[m for m in range(320,1281) if m not in (64*u,64*(25-u)) and exact_endpoints(m)]
    margin = r.choice(possible)
    load = F(margin, 1600)
    first = [alpha[0]*load, alpha[1]*(1-load)]
    first.extend(ai*b for ai in alpha for b in beta)
    endpoints = []
    for z in (max(F(0), load-beta[1]), min(load, beta[0])):
        effort = [z/beta[0], (load-z)/beta[1]]
        endpoints.append([effort, [1-x for x in effort]])
    second = [F(r.randint(-12, 23), 128) for _ in range(2)]
    second.extend(F(r.randint(-16, 92), 128) for _ in range(4))
    rates = [n*f + math.isqrt(n)*d + F(1, 32) for f,d in zip(first, second)]
    h = [F(r.randint(21, 90), 32) for _ in range(2)]
    discount = F(r.randint(10, 30), 16)
    laws, cv = [], []
    for _ in range(6):
        m = r.choice((2, 4, 8))
        x = F(r.randint(10, 25), 32)
        laws.append(dict(atoms=[float(1-x), float(1+(m-1)*x)], probabilities=[1-1/m, 1/m]))
        cv.append(x*x*(m-1))
    b, v = [], []
    for X in endpoints:
        b.append(sum((second[i]-sum(X[i][k]*second[2+2*i+k] for k in range(2)))/alpha[i]
                     for i in range(2)))
        v.append(sum((first[i]*cv[i]+sum(X[i][k]*first[2+2*i+k]*cv[2+2*i+k] for k in range(2)))
                     /alpha[i]**2 for i in range(2)))
    derived = dict(alpha=list(map(float,alpha)), beta=list(map(float,beta)), optimal_load=1.,
                   multiplicity_witnesses=[[[float(x) for x in row] for row in X] for X in endpoints],
                   centered_rates=_group([float(y-n*f)/math.sqrt(n) for y,f in zip(rates,first)]),
                   squared_cv=_group(list(map(float,cv))),
                   arrival_clocks=[dict(i=i+1,rate=float(rates[i])) for i in range(2)],
                   service_clocks=[[dict(i=i+1,k=k+1,rate=float(rates[2+2*i+k])) for k in range(2)] for i in range(2)])
    def probability():
        x = r.randint(1,15)/16
        return [x, 1-x]
    p = dict(n=n,first_order=_group(list(map(float,first))),
             second_order=_group(list(map(float,second))),
             system_rates=_group(list(map(float,rates))),renewal=_group(laws),
             randomization=dict(initial=probability(),transition=[probability(),probability()]),
             derived=derived,holding_costs=list(map(float,h)), discount_rate=float(discount))
    base = dict(classes=2,servers=2,activities=4,primitive_streams=6,initial_population=[0,0],
                class_factor_numerators_over_256=factors,server_margin_numerators_over_25=[u,25-u],
                class1_margin_numerator_over_1600=margin,
                probability_space="Six independent IID primitive streams and an independent auxiliary Markov chain, shared across system indices.",
                sequence_extension="At index n use n*f + floor(sqrt(n))*d + 1/32. Laws and costs are fixed along the sequence.",
                witness="The ordered static LP endpoints are in derived.multiplicity_witnesses.")
    return base,p,b,v,min(cost*factor for cost,factor in zip(h,alpha))


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    idx = seed % (4 if scale=="medium" else 3)
    key = f"{scale}_{idx+1:02}"
    n = {"small":[16,24,32],"medium":[48,64,80,96],"large":[144,192,256]}[scale][idx]
    limit = {"small":100,"medium":10000,"large":1000000}[scale]
    steps = {"small":[15,17,20],"medium":[145,150,155,160],"large":[1415,1450,1500]}[scale][idx]
    dx = {"small":.46,"medium":.25,"large":.135}[scale]*r.uniform(.85,1.12)
    # Retain both Theorem 2.11 regimes. The monotonicity test also supports
    # nonnegative transition coefficients on this auxiliary numerical grid.
    switching = idx!=0
    for _ in range(512):
        base,p,b,v,weight = _draw(r,n)
        if (b[0]-b[1])*(v[0]-v[1])==0:
            continue
        if ((b[0]-b[1])*(v[0]-v[1])<0)!=switching:
            continue
        if all(y>dx*abs(x) for x,y in zip(b,v)):
            break
    else:
        raise ValueError("No admissible renewal family sampled")
    construction = dict(base=base,evaluation_seed=int(seed),model_id="P0505-heavy-traffic-v2",
                        origin="Seeded synthetic family under (2.7)–(2.14), finite positive atomic renewal laws.")
    original = dict(instance_id=key,size=scale,scale=n,construction=construction,parameters=p)
    return dict(id=key,paper="06",threshold=limit,seed=int(seed),base_instance=original,
                drifts=list(map(str,b)),variances=list(map(str,v)),workload_cost_multiplier=str(weight),
                steps=steps,spacing=dx), {}


PROBLEM = "P0505"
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
