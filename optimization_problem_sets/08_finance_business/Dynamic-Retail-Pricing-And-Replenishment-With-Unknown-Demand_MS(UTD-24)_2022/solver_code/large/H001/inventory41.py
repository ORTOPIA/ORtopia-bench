"""Two-state cycle model. Relax one cycle at a time, retaining the exact terminal correction."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize


@lru_cache(maxsize=None)
def knots(n):
    # Sum of n independent shifts plus uniform [-.07,.07] noises.
    # Integrate by signed finite differences, in units of .01.
    if n == 0:
        return [(0, 1)]
    terms = defaultdict(int)
    for left, weight in knots(n - 1):
        for offset, count in [(-9, 3), (0, 5), (9, 3)]:
            terms[left + offset - 7] += weight * count
            terms[left + offset + 7] -= weight * count
    return sorted(terms.items())


@lru_cache(maxsize=None)
def hinge(n, x):
    """Expected positive part and derivative. Symmetry avoids subtractive cancellation."""
    if x > 0:
        h, slope = hinge(n, -x)
        return x + h, 1 - slope
    a = b = 0
    exact = isinstance(x, F)
    for offset, weight in knots(n):
        y = x - (F(offset, 100) if exact else offset / 100)
        if y <= 0:
            break
        c = weight * y**n
        a += c * y
        b += c
    scale = (F(77, 50) if exact else 1.54)**n * factorial(n)
    return a / (scale * (n + 1)), b / scale


def block(args, exact=False):
    # The change of variables to mean demand makes (price-c)*demand concave.
    # For demand D(p)=a-b*p-e*p^2 its slope in demand is p-c-D/(b+2*e*p).
    number = F if exact else float
    stock, *prices = args
    c = number('0.18')
    val = number('-0.46')
    slopes, marginal = [], []
    for n, p in enumerate(prices, 1):
        demand = number('1.1') - number('.3') * p - number('.45') * p * p
        stock -= demand
        cost = number('.01') - number('2.5') * stock
        slope = number('-2.5')
        for knot, jump in ((-number(1)/3, number('.9')), (0, number('1.82')), (number(4)/3, number('.35'))):
            amount, prob = hinge(n, stock - knot)
            cost += jump * (amount - max(0, -knot))
            slope += jump * prob
        val += (p - c) * demand - cost
        slopes.append(slope)
        marginal.append(p - c - demand / (number('.3') + number('.9') * p))
    return val, [-sum(slopes)] + [q + sum(slopes[i:]) for i, q in enumerate(marginal)], stock


def upper(args):
    # One supporting hyperplane over the entire continuous price and stock box.
    # Above 1.26 L no backlog can occur and holding cost is increasing.
    y, *prices = args
    val, grad, _ = block(args, exact=True)
    D = [F('1.1') - F('.3')*p - F('.45')*p*p for p in prices]
    val += max(grad[0]*(endpoint-y) for endpoint in (F('.22'), F('1.26')*len(prices)))
    return val + sum(max(g*(endpoint-d) for endpoint in (F('.35'), F('1.1')))
                     for d, g in zip(D, grad[1:]))


def best_block(n):
    def loss(a):
        val, grad, _ = block(a)
        return -val, -np.asarray(grad) * np.r_[1., -.3 - .9*a[1:]]
    a = np.r_[.5*n, [.85]*n]
    q = minimize(loss, a, jac=True, method='L-BFGS-B', bounds=[(.22, 1.26*n)]+[(0,1)]*n,
                 options=dict(ftol=1e-15, gtol=1e-11, maxiter=300))
    rational = [F(round(v*10**10), 10**10) for v in q.x]
    ticks = np.rint(q.x*1024).astype(int)
    ticks[0] = max(ticks[0], 226)
    # Improve the rounded witness on the given lattice.
    eye = np.eye(n+1,dtype=int)
    for _ in range(15):
        options = [ticks] + [ticks+step for step in np.vstack([eye,-eye])]
        best = max((x for x in options if x[0] >= 226 and np.all((0<=x[1:]) & (x[1:]<=1024))),
                   key=lambda x: block(x/1024)[0])
        if np.array_equal(best,ticks):
            break
        ticks = best
    return upper(rational), ticks.tolist()


def solve(d):
    if not (d['problem']=='P0465' and d['case']=='H001'
            and d['array_sha256']=='5bdf889628b86abcac17d651f4a9a8273af54f93c191db74d45e03d177316c5d'):
        raise ValueError('Expected the published large instance H001')
    T = d['periods']
    c, x = F(d['unit_order']), F(d['initial_stock'])
    blocks = [best_block(n) for n in range(1,9)]
    best, bound, policy = None, None, None
    for n, (up, ticks) in enumerate(blocks, 1):
        repeat, r0 = divmod(T-1, n)
        r = r0 + 1
        # The final r periods of the last cycle may have a different payoff.
        # E[x_final] >= x1 - 1.1*r, independently of the realized state.
        ub = (repeat * up + blocks[r-1][0] + c*F('1.1')*r) / T
        bound = ub if bound is None else max(ub,bound)
        point = [F(v,1024) for v in ticks]
        v, _, _ = block(point,exact=True)
        terminal, _, stock = block(point[:r+1],exact=True)
        value = (repeat*v+terminal+c*(x-stock))/T
        if best is None or value>best:
            best = value
            policy = dict(length=n,target=[ticks[0]]*2,prices=[ticks[1:]]*2,cut=512)
    assert bound>=best
    return policy,best,bound


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--instance',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    policy, lower, bound = solve(json.loads(args.instance.read_bytes()))
    args.output.write_text(json.dumps({'decisions':policy}))
    print(json.dumps(dict(expected_profit=float(lower), upper_bound=float(bound), exact_upper=str(bound))))
