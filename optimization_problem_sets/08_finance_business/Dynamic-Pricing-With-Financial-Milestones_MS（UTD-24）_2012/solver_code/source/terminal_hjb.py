"""Certify the full continuous-price HJB when a terminal revenue shortfall is linear.

The numerical ODE integration proposes a continuous polynomial. The verifier
uses rational Bernstein coefficients to bound its HJB residual over every time
interval and all inventory levels. No accuracy assumption about SciPy is used.
"""
import argparse
import hashlib
import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path


def parameters(path):
    data = json.loads(path.read_text(encoding='utf-8-sig'), parse_float=F)
    capacity, horizon = data['C'], data['T']
    if (not isinstance(capacity, int) or capacity <= 0 or horizon <= 0
            or data['F']['family'] != 'uniform' or data['Lambda'] <= 0
            or data['p_bar'] <= 0 or data['sales_target_times'] != [horizon]
            or data['revenue_target_times'] != [horizon]):
        raise ValueError('This certificate covers a single terminal milestone and uniform demand')
    price = F(data['p_bar'])
    target = F(data['zeta'][1])
    if target < capacity * price:
        raise ValueError('The terminal revenue shortfall is not always linear')
    penalty = F(data['beta_2'][0])
    terminal = [-F(data['beta_1'][0]) * max(0, data['xi'][1] - s) - penalty * target
                for s in range(capacity + 1)]
    return capacity, horizon, F(data['Lambda']), price * (1 + penalty), terminal


@lru_cache(maxsize=None)
def interpolation_matrix(degree):
    # Invert sampling at j/degree on the Bernstein basis by exact elimination.
    rows = []
    for j in range(degree + 1):
        t = F(j, degree)
        rows.append([comb(degree, k) * t**k * (1 - t)**(degree-k) for k in range(degree+1)]
                    + [int(k == j) for k in range(degree+1)])
    for i in range(degree + 1):
        pivot = rows[i][i]
        if not pivot:
            raise ArithmeticError('Singular interpolation system')
        rows[i] = [x / pivot for x in rows[i]]
        for j in range(degree+1):
            if i != j:
                m = rows[j][i]
                rows[j] = [x-m*y for x, y in zip(rows[j], rows[i])]
    return [r[degree+1:] for r in rows]


@lru_cache(maxsize=None)
def weights(n, m, k):
    return [(i, F(comb(n, i)*comb(m, k-i), comb(n+m, k)))
            for i in range(max(0, k-m), min(n, k)+1)]


def propose(source, target, intervals, degree):
    import numpy as np
    from scipy.integrate import solve_ivp
    capacity, horizon, rate, total_price, terminal = parameters(source)
    m = float(total_price)

    def rhs(time_left, values):
        gain = values[1:] - values[:-1]
        quote_fraction = np.clip((m-gain)/(2*m), 0, 1)
        return np.r_[float(rate)*(1-quote_fraction)*(m*quote_fraction+gain), 0.]

    grid = np.linspace(0, horizon, intervals * degree + 1)
    result = solve_ivp(rhs, [0,horizon], [float(x) for x in terminal],
                       method='DOP853', rtol=2e-13, atol=3e-13, t_eval=grid)
    if not result.success or result.y.shape != (capacity+1, len(grid)):
        raise RuntimeError(result.message)
    scale = 10**12
    data = dict(input_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                intervals=intervals, degree=degree, scale=scale,
                sampled_values=np.rint(result.y*scale).astype('int64').tolist())
    target.write_text(json.dumps(data, separators=(',',':')), encoding='utf8')


def verify(source, proposal):
    capacity, horizon, rate, m, terminal = parameters(source)
    doc = json.loads(proposal.read_bytes())
    if doc['input_sha256'] != hashlib.sha256(source.read_bytes()).hexdigest():
        raise ValueError('Input differs from the polynomial proposal')
    n, intervals, scale = doc['degree'], doc['intervals'], doc['scale']
    if not (2 <= n <= 12 and 1 <= intervals <= 100000 and type(scale) is int and scale > 0):
        raise ValueError('Invalid polynomial dimensions')
    samples = doc['sampled_values']
    if len(samples) != capacity+1 or any(len(v)!=n*intervals+1 or
               any(type(x) is not int for x in v) for v in samples):
        raise ValueError('Invalid inventory or time grid')
    mat = interpolation_matrix(n)
    h = F(horizon, intervals)
    lo = min(x-F(samples[i][0],scale) for i,x in enumerate(terminal))
    hi = max(x-F(samples[i][0],scale) for i,x in enumerate(terminal))
    for block in range(intervals):
        start = block*n
        coeff = []
        for row in samples:
            values = row[start:start+n+1]
            coeff.append([sum(w*x for w,x in zip(weights_row,values))/scale for weights_row in mat])
        lower, upper = [], []
        for s in range(capacity+1):
            d = [n*(a-b)/h for a,b in zip(coeff[s][1:],coeff[s][:-1])]
            if s == capacity:
                lower.append(-max(d)); upper.append(-min(d)); continue
            gain = [y-x for x,y in zip(coeff[s],coeff[s+1])]
            if min(gain) < -m or max(gain) > m:
                raise ValueError('Could not enclose the unconstrained price optimizer in [0,p_bar]')
            a = [m+x for x in gain]
            residual = []
            for k in range(2*n+1):
                square = sum(w*a[i]*a[k-i] for i,w in weights(n,n,k))
                derivative = sum(w*d[i] for i,w in weights(n-1,n+1,k))
                residual.append(rate*square/(4*m) - derivative)
            lower.append(min(residual)); upper.append(max(residual))
        lo += h*min(lower)
        hi += h*max(upper)
    center = F(samples[0][-1],scale)
    return dict(input_sha256=doc['input_sha256'], polynomial_sha256=hashlib.sha256(proposal.read_bytes()).hexdigest(),
                method='uniform-price Poisson HJB, terminal linear shortfall, rational Bernstein residual comparison',
                inventory_levels=capacity+1, intervals=intervals, degree=n,
                optimal_value_lower=str(center+lo), optimal_value_upper=str(center+hi),
                greedy_policy_value_lower=str(center+lo), policy_absolute_gap_upper=str(hi-lo),
                numeric_display=[float(center+lo),float(center+hi)])


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('action', choices=['propose','verify'])
    ap.add_argument('input', type=Path)
    ap.add_argument('polynomial', type=Path)
    ap.add_argument('--intervals', default=512, type=int)
    ap.add_argument('--degree', default=6, type=int)
    ap.add_argument('--report', type=Path)
    args=ap.parse_args()
    if args.action=='propose':
        propose(args.input,args.polynomial,args.intervals,args.degree)
    else:
        report=verify(args.input,args.polynomial)
        if args.report:
            args.report.write_text(json.dumps(report,indent=2),encoding='utf8')
        print(report['numeric_display'])
