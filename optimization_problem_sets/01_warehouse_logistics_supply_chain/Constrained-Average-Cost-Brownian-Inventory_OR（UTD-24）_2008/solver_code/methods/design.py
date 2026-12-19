"""Generate ten synthetic inputs for the joint, infinite-horizon model in Section 7.

The fixed seed reproduces the registered Brownian and cost parameters. The
design first samples those primitives, constructs a band and calibrates the
capacity and impulse limits. Solver inputs contain no optimality witnesses.
"""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import random
from tempfile import NamedTemporaryFile


PLAN = (
    ('small', 1, ('M', 'u')),
    ('small', 2, ('d',)),
    ('small', 3, ('u',)),
    ('medium', 1, ('M',)),
    ('medium', 2, ('u', 'd')),
    ('medium', 3, ()),
    ('medium', 4, ('M', 'u', 'd')),
    ('large', 1, ('M', 'd')),
    ('large', 2, ('u', 'd')),
    ('large', 3, ('M', 'u')),
)


DRIFT_SIGN = {'small': -1, 'medium': 0, 'large': 1}


RANGES = {
    'sigma_squared': (1.4, 2.1), 'K': (0.75, 2.30), 'L': (0.55, 1.80),
    'k': (0.15, 0.55), 'ell': (0.18, 0.60), 'h': (0.75, 1.60),
}


DRIFT_MAGNITUDE = (0.25, 0.44)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def derived(p):
    result = {'beta': 2.0 * p['mu'] / p['sigma_squared']}
    if p['mu'] == 0:
        result['sigma_2'] = p['sigma_squared']
    return result


def band(q, Q, S):
    return {'q': q, 'Q': Q, 'S': S, 's': S - Q, 'Delta': Q - q}


def increasing_root(function, target):
    """Bracket the positive root of an increasing function with f(0)=0."""
    lo, hi = 0.0, 1.0
    while function(hi) < target:
        hi *= 2.0
        require(hi <= 64.0, 'Root outside the generator planning range')
    for _ in range(64):
        mid = (lo + hi) / 2.0
        if mid == lo or mid == hi:
            break
        if function(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2.0


def section7_reference(p, prices):
    """Forward evaluation from costs, diffusion data and chosen shadow prices.

    Complementarity permits replacing tau*d by tau*s and eta*u by eta*q.
    For fixed multipliers this makes the three equations triangular. No cost
    or diffusion coefficient is recovered from band coordinates.
    """
    lam, eta, tau = (prices[k] for k in ('M', 'u', 'd'))
    mu, v, h = p['mu'], p['sigma_squared'], p['h']
    c = p['k'] + eta + p['ell'] + tau
    if mu == 0:
        rate = h / v
        s = increasing_root(lambda x: rate * x**3 / 6 + (lam / 2 + tau) * x, p['L'])
        gap = increasing_root(lambda x: x * (rate * (x + s) + lam / s), c)
        q = increasing_root(lambda x: x*x * (rate * (x/3 + gap + s/2) + lam/(2*s))
                            + eta*x, p['K'])
    else:
        beta = p['derived']['beta']
        t = abs(beta)

        def decrease_cost(x):
            # The holding term is even in the sign of drift. The multiplier
            # term uses the signed beta, as required by (78).
            holding = h*x/abs(mu) * (x * (0.5 + 1/math.expm1(t*x)) - 1/t)
            capacity = lam * (x / (-math.expm1(-beta*x)) - 1/beta)
            return holding + capacity + tau*x

        s = increasing_root(decrease_cost, p['L'])
        W = (h*s + mu*lam) / (-math.expm1(-beta*s))
        gap = increasing_root(lambda x: (W*math.expm1(beta*x) - h*x)/mu, c)
        Wd = W * math.exp(beta*gap)
        q = increasing_root(lambda x: (Wd * (math.expm1(beta*x)/beta - x)
                                       - h*x*x/2)/mu + eta*x, p['K'])
    result = band(q, q + gap, q + gap + s)
    require(result['q'] > 0 and result['s'] > 0 and result['Delta'] >= 0,
            'Reference violates the band domain')
    return result


def calibrate_limits(ref, prices, rng):
    q, s, S = ref['q'], ref['s'], ref['S']
    M = S if prices['M'] else S * (1 + rng.uniform(0.04, 0.16))
    u = q if prices['u'] else q + rng.uniform(0.07, 0.24) * min(q, S-q)
    d = s if prices['d'] else s + rng.uniform(0.06, 0.20) * min(s, S-s)
    require(0 < u < M and 0 < d < M, 'A generated jump cap is redundant with capacity')
    return {'M': M, 'u': u, 'd': d}


def primal_trace(p, b, expected_violation=None):
    q, Q, S, s = (b[k] for k in ('q', 'Q', 'S', 's'))
    slack = {'q_positive': q, 'reset_order': Q-q, 's_positive': s,
             'M': p['M']-S, 'u': p['u']-q, 'd': p['d']-s}
    violations = {k for k, x in slack.items() if x < 0 or
                  (k in ('q_positive', 's_positive') and x == 0)}
    expected = set() if expected_violation is None else {expected_violation}
    require(violations == expected, f'Unexpected violated primal rows: {violations}')
    scales = {'q_positive': p['u'], 'reset_order': p['M'], 's_positive': p['d'],
              'M': p['M'], 'u': p['u'], 'd': p['d']}
    normal = {k: x/scales[k] for k, x in slack.items()}
    return {'slack': slack, 'normalized_slack': normal,
            'active_closed_rows': [k for k in ('reset_order', 'M', 'u', 'd') if slack[k] == 0]}


def alternatives(p):
    M, u, d = (p[k] for k in ('M', 'u', 'd'))
    s = d/2
    Q = M-s/2
    over_M = band(u/3, Q, Q+s)
    q = (u+M)/2
    over_u = band(q, q, q + min(d, M-q)/2)
    s = (d+M)/2
    q = min(u, M-s)/2
    over_d = band(q, q, q+s)
    result = {}
    for key, b in [('M', over_M), ('u', over_u), ('d', over_d)]:
        trace = primal_trace(p, b, expected_violation=key)
        result[key] = {'band': b, 'six_row_slacks': trace['slack'],
                       'violation_in_inventory_units': -trace['slack'][key]}
    return result


def build(tier, index, active, seed):
    rng = random.Random(str(seed))
    data = {key: rng.uniform(*bounds) for key, bounds in RANGES.items()}
    sign = DRIFT_SIGN[tier]
    data['mu'] = sign*rng.uniform(*DRIFT_MAGNITUDE) if sign else 0.0
    data['derived'] = derived(data)
    unit = data['k'] + data['ell']
    prices = {k: unit*rng.uniform(0.35, 0.85) if k in active else 0.0
              for k in ('M', 'u', 'd')}
    design = section7_reference(data, prices)
    data.update(calibrate_limits(design, prices, rng))
    # Test the decimal data exactly as a downstream JSON reader receives it.
    limits = {k: Fraction(str(data[k])) for k in ('M','u','d')}
    q0, Q0, S0 = (Fraction(str(design[k])) for k in ('q','Q','S'))
    q, S = min(q0, limits['u']), min(S0, limits['M'])
    Q = max(q, Q0, S - limits['d'])
    require(0 < q <= Q < S <= limits['M'] and q <= limits['u']
            and S-Q <= limits['d'], 'The calibrated decimal instance lacks its design witness')
    alternatives(data)  # Each cap can be violated while satisfying the other five rows.
    return dict(metadata={'instance_id': f'{tier}_{index:02d}', 'size': tier, 'seed': seed,
                          'size_axis': 'drift sign', 'original_decisions': 3,
                          'original_primal_inequalities': 6, 'origin': 'synthetic'}, **data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, default=Path(__file__).with_name('instances'))
    parser.add_argument('--seed', type=int, default=20260727)
    parser.add_argument('--flat', action='store_true', help='Write all ten JSON files into one directory')
    args = parser.parse_args()
    items = [build(tier, idx, active, args.seed+n) for n,(tier,idx,active) in enumerate(PLAN)]
    for row in items:
        metadata = row['metadata']
        directory = args.output_dir if args.flat else args.output_dir / metadata['size']
        directory.mkdir(parents=True, exist_ok=True)
        target = directory / (metadata['instance_id']+'.json')
        with NamedTemporaryFile('w', dir=directory, suffix='.tmp', encoding='utf-8', delete=False) as file:
            file.write(json.dumps(row, ensure_ascii=False, allow_nan=False, indent=2)+'\n')
            staged = Path(file.name)
        staged.replace(target)
    print(f'Generated {len(items)} instances from seed {args.seed}.')


if __name__ == '__main__':
    main()
