"""Single-bus dispatch. All outage vectors follow the input order."""
import numpy as np


def vector(xs, n, label):
    x = np.asarray(xs)
    if x.shape != (n,) or x.dtype.kind not in 'fiu' or not np.isfinite(x).all():
        raise ValueError(f'{label}: expected {n} finite numbers')
    return x.astype(float)


def power_grid_arrays(d):
    n, s, r = len(d['upper']), len(d['outages']), d['responder']
    if not s or any(type(i) is not int or not 0 <= i < n for i in [r, *d['outages']]):
        raise ValueError('Invalid generator ID')
    out = np.array(d['outages'])
    if len(set(out)) != s or r in out:
        raise ValueError('Outages must be distinct and exclude the responder')
    u, q, c = (vector(d[k], n, k) for k in ('upper', 'quadratic', 'linear'))
    D, Q, B = vector([d['demand'], d['shortage_quadratic'], d['shortage_linear']], 3, 'data')
    if D < 0 or np.any(u < 0) or np.any(q <= 0) or Q <= 0 or B < 0 or np.any(c < 0):
        raise ValueError('Invalid demand, capacities or cost coefficients')
    return n, s, r, out, D, u, q, c


def outage_check(d, sol):
    """Check every case in O(n+s) for compact decisions. Never trust a claimed score."""
    try:
        n, s, r, out, D, u, q, c = power_grid_arrays(d)
        if len(set(sol) & {'outage_dispatch', 'decisions', 'decision_values', 'variables'}) > 1:
            raise ValueError('Ambiguous dispatch representation')
        named = sol.get('decision_values', sol.get('variables'))
        block = sol.get('outage_dispatch', sol.get('decisions', sol))
        if named is not None:
            if not isinstance(named, dict) or len(named) != n+s*(n+2):
                raise ValueError('Expected a complete named dispatch')
            block = dict(base=[named[f'base[{g}]'] for g in range(n)],
                         states=[dict(outage=j, delta=named[f'response[{j}]'],
                                      shortage=named[f'shortage[{j}]'],
                                      generation=[named[f'contingency[{j},{g}]'] for g in range(n)])
                                 for j in out])
        x = vector(block['base'], n, 'base')
        if 'states' in block:
            if 'delta' in block or 'shortage' in block:
                raise ValueError('Use one outage representation')
            states = block['states']
            if [z['outage'] for z in states] != out.tolist():
                raise ValueError('Incorrect outage order')
            delta = vector([z['delta'] for z in states], s, 'delta')
            short = vector([z['shortage'] for z in states], s, 'shortage')
            for j, step, z in zip(out, delta, states):
                expected = x.copy()
                expected[j], expected[r] = 0, x[r]+step
                if np.max(np.abs(vector(z['generation'], n, 'generation') - expected)) > 1e-6:
                    raise ValueError('Inconsistent outage generation')
        else:
            if set(block) - {'base', 'delta', 'shortage', 'generation_encoding'}:
                raise ValueError('Unexpected dispatch fields')
            if block.get('generation_encoding', 'unchanged_base_except_outage_and_responder') != 'unchanged_base_except_outage_and_responder':
                raise ValueError('Unknown outage encoding')
            delta = vector(block['delta'], s, 'delta')
            short = vector(block['shortage'], s, 'shortage')
        # All unchanged outputs inherit their capacity bounds. Check both balances.
        error = x.sum()-D
        violation = max(0., abs(error), -x.min(), (x-u).max(), -short.min(),
                        -(x[r]+delta).min(), (x[r]+delta-u[r]).max(),
                        np.max(np.abs(error-x[out]+delta+short)))
        score = (q*x*x+c*x).sum() + (d['shortage_quadratic']*short**2 +
                                      d['shortage_linear']*short).mean()
        if not np.isfinite(score) or not np.isfinite(violation) or violation > 1e-6:
            raise ValueError(f'Balance or bound violation: {violation}')
        return dict(passed=True, category='verified', objective_recomputed=float(score),
                    max_violation=float(violation), optimality_checked=False)
    except (KeyError, ValueError, TypeError, IndexError, ArithmeticError, AttributeError) as exc:
        return dict(passed=False, category='invalid_candidate', reason=str(exc)[:300])


def solve_outage_grid(d, time_limit=3600):
    # Keep the historical Python entry point. The CLI solver is self-contained.
    from solver import solve
    result = solve(d, time_limit)
    report = outage_check(d, result)
    if not report['passed'] or not np.isclose(report['objective_recomputed'], result['objective'],
                                              rtol=1e-9, atol=1e-7):
        raise RuntimeError(f'Independent replay failed: {report}')
    result['objective'] = report['objective_recomputed']
    return result
