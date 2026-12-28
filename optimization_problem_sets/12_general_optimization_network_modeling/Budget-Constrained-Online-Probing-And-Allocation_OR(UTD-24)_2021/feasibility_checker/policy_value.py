"""Evaluate P0458 finite online rules over the public type law, not a fixed trace."""
from contextlib import redirect_stdout
from decimal import Decimal
from fractions import Fraction as F
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
import json
from math import prod
from pathlib import Path


class ReferenceUnavailable(RuntimeError):
    """A reference decision could not be recovered reliably."""


def _law(data):
    n, m, T = data['n'], data['m'], data['T']
    if any(type(x) is not int or x <= 0 for x in (n, m, T)):
        raise ValueError('Invalid dimensions')
    if data['w'] != [1] * n:
        raise ValueError('Unit weights required')

    def row(values, size, probability=True):
        x = tuple(F(str(z)) for z in values)
        if len(x) != size or (probability and (min(x) < 0 or sum(x) != 1)):
            raise ValueError('Invalid distribution or reward row')
        return x

    p = row(data['p'], n)
    q = [row(z, m) for z in data['q']]
    r = [row(z, m, False) for z in data['r']]
    if len(q) != n or len(r) != n:
        raise ValueError('Incorrect type count')
    law = data['public_type_law']
    if law['kind'] == 'joint':
        masses = row(law['probabilities'], n**T)
    elif law['kind'] == 'independent':
        masses = None
    else:
        raise ValueError('Unsupported public type law')
    return n, m, T, p, q, r, masses


def evaluate_small(data, decide, reference=None):
    """Callbacks see only (steps left, hires left, probes left, zero-based type).

    Each returns (first, seconds), where seconds is None except for a probe,
    which must supply a decision for each subtype. No future input is passed.
    """
    n, m, T, p, q, r, masses = _law(data)
    h0, b0 = data['B_h'], data['B_p']
    if any(type(x) is not int or x < 0 for x in (h0, b0)):
        raise ValueError('Invalid initial budgets')
    # The joint law is indexed in execution order. Only the stored realized
    # trajectory is indexed in reverse, and it plays no role in this sum.
    paths = []
    marginals = [[F(0)] * n for _ in range(T)]
    for i, seq in enumerate(product(range(n), repeat=T)):
        weight = masses[i] if masses is not None else prod(p[j] for j in seq)
        if weight:
            paths.append((seq, weight))
            for step, j in enumerate(seq):
                marginals[step][j] += weight
    if any(tuple(z) != p for z in marginals):
        raise ValueError('Public marginals disagree with joint law')

    def evaluate(rule):
        actions = {}

        @lru_cache(None)
        def future(seq, h, b):
            if not seq:
                return F(0)
            j = seq[0]
            key = len(seq), h, b, j
            if key not in actions:
                a, second = rule(*key)
                if a == 'p':
                    if b == 0 or second is None or len(second) != m:
                        raise ValueError(f'Invalid probe at {key}')
                    second = tuple(second)
                    if any(v not in ('a', 'r') for v in second):
                        raise ValueError(f'Invalid subtype decision at {key}')
                elif a not in ('a', 'r') or second is not None:
                    raise ValueError(f'Invalid action at {key}')
                actions[key] = a, second
            a, second = actions[key]
            value = F(0)
            for k, mass in enumerate(q[j]):
                if not mass:
                    continue
                hire = a == 'a' or (a == 'p' and second[k] == 'a')
                if hire and not h:
                    raise ValueError(f'Hiring budget exhausted at {key}, subtype {k}')
                value += mass * ((r[j][k] if hire else 0)
                                 + future(seq[1:], h - hire, b - (a == 'p')))
            return value

        return sum(w * future(seq, h0, b0) for seq, w in paths), actions

    def exact(v):
        return f'{v.numerator}/{v.denominator}'

    value, decisions = evaluate(decide)
    result = dict(candidate_exact=exact(value), candidate_expected=float(value),
                  joint_paths=len(paths), reachable_states=len(decisions),
                  reference_exact=None, reference_expected=None, actions_match=None,
                  reference_reachable_states=None, reference_backend=None)
    if reference is not None:
        other, ref = evaluate(reference)
        result.update(reference_exact=exact(other), reference_expected=float(other),
                      reference_reachable_states=len(ref), actions_match=decisions == ref,
                      reference_backend=getattr(reference, 'backend', 'provided'))
    return result


def _certified_scores(data, t, h, b):
    """Use HiGHS only to propose a solution of Eq. (7) in equality form."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    n, m, _, p, q, r, _ = _law(data)
    rhs = [h, b] + [t * x for x in p] + [0] * (n * m)
    # Rows: hires, probes, type masses, subtype balances. Include both slacks.
    columns, rewards = [], []

    def add(column, reward=0):
        columns.append(column)
        rewards.append(reward)

    for j in range(n):
        add({0: 1, 2+j: 1}, sum(x*y for x, y in zip(q[j], r[j])))
        add({1: 1, 2+j: 1, **{2+n+j*m+k: -z for k, z in enumerate(q[j]) if z}})
        add({2+j: 1})
    for j in range(n):
        for k in range(m):
            i = 2+n+j*m+k
            add({0: 1, i: 1}, r[j][k])
            add({i: 1})
    add({0: 1})
    add({1: 1})
    ii, jj, vv = zip(*((i, j, float(v)) for j, c in enumerate(columns) for i, v in c.items()))
    A = csc_matrix((vv, (ii, jj)), shape=(len(rhs), len(columns)))
    lp = linprog(-np.array(rewards, float), A_eq=A, b_eq=np.array(rhs, float),
                 method='highs-ds')
    if not lp.success:
        raise ReferenceUnavailable('Could not solve the reference LP')

    def reconstruct(v):
        return [F(float(x)).limit_denominator(10**8) for x in v]

    x, y = reconstruct(lp.x), reconstruct(-lp.eqlin.marginals)
    lhs = [F(0)] * len(rhs)
    pivots = {}
    for col, reward, mass in zip(columns, rewards, x):
        for i, v in col.items():
            lhs[i] += v * mass
        slack = sum(y[i] * v for i, v in col.items()) - reward
        if slack < 0 or mass < 0 or mass * slack:
            raise ReferenceUnavailable('Failed rational primal-dual check')
        if slack:
            continue
        # All optimal solutions vanish on strictly priced columns. Exact
        # independence of the other columns proves the scores unique.
        c = {i: F(v) for i, v in col.items()}
        while c:
            i = max(c)
            if i not in pivots:
                pivots[i] = c
                break
            base = pivots[i]
            factor = c[i] / base[i]
            for k, v in base.items():
                c[k] = c.get(k, 0) - factor * v
                if not c[k]:
                    del c[k]
        else:
            raise ReferenceUnavailable('Cannot certify unique reference scores')
    if lhs != rhs:
        raise ReferenceUnavailable('Failed rational balance check')
    return x


def small_reference(data, solver_path=None):
    """Replay the registered reference solver. Fall back to certified Eq. (7)."""
    path = (Path(solver_path) if solver_path is not None else
            Path(__file__).resolve().parents[1] / 'solver_code/small/I001/05_solver.py')
    native = None
    if path.is_file():
        spec = spec_from_file_location('_p0458_native', path)
        mod = module_from_spec(spec)
        spec.loader.exec_module(mod)
        if mod.gp is not None:
            d = mod.validate(json.loads(json.dumps(data), parse_float=Decimal))
            native = mod

    @lru_cache(None)
    def scores(t, h, b):
        nonlocal native
        if native is not None:
            try:
                with redirect_stdout(StringIO()):
                    info = native.build_model(d, h, b, d['expected_Z'][t-1])
                    model = info['model']
                    try:
                        model.optimize()
                        if model.Status != native.GRB.OPTIMAL:
                            raise ReferenceUnavailable('The original LP was not solved')
                        values = {v.VarName: v.X for v in model.getVars()}
                        names = info['names']
                        return ([values[names[z][j]] for j in range(d['n']) for z in 'apr']
                                + [values[names[z][j][k]] for j in range(d['n'])
                                   for k in range(d['m']) for z in ('ka', 'kr')])
                    finally:
                        model.dispose()
            except native.gp.GurobiError:
                native = None
                decide.backend = 'certified_eq7'
        if not h:
            # A probe and rejection can tie at zero hires. Choosing rejection
            # changes no current or future reward on any path.
            return None
        try:
            return _certified_scores(data, t, h, b)
        except ImportError as exc:
            raise ReferenceUnavailable('Install SciPy or the native LP solver') from exc

    def decide(t, h, b, j):
        x = scores(t, h, b)
        if x is None:
            return 'r', None
        a, probe, reject = x[3*j:3*j+3]
        if reject >= max(probe, a):
            return 'r', None
        if a > probe:
            return 'a', None
        start = 3*data['n'] + 2*j*data['m']
        return 'p', tuple('a' if x[i] > x[i+1] else 'r'
                          for i in range(start, start+2*data['m'], 2))

    decide.backend = 'native_eq7' if native is not None else 'certified_eq7'
    return decide

def evaluate_independent(data, decide):
    """Exact expectation for the registered two-period signed-outcome market."""
    from publication_check import probing_arrays
    frequencies, values = probing_arrays(data)
    weights = tuple(F(float(x)) for x in frequencies)
    pay = tuple(tuple(F(float(x)) for x in row) for row in values)
    if (sum(weights) != 1 or min(weights) <= 0 or
            any(not low < 0 < high for low, high in pay)):
        raise ReferenceUnavailable("Unsupported public type or payoff law")

    def evaluate(rule):
        visits = {}

        @lru_cache(None)
        def value(t, h, b):
            if not t:
                return F(0)
            total = F(0)
            for j, mass in enumerate(weights):
                first, second = rule(t, h, b, j)
                visits[t, h, b, j] = (first, None if second is None else tuple(second))
                if first == "p" and not b:
                    raise ValueError(f"Probing budget exhausted at {(t,h,b,j)}")
                for k, reward in enumerate(pay[j]):
                    take = first == "a" or (first == "p" and second[k] == "a")
                    if take and not h:
                        raise ValueError(f"Hiring budget exhausted at {(t,h,b,j)}")
                    total += mass * ((reward if take else 0)
                                     + value(t-1, h-take, b-(first == "p"))) / 2
            return total

        return value(data["T"], data["B_h"], data["B_p"]), visits

    def reference(t, h, b, j):
        # When h>0, all positive mass t/2 fits. Probing every arrival
        # attains the Eq. (7) relaxation ceiling, with no negative hires.
        if h == 0:
            return "r", None
        if t > 2*h or b < t:
            raise ReferenceUnavailable("Insufficient capacity for the reference rule")
        return "p", ("r", "a")

    candidate, steps = evaluate(decide)
    target, other = evaluate(reference)
    return dict(candidate_exact=str(candidate), reference_exact=str(target),
                candidate_expected=float(candidate), reference_expected=float(target),
                joint_paths=data["n"] ** data["T"], reachable_states=len(steps),
                reference_reachable_states=len(other), actions_match=steps == other,
                reference_backend="independent_signed_eq7")
