#!/usr/bin/env python3
"""05_solver.py: complete D-ALP (20), followed by (22) if observed_state exists.

The finite LP implements the supplied exact rewrites R1-R4, not a time grid
or a restricted master. Every discrete block is retained, including blocks
whose continuous fibers are empty. Positive block masses recover original
beta records by dividing weighted times by mass. All other beta values are
zero. The master normalization is kept literally, so its Pi is eta.

The authors' ALP approximates the underlying MDP; the homogenization is an
exact representation of that ALP. No reciprocal routing equations are added.
A supplied derived.policy is treated as a cache requiring global verification;
it never replaces training. Presence of observed_state requests the second
stage. Validation-only constructs the complete master; the dependent greedy
objective can be instantiated only after optimal master prices exist.

This source has not been executed or tested as part of its generation.
"""
import argparse
import json
import math
import time
import traceback
from fractions import Fraction
from types import SimpleNamespace


def required(obj, path):
    value = obj
    prefix = []
    for key in path.split('.'):
        prefix.append(key)
        if not isinstance(value, dict) or key not in value:
            raise ValueError('Missing required field: ' + '.'.join(prefix))
        value = value[key]
    return value


def number(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(path + ' must be a finite number')
    try:
        finite = math.isfinite(value)
    except OverflowError:
        finite = False
    if not finite:
        raise ValueError(path + ' must be finite and representable numerically')
    if minimum is not None and value < minimum:
        raise ValueError(path + ' must be >= ' + str(minimum))
    return value


def integer(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(path + ' must be an integer')
    if minimum is not None and value < minimum:
        raise ValueError(path + ' must be >= ' + str(minimum))
    return value


def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError(path + ' must be an array of length ' + str(length))
    return value


def exact_keys(value, keys, path):
    if not isinstance(value, dict) or set(value) != set(keys):
        raise ValueError(path + ' must contain exactly: ' + ', '.join(keys))


def rational(value):
    return Fraction(str(value))


def read_matrix(value, rows, cols, path, leaf=number):
    array(value, rows, path)
    return tuple(leaf(v, f'{path}[{i}][{j}]')
                 for i, row in enumerate(value)
                 for j, v in enumerate(array(row, cols, f'{path}[{i}]')))


def read_tensor(value, c, path, leaf=number):
    array(value, c.T, path)
    result = []
    for ti in range(c.T):
        array(value[ti], c.K, f'{path}[{ti}]')
        for k in range(c.K):
            array(value[ti][k], c.L, f'{path}[{ti}][{k}]')
            for l in range(c.L):
                row = array(value[ti][k][l], c.J[k], f'{path}[{ti}][{k}][{l}]')
                for j, v in enumerate(row):
                    result.append(leaf(v, f'{path}[{ti}][{k}][{l}][{j}]'))
    return tuple(result)


def tensor(values, c):
    return [[[[values[c.ix[t, k, l, j]] for j in range(c.J[k])]
              for l in range(c.L)] for k in range(c.K)]
            for t in range(1, c.T + 1)]


def matrix(values, c):
    return [list(values[k * c.L:(k + 1) * c.L]) for k in range(c.K)]


def assignment_tensor(values, c):
    return [matrix(values[(t - 1) * c.H:t * c.H], c)
            for t in range(1, c.T + 1)]


def cache_check(actual, expected, path):
    if isinstance(expected, list):
        array(actual, len(expected), path)
        for i, (a, e) in enumerate(zip(actual, expected)):
            cache_check(a, e, f'{path}[{i}]')
    elif isinstance(expected, dict):
        exact_keys(actual, expected.keys(), path)
        for key in expected:
            cache_check(actual[key], expected[key], path + '.' + key)
    elif expected is None:
        if actual is not None:
            raise ValueError(path + ' must be null: its conditional probability is undefined')
    elif isinstance(expected, str):
        if actual != expected:
            raise ValueError(path + ' has an unsupported operator identifier')
    else:
        number(actual, path)
        if not math.isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-12):
            raise ValueError(f'{path} disagrees with its source-defined value: {actual!r} versus {expected!r}')


def pmf(values, path):
    if not isinstance(values, list) or not values:
        raise ValueError(path + ' must be a nonempty probability array')
    for i, p in enumerate(values):
        number(p, f'{path}[{i}]', 0)
        if p > 1:
            raise ValueError(f'{path}[{i}] exceeds one')
    if not math.isclose(math.fsum(values), 1.0, rel_tol=1e-10, abs_tol=1e-12):
        raise ValueError(path + ' must sum to one; probabilities are never renormalized')
    return [rational(p) for p in values]


def validate(data):
    if not isinstance(data, dict):
        raise ValueError('The instance must be a JSON object')
    md = required(data, 'metadata')
    if not isinstance(md, dict):
        raise ValueError('metadata must be an object')
    for key in ('instance_id', 'size', 'generator'):
        if not isinstance(required(data, 'metadata.' + key), str):
            raise ValueError('metadata.' + key + ' must be a string')
    if md['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(required(data, 'metadata.scale'), 'metadata.scale', 1)
    integer(required(data, 'metadata.seed'), 'metadata.seed')
    c = SimpleNamespace()
    c.K = integer(required(data, 'K'), 'K', 1)
    c.L = integer(required(data, 'L'), 'L', 1)
    for field, attr in (('h', 'h'), ('first_visit_target', 'target'), ('max_visits', 'J')):
        values = array(required(data, field), c.K, field)
        setattr(c, attr, tuple(integer(v, f'{field}[{i}]', 1) for i, v in enumerate(values)))
    c.T = max(max(c.h), max(c.target))
    c.H = c.K * c.L
    c.features = [(t, k, l, j) for t in range(1, c.T + 1)
                  for k in range(c.K) for l in range(c.L) for j in range(c.J[k])]
    c.F = len(c.features)
    c.ix = {key: i for i, key in enumerate(c.features)}
    c.theta = tuple((j >= 1 and t > c.h[k]) or (j == 0 and t >= c.target[k])
                    for t, k, l, j in c.features)
    nonnegative = lambda v, p: number(v, p, 0)
    c.xmax = read_tensor(required(data, 'x_max'), c, 'x_max', nonnegative)
    c.ymax = read_matrix(required(data, 'y_max'), c.K, c.L, 'y_max', nonnegative)
    c.xcap = tuple(0 if c.theta[i] else math.floor(v) for i, v in enumerate(c.xmax))
    c.ycap = tuple(math.floor(v) for v in c.ymax)
    c.active = tuple(i for i in range(c.F) if not c.theta[i])
    # Arbitrary-precision count, before allocating state or action records.
    c.state_count = 1
    for i in c.active:
        c.state_count *= c.xcap[i] + 1
    for bound in c.ycap:
        c.state_count *= bound + 1
    e = array(required(data, 'service_time'), c.K, 'service_time')
    c.e = tuple(number(v, f'service_time[{k}]', 0) for k, v in enumerate(e))
    travel = required(data, 'travel_time')
    flat_travel = read_matrix(travel, c.L + 1, c.L + 1, 'travel_time', nonnegative)
    c.d = [list(flat_travel[i * (c.L + 1):(i + 1) * (c.L + 1)]) for i in range(c.L + 1)]
    c.chi = number(required(data, 'shift_length'), 'shift_length', 0)
    c.overtime = number(required(data, 'overtime_limit'), 'overtime_limit', 0)
    c.M = number(required(data, 'M'), 'M', 0)
    if c.M <= 0:
        raise ValueError('M must be strictly positive')
    for l in range(1, c.L + 1):
        if rational(c.d[0][l]) + max(map(rational, c.e)) + rational(c.d[l][0]) > rational(c.chi):
            raise ValueError(f'Geographical accessibility premise fails at region {l}')
    c.gamma = number(required(data, 'gamma'), 'gamma')
    if c.gamma >= 1:
        raise ValueError('gamma must be < 1: otherwise (20b) cannot hold with nonnegative mass')
    c.epsilon = number(required(data, 'epsilon'), 'epsilon')
    weights = {name: number(required(data, 'weights.' + name), 'weights.' + name)
               for name in ('rejection', 'diversion', 'overtime', 'travel')}
    visits = array(required(data, 'visit_count_pmf'), c.K, 'visit_count_pmf')
    c.expected_visits, c.cont, c.cont_exact = [], [], []
    for k in range(c.K):
        array(visits[k], c.J[k] + 1, f'visit_count_pmf[{k}]')
        probs = pmf(visits[k], f'visit_count_pmf[{k}]')
        c.expected_visits.append(float(sum((m * p for m, p in enumerate(probs)), Fraction(0))))
        tails = [sum(probs[j:], Fraction(0)) for j in range(c.J[k] + 1)]
        exact = [tails[j] / tails[j - 1] if tails[j - 1] > 0 else None
                 for j in range(1, c.J[k] + 1)]
        for j in range(2, c.J[k] + 1):
            if exact[j - 1] is None:
                raise ValueError(f'Undefined consumed continuation probability p[{k + 1},{j}]: zero conditioning denominator')
        converted = [None if p is None else float(p) for p in exact]
        for j, (p, v) in enumerate(zip(exact, converted), 1):
            if p is not None and p > 0 and v == 0:
                raise ValueError(f'p[{k + 1},{j}] underflows the numerical representation')
        c.cont_exact.append(exact)
        c.cont.append(converted)
    laws = array(required(data, 'arrival_laws'), c.K, 'arrival_laws')
    c.mu, c.arrival_support = [], []
    for k in range(c.K):
        array(laws[k], c.L, f'arrival_laws[{k}]')
        for l in range(c.L):
            law = laws[k][l]
            path = f'arrival_laws[{k}][{l}]'
            if not isinstance(law, dict) or 'family' not in law:
                raise ValueError(path + ' requires a family')
            if law['family'] == 'finite_pmf':
                exact_keys(law, ('family', 'probabilities'), path)
                probs = pmf(law['probabilities'], path + '.probabilities')
                c.mu.append(float(sum((m * p for m, p in enumerate(probs)), Fraction(0))))
                c.arrival_support.append(max(i for i, p in enumerate(probs) if p > 0))
            elif law['family'] == 'poisson':
                exact_keys(law, ('family', 'lambda'), path)
                rate = number(law['lambda'], path + '.lambda', 0)
                c.mu.append(rate)
                c.arrival_support.append(None if rate > 0 else 0)
            else:
                raise ValueError(path + ' has unsupported family ' + repr(law['family']))
    c.R = [number(weights['rejection'] * c.expected_visits[k] * c.e[k], f'derived.R[{k}]')
           for k in range(c.K)]
    c.Z = [number(weights['diversion'] * c.e[k], f'derived.Z[{k}]') for k in range(c.K)]
    c.U, c.Q = weights['overtime'], weights['travel']
    c.b = [0 if c.theta[i] else c.epsilon for i in range(c.F)]
    for p, value in enumerate(c.mu):
        number(value, f'derived.arrival_mean[{p}]')
    c.derived = {'T': c.T, 'expected_visits': c.expected_visits,
                 'continuation_probability': c.cont, 'arrival_mean': matrix(c.mu, c),
                 'R': c.R, 'Z': c.Z, 'U': c.U, 'Q': c.Q,
                 'relevance_x': tensor(c.b, c), 'relevance_y': matrix(c.mu, c),
                 'transition_expectation': {'operator': 'equation_19'},
                 'immediate_cost': {'operator': 'equation_14'}}
    c.cached_policy = None
    if 'derived' in data:
        if not isinstance(data['derived'], dict):
            raise ValueError('derived must be an object')
        for name, expected in c.derived.items():
            if name in data['derived']:
                if name == 'T':
                    if integer(data['derived'][name], 'derived.T', 1) != c.T:
                        raise ValueError('derived.T must equal max(h, first_visit_target) exactly')
                else:
                    cache_check(data['derived'][name], expected, 'derived.' + name)
        if 'policy' in data['derived']:
            policy = data['derived']['policy']
            exact_keys(policy, ('eta', 'tau', 'rho'), 'derived.policy')
            c.cached_policy = {
                'eta': number(policy['eta'], 'derived.policy.eta'),
                'tau': read_tensor(policy['tau'], c, 'derived.policy.tau', nonnegative),
                'rho': read_matrix(policy['rho'], c.K, c.L, 'derived.policy.rho', nonnegative)}
    c.observed = None
    if 'observed_state' in data:
        state = data['observed_state']
        exact_keys(state, ('x', 'y'), 'observed_state')
        count = lambda v, p: integer(v, p, 0)
        x = read_tensor(state['x'], c, 'observed_state.x', count)
        y = read_matrix(state['y'], c.K, c.L, 'observed_state.y', count)
        for i, v in enumerate(x):
            if v > c.xcap[i]:
                raise ValueError(f'observed_state.x violates state membership at {c.features[i]}')
        for p, v in enumerate(y):
            if v > c.ycap[p]:
                raise ValueError(f'observed_state.y exceeds its bound at flat index {p}')
        c.observed = (x, y)
    return c


def expected_next(c, x, n):
    result = []
    for t, k, l, j in c.features:
        p = k * c.L + l
        if j == 1 and t == c.h[k]:
            value = (x[c.ix[1, k, l, 0]] + n[p]) * c.cont[k][1]
        elif j >= 2 and t == c.h[k]:
            value = x[c.ix[1, k, l, j - 1]] * c.cont[k][j]
        elif j != 0 and t <= c.h[k] - 1:
            value = x[c.ix[t + 1, k, l, j]]
        elif j == 0 and t < c.target[k]:
            value = x[c.ix[t + 1, k, l, 0]] + n[t * c.H + p]
        else:
            value = 0
        result.append(value)
    return result


def closure_diagnostic(c):
    """Exact rational feasibility/support argument, without any optimizer call.

    Full diversion, w=0 and all o=1 maximize all timing slack and make H=0.
    Any feasible action implies feasibility of this maximally relaxed fiber.
    Conversely this fiber extends every state and every admission allocation.
    Thus box support extrema below are attainable when that fiber is feasible.
    """
    d = [[rational(v) for v in row] for row in c.d]
    big = rational(c.M)
    cap = rational(c.chi) + rational(c.overtime)
    f = [d[0][l + 1] for l in range(c.L)]
    upper = [cap + big - d[l + 1][0] for l in range(c.L)]
    feasible = True
    reason = None
    for iteration in range(c.L):
        changed = False
        for l in range(c.L):
            for lp in range(c.L):
                if l != lp:
                    candidate = f[lp] + d[lp + 1][l + 1] - 3 * big
                    if candidate > f[l]:
                        f[l] = candidate
                        changed = True
        if any(f[l] > upper[l] for l in range(c.L)):
            feasible, reason = False, 'Maximally relaxed travel fiber exceeds a return bound'
            break
        if not changed:
            break
        if iteration == c.L - 1:
            feasible, reason = False, 'Positive cycle in maximally relaxed travel difference constraints'
    if not feasible:
        return {'status': 'VACUOUS_NO_FEASIBLE_ACTIONS', 'reason': reason,
                'method': 'Exact rational difference constraints; no optimization performed',
                'transition_law_modified': False}
    maximum = []
    for t, k, l, j in c.features:
        p = k * c.L + l
        if j == 1 and t == c.h[k]:
            v = c.xcap[c.ix[1, k, l, 0]] + c.ycap[p] if c.cont_exact[k][1] > 0 else 0
        elif j >= 2 and t == c.h[k]:
            v = c.xcap[c.ix[1, k, l, j - 1]] if c.cont_exact[k][j] > 0 else 0
        elif j != 0 and t < c.h[k]:
            v = c.xcap[c.ix[t + 1, k, l, j]]
        elif j == 0 and t < c.target[k]:
            v = c.xcap[c.ix[t + 1, k, l, 0]] + c.ycap[p]
        else:
            v = 0
        maximum.append(v)
    failures = []
    for i, value in enumerate(maximum):
        if value > c.xcap[i]:
            t, k, l, j = c.features[i]
            failures.append({'coordinate': ['x', t, k + 1, l + 1, j],
                             'support_maximum': value, 'effective_bound': c.xcap[i]})
    for p, value in enumerate(c.arrival_support):
        if value is None or value > c.ycap[p]:
            failures.append({'coordinate': ['y', p // c.L + 1, p % c.L + 1],
                             'support_maximum': 'unbounded' if value is None else value,
                             'effective_bound': c.ycap[p]})
    return {'status': 'NOT_CLOSED' if failures else 'CLOSED', 'violations': failures,
            'maximum_successor_x': tensor(maximum, c),
            'maximum_arrival_support': matrix(['unbounded' if v is None else v for v in c.arrival_support], c),
            'method': 'Exact binomial support and complete admission extrema, attained by full diversion',
            'relaxed_time_witness': {'q': str(cap), 'g': str(cap),
                                     'u': str(rational(c.overtime)), 'f': list(map(str, f))},
            'transition_law_modified': False,
            'interpretation': 'Closure failure affects the finite-state MDP interpretation, not evaluation of (19)-(20)'}


def bounded_vectors(bounds):
    """Incremental Cartesian enumeration; does not materialize range pools."""
    values = [0] * len(bounds)
    while True:
        yield tuple(values)
        i = len(bounds) - 1
        while i >= 0 and values[i] == bounds[i]:
            values[i] = 0
            i -= 1
        if i < 0:
            return
        values[i] += 1


def compositions(total, parts):
    prefix = []
    stack = [(total, iter(range(total + 1)))]
    if parts == 1:
        yield (total,)
        return
    while stack:
        remaining, choices = stack[-1]
        try:
            value = next(choices)
        except StopIteration:
            stack.pop()
            if prefix:
                prefix.pop()
            continue
        if len(prefix) == parts - 2:
            yield tuple(prefix + [value, remaining - value])
        else:
            prefix.append(value)
            rem = remaining - value
            stack.append((rem, iter(range(rem + 1))))


def allocation_products(c, y):
    prefix = []
    stack = [iter(compositions(y[0], c.target[0] + 1))]
    while stack:
        try:
            value = next(stack[-1])
        except StopIteration:
            stack.pop()
            if prefix:
                prefix.pop()
            continue
        if len(stack) == c.H:
            yield tuple(prefix + [value])
        else:
            prefix.append(value)
            p = len(prefix)
            stack.append(iter(compositions(y[p], c.target[p // c.L] + 1)))


def blocks(c):
    """All R1 blocks; count/binary rows are enforced by exact enumeration."""
    bounds = [c.xcap[i] for i in c.active] + list(c.ycap)
    for values in bounded_vectors(bounds):
        x = [0] * c.F
        for i, value in zip(c.active, values):
            x[i] = value
        x = tuple(x)
        y = values[len(c.active):]
        today = [sum(x[c.ix[1, k, l, j]] for j in range(c.J[k]))
                 for k in range(c.K) for l in range(c.L)]
        for allocation in allocation_products(c, y):
            r = tuple(v[0] for v in allocation)
            n = [0] * (c.T * c.H)
            for p, v in enumerate(allocation):
                for t in range(1, len(v)):
                    n[(t - 1) * c.H + p] = v[t]
            n = tuple(n)
            expectation = expected_next(c, x, n)
            a = tuple(x[i] - c.gamma * expectation[i] for i in range(c.F))
            dmoment = tuple(y[p] - c.gamma * c.mu[p] for p in range(c.H))
            availability = [today[p] + n[p] for p in range(c.H)]
            for z in bounded_vectors(availability):
                served = [availability[p] - z[p] for p in range(c.H)]
                at_location = [sum(served[k * c.L + l] for k in range(c.K)) for l in range(c.L)]
                if any(value > c.M for value in at_location):
                    continue
                H = math.fsum(c.e[p // c.L] * served[p] for p in range(c.H))
                kappa = math.fsum(c.R[p // c.L] * r[p] + c.Z[p // c.L] * z[p]
                                  for p in range(c.H))
                for w in bounded_vectors([1] * c.L):
                    if any(at_location[l] > c.M * w[l] for l in range(c.L)):
                        continue
                    for o in bounded_vectors([1] * (c.L * c.L)):
                        yield x, y, r, n, z, w, o, H, kappa, a, dmoment


def configure(model, is_mip=False):
    model.Params.Threads = 2
    model.Params.OutputFlag = 1
    model.Params.LogToConsole = 0
    model.Params.InfUnbdInfo = 1
    if is_mip:
        model.Params.NodefileStart = 0.5
        model.Params.MIPGap = 0.0
        model.Params.MIPGapAbs = 0.0
    else:
        model.Params.Method = 1
    # MemLimit and SoftMemLimit are deliberately left at their unlimited defaults.


def build_master(c):
    model = gp.Model('full_D_ALP_R1_R4')
    configure(model)
    model.ModelSense = GRB.MINIMIZE
    normalization = model.addConstr(gp.LinExpr() == 1, name='eq20b_normalization')
    xr = [model.addConstr(gp.LinExpr() >= c.b[i], name=f'eq20c_x[{t},{k + 1},{l + 1},{j}]')
          for i, (t, k, l, j) in enumerate(c.features)]
    yr = [model.addConstr(gp.LinExpr() >= c.mu[p], name=f'eq20d_y[{p // c.L + 1},{p % c.L + 1}]')
          for p in range(c.H)]
    model.update()
    count = 0
    for b, block in enumerate(blocks(c)):
        x, y, r, n, z, w, o, H, kappa, a, dmoment = block
        rows, coefficients = [normalization], [1 - c.gamma]
        for i, value in enumerate(a):
            if value != 0:
                rows.append(xr[i])
                coefficients.append(value)
        for p, value in enumerate(dmoment):
            if value != 0:
                rows.append(yr[p])
                coefficients.append(value)
        mass = model.addVar(lb=0, obj=kappa, column=gp.Column(coefficients, rows), name=f'm[{b}]')
        u = model.addVar(lb=0, obj=c.U, name=f'ubar[{b}]')
        q = model.addVar(lb=0, obj=c.Q, name=f'qbar[{b}]')
        g = model.addVar(lb=0, name=f'gbar[{b}]')
        f = [model.addVar(lb=0, name=f'fbar[{b},{l + 1}]') for l in range(c.L)]
        for l in range(c.L):
            model.addConstr(f[l] >= c.d[0][l + 1] * mass, name=f'eq6_hom[{b},{l + 1}]')
            model.addConstr(f[l] + c.d[l + 1][0] * mass <= q + c.M * (1 - w[l]) * mass,
                            name=f'eq9_hom[{b},{l + 1}]')
            for lp in range(c.L):
                if l != lp:
                    factor = 2 + o[l * c.L + lp] - w[l] - w[lp]
                    model.addConstr(f[l] + c.M * factor * mass >= f[lp] + c.d[lp + 1][l + 1] * mass,
                                    name=f'eq7_hom[{b},{l + 1},{lp + 1}]')
        model.addConstr(g == q + H * mass, name=f'eq10_hom[{b}]')
        model.addConstr(g <= c.chi * mass + u, name=f'eq11_hom[{b}]')
        model.addConstr(u <= c.overtime * mass, name=f'eq12_hom[{b}]')
        count += 1
        if count % 1024 == 0:
            model.update()
    model.update()
    return model, normalization, xr, yr, count


def policy_certificate(master, c, normalization, xr, yr):
    """Global (18b) separation over all continuous fibers for a supplied cache.

    Sum m=1 makes the objective the minimum original parent-inequality slack.
    This is a separate verification model, never a replacement training model.
    """
    cert = master.copy()
    cert.ModelName = 'supplied_policy_global_certificate'
    configure(cert)
    policy = c.cached_policy
    names = [normalization.ConstrName] + [r.ConstrName for r in xr] + [r.ConstrName for r in yr]
    prices = [policy['eta']] + list(policy['tau']) + list(policy['rho'])
    objective = cert.getObjective()
    removed = []
    for name, price in zip(names, prices):
        row = cert.getConstrByName(name)
        objective -= price * cert.getRow(row)
        removed.append(row)
    cert.remove(removed)
    cert.addConstr(gp.quicksum(v for v in cert.getVars() if v.VarName.startswith('m[')) == 1,
                   name='certificate_unit_mass')
    cert.setObjective(objective, GRB.MINIMIZE)
    cert.update()
    return cert


def build_greedy(c, policy):
    x, y = c.observed
    model = gp.Model('complete_greedy_eq22')
    configure(model, True)
    r = [model.addVar(vtype=GRB.INTEGER, lb=0, ub=y[p], name=f'r[{p // c.L + 1},{p % c.L + 1}]')
         for p in range(c.H)]
    n = []
    for t in range(1, c.T + 1):
        for p in range(c.H):
            k, l = divmod(p, c.L)
            n.append(model.addVar(vtype=GRB.INTEGER, lb=0,
                                  ub=y[p] if t <= c.target[k] else 0,
                                  name=f'n[{t},{k + 1},{l + 1}]'))
    z = [model.addVar(vtype=GRB.INTEGER, lb=0, name=f'z[{p // c.L + 1},{p % c.L + 1}]')
         for p in range(c.H)]
    o = [model.addVar(vtype=GRB.BINARY, name=f'o[{l + 1},{lp + 1}]')
         for l in range(c.L) for lp in range(c.L)]
    w = [model.addVar(vtype=GRB.BINARY, name=f'w[{l + 1}]') for l in range(c.L)]
    f = [model.addVar(lb=0, name=f'f[{l + 1}]') for l in range(c.L)]
    u = model.addVar(lb=0, name='u')
    q = model.addVar(lb=0, name='q')
    g = model.addVar(lb=0, name='g')
    served = []
    for p in range(c.H):
        k, l = divmod(p, c.L)
        today = sum(x[c.ix[1, k, l, j]] for j in range(c.J[k]))
        model.addConstr(r[p] + gp.quicksum(n[(t - 1) * c.H + p] for t in range(1, c.target[k] + 1)) == y[p],
                        name=f'eq2_referrals[{k + 1},{l + 1}]')
        model.addConstr(z[p] <= today + n[p], name=f'eq3_diversion[{k + 1},{l + 1}]')
        served.append(today + n[p] - z[p])
    for l in range(c.L):
        model.addConstr(gp.quicksum(served[k * c.L + l] for k in range(c.K)) <= c.M * w[l],
                        name=f'eq4_activation[{l + 1}]')
        model.addConstr(f[l] >= c.d[0][l + 1], name=f'eq6_depot[{l + 1}]')
        model.addConstr(f[l] + c.d[l + 1][0] <= q + c.M * (1 - w[l]), name=f'eq9_return[{l + 1}]')
        for lp in range(c.L):
            if l != lp:
                model.addConstr(f[l] + c.M * (2 + o[l * c.L + lp] - w[l] - w[lp]) >= f[lp] + c.d[lp + 1][l + 1],
                                name=f'eq7_precedence[{l + 1},{lp + 1}]')
    model.addConstr(g == q + gp.quicksum(c.e[p // c.L] * served[p] for p in range(c.H)), name='eq10_tour')
    model.addConstr(g <= c.chi + u, name='eq11_shift')
    model.addConstr(u <= c.overtime, name='eq12_overtime')
    immediate = gp.quicksum(c.R[p // c.L] * r[p] + c.Z[p // c.L] * z[p] for p in range(c.H)) + c.U * u + c.Q * q
    expectation = expected_next(c, x, n)
    continuation = policy['eta'] + gp.quicksum(policy['tau'][i] * expectation[i] for i in range(c.F))
    continuation += math.fsum(policy['rho'][p] * c.mu[p] for p in range(c.H))
    model.setObjective(immediate + c.gamma * continuation, GRB.MINIMIZE)
    model.update()
    handles = {'r': r, 'n': n, 'z': z, 'o': o, 'w': w, 'f': f, 'u': u, 'q': q, 'g': g}
    return model, handles


def status_name(code):
    for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF',
                 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED',
                 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT',
                 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE'):
        if hasattr(GRB, name) and getattr(GRB, name) == code:
            return name
    return 'STATUS_' + str(code)


def attr(model, name):
    try:
        value = model.getAttr(name)
        if isinstance(value, float) and not math.isfinite(value):
            return None
        return value
    except (gp.GurobiError, AttributeError):
        return None


def statistics(model):
    result = {}
    for name in ('NumVars', 'NumConstrs', 'NumNZs', 'DNumNZs', 'NumIntVars', 'NumBinVars',
                 'MinCoeff', 'MaxCoeff', 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound',
                 'MinObjCoeff', 'MaxObjCoeff', 'ObjCon'):
        value = attr(model, name)
        if value is not None:
            result[name] = value
    return result


def parameters(model):
    result = {}
    for name in ('Threads', 'Method', 'NodefileStart', 'TimeLimit', 'DualReductions', 'InfUnbdInfo',
                 'FeasibilityTol', 'OptimalityTol', 'IntFeasTol', 'MIPGap', 'MIPGapAbs',
                 'MemLimit', 'SoftMemLimit'):
        try:
            value = getattr(model.Params, name)
            if isinstance(value, float) and (not math.isfinite(value) or value >= GRB.INFINITY):
                value = 'unlimited'
            result[name] = value
        except (gp.GurobiError, AttributeError):
            pass
    return result


class Budget:
    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.calls = 0

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def call(self, operation):
        start = time.perf_counter()
        self.calls += 1
        try:
            return operation()
        finally:
            self.consumed += time.perf_counter() - start


def optimize_model(model, budget, metadata, stage):
    if budget.calls and budget.remaining() <= 0:
        return None
    entry = {'stage': stage, 'coefficient_statistics': statistics(model),
             'status_rechecks': [], 'numerical_warnings': []}
    metadata['stages'].append(entry)
    warnings = set()

    def callback(m, where):
        if where == GRB.Callback.MESSAGE:
            line = m.cbGet(GRB.Callback.MSG_STRING).strip()
            low = line.lower()
            if any(term in low for term in ('warning', 'numerical', 'ill-conditioned', 'large matrix', 'small coefficient')):
                if line not in warnings:
                    warnings.add(line)
                    entry['numerical_warnings'].append(line)

    model.Params.TimeLimit = budget.requested if budget.calls == 0 else budget.remaining()
    entry['first_call_time_limit_seconds'] = model.Params.TimeLimit
    budget.call(lambda: model.optimize(callback))
    code = int(model.Status)
    if code == GRB.INF_OR_UNBD:
        initial = {'raw_status': code, 'status': status_name(code)}
        entry['initial_status'] = initial
        metadata['initial_status'] = initial
        if budget.remaining() > 0:
            model.Params.DualReductions = 0
            model.reset()
            remaining = budget.remaining()
            if remaining > 0:
                model.Params.TimeLimit = remaining
                retry = {'stage': stage, 'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                         'model_unchanged': True}
                budget.call(lambda: model.optimize(callback))
                code = int(model.Status)
                retry.update(raw_status=code, status=status_name(code), incumbent_found=model.SolCount > 0)
                entry['status_rechecks'].append(retry)
                metadata['status_rechecks'].append(retry)
        else:
            entry['recheck_skipped'] = 'No Gurobi budget remains'
    entry.update(raw_status=code, status=status_name(code), sol_count=int(model.SolCount),
                 runtime_seconds=attr(model, 'Runtime'), parameters=parameters(model))
    if model.SolCount > 0:
        for key, name in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            value = attr(model, name)
            if value is not None:
                entry[key] = value
        entry['objective_value'] = attr(model, 'ObjVal')
    for name in ('Kappa', 'KappaExact', 'ObjBound', 'IterCount', 'NodeCount'):
        value = attr(model, name)
        if value is not None:
            entry[name] = value
    if code == GRB.INFEASIBLE:
        if budget.remaining() > 0:
            model.Params.TimeLimit = budget.remaining()
            try:
                budget.call(model.computeIIS)
                entry['iis_constraint_names'] = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
                entry['iis_variable_bounds'] = [
                    {'variable': v.VarName, 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)}
                    for v in model.getVars() if v.IISLB or v.IISUB]
                entry['iis_minimal'] = attr(model, 'IISMinimal')
            except Exception as exc:
                entry['iis_error'] = str(exc)
        else:
            entry['iis_skipped'] = 'No Gurobi budget remains'
    return entry


def record(c, block, u, f, q, g):
    x, y, r, n, z, w, o = block[:7]
    return {'state': {'x': tensor(x, c), 'y': matrix(y, c)},
            'action': {'r': matrix(r, c), 'n': assignment_tensor(n, c), 'z': matrix(z, c),
                       'o': [list(o[l * c.L:(l + 1) * c.L]) for l in range(c.L)], 'u': u},
            'auxiliary': {'w': list(w), 'f': list(f), 'q': q, 'g': g}}


def realization_check(c, block, u, f, q, g):
    x, y, r, n, z, w, o = block[:7]
    residuals = [0.0, -u, -q, -g, u - c.overtime, g - c.chi - u]
    served = []
    for i, value in enumerate(x):
        residuals.extend((-value, value - c.xcap[i], abs(value - round(value))))
    for p in range(c.H):
        k, l = divmod(p, c.L)
        residuals.extend((-y[p], y[p] - c.ycap[p], abs(y[p] - round(y[p]))))
        residuals.append(abs(r[p] + sum(n[(t - 1) * c.H + p] for t in range(1, c.target[k] + 1)) - y[p]))
        for t in range(1, c.T + 1):
            v = n[(t - 1) * c.H + p]
            residuals.extend((-v, abs(v - round(v))))
            if t > c.target[k]:
                residuals.append(abs(v))
        residuals.extend((-r[p], -z[p], abs(r[p] - round(r[p])), abs(z[p] - round(z[p]))))
        available = sum(x[c.ix[1, k, l, j]] for j in range(c.J[k])) + n[p]
        residuals.append(z[p] - available)
        served.append(available - z[p])
    for v in tuple(o) + tuple(w):
        residuals.extend((-v, v - 1, abs(v - round(v))))
    for l in range(c.L):
        residuals.extend((sum(served[k * c.L + l] for k in range(c.K)) - c.M * w[l],
                          c.d[0][l + 1] - f[l], f[l] + c.d[l + 1][0] - q - c.M * (1 - w[l])))
        for lp in range(c.L):
            if l != lp:
                residuals.append(f[lp] + c.d[lp + 1][l + 1] - f[l] - c.M * (2 + o[l * c.L + lp] - w[l] - w[lp]))
    residuals.append(abs(g - q - math.fsum(c.e[p // c.L] * served[p] for p in range(c.H))))
    cost = math.fsum(c.R[p // c.L] * r[p] + c.Z[p // c.L] * z[p] for p in range(c.H)) + c.U * u + c.Q * q
    return max(residuals), cost


def extract_master(model, c, metadata):
    values = {v.VarName: v.X for v in model.getVars()}
    recovered = []
    maximum_violation = 0.0
    negative_masses = []
    weighted_costs = []
    for b, block in enumerate(blocks(c)):
        mass = values[f'm[{b}]']
        if mass < 0:
            negative_masses.append({'block': b, 'mass': mass})
        if mass <= 0:
            continue
        u, q, g = (values[f'{name}[{b}]'] / mass for name in ('ubar', 'qbar', 'gbar'))
        f = [values[f'fbar[{b},{l + 1}]'] / mass for l in range(c.L)]
        violation, cost = realization_check(c, block, u, f, q, g)
        maximum_violation = max(maximum_violation, violation)
        weighted_costs.append(mass * cost)
        recovered.append({'block_id': b, 'beta': mass, 'record': record(c, block, u, f, q, g),
                          'immediate_cost': cost,
                          'transition_expectation': tensor(expected_next(c, block[0], block[3]), c),
                          'maximum_feasibility_residual': violation})
    metadata['recovery_diagnostics'] = {
        'maximum_record_feasibility_residual': maximum_violation,
        'negative_mass_blocks': negative_masses,
        'recovered_objective_residual': abs(math.fsum(weighted_costs) - model.ObjVal),
        'mass_filter': 'Every strictly positive returned mass is recovered; no numerical cutoff',
        'unlisted_original_beta_values': 0,
        'interpretation': 'Residuals describe the numerical incumbent; the algebraic recovery is exact'}
    return {'homogeneous_variables': values, 'beta_records': recovered}


def extract_greedy(c, model, handles):
    x, y = c.observed
    block = (x, y) + tuple(tuple(v.X for v in handles[key]) for key in ('r', 'n', 'z', 'w', 'o'))
    u, q, g = (handles[key].X for key in ('u', 'q', 'g'))
    f = [v.X for v in handles['f']]
    violation, cost = realization_check(c, block, u, f, q, g)
    return {'variables': {v.VarName: v.X for v in model.getVars()},
            'record': record(c, block, u, f, q, g), 'immediate_cost': cost,
            'transition_expectation': tensor(expected_next(c, x, block[3]), c),
            'maximum_feasibility_residual': violation}


def apply_result(result, model, stage_entry):
    result['status'] = stage_entry['status']
    result['solver_metadata']['raw_status'] = stage_entry['raw_status']
    result['solver_metadata']['reported_stage'] = stage_entry['stage']
    result['objective_value'] = attr(model, 'ObjVal') if model.SolCount > 0 else None
    result['mip_gap'] = attr(model, 'MIPGap') if model.SolCount > 0 and model.IsMIP else None
    result['variables'] = {}
    md = result['solver_metadata']
    for key in ('sol_count', 'constr_vio', 'bound_vio', 'int_vio'):
        md.pop(key, None)
        if key in stage_entry:
            md[key] = stage_entry[key]
    for key in ('iis_constraint_names', 'iis_variable_bounds', 'iis_minimal'):
        if key in stage_entry:
            md[key] = stage_entry[key]
    md['coefficient_statistics'] = stage_entry['coefficient_statistics']
    md['numerical_warnings'] = [warning for entry in md['stages'] for warning in entry['numerical_warnings']]


def serializable(value):
    if isinstance(value, float) and not math.isfinite(value):
        return None
    if isinstance(value, dict):
        return {str(k): serializable(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [serializable(v) for v in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', type=float, required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': {'raw_status': None, 'stages': [], 'status_rechecks': [],
                                  'pipeline_complete': False,
                                  'requested_solver_time_seconds': args.time_limit}, 'error': None}
    metadata = result['solver_metadata']
    budget = Budget(args.time_limit)
    models = []
    try:
        def reject_constant(value):
            raise ValueError('Nonfinite JSON number: ' + value)
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            data = json.load(stream, parse_constant=reject_constant)
        result['instance_id'] = required(data, 'metadata.instance_id')
        number(args.time_limit, '--time-limit', 0)
        if args.time_limit <= 0:
            raise ValueError('--time-limit must be strictly positive')
        c = validate(data)
        metadata.update(
            formulation='Full D-ALP (20), exact finite-block R1-R4 construction; complete greedy (22)',
            state_count=c.state_count, feature_count=c.F, active_feature_count=len(c.active),
            literal_master_row_count=1 + c.F + c.H,
            state_row_size=c.state_count * (1 + c.F + c.H),
            literal_action_variable_count=c.T * c.H + 2 * c.H + c.L * c.L + 2 * c.L + 3,
            literal_action_printed_row_count=2 * c.H + c.L * c.L + 2 * c.L + 3,
            original_full_column_count='Potentially infinite; not identified with state or finite-block counts',
            derived=c.derived, state_closure=closure_diagnostic(c),
            stage_selection='D-ALP then greedy' if c.observed is not None else 'D-ALP only',
            probability_and_cache_validation_tolerance={'relative': 1e-10, 'absolute': 1e-12},
            mathematical_scope='Exact encoding of the supplied ALP, not exact dynamic programming',
            recovery='For m>0 use beta=m and times=(ubar,fbar,qbar,gbar)/m; zero-mass fibers vanish',
            source_qualifications=['No routing-order repair or automatic big-M replacement',
                                   'No state-transition clipping or arrival truncation',
                                   'Selected epsilon relevance recipe, without requiring positive-alpha representation'])
        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB
        metadata['gurobi_version'] = list(gp.gurobi.version())
        master, normalization, xr, yr, block_count = build_master(c)
        models.append(master)
        master.Params.TimeLimit = args.time_limit
        metadata['finite_block_count'] = block_count
        metadata['coefficient_statistics'] = statistics(master)
        metadata['parameters'] = parameters(master)
        certificate = None
        if c.cached_policy is not None:
            certificate = policy_certificate(master, c, normalization, xr, yr)
            models.append(certificate)
            metadata['supplied_policy_validation'] = 'Shape/domain validated; global optimality verification pending'
        if args.validate_only:
            result.update(status='VALIDATED', objective_value=None, variables={}, error=None)
            metadata['raw_status'] = int(master.Status)
            metadata['validation_scope'] = 'All input fields and complete finite master constructed; no optimize or IIS called'
            metadata['greedy_stage'] = ('Deferred until optimal full-master multipliers are computed'
                                        if c.observed is not None else 'Not requested')
            return
        entry = optimize_model(master, budget, metadata, 'd_alp')
        apply_result(result, master, entry)
        training = extract_master(master, c, metadata) if master.SolCount > 0 else None
        if training is not None:
            result['variables'] = {'d_alp': training}
        if master.Status != GRB.OPTIMAL:
            metadata['greedy_stage'] = 'Not run: optimal full-master prices are unavailable'
            return
        policy = {'eta': normalization.Pi, 'tau': tuple(row.Pi for row in xr), 'rho': tuple(row.Pi for row in yr)}
        number(policy['eta'], 'computed policy eta')
        for family in ('tau', 'rho'):
            for i, value in enumerate(policy[family]):
                number(value, f'computed policy {family}[{i}]', 0)
        policy_json = {'eta': policy['eta'], 'tau': tensor(policy['tau'], c), 'rho': matrix(policy['rho'], c)}
        result['variables']['policy'] = policy_json
        parent_value = policy['eta'] + math.fsum(policy['tau'][i] * c.b[i] for i in range(c.F)) + math.fsum(policy['rho'][p] * c.mu[p] for p in range(c.H))
        metadata['parent_dual_objective'] = parent_value
        metadata['parent_master_objective_residual'] = abs(parent_value - master.ObjVal)
        metadata['policy_provenance'] = 'Pi of original unscaled (20b), all (20c), and all (20d) rows of optimal full master'
        if certificate is not None:
            if budget.remaining() <= 0:
                metadata['supplied_policy_validation'] = 'Not completed: total Gurobi budget exhausted'
                metadata['greedy_stage'] = 'Not run: supplied policy cache verification pending'
                return
            check = optimize_model(certificate, budget, metadata, 'supplied_policy_certificate')
            if certificate.Status != GRB.OPTIMAL:
                metadata['supplied_policy_validation'] = 'Not certified: ' + check['status']
                metadata['greedy_stage'] = 'Not run: supplied policy cache verification unresolved'
                return
            cached = c.cached_policy
            cached_value = cached['eta'] + math.fsum(cached['tau'][i] * c.b[i] for i in range(c.F)) + math.fsum(cached['rho'][p] * c.mu[p] for p in range(c.H))
            tolerance = 10 * max(master.Params.FeasibilityTol, master.Params.OptimalityTol) * max(1.0, abs(master.ObjVal), abs(cached_value))
            metadata['supplied_policy_certificate'] = {'minimum_parent_slack': certificate.ObjVal,
                                                       'parent_objective': cached_value,
                                                       'master_objective': master.ObjVal,
                                                       'numerical_check_tolerance': tolerance}
            if certificate.ObjVal < -tolerance or abs(cached_value - master.ObjVal) > tolerance:
                raise ValueError('derived.policy is inconsistent with an optimal full-instance ALP policy: '
                                 + json.dumps(metadata['supplied_policy_certificate']))
            metadata['supplied_policy_validation'] = 'Global parent feasibility and optimal objective checked to recorded numerical tolerance; computed Pi used'
        if c.observed is None:
            metadata['pipeline_complete'] = True
            return
        greedy, handles = build_greedy(c, policy)
        models.append(greedy)
        metadata['greedy_coefficient_statistics'] = statistics(greedy)
        if budget.remaining() <= 0:
            metadata['greedy_stage'] = 'Constructed but not optimized: total Gurobi budget exhausted'
            return
        daily = optimize_model(greedy, budget, metadata, 'greedy')
        metadata['training_result'] = {'status': entry['status'], 'raw_status': entry['raw_status'],
                                       'objective_value': master.ObjVal}
        apply_result(result, greedy, daily)
        if greedy.SolCount > 0:
            result['variables'] = {'d_alp': training, 'policy': policy_json,
                                   'greedy': extract_greedy(c, greedy, handles)}
        else:
            # Keep the normal contract empty for the reported model without an
            # incumbent, while retaining all available training values separately.
            metadata['training_result']['variables'] = {'d_alp': training, 'policy': policy_json}
        metadata['greedy_stage'] = daily['status']
        metadata['pipeline_complete'] = greedy.Status == GRB.OPTIMAL
    except Exception as exc:
        result.update(status='ERROR', objective_value=None, variables={}, mip_gap=None,
                      error=str(exc))
        metadata['exception_type'] = type(exc).__name__
        metadata['exception_traceback'] = traceback.format_exc()
        metadata['pipeline_complete'] = False
        if metadata['stages']:
            last = metadata['stages'][-1]
            if 'raw_status' in last:
                metadata['raw_status'] = last['raw_status']
    finally:
        result['runtime_seconds'] = budget.consumed
        metadata['consumed_solver_time_seconds'] = budget.consumed
        metadata['remaining_solver_time_seconds'] = budget.remaining()
        metadata['gurobi_computation_calls'] = budget.calls
        metadata['time_accounting'] = 'Wall time inside optimize and computeIIS only; construction and extraction excluded'
        if metadata['stages']:
            metadata['numerical_warnings'] = [warning for stage in metadata['stages']
                                               for warning in stage['numerical_warnings']]
        with open(args.output, 'w', encoding='utf-8') as stream:
            json.dump(serializable(result), stream, ensure_ascii=False, allow_nan=False, indent=2)
            stream.write('\n')
        for model in reversed(models):
            try:
                model.dispose()
            except Exception:
                pass


if __name__ == '__main__':
    main()
