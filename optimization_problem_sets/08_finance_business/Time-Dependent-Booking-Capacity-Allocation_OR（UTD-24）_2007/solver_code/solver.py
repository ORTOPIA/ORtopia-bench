#!/usr/bin/env python3
"""05_solver.py: complete normalized P1 and separately constructed D1.

Source: Adelman (2007), Section 4.1, equations (18), (19), (21),
(16), and (17), with the state/action definitions supplied by the caller.
Both models use R_1={c}; later periods use the entire resource-state box.
This is the source's affine approximation, not an exact dynamic program.
P1 masses are not asserted to recover an implementable control policy.

The historical compatibility review covered only the canonical model.
This implementation separately validates the current required input fields.
No execution or successful solve is asserted by this source file.
"""

import argparse
import itertools
import json
import math
import sys
import time
import traceback
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


CACHE_ATOL = 1e-10
CACHE_RTOL = 1e-10
CHECK_TOL = 1e-7
THREADS = 2


def required(data, path):
    current = data
    prefix = []
    for part in path.split('.'):
        prefix.append(part)
        if not isinstance(current, dict) or part not in current:
            raise ValueError('Missing required field: ' + '.'.join(prefix))
        current = current[part]
    return current


def integer(value, path, minimum=None):
    if type(value) is not int:
        raise ValueError(path + ' must be a JSON integer')
    if minimum is not None and value < minimum:
        raise ValueError(path + ' must be >= ' + str(minimum))
    return value


def array(value, length, path):
    if not isinstance(value, list):
        raise ValueError(path + ' must be an array')
    if len(value) != length:
        raise ValueError(f'{path}: expected length {length}, received {len(value)}')
    return value


def rational(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float, Decimal)):
        raise ValueError(path + ' must be a finite JSON number')
    if isinstance(value, Decimal) and not value.is_finite():
        raise ValueError(path + ' must be finite')
    if isinstance(value, float) and not math.isfinite(value):
        raise ValueError(path + ' must be finite')
    return Fraction(value)


def as_double(value, path):
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(path + ' cannot be represented as a finite Gurobi coefficient') from exc
    if not math.isfinite(result):
        raise ValueError(path + ' cannot be represented as a finite Gurobi coefficient')
    if value != 0 and result == 0:
        raise ValueError(path + ' underflows the Gurobi floating-point representation')
    return result


def check_cache(value, expected, path, probability=False):
    actual = rational(value, path)
    if actual < 0 or (probability and actual > 1):
        raise ValueError(path + ' is outside its required domain')
    observed = as_double(actual, path)
    if not math.isclose(observed, expected, rel_tol=CACHE_RTOL, abs_tol=CACHE_ATOL):
        raise ValueError(f'{path}: supplied {value!s}; recomputed {expected!r}')
    return abs(observed - expected)


def state_box(c):
    """Lexicographic Cartesian enumeration without materializing the box."""
    r = [0] * len(c)
    while True:
        yield tuple(r)
        i = len(c) - 1
        while i >= 0 and r[i] == c[i]:
            r[i] = 0
            i -= 1
        if i < 0:
            return
        r[i] += 1


def availability(d, r):
    return tuple(all(d['A'][i][j] <= r[i] for i in range(d['m']))
                 for j in range(d['n']))


def pairs(d, t):
    states = (tuple(d['c']),) if t == 0 else state_box(d['c'])
    for r in states:
        allowed = availability(d, r)
        choices = [(0, 1) if flag else (0,) for flag in allowed]
        for u in itertools.product(*choices):
            yield r, u


def residual_tracker():
    return {'checked_rows': 0, 'max_absolute_violation': 0.0,
            'max_scaled_violation': 0.0, 'worst_row': None}


def record_residual(tracker, violation, scale, name):
    tracker['checked_rows'] += 1
    violation = max(0.0, float(violation))
    if violation > tracker['max_absolute_violation']:
        tracker['max_absolute_violation'] = violation
        tracker['worst_row'] = name
    tracker['max_scaled_violation'] = max(
        tracker['max_scaled_violation'], violation / max(1.0, scale))


def validate_instance(raw, byte_count, metadata):
    if not isinstance(raw, dict):
        raise ValueError('The instance must be a JSON object')
    md = required(raw, 'metadata')
    if not isinstance(md, dict):
        raise ValueError('metadata must be an object')
    for key in ('instance_id', 'size', 'generator'):
        if not isinstance(required(raw, 'metadata.' + key), str):
            raise ValueError('metadata.' + key + ' must be a string')
    if md['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(required(raw, 'metadata.scale'), 'metadata.scale', 1)
    integer(required(raw, 'metadata.seed'), 'metadata.seed')

    d = {key: integer(required(raw, key), key, 1) for key in ('m', 'n', 'tau')}
    m, n, tau = d['m'], d['n'], d['tau']
    d['c'] = [integer(v, f'c[{i}]', 1)
              for i, v in enumerate(array(required(raw, 'c'), m, 'c'))]
    for i, value in enumerate(d['c']):
        as_double(value, f'c[{i}]')
    A = array(required(raw, 'A'), m, 'A')
    d['A'] = [[integer(v, f'A[{i}][{j}]')
               for j, v in enumerate(array(row, n, f'A[{i}]'))]
              for i, row in enumerate(A)]
    d['f'] = [rational(v, f'f[{j}]')
              for j, v in enumerate(array(required(raw, 'f'), n, 'f'))]
    for j, value in enumerate(d['f']):
        if value <= 0:
            raise ValueError(f'f[{j}] must be positive')
        as_double(value, f'f[{j}]')
    d['p'] = []
    for t, row in enumerate(array(required(raw, 'p'), tau, 'p')):
        values = [rational(v, f'p[{t}][{j}]')
                  for j, v in enumerate(array(row, n, f'p[{t}]'))]
        if any(v < 0 or v > 1 for v in values) or sum(values, Fraction(0)) > 1:
            raise ValueError(f'p[{t}] must be nonnegative probabilities summing to at most one')
        for j, value in enumerate(values):
            as_double(value, f'p[{t}][{j}]')
        d['p'].append(values)

    terminal_theta = rational(required(raw, 'terminal.theta'), 'terminal.theta')
    terminal_V = [rational(v, f'terminal.V[{i}]')
                  for i, v in enumerate(array(required(raw, 'terminal.V'), m, 'terminal.V'))]
    if terminal_theta != 0 or any(v != 0 for v in terminal_V):
        raise ValueError('terminal.theta and every terminal.V entry must equal exactly zero')

    d['no_arrival'] = array(required(raw, 'derived.no_arrival'), tau, 'derived.no_arrival')
    d['e'] = array(required(raw, 'derived.expected_next_resource'), tau,
                   'derived.expected_next_resource')
    d['q'] = array(required(raw, 'derived.expected_revenue'), tau,
                   'derived.expected_revenue')

    # Count all states without allocating actions or state/action collections.
    S = sum(1 << sum(availability(d, r)) for r in state_box(d['c']))
    first_count = 1 << sum(availability(d, tuple(d['c'])))
    N = first_count + (tau - 1) * S
    d['N'], d['S'], d['first_count'] = N, S, first_count
    planning = {
        'full_state_count': math.prod(ci + 1 for ci in d['c']),
        'S': S, 'initial_pair_count': first_count, 'N': N,
        'period_state_blocks': 1 + (tau - 1) * math.prod(ci + 1 for ci in d['c']),
        'P1_variables': N, 'P1_rows': tau * (m + 1),
        'D1_variables': tau * (m + 1), 'D1_rows': N,
        'P1_nonzero_upper_bound': (2 * m + 1) * N,
        'D1_nonzero_upper_bound': 2 * (m + 1) * N,
        'input_bytes': byte_count, 'declared_metadata_scale': md['scale'],
        'generation_planning_overruns': []}
    limits = {'P1_variables': 4067, 'P1_rows': 300, 'D1_variables': 300,
              'P1_nonzero_upper_bound': 20335, 'D1_nonzero_upper_bound': 24402,
              'input_bytes': 2 * 1024 * 1024}
    for key, limit in limits.items():
        if planning[key] > limit:
            planning['generation_planning_overruns'].append(
                {'quantity': key, 'value': planning[key], 'planning_budget': limit})
    metadata['structural_counts'] = planning
    if planning['generation_planning_overruns']:
        print('Generation planning budgets exceeded; the complete model will be retained: ' +
              json.dumps(planning['generation_planning_overruns']), file=sys.stderr)

    for t in range(tau):
        count = first_count if t == 0 else S
        array(d['q'][t], count, f'derived.expected_revenue[{t}]')
        array(d['e'][t], count, f'derived.expected_next_resource[{t}]')

    revenues = [sum((d['p'][t][j] * d['f'][j] for j in range(n)), Fraction(0))
                for t in range(tau)]
    theta_witness = [0.0] * (tau + 1)
    tail = Fraction(0)
    for t in range(tau - 1, -1, -1):
        tail += revenues[t]
        theta_witness[t] = as_double(tail, f'D1 witness theta[{t + 1}]')
    bound = as_double(tail, 'sum_tj p[t,j]*f[j]')
    bound2 = as_double(tau * max(d['f']), 'tau*max(f)')

    pcheck, dcheck = residual_tracker(), residual_tracker()
    masses, moments, next_moments = [], [], []
    witness_objective = 0.0
    max_cache_error = 0.0
    pnnz = dnnz = domain_checks = 0
    for t in range(tau):
        residual_probability = 1 - sum(d['p'][t], Fraction(0))
        na = as_double(residual_probability, f'no_arrival[{t}]')
        max_cache_error = max(max_cache_error, check_cache(
            d['no_arrival'][t], na, f'derived.no_arrival[{t}]', True))
        d['no_arrival'][t] = na
        mass = 0.0
        moment = [0.0] * m
        following = [0.0] * m
        for k, (r, u) in enumerate(pairs(d, t)):
            active = [j for j in range(n) if u[j]]
            q_exact = sum((d['p'][t][j] * d['f'][j] for j in active), Fraction(0))
            q = as_double(q_exact, f'expected_revenue[{t}][{k}]')
            max_cache_error = max(max_cache_error, check_cache(
                d['q'][t][k], q, f'derived.expected_revenue[{t}][{k}]'))
            cached_e = array(d['e'][t][k], m, f'derived.expected_next_resource[{t}][{k}]')
            e = []
            for i in range(m):
                # Exact rational evaluation avoids cancellation before conversion
                # to Gurobi's ordinary floating-point coefficient storage.
                e_exact = Fraction(r[i]) - sum(
                    (d['p'][t][j] * d['A'][i][j] for j in active), Fraction(0))
                if e_exact < 0:
                    raise ValueError('Internal inconsistency: feasible action produced negative expectation')
                value = as_double(e_exact, f'expected_next_resource[{t}][{k}][{i}]')
                max_cache_error = max(max_cache_error, check_cache(
                    cached_e[i], value, f'derived.expected_next_resource[{t}][{k}][{i}]'))
                e.append(value)
            # Supplied caches are audited, then replaced in memory by recomputed
            # canonical coefficients. Cache tolerance does not relax either LP.
            d['q'][t][k], d['e'][t][k] = q, e
            nr, ne = sum(v != 0 for v in r), sum(v != 0 for v in e)
            pnnz += 1 + nr + (ne if t + 1 < tau else 0)
            dnnz += 1 + nr + (1 + ne if t + 1 < tau else 0)

            wx = 1.0 if r == tuple(d['c']) and not any(u) else 0.0
            if wx < 0:
                raise ValueError('P1 witness violates a variable lower bound')
            domain_checks += 1
            mass += wx
            witness_objective += q * wx
            for i in range(m):
                moment[i] += r[i] * wx
                following[i] += e[i] * wx
            lhs = theta_witness[t] - theta_witness[t + 1]
            record_residual(dcheck, max(0.0, q - lhs),
                            1 + abs(theta_witness[t]) + abs(theta_witness[t + 1]) + abs(q),
                            f'D1_Eq17_t{t + 1}_k{k}')
        masses.append(mass)
        moments.append(moment)
        next_moments.append(following)
        record_residual(pcheck, abs(mass - 1), 1 + abs(mass), f'P1_Eq21_t{t + 1}')
        for i in range(m):
            rhs = float(d['c'][i]) if t == 0 else next_moments[t - 1][i]
            record_residual(pcheck, abs(moment[i] - rhs), 1 + abs(moment[i]) + abs(rhs),
                            f'P1_Eq19_t{t + 1}_i{i + 1}')
    if pcheck['max_scaled_violation'] > CHECK_TOL or dcheck['max_scaled_violation'] > CHECK_TOL:
        raise ValueError('Numerical verification of the source-supported feasibility witnesses failed')
    if not (0 <= witness_objective <= bound <= bound2):
        raise ValueError('Source-supported witness/objective bound verification failed')
    planning['P1_exact_nonzeros'] = pnnz
    planning['D1_exact_nonzeros'] = dnnz
    metadata['input_validation'] = {
        'cache_absolute_tolerance': CACHE_ATOL, 'cache_relative_tolerance': CACHE_RTOL,
        'maximum_cache_absolute_discrepancy': max_cache_error,
        'probability_domains': 'checked exactly using the parsed JSON decimal values',
        'canonical_coefficients': 'recomputed with rational arithmetic, then converted to doubles',
        'signed_A_present': any(v < 0 for row in d['A'] for v in row)}
    metadata['witness_verification'] = {
        'scaled_tolerance': CHECK_TOL, 'P1': pcheck, 'D1': dcheck,
        'P1_variable_domains_checked': domain_checks,
        'D1_free_variable_domains_checked': tau * (m + 1),
        'terminal_coefficients_checked': m + 1,
        'P1_witness_objective': witness_objective,
        'D1_witness_objective': theta_witness[0],
        'revenue_upper_bound': bound, 'tau_max_f_upper_bound': bound2}
    return d


def safe_attr(model, name):
    try:
        return model.getAttr(name)
    except Exception:
        return None


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT')
    for name in names:
        if hasattr(GRB, name) and getattr(GRB, name) == code:
            return name
    return 'STATUS_' + str(code)


def numerical_value(value):
    if value is None:
        return None
    if isinstance(value, float) and not math.isfinite(value):
        return None
    return value


def coefficient_statistics(model):
    result = {}
    for name in ('NumVars', 'NumConstrs', 'NumNZs', 'DNumNZs', 'NumQNZs',
                 'NumQCNZs', 'NumGenConstrs', 'IsMIP', 'MinCoeff', 'MaxCoeff',
                 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
        value = safe_attr(model, name)
        if value is not None:
            result[name] = numerical_value(value)
    return result


def parameter_snapshot(model):
    result = {}
    for name in ('Threads', 'TimeLimit', 'DualReductions', 'InfUnbdInfo',
                 'MemLimit', 'SoftMemLimit', 'FeasibilityTol', 'OptimalityTol'):
        try:
            value = getattr(model.Params, name)
        except Exception:
            continue
        if isinstance(value, (int, float)) and (not math.isfinite(value) or value >= GRB.INFINITY):
            value = 'unlimited'
        result[name] = value
    return result


def configure(model, md, requested_limit):
    model.Params.Threads = THREADS
    model.Params.FeasibilityTol = 1e-9
    model.Params.OptimalityTol = 1e-9
    model.Params.TimeLimit = requested_limit
    model.Params.OutputFlag = 1
    model.Params.LogToConsole = 0
    model.Params.LogFile = ''
    try:
        model.Params.InfUnbdInfo = 1
        md['InfUnbdInfo_enabled'] = True
    except gp.GurobiError as exc:
        md['InfUnbdInfo_enabled'] = False
        md['InfUnbdInfo_error'] = str(exc)
    # Both models are continuous LPs. MemLimit and SoftMemLimit remain at
    # their unlimited defaults; MIP node files are inapplicable.


def build_models(d, env, owned, primary_md, dual_md, time_limit):
    m, tau = d['m'], d['tau']
    primal = gp.Model('P1_normalized_affine', env=env)
    owned.append(primal)
    dual = gp.Model('D1_affine_paired', env=env)
    owned.append(dual)
    configure(primal, primary_md, time_limit)
    configure(dual, dual_md, time_limit)
    balances, normalization = [], []
    for t in range(tau):
        row = []
        for i in range(m):
            rhs = float(d['c'][i]) if t == 0 else 0.0
            row.append(primal.addConstr(gp.LinExpr() == rhs,
                                        name=f'P1_Eq19_t{t + 1}_i{i + 1}'))
        balances.append(row)
        normalization.append(primal.addConstr(gp.LinExpr() == 1.0,
                                               name=f'P1_Eq21_t{t + 1}'))
    primal.update()
    theta, V = [], []
    for t in range(tau):
        theta.append(dual.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY,
                                 vtype=GRB.CONTINUOUS, name=f'theta_t{t + 1}'))
        V.append([dual.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY,
                              vtype=GRB.CONTINUOUS, name=f'V_t{t + 1}_i{i + 1}')
                  for i in range(m)])
    primal.ModelSense = GRB.MAXIMIZE
    dual_objective = gp.LinExpr(1.0, theta[0])
    for i in range(m):
        dual_objective.addTerms(float(d['c'][i]), V[0][i])
    dual.setObjective(dual_objective, GRB.MINIMIZE)

    for t in range(tau):
        for k, (r, u) in enumerate(pairs(d, t)):
            q, e = d['q'][t][k], d['e'][t][k]
            coefficients, rows = [1.0], [normalization[t]]
            for i in range(m):
                if r[i] != 0:
                    coefficients.append(float(r[i]))
                    rows.append(balances[t][i])
                if t + 1 < tau and e[i] != 0:
                    coefficients.append(-e[i])
                    rows.append(balances[t + 1][i])
            primal.addVar(lb=0.0, ub=GRB.INFINITY, obj=q,
                          vtype=GRB.CONTINUOUS, column=gp.Column(coefficients, rows),
                          name=f'X_t{t + 1}_k{k}')
            lhs = gp.LinExpr(1.0, theta[t])
            if t + 1 < tau:
                lhs.addTerms(-1.0, theta[t + 1])
            for i in range(m):
                if r[i] != 0:
                    lhs.addTerms(float(r[i]), V[t][i])
                if t + 1 < tau and e[i] != 0:
                    lhs.addTerms(-e[i], V[t + 1][i])
            dual.addConstr(lhs >= q, name=f'D1_Eq17_t{t + 1}_k{k}')
    primal.update()
    dual.update()
    counts = primary_md['structural_counts']
    expected = ((primal, d['N'], tau * (m + 1), counts['P1_exact_nonzeros']),
                (dual, tau * (m + 1), d['N'], counts['D1_exact_nonzeros']))
    for model, nv, nc, nnz in expected:
        if model.NumVars != nv or model.NumConstrs != nc:
            raise RuntimeError('Constructed model dimensions do not match complete canonical enumeration')
        actual_nnz = safe_attr(model, 'DNumNZs')
        if actual_nnz is None:
            actual_nnz = safe_attr(model, 'NumNZs')
        if actual_nnz is not None and actual_nnz != nnz:
            raise RuntimeError(
                f'{model.ModelName}: expected {nnz} nonzero coefficients, retained {actual_nnz}. '
                'Gurobi may have discarded coefficients below its storage threshold; '
                'the requested formulation cannot be silently changed.')
    return primal, dual, theta, V


class SolverBudget:
    def __init__(self, requested, metadata):
        self.requested = requested
        self.consumed = 0.0
        self.calls = []
        self.metadata = metadata
        self.publish()

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def publish(self):
        self.metadata['requested_solver_time_seconds'] = self.requested
        self.metadata['consumed_solver_time_seconds'] = self.consumed
        self.metadata['solver_time_accounting'] = 'wall time inside optimize and computeIIS calls only'
        self.metadata['gurobi_calls'] = self.calls

    def call(self, model, operation, limit, function):
        model.Params.TimeLimit = limit
        record = {'model': model.ModelName, 'operation': operation, 'time_limit_seconds': limit}
        self.calls.append(record)
        start = time.perf_counter()
        try:
            function()
        except Exception as exc:
            record['error'] = f'{type(exc).__name__}: {exc}'
            raise
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            record['elapsed_seconds'] = elapsed
            raw = safe_attr(model, 'Status')
            record['raw_status'] = raw
            record['status'] = status_name(raw) if raw is not None else None
            record['reported_gurobi_runtime_seconds'] = numerical_value(safe_attr(model, 'Runtime'))
            self.publish()


def warning_callback(md):
    warnings = []
    lookup = {}
    md['gurobi_numerical_warnings'] = warnings
    md['warning_capture_scope'] = 'MESSAGE callbacks during optimization and IIS computation'
    def callback(model, where):
        if where != GRB.Callback.MESSAGE:
            return
        try:
            message = model.cbGet(GRB.Callback.MSG_STRING).strip()
            lower = message.lower()
            triggers = ('warning', 'numerical', 'ill-conditioned', 'ill conditioned',
                        'quad precision', 'unscaled', 'large matrix', 'large rhs',
                        'large bounds', 'large objective')
            if message and any(word in lower for word in triggers):
                if message in lookup:
                    warnings[lookup[message]]['occurrences'] += 1
                else:
                    lookup[message] = len(warnings)
                    warnings.append({'message': message, 'occurrences': 1})
        except Exception as exc:
            md['warning_callback_error'] = f'{type(exc).__name__}: {exc}'
    return callback


def update_quality(model, md):
    count = safe_attr(model, 'SolCount')
    md['sol_count'] = count
    for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
        md[key] = numerical_value(safe_attr(model, attr)) if count is not None and count > 0 else None
    if count is not None and count > 0:
        for attr in ('DualVio', 'ComplVio', 'Kappa', 'KappaExact'):
            value = safe_attr(model, attr)
            if value is not None:
                md[attr] = numerical_value(value)


def solve_model(model, md, budget, first=False):
    callback = warning_callback(md)
    md['status_rechecks'] = []
    limit = budget.requested if first else budget.remaining()
    if limit <= 0:
        md['solve_skipped'] = 'No remaining total Gurobi computation budget'
        raw = int(model.Status)
    else:
        budget.call(model, 'optimize', limit, lambda: model.optimize(callback))
        raw = int(model.Status)
        md['raw_status'] = raw
        if raw == GRB.INF_OR_UNBD:
            md['initial_status'] = {'raw_status': raw, 'status': status_name(raw),
                                    'sol_count': safe_attr(model, 'SolCount')}
            remaining = budget.remaining()
            if remaining > 0:
                recheck = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                           'model_reset': True, 'model_changed': False}
                md['status_rechecks'].append(recheck)
                model.Params.DualReductions = 0
                model.reset()
                try:
                    budget.call(model, 'INF_OR_UNBD_recheck', remaining,
                                lambda: model.optimize(callback))
                finally:
                    code = safe_attr(model, 'Status')
                    count = safe_attr(model, 'SolCount')
                    recheck.update({'raw_status': code,
                                    'status': status_name(code) if code is not None else None,
                                    'sol_count': count,
                                    'incumbent_found': count is not None and count > 0})
                raw = int(model.Status)
            else:
                md['status_recheck_skipped'] = 'No remaining total Gurobi computation budget'
        md['raw_status'] = raw
        if raw == GRB.INFEASIBLE:
            remaining = budget.remaining()
            md['iis'] = {'attempted': remaining > 0}
            if remaining > 0:
                try:
                    budget.call(model, 'computeIIS', remaining, lambda: model.computeIIS(callback))
                    names = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
                    md['iis']['constraint_names'] = names
                    md['iis_constraint_names'] = names
                    md['iis']['minimal'] = safe_attr(model, 'IISMinimal')
                    md['iis']['variable_lower_bounds'] = [v.VarName for v in model.getVars() if v.IISLB]
                    md['iis']['variable_upper_bounds'] = [v.VarName for v in model.getVars() if v.IISUB]
                except Exception as exc:
                    md['iis']['error'] = f'{type(exc).__name__}: {exc}'
            else:
                md['iis']['skipped_reason'] = 'No remaining total Gurobi computation budget'
    md['raw_status'] = raw
    update_quality(model, md)
    md['parameters'] = parameter_snapshot(model)
    count = md['sol_count']
    objective = numerical_value(safe_attr(model, 'ObjVal')) if count is not None and count > 0 else None
    gap = numerical_value(safe_attr(model, 'MIPGap')) if count is not None and count > 0 else None
    return {'status': status_name(raw), 'objective_value': objective, 'variables': {},
            'runtime_seconds': sum(c['elapsed_seconds'] for c in budget.calls
                                   if c['model'] == model.ModelName),
            'mip_gap': gap, 'solver_metadata': md, 'error': None}


class StableSum:
    def __init__(self):
        self.total = 0.0
        self.correction = 0.0

    def add(self, value):
        updated = self.total + value
        if abs(self.total) >= abs(value):
            self.correction += (self.total - updated) + value
        else:
            self.correction += (value - updated) + self.total
        self.total = updated

    def value(self):
        return self.total + self.correction


def solution_number(value, name):
    value = float(value)
    if not math.isfinite(value):
        raise RuntimeError('Nonfinite optimized value: ' + name)
    return value


def extract_primal(model, d, md):
    values = model.getAttr('X')
    if len(values) != d['N']:
        raise RuntimeError('P1 solution length does not match canonical variable indexing')
    entries = []
    check = residual_tracker()
    previous_expected = None
    objective = StableSum()
    position = 0
    bound_violation = 0.0
    for t in range(d['tau']):
        mass = StableSum()
        moments = [StableSum() for _ in range(d['m'])]
        expected = [StableSum() for _ in range(d['m'])]
        for k, (r, u) in enumerate(pairs(d, t)):
            x = solution_number(values[position], f'X_t{t + 1}_k{k}')
            position += 1
            entries.append({'t': t + 1, 'pair_index': k, 'r': list(r), 'u': list(u), 'value': x})
            mass.add(x)
            objective.add(d['q'][t][k] * x)
            bound_violation = max(bound_violation, -x)
            for i in range(d['m']):
                moments[i].add(float(r[i]) * x)
                expected[i].add(d['e'][t][k][i] * x)
        actual_mass = mass.value()
        record_residual(check, abs(actual_mass - 1), 1 + abs(actual_mass), f'P1_Eq21_t{t + 1}')
        for i in range(d['m']):
            lhs = moments[i].value()
            rhs = float(d['c'][i]) if t == 0 else previous_expected[i]
            record_residual(check, abs(lhs - rhs), 1 + abs(lhs) + abs(rhs),
                            f'P1_Eq19_t{t + 1}_i{i + 1}')
        previous_expected = [v.value() for v in expected]
    check.update({'max_variable_lower_bound_violation': bound_violation,
                  'recomputed_objective': objective.value(),
                  'objective_discrepancy': abs(objective.value() - model.ObjVal),
                  'scaled_tolerance': CHECK_TOL,
                  'within_reported_tolerance': check['max_scaled_violation'] <= CHECK_TOL
                                              and bound_violation <= CHECK_TOL})
    md['independent_solution_checks'] = check
    if not check['within_reported_tolerance']:
        raise RuntimeError('P1 incumbent failed independent residual or variable-bound checks: ' + str(check))
    return {'X': entries}


def extract_dual(model, theta_vars, V_vars, d, md):
    theta = [solution_number(v, f'theta[{t + 1}]')
             for t, v in enumerate(model.getAttr('X', theta_vars))]
    V = [[solution_number(value, f'V[{t + 1}][{i + 1}]')
          for i, value in enumerate(model.getAttr('X', row))]
         for t, row in enumerate(V_vars)]
    check = residual_tracker()
    for t in range(d['tau']):
        for k, (r, u) in enumerate(pairs(d, t)):
            terms = [theta[t]]
            terms.extend(float(r[i]) * V[t][i] for i in range(d['m']))
            if t + 1 < d['tau']:
                terms.append(-theta[t + 1])
                terms.extend(-d['e'][t][k][i] * V[t + 1][i] for i in range(d['m']))
            lhs = math.fsum(terms)
            q = d['q'][t][k]
            record_residual(check, max(0.0, q - lhs), 1 + math.fsum(abs(v) for v in terms) + abs(q),
                            f'D1_Eq17_t{t + 1}_k{k}')
    objective = math.fsum([theta[0]] + [float(d['c'][i]) * V[0][i] for i in range(d['m'])])
    check.update({'recomputed_objective': objective,
                  'objective_discrepancy': abs(objective - model.ObjVal),
                  'scaled_tolerance': CHECK_TOL,
                  'within_reported_tolerance': check['max_scaled_violation'] <= CHECK_TOL})
    md['independent_solution_checks'] = check
    if not check['within_reported_tolerance']:
        raise RuntimeError('D1 incumbent failed independent residual checks: ' + str(check))
    return {'theta': theta, 'V': V}


def reject_constant(text):
    raise ValueError('Nonfinite JSON numeric token: ' + text)


def unique_object(pairs_list):
    result = {}
    for key, value in pairs_list:
        if key in result:
            raise ValueError('Duplicate JSON object key: ' + key)
        result[key] = value
    return result


def json_safe(value):
    if isinstance(value, dict):
        return {str(k): json_safe(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [json_safe(v) for v in value]
    if isinstance(value, float) and not math.isfinite(value):
        return None
    return value


def offer_probabilities(data):
    import hashlib
    import numpy as np
    horizon=data['tau']
    law=data['p']
    if data['m']!=1 or data['n']!=2 or data['c']!=[1] or data['A']!=[[1,1]] or len(data['f'])!=2 or not 0<data['f'][0]<data['f'][1]:
        raise ValueError('Invalid two-class shared inventory')
    if law!={'encoding':'shake256_u8_pairs_v1','seed':data['metadata']['seed'],'denominator':1048576}:
        raise ValueError('Unknown arrival model')
    rates=np.frombuffer(hashlib.shake_256(('booking-arrivals:'+str(law['seed'])).encode()).digest(2*horizon),dtype=np.uint8).reshape(horizon,2)
    return (1+rates[:,0]%6)/1048576.,(2+rates[:,1]%8)/1048576.


def one_unit_plan(data):
    import numpy as np
    p,q=offer_probabilities(data)
    t=len(p)
    low,high=data['f']
    value=np.zeros(t+1)
    decision=np.empty(t,dtype=np.uint8)
    for i in range(t-1,-1,-1):
        future=value[i+1]
        decision[i]=(int(low>=future)+2*int(high>=future))
        value[i]=future+p[i]*max(0.,low-future)+q[i]*max(0.,high-future)
    return decision,value


def booking_lp(data,limit,validate_only=False):
    import base64,gc,time,zlib
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    from scipy.sparse import coo_array
    started=time.monotonic()
    t=data['tau']
    p,q=offer_probabilities(data)
    low,high=data['f']
    optimal,value=one_unit_plan(data)
    first=np.arange(t,dtype=np.int32)*5
    period=np.repeat(np.arange(t,dtype=np.int32),5)[1:]
    action=np.tile(np.array([-1,0,1,2,3],dtype=np.int8),t)[1:]
    occupied=action>=0
    low_offer=occupied & ((action & 1)!=0)
    high_offer=occupied & ((action & 2)!=0)
    buy_low=low_offer*p[period]
    buy_high=high_offer*q[period]
    expected=occupied.astype(float)-buy_low-buy_high
    fare=buy_low*low+buy_high*high
    cols=len(period)
    ids=np.arange(cols,dtype=np.int32)
    active=occupied.nonzero()[0].astype(np.int32)
    linked=(occupied & (period<t-1)).nonzero()[0].astype(np.int32)
    eqrows=2*t
    tight=np.r_[first+optimal,first[1:]-1]
    def build_dual(dual,env):
        # Each physical column has a normalization coefficient, its resource
        # balance coefficient, and an expected balance in the following period.
        rows=[2*period,2*period[active]+1,2*period[linked]+3]
        variables=[ids,active,linked]
        coef=[np.ones(cols),np.ones(len(active)),-expected[linked]]
        rhs=np.zeros(eqrows)
        if dual:
            future=ids[period<t-1]
            rows.append(2*period[future]+2)
            variables.append(future)
            coef.append(np.full(len(future),-1.))
            r,c=np.concatenate(variables),np.concatenate(rows)
            rc=(cols,eqrows)
        else:
            r,c=np.concatenate(rows),np.concatenate(variables)
            rc=(eqrows,cols)
        mat=coo_array((np.concatenate(coef),(r,c)),shape=rc).tocsc()
        if dual:
            obj=np.zeros(eqrows);obj[:2]=1.
            m=gp.loadModel(env=env,numvars=eqrows,numconstrs=cols,modelsense=GRB.MINIMIZE,obj=obj,lb=np.full(eqrows,-GRB.INFINITY),
                rhs=fare,sense=np.full(cols,b'>',dtype='S1'),constr_csc=(mat.data,mat.indices,mat.indptr))
            vb=np.zeros(eqrows,dtype=np.int32);vb[0]=-3
            cb=np.zeros(cols,dtype=np.int32);cb[tight]=-1
        else:
            rhs[::2]=1.;rhs[1]=1.
            m=gp.loadModel(env=env,numvars=cols,numconstrs=eqrows,modelsense=GRB.MAXIMIZE,obj=fare, rhs=rhs,sense=np.full(eqrows,b'=',dtype='S1'),
                constr_csc=(mat.data,mat.indices,mat.indptr))
            vb=np.full(cols,-1,dtype=np.int32);vb[tight]=0
            cb=np.full(eqrows,-1,dtype=np.int32);cb[0]=0
        return m,vb,cb
    stats=[]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.setParam('Threads',1)
        env.start()
        for dual in (False,True):
            model,vb,cb=build_dual(dual,env)
            try:
                if validate_only:
                    stats.append(dict(variables=model.NumVars,constraints=model.NumConstrs,raw_status=model.Status))
                    continue
                # Complete basis from the unit-inventory recursion. Both original
                # LPs retain every action, period and row during optimization.
                model.setAttr('VBasis',vb)
                model.setAttr('CBasis',cb)
                model.Params.Method=0
                model.Params.Presolve=0
                model.Params.TimeLimit=max(.001,limit-(time.monotonic()-started))
                model.optimize()
                if model.Status!=GRB.OPTIMAL or abs(model.ObjVal-value[0])>2e-6:
                    raise RuntimeError('Uncertified '+('D1' if dual else 'P1')+' status '+str(model.Status)+' objective '+str(model.ObjVal))
                stats.append(dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                    raw_status=model.Status,native_runtime=model.Runtime,objective=model.ObjVal,iterations=model.IterCount))
            finally:
                model.dispose()
                del model,vb,cb
                gc.collect()
    if validate_only:
        return dict(instance_id=data['metadata']['instance_id'],status='VALIDATED',objective_value=None,variables={},
            runtime_seconds=0.,error=None,solver_metadata={'optimization_called':False,'primary':stats[0],'paired':stats[1]})
    return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=float(value[0]),error=None,
        runtime_seconds=sum(z['native_runtime'] for z in stats),solver_metadata={'primary':stats[0],'paired':stats[1]},
        variables={'encoding':'occupancy_and_affine_continuation_by_offer','masks':base64.b64encode(zlib.compress(optimal.tobytes())).decode()})


def main():
    parser = argparse.ArgumentParser(description='Complete normalized P1 and separate paired D1 solver')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as stream:compact=json.load(stream)
    if isinstance(compact.get('p'),dict):
        result=booking_lp(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as stream:json.dump(result,stream,separators=(',',':'))
        return 0
    md = {
        'raw_status': None,
        'primary_model': 'P1: equations (18), (19), (21)',
        'paired_model': 'D1: equations (16), (17), constructed separately',
        'source_scope': 'Adelman (2007), Section 4.1 affine approximation',
        'indexing': 'Periods and resources in names are one-based; pair_index is zero-based lexicographic (r,u)',
        'model_disclosures': [
            'The affine LP pair is not an exact solution of the underlying dynamic program.',
            'P1 masses are not generally an implementable randomized policy.',
            'Signed integer A is allowed algebraically; transition closure in the state box is not asserted.',
            'Gurobi uses floating-point coefficients and tolerances, not exact-arithmetic certification.'],
        'sol_count': None, 'constr_vio': None, 'bound_vio': None, 'int_vio': None}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': md, 'error': None}
    dual_md = {'raw_status': None, 'sol_count': None, 'constr_vio': None,
               'bound_vio': None, 'int_vio': None}
    dual_result = {'status': 'NOT_CONSTRUCTED', 'objective_value': None, 'variables': {},
                   'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': dual_md, 'error': None}
    md['paired_D1'] = dual_result
    env, budget = None, None
    owned = []
    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as handle:
            raw = json.load(handle, parse_float=Decimal, parse_constant=reject_constant,
                            object_pairs_hook=unique_object)
        instance_id = required(raw, 'metadata.instance_id')
        if not isinstance(instance_id, str):
            raise ValueError('metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be a finite positive number of seconds')
        budget = SolverBudget(args.time_limit, md)
        d = validate_instance(raw, Path(args.instance).stat().st_size, md)

        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB
        md['gurobi_version'] = list(gp.gurobi.version())
        env = gp.Env(empty=True)
        env.setParam('OutputFlag', 1)
        env.setParam('LogToConsole', 0)
        env.setParam('LogFile', '')
        env.start()
        primal, dual, theta, V = build_models(d, env, owned, md, dual_md, args.time_limit)
        for model, model_md in ((primal, md), (dual, dual_md)):
            model_md['raw_status'] = int(model.Status)
            model_md['coefficient_statistics'] = coefficient_statistics(model)
            model_md['parameters'] = parameter_snapshot(model)
            model_md['status_rechecks'] = []
        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
            dual_result.update({'status': 'VALIDATED', 'runtime_seconds': 0.0})
            md['optimization_called'] = False
        else:
            md['optimization_called'] = True
            primary_result = solve_model(primal, md, budget, first=True)
            for key in ('status', 'objective_value', 'runtime_seconds', 'mip_gap'):
                result[key] = primary_result[key]
            if md['sol_count'] is not None and md['sol_count'] > 0:
                result['variables'] = extract_primal(primal, d, md)
            dual_result = solve_model(dual, dual_md, budget)
            md['paired_D1'] = dual_result
            if dual_md['sol_count'] is not None and dual_md['sol_count'] > 0:
                dual_result['variables'] = extract_dual(dual, theta, V, d, dual_md)
            if result['objective_value'] is not None and dual_result['objective_value'] is not None:
                pvalue, dvalue = result['objective_value'], dual_result['objective_value']
                gap = dvalue - pvalue
                scale = max(1.0, abs(pvalue), abs(dvalue))
                md['primal_dual_comparison'] = {
                    'P1_objective': pvalue, 'D1_objective': dvalue,
                    'D1_minus_P1': gap, 'absolute_gap': abs(gap),
                    'scaled_absolute_gap': abs(gap) / scale,
                    'comparison_tolerance': CHECK_TOL,
                    'both_solver_statuses_optimal': result['status'] == 'OPTIMAL'
                                                   and dual_result['status'] == 'OPTIMAL',
                    'both_incumbents_pass_independent_checks':
                        md['independent_solution_checks']['within_reported_tolerance']
                        and dual_md['independent_solution_checks']['within_reported_tolerance'],
                    'gap_within_tolerance': abs(gap) / scale <= CHECK_TOL}
                comparison = md['primal_dual_comparison']
                if comparison['both_solver_statuses_optimal'] and not comparison['gap_within_tolerance']:
                    raise RuntimeError('OPTIMAL P1/D1 pair failed independent primal-dual gap check: ' + str(comparison))
            else:
                md['primal_dual_comparison'] = {
                    'available': False, 'reason': 'Both models did not return incumbents'}
        result['error'] = None
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = f'{type(exc).__name__}: {exc}'
        md['exception_traceback'] = traceback.format_exc()
        if owned:
            md['raw_status'] = safe_attr(owned[0], 'Status')
        if len(owned) > 1:
            dual_md['raw_status'] = safe_attr(owned[1], 'Status')
    finally:
        if budget is not None:
            budget.publish()
            result['runtime_seconds'] = budget.consumed
        for model in reversed(owned):
            try:
                model.dispose()
            except Exception as exc:
                md.setdefault('cleanup_errors', []).append(f'{type(exc).__name__}: {exc}')
        if env is not None:
            try:
                env.dispose()
            except Exception as exc:
                md.setdefault('cleanup_errors', []).append(f'{type(exc).__name__}: {exc}')
    output = Path(args.output)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open('w', encoding='utf-8') as handle:
        json.dump(json_safe(result), handle, ensure_ascii=False, allow_nan=False, indent=2)
        handle.write('\n')
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
