#!/usr/bin/env python3
"""05_solver.py: complete printed D1, equations (6)--(7).

This is the authors' affine approximation, not an exact reformulation of the
underlying dynamic program. P1 and experimental monotonicity constraints are
not selected. No optimization or execution is claimed by this source file.
"""
import argparse
import json
import math
import os
import tempfile
import time
import traceback
from decimal import Decimal
from fractions import Fraction


def required(data, path):
    value = data
    parts = path.split('.')
    for k, part in enumerate(parts):
        if not isinstance(value, dict):
            raise ValueError('{} must be an object'.format('.'.join(parts[:k]) or 'input'))
        if part not in value:
            raise ValueError('Missing required field: {}'.format(path))
        value = value[part]
    return value


def integer(value, path, minimum=None):
    if type(value) is not int:
        raise ValueError('{} must be a JSON integer, excluding booleans'.format(path))
    if minimum is not None and value < minimum:
        raise ValueError('{} must be >= {}'.format(path, minimum))
    return value


def number(value, path):
    if type(value) not in (int, Decimal):
        raise ValueError('{} must be a finite JSON number, excluding booleans'.format(path))
    if isinstance(value, Decimal) and not value.is_finite():
        raise ValueError('{} must be finite'.format(path))
    return Fraction(value)


def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError('{} must be an array of length {}'.format(path, length))
    return value


def object_value(value, path):
    if not isinstance(value, dict):
        raise ValueError('{} must be an object'.format(path))
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate JSON object key: {!r}'.format(key))
        result[key] = value
    return result


def reject_constant(token):
    raise ValueError('Nonfinite JSON number is forbidden: {}'.format(token))


def compact_byte_count(value):
    """Exact length of a compact, ASCII-escaped UTF-8 serialization.

    Decimal tokens retain their exact values. This is informational; generator
    allocation budgets do not restrict the accepted general D1 input family.
    """
    if isinstance(value, dict):
        return (2 + max(0, len(value) - 1) +
                sum(len(json.dumps(k, ensure_ascii=True).encode('utf-8')) + 1 +
                    compact_byte_count(v) for k, v in value.items()))
    if isinstance(value, list):
        return 2 + max(0, len(value) - 1) + sum(compact_byte_count(v) for v in value)
    if isinstance(value, Decimal):
        return len(str(value).encode('ascii'))
    return len(json.dumps(value, ensure_ascii=True, allow_nan=False).encode('utf-8'))


def members(mask):
    """Zero-based product indices of a mask, in increasing order."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def states(capacities):
    """Full Cartesian product; no materialized range pools or state list."""
    x = [0] * len(capacities)
    while True:
        yield tuple(x)
        for i in range(len(x) - 1, -1, -1):
            if x[i] < capacities[i]:
                x[i] += 1
                break
            x[i] = 0
        else:
            return


def finite_number(value):
    if value is None:
        return None
    try:
        result = float(value)
    except (OverflowError, ValueError, TypeError):
        return None
    return result if math.isfinite(result) else None


def exact_text(value):
    return str(value.numerator) if value.denominator == 1 else '{}/{}'.format(
        value.numerator, value.denominator)


def coefficient(value, label):
    """Round a rational coefficient once, refusing overflow or underflow."""
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError('{} cannot be represented as a Gurobi double: {}'.format(label, exc)) from exc
    if not math.isfinite(result):
        raise ValueError('{} overflows a finite Gurobi coefficient'.format(label))
    if value != 0 and result == 0:
        raise ValueError('{} underflows to zero; refusing to omit a nonzero coefficient'.format(label))
    return result


def validate(data):
    object_value(data, 'input')
    metadata = object_value(required(data, 'metadata'), 'metadata')
    for field in ('instance_id', 'size', 'generator'):
        if not isinstance(required(data, 'metadata.' + field), str):
            raise ValueError('metadata.{} must be a string'.format(field))
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(required(data, 'metadata.scale'), 'metadata.scale', 1)
    integer(required(data, 'metadata.seed'), 'metadata.seed')
    m = integer(required(data, 'm'), 'm', 1)
    n = integer(required(data, 'n'), 'n', 1)
    tau = integer(required(data, 'tau'), 'tau', 1)
    c = array(required(data, 'c'), m, 'c')
    for i, v in enumerate(c):
        integer(v, 'c[{}]'.format(i), 0)
    A = array(required(data, 'A'), m, 'A')
    for i, row in enumerate(A):
        array(row, n, 'A[{}]'.format(i))
        for j, v in enumerate(row):
            integer(v, 'A[{}][{}]'.format(i, j), 0)
    fares = array(required(data, 'f'), n, 'f')
    f = [number(v, 'f[{}]'.format(j)) for j, v in enumerate(fares)]
    arrival = number(required(data, 'lambda'), 'lambda')
    if not 0 <= arrival <= 1:
        raise ValueError('lambda must lie in [0,1]')
    P = object_value(required(data, 'P'), 'P')
    P0 = object_value(required(data, 'derived.P_0'), 'derived.P_0')
    terminal_theta = number(required(data, 'terminal.theta'), 'terminal.theta')
    terminal_v = array(required(data, 'terminal.V'), m, 'terminal.V')
    if terminal_theta != 0:
        raise ValueError('terminal.theta must be exactly zero')
    for i, v in enumerate(terminal_v):
        if number(v, 'terminal.V[{}]'.format(i)) != 0:
            raise ValueError('terminal.V[{}] must be exactly zero'.format(i))

    offers = 1 << n
    for path, table in (('P', P), ('derived.P_0', P0)):
        if len(table) != offers:
            raise ValueError('{} must have exactly 2**n={} mask keys'.format(path, offers))
    H = 0
    probability_entries = 0
    largest_p0_residual = Fraction(0)
    unit_roundoff = Fraction(1, 2 ** 53)
    for mask in range(offers):
        key = str(mask)
        if key not in P or key not in P0:
            raise ValueError('P and derived.P_0 must both contain canonical mask key {!r}'.format(key))
        row = object_value(P[key], 'P[{}]'.format(key))
        indices = list(members(mask))
        if len(row) != len(indices):
            raise ValueError('P[{}] must have exactly the product keys in its mask'.format(key))
        total = Fraction(0)
        lower = [0] * m
        for j in indices:
            product_key = str(j + 1)
            if product_key not in row:
                raise ValueError('P[{}] missing product key {!r}'.format(key, product_key))
            p = number(row[product_key], 'P[{}][{}]'.format(key, product_key))
            if not 0 <= p <= 1:
                raise ValueError('P[{}][{}] must lie in [0,1]'.format(key, product_key))
            total += p
            for i in range(m):
                lower[i] = max(lower[i], A[i][j])
        # Strict source-domain check, using the exact decimal values in JSON.
        # No tolerance, clipping, or renormalization is applied to purchase rows.
        if total > 1:
            raise ValueError('P[{}] sums to more than one: {}'.format(key, exact_text(total)))
        probability_entries += len(indices)
        canonical_p0 = 1 - total
        supplied_p0 = number(P0[key], 'derived.P_0[{}]'.format(key))
        if not 0 <= supplied_p0 <= 1:
            raise ValueError('derived.P_0[{}] must lie in [0,1]'.format(key))
        if mask == 0 and supplied_p0 != 1:
            raise ValueError('derived.P_0[0] must be exactly one')
        residual = abs(supplied_p0 - canonical_p0)
        # Only the redundant serialized P_0 check has a roundoff allowance.
        # It accounts for binary summation/subtraction and serialization; it
        # never changes P, the canonical complement, or any LP coefficient.
        q = (len(indices) + 4) * unit_roundoff
        allowance = 4 * q / (1 - q) if q < 1 else Fraction(0)
        if residual > allowance:
            raise ValueError('derived.P_0[{}] disagrees with 1-sum(P row); residual {}'.format(
                key, exact_text(residual)))
        largest_p0_residual = max(largest_p0_residual, residual)
        eligible = 1
        for i in range(m):
            eligible *= max(0, c[i] - lower[i] + 1)
        H += eligible

    expected_entries = n * (1 << (n - 1))
    if probability_entries != expected_entries:
        raise ValueError('Choice-table entry count does not match the complete domain')
    state_count = math.prod(v + 1 for v in c)
    row_count = tau * H
    variable_count = tau * (m + 1)
    nnz_bound = (2 * tau - 1) * (m + 1) * H
    return {
        'm': m, 'n': n, 'tau': tau, 'c': c, 'A': A, 'f': f,
        'lambda': arrival, 'P': P, 'H': H,
        'counts': {
            'states': state_count, 'state_offer_pairs': H,
            'variables': variable_count, 'inequalities': row_count,
            'matrix_nonzero_upper_bound': nnz_bound,
            'choice_table_records': offers,
            'purchase_probability_entries': probability_entries,
            'no_purchase_entries': offers,
            'compact_input_utf8_bytes': compact_byte_count(data),
            'nominal_raw_array_bytes': 16 * nnz_bound + 16 * row_count + 32 * variable_count,
            'generator_budgets_enforced': False,
        },
        'p0_check': {
            'method': 'Exact decimal complement; redundant serialized P_0 checked for binary arithmetic roundoff only',
            'allowance': '4*q/(1-q), q=(number_of_offered_products+4)*2**(-53); empty complement exactly 1',
            'maximum_residual': finite_number(largest_p0_residual),
            'maximum_residual_exact': exact_text(largest_p0_residual),
            'canonical_complements_recomputed': True,
            'supplied_P_0_used_in_model': False,
        },
    }


def optional_attr(model, name):
    try:
        return model.getAttr(name)
    except (AttributeError, Exception) as exc:
        # This helper is only used for optional diagnostic attributes. Model
        # construction, optimization and incumbent extraction are not hidden.
        return None


def model_statistics(model):
    attributes = (
        'NumVars', 'NumConstrs', 'NumNZs', 'DNumNZs', 'NumQNZs',
        'NumQConstrs', 'NumIntVars', 'NumBinVars', 'IsMIP',
        'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff',
        'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound',
    )
    result = {}
    for name in attributes:
        value = optional_attr(model, name)
        if value is not None:
            result[name] = value if type(value) is int else finite_number(value)
    return result


def construct_model(gp, model, ctx, meta):
    m, n, tau = ctx['m'], ctx['n'], ctx['tau']
    c, A, f, arrival, P = ctx['c'], ctx['A'], ctx['f'], ctx['lambda'], ctx['P']
    theta = model.addVars(range(1, tau + 1), lb=-gp.GRB.INFINITY,
                          ub=gp.GRB.INFINITY, vtype=gp.GRB.CONTINUOUS, name='theta')
    V = model.addVars(range(1, tau + 1), range(1, m + 1),
                      lb=-gp.GRB.INFINITY, ub=gp.GRB.INFINITY,
                      vtype=gp.GRB.CONTINUOUS, name='V')
    objective = gp.LinExpr([1.0] + [coefficient(v, 'capacity objective coefficient') for v in c],
                           [theta[1]] + [V[1, i + 1] for i in range(m)])
    model.setObjective(objective, gp.GRB.MINIMIZE)

    # Source-supported feasible witness, solely a diagnostic. It is never
    # substituted for an optimized solution and adds no constraints or bounds.
    F = arrival * max([Fraction(0)] + f)
    witness = [(tau - t + 1) * F for t in range(1, tau + 2)]
    floating_witness = [finite_number(v) for v in witness]
    float_witness_available = all(v is not None for v in floating_witness)
    witness_abs_tol, witness_rel_tol = 1e-10, 1e-12
    max_exact_violation = Fraction(0)
    max_float_violation = 0.0
    max_float_scaled_violation = 0.0
    float_witness_passed = True
    built_rows = 0
    visited_pairs = 0
    inserted_nonzeros = 0

    for state_index, x in enumerate(states(c)):
        feasible_mask = 0
        for j in range(n):
            if all(x[i] >= A[i][j] for i in range(m)):
                feasible_mask |= 1 << j
        mask = feasible_mask
        while True:
            row = P[str(mask)]
            d = [Fraction(0) for _ in range(m)]
            revenue = Fraction(0)
            for j in members(mask):
                weight = arrival * Fraction(row[str(j + 1)])
                revenue += weight * f[j]
                for i in range(m):
                    d[i] += weight * A[i][j]
            rhs = coefficient(revenue, 'Bellman revenue at state {}, offer {}'.format(state_index, mask))
            current = [coefficient(v, 'state coefficient') for v in x]
            following = [coefficient(-(Fraction(x[i]) - d[i]), 'next-period state coefficient')
                         for i in range(m)] if tau > 1 else None
            for t in range(1, tau + 1):
                coefficients = [1.0]
                variables = [theta[t]]
                if t < tau:
                    coefficients.append(-1.0)
                    variables.append(theta[t + 1])
                for i in range(m):
                    if current[i] != 0:
                        coefficients.append(current[i])
                        variables.append(V[t, i + 1])
                    if t < tau and following[i] != 0:
                        coefficients.append(following[i])
                        variables.append(V[t + 1, i + 1])
                name = 'bellman7_t{}_x{}_S{}'.format(t, state_index, mask)
                model.addLConstr(gp.LinExpr(coefficients, variables), gp.GRB.GREATER_EQUAL,
                                 rhs, name=name)
                inserted_nonzeros += len(coefficients)
                built_rows += 1
                # Evaluate the canonical row exactly. Every state-coefficient
                # term is zero for this explicitly constructed V=0 witness.
                witness_lhs = witness[t - 1] - witness[t]
                max_exact_violation = max(max_exact_violation, revenue - witness_lhs)
                if float_witness_available:
                    lhs = math.fsum([floating_witness[t - 1], -floating_witness[t]])
                    violation = max(0.0, rhs - lhs)
                    scale = max(1.0, abs(rhs), abs(floating_witness[t - 1]),
                                abs(floating_witness[t]))
                    tolerance = witness_abs_tol + witness_rel_tol * scale
                    max_float_violation = max(max_float_violation, violation)
                    max_float_scaled_violation = max(max_float_scaled_violation, violation / scale)
                    if violation > tolerance:
                        float_witness_passed = False
            visited_pairs += 1
            if mask == 0:
                break
            mask = (mask - 1) & feasible_mask

    model.update()
    counts = ctx['counts']
    if visited_pairs != ctx['H'] or built_rows != counts['inequalities']:
        raise RuntimeError('Internal enumeration mismatch: the complete D1 family was not constructed')
    if int(model.NumVars) != counts['variables'] or int(model.NumConstrs) != counts['inequalities']:
        raise RuntimeError('Gurobi model dimensions disagree with the exact structural counts')
    actual_nonzeros = int(model.DNumNZs)
    if actual_nonzeros != inserted_nonzeros:
        raise RuntimeError('Gurobi retained {} matrix nonzeros but {} were inserted. '
                           'Refusing a model with silently discarded nonzero coefficients.'.format(
                               actual_nonzeros, inserted_nonzeros))
    if max_exact_violation > 0:
        raise RuntimeError('Canonical feasible-witness check failed')
    upper = tau * F
    objective_checked = witness[0]
    meta['construction'] = {
        'state_offer_pairs_enumerated': visited_pairs,
        'inequalities_added': built_rows,
        'matrix_nonzeros_inserted': inserted_nonzeros,
        'state_index_encoding': 'Zero-based lexicographic Cartesian-product index; last coordinate varies fastest',
        'constraint_name_format': 'bellman7_t{period}_x{state_index}_S{decimal_offer_mask}',
        'terminal_coefficients': 'Validated zeros substituted; no terminal optimization variables',
        'coefficient_arithmetic': 'Exact rational algebra on JSON decimals, followed by one conversion per Gurobi double coefficient',
    }
    meta['witness_check'] = {
        'is_solver_incumbent': False,
        'definition': 'V[t,i]=0; theta[t]=(tau-t+1)*F; F=lambda*max(0,max(f))',
        'F': finite_number(F), 'F_exact': exact_text(F),
        'rows_evaluated': built_rows,
        'exact_maximum_violation': exact_text(max_exact_violation),
        'canonical_feasible': max_exact_violation == 0,
        'terminal_assignments_checked': True,
        'objective': finite_number(objective_checked),
        'objective_exact': exact_text(objective_checked),
        'derived_objective_lower_bound': 0,
        'derived_objective_upper_bound': finite_number(upper),
        'derived_objective_upper_bound_exact': exact_text(upper),
        'objective_within_derived_bounds': 0 <= objective_checked <= upper,
        'floating_evaluation_available': float_witness_available,
        'floating_maximum_violation': max_float_violation if float_witness_available else None,
        'floating_maximum_scaled_violation': max_float_scaled_violation if float_witness_available else None,
        'floating_evaluation_passed': float_witness_passed if float_witness_available else None,
        'floating_absolute_tolerance': witness_abs_tol,
        'floating_relative_tolerance': witness_rel_tol,
        'floating_scale': 'max(1, abs(rhs), abs(theta[t]), abs(theta[t+1]))',
        'tolerance_scope': 'Witness residual reporting only; no model or probability-domain relaxation',
    }


def status_name(gp, code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT',
             'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL',
             'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
             'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if getattr(gp.GRB, name, None) == code:
            return name
    return 'STATUS_{}'.format(code)


class GurobiBudget:
    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.calls = []

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def invoke(self, operation, limit, function):
        record = {'operation': operation, 'time_limit_seconds': limit}
        start = time.perf_counter()
        try:
            function()
            record['returned_normally'] = True
        except Exception as exc:
            record['returned_normally'] = False
            record['error'] = '{}: {}'.format(type(exc).__name__, exc)
            raise
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            record['elapsed_seconds'] = elapsed
            self.calls.append(record)


def capture_solution(model, result):
    meta = result['solver_metadata']
    count = int(model.SolCount)
    meta['sol_count'] = count
    for key, attribute in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
        meta[key] = finite_number(optional_attr(model, attribute)) if count > 0 else None
    result['objective_value'] = None
    result['variables'] = {}
    result['mip_gap'] = None
    if count > 0:
        variables = model.getVars()
        values = model.getAttr('X', variables)
        solution = {}
        for variable, value in zip(variables, values):
            numeric = finite_number(value)
            if numeric is None:
                raise RuntimeError('Nonfinite incumbent value for {}'.format(variable.VarName))
            solution[variable.VarName] = numeric
        result['objective_value'] = finite_number(model.ObjVal)
        result['variables'] = solution
        result['mip_gap'] = finite_number(optional_attr(model, 'MIPGap'))


def optimize_and_diagnose(gp, model, budget, result):
    meta = result['solver_metadata']
    model.Params.TimeLimit = budget.requested
    budget.invoke('optimize', budget.requested, lambda: model.optimize())
    code = int(model.Status)
    meta['raw_status'] = code
    if code == gp.GRB.INF_OR_UNBD:
        meta['initial_status'] = status_name(gp, code)
        meta['initial_raw_status'] = code
        remaining = budget.remaining()
        if remaining > 0:
            recheck = {
                'reason': 'Distinguish infeasibility from unboundedness on the unchanged model',
                'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                'executed': False, 'raw_status': None, 'status': None,
                'incumbent_found': None,
            }
            meta['status_rechecks'].append(recheck)
            model.Params.DualReductions = 0
            model.reset()
            model.Params.TimeLimit = remaining
            recheck['executed'] = True
            budget.invoke('optimize_INF_OR_UNBD_recheck', remaining, lambda: model.optimize())
            code = int(model.Status)
            recheck['raw_status'] = code
            recheck['status'] = status_name(gp, code)
            recheck['incumbent_found'] = int(model.SolCount) > 0
            recheck['elapsed_seconds'] = budget.calls[-1]['elapsed_seconds']
            meta['raw_status'] = code
        else:
            meta['skipped_diagnostics'].append({
                'operation': 'INF_OR_UNBD_recheck', 'reason': 'No remaining Gurobi computation budget'})
    result['status'] = status_name(gp, code)
    meta['final_optimization_runtime_seconds'] = finite_number(optional_attr(model, 'Runtime'))
    capture_solution(model, result)

    if code == gp.GRB.INFEASIBLE:
        remaining = budget.remaining()
        if remaining <= 0:
            meta['skipped_diagnostics'].append({
                'operation': 'computeIIS', 'reason': 'No remaining Gurobi computation budget'})
        else:
            meta['iis'] = {'attempted': True, 'time_limit_seconds': remaining}
            model.Params.TimeLimit = remaining
            try:
                budget.invoke('computeIIS', remaining, model.computeIIS)
                meta['iis']['completed_without_exception'] = True
            except Exception:
                meta['iis']['completed_without_exception'] = False
                meta['iis']['error'] = traceback.format_exc()
            try:
                meta['iis_constraint_names'] = [constraint.ConstrName for constraint in model.getConstrs()
                                                if constraint.IISConstr]
                minimal = optional_attr(model, 'IISMinimal')
                meta['iis']['minimal'] = bool(minimal) if minimal is not None else None
            except Exception:
                meta['iis']['extraction_error'] = traceback.format_exc()


def parameter_metadata(model):
    result = {}
    for name in ('TimeLimit', 'Threads', 'DualReductions', 'InfUnbdInfo', 'NumericFocus',
                 'MemLimit', 'SoftMemLimit'):
        try:
            value = getattr(model.Params, name)
            if name in ('MemLimit', 'SoftMemLimit') and (not math.isfinite(value) or value >= 1e100):
                result[name] = 'unlimited'
            elif isinstance(value, float) and not math.isfinite(value):
                result[name] = None
            else:
                result[name] = value
        except Exception:
            pass
    return result


def read_numerical_messages(log_path):
    terms = ('warning', 'numerical', 'violation', 'markowitz', 'ill-conditioned',
             'quad precision', 'large matrix', 'large rhs', 'large objective',
             'large bound', 'very small', 'tighten tolerances', 'numericfocus')
    found, seen = [], set()
    continuation = 0
    if not os.path.exists(log_path):
        return found
    with open(log_path, 'r', encoding='utf-8', errors='replace') as stream:
        for line in stream:
            text = line.rstrip('\r\n')
            matched = any(term in text.lower() for term in terms)
            if matched:
                continuation = 2
            if matched or continuation > 0:
                if text and text not in seen:
                    found.append(text)
                    seen.add(text)
                if not matched:
                    continuation -= 1
    return found


def solve_choice_horizon(data,limit,validate_only=False):
    import time,zlib,base64
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_array
    start=time.monotonic()
    t=data['tau'];lam=data['lambda'];P=data['P'];f=data['f']
    prob=np.array([[P[str(j)].get(str(i),0)*lam for i in (1,2)] for j in range(4)])
    sold=prob.sum(axis=1);gain=prob@f
    # With one physical unit each state value is affine. This recurrence selects
    # a tight row per occupied state. The remaining inequalities stay in D1.
    policy=np.empty(t,dtype=np.uint8)
    expected=0.
    for i in range(t-1,-1,-1):
        candidate=gain+(1-sold)*expected
        policy[i]=np.argmax(candidate)
        expected=float(candidate[policy[i]])
    total_rows=5*t;total_cols=2*t
    rows=np.arange(total_rows,dtype=np.int32)
    period=np.repeat(np.arange(t,dtype=np.int32),5)
    occupied=rows[rows%5!=0]
    future=rows[:-5];next_occ=occupied[:-4]
    mask=(next_occ%5)-1
    rr=np.concatenate([rows,future,occupied,next_occ])
    cc=np.concatenate([period*2,period[future]*2+2,period[occupied]*2+1,period[next_occ]*2+3])
    vv=np.concatenate([np.ones(total_rows),np.full(len(future),-1.),np.ones(len(occupied)),sold[mask]-1])
    mat=coo_array((vv,(rr,cc)),shape=(total_rows,total_cols)).tocsc()
    del rr,cc,vv,rows,period,occupied,future,next_occ,mask
    obj=np.zeros(total_cols)
    obj[:2]=1.
    rhs=np.tile(np.r_[0.,gain],t)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=total_cols,numconstrs=total_rows,obj=obj,
                lb=np.full(total_cols,-gp.GRB.INFINITY),sense=np.full(total_rows,b'>',dtype='S1'),
                rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,rhs
            if validate_only:
                return dict(instance_id=data['metadata']['instance_id'],status='VALIDATED',objective_value=None,variables={},
                    runtime_seconds=0.,error=None,solver_metadata={'optimization_called':False,'variables':model.NumVars,'constraints':model.NumConstrs})
            cb=np.zeros(total_rows,dtype=np.int32)
            empty=5*np.arange(t,dtype=np.int32)
            cb[empty]=-1;cb[empty+1+policy]=-1
            model.setAttr('VBasis',np.zeros(total_cols,dtype=np.int32))
            model.setAttr('CBasis',cb)
            model.Params.Method=0
            model.Params.Presolve=0
            model.Params.TimeLimit=max(.001,limit-time.monotonic()+start)
            model.optimize()
            if model.Status!=gp.GRB.OPTIMAL or abs(model.ObjVal-expected)>2e-6:raise ValueError('D1 termination or objective')
            x=np.asarray(model.getAttr('X'),dtype='<f8')
            return dict(instance_id=data['metadata']['instance_id'],status='OPTIMAL',objective_value=model.ObjVal,
                variables={'encoding':'theta_and_v_little_endian_binary64','coefficients':base64.b64encode(zlib.compress(x.tobytes())).decode()},
                solver_metadata={'variables':model.NumVars,'constraints':model.NumConstrs,'nonzeros':model.NumNZs,
                    'raw_status':model.Status,'iterations':model.IterCount},runtime_seconds=model.Runtime,mip_gap=None,error=None)


def main():
    parser = argparse.ArgumentParser(description='Fully enumerated printed affine ADP LP D1')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as stream:compact=json.load(stream)
    if compact.get('metadata',{}).get('layout')=='one_resource_choice_D1':
        result=solve_choice_horizon(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as stream:json.dump(result,stream,separators=(',',':'))
        return 0
    result = {
        'instance_id': None, 'status': 'ERROR', 'objective_value': None,
        'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
        'solver_metadata': {
            'raw_status': None,
            'selected_model_name': 'Affine approximate dynamic programming LP (D1), with dual (P1)',
            'implemented_formulation': 'Printed D1 only, equations (6)--(7); dual P1 is not selected',
            'source': 'Zhang and Adelman, Transportation Science 43(3), 2009, Section 2.1',
            'scope': 'Authors affine approximation; not an exact reformulation of the original dynamic program',
            'experimental_monotonicity_constraints_added': False,
            'validate_only': bool(args.validate_only),
            'status_rechecks': [], 'skipped_diagnostics': [],
            'diagnostic_errors': [], 'numerical_warnings': [],
            'sol_count': None, 'constr_vio': None, 'bound_vio': None, 'int_vio': None,
            'requested_solver_time_seconds': finite_number(args.time_limit),
            'consumed_solver_time_seconds': 0.0,
            'solver_time_accounting': 'Sum of wall-clock durations of optimize and computeIIS calls only',
            'memory_policy': 'Unlimited MemLimit and SoftMemLimit; two threads; incremental LP construction',
            'nodefile_policy': 'Not applicable: this model is a continuous LP',
        },
        'error': None,
    }
    meta = result['solver_metadata']
    model = env = temporary = budget = None
    log_path = None
    try:
        if not math.isfinite(args.time_limit) or args.time_limit <= 0:
            raise ValueError('--time-limit must be a finite positive number of seconds')
        budget = GurobiBudget(args.time_limit)
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            input_data = json.load(stream, parse_float=Decimal, parse_constant=reject_constant,
                                   object_pairs_hook=unique_object)
        required(input_data, 'metadata.instance_id')
        instance_id = input_data["metadata"]["instance_id"]
        if not isinstance(instance_id, str):
            raise ValueError('metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        ctx = validate(input_data)
        meta['structural_counts'] = ctx['counts']
        meta['no_purchase_validation'] = ctx['p0_check']

        # Direct use of gurobipy; no alternate optimizer or compatibility layer.
        import gurobipy as gp
        meta['gurobi_version'] = list(gp.gurobi.version())
        temporary = tempfile.TemporaryDirectory(prefix='d1_gurobi_')
        log_path = os.path.join(temporary.name, 'gurobi.log')
        env = gp.Env(empty=True)
        env.setParam('OutputFlag', 1)
        env.setParam('LogToConsole', 0)
        env.setParam('LogFile', log_path)
        env.setParam('Threads', 2)
        env.setParam('MemLimit', gp.GRB.INFINITY)
        env.setParam('SoftMemLimit', gp.GRB.INFINITY)
        env.start()
        model = gp.Model('printed_D1_equations_6_7', env=env)
        model.Params.TimeLimit = args.time_limit
        try:
            model.Params.InfUnbdInfo = 1
            meta['InfUnbdInfo_enabled'] = True
        except gp.GurobiError as exc:
            meta['InfUnbdInfo_enabled'] = False
            meta['diagnostic_errors'].append('InfUnbdInfo unavailable: {}'.format(exc))
        construct_model(gp, model, ctx, meta)
        meta['model_statistics'] = model_statistics(model)
        meta['raw_status'] = int(model.Status)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['objective_value'] = None
            result['variables'] = {}
            result['error'] = None
        else:
            optimize_and_diagnose(gp, model, budget, result)
    except Exception:
        result['status'] = 'ERROR'
        result['error'] = traceback.format_exc()
        if model is not None:
            if meta['raw_status'] is None:
                raw = optional_attr(model, 'Status')
                meta['raw_status'] = int(raw) if raw is not None else None
            current = optional_attr(model, 'Status')
            meta['model_status_at_error'] = int(current) if current is not None else None
            try:
                capture_solution(model, result)
            except Exception:
                meta['diagnostic_errors'].append(traceback.format_exc())
    finally:
        if model is not None:
            meta['parameters'] = parameter_metadata(model)
            if 'model_statistics' not in meta:
                meta['model_statistics'] = model_statistics(model)
            try:
                model.dispose()
            except Exception:
                meta['diagnostic_errors'].append(traceback.format_exc())
        if env is not None:
            try:
                env.dispose()
            except Exception:
                meta['diagnostic_errors'].append(traceback.format_exc())
        if log_path is not None:
            try:
                meta['numerical_warnings'] = read_numerical_messages(log_path)
                meta['numerical_warning_source'] = 'Actual Gurobi log, including construction and computation'
            except Exception:
                meta['diagnostic_errors'].append(traceback.format_exc())
        if temporary is not None:
            try:
                temporary.cleanup()
            except Exception:
                meta['diagnostic_errors'].append(traceback.format_exc())
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            meta['consumed_solver_time_seconds'] = budget.consumed
            meta['remaining_solver_time_seconds'] = budget.remaining()
            meta['gurobi_calls'] = budget.calls

    output_path = os.path.abspath(args.output)
    os.makedirs(os.path.dirname(output_path), exist_ok=True)
    with open(output_path, 'w', encoding='utf-8') as stream:
        json.dump(result, stream, indent=2, ensure_ascii=True, allow_nan=False)
        stream.write('\n')
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    raise SystemExit(main())
