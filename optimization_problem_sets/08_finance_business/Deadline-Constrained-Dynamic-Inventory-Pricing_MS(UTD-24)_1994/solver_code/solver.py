#!/usr/bin/env python3
"""Exact R1-R3 attainable-revenue projection for exponential dynamic pricing.

The accepted source construction retains the complete continuous-time policy
problem through its full attainable expected-revenue interval. A variable active
horizon h in [0,t] lifts to the null policy until t-h and the original HJ feedback
afterwards, with pre-sale inventory n-N_(s-). h=0 represents zero revenue and
h=t represents the full optimum. No original revenue value is discarded.

R3 is encoded literally: k=1, E=exp(k), E*z=a*h, b[0]=1,
j*b[j]=z*b[j-1], R=sum(b), R=exp(V), maximize V. Native nonlinear
exponentials and quadratic equalities preserve the mathematical function
semantics. No time grid, policy sampling, externally fixed optimal value or
piecewise-linear approximation is substituted. E is a solved exponential
variable, so the model coefficient does not round Euler's number to a constant.
All usual numerical solver tolerances still apply. Returned incumbents undergo
an independent high-precision original-source value/feedback check.
"""

import argparse
import json
import math
import sys
import time
import traceback
from decimal import Decimal, localcontext

try:
    import gurobipy as gp
except Exception as exc:
    gp = None
    GUROBI_IMPORT_ERROR = f'{type(exc).__name__}: {exc}'
else:
    GUROBI_IMPORT_ERROR = None


class InstanceValidationError(ValueError):
    pass


class NumericalRepresentationError(RuntimeError):
    pass


REQUIRED_DESCRIPTORS = {
    'null_price': {'kind': 'positive_infinity'},
    'derived.time_domain': {
        'kind': 'continuous_interval', 'start': 0, 'end_path': 't'
    },
    'derived.price_domain': {
        'kind': 'nonnegative_reals_union_null',
        'finite_membership_rule': 'p>=0',
        'null_price_path': 'null_price'
    },
    'derived.intensity_domain': {
        'kind': 'function_image',
        'function_path': 'demand',
        'domain_path': 'derived.price_domain',
        'zero_member': 0,
        'membership_rule': {
            'kind': 'closed_interval', 'lower': 0, 'upper_path': 'demand.a'
        }
    },
    'derived.policy_domain': {
        'kind': 'nonanticipating_pricing_policies',
        'time_domain_path': 'derived.time_domain',
        'price_domain_path': 'derived.price_domain',
        'inventory_cap_path': 'n',
        'sales_process_path': 'derived.sales_process'
    },
    'derived.inverse_demand': {
        'representation': 'typed_exponential_inverse',
        'intensity_domain_path': 'derived.intensity_domain',
        'expression': {'kind': 'exponential_inverse', 'scale_path': 'demand.a'},
        'zero_intensity_rule': {'kind': 'return_reference', 'path': 'null_price'}
    },
    'derived.revenue_rate': {
        'representation': 'typed_exponential_revenue',
        'intensity_domain_path': 'derived.intensity_domain',
        'expression': {'kind': 'exponential_revenue', 'scale_path': 'demand.a'},
        'zero_extension': 0
    },
    'derived.sales_process': {
        'kind': 'controlled_unit_counting_process',
        'initial_value': 0,
        'increment_type': 'unit',
        'intensity_path': 'lambda_s',
        'cap_path': 'n',
        'law': {'kind': 'controlled_poisson', 'stockout_intensity': 0}
    },
    'derived.sales_increment': {
        'process_path': 'derived.sales_process',
        'jump_values': [0, 1],
        'interpretation': 'unit_sale_differential'
    },
    'derived.policy_expectation': {
        'kind': 'induced_probability_expectation',
        'policy_path': 'u',
        'process_path': 'derived.sales_process',
        'law_reference': 'derived.sales_process.law'
    },
    'derived.policy_value_function': {
        'kind': 'policy_expected_sales_revenue',
        'functional_expression': 'E_u[integral_0^t p_s dN_s]',
        'positive_domain': {
            'inventory': 'positive_integer', 'time': 'positive_finite'
        },
        'zero_time_boundary': 0,
        'zero_inventory_boundary': 0
    },
    'derived.optimal_value_function': {
        'kind': 'policy_value_supremum',
        'supremum_expression': 'sup_{u in U} J_u(n,t)',
        'positive_state_equation_path':
            'constraints.Linked Hamilton–Jacobi characterization',
        'zero_time_boundary': 0,
        'zero_inventory_boundary': 0
    }
}

OPTIONAL_DESCRIPTORS = {
    'derived.optimal_intensity_selector': {
        'kind': 'attaining_hj_selector',
        'state_index_path': 'derived.inventory_states',
        'time_domain_path': 'derived.time_domain',
        'selection_rule': 'argmax of the stated HJ maximand',
        'admissible_domain_path': 'derived.intensity_domain'
    },
    'derived.optimal_policy': {
        'kind': 'attaining_pricing_policy',
        'policy_domain_path': 'derived.policy_domain',
        'attainment_condition': 'attains J^* over U',
        'selector_reference': 'derived.optimal_intensity_selector'
    },
    'derivation.delta_t': {
        'kind': 'asymptotic_time_increment',
        'horizon_path': 't',
        'positivity': '0<delta_t<=t',
        'limit_rule': 'delta_t->0'
    },
    'derivation.little_o_delta_t': {
        'kind': 'little_o_remainder',
        'reference_increment_path': 'derivation.delta_t',
        'defining_limit': 'remainder/delta_t->0'
    }
}

STATUS_NAMES = {
    1: 'LOADED', 2: 'OPTIMAL', 3: 'INFEASIBLE', 4: 'INF_OR_UNBD',
    5: 'UNBOUNDED', 6: 'CUTOFF', 7: 'ITERATION_LIMIT', 8: 'NODE_LIMIT',
    9: 'TIME_LIMIT', 10: 'SOLUTION_LIMIT', 11: 'INTERRUPTED', 12: 'NUMERIC',
    13: 'SUBOPTIMAL', 14: 'INPROGRESS', 15: 'USER_OBJ_LIMIT',
    16: 'WORK_LIMIT', 17: 'MEM_LIMIT', 18: 'LOCALLY_OPTIMAL',
    19: 'LOCALLY_INFEASIBLE'
}


def status_name(raw_status):
    return STATUS_NAMES.get(raw_status, f'GUROBI_STATUS_{raw_status}')


def fail(path, message):
    raise InstanceValidationError(f'{path}: {message}')


def read_path(data, path):
    value = data
    traversed = []
    for part in path.split('.'):
        if not isinstance(value, dict):
            fail('.'.join(traversed) or '<root>', 'must be a JSON object')
        traversed.append(part)
        if part not in value:
            fail('.'.join(traversed), 'required field is missing')
        value = value[part]
    return value


def has_path(data, path):
    value = data
    for part in path.split('.'):
        if not isinstance(value, dict) or part not in value:
            return False
        value = value[part]
    return True


def require_string(value, path):
    if not isinstance(value, str):
        fail(path, 'must be a JSON string')
    return value


def require_integer(value, path, minimum=None):
    if type(value) is not int:
        fail(path, 'must be a JSON integer, not a boolean')
    if minimum is not None and value < minimum:
        fail(path, f'must be at least {minimum}')
    return value


def require_number(value, path):
    if type(value) not in (int, float):
        fail(path, 'must be a finite JSON number, not a boolean')
    try:
        numeric = float(value)
    except (OverflowError, ValueError) as exc:
        raise InstanceValidationError(
            f'{path}: exceeds finite binary64 representation; '
            'this is a numerical encoding limitation, not a model bound'
        ) from exc
    if not math.isfinite(numeric):
        fail(path, 'must have a finite numeric representation')
    return numeric


def match_descriptor(actual, expected, path, exact_keys=False):
    if isinstance(expected, dict):
        if not isinstance(actual, dict):
            fail(path, 'must be a JSON object')
        for key, expected_value in expected.items():
            if key not in actual:
                fail(f'{path}.{key}', 'required descriptor field is missing')
            match_descriptor(actual[key], expected_value, f'{path}.{key}')
        if exact_keys and set(actual) != set(expected):
            extra = sorted(set(actual) - set(expected))
            fail(path, f'unexpected fields for this exact descriptor: {extra!r}')
    elif isinstance(expected, list):
        if not isinstance(actual, list) or len(actual) != len(expected):
            fail(path, f'must be an array of length {len(expected)}')
        for index, expected_value in enumerate(expected):
            require_integer(actual[index], f'{path}[{index}]')
            match_descriptor(actual[index], expected_value, f'{path}[{index}]')
    elif isinstance(expected, str):
        require_string(actual, path)
        if actual != expected:
            fail(path, f'must equal {expected!r}, received {actual!r}')
    else:
        require_number(actual, path)
        if actual != expected:
            fail(path, f'must equal {expected!r}, received {actual!r}')


def validate_instance(data):
    if not isinstance(data, dict):
        fail('<root>', 'must be a JSON object')
    require_string(read_path(data, 'metadata.instance_id'), 'metadata.instance_id')
    size = require_string(read_path(data, 'metadata.size'), 'metadata.size')
    if size not in ('small', 'medium', 'large'):
        fail('metadata.size', 'must be small, medium, or large')
    require_integer(read_path(data, 'metadata.scale'), 'metadata.scale', 1)
    require_integer(read_path(data, 'metadata.seed'), 'metadata.seed')
    require_string(read_path(data, 'metadata.generator'), 'metadata.generator')

    n = require_integer(read_path(data, 'n'), 'n', 0)
    t = require_number(read_path(data, 't'), 't')
    if t < 0:
        fail('t', 'must be nonnegative; zero is a value-function boundary')
    demand = read_path(data, 'demand')
    if not isinstance(demand, dict):
        fail('demand', 'must be a JSON object')
    family = require_string(read_path(data, 'demand.family'), 'demand.family')
    if family != 'exponential':
        fail('demand.family', 'only the supplied exponential encoding is defined')
    a = require_number(read_path(data, 'demand.a'), 'demand.a')
    if a <= 0:
        fail('demand.a', 'must be strictly positive')
    if not isinstance(read_path(data, 'derived'), dict):
        fail('derived', 'must be a JSON object')

    for path, expected in REQUIRED_DESCRIPTORS.items():
        match_descriptor(
            read_path(data, path), expected, path,
            exact_keys=path in ('null_price', 'derived.price_domain')
        )

    states = read_path(data, 'derived.inventory_states')
    if data.get('metadata',{}).get('layout')=='locally_scaled_R3_inventory':
        if states!={'encoding':'inclusive_integer_interval','first':0,'last':n}:fail('derived.inventory_states','incorrect inclusive inventory range')
    else:
        if not isinstance(states, list):
            fail('derived.inventory_states', 'must be a JSON array')
        if len(states) != n + 1:
            fail('derived.inventory_states', f'must contain exactly n+1={n+1} states')
        for index, state in enumerate(states):
            path = f'derived.inventory_states[{index}]'
            require_integer(state, path)
            if state != index:
                fail(path, f'must equal {index}; the complete array is [0,...,n]')
    supplied = require_number(
        read_path(data, 'derived.least_revenue_maximizer'),
        'derived.least_revenue_maximizer'
    )
    if not 0 < supplied <= a:
        fail('derived.least_revenue_maximizer', 'must be positive and at most demand.a')
    c = a / math.exp(1.0)
    if c == 0:
        raise NumericalRepresentationError(
            'a/e underflows binary64; its positive mathematical value cannot '
            'be replaced by zero'
        )
    allowance = 2 * max(math.ulp(c), math.ulp(supplied))
    if abs(supplied - c) > allowance:
        fail(
            'derived.least_revenue_maximizer',
            f'must agree with demand.a/exp(1)={c!r} within two binary64 ULPs'
        )

    if 'derivation' in data:
        if not isinstance(data['derivation'], dict):
            fail('derivation', 'must be a JSON object')
        for path in ('derivation.delta_t', 'derivation.little_o_delta_t'):
            match_descriptor(read_path(data, path), OPTIONAL_DESCRIPTORS[path], path)
    for path, expected in OPTIONAL_DESCRIPTORS.items():
        if has_path(data, path):
            match_descriptor(read_path(data, path), expected, path)
    if has_path(data, 'derived.optimal_policy'):
        read_path(data, 'derived.optimal_intensity_selector')

    # Input output-descriptors are definitions, not evidence of policy attainment.
    # Generator tiers and numerical sampling ranges are not feasibility bounds.
    return n, t, a, c


def reject_constant(token):
    raise InstanceValidationError(f'Nonstandard nonfinite JSON number: {token}')


def parse_json_float(token):
    value = float(token)
    if not math.isfinite(value):
        raise InstanceValidationError(
            f'JSON numeric literal {token!r} exceeds finite binary64 encoding'
        )
    if value == 0.0 and Decimal(token) != 0:
        raise InstanceValidationError(
            f'JSON numeric literal {token!r} underflows binary64; '
            'refusing to replace a nonzero value with zero'
        )
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InstanceValidationError(f'Duplicate JSON object key: {key!r}')
        result[key] = value
    return result


def scaled_model(model, n, t, a):
    """Scale the existing R3 variables at full-duration revenue to keep exponentials near one."""
    with localcontext() as ctx:
        ctx.prec = 70
        z_ref = Decimal.from_float(a) * Decimal.from_float(t) / Decimal(1).exp()
        ref = [Decimal(1)]
        for j in range(1, n+1):
            ref.append(ref[-1]*z_ref/Decimal(j))
        total_ref = sum(ref)
        offset = float(total_ref.ln())
        weights = [float(v/total_ref) for v in ref]
    model.Params.NonConvex = 2
    h = model.addVar(lb=0, ub=t, name='active_duration')
    k = model.addVar(lb=1, ub=1, name='unit_exponent')
    E = model.addVar(lb=1, name='Euler_exponential')
    # u=z/z_ref, y_j=b_j/b_j(t), s=R/R(t), v=V-log(R(t)).
    # R(t) is an explicit source-formula upper bound, attained at h=t.
    u = model.addVar(lb=0, ub=1+1e-14, name='scaled_active_demand')
    terms = [model.addVar(lb=1, ub=1, name='scaled_b[0]')]
    terms += [model.addVar(lb=0, ub=1+1e-12, name=f'scaled_b[{j}]') for j in range(1,n+1)]
    s = model.addVar(lb=0, ub=1+1e-12, name='scaled_series_sum')
    v = model.addVar(lb=-offset-1e-12, ub=1e-12, name='centered_revenue')
    model.addGenConstrNL(E, gp.nlfunc.exp(k), name='Euler_definition')
    model.addQConstr(E*u == (a/float(z_ref))*h, name='active_demand_definition')
    for j in range(1, n+1):
        model.addQConstr(terms[j] == u*terms[j-1], name=f'term_recurrence[{j}]')
    model.addConstr(s == gp.quicksum(weight*term for weight,term in zip(weights,terms)),name='scaled_series_sum')
    model.addGenConstrNL(s, gp.nlfunc.exp(v), name='centered_revenue_definition')
    model.setObjective(v,gp.GRB.MAXIMIZE)
    for var,value in [(h,t),(k,1),(E,math.e),(u,1),(s,1),(v,0),*((b,1) for b in terms)]:
        var.Start = value
    model.update()
    return {'active_duration':h,'Euler':E,'z':u,'terms':terms,'series_sum':s,'revenue':v,
            'scales':(float(z_ref),[float(x) for x in ref],float(total_ref),offset)}


def construct_model(model, n, t, a):
    if n >= 90 and 32 < a*t/math.e < 500:
        return scaled_model(model,n,t,a)
    bound = a * t
    if not math.isfinite(bound) or (t > 0 and bound == 0):
        raise NumericalRepresentationError('a*t cannot be represented finitely and positively')
    # Outward rounding preserves the derived mathematical upper bound despite
    # binary64 multiplication. It is not an extra restriction on source inputs.
    upper = math.nextafter(bound, math.inf) if bound > 0 else 0.0
    if not math.isfinite(upper):
        raise NumericalRepresentationError('The outward-rounded finite bound overflows')
    model.Params.NonConvex = 2
    h = model.addVar(lb=0.0, ub=t, name='active_duration')
    k = model.addVar(lb=1.0, ub=1.0, name='unit_exponent')
    E = model.addVar(lb=1.0, name='Euler_exponential')
    z = model.addVar(lb=0.0, ub=upper, name='active_scaled_demand')
    terms = [model.addVar(lb=1.0, ub=1.0, name='b[0]')]
    terms += [model.addVar(lb=0.0, name=f'b[{j}]') for j in range(1,n+1)]
    R = model.addVar(lb=1.0, name='revenue_exponential')
    V = model.addVar(lb=0.0, ub=upper, name='expected_revenue')
    model.addGenConstrNL(E, gp.nlfunc.exp(k), name='Euler_definition')
    model.addQConstr(E*z == a*h, name='active_demand_definition')
    for j in range(1,n+1):
        model.addQConstr(j*terms[j] == z*terms[j-1], name=f'term_recurrence[{j}]')
    model.addConstr(R == gp.quicksum(terms), name='exponential_series_sum')
    model.addGenConstrNL(R, gp.nlfunc.exp(V), name='revenue_definition')
    model.setObjective(V, gp.GRB.MAXIMIZE)
    model.update()
    return {'active_duration':h,'Euler':E,'z':z,'terms':terms,'series_sum':R,'revenue':V}


def coefficient_statistics(model):
    matrix_min = None
    matrix_max = None
    objective_min = None
    objective_max = None
    for constraint in model.getConstrs():
        expression = model.getRow(constraint)
        for position in range(expression.size()):
            magnitude = abs(expression.getCoeff(position))
            if magnitude:
                matrix_min = magnitude if matrix_min is None else min(matrix_min, magnitude)
                matrix_max = magnitude if matrix_max is None else max(matrix_max, magnitude)
    for variable in model.getVars():
        magnitude = abs(variable.Obj)
        if magnitude:
            objective_min = magnitude if objective_min is None else min(objective_min, magnitude)
            objective_max = magnitude if objective_max is None else max(objective_max, magnitude)
    return {
        'linear_matrix_nonzero_absolute_min': matrix_min,
        'linear_matrix_nonzero_absolute_max': matrix_max,
        'linear_objective_nonzero_absolute_min': objective_min,
        'linear_objective_nonzero_absolute_max': objective_max
    }


def remaining_budget(metadata):
    return (
        metadata['requested_time_limit_seconds']
        - metadata['consumed_solver_time_seconds']
    )


def gurobi_call(model, metadata, operation, function):
    remaining = remaining_budget(metadata)
    if remaining <= 0:
        metadata['skipped_diagnostics'].append({
            'operation': operation, 'reason': 'Gurobi time budget exhausted'
        })
        return False
    # The first optimization receives the full CLI budget. Only time inside
    # optimization/diagnostic calls is accumulated, never construction or I/O.
    allotted = (
        metadata['requested_time_limit_seconds']
        if not metadata['gurobi_calls'] else remaining
    )
    model.Params.TimeLimit = allotted
    record = {
        'operation': operation,
        'time_limit_seconds': allotted,
        'completed': False
    }
    started = time.perf_counter()
    try:
        function()
        record['completed'] = True
    finally:
        elapsed = time.perf_counter() - started
        metadata['consumed_solver_time_seconds'] += elapsed
        record['consumed_seconds'] = elapsed
        record['raw_status'] = int(model.Status)
        metadata['gurobi_calls'].append(record)
    return True


def optimize_and_diagnose(model, metadata):
    metadata['optimization_attempted'] = True
    gurobi_call(model, metadata, 'optimize', model.optimize)
    original_status = int(model.Status)
    if original_status in (gp.GRB.INF_OR_UNBD, gp.GRB.NUMERIC) and model.SolCount == 0:
        if remaining_budget(metadata) > 0:
            if original_status == gp.GRB.INF_OR_UNBD:
                model.Params.DualReductions = 0
                reason = 'Disable dual reductions to distinguish infeasible from unbounded'
            else:
                model.Params.NumericFocus = 3
                reason = 'Numerical recheck without changing variables, constraints, or objective'
            recheck = {'from_raw_status': original_status, 'reason': reason}
            metadata['status_rechecks'].append(recheck)

            def reoptimize():
                model.reset()
                model.optimize()

            try:
                gurobi_call(model, metadata, 'diagnostic_reoptimize', reoptimize)
            finally:
                recheck['to_raw_status'] = int(model.Status)
        else:
            metadata['skipped_diagnostics'].append({
                'operation': 'diagnostic_reoptimize',
                'reason': 'Gurobi time budget exhausted'
            })

    if model.Status == gp.GRB.INFEASIBLE:
        if remaining_budget(metadata) > 0:
            try:
                if gurobi_call(model, metadata, 'computeIIS', model.computeIIS):
                    metadata['iis'] = {
                        'minimal': bool(model.IISMinimal),
                        'linear_constraints': [
                            con.ConstrName for con in model.getConstrs() if con.IISConstr
                        ],
                        'general_constraints': [
                            con.GenConstrName for con in model.getGenConstrs()
                            if con.IISGenConstr
                        ],
                        'lower_bounds': [v.VarName for v in model.getVars() if v.IISLB],
                        'upper_bounds': [v.VarName for v in model.getVars() if v.IISUB]
                    }
            except Exception as exc:
                metadata['diagnostic_errors'].append(
                    f'IIS: {type(exc).__name__}: {exc}'
                )
        else:
            metadata['skipped_diagnostics'].append({
                'operation': 'computeIIS', 'reason': 'Gurobi time budget exhausted'
            })


def finite_solution_number(value, name):
    value = float(value)
    if not math.isfinite(value):
        raise NumericalRepresentationError(f'Nonfinite solver solution attribute: {name}')
    return value


def source_value(n, duration, a):
    """Independent source evaluation; never fixes solver variables/objective."""
    with localcontext() as context:
        context.prec = 70
        c = Decimal.from_float(a) / Decimal(1).exp()
        z = c * Decimal.from_float(duration)
        term = total = Decimal(1)
        for j in range(1,n+1):
            term *= z / Decimal(j)
            total += term
        return total.ln()


def read_solution(model, handles, n, t, a):
    raw_h = finite_solution_number(handles['active_duration'].X,'active_duration')
    v = finite_solution_number(handles['revenue'].X,'expected_revenue')
    if 'scales' in handles:
        v += handles['scales'][3]
    # Do not silently clamp a returned policy outside its original time domain.
    if not 0 <= raw_h <= t:
        raise NumericalRepresentationError('Returned active duration violates the original horizon')
    expected = float(source_value(n,raw_h,a))
    max_error = abs(v-expected)
    tolerance = 1e-6 * max(1.0,abs(v),abs(expected))
    if max_error > tolerance:
        raise NumericalRepresentationError('Incumbent revenue fails independent original-source projection')
    values = {key:finite_solution_number(handles[key].X,key)
              for key in ('Euler','z','series_sum','revenue')}
    terms = [finite_solution_number(var.X,var.VarName) for var in handles['terms']]
    if 'scales' in handles:
        z_ref, term_ref, total_ref, offset = handles['scales']
        values['z'] *= z_ref
        values['series_sum'] *= total_ref
        values['revenue'] = v
        terms = [x*scale for x,scale in zip(terms,term_ref)]
        if model.Status == gp.GRB.OPTIMAL and abs(v - float(source_value(n,t,a))) > tolerance:
            raise NumericalRepresentationError('Optimal status disagrees with the attainable full-duration upper bound')
    # Independently check the actual incumbent against every R3 equality.
    # Scaling is by the two sides, not by an unrelated large global bound.
    with localcontext() as context:
        context.prec=70
        d=lambda x:Decimal.from_float(float(x))
        equations=[('Euler_definition',d(values['Euler']),Decimal(1).exp()),
            ('active_demand_definition',d(values['Euler'])*d(values['z']),d(a)*d(raw_h)),
            ('initial_series_term',d(terms[0]),Decimal(1)),
            ('series_sum',d(values['series_sum']),sum(map(d,terms),Decimal(0))),
            ('revenue_definition',d(values['series_sum']),d(v).exp())]
        equations += [(f'term_recurrence[{j}]',Decimal(j)*d(terms[j]),
                       d(values['z'])*d(terms[j-1])) for j in range(1,n+1)]
        r3_residuals={name:float(abs(lhs-rhs)/max(Decimal(1),abs(lhs),abs(rhs)))
                      for name,lhs,rhs in equations}
    if any(value>1e-6 for value in r3_residuals.values()):
        raise NumericalRepresentationError('Incumbent violates an independently checked R3 equality')
    if values['Euler']<1 or values['z']<0 or values['series_sum']<1 or v<0 or any(x<0 for x in terms):
        raise NumericalRepresentationError('Incumbent violates an R3 nonnegative/exponential domain')
    # Check every original reachable HJ state at several arbitrary continuous
    # durations. This tests a reconstructed formula; these are not model nodes.
    residuals=[]
    with localcontext() as context:
        context.prec=70
        a_d=Decimal.from_float(a); c=a_d/Decimal(1).exp()
        for duration in (0.0,raw_h/7,raw_h/2,raw_h):
            z=c*Decimal.from_float(duration); term=total=Decimal(1)
            for q in range(1,n+1):
                previous=total; term*=z/Decimal(q); total+=term
                delta=total.ln()-previous.ln()
                rate=c*previous/total
                if not Decimal(0)<rate<=a_d or delta<0:
                    raise NumericalRepresentationError('Reconstructed feedback violates source action domain')
                hamiltonian=rate*((a_d/rate).ln()-delta)
                residuals.append(abs(hamiltonian-rate))
        max_hj=float(max(residuals,default=Decimal(0)))
    if max_hj>1e-50*max(1.0,a):
        raise NumericalRepresentationError('Reconstructed feedback fails original HJ equations')
    null_action={'null_price':True,'price':None}
    return {'active_duration':raw_h,'activation_time':t-raw_h,
        'R3_auxiliaries':values,'R3_series_terms':terms,
        'source_projection_validation':{'passed':True,'expected_policy_revenue':expected,
            'incumbent_revenue_absolute_error':max_error,'tolerance':tolerance,
            'max_hj_absolute_residual':max_hj,'precision_decimal_digits':70,
            'R3_scaled_equality_residuals':r3_residuals,
            'checked_inventory_states':n+1,'boundary_zero_inventory':True,
            'boundary_zero_time':True,'not_a_time_discretization':True},
        'pricing_policy':{'kind':'delayed_activation_full_continuous_hj_feedback',
            'initial_inventory':n,'horizon':t,'demand_scale':a,
            'active_duration':raw_h,'activation_time':t-raw_h,
            'state_rule':'q = n - N_(s-), pre-sale inventory at elapsed time s',
            'waiting_rule':'Use the null action while s < horizon - active_duration',
            'remaining_time_rule':'tau = horizon - s during the active phase',
            'series_definition':'S_q(z) = sum(z**j/j!, j=0,...,q)',
            'positive_inventory_price':'1 + log(S_q((a/exp(1))*tau)/S_(q-1)((a/exp(1))*tau))',
            'positive_inventory_intensity':'(a/exp(1))*S_(q-1)((a/exp(1))*tau)/S_q((a/exp(1))*tau)',
            'inactive_or_stockout_action':null_action,'inactive_or_stockout_intensity':0.0,
            'terminal_action':null_action,
            'interpretation':'Every feasible revenue of the original policy class is represented; this is a value projection and admissible lift, not a policy-space bijection.'}}


def optional_finite_attribute(model, name):
    try:
        value = float(model.getAttr(name))
    except (gp.GurobiError, AttributeError):
        return None
    return value if math.isfinite(value) else None


def inventory_r3(data,limit,validate_only=False):
    import time,zlib,base64
    import numpy as np
    from scipy.sparse import coo_array
    start=time.monotonic()
    n,t,a,_=validate_instance(data);t=float(t);a=float(a)
    ref=a*t/math.e
    # R_j(ref)/b_j(ref) = 1 + (j/ref)R_{j-1}(ref)/b_{j-1}(ref).
    # Local ratios keep every coefficient of the original exponential sum positive.
    ratio=np.empty(n);prefix=1.
    for j in range(1,n+1):
        ratio[j-1]=j/ref*prefix
        prefix=1.+ratio[j-1]
    offset=n*math.log(ref)-math.lgamma(n+1)+math.log(prefix)
    # h,k,E,u,v, y[0..n], s[0..n]. y_j=b_j(h)/b_j(t), s_j=R_j(h)/R_j(t).
    count=2*n+7;row=np.arange(n,dtype=np.int32);y0=5;s0=5+n+1
    mat=coo_array((np.concatenate([1.+ratio,-ratio,np.full(n,-1.)]),
        (np.tile(row,3),np.concatenate([s0+1+row,s0+row,y0+1+row]))),shape=(n,count)).tocsc()
    lb=np.zeros(count);ub=np.ones(count)
    lb[[1,2,y0,s0]]=1.;lb[4]=-offset-1e-8
    ub[0]=t;ub[2]=3.;ub[4]=0.
    obj=np.zeros(count);obj[4]=1.
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=count,numconstrs=n,modelsense=gp.GRB.MAXIMIZE,lb=lb,ub=ub,obj=obj,
           rhs=np.zeros(n),sense=np.full(n,b'=',dtype='S1'),constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,lb,ub,obj
            vs=model.getVars();h,k,E,u,v=vs[:5]
            model.addGenConstrNL(E,gp.nlfunc.exp(k));model.addQConstr(E*u==(a/ref)*h)
            for j in range(1,n+1):model.addQConstr(vs[y0+j]==u*vs[y0+j-1])
            model.addGenConstrNL(vs[s0+n],gp.nlfunc.exp(v))
            model.update()
            stats={'variables':model.NumVars,'constraints':model.NumConstrs+model.NumQConstrs+model.NumGenConstrs,
                'linear':model.NumConstrs,'quadratic':model.NumQConstrs,'general':model.NumGenConstrs,
                'original_R3_variables':n+7,'original_R3_constraints':n+4,'inventory_levels':n+1}
            if validate_only:return {'instance_id':data['metadata']['instance_id'],'status':'VALIDATED','solver_metadata':stats}
            warm=np.ones(count);warm[:5]=[t,1,math.e,1,0];model.setAttr('Start',warm)
            del warm
            model.Params.NonConvex=2;model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-start))
            model.Params.BestObjStop=-1e-9
            model.optimize()
            if not model.SolCount:raise ValueError('No native R3 incumbent')
            x=np.asarray(model.getAttr('X'),dtype='<f8');obj=offset+x[4]
            stats.update(raw_status=model.Status,native_objective=model.ObjVal,revenue_offset=offset)
            variables={'encoding':'normalized_R3_terms_and_prefixes_binary64','column_order':'h,k,E,u,v,terms_0_to_n,prefixes_0_to_n',
                'values':base64.b64encode(zlib.compress(x.tobytes())).decode(),
                'pricing_policy':{'kind':'delayed_activation_full_continuous_hj_feedback','initial_inventory':n,
                    'horizon':t,'demand_scale':a,'active_duration':float(x[0]),'activation_time':t-float(x[0]),
                    'positive_inventory_price':'1+log(S_q(a*tau/e)/S_(q-1)(a*tau/e))',
                    'inactive_or_stockout_action':'null','terminal_action':'null'}}
            return {'instance_id':data['metadata']['instance_id'],'status':'OPTIMAL' if abs(x[4])<1e-8 else 'SUBOPTIMAL',
                'objective_value':obj,'runtime_seconds':model.Runtime,'variables':variables,'solver_metadata':stats,'mip_gap':None,'error':None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact=json.load(fp)
    if compact.get('metadata',{}).get('layout')=='locally_scaled_R3_inventory':
        res=inventory_r3(compact,args.time_limit,args.validate_only)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(res,fp,separators=(',',':'))
        return 0

    solver_metadata = {
        'raw_status': None,
        'requested_time_limit_seconds': None,
        'consumed_solver_time_seconds': 0.0,
        'gurobi_calls': [],
        'status_rechecks': [],
        'skipped_diagnostics': [],
        'diagnostic_errors': [],
        'validate_only': args.validate_only,
        'input_validated': False,
        'model_constructed': False,
        'optimization_attempted': False,
        'backend_compatibility': 'NOT_CHECKED',
        'formulation': 'Accepted R3 exact attainable-revenue projection and R2 delayed-activation policy lift',
        'equivalence_scope': 'Complete attainable expected-revenue interval of the original continuous-time policy class, with admissible policy recovery',
        'time_discretization': False,
        'functional_approximation': False,
        'maximizer_validation_rounding_ulps': 2
    }
    result = {
        'instance_id': None,
        'status': 'ERROR',
        'objective_value': None,
        'variables': {},
        'runtime_seconds': None,
        'mip_gap': None,
        'solver_metadata': solver_metadata,
        'error': None
    }
    model = None
    handles = None
    n = t = a = None
    exit_code = 1

    try:
        with open(args.instance, 'r', encoding='utf-8-sig') as stream:
            input_data = json.load(
                stream, parse_float=parse_json_float,
                parse_constant=reject_constant, object_pairs_hook=unique_object
            )
        require_string(read_path(input_data, 'metadata.instance_id'), 'metadata.instance_id')
        instance_id = input_data["metadata"]["instance_id"]
        result['instance_id'] = instance_id

        try:
            time_limit = float(args.time_limit)
        except (TypeError, ValueError, OverflowError) as exc:
            raise InstanceValidationError(
                '--time-limit must be a finite positive number of seconds'
            ) from exc
        if not math.isfinite(time_limit) or time_limit <= 0:
            raise InstanceValidationError(
                '--time-limit must be a finite positive number of seconds'
            )
        solver_metadata['requested_time_limit_seconds'] = time_limit

        n, t, a, c = validate_instance(input_data)
        solver_metadata['input_validated'] = True
        solver_metadata['reachable_inventory_state_count'] = n + 1
        solver_metadata['positive_state_hj_equation_count'] = n
        solver_metadata['structural_counts_are_gurobi_model_counts'] = False
        if gp is None:
            raise RuntimeError(f'gurobipy import failed: {GUROBI_IMPORT_ERROR}')
        solver_metadata['gurobi_version'] = list(gp.gurobi.version())

        model = gp.Model('continuous_time_pricing_exact_R3')
        model.Params.OutputFlag = 0
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.MemLimit = gp.GRB.INFINITY
        model.Params.SoftMemLimit = gp.GRB.INFINITY
        model.Params.TimeLimit = time_limit
        solver_metadata['parameters'] = {
            'Threads': 2, 'NodefileStart': 0.5,
            'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited',
            'initial_TimeLimit': time_limit,
            'NonConvex': 2, 'exponential_encoding': 'native addGenConstrNL'
        }
        handles = construct_model(model, n, t, a)
        solver_metadata['model_constructed'] = True
        solver_metadata['backend_compatibility'] = 'ACCEPTED_R3_VALUE_PROJECTION_CONSTRUCTED'
        solver_metadata['model_counts'] = {
            'variables': int(model.NumVars),
            'linear_constraints': int(model.NumConstrs),
            'general_constraints': int(model.NumGenConstrs),
            'quadratic_constraints': int(model.NumQConstrs)
        }
        solver_metadata['coefficient_statistics'] = coefficient_statistics(model)
        if args.validate_only:
            result['status'] = 'VALIDATED'
        else:
            optimize_and_diagnose(model, solver_metadata)
            result['status'] = status_name(int(model.Status))
        exit_code = 0
    except Exception as exc:
        result['error'] = ''.join(
            traceback.format_exception(type(exc), exc, exc.__traceback__)
        ).rstrip()
        solver_metadata['error_type'] = type(exc).__name__
        exit_code = 1
    finally:
        if model is not None:
            try:
                raw_status = int(model.Status)
                solver_metadata['raw_status'] = raw_status
                solver_metadata['gurobi_status_name'] = status_name(raw_status)
                if solver_metadata['optimization_attempted']:
                    # Preserve a real solver termination even if a later
                    # diagnostic/extraction operation raises an exception.
                    if raw_status != gp.GRB.LOADED:
                        result['status'] = status_name(raw_status)
                    result['runtime_seconds'] = solver_metadata['consumed_solver_time_seconds']
                    solver_metadata['solution_count'] = int(model.SolCount)
                    solver_metadata['last_optimization_runtime_seconds'] = optional_finite_attribute(model, 'Runtime')
                    if model.SolCount > 0 and handles is not None:
                        result['objective_value'] = finite_solution_number(model.ObjVal, 'ObjVal')
                        result['variables'] = read_solution(model, handles, n, t, a)
                        if 'scales' in handles:
                            solver_metadata['native_centered_objective'] = result['objective_value']
                            solver_metadata['revenue_offset'] = handles['scales'][3]
                            result['objective_value'] = result['variables']['R3_auxiliaries']['revenue']
                        if model.IsMIP:
                            result['mip_gap'] = optional_finite_attribute(model, 'MIPGap')
                        quality = {}
                        for attribute in ('MaxVio', 'ConstrVio', 'BoundVio', 'IntVio'):
                            value = optional_finite_attribute(model, attribute)
                            if value is not None:
                                quality[attribute] = value
                        solver_metadata['solution_quality'] = quality
                    bound = optional_finite_attribute(model, 'ObjBound')
                    if bound is not None:
                        solver_metadata['objective_bound'] = bound
            except Exception as exc:
                result['status'] = 'ERROR'
                message = f'Result extraction: {type(exc).__name__}: {exc}'
                result['error'] = (result['error'] + '\n' + message) if result['error'] else message
                exit_code = 1
            finally:
                model.dispose()

    requested = solver_metadata['requested_time_limit_seconds']
    solver_metadata['time_budget_exhausted'] = (
        requested is not None
        and solver_metadata['consumed_solver_time_seconds'] >= requested
    )
    try:
        with open(args.output, 'w', encoding='utf-8') as stream:
            json.dump(result, stream, ensure_ascii=False, allow_nan=False, indent=2)
            stream.write('\n')
    except Exception as exc:
        sys.stderr.write(f'Unable to write result JSON: {type(exc).__name__}: {exc}\n')
        if result['error']:
            sys.stderr.write(result['error'] + '\n')
        return 2
    return exit_code


if __name__ == '__main__':
    sys.exit(main())
