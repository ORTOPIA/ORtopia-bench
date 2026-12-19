"""Pure mathematical solution checks. No optimizer, reference answer, or trusted result flags.
Selected validation/residual functions retained from the reviewed solver.
Source SHA256: 9083bab39930552bcfea62f1e6a5055edd1e0564a5eaac0648bca257e415a8fa
"""
import math
import itertools
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from types import SimpleNamespace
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

def _need(condition, message):
    if not condition: raise ValueError(message)

def _number(value):
    _need(type(value) in (int,float,Decimal) and math.isfinite(value), 'expected finite number')
    return float(value)

def _equal(left,right,label,atol=1e-6,rtol=1e-9):
    a,b=_number(left),_number(right)
    _need(abs(a-b)<=atol+rtol*max(1.,abs(a),abs(b)),label+' mismatch')

def _decimalize(value):
    if isinstance(value,dict):return {k:_decimalize(v) for k,v in value.items()}
    if isinstance(value,list):return [_decimalize(v) for v in value]
    if isinstance(value,float):
        _need(math.isfinite(value),'nonfinite input');return Decimal(str(value))
    return value

def check(data,result,source_path=None):
    try:
        _need(isinstance(data,dict) and isinstance(result,dict),'expected JSON objects')
        _need(result.get('instance_id')==data.get('metadata',{}).get('instance_id'),'instance_id mismatch')
        answer=_check(data,result)
        return {'passed':True,'objective':answer.pop('objective'),'evidence':answer}
    except (ValueError,TypeError,KeyError,IndexError,RuntimeError,OverflowError,ArithmeticError) as exc:
        return {'passed':False,'objective':None,'evidence':{'error':str(exc)}}

def check_full_inventory(data,result):
    import numpy as np
    import zlib,base64
    from mpmath import mp
    n,t,a,_=validate_instance(data);t=float(t);a=float(a);z=a*t/math.e
    sub=result['variables'];_need(sub['encoding']=='normalized_R3_terms_and_prefixes_binary64' and sub['column_order']=='h,k,E,u,v,terms_0_to_n,prefixes_0_to_n','R3 vector descriptors')
    raw=zlib.decompress(base64.b64decode(sub['values'],validate=True));x=np.frombuffer(raw,dtype='<f8')
    _need(x.shape==(2*n+7,) and np.isfinite(x).all(),'complete finite R3 vector')
    h,k,E,u,v=x[:5];terms=x[5:6+n];prefixes=x[6+n:]
    _need(-1e-9<=h<=t+1e-9 and abs(k-1)<1e-8 and abs(E-math.exp(k))<1e-7 and abs(E*u-a*h/z)<1e-7,'duration and Euler equations')
    _need(abs(terms[0]-1)<1e-8 and abs(prefixes[0]-1)<1e-8 and abs(prefixes[-1]-math.exp(v))<1e-8,'boundary and source revenue equations')
    _need(np.max(np.abs(terms[1:]-u*terms[:-1]))<1e-8,'every exponential-series term equation')
    norm=1.;largest=0.
    for j in range(1,n+1):
        weight=j*norm/z;norm=1.+weight
        largest=max(largest,abs(norm*prefixes[j]-weight*prefixes[j-1]-terms[j]))
    _need(largest<1e-7,'every partial-sum equation')
    with mp.workdps(60):
        bound=mp.mpf(n)*mp.log(mp.mpf(str(a))*mp.mpf(str(t))/mp.e)-mp.loggamma(n+1)+mp.log(norm)
        objective=float(bound)+float(v)
    reported=float(result['objective_value']);_need(math.isfinite(reported) and abs(reported-objective)<1e-6,'R3 revenue')
    pol=sub['pricing_policy'];_need(pol=={'kind':'delayed_activation_full_continuous_hj_feedback','initial_inventory':n,'horizon':t,'demand_scale':a,'active_duration':h,'activation_time':t-h,'positive_inventory_price':'1+log(S_q(a*tau/e)/S_(q-1)(a*tau/e))','inactive_or_stockout_action':'null','terminal_action':'null'},'R2 continuous feedback lift')
    if result.get('status')=='OPTIMAL':_need(abs(v)<1e-8 and abs(t-h)<1e-8,'monotonicity bound for the claimed optimum')
    return {'objective':reported,'original_inventory_levels':n+1,'largest_partial_sum_residual':float(largest),'full_duration_upper_bound':float(bound)}


def _check(data,result):
    if data.get('metadata',{}).get('layout')=='locally_scaled_R3_inventory':return check_full_inventory(data,result)
    n,t,a,_=validate_instance(data)
    variables=result['variables']; aux=variables['R3_auxiliaries']
    terms=variables['R3_series_terms']
    _need(isinstance(terms,list) and len(terms)==n+1,'series coverage differs from 0..n')
    handles={key:SimpleNamespace(X=aux[key]) for key in ('Euler','z','series_sum','revenue')}
    handles['active_duration']=SimpleNamespace(X=variables['active_duration'])
    handles['terms']=[SimpleNamespace(X=value,VarName='b[%d]'%j) for j,value in enumerate(terms)]
    # read_solution is a pure formula check once supplied scalar observations.
    measured=read_solution(None,handles,n,t,a)
    _equal(result['objective_value'],aux['revenue'],'reported revenue')
    _equal(variables['activation_time'],t-variables['active_duration'],'activation time')
    policy=variables['pricing_policy']
    _need(isinstance(policy,dict),'missing feedback policy')
    for key,expected in measured['pricing_policy'].items():
        if isinstance(expected,(int,float)):
            _equal(policy[key],expected,'feedback policy '+key)
        else:
            _need(policy.get(key)==expected,'feedback policy '+key+' differs')
    return {'objective':float(aux['revenue']),
            'scope':'R3 feasibility, attainable source revenue and continuous feedback lift',
            'source_projection':measured['source_projection_validation'],
            'full_horizon_value':float(source_value(n,t,a)),
            'used_reference_solution':False,'used_result_pass_flags':False}
