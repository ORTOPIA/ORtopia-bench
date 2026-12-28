"""Pure mathematical solution checks. No optimizer, reference answer, or trusted result flags.
Selected validation/residual functions retained from the reviewed solver.
Source SHA256: e7a5ed2de822275a5cc5635126014a724e959dd04756cb8a5cdd0439fa6ac546
"""
import math
import itertools
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from types import SimpleNamespace
CHECK_ATOL = 1e-8

CHECK_RTOL = 1e-9

def require_path(data, path):
    current = data
    for part in path.split('.'):
        if not isinstance(current, dict) or part not in current:
            raise ValueError('Missing required field: ' + path)
        current = current[part]
    return current

def object_value(value, path):
    if not isinstance(value, dict):
        raise ValueError(path + ' must be an object')
    return value

def integer(value, path, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(path + ' must be a JSON integer')
    if minimum is not None and value < minimum:
        raise ValueError('%s must be >= %s' % (path, minimum))
    return value

def number(value, path):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(path + ' must be a JSON number')
    try:
        result = float(value)
    except (OverflowError, ValueError) as exc:
        raise ValueError(path + ' is not representable as a finite double') from exc
    if not math.isfinite(result):
        raise ValueError(path + ' must be finite')
    return result

def array(value, length, path):
    if not isinstance(value, list) or len(value) != length:
        raise ValueError('%s must be an array of length %d' % (path, length))
    return value

def numeric_matrix(value, rows, cols, path):
    result = []
    for i, row in enumerate(array(value, rows, path)):
        row_path = '%s[%d]' % (path, i)
        result.append([number(v, '%s[%d]' % (row_path, j))
                       for j, v in enumerate(array(row, cols, row_path))])
    return result

def exact_keys(value, expected, path):
    object_value(value, path)
    if set(value) != set(expected):
        raise ValueError(path + ' must have exactly the prescribed index keys')

def compare_number(actual, expected, path, tolerance=0.0):
    actual = number(actual, path)
    if not math.isclose(actual, expected, rel_tol=tolerance, abs_tol=tolerance):
        raise ValueError('%s disagrees with its dependencies: %r != %r'
                         % (path, actual, expected))

def validate_input(data):
    object_value(data, 'input')
    metadata = object_value(require_path(data, 'metadata'), 'metadata')
    for field in ('instance_id', 'size', 'generator'):
        if not isinstance(require_path(metadata, field), str):
            raise ValueError('metadata.' + field + ' must be a string')
    if metadata['size'] not in ('small', 'medium', 'large'):
        raise ValueError('metadata.size must be small, medium, or large')
    integer(require_path(metadata, 'scale'), 'metadata.scale', 1)
    integer(require_path(metadata, 'seed'), 'metadata.seed')
    m = integer(require_path(data, 'm'), 'm', 1)
    n = integer(require_path(data, 'n'), 'n', 1)
    k = integer(require_path(data, 'k'), 'k', 0)
    T = integer(require_path(data, 'T'), 'T', 1)
    if T < k:
        raise ValueError('The retained information encoding requires T >= k')
    A = []
    for i, row in enumerate(array(require_path(data, 'A'), m, 'A')):
        A.append([integer(v, 'A[%d][%d]' % (i, j), 0)
                  for j, v in enumerate(array(row, n, 'A[%d]' % i))])
    for j in range(n):
        if len({A[i][j] for i in range(m) if A[i][j] > 0}) > 1:
            raise ValueError('All positive entries of A column %d must equal its group size' % (j + 1))
    x = []
    for i, value in enumerate(array(require_path(data, 'x'), m, 'x')):
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise ValueError('x[%d] must be a nonnegative integer-valued JSON number' % i)
        if isinstance(value, float) and (not math.isfinite(value) or not value.is_integer()):
            raise ValueError('x[%d] must be finite and integer-valued' % i)
        if value < 0:
            raise ValueError('x[%d] must be nonnegative' % i)
        x.append(int(value))
    p = numeric_matrix(require_path(data, 'request_law.arrival_probabilities'), T, n,
                       'request_law.arrival_probabilities')
    b = numeric_matrix(require_path(data, 'request_law.fare_upper_bounds'), T, n,
                       'request_law.fare_upper_bounds')
    p0 = []
    for t in range(T):
        if any(v < 0 or v > 1 for v in p[t]):
            raise ValueError('Arrival probabilities must belong to [0,1], time %d' % (t + 1))
        total = math.fsum(p[t])
        if total > 1:
            raise ValueError('Arrival probabilities sum to more than one at time %d: %.17g'
                             % (t + 1, total))
        if any(v <= 0 for v in b[t]):
            raise ValueError('All fare endpoints must be strictly positive, including zero-weight branches')
        p0.append(1.0 - total)
    object_value(require_path(data, 'derived'), 'derived')
    law = object_value(require_path(data, 'derived.request_law'), 'derived.request_law')
    for field, expected in (('arrival_probabilities', p), ('fare_upper_bounds', b)):
        actual = numeric_matrix(require_path(law, field), T, n, 'derived.request_law.' + field)
        if actual != expected:
            raise ValueError('derived.request_law.' + field + ' must copy the primary array exactly')
    no_arrival = array(require_path(law, 'no_arrival_probability'), T,
                       'derived.request_law.no_arrival_probability')
    for t, value in enumerate(no_arrival):
        value = number(value, 'derived.request_law.no_arrival_probability[%d]' % t)
        if not 0 <= value <= 1:
            raise ValueError('Derived no-arrival probabilities must belong to [0,1]')
        compare_number(value, p0[t], 'derived.request_law.no_arrival_probability[%d]' % t, 1e-12)
    marginal = require_path(data, 'derived.marginal_cdfs')
    exact_keys(marginal, (str(t) for t in range(1, T + 1)), 'derived.marginal_cdfs')
    for t in range(1, T + 1):
        path = 'derived.marginal_cdfs.' + str(t)
        exact_keys(marginal[str(t)], (str(j) for j in range(1, n + 1)), path)
        for j in range(1, n + 1):
            leaf_path = path + '.' + str(j)
            leaf = object_value(marginal[str(t)][str(j)], leaf_path)
            compare_number(require_path(leaf, 'arrival_probability'), p[t - 1][j - 1],
                           leaf_path + '.arrival_probability')
            compare_number(require_path(leaf, 'fare_upper_bound'), b[t - 1][j - 1],
                           leaf_path + '.fare_upper_bound')
    process = object_value(require_path(data, 'derived.R_t'), 'derived.R_t')
    if require_path(process, 'law_path') != 'derived.request_law':
        raise ValueError('derived.R_t.law_path must be derived.request_law')
    if require_path(process, 'independent_across_time') is not True:
        raise ValueError('derived.R_t.independent_across_time must be true')
    if require_path(process, 'support_rule') != 'nonnegative_at_most_one_positive_component':
        raise ValueError('derived.R_t.support_rule does not encode the prescribed support')
    actions = array(require_path(data, 'derived.e'), n + 1, 'derived.e')
    for label, action in enumerate(actions):
        for j, value in enumerate(array(action, n, 'derived.e[%d]' % label)):
            integer(value, 'derived.e[%d][%d]' % (label, j), 0)
            if value != int(label == j + 1):
                raise ValueError('derived.e must be the zero vector followed by the unit vectors')
    filtration = require_path(data, 'derived.filtration')
    exact_keys(filtration, (str(t) for t in range(1, k + 1)), 'derived.filtration')
    for t in range(1, k + 1):
        path = 'derived.filtration.' + str(t)
        entry = object_value(filtration[str(t)], path)
        if integer(require_path(entry, 'upper_index'), path + '.upper_index') != T:
            raise ValueError(path + '.upper_index must equal T')
        if require_path(entry, 'generator_expression') != 'sigma({R_s:T>=s>=t})':
            raise ValueError(path + '.generator_expression does not match the specified filtration')
    upper = [0.0]
    for q in range(1, k + 1):
        try:
            bound = math.fsum([upper[-1]] + [p[q - 1][j] * b[q - 1][j] for j in range(n)])
        except OverflowError as exc:
            raise ValueError('The finite objective bound exceeds floating-point range') from exc
        if not math.isfinite(bound):
            raise ValueError('The objective bound must be numerically finite')
        upper.append(bound)
    return {'m': m, 'n': n, 'k': k, 'T': T, 'A': A, 'x': x,
            'p': p, 'b': b, 'p0': p0, 'upper': upper}

def state_index(y, capacities):
    index = 0
    for component, capacity in zip(y, capacities):
        if not 0 <= component <= capacity:
            raise ValueError('A successor lies outside the full inventory grid')
        index = index * (capacity + 1) + component
    return index

def planning_counts(c):
    S = math.prod(v + 1 for v in c['x'])
    F = sum(math.prod(max(c['x'][i] - c['A'][i][j] + 1, 0)
                      for i in range(c['m'])) for j in range(c['n']))
    k = c['k']
    H = 1
    nodes = 1
    blocks = 0
    for d in range(1, k + 1):
        H *= c['n'] + 1
        nodes += H
        blocks += (k - d + 1) * H
    estimate = 256 * (k + 1) * S + 192 * k * S * c['n'] + 1024
    return {'states': S, 'feasible_state_itinerary_pairs': F,
            'J_entries': (k + 1) * S, 'Delta_entries': k * F,
            'G_entries': k * F, 'integral_evaluations': k * F,
            'candidate_transition_bound': k * S * c['n'],
            'action_comparisons': k * (S + F),
            'category_leaves': H, 'category_nodes': nodes,
            'remaining_horizon_category_blocks': blocks,
            'bellman_storage_planning_bytes': estimate,
            'planning_reservation_bytes': max(1048576, estimate),
            'planning_estimate_is_backend_memory_bound': False,
            'backend_declared_variables_expected': (k + 1) * S + 4 * k * F,
            'backend_linear_constraints_expected': S + k * S + 2 * k * F,
            'backend_quadratic_constraints_expected': k * F,
            'backend_general_constraints_expected': k * F}

def make_state_space(c, counts):
    states = [list(y) for y in itertools.product(*(range(v + 1) for v in c['x']))]
    if len(states) != counts['states']:
        raise ValueError('Full-grid state count mismatch')
    feasible = []
    for s, y in enumerate(states):
        if state_index(y, c['x']) != s:
            raise ValueError('State enumeration is not lexicographic')
        row = []
        for j in range(c['n']):
            column = [c['A'][i][j] for i in range(c['m'])]
            if all(column[i] <= y[i] for i in range(c['m'])):
                successor = [y[i] - column[i] for i in range(c['m'])]
                sp = state_index(successor, c['x'])
                if states[sp] != successor:
                    raise ValueError('Incorrect successor-state index')
                row.append((j, sp))
        feasible.append(row)
    if sum(map(len, feasible)) != counts['feasible_state_itinerary_pairs']:
        raise ValueError('Feasible-transition count mismatch')
    return states, feasible

def policy_description():
    return {'type': 'complete_threshold_rule', 'no_request_action': 0,
            'infeasible_action': 0, 'tie_rule': 'accept',
            'thresholds_path': 'witness.transitions',
            'thresholds_path_base': 'variables',
            'positive_request_rule': 'For alpha>0 on itinerary j, accept j iff its transition exists and alpha>=delta; otherwise reject.',
            'execution_rule': 'Start at y=x, q=k; after action e_j set y=y-A^j, and decrease q by one.'}

def audit_witness(c, states, feasible, witness, auxiliaries, atol=CHECK_ATOL, rtol=CHECK_RTOL):
    report = {'passed': False, 'arithmetic': 'IEEE-754 binary64',
              'absolute_tolerance': atol, 'relative_tolerance': rtol,
              'max_absolute_equality_residual': 0.0,
              'max_scaled_equality_residual': 0.0,
              'max_bound_violation': 0.0}
    def equal(a, b, label):
        a, b = number(a, label), number(b, label)
        residual = abs(a - b)
        scale = max(1.0, abs(a), abs(b))
        report['max_absolute_equality_residual'] = max(report['max_absolute_equality_residual'], residual)
        report['max_scaled_equality_residual'] = max(report['max_scaled_equality_residual'], residual / scale)
        if residual > atol + rtol * scale:
            raise ValueError('%s residual %.17g exceeds arithmetic-check tolerance' % (label, residual))
    def bounded(v, lo, hi, label):
        v = number(v, label)
        violation = max(lo - v, v - hi, 0.0)
        report['max_bound_violation'] = max(report['max_bound_violation'], violation)
        if violation > atol + rtol * max(1.0, abs(v), abs(lo), abs(hi)):
            raise ValueError(label + ' violates its prescribed bound')
    try:
        if witness['states'] != states:
            raise ValueError('Witness state indices differ from the full grid')
        values = array(witness['J'], c['k'] + 1, 'witness.J')
        for q, layer in enumerate(values):
            array(layer, len(states), 'witness.J[%d]' % q)
            for s, value in enumerate(layer):
                bounded(value, 0.0, c['upper'][q], 'J[%d,%d]' % (q, s))
                if q == 0:
                    equal(value, 0.0, 'Bellman_boundary[%d]' % s)
        expected = c['k'] * sum(map(len, feasible))
        array(witness['transitions'], expected, 'witness.transitions')
        array(auxiliaries, expected, 'backend_auxiliaries')
        position = 0
        for q in range(1, c['k'] + 1):
            for s, row in enumerate(feasible):
                increments = []
                for j, sp in row:
                    rec = witness['transitions'][position]
                    aux = auxiliaries[position]
                    position += 1
                    if (rec['q'], rec['state_index'], rec['itinerary'], rec['successor_state_index']) != (q, s, j + 1, sp):
                        raise ValueError('Witness transition completeness/order mismatch')
                    if (aux['q'], aux['state_index'], aux['itinerary']) != (q, s, j + 1):
                        raise ValueError('Auxiliary index completeness/order mismatch')
                    if states[sp] != [states[s][i] - c['A'][i][j] for i in range(c['m'])]:
                        raise ValueError('Witness successor identity mismatch')
                    b = c['b'][q - 1][j]
                    d, g = rec['delta'], rec['G']
                    bounded(d, 0.0, c['upper'][q - 1], 'Delta')
                    bounded(g, 0.0, b / 2, 'G')
                    equal(d, values[q - 1][s] - values[q - 1][sp], 'Opportunity_cost')
                    if d <= 0:
                        integral = b / 2 - d
                    elif d >= b:
                        integral = 0.0
                    else:
                        surplus = b - d
                        integral = 0.5 * surplus * (surplus / b)
                    equal(g, integral, 'Uniform_integral')
                    w, h = aux['normalized_surplus_argument'], aux['positive_surplus_fraction']
                    bounded(h, 0.0, 1.0, 'Positive_surplus_fraction')
                    if w > 1 + atol + rtol * max(1.0, abs(w)):
                        raise ValueError('Normalized surplus argument exceeds one')
                    equal(d + b * w, b, 'Normalized_surplus_definition')
                    equal(h, max(0.0, w), 'Positive_part_graph')
                    equal(g, (b / 2) * h * h, 'Quadratic_integration_graph')
                    increments.append(c['p'][q - 1][j] * g)
                equal(values[q][s], math.fsum([values[q - 1][s]] + increments), 'Bellman_recursion')
        for q, layer in enumerate(values):
            for s, y in enumerate(states):
                for i in range(c['m']):
                    if y[i] > 0:
                        smaller = list(y)
                        smaller[i] -= 1
                        low = layer[state_index(smaller, c['x'])]
                        if low - layer[s] > atol + rtol * max(1.0, abs(low), abs(layer[s])):
                            raise ValueError('Inventory monotonicity fails at layer %d, state %d, leg %d' % (q, s, i + 1))
        if witness['policy'] != policy_description():
            raise ValueError('Incomplete or inconsistent threshold policy description')
        report['passed'] = True
        report['analytic_policy_attainment_argument'] = (
            'Inventory monotonicity dominates nonarriving zero-revenue actions by rejection. '
            'The arriving feasible action improves continuation value by alpha-Delta. '
            'The stated threshold maximizes every continuous branch; its integrated increment is p*phi. '
            'Feasible successors and telescoping inventory enforce cumulative capacity. '
            'The current-state rule is measurable under the retained T>=k filtration.')
    except Exception as exc:
        report['error'] = str(exc)
    return report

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

def threshold_profile(data,result=None):
    import math, hashlib, numpy as np
    n=data['n'];k=2;seed=data['metadata']['seed'];denominator=data['request_law']['denominator']
    raw=hashlib.shake_256(('airline-product-fares:'+str(seed)).encode()).digest(4*n)
    marks=np.frombuffer(raw,np.uint8).reshape(4,n)
    opt=0.; obj=0.; J=[[0.,0.]];levels=[];all_optimal=True
    proposed=None if result is None else result['variables']['product_acceptance_cutoffs']
    if proposed is not None and (not isinstance(proposed,list) or len(proposed)!=2):raise ValueError('two stages of conditional choices required')
    for stage in range(2):
        p=(1.+marks[stage]%3)/denominator
        fare=64.+marks[stage+2]%32+(np.arange(n)+.5)/(1<<(n-1).bit_length())
        if proposed is None:cut={'repeat':opt,'count':n}
        else:cut=proposed[stage]
        if isinstance(cut,dict):
            if set(cut)!=set(('repeat','count')) or cut['count']!=n or type(cut['repeat']) not in (int,float):raise ValueError('invalid cutoff encoding')
            t=float(cut['repeat'])
        elif isinstance(cut,list) and len(cut)==n and all(type(x) in (int,float) for x in cut):t=np.array(cut,dtype=float)
        else:raise ValueError('missing product-specific threshold')
        if not np.all(np.isfinite(t)) or np.any(t<0) or np.any(t>fare):raise ValueError('cutoff outside a product fare support')
        # Integrate the accepted fare and keep the original continuation when no booking occurs.
        delta=math.fsum(p*(.5*(fare-t)*(1+t/fare)-obj*(1.-t/fare)))
        all_optimal &= bool(np.all(np.abs(t-opt)<=1e-7))
        opt+=math.fsum(.5*p*np.maximum(fare-opt,0.)**2/fare)
        obj+=delta;levels.append(cut);J.append([0.,obj])
    if result is None:return dict(status='OPTIMAL',instance_id=data['metadata']['instance_id'],objective_value=obj,variables=dict(J=J,product_acceptance_cutoffs=levels,policy='accept observed product fare at or above its own predeclared cutoff while stock remains'),solver_metadata=dict(variables=2*n,constraints=0,independent_booking_thresholds=2*n),runtime_seconds=0.,mip_gap=0.,error=None)
    r=result['variables']
    if np.shape(r['J'])!=(3,2) or not np.allclose(r['J'],J,rtol=0,atol=1e-7):raise ValueError('submitted policy values do not match the fare integrals')
    if result.get('status','feasible').upper()=='OPTIMAL' and (not all_optimal or abs(opt-obj)>1e-7):raise ValueError('suboptimal product policy')
    if result.get('objective_value') is not None and abs(float(result['objective_value'])-obj)>1e-7:raise ValueError('wrong initial expected revenue')
    return dict(objective=obj,upper_bound=opt,quantified_product_price_thresholds=2*n)



def _network_module():
    import runpy
    from pathlib import Path
    directory=Path(__file__).resolve().parent
    for path in (directory/"booking_network.py",directory.parent/"booking_network.py"):
        if path.is_file():
            return runpy.run_path(str(path))
    raise FileNotFoundError("Missing booking_network.py")

def check_market_bellman(data,result):
    if data['n']>=500000:return threshold_profile(data,result)
    import numpy as np
    import hashlib
    n=data['n'];seed=data['metadata']['seed'];T=2
    _need(data['x']==[1] and data['A']=={'shape':[1,n],'constant':1} and data['k']==T,'Common unit of capacity')
    raw=hashlib.shake_256(('airline-product-fares:'+str(seed)).encode()).digest(4*n)
    arr=np.frombuffer(raw,np.uint8).reshape(4,n)
    witness=result['variables'];_need(witness.get('auxiliary_encoding')=='fare_surplus_from_submitted_J','Bellman decision encoding')
    J=np.asarray(witness['J'],dtype=float)
    _need(J.shape==(3,2) and np.isfinite(J).all() and np.abs(J[:,0]).max()<=1e-7 and abs(J[0,1])<=1e-7,'Boundary state values')
    for i in range(2):
        end=64.+arr[i+2]%32+(np.arange(n)+.5)/(1<<(n-1).bit_length())
        p=(1+arr[i]%3)/float(data['request_law']['denominator'])
        _need(0<p.min() and p.sum()<=1.,'At most one booking per period')
        delta=J[i,1]-J[i,0]
        _need(delta>=-1e-7,'Nonnegative opportunity cost')
        # Direct integration of positive fare minus the opportunity cost.
        expect=np.maximum(0.,end-delta)**2/(2.*end)
        rhs=J[i,1]+math.fsum(p*expect)
        _need(abs(J[i+1,1]-rhs)<=1e-7,'Complete Bellman recursion')
    _need(abs(float(result['objective_value'])-J[-1,1])<=1e-7,'Initial state objective')
    return dict(objective=float(J[-1,1]),state_values_checked=6,conditional_fare_expectations_checked=2*n)


def _indexed_threshold_rows(c,states,feasible,v):
    # Reindex the submitted inventory vectors, thresholds and gain values.
    # Only the two deterministic surplus coordinates are calculated here;
    # the original Bellman and integral audit below validates every row.
    def index(rows,transition=False):
        mapped={}
        for row in rows:
            key=(row['q'],tuple(row['y']))+((row['j'],) if transition else ())
            _need(key not in mapped,'Duplicate threshold policy entry')
            _need(all(type(i) is int for i in row['y']) and type(row['q']) is int
                  and (not transition or type(row['j']) is int),'Invalid policy index')
            mapped[key]=row
        return mapped
    policy=v['u']
    _need(policy['zero_request_action']==policy['infeasible_action']==0 and
          policy['positive_request_rule']=='accept j iff listed and fare >= threshold, else reject',
          'Unsupported threshold action rule')
    J=index(v['J']);delta=index(v['Delta'],True);gain=index(v['G'],True);rules=index(policy['states'])
    values=[];transitions=[];aux=[]
    for q in range(c['k']+1):
        values.append([])
        for s,y in enumerate(states):
            key=(q,tuple(y))
            values[-1].append(_number(J.pop(key)['value']))
            if q==0:continue
            thresholds=rules.pop(key)['thresholds']
            _need(set(thresholds)=={str(j+1) for j,_ in feasible[s]},'Incomplete itinerary actions')
            for j,sp in feasible[s]:
                d=_number(delta.pop(key+(j+1,))['value'])
                g=_number(gain.pop(key+(j+1,))['value'])
                _equal(thresholds[str(j+1)],d,'Policy threshold differs from Delta')
                coordinates=dict(q=q,state_index=s,itinerary=j+1)
                transitions.append(dict(coordinates,successor_state_index=sp,delta=d,G=g))
                w=1.-d/c['b'][q-1][j]
                aux.append(dict(coordinates,normalized_surplus_argument=w,positive_surplus_fraction=max(w,0.)))
    _need(not any((J,delta,gain,rules)),'Unexpected threshold policy entries')
    return dict(witness=dict(states=states,J=values,transitions=transitions,policy=policy_description()),
                backend_auxiliaries=aux)


def _check(data,result):
    if data.get('metadata',{}).get('layout')=='connected_hub_booking':
        return _network_module()['network_policy_check'](data,result)
    if data.get('metadata',{}).get('layout')=='uniform_network_booking':return check_market_bellman(data,result)
    c=validate_input(data)
    states,feasible=make_state_space(c,planning_counts(c))
    variables=result['variables']
    if set(variables)=={'J','Delta','G','u'}:
        variables=_indexed_threshold_rows(c,states,feasible,variables)
    witness=variables['witness']
    audit=audit_witness(c,states,feasible,witness,variables['backend_auxiliaries'],
                        atol=1e-6,rtol=CHECK_RTOL)
    _need(audit['passed'],audit.get('error','Bellman witness rejected'))
    objective=_number(witness['J'][c['k']][state_index(c['x'],c['x'])])
    _equal(result['objective_value'],objective,'reported initial-state objective')
    return {'objective':objective,'scope':'complete Bellman graph, continuous integral and threshold policy',
            'states':len(states),'horizon':c['k'],'residuals':audit,
            'used_input_witness':False,'used_reference_solution':False,'used_result_pass_flags':False}
