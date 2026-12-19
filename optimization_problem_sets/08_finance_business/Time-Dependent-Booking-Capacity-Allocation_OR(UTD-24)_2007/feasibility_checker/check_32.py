"""Pure mathematical solution checks. No optimizer, reference answer, or trusted result flags.
Selected validation/residual functions retained from the reviewed solver.
Source SHA256: 21ca79cbfc1f1a08d9e767760c2d56f3ab49c1b2e4c553c9af8cb22de2958d06
"""
import math
import itertools
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from types import SimpleNamespace
CACHE_ATOL = 1e-10

CACHE_RTOL = 1e-10

CHECK_TOL = 1e-7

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

class _PrimalObservations:
    def __init__(self,values,objective):self.values=values;self.ObjVal=objective
    def getAttr(self,name):
        _need(name=='X','unexpected observation attribute');return self.values

class _DualObservations:
    def __init__(self,objective):self.ObjVal=objective
    def getAttr(self,name,values):
        _need(name=='X','unexpected observation attribute');return values

def checked_single_booking(data,result):
    import base64,hashlib,math,zlib
    import numpy as np
    t=data['tau']
    key=data['p'];seed=data['metadata']['seed']
    _need(data['m']==1 and data['n']==2 and data['A']==[[1,1]] and data['c']==[1] and data['f'][1]>data['f'][0]>0,'Single inventory specification')
    _need(key=={'encoding':'shake256_u8_pairs_v1','seed':seed,'denominator':1048576},'Arrival encoding')
    raw=hashlib.shake_256(('booking-arrivals:'+str(seed)).encode()).digest(2*t)
    eta=np.frombuffer(raw,dtype=np.uint8).reshape(t,2)
    p=(1+eta[:,0]%6)/1048576.;q=(2+eta[:,1]%8)/1048576.
    def masks(text):
        packed=base64.b64decode(text,validate=True)
        decomp=zlib.decompressobj()
        raw=decomp.decompress(packed,t+1)
        _need(decomp.eof and not decomp.unused_data and len(raw)==t,'A complete single offer for every period')
        val=np.frombuffer(raw,dtype=np.uint8)
        _need(np.all(val<=3),'Invalid offer')
        return val
    x=result['variables']
    low,high=map(float,data['f'])
    if x.get('encoding')=='occupancy_and_affine_continuation_by_offer':
        acts=masks(x['masks'])
        offered_p=p*((acts&1)!=0);offered_q=q*((acts&2)!=0)
        mass=np.empty(t);mass[0]=1.;mass[1:]=np.cumprod((1-offered_p-offered_q)[:-1])
        _need(mass.min()>=0. and mass.max()<=1.,'All state/action masses nonnegative')
        # The occupied state carries its full mass at the submitted offer.
        # The empty state carries its complementary mass with no offered product.
        primal=float(np.dot(mass,offered_p*low+offered_q*high))
        dmask=masks(x['dual_masks']) if 'dual_masks' in x else acts
        V=np.zeros(t+1);theta=np.zeros(t+1)
        rp=p*((dmask&1)!=0);rq=q*((dmask&2)!=0)
        for i in range(t-1,-1,-1):
            V[i]=rp[i]*low+rq[i]*high+(1.-rp[i]-rq[i])*V[i+1]
    else:
        # Canonical original P1 and D1 decision records also remain admissible.
        rows=x['X'];_need(len(rows)==5*t-1,'Complete original P1 coordinate list')
        pos=0;primal=0.;old_mass=1.
        for i in range(t):
            at=0.;total=0.;next_mass=0.
            states=(1,) if i==0 else (0,1)
            idx=0
            for stored in states:
                for a,b in (((0,0),(0,1),(1,0),(1,1)) if stored else ((0,0),)):
                    rec=rows[pos];pos+=1
                    _need((rec['t'],rec['pair_index'],rec['r'],rec['u'])==(i+1,idx,[stored],[a,b]),'Ordered original P1 index')
                    idx+=1
                    amount=_number(rec['value']);_need(amount>=-1e-8,'Negative original primal')
                    total+=amount;at+=stored*amount
                    next_mass+=(stored-a*p[i]-b*q[i])*amount
                    primal+=amount*(a*p[i]*low+b*q[i]*high)
            _need(abs(at-old_mass)<=1e-7 and abs(total-1.)<=1e-7,'Moment and normalization rows')
            old_mass=next_mass
        record=result['solver_metadata']['paired_D1']
        theta=np.r_[np.asarray(record['variables']['theta'],dtype=float),0.]
        V=np.r_[np.asarray(record['variables']['V'],dtype=float).reshape(t),0.]
        _need(len(theta)==t+1 and np.isfinite(V).all() and np.isfinite(theta).all(),'Complete finite affine dual')
        _equal(float(record['objective_value']),float(theta[0]+V[0]),'D1 objective',atol=1e-7)
    future=V[1:]
    shift=theta[:-1]-theta[1:]
    _need(np.min(shift[1:],initial=0.)>=-1e-7,'All empty-state dual rows')
    for a,b in ((0,0),(1,0),(0,1),(1,1)):
        rhs=a*p*(low-future)+b*q*(high-future)
        _need(np.all(shift+V[:-1]-future >= rhs-1e-7),'Original D1 offer row')
    dual=float(theta[0]+V[0])
    _equal(primal,_number(result['objective_value']),'P1 revenue',atol=2e-7)
    _need(primal<=dual+2e-7,'P1/D1 weak duality')
    return dict(objective=primal,dual=dual,absolute_gap=abs(dual-primal),complete_primal_rows=2*t,complete_dual_rows=5*t-1)


def _check(data,result):
    if isinstance(data.get('p'),dict):return checked_single_booking(data,result)
    d=validate_instance(_decimalize(data),0,{})
    entries=result['variables']['X'];array(entries,d['N'],'P1.X')
    values=[];pos=0
    for t in range(d['tau']):
        for k,(r,u) in enumerate(pairs(d,t)):
            item=entries[pos];pos+=1
            _need(item.get('t')==t+1 and item.get('pair_index')==k and
                  item.get('r')==list(r) and item.get('u')==list(u),'P1 complete canonical indices mismatch')
            values.append(_number(item['value']))
    pobj=_number(result['objective_value']); pmd={}
    extract_primal(_PrimalObservations(values,pobj),d,pmd)
    pcheck=pmd['independent_solution_checks']
    _need(pcheck['within_reported_tolerance'],'P1 mass/moment/nonnegative constraints fail')
    _equal(pobj,pcheck['recomputed_objective'],'P1 objective',atol=1e-7)
    # paired_D1 carries actual variables, not a validation label.
    dual=result['solver_metadata']['paired_D1'];dv=dual['variables']
    theta=[_number(v) for v in array(dv['theta'],d['tau'],'D1.theta')]
    V=[[_number(v) for v in array(row,d['m'],'D1.V row')]
       for row in array(dv['V'],d['tau'],'D1.V')]
    dobj=_number(dual['objective_value']);dmd={}
    extract_dual(_DualObservations(dobj),theta,V,d,dmd)
    dcheck=dmd['independent_solution_checks']
    _need(dcheck['within_reported_tolerance'],'D1 Bellman inequalities fail')
    _equal(dobj,dcheck['recomputed_objective'],'D1 objective',atol=1e-7)
    gap=dobj-pobj;scale=max(1.,abs(pobj),abs(dobj))
    _need(gap>=-CHECK_TOL*scale,'weak duality violated beyond numerical tolerance')
    return {'objective':pobj,'scope':'complete P1 masses/moments and separate D1 inequalities',
            'P1':pcheck,'D1':dcheck,'D1_objective':dobj,'D1_minus_P1':gap,
            'primal_dual_gap_within_tolerance':abs(gap)<=CHECK_TOL*scale,
            'used_reference_solution':False,'used_result_pass_flags':False}
