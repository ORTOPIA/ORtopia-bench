"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0045-REAL45-R3') != 'P0045-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    from decimal import Decimal
    model = json.loads(instance.read_bytes(), parse_float=Decimal)
    decisions = json.loads(solution.read_bytes(), parse_float=Decimal)['decisions']
    try:
        import hashlib
        if model['roster_file'] != 'row-groups.bin.gz':
            return {'passed': None, 'reason': 'Missing verified roster'}
        blob = instance.with_name('row-groups.bin.gz').read_bytes()
        if hashlib.sha256(gzip.decompress(blob)).hexdigest() != model['roster_sha256']:
            return {'passed': None, 'reason': 'Wrong roster digest'}
        model['_roster'] = blob
        value = audit45(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter, defaultdict
from decimal import Decimal as D
from fractions import Fraction as F
import gzip
EPS = D('1e-8')

def sequence(v, label, count=None):
    require(type(v) is list and (count is None or len(v) == count), label)
    return v

def require(test, label, *detail):
    if not test:
        raise ValueError(label + (' ' + repr(detail) if detail else ''))

def number(v, lo, hi, label):
    require(type(v) in (int, D) and lo <= v <= hi, label, v)
    return v

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def dec(v):
    if isinstance(v, F):
        return D(v.numerator) / v.denominator
    return D(v)

def audit45(x, d):
    data = gzip.decompress(x['_roster'])
    assert len(data) == x['roster']
    byday = [Counter(data[day::365]) for day in range(365)]
    codes = set(map(int, x['groups']))
    require(all((set(day) <= codes for day in byday)), 'Unknown cohort')
    rows = {}
    for r in sequence(d['intensities'], 'Group decisions'):
        q, day, vector = sequence(r, 'Intensity tuple', 3)
        integer(day, 0, 364, 'Calendar day')
        require(type(q) is int and byday[day][q] > 0 and ((q, day) not in rows), 'Invalid group', q, day)
        sequence(vector, 'Action count', x['J'])
        for z in vector:
            number(z, 0, 1 + EPS, 'Individual intensity')
        rows[q, day] = vector
    require(len(rows) == sum(map(len, byday)), 'Missing nonempty combination')
    residual = max(D(0), max((sum(row) - x['M_i'] for row in rows.values())))
    total = D(0)
    tags = defaultdict(list)
    for k, p in enumerate(x['policy']):
        if 'roster_codes' in p:
            for code in p['roster_codes']:
                tags['c', code].append(k)
        else:
            tags['d', p['zero_based_calendar_day']].append(k)
    sizes = Counter()
    metrics = [[D(0)] * (x['J'] + 2) for p in x['policy']]
    for (q, day), z in rows.items():
        cohort = x['groups'][str(q)]
        persons = byday[day][q]
        members = tags['c', q] + tags['d', day]
        require(len(set(members)) == len(members) == 3, 'Policy membership', q, day)
        for k in members:
            sizes[k] += persons
        for j, amount in enumerate(z):
            mass = persons * amount
            total += mass * dec(F(cohort['benefit'][j]))
            for k in members:
                metrics[k][j] += mass
                metrics[k][-2] += mass * cohort['impact'][j]
                metrics[k][-1] += mass * cohort['resource'][j]
    averages = []
    for k, g in enumerate(x['policy']):
        require(sizes[k] == g['size'] > 0, 'Policy population', k)
        row = metrics[k]
        for (low, high), actual in zip(g['exposure'] + [g['budget']], row[:-2] + row[-1:]):
            residual = max(residual, low - actual, actual - high)
        averages.append([s / sizes[k] for s in row[:-1]])
    count = 0
    for idx, column in enumerate(zip(*averages)):
        label = 'exposure' if idx < x['J'] else 'impact'
        factor = D(x['lambda_exposure'] if label == 'exposure' else x['gamma_impact'])
        limit = D(x['gap_' + label])
        for i, first in enumerate(column):
            for j, second in enumerate(column):
                if i != j:
                    residual = max(residual, first - factor * second - limit)
                    count += 1
    require(residual <= EPS, 'Policy residual', residual)
    return total
