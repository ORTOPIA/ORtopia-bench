"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0179-BTS-NEXT-SERVICE') != 'P0179-BTS-NEXT-SERVICE':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check_P0179(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Unchanged fleet without swaps, including timing, fuel and emissions', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

class Unknown(Exception):
    pass

class Invalid(Exception):
    pass

def require(c, label):
    if not c:
        raise Invalid(label)

def number(x):
    if type(x) not in (int, float, str) or len(str(x)) > 100:
        raise Unknown('non-scalar')
    n = float(F(str(x)))
    known(math.isfinite(n), 'non-finite')
    return n

def near(x, y, eps=1e-06):
    return abs(x - y) <= eps

def known(c, label):
    if not c:
        raise Unknown(label)

def check_P0179(x, d):
    legs = x['legs']
    fleets = x['aircraft']

    def coord(i):
        return str(i) if 'A[0]' in d else f'f_{i}' if 'A[f_0]' in d else f'f_{i}_{i}' if 'A[f_0_0]' in d else f"f_{i}_{legs[i]['original']}"
    pathkeys = {v: f'f_{n}_{j}' for n, path in enumerate(x['paths']) for j, v in enumerate(path['legs'])}
    single = 'z[f_0_0]' in d
    edges = [[] for i in legs]
    succ = {}
    zbase = 0
    znew = 0
    delays = 0
    nextturn = []
    for path in x['paths']:
        for it, i in enumerate(path['legs']):
            j = path['legs'][it + 1] if it + 1 < len(path['legs']) else None
            succ[i] = (j, legs[j]['dep'] if j != None else path['next_dep'])
    for i, j, cost in x['swap_pairs']:
        for k, l in ((i, j), (j, i)):
            key = f'x[{coord(k)},{coord(l)}]'
            if key not in d:
                key = f'x[{pathkeys[k]},{pathkeys[l]}]'
            known(d[key] == 0, 'nonzero swap branch')
            edges[k].append(l)
    for i, r in enumerate(legs):
        orig = r['original']
        label = coord(i)
        for k in range(len(fleets)):
            key = f'f_{i}_{k}' if single else f'{label},{k}'
            vals = [float(d[f'{tag}[{key}]']) for tag in ('z', 'ell', 'v', 't', 'q', 'U', 'R', 'H', 'B')]
            known(all(map(math.isfinite, vals)), 'non-finite')
            if orig != k:
                require(max(map(abs, vals)) <= 1e-06, 'inactive fleet must have zero speed, delay and fuel')
                continue
            z, w, v, t, q, u, rr, h, b = vals
            dist = r['dist']
            tb = r['base_time']
            base = dist / tb
            require(near(z, 1) and -1e-06 <= w <= x['delay_cap'] + 1e-06 and (base - 1e-06 <= v <= base * x['upper_speed_factor'] + 1e-06), 'fleet, delay or speed')
            c = fleets[k]['coeff']
            basefuel = dist * (c[0] * base ** 2 + c[1] * base + c[2] / base ** 2 + c[3] / base ** 3)
            newfuel = dist * (c[0] * u + c[1] * v + c[2] * rr + c[3] * h)
            require(max((abs(a) for a in (t * v - dist, v * q - 1, u - v * v, rr - q * q, h - q ** 3, newfuel - b))) <= 1e-05, 'fuel or reciprocal identities')
            A = number(d[f'A[{label}]'])
            D = number(d[f'D[{label}]'])
            spill = number(d[f's[{label}]'])
            require(near(A, w + t - tb) and near(D, max(0, A)) and near(spill, 0), 'arrival, delay or spill')
            if r['observed_dep_delay'] >= x['disruption_threshold_minutes']:
                require(near(number(d[f'ell_scalar[{label}]']), r['observed_dep_delay']), 'disruption data')
            nextturn.append((w, t))
            delays += D
            zbase += basefuel
            znew += newfuel
    require(znew <= zbase * (1 + x['extra_emissions_cap_fraction']) + 1e-05, 'emission limit')
    for i, r in enumerate(legs):
        j, dep = succ[i]
        dep += nextturn[j][0] if j != None else 0
        for k in [i] + edges[i]:
            w, t = nextturn[k]
            r2 = legs[k]
            rhs = dep if r2['original'] == r['original'] else r2['arr'] + x['delay_cap'] + x['turn_minutes']
            require(r2['dep'] + x['turn_minutes'] + r2['noncruise'] + w + t <= rhs + 1e-06, 'turnaround')
    m = x['fuel_price'] + x['kappa'] * x['carbon_price']
    return delays * x['delay_price'] + m * (znew - zbase)
