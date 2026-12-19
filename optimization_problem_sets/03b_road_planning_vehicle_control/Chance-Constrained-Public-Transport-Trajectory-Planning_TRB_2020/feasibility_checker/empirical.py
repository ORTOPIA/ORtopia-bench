"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0476-TriMet72-coupled-forecast-v2') != 'P0476-TriMet72-coupled-forecast-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
STAGES = (5, 7, 9, 11)

def fail_if(bad, msg):
    if bad:
        raise ValueError(msg)

def array(xs, n, msg, lo=None, hi=None):
    fail_if(type(xs) != list or len(xs) != n, msg + ' length')
    if lo is not None:
        fail_if(any((type(x) != int or not lo <= x <= hi for x in xs)), msg + ' integer domain')

def evaluate(d, s):
    U = s['speed_mm_s']
    off = d['step_offsets']
    cap = int(F(d['control_cap']) * 1000)
    array(U, off[-1], 'speed_mm_s', 0, cap)
    history_rows = 0
    largest = 0
    active = 0
    for i in range(5, 15):
        start = off[i - 1]
        n = off[i] - start
        stride = 1
        while stride < n:
            for h in range(n):
                if h // stride % 9 == 8:
                    continue
                diff = abs(U[start + h] - U[start + h + stride])
                fail_if(diff > d['sensitivity_mm_s'], f'sensitivity step={i} history={h} stride={stride}')
                history_rows += 1
                largest = max(largest, diff)
                active += int(diff == d['sensitivity_mm_s'])
            stride *= 9
    low, high = (1000 * (F(d['length']) - 2), 1000 * (F(d['length']) + 2))
    banned = {int(k): [F(x) * 1000 for x in endpoints] for k, endpoints in d['forbidden_m'].items()}
    ref = [1000 * F(d['length']) * (3 * F(i, 15) ** 2 - 2 * F(i, 15) ** 3) for i in range(16)]
    D = math.lcm(*(f.denominator for f in ref))
    trajectory = [int(f * D) for f in ref]
    states = [(0, 0, 40000, 1)]
    total = 0
    k = 0
    for i in range(1, 16):
        advance = i in STAGES
        k += advance
        nxt = []
        for x, v, z, p in states:
            for n in range(9) if advance else (None,):
                Z = (3 * z + 70000 * n) // 10 if advance else z
                P = p * d['minute_counts'][n] if advance else p
                j = len(nxt)
                u = U[off[i - 1] + j] if i < 15 else 0
                pos = x + 2 * v
                fail_if(abs(u - v) * 80000 > 3800 * 80000 - 600 * Z, f'slew step={i} prefix={j}')
                if i in banned:
                    lo, hi = banned[i]
                    fail_if(lo < pos < hi, f'signal step={i} prefix={j}')
                if i == 15:
                    fail_if(not low < pos < high, f'terminal prefix={j}')
                total += P * 59 ** (4 - k) * (160000 * (pos * D - trajectory[i]) ** 2 + (80000 + Z) * (u * D) ** 2)
                nxt.append((pos, u, Z, P))
        states = nxt
    fail_if(sum((x[3] for x in states)) != 59 ** 4, 'mass')
    cost = F(total, 320000 * D ** 2 * 1000000 * 59 ** 4)
    n = 9 ** 4
    return dict(objective=round(float(cost), 9))

def _candidate_score(d, v):
    return evaluate(d, v)['objective']
