"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0455-OMIE-bid-depth-and-hedging') != 'P0455-OMIE-bid-depth-and-hedging':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0455(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
EPS = 1e-07

class Violated(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def close(a, b, k='equality', tol=EPS):
    req(abs(n(a) - n(b)) <= tol + 1e-10 * abs(n(b)), k)

def c0455(x, d):
    B, c, xi = [n(x[k]) for k in ('cash', 'cost', 'xi')]
    lam = n(d['retailer_lambda'])
    req(lam >= 0, 'negative multiplier')
    by = {v['price_cents']: v for v in x['states']}
    N = sum((t['frequency'] for t in by.values()))
    exp = []
    G = []
    val = []
    for r in d['menu']:
        k = r['signal']
        req(k in by, 'unknown or repeated signal')
        state = by.pop(k)
        a = n(state['conditional_A'])
        prob = state['frequency'] / N
        w, q, p, h = [n(r[k]) for k in ('wholesale', 'quantity', 'payment', 'hedge')]
        req(min(w, q, p) >= -EPS, 'negative price, quantity, or payment')
        close(q, max(0, a - w * (1 + lam)) / (2 * xi), 'response')
        close(p, w * q, 'payment')
        req(p <= B + h + EPS + abs(p) * 1e-10, 'insufficient contingent budget')
        exp.append(prob * w * q)
        G.append(prob * h)
        val.append(prob * (w - c) * q)
    req(not by, 'missing signals')
    req(math.fsum(exp) <= B + EPS and abs(math.fsum(G)) <= EPS, 'budget or hedge balance')
    return math.fsum(val)
