"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0035-REAL45-R3') != 'P0035-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0035(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction

def ck(v):
    assert math.isfinite(v) and v <= 2e-06, 'constraint violation'

def f(z):
    return float(Fraction(z))

def eq(a, b):
    ck(abs(a - b))

def box(v, a=0, b=None):
    ck(a - v)
    if b != None:
        ck(v - b)

def P0035(x, z):
    dt = f(x['hours_per_slot'])
    eta = f(x['efficiency_charge'])
    ed = f(x['efficiency_discharge'])
    E = x['initial_kWh']
    n = x['K']
    assert x['terminal_window_slots'] == n and x['activation_budget_slots'] == 1
    a = [0.0]
    b = [0.0]
    tl = th = 0.0
    o = 0.0
    for j in range(n):
        v = z['baseline_kW'][j]
        r = z['reserve_kW'][j]
        cap = x['rated_kW'] * x['connected'][j]
        box(v)
        box(r)
        box(r + v, 0, cap)
        box(r - v, -cap, cap)
        E += dt * (eta * v - f(x['driver_kW'][j]))
        eq(E, z['net_kWh'][j])
        loss = max(eta * r, r / ed - (1 / ed - eta) * v)
        box(z['loss'][j], loss)
        i = max(0, j + 1 - x['rolling_window_slots'])
        a.append(max(a[-1], a[i] + eta * r))
        b.append(max(b[-1], b[i] + loss))
        box(E + dt * a[-1], x['lower_kWh'], x['upper_kWh'])
        box(E - dt * b[-1], x['lower_kWh'], x['upper_kWh'])
        th = max(th, eta * r)
        tl = max(tl, loss)
        o += dt * (v * f(x['power_price'][j]) - r * f(x['forecast_reserve_price'][j]))
    T = f(x['terminal_penalty_EUR_per_kWh']) * max(E + dt * th - x['target_kWh'], x['target_kWh'] - E + dt * tl, 0)
    eq(T, z['terminal_penalty_EUR'])
    return o + T
