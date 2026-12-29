"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0169-Carville-four-full-weeks') != 'P0169-Carville-four-full-weeks':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0169(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

class Invalid(Exception):
    pass

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

def integer(v):
    t = num(v)
    ck(abs(round(t) - t) < 1e-06, 'nonintegral control')
    return round(t)

def eq(u, v, msg='balance', tol=1e-06):
    x, y = (num(u), num(v))
    ck(abs(x - y) <= tol + 1e-10 * abs(y), msg)

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

def between(v, l, h, msg='range', eps=1e-06):
    ck(num(l) - eps <= num(v) <= num(h) + eps, msg)

def g0169(x, d):

    def val(k, *a):
        b = ','.join(map(str, a))
        return num(d[k][b] if k in d else d[k + '[' + b + ']'])

    def verify(names, v, *a):
        for k in names.split():
            if k in d or k + '[' + ','.join(map(str, a)) + ']' in d:
                eq(val(k, *a), v, k)
    shift = int('FP[1,1,0]' not in d)
    total = 0
    H = [16, 8]
    b = num(x['b'])
    ck(x['a'] in [0,'0'] and not x['other_fuels'] and not x['all_initial_gas_long_positions'] and not x['all_other_power_forward_limits_and_prices'], 'portfolio domain')
    ck(len(x['periods']) == 4 and len(x['U0']) == 4 and len(x['available']) == len(x['forced']) == 40, 'horizon')
    ck(all(v in (0,1) for a in ('available','forced','U0') for v in x[a]),'binary boundary')
    ck(x['L'] == 2 and x['l'] == 2 and num(x['alpha']) >= 0,'commitment and liquidity domain')
    for a in x['periods']:
        ck(len(a['blocks']) == 10 and [r['H'] for r in a['blocks']]==H*5, 'hours')
        ck(all(a['blocks'][i]['date']==a['blocks'][i+1]['date'] for i in range(0,10,2)), 'days')
    for t, p in enumerate(x['periods'], 1):
        start = list(map(num, p['initial_short']))
        caps = list(map(num, p['additional_strip_sale_cap']))
        gas = outlay = 0
        sales = [0, 0]
        pay = []
        for i in range(1, t + 1):
            g = val('FG', i, t)
            ck(g >= -1e-06, 'fuel trade')
            gas += g
            eq(val('YG', i, t), gas, 'fuel balance')
            outlay += num(x['PG'][f'{i},{t}']) * g
            for e in range(2):
                a = (i, t, e + shift)
                s = -val('FP', *a)
                between(s, 0, caps[e] if i == t else 0, 'power trade')
                sales[e] += s
                h = start[e] + sales[e]
                eq(val('YP', *a), -h, 'forward position')
                verify('FP_long FPL FP_long_trade', 0, *a)
                verify('FP_short FPS FP_short_trade', s, *a)
                verify('YP_long YPL YP_long_holding', 0, *a)
                verify('YP_short YPS YP_short_holding', h, *a)
        for e in range(2):
            pay.append(-5 * H[e] * num(p['strip_prices'][e]) * sales[e])
            eq(val('ZP', t, e + shift), pay[e], 'power payment')
        eq(val('ZG', t), outlay, 'gas payment')
        for e in range(2):
            # All prior delivery trades and all long trades have zero bounds.
            stock = sum(num(a['initial_short'][e]) for a in x['periods'][t-1:])
            between(sales[e],0,num(x['alpha'])*stock,'joint weekly liquidity (7)')
            between(start[e]+sales[e],0,start[e]+caps[e],'forward holding upper')
        profit = []
        cons = 0
        ids = lambda k: (t, k) if 'U[1,1]' in d else (t, k, 1) if 'U[4,10,1]' in d else (1, t, k)
        us = [integer(val('U', *ids(k))) for k in range(1, 11)]
        for j, row in enumerate(p['blocks']):
            k = j + 1
            u = us[j]
            g = val('G', *ids(k))
            e = j % 2
            ck(u in (0, 1) and u <= min(x['available'][10 * (t - 1) + j], x['forced'][10 * (t - 1) + j]), 'availability')
            between(g, u * num(x['q']), u * num(x['Q']), 'generation')
            if k < 10:
                prev = us[j - 1] if j else x['U0'][t - 1]
                ck(u - prev <= us[k] and prev - u <= 1 - us[k], 'min up/down')
            demand = num(row['D'])
            spot = demand - g + start[e] + sales[e]
            eq(val('SP', t, k), spot, 'power balance')
            eq(val('TG', t, k), g, 'generation total')
            verify('GasUse gas_use SG', b * g, t, k)
            verify('CoalUse NuclearUse coal_use nuclear_use SC SN', 0, t, k)
            eq(val('C', t, k), outlay / 10, 'fuel cost')
            cons += b * g
            profit.append((demand * num(x['P']) - spot * num(row['PS'])) * H[e] - outlay / 10)
        eq(gas, cons, 'gas consumed')
        obj = sum(profit) - sum(pay)
        ck(obj >= num(p['PT']) - 1e-06, 'margin')
        verify('profit',obj,t)
        for j,u in enumerate(profit,1):verify('contribution',u,t,j)
        total += obj
        for j in range(0, 10, 2):
            ck(sum(profit[j:j + 2]) - sum(pay) / 5 >= -num(x['ML']) - 1e-06, 'daily margin')
    return total
