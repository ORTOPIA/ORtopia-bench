#!/usr/bin/env python3
"""04_instance_generator.py: deterministic, self-contained MILP instance generator.

Uses only the Python standard library. Feasibility is established by evaluating an
explicit assignment against every constraint of the unchanged supplied model;
no optimizer, relaxation, or additional model constraint is used.
"""
import argparse
import hashlib
import json
import math
import os
import random
from pathlib import Path


DESIGNS = [
    ('small', 2, 3, 4), ('small', 3, 4, 8), ('small', 4, 5, 10),
    ('medium', 5, 7, 14), ('medium', 6, 10, 18),
    ('medium', 8, 12, 22), ('medium', 9, 15, 26),
    ('large', 10, 18, 30), ('large', 12, 24, 36),
    ('large', 15, 30, 44),
]
FAMILIES = ('FP', 'YP', 'FP_plus', 'FP_minus', 'YP_plus', 'YP_minus',
            'FG', 'YG', 'SP', 'ZP', 'ZG', 'G', 'TG', 'SG', 'SC', 'SN', 'C', 'U')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def count_variables(T, J, n):
    return 14 * (T * (T + 1) // 2) + 3 * T + (6 + 2 * n) * sum(J)


def band(N):
    return 'small' if N <= 1000 else ('medium' if N <= 10000 else 'large')


def primary_data(r, T, n, base):
    """Choose all model-driving inputs before constructing any decisions."""
    J = [base + t % 3 for t in range(T)]
    ids = ['g%03d' % (i + 1) for i in range(n)]
    # A partition is a generator policy, not a restriction added to the model.
    order = list(ids)
    r.shuffle(order)
    sets = {'I': ids, 'Gas': order[0::3], 'Coal': order[1::3],
            'Nuc': order[2::3], 'days': []}
    peak = ['on', 'off'] + [r.choice(['on', 'off']) for _ in range(max(J) - 2)]
    dp, ds = {}, {}
    for t, m in enumerate(J):
        # Explicit synthetic day pairs; no implicit calendar interpretation.
        perm = list(range(1, m + 1))
        r.shuffle(perm)
        for k in range(0, m - 1, 2):
            d = 'd%02d_%03d' % (t + 1, k // 2 + 1)
            sets['days'].append(d)
            dp[d], ds[d] = t + 1, perm[k:k + 2]
    Q = [r.uniform(8, 30) for _ in ids]
    q = [v * r.uniform(0.18, 0.38) for v in Q]
    capacity = sum(Q)
    a = {i: r.uniform(0.08, 0.55) for i in ids}
    b = {}
    for fuel, lo, hi in [('Gas', 5, 14), ('Coal', 12, 32), ('Nuc', 8, 20)]:
        for i in sets[fuel]:
            b[i] = r.uniform(lo, hi)
    D, PS = [], []
    price_level = [r.uniform(58, 82) for _ in range(T)]
    for t, m in enumerate(J):
        demand, spot = [], []
        for j in range(m):
            on = peak[j] == 'on'
            load = r.uniform(0.61, 0.91) + (0.05 if on else -0.04)
            demand.append(capacity * load)
            spot.append(max(28.0, price_level[t] + (13 if on else -8)
                            + 12 * math.sin(2 * math.pi * j / m)
                            + r.uniform(-17, 17)))
        D.append(demand)
        PS.append(spot)
    P = r.uniform(83, 96)
    PP, PG = [], []
    bounds = {k: [] for k in ('FP_plus', 'FP_minus', 'YP_plus', 'YP_minus')}
    YL = [[capacity * r.uniform(0.025, 0.075) for _ in range(2)] for _ in range(T)]
    YS = [[capacity * r.uniform(0.01, 0.04) for _ in range(2)] for _ in range(T)]
    for s in range(T):
        erow, grow = [], []
        br = {k: [] for k in bounds}
        for t in range(s, T):
            erow.append([max(20, price_level[t] + premium + r.uniform(-14, 14)
                             + 0.6 * (t - s)) for premium in (10, -6)])
            grow.append(r.uniform(20, 38) + 0.3 * (t - s))
            br['FP_plus'].append([capacity * r.uniform(0.025, 0.085) for _ in range(2)])
            br['FP_minus'].append([capacity * r.uniform(0.02, 0.07) for _ in range(2)])
            br['YP_plus'].append([YL[t][e] + capacity * r.uniform(0.16, 0.40) for e in range(2)])
            br['YP_minus'].append([YS[t][e] + capacity * r.uniform(0.12, 0.32) for e in range(2)])
        PP.append(erow)
        PG.append(grow)
        for k in bounds:
            bounds[k].append(br[k])
    W, varpi = [], []
    for _ in ids:
        scheduled, forced = [], []
        for m in J:
            w = [1] * m
            if r.random() < 0.65:
                start = r.randrange(m)
                for j in range(start, min(m, start + r.randint(1, 4))):
                    w[j] = 0
            scheduled.append(w)
            forced.append([int(r.random() >= 0.035) for _ in range(m)])
        W.append(scheduled)
        varpi.append(forced)
    revenue = [sum(D[t][j] * P * (16 if peak[j] == 'on' else 8)
                   for j in range(J[t])) for t in range(T)]
    gas_intercept = sum(a[i] for i in sets['Gas'])
    return {
        'T': T, 'J': J, 'sets': sets,
        'mappings': {'peak_status': peak, 'day_period': dp, 'day_segments': ds},
        'H': [16, 8], 'P': P, 'alpha': r.uniform(0.22, 0.68),
        'D': D, 'PS': PS, 'PP': PP, 'PG': PG,
        'PT': [v * r.uniform(0.16, 0.30) for v in revenue],
        'ML': r.uniform(0.015, 0.045) * sum(revenue) / sum(J) * 2,
        'CP': [r.uniform(20, 35) for _ in range(T)],
        'NP': [r.uniform(8, 16) for _ in range(T)],
        'q': q, 'Q': Q, 'L': [r.randint(1, 3) for _ in ids],
        'l': [r.randint(1, 3) for _ in ids],
        'fuel': {'a': a, 'b': b}, 'W': W, 'varpi': varpi,
        'initial': {'YL': YL, 'YS': YS,
                    'YG': [J[t] * gas_intercept * r.uniform(0.10, 0.55) for t in range(T)],
                    'U': [[r.randint(0, 1) for _ in range(T)] for _ in ids]},
        'bounds': bounds,
    }


def witness(x, r):
    """Build a dispatch after the full input, including targets, has been drawn."""
    T, J, ids = x['T'], x['J'], x['sets']['I']
    v = {name: {} for name in FAMILIES}
    for i in range(len(ids)):
        for t, m in enumerate(J):
            u = [0] * m
            # Shutdown at segment 1 if initially on, then respect its down time.
            j = x['l'][i] if x['initial']['U'][i][t] else 0
            while j < m:
                if not (x['W'][i][t][j] and x['varpi'][i][t][j]):
                    j += 1
                    continue
                end = j
                while end < m and x['W'][i][t][end] and x['varpi'][i][t][end]:
                    end += 1
                # A startup near the boundary has only within-period obligations.
                if end - j >= x['L'][i] or end == m:
                    for k in range(j, end):
                        u[k] = 1
                    j = end + x['l'][i]
                else:
                    j = end + 1
            for j in range(m):
                key = (i, t, j)
                v['U'][key] = u[j]
                v['G'][key] = u[j] * (x['q'][i] + r.uniform(0.72, 0.96)
                                                   * (x['Q'][i] - x['q'][i]))
    pos = {identifier: i for i, identifier in enumerate(ids)}
    for t, m in enumerate(J):
        for j in range(m):
            v['TG'][t, j] = sum(v['G'][i, t, j] for i in range(len(ids)))
            for name, fuel in [('SG', 'Gas'), ('SC', 'Coal'), ('SN', 'Nuc')]:
                v[name][t, j] = sum(x['fuel']['a'][i] + x['fuel']['b'][i]
                                       * v['G'][pos[i], t, j] for i in x['sets'][fuel])
        needed = sum(v['SG'][t, j] for j in range(m)) - x['initial']['YG'][t]
        if needed < 0:
            return None
        cheapest = min(range(t + 1), key=lambda s: x['PG'][s][t - s])
        cumulative = x['initial']['YG'][t]
        for s in range(t + 1):
            v['FG'][s, t] = needed if s == cheapest else 0.0
            cumulative += v['FG'][s, t]
            v['YG'][s, t] = cumulative
            for e in range(2):
                k = (s, t, e)
                v['FP_plus'][k] = v['FP_minus'][k] = v['FP'][k] = 0.0
                v['YP_plus'][k] = x['initial']['YL'][t][e]
                v['YP_minus'][k] = x['initial']['YS'][t][e]
                v['YP'][k] = v['YP_plus'][k] - v['YP_minus'][k]
        v['ZG'][t,] = sum(x['PG'][s][t - s] * v['FG'][s, t] for s in range(t + 1))
        for e in range(2):
            v['ZP'][t, e] = 0.0
        for j in range(m):
            e = 0 if x['mappings']['peak_status'][j] == 'on' else 1
            v['SP'][t, j] = x['D'][t][j] - v['TG'][t, j] - v['YP'][t, t, e]
            v['C'][t, j] = (v['ZG'][t,] / m + x['NP'][t] * v['SN'][t, j]
                             + x['CP'][t] * v['SC'][t, j])
    return v


def check_witness(x, v):
    """Independent numerical evaluation of all declared equations and domains."""
    T, J, ids = x['T'], x['J'], x['sets']['I']
    violations, residuals, slacks = [], [], []
    def eq(a, b):
        residuals.append(abs(a - b))
        violations.append(abs(a - b))
    def le(a, b):
        slacks.append(b - a)
        violations.append(max(0.0, a - b))
    def previous(name, s, t, e):
        if s:
            return v[name][s - 1, t, e]
        return x['initial']['YL' if name == 'YP_plus' else 'YS'][t][e]
    for name in FAMILIES:
        for value in v[name].values():
            require(math.isfinite(value), 'Nonfinite witness')
            if name in ('FG', 'YG', 'FP_plus', 'FP_minus', 'YP_plus', 'YP_minus'):
                le(0, value)
    for name in x['bounds']:
        for (s, t, e), value in v[name].items():
            le(value, x['bounds'][name][s][t - s][e])
    for s in range(T):
        for t in range(s, T):
            for e in range(2):
                k = s, t, e
                eq(v['FP'][k], v['FP_plus'][k] - v['FP_minus'][k])
                eq(v['YP'][k], v['YP_plus'][k] - v['YP_minus'][k])
                for trade, holding in [('FP_plus', 'YP_plus'), ('FP_minus', 'YP_minus')]:
                    eq(v[holding][k], previous(holding, s, t, e) + v[trade][k])
                old = v['YG'][s - 1, t] if s else x['initial']['YG'][t]
                eq(v['YG'][s, t], old + v['FG'][s, t])
        for e in range(2):
            for trade, holding in [('FP_plus', 'YP_plus'), ('FP_minus', 'YP_minus')]:
                le(sum(v[trade][s, t, e] for t in range(s, T)),
                   x['alpha'] * sum(previous(holding, s, t, e) for t in range(s, T)))
    margins, profits = {}, []
    pos = {identifier: i for i, identifier in enumerate(ids)}
    for t, m in enumerate(J):
        for e in range(2):
            eq(v['ZP'][t, e], m / 2 * sum(x['PP'][s][t - s][e] * x['H'][e]
                                            * v['FP'][s, t, e] for s in range(t + 1)))
        eq(v['ZG'][t,], sum(x['PG'][s][t - s] * v['FG'][s, t] for s in range(t + 1)))
        eq(v['YG'][t, t], sum(v['SG'][t, j] for j in range(m)))
        for j in range(m):
            e = 0 if x['mappings']['peak_status'][j] == 'on' else 1
            eq(v['YP'][t, t, e] + v['SP'][t, j] + v['TG'][t, j], x['D'][t][j])
            eq(v['TG'][t, j], sum(v['G'][i, t, j] for i in range(len(ids))))
            for name, fuel in [('SG', 'Gas'), ('SC', 'Coal'), ('SN', 'Nuc')]:
                eq(v[name][t, j], sum(x['fuel']['a'][i] + x['fuel']['b'][i]
                                         * v['G'][pos[i], t, j] for i in x['sets'][fuel]))
            eq(v['C'][t, j], v['ZG'][t,] / m + x['NP'][t] * v['SN'][t, j]
                                      + x['CP'][t] * v['SC'][t, j])
            margins[t, j] = ((x['D'][t][j] * x['P'] - v['SP'][t, j] * x['PS'][t][j])
                              * x['H'][e] - v['C'][t, j])
        profits.append(sum(margins[t, j] for j in range(m)) - sum(v['ZP'][t, e] for e in range(2)))
        le(x['PT'][t], profits[-1])
    for i in range(len(ids)):
        for t, m in enumerate(J):
            for j in range(m):
                u, g = v['U'][i, t, j], v['G'][i, t, j]
                eq(u, round(u))
                le(0, u)
                le(u, 1)
                le(x['q'][i] * u, g)
                le(g, x['Q'][i] * u)
                le(u, x['W'][i][t][j])
                le(u, x['varpi'][i][t][j])
                old = v['U'][i, t, j - 1] if j else x['initial']['U'][i][t]
                for k in range(j + 1, min(j + x['L'][i], m)):
                    le(u - old, v['U'][i, t, k])
                for k in range(j + 1, min(j + x['l'][i], m)):
                    le(old - u, 1 - v['U'][i, t, k])
    daily = []
    for d in x['sets']['days']:
        t = x['mappings']['day_period'][d] - 1
        slack = (sum(margins[t, j - 1] for j in x['mappings']['day_segments'][d])
                 - 2 / J[t] * sum(v['ZP'][t, e] for e in range(2)) + x['ML'])
        daily.append(slack)
        le(0, slack)
    return {
        'passed': max(violations, default=0) <= 1e-7,
        'maximum_constraint_or_domain_violation': max(violations, default=0),
        'maximum_equality_residual': max(residuals, default=0),
        'scalar_checks': len(violations), 'absolute_tolerance': 1e-7,
        'objective_value_including_demand_revenue': sum(profits),
        'period_profit_slack_min': min(profits[t] - x['PT'][t] for t in range(T)),
        'daily_loss_slack_min': min(daily),
        'operating_binary_count': sum(v['U'].values()),
        'total_binary_count': len(v['U']),
    }


def shape_check(x):
    T, J, ids = x['T'], x['J'], x['sets']['I']
    require(type(T) is int and T >= 1 and len(J) == T, 'T/J')
    require(all(type(j) is int and j >= 1 for j in J), 'J domain')
    for key in ('I', 'Gas', 'Coal', 'Nuc', 'days'):
        a = x['sets'][key]
        require(len(a) == len(set(a)) and all(isinstance(i, str) and i for i in a), key)
    union = set()
    for fuel in ('Gas', 'Coal', 'Nuc'):
        require(set(x['sets'][fuel]) <= set(ids), 'Fuel membership')
        union.update(x['sets'][fuel])
    for key in ('a', 'b'):
        require(set(x['fuel'][key]) == union, 'Fuel keys')
    require(x['H'] == [16, 8], 'Fixed hours')
    p = x['mappings']['peak_status']
    require(len(p) == max(J) and set(p) <= {'on', 'off'}, 'Peak mapping')
    for key in ('day_period', 'day_segments'):
        require(set(x['mappings'][key]) == set(x['sets']['days']), 'Day keys')
    for d in x['sets']['days']:
        t = x['mappings']['day_period'][d]
        pair = x['mappings']['day_segments'][d]
        require(type(t) is int and 1 <= t <= T, 'Day period')
        require(len(pair) == 2 and len(set(pair)) == 2 and
                all(type(j) is int and 1 <= j <= J[t - 1] for j in pair), 'Day pair')
    def vector(a, n):
        require(isinstance(a, list) and len(a) == n, 'Vector shape')
    def ragged(a):
        vector(a, T)
        for t in range(T):
            vector(a[t], J[t])
    for key in ('D', 'PS'):
        ragged(x[key])
    for key in ('PT', 'CP', 'NP'):
        vector(x[key], T)
    for key in ('q', 'Q', 'L', 'l'):
        vector(x[key], len(ids))
    require(all(type(k) is int for key in ('L', 'l') for k in x[key]), 'Time integrality')
    for key in ('W', 'varpi'):
        vector(x[key], len(ids))
        for a in x[key]:
            ragged(a)
            require(all(type(k) is int and k in (0, 1) for row in a for k in row), 'Availability')
    for key in ('YL', 'YS'):
        vector(x['initial'][key], T)
        for row in x['initial'][key]:
            vector(row, 2)
            require(all(k >= 0 for k in row), 'Initial holding')
    vector(x['initial']['YG'], T)
    require(all(k >= 0 for k in x['initial']['YG']), 'Initial gas')
    vector(x['initial']['U'], len(ids))
    for row in x['initial']['U']:
        vector(row, T)
        require(all(type(k) is int and k in (0, 1) for k in row), 'Initial binary')
    for key, a in [('PP', x['PP']), ('PG', x['PG'])] + list(x['bounds'].items()):
        vector(a, T)
        for s, row in enumerate(a):
            vector(row, T - s)
            if key != 'PG':
                for leaf in row:
                    vector(leaf, 2)
                    if key not in ('PP', 'PG'):
                        require(all(k >= 0 for k in leaf), 'Negative supplied bound')
    def finite(a):
        if isinstance(a, dict):
            for value in a.values():
                finite(value)
        elif isinstance(a, list):
            for value in a:
                finite(value)
        elif isinstance(a, (int, float)):
            require(type(a) in (int, float) and math.isfinite(a), 'Nonfinite numeric data')
        else:
            require(isinstance(a, str), 'Unexpected leaf')
    finite(x)


def boundedness(x):
    """Compute a conservative finite absolute objective bound, without new caps."""
    pos = {i: k for k, i in enumerate(x['sets']['I'])}
    require(all(0 <= q <= Q for q, Q in zip(x['q'], x['Q'])), 'Generated capacity policy')
    fuel_max = {f: sum(abs(x['fuel']['a'][i]) + abs(x['fuel']['b'][i]) * x['Q'][pos[i]]
                       for i in x['sets'][f]) for f in ('Gas', 'Coal', 'Nuc')}
    total = 0.0
    for t, m in enumerate(x['J']):
        gas_cap = m * fuel_max['Gas']
        require(x['initial']['YG'][t] <= gas_cap, 'Initial gas exceeds finite consumption bound')
        zg = max(x['PG'][s][t - s] for s in range(t + 1)) * gas_cap
        c = zg / m + abs(x['NP'][t]) * fuel_max['Nuc'] + abs(x['CP'][t]) * fuel_max['Coal']
        for j in range(m):
            e = 0 if x['mappings']['peak_status'][j] == 'on' else 1
            holding = max(x['bounds']['YP_plus'][t][0][e], x['bounds']['YP_minus'][t][0][e])
            spot = abs(x['D'][t][j]) + holding + sum(x['Q'])
            total += (abs(x['D'][t][j] * x['P']) + spot * abs(x['PS'][t][j])) * x['H'][e] + c
        for e in range(2):
            total += m / 2 * x['H'][e] * sum(abs(x['PP'][s][t - s][e]) *
                      (x['bounds']['FP_plus'][s][t - s][e] + x['bounds']['FP_minus'][s][t - s][e])
                      for s in range(t + 1))
    require(math.isfinite(total) and total > 0, 'Finite nonzero objective envelope')
    return {'checked': True, 'conservative_absolute_objective_bound': total,
            'argument': 'Binary U and finite 0<=q<=Q bound G; affine fuel sums bound consumption. '
                        'Gas balance and nonnegative FG bound each purchase and holding by period maximum gas consumption. '
                        'Supplied component bounds bound all electricity trades/holdings. Balance bounds SP; '
                        'accounting equalities bound all costs and the objective. No additional solver bounds are needed.'}


def statistics(x):
    def summary(values):
        a = list(values)
        return {'min': min(a), 'max': max(a), 'nonzero': sum(k != 0 for k in a),
                'count': len(a), 'distinct': len(set(a))}
    return {'T': x['T'], 'generators': len(x['sets']['I']), 'J': x['J'],
            'segments': sum(x['J']), 'days': len(x['sets']['days']),
            'fuel_memberships': {k: len(x['sets'][k]) for k in ('Gas', 'Coal', 'Nuc')},
            'D': summary(k for row in x['D'] for k in row),
            'PS': summary(k for row in x['PS'] for k in row),
            'Q': summary(x['Q']), 'q': summary(x['q']),
            'fuel_a': summary(x['fuel']['a'].values()),
            'fuel_b': summary(x['fuel']['b'].values()),
            'W': summary(k for a in x['W'] for row in a for k in row),
            'varpi': summary(k for a in x['varpi'] for row in a for k in row)}


def generate(size, T, n, base, instance_id, seed):
    r = random.Random(seed)
    for attempt in range(1, 501):
        x = primary_data(r, T, n, base)
        shape_check(x)
        v = witness(x, r)
        if v is None:
            continue
        checked = check_witness(x, v)
        if not checked['passed']:
            continue
        N = count_variables(T, x['J'], n)
        require(band(N) == size, 'Scale band mismatch')
        require(sum(len(a) for a in v.values()) == N, 'Witness variable count')
        bound = boundedness(x)
        # Objective variation is established numerically at two feasible assignments.
        alternative = witness(x, r)
        alt_check = check_witness(x, alternative) if alternative is not None else None
        if not alt_check or not alt_check['passed']:
            continue
        difference = abs(checked['objective_value_including_demand_revenue'] -
                         alt_check['objective_value_including_demand_revenue'])
        if difference <= 1e-6:
            continue
        encoded = [[name, [[list(k), value] for k, value in v[name].items()]] for name in FAMILIES]
        digest = hashlib.sha256(json.dumps(encoded, separators=(',', ':'), allow_nan=False).encode()).hexdigest()
        x['metadata'] = {
            'instance_id': instance_id, 'size': size, 'scale': N, 'seed': seed, 'generator': 'code',
            'generation_validation': {
                'explicit_feasible_witness_constructed': True,
                'explicit_feasible_witness_numerically_checked': True,
                'validation_method': 'Direct evaluation of every declared scalar constraint, domain and supplied bound; no optimizer invoked.',
                'accepted_draw': attempt, 'rejected_complete_draws': attempt - 1,
                'witness': checked, 'witness_sha256': digest,
                'witness_recipe': 'Availability-run commitment with exact within-period minimum times; randomized interior dispatch; zero new electricity trades; gas purchased at cheapest contract date; remaining variables obtained from the exact accounting equations.',
                'second_feasible_witness_checked': True,
                'second_witness_objective': alt_check['objective_value_including_demand_revenue'],
                'absolute_feasible_objective_difference': difference,
                'finite_objective_boundedness': bound,
                'dimensions_and_numeric_statistics': statistics(x),
                'input_shapes_domains_and_finiteness_checked': True,
                'source_fixed_data_preserved': {'H': [16, 8], 'peak_order': ['on', 'off']},
                'formulation_selection': 'Experimental use is not established in the supplied source; use the complete directly solvable single-scenario affine-substituted MILP (1)-(24).',
                'generation_assumptions': [
                    'All distributions are synthetic generator policies, not claims about paper experiments or realism.',
                    'Positive demands and fuel coefficients, 0<q<Q, positive prices and alpha in [0.22,0.68] are chosen policies, not extra canonical domain restrictions.',
                    'Fuel sets are a randomized partition for these instances only. Intercepts apply even while off.',
                    'Segment statuses are global and non-alternating; day pairs are explicitly sampled within each period.',
                    'Durations are hours; electricity quantities use common power units and monetary prices per corresponding energy unit. Fuel coefficients denote consumption per segment, exactly without an added duration factor.',
                    'Demand follows installed capacity; spot prices vary by status and segment; electricity forwards vary around delivery price levels. Coal and nuclear slopes create dispatch tradeoffs with spot revenues.',
                    'Targets are sampled fractions of regulated demand revenue before constructing a witness; ML is a small positive fraction of average two-segment revenue. Neither is repaired after checking.',
                    'Four component bounds are primary position/trade limits proportional to installed capacity, not implementation big-M constants. Their draws are not enlarged for feasibility.',
                    'Availability, per-period initial commitments, minimum times, initial holdings, prices and targets are all drawn before witness construction. Unsuitable complete draws are rejected externally.',
                    'Initial gas is below intercept-only period consumption; initial electricity positions are modest and may be retained with zero incremental trades.'
                ]
            }
        }
        return x
    raise RuntimeError('No feasible complete draw accepted for ' + instance_id)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', required=True)
    parser.add_argument('--seed', required=True, type=int, dest='base_seed')
    args = parser.parse_args()
    output = Path(args.output_dir)
    output.mkdir(parents=True, exist_ok=True)
    # Prevent accidentally mixing this ten-file bundle with unrelated JSON inputs.
    expected = {f'{size}_{i:02d}.json' for size, count in [('small', 3), ('medium', 4), ('large', 3)]
                for i in range(1, count + 1)}
    unexpected = {p.name for p in output.glob('*.json')} - expected
    require(not unexpected, 'Output directory contains unrelated JSON files: ' + repr(sorted(unexpected)))
    instances, counters = [], {'small': 0, 'medium': 0, 'large': 0}
    for offset, (size, T, n, base) in enumerate(DESIGNS):
        counters[size] += 1
        name = '%s_%02d' % (size, counters[size])
        instances.append(generate(size, T, n, base, name, args.base_seed + offset))
    scales = [x['metadata']['scale'] for x in instances]
    require(all(a < b for a, b in zip(scales, scales[1:])), 'Scale ordering')
    require(counters == {'small': 3, 'medium': 4, 'large': 3}, 'Size counts')
    for x in instances:
        x['metadata']['generation_validation']['bundle_scale_order_checked'] = True
        name = x['metadata']['instance_id'] + '.json'
        temporary = output / ('.' + name + '.tmp')
        try:
            with temporary.open('w', encoding='utf-8') as stream:
                json.dump(x, stream, indent=2, sort_keys=True, allow_nan=False)
                stream.write('\n')
            os.replace(temporary, output / name)
        finally:
            if temporary.exists():
                temporary.unlink()
    require({p.name for p in output.glob('*.json')} == expected, 'Expected exactly ten JSON instances')


if __name__ == '__main__':
    main()
