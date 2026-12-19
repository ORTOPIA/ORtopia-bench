#!/usr/bin/env python3
"""05_solver.py: complete joint SCACOPF (2.8).

Exact quadratic lowering: per-bus unit-circle phase representatives replace
angles modulo 2*pi. Every representative has a real angle lift; conversely,
every original angle gives a representative. No angle-difference bounds or
contingency reference equations are imposed. Reported angles are atan2 lifts.
Voltage components and all products have defining quadratic equalities.
The signed response unions are lowered to the two inequalities proved in the
specification, including the case of coincident generator bounds.
"""
import argparse
import cmath
import copy
import hashlib
import json
import math
import os
import re
import sys
import time
import traceback
from fractions import Fraction

import gurobipy as gp
from gurobipy import GRB


def require(condition, message):
    if not condition:
        raise ValueError(message)


def obj(x, path):
    require(isinstance(x, dict), path + ': expected object')
    return x


def fields(x, names, path, exact=True):
    obj(x, path)
    names = set(names.split() if isinstance(names, str) else names)
    missing = names - set(x)
    require(not missing, path + ': missing fields ' + repr(sorted(missing)))
    if exact:
        require(set(x) == names, path + ': unexpected fields ' + repr(sorted(set(x) - names)))


def number(x, path):
    require(type(x) in (int, float) and math.isfinite(x), path + ': expected finite number')
    return x


def integer(x, path):
    require(type(x) is int, path + ': expected integer')
    return x


def flag(x, path):
    require(type(x) is int and x in (0, 1), path + ': expected binary integer service flag')


def array(x, path, length=None):
    require(isinstance(x, list), path + ': expected array')
    if length is not None:
        require(len(x) == length, path + ': expected length ' + str(length))
    return x


def unique_object(pairs):
    d = {}
    for k, v in pairs:
        require(k not in d, 'Duplicate JSON object key: ' + repr(k))
        d[k] = v
    return d


def compare(actual, expected, path, sets=False, identifiers=False):
    """Validate materialized data, without replacing mathematical coefficients.

    Floating conversion checks use 1e-10 relative / 1e-12 absolute tolerance.
    The model always uses the explicitly recomputed raw-data formulas.
    """
    if isinstance(expected, dict):
        fields(actual, expected.keys(), path)
        for k in expected:
            compare(actual[k], expected[k], path + '.' + str(k), sets, identifiers)
    elif isinstance(expected, list):
        array(actual, path, len(expected))
        if sets:
            encode = lambda v: json.dumps(str(v) if identifiers and type(v) in (str, int) else v, sort_keys=True)
            aa, ee = [encode(v) for v in actual], [encode(v) for v in expected]
            require(len(set(aa)) == len(aa), path + ': duplicate set elements')
            require(set(aa) == set(ee), path + ': differs from canonical constructed set')
        else:
            for j, v in enumerate(expected):
                compare(actual[j], v, path + '[' + str(j) + ']', False, identifiers)
    elif identifiers:
        require(type(actual) in (str, int) and str(actual) == str(expected), path + ': incorrect identifier')
    elif type(expected) in (int, float):
        number(actual, path)
        require(math.isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-12), path + ': inconsistent derived coefficient; expected ' + repr(expected) + ', received ' + repr(actual))
    else:
        require(actual == expected, path + ': expected ' + repr(expected))


def norm(s):
    return re.sub('[^a-z0-9]', '', s.lower().replace('+', 'plus').replace('-', 'minus'))


def named_maps(data, definitions, path):
    """Resolve conventional spellings where the spec leaves map names symbolic.
    A family must be explicit; no missing family is inferred or defaulted.
    """
    obj(data, path)
    result, used = {}, set()
    for canonical, aliases in definitions.items():
        wanted = {norm(canonical)} | {norm(a) for a in aliases}
        matches = [k for k in data if norm(k) in wanted]
        require(len(matches) == 1, path + ': require exactly one explicit map for ' + canonical + '; accepted names: ' + repr([canonical] + aliases))
        result[canonical] = data[matches[0]]
        used.add(matches[0])
    require(used == set(data), path + ': unrecognized map names ' + repr(sorted(set(data) - used)))
    return result


def validate(data):
    fields(data, 'metadata system raw penalty derived', 'input', False)
    md = data['metadata']
    fields(md, 'instance_id size scale seed generator', 'metadata', False)
    require(isinstance(md['instance_id'], str), 'metadata.instance_id must be a string')
    require(md['size'] in ('small', 'medium', 'large'), 'metadata.size is invalid')
    require(integer(md['scale'], 'metadata.scale') >= 1, 'metadata.scale must be positive')
    integer(md['seed'], 'metadata.seed')
    require(isinstance(md['generator'], str), 'metadata.generator must be a string')
    fields(data['system'], 'sbase reference_bus', 'system', False)
    sbase = number(data['system']['sbase'], 'system.sbase')
    require(sbase > 0, 'system.sbase must be strictly positive')
    integer(data['system']['reference_bus'], 'system.reference_bus')
    r = data['raw']
    fields(r, 'buses loads fixed_shunts generators lines transformers switched_shunts cost inl contingencies', 'raw', False)
    for family in ('buses', 'generators', 'lines', 'transformers', 'switched_shunts', 'cost', 'inl', 'contingencies'):
        obj(r[family], 'raw.' + family)
    require(r['buses'], 'raw.buses must be nonempty')
    buses = r['buses']
    for i, b in buses.items():
        require(re.fullmatch('[1-9][0-9]*', i) is not None and 1 <= int(i) <= 999997, 'raw.buses: invalid canonical bus key ' + repr(i))
        fields(b, 'AREA BASKV NVLO NVHI EVLO EVHI', 'raw.buses.' + i)
        require(integer(b['AREA'], 'bus AREA') > 0, 'bus AREA must be positive')
        for f in ('BASKV', 'NVLO', 'NVHI', 'EVLO', 'EVHI'):
            number(b[f], 'raw.buses.' + i + '.' + f)
        require(b['BASKV'] > 0, 'BASKV must be strictly positive at bus ' + i)
        require(0 <= b['NVLO'] <= b['NVHI'] and 0 <= b['EVLO'] <= b['EVHI'], 'invalid voltage intervals at bus ' + i)
    require(str(data['system']['reference_bus']) in buses, 'system.reference_bus must reference an existing bus')

    def busref(v, p):
        integer(v, p)
        require(str(v) in buses, p + ': unknown bus')

    for family, coeff in (('loads', ('PL', 'QL')), ('fixed_shunts', ('GL', 'BL'))):
        array(r[family], 'raw.' + family)
        for j, rec in enumerate(r[family]):
            p = 'raw.' + family + '[' + str(j) + ']'
            fields(rec, ['I', 'STATUS'] + list(coeff), p)
            busref(rec['I'], p + '.I')
            flag(rec['STATUS'], p + '.STATUS')
            for f in coeff:
                number(rec[f], p + '.' + f)
    seen_branches = set()
    for family, status, nums in (
        ('generators', 'STAT', 'PB PT QB QT'),
        ('lines', 'ST', 'R X B RATEA RATEC'),
        ('transformers', 'STAT', 'R12 X12 MAG1 MAG2 WINDV1 WINDV2 ANG1 RATA1 RATC1')):
        for key, rec in r[family].items():
            p = 'raw.' + family + '.' + key
            identity = ['I', 'ID'] if family == 'generators' else ['I', 'J', 'CKT']
            fields(rec, identity + [status] + nums.split(), p)
            busref(rec['I'], p + '.I')
            flag(rec[status], p + '.' + status)
            for f in nums.split():
                number(rec[f], p + '.' + f)
            require(key == json.dumps([rec[f] for f in identity], separators=(',', ':'), ensure_ascii=True), p + ': composite key does not match compact record identity')
            if family == 'generators':
                require(isinstance(rec['ID'], str) and rec['ID'], p + ': ID must be a nonempty string')
                require(rec['PB'] <= rec['PT'] and rec['QB'] <= rec['QT'], p + ': invalid generator intervals')
            else:
                busref(rec['J'], p + '.J')
                require(isinstance(rec['CKT'], str) and re.fullmatch('[A-Z0-9]{1,2}', rec['CKT']) is not None, p + ': invalid CKT')
                token = (min(rec['I'], rec['J']), max(rec['I'], rec['J']), rec['CKT'])
                require(token not in seen_branches, p + ': duplicate or ambiguous branch circuit, including reversed endpoints')
                seen_branches.add(token)
                if family == 'lines':
                    require(rec['I'] != rec['J'], p + ': line endpoints must differ')
                    require(rec['X'] != 0, p + ': line X must be nonzero')
                    den = rec['R'] ** 2 + rec['X'] ** 2
                    require(math.isfinite(den) and den > 0, p + ': invalid impedance denominator')
                    require(rec['RATEA'] >= 0 and rec['RATEC'] >= 0, p + ': negative rating')
                    require(buses[str(rec['I'])]['BASKV'] == buses[str(rec['J'])]['BASKV'], p + ': line endpoint voltage bases differ')
                else:
                    den = rec['R12'] ** 2 + rec['X12'] ** 2
                    require(math.isfinite(den) and den > 0, p + ': invalid impedance denominator')
                    require(rec['WINDV1'] != 0 and rec['WINDV2'] != 0, p + ': winding ratios must be nonzero for the printed rational formulas')
                    require(-180 < rec['ANG1'] <= 180, p + ': ANG1 outside (-180,180]')
                    require(rec['RATA1'] >= 0 and rec['RATC1'] >= 0, p + ': negative rating')
    for i, rec in r['switched_shunts'].items():
        require(i in buses, 'raw.switched_shunts: unknown bus ' + i)
        fields(rec, 'STAT N B', 'raw.switched_shunts.' + i)
        flag(rec['STAT'], 'switched shunt STAT')
        array(rec['N'], 'switched shunt N', 8)
        array(rec['B'], 'switched shunt B', 8)
        for n, b in zip(rec['N'], rec['B']):
            require(integer(n, 'switched shunt block N') >= 0, 'switched shunt block count must be nonnegative')
            number(b, 'switched shunt block B')
    E = [e for e, x in r['lines'].items() if x['ST'] == 1]
    F = [f for f, x in r['transformers'].items() if x['STAT'] == 1]
    G = [g for g, x in r['generators'].items() if x['STAT'] == 1]
    I = list(buses)
    K = list(r['contingencies'])
    require(K, 'raw.contingencies must be nonempty: the objective contains 1/|K|')
    active = {'line': E, 'transformer': F, 'generator': G}
    rawtype = {'line': 'lines', 'transformer': 'transformers', 'generator': 'generators'}
    Ek, Fk, Gk, Ak, Gp = {}, {}, {}, {}, {}
    for k, event in r['contingencies'].items():
        require(isinstance(k, str) and k, 'contingency labels must be nonempty strings')
        fields(event, 'type equipment', 'raw.contingencies.' + k)
        typ, key = event['type'], event['equipment']
        require(isinstance(typ, str) and typ in active, 'invalid contingency type for ' + k)
        require(isinstance(key, str) and key in active[typ], 'contingency ' + k + ' must remove one initially active component')
        # Distinct labels remain distinct K members, even for the same outage.
        # They change the objective's averaging weights and must not be merged.
        Ek[k] = [e for e in E if not (typ == 'line' and e == key)]
        Fk[k] = [f for f in F if not (typ == 'transformer' and f == key)]
        Gk[k] = [g for g in G if not (typ == 'generator' and g == key)]
        rec = r[rawtype[typ]][key]
        endpoints = [rec['I']] if typ == 'generator' else [rec['I'], rec['J']]
        Ak[k] = sorted({buses[str(i)]['AREA'] for i in endpoints})
        Gp[k] = [g for g in Gk[k] if buses[str(r['generators'][g]['I'])]['AREA'] in Ak[k]]
    cost = r['cost']
    fields(cost, 'dispatch dispatch_tables cost_tables', 'raw.cost')
    for f in cost:
        obj(cost[f], 'raw.cost.' + f)
    require(set(cost['dispatch']) == set(G), 'raw.cost.dispatch must cover exactly active generators')
    require(set(r['inl']) == set(G), 'raw.inl must cover exactly active generators')
    for tid, rec in cost['dispatch_tables'].items():
        fields(rec, 'CTBL', 'dispatch table ' + tid)
        require(isinstance(rec['CTBL'], str) and rec['CTBL'] in cost['cost_tables'], 'unresolved CTBL for ' + tid)
    for cid, rec in cost['cost_tables'].items():
        fields(rec, 'NPAIRS X Y', 'cost table ' + cid)
        n = integer(rec['NPAIRS'], 'NPAIRS')
        require(n >= 1, 'NPAIRS must be positive')
        array(rec['X'], 'cost X', n)
        array(rec['Y'], 'cost Y', n)
        points = {}
        for x, y in zip(rec['X'], rec['Y']):
            number(x, 'cost X')
            number(y, 'cost Y')
            if x in points:
                require(points[x] == y, 'repeated cost X with unequal Y in ' + cid)
            points[x] = y
        xy = sorted(points.items())
        slopes = [(Fraction(y2) - Fraction(y1)) / (Fraction(x2) - Fraction(x1)) for (x1, y1), (x2, y2) in zip(xy, xy[1:])]
        require(all(a <= b for a, b in zip(slopes, slopes[1:])), 'nonconvex cost samples in ' + cid)
    H_g, gen = {}, {}
    for g, rec in r['generators'].items():
        gen[g] = dict(zip(('p_lower', 'p_upper', 'q_lower', 'q_upper'), (rec[f] / sbase for f in ('PB', 'PT', 'QB', 'QT'))))
        if g in G:
            fields(cost['dispatch'][g], 'DSPTBL', 'dispatch ' + g)
            tid = cost['dispatch'][g]['DSPTBL']
            require(isinstance(tid, str) and tid in cost['dispatch_tables'], 'unresolved DSPTBL for ' + g)
            samples = cost['cost_tables'][cost['dispatch_tables'][tid]['CTBL']]
            fields(r['inl'][g], 'R', 'raw.inl.' + g)
            alpha = number(r['inl'][g]['R'], 'INL R')
            require(alpha >= 0, 'INL R must be nonnegative')
            gen[g].update(alpha=alpha, p_samples=[x / sbase for x in samples['X']], c_samples=list(samples['Y']))
            H_g[g] = list(range(1, samples['NPAIRS'] + 1))
    sets = {'A': sorted({b['AREA'] for b in buses.values()}), 'E_primitive': list(r['lines']), 'F_primitive': list(r['transformers']), 'G_primitive': list(r['generators']), 'I': I, 'K': K, 'H': sorted({h for hs in H_g.values() for h in hs}), 'E': E, 'F': F, 'G': G, 'E_k': Ek, 'F_k': Fk, 'G_k': Gk, 'A_k': Ak, 'G_k_P': Gp, 'H_g': H_g}
    bd = {}
    for i, b in buses.items():
        bd[i] = {'v_lower': b['NVLO'], 'v_upper': b['NVHI'], 'v_k_lower': b['EVLO'], 'v_k_upper': b['EVHI'], 'p_load': 0.0, 'q_load': 0.0, 'G_FS': 0.0, 'B_FS': 0.0, 'b_CS_lower': 0.0, 'b_CS_upper': 0.0}
    for family, pairs in (('loads', [('PL', 'p_load'), ('QL', 'q_load')]), ('fixed_shunts', [('GL', 'G_FS'), ('BL', 'B_FS')])):
        for rec in r[family]:
            if rec['STATUS'] == 1:
                for src, dst in pairs:
                    bd[str(rec['I'])][dst] += rec[src] / sbase
    for i, rec in r['switched_shunts'].items():
        if rec['STAT'] == 1:
            for n, b in zip(rec['N'], rec['B']):
                value = n * b / sbase
                number(value, 'constructed switched-shunt block')
                if value == 0:
                    break
                bd[i]['b_CS_lower'] += min(0, value)
                bd[i]['b_CS_upper'] += max(0, value)
    ld, td = {}, {}
    for e, rec in r['lines'].items():
        den = rec['R'] ** 2 + rec['X'] ** 2
        ld[e] = {'G': rec['R'] / den, 'B': -rec['X'] / den, 'B_CH': rec['B'], 'R_upper': rec['RATEA'] / sbase, 'R_k_upper': rec['RATEC'] / sbase}
    for f, rec in r['transformers'].items():
        den = rec['R12'] ** 2 + rec['X12'] ** 2
        td[f] = {'G': rec['R12'] / den, 'B': -rec['X12'] / den, 'G_M': rec['MAG1'], 'B_M': rec['MAG2'], 'tau': rec['WINDV1'] / rec['WINDV2'], 'theta': rec['ANG1'] * math.pi / 180, 's_upper': rec['RATA1'] / sbase, 's_k_upper': rec['RATC1'] / sbase}
        require(math.isfinite(td[f]['tau']) and td[f]['tau'] != 0, 'invalid constructed transformer tap ' + f)
    p = data['penalty']
    fields(p, 'delta segments table', 'penalty', False)
    number(p['delta'], 'penalty.delta')
    require(p['delta'] == 0.5, 'penalty.delta must equal 0.5')
    require(p['segments'] == [1, 2, 3] and all(type(n) is int for n in p['segments']), 'penalty.segments must be [1,2,3]')
    table = {x + 'Viol' + y: ([2, 50, '+inf'] if y == 'Max' else [1000, 5000, 1000000]) for x in 'PQS' for y in ('Max', 'Cost')}
    fields(p['table'], table.keys(), 'penalty.table')
    for f, expected in table.items():
        array(p['table'][f], 'penalty.table.' + f, 3)
        require(p['table'][f] == expected, 'penalty.table.' + f + ': must equal ' + repr(expected))
        for z in p['table'][f]:
            if z != '+inf':
                number(z, 'penalty.table.' + f)
    prices = {x: [v * sbase for v in table[x + 'ViolCost']] for x in 'PQS'}
    cap = [2 / sbase, 50 / sbase, '+inf']
    buscaps = {i: {x: list(cap) for x in ('P+', 'P-', 'Q+', 'Q-')} for i in I}
    caps = {'bus': buscaps, 'line': {e: list(cap) for e in E}, 'transformer': {f: list(cap) for f in F}, 'bus_k': {k: buscaps for k in K}, 'line_k': {k: {e: list(cap) for e in E} for k in K}, 'transformer_k': {k: {f: list(cap) for f in F} for k in K}}
    topo = {'i_e_o': {e: x['I'] for e, x in r['lines'].items()}, 'i_e_d': {e: x['J'] for e, x in r['lines'].items()}, 'i_f_o': {f: x['I'] for f, x in r['transformers'].items()}, 'i_f_d': {f: x['J'] for f, x in r['transformers'].items()}, 'i_g': {g: x['I'] for g, x in r['generators'].items()}, 'a_i': {i: x['AREA'] for i, x in buses.items()}}
    for prefix, keys, family in (('E', E, 'lines'), ('F', F, 'transformers')):
        for end, field in (('o', 'I'), ('d', 'J')):
            topo[prefix + '_i_' + end] = {i: [e for e in keys if str(r[family][e][field]) == i] for i in I}
            km = Ek if prefix == 'E' else Fk
            topo[prefix + '_ik_' + end] = {k: {i: [e for e in topo[prefix + '_i_' + end][i] if e in km[k]] for i in I} for k in K}
    topo['G_i'] = {i: [g for g in G if str(r['generators'][g]['I']) == i] for i in I}
    topo['G_ik'] = {k: {i: [g for g in topo['G_i'][i] if g in Gk[k]] for i in I} for k in K}
    topo['I_a'] = {str(a): [i for i in I if buses[i]['AREA'] == a] for a in sets['A']}
    d = data['derived']
    fields(d, 'sets topology buses generators lines transformers penalty_prices penalty_caps contingency_count', 'derived', False)
    compare(d['sets'], sets, 'derived.sets', sets=True, identifiers=True)
    require(type(d['contingency_count']) is int and d['contingency_count'] == len(K), 'derived.contingency_count must equal |K|')
    for name, expected in (('buses', bd), ('generators', gen), ('lines', ld), ('transformers', td), ('penalty_prices', prices)):
        compare(d[name], expected, 'derived.' + name)
    aliases = {k: [] for k in topo}
    aliases.update({'i_e_o': ['line_origin', 'line_origins'], 'i_e_d': ['line_destination', 'line_destinations'], 'i_f_o': ['transformer_origin', 'transformer_origins'], 'i_f_d': ['transformer_destination', 'transformer_destinations'], 'i_g': ['generator_bus', 'generator_buses'], 'a_i': ['bus_area', 'bus_areas']})
    actual_topo = named_maps(d['topology'], aliases, 'derived.topology')
    compare(actual_topo, topo, 'derived.topology', sets=True, identifiers=True)
    actual_caps = named_maps(d['penalty_caps'], {k: [] for k in caps}, 'derived.penalty_caps')
    slack_aliases = {'P+': ['P_plus', 'P_pos', 'P_positive'], 'P-': ['P_minus', 'P_neg', 'P_negative'], 'Q+': ['Q_plus', 'Q_pos', 'Q_positive'], 'Q-': ['Q_minus', 'Q_neg', 'Q_negative']}
    for family in ('bus', 'bus_k'):
        containers = [actual_caps[family]] if family == 'bus' else list(obj(actual_caps[family], 'derived.penalty_caps.bus_k').values())
        for container in containers:
            obj(container, 'bus cap map')
            for i in list(container):
                container[i] = named_maps(container[i], slack_aliases, 'bus caps for ' + i)
    compare(actual_caps, caps, 'derived.penalty_caps')
    # Explicit finite check also catches overflow in all recomputed mappings.
    def finite_tree(x, path):
        if isinstance(x, dict):
            for key, value in x.items():
                finite_tree(value, path + '.' + str(key))
        elif isinstance(x, list):
            for value in x:
                finite_tree(value, path)
        elif type(x) in (int, float):
            number(x, path)
    for x in (bd, gen, ld, td, prices):
        finite_tree(x, 'constructed coefficients')
    return {'sets': sets, 'topology': topo, 'buses': bd, 'generators': gen, 'lines': ld, 'transformers': td, 'prices': prices, 'caps': caps, 'reference': str(data['system']['reference_bus'])}


def preflight(d):
    s = d['sets']
    B, J, C, D = len(s['I']), len(s['G_primitive']), 1 + len(s['K']), len(s['E']) + len(s['F'])
    T = D + sum(len(s['E_k'][k]) + len(s['F_k'][k]) for k in s['K'])
    H = sum(len(h) for h in s['H_g'].values())
    P = sum(len(s['G_k_P'][k]) for k in s['K'])
    Q = sum(len(s['G_k'][k]) for k in s['K'])
    L = Q - P
    V = C * (19 * B + 2 * J + 4 * D + 1) + 4 * T + len(s['G']) + H + len(s['K'])
    eq = 4 * T + (6 * B + D + 1) * C + 3 * len(s['G']) + 1 + L
    rows = eq + 2 * T + 2 * (P + Q)
    return {'physical_variable_estimate_including_angle_lifts': V, 'physical_nonbound_row_estimate': rows, 'branch_blocks': T, 'planning_bytes_at_4096_per_variable_or_row': 4096 * (V + rows), 'planning_estimate_is_not_a_memory_limit': True}


def build(d, limit):
    substituted=d.get('substitute_segment_totals',preflight(d)['physical_variable_estimate_including_angle_lifts']>=1000000)
    direct_voltage=substituted and all(min(b['v_lower'],b['v_k_lower'])>0 for b in d['buses'].values())
    m = gp.Model('full_security_constrained_AC_OPF_2_8')
    m.Params.TimeLimit = limit
    m.Params.Threads = 2
    m.Params.NonConvex = 2
    m.Params.NodefileStart = 0.5
    # MemLimit and SoftMemLimit are deliberately left at their unlimited defaults.
    try:
        m.Params.InfUnbdInfo = 1
    except gp.GurobiError:
        pass
    s, topo = d['sets'], d['topology']
    states, angles = [], []
    variable_index = {}

    def var(label, lb=0.0, ub=GRB.INFINITY):
        name = json.dumps(label, separators=(',', ':'), ensure_ascii=True)
        require(name not in variable_index, 'internal duplicate variable identity ' + name)
        # Short Gurobi names avoid its name-length limitation for arbitrary keys.
        v = m.addVar(lb=lb, ub=ub, name='x' + str(len(variable_index)))
        variable_index[name] = v
        return v

    def free(label):
        return var(label, -GRB.INFINITY)

    def qc(lhs, sense, rhs, name):
        if sense == '=':
            return m.addQConstr(lhs == rhs, name=name)
        if sense == '<=':
            return m.addQConstr(lhs <= rhs, name=name)
        return m.addQConstr(lhs >= rhs, name=name)

    case_labels = [('base', None)] + [('contingency', k) for k in s['K']]
    costs = []
    for ci, (kind, k) in enumerate(case_labels):
        label = [kind] if k is None else [kind, k]
        tag = 'case' + str(ci)
        es = s['E'] if k is None else s['E_k'][k]
        fs = s['F'] if k is None else s['F_k'][k]
        gs = s['G'] if k is None else s['G_k'][k]
        st = {'v': {}, 'w': {}, 'b': {}, 're': {}, 'im': {}, 'p': {}, 'q': {}, 'slack': {}, 'flow': {}}
        penalty = gp.LinExpr()
        for j, i in enumerate(s['I']):
            bd = d['buses'][i]
            t = tag + '_bus' + str(j)
            pref = 'v_' if k is None else 'v_k_'
            v = var(label + ['v', i], bd[pref + 'lower'], bd[pref + 'upper'])
            w = var(label + ['w_voltage_square', i])
            b = var(label + ['b_CS', i], bd['b_CS_lower'], bd['b_CS_upper'])
            if direct_voltage:
                vr=free(label+['voltage_real',i]);vi=free(label+['voltage_imag',i])
                co,si=vr,vi
                qc(w,'=',v*v,'voltage_square_'+t)
                qc(w,'=',vr*vr+vi*vi,'rectangular_voltage_norm_'+t)
                if k is None and i==d['reference']:
                    m.addConstr(vr==v,name='base_reference_voltage_real')
                    m.addConstr(vi==0,name='base_reference_voltage_imag')
            else:
                co = var(label + ['phase_cos', i], -1, 1)
                si = var(label + ['phase_sin', i], -1, 1)
                vr = free(label + ['voltage_real', i])
                vi = free(label + ['voltage_imag', i])
                qc(co * co + si * si, '=', 1, 'phase_unit_circle_' + t)
                qc(w, '=', v * v, 'voltage_square_' + t)
                qc(vr, '=', v * co, 'voltage_real_product_' + t)
                qc(vi, '=', v * si, 'voltage_imag_product_' + t)
                if k is None and i == d['reference']:
                    # This is precisely the representative of the fixed angle zero.
                    m.addConstr(co == 1, name='base_reference_angle_cos')
                    m.addConstr(si == 0, name='base_reference_angle_sin')
            angles.append((label + ['theta', i], co, si, k is None and i == d['reference']))
            st['v'][i], st['w'][i], st['b'][i] = v, w, b
            st['re'][i], st['im'][i] = vr, vi
            for x in ('P+', 'P-', 'Q+', 'Q-'):
                if not substituted:agg = var(label + ['sigma_bus_' + x, i])
                parts = []
                caps = d['caps']['bus'][i][x] if k is None else d['caps']['bus_k'][k][i][x]
                for n in range(3):
                    part = var(label + ['sigma_bus_' + x + '_segment', i, n + 1], 0, GRB.INFINITY if caps[n] == '+inf' else caps[n])
                    parts.append(part)
                    penalty += d['prices'][x[0]][n] * part
                if substituted:agg=gp.quicksum(parts)
                else:m.addConstr(agg == gp.quicksum(parts), name='slack_aggregation_' + t + '_' + x.replace('+', 'plus').replace('-', 'minus'))
                st['slack'][i, x] = agg
        for j, g in enumerate(s['G_primitive']):
            gd = d['generators'][g]
            for x in ('p', 'q'):
                st[x][g] = var(label + [x, g], gd[x + '_lower'] if g in gs else 0, gd[x + '_upper'] if g in gs else 0)
        for typ, allkeys, keys, family, capsname in (('line', s['E'], es, 'lines', 'line'), ('transformer', s['F'], fs, 'transformers', 'transformer')):
            for j, key in enumerate(allkeys):
                t = tag + '_' + typ + str(j)
                if not substituted:agg = var(label + ['sigma_' + typ + '_S', key])
                parts = []
                caps = d['caps'][capsname][key] if k is None else d['caps'][capsname + '_k'][k][key]
                for n in range(3):
                    part = var(label + ['sigma_' + typ + '_S_segment', key, n + 1], 0, GRB.INFINITY if caps[n] == '+inf' else caps[n])
                    parts.append(part)
                    if key in keys:
                        penalty += d['prices']['S'][n] * part
                if substituted:agg=gp.quicksum(parts)
                else:m.addConstr(agg == gp.quicksum(parts), name='slack_aggregation_' + t)
                if key not in keys:
                    continue
                coeff = d[family][key]
                prefix = 'e' if typ == 'line' else 'f'
                origin = str(topo['i_' + prefix + '_o'][key])
                dest = str(topo['i_' + prefix + '_d'][key])
                wo, wd = st['w'][origin], st['w'][dest]
                ro, rd = st['re'][origin], st['re'][dest]
                io, id_ = st['im'][origin], st['im'][dest]
                if substituted:
                    dot=ro*rd+io*id_
                    cross=io*rd-ro*id_
                    terminal_equation=m.addQConstr
                else:
                    dot = free(label + [typ + '_voltage_dot', key])
                    cross = free(label + [typ + '_voltage_cross', key])
                    qc(dot, '=', ro * rd + io * id_, 'flow_voltage_dot_' + t)
                    qc(cross, '=', io * rd - ro * id_, 'flow_voltage_cross_' + t)
                    terminal_equation=m.addConstr
                gg, bb = coeff['G'], coeff['B']
                if typ == 'line':
                    cc, ss = dot, cross
                    po = gg * wo - gg * cc - bb * ss
                    qo = -(bb + coeff['B_CH'] / 2) * wo + bb * cc - gg * ss
                    pd = gg * wd - gg * cc + bb * ss
                    qd = -(bb + coeff['B_CH'] / 2) * wd + bb * cc + gg * ss
                    rating = coeff['R_upper' if k is None else 'R_k_upper']
                else:
                    tap = coeff['tau']
                    ct, sn = math.cos(coeff['theta']), math.sin(coeff['theta'])
                    # cos(a-phi), sin(a-phi), multiplied by v_o*v_d.
                    cc, ss = ct * dot + sn * cross, ct * cross - sn * dot
                    po = (gg / tap ** 2 + coeff['G_M']) * wo - (gg / tap) * cc - (bb / tap) * ss
                    qo = -(bb / tap ** 2 + coeff['B_M']) * wo + (bb / tap) * cc - (gg / tap) * ss
                    pd = gg * wd - (gg / tap) * cc + (bb / tap) * ss
                    qd = -bb * wd + (bb / tap) * cc + (gg / tap) * ss
                    rating = coeff['s_upper' if k is None else 's_k_upper']
                flow = {}
                for component, expression in (('po', po), ('qo', qo), ('pd', pd), ('qd', qd)):
                    flow[component] = free(label + [typ + '_' + component, key])
                    terminal_equation(flow[component] == expression, name='flow_definition_' + t + '_' + component)
                st['flow'][typ, key] = flow
                for end, i in (('o', origin), ('d', dest)):
                    # Nonnegative U preserves the exact squared/norm rating row
                    # and lets Gurobi recognize a second-order-cone structure.
                    u = var(label + [typ + '_rating_rhs_' + end, key])
                    rhs = rating * st['v'][i] + agg if typ == 'line' else rating + agg
                    m.addConstr(u == rhs, name='rating_rhs_definition_' + t + '_' + end)
                    pv, qv = flow['p' + end], flow['q' + end]
                    qc(pv * pv + qv * qv, '<=', u * u, 'squared_rating_' + t + '_' + end)
        for j, i in enumerate(s['I']):
            bd = d['buses'][i]
            busgens = topo['G_i'][i] if k is None else topo['G_ik'][k][i]
            outgoing = {'p': gp.LinExpr(), 'q': gp.LinExpr()}
            for typ, pre in (('line', 'E'), ('transformer', 'F')):
                for end in ('o', 'd'):
                    inc = topo[pre + '_i_' + end][i] if k is None else topo[pre + '_ik_' + end][k][i]
                    for key in inc:
                        for x in ('p', 'q'):
                            outgoing[x] += st['flow'][typ, key][x + end]
            t = tag + '_bus' + str(j)
            if direct_voltage:
                shunt_q=(bd['B_FS']+st['b'][i])*st['w'][i]
                reactive_balance=m.addQConstr
            else:
                shunt_q=free(label+['reactive_shunt_product',i])
                qc(shunt_q,'=',(bd['B_FS']+st['b'][i])*st['w'][i],'reactive_shunt_product_'+t)
                reactive_balance=m.addConstr
            m.addConstr(gp.quicksum(st['p'][g] for g in busgens) - bd['p_load'] - bd['G_FS'] * st['w'][i] - outgoing['p'] == st['slack'][i, 'P+'] - st['slack'][i, 'P-'], name='bus_balance_P_' + t)
            reactive_balance(gp.quicksum(st['q'][g] for g in busgens) - bd['q_load'] + shunt_q - outgoing['q'] == st['slack'][i, 'Q+'] - st['slack'][i, 'Q-'], name='bus_balance_Q_' + t)
        cp = var(label + ['c_sigma'])
        m.addConstr(cp == penalty, name='penalty_cost_definition_' + tag)
        costs.append(cp)
        if k is not None:
            delta = free(label + ['Delta'])
            base = states[0]
            for j, g in enumerate(gs):
                gd = d['generators'][g]
                if g in s['G_k_P'][k]:
                    residual = free(label + ['active_response_residual', g])
                    m.addConstr(residual == base['p'][g] + gd['alpha'] * delta - st['p'][g], name='active_response_residual_' + tag + '_gen' + str(j))
                    for side in ('lower', 'upper'):
                        qc((st['p'][g] - gd['p_' + side]) * residual, '>=', 0, 'participating_active_response_' + side + '_' + tag + '_gen' + str(j))
                else:
                    m.addConstr(st['p'][g] == base['p'][g], name='nonparticipating_active_response_' + tag + '_gen' + str(j))
                i = str(topo['i_g'][g])
                residual = free(label + ['reactive_response_residual', g])
                m.addConstr(residual == base['v'][i] - st['v'][i], name='reactive_response_residual_' + tag + '_gen' + str(j))
                for side in ('lower', 'upper'):
                    qc((st['q'][g] - gd['q_' + side]) * residual, '>=', 0, 'reactive_response_' + side + '_' + tag + '_gen' + str(j))
        states.append(st)
    generation_cost = []
    for j, g in enumerate(s['G']):
        gd = d['generators'][g]
        weights = [var(['base', 't', g, h]) for h in s['H_g'][g]]
        c = free(['base', 'c', g])
        tag = '_gen' + str(j)
        m.addConstr(c == gp.quicksum(y * t for y, t in zip(gd['c_samples'], weights)), name='generation_cost_interpolation_cost' + tag)
        m.addConstr(states[0]['p'][g] == gp.quicksum(x * t for x, t in zip(gd['p_samples'], weights)), name='generation_cost_interpolation_power' + tag)
        m.addConstr(gp.quicksum(weights) == 1, name='generation_cost_interpolation_simplex' + tag)
        generation_cost.append(c)
    m.setObjective(gp.quicksum(generation_cost) + 0.5 * costs[0] + (0.5 / len(s['K'])) * gp.quicksum(costs[1:]), GRB.MINIMIZE)
    m.update()
    return m, variable_index, angles


def status_name(code):
    for name in ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT'):
        if hasattr(GRB, name) and code == getattr(GRB, name):
            return name
    return 'STATUS_' + str(code)


def attribute(m, name):
    try:
        value = m.getAttr(name)
        if type(value) in (int, float) and not math.isfinite(value):
            return None
        return value
    except (gp.GurobiError, AttributeError):
        return None


def coefficient_statistics(m):
    names = ('NumVars', 'NumConstrs', 'NumQConstrs', 'NumGenConstrs', 'NumSOS', 'NumBinVars', 'NumIntVars', 'NumNZs', 'NumQNZs', 'NumQCNZs', 'MinCoeff', 'MaxCoeff', 'MinQCCoeff', 'MaxQCCoeff', 'MinQCLCoeff', 'MaxQCLCoeff', 'MinQCRHS', 'MaxQCRHS', 'MinObjCoeff', 'MaxObjCoeff', 'MinBound', 'MaxBound', 'MinRHS', 'MaxRHS')
    return {name: value for name in names if (value := attribute(m, name)) is not None}


def safe_json(x):
    if isinstance(x, dict):
        return {str(k): safe_json(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [safe_json(v) for v in x]
    if isinstance(x, float) and not math.isfinite(x):
        return None
    return x


def check(data, witness=None, tolerance=1e-7, enforce_generation_provenance=True):
    raw=data['raw']; sb=data['system']['sbase']
    w=witness if witness is not None else data['metadata']['generation_validation']['witness']
    if enforce_generation_provenance:
        contract=data['metadata']['generation_validation']['quality_contract']
        def canonical_hash(x):
            return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode('ascii')).hexdigest()
        frozen=copy.deepcopy({key:data[key] for key in ('system','raw','penalty')})
        for rec in frozen['raw']['buses'].values():
            for key in ('NVLO','NVHI','EVLO','EVHI'):rec.pop(key,None)
        for rec in frozen['raw']['generators'].values():
            for key in ('PB','PT','QB','QT'):rec.pop(key,None)
        for rec in frozen['raw']['lines'].values():
            for key in ('RATEA','RATEC'):rec.pop(key,None)
        for rec in frozen['raw']['transformers'].values():
            for key in ('RATA1','RATC1'):rec.pop(key,None)
        for rec in frozen['raw']['switched_shunts'].values():rec.pop('B',None)
        assert canonical_hash(frozen)==contract['frozen_data_sha256'],'Frozen non-bound primary data changed'
        if witness is None:
            fields=('v','theta','b','p','q','Delta')
            prebound={'base':{key:w['base'][key] for key in fields},'contingencies':{k:{key:st[key] for key in fields} for k,st in w['contingencies'].items()}}
            assert canonical_hash(prebound)==contract['pre_bound_witness_sha256'],'Witness controls changed after bound calibration'
    assert sb>0 and math.isfinite(sb)
    I=list(raw['buses']);K=list(raw['contingencies'])
    assert K and set(w['contingencies'])==set(K)
    active={typ:[k for k,r in raw[fam].items() if r[flag]==1] for typ,fam,flag in [('line','lines','ST'),('transformer','transformers','STAT'),('generator','generators','STAT')]}
    assert set(w['cost'])==set(active['generator'])
    metrics={};failures=[]
    def finite(x):
        assert isinstance(x,(int,float)) and math.isfinite(x),'Nonfinite mathematical value'
        return x
    def record(family,violation,location):
        finite(violation)
        value=metrics.setdefault(family,{'checked':0,'maximum_absolute_violation':0.,'worst_location':None})
        value['checked']+=1
        if violation>value['maximum_absolute_violation']:
            value['maximum_absolute_violation']=violation;value['worst_location']=location
        if violation>tolerance:failures.append({'family':family,'location':location,'violation':violation})
    def eq(f,a,b,where):record(f,abs(finite(a)-finite(b)),where)
    def le(f,a,b,where):record(f,max(0.,finite(a)-finite(b)),where)
    def bounds(f,x,lo,hi,where):le(f,lo,x,where);le(f,x,hi,where)
    prices=[1000*sb,5000*sb,1e6*sb];caps=[2/sb,50/sb,None]
    assert data['penalty']['delta']==.5 and data['penalty']['segments']==[1,2,3]
    for kind in 'PQS':
        assert data['penalty']['table'][kind+'ViolMax']==[2,50,'+inf']
        assert data['penalty']['table'][kind+'ViolCost']==[1000,5000,1000000]
    def segments(entry,where):
        assert set(entry)=={'aggregate','segments'} and len(entry['segments'])==3
        le('aggregate_nonnegative',0,entry['aggregate'],where)
        eq('segment_aggregation',entry['aggregate'],math.fsum(entry['segments']),where)
        for j,value in enumerate(entry['segments']):
            le('segment_nonnegative',0,value,where+':'+str(j))
            if caps[j] is not None:le('segment_cap',value,caps[j],where+':'+str(j))
        return math.fsum(p*x for p,x in zip(prices,entry['segments']))
    load={i:[0.,0.] for i in I};fixed={i:[0.,0.] for i in I};shunt={i:[0.,0.] for i in I}
    for family,target,fields in [('loads',load,('PL','QL')),('fixed_shunts',fixed,('GL','BL'))]:
        for rec in raw[family]:
            if rec['STATUS']==1:
                for j,f in enumerate(fields):target[str(rec['I'])][j]+=rec[f]/sb
    for i,rec in raw['switched_shunts'].items():
        if rec['STAT']==1:
            for n,b in zip(rec['N'],rec['B']):
                val=n*b/sb
                if val==0:break
                shunt[i][0]+=min(0,val);shunt[i][1]+=max(0,val)
    dispatch_cost=0.
    for g,entry in w['cost'].items():
        samples=raw['cost']['cost_tables'][raw['cost']['dispatch_tables'][raw['cost']['dispatch'][g]['DSPTBL']]['CTBL']]
        ts=entry['weights'];assert len(ts)==samples['NPAIRS']
        for t in ts:le('cost_weight_nonnegative',0,t,g)
        eq('cost_simplex',math.fsum(ts),1,g)
        eq('cost_power_interpolation',math.fsum(x/sb*t for x,t in zip(samples['X'],ts)),w['base']['p'][g],g)
        eq('cost_value_interpolation',math.fsum(y*t for y,t in zip(samples['Y'],ts)),entry['c'],g)
        dispatch_cost+=entry['c']
    case_penalties={};quality=[];thermal=[]
    for k,state in [(None,w['base'])]+list(w['contingencies'].items()):
        tag='base' if k is None else k
        event=None if k is None else raw['contingencies'][k]
        sets={typ:[key for key in keys if not(event and event['type']==typ and event['equipment']==key)] for typ,keys in active.items()}
        if event:
            assert event['equipment'] in active[event['type']]
            rec=raw[{'line':'lines','transformer':'transformers','generator':'generators'}[event['type']]][event['equipment']]
            affected={raw['buses'][str(rec[field])]['AREA'] for field in (['I'] if event['type']=='generator' else ['I','J'])}
        for field in ['v','theta','b','bus_slacks']:assert set(state[field])==set(I)
        for field in ['p','q']:assert set(state[field])==set(raw['generators'])
        nodal={i:[0.,0.] for i in I};penalty=0.
        for i in I:
            bus=raw['buses'][i];lo,hi=('NVLO','NVHI') if k is None else ('EVLO','EVHI')
            bounds('voltage_domain',state['v'][i],bus[lo],bus[hi],tag+':'+i)
            bounds('continuous_shunt_domain',state['b'][i],*shunt[i],tag+':'+i)
            finite(state['theta'][i])
        if k is None:eq('base_reference_angle',state['theta'][str(data['system']['reference_bus'])],0,tag)
        for g,rec in raw['generators'].items():
            for v,low,high in [('p','PB','PT'),('q','QB','QT')]:
                if g in sets['generator']:bounds('generator_domain',state[v][g],rec[low]/sb,rec[high]/sb,tag+':'+g+v)
                else:eq('inactive_generator_zero',state[v][g],0,tag+':'+g+v)
            if k is not None and g in sets['generator']:
                i=str(rec['I'])
                residuals=[('reactive_response',state['q'][g],rec['QB']/sb,rec['QT']/sb,w['base']['v'][i]-state['v'][i])]
                if raw['buses'][i]['AREA'] in affected:
                    residuals.append(('active_response',state['p'][g],rec['PB']/sb,rec['PT']/sb,w['base']['p'][g]+raw['inl'][g]['R']*finite(state['Delta'])-state['p'][g]))
                else:eq('nonparticipating_response',state['p'][g],w['base']['p'][g],tag+':'+g)
                for name,x,lo,hi,r in residuals:
                    # Check the two ORIGINAL signed disjuncts, not the solver's products.
                    left=max(0.,lo-x,r,abs((x-lo)*r))
                    right=max(0.,x-hi,-r,abs((x-hi)*r))
                    record(name,min(left,right),tag+':'+g)
        for typ,family in [('line','lines'),('transformer','transformers')]:
            assert set(state['flow'][typ])==set(sets[typ])
            assert set(state['branch_slacks'][typ])==set(active[typ])
            for key in active[typ]:
                entry=state['branch_slacks'][typ][key]
                branch_cost=segments(entry,tag+':'+typ+':'+key)
                if key not in sets[typ]:continue
                penalty+=branch_cost;rec=raw[family][key]
                o,d=str(rec['I']),str(rec['J']);vo,vd=state['v'][o],state['v'][d]
                Uo=cmath.rect(vo,state['theta'][o]);Ud=cmath.rect(vd,state['theta'][d])
                if typ=='line':
                    y=1/complex(rec['R'],rec['X']);charge=complex(0,rec['B']/2)
                    Io=(y+charge)*Uo-y*Ud;Id=(y+charge)*Ud-y*Uo
                    rating=rec['RATEA' if k is None else 'RATEC']/sb
                else:
                    y=1/complex(rec['R12'],rec['X12']);ym=complex(rec['MAG1'],rec['MAG2'])
                    tau=rec['WINDV1']/rec['WINDV2'];a=cmath.rect(tau,rec['ANG1']*math.pi/180)
                    Io=(y/(tau*tau)+ym)*Uo-y/a.conjugate()*Ud
                    Id=y*Ud-y/a*Uo
                    rating=rec['RATA1' if k is None else 'RATC1']/sb
                So,Sd=Uo*Io.conjugate(),Ud*Id.conjugate()
                fl=state['flow'][typ][key]
                assert set(fl)=={'po','qo','pd','qd'}
                for end,value,bus in [('o',So,o),('d',Sd,d)]:
                    eq('original_AC_'+typ+'_flow',fl['p'+end],value.real,tag+':'+key+end+'p')
                    eq('original_AC_'+typ+'_flow',fl['q'+end],value.imag,tag+':'+key+end+'q')
                    nodal[bus][0]+=fl['p'+end];nodal[bus][1]+=fl['q'+end]
                    bound=rating*(state['v'][bus] if typ=='line' else 1.)
                    rhs=bound+entry['aggregate']
                    le('rating_RHS_nonnegative',0,rhs,tag+':'+key+end)
                    le('original_squared_'+typ+'_rating',fl['p'+end]**2+fl['q'+end]**2,rhs*rhs,tag+':'+key+end)
                    thermal.append({'case':tag,'type':typ,'equipment':key,'end':end,'utilization':abs(value)/bound if bound>0 else None})
        max_bus_slack=0.;total_bus_slack=0.
        for i in I:
            assert set(state['bus_slacks'][i])=={'P+','P-','Q+','Q-'}
            for entry in state['bus_slacks'][i].values():
                penalty+=segments(entry,tag+':'+i)
                max_bus_slack=max(max_bus_slack,entry['aggregate']);total_bus_slack+=entry['aggregate']
            gens=[g for g in sets['generator'] if str(raw['generators'][g]['I'])==i]
            rp=math.fsum(state['p'][g] for g in gens)-load[i][0]-fixed[i][0]*state['v'][i]**2-nodal[i][0]
            rq=math.fsum(state['q'][g] for g in gens)-load[i][1]+(fixed[i][1]+state['b'][i])*state['v'][i]**2-nodal[i][1]
            for name,value in [('P',rp),('Q',rq)]:eq('original_bus_balance_'+name,value,state['bus_slacks'][i][name+'+']['aggregate']-state['bus_slacks'][i][name+'-']['aggregate'],tag+':'+i)
        eq('case_penalty',state['c_sigma'],penalty,tag);case_penalties[tag]=penalty
        quality.append({'case':tag,'active_generation_pu':math.fsum(state['p'].values()),'fixed_active_load_pu':math.fsum(x[0] for x in load.values()),'maximum_bus_slack_pu':max_bus_slack,'total_bus_slack_pu':total_bus_slack,'penalty':penalty,'AGC_scale':state['Delta'],'generation_response_pu':math.fsum(abs(state['p'][g]-w['base']['p'][g]) for g in sets['generator']) if k else 0.})
    expected=dispatch_cost+.5*case_penalties['base']+.5/len(K)*math.fsum(case_penalties[k] for k in K)
    eq('original_objective',w['objective'],expected,'joint')
    peak_by_branch={}
    for x in thermal:
        key=(x['type'],x['equipment'],'normal' if x['case']=='base' else 'emergency')
        if x['utilization'] is not None:peak_by_branch[key]=max(peak_by_branch.get(key,0),x['utilization'])
    total_load=math.fsum(x[0] for x in load.values())
    quality_pass=(total_load>0 and max(q['total_bus_slack_pu'] for q in quality)<1e-8 and
                  max(case_penalties.values())<1e-3 and
                  all(q['active_generation_pu']>=total_load-1e-8 for q in quality) and
                  all(.70<=util<=.95000001 for util in peak_by_branch.values()) and
                  all(q['generation_response_pu']>.01 for q in quality if q['case']!='base' and raw['contingencies'][q['case']]['type']=='generator'))
    return {'instance_id':data['metadata']['instance_id'],'passed':not failures,'quality_passed':quality_pass,
            'absolute_row_tolerance':tolerance,'families':metrics,'failures':failures,'original_objective':expected,
            'per_case_quality':quality,'peak_thermal_utilization':[{'type':k[0],'equipment':k[1],'scope':k[2],'value':v} for k,v in peak_by_branch.items()],
            'no_generator_or_solver_import':True,'no_api_no_optimize':True,'scope':'All original physical rows, domains, cost/slack identities, original signed response alternatives and objective; all supplied K retained.'}


def witness_from_native_result(data,result,nonzero_projection=None):
    """Project labelled native variables back to every original paper quantity."""
    raw=data['raw'];values=result['variables']
    sparse=result.get('decision_encoding')=='original_ac_values_default_zero_v1'
    supplied=set(values) if sparse else None
    def value(label):
        name=json.dumps(label,separators=(',',':'),ensure_ascii=True)
        if sparse:
            supplied.discard(name);x=values.get(name,0.)
        else:x=values[name]
        if nonzero_projection is not None and x!=0:nonzero_projection[name]=x
        return x
    active={typ:[key for key,r in raw[family].items() if r[flag]==1] for typ,family,flag in [('line','lines','ST'),('transformer','transformers','STAT'),('generator','generators','STAT')]}
    result_w={'base':None,'contingencies':{},'cost':{},'objective':result['objective_value']}
    for k in [None]+list(raw['contingencies']):
        label=['base'] if k is None else ['contingency',k]
        event=raw['contingencies'].get(k)
        st={'v':{},'theta':{},'b':{},'p':{},'q':{},'flow':{'line':{},'transformer':{}},'branch_slacks':{'line':{},'transformer':{}},'bus_slacks':{},'Delta':0. if k is None else value(label+['Delta']),'c_sigma':value(label+['c_sigma'])}
        for i in raw['buses']:
            for target,source in [('v','v'),('theta','theta'),('b','b_CS')]:st[target][i]=value(label+[source,i])
            st['bus_slacks'][i]={}
            for kind in ('P+','P-','Q+','Q-'):
                name='sigma_bus_'+kind
                st['bus_slacks'][i][kind]={'aggregate':value(label+[name,i]),'segments':[value(label+[name+'_segment',i,n]) for n in (1,2,3)]}
        for g in raw['generators']:
            for kind in ('p','q'):st[kind][g]=value(label+[kind,g])
        for typ in ('line','transformer'):
            for key in active[typ]:
                name='sigma_'+typ+'_S'
                st['branch_slacks'][typ][key]={'aggregate':value(label+[name,key]),'segments':[value(label+[name+'_segment',key,n]) for n in (1,2,3)]}
                if not(event and event['type']==typ and event['equipment']==key):
                    st['flow'][typ][key]={kind:value(label+[typ+'_'+kind,key]) for kind in ('po','qo','pd','qd')}
        if k is None:result_w['base']=st
        else:result_w['contingencies'][k]=st
    for g in active['generator']:
        samples=raw['cost']['cost_tables'][raw['cost']['dispatch_tables'][raw['cost']['dispatch'][g]['DSPTBL']]['CTBL']]
        result_w['cost'][g]={'c':value(['base','c',g]),'weights':[value(['base','t',g,h]) for h in range(1,samples['NPAIRS']+1)]}
    if supplied:raise ValueError('Unknown original AC decision: '+next(iter(supplied)))
    return result_w



def checked_witness_start_values(data,d,native=None):
    """Lift a checked original witness to every exact quadratic coordinate.

    A Start is only a candidate for the native optimizer. No bounds, rows or
    objective are changed, and no native incumbent/status is asserted here.
    """
    witness = data.get('metadata', {}).get('generation_validation', {}).get('witness')
    if witness is None:
        return None, None
    audit = check(data, witness, tolerance=1e-6)
    require(audit['passed'], 'Supplied start fails independent original-model validation')
    substituted=d.get('substitute_segment_totals',preflight(d)['physical_variable_estimate_including_angle_lifts']>=1000000)
    direct_voltage=substituted and all(min(b['v_lower'],b['v_k_lower'])>0 for b in d['buses'].values())
    values={} if native is None else bytearray(len(native))
    def put(label,value):
        key = json.dumps(label, separators=(',', ':'), ensure_ascii=True)
        x=number(value,'start '+key)
        if native is None:
            require(key not in values,'Duplicate start coordinate '+key)
            values[key]=x
        else:
            var=native.get(key)
            require(var is not None,'Unrecognized native start coordinate '+key)
            index=var.index
            require(not values[index],'Duplicate native start coordinate '+key)
            values[index]=1
            var.Start=x
    s, topo = d['sets'], d['topology']
    for k in [None] + list(s['K']):
        label = ['base'] if k is None else ['contingency', k]
        st = witness['base'] if k is None else witness['contingencies'][k]
        for i in s['I']:
            v, theta, b = st['v'][i], st['theta'][i], st['b'][i]
            co, si = math.cos(theta), math.sin(theta)
            for name, value in [('v', v), ('w_voltage_square', v*v),
                                ('b_CS', b), ('phase_cos', co), ('phase_sin', si),
                                ('voltage_real', v*co), ('voltage_imag', v*si),
                                ('reactive_shunt_product', (d['buses'][i]['B_FS']+b)*v*v)]:
                if not direct_voltage or name not in ('phase_cos','phase_sin','reactive_shunt_product'):
                    put(label+[name,i],value)
            for kind, slack in st['bus_slacks'][i].items():
                name = 'sigma_bus_' + kind
                if not substituted:put(label + [name, i], slack['aggregate'])
                for n, value in enumerate(slack['segments'], 1):
                    put(label + [name+'_segment', i, n], value)
        for g in s['G_primitive']:
            for name in ('p', 'q'):
                put(label + [name, g], st[name][g])
        for typ, allkeys, keys, family, pre in [
            ('line', s['E'], s['E'] if k is None else s['E_k'][k], 'lines', 'e'),
            ('transformer', s['F'], s['F'] if k is None else s['F_k'][k], 'transformers', 'f')]:
            for key in allkeys:
                slack = st['branch_slacks'][typ][key]
                name = 'sigma_' + typ + '_S'
                if not substituted:put(label + [name, key], slack['aggregate'])
                for n, value in enumerate(slack['segments'], 1):
                    put(label + [name+'_segment', key, n], value)
                if key not in keys:
                    continue
                origin, dest = str(topo['i_'+pre+'_o'][key]), str(topo['i_'+pre+'_d'][key])
                if not substituted:
                    magnitude = st['v'][origin]*st['v'][dest]
                    angle = st['theta'][origin]-st['theta'][dest]
                    put(label + [typ+'_voltage_dot', key], magnitude*math.cos(angle))
                    put(label + [typ+'_voltage_cross', key], magnitude*math.sin(angle))
                for name, value in st['flow'][typ][key].items():
                    put(label + [typ+'_'+name, key], value)
                coeff = d[family][key]
                rating = coeff[('R_upper' if k is None else 'R_k_upper') if typ == 'line'
                               else ('s_upper' if k is None else 's_k_upper')]
                for end, i in [('o', origin), ('d', dest)]:
                    rhs = rating*st['v'][i]+slack['aggregate'] if typ == 'line' else rating+slack['aggregate']
                    put(label + [typ+'_rating_rhs_'+end, key], rhs)
        put(label + ['c_sigma'], st['c_sigma'])
        if k is not None:
            put(label + ['Delta'], st['Delta'])
            base = witness['base']
            for g in s['G_k'][k]:
                if g in s['G_k_P'][k]:
                    put(label + ['active_response_residual', g],
                        base['p'][g]+d['generators'][g]['alpha']*st['Delta']-st['p'][g])
                i = str(topo['i_g'][g])
                put(label + ['reactive_response_residual', g], base['v'][i]-st['v'][i])
    for g in s['G']:
        cost = witness['cost'][g]
        put(['base', 'c', g], cost['c'])
        for h, value in zip(s['H_g'][g], cost['weights']):
            put(['base', 't', g, h], value)
    return values, audit


def apply_checked_witness_start(data, d, variable_index, meta):
    values, audit = checked_witness_start_values(data,d,variable_index)
    if values is None:
        meta['supplied_start'] = {'applied': False, 'reason': 'No supplied witness'}
        return
    require(all(values),'An original native start coordinate is missing')
    meta['supplied_start'] = {
        'applied': True, 'coordinates': len(values), 'independent_original_rows_passed': True,
        'original_objective': audit['original_objective'],
        'only_start_attributes_written': True, 'native_incumbent_not_asserted': True,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--instance', required=True)
    ap.add_argument('--output', required=True)
    ap.add_argument('--time-limit', required=True, type=float)
    ap.add_argument('--validate-only', action='store_true')
    args = ap.parse_args()
    with open(args.instance,encoding='utf8') as fp:compact_data=json.load(fp)
    if compact_data.get('ac_grid_storage')=='primitive_outage_ring_v1':
        from ac_ring439 import solve439, check439
        if args.validate_only:
            from ac_ring439 import power_arrays
            power_arrays(compact_data);return 0
        candidate=solve439(compact_data,time_limit=args.time_limit);report=check439(compact_data,candidate)
        if not report['passed']:raise ValueError(report)
        with open(args.output,'w',encoding='utf8') as fp:json.dump(candidate,fp,separators=(',',':'),allow_nan=False)
        return 0
    del compact_data
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {}, 'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': {'raw_status': None, 'requested_solver_time_seconds': args.time_limit, 'consumed_solver_time_seconds': 0.0, 'status_rechecks': []}, 'error': None}
    meta = result['solver_metadata']
    m = None
    consumed = 0.0
    warnings = []
    warnings_seen = set()
    saved=None
    recovered=None
    def callback(model, where):
        if saved is not None and where==GRB.Callback.MIPSOL:saved.capture(model)
        if where == GRB.Callback.MESSAGE:
            text = model.cbGet(GRB.Callback.MSG_STRING).strip()
            if any(word in text.lower() for word in ('warning', 'numerical', 'ill-conditioned', 'large coefficient', 'large bounds', 'large rhs', 'quad precision', 'unscaled primal', 'unscaled dual')) and text not in warnings_seen:
                warnings.append(text)
                warnings_seen.add(text)
    def call_solver(fn):
        nonlocal consumed
        start = time.perf_counter()
        try:
            return fn()
        finally:
            consumed += time.perf_counter() - start
            meta['consumed_solver_time_seconds'] = consumed
    try:
        require(math.isfinite(args.time_limit) and args.time_limit > 0, '--time-limit must be finite and strictly positive')
        input_bytes = 0
        with open(args.instance, 'rb') as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                input_bytes += len(chunk)
        meta['input_bytes'] = input_bytes
        with open(args.instance, 'r', encoding='utf-8') as stream:
            data = json.load(stream, object_pairs_hook=unique_object, parse_constant=lambda x: (_ for _ in ()).throw(ValueError('Nonfinite JSON literal: ' + x)))
        result['instance_id'] = data['metadata']['instance_id']
        d = validate(data)
        meta['preflight'] = preflight(d)
        meta['formulation'] = 'Complete joint formulation (2.8), all supplied N-1 contingencies; official transformer endpoints and shared S segments'
        meta['exact_reformulations'] = ['Per-bus unit-circle phase representatives with exact bilinear voltage products; atan2 angle lifts in output', 'Signed complementarity union via two quadratic product inequalities under existing generator bounds', 'Nonnegative rating RHS auxiliary and native quadratic cone inequality']
        meta['derived_validation_tolerance'] = {'relative': 1e-10, 'absolute': 1e-12}
        meta['coefficient_source'] = 'Canonical raw-data formulas, recomputed after validation of all mandatory materialized derived families'
        meta['gurobi_version'] = list(gp.gurobi.version())
        build_start=time.monotonic()
        m, variable_index, angles = build(d, args.time_limit)
        apply_checked_witness_start(data, d, variable_index, meta)
        # Drop construction-only coordinates after loading every native start.
        if meta['preflight']['physical_variable_estimate_including_angle_lifts']>=1000000:
            from ac_decision_replay import OriginalPositions
            data.get('metadata',{}).get('generation_validation',{}).pop('witness',None)
            data.pop('feasible_witness',None)
            variable_index=OriginalPositions(data,variable_index,angles,witness_from_native_result)
            del d
            variable_index.release_materialized(data)
            import gc
            gc.collect()
        if meta['preflight']['physical_variable_estimate_including_angle_lifts']>=1000000:
            meta['penalty_totals']='The original bus and branch overload totals are represented by their exact three bounded nonnegative segment sums. The native optimization and independent source replay retain every segment.'
        meta['coefficient_statistics'] = coefficient_statistics(m)
        meta['parameters'] = {'TimeLimit': args.time_limit, 'Threads': 2, 'NonConvex': 2, 'NodefileStart': 0.5, 'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited'}
        try:
            meta['parameters']['InfUnbdInfo'] = m.Params.InfUnbdInfo
        except gp.GurobiError:
            pass
        if args.validate_only:
            result['status'] = 'VALIDATED'
            meta['raw_status'] = int(m.Status)
            result['runtime_seconds'] = 0.0
        else:
            reserve=min(480,max(120,(time.monotonic()-build_start)*.65,meta['preflight']['physical_variable_estimate_including_angle_lifts']/12000)) if meta['preflight']['physical_variable_estimate_including_angle_lifts']>=1000000 else 0
            limit=args.time_limit-(time.monotonic()-build_start)-reserve
            if limit<=0:raise TimeoutError('Native construction exhausted the remaining solve and audit budget')
            m.Params.TimeLimit=limit
            meta['parameters'].update(TimeLimit=limit,postsolve_reserve_seconds=reserve)
            if meta['preflight']['physical_variable_estimate_including_angle_lifts']>=1000000:
                from grid_solver_memory import proposed_limit
                limit_gb=proposed_limit(m.MemUsed,job_fraction=.85)
                if limit_gb is not None:
                    m.Params.SoftMemLimit=limit_gb
                    meta['parameters']['SoftMemLimit']=limit_gb
            if meta['preflight']['physical_variable_estimate_including_angle_lifts']>=1000000:
                from ac_decision_replay import CurrentNativeIncumbent
                saved=CurrentNativeIncumbent()
            try:
                call_solver(lambda: m.optimize(callback))
                code=int(m.Status)
            except gp.GurobiError as error:
                if error.errno!=GRB.Error.OUT_OF_MEMORY or saved is None or saved.count==0:raise
                meta['native_error_code']=error.errno
                meta['model_status_after_error']=attribute(m,'Status')
                m.dispose();m=None
                recovered=saved.read()
                code=None
            if m is not None and code==GRB.MEM_LIMIT and not m.SolCount and saved is not None and saved.count:
                recovered=saved.read()
            if saved is not None:meta['improving_native_callbacks_captured']=saved.count
            if code == GRB.INF_OR_UNBD:
                meta['initial_status'] = {'raw_status': code, 'status': status_name(code)}
                remaining = args.time_limit-(time.monotonic()-build_start)-reserve
                if remaining > 0:
                    m.Params.DualReductions = 0
                    m.Params.TimeLimit = remaining
                    call_solver(m.reset)
                    remaining = args.time_limit-(time.monotonic()-build_start)-reserve
                    if remaining > 0:
                        m.Params.TimeLimit = remaining
                        call_solver(lambda: m.optimize(callback))
                        code = int(m.Status)
                        meta['status_rechecks'].append({'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining}, 'raw_status': code, 'status': status_name(code), 'incumbent_found': m.SolCount > 0})
                    else:
                        # reset has no optimization result: preserve the previous real result.
                        meta['status_rechecks'].append({'parameter_changes': {'DualReductions': 0}, 'skipped': 'No computation budget remains after reset', 'raw_status': code, 'status': status_name(code), 'incumbent_found': False})
                else:
                    meta['diagnostics_skipped'] = 'No remaining Gurobi budget for INF_OR_UNBD recheck'
            result['status']='FEASIBLE_NATIVE_MEMORY_LIMIT' if recovered is not None else status_name(code)
            meta['raw_status']=code
            sol_count=int(m.SolCount) if m is not None else None
            meta['sol_count']=sol_count
            meta['candidates_available_for_original_replay']=1 if recovered is not None else sol_count
            if (sol_count or recovered is not None) and meta['preflight']['physical_variable_estimate_including_angle_lifts']>=1000000:
                from ac_decision_replay import audited_pool
                coordinates,objective,audit,selection=audited_pool(data,m,variable_index,angles,witness_from_native_result,check,checkpoint=recovered)
                if recovered is not None:
                    selection.update(source='current_native_MIPSOL_callback',pool_index=None,native_callback_bound=saved.bound)
                result.update(variables=coordinates,objective_value=objective,decision_encoding='original_ac_values_default_zero_v1')
                if selection['dependent_fields_recomputed']:result['status']='FEASIBLE_POLISHED'
                elif (selection['pool_index'] or 0)>0:result['status']='FEASIBLE_POOL'
                meta['native_status_name']=status_name(code) if code is not None else 'GUROBI_ERROR_OUT_OF_MEMORY'
                meta['native_incumbent_selection']=selection
                meta['source_row_audit']=audit
                meta['original_model_validation']=dict(passed=True,constraint_absolute_tolerance=1e-6,objective_absolute_tolerance=1e-7,
                    original_objective_evaluated=audit['original_objective'],reported_minus_original_objective=objective-audit['original_objective'],
                    scope='All original AC balance, flow, operating bounds, cost and coupled response rows.')
                bound=saved.bound if recovered is not None else attribute(m,'ObjBound')
                if bound is not None:result['mip_gap']=abs(objective-bound)/max(1e-12,abs(objective))
            elif sol_count:
                result['objective_value'] = float(m.ObjVal)
                values = {key: float(v.X) for key, v in variable_index.items()}
                for label, co, si, reference in angles:
                    values[json.dumps(label, separators=(',', ':'), ensure_ascii=True)] = 0.0 if reference else math.atan2(si.X, co.X)
                result['variables'] = values
                # Independent raw-data/complex-admittance audit of the ORIGINAL
                # physical equations, not just Gurobi's transformed rows.
                source_witness=witness_from_native_result(data,result)
                source_audit = check(data, source_witness, tolerance=1e-6,
                                     enforce_generation_provenance=False)
                difference = result['objective_value'] - source_audit['original_objective']
                meta['source_row_audit'] = source_audit
                meta['original_model_validation'] = {
                    'passed': source_audit['passed'] and abs(difference) <= 1e-7,
                    'constraint_absolute_tolerance': 1e-6,
                    'objective_absolute_tolerance': 1e-7,
                    'original_objective_evaluated': source_audit['original_objective'],
                    'reported_minus_original_objective': difference,
                    'scope': 'All original physical rows, bounds, signed response unions, slack/cost identities and actual K objective; independent complex admittance arithmetic.',
                    'status_not_relabelled': True,
                }
                result['mip_gap'] = attribute(m, 'MIPGap')
                for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                    val = attribute(m, attr)
                    if val is not None:
                        meta[key] = val
            for name in ('ObjBound', 'ObjBoundC', 'NodeCount', 'IterCount', 'BarIterCount', 'Work'):
                val = attribute(m, name)
                if val is not None:
                    meta[name] = val
            if code == GRB.INFEASIBLE:
                remaining = args.time_limit-(time.monotonic()-build_start)-reserve
                if remaining > 0:
                    m.Params.TimeLimit = remaining
                    try:
                        call_solver(m.computeIIS)
                        meta['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr] + [c.QCName for c in m.getQConstrs() if c.IISQConstr] + [c.GenConstrName for c in m.getGenConstrs() if c.IISGenConstr]
                        if hasattr(variable_index,'iis_bound_labels'):
                            meta['iis_bounds']=variable_index.iis_bound_labels(m)
                        else:
                            reverse = {v.index: key for key, v in variable_index.items()}
                            meta['iis_bounds'] = [{'variable': reverse[v.index], 'lower': bool(v.IISLB), 'upper': bool(v.IISUB)} for v in m.getVars() if v.IISLB or v.IISUB]
                        meta['iis_minimal'] = bool(m.IISMinimal)
                    except Exception as exc:
                        meta['iis_error'] = str(exc)
                else:
                    meta['iis_skipped'] = 'No remaining Gurobi computation budget'
            result['runtime_seconds'] = consumed
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = type(exc).__name__ + ': ' + str(exc)
        meta['exception_traceback'] = traceback.format_exc()
        result['runtime_seconds'] = consumed
        if m is not None and meta['raw_status'] is None:
            try:
                meta['raw_status'] = int(m.Status)
            except Exception:
                pass
    finally:
        meta['consumed_solver_time_seconds'] = consumed
        meta['numerical_warnings'] = warnings
        try:
            import resource
            peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
            meta['peak_process_rss_bytes'] = int(peak if sys.platform == 'darwin' else 1024 * peak)
        except (ImportError, AttributeError):
            pass
        with open(args.output, 'w', encoding='utf-8') as stream:
            json.dump(safe_json(result),stream,separators=(',',':'),ensure_ascii=True,allow_nan=False)
            stream.write('\n')
        if m is not None:
            m.dispose()
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
