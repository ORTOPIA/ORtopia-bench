#!/usr/bin/env python3
"""05_solver.py: complete full-history benchmark stochastic OPF.

Implements the operative benchmark contract, not a universal interpretation of
an ambiguous printed recursion. The efficiency hypograph is the authors'
selected relaxation. No histories, operating periods, or zero-weight rows are
removed. All simple domains are represented as bounds.
"""
import argparse
import json
import math
import os
import sys
import time
import traceback
from pathlib import Path as _SourcePath
sys.path.insert(0,str(_SourcePath(__file__).resolve().parent))
from original_check import check as check_source_equations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def field(data, path):
    value = data
    traversed = []
    for part in path.split('.'):
        traversed.append(part)
        require(isinstance(value, dict) and part in value,
                'Missing required field: ' + '.'.join(traversed))
        value = value[part]
    return value


def number(value, path):
    require(type(value) in (int, float), path + ' must be a number, not a boolean')
    try:
        finite = math.isfinite(value)
    except OverflowError:
        finite = False
    require(finite, path + ' must be finite')
    return value


def integer(value, path, minimum=None):
    require(type(value) is int, path + ' must be an integer')
    if minimum is not None:
        require(value >= minimum, path + ' must be >= ' + str(minimum))
    return value


def strings(value, path, nonempty=False):
    require(isinstance(value, list), path + ' must be an array')
    require(all(isinstance(x, str) and x for x in value),
            path + ' must contain nonempty strings')
    require(len(set(value)) == len(value), path + ' contains duplicate identifiers')
    if nonempty:
        require(bool(value), path + ' must not be empty')
    return value


def keyed(value, keys, path):
    require(isinstance(value, dict), path + ' must be an object')
    expected = set(keys)
    actual = set(value)
    require(actual == expected,
            path + ': incorrect keys; missing=' + repr(sorted(expected - actual)) +
            ', extra=' + repr(sorted(actual - expected)))
    return value


def numeric_map(data, path, keys):
    value = keyed(field(data, path), keys, path)
    for key in keys:
        number(value[key], path + '[' + repr(key) + ']')
    return value


def vector(data, path, length):
    value = field(data, path)
    require(isinstance(value, list) and len(value) == length,
            path + ' must be an array of length ' + str(length))
    for i, x in enumerate(value):
        number(x, path + '[' + str(i) + ']')
    return value


def compact(value):
    return json.dumps(value, ensure_ascii=True, separators=(',', ':'), allow_nan=False)


def close(a, b):
    return math.isclose(a, b, rel_tol=1e-10, abs_tol=1e-12)


def validate(data, meta):
    require(isinstance(data, dict), 'Instance must be a JSON object')
    for name in ('metadata', 'index_sets', 'demand', 'line_data', 'voltage_bounds',
                 'generation_bounds', 'ramp_bounds', 'battery', 'efficiency_pieces',
                 'costs', 'probabilities', 'recovery_duration', 'failure_indicators'):
        require(isinstance(field(data, name), dict), name + ' must be an object')
    md = data['metadata']
    for name in ('instance_id', 'generator'):
        require(isinstance(field(md, name), str), 'metadata.' + name + ' must be a string')
    require(field(md, 'size') in ('small', 'medium', 'large'), 'Invalid metadata.size')
    integer(field(md, 'scale'), 'metadata.scale', 1)
    integer(field(md, 'seed'), 'metadata.seed')
    T = integer(field(data, 'T'), 'T', 1)
    sets = data['index_sets']
    N = strings(field(sets, 'N'), 'index_sets.N', True)
    G = strings(field(sets, 'G'), 'index_sets.G')
    B = strings(field(sets, 'B'), 'index_sets.B')
    O = strings(field(sets, 'Omega'), 'index_sets.Omega', True)
    E = field(sets, 'E')
    require(isinstance(E, list), 'index_sets.E must be an array')
    undirected = set()
    neighbors = {i: [] for i in N}
    for k, edge in enumerate(E):
        require(isinstance(edge, list) and len(edge) == 2 and
                all(isinstance(x, str) and x in neighbors for x in edge),
                'index_sets.E[' + str(k) + '] must contain two existing bus identifiers')
        u, v = edge
        require(u != v, 'Physical lines cannot be self-loops')
        pair = frozenset(edge)
        require(pair not in undirected, 'Duplicate undirected physical edge: ' + repr(edge))
        undirected.add(pair)
        neighbors[u].append(v)
        neighbors[v].append(u)
    require(len(E) == len(N) - 1, 'Radial network must have |E|=|N|-1')
    seen = {N[0]}
    pending = [N[0]]
    while pending:
        for j in neighbors[pending.pop()]:
            if j not in seen:
                seen.add(j)
                pending.append(j)
    require(len(seen) == len(N), 'Physical network must be connected and radial')
    EK = [compact(e) for e in E]
    for name, equipment in (('G_i', G), ('B_i', B)):
        partition = keyed(field(sets, name), N, 'index_sets.' + name)
        flat = []
        for i in N:
            flat.extend(strings(partition[i], 'index_sets.' + name + '[' + repr(i) + ']'))
        require(len(flat) == len(equipment) and set(flat) == set(equipment),
                'index_sets.' + name + ' must be a disjoint exhaustive partition')
    pieces = keyed(field(sets, 'L_b'), B, 'index_sets.L_b')
    for b in B:
        strings(pieces[b], 'index_sets.L_b[' + repr(b) + ']', True)
    components = keyed(field(sets, 'scenario_components'), O, 'index_sets.scenario_components')
    for o in O:
        c = components[o]
        typ, ident = field(c, 'type'), field(c, 'id')
        require(typ in ('line', 'generator'), 'Invalid scenario component type for ' + o)
        require(isinstance(ident, str) and ident in (EK if typ == 'line' else G),
                'Scenario ' + o + ' identifies a nonexistent component')
    for name in ('dp', 'dq'):
        matrix = field(data, 'demand.' + name)
        require(isinstance(matrix, list) and len(matrix) == len(N),
                'demand.' + name + ' must have |N| rows')
        for i, row in enumerate(matrix):
            require(isinstance(row, list) and len(row) == T,
                    'demand.' + name + '[' + str(i) + '] must have T entries')
            for t, x in enumerate(row):
                number(x, 'demand.' + name + '[' + str(i) + '][' + str(t) + ']')
    for name in ('R', 'X', 'W'):
        numeric_map(data, 'line_data.' + name, EK)
    require(all(data['line_data']['W'][e] >= 0 for e in EK), 'Line W limits must be nonnegative')
    vl = numeric_map(data, 'voltage_bounds.lower', N)
    vu = numeric_map(data, 'voltage_bounds.upper', N)
    require(all(vl[i] <= vu[i] for i in N), 'Voltage bounds must be ordered')
    common_voltage = max(vl.values())  # Optional default point only; never an input restriction.
    gb = data['generation_bounds']
    for name in ('sp_lower', 'sp_upper', 'sq_lower', 'sq_upper'):
        numeric_map(data, 'generation_bounds.' + name, G)
    for g in G:
        require(gb['sp_lower'][g] == 0 and gb['sp_upper'][g] >= 0,
                'Active generation bounds must have zero lower and nonnegative upper bounds: ' + g)
        require(gb['sq_lower'][g] <= gb['sq_upper'][g], 'Reactive bounds must be ordered: ' + g)
    rd = numeric_map(data, 'ramp_bounds.down', G)
    ru = numeric_map(data, 'ramp_bounds.up', G)
    require(all(rd[g] <= ru[g] for g in G), 'Ramp bounds must be ordered')
    dt = vector(data, 'period_duration', T)
    require(all(x > 0 for x in dt), 'period_duration must be strictly positive')
    battery = data['battery']
    for name in ('energy', 'apparent_power', 'initial_inventory'):
        numeric_map(data, 'battery.' + name, B)
    for b in B:
        require(battery['apparent_power'][b] >= 0 and
                0 <= battery['initial_inventory'][b] <= battery['energy'][b],
                'Invalid battery bounds or initial inventory: ' + b)
    efficiencies = keyed(data['efficiency_pieces'], B, 'efficiency_pieces')
    for b in B:
        records = efficiencies[b]
        require(isinstance(records, list), 'efficiency_pieces[' + repr(b) + '] must be an array')
        ids = []
        for rec in records:
            p = field(rec, 'piece')
            require(isinstance(p, str), 'Efficiency piece identifiers must be strings')
            ids.append(p)
            number(field(rec, 'alpha'), 'efficiency alpha for ' + b + '/' + p)
            number(field(rec, 'beta'), 'efficiency beta for ' + b + '/' + p)
        require(len(ids) == len(pieces[b]) and set(ids) == set(pieces[b]),
                'Every efficiency piece must appear exactly once for ' + b)
        require(any(rec['beta'] == 0 for rec in records),
                'Efficiency hypograph must have a zero intercept for ' + b)
    costs = data['costs']
    for name, ids in (('investment', B), ('linear', G), ('quadratic', G)):
        values = numeric_map(data, 'costs.' + name, ids)
        if name == 'quadratic':
            require(all(x >= 0 for x in values.values()), 'Assumption A.4 requires nonnegative quadratic costs')
    number(field(costs, 'mismatch'), 'costs.mismatch')
    waiting = vector(data, 'probabilities.waiting', T)
    scenarios = numeric_map(data, 'probabilities.scenario', O)
    require(all(x >= 0 for x in waiting) and all(x >= 0 for x in scenarios.values()),
            'Probability masses must be nonnegative')
    require(close(math.fsum(waiting), 1) and close(math.fsum(scenarios.values()), 1),
            'Each probability marginal must sum to one (validation tolerance 1e-10 relative, 1e-12 absolute)')
    joint = keyed(field(data, 'probabilities.joint'), map(str, range(1, T + 1)), 'probabilities.joint')
    for d in range(1, T + 1):
        row = keyed(joint[str(d)], O, 'probabilities.joint[' + str(d) + ']')
        for o in O:
            x = number(row[o], 'joint probability ' + str(d) + '/' + o)
            require(x >= 0 and close(x, waiting[d - 1] * scenarios[o]),
                    'Joint probability is inconsistent with independence at ' + str(d) + '/' + o)
    require(close(math.fsum(x for row in joint.values() for x in row.values()), 1),
            'Joint probabilities must sum to one')
    recovery = keyed(data['recovery_duration'], O, 'recovery_duration')
    for o in O:
        integer(recovery[o], 'recovery_duration[' + repr(o) + ']', 0)
    R = dict(recovery)
    M = number(field(data, 'M'), 'M')
    lower_M = max([0] + [x for u, v in E for x in (vu[v] - vl[u], vu[u] - vl[v])] +
                  [x for g in G for x in (rd[g] + gb['sp_upper'][g], -ru[g])])
    # Sufficient full-relaxation bound is diagnostic, not an extra source domain.

    # Count complete histories before allocating them. Recovery belongs to
    # the observed parent scenario, not the scenario being summed next.
    by_scenario = {}
    totals = {}
    for t in range(2, T + 1):
        preceding = sum(by_scenario[a][o] for a in range(2, t)
                        for o in O if a + recovery[o] < t)
        by_scenario[t] = {o: 1 + preceding for o in O}
        totals[t] = sum(by_scenario[t].values())
    H = 1 + sum(totals.values())
    K = T + sum(totals[t] * (T - t + 1) for t in totals)
    a, digits = max(1, len(str(H - 1))), len(str(T))
    q = max([4] + [len(compact(o).encode('ascii')) for o in O])
    se = sum(len(compact(e).encode('ascii')) + 3 for e in EK)
    sg = sum(len(compact(g).encode('ascii')) + 3 for g in G)
    tree_bytes = 2 + H * (256 + 4 * a + 4 * digits + q)
    failure_bytes = 2 + H * (a + 64) + K * (2 * digits + 16 + se + sg)
    primary = {key: value for key, value in data.items()
               if key not in ('history_tree', 'failure_indicators')}
    primary_bytes = len(compact(primary).encode('ascii'))
    planned_bytes = primary_bytes + tree_bytes + failure_bytes + 1024
    meta['serialization_planning'] = {
        'primary_bytes': primary_bytes, 'history_bound_bytes': tree_bytes,
        'indicator_bound_bytes': failure_bytes, 'total_bound_bytes': planned_bytes,
        'budget_bytes': 4 * 1024 * 1024,
        'scope': 'Declared instance-serialization planning budget, not a solver memory limit'}
    n, e, g, b = len(N), len(E), len(G), len(B)
    F = sum(len(pieces[x]) for x in B)
    counts = {'H': H, 'K': K,
              'variables': (5*n + 2*e + 2*g + 4*b)*K + b*H + (g+b)*(H-1) + b,
              'linear_constraints': (2*n+2*e+2*g+b+F)*K-e*T-2*g+(g+2*b)*(H-1)+b,
              'quadratic_constraints': (e+b)*K,
              'finite_bound_endpoints': (4*g+6*n+2*b)*K+2*b*H+2*(g+b)*(H-1)+2*b}
    meta['expected_counts'] = counts
    meta['serialization_planning']['legacy_generator_budget_exceeded'] = planned_bytes > 4 * 1024 * 1024
    meta['serialization_planning']['solver_admission_restricted'] = False
    tree = field(data, 'history_tree')
    require(isinstance(tree, list) and len(tree) == H, 'history_tree must contain exactly ' + str(H) + ' nodes')
    nodes = {}
    for rec in tree:
        h = integer(field(rec, 'id'), 'history id', 0)
        require(h < H and h not in nodes, 'History IDs must uniquely cover 0,...,H-1')
        s = integer(field(rec, 'start'), 'history start', 1)
        require(s <= T, 'History start exceeds T')
        parent = field(rec, 'parent_id')
        o = field(rec, 'observed_scenario')
        d = field(rec, 'waiting_offset')
        if h == 0:
            require(s == 1 and parent is None and o is None and d is None,
                    'Root must have start=1 and null parent_id, observed_scenario, waiting_offset')
        else:
            integer(parent, 'history parent_id', 0)
            integer(d, 'history waiting_offset', 1)
            require(parent < H and d <= T and isinstance(o, str) and o in O,
                    'Invalid non-root history parent, offset or scenario')
        nodes[h] = rec
    branches = set()
    child_counts = [0] * H
    for h, rec in nodes.items():
        if h == 0:
            continue
        p, d, o = rec['parent_id'], rec['waiting_offset'], rec['observed_scenario']
        parent = nodes[p]
        expected = parent['start'] + (0 if p == 0 else recovery[parent['observed_scenario']]) + d
        require(rec['start'] == expected, 'Incorrect child start at history ' + str(h))
        key = (p, d, o)
        require(key not in branches, 'Duplicate history branch: ' + repr(key))
        branches.add(key)
        child_counts[p] += 1
    for h, rec in nodes.items():
        eligible_offsets = max(0, T - rec['start'] - (0 if h == 0 else recovery[rec['observed_scenario']]))
        require(child_counts[h] == eligible_offsets * len(O),
                'Incomplete in-horizon branching at history ' + str(h))
    require(sum(T - rec['start'] + 1 for rec in nodes.values()) == K, 'History block count mismatch')
    order = sorted(nodes, key=lambda h: (nodes[h]['start'], h))
    pi = {}
    weights = {}
    by_period = [[] for _ in range(T)]
    fi = keyed(data['failure_indicators'], map(str, range(H)), 'failure_indicators')
    for h in order:
        rec = nodes[h]
        s = rec['start']
        if h == 0:
            pi[h] = 1.0
            observed = None
        else:
            pi[h] = pi[rec['parent_id']] * waiting[rec['waiting_offset'] - 1] * scenarios[rec['observed_scenario']]
            observed = components[rec['observed_scenario']]
        block = fi[str(h)]
        for typ, ids in (('line', EK), ('generator', G)):
            rows = keyed(field(block, typ), map(str, range(s, T+1)),
                         'failure_indicators[' + str(h) + '].' + typ)
            for t in range(s, T+1):
                row = keyed(rows[str(t)], ids, 'failure indicators at ' + str((h, typ, t)))
                for ident in ids:
                    value = row[ident]
                    require(type(value) is int and value in (0, 1), 'Failure indicators must be integer 0 or 1')
                    expected = int(h != 0 and t <= s+recovery[rec['observed_scenario']] and observed['type'] == typ and observed['id'] == ident)
                    require(value == expected, 'Incorrect inclusive failure indicator at ' + repr((h, t, typ, ident)))
        r = 0 if h == 0 else recovery[rec['observed_scenario']]
        for t in range(s, T+1):
            survival = math.fsum(waiting[d-1] for d in range(1, T+1) if s+r+d > t)
            weights[h, t] = pi[h] * survival
            by_period[t-1].append(weights[h, t])
    normalization = [math.fsum(x) for x in by_period]
    require(all(close(x, 1) for x in normalization), 'Complete-history survival weights do not normalize by period')
    meta['probability_validation'] = {
        'period_weight_sums': normalization, 'relative_tolerance': 1e-10,
        'absolute_tolerance': 1e-12, 'renormalized': False,
        'zero_probability_histories_retained': True}
    meta['benchmark_parameters'] = {
        'T': T, 'R': R, 'M_sufficient_relaxation_bound': lower_M,
        'M_meets_sufficient_relaxation_bound': M >= lower_M,
        'generator_upper_by_id': dict(gb['sp_upper']),
        'battery_upper_by_id': dict(battery['apparent_power']),
        'generation_seed': md['seed'], 'input_scale': md['scale']}
    meta['realized_demand_ranges'] = {
        name: {'min': min(x for row in data['demand'][name] for x in row),
               'max': max(x for row in data['demand'][name] for x in row)} for name in ('dp', 'dq')}
    # This tests changes in feasible operational domains, not an invented claim
    # about optimal cost differences or stochastic-policy significance.
    affected = []
    for o in O:
        c = components[o]
        if c['type'] == 'generator':
            ident = c['id']
            active = gb['sp_upper'][ident] > 0 or gb['sq_lower'][ident] < 0 or gb['sq_upper'][ident] > 0
        else:
            active = data['line_data']['W'][c['id']] > 0
        eligible = any(rec['observed_scenario'] == o for rec in nodes.values())
        if active and eligible:
            affected.append(o)
    meta['decision_relevance_checks'] = {
        'nonzero_demand': any(x != 0 for name in ('dp', 'dq') for row in data['demand'][name] for x in row),
        'in_horizon_scenarios_changing_operating_domains': affected,
        'optimal_policy_or_cost_sensitivity_tested': False,
        'scope': 'Structural resource/failure-domain checks; no unperformed economic significance test is claimed'}
    return {'T': T, 'R': R, 'N': N, 'G': G, 'B': B, 'O': O, 'E': E, 'EK': EK,
            'nodes': nodes, 'order': order, 'weights': weights, 'counts': counts,
            'common_voltage': common_voltage}


def memory_sample():
    result = {}
    try:
        import resource
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        result['process_peak_rss_bytes'] = int(peak if sys.platform == 'darwin' else peak * 1024)
    except (ImportError, AttributeError, OSError):
        pass
    try:
        with open('/proc/self/status', encoding='ascii') as handle:
            for line in handle:
                if line.startswith('VmRSS:'):
                    result['process_rss_bytes'] = int(line.split()[1]) * 1024
    except (OSError, ValueError):
        pass
    return result


def build(model, data, vdata, meta):
    T, N, G, B = vdata['T'], vdata['N'], vdata['G'], vdata['B']
    E, EK = vdata['E'], vdata['EK']
    nodes, order = vdata['nodes'], vdata['order']
    sets, gb, battery = data['index_sets'], data['generation_bounds'], data['battery']
    costs, fi, M = data['costs'], data['failure_indicators'], data['M']
    families = {name: {} for name in ('sp', 'sq', 'V', 'P', 'Q', 'w', 'y', 'zp', 'zq', 'u',
                                     'Lp_plus', 'Lp_minus', 'Lq_plus', 'Lq_minus')}
    witness = []
    entity_position = {}
    for names, ids in ((('sp', 'sq'), G), (('V', 'Lp_plus', 'Lp_minus', 'Lq_plus', 'Lq_minus'), N),
                       (('P', 'Q'), EK), (('w', 'y', 'zp', 'zq', 'u'), B)):
        for name in names:
            entity_position[name] = {ident: j for j, ident in enumerate(ids)}

    def variable(name, key, lb=0.0, ub=None, value=0.0):
        if ub is None:
            ub = GRB.INFINITY
        # Gurobi interprets magnitudes >= INFINITY as infinite bounds.
        if lb != -GRB.INFINITY:
            require(math.isfinite(lb) and abs(lb) < GRB.INFINITY,
                    'Finite bound is outside Gurobi representable bound range: ' + repr((name, key, lb)))
        if ub != GRB.INFINITY:
            require(math.isfinite(ub) and abs(ub) < GRB.INFINITY,
                    'Finite bound is outside Gurobi representable bound range: ' + repr((name, key, ub)))
        encoded = [key[0], entity_position[name][key[1]]] + list(key[2:])
        label = name + '[' + ','.join(map(str, encoded)) + ']'
        var = model.addVar(lb=lb, ub=ub, vtype=GRB.CONTINUOUS, name=label)
        families[name][key] = var
        supplied = data.get('feasible_witness', {}).get(name, {})
        witness.append(float(supplied.get(compact(list(key)), value)))
        return var

    sp, sq, V = families['sp'], families['sq'], families['V']
    P, Q, w, u = families['P'], families['Q'], families['w'], families['u']
    y, zp, zq = families['y'], families['zp'], families['zq']
    incidence = {i: [] for i in N}
    for edge, (left, right) in zip(EK, E):
        incidence[left].append((edge, 1))
        incidence[right].append((edge, -1))
    objective = gp.QuadExpr()
    for h in order:
        rec = nodes[h]
        s = rec['start']
        parent = rec['parent_id']
        for bi, b in enumerate(B):
            variable('u', (h, b), ub=battery['apparent_power'][b])
            variable('w', (h, b, s-1), ub=battery['energy'][b], value=battery['initial_inventory'][b])
            if h == 0:
                objective += costs['investment'][b] * u[h, b]
                model.addConstr(w[h, b, 0] == battery['initial_inventory'][b], name='root_initial_inventory[%d]' % bi)
            else:
                model.addConstr(u[h, b] == u[parent, b], name='inherited_investment[%d,%d]' % (h, bi))
                model.addConstr(w[h, b, s-1] == w[parent, b, s-1], name='inherited_energy[%d,%d]' % (h, bi))
        if h != 0:
            for gi, g in enumerate(G):
                variable('sp', (h, g, s-1), lb=gb['sp_lower'][g], ub=gb['sp_upper'][g])
                model.addConstr(sp[h, g, s-1] == sp[parent, g, s-1], name='inherited_active_generation[%d,%d]' % (h, gi))
        for t in range(s, T+1):
            weight = vdata['weights'][h, t]
            for gi, g in enumerate(G):
                failure = fi[str(h)]['generator'][str(t)][g]
                available = 1 - failure
                variable('sp', (h, g, t), lb=gb['sp_lower'][g]*available, ub=gb['sp_upper'][g]*available)
                variable('sq', (h, g, t), lb=gb['sq_lower'][g]*available, ub=gb['sq_upper'][g]*available)
                current = sp[h, g, t]
                objective += (weight * costs['linear'][g]) * current
                objective += (weight * costs['quadratic'][g]) * current * current
                if h != 0 or t >= 2:
                    difference = current - sp[h, g, t-1]
                    relax = failure * M if h != 0 else 0
                    prefix = 'conditional_ramp' if h != 0 else 'nominal_ramp'
                    label = '[%d,%d,%d]' % (h, gi, t)
                    model.addConstr(difference >= data['ramp_bounds']['down'][g]-relax, name=prefix+'_lower'+label)
                    model.addConstr(difference <= data['ramp_bounds']['up'][g]+relax, name=prefix+'_upper'+label)
            for bi, b in enumerate(B):
                key = (h, b, t)
                variable('w', key, ub=battery['energy'][b], value=battery['initial_inventory'][b])
                for name in ('y', 'zp', 'zq'):
                    variable(name, key, lb=-GRB.INFINITY)
                label = '[%d,%d,%d]' % (h, bi, t)
                model.addConstr(w[key] == w[h, b, t-1] - data['period_duration'][t-1]*y[key],
                                name='battery_energy_transition'+label)
                # Native SOC quadratic row, with its essential u >= 0 domain.
                model.addQConstr(zp[key]*zp[key]+zq[key]*zq[key] <= u[h, b]*u[h, b],
                                 name='battery_output_capacity'+label)
                for li, piece in enumerate(data['efficiency_pieces'][b]):
                    model.addConstr(zp[key] <= piece['alpha']*y[key]+piece['beta'],
                                    name='battery_efficiency[%d,%d,%d,%d]' % (h, bi, t, li))
            for ni, i in enumerate(N):
                key = (h, i, t)
                variable('V', key, lb=data['voltage_bounds']['lower'][i],
                         ub=data['voltage_bounds']['upper'][i], value=vdata['common_voltage'])
                for suffix, demand in (('p', data['demand']['dp'][ni][t-1]),
                                       ('q', data['demand']['dq'][ni][t-1])):
                    for sign, point in (('plus', max(demand, 0)), ('minus', max(-demand, 0))):
                        var = variable('L'+suffix+'_'+sign, key, value=point)
                        objective += (weight * costs['mismatch']) * var
            for ei, (edge, (left, right)) in enumerate(zip(EK, E)):
                key = (h, edge, t)
                variable('P', key, lb=-GRB.INFINITY)
                variable('Q', key, lb=-GRB.INFINITY)
                failure = fi[str(h)]['line'][str(t)][edge]
                thermal_rhs = (1-failure)*data['line_data']['W'][edge]**2
                require(math.isfinite(thermal_rhs), 'Line thermal RHS overflows finite arithmetic: ' + edge)
                label = '[%d,%d,%d]' % (h, ei, t)
                model.addQConstr(P[key]*P[key]+Q[key]*Q[key] <= thermal_rhs, name='line_thermal_limit'+label)
                residual = V[h, right, t]-V[h, left, t]+2*(data['line_data']['R'][edge]*P[key]+data['line_data']['X'][edge]*Q[key])
                if h == 0:
                    model.addConstr(residual == 0, name='nominal_voltage_equality'+label)
                else:
                    model.addConstr(residual >= -failure*M, name='conditional_voltage_lower'+label)
                    model.addConstr(residual <= failure*M, name='conditional_voltage_upper'+label)
            for ni, i in enumerate(N):
                key = (h, i, t)
                for suffix, battery_vars, generation_vars, flows, demand in (
                    ('p', zp, sp, P, data['demand']['dp'][ni][t-1]),
                    ('q', zq, sq, Q, data['demand']['dq'][ni][t-1])):
                    lhs = (gp.quicksum(battery_vars[h, b, t] for b in sets['B_i'][i]) +
                           gp.quicksum(generation_vars[h, g, t] for g in sets['G_i'][i]) - demand +
                           families['L'+suffix+'_plus'][key] - families['L'+suffix+'_minus'][key])
                    rhs = gp.quicksum(sign*flows[h, edge, t] for edge, sign in incidence[i])
                    model.addConstr(lhs == rhs, name=('active' if suffix == 'p' else 'reactive')+'_nodal_balance[%d,%d,%d]' % (h, ni, t))
    model.setObjective(objective, GRB.MINIMIZE)
    model.update()
    counts = vdata['counts']
    require(model.NumVars == counts['variables'], 'Internal error: variable count does not match canonical count')
    require(model.NumConstrs == counts['linear_constraints'], 'Internal error: linear row count does not match canonical count')
    require(model.NumQConstrs == counts['quadratic_constraints'], 'Internal error: quadratic row count does not match canonical count')
    endpoints = sum(int(v.LB > -GRB.INFINITY)+int(v.UB < GRB.INFINITY) for v in model.getVars())
    require(endpoints == counts['finite_bound_endpoints'], 'Finite bound endpoint count mismatch; some finite input bounds may exceed Gurobi representability')
    meta['actual_counts'] = {'variables': model.NumVars, 'linear_constraints': model.NumConstrs,
                             'quadratic_constraints': model.NumQConstrs, 'finite_bound_endpoints': endpoints}
    meta['variable_name_convention'] = 'Names use ordered equipment positions; result keys use compact JSON arrays of original [history, identifier, period] indices (u omits period).'
    return families, witness


def evaluate_linear(expr, point):
    return expr.getConstant() + math.fsum(expr.getCoeff(i)*point[expr.getVar(i).index] for i in range(expr.size()))


def evaluate_quadratic(expr, point):
    return evaluate_linear(expr.getLinExpr(), point) + math.fsum(
        expr.getCoeff(i)*point[expr.getVar1(i).index]*point[expr.getVar2(i).index]
        for i in range(expr.size()))


def verify_witness(model, point, data, meta):
    """Evaluate a witness against every constructed row; never fix decisions."""
    maxima = {'bounds': 0.0, 'linear': 0.0, 'quadratic': 0.0}
    scaled_maximum = 0.0
    worst = None

    def record(group, violation, scale, label):
        nonlocal scaled_maximum, worst
        require(math.isfinite(violation) and math.isfinite(scale), 'Nonfinite witness evaluation at ' + label)
        maxima[group] = max(maxima[group], violation)
        scaled = violation / max(1.0, scale)
        if scaled > scaled_maximum:
            scaled_maximum, worst = scaled, label

    for var in model.getVars():
        value = point[var.index]
        if var.LB > -GRB.INFINITY:
            record('bounds', max(0.0, var.LB-value), max(abs(value), abs(var.LB)), var.VarName+':LB')
        if var.UB < GRB.INFINITY:
            record('bounds', max(0.0, value-var.UB), max(abs(value), abs(var.UB)), var.VarName+':UB')
    for group, rows in (('linear', model.getConstrs()), ('quadratic', model.getQConstrs())):
        for con in rows:
            if group == 'linear':
                lhs = evaluate_linear(model.getRow(con), point)
                rhs, sense, label = con.RHS, con.Sense, con.ConstrName
            else:
                lhs = evaluate_quadratic(model.getQCRow(con), point)
                rhs, sense, label = con.QCRHS, con.QCSense, con.QCName
            violation = abs(lhs-rhs) if sense == '=' else max(0.0, lhs-rhs if sense == '<' else rhs-lhs)
            record(group, violation, max(abs(lhs), abs(rhs)), label)
    obj = model.getObjective()
    objective = evaluate_quadratic(obj, point) if isinstance(obj, gp.QuadExpr) else evaluate_linear(obj, point)
    expected = data.get('metadata', {}).get('generation_validation', {}).get('witness_objective')
    require(math.isfinite(objective), 'Witness objective is not finite in machine arithmetic')
    meta['witness_validation'] = {
        'max_absolute_violations': maxima, 'max_scaled_violation': scaled_maximum,
        'worst_row_or_bound': worst, 'scaled_feasibility_tolerance': 1e-8,
        'evaluated_objective': objective, 'expected_objective': expected,
        'objective_lower_bound_from_input_signs': None,
        'all_rows_and_bounds_evaluated': True,
        'not_an_optimizer_incumbent': True}
    require(max(maxima.values()) <= 1e-6, 'Supplied witness violates original model: ' + str(worst))
    if expected is not None:
        require(close(objective, expected), 'Supplied witness objective identity failed')


def safe_attr(model, name):
    try:
        value = model.getAttr(name)
        if isinstance(value, (int, float)) and math.isfinite(value):
            return value
    except (gp.GurobiError, AttributeError):
        pass
    return None


def statistics(model):
    result = {}
    for name in ('NumVars', 'NumConstrs', 'NumQConstrs', 'NumNZs', 'NumQNZs', 'NumQCNZs',
                 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS',
                 'MinBound', 'MaxBound', 'MinQObjCoeff', 'MaxQObjCoeff',
                 'MinQCCoeff', 'MaxQCCoeff', 'MinQCLCoeff', 'MaxQCLCoeff',
                 'MinQCRHS', 'MaxQCRHS'):
        value = safe_attr(model, name)
        if value is not None:
            result[name] = value
    return result


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED',
             'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT',
             'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT',
             'WORK_LIMIT', 'MEM_LIMIT')
    for name in names:
        if hasattr(GRB, name) and getattr(GRB, name) == code:
            return name
    return 'STATUS_' + str(code)


def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate JSON object key: ' + repr(key))
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError('Nonfinite JSON constant is not allowed: ' + value)



# Embedded original-model audit; no external helper dependency.
"""Paper 06 original-model arithmetic audit; no optimization or guard changes.

Capture immediately after building/verifying the original model and BEFORE adding
epigraph auxiliaries. After a solve, pass only the original variable coordinates
to audit_original_assignment. Report the resulting original objective, while
retaining native epigraph objective/status separately. This module never changes
the model, solver status, budget, receipt, or an acceptance decision.
"""

import math


def _finite(value, label):
    value = float(value)
    if not math.isfinite(value):
        raise ValueError(label + ' must be finite')
    return value


def _bound(value, lower):
    """JSON-safe None for a valid unbounded side, never NaN/wrong-side infinity."""
    value = float(value)
    if math.isnan(value):
        raise ValueError('Original bound must not be NaN')
    # Gurobi treats magnitudes >= 1e100 as infinite; some versions expose inf.
    if lower and value <= -1e100:
        return None
    if not lower and value >= 1e100:
        return None
    if not math.isfinite(value) or (lower and value >= 1e100) or (not lower and value <= -1e100):
        raise ValueError('Original bound has wrong-side infinity')
    return value


def _expression(expr):
    """Plain, independently evaluable coefficients in original variable order."""
    quadratic = hasattr(expr, 'getLinExpr')
    linear = expr.getLinExpr() if quadratic else expr
    out = {
        'constant': _finite(linear.getConstant(), 'expression constant'),
        'linear': [(int(linear.getVar(i).index),
                    _finite(linear.getCoeff(i), 'linear coefficient'))
                   for i in range(linear.size())],
        'quadratic': [],
    }
    if quadratic:
        out['quadratic'] = [
            (int(expr.getVar1(i).index), int(expr.getVar2(i).index),
             _finite(expr.getCoeff(i), 'quadratic coefficient'))
            for i in range(expr.size())]
    return out


def capture_original_model(model):
    """Read-only capture of this continuous linear/quadratic model."""
    model.update()
    if model.ModelSense != 1:
        raise ValueError('This helper requires minimization')
    if model.NumGenConstrs or model.NumSOS:
        raise ValueError('Unsupported original general/SOS constraints')
    variables = model.getVars()
    if any(var.VType != 'C' for var in variables):
        raise ValueError('This helper is for the continuous Paper 06 model')
    if any(var.index != i for i, var in enumerate(variables)):
        raise ValueError('Original variable indices are not contiguous')
    return {
        'variables': [
            {'name': var.VarName, 'lower': _bound(var.LB, True),
             'upper': _bound(var.UB, False)}
            for var in variables],
        'linear': [
            {'name': row.ConstrName, 'sense': row.Sense,
             'rhs': _finite(row.RHS, 'linear right hand side'),
             'expression': _expression(model.getRow(row))}
            for row in model.getConstrs()],
        'quadratic': [
            {'name': row.QCName, 'sense': row.QCSense,
             'rhs': _finite(row.QCRHS, 'quadratic right hand side'),
             'expression': _expression(model.getQCRow(row))}
            for row in model.getQConstrs()],
        'objective': _expression(model.getObjective()),
    }


def _evaluate(expression, values):
    return math.fsum(
        [expression['constant']]
        + [coefficient * values[i] for i, coefficient in expression['linear']]
        + [coefficient * values[i] * values[j]
           for i, j, coefficient in expression['quadratic']])


def audit_original_assignment(snapshot, values, *, reported_objective=None,
                              native_epigraph_objective=None,
                              constraint_tolerance=1e-6,
                              objective_tolerance=1e-7):
    """Return the existing execution_evidence.original_model_validation schema.

    If reported_objective is omitted, the caller is explicitly choosing to
    serialize the independently evaluated original objective. The returned value
    is not a relabeling of native ObjVal. Native epigraph slack is recorded
    separately and never used to relax the original objective consistency check.
    """
    constraint_tolerance = _finite(constraint_tolerance, 'constraint tolerance')
    objective_tolerance = _finite(objective_tolerance, 'objective tolerance')
    if constraint_tolerance < 0 or objective_tolerance < 0:
        raise ValueError('Tolerances must be nonnegative')
    if len(values) != len(snapshot['variables']):
        raise ValueError('Incomplete original assignment')
    values = [_finite(value, 'original variable value') for value in values]
    maxima = {'bounds': [0.0, None], 'linear': [0.0, None],
              'quadratic': [0.0, None]}
    failures = 0

    def record(family, violation, location):
        nonlocal failures
        violation = _finite(violation, 'original constraint residual')
        if violation > maxima[family][0]:
            maxima[family] = [violation, location]
        if violation > constraint_tolerance:
            failures += 1

    for variable, value in zip(snapshot['variables'], values):
        lower = variable['lower']
        upper = variable['upper']
        record('bounds', max(0.0, lower - value if lower is not None else 0.0,
                             value - upper if upper is not None else 0.0),
               variable['name'])
    for family in ('linear', 'quadratic'):
        for row in snapshot[family]:
            delta = _finite(_evaluate(row['expression'], values) - row['rhs'],
                            'original row residual')
            if row['sense'] == '=':
                violation = abs(delta)
            elif row['sense'] == '<':
                violation = max(0.0, delta)
            elif row['sense'] == '>':
                violation = max(0.0, -delta)
            else:
                raise ValueError('Unsupported row sense: ' + str(row['sense']))
            record(family, violation, row['name'])

    original = _finite(_evaluate(snapshot['objective'], values),
                       'independently evaluated original objective')
    reported = original if reported_objective is None else _finite(
        reported_objective, 'reported original objective')
    difference = reported - original
    audit = {
        'passed': failures == 0 and abs(difference) <= objective_tolerance,
        'scope': 'Every original variable bound and linear/quadratic row; '
                 'epigraph auxiliaries excluded and checked by the native guard.',
        'checked_original_variables': len(snapshot['variables']),
        'checked_original_linear_rows': len(snapshot['linear']),
        'checked_original_quadratic_rows': len(snapshot['quadratic']),
        'constraint_absolute_tolerance': constraint_tolerance,
        'objective_absolute_tolerance': objective_tolerance,
        'maximum_bound_violation': maxima['bounds'],
        'maximum_linear_violation': maxima['linear'],
        'maximum_quadratic_violation': maxima['quadratic'],
        'rows_or_bounds_exceeding_tolerance': failures,
        'original_objective_evaluated': original,
        'reported_minus_original_objective': difference,
        'objective_to_serialize': reported,
        'objective_units': 'unscaled original paper/model cost',
        'native_status_unchanged': True,
        'does_not_certify_independent_optimality': True,
    }
    if native_epigraph_objective is not None:
        native = _finite(native_epigraph_objective, 'native epigraph objective')
        audit['native_epigraph_objective_original_units'] = native
        audit['native_epigraph_minus_original_objective'] = native - original
        audit['native_objective_is_separate_from_reported_original_cost'] = True
    return audit


# Integration outline (not executed by this module):
#
# original_snapshot = capture_original_model(model)  # before epigraph extension
# original_variables = tuple(model.getVars())
# ... exact local epigraph extension; normal budget-guarded model.optimize ...
# if model.SolCount:
#     audit = audit_original_assignment(
#         original_snapshot, model.getAttr('X', original_variables),
#         native_epigraph_objective=model.ObjVal)
#     meta['original_model_validation'] = audit
#     meta['native_epigraph_objective'] = float(model.ObjVal)
#     result['objective_value'] = audit['objective_to_serialize']
#     # Keep actual native status. An audit failure is rejected by the existing
#     # execution_evidence gate; never relabel it OPTIMAL/accepted.
#
# Current guarded_local.admitted_interruption additionally requires reported
# objective ~= native ObjVal. It may reject a correct original-objective result
# when epigraph slack exceeds its fixed 1e-7 comparison tolerance. This helper
# deliberately does NOT bypass that check or change the common guard. OPTIMAL
# and ordinary original-model audit paths need no guard modification.

def _atomic_result_write(path, payload):
    directory = os.path.dirname(os.path.abspath(path))
    os.makedirs(directory, exist_ok=True)
    temporary = path + '.tmp'
    with open(temporary, 'w', encoding='utf-8') as handle:
        json.dump(payload, handle, ensure_ascii=True, separators=(',', ':'), allow_nan=False)
        handle.write('\n')
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temporary, path)


def _audit_epigraph_assignment(auxiliaries, original_values, tolerance=1e-6):
    max_row, max_bound = 0.0, 0.0
    worst_row, worst_bound = None, None
    failed_rows = 0
    for item in auxiliaries:
        value = _finite(item['variable'].X, 'epigraph value')
        original = original_values[item['original_index']]
        violation = max(0.0, _finite(item['row_coefficient'] * original * original - value,
                                    'epigraph row residual'))
        bound_violation = max(0.0, -value)
        if violation > max_row:
            max_row, worst_row = violation, item['row'].QCName
        if bound_violation > max_bound:
            max_bound, worst_bound = bound_violation, item['variable'].VarName
        failed_rows += int(violation > tolerance) + int(bound_violation > tolerance)
    return {
        'passed': failed_rows == 0, 'absolute_tolerance': tolerance,
        'bound_absolute_tolerance': tolerance,
        'max_equality_residual': 0.0, 'max_inequality_violation': max_row,
        'max_bound_violation': max_bound, 'max_integrality_violation': 0.0,
        'integrality_tolerance': 1e-5, 'rows_exceeding_tolerance': failed_rows,
        'counts_checked': {'auxiliary_variables': len(auxiliaries),
                           'auxiliary_quadratic_rows': len(auxiliaries)},
        'worst_locations': {'max_equality_residual': None,
                            'max_inequality_violation': worst_row,
                            'max_bound_violation': worst_bound,
                            'max_integrality_violation': None},
        'scope': 'Every introduced epigraph row and nonnegative auxiliary bound; '
                 'all original coordinates are audited separately.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    with open(args.instance,encoding='utf-8-sig') as handle:device_data=json.load(handle)
    if device_data.get('storage_grid_encoding')=='metered_storage_sites_v1':
        import subprocess,pathlib,storage_assets
        if not math.isfinite(args.time_limit) or not 0<args.time_limit<=3600:parser.error('Use a per-instance time limit in (0, 3600]')
        if args.validate_only:
            metadata={};validate(device_data['grid'],metadata)
            metadata['physical_model']=storage_assets.dimensions(device_data)
            _atomic_result_write(args.output,dict(status='VALIDATED',instance_id=device_data['grid']['metadata']['instance_id'],objective_value=None,runtime_seconds=0.,solver_metadata=metadata))
            return 0
        return subprocess.run([sys.executable,'-B',str(pathlib.Path(__file__).resolve().parents[1]/'generator.py'),'--instance',args.instance,'--solve','--out',args.output,'--time-limit',str(args.time_limit)]).returncode
    del device_data

    meta = {
        'raw_status': None, 'requested_solver_time_seconds': None,
        'consumed_solver_time_seconds': 0.0, 'status_rechecks': [],
        'numerical_warnings': [],
        'formulation': 'Complete finite-horizon full-history operative benchmark; explicit entry states and local investment copies',
        'benchmark_contract_sha256': '96387289e4c5f1ee59df59cfd6dcfa24a509218022501cebc3a7a43edabefdc4',
        'source_scope': 'User-approved 2026-11-13 executable clarification of the selected full-history model',
        'efficiency_model': 'Every affine row of the authors selected hypograph relaxation',
        'memory_limits': {'MemLimit': 'unlimited', 'SoftMemLimit': 'unlimited'},
        'solver_calls': [], 'numerical_attempts': [], 'maximum_modes': 4,
        'per_mode_native_time_cap_seconds': None,
        'per_mode_budget_policy': 'share remaining wall time across untried numerical modes',
        'fixed_original_and_auxiliary_absolute_tolerance': 1e-6,
    }
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': None, 'mip_gap': None,
              'solver_metadata': meta, 'error': None}
    model = None
    environment = None
    consumed = 0.0
    deadline = time.perf_counter() + args.time_limit
    export_reserve = min(45.0, args.time_limit * .03)
    def remaining_search():
        return max(0.0,deadline - time.perf_counter() - export_reserve)
    warning_seen = set()
    attempts_path = args.output + '.attempts.json'

    def persist_attempts(event):
        payload = {'instance_id': result['instance_id'], 'event': event,
                   'requested_budget_seconds': meta['requested_solver_time_seconds'],
                   'consumed_native_seconds': consumed,
                   'remaining_requested_seconds': max(0.0, args.time_limit - consumed),
                   'attempts': meta['numerical_attempts'],
                   'native_calls': meta['solver_calls'],
                   'actual_original_counts': meta.get('actual_counts'),
                   'status_rechecks': meta['status_rechecks']}
        _atomic_result_write(attempts_path, payload)
        latest = meta['numerical_attempts'][-1] if meta['numerical_attempts'] else {}
        print(json.dumps({'paper06_exact_conic_event': event,
                          'instance_id': result['instance_id'],
                          'attempt': latest.get('attempt'), 'mode': latest.get('mode'),
                          'status': latest.get('status'), 'state': latest.get('state'),
                          'strict_audits_passed': latest.get('strict_audits_passed'),
                          'consumed_native_seconds': consumed}, ensure_ascii=True), flush=True)

    try:
        with open(args.instance, 'r', encoding='utf-8') as handle:
            data = json.load(handle, object_pairs_hook=reject_duplicate_keys, parse_constant=reject_constant)
        result['instance_id'] = field(data, 'metadata.instance_id')
        require(isinstance(result['instance_id'], str), 'metadata.instance_id must be a string')
        require(math.isfinite(args.time_limit) and args.time_limit > 0,
                '--time-limit must be finite and strictly positive')
        meta['requested_solver_time_seconds'] = args.time_limit
        validated = validate(data, meta)
        global gp, GRB
        import gurobipy as gp
        from gurobipy import GRB
        meta['gurobi_version'] = list(gp.gurobi.version())
        environment = gp.Env(empty=True)
        environment.setParam('LogToConsole', 0)
        environment.start()
        model = gp.Model('full_history_stochastic_OPF', env=environment)
        defaults = {name: getattr(model.Params, name)
                    for name in ('Aggregate', 'BarQCPConvTol', 'DualReductions')}
        model.Params.Threads = 2
        model.Params.NodefileStart = 0.5
        model.Params.TimeLimit = args.time_limit
        model.Params.NonConvex = 0
        model.Params.LogToConsole = 1
        # NumericFocus, ScaleFlag and BarHomogeneous remain untouched defaults.
        require(float(model.Params.FeasibilityTol) == 1e-6,
                'The original fixed feasibility tolerance must remain 1e-6')
        meta['parameters'] = {'Threads': 2, 'NodefileStart': 0.5,
                              'TimeLimit': args.time_limit, 'NonConvex': 0}
        meta['untouched_numerical_parameters'] = {
            name: getattr(model.Params, name)
            for name in ('NumericFocus', 'ScaleFlag', 'BarHomogeneous')}
        meta['mode_parameter_defaults'] = defaults
        try:
            model.Params.InfUnbdInfo = 1
            meta['parameters']['InfUnbdInfo'] = 1
        except gp.GurobiError as exc:
            meta['inf_unbd_info_unavailable'] = str(exc)
        meta['memory_before_construction'] = memory_sample()
        families, witness = build(model, data, validated, meta)
        meta['memory_after_construction'] = memory_sample()
        meta['coefficient_statistics'] = statistics(model)
        if data.get('feasible_witness'):
            verify_witness(model, witness, data, meta)
        else:
            meta['witness_validation'] = {'performed': False, 'reason': 'Optional witness absent; model remains executable'}
        del witness
        original_snapshot = capture_original_model(model)
        original_variables = tuple(model.getVars())
        original_linear_rows = tuple(model.getConstrs())
        original_quadratic_rows = tuple(model.getQConstrs())
        source_objective = gp.QuadExpr(model.getObjective())
        auxiliaries = []
        original_counts = (len(original_variables), len(original_linear_rows), len(original_quadratic_rows))
        meta['exact_reformulation'] = {
            'kind': 'local positive diagonal quadratic objective epigraph',
            'original_rows_variables_and_domains_retained': True,
            'projection_proof': 'Every original feasible x extends with t=x^2 '
                '(unweighted), or t=c*x^2 (weighted). Every extended point projects '
                'to an original feasible x. Positive objective coefficients make '
                'the minimal extension attain exactly the original objective.',
            'output_policy': 'Report independently recomputed original objective; '
                'native epigraph objective, scaling, gap and raw status are separate.',
        }
        modes = [
            {'name': 'unweighted_defaults', 'weighted': False,
             'aggregate': defaults['Aggregate'], 'bar_qcp_tol': defaults['BarQCPConvTol'], 'divisor': 1.0},
            {'name': 'unweighted_no_aggregation_tight_barrier', 'weighted': False,
             'aggregate': 0, 'bar_qcp_tol': 1e-9, 'divisor': 1.0},
            {'name': 'unweighted_no_aggregation_scaled', 'weighted': False,
             'aggregate': 0, 'bar_qcp_tol': defaults['BarQCPConvTol'], 'divisor': 1000.0},
            {'name': 'weighted_defaults', 'weighted': True,
             'aggregate': defaults['Aggregate'], 'bar_qcp_tol': defaults['BarQCPConvTol'], 'divisor': 1.0},
        ]
        meta['numerical_modes'] = modes

        def callback(cbmodel, where):
            if where == GRB.Callback.MESSAGE:
                try:
                    message = cbmodel.cbGet(GRB.Callback.MSG_STRING).strip()
                    lower = message.lower()
                    tokens = ('warning', 'numerical', 'ill-condition', 'unstable', 'large coefficient',
                              'large rhs', 'large bound', 'unscaled violation', 'quad precision')
                    if any(token in lower for token in tokens) and message not in warning_seen:
                        warning_seen.add(message)
                        meta['numerical_warnings'].append(message)
                except Exception as exc:
                    meta.setdefault('callback_diagnostic_error', str(exc))

        def solver_call(kind, limit, operation, attempt=None):
            nonlocal consumed
            require(math.isfinite(limit) and 0 < limit <= args.time_limit,
                    'Native time must fit the supplied single-instance budget')
            require(limit <= max(0.0, args.time_limit - consumed),
                    'Native call would exceed the remaining requested budget')
            model.Params.TimeLimit = limit
            call = {'kind': kind, 'time_limit_seconds': limit, 'state': 'running',
                    'attempt': None if attempt is None else attempt['attempt']}
            meta['solver_calls'].append(call)
            persist_attempts('native_call_start')
            started = time.perf_counter()
            try:
                operation()
                call['state'] = 'complete'
            except Exception as exc:
                call.update(state='failed', error=type(exc).__name__ + ': ' + str(exc))
                raise
            finally:
                elapsed = time.perf_counter() - started
                if kind.startswith('optimize') and call['state'] == 'complete':
                    runtime = safe_attr(model, 'Runtime')
                    if runtime is not None:
                        elapsed = max(elapsed, runtime)
                        call['native_runtime_seconds'] = runtime
                consumed += elapsed
                call['elapsed_seconds'] = elapsed
                meta['consumed_solver_time_seconds'] = consumed
                if attempt is not None:
                    attempt['elapsed_native_seconds'] += elapsed
                if kind.startswith('optimize') and call['state'] == 'complete':
                    call.update(raw_status=int(model.Status), status=status_name(int(model.Status)),
                                sol_count=int(model.SolCount))
                persist_attempts('native_call_end')

        def prepare_mode(mode):
            nonlocal auxiliaries
            # Clear auxiliary references before removing only the rows/variables
            # introduced by this candidate. Original rows are never removed.
            model.reset()
            model.setObjective(source_objective, GRB.MINIMIZE)
            model.update()
            if auxiliaries:
                model.remove([item['row'] for item in auxiliaries])
                model.update()
                model.remove([item['variable'] for item in auxiliaries])
                model.update()
                auxiliaries = []
            require((model.NumVars, model.NumConstrs, model.NumQConstrs) == original_counts,
                    'Mode cleanup altered original counts')
            require(all(var.index == i for i, var in enumerate(original_variables)),
                    'Mode cleanup altered original variable order')
            model.Params.Aggregate = mode['aggregate']
            model.Params.BarQCPConvTol = mode['bar_qcp_tol']
            model.Params.DualReductions = defaults['DualReductions']
            objective = gp.LinExpr(source_objective.getLinExpr())
            # Validate every term before modifying the model.
            terms = []
            for i in range(source_objective.size()):
                coefficient = _finite(source_objective.getCoeff(i), 'square cost')
                left, right = source_objective.getVar1(i), source_objective.getVar2(i)
                require(left.sameAs(right) and coefficient >= 0,
                        'Only nonnegative diagonal square costs are supported')
                if coefficient > 0:
                    terms.append((i, left, coefficient))
            for i, variable, coefficient in terms:
                auxiliary = model.addVar(lb=0.0, name='generation_cost_epigraph[%d]' % i)
                row_coefficient = coefficient if mode['weighted'] else 1.0
                row = model.addQConstr(row_coefficient * variable * variable <= auxiliary,
                                       name='generation_cost_square[%d]' % i)
                objective += (1.0 if mode['weighted'] else coefficient) * auxiliary
                auxiliaries.append({'variable': auxiliary, 'row': row,
                                    'original_index': variable.index,
                                    'row_coefficient': row_coefficient,
                                    'original_cost_coefficient': coefficient})
            model.setObjective(objective / mode['divisor'], GRB.MINIMIZE)
            model.update()
            require((model.NumVars, model.NumConstrs, model.NumQConstrs) ==
                    (original_counts[0] + len(terms), original_counts[1], original_counts[2] + len(terms)),
                    'Extended model counts are inconsistent')

        if args.validate_only:
            result['status'] = 'VALIDATED'
            result['runtime_seconds'] = 0.0
            meta['raw_status'] = int(model.Status)
            persist_attempts('validated_only_no_optimization')
        else:
            for number, mode in enumerate(modes, 1):
                remaining = remaining_search()
                if remaining <= 0:
                    meta['remaining_modes_skipped'] = 'Requested native budget exhausted'
                    break
                attempt = {'attempt': number, 'mode': mode['name'], 'state': 'preparing',
                           'parameters': {'Aggregate': mode['aggregate'],
                                          'BarQCPConvTol': mode['bar_qcp_tol']},
                           'weighted_epigraph': mode['weighted'],
                           'objective_divisor': mode['divisor'],
                           'remaining_before_seconds': remaining,
                           'elapsed_native_seconds': 0.0,
                           'original_model_validation': None, 'auxiliary_validation': None}
                meta['numerical_attempts'].append(attempt)
                persist_attempts('mode_prepare')
                prepare_mode(mode)
                attempt['state'] = 'running'
                limit = remaining_search()/(len(modes)-number+1)
                if limit <= 0: break
                attempt['allocated_search_seconds'] = limit
                solver_call('optimize', limit, lambda: model.optimize(callback), attempt)
                code = int(model.Status)
                if code == GRB.INF_OR_UNBD:
                    remaining = min(remaining_search(), limit - attempt['elapsed_native_seconds'])
                    if remaining > 0:
                        model.Params.DualReductions = 0
                        model.reset()
                        retry = {'attempt': number, 'parameter_changes': {'DualReductions': 0},
                                 'same_mathematical_model': True, 'time_limit_seconds': remaining}
                        meta['status_rechecks'].append(retry)
                        solver_call('optimize_status_recheck', remaining, lambda: model.optimize(callback), attempt)
                        code = int(model.Status)
                        retry.update(raw_status=code, status=status_name(code), incumbent_found=model.SolCount > 0)
                    else:
                        attempt['status_recheck_skipped'] = 'No time remains within this mode/shared budget'
                attempt.update(state='complete', raw_status=code, status=status_name(code),
                               sol_count=int(model.SolCount), strict_audits_passed=False)
                result.update(status=status_name(code), objective_value=None, variables={}, mip_gap=None)
                for key in ('original_model_validation', 'incumbent_verification', 'native_epigraph_objective',
                            'native_epigraph_objective_original_units', 'native_epigraph_minus_original_objective',
                            'objective_bound_original_units', 'constr_vio', 'bound_vio', 'int_vio'):
                    meta.pop(key, None)
                meta.update(raw_status=code, sol_count=int(model.SolCount),
                            last_optimization_runtime_seconds=safe_attr(model, 'Runtime'),
                            selected_mode=mode['name'], objective_divisor=mode['divisor'])
                if model.SolCount > 0:
                    values = model.getAttr('X', original_variables)
                    native = _finite(model.ObjVal, 'native epigraph objective')
                    native_original_units = _finite(native * mode['divisor'], 'native original-unit objective')
                    audit = audit_original_assignment(original_snapshot, values,
                                                       native_epigraph_objective=native_original_units)
                    auxiliary_audit = _audit_epigraph_assignment(auxiliaries, values)
                    native_quality = {name: safe_attr(model, name)
                                      for name in ('MaxVio', 'ConstrVio', 'BoundVio')}
                    native_quality_passed = all(value is not None and 0 <= value <= 1e-6
                                                for value in native_quality.values())
                    auxiliary_audit['native_quality'] = native_quality
                    auxiliary_audit['native_quality_passed'] = native_quality_passed
                    auxiliary_audit['passed'] = auxiliary_audit['passed'] and native_quality_passed
                    native_values = {
                        name: {compact(list(key)): float(var.X) for key, var in group.items()}
                        for name, group in families.items()}
                    try:
                        source_audit = check_source_equations(
                            data, values=native_values,
                            objective=audit['original_objective_evaluated'], tolerance=1e-6)
                    except Exception as exc:
                        source_audit = {'passed': False, 'absolute_tolerance': 1e-6,
                                        'error': type(exc).__name__ + ': ' + str(exc)}
                    # Preserve the raw built-row audit separately. The public gate
                    # also requires independent source equations and Bellman cost.
                    audit['built_row_audit_passed'] = audit['passed']
                    audit['source_equation_validation'] = source_audit
                    audit['passed'] = audit['passed'] and source_audit['passed']
                    strict_passed = audit['passed'] and auxiliary_audit['passed']
                    attempt.update(original_model_validation=audit, auxiliary_validation=auxiliary_audit,
                                   native_epigraph_objective=native,
                                   native_epigraph_objective_original_units=native_original_units,
                                   native_epigraph_minus_original_objective=native_original_units-audit['original_objective_evaluated'],
                                   strict_audits_passed=strict_passed)
                    meta['original_model_validation'] = audit
                    meta['incumbent_verification'] = auxiliary_audit
                    meta['native_epigraph_objective'] = native
                    meta['native_epigraph_objective_original_units'] = native_original_units
                    meta['native_epigraph_minus_original_objective'] = attempt['native_epigraph_minus_original_objective']
                    result['objective_value'] = audit['objective_to_serialize']
                    result['variables'] = native_values
                    native_bound = safe_attr(model, 'ObjBound')
                    if native_bound is not None:
                        attempt['native_objective_bound'] = native_bound
                        attempt['objective_bound_original_units'] = native_bound * mode['divisor']
                        meta['objective_bound_original_units'] = attempt['objective_bound_original_units']
                    for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
                        value = safe_attr(model, attr)
                        if value is not None:
                            meta[key] = value
                persist_attempts('mode_complete')
                # A native NUMERIC status is not reclassified, even if it contains
                # a feasible point. Try the next finite mode, retaining its audit.
                if attempt['strict_audits_passed'] and code != GRB.NUMERIC:
                    meta['selected_attempt'] = number
                    break
                if code in (GRB.INFEASIBLE, GRB.UNBOUNDED):
                    meta['remaining_modes_skipped'] = 'Native infeasibility/unboundedness diagnosis retained'
                    break
                if number < len(modes):
                    attempt['next_mode_reason'] = ('Original/auxiliary strict audit failed'
                                                  if model.SolCount else 'No incumbent or numerical failure')
                    persist_attempts('mode_retry_decision')
            if model is not None and int(model.Status) == GRB.INFEASIBLE:
                remaining = remaining_search()
                if remaining > 0:
                    try:
                        solver_call('compute_IIS', remaining, model.computeIIS)
                        meta['iis_constraint_names'] = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
                        meta['iis_quadratic_constraint_names'] = [row.QCName for row in model.getQConstrs() if row.IISQConstr]
                        meta['iis_bounds'] = [{'variable': var.VarName, 'lower': bool(var.IISLB), 'upper': bool(var.IISUB)}
                                              for var in model.getVars() if var.IISLB or var.IISUB]
                        meta['iis_minimal'] = bool(model.IISMinimal)
                    except Exception as exc:
                        meta['iis_error'] = str(exc)
                else:
                    meta['iis_skipped'] = 'No requested native budget remains'
            result['runtime_seconds'] = consumed
    except Exception as exc:
        result.update(status='ERROR', error=type(exc).__name__ + ': ' + str(exc),
                      objective_value=None, variables={}, mip_gap=None, runtime_seconds=consumed)
        meta['exception_traceback'] = traceback.format_exc()
        if meta['numerical_attempts']:
            meta['numerical_attempts'][-1].update(state='failed', error=result['error'])
        if model is not None:
            try:
                meta['raw_status'] = int(model.Status)
            except Exception:
                pass
    finally:
        meta['consumed_solver_time_seconds'] = consumed
        meta['memory_at_completion'] = memory_sample()
        try:
            persist_attempts('finished')
        except Exception as exc:
            meta['attempt_persistence_error'] = type(exc).__name__ + ': ' + str(exc)
        _atomic_result_write(args.output, result)
        if model is not None:
            try:
                model.dispose()
            except Exception:
                pass
        if environment is not None:
            try:
                environment.dispose()
            except Exception:
                pass
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    sys.exit(main())
