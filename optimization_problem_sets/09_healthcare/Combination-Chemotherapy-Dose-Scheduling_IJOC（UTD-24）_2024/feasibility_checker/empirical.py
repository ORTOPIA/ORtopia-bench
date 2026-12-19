"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0437-NAC-CBC-110') != 'P0437-NAC-CBC-110':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


TOL = 1e-08

def require(ok, message):
    if not ok:
        raise ValueError(message)

def size_plan(a):
    S, K, M, Dn, Qn = (a['S'], a['K'], a['M'], len(a['D']), len(a['Q']))
    A, L, J = (S + 1, max(0, S - a['tau']), len(a['meal_indices']))
    return {'variables': (4 * Dn + 4) * A + Qn * A * K + K + (Dn + 1) * L * (K + 1) + J + M, 'linear_rows': (4 * Dn + 4) * A + S + 2 + Qn * K * (A + 1) + (3 + Dn + 3 * Dn * K) * L + 4 * M, 'binary_variables': Dn * A + K + L * (K + 1) + M, 'general_integer_variables': J + A}

def flatten(values):
    out = {}
    for family, data in values.items():
        out[family] = {}

        def walk(node, path):
            if isinstance(node, dict):
                require(len(node) > 0, 'Empty witness subarray')
                for k, v in node.items():
                    label = k if not path and family in ('U', 'C', 'E', 'Z_E', 'P', 'B', 'V') else int(k)
                    require(str(label) == k, 'Ambiguous index')
                    walk(v, path + (label,))
            else:
                require(type(node) in (float, int) and math.isfinite(node), 'Expected a numeric variable')
                out[family][path] = node
        walk(data, ())
    return out

def coefficients(a):
    Q, K, S = (a['Q'], a['K'], a['S'])
    D = a['D']
    c = {'log0': {}, 'loginf': {}, 'share': {}, 'g': {}}
    for k in range(1, K + 1):
        logs = {q: math.log(a['N0_scenario'][q][str(k)]) for q in Q}
        largest = max(logs.values())
        total = largest + math.log(math.fsum((math.exp(v - largest) for v in logs.values())))
        for q in Q:
            c['log0'][q, k] = logs[q]
            c['loginf'][q, k] = math.log(a['Ninf_scenario'][q][str(k)])
            c['share'][q, k] = logs[q] - total
    for d in D:
        for q in Q:
            for s in range(S):
                c['g'][d, q, s] = a['eta_cancer'][d][q] * math.exp(-a['rho'][d][q] * s * a['h'])
    require(all((math.isfinite(v) for group in c.values() for v in group.values())), 'Nonfinite derived coefficient')
    return c

class Audit:

    def __init__(self):
        self.groups = {}
        self.violations = []
        self.rows = 0
        self.variables = 0
        self.binaries = 0
        self.integers = 0

    def test(self, family, index, lhs, terms, equality=False, row=True):
        terms = list(terms)
        require(math.isfinite(lhs) and all((math.isfinite(x) for x in terms)), 'Nonfinite evaluation')
        rhs = math.fsum(terms)
        scale = 1 + abs(lhs) + math.fsum((abs(t) for t in terms))
        slack = rhs - lhs
        residual = abs(slack) if equality else max(0.0, -slack)
        if row:
            self.rows += 1
        z = self.groups.setdefault(family, {'evaluations': 0, 'max_violation': 0.0, 'max_normalized_violation': 0.0, 'min_signed_slack': slack, 'min_normalized_slack': slack / scale, 'active_count': 0, 'normalization': '1+abs(lhs)+sum(abs(evaluated RHS terms))'})
        z['evaluations'] += 1
        z['max_violation'] = max(z['max_violation'], residual)
        z['max_normalized_violation'] = max(z['max_normalized_violation'], residual / scale)
        z['min_signed_slack'] = min(z['min_signed_slack'], slack)
        z['min_normalized_slack'] = min(z['min_normalized_slack'], slack / scale)
        z['active_count'] += int(abs(slack) <= TOL * scale)
        if residual > TOL * scale:
            self.violations.append({'family': family, 'index': list(index), 'violation': residual, 'normalized_violation': residual / scale})

    def var(self, family, index, value, lb=None, ub=None, kind='C', bound_family=None):
        self.variables += 1
        require(math.isfinite(value), 'Nonfinite variable')
        name = bound_family or family
        if lb is not None:
            self.test(name + '_lower', index, lb, [value], row=False)
        if ub is not None:
            self.test(name + '_upper', index, value, [ub], row=False)
        if kind != 'C':
            self.test(family + '_integrality', index, value, [round(value)], equality=True, row=False)
            self.binaries += int(kind == 'B')
            self.integers += int(kind == 'I')

    def result(self):
        return {'rows_checked': self.rows, 'variables_checked': self.variables, 'binary_domains_checked': self.binaries, 'general_integer_domains_checked': self.integers, 'tolerance': TOL, 'families': self.groups, 'violations': self.violations, 'max_normalized_violation': max((z['max_normalized_violation'] for z in self.groups.values()))}

def substitute(a, c, w, plan):
    """Independent row evaluation, using the supplied build() index scopes."""
    ev = Audit()
    D = a['D']
    S, K, M, h, tau = (a['S'], a['K'], a['M'], a['h'], a['tau'])
    states, scenarios = (range(S + 1), range(1, K + 1))
    bw, ps = (a['derived']['beta_w'], math.log(a['N_surg']))
    expected = {name: set() for name in w}

    def v(f, ix, lb=None, ub=None, kind='C', bound_family=None):
        expected[f].add(ix)
        ev.var(f, ix, w[f][ix], lb, ub, kind, bound_family)

    def eq(f, ix, lhs, terms):
        ev.test(f, ix, lhs, terms, equality=True)

    def le(f, ix, lhs, terms):
        ev.test(f, ix, lhs, terms)
    for d in D:
        for s in states:
            v('U', (d, s), 0, a['beta_rate'][d] if d in ('1', '2', '3') else None, bound_family='rate_' + d)
            for f in ('C', 'E'):
                v(f, (d, s), 0, a['beta_conc'][d])
            v('Z_E', (d, s), 0, 1, 'B')
            C, E, z = (w['C'][d, s], w['E'][d, s], w['Z_E'][d, s])
            le('10b', (d, s), C - a['beta_eff'][d], [E])
            le('10c', (d, s), E, [a['beta_conc'][d] * z])
            le('10d', (d, s), E, [C, -a['beta_eff'][d], a['beta_conc'][d] * (1 - z)])
        eq('17c', (d,), w['C'][d, 0], [0])
        for s in range(S):
            eq('17b', (d, s), w['C'][d, s + 1], [(1 - h * a['xi'][d]) * w['C'][d, s], w['U'][d, s] / a['V']])
    for q in a['Q']:
        for k in scenarios:
            for s in states:
                v('P', (q, s, k))
            eq('17e', (q, k), w['P'][q, 0, k], [c['log0'][q, k]])
            for s in range(S):
                p = w['P'][q, s, k]
                eq('17d', (q, s, k), w['P'][q, s + 1, k], [p, h * a['Lambda'] * c['loginf'][q, k], -h * a['Lambda'] * p] + [-h * c['g'][d, q, s] * w['E'][d, s] for d in D])
            le('17g', (q, k), w['P'][q, S, k], [ps, c['share'][q, k], math.log(a['Ninf'][q]) * (1 - w['Z_surg'][k,])])
    for k in scenarios:
        v('Z_surg', (k,), 0, 1, 'B')
    le('17h', (), 1 - a['epsilon'], [a['mu'][k - 1] * w['Z_surg'][k,] for k in scenarios])
    eq('WBC_initial', (), w['NW'][0,], [a['Nw0']])
    for s in states:
        v('NW', (s,), max(0, bw), a['Nw0'])
        for f, subtype in [('N_neu', 'neu'), ('N_lym', 'lym')]:
            v(f, (s,), max(0, a['beta_' + subtype]))
            eq(subtype + '_fraction', (s,), w[f][s,], [a['theta_' + subtype] * w['NW'][s,]])
    for s in range(S):
        nw = w['NW'][s,]
        terms = [nw, h * a['upsilon_w'], -h * a['nu_w'] * nw]
        if s < tau:
            eq('WBC_pre_delay', (s,), w['NW'][s + 1,], terms)
            continue
        eq('13a', (s,), w['NW'][s + 1,], terms + [-h * a['eta_w'][d] * w['B'][d, s] for d in D])
        for j in range(K + 1):
            v('Z_w', (s, j), 0, 1, 'B')
        center_terms = [bw] + [j * a['Delta'] * w['Z_w'][s, j] for j in range(1, K + 1)]
        le('13b', (s,), nw, center_terms + [a['Delta'] / 2])
        le('13c', (s,), -nw, [-x for x in center_terms] + [a['Delta'] / 2])
        eq('13d', (s,), math.fsum((w['Z_w'][s, j] for j in range(K + 1))), [1])
        for d in D:
            v('B', (d, s))
            eq('13e', (d, s), w['B'][d, s], [(bw + j * a['Delta']) * w['V'][d, s, j] for j in range(1, K + 1)])
            for j in range(1, K + 1):
                ix = (d, s, j)
                v('V', ix, 0, a['beta_conc'][d])
                val, z, delayed = (w['V'][ix], w['Z_w'][s, j], w['C'][d, s - tau])
                le('13f', ix, val, [a['beta_conc'][d] * z])
                le('13g', ix, val, [delayed])
                le('13h', ix, delayed + a['beta_conc'][d] * (z - 1), [val])
    for s in a['meal_indices']:
        v('Z_1_pill', (s,), 0, kind='I')
    for s in states:
        v('Z_3_pill', (s,), 0, kind='I')
    for m in range(1, M + 1):
        v('Z_2_rest', (m,), 0, 1, 'B')
    for d, f in [('1', 'Z_1_pill'), ('3', 'Z_3_pill')]:
        for s in states:
            if s in a['meal_indices']:
                eq('A' + d + '_pill', (s,), w['U'][d, s], [a['alpha_pill'][d] * w[f][s,]])
            else:
                eq('A' + d + '_nonmeal', (s,), w['U'][d, s], [0])
        for m, day in enumerate(a['day_indices'], 1):
            le('A' + d + '_daily', (m,), math.fsum((w['U'][d, s] for s in day)), [a['beta_cum'][d]])
    for m, day in enumerate(a['day_indices'], 1):
        le('A2_daily', (m,), math.fsum((w['U']['2', s] for s in day)), [a['beta_cum']['2'] * (1 - w['Z_2_rest'][m,])])
        last = min(a['alpha_rest']['2'], M - m)
        le('A2_rest_window', (m,), math.fsum((1 - w['Z_2_rest'][m + j,] for j in range(last + 1))), [1])
    for f in w:
        require(set(w[f]) == expected[f], 'Witness shape mismatch: ' + f)
    require(ev.variables == plan['variables'] and ev.rows == plan['linear_rows'], 'Evaluator count mismatch')
    require(ev.binaries == plan['binary_variables'] and ev.integers == plan['general_integer_variables'], 'Domain count mismatch')
    return ev.result()

def check_flat(a, witness):
    require(type(a['tau']) is int and 0 <= a['tau'] <= a['S'], 'tau outside written finite-horizon recurrence scope')
    require(len(a['day_indices']) == a['M'] and all(a['day_indices']), 'Empty or missing day in partition')
    require(sorted((s for day in a['day_indices'] for s in day)) == list(range(a['S'] + 1)), 'Day sets must form the stated partition')
    result = substitute(a, coefficients(a), witness, size_plan(a))
    result['objective_original'] = math.fsum((witness['P'][q, a['S'], 1] for q in a['Q']))
    result['max_absolute_violation'] = max((g['max_violation'] for g in result['families'].values()))
    result['passed'] = not result['violations'] and result['max_absolute_violation'] <= 1e-06
    return result

def evaluate(a, decision):
    if 'variables' in decision:
        require(set(decision) <= {'variables', 'case_id', 'objective'}, 'Unexpected decisions')
        require(decision.get('case_id', a['metadata']['instance_id']) == a['metadata']['instance_id'], 'Wrong case')
        variables = decision['variables']
    else:
        variables = decision
    report = check_flat(a, flatten(variables))
    require(report['passed'], str(report['violations'][:1]) or 'Residual exceeds absolute tolerance')
    value = report['objective_original']
    if 'objective' in decision:
        require(abs(value - decision['objective']) <= 1e-06, 'Wrong objective')
    return value
