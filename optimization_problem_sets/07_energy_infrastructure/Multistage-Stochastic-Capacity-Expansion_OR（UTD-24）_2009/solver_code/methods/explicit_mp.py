"""05_solver.py — full general multiple-expansion master MP, physical pp. 10–12.

For a path word r, D_n(r) is Y_n intersected with the capacity rows of (11).
The input supplies the columns. Before constructing MP, check that every stored
word has an attaining witness and that every omitted word has empty D_n(r).
Optimality of a feasible witness of value v is exactly the absence of a point
in D_n(r) with q_n^T y < v. These are rational feasibility checks, including
at probability-zero nodes. They use no optimizer calls.

The two decision families in (12)–(14) are shared grants and binary selectors.
A selected column recovers its entire request word and its stored operations.
Thus (13) gives the original request links, (11) gives operating feasibility,
and the recovered split-variable policy has the same cost. Dropping requests
preserves compact-form feasibility because U_hn is entrywise nonnegative.
Conversely, copy a compact policy's grants into the descendant requests. For
any feasible split-variable policy, completeness supplies the column for each
of its words. Keeping its grants and selecting those columns can only reduce
cost, since each column minimizes local cost and phi_n >= 0. This proves both
directions for every fixed grant policy and cost ceiling. It does not require
cost preservation for nonoptimal operations replaced by column optimizers.

The operating cost uses the node-specific q_n in (5) and (12), resolving the
omitted subscript in the prose following (11). This is the full binary MP with
repeated expansion allowed. The electricity study has additional application
data. Here Y_n is specified by each instance's mixed_integer_linear record.
"""

import argparse
import json
import math
import re
import sys
import time
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'duplicate JSON member {key!r}')
        result[key] = value
    return result


def invalid_number(token):
    raise ValueError(f'nonfinite JSON number {token}')


def field(data, path):
    value = data
    for part in path.split('.'):
        require(isinstance(value, dict) and part in value, f'missing required field {path}')
        value = value[part]
    return value


def exact_keys(value, keys, label):
    require(isinstance(value, dict), f'{label} must be an object')
    expected = set(keys)
    if value.keys() != expected:
        raise ValueError(f'{label}: missing keys {sorted(expected - value.keys())}, unexpected keys {sorted(value.keys() - expected)}')
    return value


def array(value, size, label):
    require(isinstance(value, list), f'{label} must be an array')
    if size is not None:
        require(len(value) == size, f'{label} has length {len(value)}, expected {size}')
    return value


def integer(value, label):
    require(type(value) is int, f'{label} must be a JSON integer')
    return value


def number(value, label):
    if isinstance(value, dict):
        exact_keys(value, ('num', 'den'), label)
        num = integer(value['num'], label + '.num')
        den = integer(value['den'], label + '.den')
        require(den > 0 and math.gcd(num, den) == 1, f'{label} must be a reduced fraction with positive denominator')
        return Fraction(num, den)
    require(type(value) is int or (isinstance(value, Decimal) and value.is_finite()), f'{label} must be a finite JSON number')
    return Fraction(value)


def scalar(value, label):
    return number(value, label)


def packed(q):
    return q.numerator if q.denominator == 1 else {'num': q.numerator, 'den': q.denominator}


def vector(raw, size, label):
    return tuple(number(x, f'{label}[{i}]') for i, x in enumerate(array(raw, size, label)))


def matrix(raw, rows, cols, label):
    return tuple(vector(row, cols, f'{label}[{i}]') for i, row in enumerate(array(raw, rows, label)))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), 0)


# A row (a, b, strict) represents a*x <= b, or a*x < b when strict.
# None denotes a proven contradiction, whereas an empty list is unrestricted.
def simplify(rows, lattice):
    tightest = {}
    for a, b, strict in rows:
        if not any(a):
            if b < 0 or (strict and b == 0):
                return None
            continue
        denominator = 1
        for x in a:
            denominator = math.lcm(denominator, x.denominator)
        integral = tuple(int(x * denominator) for x in a)
        divisor = math.gcd(*integral)
        key = tuple(x // divisor for x in integral)
        rhs = Fraction(b) * denominator / divisor
        if lattice:
            # key*x is an integer, including when rhs is negative or fractional.
            rhs = math.ceil(rhs) - 1 if strict else math.floor(rhs)
            strict = False
        old = tightest.get(key)
        if old is None or rhs < old[0] or (rhs == old[0] and strict):
            tightest[key] = (rhs, strict)
    return [(a, b, s) for a, (b, s) in tightest.items()]


def project_real(rows, k):
    upper = []
    lower = []
    for a, b, strict in rows:
        rest = a[:k] + a[k + 1:]
        if a[k] == 0:
            yield rest, b, strict
        elif a[k] > 0:
            upper.append((a[k], rest, b, strict))
        else:
            lower.append((-a[k], rest, b, strict))
    # Combine every lower and upper bound with positive multipliers. With
    # only one side present a real extension always exists for that side.
    for p, ap, bp, sp in upper:
        for m, am, bm, sm in lower:
            yield tuple(m * x + p * y for x, y in zip(ap, am)), m * bp + p * bm, sp or sm


def elimination_score(rows, k):
    positive = [a[k] for a, _, _ in rows if a[k] > 0]
    negative = [-a[k] for a, _, _ in rows if a[k] < 0]
    needs_residues = any(x > 1 for x in positive) and any(x > 1 for x in negative)
    return needs_residues, len(positive) * len(negative)


def integer_projections(rows, k):
    # Input rows have integer coefficients, closed inequalities and integer
    # RHSs. When one side gives only unit bounds, its extremal bound is an
    # integer for every remaining integer assignment. Real projection is
    # then exact on the lattice. The unbounded one-sided case works as well.
    if not elimination_score(rows, k)[0]:
        yield project_real(rows, k)
        return

    dimension = len(rows[0][0])
    periods = [1] * dimension
    for a, _, _ in rows:
        divisor = abs(a[k])
        if divisor > 1:
            for i, coefficient in enumerate(a):
                if i != k:
                    periods[i] = math.lcm(periods[i], divisor // math.gcd(divisor, coefficient))

    # Write each remaining y_i = periods[i]*z_i + residue[i]. All z_i are
    # unrestricted integers. In each residue class divide by |a[k]| and
    # floor the RHS. All scaled z coefficients are divisible by |a[k]|,
    # so every resulting bound on x_k is integral. Pairwise comparison is
    # now sufficient for the existence of an integer extension. Mixed-radix
    # iteration streams this finite disjunction without bounding any y_i.
    for index in range(math.prod(periods)):
        residues = []
        for period in periods:
            index, residue = divmod(index, period)
            residues.append(residue)
        unit_rows = []
        for a, b, _ in rows:
            divisor = abs(a[k]) or 1
            scaled = tuple(v * period // divisor for v, period in zip(a, periods))
            rhs = (b - dot(a, residues)) // divisor
            unit_rows.append((scaled, rhs, False))
        yield project_real(unit_rows, k)


def feasible(rows, types):
    current = simplify(rows, False)
    remaining = list(types)
    while current is not None and 'C' in remaining:
        if not current:
            return True
        candidates = (i for i, typ in enumerate(remaining) if typ == 'C')
        k = min(candidates, key=lambda i: elimination_score(current, i)[1])
        current = simplify(project_real(current, k), False)
        remaining.pop(k)
    if current is None:
        return False

    # Every level quantifies away one integer coordinate. An explicit stack
    # also handles inputs with many coordinates without Python recursion.
    stack = [iter((current,))]
    while stack:
        try:
            branch = next(stack[-1])
        except StopIteration:
            stack.pop()
            continue
        branch = simplify(branch, True)
        if branch is None:
            continue
        if all(b >= 0 for _, b, _ in branch):
            return True  # Zero witnesses this projected system.
        k = min(range(len(branch[0][0])), key=lambda i: elimination_score(branch, i))
        stack.append(integer_projections(branch, k))
    return False


def operating_domain(raw, m, label):
    exact_keys(raw, ('kind', 'types', 'lb', 'ub', 'rows'), label)
    require(raw['kind'] == 'mixed_integer_linear', f'{label}.kind has no specified exact operating-set encoding: {raw["kind"]!r}')
    types = tuple(array(raw['types'], m, label + '.types'))
    require(all(t in ('C', 'I', 'B') for t in types), f'{label}.types must contain only C, I or B')
    lb = array(raw['lb'], m, label + '.lb')
    ub = array(raw['ub'], m, label + '.ub')
    rows = []
    for i, typ in enumerate(types):
        lo = None if lb[i] is None else number(lb[i], f'{label}.lb[{i}]')
        hi = None if ub[i] is None else number(ub[i], f'{label}.ub[{i}]')
        if typ == 'B':
            lo = max(0, lo) if lo is not None else 0
            hi = min(1, hi) if hi is not None else 1
        if lo is not None:
            rows.append((tuple(-int(j == i) for j in range(m)), -lo, False))
        if hi is not None:
            rows.append((tuple(int(j == i) for j in range(m)), hi, False))
    for i, row in enumerate(array(raw['rows'], None, label + '.rows')):
        loc = f'{label}.rows[{i}]'
        exact_keys(row, ('a', 'rhs', 'sense'), loc)
        a = vector(row['a'], m, loc + '.a')
        b = number(row['rhs'], loc + '.rhs')
        sense = row['sense']
        require(sense in ('<=', '=', '>='), f'{loc}.sense is invalid')
        if sense in ('<=', '='):
            rows.append((a, b, False))
        if sense in ('>=', '='):
            rows.append((tuple(-x for x in a), -b, False))
    return types, rows


def scenario_tree(data):
    horizon = integer(field(data, 'tree.horizon'), 'tree.horizon')
    require(horizon > 0, 'tree.horizon must be positive')
    parent = field(data, 'tree.parent')
    require(isinstance(parent, dict), 'tree.parent must be an object')
    nodes = [str(i) for i in range(1, len(parent) + 2)]
    exact_keys(parent, nodes[1:], 'tree.parent')
    predecessor = {}
    for n, value in parent.items():
        p = integer(value, 'tree.parent.' + n)
        require(1 <= p <= len(nodes), f'invalid parent of node {n}')
        predecessor[n] = str(p)
    paths = {'1': ('1',)}
    for n in nodes:
        chain = []
        visited = set()
        h = n
        while h not in paths:
            require(h not in visited, f'cycle in tree.parent on path from {n}')
            visited.add(h)
            chain.append(h)
            h = predecessor[h]
        for child in reversed(chain):
            paths[child] = (child,) + paths[predecessor[child]]
    leaves = set(nodes) - set(predecessor.values())
    masses = exact_keys(field(data, 'tree.leaf_probability'), leaves, 'tree.leaf_probability')
    probability = dict.fromkeys(nodes, Fraction(0))
    for leaf in leaves:
        require(len(paths[leaf]) == horizon, f'leaf {leaf} does not reach the specified horizon')
        mass = number(masses[leaf], 'tree.leaf_probability.' + leaf)
        require(0 <= mass <= 1, f'invalid leaf probability at {leaf}')
        for ancestor in paths[leaf]:
            probability[ancestor] += mass
    require(probability['1'] == 1, 'leaf probabilities must sum to one exactly')
    return nodes, paths, probability


def request_word(raw, path, facilities, label):
    word = 0
    for segment in array(raw, len(path), label):
        for bit in array(segment, facilities, label + ' facility vector'):
            require(type(bit) is int and bit in (0, 1), f'{label} requires literal integer bits')
            word = 2 * word + bit
    return word


def capacity_for(word, effects, initial):
    capacity = list(initial)
    while word:
        bit = word & -word
        effect = effects[len(effects) - bit.bit_length()]
        for row, value in enumerate(effect):
            capacity[row] += value
        word -= bit
    return tuple(capacity)


@dataclass
class Node:
    path: tuple
    phi: Fraction
    expansion: tuple
    operating: tuple
    words: list
    plans: list
    values: list
    weighted: list

    def mask(self, segment, facility):
        facilities = len(self.expansion)
        return 1 << ((len(self.path) - segment) * facilities - 1 - facility)


def validate_node(n, path, phi, tables, initial, facilities, candidates):
    def at(key):
        return tables[key][n]

    loc = f'node {n}'
    require(number(at('derived.node_probability'), loc + ' node_probability') == phi, loc + ' inconsistent node_probability')
    c = vector(at('cost.expansion'), facilities, loc + ' cost.expansion')
    q = vector(at('cost.operating'), None, loc + ' cost.operating')
    m = len(q)
    row_count = len(initial)
    utilization = matrix(at('capacity.utilization'), row_count, m, loc + ' capacity.utilization')
    contribution = exact_keys(at('capacity.contribution'), path, loc + ' capacity.contribution')
    effects = []
    for h in path:
        mat = matrix(contribution[h], row_count, facilities, f'{loc} capacity.contribution[{h}]')
        require(all(v >= 0 for row in mat for v in row), f'{loc} negative contribution from {h}')
        effects.extend(tuple(row[f] for row in mat) for f in range(facilities))
    types, domain = operating_domain(at('operation.requirements'), m, loc + ' operation.requirements')
    requests = at('derived.plan_requests')
    count = len(requests)
    words = []
    for i, raw in enumerate(requests):
        word = request_word(raw, path, facilities, f'{loc} plan_requests[{i}]')
        words.append(word)
    included = set(words)
    require(len(included) == count, f'{loc} duplicate request tuple in plan_requests')
    capacities, operations, values, coefficients = [array(at('derived.' + name), count, loc + ' ' + name) for name in ('available_capacity', 'operating_plans', 'operating_cost', 'selector_coefficient')]
    node = Node(path, phi, c, q, words, [], [], [])
    certified_cost = {}
    # J_n is an index set. Keep the caller's column order and the corresponding w indices.
    for j, word in enumerate(words):
        capacity = capacity_for(word, effects, initial)
        local_rows = domain + [(row, rhs, False) for row, rhs in zip(utilization, capacity)]
        plan_loc = f'{loc} plan {j + 1}'
        require(vector(capacities[j], row_count, plan_loc + ' available_capacity') == capacity, plan_loc + ' incorrect available_capacity')
        y = []
        for i, item in enumerate(array(operations[j], m, plan_loc + ' operating_plans')):
            coord = f'{plan_loc} operating coordinate {i + 1}'
            val = scalar(item, coord) if types[i] == 'C' else integer(item, coord)
            require(types[i] != 'B' or val in (0, 1), coord + ' is not binary')
            y.append(val)
        require(all(dot(a, y) <= b for a, b, _ in local_rows), plan_loc + ' violates its operating domain or capacity')
        cost = dot(q, y)
        require(scalar(values[j], plan_loc + ' operating_cost') == cost, plan_loc + ' incorrect operating_cost')
        if capacity in certified_cost:
            require(cost == certified_cost[capacity], plan_loc + ' does not attain the certified conditional minimum')
        else:
            require(not feasible(local_rows + [(q, cost, True)], types), plan_loc + ' admits a strict operating-cost improvement')
            certified_cost[capacity] = cost
        weighted = phi * cost
        require(scalar(coefficients[j], plan_loc + ' selector_coefficient') == weighted, plan_loc + ' incorrect selector_coefficient')
        node.plans.append(tuple(y))
        node.values.append(cost)
        node.weighted.append(weighted)
    for word in range(candidates):
        if word in included:
            continue
        capacity = capacity_for(word, effects, initial)
        local_rows = domain + [(row, rhs, False) for row, rhs in zip(utilization, capacity)]
        require(capacity not in certified_cost and not feasible(local_rows, types),
                f'{loc} omitted feasible request word {word:0{len(effects)}b}')
    return node


def audit_policy(blocks, grants, selections, recover=False):
    # Check the two master rows and domains, then evaluate both (12) and
    # the primitive objective of the recovered operating/grant policy.
    objective = Fraction(0)
    recovered = {}
    for n, node in blocks.items():
        x, w = grants[n], selections[n]
        require(len(x) == len(node.expansion) and all(v in (0, 1) for v in x), f'grant domain at node {n}')
        require(len(w) == len(node.words) and all(v in (0, 1) for v in w) and sum(w) == 1, f'select_one_plan_14 at node {n}')
        j = w.index(1)
        word = node.words[j]
        requests = []
        for s, h in enumerate(node.path):
            segment = [int(bool(word & node.mask(s, f))) for f in range(len(x))]
            require(all(bit <= grant for bit, grant in zip(segment, grants[h])), f'request_requires_grant_13 at ({n},{h})')
            if recover:
                requests.append(segment)
        grant_cost = dot(node.expansion, x)
        primitive = node.phi * (grant_cost + dot(node.operating, node.plans[j]))
        require(primitive == node.phi * grant_cost + node.weighted[j], f'recovered objective inconsistent at {n}')
        objective += primitive
        if recover:
            recovered[n] = {'plan_index': j + 1, 'path': list(node.path), 'requests': requests, 'operating_plan': [packed(v) for v in node.plans[j]]}
    return objective, recovered


def validate(data, compact_bytes, metadata):
    meta = field(data, 'metadata')
    require(isinstance(field(meta, 'instance_id'), str), 'metadata.instance_id must be a string')
    require(field(meta, 'size') in ('small', 'medium', 'large'), 'invalid metadata.size')
    scale = number(field(meta, 'scale'), 'metadata.scale')
    require(scale.denominator == 1 and scale >= 1, 'metadata.scale must be a positive integer')
    require(number(field(meta, 'seed'), 'metadata.seed').denominator == 1, 'metadata.seed must be an integer')
    require(isinstance(field(meta, 'generator'), str), 'metadata.generator must be a string')
    nodes, paths, probabilities = scenario_tree(data)
    keys = ('derived.node_probability', 'cost.expansion', 'cost.operating', 'capacity.utilization', 'capacity.contribution', 'operation.requirements', 'derived.plan_requests', 'derived.available_capacity', 'derived.operating_plans', 'derived.operating_cost', 'derived.selector_coefficient')
    tables = {key: exact_keys(field(data, key), nodes, key) for key in keys}
    initial = vector(field(data, 'capacity.initial'), None, 'capacity.initial')
    facilities = len(array(tables['cost.expansion']['1'], None, 'cost.expansion.1'))
    require(facilities >= 1, 'at least one facility is required')

    # Count from the input before allocating any column arrays or solver vars.
    candidates = {}
    selectors = request_entries = other_entries = 0
    for n in nodes:
        width = len(paths[n]) * facilities
        candidates[n] = 1 << width
        count = len(array(tables['derived.plan_requests'][n], None, 'derived.plan_requests.' + n))
        require(1 <= count <= candidates[n], f'node {n}: invalid number of distinct feasible plans')
        m = len(array(tables['cost.operating'][n], None, 'cost.operating.' + n))
        selectors += count
        request_entries += count * width
        other_entries += count * (len(initial) + m + 2)
    binaries = selectors + facilities * len(nodes)
    rows = len(nodes) + facilities * sum(map(len, paths.values()))
    total_candidates = sum(candidates.values())
    metadata['allocation'] = {'candidate_words': total_candidates, 'plan_selectors': selectors, 'master_binaries': binaries, 'master_rows': rows, 'request_entries': request_entries, 'other_per_plan_entries': other_entries, 'compact_utf8_bytes': compact_bytes, 'within_synthetic_tier_planning_budget': total_candidates <= 170 and binaries <= 185 and rows <= 64 and compact_bytes <= 128 * 1024}
    blocks = {n: validate_node(n, paths[n], probabilities[n], tables, initial, facilities, candidates[n]) for n in nodes}
    witness_x = {n: [1] * facilities for n in nodes}
    witness_w = {}
    lower = upper = Fraction(0)
    for n, node in blocks.items():
        j = min(range(len(node.values)), key=node.values.__getitem__)
        witness_w[n] = [int(i == j) for i in range(len(node.words))]
        lower += node.phi * (sum(min(0, c) for c in node.expansion) + node.values[j])
        upper += node.phi * (sum(node.expansion) + node.values[j])
    witness_cost, _ = audit_policy(blocks, witness_x, witness_w)
    require(lower <= witness_cost == upper, 'inconsistent objective bounds for the all-grants witness')
    metadata['objective_bounds'] = {'lower': packed(lower), 'all_grants_witness': packed(upper)}
    return blocks


def coefficient(q, name):
    try:
        value = float(q)
    except OverflowError as exc:
        raise ValueError(f'{name}: objective coefficient outside native floating-point range: {q}') from exc
    require(math.isfinite(value) and (value != 0 or q == 0), f'{name}: objective coefficient outside native floating-point range: {q}')
    return value


def build(model, gp, blocks, metadata):
    grants, selectors = {}, {}
    max_conversion_error = Fraction(0)

    objective = gp.LinExpr()

    def binary(name, q):
        nonlocal max_conversion_error
        value = coefficient(q, name)
        max_conversion_error = max(max_conversion_error, abs(Fraction.from_float(value) - q))
        var = model.addVar(vtype=gp.GRB.BINARY, name=name)
        objective.addTerms(value, var)
        return var

    # Equation (12). Each occurrence probability appears exactly once.
    for n, node in blocks.items():
        grants[n] = [binary(f'x_prime[{n},{f}]', node.phi * c) for f, c in enumerate(node.expansion, 1)]
        selectors[n] = [binary(f'w[{n},{j}]', weighted) for j, weighted in enumerate(node.weighted, 1)]
    model.setObjective(objective, gp.GRB.MINIMIZE)
    for n, node in blocks.items():
        w = selectors[n]
        for s, h in enumerate(node.path):
            for f, grant in enumerate(grants[h]):
                mask = node.mask(s, f)
                requested = gp.quicksum(var for word, var in zip(node.words, w) if word & mask)
                model.addConstr(requested <= grant, name=f'request_requires_grant_13[{n},{h},{f + 1}]')
        model.addConstr(gp.quicksum(w) == 1, name=f'select_one_plan_14[{n}]')
    model.update()
    counts = metadata['allocation']
    require(model.NumVars == model.NumBinVars == counts['master_binaries'] and model.NumConstrs == counts['master_rows'], 'master dimensions disagree with the complete MP counts')
    for n, node in blocks.items():
        for var, c in zip(grants[n], node.expansion):
            require(var.Obj == float(node.phi * c), f'backend changed objective coefficient of {var.VarName}')
        for var, c in zip(selectors[n], node.weighted):
            require(var.Obj == float(c), f'backend changed objective coefficient of {var.VarName}')
    metadata['max_abs_objective_coefficient_conversion_error'] = packed(max_conversion_error)
    return grants, selectors


def finite(value):
    return value if value is not None and math.isfinite(value) else None


def attribute(model, gp, name):
    try:
        return finite(model.getAttr(name))
    except (AttributeError, gp.GurobiError):
        return None


def status_name(gp, code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF', 'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED', 'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    return next((name for name in names if getattr(gp.GRB, name, None) == code), f'STATUS_{code}')


def run_gurobi(gp, model, blocks, limit, validate_only, result):
    md = result['solver_metadata']
    model.Params.TimeLimit = limit
    model.Params.Threads = 2
    model.Params.NodefileStart = 0.5
    model.Params.MIPGap = 0.0
    model.Params.MIPGapAbs = 0.0
    try:
        model.Params.InfUnbdInfo = 1
        md['InfUnbdInfo'] = int(model.Params.InfUnbdInfo)
    except (AttributeError, gp.GurobiError) as exc:
        md['InfUnbdInfo_message'] = str(exc)
    md['gurobi_version'] = list(gp.gurobi.version())
    md['threads'] = int(model.Params.Threads)
    md['nodefile_start_gb'] = model.Params.NodefileStart
    for key in ('MemLimit', 'SoftMemLimit'):
        setting = getattr(model.Params, key)
        md[key] = 'unlimited' if setting >= gp.GRB.INFINITY else finite(setting)
    grants, selectors = build(model, gp, blocks, md)
    md['raw_status'] = int(model.Status)
    stats = {}
    for name in ('NumVars', 'NumBinVars', 'NumConstrs', 'DNumNZs', 'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinBound', 'MaxBound', 'MinRHS', 'MaxRHS'):
        value = attribute(model, gp, name)
        if value is not None:
            stats[name] = value
    md['coefficient_statistics'] = stats
    if validate_only:
        result['status'] = 'VALIDATED'
        return

    messages = set()

    def capture_message(m, where):
        if where == gp.GRB.Callback.MESSAGE:
            msg = m.cbGet(gp.GRB.Callback.MSG_STRING).strip()
            if msg and any(word in msg.lower() for word in ('warning', 'numerical', 'violation', 'ill-condition', 'quad precision', 'unscaled primal', 'unscaled dual')) and msg not in messages:
                messages.add(msg)
                md['gurobi_warnings'].append(msg)

    @contextmanager
    def timed_call():
        start = time.perf_counter()
        try:
            yield
        finally:
            md['consumed_solver_seconds'] += time.perf_counter() - start

    def remaining_budget():
        return max(0.0, limit - md['consumed_solver_seconds'])

    with timed_call():
        model.optimize(capture_message)
    raw = int(model.Status)
    md['raw_status'] = raw
    if raw == gp.GRB.INF_OR_UNBD:
        md.update(initial_status=status_name(gp, raw), initial_raw_status=raw)
        left = remaining_budget()
        if left > 0:
            model.Params.DualReductions = 0
            model.reset()
            model.Params.TimeLimit = left
            retry = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': left}, 'raw_status': None, 'status': None, 'incumbent_found': None}
            md['status_rechecks'].append(retry)
            with timed_call():
                model.optimize(capture_message)
            raw = int(model.Status)
            retry.update(raw_status=raw, status=status_name(gp, raw), incumbent_found=model.SolCount > 0)
        else:
            md['status_recheck_skipped'] = 'Gurobi computation budget exhausted'
    md['raw_status'] = raw
    result['status'] = status_name(gp, raw)
    md['sol_count'] = int(model.SolCount)
    md['last_optimization_runtime_seconds'] = attribute(model, gp, 'Runtime')
    if model.SolCount:
        result['objective_value'] = finite(model.ObjVal)
        md['best_objective_bound'] = attribute(model, gp, 'ObjBound')
        gap = attribute(model, gp, 'MIPGap')
        result['mip_gap'] = gap if gap is not None and gap < gp.GRB.INFINITY else None
        for key, name in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            md[key] = attribute(model, gp, name)
        x = {n: model.getAttr('X', vs) for n, vs in grants.items()}
        w = {n: model.getAttr('X', vs) for n, vs in selectors.items()}
        result['variables'] = {'x_prime': x, 'w': w}
        # Keep raw X, ObjVal and status. Independently check feasibility and
        # exact cost of the corresponding discrete policy in original units.
        try:
            round_x = {n: [round(v) for v in vs] for n, vs in x.items()}
            round_w = {n: [round(v) for v in vs] for n, vs in w.items()}
            obj, policy = audit_policy(blocks, round_x, round_w, recover=True)
            md['rounded_policy'] = {'feasible': True, 'exact_objective': packed(obj), 'nodes': policy}
        except ValueError as exc:
            md['rounded_policy'] = {'feasible': False, 'diagnostic': str(exc)}
    if raw == gp.GRB.INFEASIBLE:
        left = remaining_budget()
        if left > 0:
            try:
                model.Params.TimeLimit = left
                with timed_call():
                    model.computeIIS(capture_message)
                md['iis_constraints'] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
                md['iis_lb'] = [v.VarName for v in model.getVars() if v.IISLB]
                md['iis_ub'] = [v.VarName for v in model.getVars() if v.IISUB]
                md['iis_minimal'] = bool(model.IISMinimal)
            except (gp.GurobiError, AttributeError) as exc:
                md['iis_error'] = str(exc)
        else:
            md['iis_skipped'] = 'Gurobi computation budget exhausted'


def main():
    parser = argparse.ArgumentParser(description='Solve or validate the complete multiple-expansion MP (12)–(14).')
    parser.add_argument('--instance', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    md = {'raw_status': None, 'requested_solver_seconds': finite(args.time_limit), 'consumed_solver_seconds': 0.0, 'status_rechecks': [], 'gurobi_warnings': []}
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None, 'variables': {}, 'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': md, 'error': None}
    try:
        if hasattr(sys, 'set_int_max_str_digits'):
            sys.set_int_max_str_digits(0)
        text = args.instance.read_bytes().decode('utf-8-sig')
        input_data = json.loads(text, parse_float=Decimal, parse_constant=invalid_number, object_pairs_hook=unique_object)
        instance_id = input_data["metadata"]["instance_id"]
        require(isinstance(instance_id, str), 'metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        require(math.isfinite(args.time_limit) and args.time_limit >= 0, '--time-limit must be finite and nonnegative')
        # Strip only JSON whitespace outside strings when measuring the compact
        # serialization. Preserve original UTF-8, numeric tokens and escapes.
        tokens = re.finditer(r'"(?:[^"\\]|\\.)*"|[ \t\r\n]+', text)
        spaces = sum(token.end() - token.start() for token in tokens if text[token.start()] != '"')
        compact_bytes = len(text.encode('utf-8')) - spaces
        del tokens, text
        blocks = validate(input_data, compact_bytes, md)
        del input_data
        import gurobipy as gp
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag', 1)
            env.setParam('LogToConsole', 0)
            env.setParam('MemLimit', gp.GRB.INFINITY)
            env.setParam('SoftMemLimit', gp.GRB.INFINITY)
            env.start()
            with gp.Model('MP_general_multiple_expansion', env=env) as model:
                try:
                    run_gurobi(gp, model, blocks, args.time_limit, args.validate_only, result)
                except Exception:
                    if md['raw_status'] is None:
                        md['raw_status'] = attribute(model, gp, 'Status')
                    raise
    except Exception as exc:
        result.update(status='ERROR', objective_value=None, variables={}, mip_gap=None, error=f'{type(exc).__name__}: {exc}')
    result['runtime_seconds'] = md['consumed_solver_seconds']
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(result, stream, ensure_ascii=True, allow_nan=False, separators=(',', ':'))
        stream.write('\n')
    return int(result['status'] == 'ERROR')


if __name__ == '__main__':
    raise SystemExit(main())
