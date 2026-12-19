"""05_solver.py — Yu and Shen, multistage extensive form (8), Section 2.

A decision indexed by node n is read on every path with that demand prefix.
At a nonroot the applicable threshold is read at its parent. This recovers
an adapted policy from every feasible solution, including on null histories.
The stock and cost equalities below give the inclusive path sum and the full
current-period cost by induction. The penultimate cost uses that node's y.
The conditional risk evaluation uses (6), including mass at the quantile.
After optimization the returned policy is checked in the original units
against (8a)-(8d), independently of stock and cost variables in the MILP.

Input identities and the coefficient construction use rational arithmetic.
Gurobi optimizes the resulting MILP in floating-point arithmetic. Incumbent
values are returned under the exact variable names used in the built model.
"""

import argparse
import json
import logging
import math
import sys
import time
from pathlib import Path
from collections import deque
from decimal import Decimal
from fractions import Fraction
from types import SimpleNamespace


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'Duplicate JSON member {key!r}')
        result[key] = value
    return result


def invalid_constant(token):
    raise ValueError(f'Invalid JSON number {token}')


def field(data, path):
    value = data
    for key in path.split('.'):
        require(isinstance(value, dict) and key in value, f'Missing required field {path}')
        value = value[key]
    return value


def integer(value, path):
    # JSON Schema integers are numbers with integral value. Exclude booleans.
    if type(value) is int:
        return value
    if isinstance(value, Decimal) and value.is_finite() and value == value.to_integral_value():
        return int(value)
    raise ValueError(f'{path} must be an integer')


def number(value, path):
    if isinstance(value, list):
        return fraction_pair(value, path)
    require(type(value) is int or (isinstance(value, Decimal) and value.is_finite()),
            f'{path} must be a finite JSON number')
    return Fraction(value)


def fraction_pair(value, path):
    require(isinstance(value, list) and len(value) == 2, f'{path} must be a reduced pair [a,b]')
    a = integer(value[0], f'{path}[0]')
    b = integer(value[1], f'{path}[1]')
    require(b > 0 and math.gcd(a, b) == 1, f'{path} needs positive denominator and lowest terms')
    return Fraction(a, b)


def mass(value, path):
    q = fraction_pair(value, path) if isinstance(value, list) else number(value, path)
    require(0 <= q <= 1, f'{path} must be in [0,1]')
    return q


def array(value, length, path):
    require(isinstance(value, list) and len(value) == length,
            f'{path} must be an array of length {length}')
    return value


def read_numbers(data, path, shape):
    def read(value, depth, location):
        if depth == len(shape):
            return number(value, location)
        return [read(item, depth + 1, f'{location}[{i}]')
                for i, item in enumerate(array(value, shape[depth], location))]
    return read(field(data, path), 0, path)


def verify_array(data, path, shape, decode, expected):
    # Visit even the structural zeros. Avoid a second dense copy of A and B.
    # These are redundant coefficient tables. Reconstruct them from primary
    # data when absent, and verify every element when the tables are supplied.
    if 'derived' not in data:
        return
    def visit(value, indices, location):
        depth = len(indices)
        if depth == len(shape):
            actual = decode(value, location)
            target = expected(*indices)
            require(actual == target, f'{location} disagrees with its defining formula (expected {target})')
            return
        for i, item in enumerate(array(value, shape[depth], location)):
            visit(item, indices + (i,), f'{location}[{i}]')
    visit(field(data, path), (), path)


def validate(data):
    T, M, N = (integer(field(data, key), key) for key in ('T', 'M', 'N'))
    require(min(T, M, N) >= 1, 'T, M and N must be positive')
    parents = field(data, 'tree.parent')
    require(isinstance(parents, dict), 'tree.parent must be an object')
    K = len(parents) + 1
    require(all(str(i) in parents for i in range(2, K + 1)), 'tree.parent keys must be exactly 2 through K')
    parent = [None] * K
    children = [[] for _ in range(K)]
    for n in range(1, K):
        path = f'tree.parent.{n + 1}'
        a = integer(parents[str(n + 1)], path) - 1
        require(0 <= a < K, f'{path} is outside the node range')
        parent[n] = a
        children[a].append(n)
    stage = [0] * K
    stage[0] = 1
    queue = deque([0])
    order = []
    while queue:
        n = queue.popleft()
        order.append(n)
        for m in children[n]:
            stage[m] = stage[n] + 1
            queue.append(m)
    require(len(order) == K, 'tree.parent contains a cycle disconnected from root 1')
    leaves = [n for n in range(K) if not children[n]]
    require(all(stage[n] <= T and (stage[n] == T) == (not children[n]) for n in order),
            'The terminal nodes must be exactly the period-T nodes')
    verify_array(data, 'derived.stage', (K,), integer, lambda n: stage[n])

    demand = read_numbers(data, 'tree.demand', (K, N))
    require(all(q >= 0 for row in demand for q in row), 'tree.demand contains a negative value')
    for n in order:
        require(len({tuple(demand[m]) for m in children[n]}) == len(children[n]),
                f'Children of node {n + 1} must have distinct demand vectors')
    leaf_mass = field(data, 'tree.leaf_probability')
    require(isinstance(leaf_mass, dict) and set(leaf_mass) == {str(n + 1) for n in leaves},
            'tree.leaf_probability must have exactly the leaf node IDs as keys')
    probability = [Fraction(0)] * K
    for n in leaves:
        probability[n] = mass(leaf_mass[str(n + 1)], f'tree.leaf_probability.{n + 1}')
    for n in reversed(order):
        if children[n]:
            probability[n] = sum(probability[m] for m in children[n])
    require(probability[0] == 1, 'Leaf probabilities must sum to exactly one')
    verify_array(data, 'derived.node_probability', (K,), mass, lambda n: probability[n])

    f = read_numbers(data, 'period.maintenance_cost', (T, M))
    h = read_numbers(data, 'period.unit_capacity', (T, M))
    c = read_numbers(data, 'period.service_cost', (T, M * N))
    require(all(q > 0 for row in h for q in row), 'period.unit_capacity must be strictly positive')
    weight = [Fraction(0)] + read_numbers(data, 'risk.weight', (T - 1,))
    confidence = [None] + read_numbers(data, 'risk.confidence', (T - 1,))
    require(all(0 <= q <= 1 for q in weight), 'risk.weight must be in [0,1]')
    require(all(0 < q < 1 for q in confidence[1:]), 'risk.confidence must be strictly between 0 and 1')
    period = [s - 1 for s in stage]
    base = [1 - weight[t] for t in period]
    threshold = [weight[t + 1] if children[n] else 0 for n, t in enumerate(period)]
    excess = [weight[t] / (1 - confidence[t]) if n else 0 for n, t in enumerate(period)]
    verify_array(data, 'derived.A', (T, N, M * N), integer,
                 lambda t, j, col: int(col % N == j))
    verify_array(data, 'derived.B', (T, M, M * N), fraction_pair,
                 lambda t, i, col: 1 / h[t][i] if col // N == i else 0)
    verify_array(data, 'derived.maintenance_cost', (K, M), number,
                 lambda n, i: base[n] * f[period[n]][i])
    verify_array(data, 'derived.service_cost', (K, M * N), number,
                 lambda n, col: base[n] * c[period[n]][col])
    verify_array(data, 'derived.threshold_weight', (K,), number, lambda n: threshold[n])
    verify_array(data, 'derived.excess_weight', (K,), fraction_pair, lambda n: excess[n])
    return SimpleNamespace(T=T, M=M, N=N, K=K, parent=parent, children=children, order=order,
                           leaves=leaves, period=period, demand=demand, p=probability, f=f, h=h, c=c,
                           weight=weight, confidence=confidence, base=base, threshold=threshold, excess=excess)


def conditional_completion(d, costs):
    """Recover a minimizing epigraph completion for any given physical policy."""
    eta = {}
    u = {}
    ecrm = costs[0]
    for a, children in enumerate(d.children):
        if not children:
            continue
        q = Fraction(0)
        if d.p[a] > 0:
            t = d.period[a] + 1
            alpha = d.confidence[t]
            target = alpha * d.p[a]
            cumulative = Fraction(0)
            for m in sorted(children, key=costs.__getitem__):
                cumulative += d.p[m]
                if cumulative >= target:
                    q = costs[m]
                    break
            below_or_equal = sum(d.p[m] for m in children if costs[m] <= q)
            upper_cost = sum(d.p[m] * costs[m] for m in children if costs[m] > q)
            weighted_cvar = (upper_cost + q * (below_or_equal - target)) / (1 - alpha)
            weighted_mean = sum(d.p[m] * costs[m] for m in children)
            ecrm += (1 - d.weight[t]) * weighted_mean + d.weight[t] * weighted_cvar
        eta[a] = q
        for m in children:
            u[m] = max(0, costs[m] - q)
    return eta, u, ecrm


def augmented_value(d, costs, eta, u):
    return (sum(d.p[n] * d.base[n] * costs[n] for n in d.order)
            + sum(d.p[a] * d.threshold[a] * q for a, q in eta.items())
            + sum(d.p[n] * d.excess[n] * v for n, v in u.items()))


def rational_json(q):
    q = Fraction(q)
    return [q.numerator, q.denominator]


def check_incumbent(d, solution):
    """Evaluate the actual returned x, y, eta and u in the source formulation."""
    values = solution['variables']
    def read(name):
        return Fraction(str(values[name]))

    tol = Fraction(1, 1_000_000)
    errors = {}
    def check(family, violation, scale=1):
        normalized = max(0, violation) / max(Fraction(1), abs(scale))
        errors[family] = max(errors.get(family, 0), normalized)

    stocks = {}
    costs = [None] * d.K
    eta = {n: read(f'eta[{n+1}]') for n in d.order if d.children[n]}
    u = {n: read(f'u[{n+1}]') for n in d.order if n != 0}
    for n in d.order:
        t = d.period[n]
        x = [read(f'x[{n+1},{i+1}]') for i in range(d.M)]
        y = [read(f'y[{n+1},{i+1},{j+1}]') for i in range(d.M) for j in range(d.N)]
        previous = stocks[d.parent[n]] if n else [0] * d.M
        stock = stocks[n] = [v + a for v, a in zip(previous, x)]
        check('x_integrality', max(abs(q - round(q)) for q in x))
        check('nonnegative_decisions', -min(x + y + ([u[n]] if n else [])))
        for j, demand in enumerate(d.demand[n]):
            check('8b', abs(sum(y[j::d.N]) - demand), demand)
        for i, units in enumerate(stock):
            load = sum(y[i*d.N:(i+1)*d.N]) / d.h[t][i]
            check('8c', load - units, max(abs(load), abs(units)))
        g = sum(v * q for v, q in zip(d.f[t], stock)) + sum(v * q for v, q in zip(d.c[t], y))
        costs[n] = g
        if n:
            check('8d', g - eta[d.parent[n]] - u[n], g)
    objective = augmented_value(d, costs, eta, u)
    check('8a', abs(objective - Fraction(str(solution['objective_value']))), objective)
    _, _, conditional_value = conditional_completion(d, costs)
    if solution['status'] == 'OPTIMAL':
        check('conditional_risk_at_optimum', abs(conditional_value - objective), objective)
    return {'passed': all(v <= tol for v in errors.values()),
            'source_objective': float(objective), 'conditional_policy_cost': float(conditional_value),
            'maximum_scaled_violation': {k: float(v) for k, v in errors.items()},
            'tolerance': float(tol)}


def witness_checks(d):
    """Check the source's upper-bound policy independently of model construction."""
    units = max(math.ceil(sum(d.demand[n]) / d.h[d.period[n]][0]) for n in d.order)
    stock = [None] * d.K
    costs = [None] * d.K
    bound_vio = int_vio = balance_vio = capacity_vio = excess_vio = 0
    for n in d.order:
        t = d.period[n]
        x = [units if n == 0 and i == 0 else 0 for i in range(d.M)]
        prev = [0] * d.M if n == 0 else stock[d.parent[n]]
        stock[n] = [a + b for a, b in zip(prev, x)]
        y = d.demand[n] + [0] * ((d.M - 1) * d.N)
        bound_vio = max(bound_vio, -min(x), -min(y))
        int_vio = max(int_vio, max(abs(v - round(v)) for v in x))
        for j in range(d.N):
            balance_vio = max(balance_vio, abs(sum(y[j::d.N]) - d.demand[n][j]))
        for i in range(d.M):
            service = sum(y[i * d.N:(i + 1) * d.N])
            capacity_vio = max(capacity_vio, service / d.h[t][i] - stock[n][i])
        costs[n] = sum(a * b for a, b in zip(d.f[t], stock[n])) + sum(a * b for a, b in zip(d.c[t], y))
    eta = {a: max(costs[m] for m in children) for a, children in enumerate(d.children) if children}
    u = {n: 0 for n in range(1, d.K)}
    for n in u:
        bound_vio = max(bound_vio, -u[n])
        excess_vio = max(excess_vio, costs[n] - eta[d.parent[n]] - u[n])
    violations = dict(integrality=int_vio, bounds=bound_vio, balance=balance_vio,
                      capacity=capacity_vio, excess=excess_vio)
    require(all(v == 0 for v in violations.values()), 'Source feasible-policy row or domain check failed')
    upper = augmented_value(d, costs, eta, u)
    minimizing_eta, minimizing_u, ecrm = conditional_completion(d, costs)
    require(augmented_value(d, costs, minimizing_eta, minimizing_u) == ecrm <= upper,
            'Source policy failed conditional-risk or objective upper-bound check')
    nonnegative = all(q >= 0 for family in (d.f, d.c) for row in family for q in row)
    require(not nonnegative or ecrm >= 0, 'Nonnegative-cost objective lower-bound check failed')
    return dict(root_units_at_facility_1=units, violations={k: rational_json(v) for k, v in violations.items()},
                augmented_upper_bound=rational_json(upper), policy_ecrm=rational_json(ecrm),
                nonnegative_cost_lower_bound=rational_json(0) if nonnegative else None)


class ExactRows:
    """Clear denominators and load only exactly representable native coefficients.

    Dividing an integer row by a common gcd and a positive power of two
    preserves its sense in both directions. For k/2**s, split |k| into its
    integer part times 2**s and a remainder. Large integer parts use the
    reviewed binary prefix recurrence w'=2w+bit*v. For fractional bits we
    evaluate the same positional sum in scaled units, from low bits upward.
    After b bits the accumulator is (remainder mod 2**b)*v/2**b. The next
    digit of width h therefore gives 2**h*w'=w+digit*v. This avoids forming
    enormous unscaled products solely to divide them by a large denominator.
    Every intermediate has a unique value for each v. Eliminating them
    recovers the rational row, including its constant and its original sense.
    """
    def __init__(self, model):
        self.model = model
        self.one = None

    @staticmethod
    def native(k, shift):
        if k == 0:
            return 0.0
        a = abs(k)
        trailing = (a & -a).bit_length() - 1
        significand = k >> trailing
        exponent = a.bit_length() - 1 - shift
        if -12 <= exponent <= 12 and abs(significand).bit_length() <= 53:
            return math.ldexp(float(significand), trailing - shift)
        return None

    def free(self, name):
        return self.model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name=name)

    def add_product(self, expr, k, shift, var, prefix):
        direct = self.native(k, shift)
        if direct is not None:
            if direct:
                expr.addTerms(direct, var)
            return
        sign = 1.0 if k > 0 else -1.0
        a = abs(k)
        cancel = min(shift, (a & -a).bit_length() - 1)
        a >>= cancel
        shift -= cancel
        whole, remainder = divmod(a, 1 << shift)
        if whole > 8191:
            acc = var  # The leading binary digit is one.
            for pos, bit in enumerate(bin(whole)[3:]):
                name = f'{prefix}_integer_{pos}'
                nxt = self.free(name)
                row = nxt - 2 * acc
                if bit == '1':
                    row -= var
                self.model.addLConstr(row, GRB.EQUAL, 0.0, name=f'def_{name}')
                acc = nxt
            expr.addTerms(sign, acc)
        elif whole:
            expr.addTerms(sign * whole, var)
        if remainder:
            acc = None
            used = 0
            while used < shift:
                width = min(8, shift - used)
                radix = 1 << width
                digit = remainder % radix
                remainder //= radix
                if digit or acc is not None:
                    name = f'{prefix}_fraction_{used}'
                    nxt = self.free(name)
                    row = radix * nxt - digit * var
                    if acc is not None:
                        row -= acc
                    self.model.addLConstr(row, GRB.EQUAL, 0.0, name=f'def_{name}')
                    acc = nxt
                used += width
            expr.addTerms(sign, acc)

    def add(self, name, sense, terms, rhs=0):
        terms = [(Fraction(q), var) for q, var in terms if q]
        rhs = Fraction(rhs)
        denom = rhs.denominator
        for q, _ in terms:
            denom = math.lcm(denom, q.denominator)
        right = rhs.numerator * (denom // rhs.denominator)
        coeff = [q.numerator * (denom // q.denominator) for q, _ in terms]
        divisor = abs(right)
        for k in coeff:
            divisor = math.gcd(divisor, k)
        divisor = divisor or 1
        right //= divisor
        coeff = [k // divisor for k in coeff]
        lengths = [abs(k).bit_length() for k in coeff]
        if right:
            lengths.append(abs(right).bit_length())
        # Keep ordinary small integer rows native. Scale larger rows by an
        # exact common factor, with lifts for terms outside the native range.
        shift = min(max(0, max(lengths, default=0) - 12), min(lengths, default=0) + 8)
        expr = gp.LinExpr()
        for i, (k, (_, var)) in enumerate(zip(coeff, terms)):
            self.add_product(expr, k, shift, var, f'lift_{name}_{i}')
        backend_rhs = self.native(right, shift)
        if backend_rhs is None:
            if self.one is None:
                self.one = self.model.addVar(lb=1.0, ub=1.0, name='constant_one')
            self.add_product(expr, -right, shift, self.one, f'lift_{name}_rhs')
            backend_rhs = 0.0
        self.model.addLConstr(expr, sense, backend_rhs, name=name)


def construct(model, d):
    rows = ExactRows(model)
    stock = [None] * d.K
    eta = {n: rows.free(f'eta[{n + 1}]') for n in d.order if d.children[n]}
    contributions = []
    for n in d.order:
        node = n + 1
        t = d.period[n]
        x = [model.addVar(lb=0.0, ub=GRB.INFINITY, vtype=GRB.INTEGER, name=f'x[{node},{i + 1}]')
             for i in range(d.M)]
        y = [model.addVar(lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS,
                          name=f'y[{node},{i + 1},{j + 1}]') for i in range(d.M) for j in range(d.N)]
        if n == 0:
            stock[n] = x
        else:
            stock[n] = [rows.free(f'S[{node},{i + 1}]') for i in range(d.M)]
            for i in range(d.M):
                model.addLConstr(stock[n][i] - stock[d.parent[n]][i] - x[i], GRB.EQUAL, 0,
                                 name=f'inclusive_stock[{node},{i + 1}]')
        for j in range(d.N):
            rows.add(f'8b_demand[{node},{j + 1}]', GRB.EQUAL, ((1, var) for var in y[j::d.N]), d.demand[n][j])
        for i in range(d.M):
            # (8c) times the strictly positive h_ti; division recovers B_t.
            terms = [(1, var) for var in y[i * d.N:(i + 1) * d.N]]
            terms.append((-d.h[t][i], stock[n][i]))
            rows.add(f'8c_capacity[{node},{i + 1}]', GRB.LESS_EQUAL, terms)
        g = rows.free(f'g[{node}]')
        terms = [(1, g)]
        terms.extend((-cost, var) for cost, var in zip(d.f[t], stock[n]))
        terms.extend((-cost, var) for cost, var in zip(d.c[t], y))
        rows.add(f'full_period_cost[{node}]', GRB.EQUAL, terms)
        # Tilded f and c have the same validated factor, including 1 at root.
        weighted_terms = [(-d.p[n] * d.base[n], g)]
        if d.children[n]:
            weighted_terms.append((-d.p[n] * d.threshold[n], eta[n]))
        if n != 0:
            u = model.addVar(lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS, name=f'u[{node}]')
            model.addLConstr(u + eta[d.parent[n]] - g, GRB.GREATER_EQUAL, 0, name=f'8d_excess[{node}]')
            weighted_terms.append((-d.p[n] * d.excess[n], u))
        contribution = rows.free(f'weighted_cost[{node}]')
        rows.add(f'8a_node_cost[{node}]', GRB.EQUAL, [(1, contribution)] + weighted_terms)
        contributions.append(contribution)
    z = rows.free('z')
    model.addLConstr(z - gp.quicksum(contributions), GRB.EQUAL, 0, name='8a_total_cost')
    model.setObjective(z, GRB.MINIMIZE)
    model.update()


def model_counts(d):
    K, M, N = d.K, d.M, d.N
    L = len(d.leaves)
    S = sum(t + 1 for t in d.period)
    return dict(nodes=K, leaves=L, inclusive_path_incidences=S,
                original_variables=K * (M + M * N) + K - L + K - 1,
                original_structural_rows=K * (N + M) + K - 1,
                direct_matrix_nonzeros_upper_bound=2 * K * M * N + M * S + (K - 1) * (M * N + 2) + M * (S - 1))


def attr(obj, key):
    try:
        return obj.getAttr(key)
    except (AttributeError, gp.GurobiError):
        return None


def finite(value):
    return value if value is not None and math.isfinite(value) else None


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF',
             'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED',
             'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT', 'MEM_LIMIT',
             'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    return next((s for s in names if getattr(GRB, s, None) == code), f'STATUS_{code}')


class SolverWarnings(logging.Handler):
    def __init__(self, output):
        super().__init__()
        self.output = output
        self.seen = set()

    def collect(self, message):
        for line in message.splitlines():
            line = line.strip()
            keywords = ('warning', 'numerical trouble', 'numerical error', 'ill-condition',
                        'unscaled primal violation', 'unscaled dual violation', 'large coefficient',
                        'large matrix coefficient', 'violates constraint', 'quad precision')
            if line not in self.seen and any(k in line.lower() for k in keywords):
                self.seen.add(line)
                self.output.append(line)

    def emit(self, record):
        self.collect(record.getMessage())

    def callback(self, model, where):
        if where == GRB.Callback.MESSAGE:
            self.collect(model.cbGet(GRB.Callback.MSG_STRING))


def snapshot(model):
    code = int(model.Status)
    count = int(model.SolCount)
    values = {}
    objective = gap = None
    quality = {'sol_count': count}
    if count > 0:
        objective = finite(model.ObjVal)
        gap = finite(attr(model, 'MIPGap'))
        if gap is not None and gap >= GRB.INFINITY:
            gap = None
        variables = model.getVars()
        values = dict(zip(model.getAttr('VarName', variables), map(finite, model.getAttr('X', variables))))
        for key, name in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            quality[key] = finite(attr(model, name))
    return dict(raw_status=code, status=status_name(code), objective_value=objective,
                variables=values, mip_gap=gap, quality=quality)


def describe_exception(exc):
    return f'{type(exc).__name__}: {exc}'


def run_model(result, model, d, seconds, validate_only, warnings):
    meta = result['solver_metadata']
    model.Params.OutputFlag = 1
    model.Params.LogToConsole = 0
    model.Params.Threads = 2
    model.Params.NodefileStart = 0.5
    model.Params.MemLimit = GRB.INFINITY
    model.Params.SoftMemLimit = GRB.INFINITY
    model.Params.TimeLimit = seconds
    model.Params.MIPGap = 0
    model.Params.MIPGapAbs = 0
    try:
        model.Params.InfUnbdInfo = 1
    except (AttributeError, gp.GurobiError) as exc:
        meta['inf_unbd_info_error'] = describe_exception(exc)
    meta['parameters'] = {'Threads': model.Params.Threads, 'NodefileStart': model.Params.NodefileStart,
                          'TimeLimit': model.Params.TimeLimit, 'MIPGap': 0, 'MIPGapAbs': 0}
    for key in ('MemLimit', 'SoftMemLimit'):
        value = getattr(model.Params, key)
        meta['parameters'][key] = 'unlimited' if value >= GRB.INFINITY else finite(value)
    if 'inf_unbd_info_error' not in meta:
        meta['parameters']['InfUnbdInfo'] = model.Params.InfUnbdInfo
    construct(model, d)
    meta['raw_status'] = int(model.Status)
    stats = {}
    for name in ('NumVars', 'NumIntVars', 'NumBinVars', 'NumConstrs', 'DNumNZs', 'MinCoeff',
                 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS', 'MinBound', 'MaxBound'):
        value = attr(model, name)
        if value is not None:
            stats[name] = finite(value)
    meta['model_statistics'] = stats
    if validate_only:
        result['status'] = 'VALIDATED'
        return

    def timed(call, label):
        start = time.perf_counter()
        try:
            call(warnings.callback)
        finally:
            duration = time.perf_counter() - start
            meta['consumed_solver_time_seconds'] += duration
            meta['gurobi_calls'].append({'operation': label, 'elapsed_seconds': duration})
            result['runtime_seconds'] = meta['consumed_solver_time_seconds']

    def optimize(callback):
        model.optimize(callback)

    timed(optimize, 'optimize')
    last = snapshot(model)
    meta['raw_status'] = last['raw_status']
    if last['raw_status'] == GRB.INF_OR_UNBD:
        meta['initial_status'] = last['status']
        meta['initial_raw_status'] = last['raw_status']
        if last['quality']['sol_count']:
            meta['initial_incumbent'] = last
        remaining = seconds - meta['consumed_solver_time_seconds']
        if remaining > 0:
            changes = {'DualReductions': 0, 'TimeLimit': remaining}
            record = {'parameter_changes': changes, 'raw_status': None, 'status': None}
            meta['status_rechecks'].append(record)
            try:
                model.Params.DualReductions = 0
                model.Params.TimeLimit = remaining
                model.reset()
                timed(optimize, 'optimize_without_dual_reductions')
                last = snapshot(model)
                record.update(raw_status=last['raw_status'], status=last['status'],
                              sol_count=last['quality']['sol_count'], has_incumbent=last['quality']['sol_count'] > 0)
            except Exception as exc:
                record['error'] = describe_exception(exc)
                raise
        else:
            meta['status_recheck_skipped'] = 'Gurobi time budget exhausted'
    result.update(status=last['status'], variables=last['variables'],
                  objective_value=last['objective_value'], mip_gap=last['mip_gap'])
    meta['raw_status'] = last['raw_status']
    meta.update(last['quality'])
    if last['quality']['sol_count']:
        result['objective_bound'] = finite(attr(model, 'ObjBound'))
        meta['original_model_check'] = check_incumbent(d, last)
        require(meta['original_model_check']['passed'], 'Returned policy failed source-formula check')
    if last['raw_status'] == GRB.INFEASIBLE:
        remaining = seconds - meta['consumed_solver_time_seconds']
        if remaining <= 0:
            meta['iis_skipped'] = 'Gurobi time budget exhausted'
        else:
            try:
                meta['iis_time_limit_seconds'] = remaining
                model.Params.TimeLimit = remaining
                timed(model.computeIIS, 'computeIIS')
                meta['iis_constraints'] = [row.ConstrName for row in model.getConstrs() if row.IISConstr]
                meta['iis_minimal'] = bool(model.IISMinimal)
                meta['iis_lower_bounds'] = [v.VarName for v in model.getVars() if v.IISLB]
                meta['iis_upper_bounds'] = [v.VarName for v in model.getVars() if v.IISUB]
            except Exception as exc:
                meta['iis_error'] = describe_exception(exc)


def main():
    global gp, GRB
    parser = argparse.ArgumentParser(description='Risk-averse multistage capacity planning, extensive form (8)')
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    meta = dict(raw_status=None, requested_time_limit_seconds=finite(args.time_limit),
                consumed_solver_time_seconds=0.0, status_rechecks=[], gurobi_calls=[], warnings=[])
    result = dict(instance_id=None, status='ERROR', objective_value=None, variables={},
                  runtime_seconds=None, mip_gap=None, solver_metadata=meta, error=None)
    warnings = SolverWarnings(meta['warnings'])
    logger = logging.getLogger('gurobipy')
    logger.addHandler(warnings)
    try:
        if hasattr(sys, 'set_int_max_str_digits'):
            sys.set_int_max_str_digits(0)
        with open(args.instance, encoding='utf-8-sig') as stream:
            input_data = json.load(stream, parse_float=Decimal, parse_constant=invalid_constant,
                                   object_pairs_hook=unique_object)
        metadata = input_data.get('metadata', {})
        require(isinstance(metadata, dict), 'metadata must be an object when supplied')
        instance_id = metadata.get('instance_id', Path(args.instance).stem)
        require(isinstance(instance_id, str) and instance_id, 'Expected a nonempty instance ID')
        result['instance_id'] = instance_id
        require(math.isfinite(args.time_limit) and args.time_limit >= 0, '--time-limit must be finite and nonnegative')
        d = validate(input_data)
        del input_data
        meta['source_model_counts'] = model_counts(d)
        meta['source_policy_check'] = witness_checks(d)
        import gurobipy as gp
        from gurobipy import GRB
        meta['gurobi_version'] = list(gp.gurobi.version())
        with gp.Model('risk_averse_multistage_capacity_8') as model:
            try:
                run_model(result, model, d, args.time_limit, args.validate_only, warnings)
            except Exception:
                code = attr(model, 'Status')
                if code is not None:
                    meta['raw_status'] = int(code)
                raise
    except Exception as exc:
        result.update(status='ERROR', objective_value=None, variables={}, mip_gap=None, error=describe_exception(exc))
        result.pop('objective_bound', None)
    finally:
        logger.removeHandler(warnings)
        Path(args.output).parent.mkdir(parents=True, exist_ok=True)
        with open(args.output, 'w', encoding='utf-8') as out:
            json.dump(result, out, allow_nan=False, ensure_ascii=True, indent=2)
            out.write('\n')
    return int(result['status'] == 'ERROR')


if __name__ == '__main__':
    sys.exit(main())
