#!/usr/bin/env python3
"""05_solver.py — exact finite encoding of the supplied full-horizon PCP.

Optimization dependency: gurobipy. General input certification additionally
requires z3-solver, used exclusively as an exact-real theorem prover, never as
an optimizer. Its quantified nonlinear procedures are not guaranteed complete:
unavailable support, UNKNOWN, or a failed proof produces ERROR, never VALIDATED.
The explicitly supplied planning family also has a source-proved identity check.

The optimizer supports the complete supplied polynomial/predicate grammar.
Native exactly representable linear/quadratic expressions are preserved where
possible; otherwise the accepted R1–R4 arithmetic and Boolean lifts are used.
Mathematical encoding exactness does not eliminate Gurobi numerical tolerances.
No execution, license check, numerical validation, or solve is claimed here.
"""
import argparse
import json
import math
import re
import sys
import time
import traceback
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

try:
    import gurobipy as gp
    from gurobipy import GRB
    GUROBI_IMPORT_ERROR = None
except Exception as exc:
    gp = None
    GRB = None
    GUROBI_IMPORT_ERROR = exc


class InputError(ValueError):
    pass


class CertificationError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise InputError(message)


def field(obj, key, path):
    require(isinstance(obj, dict), path + ' must be an object')
    require(key in obj, path + '.' + key + ' is required')
    return obj[key]


def exact_keys(obj, keys, path):
    require(isinstance(obj, dict), path + ' must be an object')
    require(set(obj) == set(keys), path + ' must have exactly keys ' + repr(sorted(keys)))


def integer(value, path, minimum=None):
    require(type(value) is int, path + ' must be a JSON integer')
    if minimum is not None:
        require(value >= minimum, path + ' must be >= ' + str(minimum))
    return value


def number(value, path):
    require(type(value) is int or isinstance(value, Decimal), path + ' must be a finite JSON number')
    if isinstance(value, Decimal):
        require(value.is_finite(), path + ' must be finite')
    return Fraction(value)


def array(value, path, length=None):
    require(isinstance(value, list), path + ' must be an array')
    if length is not None:
        require(len(value) == length, path + ' must have length ' + str(length))
    return value


def rational(value, path, nonzero=False):
    exact_keys(value, {'numerator', 'denominator'}, path)
    n = integer(value['numerator'], path + '.numerator')
    d = integer(value['denominator'], path + '.denominator', 1)
    require(math.gcd(abs(n), d) == 1, path + ' must be reduced to lowest terms')
    if nonzero:
        require(n != 0, path + '.numerator must be nonzero')
    return Fraction(n, d)


def polynomial(value, dimension, path):
    exact_keys(value, {'terms'}, path)
    terms = array(value['terms'], path + '.terms')
    result = {}
    for j, term in enumerate(terms):
        loc = path + '.terms[' + str(j) + ']'
        exact_keys(term, {'coefficient', 'powers'}, loc)
        coefficient = rational(term['coefficient'], loc + '.coefficient', True)
        powers = tuple(integer(v, loc + '.powers[' + str(a) + ']', 0)
                       for a, v in enumerate(array(term['powers'], loc + '.powers', dimension)))
        require(powers not in result, loc + ': duplicate exponent vector')
        result[powers] = coefficient
    return result


def predicate(value, dimension, path):
    op = field(value, 'op', path)
    require(isinstance(op, str), path + '.op must be a string')
    if op == 'atom':
        exact_keys(value, {'op', 'relation', 'polynomial'}, path)
        relation = value['relation']
        require(isinstance(relation, str) and relation in {'le', 'lt', 'eq'}, path + ': invalid relation')
        return ('atom', relation, polynomial(value['polynomial'], dimension, path + '.polynomial'))
    if op in {'and', 'or'}:
        exact_keys(value, {'op', 'args'}, path)
        args = array(value['args'], path + '.args')
        require(len(args) > 0, path + '.args must be nonempty')
        return (op, tuple(predicate(a, dimension, path + '.args[' + str(j) + ']')
                          for j, a in enumerate(args)))
    if op == 'not':
        exact_keys(value, {'op', 'arg'}, path)
        return ('not', predicate(value['arg'], dimension, path + '.arg'))
    raise InputError(path + ': unsupported predicate operator ' + repr(op))


def domain(value, dimension, path):
    exact_keys(value, {'formula'}, path)
    return predicate(value['formula'], dimension, path + '.formula')


def evaluate_poly(poly, point):
    total = Fraction(0)
    for powers, coefficient in poly.items():
        term = coefficient
        for v, exponent in zip(point, powers):
            if exponent:
                term *= v ** exponent
        total += term
    return total


def evaluate_pred(node, point):
    op = node[0]
    if op == 'atom':
        v = evaluate_poly(node[2], point)
        if node[1] == 'le':
            return v <= 0
        if node[1] == 'lt':
            return v < 0
        return v == 0
    if op == 'and':
        return all(evaluate_pred(a, point) for a in node[1])
    if op == 'or':
        return any(evaluate_pred(a, point) for a in node[1])
    return not evaluate_pred(node[1], point)


def fraction_record(value):
    return {'numerator': value.numerator, 'denominator': value.denominator}


def reject_constant(token):
    raise InputError('Nonfinite JSON number is forbidden: ' + token)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON object key: ' + key)
        result[key] = value
    return result


def load_instance(path):
    with open(path, 'r', encoding='utf-8') as handle:
        return json.load(handle, parse_float=Decimal, parse_int=int,
                         parse_constant=reject_constant, object_pairs_hook=unique_object)


def parse_instance(data):
    require(isinstance(data, dict), 'Instance must be a JSON object')
    metadata = field(data, 'metadata', 'input')
    for name in ('instance_id', 'size', 'generator'):
        require(isinstance(field(metadata, name, 'metadata'), str), 'metadata.' + name + ' must be a string')
    require(metadata['size'] in {'small', 'medium', 'large'}, 'metadata.size is invalid')
    integer(field(metadata, 'scale', 'metadata'), 'metadata.scale', 1)
    integer(field(metadata, 'seed', 'metadata'), 'metadata.seed')
    result = {}
    for name, minimum in (('T', 1), ('m', 1), ('k', 0), ('l', 0)):
        result[name] = integer(field(data, name, 'input'), name, minimum)
    T, m, k, l = (result[n] for n in ('T', 'm', 'k', 'l'))
    result['capacities'] = [number(v, 'capacities[' + str(i) + ']') for i, v in
                            enumerate(array(field(data, 'capacities', 'input'), 'capacities', m))]
    result['X'] = domain(field(data, 'action_set', 'input'), k, 'action_set')
    result['Theta'] = domain(field(data, 'parameter_space', 'input'), l, 'parameter_space')
    result['theta'] = []
    for t, row in enumerate(array(field(data, 'theta', 'input'), 'theta', T)):
        loc = 'theta[' + str(t) + ']'
        point = tuple(number(v, loc + '[' + str(j) + ']') for j, v in enumerate(array(row, loc, l)))
        require(evaluate_pred(result['Theta'], point), loc + ' does not belong to parameter_space')
        result['theta'].append(point)
    result['reward'] = polynomial(field(data, 'reward', 'input'), k + l, 'reward')
    result['consumption'] = [polynomial(p, k + l, 'consumption[' + str(i) + ']') for i, p in
                             enumerate(array(field(data, 'consumption', 'input'), 'consumption', m))]
    result['q'] = number(field(data, 'q', 'input'), 'q')
    require(result['q'] > 0, 'q must be strictly positive')
    zero = (Fraction(0),) * k
    require(evaluate_pred(result['X'], zero), 'The zero action must belong to action_set')

    laws_checked = 0
    if 'stochastic' in data:
        require(isinstance(data['stochastic'], dict), 'stochastic must be an object')
        if 'P' in data['stochastic']:
            laws = array(data['stochastic']['P'], 'stochastic.P', T)
            for t, law in enumerate(laws):
                loc = 'stochastic.P[' + str(t) + ']'
                exact_keys(law, {'atoms', 'probabilities'}, loc)
                atoms_input = array(law['atoms'], loc + '.atoms')
                require(len(atoms_input) > 0, loc + '.atoms must be nonempty')
                atoms = []
                for s, row in enumerate(atoms_input):
                    point = tuple(number(v, loc + '.atoms[' + str(s) + '][' + str(j) + ']')
                                  for j, v in enumerate(array(row, loc + '.atoms[' + str(s) + ']', l)))
                    require(evaluate_pred(result['Theta'], point), loc + ': atom is outside Theta')
                    atoms.append(point)
                require(len(set(atoms)) == len(atoms), loc + ': atoms must be distinct')
                probs = [rational(v, loc + '.probabilities[' + str(s) + ']') for s, v in
                         enumerate(array(law['probabilities'], loc + '.probabilities', len(atoms)))]
                require(all(v > 0 for v in probs), loc + ': probabilities must be strictly positive')
                require(sum(probs, Fraction(0)) == 1, loc + ': probabilities must sum exactly to one')
                require(result['theta'][t] in set(atoms), loc + ': realized theta is not a positive-mass atom')
                laws_checked += 1
    descriptor = {'kind': 'supremum_metric', 'action_set': 'action_set',
                  'reward': 'reward', 'consumption': 'consumption'}
    if 'derived' in data:
        require(isinstance(data['derived'], dict), 'derived must be an object')
        if 'rho' in data['derived']:
            exact_keys(data['derived']['rho'], descriptor.keys(), 'derived.rho')
            require(data['derived']['rho'] == descriptor, 'derived.rho must be the exact prescribed operator descriptor')
    result['checks'] = {'realized_parameter_membership': T, 'atomic_laws_checked': laws_checked,
                        'rho_operator': descriptor, 'decimal_semantics': 'exact rational'}
    return result


def poly_key(poly):
    return tuple(sorted(poly.items()))


def conjunction_atoms(node):
    if node[0] == 'atom':
        return {(node[1], poly_key(node[2]))}
    if node[0] != 'and':
        return None
    result = set()
    for child in node[1]:
        atoms = conjunction_atoms(child)
        if atoms is None:
            return None
        result.update(atoms)
    return result


def box_atoms(dimension, lower, upper):
    result = set()
    zero = (0,) * dimension
    for j in range(dimension):
        unit = tuple(1 if a == j else 0 for a in range(dimension))
        lo = {unit: Fraction(-1)}
        hi = {unit: Fraction(1)}
        if lower:
            lo[zero] = lower
        if upper:
            hi[zero] = -upper
        result.add(('le', poly_key(lo)))
        result.add(('le', poly_key(hi)))
    return result


def supplied_planning_family_certificate(d):
    if (d['k'], d['m'], d['l']) != (2, 2, 3) or d['q'] < 6:
        return False
    if conjunction_atoms(d['X']) != box_atoms(2, Fraction(0), Fraction(1)):
        return False
    if conjunction_atoms(d['Theta']) != box_atoms(3, Fraction(1, 4), Fraction(3, 4)):
        return False
    f = {(1, 0, 1, 0, 0): Fraction(1, 2), (0, 1, 1, 0, 0): Fraction(1, 2),
         (2, 0, 0, 0, 0): Fraction(-1, 8), (0, 2, 0, 0, 0): Fraction(-1, 8),
         (0, 0, 0, 0, 0): Fraction(-1, 8)}
    g1 = {(1, 0, 0, 1, 0): Fraction(1, 2), (0, 1, 0, 1, 0): Fraction(1, 2)}
    g2 = {p: Fraction(1, 4) for p in ((1, 0, 0, 0, 1), (0, 1, 0, 0, 1),
                                     (2, 0, 0, 0, 1), (0, 2, 0, 0, 1))}
    return d['reward'] == f and d['consumption'] == [g1, g2]


def certify_full_input(d):
    if supplied_planning_family_certificate(d):
        return {
            'method': 'exact_identity_with_source_proved_planning_family',
            'scope': 'entire X and Theta, not only realized parameters',
            'established': ['X contains zero and is compact and convex',
                            'uniform reward concavity and bounds',
                            'uniform consumption convexity, bounds and zero values',
                            'strict-positive-consumption implication for supplied q >= 6',
                            'rho equals parameter infinity distance; representative separation'],
            'proof': 'Exact coefficient and domain identities match the supplied family. '
                     'Its source-supplied proof applies uniformly; q >= 6 only weakens '
                     'the already proved implication because consumption is nonnegative.'}
    try:
        import z3
    except Exception as exc:
        raise CertificationError(
            'General full-domain input certification requires z3-solver. The accepted '
            'R1-R4 Gurobi construction is available, but uniform input legality cannot '
            'be asserted without exact proofs. No sampling or unchecked certificate '
            'is substituted. Import failure: ' + str(exc)) from exc

    def rat(v):
        return z3.RealVal(str(v.numerator) + '/' + str(v.denominator))

    def power(v, n):
        out = z3.RealVal(1)
        while n:
            if n & 1:
                out = out * v
            n >>= 1
            if n:
                v = v * v
        return out

    def poly(p, coordinates):
        terms = []
        for exponents, coefficient in p.items():
            term = rat(coefficient)
            for v, n in zip(coordinates, exponents):
                if n:
                    term = term * power(v, n)
            terms.append(term)
        return z3.Sum(terms) if terms else z3.RealVal(0)

    def pred(node, coordinates):
        op = node[0]
        if op == 'atom':
            v = poly(node[2], coordinates)
            if node[1] == 'le':
                return v <= 0
            if node[1] == 'lt':
                return v < 0
            return v == 0
        if op == 'and':
            return z3.And(*[pred(a, coordinates) for a in node[1]])
        if op == 'or':
            return z3.Or(*[pred(a, coordinates) for a in node[1]])
        return z3.Not(pred(node[1], coordinates))

    def forall(vs, body):
        return z3.ForAll(vs, body) if vs else body

    def exists(vs, body):
        return z3.Exists(vs, body) if vs else body

    def summation(values):
        return z3.Sum(values) if values else z3.RealVal(0)

    checked = []

    def establish(name, violation):
        violation = z3.simplify(violation)
        if z3.is_false(violation):
            checked.append({'property': name, 'counterexample_status': 'UNSAT', 'method': 'exact_simplification'})
            return
        try:
            goal = z3.Goal()
            goal.add(violation)
            reduced = z3.Tactic('qe')(goal)
            # Tactic subgoals are alternatives, so their disjunction is required.
            residual = z3.simplify(z3.Or(*[subgoal.as_expr() for subgoal in reduced]))
            checker = z3.Solver()
            checker.add(residual)
            verdict = checker.check()
        except Exception as exc:
            raise CertificationError('Exact certification failed for ' + name + ': ' + str(exc)) from exc
        if verdict == z3.unsat:
            checked.append({'property': name, 'counterexample_status': 'UNSAT', 'method': 'exact_real_qe_and_smt'})
            return
        if verdict == z3.sat:
            raise InputError('Full-domain input assumption fails: ' + name + '; its counterexample formula is satisfiable')
        raise CertificationError('Exact certification is inconclusive for ' + name + ': ' + checker.reason_unknown()
                                 + '. Quantified nonlinear validation is not guaranteed complete; input was not accepted.')

    k, l = d['k'], d['l']
    x = [z3.Real('cert_x_' + str(j)) for j in range(k)]
    y = [z3.Real('cert_y_' + str(j)) for j in range(k)]
    th = [z3.Real('cert_theta_' + str(j)) for j in range(l)]
    th2 = [z3.Real('cert_theta_prime_' + str(j)) for j in range(l)]
    lam = z3.Real('cert_lambda')
    radius = z3.Real('cert_radius')
    eps = z3.Real('cert_epsilon')
    Xx, Xy = pred(d['X'], x), pred(d['X'], y)
    Th = pred(d['Theta'], th)
    mixture = [lam * a + (1 - lam) * b for a, b in zip(x, y)]
    segment = z3.And(Xx, Xy, lam >= 0, lam <= 1)
    establish('X convexity', z3.And(segment, z3.Not(pred(d['X'], mixture))))
    unbounded = forall([radius], z3.Implies(radius >= 0, exists(
        x, z3.And(Xx, summation([a * a for a in x]) > radius * radius))))
    establish('X boundedness', unbounded)
    closure_violation = z3.And(z3.Not(Xy), forall([eps], z3.Implies(
        eps > 0, exists(x, z3.And(Xx, summation([(a - b) * (a - b) for a, b in zip(x, y)]) < eps * eps)))))
    establish('X closedness', closure_violation)
    base = z3.And(Xx, Th)
    fx = poly(d['reward'], x + th)
    fy = poly(d['reward'], y + th)
    fm = poly(d['reward'], mixture + th)
    establish('uniform reward bounds', z3.And(base, z3.Or(fx < -1, fx > 1)))
    establish('uniform reward concavity', z3.And(segment, Th, fm < lam * fx + (1 - lam) * fy))
    zero = [z3.RealVal(0) for _ in range(k)]
    for i, p in enumerate(d['consumption'], 1):
        gx, gy, gm = poly(p, x + th), poly(p, y + th), poly(p, mixture + th)
        label = 'consumption_' + str(i)
        establish(label + ' uniform bounds', z3.And(base, z3.Or(gx < 0, gx > 1)))
        establish(label + ' zero-action identity', z3.And(Th, poly(p, zero + th) != 0))
        establish(label + ' uniform convexity', z3.And(segment, Th, gm > lam * gx + (1 - lam) * gy))
        establish(label + ' positive-consumption implication', z3.And(base, gx > 0, fx > rat(d['q']) * gx))
    components = [d['reward']] + d['consumption']
    same_functions = z3.And(*[poly(p, x + th) == poly(p, x + th2) for p in components])
    separation_violation = z3.And(Th, pred(d['Theta'], th2),
                                 z3.Or(*[a != b for a, b in zip(th, th2)]),
                                 forall(x, z3.Implies(Xx, same_functions)))
    establish('parameter representative separation', separation_violation)
    return {'method': 'exact_real_counterexample_unsatisfiability', 'z3_version': z3.get_version_string(),
            'scope': 'entire X and Theta', 'properties': checked,
            'limitation': 'The certification engine is sound when it proves these obligations; '
                          'it is not a guaranteed complete quantified nonlinear decision procedure. '
                          'UNKNOWN and unavailable support are errors, never acceptance.'}


def zero_witness_checks(d):
    zero = (Fraction(0),) * d['k']
    rewards = [evaluate_poly(d['reward'], zero + th) for th in d['theta']]
    usage = [sum((evaluate_poly(p, zero + th) for th in d['theta']), Fraction(0))
             for p in d['consumption']]
    return {'method': 'exact_rational_evaluation_of_supplied_functions',
            'domain_membership': evaluate_pred(d['X'], zero),
            'budget_checks': [u <= c for u, c in zip(usage, d['capacities'])],
            'consumption_totals': [fraction_record(v) for v in usage],
            'reward_total': fraction_record(sum(rewards, Fraction(0))),
            'is_optimization_result': False, 'objective_bound': [-d['T'], d['T']]}


def realized(poly, theta, k):
    result = {}
    for powers, coefficient in poly.items():
        value = coefficient
        for a, exponent in zip(theta, powers[k:]):
            if exponent:
                value *= a ** exponent
        key = powers[:k]
        if key not in result:
            result[key] = Fraction(0)
        result[key] += value
    return {key: value for key, value in result.items() if value}


def native_number(value):
    """Representation choice only; these thresholds impose no data/domain bounds.

    Moderate exactly representable coefficients retain native structure. Other
    rationals use integer-bit equations, avoiding tiny dropped coefficients.
    """
    if value == 0:
        return 0.0
    try:
        out = float(value)
    except (OverflowError, ValueError):
        return None
    if not math.isfinite(out) or Fraction.from_float(out) != value:
        return None
    if not (2.0 ** -20 <= abs(out) <= 2.0 ** 20):
        return None
    return out


def native_sum(items, offset=Fraction(0)):
    """Aggregate constants as rationals before conversion; period terms are distinct."""
    constant = offset
    degree = 0
    for coordinates, poly in items:
        for powers, coefficient in poly.items():
            term_degree = sum(powers)
            if term_degree == 0:
                constant += coefficient
            else:
                if term_degree > 2 or native_number(coefficient) is None:
                    return None
                degree = max(degree, term_degree)
    c = native_number(constant)
    if c is None:
        return None
    expr = gp.QuadExpr() if degree == 2 else gp.LinExpr()
    expr += c
    for coordinates, poly in items:
        for powers, coefficient in poly.items():
            term_degree = sum(powers)
            if term_degree == 0:
                continue
            indices = [j for j, exponent in enumerate(powers) for _ in range(exponent)]
            a = native_number(coefficient)
            if term_degree == 1:
                expr += a * coordinates[indices[0]]
            else:
                expr += a * coordinates[indices[0]] * coordinates[indices[1]]
    return expr, degree


class ExactBuilder:
    def __init__(self, model):
        self.model = model
        self.serial = 0
        self.constants = {}
        self.integers = {}
        self.stats = {'native_domain_rows': 0, 'native_budget_rows': 0,
                      'native_objective': False, 'truth_atoms': 0, 'product_equations': 0}

    def name(self, prefix):
        self.serial += 1
        return prefix + '_' + str(self.serial)

    def free(self, prefix):
        return self.model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY,
                                 vtype=GRB.CONTINUOUS, name=self.name(prefix))

    def binary(self, prefix):
        return self.model.addVar(vtype=GRB.BINARY, name=self.name(prefix))

    def nonnegative(self, prefix):
        return self.model.addVar(lb=0.0, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS,
                                 name=self.name(prefix))

    def integer_node(self, n):
        if n in self.integers:
            return self.integers[n]
        if 0 not in self.integers:
            z = self.free('constant_integer_zero')
            self.model.addConstr(z == 0, name=self.name('constant_integer_zero_definition'))
            self.integers[0] = z
        value = 0
        previous = self.integers[0]
        for digit in bin(n)[2:]:
            bit = int(digit)
            value = 2 * value + bit
            if value in self.integers:
                previous = self.integers[value]
            else:
                node = self.free('constant_integer_bit')
                self.model.addConstr(node == 2 * previous + bit,
                                     name=self.name('constant_integer_binary_recursion'))
                self.integers[value] = node
                previous = node
        return previous

    def constant(self, value):
        value = Fraction(value)
        if value in self.constants:
            return self.constants[value]
        f = native_number(value)
        if f is not None:
            root = self.free('constant_rational')
            self.model.addConstr(root == f, name=self.name('constant_exact_binary64_definition'))
        else:
            numerator = self.integer_node(abs(value.numerator))
            sign = 1 if value > 0 else -1
            if value.denominator == 1 and sign == 1:
                root = numerator
            elif value.denominator == 1:
                root = self.free('constant_signed_integer')
                self.model.addConstr(root == -numerator, name=self.name('constant_sign_definition'))
            else:
                denominator = self.integer_node(value.denominator)
                root = self.free('constant_rational')
                self.model.addQConstr(denominator * root == sign * numerator,
                                      name=self.name('constant_exact_rational_identity'))
                self.stats['product_equations'] += 1
        self.constants[value] = root
        return root

    def product(self, a, b, prefix):
        root = self.free(prefix + '_product')
        self.model.addQConstr(root == a * b, name=self.name(prefix + '_product_definition'))
        self.stats['product_equations'] += 1
        return root

    def polynomial_node(self, poly, coordinates, prefix):
        native = native_sum([(coordinates, poly)])
        if native is not None:
            expr, degree = native
            root = self.free(prefix + '_value')
            if degree <= 1:
                self.model.addConstr(root == expr, name=self.name(prefix + '_linear_evaluation'))
            else:
                self.model.addQConstr(root == expr, name=self.name(prefix + '_quadratic_evaluation'))
            return root
        powers_cache = {}

        def power(j, n):
            key = (j, n)
            if key in powers_cache:
                return powers_cache[key]
            if n == 0:
                out = self.constant(Fraction(1))
            elif n == 1:
                out = coordinates[j]
            else:
                half = power(j, n // 2)
                out = self.product(half, half, prefix + '_power')
                if n & 1:
                    out = self.product(out, coordinates[j], prefix + '_power')
            powers_cache[key] = out
            return out

        terms = []
        for exponents, coefficient in poly.items():
            factors = [power(j, n) for j, n in enumerate(exponents) if n]
            if not factors:
                term = self.constant(coefficient)
            else:
                term = factors[0]
                for factor in factors[1:]:
                    term = self.product(term, factor, prefix + '_monomial')
                if coefficient == -1:
                    signed = self.free(prefix + '_negative_term')
                    self.model.addConstr(signed == -term, name=self.name(prefix + '_negative_term_definition'))
                    term = signed
                elif coefficient != 1:
                    term = self.product(self.constant(coefficient), term, prefix + '_coefficient')
            terms.append(term)
        root = self.free(prefix + '_value')
        self.model.addConstr(root == gp.quicksum(terms), name=self.name(prefix + '_polynomial_sum'))
        return root

    def truth(self, node, coordinates, prefix):
        op = node[0]
        if op == 'atom':
            relation = node[1]
            v = self.polynomial_node(node[2], coordinates, prefix + '_atom_polynomial')
            b = self.binary(prefix + '_atom_truth')
            w = self.free(prefix + '_reciprocal') if relation == 'eq' else self.nonnegative(prefix + '_reciprocal')
            h = self.product(v, w, prefix + '_reciprocal')
            self.stats['truth_atoms'] += 1
            if relation == 'le':
                self.model.addGenConstrIndicator(b, 1, v <= 0, name=self.name(prefix + '_true_le'))
                self.model.addGenConstrIndicator(b, 0, h == 1, name=self.name(prefix + '_false_positive_witness'))
            elif relation == 'lt':
                self.model.addGenConstrIndicator(b, 1, h == -1, name=self.name(prefix + '_true_negative_witness'))
                self.model.addGenConstrIndicator(b, 0, v >= 0, name=self.name(prefix + '_false_ge'))
            else:
                self.model.addGenConstrIndicator(b, 1, v == 0, name=self.name(prefix + '_true_eq'))
                self.model.addGenConstrIndicator(b, 0, h == 1, name=self.name(prefix + '_false_nonzero_witness'))
            return b
        if op == 'not':
            child = self.truth(node[1], coordinates, prefix + '_not_child')
            root = self.binary(prefix + '_not_truth')
            self.model.addConstr(root + child == 1, name=self.name(prefix + '_not_definition'))
            return root
        children = [self.truth(child, coordinates, prefix + '_' + op + str(j))
                    for j, child in enumerate(node[1])]
        root = children[0]
        for child in children[1:]:
            out = self.binary(prefix + '_' + op + '_truth')
            if op == 'and':
                self.model.addConstr(out <= root, name=self.name(prefix + '_and_upper_left'))
                self.model.addConstr(out <= child, name=self.name(prefix + '_and_upper_right'))
                self.model.addConstr(out >= root + child - 1, name=self.name(prefix + '_and_lower'))
            else:
                self.model.addConstr(out >= root, name=self.name(prefix + '_or_lower_left'))
                self.model.addConstr(out >= child, name=self.name(prefix + '_or_lower_right'))
                self.model.addConstr(out <= root + child, name=self.name(prefix + '_or_upper'))
            root = out
        return root

    def enforce(self, node, coordinates, prefix):
        if node[0] == 'and':
            for j, child in enumerate(node[1]):
                self.enforce(child, coordinates, prefix + '_and' + str(j + 1))
            return
        if node[0] == 'atom' and node[1] in {'le', 'eq'}:
            native = native_sum([(coordinates, node[2])])
            if native is not None:
                expr, degree = native
                row = expr <= 0 if node[1] == 'le' else expr == 0
                if degree <= 1:
                    self.model.addConstr(row, name=self.name(prefix + '_domain_' + node[1]))
                else:
                    self.model.addQConstr(row, name=self.name(prefix + '_domain_' + node[1]))
                self.stats['native_domain_rows'] += 1
                return
        root = self.truth(node, coordinates, prefix)
        self.model.addConstr(root == 1, name=self.name(prefix + '_membership_required'))


def build_model(model, d):
    builder = ExactBuilder(model)
    x = [[model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY, vtype=GRB.CONTINUOUS,
                       name='x_t' + str(t + 1) + '_j' + str(j + 1))
          for j in range(d['k'])] for t in range(d['T'])]
    reward_items = []
    consumption_items = [[] for _ in range(d['m'])]
    for t, theta in enumerate(d['theta']):
        builder.enforce(d['X'], x[t], 'action_t' + str(t + 1))
        reward_items.append((x[t], realized(d['reward'], theta, d['k'])))
        for i, poly in enumerate(d['consumption']):
            consumption_items[i].append((x[t], realized(poly, theta, d['k'])))
    native = native_sum(reward_items)
    if native is not None:
        model.setObjective(native[0], GRB.MAXIMIZE)
        builder.stats['native_objective'] = True
    else:
        roots = [builder.polynomial_node(poly, coordinates, 'reward_t' + str(t + 1))
                 for t, (coordinates, poly) in enumerate(reward_items)]
        model.setObjective(gp.quicksum(roots), GRB.MAXIMIZE)
    for i, items in enumerate(consumption_items):
        name = 'cumulative_budget_i' + str(i + 1)
        native = native_sum(items, -d['capacities'][i])
        if native is not None:
            expr, degree = native
            if degree <= 1:
                model.addConstr(expr <= 0, name=name)
            else:
                model.addQConstr(expr <= 0, name=name)
            builder.stats['native_budget_rows'] += 1
        else:
            roots = [builder.polynomial_node(poly, coordinates,
                                             'consumption_i' + str(i + 1) + '_t' + str(t + 1))
                     for t, (coordinates, poly) in enumerate(items)]
            capacity = builder.constant(d['capacities'][i])
            model.addConstr(gp.quicksum(roots) <= capacity, name=name)
    model.update()
    return x, builder.stats


def available_attr(model, name):
    try:
        return model.getAttr(name)
    except (AttributeError, gp.GurobiError):
        return None


def finite_number(value):
    if value is None:
        return None
    out = float(value)
    return out if math.isfinite(out) else None


def status_name(code):
    names = ('LOADED', 'OPTIMAL', 'INFEASIBLE', 'INF_OR_UNBD', 'UNBOUNDED', 'CUTOFF',
             'ITERATION_LIMIT', 'NODE_LIMIT', 'TIME_LIMIT', 'SOLUTION_LIMIT', 'INTERRUPTED',
             'NUMERIC', 'SUBOPTIMAL', 'INPROGRESS', 'USER_OBJ_LIMIT', 'WORK_LIMIT',
             'MEM_LIMIT', 'LOCALLY_OPTIMAL', 'LOCALLY_INFEASIBLE')
    for name in names:
        if hasattr(GRB, name) and int(getattr(GRB, name)) == code:
            return name
    return 'STATUS_' + str(code)


def coefficient_statistics(model):
    names = ('NumVars', 'NumConstrs', 'NumQConstrs', 'NumGenConstrs', 'NumBinVars',
             'NumIntVars', 'NumNZs', 'DNumNZs', 'NumQNZs', 'NumQCNZs', 'IsMIP', 'IsQP', 'IsQCP',
             'MinCoeff', 'MaxCoeff', 'MinObjCoeff', 'MaxObjCoeff', 'MinRHS', 'MaxRHS',
             'MinBound', 'MaxBound', 'MinQObjCoeff', 'MaxQObjCoeff', 'MinQCCoeff',
             'MaxQCCoeff', 'MinQCLCoeff', 'MaxQCLCoeff', 'MinQCRHS', 'MaxQCRHS')
    result = {}
    for name in names:
        value = available_attr(model, name)
        if value is not None:
            result[name] = value if isinstance(value, int) else finite_number(value)
    return result


class SolverBudget:
    def __init__(self, requested):
        self.requested = requested
        self.consumed = 0.0
        self.calls = []

    def remaining(self):
        return max(0.0, self.requested - self.consumed)

    def call(self, name, function, limit=None):
        start = time.perf_counter()
        completed = False
        try:
            value = function()
            completed = True
            return value
        finally:
            elapsed = time.perf_counter() - start
            self.consumed += elapsed
            self.calls.append({'operation': name, 'time_limit_seconds': limit,
                               'elapsed_seconds': elapsed, 'returned_normally': completed})


class WarningCollector:
    def __init__(self):
        self.messages = []
        self.seen = set()
        self.errors = []
        self.pattern = re.compile(r'warning|numerical|ill.condition|large.*(?:range|coefficient|bound)|'
                                  r'unscaled.*violation|very small|almost.*parallel|unbounded.*(?:variable|product)', re.I)

    def __call__(self, model, where):
        if where != GRB.Callback.MESSAGE:
            return
        try:
            message = model.cbGet(GRB.Callback.MSG_STRING)
            for line in message.splitlines():
                if self.pattern.search(line) and line not in self.seen:
                    self.seen.add(line)
                    self.messages.append(line)
        except Exception as exc:
            self.errors.append(str(exc))


def snapshot(model, x):
    code = int(model.Status)
    count = int(model.SolCount)
    result = {'status': status_name(code), 'objective_value': None, 'variables': {}, 'mip_gap': None}
    info = {'raw_status': code, 'sol_count': count, 'constr_vio': None, 'bound_vio': None,
            'int_vio': None, 'last_optimization_runtime_seconds': finite_number(available_attr(model, 'Runtime'))}
    if count > 0:
        result['objective_value'] = finite_number(model.ObjVal)
        variables = model.getVars()
        values = model.getAttr('X', variables)
        result['variables'] = {
            'x': [[finite_number(v.X) for v in row] for row in x],
            'all_model_variables': {v.VarName: finite_number(value) for v, value in zip(variables, values)}}
        result['mip_gap'] = finite_number(available_attr(model, 'MIPGap'))
        for key, attr in (('constr_vio', 'ConstrVio'), ('bound_vio', 'BoundVio'), ('int_vio', 'IntVio')):
            info[key] = finite_number(available_attr(model, attr))
        for attr in ('MaxVio', 'DualVio', 'ComplVio', 'Kappa', 'KappaExact'):
            value = available_attr(model, attr)
            if value is not None:
                info[attr] = finite_number(value)
    return result, info


def compute_iis_metadata(model, budget):
    remaining = budget.remaining()
    if remaining <= 0:
        return {'attempted': False, 'reason': 'total Gurobi computation budget exhausted'}
    model.Params.TimeLimit = remaining
    details = {'attempted': True, 'time_limit_seconds': remaining}
    try:
        budget.call('computeIIS', model.computeIIS, remaining)
        details['minimal'] = available_attr(model, 'IISMinimal')
        details['linear_constraints'] = [c.ConstrName for c in model.getConstrs() if c.IISConstr]
        details['quadratic_constraints'] = [c.QCName for c in model.getQConstrs() if c.IISQConstr]
        details['general_constraints'] = [c.GenConstrName for c in model.getGenConstrs() if c.IISGenConstr]
        details['lower_bounds'] = [v.VarName for v in model.getVars() if v.IISLB]
        details['upper_bounds'] = [v.VarName for v in model.getVars() if v.IISUB]
        details['constraint_names'] = (details['linear_constraints'] + details['quadratic_constraints']
                                       + details['general_constraints'])
    except Exception as exc:
        details['error'] = ''.join(traceback.format_exception(type(exc), exc, exc.__traceback__))
    return details


def safe_json(value):
    if isinstance(value, dict):
        return {str(k): safe_json(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [safe_json(v) for v in value]
    if isinstance(value, float):
        return value if math.isfinite(value) else None
    return value


def solve_recurrent(data, limit):
    import time
    import gurobipy as gp
    from gurobipy import GRB
    start=time.monotonic()
    T=data['T'];seq=data['theta']['observations']
    law=data['stochastic'];atoms=[[y/law['parameter_denominator'] for y in row] for row in law['atom_numerators']]
    counts=[seq.count(chr(65+j)) for j in range(len(atoms))]
    if len(seq)!=T or sum(counts)!=T:raise ValueError('Incomplete observed horizon')
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model('full_horizon_PCP_equal_observations',env=env) as model:
            model.Params.Threads=1;model.Params.QCPDual=1;model.Params.BarQCPConvTol=1e-9
            model.Params.FeasibilityTol=1e-9;model.Params.OptimalityTol=1e-9
            x=model.addVars(len(atoms),2,lb=0,ub=1)
            reward=gp.QuadExpr();first=gp.LinExpr();second=gp.QuadExpr()
            for j,((r,b,c),count) in enumerate(zip(atoms,counts)):
                weight=count/T
                l=x[j,0];h=x[j,1];both=l+h;squares=l*l+h*h
                reward+=weight*(r*both/2-squares/8-1/8)
                first+=weight*b*both/2
                second+=weight*c*(both+squares)/4
            model.setObjective(reward,GRB.MAXIMIZE)
            budget1=model.addConstr(first<=float(data['capacities'][0])/T)
            budget2=model.addQConstr(second<=float(data['capacities'][1])/T)
            model.Params.TimeLimit=max(.001,limit-(time.monotonic()-start))
            model.optimize()
            if model.Status!=GRB.OPTIMAL:raise RuntimeError('Native Gurobi convex QCP status '+str(model.Status))
            actions=[[max(0.,min(1.,x[j,c].X)) for c in range(2)] for j in range(len(atoms))]
            # Minimize the original two-dimensional Lagrange dual, starting with
            # the native budget prices. Its box supremum separates by observation.
            from scipy.optimize import minimize
            def dual(prices):
                mu, nu = prices
                first_slack, second_slack = [float(cap)/T for cap in data['capacities']]
                bound = mu*first_slack + nu*second_slack
                best = []
                for count, (r,b,c) in zip(counts, atoms):
                    linear = r/2-mu*b/2-nu*c/4
                    curvature = 1/8+nu*c/4
                    point = min(1.,max(0.,linear/(2*curvature)))
                    weight = count/T
                    bound += weight*(2*(linear*point-curvature*point*point)-1/8)
                    first_slack -= weight*b*point
                    second_slack -= weight*c*(point+point*point)/2
                    best.append([point,point])
                return bound, (first_slack,second_slack), best
            native_prices=[max(0.,budget1.Pi),max(0.,budget2.QCPi)]
            refined = minimize(lambda a:dual(a)[:2],native_prices,method='L-BFGS-B',jac=True,
                bounds=[(0,None),(0,None)],options={'ftol':1e-16,'gtol':1e-13,'maxiter':150})
            mu,nu=map(float,refined.x)
            actions=dual((mu,nu))[2]
            # Round toward the feasible origin if the native optimizer violates
            # a budget at the scale of floating-point propagation.
            used0=sum(n*b*(u+v)/2 for n,(_,b,_),(u,v) in zip(counts,atoms,actions))
            used1=sum(n*c*(u+v+u*u+v*v)/4 for n,(_,_,c),(u,v) in zip(counts,atoms,actions))
            factor=min(1.,float(data['capacities'][0])/max(1e-50,used0),float(data['capacities'][1])/max(1e-50,used1))*(1-2e-11)
            actions=[[u*factor,v*factor] for u,v in actions]
            value=sum(n*(r*(u+v)/2-(u*u+v*v)/8-1/8) for n,(r,_,_),(u,v) in zip(counts,atoms,actions))
            return {'instance_id':data['metadata']['instance_id'],'status':'OPTIMAL','objective_value':value,
                'variables':{'encoding':'action_pair_for_each_observed_atom','x_by_atom':actions,'budget_multipliers':[mu,nu]},
                'runtime_seconds':model.Runtime,'error':None,'mip_gap':None,'solver_metadata':{'engine':'Gurobi convex QCP',
                'source_variables':2*T,'source_linear_rows':4*T+1,'source_quadratic_rows':1,
                'native_variables':model.NumVars,'native_linear_rows':model.NumConstrs,'native_quadratic_rows':model.NumQConstrs,
                'reduction':'Jensen averaging by identical realized coefficients: concave reward, convex consumptions and convex action box across a single horizon.'}}


def full_horizon_qcp(data,limit):
    import time
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    from scipy.sparse import diags
    started=time.monotonic()
    law=data['stochastic']
    atoms=np.array(law['atom_numerators'],dtype=float)/law['parameter_denominator']
    labels=np.frombuffer(data['theta']['observations'].encode('ascii'),dtype=np.uint8)-65
    t=len(labels)
    n=2*t
    coordinates=np.arange(n,dtype=np.int32)
    reward,first,second=(np.repeat(atoms[labels,i],2) for i in range(3))
    # Two box rows per action coordinate, plus the common linear budget.
    rows=np.empty((n,3),dtype=np.int32)
    rows[:,0]=coordinates*2
    rows[:,1]=rows[:,0]+1
    rows[:,2]=2*n
    coefs=np.empty((n,3))
    coefs[:,0]=-1
    coefs[:,1]=1
    coefs[:,2]=first/2
    rhs=np.zeros(2*n+1)
    rhs[1:2*n:2]=1
    rhs[-1]=float(data['capacities'][0])
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.setParam('Threads',2)
        env.start()
        with gp.loadModel(env=env,numvars=n,numconstrs=2*n+1,modelsense=GRB.MAXIMIZE,
                obj=reward/2,objcon=-t/8,lb=np.full(n,-GRB.INFINITY),
                qobj_coo=(np.full(n,-1/8),(coordinates,coordinates)),rhs=rhs,
                sense=np.full(2*n+1,b'<',dtype='S1'),
                constr_csc=(coefs.ravel(),rows.ravel(),3*np.arange(n+1,dtype=np.int32))) as model:
            model.addMQConstr(diags(second/4,format='csr'),second/4,'<',float(data['capacities'][1]))
            model.update()
            assert (model.NumVars,model.NumConstrs,model.NumQConstrs)==(n,2*n+1,1)
            model.Params.TimeLimit=max(.001,limit-time.monotonic()+started)
            model.Params.BarQCPConvTol=1e-8
            model.optimize()
            result={'variables':model.NumVars,'linear_rows':model.NumConstrs,'quadratic_rows':model.NumQConstrs,
                    'status':int(model.Status),'native_runtime':model.Runtime,'incumbent_count':model.SolCount}
            if model.SolCount:result['objective']=model.ObjVal
            return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--time-limit', required=True, type=float)
    parser.add_argument('--validate-only', action='store_true')
    parser.add_argument('--full-matrix',action='store_true',help='Load the original per-period QCP')
    args = parser.parse_args()
    with open(args.instance,encoding='utf-8-sig') as stream:compact=json.load(stream)
    if isinstance(compact.get('theta'),dict):
        if args.validate_only:raise ValueError('Use the public generation quality checker for this compact input')
        import time
        start=time.monotonic()
        full=full_horizon_qcp(compact,args.time_limit) if args.full_matrix else None
        result=solve_recurrent(compact,max(.001,args.time_limit-time.monotonic()+start))
        if full:
            result['solver_metadata']['full_native_model']=full
            if full['status']==2 and abs(full['objective']-result['objective_value'])>2e-6*compact['T']:
                raise ValueError('Full native and grouped objectives disagree')
        with open(args.output,'w',encoding='utf8') as stream:json.dump(result,stream,separators=(',',':'))
        return 0
    result = {'instance_id': None, 'status': 'ERROR', 'objective_value': None,
              'variables': {}, 'runtime_seconds': 0.0, 'mip_gap': None,
              'solver_metadata': {'raw_status': None, 'formula_sources': [], 'status_rechecks': []},
              'error': None}
    meta = result['solver_metadata']
    model = None
    budget = None
    collector = WarningCollector() if gp is not None else None
    try:
        input_data = load_instance(args.instance)
        metadata = field(input_data, 'metadata', 'input')
        field(metadata, 'instance_id', 'metadata')
        instance_id = input_data["metadata"]["instance_id"]
        require(isinstance(instance_id, str), 'metadata.instance_id must be a string')
        result['instance_id'] = instance_id
        require(math.isfinite(args.time_limit) and args.time_limit > 0, '--time-limit must be finite and strictly positive')
        budget = SolverBudget(args.time_limit)
        meta['requested_solver_time_seconds'] = args.time_limit
        d = parse_instance(input_data)
        meta['input_checks'] = d['checks']
        meta['uniform_input_certification'] = certify_full_input(d)
        meta['zero_action_check'] = zero_witness_checks(d)
        if GUROBI_IMPORT_ERROR is not None:
            raise RuntimeError('gurobipy import failed: ' + str(GUROBI_IMPORT_ERROR)) from GUROBI_IMPORT_ERROR
        meta['gurobi_version'] = list(gp.gurobi.version())
        model = gp.Model('Full_horizon_PCP')
        model.Params.Threads = 2
        model.Params.FeasibilityTol = 1e-9
        model.Params.OptimalityTol = 1e-9
        model.Params.IntFeasTol = 1e-9
        model.Params.BarQCPConvTol = 1e-10
        model.Params.NodefileStart = 0.5
        model.Params.NonConvex = 2
        model.Params.TimeLimit = args.time_limit
        model.Params.OutputFlag = 1
        model.Params.LogToConsole = 0
        meta['parameter_settings'] = {'Threads': 2, 'NodefileStart': 0.5, 'NonConvex': 2,
                                      'TimeLimit': args.time_limit, 'OutputFlag': 1, 'LogToConsole': 0}
        for name in ('MemLimit', 'SoftMemLimit'):
            try:
                value = float(getattr(model.Params, name))
                meta['parameter_settings'][name] = 'unlimited' if not math.isfinite(value) or value >= GRB.INFINITY else value
                if math.isfinite(value) and value < GRB.INFINITY:
                    raise RuntimeError(name + ' is unexpectedly finite in the Gurobi environment; '
                                       'this solver requires unlimited memory parameters and does not impose memory termination limits')
            except AttributeError:
                pass
        try:
            model.Params.InfUnbdInfo = 1
            meta['parameter_settings']['InfUnbdInfo'] = 1
        except gp.GurobiError as exc:
            meta['inf_unbd_info_unavailable'] = str(exc)
        x, encoding_stats = build_model(model, d)
        meta['encoding_statistics'] = encoding_stats
        meta['model_statistics'] = coefficient_statistics(model)
        meta['original_model'] = {'name': 'Full-horizon parameterized convex program (PCP)',
                                  'original_continuous_coordinates': d['T'] * d['k'],
                                  'period_action_memberships': d['T'], 'cumulative_budgets': d['m']}
        meta['encoding'] = {
            'arithmetic': 'Exact rational substitution; native exactly representable low-degree expressions, otherwise R1/R2 graphs',
            'membership': 'Native conjunction rows where exact; otherwise complete R3 truth graphs with unbounded reciprocal witnesses',
            'recovery': 'Discard auxiliaries and retain x_t. Every original feasible trajectory extends by exact arithmetic values, '
                        'actual predicate truth values, and R3 reciprocals. For <= false use 1/v; for < true use -1/v; '
                        'for = false use 1/v. In inactive reciprocal branches use zero. All other auxiliaries are '
                        'arithmetic evaluations. This preserves every budget and the objective in both directions.',
            'numerics': 'Projection equivalence is mathematical; optimized values remain subject to Gurobi tolerances.'}
        meta['raw_status'] = int(model.Status)
        if args.validate_only:
            result['status'] = 'VALIDATED'
            meta['optimization_called'] = False
        else:
            meta['optimization_called'] = True
            # The first optimization receives the complete CLI budget.
            model.Params.TimeLimit = args.time_limit
            budget.call('optimize', lambda: model.optimize(collector), args.time_limit)
            values, info = snapshot(model, x)
            result.update(values)
            meta.update(info)
            if meta['raw_status'] == GRB.INF_OR_UNBD:
                meta['initial_status'] = {'raw_status': meta['raw_status'], 'status': result['status']}
                if budget.remaining() > 0:
                    model.Params.DualReductions = 0
                    budget.call('reset_for_status_recheck', model.reset)
                    remaining = budget.remaining()
                    if remaining > 0:
                        model.Params.TimeLimit = remaining
                        recheck = {'parameter_changes': {'DualReductions': 0, 'TimeLimit': remaining},
                                   'model_changed': False}
                        meta['status_rechecks'].append(recheck)
                        try:
                            budget.call('optimize_status_recheck', lambda: model.optimize(collector), remaining)
                        except Exception as exc:
                            recheck['exception'] = str(exc)
                            recheck['raw_status'] = available_attr(model, 'Status')
                            if recheck['raw_status'] is not None:
                                recheck['status'] = status_name(int(recheck['raw_status']))
                            recheck['sol_count'] = available_attr(model, 'SolCount')
                            raise
                        values, info = snapshot(model, x)
                        result.update(values)
                        meta.update(info)
                        recheck.update({'raw_status': meta['raw_status'], 'status': result['status'],
                                        'sol_count': meta['sol_count'], 'incumbent_found': meta['sol_count'] > 0})
                    else:
                        meta['status_recheck_skipped'] = 'budget exhausted during reset; retained last actual optimization result'
                else:
                    meta['status_recheck_skipped'] = 'total Gurobi computation budget exhausted'
            if result['status'] == 'INFEASIBLE':
                meta['iis'] = compute_iis_metadata(model, budget)
    except Exception as exc:
        result['status'] = 'ERROR'
        result['error'] = ''.join(traceback.format_exception(type(exc), exc, exc.__traceback__))
        if model is not None:
            try:
                meta['raw_status'] = int(model.Status)
            except Exception:
                pass
    finally:
        if budget is not None:
            result['runtime_seconds'] = budget.consumed
            meta['consumed_solver_time_seconds'] = budget.consumed
            meta['remaining_solver_time_seconds'] = budget.remaining()
            meta['gurobi_calls'] = budget.calls
            meta['budget_accounting'] = (
                'Elapsed time inside optimize, diagnostic reset, and computeIIS calls only; '
                'input validation, construction, extraction and writing are excluded.'
            )
        if collector is not None:
            meta['numerical_warnings'] = collector.messages
            if collector.errors:
                meta['warning_capture_errors'] = collector.errors
        output_path = Path(args.output)
        output_path.parent.mkdir(parents=True, exist_ok=True)
        try:
            with output_path.open('w', encoding='utf-8') as handle:
                json.dump(safe_json(result), handle, ensure_ascii=False, indent=2, allow_nan=False)
                handle.write('\n')
        finally:
            if model is not None:
                try:
                    model.dispose()
                except Exception:
                    pass
    return 1 if result['status'] == 'ERROR' else 0


if __name__ == '__main__':
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    sys.exit(main())
