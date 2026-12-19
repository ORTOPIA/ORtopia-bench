"""Pure numerical checking helpers. This is not an OS sandbox."""
import ast
from decimal import Decimal
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import types

ATOL = 1e-6
RTOL = 1e-9
_MODULES = {}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def number(value):
    need(not isinstance(value, bool) and isinstance(value, (int, float, Decimal, Fraction)),
         'Expected a numeric decision/objective')
    out = float(value)
    need(math.isfinite(out), 'Nonfinite decision/objective')
    return out


def exact_keys(obj, keys, name):
    need(isinstance(obj, dict) and set(obj) == set(keys), 'Missing or extra ' + name + ' entries')


def numbers(value, decimal=False):
    if isinstance(value, dict):
        return {k: numbers(v, decimal) for k, v in value.items()}
    if isinstance(value, list):
        return [numbers(v, decimal) for v in value]
    if isinstance(value, float) and decimal:
        return Decimal(str(value))
    if isinstance(value, Decimal) and not decimal:
        return float(value)
    return value


def source(path, expected_hash, owner_file):
    if path is None:
        parent = Path(owner_file).resolve().parent
        choices = [parent / 'source/05_solver.py', parent / 'solver.py', parent / '05_solver.py']
        path = next((p for p in choices if p.is_file()), choices[0])
    path = Path(path).resolve()
    raw = path.read_bytes()
    actual_hash = hashlib.sha256(raw).hexdigest()
    permitted = {expected_hash} if isinstance(expected_hash, str) else set(expected_hash)
    need(actual_hash in permitted, 'Solver source SHA256 mismatch')
    if actual_hash not in _MODULES:
        tree = ast.parse(raw, filename=str(path))
        # Paper 59 imports Gurobi at module initialization. Skip precisely that
        # top-level import block; no model-building function is ever called.
        tree.body = [n for n in tree.body if not (isinstance(n, ast.Try) and any(
            isinstance(a, ast.Import) and any(x.name == 'gurobipy' for x in a.names)
            for a in ast.walk(n)))]
        module = types.ModuleType('reviewed_pure_source_' + actual_hash[:12])
        module.__file__ = str(path)
        module.__source_sha256__ = actual_hash
        exec(compile(tree, str(path), 'exec'), module.__dict__)
        _MODULES[actual_hash] = module
    return _MODULES[actual_hash]


class Audit:
    def __init__(self):
        self.counts = {}
        self.max_absolute_violation = 0.0
        self.max_ratio = 0.0
        self.worst = None
        self.failures = []
        self.objective = None

    def row(self, family, lhs, rhs=0, sense='le'):
        lhs, rhs = number(lhs), number(rhs)
        violation = abs(lhs-rhs) if sense == 'eq' else max(0., lhs-rhs)
        tolerance = ATOL + RTOL * max(1., abs(lhs), abs(rhs))
        self.counts[family] = self.counts.get(family, 0) + 1
        self.max_absolute_violation = max(self.max_absolute_violation, violation)
        ratio = violation / tolerance
        if ratio > self.max_ratio:
            self.max_ratio, self.worst = ratio, family
        if ratio > 1 and len(self.failures) < 12:
            self.failures.append({'family': family, 'lhs': lhs, 'rhs': rhs,
                                  'sense': sense, 'violation': violation, 'tolerance': tolerance})

    def eq(self, family, lhs, rhs):
        self.row(family, lhs, rhs, 'eq')

    def ge(self, family, lhs, rhs=0):
        self.row(family, -number(lhs), -number(rhs))

    def integer(self, family, value):
        value = number(value)
        self.eq(family, value, round(value))

    def match(self, observed, expected, name):
        if isinstance(expected, dict):
            exact_keys(observed, expected, name)
            for key in expected:
                self.match(observed[key], expected[key], name)
        elif isinstance(expected, (list, tuple)):
            need(isinstance(observed, (list, tuple)) and len(observed) == len(expected), 'Shape mismatch: ' + name)
            for a, b in zip(observed, expected):
                self.match(a, b, name)
        elif isinstance(expected, (int, float, Decimal, Fraction)) and not isinstance(expected, bool):
            self.eq(name, observed, expected)
        else:
            need(observed == expected, 'Value mismatch: ' + name)

    def finish(self, result, extra=None):
        if self.objective is not None:
            self.eq('reported_objective', result['objective_value'], self.objective)
        return {'passed': not self.failures, 'objective': self.objective, 'evidence': {
            'row_counts': self.counts, 'max_absolute_violation': self.max_absolute_violation,
            'max_tolerance_ratio': self.max_ratio, 'worst_family': self.worst,
            'failures': self.failures, 'absolute_tolerance': ATOL, 'relative_tolerance': RTOL,
            'reference_witness_used': False, 'optimizer_calls': 0,
            'scope': 'Returned-solution feasibility and objective agreement; no new optimality proof.',
            **(extra or {})}}


def start(data, result):
    need(isinstance(result, dict) and result.get('error') is None, 'Result has an error')
    need(result.get('status') not in ('ERROR', 'INFEASIBLE', 'UNBOUNDED', 'INF_OR_UNBD', 'NOT_SOLVED'), 'No feasible-result status')
    need(result.get('instance_id') == data['metadata']['instance_id'], 'Instance identifier mismatch')
    number(result.get('objective_value'))
    need(isinstance(result.get('variables'), dict) and result['variables'], 'Missing returned variables')
    return Audit()


def failure(exc, audit=None):
    return {'passed': False, 'objective': audit.objective if audit else None,
            'error': type(exc).__name__ + ': ' + str(exc),
            'evidence': {'optimizer_calls': 0, 'reference_witness_used': False}}
