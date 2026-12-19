"""Numerical feasibility utilities. No optimizer, reference solution, or status trust."""
import ast
import importlib.util
import math
from pathlib import Path
from types import ModuleType

ABS_TOL = 1e-6
REL_TOL = 1e-8
INT_TOL = 1e-6


def require(ok, message):
    if not ok:
        raise ValueError(message)


def number(value):
    require(type(value) in (int, float), 'Decision must be a JSON number, not a boolean')
    value = float(value)
    require(math.isfinite(value), 'Nonfinite decision or expression')
    return value


def solver(module_file, override=None, pure=False):
    path = Path(override) if override else Path(module_file).parent / 'source' / '05_solver.py'
    require(path.is_file(), 'Missing bundled source/05_solver.py')
    if pure:
        # Paper 21 attempts an optional Gurobi import at module scope. Compile
        # its unchanged stdlib imports/functions/classes, not its top-level try.
        tree = ast.parse(path.read_text(encoding='utf-8'), filename=str(path))
        allowed = (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef)
        body = [n for n in tree.body if isinstance(n, allowed)]
        for n in body:
            if isinstance(n, ast.Import):
                require(all(a.name.split('.')[0] != 'gurobipy' for a in n.names), 'Unexpected optimizer import')
            elif isinstance(n, ast.ImportFrom):
                require(n.module != 'gurobipy', 'Unexpected optimizer import')
        module = ModuleType('pure_source_solver')
        module.__file__ = str(path)
        exec(compile(ast.Module(body=body, type_ignores=[]), str(path), 'exec'), module.__dict__)
        return module
    spec = importlib.util.spec_from_file_location('bundled_source_solver', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def decisions(result):
    require(isinstance(result, dict), 'Result must be an object')
    payload = result.get('decisions', result.get('native_decisions', result))
    require(isinstance(payload, dict), 'Decision payload must be an object')
    value = payload.get('variables', payload)
    require(isinstance(value, dict) and value, 'Missing decision variables')
    return value


def leaves(value, prefix=()):
    if isinstance(value, dict):
        for key, child in value.items():
            yield from leaves(child, prefix + (str(key),))
    elif isinstance(value, list):
        for key, child in enumerate(value):
            yield from leaves(child, prefix + (str(key),))
    else:
        yield prefix, number(value)


class Rows:
    def __init__(self):
        self.count = 0
        self.max_violation = 0.0
        self.max_scaled_violation = 0.0

    def _row(self, name, left, right, equality):
        left, right = number(left), number(right)
        violation = abs(left-right) if equality else max(0.0, left-right)
        tolerance = ABS_TOL + REL_TOL * max(abs(left), abs(right))
        self.count += 1
        self.max_violation = max(self.max_violation, violation)
        self.max_scaled_violation = max(self.max_scaled_violation, violation/tolerance)
        require(violation <= tolerance, f'{name}: violation {violation:.12g} exceeds {tolerance:.12g}')

    def eq(self, name, left, right=0.0):
        self._row(name, left, right, True)

    def le(self, name, left, right):
        self._row(name, left, right, False)

    def domain(self, name, value, low=None, high=None, integer=False):
        value = number(value)
        if low is not None:
            self.le(name+'.lower', low, value)
        if high is not None:
            self.le(name+'.upper', value, high)
        if integer:
            self.count += 1
            require(abs(value-round(value)) <= INT_TOL, name+': integer domain violated')
        return value

    def finish(self, objective, result, **extra):
        objective = number(objective)
        claims = [result]
        for key in ('decisions','native_decisions'):
            if isinstance(result.get(key), dict): claims.append(result[key])
        for record in claims:
            for key in ('objective_value', 'objective'):
                if key in record:
                    claim = number(record[key])
                    tolerance = ABS_TOL + 1e-7*max(abs(objective), abs(claim))
                    require(abs(claim-objective) <= tolerance, 'Reported objective disagrees with recomputed objective')
        return {'passed': True, 'objective': objective, 'evidence': {
            'rows_checked': self.count, 'maximum_absolute_violation': self.max_violation,
            'maximum_tolerance_fraction': self.max_scaled_violation,
            'absolute_tolerance': ABS_TOL, 'relative_tolerance': REL_TOL,
            'integer_tolerance': INT_TOL, 'optimality_claimed': False,
            'reference_solution_used': False, **extra}}


def failure(exc):
    return {'passed': False, 'objective': None, 'evidence': {'error': type(exc).__name__+': '+str(exc), 'optimality_claimed': False}}
