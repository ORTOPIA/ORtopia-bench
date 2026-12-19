#!/usr/bin/env python3
"""P0123: generate instances, solve them, and check feasibility.

All generation, optimization and validation functions are defined in this file.
Run ``python generator.py --help`` for scale, seed and output options.
Instance construction data and reference results are embedded below.
Install the third-party libraries imported by the model and configure Gurobi.
"""
from __future__ import annotations

import builtins as _builtins
import copy as _copy
import importlib.machinery as _machinery
import importlib.util as _import_util
from pathlib import Path as _Path
import subprocess as _subprocess
import sys as _sys
import types as _types

_SCRIPT = _Path(__file__).resolve()
_ROOT = _SCRIPT.parent
_PROBLEM_ID = 'P0123'
_SOURCE_MANIFEST = {'id': 'P0123', 'solver': 'solver_code/solver.py'}
_MODULES = {}


# Embedded instance and reference-solution data are decoded on demand in memory.
def embedded_data_keys():
    """Return the available instance and reference-result keys."""
    return tuple(_EMBEDDED_DATA)


def embedded_data_bytes(key):
    """Read the original bytes of one embedded data record."""
    import base64
    import zlib
    key = str(key).replace('\\', '/')
    if key not in _EMBEDDED_DATA:
        raise KeyError(f'Unknown embedded data key: {key}')
    return zlib.decompress(base64.b85decode(_EMBEDDED_DATA[key]))


def embedded_data_json(key):
    """Return a fresh JSON object for instance construction or reference checks."""
    import gzip
    import json
    raw = embedded_data_bytes(key)
    if str(key).endswith('.gz'):
        raw = gzip.decompress(raw)
    return json.loads(raw.decode('utf-8-sig'))


def _template_files(directory, pattern='*.json'):
    from fnmatch import fnmatchcase
    prefix = str(directory).strip('/') + '/'
    return sorted(key for key in _EMBEDDED_DATA
                  if key.startswith(prefix) and '/' not in key[len(prefix):]
                  and fnmatchcase(key[len(prefix):], pattern))




def _source_manifest():
    return _copy.deepcopy(_SOURCE_MANIFEST)


def _component_key(path):
    """Resolve an in-file component by its logical source name."""
    path = _Path(path)
    try:
        key = path.resolve().relative_to(_ROOT).as_posix()
    except ValueError:
        key = path.as_posix()
    if key in _COMPONENTS:
        return key
    candidates = [key for key in _COMPONENTS if _Path(key).name == path.name]
    if len(candidates) == 1:
        return candidates[0]
    raise ImportError(f'Unknown in-file component: {path}')


def _local_import(name, globals=None, locals=None, fromlist=(), level=0):
    """Resolve project functions here; use installed packages for external imports."""
    current = (globals or {}).get('_component_key_value', 'generator.py')
    filename = name.replace('.', '/') + '.py'
    candidates = [str(_Path(current).parent / filename).replace('\\', '/'),
                  'solver_code/' + filename, 'solver_code/generator_support/' + filename,
                  '_shared/' + filename]
    for key in candidates:
        if key in _COMPONENTS:
            if key not in _MODULES:
                _load_component(key, name)
            module = _MODULES[key]
            _sys.modules[name] = module
            return module
    return _builtins.__import__(name, globals, locals, fromlist, level)


def _initialize_component(module, key):
    """Initialize the ordinary Python definitions below in a separate namespace."""
    module.__file__ = str(_SCRIPT if key == 'generator.py' else _ROOT / key)
    module.__dict__.update(
        _component_key_value=key, _inline_spec=_inline_spec,
        _source_manifest=_source_manifest, _ROOT=_ROOT, _SCRIPT=_SCRIPT,
        _PROBLEM_ID=_PROBLEM_ID, _inline_subprocess_run=_inline_subprocess_run,
        _inline_subprocess_popen=_inline_subprocess_popen,
        _template_json=embedded_data_json, _template_files=_template_files)
    module.__dict__['__builtins__'] = dict(vars(_builtins), __import__=_local_import)
    _MODULES[key] = module
    _sys.modules[module.__name__] = module
    body = _COMPONENTS[key]
    _types.FunctionType(body.__code__, module.__dict__)()
    return module


class _InlineLoader:
    def __init__(self, key):
        self.key = key

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        _initialize_component(module, self.key)


def _inline_spec(name, path, *args, **kwargs):
    return _machinery.ModuleSpec(name, _InlineLoader(_component_key(path)), origin=str(_SCRIPT))


def _load_component(key, name=None):
    name = name or '_inline_' + key.replace('/', '_').replace('.', '_')
    spec = _inline_spec(name, _ROOT / key)
    module = _import_util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _same_file_command(command):
    """Run solver workers through this same file, preserving process time limits."""
    if isinstance(command, (list, tuple)):
        command = list(command)
        for i, value in enumerate(command[1:], 1):
            if str(value).endswith('.py'):
                key = _component_key(value)
                return command[:i] + [str(_SCRIPT), '--_component', key] + command[i+1:]
    return command


def _inline_subprocess_run(command, *args, **kwargs):
    return _subprocess.run(_same_file_command(command), *args, **kwargs)


def _inline_subprocess_popen(command, *args, **kwargs):
    return _subprocess.Popen(_same_file_command(command), *args, **kwargs)


# ========================================================================
# generator.py: complete in-file implementation
# ========================================================================
def _define_generator():
    global Path, build, calibrate, json, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    from pathlib import Path
    import sys,json
    from seeded_driver import run

    def build(base,n,r):
        d=_template_json(_template_files('instances/I001')[0])
        m=d["completed_model"];m["max_formation"]=8; m["depot_capacity"]=[25]*m["stations"]
        if n >= 180:
            # Extend the reference's five-minute frequency over one service day
            # and the same station-to-station dynamics along a longer corridor.
            trains=n//2;stations=20;spacing=5
            d["trains"]=[dict(id=i,s_iu=2,iota_i1=spacing*i) for i in range(trains)]
            d["stations"]=[dict(id=i) for i in range(stations)]
            m.update(stations=stations,baseline_arrivals=[1+spacing*i for i in range(trains)],
                     train_order_ids=list(range(trains)),dwells=[2]*trains,shift_bounds=[[0,5] for _ in range(trains)],
                     initial_units=[3]*stations,depot_capacity=[25]*stations,indexed_arrivals=True)
            for scenario in m["scenarios"]:
                scenario["passengers"]=[dict(id=i,origin=0,destination=r.randint(1,stations-1),
                                             arrival=r.randint(1,m["baseline_arrivals"][-1]),size=r.randint(1,3))
                                        for i in range(n)]
            return d
        for s in m["scenarios"]:
            s["passengers"]=[dict(id=i,origin=0,destination=r.randint(1,m["stations"]-1),arrival=r.randint(0,9),size=r.randint(1,3)) for i in range(n)]
        return d

    def calibrate(d,result,v):
        m=d["completed_model"]
        core=sys.modules["native_P0123"]
        plans=result["scenario_solutions"]+[core.evaluate(m,result["timetable"],s["passengers"],[]) for s in m["scenarios"]]
        m["max_formation"]=max([1]+[k for sc in plans for k in sc["formations"]]+[row["formation"] for sc in plans for row in sc["drt"]])
        for u in range(1,m["stations"]-1):
            m["depot_capacity"][u]=max([m["initial_units"][u]]+[stock for sc in plans for row in sc["inventory"] if row["station"]==u for time,stock in row["events"]])
        return {"criterion":"Limit formation length and intermediate depot storage to reference peak usage","formation_cap":m["max_formation"],"depot_capacities":m["depot_capacity"]}

    if __name__=="__main__":run("P0123",{"small":8,"medium":20,"large":200},build,calibrate)


# ========================================================================
# _shared/constraint_validation.py: complete in-file implementation
# ========================================================================
def _define__shared_constraint_validation():
    global Counter, __doc__, _logistic, _violation, audit_gurobi_model, checked_optimize, math, require_gurobi_feasible, validate_gurobi_model
    __doc__ = """Explicit checks of every constraint stored in a Gurobi model.

    This is not a proof that the coded model equals a paper/TeX model. That
    correspondence must be reviewed separately. Unknown constraints fail closed.
    Only numerical feasibility is checked here; optimality is not inferred.
    """
    import math
    from collections import Counter

    def _violation(lhs, sense, rhs):
        if sense == '=':
            return abs(lhs - rhs)
        if sense == '<':
            return max(0.0, lhs - rhs)
        if sense == '>':
            return max(0.0, rhs - lhs)
        raise ValueError('Unknown constraint sense: ' + str(sense))

    def _logistic(x):
        if x >= 0:
            return 1.0 / (1.0 + math.exp(-x))
        e = math.exp(x)
        return e / (1.0 + e)

    def audit_gurobi_model(model, values=None, tolerance=1e-5,
                           integer_tolerance=1e-5, max_failures=50):
        """Recompute linear/quadratic/general/SOS constraints and all domains.

        values may be a complete name->number mapping or a vector in getVars()
        order; if omitted, the incumbent is inspected. There is no relative
        tolerance and no reliance on the solver's status or ConstrVio attribute.
        """
        from gurobipy import GRB
        if not (math.isfinite(tolerance) and tolerance > 0 and
                math.isfinite(integer_tolerance) and integer_tolerance > 0):
            raise ValueError('Finite positive tolerances required')
        model.update()
        variables = model.getVars()
        expected = {'variables': len(variables), 'linear': model.NumConstrs,
                    'quadratic': model.NumQConstrs, 'general': model.NumGenConstrs,
                    'sos': model.NumSOS}
        checked = Counter()
        failures, unsupported = [], []
        failed_count = 0
        maximum = 0.0

        def add(kind, name, residual, tol=tolerance):
            nonlocal failed_count, maximum
            checked[kind] += 1
            residual = float(residual)
            if not math.isfinite(residual):
                failed = True
                shown = None
            else:
                residual = max(0.0, residual)
                maximum = max(maximum, residual)
                failed = residual > tol
                shown = residual
            if failed:
                failed_count += 1
                if len(failures) < max_failures:
                    failures.append({'kind': kind, 'name': str(name),
                                     'violation': shown, 'tolerance': tol})

        def result():
            counts = {k: checked[k] for k in expected}
            complete = counts == expected and not unsupported
            return {'passed': complete and failed_count == 0,
                    'complete_for_coded_model': complete,
                    'tex_equivalence_proved': False, 'expected': expected,
                    'checked': counts, 'domain_checks': checked['domain'],
                    'constraint_type_counts': dict(checked),
                    'tolerance': tolerance, 'integer_tolerance': integer_tolerance,
                    'max_violation': maximum, 'failed_check_count': failed_count,
                    'failures': failures, 'unsupported': unsupported,
                    'method': 'recomputed_constraints_and_domains'}

        if values is None:
            if model.SolCount <= 0:
                unsupported.append({'kind': 'solution', 'reason': 'no incumbent'})
                return result()
            numbers = model.getAttr('X', variables)
        elif isinstance(values, dict):
            names = [v.VarName for v in variables]
            if len(set(names)) != len(names):
                unsupported.append({'kind': 'solution', 'reason': 'duplicate variable names; use a vector'})
                return result()
            absent = [n for n in names if n not in values]
            if absent:
                unsupported.append({'kind': 'solution', 'reason': 'missing variables',
                                    'count': len(absent), 'examples': absent[:20]})
                return result()
            numbers = [values[n] for n in names]
        else:
            numbers = list(values)
            if len(numbers) != len(variables):
                unsupported.append({'kind': 'solution', 'reason': 'wrong vector length'})
                return result()
        try:
            numbers = [float(x) for x in numbers]
            if any(not math.isfinite(x) for x in numbers):
                raise ValueError('nonfinite candidate values')
        except (ValueError, TypeError, OverflowError) as exc:
            unsupported.append({'kind': 'solution', 'reason': str(exc)})
            return result()

        def value(v):
            return numbers[v.index]

        def lin(expr):
            return math.fsum([expr.getConstant()] +
                             [expr.getCoeff(i) * value(expr.getVar(i))
                              for i in range(expr.size())])

        def quad(expr):
            return math.fsum([lin(expr.getLinExpr())] +
                             [expr.getCoeff(i) * value(expr.getVar1(i)) * value(expr.getVar2(i))
                              for i in range(expr.size())])

        def nl(opcodes, data, parents):
            children = [[] for _ in opcodes]
            roots = []
            for i, p in enumerate(parents):
                if p == -1:
                    roots.append(i)
                elif 0 <= p < i:
                    children[p].append(i)
                else:
                    raise ValueError('Invalid NL tree topology')
            if len(roots) != 1:
                raise ValueError('NL expression must have one root')
            out = [None] * len(opcodes)
            unary = {GRB.OPCODE_UMINUS: lambda x: -x, GRB.OPCODE_SQUARE: lambda x: x*x,
                     GRB.OPCODE_SQRT: math.sqrt, GRB.OPCODE_SIN: math.sin,
                     GRB.OPCODE_COS: math.cos, GRB.OPCODE_TAN: math.tan,
                     GRB.OPCODE_EXP: math.exp, GRB.OPCODE_LOG: math.log,
                     GRB.OPCODE_LOG2: math.log2, GRB.OPCODE_LOG10: math.log10,
                     GRB.OPCODE_LOGISTIC: _logistic}
            if hasattr(GRB, 'OPCODE_TANH'):
                unary[GRB.OPCODE_TANH] = math.tanh
            for i in reversed(range(len(opcodes))):
                op = opcodes[i]
                a = [out[j] for j in children[i]]
                if op == GRB.OPCODE_CONSTANT:
                    v = float(data[i])
                elif op == GRB.OPCODE_VARIABLE:
                    v = value(data[i])
                elif op == GRB.OPCODE_PLUS:
                    v = math.fsum(a)
                elif op == GRB.OPCODE_MULTIPLY:
                    v = math.prod(a)
                elif op == GRB.OPCODE_MINUS and len(a) == 2:
                    v = a[0] - a[1]
                elif op == GRB.OPCODE_DIVIDE and len(a) == 2:
                    v = a[0] / a[1]
                elif op == GRB.OPCODE_POW and len(a) == 2:
                    v = math.pow(a[0], a[1])
                elif op == getattr(GRB, 'OPCODE_SIGNPOW', -100) and len(a) == 2:
                    v = math.copysign(math.pow(abs(a[0]), a[1]), a[0])
                elif op in unary and len(a) == 1:
                    v = unary[op](a[0])
                else:
                    raise ValueError('Unsupported NL opcode/arity: ' + str((op, len(a))))
                if not math.isfinite(v):
                    raise ValueError('Nonfinite NL expression')
                out[i] = v
            return out[roots[0]]

        for v, x in zip(variables, numbers):
            checked['variables'] += 1
            typ = v.VType
            if typ not in (GRB.CONTINUOUS, GRB.INTEGER, GRB.BINARY, GRB.SEMICONT, GRB.SEMIINT):
                unsupported.append({'kind': 'variable', 'name': v.VarName, 'type': typ})
                continue
            bounds = max(0.0, v.LB-x, x-v.UB)
            if typ in (GRB.SEMICONT, GRB.SEMIINT):
                bounds = min(abs(x), bounds)
            add('domain', v.VarName + ':bounds', bounds)
            if typ in (GRB.INTEGER, GRB.BINARY, GRB.SEMIINT):
                add('domain', v.VarName + ':integer', abs(x-round(x)), integer_tolerance)
            if typ == GRB.BINARY:
                add('domain', v.VarName + ':binary', min(abs(x), abs(x-1)), integer_tolerance)
        for c in model.getConstrs():
            try:
                add('linear', c.ConstrName, _violation(lin(model.getRow(c)), c.Sense, c.RHS))
            except Exception as exc:
                unsupported.append({'kind': 'linear', 'name': c.ConstrName, 'reason': str(exc)})
        for c in model.getQConstrs():
            try:
                add('quadratic', c.QCName, _violation(quad(model.getQCRow(c)), c.QCSense, c.QCRHS))
            except Exception as exc:
                unsupported.append({'kind': 'quadratic', 'name': c.QCName, 'reason': str(exc)})
        for i, c in enumerate(model.getSOSs()):
            try:
                typ, vs, weights = model.getSOS(c)
                order = sorted(range(len(vs)), key=lambda k: weights[k])
                active = [j for j, k in enumerate(order) if abs(value(vs[k])) > integer_tolerance]
                if typ == 1:
                    violation = max(0, len(active)-1)
                elif typ == 2:
                    violation = max(0, len(active)-2,
                                    int(len(active) == 2 and active[1] != active[0]+1))
                else:
                    raise ValueError('Unknown SOS type')
                add('sos', str(i), violation)
            except Exception as exc:
                unsupported.append({'kind': 'sos', 'name': str(i), 'reason': str(exc)})

        for c in model.getGenConstrs():
            kind, name = c.GenConstrType, c.GenConstrName
            try:
                if kind in (GRB.GENCONSTR_MAX, GRB.GENCONSTR_MIN):
                    f = model.getGenConstrMax if kind == GRB.GENCONSTR_MAX else model.getGenConstrMin
                    r, vs, constant = f(c)
                    args = [value(v) for v in vs] + [constant]
                    target = (max if kind == GRB.GENCONSTR_MAX else min)(args)
                    residual = abs(value(r)-target)
                elif kind == GRB.GENCONSTR_ABS:
                    r, v = model.getGenConstrAbs(c)
                    residual = abs(value(r)-abs(value(v)))
                elif kind in (GRB.GENCONSTR_AND, GRB.GENCONSTR_OR):
                    f = model.getGenConstrAnd if kind == GRB.GENCONSTR_AND else model.getGenConstrOr
                    r, vs = f(c)
                    for v in [r]+vs:
                        add('domain', name+':'+v.VarName+':logical', min(abs(value(v)), abs(value(v)-1)), integer_tolerance)
                    target = (all if kind == GRB.GENCONSTR_AND else any)(round(value(v)) == 1 for v in vs)
                    residual = abs(value(r)-int(target))
                elif kind == GRB.GENCONSTR_NORM:
                    r, vs, which = model.getGenConstrNorm(c)
                    a = [abs(value(v)) for v in vs]
                    if which == 0:
                        target = sum(x > integer_tolerance for x in a)
                    elif which == 1:
                        target = math.fsum(a)
                    elif which == 2:
                        target = math.hypot(*a)
                    elif which >= GRB.INFINITY:
                        target = max(a, default=0.0)
                    else:
                        raise ValueError('Unsupported norm')
                    residual = abs(value(r)-target)
                elif kind == GRB.GENCONSTR_INDICATOR:
                    binary, active, expr, sense, rhs = model.getGenConstrIndicator(c)
                    x = value(binary)
                    add('domain', name+':indicator_binary', min(abs(x), abs(x-1)), integer_tolerance)
                    residual = _violation(lin(expr), sense, rhs) if round(x) == int(active) else 0.0
                elif kind == GRB.GENCONSTR_PWL:
                    xvar, yvar, xs, ys = model.getGenConstrPWL(c)
                    x, y = value(xvar), value(yvar)
                    candidates = []
                    for j in range(len(xs)-1):
                        if xs[j] < xs[j+1] and xs[j]-tolerance <= x <= xs[j+1]+tolerance:
                            candidates.append(abs(y-(ys[j]+(ys[j+1]-ys[j])*(x-xs[j])/(xs[j+1]-xs[j]))))
                    for xx, yy in zip(xs, ys):
                        if abs(x-xx) <= tolerance:
                            candidates.append(abs(y-yy))
                    if x < xs[0]:
                        j = next(k for k in range(1, len(xs)) if xs[k] > xs[0])
                        candidates.append(abs(y-(ys[0]+(ys[j]-ys[0])*(x-xs[0])/(xs[j]-xs[0]))))
                    if x > xs[-1]:
                        j = next(k for k in reversed(range(len(xs)-1)) if xs[k] < xs[-1])
                        candidates.append(abs(y-(ys[-1]+(ys[-1]-ys[j])*(x-xs[-1])/(xs[-1]-xs[j]))))
                    if not candidates:
                        raise ValueError('PWL point could not be evaluated')
                    residual = min(candidates)
                elif kind == GRB.GENCONSTR_NL:
                    r, opcodes, data, parent = model.getGenConstrNLAdv(c)
                    residual = abs(value(r)-nl(opcodes, data, parent))
                else:
                    specs = {
                        GRB.GENCONSTR_POLY: ('Poly', None),
                        GRB.GENCONSTR_EXP: ('Exp', math.exp),
                        GRB.GENCONSTR_EXPA: ('ExpA', lambda x, a: math.pow(a, x)),
                        GRB.GENCONSTR_LOG: ('Log', math.log),
                        GRB.GENCONSTR_LOGA: ('LogA', lambda x, a: math.log(x)/math.log(a)),
                        GRB.GENCONSTR_POW: ('Pow', math.pow),
                        GRB.GENCONSTR_SIN: ('Sin', math.sin),
                        GRB.GENCONSTR_COS: ('Cos', math.cos),
                        GRB.GENCONSTR_TAN: ('Tan', math.tan),
                        GRB.GENCONSTR_LOGISTIC: ('Logistic', _logistic)}
                    if kind not in specs:
                        raise ValueError('Unsupported general constraint type: '+str(kind))
                    suffix, func = specs[kind]
                    x, y, *parameters = getattr(model, 'getGenConstr'+suffix)(c)
                    if suffix == 'Poly':
                        target = 0.0
                        for coefficient in parameters[0]:
                            target = target*value(x)+coefficient
                    else:
                        target = func(value(x), *parameters)
                    residual = abs(value(y)-target)
                add('general', name, residual)
            except Exception as exc:
                unsupported.append({'kind': 'general', 'name': name, 'type': int(kind), 'reason': str(exc)})
        return result()

    validate_gurobi_model = audit_gurobi_model

    def require_gurobi_feasible(model, **kwargs):
        report = audit_gurobi_model(model, **kwargs)
        model._full_constraint_validation = report
        if not report['passed']:
            raise ValueError('Constraint validation failed: '+repr(report))
        return report

    def checked_optimize(model, *args, **kwargs):
        """Drop-in optimize wrapper. A missing incumbent is never called feasible."""
        value = model.optimize(*args, **kwargs)
        if model.SolCount:
            require_gurobi_feasible(model)
        else:
            model._full_constraint_validation = audit_gurobi_model(model)
        return value


# ========================================================================
# _shared/seeded_driver.py: complete in-file implementation
# ========================================================================
def _define__shared_seeded_driver():
    global Path, ROOT, __doc__, argparse, copy, importlib, inspect, json, load, math
    global problem_id, problem_root, random, run, solver_path, sys
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Build a pilot model, calibrate physical limits from its witness, then solve and check again."""
    import argparse
    import copy
    import importlib.util
    import inspect
    import json
    import math
    from pathlib import Path
    import random
    import sys

    ROOT=Path(__file__).resolve().parent

    def load(path,name):
        spec=_inline_spec(name,path)
        mod=importlib.util.module_from_spec(spec)
        sys.modules[name]=mod
        spec.loader.exec_module(mod)
        return mod

    def run(pid,sizes,build,calibrate):
        ap=argparse.ArgumentParser(description=f"Generate and solve {pid} synthetic instances.")
        ap.add_argument("--batch",action="store_true")
        ap.add_argument("--level",choices=("small","medium","large"),default="small")
        ap.add_argument("--size",type=int)
        ap.add_argument("--seed",type=int,default=460100+int(pid[1:]))
        ap.add_argument("--time-limit",type=float,default=3600)
        ap.add_argument("--out",type=Path)
        args=ap.parse_args()
        if args.time_limit<=0 or (args.size is not None and args.size<1):
            ap.error("Size and solve seconds must be positive")
        base=problem_root(pid)
        manifest=_source_manifest()
        path=base/manifest["solver"]
        pass
        import gurobipy as gp
        native_model=gp.Model
        core=load(path,"native_"+pid)
        physical=pid in ("P0204","P0110","P0123","P0154","P0158","P0163","P0177")
        aud=load(ROOT/"constraint_validation.py","seeded_auditor")
        import time
        def remaining():
            available=deadline-time.monotonic()
            if available<=0:raise TimeoutError('Total solve limit expired')
            return available
        def solve(data,start=None):
            evidence={}
            if physical:
                result=core.solve(data,time_limit=remaining())
                chk=result.get("complete_model_validation",result.get("validation",{}))
                if not chk.get("passed"):raise ValueError(result.get("status"))
                return result,evidence
            class InspectedModel(native_model):
                def optimize(self,*aa,**kk):
                    self.update()
                    self.Params.OutputFlag=0
                    self.Params.TimeLimit=remaining()
                    self.Params.Threads=1
                    if start is not None:
                        audit=aud.audit_gurobi_model(self,start)
                        if not audit["passed"]:raise ValueError(audit)
                        evidence["reference_validation"]=audit
                        for v in self.getVars():v.Start=start[v.VarName]
                    super().optimize(*aa,**kk)
                    if not self.SolCount:raise ValueError(f"No incumbent for {pid}: {self.Status}")
                    values={v.VarName:v.X for v in self.getVars()}
                    audit=aud.audit_gurobi_model(self,values)
                    if not audit["passed"]:raise ValueError(audit)
                    gap=self.MIPGap if self.IsMIP else 0
                    evidence.update(variables=values,validation=audit,objective=self.ObjVal,
                                    status_code=self.Status,gap=gap if math.isfinite(gap) else None)
            gp.Model=InspectedModel
            try:
                kwargs={"time_limit":remaining()} if "time_limit" in inspect.signature(core.solve).parameters else {}
                result=core.solve(data,**kwargs)
            finally:gp.Model=native_model
            if not evidence or not evidence["validation"]["passed"]:raise ValueError("No audited model")
            if any(isinstance(v,dict) and v.get("passed") is False for v in result.values()):
                raise ValueError("Native verification failed")
            return result,evidence
        tiers=["small"]*3+["medium"]*4+["large"]*3 if args.batch else [args.level]
        for i,level in enumerate(tiers):
            seed=args.seed+i
            n=args.size or sizes[level]
            pilot=build(base,n,random.Random(seed))
            started=time.monotonic();deadline=started+min(3600,args.time_limit)
            result,audit=solve(pilot)
            final=copy.deepcopy(pilot)
            changed=calibrate(final,result,audit.get("variables",{}))
            if physical:
                import time
                if pid=="P0204":proof=core.validate(final,result,time.monotonic()+args.time_limit)
                elif pid=="P0110":proof=core.validate(final,result["solution"])
                elif pid=="P0163":proof=core.validate(final,result)
                elif pid=="P0158":proof=core._check.check_solution(final,result)
                else:proof=core._validation.check_solution(final,result)
                if not proof["passed"]:raise ValueError(proof)
            incumbent,finalaudit=solve(final,audit.get("variables"))
            incumbent["timing"]=dict(total_solve_limit_seconds=min(3600,args.time_limit),elapsed_seconds=time.monotonic()-started)
            if not physical:
                proof=finalaudit.pop("reference_validation")
                incumbent["full_native_audit"]=finalaudit
            witness={"seed":seed,"size":n,"level":level,"calibration":changed,
                     "variables":audit.get("variables",result),"validation_against_final_model":proof}
            out=args.out or problem_root(pid)/"data_instances/generated"
            folder=out/f"I{i+1:03}" if args.batch else out
            folder.mkdir(parents=True,exist_ok=True)
            for nm,obj in (("instance",final),("solution",incumbent),("witness",witness)):
                (folder/f"{nm}.json").write_text(json.dumps(obj,indent=2,ensure_ascii=False,allow_nan=False),"utf8")
            print(pid,folder.name,level,incumbent.get("status"),flush=True)


# ========================================================================
# _shared/source_paths.py: complete in-file implementation
# ========================================================================
def _define__shared_source_paths():
    global Path, ROOT, problem_id, problem_root, solver_path
    from pathlib import Path
    ROOT = _ROOT / "_shared"
    def problem_root(problem):
        return _ROOT
    def problem_id(folder):
        return _PROBLEM_ID
    def solver_path(problem):
        return _ROOT / _source_manifest()["solver"]


# ========================================================================
# solver_code/model_constraints.py: complete in-file implementation
# ========================================================================
def _define_solver_code_model_constraints():
    global __doc__, check_solution, collections, math, add_grid_decisions, timetable_upper, verify_grid_decisions
    __doc__ = """Independent timetable, service-choice, load and finite inventory check for P0123."""
    import math,collections
    def timetable_upper(model):
        stations=model['stations']
        upper=max(base+limits[1]+(stations-1)*(dwell+model['running_time'])+dwell
                  for base,limits,dwell in zip(model['baseline_arrivals'],model['shift_bounds'],model['dwells']))
        latest=max((p['arrival'] for scenario in model['scenarios'] for p in scenario['passengers']),default=1)
        return max(upper,latest+1+(stations-1)*model['running_time'])

    def add_grid_decisions(model,timetable):
        import base64
        import numpy as np
        times=np.arange(1,timetable_upper(model)+1)
        for trip in timetable:
            arrivals=np.asarray(trip['arrival'])[:,None]
            for name,field in [('arrival_prefix_bits',times<arrivals),('arrival_event_bits',times==arrivals)]:
                trip[name]=base64.b64encode(np.packbits(field,axis=1,bitorder='little').tobytes()).decode('ascii')

    def verify_grid_decisions(model,timetable,upper):
        """Verify both original indexed binary fields and the first-difference equality at every minute."""
        import base64
        import numpy as np
        stations=model['stations'];times=np.arange(1,upper+1);width=(upper+7)//8
        error=0
        for trip in timetable:
            arr=np.asarray(trip['arrival'])[:,None]
            expected=times<arr
            keys=('arrival_prefix_bits','arrival_event_bits')
            presence=tuple(key in trip for key in keys)
            if any(presence) and not all(presence):raise ValueError('Supply both packed arrival indicator families')
            if all(presence):
                fields=[]
                for name in keys:
                    raw=base64.b64decode(trip[name],validate=True)
                    if len(raw)!=stations*width:raise ValueError('Incorrect station/minute grid length')
                    bits=np.unpackbits(np.frombuffer(raw,dtype=np.uint8).reshape(stations,width),axis=1,bitorder='little')
                    if bits[:,upper:].any():raise ValueError('Nonzero padding in packed time grid')
                    fields.append(bits[:,:upper])
                prefix,event=fields
            else:
                prefix,event=expected,times==arr
            previous=np.concatenate([np.ones((stations,1),dtype=np.int8),prefix[:,:-1].astype(np.int8)],axis=1)
            delta=previous-prefix
            error+=int(np.count_nonzero(prefix!=expected)+np.count_nonzero(event!=(times==arr))+np.count_nonzero(event!=delta))
        cells=len(timetable)*stations*upper
        return dict(passed=error==0,grid_cells=cells,indexed_binary_decisions=2*cells,
                    original_first_difference_equalities=cells,unequal_entries=error,scope='arrival prefix e and arrival event g per train, station and minute')


    def check_solution(data,result):
        d=data['completed_model'];tt=result['timetable'];solutions=result['scenario_solutions'];S=d['stations'];tol=1e-6;errors=[];count=0
        def check(ok,label):
            nonlocal count
            count+=1
            if not ok:errors.append(label)
        def eq(a,b,label):check(math.isfinite(a) and math.isfinite(b) and abs(a-b)<=tol,label)
        def integer(v):return isinstance(v,(int,float)) and not isinstance(v,bool) and math.isfinite(v) and abs(v-round(v))<=tol
        check(len(tt)==len(d['train_order_ids']) and [t['id'] for t in tt]==d['train_order_ids'],'complete ordered timetable')
        # TeX chooses a finite grid covering every permitted all-stop timetable and
        # every constructed DRT trip. This bound is derived from input parameters,
        # never from the incumbent or objective, and is reported in the certificate.
        upper=max(d['baseline_arrivals'][i]+d['shift_bounds'][i][1]+(S-1)*(d['dwells'][i]+d['running_time'])+d['dwells'][i] for i in range(len(tt)))
        latest_request=max((p['arrival'] for s in d['scenarios'] for p in s['passengers']),default=1)
        upper=max(upper,latest_request+1+(S-1)*d['running_time'])
        for i,t in enumerate(tt):
            check(len(t['arrival'])==S and len(t['departure'])==S,'full station times')
            shift=t['arrival'][0]-d['baseline_arrivals'][i];check(d['shift_bounds'][i][0]-tol<=shift<=d['shift_bounds'][i][1]+tol,'first-station shift')
            for u in range(S):
                a,b=t['arrival'][u],t['departure'][u];check(integer(a) and integer(b) and 1<=a<=b<=upper,'integer grid and nonnegative dwell')
                eq(b-a,d['dwells'][i],'all-stop dwell (y=1)')
                if u:eq(a,t['departure'][u-1]+d['running_time'],'running dynamics')
                if i:check(b-tt[i-1]['departure'][u]>=d['headway']-tol,'headway')
        # e,z,g,h are uniquely reconstructed indicator arrays from these checked
        # integer timestamps: sum e=a-1, sum z=d-1, and first differences g/h.
        scenarios={s['id']:s for s in d['scenarios']};out={s['scenario']:s for s in solutions}
        check(len(scenarios)==len(d['scenarios']) and set(out)==set(scenarios) and len(out)==len(solutions),'all scenario decisions')
        check(all(math.isfinite(s['probability']) and s['probability']>=0 for s in scenarios.values()),'scenario probability domain');eq(sum(s['probability'] for s in scenarios.values()),1.,'scenario probability mass')
        expected=0.
        for sid,sc in scenarios.items():
            r=out[sid];drt=r['drt'];forms=r['formations'];groups={p['id']:p for p in sc['passengers']};assign={a['passenger']:a for a in r['assignments']}
            check(len(groups)==len(sc['passengers']) and len(assign)==len(r['assignments']) and set(assign)==set(groups),'every group assigned exactly once')
            check(len(forms)==len(tt) and all(integer(x) and 1<=x<=d['max_formation'] for x in forms),'FLS one-hot integer formation')
            check(len({(q['origin'],q['destination'],q['departure']) for q in drt})==len(drt),'DRT eta binary: unique origin/destination/departure')
            for q in drt:
                check(isinstance(q['origin'],int) and isinstance(q['destination'],int) and 0<=q['origin']<q['destination']<S,'DRT node domain')
                check(integer(q['departure']) and q['departure']>=1 and q['departure']+q['duration']<=upper,'DRT finite time grid')
                eq(q['duration'],(q['destination']-q['origin'])*d['running_time'],'DRT correct forward duration')
                check(integer(q['formation']) and 1<=q['formation']<=d['max_formation'],'DRT formation one-hot domain')
            loads=[[0]*(S-1) for _ in tt];drloads=[0]*len(drt);pa=0.
            for pid,p in groups.items():
                a=assign[pid];u,v,at,n=p['origin'],p['destination'],p['arrival'],p['size'];opts=[]
                for i,t in enumerate(tt):
                    if t['departure'][u]>=at:opts.append((t['departure'][u],'FLS',i,t['arrival'][v]-t['departure'][u]))
                for i,q in enumerate(drt):
                    if q['origin']==u and q['destination']==v and q['departure']>=at:opts.append((q['departure'],'DRT',i,q['duration']))
                check(bool(opts),'available service')
                if not opts:continue
                earliest=min(o[0] for o in opts);choices=[o for o in opts if o[0]==earliest];check(len(choices)==1,'strict unique earliest service')
                dep,mode,idx,ride=choices[0];check((a['mode'],a['service'])==(mode,idx),'earliest service assignment');eq(a['wait'],dep-at,'waiting equality');eq(a['ride'],ride,'ride equality')
                if mode=='FLS':
                    for u0 in range(u,v):loads[idx][u0]+=n
                else:drloads[idx]+=n
                pa+=d['value_time']*(d['wait_weight']*(dep-at)+d['ride_weight']*ride)*n
            events=collections.defaultdict(lambda:collections.Counter());op=0.
            for i,t in enumerate(tt):
                check(r['loads'][i]==loads[i],'FLS onboard conservation');check(all(x<=d['capacity']*forms[i]+tol for x in loads[i]),'FLS capacity')
                op+=(.55+.35*forms[i])*d['running_time']*(S-1)
                for u in range(1,S-1):events[u][t['arrival'][u]]+=forms[i];events[u][t['departure'][u]]-=forms[i]
            for i,q in enumerate(drt):
                eq(q['passengers'],drloads[i],'DRT passenger conservation');check(drloads[i]<=d['capacity']*q['formation']+tol,'DRT capacity');op+=(.55+.35*q['formation'])*q['duration'];events[q['origin']][q['departure']]-=q['formation'];events[q['destination']][q['departure']+q['duration']]+=q['formation']
            inv={r['station']:r['events'] for r in r['inventory']};check(set(inv)==set(range(1,S-1)),'all intermediate inventories')
            for u in range(1,S-1):
                cur=d['initial_units'][u];check(0<=cur<=d['depot_capacity'][u],'initial inventory bounds');rows=[]
                for t,change in sorted(events[u].items()):
                    cur+=change;check(0<=cur<=d['depot_capacity'][u],'inventory balance/capacity at every net event');rows.append([t,cur])
                check(inv[u]==rows,'reported inventory follows exact arrivals/departures')
            obj=d['zeta_pa']*pa+d['zeta_op']*op;eq(r['passenger_cost'],pa,'passenger objective');eq(r['operator_cost'],op,'operator objective');eq(r['objective'],obj,'scenario objective');expected+=sc['probability']*obj
        eq(result['objective'],expected,'expected objective')
        grid=None
        if d.get('indexed_arrivals'):
            grid=verify_grid_decisions(d,tt,upper)
            check(grid['passed'],'arrival prefix and event decisions satisfy every minute-indexed equality')
        return {'passed':not errors,'errors':errors[:50],'checked':count,'arrival_indicator_validation':grid,'derived_finite_grid_upper':upper,'objective_recomputed':expected,'scope':'all timetable/grid indicator completion, integer formation/binary service choice, unique earliest service, passenger/load conservation, every intermediate inventory event, full expected objective'}


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global _ValidationPath, __doc__, _active_deadline, _check_deadline, _solve_core, _validation, _validation_import, _validation_spec, _wallclock, construct_timetable
    global copy, defaultdict, evaluate, math, solve
    import time as _wallclock
    _active_deadline = float("inf")
    def _check_deadline():
        if _wallclock.monotonic() >= _active_deadline:
            raise TimeoutError("Instance solve budget exhausted")

    __doc__ = """Source-faithful feasible-plan search, with explicit certificates, not a global proof."""
    import math, copy

    # Every coded constraint is checked; the accompanying review maps the complete TeX.
    from pathlib import Path as _ValidationPath
    import importlib.util as _validation_import
    _validation_spec=_inline_spec(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
    _validation=_validation_import.module_from_spec(_validation_spec)
    _validation_spec.loader.exec_module(_validation)

    from collections import defaultdict

    def evaluate(d, timetable, groups, drt, _choices=None):
        _check_deadline()
        I = len(timetable)
        S = d['stations']
        loads = [[0] * (S - 1) for _ in range(I)]
        assign = []
        dc = defaultdict(int)
        pa = 0
        for p in groups:
            _check_deadline()
            u, v, at, n = (p['origin'], p['destination'], p['arrival'], p['size'])
            if _choices is None:
                options = []
                for i, tr in enumerate(timetable):
                    _check_deadline()
                    if tr['departure'][u] >= at:
                        options.append((tr['departure'][u], 0, i, tr['arrival'][v] - tr['departure'][u]))
                for j, q in enumerate(drt):
                    _check_deadline()
                    if q['origin'] == u and q['destination'] == v and (q['departure'] >= at):
                        options.append((q['departure'], 1, j, q['duration']))
            else:
                options = _choices(u, v, at)
            if not options:
                return None
            dep, mode, j, ride = min(options)
            wait = dep - at
            if sum((1 for o in options if o[0] == dep)) > 1:
                return None
            if mode == 0:
                for z in range(u, v):
                    _check_deadline()
                    loads[j][z] += n
            else:
                dc[j] += n
            pa += d['value_time'] * (d['wait_weight'] * wait + d['ride_weight'] * ride) * n
            assign.append(dict(passenger=p['id'], mode='FLS' if mode == 0 else 'DRT', service=j, wait=wait, ride=ride))
        forms = [max(1, math.ceil(max(row, default=0) / d['capacity'])) for row in loads]
        if max(forms) > d['max_formation']:
            return None
        ev = defaultdict(lambda: defaultdict(int))
        op = 0
        for i, tr in enumerate(timetable):
            _check_deadline()
            f = forms[i]
            op += (0.55 + 0.35 * f) * d['running_time'] * (S - 1)
            for u in range(1, S - 1):
                _check_deadline()
                ev[u][tr['arrival'][u]] += f
                ev[u][tr['departure'][u]] -= f
        units = []
        for j, q in enumerate(drt):
            _check_deadline()
            f = max(1, math.ceil(dc[j] / d['capacity']))
            units.append(f)
            if f > d['max_formation']:
                return None
            op += (0.55 + 0.35 * f) * q['duration']
            ev[q['origin']][q['departure']] -= f
            ev[q['destination']][q['departure'] + q['duration']] += f
        inventory = []
        for u in range(1, S - 1):
            _check_deadline()
            cur = d['initial_units'][u]
            vals = []
            for t, change in sorted(ev[u].items()):
                _check_deadline()
                cur += change
                vals.append([t, cur])
                if cur < 0 or cur > d['depot_capacity'][u]:
                    return None
            inventory.append(dict(station=u, events=vals))
        return dict(objective=d['zeta_pa'] * pa + d['zeta_op'] * op, passenger_cost=pa, operator_cost=op, assignments=assign, formations=forms, loads=loads, drt=[dict(q, formation=units[j], passengers=dc[j]) for j, q in enumerate(drt)], inventory=inventory)

    def construct_timetable(d):
        """Construct an all-stop candidate from timetable parameters only."""
        _check_deadline()
        S = d['stations']
        bases = d['baseline_arrivals']
        ids = d['train_order_ids']
        dwells = d['dwells']
        shifts = d['shift_bounds']
        run = d['running_time']
        headway = d['headway']
        if not isinstance(S, int) or isinstance(S, bool) or S < 2:
            raise ValueError('stations must be an integer of at least 2')
        if not bases or not (len(bases) == len(ids) == len(dwells) == len(shifts)):
            raise ValueError('Train parameter arrays must have the same nonzero length')
        def integer(value):
            return isinstance(value, int) and not isinstance(value, bool)
        if not integer(run) or run <= 0 or not integer(headway) or headway < 0:
            raise ValueError('Running time and headway must be valid integer minutes')
        timetable = []
        for i, base in enumerate(bases):
            _check_deadline()
            dwell = dwells[i]
            bounds = shifts[i]
            if (not integer(base) or not integer(dwell) or dwell < 0
                    or len(bounds) != 2 or not all(integer(v) for v in bounds)
                    or bounds[0] > bounds[1]):
                raise ValueError('Invalid baseline, dwell, or shift bounds for train ' + str(ids[i]))
            departure_offsets = [u * (dwell + run) + dwell for u in range(S)]
            first_arrival = max(1, base + bounds[0])
            if timetable:
                # Different train dwell times can make a downstream headway bind.
                first_arrival = max(first_arrival, max(
                    previous + headway - departure_offsets[u]
                    for u, previous in enumerate(timetable[-1]['departure'])))
            if first_arrival > base + bounds[1]:
                raise ValueError('No all-stop candidate fits the shift bounds for train ' + str(ids[i]))
            timetable.append(dict(
                id=ids[i],
                arrival=[first_arrival + u * (dwell + run) for u in range(S)],
                departure=[first_arrival + offset for offset in departure_offsets]))
        return timetable

    def solve(data, time_limit=3600):
        _check_deadline()
        d = data['completed_model']
        tt = construct_timetable(d)
        solutions = []
        expected = 0
        for s in d['scenarios']:
            _check_deadline()
            current = []
            best = evaluate(d, tt, s['passengers'], current)
            if best is None:
                raise ValueError('Baseline certificate failed; no silent demand reduction')
            for p in sorted(s['passengers'], key=lambda z: z['arrival']):
                _check_deadline()
                dep = p['arrival'] + 1
                candidate = dict(origin=p['origin'], destination=p['destination'], departure=dep, duration=(p['destination'] - p['origin']) * d['running_time'])
                if any((all((q[k] == candidate[k] for k in ['origin', 'destination', 'departure'])) for q in current)):
                    continue
                alt = evaluate(d, tt, s['passengers'], current + [candidate])
                if alt and alt['objective'] < best['objective'] - 1e-08:
                    current.append(candidate)
                    best = alt
            check = evaluate(d, tt, s['passengers'], current)
            errors = []
            for i, tr in enumerate(tt):
                _check_deadline()
                if not d['shift_bounds'][i][0] <= tr['arrival'][0] - d['baseline_arrivals'][i] <= d['shift_bounds'][i][1]:
                    errors.append('shift')
                for u in range(d['stations']):
                    _check_deadline()
                    if tr['departure'][u] - tr['arrival'][u] != d['dwells'][i]:
                        errors.append('dwell')
                    if u and tr['arrival'][u] != tr['departure'][u - 1] + d['running_time']:
                        errors.append('run')
                    if i and tr['departure'][u] - tt[i - 1]['departure'][u] < d['headway']:
                        errors.append('headway')
            if check is None or abs(check['objective'] - best['objective']) > 1e-06:
                errors.append('full_plan')
            best['validation'] = {'passed': not errors, 'errors': errors, 'all_passenger_groups_covered': len(best['assignments']) == len(s['passengers']), 'scope': 'timetable dynamics and headways; first available service and waiting/ride times; all passenger loads; finite integer formations; intermediate-depot event balances and capacities; weighted objective'}
            best['scenario'] = s['id']
            solutions.append(best)
            expected += s['probability'] * best['objective']
        return {'status': 'feasible_not_proven_optimal', 'objective': expected, 'bound': None, 'gap': None, 'timetable': tt, 'scenario_solutions': solutions, 'validation': {'passed': all((x['validation']['passed'] for x in solutions))}, 'algorithm': 'complete all-stop timetable feasible-plan search with improving DRT insertions; no global optimality claim'}

    _solve_core = solve
    def solve(data, time_limit=3600):
        """Run this instance with a real, per-instance wall-clock deadline."""
        global _active_deadline
        started = _wallclock.monotonic()
        _active_deadline = started + min(3600,time_limit)
        try:
            answer = _solve_core(data, time_limit=time_limit)
            if data['completed_model'].get('indexed_arrivals') and 'timetable' in answer:
                _validation.add_grid_decisions(data['completed_model'],answer['timetable'])
            if answer.get('timetable'):
                answer['validation']=_validation.check_solution(data,answer)
                if not answer['validation']['passed']:answer['status']='validation_failed'
        except TimeoutError:
            answer = {"status": "time_limit_without_completed_certificate",
                      "objective": None, "reported_optimal": False,
                      "validation": {"passed": False, "reason": "No complete certificate returned"}}
        finally:
            _active_deadline = float("inf")
        answer["configured_time_limit_seconds"] = min(3600,time_limit)
        answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
        return answer



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/001_04_sample_instance.json': (
        'c-qZa?T+Fg6#YNRyhGF9#t7Q#>^tleObkKG=uO(vP#ky1`0m>ek<t;?n$~Im6fSV@={?+2!s+$J^L!~Nq`CjgdoR15cdB2-2t<W-Ho5k50*AtawFS7O1W-Ax'
        'ww)(8ouK=i1WqUTJ|{>)DPQYqhM!9+fxEua4d0E+IXeH2CZmETOfpg8xlH$eSI~>+;>Q1C#TW6cG*3-qMoYxgKpFQ`5>ck_YEW@&O#YT9SzH8+NWvo)H=;HY'
        'vrwxyG-olSj8Gxqlg5p#c?~ARYYScSvsNCeEk(G9m>>`t>-Bcho^We<bY!s^RTGV^tMWa3NV4IF)Qos-G=qC;uW1Lp&TL^5hctzBM<gW7Ad1oGNdJ~}Dbto_'
        'bPKYy;VbP4{X;&uNGh_55tVx%QjkDnawy)$SI;NTRy*S?<B~K&Yrgd&TeHo>mZekxH{hIflG?IT7KGp%x`DWkJ)7dd7^Qj6(p_CHjm#TfZ+ot+T)+;}TO$$6'
        'C8R2;s6Bky|Ax>g0fH~4i@Sc#lmB8vR&2<P4coB=Jz>LEY}k!$-W^-m5!?JxP94}n3$~ymw#5LPB4h!FJAw-aAQip!#A-M|rCKxBwH%g@((20GvL|q>0cgdx'
        'VqF^GbZ4!a8t^xnM=qKF5tVmU-H27*_6J&xK;_Y08)rb3$K6#v9D~Zwd)jbAs63uoz%9nC@~da5JbuFeaS)YX450FOe24i5q%?Sz%sc2=^n`5?nYR_)+X!@i'
        '`O~NQM-mr~S?5>J()nj(ZjjUbs;7DwMCb22_}tR@)_qRl@4(c}RYT7GBLzv040e0jfa(i~m^LHl&82b2SzTDZzMTI7A{I@J'
    ),
    'instances/I002/002_large_1.json': (
        'c-qyS-EQMH5QXmx^c@0U2Z8uc^&R>IMPMkgHW856hV3-%F81AP$8jVl7S|e_L#uleNAc2Ql5;qu=F|N6{kN;D$!1kG^Y!G9tG{-?US0jz|JeSenQgBY*B`&H'
        'r_Iauif*qoi%m6c)b4HjYd^0~Hln^XVoo(uCL7V`S)y#R6?0xIIwV`M=Y1iY?iP1mE5;>T@n^Q;ldXjFT5;)C;(5LMi&o0>YzaC&>CT+Gs`$m^{W^Qq$#&GC'
        'o!yVyx3^5zn`+Z6QvQ|x?6gOuXL@=Dr)Oq*#-(S{*IrmwtLnMl)T>=TyuW?&=f3ZY!!S+0*W0dKEO(c0jxR2&T~FN{{AKc3ZKkV^15F+e-*<1*<bLtIeA<5C'
        'Z2G*I)lZ#I?F`6avQF-*b^X-L>uI%GHGfx6ozc4LjCE&1sn&IMJLgU7il+4^+qU4ssh7cYKBDt+>V5QY4|cvu^>neC)vIYUJF>E4T5DNrP5ZGQuUcDMF>7sV'
        'zf^hh`+qiV_F6w3_uHvY*Gb#buhQ*(wrBm=eA`U#7BBPTe)@RP?Xs)Gd~X{7yz|gU&_>UHXE^(vp7G`VMZbLe>7VAs>SaD}<`2_N^IRVZNL|fdtA9I7&E&pX'
        'R`<<jcTIoD(R20B^xI<f{3aru#dp%on@v+aO<%S@k7k^?hP?XhZ}oDqnRZNU^{S&LfR~^B>b{;=t7dWZ6@RoH|2b&fiT`SGSKT#FdpnC8?T-Fht=IMZVZStV'
        'M)RoE(=ESUU96giW`61~vwFR0=7)i@pa1->^+&7uVU=&b*X=U5|M&Cym$s>1+mzV0*khX=Xq)b}O{Z-O{kFLt+uT6gOs{Q5+;6_eHa*Zb+iROm+vXDUtprUt'
        '*K3?h8|V9t(;76YzSlS}o^clB4MD0RCNZi7XjCIXMwA8_S4wpxHRT-0Sye$$5@UL-GefOY1TC=zs_(Q^Oj7>pP)n;}s7XLsXQg_Quuc~su~SYeC@Jd<$~rGq'
        'l!O+WzK|{qwJs18#VXJetD;m<QeIJ_tSbqM;w;E#bwN-RZ$WE?R)l?y4xqI{YpJ57d=?d=Xd_jW)H-WWeP;=Z;tJHfbA%Yh!A8~-HauRVMm8`MC4kgeN2#KC'
        'fzJ-^yHctsF2g!&3c~4$^&p=$N~$O>!#Zm;K~Vx~uWbw=MhU2O)>wj~1k_4q93e)ru#xqIV-y=v)&;4eq@n=ST45sNL>8tfC1KYSQ2SY15Mq>w@(Qa6iV{oI'
        'VY?>8C>C{SYz-ksai|!@TEaPsD?#Td)=3p56}h8sj#)2Nl!SEwb@pikAx4R)Q*9dwic)IS$d*z?(HZu$t{}uHy*tLCediS69Hlo37^-(pOBE#u*4d$6;S3>0'
        'i4LU3&Jq-*M6I*V5fnugu%Y!*Nl^*6K*_NSQb|b&UVsg4By4+nm$Jc<QZgh3wPo}LAxJ4vn=-EmlA;RK(0a|#6ot|hZwQ(aQ2ANj5^nc|5~L~K5yF&+3f{dZ'
        '9HrpAHV_VHOVkZy9~qj`>$HQ-D=C`dL1P;VLQ;w<G$;lQiXbXw1POA`1W{3iM|GYd9H*!PwO|BG*!?JlI*ba8yjj(ob2K<Pm618CENbH&0!3F)XUHKEbVaFv'
        '5|)x7EE<&s8Vka`WMxpPj8PHxK+2%<kE3P?i$x__L_-ml^IW6-<@WHhHTerbq*4IUMfjn_{6-yCE5gx@MkR(3WDC`A41TCLzd7Urh`b<?(~JNhLfw8~L_r$1'
        'xgy9&U&qB<{7_QmLB>(|p*~+Nv++Ygzz^9`@IwmKcUk!%GX{PLmTx8Jhf;eM)LDp}ACfSCE*n3T@>zdzekkR$sGv^H4>>`O<T&^t)IIdP{7@J*KjcQi4|$Yz'
        'hH#VGqV8nM`5~VnubIOS8Bp-a;fE|Jg5vN)5!H8*5Tn4@dO1Jj1uR0DjUO@sdOc+0hpfP7?HKqW4;xv-P!v@3N#Tbg>L`H255br}&rp;SHSYo=+aGmwC+CM!'
        'UV)0-<@}Hr@Iz)4{E$LfN8yJe$SdUhkQPMlW)%DoDj!GA4@uV9n2jHD0#YK5njb2&@k3sabnQpM55e@VBoK+Pb7Kxa<Un2_=ZAveX&pWrKjZ{aK+MJuxl!{&'
        'DMdl;XG#1J>M5~ue#qp&>L~mWjL?aMASIykO6B}eif;0w=7&%rl$;;(5~nre=7(%Hekk=w422q7OE^l2sH6`LKLqm&PY6>=eQ|zBgzDN+07M1q5RU{9xr+lt'
        'D#Ph9haW;c{9MitrIs^=TFyB9P%ofkvhhPs;<x$up*(mKg&#7g1D`;7_&)6E`+@TK{a&iG%*GF;dQYRWKqDiAR%z71g`6Ksx`sw&ZZmRd6)atl#1BORKcvT3'
        'fXELoK$Hz2vcpTRwAIbdP0?XQM5tKTFk}n0f2PpXut)kZ9wjyA5=5w5njDP!(hQLil)V}(B@BjIqaG&7frwx=>KGAFZ-g;;WEF#;#xYJ5iYQ*Z3Xu|&gY%=H'
        'h)|hBa*9Y&IqXm<`h4>!7!hhm&nZLXFOCs;0Y)@DET(WosB=sXM+74#Gy!!s{^E6rQWaNFHy<c<h+y^p<Q$QN{qv*di2NuxBGls=<s6X`_-xF^5$Oy*E9Z#3'
        'pmvze#u0fzbX<;tBSPi-Q8=QYQGG|@hze8)B?pOA4*1U#f|Op6C}snRQc!}wcp;*YAy<+E5^2<?QBD#C0ZBCON<=XmNfZQ?h=vcXA!y3~v=mX94JEP}Fnc*l'
        'l*({M>2cmtM1uo?yev_^T11l5<H4FDhlz|JKps4{a+=5sQk?VAL{?Dcv>XLZ1nWBnO;n=tOi45m46^eCQSqpaqnsv^97V-!G?AoKXUs+u1p${ZSdZm6Q3^~z'
        '1uB`#5&3cBL~#^25$djw94AVxW-uhiF+>G+yHU;)1px&(+`K@^{D)O@;s8ak5^;Ge5)IyBP>7=bl0-fmQsgA&4R#JWRAeMrj2j13gqwYoJlX;kjdH3IY1qoa'
        '!HP8M;7pDc>D26l0fCWlV_7NG$|1*!l7owS?gI%c3KuU+l&qQrQ$A8%B3QC{UarXgk}KN3xPAZslWl`9^>oub*T?wK<h5!x)7QFrc-(XxWwL5!b$j_RHzwcf'
        'O*LIsM<tB*7Z=Oj`)=Nbb^GBz{{ut1OFj'
    ),
    'instances/I003/003_large_2.json': (
        'c-rlq-EJE>5{2&<*mp2=9R$t);=IE?!5|QnSd%nhONOjWW)tMy*S~4mQ8Vh}Q{@IWxv|{pP-Qmjuvlb$`u6XCot-WAyH&rrUi@+P=k2d&XW#CB+`QAD-(2n9'
        '{P_KP*?+#d;)g5!cE4Ko?)J9(Yv11-ZN#0{h-<gvDXoN`S_#Km@v+%T{HYaptd-!Kt)$az38~piKFyZY{)@_Kw#4>dB&XRT?PpX^Yo)YpaouUn<X;S4cVaWS'
        '-Hbo28RvgtPB_sGTzP2c_Q$)sTNc;*)xO`h+`awTZU1chUE819e$pQQ?Qz{6ukCU8a}QpvcB{+ve!aWx!-v}!|G67&H~$`*S$tjJJcjMn?d7*mFJ7%~d-?67'
        '=Py33_RHOY6f8bH_SL;jix1n&tBactJYQaJ&({|RpL*~xe+>1-`_=XOqTj5StKF{udv$T}sLu`toICo`4}uhiVHO5~iNn=2+?$6M@*pE+xK|E8ZIB4(9|qLB'
        'N9*q<qvdvYzTPeS^Cz|s&U|3+VB=uoVBuiOVBgS6cdQ2n<vB1j99aC!;PWr*i>H0;-?UzZBY#C`zI*Dc;WM6h>h-7oul@4<_VeaxkN$XZ*tutq&NehaxKk9`'
        'eALMkZgr=BzKf?DFu_)Tx&ig{Tl49+I)x|ThFhNvx!vc@rr&&A?)%I26LDLw&cCewdk|bKKCG@*ANu|6HUC4!E?567|Jv>@?*#53#98#4e&4SymY;8aJ{ip6'
        'joPc{F2BCo?w1E<|9MO()LuS!?hotDYS(X{bjG*g89k5UZ>O-`_WkO8e{pYp_x3>b?<TnG>-Fa2{RDUL;GeX5yyd&A+g<;$-yD1Ae0{y|H;<1rK7adR!g><V'
        'JjOZw*Yywv-2eOj=9jj)QQI7BTOF}2PqfXC+U8-~%7|@YqHST+w$QdMkJ}bW{T4@Ui*4J=xNT{~wldMSG-_LF+g8VII|!Fv)^T~%xD0n(A=y?&Z7Xocg|Uu{'
        '6OEHm;{-M?R+7Y3RDMHa$aN#e`KkKbp#t1;h(J;~=THewjj1b<T*7%&gr(sVp5zlQpfcR@*i6!47f~T@^j+*&QAt9TxY2hhu%2vI(Bc$XeODC3I7gP=397~|'
        'y-TboTTwM`L;&8AeAaiU8n>(y(v$TLRpZ875m<AD_X<IA3@qycs>THfpe8@rs1O&YO!8TuP&IDMWSRD4vw|8IN17{qLDd-1yQ$Hq7lq`6FD$R93h9YZNOMK#'
        'P&IB@S4ln_oQ4|HaywojNs$w2+=YOuaYOG4OYcHdP~%bSCVNHFP-7vfamc6|`-WF|*0?JQnTq6C<4#aDZl$0ytM95px|p^miyf-Q35Zdq&K1!q#Kt9)d^UOw'
        'HD)D^V^C0IVdbD=R8Zp@S>rA#<c(8Dicw-l)wpFHYv(Q&h1fW=V&f<Zd1G1x6|06Cvu3i?DX6hTl2;_Bkg2Gwc{X{4ys_&dYil+r$g%5K8N3t~autcS=bjR('
        '#|^K|tk^weh0Jkg%@(OBWR7VuR1yU}7MfR71wE!IUhWk3@m$ARG-jtF$Sl9eUPF+1r)7ddfLvHx$T=zm$c43OkrOJ&t%X@&^<7p7kZZ>pcLf#X3`pK&>qJA4'
        'S!bbgRS1yBW4x*JMd>sI*|9bTiqjBe&pMY<yu#TET6Vhxh5WIwPP&zd3UWhKq>`3qC20sUD<@F0!bvyRc~<8Y1x0pUVflq<NU~$4qe@kgWY*af=~N_{HKB=9'
        'NLmOhk`j+fa%00$3hPjLP}tI|EWeP5N^%9_yvf!jRFVaW^QO+Wk~PXe94jv%MMaWX^R0-&uHJYUI=T0%iX^jKqr&BQ0_<Q+6}{>dB)PJxRjOA=TU6F$TZ2L#'
        'c{~oCY+h8zTeyyu&Z{b=d5*QXty$rq1uqV*MMaZYg$-4sLeB-q>OHtd&jIIDCRf3AokA|T(u(vtr=iL$T{$A46j@HJdZ{ib97cAoqxE0Z$X|>`qtorvDApSf'
        'M<-W0b{ge+&hz}EsAzMf^`9t+vvV|pMOPKn**TiNxK2Ty$NgiveNLfN#EsTbPp?7u8gX-=`L7Eq`pnupa89Fq&qZ1lztbq-8y|nu`%j~U&t=~8EgFCe?`Y3g'
        '6pqG?=YuBKe7mXuxp0AXRK)pCp?Jha8t1}04Sl9n205=$&gT*>e)bv#eU3+L@KGavF1+!lQPk&7JU=@8^6v5FVDnFmIoD#$y$WKk%os73rsK$x6=JRx8nNo5'
        'RMOe3Wnom<U}R;)G&0#^wpA;}Tm^_)!3r|hc&MJ$b1INIR+OOunX9x6i3Veiw|-VQc{jRx5i`ad;;+?=F;@TvNj785Wq|Tw$Cwj<xfEu>m=o5xQ(?@pXrwq}'
        '&I5sym@(#BddJGP;*7Z#bBUGf@*1h?z+xNYj5z`LEoIh>xoF0iYv~=U@B?SeAxzCQ3&vc>8h3Ddy2TJ??XIgZ=0^7(vKeEp0`XlnW6U9Xm&_P*8PGd1W6WiM'
        'W)RF6a|NIoh#6z9rFW6#6&mU2QC@(UG3Hu|(y{ukD4c$dELtkgm=go$63&=IVw7UWn9Bw$Mw~I14Jf@Tj5+ZnpT!w-)qszp!<b{KG0vFF0AntiG3KJdnha;m'
        'wYcB;)fscqLhq_Vrh-<Bk2B_4io#N3oH2(Keg-qf98wDq=75;v^<7lR8z&l`FDa;TX6=9Cgt-I|=873%PG(J*%RmH`W=)t2^B~Nz4yPFt=HfgEbF2g-PMC85'
        'Mp(=Ua|QUC2$=<8j#cK46XqJzMP+T3;e@$jVVx+1$D=SPF(b@Xq{=<cgD}TB(4$0{W1WV=33CY`%oQ`jTn1LP@i$=(7L{N|n1je3)r>GFh~@<|!dz4HSRp)4'
        'n1je3ao&WvU`Cj8K(efw5#};Lm@8(4xd_C0!Hh5`K(b8cO_)n&ggHT=9%4qAgBIRt-h{a{55gRabc_?`DzNlUW`wzD0C&d;a~asLjq@PPvA!_Zm@p^vCd`Fd'
        '5av8<%1|QA<#`k4SW7gVFqeQpG}#g6yaDU@1%$b15Q@HlFlX}3WiKGiRU{aVc7!=WqEVSSVXn@EFjr~z=@904{virT=5fMYo(Ex$Hub)MFxMow1)6<MA(L^0'
        'O9NM+YZUH{6QGJ6VXo!BkyhueLzp8H1U1U{#``bMgD{um^$BwcNr5Lj!dx+#e{sTGOP?bxeo-RK35~&_LzwfgPnZ*gFjwseb4`LJE&fv?%+UzaN`$%7_U@+<'
        '=6s7V=U)Xe*Me%W6hcA&S<$5mVvZDf1O?q^sj3EGZZsL|IxECntLGxiI+aW|Yq_eC#}2H$JC!W<m`gZkMVV_IzoTX86png~9x|HTbvS0OrNi~rF>@KfE+sR}'
        'Tw~lt);GQDVCHCF-;xw^BPp<E3LVZ|V7Y|~XO2eh7LBw>dUeiR0624E#+j=If@jN_o9whWXs!U@rO8t*PMSl=OViDZ3ej<5)x6oF=JG61bF4G~j+%=G{AwIE'
        'Cjd&=4mH<WmQ|MI;jFm`XiA*}Yc8>h%4}J4$&588fZ*A&=33+c8bweeF<s=<S#uc(Q)JexxoF0kYeesvwdBTGa|j7f%vf{DfL@8S<^%|#CP&9OYz~o>WCoiP'
        '1GuIRY>u`ofYat$JU1HUFe~Jb6K&uX4Lzn&4q@6{vEWx$4ZcxeDV`2)jx}B2xH&;I#m#{?cjQ1iyicn^oI7&h8-;7BAm>;a3miG;0py&RA?E^soSW_$MPW;?'
        'uquvl=3Fa~VnKv(=9~cKP-4cMD+rB5=FOa&emF%3I>*Xd;Ly3&0*JO@i&N(WVB$?yJsdk1fZoey*f{~JK&L<3qL8?#tVAu&oy!0sDw=WU3Zi;45AGc6u%!}r'
        'js^VC;m)yQDV#f30NzJ7<IV}dof9+eoCWU#=gt*`_c3|Gz`=7Szz-ZeR}kPwG6T<51o)BW0iI*6(R9Fbv;+D$c`gDA++;?cs{nZ}nvv%Ufcwa1<hhK{KB^gc'
        't{LgEHkNVn9K`yF^B~XB&NdpO=du}kE+Shk-K^PjV#b~mAQsK@X3tHpO^Pb9GHa2B!{-EvMe}d?+za4ydEW53YzCi0He06G0O9mG0iw}rN1w~Ucba88`dqSz'
        'M_)jnO9*{#dS#{(elFACj2b0;zwvV~Rp-dlKe&)DAbSVNjz8y-Z-trOfjEFJBLKQO698T1b)X7?&J(NWRS<Ne*oHa}1YP1yayksUM5`9oVbJjyQ8<Gx7`d<t'
        'gl=>VlI$RKO~_@XLBKi<jgEx|QF9t$bn-NUh}Tf)%*s3eze4C}loKTg-DxxMF$mrLi+2zIe{s{`=k;>mU#_3B<`!R8{eJmn-GBVFKhT=Ru0LN7mmi1O;_G_9'
        'T3)U0+DK0>Zm(|ddwVC$Hy{4}e;(*U7X'
    ),
    'instances/I004/004_large_3.json': (
        'c-rlq>u%f16@~v7=sOtt9R!^FOy8kTa1aPetdkJ1EkjnCHbLIKzC@;+h!b&ntr2_B{4q^4)Ye=UH}~xQ&9}e*?c!pw+phYXyTv~){&@KH;^N!WkNdy$m-lD8'
        'H_yM{E&I>+XUuS>-|SY)-aK6Pbng3`qc<_9-6T|RVt=`bJ$4h5t9NmynPTd;_|xv<>&+5Q`$n#AOZ??7?&w|WwxrW+@wR%Gd|JCiU%g8??Hi@KEv7s1HoqCW'
        '=Cs?CQooHo?KY;Xk6+_XG{@9$bK(g8UE_okr<2{^=i$e@$4eG>yVb7W)U>Dm*>$z3t3Z8r*Jo{gHr8iZefHF6#jh=RyV|a<*Sq!hp$&grzWC?kD7ydm<2H-0'
        '>-%ol+&-Ls`|{-N>Y<h2?mKbuX|-E!4}@v)Y2Q{)HZ4AEu5YjIKk#ySy}4Xp9enCRXFgB7#rxIW`l`QKFIU@b|F6~6L04ZK43t5^%)#NH0&cj}4Hx*~tRJR8'
        '97bd^M-PW<%P=QR*Bu-WA8qW9VfJqSogSZ;%gy$3y<PT~FTT;iEe3<1kL;1}I~Y66$3cnnfl0&RaOHuS!^a%x)q&>hpJ&fs<MPY;YOFtw9ogzPGSzdgdai!-'
        'bMxPQ>i^s=-)}zOylngDgTrpP*iY8s2LJO{8h7%g`?1Tt)Yy|RO($Qu_fAeRwJ6#uE4nH^U;5K1-hRHh>2E$Rcm4JHh2E}LmtR)@Ie4fqKCEt6ANt+HIr}WE'
        '*Q<Xo|J-b^A2s*D2VC?w{jOhKEkED?d@(=V8`;s%%Cf%Q?3M>+|8Y#EWQRZN#fSCHYTIvKG{(1~kA8m3d3dUBH}6;P`>QAGySFyH`0MKKZhiCd>6v@b@h|Rr'
        '{LYVOH{1SWe{<|Fm+QM-f3xq>^z)y8JVRf&SbNv2|GFN0kEeg%-~84#GisZu+vdh?izM6ZsBN}xTdcI3BN^vLjdOM5e8sr2mU9!0^P|RjxaF)RwOklAF4T=H'
        'm6l@}7e|eY@LV11RX@?TG-_L_+m<W6nn#RF6OGHG#$~)$$BeTRjVq`En{ne<LSi~pg6+6*g(M`#pc))1-5N*}!dO&<D}&B@R>wM2g)7#%jx;5V7s#*+EbD?m'
        'hdr(BqCkm#V$Inkkm5j_6<MIgqh4K@YF$Ca7;)>S>YeRSHO>wEI%`lhuFP5INVCFPg&Jp8+c|+6kLumjSz$e@#+7jwSZZtos>U_FORS!a0yU0?r6>tiV+XkH'
        'Q{O3U7DOj3O^u7dH+G&hD_n=Fam6~%3OhL?h)|4rP*ca9v#1&;K<_5Eol~fBVvRd5@QtG*%~=-|YRn3Fx+qX%%krRHLe)3}{@vuZ%cvUH-WX}t6;zFDdKXE0'
        '=Q~u51K^`f^*+53_{OPYwVf42DpFxt=LEiSW<ANg7pQS&y;t~vs<8#$7$^5^MAf*WD8aDWE(szPf!20e5UGf?aaT|^u6a<b=wj#;YRp=%2nJQ-nxZ(;xC>UG'
        '#)ah@2PaVDLhD(NsxhK>Q+<>W6nPXh>!QFnj+xc7Nub7w<++C}h#QaU-Q=Dvs2W$E6`7TW5<5YpqOjCB8bPF@ux3THiiC<Tu*`F)90$OKnw-Vs1)+-3Fway6'
        'F9uYOD-VmrTA+<lkW`Ua%PBDloa5|CavZZjj*DT<*&>i*(^=BANS(ktJ}l&T-N;KuA;^X`ZIeX>IRif4)MssS0{?h4hBrB}(hD+;6Dv0$1wpDY&Bseou##73'
        'DYFR`<XR4S$MREB7KAHI$6Aj{MWM)s^}xuTLXj=2bF&ddEK*?QYg>ULXI6edb^=AttaS411*>_56|u-c5V4@e@p2Tn$i}c1xpPt|vSDT7<t&I<5GAij6q)tn'
        'UEoT*iYHZA>psOO3PD&ta)GPyn#7}u6G*b@SYeCe1sN8`up$E`2om0mVZC~ns1Rkxa#l)GxXF%HB~>J)dESy9X{88~-b$ub=XC-<dHfY^aw$>=SLk`<9c_C1'
        'S;6X_F^N?|*uhnLHT!I$^{-d>%Z}xc9(jT@g33P8#$Qy3vyU|U6xDhr(25DWELi9pUo@CLf8mNf=!I=^|C&xwK|NYxGkN|RBd8NGmR90ztU{k1tzgtRg+6;$'
        'jMNxK?Vbs|`4JQmjX?ANjG}(e#6TN=NkJFtXyx7puHj2ayl?vaC<_1C8d8|v*iI4Hu(bJM6_tF((fliG6)S)~(Cl-9`VkXo&o}E8{xhwB+1Mb_=fct#8zug8'
        'rrDPSQRi|0bn^R$%?kh7I+{Kgh5tNS20qz7*D3UQ6fH5if1Q!&Gj0AlEAgKT4Kn2<`s``#r>OBWwDf-Cf`WkIX#SsziukkTwO^7@I%)9(mj&s}h6chgPEqYQ'
        '9-o}7&%RSE4F=ly^G2c1kv9IkqUO&e%hDI`B>H?>d~*2Z-TrW}`4>X7sS%pb0%*3=0nNS@pt*+eVKLPNMc#(ha8986W2#kJ@tJECk2A(IkJ*-6(V24t=(YmS'
        'Jo+B(XMkt+tcQ>S&+N~RXAS_aJT&7o*Sv4q;;|J}u8i`TeKS6D0C?(t7JOz_T@B7>E&yFH&w|e!Ne_PwpP80WkrnX}ni@;8Jy<jbtH|}BCFkRO<^t$lXvSx*'
        '(W4W~ItibdMef1*%mv_;=4O264Djf~Ecndb+4;;(6eSDP*s|WotRl0+vAj>5&+GxZpq~YwIi8)*j3`QJ#%D%&^kEi!=D=z@MK(v8HJ{m?pU<3H=v@{-k9=m0'
        'yCSGkp?OeVk;4%!YqLQ`21jHSsNj6&0?-B9@tJElD_YM=_{^+b8gM?d2lmX#&G^g?i1Nf{d}arDQ0@54m7X0<xysG>%r(6$q$gQW<ZGmGc0O|g6eTp{Gb6lG'
        'HwQlRILpd612oqpg%u3I0nHJx&d&nS%#vdq(3}BD3C#e_33z49vj8-+7JD>+W>y9d4rne7(1MKt&8ZonIX3X2a6mJ%50`HSXb!+TV`&CxPJcN-vu_4yu95p#'
        '**rL)xh8llMG^6t14&Xud}dam6V7K2v*t6`Ts+qPB{-kC08UhB#%GQIw=d0t&&*mY!}-hztF#@SIU`WPG7mhnCkb+6JacG<XATVlWjLNW09zxLS>Tyj(-y}w'
        'XW+eY7I@}ypkST{pV`lw&rIW%YxvBp)ME{w*|Bm!aXvG$dt+?IXAZ#ISvx*+l{3O};c-55Krp4L8J{_};HnozQQkNNAUESPR~f41?0n{osNPKY%rrK55dh{2'
        'E0FvOKC?&O(R@2Tb3}wM&xFs+O7(pOpSkK$(F!m-FOg;%KdVzz>W!;QnhBpd)9jP*nInzgf%BOQ;`cS=GdpBgN7s(e>=6E4Y{zF#Gv_l$gwO2S@tIQ#@9GtN'
        '=7R9=!c6$gG{k_2&rIWI;e6)UV%78&eC9U(Db8ok2%kC5gwI^g&u2~upE<STGgtMQ#!nUTnQ6EN5udrEwV#I1Ov9{b_{^gV3Z)&NxgcA!HRLlVBs5uO!e{33'
        'KRd;8pm*ozGiSs<O*7{+yLNnLh))`4!e^$%51gXPZ~Xl?w&OELg#RAe@tIu{{}1OgL;hc$2cJ36P-i%wxoRJee{2--jmXNOQ}LN;<F7HF*}a0#Y-@aGdlo>m'
        'n+|BstpLq_Ixjc00yNjk3Rxf;g<n24tc__!Xf7?RlWf=RW(;X|EP$jW6@)ci6^S6c93(|~_t_!M1t8IzZWfg0$WjxdNC6qmuqd;}H0NfR<{EU1g;T>Z%?Uu{'
        '_-2^q8dR0GbGQW4?9Ps9t}ZLmB&8^_@>nGpIH$QLc&t=u38#6~ftvg<!$HjzJ$9`1Fss;(dsOkJH=bfQZqEwVv?Vo{S(BP$Gg5N~$n=v1*($c-wydHvt4Q*o'
        '#n5q7bIm$dh6j#nuI&&;dt5k0en+sgW;L@oG)|G*5qVv!NbQK{hcz1j);w8|aaywncF-x!Xw3oGeQ0{)NpQ`qLQx#ooEvQLgX5ZOivq0mI1R3u29s7Kb0k)+'
        'SzBClZiZ_%fS=;$fNS>g?6_uR%dpT4*Bk&pV6vNn^O_L?d~U{Tt_1QDZ>6y*uz7Od21WKpVZAs?h|Psn+Jgg|Ym{{w)>i^-W-TLYfX%F;cpTUq0GeNH25d(5'
        '_?a##Mc^N27QqK6HWz@{9GVfE5%N};H?g@iBQ_(uUc_d^X5_UoG$S_GvhZkJ-zcaN%rwk;66i6Fx`h*)3$Q20EQrlVm@H_vn+Dlz=Z$P;Er;UBW@Ov7$&L!n'
        'Yz{y$DmP;`XTZyA$81gw0H!#zIRljXSumT&i8IsZg@)Rk&rWU52ymgyg4%3Y_1ZYKIW^de2&XnXfZCj!QJVu2%QMZe&4{Ph4%-}&-Phtgu+6L}H;!#?Lh);i'
        'ZT9oPHnX;z#Ien$!KOMmwmAdX=E<subDOK)6l+~n#BHXf(cs|bfZzpvGjMZNmTBu}MNzDGglU4#-K2<LINs#dpqpvZ_g6(XM+DtGy=+g!ZVoi|uoWaGk5lXY'
        'OxVqF-t1<VXcHtz)R~qXqJlTm;2s)ybMQQc(UkGgYHx9Rb3xpz(2m{=MXO3XdUI)_fH=K5BlKpVa^6YsbHvhqFX4moDsgdub3p*kW##~9paI(woPi;j6~)%H'
        '6@^zIoCAVzF6|J`9@)Yp%pBni@I$Obq<L-@4sotR@_3Iq5yhEDId4mG4*#b(pR~(T;SInn(P$d(1jjfR1hYC_1D&Gi&v>36r~x?#9_Uw5`DbYL2r7^>aRh2e'
        '&b+5Ej&iohT2g6;a!yD%FwO+!Ow(u_<y?&h(t;ftl(Xmg(OyvtIPL{bpTQ!SGf!efG-t~*P=j+mZB6bN&iU!!-H-pjxWD1&^>Wu=uU}G|7hhKWZuw>1fBdvN'
        '(3{1!zg!Qe_rqiHb-i0HZ&#1^2ro`<ZXd3D``B>zAO8KnOH#u$'
    ),
    'instances/I005/005_large_4.json': (
        'c-q~a+in{>5=Gw!n13+z92_+7<oSpBf<YiCu};!}Z5gsWnMsg;A75g(?1+q5-n-N%d5JB{bcvVU#bVXsw}1ZQ>};{yuEwjI#h+*YzW?^@?AzmicRv}=?_M3='
        'J%4|*9B=PlG1DvKX17|7=KjUU*S^0y*oZl<5#MaY{?v#)Xi2*jcjV`3x8jd$#pPxz;kZxa+npPKYQ-ID#kyuI=}22bvz2`0K$m7K<+x9j+GAvXp1S@}Ga<H{'
        'F~>Di+C5|JaUaT<)NaQe*G~S$r#f;5r}hjs;mGCWp2q6_zxNMsS={VayK&Rfp7!5vt3_J{+N-<0YTK)^y~^6Fr@bnE?!oKTc6GVlt+)4m_~Y%1e?83oyMI5L'
        'S$tjJ4a4U8zC-^gDZhC6diC(KEBR>_Ek3Vy%k7@7EIvPV*rQ>KkDJTui@U#izP#L=uP^rg^xlX*ufD~H)y?{1yjm|;+wJ(D)y3X;pY4gvG?UE1FYPpA-6Rlx'
        'YQRrI7^bBkCSglcV`*w3Pj4tw3&u=RX55b<fB*E69-f)Y&Gvk~U5@83KG5`+r-d-tI4#xbPx%8~Fxj+c#?<s={oXp>Q-(dw+S48L`eU4bSzo*y4%4*W9QYiE'
        '-goFXeDil*`+cwMzWF@<wOfAJ++Mxx`{ytAhvDpL!A=dRzSHF6-#SoQO~=1A9{pC!=>d22Tb(_zt>ySer@#MdCU0-AuEwiR%iVanej&N*)%lmz|Mnj4i;t`8'
        ')yHvn|C)W)*2~p@mw#=xmk+YL-@te^?#9){^7iik7i+}5qkZ*SUDnr|-Ez<DNoDr*i}vMf&G@*!T5ZS8i_Z8qjnV7f&i&JMyZNyCFkU=bKm1|Ci=VD;Zq`?y'
        '9-qB?1OKAc!!19&y4jAO#;Zd=IbYxG#;eyu`uyV`kI@&d){_f1eqB$#&*Q)E?|x~UsoG}5wt0|kwrZPg+ZG!AR_nOfX`HJX=fuW^ify6OHea>Pw{6RH+cK!%'
        'Le;j=wk_3dvlZJ?r){xnTWs4_>b5yhzon{eNj#<oWn8Wrm&F}tQ7g4b<=6B}T<?rCgH(ULK;vAmbw;YdE$a$sT#c1VaKkzqQPw%B2sebzInWcrc&Q9Gp8Kw#'
        '=3S5qaYO7pY-FQUiW_PdJgV;!L5m|yQL<Ewli)Gdt;R*F#;##q2KAjCq-xx9of2qOSR+;AhN4*1v%*?}8hez7VjV$^LqKiAJi#rl>Ror=1%eu<p<<oywJs9W'
        'IC+p4U=u-&af*_qYTWPw9BkedsTwz)6)vEn69XYU;REP7>x@*5Tfvh7v?`pHs&Ql91=N$wIf8E-6RPh#Axx1_isAx6jk5*$cP<hF6%Mv45+hPPfP55}rE1*T'
        'F~Zhtk*aYP_;<bY&JToeaYW5KZ=`D6+RtW`b(WyUsi3TL1T`+GNQL(VH8#Tla#DPd%5lTN3kEf`Q7Xr+4J~YF6Tvx-sO`4TQaLUH!RxlJ5JD9RbtW4I!uegw'
        'pzU@r1UW7Sq$t5M<T!%XY;Y7gM(t>WXUH+kx<EL`i?E3o36bN361<QI-f?x$*u5+=BbmaY<hT$b$HjrHi-S~-Tc<sP13fLGVdPX)6|dVo%MfIP3iU)M739{Y'
        'Hle1TCj^fp>IgXoLbxKKvUy^Z3UXuFX4DaKOj1E^EQ^9V@QIlaJT9mJXe<Q(xUP7;l9C37AXn1^dS_lT3_-RiFE3ewha6FURB{YKMrEZYFBRk{ki2f|0wK2|'
        '!&Yr%2r|sNMDUR7QO53Nktr@RD!!cxA-kgPgZB1b9w>^8$`Qy$s>oL0=JmQN*-91J3U;>Ledh?d$FNXd_JrKyYACOF^OFN1zoNeH?q0Q#5JNT=6;sKHknd(-'
        '<qSD9oMeltp~;0I$sRTL%0P%(Bvh(pF@yx<0xP7kgfMb-Z`(WZiX)urnE`dYQar&+#%&%;V7STEYMNd@v_yuR>`*B*B{AG&j|%$~Mtz<MF!KsQlW{Bez-AAS'
        '`i66-%wPz*Y>Wr(Gt6KK$;fs4y6d?Haj9Nwe4T^!AEQ{$I9NU05Eu?KEE(y55+Kw$pdwUeNECU7Rbvj~qP^yJ5>^L1P|EfU%BeSIV1O(v?D=5~;k?f{RF#r3'
        'jN(1x2bg`1kfLnD0GofFaq1Uf2pYpE;WM$o>|+%1nPg$}FA>7b2UeX_pG{^!E-dQE-k8F`TvTh9yQ|Xez|d!JVfHb~`Rcph?)7UK1$`#qI3|waKf}((jr9zD'
        'PO$x(Wt8<9*!j4zk&u{CKSb^CKXGYak;MM`*RQy^uSopAe)|d|z5%N~G>%c=XK=(C$0+eL5w?GGj3PgiaHJ_lnV-oC<zG2Up&#tD+_=DqZ#bAfyU5UI4|~43'
        '#E5VB1k;zy@Sj73^<QD=bA-iTJfr3hsDIut{O1fiKk}C0KNnd1#WO1Z>~P%veER17)0dOYKS7#J3(|ZNMswg}X$_&&yXIULEk?6|ZSAxW%>uS{oB^WQqDs30'
        'BVJOmEo(8FTcxZZPnW`IMjhi(azIdd=Hd(x-%nHbYK-PAU^II*Mza%4x}wHt&H_erQe!k10i)TgF`Bc0(Hztm%`E^8>ItUHXpXaBG^4;raz=CWI1II$5+{4K'
        'Javz9hX)1~6t$6{Fq$1|-f<Ys1IX{BFq&aZdO4%H(Rb0IRs|!$19tvOVKm2baz?Wk+^v$-7|m9ocR`KOoCVbPpvGu!jBK?~DyuP?^Q;-o5=HT9jOHYO&tx@5'
        'bNTHU%~_4n>=isHIiuMNc8qb>jAp0CXl|_85NFM34j}(d&S=gGoC6M{IimW`5!4t~@=IYfmw0kSbL);ZRNjGSq-_M$j!}+iZdsR4j%aS|wi7Cj;u#4WRS0rX'
        'Lo`PLlRl~;np^%I>~>lTq8Vl#2hohWpiYixE&@ceS3@*sg%Ft>(d-0>=A?#bE&^&wQbRPi@OUULi5$^f1c>IOhG=eChuW0M3C$wG%kv;KqXIp0LUR!inu{8t'
        'xd?(}NsZ9#1zXypMrbYqTxn7xG-m;!Ij9kuqrk;0^CmQ>c@UaC$~+FC*`o3TEg^agI~U*(no*f#aze9LkUTk|St5CH)`VuSMrh6&_rS>s%_=^qoY0&lK4_W;'
        'p&6xlazeA@<RYsPnzKOjyc(go2)5l`jnFJPxrl0nW|62wHA1sWpixd}&Kj^%5}_HkZYhLjhjItxgk~c+T#0Ig=A;m7loOhrfY9vcL1;z=q~wI=B*C<JH9~W9'
        '*`g>~azb-U^c>1fCJ~y$ya~+_HMk5ybIzv+G$%nwFX{1_y+rq-9-p~c@DpJD=NNnpiwfDkfzK>*sDd7!xycWN@#U2H%yAxk<_P0|lK9NH^-&o7{3@S0>+zYB'
        'WIO5g_{>4VC-r)K<}BfpW<5T0YyJfsAD6;sjt*vDV8k;5j4{CBGsgt8FEQ>n0TLuKL!YasrbUm>+}v8Ch%|5DGkeL_*X!|_qsHw-Z{RbRzcHUV4fEzR!)oSO'
        'd}bJ*RL*B^^7Au{ADtNYo7fB+-%QbG9D}G3k~8Z2U$4h!E-L<&oX?yjeEO`%XD$*xX_yJ08Ark5@R@OZ;lR*m?_vEH8TuSx{ym4!T(z(0@tH;Y%QO={b2>er'
        'xyh%`r{^=bo*&uGoX<SK?9=5lyEpKeZHv!rPXcH*{Y+Y8W<Y30g(nz<W>jd=5riM*c6dV2q?&EfJ>wYHb;E9KWTb+WQ!|>20H+paz-SJrT<Jo%#R_+aGlS7='
        'PtItTu(!=H3rI6=`^OMs2kSgf2#!=^Us;XPoCVZUJxX)y`R`y}ohqief97RI?Fy{(3V}suQO^rGr@6&eN4WtUPBV<EY6;i9demu{oYUN*NPE<>u#8*}*i~N?'
        'P;-LqWEpuLRSHeF9?MD1PO!DeYNTe#O&mpy)LaCl<~$2hb3{!%IjXq`P|Z;d)f@$=<}eFXGt7(Pu$obssk*G@pvG#JMDT(dtGVTYqH?z7tmdS!Z*+_cw*yR%'
        '<*?=`fHnJBz?ugX4w(UKhNZH3MkYr_J<BMt<^$DN;&l-S0Sj1~gdEqL6t0x;j2w=D8(KyRM>RvN+l`U~n}a~}vKp|t<wl{7eJH?Y7@(d5Y(}L{l7P(#wQS|Y'
        '=J?wYoBNO8Bf&?GFbaGk_{a&xKawMxB^Z_dp)G`%MMfR!$(hYbpm|{y%w_{SHdBT+7d2?Joi(&sLNE<#(B>qd`E{#`oZ6fe_O^0rbNKD3%~_4w-1PHcWM5rs'
        'bGIb_w%F!I?r|0W(cgQHP`-`Zd&|MiK>#t0YT)M9-W#_vA_Jw5s@x`#n_*z-OkwH6h~|ajD8m*m3EhkuU0rl@fA3M)&BMvr&3V@B<|w!_sefn#qaJWTg_Gs*'
        '=B#lm5eeQ5>pcp*8Fno@2i{!Gl<Ia^<n-n!*yDCDT{*s4q%4CPzu61iy?*l?19W6yJ0Us2xmD<HP#_^W!8!en3C<C=c6AZXe%=V@{>4!Uw*eLygp<N>K7d{p'
        'Lsks~ax|3FL!3pIP82<ebC5u+;!GgUxFStC#aTuE-av8A63Wb6D9$iSkDTJ{bp)mm?rW`6oQodCxk<_MFbc6@+<sCmWDa^1=P02#_ZO5JMrB_e1Ez>^P7()j'
        'CK%^5z#s`6j57|yo+y}5Sm@;q9Ooj5tSNGwqh$XZ=fQFI_VgU*Ea5n3J&tpnImcNffC3H+1>~Gy7ol)K&c)(7kVA5YJ%ULjXBbIRPIC655a6JPa*h%oFzcb5'
        'n-YkNB9K_luoXgLIpeT4a+q_I<rQ!v%%M5Mwn=iDb8{Ov;6^wSa-0ngA@c^Fvr~x#%6ZOF5^0NiJm=;{6V`uno^zDAfkBVwoF(^p1U;T}%f5n2;n3ze$6xZC'
        'AHR72<M$VL4c@MoyYX`U65G7^vKn{GFYEEs=iQ#xEVkqMdV2Y3axA{CcdO;~>Y)u+o-@uKU*B9myk62n@7-DO{r_(?$aM'
    ),
    'instances/I006/006_large_5.json': (
        'c-q~a-EJE>5{2&<*mp2=9Rywc=e)x_!5|QnSd%nhONOj$b`#{?*FUjaw$+Tfd``J{a}%enP}OAfbg@|V@y9>^adx)Y?^gZhdhy5EU$_4}JNt3}*UfMG^P8*P'
        'yT^ZDFZ-`IS7f--Z}+QZFSi%(ul;;?v=KS2k<e_!y=cT8wWMu|Kk<HYvz2h-4W(u)@w7V%uGva@(TYFTifh}FPqd{yM&-nQsm)gEX?K*m_Cxpb(G5qNDeY!n'
        'KD_bh6Vv_19CzAX)!#JZPi*ElGxEeIxcsJ>c;a;O51oAb*N3~0EUx#feZOsKPy4&uYSC7K_UvxY+V*U0&$9OHY0rw6J$SX+tuEL5_3pM0e|>!M=l#RjJv{!4'
        '@9Udk*k0XUelI?kC)cl5w;laHNO-*dWwl@K4uoa#<)KgREn9rrUS3_?eC_%2a(lkMIQZ^^A$^>Fi;t`8^+mr~FIT%=|F6}>!GNC~sLb#v9ZVG&6vYh^6^2JX'
        '4F4?*ABe-;Ps0P524N|~SJdGH_27%U;j;K&egEO%mhN7f%kA!by<7I@Pi|=V=AnV1*}?F1<i-!~aIkc+?!dU=$8faUhVMDhFNx1?<NVwD;^}Zm(|S2_AFlbi'
        'WB(&Gf9sDu5YOzs{?h-wUw+(v-8}94#~%)d;p}0?4h@WcGM)U%)7upPreB{=H?*GoQP-W`st|79WrnHl^pTPYwz|iUK6{LJUpJe6^Le@NFV|1>cD*|Pw))S3'
        '!?O6ax>|ke_qW&Fqp)7C{=NKrySu#8+`|U?O~3C~7t60Ve?OTZ{vGY7=hCvi+U}PJW)Bi`pkuTjp9{vP^=7r}w@*6b$1q0E*E+ZF*4_5w>SKR#Z+-XP#V5aA'
        'U0<&^pYPwi2Lu14)#EMSUES{b&;91uZ_d}(`+oB<q~-aqf4xJW_~#D}SpR)J_$T*&e!lyyZ8B<`v~5e{wuKSf(nQ<bsBNxoTNt-Z#*Fh5jq{_%d9`sK)Nx_d'
        'w$QdMHXgV%VqBhRTpTqn!e_(OK~1B!rM7Lg@x&#Nae36ZtTxW0dajHbSMWVI^^vPu0dCBPG26ma0qzJ2EGQ)r(Q0sOTnoxNrxoGc(2|U@&J$$V2hg05K+xgP'
        'jacWVS{DgQ916<1M3Ca>Q7&C3XmJwMtSDMBb_%_lJhD}*#x0+-f=1SL1T}UAWu0i%xbY_Q9Z2t-)2eZ6rQ=Xb9j{g6q|m#m&YcTdHEz6TV*t%r7YS;dDr#gC'
        'Lyb|ZSeFT|@u=TEx$lZrjay3|)O*%dts47=brH0#@SRqTTmGF#MNdSl#u`PL+;@)P8>bHR+<C86<Cb-(HJJ|tHO{c-E)vwZpnPMWv})W?6o-0~`K(prmfoR!'
        '6kiBx9ALAeYSp;4o~<AcDs+TMMM7-@1R?mwIimW`5q#rZK&zhM8EOoB?gB%NBj`OFqE?N?!21k|5UB_mWnCsjDiSKX7>ZVnqk(@Hs#c9H*0ZrA_{PP9JohMs'
        'xN${ownwK`<3``rg6ccZ*u(2k3)&b6p^AXooQ;v-9LI>7v`H(+4JRd`_KssF$Z>Y4=dKU}$1oQvR)TX}P>ZtEG2|E({7gcSW9d+P0?9G-SWv-=<O%LE%*9KA'
        ';2y&^K~vP~aZB+~8!9Og(kcpUT4aJA;}owD+~bN`(xyrXR*Wm&)K_ip2+;}=)E06UiXfw$yzB^>6$$0OXRj6HR-8;w)&;E~7lo5I`N4~X=y5@1SLQ^B9#`1N'
        'W`ZC~hw@W$p(t_!y)bfRxX6Oqs4X2sksWGqi!c(8Gs-%rRpg>@LZ?1?#S^MO3hG^30>MSDu)d27MMg!COCp3Uq(h~=mrO{nkglR6uP}UMhl;6`N>OA~j%roc'
        ';w43P%G5`%3PF(zYIRl}A;Y4gLMqi0g2>~lGPwjP5H|HhU}MXu%9GK=_o=E<6T?gPC_k@ehL;>*Q-e~R7b0qEsLS)RBEM&Hy-L>+0vF>8$jNnF9iv3A!iwNJ'
        'M<|pQSc>@(g+~ap7ufKs>-3t^7eUH=WPcw~GaX<BtR16PPhfci(lM&_Bxaa>g^-hc<gV5BRfas{^hG+tR-ZUn!J`NvwhYu4afC_{38-W}5k}?Sxc*Ha-@piG'
        'L|7@cFsk=tbf<p0eThQ0@UZ!j8Tu@^{woZ=g%jBPWmNHvFD<7dE;@$)>`^7@;)J5lsH9eL>RP_0f0a=4!+Az%BjN00)bj}}WGaqP(I+Lq>`Mgt+qi!^ef~14'
        '`i_i>y8j9xby+-ad@DnrVPFaI9U)y#BJBO<8P$CPE5;G;C`>pQ0?RWh{G?QveT*7Esi^Wz@sYtJ!uh8@G2$De>)*-#l~-5#wdQZe=?kOQ52-KeYQL6$kYTv4'
        '&@tlA8I{p2K^XCkQec=pM$O;2{!JfWM%AB_)3#QJe|&iOaj^LXp;=ml<~IQ}%ZvfdaXM$XS^=6{Z~>5Qo`D8+Amb>2W>m&>Bsk=#?G#2H$Y{qED?qb`s9I+L'
        'Xm+T{s?Gpu@l-*!=>g5n1p>;y5JGsw!Bz*3fCP1@#3MbRIVp(h!3@ycvJMvarvRE^Srw*$<}wRFGm6Hb2Q(*z-uYPonllPA+!4wM9jc5_4`>bwpp`cRG-m~%'
        'Ihz5R^Q-~QMS)Yza{x3)l<&y_G^6&fDS&1NgQ^$8=Hck7qL=}iivn1h%mB?np?ARy(A-iKR93WSBy~j8ijf0oh8<jH3TTdV05rou40=FwQ22Mz4A9(KF`_a}'
        'JR^}Kpz@6Mfaap`QIZ*;xuqzm^{gJytN{s>IRKgqY72z|XdVTYmN@{Lk5sH_&5MNGy3y3IYDQ?*xKP22(5zW9dNV?EF<6x83C%5hA8JviCp1?DMZnLR&|GIh'
        'XpSJgBN3WWf~O}mCk2w;j?f$wf@eo)4vIBnoduy8wY9A$G#AAY9LbE(TomxWI155EDw1MMXs+`hG{emE1ot??tfLT`QM&?qLbK-3A#X-#E{bE!;w%Wws91`g'
        '&|D2%JUyYg8le01faazi7to|70h(c;TneBWMJTfcG^bern)90jnu`Kf8q5IAEm$ckdaMUDXNBTLGd^?C@R|KQ_{^xB9%DXpFyk{jgD4}1&y0GR>G{mrAj-($'
        'Goxm$p3ht~+bYov&|EZO#%Km;u9}M7JP$y#%p1^*@}xL`W<k}d2qD9w$eRP2Ew)zlfaYWo%hLmzRoM4p254?#4hzb>MA2ka*&qkd?9;pf&8W?IJ)k)$b})(^'
        'pt%}w>0iNT_L`aN?EuYH19;7LfacbF!@~eedO&kE0rZgo%_ygZ1!&GNdEo$>aeVqhs1O;Szts-VoHR#>WjjE#*Bq#m>;TOz&(FaCUwS}u(g5%b0nJ5o`bC-t'
        'pgF<H(Di`krhT~nqX3#SPG1-meB+1OdOJX~Dn_5}0L?*jqS#yj&8U_6D*(+=<6n6@Ky%UfSJ4j8+ysE)0JMRj&p7=v1~gYYK(p5*jd(jibJX~!VJ3iP*!oQm'
        'Xl|}AVe4}}pjic|Hv}{{^$!OarU068=f~**%}qcl?0_8-pc$qwo>Al{5w#`w3P7{h8~{}80L@;r{`Gc%=A_ZTVh3n$`Y#>IK0Tm0X#ntsfaa<JG{;#0nq7y='
        '*I)sfPqS|tpxLzm&F+7N&|Itt%?e(wbXJJwrnrt-CsvT=hIMt$jAqoa28?VF80m$Q3o>IyvzHk&nmx)9`u}7!H)9a6EfhlSiqtn}G#3MgpPtcN6wJ~%2S#&%'
        'oqZDt<fBnW^W>Mm9@1PCkmfiGNHgr%ph8e%*pja@BGwi4-030BRdF;(GJ`a?oB&iQp&rs)6cE4ZL(9nZfTfb@Da|bx3bo#`r8LJmP@1!YJ$RV`&Cf9N3gHYB'
        'k1E4-j3c;56MQF!Q1qbYqBw|Sx_ONJj);1lc}8|eM3vZjMs7z!X&#5vjGGsX#E#KoxaqOQL~xNE>TRoMHMiV66eCB^Y7Q1FM?I`LDqNMx6GKmHZmhc#%7qV%'
        'e2$b*)-kd<GR%<*jAV|A%GIXenky<(QBP|Yg&!5nXw5;fvMpw`=Aej`B{N!cRB%*^8Lc@f;H8r#g@bE`9R|xdUb~`-dpNk}G;dsUMENOtUb85oWx<Ts-0-4C'
        ')55A5uQ|?|*IX17m1xFmZYdrr8pYu?qh4luUUN~ncr)QOqmF_h@tRTZT0O71r77~}yk@U(@+QB`^uT7X05(rIFA=u&3T$jC#Af&A#AXX0ltXNW%?lE;8MYfw'
        'Vm8Bqd3tEGS3sMi8ML`79KB!$ZH|gyUND0;R|VE8%>vqtqUGtK%}tmeEU2Q#HdhU{dAfZZZZoRr&Y0UA&A83pVB1#DZH@|Vb1>sJM}_LuS#X<STi$wbb5gMC'
        'r<<1;rP|WHIk;H`tDoL|6mqjikt9jv=74&q>Cw%>-~bUly15!01FT0kH{NIk#aPgzn}Y?fo`h~Lu!%uoH#=DJsvh2)HM$qg;LS~0M%A8i;LWf)7CpSVC=UOL'
        '^ME&3SY4qIyybCdeVGTm*}>M~ub?+ajkYKZ3=DDhZr=E255pgJj4HlyJWrfCzIpPZ;}!g7uL)HZJASiCsOlB`=At=zV)_8<0nW|CC%U%>I7f@aF<t?1ZZb^V'
        'yaCQQKp6?(j3RQ70L}@P^Zg2fbFv7ly@KFeG$)RgnGl>|ThJ_oGYoO5M>sbTrnpy}p5fedvT##a4{^>Kh_j*xZ7I%iCKP9f8(~Jdp9l;CtH(G8jhkwSaW0y5'
        'aInKTM-9fb+F_hq3KMY{U15093ARorVVrRoSPsS+$H}5#oC|Dk`V}1KsELy&JC1Wx0AUb04#zpcwtuZb&T%FnXILB|FbV<3XK<Yd$Qf39@(Pf1(>|C&lR(ZV'
        'y3of+&i6lj_|?GTrp2%8<-WgMKLs`~zODNG^4q%q{AGWjHj7<<z8)?=JROVg>-}nZwYqB~$YX8r{q^nD?ML6=sM%fr-I(z6zlSWw8~'
    ),
    'instances/I007/007_large_6.json': (
        'c-rlq+in{<5{B;=*mp2=9Ryu09_JnQ2?l|n#G0f5pCBun-30UQ>qDHD9XBJE|DW#J-P~AiE3FdQ{8=nkef;+Kznz?{_Pfn^alQKO<oDZOPfotw|G4?fczSbn'
        'c=O};>-G5g=88;L#>@R?J<9FH`)hx`dG;o9+)aG-Chn)3xaV%->Za(C-zQh^;*YzFmg-%?k>99pOZ@3B`m8Nly-PaI79Xp3$;Y)zsDGn!+&9YgyU5Rvu7B2;'
        '`d1P;&Ki+Wzt54+uee{>qsQ4(>isQ8KEm-A)`a73Qy%*2_Q$)scdV}WoBeoM)1LZA*VUq~0`<{dAGP(-SRZBe(NiB4Keyo3X16)t?zg+!HvInf)j#f@{hNQ^'
        'Z?pQkz3GL^tJ}+Ohoa%p^{dToL%$6rK0J-9Pn-REcOWdQPY*42Z`ta@<@wdw&Bvau&o586X9u5s(4{|y-|GG5dV4lrY}cFJZv5xw?4ZL>4#vRrB*`QIZu+~M'
        'uIlvg`e~H=NyEay%jv(x>1v*?mg#0?x+*g1s<`j{_U_>;-A$V7%iZaAw;oR)eWA&oX&_7k^trD)eb8jdWa)v7P3n3udJjyVKIULp9_W|2Ctu_A%l7PXcgUOC'
        'EBDMRt-jA!@2Azf9JJaKyRScuf9%)qFF#*AZu=iE4!hyxVZ=^1_#b+wb4R~b($R0tN5AvI1v=)f{&-XM__xaOZB-}+Or7=QG2VT?xEL=!uJ_~l_L1IhH>Y1V'
        '|2~-6S06T4n-Amu_L}=4tmm75t^c^(o!@Eh;SI)%aX)U()}L>FJ{lnUhW6^Iv}~^~_v-_*e}6{Zc`u&|#)s|2W;b3wYK(7FA3a^`+|I4L%lDi2<JrCS!&?^~'
        '{dIGFy}kH&Kl2`R{G+=*f9Jcam%H)fc=6m{PPf<l@#3LN!_z;1pF<z{Sr7i#_;ow^C-?vUeDh1&WY#vR+vetNOEb2`M%&!1ZLV%xs<fNV7^jWK>8x>DH!d2C'
        'Yi&6{Yn(S5=Vom4jkbkZ+k&}Q)q{F9&Kei%#+6F1&Kc(#jZ3q}rMhvs(yIZ~a(ULcY;HL}fW||yDsaWP02&W65F}Voqg8|<!WlJtIjaiShD4mPF11>xRvE5L'
        '{EC_*#9M{9GAOj5+Adg?xYDyeg2YZDL5hP%joC!d;wY$|%?x)qquQ<z)YuIm>)c>f<7m*kR{z8a!6#OfgW{Z3jVm*mcc4+>)T+icy(_4m^;R`b2J4#FiNUJI'
        'HTMo?T_mV+awzMPRgHZ`Q3N$+vsI0?q9`ymE><-T2EA+bjdif9ac#^hsO?m&YFzW6VAeT8kRm#e8mkhb6cH8}^8__cDBoBELyb{$g+{9y*VeNMr6|d&#+A83'
        '6KYgsLZre6RL>Tx8dv6ufLfFJfe<i`DBswNRgG)bp&}LD5!85A@0zVsf*NO(8hcMr<AU;yeIP_CG=kLFN2?k~L&Uw=x<pXpS^uteuJD-<shEwBHCtB*zHvhB'
        'rG$at8>fh}P6&~TS-oqv&Jp6q1r^l}N>F1NP=hvj!Y&>x2o(ZBjst36J4CA-t3gs)os^KQa$H$hBn3@nArqYAlu>P02+ncNpfMW<f^%F@TcA-0&hfn9HJj%c'
        'dMv1M5!I^4Y6!bGXYzQ09!FGaTMPvEIH5wvF%r@$V2j3>2<~x4rKH46NUJEQ?d@0yX%#X!P~)Y6;2(>i!emJ(f{bznk|XTpMN~8;sa24ZVIQ=0x=5aoS&?DZ'
        '1w!<=pdtb(5(HTWn0bldA&bDqMP^8{B+!hJ3PX||%2mk&Ly{fJ8^~gnWa+Ton4MLUi@}p>woa{*Y}p)WUD;-DmE`K$5#<Zyz|iE`#GdB9jf8YJaj4ykoEUW='
        'uAt1zjJSouWTh}P8MYN)27)FR)CNWoLXyS&3a!~ZM-XKhP>HHV8LBL(9hTw=6(Qn0NLNZ=c*=@W<q`>ddor7V)ZDp@`n-ABYjxxcqe4$$DM*D;qgPNf?lY^='
        'V`aHEa)*E_su|36dev1V&OS$oV2Fbi!wt&tmsMd!qMjnn1=fCn;W38+Hhv?+We%v)ZW$6qoinQ7ama+&^1NHxK0XQ|x-2rF`d0>q-z)`YpD-L}2h$gE6n%z`'
        '4^cu^oOoC%x_F8{M_B&`hVvXf%sxgHpCr`EO~hQsS9|^joPC)Q){q3Vk5S7fii($t8we>G^K0K`eR0BwY`|8R;usZuK>c${(P!BF>ljsiGMho#JpZ~t(dUBl'
        'PhDhCFI<FybP^$5PSnAkzf4GA78qbkTp^?|OK>n0k-5UpwEk^wKNZG?U_|A*iaJK@8CH}dsto@*qtGy-j7mR&mA;4uLiiaN|I^5bKjYTFni&2wtU5=OQSmqL'
        'U$u{q!qDdkTfg~%q0h4!>&@-wh2cME*!<xg!+$QQ1XJ;h+CMiO7r&o=dH3*gviT=av(!M%ufl0|?bO`Zi_`4e38uOPPBY5$Rl>d_D!0}XV%iS1Wy{C~fvpE4'
        'A!k}qn^B1%^@@swF|t5rx8X}KPP6{EahgLnPIJ}2fQ9D>-Z!j<z|Lv5NL}v6Y0d^tb6EtZIicE)k@XQ^ivkL#8AZ3WbDAq|9qh3ygvu4?ULDh13>d$%1Wfa6'
        'Bt3V-GzWv+=^`-ADD<XdBzeqYt;!-W&3Vz7W?0)L1{hRP@N!0Shr$$vf@wx6iZT*AJZf2C$240oez_Z_IU5KxVG)?-^6Hr8Y`~V5MPQm?Amm7hQ#jP3$Bt=s'
        '9k8W#Omj`|P`F$>ra5&u*vF1(PKE_z?1pKsSr<`lN5M41b^<7vX4r9(T`|qt4bz-DYzBBn;)X{BdF+_x+L{bzT_$YaMbx^&j%f}CpjBQ1ra7b9&W>re5C*jy'
        'rnyHgG6~a+DmAiWntPnwXvZ{Lf>5O!rnx3~C~%4$)0_-QRo@NMTntE6?S^T#IC#1UOfxFEl!R%9of*!-G^60^6ihSBiLzswbB9GE2h)rSR`kU*mnC4DXPKp?'
        '8>YEt9js?Lm}XQe6baJ|BdSs`&Cb6%rrC8kzLA4zM%6*vG0nkn7DwoYX|Aog<Evwuqvf=V(hbvWV!!)tnC4_LFE0brtc%7pE6UHaW14HLv+(Me=G<ZJXvZ|G'
        'h5qiB!D&vf&S^Grp?o(^bF|2c@5X7a5<xvkl<l16Y=IVpWpJ8N2y;89xsp{@U^rECMV?x`soagzoGhH?(v8#XEu7}E3{Eqwa|6RwR@9Vh=QI}!t12#o(+q=f'
        '_vJMEMR1yNoYH~80Uc1a7cby6`-O9wi{-eV)Q{5~ES#3ukJFqjoaWGv(`<4{wI8QBThuQvgwqV;wAeY#rUM>RKTdP7Y?hXOoMzL(L}ekI<_zNuJ4QT1GpzlT'
        '5zz1n#*yyJX)X)rG>3(7niV!a5+NI7K6x+q<1}|Ujq(MY=34tX7>2{nY4(<gWbDUjju!t)`*E6!g(Fy&!D)uoSigYNT;=rPIOZHqb4KZ(ozpB9PP6voG@H&T'
        '%KbRa#S&c8ew^m8a87g8zk;pL?VRRl@&8gkPIFcNV4QUhrx|D;htmv;pV~RiV$nbC$7!zle;zjf+Bwap^>0T`bFy%nOFvF?uyEl0LO9JZ|A544hMgm4=QP*a'
        'ufW!CBu?{jsn>0sW>@1hyQP7eVLJqja&OS=?ikvS%Kufy0atVTjv~EK&7n5zP-UZ(v#l14YL2LGWuTg8gNe=7F)~3=wGM@Fo)vBvl#v7i1NsU>hBGXJP0(Qn'
        '+kc{<nqjB(c!Ch)&gc$=WN8mu*)tM90<32#sAibYX-@j6R(7G<t`K;1v%XXFBx{E?tAS1LyTO{1LGVg9SaZ#~1nb(awC1=3T5~|r{2U|EBhGm#GAshuj1!f_'
        'I7>=lt(OT=3YAv}HrGzPK&6l=Bg4ao{{x#}9Z+uvHs=oL0}ilRQHn<)HfMpEM?p5DVq|t?bLrsaDdX&IkHT6gBclVhaP*9Gw_#`ec*d#Q3qUs46fdHjC=Rn3'
        '<p@xi%^AfNurr&3LGaqUHWC8J9>urvj2w;t+qLkFqqbqEa@eWO$*^$rOQ1F<RP>!gZAP7Y!J#(8h}Vq7joG?s-woQVhDB{z1hg4-8jKy<oD7k&&<)z`4K7~u'
        'WMQW^TaF=$-KfnL!fIXwwHdW)BvG4D{&8n&bMwHkW1Gd`MU`&YW;LMTb2n_W8bW2E8@9Q&GDBs++Of?whAFB(%Z_cfcu~#kMmx8;s(CPaE{EHUij|SL&9K&U'
        '1Rh<4;d7Nxcrw2sI&=d!m%l2wxd^QBB0-Z2j4PcOC4mDhb=yvE&KBfWd+&14%_!O9pqm}4V$qInw(#nGH*~W%jNIl&&(3bPAXeMW<FK1yo62^0bF@%Q+wF@C'
        'n1+Mp=W+1O4mNXe_{|#rn*8SG=CcEw)gXTT0M5<=aE{#o&d~yJZq{Zy!8uq!QSJ8iML7FqAe>Q7pB>?xmW^<(DqleHxj6`D6r{|Ka8|?dw$0PV3mDF(18$q8'
        '<pmJu>fQki5@3foM~hz-`aztlejo4&^bE&YVHCuHQOYMCRxM|zI9CNw7fx}8Rk?PiI2#nuT+<hOoQC!SjI+03oZA&f7<GN~66hDsaW*udQb3_NC&5l~&K8aF'
        '3nw}Ig_E4~LP*XD_W))F1w#~PU?CjlD!3}i7r>lj7nr>r=3KhK201Y2fSW|@H0Rn7i2?Tna&XQA&cMDr=hBboY}&od3*kBY*XKD0%Xvn=AJ5se2jZ8(a}Kcf'
        'v-6y*3Wy8EkburGsFE_O043uTnnZMl1uN}D=V;kv&HaeZwS7WZG2jb`&cPCE^Zkg<CZc`pM|3tR;8KXrI3JaSbcT^BdNZBF!kNzbmrUpT7w^9R|JBV6KX2Fj'
        '@qGIj-Msp;8Taci+wtS4{ejx7cH`-Gy8Q5TtiEpdoAuS^?jE81sK2?tetC8K*0)2^yXLzw;m`j7LR-p{'
    ),
    'instances/I008/008_medium_1.json': (
        'c-q}t-HxI#6u#eN-obEfCbXpm_Z{{LHWN~%<1|q)i0jTw=H1sn1k`q=IS0Gz4W;1W<NWlrUk{&8-$tXLDy7cX!S~V6{po1*c|7c{=xo;;j?d@oRBv`Yr0LN`'
        'B~wlIw;lVw#y5qKD<Sljkk~4O-Y10Gp|JbjhZ3ul2m}kilEQ9DVf-Xze|S0E5v(g&>B43=yFu)lwrkL?8T%VwzsX9La;Yj+?%(Bfd+=kAG2H!5VuBB~(?+q{'
        'cRzPKS91Th&$TXtH(8}+OS!>YjroWvm=(*_V)wu-T^5;Iw4T~hs;K`xm20)oxk_bO>R)ov()g(5I?1_3$<1ctA50uuFZCl15ttTbrpi=jod-10*AjJZHD1{G'
        '4ZjecZPmgAnp#`Uee6Q!`c1!9>9pA7U9{&$8~7PgBVf=wle_OE!r}23swp>luJd_X>80v8p_18FzPCa=n8}r#>FWJ3PSl-C`8$0r%H_ck+kU8XU1_;UH@jm;'
        '>1^D)b?G8%Ra9vUPU9-gpZYZ~9cHF-S?Zz#{IgN#WvbZ^3uQ5tQ@uDM3ZE(OT$Ss!%IC*Hqh+Ix)Z3B|y+x_#I=^)#Q|n6SwfdvW%coJGlQ!xhTz{x$@I3y$'
        '#(%{|jM#`XHg3Sidt#$TY}6TBV!$SPVq->Z%-yD;0UYZIE;53P?BKW=90f8eM+gQEWK@9=3`V2IJ;BAU(O@&GX&8xmf=dv>fyO}KCJ5ocpyGjGWCx>Nd!uvC'
        '4{QL#66XwILB|A??l5u$i-2+j!AKHO1f@IYG(jwW7eP&$1VU68N0h#ag2Wh6F@dtIbE>fU9azj_<O)uK<|j17h>93$x{i@67zc_9N)hHy5raa<Frs1t<#!ml'
        'f^(o*0L91^3~G)-F%}gO)QX2<<O<_>*IRcOxk3=285G6H6@uNRyXNGjZZ?Ros4Zfnw*D1nD;bK}qLxtsD(o<3Xa;N(ADFEeC{Lm=TToVY&O^LEwG|CTZCRp$'
        '5Fo|H2t+RtkEXV4E;j)RRupQBLyf>8LO>9xh;XO2Tnx(wqqbZu8x2NnxuD}dP+L5N(w%dfpbpd)_k!Aj+GZG*+Dg2pwi2(YE#?Ka1xA3NEG7h$?l3mWJ)pKC'
        '2Wl(!g4&87PHhe1cNn<>Y`miw8|Iuq`5i{C-~wn_fkSO2cg<1yQCsxCsM-=9RBgqNuG(S_Ov7O07Vob(5_&*x5%K7{E!tmmi4S#K6bRg)bz6xKbz4x|-6-Ui'
        'csRLbS+EcWg${+>f*OSh#)8EIa?52o<psF~hYn*8gmNgq8<gDYo&O2OJ_v)_YQSN)Or|BoYkI4<Z7E8bFWA(RV&n^Bt*Y>%c8fx}-mt}6i5CnP)Uv{z;bIQO'
        'TghMy7j<#G(Cg|g;RVG7R)T|(FXGU-dh6nw#htv3s=woGF<HS@>MGqTJ%6iOW)4c7sivD)zftad&3yPY`RUu&9}$V@Mg'
    ),
    'instances/I009/009_medium_2.json': (
        'c-qxm-EN~e6uuv6-XY?;s^a56*mu|`7*)tEOlv8Dh>-2>RDJgiNvR<PPq5A*Om9LQdi-&I{9%8Xx9{IptEjGwE%wo0s~^qR)#~m1as0(*$JX`T=l6YT562ef'
        'T5MUH)UxKZbKCpfpb_@P2n-oXyhh+UBn-S(_!ldD(2De05!YGa%4<blcSX|gTy>ol<+q}*v!Yuo&Bw#(jA&n*+Lpc?@+XHs>i%f@qvZGg*DKkX%53vGubON5'
        'I6eBi!MHyDeVB=U<wtLnyQcZR-?%f))!w&pjb2QhR-HgcFD>RXrs%2M?l#8`vvgZ#`KHrr$Ej_AqervPH@3)AQ&sjKv*~zz)d?4KHOpLDGM6XZ1zWm*Q|?fI'
        '#N?sv`7}tRWtHVsYO`Lyoz6awT&cSLUCFq#caZc&huLes8M{6h=#dW`v7w`je)cc+XPrKlhoXN~p9kFwT(vpl3?Q7z*wv>d1l=nFo9@gDcUOm^u*Gv)+il*f'
        'i`-<d=D*H38a<hvd9roW2A@^7HUFkR%W8Y7jc#e!!q(Po(!=qy7f60L`RFng^Ich|9XLORs%z5WWfDH+g{f@W1ODdRdCA1hNL7`O=Fx7>h}QQYd%v3fJ};in'
        '<5(v~J*&f(PpxHTpKUSpOP23zTeR-ymp^|DOg;8!S;hWpLaw{b?{~k&#zwKRU~DjgO-;lGqu9WYO?dpqN5F}R;P@yw9u7_;MOBP~6Mk^g6ICqFNrH0FNZ3?p'
        'IY2<l@rmGcXg&C%I##T5BDk2K9!66RCW1={>Vd~do?|5ZfaN;I2ucFb=nE)nBE~{TK@wbHMV5jk1j9lXOcNp??<Uu*BDinjYplGZU<xjgIF<!dg%4eV6<G?d'
        '5Lovo5X==J<K5Jng<!7m`A#5J1yFE>6j+lTPEZw6VWFeo3WbI)m@6QF$tKq<1y@KkbirKVLx*(-1r*Z?g~en*!4+Cztx!<RD<l@r@?fqAiR{#=HV1;LP-u~*'
        ';0i5~Mq^IF6*1O21*e!-s01tT6hT#JtYt+`!4*2j$~y|Kh&2{E3a+>ko%{089y-Kdgb?NvLjDvTgfCbJ;dALAKEGi(jzkCHNP|5E6D3H4DFqM3NI_Ku^LVtN'
        'QY>yUEYDG_ZGlAc9El8qrS{UuAY-@O$!s!+2nej0O$PDN*VsrG&nAO}EJyQ2%OLS=G6)M0ef4ZI2m~xgC$q^QKKYGfjdv7OA+RR#G%^U*G?_#O8I|AoB4iM('
        '+b0qkL;zCF0>yk{H1Co{$RO)KQU=kp$sn`HZxmdi1Xj(G$RJn?Z!|K9M5@_v8AJrsY_bR$1Z}aLf-5xEy)lgpf;D3#kwJ8Pa~T8z<hOV>86+gKY6&t(%oi<#'
        'U_CfTBZDLaG6*bhKZuyFgNV6w5SadOzT25aEriGbA!IT-ikS=6bAuFI#MG@fgusF~g!pO|Zmop)R(;pE-Vh=KmZaHw0a6HPtc6PwhEP~fNK-6t0ouYP#jZh)'
        'MiMkyh{h@l8ZiXW;7N+d-|^s4Jn0K)w@)<NLSi&{B!UQ<5I5_-5H*`160*~5`i(oqDi?>FD<Wc!Ek6|V3I&T+L;%Zo6nrr{q^LzGA{=SJ0}8enRYb%h6cM!h'
        'C>luwOY91lM0|_C?B+W|ARzJ75_X1Ye)F9nA|UVLMeGa_Sb`0SB!aajK(jLhO(>+0&*SyYC6SQ4ix(}4$lppL7jMrx+B@X!8^t=xNAzlJoxbMw`K9iJIjU@y'
        'yJqHnfnV=cf2a5MegF3UKiIjBeE'
    ),
    'instances/I010/010_medium_3.json': (
        'c-q~a-EQhQ5XbM2blw5wx~k%DXWwC;;HZkylG9oOf<n68JyqX*p_C?2JWJ-xm}q+ggw&agJ%5kwU(D<GZ?jp}wN+ScvOi`&b{}W6*Zs@(n=s!V&2K(GZ_4nz'
        'J)-&}q3NnJh}~)XV{bQS3lU!mk>?62z(V9@g$N0jqAo1OgQe)pyrL{vin**5ZNO6Omr}&pQs6ssm)YVD6}@}8dp{%FbX6A`s13o51Fm(rHsM-=y$^d8_SRP~'
        'tgE(K)?MB1{P1yl_UG>Y^6lS8G1;$r>&a%lJA8Y5a9!;@b$e(N*;Cb(?VyolPlx;6+mt;t%k^S=!FjoC=JjH5)j@^$!++mbn|cveby>A-_^VnBYHK!VFrtrl'
        '(Ki55e7;qEL(zT9)BOqVqdxBrSAG|mvT5gaTZZ}3bq5#weAkC#fBin(`jF`_?oKW^f2kM8_ovR3F2O6RGnT27>ujFF&#t_0o>#|r_4#IagR?_>>kEjU=@`y5'
        'S3Oe-M4>0{Zl71HuzD=Ju&j^bqORsI)jtEp${wn9^$@z<G5Hx~%j)m)XVWg<V`HG3Sy+WGREzR?`x<FBzxD34dDiQuD+eb2I2UmQZ%>=+L%pin&>Y?3Yw!5e'
        '{(h%vZF67UhsEB`{8pNyZ>!CwUOny=Z%~^@rJgVO{b<vM$FMs0&Ai@pVRfh|clz~*gdO#ChrTQPs{3AJ|MzzDpSFppZ34E<0Jg=9b0dwDQR5_RoQ@mkBev<0'
        'wyCIX3hlUp$Tl6dO~ba?xNRzr7-vTsXQIX#bTmjw<T)EP&XR}f*l2KA8G%Ao64k25>Il%}1XVl~3_2n$l>+BjB>~!;(nPKk0;?rJtJ67^b&^3$bgX90SnCvn'
        'nixZ6o#xOJOQa{lU<E}Xx{1-&S*)U9df3r5>#&LfS!ap5G2t1q6RoJMD;N~TP-W{f=TH<+)b6CfDvClR0b^rUN)APFRMshm97QRrn$-+BiWXGX84g7ut67Ux'
        '6u>$Yt64SHI>(?Wma3nX9;+x4(UXm~u3(rvQB;E-l`|-c$%*<|B^c&UjHU9OWEk~WDm7M$K~bEc@||W-6fcP~C}psUq7fs;(Y~`-MbU^6<7n#~R#6n9uNZBe'
        '$0`coJ4-d%Rt1BiI8CI+I%iN6PnDx+!JsGw)o5EwhEY$nuNbR$S~27(mTE0PYYs(mRK7C|If|niS7?h>6sVu2n)}p_VIHMWR10LDW1S}#ROS^7Ns6PIA~QKd'
        'lH#bQ7mZ+;n)NwRS7s!~vN2V=Gm2p%rEpX=s~M6MI_nIFq{z#vw*PQ<c-x!&g>(@R>2ej&1zKmNTC%~4R)Up%H0NT*`%R_dT%d*h*os3j0nkMjQwCkAMtmHg'
        'izjlN<5)(LM2<s)F2Ibma74jcFyuZ_&_yK!T{I$E)f7ON=w!Z`1n5FF6io}d=wzS^)b*2LIEEoHkyL8O0=mfJ>Y$58ED!o*po>F*E=4lX#Uhpm?Ib`KN2Dlt'
        '(8VA?7n2NhafmFyOd51?$v~GBSpXh%F^DXnm^A28OagQfR2U8#bP)+McRc7~5fHea0_dU(qIQP|UEHKW7mKh?O#yVVRMQkJpo<e!))@vx(NwuH9&|B?5u-{5'
        'x)?<E>63vjP`jgA;lhJ17O^_$lYuVKyeCx##RIw+D(fV}sD}<EVF6vJR;BTv3uet+Cj(ue2d$}cV;<0jYKDvlbjha-x)h#DjX5|MOZ7Mto^vsXs3?+gE>O&R'
        'DjI@=bBXq|CK>1A5EPD2#<@W26@uz%D<05ATsDI@4s?;z+tNjhr%6mI(ghOLh;2elU`rRWeIhvabdlFaT`)9>Nrk%D@s9HoAYG)ViU$tXg=(qBGYCmERz*Gq'
        ')<sfThlgDZVwuY)gI!WQ&y9y&pydWb<vSMGMN^?Tn&F9QK{e5k7IrboU>Akh)kP<RU7&rUsE~-Xu*-NkPP(njv}qSV>1|znGTH^AN~z||@wAIYqyeMD0*|}c'
        '{~hk)li@CyJYam)Cgokm&jX-=7pUb?O~JA3?4mW5^YFwAv_4I?5d+KCE}kkd@W=}kw`9XwJo5s@EuDEB(2J#u48tHR+FgBn7lUA~eKP9BB6<uniS1qJ;(`Tx'
        'QIp1A1eNo6xEHF?8J>F)h(u2(<6bb`nMuaIIK)<EehM4BM7KRkx4}z_HFP}p0`0~?HI<i^dnuA}FBU;?>SWvt6tiSh4h#1}wMvWUUZAKTn-su<FVKT)Ia$l&'
        '*x@B^-gx)1pfCAl8%~@<Urv7LXj|ZOefXKE0pXIpRG}+h>hSo~4dNtg!@TYf3-DLjj()%G{m0n8e|!5EhEpzq'
    ),
    'instances/I011/011_medium_4.json': (
        'c-qxl*>0mS6n(GMe~5UlD!j4GKg<`5D&!WowUj_a$aJPv|9!F>XzbRWdkM`8#*oY5uJ*BcyS|#uqPCH`T17u*zqY5d+1viGxuVNWZ+vq)Uln@2=^>^^*R3ox'
        '*>>*x-fzwdAs>X$b3#(55c)MC)D4Aw?R}_lO5tC_LNccm@j(hZCxzt)Dci%{?v7~H%2wAdySWYG*0fuLZq2yg_~V-_Wg{1=Rn7KY4!1`?w;1Ei?;s|6RU2*8'
        '%k7KZW^tVK`j>Lo&oY`G`=4c7G#wR3&qw5YWYI&tSk5<(EsI56s(I(x9o3#5b1zqFt}9i@rqRFUyrcJ7$Mo5$Me<XVn(H(<HTl6ncgIKU;;^WjQZ<Dxdk-)%'
        'XnfUppb>ApM+}6QFKXTgP0sxPT+7_Y1~OOA`mrtU>vh#fdununpCB0l6TOqf0YV3=Y1UPxtEZyX3)OQ%CCeB2w-e~mgIvl7-ERBn$=et5Pw`kci=88O{ZLoB'
        ')pA~}H^-jR*^PH==pt%aw?zkzaTW6?zvj?k9#kb8UH5>$8FdZ|&NewT^}W2;^F5;YmWtk0xmu~}X`ebeHtI<|FL~EnH~L9e=dP4$)#~b~elfg!$O65ze@x{1'
        'RhbmJ|GnRQij7#Y5jQq!$3`sJ5>IT@ijBIlaer*w6C1N)W5G5h+yYK`g5y?jJlx?DAgc<5Xy8ED5{ziDg(~v|mtus2&8n#<xGXdtc!10K#zT$~4;fSj4lWNo'
        'AeH#$ITBnTT)G3RUcn{8fsPR%w<8Q8C|C|<S&S;d1r$1g5EYa`SvI&(Fo$Jhph7`XjHpPUViu!Ra1K<*2u7_CU?bw-T0sKxov+_ff)N!^<4zh}D;(%J1M)kH'
        'Q7bsq7=>cg3L&6$hfyn722{ytaIJ7zHie1`j9G=CQ0Ov*X|_nAq5`E><X=K(PVSCPgZKltMO@t0MX0R+`bbQG+M<`HwpakskWGNw5<p`Nj6y`>OH*6KUvZ;R'
        'TQ0>xv8fnEh}yvAQ>M1~1gI@0fHX%iRz3(6*-KE?J~F6DJjUt=1*2y$Y6ORhSR87LU!2-v0n`>7joNYzn{p`2j!JE1qfuL<_#Mi01&Xw!7|S5me3wmv+G0Ra'
        'K{1v=tkf2tG_}PiL2W^0V~SBLSPDhFp-@{CX#P(zY6XW{Fvp>`phoWFQd{|dP+Rm{ZQFuc2*Q}UK#emnict=vH;icuwGDyHj?PQ&+p?uoLdIgZ9LYWd%JnE4'
        'w+PVSF-0JIt?ZV!(_z#htJCFE*trFjObEtmJjtQr6@}ljCcAtJ{1$^+pTXI>#i3#rhu})SCBfw%7Z|e^2DOGnFsg-h#^<lRQFm|Ulis~0Mx(ew_964pC@v9@'
        'kj12TZ+V9W4#$;%!5fw2@-Al-<C_rc2CjTGmWzJd4O}r4Z;mm$NWdoCC^T0>f@!Y7hl?9|YjymXv%_XZFH*O~i_%ZeZO6`0qf2GF$!Fgx55H~ReWiST_5Kg*'
        'b?br'
    ),
    'instances/I012/012_medium_5.json': (
        'c-q}t+is&U5Ph%Ie~5Uls(5Tj*nikBSXIa^Zfhxlh>-1WtN#0j+_*G$V{67`n-{>4;V_<=V;{`h_0?n&)s@u6I{GpB)f`SHZ~M*mjLx^M)0@-rI@6nN3u{|+'
        'S<6hbrg7i)esk6c`(Oml8A+^0;4&j%hr%y>p1IYExC{$Rtyba>R`@w9TpX-4o4ef=(YltkE^Ym0?-0AE?H;sy#{R?~pJXK~xm2~PnrAs&9{p@EPPe~<ndnt*'
        'y-}{3=39Uy>9wz9^T4+W<EQp#S!Y$JqoU^{@;$QXp<J#O+uP>Zvdq<@bMKC8Pv-9BS}k;;GFesnw_J4mKIwG*?6k+y(=N0r1ns5#;EKEBEp~aBl~t~)Oy|8D'
        'v<BK(Z6l?P#n$@Jc>bamebDU8zs|LF5D#pwpY>y%-Itr9kM^|F1%86m8VGu2a`BZjkGl^%Q*DYu7f)HOm#P<oO6D)}Zzs>A2f30Dx^CJ|aS|=%pX{-$mb*CY'
        'hM_KWt>q%yY_~n1^Bd>AVT7nvS!W$MZKSk+a@!ro%Y!OprOO`hx7M9QzG-ShRo=^cz1Sm~-a_0vE7xmPJnbt-r;mD8&s*NLmX&_e#kn)NTGzTbx}OhEABsS)'
        '>L2U4epPLa-2dKhKE=k2*q9xgFk_1i*b+x<V8jM?Y_S;|n;O6gM{wK-j(a<9hU7S5#3uY5ml(j!9KprD*<f*;KyqB-n+-O{nNl@&1UK_d2TK`YGbC_xf^-0m'
        'l&dL0K5(pVW#04vmVQmK&@qaXz^Ww-2yy}hQrIzXj_`>)*ILIYSc0cmzKbaaO=vmmO%yhCa|1eXMK>cDIB|wG;+#`tMS>M~6kH)<By=z(7(5y4oomkm#bm-5'
        'ch0j3Z>|s?apzi5fPyOo$3jQJ6#}c?fj3v!DoTun&YLU11D$hL%m}hVV2$s9f-7RQdPl((@ns{Z_TcWg+ams;Z84j+^(E4lC3+avAdP^HOw;8wl(c0TKVnf4'
        '1rsq-&dtXlZDG+Q#hhi1G<2kxv7|_4o<!M7kWw|MvXzcN*#fLwWhCqXSlSUI$OxnE#)Bzaae$c~qj>uP>8O>h7;9KUF<UVzTk}yUTL~6A3Z@u=vL!+&swB!5'
        'n!-S$Y{g%$Y}w)t>s2&Ra0SQ8S)kww0sp14l>}3^M1XonqHKvNR@{+rMT&)vf-3~p0umBsE16z2>2XuGV0^2#V)s>BB9ycR?y_63Ra?Sc1W89AZDHvQ6hwqJ'
        'E%4?c=B}kO7E0Q(WdlR<9L2l%QEOX931ke~7H40+YRhM-pa`aIL4c@Z6ck}Bb?K;AZHZB9TS+i&3r4MN36E7<;j}H=T#sX+BU!bDHBSz^YAYSJwlxo?ZGnfj'
        '<vh6iuHx4BTecMk6Sr)y8qj7HK*1J9-I7hmAa4n*VG51Bg%)`v@|N(Hw+7!UZtZQ<@f*&LiWR*`U1u*!KRwr-ZjLIQtG1ba_J#8Bi{{<8$=6r!{{Yq`>EZ'
    ),
    'instances/I013/013_medium_6.json': (
        'c-qZd*^Z(>6n*cc|H1HVI@H28|1e)L>5x*YwGssbIL>sZ|9!xXMXN?C_aeTC1zrw!JJg~0dVQJAoH7?GEu0^-U-i$~?CbPZ?NLcJ>dvpfi&*We5z>sPtQ4^#'
        '_26mjdw$mlxiLcT8S#xq=wn7GGg@JfT@R&3EBrAmgd44RH&*yPE8II<slVQjM>s_(N|l-7W)6ti(`FBvJ!8J&+bh|LTx?}2^ZHuOhdV!OjBfQgn{hs6<&A7t'
        'U)WnfUEUeriQ_m6qTn*V7G<2bT<okb$WO?eWwzaIs?#R%HcRBDb?%mH{mZ`>qL3Sv%2?#N`Ykpszt38s53XCJi7jnXjyCb-=VX7soZ?uAah4}Ck5$q+K~sZG'
        't~Qoh=C4~`&v<f>n=WW_=U;Sg+RJ-3i?#YF<3+YlyJ)W)ZQxf(je${*^dCMlusD0qGx<JERl15xwUwP5lp;BZzpXChEX7VNRauYGYqD>}pZFuox5qqer=dz!'
        'sl+DUSKl3<v-#kyeul_hR>mzjO{PS1yUl*SEM+Qkm34rBHSX;5P2C&vY#|nEb3)|4QLnRC6opJzr_RxeQOD|i%g50yS1Xm?+mpzmRO!Y2yubV01UlSt>Er6N'
        '4tdZX{+|CA8_{AT*4U^9n?Dd6)ncP&Y)p^M*I;7<u`w++W*^fKD5zWuj+?=GdT;@d<2>797y+AaTMPzl!~?2^z_uC;;Ha)ty@B9DgmM4_7a^1bV;XRDXalxp'
        '2V#+QLtRG*MoEM~^-8Q6!jyJ8bbKf}YmTtVyTQbdK@u#2stRkGU>12d7@ajy7|>BL-vtO&!N58S232qZRkIje!F{M3Vi%z*DAX-6wdM+H$U6>&4udPW3zT;h'
        'V?LqHyP;e`F}T9xP*s7!721w67#+r>f`d)5F}T8~P*s7!6&{1?C>UH3KGyG=AMcmV2JwxwMNHDxQ<N<_T-ov`pls=a6OE;8Szz<WQnqYne0&1R7GXfQwjM$?'
        'Kt**_X)Bn3v_%3Sa46DN02EdX3epN7;b_v9i5{SOFu@=QutsMuZJ8nqr9~5r=?a7Db>m7~;b_v9siANvSrCILwCygOgtX;9UD~pl>P<u13ZU+YF&=|x^Nx=u'
        'ZQ1m@a0=2EgL+6qF(wpRX)BzBwB<ti4udP03*|c>LGa~J5A*G%Ez|N5@^op-vk=~*DM(wvV>LTW+M?52wdD<885NDCZL#6lya{MqbjsQm)Pxj+iJ%;ZA#Hg;'
        'G=w5;5ul)AkPwN0qKd&mT8)8EVbvCgn(CoQTRzlO593KZb)kHRv91^Frgq#_ThoxXz(h-o#k~|v06~$qpw{*fjE5i$Oz=gKwp=K5DAHC4bwiB7723QbWHfEd'
        ')Q-Vsq9|mcyMZF^q}OeElMuHUSmt4<Tbw_A;T9c3FGpFp<$~1(##8fvO<CUZgU9OPp1#$4VX-o}mzS3~TQZh&5UPw1QmxiyE6`4^64?xs|GlEzf2H~Oa`NlT'
        '_dnL7>PG'
    ),
    'instances/I014/014_small_1.json': (
        'c-qxi(T=Jx5Pjcd|AFvq3~fc+`w#aEHm0f4)k%PoQrEj{{PzoJrJ(Ju23*${%1k?RoHISv?w+4K&sUN`R``Fs*Xq^tc85plfw;5=qtkmqVN+U2V*#NU1yoHt'
        '*!H7~LD2VtM9v`iEC{|71ZybOV_whj3&j)&*SB=TcjIz;$vK*wNtSZOWrgQB-TzzV3ChngjQ`2YZzS@{JZ>9vRv{jT+PG$l%F@&rblw9de<{*DDHFyt6){hY'
        'tVUrbdi8=8Jb{c;CMCSH#HgBQFgZJo@UcE~9ieV1DrC$hg}Al8X{RO<?ktbDJZWcbx`kL*6>E4?bRjlbJL73!CilEh59gx+W_Ga2O_o8nq6$*pB8szk%RY?#'
        ';4fLumY_cBPS(bh{iAO}rZrimXQ~~LfdZD$P5Jz?V#cUjah?lBjnoa_%_7^d%fpgqOoC{^*)>J#%1X5%q*$;8B!}F=7>6w{D+->i4%@}3d@JhZ$hB2SSV4Bl'
        '6Z1krri+TY?qmPAghmSxeAYyo=KbhPY{-fYxv^n8wwVQ6bR{-y#fIJ3h#eaWEa32!;K;3{Itmx{MCxP!Qqi<0R>J{U#mEAVTnTP^E32-Sn^?e2uLKv}N~^1K'
        'eF@2I2wG>~s$BCj*TV+zna(4Z&i{za<LhNUx|ht8Un=vYr?w^o2!c&XXZMnMSK-2*3O9(%+gP34OXgiakhZ=0@(40ddIC3u%#&aMna7WJoOd-(Pe+6yj`MwC'
        '8${=OYHKpUU$pQy%KXbC$h=KSQSb;lZ#&K-^aw&9^|V{>dY<o;?vm1X?sUq48?JA!3_<s|3>4jRSgn<T)t3<S#*Cb|m#urw`qJ|GY5yN>2Tp7'
    ),
    'instances/I015/015_small_2.json': (
        'c-qZb?T(@_6#YNRyaVC4F|-BLd53+1jcKZMoSX2KQrF!vzWaj6r_d2n6#r0e%kANu-X4(i`<r2yQZNV;^TYU^of^hDKcqe2rBQ29o+lKJX#`ghh$N$cvSE4b'
        'vgk~L?vkLcBr9bSe3yiDB|&Rt7V;PrTwuu#+v^B3kxW9Q;z~_|`tH=I@6p6euz*W0GCa58=C5oXEB)QlnBP3TqbSb8%VscU8RDf=1izT1A`Ml6V%{8+xsQU_'
        'Pbc(f5P96M%~~VIF0S6Og!>S3%7lPF%&)O#)F@w<Ewm|{_$J}DNOoPLG!h;c6ud^NYJFBotCd1piM$i{n^17a_0<|dt?QF7_>^=P9m6JyvQY<Q7*5gLE?zKl'
        'RgP@kg*b*Gga;}i;0?t&^G@tvtxC*2i`gDz7Q^NG3D{ry8HwPkdfMX_9T0*9=F?+(Z16)C%2rz?9!HYarmhxFO`4u&Td_S4nSiJP=UkE0-sQ5&648$Bz|ZHl'
        'me^_ZvLxZ*A+Ng{^Np<CnXl1EzyZRp9*-vy!h%%P?!FaLS62exyxJx5-(~S5Hq?s^sj=bV*j59v;a+T5jg2U<VNJx5v7#!7vwN^P1F_jth^mV?X988RrHMIr'
        'ic+;T)x&D6tg3o&d%(E^!L28dl@LwLZ6+vIVrc@0tO?4smpVKY9hyK`8$X1uI@uP@3h|wRBb9-_#J?5#;2Hb3t!Yb`!oM9&MK{{M$#CAt9PGRAp=>h)`$ij0'
        'D{d0|?gO`;fqi45N!F*@H<`12lUdj|)}-q+_H8{>62t5p&+q+vgnuLSECVOQU%=;J;A>60=@bU;y!!o{jChN5=WO7E%fX#MR*W?1`cwzE=j`CfdX|MNp3JbL'
        '3*C4RA48rqYY%sR^zhc->uJ6tFFqvHtlB&=ko3gi@Fi<dO#vRS!btf=s`2gW`XTE5?eZUh(ryO'
    ),
    'instances/I016/016_small_3.json': (
        'c-qxk>yDx@6#hTSyaVC4G4_I&eTRL5jUiP!P7?%E>bf(=cV8|dg`r((T88xxhtqQSIJbTluCFhi=L=3)lKDTpU&X2CU8_Sr!lGQem_5$3kezc4Y&0wtBxInN'
        'R_SiDUL)X(5!7b{=&iu#tU$dL^rV&5-AZxTmNWcJ5W!NNv-DojKb;=6b`*cbdLo=0si3?-d!O$AES;SH?q>W?nm=!PD%A6~@<fW~nFqD<orsX<szy<xsxbNc'
        '^mvN%8%E(Vjc6?0RdU<o>K(~w%n}+B&e?AgOFs3abODVBC2?Iz+uB;0!(qxJ%0m{lY&H2SUH_0!$53>kaT|*?w@>O^pS`m;5$@7+(nj$RWI&!5)Z%vbtus4M'
        '!Ouy;l0zuik+wokNpv9}Qpxyxaw2;sKFYeQl}GX?d`tPU40}GZtOr=a1S4^H&W|nspxKjBH(vCVickX4<WO_b6Jj@vdzui=(iX;R<GF5YEb5J?JF;VO1!FOX'
        'L2Hy`8BGpVHA>-VS?#x6YE#Y*Ea@AGXeL-vdm40y@8#7ul(A3R^quN=oBb0TP+|jmY)Fj_E3hpGVuMO-&=}iFfo(Mq8&YCJdTdyYZEeYK*fihpaKE8}*aFjh'
        'gPK}E3UGKJxTS-HgMk8EFc93zLB^qlrIcHnrkp0MaAB#(Z5-sBGOR;A2NtGDr;97JwLAa^S%<NuCJdly+989Q7>o{?=AACG$X4EA2YH8=mX-++ILN!;Io~xW'
        '+gfZ8f1!;)M;pI|HEKKnZH31HYYZ%5bHN&IF*6se5nAFG*ufGG;FM{jt!CwdHiC@;+-3^25nBT1f;NJ{(!YUGX(OHlZB$jndeXFUJsNG)MRske54)j_w)Q>D'
        'X`^n#2u_+d;-}CJqmA&t+HHikx|V~M8ccY%QPocYm;iAEs-954xN}b(4JbDri#cKg=C~Y-Ibs8fF*vL)s3TljitDI5j-ydW-9|FD6<2fasM|KP#(!LJN3^lk'
        'iOtEQZhf@}4>?$3k*%V2v*~E-4a>Njj-Al<(Z|kv?A+j)*01p;mgrvy6XAuj!@H0?>2ns*Mh&zdgtR^#DZc}GeYyPw<;2-6'
    ),
    'instances/I017/017_small_4.json': (
        'c-qZc+is&U5Ph%Ie?UA(6~1uWf7mZrMV1rX)DnTnIGb&&{`(RVu8G}%Y)W1*V=_6OIWs;GKA)c)$CZNetZ;uhf6k|l^LaUxGdwA+-l{n-2tSq<*jjilDdC_r'
        'f{X2Ib=L{Faf0tTiL_4OjT3aw3G}pH&|~X?^@7fab#;YXNGf@*i<LeI`qk-CYiIE-)&muE&m<FPwAahs-)9tF`MJ7rKUlfm{BVZ;5{6#fvma<>$1(P6`x})+'
        'l-AZzW4j=8xB32%mOq=2eV(wi^V^-^HQ(OQf~7oTgbKm`(zFv<r<0br8NrrF@EWjn?X2Q4$wk5h;YrU`%i+%Vn-Ll~N=__QL1}5*@@NR8c;l~<Z1Q8)N6`$r'
        'fE>rKhwIf3TnS)v>0lY+m}NZM5y|(gmvTmv6MgTLlDnk`y5;h{s=nH|r~k-nF7{R0%bB2_;2D>krsP;2djUeL2S>w%u|qCN2Sno$wA6WEILzagWmNFIhw-xw'
        '-LOBNt4`z_y5Z>shW7&f-YhK&mhCPz*~v%G>wV9aH5YuxvwJfMD<seANQ2?@wY+-WukL~TgSFk~^7&eQiw!8T0X;UP#ugaD29?;L9vfC;11fO-NN`9A4owGV'
        'C~(*U;bKGB{HcV4nz%&@aKT7$fd$4vtN<5|1Q%Lh91IoU@JMix1<Dz#)p#oBbdfXGfjtYPLy;+Tzyj-VXsBKRoJu=gW_?q!Ll$_4Ozo}!PvxCv>&MtoKLNf4'
        '-ud1`ylYR^^{_>JqZ@%vH~xrh)Nxx8fM_n+h{r1ov;^6R41u#D8<C-!!xjjq+K1w~WTU280aMD%iflxN#E%u(7#K=xWPx%ZHUuuVz&T~)!bQkN-w^5S$VOml'
        '_nIsl;e=bMXg1lX;T<w{qi07pB10u>MK<F2p_&~h8{zUEH^T7}V>aCg$Lq#uF5QU6W5WxOjSv{R3%8*gRqYCZB|L9bl>_jWpd6v0yxLHXN`(<ESvihoU2K7M'
        'N`c|eCLPg)#0HCyj>eu#%_<#(*`%Xx@5iP#e{7-KVPm~`UhOz&Dfh(V;BV~G;gQw<;&(Knd!k&D6XUx#*$Jg9c*0sU`0kaE;VUH7%OKBBU;hD=k=wc'
    ),
    'instances/I018/018_small_5.json': (
        'c-rMz?T(@_6#YNRyaVC4F|>Rr`wsgA8`D(j=uP-asq5|--+e)Z0%JRB+8LAe59PMp9`3pK9+2bfi{rS0Q^+g#hx4mBb(~{+sAnLlt=_CZuL$gG3zilr1SNoK'
        'BWi7@*;Oa#gA;VkNvL&#Z$uJlz4*65!OM%6=CC@ia4SIt6uMaHgP^}VJ?f8WO3G=*1mg{!%X0T;vyWH*E^gd+R^L%kHs(1B7Qx6~(gyTAKyepIcSi-`wY6Wk'
        'YfhSRi_F~=S((<`CL}8omJaqFgr~oHO)Hi{&Isike$#XiJ7+*&)Q`}jAL6(jtvYAtOeF<R7$=a7T*)kzY)be3#8Gl!sS3)q>(S);Y6owEtc!g<M$r$3fSfL^'
        'r32;4_~w=211l$Y!S{I%`IZRC*objPlLP%bG;L@}Hy|1t?o%tHf5=<Gvoq`UOh=*%IS8OB+1JNWd}Qri9ZgwcWg*C5>)sEN7paC*#x^Xc9EuT~qYTot*ERLU'
        'i#1(C+V1VmaX6Z#RmJjcTYZDbkGx*@e6|)Gwvb<&NmwNy?}Cb_)0aXTb+WFX!8?<^qWzs_pJGEwY)FsIS7Sp8Y{8w_uo4@79GePUbSF690;vl_qy{!f4HV$Q'
        'JHdq(SjC>9l#3o^6=@>3G?a3SM`_ih9Eug-@SWh6HfY6$z{M7d6)z2eL!Jd*ea}$RA!LDAe{oYYkteHeC=q`UaHJFPZ_#f}Q^2O^v5-5V0^9Nl^gA|$&4zrN'
        'id$f#&tpT+7B=KtDMDW+-@3^8hG?}S-zpJ`pFzF@L*QZ?4cM4KdKR9xmGT`vg?!&e?0xc$pYQ$KzhA$R_XIECzM;CaA>iS63%I5yM5ajn?_R*s!c^!Y3&n~|'
        '6@(25$EI4n6$y_Fm8%sAH$|%z30M9<fY4KDc=Yfq_~h^P+TWga9})&q?H(uya$vCCi2+oXL&BsPefCjm`Vs5=IqLQ0^bd4caG?'
    ),
    'instances/I019/019_small_6.json': (
        'c-qZb?XIFQ5dD9X`woQP#yAB;?>p=hY)n(7S0~}al)CO-<GU}2@+DL;t?D1jv`i0kW_nsVe12G#Ed|3kwZE+2`K@Igic8jmL1vwd%KMb!F0+uzf{A1lAu~c@'
        'JB~V?z?Bo|axzsqA$KD2m0q0tpb+QmCBH0ABkWW%iHRy!>L94!PL28+&6WukamhuF=RDm0mCrNDerGrK56|8x+2-c41CH0QZ&?m{?09}@-!Mr<W_3$Lev`Kg'
        'WcDhFwqZ7HK%*q!VQubOc*>`jEaf4_oH8Ns4-0FtvugDDWea9ylek4|adCFaRGNr@3yML*Rh6X`o0WT~<tW(mun$Vt^U!)e-Qc&R%VZZfQIw53Aj|SD&Bf@('
        '$l2W^@Av7KBU^7Fc5#gHno5j#gK^G+J^NQTt=N{WQ06vLrdGuM((gn>C)V@oy>wuV5?M%h*|ia$s`fftZI<{pk+e2-=?AKZ`kHOVRy<|`lLnka6{PlBm)Dm_'
        'mTZY(G52IlyhbleQy#C2>Z?V*;kDcI$(jgUW8Bpf@Kj=a398fXJ{M9~SBgKpT1AWBadZ<K^kM@wHZmL=8HkPaVj~a7&F#VF4#eg>$|>|?^E6>|ALUdLHy}OW'
        '{DI&+1EhklDdVOFDiw64oNu61VXleRnE_f!U*x=j;O39gs)!r`T`Ta!K)E`giB|vv#5&$xv8!$tmu7|dO20v+-!GAG#Zuo#kMjodJ=2ufCgdCX_7<~e={Fg!'
        '-}7hbw`!r+m2pP&TbBw=O_ZvqNrij^>pUTvXf>hVj;@@W8`zc+UDf)yeyesDb4}}<8U1$eirp~%ChvFtRuQBtdkiFxs|lM40iVBGzhU^s$9-r0hRHi0z-P}A'
        'a8>B0uRef3BXUL#;JW^0G;#o+>XJwk0^Ym#c@F{aBNpJMg17!$&m8Xf<ugJ}sO>#NN%tJr8(G6@3k-N=hFhPc+MlpaAEQ1$j{gDG<#0{'
    ),
    'solutions/I001/001_04_sample_instance.json': (
        'c-rk+O>gA38NLU|e-P$8Yx7ed$+hUIhobFmXCY7|HD;=jR7qp6yU3yKr9s-FK(9s7G>7I8An3U$`e(WyKcg=tk3@OKW6x?F8yg$D7?C1hK78MYeECRv_3=lZ'
        'H>(@btn1k)-YnIkHc6)AylCRGD$aEt7iD8sBAd<Iwng%pmW?^r&>RzVLId92NQ!l?pfX=)Sy!_Z<){p1bR)nz)IPU0p7*Nzft$wmMf1Kas>+<hsC`rWhv&m}'
        '=v-s&6bRW|zZlFZU5ct%S9)xax<-&&2waP-x7b~LKHmu+-vZxv2XKcb?$9K-JN`XRa0}7h@RQrz@A@CRV-t65dO!g7xxqEL6#@IxnV;2C=b|!2To>88F-2bQ'
        'BG`zyi1fs5Z<eC2b-vV9EQ`9aEigNA8x*CkL{s$l89#B!TGwWouXNtj<LSK`F5OW^RBvys3T1)Ke*BZ4&&GFZU7Z`Lx4T>j(~L;h)>fu9#D~hy=Xb$_kA;UH'
        '2M^he=SM&L#l!fA9_}B!6A#&m2S<kjV#fl+j^iMHEIjl$c>KfhkOKmCFrMI8cy{{-lS2W8-=Bka<b$-RR^r-beLcmGu6NkT3Zbrbf9^sVdum)lL*d2zhW=wp'
        'j{}JD9SrOPfL#Q;5@yxx%Oyo+mL}i!zS4DL^47E4Tyc}|we_La)uz+6mE1>ad&Ty2vQhB&2i)Xvn1l>^xo=kXB)W4XeZHMsx7>aGMAZGUam9=IEfz4^GC>bD'
        'L8qhO(@{+K1-ac9Zt=xk_Mjog<UM2TZ-F8Y;N4&{3NoE(giJ><-52C`U))5K9Xkc+4x=_4ak$fMH&&=L)ml3v&U953?H=^pg*p>i77r);WmT-p8V>O1y4q=_'
        'mT=0qDX<r+p1RD%%E;Oix$@4mP#5B|{?toNRX3hE7ba_)U1i9&l}(B!U!K}D=vhn99)Nf~5U)*J)<|v|?U}sMwsuH}pSE??N-HB8{R}qkqVd|r;UyvyxzrsV'
        'DM}$>FgwD9Hp{a{D{qiFo0$zOu~$m=uzZse9O)!{t4<<(zfOuy_~Xz?<VeRRe7G>d_bE(%XhMlRm{1~*Oem2jp|lszkq8~$uW<VSbkdkX(Wu1k(0}aVv9;h~'
        'RT4S2N($~mzaBQ;2b<gsn;si>_$b63oqX60r=R=LboD`}qu|p~O!oyr?|tsSM|nsd155byCjh~H#D`56m~^_pWYYyEeG-_DT43Tk2~5sz5tsy_y#f;qJn9#5'
        'M-!Nb1M-gq=z~?5_^~NWb|gSQFo}8i%hTX~AL6+0cD`qki65)T<k#MQjf(u>w{dtpQOpk3spFEn$R0vy;-f3g=y*zVAMWTz+}C3KUcjGTBz_n#60gzZ!x5X9'
        'JiUy3dKvko6(?y$vi(u#F2C>e`3`^2<e8SgY#Y*k6Nao+0TLB=Q-uf^6|c*(JHc<5JE+sR(y~~U>!!8ie(LN-$2zl*(5bZv{!&I-iR#(@nYMG7Z+rGMf&5xs'
        '_TiFe1^mptb#8vO)}9ts2F`3Y_vb^*PHoJ<cy4cr&OAf}Y`LNG`aIc%Ywo3M0IOe?Fu$$Xba8>{Ea61ZoUQEKuHb9Sm}hlUl*3HD&4=R8O5gxs6qP*lE}*Ap'
        'R`$DbAe{%NX#fEruZWZv-ZCqIHQv=H<)*pxWG2k&>f3UdQfiiPu28WZDbCEwG;s}a$lIeO^-&kina)HBOxWCu<+`e1jxqdi&jsiNA<TTvq9_U}_9IL~)(=uQ'
        'l>k@8Lww?D?efgz5cjw~6NLNL6ACemaL9e(>kuKLh)yv_m{6uTPpF7+N{I{z#t~N`7m7g#ooGckK|*ZK@Uuq0bj;!qDTXnLIOc&01Cerui4GZfH^Grg63(L_'
        'phSd{k}!-k)}ha6m?lcoFzC(JMF#PAEF&#Y5GfuKqPPyE1_uzpg%TAeuqHSWDnyv3L5fo)G@&$Lgh6klQ^t62xzguGUpSVDP81Dc(l|gV5h+U}<a3M_=0ehh'
        'Am0yh8XzWuG)*Mu0TCKp70M{3zGGQ}#2M@kkB8p;>$mUz`St(){q@_w|7Njx_uoIi`|1yG|McDKfBbH-c>SNhy#C^kZ@>8co4<a$Sp3umV6k}f%~!Ag_GQ;?'
        'u|PcTym3-q9@7)kky%Zb#RL87D}<OU1qAhd6f((pioysbns6LNJd_OTB@@K=fpZM&glV4op&&{nk)I$H&c+YgW<rUw8L@#!6lN=wL`jH!1tCi*ra}rzvGhg4'
        '5mLg(A&Yz*CB8xuk${sVl@SBS;DHV6yj_^x{^|}PfwKW%*P%qIPJBXW8Ug<?VF6%=7*M4d3WG!h0%;_e<XVR`z(GJFGEjN{!nY01D%~l~e$UQ<q3xDpe%)?|'
        'aZ$x07ujWFWUOCmxxUIHZrZTBVQkl9n}fyDZupk#b~bLLPe&U@*YxDG8te^B9vWE3#Jkhfc+2WGslX3{2m&2Ne&kcUdHyqlO|VEzd_@^+be!Ni-2JdCQI@dd'
        '#(>VGrXRZ9*gyUV{{0_7JhV&'
    ),
    'solutions/I002/002_large_1.json': (
        'c-rlqOONA7a>wrr>~|3ATvMIzhxfYh$p>S-x9NdENmMo0DoK`9HPasK!S=-qKVZOD!|-|!_Q8PRvtjtlcpe|al&V`ISyYOV5h=2Id$5Zx>XH02GBP4FNagR_'
        'pZ;Vty4mis-Q)J=4@NihJlhtNMLu4xcH{MC^^`BitM#sU$QC!ZhtIAizsje(;wdjb&b_dAmOHDT-<zx+m$UNq<>O-U{K|c{t{s;x<-4prLHX*J`&UMzZ=e4u'
        '-z@guWw*!UY_lnz$`c<yy8n;gp8j@~zqzg)2vI%ol>=!i2TE2BH2e7XS0@Rxe4TA}kDI(MqWV3~st2}uVpTnHRk*AwS5@U&992C3@$1`GGx1Ais;R1;PE;)*'
        's}hx{nWK78ZNQlBhT>IA34XR$>{)wM8!*)djPGVCaluk`Rn-fX`kZl8RlKem)Kv9afJ=$$7bQDuoN9+@ezuRQ(rrhdl9wz+Y@F(W1q?o7<5Uki`joz4sd|*D'
        'sj8mNRIkKTCE98OuG)YX083SSLRBrL_1SLWHG5QLR2%TRo2ASpOI=0cMN4%KebqBpyTw%-@YM#q>t-o+!BW?ec-c~2qjPO^S7lTi@byf}yP3*fFqO7vM|<^r'
        't~Qsb3ih@ptJ(tRvb(Y326*k<wLH#hGahcbnaf=;S6!Gs=Q4E*nVPOzH`eDK91z+YIpM5{c+GhOeO0q1?-<?v1$&V=QT3=c1>wR23`XKcwX;_n;j-&=^y0Lg'
        '@qmJwZEBNuUYjTKT4Lq3`8$V9;4gS=z#z5DsLkVfEj04ZGx>{C`Gyy}fI1d1R;?9PUppy)>FU1AYyBg1z*zQt-__=fT)&uH?EiU|cC(%4%WPAu#@p56aaXLC'
        '+qSi2ZJDZ^y{jm@S!dgAzP!&j<LPR<+ke7(eOLLwYMpPg-Rk(hcE0*{`Ss#{`H(Mn+q!MOJ^fidO>J3wc<W&`+bg^I!$10yoBBK3eDhRH^Os-wIxBXy<;>yL'
        'O>t;QnA5AjzU?B2rxkRHwOs`XDnYzmk(5wHvR%>7fAPz+ig>%CRzVu7N5S>TlzKE=k4mY>!1b_{dMw<d+x<tjk9iIi<lqJp00VKbg*=soRJ(=1L5Q=oioh1)'
        'oJx=;5+vYG<RDJOz=|T`v`;zixq|nZ01SL(!HP7MBHOMA-f0oRS|{x^o3_*7f+C_dXGy~~_f$4&kB(e`Cyk6s5s@2-h<Gg_Ngq7X7lKNWrs_0FrHE6lJycpn'
        'a5svWTl1ug4`I?eHe8U6Fj3MJA{^XA3X)~viagv#7GNR)&ij&4*~quA^1*W>$s_zoCY{krL1iQ&&z6!((3xrxyfzb23~A0eiER`SvQ65t77?;Fr057PKuAla'
        'h*SBIOKT&z8~L;*f_Iu?12d80X-xzd6cMi>Lm!^_m84Q6h$?GJrBwtskxtub5d+PnH4!{IDmyquE^V*D-6&#;%|+7bqmBsJHmPUpm^rpeTFcUc%1BiA9(2t8'
        'Mw`}1ipofaX#8tUrN|N81dRyV4zTEl3$j##hzd2@Q3>Ki1xW4Fnh0K`HH=CTRb}09Dn)`ykw~iu{=7lNBs=MiN290&X`*m#G?gMtG!-!sHy*i5+G{a|?6iL5'
        'sCtbm?Hf;}h$!vbm<L55cW2=@`7NiDL>04b#M2^zC!N#Uh-tP+dtco~6thLzC$nrsHCrUTC2CFL5eHWk^MD`ZX)y)PZq|`WIuioml02EDGqVzKq;!l-5+|~f'
        '<AdusClXr;Jm8#6Y^189mS057SDS~d@sor7f3=@E^!0a(-o+}LHKcx7z3h5KZ3N54vl5NN;L+*etJ_Yet{=HT+x0+M??u+(yee>}`cdN^f8))1JJk?$_S7QO'
        'UfuRKaFy_D4t+n=kBy;Y!JW(ko!n@=QOHyw>lko9*HcjAIe<n-H<nfnVHSMZDsWV9TL#|aT{>C@P8ICh#(ckV&0KXjw+8fI;HW9H!<lU`iiHMN=%~8Z={T}<'
        'pgGswAk~r8_OrarF7%_b)uy;FmM@pyvwXWNmWS;1vYJx;sb6D~HGABA{8HncV>W!5;EzdrpM6x9G=G#WL$cL**_K+i0LkW&vYStmRdn-6;RYmJg@o(#!kbHC'
        'yuo3*bx5}f=$6#FHAuGz>6YhpH=hZ_>$V`>EYiW759?HPH(e-=qwq)vSAtx)rt|PX0B=4<QVl6rv3P9eX+GO=?U15kGbSUC;rc2uT+4n99*ij>O80d<T*ew)'
        '_bgmQ3OBlE7mtl8#`T--V|6!g30!+V8ygFqA$JsemGy(y15Q4Hky+o`rw0$0krQ#wOwTbzM4R09?BubdlMB|f^4Mh?r(gf5aIwEwKIO~ZYV$r+ZQ1Xf+j^$_'
        '>E-S~FUm(R3qyz6S^b5tZZEXZm^mB@fzT%8izWoL35QnExbYvOLf}<MhE~z|DOi*Wi&oKCz}9XOb!|f7Rp2i~<9kF)v@MKAt1u3&!s1m}i&o+ABh@Liiux{s'
        'kzuPPdV+Ou3LXBUj_To8U9#>eJBi5b#5F!WS$twJXcfZaL$dgE6N9{dV$gUM8gEXGpD-AFFf<acf*>*ARak>h40ykAc<*%hc;WH!qPfzH%TAggI}zv*_+H^c'
        'r_7QvGE3q^vcNk%fqA7$k)9+zJt=&80;}+76`H5WaNyj6FAq?pCxdUo<D)wNRB{V`&fzsWq<c${;Rx1W?4@%taApxnG8|ZkB(R6%7j+=Aq>5cj;^Vr&$1>qk'
        'tR*!xO>%sW6KE9*zq(g=TeOt-`pC5S61X-gmZJi{9F_PwCA3E@-odTHH-VpxI`fIFB|Y9dy-Sks;cejSJ|wkcL6EBjepcI-@8NR>L!iT^T%GI4d56G9c0o|L'
        '#n-SUzE-JBio0>2Os)kdO8k_zWo@nTrC*J&+Zt#S9^Hg{=~@<FJq9<S(HGLPFt!AV(tz8L1UfXnjh5$29JmdG*U_@b2kVe{4{J-da2*b>LlM|RUG_0V(l?Pw'
        'Uk~9?q88IA{1P3k0zcFJe3vx1I0iq&gI@z#e7Vx%tCa)~@i_dQMUP*Gd5N#wGM(g!Cf3UnO@g4J&Iwl71W$<(JTcRj<iHgNMQ|TpIRYJ*D-P!pcFSYZPuZfF'
        'eazOCEdKng^&W7$+dSr#Gv4Hz&Fb&~_Lo(yH`!t_K7m>9H>=0>c064@<(t-4w$s)6u=&fbc*u9zWRZ_%@0Zy_G2M=`<!tmW&t_j|@3%i2&5O-;H_D!}VsZG`'
        'hrMAApW5#RQ!MY_?Du~e?OQ58UkVu=g^Uh+sO%eA7Q1{@EO+_-)zeNeKRdj(dB|r)w#&bm<?GdMbeN`$CfOoePV;9y(`=nh%aiTT@O56?zuV=r(TP&~@ybqf'
        'q9f>b|3kTR1mPOy)_H!%gPdETtgDf5o1j~x#T^?4=#~>vT=~GLpdu|*7QWS+Oxt5rm|M6Ws;zK!T5ReyIJfFmaBd9|(#cT?qT+BxFal&!G*D{JZ3KCjr^P3c'
        'fo|a@azvZpayc|OF&XGq6M-D*K)0G|`eD)%N+T4Jk#4DW3FdBS>|LLly$g=mpGmiu6^X=L+2N6H;fhq+UW;JwMoh2W>mc3o&!pQ+OAteZb%-I|g0PA3Wi?C7'
        '-h~T_m|-WyOvsp02=9Y)OU5aKD^gS=O{T@%lJQBw34{)F%c+pkc3^-~I?62-5im98Hi9h4hDMd;L*wp>!O=ivVuovvm|HTctR7si{oZkI;X}<0O^~PJZc3t>'
        'x{jD%bD0*G$`iAI1sUcxD9NP76U(6y__Rul1cNIY9Da+Ab8CnSM|7ZDH8jvI)$I`N2ZxqqLxTa+fo_T1=o9ALw)?e)<3Lqf@-BSIPY1fyJ%Vmw=uL3uH#RNB'
        'HNr?P!bmEuks@NYNctp%jhSgDEoEDt8kh?1HY>>Rq=x8zsFh@rs3s&)q}!xbwkXi8P3uZAk=wlz(yb(7xDt|X$t3y2JYYC5l@4@!CMbcYZiJv)G90iN9u8Pu'
        'k-d8*(yci2cbCuCUXLK%s?JExAoNs%*{d!{9<3iXN=hQg;}viqr~~kQn<p1oBIpIWaEJ-o_$>UwLr1Lhk%M1z!?o%i&{%9W>Mo7xss~?m*x-#~VdGJZ#)l>N'
        '%4v=m+RH?U@ESzoD)``TP@8q|&<A~?3w$=@tFkk2*MKb^9Gs2CF%N$D#ekq8-||ST961fI)8q(^BcdnB!ic@GNFUcPXjsGoWED9V)Psb_BIShbmvF`-4IU!M'
        '>T4KW(Gz5^qB|BfOwVDpSFyJyXC}I<pa<!769(`Q_m&<sd>uzIe82-U1T&T7k&rNi2Rz)+qaNK=<|xMY8w#Vbw|>B(P)A{JV?zo|co0d=1Cv?ZufbzOVSv{='
        'Xk4%Bc`_Tl=y3zKcfe14-^g_yIhjo${5k}1&cuLSJS3bma+6<Y!4^_J=yc!Q9QF11ieNpjA)-w#RZ5fh2c*XD%}uaJ9RVcZGmrYz#4xa<cuGMU9yNI5_#`{v'
        '_raq!cop~!OD%ri)E3SQcq`i^NNcEyp=@RA2)2-A1Y6mr0c#V&(8O!bvcrIT<72wO!$1fyJfGp-l_u~3MB|ZHgXM#Rvn)QQTl|c};xU^JzimB1mUZ~S?g=(X'
        '=L8$Zb4##Mdm1n|VU~>ra|;6GC;<~24>J6W)vko(B(P7g3cM{08w5Sf;G4h$E-e98dl+zUJkNw8J@Fx|BNOq#;mcV`!08kNp_$-|PhEJSJ@CN=J~c?5B29vu'
        'z*puJKB8)TK}+NPRhty>F|Z1JM5S28;j3Aer^vJtUvA|+lv~XpGVP~B<|ZfyQc$(|r%ly{XX`;ywcQZz&<+HuZSku~hF*kGtZDJ)B&e5aKZs>9J{nT2tnsd8'
        '@hT|L-U8o*N`dx<+QK<>kF+e#HGXAn2v*jbU}a4K7&ioS2Jp3Tf@^6h=~IBt!S)aY_K*ZRTCyuxhav#3tIG+Y2S_=`r))uRV?d_3F`)596N0&i#;@{!f9D?f'
        'd6>nAp%&1&#!nm!zN&BWk9JvnNgkf{1wqy)$k>b^GqhxV_{@R89vr`JYNMqag8K_#9THz2<OCU|jg}7AK{5NdT#5foOCJ_3op+(73#Is-v>{r$ltSFu04?1*'
        'HWXTV`&Q2i4hBw3OXpO$bSewMcU6s`7l@=R=ZGy;6JszE6Yk+#Di4grM+QunMEj|e0n@2~Jf2Dr6-9{-m~MImru(Gho{NEzT<L)6R9tB_Fo-jch}9}7u!x(q'
        'AXj+ypyQ=eAxr3Z=~Vl=M*-8*;>pQ)=|p3nj+aiw2T09Jhp#^9c<GwTMiH}Xo)irxG?k6W2=1>1m`-J)9(n0hf+FH|QpQXSEgiJsJ$zjq!%I&Ln3Sn$j@Kck'
        'r^Vc>p)v31km*D~x75URILwufm@cRQ<u0)zIOpD{RWv+gdW0gLR#A`4bWT+3qhqEEqQOtcOs9ff>%^VbA2FRuP-0+u#K?aw#Pr}i1X5d*WXN<l#9b5hn&xR0'
        '!LzIuREjtiRyyX6V_G`7N{rtm<E6uUjc9?bBg)uZryc!dymUuY?xO>yE246r_Cr%d2TZ4;f%CM2A_(rU1(+Tj{4VL>rz56QEoV&(csFgu&loBrNh%}Rw2I(<'
        '<fsHWqA6q)FFh?%I_6oCq!TvF$rL#%IC(@VTO_?}WMk&pCTYDt3YV_ZO44-BO%#)&c<E^$@Uw~W&2XYLAupZENOZV#syPWEFI^3fmrm4ggt&B~0Pq@U>Ebs2'
        'b<AftF)h7GScV)%0MmVlTHRPPH4haWm~J}Lz)c7q-GowiII{;(m79n4lQ&WuH(;wXnj`R4H~KHw*^NhPnmldW;p7(x=_=%UjRI?99w@t9I}3Rb53<Tb2yX{I'
        'wF@D;8{X7-0;Tczhm_!xhc2Z_RF^>$S@8I7+8l8hfvOLM3?GVu%?p=Tz@~@rwd8EiZnIlFe2VpqhLh3MEOG=nA#E}woZeSpsN+}$x$r$R$VKGfl=MK=Zoi=D'
        'W^xgrkh6Xv&9PuO#rq|}#*#_<rq##B6eau4Kd}s3)ibnFM0$$m<mpFU#l<zb!6`i@B;1qxIBamT$iW#9F7;K?Ppony$(3IRVr$gv%s*E4n}1>*#p<3NC3d3X'
        'c+b%=nprPiXWn#%Ja1C2lmp7W?l-20NcejKptruxLOE2MxQfZ+QRJ39tgx$0vO>!Fb)-idJy4$@@Rt5y<a!90)Fd!+@J6qLfRR&RQt^0)G^AB9j2us<Qh30Q'
        '!ZWrs-oZ5<7G`t`zzzY79L(tXRAA&o#(=|h3=#uA5Ck`VvuNQ{U{XIB1UJEk>R=Um5C}OuPERM<86Lc$I^Gs72yQTW4Uf}vc<-dZq$Yv4fw5^~APH``Byc!-'
        'ZIC2zj>q%~d?+Izt*3#B6QnrVLyE%(ku;!H0zN5t`Gj9qw~$M~lvI3vGCsxfiC=&Dlm_GdS{dAfNpS=zUl6RV3Cdt?gi^v(tLWCW;8e>}R4Ru-69<E_hKlEs'
        '_*AR#sg{6oYI;~r;wd`@ufpO%losz=7GJ<}_}P7$)g%E5984Gei~_GG>*1on;W`G10w=gZO2A2%F2$;r<L{+O{Jk`ePjVce<X8{uNsU+G(YCPoyPFo@Bi5&='
        '{eqjo_lU#ad-poU!kG85FlI7IzJ@Q*33Rl8Fd0Ffgy&j(@Zto?pbdmcxImA^PAmMaEQP<7rSN3}g<m;nmEz{2!QWie_+)GF$rikp!$Xc+7Nri)j5hdnE%-tl'
        '`a)U?*%n{OcKCel@$hSK6B2EUwtVdfa;*oq(URjRp3d?V3v75<UJwYe_?~HbM3z(B0(S%@2e7M3f!EQJrNJH3lBVH02t2i=dh9-PxChPQ{xF?8*#FsRt#)s<'
        'd5gVortk9UpB_Fa>~TGPGs`!nl-c<CTFWjdX5+{8`U5EO<7hsyzsH+=x_VeY?hY++FYKM=?)cpAsf+d&J$BQZeY>U6X2o<*03Yp}SmgT)xqWHgH<O~Y!TV#M'
        'P2a7`e{M&Q%i_--^HH8{7NtdZAK$+{b=;eM$CZsQ_its-&6nL$wpHz~(ec+8&wX|~nm?9e^KaJWCBEpO=guiF=YF**cJChc*Y-hvzIU51w!78(bfu$to^6Zr'
        'k1y7xBa|Am&Gg;q>++kU;$gj6J(Zp}`uQ(@S&Aq{e(<K{YIMI?m98^dt;?3mUf#VQO&3}5@Vo(AdBWwqxPL51#dv?F@uGMrcH?c?70bg`WYT=d%{TcXTbJ(e'
        '@xAf%akD9}aa{iY@M{xxC%rY?O2(MtjC+4P!*;jHN;{2DoipA%Rz0m)mi<27zRQF*do!p!<MS*xT(Zn$+UZGVbCu7Xn%bOYj%Om92qot>pHC+&&vHIDnVM-Q'
        'rLf+7++FTwmw!`fmOD06Wm@!_Yddo`n`^~I?o?^o3HP(fL~C!Y6q%b!;hfKT?u?RdKAGjx*<-WY)uQbDO3S4LW_@{nA!a(a)7+Pd!s(1nW^N+OxrxYTj`33P'
        'oX=-jE~K<dsPfw^pDU%0EpPItBLBM5vdAYh>9n43%jP1RtGQ=Jb3Wrbo63n`#yCE=Ol5XHpG>v3BFi=7ZtCaKR9c>{X8EbzV{E<o{=fe6$AA0X|NZyxe)yNa'
        'c>DIp|NVy_fBUyT{QZA^_pg8T_U(87^N-*C=I?&^&0l~2Pyg}u?H@BP<lDF3|NC#h`{%!T{@UBOOpl+fakqX?X$ict{ceMc@yY$R9~5#un;FlIVWm4MJ!j6d'
        'NiKBhvD!^l`TA64!WdEN;rT@6dTv}MX0wSm6E<@nqU*=ldXvqv^{(a(+RO54v)PnQ95=JF%jS~HY??{QrzV?d#%7r*gP=FuPt1%>nXp<+=2O4-X@2sC$K_#E'
        'K1bN<DW;{*+ERP&rfi;1j1Y3}C;6<LC)rYa*#~l#E9PuDaxzwq88y{;?xf|`iZZsIMo4hf??3QvlRs}u_;KcQvn)OI5KoFfKg7cEYBSE3+2Z}Kn2z&r^6BG;'
        'Oj1o8`%pOEkH<q6&hGaCfA8!2tEu+%n_9ql{^;GWwq<)KPd<HMZ<uj=qN>NMLxj?<^f2Sg2*sT+$MW$_830$4V*J5l_HEWP+_UWCSs$|Xx{S8tQd}`Fj%Pju'
        '^`HKv{NMirZ2mfl'
    ),
    'solutions/I003/003_large_2.json': (
        'c-rNiOONZyae(&*{2zo_pL;H=-|f3KvdSWGyt~H`D3LRVHyTNyICFerc#&iiBM$_~HVEQ)kt_lPSqDM>O#Jv6p)_YCvWMcRx~erqd|}@^)T8yWy1J^mx|{X0'
        '?|*MLyV*5)^RT=5!R+R?%y-pdRnFI&X1=XAkL7y4**4XEzPfpL`0Qr!UAb(k$Flvn%$#^H^wS%Q&BMBAUtB+|R!^_o<=ftM+f3QyZR_o;-|k<T&3^XupZ3ja'
        '|K04}@j9>T>aqRR<45=Zz`N7muJbqO&V>-&3*WhrrgNcW=R#-Q3){Ic>iO@VoZyObo7c@lUH0+1Ekd_N=(Z?S7pZ$ovU^Xedr!K1Pr7?g#vJ*c{`mR3LD9l%'
        'qV0k}7esVHWEVtsK~z_`x+@CP6@}@F!XktV-6lo1NzrXmcBQMjH>J8arMov}x;JIIH)SuBu6RwlT`JL~5?w0UrBYog)uqy1QJbz@Y*#MUBBa}GQgoY?-6myM'
        ')T(<^x_eW)dsC)+Q?`3k)?X%F`HFP=8Y<5!fImCPdx+fzT+ifm8}JC}_B+{}m7zF0YFtk#yG-2%yy#h=>@xAHSH#;NIO;5;Ior?fEO560Z+i6Na{2aqwl}ol'
        'tnKNIn{ETH+kl5&pZ5smW%AXp$(LC#dyL%{pl3rtz~vHVSIyp4&zJX15eRjeknJl%p27{hE@gezu)|qx?e@3VeFg1d^*lWI9;CfY%H|a*TYXkXdzf7???)82'
        '&)idO(N|`FxtRN%-0fG_?MSaidc4=i(9?}x^aQ<d59Eb58D0y8BW>!4*7i7i0Tzf}D-vOuBMocss;3{lP#=1s6!Zc?kQbU~cr7%(vL5&DL0>NFYb$c^>cTkL'
        'zb5J{D{}A3A!L1JP3~P?7&W`sWPN2#?p`TG=y7#b?tzL6jfi}8e%&X~BZ}A)TyI_ty@@sS;uz?Kw_tns=nw)A$4p-rRlgs5SN)t!?-qM=Z0Jq0q34gmU23;q'
        'opkq-E6|&}LNEOTy%0PkhY=z7TIo4Ea2k``2ux8At|#(dstS6kfKbS8L?3#sxEJPo|DPx9o87Wp=XJH2?>4K4rrNA`L;1UIUQj5f-**C-ZNA%;>$|d^FE_hp'
        'KcN>&bU(1!mUZ52j_*68x^K5%ukP0O<+|DR#rCt)pWUD7WfBi>-EWFL*v%jO;UC}h-`SP*W3?<_e&thMHNCvq;nli2G$hRF)t|q+1PIasfyV*~HlS>nNMMQN'
        'FwqZx^kW_oX)KV!13^+CjR%q#t<JDO1`i|<KxhG3Jdeio7+OFM4`fpc$m2)-uu4lNGXxnIksX$hLK6WOk>HY%NK15@DPK$^xrj6uk>Vn9T)n0zr$-Uy+9frQ'
        'VAJXm+CGBA17SRx0W^{4A{tgBh3+(wr6s}-egSET@Ug5AY4s=~-j|b;kxEO19{fU24alU`B0Nxpy_T404L|f97m**H6QK>Z@OUq)l6qO0;fYL2HIl&9X&{+;'
        'O$sigGel^EEoE9FK#w&UlMu<0DpEv71d>`v8DX*&!a@RGvn>~q8V(>Wn#gex!Eo5G@IvxjNM{BcT1YD6B4P?g6eJcAy3>@182ymc)vAajHpr9)NvX8mh6jp>'
        'vNb}n@xEUfE+Sy^w8~D7$Z-)3tC7STNY6#&cobV_X@T&arh$vdFo{TT0VysK#Taaz(qQWdgN>T4;bo-L65;1YIwF(pF+})Yvs^L~T$=6D65&PU)2b0(L?%ls'
        'B77)fU}|b)L}GJ<28zgwScFr<Pt}Y{OoUe>%|&!(eHPzq5f&R%Qj=}$<hspq5pgAtj8991-{F&S0RfYUETkpEizvckyQBf6m0U!EDFta&S|Wj$kxtud_#oSw'
        '$r0JKy%sU}U0Ndi;P+D#k;^6~A{Sw>J;oa0MI^Y0m|TdHX@Md{q|y@MBU-1^65(BlGm|5-X@?rV)7;cXnx7bukJ*roS>(qDYaS9K;e{mFhy;^4@-nfI@SfkR'
        '=^^RF9f!A(-XunfkdjS|gx792Iii@OG?0?0e;k^I#5LX^gT!Kz5pog}lvB()q)B?(5Hgjx?_%VnQ}><4Gnom>$xhEaMI45Nq?ywG6FDwLN_-?L>O|z3J*~iW'
        '<Oj|jiX1)Z3rYJ9B6j}?nYiy_thi6i6tQbtsI*-dv29z3v`8^W*>zf^h|}yM?Gq6o=6oce&fDNm{>Ge;Jj3L;LV}nxlF6BXjY)HbDKY0H&oCJ-eTq3Ld4@@`'
        '$w{#>v4xm1$0b2VZY>{pmeTE}zR!aP67B!#Jzn|D-$3}A)aJl_tTuTO+`_kAarDI;L}Gz=4=%IVtJB3#-krhf>(Mx5zkdVc7})P%_yw0>E<jTVnDE#8Hxk&)'
        ';N2ip_ZOha5vh$`^{ty5>-7Gc0^OBv?5DC(?bBnD4q6guY571CF8?u)PzZYgm$_VEYE1P<KO0PNz+C{Q$8K98Mywe_acF_*vD*$v`eAS2`GV8c!SU~4FoQ?;'
        'WvJj`AB<WDJBk|K7ut}SSc@>;o58yVJuW3;tidRWA2rRFc%?C~rW0J@nbfFJ98)(ih_80Lap*ymbu;!X#Z6t^RqL0LSyAqqYJG^hUWVM=hg$}*VewEue<_^&'
        'AH%qp^VDOwxet#ndgS7fTa9ts^W27=+oHHlB)2=ueHC%*F>HSxJDj_BxWg%Q8gMZNuFiwY^8$zL8j4~gB`!TXxI%%;NQs9B;^``m<93k(*X-Q-DvF{tyP{~m'
        'p*dm-?RkNVs~E#kiMtVS#jPofzGsY^-xivy3{C4NJTylH9&W3=wxY;L?r<aD)kkKmqP$q*zjk~T8_vF1xV?HHo{f>i7`c4g!3ksFatz$OvE$US$|ABi4r;Sl'
        'nTP90S6B1cs1_u<n#-&BpakHS&m@{LaR0{PO6(jT)Ej%DX!mKel)5sI-m2D*<+|C_pU0A1`?|-2zf?ZHtTpl?tM@VmcgXJbU--$pS6T=(?vPH!Ht~`|BbyL('
        'iXayrMIp%)Qj&Wlc!FaLMeqop7>Z!_9YtZu6egoLLGM%tWQyQ~WfX-XE4ZU~s<U(oN2c&}z3@P%pbvJh=;jw*8VrGMgWf0Mew-+8BrKgn((Mk&*X7Z@{K+L@'
        '%*ox0NOunm5~d4ypr6s6mVtsEbx3;DF`y^dv8U*UNGURfq07Pmor3P54Be91jC>>Zr7VE%X$9TW0^QR}x~B!Yr<HV1i>9DET5stTp6>3mjEn(N&^aW%Q$R^N'
        'hkBiZ;O=FlyVv9!6ZC0^p!=2qO+inJ87Sz%lcbwuMIU*JZUD3(Qy982G<0KV>4V?WZ^U}KRe$LuGrE%mx|7T%;Uu$ZILQp%27RD~NAu%2Gy{jBa|pu_creIA'
        'S_TdV9aF#%05NdrEM)+sA_E}0DG{DN#ivhe2Q)>|vjphSgC2%4BpMWbim&L)UYef9W>}lBf=prQIcP^;IpbKHpl59doW5po`ijBn8wRJZ7@WRgaQb)-$Ivfy'
        '6B_PCi)%wLEKo2k+e^A*3%7GbaVUm`Bh9d^p-svK8y&k~Ll4auwgYf1QqWaJF;LKrfS&3i1v=-zu+Bl(PDeLGo^DaSW|-~Mdv(ZJ3I=DX7@Vb;h_l3VaO{v^'
        '&<}=%^Pyc9Xb!=!bfX!TOf*AAiDAVUj7XWeFl-w$#r3yDD*7CPVYWV?Z2Ap0BN{pdgU6-!h^5Damad(SZk3%*u}~lxCj63Nvd-ae<wX3gnuxzu6Y;nBoskTF'
        'j$v~;Fs$VdB@NzW#e!kO+EDC(=U}iw7fc5UF^r8(UeKKt!=Vg@wUdFxEluAr@dhU<4E;t7eYS1r0UbjM#nNq=gA|7{1byLyVUwnKgH4)K$-*$Cqyhe4XAIOt'
        'A{g}+5sWa?IHw{Qmb4^8-%5taQZr-=4Sh`>41-K9-M@i-eHKNC=v?fEV!EHubj8;`#m-UmxllTVO|k<-yum6C-D5iX!1MGN+tagro+0m$83xbK;4OhJ4gdy='
        'Di|!PV8}}icz(m+`4xlbH*ezk>HE)s;fV(zH3Nr9a_SfF`5F4fDh3V)d02)GbuNpJga)3g@|drx;yDcJghx*gXDQkjoBE;b{Nhbn*PFu=TfXhG-sG#*{P;kZ'
        '`CYwv*zV@b&0|>)wz6Apwuj;pO?6*3`C?VhiqGr(zFO{P`MQ{WEc4=1{(1M!?6#_R%`AV+tJUFSUusVrKDDnlQLXR3-q)9y?OSR;--67JAhSa)hJ7RJswrpH'
        'x+(Xso+?dzb9k-3FN-Q~%CCxYyJ=>J_;0qzSNVEbKJhH`ZN6-OZ2t?N%IfZ8Qx>z$;=6L$RFCD&^PQc7&Grt<bzWDS{Zp`>UVMJ@DCV0}13#EaQ1bn0+@79}'
        '(@Jr7s67G>-k&=ErWIhFH=E=8?Ob1W-*3NP-L3CmhO*~NfJ79zNn0s6rb-#605-b%mPjihiLP!FQJ^es&9sQ>WLeTKi>OToNr56Nlj)>Yz#{6BC9NkHQ&%!='
        'dGLtBNSOLj9$)B^i|9--P=zJ}E}}DazYLlvqMjtC0I$TCZj3P2E^Ylk#no$EMG|#dHR@I=x{$~u9{hMBJGD-WC?Y8^we0XB@?1n*aav3PNemHQMlt0hMaqKG'
        'F|{KxKzJ7tQ#mrNV#m~tM5z%v6p5)CnOL#S)D%0yU}I{>O7y&1I4+`LrzX(VM@2;Cc1)pdiS9L-amgr*)}y;kM&v_4B%SWdh$tIm%4kH!)ND^WpOrBc+q1OY'
        'Ho1!JG9oQvG08_fQAAz@k_Or`!fY#qXNxeBo{LB_5vh!eh^r{Nim}>0r5-7fw$~zLB)NzT7m-Rk*6^Jc5ol`!5Z*v4!$l;SqDU2EvePF0R7^J8B^~{qtJ}`3'
        'h@j_?I*W)#(k{|yNGv3@ZtI9hTj-REq$472VUiL>7;Ov?p!0rOa}fzHJu;IcvT2F%6K(C%5=H2dpPFWyEG-dUj|@z$*NjL@gf@^SCOKkLnrsu1908p)WHS*q'
        '+aj`~_(`oXTttFtdSoIZZ6T8`W}ApeTd1^KeIl~j!lvEqlX0mM*WBMiS|YrNBCNJcIzh6Mi%4)0sl-HRUu$*RUc*~$Ytj<ofoxhJKnL2^O^(Q?Rc!oj$ZTpr'
        '5%xN1I@^h~KzQruBo`4^yyn#8WTX=lp*@H*iF*xgjGRp?qX;55wZZSxb{c-Oc+B2x)b@3>VtYu8gx4c4*pRpaNG}s3;jOk;sXGpjq^H+$W_nVxsf_@d$W4wY'
        '=2#6RjY-0%SMoFAH`iy77zwZ4VMPvpCK(|o$;Kqu)Jdi8JN%K_Oiz%>Oi;(|^h`mF4Ht-=<PqooGS9}ubpQaOjz^|u0zM|obSMcx@Ii4Mx&e@hwLFF?W(#-H'
        'TrNP&7H*$(S2;k$CT^Lf6;q5EA6}@mTwy`XfypyWo-2HcIWmbl$PwX!V-8K8VdBcjLCmp9z?_|mk&|F!GHh~^Y)q1kNlj44bz&wx{sgGgvyl2v3F<a>$=`zT'
        'd4c?l7`Ttalb-sw(0h1RU(EfhAbOx&_AOS&gLa>mH3AldiGfuP!jSN?|KZ@PF8J&PXl@j(f2)C?4c{FH4`iS(U^AFLvST-*FTT2@JF^jW2$<z4WdAZS@j-0a'
        '-79&PtS@uRa%D!Y<ONK2R3dV8EVxmXlB4fhVo$2kkpUy09mlkInZcM;f@npKj#)p3c8R_4BbpK#gn%;}RqsHtLPJEhvKqq{+=v-{*OJ-B2f;XbzYBsRwo>8E'
        '?6_4oW2ix(Gk$6CV(YU6;b)*Sfqn&t*n==JG`(GQ8wf;-x*2=k;-;?ds`bn0zbJQ2wLbGi@}k`4b@NaU95O5(>gO+o)1_l*_cAs-hM@b9>7u;Rkz0>(`)hK0'
        '6gP}<>+{@(om->0Wh8f)AL@WZB)CO^+eif$=QTxNLs3kmf{XK-0{R*wQ}Tn$s|?L75<Gk!N(WqBMO8*^xE%p^?5bi=;38Jy=fUMwB<^CpkKi^chR^$mYjSHo'
        '4L9ex!z0}c-pBEUDP!Q8Ti}w<`;3^B@MIsI+wm#*7&pK3aeSt5BuoiUz%hVZKCcNQ;O=cTWi(7tBix>wTV2JX*f%!eHqvEU{t1M?%1qOVH=eS^1}V<G?Z}J`'
        'XT4+(XYExq#anhwaaWlmd;hjkO00&z*kC)U@M;v?v+KCJN?;gPl)AdeWBm^($L@gCb+lZw4^KP3ieIhwHH$X&=dslDso*6<7Q8g{(ufT8i0LJ3=@f!aA?W3@'
        '2MPgVDHy8NO1fGoK`xiA6}^(Grc+pYF;=>24V09}-iUeGsTsDCDxJd7>ts8+YB{=UIl5{&da2-n!nEkB^mOg?K&PNvEw9KF;pV+4cQ#M}70n?T%BRcMb%Ri1'
        'TSP`2pc%?;()}!*f}z5_aAb;sDz|8F@95s19{DImr=a)9fUCw9bTxEY7`k>E23gR9YRlm5lQ>C1can<kBn90`D!P+IQ_zdIdwNjq8Op9_3^UJx65;r=+VoBV'
        '#ZYGa0vk+-7$jfBfS#EPy0519kuc=Ia6sG8`2l*EEa^QW=|QscWC|@(Osgf`SEDKX6ejnUuHcq_Bc6UE170$tdr3j}k{R7g3I;Ekq1&JjwD5T#aU7aK9`r;S'
        'NQQnHm~^2z7;Gr$*Y$%CHK@p_fx%sS`qY{p^GkY$k3rcKJ;SHyp^Ku2E}Cx4G=saQQ&_q<E#076HHj4gl_Jf+kiuqg*Dw)xEq<Tfb><lQg&x_4&m4-92MC6+'
        '!7zj`j?SSO^h2AJ;fsE|@P)pVHIT4S^sNM%9syw~6rDmbP<S$h1~P@#lUSc%SX^L;faslS{UkOt&?!7!oSwcXf+6QI6g9v^q6YE%95n#L291Hm06d3fkOxQf'
        'A{n9=26-3;{V*bB6lEf#D8aCik-jlW(W6u?Q|yIAQ_$Bsv`ev_Qqi|lN_z4{(U(im6qZaekUTN;y^xCT_ccT2Lo;M86ob!}3_e>i_-x7Gvo(XymJB{yGx%)$'
        '=1#it0fut|FmO-+Ef1j>HkmTSFboELDE`26SOyN4atn=(jf3dvBu(FFs>KxIAdc{XZdeW7&lsIzizhmWp;I_W5yVLP7Eevz;wkCdMihM!Niw8R6hrz$zeyOB'
        'CUj5?p@U%v9TY?8U>HINJcnTjVHjNYz&;POJS0O1BN@gE!z#s47=)IGVc4B*8T8b?uBU`>%<+X|ioQ8X(>LTO`c@e9ik44t)<x6z&!Ph%di-GNJ>uv&B}bQq'
        '7byZEP0uND91+0>Qw+`$80P!H;Bdhw2|)Bj0ub|i9e@aWzetAs>A>+4ygcahD9{WODa(*QWmqQwOOF@8y>1K71yci0xOvQ1Rq-52bt0^%$K(|4i%tDdc7E}u'
        'tn1C;**V{KS#R>yYJPmQ&it<4JZyLK<>s-h2V2=KH`_x&o~F7ln|!e<XT|4reqSwjvwU65K9+g$DgV6tW_DZEyJnU@=GE%(u`l&{4xidr=&9CsU+-)3%=Rs{'
        'pKn2CN08Z}e$Bp-b=8!!YTcCkS5MV>zB#;B-<L&|H|1AFx!p9gLkKxr<g0wWET4Fm`8Hp+KeqpcPi1xYu_=q$X7OFQY^uld=K0P}@oIaA<vOpc&HlMSPcJ^d'
        'c@*=_se%22ezkpn>f6(Eidre|4t1@(%HE#_<xMNVI&U_|_uHwydEZF{-Lwr<ckBC?;qdvoNfDL7P^G%@1s=J8hAVI>bTK}`1q6nv+@!=82SiorMi;${DC(#&'
        '^{3H&7E#jCrmUVAQ_eAIg-MGCN?L`};dzpl2#zV@h_FHtC1$gTDy5h)7E$REPo&Zk39eq#!@~?;p;U4aag}k6Fx8N@u&m}1kzfLfFxI%D*Z6wCmP<yGNk$Qc'
        'cQGQ0u#Y}15k8QODY}axQs}y^F(r3J%ApohZx;iEH`p=NcGHSTO-`@%<cLgKB7CPsgx4nNgh)gf>@zcvGcrP3Y~k@j@)#e27Lv@kgv8`#WkiS#DrqPpMFf&e'
        'IoM=GIs{BwAw@*lBB@1^5g8GYH13xXMtfMb?eOr&6Gd2UNIF}Sj!Q;dK%NW84Lde;z@{SdBA`>sNW~a!mo`5eVYCILMT)T6BB>uyF-AM-Xj2i9HY%@<A8m$<'
        'Xn1-g(Q{g5xrmrzHs!d0G*_qjv}y$C&|hb4L>ZHibcEFwI%yQC1(%c*k80}}o1JvoNJnHx3?_kuS8bh^2rnWtH6WW7NC2A1aS?I(S?#ALBa@|-5q?P>rZ)7A'
        'n3{+plGzp$8{tJ1v;2tJnSr16n~2N^_@v!txVp_UnIjXC84+n!+i}V0OazH1@`(o<dW%oS1vI>e1<*dk0$Zmsi73KiJB*t}k2EW}h`8*dRcU1uL8Q|X0Xhj`'
        '&E$w|T0O#dnoBDpJdjT-A-s8X*~I$HMc8Yfvd^4I3xpqMPNpSNcr8*~L}w<m=%C-}v_ugj%}h>4c5*UuQyct#Vn9B^UIXUv3|@^qupt4Hh4dn^l<)zhmx+<^'
        'qs^<-NcfJ^(?c?;)f?Y&HZc-jyWQl7VouXw_W0wsLWd6+NWcVmrkFKIn{?l3SdxSyC$1qEJ}i{K@9^g#GL;w!B2-)_?z#vunF(r>ot`#D9ETJ>>3*&7>AIJR'
        'Ng(pc5eE=6Hl#E5(%_jQY`Dx4AJi0VauSM7P!XF+B&2nAF{dMC(tX<i5zCV@?b&gNIUy-kS~0~Kam?9`2>%;%Nb(GmVVe0u%rVI`Oqz=+=Ab01@9@iT5OY-W'
        '3=`AlJBT?fi8^_MPd7o#amm!fF6P7}s_P<R%$PHiXP91(F$W&{bb9<z|G7Y2Md<!5-r+vO^>?rRf%`Z-+^K&Hz2{~1EpFh>gK&{@8C;z%x=+X&Asf32`aSR>'
        '`f@CT#tIyJU<8A~9*naf5fNy7VB@<7v(K^xcQbMo1W6|HirSB1&l$w!Si6^Sjp_xAiYx49k5ET<0b0;rUr&Phk{<i*5HwK0;3h9YLk)T{ei_iXF}Uvj+e^C?'
        'f)O+}HiH>JaMtpb9+r5)^-=wpwvB@a>J`4LBKp*gbyILIHi)rc+@=|{xeeL;sA&4+!P(33Mn)AN!rlg`e&lL=V1$YbXxkP_ZQOiiqvJ4;S~hkmy6QF%jTCh='
        '_L#*@UENjdm!WM@?wV?Srp8`TZu7c%s0W@cP(0MnUkbAV$N27LaDR+L_i@ujX__Oq8{_upx#2u`B==<@_YoW-1s;mE11_#ZZpO&n2)RA4D_I=5LV=4haC;s+'
        'ocuG0+@Zi#q{PDvK^Hty;+Li3j^x=Gxf&r??BpH=t|N!1(Cl^vCvh98E8$}k=-`@faE@@R^Mg}fN5^ATMFF?O4W9=RBiw?UTk&c5h|AZC-T%0&D2mo^J2X`+'
        'w_z8!=L6U0!3}$G=&llB8U4l@4zb|wyb-@nP^%-!tze%3A<0J_ryL<yZ|i<yXKvO{cyPvX!&S_9Y-H%Nw-tCaw|QIcSOxcQJ%xyMKc3(HAZ=l+!}of^lb?|Y'
        '%X{`|@|DtWnSEP{XOUj>#fHACn{gSNev|xZEY6woXtLJ7aXQFErVc^F8|Rs0XUmXa_I4fr3C5(1YzG!us`b7$*QWkFw$yT}4GWRAVHpbeGL)=*S%FWWtHqHi'
        '1`1|lDH!Ty4^*qfQVbMD#L8lzo*|ZEpx!TFi}flph1PTmOBSc0j}aruH)39nkqld`7sx&01f7De7f#bDES-YhBc5)xJkTlVR?90gMY!KIW{?b(*hO<lx@v%Y'
        'T{j4|<V9q>FyN}u0fU`{tJZW1dM^ul{3YqKP#JmHD7s@%icUfA5e`>PmxZAZGecJ`OTQ6I?^H*(7XyA4=zdnx{VdS^tfc!{GzGmvxVLl)Pj|9e#^CJf6CIEY'
        '!H=THV4zgWphHFm9rPO$g6{3<lMYFzkPH-b-@*{zDo>V$7IZ&Lw`7Jc3oGfa+R&Sz_sD>I(scJE>F!C>-IJudC(YoV(7Dx2FmOl)4$Z(pAFe|=0`v@4GW3h|'
        'bdG^p7n(yc=&62P9)z$#MTQN6K7A2%n<(iNl1{-fKNn<$RdnO7=_?ay68hr$34JS4gdRX&6Oi<TzNBXf&=X4fn!r@%q?usgkPI9QE4u?uAJ5?!I6R#L=w>*4'
        'tW{jDz|eCRioSRSnn6FbNtv_IvB3xZ&LlnBm2|yV^sJ>~*iAss;BsUf=(5msCu4MqtpE(c2lhrR0|nhEJG#&Iba%@Td<;bnz~HeZgU1F2k1ZKIHZXW>$>6c^'
        '9EyR1VS5C_>OFvCSTSLU#x#BM0}S>Y7#57dh?G%~iQO(@r?9hgAYG^ETO_bqvVrwEgKdJILmi04uoMHs#?qr8Lr(-bY!i-5F^~wd^l;A5m$5885#;D=P?jFf'
        '8G0_s(l>`1dN{|h24xu{Ld%c`(hO0QWr(6QLlk8hqA1M}MOlU@3eQ0wZ!oYK)1lh{1`f%<q39d~Ndk1g47e4;5E0@z81&S<uBU{^)W+^9qR;vjeX6YKk*TI{'
        'Dq=Wi!?A5vq*zl^^k@uysv}FWrY7id5SqfIIGzI6Kc2#~4#lvB1Pu4WF{cKGwHt;*7(;$PWAOWe!SCZa3<C$l;UmGY1}z!Zpf$s~t)Z{#gJH-NS_U1nN%vN}'
        '*bE)R=4zW_dlJLmB2C{Igw9IQchea<g`rbe`mAnXg%EoqR!<_OM5h?op5*B3l%C-PQbu3v^z`JIqwn$d^!%D*$c=f1*c9*quBC$vxB|eh4;qd}=&C*x7UDq$'
        ';zG|57Xrtrbk7hN;z0%?L(g$y4iCaG^ahSXMS##v(a<U~-Ub*3kfHOs_-L5}ghN@~>&kjA<Q{k=(__A>isyK{6Nf)N*Qsb<Z0d)y^NTlSU2hH#d-}G^dXukK'
        '^W(Fi=6ChxVY{0zH;-jK*vf9X*&fQKHPwCD<cn1~D?YFD`)awH<?CYhvCNB4`RCm?v)iiPHM9INuU3bTeW|K;_|(3RTD89WdS5whwr{EZd<!x=g3Jz8#`cY@'
        'tEQY)>!#elda9xJ&Ed8BzAUP|DZeVp?WUO>CK|IvzRK6j@`-1eZ}VmQWBXtDR91H%o3fZ~7T=Z2rg|)Ip6~25t7-4BT<3MQ**}=#>BWQmpM*9j_d%Ht$oppb'
        'v0VPi;e*m26Sg-+S+^*~{OMlXE~tw6!*+Y9S|^TMH*b#6^SWGa?za!kQ%ji>?@ymP_Rn6N$3FUc-)JkbqFUz7rk?G;zbf~4@$RK;zg|?W06rf(Z2581{^#B7'
        'VO{;{Lpdw+dew@vd4B)hsn@>V_gdTddjD4b)O_0~ZCl;WnjIe}_S9kTX15P5Z28k|dw(x_=c#Af+qv7+RrB$Fe{Wy#%e~HgwQDxp)1A(4%Y0Y0e|)uVwV-9p'
        '>*dGUr}mq(>V8{q9$U4W{qRRWZXsI8FRHZO%<fj3R&QpTZQD}Y#m(p0a+O#2Pn7}NA6(y7cMt85nD2jSzN+r4X1;6tVST8DC(W0|&6{$SZ(Ch>es8{fsO$C~'
        '=k5Owk59|q8<%An?EjS+E50lw?tfv|)OjnX`Kfc}^+Q+9s&(7x^WDc>XtNhXVZ6B&ODPx2!Y-A_mdpG$yVbeTM&B;V1=zv}rJTOaL=GSpx9V1?WhS#*0id7D'
        '9^N$NPdm-FY=vq+?KNmyIGf*U1)_AS73~6iu~=yBt(78oODUZ5C6vx6>24QADV;qwyW6bV&hNCGm3d};p`8$gF72}Pt^0L4&lZJS$Ts*CdEqjUxAqopi@X$4'
        'S|wEb?X0|2>I7Vuk5&1p)3PWRg>+iCx7^-a-rlFrj0Pw`=S#T|nK2G-ZKiU2d%IX_ZAD({wi}lIR+>)B%S}<9+C3W9o8SEBU;OT0fAzor^{e0h^PhkC@Vo!{'
        '```WYZ+`oC|MBa8`O6O<e*NG7@atdv?QehaSHJnkfB*2|kFqx0`|#m6|MtsY|I=STeeJ`COwXUB@qYW6QxbHteHqNv{G@)nFNC0rR=-+5o;kHttp+)tElQ!m'
        'd+nC0eSN8NVT@>bpj@a@-x`;TqF8vd$O`wxv_2cwo4m-kO-~!Nm+jr=#WGtsFh$#Cw-RK&%%y~-$rn1yirj!x-hf}2B3ov{>Q;%DUbTXOlQul852NzQymo(L'
        '+3Kuq*-N*~Zp(!cLf-mCS+udVZQ0vCkVUC7XBWB6vog!oQkSKZ7OWLsoK$&y)bBs=u`ZwLVm`-{H|thI5B8+`vx6<1Z|Zrz&R3tCYB?`|S}q^HxRI{c*qg%n'
        'emovraDKP9_Iq95-%YotzwQ}~r;on>Zr8SV(&W<z_JWxYd#S#?I#?*DRXbXQ-~S`^aUJWXHGrE%HUFY9`!@UT?Fsw%tM~bK+gjUs3s>D%$6r1e_3wYL{onrq'
        'M_nyb'
    ),
    'solutions/I004/004_large_3.json': (
        'c-q~4OK&5~lHPuR`45EFefnhNJAJkTue>nEvpant6v>jhjwMniDfMk%%)<7@13xgpYz@QXS=b8$hS!GSKjZuO87@-YQdP35#CRmdnZ~_1DzcdMRYYXOml65+'
        '?VtY1Y<9KXRlCRS)jyhD-PF~#ncvmdtM%^sVY7a!SJ&%@U2|XEU41y*yPp4AFLupS-QI4zRUZv#_x#m-{kU4TAFm$o?w&untsZ*UZA100YTIu={dxb%Z1&sd'
        '|FmB=``@Y$FW1#((>%4$eYti24?ev99Xfx5>0YGH#W!@%|4jGyrrUt+HekCAIQRYUUtYm2>xXKyd)(B0c)Ihu*hOT!h*bB&cM)}eZ@LZGZUe5{fb%c#p8xpE'
        '4}+40HzeD|0bLx>#i6@6Oc#ggHekCA*lq)^+kjW6i}q~V?&5>fWNY5C+OBMLS2nsU8`G7I?F!d+8*tqQT(<$=Z6F|o3ti#pu5ff$IHoHc+m){EHsHDqxNZZ!'
        '+dw!`y812YrqTXnMg<y1ZL<4XzAN3(1s^rSE5NA6-Ds!j8D;mSyy+>qd(nNVXit-_e?z+cPLxJv=td#-e0H~i*li$n8vtca7jM7Y=ut=6>nUA{2HR6?7gV=_'
        ')br@-M8E6akZ<3!!zkch&(WhI?Y>v)xk;sZSK)L4_q~tlIq>d97?o-FwPGCCdN1y%bee?i8xnS5%rt!(?cOkIr`-lp>H+S(48Z9Up7P?|3qNM4eWBV3z4zig'
        '=+i_T-V$*d?OR=OMKvnbK4j=!_4*z3gsc&6_+-!Cz39GJ@_iT8gVmFAFP?%v(G|xxq}=cJvFGeZotB^IV12>%RL~=-pgn@9nNjD|6?5upBZYCvsx+bgo}uV)'
        'A{BmXl+ia@7`2Bm(fiE=&fXjKh$&daXru2AdM2PJJV0OTecs=*f!=Tgdi)7&JW<wfd1omD9S3guBe7m94ndNojI@WX*Gi9GwWiQRdLmm+Z^^re(e{w`TIqRR'
        '@Ch*}DPy-isJ&KtffvGwu@T-J{aws^oFMXkQ0wWgH_poKxMu;q;WhL~E%c}Y^f)5~ccRGQO_5*9dz>J0KjGy1j!aFswO%W|5iR&$D?LUD;Z#5V<|sUKfqe$#'
        '#+_a-j{v=KFZ8H8^u|EY3(^n~Y#aLdtt^uC#M;Yh<*}pJN^d9xJ$ebfKn<sk%;Bw}BPz~KxC=djyw^&Pze7ZjLR6reuz-GON&QaOw};-<5i{KX=Nb0Zc2TdY'
        'O|!n<uJ0aq&3d&RN>6ta-#YsA(R3bo^-yiM_3F0XTrbw!-99B4g8tYs`>XXsy{UHVmm5+vz3<xwn%mWVz1nU2qWkUZpWO%blI4f5?$^sbxT}BsPyX3e|C?>S'
        'd1@B*@lU=~&90XlK76`q4h>m&{q!$CoB{}>0O>(MfCi+?N=O?lAR`6H4gzvmJhm(zyvE!xpg;TbzZeAs7>y|`Add%xF(I_Z0v?Yki6`Rm=#qF6-lCyo4+C{+'
        'fS@cO2xvrF3em6)8N7^4SwuRa5m_ljS}2r(lR{*K4BM9#5gt$|YejfK5f4Zg^+ibvP!RG(T9rkF_eC0{5J~lXt)&ndA@8USo`v|Lv{Bo#G9rwHTv<CJAo3UH'
        'jx@nx8;sKMh8?94jVMi{5hW=^AS5HB3L`?x$iSs(&1fk^UJ8-9I7Aj7L{dq*W+=&!qR9tC@Yr@3&`6*~2N6R^h}fcoM-!!lG(sWKq}C+7i~`0(;`5FQk0_S3'
        'YztCKvqGHKYAHlQ<7-PG*?{S4fM(g2;Ii|)g|HnFe6}kqBZAL%2r^>O<3}6HBC>cHMJYtXF8g)<+{uX2r6F>vtkwvKfYAGW(YWSxSs~$Btus=Hgu;j;WJY|^'
        '44ZROh@^5g&PyTELTtnlXf~9s%(_@sZ3H2uvTDPpv%Qi+1VX0mp{$J1z2EDyBEkbAcx=pQ4Nus-l|nQ^*zk7k%E}0@G{QU)z)XZN_?as~N=8nIu=!XP5k7b9'
        'Q&~I0^R=KZ4iQKp5@L{n;ISjZjPUL#7%4<aD9i>*X2cZbYr&OO8{Uq*6d);b6oM2Ysje2w0>U%ekP0J0D=n(BW`v)TNpRShLYBoN(o%><l!m6Xk&?^~Mg3#6'
        'QbGzswYBJ^5GA2XR`g{Ji6A3NVk8w!LPpA*?4pyhBcTAPZP97slxf)t)7#K4DN)kdMFUCFVnVV)ON^2cgA|1rNg_~fU38j8A`~Gt6s<xgFQzxC+-M4gts74z'
        'Qxt<FGyq7H^)#r32l!QnN)^V0r<46HYj~Kf7$z--DM&42QAP}t6SF6Z19wF!Tz_K@o}56;o(MT^9g2n(P@%Am6I4fW;;2#peubS%g)w=2w<E2L#9$)00@C70'
        'T{g6gEsvb+c4eoz0BM0_Y2Devm?*k)g)tFS=L?%S0TRWDV-`#}g65(aCaEkcP?k%gFcB=AvS1RWJAx;mESW@MqR2@X)*arQw7EP;_5v;3U7naIJ{+@Lfj}`S'
        'izi1gNyQb)>d6sEVuMY}`bm_S2o_FRL5VUa3MLT4B(=W;Wf3KA0SrM*<^ok`FHdz8AMT2#pTSVlDW+^X#RM@q<->dWMl+NJl{iq89fFb^D5>4$fU>Mo$Fe3x'
        'Sy?$ED5)|FP}Ww0D>{n^tSOACYvThuciyZw_f@w2<^Er9Bh3r@TaVo{@P2peYMH&-&s{O~y>XWD$g%;M-1Beym;HwOJ+#xEe)(_`u)c2lJtFgN`8!O1+iw{B'
        '3CJ7*i<uN)cG-_YS&HE#X#Ey451WCR*6q~28m&w-q0BU4Hhv0JCZPVihZ9h#iML9VlC)Ebn^r3*w24g{Rh%|xM3;@|ZW*V<G7U^&9FJz(K1@CxCN(zQi7g(R'
        '!CYn<JiWV^6M*T7F5sqQluo|N-$&TWGF49c56zU;w6Awlipnl0Un%$ez?E1ZS(Ycxo~9>#ZXc*eTbP?Nlu1i>A5MMUi0+U9<0~+oH`inr+R!%go88nd=<7{$'
        '+pLZkVlM0Lu2~&e>~TTAyET3O)#K*-k1|I6!itZFL@(@p&noRHeE$Wun}VIjVdrV(4(_}Tb1HC;0v@TrleEA!3U`>o9mjENaohog8;H2`6kG?lapy1;H3eKx'
        '03R1PsB=i1+BNeuhd|eKDBxxaxSs$%?hD~8Hg2bYyK&(8!hL?<bZ7A?-o9_}q55zy9yGn2fltMH`_4hr5CxtuzU(^jvjEpbmlD!DOFR%I9zi_%oQGdc06z=A'
        '@>JaRor4e6#G|~4YdK~(L9i0MZ}g#B%F)zZ0aI~j;VDNGc=;kXa+G!=a30O=JG(oiQmmsHfam5alfBbS0k?loBhb<OuXBeWN3|7m(T-)Re;WJF$f-OFrUsp7'
        'F>|s{bY(l}KrXadJ=Lq-dh>NEBf8y<JgI&<K2q{134EOTJ*2q%AN=y+jTYij3kKOj7AYwpvJ@!=h32Es0w_Em1z#hXi#fE4Z6dKzSj|R}Z5B*H;S3vv=i7zn'
        'Ys7m#ipWM0_|_Q`8%5;XMdWKF9isrO<5T=jk}uDu;cx;t_~w-l7)kL6EMFcF`0tX9#7H>w@w+H=aE*K%1Mwio(Y^fT6khjAe>9Q)4Dbdt^{{+{i+mLPaI5(!'
        'G#`cGYs5G{_2Bbjdn^lwr5=in!bLU;&qv|;vIu+>!SGQyK8jR=dZ0&b{5}%-FOvA=CGlD95br?yUzG%Shd?v}FVF_RyTZV58lM;7_cjn14TH4;EaB}A$KXGP'
        '%6}3+<|{t);LBIL5=oEuU>^K9XLSkwgHFBhW#RbaLC;6w`LYQ70cGHiuY>2Ki0sj1<PU12W}`@a6a(2CG>RaQcv1WTzDUBu@o{J<lJLN{A&|T=0(vn5i8+B>'
        'e!gg(gkxYZi^k#Jwhso0vP2RkKvOk;6l3_r!N5h(7r4;$4VpOUi>MrVK5^g^%3v>|X2aJ=3?&jL?~wIK0x?dxBFPtg(MJo!e1Z5R!e5d=ycQ@58UY?<1d4)&'
        'KjZ)_pcgApNOKZADwHgwIk`fbK0o^quzMrG#Q2_7z+f#u?pyxw)bZoKK&O#N;lL$uAc^7;Tm%Q=NBzVvyeBWffdmR2$_Q{EBT#@6kOu^T!jA+O6DSOd<bedZ'
        'hd@LDD<D%VU}IK*16cu%>;%RPPJk170UQHq0zppb#paf4K9fR|F@B(tsHgEAywevkl^IH;#q9ahVu4@zj`|WN5l4R!WQ?zoBru^`U=of3fyqGTVkafp_n1(v'
        '1!SrP=GhvFl|~XANMK@<6|j$idYTj9Kt>>^g?<;$pN9lqK&C#Goahy(`8j<Fle;Z{f}`b|n?TPIs17<l3YRWoU75g&E>)sB2>i5`eursA<{~m<?lQ=jDzd5!'
        'pBNLsA+b;h+&`cqr7A+`Bnpg1V09ZlxfU)YF(yE8oj~%{2@GBYrr>}V=(k>g@C(FQ2m&h^LeZ5BQEnxJ<}Uy+d|qhzi~bD1=xWbDd*Aa>T*mBu&sXX|pFuA@'
        '6xgZ-O7KD~iWH0RLi;X-TLHhWd=Xw~FQjm51^B5EDE?Z3;;#`X+**Oc?WL|@q!fSgJV+pEIS`xhZ5->?qq&qoe-T*L4naUK0}H#*IO5xdf-!D6u!q`Hb=NGv'
        '6Uz?aeBOv{*?zd&Jl35jUe%k;`mj6O&t0rn)!p6o%jRv@x106j!}fZyeyTTvt!x+Thr=muyXL;$Rr9-gw*0!P?wiGSR;`w^&vmu@QhnY2G`ndw+uf{ss+zmQ'
        'ZQl-gJKVKD)~#9H{<uHLZMJWzy}t!AdjT>#9B#I6WYz5IS+m;J`%hnwbo=S>+2+1pHr1~FVOc+{ce4Ydp3SSfYPG1J@hqx`YSBJy|Aa4fbNhK$FK6rduk~Wr'
        'Jk?j<-|UsXw{KXls!g-r@A?1y;rB0J#C-MI!2bAw;6A?kkJp{>S}AT1hx{cA-5Xi~ZmQk-<$C~SKXzEuRog&wyShIf9gH8gM>y|RVNOZJpZ+HW$O;`LsigoJ'
        'p#wJ!{$xvx$_)BoON$2t7#l)M$Pv!|L;%ug2@%e>EqlCezyrb@-;CB+#N!Di@lcMmEqZLTk^&@l!Y)W5(o%?YSs4*dM!qyFvKMDX1Xt~g#t!h8rnGQrfCz_>'
        'Ys`t!_ygpV6ry3$XwitYl0uY(WTZg~Q4r#>T9?%tK}M!5BEsOqURqz%1dp9cMp^BpMC6135gay#?HjxmMJYtXT+LZDqEuE!pwXjhC56b!n2`Y~Kt@VLnlR8;'
        'McJA$QbO{>h!PqRB^y$7Y;9cGzJ>=x@Yom$X>`)j1Sv#um_XuX6r~VpA*Cg}UB{wHHLIjVG{PUzan=H%?-%WAmg2I@4zMjDe+{vykSH#@D5tdqlI_ZNHiFM~'
        'MG2cF<glS=zRwb}*r1CdA~<buMJo?ZNg0wCG9(9OO&edn(o%qgV!tz&28fUr@d!Zpw1{(3h=v)YMh`@smqO&F5CthjAcctHu|wI~bt<biylHzSg~$la5%C~}'
        '$Vws7WlbAxMxNlZ1HwaE{2T~d77;!P>0Mbw_~eoIQiz6g+1jHKg^NQJr4R`vYCVBu>#}Llpa_tl?2IFjQd^KwTOhdXh_P&R?+-=_(MT2&9oB-CLS&>6IVnUS'
        'M2~_mD<eD^2|)^xR2e%&DMVUIMyaqJp%Fz@77>0<Cc$H4vZ4mv)uNU{WQAOIG*XC+6e3$zMg*-nDMVTdkuQq~Ux18+WVY5tIb<Z{Ms(4<XiR0*hMy%)nUy`l'
        '{6_{O=un$L3{w<}{z(^xgePsuh(VHKZOO_RlN2N;21$xZCSMp5-U)=ldcz}%7bhdidKy%%7Qga9slu4>EFj-!m4iu&;pSUHoW=ue(a8w;Ua~CRDKSA=IZ#>*'
        '6lE=B*$P*_xyNakV$tj*s34|1Ew$v2;>I-sk|&r`DvSvT3lWtVCaHygq{WdKF%digX?bL6)tL*#WJ~J~&kMj6#zZi2e|f!*;=?i1Z!G~6C5wW=qzRbP<;jV%'
        'U=oFi(Ca8mCc%{T1e8USC`<&8Nm(|D!bC79dx2tdmnSBQ6SqZcJV04KiNfRwy)KGja$<5yg)tFKoU(|rv^`PQQI23TQeNEX!g8YM&J>mtVgD3c*u)8tC{ElJ'
        'Ew2D&J>>`{si{n0C<RSlb~m0VCZ-^!x+I3lOJSm{t3;VNVS^V7VwkiTCM||ZZ1Y5G#4x?>#0Pd4ecflXzX4_U1-pOi4{zUd%5SlMpVZF4`yF-{?Y~-Y!`6QA'
        '3B)UV@>M6%-QAqEhpF!v`pWKi&@4ZbT~1-l#wigEE6bQ>shlj?lnu<Yd`32a$VSZF3FjwbOH;2pjWo+m$0_046M&fsjbx9uL~~PU1MC07Ph6>qD>EUR{&#Fa'
        '*-4dUwx*^obM3<k&?fs_X4;u8o5^pp_v$|<oPaD$dV{Q6^&ggv9<l*WmiowU)_8^H*y1F%49s)~&Mpn!m1QR4Cf!lQSX*W~fo*M*kIQXwvfE_OImK^Gc_^52'
        '2YIlV?$3EpLklfVJuR16)?w|W2o2tQB!>4;la@GXr=Zv&eL85vB$zaL*~K<M+LoK$)OP6WO>^6<jv4Q=-tL;!_pS0%{^dip**$IsHkDaEZodC0&xgIx<73YM'
        'LgV-J@}%+h3vN4wJB;Iwqqy@S!Kt`C3b!N5dmOhW$~&TP`zhRU9Cu!y><XL++@OF5D)2N4oM<Q(g<DPGwi6u_F4<D1Jc<_YnmFK*3fxFrN<iT@L|5qE+ft}q'
        'Gv9ZFFK{R4!)dsw7LE&=dJ4EXr@#d*e8LyzyLj+%M>#|B6S(1h4V>CB^Q|2CxCKe!guH_iCn@PHF*8_kj}p#8!$WxIU{5viC?4$1Sx8EZ@9V;;7M}b&TX-M>'
        'Kbr9`;8e~-#E)i8pM8)FL_dBsx4KJd&*E07TpT9G$y72P&NEKd;eCTXmDC<h*ZBM55~09I`Ak01CUKt_ri=5<YJbe-dh>NE8~S?cJP=Qv7dVq!;IL!<*{z0+'
        'LTmQvuUY^F{~TM**NEXC7;pK9lRIFeaD0t;!$vW1STh=hXIrP|+eL_M6d|!uME?2Nk*|?_tu+NkzBZbM!wKMsd>0G?$C`r?z;Ucwjc!BW*n6$`IE;W^2AsJ*'
        '@ksIyZxatqBpwo)7U;wR^5r`;&3CJskHYXZVjLTV<@Y?N_|(I(`>x}MThI3(o^Ka{k0S6*EATZk5cJW59RU=4Zk;qgvPeXHl>{QKM8x;}KmbV~;tS|SI{_R~'
        'fO#DIVL-=cfdFmYn>ZNk#Sqzx0L2ub4SdI}`5MxEmuPGW=7B|F`Lx0E9l$`+11^HR0H3^|o8Z5Q=esch<`Fy_MdVv&)NB-qk0S96JOzQQ3Ew<HVgL$G0LQUB'
        '6q+-D0C%zcchNzByC}Xq21dhp9G;KE@;faE42a=`xWwRLmdL~SL|3~KH5)Vo;%mr22?m5N`v{=mdw0tpn0mN~$`L=e@A(zQz_-r8uki+cv<>{=5}^bSL!%I='
        '+w=QK;+s|y2=_`LWugR9CRz!kZX{@!Kq|}d%lBXe^kM|`VnLwPB#`lO{O$rSlq}}CccWp3?^X@ptr~tJ+3+2j<=ctnqj2^js%ZSo$pDkXj=};zXEDHD6o2Xr'
        '@Y##vQx7zX$VQQD3HG7{<^XAdIY3IFilzmsX!tCW7oaZ!*(?Ds3|1gRXa)3QC9+5Ym0G9yIJ`iA@o)DR1_koe`AmF^GyKGd09_WSVGUS4x`rh%eb|(s4w|0?'
        '0)7TZ^VtXR*@wP}8WtJ_pX5h=H%t7PzhyWOI>spwsKyxq90Ds*R1&Dh>5Hw#DS<SQ7O12tfiw^ZRMM2dY$QCN6L=RVU>{DvKAZs0_5#&fFOVi2m?|sCD+85R'
        '^24scvNX#tWeH3MwEQ`%HeKl4aP%a1ffA=cZjImX0)Lnt_}(z`2}tDo!o-(_z}#>NYRc~;DHWOIg-_4<%b=$44`{-gM2b%fq_m7Kl4=A2dTRuh`GG*15KjqB'
        'kxD6^A`94umq>XE3>iGXU;;s)f;})5T96_~B1P8x<pTo_$-M(bPHYs8KL=%CT<G`|+47eUIR3T^;r#RO2KcS#^V`5*#1Q$D=K?=(8u-i-`yz>tVu)Erf#Pux'
        'nEMt57;X??g-Ku;LlBsQmjsfpL4a9C31+DTs@PFr@*7B`PSHRH>T!4=17QJeB3?o@K|nPFE9(hBJRitFZ4VD*V0uzKkzWpMq4reWHOuehvO_wb_hDPMAMQ4f'
        'b?1p!^=7j^Y|i#`7wc7ZcX$1=ciZ*tX8riEy<V)J>djy)+r|3faFE-sxvzKC{H~rYzpkqLX0e@BtL5x-T`j*<U$;NaZko+@H>;ki=I(IYw{zYOckNGhYgV^E'
        '?$2_Y?OST^Z-LBSfXoi(o9!D}HM@G&takPO)7MkoemZ=%xv!T^wX1(v)(`95?7*sL^XjfzE$U}Hi|V0Tv=7@q;Y;1ze%{r~*?RtKz1THR_0{(`d!_L08`i68'
        ')2#O!&pm(m{mU0IU%fW4KV#ggkFmo+Ubn()<+weZi0Ewm*jbEo)yi;F?ba_hfcE}lw~4le=5}>|JV+Qna*uFWqQaa3h(DL`(g0~GKvC#$QX>UO3mw~N31_7u'
        'RHo5qr8+zylnp5?ATOmdE2J{Q@wQO%blZr>V@u+poNHV5xK>pbk;NkdDMUu<=wE$th)h{T_*0~9VZ+9s`RguCME>GL6v`sPi->R(xkj8sZt#dwSwsZdsH6}{'
        '@kR|&h(JhdTI0jMD;f5+!2=2y=7>jR%bF418)*W&23=HZo`A>{MMU7&7(f<10?`DQZ7}>1k0?nYl9G{8Qiz7Bh(Ys519&@%B@NqXDG`l~WHlO*kwP>Q`SJM~'
        'LOujs(fos<_-tR)kO(Zh=!oBhvVb%?&>BKg#1|zaCK1dClQ+_6%eG2PZB~e9TY}SuP_+MB0?~$8)RruPYHL-}16WEPyC|`>gxrWLIq<gxrk%=KHYJm-ijHb+'
        'l+qdqaU`3{BEl0}rwDzmXa&MSSsCF0=}R*sXQU7brD`1^IpT{Z{GF3RlshRh9dTX^k`$sKg~$ozv|N-z<fUYkq!39}A-pQv+3+cL4^oJ%j6d?aY*)hrB6#e8'
        'up;fzh^!PMsjQ!OQizODob|q}jPNNfAEXd@Ap+@RS*;N)J6)RA0)=FkO+*GL>yXeMGEg!jn7p6C%ZT8#BgSc?J6oV+v{P9jxr-B$mqO&E5QU4AQItXiQWGJQ'
        '6e6K9ZB&;Ah~Tm@ecz$2C~7H0BSlC&A|r*!2^Ei`l|nRJ7PWXga#Dz*l-9fyA|s`>AcaUv$%s&d)J3Nt#8lWHq34QIXm-)*M~P5@)V63*BvIyOD};-*=+2gm'
        '7$m72Te4!1KxlxJ2vbLN**THPi%H2yDK3aXl3L=EVqq!a^+s7$14XH1zH5OzCPP^21BEf+%Mtm`3>-{WOio4&lNXbd6~ko2FcDn1fuec9e1{E=oRSdL1x1;)'
        'U6jb>+vJ@lCd`~9OTd)GFb#7Qk6$50S{|v(h8EHS$-=rLEs@0Nj^LhvFcZ+|q6`yA>m-ZL1q9MUNnJEK0Hn2&g~dc+;-+w~i(;6xP^JkeD<)BLB4DDdnMBD6'
        'uR6-2$<nIR`T{YT!sbNqPL#Ei#WA_dGjWO&w`GUGIuyo4@Zyvulp~m&Shpjr$T6yDWgaNYC`aTZwIl}&6t*XV?kH<1OWPA=H6==S_-<#c7$hl=Nm)**ec6Nx'
        'WkDri77GzJ<uHVViY{8K0~5u><iy03#4rI!?Oa4zSP4ZJpMizKx+84MWwjV4sah0Rb4Jw->@xbg-)4Uo%5Gz){0$?2bK1fFRu8=2VVBYVtMxW+?Yo$ay=S?A'
        'Y<!s|RQgKEI(PrpPQ>W$)cW)IFS2K4lsjW_ncvJ@Rz_v=mQTT!y<C>Y$%eey^Rn2QU1ph%j2ply;QF$d)^D1+%*GJ8-1_>qc(J9EuPpKE6mez0n7GRF_F3nM'
        'Q(qqSs}q1t_NQD`Zn8g^NrUX)tS!EC!gP<CvYY(rda`E$)BfXB@5<6bxlH>vXLJ!PUZdIL?35s~zL;Ulew%k|hnAX}=v0{kVXCX9NnM}PJtw<WuCXv>=NU=N'
        'MVOg%I00M2SW}z~QE>|DQ9L`v*D8!_H<RuIrY>{A0bX!vQgCLf8@}QAfZGxLhm+mjblA@?eWrj8vH=#i-0Y?{NndZ8+h%n<R9M#AU9%cF!*p3cRGZ!7W+(@-'
        'eB6BhRbH)rA<V}E-4|lNC!Fz=p}-69Fa<nL0FR@<9Syfb;kHw_(**7`idz$bpEme<L9U1r&+A?t<W`*pc_hj_FOTtU#mm`>8^@jJIr+FP3b&@>4&zScJT~r#'
        'Hf}*4xjKuj<hwBOZ3PJ&rhuCX;6XeBc{wYe@G5S+cbc<=AVZA#Zan7evq+p8^PRYjr?bQ#|IYDeGUEFQ+!GeA&f-)8RpL(EsUVS)Z6&;~txyLNK8i~m*Eu~='
        ';6Xm*JGuBX;SEC&@15=}Zal>IrL~Ue4nq>BSmzo4L~(&fx%dO)xRZI`F+LCtJYV`JzzmU=LXDe8tCh~451O<UJ%PMHCM%s~%n1{ztTPQd$w@dJE;vImG3Y#+'
        'uXS$VhT1`mljr0hN3^Dl#Uy!Bex9_@(FB_FcTsBW2Uj*RG*Gi>R{OJR*PE|Xm5c3e<WYx%ZnKFiN41*$zvH8v9rjrJqZSPM%yBjdFl-c>k3tKe@O%_}jbu(H'
        'o1t=26IQcP*kj|=$R-@HQ8>d!;SF1y1LwA*QFuOz$VL$&8%0QL6a#0iV^KuDM$)lH0NVs#Bl(68Bp0rX01n4iO1_Go)CPb+8+_}?*SC^zWVHwq4kI8_^LC%@'
        'UjA|lt$SrZn#g_zXakygSbpb;d=!b#JoqRyABEv-#5g_*KJyqLFKFh$@4Ex!1sh=;Kf-v$M&bFU75FFupWp|_M{#Ug>ipy-Iz9?MkxQD5Vu&*Ux{bug0RkKf'
        'yg(a#wSX4Ti?)2dXeW@K5U>wp`SP#=oYKDCYZ*MuP<dG5a}UL5K$ed}fP2_WU_e%}Q3zy!9N*#{Ulxu(4s-mRoac{@eJDX+uyzqV8%5+>XXIOF;-g6X{AA*%'
        '@bj%vNl|iOAdJtNNJMMk%R?X%<W*f#8%97c0wZcL0+~4@z)TH)6bO#rYvF{l0)s_aIToe){KfJsSXdMTW{*W-fRBQoJF)!!Yk`k~KT;Pc#aaFc+4D6rPz1xG'
        '2%4Y4;g1F*-@qe(j2`)R5&3qJ_%0^}fjp8EsDVX+yonOXn}7fgfjpAY0&Tb=H86bs1_bgq0(m4Sz{FfAnMZO|2E@-77=H0rz-A49u7*Gj%fu4&1x+0IvXGcb'
        '#HVsj^Yci@2JW#<6qyEu&Li==S>RXR1Ajaz!Nd6Z#mFzxCVu`#fQJoDMzZfQ83~L)I!mG$Cs2G67?KaAv+zYQe*PH*hSXpMNTn69G3y0Lr2xrx0>xS{Ak%^I'
        'y&$RdL{e$^iChUH#h;#TO$iF)_*0V5r7(Vq-<uK?M!y69;P<=8CsNUupfKoCm|?SH0Tz@W>PLYwL}4W6LVJOEO;#Y6<OM2nRv?$;1gdHFJ*rsN3CvuMMJi$V'
        'HUy?nJArDe7oe72K&B_mb!E_?K+Uc3hnSkLXv?o=TLBb&EnB`5aQwWs<1g)S`~isP&xw{uNvRTbJ%ROc0{J9?sZE+s#?UDE2A%}?ixOBvrHsHFbAhGSAW$2W'
        'Sn>o;AgvWHwnnK0>Wd)2EAh2KfwY!LeNjL!ULvg}P&@VlwPS(E0-@;K|48JOnx94y*muG5S0G4K2>J6)CFZ*eR0tJ&$S;xPI~Hf)Q&Y#Eb#M8z?md6eAUZ?G'
        'AA3dqcq8#Ol4223=-#E)=>(E|UI2$c0%m{|27yfzoWKOS@E*$$j6mXafSd+_q-PYU{eluG{zicrbV(rl8U+fsXdF%e$3W&3jbk8I1A6!}5UmM~1c62dGC^pO'
        '3~UuZ0OI*T2G+{qfeg%YN+%8-2KKgls_vTQ_i;mKJn_6k-m?90w|T5PPrRx(oAqJayq~*Rud2Jd>z7^iu5UN%$A|6pV*ONa23y%K)(?l{F?Y><y{qPT^=$cd'
        'Royp>?W|fYXP@h8`K9{0{b_d7Y__{u^;9)?huglLo_V-ye_m#@y8Ur~LgsAWQhR?3WcC7Nb~rV1-^i-j)w5=`tM{M2o|XC2;j_(sy=<yo{ll_;Snp<s0n=<='
        '-Bqha{fuW(JyeVKVf!b1shiu+yLvfW&ws5KyXL9B`u=9GqqFu6>s7UB*84qio<BUu|5<2*avzlWfV{63pX<dxKip`|3lqFr)|(c}^7{E*TNO0R>&J(O!|9~@'
        'Wi`>&3+U@jy;$ErJnjxH8E@4`^SVg?RYQA$zG&&keY361md&Ettv9oM3wQPYJw6;u_s4nDis0*u$`+s3?SDSZ9#_r3c&ul2wYh5ry8Hh9hgZG*xYt|T_-g-E'
        '_1t``mA0*}x@IpsGd`>A!|dj<1zZ2-p?$+6{XFZYeVyC&rrCYI-@n^8`1Rgue%S8T53g@JyQ!;f)Bf?pLu&^u#%i<pJp0oAa@O2GY}QY$;m!W+&;OzY(SrPD'
        'Osn<m_HNx;&TReAw$v(l_jR_otD5`gGho{Xu5Oy!$F@^k@1Jyi*W5R|>usxv)!}qg<G-=ltNN~bXszM<ch`%@&8B_F>-PVLoha4E<ec)VrN2r=?Y~W6*gs*r'
        '+f=Qbu3wdNy?N{!TC-}^e!cx%Y3KK1@TN}brdqliTi<|*Ue$9GQq+s8cD26oRee*>lc_v7@4(j~dZ%IqkfPH*em~&$YFGcJ(`@VTmKH!K*M_!b4AqUZpzCN`'
        '(as?)=X2*$2u4?NVRVeChC2Gzrf=rU+QjhE>~?+ED!<dRsw)-J(nYP8t`3Vjwd^XoO3jyXZdxX;t7TMRZo&=REUQ`@6RfuFuT_0xt$S&CQ$IEJmrl#No-a*w'
        'Zr+BT8(rPlo21%Th9$UaVdh$SAK@k_TZNmO`NFxNTNx>ci*(cWq1Tod>t+4g?u%=^`u+d<*MIzPfA|0X_uu{Dzx=CDpZ@rN|N4)A`|tnoAOGj?{_DT_^yzp1'
        '=Wl-ZSO4J;fAw#F|DXQHr%(S>fi|B${r<oI?eG5czkB}Kr%%dVKTG4|!&ga3@R98gJifbrHNWjQgy5D-pTK(+?ZUbn6_c9R+CfS#E^Pbx!dBXQ-Qt0IZfker'
        'W2KkNdGd3$jNhE=ch`DVEvtuJ&l+4Z?b}w%g_=k3%T{GK228c6jDdx(=1!?)Yr4@U4{7d~YN2#+dVaG=wiOJ#TEpY&&?}!EZ1)k1)@DPCy^agjb_K7sxk>YS'
        '3EGAhd#eMptgVV+UWH24s<I1L*U<zBK_~rc%G14mf5YcZ{e05#_u<0Ts<qIAKWYBu!53byH`mpwy8F6o7T5J}>c!)?K+=sHdsle9?~jKdT;1;d{odC1Z`0NE'
        'k3EO+eCx+ww{3f`mi&6dUNG0gajNgH_8Z}TgjVK0xs*~g{)Hi5wf=8CZ?3-?%)ZHfe0xUy^3eP0;h}Z5*Dbc@rg?er!KeS}pS1t`|8^pi=l'
    ),
    'solutions/I005/005_large_4.json': (
        'c-q~aOK&4fmf!aS%y%HPu3I<WkG|W1S6&$7+1+XgNiwC%Yl)OeO4a4YENpK)7~3%5tzmdP3wvR}@Y*o^W!#UC;UrZ>Wd<`-JaPUZv8T|Ds}!lsU!FK|;vXko'
        'zy0$+o6WAayK48iz53Pc>ZY!?&HS#uUafc651aK<y}DjM?3(-P?&`zgyX*Nc^<vjN)$P}{kMg6oK?QH0Kb@~1SIhR3)#KgW^KWjehu(F2uX<Otk7$4U^Zqxp'
        '*>9i!(|*|O|5kiBURRq<^VB~2_|^SC_2K2`*!fwy&V|yQ3oW`AzH?zr=fcYFMd(~O`~Bx%zrZc)hibEX+|+%%?t^9b!Ls{c)qSw;K3I1jY-|^)`{uU$>dqbc'
        'o`3l34}+$aub8&`G}(Qc>^@C(4XwNHYr5}iy6<bd@9Vnn>%#fA?LJs`AFR3$R^12d?t@MD!KQ0y+kJJ{eRUVlv#ol?w$hHeXRr9<s0n+B-5dDs4Se?o!Jlv3'
        'zJJ=$GVa;1`!MT!Ri?|-y+P>SAe?Dk{aR4y7N+h#+o(}qH)_zXJNfQwg|0hAdA@a3_sP2ZWYc}J6{7|<qb1&b_t1U!sLr#ld(FCWG(h=LgZ3Pt3m<e3u@^79'
        '?<J)mgk3e}qkWV1!e$sP=I)!sURV^Shp5l9uz4-=PQ>=niX?h9y-RGyjVeNqpU|?|?!#U8;m(hib+59AajW*-px3U;Gg~+NnvKm^jPKX?FzN_q9J$}r%bt;y'
        'BN*9@)_FBr_C34032*Ho_Zm&9!g*HquUR>(73jWz@4bNSSGOK=&#_e`SUHY*uN{q4-KWK#hYH`XQ$4I6vX<vrIlN-!vs<X{MVK&b-<f0IeS2@9&o}eg&D6MM'
        '-9+*C{kK;J+MKC~1;x<4S{Hkd7h*gb^g(;Q5!sW>ve#BgM`-{0QP+$|t$sl0UG+L8vZtJ7ucst?p;WpvjU8XHH9;6mcx%tgd%ZnrdfwC%)ZLeO)z}1i&_h%G'
        'P%!QXJ)J6heNpNBnXdhs=3rE=9&7(S!i0%?@9zllI*qVqq8aFye-EJ77f6lVGe)mFAiX%#<oZ>U_ur%U%wC@>HFA%~_6;ffti7w=I|f2uyHF+T!S!A$^b-ze'
        'Hk4AnYVtVo9=)qx-#c}WeyS->7`b;9DPEpb!M<|P6aJtle7A4p-c{`9P|obj$X8Pxs6f|ykDgog^n>g*aozWL-Q;gk>3XQWEQ>fdarau^M)op=32WlJZo)l!'
        '@6qd1rbd>%D@tHV0z}_;#e@g+3a8hBNR8afwe>n`N}Obz_WyatzS=J8Rkdl>*W2~o<E~k+wnJ&^ZVp^U={_16mH76r(*!(J+iktNtvA<;^>(+<0ytqlb`<CO'
        'q25%x_3`sI=K7DK^RHX%+ii2Zy02HeZQq{1efhEb%w8t_@X`HxxhKB*NB{VrUiClO)|;nhQJ?<Fm#W$Ia+`<WZkof5jC}d+Uw=3UNTPt;Akd5GKNm=q1yX_v'
        'q=$k2;xGSd6i5vM$w45gs6d7eqzOQZTx6CGB#K(d(SaldC{Tes9mo)X9F-@~d2C6ZNU!vg5EjWiQj`UvM<FRuL?b?}$waCw5xvlKS)hzUGneMqwk%MF7rBe`'
        'Ykz5e9q2&A3d9ToS#pCfBZ|lm7aCnP3KY?ZjwLtwN}`D5NE<?yMM|NN0*XkZh(G~S8Ca=Fl#MJ3Nuw%Tj=nA$B2`Ar)|7rVz50iXBZ~A=b0rH+3zUg0sOi^|'
        'ZX#dQM2Zd+iuPo+MirVt6`Da2p$g5SfHVjwLt~qgt*rJapy47j<VIG9vP71gnAH(QWI#4D0!1_|A2qq^8;K%{C?bU-8tEBXGLbIp+2qP^Oj*aK17*Z(TQu2c'
        '9EwOf&^VFFNMTD+)Q>Wf*pUFF=|mA#Y#!uDR=^xdfaIE$C?u4Cv<gM!FrIC7SrgHLGD0?`>qt+ESc@XkC?ba<QlJc^^<{08K@?C#BUxH{fQ)5rM6PO1l&xxX'
        'Ac+F<ARu*VMV1k+J*9h1pZ{P`L=rS&<ZM|R8G5O?vPAS)<b2suqsMC(%G!wD%DPyVh&~wNMd8{{29lQslo7B4LC(^<MP8$bM!H4x(HWmHt52$;)B3zcSqash'
        '^{%WZ(PyiAk0Ju~9eqFnSrAY}0clWwKZvqK^x2ph5u1|9l5`@4A_BD`L8E{)%0vc56hJ1*n1(Hj4ul3*){8O<Ehmd@iw>xVj5M|^+T#xy6GdbwIz2pRI<}xp'
        '%X(S)dNz}UF&WTMUsNz84;nL$x-b%bU_Ba~Goh?xVMrj=7Tv`Wc^HvG)wfXCljuguSx7^fnQ1M3DUHA}Nl>?~zj*}@%EOp4Ci_WKbRnG-8fGWhiV=~MDk(Zm'
        'v%hl>&rBAz_DHzGu^^}DJdDYpiY_OJtD<tCzdr_#38gJ%){;m?adCRY%vuylSsOv004TGTMN*a`<=9CVF1s8%8C<>7FekScSn)De+o+-{Q)VrZ)I~FvGG~>f'
        'q)fY48B7tzWKed>St&^>JDtHKVN9T56q&PDl2mjV?v%4yQc_k-<uGN4aV5)kT2w|RT&bcFQ{{+p%HoL(Rgkl2lEg$$s>+;YlOs$cgLCwbl!}F!GDJbn+DS=S'
        'Xp*7mw1hFiRHjxJSaur51lu{qTpm)66t|ScUG#{VvygIxDWKA;Icq7$hBP%Q_oQ<MHDl4)OfqLdr6eteQJ%g*kbps<7QxG$Rh6>rf;gG8u2Pm=HY9UaR+8-0'
        '4VnX+dETry_f@hZ=Kf!A7tRmEr!<}O`x4(7{dwU1?$*^Zd9|OrX6hTQU#v+Doxbe<shGNYx%l;m5v+bZ?)ykT1SQVUzv@TOB-7cyk0Vp1_UN~3NhD6XQ%ScW'
        '`SirnXRswtSCf}<@-q3dpSsj%pe3(<ehDQeO}e~EuQ@Skx66AbS(v!e6J8c4{Xmf2EV+T6EG#!^Ks{Ag`ggKtkWH4Inevmg>=G|hQ<qYnfi@K*BEiXCv2XH{'
        '<_xmQpz0?;#YDYP%m6!Cl9muW(ps2&IV7KwOVUxABr|y_Cfz`iYvy$9GL#r=Cf?c5L&o%*hN;S-3D}Nnvgy(!H2Vo>pqormJSkElh#e0ZL%Yjwc2oPHuQ$zY'
        'vpVgmEbHyASsj$@X*#OAV|}8xmyet8f0T~F9i{PU2l6Q4_tNsL4%?C2O>xI@ZZpmu^0*y|TTgM@ac&2<w<U3#Def@N9Y?v-(TXzm_L<yr+)><HaEDC)PRCB('
        'np;hA>xp>c-j~~C*2{DY6+SnuUfN9mPWLvrtUx&7;BMUD`l3DDsXxt#k}f@cYY(5aw;SgU>YbaO+>mlIsg`eX{U#daWXcvmrMNdyg>s_Ve4B8Xty7dnJB!CP'
        'KoiyTWU%Z{B_2w1$<=eB%O<UdM@0KJCinV%+aR9}{@xKW+vLHOH2FZrqFFuFtKE9@bt-SM-Hkk{emXt+?Ic%on*T`>V`-*m@D53SDH*;v?-q(rq1hDb^cI$S'
        '3(Ka^mTikf_-9cBwk?ve`Wy<&_fE(6PRIAoWY@DS3d=5$WEZa-3h&vr@PSPc1e+r8OC&0Gi9~+9kOPsA96Y4~a5w-5pgB_fmLQ!kn%5u!Y-#}wqkY{T-OFE}'
        'qo-bUhsx9)2yfwsGl0J-egiY$ZPY-b`A$Ee8Wgq3S8NKS`4s#%$_h5cfNGG`TkuO{pvk9Fc)l$>-xi+l;NG$+!s&|$zVIMZST;ozY>H^u6zN_UIlh&qhqE{o'
        '-yG>m!8{HN;0OSY$mbYnlE@qeP%Z|*VFC6S=!puP4%3-BjNiln^tLj53VzN*c{YXS>q#RoLWac>8j76%acp5cP;<$d7k-I2e$K=5yZN5qBOOTI7=H4God4l>'
        'm;yg)MShYX@@s0kiCJC>ACdnN>_U-%EPgubo~0=jAhj@{!_<4^khBMI@S~^%^z5aHMRICn4(kDWkT1RD8Qpt^rZliIMY4`6l2lXgkW@35kj^sv60wr)@s{uK'
        'fO_ZnLoNeqPVz;N;)@_M1;0cBz!tHD6eFjz_|0_$WC;-2ED6Y(NCZa&C^3G<bx1|gvso69&C-BumIH7A{L~_{Y5}0409jWLC>L)^X7_BS5(7wXe&#~+1&roX'
        '7*QfMN6u*RXYp8n5tE|yB}|GMsCAY<qlui3;+II^JNUqO9624uPohW9pA-e?<O>T(in$_5F#{N!Bq!FC0dRN#$Elxtz~n3oNQ#l|VE`NkF~N&J4^dh`eHj>P'
        'A#(tlm7$~<nZpC>Z2;8U@cI}7Lsq&>SqVsL@!Ni5OQhDw6#TRSLQ3&%;rW`-^HZ*YZwo+DD*`5m14f|)Vsy{|ILe4AaxfHtQ8~m?Bg81B0*pcdMoA=KfC3|?'
        '1YmR!P%b6_-UZNsaex&FfDX2FfE5{lxx3OM)(Zg21<==*XLR-%qR!{8$N)qF{@9x3`@Q8io0i{Qwzh<xvhOf${vwwAUC3fP0SL<oS%=6gNmXR=p#@CX((kfx'
        '5V4RQG06$QVF1D0xFS+W0diCHNne1;R)8MzkQAbG02YaOK)D17kW+{eN`QX^z+_E8)<B+-Heg7@kSPrnzqL{P#zymVLpGFHP+<5A3hdkON#X4!tOgheM2<fZ'
        '4zL@9<uA%K0CnjA2|qeV03_=GicA7H6k-GxP%a8EvZVk?R0T+2D8NXc0r;r}jIdb*hvoZ+1tcDwx{MK6NWu>gKLVhK3m8t4fEms*>I+e*{N+SS@OutQsBEP?'
        'u-o2Kb=NGv%jAxHe%`Wg+5U33d8|86ys9^w^<f{spS!GA)!p6oaht#E+s*p%VSBw;Kh>MTyKEQhhr`KSyXL;$Rr9-gw*0!P?wiGSR;`w^&vmu@QhnY2G`ndw'
        '+uf{ss+zmQ*S;Oxb@<l)sIF#p`{Vv_uG#)h?e|-d*%4%RIIwDelU1{;XU%F??|=JpOxI6`-)-*eWmE0yAC~pQdN(`t4`%b~u39bXXP!m%P%YYr?Vs?aZf-yC'
        '>g8-b|D|5+ny32e`<uOVM%p*5SJkFjw=el^LhSbsk7mAlxxueyI%@r~jbtyb`m$|eYsl^4BxM)e$CucD)!J}V?bgT7+XgCp^y1~;i_c!Q_iAoe_oqFd@#EAo'
        '4#J}xa-MP8V_6_0sXz(_<Uq$4>Wot!DMvpCDp1B@)VAoUlNl#bi=q~C8AoH6Jm=NZd5WGpn{jZdF3FQ~Xeq^`=|`3d6w&aZmxk=pQkJz*#%b?mfpShRzBnRN'
        '){QdGn6;PYMy@PS#*w$aY@yLj6zD*Ta^gJQiz13hf{2tTOGGX-CFyOfD=LbVq7(VDL>baL7A-V`@*+^xR~gb;lER}RBV~wdSyVl$jDS516hQJ(1r(71nJA)w'
        '6sVuC1>KE8NiWhF0b7cq{c5dHrDjpNkep;l(RNlFl#NjOQCk#|2AL>BVjDu`*K`y4vP2nGEue^o-N@1dWJD2ZP^lSlaYPbDWI%poGDNntMFpG5iP@nnQbr0}'
        '7FGTxBWPR7xC1@oXB-M?*txAG6L}O-MA;~yh)@YO6H!DOq}gnS(w4qtWwR1xBM&MytIF0jx`{L_9)W-|bT%cQ<>_T+%Mw}oIH*Grfzn6Tqkx7xkcLha$`+cW'
        '7g|ISX;3cPiL#}p$a>956p;aynp0(o$d2tY0=6gAeR_O!21PW|gwWl{mbFoa8@aMX^Z@C6*;300N1?DEk%3~y^d3>PL+izb*~rUF1Ih^4p=d7K=j25wIX^>p'
        'BZD%M0VT7&MG+~`oEq=S+9-p_qlg@+JL^N?%0?%OWlN1d1yZ1ZP;)XfA~q!@>ghxZMKm&yMJLiIB99_6D5BxH2bNA`QA7?TX@i4#_ArvBBl)t$Ch0^ObFx*@'
        'k@b)xv&&8s&&g!FqC`2fvIV97lgEvtf+2a3ku;3Rp^Ri;NES4594!n<f`-?lgCUJ1Y{)~9(Zi4o3Mmw}61~FZtfv{7H5x%<$LZmcEGP$>gqUuVab6o&c7AQT'
        'sT;>opb2DBXc&@*t<W+T$YgOojw(7=7%5|cjqsOerko&7nfh-s0zrf^85C32!pOpQ%32z!D7`s)YnQb;l2UebH7B#yN2;O?OV$EOO0PGk=rY#asG@Ukq|8~+'
        '?#d$N#Bj=z5}&~oU`!H}`;s|JB}sO&87sF1jLD)FlS>$q17+l-QZOb1%3DgMVN4_QOEZ{E;cAytcDArTWgz7!aYN{^WVCfTOD9K|9E>Tzm<%XgD09|Nl9)1N'
        'uNE*Sm=xEtFjIy<<*cHVlyyrgW2X{b*iQ8Dl(UesG*V6wr!4Qt$X(<trYz2svA>iuMYnd4ISVRB>=a=81Lcfp`l3s`WzM2XNm?*O-`yo=S>*^5s()ZqVWf;|'
        'XLR9E;HGyPec5xfzx`yl^tv~eXZ)<*>1R3ceute#`>)p9ytQ95lN?FX?|$X7Z~y*>{R-NtP2JsEdtm+0+7Dkz-X!sd<TB}~C!Lz4Lm~YcXnN|s^R2?Qn4iR&'
        'ytES_anja-4yGwCXDJ@&$TrjGziN`nNK|@y*)P6CswzpY0EyL7r%o>W7Ee@Z%GR%2`kWdtY4@atC0z%VK5p{UqzKMo3sZq3xnIA~l5v?N%DnPgf{d0{NjK$g'
        'sbLa#b5oZxp260C_oT|oNz%mm%%q(XqiTA*6@)@dB7~Z(2`Y_D^qSzO{44b!J=qc^&SID?Xc|B!(b52-DJ5*qV6&4=!eoPy#$hoPF_O@CR!x}neKS!_NbOwz'
        'vg>LCDsH*iP3?}p-ZZz(>Qt65>+P;tjT|?%tRJe)?r}4)|K9R(^Zk#~;h>{lKJC99b^Ts%p4Hhsa_cE>H_mP0+>XTUrnvn$cNpb%dDw=89j373ICeS?$LF>r'
        'ZlCMk0?n;S+$NWM+)vWfQyGKj*2^@74XBtNXYq-OY2+nGLNftw&@N8nwwa!iZimF@c5hNOt$gRI=`&-v8;^zQq@c@cGo62556^8hy?Eb7Q)YVj1h>g_l!$Yb'
        'DR2+>a2mLn0+$ou@qJ@qZVV6NeYtZ(VN~xN3UfnBgoi@^CN=Y9B0a$3G;)<GuTJK+zqzmE_I*xf;Qh&THnn?S@JU~>6W|t~PKj^hD-IsX<J<U(3-1eVvMpY='
        'i$9P{Y*zboB-fj-QyImVL+WMbA@zXsVg>(rRKN+m{KInrXH6^q>F}C=BD!{b3jVpuhJReG<)4`C_}&RPAKLMc5O$VN;n@^ku+K5}{G-%;U{eJC0r$c1Dfsas'
        '^1U<iDda%>C5LbcIA~is00%$pNCh~|T}wc-2(YPDe34*Zx5wDQ;~!pEKPprG40sFq&G<nT;BSiG%nf)OS$OcB-tc|R04Vrvlm!S6ccD!_mBK4N1;2gq{AO;T'
        '$+z#&<nv1;0-6N@Xr2UugRcgq;>*EwU2h(T1#lqj0mussv<74j11J{*;24lVl6;TI=NRbDN}P<+nKH_<Uko6Z6~8;C_;OHrHpPGtqxzcWyPDxsn9~vw)LTS0'
        '#efi_Qdq~Qh-?bak7J%+B4u(fREofFYlCJ}L_Wnp`bLli5I-q5B*e%Z62Kw(r6K__ct}JEK<<Uip*?^DAUq79Tudw?#K;_uAI_zFy<8YV%w!5Nfb`czGD(V`'
        'Ng^ks%tdG*ek>}Zfv6OgZ;JsLMW*m<3dirQxWJ|e{Aw2XB@*}}#Q|W8$WMv!Z4m>Xf?rc5VmigZK$-*$g6Vh3swseoGJtHBEh3`m*(?X(h(!kU=wgmP%S1Xr'
        '))f%XC7^dMy(yX9v$>*@ujYJ-2}xufB}&X`QhY&3)=~B%bQIs=9lxFOro@CK`3@N^en%nja~6?r&gl3Qd|Si_$g2UGeBl83EI?jO0rGo@fyIH`06mWcXz~pp'
        'k7NPTbRd?CcNtg&<o6sP@9G6#iUmM@IiqvUkYX-ViiJxUXf^!al(8kIXi;aM7=Di*(37(KnN0(g*ImT)a`O&z&G^$8J-@pW_&xo=pNue|<{W=+IDLVTVq*-A'
        'Pa1%pa{xU@pY#TpGK^R<B@uJf#bwM<*Zk&SXtEiZW1vm3fb^UOq{YY_fK^M<0oGD@fS-Cmz4d@{3H(M<hEQ@Xh0k3}!H>{@RScHj{9FEPb<3Y8Zf%L>ljiN0'
        'Pa*`FE}`ixf99Lv&-OC!uviZ=b6){O3_v_cbs>uv5sN4h3l9;?@zsUQ+y_jcGk_(2kcn%6juc=5%{eOwa*}i!AnN412r>W%U`>|<%%hQj(Hl9?z5o-SAy-`T'
        'Yak#n0@jCEe!qQS)`WY9jWtd+gn#>uH9WtS@%+r^Kpb-X$$XZ-IMwkNr&|7GKF1&awE&5W$T?cT;#5z*M=T<f$@Y+^?-Bv>)B_gU(m6DM!vQ!vfaA1W0y%%`'
        '_#6YX%*pl`$eeh9)Q*6uiDZs}_ALU&<vn1%O8`uf^Z>a|wntEWjsV~o$mB@!go&v61v8-eGeA5WL<xRWRs%_;aAxOYU<<{k>aJOS?|F23B+vUWF56%3Hjj1Z'
        'iC6Vzvp#Ij_;Z)_s=B+oKJMLkeY;sdK5VZS>!*4%c$e*B{ct!Pao60}yJ~({&z4_T)qS(r&Z^aN_PMT>U#hR$pJq4BX1kkJPgQew_}aI_6A$0oAD7syZhzb#'
        'kT~1lsr`NnGCP9I4u=NrZ?bB3^{iR#>iutDj!OLL@Vm`@y=<yo{ll_;Snp<sF4t^c-Bqha{miqd9;!wAu>BLh)XnYZUA>&G=fBj8UGr35eSfo;{$2Zq^{U!5'
        '>;1-)&%gZs;nB=jFE{wr%;=y#x)3`_vX{*;TT5;aCw&|5K6bv)8gWzY*2mAK(e9%W$A2&WcGcdhxn13#b|%M<w9Gh*R1`e{7{wEZ54a{D1g=m(a`+f<<*7s('
        'MifEE>>3ym=%7}M0x}q{cJxz-Nd_Vx+n#ZJv@8k~P$i}@B^EOd`X$80j3b%_ifFjV4E?}wS=L4wM5-)N&H?0QOD*RN>#{b=AhH)n<jNA!Rgu3mpp1B}hW%O$'
        '6OmgG8DU7nA)8F31d3=RK$441Nfc2;*+|iq2&L5MCem~uT~rz=Q`WI1xm8oPtYc>oWhiV}){inm_OKrXkb+bJMKlt#>4Hr~6cS28YC(4-Q__#LM48BgG_6)B'
        'A`3E6M#%O>%gmH@Yr3M<7DWW=U+WBsZ3rf^<V2tLD54P)kps34D5BvsmLW?K9n0ECT5{@9TpW?4N25rQYveY~sIq>PVIz$qa+q*r3<?O;gqVzgZ7K1QUS<wO'
        'Btb(nCL@b&%ht4jvXMg#&BTn3ktpfeR+RN@`hc31C?W&us#%310?9S2%N80PC?jAyN;IMq*|J2IT=#88QX~+FG~KT~%0>p1II^K^snIi{HYZ{i)gn%yYy|4?'
        'JBb29<sV%}8e4{<g_aSqeOVhB6cMVbIh#>xvS@^KuB?$Vh<sThx@U(=1B#dC*j`+iiM+ftpp1a+iUMWC>p&Tuq4yoVK_Q{~Mc$%_0w@RJ9f}CmoAn;%NT^Z^'
        'W&Mag9O7fyQlk?EQI?1tk3vSorlhewok*dGMrQTWi8P96cx=|viA;u~Et?Y!IU<`RkH`&M$eArtc8n%u<g!)aDcPZH1fV;2MrK6Wl0-3Mwuq$67SnX3jNwP='
        'iuNF5&a`Ynh?DdI$f#jRC|5EtBGeKHTi8Y!#pYm0sG;oWFApiekU(NG<}9ZfY26fRzPJ!LC=KdPrW<w?uv89I&LnMBv`vvBW740}B_nvcQ3|K*P-{ig&7KP|'
        'WfYx*F<Dg6c^DFEg^kFG;-pGPUl%1JjA^6~9_gzPMQJ8Fk}QlwpWQ06)<&wLIz`Hy819O8dZo<Bps1oFxiV{kq$=4pkTN5KqGDMq<%Dq3tosb60AtdiEUL^|'
        'CrM(W=PYE-N=aE(%;hYV96@q0GbtDos;N`Dus3DYI+YQ^b=mzkWX_Vw(jJ}@!%LefCy1M(sX{rnZgSF2rm&qN%uWF`s3Nt1F`?Gt$eh)avh3OynX`UUQr5oZ'
        'l%2l7vNMI5=pi#_8KtBw@W|NnM(2caUvw~2=B%Y08-_-ucyd-#lFBY46PB}{a)b%Bmz&I4QAx5Bz37a@xf5&~B?V(bWejsxRc0d%Y&80^<z|2P$?nZiKTFVe'
        'Mt>f7zr#kO{a5Sl-I}ER`tc@dnUY?3qMed<Cg}+DKkP*3?ryC;vVKKOGNy^9PskFbnMC$P%Ou?0h&alYSS?B8BwgO5;YvE`uUtm5-NGcAo&2<4W=SU^{WSgC'
        'GuSM_z0yL|lQ3%PQl3+$W}+g5DbSSLPjM$LdRO+INtQ&v<TCM}#MhJV^R#E4Wwkg}qLUFJy>ye8NeQSk(2@`_U1g^WZL(4(;zQYt0AdLaM!HO1Opxs+2w}Ki'
        'W)!!Th9228!zz=pCF#T|M{lj{WUvxbF<DIq$w0T8oNO$oeJ@3y^seMmMzXirDbX-xh$ML>r`uegQAMX~?DX^8q<Hb;VRt~$EjPQVjndbf=C)a#c4U_IcGs*%'
        '4)a>p57lP(xEY#NwS3%s|EqL>?kJv5J1IwzzZaipb?A=ZehNH}gQp`60B}nJH&ftt96aqRcEDX8w<B@eDQ-W(ZQ%x&l0>ej$jt<~M_XJ961d8Am2?Y<uF1oj'
        'kc%mDIZmFg?S6BUyG$=nm+k_<CC*o-z~d-*I_z;SdBnw)i5AF9xRb{>3FICg$itg>iZ^giA^Ld8Z1dBltZyDwCc~i{2M^=nP`^!Bv6<viyswk%T<!u*C(Ys#'
        'Po7;p1uh^?_9ez6VmjTRjJM<lmXoP@d^dla#&Zfh*UtkkB&tku^%fnW>@KsCaB^T!oFrH8EE03I*2#3Dx9&Bo%)aNzL<2;(S-ee9H0qt@R&J_77RXgNT;p#t'
        '$=^n|<o2AU_3v9nv;Ew`!QUnYDku6w2sa-{M>nhesif=8*QuoRb~o~*!;z-R{DhNC{OLI3VQ_$a7W>I9H2Ju0K80pe44i*XrBIelp)H$Y;NWsHMPO4H$)>P;'
        '?{s|cbbRl0hEH+o7lwKZ&!>oN3V%xBsJ94giXhk&!LTVJ-?buuf*-Y{<Ok1mxn&-Q18@KuMa6HA(gh27%_6|2=F~qF^&VES-BeorDo6M7*XKyX7X_s<6%@kb'
        '_<<SVvx?tT0z6jpD~{nuRRf^#YzoUS5o_3W*SQkPL-Cb|q{;@qIlbajXtpi9;ZvN(bivm@)E5bSiYV9=0}@J*JHe7&B<Y?(SsaRQjx_6@#{tj`DgZblK!<65'
        '*=o;!7Xv8UfrgFDG0-h1a}4y$1y0N9Of82<0r3U5;wwtUSCl$lLJG+6m4o5uEG)m~S-y$_)Vl%kVff-hT}1wdEI#<&8TeW*$`V;5fCQq;7r;P(0B}e^GbsU0'
        'zES}B;x9u+X?~@LNFW_ALjsvtBqc`X80eeRrI;@%#Z0CY(}JH$;s<!m7leQe?0}9^d>v)@I*KfU_-QrE7su9@7>y&32?l;PitiT#I?C{M6q$lAjzi#6@N)%`'
        'Z;Qwm#}UvvAre}MsUZ@f2m$s`3ZMw%g(xu#P(T`>#9R?2rU3(s<g&H=a4sF7&N)E20I~$~j5Gm5RoYxt$sd%{{DL;(B2sI%gsLR#IeQU$PG7<tFMysK7@*Yr'
        '1fS*4@gnOv{xq=wP*Qva6Zz(h{0W`Wmr#}T{GJ8OH+BG3iO8$*yG~M>BKbYUR5OICq)#;iOnEcvAJCLH1P6co3!*BW2dGLwZXb~HkZ0sP80yyLPDSKf$MB~U'
        'm(i7E3VuGw@w-8eZ;OFE;d@Mc<9AI1KlwY5CzO0Srup;bC126eGjxFVMF8}N0JQr8pvMra$N<a8hO&(YFa=Kov?ZBC^OwmCWh@O~?AQXP&yhI>S``P#SkiT&'
        'FOqE}+Z2%WkPfii#sliDM=az3^pOL=*Td_5LWVx|xzj886O}A~x|9V_@IxA)X9oxZo*x4MRnMD$Agf9TX5u-%xCA8XEMWN80|crC2vi3ch7JI6=>X!AY*T3g'
        '9FcDi1rUY?P%Z}G9|ObC9w6!*AlXN@$H4R`2N0JYkT48@WS<lOWf%a;&;yiVB&#|=02x?v7Xj*$%rTIMA#)70l^&;Z15V|V#Ua0&3CQ{nbP%Z&j&BRkAMW#f'
        'L4;T=!XF3@{8U>2WFG|IF@}U4odb}K5deE2_HU2@u;~b5D=rDhUIMZ)$^tk5Vn_i-Edi?thDO&NU}T)kF|ZWU14hQ_Le~@#+#WFRlg!}&_81V{4lqKG$bix{'
        'D!@+zfFlCx?SRgub9lh!KKz7^IwPSornd)nxO}San&o$~-4Wr>+hi`=U+y-Kb?1p!^=7j^?49{@m-VW;ySqMat$BUBSwB8(uNUj5dNX*J?PC3KI16>x+}FEm'
        'epk<yUsu(Av)In6)pGW^u9jb_uiKwyH_c|dn^jL$b9eaKx1&-I-`XFJ+N^GW+#iQJ+uy1EehV@?g3Jy_gzj&$YIgOkS?%imZ(j~Z{ps+#&3(OWs$KoVvVK_a'
        'W`|zJY+l_}t400Hv#1`bMf<S*6TZ~V?dM&+oUP}-)Qes7R9}66vzIPS`-b(Z+BEC^u2#>#JlOx)XoGeiwE2L&uNI%{#XmcI(dc9U;A&ZKT9oDW^Sic1&@8VX'
        'A07@z(W+yVy*ff)Z|cSR{^4<VxRdr#e$+OoaNL#VrI7YEJr>lD`#ZO0TQ-Yox8BV5H@U0#ukzv4z(3BL)(T&brMCFIZvXRP_PA>P`C~n+tIb_&)7|&aKfDy('
        'kNcu)Z@$`pR6XCmEtvLR-4dG}w`hGXwGXqK#}>B!%|rW=Cq?vJJnie;t~br@^ZowazTww<$N6EqTR*(K>FlPiwoUuP4-c&?w2ake@p<;8{mWT%|FBs<wZ1p|'
        'i@*G<7NUjx=1;5j?DlTmI?rtV(B7#n=iS%Y;;w4$pU?blAGo?{ZXervalL=i^<8t{?5?+MVXO|P*=qM~5%*PnS3R^2@%^*w#p7nvzT<WK|HGEF@}mvW$M*X|'
        '7#-ZVUC{PV*zPt}Yp3g%!nxi&c73f`wIzSO{ah*Q_GVbd<;}7Rz6wrM%V_K1ly7e@qP0f&;It0HYb{!lyr>uTa-of{b=31PzmZygKhXGUSO2DSTN%XCNU5Tg'
        ')-T)J-&iA69ZYN5xs1#C+}h~9R#jMN6+*0K`{edzZsyBc2Y<Znc74|te&^1ju7r=v)??Mu)_ze(+1|ibV!jM>ErnIpG6<<}{EckitX5ikqfGnPqP{W49`C%V'
        'pPKqh=gz90FLkhXF1@%>)s4A{!dWSo(pC#SSHig<Z@e&-zqy$&to5p@t!V8MZ?x;&d9hyBFZVr0*Q?+EuYdK&|MvI)?|=XOAO6d~{PgLM|Mx%q@$dfaAO8LS'
        '{M~>3*PlN9?*IJ9-~G+M`@`S-o8SMZ|MBV5KM}2t|Mcni|NZZN_n-gv`OiLm688Gp8Xq6NA}zru+aGX!cm3ji+i!%@E|)G!=R`0IV{b(3SMyp~8KVsg)Bb*8'
        'D&?GNd1O5|wY_nnQp@E$y17_}Z}IhebiJyU)x)mm4YqZ}WvG@5F%Qx$+akNsQdf&gYq@aM+zPR*oD3#98Ru>(7NT`;HNROz(;DW*ecM`csFlw#w)==h>$ARP'
        'ufsyz)N`klzKQdCDV6apds_y2SsM}jyz-T(MP(MYu7mc{dll7-D^J(@{TDuO>gSWKzqj>QtJXsg@uc||hgf*M-dtC!>h9~VSzOn@sTYsm+LCV5u@8mU`}%lj'
        'hpXFt$lv?={%yJ?{bMg+Jb(4$FWdHhFP{AJg}q^}hnuQ?ygEdv5VUoz6N)x)h-1$3s*Qi^d2{{EVfMG|H*wF@$A{im4-ajyy>8i>o96i7LrnkkKWqQ@{{h5R'
        'XZi'
    ),
    'solutions/I006/006_large_5.json': (
        'c-q~a&2A(~lHczO>^mfQuBmqOZ{NNybkads?X9~(1T%xI7?GJ&X0m!pgFQ&PXt9zYV6O{7t35~u0fNqgpqJ5nJcc5ZRb)gkBADj(cQUsNGic^l#4pUv&CSi+'
        '+<*J0f3jFy?Dp0EVR!Loi;L^J+BH|V_2qiAzr5dWKG*BZ&HcW)t8Ono9KXA{`gOhBH=pbF>sGn+(ZyhcQ^$Yd@jF+WhxMxceEo2H`}odHb>Dm4Ua{U+?Ty-Z'
        'e>l9eSp4?!KkbLj;kW9;)9Y%xZ9caEPhUO!(;uGyPMyEWcV1}Id0|xdMd-Y+w)4VK_eJcy@b25+KRv^(>icTDf7sT2yzY&udt>U}Sa)x1x;Hl68(Y^!>OQ&a'
        'KDzf$e2;(p)rV2h(kr6vN|3q_qPq{GyANWz4`RCyV!IFGx)0*J58~75vhCiOx;NI{8|&_kP4~vOdt=*`pzA)m?>>4^r^!~oB3sgv^6c^YN%ibWt$P9Ay+G(*'
        'AllP~+ZU*w>_0vI?B2}TsWuMX3xw_k;)$ATUNZ_^5Yufx+r769le{!3(5?o>?qfxU>Y_W%WQ%v7J)Nk#{x#{wNdxL9dArXT%#;ih_3UNOU@C@udp5M+=4sNb'
        'he;`RpCs8HRL{VZK25^z6$x82IS{2uVmI0D-3z4NAgOvblo$hBe=IVSeW$0IVN$65ak8%kJz@%{i8#C_;xMVIJ$v6p30;!dy+Cp^O3`~7VrX$+S3}PQne0x~'
        'Gf7>>UR$dkac_7hO{dA&zUDw=S<x=CpAoC-t3~et7z16NC7qV5ooV~ngLJ1!Ild<4o-XJ~ef87*P0iQ@+t-ZVtH=<upVU}2*{ke~Rfv7d)#K8=SLrl4r`P0+'
        '7$2sE*>kJN^o*Wm2)gfG^)w((YptJ=X77P|-W2s*XmTgo4SH=-*L#MZek3)mxP6PD)wFbb9s#-DE3X)`wmt89S_|w<m+FhR_p0adQ_n*sZ%-8VYgU?NvU;p~'
        'Mq_&l)$<R?_vIZJlaj%xrTZgm57p0TZC@F}jF5Z6@bN^EzdHLv^|u+Z_N399Wl>~_Jk97sPjtP>D)k)1p;&tl)f=;@=fKdZa~67SN;vcv`pVLKDidZj+4cKi'
        '?>Tx;)$?j75kuqyZ>-<VXhxHJ57nF8P;d02-ta}e@r%-_hJ{`gd4ISwGls6OEPjT(ugR$wM(M>-h$ZqcqYr6jw4fPHHhr=7P+br8)QH_{6UU+G`u(gQf9ySR'
        'Z}6i2G(5!_@?IQ^Gr6JOgl5>4Xr|5k+S>1CeSPS~fcqg#{lc&u{_}`^v0K*bYTIlscbnUXeY08b#^Tf65V&bO-$&=H^N$hmj+8F$tKF_%-_+a7<z}}(%$pqP'
        'j~yRqb6;<({pRWOw&R$OT0Q^kHv4YZ+^p~F^?uiv=Wn0??B25%LO*_Vw^<#CFaF6t{pT0`Pj>b8bF-{p{^aMX+4lm*$9K2Q@j}i$zx!7oP5~kmkRJsymJ6g&'
        'KxPz(3>V0Z1O545{N*GNF`CSCc`Qmm4#VU4^5Lj7MJ|v>2}q|=qGxk;Dp7zDDUeb}exvD<N}c!;;&d{;86tIdM1&$5w~UtE(MXq-kq&GkQ<jLW*JM#Z8f1&e'
        '6>c;>kuR&*eCtS|Y^(9rDDr_g_L}(CD4~eP8%=Ar<ET(X<BjI{t}O9KSyR+C(i$Zr3(_NPP(&Wn)wD$cMG%lXx4y4EU$1@1QC4Tz>xqtr^44^OA%SN4I-!U_'
        'J<TW-kOMWEp|Xv}_l=C^cQsdZ2r;Itj4}c=7DWUL895XY$bU2$F1F=NL-<`SlqDjzeKZk81RB*$LII7(v7VO*oE&;oC?W%jh0>X|na!}*u_%y%NyvdZnzeix'
        'rJ^#*2w|7iq6~BG7_J(Ba%}^Oh(MET8&O0FG%d1;uSS6rGG=>^PN8I^L3-q<tR7_$X%rD?OmhYWWI;d~{<UXF$gt-i&Y_4jsP8*}b}|YmB2?JO#j|U*R8~gp'
        'uI5!)HR78`Pi2YtBGP5Gh!2!uuR~EFivo(ED3*6+MU+A0QADWJwGU-w#E)Y6cy_Ip&aA5iRaTAojTQ(+1hUs5!(PX-A~GnVaV@g!xLUAfWt2hW&W^~Vh){|h'
        '%8DpsnPDue*nAPCvLa#wMRjHpiW%lQaTfKl9sa0ML=)?a*=ik4SsC#o*wL0HGW_+t86j*^MY~$YA`vRO7BhwnBGyV8erJm)MM@~u&In?YE4nm1XC*ePXoinO'
        'Fr<lbgpZ_QNFe_xnZoTxd?Z`A-7Fu;!H~wsTg^xEFeFe0B89V4?u-H&D(c#%oD!OeW%LSFAfgluicpj7{^lhzD6L_V%2+r;rfBJkGB`QGs<JGM$)Soxl!Gx@'
        'R7s8UFs2BTQz$H_3>DAtzeyKe7}?+CqXZLw-5+IDLvjj7GUSw156PL%<;Y3Hm>f(_1}7)f(2`Xa$&nL(;!9bDkt{joKxITxblHm5tl~&h)@J6^N3y&pejJr@'
        'DkKYgbU7uGrIDyGQie9=R7tWloFCt%oI1(UO=n?9sK7ks6ib#CQ;sXnSzaD9v?;)tCYp}Fb%V|csraJnrzxjqazaj^YG9hGnw%9=Dw@S0lTqldi)NoFr*Km1'
        'qLq`BQ#v`JO%B!Ta*8LXtdl~uT~0F77FO|`bSA61BSTI(R@@cdfG6UZV3DVsO3EoHi;`4MG369gKuOBxSaMUg>*dr`YFl<!Cj)D{*Ar4B`*>b&ws+NFGt9%k'
        '-eEf*#^0CxtxtHLeczGiyWLc)!K3}q6;of7gK*2Biw<ALx!=xy*lCoXK1`4eZr1PP19x@cZw#DGJ^R~%Ha+k5I>Xk#U6>_R3<-zX@6rime)bBE)1G?v(*dew'
        'v!yvSJ)=u@=9~S`PJ!w-kDF_bxmIV%{gj3@bHdWIDmEv)xi;WyzMt#zmSbAn>;oFMy_hvW16>|kkG?nufsnzcVryYIeQ?&a^nYsj#$w(~_PGbqMw)-B!0wiQ'
        '_IhdV<seKn7z_qeqG8)RY1gFLm!9#mFEj^MG<Etz#Mxec0+-{6h-M7(+^Zop+x9DlK@YPpY352Dul=X7edV|NxgF3q+vcWOzYJTf>fOFsA06435wh-H^#dn)'
        '^|1Z+qv0g+$uoZG?LT?&2hZ}PsnHX+nd7$8+;)=N=V5ymcAUdb)7ZoLq?|k8#O-I)gy4F@16On4Gy@J-6vyJu?Ux=eaQ7w}KCDQV3!G<AY$o@x;IzX%ObnDU'
        'DSi$-%z&r&H7U7@GAv_x>z+BQC~n4tEA_r(kIS^-FP3<|HMq~Tg)bJ#b&a9UBe!qjr4W9+_qbtG&wvjzb^wvT&G_>ov;5X}MQ7Ua7s<IdAAu;B+)g_y#=k}X'
        '%vKib-*@n|xwhO9ynnvYC^X~Q`m;7H-oCGA>$AZVd@k`u1Ak0#E$8*mkV~F?$$@_)P}HnH*X#Xe`(-X%wA)YIss8-(ti2cEv6q3tLG*SQTpPW@z?mDwrcb+s'
        'd2tEHy@VB0XeE}#z{|>^Fh)#a<gyqnn8~5Aa&Zm@#T>nGa&Zp!(9EKci*vBYSPq4kclPj7!9Dj9@)jBFaFip9AeTi{Vp&8hH@`$;jA1oa9*4Y}469S}IFg)0'
        '1LUCrgPI1&!;*Y__VPYEbhpPix-Wk^#jktze{`n*Ltg%5p@i$f)fFvoW`MRCxibjx8vrVA<$7V0n8L|NDKD1=p!a(xrU<Tt-(ci^gOmFWT#6`{MT}yKB)3{g'
        'K2;fW8XUlBU~_1IGp7T91K>0mfYUHC4Q02Bae!w5v~5rTH-SnzKqk`xdf7;t>oyp<=K-LQPq9Zj4wqu2-w^i_UQQ9k6gG${tej#b^uncZatbe(#YpIdOEF?T'
        'v^?~}rHEQg5djo(M=l02MUq>sB&QgzU&$KZl$CRg%!3u%caeAa;Wh$U97e9AWDpzx{TP{0vpKAjb2tD;0LUZ6S2+ZJn9U7DsS?2#C-+|f*(Yv18sPO?`Q!r-'
        '0&;Q+CzpknQ+T;|9n@KbfI^875IguHpI%2fMUuBjGG`G28gYTxZi6xa4*A@T00RM$1-MZFc^C}{0RcEHAfIO)fCG?i0;Cnl$>);fJRq+K;D`YG5nrEn2wXy!'
        '=@J@wAV@yi8F^65%AHCp4?8&d+AJqGs{oDnS{_T1tJX*^jpTtKEl-4zJP@Siz8E`}<bOG_Bm!_)d8|NrKuk*m96CVkM5`kCNqUc5+DJT#-o=3d$ODj|AV7v<'
        '%#mXE7mtXoX*ov%*pH-3#`t`0u2sH505A)&^7RrHur5g+tn~VqvZ`8cRij)MQLb7^?&&A_bU(?%gbA<?M*$YiDnxKB$b&E{0@i6Ed>8_(u>!~xkZK`7na)^1'
        'iC;Md&~*<8S{7Pl?f`xe{~Cb0x&T<$7y&Yk0G~er)+DA>a{XM$^y!@3A|WDEfEqP<JlDrxN|w-{!xHU8C6a4w3P3%T0u0*<P*0@*%ZUjv^b-}y@p(XK%D#&$'
        '1Q@2Qyd0AN6LcD>IQD?h6yFtcMcfz<2nn${0zjsKqT#XSXCB~A1-2^$==(`74?SW}J^LE3a|qnJn7bTLo)rRAWIDM+<>cPGm-k>VkLq|=B4^2VF6HU)Gl}-e'
        'TO<NjJ3$hT2Ec&`_$5HH5KwqW0C@n4+Q$kr^}7W8G$8N@Xj@3~6p)a%zQ|&J^BxIUuZpZfBS7F$0Rnz(jtEEuM-AX`Vh*k33k9^2FBH&912*_@0Dls|al+Uz'
        '<!z5_Qun#KZC2l0?T!onxYOOLeRIEks5^JOsJGkAar?U;x~vz~?d|2$?s%6s+s(uM?sB>LTyICOvRiKMkH?7Zo4a~nUES7;)t7a3*DQC7YQ0)~s;kw{)tBA('
        'i|b~)+b^omRdaj%+SgOYj^8?*E7q)UzB`;Gwm4j={eBCwcmi1*PuDtJWZmrRMYG=5hj*XP6#M@8-uA9uHPycU)vCVV>=(y5#^S2Ft=7x>k!M-mSIhQhhdcaS'
        'H#eX5^=h%X`gOhBH=pZ^Z%_6-p=qD6URT>@bJ+9u@y%}^K8g9_`2vSyw>5n<KH0X{9R5A4{qwGatw48&(<gjz?qjFY?xGduw%Tu=zChZBk5)bX>nPqud$Hzb'
        'efM%2HGK$N#_@e+k32>31keeG8YZCegGDX-1Xja8NU-ct<2K_^(ULlpaqwzUoz6IPRhQ%md>&VlC*#QMq6cH<oU=O0qsMvphli@dL~I~J0Zkku%(g+KQAFcM'
        'nQH#A>!vJG&bhc{iTG;d&aTn?*)>`y+tv7umT@+=W*8&OCrT)y@dN2K+hA*jA|jBCG?kSRA4sEsEUM8AipY=mefFTHGdycw^cZuU;ai8YL>b<7ENLHghQT(B'
        'DJ<VN(y=TNe^Ap2MKnIlT4GPC6^h7X)W{GD$bupvMweBi3?hRfav;Svwya`j5V^8?#8>PL7uz!YN5dCUKoO0L$g&4D6VHw)p@;}XWK~%i@%6}3S<TLf%<8g4'
        '?9OjZSs-$3B71Hk$}rdy;aLL3AFW3rjmyaK6+57a0%(G5BdpoR%@I3KWD|d8l#1qM6iP(n&XHk<`y7>RG=31m>5ODr*=$-yzLARNuUv-7_C+I*&Y_45N{>8>'
        'h(N(C7s|>ggD93I%CJZ2-1Nw+vVARsh|0={pWfGHyBZ%T!^sYuH7kzoWqXT4(x6PAcQ7G=qFLUTl@UL1>;sAj70vRoupaSSEun}UNV9_~+iLvvMpU-Z_&^yJ'
        'I~LXJU{FLFln@EFtc)^<Tv-|M?PKsLB0}~3P*z46njO!MD3vARuYXkM29#m2Q_(1G)F`5fF^%2RqCpXPP(mbH6cK?EBGI9U9E!-pWQ1BhA46Hy&LD~~A;J28'
        'Ml74kE)rK6M4U1M!$-<lm902F8y`u-kS4}9K9VVnr1?k|hU8GX<X}h>t0DPF9)=WA4VO_$Lq%(8QiKU<BKXHg%BiQBNNFX|TynU#g#=0yC`dZoicKUb&|-h3'
        '&$01LVL4@#X((Hmi65FAZmB0>@~8qE<zY+#)^<5&JeKWuId+^?W|L8cnB#<VN{{&oQ_3oh)J2QhvWg=$rviYl;aTO895L~ybd*&fInI<oGhfOok>o6P$&ph='
        '&5bU*Ndx7Sw3l^Mvg#yRH6?t5nNun`!89@ZO?;+QSWX!lo>MN#lM^3_&JRf!Zn+G5nNu@aoXMVF(>WLt%3kUmKb#X$)sfE>U`!J=9ejJ4Q#?tW0s+T&dUMJr'
        'dC_qGoIIz1a)QaB<djoGIl*L5`jk^eIl&ZB{Vu1Da)K#=%#+C|eb;3zW=<vLM6lPRB8Dcz5vQ_S1dz#zri8Lhm$AhZadP97(djaxDO#6}rsULAk}Dcb$tkKN'
        'Ry|xs5HqK)astYs<YZt-uY0{C+l@YNyxHG+vMclMg{R&x{r4&NrIF`5Za3P0wB8P`eNp!N_8<;0|1zEa>iI=?!`2^WK>DVCFvS>5!w2&yJ$tF)Z_Np8{ksn$'
        'xq}fw3qI|?QYVo0e=+DLgV4Y{%D`d|CV~T}S<?w@ZdPgonWj0I!QBTg*WlA`zW!8gGaQW>Do`Ir&%NwADJN>%YzH08Lx=s<&VmoG%okgnQ@6pqeJH2Fm;09*'
        'cxET5TbON9GustrmEFw#)}DaYZ->F?{z}J)vr<&E>Trq$>0iOln%((c8D|^V@U?ALn}<zEbCMWz!&e?ev3o+AGs8oxJUavo2R_9f66OahKR0p?bx+T#;^49P'
        'rfqic8n&;Q?Xj<z9$|x?{%WYCvpU=D10#;yYP+A?9DTEGZkqK=$9z@q_RV_Yl=)SCUv2jf+mXtp)x&n;M^7H}%Ng90XTLjjF7SkH=dj&0_Hb$`=e8_vKgS*3'
        'k~^}vO)j^Y<Q^t4P6baa@HhvaX22s_;5_ay#~r7+hk=B*=JuJ~!@VUs+{2Xzr-BEZz-JW2ML77|X!x+C_pMD~t_crt4d*F}${jJMO}II0lQLY9{?=npu7bZ<'
        '82Z+>kTNyp#agJYs;IZn@obUfht2RNI{qS^^VSaStge_D@ZrvWfboadJ#{uY+^(3nQF7<sS657~U2)S&K3v3CMpv@Cr+;UWXX{FE?`sfkE_fvP81zQNesU!p'
        '+mTpHvp$@+x7mJ~i?}==2u_&?f+zVow1A^Zjr<II3pmVDEDOMqyhbhyBbS8<VhStQ3rAuKCqEC|IXQ*=*l8c-r`5|3Y7SaV5#%j0a^O9i0&rTr5>rHZPaQj2'
        'ooze;NAM2kmwDF!9IZ}(Ax#60Bi9DN0g#7997k^C9R78VsUw;{yzc+#O#g?xyp=);*Mr-KHOVQWSQbV;=v%ogtXvjWKEzo05aW`3(3i`?%Ux109~^?*4IA+r'
        'jNET<a=(G?ddOuFqnIMedup;poCXJQ8rU4#0tWm5-~h<O5MWYo0UUsK88PK-=OqAw9D!ct5I8_4(*e@*>DY+ka|Jx2_g3z`a4C#@d@ynfE0=|pQ;bACxD-xK'
        ';pMUziF$A;MtZK5M?JU{QHv=efI>cDia|_~<YR4;Qw+C4%L|`dK&-(5To1r7X$-(^Kyb*-293-^`LP#3yEp)c1H|_nAW{N|gHr&sZFqh1BXGrRt}7;wIs)P^'
        'hU64->uj9dkFq7AKx{usE(<4@g_l$KP{NNQc@&5p!U=K;K=w#3i<nA;aJUpnKISJtib4Tg59Q??h~*FjkcR;b`6KQeo5SiNZWIBcK>SEjl5;o!hnL$98nHi$'
        'eGPz~j)bxm&J}Z+u9$qR)3L-N94ik;8F?~|oe7iMA}0@iIJrOQ<+AW{Sp;(ynXphI9OdPiFhDrU%RMo6ILeDD5@2RL64CPPYskZ;V=Iz8U_}x?Dh7}TA~86U'
        '2=jo57C(XmSZxNF64S_>m@N+{U++R*ZagT+$2LlUc1f>u2wX9ryF$yH!?J8E*I6qMUD$XQtC9fmDETbe%O{pTo<nvKk=K*ANRkiQNuFIy?mY5(<~;Ix3gOX3'
        'z>*@s=%N8jy^I1ZDFSdH@_N<-JUW1Wcz{ejpudcyC_KO$<L3tDYb(d{i-8>&0~E!jD3@t^eZ{N5D-5~0Qu)x0SS2pkH$;t_E|Fs7DhgnIfQu!{<k(BK)GuVM'
        'I$%x+Sf8EbIrN06Ql>L;3mu@u4G_p7fIJ8g$RU6{3_u>n6j^pgfFPZDkCHz?;q+Lbk6(J|<#|dE$lHzt>DU~AMZgpQ@`&=F1&xdhie2?6&+BXDOXiOw&OHT`'
        '0T{VIW#tu!fIyv-S0I|Rs3ZXFT)=iu<xX;xw@5@Rw*o{S6d+Gn$gMMgXdho5=}dN%0O$t+<U!{W{nSMYJ2fDWY~N)`AHuy<MRL)I$_NdJ!dk$xKn-wn4IqN5'
        '3sh+2EOBIW0FrYA$j(thxXKE!Q3-&9<n}|8$=*$7WV5}`)oru-=JR*v0*^cPt=c#D+lRVy$BTNq-5j^^`=QHvQQh8NKJD^%d9&R--0v=zo6q%j^eVgM=Kgrp'
        '*uJ@|_tn*Hy;yx&S9i^Fx2V>u#izPj{ak(7eZRPFw!8hJ`dl@)$FF@oiR}2T!`Wla`sTaCX=97SmD=yOAd4rE#qk8L!$sE3zFsuzeSLWM`P{MZkMC{o>Qz(i'
        '>tC(v`^|oFoa`*Fs@rP4tRH!n)qS;WZ+5uD&vkS2X<x4vo2y^f%YE~?zWDZJ&ois`3F~#WZ8nE33LoG6_TiJ5FP<;(XAA4C|EQdI>ha%m7k=J7u@&g<a1cc>'
        'q(46E<3%gWZMEM#eNL9b$8Q%pT&r`j_FB!&`tId)Zu*?Kj06749wm?BnK<y5eSEaeIF*reDl!|$WE@>t^yJEnlUa)%%<51oG=A<O87@%9nXIa4i)9?hYD>0Q'
        '#%Zj+Bu~z9+MJU!`Df@V6w$bZEdP9ODl4N5B3)KS{Go$PSsCfTCbES!n+@dnT|XA}KRil8r~{9~xdBB!kY*fp9QemCClrwZ9h|KdiYShs49|CCsjQ4FTaUCx'
        '5uuJd*BP#L*+b#AE!%3E?TP3NgH0@NmXDO-Uz095i0BNPJuxLxAn!;=6p{tWDDhj(m25PlP!dWY|IrYN2sHE?T~>)S+hiMqBGM=#TUJK=@Plz>WyDvb3?JJv'
        'fC77*H33C5(bE!}D3&E6$0kZBA_5UvRaTGqu~|zn8I2G8hTZ#ZMgW^k*?_Sr+iq-wWHUn8R5T)LGi>&_cjQ4p8BTU6t3?4NqVYL4@q2$n5fO?g!^tKpI$LuJ'
        'B_s=)_B%SaW^*|<yXfS|<zyXGQKAe#+m{?foI?Q-D8lA^St5S)$c3_vX4s>Mi)Ce$L6pv|)x1Ix8IXbWR8~gpuIBZbStFm}V~3*IP;bi;Wvt6^Wr_HW=21YX'
        'q`D6%qKIm=h$3>Jh@Vd=A`c=8s;nNd6+6(G^|X*-uOlb1#&0u&A{uWq#}2Ordv-E%C?eD{sNl=CT84~5SsC%WT0A=ur85&zRAoiP2g<P5iPQDj-ec5diTHu_'
        'Xi!9`>_fCDB8QSu&T0`~H2xU<*$F9QIkqkvq>ZtxZu4_}F(Z<#i<TLroHf~sW0Lqt1Vb7ZQs5(L7?K0En<?CGe4>o>qgF+WjFN*1X~F{VrR2}9-Es`KEo!(^'
        'ENlVzLdq$onHb$rGuz=N9jEyvoPdOld?w0ZibYfG!;MHz({R=zZGQQIGBAZg6|pD_Lqdf~hkLh3m=b8-Jv@p`!h|YjQ8_leXew#AxAkdK(nV+A!yR}eOcU$J'
        '`P!6K6v;78E~6@vU`*r50L!l(%_@x43`@XQ@vO>7UDSqCjuY;RI&(x0r{O5;L>UVKb<veTlvN_hDU`@D1QEtWFoT(3OsKF9<y1;i(YOxfluEMHDZ_^66ic$i'
        '#1C7NHihMs(R8-3hG!tT^OI7J8_rpPpZE@DPRS&TN%LpFIW?0LOkup~GB&wLFsAW%D)Bd!$f=xU$tk1lOhz<Cm)%(+r+Tuum`rIE=Og9pCslS&vYZM^az(c#'
        'qnskj2_^%JVdm6PPC&ubDPwafUAA(Ga!M(u+76{pHX|f%sAv+3a>^+u<b+!6Nmj#{5-Qf4Q&5>*FEp~#=<}YN{cR_^7t_qYCBGG2XXN>gJB{`qt+#n=-^2{!'
        'lDwDwR_VX$f3>5!-Q8MyV0{f6Oe+Rqlfgt~Fr*HKo8hN@wdodgOtSTFHwY^Y=DUL#%V3xpe(L64>QmST(Xv6S3_cyi3-qj52Qip|JFh*zQQfR8{Os)v<0YjN'
        '*zAnL`hkvonC?RT&(h2*%Z3_=FV2d9rD%gE;y2~2ZVXBLcN@gf2A>Z5Kw|gLc}rsFggCSnYOa5r)B{|8gPPfnJ=@QTPC)asos;I;EX_9P>@)N2?dh)umU%c}'
        '`MH;;H0EIN)U)G&n(L3lmxC`y_VDTElz!O7)NCIZd^yd2s`-kh7#&j2_uko|_as%DWgB#YSM*8ETF5XEV~1_TjazN^bK9bCw#`kmewle))w_MO{<e{R8h&_R'
        'ZTAn`k)8Ke58H1)8fJr@9OjoE_mg9Pa5ztzT0U``Ic`7AJxrtnz!M8x=Yso5@L?w4RB$2|xt$|-Gpa(9<USAFv$(??cbw)n8qE#V6f?tZ(A=b0;4#yt3?piC'
        'aGp(}Ic_`6ZT&kN!&xI9X29VBXPOk3*)@l|552j>L#B$m8E~Bk?r=tYX7~vN2WRR^u2l)<os~S-#R_;Oe<P6(D=Pl6jQHuD2Oyj6)GB=MRJgG-<)Pd6cgWow'
        'xq0V7C}zvtzq5yEGdt*uwb^e!3-Y<>!=(go-$zZZzRb+vj6ds<=*5z>Hy{0TJ;fJ`9sv51-bT}%erNJ*ZE^2y7_-A#F2DyPhnvdH#<k#K7WX#F;^RA;mTdB*'
        '-dW9E0rK4OKh3ZAXx4{QR5#l%bK&&ee&SBYBUlH^DPE)yUM9H)+1_CSV)P0mKOA`EOkVbR-16hNwft0Yz+vr1E(;@<#ULb_Lt*85VddweI}%ekBd2iUZsvlR'
        '!bdTMPhyH7KNvm8TO@cng<KX<i7BF$pAkQDzB~79_F+|S7RSi>?tBg>AC4#jIFg)01LUC%fCC^858&|jRgUh<pHA@&pIs=O=|Yj0KbhRPYq=@W@-D39LyS>k'
        'iV+`*-obkzIfY!cY!XvA`9SC8vH%zm@5B^AKD>;$9wc`?jNJ9$Qbf5dqI_gY@}8Qke0)<c)l;2`-@)e40H0C^07sN_7?N`sfIJMKU4ndQr0}{t1U{6>^`YcX'
        '25@u%dOxD}R_;Tw9U%Ga)&MBvqm%{2p`ttj<ir$CPT@m|@D1C0A+aoiyr)JjricIvFQ*74ycaG-l2eQYk=Q|eWdXqoKp;v3f=Jo}oCYIL&lm)U-1LwII4@Qn'
        'M<)m17zxI+9rXa{b0L-th}leM4$uRQd{Sos6jts=IWdKmQy>y)atbGxg_n<YK9ul*^gG0n<U!*gPya``ETWtu$&GrFkG1Jca&ZcfYf&D+0f>13A_FwCID{Vq'
        '0_5ThAVz3)5jTp@0dOlVKtCLS!vkW3h&+6BC1Z0g*PW9)|A6I0MxI$5NyvHbCFF}&5b-E^^ux(#+Fl+B^78d^LB3ut$g`|b?mQr}Y4UCs<q^W<e>w3e0xTwy'
        'cUH)vCcyI6vDlgiBo{3pndSiTD1IynAP>OAnnq^Ud=B{lO8|RLUT(xF05||sN=hV`X?oq^7dVAJ*C{NqRLsa1X<2!2jh$eW2c@liyc=;VoqVYn+b2}#;1hbe'
        'ED)Jec?LboryEi39|Js7fFVrspjL9{;hCEA$doF;NULHI57`1je2C1k19-RmYB+$W4yXYe3-R%@zJUJX03lBg@b<j{Z~(l09{?PHej5PU_>n=9J#zsBUnl`M'
        '((8FFfu|laJ$0kcqKFbeVa{S9pFCLT;yILZ0u~bk3_y^lZxFtvJb9DkOM+4Yq>t%L(#H-^$^h6|fB^D9_?85ahe7PLU;rE*kUmDN1_Y$_9Y7uqzyT<%AB%eO'
        'OH2ShZUE><1jr-F+eIq}sLb^x)A}*jFO<(BOf2CGS$TP?k;fd}JCvvT5<6o6%2S;@^7)Umz$3XL3;OJtEa=mKh@k;23e*6vjvp}ujC2I3iy%Oes|LtJ>mqeC'
        'bS8B(=3Ukp0P@fd5Df;b_QEW*1k7MO6^X(cKm=6-qMz)33s`_pfIQ>a;#Cb;b3trxTLE?gl-n^)^1iRhWY>3%Y$^G<x@}h9rVX9x#N)n{tM<+P_Mz_F@uJ>t'
        'H^<E?f9SGaRJXU6PkUKj-fTAy_q)sG=5xIry~=L6xj&wjx^M34eRXwPFIHdH)m^jPEvofu@u{v>KUZIN-!HD4?QXxQK3C1{@oQg?Qayg_aCmC7zWMHOT<YR*'
        'rS|(R$l?iPaXdowaFKPhuNTdFUmxCmJ~;LJ<9pk?dev0>`d6#^ezRX3=Sz#L>b6=h>qnktbzd#pn;q`(bKTs0+SjYa=IYn=a^HNeFTOq5^W?03!g^h8o6TVt'
        'smC{u@_!WCsN6?oJ|gdn<)?c2FOFZd=IIRDi&edCQC63a&)POYv$}k^zds&TtDo{i7f;Za+j_aVyMNd}UP-z1(ZyhcQ^$W#KX_`YgJhqY>$}7CTj8ymWwqaI'
        '7l%vT)`tiB@KVg*T{W#NzC5+v^3$gM&xggsy7`w6^`fq}x2<IN-#-8F+<@O58nC_i`tVWpc=@(@+G};&ZSk}->SNn|SX@7}u=Q{5+edxTP>+q&KF-Z%+w4Ex'
        '9iHtgetl4%U+wmr`{yTJT-VjEY5(}ueX9^HW3^p=TKwGpa?#w~Z#SP?4P5;BU;JeY(L#RJs`X}ZbGvC(XtB9(uhh2o{>x%{TQzr&Cj+-PTwgag4{h(bJlyH>'
        'wz+Hem%Fw}*2gn%jsI%2F6!IrzEz8FpIt5=w%hg@FWdhgcY;+Pqqff2*fv^g>Fn1XjShF%?YC7cr_1NYx!gW<HLh8=?SHxZRB7iAVlXRGv0CZmm&<TP%i6d~'
        'SCzjCp^B9Y%K4yDs;kx|Yd=|4?SE1*+M1AReeJ#-dwj94f77`vMYXa-IyrJ-6+?CHEa^JhR<u`?R##W9y-a(ZDlUzVG1XK@Z%w?uTGb|or_1g(w{7EhuB_@x'
        'g|u=}>y@j+vQE@qz*XvM6|W2_r>j*|WUj+CU9YNI8xyRy?XOjRZS6Dgw*K7IKX<OI>#LQC&RtPZ*Sfm4*GYLtv?5n6&6QT(N4gHmR^j^kYUy0iRqYhTWx6)L'
        'bLHh`RX<<%$;Mv%{(t?OKmNCW_<#TVAO7%P{`HSP{_+3*r$7GvzyHI3{GY%3umASPAAk3M{`Pl&{U84D*Z=PKfA>Fr{PCYD(&on>fB)bA{&)ZRZyta4<B!T+'
        'K1$=`{THMp<Yb3qux~G))o=HeklbqJ6M3(qU0QdoVp3PNc9fEfOWVG`w5>vU-SSX<WovisW2<DVtK_fLDt@)H-)!tfwW{v-J#BEwv`<^Dmg*{!U$sqkZOBy1'
        '${1Su>Z&zutIAWf$y2)WE45TQIDK`!OtuvaJ!`|m`q(QUEp7J}%T{MY%U;K&x~{Lh*5*20)hp6AwCrsgm{o063|CdCRIMtzbafp~pb&J@&#FA%>knV}w5=b{'
        'zy9VmT&!CSJ=&AzUmb1X<z{<Xt*hHF`(}Ar|E69(d>v7`1IWP?ULN}6aWt-O4u=1r>xZZ5w)A&BgYo#)kH6lv*L&9F=Pw)tb2&a>_3hPRBkGSTw)5g-TMKp2'
        '$*1Y<MQZ>zSIy;DjX7MiKhiy7Ki&1Ny1#F&?PUwsTsKd5J{t8u{gd{8{~v_3*Qf'
    ),
    'solutions/I007/007_large_6.json': (
        'c-qx{O>ZN~mfe1U`45EF)zul_5!2g&S6&$7*>yF9B$-lWTOwtWQoZuSENpK)7~3!~+kxTnEbN5=!)wFvpYi+n8BS7FQf4qS#Czj}$SJ&sR#H^t$$M|yIB`EB'
        'fBUC@GMim(clGXZd-Z3ttDC0Yw)4B@dbQqNKWx@d&FXsnuxsz@yQ>d}@2=;+Hj7>R)O26h!TOIbIH8=Wx_{#NEA#c^YT5mI^>}yp{K;+oFu3jpY<6{bpYGG2'
        '_n*vWzkU8s_se$wx7CN2>w2?kpSt_Me0Bd%et7*k^nMn$cOg~pLRI|>*SpZVcVR^T!uKw$`Tp}Sui%!=L%rEOZki#y{*6Wd#-e{?*}t*s-&pl;tW6(M|H)1N'
        '(XD;K_x!_OeHaz3ctf=PyNUkYME`EGFKE?&Ufq9Q-G5%we_q>vUh7YnZU4rie`DFdvFzVi^>3{EH`aYYoBpHQ{-fJ)nrzh@vMnmY-i7NwiI=Afx2O#J0Q=AG'
        ')oId|Z#e}yIo}8K$xaHiKY;5G;Q9mj{s2J}q&t}Ka#G_1f%b1^`vbWC0KPwf?+*}8^b6)K>4r%MI&e^G(n1FY&>z6}2M9ywDF|M7;6lUX92%Ht|8A~7fa?$7'
        '`vZi5i>ywxUi*f8hZ9Uq`TT)Mhc+4}O~4HR4?L)#ENgCZ8ktEeRRdSlM<oWR2FqkMSk#3-O~m@GrOi#E6qA#EV4DN{AtBX)5zFdy8AqIBYQ7JZZKvnYP^<$('
        '5PASooF-)VmXHUe#7(YBYRVKMxeg%@*~#Eh6~R>?98<zx2bkpmvpUgTh_@)Pt)?8oU@ZvMv^fl^>0s>_gY{Dk)+b>I_B@<s{R^)L%jf{6PT1+-YTz}+fXWM_'
        'PZPC&L(=>iHMsHv+ykS~1D>r1#$@d2!j7akG*O?JNQ3(iR(hcZj%~0ob%rpwawnShTYfs&;Q~8tv(Zc&n#SPq2NX~YD2o^@u)+j_z+J*@#c&Nv_=Lgz2h2qb'
        'mRT`iSHf1O2|T<d?<7A+NLWo9@n9n@2F^+h9IkML&EFd|VF1-7tazyY!9xugp%^T>!k@TCiZ?fc7xNq^h<rHz<g|+$t{IUX`=P5CKpi~PfF=lkq7xTy?O$TH'
        'FvRK-%gEpv2mDM72wEiM0Ywv@;KpH&EFt89Fb0f4_*4D3cvIv>+{F;<AVM_=|5b(}@*>l00B-P51C}eR6L&b`tr$pb$tJOSh=h;_qYP-U2*aS87+ew7&e%Z='
        'ZaLUc#zGc}X*RS6GXOULE{=Tp{y)#KueOV3Rd3q$^>%&txNFy|?O3RK5Df49<VR(@sr3A>H#Z*Y?Y3FnHk<3kdb`_y*9rBp=dace&8FV1Uw+@M0P>@)UjOwO'
        '>UP`SuI`)FZaWm`Z(o1x-*XU5Km6)`z1#!7`X~SNpI;4svu!p{?V>sUlP`6<8wB7EpKjX2KuW)U`d1%L0VGg>)F>cJ#UoL8G)O>d9MGTt#a~VW5~F~`D4^GP'
        '%Bg@f9Z*F9B&mQ*S(OPz1!U<Gl0{YK=zuf<5P6b$Iv!IJPoP^6WsX_0NsFp5A~GO>0t8z)WLXh05UER3nl7s}>BxvoSwwVSE$pQ!&0QKGPX{E+PW?b%KU7H('
        '$qFSR51MFFpb*({L=_p4yf{Sa;t(;owJ&Peh7KqcCHvB%l%_!<V)$!C*ug5g6?qh*iA9#|uw_6YGUGFiY(}aoi-@i@B`(d5l)N-MQVNAApzKJa5LuLr7%p4L'
        'l8cC9xNJ>v*>tTr6e5YTBSuKXQFgQR*&oVkjc(bxLLm|;M53%6k*AuLC_t!%Rx1=Dg;JU>i-@i?Mo@$j4%Kv}F(TNus5jCMB_oNFkw+mKHzP?m>`)ewA_vz@'
        'g+esJjtm)*V6da2xey~!G6HRAjVh}&Iv|F_wglEs=a0sq5D8TB!B`X|5EU_uq@$>c&NK$c7NTtGI-s;>Ffy_gLq@h}^4bcNj9~eF37h^Ptub7-E4rVxx-23^'
        'HzRX#h%5?`Kq2DzY|2)IPHL@32?-SzwE>05fp)Zx<Ft$BjU0n!%c6_FWB6=Onf`P{sw^TyN2D)KMh1mwV(q6RvSkr5WaP?fjSk4806CP>7zHD;Xi<%4xNKQ8'
        'OXE3_k)l;Kp5d}5iVw!uenSo)c?E+s9vsnR&gL}=()euCf{e((gaoRF@)m_CfGT~wE2}jIB9B6Z+Gcx>*DhNp&MC_-N^66FA(9|N3bHUHx{nO1G$gW<4Eo|s'
        '$rKh69g)2_MDF6W<}Xf0oNgKl*>;}ZPE)}!X;5x-cqB(2rU`m0=$K?-Ingt=!!rj;$cdvnMxnMWx>*vHDXcnr>~?s3NFJsDGbcujTiUX!<M?n&Fo0v>0ftGU'
        'yc4S{l7h)rbWEbK?l^LimuF9`=17X}7_NZTA1RBby9BF4QkLX%g4H4^%XTAk5|yrK&7=^V@{&-rbV3M@7gt5&OoG!aIf2Q;ddUS06UxLn{gQ&x5X9(}=5$OJ'
        'Hz$38ax#}^P8=t$%X&;s>!hIcm~b#Lytve5RTp4lLQw)v`{V?qfYKbNfs%xY!RDq~D3jJyv@%C<dMHVgjsZ!-ASo0ijt8ey!8`g&$LXV-z!X5WaDvlGNs^Of'
        'I06sDq+ysixy-T+o`Ta)Sz1n<j>_VgBn%U(hf#3aDoL37E_37@&ztq;zK#yV-2WS#0QzD4bJWlBgwIdHF!FqN>v|bI+RuG44MiCR0sYBWHgPqaoxSP(%ZCY2'
        'I&r6=|A|66(Oxs!=0#hFXmit#N}PyHC!RWqGg|bA-yJ@KJptA5F^AqZ3Sh;T!#|Az)A4VI*5OV-W)jF;N+eOhC%%+P>C%y<a7MQ_e8rvsi(o_{^;MBD%~*Pl'
        'Y+@m)I+MJN{??}~PUlKYCU52mPz2qLRS6yVl#HS%UgWo;{b9shr6tQOiA*FNM0L8SmgGqpYcHhSw@fb#BDFA_giW6=Go3P|C~O=rN)fU^wzHJgrJ=+YpI*Wg'
        'U7sR(841xPFGUJ@Agj|Q1(9@U>G`6kUG3PZ@|#`i0QB{yy=_;=TY_b?-L<O&jXmCf_D`yhDDv`g^Zk$FJl6{^KHjLk@b^8hJc;qY;8slBagd}B-1C525^$RW'
        '9umL}9JnL_7b)O!8hD&Y>H)X!VJR+!+b3{aG;T%0?U{z6;qtaPJFzU>acuom;D!WTrhvNya0>?xbSVko@mVzQZ7Ggv;kJS=J{Gt5=xN|iqXka0aPDFsHwyv;'
        '?%u^0`ZHU2mBKA97dO|VcynIdnz`2dX#<Zl*=1%XmlcL{)7gq?DM!WGJ>*)xhse3S@TitF-^d+~VCfWa4>uO`E^hp&Xz#s6&bAf&CgPnWF2i|&8}|PG%u8o-'
        '7ok$X&%AGAn~JvoNP(Mh-W|T?0=MSOTV*ak6t1X|kHkUS)l;+Dtv6p&(a`N~;!e%e@tY)%;=jikiYVa}M~_EGh!P-&d<=C6c{GHf4xzG9MDe~TU3uCNHXnt{'
        'MxpXGqGUb_myaT3qtM4n71SYAJ_?(SB07bUgCg?2EEM_HX+t&&S7oDcIva(z*(l;>cAozg037-5Gj62j;jjRC0M;~-@BiXmE62oy%D42mn4X720dV9yL7`1P'
        '4(;B=(ZBrV6oUCm#3Yl534rD2uec&)Gcj3};6PMaj2JBSL6pu%;j>Zb{1swk(wKY#Lq?HroknJ(FeV#?6WJ)7%tvAJQRHjH=Ub=O0P5lLH;|Rj#~}c8P6z;w'
        '{24z+U&v!fz_Y0Q#Xu;4ZZ&{rYYD&spg;yd_s!clGH8_I(y07Rhy;X^bcs-se*aLC&L?w#d86~gYT9R`08AQ_KX+}uO9h0I0O1ptuMw9YO7i&|Tc00R3;Emp'
        'kgpLTbP?)7$Kfs``XT}Hkbq73NEC=3IRQlHG(fi+pj!i=l?EUWfG-wSm84OcNu$(7B%$(|!$=rN=ZAsh`-eUd{3YL;8G8}@CEq$-zI8fv5&Wep!C%z-r^0-`'
        'EJD7&2r7Sts{lEh3c%(N!51luuqd)Tq$!faQh*#5Js1@(gaH9^oVI!w2K4qA0Q;~2y*N=aw`jO*&Xveysr*=y$&V$ed=_+u9Fon?WZ8T=XY(s1T)swJJ_?^7'
        'R}c9b3Hb|52u13F&XdSOL{AV&r~p{^1z_DrB!8+RNhl471kuOv03HNL>>0qiZvi&u0DKIP(ibk2j7V8-V$YN)Y9<%4=zI=iN|e&r{CE<X2IX^qo9|XFpp>R6'
        'L4!<wO%R}<$DDzT0pdyd)*13mE9lGMb5)T7DMVd0ozDSyB_b=Q00mOY0&w^u@gzF01jMyQVp0~6m7|XVuyqTt4~wYi2JGb=z{WfPhX?E#{M-CCgPS@gH<kJ6'
        '4?sW{5YH_W9FzH3Ml!L?-zQsNBECjW5$4MRF#ml%1p&-{pTD_9utG$wIil^)0&ut@t#XK>F%2jhqtjDBODCZ4MJRnCVLnx)XbeG55p918knS{qbSHvZBEpSy'
        'dJ0IXJ6D7jl4TkIJ~;q%8{YPX85GxZQ^<hWDS+YvqL!gV)Y6<GY6)lnv?Uq<Wq$D(AYLfXki0cT4nR<VKpnk&UR_24SO9_-0ui_b$U_2{kOb(qP$F6bS`yB~'
        '3;{uU14zspfL;uMv71n&m=3{E>0<y2107(_c|Z$K0N8rS*R2E`I3z2@E|eTOEbpnlYnR_CZjbstpSZW|KHO~{o8BF-n$2c?IEL@%KGv)H?(X{Kl)mfR&HC|S'
        'd%ajcHJi~<wu|+{;az>Z_P*KG^SfrY{JN^|+r@TPua>jVO}+e5f8G8xyJ<Ju-K>79+q=WpzP-xt@U8vJ``Xp*kNem4&GsX8-|v9TUVzLFudv$>vTAqDtX=Jz'
        '{im-l?)&NR+2+1kw)L+0Vc9&ace4YxpUvyLdbMbt@hs|xdePl%e}^wkd;59UENAQaugzlDJ~db0pX_xb(LG_asyFR=e`50Uhu?qsBIc{t0sd^JgR~!&k)nG3'
        '_i8Gyryq6#-R@uVV!X2-U+2YDC(BK}Tfh8Xs7id))yu!$Slv+V?dtw`^D_OOMaCO4E5b`V8Lt*c0WzTXugkK46#3PdivFTilFG>M57j6MO}rr2Q2`mcgo?hK'
        '-qP{tq8f9Icl8zp#CRvYD5){d3+V}X=w3)vWf9R|ATG)R(w>Y+q7X@x(o|VQjMY`sCz_$me7e?5Svz9L$X=Y*Tv<f)$<KHJ{lo$SoBaU=X`H7SLne+D3XucJ'
        'ND7$RP~=+D{gExXtVsnE5o#5Y`r@?4AlR-bf0PW0Evll1#PHdqO$c2^9))PavgwFISsBq0sS1T?d@rlWK3fSCB88HXL?JRLMC#&X#NgRNmh?x8;j=~2sEA_l'
        '?D4ROMrqBV5Gjy|d|5!6jwqlIja!i-lM!9f4ciyp(rST{(YS*Y<dCtJC`72GU#qf{pCKcCVUu4oA|r-iMwUL+EDF&CJ0eF$w7WPNF+$m)Y<ec3WCU9HO@#t9'
        '5nv;SYK%Z3awtTytkM{W6bcc@KN^O^wv<o}J>+K$3X(%1vSks`gGa^{RvRN<>|u}uD9LXE3{nM>lC4mXP?1q9P>2*LQ)3zNY~hO59x&XtD;i_78ii<FYlb}8'
        'tSO6#9`&=ftkxKaTwxi}XTL`wawy9VC`71Dtz!g7L@4QxoG5GAbU+NIO^P4U5iu(K1f?cI(IIJ+kS1#U=!gsokw?kMUYsF06e5Mv8mG|D7oGlrQ43kLvd%Mn'
        'wk+x*J;P^@FCqby%k~n5NO(|jjpumnqH#8_Q9_!Kksu>7C`1ah&-RSM5m_`*>m5o)pkhDo%PNfyC|sC?0*7T&vZ9h~*MU=>UAD6)NEjpun*Bi)hD0|deQ}6P'
        'VMO$}U$B=4$z7b@{KX;Sbk$Jm*d4uUys8RgGJ=jtz%VIL@=sKZz_wIHV-liLh2_M6q+yUOhzW>_QTZo*(UOGtK$p{6G>g`2$EW_C2B~a|UBz+Xq|Hg7V+t@#'
        '5>x~vSj~|XIWe60RDWc0*6Feilhq+fk&~u-0#=WtEZf<t3qxW!aaNn8EZPIe>XR%CiQ&VAE!*G9>6M%+yw|8^Nx_MFmtB7)C+uy@LJ~ODp<01C9g{MYbxxe7'
        'Nui3K+9EhzlR_2sPSRW+B#sZ)WhWiya1v9Nq;Og%X<}j+cz|I-l~D^$`=p>WQ7|?Kib2Fx(Z)By>7W#(4k3o>6wbsoN=~}4i8CN^d^n{Ch5^YIhD0xf6P!-U'
        '2}~YTE+`bE_Cyul)^XY?%N7j?U0t3zaXKo6DcW-`I6al6Rj1w&(#V0MuSahVkDu%h*8f>f{G9WB>Nr#15hKrcIB<0MXoE9chxR_4+EI)$zSM-vp>ORu!v3MH'
        '17JD<Y&hD`M@F%c_);W)D^CCx$!KW5(N;Gim+|HBZzJjuZ4l%s*oK0M=1COQiFUy8WpwxGZ=(k}0h&*VEk-Jmm(iCag+ww?WLt}n%G6~fh}fP&awvNOG?g5|'
        'r;P8&fRewBj8D*2DpSuM2`btNMto2w=ZPbWZFrTmwOFA^kEqFBE#+=Q%9LXHRmtfY>-Gd>Rca2nl-V84xTFLl=~vlvAS5r-P*V$uqWfE$)PhNRd!PDk#JQy*'
        'D^#C+<q}tK=$1Y+tHeBw`Nr_K@O3>od~y+ZgBT@!_Fw{x@VDh=mpT`Hy=iaT)p6`;*=%?1>ia?ZCjR9^z1cl(MtUcfkDKp*6z9EOnDQ~zeqr=`rg_qi@&&g~'
        ';SSTd<5+nQxaHvvB;1aPJKmiG1nx+{O$xY809R;%TM}-Y!tGhO-^aoY6L=id=mYofVd9$UQWC(KmZIKeYR2am04&Ag1n#DR$7c!vEQJP~yZEGlGbQfdW%Y6L'
        'ysM93T1o=9dKWM5n9eY6oqcbCvkk?gaT^luDur85<Br=EdbnfeRc6(cDd1`v_)#T#zQi?7;z{5R?#18786MS*=8N3nsG&;%hr4nAF5d8{0`<MgID2+VbzXnS'
        'mN<UDY2IbqRsguhal@2XkrvKX+&du;XGSi#R<5RvMZXInS4_TgROIsB9+ACxDtF%b$&ITV6*vGkZwluUQzADNoZN=@S%u7*2@BiGjXCe~skju;p4(Q~3%@lb'
        'S@}q+qFwFZQ@h@LO(iV0yNNp;UUC~%svPBLj?<)v{1x@x$ra%B?fEEFHVS$C9%(}z!eygSRW=I1i|m!l)`-e~)wx#LD74K+5gk{`(TFwqC|o{@e2us&TO)wi'
        '*E^m6#`mfMcs>EZk?*+TLkD;`EC2^!H5pk8$j_nxOOgWURsnRY0J>Gjx)szhw8_Vz-J3Z2m%p4s?OrL6WKtku^Q|_2-52?DN9LRTh{clGht5agvr*`LS&Udb'
        'nSJEjg~{i}CZByck*yKLx^MDP<ZHy|GY78$i!FkDH~<Oq`8W`JNCA+CFaR7rU#1f9EK=n!`Xk#wI{EMb@&O=)Bkr7x!>D{5#*`#Mib;a<C$R)XVDh=H%-_by'
        'e52R-ON7pM0Xm=9>U_H}`F3IQ_Z~K1oFj1{ssnL8p96(#6h2=gKHr&!DqABVUn64_h)x?cAnpO!Un91m0zl^^fZj?2pizLBmIP2_35biS3P8mG6iDj}p<)1v'
        'Yykel9_ytdk0Ag!)SEamXr*S-N|jH9Mgp;bsFr^JsFu#3!P;E}qsw3JjJ*g(m%l}J`AT*9D13h0!sq7*LjFt*fS^SMSSc&O${+zaMgl=}_8~8p(VZuw2FUk}'
        '6gSXWQ2uloV?pF+G5LY{F&3l&42F&az_i`lddXl?hRLKPfJv!~s0;EXn3TGR@S4hJQs(`WdsgO`7Ui!GfT`>9J*vy!DvU(vsN(ebN#Afhgv}>oWE3GA#aN<K'
        '0}_np98o?9kIJu(7>h_DDx~N<3cx)ypn6#6R~88E0elXyXD|pH0Dfx$Q9cX6F;aL!#^C^2f)g?~8NAYRBXs#GZA7JazHim}M5s)7P2~r+Og^InRC=GI;>(qw'
        'W8~Oaen}4^HkQvT$6{j&kTErYN^y0LN^yy3UeXs*u@2xc3Xm~XzDRsc0pe>C5MNV(EF(Qe=Zf$#dVI|Sco0CQ4q#&*fWrf-6uc`LZ**K<nD1QylgG#s*~&B2'
        'pPBr!E$d6f*hGE}ewAMZC(l6YsuF2e>VtTfpLTUcx*^3`ItU#A2cjVXkcWme69D8<sG?7trGiZtX(pg^OLZX~m4MF9ku|mg<bM$rY!bjvtFy!lRXz?6uyqeu'
        '8v;PL0ifGZv~k9B^YZz-e?a8Y<mZG;e*U#g<Wm3RY&6YhLjax(*yH;AV{yDMQ5Z-L!2<YL1*jc^#6Cq4j;jGVaXJowJfs5T!~ymJsCOT0x~20|01gePRnUN('
        'g#pCI0jDU8HUDZr^REKr_cb7|ZU8))T-)OS@l$63&jP4Z@_-tnVDoVR@`Q4v=E{=Cc-tpW@%54O5TEM1cKMyG_elKnp^D4y!`<ew>D}?F*=*K_lNNvOW4)^H'
        '?yg@BV!XcHtREk?*NgR2vl$&_yI4OQ-l4i{@0(pcziVd8udDjLU2JFdYB~Gd)XOjR*X>WUn|8C^&FZJRy*qsE+bdQN-`c-awO!r*xPOi6Y(G->{SL_N1<361'
        'YSH~5t9IAS+SRVvfBO1D)t?TZZSI?8Tko15md(R@H#_W7X7l>4UM-quJd66FUUWCx-{DKs-hSRS%h`JVYqQw3PtDc$Cwtuzbx+u=>P@@epCbAE;rCy@i23Su'
        'fc=|YMEEGAG^RTIdo`8U11>v(ZuhU+a+MYzU+2YDC(BK}Tfh8X7^gpq>g8WAW_Hz$)!we|kN08IFTiEIxws;{EnLuFK92%4@g`+Q1td{`GzgHQzmuEtN^bgV'
        '!ZjU`F8NYt!+2>q0goWR_}bC|RYd_gIv`sV5aT`bqNE9N-Z4*bi;Di*`wE3<TtZrq5s9)gqB}+*%gTtMHB}Z7V|mqOwZ=eX%F2j5_k}GhB03;<X%g~uKob<C'
        'LV2S=UqMVs8Oe$c$Q1=7P)hSCW-aL=@)Ymr$%q)-I+R7kAlE{ag=Ao}A7t4Kel1i{L=2Bj+Jcaoi1cL<(RYn9pb(8Ovzn|mRiO|mj2S6W7LX+G)08ZWh;Bwo'
        'UD{Mr9G6{`izr4!L=+_>iovlpCCo>+Y*!YMr6ckvL@1>N6d(zjYPv!pns7&Ca-;<ckpUUDmSttc(3-k9JL0(PP;#zm2FW&rw1cMGku8hJkoWxBp%6{XesU~J'
        'dlaIH*-y9ZP*z5CM1~O<5oNOvMwB&eVaSLWp%Ga&XJj~e$D*{>aJ+U^G&W)wZrc)qY=&-07KKQIk|KtYeH29lNXDaNBv835!-!{#vcXZyaNJUsg(Mh|T-jVd'
        '!*i>uq;*>c-F7AOSyq<?MCbq3pb%-0h%5?_0tH8{Lm@(KY^^UVBYG^-1{5L>l98(}%&?ufG(e2-2xXmBbVLlIEp*X!)@hWGCW51MAu&SQl9CstZ)_bS4Jixj'
        '&7t%bK(o!41tjQ*7(`nYO&)s&&sIe@+MeOG$D^Zif{u_a+e;Lr2|7Yv{5>Z=Qnv2cGXf;i7G2ytr#M@dm6C;7H)!+k9SV^^c>qR%wkn!I_MxoS=q2Nv3T?{9'
        'pYD=^C=7`%Bu-pA6s2uJ6&4b`BsypqB$RQR%QJ3!aYAyJXG#9zJOHP)rtHQoKFci!(?sQ8pkop+OcRlkijGObFiDv17_?j2qPy<+U1&LS@}SBDQE`ZO(Gr*V'
        'XqeL)N6YR7;^P!g!=%cJiQ~gb`BH{=3WYJz>yrelMUrGrhK@-T#>DUhtTxHgx?^~8U6o}8tX9d=_GDm~P|b;~cFDq!7*1T4EuIj96G0J0V{wAhG^xsFECi=-'
        'QWe%6r*(3w!3@?~E+q~WtN~vY#zePqP6MUZWg!`ulu#a1a-29tN{%t>91N30?SMILl!DZ_#Bc-*FRlx(ESy%#2{~yL@8xt;3Q{KwozHRlDM>cY!NlR>rtG$y'
        '(^IK!Q7^7IUYyjT!@y)=m<&ox4hBhrisA&Pvr?F%eS?D2Tv=L9oc2nRiE}WC3&bR0m{8t{(__hoG;;Xp>oJ_elPLRx^`$oTxg>rcHU8k|k>@)cK017~!FjGj'
        '4->KXXa!GS4*f!vx_Z6npWiybWs<mts3QU%@u!HoM3>RX{sd^l$4*_vu#=ZV`3btnqCbg*6vdjNU3s+Ci?&&j%%ZJoI04&myl4VPVT)KyF8LfTsa?;In<d;J'
        'A~KQOA{BVDN{7fy%0kjl@y6v)0p<i`;ls&ZB$^X4X@@>#Y0{FB1%d}NNg0{cr6Kzbl5f??>627upC+6Nt@?2CFC(BfrR(?^)hUxxq+CTbIc56Gk=UyAWwytS'
        ';vLa;HGLWVZFDID*>{|NWeM&!{_QFA(<i-cS}8iY(7V*M@N{TN#}z9(>BrKPWT4Iw4!7LwQpcpPH|=e^I*!yWo9(V$O}qtb**w&n-Q#AYZ)y3s`Tj?7{_BM;'
        'AJgp@R=+)D4^G(#ya4wp;9(kgm;`QlxD5%mV#+(tMD}pU@yJ2~H!0+fg`8_DmIPd<fSYOHab_&vR00XNNa2?6iJNFCjyW~s4BPuV6`4Y=638uD<Qiw<iMbgE'
        '3;PoH=l3cJe;B7R0mx}yrDB?jws7Dyw_=&I(}*)mJh^o0Y2enK*&lMLiaWO>7fgveys3x^w*;kVtv<8Jxh%`!33+%IBafS1FH7PHQ;EAh0Y>iMX9rZBm#lE<'
        'VGwW=_qYWpF*n1siN_UOh1?-`%@6v_WJNMppn%_W5=G9X<iVYpX0hE$IImk#Ox#DEU;WU^Wp9{|x{Ls3Zr)`Vbkz9s{uD9kT5JNksLt)qxl{D0W#_VX6saJh'
        '(D+FTbm&QYIeV;}yBj*H!_T)Di<_e+1zexoy|Cw~bmz@baEZ%NUG)106WMmI>;-3qQoconOO7U{tVQed(nZ6apW2;!`DZg-9pH=T`)vJ%(P!TKv)#FI=glIr'
        'ePV&=bM-#P;>Ec)|7>dsrX=ASsS{~ePt9t#-h53}i)?ojcWU;39F+<mRmdEd)Ez3sh9CU$;f)cZUDu%`hB|~i8p2SAP}wM=^!(u?>JT;`h08{vs%)hynUBKd'
        'qX^k3w8}=IZ8nPN@Oh41M5o2GP~>aG=4-^|`wN#pQ{Ayf1ljQcJYOXMI8?Sc;?tveI4nROA%BdK<%Ik!;#eLPc}c4B^`Zm-2f#j*&BvkhU0A%y8^h7R{N)sO'
        '_{yRrlSK)ePorGE;fHJ*CG%aH%wH~LzARM!y07vV?Wl~8qY<62k&$^vMv<=(lTY%EDM1~mcHv|`ihPZ@e2w`0eS*)QBf$dLivw(9eLfBWSn&mb5efrfQ68|b'
        '2Rw^JFfj*UKpwz=B!B^#d>jVA2#qPp#1xK+k=X|zl%z|9lJpruN%?D?&R=D;$VXxGIZ(bs9GQ1#;6PSnqZkQj>HKIEnMV11GM683@cByh`AQA>(=6mq_Mib|'
        'u1xqw0Z0@b2Y`5t5HSRaqLVp5kV689IwY(X@@1+4GSvVZ(*ZyT1%MC&h`I&fu&N|6)l6av$S$h<P>=$kC=ywd`H?k|AJdZgl#q(T<a-fgvr*W5hCMRv#2He9'
        '`8!(x8T0wOP@hjsLq5+B`Fr62pg@pJD}tH=VqyqNC<TCu0b)@QS_#Msj;xFVkR?@sEU7vNH8uI}To}MM%mU^uU|kUwP*vdGj%8=iN^{0|Cm`DjsP*zCB8}z@'
        'k;eRW2Ehpd<zg~F#+NS(n_r=dC>L}2<Q5QV%y-E?KYJANQ3REbA^_+dptwp@mr-mc0qJWAh$JaM%6BB|gh;g_qH_vRutrb$0#eTgU>^oxAAkyC;Q;pG0D5tu'
        'WTeqDDIp-NrAySD$^7`7&X3QLxtJ&sTmx{ia|G7_C;(aC{0*}AC4y@rKUoT3L5Mbn3Q&M20j2+R7F1nE!I=c;1&}3)-xtLS6e?S!cn%R5lYpG<d4g+zz^MVu'
        'ISa543$PDBB~RR4%);RT^6+o#C4&_@ZvHtxF(v^8aQTS~lfSVWnSEy{!!!ByG&aA#1QB1;B`Wz$em8^44~~&h0NOJ0H4;RLw5>Ty+7{7Nim1ZNw+%6ptg(Rf'
        'F(UP=04Y}uV7TfW>{RDxI)qk5T07|RMq4D_NN1<{$+$6=tN|%#3rIm*087?@6tn`wPRV+4fKmwvTL<{U0H`Jo3V_3u+%<UE@jx=aDIL(eL*6vx^GlOY%SHmh'
        'Ha`$-&d>r4=wHrPs?T3yeE!Ps^GTi0kA8%FsvYwCm;#`W36a-VMfM#A5YbkEc5wRM1t1Rrh(=4mI*BM3l@5?40OZpFXM14wE{IO10O0#ok+M|{XpcWnbRKXz'
        'qXWpp0p=Va@jF&;LAEhKnD7*?{`MGv{UBhilvO?(lqVcOH??;eIr;RdzH67?H!i&m&GYf8%kIP7=CSGB@v7Nu)`v4yf9_+ws_*WuUyfY8zTK=JAGX(v^;5GM'
        '9c8;%KkUzXz1p?+&90u`HM8Z{Rej$swzGP*oPBQU<(K;F_NUoRyV>q$^;6y69lo}0Hc#!MIehC&-R|1e?T?#w+06DMb>HuR%wB-Z?$-74FvzOiHM4fLYxbYM'
        '92?vHYX8~hzFD^QuK8ivJgj%K!;Wn>ukY&BqIt%%s2}P@ceDK+zBKLa=Uua$t>?csi(UKFTz!AC*X?2Vgw3knwCnvzXU`uV<o_(RQMr%Gd_>+?i_gvCUmU)u'
        '%}dhxYT0Z$D9h{TXYEwbF0UUS9-7S_!Hb8ydI5dCX%_4IhsWLXNWuD#E;yl_sk(pPE%jAXd%?bF>&N}@o$QwFqTa1Hv;9bS&Hi~l983AfdE1HN>x=3ZpV!@g'
        'KFl6h?Z13%W=*}h>jb;|{`(KF`ulOOzi#l={#W($@SS$LvHEJ8y`10sthx`go5v1p^P7k6NssjOtfTI6Zr7W3_xXPRY~SEFd+YgOyIViJKI!bHskd$S!w(Og'
        'J#-lB&EoUyOZS(v_WohBe(DTx_UC``mmP=><Ts;Qt!KA)>&}8^>xXWnPT9M!v&CKA-d{c6y?dma_V%%x9M}6hUEj6$?e2QpX=JtB9!?_v7SF$G?&^omD!%{j'
        'dhxi~bkBI*{r_-YvHWOc<(26iRB%RD-?m8mJ8XBGx|7rOt8%V4k9~t{SDpH=x1Vci>|P8u%on;2s%dms>bVlicxUErF&A^OnEU0857Je0Wt??Ni)K+Pb<-HB'
        'Z>(y(x%zH2yXH5&VY_u;sfCcibSw4JyZXjxAseqd(auF!&gaGi=aj7dLP_sKBN}hD@;CEkqr7_=cDugol;0b<YU;{`rSVcOP2(0#5ZwT#uI5YM!LN+0m%b9}'
        '#@&dUW!*@noR+%#>#DiY`W5h|d1{+4y^&=zUn+0RT)65+);IblRMrTw6sBINxvZ@9;>K0Fb~iWkg)vUnjj4oRgd1ghBQMs==5^c`7kl;l|MhSF_}~8F|NZZO'
        '_``qs*PlN9@&Ep(KmPr{|HFU$pTGOB|Mt_T-~FGz{oP;xhd=!Fzx(~){f|$d{#n(L`A?sI|KI=qcmMfsp8xFAr^;MEOXK6iSEMBJk==I>e0Tk7e%o&dg;_3b'
        '5Y|>+FSNO-e5mG)+#9a(3*CL**`Bmkc6dZH*NwTczLv}7JlJ`)^xvH9cNcqAFYAZhz#2?Y-P6{~MK$-rE<2UobS7NyjZ`dbJ?|XbvbMr^zD|U>T~>=qIwR*d'
        'i=aEfh*xWPTpecRv!m_bV$s>G>##R|QQb6iE2X*#^JXceb{+Ok2Wr`LlhDm;S659{>xF3=uUyB;WH)zSXGn6^@4xVQ)2)Hq-a(mHtIk3X{-pg^2VZ!--dxwK'
        '`tIwlU0gT6X%>&)7L@+_v3G^n`}ufSjO*LI-{0H%{%QJ}{&C<ip1=C>*KIf6t0ljFVK12L@%3uxuMQr{c_p3m`(?#g^}^_`ItRF(x7Xh+W<Ta|p?ik?a@YI%'
        ';i2=k*B!X_rhU2d!Kwf0pLGBG|HhyJd;'
    ),
    'solutions/I008/008_medium_1.json': (
        'c-rlqOK<G97034h@*RX(`}*=Ns@Vozby1|*#TNo4QMS^tG?g^I*A230yJ^q|3Upf(O|xhh1&XeVqF<)>@i9ux*fW%@k%uDX89O$vVZDa@^YHMHBmH#lS08`m'
        'd9$h(^|G4%z?-E~R9Q5aVP4eXqAadt9u|u_yA<=;$?Do7`clSqb|uy2l(18ZA)@P3QL)SubvR$n=j$WqV$s@H1<6{d^3~BVnj@a~)%uS*nKhpUC!2jymf4l6'
        'cXMg;15dWwzP1gqz7uFWH|o|u7~XEb+E$dvg(&M~Dce;c?Q>i&o#>?leTV5)p-olmjjvC7TMX}MajR;*El3xL^d@6n2f_O{8S1Tpx_uF8SyA871roYnqtQK$'
        'MtTiMuL0{OAi4>NZUV{-I$HM~teXJqCLp>As4kH5{aQ`#YxTZH*6Y?yKm&tTx13cs0ntrBbQ4frAcOn08sF3ER^2$*+0d57bydv3!!g;}P`1;my73v=uhsOv'
        'R<oV1rPs}LiA)#b8+drzs;wTSEko+%w?b{uZFTc!UGc1nWiHCB2&-bgtg|Ao`og<DaS$Jza$hsiLR6K^&t)0LMOCk+7J8~*P%LCA>SA*q2K-c?E2=6x&o5<O'
        'SM8R6wcXUKY0WgNQ<p{3D4YH8M?aah&s4I!%3^u<Bd<kPw*vU;Xql}FLU?=h>yv#1L05usuOR4~3PP>~v3^0&R1oeL^yz1x?-Ya#x{R9YA?A9(lzOPS9%$my'
        'z*G=37laK2L1PQ~<}M9Q##mq~h`SO*+_+F+-eYu1mxd$4bpMz~{XWf%6+u^ucK8r7R)kzBa@A=g0yUdd(1=LwPb!F-cNsQtYjZ)&l_2QKtNm#enVX0oor!`Y'
        '^CASy#~GQj&(Mfq-7knbTEimbN|Cc=KAu>SxsAxQip<?;M7XAt4m38cAY|TWzAHtp`ixI&B53>tAB|XC^O4c9=iX3Sl$WA&d!~C!-FUmFo_QgXP8DD1a@*!?'
        'yG>{1*xA*-f4(}|QF?m@YVWmUMBB7vkFwkD(eBO85|bJWA2bUZC|r-Pdz!@`lHTnDe~;qZCA5Q6=PO*>Y}z1t)ptL$tcULB6=imw<#(fhBC9&fSI&NSRO|Oh'
        'JFzBNmODPQ89aAK-)4wc`-Z8FY%nC7?3T@T%I>bf_SMadbmNh_yWgGd?Tw9eL-)GjNa4OaM}fPAcPGJzcJR^T^1uUgtb=2ESO*_#Z$clZpD^NDHyK_;W%-rN'
        '>!Q3KnwA=#qPHe_b@vI?ow@Yx1l?JmbZ6q;68N1Guwe<EptoA1m=;0pRruB_ki9K1uvUSgy$Wn!L}2Y%1X!ye#9oDeuL^zl)jr{9J8sd)aSO3^!yvIXZ|5G<'
        '7!}A~1*X<2uy3z|ABDr)+k!A_71Z7@D4lZH;jzQc!BiF44?Fuw0@<s;_O|F5xzN;Gk+q7RNdnprJ7ho4n5v-mJ<>CBO;s>^?_~I16&8b^j2!&fe(c+aR%9RG'
        '(OnhPet~E_<vLI?$&^bEFy#i;Dtg8~u^;=!D(u(W)VEh*?-$H|S<38H_;B<hsOOf#m6&JAZ4lIg<NCft!xGo!Qff8MWLXxgn-yQ^QfFd554Rxgd08wMRTvjn'
        'vg|FTii^eS`P1gD3@^FP#bp*(p2!pLLW<<IxUN3&(yXj%Ph5#?zPjw@@zm<7=8066pTBILL3vF{>Ut%_+X(Si&x4vm@~oC#me;a5x_uh;$?8~nDU(dp@<k#S'
        'MeVJkzZZ$Q$YZ(I6N`n2Rb@>LuVr?AQOm^JQpL9|+fFqbFuA#bx(n8Bz0U%{DMUk9GQ;>34PwdolzuO;<by%3Xj;gXI)aj2VcV{t<b&y<t_atD0te#<fRZPr'
        'C7m(J+!0pBC#JT6BPiJwwS7P+nLF}ncTh5Pg-N4n!EJNYehigNC-rMcjt$(N7)u_3xU!>D^vosStLT|azE6-dF4@t0Ka*q0@Yt|qdN?W>9vhX6T@kL%uw>{;'
        'kw5LLNYELV?CM=4^JNGM9uD0;VlJ7V?7P=lCNX0`mh4{@GA_IW_rk$lYKuLiA@Sy9GTxt4-iO%6LyhMHs5o`QB@Y6pXn@CajkTHay=X`_en8oQJG^(m+THJ}'
        '4{dHdmXZa#v1ITN1|N$h4+uYQgEQv_r|t&kfN+Wq46u*2c;~UBYZpHp;Y+Nk1$#D*+mjRaTne;jbf7(>gY0e5!wACzuv^$(g?*1;dyb8ODF`xbkAI=VW5)Ku'
        '!@hrx19gV>Z%QD0z6ROzH9dol+SAg+9^In$<CfT?ThyMGCeO6=uCY(-VQFd)OA~uon%d9V<N)vWF#D+vP4Q9=vLCn;Ot>SMO9yXCAbVi)8QH#V#U!+}gJI`j'
        'zQp#BF*yo{C-#srwjVRZ9x{F=gl`W&6T<DtrW3+&A3~S~R8Kp6hY#lJ`~V(|h~L78pVJoK|2Xq-X^ZisfUqlo+WdJhnU?Q793ku~p(>jeF@L&giw~A2*cl;='
        'rX_?A2AM-REdghq8+>v=7`Xz34~OH9h}6O3;Dezn@cnzo2aiz1kIqI<0T5=BhDUdVFmtrfM`&Vjkscc&e8|kj=y7B&9+4=RJzN&tr<J*Q@cRdNB#7{Xr!Gbg'
        '5n(ojlXm8i&e?rZ0PjyAcQ{*S%-IelMh=XHcbMSzZpWQFu7u5#I<ui<!<}5lfu-3y<$;|9vIQhOmW|`i(YXBrgMB((?3_mA55lcN=YX@B?y+f7p?}!)u5hGo'
        'gq$b34%}g@10Ig>VFBl{iNy!<MWcs_DPsv|;y$MAxBRz%*TcE57@B-^(r9wTNxFxaa^igAWY1ZnZx>AXiDZp-kq{I;-Q3m0o=bnEP`N!|?}D`Rr{ubx(_cT~'
        '^w$o6Zfrkh4uO_Bz-;+*67K!i4v#bkw|#)`A=4d9xlbksH+DbSJ&qjQJ%}u@XTqU96Ali~guD2UUhG{Bu_>19k2DFlgV!hd(@nz7zPCxZ?bnq4{XO!`#~&9T'
        'e-j2*_Fo&V*Y3SG@3HqRzL4=xR~JIC`MNbrWT~Vi;kvD=3$i3!E*5LZ^EN7Ok^HcfadEj=)~kXjVW$*tGk9-1sIlj!lU_EZDw8Ey+`#!>Q^H&}%{aMh+?P?N'
        'EO5Q)vG}4;e@?t*p8aeoJt@k$vS)pJ{$$&2FPm;th3CyFu`XV9iYiO*EpKygaNT1kUb<9b<(q|S;hpYTca3V!c~NHd#bwjB8~L(vnio}FEVeE6QYorTZM;}0'
        'H&7Zy8DDs>)hE5|a#0pn%I~~SKl@yXP$F-9DKEV9d7&J~D;BCG)yMU<7tcj@xqj5ID$LXDe5uAn*whrxv&*awE7cSE>ghRVV7*A0$+=i4XSh8V#>=u)Z4A}#'
        '>Ru=~1rYfG#Q*@pF$6cO-lmGGE`>5wxb2;=T<VUN<*MJq>OvsO8an_=BkB`EBK4d2e(Wc4giw$Yl43uS65)VRj6h6)+Jb@-jA9-{eu{Z4;VsB8tK}Q5Sja&_'
        'AVdL$)K9oCQc56_oG9ByFi4_^(!lpI5<JF;^FTt$8Nob_5{bFLDYh!+s`qulQUE_lC`Txv(vM{TRRL6hDB+PZ21O#_0OHh7VVVe~ANvFm^=Tkgqv)pOQeI{9'
        'wN^5cQG&U$2lPRTL`u>CFbZJ;sfcle0An1cJ|MzR(<r9YM?z8nc^sseX(h)+BDdvk--&tmuU~%n+jsx__jm9A@{6;x5C8qchi`xT{`dcU``2HcoxT0fAK!lS'
        'yZ7Jx`rV)Yad!4&)x-Gg?A_nLef#I%tUq>k257jp#_8hPr6uf@HDJp;+`3<NqY%<0VF6?ea1s-m0v>=!A_{|m@|dXOF%gI{r1U@;5lK_V1xk`AU=c|8to?S;'
        'OeA7ax4eM{ShZFpF^D*1iR!WxLo8x}F^rjrC;*9IkQ3#)LBtXe1LRW_rEx%%VYcq8M#*Yet^=%IMXY?*SK1|yK`JAL5Ke<gCJ+%{X;*!K6G;H~BjF1mfgmxJ'
        'l4BqGJ_^v*m4}CYbHPO^*C@^Hx@ndx4_yV6?B}as7#3wHaxuTIvpAG*WW2nYNc4H5iG^V^9#@mFIBx=e<Lgap^qzj%3K;84Prs~Gd0S83UeFjO?4PIF0c#zi'
        'IH45rK>Z*!)NfZVGZg`gC<|{qrYW;M!L4O)YP}STg$lQ!5|^dfrsh>t|M(;I@Bi$N4ch'
    ),
    'solutions/I009/009_medium_2.json': (
        'c-rlqOONZe7034h@*M=PCv*9JG~1x7E{Zg}OkmIwHKWvHxw1Srw?P(dHx2qgfo_YUX%_9GK+$zk^vm?#<YSbwXKYHgHKs_}n!#Ko7|WK)KhHTlq-6cbFW-MJ'
        'ibji4mCMEG2hk|iYLQK*dOXX^@w~|I^lY5Z%j{N7M;EJe^U3ErF0(srPUoCo62K5$e>BOLv&6hTTTZ9zcdpgEc5DjLr84E4cR#J(iJ~vpf6Rwj^<8kWIaWoH'
        '-I;nfr&j;q#r8F~UPEjjNbBHU-TEJf53fJlR+Q+uD#~S{>s2A^d%`ZA*rfyefZ0`{O;zg`UtR2NF?_7Wb`8*OGa|K?*$1{>LXU4VL<h}SYnyFtVhbevxK^Xb'
        'THWG8`@psbsi~3<o^EmCL95!vr{K6&<40Ou7h+e3*}=MPi3~Wj8XvT(ta;R~%=QGs$F-U~((1Ys?HZ^pk=YWNEs^u%TV0P<+r-p1F|$p~YpLK!U(-igUGp0i'
        '2kW-=a$BN6$G5s>NNU@T+4knO^lH0B9O-NJNUQ5kv}@qDL~ctIwnXWW!C9?q*e2$r=282=HnBW1hx12T-DX$&z;3m)TMdCjvuokX?Pd$R+0t&dWVPCM+Fkuw'
        '*F0LpdZvmjA20Ihvdr??V&7<P&l4C!mx5azVy+eoJ-gP$IL;TPIYR(^X`hhKb)m|9^EqPh(w-VD7TNXeR?o^sz3E?WU)t5wCKjuYZu6v4Hu~X@eln_mve3m{'
        '7VF)wyjEFR8?RUI7TKyG$hYr)b#aU!7)lV^F9^B{LOol^Sr85-2=5g{UG<QG>7nj=;9fm+zr&=fAQnmx3u7Q2N)HKSAQ4Is1Ys;BLkU7*^uP{j8toOtL#62h'
        'dHSP|KM9f+-A#l-nTUik5e}s&R1}d=f&yh~*dbM82MZzROaxgdMF&QE?5v1~QnWv=k@Nfm3iqxLU2FuL6-jqRq|ao8I^^pEg7!x?cFsnqL&A26Y~<`UghCk!'
        '1&VBh-EBmBjci2R6^ULWo4N}^{hFvl%HHoZ5$cMOyW5EM>a-3SoA)Y6hVoe;LAXQ0W)4#$_t_(cgHwduqe%AZG#tuAG}Nsb5=s#XWTFl;Z0-<6$ay}CStv!J'
        '?l|HO=^FNWEsI6JUUL`JVS)`|M-%P2qo3x*t!ms;Z~p8Z?Dd}dr@2ZRRex$Xqi+1hg@5A;u3;ClJ^1Y6K=JitP%lold}dFk4i;X|>Zqmg#?cXF*RxOKTBdQW'
        'EuGEMrd+fg9Z`0@f0LFY;H;Y-tyDH5=ZL}^u?JcY>mIP9W#7+gMcMYNQeI@&*=)CmCwft4vsLfiy%w;4s%u^kCd=aCTa8g{lMZ%k+hnb(yB;+ZY;@x`-Sn_-'
        '0uJhK4im=;r%u8_M}rd-TsUzO4!c^M9u$tiDME#G6)r-DI5|m(Qyx50n3HhSCLFg2mjliz<gjkW&KoFQ1Dx^Dx=#});dPUf=;rdg_U;-dLiDM7&*UYW-RW7G'
        '7jN38Fx3OUdu!5nyU*0@%)EBz-;D`jbKbVM1hG>Bb}Rw<i)j3y(nUpMHn)1qwFv63g88fP_ekSjUKbUF`WLa=5a?J072YbS^j5*Rw+iNO3+}IiKd!<){Op+2'
        'yv<>#V-9QFzUY)ch=0!|-YWKVerFZ_xpYtGr>;dHe-+GMh4fZIk+%xE8=cIx2!C5pe_Jr(t%6a172LazaQ}S4{qqHv-sxCiZxw<(s=_0q<E|OqKUy32RRYa|'
        'oU@p}hj4(5?mr_Wz<)aD-)D&b6ozvD>74)Um=XUXnE#B>->Dq>tMI?@;{KO^!rvCcKfr~5;**ajK97t}I%af4hcG+dlL(1_B6QAT{_~Fzxir9~G4fVH{cjVn'
        '02y8OkqGe_5}|(|32>W0_}>Q;{`bLz|1A^gADxnQzGbrKuJE0jX30Y?wsQ3P)^dfgmc>$AHI8&q<g5G5pW0GKYC0Wn>CNjRU(OffIKR`y-clBEK3_dRvsw8e'
        'O5V)WZ5A&gHA|u!t&-R3&Emr-&5A`CsXLWTSEt=SU$Z)^dZH$qUB9ZHp^2)J%=t!0v=I`mo?EF3nPsJpvRSFCcehW|e7JhAxYbFfO8r5i=Xn{e2BB!8rfL@J'
        'wVqhbRctD&YIv=)>zh(1(H3QWXxVne+t9Gp&(nt(;o6!ROkAQi6js(z*Bug8@ER%mg2F}vMqxuemewzb5{iU98xu$S1w9cP7zyhxC>RPW`bA+wQ9AB;#n8~I'
        'Lnv%80ELD^VcoIHU;_sl8t94p734mYJ!2L&R7VSj!iKUC9~zwpMZf%V2U=K$Qp5&F!h)VjSa(S@5Ot1FzkHtinAU}a?Uy?x1B1`HfUxX|fUq<W>xFo~m}iG8'
        'SP@DQ9vTUYhDO4oP{d#`5|;H$!k&@M#r=Y(;ZWFKkU=jNHW=sWp0dNiu)#VT?-$Pv#=^FG4fU$13k-{&4h)MtVc2?8+aOPH5I;PQZWL``ZR5}v`fS7$cPBIX'
        '(UxG&pe;Tge)Y5pYqfd9EcA%t8;on+>WwQS+^o)5K5F@pg~4IFA~Fy>O?0h!XU$)CKpM6MrGhPtV@KigByc8TXXcN)MtF15Iw)AMCBiW|GYvZ+;G2iDcpEp3'
        'huk+?LWKrT;_@^cFFbG8>>A-Ld@d9xF?e{8m!2fR1v;<puJ)GT1wcOVoZoW+kO%RIG!lIPgxH@RCjQSiV}E*>_;YvI|M_O>PY(xpESUJy!}x_BzVCK}poc>c'
        'Z~jaG_J^Zz09*Jo0ee6X=#N++e*hW#1IPi0H|$Rjqd}m*XP`8Me?yMI)y{$b`kObzT+E*aME-ncfMr-hq+{%_g7<;$Jy8G|3=}|qqV#Yt=&!2^vD?jnKl%&('
        '(O+<W^cR9bWb|PG$N_TcFcx$0pHv1&$JBqFAsS#w8vpwp%%A(`{v-XKc`5O~O>mBdar~Vc0zme+h4k;K(jUf_tn(s4FAVc}7-o13!z>|aXP6<R^s;3;UyRY^'
        'pc!WO=LuoIg6O~y<_=Hp4vZNl17oWD-pv=CjbY}2kYV005KB*hFw>zS%=jD#bEvIqJ7npe5#|nxP|r{`JRidh2gfj@r@=70vz~__=1|KQbYO;gzcxC}e!gOG'
        '`}xXq?B^Q_(Cx5!F6<dUrKf<Hd&a8}?stdblTgh4!c2$;Lv%y!!H!tZ<Y0&1);Gw^LxIe_Kxii>neos_=1>#1a3pi6?O{>BCJMHtZ);fhyE8QDmxn(M#!Q|F'
        '#>{%&)7M>5Fdkm?Y$JFQj+vd0V@8J<<(@Y6ZScR;<?t9Dn6&V~wB_g+PMWq+x=pCIv5zi0qWt!KWg8bKJBQBHZrhP`HV$hef*;v1*Vp!Kdk0HryR=r-xQZ5G'
        'aOTdS(9_(|5<bz5ArX9<Tow}N1twuvdyC-U;c+9nH$INTZ(n`f4DvXelTQ3NJpWPyZNho*{i{zDEIkn9r{Qafc$#YsknnlsG<&pD5<JFF6DbUzcf{|!Wq9xi'
        'cTD4*nf>q~ewxJ{I1O!a@kH5o`og|HTyzbUeW%ZbeMkO`0QAS_&$0P7@rGh(02R_(MTi~7gtrRruY!v{0ih>O;QRMn6hMVPcF+&RAArCoXCUwc<PU#ji~6I$'
        'AvTPq{`te-7M%2v#a?#KJ~$zKHuStRYYF;DrNf}-&#?nI>I1+hrw8yu;F<xlv3M>3KJ}m3`lIgxya4!p&ae6NUEc250Qdnm5f3oGMuTAZomKE5tQN@db6H6s'
        'z&cyZ`<7sUH4FEQE7X560_MLM0rel6i2q6g)PE%b^0Jb^pjQ&O&!j8+uZ_0X?t5*%$KIp(M#n#0od~gf7=cEKE{v39yl$&;L6(e{^Z7mO`4D*9)eFXjj`Q33'
        'vRswKIlm-;ZKfDo4^;-;c<EJDtg%^=#nmbXQB}fJSM9jiweG7)W=!yA<FfcBH-9do<t+QzQb$@9Q)AHb;q!~F-(FRIGlkEpkJP$&;}uhu?XGC^Bh%Vt7g4%2'
        'V)Yku)50D9tbJpebDbAid2?H}?OwjFqUM7|na{T^jZ&=^nR)TS+{A&=sEYU|dTqWLWw-MpzcYasef04sMuZW0A5616x}N4Ha-w{0N-|C^-$e0LWw-0cYfXi-'
        'G`n7!PBE@(8c(y^tQ;?lCuXY$Q!xYUEHlzmH8;`l@Yy(C7KLf!*!;ixQ4L%I3J|0cn16^u48*32MOi3gsPWc2<6>z?S~fF&A1`hcqO7t*N`Pju#2QT!U|#4H'
        'O0J~lC}v8_I87uWF-RH1jBtq=SIT@N;UG;Z671pO;Zdo-u!@BOBm_bvDWp6RT&0viqy;gyoj{pPCX`CfF;XJNNC>H+7K~t#P7;j;-xRyZr^fqM$v`W>WkLl)'
        '3DrE-5}E?20+U2cFa#8-L;#3Wp29Ry8ez-{BIesbr-aZ=$%Vel^lPhRq$dd$lun>&98xJsC14c71X2~_2?C4>m~ucAPt!?EDMw0E07WcQW1MZtah~XHx!dJK'
        '-u>&B-~a8~|NZ;h@BZ?OtE=z-`-ktp`R#YV|L5Dk{_5)L?SKCG_Uqq$_w}#e{plZ9S3d?2;j626fB)v~pMSId+SL`H<Fz#|=Wjw<!e3eSF!^-64Zp>`LP(Q@'
        'Nyr!wBqlTkLV}4lAuA;nF){DQL?OnI(F65_XqqyiP?Ag}n}9@&>I<=qRHEi(EgGoArnM@G!9+lo7?-6OVihZlp$Xs#1t3uj3L+Vl6PAD&AWqRFjU_RLf!k<U'
        '&Q{%Wonh@NViU96XxGAY13h5~;Z#m^0ukXxyYT@|Gy#H76gOQ1C=yex1?G@*B+)jM+q->r!cC#qPpLmlB1bb5p{s<F{d|=S$9XYUGc|ovX7N~mq2uNKNMa8h'
        'RW2M?{c$x4tLrM^SFv8T#`g59TEbYLdinXnl(&uK?Fp4(#`_1Vdcs<zC@6(wSV$=aKvHh5fk!3<=96rEA2L;;^&xJpdsFSLn$JzX9UFC7nr*6HrS<pUGynY`'
        '!3d5C'
    ),
    'solutions/I010/010_medium_3.json': (
        'c-rlqOONZwb;tJx{2hc|_w=pz!`>QMWf3^uO%DW$r25iPONt(S=X&5p;*AX_L4a%n!;gi%FkoaI1o<+V$HxdMbxTDy#a7ih)#R1?Vg}umsH#8DIdx7|wfN&#'
        '-~ZldbhX|jo9+7Q2cxTLo~(<>EFaGooAGkBc*y7D#d1^JC$p>T-MNd&PxEwBJmlr+lqr2fEZ1`X-ej?zXXWej?QFJx<t|y)j?0$vO;UDHzWRCf%4qb}{zv&{'
        'QGJ$NAC8mNs(2_nKAc+pqu0mZt@At8&H<Co0q4$va6d2H2Bd!a{fnc7EMF$8&32X7MF_WJ=5|cn1LLYtZpUr|(rrMIgNpqxKfi7@6Me}{Zllz_PNq)U#uYDI'
        'drDWYqURfmx*ufpq;Xt-33k#&u5`uEvlM&DQf}X@=1hCif3DdisYQ`1QFvIY7Qe39xNA1<noY=4VI*DYN}XpZ{*tAT!^k}_=UWOpjGO~~=I9eISc>bDUg9TB'
        ';7ZhP1IBH@a*s4s^MpBR0@p3tHJfo8Fm40(%$SldSW2jq@xf}2aSvP}#%;jX5;I{Qrm`mov1@(py3e@oGj0P`*L2A9Y^7eXRb2@^87};!ELoF9YeydCPpMM@'
        'Q+JK)4NGd#Q}<Kt$ed>_{erdX26D|{^l6*8wxhIWp<4Q*%)?&VHH2X&tzv3YYBr+vDM!s>{8`qje(Yskt<!v-tct~Wy_jt`#bUm0n|jq|b%fFz?F`&yvR>!&'
        'yL>fH7wgS#-Y3Y7bHZYouaeE;@IJTHeY^a4aW}uu=bLriE?*sgb-Ss}0(WoSFS1J6)!+Q>-(S_=S?8;VBF&$F<U>+yYBg>5>Z;f^B>C~xpI@INh++w%t%8{K'
        '6~x*F{piO(IVp&G2%^MS5ce0vq6!lJf<#n7(q9mdDoFVY@(F6`t4I3}vi6u}t$Miks5e6sWaA2=%sVd<EJY_0qw-cn<J!nOswu+~#Ic;l<2udXM8aQ?Px0^{'
        'XjEb;LK|r+u8jgln)a_B(x;&L$B`MF*KAy``72^1t|D)zv4DileVpb$w`N$1(4592+sI#$h-)MNbj0M~Y^1OhaipQ9<2ub>P(Z?NU!;k4pLrL4X0a4mq?JA='
        '{$*ChUFuUT8yO_8@qq0R6Em<m$1;&b5+tw$DI`Gw=~{Xu$AE#RuoSfy5JtTf>9{uXcbf4ZXEy3MvjO{{QP;A9VEGJbpa~jaA`#U@0rP9+vm>It6$R{GYoFPy'
        '|L%3b_BD;VJ1YYAuW8&3Y@x6MNniz%jvU(FHAEOJMObkZFvHeS|CS~LX4sTP-N}*^%}4~xN(@VqMw<1@fUHer+`sXKr0uA~P0F~#%@x%0m5AwLb)Pi8chLME'
        'C))2V{m&Lj*68|k_cH21Z3B<$tvDM+UtFK)x9;=CAZ;X<Mu0SSxf?Z>3jf|4-PPUSm@YSauLr!w?woXL5si1DhOf70I*x?5$Gh5Y7@_`VU1Hta<cyBl^|?p&'
        'o@7VByUF@w$8}eBJ63d@TfbyCzT3Wowc2!j%V@DG?uz;IIZl?ZH^qFHsh%f5_j_H9Dwu6oPakR|+C%1ho;nZtxynpu%`p$MS(j{aTDCnYyE#EPSGVxe&AW8V'
        ')4H4LUR}5hjT7FpaM2}Pofh8Q-9-?t@Is|axIQg>&|_2LTij1L4IG^6v~cz+p&~+s3+yZ|@j|>KQk3dfcV~q24&4S@H+z*h(X!uaPXpsb_nitu%e^)|7oX5+'
        'p{4zf%+P9YP0zJQ;tNNJ@Ro%|F@MPCo5kv5*YcvemA18~{Nefi56>1%&(~Rv1y6Ii)!IU1F}Yho`8EMp(fC?dhziEwDg<1Gf~zoK6^*~Xgs2d36;gmzNDWq@'
        'o`)9mY(m4MQ!}`V=eD4}O<1rB!(LS39)597dOzkthL#6?uZzMXt+9#;QPGk<I6QrLtFT}d96stA---%SA;Bsn1&=z(;VKkZg@R`wCE+TbM<?ka55iR#xC%>N'
        'Q~^k(JTR3~ge)e9ki~|PKR7(2a}8Hvz|kt;aUmEyf57XC5^xm?p2Y|}i}67uLbwVez$z@fG+7ff9gEO(3}0Mx`0}MCmx|X<ge@sZz*CU73b-u<yg&*KS7Bo;'
        't_3_Dd#iwtk(MRCgfH>ERlwt-C8PVQFz|d~;2vq29s8=VaF1B{Hdvh#6u3)EUe2C?;v@r$6N4vY2A`!1coGugLK3osdqlE9?EI=hlm!hg3x>d(cpl)&w~6QG'
        ')V@tTPlX0v7BqaK@2kSXZP8K|d_6)b1<RmRyr=_E7F1|ifbSH*ry#<{$b<r(2_-xeBK#T6TLs*l3O>hH@TruM@O%uPV_SHDTX>PR8ew)z5oWh+AhT=(jt$zf'
        'VdGsITE5F5&rItr-$i*yW<~at)16$u|3XWJN8PNpxzpoSzFIAI-*Wlf)q0i8X5%B@^KP}+F4yC9@sO`tTUn=z<?imG1IT@peVixvMY<j(^KA4!PqGim$Mp|K'
        '(_*#WjFN|>nC(t`yt!z1R&_s7F~56P-9a>}S}M;kg^UhDM!UOqsz&C;CLa~^O<uivyqD;QyVq9tc~&Hw{Ie`yE;gfGF&j;iSu#)ay`D5#CTZDO)x(FpxO>0J'
        'v(XWD`gCQ-%6Z_WR;<HQ{Mi~Ul@oKrI%%m&nl4(Z(DsH5gO<vWZWW|)!IIqjw!GN1RDW(kWEQCZUAaSp%*dhPTUA`Z?a*kc{@64$TB^V?P-IwY05A~^mWqT1'
        '!DFTJp|Mig8!I)8aVfl+7qMBX!aG&tu~J!NRw|aF;h|FfCyjPsCc-17vQLAQ>W@jrBc);u{ZEIKip7@lpUK81rTPc<<$_XKTu>?&YujItjZ55Q{!3~SmrXc4'
        'PHF(+l0~M<1sI7(hHs&vQqe$ngJY%o3yO_O^^a^F83anvV5vP4Zf#@~XaK^IL<Xh>NTP9ryGLHCLJB0oBP;S=i3owEh+%;@Wn2`fe;BFQxI}+RI&K`{;Zi$|'
        'WIhdEs*21@?UCS$hD&8wY|@aKcHCvZ<Y;b_NPv4Ouq1ITzlBh)ZGXH}2H>T#0A6Z6hn#;zx{kbAl1+Lf>FC*XVJy$-T6*wG8(V9QjjhJ=+uh?hw|CM>OKlw5'
        'F2<%gqjPe$55@UMXY^}2_@Dgjm}`J>1F*cj)7PZyWdDnnUEXT!{WlJqj_0RgtpH>yMMtJ`(mR*214hQtA!^)9cQA_#n~e23{7!1o?QOk;2cuqP&kQxvC7gB$'
        '*VvKb7vRB&S~6rrZAV5C_`>}#fi%$KqJ#7r7%Jv<*t+-@x33c8Qlks!uTnLoK~LibFO7FtT=iTxL(9Ep{pt>laE%|~22Xg0!42=3t{Xa0F{bBa7+N<Y2$!!j'
        '6-Uo0=2dhzZ$rHpye|AkR`?zL6fT0oRWLYrD-NLd(<E$i7K3`hdcY9DZ6V?84XH1M@e9Ap+Ptiy2S6`>1N0)M4;BRq_lW{}$%O!VC7i{m5CEI<asj;zjvyNX'
        'px3?udJ*#nhvQW^+!k+iU1#vaZGnKsHSnTf;I=R(1{#;aaaRLC<8m^H6r^Gdehwe}-YTMSZM{|K800SoUr>7IQh0PKdnwPIffq<aV`OyiNu_;_r#^(RuDqAi'
        'M8(YMp+s2<N2?)BZr_Nqo$G5~p4r846fqJqA1IX8d!JDafum^P9<lI;<yrWypoQC_jVS9+rG1$y*#l7)KBMDe5Rad*@HBS8P+IT8aw$++1y805ZcfeM55W*{'
        'RJnws$~7ESZs3q`0Y{Z<xC#UwEkQt)w=jM&iW3H(*ZW%D_`IJSpO>D+=M{q7&~8AlVZ4U$Z4!DVs{wrbB=ll&7UQx^{ci+kSO%g<_kr@b2;%@MMPweXx65Q)'
        'rn0vlH84UJ8lTq;jn9ike6(>P*vy|BN(P6YrE&4I0hmq}7yRa5%XnO;^+@QYSW$GrgkG#D(s2a^AcHTM(2Et=e|3mnf2ZLgdO4P&$cSG5p~l4EY;?JZUNo-q'
        'B`|tb+{fP7xaevB88#<aNL+!0pyD((IMm-rEHV-|fMv>KvjhFDBqGC1d&Kmfm}aAKda;<;0SQ23*+^hPaZO|bt-sgo;Mjpdm|oKhrnhqwn?xmb#-^+LE8>w+'
        '=KgaMJWwwd6&nxKOR*rdYG~+SG)^zlv)w{4y^MYum|lTY{P8foXo_fLxM~0tm&G+w024PLXS1k#qcUKo&7wXKBZSh+#4sqm-o)MjO0NtgwL&Sq4TNd;q3L3l'
        'HqNDIbS^qTzg<U-4Aa<pb03O!Ca<>1iESJ<z^=R#Abie+<8XQXz1`KC4Ll;i>or{v-6jy3djpY0XjF9{N*q8h#|Pb#-odLXME9$}wP+xdQlsPJ&Rb%fhj#3+'
        'H#==`78oe!&Dg-mzAi+s95O(Tp#$VRV}*o{O?>J%;^^#R^h*37r>~L@o7)D1%7<OVSc-0OgBRl+{A?+)4K7{<rztIZ!GEPZt_XhZBzQp{rkoENVX9=$6)2Q;'
        't4ZHc&O;}N1l{C_!?O$NEP6&d2a}Om-?0)3xHo+--h$D{?9;@p<0G9BA1KgK^qaT*z4~k=bXprhxaZgmr)ZOyG2S0VTfb4X4;!?XOVRdLVPf#By_+y_ZYu=?'
        'og^F-*g{hvaAKJ^`V~&;YJm`VtAJCw42wy}3Z-aMI1!4$S%ZwfVYCmbqhPeXRUlxr;Ur86Ct)i1a}kt`K|J)vd?64I5g4{n7}&Ib1~z{~U?YzG!6LA|@mla%'
        'zO<K1(e`cv0ho%A#6%1Pwl}tQkO*vy)gU|(V$5LFAn<$$k7eRuL>0zknc#>}1a$1>Ag~eAF~YRefNf#mr3r($3Xcm5pE$Kq?ffa)7&=tUCw9sHp4i1N1;ni`'
        '<*^3v5-C}X2mXm3wi@77R>Aj=G<-Ww(@P<W!)IScy%EK6>l=a&N)gcJFK6){u;d62tFSRv9DQKPX^h82NO);c@X{jTe~Z)bZ72!fhSKoucwd5b3mjd+E4760'
        'A@zYJH((VOK1M9u78X8Vu<*H4TY>Y&ffI(HLm^<v2||&CCk=YWj^Z2Id{}7n$4TAJ{(Gaf+P&50E%v@j-{<K+>`tWi@KEBbEMJvUvhn^}OBWQ`c)MIaB14}N'
        '!V#xFUghcHe!1Q3TVhJz5X%qSU`H2K7CpG>UDa-Bw5&)gsQRdCVwP7Ia{b)A?<PfQgO3NFrSBKzkL%HPUi{-WALYqvR$6rP^#1kHaqlX}m5tA<w~~GHrCZ9j'
        'Tz`!YUy$4T?0PiamSXcSm*pisbI{&7<>lNhR>kK1eRXY*^7ATeK3i`V%j1=frg^e1%3nTPmVr=eOjhap(TDPrqvC$KT0E4IH~P_!e^QDlMLtH;d@;J4Ey~at'
        'EtX|VrI$A!N9imn?)P`HmmSWh#oe|X72~R>@vOKnHsf{aiuvvyaIVNc(Ol)TWLbv8(|hA|yIPgkI4=L+eIbzCP@*{z<p&6{jM>MnuBwamW|fqN8XvtgUTxh_'
        'E9Rx+$LseAld7^qX3{j(+)hcJ=`5j%$k=p}<r8Jq)Z}?WGh$fz7H3)crcSL%O`=koC6hc!<kNlnSDXAxr&(%9CMacAmJyg4olK>mEH|RG?S$HFGLh11%~@hn'
        '&Wy1+&5aV=RDE-!56!L@v(o!c%Op>TwwW}HWir=kZfV(oOvofN6HbX_NoEM;Q$3~AEXf(?S};+5n&eX<j)GVDLy>=QT4wnq<3`E})nv+&shC=#B&8XZNy;aT'
        'C}rqW6OriYbdpM`S&~aaO=_oHIW4D)EI+n;e4xQM|Mkz`{qYa~_uqf`_P76Zd;8u0{`+^o`<HM3?Jr;d{uj5mU;od4eEq9`{q|SC{N_LZe0%$Mgff16`^}$z'
        '_w{dnz5m$lEs^8BHExz4F)aaCR&g6<<74=(9~DxWWy(^eh!LrfQ(`Qc<V;dqrms|#ucsnmO0iN8%_kz4Q)LpCWfQ9=Br{j_M?+jCS+d;JqCr|-UTu=4WMZhw'
        'N|#MJ<w=@wPE(akBq3R%s1a6CJ5d=)3Dc5Irl}RBVdya$w)5Sv+^1N#i?obcU24xwN~YzwV2n@gB+n=ly3}6!fM>ZNMo$u*kennUm3eNsrdl)0j-lK=?5h*r'
        'ukt+*;;GbM&C3YgC6wZ4yJR?Ctj5VanSI<8={Wx~Pq&Yy#H}1vE*w|maaV?uyDH;Xv0hz`>*;s3gt0&M=BMkjy<;RFPpAwtZm(4JgtbdiOqUZl!)*DFNG<i#'
        'MC__efs08oehita(Rz*B>ppaQpDdSUz8#n9ifM7^dY9I}|Go0R{|D_nJ=X'
    ),
    'solutions/I011/011_medium_4.json': (
        'c-rlq&yVA_702%Z@;?YZPiFa>RC5h_>Y+$;%LD=?Q8P+Ck}J!zI}LJZdufoiD9~$BG|izs6exNwivBa*WdDp(_KZ!*wnh>uTf3dXF2=GX^2^8f9y#)d^cU~H'
        '=XtYbDa+Mz_5*L0D7j3-xeBtp3>HOxr?Mbll<BRU&o0*2=HcfmD$_fqFDC?E3J59jAAacOnlN8wu|A)z=JU-v*K$!i)+MS^>WcKcpH}a9-WQu+`ea(&3of?D'
        'vMAC!Ens_T^@A>UuZ8g%65{{?^MDx#7(KrJY*$gN7P2T;g{oJDjr)AFDr%Mv%>!;$g|}60UVM3Ru*L9+7K@`*o3=ovLTomf;O<R^rs1I38f4lRn~lb%Ktj7U'
        'nmo~H=pXGtvs;L%mza7f>E7ykADYd<roD-2Z(<6htXr$mQ_kJBN6orT6Hwlx)m?kkEZ-DJ{cf$sPqeyTH$T?Uy2VXZ4E6|WbhM%5s8vnlGt{ls^ods2T~{2f'
        '&Q!%~*$;GYb=_lNtrN}4OyhIY#9}X*RlhbB&z6zOWRd2<GM}%?G|!fY(z`i=U<NKRV}@_d7IL{%*|jQyC|{P90Xexe&gTnN$THuahMbzG_1)=pcB`^-S#SCm'
        'yO(AywV`Hx>NbxnX|o^x=qI!KnWZZ3(n#&!@=~T{ErYM$Ez)&C$ltyD<wX}k@UWndKK{gsAlg?C>aPd(&;vnVLD*G~@xy{(UqNJC7wX+(w7;IiJ;n~|*-dG>'
        '3SzDVQ8xzS{aqT3>e8aWAUviA`K~$)0yl!-fHaMI1U+KC6+u^um@7rdl_GN3t@{sU*p(ve$c@OjCh9L}K(6i+`2)O&jjITv-io*@MaY$3i*aq#-;Ml<2|@$%'
        'H5pY9bR`Hmnl&OcH51`+P1IiynVN+LWNX@EBHRCuMZ{bwIy|7E{%$>Ba!p2^TqEJiMn`6|u=gKC$nS3?I?%HZJReH(;#M{u(X5}hURb<7P|rM<aifY)O}X_v'
        '(RNgKD%0SfT^uRA9vO9mvz8;#p={D}f8!5>#thFKCyo|hzoqWJ4IgaGXuF8VZQ^lTC-k;VQ*7g~(c?z(haPGcW!p2oyhyLpY(FAmwJg(Y?d|&`llh>ud1_TW'
        '-qeV^ZS?F{wvF-1>pM-ox3W>2Y%)Z4Gh21lO-`b_IjeUdoc9urhZ>x_b`*LNgH!C>;Qc(Dv<aujg)`vV;HZ6gOtU+cm3eXBmT#($%@5Y3?)E=^*h`c9$+eLI'
        'n@RRy31Y7V+_MDVT0>)e8zQ2S3Wlg?%!7xhK*C;yZ><7DYZaK=tFX5Pv3E}Tv@OiT&$?uzUD%?tg{^)6G-iEkd%vA=i|pf;*hdVuj~HsNf=wcB?QKEqdxY+*'
        'fPIT#_A2}*Rahh-JTw6T>)=PwKJ55AGF%d1@9=06VP~I$h<%SxV6B1?YZZ)-IdvcdBNrn3$lcFs)IM_i7J>I0!t6&oZa>=fRYAD5iUTpj>|>^{3TodYl-jFc'
        ')+!jV_D+VaRd8f&3r?R@aV!NLcqVZt=V|<ye~i4ed9YETre(2GMvXI76#4pT$ET*$nVipq9c6i4<g3Lpi1IsC94uuS<%{)46I*ECi|;den?_4dX0dmpWc*Uz'
        'FF*8>v{;s&yp!pCec8h&7wfC44=d8_`bG8egjbcMuh&Antq^bhQ9)HmmX^v(vr<*>?mnpaaQ$9!tKw9a>VsG<^3q!;UN4k$nMG=&Cz1;p>B_1aUaIu^rc|-F'
        'gH9h?w#)KcZndKFj<LM8bq|zXatsM-!&W&$m%N2rMTlO4X>hBqKF@wjxYhm!a>O3tsd2PqV$dNSm&&APqgGu3e%zHH?1;<~6XSaQaSb#%YPCO!4dJ+S26Y9k'
        'x*{R^r$u+rsxtu68MR8^4r+A(k;%qoMCmiMI)Y#O6YI2N)M{HYVtr_A;0jx9Q^d!m=|;v@A%EspUC%?@ajVP~CF+b@_0Pzyiavf#U2&^ziu`e7e*m@$!Mn$;'
        ');+O})~q)kbO0#pcaSzZ6IxTTZAVRT)$fg#Hs<zCFt%})_BKwNsYGvbmA9%xEnN=I3$Ehxf~$Ba*5@2Y#JzNbHr;TDZaQU(viX<)sdW$a?&co}_PX(DxNLT2'
        'FdMiRjs^-B?mPvz<U!)x;=VgqX$eizg2L0Yqwp=lDLb>pr-PLHlR(PxyMdJ3(`g6jR$@=L_EzCPgYDbv9f0k`8Vbes)Zzi^2->sp$exXd=V#-Eebf<a{KrA;'
        'AHdS7J(f=GW1rZQ?bM!ZC-$r#wU0VtkJwUsvYpryhuEI7BlcuFK0n!RPwXRmm>a=ouzgzun&^5GV$a57d(M~GbH4cWt6JV&ydF+sy3NN}2}bP4%ia#p#u)7A'
        'B*Ko`<MqTIucxOU_?dkQ;`X-Sbnx`!nT<aW8xK3N@jkvJkcr2y1n@~4BQKE2!0#dQ1WjdYXEg5C&iw_^i6QdL5z2$d-AUQm*3MI7<ogrO$PtsyCbsH>Pizr^'
        'nA&c5C)|1N#EiTvau<%fP{$b}?`jw20pKnkmy<o?zRviWkUyCsKDAwxpSN{>YQpGjTW8{G16*hOIv+us@zel$XZt$4BAcD@@uOhGR)D;#Wfq8@50H2CO$9^v'
        'c>gT>I=8wJoE{*L#s}n42M``P1msztZGW4Gy*Ehie$)lPZ@38P49t`Mg*T=^4UcY2BD(<cq-E3V#^7B)>G!7Z*+o|}|IB<mbiT8*I0^ZT;Fyr2CC=Ky;Ueeu'
        '?v{wHsZiv6B}KOfj@BG5!fz>ui@}7~uCy@nn4a0i!BB%AUrm8dl2nFTobWTp=HPADq4U@jCy7l;&g|oZ7nZrV_=yG}hThF(3BsCuum|cOdRMl(ht~W#asXP|'
        'Q}E+ZlFuswj;lDsihyx=eg|RaU`YV6UlM?ymjvt{DEz-J383(KNx)Huw`Vt9Y<6$IuoBs?`#|<6EQV9~ri;n0OmMKQ0NEqb&>oRS_K0*}6>Q(Nfc?q@XumQ6'
        'oPTA4i~M1q;a#juu=f+pCNbd#V?-{VMC20t#SOjZ9}d3qhfZQ~l>Gq79DGBVeUETDc!}2Y5{vUJv3Tg8wf#3nJ81WVHa}qRS#+bKpRO;2U_05F#j4O!;$YKO'
        '-34hJtQLz6t^Al+cdI&rLPh!QVpXmSA_QIv2q}47;PL2XyPm2HyX~zPRq@((aT--?JG`o>xvJW8v2W!UVX94WzwNr{CfC0%yj7O|Y^6LUi@7#z`FQ?f*MBdn'
        '{?mnL)hW3tUiXeJ%j`C9`?zz{br)W;(qh%Cg>LFzKW+L*H|IJp((>lEYTJW+Re8?`%Q9c=TIwZAE>r#DgN617tx*=yjrUUD>7}=eBEQoP=za9@Ct8FS`QTJp'
        '?p@Dw?Ll6?&?V{4F7Lf)F4Nl$E}|>UlJt6|gCnSF3g+o;S_VtqCD|Ilzzl5i|4hy0LVLyIxgc5<g>GY@|F0kKf=d7qC!qSlgb73*zGJPbV_6nbTPoOfPf)B('
        'mrFD40m1S{BFZX5U>XU|F=t5vaV!X=oJT%aNa*))j1=O6AVRRj5VO#y5r6>1K%evDh(?bz%&b(ejAEexF@X^IR2LWvE)z;1Qi5pXhR~10kWydQi=>D!62ezd'
        '2}ZC;!dPL!x5X~=x$b_WWS}JAeoO^IF;zTLKGX$J3Bp)}7y^o9EC9p_Phb*Dg)rv20s3yB5<=*<<U-x0>ZMUKQelh*r6J@XK{6qU4;Y0ohEzs4M1U~?6Ap;v'
        'NfJhsawHW6P(*%$nNf0-$7)yZZh_Tz|NP~fzkd7Qe|`J?pMP<6_2xgnfAh_6zW?1nUjOA+S68q9{fF0I{r3B>e*N7a|9*A#W8KC0>gv0{ee?QHUvF-^x&k!V'
        'SmSbW@6r<X$|^c)9_-w2`JfQeIA%U%3<wetngHR0P$3F+x)Bl4??*%;#*o$nRY(*~n2;!rL!X5p7PI<NwV90NqO5rX^|5ZPj3W>V$YR}PiS|<&NsM8{WJtBI'
        'N(Ke-8T3OIg9so_QJ6$N(T0ILZ&+pPxZI>#vx-RjEZ5qVh(Mx3h7eBtP{j}tuC?nvz_B7g@KACI6p$pMO6l-{oFgCYT)92&s|#)lwZX9-XAQGVd+0i&q(5J0'
        '!yqpLnaTNmnMQ$nrJ~itkYbJ?RWb~!cw7(1^14d>m9JN=F?;$&En#dfz5INs%iDSK?t;oN!Qm0Bp0U<B3IYLifK)k(Qlex1@nW3=^Dqq_T&60tKGtn?Z>znP'
        'i-k_OfmW9$>9*>1UVr~R{qKL=?V+g'
    ),
    'solutions/I012/012_medium_5.json': (
        'c-rk<OK<G972XHPe-LKv`11W|wn0~26lr#GAW#xzD;-Nyjm9^(K^AQ{4f;TVZi}L67VV-y(RESu&-5nw8Kq|I8EPK#NTfz%$Hu+zNR$pg9v&W2n(s3|fA^gr'
        'n9M6xE#{LS1d~*&c@|A|m={$zD~mgwhsCVQZq;;hvAnj3KGkuR-Dz_<rSeijNXe=wDi(QSPUnm1bam!h%^JtXkgk-mZ_a*Pp9zA`SHDbQR^JOQ*2k(WvpZAo'
        '`qKIbU2Hyc>oc?qpk0FO62u=qf3m44(KA(6i&8hM!q$Dlwr&?dy9C)KNUW<`efZ*HZ;Rn0E#?QSmUeB_I>69A=+I=_BD5_c*l?n4-iCzbac#zrw7J<dVjtKg'
        'm^A9P4hT8E(Fh#$qg{gS5@MGSdR(i?W3hd#lN)tg2NZT_H9qLoMni2(#KuJNajiy=wVE9CIJ4`vhcU579qrQBwn=Q8#G(;CwtX8DWyiIeKGN!@lN)W5jq0oe'
        'W_K9}9Wt3X7%_Iu)UKJ?HS?Xmu79m6p3GyNt1>IXc`;p7S&`58Wp{htAVOXWz$ujXKbE&<YChNbwJyWBm{;}1l3iM}LNU{&s)}_nr0{ZWr~YA<=jZe6I=|I<'
        'HE%lP^UX)Q%EtV&EV?a{8t~+YKl;g}Su)q<T^8%zTVAWIYNYk$*)m%if@E{{i;H6bL0^EdCqU@j0O9?BKKSq>FJ0Cd59y8v4vB|$@38%N=w3Vsbp^zH0m7aD'
        '@$Nl_hwL%o%R$5s9_b5@C;z}6SsHZ!Bs&9w-6N<AAjmo+LfsLOLHi8*>ND)A&&aSr)ZIfp5;Yz+h}gi0KxahU7b4=zN5U5(>dQyc7b4^*uu+e6O*#PTKH($i'
        '3z4s(hS0D+>K;Z25A37vh{&)$>K@oVGB)inr{V5_&ALzfbjV2!^;lc84uC{wK*Cp_9mv<PGa}jDMZ9O9?RjUE7UiwldTq0O2Ycc0c~3plLM2;Od~CyQ4uPgm'
        'wib_D>wl|(pIjWU-i)cO_4@W9-Ky;f`^{ULM@_WM)i`hS#a1Ca!g{OYoB4BVX~B=M-b}S^M_VqmZ0~#1SypYY^olaO&hp*Fn&^3z<;!s2ogD19r(0PfS(FEE'
        'S`VMy@wXo2b=V)ZB3Q#FZLsNK*xT!4cig-aZs;HP_Cv@pz)>4;+ydNtpwN@x-d?)6<0k$B1s%qX*|-A}^~@*aaDa<b#CP9>!oZMmvL~@;`JK+IqI}bq-fP0b'
        '-kS8??w36~Q_}7{xwVSep3wGM5IYudM+;l4nm!=5mMXna?79MVG_mzy)&~Wm?kKoB3h9gj17{Q%xuak^CSXSs#2p2pkD{;-KRG6&ZH7MTIrJfNA9mP%*a>I%'
        'Lg^mx(0$lZ=TIAF*mXsLu{#QPU+fvVolyw)!4KRAKX*sr9v2i1nSyZ76y#y-^K-~R2n{jule3ukyQ09miy-QrK02e2&L{|UMzLq@&>01BMnRb~3i^0lIHV6U'
        ';tIyYm~lse+}BaqJzB8`6z=(hxIZ`$_xwTJ<AMnHk?ZaY>h25Xj)J*A;xqOribE-A&+C;tHO-QT{A1;%)jOJ+xm=YCZPhr@Wmzm=+<a_9ov7(F+;DZT%VIH`'
        'hjDSI%e_|SaWPwdtF@MZ1j(CR-DdGTP<ayEXqCKHZ|3g@X;#jwK;5Zqy1eZEORwcs_4iy^e*LQcW-F*Ind=RZU=1W#e#=xF$+JoaSzhV-?B+YJ_m}6&Tb*R8'
        '((fgDR#d?<@dlBasyx;!Jh7Uo*i=^6@LFfrH<eC;4Tt%mWt%L&ra{;A(nHknrg(;25{x#)<rWS!CHRul77{d<mo^7l!t)?OAK)U$(MZs6SQ7MToMSvJ+fST;'
        '1C5^q2ih0khYd>-7bl=V(-A1pzGx%9D9}T2G@K~VBQlPmFFq~vMDRt!0)pN+&~2S2292T~d0IYY4m1+uaiH-N;Xsq|DA1mGnXpH;hJ$kZ{ZXLd*-@aq5srtZ'
        'K(p~E(7p)A&zAws_s2Co1p^wwbE81RL7x^;kJU9C^!cn02O5&+M}nrU?AzAEV~E7fJKBywXWPv?a0}<TS%#0W-Hg|*CE3<&zcrDI&J1YYN(SGmn{+mR{1Na&'
        'f$mEY<>NA2VP8fr7?)`YdNM?}6YR+;(7ie5WZXc(eQ{IYfg(;rIrly=r9XeS1UMq&;_e&Y{;BffB>u+WX=+&fQ~XaOsUTq7IO!{?AaGpVedC0j^Ssk01$m;{'
        'G6sjt-`{g7h&$ib2Pd7rNI}*no{JP@51sQx3UYAhcOG?U2pO0MHaK(_lOT67$%_)i0mZp0L4g0U|Gia$KzODaP~xs8A@2Eux-UP7`|^XjFF(i#YX^5<V0sqJ'
        'c<9bach@R-5Tp?I2ZcSF7UHgH!DpapA!ngR!)Kv~^`Oj?&qZ0|A&ar+qVFL?JcnU-i4Yng5rQFBgq`(0?)rJ=K1SH%PYN#*q4Sam!DA#sjDSnY5hE?qAV%A_'
        'N08(a+sYtu&f6m(U)v*$Cd5I*((=U#gh6lwVUVu?8c!JHiBQSTOgP1d6_!EtOoc(C1(3hJ5rnT44bMzl)@N@7K4emSGJ7M8M_C?xa|AG+Fvyz%j}NQn65|Pj'
        '@XOu^&qWwSeCdL`DLT3@LSFVpcpMNNR_hAA?Tz4Tw+1Lqq6|VW%AkI|hMux8=y>JMmPiO4AyC=Mmf+|k>Q!?jItzDNbwQ$4JVm>kmu=>8_iY_O+eQxUhtiKU'
        's4rz0jmu!|tN8H#H`t{=VtET;SdI(3Z;(JVF0UL7uone7YllBoVGtM>ci(Y|@VEmL^xgYIcn|R7cD-`;I40vt_RdGr#7>e5vHw(f8jU2u<8E)$TN@;Y)HIE!'
        'v2hm=xGOru5M+Ni0@>f4V77<v3*4Eu(48p<+?lo>BnMyw$pLbw*}F$4dAvtPQ0cf+Ufs!%XR>JwJBL5~4&@M3{}KLnypLTUJn;1K5PMHxcd9=cfoIFlLi2>('
        'ld*J0LD7)O7>_5JJddqwz!2*fbo%uRCTAg5bQkFPAjrGZu?ad0n!bl^I6O!u-4i;My{YL#ijCX_ddPi?Bji5uBM+NS?T#7lzJg)yYX|C{f|z>>qVD;Fxj%(*'
        '_x!=!H9Fi~qtg`y#m*@92yBGAz=ppFY|dI>b3e;0{l9YBUcc}4`5u2y;u{_Rba^3!;2~vB5?vZ7Nw{jO>4Gc?7qi)lss1pGH=3TX)Nye;TU1L!l*&s9A$`c<'
        'n+~e|x$dM_wN>M?B#UchPf%N!>be;hyUu+TWyS+<);$*A6z11Ou*kEYEp(t&IW_*Q9?CB^-S(>PHe)=mi`2@z=@etj?yX?`!g$qV7eTr(VD)D+)54wZS#^zR'
        '&UH~{)y-|)wtM)x4x0DoRWaMNG)T3YXXe9uGZO{|qblQ@;I+9k$Zlt4acAN#_~65j3<v}AK9=$#xSkd!aDrlHESWy8-URVfWw$GSkf|_Fv+IQ!6JcFbIL&Ue'
        'Dx901$d{BG%)ly7P4raFOfWo@h4G>+O&de=fBAwOTml3o1QGxMIU<Y!vaVxZmCAT3+;mS^F6>Cla?|nQ{6-<lmYqy-swELANRcFxi6p{0C6OXBftnLj60wv='
        'G>s``I*K`D3M&Ybh#|$%1N~`I>CY^)P=JI$h$MxSCxWY#5{R@Q#<>xcNfep5;~XO;VvK~48fw7^Hnk-h3%)ixFQ%sZEz3YFz-2-OLJ8G8))E>6RDmcF5r%*w'
        'l?VWF%2SvoN+XOpLB!k*OuGnOTQ2oore9l@k&Y59D2*UD&QK{yC14c71X2~_2m!_fOgSKmr)gx|!I9DwKoQFnGs|*ZBzj|aqpJJnU%&kBZ(slK-(P?GmtS06'
        'efQr#eD~FFzy19`-~RPiS66TU^T)Se{_fi^fBns${&98nV*nApy87ntU%mbFZ&tTmT>%=dym2{u<I@xF$Z9&=G~9&W{2n2sNx~#F5h_SbXbOY`kwz3sNkv>o'
        'ZcG$n3>iF7M?}+<35Aj*k}Lv=m^Af?6P2i0)rbZvv1zSJVh{<)64PZVhFHZ4V;D0PQ2-LfpfHgQWyBH?1H>tc(pVDX7`TasMZO%Ds|;&b5u2Fh2D=t9NVSQ2'
        'gi{&m1R}x>cGCwq(F6z{DXxG9io{fFfjQ(HNwf*&_Hkcda8v3P0q<e?HpxwdE;CB@^JO*+i!xNXn!c&BIMko%cyT|I*b_&c48wXnE@xqNU1$6{*6Y^TJ^iYY'
        'FjkjdemXbyHj%u!pmt2Sf1+w;tYwaZKnMas{UfkRD-YM26j(%Acpovf&E^cZg1xTwR?TK6--ZTUmS*dkmudaocg(;410z*LtN'
    ),
    'solutions/I013/013_medium_6.json': (
        'c-rk<OK;@H5xyJne<0>8YuWE+d^K{)A#i-N7DSV5N_0l#gyd*fF?>jJiIE2a<QfEVd`J!ff}DdOe<o}1&q#AdnrU)osA+an90^)zq2XhyzpAdPZZ^Maefi-B'
        'o;Ry%Q7^0654>3_MU_Q!8RkVDF3RFY=3%j@vuiP*ovrRIqAz4zXE##ajuAQsoMA@R*P>#XC+d8@oX^*1F2$mCtR%@=s0P&8&zm!z_vQMRx|lWJ_0KlPqAar;'
        ')$r!l<{v!Ue&*U|fVBhY>jzXjK=A(a>up1cT!^w>ma^Rx(!LkyO%Yu>&<~j26xuYk{_xe=UX8&68nc61wwl(Bfpmn}K;@R2y4|2|45XVE>G&`{PG|gp&TSLx'
        'eGYYqNQa1Zh{Qi$X`pKWbqgci!brC;)&UZDoYv?e-^K@x+)`Ax2i8#$e7x3>98{DYvMSb%Psnjv!-uqP#b>KI-2|Am6x9wWFwnXuOb#ll1EfbrHF-d5Ok1YZ'
        'ThMi5x;?lKF)+}Y=!PV^ZdA7i(@o5EfWb~*H^0^m&#GAFqRfi0D(1^NEAnbzcGm|EMEr9e_*y(HL{-WBQkG#{RCQxN!p^m^pjgOK)Wzm92++B1;;PCn^J|&c'
        'Ra^5fw;%OZS_94M(shwE$YwwM(NAXWE0rv7vRLkZ<&DVdmVd9#mf1=WMBB4pogD)RxB|rX0s_nw5Zn*wlTSZ01O)a1BBpqdD+3`nc(A#Bz?k+S=Jo*w9*vAW'
        'nz{nC-$0O>0%GF=0)Z(YZtg;GOcx4V83?<<0|sPiXyDW4fPgDN)R9jE=nB#Pv<RRvB4qB>$Rx~sV?=n|UNd*20l6BDI@km13eo;Z1Hc#&J2^yrTtwz>6u1K9'
        'Xi5YJ<ZEowXT~Ee1g;P{8e$<F*+j<q8X{MSTzL^5*F@%ki1~<S;zYn45j96dOy<_cV=Nqyu8F}I3$QVw0kdm5YUl^9O!Tl{?^zs5i}G4@)@N4hpJx`I_p~!F'
        'MAB*Ea~*EmQ9855&S7Uj(Y*5Y*#Yrw0d13aCW75VdW86PhqN1GJxAmS+3jw{J&LrCsIggS57N#v&N0F}z0{*d`$$_-c)f2qv#k4;^NKRN%<|oENMu!K`O4LI'
        '2PJ)pw3D)uWqJRlPS|ZiXEzya0=#kgqn1cEuyG%3au_zB7B=dGjSs`_&NJ+B6L+|K%#H9t+}-twV}Uax;Qm1O#_%xkfflDmz`;O^<HMc;{l@@4)Wr!NGc@;P'
        '$Sl8+d0mvZeR;BZzrVL7d9(Y*WGA<G-?ZQ5@%D+=XAejSb|fG}37x@u2#C%i#}E{q$G0IUAht$<d}|a4*rP!9D2O!*yo&-FiXiqVNbn#E{qXfM>1Z3baA4dr'
        'YtsOGX9dI>1+;foXzwP_K8fv#I#U$LK8YcFzrenI;6iH@)ZRNOA2V>#z`z9#hMC<SBKBd2?ZeJEa_wgy$lhBKK8eWX_K^!uVaUbI9z|e3@b7jiFco2+OPPI)'
        'Fg9iu!_FQXjE7tYGj{t9+LM8h{X`erkJ=6b*AxYIFk`n*=-7TLM(m#_2_56P!4w6D)&o7K5284fKK3k1+=zLW+~*E0r>s{t8g^`5E~VDuOqOM_TJHE<hdLAU'
        'dAMbUUY5mjQH61FBg?%~s<>FJUZ`x!47}tv7uQ)_c_L4|D=CsU;<ozOOS7`7J#izl`Rca2_bsctnpZ4Ye)+0-sp2(~)cp#Gw*lg<UT`!*@~oC#me;a5yM4X#'
        '@#<W8Et5>t@}op9irQNxO)nC2k;ih4Cl(74tHzoZ-pK6os+Nhj<;mV_w$0ERs%^6<c!+-7s?Z?xoKelkc8Ru(1bswXh_HV7^oX_tXdJEpk*7hlHRnr>%(OM{'
        'vS&-RC5|{8PlamhirH$;nBcA~ghr*>x}ua!NVRpwBORG*YfdI}$F+5a2%Q+m1q?{lY*awbsJ6gWp${FGA8pRva!0iVCr7n)hA22O@~=Cttt)!l$W+?_<X>l8'
        'Tl_@0wgV73BiqvH$hIR>TL&a;K5C>5m|X{>0vbTI1>-)$!T}R(F!Z7EgxR)j-|ftXf<EpoK7#m3`vmk7ec2Jxd*OBbr*n7=YqgKA+nMTvuA)bXZ)Zu~$Fc29'
        'F7(;SAkJ;?(Iaqf`zUhG$&~a_NVfn_%U*>;adYP+Q1&P!P{^H=K>4G1N_XV3_Z04qF5DBD2uy77p{!d(TpRpxQVRB`b(G%7ggv+?E<hMs?m?kz-1t!n5GZm!'
        'W(JSq;Eavw;4gIe7dreweh!>~A?SeHi^d=tL3@4<uxHdmdu9xno>5Pp38Nm^_c65h_dV=jU{A`2_JIrRslCvi-UsYS`3~5@#<6eD4yN`fs6Ahs@-Z{e(9!^C'
        'U;E{voaQu0`Q(L^zY+0VNcq%$P@pfQe3SVHw4Z+<dtyJfC-$QWCJ*F9%kiLn{y_G%0S=x$rl<=7&!oJ7*}E3EADTEFoCsga3#KVA07sP<P=1ae<2~gC-0$7T'
        '8$x`}PGlqR19XvKvibt%h`RPv>I<Ba!~K`~0>`{HI&Q(kqtq9mF?)=kT17~3V)YL0>I=Zh)fc$h?HrD4BI2sLz#Nb(uO3offS*Qr0dh6{aJG{-aaHgz_D<ex'
        'y7B^aa^(f!iEQN!r>ie;#+`@bQq{?+l@~bM%6mHMJQ=rO?s2LM*i)`97{KM{kI3a8ue!iLjp_pEu)4rxd+p8+)<;m>JDhoTeC-0@#svMKhptbJYYT91twLK~'
        'XBdIUlty&iyE9t1bs@%ks6Wx#0`x>{3(&Ou<)OS(Kqls;4kZFZ|7jA&Q7|omd8obJ6Wx!SLs*wYU^4MW<flW?e;mfR`wi5Odla`GdMI$73k`jIsL3gx*yKaY'
        'ei$Cp$6u-oUaAZ3?zi7a`T1<N&tEp%KWN_Pve~}>QX0?`xL^W;@hGJMz@DS*+m{9yQ+t6m3TnUW_ny)K{{;SOz$n3wCJ27=TnZHIY0ij`@s~EpNw9;leSre8'
        'X9r{Z(g0Hw%zl2&9;UxfP+j0)5`>;falvV9`HzC<TN!{Ss0^^Lp4mg|H=cfw$0%-mFay~S^vr&#g4-_=a5^}ZzSJj7Q=f3>Xe;}#jkeeBdu_hQ-m~~h#y?%%'
        '2>ea;&n%Ipf|7)5T~!xkNw{1r?&zcU)5C2|L|DqWxLz#ll_ZSNIp7R$3LLgw)L3-WO|Kfc%4kUzH?<L7BVsNaMb383`zp$m4Q@Am7GD+W*O|A>v!5-cCq+3|'
        '7On5EpKUwtRnu`wc-~wRYw@aElq|i!yv-`-y3fwMbg96~w+p4>P6w?!N2zmJlv#as-RO1)Up8*@QB@a<t)^ZoMU|-!A1#z4D2$?vue>+vn_hOkD2p5AdEO_V'
        'ex^Vukaymc7vAN(P_E+@3nfYQa((N?bCF%IsTQiiJk2hbDk{RJrEs2IXLVSquE<y91w{RISIy*HER;LkUkl@9St=bv^?$Xh>!15T^_tIvAm9iv&hOR_n>MPt'
        '6v|TJwtK>Isry=%tDX<5D**{@48c=~0gXfoD2fqCxbWjh0>NNF5*qm+fe<EX$|O&vPhmm{M}h%AiE)G?a?d20)$*+-7H~ho04O1Vu!J*_5)7c^SQ$40K@vrT'
        '1dJglc#I(DfdrCMjCdL)5^=T>TNQKF{hDN73ZDfD;R+U!ES3RK0*LUVghxmP1{4YR0ZLg4(nLsz5W^6wZ~HREcni3cH<^5+Nro~?5GN!8%uk_6aT@rP0FVG8'
        'ViZB2QVvq)W5LoiiV0y*Na6z?2PvYO<hV%WR_?Ye>AQdZ^8Mew{olX8{r)e%xVU)#-#@(n=C|Mf{-5vu`m2kJcmMh0yRU!u{nx+#?oa=?xcIRTAiB8t?(g5c'
        '`}1$sU%R;QNw~Jg`Qp~4CG3$k%%XX?b-(HkAs|UY13;<Iag0f-eAbU7Bp?U~kFh!*V*x3J3J;JGmL#QIz$A$R<$4L9wF|svA`y$a<qaf2N?Vb{e#8MyRF|a)'
        'AQ20MKukqMd_NHsa2!w&L^SbZA2I@?G!C#b4A^?ZGGE2zI>+iw#L8!x!Y+C2r!t}tqBMwP0w87zyXpg!NbGYK2_}5$3mg+EIbwjRAc9+0?vMNChO1JpsZ96N'
        'g;}mVbd^!EpRclESd^j2#r(F;;!wVo@$zmg(T9#E8HP<fuEt?;*`)l&*Bfp0o_^Iz80%Zlzo?YFttW49XbcnXAFA3JYn7vv`}qOEDn}8(3HR?G5@sp~7Eu=7'
        'xlALpJ;<$bZ<@Upi-k(Kp+c9X*{11LUjOg|_49vlpw^)'
    ),
    'solutions/I014/014_small_1.json': (
        'c-rk-O^@S98NRQy|G~;Rldeyf&0Y~F4hXnSMpn71oUX;OjqP+#Gui`iVYPse_PRnWdw>HH;*1b~hWYpzRM|;vC+SQayL-|wqZ!2?<+q-C->2TH_Zj=ur=K{^'
        'q$qj0Dkk4^CXwQW4r3K0X&GdBdZUsc%}TxG@nl-HO~cQXDD{mp%^@Q*1U*LUTVc9Nq`91|;<&!D;92L~7*ZuS_RZDj_KM@Ys(;K)ZJ!0x?K#hLePjCFHno4?'
        'v^n-$$B?y75ZxTVXv|5K@w{B+s%wz6ji9y>&_40D7VCpArU&7}_rUksy}9iU+Bh&e9Y1V)1h!p*+AhKLv;m;^3;@B7S2{hkPDqatAl$an_Bw8lfRNo0*q_?`'
        'q!23MxlV&3jaQ{klj0D=I@~2>=As7kB;!S)l7-3xkrrjug3j6v(oE&NOt<$Lnzh+l6nc>?RZ<q+;k{}O+r4zSUfo)z(gK_O;D<k%bng@@ztKYNKXS`;*$G;8'
        'HP@9P+Fbl%dI}zR7|-{A{L`Lz;5c~DSpI=v96-1~Ab1cEIfw`1zJSPBfbcjDqGRE4$HC+FXEf}=XxJMN>kkO^0R;L2^7;e9XU_QpD?*g!OTLq?cUSq&@c|og'
        '%H_`E&)ZPCoa|--)SSGSp7cEIh6A5q02~3(ir0%nD`s9ETTIeiFLbi+e5s03CzWIO3DjPN{heE@eDl!GOx^}+zq2iyY!KKf{M*6?$6(|8VMBT^Zg?hew-<1D'
        'CUAuB2M*2yPJ01I=K>#{Dem#ipc7Min9bJRG5*`S<zP?hW`7^HH!pWfh`kxTJF5>`*hvUGS>-en?r;?TU=%yt?4;XMO?ZP*VDMfP?b8>hu)m=RI+G@l?4crk'
        'BgFPh(7x^kgHa$d90ePWV)(SfbTA6c-izWssvSsJrc%~&!?PCu>a1r=>oQ-dR*w^v=V_G+pSPh-cpL{!ExO3lRaTgi^G4+dtrWu4rFP4<)m9vNm+++)g~Jo+'
        'Tq`bb`Caju6Y0Dt9e%@gTs2$o=&DwB6Q`5KmEE>E){<#&fH+$qPPNUlMiN~rM<=DSSDOvoXVtZQsifwmdS(`nv~;Qo=7c=viBL5j!80yQXSRo1r5D$wl1@{Y'
        'Z${S4=51|nHw^b_7oE!9W3yv*J%YGhxbK$r9=z<bzJHYn#{x7~*@_;v3L2}fA4~Y?UnY`E6B_8l0=l@u9y~%}k1wsTCr_)e@49?vi^h5v=3R>Wmr>ZCTOqU2'
        '3uJG+%KnHT0mm<p{YNQ~cjz}lflMDqkswdh;TZnEC=z72B7ui15@fg{frl5XXt*MQhbt23A{7ZVT#>-T6^RjKrxAEUhKm}#c>;%vUvxMMb~al-iW(nA)PN_6'
        '8jQ`3zpdb-8GQ<>27Xvo<I>(%7^@_G3{m4jMHcd~1!?~Znf3=nAJReYrAY{^|CC34raXECO~ZX!nno9{d#|K0RFXLD`5iPL_FV<^koDdJ{?GZ?u>J9b7<fNy'
        'cWl^?q#x1I<qQZPMTmj!6BS~Pywh?fRZd%}F7Ta}4ply!gf#q(lo4KwffuS{eTX+}{#Qk);Y1rQyTB1%M*+hnC_J1cWH<_X2|^h1KMG+Vg|IV(Ftq<&&mq4b'
        '^!WjQPsFtnKdTyIZ!@{f4j?y3WKa*)L_o`6m1VU=v0-i_y#=`v=`vfDm7VSfZ|(S4cWz^JWvv>INiD1f=U5A|vZI*p`}Qg{yOsQI8!&O5nxCn&O7zcH%27Oz'
        'jXTTD{b>`mD;qUqJh8WUZQjJh*lGvM+3q^(fK8ofWx%SJnHk|;bn3{M;VjJls=Qv>v8~}N%b90InP$yMoy`Y>&oaXTgOTUr+PO7PI(lipA2hUcOnq)Z7?5i!'
        'C8@KBQ^Ol){b`{t?;H_xy<C4|XoeK&h1sRa!1ffxda28xFp)^A>KVJBPT3O`^UQEzb1x99JU3$u%)e@v1!e$12t5MKFJl;Z{(8Z%ofKuxjjMttK0&@}GfgKZ'
        '@<DOU5p}I602hELh7k!VCy`{-#mWsiVLld^GhZ^nkcW_Tg$xyR0apkkh$HL+Cc}+PF)7u{mRaZlNgzZ%g_KE;@rV+Llt+wrL+Hyeq|`U)5%&Z}p64s5JeOcE'
        '3Z=px+nO!X*u=jLSaD!bQ45JGCX^420m?xry%0k{5tkk?_*euZX~AMf5HU{!6%j(WmUDHZ)osf%QlZ2ir6FV>LOddo4_peNgp>;$BH+3nj2IxCMNudyWr!;Z'
        'peOtYyDiHim8!AZsNZk?@vC=#`R+ge{O;|aemS4N`}ZH-ef!(DzyJH|KmU3@fBmnoUw`?#w_pC|%{PCW&wm6U!t?o?zkd7rk6+b~&F6pywKrzj-I$&jj?Btd'
        'anR7OSR;f~O4o<33p^qSjSN>os1Sv|Pd!1*bwN0CU1ab;6%s`w*W*aa(04;1y-D}~5hh&ntn9FX`q+$?O94U;y3&L!!Vq)8F^0nBAq7Bk*UT2*g?{KtAOK<%'
        'g^}=yaSUwOuu7_lS!dXG7s7Cs8SKgvAX1@=5RUv%Nr(tD*i8(uR0Mb|<ctFaI1yAS4>L16k&hZGAD{TP!F8@`F>SLAog{{#RZ7vnsM2AO<^fN5d{=4_sFzBt'
        ')+<SS;jq~-u=BB6h55p!e9Lt^ns%hGItin0I{UmZ_8KNP4Xk5=!wXe6Wz|WF`UtzeNm77$ka_-gxiVQW4Rx^QjJ4Wb<7(jBewRGUOv()mJRRw6-&JP+^b_;<'
        'zsVu6Hv'
    ),
    'solutions/I015/015_small_2.json': (
        'c-rk;&5z?q6~C{v|AUotCS9MdGJ8dwI3VCQ8Cm73a=I4BHnx+VX0!+3!fF8_aYcw_4{$(2oDt%mVLtv0%62EVlXN<6JKepr-I|%WzFz(6y;rZEe^co<pMK&v'
        'le`ecDxZAMnS@&8CWy2jCxxG8$y&#Lk``tuqRF)Cn*^V0S(vr9-64lF4>MY~1j#B^wl-cxQC+hTX{T)E=t5ZWw)SON<2Y~X58G(Uv0%C_i!3v1JMFe>`2(lT'
        'GjBaZ+A1Kld4AQ1Q#ut{vC4E;AZ`l*?E-5{BwLB~!xz(o@ZlZsJCI3xg7(zNJsrPys}kC(LhLmB=q~kp9igoPZqH5d=?g%pEv2mn+}0LxPg?=LV+GwA-1ZD@'
        'AcXgDp|++m>*%3f@OD>Fe$?V8xzw@9OycKBv?@#z=ZCgPXYWxk<E+v8Bo%qC<Au(AndC*;gYa3qLz3!D6v?)oxwBTQ9c>ozQpZK!UEZ7Ku{}#?vsO*ZM3ulM'
        'KltHKCf$}?XKN$%{*WtSijLb=wV9~|(Wdf?=_z>NVLade@lSi=f#cvoW9f&Eg9rD=1AE|surDAo79c#1g6LRyMsgsxzeArD59^Ny^}qu`UqHM+Abd^*dHo%z'
        '51#%z41%!`k&$9FJg<t{fDRntVUjJy&iT5VSKj)3KwgvxwIk|f8&(&3*BH1dyqexJz8jIc?oLk_501<aP8i?a@m=>ut?`GlrK~uXNF<qAn0VigO6P@%D;w>H'
        'k9G#O+qB9ygLcCB*5><@Z9TKJAv?vFx3Ix6*zk7PkUlQ%qw2;-aI;%+?*^GufxEqcqk96!<eUmW;P@uCZ_PH(zCPyu<tz8Wne=);1>f72)%Kh2)pRRfP4AGv'
        '_axw+5_T+q9}tiXM?r_9V0$89PZ4OiE)W~63p^YJc88;2ccN$)U!4*NnjM4gxnuT0k>Q?3hkF_s?rD8dAUGHW9=>rg9gbpn5F=<X3WD!Mahty%I6&4SGHT=O'
        'txZs$LM6*pWGmg8aiX&<sg9<XZKx9wMSepIEwW^l=DtkUIy)#Omq}VB<6EBAQP;6p8ksvHR?ejs>PlSapE;q)^1=~oVWO(rO|D+`D${clFD}Z2+$km5{uYR{'
        '1>#gmb15V?g?3C_=(4s+%|EN^vZYo=6#9id%#*^YcDWOXNW@atc%(>$w3C%HTxqkoEVObOj%>5CCZud>wlaUajYjMe++cQ;V?%(?z7-VPEiaVlBjwm0jUqWW'
        '$HqqD*v8^)9*<)~XXV(A;X&u*AlZ2-t<gBP{tBYc9NQg;=u_j^@VAd+!@W7KW8=LO#`A$3Uw1~>-8}qpNw(3+s)ylx+$YSj9nm%%ozwIlgd0R;bZ*dl5*!=-'
        'NH{h$nB6)+)1l$yNpFsA9|aiBvBBXS8yL>9!QmVmczlk{9quOJ9E33W&eC+lDa!*K8yU{A(cv5$dFI%jG{*){;n)zQGklz6bB|wS<8TI^S+=v103R*QM$SvK'
        'jdgXbKPy3>81FY4&vqCOf+G=a{Q<GV7Q+v4nT<TcWwuAVTzBrfZ1-UPzFS1w&T@B(p!apQJ$bz)c)iKGt`F_t0S`d7;rrZZd)hawys=p;{vfas7#sI#5oGWc'
        'LNq$Pd0ImF1h3+CfIr{G`zY?>J&{{*a5xHgID5nHeX;0_B%gN<E*KAI=+Glv*@VN1+~K4)9!{+vAo;*>k`E3i`M@*D_oPWawEu0^LwY}`^8@;x$V)AMR&^v~'
        '6F_Yiky#|lua{~qV3fZ~)0*kncy2>0`k9u=GF=swoX*$O+vX{?xi!&6Dby-V8CjBxPAMSL<szp0s=Wwo!joNZ?IkZ0`!RJ^vHAH*J6dFs)n>72pEgFjD2--?'
        '$7PeK#aokDS#4W6+r*`|*VGAD7OZ}q+6C?zr#6gT&cdc>#pSYG+YNkOy3C8bNYZAd&gNVGFH-9S7Nf}IrE_IRI%ZjZ>EC*tV_)+v2n+JYlj6i#M2U49=jQhT'
        'nBv-zkub}fUkqTE6q<!i^ps!D<VR*{3O~1oh^x0s?1DPnPIM$v>k6ATU#_yuuF<!Dt3(aV06>6n>Xkp(WA>lz9C?umt0})RkDsmDer958cR#-rh`OaBJOl|B'
        '8oLNdDJXVH=!Pzrp#)(F6w?ey&VdXd33<pu5g;DgL5LIShN0TL$xjOXx+NBJpa_J>qmVMinFuL?NONM98$eG50i_;e7zr*h;@s0vbC+Nq21;Yjwqo-nvgU6|'
        '23i2-DasL2R5PhPXa!IK0>uLi0YyS_0I|giLnSoAm=Q$mXrMzv=vH#3*G6BpBqJRt%qa~Z10fP22|eIa2o<D4;s62H<uGJ`2o{Ecq?93{DS%vhq19U>Std$1'
        'avNU%-M@bI;cwsk@893N|I07u^AG?1!-ubb`~LU;eEZj5&*yLd^T)Se{_g#kzj^nkf6V7U0ubT({N3Nbe*5RI>S6Oapnk25S$aLDCWa#`nVraQ+%LaD2&q!8'
        '2VECfZy_`U+yj9|6nY-zlGu7l1ae(u@jx9AO|9z*q*UO!0Z@F>{U4HvP$Dfl-atKUS1XhR0f(-#CJQmdLJEwbbVWb`P{M_rcrNq;R{;qSqbLZaN33FC;|;60'
        '+Lv{FZBHSs&oYZ$bGs#UU^fa5y+A972(#F&4Y1M#a25zAfChp{sx`+9GKM_VxbpFRUv{|6bj>ksQiVxuJ+z7_<`-2o^pngNv52k<BYpi^%hk;}(mpoIVCa|o'
        'u{wjrq73+@ua~Q7Tl%6CFzT+e&vPrU@#LmMsTlw8G1ZM&b&T>n0x>B=6ym^b&MF%Nlfd{lE>jBa9&k18?X*jgrZ(XE7M%&rcIqmwfBK32^M9f1(+>'
    ),
    'solutions/I016/016_small_3.json': (
        'c-rk;O^@S98NRQy|G~;R(_P;#v)2_T4rtlibjvDNmD64l+t^Nen$aGB3#$c$#1$cyJ-`78aYl$g!+iV<%Fc(&Nje?JPN%!cXhw0_<+q;q)8%@m{PxpN9A}Uh'
        'qL}7`A2@?hi#!U(+K-dMPqSpEV?RlYXd=dgVbwPYzS6RYX4-T|6kl+N==@5MOk-uv#?$e5er6=nM%&2Ig)rjH+1KS6$9X&dF&CrqUNBs>MV3V~GwiBs`3DZ`'
        'V{RQoYBdnD8{YExx|XeUDzajl>85mSO9XbqwIvd(f#FL0{NU^1R>j~$irJb$&mPVm8{2vkyuWIY+-D$cD~fHS61Jai=mFgjZ1}?-&eo0Cy3rQ8H63E>Mr_@P'
        'tsC7_H~f%pwouIM;cQgYM#VsjkhE=wZQBvscGR{V!|S@0Kl8B$xzw@9qQuXW@wAANINz3xjVvehq82|$MV{+;q%&V8c~M^H<ig6^B-NQHlGSAhuzkC^I~v6k'
        '9T$01)3^1ZJxZe}RF@`+Dq#(N_@kc;npbk2%_6BcZ@Cpw(FoM)Y!+35XnpeQ;XZg^UwGJ7JP@@7gti0v{EIJJ0)qV*2)D-rkBNu0ci473?p8eYBW7Pfw7r4Q'
        'F%87p<H5(o<F>~`kBNu351{S-BHJ?_w*}<2HxN0dfgtG1LcAvnLD=3z?5HL}?M>7s$q;Of2=|4E^@WHW*G30~5$y}n!;_CKv%)aRCSq-tw*DS;@9`FS<3y-6'
        'QLk-SO^|Fy3)GG4;XTrthS=HKLs}Et&ek5%nva;ZRDexgq2;CPZFBdm*fp0;vS<{=n<1cdUPN)_-p#17-v`!eqMByQo7SRp6)u|@unOwZ{q8<#u!4<u!6x^^'
        '_WFj+TET|9V59qCuNR^2xJfJAheiovedDH&V(<QOvquSU44)@%LXTNawv@*xo|)JEB)i*HB+E6(tt08#=32o<HD6y3Tr80^Ph1Zlkgzt3U3)O?CxUE<Ky5{M'
        'olzjv8O2&wHYODNitsw4z^F3{%(|oS9z<a`ulGsgI^I!l@!mSpX!m$`pG3TO_c3xiqrjkhq`~ee+|G57bgzSibVu>9M>=F3J}~RL*R-{Fjh^azTk9gyJ<@sz'
        'R@zw+%)19`_c}<rS7VAgqoDLb6!)dfmU-Juj3c$o7b}nElfRN3E3&D!MjYrYOR5>+Ya8l7jK_XW8;!DLn&!StW;)v{C6`HBEwZfmVn^M@ViL*R5wUV^v{1L='
        'F8|C4qbx5RF%!|a>b6*esd|;mE>S$XEEigwQj+O!fH*54PPG_P3W=jaJ5gNd@@&22@>z8*n`jk@LccO|=%jF}Lg55rEMlqWc%(>$G=r5R-0Em_Q)uPX4BAq&'
        'x+<+mxRQvukA7@YaO48JJ4rYfUDzEqSvYQ!bf;wD?peNMC!^u$>1a6k#ArD1END2?)8a1e3lKZga3`eU`l3xCIMZ-_6O}KRhQocC2p^YXIwcK9dvY2*E-(1R'
        'SU9{l3x`{?aBD1HYfcaBxW8GS`5w}meqGDWwQ6RU=PoSV!R!5}rB@E6g-*=EfkRoi`&ps&r`!{x;XvO8_ns*YM;?cUqo=j^)1l$`nTFfJDUj}Ktf!zQx|1Wg'
        'I~llzL&M!UG<13n&3hpn8Uo$f+B1iC=FlF8L&M#(j=T^K4fQ~PojJ5KhxUKXp~1a4G!AVBY=c3=*xk8}4Wg&AjSU`k8{5g~p%*}(p=Uv#^|f1rJ~cq>xO7Z='
        'e(1c9t$zXyAJt?1F=%~lHh#GTT3;5z$7S^B>F6_b-o<tZe@2G;GFJOAUSu~Z)nwON%WJl1YjkV%VV5|_`XSH`Wf)Gp&*xA=$L$+7gpWcnz}~kF?)Ny|FHUwb'
        'Xta0guO)JHpve(CHS$A)1-Z|Y{UhM0*?Bq|t@~<x_cc8TUdm=Rdfv>ogNS<qo7sBUM%JD7f!$Zqp?luUwu42(-B~o$okhdlSu}Kd77cbMupoaaG+Oui@kD5}'
        '9s>T%#GRSA6ESgU^MjMy?7r3JTkJiMH(LI*>d02lcQgOb3=-wfRW%-nls`?=`HK58W@_%w&$LV?>9nZiG`?ADyQj3~%0-u@P-8F^$&v(gN&#bCDlyzN?PXwI'
        'RkFL4zvN9~eumC8j(#@PjuzS2ShHAOAJ$I0ES+YA$K@q47jIl*WZAxQR<9g$e+`{*YQX9@sZnslIdjJtbw=jps<@eyx-H=AGGt!mMUvK<I?GS~zDi9H7>pv5'
        'H_olO(}^bK7l2LFIiG*=r2%0;E+Q#ToY6QjVdE@54jdJCjvR|<viM4{Q7Mc@<`qr(<w*WGnnZ=48%M;|${l84Ug!pTEK(B+%WJ-zW|`5^H~*?vEN}rJgn$sw'
        '^IVTWu$V=cL*zv!jG_G6JAO8`!z_x8+x`4TAj(QRK#wxb1!r6_LLn1@tC_1M3na%(GD47xJWL4<g%(~Qw8ycOzzwAfT>_SirGrAhvBh$r2!zO^kh+SyBBTT&'
        '&55yX06i51lzOg<k>C;|&OHq^X9V*wP#SZ0B{omS#`~6JpapO}ML9x>YFBCx8Ua**K=A-WK#@=!KpeUu43*FbW0xRe?gly}gsvoKdKT$hOES`d!kp3ox*$X%'
        'B%ucwg-}5%Bn}W@jKk0cM7UuXNJ?EKGzE}LFT~7}EEA<`xi$Cx{-3}6_}B0M`>*dm{P`DGS0DfL`;XuK=ELv)@$N6by1IJz??1fz=C>cd`Strh{{8Ce#{eRH'
        'b@l#l-@W_OxAWVst^oDt*0@OT`m{uMWaZ-d*ssGcUm%23Dds`O04LH!5a1pNG@{V+D3`>XmqZ}Okii3WKr{^*7f7kVV*yZn(EMKv1EEA(G@^le*k~)11ObOk'
        '8JC3^Vj%^_P?}(-04TvACmw@dz!Z=GxfBJV^oTJGtfOHXS7|vful5kq#H?$uYc4^k1BMU|y+A97h-<JLA7G^k;BFvX0W=UqQmr{Q>0vSl)uFsQ?aK}~nVv7>'
        'FJ}sa*hFYmP@<n##n4YOU&La3S47g+Z?v2)9wYWsqpXE~nUB>YSd7YgU&eZ=jqT~nM!}eOz4$6O^6E&gJCug;w?Czt1*<AikRr@HqZ~j8LCBV~(Sa#}Nf7yq'
        'kST>WpKo*At6?W1O-;S^4Z0|dRzp{1{nJm(-~R!ht>8='
    ),
    'solutions/I017/017_small_4.json': (
        'c-rk;$&TB|8NLrN??C7*%eAwZxejv5A(+g~Z4gCPQO$`&DkRl*$CyKsO9ojmz+8hMlQ|@Z071?{ke7*<$4HTCNkxfbi(;`Q+ug7sF2%pTf2qHgkHuG?e&RTz'
        'yb#4QAN|M~MM~sxFjIb#7XBhjZ&c!^iz1$j*=SsqO@psgSj0C<7e_9cc+5qVA-cL7q{~F=JIQi3TV0uoMeSV6Qiae}=&R4lD~|JO^`mdb<+EVCITu+L-{`70'
        'Maw@l-X43#F=WOG!o~>(>*MEJ*-|Y;RxC4BmrhKH&^+O$cxsAA8}X}yug8sw!Fv?*4%X(HwV7%Xdc0=PGzl`Th)q2SFi*VWR73aq%&Y;Kiek5>j&VZq@wy>W'
        '^T$DTOsi6MoNo9&-MoX|F)dC_Ak;lxx0-h_KWHvfYr5yR@@G}oC=XR4vN-kgbha$wG|8LVqS??PqZ5y~$O!w<LgcwhrYiHpG%w0R98Syv=|W|qNH_OAZ(=s>'
        'JddZzTqQ+bSNGNS(5$7F7^++IRF>FAKmN(jM)f<n%5LIN?LYED#6_(kR#&sQ5=6HbzaAfh2in3z8}UHY6%euo2w4Jzn*n|P#h2&t80l^x*ocSN!9%;-2MuW-'
        ')*TP-fCqxEfZXnY$dCr&-SNO7@p#<>x;cQnMmz|1&WXSlq60YycSZzlA+ptNoRFrQTN!J18taS*+d_1}X<lbU#1<l3PNTz`$OP0dG>p=0E_Q}$)tG*K#BqbX'
        'St{g?sAnduI>`E2JtrH$pO24{2HMV!kOo??)x!pY&fw|-_+fEP<M*s+8_K3xJdKn6xR5F@;-vEKe)nb033eh!F0=JRJHfe$mi_qO#B}NXqsDU^*q{wIJPaGU'
        'wsF%=xM3S^)Pmcyjhl7CjZO^{dJy++?|dw9w-fM_<D1(yIBCzSadM;QpJ{g6)@;kgvBsLz&Hm(dFT3on>)d6T`i1A?dnD|PVXB3It|EAU6kcx>2=y1y-<-HV'
        '3e5VW;P;|1PoE#t2DibAP7GGqUopu0JDK!Gv6BW*LgDsza{rc#`=cPBHwuFLqo6|uJU%ht_j3X28YZ}Zq|yE;_FEn7pVUzQNQ3>uq%(^CwxFOl3X1MUaVXv!'
        '1}isW7Rz<88;xK!;wg!WB3mk>#*xahv>FCIGog;eZ02tl@26S1T;zV3-l(imN*<<*YO1?o?i_iWh<P05j!2|)t%Q6bZu8HaD9-Z25jP^9RmJXR!d0nq@*5}9'
        'r{#3lDJALh8i=z2;#5=8Qb-aP%88Rgl~=bD-_NRR*<8t36zYi{IHrYDwQ?sAGm(U9g(nmX5$ejy8eXV)dR-{#Y{`tZX4{mq;X}$f&LJkqWJ55d6NVvcWkaxs'
        'CT<HG0;xNpmqCXhTgylT(+}R+_z?PW@gcUBvk|y3LZmwZ!G<Lu9)uC07siO-K|{#v4u}ovF?*B<9heenvk^ZBCDI1S9oA`hSOTJZ-(imuL6=5};P-(N+2I1}'
        'ZryPXB%OH-yR1n4jCN*hKpU%4cb9u!QiKe-X55n$X@Py1TR<nS(R=nt5!^zGoSR%Y)!@5keQ=APOy>~m7N-wG=UC_c9wx+Fa9==(qm%fvQ-Sjbi4<a;+2)VL'
        '-$q3L<y0Glj)i4*xA&rM19yn}bBAYGX2<;GrR9&2JG2mLxIgiS`V)V+f1EsWhxWKba-rOz1)>}EPipTe(cQnNBK<wmz+j^O3?}Z+V4_C`^P(9{coc&P(1cM='
        'TM10+P1^WNhAw+M*9j}E!}6EZ5`B5L%_jK5Hsg?C+0=_;FCSt%7riv{l0TA{_Q*?Wi@R(C<P8eQ+HNj#X}h_It!@ktOQup=%w=mw28N|~Pe|49)Xw$t$V)aL'
        '**K)MV`$a7ZpUicgSkAFk>b_~DG2Q`Qf(X{I4|dV@`f(!T=8*<=MuTgj-hfg2Z-L&J#^SQmBt<<#_jK+dzj6Zm<~w+4j14%%bpL8`_vq6ANRvFOk)3Sh>l78'
        ')JUP$d(B!7|JYe>@}aQY{6k^6_el`YpHqVU2~cnWM0x+sWsnWAB^;e$OE~^e=z2WFuJSXyG;kq|Kk1Kxo=jg3_|ibb3t8k0pHaY<u*2TMTLYwjE+ue?P$T^*'
        'fBZ=KKT`hpQvPWF6R%BnZ?t)Xy+`4-3V&V|WShpNr!tvFBK?)B+5@rlmy5-U)?2rq?MnuJrowc-SQeF>y$?m3E-Ed$ansXMur`{E!}4tdrxY?%r6S{f^F9sq'
        '%qzRy_$<6m_0QN@Ch;$p%26VlX^R%?`{S+So|cZ&!jtlrSc%te(Xvc`Ihz^O%4cIIT57QB<w7gD=b)8yv^rBgS1hjQrEYidRT(x<@*-VqHFehC+J3UofuJ#p'
        'EWCDJ=qH_cUVeI8N1pTf7hh@+8suFxC8;x=r8;z+yRUM`#jO+0L_ELyJhxUUil=(UDgCl0e-_W<!q2rcl8PX}46Ix_QZup8;jq5vhs!L}I{Ny5HDd%504Vc3'
        '0sz4JkHNbEPFY7@WI|iY-@3=omS(KQiT1spUkmN?$`GFGl7P4nBZY88IgWUMB=Hy{5=jLk3R%bkeFQmBh>L&-5V;=2A%%#oS(#CxUK(O`SxF#79);AE+!YZe'
        '5GhWyaRcbdAfQy&jFI3WMx1*JD$WSzk**1IcOy1WXWIRSWS|6aJxMu2k}5Y;8VTZ5fI#v9LqL&`96%ho5sakJN@15EqMrsTB7|-vXX++aFAT{@1rl>g1L%SX'
        'iHJlVU=%_LsR(g^0An0RE+E2<q9CNyMM6;kdFVx$8Ir?Ps;%7Zn?7&;_3L+k`{958{^9Lkesy*A?!Vu@`~LTD|M<_>fBntX)$9L!_xhVZy#404Z~pX;tE-;^'
        'i15|bo4<em`p>^xJ$7{ksK2ttWN~ZL68({tEZxlChF^Y%5K<|b2N?sLgoH+bdmvDVLeHZ-B>H+t1Y!(nJWvHh(TH(@qzpV30Le%7ccw-{ibYY22I^t0t&kxI'
        'IAl`0EW!|rP+$y0CISk86by15&(I5)1R+2!ML`sLL>mTfqhXm;?Q)f4%_>42v#!RjcnBgDFr=G_7bpo4aW!`B11uE*+zo^)fC7SqR4I;K=(@;5+fZ(A_ho_W'
        'Os(j`bzeV9bc9wJCH`fV4gECpMIvUmMI8F-r3#mKeTmt1l*!O9+hf%ai)oqk%UCb9F+KgXmM~UDCtu}S-ZqlA1xmyC&0SSJW36(O>oOODGDlJ3>TI$utaD%*'
        '#Qt5#ltSyB+zR)m+PPRPbi(yDx;TnARabfa(@*rj{{uZPrDO'
    ),
    'solutions/I018/018_small_5.json': (
        'c-rk;%Z}r?72OXo{~&nncJVDTvmIoWMKGCNS3{sk%B6`cIg(t}mBuWRY%<6L0kRE(OlFZR0t8tHL4GFv_>53;*`jQf%eLey*PxAVSP$~@+<VWZ=p&WheENy!'
        'jfzs1i(>QxZxk6>#9?BBG%JI7o?V+X$mV4{lgVgYx6Q(@j4I=6W1B-NCL9CGm#4yPk!pK5T_nl!$W+c-`__;trL}L5zO0UT-kar@JsDSh!Fatd^E|$`<F1=l'
        'A2e>Zxw8$4vxC5D`&DC3o4L%(MQ+*#-F^_bJIu9+))to=UynQC!w2BEN1!dt?hf7G0SNB}?VdqwKM&AD9{8?N?CuC>2Or{rXu0lMaXrBPejeb5DAdB~<{!If'
        '2-)8Q3|g+cR@^g$ZhBCCEzOS#Wm1{PSx{ujqKvb&=qi#{`9V5CRA2_~K2GlDvM5YCHF==2qO2NYf8rEZHaEE}v-N2TCIq-2=0ve5;%PcFX<4-0e$#BaL$=De'
        'J~hj91$gwsAN^$1K2w<dI#y=8%Z-f7RzcNA^SCwyL38x$@jigyP=LfhfKWG}&%gL`kO+}O@!-P)1UvDNPCVjJJY*<5Xc#<nC_Dq@iye*!of3~f6dpDV9zGNv'
        'F$^AYI39dTK0|Q$1awkDLpW4~@PmLluIy2k&*a8sw_co#_t@^Rmt<0Jn0o2LYJ+T7j|279c(49#wu?Rbx67<eDzry`w4*<D`gbj&@^aTYBFp1xoNhB+o1%=<'
        'I!D_{b{A%Fv*RLP_1d_qtdqV?<25y_B(i<Tyv7Z8;YRo4#_*K5I}#D6_V=A#1m5mSNA=^db0l-Uy&~MA$u>DR2);?OP7528Rn7lHP0;=*SZ@>v_eOzeZxkCu'
        '+bH?{OpyL4=z}QS-B<h6U_(}PBw05mk7Hs3`^Tn(YKNjg{c8sG=Lr&L!PWt4M)a;+@^D7(BYel?eJzt%uh{NX!SV`F2_a>^FwTf0ljm7|S$OF}9mymK8o6Ma'
        'XN!3esO;M0omL8!&Fh8PTFmqGZ7OH6Dm<BL@5)GhBX5h(yeQ6#(v#ORPU>cN>$bX8wN#7K=|#0T^D0ZWy#?Z}fq3--sxp$srSamlG}X~&nf6(IET0)2%hJ5C'
        '7t*Zs>N592naEU`B_1W`QrW?(5pGO8y(*3N8X0BfSu>}sm6+-$_kBuJONU`#LKy>mm;A!m#F@Fb^cP=Dpm0CuA-|x3*7j#6b{rwTpeGPthWahWpG<rq!^DT4'
        'Rty?SeA$&Re9C<JhvOlq<TF1U4?86uaX21&Qmq3FrFGDO)Sx3~X#dCvoq_n$CR;lhU=Q)5-2)#i-he^Jr>78KjukQ3&>99mNP7W;!{(0x`)H{PJkM}%{6v2A'
        'cpuAdD29%=7%txMe%uH?tt5IZzc<9LN00ZhxbaDGKb@4@UzXziwK33Np`+)Z(7|m<3HH~MQGY%8qZmBkeTVJX(Ed~-{l#F~UkpAN1?rDtoA9hZ;c0(WoAp<<'
        'Y5$rb{Z(z+U)3fbRqeA@wc$RhHUelOF!0xk^e%ZDVSnQ9khi&*h-V{jLw08RHh%<t8=jfIeNw&snLJ$hWcuxi^=*hALExrmCUE;_CUCQ-5V&^%;-{PuhkLq^'
        'JO_b$BmP^v18U5Vqj7^r*SL46JA;dtk0VN*voya$yYz>Kz26^e?1vj4rEzaQp?Y3Cf&7Uheyln_yvj`<N1Z3nQ{_hf)6OWz&fiE3J%K}b7V<p#p2+j?`|`N='
        '01wdO{wVq@{HQ-KIyBRd_ZbGet#%&IoI~FKj#mHaqoeBJ6O@eKAH@JA(?1rtKZ=ff1n}cMg0sFyfVSUI&=vR2n0Lf`q^^wmY2A?URb|*kS#FW&VCkyOK&*qs'
        'e7@8~SDb0?N(8x4*=)WjYdh_?kGT1%!nw}TMP=1SOvkFaBjHsR5>t6G-j3}>Xcv(A?K)xVDzjf>Z;{47TNuyCJh9;{SLeq~)-I~7S>tJSN-oXYoLF0Kvb^;|'
        'aG9{N7cDGU^LlPQ+{(@}GuEA{UGkP!v&y$S_@?5_i=xctji=t~?JY0nmIW50%+-~5V|#k>ta_P?rJeWr7hhTs7UUh3(#)GCndOal_nw!yy!BKf<JsK{U#v?}'
        'JhcmF9aJL)Nj!_ops<-pYYD1){lv1RN#xveVRbH0i#)eJ2KIlw@C6e9knbZ703ZknEErplQIxr~kqVmh1o^@xTAbR%2gQ{{lvRO1Sn$wDN)^N=R3K6Y8?7SD'
        'Ad4ubh6`vE6%5HpMIi{a&`KK#BEh9JW+nTLO7q$=3pvmPLL?}pzUID+D1pduVuKq(p~H|;;rkd#t}x<U7-%>nm`9;DnEPw9MV8p~JC=bR+ZUR0gfun2G6Gry'
        'R9a*_#1K#<H3tw!egq>e4Z_$bh}ho1M1;__<=kAy=Ee<$2{q=FhR_F*b(cf}FbbiDR4N=Iz!-;-4~X=mC{&dCNE!+tSHgzNv8*y}8oSMX!FT`q<%hq0_rHIC'
        '_x>-xxV-%E-#>i#_P6hU|IfF7{nh2=+yDIW?Ki)B|IM%8{plZ<mp=v&;mgZ+fB*LFpMSILc6kYCu#CoJemi6&`Xj4k;3R11SKJ|lRBI++^+!EK5gGw5Kxhz!'
        'LQt-VJ+6pEj3J8$nvfV8F)oqTp<p4<eAK?fI+9w>%N84`z}8!-6$m+G+NLbR5KAR7hKk9M0-z;>oCpR*$TU#4b|?xXC5R0SY}l|!>$+S{u<j7ba@M!l4Y$={'
        'LWU5IL})Zb#JAXO4zM-^a6gp31O`Z=s4*P-&=#pc4V8D-ebwM9H%mc!wE`ZcmZ9~G692rO4TCHXWGa)}GFE|kZPeoKLgHRGs>v{@>ao5E%V{;^S6r{WaWj3<'
        'nlP44CtnrTUc=<3K^2&w`#RO0v6gd`0EAIdy-o*F%;?%9I|pWA9NbZ+GTOevEpe}hoyqy!PPl<Z7f11W=z3oN^b`B<|D{>^i~'
    ),
    'solutions/I019/019_small_6.json': (
        'c-rk-O^@TY8NLU|e-M23diW_)%{Az$ha$~wy$~pp@-USpRg!0Sy2zpJr9s-FK(0a2G>7(3py;_M`e(WyKckd1wj^8Qu|}F1r`W+REQ!*~hwm5pKB8WK{E_3#'
        '@<J4weD)(}7HW~3Aku!E6n>f|S335Sv@mNC&F0m;N$`c1g}Ku9c1Y;LgPggD){Q~3iIr`LH&IkyS&6iBZbj)r*dFZF=j9d0d0qe5MpHfu=DTx|W#-EEyt}ph'
        'L-XdCw~ircoglD1e$j|iIu%*5$#hp>`#A{OCvICJ+DWVrzMS{Mhj+m5_CPzB+b8t&0YG>w=ynToPa6TcYXohrqqg>Ndj!}$eFWX1w?}~6=EnTA5#YOAsM7=N'
        'fNq@-IA8?qR?zJha^OYfPc43yOC5{MBz~Smo5Cb<-WMd@0K^N75F_5rUt^kCD)L;%E1mf=$&1pi04*ASn<c5vM3L;8DOrH_U)z!M+^piYj*GlI>etO-yT?ux'
        'S550gm3U`A{>jf~-IiQuS4Qf?M_vk3bmFPHnwd%vbepSR&QAdZrvk)!0g<72P(PkeKl^+V1r5f7hwBIS;&G?JL#Dz*dhvKe@z96GGgv?Fa6D*$y@m%E8}88X'
        'Asw0z$Acack2l<4c!0qMJ2V7S0fG|&f>QxPcUr7xVh@vSE%s*JYPmB%;kZX$lnAva>UkSh*Nk0nZ3W+p`7O_P^GG-Pyur`!ot^M}7eB;%r!5J6tEj9vwvtFP'
        'voi6aC6&$#6IWI`G=6(!wwJBdCfh!=mwtCvKlJ0BZ|0|l`wlid1{>WD8-b~Dvq8A;t8O&8zUlE`HL<Ns?c(+Nm=~30ZEsKd>ToH0;NOQ)xfdDx(a|emFUwX1'
        '!B7!&JPLO-3UoLSG*ko`kHQ^|0>jZLFuD^(`}D;rG1xdOx~H?!(W-&t4Fty<2#pUJ1kb`*$6Ex0$8gp=MT}1$nB6;MdeZ-uh>Y6CODm4*Ii#e3ifp4>J<fEN'
        'CDp|8ybX0GqR4NEl2w*$(%hHHmCkyl<T6RCHR+DVbkub$)<))zh?R4xg?cHj^G}@6WO?C;D`BGQwwonubyvAcHSy}AT$ehfBzwOF;_QGp)!MNX5}QIhCN6Y&'
        'wOOHlQeDf|S{YI3XLc%13a3gGP9P!?OI_oUA{EkhR`&2xo7H8ZmD3PN+mSU{X~#j8bi-{NTZe(de8Cy#Enn|po{+a-N2n))7wA0LCOl28HyPQ49+Yf)GW|R-'
        '+2lPL*+i$&&tzm1Iy16qBK@$b@br^$5KKfi4F_~?WK+KbLGpBL(^M%MJ|3VmV4J!i_qeAM*q*LK!LD1d69jZ49}lLx_5gG<0OTjpO&<t^rz8-_XcTCIIs}eJ'
        '(Nj?2r?37YIa8L1jIZ7C_^SB<jC_x(nT)TR@rSDUtgB{tQq}CD1@(w~v}gwS*mez<FUWb+%xI!DG(58%5$McbXiru&;|JZL@nkR9|8I9_OjV@bV~56&7ykSa'
        'c4&|vM9~a?7&|m3tC^2kjNTK_8Pv>Of9Rfp!8<I#;F|l`4vka#@5a~O>K;t9LF2wV9VXu};62Jl2RQi#4gM$_OCXvW_i5A5X~2&uoZkwZKZe5Zy(5N9t#J2I'
        'aO25wLwFWjdB(qs=i`aE@q1|CAuj>P(}8F_Q#2UGp*q2MMiGu@6v22#5soLDz|%8|-dS+h4?=5_@w6r#PivCL-;#7D%qaP=CFujXdJl3H9ey;|r}ti+_vm{j'
        'FSY!6bt8e>bZ3`CnMI=fdZ^X{M){jGtvRpltkuxDex_xzPB%p*XaAGfwuMTC?yPiC%C$OEMwYa$Q_6^RIga_Eb}s_Ec+0MLCX<(m{h2$P*!*In9WAoRDzw<P'
        '&l|g4ly<Yi<FZNA;;mJzthTwF-6E_u+1v>?7OZ}i+A$v3r?!n9&dM$~i_3L6wj21m^qOaRk)+K?o$W`(&r<6L7Nf}IrSsB0>6mr-jj?q+=hM$Vw;(LY8)u3W'
        'XB8#ZbDW#ck4<sy$Viy=&3DLlNTFHTMXU15p8UwHP2uO(7I9V7V;9u9Zl)uVT5s64`ErwGc8tFLUoASp0surA<e>b8%=0+f^^q5uu$uB4^Z41O?P?~rruXwp'
        'fv8(5f?^j_3<Xs}(hyKAQNTPc7;q&L2zUYXB+x=?O1KxgE)OLG9?}G3ASv7uDYHVqYKgVz6oC+V6jG)*6CouKX-=$itwa?BlzNO|B)G(gb5BFfU4nTSD2+MW'
        'iOrM9n!hF4Vgbxklq005W>S053ZMc6iU$}1iiF|-;*f<fR6-++89~H84RlBd-AT^$mC-L-l93J+=9C7Ife?w1gdT7ygbGq2ae#mwJPa8if`wrqDP>4#3LuwW'
        'h~1WCnJC@JZC<Io{pYXW|MmO-{_Fd9fBw~S`TjqDeE;3=-u>YpZ~pR|<?_wHzj^c3@85m(+qd8TeYyN8fCw*_Z~yk)n?HSBKek)~>et#>q}NkwVmz{vSd09|'
        '{qh@xkSgVR&~*VPl34fR9tgB`TF;|g5_??|fm|0^JWvNj)6nGtDHV8b02H5fUrx=05^2%#2I^ruTA?HeICPaYS%@JPQeX_FD*_6D5-#M#bD<Zw3P^w$ML{S%'
        'VinW4uZ@x_F6$KA?m}9hWfr^U5`;Q%5yGJtXax~r7Q3|pR+<3L0>K2(KoCi_=9odokcS#qJ|6ew4VRg&DZcHRWfofxtul)FWt9#6B=bcqqU*v)U%%3Fb2F8+'
        'XO1!%`ei&;)38{TIluJvax`sAUvv^iee2?j+{$Y_xw)ZKjNd;~bu(6-qdbohTIDDJ8E&R4n*)=;_%|+73hmBuHSS%vYmufl;rbSx3C*tSDzAV1k^T2Sm17?m'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/constraint_validation.py': _define__shared_constraint_validation,
    '_shared/seeded_driver.py': _define__shared_seeded_driver,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/model_constraints.py': _define_solver_code_model_constraints,
    'solver_code/solver.py': _define_solver_code_solver,
}

from pathlib import Path
LOCAL_TRANSIT_PROJECT='P0123'
LOCAL_TRANSIT_MODULE='observed_feeder_transit'
LOCAL_TRANSIT_SOURCE='eNrFWEuP4zYSvvev0DawkNSmnbY7k220zLklwF4SID3IRRAEWqRsTkuiQlL2eIL891SRkiw/ZjLBHtYH26JYxXp89VVJ9/f3P8lPgs+16qwIrGayMQFreFCouhVWNtugFIILHXBpWmaLnTBB1+CC2hih94IHXNQgsbi/v78rtaqDjTSisIGsW6Vtf5VXorR3/VLN7G74b2Uthv8a1Kj67u6OizLYdLLikWYHUjAjDDFgBvEG0uXqkSgtt/j/OX65C+Ajy8BtXC8DpXtP1k/4v1E2WK5pL7Cmzy9w04jgN1Z14ketlY7C/zZ7VkkeGPC4EvNCaS05yKKLshDgfS0aI1Vjwtgdp5st9fYufnU/ERoYJ690tUogUgUooqvvEw67DmmI4ayEFTyvFRdVmCUbMJamy1m/90EGJZwnA9lgHLYi8i7EmT8OlfiVMKMpl4WNJKeSmFx2dEWksiyXSzpqi7+kLnGqjGXWeQPK/gglD1/kn5cSr/3ZxqrijaZPM/B5gT7729/HXxLgi67lzIpoOIW+EnS3ko3IGUQWYm0orviE5koDoHLJDa2ksdGZwTHhB1HB/nSVPfg1YnaytPlGARBhPX0k77KTLag3I86Q8SMbaSWr8g5+DXUOES5aZfOCYcTskaZvs2en5A2VuC0ZqdmnHNZq5wZ9JhKQD+VycuKD7gQxhWiYlgpsyTw6Wq02jKYYMDgSNUSL/5Dl4snHLD/FzGEWsmIhgRU1XR052Tgxctsw22kB9gobeb0obCQnLSoQTVcLjXH2Ii+jz1so5xatGVdQ8OMlGObLicywqzvtWg5FNrvciB9VlmAY7R6i1Yynoe6aBpCXY0GHWTxbJX2QXKLTj9nMC4woko2FE57iK8VGfhb0fNcqxvr++O/lUyAqKN3p3WeyvKHEh2DB2lY0PBrqpRJN5O/EvW+0AyAYIDqf4tf5kgx297/E2YNf8ekYyA61HZR0FG3TsN8ZZgQucCcEwAVzi8HsDxxlwRMQdygbc3yDkn4VrYDkDvza860zMzwzpFexYJxHcBknkI0RkmF2GQOHHwTMRlYI/PY7hz3SMmMEpF0b2lscn6jHN4G8ZvpN2Fw0hYLYb4E9wqEN5MMW2UArMfl+GSZagGWIpkNP6t6V3GrZmgjo3E5O7SH2SvmUnpLNMe8z9Uf3kto0hLplGj0Os7TzdW8xmNZm1wCGfMZ/JkDNja+iRDRwuBhrAwVcMZ3sOCG9I3tiaZuG3gBIb4vHj2jxC2PyE28ZHS0G8xJJJw0w8juIPQPD/l8Iu6FTPa7lGmFqbYxLUUeAyxEr4MOwx6tJ5XyZre16uMrmyxsw+rATQwt37IUtXYvfOwmQCVQjQGFjhYa0sSrwdnvEBi2IGGj4vKsAhTvB+IEdp9ADixzonI1jaAe8RS2RZLRtAJNHRL+1RwXjtTRGbqCaoG0wgEWPBU7x+lb3LID7LX08kWKBMToH/imRQ9Kv4WeKNDylHso2ucRfpZhvMtlDhGg6ETgA7oxfe389NbsDr9l1wsFfw1X84o6FuCFxIgQ9q4z6/PQA7QkwjuPUohCyivBaq0P8HbgwNDZQ5m2GG3i4U5xN8YdSqC9+D2JnHS/MEHGsOUZw56yHutqbnUme99NTcV7V40UvuQ3Zdnc0sgBIOrWAG8cyAVeAWiyBQu0BngK+jv3QNs5qqr3gyG9KDr0M5hj0y2ieyUH8bsRmkttsXWIQr0O7Lm/OoaYrS1lIMDLYi50sKnC4dFnA+pV7yTuIyjh6D1x4bpUrjxngvZ1PGWpagm5LX4BGVfu+9mDyFaSStbT06YfHxz5XUA9AbNjaF7WC8KtGFkCmX67PyyqylqLmRQGXVnfAh6jMMlfzcQJPH8DIifjUAlUKTh8X31jZEP5Lq+bO2PfOhz7CH2ALHNHH+GflZCAQtXvccR0EIGd2TENMy8kDUQ+pSXT/CZV8lToSP1a7gfcaQfH/jVkQoeZ/oZak6LQGMy/Hz4kTBp72BI96X8ibONKK1RvOgs8vnyFcE8hekIVryaT59qZMRg8Tbmm0n3fxw9W0mpT8qvybvyv7kr+Hphm5NALXkesKj18A7mBXJ85kG3GgQxKgINpjFF9l8+2UTXA5fgGZ9C2b0+ZvSAuvYW/8VeNVS6Ny7hKNnflh8fTuOiYesrNo8e7dDDeUHAJnz5lbckEtdvdJwNN9Noc0n21sGdLBHnlu0N48IOoPTNr8IOR2Z/HEJUrObOyeJ0D55Ba3c1y5yb6fgUjylsG2ls2Ga9XCtWqDdTBfivnz9fPLkLg5LXky5INC8JIhMrS8EuqxfTZT33yQ2JORm6mdLQnvtL/B7cQH1piD0J4aBcYHn+ZusgnpTz6bHL14IE3wM0xyN9rJT101DHXQNEZ97g2P8x9IsK3YEX4+OuZ1RDi86gkvDT2RMEz+aKHkUDzAlEM8/LZ4JPKZ2zV52oCcDKrUBo+U+4F8oAlRF09sG52h8MzB3FCYA7XnoGMvmhx7ew0wI6M0Hc4i7n0AxUiQLWv9n7HLUBdTb3wOR3X+xQTYfvGqgFVbCJjd1TT8ZQhcsdPQXyq1dRMJTs+QaahQaA+oJjjA/kB8YoUdXiD5ByXHiC7Yforxr0Vw7HaT99hwtLHYtbYiGO1d9MEHU13lSN6TigdLflpawIhevI0++TYOV/HwWgzHpSs1Pbq4H/G+oYdOYHWl7Gy2h7t3fwFJ4rie'

def _calendar_case(args):
    import time,types,zlib,base64,json,random
    start=time.monotonic();helper=types.ModuleType(LOCAL_TRANSIT_MODULE)
    exec(compile(zlib.decompress(base64.b64decode(LOCAL_TRANSIT_SOURCE)),LOCAL_TRANSIT_MODULE+'.py','exec'),helper.__dict__)
    raw=embedded_data_json(_template_files('instances/I001')[0])
    if LOCAL_TRANSIT_PROJECT=='P0123':
        n=args.size or 52;core=_load_component('solver_code/solver.py','_original_fixed_route')
        data=helper.build(raw,n,args.seed,args.service_trains,args.feeder_origins)
        d=data['completed_model'];pilot=helper.solve(data,core,max(.01,args.time_limit-(time.monotonic()-start)))
        empties=[core.evaluate(d,pilot['timetable'],sc['passengers'],[]) for sc in d['scenarios']]
        cap=max(max(a['formations']) for a in empties)
        d['max_formation']=max(cap,max([1]+[q['formation'] for sc in pilot['scenario_solutions'] for q in sc['drt']]))
        for u in range(1,d['stations']-1):d['depot_capacity'][u]=d['initial_units'][u]+cap
        del empties,pilot
        sol=helper.solve(data,core,max(.01,args.time_limit-(time.monotonic()-start)));direct=helper.admissible(data,sol['timetable'])
    else:
        n=args.size or 27800
        if n<2 or n%2:raise ValueError('Choose an even number of commuter train services in each direction')
        data={'completed_model':raw['completed_model'],'commuter_calendar_encoding':'independent_train_phase_switches_v1'}
        d=data['completed_model'];rng=random.Random(args.seed)
        for c in d['directions']:c.update(common=n//2,through=n//2)
        d['lengths']=[l*rng.uniform(.9,1.04) for l in d['lengths']]
        pilot=helper.solve(data,max(.01,args.time_limit-(time.monotonic()-start)))
        duration=d['durations'];maxv=[l/(t-20) for l,t in zip(d['lengths'],duration)]
        d['speed_limits']=[v+1.e-8 for v in maxv]
        d['hmax']=int(__import__('math').ceil(max(d['hmin'],max(duration)+d['delta']+max(maxv)/d['emergency_braking'])))
        del pilot
        sol=helper.solve(data,max(.01,args.time_limit-(time.monotonic()-start)));direct=helper.controls(data)
    if not sol['validation']['passed']:raise ValueError('Initial schedule failed the original constraints')
    if args.out is None:raise ValueError('Provide an output folder with --out')
    args.out.mkdir(parents=True,exist_ok=False)
    raw = json.dumps(data,ensure_ascii=False,separators=(',',':'),allow_nan=False).encode('utf-8')
    (args.out/'instance.json').write_bytes(raw)
    _search_budget = _ConstructiveBudget(args.time_limit, _budget_hashlib.sha256(raw).hexdigest(), args.out/'solution.json', start)
    sol = _budget_enhance("P0123", data, sol, _search_budget, _budget_api("P0123"))
    print(json.dumps(dict(problem=LOCAL_TRANSIT_PROJECT,direct_controls=direct,elapsed=time.monotonic()-start)));return 0


"""Budget and incumbent bookkeeping for the standalone generators."""
import argparse as _budget_argparse
import hashlib as _budget_hashlib
import json as _budget_json
import math as _budget_math
import os as _budget_os
from pathlib import Path as _BudgetPath
import tempfile as _budget_tempfile
from time import monotonic as _budget_clock


class _ConstructiveBudget:
    clock = staticmethod(_budget_clock)

    def __init__(self, limit, input_sha, output, started=None):
        self.started = self.clock() if started is None else started
        absolute = float(_budget_os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC", "inf"))
        if not 0 < limit <= 3600 or _budget_math.isnan(absolute):
            raise ValueError("Expected a positive per-instance budget no larger than 3600 seconds")
        self.deadline = min(self.started + limit, absolute)
        self.supervised = _budget_os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1"
        self.limit = limit
        self.seed = int(input_sha[:16], 16)
        self.input_sha = input_sha
        self.output = output
        self.trials = 0
        self.improvements = 0
        self.last_duration = 0.
        self.last_completed = None
        self.incumbent = None
        self.optimal = False
        self.last_checkpoint = self.started
        self.checkpoint_seconds = 0.
        self.finalization_seconds = 0.
        self.work = {}
        self.interrupted_candidate = None
        self.search_returned = None

    def remaining(self):
        return max(0., self.deadline - self.clock())

    def admit(self, anticipated=0.):
        return self.remaining() > anticipated + max(.025, self.checkpoint_seconds * 1.2)

    def active(self, anticipated=0.):
        return self.remaining() > (0 if self.supervised else anticipated + max(.025, self.checkpoint_seconds * 1.2))

    def evaluated(self, began, family=None):
        now = self.clock()
        self.trials += 1
        self.last_duration = now - began
        self.last_completed = now - self.started
        if family:
            self.work[family] = self.work.get(family, 0) + 1

    def cutoff(self, began, family):
        now = self.clock()
        self.interrupted_candidate = dict(family=family, started_elapsed_seconds=began - self.started,
                                          interrupted_elapsed_seconds=now - self.started,
                                          elapsed_seconds=now - began)

    def finish_search(self):
        self.search_returned = self.clock() - self.started

    def accept(self, incumbent, optimal=False, *, force=False):
        if not incumbent["validation"]["passed"]:
            raise ValueError("Rejected incumbent from original feasibility checker")
        self.incumbent = incumbent
        self.optimal = optimal
        self.improvements += 1
        if force or self.clock() - self.last_checkpoint >= 30:
            self.save("global_optimality_proven" if optimal else "search_in_progress")

    def save(self, reason, original_checker=None):
        began = self.clock()
        incumbent = self.incumbent
        if original_checker is not None:
            result = original_checker()
            if not result["passed"]:
                raise ValueError(("Original feasibility checker rejected the incumbent", result))
            incumbent["validation"] = result
        status = "optimal" if self.optimal else "feasible_not_proven_optimal"
        bound = incumbent.get("best_bound", incumbent.get("bound"))
        stats = dict(
            solved_status=status, scope="full_model", end_reason=reason,
            elapsed_seconds=began - self.started, nominal_limit_seconds=self.limit,
            effective_limit_seconds=max(0., self.deadline - self.started),
            search_returned_elapsed_seconds=self.search_returned,
            remaining_budget_seconds=max(0., self.deadline - began),
            last_distinct_candidate_completed_elapsed_seconds=self.last_completed,
            last_distinct_candidate_duration_seconds=self.last_duration if self.trials else None,
            distinct_candidates=self.trials, accepted_feasible_updates=self.improvements,
            candidate_families=self.work.copy(), best_bound=bound,
            interrupted_candidate=self.interrupted_candidate,
            last_search_abort_elapsed_seconds=(None if self.interrupted_candidate is None
                                               else self.interrupted_candidate["interrupted_elapsed_seconds"]),
        )
        incumbent.update(status=status, solved_status=status, scope="full_model", best_bound=bound,
                         input_sha256=self.input_sha, configured_time_limit_seconds=self.limit,
                         elapsed_seconds_current_entry=began - self.started, optimization_search=stats)
        incumbent.setdefault("solver_metadata", {})["budget_search"] = stats
        if self.output is not None:
            self.output.parent.mkdir(parents=True, exist_ok=True)
            tmp = None
            try:
                with _budget_tempfile.NamedTemporaryFile(
                    dir=self.output.parent, delete=False, mode="w", encoding="utf-8"
                ) as fp:
                    tmp = _BudgetPath(fp.name)
                    fp.write(_budget_json.dumps(incumbent, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
                    fp.flush()
                    _budget_os.fsync(fp.fileno())
                _budget_os.replace(tmp, self.output)
            finally:
                if tmp is not None:
                    tmp.unlink(missing_ok=True)
        self.last_checkpoint = self.clock()
        self.checkpoint_seconds = max(self.checkpoint_seconds, self.last_checkpoint - began)
        print(_budget_json.dumps({"event": "incumbent", "objective": incumbent.get("objective", incumbent.get("objective_value")),
                                  **stats}, separators=(",", ":")), flush=True)


def _budget_api(problem):
    import base64
    import types
    import zlib

    if problem == "P0092":
        return types.SimpleNamespace(**globals())
    if problem in ("P0123", "P0154"):
        helper = types.ModuleType(LOCAL_TRANSIT_MODULE)
        exec(compile(zlib.decompress(base64.b64decode(LOCAL_TRANSIT_SOURCE)), LOCAL_TRANSIT_MODULE + ".py", "exec"),
             helper.__dict__)
        if problem == "P0123":
            helper.core = _load_component("solver_code/solver.py", "_full_budget_original_feeder")
        return helper
    if problem == "P0199":
        return _load_component("solver_code/solver.py", "_full_budget_original_freight")
    raise ValueError(problem)


def _budget_check(problem, api, data, candidate):
    if problem == "P0092":
        reference = getattr(api, "_budget_reference", None)
        if reference is None:
            api._budget_reference = reference = api.calendar_reference(data)
        return api.calendar_report(data, api.calendar_unpack(data, candidate["rail_primal"]),
                                   float(candidate["objective"]), reference)
    if problem == "P0123":
        return api.core._validation.check_solution(data, candidate)
    if problem == "P0154":
        return api.check(data, candidate)
    return api.freight_check(data, candidate)


def _budget_enhance(problem, data, incumbent, budget, api):
    began = budget.clock()
    check = _budget_check(problem, api, data, incumbent)
    if not check["passed"]:
        raise ValueError(("The incumbent does not pass the original feasibility checker", check))
    incumbent["validation"] = check
    incumbent.setdefault("objective_value", incumbent.get("objective"))
    budget.incumbent = incumbent
    budget.save("search_in_progress")
    budget.finalization_seconds = budget.clock() - began
    _FULL_BUDGET_SEARCH[problem](data, incumbent, budget, api)
    if budget.search_returned is None:
        budget.finish_search()
    budget.save("global_optimality_proven" if budget.optimal else "time_limit")
    return budget.incumbent


def _budget_published(problem, argv, started):
    parser = _budget_argparse.ArgumentParser(description="Continue optimization on a frozen benchmark input.")
    parser.add_argument("--published-instance", type=_BudgetPath, required=True)
    parser.add_argument("--output", type=_BudgetPath, required=True)
    parser.add_argument("--incumbent", type=_BudgetPath)
    parser.add_argument("--time-limit", type=float, default=3600.)
    args = parser.parse_args(argv)
    incumbent_path = args.incumbent or args.published_instance.with_name("solution.json")
    if args.output.resolve() in (args.published_instance.resolve(), incumbent_path.resolve()):
        parser.error("--output must be separate from the frozen input and starting solution")
    raw = args.published_instance.read_bytes()
    input_sha = _budget_hashlib.sha256(raw).hexdigest()
    data = _budget_json.loads(raw)
    del raw
    incumbent = _budget_json.loads(incumbent_path.read_bytes())
    if incumbent.get("input_sha256", input_sha) != input_sha:
        raise ValueError("The starting solution belongs to a different frozen instance")
    budget = _ConstructiveBudget(args.time_limit, input_sha, args.output, started)
    _budget_enhance(problem, data, incumbent, budget, _budget_api(problem))
    return 0


def _feeder_departures(timetable):
    return [tuple(row) for row in zip(*(t["departure"] for t in timetable))]


def _feeder_evaluate(data, timetable, departures, scenario, dispatch, core):
    from bisect import bisect_left
    from collections import defaultdict

    indexed = defaultdict(list)
    for j, (u, v, departure) in enumerate(dispatch):
        indexed[u, v].append((departure, j))
    for options in indexed.values():
        options.sort()
    routes = [{"origin": u, "destination": v, "departure": t, "duration": (v - u) * data["running_time"]}
              for u, v, t in dispatch]

    def choices(u, v, at):
        rail = departures[u]
        train = bisect_left(rail, at)
        out = []
        if train < len(rail):
            start = rail[train]
            out.append((start, 0, train, timetable[train]["arrival"][v] - start))
            if train + 1 < len(rail) and rail[train + 1] == start:
                out.append((start, 0, train + 1, timetable[train + 1]["arrival"][v] - start))
        road = indexed.get((u, v), ())
        shuttle = bisect_left(road, (at, -1))
        for start, j in road[shuttle:shuttle + 2]:
            out.append((start, 1, j, routes[j]["duration"]))
        return out

    answer = core.evaluate(data, timetable, scenario["passengers"], routes, _choices=choices)
    if answer is not None:
        answer["scenario"] = scenario["id"]
    return answer


def _feeder_dispatches(answer):
    return tuple(sorted((q["origin"], q["destination"], q["departure"]) for q in answer["drt"]))


def _feeder_change(rng, previous, groups, departures, upper, running, stations, width):
    from bisect import bisect_left

    dispatch = set(previous)
    for _ in range(width):
        mode = rng.randrange(11)
        old = rng.choice(sorted(dispatch)) if dispatch else None
        if old is not None and mode < 4:
            dispatch.remove(old)
            if mode == 0:
                continue
            u, v, start = old
            start += rng.choice((-2, -1, 1, 2))
        elif mode == 10:
            u, v = sorted(rng.sample(range(stations), 2))
            start = rng.randint(1, upper - running * (v - u))
        else:
            p = rng.choice(groups)
            u, v, at = p["origin"], p["destination"], p["arrival"]
            rail = departures[u]
            index = bisect_left(rail, at)
            if index == len(rail) or rail[index] == at:
                continue
            latest = rail[index] - 1
            start = at if mode % 3 else rng.randint(at, latest)
            if mode == 5 and old is not None:
                dispatch.remove(old)
        if 1 <= start <= upper - running * (v - u):
            dispatch.add((u, v, start))
    return tuple(sorted(dispatch))


def search_feeder(data, incumbent, budget, api):
    from bisect import bisect_left
    import hashlib
    import random

    model = data["completed_model"]
    scenarios = model["scenarios"]
    rng = random.Random(budget.seed)
    timetable = incumbent["timetable"]
    departures = _feeder_departures(timetable)
    by_id = {out["scenario"]: out for out in incumbent["scenario_solutions"]}
    dispatches = [_feeder_dispatches(by_id[s["id"]]) for s in scenarios]
    answers = [by_id[s["id"]] for s in scenarios]
    upper = incumbent["validation"]["derived_finite_grid_upper"]
    running, stations = model["running_time"], model["stations"]
    value = incumbent["objective"]
    seen = set()
    time_by_family = {"shared_timetable": .5, "scenario_dispatch": .008}
    original = api.core._validation.check_solution
    attempts = 0
    dirty = False

    def remember(key):
        digest = hashlib.blake2b(repr(key).encode("ascii"), digest_size=20).digest()
        if digest in seen:
            return False
        seen.add(digest)
        return True

    def checkpoint():
        new = dict(incumbent, timetable=timetable, scenario_solutions=answers.copy(), objective=value, objective_value=value,
                   algorithm="Budgeted search of the shared timetable and scenario feeder decisions on the original operating model.")
        report = original(data, new)
        new["validation"] = report
        budget.accept(new, force=True)

    while budget.active(time_by_family["scenario_dispatch"]):
        promote = dirty and (budget.clock() - budget.last_checkpoint >= 30 or
                             (not budget.supervised and budget.remaining() < 2 * budget.finalization_seconds))
        if promote:
            buffer = 3 * budget.finalization_seconds if budget.supervised else budget.finalization_seconds
            if budget.admit(buffer):
                checkpoint()
                dirty = False
            elif not budget.supervised and budget.remaining() < budget.finalization_seconds:
                break

        began = budget.clock()
        attempts += 1
        shifts = tuple(t["arrival"][0] - base for t, base in zip(timetable, model["baseline_arrivals"]))
        if attempts % 11 == 0 and budget.admit(time_by_family["shared_timetable"]):
            family = "shared_timetable"
            candidate = timetable.copy()
            variation = min(len(candidate), rng.choice((1, 1, 1, 2, 3, 6)))
            for j in rng.sample(range(len(candidate)), variation):
                step = rng.randint(*model["shift_bounds"][j]) - shifts[j]
                if step:
                    t = timetable[j]
                    candidate[j] = {"id": t["id"], "arrival": [x + step for x in t["arrival"]],
                                    "departure": [x + step for x in t["departure"]]}
            next_shifts = tuple(t["arrival"][0] - base for t, base in zip(candidate, model["baseline_arrivals"]))
            if next_shifts == shifts or not remember((next_shifts, tuple(dispatches))):
                continue
            next_departures = _feeder_departures(candidate)
            if any(right - left < model["headway"] for station in next_departures
                   for left, right in zip(station, station[1:])):
                continue
            trial = []
            for index, scenario in enumerate(scenarios):
                buffer = 0 if budget.supervised else budget.finalization_seconds
                if budget.remaining() <= buffer:
                    if budget.supervised:
                        budget.cutoff(began, family)
                    break
                dispatch = dispatches[index]
                # A newly coincident rail/road departure must be separated
                # before replaying the original unique-earliest-service rows.
                repaired = []
                for u, v, dep in dispatch:
                    row = next_departures[u]
                    j = bisect_left(row, dep)
                    if j < len(row) and row[j] == dep:
                        dep -= 1
                    if dep >= 1:
                        repaired.append((u, v, dep))
                dispatch = tuple(sorted(set(repaired)))
                answer = _feeder_evaluate(model, candidate, next_departures, scenario, dispatch, api.core)
                if answer is None:
                    break
                trial.append(answer)
            if len(trial) != len(scenarios):
                continue
            score = sum(s["probability"] * row["objective"] for s, row in zip(scenarios, trial))
            if budget.supervised and not budget.active():
                budget.cutoff(began, family)
                break
            if score < value - 1.e-8:
                timetable, departures, answers, value = candidate, next_departures, trial, score
                dispatches = [_feeder_dispatches(row) for row in answers]
                dirty = True
        else:
            family = "scenario_dispatch"
            index = rng.randrange(len(scenarios))
            scenario = scenarios[index]
            chosen = _feeder_change(rng, dispatches[index], scenario["passengers"], departures, upper, running, stations,
                                    rng.choice((1, 1, 1, 1, 2, 3, 6)))
            if chosen == dispatches[index] or not remember((shifts, index, chosen)):
                continue
            answer = _feeder_evaluate(model, timetable, departures, scenario, chosen, api.core)
            if budget.supervised and not budget.active():
                budget.cutoff(began, family)
                break
            if answer is not None and answer["objective"] < answers[index]["objective"] - 1.e-8:
                answers[index], dispatches[index] = answer, chosen
                value = sum(s["probability"] * row["objective"] for s, row in zip(scenarios, answers))
                dirty = True
        budget.evaluated(began, family=family)
        time_by_family[family] = .85 * time_by_family[family] + .15 * budget.last_duration
    budget.finish_search()
    if dirty and (budget.supervised or budget.admit(budget.finalization_seconds)):
        checkpoint()


_FULL_BUDGET_SEARCH = {"P0123": search_feeder}
if __name__ == '__main__' and '--published-instance' in _sys.argv:
    raise SystemExit(_budget_published("P0123", _sys.argv[1:], _budget_clock()))

if __name__ == '__main__' and ('--transit-calendar' in _sys.argv or ('--level' in _sys.argv and _sys.argv[_sys.argv.index('--level')+1]=='large' and '--size' not in _sys.argv and '--out' in _sys.argv)):
    import argparse
    p=argparse.ArgumentParser(description='Construct, optimize and independently check one shared service calendar.')
    p.add_argument('--transit-calendar',action='store_true');p.add_argument('--level',default='large');p.add_argument('--size',type=int);p.add_argument('--seed',type=int,default=460000)
    p.add_argument('--out',type=Path);p.add_argument('--time-limit',type=float,default=3600)
    p.add_argument('--service-trains',type=int,default=120);p.add_argument('--feeder-origins',type=int,default=8)
    args=p.parse_args()
    if not 0<args.time_limit<=3600:p.error('Use a shared per-instance limit in (0,3600]')
    raise SystemExit(_calendar_case(args))

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
