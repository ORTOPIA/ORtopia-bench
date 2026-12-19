#!/usr/bin/env python3
"""P0177: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0177'
_SOURCE_MANIFEST = {'id': 'P0177', 'solver': 'solver_code/solver.py'}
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
    import json
    from pathlib import Path
    import sys
    from seeded_driver import run

    def build(base,n,r):
        import math
        raw=_template_json(_template_files('instances/I001')[0])
        c=[f"c{i+1}" for i in range(n)];V=["depot"]+c
        points={i:{"x":r.uniform(0,2),"y":r.uniform(0,2)} for i in V}
        d=raw["parameters"];d["coordinates"]=points;d["p"]=max(2,n//3)
        d["distance_matrix_completed"]={i:{j:math.dist(list(points[i].values()),list(points[j].values())) for j in V} for i in V}
        raw["sets"].update(N_c=c,V=V);raw.pop("_metadata",None)
        return raw
    def calibrate(raw,sol,v):
        peak=max(len(z["robot"]) for z in sol["operations"])
        raw["parameters"]["p"]=max(1,peak)
        return {"criterion":"Robot delivery capacity equals peak number of customer stops in a reference sortie","sortie_capacity":raw["parameters"]["p"]}
    if __name__=="__main__":run("P0177",{"small":5,"medium":12,"large":22},build,calibrate)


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
            seconds=deadline-time.monotonic()
            if seconds<=0:raise TimeoutError("Per-instance solve time expired")
            return seconds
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
                if pid=="P0204":proof=core.validate(final,result,deadline)
                elif pid=="P0110":proof=core.validate(final,result["solution"])
                elif pid=="P0163":proof=core.validate(final,result)
                elif pid=="P0158":proof=core._check.check_solution(final,result)
                else:proof=core._validation.check_solution(final,result)
                if not proof["passed"]:raise ValueError(proof)
            incumbent,finalaudit=solve(final,audit.get("variables"))
            incumbent["timing"]={"total_solve_limit_seconds":min(3600,args.time_limit),"elapsed_seconds":time.monotonic()-started,"scope":"pilot, calibration, validation and final solve"}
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
    global __doc__, check_solution, collections, math
    __doc__ = """Independent complete operation-model feasibility certificate for P0177."""
    import math,collections
    def check_solution(data,result):
        P=data['parameters'];V=set(data['sets']['V']);depot=P['v_0'];C=V-{depot};ops=result['operations'];errors=[];tol=1e-7;total=0.;served=[];boundaries=[];costs=[]
        def check(ok,label):
            if not ok:errors.append(label)
        check(bool(ops),'at least one depot-return operation')
        for i,o in enumerate(ops):
            s,e=o['start'],o['end'];H=o['truck'];J=o['robot'];inside=H+J
            check(s in V and e in V and all(v in C for v in inside),'node and internal customer domains')
            check(len(set(inside))==len(inside) and s not in inside and e not in inside,'operation internal nodes unique/disjoint/from endpoints')
            check(len(J)<=P['p'],'robot parcel capacity')
            check(s==(depot if i==0 else ops[i-1]['end']),'connected operation sequence')
            boundaries.append(s);served.extend(inside)
            if e!=depot:served.append(e)
            D=P['distance_matrix_completed'];tp=[s]+H+[e];rp=[s]+J+[e]
            truck=sum(D[a][b]*3600/P['v_truck'] for a,b in zip(tp,tp[1:]))+P['t_s']*(len(H)+int(e!=depot))
            robot=(sum(D[a][b]*3600/P['v_robot'] for a,b in zip(rp,rp[1:]))+len(J)*P['t_s']+P['t_l']+P['t_u']) if J else 0.
            c=max(truck,robot);total+=c;costs.append(c)
            for key,val in [('truck_duration',truck),('robot_duration',robot),('cost',c)]:check(math.isfinite(o[key]) and abs(o[key]-val)<=tol,key+' equality')
        check(len(set(boundaries))==len(boundaries),'at most one outgoing operation per boundary')
        check(ops[-1]['end']==depot if ops else False,'depot return and incoming at least one')
        check(collections.Counter(served)==collections.Counter(C),'complete customer coverage (stronger exactly once certificate)')
        # A single ordered closed chain with unique boundary nodes proves every cut:
        # each nonempty subset containing a used boundary has an entering selected arc.
        check(math.isfinite(result['objective_value']) and abs(result['objective_value']-total)<=tol,'total objective')
        return {'passed':not errors,'errors':errors[:40],'objective_recomputed':total,'operation_count':len(ops),'scope':'all operation domains/costs, coverage, binary selected x/y completion, outgoing bound, flow balance, all subset connectivity cuts via one closed chain, depot return'}


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global solve_published
    global _ValidationPath, __doc__, _active_deadline, _check_deadline, _solve_core, _validation, _validation_import, _validation_spec, _wallclock, collections
    global itertools, math, solve, time
    import time as _wallclock
    _active_deadline = float("inf")
    def _check_deadline():
        if _wallclock.monotonic() >= _active_deadline:
            raise TimeoutError("Instance solve budget exhausted")

    __doc__ = """Feasible full-customer TSP-R construction, original paper Eq(1) and route-first DP.
    Returns a feasible upper bound, never claims global optimum for the exponential operation set.
    """
    import math, itertools, collections, time

    # Every coded constraint is checked; the accompanying review maps the complete TeX.
    from pathlib import Path as _ValidationPath
    import importlib.util as _validation_import
    _validation_spec=_inline_spec(__name__+'_model_constraints',_ValidationPath(__file__).with_name('model_constraints.py'))
    _validation=_validation_import.module_from_spec(_validation_spec)
    _validation_spec.loader.exec_module(_validation)

    def solve(data, time_limit=3600):
        _check_deadline()
        started = time.time()
        V = data['sets']['V']
        P = data['parameters']
        depot = P['v_0']
        C = [v for v in V if v != depot]
        coord = P['coordinates']
        ts = P['t_s']
        drop = P['t_l']
        pick = P['t_u']
        cap = int(P['p'])
        dist = P['distance_matrix_completed']
        tv = lambda a, b: dist[a][b] * 3600 / P['v_truck']
        tr = lambda a, b: dist[a][b] * 3600 / P['v_robot']
        route = [depot]
        left = set(C)
        while left:
            _check_deadline()
            nxt = min(left, key=lambda v: (tv(route[-1], v), v))
            route.append(nxt)
            left.remove(nxt)
        route.append(depot)
        for repeat in range(40):
            _check_deadline()
            improved = False
            for i in range(1, len(route) - 2):
                _check_deadline()
                for j in range(i + 1, len(route) - 1):
                    _check_deadline()
                    if tv(route[i - 1], route[j]) + tv(route[i], route[j + 1]) + 1e-09 < tv(route[i - 1], route[i]) + tv(route[j], route[j + 1]):
                        route[i:j + 1] = reversed(route[i:j + 1])
                        improved = True
            if not improved:
                break

        def cost(s, e, truck, robot):
            _check_deadline()
            tp = [s] + list(truck) + [e]
            rp = [s] + list(robot) + [e]
            tc = sum((tv(a, b) for a, b in zip(tp, tp[1:]))) + ts * (len(truck) + int(e != depot))
            rc = sum((tr(a, b) for a, b in zip(rp, rp[1:]))) + len(robot) * ts + drop + pick if robot else 0
            return (max(tc, rc), tc, rc)
        L = len(route)
        dp = [math.inf] * L
        dp[0] = 0
        prev = [None] * L
        for a in range(L - 1):
            _check_deadline()
            for b in range(a + 1, min(L, a + 8)):
                _check_deadline()
                interior = route[a + 1:b]
                s, e = (route[a], route[b])
                c, tc, rc = cost(s, e, interior, [])
                best = (c, interior, [], tc, rc)
                for k in range(1, min(cap, len(interior)) + 1):
                    _check_deadline()
                    for subset in itertools.combinations(interior, k):
                        _check_deadline()
                        truck = [v for v in interior if v not in subset]
                        if k <= 4:
                            orders = itertools.permutations(subset)
                        else:
                            rr = []
                            todo = set(subset)
                            cur = s
                            while todo:
                                _check_deadline()
                                nxt = min(todo, key=lambda v: tr(cur, v))
                                rr.append(nxt)
                                todo.remove(nxt)
                                cur = nxt
                            orders = [rr]
                        for robot in orders:
                            _check_deadline()
                            c, tc, rc = cost(s, e, truck, robot)
                            if c < best[0]:
                                best = (c, truck, list(robot), tc, rc)
                if dp[a] + best[0] < dp[b]:
                    dp[b] = dp[a] + best[0]
                    prev[b] = (a, best)
        ops = []
        b = L - 1
        while b:
            _check_deadline()
            a, z = prev[b]
            c, truck, robot, tc, rc = z
            ops.append(dict(start=route[a], end=route[b], truck=truck, robot=robot, cost=c, truck_duration=tc, robot_duration=rc))
            b = a
        ops.reverse()
        served = []
        errors = []
        total = 0
        for k, o in enumerate(ops):
            _check_deadline()
            if o['start'] != (depot if k == 0 else ops[k - 1]['end']):
                errors.append('disconnected')
            if len(o['robot']) > cap:
                errors.append('robot_capacity')
            served.extend(o['truck'])
            served.extend(o['robot'])
            if o['end'] != depot:
                served.append(o['end'])
            c, tc, rc = cost(o['start'], o['end'], o['truck'], o['robot'])
            total += c
            if abs(c - o['cost']) > 1e-08:
                errors.append('operation_objective')
        if collections.Counter(served) != collections.Counter(C):
            errors.append('customer_coverage')
        if ops[-1]['end'] != depot:
            errors.append('return_depot')
        return {'status': 'feasible_not_proven_optimal', 'objective_value': total, 'best_bound': None, 'gap': None, 'operations': ops, 'truck_seed_route': route, 'validation': {'passed': not errors, 'errors': errors, 'customer_count': len(C), 'served_count': len(served), 'objective_error': abs(total - dp[-1]), 'checks': 'independent Eq(1) duration; robot parcel cap; exact all-customer coverage; connected depot-return tour'}, 'method': 'Full original customer set, route-first 2-opt plus local operation dynamic programming; restricted operation search, objective is upper bound only.', 'runtime': time.time() - started}

    _solve_core = solve
    def solve(data, time_limit=3600):
        """Run this instance with a real, per-instance wall-clock deadline."""
        global _active_deadline
        started = _wallclock.monotonic()
        _active_deadline = started + min(3600,time_limit)
        try:
            answer = _solve_core(data, time_limit=time_limit)
            if answer.get('operations'):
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


    def solve_published(data,time_limit=3600):
        """Search complete operation schedules on the original frozen road instance."""
        import functools
        import os
        import random

        global _active_deadline
        started=_wallclock.monotonic()
        deadline=min(started+min(3600.,time_limit),float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        _active_deadline=deadline
        try:
            seed=_solve_core(data,time_limit)
            validation=_validation.check_solution(data,seed)
            if not validation['passed']:
                raise ValueError(validation)
            seed['validation']=validation
            settings=data['parameters']
            depot=settings['v_0']
            cap=int(settings['p'])
            if cap!=1:
                raise ValueError('The frozen P0177 operation-search variant expects the published single-parcel robot')
            customers=tuple(v for v in data['sets']['V'] if v!=depot)
            lengths=settings['distance_matrix_completed']
            truck_time={i:{j:v*3600/settings['v_truck'] for j,v in row.items()} for i,row in lengths.items()}
            robot_time={i:{j:v*3600/settings['v_robot'] for j,v in row.items()} for i,row in lengths.items()}
            service=settings['t_s']
            handling=settings['t_l']+settings['t_u']

            @functools.lru_cache(maxsize=40_000)
            def operation(route):
                _check_deadline()
                left,right=route[0],route[-1]
                jobs=route[1:-1]
                base=sum(truck_time[i][j] for i,j in zip(route,route[1:]))+service*(len(jobs)+int(right!=depot))
                best=(base,jobs,(),base,0.)
                for i,job in enumerate(jobs,1):
                    before,after=route[i-1],route[i+1]
                    truck=base-truck_time[before][job]-truck_time[job][after]+truck_time[before][after]-service
                    robot=robot_time[left][job]+robot_time[job][right]+service+handling
                    total=max(truck,robot)
                    if total<best[0]:
                        best=(total,jobs[:i-1]+jobs[i:],(job,),truck,robot)
                return best

            def evaluate(route):
                full=(depot,*route,depot)
                number=len(full)
                scores=[math.inf]*number
                scores[0]=0.
                predecessors=[None]*number
                for a in range(number-1):
                    _check_deadline()
                    for b in range(a+1,number):
                        trip=operation(full[a:b+1])
                        trial=scores[a]+trip[0]
                        if trial<scores[b]:
                            scores[b]=trial
                            predecessors[b]=(a,trip)
                return full,scores[-1],predecessors

            def schedule(trial):
                full,score,predecessors=trial
                result=[]
                b=len(full)-1
                while b:
                    a,(cost,truck,robot,td,rd)=predecessors[b]
                    result.append(dict(start=full[a],end=full[b],truck=list(truck),robot=list(robot),
                                       truck_duration=td,robot_duration=rd,cost=cost))
                    b=a
                return dict(status='feasible_not_proven_optimal',objective_value=score,best_bound=None,gap=None,
                            operations=result[::-1],truck_seed_route=list(full))

            first=tuple(seed['truck_seed_route'][1:-1])
            best=seed
            rng=random.Random(1772020)
            seen=set()
            elite=[(seed['objective_value'],first)]
            tested=improvements=0
            search_started=_wallclock.monotonic()
            last_finished=search_started
            exhausted=False
            if len(customers)<=3:
                # The tiny route-order neighborhood can be exhausted exactly.
                # This remains a one-visit-per-customer schedule search.
                small_routes=iter(itertools.permutations(customers))
            else:
                small_routes=None
            while _wallclock.monotonic()<deadline:
                if small_routes is not None:
                    try:route=next(small_routes)
                    except StopIteration:
                        exhausted=True
                        break
                elif tested==0:
                    route=first
                else:
                    _,parent=elite[0] if rng.random()<.55 else rng.choice(elite)
                    proposal=list(parent)
                    k=len(proposal)
                    mode=rng.random()
                    i,j=sorted(rng.sample(range(k),2))
                    if mode<.36:
                        proposal[i:j+1]=reversed(proposal[i:j+1])
                    elif mode<.62:
                        proposal[i],proposal[j]=proposal[j],proposal[i]
                    elif mode<.82:
                        proposal.insert(j,proposal.pop(i))
                    elif mode<.97 and k>=5:
                        a,b,c,d=sorted(rng.sample(range(1,k),4))
                        proposal=proposal[:a]+proposal[c:d]+proposal[b:c]+proposal[a:b]+proposal[d:]
                    else:
                        rng.shuffle(proposal)
                    route=tuple(proposal)
                if route in seen:
                    continue
                seen.add(route)
                try:
                    trial=evaluate(route)
                except TimeoutError:
                    break
                tested+=1
                score=trial[1]
                if len(elite)<10 or score<elite[-1][0]:
                    elite.append((score,route))
                    elite.sort()
                    del elite[10:]
                if score<best['objective_value']-1.e-8:
                    candidate=schedule(trial)
                    verified=_validation.check_solution(data,candidate)
                    if not verified['passed']:
                        raise ValueError(verified)
                    candidate['validation']=verified
                    best=candidate
                    improvements+=1
                last_finished=_wallclock.monotonic()

            search_returned=_wallclock.monotonic()
            best.update(configured_time_limit_seconds=min(3600.,time_limit),
                        elapsed_seconds_current_entry=search_returned-started,
                        method='Full-customer route-first neighborhood search with all operation endpoints and single-parcel assignments optimized by dynamic programming.',
                        solver_metadata=dict(full_model_optimality_proven=False,
                                             termination_reason='restricted_route_search_exhausted' if exhausted else 'instance_time_limit',
                                             search_started_monotonic=search_started,search_returned_monotonic=search_returned,
                                             last_completed_candidate_monotonic=last_finished,active_search_seconds=search_returned-search_started,
                                             tested_candidates=tested,accepted_improvements=improvements,
                                             starting_objective=seed['objective_value']))
            return best
        finally:
            _active_deadline=float('inf')



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/001_04_sample_instance.json': (
        'c-pm>-;3N-6vy8M|A!?{3L^LSkNyh<AAIPGm5|N^8O;1(CS59JVO<MrWt9qDwk$1OVOtS&QBb6|>_4NE%s%yB@Z4l)lAAdsLGWpE&YbVPH=ldX&AIpAeP?GU'
        'Sj6cfxUqBJ8DM@4&!3dfV9lp@rYQ|R@Et5D?N6`$!AIf1lMU*U0jnFlZiu=e>xQZux;fuXZ?<%Pckp>L<dzpQjAzrdKIH$jK=-p({1MEec{GmGcwVPFgJ-#3'
        'Vj8-?1gY!<Y*w@HI(rkp8<uZ+V~5KRN#!l}1iYql4yM!ja5Rb1xHkKSL(K!edtj4|v~Yb<y4IdO4;-eJ+iHfX8LH;nYK^Hms#e=-iKzvu*4t`|sU@mr+iHQS'
        '6{@D&YK5sasutU7vr(51>p_CyXpu&fK^%^wbUt$W;C7Hd{_UT?zFU2BkRQCtj(=TUeziP5ef#Dp`{jIj{vdz)Wq$l(d2y5-|DK;d(D!uy{HLoYfBe0F0KwU}'
        '7y0Ao+1HP*_Fu0qzkmDYG&_3*&gHX5+1cUh;)nd=Bzw4@J$+b?e|6#p$$tKEd3bhpc(lAcS^fDefB70lyB!2oE)%yjuUeaH4+qonEP=urc4qe4*U0W7hapM0'
        'kyHsoH044P4`-36kQ|CitvMyqC~k@ILU<WsC}F}XEiF+>`lE<41ZE%#0;z!j?bS+=SFo2tGs>lv!dff+c~qGg#4xRx<b+wnsP#g0x%*ZKrl}<`hNY@c^;U#h'
        'X;1_r>z0*-I8}^ktrVfkaBVR}jBy2stkwWPn?_8@2qL7ElxZnoGmJ$bNhOt$0`@~##tp*A$JpzPsu;DVL+_*_7^Aj#yUrp;DWsZ|#4-S7FhUK|2%&b+B_k@R'
        'aM`FB*PK|@=P0g0YAXoZBO_Qh5srW?DGAEl{=g0^>L$=wvH3Ar9zh8aYNablrj0}(HP@&5d~#}(+Rg;pW2;zqQt%!`1VXZ;Bn|Anq%f}$k|U5>H(Fx_WBYtq'
        'D@JXHBJEBR)?E|4Gap133yA>iUuun4?9)0_d|E#VwDUk@JyyxP%RzJ}gX}SrLO5cTX8SZq6{E&C5kb`WA|QyG=V6cY8%v^QG5n`CpaBEHMVdWe?M@QHg(MnA'
        'X;izCECx{$yRK_7j*?{4b&V$1UDs$bj9tUHCQ}N+3AnWHDsDXfeItn{@4@Bp{aWy~_onkz4RCQ^Gk(Y|7h)Qn>|&bi#`ADDN=B{$gd0)3{_C@N63^kvGYs#z'
        'b~s3q@#b}+G>ylz;-*`)_dsRuUyPptod'
    ),
    'instances/I002/002_large_3.json': (
        'c-ri}UF)^odfv4!_#ML9?z$Q8FZ~LF8*aEG65^A!QEa+Gx+;}YsI?F)Q7SZ~gqB8#il9M3k=oKPqggB2>R0gmjXB1A?rU7fe_YeJC1hna&2vBVp7VMcFUL5~'
        '<K^%C+yB<D{n}6d=FfidH-GY1f9>z^5B87$p8end!R!CFfBK!D|3^Rnh5yN4x&A@e{~+#vkoG^w`yZ7359<C0?I*8){txG$|K#8O^&c)5_rv!W_QUrV^~3iU'
        '^uzZT^TYQS^27HR@x%8Q@I(9lANu$I;N9h)F4y2M7vV2g;V+lrFW2EO7ve8h;xCutFV_+-*AlMJ<8m$GaxLL<E#Y!4;c_kEaxLL<E#Y!4@p3KkaxL-taxT{r'
        'FV_+;*Ag$+5--;hFV_+;*OD&Rk}lVhF4vN-Bjs`}>2fXUaxLj{E$MPC>2fXkaxM9CE%|aS`Eo7!I&3f3k}ubiFV~VU*OD*SQZCn0F4s~n*HSLmQZCn0u5;*e'
        'E#-18<#H|MaxK;E^ZVbq%<f<O&fogsKi)s`?_WOhn?L*Qpa0@AJN|M(_{#<1FBgRWzb^><e}8xUo1gslZ~V@0{MOHY@w4Cg9;5uW{og*UHQ^V(&c93f$AA9o'
        '_Rqon_|Jcfe}4b_|K!(SOUqyVwV1!TAOCcKj`7Vu{^<`t|M~Cy=3o08zwwKoefRtCmFK%Zu|NCU{K~idSHAnB|J45Ir~X@BfAn`RYt{X)*KckA>+M@qe>;f3'
        '-M*FmZ`W^0{p~3JcKO!tzunc}PU3I(Z{hy8z53f(-nYMBc~F15$or1_-|qUptGsgY)SCL+O+K}J|J(AZb$R8tXI}Jg+a{wPTe{zPm4980Ht+6_-Numo`$67&'
        'yI;M$cOT`=i(l6_uScAC>vF_-J>=Z|*PZ<9dd$@i-@Dg?u6;P!ydHJoe(!R=_%83g++Uo0@4?A?Pai(I;N`u$`^C%m9`vXa^Hsk05cQx>_rI@iKFMd-KOA-;'
        '%V!rpoHL=wXP57fUM_W^%4b(U-Cvr#_;$Z{{o?ho3m-oD=;Xck4<B9h^4|TYyQAJ*Z=;s=Q~v!g#+{h6^4Ui{?&|&S<&=+EK0I;v^3_E(?tYr@KmXIHXKhp?'
        '@23J@{4{;>{MFdA58no#U6p<TYV`e7ta^3}@)0JdZ{hX~?a$;xOkO|4AfAETu#*~tKNU#FzCeSts2^e%&p^(>l=L&WKg6KNLCX3qc<~zbGx%a8X7LvEEmZvw'
        'op=WNA$~Cu)mzX5sq2Rr#50fsDLefTn|KCtG09(yL?>ROd<Hq_TWI1T%ITcH7>PyPf<7@M{S4GwkmDd{{S4HKq_3dpfmFn6)X$*mXQ1YSJT2y?-$D`(QNPA7'
        ')<iW9<Si7ZA7T{aK#s)X^+QxEl6(s#=!aN8T@y>x57CLYAeXfA#YoKJ3gmPyUyQ^i-hw{=elZf&&ZKYQi;<|-M7b)LFGk}1Ez~c@!51U3i)SFOpnfqD)nxi{'
        '9K8OI^*ulN&A;|HfAJfC<A<O9`fvTlFMj8*@eM!u)j$4U|L_0vzy7oT^6&rZ@BfQm{{H{+XaD*?|I<JI!+-Oye(#t6^B@1|AOC}2{nP*KSHJ(?{pp|l-Y<Xu'
        'fBV%R{)6iOcJ;sd=l|oM|C9gy|N47>-#-4!|LRYE^^gDgFaL{w^yh!?U;f#@{%`)xzxu;p{?Wg%Km5~w_K$w~N5A`LfAZh{>QDaQm;dnZ{qmpw!`CnT`5*8#'
        'zx<#6hd=$@Kl=0E{k=c^*MIP5|HnW3)qnpl?c09xV^NA*z1F$+EC2N$e*Rm({nvl?i=X}GV})w{nY+I2QHt{Zn@>KL6iaJ0#>);h%1wq~YwOKB=W6cRhsz5a'
        'H6{C!&_k*@R#$sU?Xo<L!jXNXy3%4U_C>xGfBlyHIt?ZtVz*xjy_Imil=3Rk#bjTTQfMhQm#!bF>v!y5)R;mE(YebyHEKCPa-U00A==H<>MpZz6l^#xHrHcz'
        'HPqI;FV_d>UKbNW>NTZUi}S8+pYgBHlw|jtTL`tL?zYc_SIsJx67AupV%Jix&(6>1TkXNP>U+z{uB%=@lU_fSyS>Nmd-N&w?M;qih}~B9-d?5)uKBcoq|8@Y'
        'T+Xhz7F><}`fx^7!+y$Mf<3xo-)6s<w@YrX?}@>e;!4iB=CHlZQJ=6=ZS^hM$aCIa)^$XT5(J~OMHlRKSD$n8`TCjhjN>;KZB)f-gQwYJzCN7rddAsCMCjhz'
        'i}!vT<Z)JidE54Hd$7xC*Krf(7;e1;ZzH1ENKe<>4)Y27>|;*3b(>cH`t-sa#NOtL-L$<?yF0)AQhj|*DfW&+O!gLfs@oN}IsWWD_ttCo)qd1pKQqU1NcI|S'
        'c*bDQuU~&Fu4mj+v1e=ZH`trHKI3ty?%#@YnL%R@C)@nIek8mur^VWspDp&VzwmK5wpSHOY&Ixrs?4wJN7AdF)qU*tA)8n^^y@Q@^BLFTv&;NccfoI;DdX6l'
        'ZDiVvDz>_{(yq^D9928l>uZYLyKL*ycD?OYs*Ls;oh?T$+0@&v_k$-qPL!SLVsAS4;-byF>mo4DjCR6{EtPEZKUW(z*SRoGg=0pAZ0nv~cTL;HjB}qIb?wR9'
        'Z`hsZ(CYR>ujgy8(7uA%6m0rlCrg^o*WQlZO7^yx+dI7u;&D8)May;z8x-Cizm4YWC*}~Y>;`r*wxHNDc^y{ch-FB@-jXe9t!JCUal7l+8eunEZ0eTrYuk#S'
        '=Kzi+W_z-Y*X81MJdBf&J(*zZRBa)-X0LMFedapcgLif{j`4YYyyGy_zNOr|jXPVhLaf_+9LE)gL$%$lWxMTg+vW1BglsD`b2e3bTl){qMcCHXVB;>@rIft?'
        'QhgPMnDsX1SUT+iUOzH7Ivc#M+lTC)Y;(T8$UN6z8wWf;XWLJU*Iydo-ww`>b;d@XZSmLdC=)|4lH%BRf?fD^I1K!5IIo0c+eNo=RqM8841~@iZEH}<_PU#m'
        'y6s!$<F$>l+Ma6vO}1oh7~%DNZM4`_s--jMwolB*+t|5WXs)K#ww-%GWrNX%K)j7A+oM<^t{<6?x7BQ0T<hJ|d$-M{vVcVC1Mvh#dbln`_4Ryfv+>Xw;06}T'
        'Ctbq@>CW)Y3(z-~l5fG;!?UZdjWO8E9nyWX#l94~e_OE)Q*6uQco{ajQt&LDu|{^O8>F+D$!g@1!N+7H&<RXu*J4||&8!;76~#NI`^E}xyFaU&4WJE0wbu_B'
        '2D1&pR#5w%w9TqMzr|K*!y>k#*lo2eFrCeC8y4PBVFRg#JESuRYTKpZ44YWV(Aowt{p<Nwd%(7u=V;3fqxz2N42s!p+Zt;?q3x^r3(<jOzyFUwbT$O-W)0=C'
        'A$T_MJEU{pZ0<H2#|+VKcjfPp&d^V5wn;_%NDJQYK=t*EZ8}xk{i~rvTj2a1(b*;2LSP%B!5c=!cF6<N8MLWjOWWiPJ{y*;0@HmnoMHbe7^VwgUV-VnZFcs)'
        'ORy=NYTcn>9Cu|SCbQ<-AgzXN+8xx{6ErMqugJb;{FDH7+o;&~sTZoVmlc35u^2qEVG#tX`{w%PKSiKAJ5&tJYzW8ZbKMr6f$Hpq+Qry=x7lLnuBK3(od($E'
        '4Tc80|GIx<J!G~`n@_$}Z%|X9x^H&)u@%?Z8|6WVct>>{JPx-tV4Y!JXXC*Dkj>(-A97x>&W0B+vP3&eWfugh^9IQ5cI_%`h{m)pCj-`b+sAE3v>{esZ!F$%'
        'oqdmuJ_e1=(sF~>FJRYs6XS9tOJKX>I{QdB@Z;@kY>wMFyW={3>HC|C`3~%Y4M7mNEg1&cY+j{1vh($ut)g}ivbSpZV|xt)+3|2}m9*DsD~gR)e@AxqO9NEf'
        '+E)bj7|4#BvKed(cCpvq_lud2*p?APWOjH7_5e%0Lp!@*JIQ+>klmWCJNb_7?0f97*s5=czw)~7*e<ZJg9mIewbzugz;^aij-yiKv~Tz!-LaiL8@m^KlYrlB'
        'Yh}KpJG&bD`!?(B=VCT!kp#T!Y$CRc7~r?lyg+yMO9>cdGt)lFq4N&!#!cDkW@l_$w{6*|cX(&t!x_r9-rNEF+tM}g9RtU9AzLXJq&9TQ9pCXiHsKs=DbsIT'
        'CI`S{aM?_G0f}JOeusGWQ_P0gb4j)glz2yYj6dMM9scZX+ioNvo;^QXu?z><wc56~1F!jrnJjiaHYDu)QOX_S*#+BBH)PB+?(TNQ^C8=X6i`enHo~@J_5gX_'
        'P+kCc*fQzu+_}w%f${>it!Bp@TXwq5y)HnW9ja`rwu|Y8OKqVGcaX<t?0^@>-cSuD=TGQeZ<u$k!TD!Q7X%c1E#AS_{#@)dZri$DUA*DEeY<G_=4Bskd$3D$'
        'h6wXE5X%c-1kOy&7F7GWvXuzu_Gl{(M?Hg;faZLIdA5z@W}kVTG`6SEpTUKnTca)8w)ok}$J@@{MBQ%3A3=e<4V6YwxU*w2HLzx9Jv-Ist<*SS-gV!LQ55cM'
        '`7(UwMhVf5YTGGn!aRF_-OjJnpKR!FPxw{2+wMzM?!ve0Zr&Bl3xFnYSE69?1<bQoU_d6?+lZxZ2sga2bh1}znBAtAzm2Sc@*c*`t9G}6lq5=b+d~fJ4)Ywf'
        'T6Q#k&$gWG70inUwC&byH*z&rRlM7=&h|nl%q#Xow#y`23Ojp~DBkVot1OClw#x>)HR_(8^0_G9ZRFG!unSZexHh{7J8bWJ#{_oCR&#rvr57G+y5l;##_M2d'
        'cVPGMT;Is9Q2LM20FdoLRU^A*gC*L7w@ddsh+N2yvKC|9PG7-mWEVNa7|y0j<|VLew!3GWCU$Drcd|FIv(udo0mD*p2MY_=QJplrW!sPa@1|j$XFsTRJTXYN'
        'e`eyk=(6wBU#nsItt9#*u(QR%#!2Kzxfk2Y!Y-ZTd>sdjb_aI$HMU>c1OYJwCawl{HWuuwz&O=yPxuY&oPC4s^oE7(^p?Irb_Wo&kexx6R_&Jz3YG1)7PPay'
        '%RaymGZeTj=PzhypRo_wvDD^~;hdT!w6nEwpb1Zra6{?~+}Y9Bj=+Y(ZEV%O;xTcD9mqX9Jg1b~_e^kSOGKg`Q5maFgFC~!HaOVr>2+yvXB(L<eg>0h$ZU0n'
        '1@3H*VmY!)s(A+|3*B+Y(WannA8kX&Z*<3r)HWEKqItvW3*41)*0cebIYT6g?rhN5n#CMXw)P~6?xHKjP7NU7{b2tixO0@<sLj{-1-PrDa22VK*8N4i!JVhk'
        'Q0$JJ9Vm-LcQK6us=-l%CmSqT=+3s)UYR_BwWoYSzyGd?cWR&d=W<+lMsiUAz%=(@+lTB3MqTVaUhh?%(nS&Ph;v@MqAh}Uk9OLoGM+^V?+X9?4cysRTnl39'
        '4(@EtHB4bp+4H7sZ_Rgf7wx69BT;bd1_`!Gv!A%bW++8(2AQj^Ds*>++)cD)!<bp#&KJ4b*?e!E%_5#H?o^t6Y&KJqsNvC_v?B^7Yi|dZ9hB7%o=zLTMCZ&_'
        'K?7a3`QQ4{eO|Ev7u$1eWu}xO+Opp`!Pq)cs9fg0{nW&EG;Jf@XnW~4e4;Ah*?Q6Jx!G4Vj(YVD?&3Gw(+cp%R>HRLeiPh{u8rM}trp{|?%*zbv*!ya;4p1l'
        'dbndddiAsx=-t{l-Zq;7?QWnpD`;oeL3f<z!nY}87o$Dm(Z;Zsx;3l@u#4a5!rR&pEg<d<t69IRrx!l!cLf52O$CFaecNN>>-pLp+01kULH4bSJd1aYW(g10'
        'ki-69VxEJqG@dPI6kGpP^{(13+-Zy3bTZ7lE$j>9`N9rlHy;cS<sdPhy@SB8upv?RLSbJUJ||ZDEql~$+wd32vx#8WTG^_r-<G6>^6W+DYNv}v?X78;2gIw*'
        '5RXlVtYIFk3#!aErEHihm}gI?*xGMc(N=N4w<i|NgGb`%|I)+wqJG!xP{Crt0c0zGuKHbJuQR-8pepbE-HGxjf<>Aa1{&Q)fLSQd+ag&!MOL0rlPJ%Q*mhfm'
        'X&&~o&<o|+Ms2UW+90=0IBuYGfxP5x&F=70>?tLQ@odkqWz8O+?PyIRylms!j*7Od#l6zM0A8>a-!7uls@#b-3*gxzVhE@B23MhId<Q3ht;I&hhE5i|Gt5DS'
        'kjV#iK)}2DjqitaVgIdlhi((z1-eYOO3+Nw{aJ>D;o4w>i)osw#CNO!c9vmx=-alr@LkTe*dfGF20$fCd}l{W+k5TVa72p&-qBjEo^oVN+jv;u&K_B#9B${C'
        'CXt<ijRe1lA=Nanvq{u!nXaBelT>e(lS2xbpD6}7wj=Nx*x7mCjzo>IX=C^kW#o6j?nHX?&rQ_uSbvMp7%mCum(><6a9svT*}Cp*ZSy<Jpw6<>p-cIyC{Zh6'
        'rKQ5`H(H9?5TmNvU4fLW+SzHqMzCY0X!VAGUbxQQhk+;_W$*h5Zo;~2(^{46U_{XTw-cU03I*!y;kt2p$%+5o%6hY82kI-SIr?vT@9@s5=;c4#VlrS|{AT0B'
        '29L9cYimJwRl&OPo+)J0klBwqvu1bgh3<_`FIv2+WJgV;){+-fMwRU1^{y1Ev*Ezy+J?#Z`Jy_rnYNiN)EV+m+=1xpAt$?9hF0US9eP$JyKD=ZZBWVnztZ+`'
        '9-3;S$2+hym~Qx*qEaw0&~Eg#S+cVMlM<jVC2;E<+Sv=OP|hm!sN|EX-$k43Hf}OK7q7^6+q2o|DHGYjUE?j)vEZt%tW5&QS(Ga50qu3d2{{0NHrnlN+1XUo'
        '?rgh*a$#o$!&xEk4Y(Js>$ds&LjS;KX!qMF9>5L+lx)>+fXE2@<__$_YZy~1w_T<eRlT#HvePtO3&@Cj12epK5Ige+dOn4#R!v!ojkW?9{_&ZPOAxRQ!kwX6'
        'PmzHRS`)C&h6DvH2hqs3>8)uoU>)Tk8<(+1n+?szO_t?5TV(lyQtSjBgX+uD4}?Qyn<Ag_cU;Fa_K-n>oeb>zwu$$`b+)|K&Mplvc^|{8cn4Y5PI$I=(I!#F'
        'JE)O1Gi{hcS8#i`bixjsaiiy&?cIC9y5o%pdZ0EUDhqNE(5`=DYoW}-;MppzFJuS3+^)e+@*S-21+wd-9|7skKC;7?JfTNn7~Al&U(4IBn&0)&%rgd~<h^zD'
        '0(J&@(;zGs2j1LETz;0X8moj|5)A2}+Ol@V5n_N%8;)Ju^Bc&HBTR=M-Dzy(?b($1h;3(}rfYMi?d*&)!86rEnhCbzrfr)q^9i?sE*%xinD?4oeT|z6=CX%K'
        'C%|o!^9Ap0H;eWT?5aDZmz_?yhViK27{D_Ky|0mVE)}-L*dq?M{zoR^C)O1U-kk*t{+a(4o_nY9vHq4Gkz5w|ugqO9+dH=-lf7C)U{O@<?8s^#v16X?5^2Mp'
        'O`%hT?kJ<#AntY+WCIPdDGPhR7IYheT#T&Sjk*;&2m}tL3+mmz+c(*jwX3v^AwbFWw<gi7+g%G9HA?c`l{!|1p5j|g#V(0`kq1<To&xyhkR=3~*R`amy0RDe'
        'wzo_CtNBd<+J380d$RpaDJs5YUS&j*LHBAau!LD34YVf^wglI=xgLUQHWyX7yH=KjqGH2KQ6W47^ERmMoaP2ksK~<I1=BZ0z4Nxw6gqL72#aXR8Wysxp`k`8'
        'l%5ptj_K~<9A=I&Tf1fQ?zUQ)B;H-?mGutqhNfk3wG8k>gOQaxv`6*{@EH|v)t<FOl?|?FD?j8Eh483!+f&OlXd$yT0r2d|Ug@x9+Z${%*;#<~O+Vuhf(*nf'
        'IR#}fR7ai#Iq&6+Rk(Am^u$xPo7yp8nmc1L%x1Sm7cT9xjO5i%MIor@cDhac)}W@xq#$0g@s}dFpVjZCx=63jym}VR=5M{#?^BlaA5pop`)Z}p>_fY;&$~3A'
        'a!rWDlC50!q<2`_<~5@Nv1Nj%cq>}2=bS2iX^u0ySSQcD(L2;mXh6K%d&)12muV>2$<>EZ2y6=D)zP*$oNeoujjtk<73}#2CS!@60k(f+w!!TOn7X!6lpROs'
        '**Ih`=cYO%*$HU{cNLw%R!<wP#;)44_Cn#ML_277R+b>N6{r;)SkkaX-?ySwzH|0?={nm4+aZd3{g92{IGQM~p}vyEJD6p*<a7f~X@6BOj8~|ABBdKFft?;&'
        '=3ym)NYRX;A<U{fYo8fPM$V_VGSUm=<!_U4Xs1ECR$ZVx)N6@ts*LH?6w1rr>}qTPQXeh$R)au!pfhlfo&F>06oK+MW!Ohp-yAxNE^2snJRSQcDsi^ue_}B9'
        'F5#Uer~X;N@BxeI1FBehuEynONLK_BtWW#!YjcEd4gHMGd~YPZN*{JxF^;bYhB2z{%{I2`4vmNIf@IzmxTrKA^ANMC8s4>)?3KD=Yt(gF#Y=Yda;WZ5_+&}E'
        'vwvgwkEP2nNOMg=JbQAs+(45G#pxp6_U4*Ic=R{IAiq+oPpXJ#$kp4b6%8xfNgyhKH`ERk2`U{5CwO-^;967_52mxtP}{S7wuu#$zT!$E+m85CU$NDPt7^{j'
        '0~|AKlRyWhWU~*YzDaLPR8wn%CRK|n;+;8u{rN>qnAeMe93*J8l*(3)p1eEG)HL*MDZFW6Vo?3~r0RIresUD5Swrl!W|AMRA|8Umd2rBd<D+<HOWL-&uS(vr'
        '1XmyXovV_Ufy&JgY&UeVW6E_rw<B6>Ly=YX?n`p3)dnZs){RanB+F9XVIy9pJi8U1oLvn%QCZ4k&0<hwxWgOCXO;47$|MAToWPQ<<k?=;80EH^+jdYyCC@;4'
        'fXgw&8gbt)UX?t%@kmoNjXqhaNmlagQaR>w-taqvbCvS!7cz|#JHfWtbt%tgOdTvJuBNM6-jV(FF6DK56Nb9m>*nt;5AcP+#nx<G46-iev6FkGdYR&3l%>2='
        'BX<^>60@_wBttJ<Wi5}YnXMK!*=g1$S<LG;eQi^wn}NneSMy+zK>@dOT`IDeR~*MUhdQk7sPkRSqxjMM(39V!xMBTNrVb28U>8EJTAtyz2uIO&?A8<uk76=y'
        '@?c}x)8NmtniqzMxq_4p!6yOq?3ikU!Tv372<~?4b(Mi_MMB+f2c)fnw5oZ7y=wD3K>hXQi)!BY0+cMPdC>+r0#FC-BbHChU@y(uubo5uvk)~rix}b)6D~cs'
        'RP$q9t~^1yDsbRzBsxFVHm23y^yqheV%eE!PSnn_sO4=uz2btzdCAj8vk%%?<Hn1ewY)2DAt<1C>@L5ar_E2Oleli!%G0Hc_R7-p3g_7=%yD0~Vj#*ds##m?'
        'a6e@GsD{!u04C16cK3F$^8$Lo7SkM{#N=LfH<wAmJIZ>)EHxP%x19(9H9b&K%A>!MMzh;a`VnlPYI(LG*{W`k0GjMprJlvSLhaFm@EriQt9C8UGu6(!(G9#J'
        '+qH1Hk%!sR6mEC^V&RRmvh5*`65D><4P9|F?>O&vWXY;on}IlniEIejE3K+qOVikfPNM9(oqHzAW40zv_;6Eq-dhrKj2#H(=V|o@dGNMeviI$11AYPWT(XH('
        '4FW?blPK@P_1U#23xL2|?x5Rb|Iz*0PQ}ZO@7O6B3*<$b^K{LCxj{E<!Tbf}j?f`Xly~i^Rf+Nr>W~TY5``?64TIoRkz~8JF*$8DfHl-wmLSi=*1(FY!(x{h'
        '&klJuxa_gm1GsgD``Yz@3?=$>D@rejXB#JY65E2(Ht70>c+PX!wWl{uEE3~2`cwtr*<JWTM%zFyc6_jXDTVk2#xp!gXKr{k=yvV(2=N8Tv!MsWWY~D@{w7s2'
        '^Cifu0ogA#eVY!kNRXE(Z*T@Rc<Wk~C@&8|u3d?t)1868P#!&X2ZJ-wX2}xec_^uQoO5@g$wGOyhtO29^>1`rHOiv|z<slwq#{vXEFQ|K=V6x?WYd<ZYin`F'
        '?PveU1bNMmhDONn4nmeF&(5Z{%XDy2+$CNM<sF15@0RUQ@=)WoJ*nkSJo~>B(w@BE{Iiuvc#@&UM=e8o<izFY#%g)2%GF0e*8~ilwY&t~qK>9V+j~M2<T=Fu'
        '-q#M)*$EZ1VOx0A{H}dR+O*SCMY|Q@B*eS;jtGQj7$%_+psquedz-<tTYJ{Wmf2;!{3ohzZA#6<I-noP(yOdeu81=v>6LPI43QY`s3n+GF-(K#hEuokrK)c2'
        'wceLyx3=4o9O!o0EJp$%RkW8zew7VdI7lqEfqA_16$i%Sb%CO(-KI{NO-U_mQG*z3Q@~zCZn9;IOBs46+W8m{sHW|;#I{rAUSf-3qSM`2DLKsEQQnh^b&^YQ'
        '9<kkV6njgPU0d7m9knww5J{V*@UJldgZgNLO$sis{KFWHS3(6$wry>p<?-1Iu|<AE?LW3{@rcQpvO$ee_H9pnwYd5)Ho@&9Hi9q*Dzb5lAp;$}j`O2#+uGL*'
        'Ie<N&4F$iuwuPf!;bg>0t-H4P;uuaITGqXjy1KS3-wp&}11(kAwH>x1wg%gg#GqP|UE79Fn1fGY%Yv6p+kzvRA0~@k%W4axyEaH{&gCQp7Z0-0)wQ*wB~J*l'
        '=1n%by0#T2Tt~#qvZ1@SxOTcUl+b&ld39}@t#KS8;!u}<(Y3W*kgd{QNBOF4n=`~kM7sEg=(a7T>+0#$w;c^m41#i*1AvX<w%5;A*A_Dw&bzii*V`rcIWQVx'
        'PjA~Z&F`igx254*=nPVGhoW)YYy;1>rsg)3+1n;s!lQM~>f2(8XVW4;K6a_ezO5}vw%-&i4*LGG-i=$xICSf2C;KQHx2Oja<wI|qN|Alrk_uclB*iVbCi}KN'
        '`r)`W_K7arwp9N8SahP~=Ix4<R6dDU`VQzF9eke+;li_>NPL!EKG&b}GefRC_E+n3X|6p3yRJ;4UmK(Wls*XkkXUvHxmT&l(+G4JSJoE0?AxA9z<iv@`c)*i'
        '*AaJK@nq)N)5HeLWrH%CvTsQ*3_1h~HXMz@jt0vImAWcel~Q>DxULA5Y@C)Iq)(t1v42SD-EsTyvTJ+QL#VE;p(e*1XE>t5s<LZ)btm*ndQnyJ?jnG=DSBT3'
        '+Kw#Pg4t|><GZ1ow+-I+Mm43X>fHq;RfX%W+L@#zv{-}&jC>l7#IY)+#Zjg+o3!AOk^*29!;hrMc*zD6rgHWg>rIXkC+&~EUmo%}chktuWq^~AtJGJh_eif4'
        'o83@`7*%$<YDIdbz!XLVVbIX2@*PF2QeNF&NHJNeXnlfKL{Y6!k<}h}9X4NtM7P^`yj8R?@d_j`=7|*14haOU6$X&v;tkD4U<FCT&#Oogt-Wf;`ePs|1#Oiw'
        'tO3XJU~84Oz>5x-VA$4%X|tBl+Oi)8tm9ky7gi}yZTn!!_8hbap0~9cseEDoN?Jq9!U2D&-n>g@4}8$r!5P(NOh{5e+d=sh&2zY|LT?K^$X^Wgh^VMa4Xth3'
        'oG0wW%~RA4cyK(ax;dnFQbcPjH=M3ck1J~pEn69qeEOjqLRfIlo(X`)1`V~wDn+zt`e6)WlDF4<mq*HA$A&=$Pg+8o41i|1TU6wN_P>h-hD$@Kf;?S<xeiwu'
        'Tk%)BSZioKw_eeA*=iELaKN(x=s1h|Sc9}kdD)sk^DetN#al&-OFt{REhjtW>@B3VExRKgtaz7e|2xNqKFsa%PTzSuq)7aR{SiBTWM0RQ@-4sP-5t{v9?g2g'
        'qtjb_whKv*!qfb$T`14gxBA>QZO=8g{*2U|LU{h(l-~7aKHT@pvYmQnvF^&(-@BWyjS!(x%kZg@H0<TYtaKByS_eO{P>1#K^Az*$f%UYibtmxU`z)lwy6&`W'
        'eA5{2T={y9*+LPCx-O^v*pt-HhT)y%aF}v??`T%*;Pn^QBm1!TUJ>s$HAqmzyH0c27HV{J!AWsNV)?Y?%Fdp7=T}YI9sWsFZPM7Od{zC}>u2^3vLfEKtV(rt'
        'Xu}NEwNaB&kPfHyLR1HivCT`~U4TEtN{(G=Z4%O5kXTo=JB&K)sD(|JfxjjSb-TDHWQpi#7?p9&t#;jz9fbm5l)I@QS3lN{G(+hY@SWSv2Mf_v9D>tG4yb#*'
        'ef48su57hXR!u=SWc}dD3{Ar>@m~E{%##vU!OeXkuQ>9`7N)B#oE)C~t%<c7vYvje-BqbKsn(D3SuAHfOt)T@EedD?%5X;@P;M2>1)2+I9}GKi%+{PcYW6V<'
        'yIotHbVJrrKe7`=BljW~sh_o--GFQuFQXUPkEIZ5@Q5zLjRN@Y#~#c-Rzo(s=EhROPkqsly*l&Aek^3AP{+|N-uQj1A8U^V!0RXyIjx|*wAY-rzH2s}U}ZNj'
        'P|mU+Yln7_DvXraB&?%IWw*q3WcL-MGYSU|j6;V3$QPu$)QG;Yqc=vuG0S#rur=Kl6U>;~ww^3lXX6)k8MEAXuO+mFsF;9i1Y{FsI~IZ@4gyHtl5EDJA_AV-'
        'G`}0@&9%aodq^$Kt~u@O+vSg9ql!4AFgP&bqZIP*K;AJP>p5;AJe&2#XUDhnY#x%I^{3@ozEGbjI_<G<+Mla!?gK=p!a@A2+)+oW4}5@3WJ^|cx=l1F3UyCb'
        'd~<gscFNWzN8!4urtAZB@bv@P@9U`&)560t_{~dFD9@(dC>KGiPCNT}!n`ZvFiDhmab4Tp=3Y;^VVMPx?vNc)RHeG3LS<I&!Z`dijEQel-X*WNwn>Ae-5u?k'
        'XXl$&X<tF1$DUMEIPc1yh@y5EzhR<UN2d!(sR||AB=1d>?vkzUc!V<5>|F)bkIfV!D&agFGX%=J6*Y^3d8B}ODmnIicRaMhD=w09Cs5viaOAmpBGAIEwl_Ip'
        'R}!VD+?_X)7wyh}V;9bW|H1E2iz{pg4LJ1^F|`+;(z5->%+C{0*lv5@3+Dlpan^8XVfMF~;$jNI?<NVN-fCDW34(V}@(SAx3cWepxEj?iDX-wH!Va1^fmTVp'
        '>&SO-swMqHi7U<qG3yya1HeU{eqvU|J6lk2^z$8m(6~FqEaDwS0b9?5Es<UHVh2j$=$eoP+G3cbwBqCs^MZMPK*7){86}^E!!baHLSv1#Tfzraz1YYccU%c;'
        '<lc(P>$t*u9@-1f5naH%Gm^<~aw9Eo%DSv`N=4hh5uV~vX!6b#&I3l+2?X0dObv=C-*L%!zl@xfw%57hbartZPZI_xw?v7w%wKE`4Q*J%DqRJ+GLR8%3AN?A'
        '_$qZ3?d5j}qS@;#WeLGKEz_zc2hFR}U8E1|X-^qo@q6cZ4dP)?&US?xjqt#u0_dRZ71|@%)=Q8VzH~`B=9@mpWqlB~5T6};)1&!Ye#Q~yQGHsUbqnp0_ST=9'
        'rS5}zoc{pKsa%kW@S+<{ra|!tr76}O^i+5)wt@CtYdp(%*EZ{RhFGM#MA8uWCX;2LICmE}+^*EKv|$L{Nl<Y2Cf)Q$IfkXJBHlqlI!TQQhEAuK;=&GVC*khc'
        '#(S6Wz61GLLA#Wp`d5sv?AX#2+b&)Si&?Vm;G%Uq!a+!NS~+`G4Yy~e!(`hXmBq7!=da(B726Jo6bI44rCT`gYRlpTfoR3wg9rw?Gl+;>+Mza#W#4|6MardM'
        '-J&AfUFSkgl5B^|S#2X~^Cn}6%i3xL1G7s}E>L8<@(seUx0TACfOA=s?GORtn?O6N$j0ojvW5MZhhI<-sk0BiwfJ^lcPL-zF0+0Y&dilC%@!ov4*6v1C<1N_'
        '!jvD`f#un|t}aVHNQj+AU3032mkAE6EX*M$AC+#F+8abOTfA&s^cF>c#Y5b|V%iNV8n})i2Tim)W?Zb+cOM25{l(CbM7wK~T~zQ2DkQ@|gXU_0Rh00CAs;;s'
        '+WsAj8EKDVQw2>Ye0~_rl4$4Px<E(5@TN$f9dszp;tkj5t`rs7&K3syNKr}lR*UA@!Lm=h1-qJDt29VSbm=*pj$n=|iFSs0BmNu>F+^4Qvvpu~!xzbqqz1{e'
        'V=V~`bNWt2^XyKgz{#__+QJE*-B|~{cy^TeZHX+yvN=h66p|3JbEJu3AWy=(LwLn8oBk>4G(3Bse2}$}o_u@rv+rAZ_6@1eiqrO}Sm@6@H}^p&)qhZi3(r7K'
        '<$}yEE$el(&B2fdX9R`rHmOWj)w?aZq$}C%RSMx%kM@Gg_H*)7&0b4kB}t3p3kH<cyK}~u3R|f~xuaaz2Yc~kHfiGp*;Z+Cd=!BcL50u=?>fhVa!0XY;_O)2'
        'kOV+^Q^dP`Or3ZgObYCC&U6^H?}zExrA=dl#Zk`=hP#%2rdM2MbZ9c9?4-q-r@rV$5N;h^5ib$m_xUQx>4>tcJ)4dwgO<@9%q3r3*2Fu)>~Y4b22gJBceQDW'
        'uI#wZ56>Ifrp@**TOM6eTictY-ck6q855A4>_yVmr#%I6E$$s#c_1mCZkle>+U$GPr-p5-?9*<A1lg!PHDOnu)-Ki_F*CV;5npk*-o9k2RGx-uNp`hL>fI?q'
        'baiPnuNrzp$oCkt@Ms*fy0kd)r3TTQL^$20CCCfysjZT1EV4`Mc$K!72c%V!dUuM>TKN@*G##f?H&DBFMuF#s>bT;L;^P-hT8B+9tn|FsbXSwsjioOjsIysE'
        'b(=POEVNlE>Tcn_+O#zdK^~&naFbiiB56Q$g-;Sh0WZ6>p4c#Z%y!zXH}UOi)7q(EoW4fvq;Aua<-$ROqti~tSZ&%<M)IQHvFMQg(cp6>*{403Xs<pk-5)$d'
        'u=S2fgS_;0qc$Te>2TrceJU5cV_JQ9PCAXxaakXPFXU(Q-tyd9tB<mc_AEQ?k7@<?0UOSL&`J%@)wuW!=~PaL&(AtbU!K|RvrBu<yHFN1S#@bC4PkwYm!che'
        'v$VmZEXu?{%ydh1@Io589nWW*mR?6@W`%|^yo{f{=!iBF$yCm!W9=-fa$i<$+ABiaBFLw{;>sWF3g{iR(36d~HBX}gdPIw}>BBn<Rl1|F1KZf(3ENV(e@zfk'
        'AA1N{6ms~QWuw-!x8Z<FDY+}4cjg$DXOi4%)WYVgz!*D^?8$0P^}uwV#VI4!ec&nQpPf=ypEj}75!#HaW3IAM3l<8aOKUH-=|l^hA<1K~b$A<qt4&J=&F~=R'
        'oVBCQ2}5j8^r*848H?H<g-ZKaUg==SV%{;2Ve#?$Fw-Cn#Fsr!boFT+{ue{i81^&rYSYp-wGoVT&hJ{_)u=tCoaE=Mh1I9cuLTYtGq;msR-^Wyv0Qyx*wJ|~'
        '_u)Q9Nyj5F4U#8(Yae8rc66W`O*$k;(j27^Ln7Rb*ypnB(t2Bn4cQl3QNC4aj)Lc87&1BAL$m`PL2->8Cfxk^R-2ZtSZ5B~(AfFYt4|wI+}gfx_kA;QSl%eF'
        'fo{ku<r~mgomv(MYDRAK9;<BC!aKq>h9mJUH*G#-nAi>#zKx#Ln>0s(q*zCoZ}vMhUG6A2!`i{gjtaPsG>P-_*Q#0jVhXa@pd|tGo_c7{VfFDb@iaZhXMGUA'
        'P@e63>!b7A2b*R8Kym6mP&D`t=y2hKmTLT<Fqb|6bt*MvMOu7ct&7SeWp9D^s7iX9MVpe&+M6f3hLk0H@;l?qeE_YdB!CSGMYx@=>rUaCJ=-nctE-+ZNZ-IZ'
        'va?k8*2jW+N938GVp*r`g6Ty)&+&_U$0A75V^>YvQ(<exTAZ9#-aXrkk5HDe7N<(@iY>E~vt2R9(sor|8Kl_C(noY-i)rsb&7LhBPWwQII&3dX+8rN%X$H~)'
        '6LCGWJ!vNnEqfG-Rj^m+((T?9%N~V8prHrcJ^am2uRl8LFD0$Fg(`FBeMHwvf0RO(#y|>UGp)NAnMR3$Rc@ni*`wIML6k>B_SP|5akR0N0+=Kmu1D#PLWj@5'
        'Hj>7grH~d*AMhbECYsEmWt}SMJDLsl*rYc~v9lf<Bxjmi=v#j_a9-Xhq|A=ZoT%L*m9*%G(WE#y!c8`8Tc<u`XB9|kSqo`T=DABr%hY7)11ff}tx*bLsm+f{'
        '@xInCYZU6P-ZqQCslF5`rnO@wkbwM*yeFHj(+WpmSay-@85wAi5WmILM*Ol5(iw$<SWos6(ui=CkrwzckuN;_%cSbUeha*a<RZawkquic@Eiv9xC?t}jB+sN'
        'S#h*+EY?H8b?Xi+EiIYCsNXOoZ8FfJe51)=t6#&`{8p*^K(D+~X(JDB*gmG6$F!8S3ExSN(%2r7=Hr#G8@7SYgu`bQ54t8m-nJEb;f!(wMe#ASK0Vii@^gOH'
        'bN)how(f1u&Tst#%Mka0B-MYQX9&-nxcEV1^#jX^rL;Z5Ih7gWRY!4SvQApw)fZ#G*H4Y`>|kx1NI;V423@I1ac!s6WXHb3IX`CEx4i;&>5md@997oTg43ri'
        '=Ut#{k{E9rE~=V$l>&KH%zL@Lz&c^JM<uz~B3hg5+S2(TQNR(`zV)D{=HeU}yR@~HSA;=ey4jp8z5z4~e6hml->RnVF!ygb>=qIsqXc<ZIkmJ)Ib!zJw<V^?'
        'j#VDvV$y9}J9ZP*p6U1R@o=kcJ1n*ms_pLM?gFzqG4>*H;k5;i2D)t99t}wRBNZ;J<j>(5*5inM*G=1#DeG$6Vs&CqnoDl`%UYHxZ9p{J0|_Hm)V$GI!+34@'
        '#f0Q#+ZG$W!B2C$cirmRR<6R9Pa9fwr_ZN%vuotS+hcBdx3yS(+X}C7VAs%HlWkjIAoK(R<jWUs$2JctHtp0>Zjob4*+QXoL=$2oDBHHD7rrc0T5pJ#hk5mm'
        '{a51_ER&E8qhd@+Hf}TBjEtso&q`cv+Y^*oZQDu#IMxBJZXr@DR4cIZQx2t_n!ae;j(rZByq);9y0%|m@aoxae!seD3lR!tiXBmJIk*c-zv@zsO2A%5Urk#&'
        '2R76l)a);MwwR}PN4=R&agjaS67h#+bd^2u?niAcqj#i4?)2u>vZa@oXdTpKm{MzN>(?z?=4`K&3ZV%np{+fq0|;$xPJb~2ykmxae$GHG&mmeL<S(>m``-TS'
        '`{q8d74aWvQp2OLAwF~CK7i4)g?lc@l@9=&N)3@NcwPFZkm`W@cOE`gs*rb0he#6QU1*@uMb)yU$>X6z+Y+{SkSE4VgPu#_2j_QL#@kBAQ3`9zD7EzQ!Q>>y'
        'yOLiOH*YWdc8T&f+JoxY9%&D=V|!Fd&6X|ADO!Y_KGH7mn<#G+pjXwhh4h0UKiLBcyOY&y*>2u?I-!;{;?Wqk;c*iTFL5nmLiGC-ih7kjTkPd<RUSEWv1xHF'
        'ft^GO(9KU#s%tT_=ZJ@uY|>5J3ek<OSU?Y=o3=w8M4hP+^HpWj){r1tXwG=)D|Icp9?s#-?rGnWmbw-Ss;3x*Cr;7gTAO`P%OH}3lC-$Cb~`<w^|b-plUCPK'
        '<fM*NP;P!9uf;iLFm)+YHmR@m%yWAUgjJXFg}#;|Q5g-xx;tgR^|h$6a5(az??<22xGkVgf=+BZuHg%X?X|TgJGYp`!7{a_tnJn>%YcxYt3gZ7?t2pOTVYG@'
        'oDOFqfgpXMu;mQf@zV71D}`<76vsLy#G8-A64=_Cz)Ld1b<S1mYteV75lG=~RV)7vcd#LdO33zIul2R3G}pMCUpSzS>Atf+SLc?HjnNuNMA$^Bu{H1yswo^d'
        'N{Cux3y0KTN5a4<%Es-9@%z@;2I{2{K=YpCur#(Fqojhx$uO_{LSyT>7G5bmI|=sM*EPKuJj<Fb*~}Kj&%0_8yl~6AR=~Pw+ir1{<p%Y@aV!iD-CcqPBG`Gy'
        'DEsmp!C9YUv_42-=pXp^e&EeJ8@ESqk??^+HGZISNY4bh{M=bB9~9>5GptkTAybE8XQN(tx9qk1#ul6iDvq*iyLt1fdY(Z%8`Uimgy;9_PI!qx)99zse<Q<P'
        'g1xN-DZKLHNK6M);+j!z9oaISLhNFQt`GDbTUJ7h?~R5^*InBSDM89G&W0my+;|-N3s2qP=Bqz@wpTGzlu+;DI=NrY6xzDcbi_m~-Lf$zH!t%JI*rSIOTf-T'
        'S>0sI_9V<)JzLI*g)<kf*15=P9uXu|vp~3e6J+&l$MRC~sIalqi)`AW6(fO<qTfze_A8;hu<*laio1Kq>e&XIT5SJ7>%Z6gSJ$>DJZOf)A}Lg|Ynv$rqZP`f'
        '?<ux(Z$w1OYvh>allDJ0G*s~PN_4Aa+xFx<x5{}`v)FAq9&K56Z5#3n+-~gA?13_?Yl}@1>}ie)yM|@8ZCNxckcqh$sx(0M123@R_?s<XTp|`jA2vDz#s4U~'
        'wuI18wxNx`8&RyT?Lj4)-+qLsa#(W^$jY8=M}~|2iMM?)$ewK?ug4}QJ|8li)<y*8G1SHlpzVc<)w3OKC|d_SCn(*rO&mRmFJbYEvSW)YPai77zGvT*4}5@@'
        '`>~z&(B(k2fxahuwubsELYIa?M$!Jq2@fU0Kq!<K-Lp+hm*hq_c0YHop6v)_gjNqMtx@)DdD-Y?Y<IWoYO-m2WfMw(*S|DT;lvPeKk_#>1b;Wos#1OtAk1+O'
        'iFStzQhqT)lku;^c0us+F5qp~d1Ylh+XcQm<=EHf1l0E2H~b)a!MjIi--+&yws6x#<w%U2o+?Ly>WVTui5n)qJJRA5OK*QV6X2bSa<hSZ#ByFmhOBBH3O|o&'
        'nr)8W$?P(`@lzkTIqlM~5T3iJvjA<2Bz=8SE35NG=387Wx|7VexQ4xyu4s8jW$OfZTN^q^fOl~sY7*j|qomzq-ba+eESYezMc5X_%c~;+6I<op_HfJiDnt|6'
        'X|K94&Tm<y(<yIbYh>xA(%SGeKpn8Zhz0WK!=MH<@N0+2B8hp9xLilA01u8TL7pRpAP&~^&c#?xD(tVNj*gi&Qn6oR^~cVOLqbf_NW}mZ6)ofr?dCzcg3BV5'
        'X?VK`qcz66Ol%49hR&f=sDhmkrI$)Z3OT^P-CB@dDhB6?mcw>>=fW*!o<mu{QN(7b?^R;FEyqb>JV%z6Jw01wdT2VdjPojzB<Exm53GZ@jeI>jM0aVVa^g?E'
        'Bg-(QwKFk{f*TWV<u3%LCH@V4H~4xdmf=h}ddI*xX{2J{8ZZfE@fPE-j8tGMX8enhk_L_O>|1D=WY&tZ7opyXWv-9Oi~hAqjOWLVBk%;cN*@)HAZ$v7k)x*b'
        '%51NRbdZMkWQvlO$A0TE$VH5pCB(ZL<!5Q5Vs8q<0A<HkN|in;c(mJxUK&2HeN@1to=u7z#2^u#<4onSLdG#)`lvKWYJq`cCk!1-8{F3=JOg+x(0cU4(@)Uy'
        'j%j4!*~WD?6xnq%-Dl!gM89@dR%}AL1wrW6QEUY9<{<jDM^CZ(oMGP{-7oqF^|=qS8N7cq_MO^`gFD=`QaSmH_zwgEtAcmhv?nR=%!!*My<<~#V!UH5Zj$uQ'
        'a83n_%#N*1zQ`#6f*Pqxs)~25FnNjcu0*(`s(8WK6aq*_TEyBgZ&T065Hsp4IH!ATjrM~51bJ7MVAU<#Lkjf7csO%Iy)d*`cc?gNc}IEiq~%>}%TYFLPnFV1'
        '%e%5y{a;La@eo9~Sb34?1Kc$T;;v27@=gZytB`lVF^iQ)+r70>IE#D7Exlt?b0KXAx3Yb^UaUMDf3?4So7%o5EnXhZ8|=i9O?y|iEf8WL(Kb=o19h)DEMA_0'
        '?aT?nfKk8cV`nFEhy!q`aK6cYEw|N5aGl^He>>36Mk2vsfl4$dC>>;Wl%1@njJ`O!arbSz^F_=n7{o+Imz@)QlFU4`1$NVfhxpyPdNK2y<l>F+EeZ<x7WBNh'
        'c%ytDkY&J0&ytJBSD?KO+3(xqqT(3_qHj8O0_~uJh6!Q_w1!<<w5WJn&reeEm}Un3B0;>lRY}D=xk@f79vK&OFpw^%q8(HSWDB$H_C<Udi7sInf<rja1-u>z'
        '(~j&IZr3_3GG2nFLdse5d-n3;;u$nB7-C}yjZw^!jCVTVEizsja#?hH<>rjI*m$-V40$eg^ih)W@W3=E5=qH)GR!P|nR79e*hH%!GKb43>UUd+MHT&7Hgda2'
        'gT>Ivnke60iEDe(qNo!JA|B~MX~Y@^wD-az@96PbpP7a2Ik&z)2cAw~cMR0>AH*>%BHqc>cd2Sm#&DC1ck~pQT)d+ib(Zf=T80Vjj$F8<zc{o|Co}I@gmWKY'
        'I29$bsCd^7vIKV5UZ<1D?qKb>y0f;_3`Q=*%%V;5PA-$nJB6-+T?Ed#d#?BNP9b;<5*|KhH2)M6kM<;P=EFj&DM2mlu#}1DGhB9SQcmw~gKDE;fLUCU&M8+L'
        'qa+G<Hcqa*j-<M?xVP9-u~~%UMpG<2L>6u2g4!|SX6jd-v#;JPJof4E@*CZe^J3xQdx0f9$K2S9WZ_}a(vkN;unb9OTx1%IafZff7T!U*ut<2r--gp8zG_KF'
        'T#!0J%_Abo&=D6d51TVe$H9HY!b<>t#$k24KgeR?H5#wEK=Zt9dy9ofu{NTiq`L1V3Gbj?cxPPrOfETsMZX&lFA5&ZS@XE^hdl`QO~JcFfl3A*{23-zvxPi2'
        'Nx;M4F{5aSHxJ)8|1J$nwd8BvsTFVjT_yFycF0n0FLUwlj<mwM7?s$+qPvGemL>lV#~B+BffsrUM4JRWAJ_-|up`{v+ZF?lnh#gvu@?7|fCs0wGlcV4BsBx?'
        'BBf|L;{v_5?G^>g<q$Llk8lDG?KYfU2$F*5uv^Ccc8GYth`GRp*G}XV@Ken?=i(r{S{ytKf(+1)?&u9puGM06umTnOv{MTg3GaG%lOXTwoC`$JwyF&YwO0&0'
        'O4s&SD=paFhiKM8$WpX_?XjUQLR5<g$kq-lAZ^7@d(HFJ>p~b+>j;4@O@X|ddbg++EoF3^qF4fUiC&$-0)}!@e3|gqP=t5N6)R@xkauWdO|``_5q0)xk9k`D'
        'gII>uqdhtMuHcJ<DV+a6nYi+64`S3s!8>RfCd4}yc6@*CqPh=iaQ*{0r@}<0Z;D-AB^II687NM+XgPgiZ`w$#@=@BRd|!mz>F1Mz2d|M$proNzloY%TIai%_'
        'aS>Bg<(zV4I!vGkf+IF_1gE)uPWxw#$ZXMW;e$=F@N5x;3mXP=zDw(rt@vCO(qq1NPVvYjifcOV!d|5<3nS`$qYk{&E@0T%YUKJY!R?)OQQ=cny7MVEopnKc'
        '4X$-|&}%h(k#%8LF?utQ*rU$6Xb3DRaM}Sc=oYPqz&nilM=GdJyKn<^fxkkRE!y%e>wt@cL+v}_V)&M2{JcYmvMr1Bm-9L1#&xghwRMpWIA0p2<EA4nhB*nA'
        '6>bj?cqd#`PJ1315KD_rxZq!VL>jcobzk;C1YC{TXnUruy3~Yr+t+u(#UXolMO@hGM4P?hJDf_A5f>0=$p<M^u#-->;0<BSGGrRMF?-R6$$$&Wav8m0X?qsQ'
        'JKw^=-;K6&p_-2}-y*YoM67h`ZWi^9x1e{3A7G(g@KwA;pm1Ra*FkC3@fI{@GiwYQfui#*bfQJ{!)n6d!p=t4i55k6Vj1>5BPsK{mCZZR!g<2pUXG()CtBFT'
        '#&}}q{34Y$#IKdJ!vu2>h@HRbHfIGV5I|0YlT%+)X2-UK;0|41h);yl(i}lV1);R{Boi$zx>*%TYe&|cSWav)k1DRr7OI9;4|9mN&%UZE8ckH|4A*8(OBCDk'
        'zHLk!4@Is!<<!sW+|h}7Rp-9W%JLtCEzHL2v6D6fX^#$Xi&}Sb2wCPR2ZiYXZf9M>Qc@hLZSJ`->OUy4g%2Q_$_bgc?V5+Dt&K09AW0SH&cfb0>tT7&rOQ~F'
        '_afg!!#ECM!)71oJ1=bJ&x$tdEpg1N#96!cGUzxCfm4;CWZ)tDX}+xN{Q6mtJ92erK@NQaExU}M)pbdwJB_iom2sfwX^$NetWVm?7>mfr7nPmS8|S**D3P&('
        'WTde{TN!s6-EAxrPOD-gOO3tdOt{TnB=gFPMXO=~gC6;kXHXS^(}>ydJQnDl?PiJmZdKvTnyHZO(_&>-AZo#4H;;a-j+{MJG~Z^%cB+CkYNsc++ux?P)DRRJ'
        'p+#dJm!z998Lq_M^OSBH1vkxP9mb!LLx8^((^fMZp}8%Dgo^F8$W@c0^g;uUUToT#d$TAP4dMfYd))(LR!uIAIE7K@*;|IICg*H)_ThO(z?n8PzC`e4X=a=u'
        'pyKdHa%xSoB<F|AU4`b#=|-01#?g;3Ks>X$b~E;2RD^9m@$rk$S)zjj9uqjJ_bBa*3t%4rPKrp=e#Xplq9%Z4Zkt(eKjX-;rs4n?cSim4Gd6%gWrJQ$@L!bV'
        '(&+ppHf=UkS(1w!KRhXXSg9oGXIw~^w(}}RJbQq0c`q2R$O>H4>lc2;Ti;qjx%4%uu60U&Hf$onAIi`8+RS`Rt=R27Ul7I<VrOf9^@CX_pxo8s-WQ>ZwdExn'
        'mh>1Ei{x3iM=w>;c=gx(aFtDFGmVn|@D1N3SJV05V0?Q;4VIggp?9kE5mY+aDVlzYVowpLlTmk!$nqb=D=bRgk#<*}ecdLqI~s%d_N*tJ*zPPza33(*{9|u4'
        'JXhA@2Ov&GgG^+1qKr*wcQn3U>10>Ma#D@glWF**(~bHs!>tm$kh+pgTru@t-J0QKm3CBNaiEVR!^uvDEHQpyg_lH~QCb<3o>5T(COnN&lzh56h~gdkDk?nz'
        '^iB!q3+J8kAKoT+wky)hXt)RGrnAXxKsj47!!Vht66kR@wyl`+WWPxeCY>&MY&%fAlcJF%&^zUJzSGG#*g!U}7;5WqvWm9RhAMTEBH45&zWF<x%r-P1@$Dog'
        'K1!U&hDM!*hSeUA@lI5rGK6Bp&SKi-juI`7yznw=m0Y^wane8|V+Z%pbU4|;J!UcMP9?JyPFBK*FN0!HbTru^5_V;i*|SAlM94<%MKbG-R(b7N`}xi$gD#R='
        'B_qQZ8BKO6;b>l69o`-kB(c2+l2-?n^F^R>^rocC-L)$%P3{7^V?Tyxh_X2MKn0w{IuMGduN23%OJd!Y2`h<pJ#!s?lw&tdYWdL*lU)hwT;I#Oi&@v8w@}Bj'
        '-?N2OBD_Ol1^1EDxb40C>_s-_CT5tbiNyR!L$4BU{sm$WRk>tW`_!E{Dk5F0YP%kLFN)G1705fv9cJ$eZc>3$Kvlg})px~8D<L9-mbll{yh@P>N;Po|sb9_~'
        '2bsqVtT^Ul`Nv>|3Gq&?&>3EFv~~0C*$rgsV$Xt7_kkY4KXco{2c6OQScFT@U`{21OoZ1jbJ#~|WPG*!m9;x+8~A3{mTnz_C78Hs3#4MA9?Iqu;GI%q!_<6}'
        'N`Ns1%YRpjSP0JeY7=Q%N>GZ}t*RKMiSYr~F58owM(z)GU)d>icQY8!NfmuW3D`i&`_{Siuys(_VAGbp3c5T`0=p*qT#U@S)WcTX8;G#=w?vG$<w?uIV^Bu?'
        'uXMJfok!x9{ipj|!fjf&WG9!7DywuAJIf9OPKxC6(m!uHsUlLFgn<p6yh_g#L_xSjRV2D8NI@)xrA!n^z}zQELF}l(U{^wCJ2WYX<sdfNWu0=D&Z+?X;ch_o'
        'XDQnA1cbu^Z-<9kbW{bS+`x;yshb1PkESP(qHX3CYQRBCVr^?ATeQ02ouW0dhPfgivt4qh*1VG{Fpad`4+&kB@NTGuN%EjzVgpELRoK|0;BCX0C>d>gLZV2)'
        'K|kF9%qm7xO<}!kDQ4MxrQ2xh8kItJ%Uq;x;&iTBx`|^+F~12DIG%W{?Y2d9`JUJ}@Kabegj=4)>~Gt7%2r`VJHGGz?RQoM{Z-5<?cR46o28099Xj7(6_@lg'
        '3Gd3+y;w?vWfa$Z+iMs81MjY9;(mNIwok&&ch?RnR|n-`d;*EDZY;qZw&g%UfOMQ??(CsC)I|tek?=0jlc-o1CLF<)hw)KQJe#vnwJ8&Zp_q5l*zOcizmyZF'
        'Xwwx$drHOf&!Gw{hxWv`ngH);<u*%rXEzY{ftb{PpiBrK@Y>=BP1N*3H7<XE=Ts!f1bJ7DfGpx&VqBXNPuNQ9G3%k2<M*PO`@lrxg_?&Dn|z>%d4eL<?PSm0'
        ')Fi4yTT?~6i{7Jl*{nUxfYq$UDc_FVa4krOku^L*vIe^k9$C^=yn??|@grp^OAlilZ^5PPp(&OiyR~q<ONFdsFuBMY9>z2z?xJYjS<kCk8z$=xH;ir1S|z+n'
        '&(1cGfO4(MR_*IdM#Qz<T9Fkz971fB0?VY9Wv3Q?H{QAgk?zW?)u|nOO|nyVAKBfqf_HL;U7gxfwQzN6ugVhHs5QXknJ{rAi)i~|ihC9Fior~lecF@5;Of){'
        'NHz{MZcnkxA|Blwdj+<+*i`TW<ee?6SErU<UXNp6aY1_*8`^}eg6scYGsr)dm*9naTn~4%h4QvtD=fX-INCfJJA3NQuSTtHgIK2#6Lym~uSP8@mx?CGw(mVS'
        'U^Qyp$ijB0`|7TcT8-L+;ZXTNp|bk4IG;3JPdtaQAp5kmxhOp*=nF-*X|ejnpMc7CNU}?thSzsT$;OF8g1q{54G)p0T_~z3yBejPaMu!25#k9nDG1L-T=C9~'
        'hziYQA)dJOKAS*!`;M-XDh@UwD;{;Ix;r#SWqa}v$~n<T!Ta03f>eyE#Ie_;u|3dXda$t~!X&Y!H|#M>vw(MWa#;xPieZAP;GL4`r*7hyX*zWir%WvWL88KJ'
        '(jJX?r*Puz<>o%H0`bqf((r*OA%4JsOCPjS^K&t-JVH4Y1u|=RW6**qJpSuNsV1&9v6z)=;wnlm<vDM*O4pMukFTmS-qChAi7?rqnzV4BY>JGoNswf`%GV^I'
        '2{~jfeGxc&Fd2E5@oZDX02xn$+l{XnNi0e2?M4>F9aAk5Q%4<&k$Bv@gYUrEgWvK}P4or^#QN34)p(Aa)s;NLm+(=yV{N#3$-N_I2?*e=`aNIaUCGOph>w<r'
        'OS;aSbwrtYlF!_&*Sn-C7@lOz*;3g{20v!bHWo%kC<f18WX|GfXS0n$zpmp!k*4&33T!V9y+db-thGIdzFp|DkawbGy)$RA-RS5X)8;P!PMoc_6WdMz8tO#{'
        '&R$YXn=IpHoR}Ma8TZEXs^S?kOOz)P$;i5j7m+dN0oZL7)@3}rm4*WrY=ito;w(3eod_s7WnIThLzzRUM%#}>@5tH8jxh}UxjkuaM<`mfbs(0zBIX@Bi;UBb'
        'w=|gcxD1s!+jZnD(J?7do9$b{<Xy!(gafZC-bqmOuHxAUw~1@#kWBi9M0oA%G9C}LQ?>OJH@!f3m&Q(YS(Nd%CYNI3o!W>=2{WT8<6YQ4T@dk({o)S@O-;2<'
        't4bnsgh(@D?Y|*CW4t}cVN%49=vFM8DpIbbn0Ut+w@Jmjmgqu}VPvOZV4ojD=~tWf6lyw|cqayye+*JsHN2w}uX{Ff^B=f^gbyU8@dN!rdM3i<4_c|^xfEBQ'
        '(VR*EnI*i-UBoY}i)|<3^fFGlTeV@9@I2I8XhV2(-1MPAjP2bdPQ|??nNM+TvZtzp$WHqFi9Zm%;^^Se5fxd(yHtjB2`{7Mr3}j<UnygU`#-+qd6?nvcfM+P'
        '3|XWSL^*_{iFi=eco*oudy+LgHw<di$T5=E#b=k~i9QmpFpfLpKeC2b@*pn}RdzcBts>qvPf6DBXs_5NL9}hUHK3oJ16K*}6jQuPc$wlb@&;TqeUUZ1fS9-2'
        '@s8>L1rKi+G4$cDxHpbh4bQVJ@o$Geg)HGYJNHt<^O$959^R>DyJ~p3QA@Pd4t{dhY74TYIbAds5T}WFoxK_t<vyGUWfgDuiqjXPODHYw3{#N^)#Gr+-5V0C'
        'ikDsu;bMDJ*fT&@74K@}CYgA)UPb)IkUBQ0wm^h~c`@dUF}bAG77TWKp@iYxT<~TQ59XS!f;bJftZR5Da_g$$UDZ%Q7V(JdYA?UBxKlV+6>oFKkr=OkUBv^5'
        'R%SR5yGJ3mxb8T6&gE;V#>yqaS*4D@FXtlGD~TfBMM-fZ2s~TWe;7hWUPi+@o@x_jRHBY|^@H<4v}#)&7a71*d1qkER_*m#v;zty+8PGuHScxz6;g4s?wf_Y'
        'd<25CN{XV%?%57r5bmO^<ee&*6XhLa=_ecSm})vpdB-#?|3RF>(pwztcvmRd*Vb;+0p;ilG7EV@Rql@Jg^-{5Z?klFYM{>A-LVFzq_jJT3o80!BD*@s$E;fz'
        '&O2GW+h~}wct=_dE{TScNNftKcz2C+j!}A^oJ!NPJxk`T?RhqfiMOe;d`JGe%?K=*(r#(B%6Hih!}-z4ja63fY+ht;nxMeAE&K24T|lEqA3pEa5vzCy7$u<$'
        '@4Faf@$ST>dKd3tH<A5R*%Wp1*eP9WRqsX-p-iK_CX08rBzLeBHYk1vZsnOMwaRxe7|9uR_BGi>S-zvGg#+0ra0VSr5z)HaG$wRnZ#%8>U7~yvu@x@v2Fqss'
        'j`JmaKaTrBNolFyja-F>7?J|8EZ|{=4S5j%+*pz{L18vjf{G}6HyuuqDa1nS3EA!WnyZF~PNP%rwz08GpH~eJ)*nyVz|J23xJ*!N>Jgk}OO~yOt>_wFsUwOt'
        'gy9-4Yk0POVsSUlnfn3bUBd$!kE0ItR9V6cfJ_gA^KS64N_e)S<T?Z~&Bk-nCA>i0%#Lr_-*_~ugf|9!$Cr+cNoSDZH-SPTwt7ngShgq~=!U1hL4{j`x;?8y'
        'x-t%mvWRCxhN(`8*dU|AckvWZ0oQai)@<VlS=geW=Cwt%kE5o9cag3}8>LS}qah1hl#ASR8+OwcrGcvXmy~K{39tDftY-DgWHAVM$F5TF7zaJ?#ELqpWE}hg'
        '(LgNcii&q+8Ff{r3d$$N9x5(}H4lRX>63DCjo1yfCKb<Lv72;CIg-{UzC+i__;)Xt9c7eqjiF6aPJ3lL?)~Tb97sQ%Qcgjp{@Fz^d=R9tq!uSz-pRx}I=W4#'
        'l%t!-GEO-OQ77CxNg1a2;>d-Y&MC)s>V$izdfY7Qoq?SS0hxuoqq)o!TnwTawhJDGe3JncS0!wgt=fy`wg;uSIJ#0UL9HR*PB@_*Ug}=JUxmCwc>2nxfUr$K'
        'j>q<@Xy+7yO#!kFO+e8B6+k`kryV|$Hcr7uVN^?zawaLKB^1`iErsKo<J8<9$pEz>iHC8~rYVP*s8z)y`^t7BD2O(#wV3uLpz3MFct)wEwX3ZhvF&IWyZb^*'
        '8#rSYOrP2f2QNPlTZS4X<gtv)DxSkxgW6KYEFw!aZNu8Rz%;`dKglW{uK6HXhzY()F>M;k4_b(JMX5?Pt-YuiM=Y*E8C}K;dDxRRk0FmMvW&+m0ypUaLAsRF'
        '0wy8BQj(TdcQ7IWOl}0omc4JWs(6$oMuGt@7<+}ztqwJj8Y3g?HvU!>4}y@buuQDpz6h$QBleH_xW~su3u<9>R9{G6+iA|LjECtFU2K}~G3YX$$2Hha8IZ|$'
        'QO11A1*SRm9a>2{?SIKy8mX!U+X$$UQc&A$PO$}2h~K#atB!Z=KxC<?wSyxGZHZ26m6j>de`#Y3fs}4pCz!bh8CCH;Cn`0;#ZzUwV-95!9CtyzyBe*iqTO{<'
        '4Z^i}%eoXbyJLH|t6YVoYIb%P_@{94A%5qM>C(3$(+LCxmZY?^Hz3g!qDzCKLqRj4rIVJ$g_ky{r#7o(#cn5570JCj>0~DNj#3H&87#99ugQYlDR<uY=K&Mk'
        'WAIgYPEnW@yQ3Z?#7FP93FwZlA*(U_weWNr7#~j*(=O#meGBcmc^di$RXFznc2nUW%dyyb0}(^75cdwqG%UvXGSP*C&gs0ubM6>lJHtP08p5k|K!DwhxUBrk'
        'MybLfJlq+W%dj}-!Q-ryw5!aNJy$B0WpNCH0D%kHP3y5Ni|H<Tl1l9z+-!~giaEzH!(gaq>kw9W!_<qNg<N(rkgBvS&ag%e*>f>BR!myu3<iKbz0U4Zq=E6N'
        'V>(eYCp|Y*(>6q<j@BR>)dv{eG>Wq}FdiJqAvp^!e&Jwzl#0&1Fb@km1HDLHigYlhA&_4L>9~W{ymC*;va(Y=Htc;5H;d1iu*+Y!Ra^0>s7I(!(!v<Ms)4eI'
        'Szam9!Pwp<b~f0-we75%KS;LE>u6%%kx5vx<HE*sS{BCWN${va3$xL-mW6R4n+$7ad(gReX<=+bf-^}N@|2vVhjARvXtq=!H|?TyS7`-R=6Ysb+wC*vBZg^B'
        'Ys<iO$<n}>Ds;q3ofB`6ZpOC0+On7Jf>3kFvK>Z`q_88U%`Hne<HLJeZpQ5C@F3yyChcZyy8!$!?8|LQk#H`2&AekKM(Fmqa|DIwu1>`v3Osi;5zdNvcW~aA'
        '2lI&6-!NioJL^EyUQ!jryK6Vqsg~@4x8CluiPBW?n4PB#ap3@ND93C6JKF&K@NVq3+1Dn$QLbH5Rj}hQFyb>fy6>qW@$T=ow->x}7mPA>?8;&H3fvw2%4WR|'
        'aep-IZ2Ktnq^ekV*DMLeyL*V7pXlxwZ4vx)0#^7SJ7IQYkH)>TL3<(`&K$CnZOClT9z~~%cz4n*%y`)&^KDk_&Mj2;LE+6mV>uQ4u^jLa6ZVcNaNN@bC-H8x'
        '7FYNVu1GB$Icwjk!Hafx*yvZat`eISSzO}2QN4YRD*zqyVP3RW&T67vLP+G1+oiq6^maC;=hTL0OxjBui)e=*9%juP8)Mcbx<)U_4kDCtH?;d^+BLc#aWL)n'
        'a>FXpowCtp|0+?fu+Lykar01~RJ#jHK-(JIgozx=ZB>t6m*}7tI|t~YzMQpKw%UvuSz~s}Dqo0Yzw>I{%Xs0*1#$80P|9Xo;&7XnP;MxR5iOTd*xg;T-(p#|'
        'T^qaw!hp0yAtH<tDY3W|vn0{3BEE^k=EiS3_!7&aI)Zx1%HyI|%VKjK5}_}K`F2LyQp?iMC2hry95;mZ=Gnor;s1devbHtm<nLcgVO4<?gQGbt=sN7Dy)CvX'
        'bhwk)UT?c2#ip!@c5Q5IESPC`hF(m&IQ)}n>H;34q}qY7XhFR)QHrG6+0k$aydWYqU7<_#@4*-?>^u4*+Of(;Xof7$x<D7d4wI$vZ|6aqPR(_dPLZF*vdQ*t'
        'vU71%Ye}V3T$3gIqv4%bVX_sMjy|aTSaK+->_xB<qw>2$0D(f;qeBfUog&-00<ItD)2>3shR+EVSljH}t#0)~8`p5KuIx}Y)4XzrbO~=AXtDNcV%h1*vtV~9'
        '0!<agl_{w^u=Z4KA;jGX#&45K*%N_znW1os#vqEc>K!7?1}uj_TJ2=#Wtk#d2aC6l%GV9kxMz1c{~T2s!ehu)_#j{*q-U%<!Q9E<ZFXOe?jW=KdJ>pUEO%5W'
        '%-D)E)y+LONd0roEj*((6$P@O9P9;~t%F;>^IcZB*h%%YVq`(KaC19s#~5U41yPH*a@h^vbQWy^KEv|O4%ZRdXOk(i&|%_;g$zzo?Z{-cO#|*eiJz@R86(?<'
        'KM86Bq~0pFA`TT|Vkf799IMQceYyDI$+S!QR*I|*M-+wz4{g1xNv6n>*le$WGi+-rM3$Fq5XqMA(s=?xC=0W^LA4_Cqust{A!ZK`q{2wu?Gn=a5jV7#A!L86'
        '<*gK1?Am-EHAvf|g8+ADdz?Hw+{0{!eViUdQ8EhJnGI_O&k%J<gpEDK@UGMf1mB=q+OYd#wPGu1O$7A%u*8c_l4Thirj2NPi@<mB+lAfYbZSMj*NO99x8*7q'
        'nOZ?eM@;xB=DU2=zftzEgz%^=bCf}{7jHOaXiO48v3G@8tIfh4m8JC=N2`O%AbdudBa34{28SalBC2v-`W8n>EJ8?Ph84Oyx64<KEH-A?eHj?vox@g)EGe9g'
        '#27~fNv6osn5}p>k`@tV`dCa~_Fn^(LYv@q)WVX0cUPkm6<Lw4+h`MhcN;-Y)ay`lkRS_LO1l{o?u89dFa4G(_3CBWFH|}lz!@adN<wi#qT8-E%Slj6^T_YD'
        'gY$L@=+ohEq|d=E?p(3r*g?!TOopScb6IOB;*dlkF*f+M`^yEf<F_a|cF_$QWQAO~n=q~rSvw~n!wNCNYEuo_AqI1G&}QpS+nOA^&FZ<Sj_g*?)P8pvW0s-!'
        '>btaY`WYWJGm~U@yyV%DJ%!CrGn8XY>8#itT@b@_y25lcK3eoHGn9kB+pO4~EJ9{S_9!u(9oe&1!F@n+^B=TL!*k^=et_syE=c?!s(1Bdhdn%LlpxJ6^%St?'
        'pxD{8cR_b#8>}v>@b+{=*CDb*7eGtK=cg%#9d!gda@nCS3}Zamk8S8fU}5u1LCPu8=n6UB-@bXSZfqZtO6pvVrn>CLQZq87XlJFg50ur6?Sm_1CzN3%nq@cE'
        '_L0GBVB+6Ixyx|I5Hd1E#&0TBc4He1NF3X2s>D)dH@4-`MI!iP56xW7*pt>|bz>nnbMzxY<kpo8t0UI!d{Q`1mYsa_4wMBkji7_J!||o1NNr@gA>-_~V&T+M'
        'pfzde>Vo~?_LP^Ff^tuyaX_K2$aZXjg9nd1kx?e46dWD;2urfVN^4R|;UZCC!#6J!DWve6)C2b2*aT}K#VL4Ybz?CJHNe_I(|hB08AoGvVEE6ELWI;&90`B3'
        '9ouCG_M}f)Em-<OBYcj|<c`<oQ?2mR9bH_z;U-(Koecm#g;AxIE!b;TvP5);hzh!vE)UDIo6DmY8Dr@$7E!V7bt+JHbJdV3WVCNHKLxG4sfdc<OYGr26Wf-h'
        'aN>IpUKa$Y!w04ese9}U5D`%kt`)hWK%EV*LQW1@3%DjL<-}PXI!hkce8Hqp-O;ureW26*un~JRsp(QUfedkUdkHpD7I){$(`4D5<pWNMPP^2_Ui$8P$1*&J'
        'n}qlnYPxuKr#!6i9I7x&cPB^Q3F=O!Zc{dK^aPop?kFyGA4n4XGtDhLcS_?21-SG9dQ(XtOEqy2uEu#1FL=D!%3()2J4Ga^nm}I*2WP0~Qk6Mml&!J&U=r<m'
        'w56J$zJRe$rh=UXsB0)ilWor6+`1F4mTqFG18h7s0t||Rb*L_B|3bng#XiXxGJ{BCJ#?JHb_Hx+wG~!XJ3q!-p3V}<g6EjisIPAEw@aGBuqNMNL}v?B2Y>E6'
        'C-5d?$cFLophQ9rh%$#P6QG6nOCcaaODBS@<c0cm!n9gvRj@P=I5q0qQXp&i9CatNz-1jnX1jnbKDJ|Ex{*ZPZXjM7&6E;GyH6&Ok%<NngE+j?A(wOlau>8J'
        '0~dClP159!y~36VyQEujV+D~F+!w(xor8ty%T}sj8Mnp?gQ4muvNEb^1u*OOU2Z8SPDV5<tD>?W`-DGn*g5tqH<@)cMHX_za59Q4+u3C(<!$DKSfz5p;9(us'
        'TlvO5ULJRyk~vwj23UO3Nn{bzk%F6w?F%`{C^GvQTQ3|rZM!gk=_YXf4kJVYYa!j2{VJ*g<-aX#X>j>kX~N>}Y{<L<TgW)gl!VxD>YZpu&`KW~nM%9U-%EEx'
        'A#W=cF(CaGp*>lqunC7x2nHrWm>6>)@dauS3<fXKX8DLA1`3h(hTLwmG*9Q<;dzUrEq?UvUb{P<@%`c@cyF^1F~uzx(EBy>@sIZO#)DU_Sy-_dOiL#?=DH0g'
        'AD^w=eOeKi$+4SL-`pKf{T%<iL+3}pjO(I1%XW~*%eKwu#&`7Z$W9xSm=u%6)|Hmx?9uA`DqTRoZ5(uT64@vgcu<)ShKZ`knjK0y(j=)q+mwp}<nfSgh4(!U'
        'LfwW^LVQl859v8uCgkT>tnfjoLa5KiyrDh%x`qCML5TZ6R_Z^{DuidgTl}Dlnx0E=`5DrwERYw@+e-3#3dO7Kjk&*}stBU>P1f#?;5kiZ0lE}|VeF@>3M9LD'
        'eb<}#EKL3flL)KS4r8s{QQmIz=tYBePaATgdKU(-o;U%jEIZdEEd%ZfWfOmw-3%nv=QC?+kB6KzdneaYu>g5-7$Y&CBRk~2>13}OBLd@{!*KEk=aW1`Yz&Fp'
        '#WaqSw^*p0MQ-@6el3qZm^>fy2m#47fpgvJF1e{_9s%;Mq2V`ES@&GxDX$}77}}e`D;yS|0_1Hi1W~(tIJCY%-X;s!%Y?Ja&lST|qTm?!0^jQyGqcBSk6yYm'
        'GCoIm6;;X*akCErq16dv)FLrn{jxdBfz;j(OmjTy?ikOun=rV4^)=~)2TC7W;1N#@v$5RCcR*1zC6E;vEcqTci@>?zK2DoH<eNpK5MzaVDG#PA`5`n|Qx+B|'
        ';}ecYT3KjzZe3eHLu<wUK3eN|kE&qvL_AH=5E;2*-+|xouCsAM;aWjFIM&4RWpb49y%G@boPg}(vthkoMw$lyYJ${5=Sv{GhU5hpp6L<XY)Q(Z^JF~wGr4nn'
        'ScqSNLuoMD$|#HNz3auHwoMXy)<8f>7K#cEcZSB{F-4dTT{#(J{s|+O)xj|%1<2z#RdKx;;m@}`i}jd+L$;}K;0(gZ*d8F7gh(Z??EL7Eo|xDnKW3VS@*Id2'
        'J_uC^?a`Ds^k;K7_v{GbKTw&5XQ@Jb=D(%q=4t+*7*{?3aw-cXK4*bUaCfwFN=|L|%ENfiU=gj^bI4v=#N5{)2^9NoXX_+{ZeA4em_bzNINS{XTP3czT9a=Z'
        '+N(Ef6S~pbHQ+FUVea_uXmFmoviUBehIh_R%3kn+ys|&p1yV)fJEk<f54$eB_3|Cx?cSj~@jqvw{MwfKT%Lo_bA620&h0tn{Kdc9jI0F0+jF6u=+54P=7o*1'
        'O)Ri{7`@_b`=B7;-BRL39q&QJSh4_Bs#&{P=+`^K3*X>o(6m9E5)}FF$kZuayi6503vV-y)Khc|b~O^;wJ&RUU|3>d!1FCfRl_@(Muv4@&Ytw)p|08%h<E6+'
        'A-l*C1*W<x;hm~)v-;tEf>GSYvk$6-2iYJ((Zq_NHdVrlFIz<eljwEs7I&j~k0+gNv2+SuR3*HNOHNf`WRzF2Z?Ow;!<I-E@kaijVH1key96UV$Gxl?p3TxS'
        '{60uKcM9OymgP~YHav21=#n)&LoOZfM!WZ0j`=F$4en{;_=Bx!l2tr=_!U}m!g?-6iSVGaaeTxyW#?1)#s7dQiM=IW553AV-od0{Rq-N`y&P%rUy*5KBWW7;'
        'My1Jda}QZub%)!IEohm0Q=Z0WL)TTtJH*njD&8s5bXD<Au~^}QT!mG}I~w%54{Y812Ua2B1HozhK*o?hAi?DinyTf4g4}Z`NK~O9@ugphoI?$TAqBmWPbSto'
        '{(kaGu+;BhFVd65Bf@YT6E}#4t$kz&mas=4zd&HUKtjB&iX3X`+3vi-EG&qE3MD%`d#9?b0Aw}q8d<3177t;KtDF}{j1N_6Y=W!8doLrqk(P^Gs|vZrSzi9?'
        '+8#Z-a{2&X<;SYltmYxh3q+vVm-)RBlB?obC^hZX)n8~W;?TtmJ{a$Ge-CBZjkaMA0?Vi0N_A6<RWM1gpYkIh?vC|_;oEn`?WR19_fwS0toR0<vJ&>1?0T{j'
        'T)cCFz^vxkfydTZ0~ICT^vb0^lSd@lt9P^)nR|l-N+8|dy{MBkGrY1Go*3OlnL8W*KO|NF!|0EAnqFn!lvkt(G8tPZP+59~^*Fs^(T2`tmvSaiH7G^Z@;Edl'
        '==ZVQ@ZhY3*z)dM8y2?)EQ_k<rO`FQJcR_FqR?I+VJ&!NG+T{}s^*1GMKOXqQ%w@=9Xq7U>aik8;D0#l6j{#81_Nyl6$C(%md9_=v_!4=k|RsB2lJ9*XXk%6'
        'S<X8IwybI%ke(E7Ll<pVsjX_BA^(ELwZZn)#k@S!7_bfe?UcNVdGL);NkAIjH4@9)DjJk&FXO5nbS;mUVD}u!UD^}mRxK|xq3uO>{3)uc=GpTjkZCjt?SR!J'
        '(nHi<V5kuBnVYQVF*fbM(eSSeUe@yt!St(~cgi+h<-AikR(MWXc-Qj|*1W5rcd~n11-&e5cqj2`OwZDVRmD3|;U=;>auDltF)p@e5EoS_NSZ`lXm*@kI4pPp'
        '?69iB5BNp9>f2g6i+CGRI;bMvm9&`^6YrSlm+~_xNo87Hf`9_9%((aGJFdHB?({pZdysagt~}YR!gWN~uzW|XXuK@rUG3lRpzfi^o#QkvwK>{>hz7QNP(9jB'
        '(ypj@o0V)-Q59p$GCbFz^z~b&S$$m&+umR@VIY@PlNNIb2x~Y>#iSfkwsBkBbCbRJyG7UTA6ljd74F@XsWHI`URa_S{=%rC=HXRZcMrUzMpIQKy9-ZUfjGQ@'
        '(YWHx5|U`iK78b53Sr+)s&j?S;&!9b(x07G>ub<5!E8V6*tj$)mrd@=jx0q1+MrN6_rWnCT!&=Asel$`P!O(lHpj}K-YYl@V%QFg`w)7R+dN-=sG$Nv4Btyq'
        '5DrHjteGR}zbcc0?K+lZ>sJHnr>r1chneO^v2HK6PIv(xDlvO1=S|_at3kBv#?}!4T?;SgCWM{XqLGjd^tQ9Wo}}Uz;ndc1R#MWqcLkbXc1t#I8mo<=;J!nq'
        'v_#doRk%S(jeGxd?t-K#;}+-oz}vzQh0>QnUt6<?vfL@B3&B+s^oWteX!8pQ*P-s&6r<K;=f5Bk+#wJ%%%@B=tL?ZPgKo6mh2Rc0UE%$ZspljYC`s*KvrG?0'
        'vWR^UnvSB}@gflK+1?sP5{K%@qN8uNlaB-7zAl70h~avc;VPGQ#z3f#$@8H-Czpo)n1K}^a}%O}cH)iU(cLY^XOocCko{U>8uO!IA(khy+r)9lhUv%5y9dao'
        '(mrN0cKhzA$aY&>DJdYg^_9XM$Wh5^Kx5l`lZ#RHVz)No9mWyoNpkiO3fYj9f(p$0XpkCu=Edx#x78-hLl8MayQ^2#xnmemc8|^M?3K<Z%Ho{OFtDjDVW2f7'
        'so093Ug5Yl>@0y^8A+Oiao@AsZh=fwHCWvcCX~e5+7#9965AP7qU;{Yl%lH6k)<_EZR~Y7Rh&E9U(DK^8?J{9!vyHXN>A~vUSr+vnC@1;>qQmkjt>5_ICrdW'
        '&Q9!+zc7)Vr?L~UhGer9f{Gow@3%f5awhP@_BLqeP9eM7V3*L&f7y(UaReR1po%v?wr9J?)r`&f)<cnrd;MeeVr_;nWZ0-f)6H1Ctvx%w&C3sZu~JWg$~8mA'
        'u~TD@vKNb-e{|i*wyml<=SekTBH9$mLAGK$V&h<koeHf(w_+nS#i4fDsR8d!ED~Z5cdNBM>goSgD>g&LO96wvTgJt^6^mUPTGmu{LDst!%fPo+gh9#en#&XL'
        'eK%r}5@VZ1j?EWx3ihKw@fw@aoOB}=QC&wdSm^@DM(mMvww|&*9>cWMQ^W51wjT13>R_Gc!mWZA70a;dM(jcLzZ$W2mZQ99=<L?+em7zd>EZ82>_L$7Zp3~a'
        'Iv+mp_mA!|^eTRkqVR6R9;|s+8}{Vz_HM&|?GW<r!XEUdvsQOhD=d(A012}Tdu)`({#<i&AHX>k0Fr{JMkz1jqh?_CV2@IX8LC3i$>4xx(j`>~b_*?12oHr7'
        'W&|X#hMo5+8nAaANq+>Kvrcy^^kn7AA7%UX445Xu!^?OS^lGTLnqc~X{+CsDdr%En8`mS)gT7~%PAI!+d6jHC$C<j>1&7<Do@BdgW4@~X>#-01F~%b#tRd|j'
        'avTEWWCQkkR}$j!bm2!i_Ff-V;qHWyXX!2jd@28S+DtoAtjd^IsVVGqN$`iWdGG3;(KHd>2<t$7Wan=ll0tYeK?gUL>b0SA3Gu?$nX<M@a#Dqbl?31JC7@2+'
        'PpgC8bN4bn_V(hV%pt8>mP3SXOJ?_~de;Y=hZusfxuvA4cSQM8@1o(ht)<Jf)J9_gtG2ScgRFfKM-KoZM-+e0lRX<f`sGGXgV)w{J15;P)=#6yhR0fP1mNE6'
        'L&B1w*eR1kOTE?iR#^$n$EX#iTh_Es%SF^43`;ny-z=DR0|K(SI;@Yn=)F=^YP9-^CLN-20q@8uA#a(u6mm`l&u(z>SQ70uu+%lhvm?b3x(>}sHWb0Lqdw*E'
        '$+TZ7xT7heT_9W$*$e9Du>0<X^^7A%V2ESbEd;*f36fEae>D`ZqQn&T%55pL9n2Rxb6)rv4~9U7t!6{KrrkR{tjx#>HaQgeE~|GZ{Y;on>GmCj#v9DJWlF5-'
        '-N_Cty2r%QRlhqWV8st&6<+x6?9Ln0qrF?q&t4(3gm+Y$PJDNiE6ir>iRCs07Uzbk`=A!*pRt?@07+5F_9V-W2-56nv#}zn8lHha8<yGgLBPD~#U7=RQ&6!%'
        'Goh$RIKEZv(;V#04d={O?8$+3*6_C1msAn2<xw2r?bs7)vWVx08LyqnxbGB2Ud7(pEUJiiz40O#cDt{autnM0d7)?3i?u<9MR8;G2u<rL$aKIGhEjM<svEmo'
        '_KPZBL=X6VI(AUKS)L7?CtT0m&Vir3*>Z|apOV?c@d$4jm-0SGregL2hITkUt9aLDrxR%vH?gq5cnR+w+fy2atKO63*o`1HKbk`JDwLh^sh2RDv&c2<CwN)S'
        'u#LobUu9K5?1n&UV+C?t72VnTZOH%Fl4%7AxvYJ{W5{ASB*5!#$`XYR25oT{$98is;lcIc2vo^<4tp%a^hAN%gzp;IJBj`*%q_bH^w~M~o0HrmCy}^Augw+^'
        '+@_T$3KOIEq1&Ukb+6*pfp)0Rjiz6do+utWHqz2)fr)t8A?`?Yzsum?Z$I?Hco|MxX(RZAI5ZVOhDD<NM8MV{<}MvkPBeeNk_~-}q=yv<VpWy!s?GYr6$V#@'
        '8brSApdaGSG%7xj14R+9(DX+<1~<;mhf#W>@Z>-jtx|XwnH7|>sB^)lB*LwW4lPgF)fbDAd~mN&UM4xDk8Ux!)=9Kzhib*M86fPsr7bO26g#oPBq@z<fo#zh'
        '`hUf?pHg7WG*QJH<|>@AZBEpij--mWr7Tg-9q##zxf7c&5m(m`v?a>dk@L|%2bjk2n2Hr2vlU+W?(EGQ^Rv<0G(<U4sHTkK*sEDx+LK0MR`AYrH}^p&_1V5-'
        '7WB?wP6dNZx?MvuYg5uzwHvWKW##5A>2@ynk@()=P3#aQJ-4?~6YbtARTM|Vj#<THakin)OEzTC1;*PGgKAZ(+3mNIbVWgjm1%wq;iptlTwVWFqxPEjoCM!4'
        '@c@Sj6g8jSeCXpwErH{l77PfvF?bci+k8B$GDX><4C)6}Jk_YZ3bLgq%H|%TYIvKizjQ>o%5FuMHW9=|S`zukw$};UyPJKfm;AfKi<%|8SCGe`&c~g$R<)VD'
        'M0j7vRTz|sG(A~3c0GuHyO3nm0N6S2eqhfw(aZD>w@X`?>abvtrgx+9=?Uedg3%Phdl7y)bkv(G>~g)!bY<-Dhm1ulX1^4Cv}eo0Wz~TR;4l`-d#>_=cM#me'
        '$cYa7q3+$I<wnQUvEycFvPX-W)VA=%8s&7079RJAAY>(TMdG`!x6ZfU9jSt;;4Kn+l>J%Kn-O>018h28*4Z`$CEvrU&aKD>Z60}YHVN@3&$>VRy`hlo&YsNQ'
        '-)?tsoI3}7JE}FUlg+Xri_=0SCT2K@YJWSDko^d=-q(pAb+IG#k=l26U$kRibyGj&vE>VMyND@4<Mn!_mY}YM3JNwivLM}!J)B5ZGZsYT2P4MU{)M&OA!a^?'
        '=kU_ECiW156`w;CRx|cw$osZGIoP?)V%^abWV)dowWPCJca$Z#N5Y$bZkUG0id%d}Y%2F-wqjAhHf(Eb*|GzDm8ywDTw|(&SXHF+$(7zFB@<tlHztIus`Yww'
        'HJc)d0uvMxup<zo$g<p}yjPQ|%N^r#mhzQHz{2dt3A3oqtGy;{*E<pIHei$TIk}de?wBnR4`7!J2Y6^j@0e}p6zp=;SM8IqdPXUx(F{Rpb8<;E^UCF9V_a&%'
        '#P<gRuZnW{6ogY|Z~F)`U!W~O!XY)GK!DE5<m4D>FhN^(Sgv&B1bgUt>Ca-4S(Qs8h1-r6cx>4Vm!R#CNP%+~=j}Q?GMehUj`*=aB6!EqU-ezn&<xg5^=SL4'
        '{Mq;-tu(&zWIM**p;py;-He%4>-D4$sLx^6D}#k>d-Q&R{+MjO9t8xeH3&Q$;S3nv%I0e<jdZ+*RdL8sY9|hKw&k(rN*|BS<5ZVr_w^#<4?!v?$`H^Pf{%Mt'
        '-_lKBN?*tW9Tt~Oc3)9;Vm52f(C@Ho=_U;RF|-TkBcEjRbtFCGaNTq6sw{^{)DA6}h%zO2fajkR9G7sSrXjc^K`GoUkC)FHTM=%I120C|d*ulmj!5VOYLU7L'
        'OtWlV=yXo^*SUlf3}M?%B9CS}<E+-Jtv)ES>>>M|6tsjBB@g#QKs5bT*?P63ONWER{om|M)+mOm;sT~CDZ3(juLrZ4C7n3vSC(|*kXE{s6Q{JR_?(<D8?Ps5'
        'v_!Bc>$VByj+P&@EO(ZVx@T#Ef2OvD51OO#gX&uP0J^ErkIAj0nx8oo+oG5Ee8x$xgWpj+ZWrm61fJTn+@!0tW#MJ_<ahV#yk^yEy+RUKWf_i>4K`*rmXR(g'
        'Om{7^<*0hCPMOt_(nc_4!W%Mb5N9hshg!x}$_m9j$hfCO!d7VVu7DaC!mH-0Q~txy3{V9+Xx~ktwk;h>vE_~_R1>z<YdDGQrDC9FYh@zk96gNcr5^k6OY3UW'
        'uhJ^}e>yw29qV%II=_pq5+D$GCf73r$fa+Ej@2*>NQxnMjO4=ap83s9mbAFX=Gu`Vx9tAwud2Nc<lva&K=bOh;Y>#a5%UFwNn#(&Ly~QjOSopBrhSM!$+oRr'
        'OTxDHk!vdiEHLM$Sffj;>*w8d37wnwvv)6a8p`TQ$}h|#@`jO>)3tN8uk7N=a>?Z3dx?S+%f*CC*}1{In-(V*G#ES55}Fg1Hsy6S0A(OKdEv`;09abCZodUz'
        '1=Ds7?RFhBX~fP+aSv@?ZddP>;pD^G)3w>Pxt@tCjB980mJ*RuqdjPWc%Y`OuHDZ6#VhG{Vrt>FLn_SzYzJq-kI$767o#Uzq;|Bs@ETn?jqdJZXSyhTuBX7c'
        'AD^qCTmvPAT9cNv&y~nqmbI(DXWOj{Osov#P)NJU=EvuH3NJ1q>bHIHxn>-**#JCwdtDn{|6ZGux&&+oKKaM#+FT{a*=AQJ{1{yi<Mriq#fpNM-`?$gQk|m+'
        '1dm-?T@S~kAFu17JANUyQ}^h~Ejblg<;NO?IY>PP>CQRoF@J5kUC&t_;R~Z^e0Cb7FQjVui&<xRCerE`*i6-T6u}nl<E2Hx9mmR-*vNPPXi&&2E68@-?Ca~g'
        'dJ$>%iDQX7VZY+&P7aPaNhS5do`pb={5~dHV!1mI?6O^g3f1CKv;(SN`5`t3Y5&JOuZ8KQoiNd+Ut}IBK<8Cm75iw*`At#x8l`&CFa2O>)D<naGsCJw?4kd&'
        '6-8OT13ddsXsl`GNp^4^I(zu=@=tiTb(bi3cMi~dU17#G5Rvrhy^$?lwKx`8FH!oTDHfSfMi^`x)XwM3C6h*=j9<<6jD7D~O$w-e8y7h5#+STe-|cB&Hey$1'
        '3<dHCTZX)LER(tddA$V2vbIclY>CV>$(U8~=&_s>Mav;6zI@-e7cwi1*X%rw1;-<ZMgFkICM5oTd2JM3g1i&-nizxzzDQSadn4>)ddv*_!FT~9LnEB<8amG8'
        ')zwE+bD>;S$C)_g20=?~wnlkSm2UM7dn(%kd7fuiY4#$uOM^U!_E+No8=uajvvmqin~IJ%rfg-UwNyQ(tXzAM_z%cK31&MQ=^rg>jK`cY)BT$4pSoKDEiMa7'
        'wvQf1*I_28sxrKZFEkS5QAT9z$LQz)RZA>@($)+^Z@evKPf_@ZGYRmbB!{CmY#QYaG>hzkh{KwOc^s_!K-9?;M#8+yZU70Tw#U7xM;6WtoIeN>Vg6k;FGoTY'
        'wgFqFE}dvX$|;cpww!&U<xb`Ci<UbykuF;9l(ChcyAY-w;+UX2v+2%hY~hQjkNAaIG=1SV$j@@M@;nQz&+J<J0?(-yk4ejIiLXT)A`Z3J6Xe}eb?c=t-i=-A'
        'S5;!Ub6eRfoenUJRmEO2!X{P21o7U?Fzs+lvt(5mZ~Ih=vO@@mATlwHuTh560bvTtbDwKmN-S4SL&}*>H-ewBiENMdyEheUf=3d~E@a5qKh-ouY?jTY3=zjX'
        '!l{=#dN^iU9XxIDa7;MMQI+YnJ4@6nF2UNA>y^0R=x_wPQywaIxOmuzZQrb(A=ds6b%?!PousC(l`e(EM51v(lOS(=^h9Kk%;ho|+m$cniO6V3n&0KPzXsD3'
        'kqbcueyHj}bxic%+c`ACA=QQpv?)`>fv{Sh2p=61#6=TDk)DXmW%odxH}tRqTS=0!(+zyeKI5IDx#Xd+9zIQKw(>;8fu=u^e7+0Ce>@S5Wr{rKnD@1EnIaBh'
        'F3S^vezTLJlIde;|EMS8b2{0NB_c7WO93)`=M$DC0)_ryF4D=3_+W|PY~zJ6IB18I&EYzR1+b@KUmBJpf;4Ojr3^}sDElSOK`cLx2xuxF(IA2RV2EIZSsKy0'
        'bx1$NE9=zG`kXfV2S0@Eo9ror;M=6_5YSl!a`EKswu<&#`uk&u;A7*zN97o^bVQuE(B+8Wh(cfh0eBxA5ri3`>m=sqE!b{(A}FiPt-A(kr}CF4q9yFbq|}tG'
        'a_ivxZU3Vsv&FZttmTSuR-jco|E8Q3$~%|IPa)l@id0c~O)+`L287Avozrx~b5z^6ov{yQ(fozmpge2Y>hpB8eL=_dFVLK7@0bv8)BKD0;R5l12$-Qn+^*@A'
        '*4?yhZ%m&omFSAaJCUsQ#V-Xr`S3t;Z}NtTtEew6Dz|PoT4tGPa+eGgiSSbJ(0ADIvPS{Tp{$+MFSMWi!j%=8)Yje9s8Obx*aOfQWRiQiZw52e<XD3-0p7j&'
        'R#JG*Pxw56Tw@tVT$Py4PFMEL@qP?q?v(@Lo*b;u+`S+o%9Oh61gvL<$tHD`onhtrIF%(O*G*cCW{d2EJ#B}}LTG!>#Y`CKrLKexXmL;mkX0u+J7%T$I1(kG'
        'QP)U(-Y*xWl(9roJ(tI>Hl1@>dot|Ii>}oU95RA9hV+tOQG^y`2=O6XBs`bR|8z*ulx$CMLH1LJ?2tIck*y91yD{D(idHG~t~(?uY$ltfALV3;#K|E1(;~qO'
        'L-s8@p|nBJB2kEU#*So2>q93jzbtLIBV%aMH4=wI<4=zSM=#sxNHZBlPiHA>v@=Ts7;aMPRU^S^#!GQ*hmbiY?1ce!vd7i!Ia4dA?jk8E62M{ry~q}cM)4T7'
        'Qg*U5bdAJm#@pA;8hGk(ex+SFwR$8f)jU{z8njT>Jrajb!2I(t2W)PE2&tH5kHj(WZWY5qj|O{qI8?V!trB(yW@caGJ2ITD5~F&$7=h1eWI3EgLzTU#Hj<tx'
        'y%8reW>&)<^;i?t9kaUf7ySn%Jg4g}Sa%ZLrN?}a>5n-2Lno>`*bnA(_NZr@>bm0qb*k%*{M#JX9syiY%^j1tyZ=R54SO?kO4^RR(%{XU4IQm)3cJ^%N@<;)'
        't{OpKft<^vgX-?n(kMG6GEGV-sfc3e%Hv8cpY1wW`O;f5^7tb5c)7EEUq^`Sk*%^8_6}x;65ibfd$p;_>?zE74rcGh^rVz`wr~Q9Z7myq8d0E*CDC?4Pg9M0'
        'F8jG=WV$7A&)Cal5FmT*fr>E6-h~Uw8*CU|WtbfMgeSyfVvC4^UNbupL<R9`IK<R7?of0$P}mW~3PK~ffo8Ryb^}g&&PvNG^xl?AVmL6GWTC#ZRi$Ikw~f#C'
        '{r#DnYAclbZtWm;P1q$E?Vxolgd)GWHJ6(If~l{_G7O}QH<ahHt_07)t+u=T&e=IWqe(YW$@!i@5~f3;4PVj+2%@UVtOuUkH$X{bAADOrR$5)7Cx9~pW42PH'
        'V*;l$$5hCJxOYU9*Ut)+=5~th4SNk4S4ZExchaL>YBH}5&t`N#Y`WxZ);^Ryjr5RK(g}A!Ij=EItsKBOK)&TCuj%)ok>2j7;Sbdn#>5mwK<316D_>NO34{`e'
        '>?4nO+K1>Xt?sU-)M<4bxzW?onmg){jtO!uy`qZ{<u1eOXevzjH!g;PO@`Io1NPoQp5H1iiuWsq++<c=We>h=)gyQ`iqR~`A{G~eX7I*4i<sAgO!S+*6t;I@'
        '+z}wpz_vH=Rg}a*`Cs`^G|l*(u%)rdtUCL%JckH%FQQvnb;o$U8CGY1d3cD6A(egS&P~Z@s?0Ju1<20n?6GrnHBKD*tIBgZ!py2WrRy%w#7P!DN3+LxkEy_u'
        'CW#~Bom|~f@-|W3X=1v<>OM1WlDAWaiSQ2T3b9<g;doCj*%S8G7Mhg@_Q()TQ0MXHh43F+zH*gvyR99*s9Eebx>N26w><(nIHwkc>CSP<lT@;+8892!0sh?!'
        'I<sK{GJl_9=bhzWknUEcr{}O9D~tr0$^E6w6z7`R^8Bz(t=+wfR(L7Slw5!2^~M*5jBDoc5jajeCgD<1IVtX`M@<IP)%ZD>j;e8#@eubz4q<I6cRMH&wo=p#'
        '7PZdk-uG}d;eTcJL{$Sl8N@5R!#N)#CcEN1j@(6Irl^J_5J<-4{NJc*27AbY>x+?#99MwccIAZ5&VG))qvTE4a-a8h&TGZ0*~X1w)sWx5vc)wZwCkF2z=phs'
        '7seIYYKJq{Z`%mBbIO{)W<sI)Q{JN}2e6g+S>H>ljvjthu6Y<5#T;)Ihq@-u5ouu#BuNZ8f(7bvl4-8`7Oi1?Cc{OH3GAqGWm)`sPD6V!cGXRwc0#@wkd`4w'
        'u&J{iTx2}Qy*M|mOH9~~?Z#xd?drF6je&6yijg2UJ%ep1bi3O#-y=}UBL46?yVf+mwRz2p4Ax^t($MBKIfF&i>YS5T><&4DwNpRJEPG)}dMoprv}nQ`f`*w5'
        'WB+y5pqn6ILkZX>(-76KP-Ga}8*e{KO&v@}PzPHIAnVN|o1RN*))2O^U)X;l4K%69DQx4ZF)+-`qil@Rn!+N;X^cPZA=^2W$=RK9-X@%b-KWuy)t6)x<$*oc'
        '!%xcYKmx2ZlT(jX`JxG7Ix3D)x^obFjAENwyJPgnoW#oX;iElaMbn++ZL?tFI3O+8Gu;-R;hU=Lm^9rHO)N}D&82--P9P;JO!r30sNri>(^h-nuH-R7&R;8H'
        '?w+y{RgMXV5rXn;3(tF4LA{<M>~!|r$O^@6K(8oIEJ7fAbnUvLTGmM>Conx>oFOI%ch}0lNk?Y>TyVt#Hap6cc9r1kB46k~8T}G4CL1J@mzfUF6+=Fzl1#ci'
        'CD+T|VHYq}#m(Jedskw*dlQ8mzSi{F5(~1T<$xs4tkUN^AUzXPN70+C2pfiKyKi3h=Cz?Z!b(I2g0R2s`B<y{JlG-@sHx8*<fJ;n3OV(5gCY*QCOg7>02xaj'
        'uOJf@KgZ~Y;v~aqSRqwO7&#w4ZVD)kiVC2!r5hP!GGrNdd*f;eJK6%`nn!igg2pR9uE_c82`8`l>%k_u#;=(NmZW>~6Kj<rbaY!8@}#If?uzR*evNj#fgp|9'
        'TZ3f^U2~-k#0R<4MUG!1TVwVNt+(m)R4mpUVbLiU-3}RR_8MgHT(y^mL#S=!Zv<L;RP(KAYjLW{ZXbQPrO9dQDNA{cTWvo?PK@`tNFFXA6UEA3hnL347`j`6'
        '<0Vt*&<MB7GqK);dh?2&>~brHuD!5{Jt%PYGKS7ie%G*PpxY*v<ft`J;pOq<V^4j{i`?dP*xh`zlM-vt`U2`KaCR1nMW)c%=90YE5y6_oY^S-`G)Qc-&!#}z'
        'Cap@+A#utsUU|Z&YSHPCIPS3Ji*^G&X)P*>?v%zhEfU9cj|t+A{?VCCcN}?_@vLB5zS!eHG<?CZ#V-(>YUY?Qj{V=|8l1RxCFP{%(uRO!rtp1+UDUjFGt?%<'
        '&20)fC8E0v@Anb$j8Fs(5Fw9hp~_~k<D4|A2Q$m0lffz7{u#-JA4)>Eg`r4~#8#}PK;6C2D>PLMcJwxMQF^ONBY?B~wj9V1U&a2MP$xkh8Z=TE3?AC2lb|kt'
        'EPiF=6TDI$*xZz&4)J(Jcb6&lDH7EU&t~!-)Y7X$b@pMIf7qXA(Fz9ELYQxFskb#Yh3RYufnxEZZ2{@n8k>h+z#^z%I@g{Bl)D7ImXsBsb7$N|I9S=$>8otM'
        '!?UA-BUV_#ImB0uIVz~U=+@U$w9A5X>2e<)GuE)lS{9l^Uuc^>2Ke$xO^21w-eq>!J)Uie>AYMxb=Q@RjVfMf?x3w)V6NLQVyh&HaxE6ErR(Is*=3<XD`yGj'
        'j>d<TfXkW!y;n)mlGu*fL}h`>Z)doL?a1C}ex?caN)p?ly@UfNidrK(41c(k+j!eG7qIiu3~6&5<#LzE?o^kybaXkm)_}pBeaj+sbcSRz9+l#CX;MZPe6G^%'
        'ANH!WBC%a@)gK!P^Sv&0basnkq1xCd6%yO|n5VaD_p1~cazZfWK#CME7{HP=x&u_;8IR+w5_W+*7<rod;P|Bdb&HDYijq63T$VTDu=V9vhyjG0eGihJ>uwt>'
        '&%5Jf<c>qK#mF5>smgPw!JMxiGjvOR&SWcJH0qZA=o+2u+%enbdK9sRFJ_|g3yv*)0pL^{$8tt661iyOrWI@VD@?dNTzUn0Q+Mak<m&F;m-vq9*iI0FU(M|d'
        'yAge<=rG$wdQmAuiI+?_IR$}C)Ancx9Wsl3-j7I*>MHA<J^9T&19?}!rN<%ioVar4ANES)X+%GzoDuh$)+p0WC`2zX{)X<_{@cv9S8SQ2*pu71@5d9>l}^$<'
        'w~5`NN*&$C7&nz~(m7RU8aRplEh^q*tHPCC5w(1dH{p1XBB-!JUkcZKt{F&+BCyRNpcq6QQI%1Gat?B`+;3HsPhuo@ns(o7hV)6;!$i(XB~oCI`<wfCvyBsL'
        '0t)dW^XuSNnCoKdDBGOwr$WiT2$|`1wLMAeS|IeIN{pdE4pB#&@GNy~q&)vR+XVP$FMP8d@6AP;euy4KW)7J{lG!E(qF5F>IlpaG9borD|1}UwGKvg0u}3ws'
        'OF`vbQHPrxqn1~O-9R)#2yos<LqF*z+#x&iL~cXSHi_oV1>G0KR*DX>%b-8NDDmA@+9cq)$v%#~@9WgcH#u39SH1~sc|eecma)iqlLC~7zqi|<6Nhd0O{}}M'
        'kp`f{O%h4Cfuo77h`Q`Gpjo|GfXlYXuVfQDAHkQ{T4v92lh6(>gwlaX_@q?N1xNzAlYM5Bn?!aOvQ=^bycb31*QMyfRzO$T&&q$xult-0y`oJ{1tBZiBn(f5'
        'BzzJQTv2z_>QQkWeS#FFMZ$n=f`nzPOW1c++}$xyc=ku!w<a}mWgP%}3__hp-R%VNS<WZJO<Ixw@6bq9z9>K_^*K<tw8zM{nQn57{Fq@UC)4Q4AU=8!!WWXZ'
        '_&g#_U(j#)3oxgeI##X3U5J%*A~EC_9yBjJR<zwc<Sxm&*Hd@uoX4UhX!tFVDDOck6XM-5sS?%Mqf7S;BYd(mvh0;OSrc9euiJVzm|CF{i^?XkQ_fY}Br>8G'
        'Le?TzK=~vHKLgVet^ZbSpomeWs(T84nJ1IWUXV()DOac`C9AueGGw$#tsjZI?!`Y?UEVt*<~X+Sojr=d9+^EMVRiCwJ*m@VDesE7I}sPFshgnL(yJ$)4n^H1'
        'V1;MOmA7iF_6Q~W@=jtFpiMKrWmHV^&USjjYv3cto)NGNgiy&1y<2&!wqMLrqk|yWb?N(AZ;^Ken}vZly5eI@vJPz68JIw{D`O+lv)Io&{^IV4Cu8#Cdx)+B'
        '^M;1uuaPavRrZ06i(^S*lxdJDOY)9ilW)W@Z+}5nvI%lRJC77hFFU_?J#s>;5e(iA(3-Fa70KNZFGxk8ZB%JD@vlNK9`HmEob4rhOwD5N3}f1&KqgMwM^THu'
        '3)n&k>8A9g$$Btb2<<nvo8_Ekk^Nv~!r1#}x17vhIhZ}@HP>L)c2|;|GC3mqleH$ZCpqR~??^_cs?p$aNwQLcNF3B&Bp2a9lLcXS!o0|WFyz4mpYZdpOV4JH'
        '0^W5H<ostxR)~(bIOLZuI+Lqf$xtc8am!kX&2^fk3--1nM+NZi1XPwL*rP46L^X6uYB+o9gP*h6W1r|mc*pvxqUsPPq&r6JYU8Wo?2aKH)AxGzjD{~P2vKR;'
        '(ia2L{7ko%FYubG=a|D+m<2SUJfAsVN>g|DRyPUaY?Dhw7D43Ieo0XsnlZRFEJbxs3tJZL+yA7;mWl00HCcKhdnWp=1u|&2>q+oA$FCPb6!cB<62Hw&+cOzE'
        'RdokycurrLj|?xdwy)iF$x~BTJj?=9Qh7_%4U$onD6V~WyV?VQYdMpTR>l1F!OFUF<T0;!##M}pse?G+Y)oKTy7m))SqF7j;doh5iPG$PU}cuswb?amJh=8W'
        'ZPUmuqE5RuyRsJId8Qk@D6ea#x*gvO1nQ-&uJ*(m^d`qG=MPp_Bvh#B>|rs~(xugveh<1v+^`eI2dgWIMQp~S=TBBw_O3y@D9LYGdtEWx;oEBizppgAVhJs{'
        'c(JmUBHgYTJ%!y(5<rSdBKG<7Wx#-!7T6=ruGCUh7w^$Mr_HW~MuqOLTGm$AgY))pR@cu1)M>-K=hjy3bR}UsHS(9o8@{SPgmebX!4-URy0*|GvQdbeD{HGO'
        'eh1p8@y?8)y{-e1UTQ$tH$Cj~y4prVTXRKz5wzEp7;F#t;ly}JtE-(JI1w5o5BtmeV|Aqk*{#WCZ;$@5x&j~UU{gIGR0Py{{5N&uuvTU76IxDJWR89iXXv7;'
        'ChP%?$x*K16uU+e#*vC1(5O@L9ilY4VlYU|!)?Ql`&=_G34ddJaKRj2J88Ni>g*-IFntw&c9hfA{<`NpGaK7SKPA1J_R=NV!Ol(Mr92mmPM+@AUsb;7M3@r0'
        'W2o*lzMf*)mQCUm@)4dbqw(31kiJm2<>z5(c_!QHGn7+h9y5aY&^kKNovjA=Z^%S|Q0&V0dQ2%^zE=jC_R52*>VB}0-LHF3>T9^o;5%_%O5O}06NnpKf81JV'
        'nq42%%5%TQ9K>=ewbulIo=5wlMJy@rtD(cdxYyeZuBceLhW5agP1N$^EiZ2d#tb6c4Guvr_w9_l0*Ev4;R=;zhOB$UYX4|{?U4>Ll4;YmM}EdHJao?yZ<D68'
        '_0-$aI;GfIv2=%s+-V%7znfA_;%(DNilxI~XL~&Z_pnzStRa@YbchiKg;=R6nvPwl5qIU*QyD-!?DZ?ID8zc9dAd`C|03#O=bWA(H92QV)KSyIAt0j18!Cbr'
        'zLnD`3OcNTMTQWgO`@EN7^#>fRc9XwZ5-q7x>tq$WIV%K5DvVjR4ty4>_f7WI`L-vXIea+*9B8i_trtV5{M1HFs&s%4*(~LIz-xy{^^UB-XWPfJH&hY0i%&U'
        'Cv7ox6vuTY(9SM);eS2zyDNkEL}RA<ob9%_y5bqTK2iv>XreP(r@)VLoj0fL<m%XcGu?e~J0VN1j?plWD7J+iye&2qYRmu^F?##OSyY_|#Fg+un^%@x9f<70'
        '(ref&B}vsC!gO9tU2{1`ebK!8Q@n^euqOO^zie@gx@Y2+Xd2%E9(J_B*um~LJ&9rv`;eWwbarFlB8U`8=TQ~BJNqMEd=fFyr6W7-NJzShAWj8xg9LV9j;eos'
        '`dQ_v9)22MPu-&{tnRekmghc%$=Mwfbyw%aDWEMp#(l(RGiiGECFCz;Zsm(PY5jtRYmZP)wRkLicX#XzrLyz<;r{9x-l6Us!Se20<b&AivyU96$S&IzK(5K~'
        'zo>eNw@B=$$h&hW-b~+#&GrgAYEZ}(t}07n?}69K51WE_qS#7k=i)dNb+?so$UNesy?cr5(3jf}8&KjKvpLy2rXL8kh!*%1RX09s?24T+Z1t+7NaQ`vVzLbZ'
        'm0yisu(X{Te_}>a?qk%;V^4OQtF}Go%y4<C^X^0aX}PkW(Q1Wh=)w|94>{@o5p~SoLNu8rBpU|2NuWwQu2>o{#4fgI+h>7ic?WkF(|TKxX$EID-BpFyojj?6'
        'zOy6R-!C~q(RZ9m2HGs!8Vez5lD<0(_ZEAXajoDL=Ce!o&RGQeSR^EJ2_<<KY)6dV|CM)L+v4tUzaTW_o!=8G<K#!_sTip6>{e`vT8p|X9Qs^z5sP$C0B{IM'
        'G<@B0)oSj}4%&=g0h4Tc0^GqGq2IOhA#ry51DsY|_TLS`WK3Q3D?>X3y5T0tJ6pvJjP+Lx&<-PiL|_*HhCS9UQ<3alzy##~i2HD0k$1Lp*elo2D2^S>FQwh('
        '+aX>cZ`73?Vs_dBjAgnbf{HeAYXbtMcyY4Y`&d?o7}|4AMC4HHX(LHRQC3Oc-Ou_>Ce@wVOP17*K9WGyR(fy5XtN<<aL=jNDf<j>x+u;Xy78X6)>KN}-P$0F'
        'Vvm)bQ)PGBOXmpo*s(NY>R>)2ffvCY8}HDrcr&>nor+VxSD8e7ERCN%vF8ufpE;uPMHj-dQ5>^%!xvd?@i_`4ec>w2Uziliv&yYL&rsVJL|p#@%&8KOiSY0@'
        '+Z7oVjdJUX!0TQO>e-2TkJOm`5(Ky#P(lM^a7QMd939XT;oXIlyH>BvK*;EU5Xi4$(=D+l<HF?cZj<0W?{@Wvy<@t!2$)h7sJnOXCI#y5p~_jKy3ZXGs0YX('
        '4liY%WbEjBrLNrj5@gN^6&Epju70{|SDj(ZVFw$dfuz1$sh;KZlk5n!lMl`Oq87>6q3px0PLZng#1@)Du|4;U-9R;lu?}?xft{@5A$4`Ul6)9@`I9URvn{f-'
        '#*m`Xs@BzIC@T<Vd@n9qbRFbc<n&C=-yTM{`mB(Ik^PDVCk;v0F{ZJ-J0%{f4<RQ^)(1sE<iPEm-X!cgUGW(B5?`vNb<9XPhS4NbyJYOVUapZN1y-n1T4yJT'
        'z=@V4%Ue$Gyv(S(?LucVY3k^jvcm?2I2Q%PE)89jo$XH~WJlzb?Sr;%AmyM@ejiN!5Oy#;_G>Wvjvusj@dANUNf-K%blr@0$KgXroaE~=kFlQw3`~R%gx%p$'
        '{~_!e_T<!II(F*iM_f0&EG-e07G=dmb8P{0KFVx!l!P6Hfwq(x#vxg@O2*EP!!9|*iB+4{)@52ioXt#4E9)?8UTDH>m&jF_Cyp%(6VrM63j7VanQc#9#jq!F'
        '&Q#U~6;Ib~Zz65U*1WfJv{eL~peQm&1a6^1agGXze(EHeN`mfg&{IM>*J0T1K^KG_KeMLj?ll1-dHCEEU;1;^=mc@cva0e$`N8Dqj$yj>izu0?vOAfd=M47b'
        'BApoSXhWDF?x=FB?TbR!{z$jYAiEP@tE#d?H%c@$g}r}_E2}9iB%_^!&=66Vse<chIS-c$%Jb+_V%K?pAYlRGo2h0>><DYJg~xy=c`HS+bmW4<_t8I8Qddq1'
        '=7^+_6;_^>RchT8cwU1aHun{<NinFbfW1gbvWL<o(Y+}+*TP4igjdz_hL*khay0>Q+Q0?JU{ChH;!824$H2|*j_!Z8Psnvg{?S#w$$+y#f^M6F@0n`;>foDo'
        ')0Xp{wqE6#0R$ER*JGF9t)?aC90%c>_9$mr080x5@F4ZJi%{k+XegMzE8^|K{>J<?z}l{lo*gscko~WAVq{oJ&gworT<ODucKSrJOzpc^XrZ~_YVSnNq&>7<'
        'qB)xGU7k9?%U#9~+jecIMJlA=@v_VxM&w|33h76@dXW{dcf(7S`NLFk(6wwpElVdXx4}?5xdeFAb^I_=tm07$NENbffHg$O#61$bs2gC1J4QL>2HX6y9KS{~'
        '840XlP;(85=I-&ZGJP1T5FtWBsCUWq;n5lgQG!nF`K!7C_6iYlzriO|-2jUqiGioRpf$xT(}yb}AfS0fx1cLvIcD)P7--0Q`M^pa#^Oo6S>@=WI66KTbRgZq'
        'w#4q}e5DT)B9q;#NZ4nR6WB<{yq7cwTB&9FFw93ph)ZT<&&n%7{CxEM97BIY&0u$(^d74+o@39Z$S&XInMF-u@0nOt4PlSvWF?9HKFT84jZ2VbiOdpe>lahP'
        'xA$+2VWqB)t+OIIG+h1$GW)Yha7|uM{i5Z19?jL~{(~7ne2&+x&z)A&J8?|@n7Hm}9i4{QqcdURx}&^pvU4Y1cLv#=NVa-?0pV10$23pe%t+EZu|*GdnOw(&'
        'FreGwcPz41f@PaNC3<FdW8=bghO|5_EVFHI*}4<h+373}*CQK>+#MKQ=^!MsJ2AaeTZaK4`#B=jU0FX3u=fUPiR<EL=R~y?ea;8l-k=m$o>mCi&v<Z3YWB(i'
        'f-pH^SF21oIVHKx!Ii-qk|@wF*?(m<dnNe3kq~jYnMMs?K@@f&$b%32adHk{shYL@*M+Zp3iMdb2n5?RI;2WqsNpMOujXp|#4093PVk%BvyF$j?)K$1e6_=j'
        'q5naRZ`<WNE9JxwA_Qw7x9?rXoEY4&yI679^j$Q)Voo5glM7U?v5VqX1PA3L=-~?2D9MzQ&P-+y4wi}xIYDcG8IGbVcU;?+xk63~F<E$-4Y_`pzPgCn<vH=q'
        '&#-c2AVN9P^Gq~7d<`rsoEoa<Kgx`g%1z8X>V4nn*7Ox~5u-(-#&>=1$~d8qq)~o?hJ9O*SIUXKtQn0SfekwhUnwWBz_|SllY||Hub7jJ+c|Iz?FlSZj$g}b'
        '$P3e+_WF)Be$510*eYP})KEknZ<PTYTmFlST3eOVS1>$R$Mcl;Rp7^A1%T#%!M{}|o%HTWrle-0<CEi8u(Q3OY-rc+$zS7F0&+OPxg#OyqA+^|(QNwsw5T%J'
        'hkZB?(L^*9S$9t$4FcJf-(!PE9Z{kmk_EJT`kGmZVAllQTO$fI?SUy-eIHc@dl$V&1?+ADqM^7u1M|d_R5!gA$=z+125Fu+6~ve8xo>o0yi<Wy{h}SArsu3('
        '$9U)Dwh8f0$se^o`buki_9i&MJ1g84ad#MzO0(>h)iCyi<y4DDOY;q);)x1EhCh2YiD<XGByY#fhz!0N?-V7jOSDlZGCiW-V&#mzi7@xk*z!&=nH{(cJ8|h%'
        '_D!&8GW{%2DMKZk+@*6t0K7K^o<w-*qjlnfH|OtPh8${9gV>V}IX$*@Wl`H+rE|g-S=0{(sL;Gf>qNkLo1I0-DeFOO^|~5f_8<qbF?s7fxzjPoaN<Kz+O>55'
        '!Gm$*OU5U8JDx{6lI%AfJ?OHD&x!nN3~Og}DlbBG<FOvYcJwlA)5!n39>bE}Mn3>{)tvPd7IKf@w&XqA>i@?z(G!+M%3Ahxi8X`ecyu|3aqW7LzquxO!9sGG'
        'qfR$r=S?#zq3C4dS6()!C<Kf{4q$;|iB-69Fx8$3XH=N}5ePD}9>HduHteg20IK#(P&3UGH_`#!v}dCF?5GAr{rl(YYhLd6nt2P>S2={uG!zGn6+L}0O{D6T'
        'grw7r{rvIcn&{M^1-gFF5`CD#q5-jOb(CF8xn{6*ZP@kon4{gX{^OdUGT9bqN>fVJt_co0m8H;-Z<IsWlhG@;=U9@NAAv9;`B0@YgHg7L1eT@d3qRkUM>v&r'
        'j!0;DMbVL>j5paV1}fcT%PFmjv1@m>r>c09yA2^KST`uif%YV5MoH`5N&u8?!uGRaKZ)(M*1f`cDeDmVcE$~?URe}RJXljEdv|2i!ei~|8p$3it?F|>!j#n='
        '{kP>Qt!)L_ouWV%Z+EhjPT$1Ql~BKE_Lw%=<IpsG!NA2YK%6S}n7TSd##k8f8pqw1HMu*c@{Gy+cijWAW_lg2@=hWdF%)l2t*`4kd|1jMf*&_znb;;R9nw3&'
        'ERJYyq6yl@pSLBuWu#Oc@o1IZhW}*mM9ZI5c8MbJ$|i~yLFE$@xo<Cgbp+W|K=G-Bet8N>PU!5Sq3_XX&*cbn;V#%J*wQGL5Gp%VI%H2)oVCR87L`zpq92EC'
        'a>0F9>>XExj-+Al#Qp|etJ54>m8d4eC_PE`uK2JJt`|u|l@Z0ZCKGEz)W9xaTI5|I58JNXAOYtCc}ENZ)W}7VdX(IqZBxZIp+XD8o9E#txPPE)NEjb#l-%7N'
        'F;$sRYztuT9_!O~vDr^TaV{4j#}Uz9Dl(zCP_1k`Fm(+3$Y8Zk@PZ|xB{FHUMJ5#AJvm9zclHu7|FNId@v_K>VuEG?Cm!z+hUD+=ae0!y3zav4&mD685K@e2'
        '#Bjp}!x?*)6%-dD6Rc0n1XVFCk#HGtk0G>};=T^8pyFc};Cz(1TLoPJGpAm3QZb1-Txa?Rdz1VfXv#Y=*sZT5`8ymn>?SNKdnm+8Do&8h_JT+6uM#kC?-f+u'
        '*!zaQ2i<kS2xK{!J+Af>=GlRCv|fGw)yt&}6dPLHc`Rv<Roc6gD1T}1Ds7n5Als6#-SX*;#UKcvw-dMRKT(Dh2PUUz-6BnRO&cf(%Zt!m-kT|hv`5Rw5I$xV'
        'Xm>AhOUgZQE)I)d6p*Foj;s1bWx|X<Ifm{|sCP_sTLy|#DoE{LOt8nZJz+w<llUz>&r#ze6PLa~bgJoNjcA!W5sYLD>~%HC;hn-OS4gp)Z0ur@R&9tjsuqgt'
        '9o5--Q8_<V+-8O0o<eo@IQT#+Ri>gt_D)=gBv~w9=v=xd+M#!X;Tz^N();4xj<pP;5F;It`djSiN-{_tGo>v|v>i!gmtWJLVawaz1~#`u-t9o#od+sOU>B$!'
        'WD$Lf&07;g8p{$icH*?Ha9u~MGW@wryLe#YI=hlI@6t_v$&y$uN~487`*qi_&g%nu!Fe*ahvx^?6-I&HBwlr+*eSnvVmcxjyc8kOO_4RIgMq9bT9)7Z9`#51'
        'U!4nLnbx2V6meA)AS5m2PoU0a2BCNftVDJ8_YGoQB-8>jHL5EYu?=w2W6zHZ&y6Pw)X`#}U7*EyF3D1{%Uz?6*WO(Z%XI9W5uKdBybEX-r~^A8`AAIuqpqGf'
        '%JvqjL-TI8tO81Mm#7ZOBV$4$`}azwh3W=o>_AOJ1|v&U$A<iBD0Z!iM0EsJV*a*$eC%xbLUr9;IVgWatFl<^a<;sY6xrU29DXoe@LQVE)1@Xc-BJEGuQKLa'
        'oNxFOT95{caTiA>)jnbP+rA3QmZ8N)h)+}OkqcPGu{ZLmbS1aDhnI$?92LA$Y~oZfrxs=V#Em$53p7#jU{T5K>d~z_F$Xo-bV3kYzpK=y`ff|dQ|%LgfDo_B'
        '$t?9D+b53AV3WSPI|)-&QN`O3Gt1<YQ<?nijXhP9&iaXC(N+DTDq$kKV-9cqB3x$HQ5+*druyz^DxLDXvuPoGA%Kg|L)7#I7ni>Pa;oKHl6Yu~Mn>M6m}xZy'
        '@8B4zg6Fu3`B+&iY~dVs_Xq`H)FJ~=48YZ4hakh|^qR=(*prZNmB(VTw1YEyk!_z6?0xQ_$T0TR4-;8Iy-xo-+N05YTb1q#4B9l&qw<MDg4cdey8&L?ybBh}'
        'V`qAOiMMA2i@^}k?WK$rr~cDbz1bp_>MW^tpiA#Sulm{@SeB6cZOiEzZ8;4=c+p$vT3n)k3e^pz(~!Cs#V==t9Rma2O5#Lzjrg)wU}a9p&x2{l$Z<MXI%ZPL'
        'Exva(F`*r^DGm)SnfgguD}b-mB8TA3$<kWUUR-=2!t*VWdCkBJIfwW!?ZHS{S}Q8lR1bs*h25&P#<ce}u1a$SVi~xjU|V<T(pwRja2tqAK7Q`fTv5ejb`YkB'
        ')EzvP-h^=F3wK9dMu^U*j9ika{S*K;^27`hTzf<9v{PWKW<l#{X`*yf91cUvOo0T2i9W&8SJ!3=ikMOjfQq&=WYbGQ#(1X0mCK)`m7)wk216p2J?(i}DR|)Q'
        'kFRR)<8ESpVY|AWm6v$}#VL}YWViN>TWimo<Q&D`*(_;?-B=xEouHnNc&G7ZH=54aW61FeI5`CvClNZQr?4CASd=&RI(jQ+5*SCCK%-!E&5Jb09xS4Zpfjw8'
        'hpKoU^%#nvtI7?Fn!y9)4N>k1B0(r0yK0#54#+~IIFga=WWPKUr@Hu+M|>zBt>v-3s(#UoFazrj>AF9d?Q=xi)YF|ZJ|<#2T1dkeZiM)Sq%D0h8O_hMTKNK-'
        'sYVY6Z1wjv84;O2>>YpWO6y+$#_{?#-J75)Rqbtm`Py^JVqb|d)#Lh`XQ?(lbv@Kg3|sk{OS&jukaZJ)>_F&)0n2?dn4a4XCcDuQ?%=WPd8o39;bOZ$KuWGV'
        'kv-`<10{uK2758~7Vb7X0qp2uaE%dUP~j#C#LsL5ay}M;*_`4V)H|Rs3$3ZLiOx1fdlXE=t{e+rMA6MA1e8jJ#6UE`?H#f`aC~|7XRzuL>t@?%Z?bEml53RU'
        '`S3mqGwf3q-ON%WpFgl{^^&BlE;GezEqe5?Wal1|-B#6vhu_+&<R;4|!iXVrYyrSUV|X+tNzd7@laqJ3M!UwP3(Eu-Ion%6f_RGitGL=G?7V~{!ZYAgQnj!Y'
        '_<0+>4;J5e?7I91iJ7aNZ`j~P7V%R-Mi)2h66Bm6wMiVK`UydVDw`m<fno~?esalm*#xVTn-|FdF9N`M3}0lI8TK3P;hQgV&JL(<nuiKxE}I28R~9W^F}v>P'
        'lU%;&$Eefag6Y1e3l%|?d3DTkJlMo*Xl1quIRtj~`8L;E72<f@Jo6f{AQs8g6xbo>QoI~TM22d%xf*VbRh3QLsh-djFSiA@G-a0X#BEYvaA2t{V#5p`PdK{m'
        'u5XzjMb?)VSql62X1*%X+=T*{Mq$9^j=82?q9MJg#IuaC?+X*#om6V!y@x|a)m?ONz@83jomEmDCLC|ZVD?!xA9reuUuM`t=je1w920Zu7o`X*<Kz&nJLjy&'
        'Y_^}=x<mFycy^J-FPsSJ3qf0c9*34MD7E^G;#8SO>+|o~mNh(&%huGP2CwJ7ic5q-4u$Mq&an%xY(`Hjk=>`B2{^LEv<)pKrHAiaoP9|Gj8pAn;Ig~}JMu9u'
        'uUUqm>Z(T!I)XRU@PDUVT(~7jCaBqVO}5~?>n$fA$5v)P3NyvEpNLir2aOD<!A9B-etpG;c?MDPW)9_st&~$?T0>K8XjJIw?DH5Zv6l`Xf7w+Ri;tV?h6{;8'
        '5p3K!iDI#F5mOd+GJ96{XKAr<*(>c|zN)Ugu&zcNNQ(k%;9J}4B#naag!HS$v1ht3HqMrPf|bc)?{6&Qq&ypi*V#|uZO?LEY}~1t;KjyOr?d^+RJfY-A?gGr'
        'KXWK<>zliDU1tD8fsnc4o8d=Z=O)QHJDNhM*g^>vStL1EI<zxy6O~t8l5@6D8g2+A8eVU;7Hu`NP}WAIAqT}I={ZCbhJx5>u5d|u?xe;{*P@>p7?7ma;vTG$'
        'e@IWpeWYC%D$XQ97Xa(7Sn?`l$<RT}cugx0TF_x9#}3-b&}D*R3@o9auwPs7b<IAP9pb|90PdZs&FxvPG$EeX+MsE+b$FizPZdqXYi%n*bDUWIA&8eL`SKoC'
        '{M}{aey5)9P8>zmHgWIWDk|q>SL-O-#JzVRNWRYAa?%u>+ub89*W9&nRqSX>fOLqeZNjs*NS?Y3QP!?p69;HE;oZF!y*EYPolxQ=@9?@q@e=(|cOtqb5lB;H'
        'TdZyC1i8@5Vz1V2&MnWa@r%CuTu3^}yHlxE{h}IS(sx0L=Z<M@;fvgl_=R^gePKb!O2JmX7<<+)sJ8Zu*;H-EG`-3aiGVk(7!J1Gt*8=-H%+VN<PI$o122D|'
        'I2->?SDajWMe8CmtJ{h*DLF!ZX&+ApHTU!4QjueBNhmC9Xe!AhK_QTu+b^UZwJ28Z<f2?1un3L406w?fF8jBX4SU`gUb{{~cEEn_y<cnwcf|`;>ux~)>3|*0'
        'xdqs=w_et`coU|71Ku^3Av+`hfT-r(tyE-(1VD)#=fUb&WQBwQZvrL;{<gBG;ngpiF;>I|={pyvj<#>$i<C2nklmCAHPU2<gqJ?r1|RTCbRA=YQz9~WvQ=^y'
        '`p<w3HihU(Fm|s)(hab7{E7zu0@${6-2iJy{;IrYaWB4IF($T752~~%)9S7323V$TP+aya?dfw>m^sUk9TFrTVyLk15ku1ju!pMNRRBx=3y_RaN>?2cXXC~S'
        'F&UtrK6vG5k@$xTU_0%)kxt}&I<y)j8a5m|=74W@EVk_0yaEB<j|D~cztSRzn#?WpwJ1XFM6WEgb}xaKQn}lgblDDeA<xYaPZ?)|vbk=OdCAC8N($kTFKjJM'
        'hY#~W*-H>I1!3_Ys((GUPE9_JDAHmFUuI`SEh?MqaT}gC*V9dyGPw&oxJQAERCmqUL~Pk}X81Bnm$PhtJyM91l!FbpUTzJX?^V%q7v~8gZ|vxXvPD9+Tfnn|'
        'Y!CT-lbAa;#4iWLsb+M}T#sc{^_%j8NzEMtb;ENqTYL`pNMBe)^B0DL@~l#;UkpaSuY|3tQX<G+uu6V8xjeppH-+h3ka5|KvnA}x6470UUN9W72zFYb-$8jG'
        'Vy6}o?81VPlm`M88P8UyCOcFWU4jV|g5Mr4UL0kDNS@ekUu4V8h)GpQV4lVHh2TG4$^~%`(vvQTLz3Rg)*vIGVwBDMFS7EyWXo$~bkVu}f%%Q}J*4Vm8_M79'
        'p>ERoz#Ixr+MU1x#62jA;=G_l;&l&%uJO$sF`W;YjA3>YcM1yjjZcLG$4{PZdoz~tA^KPmS6;fb6b>?waWS146j^KIL+G$!T)z}PxLFyILnyvG&z9|hzv~f8'
        'JOi;w+XFjSLB|Bbin1}n?vh{Jf;K0pyb>>aAZv_}5Nc%w@dgpdxt`qyOR(~?qJ`#2-8%eKD$?}ef;M}7viI|8D{J=TN3R>tZ()A(5-0aJ+Yy_vx~xqPchhH;'
        'rUxWGbdyEi>nL3hg;NB@MI-IuxA{kWVY^#KphLHjtc<X?-G0wO?pWCk7^^R^18vc8gqWp|bwByafMGH#>2+sy2&x8b2N_8j9`3wRkUBZkl!H`8`$+Z8VGw8P'
        '3EToK^Z<fM7<aS7UaAM|KCG!SUHBNAH#5?>xOCLRlkS4NnZ$3P-o0nAdr8?H-jY3%#BoRW#T3oiwefvAMUFPILc;b;Qp73O$YU>YjgO#ws^;z&M``AcBDB{P'
        'CbGd6<3S)y+(Uw9f5hDbqX68o1Ab0cPfenebvyM^)i1gZrp@7$nmb(%$KbU!S^XT}u_SXRE9eZRJ2QgyQL{EPhfl-L)dzN9*;XXo3AHuV&oM*j?wUvi<@)FL'
        'h|UxostRp;lRysHmyaCSr>g>TC;+G}hQ50{$Ue)=%Oc(qMsuRPvTS(m9zsV7I~nTR?$K7gmUlH(oTf#E44-p0hDgjSO|^kt7<ugPXY8RG*V$RmFhEOQ3790T'
        'V?FZP%vjzQzXj_~W4a$)$E#o`8myGLbcySTG;f0@5Z<jJaa|#;1~vhPsY+Z|BNUfyb+*^{y)djl_pUBrclTV#GB5}PcP&zrIJBenl(jZ5GBRvr7MZ@-B7t2Y'
        '_Ym?9bf1z$cE>#9vcj|xIol$c=+GPz+1<z664<%M9g(^rf@@n*7P8~5^rVjJ2WE}zZq(ZcWCv~3(H)}pk!4^#LYmoe&GwqEah<(%6qpP$>n@G!a06vhQy5!S'
        'iR-|Po#D3Os3r{$9WTfgUo+W#-(0}%v}8?W=b^$tQNy)yZyi&r=dNPthG#Yy>aARuEb~e3t^~!-!M`vgA!B2I73MH?LqO90z-YssP4Yg*ehiu})}zUA#*-A!'
        '=;b6^xZy>m&|zxtgz+Zm^P%ENHUn={^xVBHb*Ku7dzf98E>@RDak53?yiabYi<PV`Lv6m0rhPzI6$9E8I~TC3XL|FH1dDi*x4b~<hPaP_Wf0xDB=*HISNp&o'
        '$%;T|KOE1A>ec|SM00zesG6^C9aR$A-P#T$F?WEObGW*vuBmjAqb6VybDQr|WtHq!0~JZPi`JAo;&@1GL(pxCv^zLkW^hUPfp)L|!~g3A^M3b-KmYpMFMs^y'
        'w_pAS^nUm6|NP6JezpJqcYpfjumAGv@8-As-M{|j-+%k%FaP}OAO7_(fBg0T@G1Y>-~WX_{Do}daQ}Dz_RC*?`SZX3J&63>pML$zfB7GO_~-xn_g_8#^?&DI'
        '{_U>(?w|OYc>kJz^1nF4SN`+or~R)#{l~9={lkC!@~40Oqy71BfBoOTu0Q&hU;py!Uw`@S*FXN@fBs+pP=EUK&qw;@x8HvK^S}MZFX-RVuFQY_Kd)A(Rs'
    ),
    'instances/I003/003_sample_medium_1_instance.json': (
        'c-rk<UCU<4RlOJd4?|y@P`kb>e?joV3vWb*v1cxVNoJVoNF)Se48%y32nh)xArYb?=%AoTOqf5T(>-&Qzu;QuJ@xi;>RE49>6I7ue00B0pXZ!9b*k20d+)XP'
        '`RZ@}#v5-u`{11yA3Xcq8(-xQ`0;n~=ih($Gk$vi-9LQyg+2SN>j!@PAdDZx@q_g2;paa%KY#W+Z$7_V>G|zdp5I>K`R&=C-=6t-y8R*F{!ngzsJB0~+aJtb'
        'e!7goE`zYkDC{x}yNtsw1F_3U>@pO)jKyEZ;;-{@8H>M+#b3taFJtkSvG~ha{ADcuGM3=R=k?o{r}g6fFF*gI@sQuU9P;)%@4frta<~8gfd4N(VE*>C<8Pk5'
        '_tyJwees<a@4SBt2=C#~xj*6;Z}P9Qd;Rkl@N>BN`OBA||M<;^mGZeaqWkR4rw1nBQ@i=}`MdAF|Mus<^wx`aZZ7}0kZwM~XJ5h3ufKYH^d}D=^-sQbS$XQ)'
        '*>8T`%dZC$U(f3ML4H5pf8DD3deoN>_uuzXeLv~Tr~B_G_4TYTFD5U^?-%)fFNR-CeZT5QFQzZZ+i&9gpTP;#{mTIWLgX35^AGa-roS&{FvuA+uTK!l{TZUZ'
        'h491>((WR(_{12pID^~;mh>62m`BqSne`b`*~NjPPjI)ExIUUZLw#Zh>J)lATHC#g&ph=wz1v(-{7g=ze_~CBBu<g_ApHIyvX^HFyIYepQRFG&COYum<ihqE'
        '9=$q4kq^}8O@w>;d6xY%c)7W}MoC}Q8RQ9?wvkz#KyHoT<QY;EXSmtl4}a(<diM6`KX~!hm!7}#<`>_3@&4y|if6CB_b>nTAAj}9Uwq@$H-7Q*`~UpOM}PM5'
        '&wupmUw!B0KmGjUpMUe!kN@=5_y6|e55M#B`~UjtN8hyk70a)F`VXJ}@ZbLP>)*iPFaPqxSKs^T%Rm3_r(gf&Cm;RwuYdKUmp}UjKK%G6-+lSBZ+-IN-@N+p'
        '2QR<<^_M^X_QMrE{Q*z&@*n^H<8S@!({Fv}<Bxvu$-n>P)!+RRXM6UVzwlnK40jy)o6q0<;(K2JnR<IkX8LCXp*d*FNK+0nLh_MH3NBYyatpOyu;U;cSZkr?'
        '5Pb}-Ht&bi#D_y%bupSH{I$zhN^$T8T)y~R%{w1b$TeNo!@&)3NXWrBoYG40c0EgZFzqo1j0BgdR?V(wsi*b!A;y|gC_a`@ucv9Jf%Y*bv*yf~RIj&m*lA8p'
        '_P&&yo#h%zi`RqfyzyY>F>ldg^BCRrAb;{1Oj~uy)zol{*FzrWIA8)(jR6;nt(M`Khe-}Cv=js8uvo=xU!Rqo)9gcTHRI-Z!QqgHX->nZ<uv&2@@p7EJvX6i'
        '!6F`{<ID`lJj`uzcyujQJa5Zom|K6&t&624XSi*ju(+<r*m<7dOLd_(hxOU6GwUB_HYbY-%d)nXF|y%W=kmosl6TFT4>i?x9kf5^w&I9}#TA<y7pH%i*;23u'
        '@O(l_=5o6plFv&y{8cEf;pzBcdVD#TXR%<on5Aef<#au$ui=Q>;mN8Mm+X4XInNle^WHqxRf$(S^8lil9~ZGFJr)GEl&@*Wsd<ee!&Wx|E&C|qYxF4)D2h33'
        'CxIfN<cPBXNm>lJC4nLd``$HdM;;bZRVd;!wvfkPyW;AVh@2>bbGXbWgoChvqCgSARls9RKBbE76a|RjhPc#AiH_Ha3PiAGF259pR4j#J8EeZIY@BuvA@*5J'
        'TEdcuIo47wRD~h6a*9&{0F;bHp)jO1-|(nBFai+a1%w#r0`M7kglUc#zrYatthIX#!6<!bKxXVl%v&BuP#?aD3+IA)Pc7G6?-2w8NEPFET=?Flm=uE4gc(aQ'
        'XN!i@gnI<Rr6Nv*4T2r*VjDo!pA+jVt^}CE3>O<P^+XVunh2=EE`rs-nG}Fv-G_$T@-4t#R*4`rV5l%lFiauZaPKFC01!ClLc;=^Dj@{;TfAi)X*?=R1Zgn>'
        'e_>Mq)82)wAjH#TC76r=D~HFH6oy#fU~_ai8Zb?}mi|c)nPY=(9ODJ<JUkdnSDU4%326czF!ol)&DNk$1v6CuCbZMog{3NT0>fYq6X~o4Ab1n7k`oS!*nl2Z'
        '!ipp(nB@|HKBa)5jL>tElR|cbabq9CKm>&=vB0?3MmPl^R7(n2u#(8M93~e78?4C5O#r#2Vl3W(PHC`wC$OaAi#_1CVLzGz7Ti$u1}bH^vsS9&CS;GPd2kDu'
        '&^VHue1h14+!dDtbQVcf3cv*$0LCxV5=X^U@U#M<5?e9hJW(+fe2%;K0Z$zdRWp_89G*-Cj{%biYLKu+fE9|V)TEFFyQ&<hZ@5MZ5?KIrKxA0VmQyzGC9+^$'
        'ri@LDgVXqg9?3~A<Vv__k9CuaWGCPX5eV%7bJ*@xL5rv91fpU%FrZZd3%-mw2OX{$R~`I;6ITMLdBMfN`C&u-R>bo)tW2E}TQd&70U$vD&%-lu4f`cU_z(pc'
        'Is#TYrxKeThBj6MnENI$1^16t1$qH1hSNF4Rj?;%DIK?s^8<sZ$}#W?QxcYl_uv_DtfF>!uqO>q-+^P{uEworkM0GoQ2+#3O|d9Q!IfZnDmE1ia2d~YF8riG'
        'q<{itI#i(HnAW7&iQ`{`Ibf?{0ak?}n9+neD<njQyHXf}d4gTTw#MmVE|RKXx&goN$YA=5A}a6&U>jjM@NXGs>;w?3?1Eha_X8eE9_juAQE~7}z&)_4n&rFm'
        'oJ2+8M*$>Zg<%<ki?(qup2(bOk>CJ;(&4#EW&-k3@qO|)fUlGIfi;RH=nwNYu<FiBz+xLmgvW@D?=>%}fCd=H<^tKOLJv?R^PDeNz(GxVHb6u;(^eX`IG$3C'
        'I~k7~_?QJOZ0(Ks4Q>%Opdt#0Nhf;Y4guBRT(Hi?6nvO7SOi=cFoNBn0w%FyKf4E)l@v$82e&fJU^onOQ<Q`}8}|UR0T9VKOG-kTNOOrBu6Gb~G7{L72D=aq'
        'OTG+VRc9nvUi6V`!kVnZTI`Gj%c~^=0fMaxPBRjCOP;g_CLX5SOGW~R%A%)%2MB9M!hi?%S0%Bb`!CUisDx+bu!%s+yksOTWWcJ!zpf<HfPyEAbK!|IelobX'
        '9Z=k1H$BgX|DFI8%pQj1xJ~NF2Tnl2wOVDQ2j-*7&<WQLEqQU=DI;{8(+nhqr$%Qnf&EH)f;|t=hU3{7iWn)(2``Cc4A!Y)Fz_E0z$6EF!EOTN!gHxIbOQTV'
        'i3{)`8$f0VcAW?VM-J{<PPi@nGsY{<^$c&oGIq9Me}NB`ot)@R@MIS6v~@7UZ+IqQO*G;fOp?H$e7b%>ES|iOSeO_15*!R*<#|D2a5u{7fzxboW-yzuGr-HF'
        '2nrS=10?wE@I)j*sp((_@SL#TOa^3g=KjFKC#;V?b|)yn1MJoS_yD60lAypq0TtnBV7Y<l$bc;T3*ZL~FpdC0lXL}yz2Jt-GDA&G#!_%M;7L4Da3RXTN{AVI'
        '6>A9=(GS7LldXUiIog9t+i4^IKHv-dd|adEiU%6T5YdS**zPb^*ghF>)yB<g=Xo%P*!3{fIE#cA0tZkoaKUkf-{T8ztHH$x^g!uYOYaA0S;_LPF_wQ1E{qlx'
        '5W$3TG`nN@9m28r68v0Tu*Namd^(jF3#X4!UWS4dwoFaa2`#V_*vrf-IEI6CST+(9h|ln+owpsi#0|2{(j>Nyf%<hkBW$=Qaf5@THH>6|KILRrSnePs1xvA}'
        'I(+ZsE@_svXy<L<;ip<H(90fHNGC5KW^ltxrZL17vt%!HpAv&073(@mYysDYG30{G0rxADJs1PVlj)IR{X2;*r3PSOI?^9Gx+q;C?+zwK)&RJw3S8i(dpOv^'
        '8WwL%lD#w#V2^u-uX8x%GHjbmISvUGNHr{ljxLTq1}3I40-ZIwfJ(#mGP%Y~iAEQuk6_LY!di=l7t9-NH((qlA!vB1m_I^1+3OhE?eIcx5?&3?<+2YFU|=kO'
        'P~Zy~bB&U{v`hyKOuI0`ZdD;nWoi#hn)%C+iwxTq5_M+T;Hx{6L0hZ`?||VBYp{%IhZA7npJzJrwE<|b{dV+JuK{M7WVLk$#jm5GVIA9uYyTx}P>{TVB}HJ+'
        'NnH$Hre~r8ck9Nz(Nwa|N$&`bW;i0Y*hl=6#Fq@Cf@w%xl&#8mE$NLXWe10$10cBz)^cKk8xOGEc|Iq1;WC4*BUN(2{1f;Bh67WE`E7NeZ5>|#JPgD7Bd{2P'
        'WG`SN_$LD!Jb0|c7yL!Vih<WtfsSK(>BN^p#DI@MYVDnf*ODobn_z2X`l(Ig3qX_JKX(|s_LvpEz!ngKnLsV{Y!to#y+J*|C%~?;|I<Cd05^f&Sb7Hg0w|XR'
        'hS63k7CcYn2I}iij%brS;)yRqrtU-(P)|%+BD(>`DR=13U6kQkkSjR0rGVFvMeZmpZ<0V$O@^&Au6`qX64t@cxDI%v4VNWvaF4QqA64Ma1Ex@{0FoIUH53-2'
        'OacLTGuR_nDvX?y{*aH@#bD5$aq>DQle`*almZpbD8K}!i}B8;Fl8Q-KlLdU{)c%!p+Z@Vinzel3Cu`2rYypk+d6Y?)HTqx#*NnzD(mUyInN>Cra<eGmnk6l'
        'i;-~4Es(M)%EEv*6RCI{q}3(^E^x{~qw!y3Dov(<Fe?cR45-7st`kCYj&M>#uTX@61bhvMW(<8t#Zn5j0W=I`u~m{3_<VH8fEVyKtCx^6RRMK32y4VJ@pLdo'
        '-0LI-n2@=p8$BfrDeXx}nM=6V0u8^;wT5--B(B4wX&v9lYd@uIP>s3)9Zl&2AD#!(w*YrM*@*4ip1>1h)ZLD_DwyR+98R1LiJSmushE@jgFB#*+Jm8BZ(_|y'
        'saA>1F<~)tF=G3LBoT#qO*k9?92`Av^K;>QK7W`OToraOOGLTGi>3apQrC7wjY@GNKR;OtPS1=wB{bNQUaD7MzFZ{s0G`Q6rFsRHsRD3<KZJvlrGS?;Mwpo3'
        '$w7)&noJ5Y^hG`bv|v0{2Ucoe<jTX2k|$}mhcXnBI&3pHGO6zNz_?(O2XOCj7sEN-p6VMc0#3!0Z3>d4T$!fSsx-%_FZK>xu!8NlRfch^RhddY*NQH`A<hWv'
        'WNTa}RMI*knl~aFW$m2QHP>i6_~8`tJj|&9f$_yg9c`;kM^-!)lQ2xNMCwS!5Jc$UhfRLyRls;g?brz`OfNJ>wctyPVTuz}KvbE5afe&t$3#``;UKUA+OERr'
        'Z<DIpMpDhgTq<xkib9plcoF<QtZ-K(O{rKeAQ<qYS`J#Lg2&5)Jat+stiog$7)o{tdy$$KNl`$|;Hr3vfk`A}&KW16`iyJ_bi=e74pa%Ng=7yr;0eM)Ss8;j'
        'jF8793Ck20ijoqXhyt@tVi52UBg0xUl7b<E-E(F^-<pi1z#79~V@^S;=t*rAX5HqQr~2@<{?o5jNMWtai0kZYTBlF)Itp6WfsDHLOWF?Aa68bUG|SeL_n2?s'
        'A^0KfT-101hu68toyF9NhLeaj&Nu>=2!0Dvmk$quY7$!g#PEa!6w>NI1&n76fR^dk5RQx_cXRbs(v)0XqXR`GhV3m9QsR+*#HncQa@68Ci6dOBFl{k1<~h0%'
        'UdAF$?<U}4nHg2kx+Vj%C1VC*r?Bsselvv}MxIwfqBxm}7=;{_sS(fO0IaSk<0V6wQ@T2gHr)I&Nldsza57K*-5C4r#N^0fWzrI=eCk$t=8dy6s~}km#5bg#'
        'VJ+Q?>l|2G=U4MOO;Xm8&bkg<v<+9p?Jx`5feR&4J~0H;0Oti`joywVuLO~F_=Q+WBx+eDd?<S2!=+li0T@$KAaXb-jXo2jt|mbQ&L~KLHAe2il{6^<?axQ7'
        'rjm0sjUkc3N~5=VAFVi}C*%RZESPZS0=$l%ILf^eyel9>m1-62pCiy(2@odbD%=`)j8qQNBW&970TaUvRY&=7lFS4azc4FNnZOv;t7kwKn90;?4pjGPnLd4<'
        'S}6j-RNmS3?od**0hYpm*;t`>Rzomc1B=U4OBtzMaA%a+cogd#uyfm1>GqA=Gc7(_*OvITN?fWw<66s=)?$pj&Z(AlTBNR{oNXg+;dZ<b+n^SH2Rf8M`NWfv'
        '7Zr^sA;J&@`W*~<C_KReH-_0*tp~#&WHgrHQ#b^`S2!r}9g-{_G@v;F4&0JkLm>)DHtZw(&<Z#lx89kn2PG#tpd;$@sFppw^u}a%<E5Bykj_q}VBb;Q23P$K'
        'E<$Hg4orjbYFx={XD0x&Ss4h}V4zAmJCQ*-qm?ee4XIKo5A*?hoY~*3!?TpEd4`V}Wv^0V3sl2O#~Np%%#=W%hzst<YDK2L;}fn=gBOfrxI*d^9VMPt*e<G7'
        '*VSl#T~`v;s__jiXj+T8@>-Ko)@jwc&XTm9xTjl3F>J>(@jJ{T?7)eVF`pO%4v*<bOleRR9;L?CV>(@-)sC<<mSupJhJ`A7>fm5<y`(MU?8?F)m~NPwLg^Fb'
        'tujQ*RTm?1hyd7Xk}y*oLjy1uo|IU^44{a7I#UmaH5_G3<ytcxCCtEFFx|nr8<KMgGn_jRbL<Be97vd{M?{Lor?5sxQWxwJ?_t1T2C+1<*RD|vEEoWhqR>sk'
        '49Ez~A66K7v)6fL#(!AuNUy>_(XeGAvz^tuugh8ex-cy)%TD52OTHF^=C!1&tW_Cxon&nrSrfMr1htL0hTm{o!Uh$IJ5Zu@%+`g><hIP1RZ6B})Ffu6BRcUV'
        'P;45aD+eKsS-}g)Z)BDzRv6&ByyH2y^wY@x8GVRjcIQMFYE`l3DBNSEudXYE=Za+q?oYL;$*>DnOyI3?ZF`+m24onin`Z*Jjg^RJLJ0H^jzY!7SQsD^LI6r?'
        '^f72ED<rryPn!jHf>C1uOTP$U>CgHEn6B|!ryPhCI#kwJrpH&6V}uPy#|DT<seo=DWKT<NlL8b|5!z|pYFL-0#dWPoTB^l2B%fui+Nx_2M%&1$x{V}>ZNxqO'
        'Mpz^4xGHgnYNQ>!P@3fvM275pkR-*kX91J8F;aD)Q6x$+N(@KUEhfR}p!%SIBh!^`O#XwdjeEIQS&>aJOi%x4*gTJ{#5G?ii%5y#5*e@Moiy^X#5xq6=%I9i'
        'l5|-4mVzWDB$a_h1#p0}6zEshR#U3Xnm-?8)@K^^J;NzvBCuLaVbJ}M;S?6{&~(zDC~2z&+)d7B-brWODZ{U;+{3zvHLfeu(z>`LuNC4OBG0<iY_$yyhTBQ0'
        '+D@9pZ-ha^PGlqQcqThC<xW)Q@S%jt9aCK56JS;+Q@A1X$apqK$ufMT#ws9%FaRZkHx0TAaspy5b3lBMtjz@j!p?7!nqaxaBcZ@jl_!$P2>=XU&CDd1pQI+q'
        'lc&OwIBI25lNE+c6DABNVPQPs_!NhQ2eUvuC%lEM<12WUA%S2<3fE+KrPf0j99YI&pU4PRcytY8X2LaUw}*WRK;3A}(q@y$8)7nT#I<a+<JUbh!lDE|u8UgJ'
        'x-KoRi%ZH{AHJdYY#aJ5w^U=;Mtaq6q));|Ks4^eGt!1rl6N>q*#QxyS3Z%2wIDt-H(=~Hlx0i>LnN!BgdE7+6tD~_y(EEUS_T}}T89oS?dXjFx0Ai5bmj6<'
        'NLQFpg4G#arydq$jH8h;)_ms|l^!Sp`OS>iWmcd_@&c!b8aZ~pYIpTYCwp-q<k(1&(S|TA;Lcu#t`u9%V{fW|X8rqYqe0iYw@z4h&xq@K__Qu*&Fi|fvMw#D'
        'YpM8#^wZo*%GLY9&6F9vgn5>EeJnGa<WhQ*gjpoCYvE?$jGlEi8Bv+hjT24gz+p<S{Fn#AOcG&X8gPd)gyJ7cWDEBTZ&SfZ1Y}Y=Q3{!e9~(rTcmigJC4V@o'
        '?k<^oP9}`;QES7eawm-GX$EXu1|>XOvS`s;Ti5zjY*9cP{ACAx8hxtn3}M^Qnqfd~3?_6uIntbkQa<qeCgG$}(n%M?aK$H@A5S#3vsRzB(aUdF05@&46W6UX'
        '(z^ORuS;0Vx(cnXt4i8hC2nio=VKc<Nl<3Gj1xhonbuBFrg@S_2$@7XJA_Ol8=as`os%A;ozRTO;K~d;lvKI%6L1o?4x#adU1^e_1nKLrCz7?J@rdP773rfq'
        'CMgVI*)O95v1HLfHm^%kdcURsGJ)sMhzWy+vYiUJZa8{U;(F1`QlHFDw2`VW28?8uXUxZM^^(8kB$HmiJIy}Vefq+>6IWdK)=A6u7<padUe;BrbzODV)>R}Y'
        'hRlTFwxRj#J!&T^u3niulV$YI2eX{&i6_&{NUtKC1VOtFZWhI`x^_scZLkct101rs@?(=i;525g91Yx@%peDfuCP7I;gn__Nx^0>utp#S*hR%jf-<&@)~(=Z'
        'bLh(8dSm;f9!Z%AH(qx;V2p^CfhpW5V<}v~47^b<KKdFbMR5sFkmWSk*;qYw>opTMIpkRvaocDUtU7!K(X}rw8*im`@0`5ue^J&Y>~&p|+Lk3|9Y1DOBaZ+g'
        'A!DZM>}{=QGOdmoGmXWG8PiPZW1Zk6E7Cz@7S`-iw^@XuQ;@ma;Utr=9Yj!C<jz4Tv7myRh3{}gWN~1iZ$bG0{N)tK;Q5IY@rarL5{c(2S=K#g0eX$i4_Q1W'
        'NyxNTq=#IYJcQ@O)Q~Gp*77hM2dpTRUB%M02*2ec%v_G1Y+J9Axk>9x-y>ifox;~Ge>b{%#&u`Dv}~@Gm;G_dy2C|XSFATxg8JARe^N)*Lm`ubk<*WvioR__'
        '#n~ZbCc)|uG80mC2$>~KJA}-#9vwoatuot2P{M6^9kxRr{0?*|E%J#cSVW$hR!80dM39kIvO<>GC;E1}joY+~VQ*lqn?ib+7-mA*T`AqgUr%=%RsnN_&B7o;'
        '%erR)cs*-_JyArbhW$hoJ9*8BZM;Wd-4Hyid;V_p?M$oQdwJbGt1SE9RMpO+t?Sbt6E%|}(-T0Z<zzjUIx7k32r|=n+lD~%5kV$0tBxQONyVe%GD(R(zN_cy'
        '>_*qYP6L*1Cn8}Rj)mW06=4S|l+L*G5ekD28B%DvS;5#CL(&mS7jSt@Y=jB-K{v71J!LOF7ysAq<MB_6U1zT#vW-`atlt$7*6qOKx~1>BF=t+P)+_7gSasd`'
        'rY&1pm|K^lo2?5^PnTv|JZ52C4PtRE<+imTv-fA4iLZM9$C-Gdcdwo$LVG#jEVtn{LYKA?f$%%tM_5yexI_)5CqAJh;3>nGWJHqn89KUJk6dk{-U+U)bZq8I'
        ';SSQ+rIpovR9Pq4t9p!&ZoOXe*0q_ux6C%)OSJKVk+6D+KwP&0PwQ^J8|^sDx}#oQw##bk{x{vvnf0*fe$GU<*h3|gg44&I)sq6U-uH1<{n5MP&qUm|7Hsy{'
        '^vv{DR@d5z{zAcNKGbcbJ8UCr>DK{^u;GQo9jcKwKtySbPh^3|efcFj7hJpX+^KEO7!(8Fj;=G`NEk!bjqnGo-Fo%xZS%+38xL*cm1gT#6NU8)Na8v&m)4!Y'
        '^E&7uyK&ZacfGc5m(@KVSx`LfXYuIkOlr~}-_0|rG40WkS%KK&>%Jy+9vwzzqHbGjGCPdS<W-%WOeGU;BO_`Xi4DII)C@9G5qJELv_UQM4oD~^@rfJ`-ZETV'
        'mfXXg%laKX)0yh;=)npH&8<viGAI_e-Z*^=9Fw=8+RkeZm+vbJ>z5M6jn|5#b!(Ko?C)LH{dzb0Z?+B6;npp(I;PC}-#lW<(>*L6A!SmM-XUdHPx|=2o=I7l'
        'tvmm8M43pqZ9|Ot=<mz~R&K4Iu#GIJUuQtVPK-0E$i;@hug6~JbfWAahmsGUa1to$V!1l}#xNF8bU0y%E*?q*!#`VZpTCKn%wCsl8?Qt48*esTzrHN4-#?Vr'
        '?-9xCHvyD&XYab~)VtAnv*&<kz4Xl1jj~QRXWH$ihfikBD=aQ6&(G+|w0`sqpG>R8dVBjxwMXx6Ka*|ST8i0UdOTBF^<GLdy~Jai$4RoZ7yr$&Azkn~3wd@u'
        '$t--))5KFZ<bR-6o5F}!TH^ka<0Etx8ENBt`ebf6JS}pahOA7#Mp?Ny!z)o0RT<xVsJP1b<}%gjad-uh;wr;SL?l_cyc9rYcdkvoRS;!p+ACG_LmN&hF&TR7'
        'DR>zgWl6oswe5|5i~6-^g^bM(mFM!!U)MTQ8JivI#N@kqW`z{}&4Po9TXv<MHcc`qwbJl%(OF1z8S<zSU8Zs1v=)Z?yb~)f+E<bAa%CV2T}B{LVB;Rq<>3#<'
        'Z}{KW{u^>=?O6'
    ),
    'instances/I004/004_small_3.json': (
        'c-pm>&1xJ+5P<K2yo1<N0`}0=)zv?K1w#%w_!7c0o*lxH{bP459E?Cw42pvi9I%iPHda8f2_zzcgy7idWs;qhPJV^d>}YrXI-0%YwA(e+Rn=ctRd+vl|GllP'
        '&MZ!5om*QEvH=f2=Kr7M|9LbW-yJ8=xlt9!x&Z3}RToevAAfo!?|jsaDxRXUm#FL^DqD}rmLn<;ba`Ov{%%*iCDVJ+=XI4k6_s8*87F0v|5Je3&(88gXA(}s'
        'VVuO%@`g<KzgmTubhA&2it&KQQWWER*?9eZyPL1{))rDA3h8oBSPHU`M&t3c*B^yRTynn#QIfFiK95BJH%g)}Sag$Rw36*q*fr-vu#R(WKm^V=U3#ZeV>$%r'
        'b&uZpuIXKSrz_9&n-Hj`d+<#s|8(nFJ$e0WzX936|6l7jeglR)7EECw|FbgG>GfwxIEv!#FifWX%tmMN<hOtR`tIVJy~W<^^zhe<^RMQo$M4=Aq`#cbPaiIx'
        'eYrUNaej7?9{#>KehB(L=*5elE}#DK_wF96r{A6}p1erEetfz6=HmSOcW;l=lh-VqKYyH_>|dPyusAzPAMK{k9_1b`k1{jq&#&hDCztyN^Yf#NKc6pNzF}*f'
        'BDX~rSfzUFk$0o<a5CUR>$N8ON+#BIQY3Vifkr9-5)z$Js4FU2(sFrOEw$1@u@VVgRlz(DwKE1t3nV9{FclS*tB@qkuB<a!Ypm?sGQZf70gK8Z5eW8!6&1a-'
        'VzdJ*v;gTy0ao&NnIke#iX14X!AK(nm`#d##i)e`creO5>y@x5IXDDI&Z-6@E=;EtI1bt}BSEggNOJ8OLahjygVwTv2m=5{P0ATwpL9+&5MjV!DB+YLR%E><'
        'A{7WBEw7P{@rGKnNxxbVYDouZry)HMb3(>SEzvj$QaSeFA>_0mqolUHy{tnXL@c(-S#$`T3AOlgM3&HIJHbof#TfJ;BFU-78S8|$Mz~E{a*;&WmIJhBgKWov'
        '9*Qd8e-zB03qTu&WV8p7AwX7h8m%C79zxnWFv!IS%u)FOp|(g;aPX)Z=O%|v3D9-T09tE7w&w!2vrry{l#>UcF<TwaAx8~9++@gdkID2%qXFsZL)L%-VFd~!'
        'rP7-mtED2lt`$OiE0FD_fUT*ZT49g}VGc+L%Zuktw%kcMM?8Q~Nbb?rYOQz|joReiP^8ecCjqo~LfPI4u(cFadooZv4(*|6@-AV8FwCC#Br-<ACO4xZiRvd|'
        '15x87Xb@^N!Umv5C-4BOm4b&)Jr_KD>MT6CME%}ZdYN?jSrYcbBrH8lW>GkZv%A)87!C&OyH<a6b=T^TdU1A1Ty0lAp*v!csfw2Gp6a7x5RX3KC*p@C<typ!'
        'Ojg9de6`uC%AHKb)^4w}@nAcicDKVpKfCtvyC`0L`YayBQ-1gKx_7fnaAz<Wu9p)gNj#h^pUBGuVk$fT0w5_2;s'
    ),
    'instances/I005/005_large_1.json': (
        'c-ri}U8_agmY#Jl_#cXMZ4UkW!@nSS;e|IwigMSv2qvkb>O>+TP?muhi4q|p5)u+2DuNaYio}HaGg{|VUF9$MK5h2C_MUyTHRixOp-zQLoxRtZYs@kF=>2W2'
        'y&r$$-~2az<2Qcx`@i_*@Bi%I{*AxEf6;&a_w;}N2e1EI|LymF=Rf+LU&f#PTkroMo&O-8|Dc@zpq~Gro&TVp|6rW|V4nXVhM&Fu!GE~^#n1lT-~8e2`hWQ8'
        'wg2$b>;B=V*ZjjzulI+aUh5A(z0MzgdW}E)^!k4I>9zf!>-y<`d%K4Cb`kOID&pH^#JB5+Zx<5Zt|Y!)N_@MP^mZ-j{eHY%OM1JO^mZ-j?OM{?wWPOeNpIJZ'
        '-mWFTT}ytumi+#3-mWFTT}ytumi%@t`R!Wr+qLAkYbkHnQr@nmyj@FqUny_bQr@nmyj@FqyO#2HE#>W6>f5!{w`-|y*HYiErM@rQw`-|y*HYiErM_KDeY=+S'
        'b}jAgTH4#Sw6|+%Z`ab^-=Vi_X>Zrk-may+T}!{b-~Z0r+x^Sm`)fb^$LEjy`)@z;+rRkT-}&X++wtcc!k=#lf4(97|9wN?|NEQvZ+`Z>zx8{+^;drJ%U}H7'
        'PhrgO>i-^lOZeq)@~=kt@xT9N{rB>d|NhtX-&5WH{XhB5*UqA!sXq@t{!;@T`lm7d_)mZMo!|Mr-~LN~^|yZci=X`YuZ`y?|3v@nuj{{uuV1x)^q;=|(f%iY'
        '^KGZ{e!JD{uSf6Kll$vAJHKAM-_P#vmva66G`!z0{@)+h-_Ona{p$XHb-sQ}-tRa6`kn9Js`vZdzkcWYyI+5}zaFo@UAp({)A{wkpoP+(etjJ|?kB|LT!MQ8'
        'V)Q>DIiFD7B^Z<c3C=yN?p=u4{{ZJ9X8#JxH&@_1h~zHASp83E&Xb7K{e<?-Cph0CWcL&LH{as&GVp-?hdKO@sMGm~?60W#^n38R?w0h;noQlh2>&C#S(GI?'
        'AJN_Kk-k}#$-A4~-5b+4>oR(G!d+I$-yXwoKB2f9O!7C#<UP>g-w1z;Ox`tA{}cR8(tn=r8=l6)V~PjlzFuj%pU}Mpk=;9)!^4x7Yj9uC?4Q-$eLvj~@K5X7'
        'AHU%FoAcUxn8|&Zxja1axsm>D@RwxqmZX2|Wq(O}_p$oV(qECyTMh1unf(RX`s4j2f3qOHC(+&eSo{U)et^3eioYI5eY`gme?boK8ixB`7Jor{Yhn7A;IGH&'
        'eTnJc25&vaD**os(MRB=xxXKs-*?~Y(%s)r&hPtoV7R}Zo!|G@(R6>mIKS^6b2YfXU!C7~?|+T%?>Fc7{SqL#zu%qTcXyMT-QOS1@4K5xE$;76=l9)LpnB^s'
        'IqNU^>#sKV_oMUs?)t0U{r%+pzPtYFaDP8LzwfTUI^Ewd&hNYHuLbw_tMmKr`fJhs{pS3>yZ%~of4@7w@2<a=-QOS1@4M@-75De2^ZV}lYu@_H&ic##`fJVo'
        '{pkF@yZ%~te?K|D@0aky{r&9xzPtX~bbr4%zwfTU9^Bur&hP)Y{$Bsb{+OTr_Fww_U;fr#{oxnC`B#4Hm%sOy_<*1N#h?B9@BeTA&;Rvb|LK4Ehrj;AfAOn-'
        '@W1})AOGin^3VU#zy4Q$_gDYRKmU_|{<nVpkN>k@|AYVjPyXod{^}q6@4x;>e=D}X9^0?~>HqX+|Ly<rfB(TB>c@ZeU;WXq|NcMy)qnB#{_GF_<)8lXfAg>Z'
        ')j#^xKl>N@hkx=<{@$<t+28)tKl<-}{YU@sSAXXZe)W(4&g(Dy*+1lCe)T{9kAL#F|Jk4Y?Z5jcfBX;s^#A-Pzy2Tor9SO1{_JNzwzv4U?+x?w>VNZx-}x)Q'
        '`<H+5%U}HV$6nX|XGg!wx>{iC-b&9Yjyck-Z%@=ZSJZ!_v@x50bhJ6%9-1|$C`w|@EzVS8OYe;hYd`T5xzrG5jyZ+-_TpQE3HUSmEIE`pXV35W#(GG?SbgeZ'
        'dJH|+S;qUP^w+1fnQE#vl~F>P@84%EBpzxCwZ_o+xVJ@Q?H*8So_U5j>rAQ6`F`WV>tl33^ruP~qmS_34|=t1Xp+^EdT%*&eO5Yt=5>49Y`OFnOD-wuQM~_5'
        'Ud^(o3ktfJkV>8J_a>J0wQ3o&l-z5t`MnH(HBansl{ibxLtiYs-@o{}$6Txa{fN4Q{M7r;^wlZT#l}`<;9j@m_Kbzoqt?T0y^lC&KEBrLHjkj^tu--v$TPmz'
        'Sg#%hRZj{f^py0tLTKaoq1SyLIoHyf?orbU9mgt83-(7nsyVVgEtc@UjMG}jP2YLc&|=Q<azXn(H?8rY2a$9e`}<8yb+5wSLl~vDR7X6n=XIm&47$B~q(yfi'
        'A0M;sa~--dX-?K-jqfWpt<|hA9edN_O8T4cU8Gk@uFHuf>PgLB^en=ACHgA5^}Mup^y)M{ieA(4BXL#Hy2bn%z3!p+<7ZxXx$0v=)8C0Xw)Y<Kt1@OQ7$NH0'
        'L@v1HV?QZQcllM%vZk~R%@Mj5OphbJ|IFGW*wK2`OR1II>T!{KlStai;wV}MGakE9e%)6sl&aen^kF@oTYy!Ts#V(1w=7xrHn()V-c~#6XQnQqw!o$q&O2h|'
        'p=uT_O<i%(>)Ffkn63U(S)v;@hi+I7y83qfsr>pG-Il1gMLTU}YkU8h@+w(Mt|94frCRj$-&dxUX(~aYcA~7MoAuYU?%sc<y-E-LiL9Ha+o;#Gyx&4Aw^T~Z'
        '9`q?%bw&5^{W)7jCA6RUcP;DH)Me%4YrXFB?E2#RADvPu9~+4kMgrZ5V}<WlwZo<NKV`*_fHhYVo1TN#P<`LmtiBQU4f=tsYt~1l7T>SNY8c^L-CQl4sK>1h'
        ';{D!OnIZ_Q=Mc0C^_9jL$2M!FNaD29$)HWP7oD5ObFgwlP?FPD{}b4>=6kvQDk%i_Vodrmy_PBH2j72Wyii`%PiQmNve0XJoZnU%2({@@&=yg+HRX8w4g3pO'
        '>E`Clrj=9A$J=iJKkEh6@9WQ{s5_vq_Wm=;er7~nZR73Z7=ORVhST%Ub?kQjr?jG7{r&zK6fZxITIu>qdK<K*_2acNxLtm(9l8~c3{IlsoHs;Wey-&g8n29&'
        'dp+*3f##y^O6RJ+xGqZH{`gA6eni)(f1|6=c94$U-k@*MQ8%)dlwMCQi*&r325-yHwE=h5!_X2Oeq%3w3+`@#Ty*f?0(UxpwEVO^WdVcaV7sIpbu_(r+HtjO'
        '9*^U-UFXg%(rKUcuIll7_)g~!JO7MAdHSE|;5(g%xe0mb@031|huZh{uD4D<H1sN`;o&<S&qK&8Yccll-fvv+PH$z@E1Z*-*F0a)1@8uL3%64T)$t(<+)eEe'
        'x(3}m9Tn{aZm(@SR*;Q0HrsSU^}yZKk*d2Zh^Vt9<#YviIz@UC#4NhAO)p>^S8%7TJ?VhakFc)@GK?#_<A{j596e1vieqDsuT5KbKXCAM9Ww0AS8S)hq^GFo'
        'tcR^XR-=RMI7D)@t(^mT9H)F*XQS$c3M84rc0J82wBx|id2d@>=4CEdXs2(b^J4-DbeHBlanicWQ?KacRc511F0>nVid0=x)wNF#+36UX?AyALL&&~($d0`@'
        'M*fOk$Z>woYaO?s(^qxKR8>@3_K=<ag)Ty{UnNNFC(xW5^b3ipI?!{-T96*HJC4i+=5&^}(6q^R9WCH056$USRuvHRy6TP78Z9246ZFX{I0Oaq9PKFF7M?48'
        '==y{>bhf70JaAX-RRT*S{lDXNTHx-sR$AarCy!nu;STL=x-Z!ScY``AYctauoKJ+4*CtW)5GSwi5W+jYR#}^bkW0=Z>7b8*hAX(!iV>U|9C|{faa0%G1;Gxz'
        '*{a+|?8n}{z+I>T>@Iw*-R~?r7PwP^s86!fDqR5j0(Y_Mu+weSwx^x#c<kkCmr$)$b$4cO=_ofBxD#Fw*a9dP9UUi-eC-qZQ(734hnl%j9=a2})>oUHoWeRO'
        'Ug4ckVvOwN98p3s4!RRaw3<|}zg}M68xP)TpVlK6jMnZ}dT`;LUR@nR+E9w>li|WU`XL-;IcS?a*3LqAdS7&wt0b-VPI%x>3wf|t3tp(mnEeXw($Do~3w7zE'
        'R8031`HmMx1VX9+tlT>n+G#h}(`F%Oc8Tg?I~@utXtfszzUX;m58DZARqCatb2Xmu?*;92Q*{REMIST8<U%`@3!&<BbSA1qIob<`?ea0LeW5ww#u@BjVt=0F'
        '1dcB_rwxREr&C|I?!15(oD(uFD%$jjRozq<&S^RKLd9)>d3tb8t0U6U(wB(meP3u!$8;5x6RK2IA=vzc8ulZcyKTC~kI*eSfbX?i>(S}`m{|x&fbp^)t+PSz'
        'zN$pNV5K5(;oMCXzu=sZdDM#p($@_u4xH1b7pz~U1NEr>R(nIIUjZCxJJ09VxSMsfH3Xdls4ry?%~eVXoi3U7pxdguLyfCbCpe_#Eij|MrnOi+FxT`xgRa=}'
        'LUbE-op(svP@-6^sd`v0=mjZyiG&S7klE|hO)fd=8-p^+araiIPG~0zzSGK6B^9TK=JcQ|ppZT5tV9=>(_hg;E;{9?<y-X{bpjIl3;J^^v+0a_V2*~$q(m>Y'
        'heGneTri*@IH#RLZ|d;C+(@w|8c~yiy-W|xHR|sw+^r)>dslbST%#=0DxE4S%CVO(G)Jkb+oPYN-*JBTzE*k`L`zn<(Vq4jbsm5_K5s#`qQ9srZnDJ)CLZ0v'
        'h2V6~vxDg+R;|oy=pi`4Z!JX7=F}273%mv3#(euva}k{2ZlGcph8yFkE_Q!Te<_!yCl_@WjyBBh&t)q6L<@!zBf1c7TKT8bh}W$6{W&fBP60s^;oMvngwtOt'
        '?4dd2G5S%v@BUl>>W5cle%AM^KS$9zIwv(v?*o7=2p1dmw?0JMF_RFtL8szERZIn0>4&0+;lT0w1pTOX{Zc&$M;|N<t+X`gidPT9l}gh%(XSEAa1mS;xYH3w'
        'Ls9ppHV?sdz`cN8)cdc8?jktuOcuTq$fYyxHs}PE^f;%skEG?(+y<SHX{4FMj7a-O^B|n+r4Y40(25zyO<o92Fi=pYs%q5HH9P=UI|u?Wtv@u6qI@AZZ3kuQ'
        '^k=KD$40dfoVHY5gchhCXF2P$h2W+RPuuE*O2bjwulAhk<e){U8(g*3cMrm)Zm^XGu~u_*AsjD)${M}P0_@@FX)Fj=g=e%bRBEtOAAf6MxJIkhs;t~pa%T_3'
        '4Xw?p^{xl51)rJ+;%L)rIS9V!O&%u}do}1lo7BmZX3Gg7UWkrnk^qo46@klRy0H*l37{}ttX|G@X0s5THW2`X9(O(-!oqWuRG^qiFM7D$xuFXI(a^cnO|DO<'
        '`aj~iy9sH0&}T~zz*}}e-)r*@^KOT)3vp^E)ne4HN-wy3h)zI^lP;=A*Ri6l(1CQfeZH{|92Gw*!-h`GFpdIg9gI5BbYiL4O$=C*i|S~l(is;_)yrC3Tt_jY'
        'cPr>Dp)u_OJ6(c`2CY^-rFzVa7O)e%RDrHt7bJUr%xWJo!l<cH80$aL19p+N80Vht&oz5ZI=v6H0g4SQ`mqr%V8?Edsk@7=Ih|PawRuO{0hNMFA9hZ1=Q>K5'
        'WaJuDKI%YqfgN+fNL{5}MF_(0(g`E!sW#o`JkDM0$1a_|lD5l8gQge1OD8O<(^zK~-G$<I=?X(BtsZTP@jSQEzRmiKzyy+GvU#{pTcK{DzI|jsRowxso|9h5'
        'KucQNrr)KbT?$wQv&`ebSs+iVc<Q9l^U^zZc4imk(-~XoGtI1T9!^}e5Ff1+T7ujG?RmvReA*xMo!|lpKBp4h5v<mQ3Z}wwko!4EUHDlG=O_P(9^e!3Y7BdU'
        'tHL!d;M1cF44o-fVKBG@S-Qz|{!}xUbPlL@nW8J2yj$8j(m8$J16kdclo}JNaBlTq16eJO0K(GQ9?$01s#ElsRCoz%&~QA#+@8q#Gg#K-3_^GL()-;rSgiy4'
        'oZ4i=wX?V|o{AEHAeGd}!^L<^^abzqSpsM0C~ePR8$(>iO3anc0qX*J+Ds@A!A05${2?s6y-r3|Z+feaLUMz=uH(EgqKIday=Smm33SIZwTM51RsEo1M*Fee'
        '+gT4#upypqvetpVSGrVfdj`w!x~negT|YEkh$m>lOhvc)I=0&*SXDC2_AA}T5xX~n)o~eA@PkPwu+as1+9iN+o&G{~L0+aOt@m2TD@fSIcywh20fg}CcN16-'
        '({)A-nE|B^%46MbNT*NLq8%K^<0N0bMy~n+!6+&MRqn?zumPQJs2*RXHPPG-T~?*lUIQrM;_Tu%gGg+HsuPn7=T!IT1<k^t;p~epK-Zbi!zvis6OOyN0Ucl~'
        'F@0iY*`G)!e~Rb6=d;BJGtu;*(Uu=zx8h*Fh37bCwJM`d3)NM}$hj?zk`Celt&To&PTs_|P?f<IX``33T3UE6&_;>Yh0s^^7<IS3zzyeA3gk-9N2?<pWzL3k'
        'I{0a5<-u@&x@b<@p*B1?N_u<GZr^ItF^~}~qNf8car<<W#=)e-p~IHkKAoy0mEkJ93Y>-N!Z|>XAa(0-%BBzJpr$~BNz8$Y59jpFwbTljPlrSF@my1xLE}J('
        'qqu~+$@|OFfVdb>9^4+fs)iPj)AHs>t}dL@P6pqGWpflXX^pJ1N<{l+g9^|exx&9H%ziTGa(2O--jCGnSQn&q$#gotbo)3GBKvgoz#Pwzsg-R(Zi|kC&356c'
        '|J};?hD)a^NFZZ0UjOWJ>B^u?(2Fmik^T9rFoFPruA2isc6a=$Wy6HXXp|faE|k+pRH!Gak;>Uw*-&okk?X+FMgtS5dr%GvkpMu_N9o|4F1Jn)x9NNH5Om!~'
        'n=|jigt>_-3VJ;!a9L0;#*yshqa&1C^q^d9a14X~ntsx6-3fCtV;A7imny?Wa)Ma;0D1@7vAYZ8vf)m_L4l}qn_j3c8&KBmi?9%UW?j*p$@DC>k}0TMX5EA}'
        'tePxqHJ@{~h3eoYYCq9N0cS9{%sM>=h;v29wa|BShp&UFKBo#hZ$H2Kd?7YQrqD{LPUblgUEDhD+q!`h2Ff@#<pt}kg{Uf<rcyYEdYfBUtPiU@q@w?LR-0PK'
        'T$OGtWlKAWYA;*|8e@VuRIwiI$jz+NcB@-L$xB<eUtwKlywaNWSmB+xsE$#E>KfI%jByW8yqR@$|AgsiY0l#J?sS7w*4`#eJeh2`)Ve)w7hd?Lb?5f#hEYhu'
        'pyL-WquspwaQaMuL($HEG#oaW4hEdD7CGyi%cX;z5E+bWFF7jM1?}KV=mnzIWlH99>EQcRy<|~K{3ts&mriS6%eK%OI(FbqrPI5^Z4V6klS`y)oP&Bc*;v?5'
        'Of7yycDFi&__@WE9*~?LG~CJq5LX@W_u8pn<8{46uu!!;x&!R)8;-+a`geEwdebIYz>bQJCDDvhJzO?jM<^g@s3V-yH+#r#>UL?P7tTTmk=y|+M9c<dPcJ|9'
        'yUV6aJRTc~jd)Ji7P3q1oq-WaqT7@_WS8NU20fy#qqjGYPDjg87sB)!W<vIWor)?Ihx&gYmlKgKU`HEVWxDV;+w9q93f@_lJY=UghovF(oa1=_EnrvmB-pI8'
        'itsc%HXUcC7LA^OPI@}$4z#2F*m#i1pyW9ZUgu%sP}Lh^ZGmIYNNx3Em_9SBp*46sh}8E88;m$rzjini9=KzurrV=^!x&xV3hv-x>0bzR2-fRsxuaR3twDK8'
        '?+^unE0j?6(IP|{eXo9y2^O|vc&Rg9;8%dZ4Ob~K_)5%J=nb~u&SfV&d=)#L6@88_a@{R2ZHL-oBGC7o?=H@l)^UN$B8XDX$~>>doH(9f63}1sv7M1(pg#y7'
        '=I%l}t-n%j?Wq18$E&`uolt~O32T+2@mR|X+ZB71JS`CLac(Ve$8=7}Mra<PjoY%T#^`*p!p@y?VLO_I6s8&8Ts=pnubXTPNt=ZRp>}^NJB*N^y@0*<?B6bI'
        'M*~<ddIl!yik-2na9fL3e>7AYCuDs=yGY%pSC9cf9??T~(A-qVOsLcswZjY9mC685Tetq#%)<kAmCipb6L$I5-G-e|8*MMu7H~VNJC#+9h$w=atarJ&*iIm('
        'sEn!X373J-!gdi70*nm`gY)EF;4ZOaYat65htZEI`vP}`$Jp5pbevptCogaZp3w_95W}SC$|eBDH8GhK4(li3EG|hzXQ&9Q0dIOxj~SP~jNWum+HkmaMX!0L'
        'Bo~ODdMMpPdQbxNF{&=u=CX(MGJTrDz*<MGKa^#rGz58}N}j7?A-#q+NJYEeh@MYM_JVp^RYgy03hCvOk-e}Uqq}CsBHak5jaPrp>B|^juQ~I=Ck|vkg1uWs'
        'Y5XioNS~Wq`N8D0Jm|*N2f(g5fUvL0aX|y4wMub54@Sdk<MoQricPsBw~436&dfw#m4(><KhI<Vl#Qn0<W+WMu|u1wUQtz+^a;lFu--5NJyOdU^?x<5i>GrW'
        'LJPJ=$~lnPL)i(TMz;n&cl30zoPEqc^>CXWatO)QP7Lm`@#!lnV;Agc6R_z<U~4(Q`|E&I5exy4wE$z>2YZQQuhJetJd$0o7hk24-XH<F<fFa9kU51{otu2L'
        'm!N2rL3t-!-CVRcXm#h2`LHnEMqYu(5+U6ScAtafjrL{*;L;0D)x~-c9#gN-UO}KP)`Qk0G-T?+*r$v2*hsZ^=nujnbceD!`RHuhw#tOe1ABvMjTPdMu>D4!'
        'ZoZxqC_>QtGH+drxkuA4cHN-dvn!)u249)Q2MYe<CNHoD1ylRGUQ*qsd4kWjNAZ)AZd!-j6UkD!6guRks6rjX6Ul<o0`qYMqa~d}s)hEf-mnTF7%|I3ds<ro'
        ';w^dufl#-TS820n^tg<+&u-sqF~3wb`flvP({1Gm8w>_^97^MaA{*`vPLza<SQp)0k*qfQHUjHCqL+7d6a)EB($!Fn=Hb9SK{@_KLrXvpa=LI&Cx;f7RuBW0'
        'aGo7=$y+%C5h9m1noGjtP%m6A7kxnLh4%z91XGYC8FA7Dd<~UAn=s&K3NGGL85Ss5o2|n0Aba6Goz|IZR7dYPd+qf_`Dc|kxP??(r~dVY_7eP0${R$kN7HqI'
        'JrEHUmR6|>m*RHv3f)Tq2qe4ZXksj^2M=UchCz{^>mJxc57+~3_yT9m1$)yPA@o}!;Qb2r1mtv~I?q^x>3s7R*3-GrwB?#0_rm0RVLkTA0(B6@&~z2D9A<D@'
        '2Xu*p)U>c3vL>w=p>FL4F8>ZrP}a+oV8tB=^+I}jb8EBdo?h;g)oM^rI4*IvWEw;$RXnK2TsR7A;o~3>^~5apCw;v;XOQ?=T$(-!7V_ubVEH^ztq*#0?E$3g'
        '4iwyy3VL54CPtg5^~BN@7I+hhYJ!=Muc_#IJxxH(eAE|Jyc5Ek2lNmiMkXeRUwiom=xG^pSn2td(?sD5=s}jt_T^O0x)NDE6m9$PxWU*y`;N&<(`Jg;G@q68'
        '?&@Wrm#&3r**xi-3+PcgYtKd#rJZN^T|Hr?GMSwhfVBtobToA4Tm$yk$Ue}U==afs%z4?r7SN+2qaCe9$DQ<WUV&a+sSLFzT!y-fyo5OlY#<e6rTXl<hWZee'
        'WP-iv!90CqVM%imNGLBnpl52{6sgn4sj*6n6E*{qNSMK;ocqecc`8u_EOJLAqo;m_c|bv$L{!(bR?ogx+=R<Xr-PkN|J#Lmh-n22j7mB$RJS!0Pju|)O`pYE'
        'UO+lSfQejdylPWdbD9w$CMWt!HFOu_!2}n0n|J~VH@Xcy%!!iTD7sqMY<L(C4<l67dDvtpdl(PxZlv*og-pz@5lUlY)m{d1rk!NUve)ro)XHhWILsAVbR)$='
        '*oFI5T(Rt+J;6aNaBvwWERZ*}hc{akoNlLf_jR8qV2Lpj64rX`P31)qL%!YM_w>krx(D(QRW=%sDmUWkVYEPA4j^*MdKjzO!+7R}gn+%$JU(<W3*_l+!f{4;'
        'dq6zO9?I)Xm8$l*%1ZXdvcm{1%{X7-)Eq3Br~01LDIirlZBELvCxJH40H2RJItB~n!FL@4GX@<thtbYLc^M!iY^rmvoJYh$c{D>9E+U$P%jlszI`Ty*gS|qp'
        'yepTbMGK=vUu~T2{e|-M``Gm)o|wK`zoI-rxIuLVHCvCPyC@Gmf^JUGb}&+LQC>Et9on*{b7p!dPj^g(5#}Noyd)3hHCyCSSW(+XaA|qn0A8nGH%^N8f_Zuu'
        '5)M#<hD$xC)Z>NWP`s)%P#vb7WqL3Vx{vl!zI*f=dKtcDhF67#BtG%<{}JWgn!9~gdZy2!)BHffP(IV*>c{zN`_z={58&KzVBlQbLsSS_e^XC$CbyZF4#IBq'
        'K;E4Wd0{;LfvK__nWX;GsJ_RYU`LMHcXZ<~W(u)<X2~y;yAh%4=xPunT!87~i&>Mh8LL@%skqwNTOz;$AV#x~Fxz!ZPM4FH=nm-_gAMWpoUN(i6l4`bW_DYL'
        'FP_yR(guhEx9W*^Ut<Ani0WR~!$IrP@}N8lnrh?5Th3$U%^Fff_ollD?b`!+Fnws=;)Fo!#)El5?-!cb`6_g>N6UjrhLl%(GQ8mE_47dE1#!O)iHozq?&npA'
        'Bayul8$h?8r-!A*%2bvu_xPOM&(qPUO&1j$1fl8=ZyEb@!qUU;Za?qUy=4Po&Nf|*#Zi+ccX(@Gh^c;o!{b3ch60ft1Y??b&L6&d(?VSXB04-Ix0|QeSDQB?'
        '6CJg#;~g!DPR|}$^$7-dGmpk}3wDq4$%);g+sVGznCVmb`J>xrcbN~ul*qNbgVxv?u~G9~9QewnJlM=t+t)bP>2Bu1@kbJ>O1q!%Z1wUQtt=D}(EGY8wqT=3'
        '$VSnal-d1W9^?ZExPp!641M?V;4e48X{%@VdiV08!MBO7`4pw^ULMQ<`j<LtwTD-?mxlr#O=CpER9uudOrWaur~7xj!n>8H{hCIxzPbQQb5R~VhHUL`?Q*Aa'
        '(r)He#slDO6&fdWUCq2nFRM`@#mmfkETcLk;X>T#=c^0ya3!5s7InZ=a(j7tRX7~5e>|1OyOW2-hjxe%z>D9s@+P}BqM(*f?(zb82@ASn<iK<)Yj!JdpsUel'
        'V@lxS_VTo8aiZhWQetsY9t?Bb!E|frhI%MZCrjYiEVS*5+sw0ivTIR5^gT#eyO)PhC|V~aoIK%$@)Cg6Y=7wI)hE$QKQX(z_2>QU@s>Uthvd&H)be@wTR(H;'
        '+UL<~|J;)spE2F^OrXPRB{H<*>ajA+uJQuB5Ci-cS}7-8aREI#mK-zGYPDZ}Xk%yiuFx3~q1WclZ40B}hE0MAfsRdiLA{P9E1O%XG1^?HM?(eHNutehu9b~J'
        '%nJ<e)5sTM;evWy`+qh`E%GLJaEpML#n$tr#>uY!!p_%OO?7wiKw0{WVODh=`d2u;&=%CAHEj10(OvKr7?BB;E#XA}zPf|kJE`oN+d|7>9!ot`zoF^T`5BpM'
        'VPWdvj&8M^R>ndgqIi_Ndvq(PXF3m@121ahb(=e&9nlS+l%m(ui!{#=2B_>P=bSx%`Fena6TZhZ?5<GngA>p0>Cqlys@9qOPp_*NsITF+qQgtc@9L$BDIHFc'
        '+Q*Mwes}fg1J}$XN+|Yp(pz0UJx$t8+W(MpB)6-V;dAq1uw<Lx)T?;mM!dC8`P1&{8GWp=%`%2^dwNW3@UDcRQ_p&P_w;a-pwt=-a-a+K1_FMVmHJ!pGDluL'
        'y$&OwnJZm9Pq^LFV-7f&`B!=~+3o2KTnaPZb=t_9JGjMumU+HbhORuhEj_jsn8AW0XYsyUdXq*`rtdz^B4I&2wymOq6~Gft=FslwVL?y53bi7+)+taWC#x&8'
        'dGS%Nd3nWQXkGEk30Di2)zagEhYT?jx}JyiY%19p#%MPPz68U#RK?^eCVlh39)t<)xm*e}3m5HmvrU|cEZ~t<5AHz)FA!MfRoc|T8o8nb4Z(!!F?lUL7%qB_'
        'fd<%RhMCsL)qE9SRO3^_oA<~S@*zh+x=e`68oAop8R;AN9K8-RN`)sjF70?V7uFM8DJ*fc(pdLh!5$-5-4s{@S`wET<5(ltSxkVAC2Dm$dO6YsX>d*H?|5LZ'
        '(6)&TD^zvI{wOB%Cq2E}q=ipzz3GzyT>i{kE1&hL^|R8Uef~rJ<79O_Xw1zApe}f5a3Q_e%#+;Q_QMHLHqztp4Hy8M-F$YD9;7+6aCn!F6BI0<mkXH<I?D83'
        'XfMcaZUq+010>&}rzAJH0vbKvHKPPQ?U<LJ2Lvr<j;}<H?gdv&T3>8&H232HK;ry-n(vk#K2^}%w0qB!JGNVT`k-RMLJUoO+Z6Z?;EI5cRL*`&Z~3zTP%aXQ'
        '-O`IN>Y+NedHQ$mmL7I<ASNbS)#c~CHxG}d=<4VhJ8c?aL~qGqO21&94#qHy>y5poJGh0~PbdYBishVfZUbp*CE>hEPi43mFTw6-MywiOxZONNsH573jAFy}'
        '$fKW(?HwYD;XC9_s8a*;(2Q?#amjf)Su3;;jGRu!_?Hp`ZfC|77dHjBo0lwFgr<Xyw>^XhYbT><*3|%sTyCEB7!C+%kn!|dTo_O5Ccwm1y>ZbOZ)zSj4~`9H'
        'DAV1sZL`e?Wf8;t>5gqt-ayS`amDjv%2vK&2VSVs=tFo2kD&{v{lH@IBnq~bDZu~;`Im0bX-K_?wlUjOgWaAkuZQsLQ)u<+Xj2LAGV|c27i}f@Je<U)J+ws#'
        'h?N8s<<lZyK|J9pY;SRZ6Zo3$%+`ordWXR>$NRfSw$+@ttxJ9?lNP|ke#*?JXxW`ihdr}}SD>9KV?SQ~nXTYvqcX*w`20(IW{b|5p&_1t-_2|@bS!ARjqaB}'
        'vn?!gi{(IB>JM$1&xC2!>A|Y_n%UBGg$<EW?D{j?uA^!MoJGs2jr$tfPLh8*uJot1#6oyza*$g=Yhpa^PHn+V6z^~aPfO-Cwbj;!A2abFJ@`{w#2#1?WI@;A'
        '&TNg$#!wb6X7>;t>K<&B2erddUF@N4HPt$X1$t#3rI`Q3OyxEv>vPyb`Z(9kpS|G9M}Lv}S*Y4R>l^xKX59EVSDjB<a^VS@^P)i(#EaBRI8UnXqz&bcZ7FmD'
        'ZpIKa#zoMuWz0-GP_9rI#pYqWTJavQW*`JR$`2=_-a#ILM69~uWcP-D8{@$Y;?RdRe2h;v#(U?MB^TqNPE3|}gPE6Wji)M)TZG+AxO8^E#<qgVbCzM8&a*ML'
        'FdoagYa7Es?~Dmqy*!lz=pFkw58>U&V}3euebL8M&q@W4W|~6gvyK(tbQ^ip9vDU-XFOA+b|a5*Mak6nr<!56@jzrosIy_c+r_h-2jphv2bMg9NADd^P09@I'
        'gW2uk>2Glm1?ck!rr%Ax$TU*N2V=Jjd9UoiFMP5g+z`azifz$*6UU}IGcF-gyNd@=BOr{!T(`OU3u`qeQvW!zqN~5Kv6J>G74U;G-Z$JlZSAyDcoyNCJ|4pJ'
        'muFtDwfKEJfI1$>IQpEaV7rfZ=PkebcoD}nOwz~2gZ8V97v`!}YA?RrR?icZ-KqP-$#eT^<1x{OGY6ge&@}HhUP7g4ttfmaT>V9EHc*@d+A#U{P#zRFgqONK'
        'sD!KA$<uqK(>l>ek7p^jJ9&s9D$ylCgy?qi^o%U1Oh;}#@!4wRp#h0dE*q2G>fyX(QzEuoC`A6$mg1fMd7@?2liSFH`v;j~7z}p%cv@Cvz8ur~VPmx0c*c%t'
        'bfjW9r#-uk7diPGhVA2YL)vY;3b{ilnD%7x+j#H<ORhEzItTE(k4Nc_ae?5#Ng~^QJl!%prX$Ub;M%I_t(s_zrn$7chIzs~HlR#|vYfoT7s$h>IwKB4Wf7;_'
        '$D>8ZWF2d->7u;ICy*~=V)*9v@pSK-H5r(~yC{za45c1PODcw4nD>3A#eLH0=e(>3DGd3upKtkW5?4RFjkM1q)&5!DFg~;6=99T<c+!%KPe7d)9I}yK$MhSG'
        '3}!*eC+M+fHM4UYwnw>RTY@4gnm>lE?exQpyHDDtnG>6{_j#S`<|6;XUnIai_uN(J?yyRxr5>q(EI!sNmIaD$&?RYWjcpTjd_e;?suPKPG4z7gTQGt#`UZDw'
        'i=uZ@D(Oz0q=P-SWlx4oW63_vcULhOXl&gKEcW1Dt(LW@s)-TtbSZjz={vN1c--aGK5Qk%U1rphV%+A&Ex>2WM6_TQ%i&5fFu)Ri#mo+eLU(K{=rpae>Udz+'
        '>H$7N-Xe~}Lfxm$cHYBrocHjyX13rt=Y2?)TY!%qCTH!a<~Zt#F;wY6ZzX;TkH_QzJ_;ah71NBpFA9^fx@hRnFuy?E5#6Sq030T>@aFXNPep0?8n`AbnGKGd'
        '+`70JZxbFuBG&R^J+%NIvpa2(13Gj+gQ*wbBeZs+vrhC7o72|Ahz@tON|>$=Tt{%5Xq}P;q8$tPQ(eFZNGSk(wvE&B?uGYo5rTS=s=-hX?$I_hiv@Vq#dTM)'
        'aG7Y{>nJ~5v<C}kpvLW#TFF&nXcf~df*eNHtE0rAA7?HbICd}u@!%d|RshCkt|z&8a1S~(6eUK;qqtqYmv0{69OIMbp*=>~wq10HxNanEpOn;%VA~M<NZM(9'
        '3F3Rq!TAdIXvUFwh+q1=xR@`nho=_WVLVMvw}l1vNLxXsmb)EDF4(Jt_TWo{i(zvqdQ?3?I8_m;oxXKto0)+3v=av`5InFqohBarw`c=?Y%KG+0WW|D=b1hz'
        '9#1D_djULR(F#OZJ>eAHL2Y5?SWIoBJKL&<@MzMcMA6<L0=o$B`;?3Oochmcr|Dyc*5@#W^4Z|Ges+p$pAAO(XKCtqplp~=IC0^@I5j@$$E7Dw&I=M*_>MM9'
        'HnU?4bE>bv$TTA|aS`2CT=DRoURxTeNF!(#1Q+0eBQwE5k-VfnJb=e+8>m^?yT))d7?^7?0_&t)z?*glw#NY3MR-KbFeC^>O<tN~JHRXw!ptyGrOqkp-Q&ar'
        '5urA`zIyU=E`<0A57JHS{q!wJTL`LS*A8G+wP*h89@$2-uV>5$k<tw?8|G7is~gjR;*V^*FR#5x_1I(DNeDa*Y8-f`+r-nE8?akt1baHW?m6uc;^EMyqjh$6'
        '*PIr?4i*dnYrXc3iwZ`+#DFrWIr${{bAZTJT}&)|_5LT~iMl(c)j@|_&9r&#>HD(hv^tLINkADnjYRgGc1}y!GU0k~EmX`G(wuMOb#hT$KOnb-*I+pbRO6s_'
        'aj08kTC&?Yz^Cr^X<@PFwB0Cc=9tt^^2wglQl&D-rNeZZ-|s;!^Z>Y^=5{pvL9Om?AX^0qNAxir3DQPf=oonTmU+0an%Sy#ZG2FN&j{UJYLwFtZ_Q~ZKmw<C'
        '5)S+rGaXG8|DkEPExLnR^Aeem#gO%<Z`8G!EGq8v#g_0(UCSr2YI3|7q^u5}1szignD2!<sV!!sr7Bx%qL1uOYIzDdlIu9pPr8%ZWaDY#8ycBj?xeN>nX|Ay'
        'K6CD*mNIJ+bUdL!bazr)u)T&vj0=16C$*?z2R&=tN!%V@wHyj8>IfWh$#}56Nhro&@>H#CG9HI=!qO49E?0Pgji6bqz{NOvV|!9NsfzUzRJDD$liCcCFIc?Y'
        '>HV}PwL^CgGIJ+;#uZ+~a-**$S*Vn3CMYF2J-pkj`t&&hHGdA%dJxc1KRf-l&jxY*v$e?hEKHqG6b<148!kSWrlu!-xcmgndD$Wh;Td|-Y77kH)2RYl2#<nA'
        '7$!ikKWVoc-^Ev@q1rc)1mSk@@My>Rc+jq_UXU4U0SEskurwhc6c^wn`~mc@5yYMJ+!Q}MtZje?32d6kHlMHR#&@^at!&IysVeDaXkT>=k`wYi+}SxQ&tvq9'
        'l1I^{QyUz1CbMoz9_L@l)qLVd@|72u(NF?+=4B!KBikDd@}AiW_II=Rz*;p_5AIR*GsNN8(kT|*nJwC3EKV|jZl-UBwo!kDZXYZde`uRc0cM*k<69T*35J`O'
        'F8!F(i!}de41|wxm?~_}6L}A9A^rAfZ+Jb4Jsa><j(>|>&>rk1*P1J%c1XhBRB2Q<{Q{fBOb?hT)d}l2;6sLoG9cTMbv^U+Zbj&<5u3C!-I*=aoXHRhx1&o&'
        'M%nrd;xEE$zIp0J7UG-e(jy$xk#iXC(3Z$*dj4=Y&J3F`Kb2hUh@q8L{F$xFk`CPk!zY)QS9nGd-K7eX+}-dCJUlq^P`I2X%4=Q=H=bTIjEK^FFO`n#qgG+F'
        'w7~36Y>mN?Tem2&=)yhftcEhPaEugpU`qn5PLI-Kx@u?_-b1ztuK=NJcGE8qu8>NLX-G+DjP4rQLOy!|N1f$9+-s1VnX#35iG)}aTbw$eVOk1~kM?Q`7GV-h'
        'S>d8R+?!08!KkkJ6I)?rOe*22onn%W_BwX`iJByTW0{BJ!8Ct&q))CrGTe|6vr6*}5y_p{l0b+w7{A%*qCI9Qw3Z0;ttVMv!#&tDIzw1ru$<kQZ7OCSkK|B?'
        'ql@?I-OLuhLo?q$J$}|SCNX<620)x=xaAWK-RE4?@;PhkL1;t!?Dg9}yTpyp9wYOCHZ?rZHN*$Jxb$S8nxAy#$`fGcC5|k#hl`CCfu3-}F{-$pDmG*#&BQVQ'
        'qbtCmC7Xp<wU}x<U5gjo<6dy%FoO>l8N#}`Y#7>~3JSi9YBlb5Q3r$!yaJLtu(jAjp#omic3I!M>%`s!bih5tmDvXKM&c0A`{efW%z;k34k^>Xa+jP(n;2FP'
        '`*QKKFkX5(WF=G()g9I{Q&QzLNl`zGg9Y`dzt~-fyn-3+PHP8Sb7k72`s*B7E~^h+i8a$Y7KPIt){bf}@91FKMfjSx-}MY;F&D|7Z0@uc|FnuBJZ<#mDlk-j'
        'H$8D?Iha|y3JkO7fX~@5`#Y^$`j$m#+wJU(?R2Es!`euvkt0h5clWa}y5)-!^<Ww2{;<}LHh7)%R*K8cvso@Bd4$8~yCV-Mi*$FfB02}mdsv&y#yXo1NB7e('
        'rV*#i01YR@>P>5d9z!6CrI^v7i}YY4h6*^RARF$qR{IsTf<?lfP0bh3E4Z-}1BWr5Ynunth3*Xc*Nbv<0X>GJ)M3Qcp9k_ndbmy_A7kMN?iF`dYYA}zUef|T'
        'JfMep4m{p$W7O$tY%>K!9Oe@ohO4n9J%voVX?21hg+Z}Prx$WkJL#c&TAPa*yma=2;XA6Rkimjz7?1CGP<vd<a3R<q6!1wN(j&-ETMBzJ+6fQo!Bic>i>UE?'
        'aFJfYr5UmmIvGC)1CSkHehs{Vk~^(sOh$SNew5iwJR8K6C7hTWJGVQ!1;pvDK-ASi<sv<l$AOh;KGv?rHi4};GdcE}YpB9*gx_-@tlYQFqkjmgv|BT>`atjd'
        'Bn;@JG(+hbjZ2edZPSs67e=$AdZB0dVhr12@YQtekw0YHm(O{r^<(hXgSdwN+30tCwuze$>_x%@X=;2RZAcF&arwzuwS4Z()hBSyOBz`ij~0J5Efyt7cLf*-'
        's4?DvtQ*f_Y+=0W+NazFFQ*+PNBn9c0zrG5=Z5^j@nxYp8Z^^1KJ@<2e&HU{;t8f#0^g*bUHcTXc<ZE9M>K*iu%pX0jopQdX?J^g?2RT3r|u3euw!$jtFQBe'
        'ciHXX0cN$i!4*9%`8KS(^LXAQJi#6g_}u9<oB(LyI=vgox=IYiqD#WdXa-&$iWqmgj>xpty9FSrqDsDXO2Z7zw5+rGhR9IMfz9N!=WhnK*|J+;IS*Y}^9_*^'
        'cIB7inho27b&WJx0yebFND=i#7XoCJiJ4`OeWSVPW)Yt0m<`_#xv?!H@}l<b&G$ow;Tk8273Ivn`|?BP5Q>%zbuQ$sxkxX4FCSGe?tiO&XSGLxdP07n%fU;='
        'L7NQb;AdyIe^;`FI_sPW`Sj-59X!<5S{&FxpL_h4TqIZ)^z@0y3vS3+$A+DVWE_>w1-3O8!kBQd(IJ+LykoWSR0T5e>P-7i;@fKB4Q914E`?{S-@${{HgHO!'
        'jS>6~9){CQL>QyR=$oeysznMaT%d6B23HHOWK%C75G~P-y%<Qu0oN0Fm)#bgapSa?&}Tkpq^pI8sSG2N$eZO#E&^jqR(jQ=Pi_MbGd_C9=xCB_lt<4ULqys?'
        'Cm(+|@Qf{h)&wQ=8JfE~c$VWaiMqY;rgsPL)ec}k)`ds6gIC!hr#W|?fi=5<H%VK;lsaFW2X_BXkU3f8q>(#aSoeME#k;|9o1W(4mbtxj4oHCQ{Grt}oq4Tr'
        '9lT}2=^=)C{wcR1_w{pJYWp0r^&p;Md^Y!;4@}|014EJcK#-aq2pRGNE?jvsPpuD{aP0wz^TI{qmott1N;RQs%EN<pW}&L>6g79a1Zyp%hcp*_PeZGmHRXbO'
        'Fe-=LUfh4qP}gnqm?m`~G98^bZUe6(W(7IZs5u#>3+go!X{n~LT<78R@Nlmic=-bO3C>Das29vw)HI8jgoH9ZtcR;Iv;;DLRq++y6q$V&Jpq-htFWcn4aq|1'
        'Hrb`FhYA)of?oI<X|Hn0dH30{yG`oS@$Ah|ojzbjXV(Pz)-ERR`-(+$wkdXvJ|8a_!Bfi$xAluD%4+T7ODsHq+rXK$zTh1tksbCiP#+D~2H6A{-BLW73+}M)'
        'B?eY6fC*4t6J%^(@rp7mo?LW?_Kc^~z}WG)IXl3X7*f5X^F@JmJ&<*Fz)(SU(}QoDf}9a~Wz3dA=b9i>dVo3-5V`pIwYn4-8xb@*{o!oD<Wbd-HX&X1Y1_O^'
        'kom%3+KA0raJzQd0$h_V2`HAX4KfOzYGA1&%yMmz%_f;~1K-_`u$@Mz0g}?mc5RSVP#M3_NL;5lVnv!+Wu6$X#!HIASEiW}(v7+^&z|sCs2Ou7?hj<}nEg;Q'
        '#EsLe$dI%8sb<1cwVG>@sy>&H*XcVKPIriX$@fBj#SR*_Iwii_3c0Q@*Kv_b?ocz!;IR>ub^}*tkwG(LV^wT|x*KYyBO7N%9IMB0HMOtQOf#(O-x#Mb)ev^V'
        '8#}~P>9S+ZrZv*h#0f|z*9kdeA2exmGl+F3v=JBTN|F!UUB7Ynec}bVGn4(UV`iK^RV~n4dm<7nET*$JqNNELF*gt*3hso~tZxxh_Ik2$b_8gl=U>2pS6b`m'
        'sQdOgAhmyv)_M@kFdrEDh6iSF@qw90dLTm04|ELW0Tr%3n4h)>{kQ%E$$7~lar@E~l0gS<)}x+g?+e~#axt>SH%_t_J$P3Pqw0nw2CSFK>b7>&mZRe{<I+;2'
        'kM9a`i4&>9xFmyad`FDVG&K*+o9VUktkF-D2bIp8)x~%3+73VT;?_83^YLsE<C<nxo*uyC1OV~WSIC#^p+b~&<1`t@RdPL47#px3YRikltuDf2Qi<m<W`-~y'
        'T|QnXV-vF}-GmFVck}UZS*^vW;HM414!yv5S2apNiP@_kdSR~t$(}m0eV05&?a-wLGbz^x8LMgJ5Ht-hV~?%A&;>IFK;?n0x*K{yMT(Ke3^vC16Ks(yPr{UQ'
        '^2vA=-e`g^BQ$bJdfk~9&9YU|Po6Wz4fl{)v*qN57Hs;N7dj=IIc<-0QD}UHUNC6LQ2I{eudmFD(v0ScGXC8CcIHL0Fxf#a)Je4aimxqv3R))gnAOj(wK}Ac'
        'oOx-CedX8UdxEilI^D6q;%jp={-$N@bvN-Mnio*jzowvWetfNJvxK%6W6t8o*J}4<qO8OD>|k!FM=mPw6mrQLT`nHPD9|>&JeaU<<^`-tsyw|F?IeP2sE6DV'
        '`Wqb1^P6v|HzEX+i9vmx)kS&<ia{W@k+_fMLcNA65+INX5_VHB0;xYFpm5H++6%&x@W)eet|jO;^U4TNfJvFS1T1f?$Lpjb!Gc*zcd=fhKVGroYq?}M^a2e@'
        'MWtlXEiTl<OH*G6pRN;RZKMZHnP5ZfU?msneV=-P&0#Pet`$$+L3-Fuly0(@dI>dL+ju21ryx$Gc~u>#hu|8g|A1byoPw(LBaQooa%P?+-5mnj=w8rUuvkq8'
        '>fPqt_s<Eb<8!{&gItCfK70Dc_}LRKrjK4CJI?k_jT*~mK|`#cS#aA%#Wg~{Z@?{VcMs#DmnX8Zor~rOiYJbOu{>6s%|mlGOvf7~&~82*(!bhu*>o+%@*8sX'
        ';2gG!c#Sc;h-b?3Zr5>SWn+s1;+qHObfqv?S?$7e-#H%Rvsn<x6|4kYI7eF8%c5bPC~Tv-`pT6?v3IgpzecnAPH<9KVIjGe$7s4~Hk(n+Nsr&7S(ju-Vgzm{'
        'OlvukT=<600&`;80jGcYmQx72Vr&UvH=i%T#&2Yj&<fC-AAAeERBcpC3>!O*58$*)xnmttRdYFZS^>~5B6s#|D}2GXh!Zv25DkIm!Z$6qi5ou72GNf!)0t_L'
        'M$VcuqGxyOj9L$Ekam)<o^8fv!>+Gmx$3s-y6rI;+O=8bxcCkG8r0vAIKBgL6<;w1Hz}VR!EV<L%-bMCuq>vF-?SuPZ9z+cAn$hTDlMjA{V39-JOEdQ<$nPz'
        'baxJ1un`<qkE2-@9Rx$SU8my&JF~>3<9JOLf`bidtkQZVlx_s4KfpT=B{H0NXhAqUYxGKL>7WOQE`rnJE+d7PFI08a6eU|&F{K)`3b$FO>VSM5Y8l<W<^niE'
        'ub7N=BQ$3Z!HsHW$<(>wB0hNW7^ejfH8_zN%DCfLlDmNYXb@9zX?8H0s1I-#uE8}$q1{8?jpd{q#rr~Vm?oBHi?F)}DFS&~FhVV8BFmXuvYU0V%8X!G+G!it'
        'UL;1EU&wEnDdp3ZenU9a2T%{S;R`Q%5H8(BS&-n2c`AzSOA5<&tS=E`Ds*Q0(dp@DDYK~&Q^#o9)6Y%>7q3(R-M#arU39&~MHCCxIGb_XUn0;GAeK}&KP8uG'
        'XVUyvOSK<mS^peiKRySb&d<SF@j>W9jGuciyI*(b_O|<VcYYzeUw0=t-6-x(r?64n4eM>U>+Z&-n|62CbNiajdWbH#fKF9yL7qgGiQYT6Jx3Oh36aUGJc(jy'
        'TMGuvEuiS6bGo<S9BnRChy|A%6zCqFGlyTqw8q8r4DT2jqgKGT6TMhS9-cc|if(%jX`xw~C1%TBd+xPl3APnX&+(l0<ZUe2AsP<-MRPN7LoBLsV=(2Q-PJsI'
        '6di~KB0UxY^Rx?IgvN&M5;mO?wcQkpTiCp&u~@X|8^Ix@I(IY_6ssBgS?y&=eY-P_HC=t-U+T2U^`t}P;YFKd58%OmD|p^bU~_Q?vXSlw&AtQ!-R;lm<!I0+'
        'qksWC3J>AYfWa@=bQUKob|F0d0a}IDMAqBps%0}sQMf{X#;mP9gr}3&_Md`w=EVACm(W1gf&Up=33nok`Wf3cL&+sO6IqZVBhZE_x5NwLoI5mw?wT$MXA)O0'
        'i;Fb;hN>$+c|r@}CG<e_Cb`$$ZPC%Z?2H<5&bwsA=55lK;fx`$KS99)c!c?)sa2)T#&-pHc=X|yLkSG?vpeHhI(@<($-+e2CEv5JPM@h|5#SM==HWXXIHpQ4'
        '=hZyj919&J{2hd3?b7fHtI@}Jnfd&<1fMQ=hvgu=TUg7N%!jnvd>tP<RKlZrYT0btQa6sF*|U4-F7S8sE>(PY&b*Aex_mE+;$$%1-Jmk-tlJT4GjR{ySqxt%'
        'Ii}87qKEF7V`qlB#2sf3++p2~*~^64(VR@$!VsIm1&sxKJX~z|eTu~(C{f>o^znJJ9M_nIR~Zrud&g-xy4rJvBTTmh`-l_e<X!UO2iee`a%_0*xdNGNyo&T#'
        'J*_PK6yz&tQ%~5|Ji90l*)<i!?7nDW$Ju)upDiQi=eX0=p1Y08iVva|R(tN&qc`TyE^iCj-5P}~WOt`7UBK>Es}TEVl3N@PCZ!wN-8bOE6Hw>ng)F2eJdMtd'
        'nwbf-Ykc=g=BCd+Ey>7(dKf8k2C*p6dbvmsi3^=}Tvl`OfL=F=kU8Z-aCIAZ5S~CG5P?q?=vPu1)xsp_lt$DyQDw6kwHc$b;(Fjw0qJ#4v|G-IwmpQsYrF3u'
        'EH5plN%)eF=9{7<#G*z{I}McA+O<Mh2Y@LVy)fGQwYwl5&2qZb<}P+gX#0x%h2@W!u0%hI_GJ96mOX=Ss6Nw(NAA#-{6p2y+6g0lbRX39mm?`yK3v>~w<mYB'
        'WDhKtwDNsWhlM*#y8@roox0+@(J9`mPWqD*zA+unx{xwqzf>R5H4FRG(kv&FY6CjrHkox`fOhg<HlTy0N&pd@t=5|h=n4knEdIf`&jWM};8_BwY|F*vV<9?A'
        'gVh~`K-67=9X8!H+C)T$xodcbQ8G;+o#N?q4cmau0!u3?tmuxDhv>Q)<>R%6&0MP<q8l*hxReUt)NR=X)C%}~kSEpMWU`2BoCP>(`=8y7tT2yljAk)-9N9y3'
        'a1`JaVy_b~dW09GLq5g`25DqGRV)kBwTWYHw0M<Ej@Jv*k!#kC|Jj)AI2I_veHfes3+^FX%5}V>TMXTjqGT4gXNT;I8k5OuJM(m3s17iuC*8qzCr@;tx(Wq!'
        'B-&HNp?I*aH4BwsoEgsbxnLdD4~nB~DMBv4E`6U`(ecaE?vLY;{zmbHv3D-<+Z2{p70R%wxrPJlZk<$@!2t%<l`WBV;D9=cp<>os4bpe@hOPzWZQ_t97mCi>'
        'UkVj)f?~oId!VjDlrjr6YfX8e?k=Bxfx6pl(+%qGva#ZWP=yWZ?reEu`RMEx>t{QV1?ujVBmJ`~VLPGRG20fV`!FvJ4|;I%0ebUtL3Z<w(Gc4@0Ck?n@WOQE'
        ')#Jopn3MhFpw`XOL+ROw97rcA<g0yWvTZt0B#^u62^G(##H&^X`{IcVI-+hznJ`?TEXHvtWhM>Naax6h`^2^FYfPmLt1IIme_E2HkLkT%@w1KTaT%5Po|7}T'
        'BW+SMXDfUtFJs>Yn~iEAkl8Z|tLVYHj{hpT5Cgt%b~|@tKswI7Fj)+qv9a+NlSR;Cq;QV%^8CyNTqqAPMQji_ZyZXb1@i7REDPgB6&#3}&}yBIH)Y4JKqTS*'
        '=uL2C6eR8v8yhU@*6-Ts1%fOvc~Y3Ldl=6srnTeMWU4O@<RPO&)jKj>xt=|cX99mjIf%YaOV|bSaGnVmOA}o_j*6?kZt*muL7cO2=IE}kF%$j7bJF2*;m|CY'
        'hlq`>8X$s@*u#02-K4rMb!>H~hw~^;h<{=#5BBtMUS%nh2j8K`Bp2s(+)-i3Qg@vrgZk1U<6s0$4O$_rk}J|ns`agDWNAAkxUD;=^OKhN#KtVSvsnvS6$ZiL'
        'Pr$HyNUt!)B)mA9u|V;VUd0)%G9}i@nv>hUYvzH{@GUmxuLt!=$20$F)B9h6p1@#blB^%0A#i4bEu=@v2?JhT@KtW{LV7kjgdhqr<s|*TkRCqGmJA)4b-2@6'
        '(qS-C==_-5ziUSFF3j$*b#Z~-_u&;4hU%zhdKf)=9rGNs$Shb5U2H<v7$(6gKyd_@zqnG_IY`!|C<e=UKu_m>8>W}lC7qqD<$+RcC#QTHmjO%LVM^215-#o2'
        '^|~uq)aw~TD=O8I%AS$$(}8+%1lmf#Qe=G9rPtjYa+_UumvFj}-fc8id=Rb>AA~D>weP-nb=&Q`JByIrzPr<wej&XZeZrR?${pz~d>*962OYTd1k!o=APeV3'
        '1n(W~A58aCNW0_T^i)j6MGW>u{ks$@@MUzYWwi4Lqa$teXbi9fR|guFQ9YbT3>Ib#!8)uZc~e^Jk}zN}ThEfbDJ_PN)8u{l!A^&FXZA-xa6G_4D{h7b)Eo%2'
        'ObSw*F4%)K2Ok+2JkA;80(*xQkPG%;sW5FrcXnEmFRZ5mEo17X*AAPt>|wob;jqSjX6!dStVhsQG3H!}7mj+KpD}D%!*Hw*8!uk>X0&F4GX*Kp9LzF(pF5c6'
        'WK9M}?q?wI!g@h3nwdFcz8Q~Wzii)`0O^Pwy|(71l9}dBr&@wka1~>$T{!ZEwO`@y(}zpK!}t-s7HcD4B*n{jM(;cc3mxyy)46AZJ?&Q<Vx)mn1$ba@n3Xuq'
        '8GW;Jnbx>e9W-4s!sB?gYFJ>;QjB@=V4RogfxSdF9^LZ}-V4b^dq6lK5$AgwKH9_UIpXu(NvJ6v+H3eU(?8eZD6zU=4`B%N@&t@+F4iN0j`1sI7p{)NwD3rH'
        'aY0PUMS6ujhb~(I<hn>te<4_|7b?}0_Op>*DsYu}xln@nNRR31Afrl$$mxZ)fS#~D)R2a&-f8^0p&sUkiDQAkc7oFd^@h!anmO1cx2eaNyWs=e!<lQnkzRwW'
        '0e^ynD!E9HD@oJLk<J8=4fS3k>)B0==Z|XdQY_egsa@f`_U1r6?iY!Jy!)klBs|Liv?R-nM@#oYEXcLN?t$FL;<(+hD@NNiAu-1@NVx8xArMBgk#4H4CrX0Y'
        'GDx0-CFXMQZalqK!45xxvSG44#Ni>mn^>eRnKd!Kg?DRbJ?U)mzH72k-d(t9d=Rk^A4DwdhTiwayt|!u=kfN{&bu)O**O+>0@IyiajRMgPpEM5!4Ne)Y0BjX'
        'h|bFhSujud5+R<&;`DZoViwF}q>2+$fb|_?ap`#EXao990I2HFoztGFC@vw-#8DOU1WxdEcu<c>sz_^`%*c!QbXyE!?uJ_4SfJH|dKLCQlru{8i~aBN^g(U`'
        'V;eF@^YpSH;raF-7wgdhCVmns6Ka*}p*=ijOE9(uYzz<VVFl5RcSgd`!K7JWkDE-0g?_*SZ9K5o*%Gxc(*J`c>47~;+!ibhk_vWucn@d1WUOhZUZ)@ND!J#t'
        'a1Qr6Mu_o>_b#()#{thQtOgXKXeL*~Rb6Pa=*R&o);wqLrEH7&Os9vQNH|yY!h4xn4|7*x_fn?^_p~A5)?$X=jJZ9yNB6puYB0>UIC*fd)AkQKkC|DVQ~Cw>'
        '1~DtWTNcK=aNJ&SFW{)k5UcAIJGl}I?nQ$c`g>H~ClPbOJ*`k}w9saet@P%>J?&V7=vE-o>8rcY9+LtsWYVEBxW$8eWE$!Y6Ji|BP{RfH2Diqx44jhvA+9#b'
        '0y~F+!u&=!OVbAjH;`<uF5uHyrq2O*<EWS2A#R~`;lK(xo#*Sqd)3CX9BEWJ$pw5cH@L@GoS!e>!h1}UsSBg^m>d^8L?9U2)?zk!$?fb3Qeb1vK0hu(-xuCX'
        '5dXD+%_A^15APLd>1p}RMi=kV%)uKl7{@ZYc<=iZi@^~VNLr>R6tmab8_0<wOt*32oNjw#$fP>F(W{h0NR~h1qivFcWGf-60U~)GDJ`e1XiKLr`tnF2aRqUx'
        '-nWpZtD6lS3IwLY$umeHIW01U;B{>-Ef0-Q#KjalzKbv+Y&-pmC8Nr1-P-Aay~6&D)<~ES8Hoq@Zj<WQ0QWZQbPaHC^RnWDoQ2pvTlOx<ckA^Q$7jEg1^Mnp'
        'sNsRIA%3RBr3VAn{G>Zqo?tsKCS>>Z&}z4~a9{EpdwR`_?FEF>pTpVJ*kdz*piC;vc@S^3$F7XkXM@6V^2~y#p`ISvqp_f~PbW1^=N#R}9#Mq_A;{pB%5Gzi'
        'az=|7N%5tU+l@UkNRc1FMW`dWV9%%*I0Htg_@#MZ50)@?8z7?#Z!vEfIJXAJCNRcuTYEqP>;#I1SOmYfSL~HED1w_^Xdd1p3U=_+5cF3M?bYVtyK4DE;iVcl'
        '+k)%P#sM=DNj>+rd+@Fq=iPesXt~Q3-tnF#iw6-%nelvI%Vu|UtSiv<;GgN>J5Cc;19}o7zk&<!U^ZDod7OCeL=WI$gl0#VIY!3n0lZAS7%RaZQupv3MKHGy'
        'F5o-^Nb3szwId@~(o;D`ef7&mnuvgbkoW5Pu);y|Xf}aB<9l)nS2jpT>51u#?%w5NUhpmva?^?BqYjH6x+5!wG6QZ#^P72S<e4PX0#DxHHc`x|^rf`mUOU}9'
        '!N?8|Hk)khBo4LLaGX>;z1URa;S7pf&@NznMoEO<-et18vO&0540ouA&gy?*yUdrSWgSwyRB;R3={+O#&)5w83~^fMPLBYdWHv!qIbBayI7odtZ_scUXU1TA'
        '(IBTOUm}*71Teb*Pl%VEG|tTNOqN^#58~o53Og^mKfC=ty~46bEOr=uhu6=;M?G4&BjFU^H1rt3F}%$x-I|+9%UJ;(nH-L98hTjysaD7!@DV*1JRHI~P3&Ep'
        'eoUE)F%(plEA}{gC;>Q6=<|a{y}_*|Xu@3TX3y>Q^CpKZ{D)4{x4DzsxB2gI8+y!S0fJcw<Eoh0DNm(a=8Zn6oRY0g(!0y5-z2@eywg}e=48dsi3<zi-8%Kg'
        '@!9QdBfMJ+k?=s48XqVc(gS{6{ybYPPx^B80haS3LKeUi2*9S74zRJkJ%GnC-7V`cLh&!zLwL*qL0rOlG>F`O9xjprVa7C%b1$XL;&0GJBd1CiwQ6!d$3u9T'
        'KwI4ONf#2DbS1Xd>o1lE$}Unoh?k-{VA3(*%=Q2t5jTiMs<|g$T7C=R>DRTOa6TbMt9B3K0TJi2QA($A?Lv5{#VkJyP+nblXJ!vr?dI$cZxOXI2!-x`>Ci5)'
        '2RMu|6FNz!sCa0vvu-RX8&=V9(H>?n%x)$VxNv;$h4v7pS$rjaZ}n^nu5BVfm4{D6vP17)H!q^LGgT(rj!)IY85c)nMoNT8cxcb)s@n2(i?4AX3+>fbMia`#'
        '1ioDSMs{q7UWh<yoX%5MV=FAjMAgD4g-XU5da=UbFt8g8ShSXVb=!HQ2TbF&ph<Oyw=~8k<S!jX>6_s#{cChqHWfW3sSEJ&VlhzF4Qi*XdI3Id#ip!gf;G=j'
        'm4*1wX`1hJM@d^e#K+lUEDmkO+Mira24$m`JF=j1VJj@mr^8G?mhfWC!`Ec!&N61F!;QOc@gQGie?>jeu(fE-gM1B^(&R`Cg#d34@~N6;6PR4@^rW^za~R;!'
        'R%PEfJzrNxFCu}5N{>dy7u&KMXQF0=xK8WC1^Dp0DNs`N|A*{);ia2g3zbz=ri?uWnX7~NxMg^!GubXJJAhBiplT~Ok|fF14&cMrr(wE<g=NkT-oqW!3?2fS'
        'A_wik8_kds2M$%uo8LnE)Vag5jp^*0?@(GYYM2_7af;c8SC_h$$HdAob%FgIi$A};v*X|MTRM}_+8BSAkiVJXG7;60O1$OtjquR?&P2Uq!IZAh_Aa`9&v5TD'
        'PuCRpHa;sph+Wu#@76wMKJbGJ4?ITVXL)M+taZo_cyi^*h_ycG%e4p4&I=A%crUv6u43;=KNF=;bvt;saVB|B!@;L$`;)Lhap$$5O;$Wz=6-P_Sy~q@!$#f|'
        'p78x_m@NvVxjPnk9TkSkaPb`r7F%|Pmh(b7+$}s*;neXusm?t;ZxSSy6T=eyw3!wc;N3P$7r;X~u4UAKfwg!hD*Bnq4WeI=v^f+P<Q>YI=uT`yw483R^wr;P'
        '?G11okgG$oI)hy|cZLxcPzmRV96gL@e0&}ECT2g?EPG(9;+XNfPAk=M!-IG_&>(gIf|-qb2#*sUl3%jGt<#ESg(`DyG7)E}b{YgOgh%{{PIAT+m*kK=uZ5qU'
        '$wOu`7d?D8`BO$6n<lRF#<jZpxZ$*6^`J}6gV=0#^mrc*cUVg*8tF$m1hrK~cUTKSDZi{QE&&7!-Jxo4u^H+*&3E>&*0Rbfg^w{`J#?q9M1P<cx_;4@+y;bj'
        '4b6u(s?!T(Pit+LBe#r6+?nl~wqFa~3RC9_XD4@D%b|}Pxx$JY9=vO`!*wKehBGsH=&oD-0R8;X!da>8aV;h{jPP--4kt={&1<dx7zD*q3wC#2OU%#2<q|f!'
        'i|**WVwj0y=p?HzbO&%|T3!*u*WseO?=vk}{AgSf`{%jsuN_@SQHRaJgF2miR>7VfKu0)mq>`Wf`nmP2T`n47fIv!|5-*qzIte7Bt`dFXMsm%uKs`|L+kjfu'
        '`>7}Eo}F-YKwUSwfL>CDsAtajHW@=Sgpa%4#IxhGeeoKzYt@X}Do<m>9b;ihI@yk-GwUIJ4vPC?<@p#6DmC<HTpoifti8>o-#xp#c+-vHZep?GgJgvb;qL5u'
        '!vhDn_`p3RJ<y`&2RerGgaKC{%uU;q)?4@RnimJMK^#O|-6>Oyx)3fiZEtw(CoFcO2jO1wL?o3^Ns6nkNXXwYxW_MNo(pYZIM^8!g%miYjpB}BqxJ|GSVU0R'
        'neKzQU|B{an~#&mwJ}^~64)7RppQx}hSSRpH5+y{lCJ7vI8$a~nSgX;4j;qa44A(#9Gq#+Mq<)VX5PYZ;8%-I#7Q7c7sK6IZEg(5K{9Z)(81k3O)a$&wGFe7'
        '$iY=z5ZA5TV!Srf#aDTOxJYgg5!%e*T;G($q!6r(Mbg=VTdX_1^PK4&$Es9Zkp=q8YIy?vf(18*vs5Td`Sd{gaEG#p5TGL3<m~hh-6*b^(E^w$V}S3H?t<wm'
        'wF!|}=Q`n$lHR*<uEC8iibIeH^9cfS&n}9?kjyMtaK6fJkB-?T6hItzE>XG*#YIL<mQk;D<F@GVMl8%hdoTxU7sO3%x=`?G0-sNFgE$;qldTADlB=f8BjA5a'
        '!d{GLkjw^glsy$23X3pvL0n_}n4y`D;e}P04C9smWXgi!Vz>e$fWO9UrnnGpm_v)@M8y`}U@~;)H2fLP<nF3zGeLBi8XDprF6WN94@#h#_);#0yGg4+s8|`('
        ';bnZFsI{dJj<rlmI4#cT&1AhPY`6RpG})}?=3zKIKJ*%MS|Et<cy`(YNEpKc5>2+(mNV0%p2%pxUDb`6h1-o;2*NZko&pp(*$pU@TJuyDs@!qzf#jT1J{6*2'
        'Yiw=%tI6^yT&I+2yxC}mjlFsht}qhSYhF#aGF_V8oej;V+1+{iEj(9s1nF8-YGeVMqa0ay?k0*p_Rk5XaeNNJil3tu7M!~^>rL^a(OXKNT|-j-tT^3qWOq`9'
        '1?FxEZVSxaj!1tb+<o6>ThQ(X#U(EaWI?+RXzR5RAbCMy+W4m5wCAuo#}S<_=REt#yFG`U+2W$ai@nL}bPnjKi7bLv>v!EbRY_=c;7Ie@y7Siwippm5!*1%f'
        '=RWlL7R9dMlA@Ihy>*_=nuYBQM4=Mbry<&R8+6(9#UNx_0mZ|1dS$ULfEB`5EI#E9yK(dq=FK162AysUZ6mz$;mf%lx@H55+^xlZvLhC_Yldk<Eha%2F6Hj+'
        'EU7NzuHsa0@z^>+4>s-scY$M`Dhv6_L9y6`JEL*voW@V3`fe#?S~1$vi;h)&bs2Y|m=Y3+%sg#vH{*_7ANLjub7}4fRu72!zY;Ze@mkxIJ96P0!BBLoPG!d8'
        '+_myj7efX(;K`=k(HNm)J+T9Hdvy7=-!~Ev#)&;P=ML*JO!Io_*HnQ;x`PD(6$_`*v$wWLcTKBPn2L~-an8aw>kb7j#XO^nTB}dHBR?wADvAWZ`Lw$jOsI?Q'
        'vDWU>?h-Z-@ZFQnkml3wGOSOsC@3_(q20Y|E7(UTvGI#_hksBR<_UWdio95N!?cFvH;l`}+N8T|{$i8v>>04LNq1Oh(<&H7&2VM3`TI1BX7w0(*_p|igYdF9'
        'cIBHP?@cCT59jW>1~$wOv8qp3^MZXq4hsX<`-O=?cG`4=is`)0aQ5O!CRuGd?ePP@NSZ}w8N1qaYy=ifOpe*8ZhS@Hc*W>rq>{QToz<Za+nh<;xg%_<U4nfy'
        '@xsq%q|X=A4)+^XdS)9xU6T|oRXq_j_m&LgswpsYpc70~QJ=0G9u}Ewm^nlH3BH&D|0FVfEhRF$DDPH!ym8)*gV%z2w>hR8=H10(r3Zlv8|U4)_5O(Sd=2x)'
        'cz2E=8{^$cO;i0WP}msnmg2TS-rbyZi)il}aSP^sKy+SS$bxwotf5jZuQp9`dw3B;D!r41rYS-vw}%JS0XH*dY5G*RhnK7*5X_rc;D+e;@NOaF_M*Xn+rD;='
        'C#>2;yAJ0a0#ic}<@4-Fu;C=a762n7muQEbIu<7p3dZ!66vcE5jcogTs>n9k?#^Ix!91Z{-iAtA9E=8^Y?qm{CXT&JdfKAE^mm1_%e5;A?^48<_(W%GCuYWt'
        'BN0lJ9$cT4Xo0HO@@n5YQ`tAuu13aJtIs*z7G5^pENo<E8a~X^iAFX!gjyW?J(Pz7o9aqv)|i;MgV;eX#IUG}an;r?q8&+P#dIm!COu(AS{V})J|0J6b(wal'
        'nelxkJL+Od{DOHzEs#%&Lq|XTLO0Vc@XeSB8)+oFRJ%d~EN@OM7pdLCd3f|CY<Kx`!*j(Gh(mxl2%3a?k-RouAPKs_p~G9mi=53r$Lb84p}7j5ytPHO)7r_x'
        'OmuzvW$gQcc@Y0Gdmw_oe#5lWwqi)HTIhiX@;Xdz9Uhh%a*}R0(+&w~q;#})me<CEODseR7dYnNTBSfT(MCuu)^l)2vDt87gm_Pgos03lPqi=rz!+9vCY%<N'
        't9nnwOm|qIl!Mcq#p)qr9ium#vBLDYcK6$3*+LKVpCt8+0>J@&-I^){(BOmJk^}mNiL)RFGPvniV>~kh!1mGFY5L!uU&`%lZxQaMnYGbxARRIJpbz0OV_^Ds'
        ')dzisW0Sojr=!&deQ2`Ckk(_)7ZbiEPfi5lK#?HA>5M4Z9;bwmk*Qp9OpYGvD`fbfbS5ABunOLwZ@hvGS>EZi9A2O=S)R8M4hT`qZgcN0nLf_Xfu|{aj?hXE'
        '0vHzTyEXJ((C^j=ZpYK!If$hCS$Ddi-<@z_r<vW6-*$KJZo0aF-+h-ZJb`##ddS9o7Dz$(6iy1owM%(<mNPGB{(o}7zx-0nc3fK~@7}qIZwYNB9e}aoU;yOW'
        'rQD*d?U!<g*0x^?<2#NDm6>e$?&LPB$c58@lR}-zpWMFjQe3|jC{|DtGxxI0;j{08sTC=bXs`S1JN9&LkM8*FF6<lhKMAfMMl*8<x47m5<^>|knKHB$78P^%'
        'fbkSwa@ECsyiVF9^yR}f6=Qf+ugkw9A-tHIli=SuPT05)cVlS6#o|j{fraS|i3_dm>?v*7CnN@WhXQ4s6yOc}CeNEi*2V~ah*>m!DmGXYJjrF?!TgN0V3`73'
        'lo4BCk)|=ki+K@#qpz44LXrhM+w}DnnCNGs1>lcmUths+l9-8dnb>^kE1)=%hJ_Kq^yL-EN-5LHcInxdSNMvGV6im>)b~+`uc!!^Z<C<P`g9#q8d4+}cREo{'
        'YsW39h(xf^$iz?K8=Qw9nofTztl%>41QL)T#`MCBuATzIexvw7qw1O;1JYE?=znlb@>_Y|r(B?Ap-`dvZq<`hBr|z2!rw49f`jrPpi$|d2F+&%Y2JAS+Ied+'
        'bAnX7#vV3~aFLN`YQKyg#=AQ`H^zgZr~8fz+SzGc81Kc2pxObPC69lHU;w8~x`gLGxG)~%Jo+Wn+GoAFMHRv>gMVwtEBN-uiS7-22Y9)@gqGK#u)eisYxW3u'
        'SOMS}!0j7nNxv1e6s%Z2WxQHXRJv^J0ZAj_Wuf}mlT-i|$r+s1S1Mk18DGi+b&P^0#47Fg;dE4r(@UsN;bY2aik~C0(&xy91>$a<dQ<sq@wSu7?u<dc>EC%M'
        '?pB_#HM6(;w+-WN2dUvn6D~eLY+ho>?%ojy)43_o8FP1K6v@)P(2~Z8>ePjC`4#AGGaj_1-M77C>Q|t1lZfR5xz|`nW!fZ`JGfRTM)-vpfuq=WK+bs4Lr6R0'
        'sP4-s^v#hK=Aa9kd3*!pzF#(9Kn_hVJSn0K&!~wF<Y-0^rKY>&t0?Xa3pS3cSe4N4W)3-A6-5~Eu(UZ*hn$p~&A>CJqxAqfd0;M%V`4+Ls9B@BzIQxti-x1Z'
        'EM63C{CP8z0IlO-2^enwu4A(y5Xa95&t#W^7i|z3$<J+P+U6EgVDd8H67vpEw|~ceqtnJLbi*kC-XuJ8F-#1?+r_bA1356wz#(LelgYA4cvk7QL>%gwn6iLe'
        'hgXQ9GKzsZ-0mHZl7%(FFKxJ)7J*((w%$+des~%8FBz#@-}>yNY!Y4~3IWy;I-KGf-{Dt~(V{dMaBla`HZ|JAHikQ4!IDx~HLZOcv1D<L@1XbSSi=75lDD~8'
        'c*GB*mhWbk>$317YZzvCGb0L@g@@03p*uG&CTv?tfq)`d4ssScaB<yDsKqPA2V|)=m5Vo{McbYkTW9X=@NnI|1?gg_NAiXXr9nRN);6slsEMl8Xya@>uQ353'
        'unjIkz4%CNJKp%pHje1Jvd7B%J^^!ljzQX}u9$iwa+p?MR51w@##0JzPjfL{#N#E}$g-UXbIU3Qt;~t_a=L^9Z&XL-Q0HYMnf8=t?C>(xW*v`oOW5&IT?(ki'
        'Fzit^lH74E2eMT@P;HVgl%=!99^Fwaq#RxEyAE=K8_5QeTv}eV)BrTQI($yz`}V%OORZ1w!vjz0bNE1dkh`#R%<c?(_r&&&g}-g^ZjC~=@9~}5bjxOMr?Fq1'
        'ySpK0crsFrPa1IP3B2>tL%va6xR@`|$yK?A)<rk^G^F$IuM7F!2jV{D%SNfCGETUKxD(q61V-6J_Lc8_*DO|${Klcfw7AT?d+U>(9}@B_v|?%pZ0^Js|L~mC'
        'i&jw1=-dVRnu!}5F`n~uxcF+`b<4zJJEq<3f<A_<^)*%-XA6IWK68R&=Mh#<!HugGM8}v9RvB|ezj?=sz~4R=i>~)kA8i|&iPi%4LElTGPzmCUXVUB!=%YZ4'
        '$!f0t9q7Y_hLJYGQOO5=Q((mGHfeLZn6H3!p(RF4KwZc;SYQZ*GTc>Pc#$xIY~~0*TXglaggXeUQQR4U$OnD8%`}i1#howL7wBs&W;kq@Ch8aH!<0E;L>I@&'
        'l>P#JS`Qf~JC2Gte9(ve{L8(loFmW$`cQ}finV%Tbd?tjFZCR-ye+x8kdNRMT#89XIy-C|^JQMUV#10UU9)3tdrUxaWV>wY8}gZcQU!d$+{qWu>bnp+p%39v'
        'x{&Yta0|D4N7aB88kxl@`V(3XNQSg9gxm1UP_$}(@*kI!r?Z1Dd?Lo@q`~Z3k_kKyWPq@|-W{!(N{fbmS90?#v`?DD*~ANR*67Y>r}_Be(i={y+(LP}Qu4v8'
        'i7Gthh1otQ>#Y+Vd786qoJV{(Onr8O)2DMc@9t89H_oF#(mIApI8I9W#(6A5O8?p?f7Qo%m54y*{%p;z$1#>R*|??*5R(h@ZoOc}=LpXQ^8)9P_GG}KUQ*W&'
        '<v#f$eh#ir>2nO~R@2_4XQd~x3tLTl=hnN`w0CxITTFZF8M2|?ttRyg>fOm3!V_X#d@@E&PnvZ3399oVL>APG1ocp6z_%Ihkk<Snrwv5m<#$(wk*)0nw4m=a'
        'U2fiO|8D`kga=oo?$fvEz6;)afJSnud0Jca2Xz(?WK=HDBg7BZjai$P>{9b+g%c>Qd(gjeJvR4!u7n?|$))Dq&2hKzzSxNtn486KT<|cR!`7wHoXc*88OA`x'
        'u9$h)$rRjd4$Pp;YaiLB>v>EkmfWTA3hpWXkd{9|><@P`elw+I-bJ^Fc~f&?9{Wj7fT2iOi3{_JrMp894`;(@&uGoan7k@Ih2c~4kZ~~Qv$5i_1ow=VVJPqb'
        'AKK)4;C1wl7|*fAMSnz#33qIb+19vZhpri|UaD^LN!3s%Xj&i-i?^X;h<W>Q5bY7Id4j)8tb27GQgn=CX9#nt)|11w=e3y7bQ`Z>mF;?@G-G1v9B*vvKFY&$'
        '%WhwQ`0kEtN3<M6Sd{4!uDehk4+)<i3{sD>d=G5ft683H@asArL&hT*J6K|Y-`M*;(xO4Mo3wg>6emq<)um=YrnfN_8Zn-{mRWsaWk=56;)!jcxDcDCn&>*v'
        '*fRzQxp<Iv>I+Y7i=i@yWW*+KHqY|-RVN~nBit={YTJ%t0Rfv1x6s|RTGQDU<}_e+Pi>nl2pg+yl8xQ8T1%(1b4M68MOTTDB0(RB2>^empktBpnspDz9K?J&'
        'xum?iOtq!NpwuMHrN(RS@K$1EbFSAe#19_KpFOZmrVuOmE6>w%;49VwvS&8ey?SQIZp?=xDx_SUI;U)5clHv2;T@i_PNwdsT7bgv!7{ek(bfEde8}95(2-92'
        'jP0Lt*UjCC?<Na%xAtx$w9=F4g^l=b%zM)lUFaU?-ua7cymv2E4G;Q%@c|<)JsG#=C;hqd8QFR9Aq(#5Whq)QwqIS|mWB3~=Mou{qh8V=w&qqZ5@#q=usQq?'
        'vy9@h4J`IDQLx<ud?lLgTQ@h}v#GLkEp+Eq_QEUGo7H{EEtVr%5Qrzw<kp>XL32VFm3s7K_iw?iwrcxosBX^@%U8&SkXpx*9NB#AuHu$I#K>4b+%JRUHD%F_'
        '#_$f>a_HS1=GsgsW;3Owap{UN0+M@662hp`o#rASMr=XFA6oHKF5qGrQ;N8P>DnG+)HGpH6M-9Rbz?4?@fwU`RK5{oXfMa>!-DCeOUfh0yVA}r1X;L(TWz2X'
        '(5Q!=&m``J_uxnkM4*I}O;?CvPJs9uYAfg`<#P)$Os1j>fz8o<#Vvf@0)02Mb1&X{Thi1BjIk7u;wG5Uj2Y;ICu*VS0ls8x&q+ccF@o9EVI)M&!LFv|?h^DW'
        'DZQ|7$&K)J7{b~@3h9-zJKc;6-0~TFqEQ?tvRn}t7&znFQj-ONx<U-7d!!`bI_x_h;}(k!0?${~3ohXMKH{RoItTl7KwI^M7=&IUQq|`p67>Kd4i6KOFy4CS'
        'x?JOfMynq8qZz_Evs|7{`YSl)PK(bCp6l@~x4-R%*qpp%opDk12D#dS6PbDAW$lq2z$Y-?h$px3wv&{zHW)1MvC^ms)|s1fL7;I!85Q7kO}EQuf!A6HuuAF~'
        'Z~W!3f*FFKGPLnCP-Y`O;*k+E;pOEw`7lDad~)q}G?ZNxMlgq#fI5PtG8gfYV3BEB)3gY#3_}PPO&zwq<Op|{v6tYuB)FEB@yteiy3O?N81kQb^UdDFP_LO^'
        'cBvP&LiCb4eZ;3%mMrxbx#2kA_cZq|+I~a6n?Tf^ad8);m7XLqZ2sPzneUe0-kHU1z;|yu5*{d4;{$m^dP1Gc4`!|9Nt>=d0C!%V$VPn0#^4om)Ok)<7vQtV'
        'a-D;4j7mMN-8SNj%ro^0<ImeqV7g6KAh{41$#nZn)7ma8`U7~CXg_9Uxej_C^lsVfIW`aU;X*Qu5eGLhxS)@GK}1_N6d9fp1M5usG`M%`<i79;H}iuwe(ktb'
        '@eaB^E1VA0Yn{jkH|ioGXc`m}Bpn@aWBaU_5+jh?q~azO-)99AWPwKRWG>nFS;5f?qOM+<T8r<qk}Lw3IxC-x<42zrT2(knsU{2G_^fCh;)X!WCHt^Xo1<+L'
        '207~RjaK*p5(n~}{xBD<G#^3hES(3|SGXB(RC&od&g6}+bTh=cOh|Eb$$q*S0WoNgUyg>p&x&A{3WY={@2T(nG2V<;DrEyhIp1c5$reom!+zDbS((Lx@rI>+'
        'xGpQIkeE$d7DE3f+^pf(m(j)bQ*rf`ZI+EjsvUt1srcDu7B5lZq@QW6U)g3f&a5eg8ITM7`b~H(DL2@cgezZrGe<xImiDXTzPP{-zvHUIJDI(^$KYdCQqQO^'
        'Ax*%u)zdAnaE(X^0Q-5s53k==U)--SJYPKy0qDfUj*YWW>njQenR_8VLilic3AWM90zljq*K04pHpCX-=QEe=zWO#<C@}3Kv+{FcpUy3&&;femIXwRguuar)'
        'i2ShdZLYH(^tEC#9sSMWN;BYLVvY$NwvO(4uF#e1R#p>M;Tk1pgxES$Fz4!*jI=ecL7`@yaMVZ5w_G75CuORZlSuR>(=cQSHX=*Nch*CZN5Z={l6sLY#2rn7'
        'TZ)x(7q!Kj>_YFr&k|m87;c}hCyeYcNSGutxvnd>8TT9Z-6f-L4&QCIR(g`pu+_J>2EbpPzFRA~@W6&7KG3YD2jkHEfInA0PhRVjc3pdb@Vr=&1^c3l^Agr<'
        'm`b9U8`<aVB`85eC*q2GvicX!v**fVp*=Ov<m!^1^byzHG<h~dPjhlRQQRt6h7R->_fi{HcT>%3H31+UFxZRJLwe1ipcyjJ>?t178+ZWX!^@QL<lUC#q)y!1'
        'G{Qze_2NOjh^TGgn#l|>yYt*+W>(caP<wM7^+={E_P*6}3h@@u(~8EvsG^2H^Vt{9(=|@|p9Fo*vyfdl&us7m%9_~b#o458V`l4lreNFs@PHoU5iJXy%)~qS'
        '{XOHso53H!1g@bTdRE{o93vpL2lUL0H6mg$UuD;5rJ=$A58^Z#z0?cyW`4D~@H0!v>F}93GhR0xqD?uhx)#vWdk{%BHG$40f3|FI=1TDcB)KqR7t+hFNiw!7'
        '$U2GjOCGYLpfA?dXgXC~WH-#85i?jiQ1J@v%!|1Vqn_h|<Iiw0V-7Y8)&uUox61c17ev3s5(#a$`{f|Jf#6@;K~rIRp}D1fx*~@~J1S5WuQOce@sK3-azLIs'
        'L2CJ&M!hDC#b$K@`<#5dfg5%Nq%(yPZaSIJeE}sTpHvjM-ej+%m$8qSmFhU3CdEttMPS$~b2eQN@fsMg?ckW8#|O8{19p~UWmAqepk{c$&JtpII;5_a==SqU'
        'G+RwoPZgc7JHn;YtrG{^YFvnl2kcse|7U0lR)*WqQ^CvB#pJ8`bb8yqDp)cm29Pvxy$lS?4`w8q7z1AnC$^hjgrH0Q4P4;p+N!(@X|oIMribQe2H7KOxcd2u'
        '3|`=3bPT4A!Bu1sc)`u>Sgl@^9rZzm{TAWgrJ!yrmD}`;2SE)B%YAVC4NvUi;sbM$^gy?o9|#@F15j8W%vIZyR$O<1n-?&$(A;g`aDh3vN)TCI(x;r=Ic>7m'
        'Gsck-()o0md0L3k67C@kr<2vc&>X>kSQ6`YB>2v5-|kS}xoA$$6`y7nWk0is7MOdFe9j)0>*N<eRkg-kNFJ6O)jUQRF#!}D;VtA4`lApr3Swc`KPAGPRmr2m'
        'fYjLLfjMiKzw*?~7t}*@g*z++UX!JQ4-d`}1d9#>zUw8CqO34n&Iw`}ay%=m1?K3`4x8@<hfUaa7A|GG9x6X}qOiWRa0#R+CfAxiI}eimFccr51i5WH#v`N~'
        ';IopVZ<|MJAFmeh!=<wqmsv|OE(>Gb)3$bDxdHq#zv77Ni{qz)Sxd)o++-yuHeXmSViSa<h9buw*6Kx}OEY>g6^n=KbW7M(JH)DavH5#Jy9%nqO*UTheHXOj'
        '8W2Z8(HX-_Fe3?<+(7feh{5gJ5rvCO4Rh+K`{!f3@8T~^5x{PmlkqvuF3r-ql4pe|h27f~-X5NqF1Bmc3>Y%)ww#lP?Fg6CevOM-4aI|YoS_ypiUE4^rnR_g'
        'Ow%(4)D+djb~MUNT{_ccEVp2X-U~rDc;NM7+PuKs%NT)d!*Xsh8{7f!A+dEGBiX0tnE^_{|0Ns9_rP7R6)6tBh879vg1ZS!Wyg<9Bt2|b;VY5?tpht%7uuov'
        'V7O=V@K9XgZF?0}H2xU)6c5^E1ESrOuB~{$uCNmpoN)p^pf0d0^u{T?K%3PCc9Fx9n=>)%E^f~*5up~%h#?bP?As*Y$V0YO@~t>``Q<?u!2rPYsnvyfU~m&z'
        '=zFD$dOWpHLG}ye-6o-?@j&DIB(Y(Ey!&Qc{A>=lFy5{2$i{egLe+)wZZ!@Y<K6bNzQSwoMyWd<<F*gCTX?r)VJ~}RVLp7D23b?8kPB>;=7GLbu3SCPN5(9q'
        'WV+KaCqEGb)5ruoV0=<e7up5-67TpR9TQ?_8*U~B^S@zfp2cFPnuq%iAN|rj<oE6m*@lPw=sr}~VGycL{lZ3mk+~ieJUl<oA?o(nG^Rko1wudXs&92Pv+-9L'
        'ZNu&28F`OM^nmu;J=ljCdN+Uef)1{ExUVs73}(z$&Kh{(zD^D}@xqN)-iLjGQ;~tA_MX!W@P+yUZGFUuaP&@!<3fEA3uN@EnC7`1yqs{dL92q-dvGydv5HZv'
        'CYXbU+rdMB)68j?L@Bp{*ZF;NPDU<gCt_i~L2?$>UsTN5m1GEOP;tP1HOD^>^kMP?%Zbe!ZIFlh@SD@C2@9-_lTf`-A5S3TAycj4Q$5&MDU`cP=>Q4I3q8a8'
        '1p_^j&T(X^9_k|;m%eVnOT+KzmGC|4qc4mGYU0N1DslCPV>TFtooc??=;1v=W0fibs(_FBCK7HsMFPTcx*ffND=wNM{cIV-gMF5!2(rUrI3*AEaZu2pr1Fc&'
        'Bk6JUn3cNrq1N1%9zK|rc_aF$?ph^lZ$-aD8KIIdXAk#PERdO4z_xBKN3Yoc@CAkYN%r`EJ3F@>TbARx{tKThz%cTD`33=g)GKjJ9tZ?TS|E=F`$7Ni7_qXp'
        '*jclya*GfkiMubW>ykM#BIcYI_A$!Dd?O=dDad>bN*y>d+TAKQv(=0HI<}_O4Lt1v$Yw2TAvU3|Vz{Y?7x*O)ak0bPyd@c4+($ppXG$2)EV86mki6Jth7US3'
        'N|O8tdto4XRIjT^^rK-xd63gl9FqKyeUc5^ap&A8=hEf4Ofx6)Rl5t-Wt41xFsn#H!X&AWE*7f0(D}eqYjABlpez^4-mJNh4<A=xE!^6a7xFy?+h54{6r6e?'
        '-$VXZKFDskfbYra_X55r6S<t<T}N_x7pz`x$xj-Gi}#+U;x62K>Ztx`*gh5NF5G(|I~78*aE}}XgnbF4khDipEZQTE0S7AF^?T3_TMR!b?-5(gyDed_d=-&P'
        '{cR>@f_2N@lD2cm#d=@;x#egcJ_QVS4>wFNU83I8F>0Y6u}btm*@cWmWW$zYDsu*{*xkB0o5U+Wh;^}ghG?&HHqS0#qeNnR_AWoXSWi~<DjlTEuo78{rAxfa'
        '3=y$FV=GX*;yZ*~E^lPcE=OsnM+gX>=y(d?XD<P-w#m>F8nRv2ya+F`*0IGI8t=xp7vRxs0e0}c?V&2btMnu}pZUaM%#!esGc!0I;(e;=LOgrL>=sYLuV&Vv'
        'ww!+>J6myvlhb$<$7pMj7BKg5q{VoNIvi6H#U7fy6MiusW2eCjr(-WtU5M8`lhihy%y6wFJXVCk;hhnOA_)&A0LL7XaZ=9`@#43LXBVG}^T*C1D#Dvycw{WV'
        'ZsXXe!7qHXJ+USp&9YaVmq?%!d`g`dRmW6yJvtF~9Aj=M?fy(lB4CRb$+6&9-|ZRN6?4OsEm7764nqRoB%X>XWBSnB%f8rSBC<yq<o1?L0A9y(*jN9?m&n3i'
        'o&HRx>NbL15?<$_#UCf}?rznqc<K5lfxH+mkt;64Fd92!rI3-l&aMcLq(i%YwqYP$-bJ<b8W+K}qvD%>E8{N0BW{Md$dBXHkfl9j+8lbb=iw$<+@o2R-Aila'
        'o5pvQPh*K5aOvkw33w#-*q&*xP~@f6wLMIiNb%03R5lrP`xM%ie%MjZ><gnkH+weaf;^a)LwfL%<*tlakSA+-o?6%u<1-J?WHk>bD|@O2xu1C#%BS(3cfZi?'
        'IX88|-DBuhK8R>oaQEo`yWsB8E-sgMr;!DBkK)wJLitI~aG9(;j>26kjK>b^kACiBMJ^n0oC+FQa7PJ%G7QUj%e#sA1$XwE+Uq<~dNcGaOL@;>CyVZ$rwA82'
        'cLbniU?EiYS^jd6G*W&XQ6|w|G&^sh6N~OV36(i-OhQ5ubjJ=x<d*#&o{XEJ$(riG$}f6%8Y-1^ml6*QNn!Mkq}UcU5UBz_)7rL0<bu6`+7L7P?rmHJd(@hd'
        '(c&YDKtsV^N48O?A8q4akFTFqm>y4Lzl>h}k`sB@7||4Lb`TGHSk6UzoMYS}(B8Z%1-F@@G2Y<JVP?p39;PykO?E#D%5q-A6q%F|=Cnsttj7covRykYjyaUY'
        '3OQ_nnXT&i5kY$=2V@8p{|MxZUDopw8W60qi7wiQRu=2!;?U@Rg~mCujavwiB9eSywYm#R=8}2XvTwT_Ut_1Jrf`oELLR6o?a`5}m%e2^<FkredG}*VyEkze'
        'fNI&dA9jVB1?&0X2BzM$RQA#Ktg;R+DF8~06x=jBH9>c7$WF@)wRBKQ3!*qea2`O9F4*p4+&w^VzD5=Asvjf*)jRq$D%_Te+8`=r_&Amfw?)$v*gvoyEqhMJ'
        'Vmsa^T<8nKE>-&IG3H`#3;yubbcSTRuVcOn?d+T!asT6#j|;j)J6bfxW7At2I^C9_Y9@sn+J^m|SZG&azluO7<A5W5^vD!51`0mu9;TGoA`0=zBRZXJpSBCv'
        'p@0dU4~{n7xW)ey)0)PPl%|F|PQ=WZ)0t2bTX!PFz#!Wx1fOErw<SfdxUGF0RFEayaU2`LT}f+{T8l^6S)_*;*vllr_b*w*<Dicb3TFIsk9%IEN7Id#ExMw<'
        '>-;XzdrD4Sp!b-wl@B5uF3@}O{9T~;Xcu>Z-h;!)#d*&ohyA4eI}WDgF3@}Ks)mzdTs(m~6-Kg1FMO3R@0hYsFF*~|WlZR|h9bS#+@A`8N^mugM7_YX&Wt7Z'
        'Vo%#xnxW!7Qf!E*<;!WkM+?gf^}K^el)<RC_FKIIb$DTdtKjNx%~_*zmM;qRqJcQ+f|<3hY)ey>0yrtYAeE+g8=2Rt7R7ob6WOimq;Hp;B<e+&DtKxFX}}8g'
        '29Fa$!`j+j_`XPwCY)_p9?}~2ubIo}C3#!2W}cCuNRJ{Vj(wCE`!|hSPG3~%?M-fbXMB+!DI6$h80D=|4(oN=**Fz2>AXJ{i}VK5L6b^lxGRTST~;qKFp}eX'
        '{oQxDEvFX@OYz6HTNY*Z8AXK1AbR+W`%2Dp?;kpL?PkccFpnuM<_m|{bF#!dcfmq}%$dfH&64!;_oO$v+wf%q>i0HMJV+2-15so+^COsSk5QqXEsCDM6e(hE'
        '=bZ(99-%=On+-fGk!@v+?$a$Sd*Z<&KbV)%&`El{G*@Bdrg=mR2fd`w4=-ngEvWczQ;c(!zexP?p<q<9(oV1ABaCbf{i3ewVf~BmoZY&(YXC3s>$ulYAf^GV'
        'f-?NQXB39|cwz2RlAou$3`SY(R_+dWOW&0|8aPu`GG>(`Tif3!`OXcwS;?}fS3jCGJ1^F}>mTEFjqNiG`zamUq$s%$v$POh2bA_c{o+2-FB<OB19v_hjg~3A'
        '@{tOKswlCKwg7`x$xdcdQlG(tThl-!G0T$PX5vz0Ohz1Znr#VB@h1Dcu#aePJ0{|naGQ|7urEWP8PinS(vtcL-UZPI^75^Xyr{2HR&~WRtEW_CbbDndW|w&1'
        'R}Fnn!KoMYeV@sd4<Z~c<a=`eUC8(37<Z-IJ{gQ$Ng0pY)E|y|Pm+gAc>6pe7Y;hB@uWbPj@V8`kzBxMe=fx@SeIC7?W)3gm|V<4oNV2-h70);LFD#Dr2Cbw'
        '1sbH=^8*Z_^4;+4V!lUZ?^Md(D4Fj`*<0hgviD-XM`dq*SN0a6><w~M?@`*@4y3(ZNPCN5zBg&_e3$lK(DxwiUCj4Y+B+okeNpyG=6e?QmIGmLeHZpNA?%fX'
        '+^@Rc{cDEQ_0AVv@5Ojub-fbt%D0He0B67nHF3h&*4;~~$nP(<hGTx+heEuseiwr9G9@K!AqgD09Tmm=eNdx$O!m=O%Wi>ERp<88cV|eOhIv;h83Wr#<Y9(g'
        '>?8{Ds-s<Y1E4Mmk8wyewA5e9UQJtsN9F>D1-^7|YF&uuzS<cN58~s6+|~|UnUSW7a>ibpED_JvTKlk+=<O-ZQjx(4h}sSFeKiefpEm)e;mvO^VM)ZRsH+)p'
        'VS$siy{$SSC-d;BannoK;3o85^N$2yB%~^=2Xjcqqy9IjdD|rzyEk6EEECx!BB6mCUlruxcf-*lc%!{1g?ShS4aOvye%Z&=FU(_xxHE-dj24G9&|?T__{dwO'
        'z$K-(Ob+mCCgGq#8>x6$2~ltZolKT}+=+vV9kA&6--a{N70_xMBZhvq4#d4@cX3|-I<_T2?;$ne;=HG1)r<6=g1GW~hQkGVPrknw={?!RU8MJ9Fmi$3lWg_k'
        'yl0g|IGK)%Cr#FLP@c<2M5l5{7UmHr6Pc&7$B&T_jd`RkB!=s%Thz!IJ-cw!_9)UK*pqUMVy{7GuF*bk9a@e-#(}*whB9ss+7;$?8a9MIyM{JpiFxkfIw;N%'
        'Kd&e+aGv2vh+-q{Uz0EQ)L=gZKhACk0NKTT+<zD5F)NJ}gKGcX%lMj>W}43~G1zk(JzQNa5_B=SMLW4AQ(TzGWE4*Xqs(1WUchc>^1gVkq%7?*sGF&RF-yKr'
        'EM1sKD;O7iUWFi=xEvttu*)!I+OtY7%!@4%G#+UAr7BB%wn$JJaq~4Cp%vzhPbgzx*}5Uj#d+l;H2Ku`s^Yvzb()w~>}8uQ?d6nFp-^bC`yqw6_MKREGeuDL'
        'L-$2}oUrIR2b>Nx_0?~w4=)lrbEE@=-9Tl{soI)pFB68mvF>&vYfLq9AZ5!PP96&TCJE7SZ(`_7b#&2w8kG=y&D2U(*f+c^Xip1{mreC_yMsPyi@a+?HFYNi'
        '9CiZIKkBwQjn)3lm{Ux9x7%LdnpdCImLL=mmA6d_GDdd2(jeUCHu@H?ACtTdHdq*Tq)Y2KMb)2YmXmsw*f%JvdVV+tGFA3;>6UPcpg55C1f5vlU+RT@%*J_`'
        'F-r1XrF?N8heWc|vL_KM?CY2Yw#0b4tqob`WYE}bwmuLUNQ{oczT)Hgb|dXqmXM?(18uFHM)CIuyMNq*KJ3G@8|yGfUM2M51KltJYPVWsTJdv?1Nf0+FoY;m'
        'GCDJi(Veg{MU<k9fdCx#b_dfgJGzr;Uk1SJ@klqH=gWf3!`X*z>#k;!%;#<_!5$ohOtPU%jXd%++v~XvljX~py10tIAo|(g-bH-&^kHo2(La3*nUC=pt9lXN'
        '6I>poI4t6OH2qz~_gGZA!qFZ~NG|8(XT@qbP&&kedAW4bY0W3KxpG2wDv4y_Ui`YVG&!{QRi-lboZTPpj|46gYtK|}?F#rRenAvXdCc=ZC%1s_%iq#vU60|d'
        '<i{f~)CdKxySz?*PqsrH@_t2pk)hH+(T+$7slZL%t3l$8Uv!n$E05dr0zTV*n1IKh*wd^O@HL)-M%q~EeIH|5#JBlOim^R<O#DF@7r8mGB)%`0pCs|&;9e*('
        'c4DTIBtGi@h_~!V-QuGb@?nrPm~p0kx;w6Yhz}#CKtsGz%h*Tz7V&-2N^Q$P`<N9HCT16Jutk@B$-a;;dT%;Y8y#UP<YOLp;*?Qbry^CjOyI;s#l*JpB)wO@'
        'o|3xm=C*I4@9~Mb9Ec+MmdvI1yGz$n9#O7Je2mf35X@ISl-XWOiiLT9ao1_(%Sxrj_^5bz3C=@G_KC?=I?I&NCnJGj_v^f5=#2&r>KOi`%vT84M%Zju6;8cF'
        'pZ%1<Q3g{c??=d5-y}q*`9L^2(RQakehw%0k4HQktD-(*IZ_Plz@9MtR?vr9Y9w+FJRVIr>v_pAB0DBOkO6fCeU!aJ^{A|z6!YQS&Ld-g6(+<rCB=LLjZ4L@'
        '1Z(9YB^pnWl8gBW6UKEMALE-()MCEsp>asK?M1jb)-8*h);@yjj`Cer`hZhA6k>6Z%U%Om(3c}fh`<w}_h^dxB6cSTTbUc#)5=ziD5Dn>TknEyQ)J<yZ1?^P'
        '1tcocqR@w`#3e+;CD;A6OXF%h(GsT~RQHkRg?z>$w#INGAGb8&g?yX2lCWNZc4zU*Ed`ERL@FAS@Eyx3#vrhO5Di_AL@4gAnaE&|!d~wsWHs0KT&{c&<FKgj'
        '(ExZ+-;=N0qP`akl5n71jRy*dbTB%X4|=WTq)=B+@J@x1Eauz3Q+9G+xNs^i%nJFQu`nKBVG>x_gxTI378Zep+IHoc3)=w~_5&^)f(w=P$_p2^@Xm$tfD6+*'
        '7iPtUSwY_;7uEwVYzJJ}54dm$E*w&-@d$>C`Zh3>(AU3(zU>Ggm=EJ3ThHlZvivEr1_Rbqpn^}v)h3|N$1?&2dMfl;L0`wGgL5aQX1lxV>OPWgO-~C?xFGtw'
        '44<<8GS}s!R82r1+8~Nz0VBM<6|?Hx_OK=N0t`Krsi2P<f*tKAVGlV7VXpn6$W+wCv6`lJSIkGlDEV}1BO*xlck}Q#51$a4UFdS%MU#|OIytm5t75*0s<T7G'
        'l(3sZKB$S{FN~{h{w-G$Pk{hB!4tNa$TA;85zQ{ISMFz#F&S_<^l9uwoS3ZhO@r>}CYvm<MIm4F-X~S$PW+dg;G;|v2|h>OSDG|lscdlcW3xY>lKF7xnm85^'
        'nzZk3i}?t!ZOqc*AX=sO%EVKWI&oxZW;c3Xxz2?-Y>K2FCY}}ZQR@EK!G>F0&tkp=cN3(M;H0jYkLfeJ3HEtm-X;PvKu2RIdp8NJwnw8X=tH4Bm}PLJiBUnH'
        'SEA8|@rcIVHf43iJkXj9Kl^#Rx*=cD&OVxtWTn99cj$WwT3yihn9G$95*-%wJvs&FdEhA*4$Mdnf=I5Av_~yOJ{g`X2c6e?f@ST1?^G1Yg1#4|oChCaQQvdL'
        'aADt9G*lCOZ)lhgDu(3%4eNWwuqiU^iuyJ(EQ<OzGAxSvo^YWB1%^VlaRWnH>ibHDSyA637?y*AVSNX~b^wO`01Sr$L&bbg^}>aGI~Gdj8{abD;~iQ>lESbG'
        'x;9K|vw}WaUL?9wNg4aB${IRj)QJKBV?{gSUd_ioz#cFvc45atjR_bb7@bz8Vm`wBY(H@?in*&mS2kcEvV<Fm8R}iN!4DZFdpc~(ZI^N{yGiONUYzUpURQ;D'
        'UgU!q?R~C$1!^H*W{lBj1*a%1ofY!Y8qUC}y@;_ig?v0EC;?*sxPB?*14ith1L<_BDB>#=)Nni;dDj6f;6rN9OcrsGd7n3mtByMPH%1?f&G*TgI4(q;4Nvt('
        'G;F`~9tF_poh+DS?v5hY^1|3AjK-TiWm}haB+09lD(OC*pRRmMBJfK4j2G-vtNF@CuLUDLFVv_sTnuO+!pQ^5hAO7{USeX>kIZ3Ksh&M~GRh)f9_}dDsF9{y'
        'dGj)jWQY?B0MZ7F=<Is!jfC3ajyFLPU#bxW;Ii+VSrMN-Fa|U3s!9{SDB`n40&jD4=V*Qu@Sy;wv`L};7L&YyFJb58vJHe&b1LBT;e+UpN4Z(b=Jp!0x_Iw#'
        'hCd&qJ}lmQ_6H6J#&Yq%o+KUUTJwPpq8tp-)sx0+J7L0pf_5sqWbxi3O)lJfVZwOAgz2DMm=Bn+9Fz;|0TZ@&ChP}HI0O^!Zh-Th30rt)!g#=h>3|9ILA9{F'
        'Lt#CD!uAe@{QwGwfWkZPJtN`by$uN^?tLGs@l=If^%0zM!YAtmVWFTspRU6Qc5wWRiuNX*K>DOO=GS-^>C$z?wH8BO+AZ5q=hbwCDXG^GAsPkkk>eT~ehh9%'
        'Env@W(cl@^HE;BECCb=3hl1T+*Ilx?@??yz==s{Vj8}<*J^RO8aO=ixEKAm_ShHY>kr;a$lJ)4xVI<?~{if@C)OgW|_^w=aeUJHGw(UGgP3^L$>wy3S!FrlQ'
        'sS5ZCtybG6X%~hddCx6bSUh4U^0g}7!=Ive59^|UQWfx_YHXO_+MnI`vE=llbKV-}<i*oz74Xf%h%_@)w$9h7c#mi}Oy`>iq%>LIGjz4*7pqIVTf5oE;ytj*'
        '!!mH64lya-^PFvuOk;X8R>gam!`bb^y5(+em@Wq#oKI2H3_=8Dg%1~jny6Lxdl7J@4O27+H2~eJV$)mz)62(@+_<<&-YaAf@rGxH!*Wu*$C<~oO_&zl3+MR?'
        'hhgL**p(@SOh*NL_$udQ7n_QIP>C8Y-gX-VgL5xWDd0=^OAS7iz2$W`eD3dx%td^U8D9Ay?O_q$qfPK4zDKjUlHOfP7V$l*T1$DCL|oapPyAEbd)xJA=K7us'
        'g(|mX@!m5{F5cT5u(QIw7beUHb;5GMg!Q0K*c1~E1$-M5Rt0>|E#&#$LSDf4*g{^!_c&U(i0>;Eib#!@4stnQ!urmH?SKipV#1<;?->f`d!?`k*+N#(SHH{D'
        'c)2Q9m4xWe;HhxCKhe^a8kDdnQb?#beca{h*vWcm9ychEkH9`MLGZB~u?phL_yn`l*$ui~_;qihTWUw-8{3fCx-$k34F!q4;C<Iij73m{F1YtW*j;bu@`N10'
        'RkB3Cm01+>A+z<6!AeZylw*7(NwtrN7DG$Pe0E=5kZnH%BloPB&;F%hW<iZ*+qo9;Rl3x+3>8m3RJ=!YU1jpgX+_rentjm9Sf~4rg|2un+iea!1t97ulJ{^V'
        'aC;70J8z}LtAL7h;S=E8!Y*;Rn&!k{;&s*feq>5(PSQ4FsyNgx%dVDRyf-~q&WEU+YZUJdw=Ke7i`{?9`ks9^gOs>^#aO!JJuHdFr|Qd8tHQn7XpY*WMQY60'
        '9sSlgHqnW8q?ozf(n=QXk&lQBwc<X%E07lMWml-#GisLx^CyLS$h&FZbN<<1mqmNjwwUX*orxq61$%}Lh_5q2i9H56!$;;XuBO#p3MK22v`bCOCpT`s?rY?|'
        'V2~Wimz%JYV!iAiIS{9aMOjg-_vEaR$9oiOp6{Vu<sj{$#COl&g?f)>a|`tzo74;S9+j;N^&XMsO3r=6!G2OC{E2zK7pzm6C5!c5zB8Rv3G)dNmV+wc!R1}F'
        '_e_NSfC$IIP~m(h!WIsQFdh(LIv~P)FjQFHk+2>hVS7iyet?AIy-YaYiEz>0PK1*7;<vQ-^v7Hkl3v(WCY{)_t)Hvm&YBkONATbzF~!I17lXonX>B1%0{46d'
        'aC!__4tc76u3a&s5nEtAa%%|Q!|~&jEA6A^Lja$Lnp7vck@x*z-5Q=rx<RNH_GtRKEWU}U7^qpst%DktPmqxw-aM!!Hc|ZIJwT4ALZ<y<hzj@Yy<q`&KdqZ<'
        '`NBQh`bZm&c&*zmFZ;Q+U)%E*01=$PWr>eK5?fmm{upt$kz34X|7`a%VSP7lHlB<5$l9V8Mx$&NrQ7g3)zD-bVlhjpm=7JH+iQ3qzh}jKiP6&N%A&c4DJ<s0'
        '5VK*xOcFvD=F5nA$Pr=?HIG|{^+G;UmE5|Ku$#T1v5?Q-((Z=^P@yQ~tK^MDJdsnHd+j$}`6Z005oMRKfozKTY%4Gbn}KseO;Ir)*o_^ay%L0tCB=Ld(@~W8'
        '#_9IMx?(<ztEs8ki-{sSD(Is$%<LKAdu^YGy9%k~!tp?JiMoWoj`=%>q?O&GsIPk`H?UsCzPmRp>Z6H|(}A0Mj@cCT;nzdIh?q*|G8OfGHA{<%`qBt_O;a-H'
        'JQVdk#IP>rdra>t2N@70y_*Lw=6h^ZFXnr4Dk%pQsL~Fwu)kNtenzzWT%-GmVqZ|e_uM+pCs0@pgeC`-(|T}i7w<hY;ZRH%74JPVVG9RL7!Q~*9WY^j7n&^I'
        'duGD=&V=oN3Hv(}jsu~|d}YGLdpi?K-b>%|-Xob_T2hQ}>&NZ52L*h%JK*e3D|U#84MxA3D*---=KXlOdabSn<XN%bI0WxiS`cp6CARKWg2IWv;ntYuKDo1o'
        'D+>|`w6WwoZ*{~~d7a*y!y2PgxfHxdtQ+cByyC*H{8+#@qU|(x3k$Z7RRZ6{aD^LSe{;=3vVrF#0fB^V;AL49?+tqtu?shRuxCFi+@r44Jv9$E%)NZK;$?hu'
        '#ADZm(2DlZ@!Bu(@@ly?q1P~jld|0;w`P&B*BBJ1OGFVS%K^TI;M4XrKLXTJ6zs7dvBHovOdDR&9yEkNz%Z=L5EbpAX0a8|=qR|=;GOoE=?sk=Tw8-}3E3T9'
        ')=Yx!`~h8vU7wtX9N=phHFo@x85wK}_6E8dZneGqbS)L^O&Yq@l{LtnWj~i;LQL~1GxvQSBwenD1RUDwh>(n?B^$P=6r8%6mwxw5iq!!iT$&P8WdoaXfX`l;'
        '_%Vwio+!(PF0U1dLbhw9xJ%?0?ma2I7ww^tpSW^Tl-&)q7VR~+;pX_l+-8+Ez9-w;MSF!(ckx0PeG5r@j-051?K15FdnLRDv6lE6=2Z?tAWD93QJ3;=IadzG'
        '%SwA6Q(Lh2420vLPB>30Yd<l`_sn%F%4EUb3rd!gk8m;>S=&M5SYF+saPN7TaK7K|g?mrKge|@g6E50&6qqd9dmbh%@56-kV3@ES3={TufysCW!ugJ3i}p4k'
        'l(3h-g}o=7yfmcXhMkh>&y6Th4`qW99FsKr%>0@!8x@&vMzp!FnXA`G9sm~CIoV&lhr_G{<?PxBJ0;Ju$7d|{bfC#)M|oN!yM|(kr%6O7r_x@Kpl0_5xqSgs'
        'S7woJn3vtO)KDgS-rioxT$nd`l(X%Ow(ak#N5?#Z`v%1=B$)SL>BV`;;Vongjnl3~T%b3xpFjrNX`W6IuVKH-7VO~R$4Dfj0zF&VX=;|tl-4f%i<bo@nQ1r~'
        ';w&*0=usb{5{Ckym#9E*;4U|K92jJpvaDw}nLK9$c0VF0(4%$j0D`_^x6WJnJ&k-bdrh+)Fyc_0mp>H{`ucO^sW8tTD4cg;W&5gaVsT+!#3V8?Lra&i$fDlx'
        'xDfkUl^vwWM()I!6OZ1W=?;pyJy*jdwBdLd?Sh#!E-(Cy!JeIb!mSa0#RJ;f!s!85yjg~#JT%k{5+YhII|MJvn~+(-OxixsE^NxHbczspkkoFQ!Bk^={x!sk'
        ';Pz*Ca|jDQ)c48b`V19G(vw9!JZS9kWU_4*-O249)7}Y_AxTiy^d6H7@)g49*=EDQ5?PF*yuveMi;c%@?fUzLdCGm|C4_ac-D7xHc@KM7X!qz8T;7$Ur5(`U'
        'L8)nx-822o1J3ygMeYlFr4xu#ktK`lp1JWv;auCvA9GM7t@7$7MRt$$*TMn)#drEk2lSWUr6h~&p6Rc?(_cHFzkWb}<DecmU-56D-Hv~f?aH@o_t+bbm*})m'
        'G{Dj%Rt0yA8>90tXmM}0U8^o*cLpo%-VN}SGy`j6`zW>#*t3-d+zr;z;o%x=16jb`^ciy`9(nAJr<WPxNX)$1{ii6Y+O|eZp^^-SrgD!DUJ_|M)w~}_Q%86#'
        'Q-4Ev+)ybPbLFP^F45l%9TW|0H;V5vpOtnQrYA~=>wgn^x`fB|Ep%kzoqdRkjh8oVb1RDPa!j?7)IeC&$O`YG8)+v}Ls%OW-WkFNR|I#w-jkfv!@mWpsEh>0'
        'qVSFY0*)1g9R_8#hirv#;z1)Trzp#KMAjE7w^-!F?G0LdXBUOHi>J3S)29H>?|_kU!T`4^VTMm0Fq%)EN-2A!aJu}1M)Q2t;wB?^zH^nb&kXt$=#Y4aT@O<M'
        '{Jyz6|BWlg$lf#zK{BAI@D9uV);t=_r&8~DM-iWs&V)A;(Ij`gqsHl9lU<QI_R89-m6F_R2eRrWfl=Zew!w*C<Hnms(OoQ@>t^G}Mdi8z01jJn2`VGZM>cFH'
        '=SK|k4aes#DOg2LWjUvZG#+)<N4F;7&ORx5^Vs9rS#v11L$YpbYhjg`RavgkVzz%Z-o#~q-=;|KF@klG-eYE0IS70x2VQWcy|?;GKj6WGI@1-I``E%f_uPAK'
        'ss6;k-ZRvx%#wOyU|8EhgIW$iP6c|;m*n8mw(ySZExu0-w)CzcS)}*e9WDpm;d;;=ZU+;C{ar&c-kZbo9R?TaZ7?W7uYL=9kCKm73t{Yr%*E;vK?3w}N0=06'
        '=EPf7a2{h{2y8R{54%iv^%M<73|Z|L*-zOmkFOl#!m+qgMw&x-D`zZ^Z4u9yOpz5WP>&6ZvJ4Rndmrm^K*T|&*`09{*dj>Jt*1y}AZ})#Yg(w6GM0DL0t_fs'
        '!`6NbxeFCXHSCj<0=>^QAxxJ{2nl)#pF<C4W#(om&ZFcwkwDn3wo4-$wv;r`D>718LM#gOcvOu(P{p=-6H|OHaPVk>G`#6kgD~0SHg&gdv)|Qk)-9`8n(X*t'
        '|LGnUqcs^u$Hs}7`)SX=9?-M%MKcD;$br%>uu0cR#Ykp!Pvp1-i>AxIy;09Gvb42tpE*d^(7|BplTS<t-yQYPh>*`pf(U^bs+Q*tI=04RzA<p$kg!MFJX3ac'
        '0d`cd$M~N8CL|E|0mo%*)5^y-kkxgMi&*OmZ!Wp&fuXqG73-nvCMuTYZtQWzi}mcWqvAyQ40E@vSTD0PWh`JY7Lk=aq^zBp0>FDHUuAgE-IA%!wtcGZ@&`x6'
        'L;@M2|EN&!F*$Uh9yued-#!z3Q;4i`DLQo0j9W{$l#G?PXlIp<>$0sp#KI}oYs>*KfE;-w(on3&ft@9`k;9ymLcOOR^dh~-*sgMr^ibLX4fglq;5dN6c`%1|'
        'o~Q9lK0hJDJ(|>efjSjeQcvPaYCpiiaX_{QVI}S0;<kgZl9mo|FdqyH9;B7DgJ-xMq?NRTw32p^R?^<nO1e%fk+9dkg}q1n=T#Z8t$=l^CI+de8qed9NH}Fd'
        '^tNxhtFwriheuCQM~HX*t!?kd2+fmseS5jlUj7V8(M6#iv9~ZkIFe$|?&^Z^U{Hm<JW0pOINy>_A!v_W<LFX=c_X70YuBgyAREjT!YLH&*?NjIs)w0=)3)`t'
        'aU$^8ZTJ-I(WLe+Ds`Sz73|rsh)xGM-sqmKku5VslL*3^yJ9_zFcP_F9nkHvXIpT?aG6EpZIrB+2#~<h)*p%@S&w+b5U}4X_`q}pdqf0BgaCt=Ix5zi#jqen'
        'G{vpzvYx#<wrbeLs|J@-PUqp!%^%b0tnEAYB0W~S0>9a^dCQ$GKW0Y_aqTsvvbXD9m$;t>Jxy6BmZ(6lMEBRhUp(*}D$t_==kpKPD(<tE>5{vUe?v_(U{6#P'
        '>KUYXc!<6CwjX7MdWdEi=d>eD?RyO5LcJ2x^l*^kDI<#X?2JZBmMPQ`M^d0y{NZKc%+y({B0XMv_nNdtbC3U9pl3iHm>$J`DDQ7(zI?$ORb@<rqMZmuS??tQ'
        'ezD#pFS1~I2kvz#zny_&Wv9)Ki;iNw!C}4G-=9hDj7hOxr~ZiCYNC`1MX{c}Dp)fzsLEd@>w1r^=u+MTSj$0Cq#R^Clmqv-GTw=B9;i$YYEM5ArSaSt{RtWF'
        'GmZU3l`kmPd-+bOYi<hm9)YkOluX;fwQcDD2=lvoq#eYRw1d)gJ9vcKK}<<Ih$(3YF(qBblt|e7E<xkjuX$BQz=PWCux!vFyp$=p*?Ez@#rD&X?}a@EyP`YH'
        'PYN)%CFb)%*yRS%VAK$YLcQb%aeGd1^XR1t)XM+{k6k1Wd8?azV5Hj4WZSJToVR$V6=FOQQ8Y4;;@)rikVs?ln$Svv*SYIc7VOc1M1YEG^DS~{(H@~$#iNv9'
        'pQvcBPy7NKFJrh3#eFVsrFoxl!Ls$c?{&M+^~L<zzTckg%taoG_qt(yb_xr`;daG)B)q0p$%^KYDT?=U4H?KnB4WF4R=k&O8zoSUAC-D2iuX`qlA?fq*M687'
        ')61*Lh#&G`T=EWl93rqAFCJmnyDaTtLzXc&Zl2RR6z~mn!UVJ>G`dXzAKZij2Z&E)D&DhKDdT2`*<Z^|@m{Sl`N<0_yVw-&A+xX#n-R0bSrqNHkBHS?YI_fI'
        'Qm}^uyH9OR_b;xB_G$pQsdo-0NwcCox4aC<$1_1biuPz5U;)xQSrt*y9x7wp_n>=DNs9K+%o9XxD@4gkhrzJ0-KT+rq-_UN!X6J5_D6OX<{rMdSTA9C<MWGX'
        'mqZ8Gd+kiVaMVh-NWZ))r^QzAf_W2@$3fKf@Ts!hqLAE8>!ZuM9%cJD0v88UZ>hu}W+xPCu<a&_U#R!BF<p{EJ#yO{Jt8~<njF@9tYwsgnn*dwbtvP22Iql&'
        'TsXkN^Pt>kb;G&6-gAq!9?;-V6#0Szz3n>{=RLAu3kNKCP%&)>xg<^Hk~E>XePh9Tz=8*b>DCWePzIAk#d(h`*kv+_2EFku=skw9Enz74Ig_(lZWB?f*5-R{'
        'Mk8?()2$IN`#Ug~vz@k8Rnfzsm67@4uJ2iKUcvr~d{frDThIHdlG&x0g~`L+4C2Ee_^%b_qM6m(Q*Fme9PS=v!RD5$YT$Ms|DVCTp?k$-VICGD#AS6Vdbf(*'
        'hd_LoD*HSc{%~?uk2I)=D_?ODi{iXSN*cv0H|{8s^LT38r}o!&bGe0i*n-i_bNE!rxEX8z$_%`b2qFpvc?R0u=+52nN=!vTUL~kE(etOH7psCi+aYl@0cG5E'
        'S3w@##Y#%CZQ3X~73D=T=z<$Wdl;(1JbT}>yF(8;S4~kKVk)0vG>E9Osz+`tY>^_x(Jrfch3scKaf!?aNqLQjZhCFd7AzH+LFbx#U<Zj2JRU)D-mvo&gQAQ?'
        '?E7Q-PZJyRmT?WoM_O?nB2OI93D9e|nYC5+w*|zmAQj<hFHTmV2UjsC7RtoXx+>BmRKj)vJ0M`2Gh|(lo`AibfctF}WRad*&vg4Ob}GEJAoJx0PKOp%eP#ia'
        'tY<$Z@aozgme7DH*h_fW4OVb0K|@in7qL-d<b-R}6zau_7@m_{OnVMUx!fV`o#OOroE%CK{wj<q(#~&o4SQ@squyg<dZC`J5|I+DomTK;RH*k@fhg^L_bUB;'
        'e!d(;I+O#?w;B$-<Klte$az5Sv)tj_TkpBW+72pn{T=F5CP_UpDs17MM_YX7+9u1T67`;OupE>I>p`!$9gGgDs&td6_l$${{an;#CW%J9`7P>gnYuU9Lt+|f'
        'nud(|*KV@9q@msYSB57<-D(4C%!~exZDA3=_$Xkn;MAGPkH>&z76E&VnoJ%CLW$xKtk*K*Z;6;NfKS!*2vNm!0&U+YiuG*svz-gT!a^;nn%=Z+3-8%MOH@T>'
        '@O!8_6xTB|G^JQ?+9Kb5o}GtRl=RB~2qSjz*fxIT$O`pFaub&X?O>FlP|pCGz1T1e784ac`%NHI@IEeYi9)@BP?G?)={cDS_3(;g;vLy%Xi=h`cg5_rw+kGb'
        '^jFDD9+m8EYYbzXBE3vL3mW18gG~i`whA%)S-RJ8g?+NIpl$W^`V#XGEeX)GuL;HNpc`4ONvLi!K4x}$7+_kN``@%kuYKg)s33t@MS3G+yWNRe?z77|y;(3|'
        'w0{H{<B*^?5z=Eq(y6pfS<!2BTMZU%B|<HsK#w8DWUmz6|9VqgtQI*#6_k_6Bvw%w3~%sTum!QjylrcEz6LyyTO<!|p8G?*IB(!0#KLT-i|Ryy-pBb5**FVg'
        't_t)(l;Y`gXl1hmy-KPa1|!vRS%O|6G21=TM@&&y_3Xnm>a%vI+|Ws(UYbxBc1<zu@AyJJ?A43Qk`3HzRiqaYQrPdo%rWjmcKN+4U6!!92F@dR8j+kMN$+W}'
        'sI&tZ?5`roauC&84w4+|f!AA&2P~KlQp@rI3!W!toOtRzvtU19!ISXes?tc>i9umINF!<KfClqHaq!^MwgW53b`VC=4#G&<K^RFpc!awSBT=N+!ndUNHQ%}`'
        ')Qb~K_1W>L>pf(FdWB%`#O%K<S|K!ndIfcDw~b|zpELyOc?Lrxhk#(sCP)uw<w~qpB`3V9Nj<k33Ep~Xb0010t4vnH$0?t)f9Qhs$X~E8qa?TcmCO$nxjUZy'
        '2miHgxMq>ww7q0vAxv>)yLS$H_EU%-?~NHRN-zra&_QI6mB%ha*7R_QMkr8PwHqaT^nkd~jCJs5i@im~d9ixJ9aDb<M%+2ieo7)PHq;!_EfaZho|hA7fMR5r'
        'HYQq}XYU|oHqH)p*IO*iqr)FNu66kOq^vlvy2iJoQcZPA&a=I|<MNV+hqYA&diFR?TtP6NNjugr&`Sj~8SX;CgQY9dLoVEy%L<iTdIfqNWw)_lV;&+(^{rid'
        'kQ{@--uHR6v~(|2z8an8gpp&vlOFPKe1E8IGX@%EO%KoSZa>2a3)2@_(_{1K1Ak2H5tAal>8Tx=IAMc9(Yj@L!&Wc*(8ldXO`@R3mo%bn3=PsfTCJ=hk&o^h'
        'RxVj~Zii1f6dw0m*4Z-t#`cbz&4O98VmzNv0|j~E;%)+cd8^yk7(_F3azn*=S^F^J;KAQxA0%0bS12<x$k*%LVX0jH2L(@0QmE6-I(<PNXD=GsO#1cP@5-<J'
        '=mmL^G9L9?(tGxEMmfk9DD52t`@4-r8Sfx?Pz$LC0S+}DfM9x$oy`Xvcu;csiJXjQ4(taUI1XCGKT+EY3h`dPGaYbXK4=mjlu6scrELchB<&!Aq#Z<%w1aYV'
        '*H5ryy!b8SH56SHSw4ADy$Hs0%K|r3wY6psi~4N0m7a}lI}GV3*}824>Qr}jkYr}y#9?yZ<Ju~ub+-YbY}iEL83i!ZsE8MQq*yQ<F}xVu8M`vtt|*R)cUynC'
        'L-#D$uznAtFokv#Wk^MFIKSG4REbZUK}FmaX4P=`fPC|9WY9UzevbW3_JUwU%c`e1&LD%pxt?g7?&^;Z$0ejU1DBM^&a61jtpR5Q=f{v3N2F6j_h|dYZK!Zv'
        '-h{zfNc8;3won*H8fZZujmcY-6h{PH_AFS^>xZH^Qo1Tq0EF9nKHH)=`<%%uudx%*S`@{(_#xuUoW|HaZx_WSI%l|icv(T$>n3?0_BIa>P7`_yW@0PW*O-kI'
        'B1RO(C4Vfr7n9MhsxXe$1|Zkz#O<~@3*%;R_wwK}^Qz*`aB`d!EAfM*vo9)kd}f9qvkTh|NU{PsypR*WuCYqwrbsTLUjRbv2aUZplNT&!G_wd8h<up}<$Mg1'
        'z!P^QR5p3s31gy(Kg=f)PSM<m1>G#iH4Y?_<`^TPHw!%OMvaT+TCme3N*z>4Ny3~@#n^dqx_MvB3g)P0;$Yl8f=sepNfk>REaBTNWh0Ar^H3<~vB1eKuk2ji'
        '70ErhdzFLGfO23qR>lGC&G(VOdXT(Y53(8Rfu~!|@3>bECIZg`ZcidGo^fv+OavaJi~LOSE+~?F`ObVW6L^p=(he%2?cmb31Ix#DkS@{=(nY$iI7^gE-=dtY'
        'FW5{NKH-Ai1<BznibIEe2sS%Ga*fYtuTdxadLIeOYj`VgthKW`voTe0-QX({#4>P@uLAQ33$kBRI+HK^!F5%XnAWyEmrJt88}(KHA_c)C+3gU0cSE+Hfd`rK'
        'LB#bXWr2A)efGWV##B*Zo^1^Fq}i`QkhsV6F3v;t5RoI=<*yp^$e`@`v#afmltp=o04AIhY?BRpxcS1oL>{q2scjNzJ4P<f15!pr=W0vy=!*039%g7h8wVGa'
        'aYh9)*}7~jJ#yUEi?}YY?J|LE(t_XXRG2p>L14`ZB<;nU#d&sl?KXPc{kREGmy*RcA$Hf;7|N2EXLrx=jXo4Rgz`^8G(+o>kO}*^AykEV*nt~)5>8?-q_E0k'
        'z@agsN`99eeQHsdmzXYtCLycd73JA_fjHe6)*iB?C@<qZ%t&RTOI`%!@o|FtWK7ZtZ^>lg@^d6okZNAov0y=7stW5e3CNQ^Ax>{aVqK>AL@k=|w5B4>nD{6J'
        'Py@7~@3tzJ*nXm%s?$DZjlwg9Kh>@jbDs#G)9%IGuTC}*ZuAqV0xPH+%>LQQB-`4L2Z^G(PH_%H?7@we+6r2ulO4pCxjb7}ROik~bn#Q>?4_uV4mV47MKivw'
        'FN^BF_LgOV&Nj?}+P>IRw@1b;s(bX~FYno(<vkprj05nSul8g$9B|)3zG^*4V5s?k`^te7<X|N1Cvt3`!Ed~ex@k4-{I8DQ9aZasV!EfP!B!5i?_h|r9TYy>'
        '!G&$(KngP7v9If4QHgZ<Tcn!=dok5R%d$0rbjUVs;a~wG87K*+BPY_1jJCrz%s*5EmQ8{1dG?wyR0DSM6^2v%$t~5p2{N!{;DSW9;_jf3j_p0-fr@o*?gHtu'
        'yUk~kC&-l*NXKM-Dn9R*>eeXxARXCHc-axLyLWjP(q)`lO6>_z;XZNpA-ZB%NF<1T=CH@NFQT*E#k-zF$+r;|(PhTaha1e^eT&P2wc<qq0ugRn-_Mn$DMNY`'
        'UblNebMc%vq>CX!W3X>3o<p5eu<&4%tVRWN9y{6_3o=%Jcc8PMVqd_Bs(l<>aTL!@91GpGr4kaQc#euG(q?a*PF=Ta{#Un=X^f5`yRVIrzX4O&=GmL#x!T!X'
        '?By%u$!nmC>~##k1p-`mE?na8IXLg2J+MDL6h(BENi=N!?8%(l(!YR?aVtAN8RR%!E1qMh!kfvHa&MJ9hoNJR_-5EMvp0Gd&`}EF4m6a>V|N`{#nDDyH3Hp1'
        '@mSFv5qr~4E=1^*kQCgxX>sJWCEq4AMR&}SGAo)hro%Zayu*?>`G_L23t^Mu-Ro!<j{>XxVW}v*^LZ4Eys4-)Nq2aX+iQp1b$lbIz(+kW8<B}C+%*oDeF5!Y'
        'y2Zg(_<dGyX;v5jWdbJn>)RCHJ@%Cs;CWLY2gFRda!=!^uX#ud@E%h-%X`>oImieo?`~o>ybt{?!h2MJ)bu{}R}YdH>VaunJ<xa7cAx<1?~qXs;zWMJ9PdO&'
        '`wU^}o#j-NNIUTvYzK<u)(&vCA1FW$E^IrnbnIIBEeY?tkP8}n_9D&fErz+D?3TP!2`Fr_=?!zc!Qghfw_F*?A`sRVx8zWDgF5!|!1hTAj?#)?I+D}uy<*+&'
        'JHM<#5;qGu$MkGi!F0uQ<!u#Z5~wD@bao84o60(gEJUQ!8fzKlc7%wwCXcL`4%0DjWZA;T(3^rf+okZSvI9BYnyH|!57@>wJH}mh*7{snJc`+ZGBZ3`LS5}2'
        '0jGgS-ml7nx=z8-c)1O{qML#`<GsrGItfU(65ImjjFnflXPC}VS5TLkd9q7FGcl_wT_Gfl@Ycw@+isqnR<oO4Y(#{}6CV}SQM`n;T#^&I)K1t_UOdt_-`Zdc'
        '=>~!A6n5!Rms%9lF-b_C1p@&4VPqj439*?bU|^1ZcXw%Pz!lv9PKd+j8x+#nC9!)H(O}%qS4*7I7-(cnVvgOwI9*=dDS*1X0Avj-q_f?N>T&j)*<>G<@k$)&'
        ';wN)g_F?TWA{NJ97OLVyPShcWP9PzA((Mqnkj`T~>~<RZ;9MgMb|tYG2cM~Hxl5$W+yQ&Od-AWVis^iHCCb8<e#}blOy@~5_&_na$VBm-=}3FFbDce-w&uCS'
        '<PLSX^;Eus-C-g_S5Qa893ugQRB0dDSWq|Ik)G8%+?Brz>K@z63+l-Ki+;LKt~FLr_ZWn<sO}N``a$*YJ=C)t<N?(14u0_f{L<@?Up>f8tp}M4^}w609>j*!'
        'e!zX>p!#>7ZE@m(_so6ifcs98fSZa9X(xt)?I1R!9mIyTgV>OEaA~`?Zj@A4zooj(j8Q<Hx1S=uW8{<7doLC`i}pb=O6I&=1mW2(NJ1BGU3(bVY8K)!5^eLc'
        't8ptuf8YS5A|*b=GK9aem(v1eC3~6i+Yo?<odtC+;=qT{Occ!ONb_Wn(4K}a_^xBshHboUHEkpXc&!>RjYyJHYkNiR!*`5`BknK;vAtUI-ISfzMq+7XK04H_'
        '>vX^k?kVKM&QTQ78OaejYCOhcm=)4>pPR$2g^1mq_ZKkR?II$TL7<^KuZ1{PtXgbm$fGExD|YK=?SAL>p4?)(6h6MnSY=ChyTarb-8~9Fx1805bTsY!U~UhY'
        'A&iv6&Qh7r$C`trH>r|fjE^oO0c1CGlm#4p&`1lO<h~bw7StKb;r(N0qu?zu1$7;DkGH>r$IC0KLyc{Gn21)mxdUFN+?k;PZzRsvi=sMvBCCHLmAFw9)isw`'
        '+h;+hGoymKUTWqZ;mxyqQ!b`Mx4<}sLGMigQPgmUB05GXNTc9TvU@ML%ZMCjcAp{H?S&W4<)Hu$Ar7M_q}62=Q$dPz_2E<;3=N!`0=Q_W16Fo?0p>o$Qm$}n'
        'M}GX9NV%3(IXlDf@~}|TbWr^E)JR_V#!)Eq1;cgwRpHxXywSq9XT<C8h&K)p?>)G)h6BWl?}(S)C;Jw^JtAH?Xz(87DAWVXwb~C5ZyYpu4=P7LkymkIZTF0L'
        '`GBu}qC^)Iy}f+rK@><khyrN`)y}Rjt;DzXExs`g-l&ab?B?$HR_v%5z&0jr3C<DphB1WiL$(X;ahj_)2v(&=tAoc*;2Yq@U|OR<*cHB^>KucpCVCV@;2TQ;'
        'N8*9<a0+_s{%^Q8;9I6zu6WRK=a^M0u?Tt_9*<rP&#=@BQY~TcUS~K9LxLWr!Z%D@(PI`y?W4fAih-3a=?FyZqU`h73+9kq1n<Jto^w$!M`zMsPmetk^*Q@Z'
        'Avd;5yqM!2q_t>nxT1Ih*ClK%?*(&>d<)|U@*Zw~_PV|aXStCQ0d}P;n5%e@HD>v3w;5Hz9Ok%%0D|hFXA0)*7X*X}{Ib2Ila_f5zB0{Imu~EtR$bYnQti_a'
        'wyUj8jC2CN-Hy0vDwN}(nceviu-ry_7RuQriN&x1oy3fi<R<aDaE0AVs!)pL3_b~+h%~ilkRx=YCEJhb%UDN&9M&Kh4SD>>tg_?kF%gVPc&zIFHLC(@e|Ipx'
        '&nP_hW8Er&QggG%kKSb4M=A1;AzPd>hwb%g50zOk$N7O7+K;eh%JN)eP8TR-JhPXqc#c2W-U3>ayUcf7c`zC07?N1#O+vCNpwZ566JZu}utl;R-bo~{*~%X8'
        'W+PWHb+$E=x@~aOy|W#Igo)Z5#wK+aIF~Hi$imjdmC3Hr{rn_}c8_633+<lquOHywc*no_j(;`0<6k_$zw|!fx7hBP|H{FH-$C?8J;+U{{Qv;R!GzyI_Qy};'
        '&Yt8`JOf}pD2yFMfBa0PE-1Ep`Obsrk9H9K(RJBV!d?Fs?wH{jShL%TxbFt5=Fypp_uZ-Q&b?`YS*G8a?W;<xs`*-cB*q(secK~fhp-S6LBYrty=}*-YrJeC'
        'CrgZv+e%jj+;t}<+iS?^9E$EHH30^UF^$-RP(S!FSm<msu^k}qP0{&5AyS>li6H1`A43eQtj21I8&}_@nhtmNL#SesXG=eNPl))yoo`g^i}sOr1JlKJnE5%$'
        'Hu6A4p$>54?tpGF?#j}|c3ANR);Le;6}{JrElR{r)eiTDQ&FLvUDryJk#x;?i%J`-A{lHut8}E9v{G!>s2`=m{ANkYw~iJ%7OGS}Y&R-Vv7Hb0+ui01=e9;J'
        'woBx&knDzCOel)&utILkuCXc$6>MQhpLDq9F$hDV9Ru$v!q)uRLr&98t_I;{_70C-kdT%Dg|}}&Np1*yN4w$~zC6}s%*EYDa<LsFX^m+xH(<<ioX-BO#^?bF'
        '@fPc_y4&`2+sea;<Sv@bi=FN1w-v#z@$|{PJKAw@#PYJZ3GdXM*U6xNpz?_8&aTQ>GWmil-taiFu{UQgw<F(~u|={Qk`&n4UBsS|XQJ#mehcj?{~8(oyW2=F'
        'vcsb!qx^L*xgCO5Z#&tm6g<fSw-^O>m=xKQ;29mU=dQpmu@I)EEw8mGvisUh)@T=po!&!@*jw!*!lk}O7cH`TroVnbf8&7urlP;1(C!)k;yeDOS9!-GyJz|<'
        '@A8g=q>p-#^idCj66$z&*sTXiAMGIN<0n#PPXZ~P=hzOCK7L}Z?x=<r6xThD1Rf-PbUmRcv2J{eb;c#QwpP@NyQBNsA?bsrJga9^Oo4Tk`FK>NJ&T|*=CN?h'
        'wL8JcdR7&?MxK=KS~(O|u<N#K#>|RA(v=cP*oKEzz|#?KErtGJ6S|A``Zf>bQ6;-+yvAHJ6}!Dp_F+0(0{}9tL0j4Clg@P1+N!<Z%!HM+i!K+`MXGh^0hmcv'
        'd9oFcs)$#c-FiDm3#hYSGzSy<(`^8EpTV+-EgDLB*J;|SEh~13*fktenOWS0A0Mh?a)0`=Lw@j3R5$Q@v4^NKsaBJMIv3|wt}V70O+g(F%f<axN(;3psDn>4'
        'MZwZ{$GpXKm4Qclbq1~T92L`{6>db*67U`+(_za~ScmOqM^&#Y#HQH)<mMiJS|Tw$2Q3EM8M^&lB6NabR(pS#gAYCqpqP$oUGW*rNS{$L9bw6zkOEc|S*{~?'
        'f&H1{x6F}6y<A-*WTzv$c*32IS|`sG5_PZZDWr?`qOrdRaBJ5rtRW2M<m|C@vzsXzuS{|fER0sPkNv4zKsONz_s_W4s9GJtAt2+$X$KNqR20&2a{5e#OuUU0'
        '(lJ1Xu*^6Bx|XAK<c8Q|X*6LgaqLAgU1b9+KG%^)oQmlRyEY-vcIc>kfxKM)p!Vlx_x_%@GFw&+<pptecta8n54HU$xFGH^mZ&rVdb@{SSEQ#P?&}t-5bhE4'
        '7Q#Ih`4+)F>Ngg`JyKpiDDsu}9`8YdM?FaJsQo?1svZO&)C0@3c97uF4iY?Mc5M4E2Thz<)18Q4p9^g72_8))c(fCjzpiD(65-~z2xo5}_NJscje6_2eF`Bg'
        '`<Z$QHe{+aXWz>6$WV8VqY8?n2oiZ-Njwz65^Uc1&)Mr*!*0F%p}4u6F$|E#9`e4*N5+v8Z7GpPxd@1h3=n&D!>B0U7_QQ1qvpUs&P^ElVL0>-gFG&}i<;p)'
        ')ru9T-NlcK;h67gB<zxDuNe;WFcP}4qG-EC$AUN<5a>L9d?u2DIQ9~cQzFOw7TEQHID38=-$}uCoiU?=xHL&WCw~ncukbFhYnKsg&VbA#l`2Ye6eRJ2rp4C7'
        'o@u`*ZhA1WeIm^8rtZ6TB9&}C_w27G`>u9fn7RrhmatbO7RT9@Cn|+r{N4gy80Q0Yi5aSVvvOV-N3b5ru(npD-9RHPk#@1iDi2g8aUY^w6lXUm;K9b4K6k~#'
        'Qk_&BIvP(VdT>Q?w!(VA#V1BqjL%UEL(Od4&&<Y_Ls6VP+Qx#mxY`?+l{ei-qD1L0Fy%O9VGgw)@kx=#SBYFX9QH)0Ab)l#lHzRrB}K+gUeo|ZW|)hkEA=u2'
        '-+P8ezHE(bQK4R$&@)MiD;|$*7@kTI_un+G1Q&bhIqC#s^8M$`%c;q(iJejk@G9$azE+b)P1Q5Xx*Wm;Y%F28oRq{Bv54_q!EulCcWw&ezV9M0p0ihV;OO0X'
        'O@`#Tr|hB94v??E*Y?Ic@y++r-r~7u=8Nylmkug>`JMU70rR~Fb<~5Pj@l2HZyc2N4q^`4K~hIMNa|?mfcf%4Y41Ev;>4fsnfVTqI@(E6M^i~1{Ts7CMRYxU'
        'OLP;TGWu5T;h>6g3|KVJK(a^t=De_I%&rt}{TKt!q>zrYIT(fCn^r<hwxMb~K*1&4D|3bewinrr2n4_8u9(hE4(x+abSRSPZ0SqY#ct?x71R*~fRh9^8oRXY'
        '19g}{`6v^i1KX><ppM6Upzb9gZ7QZK_Wt2(*CVd@ve`=fwlQj)44v<N@DI{u=9z4VrZ91vwJQtPijRV2I&`xrqN8IQN!xUVMU{0qTp<#|+l;A5Q%D!Rchr!H'
        '#G(RWsYV*8MF!LdeZ@P`RZ3Jij3H(XyEWbdI;P6$niZm&QdL059u|r_!!pdIfUaS6W1nO)!I`rnI)=)5RJ#2iyA*K|oxOP#k3Ql$clWSGbSSr()@SwKr7Mf*'
        'vL_;wJnI@BMRYzMKoiR#zt*9Mjs|H$%Uu&fS4DJ~M&n`DP<iYf@r88Rsn3?GKFVz{c2(-_qNG7J21QO)NLTon?oeni>sA_FNLQGzuuE*Waqh8l`5Le#@|Qgt'
        'DST8&$9!i273_`QGY0czYlP_zPAsH3$2-z}`qaT|fCY0$MRfGsZHbxyXxsWY3+Om461qyz;7yRQG6W6o4U+73+mSDIIYQ^DG7S5|KnmyZ7Va4B*(a*I_NC<4'
        '-thuDCPWK5431YbDWH3d7%J@@`uYL%jd$pq?+x8WbkEcm52!D_Q(r!yzVc3e2dNzOJ(Z*O1L_+G4c&uSj&=~s(GFrcS~{S<e9+K6kAgi3k2tZXd#1jFT#lcq'
        '*o7ZJ_xV5ke|_NYcfbG3ufP5B$6tQ?<v;Q6cYpuGFMs~k{{P?o`Io=_>#x6CKk|2f`s?3+`{l2H`1SXH`s*Km{l8rL|Nf8P@cX~of7Qd+|L)&@`P(ml`TIYj'
        '<M00b>tFxd|NQ+Q{^=jTdi~e`{7?VzQ|-U|7rrKb{hELAZ(Lg4|M>CS{`a5%{nx+!{@;K3^Pm1`|Nh(G{?D)1KmF^kfBp4uzx?*=AAkS9{-6I*fBwslKk1j>'
        'e*5(=|MnXn(0`&`ng96zQ=>f-'
    ),
    'instances/I006/006_large_2.json': (
        'c-ri}-Rf;ycHMU$$UBI-PHo2bhhHI(i(KR;grZWa3t`J8O2@&$7-YpkRwyS9NGM1$mO*w1BuWDLK(<jHCazOeSAK=GU!QZVeb$(L&9!a=Dob*meg1p>=bCfO'
        'F<NiE_16C0zyI(3+OK`@w}1T2Z-4J^{Mz5+AM}s^vHtsidi;0&(@%f$pa0~W_`Uz&`47_m2YLU4vj0K--to`>+4<++`;UI`qo?2WqwoHfAAR>X{OG%%{-f`H'
        '@{j6w|Dk>NANqIyVSM)==6C-ghNpjex`z045%K9N;?rfsr|XDM7ZRVYBtBhAe7ctObS>%memq@Edb*bMbS>%WTGG?Cq^E01PuG&3t|dQROMbeR{QPj9t|dQR'
        'OMbeR{B$k(>00vBwdAL3DNol@p01@lT}ydhDNol@p01@lT}yeomhyBh<>^}L)3wy6YpGAyQlGA+J}=v+YpGAyQlGA+K3z+Fx|a5IE$!)A+S9ePr)z0X*V3Nf'
        'p{HwUPuJ3(uBAO)OAq_|{U1KP-QWE5@BHX*?mzOMJpIV8|M<6l^3BuR@z)!|UvCJ1y&?SneM8{?`}_89zV}-{{OJ#W^T*%(_^00m9KWUiKGv4-%@6ojrGEYA'
        'zomap;p;#D9sc?8@BfP*96QV3__bWWgs*>Um_vUW)7L-!(NBKz(_jCMzx~5+e*B$Z|JZoG^C$YVzpH-^kH2bv^j{u-wEpDpKkZc4zg@nxwEy+`r9|)VC+F|i'
        'FLCUDzkKQ4`}^7b`#oQOe@x!rFYfivc>VpkdVjw<f4_YR<@)#M@cw>tuRpiz^^fNL{qA0W8rQ!cruX-Ud;Q6Iel2@{f4bKn`u_LzneOw~q2qmlTCX>7xHm9H'
        '_X@_met^FMV{&gnc9uYQmr%^^R~XJ3obDQq#r+E9vWW7R=`MokufmwFPa*g>(OZW4ZT)%=ntu<vzYgN{9%OeNMSmeyXCcSpe!z5}LN3ldaKAzd?pJ8-dJp`Y'
        'nEbu4x9el{7gF+9VsTbtbYJG=?}o`)2hClH$=?pcygr5M-vfUocIR#M_p{`!#P91SjO$(Wmtyjk;`gh&r~6w<8vZr(<eUorsW$y<a9?TnT*<+|hB!YxS+lns'
        'zu&)v>}+iAv&hN+7R}if{L?jO|62^_ok;Gp$i@GJ;5>`sZVb8l_aQm!A@~@h`S&4ye9GqTe~arer*-Pz$>D#ClAPVeUk@+V<n^4&FV5=nVofGzJ@_YGd9^0T'
        'r{_d@u_m*#O;>kSmltbtI+)ErDawmA880g;35U3!Q2lRFowvKW??q|;o%D{Y;(x-6HJP3D;J;aA_}?OUYtnz3)BhIH*(am>E$WLk*_{2sN3hjflhJv(IfdNy'
        'P`x#ooO7F9$6b>(yZGx0quD$C`%v66ZYJj%ru%l+>VAtWeEI%(vD;T4Mb_e6gMVh#?mmm_fun0E?haFj`z@{rhBL%{H|uooWbwX5aL?`*-1~4ny7euZdkrnR'
        '-(p_ZB>T7f3CX>ap*q*#?{dvAYofQR{j#JL_gh@y==bM~x4TvMSzOC|-gtLKHGfTB0SG&v|1|wIIlcAZgW@*aJ6XI{?c>Qd-8<R5`_SFJx(D}LT#rpXi|?$5'
        '<G-vA`rfbq#&3V~!@vEbAOGMtfB4N$e}j+s-Y@>(fB(1t>c9QvfAhP)_}#z!_7DHJU;fp9_47af<A3*We)jGE^5;MQ^MCk@Km7;4_``qk^S}7nw}1G5{Nj)Q'
        'VUK^e$6x%j|LIr%!~gmJ{?6~}$G`o@fANby_-Eh#qkr<N-}%?S{Hy=|-~F3E{`SxQQh)gKfBH|p{j=Zu<zM{sU;M=%ef#^r^X;Gh{_z`r^+$ZnxBv71`19ZU'
        'vtRw*&wl<_fAq`$`=9>eU;b<T!k_=;|Mm0#?tlIEXTSfeKmDCw{>y*x%m3$3e)-RT_VYjalVAR$fBbL%)gS!)zy25cjo<r9lW{+uiTC~6{oqGG`OV+@TR;Bh'
        '$G`rTGh2VQ@n*)3=`@Qam6m#FW5nm<)%Y*%BPF(xL++)v9G~7%W4Ls#kCIXebM%(-^U5&}3oJQ%*T?tLM|^s$MpE@JBk})2ojIiTyrmiqrPo-O5#!XA*3t6Q'
        'W@AK?Ua}f;2)fMBXMARvj7ri19<$D(pBVian;KQ5%_g=!%jluE*~|0Y3TJ7W^gUbRcBK0J8S%KIxsDK0DY{v$KEuz0&(XKlPlT3BjlDkaSqEXGTdJ?nXDhjl'
        'I>YlFi^o0fY3Rm}Rzgp@@6SI{?fbOUdYQW55N6n~wjF%Kj77I~^gOup&p*<SFBHohS|dRpm&<rw0r9-EWwyv|%RQ#;-W&TtH4w8tLq9N|$)AJW5XkL4>E@SM'
        'N=?tl$-!U1UFurn%vGP#o_D!}q0pVHebx|T&rLt_e6hws=ycZ8)$bXpb}hK=M~<62<0!EgZr+UBr5yJ*SFN=;SlL5w(DRS9^BX6vw5T5}y6)|2k9*sA#QKb;'
        'H8;11Xr;au{>WOl`i!PmsBG6V&!v!ten&4^SF$}IE7pe&w!jmLC6CmePne?`*KHY7tEBfZdz#M}^(eQs7X&Tc*upHK#%KEKsHgRfLLRzIJ?fI5QN>X&>$Yg6'
        '6&AuM`ciYdmgDXwy@#32q-lNj=a(oScUOx(wW=3Dn@W0SM30(wu&eN|Q>nSc?Lp^b;ig$fOmXT})dJnFcb@wS%Te#y%=(4T_oW<nSFf`+1^t>DgP!>Fj~sWG'
        'O+zc2H#+2Pb(iz*=AL@uWt>wh^Z9zqv35fW+G|U$?6qUNm~&&$j=^)vTAyuOndR7Sr(V?3t6uon)Ak|lxLj=rv!vPe5Np~l<ygBsVf|3oWry0H7lV~ws=jMs'
        '*U%fO_1(8iIkp9z2T^Zx&ANAaZs$uqZ?Be0X)Pz)d7tlHJ$44|v{ffW)dH^Vxl}!BAg#<YtNv3`EBa#3-?|=)S687!Oz*RH%du^{wVbyu=agcPq3SVi*K#ag'
        'o{jd)R%6n0*nZ@=y-91Xb-hb$4q^M!$KuuR3ECYvtnw_|H#%;wUgoB^R=;WLb$MQP^|-yZ;p+D4q^YrP2P=1X>LGQlm#AGxpVpp#Q9JLh_7;7eI&#y?_WY;~'
        '&FdKrJ)^|FJhbk%Uv#Wpy=vTf9ng*c_WUEou0=0M<4`O-&F#Jz;I?Bv>J8CJtOvE70qxv)bJTauEW4u9;`vAV2{^RB=r?e+<(Y0fFtM&B3oHn6*be>t6x(rg'
        'wL$603~j8s%g?K&ANQ86Mfa`f19U=;Pr8%~uiay_=pedee>N(oWIJwC-@aNt_yave&c4}n64vc}D@QS=uceo_j0l2w=4B1DMeXBRN0MGioh!L)fT|tW(pnff'
        'YR?;Oj&1MkNA0R>2&L=9o*b1MIvhuht$(5Qpx>qANxSd`x&<BBI?}tgPHpvR#w&IUdbvvz#;Hwb`z$-wiRW+9<^agk*2V#JMQ>3{r)q)OBh}p*4t~?`66OL>'
        'CH7Y>)GL6~@6uZka^zeFJhv-?)6bNoqg0Sb*edLB#vq&?RT4Vq4(j*x9MToTg)iEwv>EA&LE!qSb_H=N8@tvHPd(&RF97(s&#eQ(Cl5Z(?bR|Ir)wTV&p?Nh'
        'Hq+d;jW(V4S+C|0s?pma5L+B1m%eBX>-J5~yUatmLOIol+S2vJ_?%o@aIl=71qXuO^Q7;k{}-=lPIbR_(pU|Q3BPWD!{A(uU$~BtDv(gm?h5CkewWsb?oJU*'
        'j%i-uT;!5<e&|xW*5QuZ4bSOgbdcq#pVB*%+xF%gpwrK63(r7YWL1qA_3n25`VOwr@mD#pb%}Zx^m3<mg>ih2_6L<@9JytCpA5(8WAx;rc6?zG!R_swGaRRn'
        'nLq>Gu*oj5eOm)^^UKg-t0g=IfWz2-q#qv>1rxN}WF2L?zYda%S})qJ+10hkg~8Gl%5lkBPpW3wS>wL%t^2A|U0W4+PZyo8SWcIt12gG+2TC3X%IQ-Au*RUA'
        '?(?=cmUWADv8?`BY~fw8T;%1B+N;u-0+wS#+y>_KyHr@!1|(PA)VEb<a85TzmAe*I0rcr5?^is>P1d2HFE6~E@(%fqBT*ZK?tTDYrm<}hhUa+Vdbf383d*Wj'
        '+)hQqbG%8acXUO1?p^DwUjZFgtoIdcq#G251L*W4dS?@_NC7eIpf8^vquowRP}ieMqU0;2i`l?{ehHT|x2@42oqj~Gir)N@^n1d#wrX2f17?}_-p1-+x=3$a'
        'D`!Nlu)N*AdTtNBQ@v_`)vc*Jc$~+@fD0fy3I|NNVmf{i&rrpWelTujLOU0+;EgI0fdw6Rd8-o))NyA7cZL5W2WQ?usG&OjjBu8Ined?=*SLZ@U5pNH!T%Wr'
        'Vqhe$s4l`6T0z(omB)66+qnVj2dXyD%qg|4bAxrd7+oe9L1iI7>EODE!Xa>Y6@8<!Gg^l1?0w-ORlfAt@kBrGF^i=Yp$XM(bCgdcWM9GE9jzAM1G(hjzXN*c'
        '1k*-pB@Afi3hsotv`8oKagJK?8|1IYFJ}v+ir0Rr;%r>Nowf_XHXRPy`UQ6Sw%`xgq0?EVH3U-7PML>;?R0}Hw@^#DK|@`zU8E?W2vq@D3y;+UcPvw3sjfFv'
        'KR6v`F6epb*wt&5LJy^GpyLF0+O(+(YVMQ;y<WkccCUJcbN0A&tX5Uc0(7-h7tZOtth%#drn=QgCzwl|l)AvE4PP~8^S~URpxdUKt5<mJpEJ&TrutQztKLm5'
        '(fyts_f>V6j+Z19%j4NW&v9S%O6s==)>Ka4JUuWMGsPdQklvNDq5O2*SFRMU0I0ih1t*k);!;Hx^n(Hu<%;B@QLFkcsz&u_+Qu}e$1Sd$hpJU|aO~)FZ6rDi'
        'RUc+fygocAM+L-zsyi**qFvp^a+CVL>-`5b4;RYmbp-hcyzAKy2gyZ_sHs;-zzxpPL3P5X(GEksv)Zbo3+hy1>E5f}iuy%6W;_o=t!_Q23YE($bx>V|*3ovY'
        'FRqPA1%-p^(idGxukfeZ(%a4hwi9Fu_Z7AeZH|4X6Z_iGg@Ai!|IFL_xKN$2w9ef|HCjh@K%Lf~HuI);g6Ez$KE0gx7_MF4d~&k7picK#N3LLve$j+jcVS&E'
        'S_?W*^^;m-4yw~V)|sM>ldq(klU!7%?^GxNbb#w}x{K;mKxXz#y<L4n#S7H2ZPM@1ozV&#E~u+I3F&BP!`H*;S5yap6e!fwOu~ru!aJS^VuAGPRz9kR>MpDs'
        'dI^L|wEgPL>eGRB`Wd~KS&+Z52k%_oiR-i$x*;S;?;ReV;CZm&>pW25rahy%xGu9v=p2s%&~?9_6WGP5*Fk$eL}l6O$MZgGQ3yOz9%>8QKj#D<ZPIbj?xlM@'
        '_Rl%D3jqmz=?L1a8|_-p+uYgMIrT&5yF1uUzbZ6NDL{Wp$pd!*l0qkuo@%s?mJ9B*KPJ@!Qx9y`9VDKsSx;R1b^(mHQCxIq#VmzE<Mz1VF46OW4pHqJH&DC4'
        'T?9qM#LgrbP#koJ-~;+c-zN#W4j0@3z*T(&TRRT4W7A>V*4b{&3?JHMun{z*-sIsc2=Ys4ch?V%?+Li{9>!${{T)Xn$2laoR(#B3JK7Ftr&341UynXO-)}#1'
        '@^%z&m68#HU?Y6{0Wd1umDXWP+FIrX*$Hk1`gwZX1$t^b^bZ7*XwJ~{E2-}1NIcji9Y+-QT46NEHX?EXJ8j3IXkVUC-N9k)xSC=_klsx_6tC;5-=$IpJRd+h'
        'v$(8Xq?f@92+f$H%i0C)1i(Nll}jmo0=;205h$~@9Jc3s0zEC!@BYUj?F@G6*QCbIEfmo`pht(1dOeji(%!*6Sv!HRYzR8is|ha9(~8kz9JVy;4vtTt$9Ae~'
        ';!EW=cl>qSXWhMCZ0DH(zUpB;e%GYsmUIwg7wXZw7BHGH$9i(ZfqFViIEfNC&e~xv)N8skJ=^}(;&x=G6NhL8Ywr?jOgeQv){f<)U3q9H)sduP*2Q|0houYA'
        '|Eeg8F4$9@BRDR^td}rtcjrKRAPC{6s-y4tIT!5-HV7T)LBX4Cw`ZZf-n0j4KcFYuT658!P<_=Bg-+D7%`V#GK^AR3t-y*82kr4F8hZwWgPyDh_f)?pO0Q^D'
        '-1d?#xTm`Zxg=CGE|mBI_Yw`+sW0EO!^I20I&ZUpvg(LPS4wy#Ie5=%Tqq{q<h=JL7U1jp4HQ3=KpUn$@SZNm`Y3{@RI$}*$x;RAT8mXAV{SX{f%kM^)0U(m'
        'ME$dIB;~xx6h@Tpsz?N(s*Cpq4Mj=?y7(KuDksMjRP_rPsI;pz+8w-?DC+3<2|4B(cU@0hr9xq2QrQmI5`7*Isf88~@956%E*_8FRs|ANs7i|A^LRokptOW8'
        'X1j+A?`aw9=;Kut{NBj3h4(t_kW~RfqC3`IOx{2NV&adPUr>2NyGhkiKofTVne#U5VXCCl64ll-H)y%IJg6f3pGlvwx@2CWNjKSiA_aqs_q0T7f&A7J-9P5!'
        '^0ZIPJhjx1u9MH^>B#O0fT@jT+X@%pL)SF5H$(aDLXidd;4X8AI)DitKAl&ELm;36gh+J}9{^R`*oZWWa(C%GT`a_{AfevD*j~_i(_o>Nn2>S*WFm86zFUP`'
        'eBV$_?`gUG9^MrP6&@$0aCcYfs>N2=${aEe*#x`BRBfim=8}2Hoj{C*He&M{wOU-9>Jh?-)}90TMr%W_Ak68^*=^J!X`{a)KqtgjTrN+Kn-?(BJ=SG+kIQ@J'
        '!1iYD2}M+zbfgCQw6xP?<wWAcx;@pJW*hqwkN#oQf1qBp2uIpbMr`NpqdevXOK3Kt2l(^?!zi(TQ4Up)+2iJ;3>jMP96cW3;|!Q!47kkZ@p`%^$o>x9&EA<$'
        '@q7-w(a<Qs_pvu%)5#&yGmh3eZlyVJk8)n;qF}QQNvPiL!9Be;Nk5=kLPhD;gE`?Ibt))KTczHTT~BvzDmr8ZJ9S!D*eSnB%ih*GO!OfkyTqQ*tCm$aHR9M?'
        '#wW8!qk+l{+1CZ~oN!OoNYTc?zSHa0#abO(eJPY*v|9AmXP4Zo95b^YLW!E)j_u&})W)FGJ#5?H>e$X~Vl8{-Ve2?9w5Jz^&i&*J%-b8W(4LT!)<x!Bj(f*!'
        'aeKAta`oGymUGxIc`TxbiVV$L+)sejvDHhXLnhNSo4c58-DIt0h<`2lxa)8h*bCZO2ivnT)zu~U5Z{%ii&ZgM{g$l`P!*%vMY-bQw`?hid1q+f_29Q`wcThV'
        'RT<9a(u>RPsSXp+r3oRJ`=Vt_|Fmnf)J<;tH$PgolWkVWK7!z5ce%Z&a;<ebt-9)MXIk8z7L96R$ai?T=5l)(qE{8mi~`NsfqJ@u+ETd5y217GG3QODp{OGO'
        'ej@KWy%SJt1BFTg$BpC>d+7@jiXj|=5T)!SV*3t>s54ctQy9%B_RuB>SAlrq{?60|s0Afe8d75Gl$b8FXD!>Rj~S@Ur_1cw=_vrKeW1=zU1l#gwm4zST=Wu8'
        '2k9l0cB#TyYQu=z_O+NjZ34)6SQ~oXs{{4&7q~-YS4c|tf}@>vi%JB&51d*w3_Yj^kr8Pl>#AnBaD;sU{DM$SKUjc34%E{#)gnj1OwpFxaOu5_VuBJ<n|y5^'
        'y{AG!8wz4-y?oTipO|NSrT6Y;72<nkTzcPM&F^`-@)p-s2MwN$Tb0);#Y}u9kdPgAPsgnGf~XpZ5_@~9<5Yqb#EC^4p^ky+(R=zAv<16qQ}*8O$?vf})kym%'
        'bQ-4~*n`Rj@u-?mK~;;#@3FO;_DazC3c>PuJ=#$8gGDD~4?ewz+FnOCn+L)?kKT(qOhPpkAd>{`iuTx2q0$6|wJB%^&sVgkl0X2Xm?ESjYs?<Kr%TpSqs^x8'
        'UVM5_h!Rbou1NLfcHo?Fj{-^GUB3n0;&wTU-D5yNCyg+p3V^M|PUo`i#uDmf4iMPQWB2%0`B+@&u*MbcL5K+Ip@B0Fc^A{wll|1n(^XRq<n)5x(_5%QLhC20'
        'VBgTnqW303ib1pE!kR30PY<9X$EG=$+)l1mk6vd^lZh&+IdBgdVXsKBbQVAnJ8+M|S>ZG)Uv`EWU3O2fv%-1`h%imzz&!{Wz<Z{Xs4wnJT7Y_xx*%cUn@<n#'
        ';cWohmh26S$-{e*=@A5p5GV5jQP2Im>FCq(r%PAWw(WU~-K!J|I<=T92;2FV=c4X(AR{=^29&q+ZP9!AXom~Wz=C@1+)Sy=altIg7&|YwSX6k{BJ@;IWfceV'
        '84*?>xKw@gOV76~tr`Og6q*4l+2!|IMKBZfKIfewSp1$qbwreo#&MreSp1$~WtpmwhKii&@_Q!8K=YxK7J9t7{GJXksFg~yaz{R4owmAnc1)tEn!ZYJLZ&sk'
        '24$Z|S@d34k*;-<Tc!aReR_{^9$`5!-?qU&*u6GcV|rFP0=C2C!S3<Gl)}`?ybN%(r8Hw^ML&TWIQ!%t^3Vb;Kv~~>c2C8Y-j~QbR>uo=Plsn=ctu;;_RJUL'
        'LtrP!qUU4^IiK9iHV>g~H_Q~XPwpiO)y9BVeL?P-6rbV5K6cg6;`SPv>&YQ-osoQSdxZm1n<@-V_M5rdy#}4T5ylnBE?}*@r#h562&ufw?P*DACF@MqSsAuN'
        '{lV>p7EEg27!d6~x7Tb0hVc|tF`t;7eZ_lslc(|hm_vFmmdo#(uH`*TSKouX=3v4Di{xZV3Wn)M*bmaP(`ZtBN>QFl%FYx9hY`{jZDjhdyWV?sbhV`*aEIlh'
        'N$AaCRGU-ODX6d0M^7%jM;n7(r!ZnsiaUov`=-!cpzbKugM3=-6fR6Q35aclc092N`UNcmHo{#Dwi>$dZ8=b_2LO`C?=^<pR2c}*05+1V++!VAJ!EwCBe{rA'
        'e_vONfFSb{dHq~^J0Vj53!}$vH5uY#(?#^7Lnok|@(DhjA<g==T9bV`Ll`XFL?=WCn-1;09ADBso!4_tT@ek4jR`vmK7I#!+RWvItr@ZapTH^bTSr%bKXCyc'
        'U9<!*huC_$fRDiv+U7___G)txe3QCYU!CT9*>LqD_=KkQUTa^j#)G>3+=2#O+cIoJ--*K2Xw+fLEkcMMYjOLzMQ6TtWg9swv%CG=LOTx1&Bm9L%kb$O9YXpE'
        '%zT-@Ju7ww<5W~s-D6Z%F2l#Vp)^q?gsjzN_@+)ip-*NqbmR`Vp^KE2fh+9`WuLuS9N%$!N@ZL$Y)9bY_>fki!W9GyTQ#*PzHSpWssSkjdvW`@jOaGRB24ga'
        '<;&vuv~{Ipeq1kV^*KH`YW<#?j9}_6;tSxsi7!E&J2SpGK3(cyz!NI4_zhjiejSjy6r}dUCHYX-H#n?dhq8<K0u#S*VFH=^l*mGSQ<a2?7;>le=^#FoWl%3M'
        'GNr#)cMI`NTB~|>1P;f3wAT}kXf?C%LbHrrFnvJ2g0@WSixLrPz~lJ@Be;7Fb}7&ra4{dGBZIUmrmL&pW0r&wa5h$&jnjpE10s-7hOE~$R=1(swdZOxwVgLd'
        'e>y|Uf|=aG^u=zNaA3XyC)?rotWU8O$P4rhdS8|1J143~^I=eCV}_N<9Z$fQ4;2mNybiye@n|0?Z5HMm%skL8sxy}6^>dk#(Z{Gr$~vC*vDbz921{^oBr~Dm'
        '^>eF=J9|T!<SM=)Q-9gcz4H=@AIz<$_u~)wt&Fa`Z@bp_Y+ZYg@45pE$HCJGuAo=aDakltbx1xMN&}e<rBL1BTsWyr)kvwC+O+Q-)RTQO&X$)#2Yhn?Ut*RW'
        '*;8V!tnLD$li~{|C!dTVAX`c9;BACzF7z1m+)DQvx&iltN>4<~@NzwEadQZ0DYntNbyvcNh=g~>Ze($0HF$ACwdWTYa2ej%?WA0_OHTZ3_YfaD0hT8;V*7qM'
        'C&yQ83NWRC-YfUy&E00^2UPkq&a(HH7sZ#E5`?@n`C)d)Zj+Vi+M>XGZF*z36>gLFScSzt?2=9-VrQR@(W>|8;`wrRbkUk<duPs1=kah`x_VTNflQ7Qr=iPm'
        'V}nFbSx|OoR@TsMF*!71`?-(Rt#&RnEd&l&?V_klM^6sf)Z}{!?0YsU)chRe1!|mTP<7k6n5=Llp*_pFx&ye?`uoQkO|5$axGub-s#V3zC<x;{yB6;uaWWx#'
        'q#?B*^s9rLKz_99v{USj;5Bs1qE%68W8=G0e+}K{h8k$1znuH|QjQzj%xS@d-8wvn+rp(d)gHsq(svPgS(D8v@Y`aC?B4iJgLm`Gpp(fcS1dbqU)tiGg~zls'
        'Re%Y1P6ym!7pDzGCuXsU?c#NC=|sR{(nyKTow)_}B^nZGUd%V@d5cw}&?pWzle2LY^#M8pTC8C7*e>Wh**qO)f{12~fvDKUcARP2TA8y<`@F=-<_YOXP%BN`'
        'Iee{N;yqC<h;_kE^DZ{8GEkuPp9Hq|5_Yw4DP{CNhGJvBE}NHiWOS_^fzjlWd5mTx7>8^M@Z4QCZ}2F!i8Nr>j$O_ME^mJ@D1}TQxon=+XMj#Zv5<W-Pn8#g'
        'L5LPEgCYw)1IQSt#qX;5Y@QBDox1={Shnc0dFa#`NyKMi_qtl`TRjAo1X!lvkC1$&p5O#~IDS>5y4_oCiP}vv0;oKjFVtfm9KDP_L&&6k5*@IR-JJ(qeD5`q'
        '-jA&2_p=Y>y;iQiZ?U%bq+EZG;f4eK&e@F7ZS)y~xO^EbI7z0=woOq)b(ymV>;Rs)sTjSsQweAD)<*LwETc`5cMsXo4AN5>$7ED)9<oC~jTl?I1#08$QF+#p'
        '#+3!Pqf)BZy%o$>UEcZE<uZM6c5i7f(G^0dhZxW6-XgJ9h0C-t0LSm%CfMsxtV(D;nFkuHC`0tWT9z)E$0UDX?xJAVH#{y+pcqMH#(iO41}4ti3<U#qsAboq'
        'C)Q((6e=9;NbZ+Y>+If6W_6k5)$4XS{T7*r00Tz~dbri&@^JOYCVj>*BD&B{dm&RR_RDDOB)5A@FO`*(X)boRdyBcC?j2jR-r44MZ&MeTq9dq<HbQo}yg4eA'
        'mX@+Ay4}1kudb`=3!RSBYW(4LZ{cFlmD=lH+~zIAVGM%vaTf*MLlVhcE6lWZr5fGlt)8V8yjG6MO5NUVXET~0J#ch)d$)ogjFbn=4Abmx@74&qioYKgAj9q5'
        'W+X2vt_Gvg*=^n0EFnsD?R)#|`fA;#iWd&bxN(I}Wpx7uXYkn6F1rugtk&&7&B2%m^H0rZ^0Zx43^f8H@TI!FTV{-C6SragP`7u>;8|@EdadVB+}^D!ranxm'
        'VF!du<?%Kk&IIe0-Hl{P5tteS6;1qF+6yW#>LiHv?(D+J2bG8O$3T0kawPavUgac&zD6llTqci0S1XX)9QtngvY0#`61I{0s4=I@<O%vuC}~=cDNmQmE6I#a'
        '^fBYYm@Fy}?lwbI(FX8GGaBrNmO3r~`xwZB$rI26apSvLYx9{rps;QbNOgDcT!@d2QZ<QiW!RO?4<fGwB)PP|)BeyGm4~94nT&!-Rrjepy~2kE0~@QJeJYRA'
        '5cm>7&Do{$XlO(nS*F<>`BdJ(<^*AVM1<i}dD*5SaCCui`y}k?E8@Fz^?mCdm)<*&<hP@&<?ZA{eXo~mA9Pszdq!@&2Y1tRi$2wQ7|pV6=(~*Bst5QGGEi^O'
        'KIs>M<k?ls=F$aw)I-Z&>o%*_ihA1%hElt`Wjuh0t_H&tJw271yF_vg;{rrf=?gyM;pDY$q1IwU?!qE*dAxy~A!B>RwEQNHTay`8heL$`N19x^N8|xaaRn8?'
        'WOCpN_Kue?n3q7t?ZX9odL0tmj*f`P-s|yrw85}#MuoA_H)rD(X;dEOz}n)4>N^FIP~p_rd0y<SPZlp~UsGj~8n&v@_s&DEo6RK(*|Bf9($EyDp3uv_&%Qhi'
        'S4@}#7f4U2yKUQE*}M=f@!CeWZOfFz$Y!WgFYV2<(Z$zd;sT?XQGF-9iFsRNR=n@V5UXozjp%}OJ|pb*Jy*~{=sn;E<L=8+AHpvbrIW#f(fqj#29PmJIozVV'
        '+qG>;4|_26#9rfD=>a~NMa3rT0vVUi+K53c-n5*PZ@Lof<YZU^xwG4})ujlb84)!1mGN+0!Bs=&9?H{_tJ}5JOBE0bVXRVj+*DQ*IaU1(TFAUF)YY}c=BU9g'
        '(2sp(yQ1x+ro&SAh3yI>*E;=BiT67Et}SyqLdv{?b-&B2Yl}rFFEIMleNujnW^{pvX-=7O?t{z=>Lpf9wl)#cI2Y=%nczoCO|o~9>w?q>mJ#A*w3X9^dfnzS'
        'RAJI}Y|X`bH8Sl;19{ecu(Lkokd?U<I|O#O!2|2nFAV?D8w10aK3uGaeXq8HIVl8^W0P!11=ct+HIBu+1NKM^9E?j-1YCv~mWNP+;?@UXi#dyn^?>f|?2PyC'
        'jxz_=D_@c+X(ILz=`!eWf<2t28Ym9Vad$&m^&xy4@)hP|<8Z+qy8&hutzF0R+d~kkSGgHE8ZV6GSlwuWZJJmd>mIwucrg$k*Xwa<&MmChx=pcVw6ZVa6vOMj'
        '?Oi^@dl%sJ-b*gOcO@zBr&#Oz*@yOCEZ5&QSI2vrZhiplf`<stjw0OxRAky$aSij(o-h?gYer>WXFS$qv$kgZiW;)3-NWS^cVQTiftktMlRUIHIgSJcX>`o#'
        '4&pYPf*EeKIiBvqJq{bAGO(7}P0`P`ZD7KWCJ}SC-6!|7NZ7nF;nWw~Ym0E^+^8UCDia;Si0*6#{<;-s3}!QuOYU)wFicqj|0TN?dy(;EfwW))S;K4FVmihu'
        '$Yd+@y+eGuCF6EC>4pfexNTbmuPQ^$1gT%V-B#OnkIh&%S<K&Sa~sg&+ZnS!o^`17%Y~O<72IYmt@#E^ghBqsh^}s}&R1NfQ69E^K6j0UvJ=lt2deM=n$@kX'
        ')_;zuHj(zY-C9+_=m;}M%|#5dhUo^Kyn-x2x7h90cI>08cAcabq4^k3<+Pd0sn%3A(p`*4<weqpwatp#xh3NRc&3u{QqnHBWZP;v&f5OcuD-3lE1d_F5Xk(z'
        'zU?%3;zOpi%f-v%7AIu2HrcpaO02#uEQ3H9v!iXF=Uf2KETW(%=@>>A;3cNabOQ6+E~1=s?M|31nyDn-M6YkF?`@i$fu~e=`?e6k*a|T)HFk62HQn6N-I@xe'
        '?>PjkZ>yEX8Ls0<r``)sJ*J;@LhH7~-5B@bsfRnN>h548*>2l5p=!jpi7rDQzNH=u6sIl3HD3OOO`k@Sq!oyW{gV5`b6Hp{;HQiMwr{Bi>%y9;I3l=xTks79'
        '?7(_wvoCsB>fs-S6_p<5&PRN;)FadhwZn+J8Q1FD>V*^D@6@0067JxwmIPw!gbDQSZ2j=mV_Jbu%)}PK@7!|aHrt~am2w-m`WQ?bDe%e4@jdnEShGSqCQ!bq'
        '9#5g5e8j7Lw}D;_7TsP(laLtg`CMT+1xAL^nE7Y0@1w}{uX7l;!CLRr8`66Z;QZcAuDo|2sqbf2+xsDh{#F$?-nUoh2ZUVs0LFP~BWLSY+cH*BD$y{@-9gzY'
        '7c;6jSUV!`Pwqs^Y)p(xQ$FneSIa#azB)rO9qB|qm4`$7VPU~!h}*eUaSojTJdgV^adLTx&9(O*t%z70mldWxamq!MJv)WIH+Wktz5+QwVmLH<;4XuwFo`NS'
        'DR*z~w&JZKWF~w;SzTS56%<5i7VYtA*S4?5ZDG<yTP{#?MAuZ0!GJ(bjZaa1VX8OlVF*e++<iI^nJJfT<ISVFQy4sO6&vVt5mLF0+iWwyKtXNdGrOJJXxVZM'
        '-e?^*-$Hqs$KN3SiR3)Db6Z)44Qm|i?xXLjM^jhzqdsob?aW?$9&UKt;fx4jcg$O-<dF*3F~!-Zn^)^rt71^92D+s?JU#bsNHMJ%Mr(BbXSa8ID3`QhO^kt('
        'Z>xt^OK&G*Dxv$fdXZDBqcOV}A+6S}9(RQ-&q%cW)~!XTObg?hHTZO%wpSuU3ZVkKaN^;rH!Bu*HhENcJG>=-G{@{l6i2#P=AArK#bG}%5)(Le-PSE^eP$ol'
        '7ME&v`MinDF(T%GaPh}(c~Xf9frPJKc3Zc2r!o7CCD1<0`LI!j<`}wK?8<gtFs-M>5GI`wQ?a;^uUW!mWqg1`*~ffFcmhMyr7~Y`D?;#rF}$Edb3@hjF}X$8'
        'k)4^M!-ss-xb_}fikOS|AiZ>qVQ&H=^C2HwH_Cj~u%i_h@*%vWlZ=KdzJPp<b{k{*@D6qQkdGF-t_Aa;T^z6=UxAnbexnAfen>{J;5lp==jARxARpZkmDTJj'
        'u2zqZ1d#xiPFaSJ_(%@aH>zeEwDBLyX+^snQcybobstw<h>v;~o|40T@9y?T4hi&ihk**dr(S%Wk#U!k`aX*5gFuJ;-Ws^Px00*x4M^JiiPipo#$mh{%gy)g'
        ')$jo)7eByuUIfVr_$ISqf=<j2TuddF(+Wc4YFVPl?S_Z=GOvs=tT?%6PpXG~10bX`bG93vo`A1pExw3VL2Vap+$q(2HecL-*8%wSF<|V#?h`JKB&XBLbL5}P'
        '=3xjh1jMy@&(?Rw??imeAmDdO6>)L0%O?Oe^mNQ(Oc(KG1a_)`lL?%Cqm^fuX_wFAK<@OAayT%gtJOoEQ7{0ppw1Usy-Ye9w~q|R>TC5nx;7rCu6jF^^5c-?'
        'GZ>er?KNGoUM|FmOg-}f^zp@dqy<|9Pe{AL+(WE~<3T781mTjGwk$w0ia--)=_WK^t(WmKwYk2qYr7t5Jtk%=V1%p=7x7ILH$uaBmG<T%KE2*T2vjCHH`iLv'
        'mQO`z-Dp+z=&SWG45$5F^F`3UAYWmsyF)+W|2BNN9(wm?K1UaY;X|(1Y$Xp2#LGT)ao%QC(&Wq(dM~?VZDBr)2`fVr=<Bnu)?>&uLY41nG!Ly_Kpjj2JTP_T'
        'YxS(l3k<pBQ9Y!3naZ1gpDu0;3-4h>V%jE3li>TTa9praVy3u{tS!7p#111ea2tEi`7xQHqk{uG;zN*JxW}H0HdQBCDcxoG=$=P%fe`cupW!POf8B5kjN8e)'
        '(B2#d1`$@0ZSBH6#M3AT8@O-!LcPeW8Pf2QcW0)B_Oz@bK#%<^H(#iyR}K$To#V_~x?oR0CYBkYZ1Y~0Jovq)WoJez41Gp_G6Rl7tFHp#Q}q+k(zLUNA^g0<'
        'w6=<4W`7Y0AmB-^P%qG!r4m))F-P_ZKK)DKBN&(vd<*43X&h@OaoDH#8vO+1QD~*65B6?SGwveq--oIuFPiIvScme~2DrZUj%)9|M*92d)bW1IVSb>D3m>#o'
        '<9k{zeE{UV7?M+&N3H|$143u`U3uV+<95U%v^9BkT{=&=4gMn%`PD9wX=kq%n<^AzRJp@Xwq;RKos$Nz&sdzwJe6J*!5Ff+iATJr&C~t>3&jvcywv8)RRw<l'
        '0U*_~1c!BZ#uhK=g0K$IIb2s2#5lSd01mT=ezVr*bTM9;NbuZdEkhsXgNhH@jsTZmQ^gdXJBcGxbGx-&Xp0F#GqD-IJ`ag2$@8d(vmc0tD_f5Qz8W*(%JTxK'
        'ep(Rb+>?<Xw#kXWUNjt~?lw8AbxXdz_H?pOFmrZWw-8YQ$0d{nyJO1oO|EElYSRnFP@eCb%#2~RJ}9uj)#q8X8n;NN*{j~ISvyUlb%myyug}w^kY}pbk^p#L'
        'pNBsn>~+gYPc-|^$+~|PJr0O6_+z&^7)S$P9^*1M`fyIhe1xx$Y$Et`w>EznV3x}zK6wfBbn_A~SK#-(uue927u=6bJJw!UCl7WFQmp50#k3T9WPgs@@%9rK'
        '^n=kN$tV*jNrTb%Rl(90H_U1t-o8Sw;w}jA)eC#Ew_E(QHLt848g{nh>o5itDtufT)gQf`#I#H%ASfM&Z>yr}%1pvI8TYQ~vQ@D_4rB(Syl_=vQUj1zt(@^='
        'GT3oxZ)@k_u<>nGTDPpmRt!(N5Dydy_+n>B&Ck3g1-Nv6)n&y0F^j<lPs((FL>aC=4+$;-&)UUtsdi^Eh|-`7PIE7BhxB6@gKYpUKlyXMtx7T-a|kwGv$0AK'
        'TNS}Sb{#@rcKO6(7Ng?O9~mU?y94@?=a~+fv4MQm4}Y~)(Q3zcK%gPz;_CBse=`Bl7NFbxChqH;j85;RAOh5ZzWc)+M?RM5$WW=z_RT-Nk6O*|W4b=bb*S&%'
        'fZKcbxc=U6WV|0-ogd6Pg!clu_(7vJeL&6S_W;jJA~}s!@L?L*(gutQ{U$CxySV2wy@e&3&*@bnbBKd37mw`|_OZ$s)-<i=<#SF>FEfRGOu?k=WuuXg35|sG'
        'l^s00VHre8MUDZpcG~l6&oSpoj%hS`e%)uCPEN0*JE#d-9l4b2o{W7!GgrS^E?nix!9`p>@aU}cdtKCrXDF<eKI&qO{6Hi0yGU8D7a_{SOAqN+CBB02^5mjE'
        'qw<SUTNnzus86ecNORP?V?VVYUV1v$DA78&W$$DzFTH4?o~j2Je5r01H`A2Bmo2xw7xl2x(~DLBy;g(!ppV{lKOFbwZv4MMA8!9TE)WWA%WDyO(ezX_%G=nh'
        '!Ug$|1tu!PfX$l^`3Tg5A0j2J?R9Q=*wz-)$fAWB(VfXaN}qAJk7o1jLcRfrL%)(|+_Q>S6Bj63s=dQ?Z{07*S8d+a#&P<^{I9N-AJ!CDOX9jvT}Ce+M&dYu'
        'U<=_7WemJ|$o?|I$c22R;T?%oLvNYe#7z(#k&qBh?Ku2ww18=!Djjsyx%qh+v{#xfd3Jt3Fau@+psN4X_EX#@ZkR^|t9cu?;U;EuBkqyPl|6;+T+0|89CN+_'
        'hjKSCgH6D`x!F&9MtZ~rGF51?XS-8lefSmX6v9un8W3=MxL6&-{OKp~0Co@`QaW<(EZ?y2?vksA3*uoAU!bq;D%O>k!2tN-GSFl75Fce?=D3MyXToT1T!t17'
        'j{f%cT~Of?By`k@rm`$EWVeUQXgo1?W^xk!xD4$!<Ogsk=f1zMCa%pZT2eagS3eDx>X_tg%rK^#jAntuj8BsJqa!7`kgvX+zikOa<AA=B*aQ#qnf;*l5$&{>'
        'NXN8d-7~rO!IDQEz;~OuTHc0qeUR+X-Z}yI_ttUay$8vBKeig)&pN~pBy;I~lQn-p)s+u`otH*(c5rE1G*%#``f$M>ea=LIgU)U@Ra=TZVXA0EILI~lxoGC('
        'KrS}AhTW+9r1%h;V^U0@cdgx{_&|z@@(}bDeY2Hmw*f^vP}Psh2>q}d>Vb}EY;IJBz6*ov_z>iM()VnWPn|+IGj;4q$IAxpzyXXv&Q_}1zzy~jDOtQu^)-9c'
        'L4<%{zLAr!+3OaQH83x_*yM#rWCBj}4P-sGLhxa>!t1J|hN->F80zZZ^3a8HOEX!X-@k<p!e<92d;gqewt`k7<LQG#tnaph2!s+@B>-bvZvQr0{3s4!FcmMN'
        'GO%hS07dI;?<G7MxP{{!0V*VC^BcG@(M*g)lmEI6+`_AqxJL{``wd)LkGji+3GX<n+rTwDpNXiSShwgmaFZo$>Y|~)(+j^92IA01#*2Ny!h04fs|~Vom$ILQ'
        'J50X9B#fYCjD8O{HOs-$_L6sf#G{9cv9MX_ju%N8)dW`&w>D^P-)#jeb==WtlSg*~*U%y%G$bwWjm(qZ<Bc(cbY`z-bSH4RZwx!2?%SJLi{RssEH){Q9PGse'
        'F8QqFLz}OU&+rjQfG!*WU%NYin@H}X4}lv^a{0Ys;zDY_a&ZGZ$8WPq=rV5XZcax15-h1C;eQ2P<4)gZ>vmzUr@eh2r##s`#^jjmggP4C9lmAv*XC7?L@mD4'
        '3Nz-Idw0eIvp;-`rXTwN0`K+_xX19Vc}45aaX!c74&SPvQNhbB*3eyyF1u%Sk4`@*$^9m;>06T9tMMIF*u!P_gu_UfWx`6&-SyUs?IpWMB0I67`YvIw^3NDt'
        're%wnuwq`}+3Ue_F`q%=Z{J;E&w+xZ-KwDIBWJ!2*EabkZneJ8==vbkp}%(l9`Ehs=6eg0@WI?_{9ybceV~}jAM{<z2P|EEkL|oPk~N}HX_C_kQf06Qz8yCe'
        'mVX|BfQ)*(<F}h^(;dI<uwPYI87vUiAHOvUIO3kb{FmF(H4B1inxS1peo}jEkp-d$r~ch7>g?!F9J+A^?Uvy<ypApb8CKLbleD<5$)wJb8-SHV*#m6*>0pag'
        'h%{6zT|H_~YmOXree=KohU=QF>ljRC(wS+~cTI*0pkb-nif)G6&JDB_f*IP>{dmmF-4|er>K~@j3&Az{C1wxZ1i^c9S~=a9BhlmJ?v360Yt7*@@0%D)!E-QW'
        'Zw?oG+XfYYV`-?ag>plEuQz~^iJq%#p{za3hIYC|h&qF~6Mr>~70|Tj-NSzk;wH3yH2(;;*vB{4J!Z6xk(?U({v6IpT!=O@DTFb?9==-EJy!8d2b(yOeG6Zc'
        'xCsM0B>M0?qj?U>*eByLjhWjn<X;xb++f`xs_jwTM6_V-Ls)Y`ls)J5oWu>Fziy(8un(lJQCy4^v+Z?cqWKoebwXkz^v~r&AjAh@9&G4WyY(KBSRV$FIwM;-'
        'GPtWhi;HhJy&4^q7b~}~DY)2hR>T`Ix>7xa{2gU#Jvw3CpUhyg4E&mCnZJm^g&1iN670CmkHN*wnm$#ac=2gH{IG49G~)Q4{LzeTyFTRnWr#Me{f+h&ZHZWR'
        'kAO!CF8mo1PId%81Q-8NK8M<7e_D&xGo6KM5hjiH?%iVb=+6R@VV+WI{$vI{OZFX|m%De>V)e4Qs_HXn<3&FN7a~%S(=->mmCs`J@I+v3Fzmg3%p(JLkavQE'
        'vW}$T0=@ov7B^xt%MQq(+}?~lRBDs#mP%*^#;n<E<g!Ze#;Ul24Tsk=H?P;?^fir(cMsNVyjQ_XMZ1k!ZSS+WJ_vId?_GiC2Uc?71OJiu!5C}$VDcfq*Uyy?'
        'nyvK%j;_6jbzTa|$?XwCg(E{FL}2${ToD;MC7KQF>Z4m59@fJ-oMRuiwYrbQomda34#<WsiMw9*<n{(398k^r4Bg=AaeJ9YWo472_2))p%$jXhSLo^@K{~0u'
        'fvI!FiW7mr@Xhs_HNFn9aO~Yx?{TO%g6*~W_UVfEte&!!$(&zw`?&m)RBa^sQg}Vg^$b~2x?yVVXQJu$TZ|;Gc+<^93j|FvdsG8P)XAU5)feh05ZEwNNNyun'
        'PXPBMmD;dr)otV^8<@&O1-0&*>mj~KbX_PDW_HDU<~_&xsN(g7w;l)kVUW>cO@1Ppz7+<LNT>QPWhxH~Ln2p`exi|X<u-D6NncvVbHn0ng&fB2WVU*@+I#qy'
        '(b!C1tT%WkC&__(yYOMA7Z@=!Lj}xeT&<q%OH9cJb`QUCOD<r-%9&5ezMCEmZL}V6^1GyVHEuJREILHG8IC7ctM{DK8~xN<ygN}dp!D}cZwCQ#)SN<a`;NJ^'
        'dcZp-?NRv_e;8v_i_n3!ntRE(rZJe|#R5;eG@g1c#KV=EeqzM5y}n4jrM(VS+JNLQQg1PsLi$rl((C>>#%z^&v_?SO-j!W*p@NavSxtsb_8_qMpwfj$$rk3&'
        'NUvgVfnA6K)9zrp#CrS+SZ5W@TF}1X3jT^JnL9d_{9^jHjm#d3T@o!mcOb*`B-+);X!Q9!+7WajIslg5tvis>2*hF87eX_utJX7_HHP=NSSLUDR%fjhbI2^l'
        '@a^<&!ZKh<@lD3$$caIt2TAUwP6ffHy4x!!hlFv=lTFY^@)CCBw3xf+p3M5jP(?dM-=B0{OkA?brWPS^yElP*7p~ghrg43c>M%dB0uCSe$Hfn9NYV$BtNDWg'
        'i1LA2u71#DZ66SG{R2Sfg_4|dJq*q{_w<gA7LyP14F74t96q;R0~cB$GTdTgb-RPfsn*jwXua3WAbiRmrAGo_$12hqkil)>R!(ZBeKGNJ2XHBYzVjbXte5e0'
        '({*$X!n8A6tAAULlxkbrz4-&UdQXX?O{$Ld4Ly`+;-zlz*0@YREdyy24&<2WzDmo`GT}juiG}j?P#*euY(r-?qnO|~a7m*zZJY2&bdztBscg|HFrL59U9Sc%'
        'jUAW+K5WP2tAT4>$7Vf}%lJiK({h<;S0=qLSF@b&dorsTM#|bgp1iz$D-&;I2McTX<F^BEsDegB->x*bd)sjL0%q8e;x=z>kdPs01aLbW_qfMGBaxw+T6V{W'
        ')x5?0#R@nTrF*z(dCb8uN{9Ddy!bG;<!**T5v9Jd#t!7m;Lk#gVPb;kMemk94H%07sym$lezJsJW<gr^#&2~TGi`%)CK-0aAI?A^RvEFvNOvF6P0QLPvD6bC'
        ')qP-pAwC=xkfjr?Tw8LRw+X&)@);#werB~6CnY^v1KL~7g?z{SGa3|-vmbg}EKFV)v$frgesyn6KiApy(-{76hQKsa(D0cxMHlbUBSK`H(7Eiws^!H=sCR%>'
        'rXlS|-lkp{FoWEOLGke(C9KIp8V=Gf-kT&b6th!p`y0_7K8BS>W+y14?ih9X+MB&X%$94L{OJs)2O6vhZce@WcrThkHPLa`!Q%O_JSf5*l?;p+{m|QhcpOu4'
        'AVu?MaOX=}ub7XPfcYhI_#7U9uuia-48~^%>>aEX*=J<lc2B8C>B~f(Ks)9F)d71Qn<`qb@$vvqo8O5Ml^~;Tehc1Q2HGScE8TSMjLB=<-e#(f_t{+U10B{Z'
        '?wtv6jPJeVR^#^0e&i(c?x$E!sow3(!-@26rE({ociUb)`Mg_N?ri1Wfx76Wk(^RJ#KD{+mC_-)K^dy}RUzRXVER?BaZ3n!hT0^>!OcWt5Jnp<7L0mE(e+Jc'
        ';lmjqAdb5l^K9IL6m?*!BonNf!{zdVDW9fAobIR5;_|Y&-QmZj^RM}2o<+OFVYBpMXED#VA~bEmZiqo-w{y!}8NUO~O%MJcE($YDTCpj(B+Q<SlP&~P)QU$)'
        't-ghFHt}sq5DfkpE}RwHO2N-yYxO-Glw&TqV=-ENvBNt$x0sm_-heU3g~MFox9H@jA#JY6?cBn-;B5%`z8e89x>TDr;*T~ivgOsdZMgFYppdM#i^f;uwlK4('
        'rN@yzqidl&f?0>59Iv~UWsTs1D{!dN0_^=o<CZf@=dTIE<0fo68@H1tzU~hS#xSbO>e&P{;3J?`C@(CO(S_US!af@Muu#^u;@e2^x;wEh4`qFA8hwGLO>`+e'
        'LR=<E%cyihbrBwZu10iVls~IKeoMEOaEE4!(iii$2?_|oVe-X!*(@$>ke*B{fBKe5KAnAu+|IqzyvA=?=5WXuQZygmbvoa;R5R~0{dkPbT#4~SaLv_6c+|IA'
        'qB$6`@nZaz5V&dJp$~uj)~rDBozS|7emsVy>?PwFppE_U+rgBa*;mwE{P{Ht4ds^k)5V<pEHrdb6E;Wn*O<wlztv_8%gx+=&pxBaSy`A1z<;JzSD}~9RTX2R'
        ';W{W2*=N$Af`jHR`F~8`LQ5C=D{Ma1!*}U*JO)DtM5#oK->1jtHB$xUVFI!?lQ(@^knu3;Pgc%u&vnv7kO!#i$ei4}5a%2PSW?R}TR?eo_`J#cNKk3ERBu<G'
        '7l<mw-XhsNq-UWV%|?QRaq3AA=H14t&iA2Q@q-|TbNu$!5BQOWdt)JYj^ExIk(~3lw_~fPK<{?i;e>g&3b{3od)HY#ySTT++#1KdgLGaD$vJ*&-RVi(0a4)5'
        '<MTT6-q|8x=h)TNC!a^nL6K(6LI}Qzawl^%lmV%A`I(1tVPNy-7z{3<$JD2wH6dezp?G)t7R3p<<jux>+;I%l%voPaFq^b8cN~L2RvVx)n-72Zmh@LsdIxZ>'
        '-?Y`{l!A%!XWYr?HIJcfj^hZyMQYjY*|M-R(Hs@5>pLjx0aTkk-}~aLVLPmeB77V6K%3RC)iDDr9?)lp7gl;YBu3*TwiJ=*PGST^D!R!TQ>Wc*U_QbrnBcJ)'
        '-I4q>v`M$mUL@vptJ|<;V43^?ZS85#3SDF#)`7&X(W46?yWLy!l)z#*XJ4Ubp+JmVlM4`cMa&w+U|}Jm&Ule#-#wX;Bb#ThXfvBTh+#{@Oo)I+&F$YdYjxT@'
        '`^awhR@)TLz_E}<QvKLl*kp{H8DhPVXA4d1R1yd_{&64iT@t;{EDWZ`m1f9vC3>mZ*cF+Cbz?fdD)f>?&4DjAhrlJ!t9j}{qF=xkG`VB9bRL;b#R4U}RGzR*'
        '0|H|Q1*cVAfgYCRSZ-6YhmB;Y4?i2~a74lSR?&~kpb#Ef@i-gC9XFi{Jw|hgR6PPDhp*5pME&r%#-1&_6nX*}bek*+d${^M;o507&%)$8`?!ii%Y?8f@w!hz'
        'E_t5L+DLLRFU)0lcNv@#*{6!y2=4C7^NOVdg2?$!zC6z?`cdk#C;KzEbYS$VRPF2NQeB`IUk_q1hJlD#SY%gIpFoea80}efUP#Att&@WeYivNK$p;*uXJL5E'
        'l|-A%t!@rl$G~0{G9ERpJ8T}|XTkEU@nY>)b3LX@6X_IFU=G2FXR|`^NY#eML;@Dd-XI1;8bkw;UbCs;=KEmP#pm6GamDwM4yQEl)&%%OdAC+_C(64u9yw9o'
        '?Y!!V@@{7wPLy}6jXTM_+t%vCbmfMX3-1A)mq&6+^Qf1zZK)(h@7>?ywoV<4FuI0}tCxdj!_~sh`u&L5k~@cy%_Nm9X3o;&(s_*AmU4uu<mpTER8@jzQ0J)T'
        'iY}d3%<4E=Dq417UO>VQvyPW4V?e&M9u}KSMh*6#=@NP)S4+UrZ_2yr(IWH;Jzum$%r(6TMI*&Akt$^Gy&sB3gqB4VF_r%!6paX4kSjKS{e`g}>Qg4|5CXU9'
        'Yx5FI7R4n}_~DB4qS@5258?MTT}}_O6Qn|zUfu=C;eogjj0;lEbO|(jc##c8a}f#$w{MH4tyt5R+|4okTr_RL2=NdCj(w~DO6o<dg^`fdi=6M&>e-0wgcD^w'
        'PnXrR_y%_2RxSf`ORHy!z=E`qI7)XOqZ_$JXS?U<l6qv6(Ps{3kTP6W4~xl!k{AKqj=$m~0+96FhE>u<G_>MK%&!CYW%hhesmCjdaxj^UF}qSdQV}~&k~DU6'
        'df~A`Pt2m;!UgawtQU=yZ>Cloakv&ML^4p0Sn%zh)VB1H4MaV0fE~NLYn=~s<tS*L;TY3~a+k*nuYzSUqN;MBo*ri`)<=f!xxly;KSvX8;0r;_Uvn*1Xssg|'
        '3>YTO>4H7LKYr10<<rG_q*2>FZdx0myI3y*BgkRHI>7bRgA_9Gm5?&*eW8W*wCylqjSb@52h7{rE_%TXnoObT8Yk;ZjfzF5b;w(cF4lXUlF{g?P&aa(&g&=!'
        '23?3Fr%_L3PmDNCK;R`OCP86$L_ZDnDz@xkC#GEYQLMA~ixx1NB#^u+hti|pNMO-4W2xFaLp}V#vPE*DDDV_|5rEFQVuLxJiE=eYTR0IPyy*cw8l()cusuZA'
        'LisLGbp>SH#d5_Df*ekqcV`ED!n|AWxD|eTXE}1J^KQmePmp&z+;D31ZnbeI$h+&Sh7TCI_yL~tGDwz@US-^oaXxCy<Vy2Met}VE1KWrGPHi5IvMMmz*iYKt'
        'kX=$6`<a$I)6T9k5A$$_&5_CMLZqe4qkABzh~eDW=iV2UH^@jm`V5!UqNU8E#!ZlcgAjIKnOAt7Bl1gJ=en!RqcNi66+f#UqASeHaO*W6VQ9m5R-s;iF~z94'
        '_{J)Y1Zy1b@VeebcZ&mIjz3yzdWzlE<zeGoF>V@ERMTbiFq%u$OoS=4==-YBEd<7xF{>-gV`I^hf!z&z{_qm!(Vv5_IRqQNtx9JQw?va8U9!j4O{NO8eKTEB'
        '`yRO%!_Y4ZgG-c0eQ&6?lzDn(CI%#dbK0G^wf8!(x(G4a(@>T&uc$7lX1`24nJ>*F`v7gTHC0-3wRx7~&Y&>@^y*LCLPUW9GyVy=_)%zFg@KQYY1d=mR#!R+'
        '$Tj@dUL>Irg3~M~F8By<a1xOARp{qW7vc#rkRXVs@7$lnBMB{9xD~8Q*i9N9QD_xHo+bg}r0LRml&2W~(0bV?s281wHHDBibD)<EY|(iPJ~7W(JL=l{A_~pK'
        'dDsiHAGmxT@&x29C}>CZlhCwHatHO2GTh<LVo>WcVm5KRoc_Qq`#v=+1Ewt`m(i=1FPzaAUuJ1nNF`$!Bq`tqy^n@0{@(`2BLZBIiywtXGABC|hLGKr=B4~{'
        '6az^lHuk`#nXAL-5ss~M9Y!x-aQNv-2IJ2_A=%BtgL#I$I`S|wEURaumkS2NRf`ThQanPBY1?enVp9p6ytIsgc*N%aXwj$X5PCS6kZcvrV0}9@PoPIeGA&^3'
        '{CyvRKXV<1B_EK1Oh!s`p&qq7yIG(|F^8wnyNg#n1$uXRT=9cchf|(+YXQ6lG47n>7Sy}*8(GeJH&d!7p?5pua2l=LE9Allz18>uGnYO9c3vjQN$KGTPN<fU'
        'Q|P|63Q{)Ahsn9nT}>|9gM|)e;)&yAc00F}powRLzv~Mpy@;Xap!jY=g?<!TAWO97BFwJs&TrkC5fyDSLBqWWS*_cQ{iaGli0>5q)~#+0=!vSU?^d8+d$&-s'
        'dfG_ieA{G*09;8Mi6k#<lW|;#ok`-lU(9O9m^inZru>2|m!I#<w!KWYo8~imcx_ZBJ{S)S&F|ilo@=f<HT$l~ylf<rGLhJKXXSN^5d-R2$6sJ4To$3%hvkOT'
        'Pie`8dys6kpjazdCx_xTZzljNW1#`q9WJ4VWj7)o9MSe|dNpqusKWp*;TDv9LJtKsZv+*`9&7Yy-r_vWj0#glyJO#K-{NS?hDOyFhVPmjZGhK6eBS3Z*1XFk'
        '$SR`by9^%HH6{>E(36i8Sl36do0tzNC~@*0rB|6`AM{?e<0BDprFz_+LAC-nv3r~zDX7*_V!9z*BzC8f9s;Gzwu94d@&F$d;xKP&%DUa1XIbfC$A^y%;fcFH'
        '=Q7hP)8-6xqsh2;z4Q>Oqgu!A)1AGo%(3D@#k6m_%(|XldX3JjKnsqKwR@aiBcipKYFCfdg?m6kQc+sc;Q)u_z`bl?+0a4^)wZn%u&ne*-HH||7k6;Jbb8F6'
        'l9_{%@GiPpPI_1bCDN<Wd{@t3Mc;}vZq7{=X4CKAzK+S5+KY_>3v-{KKA9&1Yl+{rape$QN)ND+uyBhP<C?GSTZ91U!**Y~)A^%ASOkENAXsx;^bQ?xHJp}r'
        ';lV-a<$yskg)&OBF+CSO-Ogg8?)=d9^bQ;X=`qY7hv>pooUz+OYY>s4w#(#cI3u$_PAU|!%;;W52FfhlTZv7`mx4Q{_qnPI>)oYu#Sfw!mPYT!0r)i0yS0s5'
        'lNdK{BPZ0m8C5;!Fz&}3!UqDm_`bcG-jj3rJ)-kMNY)?*DL5Q8**sC2YoSMpKgcwkY!=mR-3B5u>Gf$}zc{!oS1cWTI4z-}*frtjBu3+qvECzjkl7u@AVLa{'
        '9;&~Q-NtP+3tFv7TF$}s&>J*rEMjMuVyvz$IcA4XrHZc5+^(&*rqC?s5qE~>c5Mr@>*)Kic`3~s#GpmU&QEKywc=aoaV;t@sHyyH3?hSwoo9U2GRoYpZDb=w'
        '#E0zA&Bh?YyE8+~XglE;Zr3&%J~n6fe#wwH?lCo+MK1;lCqE4hL<N0;&VOIrt82>!#s37efyl0h9s=lwGyrlUyB>O+0-Y`~amkzXe2rod(>lVDaeTpnN7FXp'
        'c2aR^KoH;Dwk_;6?tr<NtjIOdBip%>1<ZU>=)S)S0~_7aHlfH|N)L~Mg31vCN`KfkL|rQbY?hV&%3q~a%cKhF)vPU~3hv@IPMY0W4EofWIM-zJhVCpzg7G7k'
        'tzLSCi_p_mpm(d-0ncrxf4Hk~IN@qr3<>(vwkj*Dj?0A4Zu4g`ki|B$(F=R%@WWh1C^6wnOF~KaM=`Mep#2UW-~Fi;p*OH^)bRxSe38VhlCUt!(ecU67sHdq'
        'n-Y=?8%%&?btf@YGipOtF&LTYZtkoteKcB~tcuc#JBv}+&yl29$Z_+%RTwAAcG;W*F2s8si$PMNb_YhisRo_4Z9<@0ag)L^s&_vYqeeX?oe1Tchjdaim}gmE'
        'Hs-w-dTN~nJrLF6gvcJ@G;X`VZl)p+h8c&0@_?(%EYhB;p?lF7y!sfb(uv+XTxVm^eC8=?X&!7)@#rfenHQQOEPL*qpwn6f_1)0ksw*xR#%ejMXlXN%Lvs1P'
        'C|Bz?+;|T@BziaTs>@mBCW|Y65aDq0d3V0Qt9N^67kBn<Z{0>#@Ahs|HM}2ji0=h*>4Wxa{(zJ#A0Rp}eIz~f>z&z2@(%YPk4F?dEF1?UW)#Wo-BySO#6J^1'
        '%;LJLBpXB!oWU9+x~*Hhi4jF%9aeXMcJd#?29XH!z**bv+?werxrN;L?6+>|uw)cy6S|<ft=oY)f|1(k(&fynG*339*b!OnHYTfgJ5{eSOHLKDcT`vN)=CCT'
        'JIA`ZxvnY+KYnfPx-|q9yUkm=Z=q{n#=*IIKo8oBsSwyPoU?}8z2(qC`^<{ky|2n@E5c;Mj=}v+w|R>kjA99YvE2u*oFGKiF(InOPRZums^~lEEN80L!ZF<L'
        't)MckF0<}&Q*X_ijY6fP{@y45SMwGrl1lIjhO5OxdW9hrl1*s=5m4kdZ_%K4>#oImQL;Uv=7vstvzqs9^o9vQ;B?|H`+nHy#fo7iJm=i|d~4{INm1}GMtQG*'
        '9`oLKJ4f2H(f83q@j^5%&5m6+@c??9rc9srbV*}fNKfxMlh4x}&30bpM0y3%6+4tm&d0)e&_9^bCEAxe7JRtqaV*(@-@G8AlP+aM5;qh^?q>5{^l;%!Wc5Lt'
        'yy)C^@(?+Ba@)fq7tS-CRJ3p_hB{rGXIfuoBr!({-3NM=@6J#bgOo1L<E6CzIAig9tjO}v!+;D*(0nShi}O?#QDb1ff^@>gdF{qig>hb$<|>ExiN=)!sNIUO'
        'J9hu(^ldE>r*;B`k=_p{@D|;D#1NvA;}thlyIL~{y3w_$R=hYAt@kn8Oph65?bFW7x;5a`fLYJjTdvDJ0lPu{B7CxTP4WtbL3>HkB2Ju+g&ytSM(%iNm_vJQ'
        'TV&P|&(_IaeHqGqbiP<AL?04*;W+3W*;pyUGaSsH<DeI@a)5xQVG@UHlYASf8teNQuJ}QCL+tN8f8%&>85idVek0-iq-y+N&LO>3$>k3^tK|b)uD-=|Ug$_V'
        'd*N6=m~0w-ilfm(2TspjJ1HX;``MUQFFX=&rDGP(X?h;XUtpqWr_&vn`&pAue{Vc-0;*iBN*sw^u<$c&{@UHOH4iW9mLg`_lvjkB+5NrqDK0I+GLc};i<^nT'
        'JKc|wT&rZV*R?hC3+C-Xda7C573kSMr9*F06EKK*#d%x~0~*-*GOMwR{pRvwuiA+Uvly3jrLqR{K|)B?@CtJYJw1tpuo=~HX**9@P6ty$SW%2eW8fX2$5hB9'
        '9)k7~-`w%fBQuv>h){EetsR_4<yvrX!77K`g5lsi(j%j#eqtiGzq92a`!Q-q4vFD?a!}qEj1n==(`%1}>I(9(Xvmff7feX+VZ1NFx_^TsVV^5m2(K}~g)ssZ'
        '|8Tpt%+VDbuowy}o^u}N#My*r$l`+Qtdc3zGPzH98kL#+c5MmRSLkxmh5T9V+G$oYkfy!vQ{fBbk%FsLuF8~B%r#a48z-|c4i`D<L!L*l;RH|$R%W+Z+Zf9u'
        'mJ6fr>XCUsok;XoV422HTsBXzKA}G_5H}r+r(Xr3Vi`N>!g?)V6|2z%?`Zs{;H&d6ujm$RocBDDcHU#Uc!|LT9m>1I&Fa>Mh(-)HDbXczKwe{A6to8rgS(_{'
        'wQH$%NGMV*a>>Sdka=wC7{;M18g3p&dYy;SjHM&+*^*SRAP+Vl(^Z7`+8?F|@;LdJ<l;(qmFgOiDa=giJzzYoIYSt99kF&DX4SE&71umnW$MAKTX&SQLM$U8'
        '*w`g8UgaS?TqWtDHp08>@DQGjTQjvD2;3eX#A9cvWY1*eHJ*7MS-B3ZqpJZsUCcH1l3KB>Wl6^6R6|=H9KSr^#6)4smx05pF03QhHer}k$-nk--CcBQY;Oa%'
        ';`^9}INqE5#`%FmTzGFT5<i$sO&?4)<PX$v<%3pg{eX#U??IdwF>)fiNkxNmBFnah>LNQmKKg$|@Xg)eCm;F(DxYZaJSzLr@F=`5(TstGTyU-TY>`=(jgfh?'
        '_+qNcq42b!2TP$w*FARC>WS>=*b&A)h(g@9(1XGI!fOhLtMU@bhy(15{%^)B<Bt$sIUa9Y<OxRfX44(8B}+-~I?Dg1d+ZL_Vls;HMq}VmFK)gfJ36&7F!e?V'
        '2{9EOvP<StMSvZyPQhXD=zBH`#|qZdjh>mx7bZw;d=J6Tj>yi8=77-{3i5)flM{EQeVGkgzYkx=x;NHOWXEQdt$^3*n>^RNFVzKeJY$^=^i84{aAt;lX6Jxu'
        'cl27b)|u@Hfr7#2R9*F5#@K+&p#dVxE}rY?11J?NXU@lS7_8KcN(X-rpR^;@Trf-!9qCGS@SGqEkt~#CBV0yU4?I^@0@(?~47qNsFTVp>^0hJ{MrFA2I|7Hv'
        'vc>PEPCxuYr!M)kDAIQsQ#+Mm%o0}%4}ko1@!T{CIN2_{-`1k+kf242exkT54xDQQzLLM$=^BOTYVVi?LiJAJJ@$;+`pBzbLXRondWmd1;T%Rx)=s8FTbc{!'
        '80@55%6YTTIxRTYK^=G%VsD*1A7pa~Y)BVt%NI$=^2uw%#Gfjnv}Yw3&5f664x0e%%v2Eei(AGC38;;*uEYZ<We?6xya+lQ0^LZDvZLq9TC$9t>@ju?LCff7'
        '**8M;7&}C#9XeH~`3`cH(-`{ZN|&dH-S%fq?d$O7u^<?TS2Tyhq1%GgR|>nA+#1@)r~_{=L<haQj9o&rZ!Q*kd~v#r9j@@qQ4ngrdxyqlwoWWMqYrTYy}FE@'
        'Kmg-N6c2kub37YdCK#k=$6X9QvbzhsUyR*NPU<4;?$Wj52iXjZu)8((4Ih}o#Sa`s(gzc%`GYBj@__`de$YW}AFyxz103fii=5!j+-4ZRM}xOVfQ5x{Y%yWK'
        '8Tap+Phl=$4d_Ce&EQt2KdZ8*n>L3AMJ;aTg%&tXqyQ7I7p{BQ4qa1Y<7Ug;IgyjK!&9HLgkbr&yUv}go%ZF_Xx(6_;dW=qYGq`<BUr&I)@AK*tt{yG6YlKZ'
        'sKpnY)L90gTZSn;Y=`nG>Opi%#NHFZPW8s1Q<AY5MA(u&)=vLc8z<%}C@OODSUYm-gMmb*Vw)Fq#w{$}EctMs+s*w>2P@jvWCno_E_B+d(XB{Dj70D8LjOH9'
        'x|W%T%v~#Ocwmp2S|L*1NP~Ueu*DY!H52A@7DnNsy=;L?*j>@GD8)y6_<rFdTH~HP{{VYgTYAgp*Roq5F0jWwEVRgCOuKE=1MJ~o5i`+QIy0jW_A-!?8*nv*'
        'eSkf}0~$uxMk~5t4|yF;Ap$?r?zy)T8H9McO_yRJ5&aJB@lqjF+_j(&uvd7o*saFym3x4_Vo?P}OFnWs?7^_-U8WU4>I2n!+Huhd_ef)>&?Xjm?@d2uEk-Vx'
        'q1i+B@8i8Vak8Y~yR-@0d6!`td7Sk4>mIJV@E)?=WRzCi)u0RS(VHd)5=ZFp0`4)}iS7YRU0k%s_ibn&BHD8w?#-9O7TDtgHkh7kPL{2i=~Tf<^cOW>NRBlE'
        'r9BJ9^t>8bE!RH|7g&L&uQELHjus_O`o)6MhsWNTF)l0z15l2EiVXu)jt$(rOSpO>W59Hjc(^I-!^DrEKXy)DZ0#{lf7TjtY*Bc@aooD(ouDF}yug;W3y2nz'
        'mrYj)9>meuNxnF25)$DTh>_ABb(<Ga2wZ1;Dug|JGd_R_{$7<ch-$>adl4V=iZLbgsv~(s-d*PXBJ%EnQWukV7qb=LW;CSm-raW*d3V-uDZRHASw!C5II4lY'
        '`&ov?<J~CXP8#pFiF)>HZ|S&0n0Jfnk{2y<LOtt_Ssrx3{MYkCrdBP;4LN1^n3|Ku<5fpHp3HmWV#@cJViB4|jMjvCrjPY#-jWTYeLL><KY4+Wf*m;atr)fp'
        '59>uLYx+RQ(R$Bbhn5Y7Gq_l?m`meP?yxcN>+1CSv$w-ft3Mm7L201_JbN7%6|@JK5Dt^!#a+?5SUjfXu?21T{{_z{@5_O13-hP(66JFuy>#cryO17&m0$p_'
        'rhQ_*oMxpYf!XLDM!T*O@5|BnU@)#R+~^=Z@=j<McWxz`lkP%2OCGY?G-EdGb!jb*m{z%7leWJFkC_W|(hFwpS(6`erqeOegk;5ENV_F?)EcHRM_+i!*e%O_'
        'sH4zNm|fQwjanMupmHMBE=S=KJU-<Q4YyI7iB=(hhzx+z+)izMmPEUq+S1bzX^Ra?t8S|{Tl^?-wL9Ou#%d>q`wZKtQfhvrEj%&akpjXOCUP}uF;~Vv($Z6Q'
        '821=nHdEbVhPk^$Zf(Rl*Z?EC>gkWwj$?q8^CRuUd`pant%=R1aoo9ywv{m&h9-ee%sje{+HBnn3rE4j$!*j&(-}2f(C73UwK=?;x<H2v30$ZhNAs}Wh#s3K'
        '^fHNCz^$nl58h1>l@3L!ySWiO<uRa#whNU%1*1pjkqS|H$B@@=a_S|I1nx4oTg`9JYtL%uz}%Uh+m2yY7m+>QhNDnjH;>O#5wAlDaeuhHIq@;g#fwD@VXM1J'
        'b@6%8QsoE^NOhN7tX6G}aCtCNdiHa=d|tr$%d8HWJ@gfLoi&=!I5RO&T|$rHZgkM3V_dxJ9%1i+k*7I>A#s<{yUV#>5brJ}bv0}6LblQe@eGU6yYu#4-P${E'
        'xCQd={6rR`cQcK;K;GRf!-?{4WpF2<ciT`sQQj>vck+Aph|Y@^IbojA0>)Q#?wL$?8NEzwRt}cCmxkA_<;^A|qK0fSGQ0cIDa0Fv>%$6ijJ@@9!aQab3&i1I'
        'zA<>=7hiC{7>ok31?=g4`M9x!RnSC<MuBCgUwi2qI-|9yEb!yd`!vkX-=p+k@&Sr=&hAm}<seQ6D`_OXzzEKY$LK|@-E*ZOqFr<(7w0hv1XBs|e_;k!A~T~D'
        '`oD!LV|d+KGgXb541?=Nvbwc6TP9plA}6sIees2{eJvZ^y>78;SD0r8OLWFMzA%JRc<tMQ(SY^<ilVYLAx=V%YtSVHQ&q+3o2Rfb(4Ap2D0?Fp73~O~5|ewp'
        '_o?fNKeC=g#sEP8qi)CHGEdRk831mbXK9bQKR{l?)}K^ziv`Ty#6`ne3YA1<FD@y&d>%P3wA$DlcTHLy%Y!B0xL0kR#^QRXL{hxSt%I=|e)pCrFgjT9dDZ3f'
        '@JL__=DZ6r``#%P4@yS6XV}Mi7N0jL=)kra_@7)p58XyA`1{X2S#;5Ps1ymU;Hvkrphf2u&hU;HbkM(WKwgClhI~n=+jkS;1LXBDnQ7`sSCo^?<MW^ni5F|u'
        'm)pzcWuAgvV*n~L5gmPy7hikj4bE+C0oF%LUjLTIM^6I@&fJjZQjbNrBG8Xsx#;z8>6z%{s^&@Rc;#77l<ti-ej)HZ%BwEdQq_ME!v$o|(QDvZ+DO(t$<Qvt'
        'Yv2;=5b4rmRNk7`!lmlZ#^1!g3lHY<zeg$qF+k>`KXgF@D4978uab-Srl}My0G-)-w}Xq2gkxipOFo;6_+U+%33v+T|85Hx%U7t(PRRN6TDUOUype+#&Ugu3'
        'TfwW03<nGTsF%o;m19(CO`2<Ax%l#o_nG&rhkF;9n!@|At@J@s!|LJQIsL94?wvbaD(}rjRuA`PH1$M$cS8*)t#_x6I~%ySP1Y0d-LiAx17zogjO3Maoz3`('
        '^R0B3)YEF~<b5IH+dBrwc<m0-y!I^-mRe{PtBbUE*G{Zwy)1?W5}{5ryV|^3@l_fPPp>_v=OpzITf?;^#*SL|rfa|0vbEXK$&kZv`?n<g0rjf6?oJQvar)t^'
        '55?QJa_<Ct%>-tavQc*)>FnNG9vgON%sItcU1=V1m6Tv~rgxHfaeA<ZHZ9S}`7B=d7Sup(iQ_`Q@R?@<5kh`Kq?l<NVR&FK(YORdOeQC$$LMLBXJHLGul3?M'
        'aw2MT-X@Kr(ugQN+GB_^5Q>Ck*p0uS7fR+Wso?}Ubr<f@d`k&DO<~g9{w<EMC@v?XJFZx-eX;y9eDWG$WzEHVF(L>wGGOjjiwo~rMkx`*?4EtRz<YU+WW*7_'
        'yCtmtt$qQM3eYlT*PJZ8r&of^H4dr1=VUz)9~NtvY^Z44Eh!e_<Mq;RkN9VAV=lm_<A*F%NcBAtb>Y2!2%b7#YvD!zwsVHlQm`nE<N`j-lh1MTv1>IJ;KN~A'
        'Cz*C~?T^F7d&Tk<jYrZETwdTkZ3vOd4{ONbo8@Ina(F=<cG-n{uLCe(JjjWeD9dv3IK8YxqEM{q^w~Yj&;IQ&Vw;&(Twk)s@X>}-(Zk$vy_A+KMGhS>5Q?V1'
        'JAT2M!);H8XugCXpJ#1Dmx2(Y&~S4)xRc4P2{!^cQoIiC9A*cg+F)W{<h5`qgc?F~9mV^!!Ll90`Wj23YK=CxgNqQ8fwV}5PKj;@cS78;v~}9e(%cSiL-eCV'
        '*=(;ycL_cdK_G8|{)pA>;95>bH@o6_@#Z^Pxac~VbJAYh_cqvS;p!@|PpnM7m*n$%<V`ZEXLBf_y8Ip|9kq^Cxz(ljZc<ZM3->N@E4@!_Ncp|V@7ck9?Gd-A'
        'y*q!A)ZUM#p48s$ki$vs-D>5|4(^*SYxsboi|=urmo>7$9+?0*HJLe@7invhJmPZw>RKbLkUNWkW4&r;EE0Av)J5$Pk8BObii5H{V;fA=$|M`wKQGqyi{-3x'
        '&vaWafN-9IJ`9Ug5m_Eg@~l*F|16fml`pi^8n7kCYr@&F6q?(><&JAZY&Q6P@u)lQaYCvR%>I?gIIn-p!^^z*FgV+2@d@=Rkw23}9%`mgy!I_|@QB0A=3rM2'
        'FQHx`4y>sn(gAr%I3HfTjoZEL;0`L-4trhP8QYG_D1$D!TzpR-J}Q`=nL(dUjgZ~$E!HqvS^$-}2O=+}9)}JtJ%M4hjjnu**+v{oO+<rvvfI5SRT+GWXezm;'
        'dF2bEXUI~`tSb4Yd1L}JdX3LP^_#bPSrZw~iSr;df6Nw-W^!AHS-`l>+X|&l2v>|3-gC`mX!peND&xTuebYQrO*q5Q7*^LyMZc;bxMkwV@}vAYTWlM2a_4kS'
        'DPHYc`aH1^A5*V6yvutUftFr$k}mdm(AB?%RU*O~ao}ab<5cR=NY34c9xgC=*&=HfH-}j)>Cy`?6-!vL>C;qQTjZQykJ$zglTKw^W~R&QA(R=(!h~k@XuW8L'
        'u}ommVE1`F-dc9)jz{+Jcs)$0v?<~=ysNVptq1;NoSh!o&hV~d6t<28xiO0qb!I(Sn5#@JG<TP-Me9+S>dc=Q<vUqtpcL~bXD#UgyFkz4F>z`lodN3%m)Gml'
        '0M!xiQnJhIVS#cOiIPbBg4dfQB^C}CmD|bX^)kaIsh}9x70eG>Pgl_p@{(8W(t3eRG;$*PAn+`{p!LwKN2qOqt9=S&&3++a))kXMwOh(BTCdV_((8c(*=~2Y'
        '(iEAGF)hltbf*@pcbA*GSiQU8t@Jjl;lb(Mc>OL;@6IRg#Co?DBPXkOJFL2}-p$Oz$?Dx}<-!Mz*7%;DOCNwbFK6WB^$PC5$dzFXYR;~k3bq>ovrGWmaEQG`'
        'Q>N08O36$!J)ma{vgz;1bl;6zP8dQvwPtJPYfExxZUdIy^oaCx7q_Jo>h)<8<t)uKs~2jkH%S#7DKDAP|J`cgB=%HIO=c~GaV>1fXZ8wxL7+qDFmc^f*wccY'
        '#Ec(A&rYR7#`A-0!Lz$=D&&}j8iRSUHV^Dod(jHH!8n$8Zz_XL7=bPA-hRo)JnNKW$e10Udf7#L`o0l>Pfo9J$V=C}VIyLwt%g5@yKH1=J6}4+C)#6>GN3o3'
        '_uhO{6%M%=j}Xg?$ICKRiM9|sP5D%kZ>mD-a>VT~#8=LF9CLM8E=Nx<JXLz5Q=`|ib|34Z&%|=kT=BLl;Nhu)%QwxJlrFFK!g@4kdHE1>@744Id)STzW>&Sg'
        '?T~tbJ>Ea<t_%csHvt2FwIhinaI@{bl?T>S_1}O$WVsg~>(Mu%g@gO$9$fIidOW0q{U936#d?VZADk9!)+oDR&lq!pup8u%3--w8X?7+M3hRTt^4d6W;F5-2'
        '7{lb#)#_pEmN>rj*7S{|T=CBM^dQzPmPY3BdcC0ri}nlm-swuv&LjkBGlyDgu615Ox{`^|j(wj$Xv=e3w;nqZ3-?H#at~}v4k22a?2Tr?Igyth+oXM7T;(1T'
        'aAPtAf}1~@QTt>(B;z%58IN5N<;YDsq`mghkzM7UFfO;Ab3cX`#GYP5RqgnnCk$m>Vh`&G`bH5)yP93)9`X)-QlssWYw?IZRA&f#Oq=Isp1~;*0f4-Ker0uu'
        'J(czaqLTHsH|`g)M`Fjc*FZO+c9+=`o;KICaq%=+a?=2v!4n;q!J)<L-9)H9M0+=}Tj_(?hDGh&S^h3+@6Ijmr1tK7N0yh~-T3Os?A?z&gby@x@qMc`eZtS>'
        '51^fwIC2tudUPx(wll)7-Pw$-9qsjTRi|KXKdbpROt+6)aRJd);uzZY?4}d%q07SgSYM&<vedJU%P<kb7jhq%8T7b4<T>2)4k5g=0&6(KgbbEN#c+j3?cqMl'
        'AwqSJk(N7!YtyP^!VChe-PsJRd5KQb)*1HLgA?rucGK+0rq!OoZR2v<;D}!_`-sy+dpL>N%obR!dXhbR^G5=6<CUCt+mUc;F!5V8`wfou>2`5LvgQe$lYFtP'
        'OJ6-P3g!!xr?I<ePs<v<2&w?q*6rdl(t{Uj9)Z%sox(*FY-0a{WTd-OxU{Z$?pO<r;aje#2q0amGG%o6UW?qAbOo))a&hT@Bw{dx8wTyy_(HVD$|8IcA^QH>'
        'EWD@U78f!?;aiOU7%o&dMjL^Fvu&4MU0h2x%m65Tv+9$3xcvvK&s(^B&eBg8l)I?e=}J@=@Zk@_XfXj?y(V`Im-$WR<f&r!wBZH#D&CA{A$U!pT64HD8^6T='
        '9WLO*L`UmNe;>P@=o%&G*MS(=W<yZX11`IL$g)&HS^?FGLLhteo=|%y0!yb$-W#KNMM5URQPBOR-9cmdf+UQg2dl2^ZYPU;qSbG?XkY}_DOraxwi!o+)jrO$'
        'C?h)lw57sD3HFE<unmBDe$*}=zsHO@$0>+z?1IOz26{WBXu$9@xTCmwlMat+qFUlEy;}Sp;le7ea25`G10^m`5S>7zy>MAM`no*~Uitxt^;oA%@G;*-xHkff'
        '{WV#-J(|;r@og-gQg#Wx1Vq3onkX@!-y7z5O;D&HbI&fn*Da-x89ChDed`tc@{s?b8ujTttxqnsA=rAs?qRHH6gDZrFT9d(GE^76cNf8xK8SBP@!qZT?@907'
        'n#es=dpBMrOSN}9!x}yqfQTOm=hFLTYyN<yD<42RFM8zU_n0q-3exw{zC6ABvoEumWn{-GjmR61;A4Yl&t=d6D-+jLFIn#deQ>#C39WJ5U@0~o{;KabM$1%B'
        '^)cQ<jUV29#}>hdu`ppC2uDh+9>GTvtl2>_(-e23#uM{3sCFGU_7HZLt!0>OS&zDpkcqp6?$Yj=u*hZuY^cEneOe@~k*JH;adoA8sA#J>+v@P&6MoOJ=LvI9'
        'NCHD>+qSj_HHf^M3>Y&8KYgD)N<L=K0^Wnw#e4%b4L&iT;#6Jb9_XSXE5n$6zHnaYxam*}*UQ~mn6DRmqzu}IOA_vh`548w8ox7P5q+CI6j)fDRPzURF`s1-'
        'W0z>AJpENR2GSdHesSk^L7(1B;vtx;<EmWcUc#k;;cC<gA^BE&L^yP_pJra!1$~_2y;yEazC>0muRXmqNNYeQyX0bN_cB`&4SyKCR$T2~0yvwS_CV(6g1$jo'
        '3PvG~Jmuz!_q5WPsEV|F_lc_o`cQLMqCQnLh5Ev4Po)5st*JM9NiOVrosU7f4p9bZ6ZQir9(p93nHH|o3LMEbUtuU8Eg~bEyF>5dpkNvzg$Aua*L@|LmsuXo'
        'w8za8@6jr-CLyz-8!fbw%i9PbWVncZZ1xcEmFDU73ZMe>&x-GO^z?cd$dE{VSQ9!9dlSoEMsaCow%xd8(Rw5$tMX96gyYb3^?GHRz$0=RkK(d=My%qohrvec'
        'uHg#mZtaI5vMah`y<E)xuyS}MZyI-gLEE8sXOIyXgYUOuvk4Uvo{-DzU_5wUM&h+^2wb%4*{xLaz-=_4U6Kk@SROKsc{38E#?JXKQV%l*9op2K{J874B6vqL'
        '*@lOrH<uCUhoB(9roUdgyyb0%YO3$!x6%j64NI<fX99e-aPPe2()_@JBz!Qx8b6qONFRvh^7}SxdC$z%55Sz4I<l<wv<V+5v|Ogz&naB3{n?Op@#5}D3~MrD'
        'SYSl7xY$dw*Lhb#N~GIPWVU-;>>11)(YrDT#dvV6u3QiGb29g$hAYbz;4v!2&yZ7!-_rC(GqMe;C!7jYdu4A7mz&!8D2|7H`ty|Q5jaEd7PUy(QQ4`7jLc<J'
        '9lH@v-R4nxoZL{=dIfYZt2cz(5glOgz(uF-_HXH3THa|P^X&zr7p;%Mlq3^3FBm<vmpIH!e#$5GGAAx0B6{$9z(iR&3ydAWqEnxB7u*#zGO1!8n=azP1v(0<'
        '!P3A=)1S(~ZI^AH;n>|cXkk05LwyF~$sDE&?Pw#L%8o?SJ%Vb@3ncufA!+Efzu@!W`b=_)Le7VFoE6Mf3$$HMmalvs#EaSM^b3?ap&d?Xc)#*L!Jo>&u)IL1'
        '18VoIw)O}WX~p0?JJxWK9X-f|z5>&v+F#Il8K6)tp=0N!7M<78U|EdU<*Pq@^(y(DOe*UYjy|&MFA2SY3#c9?J)(V9dZlUOG{#HSukDOw{f57?l?0cFuSfD3'
        'DJ&LiuY<r%KC4aNG(#xR-^pJ47PoTkc(k?Zu1RZ;b|{v)3<anV9B%R%$R2JN+k_as_AT89>^v|JNN)R9U%26tt%ck6`tT8brjr^y3P@&`kS@7iWt4wl{yb`b'
        '(Y~EfQO%r~&=<IJJ(>Z;yhgya8*z(I7n?W=p*GTsjEn}tV35qL)`#z;OvD50X4+`A+rNeJDm04NajGAEM)X{t(Ja8b+r1q)1y4&xEBj{tFj6ioKdn)-FZ69!'
        'tWA`2rtN&0S6z119g+8>Gk1vsS{+=}5<RAY*=63kSF3|d|Ci*=LK9+7!maOvR8xDK!IeHpb2!1?tt)VvZ_VVw2R<b6gZb6;e&`{8AeSp2v{>s0tXzAK>%1V6'
        '6YOOM1P7)#bszIN4OdJtfF~*r>U+HP*}cUqBj6T5`>lCmJ<InBgd;*~&3$g`<njiwvw8_=%<{r`?c0fWkLiH2kV<wEGO`H+spHxF;w}L>!5**+-2hccx<J_F'
        '7(|Q%un7@D^uV4;JCWnTX2#?(dB`91g_w!Iczl+1lM^X3(1wCd{$vJvHqzUfo+~>cSl4VQFTh~ppHTDc&fr>GcH&B-(|BvO*9QzC@N|-2ma3a_TMaH(N*QX?'
        '<j>$@Y^n;u&gR{;X3gMsJD2sPItFshL3@q&gxQULB-#~s2DhV_j=bJw><eRguFz3vm{RGA_Hcp&?sW<dAtyRK;X=B^HC}5*fx`?)iaUWjNOK4X(^XRs5A1bp'
        'A|q=0Nn_fJ%;=;63Ttp<pldv_9^f4tz-sdT{S<2tV;jywGdaJ~fy>y20vT0Wz<qqWG@f=BGDlL=A-}tjtQlOW3R<3cruUNE8C?59IkT;4LvT%$^LX98rTD~F'
        '4My6V%^(m=FQu_PeeA(w%bpB_&e3cm7|slCMp%%s`HdVq(d*sfxIG8Whq$*(SJVJ<L>(lw#zLrG>lXHFSoMkc&2?O1pe>LZhK+c0M>DWSZj+xNU88%g+s<p2'
        '(KgL_u_ifD2&1L63kn73|JT^N?aJ0A$9eD4S2ke$80W(?81SWT8*Q>75FlxRYzy{<-`)9T%~9RV88xdUL6pedd#_bB4>2+$zG!lDTiJs&5FJ#k6uG&bY&Y!z'
        '!GeC2B{#Qr9GG}6?3iZ{{4Av&i^;-~oFhj3k>9BS=NuI8>DWVVZk_AY$lB0>qN5q?#~EnaoBj4}=Ibd#KUs5VNGH)KSGSyfDT=el+HPudYp<x)Stw8`O=w4G'
        'Jr>(Af#~<4fNx8!2QaK~W@1`2bTngo|H;G`G{=YS?XVl3Ds4M(r0D-R+uK3`A6cZ~$u{lQdni-A#NJ~qSNWmd;Tr8da)HwiM7jI}iKKkbuht)e5A6rDT>oLe'
        'I(`_@&9BN%6_cFRtsB2hs&rb+OO@FSTF&#ULZvCbUdG-;^Jlg1&#ucRm@A<CmV5cy>~_bkrZ%^omnd5y=JBJCA1X7NTHI3CNzy;F$BO~SYjKO!8an~@rW|2Y'
        '?cjoVh;+UHn4eYYy+&jJqw;cEvRd2*%%tQf^GZQJI7=xSU(ak09!&w5!j;gs?#w78{=7|W-UfH|Bqe?9Iou+c^yZfEJ>DNXS@!y&G9yhYRKXiXfczQlA>IoM'
        'kG$hx>hGgH>eUG2*tfOy+Ln5$mmjjlnbUi;$4=Xa^{@^;6lQRrHC$J>8OvGP!UVF*Vfb5oZaLXwQa@j&;1q$fXR-$`gq;ws|El}Z5_s;8_*`-P{2uIeN@@Y<'
        'U?0wMWs9ivZ<9m$(Di7;i+*v8lKUNUum^d3I_lf*_4T1I19<s*vATA+&(B~FUpufO>T2!vEVbU}!VG_u;L0GJ+=~omOgoqo52q7M<}$FW!4oGnSaX)S44jMj'
        'YbVo%F57OgS=qJ1nZFGg%i#O<a6RGXEn^v&)$EFUO@gMH>lI{Ro_6QY6bFd!SO#^rv@zIANr^oiHXcV?ldHezSVpd_r%Q6~qg>xoh{ysB9AJvwX9r$L+s<;M'
        'fyw%;dCHup>;(Ke4C+)y@yshVICk;2rBfMj<8c>eIIprXV{?nx^|C=h4?Wf6T@9MsRQHS}bSIU8zuC^fiHBLunx>4Gl_M_RLY>JV>P`d^85_M}XM+pqY+n4a'
        '8Wr04kRhn-%6s{?R;_1LNj^N$#8mZ257#CvicKcCE!}%dqIhxvgT9e6Z$eOEf?Z(5w5DX<W3%ct(|c^_DnE2PoDl8<75I{Qk1)9_mGQ_Rc~_-9gje4tz0ZM%'
        '!&QE=$X!Fd$1Uq6^B%`@S4QJe(^b_=atS@~^RR*;&Clq4yh6B*paeG5#PdvMaEUg}ZX&$+>SW2@TZ~$!S7F4jcp$nmxc1j`LGoV5H<P5&Yn-|YKQXr0Dw!+J'
        'MI)I+KBIn$;ev$id|q^9cg0+xsGzwA*FNG~6YtgZM{f@)GN8({E2Z~hL*VsI4n+`3k5ki&Y)@TTG~XZQid~WJk=gfR%~O~`6D(VS+!$MQ8Nzk>%G7QmG?onE'
        'LLLN%Nf;s;Do+R(B+GO-cH2_wRVtDOUjc637$iF>TsxSx*Fcy8xh`Y4ui8y}WqJXaTH~6=t!@#;E>&Z-=4s5ZyPikr8XjF)GKNbbK;7`_T2pg9=!C_a3@Ve@'
        'IQzTQ^d!(zsEnO}JA~Nt+Ifg-b|JGH7_u>AWM7zK0F9LhCxlCOJ9#7>Izy3#8N}jDMzIh}5rBC@xSVjohBv$HbJ;S5o9*gDZ?h4z2ba=%?Q>y<hpk!Rc7ixr'
        '7G`+Frwo6;kD|n0BT@&XhDlgaOWfqO(hcPEEgpVo6?Ryf3<Y?9O)2*3i`fiE?w*G^V->f>+d~|&QI*)U2hDIZ2}AU7zBodJ)aQ#eUvpnd>@{kYS&iUMDY`ym'
        'y>j8nqY_oOXH2HrUOBWRTdz2DaKURf0TqjckJuyK(4h%>OW4-s84#u*AY#T_S&BUt8FtE9*c4~e<r%cRI@`^Dx9FvQmuI+NmP5>doFLU6^teJbCx?}$%QMCx'
        'KtjjQxMveic?L#l-^(LsyWHYt3Q9O?*fVseF7@7|ml(XQj~cY#v$qBVpv+7+;!BU@g989VW57kLx(=5++n)DKG|(-|vsb;ukI`^qVzHEG4^!XVB)k*3EjihH'
        'EL=V9xKCAG^@o;+lgoI510U1gXQtex_#ROtR}A+tzj{f&$Hc=)<vy9_>ioWKJ;1$(5#2TEdlq-9qU3aE&~`qtJB_%BxGZ~g7cq2Z3T&@h8N+2#2Nj2M*%gQO'
        'Z=AB9@&G2ZXeWEGaqTG#aE;F`qMHtM1%wZW|Jfl#PBqx;PJl`DtEXGN-|51&OVOL_xj18US35&#Q0qupV((MtaNF{W5~v*^TRqtu%=9t>qHutelRdbsjM50K'
        'j}PS;&epTfhtWnno1e)ZYS?}rD!2NWRgU)T_af;GQ-PDA&SY?yBaD(siEcUE<2?vb0r$j`?HSdBQ0%7`xq~|7bkELJ02m#+p4*huJ$pRzh^?47hMw**6y1!|'
        'zyo}k?onrlz097W?Pk_Gk&NZ@2D|_58{0aP0h5-4OSwll&#tf%s9to_+%P)t>E33DLKkkjEhW!%k71YHrHzPed?&sG88`$BJ!9im%X+4Jcy=7hLG4}Ab-4DQ'
        'CF9wghT5fVuYGRM;C{<gj@q+6g1XKGipMWT4G?9rJ7bb%V2yk4u&W0&0WzD@bi4T(+BrhdEKghBYVoOhhOfoBI6whcT(%v`p1*3)Yb{1HPj|*(n!kx5>{zIM'
        'e5>{!T~s8}1NWgiBYWlxFk~D;9Mj&g|1{wp`%HRF;Gaz{_Kt-vbnv)b<Te7PILau8k&9faGwitJ`hn%4M(p)%&tdze&@3g`z}}3#f+cM<7W;X1U7f+VJ@|^!'
        ')MaVx{d8LfqbR$>3jJpv$};>BXQv!SGx<a6mMCoZjgy@Mby)^|i5w=q*jU^2IPfp1Fq498ox24@3<J?F1J)**tLJ=WSRrG^V(@oY24>>4z1Xy9fk)LhJEUo6'
        't8okPo@NIkiQ7w3ZmpAtt4F>M#_oWl5UGRvd(Uc3Un{!m_hN@j-aP_=FQeWgNA4QwJ;Fy0cI7FqdS-f0iHADBTjkD7?`gq$S@#}CbLp#=Q<WsgsK?T0dpi@L'
        'd)bW!ZqF@}i@|G=0&fs?v~Mm0vYJ^klsQZIiWlcwkyJfEn5+yItq5()P)23r0_Uzm8*kF6XO{pZhm9jT?sl&W7YO;}utYV7EX!C#E&3P`@z#|6w*)0H{0+t^'
        '_H*fKG!zbTtVTn&Bq+Pf%#<%<BG!Fb`t;h^1!GVy_;9QA>5W%R!Y*LSK&4HuFJC9p!XBev$E8=@CYhlP#$wiE(!(&cxp3`1i?sY>(&IefBd<ZmRh#tes>wJ!'
        '@yEn9Xg<Ujduh>%&Q>*T>Czi`GJT(&ZgH&R(u4TcIBD5~u@C9eGZjxoF;xAsr*`QP4Z+c2UuL=`JB~|_3VSNe!2JyE(z7SfF0AV}6a6B!-I@*?<Y5#m{*Fn{'
        '=eDLWC`OJ#<;Z8}>e_Ga?a0!j*B**8cz5Ae=eQfI;7)Qed+Of)NV{PM%jqjEoP!DsjPU87VG~K)y}a8#WeL>d2Wd?4SBg#B{XIYPXe4#OvM0kQ7yXsnV$!5~'
        'GCUuJS7kBQS}J#o!Giv50BckCWDt1cM&&RNPg+;*cH=1S<nbw{>2h()mW0s==9)OQIJsLg5@c>j1H^d93EtXcH#uR2(?rZsoW=M*zVgSG(OXJw@b;5?ZZ)gL'
        'tzFOz#7sJO;K(w1%Rn7$Q1=Pbl+jyekCU)D{O&bW_I81bPJk9o$n+{Fc@Sq<pAS4SNf%{g2ZOkU_lBN2+1u&yY(5xjESn79+K<Z-2b?BLB^ACk5s!<B$4832'
        'd}nt{*-NSbR1t+r<^eE(aqn?~8fSD@S!;FpKuz<-kX15|>({Ofc%{5I<?0p}C3mIiZte-$l<`=zdhKqX+PUfvr4H91?~w(34f37<awm`RL>#%ow~wLKD~tP>'
        'cDV8xj~=;ekoUY^O+QTJ@(-d;6_Q*^&u)-O8T|zL7D=O*Ne^4Y;@LMKtjc0E4h7SZ2ZJ&EQkz>>){L~KTQjOGM#CUYZQ!73FssF_Ndi`QJWEVu44KIwqKbYq'
        '%}CB?N{`-u1$So2PoB{2(!v=Fa!gM0GFTu#p_t~=`CI5C$v62-cdFdn62Tl8B{x6Okb}JB_}cAxq1*8BjZYp#9I!#OxGFvP<OK}HPASuV_7PhN4nTQ(jKXwN'
        'itQ9<bBnFcZnx}YtyLsI*^9c^re^NTCIh$?2nE&OndXfq2YHmRy3GLIcPu}>6!l>GOY<HvnGXbI6VxP0Y2dTJNdxsJ6p@z&F~{V~N#KI!t>6tEfTl-zn1y*V'
        'LNAO4*kjbQi_lK>1W9)!(7yr7m4tKhxy260;4{f%ZB^{SWq%F6F{$_J=iRNHBJIn8l+7wr_GNfSW}^qJMHKES%wSfHqunlvs+YISyqRS%rW;xIWl)3B{7cNy'
        'OY$zvz&Ki6N<>}x?!g^v5O^QN@MS84;5gU_%1R<X>@X!s%P$|p-72t7VMbbRChpC%rXLD33Nr<g^E*qcUZJ2BR-xT&oQkF{%&^aYlA2BSA$>^TZgdaIACvNj'
        '1g;}HJC@JZBkJiNrg`Lh0O^>fDY`Mk4pkssC?~0@=xHAP*w9N#M8f~QFN5R){k^?KXwrMK*S#8L;9s5}3NyeL5EgK^RFQ){N(%9qP#6-a`tQCB><b8=>?sgA'
        '*=voOP%=CADW;|;dlmS0!V{TdMcunGqw~xI|1fua_m)E>qmPHlD+7no)nw0v4D7F5I4vyMgIkAZW?7E6bSsX#8Z#WlLavI{O_7T4Wn^$)P`cHUoXzc1+3Gdg'
        'd+O+_KQucW+{zOV_zGn_1LUq$#uJ3(0QR23t5+=JG4gOpzGt^w`eDJEf0)sgAJm;{Cb=YEqvd5UtX=6g&A;4wc7;=4YsZMhc2(yxXp6<U;<Th%m0J(SJsui+'
        '=Cc)$%oTf@*-01MFR|^~BvEfvZ#D;GwqqIQ!6+|^n265e5X!m?m+Gq8&@~#TH=LT${mGVNWm!FeR^Tv{9s&=Lo7)24#51CGMGnvrd?e$rLeq2efw$5*#bHQY'
        'cl6;ql`)fdrV=sSL#Hy3GWJ#-6G~Lo0A)W^J3$)Gk=)xt%&h>wK)P-z_i#`Ey8^N}G;XEQjarZs5NC#5+fs1b*b*<)%Lm-baBw`OS#5sgt&q+o>l;fhj-obY'
        'RaqVE$s<%}GVJ3`+-!V2b4jVkp(jHj<ZAzv$w)75TQ?E4^M_0Z>=9t1_ET4#zisVfCc_QTi<IvKoT#*(-SVi?1yVcSY{#d^Lw-6~WJVX>G3rsI1<!>re;?AQ'
        'N23f5Tb$eBMS6^S1q{QSROOcF6}Tj0^Dq|FF*+2KQE!kh#pch8eaKV><77UYftw<{wGM8D_3wf~gCBKjqn=4*k_D5@d@vIou}7Qi@@C*dYE@hHOk$wWnCZ_C'
        '?PyMwV8h1xHj2*!v|(aTQ^WFoq{gi{7mErHdwrD;R=x7t_E3$Q<6Q2n$5B^_oP&K4I+uY%v6$?n3uk9tg9~(Uad{8^uO;VuY^%vIP+hdEp6_iC*4&L51bvlG'
        'J$rlr-^2VC9X7|PxAE~{iDfRiwNa0C5&tJ`Qp{Bw^_mZK?bNd7Ev9?DF0su(NuWh439;w)SC%8VuIr4x^=rNtQk6xiJ-d<_k})q^Ee_VNXhsJ#L4eG@syLjg'
        'SC7{Me~27*r>tb_J+-YKeDYI8SN);b;Y2f@K){#Qd!os?*82h>sq1@m^-5-ZNj;?RPPzPj*IK?0>FN)nPIZ!8N^kLW@#3>G;-m2$%i!{EzC>(Gr!v^hQaL@{'
        '*;yo84-_q*Du=W+y0Yn|=~UB#5A)U{-cS0)CrUhJ?Fq7$jAg9iH5k}*@v6yK1~_>pFFYD|Z910$K$X`9s{#pJ;kn1d4E4!<*JUmP;?TyVfiH4poy*{j%N4a)'
        'Z7vziU|eC>0aFxOl;m_T4}!JblsP3P3Y|=e0+{xUaec+Z)d^-SWH4S{KA$3U8NlV301R@@(X3Y9&&J`TKM?-2=wt>!T{bO1MZ-+zBr`l3%Sd<G-?WEJX0YhB'
        'yOIjp9bFtJnbEyTzyZB>LLWMskyyC%eV7o7YsVAKu#43WxfA|qO#Z#28Q@eH0YKzvx(zo0nq?Kp=t8&Qw*GOQ%fuYBF!-1vQ@Gf%xnMZC&*1(nCqRokqB3Ef'
        'rK)9at%PQ>ukA}yyIi|)mqTdijGs*{bL~t-4%Hp)d8l135Z1}WIn%f|#V*%G#vn>Tx~^8W%3bi~Fcc>6$8weH1kYJmd$w5fkWNh&jv!9o`4*i$%s1*C8jCGP'
        'G(~Q5c{OwbgJ|I@7rAap1We)p$|02=)?6oIAq|RVC<8~J6%JQLL=s(#Ts}GAg!Wjt4eZY%chDlkBN!u0crqNN_u>-rvdy=_=xdLQNequWpuZINujxo!`+^oJ'
        'oql6{9-Y@KvrI_LcwV>Ed0wo<H_?cjRk_E7A8ayt3`llusy!|zGvD54K>AhgaT~iq7^*qnoYWUq4|R97Zsz;Q?i!0ww@Le_DbHS#6nbo@S!9@E+_!-JDav5k'
        '!KR05!>lOE_I-9<ru4#dPS}#Qf|Gy>JDToU3(2AkrWu<CP=d;-DaYPZ)9NwoJ=Am6AKDzQMeZXL_yjVZP;!T=`~)C5e!a)&YWgAXkbkhul^>R^^@rhH`!4HL'
        '9m!ebZdM{bXiF<rD_@?y%1PRu!Uee!kM@^m&vXUe3?C7;Tm8rDb7jJV@fVGKTL+~pB9bW4;n`VB1l^vQ9<w%j*1SJ`Yq%a6UAha(BKEtaX|K3f3>+pMf>oOK'
        '5{8IUJQ#Zm&-TM5-d+|=+%kse&tz|7yWW0()1xFOd)poUWo6)3L;Lm;aXyS3oPt02_HYl|2WVF%^)(u}Le_V)(ik-c@lGVeZAKiXryq8uZ?6>a8XcPzD@{4u'
        'v**1}{TDCbaCe{C9z{*OgS=F;3_06d-Y09%8i@3*>XwY{H5v{gOGO*^I4vS5*k|OSjeE=pXxreC(seVMsaqfh_;2h2Ytp$_oFfC3HPMMHrQZ0Q$#@YhSsv_I'
        '^^#BYwY$l}1R-e$waG<5Ocp_oR9XtJ*Iva_)5Kto!ses~CN&#{)6<AmCuai&5C@1Hq~k4OxRp1z{ckYW{l+Dq$1~PDam+&b%-U*|3)h@j9pLi#9NFiWo*ug+'
        'X%^d=4q(q7M5gG9lP_Y5?Bp`+4{-b-{g|U=?5uL}Z9CMR$F$_@b;m;F;%3pU7P<8g?-#|Y%-(ZqzTTquYtr=5Z?M}F%NRbk#z~K<MlW&^G;Eq!A4XpF;p-K;'
        '=jc%wfD=><*RgJmpcH4pl$!+Xk?DjWZ-3uPdq}_@;W2xi62r+i6JUAs{`TUf%Q-FlUZtM+Y$IR{&Zow6&DrHreZ$Jr)Lf7Lv;)|4dM{*b$Rb_4_jn3##(xwE'
        'N$`rxFsfbheWrBqdNfocA!cz=Ct1qgWRbSV=;OHITIJ4)ao4^}h_cb;a;<V<vJ}1w4s|zv%SBVhEJHm!PX5>recEvCeZj*sQNN(ME02Av*DCk1o~wQ@c{t|1'
        '2Q=`t$bIC=U6SvaM3R1pujcOwi1LGVuKuuUZQrMK{ReTU>Par^9y<mHA&`HIC6<@s!=1=H#eN&RC1nV=y=)w$2-==mDn8<4oQ~-2E|F4uVj77x{bcNXU-Xuf'
        'u9(goMz~kmh1-GsRDN3MBvFsQ1)u#h3-^FYu+^6oeAP<>VC<nWHBFf=FT0W^HnufB2tJ(86=zdtZ6gJrWB74T@N$@%rtJ91?PZRu>zoEfh5q0ieQUXA_mLgG'
        '>?PMmnVO}{{S38fx@|Yhlty-DF_h#KTg#8wvyZj=EM{yS(y(_bzf9ut?(>7xTiJE6J@RotOQnY`&|Z}|zA&;#r8h{e5{2Q7p(7f+D7lS5HmCGK=~Z`MPk6QV'
        '8B3)%Ki8oFqO->!)UX~!#5EBr4jN!h5eGu$82fpV@Se0sZjx(UQtBOMG$Fd$)f%^uF`n!ccy_2QuD#5gkN-EL;x0QgOd7MSL@)+{c1@ia0`YPr&l(dCr!oUQ'
        '#YTGVvQ_++_Z}ezpqcj9tu6<9w9}CO#7A1P+~MLa_8^m83vm*Z-xv^(BmkS!jEjM@!^P!<0HK>B_F%nnD`X*Z!H`m7N;JPct8nbNL3|u0ces#GrkB+8m=rrJ'
        '+(u&oz9U9YRaa)%7w!8hrb)3z<-Nn5J}I)-CthP|*h@sNObcZ%HrG*HUnV!dL3VWgzhNtM*8n#ucOTSyhl?e3bEB-=)%C8-AU{rB8)L4bcet4~g`I94Mz`b+'
        'w?L2NmoHJFoCaL2>ewN$;G?HACPc2qm)*`@=|?CozGp5~XP*)d^KPQpcj#)8hxZu<7!}!^G9^y0F;y5;C)w4Rwp!Zy0HaZaMfdQKqdc}tb|`D!eUc?x<*88h'
        '*z=xhx$5^ehihf~NC3W8w$JRi^aF4t{}5U&-_s8D2XkEeVX@kOn8%GD6r5@zIa}MtCZyU)fog{6>%QE1Xdh0^&dX~Wn@n38#bMR%_vjuwkqofx4Wl%J>Z!N3'
        'uJ3WfF91|qZf&9cWPJXn4{Oqy45G01GeIKhMaFO8Z1`3Smdm&S0LNKNf@e>_M02#EolHh;FLWpVj~mG4yx#Kg3?6aE8i6pU;+>&5RP;%nEXz<v%h;*BvBW;c'
        'EM0nb8+n?DS?JAPck0J0%XsjJZd;R~3~V93sI#X{8B2yT?6b93F^>~_EQOWcc*A48Jln1?@28YbJzA{bfWeF}O|NYy%mLD*c9+MltFyLc@=CsyO55A-zK?I6'
        '0>Dm@@0wF?ZDA)bw}bI#HBfJTH0s%jgT7tfHGF!a@78|2;tiw8_Y-Ps>uo8;m-Ic(CC=K5?HNHp#&G=()Z6wl*mSShvCUqfd8)N7xf@LWdvc1Edt3JbFsmo<'
        'o|f3#R+gY`d4q43)wh0b98is^J881|c4KX1kwqPSRuSC6R+7dJdl4?xh-U9U9`Sa^GK_8Eg>&|{)ukjJ?H&6Y&)(LHQa8U=>Jejf0=R@mv2%1hR`H)Y-M6dr'
        'Pfe1RLv3v#eX|Jhe&sN~e>dNve*Adk4qO?(9e6_Uxw=C_ZEXjfQW{1U$@?msZ)uoenZO%ac=Nb&xd(yv&G7g+!COps-KU@2%}Xw9!5Dgz;`Yuz*?P;Z-0chs'
        'h9xdh52|x`9e1Z`Bla-AXLpU{D2~}1B<GTK^eI7##Uz-Q#H;YTye=32!%gLGoA)G5$jLNlhP(Q7V>CS9%&Rv8|Dl|D#d}q-%WM;8TZue&48>WR%t^N-=%J_z'
        'ZvsFpH`m?8OfEizZ7-<*8ggNaqQd={962wc$xqFym&$u8<f`9094?Xf4F63(5aaT9>PYz^u3CRcH?$v|as7vd>i9l_n?J}oRX}nGE8BO;1o+XU(wIkF$L?yt'
        'sXcbIzm0htp0XPapp9r_-oT^9AqE`0mUvJh0jF$gfx>0^1}1xchT=;~wzV&BcCI?s>FWb7IUxnGf+83-E_q`_#QzH0YiLs*qRuXEuMBHCb4&EdZnBOMu(hR4'
        'd5b}e5AIfc85~z0@gy!y3Oh7B&nvXpcQ-q9jhjroTzPIqq$dlY*_hImw|I$Gx0cKZihJ{t5#y#tL7m>Jwyss6ouw!z-h^sy|JHHkfh@rof!if=-Y$8EHHB%U'
        'o%ly=zZ)mpJnZQTav$>Y?o!{u(6&ESTrFyOw?EGBzzTChtXNcUR`|oC<(0(Txwd%GT+<Jqmr=mC*r!dks!ennHL@vvL^XR#S$PoJ>!1<Fi0v;Y`{Se>6K}VQ'
        'q;bOXE%_G1q+~3#c^9%S($03G@PZPxsimgfG3cB=!t-(;(>}ab+LJnGN*TI^&p&W)H<p_p2zrDOP%6Ymi$>_#^9N_y<{VIFmAhIp*H{Pa&z7}y=$6)J5H_6g'
        'ZuyCWkOZvDz@7TLth><c1mtBZyeeX@^z3RYPZ)M`)qij~#N!FQ;UO~*sWNp7l!9M~=y|v%-Z;JL&Kw+_HHHY@I6Z16LAlu<jDUnUPjBI5BLR)8X~@*=lPTeB'
        'YTGME&4ge_{dzXFRBzGlNRjuBownmp+#F{}PfN6zo*c%1ttV4*ui&_25DjjA%8{Nc6qrJkhVQDh9^C^Z#)#+KD94v+%pR@04D1^1l)TFtG?IH8+JjfzsCiy_'
        '5o0EVz#8+>XHDyGZ93koTPoF>mf1t28{09LvEA*GAztRq9mUKis@(a#S@k4tpW3+U_Zo*w>^-7?FR}N;k2|$!Pu!6+(R+%iUSjVt;&6$*CuiJ&CqL~{Px|(0'
        'E_bbMpLAVQ9VD07BNk-Z%7i2h(tB#e3iDQMT+RCjJ|I?@UK0MX_rF}!Hr(g-zE})n+Rbg$-gYBGJD}Nb2kAFs#m*MkfGXR$p)<F5mZ|-0-sW57JP*JHQx_<X'
        '@kTkBTRd<)V{rDzU;SPCS#U1fZ?--R^FZ9$w?|(sNmV(_<NHsz<`-}|ox!k2Fr7+_Jw}(lypGx<mCjjkmgoU&Cy-1JB7;2p0EQmsnW|*pX!o|s)ZOJUj|3zG'
        '3q}Bu+&quL2bfa_msfl3GIi@qbzoN*vULIjelA%`Kfz0-halMug0NEQNnU@b#+YPSY0n~WCqc<3XX%HqUxh;UsdlxCV=Z4|;d|O@S4*Z8(>ZjMoMq(J^d`YS'
        'G?)onxvV9JM#b6c)DK9hm#`S(VdK%0WDy!DA6m}nK!_ug69%>W5Ih(hmZl@Oj7;#n5J`^k=Ogu=Ai8H=+kq5;uCQyjf2cy^HJts$Pi%C{b!~?*2ykz)C2CUY'
        '`D2nR#pGU<13mlIxeZ@Eilb$@ttF@Jq%wPV#p?L8uKllRnJkqaJ1YAw?Ep**Vv|x2n#tx>)9ngNU1~kt@7dcXU^Qv2$Gez9hF8jGO09=SsSFQ#<sy-KEc|>-'
        '*=cU9waR_%#E;9aBs))C?rZITV$Vc&*@W{XJDDbAf?hb6V@UX7`jUy_)$cVLMec8F^>pe6`i9Dv)fh01cq1;h^s{JkGP0e^eE|EDfEBxpvu8udK-Ju&-oudu'
        'W2IBoQgk~8vn%YHY$<7vkx)HaMceG&{2SveNAP9X38aXr58qwQ_IMsavL+%v<GB1X=GmRTFk>$cw6_`I`d+Piig2Gwx!Mm!4yP^S2?u=ba33*pm*jh-jvUC|'
        'Q)2a^>^&wO4o~^X8+Q%(9`~%*PWN$8cX{=m^_{9AIdKf;N{*Zd=vbz1$N)5y2^;vqPd8*Vp9MIJHa?CIXN5rdz{Y96P8^CJ(YM^UTwi;xrVBDi5pedQ%}DoS'
        '^w$qeya#@q?#Eym3Mc`h<IwH51Epq%w84EostjXvO403oH)_8_Z%_R#@Lni&DZ|H=q?HK-fF&-?P*wM1@HPa(?w~0RTESd{;{_K+oVuN7F&&y@99y0-Q~xf='
        'U_P{YqEFV(x*)?p6s)YR$F0x1Amg>aO39PkI*ei01mzbL_N=%AIH(msi_6ypg$J9|efi@C*WMdQN)z|=rEeL=DBeTH<Snf&Wgnd_n5ZBhRN0X6f>v#BFwb3L'
        '^(q5e0AV@DIl}?1*aH{*PsTmDic)=ub@yjen7m~}1{LY1VjYGpceoB$=%)9uS@uXaxo!Yz0~f-b_xD~>^*II;D<HKXONMXZrs6Pbo#)|){@a1afzBK145ys$'
        '5i)43zi3X4*@xqSEI!`C@R_15<;?ed_(yRI_qO!tvFWu(DXZz)M|8!#=X<zY>?<d-HFP5yBpZ0U!~UV@fH_eNvh<Uc8{CMk^SAcEq<z9O9dS8*^0&0XWfnzt'
        'QRF$~I+u<YL}9giH`W!OC<aBc=nPm)(d1PQyAYvj*I&bA7ZHBvaB06W4(Z76D&rJIGPWxo)*2#v>zgBQ8H6XkZ~F5zy%bKKc13hzyh8Bd+xN<2hCO%9bA?@4'
        'c@~E6ESFUBmXkSFN!mZjTMZ%iJZwdN7mmt~{Eu4SAIt(F+VM5TS=rf#6*{gVzZTNc!m!64hF{yR9y0Ap?RnQZj|tB>MHoQ69^`yOWYsA=iaE)84lfJ1d4}P2'
        '+bPujy<WAY@0DEbhhm3Tz5{_<edfot_MJP@`uDtQ8($L+ZGJb)we@}5+V&4ay7YslQ-vh`xFCUz(Tq389BPyM2l=gO!nlE1j*gLj;eqThnO{MKII{1T2NIYm'
        '!84lomZ(AV+HgNfL$KIYBrsT&v2C-59r=J6lvh9H!lb<5axpaxBb0u55Wqiz!@!AjD~w1l4w1b?39bT=y>)?Q;m=rVv<I%iIYos7+6*_ftGw!ksQxdt#5?{j'
        '@|ZZoA?9#ZVQ&a_GRLab20L1xUKhbmCQt7j?<S=QHEkjC>@5g~kZ{8A!{A-y)jx2G*fSW8b-87PuQ1Vq&Q3{bk3BmxT@DVDMU~%&w2N#&>z{iv#)b4kM8x>&'
        '0sC^La2T5~Beq)M+5rba>?oc%`+IkwaqAU~mi7RbAq<!&6lDOW_%PT507)#u4zw_uRoa$VFfMCGv$0j^dZsX4hc(@@7r!fs$IrS*C)$M_``AtgAepvIMA6>V'
        'AJVpDV@L!NbSfWm7@6V$c8io;Or68vy~nJ8l9yZL<K&sKchKxM$<j)R=K~pTT4vj^apOF<F`q7b^n)ncI&O;*esRW|wA$$wv_--To4&I!^a>YlrM)1$&3a0f'
        '9s{t==o20{fnurgCY5cJTX8@RMyE5_D<l*fqtOaFMg}pws5LtiDaF6$A3*qQ7dM4|Q!2dIQzm2a3a5~x?;z(Aeq(u1hgje`^T7WKJG`+MQrP4MjGS9;6mO#w'
        'V?F*%WprPCgS{k4ud)+`wuKiLZ>msv{SR#2c+J;qY%XM8hiL*g!t<Fc#wkv4+)f4dy1-?d(^6ACbioTPLjdHqF}{W(4sp${Luy=$)P9y8EW)5}vSU#?&;B0p'
        'H3WfpqAwxyD48U4#HG_2feD#sAG19pH#xQJH-(US-V$I>Yqy4!IA=@WOI2I`Ud`3MS30!%9Rl3icX(Xu-=QOIe9x)2`91Q`)_2cb+dr&Y(+`um{9V+kK9YV>'
        'zXuyrK3QD3NqP35Argj}i@Ekz6Fu1Uu=MEhBs|s>Ob<p5?-fGl<JN+4nR@f8STB4qSf^s?{lQGjDei7tT8gE|BcECh-mQH_OU`Sg$FY=SQ1wGmeD{un2V#WT'
        'u!FImmTIqaapSMR!dc}a7xWK%a5#e;^ptJy4-_y53qrp3_o+p$lM(F4-~>mBg{sQ1$1L4Z_H>-MpQjk=r9YtY(S)=4!d4Q16}Tn9K@oJs{8Tj>e~(>txcWNP'
        'h;=B*m%RI<+w0C9Gg9)^kCLyuxoQ>XpQIsYdKfeZaq&A~^o&F7I94ffpnF_Zqp@zw40d5Brr3CThI(X_Aq}(BElTlWTElYApXg1_^cct5or-9WRIk(Fz}X-V'
        'IBc<)>U6~<`mH!W-`kMRNY9iAPFzNeBRt{Xo;^FJkhZ5`GjBQ48=!?Z&|m24Tgts;r+kihnL|_26TPwBePgfF(qu83_qh{a?cN+WmXvz{lQBA>LU(vm9J$v?'
        '6Vl3M-$mSVzbAUUYJF*1dealV4kZu32KbOT^?RFEi!bZA95gq%FvfF(A<tPo&hsnWM<FJiiX7)LP~E(cv75=vttot$o`bNY>B}O;9-R}@s}M}1PA&I%g0qGq'
        'wK7tXa*rw9CbqetgDfrguz_RqVC4~H+L3#p*SEL1j1nhgNA6KJ$U}$(@a`Yv9)NY8_Vz~Tvq`zfREzBy5&p8&RImB7YH*XY1&C?hqp5+fu=0baIF^)qodO6v'
        'IRz?g6>_h$2xp|%v!9x)lzR+jDM}om8?##C4*PrTLWNsKL3Jup@9h_sZ}@gORjK!Yp|aiQ*u11|&wgg#j!=I>9Z;5n@2O|?2)?I+uJ*ms;RwDb67XB_JrLxM'
        ';Cq6O9KrXLUp<2FDFAT<-=l9X{jg@uKaA+g58_VMk@R*UyQ?4JX-68e8|@Ff9kG)(1X8;(VJ=%Q2F}%d1hPMk_aNajA6XDxq~3EDZ=vV~nxnAoLDZ*q7Qir}'
        ';P6HqZ$>r!Rb<xbdRK%MJI2=K#uPk&aknxqI8X-UH1P#2HQOWbzdaA-Ca7EQ?CT@86JFxt$0oRL;FA*~?{1Q_(-qhXk->F3ue}s8SMY3;IK4lBy|uY1Pp>JG'
        'C@!^Uilca+rhUfrk}0)kPsHiLVg6)NAzUYd_zq#QyPQ+6aN7eqx#9?$+2PZ|x>p(JGl<8!7h5M!rxa+~%sG+S(pDJ_2K}9mHPX!ro?QO$k+l6N)S`r4(tBw@'
        'unkF1(5~L)o}JeL1#o~iN!hb7?y;x0kBT%;=2R{)D-Gj^yDGiZRLDJ_trSOYu#%1*xNBkXqNxGBfZn@gM58#B&u7V;qh&;cw$8?;4jP5p;QF|u;Kt>wvtz+s'
        'J39^^pF$+=ilt|7EjA2HEcvOI%4hH`*~5*-PX-80<uk}$Oz03~ly{s9yjgm_Bx11FvX*-w15m?w#b{xyI-&9TsyQe<2u__a4O*^eY1%7Day#JpI79Vh*o)1Z'
        'YbxJ@sae&E=D#`JV1rcUC_0|eeUg^hjNJarI6iKF?NK^WBX<7Cy+$&C18nK_R#<p_$T))SgQGCEMV>-=%Md&6(X<U1a%;Jlcw69D>>P8qkb8FV(3xKOEB1=b'
        'd}q2xfR@Q!?~IU#kbBj~1Vm1&3$-fc9tIh{FK_zGMNan`FU;X10?pF%jc9^A$K2w^-aO+yD9iRv;1OJ7nC{3ujJ0im0i~{8sy)x_lGt)n=#t|-czd+-6wb`E'
        'O10N`H4k42Q^YOQ-gDLJQF~AAT<wQaha>l%V8BQ2J@Mm?+<QWiwDmR1+V&3#i1dSDE`MFNmLG<6^}DQ7eI%FGvp1Is5Z08GZp9(xwPb|dZ%0$go@W&`xG)|D'
        '(TqA+o^CPQqb9=-?zA|RT$I)W>y6aI7+@#NSd%l-$)uY?v&V?X+f+!SfT(R=@oZ1o6~CMDQqa(2s0+aAfvb6_Rc<CA%So6kJZ}BRv71giqrxgpvFz;{?N#p?'
        'r-zVS&=eUBM)LO9GgZZ~{nqw2FCQ{cKR~tFxk74_3q){uQyAffyVAo_PpuD85FErw;Z|tUg-vU(273h5sY4q5V@QMUTdqR8wA0c`57RcL7Yr3~fN+Ssv`%1Q'
        'vcD{MrS$Ak3Nw!9dycgsCo7891dK*8U6<hG&U2|j&!8TBD5>YWl*MpiAP1GyV{mOpI)3FoRYs$^Ba@9>fvOUg_4^DL8qY4TrpT#Ftp}c*GpPO6?Zzj`$7W|*'
        '2J?*F(vfC-lyq@4L3c-MoZFozw=c@=5}-M5>IPgmc)pzmq^8B5-C#tJS+3q1a*o);isrP{+)8{79kIv6l9y+zlve3YE?^B@bbc^eLyA2%M7;M3o~xmedQY8R'
        'NA0CFy{52YeeH6QOHRK~Q`$&r>P;?0z2&uCWkzetQG0gmu^VA~-$;z5o`gpC)qZ0`Hg8k8Q@}`hEdw4L?L&c+8JYC$kNQP6X$!g6d9k5$IVAN6JuT;A-gF-_'
        'aI<q`R*b!2Uj?@>U?x1bLhTK1o9Z9Uu-iT9;hr7zJjcO%KX&q-;T|T8#T*+E(G-29yActhBlNe_rX21;MhE`Ob~K9fde)3|Z4zMxqLr!~?%{7hrJ3}ZH)!<v'
        'n4#Q~pXAd~YL90V5E$%JJH?8gGuyMrBn2Qas_o7YkzD(6h6mv>-R}6HY!`qQf^&AWFhQy&#NK1gYHQ!ix!Mn<4sCqr0Jr%aDc9ClC`sEtBw5q<;6wiInkzpn'
        'Tk8+=x%PvuQ;j73gkG>$WxgGNtBRcbM~1|T>D*3wc8nNO?tyvVu2)(FFkF*8{taf|I37wIU8Spc2DxW?F!S{^rS&Rp+&D9nn{nkHcV;h^ay(0kM&)a=XYUkp'
        '{TxkaoNZr9kF;(faWM$5H#ykr6$6#sNOsg6aT0kUIQ?Yboq$E}gWBTS>m5&d=9xF5+h|-2tdiWsfY{1uOWU3o2yD)<6YA|!YR|4#yWG4Fo<)>)?tSjbK+O*{'
        'dr!B(<J-B%b>OG69c#=_cwo`V$lMNJkBsD!Z*G_~dHCchoqH^UosozMamz?9`5Gb>?jlmgy^0SMtzl9-Mxp1~AZF*@(N-3HQ)gj7^)1ZS%JFbZ<DNaW#_+oN'
        '7V%_n;~uF*o|tY))oKsgpqDsQJI}`H-+|lM@5HXaPMJA8bN}w!WB3R6qN7lC2X67gxz-#%-Q^~C5|c_ErH|qFqxRAZ7i7{O<j>Z=z2Xge9It4Kmz&&I(Ob^j'
        'LCYU}d(3X^-~}h=Ru-EMtB;4NXA0|$?|l&9b{h?bzS|y)dC6ri7IPx7D|z>~lzSONbF~*+@*hjeJxl@>t1Szbte3eErx56cxBmz4-ge#$kK)O=L&`loRczU)'
        's!O>`xz{0=V|gm>29$CS`0n(2X+}X>?%CVI1R4$&lUJo`y_Z=kLvjEZwWQvg_8C*vlz9Gylfd8g9w!O%E3A8_)O%d*CX4LT-n0^Fz30OO$K2a@nx)=@;*#lE'
        '$+uqPBllPt^B4yAo!SSv#{d<r;%Rm%_fWaCPZNviTJ24Sp2Sia!j~=8p2-hX5q#_@R?Z@KW3#dk#ZE5vZ26$}67<AWQ8W?z^p<-MJ*#K5_tekTeyDUfa_@-_'
        'eB|B(VD2sVo}eV@dx$lEPe7FKzPb9trnP;a(Dfg5ohl<aTU@R)j}X$AEp2;yB)8c?L$Wu#$Y?ONKwQ&ZGud{j3S7#HK+;VXtDFnf8kaBFewP8W?^Zc;t#Lb}'
        'Ml$yFIdv7qg-c~W(2MKI{8cV;3m}-4U(VEs_PX@m1}|Wj)BuJY?vl&3m+dBLFTPcUilJtEH2Nlv-7Hp{!ms>MU|ZVdILHvjz}_YIas^k()ZUL^GN%EG(<`tU'
        'xYVxY-ux){s78efM%{Zvn!Ll(h<2amE0i+v#K|MRZ>IHXwr76_@|Uc1x%+)jHVh0OwRY?$`d#bcz@?q1(TbLb9_``#8$^EX+sR!`_7(#SQ;V(L=49*L-C~Cm'
        't~WbqS0VL$chP-zHF?r4IoM-Ske!~j?}3MRBU&Y4PQQElFxcD6g&>W*Glr_pU~hU?RilD)qz~*BCrD?`tF&zirHA7hCU)h8m7+axoVjR%7)<Tgh|Sk|p6kWi'
        '6z$xMTpn_X+b}EI)oN$!)w&$(O~B1Sa<FCZCHv5DkpYq>%^r=xXROEWvC{s)*Oj-X?D<lFN5{N1ai1-&NedoBIE!vHsnQPj(i5AE+^WprHZYvc4sWb~h=EF-'
        'ha|_cU{WqlmXFNC(MJro4zNp0%De)_5!xYJTG@fy{-6tqRc9I|Gop?;^CsH7CX65o#=7+Ec|igW0ekAtsbwC^{q6H<RJBxjh(vtg;8*la55DPgzc>-MCN*A#'
        'V8D=pLWi(EI~p%Lz;uD2AMq)EL>_HAi&;0-1FK1q2PU?W9%Lx7hg{(T3#JK;4NVM*9+`()2V4Un>DI1s$-L_CNV@V^dP<oG4}sv{<n&#qlzE_8DU7qzI~5$#'
        'uxAH4R19~ZU0@$%-b2Oe+2B64a<v}{9?k~$0TO)tdXHSW^aF?_{}5v>KcpY(SHE2QzGm$|%;v^-NvFz5u9+S%I&3rvG*dLEU-68^lB?od^t(jb_2>hvE{5jK'
        'd44vy#PFb#*uAoEh?C=i<WfN~W*0_xnMcC1Of1@1a$;_Ew2Kq9D8DRZre;!=8I0_(X`!8AIMk*#xU?PB;sxUvJ(?WrF|8!aZ+ddyROh-_opvMA0ml8bhhi%K'
        'VY&z#E-i(C{l!?15~d8|0k-`B=qYvH=gthoLGvzj+S#%q?M+^yToXPNS}L7UfKYTI&Mg|(>uKZ~937Aubt<I?6bp6+#|B^tTa{)w^1ZNTED&H+JfmW>C(A(i'
        'qDZDPUmF*S-CJeJRx}>mj4!GOjG96!53aP<Fo1$^mhlXtfY{@@qg`b@1NSrJ(~bY2HCdZM_ze5t%POtgZ`nIG6Gh|2E|R?&RIgMl$sICj(U?8YiD0N|F}iXv'
        'dy85*(hiuMdy$wulQBGX=%ZK>k#MGZj^(n`>hg*j8PD*ldV5K7d*6m=S9QjuAiCpkq6M|ega%I-tP%`>YMFAVmwiNJw;3~zzGXrKg8{`Oz=2|b=-quwcQ_gr'
        'nYETI(Ab<)I0$lG)FGiO+s&8W^f+$%bRPaSxgWBkre<S2cpdwjodE$#Zl)?4yFwN3Km0GD_84d;CZ6`jW<b`YWe<-G<8%bl4)f>3UBLh|D7SEC%8=X@tbbmR'
        ')NW4ZgI(c~V_Mm?!?qi2N$iR@6!YL=KP?+HDjdS~+KE!5Be5$mJ&Wf_$!sl&T>$|5YV){10r#oG_6`$XWGT9K4t2$TV>?Aqb`0obNb1UPb`|82$qq|WSIG79'
        '={9bRA)zZQ06O6^M%Xb&dnor@rrf~9zGJoR-|eT#OG3LJ?<9ETsbBSwSDvc6+7EpX$FTQ=2u?pB<?;_elJY~2wf>NOXg_%7`u9ca_+dUbf6#WSspRBw6VWY3'
        'op!^GrYw8QNym7Qx0fp21s{v=S^UN>L?f#j>p@JL)fuigki#YSCiSYsdC2tEB?@ruGGL?&W{c!*smid|_^9l(=f&}<PMO7JD)cHC+B4QgTvNT~CS7~8LIthi'
        'z;ikF+*=5D!(MmxHkvA(v6@rfD7LXPW0-5t3vdIbpG%vFo4ul?-22?2f%?J_#{N6Ut=;vGGtt6k(4W#xEphD*-Od!m4>qM|k8};&KP<D+-`$Rhz9)Z6GCSWg'
        'o?%xKj|;GckvBNrA%6RoC%fXcvs~g%RuX7iYT>F};@aC9V`nB$U8Q3W1-3XqR1aRt9qu44$T)Pex2kf7JLqhH<U!hLG&$LOb=D4Ee$nr8cDSr}=W<Mcxsi?!'
        'R2fx}s=xZ0oa|vU2dl;VI%S>Cu)DGN^Mtz5QKVtddBBy~1IFbg4SObBLE?jO=}|2oDhPi?ws#T9!ubiQTv_Nlhj!*FH@FmsB!`2KyRq$D!hQzydYoHV_u1fj'
        '5uig~*&gV42D`UvUukPD3pG-i8r|h*iMFKFgTj{Sn7vb?-byd?)b605;}hlxJrX?}`6pFAOX|GFDVeW{OjC?hr1v6^g>!u^M7HGX?debjF#EV^q|Tez9buX;'
        'kETeSH(u-v`v%snS>y;khgK%;y_MJ2cs=UuN+pweE8}_VJg8WOVF@kOMGHMVUGRaZ@!FcN=OjP-wJ66+LEayw#|<|)yO8`Xny<%LgSa?@(HMI=O0Rhn1>=EM'
        'w`xms#3->y%n@t@ij;b6HI@Tx?9(X{v1eMqt}U25yv2rAdLSogDYQpzEbMzD_NZ0xV)+scqetjH^{pPE_f*=|z7{<ko%e(VK05CSDtGC;M;6I7)qBjZp1Iyr'
        '?%~pTPj0zBzVBEs@808l?(B0PBwbe}B^P7Q4sKK&jp04*a;~@Ng-PUD+!C(LdfC)BS0mv|yML?7WjI24a=OPduDa3+)2RjSkIu?CBD)ZKz@~WS*^SEpSdR6u'
        ')pDh<NwjyEOyPDsovFBqAw_Dt>%8Vp=LPPP-DkwI?5o((UMblbY^0CW@;2L}3TM^ya$Xt19iQ4WHZ5zu&?dp&hTh#y-2S`?dMt%J%UgRoWzO=rt<_8qQDkQ^'
        '{trb6v#aebek@ZU6_mtIU5UI+7SleHgds3zxxMAUZ2!ZwiNzGTzAY$L`)TPO3y;cmQd*9U0-kYOHlO{iy=*EnvE1nF@AWM)RJ*oKew4@}J?mSfK=*{!zM-z('
        '8C+;um|PN}fe-szB4dz*#|_|hR31eYB+Be<Go$hI>~E7-&;fp&y-DT@V-Q*i?QbFrwDkVA(*Nh~(G;JQ?+`8qyUF0y?z9iN4A;IDCB5_1`&)my6gPC+vq{G?'
        'OptFz2KFeudFM_B*U@Hp1J<np^sI03sPnG2<7AH3xwF0XvYgakG4Kx^X&^ipq}$ssI=0GzRCIgNQr|T(-z(<I@FqISZcRzAq%g{C`-by|F)7BZ$#or9XZhGy'
        'Zr8H5=s_+?>^QmLr9p2|@>BZ4=Nw(owH(7B_I~_w`3~u;Cuc&j95pfEu~hta{E<k`;hL}DU6es@z%C$VV<!XN_$q!&o`6(4oKylrq7OGu{91M@^6}UnO5+Ux'
        '5rbw&`<bJa?HKfUWZ~eqhe^HJ=C02exiE1c=NYT@UJ7plq=JbzIkJ>2;~0}{u1OSo%+?~~7&M=ADr&@}Z|xMPQq(KWD-4tv06%FAPBJ`X;nWos#(2#STKA&V'
        't(r2(#88~&4Rk41pdN4DQ{Cz@=RK8l^&cu7T;Dwdf#1Q~2aMb`#(PAMTw}b)$m$iwcuG24W4uRu+$HaxR;$+*_i-9`x%D2EoN6OE@(w~F9^dMEx2Z86yRXWq'
        'X}TF$Vpd@ELNmhDV$y7@G)5wB1GjZ|+MLH-;NcPDh)7tL5Pw!_3|w89J=46IhK@InYFZ*ftPJ8Gc`0V^4}xdsf+ow{E%U7DKP|oRDu}Usnw1!zF~pNRz46eI'
        ';pY^4v;Z!PP~B_6X^%L&&>9cr+5}-G{XzR9>x`1YMo+b}wRbqV$PURN1_iE-qL+A&Nkij}p?R&k3LxhOe}RFNNMblQ5w*%`#3VtH-Dq}BOUrd282P)r<2Xa;'
        'ht}BzWKHdCor6Hl1{US5k{En2;A;~;svL8O`C2Cq$|L|-^8xiOm$sO~SnW1HUdn1TNP=7dNWe%kJv&=plG<aLHDPol<Tvkau&!V})T6=WENvV1A$nV2G~_Lp'
        'wt&G(AI?kYO9gLfFzQ4aw%r39s$@4B*q}8qi!--ra%;;AWHC0kH&%`Ox$MW72`>S&CGlMuy!FaAMp>rDon|Mi(FVh6q8cN|E&RI$7p|m#L@D;zot16%w=1Jt'
        '?uj8OD-2NV-%3Di;|!p@Tg@3%XW-+lO2$g!HNSX6)D-ETXOM^8lE}V^|5*8a=6Ec@NEuSM9i5$LUu(}gk|WSqa>*K?oR^QyDm94_V0R)#rld@Ic_1rJbj}!W'
        'kT+T!im+p8ezLu$N+(>wZ=Z^s;{jkPfQI3_?;;5+1R8)?fzHWI0#-7tP}s<rAm^52yumT1@^mBBp$RMOk2VDAEEXO4SQ9Cg?(9NX{Yt`$Nmh!0P(`M9njGWV'
        '-;YBbOZy&0E^Ip-D&XbZdbP_j9?G9bDfqhH^}?3D3MQEsu|)D!GJR820g=KlLyqz6MP-jByLPsRGUdMZscH29R-Ssf`VX}Zm(qKL0bfe*5g>Ody+`oK>CSix'
        'tX@*@G39V=Y#%Lhr#<6gt9qqyA189@2UVx~NG_>oNA$!31Hbx=#gfONmx=Bb;!0qChg#V-xEd2{B)-NqBvH?lIO@mVKG>Ox+S#&3C*42EOGb;yxZ21W^8hcw'
        'fIGB94`2hNutAt6H?^{L|M)~hA^gHscdcyu1V(_1z`LQe-YcKGa2Mq{_#Vgt$d&EdZdaqH+%&>g<2-NCVi;!!<M?hrj~Cu1V6^PgR?|FeIg1=8($c=?ET?(+'
        'wE(r)T@+K=hlol_nf>JiO00%?*vYF2h|0E0;`DgTac&@Fzq;h<QM=>RGaR{^v4W(UJm?&*pm};&(^-;IE1SXy`aR2A9IELSXD9mssJHFrz}B1AtsCGC)I+y3'
        'Pn|R7r{6?9n(OT@p|5l4)UC-fq<!8P6tmpeZuo696|m!<I*I`~WHFdQdB+cDzbSz<J+LI55kh`ew)Ugg#g{xim2?!tWM^?aE-eCO$XQ;k{^L08aV|Z}Gx0&A'
        'DC=mRgmPocxX;cc*%=s96ZP!s#8it=Y0(IOwBCZeW|wFIL%AhTZ!mYAILp0kMT$Lq9QJ6;jL1rvx-J8=94TQ>#V?t~C`dVKL~tUNEwdO<beY4=&Wl@$J(J`s'
        'fwF{0Iy6sjGWP;`is5qUwhSz|WB?Mj>s_VV8>G;uGwiUVXngVmDe0)aMgEC7Q75jZd3vnrC#ElEFI(4TWP+Eka+ub2TZW1H<<lY@g++=zd!x_nh9Jsmi*C!v'
        'o-xL@a&wa$oF3L<XHaq`TRM!9xH|DIdN=e3dUCO21k4jR{Y)9gprUdksqKrnL80GNrbHx-LM4=juFEJ?nn5&%YpHp93pY7{8Pa@R*JV6ZtX^vGv7oE}Q0s7j'
        'dY@6i*V6VGAa}(v9?2u8DeWn)dgU=5vknKj^5BoV%zDqe)%3%BF8?6xR4K`|xOJWnl9NDJYih0sb)O=>1|s3swR;)#xSw%HF!P_P0T++hn$GS+INnenR~}<K'
        'cCX_%w}X*H>T!r6i9s4N!r#tpuX-aEtX6(6Re<{kK3UUP96a%>=+$lgDE9oF%`1g4M{7##(P2@12Naujj`0S{FjF$Sf#T!&deTjvbQl)x7tYe1S1W-t>;t3L'
        'B^S4h_bEc;H5iSN=Uz841AG(T{E)F*7FCI5^aL-{l{=5HLFpMgTrBN6a4f)ACS<1F5_RZmwAI`~fJ(2iL+`lr8onk9)L0O8O;|Bm+4xjAMvbZwD=2BWtCY9a'
        'm~=gcn_c~63=u6pPmkE+;m^auYd2b#YLAgNlRZZHy8f2o0u3M8nI`f3J_fyNKSd#o;pn*`9eVD-%E-9Z<EsA1J<LdU#zVs9rTuw(5tZLwdGNuXM^bZgjph$x'
        '&*X!hc^fR$Y;XQBTR38m=oF6+=Sv2;eC&Dl%+4<2XslmdZ*Dhpa{H(^v$P>Mx4t!43~=m1&3bdozRN3aafMI0x_u?FsIW=>#yq+9UNjFR2rTt(-#F`A+F$MY'
        'Lp&^obl%%rd+^(jVaFEl0Fv9=$>X`W?eNBHI?LOP_W-9A2B|5RxBMsoG^$<lu`}T;Z@Gf;1cOhWF)@3Vw`}v-@e=jTa(UYlX^xcbSTd@H>DgJiI$W4~+tuar'
        'mM@zQHbxP9&kx&McYSf}Zjnq^&Xt43gONMN>#eu9n+yi4PznHsT;FcT>DNwbHez?q{&qU0vpOsx_IsWMuIGth69AcQdV||NA3>&&+9<ujb-RcY&{*Zl4X*te'
        'R*=l&W^@q!!v+_JD90_kkcZmfKJ~0#O7F3ptN&2x(A#$o@Fn%00CJ}_;|V%)f*22p)l29-rW~#f?z2NK{jg=tKaA(fcTuOhNDg1+)%i;HCr7i%wZLV_Mxe{@'
        '>nQoJsop5B-JiV}T0FvCLp^u}>;OH0c8dzXW~I!QHU+At2ca;@+$|xE&4C=h;8G5~O{3&azC<voAZ1?r=+JA8CJsE^1bVu1=*`6m8VvzCLF6z@_Ppx0z>7w='
        '+A)yP?|^!;TQIh=pFlsOqDcb-i?*WpDz0`IEbxqqiJU`LXrPJkzYYOTrZ~Xv3bM|d>qjhbI}`()2oRcYwO{)<sEEL}=5D{NgdVI7`(&N5ZP(IJsoVBP@<O@|'
        'Ir&3L2IgyGThQ6~>r@AB=LKNzzHNUjN5W%162yM#1u4z>i$fap>}OyBLXeD2q%`Q^6XLyw%XP?_jD{E1RDu01FuhZiV?Dk{W?Sf(B^`Qv6F9*U)i|=cwCG_{'
        '@eB)BU=~7;aD;u#*v=X92$|QA4jIYquG^+`-uQ!d99BO>;G4#)EWT_&{ZuY>ZP2ra770XqON=Q?GVH}S@e<h?oMM#JwaROF)YwL`BWhCS0fC^ciI_l@6}WVN'
        '&@z=^xYx+zc*{H|4^O-=J4}g=%A071fxv}_rez+ZDtllOiw6TIWuD!h)OJ({@1!OPE0^+z*pc*1&psYp4~xS=<pHO49u)CL-et$iuOsukMk0I46QaA+d9)3B'
        'z-iv{eMjdpH=t7zdPuF>q}M^wRi?_h6sht+$`6lcj&fVgmcJhm?8@?@%$V{#GA{vEVbVlNO)6664LqWt{g<6l_s}wLG1Mwp#A~b)JQO|T2dvcvOkB%6JC@S~'
        'Rp}Vb!DjH5dG_Ie;{(W7w>Ii^z9|;u)TxgtWgalr1VRr>Z&q}bSBdpt(t8g<ogBtfzv?y6du-+EU#lDrUgZe^e9iM7v2oWt?-4rE*VmxxwY+`IIHVtJa`}h-'
        'YWZO-SHBB7)k1P0dNa9*=%&GXEKEG(yqT6CBN^34BlU6WF;VJF^X&(XQMYj*HU(dTJ&DjHO?G5J)lNRn0rgsj!mB`s?D)=TxE^^(q1Qi}^>Au0p3ntGXH(SV'
        ';rZ1BE}||~l0jm`t|4rv+#E4;c2<Xu$7OL<v*N2{J02zvOReI7ctuT~WV7a`LJqK!#3p-s$*p)4QmVvl!Q4xR)efw26mqhPnN4$TXt_vuIKGhD#vZ=uUpecc'
        'o*nqA&u!RpG&$45wghqJ)$JrldN|Z!kIh$cfE?*T;uw@WL8J<I>6@C2d8d0HZ;MmrH#K?Tt1;P_+lX-e(|=2#&G)m^mzN>2$;3|i8Zj8|rb{vikiASg_M9IY'
        'n@rqgdk(46IWMuvlS!N1ahUa1#MfOzy#zUzmJIulqTBck_3RSvelIzVWXP!=^&)h3Fnfq!>FK~71j4hQ@GxphZ1VPK6X^w>5M9P@v5`0kZq!JpK5jjG91ULz'
        'P#ZUj%-t4@?1T(S)JI6oah_5;S^)f+s%b*)y}Af_B@xSr%<YrAH4!`MdGzAZU1aXIF==u?TEAsyPVTljL6`F6x^zi~@9ldB6+WN<b{V|2FPt@I0ooh4aL2Hh'
        'fn+B(?xyy7mBCxg6GRcoGtSy&@D}hqnMj5iMYd$nt`76pUhafu<3ui<=SpTQRe5W-nB2(cWIgH0vy(9`O+yB6CuGuB8aSs9j1`;{97*g>-!gWKrnIBR@Z@M#'
        'emximJZRw%6J$_hJv$wexCIr~dbG@(*ez32S{)(U-&ii|fc1H8(sQ$^S(mX}SQ(58?C;32!|eobTiLi&yej?XS$jFjK;=@Q&b!er<ss*KfMx9SCGS(>QsQiI'
        'pDI=_!S~qA)xS47T#D}r0(_129tm<+?)DKoas_XnBdh6q>LLH&mMcFjS?dq;x%Pv)Q(YvN<l~jfL4)S_H8o<zy~CW*D1li;C2##+>&^wge_{t>V|t_TM&L}`'
        ')m)DpFg#<JxG?vn-WwnJDi}IC%Md`L;WIcmJ+}V@%Mye+MbpDA3yqQtU}WW8(E-pbb~Lej$UgA64!F2zJ!1-_T;LXFy*%x`vIp?P<}ICjaC*qS0w{`GzA2nu'
        'YZMP~m}hV|6i?5DDM*9_eK{Ib_uuI$ZR5%++{&7#*I6}r16vur$!rEivy>cr98>f35Zu!Xx^bcx&C_EE;tdZa$A|98W;A>L1I=gM5;x$ve^>V>n*kpLqZ3r='
        'F{cLVk@lJNuJUi`Y=(!Mn7lwTiyHM1_1M!9{u~?_i_B)&VKW1}uGm!~o$e6z>|wyxh4pidL57ntY79o{N@Cz%BvH?O>Oj%#c^6r+C!N6%%>>x?cAGBK88F<I'
        'U4=AG#QkD<ceC=GB$)@Gr%B76DTm}q5dOuOoLVO&4u{MBhK#FEci=K_XNuUt=cFbrdr+_oSF>HGai4N5dmb~VN|r3&(yeHaZSC*cV99SZ;^QXc2Hak}%?L$$'
        '_J&*52b;keyA2OPnN#S51jL9r>keETgbiU$@Tu#X43hlCZJ6UeCp-jYnms0|8>U8@pgb5IW6ZLrhU~xv#EemcZwpX*mH_2MRS*zGRtFNPN58F)p&5MK*oMcn'
        'M^d$-vj9BF4qW>Ch*g{9V`P(uHtlT})jXtln@ZCjn?K6Vns=5+fO5vuL4;!wDA%4nXCUD?vs0_y<Tjur_Kjoe*wOZQ0LrY8py9RbM@}{3v)>r&IO*&i9XS0o'
        'c-bM8*WzR<Ib~CZ>113n_KIaa7Xu^hYt3r!-|M;h50wtC_`dLfFU9u=k-Ijz&j6D2HN={Kh(44b9CP*ivbFs%sp~&TJ5@(=Ho1-+sAL4~M{R1t=MK<K{AN*U'
        'E&<Bqx42YDzL5P<@eG_sz5tz#nkp&y=10NDBNgrx;fy#g&4*&gW)FiYx-U!1-k96L5CtEX1nPC)Lf9!K@3=8OKs_!oXF{|d=~V})htb~4i=ggmqMoaVSKz7*'
        'Nz~(xm>2|G+A*)Y4%wbnQ3f)&BH8{_95pUuXE5h@W<B%03Dl+WBxq2AHByhEck*+RJqUF`!%pBVOL$Y*B~|5w&z_OfITbbC3K-r@J@TfLiVDJhI-y|?3(`6j'
        '=17mI!11OvbMyJG;?}w`zatdSgbz>9F!gAvXGQnqneeUbmG<_}*j3s;VD;?BVD_}_i&*mmR*x_rJmw1GaLEZ@_g<6AlYYl)j$_-iKaibhoo`LK?H%<n`M{+N'
        '-DXJFUhM!^SOAo0_&Itnk#}IQ#MvXfwvOJT*NR~xj<We7qT$TA7s@S1j>kKqLAKK?W%I3q;pjcP!7FSMdLvqFD$6Iv!Sj@YfEL>oPDEofWGoc2*!g1=8PQ<4'
        'U{@EfiW&o9NA9t;19Q%!C-NarM1%3c^dm*<H%s2%^IV<Y)B)o++W)Ry<L2z*AU3z3$%uxpKC^v3zOB}B4^Vz$9!qLQg7xTG#@9drE;U(QhBTbi1M8bJPX7?n'
        'AihHr^TfM6q~03|+kwx$?Q309@A--e8`!|)*0kR9hecuX+ar*;y~~E_dsw`@XIyNakOqS(dlZ@gw^z>6jTyx|p_rkQ7|c@eCGS3VSk|o@v%kYIF!fA>F^#WH'
        'r8MdqulF85^_)#r;WGQ&fLD>=F++BF_q^qMqT}uTck6e*I3ZL5G<*<t4b@c@edV!k^<;7%D!Td)^$usq_rwIgVj9mpx%8b%lD|h;%MSsF`h$6{{jhoM-$!-h'
        'ySh`&B$wnH6|F_%0{<n+86S5fj~SL9u?+0WXxN31-(@gu0>~^S-}-FcL-{c3sv~{`XH8QQL>=Go)!bDc7jrSsdcf*a2|h9$bGQkSZ%qk4mN<<#=mrL}l;C5%'
        'lbI0v$I?_D*8v9QmA=nmv^x*qf%g%X#}YHn@3zGa^3+}uWKNsXdq}YD8Cs^=GLMU)l6{js!0ap18I8Gp$h;^rimAcB6O>8l7a*JILmam-h2_nTgFCtePX;Er'
        'HXY4-T&Glfa8>Ol2K!NUVMh6bq{pB+Vq)r9Qtb^Ua?Os{ZST0#d^41@_l;ar?kN+wyw4V^zZG4@N9&=jIJNOqzM17t)iA1|@eU~W!m{#a_tIWr=jUFchw_NM'
        '4MU&9IMeQ>1G&o^U=u;e8H>B#YHt>ItYfIV<u4BVZBvo58>7P5Cvx0-K6}Rz0(-Vh>E2`D^rCm}c<~(bp5Jz$68*kX<!EFB$bfY)FEdHCH{qt(?GM&r_M6SE'
        'T%#%48SKX6Jk`{2Z-7nVW8siFB4X);G&(aor_<QWW-7HeVHjpuy2#3rnl$e*d`YYea7Y&I-m`BVT6LjwrSvY{du$Nd-aEG-@~8F*B2>`uG=Zdu-EG&$?8{{&'
        '%>pCZrGbxzCFg#+(NBmyE}k}6F*Y=_X6%ufW0U5o%kUGo%Oct6aA@{*CDtLTF9SQFeK_=_+lAkCNMjUsq7*XC*bZ~tdsOMdS(q&8C4HsyEZ{wdt#icM?3dEJ'
        '>UMbzF=AHcJ^P58Z>SSxinj)fm$QrvDYbhYe4{e&dB)#f5CoeF#ud5CWu(jq4FA!s_~jbyfomApW<hCm8OG(x#OZ5)Fy96t<9o~Mwaa~M=;}YzI=IaHf&@<A'
        '!E*Tr8cF${VXZ&JAKDMzx&D3II(`_?%^wt<>LWScJtt0363VM?slguov=Egl0q0d^RmS*Sl~Mc^Xg@u0<Dr~;4p<~&$7W?`waT><B)t)n_J|Z)#jn{*r}u-2'
        '0KD^|oO`fFNio_(j18Z1?iJ7J(W^9Il&MuNK-caq=={V(t#Y@W<tPJc>)rsl&hXD3Dx^{&bcHp@@sz!AH(sa}S(*9mDPs#y&?Dax4`<-SNTE12<fbW)buZaF'
        'm>D!1#3dKG_TS&$jDyic7Nf!H^Mo<Qv|w7Kaj!rX<UTc3RM(QmJszc<z3RTz_#EFJQxH3(R_~T8x)_Zv2x^zIlR<{u<I=A-ahs6skr55hi|(g(mUz}{++mVy'
        '*z3j)&9{NwbqRNG$I8q>a>Rz5EiR)Hj$Cw=)kr_S)HLpHV12ZH-Zb1H8M5?ZJjmFkR0&?eTao>_Gj8*pGuHFa$>!&w2e-(v9<A@wFXMXqwXO@9qT%5yxO~HW'
        'ov9vc@Zw|#d*;S1WqxDD?H{6J&A#@g$9go>fwr-~uYZ{8@e20II|r>UhkCphvE6p|EnQ<*Tr+eAo-@wA&P)%BOk#uUMT#1`Vz(_#ER5}LsjxS8h2x;JmCCI}'
        '{LJ(ScVaB!y`O_2=FIeHUrydC3v;H)nO^g>jg$4W?8>MBjzJN@L9rM5)Z7)vn{WW#^~Odx+!ewFWUZ)MY(-M`uq!}0x0}4h@aCJlLd@3AM=ZgkOW=(3ux5D*'
        'bnGQl8ilShj!#}(9LGopy8_I+4tL5$A6<IWidu5(-(K-?an1AWslRYIW1du%XiW1wN<Ij`-n8qrz$N<V(G#@ZEfn#RAoz*wBHeaYp&WV2B<@1qf$*|7V`Sf-'
        '4KAK{cHgjPYu*Z`{MfR35%wOdx%&5BhiifRL<c?%X-`DC3%K_PBDprWPZ`#u^Pch#*EH|RGB?KeCF|widz#9<6C0lu-B5KTmt${G!A<xDM}R%7l+2r-%Q7<K'
        'Gj`@&(qqXeuHAe@vN(=KgH1U_S{x36Rj>>nGK;&nD?!s5ttp%`&nJ`QnF1ILVN+#saj+8go*V_XisC{P?qtUS4(co}en32Hi^1|xS={EN0bpT>kS(*g1kUYw'
        '+wkKx9mQqkVJCBTuCc!;|GhHQzj;P%Y04z-V8sBq5VPW*I*H5qA22af*I8v0mm+ZcqNXn=Q;|{J#TvdlY?SU38N~%G3%iOhyy>nC@2qY1EyD7MHpJs2+qg#N'
        '_SVZWbrRPU5hBkni8enZaS2r0WyNxK$2{OWin~0d=H(nCl3UKgs{zmP=v<99#CI5%wUV=AvA5|kE<2j)35^u{3Qic;o+@_Apc*E%=%haDThEHm;vJ{)c~Fi9'
        ';dde(#rCyGw;rUGfddibSXE(MNObhKk#lG}R`#ASE?)ts4Ze;TM>=U-vikH`cx6MCW<5-vULBpBUnb3Z(|Kdeu=6cqb;7u8Hwk6pH;#zo>rx(00ZU%n-Kt`)'
        ';4dT`JKaRL^ORmaPvL@JWGK^%^y)E^p}=l3kCV$=Xhy?J(>j6f*`!%-(?N6KyM0Qtp1rNuaW2odv?BAkJS2IU!)TAl#C9^zc(j=j`K_+=xXJ5Vdvd^K*LmFH'
        'Ib_mfX+;M4$>Z9Wo@k!Vu&koN@Zchw7f>(+$kDod0=XF0CPZ(he@*Ug>7w1lw26U6YDju}2l)^a^uVYXk6Vvq3fD6&M^U6*GQ{J~c2c0TtjJn4yN78}EcBq1'
        'TmQyuspv6q=8IGh)wm^o$q<Jp5IOPsp*mGO!yZdM%=5eA#`}A%6~Q5aifO+8C`$%%L&d7ndZD08&Gcf;gG%H^G_cBNM53J9-3A(oO60~Ms|x7G@PkTg1iPFL'
        'Yy8*!s>1EX;hdWBMP;Y*x#=zUUjGmOFE8o$r$7JOU;p-(fBwtg{_=P6_ox5-r@#E`U+w?@r+@v+fBg5q{^|NF|MV~a{-1yQ%fJ8AU;q3s|NhT^{eSq^|F?hq'
        '5B&Mx840HU`rrE>fBBEU{M&#2qp<wbzy9^#|Cj&c&;Rtl{^Os%{@edM|INR@c>na@_%r#x{+a*g|G|9yChvdk|N7Ve`PcvW^Z)$Izy8ZV+yDG;|M7qS_56?i'
        '`(OY4umACvzy0-}|NMXczy3@8>%YB!rN8{`Z-4!_|M53|K>r)<lllMte-9gsI{'
    ),
    'instances/I007/007_medium_1.json': (
        'c-rlp--;zy6~^xc-y!ssLJWKD|2wY`@WPASh%}v^gAC3;dO9Hz0x=3viK37Y2@xYiMbJS(kr>I#=yXr6@(TV|ojNn8>a0F{d+#K}^r=&|Yu8@i`qsDB+SPA-'
        '^()Ukck*y^`S9e$=ibl{eEb$ae|!5gpDymda{p3Jo?jmD>jPnZAg&LjlkMm4%*Ri@d3wIM)A{~g&iC(dzCZf;{>bNP|3lvYQ1(C6{SR&bgSf?~#T;ZY30cfS'
        '7SoW$JY+EuS<FNhQ<247yj!o)ON$k{ym<Bed+SqPUYv4k^WgsF;tu~`)ZL2dKW|RooIE(YIJ>*K++6Gf{{cUz-LhVu>Q`m&^Bq3>z0a@mIXwOR+UeFhFFqIj'
        '3wuW=>~pj|J9vKo{>81^_s%Xidv||oyS*bEd!5hj1^4{kq3>@G?T);;Ft&Ads>bETy55`Dhj@6sWb681ULTG7`)XYu&Fg(TygrI`eKM~Xe|UWk*7e!A{u?Zo'
        '@c_wOfMO5ev+)F`1*$zjl*0jnw+3kT0HzJi0q|XOgk-FuGgndMhB+MAk%JP=A^Z)KNX8J}G=+p4W)X}bf(b{7_7D<{A(FioHY8m(Mu^QEA=^&jjS;eK(PF!G'
        'vF2c#quP#b8PwY&G;@S3#t6<dhIjTlSWn@fvBUO<-9RU|Za=&{yLY}hy?b_faa)Htxqk1j|M}<7pZxUg>$g9>djBs^KL6q4Pd@zeU+-T1`IE<={OJ0lA6&ox'
        'yT^~-y?Xy|*B|~!^6QeXfAhyLe)ac%zx6h!U;XUS^?Sd$`tdKmc<Zw#pa1g9e|>oM@uwVo{Oey_ef-XoN58#(^ug6n-n#neC)+!G@qrF=^`}2Pe&^#a-g)=&'
        '=N~-z$FHw{{~4p5Jc}Cotjk!wp84td{ksqD5W;SCW618<DvnIiLZd_UuGXAOY7&=RIRykoN-8<k8dDaLS{C4)NMAiO<yIIYmD1W0ofEHfiu2NvRFTpcZDF{H'
        'y1_$~;B$$sG|xH98|9gJQ?4oc*kbdcE&w#~uexFpZk3%Yt%jwyP7JGT=3L7XBlE3c=?W8v^3>V!P~uC9IkeiAlbL988mH!%b1FW1$;)v>=2#U&&aD=4-tl~C'
        'dD3=`v#SA9L>7^=mSnr-GF`ynYhwYu-g6mNw`9dRu}Z1c`Nph#Tb+|;zYRIH>I5Uy*240f?K1O3wWN@%gw&SdXG<vDszhePja*^1{c@RQUT4J&XT|KR#Pu4s'
        'nFNyefqP{Eh^{RW=w=O~i;^*hZzbLkG;YNGQH+b>8e5zAlmiwMCfAZr&49hfoGbw51@qZSGH{PkS!c(2!GV@!0U!7jmuo1#v=WL1{OT36CHUZc1l9)dTX0;9'
        '1GU^-bm;*2@&Z2SN~stnx3oHAYmVkIdC4u*=vrGt+D)SfuH_4Gj2XL$g?bhw76F3}@5wG6f}UYY;h7xs1#LMVVxIX5jKM%2W7JTSh55#^d8R7h2ait{<_pw<'
        '6MOtnlpQS0vo5S%aI9bq#Z?pZNm5id#PG=#u|OZZuMQ)@ED}nK$wIv-l3jwz)E;3e(s!_rtWc0vB-Y5o#XO?gpW*&EaZ4ZM-tdhr@G(kg_!R!cGhjyp_&!0e'
        'KsG5LL-PjiF)r+a_23y<Q`$`UtmWPx3-|bSNK)`WKmZpRgkLgFm@#lwM45!2H8Me1&^?A(qk3zQszDAfW<`CfD|erf52yO*B)ZDe`<1)Tbl<S24=fFFu4W%B'
        'x~~KvoE;bRIfu1-Y?l}x<<UVTYfPjQ6Z!xwYT%GutF&f9pRaX!U|5_nMhp5HPcdi^(CU217WAW6j|OTU+<`q4`Y^`i93`;Q%*iBtF3thpz_#FMDBav6{9|fF'
        '2AJCqfIJw^F#{ipmf|(y#Hf^FA)hec5@A336uim!@DL2_LST;T7+iL&2GL|#qOn}7=iFMP@&KR>7mEVr2Lt%nQzcIHEm!7k5xxt6h@0_$j5v_V_&Ea*@Zl#I'
        'iOKj`SuX^nfM_%{DL=w?{LKytW{4aOV$Q_|%$PE~Z;G6XpCT0)g>z(mPM!ltuKHvQ<M^8_)MG}L2R9`6ph1eMa*nCV9q23K1>cDRpEYlSK7}AI!a|UJ#5+c6'
        'BzvGgrmtl{iugWjhXH&?!!OdDtRYM>Oj6;9hZ>j<svA`NCwMI`3nx2ykH6%=0u>hAo1llkONQ#8GGbt|WDWu+;SuOgXrfk|?VGAHSPZUWq+p@G7UhO4{1=#y'
        'iFyzg2|(lr(AioJ%%BH=Slux#CvL6DXV}98pa`K%K*%f0%&-SpO$Q?A*M!tNguRaA^`RZ1L!-V)_EpyfZ)dTgmS(~p=W!({JqMm_t*P1^y@_EFLtsvVytiPF'
        'Mnp0}3AiloGg8@mhWeu^qx8kK@9U7zC+yhAcQV{!i+PVWYb*lhNARr@pfU?V4>hRhfb5lL4bVeCj)hF52#yFXro_Q!2w?~qg0?Y_B{Se*sZcrVtZrs{U_)F*'
        'QFtMVNG8+kY?O%tg1R=7>3Jfwc+?XCz&h#Of__R;fis3FN?C`X=NwXRNR2R!rCCV}^cam)SD{8UjO%-qtz#$=Xuj`ZVBl|o9yvedMGO;Iq+o%*Y7XY`R7eUL'
        'WM;HD*aVd(nq-AEQjgx_`eRiP>F0~SFRepYgTy{#r#`^5;TK!ba{&pahBMr|uHZWBO;=Trh}H&3G%a<LL^EFBR3ZbiWPu(LS~W{WkxQwjx=}GpK3j>eP;U*U'
        's*ee!NDzpcA2d_dH{6RTAZQXV;LId?zQloj5fZa(6>&I6QwI<5$s?0%Cgi~|s%2VqBB71=tkDY-Yu>wFoEh;TscEDjtEttSH5{NJ8cZQso_!?<c8DiX;^!=2'
        '61!4eZpQnulAiR7AHJU_hQ6YXef^OJ=sNe&T@0tFvoCp3f+yumEk|!vE{W|vGj`O#x~>yC%PUNpCoctj8Bik`oteiLNT?A^l2#kVMm!1tqKkEck0e{sI~))4'
        '(7Zqn6!eUE5gZRy1C?tyupp0HDMYX$8FL8D!n|m~sQ^Qlw2V^^F+WM9lKGB+5nvZ1jnyoq;i2%mYnrjxEYGU&U1{plsIHNo-yZ6Z<`vy~p6^#aLO(~0eMO!6'
        '`Xl%0y7ci~4Yz3h5Hn*QmlQ2MXdRIUHH$YfyBJ_F9s;NZyL!XK$eoxVo_#~DzPQNODtT4^ie0>EqB$izkyQYhay}qNk(Ht@me#F<8S_C<5$G}8BYT_Xu`p1E'
        'L&=*DMDh&zY=Rugiz^gWO|r@<{|Ah>n`@NE+bsQ(wC@-1LbuEj`#E9iD(KwT8>LUswU6g!b@QARRh-$8;@%qPh{v2oLK-cQ;|BOh)kIUs2X5#{K~Vfr@u=Kj'
        'p?sAknlNX%G|EKnMk&(GVvQEntMW#iIMK>lwTy$hBBz}e*i<tFZgf7P1~gQ=R@2Bdd<-~LBwuVMv#+r-w3lK*?ME7i-6o6gSEEC}a2NYkj?_;Ib5}x_zT~KV'
        'hHfJOcb03+sMq)ezKAO<YHlXAdlGjL$dV8a^E#r=uve@S@S{EuptRXtRlZiCr><pO1=Sty3mzC0h8hBjS(=A<wO`9K7hqkh$?w<~{v{vRT-!yH-<2GJK|rps'
        'Zr);hXcn(m8Lw$;vFRRBs~W80Ma8=`v<2uH@H^e`e(%utn=GMUkB<G~UFz35az8aJT`64$ghw0UZ8rjQtKGfBzJ+xx5h_xR)QP~_a<H&YT=k%ohu7q)ng#i!'
        'OobVy`f|3rP~>l%6ToM{t;}5qm1u~5$EG~oK{sped0<nRSxc#C1`$)(sK3E89@)ZLMU&%IOpup2uT^_{$DZ8Wem%aYquT)==oE&2QzdpQ(5YXq%l-03>F0yB'
        'E1uhc@^B+OEf%1yZuSo4N$ZCmaCsa!tecxN%2nZ(gjHdc7{uIY05>)dV0bhnNU~sF%|=tx(h0YgiS|~##-|((qM2dS@^UU_S}OP}>LpHH<B+_~;kxHWL8TJr'
        'hK+|u+N(!5BK7xe_<n!8+X{^Rwn^$2nRCA;SNcVa+E4k~fL?YZ;zCAP*^hwQ>R-=DN0Y)B2ovr?%4lvYP=t#X-HTR0pcZo*8BfZsRRI-!a<juq{LU%~Q6-Rm'
        'H5olfMFpeAb!lzUUa_DcE5IARSL{v`LK;{GtpTMQ2>nQh_2}lh{$3>C-?I_=4eo(vVCuI{a=+4C`lY$rEo8KTB+v~AW*HC~euSpO0K%;n_6&P%AZ7JTErby?'
        'y#;%|afDKM9K~1<c7W~jp)Hn@i}j#sRR@~XZKq*#^hL{eDkH?)Sg<T4wxO-+dz$^|hSC21I^W-i6#APsV!y#X&<@Pq?n&uan`^%~*9Hn3ZXgMizIgV1;SokC'
        'JB|R{YGcc;qmd;MCy@o1C%9mtKB&$l+-omZ8$o8vDY76f;Fl!5HLTUSJZ)w>H|ap+XtS#{AuT$bH@vWNbD#C-Ht7DQQQzNO7y3JqVt?00>i4+&J;Bm%q10~0'
        'xeXNS+(2PN1~Ni#%IPqmJmLsVrx8?J?duupNEJ0{b6S092O@2k_h&^gW1~)q<R;Rmt?@jC>iMv$K|I|mto={snX&-LGV~_Up0qi-nZLjF+4r}IhW>uK*x!4U'
        '`a3mpzqLKk39S9jN$VG#-9UX#1_~Q~AV&-Xays^<M;hVjJc4kmi#@~M<C>wml8RPnyfgRFfHsAGQul;EO-WCZQ?w8XaGS1e9(sXoU(+9ZLuFt;zaQB69Qy6t'
        '*xyo@`WujPf5%4YH@MA)U>j(kxPeNu43y~nK(!<E6T^Y7-qTm2jtY)EK-Fag*H#02_d-Zp{xNq5d+)Ur0t4tS;bgytEjM>tkG^XqBQK`(ckqY)e&^WV8=Cq%'
        '>2iPTQR(m0sNFvIKvQt{UevMviAcZj{Pe}BBQ?C;MzUk|4vGETP*Pt;@5(sG1jvm1qhvh;|2W3Q>TB<Wyza{)`H4Ib0j>?bBD}ZDVD<i>wKsnKu9f*F?DDM?'
        'i{w{(_$`uO?sv9ezuFvXy$-n8O=ndsSKBhIy3Mgu{)cVytB#<#mu%HaF@^l9Ds9U8RRzyfH>+xgDR0(^p-K2FO>GkXT7Q^oXHDDoYf(#xTW;XiFShUfQj^oW'
        'o6ECXXP0MtztiO5`PrR~zD$01bL;l2cb~pZe*511Hu>#)w>J73{LZl3D^Bm}FFSF|W7989S^mnBJDYo7`{wES*Z0q!55M&Fy;0}iQ?sXMrgL7NE|k?f`Va5l'
        'd2MrX`r6r@+xl|*<;AO;-B;h;+}m87U2bljzM`-CpWM0g?2*ncFE@7|Oux!#8j+=W^S@=056S'
    ),
    'instances/I008/008_medium_2.json': (
        'c-rNh-HIK@5y$TXc?WT>Vu(Ul^=IW348F*PZ{n~V?;gUE{Sd1o;a~)cVo)5EV1tE%u(1M4LLd<dBm~DsFOz6jy7DXJ-)ClZX6BTpTDpy}t)1EFnV#xj|Es#H'
        '#~*(8J6EnOuCLbD7eBo6VLia%kMQ%4yPt7%cKZJ5nik(5pWx{UzvzyC(w|?vv$sFG&;IZp`@{D8es~au2XT0ih6j0gP=*IGJRmnZ8ufujouE-KXw(fF^@Bzo'
        'p;1q0)D@DcRo))iWPNsH|7X)n-W^?Xu)21-9^Lc**^KqCTbti3t}V}&$E)?~Y>4hP{9G;#x!$Y43UPaUgkv5Y-@vhdd3<xP8;{!N2X1?I!*{*$_T>KQ>Dj^I'
        '$#T6KJpJWp4bI@)2RL>wn{H11ygPMy=GJI<wbn0R!fMWHbKY%DtTp#)bFVy|qt-sC?Um+UYaP|rX}7id?4-8NyRD1XI;*YAv^D8wFS^}!TdP(VwKeVbTvTG5'
        '()_AA=<1sj>Fxb)`>eKSy}dH(Np0`-_PKG~Dd_D>BXtz@_M%K0wS8*re;pI`2D#CII2Y6#l*SRf`YIDjn`T`d4q^Ah<!u%Rhu7E3ll|4+@p653SZ}a+Z*lS2'
        '-~apX-#-8Kor^nPo!|f4^QXUj_W0qq-`qR@>*HsSKf3t*7Z>;c@a)OG^ZWm}c=!>?2P79?{`tl4{`sHVcX0XnZ=PIy_T~AnK6!Eb>*r5D{q~!O=a0U^$!A}D'
        'a{lP<^C!Q*c=F)<<J;$-f80Ic#e;gA^S}J*+1*Dk?%sR$^uhCgeR1)}uW`5c7K^Q**9kLrtkd4_?VlcBJA!vPFy;O7+{9cPA)gBOMxH@|_w0+yF^ez6ZZu9C'
        '4Ms!nh!Q97Ba^4`C83)Q#XE^qB$N<w`RJ0^P1r(?gQOhAr4+;HlGN#0Lemh@kL*JlcQ<#MRa{~`BZrb=lF_`{C?78INj#;JQ;9seLOSVkG5Qh-FYI%mJhqkV'
        '<cULKB96p9dLF+Jbq39eV$PmiEXj)-KZ@9XYwGM<l4H-2Q+9!2=kYb2flCa*IdnIA%J_GDO>B6t)b$4zBqyZ^e!zf@ugRS>2Iq+b<0hU<knuIe9&nNwiG3xr'
        '6Fx}+xn~wecjy;~oH;nrnB^oKF^JB`lwn(iS?@wM6{ko+V3VXk8<`zp{9*kVImaDnF*3LZe&t=p^dXlNYF&hx$hqj)VIZSMEndTyl$b-v=(mO~h)>Q7rYd<U'
        'eivIj3EjvTKl~E{MFm@2!%-+Or{Hmkgk5Y2A(>AA7w<)kX^?iYMVF%&@d=tC1?J&hZ0mfDfZq{j5MC<mQcH;FFkvx)vP;F45_YLYcQA$t+_M1N$tX~6c=OUv'
        '5DYkGWPx~yWUoP+V@oW%rFLFGsR3A4K<^+X7*+xv5TJ;{E@~79DKQhlh#;`IpivwN&yA@7As<T7D2BZF3Rc12DQAu16kTD82~!~kO?vT;i6jTXEuunj#xNI5'
        'I?MzgHPy{kmps&4Jn)<<>ZR(&3^^?jc#kfrs#`++EqsN*Nl-4D>Pp5_ykOYyJ|$}OI!Z1(bh;{Y@EX0C)dZj*n6cosqNce5`%Cgr8Rvi~Ynod!JBO~q0eJX{'
        'q~V(-fg$*t`d$)M&CQ|Cl$3JCA*ZI5)j)#hJU!XM$_?0h1@{hRm=GKncou*J*OC>Kp%!p*@U{_%WUrwNJ;y`Q!-)T;iTk>=cEC8~QdKZdE!k@Y{3rn<sV;!o'
        'D>x^N2T64z5f4l%&>3<Ar!9Wd8?OS5mr1xyg!gw6RG<Z~1j`U69zv3-Ywz^f0p&=T9SB`0s6ay(fpe&1gYorQBO0TNaHaU_%@9Pes>cWpAfcFjuun;>3UYQX'
        '0Fi3n<fpII8@Wm%XodAW+=ME~(^qd<>u-skk5d}r0B%rO-+*sWu<wutT*(2$4B?bqCeQDf-o$k&z|RomYV!DON29&DnFNtc03z_CC20~3Z(kjMbb^t~qQ=Iv'
        '@oHyO7#tIf#0mZ&%Fu!gSAEXLtHA72>Fi?+@Eke1g!ztmrD#yAx*UKgL81`ERsb}Jy+$o2JDwP;Eipf)M0RejDr2txyg=x3+J&~pSnxb`F@sP$x8#?$#Lll6'
        '?5LD&m+x&U4Gm~U1?dh~cyLD0gK!lKF@zNwud_%O8)<1+t2k}##2T-&Q{yrycDMt=VuAu>)?;EB{ZV<HMYE$9qYCK_a4?*lV-;VJ7YbwkU@~G9MWY!H+RRco'
        '>$syxJ<Yzp6uf1~F8fRx&0GWT8jr!RAQW%OcwX{6zo;jB1;uuF>TS0lY~*4Cxk({DH_ViN&5XDXEMjukFm9r)J<f=*5w*cnu^`sgaUL@!>Ke~MopRiyFd(lQ'
        '&GXXQ;T$kw&<zYBdIi1EaGrR*qVc>5x8Pi*MkmutI-C*zf(|SUfEl`_igS{TP>FL*0A&iQI0I9H;X;C`Yk;cpjDbMh5lih89@dnE-vT|GgCcvu&*o~%+d*ou'
        '1v1*qrv`Sj!hErB-G>wS9c~RoV5=Qp+2<^<UU29=!i5rJ)^LU&g>obQLpVXcXgK2)2oeUPW?%iHhVwkC!A7;CS!zlULWFfzee<N@EH$B%H|Z1EA)v<@QBM$z'
        '9voBPqQQ(vi(HNn3;1W&Lk+B%@c>9@^*5edN<sscXOg94C#Kj~_IrCN6>Rq#ZPt@5u+342Q#b})n5J-HG2r2)sM(82ETU&GW}~~_o@!(<8<+;o-K(Jm<g*m6'
        'nvc1ZU3yb3o?xfaizy8sRN=){L8TW&m73DSfZ~dnT56KpSb09<ZD&o{NK1KhogeH~Q?vusWIO+C>uG5~RkZSuYY2UMejx%ic*SJJxa-L`5Ljwb*n@L{zNjUS'
        '+2vuMeJg|+0^P%FK#oOCR?Pb1q<IFF=J`OU!x^h7hf&EHfd#o~@}!R}ocAn19tLEgrW*Mc=lP<Oo#tjciR$gNRInHM(Oy?2J66r6`!BYxN(;MAqrL;0Cd;v;'
        'Aw8K>k~F5rsV1$6Hxd7+7V%)R>c4zS1pZZhrkZfBb34}@gc@5+9J>m%cQuNsfofeei3;?@I!&842Dyyc3aMR<VmssS?Hp>bB`4ZZNHP~z*^E_-9Rr9hv#teP'
        't$f<kJRk4(G>?0bOV)s%&%VUVS`3z0)jzYZIaIYmf{XCG0?P@sHE2Z7Lf;orHG)03N*l$bTG;SS`-Wa49cL6v8wyh1PVombVH(X8RkD};*<MN&B}A15zwcUv'
        'lv?=I>ZLuj)0P^uSRPcj2x%l(yu_?QI}dhh@YY!i<%>;n4{g)#v_a%Bo07N7^=y_z?HW_C`HFUuG}-Z3wioloUNcEUAnHuVPAy`|4RC5@QPQ&Th?F#9XFW#R'
        '-G6#nc%Jw?H4TA~)77vR4ky(bwo2?Im}uG_IRJQef0MbFgw1-rw+o<JImxajC7Z@<W|oS*ewT(tk!uJusX^elMJas?oLbqF^txxzn5|J1RtT}8&ACJk;rS@D'
        'FMWopxELdLH6NggF1t+xTIa7YOK94m`x?mzW3Ln28%n%gp|@*H4JD>z0-NnjXtDE6(y)kk4a*{Gh%~u@dv8l=Xkk~YjP^i}BOrOx{g?CaD%wh<X~Xy+@SWW$'
        'YHrJ8d+U?8_ma#=@?80|A&r^sG<~t}A`KZPX9s=MunOXapwnx9J~RkvwAs{ZpFOZ#fN3=%rf?#a*Dy&01#PQO)d7Z-V_@rONYfVzTVm(uO>6pWb|;><w>AYk'
        '^o(|KKG_9Nvxrp8M7=a5KV3sUiEPAQS=z8d(1uFqYb@GkQPoPFJ-^19RMg^9(+4uIwO4I+2Q%BdM7_Q3E|`0qqPcG**`@ew7dRWLNYap*cMZu-((*@aQ|%kp'
        'N1-7AZBLaMLfWz$g|s>+y&{p`^o`a)gB57i$Y8or`3*B-!+myIs$slyNn5y0_JU{&w;2U3Y86vqbW$185S`r^Mrtxs-3g%~I*)%)*FWlh_qm-IN%i6yptEK8'
        'o=>BuBa<(W`)>dTpJneIuhz?h<$5{zD*O8W@@Q4RxjSAR9Nsv7`O)3sN&nH^;mN_Oeld7C%w3DUllt~DKDYVod;HP$(dy)T@9gcrHN3h%{r2YM_FVn8p56GG'
        'ci-BaoP5rB{q*SO>TK`k^60RB1GqlBvAX=#Pgf_av*mhqu=jrbC~|Rhw0))Jdc8Wnw)x*FYzmPu&8`0dFbTQ('
    ),
    'instances/I009/009_medium_3.json': (
        'c-rk;+lpk_aeX)VABK9eK%MM}y<=bW3j#g(K`%xWrRu~q?i<xLgNzs$j|3x`v5`T;h(SUl7)c1EK?WP63-dE_SM@yU7rf$}%+5UfM4#9n;AUVdGtXsTV#Qi<'
        'Ip@27`!{dBb@5_<`{LqjZ+%xk;N#!p?|+#8#;2QS-+p#W7hhd|!TlGp|04BY$i@8mTZiv2zHxcIxYPCdU9QjXaD9ID>+>sL%lU_V{-K<IsOKNr`3DM%Pm3|o'
        'Vi2?#1ucd_i*e9mAhZ|>ErvpivG8Inyj&0N*YE3#)w{iU`}&{yL%z8<<l+ALv)jep|9`<p7F_@L?)1yW^Q)VyC;Qv|%{gG6<L`7_^4m-ODaq;cV|?at`uw(j'
        'e*OD9m-Ehj?X4)gaQb$_48E<q*N0v|dv^2i(bKEj{n_1L@9Wt&`0hLSe7fHB)j#8_2XPmUU%k7qg!Sol$NlNFYu4FpoLzRgKbv>OIy)L?w;lCohh4SKPUgsK'
        'e|Fp@>ufR3&bzjrH(6(AbKbE(JK1Yq%y}ED#@5-@9C=#L+Z=f_&gS*VA7B?va|y=zv@5IgtG(=G*;`!i`GaOpo-B(C>wUxcO@pOq&VOY!53+4^l+5v4^Ea2D'
        '#9Ti%=5NE*vb<!#ox&RiU>P4-BcL~oz_LFayfWVh@&*&IOc2AB{sLl~AX_H*AguS0Y_G#)dd&3}VpXDf0m}x7*AV108=U_*UgqNAqZhYVPp|ivPp)on9_a-x'
        '?tlEB|NF;(fAz2L-@pHdyN`bV>WlBa{Opsz{`teZ-+lJ-v+v*k^k42j`sK^dKfL?szwSTzKF9BHy#M)czWm95|K+{+aroW8eSZJrpWpr9M_<18r&nM6$6x>a'
        '$=#=az?Uz7_M^K`KX~=|FYZ78`0j`A-Tm~3^BunYSTA$;+h4!@;L|TZ`0(WyAHVvapWXlJPq^B}iHmfpm+GM(`Q`PqC(j>)7$3UKbo?$X&2^$6*;V0~S`&%V'
        'DlHt+L^FBEIkn0m#ZW?xi`AZ}M0U~w<<?Rxsim?!B26wjrASmV=U50gS{xx0l!R)<*+ik#5EhPUa{F-exl&0rltz+dVRn;i2aP1oOsz(YvvqT+^IW7#O94M}'
        'k>x<!G?f@*l|+d+mVUC66VAKHRYGo&8`a$M@(`L?p(bgVDHfx}x|}Y}tBS9KM2e+V{7;sL#A!)l3$?Y3<=_yOvzh#%U~8}`wWVAN{_2Jz)2dNm!ela4%)Ktx'
        'mF9(|5<<z?+|Wu)-68YJ3SmOE>2N}e-63_lN?@)8Bgok5Qo0GX+1D^Oh8r%>3Nv@c7G_Jy!ooFijFPD=51~nG;1W2hWUPM_ULL^{r(+P5uuVB+tW6pbU`Lc}'
        'BZ3SZ@#OQu3Kz6XOpJ9+Aqvd9l@&1HzDWdTk0bRcsw-sBP5{6di!i4WOKdA>K(JK&L|E4%jY_w$WgZKDtV|)p@^h530tfFX!}?(f!Z7_7SLlFa#)|7cr=r8|'
        'tv1a5m`Y16G^vzR5Cb1LhH-w5*kyQ**y<V}dJL>SOUjuG0G-wdQG<#tbA?&LXmSsLG#}Hls3kNQw_a}z65OjP=39f&P|l^UQG#QD=TbQ2z=Ho|4U>ea!*&~o'
        '7J`J{bn3vg+6;WjIV2#KWVI0!OrTP*4RCb{YfU`{rZtBCjz9@!BTbQC*EqqA;7|ib0%XIZ@<^z0#K|@<kbwy{uoEZ4OB_mqdoNM1M+QvbEg2jF2b6GAVgn`x'
        'py$*G+g-SIdzj~|z`JD_CA<SX=Ncuv3yMehF|MJ))YlY3)3m`-dYJ;mS}4J;!QLn+AGL1(jwq1=O9~m*P&43fq6AJ721yd(D_d+PN+jYAnFH1)C5a|V;6Dmn'
        'GFAu26$2!251<FQJeCxIel|c7v3zQkU{<VfKjJ(e!YyaYSe{y>#5F_&P6lKI*26Ys;x|A9&K(q6n4)f!1rZ7a^M|_vr?t|dal!~9A%RDP(WuMHomtHw!F3p>'
        '8^FU#vdzLs#hi13Y$z3ml}7^V6PIi$Bl0<dU3f$TRB1XZt1}9d3kYe=E0ZI_hDHc8cmY`}uDHu^^F&QuS-~1utWt4xj7;fARnZDBaR*mdxxw7AUAZ&jgDili'
        'OBiE@my(r%hS@+X>;eCvLqJo#7pM6c*j~f=wdDqIk%1T5DX&9X01yp&r>*hQb`_H?Ig3DhL9dvkk|+S-aIEn3u_ufJsYr!J;S`{+usm#%N`OluWl9LNl-GcP'
        '699cFF&C-@t8D@%!mB}x!VjlTLQq@hrH&i|AzamC>JCZF20k!{TmffX8g9mrT5$(oC=f4@7s^(xjHHZ?_}GpM$QMZLlSA~tkPHOP06`$Z6;@YqV|d48Fv@at'
        'Y#}6psDr>?RTz{QvI|>=n?y{ZHp#LE2yCEeyb<Ag0fSf#fJ7Xl@dl&?lvU_0@*oKS#0Un2GlN%*20m~Z7;O=C&IPy32A=?n2$B-Kt}Z#O!vKgHe}L~*VSqug'
        '7yv=c2fxS#@POq&l^OtnL}5sr1WgN1l(JZq65ykt@Ng$=Z!QKx;L30T$g;)-cw=5;1dCh)SI{K3fnfHg?9zA+RxVQv*on6pG8hgvN-?2yS-TM*K!dTW{)L-@'
        'qD*ZhQF_G8cBD*x#K68<iY`ASA0T4jYK~TP69gLquLb&Uh741m1l<b8ROU8Ov#HeD?8h~VZ>oP=&HbK-1NB6e>P6!xOrsd6K>z{2i<`kTK#0AQ=EHRWD*-=)'
        ';jpF#t<;?c1wfUC^PI(?6*Vuw8^3{a!S+Txui~=7gkj8BoXEil==B)53-tm50osQLhfoD-CIVR4hycgk4A6vK32>P}Xj9HjCb7VGS0ymW6F9GAMfAWfNRE@H'
        'UaF8uGf7I*z=_%vJ+3h$>X?GS4q^My#7Rc#11F-{N*<9PL$ez{L{~8-modbJM>arpfD9s2>{5Xw=FmIJL*$}c$$A{(|7sFV#`N{~RtT_QlW20#L{h+>E1@-;'
        'Xat&7SwuB!6q9MNP>?)8O;hDtOs0Vap8d0#CNmfmLLcfm)L=6W9GNB>7-K@5R7|Exn3S##JSSE@T4^v9YnXM?^iU|a7Q^1cA*mK>(Mp41;?S|cH(Ujxpd6DK'
        'yD(r0k(vT1v<vHwL=!=-plGN!;5f4d8ipkojqc$B6^0{au~US<l}{x<tHi#ej(!x8Tp1-kXJj8E#emiv!9beP6c<B+tA4V8vzgU70B1S|b4U}mlL;JXlL{||'
        '<$~7hLBYp3TtiZbJ<-%bHGzZG4h3>Y#dYod-67_OLq*&Rp$6wmv6{dMW|)sTK#1lBOJBuM#kcXJC=-Y}kPx(kYO`cwh2V*xbTm(>LU4_hDHsEDFtn|JTRU%a'
        '4D^HOmV-Dzj0hIiVBuW_%|k6k6}|{nM~c8_*|0ZP7Rb%6vYT0oZY-VLU_yL6W|t_64~c3Z>5v%%^}?fY0Ll?SBr`KM!9&#Tseem$W=u2mh)bbypirWnKZfH1'
        '{Qv+k(`4t5CBj=Ym23%4KbkO+X}I_ma=0}yQ)5~}Nx&M|KT^+k2heC53CPAKH;B7p@(XkYBAKLNQx>DlqDhVdO$Tj{c)S*2D>;Th29Z5T8bj)t^&rZ?1vROB'
        '2OOFSn51*kI1d}viC&&dSok@@5CBdbA#tSb;glKMEVTK>2KF<p(N8WVKfD$<l*qnxDn3b6A0W*t;)XfXzWir_1_Bx@kfIjpT3wYK+2V7fEQxRkv1NnkNA#iT'
        '6e~a0GrGks8gC~pj}oAlsu-dyYAnr3E3KlrJtO+Zl0ozlFfNezT!In)!<NBDPz4dntz;|uhnf;CC1v<$O1(5V1pf$g!{l%f+_z%TjK=<$5!f3mgUK1F(X2;q'
        'fQwdc0*rR7-RHzJo7HE(0LOmyA^Hi|<foj(kFT>IPZVD{Ri8E507ilZu44)k)&;t28L@Y0Mgm|33X5%Uj205$?J87iwkrCpRrH8B6-TPcSEE{quv`Nbj0Wxq'
        'v?NAi8CpiSw`ojG2u6#MS=Qt;qKwc=YXNZY6UPVSh}QTt#6py2u?=M)M{@`a7h9x{?~e*Cs9=OeibjP-y)tPw8YHZa5!-BJ%@m?pvudKTjArPE8r@FF*=)-2'
        '%hK%E<f31ONNyrl{G?O%gY4pm6V;beZGbq!07k5~37SPWtSVOR(g2ea8(Dx}(<V!$?X>RRR5)eQ9F3*Y5Fsk3YRy{`TQ&Y(_!g6IgyD(`;s_j=tO_QSQ9|5~'
        '5hblTL>n{-)&WV0)vsn)gBxj6PQd2kh)71V89E%ch(&KPX$Fo>)Ict(=FhBhoyXcc&-iAmPsx`x16Ati7v_>*n-D(_oBg~~@gwZ&M;C2CON9a2ARi%CQ^f%`'
        '@Yq@pgC!FF6N_!&8c5S!O%U*=V3qxMqy<a>1|d3vTdPU~PXu?Vt`pD#2-zeXmCsOoT7;3-Wvl2=DvoLcus7^(Syfe!z`@P|?FgkccB_7shAp91tENV<s37Ig'
        'SKSZ5DZ04@R)jl(d4~F$Pi2~|?mfSGiQUc(zgC_6YMr>1iR>q0i=T3;ez@HRf{QSqqiBFL*awK!SaIMQ(eY{SWGc5eBe+qS5LitMh$x{}u~4HG&8aO-E9bS('
        'hLmH=B*b$7yQ&~5$<k<=wUR1Y?o%0VwO%6XfUP0M1-KAkmSVvMm}-o@gHsUjpamQFXPJt9g<G~z133?=pR|sJb*D;0-TbGtz-C9Q-_OT>H&gT*I0j1C;@0c3'
        'U!5p^9=7^9s5TIBhk@XN280w3&_)~piPdy*Ku*@!RD(UD!mFN`JTQ?1awghkkS0gyby*`v;7K&_gwMf}F_W1W0E|lsQRA1`ch?-l8~CE4DIx%{_QK?#)ZmPy'
        'K_he3@&rdSHGr^g%KpIH3QS?>NtRQMbF<ak?{j6h%P;zUP08=<7^q`sziL;k`b71!v27st6b8a<azhFpkWX=dEYbihtY(X23Qc?NA(%<S<`okj#97r4A4?1`'
        'g0(htXqw^)Q%)ETSS+lRUBq(0XJSQg85=59!wAyW5^z>BwV66(AQr~eR`xX`WvayHj73MJ4cDB8p4mD>%GMJPez!Nf&92ey?n{1qllaXX1EuTYmh7rupJ;wI'
        'HVovQXdudFKca{O@@X`k<^ja&xHx74u+&peCiqQCu^x&6AeyFYLG2)JF#{T`7It5g3B~N7nQ}B0{<w%%FQWw-)+{)%t2Itc^9`ARDGjbo(eq*qJ*Rle1Z+M7'
        '<UanuZufU|+g+2}?k8?<Q+69U1`62Kt=6@H+C&)0!qPy_i3bAgI1o*w0o^16e35;0Sj`s0T>*Iq6H>Aas;xsRCT6Uj8LgfoK4EoH&`DNDbJ9IaNxPc!<WYwn'
        '#ywHX=3{Wf`LeAiAfngvo&1(p@f-ZI+s;({{TirQH@`v`{89wDc~>4tF~xy+I{A@<_<||>^f0izWVKoxc?Hfwv!&WLg^)d4T>u0Jh=4@Z7Gg%DHM8v^0zq&('
        '!%5+oWQsBEcmc&SvvxD*p{LJ}h;g0@CI5jq|9PNjJOh#Zo^NqGT(eIV#cyM(ZqtTeqMpfQvlcgV$!6t&*w3-fRI;5=nyF+vcAlwZGiI2XWK$s>8fUf$Vdj->'
        'Jdo8}aje52XoedAlVfjcwVsnH`kV|x-mHz1F%+xkKOz=Z4IXizcHIoUW8v&cnT_Y7$$cc$eI72lPXs0R0SIy1y|dffTKtZ_>NGGlw^@S*s?x8O*G3VJ*ey34'
        '9x2;OtsZsPRuYNCkDgyYr@Rp?ye`IA!O9jJP#eI4)kAS?C&N&{5g5K|#+c01F#`D%BTpn>C=I<u<cN^X*8+?@5$!$?8oejtlK=dV_>Vhezqz~kEv?mU;%jch'
        '(m{7^G-i-rg(i0EZ4|xQ!UPc~hf3lmkB-^njZpb@XulCBOmNv&M#qHM7A=GUV3_ZlIF={jA%S(6nYM70p;zV{(Xx6)h9$a|F9$G0SNCYN(XiY<9lFBH>RC8T'
        'fpt&*tl+YK&cS#<rt9uD;`y$hb*;cwy?X|$th$s8R$29A7$R&{el|qds@P`m%BrYf@X9KkYVgV`dt^OS)`iZd4C{ggtLeX&N(OFLWMMub(?Mhnqj2`Jt;4IL'
        '&R#xv`DA~4_3-NU>g?TvFRrg1@AdUePxcQVz5V3%`<Wg+J-nak(bI?f>Fs1+JwM~}sTv_KznflexO}zX<NedW`^M$<SI&<<eEoI(^0dX%yC%<k;B?G4rxRoM'
        ')~grK9>24{xqRp9@gsd*)a}jN`{PglxPQ98xw_pyy!^JlI_u)`<I|L`Zg2Nbo=>kToyxdans@&Xp6M4C'
    ),
    'instances/I010/010_small_1.json': (
        'c-pm>-D=!c5XbKeeFvkf21+?IXU<n%A<&Cn<fbW$vMb8c{V=<VNeKqm4Y(<8Ng>9;B*X<LrO=udT1uMWmuYv`zRD|fB<+VJ54*Z4hP7rib2R6t{~4Y0;QjZu'
        'wxV&8j-#7f4>E(zPx$)N;+n0|@a`~$=)<Z5qr(1d?vFlhwJT}ua!MP^hAtaaHcZ*DWy95<cdPQWbab!%MLpzpC8U#V57Y9H|5Jh4zuo*sv>lJ)ev&4mGTm*y'
        'wu=(eR(8v%mEB{TO7=aracS?gikaTr(&nR*H-9JW^($w4I2?7lgE&n}PhWB<dDwTKZM96zU0)Wig=e<{PRh1;JsnWWM=_tw^?Y<vz83SfzMfA;$|o`32+ucO'
        '$~R&@()D~N&fkjpAk=TQl<(wxcRgRzGQYT33=?&_<1`+$lU6@YN8N0M=uR|y^83Gke}DPy{%rsC^ys(Ci?1hVC-2@KPJca{oIRX9`)YRda&mq+J^EvI^3dIP'
        'vll;KJ^k~ay?qXzes?~5@?!eU<Ey<lmlr?0dwViHea+6v^T*TEgUj<DXXnS$M|;y}kBafHj<Z3gzx*^gIK4VJoLn4V{`GwJ>J5)}CyG|eR#|D4wOg;f)gJb@'
        'd%Vm#8+E?$)wG@~I-?CnS<n`Y_Rdv!=AvamAUSWWQ$|}=i_mi!d8HAJ1C2nwvM6%pu_{8)fT&1o;}qITh$%vh4`i+OM2Y|^5w<9nG&=Mih_nJz9mExH-z(rL'
        '84HdA$2VEaD?)2&fB>-|glHX?<5h4*1+-pZM4ACOYj^^|ITHj%#CL<SiVNp3EiwXy0LTS;Gz>z3<dj45;5{i#&ISRJQObt^0mzU;=bALE6{K}~fCfBJ;8-w1'
        'uv%-CQ}WD<1W1}?h9MCDdBwz>Kq&+0eO4W-Kp7G!F(H;3KLrff0G<R)tTdJp*WrR@<Y<~S<`SoMs{%HQ0vj;V0?UFE8p9g4WI4+MI*Ai{%GAcojwu+D)Py$V'
        'dQu!ij!+AnfbUuI{2(65*(RT#6{WR}0XDA-Y@iC=fCvdB&HRI+c<KtB(mcVSL^&aHaSr$g_;o8IU?Q%L2oxw!ygF@@&uod)n(hdjdjoD>7<#iNr~wcofGi*Z'
        'A#i6<+?b33AH?=;S>wh7w<XjXnrtOX?R(w#0XBC>Y|t8XgJnStG+{O)u>#3?XA0=ZSSDnx@;;a*Tc#DK`bSdWRR2UsovGd)1x~frAW^EV3TXk>L?N}QIuHSx'
        's_zR+r<N8US>jHd#-&5cxE=SBY$rDE$GzTiC)ORzcVgW^C&@OEi+YNL)_`5E>dMbV)e}iC8GOLU#~Y>Kx%bwM(wOrTov()6&O&@`cRL>Tc9KzRC+>B#O(CC|'
        'lEtmhlR+}#Ls6%7H`^mey<UGgoj6UC{&s#A&Q}{#+5Ha(JO`c'
    ),
    'instances/I011/011_small_2.json': (
        'c-pm>-;3N-6vy8M|A!?{3L^LSkNyh<AAIPGm5|N^8O;1(CS59JVO<MrWt9qDwk$1OVOtS&QBb6|>_4NE%s%yB@Z4l)lAAdsLGWpE&YbVPH=ldX&AIpAeP?GU'
        'Sj6cfxUqBJ8DM@4&!3dfV9lp@rYQ|R@Et5D?N6`$!AIf1lMU*U0jnFlZiu=e>xQZux;fuXZ?<%Pckp>L<dzpQjAzrdKIH$jK=-p({1MEec{GmGcwVPFgJ-#3'
        'Vj8-?1gY!<Y*w@HI(rkp8<uZ+V~5KRN#!l}1iYql4yM!ja5Rb1xHkKSL(K!edtj4|v~Yb<y4IdO4;-eJ+iHfX8LH;nYK^Hms#e=-iKzvu*4t`|sU@mr+iHQS'
        '6{@D&YK5sasutU7vr(51>p_CyXpu&fK^%^wbUt$W;C7Hd{_UT?zFU2BkRQCtj(=TUeziP5ef#Dp`{jIj{vdz)Wq$l(d2y5-|DK;d(D!uy{HLoYfBe0F0KwU}'
        '7y0Ao+1HP*_Fu0qzkmDYG&_3*&gHX5+1cUh;)nd=Bzw4@J$+b?e|6#p$$tKEd3bhpc(lAcS^fDefB70lyB!2oE)%yjuUeaH4+qonEP=urc4qe4*U0W7hapM0'
        'kyHsoH044P4`-36kQ|CitvMyqC~k@ILU<WsC}F}XEiF+>`lE<41ZE%#0;z!j?bS+=SFo2tGs>lv!dff+c~qGg#4xRx<b+wnsP#g0x%*ZKrl}<`hNY@c^;U#h'
        'X;1_r>z0*-I8}^ktrVfkaBVR}jBy2stkwWPn?_8@2qL7ElxZnoGmJ$bNhOt$0`@~##tp*A$JpzPsu;DVL+_*_7^Aj#yUrp;DWsZ|#4-S7FhUK|2%&b+B_k@R'
        'aM`FB*PK|@=P0g0YAXoZBO_Qh5srW?DGAEl{=g0^>L$=wvH3Ar9zh8aYNablrj0}(HP@&5d~#}(+Rg;pW2;zqQt%!`1VXZ;Bn|Anq%f}$k|U5>H(Fx_WBYtq'
        'D@JXHBJEBR)?E|4Gap133yA>iUuun4?9)0_d|E#VwDUk@JyyxP%RzJ}gX}SrLO5cTX8SZq6{E&C5kb`WA|QyG=V6cY8%v^QG5n`CpaBEHMVdWe?M@QHg(MnA'
        'X;izCECx{$yRK_7j*?{4b&V$1UDs$bj9tUHCQ}N+3AnWHDsDXfeItn{@4@Bp{aWy~_onkz4RCQ^Gk(Y|7h)Qn>|&bi#`ADDN=B{$gd0)3{_C@N63^kvGYs#z'
        'b~s3q@#b}+G>ylz;-*`)_dsRuUyPptod'
    ),
    'solutions/I001/001_04_sample_instance.json': (
        'c-pO2OOM<{5WYvse`w8lGU@jN?wq+Z$m(u)&pPqgR@>fWh&TWjA|68GiVz_OI3OX;2=QmwBtL_)Ju@C}9v6^ywcYLNs;|EKs(PQ?y@SxI?QGY#tM||<2HO^{'
        '3|UooS(EDPP-S(~6?<E*)}w9h9t7VN*CD&MWgp;@z-*(nB!(EF1vPpybfN7sSNBy8HdSAi)A7zWi+$aMWV@oShWH;1M+iNc{!GYHHvr2+Q+E@D@k1Eht~|Lo'
        '>r(F@&R)hdFK2^cOP5=<+_L4CuTHy<=P0Rmb$2_8c$1~C+rf}?z2Qa}Dwx7rVtEU3miH3_qb=P?EF@)IQLP!f6?bWS%kO0R>H4iCF4#IUc$?TWiEm2z_2h)u'
        'FoUU-LMtf^(eFs^9k#C}hmXk&f2OEMe{BePmg>F>a}AbB4AnR<<-DZxQq4;?FZsMY6LoZb0Rv=T<R_R%l2?sw+c5A6Aj9cuNU2WkC2tqqlY+1J4WyC3wS_Lb'
        'BlFNn1L5@asrB%2sGu!Nbhblzy|+cx-XH4Iu91fpPIed8$Q6}M2h@fV5QH2(zJEXigfa~G)(9xw)kU>KW6!QpEbB+e+0s@XZVy4)-nF5FOI0-{QFP#;?^<+S'
        'SX5U5`LYHUkiP;1Ycw*4Qt0|rjRa20T<t@5Rgc>HpdX;8Vh7MlaMgD8J|uwHt<hNGd$CAuhv+?+L8vMF7L~QPi*yf_-4`CgtlA~J-$MfLL(H~I#hB%6*#?{Z'
        '736s;0V-P5H}HMR7&0gio8y#AKz6Yo=*1h1xt5YiB8kSF7&DasI-rWhu1}!H!8R+4ebIqF;XEIz&LqZ@WhiX}#GJlmzE3GsT?W7DaEbx_KrqIXFv6fe&M_br'
        'ptH;7T4jLlLVHC8GRoR3ONAV}Jcp4$h_uAyObD)X3NEG5AzIC(RK^kGDJ2|~COn}b7Z?kttdSnN>n!~)Jic&ibE=%jCR!=6;n8v(mFJp9ZgNRQo@*Q=XPk0@'
        '9S_!%oKYH$x0G`?_gPz)pveo*GI|k>bJPqVy&=j*DTLL6a3-X6mQdI`?;KNHGU5nP3_EKCkzTs9=M=7s@aV#`h)hI*EhCr^@Wh#S+|fv#%_TD=#~SFC(0NWP'
        '!?`ljN-C{#fnY1cJP_(U%zo$5`r?nzU;Xm@pFf|!{OPmp_SN6ty?XZb%Wr?b`T2|O_U5neZ=Qbh^68f^e)w&>{SXtSw%ZrKKD+txtLfTyi$ylEv1tzfClmi2'
        '*&Y%uvsr%a5uuG#;1J=pG0+Ii$XshKG!&jw=@ro)kZP%&<x+|0q>V&r4i^*`N~qQHkpflOrdy~X25z*BOhyr{BcNJmwV_IAOEA<-MLY=Dfj1bJAXvi%&l#K='
        '5u%!>{IQ2Ke--@0MF`Jh0B|^Hk7IC>QU<JtoKSdmrL<VFJaDX)v&!OtE%zb>%@hzt0m|GV@9g`*;3@?>o}TA+1qvPir7Av|CVQPS3-j;L6+R1(15DKEZMl3('
        'B23C`=*QDM&nB%8*<4oo{$gNErke*X_?wkH8w|u`Z+^O#6Kk4L5{SYY>aK-kN}Mx-8Cbg_J4$A7x_tB|+~=@++cYqyGeB3w;v9N>A@1IRpML?^Ara&'
    ),
    'solutions/I002/002_large_3.json': (
        'c-pO5%Z}^D5#1Z`KM-1vdHelH_E~2i1w=R5oS{vT0!fYU#PGuQ#)cEafVV*q$BSeUAjmoh@-w-Q&qz@mjfxyiOEb>J6-I1US67{`I#u2J?86U|WYrID*!8Pl'
        'B&#yGzVda*ns&&xU3(jvtlbXP#?`B<y=?104*5{shV0hWy8x3YQP!lyQc8rRl5#ys`p^%VZ+A@rLd~wOr{Qb2ojteP(7B;%o6&&Zj6+HC+4N^Jts6$mim+{m'
        '$%g%luvfdvl}3X@x63~n)%^B2*0sJJ7Grtak3(9L)G%$7VM21t)k0HN>?YIVvilXVESX+?e)Xg`bF&Y=2zttw!^mj2MAP=qeEzJ-{F$58;qeqCSX7w#RK-qB'
        'Js?MU$|Yr-OJd-oBgiSsQbvt5Oj5!*5fS7b={=9+473B1QocMYD7UcFRuMuuqf&}kSj2>15*IVWAL4?Xiwmw6alsaGu#6jVd0f~<T<}<2aFG(txl&APMzoA&'
        '6r-sml5+|l%><9d#ZvDDaY0VSg*u0%SR%Phi{<lDo?MQsj38+gODQ8(QelZwnnjQ_f~SNDB{Wfj3!IIQkbI=~f|yjNcvqZ7l0}ht>@w3lHJpN3(nxERjwN19'
        '_(g;)P9@%XCl`sO=;C>iJ<?tr9^6L419mPoLMzUMrGSNr5%ANpkC0MQq*iOih|!ubWiCjxQ^={al%?bX8T!m{;m~y`pbe=kC)NlXfgmFLqF_12E&Oct7W|nm'
        'QZ0ZZDPe?KYhmkRmFQ{Nm$=AJl~tzCxoDo7^Ms~j{!)lcMiul4v7C<xzr;s&stKd~oR4%-0_d{oS`=S(dCJcxG7&Ac2C`ak1udzSCKmnBv!+x*T2o1gqS{6)'
        '?Og476lZ`vpm>%!7eu+hj4sM5TVTvCZ)_Qjp~zTD#()yi7|LQO0v)D=GsCTgR3j$Z$1c=ffa1yea~8x!`QeKQqV#f@R0JlWp@%2j3dIfdxhh6P5!pvL0VAhs'
        'JQ!$Zfwly_q_H~zlsyO30w=b>iC^Be@mSXerxrK~Yb&|n+)$-rElf=K5mJ&UI7M+K1e1oqIqE!6_7sEvoP!b7sUFKGhYnmz8?8o9%f5)IPaTWo*;A2NWP^Qf'
        'iy;7XCa7T6!cK`;6CRO$(LwMOsj_n(vqif}<>mPwJMTk$rh-7}1yX}^Lv-sSvX6k^3|dn-?OO|_2}%^b;J`ma;U1dh?a(tL+iEhlhh}Vif#IXYG$Q-tK97H<'
        'RqyrnArx8H?uKyOhPe~?iU?oM;5#6E|AX&-_V+$VJq+ogXs$%^3XLOqj@J@Mk45^C4FcI9uug0b{*GnvTx6R>G6LDAusz65g?v=VPL94y^j#o53a^XxVB3(t'
        '9LXTJ7%~S*QzSz1Zeg#G7GxO3YLEyT#WRs|hV4RADb|kd#Vg^Z@HU{RLlPJm>>dIY;m&aUVPo(<A#pTJ@i@ld_<c$ylz6wUu8Koq-t)?8>-s*73<7Bx4pT$d'
        'wOx;y0^NFdA#XQZNZjJ-t8aX(o#pMW*;miQVP)0l@OES^SJ%mdU{bUjS2g{sk(2tXByVrw&2_j+eAT$_F6l!JHiRO1{pv0mji|#o?<xTrxo)fGI@w>gUnOPT'
        'ewuh!yC#R(<0Ade_hEoZO|y5S8bHHt=#$&ZC2bRuylw%9B)<U*u97`=Nf(A)*X$vj=y<gW!%e&A+h6TQ)4S>#OshdvKeU_Bfr-OavZu9=%Bt&!gniU*hh$st'
        '`lN1iH*@!{ahobnwq1MOxy=R~_$92_4_&qQ@+jE{*X1|h=V23)s!w)Xct3dz9@KZ~{qGYUpj~Z7cnO?&BvTT4P|c}Shl>v&{idw0cO6jhD4NyPrW$~fVZ0c('
        'ohw2n$xyp3;Bt7E<-4v6&5*&TyE`laCEt$!q!IVM?zjT@0ay;%aicOY4TWCSKon*DjblJ?<4-SC6fP8^P@MUa2NN7KPy|>}x`GB%ih>uAk-!!~nSz%-Xki2i'
        'ISU1K$4ni<Yoyi{O#7VJ(kVr(D4j5+hI+zEVGG4%Q5X`&TSF!!@glgK7M!ut=8g&Bk15@^H3THmtjb)L)_Z0l2|^CF+m%X6XCxgjTAX(j(3d{<o@;=HdT0tc'
        '@y<%Ba^)X1cj2}QpCZk&<g%2+aY`s`oD)3v!n2Zj2k2N@Kxe@zoKUGZ+6tkqa*8RZeW1jta3qAb2uHogX5#HXzkL7KpZ@!=pWglXi}m{bf4+bJ<L}>n_m4M!'
        '`D(p>^Y0(teDjBQ-+cY{kAGjUe@&>?>-F2e{rKij-%iukYa+7=jdXkW|3u>FTebm*>+BeQ{k?^*WRiqZ0bg0mxK)KQa5N3$aYE&q8Yl-GPW;{prDf@rE2%aD'
        'CTJlwbR6@x45G?yhgmd~L0F?ou1Z-tPfaMjGnQ#-9EHOm)g`f>S`XUbq?d<ag@lNPQ7c2KkHmeSz*&A1@=s<<<f05<90?{TW$=nI4yZ%$GdOZ8<%s4*5X5Nj'
        'v?GByk;@Pa*8mi=s3ym=eiXRrg4>TCy7*NC5xV~+wEEq|>ur}gAiukz%Cqn~0G&>y1y_<1Xfhk~@j&L;6ziimc&A^@2xAgWKkh-_F_Mo0BQV+N$~EV!Jww69'
        '8>-33P+S`JP=$a1TVG}O5i{zXm%PdBhgCOjy9J8Qz__Zc9#-C0hYvr1|NjGH@$>i'
    ),
    'solutions/I003/003_sample_medium_1_instance.json': (
        'c-pO3OONA35WcUp|G~;Ro9*`l?wq+3WOcW@Gv0OV$aZFTKpcPzD;`4PiV({l;DCfUBgCI!cK2scwkL7N$z%pW=8<;0x*lJDT~+<@!v{$+Yg*H8o7p?bEO^u8'
        'w(x0Lwdtm=E`6C+n>JsYVm9w(EBnN|Hox@gr75-^77>KlLJG_g;Z#c`$slQc)26oCmKg|@+oBkzS7vkYTy1=9+Po?|2R`VglH}vzYjCY@JI^w|soKGZ{)O+='
        '&KxGuWLt0D(@{-7=Li}lx@RmW&tme-XS>G_N7Z#@t9Ggy)5%hHYN@N5ZY3jlLEuBNRFokl=*00f+YU%{!k8>D6G|b*IF(q@i7N-fN16xOPv*D6d5GH{OneH='
        'Qz#sVCk6Pxv_g_<uB7H?qB|pd6dbxoEciq$>@HsD!@ZlZVnT|4!HEgo)HzBZzTi|)Mv>Ht>2rj*RrClks^|h~C9o1wBP}Vr8$xyhL4xmsa7zEfM>;`*Ob{pc'
        '2bGXBD8l(zNR2U*7(oIO_zaAk;supJIrxVO65<SwM|$suk(^>8QFq~pC&*wmL23dt5%))qO_s`YeB@+-FqJ}cNat9{bA+UDh%q5TQjDaO=NNgU_Z~>9V<e|F'
        ';B>k_3(axN7~=(;5d=SwJ|W|hGeMsdzBO}oUxVEng^l-FT36fFkIo+k7gw#gV#U>}uT<lhMPnL`Ni@dMIMT1ip&o~k(a2_GGO`#OjAkPnB+^VGB_#5X#QsI{'
        'IC79grby%giF_oH>m**g9}Zwg8w1Tup6xd7hL5w2X&T=#54O$kmioG`>L%t=)DzX-RqG9GY<7EN6!$!-gZ`*v;Vuu&8V4^svYVnv_Hs#9txaAwk2}&f^Ta`C'
        'R-2WdCpIrleU&u602h3gJb!$ZbUqZmTQ^UDWvePLS4rQA&67}6&k}12Q#x4P8ELk*@hvPW%RY*{1r6J_NiK7fRHaW`Q2`8zy8sX7Ne^98`*vHGJ%Yn2o~?a*'
        'QT504y=~`uov*;P0#r3^we~f**v^xl^^ZbcH*G>5L2H?8ifxk=l`{w7UX^B@y98R$Rc+R52;g0?*|c@uM>$G1-qh{_;@s^)k~hhA1Mi23A%fy+anrok0Cv9a'
        ';6)2ext5T=Fe6IQp}m5fP=<W9t>Jujf@zVj^A^r4%xB%6Q-RPR=?k*~RCe!Dx2<bmwkiD8S2qR(VN`1P5a{42-<yCi0LnHU_bCO>BI4yGa42mq4B?_f)N_$}'
        'YODcDS?-n2RIn)1UOBBL=9UShF;YsJj37#kuvlh-x*!lk5${|7JW>n7(mJGr5wM;G!&H!tDH52@1mRhxkQa<H!Z@<b8;3JWNYKs@#_V_!o2mdlMw&%%JZNi)'
        '7Fv0yu{1$&ZWPCiasiQG0?*c2OC=K&TZ|#CS_1__IAQmiYk!&hXOU(eC=VPNC^{H}CPtlQmIPuA1gvp}6sA}}_hX^TGbXh#f(Rq6$H)jjW`ip8qu#Luz5e~P'
        'w?Du7`;S*|e*AQ~eEZk8Z(n}(=9}NHfBJm6y#DjM>la_YdGW>T?|)q`-$z)=<?{6}FRy?2a#*%pBAyOtEH+pFCldeNvo!=<q$B;B8xKt&9C=`h=$WcTrWE4}'
        'Hl7jT;OYUjg+i^fh6%}o6(&IKW3WInF8QvX*cEeNmD#ihYzQ8DeG#Y#JQ$0W57sD6Bv+>EtgsA7TdXZ;(^xz2HRCL!Fsr!_a-{Fg`Ayx0cTW#YI2JrOhu}n@'
        ';H`km5TNceOqe7>7`SO<9<D~x8flP6hB@xNf^#V)(NV!Tf9yMfi`tuhcAw5mU}%3!&OaKmdR3<ea^F>(yVO7TkWGie64#LcSu*X;<1Uw{1J}D~;+=kckT3?('
        '#ghi~jZ7W|I$+Y%b?Y!;^(l%{4!6ZFL&1##lGN@VHiHyc**v|WOsDj);thW9&92R611UNM@A8oEP50H|;RE>n2jQVC1O'
    ),
    'solutions/I004/004_small_3.json': (
        'c-pO2%Z?m16x~P4KUlr)^!WXNJ!|$fD%q~<nM$gwTJ@M@h*$s{A|66wix43TSRf(R2=OyalF#5)Rd-i)NWuc78BN)~zCQQ(+~awC_YNVew)0)zuHGT51imdo'
        '30YNl*}kc-p~~ugSL}SbT92`HxDT-_t|7bjWe>QC3BfkbYU>mgoGK%y$N+7Zg}SeD466FFoTe}R{%l<Dq48Z&R|9|#hABcGPk$z8O*bIRVPAI>hH(MLw5uo<'
        'b6wNN2Sb(*=eed1b@$3#tlMFVOS92bQ6r6UmMW!RNtNaO1npmf$1|3}bXxj&{l;?6a35-UwZv07$C&}ToCAiTIv<+zp<W$FuVZ8x$<H^k*KIt|#;BDWVVUKW'
        'E6x?OZ=vmN!T+GmIk(}|aYq?d97#UVIQ*G#91ds!@~o-*4(2+}>01!IC~he1^eN|0HGi7<Q=dMk)C(A>{USfYK3wl=@7orJn?#Us+zL%oH|<h@ixz4i*1J8H'
        'k-xc*mMxM+Y^PDW$E7yn;vgPhmgE#i@_Ofss=XMltX-3cjokQ4Sd&mxzPTYSln4QG^627*3>Zon_N@tWdRZ6MB^eucO;TAuB*B-yinx0?r0qis9d4?sv5KO@'
        '41L#<>%x<|0usv_X&~_m5v<8b9ciHJn`&fmYKqkkx~qDW{d@fYy(umcT8XLJuHHd|5W6)Q@AzISnzkeS9y$@(mwijhI{LG6Zz{hlB0<NxZ2WGA1-y%Awp~+<'
        'RnCzu_$FRqoyR*MMN9fUu1^(X1?A1=;B^g>UF-&W>4s7z)X@2cTPB@k2bV)0QgPWgD99l;D~nyxp+IpyAFf?!N~cID{T_)qu4S=r8mPJqf18`*8B#IaK&fNY'
        'S*}iJU@1svm(6#TA-aY5iVAg<wO5`iJ+SJO(_Bg#m9)VFqecsx$J~Svlyy88+-VO^1QTi0LSftGK?4^Ef{J+3eg}^hX?@O3h}0#oHFYw1X_JZ4@+4iZxyo}('
        'K}#XIR5VENk>N=^x#$s1n47Y#OVs2dvrbVZ7Xrd^7NTRuC#{sXib<ig51w%xhZuq|QVSLsGlB;1kg}-5DRTqY1w342R!OL&s27YfhMA;@K?a_9@VOR_<<v64'
        'wACzF<D@i5jON;#fV6oHvm?|w%z0;5fBxI2FMoRW*YD3>{P4+k`|{6kUOxTu#n->y{`lE;d;7<?w@<!$@#OR8-~F=PzE7Dk+wJq8pWc4|#k6g^r7D})*z9lq'
        'PbU65vK<y&X0!a-145s;qL4JzXxUsiom(rF#fz6*N5gDHr08V9OKnsN+9zhL#0^F&qs;33eMD9HeRrmY1QM+<37u5(fmukwqiT(^o>9Crlc)>K1<dA{ivUh4'
        'nG2kC3X+)}|Iou(yn^`P?1(56AUFy((gZ<sE|7J|89wz~Yfp{HK~igiH=Y9ZGAaNo3=+i=%G@Du?fW6%ssTUFo_xDPg^vGN6(3E`UN@OX|GVjmn871JN1Yy*'
        '<y(@_DYKy;kA9v_S|6%e-t@(pVN9W$`z_|1l{^Ow#AL63yUrbJ@+edqHx4ZdMQD^Z$6)lpIuzMKGDFhyS8u|7I(Fyxd$j2c(G{sU9X-AfckkfO-x(+p*Z'
    ),
    'solutions/I005/005_large_1.json': (
        'c-qxjOOND85x%dq|G}zrZ%sZUGvUseJB6&Yo$mIo%P!fj-f31GfD0=gLgI=L%O2o>gg7I_pJ5(9gRtFI4!f&eh2X;UjM|UP_#(diA~MqR)u*3C(WdQucWgJ`'
        'i8gugZIP5AuIes6H1%Vs;`-1PdtYwuhOu?>c}TnBF~pC)JO-SkrITAF7%%}2m>tI@q3z<NK2{kHsg7kiKEC&d*?oNojqi%O>fwLTKZ>HS#$TgjP1pOCg+twq'
        '9t<zSV0M#Q@~mr)=@*lg;aRGt0sXC>-@^RXY)*GSoXj?LQg=(UVm?t`nwZvYKTiv}6-bLzOc<-JTzDL3$B}{cv4b14u}o|&V?s!0g=Ju19Q)(DS6Q6Vb)t}~'
        'YaF_Hu$(XM#m%&FwwSs`oOF8YB)7t8;jGrMLR>FF#+*||GGnEK72;mlz0TW=qZ4sLTqBMz<i;0z<92cHZfDZWrwYC%LBqG)2x)<X;+(H3kjpIy3BaV$y{Og{'
        'xG;O2#~EcO9u2$3qtL6oTnJd&EfyrqB8KT<m|BbY^|3D^X4gZUMRN)f^tBLSAq7~hFTl;x0JoM@2DTckRzf-DaP8KT>h-ZNlS-Q{mx4(pwRWI{xlYxLl@nF^'
        'YDtGh@r6Y_f<=+hw`UbBwhLG<?0oC2!XM_W)NC!SlyO_`H2xrw)=9ahvKNN0Q>iaicFnI*sTT!GFSkp%xWB#B>xF<d+)Sl%?mwaOW+u_@4NUS2Oe(nAXDl{J'
        'wa906dvBrH|4IJNSUFR5wVJDi$kak)>UNQ-g?`oAE+|26wa_4((Ha%8+D{-IiaTixSb<H}n#f+*y@9z)n}l%Jn3D^U$wfaQ_07!5g+8UZCORPnSSF=Ypv)E3'
        ';Xy!JE|fKRE?6sdFD>8DM7Rs&$*WzgT(+$X0_5%7EjAb_R=ZfcMG+axja68$^lBIT>evg+>8;?*7>)-4!L7PZoV?J*E)Q0h`>%!0#3F;mB7+6H{UEi_p;*%)'
        'a<X+ofn(fZQm*f~uaAAfC04sWgROOdIj@v_=Cc1adhu+(4Izu0`q+gjjyZ+oXxJYM&zEYt)YBzQmu9-O)1{j(r?V41f(^&7>6##N0?7#`C!n05astZ<t{_-~'
        'U<qQ=5Z{2z1!5Bj77!nR@<DtC5(^MqApQWs)dW`)TupE_!PNv;)8!$!n&4`Js|l_mxQgH^f~yFwBDjj+DykNOs|c<lxRT&Xf-4EGB)F2`3ObkCq`D%HsiujW'
        'lDIF33xc>Hhzo*_Cw9c-!kA1X@g99yWT!-Zu4<cuZ`;t<FHFmDni`s>Zd!UEBp<7qkk<PHCT{lH7c2TPDo*QT)mI!YPVd?j-}V*Lmt}Mw7-jX|7ghVFuTbq>'
        'l-7^<=04m-Nm2RcDQZKB9)v7<`{pU?T_{68?=He3a$gtKeKdR{yNmL&{xV8@>8liH_aN;tX+wvTs%i+L=+MHkYoo`)M|BmVw5*YZD1AT=?xKOYs0rP%sRjba'
        'tzfec-9tUp`tKck*PG%VT`SR4+tvHfpo`sIG!(VZ@}g<GNPJcwy68|I+o-HlKMVJ%^7|r<4o!XE`28LO_%33$T~iEEP9xjkoAd$WJS{;~w9)Z^@5hKSg7Rtm'
        '{86z%wu^mFFT*YraAhoL$r-?D6T~f`%8UDBg9W%B8kfbs=&&H;^Q;}ZFviA_q4Wpj<@7F2k4+P*F2;Y&(+L90y~97)pg7~?83F@AGP`(MsTh4D$}1`qQQSUw'
        'Z1{RkHJ2`vS}{DPd1vxG3z-Q{Bnl+M+MK9haR=fo6<%kIso=dq%_$a~w#uJ{--Wlttj~l=Qs#0Gz?{mxvbn+XB68(25IV~&3!o&n_L?DvPkAPV$X)7%QpuEC'
        'ZC#=wiDk%Box3Cv4xA0C<HqNpwYQpM>kmHhT;P3@CW$l{1W!0Ok|o}04k;vO%T0JJ!k3haT<TmikL$)cT2eAiR3dVb_za}u8M9n+Tv?u2;}o9bz=Hs9lE9gV'
        'Fx7)P3zOZclX?HQpMLz)xBvS4w;%rSlilv)KY#P_n_qtT^<Urp@n^f;yMO%l-PgbR@b%B%|L!ll-S-(cX19C)=WpKq{ukr4-Hz#aWMg}H`d>2f-+Q*lfXjH2'
        'U;FH#&xK|o2L>orAsuAaDs6G$m4MW6i<`W(U=y#v=sW?R_njk7FiIPJYNbv+A*#wBx|tgCpqzzVLauY4a2xW(TPKXRo-<rClQWlam!LJrT^fQ@T4fTSIvsK|'
        '?F-Kt9H$Q<{bB}@syv``EZCIgAps#IvK}%#9vA`OnUPsg%$md-&jRx*)gf4EkSO8ER<fS<{eXui_~GffYFDVx;r}m+AB}~*Zeows@2M-&IJ^y5Psg2wZX`L@'
        '$+*wQQ#FrAt@qK;m3}iT7~|0G=PlZslspaSiHR?7T=Rl8lqi8maj?8EQ5<X3`LMdd5?Cii{4AN?=zPl?{XWC){o#N`I!5n`yf{M-`@^T7;NO1(Um^8j'
    ),
    'solutions/I006/006_large_2.json': (
        'c-pO5OONEX5xyJne-QdS?&Y&cCik3kcLxF`Q8TjDQbSUYcVgs_<Pswf1jsco?D&uz0t7i5M*d9p@iS7ArbpG9ZguZC*jbE36^m6LtG+67zWn&3C|b3h@AmEL'
        'C($YozAch6#8utJyQaPmRb217V(ZJ*%^+JRpM|t5?n8X<%YDE}&N{PJOlW7BU{1+VFbQoJC-uI{P^Q|K<v4uncSrB_E;PO?>Z)J=(|#z5z8rszmNi{(SQd75'
        'H<~bf2!q;Hstg(Intl5Dq-GdPm7OH|cj=Dbm0BHMe=(_Q>ZI-${*;WRb=wbdCSdK9GR8Qeq*F5k;%q;9v@AQUKxNtZ=~p*rK{)pI2?BWu0x4%M&mfR9h!iYB'
        'LPZ74ROwSwACc2auNik3DM|~a%>r=eMW5lOm0CNgtuVq$tF^rXM|lEA$uHq3?1zSmm1|JIrN)0kIk)8UlJHA{<;b6dlj3r|@Y#-<S#aptcXoBKXf{*DmV(8>'
        'S|hC(E`$PU<WjVpmwg^Cg0Bq*71Lmaw4g2{DNd!Ggo|mXW=M(Scj2x^PKgDil(K8fm9@fxV@A0Jq?FKW&Xrb9a;uD8BBW<}uZTG~ffRSAkh+>|(Fou|VrFO~'
        'xmjl0v%)XQpd-VdGDyAL8!VJe3&AZIM3rg2;LL*TOME#p`{0Ya6vDII=QFnFvxMg6>WH4P43|q(fXpZaD5s5*YN_68?bZUtF~6l|4#W}>9BaJ{;i+ig;$qR5'
        '6<<E%&spu|vv;Adh7=Yc1jCUb6;lqhW{NL?2*Rwbbigb(NE3XCBcAEKBCEuythxx}oIK~DHzQlluP;k8n!eP*7{<YIjqQmMOR*>s8f~m(NJ)KNU+iIKdap?6'
        'Q?1~Spe9&L4OkX29jrBAm#FEy?2EeE6Q023W{iJmGsd;XdL|uX9NTd${Y#}}LHH#;!l`CVUu+>@Mz}ER+_n5b5VW*w!39=I#U-9c7RmIy>`Nffr+Ndp*pI@D'
        'KVe3YFe3teJz?slt_r}dt>waK>=dyJT4c=gvd<Zl38V$VIm4a`PdEIE;5pTQg1&^Do>gy{QKXq62Q!M*>Ut#I0+N<l<O{C3;)ZKHq%9!1Ao~nSgT1W8^PZ4+'
        '`ZHkk6-esmNY1YoPGdRiSM-M-1s!fX1EdnBjX_db<k$1EXA`ggHLm)ouMHuKn|j}c$(Lha>D>su7a8tEre`xfPp5r)sX#9j=w-rikuZ&GGEU|SY6B-S<XI9M'
        '6wxCY87I%0JPR^c62GR?*l-e?^pJ5$?B_&A5Isaar{cr};t8kX1O=*`3{!=~Zvq)7&w_|>>K=Wjb`du?F_I!oW)h6ZD47TJnV1g5J54ldDnq>{J^|fUVwfi8'
        '00C8#XQ10e^Z=QwiHs(80$qz@GubvK6G^;#Ul!RRF(2t?wexKodZNL!42P+qY3in>OhGPIn~>Jq9VTve_I8zCoW^OruZ9Na(4(x{6u<V|=F2jA5{$BX>x-&='
        ')l*V?6Q%V%ez^@dQBqXCd5GFjq6s03UcY*XdK=2n&%23`MQ-b&x{ZeW+?yyb>o20jm%d7IcE3owPukGoq^cUcC_2=z@7n0T@KIfbC@pJ*AxiJif}3c7E^0!z'
        'Z>j;ok+fIa(B0JoEB|cYo8A<+Xj+M?+OFP)22Jd4qJh;u$&04#BJoMR>!Mw`Z=<qK{gJy5mERU=v}@|y#&5Uiz)x|_wrh&P%So~gzDe)U&%+)>MH}sR_<i&k'
        'Jt!a6k2l~AqFrozc-fjOiEX>+H^vCikLOL~{3<VQ_YE>|FB+G{w&;+NaXjmHT>@jHWGMX(aXEa8(|yx~s*CY|^Ke)~^xXnueXVoT3g`!7*~QaF#b_FdyrRM&'
        'irYIcFwy#8;2Nw;v1^y!c!p<Q%n%D%CV7%&N@rQ_S&}iEWG-Zh<6Pv}qa=B5EFMj=r@-&RYpOOACPA&a2S6NhuWW9xw1`}}3<RpREC3#{h0-ih!KXY!mvWbS'
        'p;R*EeOs3pkVG@&sm@)J2nWuF)N$i;JZ5@}?ExM@eBwERu9GxLq)~uwaBd_^ywe;~NS-t|;l2o85Y0N5I@iog&al%5uVk92MC2mz8A!(w1THz?!7Z_-zrT0j'
        'L4Y?&;LJmq_@K_hq<3mL-v0YH@BjYYf4~3k-8aA9Y~KIp&+ote!@EEI>&@SOyV<<?;V*B#`s2H=e)smT|J-bT-XAbFo45b?_RZJ7AE#|LOvfV{>)pfu6Nw*h'
        '*%lox<0<^wM+<!}Gz&Q}aLx(oAhT9!iyN;5q=s9pHh7A%iC5UE<q7zl8>?`FQQGLk#nGX8!>IDR?kF1apqzzVLauY4a2xW(V?G#dJ!iOQCTA|;E<tUMyEFuB'
        'u2m*+)aj6$iSr*5I8N_E`uWiksmcQy$AV2+9ug2jBI+UIqEBz|%*ZS#W=+y3P+(rAIs_{X0wo;jG?ufz7r1MJA4U&X2&)Psbog6a@yn6d>n8R{eh*!d#^H59'
        'IvpzuEhIV8WZdWDfz0DE)_ZU0PQN-Lj8Sy`S&RCnNS*|GVB*t->zJ<wh7y=4vfp-R@yPh}H?9>DV4W24W5o12k1O72_S33czuO^2$7o!U7f&k>)#2lh@aKQd'
        '>6Rk'
    ),
    'solutions/I007/007_medium_1.json': (
        'c-pO3Nsk*v6uw8we<=CvIJGZu=gb|WR#kPCr;~PftCvYk!~wVvu?UGPLWCUPfP^?B#Ghf3{0v@q+tY2&#2E=BdtA$_w|w=z_iCQqzlYGGX>Hpzi}%nX2HRvV'
        '4@ptBNmZAZp-9TA&9*jQEC<=rJqo_fE<<u@^De+4BDr2+gQ>z&F-#2~C0%IR#Fbr<f>6=r`MA8X)zQ4HLT%fuEP4k%>X#6DHvWvR)ot%t8mh7#eHb>vpmyO2'
        'pDng^=O0gMhBZ&|B+<`_I+@GGVfyi;sxDpGo~k0^Hc?+Ty(GtE#f{QT3PBZoPW(#JZVdFi>|l5<%ZynuNw{WOYE7{jML%7>6{}-V4oI1I0Y%seF!W@O?+z3>'
        '2Nc08t+Y~78O@aBXMkdwt+?V4x1btxs?Pv*L+`tRGPmHw-i4DshUJ7#@^~ulj2S-%nbs@LnW7X^$_YOQ*%{fJkZG~PLSn)g#X@O%2h7+_%ubW@c6yz#$(+pf'
        'osptvkYZe|s5FKNY7B&@&$5dGV~B#<1?dI#OPou?8;bW(^*^H@djm}fX;PP68z#q(A(|JZc|jVA(KHsbF`tduY)ofkG8@nIn`x-0;mqjF=FH^G;>_UO-fTFt'
        'K_(+(&@+IbXJqLC(LK2qm2H~P^9bMzhohmc%X(-DhdZ9No;vt)TLHl7+xySFwIm+e(2z%mt;WM<PhFem=voe?<<@3J^ROpVvqT;mU~M;HiCk9LdWV{jg9{-='
        'Pap13??WE?b4vuby(zO|gNBB;L@_U)AZK%1csSh~X*$=077i7~5JlF4hOTYUWoA)X1myD)U_kx?JXoRuI#h?YtBV1_F(nt<&|Z{7(tXhNuGiTHT+2aK)0W#%'
        'gNyAF4eWamv$|;!eE=OCRe9H-y!7@c++AU}nMcs+H?`evA%OS6X4BT$5alG<1Y7$Hi1Tm<C~Htx!TuOAM3C=R`!_-jU}xJNUcADJ3#|xT4d#jvLq-vRA!eJd'
        'hD_;2lRVpIEo2U?r~R!niSZ~Ia$5l|hrPsibsdT}fp5J#n9vx*0r&%!6u&kBfdH6oGTl@HzRjqY6~LmTxv*5o;r$~t!4$f!Pqp$?Kx=mJ#a^&9*ubbFjJiNH'
        'gQz&P8D~=-gK*3_Osv0VejA?7)Y_CP=dp=aN^E$vTu0@h<V0>#Nky7!93*F)a)BKW){~S`8jZJ<b2p`5Q|7?PnPwTih{ic;q|w0}qHKgWh1G&^CZu(iP?$UK'
        '98+8};s}8xan=YTy>!=_>u{NcCo|0=G7$x~j9@}Q6KCFWM<a!hB{L+&nlK`@Bu*>C0Ssv+l~w^f*vc>!gfb12-l?O!`s4FAzr6hC&zG-%`fR;^^Y?deUVQ!f'
        '+uyH#{$jnp`s@3v=ij`3{^hG5ep|0U#6+p}`qi&5u73P#JhonAk&I}ps@?yI#DDi}3jycJM89V5p^a4F5G95#Vkk2*)f#977tg8mifE|v{Tt6&E|rK*+DMe<'
        'Z~$^h3AH%x&A=*KwMT4-fg3F&lTk$Lhz`+NZQy~aEx~YSDq`b^aiGl*<3li9@RY%-5h1Fnw(m1I@fX2AJ~H8f?%*5_+T$3Uq?7^bAtjV6Dy78=GKFKUoK+SF'
        'Y`GU9z;g_MqTtGuA!pOR7r3Z{9aiaKsQ`u!|BhszjCH-N6ARUE*JeHmPXpA`v9-)QNrXC?^!a$G=E=zQKAQPWKRhZJqv+~U1NtT=PXawK$?cu%xL^$>3f`^?'
        '9`AjLq6TiA9fY9-mM%;7l<Aco_q@^XYqMKhRZyf8@GgtlwdtWh+`k8(e*u}QtD6'
    ),
    'solutions/I008/008_medium_2.json': (
        'c-pO3Nsrt_6uw8we<=02)2V%dJ7?}`WL1@`dYrgz%gZD~!~wVvu?Q(wga|pn0SR$Nh(E(5`58Rh(_?ot)58q3rq#8)dhdN-y`|>){d)*4n%1^mvv?0JVz5o-'
        '@{kl|n^bjq8j7T>+H7m{#d44>-Q(cf>@*~&Htzx)B8;$=7KSoRm1IhrQPPE`O<dU(DF_u^o{!5LTkXxuD%7^k%A$ARQNM)H^YLeNt!{hI(omJ{=)<rP2DJ-M'
        '^lY)MJO5--Gpu=H7Q5+3lW1MKvRC|Qw&u&GUm}vNsL_-XstMx?vjYoB+Kn#XAUxQZ3*&L?ljXHA_wihUBsYRolf*EW2Xk>S=Ld6kFsHX9jSI0dgbOYiCQ==v'
        '?0V5V5k{^cOx?&A-p6b9r}~!Ysn#pOloXnCLWntv|CsPy7*JObAg?0e-(it-rL`8EX=04gj2?k<MD{L7<P}KxO;;&yo8FAAh?c-V!H}_n@nh+IMEEWU`9BdJ'
        'R<<ia9;WC1^tQ=L30`5wxDkwDZG@7?!u5#owG{L}qumRIO$cdHmt7ksX#3EIN<EGBY^-KuIU9@Fn9s&+Hm0*NnT_!@o|&Clof)0koSB?ioEw~mlj#xYj1*{|'
        'S-K<bB2X5UZJN->1W*=sM?+ngbu+)mSr4v*FSiwtnqJ?C=RG#@(2s{C-)%J>Hv2HNd5$jSP+D$nRx}U$fN7S<!%LvHo3KPKD{Os+nvjDFAw|y~o}u1{JoM+5'
        '2yS>&X2k{#oqvg9UOq+6=C<%~x;N5vt_dw1DvAL`)`EtvZP00EQCS4!^Ac!4{scT&qJcV8hqkMWfx$7o7TeICltTi2(Dkm@*#=z8K~>Y1+fajx?Gg<U_aJ6<'
        '(<1r+o-(M)y9VW@w|j8U3cJlbf+x?Ww%aWLcpq#wZJiA$C&?z*+MfW<-5sE;L0tv=BVs_1pRFz)OEr+4ZF_qA6e2_stf7d&P%%ALeMre7W}B{t^yp=iJlke1'
        'qzkO4{k1cR@hBN`TLCe<y~KBQ9f~%AZ+*72K^5mvilM(y4xdXK00ro5lj*J!@NO1-SpjjBG$)n{Ig}-7IU^~fsQ_n9jD$-bEaln@>y6S%sx(^dG<9AJ8-3JX'
        'QK4)av@}zmwBgxItxc(N9-C;T#D+)9byS{f8o5a&6=|w*keqP}JUKAvdmm^t9!zsLC0bMF5R)^_GI|k>bJR$qgEvIkD21?E5YB|O&Jqf9=bd8;-X6rkg)r=_'
        '5kz|FE;ZNTGz(8>nnh$H3Tzql03v!`yyK2W>TD{RAt{EZACX!Tr<LJc8EGYzR=Gg1m0_v~Wf~^EQ-65#+h^~7di~e$uiyUg>3aR{&u`zo`s(dBzn=g2`Fef+'
        '$IJ5<U%!3v#hdSbS+76DM5*=q&CjpSzyESPwq9eAjBKo`v;UKc|L)lq0O!dRe$9o4Hd28@lvqNnQf6eTH5VE#o>S=+(NNEsmfBe^m55H-NR;MqKyjgjTI_dP'
        'h$>sPd(jXBH(Ev}qlnfK9ip?^P$je_8176(Y#cETv>9T22nHUcDT7rbLR3@fzR2Okp9KG8&xGeOfO9x#k7IC>QU<Jtlu)jylol(N29C9IR#_ad<z9rKnF69H'
        'xH4tP(Y)^kPU>KX)!hSYQ9y(a|CwbUkCnZw6ASh4tj&B9o&~6=V{@7Jk_eSD>GN?{&yz9Mdo=T#ez;dKM$y&d2J}slJPGu~Bv<#Y{fafzC_*$<7-%*M@`OsY'
        '6NVaCx-7W}nO^CB*Bkx5G`qD`1!Xz`@3NR(njSjD{d@5DH-)G0Hv'
    ),
    'solutions/I009/009_medium_3.json': (
        'c-pO3OOG5i5WYvsf3W5}nfU#HJ7?}0)Uw_7ZYMq6qke3%AP&HVh=-84B1Fgm4oHYILi`!>_!(4p?@W6(yR*r{Dyy~K<#K(WKUY;gxqAnpMcdh~Zx`>OMGUqr'
        'Tp6;e?y_xDpM@%`w_UNZ<zhM7*6v~OU2zt&Gh6lnHYvu~ib+K%F`Q7wCPNq6E^~EX<zQ3wWjQUM*zLi*-iF3@MO_W&KNyw}`egbuMb>mfV0qZq-4w$3A&hPp'
        'p2%deYkL1^b~CPdN*256N3&^DyLxc^AX)QuJ1h|*@k%LaFeXw-#@VG4vb>){zQK4rBQ?g;r%#vH!aT&Y2gz>&N!}GC<7TCd;21N-smA&U#v``3g2=CcXl_Kv'
        'Zh=t3k5HI$Y_wK4K)lZQHW<wn5N}i}!L!9U7nkPr(p(?T>81Vp9T}s-m=)84OG*UO(i|b|i0y6ox>EHw@?|dJzs!$1oF7+EYRL~bs;f5cNW)C7xKNB!uC-8-'
        '9?KR=)0GhtOGPOYM#>|!z3KTa-qsa7iW@WJyS^+%S6mwo0b(VwI+{DKx4n%{#GCjoSB5>rw*$i^ACjA45ThVcXnq9EG2?6D41cC`FC4ZZ<XKbqU6^m;5XM-w'
        '_T#xGjER08^JL8Cu}PM3G8W00CS#o(o7gAIX#k0Lns`ZKQHgajP9jV|BrfLoCNdJ@pw}q!9kCa}SZr<EhCu^BYuIfKO;a~*de=$I(ga^`wm^J-ZQqi%B$<cy'
        'We~}(8Z2559|zUhvP643l-C<uRPFsiQ|%IY=$jgQ5|+pnm2J*Z8%l^E<mk!$b2NldhGE|lfe23OqB=oiqqIb^tREw1OIvx^Jsi^Zt_>Y*s;Uu0(Se7)YtdO@'
        'QC$V(%Nkff{uCluqLDe&gsyL@k-+ISEjFP$t;hHBK|h4v6ekc`39j0%-h>81?3QR0<-J%mZHMSRX#CK&>|0dU-X6d`uk5Dq2pYtb#%?wM;C(o=?V4glIa{{D'
        'HvSZF?ydk8E$X-MeL@Tf%JbDlYuNzV#b%%vudpTrb7PpMm>7J~R>7mKVsX+p@PG!>tSmM~2M-F?^WoB&#CWm{rQHHAyKkBAn<i9U2EWbu?g%EBGR8=znUM1l'
        '00hYFviYVmh%HfGQGtlE_S8}#2TqOk%!{0oNF;Mo6D|a#Z3g*5F-et(mMU#njF2|CU`#tNf+e{$IpN&yh2MoIiCddf<vcdgN{J1Rmg}fI*EDjIODghQ;~@D^'
        'AOv<iSWj|BX*Awa&fWar+PVZqCZ1*VA{ytYkwyn^h_X=%VKsyYR9I&Tg}L+2LC+@{afB#_oi&j5ymWidO*kvU<HWOwOhkb#BbX5I#F=;8(MX-mB{L)+XeUxj'
        ';<PfHD<iF>(kd4Swld7=pw7eWcP<7m|M>j%FVFw^^ZBcvK3lI}|NY(TXJ5bi_V*V*f3aS_`0M)@PrrHf^vjn&{I*_yh>23`^~+zMz4-B~Y1?{@MK-aq+MfTP'
        'O#JuAHUPNHX8E-j5n2!p4iTCLkSb+H=2~;1;o>=!UJ(t206H-3ESI1(CvAj2gTn>|-GkUQFT1h|s<PYeKn*c)qh(|=f>0gNAv&uK$W~i|;m%aV#u4Mdn<2)B'
        'V7TBpgH<C!RC5Zyc)^)J4gS%=5uV2Y!Qr4ij=@Q2e}MIn6Ur5p(qhH(z_C`&DvJZQ93Du}OaW08LYZI4(PuvxoHoIZtGiBYQGr6o|HT#`PkFs=G7H)7yeoVb'
        'o&?CJQ)NjDNrXI^4exQ6&9h1C1Df=v?;j+L$#nIw1%I=WXM=&5?CQdGn6SnaMWHT1uL$?98RpW6oiU`q+7;P_WCo{)C2xv*f9%F?w~(YWh^~mm{^+qj+`R+;'
        '{sn|VDx&'
    ),
    'solutions/I010/010_small_1.json': (
        'c-pO2%dQ(m5Zy=0KeW7doPIxG&ze0(qwbz+-$}+Zqj}uKL@a;}5f33{ix43TSRf(R2=O!AB%eWz$M)DExf_sdxx2c$>eQ)6`^nuqge<z=_d~aMk1P`St_US$'
        'Ro!PzTVF$!)lFY)eYsffb?fi|VqaWCcJ0dn@RE{rrJRt=azUA7W>O5$^;xKgDo34aD9cH_@y*4)ZlLvjQCFk?k46z8Po|#<S=*1ma%k#)g0Me;z1c-HXR^K>'
        ';=|F($Fr=hL*2h2i*+}OtXom%xKzd%=d|E&SjzHYLUz0E-ov>rosK?TzB8B$)Q3pk4Db}pQ8EJ8v%<Jlms@$c<(FHwIPTs?&$*^}o92Nusn|+7Ofqu8nN&jF'
        '!rE=h|DsJwyOP!#MxB*LP<Nnl{F!hZ9CQGA*49H0Gw@6L&Ilf(IW6_PRP$2KOFl2zX*robgMo!#<VV<t^e!6TbueZULBjDWv~AsX=jC_SKP|+1+h7>^JDcdd'
        'KeC9uG^XHKdy6jO;aEGqEXhfa<n`7URd;{PShpk*o4EBGSdvgwzTJ@yN<;uTd3=9IMhGR0_m%`H-PA?3A^Wafl2q1@NbsevBHkXIbVKN%$4gbU52EPN!q9i*'
        'y6~i~fW)#!7D&881WU4Kj<nDZZM7$G>WRe``m1_h^&bo)^tRX_v=U8qeZ7SiA@)nMPw~A}v|Ug5J)A<MDTj`fb@UhE?kc}6BEf03Y5jJK0lbesyS^><QO=qj'
        '_%>c)oW~T9q9a3t=TpQOLAhHU=3I+p7u%6ux}sERE*Ry^TE?hQOixNkL@G8ziv>9<XJxT1dMr?s=VRK1rgYMT(l^M=@hpo&+d|c6_-%J5Cr;u8s-$z0bEQsB'
        'Fc>7X&*p4pi0`cWiV6!U>#jUkdgPUIC2Ve^q&YQ`S|NOLLM35hln|Mr5;Tp{*uWGO&I_rN;Z%f>Q&4js^ziu1tk1a#k-FryrcNd=Z8A|>o}|k)S9xwJXelH%'
        'JPi_jWVzrxx#+o+VQ$5)F0m@lEbA0iav^Z1orUO_@kuM?tzuFr?Sp3=_aTNLjMRb!#&Adk?=Trrhm++Nt_yf{W*LK4Nl}maV+<`x5rYgo@!)eU9LuR?f@!N+'
        'u*OMgoc5Y)ZvrstHOwQS&SADYkM)<ofByRC7k~fp;?<9zt=F&r`tJ4fuU~!p+s#j3tk*YxKD&AP&8w$hzWn~z_4-4~j9IT={__0hhp(n<>orx`#Kx-G{hv(y'
        'cVt@(xXkAA>kbHg;)+7jR6BeVh10pUQdvyA<T@H=BO<lh1~0WyDQKUVu@WyBd_a|1Tt1LkRleyjsv&`NRwtp8N<J_PDR}F+QPyMoAti~rz+6CUj=2cnq>{Nn'
        'sZ)S;JXgci#aX<9`0&C-lnD?V1siFCpg9-FI^>K?!?pI*h#atUOz_52pk77=V1+@VI6|2_<krR?6|P$Fd+BL%S6HF@zg5L2(`>KX%;N;y^+n9!G2l#{UYGO7'
        'B;l;g#(q3b^lYm2F`DyC-@h0blj`b0hxX=5o)t!7vbR58mm_N$QigNwIOg5iv0KDZ8HZpUitJD_qtVM}Z^C_YyY)?jgE~WWMJi6N_ix1AJNWqr={FK+'
    ),
    'solutions/I011/011_small_2.json': (
        'c-pO2ORw8R6y8_re;8$*rt^Nlo;7=dteNplu3N{p#`bMP#RAw+@emSQgeYCW0tvB3h(E(^`!hJUlQ_P8Y(Pqsd7L@tJKuTb$=y2$t=i6ZeY<)Otzxik;mVLz'
        'b(b}%z7ADZH(jx}<!U|3*6u;@U2z?<Yg_gK9tq4gT1#Sx5n52ACqWn5E^~EX<seh_WjP)1Y_r(cO-QyY>T0n6(Qt&&lj&zdmbw909-6wFAdDAbRJ-!z;;c)('
        'e>iIy&%B%khAmxg)pE<0TfRE&KAx?l+ST1{E8<O(zHSFW&h>^HVW?mVYl-D8#97`?42-gLBe9T_aYeOe?3Uf7>@B^M=%?$qlDJ^&$lz^a&m_Ld<=34PV#5rk'
        'QVOl4G(^9{xp&CE<{UmcGyF_ekNVmW@+{ST7v>l&ofx8VUdnk%=cSsLY+mwtc_!+p`T_=|eUYDF9!Xv`wr#_}Cx8s6ry->}wU@kIR8I=N-Z$Vz{?-z@td7h>'
        'B@Kkr(^c!?a)_WUOLUe)dA+wq)!rZC)2@++5>9p(*2oo=O$XG55)gzOJ-&ZH1B5aR@74$?-PJ|4Lu1XZQ7r36$l20X9$pVd+TOLHgGW_0I#G0>q3>FBU076C'
        '0r|297LdOJ1Zy-hhf?VJRE-2qnYr4B?y4Sh?}L7To{AknD?wG;)%%bDVz)+Pi0{QBwH>1Opa-F*>|0dU-Y(odRCZr@1ifmP?0ydpybm_pE)}Dfvt%1=@>k&J'
        'DFmo!QQyG*<S}?q9yZ4=mw@bIKhTRe7z>OkrbKBY1Xh|%GQdMDc71|;9AvYy*cTn-C!FU))S1M1k_@G7fSA)==KGXF)n)KahqDbK7{-`rsySC@6W|H3*=2L6'
        'G5~jxdPN0Ul(kou3ON>e4jq9IX^F|15M1Y!5hjfe(P}28GL9HeDdCW4!V?;D@J~2pjr34l=gjZI;|sMmr^<P3qLmUG9xc~Vd9G>XCYMy?xyC_q#wi!r@nAj4'
        '8Ku#9OF4IQnYDEZDS4q;MlYgqj+z0aH$>Seg|J!>&V;ni5(<0gonwkiMjRoEVP}mX(o1*NoWgYx9$jb_k%=g<WdsufnmF^0I~u98xnzdqSQADh6rR({0P99t'
        'Nu^aT5Nu_b`$3(DS?}CgU;Od;t6!e~^XK!IKYg~{zWV#SSI@qF`R(sFKYy{^-u(6b&C_pQKK=5=55H}<A7Y}^cKhPjXE#57H9gyIvB)MiHqGJxWa7Ug+k?Yp'
        'Hm6^EL}()wI7ApW#u&<s%(do1L*O};UJ>m9sg~MVE|rK*+6ZOC;ep~p3AI|zD99??bc<|=fg3F&lTk$L2xP6Z+E695B^Y9+A|4Xhfi~!tkg$deo-;T#B1APe'
        '`C|!Z{wnx~3lpBl0N`-Y9>?G$r3_dPIiWCgrL<VFJaDX)v&!OtE%zb>%@hzt0m@t<?=1U4;3@?>o}Sxw1sOX2qbfd`8hf2G3+?aF6+R1(12oiWv|LV-2#qou'
        '>haXhvnkgHZ!RN!f6*`|(anPv^v#((3k<|$Z=PJshBdV)2_ZBJ;;x539rQe-pas^h$c`y9C|%CH3HRCT-Zl+%=?u^nu{fI^2gKbw@c9=VQ4zT'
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

if __name__ == '__main__':
    if '--published-instance' in _sys.argv[1:]:
        import argparse as _argparse
        import json as _json
        import math as _math
        import os as _os
        import time as _time
        from pathlib import Path as _Path
        _start = _time.monotonic()
        _parser = _argparse.ArgumentParser()
        _parser.add_argument('--published-instance', required=True, type=_Path)
        _parser.add_argument('--output', required=True, type=_Path)
        _parser.add_argument('--time-limit', default=3600., type=float)
        _args = _parser.parse_args()
        if not _math.isfinite(_args.time_limit) or not 0 < _args.time_limit <= 3600:
            _parser.error('--time-limit must be positive and at most 3600 seconds')
        _deadline_key = 'BENCHMARK_INSTANCE_DEADLINE_MONOTONIC'
        _os.environ[_deadline_key] = str(min(_start + _args.time_limit, float(_os.environ.get(_deadline_key, 'inf'))))
        _solver = _load_component('solver_code/solver.py')
        _data = _json.loads(_args.published_instance.read_bytes())
        _solution = _solver.solve_published(_data, _args.time_limit)
        _args.output.parent.mkdir(parents=True, exist_ok=True)
        _target = _args.output.with_name(_args.output.name + '.tmp')
        with _target.open('w', encoding='utf-8') as _file:
            _json.dump(_solution, _file, ensure_ascii=False, allow_nan=False, separators=(',', ':'))
            _file.write('\n')
        _target.replace(_args.output)
        print(_solution['status'], _time.monotonic() - _start, flush=True)
        raise SystemExit(0)
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
