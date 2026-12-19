#!/usr/bin/env python3
"""P0041: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0041'
_SOURCE_MANIFEST = {'id': 'P0041', 'solver': 'solver_code/solver_repaired.py'}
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
    global Path, design, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    from pathlib import Path
    import sys
    from template_witness import run

    def design(raw,old,v,r):
        t=raw["vehicle_and_drone_specifications"]["truck"]; t["c_T"]["value"]*=r.uniform(.8,1.2)
        t["c_0"]["value"]*=r.uniform(.75,1.25)
        peak=max(x for k,x in v.items() if k.startswith("vload["))
        t["Q"]["value"]=max(1.,peak+1e-7)
        return {"criterion":"Maximum on-board truck payload in reference routes","peak":peak}

    if __name__=="__main__":run("P0041",{"small":[4,5,6],"medium":[1,2,3],"large":[7,8,9]},design)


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
        ap.add_argument("--time-limit",type=float,default=12)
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
        def solve(data,start=None):
            evidence={}
            if physical:
                result=core.solve(data,time_limit=args.time_limit)
                chk=result.get("complete_model_validation",result.get("validation",{}))
                if not chk.get("passed"):raise ValueError(result.get("status"))
                return result,evidence
            class InspectedModel(native_model):
                def optimize(self,*aa,**kk):
                    self.update()
                    self.Params.OutputFlag=0
                    self.Params.TimeLimit=args.time_limit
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
                kwargs={"time_limit":args.time_limit} if "time_limit" in inspect.signature(core.solve).parameters else {}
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
# _shared/template_witness.py: complete in-file implementation
# ========================================================================
def _define__shared_template_witness():
    global Path, ROOT, __doc__, argparse, gzip, inspect, json, load, math, problem_id
    global problem_root, random, run, solver_path, sys
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Rebuild parameterized applications from a selected native topology and feasible schedule."""
    import argparse
    import gzip
    import inspect
    import json
    import math
    from pathlib import Path
    import random
    import sys
    from seeded_driver import load,ROOT

    def run(pid,templates,design):
        parser=argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--batch",action="store_true");parser.add_argument("--level",choices=templates,default="small")
        parser.add_argument("--template",type=int,help="Native numbered topology and verified reference schedule")
        parser.add_argument("--seed",type=int,default=598000+int(pid[1:]));parser.add_argument("--out",type=Path,default=problem_root(pid)/"data_instances/generated")
        parser.add_argument("--time-limit",type=float)
        parser.add_argument("--customers",type=int,help="Number of addresses in the original shared ground service districts")
        args=parser.parse_args()
        if args.time_limit is None:args.time_limit=3600 if args.level=="large" or args.batch or args.customers is not None else 6
        if args.time_limit<=0:parser.error("Positive solve budget required")
        base=problem_root(pid)
        path=base/_source_manifest()["solver"]
        pass
        import gurobipy as gp
        Native=gp.Model
        solver=load(path,"case_solver")
        auditor=load(ROOT/"constraint_validation.py","audit_template")
        levels=["small"]*3+["medium"]*4+["large"]*3 if args.batch else [args.level]
        for i,level in enumerate(levels):
            seed=args.seed+i
            source=args.template or templates[level][i%len(templates[level])]
            instance_id=f"I{source:03}";folder=args.out/f"I{i+1:03}" if args.batch else args.out
            file = _template_files('instances/' + instance_id)[0];raw=_template_json(file)
            ref = 'solutions/' + instance_id; previous=_template_json(_template_files(ref)[0])
            values = {v['name']: v['value'] for v in _template_json(ref + '/checked_primal_001.json.gz')['variables']}
            n=args.customers if args.customers is not None else (590 if level=="large" else None)
            if n is not None:
                calibration=design(raw,previous,values,random.Random(seed))
                final=solver.consign_expand(raw,n,random.Random(seed))
                incumbent=solver.consign_solve(final,args.time_limit,values)
                folder.mkdir(parents=True,exist_ok=True)
                witness=dict(source_instance=instance_id,seed=seed,level=level,calibration=calibration,**incumbent["source_reference"])
                for nm,record in (("instance",final),("solution",incumbent),("witness",witness)):
                    with (folder/(nm+".json")).open("w",encoding="utf8") as stream:
                        json.dump(record,stream,separators=(",",":"),allow_nan=False)
                print(pid,folder.name,level,incumbent["status"],flush=True)
                continue
            calibration=design(raw,previous,values,random.Random(seed))
            checks={}
            class WarmModel(Native):
                def optimize(self,*aa,**kw):
                    self.update();self.Params.TimeLimit=args.time_limit;self.Params.OutputFlag=0;self.Params.Threads=1
                    own={v.VarName:values[v.VarName] for v in self.getVars()}
                    validation=auditor.audit_gurobi_model(self,own)
                    if not validation["passed"]:raise ValueError(str(validation["failures"][:2]))
                    for v in self.getVars():v.Start=own[v.VarName]
                    super().optimize(*aa,**kw)
                    if not self.SolCount:raise ValueError("No audited incumbent")
                    audit=auditor.audit_gurobi_model(self)
                    if not audit["passed"]:raise ValueError(str(audit["failures"][:2]))
                    checks.update(validation=validation,solution_validation=audit,variables={v.VarName:v.X for v in self.getVars()})
            gp.Model=WarmModel
            try:
                kwargs={"time_limit":args.time_limit} if "time_limit" in inspect.signature(solver.solve).parameters else {}
                ans=solver.solve(raw,**kwargs)
            finally:gp.Model=Native
            ans.pop("_model",None)
            if not ans.get("validation",{}).get("passed") or not checks:raise ValueError(f"{pid} native status {ans.get('status')}: {str(ans.get('error',ans.get('validation')))[:300]}")
            ans["all_constraint_audit"]=checks["solution_validation"]
            if not ans.get("decision_values"):ans["decision_values"]=checks["variables"]
            witness=dict(source_instance=instance_id,seed=seed,level=level,calibration=calibration,validation=checks["validation"],default_value=0,nonzero_values={k:x for k,x in values.items() if x!=0})
            folder.mkdir(parents=True,exist_ok=True)
            for name,obj in (("instance",raw),("solution",ans),("witness",witness)):
                (folder/f"{name}.json").write_text(json.dumps(obj,ensure_ascii=False,allow_nan=False,separators=(",",":")),"utf8")
            print(pid,folder.name,level,ans["status"],flush=True)


# ========================================================================
# solver_code/constraint_validation.py: complete in-file implementation
# ========================================================================
def _define_solver_code_constraint_validation():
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
# solver_code/solver_repaired.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_repaired():
    global memory_settings,consign_expand,consign_axes,consign_layout,consign_ground_plan,consign_template_start,consign_point,consign_derive,consign_rows,consign_ranges,consign_input_rows,consign_verify,consign_matrix,consign_lower,consign_nonfixed,consign_pack,consign_unpack,consign_check,consign_solve
    global GRB, __doc__, _check41, _warm41, checked_optimize, gp, json, math, solve, time_module
    __doc__ = """
    Solver for the Multi-visit Drone Routing Problem with Pickup and Delivery (MDRP-PD).
    MILP formulation using Gurobi (gurobipy), source-repaired formulation of the mathematical model
    from the paper (1-s2.0-S1366554522003672-main).

    Decision variables:
        x0k[i,j] : truck-with-drone arc (i,j) for vehicle k
        x1k[i,j] : truck-alone arc (i,j) for vehicle k
        x2k[i,j] : drone arc (i,j) for vehicle k
        z1k[i]   : customer i served by truck of vehicle k
        z2k[i]   : customer i served by drone of vehicle k
        s1k[i], s1pk[i] : truck arrival / departure time at node i
        s2k[i], s2pk[i] : drone arrival / departure time at node i
        earc[k,i,j] : drone energy consumption on arc (i,j)
        enode[k,i]  : accumulated drone energy at node i
        thov[k,i]   : drone hovering time at customer i
        tind[k,i]   : binary hovering indicator
        wpay[k,i]   : drone total payload at node i
        wdpay[k,i]  : drone delivery-only payload at node i
        vload[k,i]  : truck load at node i
        lmtz[k,i]   : MTZ subtour-elimination order variable
    """

    import json
    import time as time_module
    import math
    import gurobipy as gp
    from gurobipy import GRB
    from constraint_validation import checked_optimize

    def memory_settings():
        """Reserve 20% of currently available physical and commit memory for other allocations."""
        import os
        if os.name == 'nt':
            import ctypes
            class Status(ctypes.Structure):
                _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                           ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
            status=Status();status.length=ctypes.sizeof(Status)
            if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
                raise ctypes.WinError()
            physical,commit=status.available_physical,status.available_commit
        else:
            import psutil
            physical=psutil.virtual_memory().available
            commit=physical+psutil.swap_memory().free
        usable=min(physical,commit)/1e9
        if usable<1.0:
            raise MemoryError('Less than 1 GB available for this model and the host')
        limit=0.80*usable
        return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                    soft_mem_limit_gb=limit,reserve_fraction=0.20)

    """Ground-only consignments in the commercial pickup and delivery templates."""

    def consign_expand(template,n,rng):
        import copy
        import numpy as np
        raw=copy.deepcopy(template);inst=raw["instance_data"];customers=inst["customers"]
        base=len(customers);sites=[i for i,c in enumerate(customers) if c["truck_only"]]
        if n<base or not sites:raise ValueError("Expected a truck-only source district and a size at least the source population")
        # Each original district keeps its total delivered weight. New addresses
        # are independent ground-only consignments, served by the same depot and
        # fleet. The source aerial-eligible requests and vehicle data are intact.
        parts={i:[i] for i in sites}
        for j in range(base,n):
            i=sites[(j-base)%len(sites)];origin=customers[i];c=copy.deepcopy(origin)
            c.update(id=j+1,x_coordinate=round(origin["x_coordinate"]+rng.uniform(-.35,.35),6),
                     y_coordinate=round(origin["y_coordinate"]+rng.uniform(-.35,.35),6))
            customers.append(c);parts[i].append(j)
        for i,group in parts.items():
            weights=np.asarray([rng.uniform(.7,1.3) for _ in group]);orig=template["instance_data"]["customers"][i]["d_i_truck_only"]
            weights*=orig/weights.sum()
            for idx,val in zip(group,weights):customers[idx]["d_i_truck_only"]=float(val)
        raw["ground_consignments"]={"template_customers":base,"districts":[[k+1,[j+1 for j in values]] for k,values in parts.items()],
            "sampling":"Separate ground delivery addresses in each original truck-only district, with its original total demand and the same shared vehicle pairs."}
        return raw


    def consign_axes(data):
        import numpy as np
        inst=data["instance_data"];cs=inst["customers"];n=len(cs);K=inst["num_vehicle_pairs"];V=n+2;sp=data["vehicle_and_drone_specifications"]
        truck,air,tp=({k:v["value"] for k,v in sp[p].items() if isinstance(v,dict) and "value" in v} for p in ("truck","drone","time_parameters"))
        q=truck["Q"];wc=air["W"];dd=np.array([0,*[c["d_i_truck_only"] if c["truck_only"] else c["d_i"] for c in cs],0.])
        pp=np.array([0,*[0. if c["truck_only"] else c["p_i"] for c in cs],0.])
        eligible=np.array([False,*[not c["truck_only"] and c["d_i"]<=wc and c["p_i"]<=wc for c in cs],False]);eds=np.flatnonzero(eligible);cc=np.arange(1,n+1)
        coords=np.array([(c["x_coordinate"],c["y_coordinate"]) for c in [inst["depot"],*cs,inst["depot"]]],float)
        src,dst=np.nonzero((np.arange(V)[:,None]!=np.arange(V))&(np.arange(V)[:,None]<V-1)&(np.arange(V)>0))
        ar=np.full((V,V),-1,np.int32);ar[src,dst]=np.arange(len(src))
        diff=coords[src]-coords[dst];eucl=np.sqrt((diff**2).sum(1));dist=abs(diff).sum(1)
        # c4a and c5d/e imply that a departure from a truck-only customer
        # uses a served truck node. Then c5f forbids an x2 arrival at another
        # truck-only customer. The same argument holds at the start depot.
        live=eligible[src]|eligible[dst]|(dst==V-1)
        active=np.flatnonzero(live);ai=src[active];aj=dst[active]
        amap=np.full(len(src),-1,np.int32);amap[active]=np.arange(len(active))
        service=tp["u_i_delivery"]*(dd>0)+tp["u_i_pickup"]*(pp>0)
        service2=tp["u_prime_i_delivery"]*(dd>0)+tp["u_prime_i_pickup"]*(pp>0)
        return dict(n=n,K=K,V=V,A=len(src),B=len(active),i=src,j=dst,ar=ar,live=live,active=active,ai=ai,aj=aj,amap=amap,
                    cc=cc,eds=eds,eligible=eligible,dd=dd,pp=pp,coords=coords,eucl=eucl,dist=dist,
                    vT=truck["v_T"],cT=truck["c_T"],c0=truck["c_0"],Q=q,W=wc,P=air["P"],E=air["E"],
                    alpha=air["alpha"],w0=air["w_0"],cf=air["c_F"],M=float(data["common_M"]),Menergy=air["alpha"]*(air["w_0"]+wc)*eucl.max(),
                    br=tp["BR"],service=service,service2=service2)


    def consign_layout(b):
        import numpy as np
        K,V,n,A,B=b["K"],b["V"],b["n"],b["A"],b["B"];idx={};offset=0
        for name,q in [("x0",A),("x1",A),("x2",B),("earc",B),("flight_time",B),
                       *[(x,V) for x in ("s1","s1p","s2","s2p","enode","wpay","wdpay","vload")],
                       *[(x,n) for x in ("z1","z2","thov","tind","lmtz","thz1")],
                       *[(x,V) for x in ("fromE","toE")],("depot_product",1),
                       *[(x,n) for x in ("pred","ground0in","ground1in")],
                       *[(x,n+1-len(b["eds"])) for x in ("pmax","pmin","smax","smin")],("cost",1)]:
            idx[name]=np.arange(offset,offset+K*q,dtype=np.int32).reshape(K,q);offset+=K*q
        idx["total"]=np.array([offset],np.int32)
        return idx,offset+1


    def consign_ground_plan(b):
        import numpy as np
        n,K,V=b["n"],b["K"],b["V"];dd=b["dd"];pp=b["pp"];cap=b["Q"];dist=np.full((V,V),np.inf)
        dist[b["i"],b["j"]]=b["dist"];routes=[];nodes=set(range(1,n+1))
        # Restrict this starter to ground service. The native optimizer retains
        # all vehicle types and may reassign any eligible original customer.
        for k in range(K):
            if not nodes:routes.append([]);continue
            rr=[];prev=0;amount=0.
            if sum(dd[j] for j in nodes)<=cap+1e-8 and sum(pp[j] for j in nodes)<=cap+1e-8:
                rr=list(nodes)
            else:
                for node in sorted(nodes,key=lambda j:(dd[j]-pp[j],j),reverse=True):
                    if amount+max(dd[node],pp[node])<=cap+1e-8:
                        rr.append(node);amount+=max(dd[node],pp[node])
            if k==K-1 and len(rr)<len(nodes):raise ValueError("Source truck capacity cannot carry the allocated consignments")
            if not rr:raise ValueError("A consignment exceeds source truck capacity")
            todo=set(rr);route=[];load=sum(dd[j] for j in rr)
            while todo:
                feasible=[j for j in todo if load+pp[j]-dd[j]<=cap+1e-8]
                j=min(feasible,key=lambda t:(dist[prev,t],t));route.append(j);todo.remove(j);prev=j;load+=pp[j]-dd[j]
            # Symmetric truck travel permits exact two-edge improvements.
            path=[0,*route,V-1]
            for _ in range(n):
                best=-1e-8;move=None;middle=np.asarray(path)
                for i in range(1,len(path)-2):
                    z=np.arange(i+1,len(path)-1)
                    changes=dist[path[i-1],middle[z]]+dist[path[i],middle[z+1]]-dist[path[i-1],path[i]]-dist[middle[z],middle[z+1]]
                    improving=np.flatnonzero(changes<best)
                    for pos in improving[np.argsort(changes[improving])]:
                        end=int(z[pos]);q=middle[1:].copy();q[i-1:end]=q[i-1:end][::-1]
                        profile=dd[rr].sum()+np.cumsum(pp[q]-dd[q])
                        if profile.max(initial=0)<=cap+1e-8:
                            best=changes[pos];move=(i,end);break
                if move is None:break
                i,z=move;path[i:z+1]=reversed(path[i:z+1])
            routes.append(path[1:-1]);nodes-=set(rr)
        if nodes:raise ValueError("Incomplete ground reference")
        return routes


    def consign_template_start(b,base,values):
        """Insert new ground addresses on the stored template's shared ground legs."""
        import numpy as np
        K,n,V=b["K"],b["n"],b["V"];ix,_=consign_layout(b)
        start={key:np.zeros(ix[key].shape) for key in ("x0","x1","x2","z1","z2")}
        chains=[]
        def mapped(node):return V-1 if node==base+1 else node
        for k in range(K):
            for i in range(base+1):
                for j in range(1,base+2):
                    if i==j:continue
                    a,z=mapped(i),mapped(j);arc=b["ar"][a,z]
                    for key in ("x0","x1","x2"):
                        if values[f"{key}[{k},{i},{j}]"]<.5:continue
                        selected=b["amap"][arc] if key=="x2" else arc
                        if selected<0:raise ValueError("Original reference selected a forbidden template arc")
                        start[key][k,selected]=1
                        if key=="x0" and (i,j)!=(0,base+1):chains.append([k,a,z])
            for key in ("z1","z2"):
                start[key][k,:base]=[values[f"{key}[{k},{j}]"]>.5 for j in range(1,base+1)]
        if not chains:return None
        coords=b["coords"];distance=np.abs(coords[:,None]-coords).sum(2)
        origin=np.array([a for k,a,z in chains]);dest=np.array([z for k,a,z in chains])
        blocks=[[] for _ in chains]
        for node in range(base+1,n+1):
            detour=distance[origin,node]+distance[node,dest]-distance[origin,dest]
            # Break Manhattan ties using distance to the two old endpoints.
            choice=int(np.argmin(detour+1e-7*np.minimum(distance[origin,node],distance[node,dest])))
            blocks[choice].append(node)
        for (k,origin,dest),customers in zip(chains,blocks):
            if not customers:continue
            path=[origin];available=set(customers)
            while available:
                node=min(available,key=lambda x:(distance[path[-1],x],x))
                available.remove(node);path.append(node)
            path.append(dest)
            for _ in range(len(path)):
                current=np.asarray(path);best=-1e-8;chosen=None
                for i in range(1,len(path)-2):
                    z=np.arange(i+1,len(path)-1)
                    delta=distance[path[i-1],current[z]]+distance[path[i],current[z+1]]-distance[path[i-1],path[i]]-distance[current[z],current[z+1]]
                    j=int(delta.argmin())
                    if delta[j]<best:best=delta[j];chosen=(i,int(z[j]))
                if not chosen:break
                i,z=chosen;path[i:z+1]=reversed(path[i:z+1])
            start["x0"][k,b["ar"][origin,dest]]=0
            start["x0"][k,b["ar"][path[:-1],path[1:]]]=1;start["z1"][k,np.asarray(customers)-1]=1
        return start


    def consign_point(b,routes):
        import numpy as np
        ids,_=consign_layout(b);v={k:np.zeros(a.shape) for k,a in ids.items()}
        K,V=b["K"],b["V"];v["lmtz"][:]=1
        for k,rr in enumerate(routes):
            path=[0,*rr,V-1];load=sum(b["dd"][j] for j in rr);v["vload"][k,0]=load;clock=0.
            for position,(i,j) in enumerate(zip(path,path[1:]),1):
                arc=b["ar"][i,j];v["x0"][k,arc]=1
                clock+=b["dist"][arc]/b["vT"]
                v["s1"][k,j]=v["s2"][k,j]=clock
                if j!=V-1:
                    v["z1"][k,j-1]=1;load+=b["pp"][j]-b["dd"][j]
                    v["vload"][k,j]=max(0,load);v["lmtz"][k,j-1]=position
                    clock+=b["service"][j]
                v["s1p"][k,j]=v["s2p"][k,j]=clock
        return consign_derive(b,v)


    def consign_derive(b,v):
        import numpy as np
        K,n,V=b["K"],b["n"],b["V"];i,j=b["ai"],b["aj"];eligible=b["eligible"];ii=eligible[i];jj=eligible[j]
        x=v["x2"]
        v["fromE"]=np.stack([np.bincount(j[ii],weights=r[ii],minlength=V) for r in x])
        v["toE"]=np.stack([np.bincount(i[jj],weights=r[jj],minlength=V) for r in x])
        v["depot_product"]=(v["wpay"][:,0]*v["toE"][:,0])[:,None]
        ss,hh=b["i"],b["j"];to_customer=(hh>=1)&(hh<=n);sj=hh[to_customer]-1
        v["ground0in"]=np.stack([np.bincount(sj,weights=r[to_customer],minlength=n) for r in v["x0"]])
        v["ground1in"]=np.stack([np.bincount(sj,weights=r[to_customer],minlength=n) for r in v["x1"]])
        v["pred"]=np.zeros((K,n))
        for k in range(K):
            take=to_customer & (v["x0"][k]+v["x1"][k]>.5);v["pred"][k,hh[take]-1]=v["vload"][k,ss[take]]
        stations=np.r_[0,b["cc"][~eligible[b["cc"]]]];depart=v["s2p"][:,stations]
        for tag,fn in (("max",np.maximum),("min",np.minimum)):
            v["p"+tag]=fn.accumulate(depart,axis=1);v["s"+tag]=fn.accumulate(depart[:,::-1],axis=1)[:,::-1]
        costs=(v["x0"]+v["x1"])@b["dist"]*b["cT"]+v["earc"].sum(1)*b["cf"]+b["cf"]*b["P"]*(v["thov"].sum(1)+v["z2"]@b["service2"][1:V-1])+b["c0"]*(1-v["x0"][:,b["ar"][0,V-1]])
        v["cost"]=costs[:,None];v["total"]=np.array([costs.sum()])
        return v


    def consign_rows(b,d,emit,exact=False):
        """Stream the source inequalities. The exact validator expands every c14d/e index."""
        import numpy as np
        K,n,V,A,B=b["K"],b["n"],b["V"],b["A"],b["B"];M=b["M"];W=b["W"];E=b["E"];P=b["P"];Q=b["Q"]
        i,j=b["i"],b["j"];ai,aj=b["ai"],b["aj"];N=b["cc"];D=b["eds"];mask=b["eligible"];active=b["active"]
        a=np.arange(A);da=np.arange(B);v0,v1=0,V-1;h=W;pair=b["ar"];f=M;rows=0
        # Each term specifies variable columns, their multipliers, and
        # optionally the destination row of a sparse summation.
        def row(name,num,rhs,sense,*terms):
            nonlocal rows
            emit(name,num,rhs,sense,terms);rows+=num
        core=a[(i!=0)|(j!=v1)];where=np.full(A,-1,np.int32);where[core]=np.arange(len(core))
        live=b["active"];line=where[live];used=line>=0
        row("c3",len(core),1,"<",*[(d[name][k,core],1) for name in ("x0","x1") for k in range(K)],
            *[(d["x2"][k,used],1,line[used]) for k in range(K)])
        row("c5b",n,1,"=",*[(d[s][k],1) for k in range(K) for s in ("z1","z2")])
        nd=N[~mask[N]]
        row("c5c",len(nd),1,"=",*[(d["z1"][k,nd-1],1) for k in range(K)])
        for label,ax in (("c6a",ai),("c6b",aj)):
            good=(ax>=1)&(ax<=n)
            row(label,n,1,"<",*[(d["x2"][k,good],1,ax[good]-1) for k in range(K)])
        if K>1:row("sym",K-1,0,"<",(d["x0"][:-1,pair[0,v1]],1),(d["x0"][1:,pair[0,v1]],-1))
        for k in range(K):
            x,y,z,e,t,arr,dep,ar2,de2,ene,wp,wd,vol,z1,z2,th,bi,lm,prod,fr,to,cp,pred,g0,g1,fee=[d[s][k] for s in (
                    "x0","x1","x2","earc","flight_time","s1","s1p","s2","s2p","enode","wpay","wdpay","vload","z1","z2","thov","tind","lmtz","thz1","fromE","toE","depot_product","pred","ground0in","ground1in","cost")]
            def one(name,rhs,sense,*terms):
                row(name,1,rhs,sense,*[(idx,cf,np.zeros(np.asarray(idx).size,dtype=int)) for idx,cf in terms])
            for name,tail,short in (("dep",i==0,ai==0),("ret",j==v1,aj==v1)):
                one("c2a_"+name,1,"=",(x[tail],1),(y[tail],1))
                one("c2b_"+name,1,"=",(x[tail],1),(z[short],1))
            inc=(j>=1)&(j<=n);out=(i>=1)&(i<=n);di=(aj>=1)&(aj<=n);do=(ai>=1)&(ai<=n)
            srcN=i[out]-1;dstN=j[inc]-1;srcD=ai[do]-1;dstD=aj[di]-1
            row("c4a_in",n,0,"=",(x[inc],1,dstN),(y[inc],1,dstN),(z1,-1))
            row("c4a_out",n,0,"=",(x[out],1,srcN),(y[out],1,srcN),(z1,-1))
            row("c4b",n,0,"=",(x[inc],1,dstN),(z[di],1,dstD),(x[out],-1,srcN),(z[do],-1,srcD))
            origin=np.arange(V);oc=np.full(V,-1,int);oc[D]=np.arange(len(D));ix=mask[ai];jx=mask[aj]
            row("c5a",len(D),0,"<",(z2[D-1],2),(z[ix],-1,oc[ai[ix]]),(z[jx],-1,oc[aj[jx]]))
            row("c5c_z2",len(nd),0,"=",(z2[nd-1],1))
            row("c5d",n,0,">",(z1,1),(z2,1),(z[do],-1,srcD))
            row("c5e",n,0,">",(z1,1),(z2,1),(z[di],-1,dstD))
            # The ground outflow in c5f equals 1 at the depot and z1 at a
            # customer by c2a and c4a. If x2=0 the row is then redundant.
            initial=(ai==0)&di;middle=(ai!=0)&di
            row("c5f_depot",int(initial.sum()),0,">",(z2[aj[initial]-1],1),(z[initial],-1))
            row("c5f_node",int(middle.sum()),-1,">",(z2[aj[middle]-1],1),(z[middle],-1),(z1[ai[middle]-1],-1))
            row("from_eligible",V,0,"=",(fr,1),(z[ix],-1,aj[ix]))
            row("to_eligible",V,0,"=",(to,1),(z[jx],-1,ai[jx]))
            row("source_flight_time",B,0,"=",(t,1),(e,-1/P))
            if not exact:
                if b["Q"]+b["dd"].max()+b["pp"].max()+b["W"]>=M:raise ValueError("Inactive original truck-load rows need a sufficiently large source M")
                row("ground0in",n,0,"=",(g0,1),(x[inc],-1,dstN))
                row("ground1in",n,0,"=",(g1,1),(y[inc],-1,dstN))
                # For a ground visit the unique incoming truck arc chooses
                # the predecessor's load. Every other original predecessor
                # row has a slack of at least M, exceeding the load domain.
                # This retains each eligible return predecessor separately.
                net=b["pp"][N]-b["dd"][N];ii=ix&di;hh=aj[ii];ss=ai[ii];nn=len(hh)
                for sign,sense,tag in ((1,">","L"),(-1,"<","U")):
                    F=sign*M;base=((vol[N],1),(pred,-1))
                    row("c14b"+tag,n,net-F,sense,*base,(fr[N],F),(to[N],F),(g0,-F),(g1,-F))
                    row("c14c"+tag,n,net-2*F,sense,*base,(wp[N],1),(fr[N],F),(to[N],-F),(g0,-F))
                    coupling=((vol[hh],1),(pred[hh-1],-1),(wp[ss],-1),(z[ii],-F))
                    row("c14d"+tag,nn,net[hh-1]-2*F,sense,*coupling,(to[hh],F),(g1[hh-1],-F))
                    row("c14e"+tag,nn,net[hh-1]-3*F,sense,*coupling,(wp[hh],1),(to[hh],-F),(g0[hh-1],-F),(g1[hh-1],-F))
                st=np.r_[0,nd];count=len(st)
                for tag,sign in (("max",1),("min",-1)):
                    prec=d["p"+tag][k];suf=d["s"+tag][k]
                    row("prefix_state",count,0,">",(prec,sign),(de2[st],-sign))
                    row("suffix_state",count,0,">",(suf,sign),(de2[st],-sign))
                    row("prefix_link",count-1,0,">",(prec[1:],sign),(prec[:-1],-sign))
                    row("suffix_link",count-1,0,">",(suf[:-1],sign),(suf[1:],-sign))
                    row("inactive_previous",count-1,-M,">",(ar2[st[1:]],sign),(prec[:-1],-sign))
                    row("inactive_next",count-2,-M,">",(ar2[st[1:-1]],sign),(suf[2:],-sign))
            # Keep original inactive C7c bounds on state differences even for
            # pairs of ground-only addresses, where x2/energy/time are zero.
            for pos in range(0,A,65536):
                aa=a[pos:pos+65536];s=i[aa];h=j[aa];travel=b["dist"][aa]/b["vT"];size=len(aa)
                row("c7aL",size,travel-M,">",(arr[h],1),(dep[s],-1),(x[aa],-M),(y[aa],-M))
                row("c7aU",size,travel+M,"<",(arr[h],1),(dep[s],-1),(x[aa],M),(y[aa],M))
                q=b["amap"][aa];ok=q>=0;rr=np.flatnonzero(ok)
                if exact:
                    row("c7cL",size,-M,">",(ar2[h],1),(de2[s],-1),(t[q[ok]],-1,rr),(z[q[ok]],-M,rr))
                    row("c7cU",size,M,"<",(ar2[h],1),(de2[s],-1),(t[q[ok]],-1,rr),(z[q[ok]],M,rr))
                else:
                    row("c7cL",len(rr),-M,">",(ar2[h[ok]],1),(de2[s[ok]],-1),(t[q[ok]],-1),(z[q[ok]],-M))
                    row("c7cU",len(rr),M,"<",(ar2[h[ok]],1),(de2[s[ok]],-1),(t[q[ok]],-1),(z[q[ok]],M))
                go=h<=n;bb=aa[go];orig=s[go];dest=h[go];nn=len(bb);load=b["pp"][dest]-b["dd"][dest]
                for sign,sense,tag in ((1,">","L"),(-1,"<","U")):
                    F=sign*M
                    base=((vol[dest],1),(vol[orig],-1))
                    if not exact:
                        row("predecessor_load",nn,-sign*Q,sense,(pred[dest-1],1),(vol[orig],-1),(x[bb],-sign*Q),(y[bb],-sign*Q))
                    else:
                        row("c14b"+tag,nn,load-F,sense,*base,(fr[dest],F),(to[dest],F),(x[bb],-F),(y[bb],-F))
                        row("c14c"+tag,nn,load-2*F,sense,*base,(wp[dest],1),(fr[dest],F),(to[dest],-F),(x[bb],-F))
                        for ip in D:
                            ok2=dest!=ip;od=orig[ok2];hd=dest[ok2];bb2=bb[ok2];l2=load[ok2];n2=len(l2);zret=z[b["amap"][pair[ip,hd]]]
                            common=((vol[hd],1),(vol[od],-1),(wp[ip],-1),(zret,-F))
                            row("c14d"+tag,n2,l2-2*F,sense,*common,(to[hd],F),(y[bb2],-F))
                            row("c14e"+tag,n2,l2-3*F,sense,*common,(wp[hd],1),(to[hd],-F),(x[bb2],-F),(y[bb2],-F))
                inside=(s>=1)&(s<=n)&(h<=n)
                row("mtz",int(inside.sum()),-n,">",(lm[h[inside]-1],1),(lm[s[inside]-1],-1),
                    (x[aa[inside]],-(n+1)),(y[aa[inside]],-(n+1)))
            row("c7b",n,0,">",(dep[N],1),(arr[N],-1),(z1,-b["service"][N]),(fr[N],-b["br"]))
            for F,sense,tag in ((M,">","L"),(-M,"<","U")):
                row("c7d"+tag,len(D),b["service2"][D]-F,sense,(de2[D],1),(ar2[D],-1),(z2[D-1],-F))
            row("c7e",n,b["br"]-3*M,">",(de2[N],1),(ar2[N],-1),(y[inc],-M,dstN),(fr[N],-M),(to[N],-M))
            row("c7f",n,-3*M,">",(ar2[N],1),(de2[N],-1),(x[inc],-M,dstN),(fr[N],-M),(to[N],-M))
            one("c7g_depot",-M,">",(dep[0],1),(de2[0],-1),(to[0],-M))
            row("c7g",n,-2*M,">",(dep[N],1),(de2[N],-1),(z1,-M),(to[N],-M))
            row("c7h",n,-2*M,">",(de2[N],1),(arr[N],-1),(fr[N],-b["br"]),(z1,-M),(to[N],-M))
            row("c7i",n,b["br"]-2*M,">",(dep[N],1),(ar2[N],-1),(fr[N],-M),(z1,-M))
            coef=b["alpha"]*b["eucl"][active];fixed=coef*b["w0"];me=b["Menergy"]
            row("c8a",B,0,"<",(e,1),(z,-E))
            row("c8bL",B,fixed-me,">",(e,1),(wp[ai],-coef),(z,-me))
            row("c8bU",B,fixed,"<",(e,1),(wp[ai],-coef))
            row("c9a",n,0,"<",(th,1),(bi,-E/P))
            for tag,F,sense in (("1",M,">"),("2",-M,"<")):
                row("c9b"+tag,n,-M if tag=="1" else 0,sense,(arr[N],1),(ar2[N],-1),(bi,-M))
                row("c9c"+tag,n,-F,sense,(th,1),(arr[N],-1),(ar2[N],1),(bi,-F))
            row("lz1",n,0,"<",(prod,1),(z1,-E/P))
            row("lz2",n,0,"<",(prod,1),(th,-1))
            row("lz3",n,-E/P,">",(prod,1),(th,-1),(z1,-E/P))
            one("c10_depot",E,"<",(ene[0],1),(to[0],E))
            row("c10",n,2*E,"<",(ene[N],1),(z1,E),(to[N],E))
            take=jx;ss=ai[take];hh=aj[take];cnt=int(take.sum())
            row("c11",cnt,P*b["service2"][hh]-2*M,">",(ene[hh],1),(ene[ss],-1),(e[take],-1),(z[take],-M),(z2[hh-1],-M))
            ret=ix&di;ss=ai[ret];hh=aj[ret];cnt=int(ret.sum())
            row("c12",cnt,E+2*M,"<",(ene[ss],1),(e[ret],1),(prod[hh-1],P),(z[ret],M),(z1[hh-1],M))
            rt=ix&(aj==v1)
            row("c12_depot",int(rt.sum()),E+M,"<",(ene[ai[rt]],1),(e[rt],1),(z[rt],M))
            row("c13b",cnt,2*W,"<",(wd[ss],1),(z[ret],W),(z1[hh-1],W))
            row("c13b_depot",int(rt.sum()),W,"<",(wd[ai[rt]],1),(z[rt],W))
            for F,sense,tag in ((1,">","L"),(-1,"<","U")):
                one("c13a_depot"+tag,-F*W,sense,(wp[0],1),(wd[0],-1),(to[0],-F*W))
                row("c13a"+tag,n,-F*2*W,sense,(wp[N],1),(wd[N],-1),(z1,-F*W),(to[N],-F*W))
                ss=ai[take];hh=aj[take];nt=len(ss);f=F*M
                for nm,var,change in (("c13c",wd,-b["dd"][hh]),("c13d",wp,b["pp"][hh]-b["dd"][hh])):
                    row(nm+tag,nt,change-2*f,sense,(var[hh],1),(var[ss],-1),(z[take],-f),(z2[hh-1],-f))
            leaving=(i==0)&(j<=n)
            one("c14a_ub",0,"<",(vol[0],1),(x[leaving],-Q),(y[leaving],-Q))
            one("depot_product1",0,"<",(cp,1),(wp[0],-1))
            one("depot_product2",0,"<",(cp,1),(to[0],-W))
            one("depot_product3",-W,">",(cp,1),(wp[0],-1),(to[0],-W))
            one("c14a_lb",0,">",(vol[0],1),(z1,-b["dd"][N]),(z2[D-1],-b["dd"][D]),(cp,1))
            ret=ix&di;ss=ai[ret];hh=aj[ret];nn=len(hh)
            row("c20a",n,1,"<",(x[pair[0,v1]],1),(z1,1))
            row("c20b",len(D),1,"<",(x[pair[0,v1]],1),(z2[D-1],1))
            one("cost",b["c0"],"=",(fee,1),(x,-b["cT"]*b["dist"]),(y,-b["cT"]*b["dist"]),
                (e,-b["cf"]),(z2[D-1],-b["cf"]*P*b["service2"][D]),(th,-b["cf"]*P),(x[pair[0,v1]],b["c0"]))
        row("cost_total",1,0,"=",(d["total"],1),(d["cost"].ravel(),-1,np.zeros(K,int)))
        return rows


    def consign_ranges(b,ix,nv,lower=0.):
        import numpy as np
        lo=np.zeros(nv);hi=np.full(nv,np.inf);vt=np.full(nv,b'C');obj=np.zeros(nv)
        for k in ("x0","x1","x2","z1","z2","tind"):
            hi[ix[k]]=1;vt[ix[k]]=b'B'
        for k in ("enode",):hi[ix[k]]=b["E"]
        for k in ("wpay","wdpay"):hi[ix[k]]=b["W"]
        hi[ix["flight_time"]]=b["E"]/b["P"]
        hi[ix["vload"]]=b["Q"];lo[ix["lmtz"]]=1;hi[ix["lmtz"]]=b["n"]
        hi[ix["pred"]]=b["Q"];lo[ix["total"]]=lower-1e-8;obj[ix["total"]]=1
        return obj,lo,hi,vt


    def consign_input_rows(b):
        n,k,a=b["n"],b["K"],b["A"];nd=len(b["eds"]);v=n+2;tn=n-nd
        # Source families, including source_flight_time and the original
        # quadratic initial-load row for every real vehicle.
        ret=k*nd*n
        per=(a+4+3*n+nd+tn+2*n+n*n+2*a+n+2*a+2*nd+n+n+(n+1)+n+n+3*a+
             5*n+3*n+(n+1)+n*nd+ret//k+2*(n+1)+ret//k+4*n*nd+2+4*n*n+
             4*nd*(n-1)*n+n+nd+n*(n-1))
        total=per*k+(a-1)+n+tn+2*n+k-1
        columns=k*(5*a+8*v+6*n)
        return int(columns),int(total)


    def consign_verify(b,v,exact=True):
        import numpy as np
        ix,nv=consign_layout(b);cost,lo,hi,vt=consign_ranges(b,ix,nv)
        failed={};peak=0.;oracle=0;norm=0.
        def note(key,x):
            nonlocal peak
            if x>1e-5:failed[key]=max(x,failed.get(key,0))
            peak=max(peak,x)
        for k,ids in ix.items():
            ar=np.asarray(v[k])
            if ar.shape!=ids.shape or not np.isfinite(ar).all():raise ValueError("Nonfinite or incorrectly dimensioned "+k)
            note(k+"_lb",float(np.max(lo[ids]-ar,initial=0)));note(k+"_ub",float(np.max(ar-hi[ids],initial=0)))
            if k in ("x0","x1","x2","z1","z2","tind"):note(k+"_binary",float(abs(ar-np.rint(ar)).max(initial=0)))
        def compare(name,n,rhs,sense,terms):
            nonlocal oracle
            r=np.zeros(n)
            for val,coef,*mapping in terms:
                data=np.asarray(val)*coef
                if mapping:r+=np.bincount(mapping[0],weights=np.broadcast_to(data,np.shape(mapping[0])),minlength=n)
                else:r+=data
            diff=r-rhs
            note(name,float(np.max(abs(diff) if sense=="=" else diff if sense=="<" else -diff,initial=0)))
            oracle+=n
        consign_rows(b,v,compare,exact=exact)
        n,k=b["n"],b["K"];f=b["i"];t=b["j"];V=n+2
        for veh in range(k):
            edges=np.flatnonzero(v["x0"][veh]+v["x1"][veh]>.5);path={int(f[q]):int(t[q]) for q in edges}
            if len(path)!=len(edges):raise ValueError("Multiple ground successors")
            seen=set();cur=0
            while cur!=V-1:
                if cur in seen or cur not in path:raise ValueError("Disconnected ground service")
                seen.add(cur);cur=path[cur]
            if len(seen)!=len(edges):raise ValueError("Disconnected ground subtour")
            air_edges=np.flatnonzero(v["x2"][veh]>.5);air={int(b["ai"][q]):(int(b["aj"][q]),int(q)) for q in air_edges}
            if len(air)!=len(air_edges):raise ValueError("Multiple package successors")
            visited=set()
            for start in [0,*list(np.flatnonzero(v["z1"][veh]>.5)+1)]:
                if start not in air:continue
                cur=start;nodes={cur};energy=0.;mass=v["wpay"][veh,cur]
                while cur in air:
                    dest,edge=air[cur]
                    if edge in visited or (dest in nodes and dest!=start):raise ValueError("Disconnected package cycle")
                    visited.add(edge);nodes.add(dest)
                    energy+=b["alpha"]*(b["w0"]+mass)*b["eucl"][b["active"][edge]]
                    if dest==V-1 or v["z1"][veh,dest-1]>.5:
                        if dest!=V-1:energy+=b["P"]*max(0.,v["s1"][veh,dest]-v["s2"][veh,dest])
                        break
                    if v["z2"][veh,dest-1]<.5:raise ValueError("Unserved package visit")
                    energy+=b["P"]*b["service2"][dest];mass+=b["pp"][dest]-b["dd"][dest]
                    note("package_capacity",max(-mass,mass-b["W"]));cur=dest
                else:raise ValueError("Unfinished delivery")
                note("package_energy",energy-b["E"])
            if len(visited)!=len(air_edges):raise ValueError("Disconnected package arcs")
        original=consign_input_rows(b)
        return dict(passed=not failed,max_violation=peak,violations=failed,variables=original[0],constraints=original[1],
                    exact_extrema_expansions=exact,checked_equalities_and_inequalities=oracle,objective_recomputed=float(v["total"][0]),
                    method="Source-domain checks, shared fleet coverage, connected commercial routes, all source timing, load and carry equations including each individual c14d/e predecessor")


    def consign_matrix(b,ix,nv):
        import numpy as np
        from scipy import sparse
        # Two passes populate CSC arrays directly. No dense global coefficient
        # table or pair of row-ordered and column-ordered full matrices exists.
        counts=np.zeros(nv,dtype=np.int64);nr=0
        def broadcast(n,t):
            slot,coef,*mapping=t
            rr=mapping[0] if mapping else np.arange(n,dtype=np.int32)
            rr,slot,weight=np.broadcast_arrays(rr,slot,coef)
            ok=weight!=0
            return rr[ok],slot[ok],weight[ok]
        def count(label,n,rhs,sense,terms):
            nonlocal nr
            for t in terms:
                rr,col,val=broadcast(n,t)
                if len(col):np.add.at(counts,col,1)
            nr+=n
        consign_rows(b,ix,count)
        indptr=np.r_[np.int64(0),np.cumsum(counts)]
        if indptr[-1]>=2**31:raise ValueError("Constraint matrix exceeds the selected sparse index range")
        indptr=indptr.astype(np.int32);pos=indptr[:-1].copy();nnz=int(indptr[-1])
        row=np.empty(nnz,np.int32);coef=np.empty(nnz);rhs_all=np.empty(nr);sense_all=np.empty(nr,'S1');offset=0
        def fill(label,n,rhs,sense,terms):
            nonlocal offset
            rhs_all[offset:offset+n]=rhs;sense_all[offset:offset+n]=sense
            for t in terms:
                rr,col,val=broadcast(n,t)
                if not len(col):continue
                # Each term may reference the same variable in many rows.
                if len(col)==1:
                    at=pos[col];pos[col]+=1
                else:
                    order=np.argsort(col,kind="stable");cc=col[order]
                    distinct=np.r_[True,cc[1:]!=cc[:-1]]
                    group=np.flatnonzero(distinct);first=cc[group]
                    num=np.diff(np.r_[group,len(cc)])
                    at=pos[cc]+np.arange(len(cc))-np.repeat(group,num)
                    rr=rr[order];val=val[order];pos[first]+=num.astype(np.int32)
                row[at]=rr+offset;coef[at]=val
            offset+=n
        consign_rows(b,ix,fill)
        if offset!=nr or np.any(pos!=indptr[1:]):raise ValueError("Sparse matrix population mismatch")
        mat=sparse.csc_matrix((coef,row,indptr),shape=(nr,nv))
        mat.sum_duplicates();mat.eliminate_zeros()
        return mat,rhs_all,sense_all


    def consign_lower(b,routes=None):
        import numpy as np
        from scipy.sparse.csgraph import minimum_spanning_tree
        ground=b["cc"][~b["eligible"][b["cc"]]]
        addr=b["coords"][[0,*ground]];d=np.abs(addr[:,None]-addr).sum(2)
        # Concatenate the fleet's closed truck paths at the depot. Dropping
        # unselected addresses cannot increase its Manhattan length.
        select=[0];near=d[0].copy()
        for _ in range(min(13,len(ground))):
            j=int(np.argmax(near))
            if near[j]<1e-10:break
            select.append(j);near=np.minimum(near,d[j])
        small=d[np.ix_(select,select)];nc=len(select)-1
        if nc:
            cost=np.full((1<<nc,nc),np.inf)
            for j in range(nc):cost[1<<j,j]=small[0,j+1]
            for mask in range(1,1<<nc):
                for j in range(nc):
                    if mask>>j&1 and mask!=(1<<j):cost[mask,j]=np.min(cost[mask^(1<<j)]+small[1:,j+1])
            cycle=float(np.min(cost[-1]+small[0,1:]))
        else:cycle=0.
        minimum=max(cycle,float(minimum_spanning_tree(d).sum()),float(2*np.ptp(addr,axis=0).sum()))
        if len(ground)>20:
            # Held--Karp's 1-tree bound uses every compulsory address. Adding
            # vertex potentials changes each Hamiltonian cycle by exactly
            # 2*sum(potentials), allowing a rigorous bound at every iteration.
            positions={int(customer):j+1 for j,customer in enumerate(ground)}
            order=[0,*([positions[q] for route in routes for q in route if q in positions] if routes else range(1,len(addr))),0]
            upper=sum(d[a,z] for a,z in zip(order,order[1:]));pi=np.zeros(len(addr));scale=1.7;idle=0
            for _ in range(150):
                costs=d[1:,1:]+pi[1:,None]+pi[None,1:]
                shift=1.-costs.min();costs+=shift;np.fill_diagonal(costs,0.)
                tree=minimum_spanning_tree(costs).tocoo()
                root_costs=d[0,1:]+pi[0]+pi[1:];two=np.argpartition(root_costs,1)[:2]
                bound=float(tree.data.sum()-shift*len(tree.data)+root_costs[two].sum()-2*pi.sum())
                if bound>minimum+1e-8:minimum=bound;idle=0
                else:idle+=1
                deg=np.bincount(np.r_[tree.row,tree.col,two],minlength=len(addr)-1)
                violation=np.r_[0.,deg-2.]
                square=violation@violation
                if square==0 or upper<=minimum+1e-8:break
                if idle>=16:scale*=.62;idle=0
                pi+=scale*(upper-bound)/square*violation
        return b["c0"]+minimum*b["cT"]


    def consign_nonfixed(b):
        import numpy as np
        n=b["n"];ground=b["cc"][~b["eligible"][b["cc"]]];other=b["eds"]
        # For each vehicle and each ordered pair of distinct ground-only
        # recipients, give it exactly those two recipients. The other vehicles
        # handle the remaining ground orders and original eligible orders by
        # truck. Reversing that two-customer path changes its selected arc.
        # The source fleet has three pairs, all of them active in this proof.
        cond=(b["K"]==3 and len(ground)>=3 and len(other)>=1 and not np.any(b["pp"][ground]) and
              b["dd"][ground].sum()<=b["Q"]+1e-8 and np.maximum(b["pp"][other],b["dd"][other]).sum()<=b["Q"]+1e-8 and
              (n+2)*b["dist"].max()/b["vT"]+b["service"].sum()+b["br"]<b["M"] and
              b["Q"]+b["dd"].max()+b["pp"].max()+b["W"]<b["M"])
        return b["K"]*len(ground)*(len(ground)-1) if cond else 0


    def consign_pack(b,v):
        import numpy as np
        S=dict(arc_states="source_equalities")
        for mode in ("x0","x1","x2"):
            i,j=(b["ai"],b["aj"]) if mode=="x2" else (b["i"],b["j"])
            S[mode]=[np.column_stack((i[r>.5],j[r>.5])).astype(int).tolist() for r in v[mode]]
        for name in ("z1","z2","tind","thov","lmtz","thz1","s1","s1p","s2","s2p","enode","wpay","wdpay","vload"):
            S[name]=(np.rint(v[name]).astype(int) if name in ("z1","z2","tind") else v[name]).tolist()
        return S


    def consign_unpack(b,sol):
        import numpy as np
        ix,_=consign_layout(b);v={};K,n=b["K"],b["n"];V=b["V"];plan=sol.get("parcel_plan");d=sol.get("decision_values",sol.get("variables"))
        component=("x0","x1","x2","earc","flight_time")
        if plan is not None:
            if plan["arc_states"]!="source_equalities":raise ValueError("Missing source arc equalities")
            for mode in ("x0","x1","x2"):
                routes=plan[mode]
                if len(routes)!=K:raise ValueError("Incorrect truck fleet dimension")
                vals=np.zeros(ix[mode].shape)
                for k,edges in enumerate(routes):
                    if len(edges)>n+1:raise ValueError("Too many selected arcs")
                    for edge in edges:
                        if len(edge)!=2 or any(type(q)!=int for q in edge):raise ValueError("Invalid arc index")
                        i,j=edge
                        if not (0<=i<V-1 and 1<=j<V and i!=j):raise ValueError("Missing source arc")
                        pos=b["ar"][i,j]
                        if mode=="x2":pos=b["amap"][pos]
                        if pos<0 or vals[k,pos]:raise ValueError("Duplicated or prohibited arc")
                        vals[k,pos]=1
                v[mode]=vals
            for name in ("z1","z2","tind","thov","lmtz","thz1","s1","s1p","s2","s2p","enode","wpay","wdpay","vload"):
                v[name]=np.asarray(plan[name],float)
                if v[name].shape!=ix[name].shape:raise ValueError("Incorrect dimension for "+name)
            v["earc"]=b["alpha"]*b["eucl"][b["active"]]*(b["w0"]+v["wpay"][:,b["ai"]])*v["x2"]
            v["flight_time"]=v["earc"]/b["P"]
        elif isinstance(d,dict):
            ii,jj=b["i"],b["j"]
            for mode in component:
                vals=np.asarray([[d[f"{mode}[{k},{i},{j}]"] for i,j in zip(ii,jj)] for k in range(K)],float)
                if mode not in ("x0","x1"):
                    zeros=vals[:,~b["live"]]
                    if not np.isfinite(zeros).all() or np.max(abs(zeros),initial=0)>1e-5:raise ValueError("Nonzero fixed "+mode)
                    vals=vals[:,b["active"]]
                v[mode]=vals
            for name in ("z1","z2","tind","thov","lmtz","thz1","s1","s1p","s2","s2p","enode","wpay","wdpay","vload"):
                axes=range(1,n+1) if ix[name].shape[1]==n else range(V)
                v[name]=np.asarray([[d[f"{name}[{k},{j}]"] for j in axes] for k in range(K)],float)
        else:raise ValueError("Missing complete parcel plan")
        return consign_derive(b,v)


    def consign_check(data,sol):
        import math
        try:
            b=consign_axes(data);v=consign_unpack(b,sol);report=consign_verify(b,v)
            obj=float(sol.get("objective_value",sol.get("objective")))
            if not math.isfinite(obj):raise ValueError("Nonfinite declared cost")
            report["objective_error"]=abs(report["objective_recomputed"]-obj)
            report["passed"]=report["passed"] and report["objective_error"]<=1e-5
            report["nonconstant_variables"]=consign_nonfixed(b)
            return report
        except (ValueError,TypeError,KeyError,IndexError,OverflowError) as exc:
            return dict(passed=False,error=str(exc),method="commercial_ground_consignments_source_equations")


    def consign_solve(data,limit=3600.,template_start=None):
        import gurobipy as gp,numpy as np,time,os
        begin=time.monotonic();limit=min(float(limit),3600.);deadline=min(begin+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
        b=consign_axes(data);ix,nv=consign_layout(b);routes=consign_ground_plan(b);start=consign_point(b,routes)
        valid=consign_verify(b,start)
        if not valid["passed"]:raise ValueError(("ground reference",valid))
        lifted=consign_template_start(b,data["ground_consignments"]["template_customers"],template_start) if template_start is not None else None
        lower=consign_lower(b,routes);A,rhs,sense=consign_matrix(b,ix,nv);c,lb,ub,typ=consign_ranges(b,ix,nv,lower)
        mem=memory_settings()
        with gp.Env(empty=True) as env:
            env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
            if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
            env.start()
            with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=typ,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as m:
                del A,c,rhs,sense,lb,ub,typ
                init=np.empty(nv)
                for name,ids in ix.items():init[ids]=start[name]
                if lifted is not None:m.NumStart=2;m.update();m.Params.StartNumber=0
                m.setAttr("Start",init)
                if lifted is not None:
                    m.Params.StartNumber=1;init.fill(gp.GRB.UNDEFINED)
                    for name,values in lifted.items():init[ix[name]]=values
                    m.setAttr("Start",init)
                del init
                m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.MIPGap=1e-8;m.Params.Presolve=0
                m.Params.TimeLimit=max(0,deadline-time.monotonic()-min(45.,max(4.,limit*.08)));m.optimize()
                if not m.SolCount:raise ValueError(("No native commercial incumbent",m.Status))
                result=np.asarray(m.getAttr("X"));vals={name:result[ids] for name,ids in ix.items()}
                plan=consign_pack(b,vals);obj=float(m.ObjVal)
                if not consign_check(data,dict(parcel_plan=plan,objective_value=obj))["passed"]:
                    plan=consign_pack(b,start);obj=valid["objective_recomputed"]
                bound=max(lower,m.ObjBound);gap=max(0.,obj-bound)/max(1,abs(obj))
                meta=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs,nonzeros=m.NumNZs),
                          runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,native_incumbents=m.SolCount,raw_incumbent=m.ObjVal,
                          total_solve_limit_seconds=limit,source_template_routing_start=lifted is not None)
                sol=dict(status="optimal" if m.Status==2 and abs(obj-bound)<=1e-5 else "feasible_not_proven_optimal",objective_value=obj,best_bound=bound,
                         mip_gap=gap,parcel_plan=plan,solver_metadata=meta,
                         optimality_certificate=dict(compulsory_ground_routing_lower_bound=lower,method="Coordinate spans, a subset traveling-salesperson tour and a Held-Karp 1-tree bound over every mandatory ground address price compulsory truck service. All vehicle pairs share the full native delivery and cost equations."),
                         nonconstant_ground_arcs=consign_nonfixed(b),
                         source_reference=dict(ground_routes=routes,objective_value=valid["objective_recomputed"],
                                               validation_against_final_model=valid))
        sol["validation"]=consign_check(data,sol)
        if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
        return sol

    def solve(data):
        if data.get("ground_consignments"):return consign_solve(data)
        """
        Solve the MDRP-PD instance and return a results dict.
        """
        wall_start = time_module.time()

        inst = data["instance_data"]
        vspec = data["vehicle_and_drone_specifications"]
        d_spec = vspec["drone"]
        t_spec = vspec["truck"]
        tp = vspec["time_parameters"]

        # ================================================================
        # 2. EXTRACT PARAMETERS
        # ================================================================
        # -- Truck --
        Q = t_spec["Q"]["value"]                       # 90 kg  – truck capacity
        vT = t_spec["v_T"]["value"]                     # 30 km/h
        cT = t_spec["c_T"]["value"]                     # 0.78 $/km
        c0 = t_spec["c_0"]["value"]                     # 22 $   – fixed cost / pair

        # -- Drone --
        w0 = d_spec["w_0"]["value"]                              # 6 kg
        W = d_spec["W"]["value"]                                  # 3 kg
        alpha = d_spec["alpha"]["value"]                           # 3.5 Wh/(km·kg)
        E = d_spec["E"]["value"]                                  # 504 Wh
        P = d_spec["P"]["value"]                                  # 1008 W
        cF = d_spec["c_F"]["value"]                               # 0.00248 $/Wh
        vD = d_spec["speed_full"]["value"]                        # 32 km/h (full-load)

        # -- Time --
        BR = tp["BR"]["value"]                                   # 0.01667 h
        u_t_d = tp["u_i_delivery"]["value"]                       # 0.03333 h
        u_t_p = tp["u_i_pickup"]["value"]                         # 0.05    h
        u_d_d = tp["u_prime_i_delivery"]["value"]                 # 0.01667 h
        u_d_p = tp["u_prime_i_pickup"]["value"]                   # 0.03333 h

        # ================================================================
        # 3. BUILD NODE / ARC SETS
        # ================================================================
        depot = inst["depot"]
        customers = inst["customers"]
        n = len(customers)  # number of customers

        # Number of vehicle pairs K – derive from instance name
        iname = inst["instance_name"]
        K = inst['num_vehicle_pairs']
        Kset = list(range(K))

        # Node index sets (0 = depot-start, 1..n = customers, n+1 = depot-end)
        N = list(range(n + 2))
        N_o = list(range(n + 1))       # origin nodes  {0, 1, …, n}
        N_e = list(range(1, n + 2))    # end nodes      {1, 2, …, n+1}
        N_c = list(range(1, n + 1))    # customer nodes {1, …, n}
        N_c_set = set(N_c)

        # Customer data  (indices 1..n)
        dd = {0: 0.0, n + 1: 0.0}     # delivery demand
        pp = {0: 0.0, n + 1: 0.0}     # pickup  demand
        u_serv = {0: 0.0, n + 1: 0.0}  # truck service time
        u_prim = {0: 0.0, n + 1: 0.0}  # drone service time

        N_d = []    # drone-eligible customers
        N_nd = []   # truck-only customers

        for idx, c in enumerate(customers):
            i = idx + 1
            if c["truck_only"]:
                dd[i] = c["d_i_truck_only"]
                pp[i] = 0.0
                N_nd.append(i)
            else:
                dd[i] = c["d_i"]
                pp[i] = c["p_i"]
                if dd[i] <= W and pp[i] <= W:
                    N_d.append(i)
                else:
                    N_nd.append(i)
            u_serv[i] = (u_t_d if dd[i] > 0 else 0.0) + (u_t_p if pp[i] > 0 else 0.0)
            u_prim[i] = (u_d_d if dd[i] > 0 else 0.0) + (u_d_p if pp[i] > 0 else 0.0)

        N_d_set = set(N_d)

        # ================================================================
        # 4. DISTANCES  (Euclidean from coordinates)
        # ================================================================
        cx = {0: depot["x_coordinate"], n + 1: depot["x_coordinate"]}
        cy = {0: depot["y_coordinate"], n + 1: depot["y_coordinate"]}
        for idx, c in enumerate(customers):
            cx[idx + 1] = c["x_coordinate"]
            cy[idx + 1] = c["y_coordinate"]

        dist = {}
        for i in N:
            for j in N:
                if i != j:
                    dist[i, j] = math.hypot(cx[i] - cx[j], cy[i] - cy[j])

        # Arc set  A = { (i,j) : i in N_o, j in N_e, i != j }
        A = [(i, j) for i in N_o for j in N_e if i != j]
        A_set = set(A)

        # Drone travel-time parameter  t_{ij} = r'_{ij} / v_D
        truckdist={(i,j):abs(cx[i]-cx[j])+abs(cy[i]-cy[j]) for i,j in A}

        # Tight Big-M constants (computed from instance data)
        max_dist = max(dist[i, j] for (i, j) in A)
        max_tt = max_dist / min(vT, vD)
        max_serv_t = max((u_serv[i] for i in N_c), default=0)
        max_serv_d = max((u_prim[i] for i in N_d), default=0)
        T_max = (n + 1) * max_tt + n * max(max_serv_t, max_serv_d, BR)
        M_big=M_energy_prop=M_energy_cap=M_payload=M_truck_load=data['common_M']
        if not all(math.isfinite(float(v)) and v > 0 for v in (M_big, P, vT, Q, W, E)):
            raise ValueError('Finite positive common M, power, speed and capacities are required')
        M_energy=max(alpha*(w0+W)*dist[i,j] for i,j in A)

        # ================================================================
        # 5. GUROBI MODEL
        # ================================================================
        mdl = gp.Model("MDRP_PD")
        mdl.setParam('TimeLimit',3600);mdl.Params.Threads=2;mdl.Params.FeasibilityTol=1e-8;mdl.Params.IntFeasTol=1e-9
        mdl.setParam("MIPGap", 1e-4)
        mdl.setParam("Presolve", 2)       # aggressive presolve

        # ================================================================
        # 6. DECISION VARIABLES
        # ================================================================
        akeys = [(k, i, j) for k in Kset for (i, j) in A]
        ckeys = [(k, i) for k in Kset for i in N_c]
        nkeys = [(k, i) for k in Kset for i in N]

        x0 = mdl.addVars(akeys, vtype=GRB.BINARY, name="x0")    # truck-alone
        x1 = mdl.addVars(akeys, vtype=GRB.BINARY, name="x1")    # truck+drone
        x2 = mdl.addVars(akeys, vtype=GRB.BINARY, name="x2")    # drone

        z1 = mdl.addVars(ckeys, vtype=GRB.BINARY, name="z1")    # truck serves
        z2 = mdl.addVars(ckeys, vtype=GRB.BINARY, name="z2")    # drone serves

        s1 = mdl.addVars(nkeys, lb=0.0, name="s1")     # truck arrival
        s1p = mdl.addVars(nkeys, lb=0.0, name="s1p")   # truck departure
        s2 = mdl.addVars(nkeys, lb=0.0, name="s2")     # drone arrival
        s2p = mdl.addVars(nkeys, lb=0.0, name="s2p")   # drone departure

        earc = mdl.addVars(akeys, lb=0.0, name="earc")               # arc energy
        enode = mdl.addVars(nkeys, lb=0.0, ub=E, name="enode")       # cumul energy

        thov = mdl.addVars(ckeys, lb=0.0, name="thov")               # hovering time
        tind = mdl.addVars(ckeys, vtype=GRB.BINARY, name="tind")     # hovering ind.

        wpay = mdl.addVars(nkeys, lb=0.0, ub=W, name="wpay")         # drone payload
        wdpay = mdl.addVars(nkeys, lb=0.0, ub=W, name="wdpay")       # drone deliv wt
        vload = mdl.addVars(nkeys, lb=0.0, ub=Q, name="vload")       # truck load

        lmtz = mdl.addVars(ckeys, lb=1.0, ub=n, name="lmtz")        # MTZ order

        # Linearisation auxiliary:  thz1[k,j] = thov[k,j] * z1[k,j]
        thz1 = mdl.addVars(ckeys, lb=0.0, name="thz1")

        flight_time=mdl.addVars(akeys,lb=0,ub=E/P,name='flight_time')
        for k,i,j in akeys:mdl.addConstr(flight_time[k,i,j]==earc[k,i,j]/P,name=f'source_flight_time_{k}_{i}_{j}')

        # ================================================================
        # 7. OBJECTIVE  (Eq. from paper)
        # ================================================================
        # Term 1 – truck travel cost  (exclude arc 0 -> n+1)
        obj_truck = cT * gp.quicksum(
            truckdist[i, j] * (x0[k, i, j] + x1[k, i, j])
            for k in Kset for (i, j) in A
            if not (i == 0 and j == n + 1)
        )
        # Term 2a – drone arc energy cost
        obj_earc = cF * gp.quicksum(earc[k, i, j] for k in Kset for (i, j) in A)
        # Term 2b – drone service energy   P · u'_i  for drone-served customers
        obj_eserv = cF * P * gp.quicksum(
            z2[k, i] * u_prim[i] for k in Kset for i in N_d
        )
        # Term 2c – drone hovering energy  P · t_{h,i}
        obj_ehov = cF * P * gp.quicksum(thov[k, i] for k in Kset for i in N_c)
        # Term 3 – fixed cost per used vehicle pair
        obj_fix = c0 * gp.quicksum(1 - x0[k, 0, n + 1] for k in Kset)

        mdl.setObjective(obj_truck + obj_earc + obj_eserv + obj_ehov + obj_fix,
                         GRB.MINIMIZE)

        # ================================================================
        # 8. CONSTRAINTS
        # ================================================================

        # ---- (2a) Truck departs from / returns to depot ----
        for k in Kset:
            mdl.addConstr(
                gp.quicksum(x0[k, 0, j] + x1[k, 0, j]
                            for j in N_e if (0, j) in A_set) == 1,
                f"c2a_dep_{k}")
            mdl.addConstr(
                gp.quicksum(x0[k, i, n + 1] + x1[k, i, n + 1]
                            for i in N_o if (i, n + 1) in A_set) == 1,
                f"c2a_ret_{k}")

        # ---- (2b) Combined truck/drone departs / returns ----
        for k in Kset:
            mdl.addConstr(
                gp.quicksum(x0[k, 0, j] + x2[k, 0, j]
                            for j in N_e if (0, j) in A_set) == 1,
                f"c2b_dep_{k}")
            mdl.addConstr(
                gp.quicksum(x0[k, i, n + 1] + x2[k, i, n + 1]
                            for i in N_o if (i, n + 1) in A_set) == 1,
                f"c2b_ret_{k}")

        # ---- (3) Arc exclusivity (each arc used at most once, excl. depot→depot) ----
        for (i, j) in A:
            if not (i == 0 and j == n + 1):
                mdl.addConstr(
                    gp.quicksum(x0[k, i, j] + x1[k, i, j] + x2[k, i, j]
                                for k in Kset) <= 1,
                    f"c3_{i}_{j}")

        # ---- (4a) Truck flow balance at customers ----
        for j in N_c:
            for k in Kset:
                mdl.addConstr(
                    gp.quicksum(x0[k, i, j] + x1[k, i, j]
                                for i in N_o if i != j and (i, j) in A_set)
                    == z1[k, j], f"c4a_in_{j}_{k}")
                mdl.addConstr(
                    gp.quicksum(x0[k, j, i] + x1[k, j, i]
                                for i in N_e if i != j and (j, i) in A_set)
                    == z1[k, j], f"c4a_out_{j}_{k}")

        # ---- (4b) Combined (x0+x2) flow balance at customers ----
        for j in N_c:
            for k in Kset:
                mdl.addConstr(
                    gp.quicksum(x0[k, i, j] + x2[k, i, j]
                                for i in N_o if i != j and (i, j) in A_set)
                    == gp.quicksum(x0[k, j, i] + x2[k, j, i]
                                   for i in N_e if i != j and (j, i) in A_set),
                    f"c4b_{j}_{k}")

        # ---- (5a) Drone service ⇒ in+out drone flow ≥ 2 ----
        for j in N_d:
            for k in Kset:
                mdl.addConstr(
                    2 * z2[k, j]
                    <= gp.quicksum(x2[k, i, j]
                                   for i in N_o if i != j and (i, j) in A_set)
                    + gp.quicksum(x2[k, j, i]
                                  for i in N_e if i != j and (j, i) in A_set),
                    f"c5a_{j}_{k}")

        # ---- (5b) Each customer served exactly once ----
        for j in N_c:
            mdl.addConstr(
                gp.quicksum(z1[k, j] + z2[k, j] for k in Kset) == 1,
                f"c5b_{j}")

        # ---- (5c) Truck-only customers ----
        for j in N_nd:
            mdl.addConstr(gp.quicksum(z1[k, j] for k in Kset) == 1, f"c5c_{j}")
            for k in Kset:
                mdl.addConstr(z2[k, j] == 0, f"c5c_z2_{j}_{k}")

        # ---- (5d) ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    z1[k, i]
                    >= gp.quicksum(x2[k, i, j]
                                   for j in N_e if j != i and (i, j) in A_set)
                    - z2[k, i], f"c5d_{i}_{k}")

        # ---- (5e) ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    z1[k, i]
                    >= gp.quicksum(x2[k, j, i]
                                   for j in N_o if j != i and (j, i) in A_set)
                    - z2[k, i], f"c5e_{i}_{k}")

        # ---- (5f) ----
        for i in N_o:
            for j in N_c:
                if (i, j) in A_set:
                    for k in Kset:
                        mdl.addConstr(
                            z2[k, j]
                            >= x2[k, i, j]
                            + gp.quicksum(x0[k, i, jp]
                                          for jp in N_e if jp != i and (i, jp) in A_set)
                            + gp.quicksum(x1[k, i, jp]
                                          for jp in N_e if jp != i and (i, jp) in A_set)
                            - 1, f"c5f_{i}_{j}_{k}")

        # ---- (6a) Outgoing drone arc per customer ≤ 1 ----
        for i in N_c:
            mdl.addConstr(
                gp.quicksum(x2[k, i, j]
                            for k in Kset
                            for j in N_e if j != i and (i, j) in A_set) <= 1,
                f"c6a_{i}")

        # ---- (6b) Incoming drone arc per customer ≤ 1 ----
        for i in N_c:
            mdl.addConstr(
                gp.quicksum(x2[k, j, i]
                            for k in Kset
                            for j in N_o if j != i and (j, i) in A_set) <= 1,
                f"c6b_{i}")

        # ---- (7a) Truck timing propagation ----
        for k in Kset:
            for (i, j) in A:
                tt = truckdist[i, j] / vT
                mdl.addConstr(
                    s1[k, j] >= s1p[k, i] + tt
                    - M_big * (1 - x0[k, i, j] - x1[k, i, j]),
                    f"c7aL_{k}_{i}_{j}")
                mdl.addConstr(
                    s1[k, j] <= s1p[k, i] + tt
                    + M_big * (1 - x0[k, i, j] - x1[k, i, j]),
                    f"c7aU_{k}_{i}_{j}")

        # ---- (7b) Truck departure at customers ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    s1p[k, i]
                    >= s1[k, i] + u_serv[i] * z1[k, i]
                    + BR * gp.quicksum(x2[k, j, i]
                                       for j in N_d if j != i and (j, i) in A_set),
                    f"c7b_{i}_{k}")

        # ---- (7c) Drone timing propagation ----
        for k in Kset:
            for (i, j) in A:
                mdl.addConstr(
                    s2[k, j] >= s2p[k, i] + flight_time[k,i,j]
                    - M_big * (1 - x2[k, i, j]),
                    f"c7cL_{k}_{i}_{j}")
                mdl.addConstr(
                    s2[k, j] <= s2p[k, i] + flight_time[k,i,j]
                    + M_big * (1 - x2[k, i, j]),
                    f"c7cU_{k}_{i}_{j}")

        # ---- (7d) Drone service time at drone-served customers ----
        for i in N_d:
            for k in Kset:
                mdl.addConstr(
                    s2p[k, i] >= s2[k, i] + u_prim[i] - M_big * (1 - z2[k, i]),
                    f"c7dL_{i}_{k}")
                mdl.addConstr(
                    s2p[k, i] <= s2[k, i] + u_prim[i] + M_big * (1 - z2[k, i]),
                    f"c7dU_{i}_{k}")

        # ---- (7e) Battery-replacement time at transit ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    s2p[k, i] >= s2[k, i] + BR - M_big * (3
                        - gp.quicksum(x1[k, j, i]
                                      for j in N_o if j != i and (j, i) in A_set)
                        - gp.quicksum(x2[k, j, i]
                                      for j in N_d if j != i and (j, i) in A_set)
                        - gp.quicksum(x2[k, i, j]
                                      for j in N_d if j != i and (i, j) in A_set)),
                    f"c7e_{i}_{k}")

        # ---- (7f) ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    s2[k, i] >= s2p[k, i] - M_big * (3
                        - gp.quicksum(x0[k, j, i]
                                      for j in N_o if j != i and (j, i) in A_set)
                        - gp.quicksum(x2[k, i, j]
                                      for j in N_d if j != i and (i, j) in A_set)
                        - gp.quicksum(x2[k, j, i]
                                      for j in N_d if j != i and (j, i) in A_set)),
                    f"c7f_{i}_{k}")

        # ---- (7g) Truck–drone sync at launch point ----
        for i in N_o:
            for k in Kset:
                mdl.addConstr(
                    s1p[k, i] >= s2p[k, i] - M_big * (2
                        - gp.quicksum(x0[k, i, j]
                                      for j in N_e if j != i and (i, j) in A_set)
                        - gp.quicksum(x1[k, i, j]
                                      for j in N_e if j != i and (i, j) in A_set)
                        - gp.quicksum(x2[k, i, j]
                                      for j in N_d if j != i and (i, j) in A_set)),
                    f"c7g_{i}_{k}")

        # ---- (7h) ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    s2p[k, i]
                    >= s1[k, i]
                    + BR * gp.quicksum(x2[k, j, i]
                                       for j in N_d if j != i and (j, i) in A_set)
                    - M_big * (2 - z1[k, i]
                               - gp.quicksum(x2[k, i, j]
                                             for j in N_d if j != i
                                             and (i, j) in A_set)),
                    f"c7h_{i}_{k}")

        # ---- (7i) Truck waits for drone recovery ----
        for i in N_c:
            for k in Kset:
                mdl.addConstr(
                    s1p[k, i] >= s2[k, i] + BR
                    - M_big * (2
                               - gp.quicksum(x2[k, j, i]
                                             for j in N_d if j != i
                                             and (j, i) in A_set)
                               - z1[k, i]),
                    f"c7i_{i}_{k}")

        # ---- (8a) Drone arc energy upper bound ----
        for k in Kset:
            for (i, j) in A:
                mdl.addConstr(earc[k, i, j] <= E * x2[k, i, j],
                              f"c8a_{k}_{i}_{j}")

        # ---- (8b) Drone arc energy = α·(w0+w)·r' when active ----
        for k in Kset:
            for (i, j) in A:
                ev = alpha * w0 * dist[i, j]       # constant part
                ec = alpha * dist[i, j]             # coefficient of wpay
                # Lower bound (active when x2=1)
                mdl.addConstr(
                    earc[k, i, j] >= ev + ec * wpay[k, i]
                    - M_energy * (1 - x2[k, i, j]),
                    f"c8bL_{k}_{i}_{j}")
                # Upper bound (always valid; 0 ≤ α(w0+w)r')
                mdl.addConstr(
                    earc[k, i, j] <= ev + ec * wpay[k, i],
                    f"c8bU_{k}_{i}_{j}")

        # ---- (9a) Hovering time bound ----
        hov_ub = E / P   # max hovering duration (0.5 h)
        for j in N_c:
            for k in Kset:
                mdl.addConstr(thov[k, j] <= hov_ub * tind[k, j],
                              f"c9a_{j}_{k}")

        # ---- (9b) Hovering indicator logic ----
        for j in N_c:
            for k in Kset:
                mdl.addConstr(s1[k, j] >= s2[k, j] - M_big * (1 - tind[k, j]),
                              f"c9b1_{j}_{k}")
                mdl.addConstr(s1[k, j] <= s2[k, j] + M_big * tind[k, j],
                              f"c9b2_{j}_{k}")

        # ---- (9c) Hovering time = s1 − s2 when indicator on ----
        for j in N_c:
            for k in Kset:
                mdl.addConstr(
                    thov[k, j] >= s1[k, j] - s2[k, j]
                    - M_big * (1 - tind[k, j]),
                    f"c9cL_{j}_{k}")
                mdl.addConstr(
                    thov[k, j] <= s1[k, j] - s2[k, j]
                    + M_big * (1 - tind[k, j]),
                    f"c9cU_{j}_{k}")

        # ---- Linearisation  thz1 = thov · z1  (McCormick) ----
        for j in N_c:
            for k in Kset:
                mdl.addConstr(thz1[k, j] <= hov_ub * z1[k, j], f"lz1_{j}_{k}")
                mdl.addConstr(thz1[k, j] <= thov[k, j],         f"lz2_{j}_{k}")
                mdl.addConstr(thz1[k, j] >= thov[k, j]
                              - hov_ub * (1 - z1[k, j]),         f"lz3_{j}_{k}")

        # ---- (10) Energy-accumulation bound at launch ----
        for i in N_o:
            for k in Kset:
                mdl.addConstr(
                    enode[k, i] <= E * (2
                        - gp.quicksum(x0[k, i, j]
                                      for j in N_e if j != i and (i, j) in A_set)
                        - gp.quicksum(x1[k, i, j]
                                      for j in N_e if j != i and (i, j) in A_set)
                        - gp.quicksum(x2[k, i, j]
                                      for j in N_d if j != i and (i, j) in A_set)),
                    f"c10_{i}_{k}")

        # ---- (11) Energy propagation at drone-served nodes ----
        for i in N_o:
            for j in N_d:
                if i != j and (i, j) in A_set:
                    for k in Kset:
                        mdl.addConstr(
                            enode[k, j]
                            >= enode[k, i] + earc[k, i, j] + P * u_prim[j]
                            - M_energy_prop * (2 - x2[k, i, j] - z2[k, j]),
                            f"c11_{i}_{j}_{k}")

        # ---- (12) Energy capacity at drone return ----
        for i_d in N_d:
            for j in N_e:
                if i_d != j and (i_d, j) in A_set:
                    for k in Kset:
                        ti = gp.quicksum(
                            x0[k, ip, j] + x1[k, ip, j]
                            for ip in N_o if ip != j and (ip, j) in A_set)
                        # hovering energy (linearised product for j ∈ N_c)
                        ht = P * thz1[k, j] if j in N_c_set else 0
                        mdl.addConstr(
                            enode[k, i_d] + earc[k, i_d, j] + ht
                            <= E + M_energy_cap * (2 - x2[k, i_d, j] - ti),
                            f"c12_{i_d}_{j}_{k}")

        # ---- (13a) Drone payload at launch ----
        for i in N_o:
            for k in Kset:
                le = (gp.quicksum(x0[k, i, j]
                                  for j in N_e if j != i and (i, j) in A_set)
                      + gp.quicksum(x1[k, i, j]
                                    for j in N_e if j != i and (i, j) in A_set)
                      + gp.quicksum(x2[k, i, j]
                                    for j in N_d if j != i and (i, j) in A_set))
                mdl.addConstr(wpay[k, i] >= wdpay[k, i] - W * (2 - le),
                              f"c13aL_{i}_{k}")
                mdl.addConstr(wpay[k, i] <= wdpay[k, i] + W * (2 - le),
                              f"c13aU_{i}_{k}")

        # ---- (13b) Drone delivery weight bound at return ----
        for i_d in N_d:
            for j in N_e:
                if i_d != j and (i_d, j) in A_set:
                    for k in Kset:
                        ti = gp.quicksum(
                            x0[k, ip, j] + x1[k, ip, j]
                            for ip in N_o if ip != j and (ip, j) in A_set)
                        mdl.addConstr(
                            wdpay[k, i_d] <= W * (2 - x2[k, i_d, j] - ti),
                            f"c13b_{i_d}_{j}_{k}")

        # ---- (13c) Drone delivery-weight propagation ----
        for i in N_o:
            for j in N_d:
                if i != j and (i, j) in A_set:
                    for k in Kset:
                        mdl.addConstr(
                            wdpay[k, j] >= wdpay[k, i] - dd[j]
                            - M_payload * (2 - x2[k, i, j] - z2[k, j]),
                            f"c13cL_{i}_{j}_{k}")
                        mdl.addConstr(
                            wdpay[k, j] <= wdpay[k, i] - dd[j]
                            + M_payload * (2 - x2[k, i, j] - z2[k, j]),
                            f"c13cU_{i}_{j}_{k}")

        # ---- (13d) Drone total-weight propagation ----
        for i in N_o:
            for j in N_d:
                if i != j and (i, j) in A_set:
                    for k in Kset:
                        mdl.addConstr(
                            wpay[k, j] >= wpay[k, i] - dd[j] + pp[j]
                            - M_payload * (2 - x2[k, i, j] - z2[k, j]),
                            f"c13dL_{i}_{j}_{k}")
                        mdl.addConstr(
                            wpay[k, j] <= wpay[k, i] - dd[j] + pp[j]
                            + M_payload * (2 - x2[k, i, j] - z2[k, j]),
                            f"c13dU_{i}_{j}_{k}")

        # ---- (14a) Truck initial load at depot ----
        for k in Kset:
            # Upper bound
            mdl.addConstr(
                vload[k, 0]
                <= Q * gp.quicksum(x0[k, 0, j] + x1[k, 0, j]
                                   for j in N_c if (0, j) in A_set),
                f"c14a_ub_{k}")
            # Lower bound: Σ z1k_i·d_i + Σ z2k_i·d_i - wk_0·Σx2k_{0i}
            mdl.addConstr(
                vload[k, 0]
                >= gp.quicksum(dd[i] * z1[k, i] for i in N_c)
                + gp.quicksum(dd[i] * z2[k, i] for i in N_d)
                - wpay[k, 0] * gp.quicksum(x2[k, 0, i]
                                            for i in N_d if (0, i) in A_set),
                f"c14a_lb_{k}")

        # ---- (14b) Truck load propagation: no drone interaction ----
        for k in Kset:
            for i in N_o:
                for j in N_c:
                    if i != j and (i, j) in A_set:
                        drone_in_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                        drone_out_j = gp.quicksum(x2[k, jj, j] for jj in N_d if jj != j and (jj, j) in A_set)
                        mdl.addConstr(
                            vload[k, j] >= vload[k, i] + pp[j] - dd[j]
                            - M_truck_load * (1 + drone_out_j + drone_in_j
                                              - x0[k, i, j] - x1[k, i, j]),
                            f"c14bL_{k}_{i}_{j}")
                        mdl.addConstr(
                            vload[k, j] <= vload[k, i] + pp[j] - dd[j]
                            + M_truck_load * (1 + drone_out_j + drone_in_j
                                              - x0[k, i, j] - x1[k, i, j]),
                            f"c14bU_{k}_{i}_{j}")

        # ---- (14c) Truck load propagation: drone drops off at j ----
        for k in Kset:
            for i in N_o:
                for j in N_c:
                    if i != j and (i, j) in A_set:
                        drone_in_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                        drone_out_j = gp.quicksum(x2[k, jj, j] for jj in N_d if jj != j and (jj, j) in A_set)
                        mdl.addConstr(
                            vload[k, j] >= vload[k, i] + pp[j] - dd[j] - wpay[k, j]
                            - M_truck_load * (2 + drone_out_j
                                              - drone_in_j - x0[k, i, j]),
                            f"c14cL_{k}_{i}_{j}")
                        mdl.addConstr(
                            vload[k, j] <= vload[k, i] + pp[j] - dd[j] - wpay[k, j]
                            + M_truck_load * (2 + drone_out_j
                                              - drone_in_j - x0[k, i, j]),
                            f"c14cU_{k}_{i}_{j}")

        # ---- (14d) Truck load propagation: drone picks up at i' then truck goes i->j ----
        for k in Kset:
            for ip in N_d:
                for i in N_o:
                    for j in N_c:
                        if i != j and (i, j) in A_set and ip != j and (ip, j) in A_set:
                            drone_out_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                            mdl.addConstr(
                                vload[k, j] >= vload[k, i] + pp[j] - dd[j] + wpay[k, ip]
                                - M_truck_load * (2 + drone_out_j
                                                  - x2[k, ip, j] - x1[k, i, j]),
                                f"c14dL_{k}_{ip}_{i}_{j}")
                            mdl.addConstr(
                                vload[k, j] <= vload[k, i] + pp[j] - dd[j] + wpay[k, ip]
                                + M_truck_load * (2 + drone_out_j
                                                  - x2[k, ip, j] - x1[k, i, j]),
                                f"c14dU_{k}_{ip}_{i}_{j}")

        # ---- (14e) Truck load propagation: drone drops and picks at j ----
        for k in Kset:
            for ip in N_d:
                for i in N_o:
                    for j in N_c:
                        if i != j and (i, j) in A_set and ip != j and (ip, j) in A_set:
                            drone_out_j = gp.quicksum(x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)
                            mdl.addConstr(
                                vload[k, j] >= vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - wpay[k, j]
                                - M_truck_load * (3 - x2[k, ip, j] - drone_out_j
                                                  - x0[k, i, j] - x1[k, i, j]),
                                f"c14eL_{k}_{ip}_{i}_{j}")
                            mdl.addConstr(
                                vload[k, j] <= vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - wpay[k, j]
                                + M_truck_load * (3 - x2[k, ip, j] - drone_out_j
                                                  - x0[k, i, j] - x1[k, i, j]),
                                f"c14eU_{k}_{ip}_{i}_{j}")

        # ---- (20a) Empty vehicle ⇒ no truck service ----
        for j in N_c:
            for k in Kset:
                mdl.addConstr(x0[k, 0, n + 1] + z1[k, j] <= 1,
                              f"c20a_{j}_{k}")

        # ---- (20b) Empty vehicle ⇒ no drone service ----
        for j in N_d:
            for k in Kset:
                mdl.addConstr(x0[k, 0, n + 1] + z2[k, j] <= 1,
                              f"c20b_{j}_{k}")

        # ---- MTZ subtour elimination (truck) ----
        for k in Kset:
            for (i, j) in A:
                if i in N_c_set and j in N_c_set:
                    mdl.addConstr(
                        lmtz[k, j] >= lmtz[k, i] + 1
                        - (n + 1) * (1 - x0[k, i, j] - x1[k, i, j]),
                        f"mtz_{k}_{i}_{j}")

        # ---- Symmetry breaking (order unused vehicles) ----
        for k in range(K - 1):
            mdl.addConstr(x0[k, 0, n + 1] <= x0[k + 1, 0, n + 1],
                          f"sym_{k}")

        _warm41(mdl,locals())
        checked_optimize(mdl)
        solve_time = time_module.time() - wall_start

        # ================================================================
        # 10. EXTRACT RESULTS
        # ================================================================
        status_map = {
            GRB.OPTIMAL: "Optimal",
            GRB.INFEASIBLE: "Infeasible",
            GRB.INF_OR_UNBD: "InfOrUnbounded",
            GRB.UNBOUNDED: "Unbounded",
            GRB.TIME_LIMIT: "TimeLimit",
            GRB.NODE_LIMIT: "NodeLimit",
            GRB.SOLUTION_LIMIT: "SolutionLimit",
            GRB.INTERRUPTED: "Interrupted",
            GRB.SUBOPTIMAL: "SubOptimal",
        }
        result = {
            "status": status_map.get(mdl.status, f"GurobiStatus_{mdl.status}"),
            "objective_value": None,
            "solve_time": solve_time,
            "variables": {},
        }

        if mdl.SolCount > 0:
            result["objective_value"] = mdl.ObjVal
            result["best_bound"]=mdl.ObjBound;result["mip_gap"]=mdl.MIPGap
            result["validation"] = mdl._full_constraint_validation
            result["retained_business_audit"] = _check41(mdl,locals())
            result["decisions"]={v.VarName:v.X for v in mdl.getVars()}

            # -- Build readable routes --
            truck_routes = {}
            drone_routes = {}
            assignments = {}

            for k in Kset:
                # Truck adjacency
                adj_t = {}
                for (i, j) in A:
                    if x0[k, i, j].X > 0.5 or x1[k, i, j].X > 0.5:
                        adj_t[i] = j
                if adj_t:
                    route = [0]
                    cur = 0
                    while cur in adj_t and len(route) <= n + 2:
                        cur = adj_t[cur]
                        route.append(cur)
                    # Keep only non-trivial routes
                    if not (len(route) == 2 and route == [0, n + 1]):
                        truck_routes[k] = route

                # Drone adjacency
                adj_d = {}
                for (i, j) in A:
                    if x2[k, i, j].X > 0.5:
                        adj_d[i] = j
                if adj_d:
                    d_route = [0]
                    cur = 0
                    while cur in adj_d and len(d_route) <= n + 2:
                        cur = adj_d[cur]
                        d_route.append(cur)
                    if not (len(d_route) == 2 and d_route == [0, n + 1]):
                        drone_routes[k] = d_route

                # Assignments
                a = {}
                for i in N_c:
                    if z1[k, i].X > 0.5:
                        a[i] = "truck"
                    elif z2[k, i].X > 0.5:
                        a[i] = "drone"
                if a:
                    assignments[k] = a

            result["variables"] = {
                "truck_routes": {str(k): v for k, v in truck_routes.items()},
                "drone_routes": {str(k): v for k, v in drone_routes.items()},
                "customer_assignments": {
                    str(k): {str(i): t for i, t in a.items()}
                    for k, a in assignments.items()
                },
                "num_vehicles_used": sum(
                    1 for k in Kset if x0[k, 0, n + 1].X < 0.5
                ),
            }

        return result

    def _warm41(m,s):
        n=s['n'];K=s['Kset'];Nc=s['N_c'];dd=s['dd'];pp=s['pp'];Q=s['Q'];dist=s['truckdist'];x0=s['x0'];s1=s['s1'];s1p=s['s1p'];s2=s['s2'];s2p=s['s2p'];z1=s['z1'];v=s['vload'];l=s['lmtz'];bins=[[] for k in K];loads=[0]*len(K)
        for i in sorted(Nc,key=lambda q:-max(dd[q],pp[q])):
            feasible=[k for k in K if loads[k]+max(dd[i],pp[i])<=Q+1e-9]
            if not feasible:print('warm capacity failed',flush=True);return
            k=min(feasible,key=lambda q:loads[q] if loads[q] else 1e6);bins[k].append(i);loads[k]+=max(dd[i],pp[i])
        bins.sort(key=lambda b:not b)
        m.update()
        for q in m.getVars():q.Start=0
        for k in K:
            for i in Nc:l[k,i].Start=1
            for i,j in s['A']:s['flight_time'][k,i,j].Start=s['alpha']*s['w0']*s['dist'][i,j]/s['P']
            remaining=set(bins[k]);route=[0]
            while remaining:j=min(remaining,key=lambda q:dist[route[-1],q]);route.append(j);remaining.remove(j)
            route.append(n+1);load=sum(dd[i] for i in bins[k]);v[k,0].Start=load;time=0
            for order,(i,j) in enumerate(zip(route,route[1:]),1):
                x0[k,i,j].Start=1;time+=dist[i,j]/s['vT'];s1[k,j].Start=time;s2[k,j].Start=time
                if j in Nc:z1[k,j].Start=1;load+=pp[j]-dd[j];v[k,j].Start=load;l[k,j].Start=order;time+=s['u_serv'][j]
                s1p[k,j].Start=time;s2p[k,j].Start=time
        bad=[]
        for row in m.getConstrs():
            e=m.getRow(row);vv=sum(e.getCoeff(q)*e.getVar(q).Start for q in range(e.size()));res=abs(vv-row.RHS) if row.Sense=='=' else max(0,vv-row.RHS) if row.Sense=='<' else max(0,row.RHS-vv)
            if res>1e-5:bad.append([row.ConstrName,res])
        print('Warm41 linear violations',sorted(bad,key=lambda q:-q[1])[:12],flush=True)

    def _check41(m,s):
        errs=[];peak=0;biz=[]
        for row in m.getConstrs():
            value=m.getRow(row).getValue();res=abs(value-row.RHS) if row.Sense=='=' else max(0,value-row.RHS) if row.Sense=='<' else max(0,row.RHS-value);peak=max(peak,res)
            if res>1e-5:errs.append([row.ConstrName,res])
        for row in m.getQConstrs():
            value=m.getQCRow(row).getValue();res=abs(value-row.QCRHS) if row.QCSense=='=' else max(0,value-row.QCRHS) if row.QCSense=='<' else max(0,row.QCRHS-value);peak=max(peak,res)
            if res>1e-5:errs.append([row.QCName,res])
        for v in m.getVars():
            res=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,res)
            if res>1e-5:errs.append([v.VarName,res])
        x0,x1,x2=s['x0'],s['x1'],s['x2'];z1,z2=s['z1'],s['z2'];flights=[]
        for i in s['N_c']:
            if abs(sum(z1[k,i].X+z2[k,i].X for k in s['Kset'])-1)>1e-5:biz.append(['serve_once',i])
        for k in s['Kset']:
            truck={(i,j) for i,j in s['A'] if x0[k,i,j].X+x1[k,i,j].X>.5};drone={(i,j) for i,j in s['A'] if x2[k,i,j].X>.5};route=[0]
            while route[-1]!=s['n']+1 and len(route)<=s['n']+2:
                nxt=[j for i,j in truck if i==route[-1]]
                if len(nxt)!=1:break
                route.append(nxt[0])
            if route[-1]!=s['n']+1 or len(truck)!=len(route)-1:biz.append(['truck_connectivity',k])
            for launch in [0]+[i for i in s['N_c'] if z1[k,i].X>.5]:
                cand=[j for i,j in drone if i==launch]
                if not cand:continue
                seq=[launch];energy=0;payload=s['wpay'][k,launch].X
                while len(seq)<=s['n']+2:
                    cand=[j for i,j in drone if i==seq[-1]]
                    if len(cand)!=1:biz.append(['drone_path',k,seq]);break
                    i=seq[-1];j=cand[0];energy+=s['alpha']*(s['w0']+payload)*s['dist'][i,j];seq.append(j)
                    if j==s['n']+1 or (j in s['N_c'] and z1[k,j].X>.5):
                        if j!=s['n']+1:energy+=s['P']*max(0,s['s1'][k,j].X-s['s2'][k,j].X)
                        break
                    if z2[k,j].X<.5:biz.append(['drone_unserved_intermediate',k,j])
                    energy+=s['P']*s['u_prim'][j];payload+=s['pp'][j]-s['dd'][j]
                    if payload>s['W']+1e-5 or payload< -1e-5:biz.append(['drone_payload',k,j,payload])
                if energy>s['E']+1e-5:biz.append(['drone_energy',k,seq,energy])
                flights.append({'vehicle':k,'nodes':seq,'energy_Wh':energy})
        obj=s['cT']*sum((x0[k,i,j].X+x1[k,i,j].X)*s['truckdist'][i,j] for k in s['Kset'] for i,j in s['A'] if (i,j)!=(0,s['n']+1))+s['cF']*(sum(v.X for v in s['earc'].values())+s['P']*sum(z2[k,i].X*s['u_prim'][i] for k in s['Kset'] for i in s['N_d'])+s['P']*sum(v.X for v in s['thov'].values()))+s['c0']*sum(1-x0[k,0,s['n']+1].X for k in s['Kset'])
        return {'passed':not errs and not biz and abs(obj-m.ObjVal)<1e-5,'max_residual':peak,'row_errors':errs[:20],'business_errors':biz,'drone_flights':flights,'independent_objective':obj,'objective_error':abs(obj-m.ObjVal)}



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/medium_02.json': (
        'c-pO6ZEw?97XH4{{)ek-rAe1GaYA3{AU@149cjga$_S~_&WtQ$yNPM+WNoLkR7j!FZGpZGQz!$aP+%yqr6~)vC4H0F@BE0JTqpU&U)XbfW5;$JlXRF5Ot9~L'
        '&U4N^Z}*t7KmGxswv3uSpAuzO5H((vGP;yj+P+3(<elTKKAI8XahtKVh3BV?+i#8A8>Pa5ky|aVUc*zjQ0VmE{@&l-7WV8@IN98XpWZ94A5<3C@ytqj?^%bj'
        '_^4PY7)u2_Gl%D=@!XwC?n?RXYI!S<_piaa%Hz9$dGfpdj{cK1*fj8yrAr)P$)?X=5P4l1ro@(Vcw-Jv-!XDK#?-vAwDxIt8c$CcH{r*<P^=wM$>o*l%8SkN'
        ')`QZs>N>=;=RRzGd?K)8(uK>PcJGJc?a1a=d9n;!%2)TwxkY>Zw`9G@j&Ujv8>(-M+q2chCOEz|UEbR(&umpDXDX9(WbdmdMt&jm@%4wT&_(9RMK;5Ywtv_X'
        '+KJ4g4w=T%48E~aFSGx{R`x4aBFj6S%g5L7m8H_F>v(^{cazSJCBu@bT30)&Tzy{J`wub2{=abked*pce7}I#@7bG}4_l|$tR@P-<;HEx3nDLR#OlMGDsgbO'
        '8d&{%`VwA`Fznb+SPEab{57J`Lj>3~dFkd_dGci?cdvXfiFa2+unJV3Vme}<cCT9k2u7?ihB05j+s|sJ@_DehA6N?jmna+9URl}4>yM?<!s|L#=0W-HjtA}b'
        'oU|W+Ruv!BVqaNMR4AU>DDUq_iHq&#$~VSK<L@OCbF;Ge7NE)p%cY%H9<;cH7PrxAA$SNt>il8L!Zoa==ax|cf_h^Eh>PqP1VGqJX6d<uLT-n~Py>izb}W_V'
        'gs{szPJqDOBrMXy!350E^05R3`O%7wA#s$oBE%gSG}<8j;f<e2z<JYO{ypH*a6|vQ{uG^Zb2RdE_Aa7NHGAbD_YyuPQJPpQD+OGbtJ`fXZ`#5Dz{*fn0AnF<'
        'Okc5+Gh|9UbK6*3q08`Go;oNjC~m)`o?IuvegiIE&9Mh}jk|e|lRGy#2;sS(@WwUJ0`eukzicdQ!f#*(+0@n=>|c6OfHGmc`qjtyGAAi44~ExO_@%q;?<8nk'
        '*}%W<l^_3`GAeH8Kvj@c4d$skHZhO_w)prYbSZY^QoQ{{%)y?nF7C`0cYel&pYdb?bodRb*TDiPKp&E$GAkMN7$}o|>Jyc19p7ES@86VHR!W6u#)F4-^6>h5'
        's3P<wP#b26<C`9H*46;L9g0nH`$pxLdCxIfBIyzv#;idm$^h{O_o_gk(!x9A^&<#yC#%xid}%drmBX3x<^&{Jx{~tmb3oZulLjg6Ch)|Y(wiNCs#aHY0@c;a'
        'I@{F3iAE~*6q^-wv8e4`U~O6~tE*?`${SZ5pv9eus?9C`CxJs<yox!ct66@CO)IHU8iO_iP#d;EK6Tse^tpfFSM#OWys<e|`Q>T#kUfq(D2XY7mAOntQWCW$'
        '4BkjeCabdor*o`EdLEi(?DyshP3II|G#8m2*ZOjC|EBS18y{SSX3dycCsAd3Cparr2S1oM9!-K9R+e(c>v0!ll3vB6#HU1-Qv_B}(~8Jy8Ax)263<x_EbqKE'
        '?F?$;M$TBu<GFDV>_X&HiL@%|Ng2*kh1O6PRTBk-msg*Z))$R8x9K(@TY0cdpW}lGAXtlhgf7=CTLWVCG;5mBYa0cHstMrsMmrJbGFC*%$}FGN^t22h2+{yb'
        'iAu=5#(v-K(&rQk*^QJ1{yD3e@~lM}PO8eR=j2-B5_=YfoDn~iXil){w2`wer~wr6gnhGU=EKN<3#|`@oZ&u@Yz3;%?R@MxOUp{`Auc={lB3C1^aKD8;7NzB'
        'tzuG&UQE755(;N=Z^n7CXoW0a2h2EJ%h{kehYI^$cpqN_oSASTy@IC>B%`2vYe&tcGD*%a1ZiF(is)HY^hTc`X3{ze(bVG;e&&1FG7?6km)%CNgR&aGcxth{'
        '^4tf*UitlxfFucFM9{)W5M`p&P$G;pQ5}|GJzOBgFskKmw@5*%!pfYkN+U!PX=}_pSzcd(42Aa>q2!ZlxweWYA5|u&;R!wV1{un}r$Un=XTXxsqcqG_&RZ%y'
        'aKeF4YdV_|Rdz^5|6N3Q{u*@I#`?Q@4lZqcZ?ObVR75o~3Vg&tIAsYK5!ett{EMQLNb2Yaf_h83jCS(Q2i?~_3HqQkA_}a{ndC15QQSKyEj)MT%bK<55A%Q2'
        'a?KPUYe-?fcGb(l6j6ayIVB;oSw#RAGB;xOOdfj=bEz!Z8|!wemQ^I3Xfh<by~8ylX)|`<toBHE3MFqTho7!G2LOJq03;+CQu|<P6iPfRWL3^RaB*>BB3*u@'
        'l7XBYJV<|Y`@oL}m=aECFq=v>5PdZ6Z;oj4^9G^9X@YGmT$D5VXanh;#||SM?g&jtcZ5=q0hkEW<ICbt(I%Y&ZXS4I4Pvtz7@y%1WDg+I6+a9aYLe#2T!fP0'
        'FWx^i5`k8*dy2`I&{O!y8))Quze5`Je%i<Q$)qK$fn5J+gGw11lK)IfWdMU}^><X*;JG01vnPUnMEe?$>|#3oNj7C3+MAK7ig|DI6Wre@KQfGOI1B{3AH5{*'
        'o0sGp4@<L?zEQw_+t}}!cxQt!4A$8`km~H!>GRcMV_mz<Ucgm8&NkrF%e3yB)}%1lF-c?Dz%7}><U(f~5s(WTN@XI4%YOB}u&b5v<<KbY#QjrVka#+6D{kjV'
        'SK^rscm~~#-2oaz_w}^q7=QV$v8TqmyL(zM*LLQ*|JIm!Tn$ijF5zdaEGw~sn1WtX4X71I;lGxdSXV9b6^2edf@x$Vekhv>C|HMNfamTs#UP`Sb85yMzwcn0'
        'wTQ*%b9On@;nYTk0oJMSp}j*Pt6{dETc78?=}=<vj-j~Ya}Qj~+#@K`IWvwAEYRSmRY6iXoz{nl<K<}3OOI~!Vo1kmP&6TN6brMZ-518fKAxYAGb3>ZPZ#jR'
        'hY-NU?N|8VYMUow?c1Mo^6MIo5$-XkeLd`ZBCcHHr5|&@u3aAC<sg^RMAy-=5=mYWm%NPmFcx9zeW#9SJdkK_0MXvau~vC9k?wk)@uqkl4d4kTV}dQ(GSis5'
        'KWoLJodHaHgOA>Gj?Eo?+>dBy6GXcLiFOANJ=QwUnA?}EqmMVivpeYMJtnI^`ra>O(XJ+#_5?d=kV#{n*k~@Ce4Vtr38u#a!@e`vNqfE!(Po^qH~8?GKrd|^'
        '_V5>9o=iPY&qG+rx}druy-ny5V}gAn$cuXdT;mHWax~K8Dev~jqWUic5GRh>&!=TMt+1y}UAigTHdQ1`p;t){iwfxg98H0i&Z<1YO1S@RN6k-aD%aetcAho2'
        'h%p|nYL@<ck+w5@^h`Q>MnvKW$LpEy<EV?Lv)B%zu~o<s5Y$AJ=|Qr{DH=M%|M0^Z;W#?OAW7*yk0f}MMuTcvmK2`+k>FGw3F4px%@nj1$5Eyii3*%nf=-`R'
        'QCB4qx-gXFv`eCzPJ#hcSau9vflT-Vk>OwmEQft$9!f`u<T8NFsR8{2DYdI+qZjRm&0Xj;rzANYdMQ%}Yj})?wZ1H$k^~@c&L&}Pw>3?T@>w~X;>bLhPGQfd'
        'vx=Za&^M`6bzU7cT}_J)rbJPXo(BQY-=eI-C&@fhh@ifI9s?sNoH<qQAiAF>Hj%lJ8rOk#i%uA65@FSccuqkVflwkf3VM^NG@xo?3Vw(J7(huN0Mm|Fl{aVQ'
        'Cq#G@?MGVLxt1&gTMmoFm<Whu!M1c4BD*5!ucrS2F*5Ydl0D|>h~}{&s(RQQ#+zTVQ<5y{TEuMaz|}ARANg2nY5'
    ),
    'instances/I002/medium_03.json': (
        'c-p;MZEw?97XH4{{)ek-rAe1GaYA1Q@nLr9NGldpMo5)*W@H)LO-y4aV>_j#LJBY47HDaQX(<DxP+%yqr76oxOG;ab{mzfr$#s%X{DnQ&*LG~jF==PC^MMKW'
        'z0Y~hx##U3GycavAk>yqvu84*%nG8$t5QyvvP#>RXq>!rz17EZB0O$0HaGFyl(F#ISlFnP_Kd=6b@d9Kx``qu{`U8Q_O_^RpTf!JKK%Gjb$ze4xQ=I5syk0Q'
        'jKv4#Qps2<;h9-HH;rd+)e0A@uUD&^MZ9|j*3}-~2FzpM40H?}tHWl2pDdl{2un75=B&u;(g-ECRKOdvc>0!6*fyr-jHR_t@2BzfgmE2y+=(RG5tUqBnXWy1'
        'Tiv`@d19?YJbU`X=Ep|@J1(8Q@ag^CNU|L{{A!PuVN3P$PPMS;tpA#<7uj)6<za*Mw!C%2T5N*jo72^uo$AbHZE~hIIZO7wcw`jkBOhOW*o>TG4xM9j+*tdE'
        'O`)C0JnWKbEY09+D~&P-K5XW{U?sA=)4lxC8oszxd2to*P6Te!+3|E#GF9tpN43jOD?9%trr7-_F21YWxq|PO@cJER6Z2v7IGfi*;n%_?$MS;6OB%8I2&YOM'
        'oUH~{|CYXl*P{$OJ{*;zXD@t-DD*G^Hcei+zE+)lUMt+G?oHzNs}WcQDo-&TiBIpZ+5!khqB({!SHfFQ>ZkH~uw)R}J^;>BHn6?6vWwRrN|pJS4Xn(A3f!Fx'
        '+wD8)AOOu0AJ-CJ*icj`p4zDH?#79Wy)RU+U8-DqCz+UUYm2V|s=Bva*?!?eOWJ5j2dy502LPnbAGIx9$69)78x<g^H#UJd$Bsh)MEzuzp1LR$wrLDCff!-O'
        'Gg(fEdd%Yn2;EJ>B0CaJzznSbOHh#S?dTX5$5=Z;yn#WZ4bmUp_>lyhKm8To0WJ+U^xvzG(Qz+Fqd4pABKla_s|dN5@G*(f#9CV^;nHlwZe#haBMboS3}pcr'
        '^F?F&qLZ8<Q{tHgV{L^l!?Q)|ps=94^_+Tgg9PUdxVV*L_ih`vi#{iJZ*mdBvp?dEE1(7BOMG|Pn12huff-~|M{BTu<yi^Jgz@5+0OQM?q_8{~URU9l?zO+0'
        'pmA{n|FTnk_%F(+yj1{IL6#NFQ@0#qAO&pk@loV_;?VhI`_Y7pJzZVizER%(373AtlO@pMSEycl^Pm8INRG;^WYlAzOa`e>RCaWHa}mFLRb5%Bl%5#(?l;K8'
        '>+hh7(3e1Mge8t|ddw+D1MqezHs!5rwV&sF$7GA7OB@)p2AL>>#2dV;LV+stZ;Y1@Ai&+MDzA%`)uLSvXR2=}Aj#5|lz+bq%Bh+(NNG2LCtg)vZ3C25UC~k0'
        'P%j&7Qx7K^snk;(R@BAfj(35zX|c3c&&*agF1tX>+Y^?}ZT}~MLtWg$oYK`iKg?#8%ovS9hXJS!+aRBM?RMhyKk$pW%8jD&cB=OCW9yK8jyxoZ8G)6#TuxF_'
        '^(GA7NJ=iRvjV4ctVVhsnq{2#<_b;c6kaqJnH|^qa(VZ<@n8$@U4~}Om{})LWqKz#D^&;In=>9vf*aPB3dYMz9?B%WifM_@h%BcFte|EUk=1gL<c1`kvnkl#'
        'd2`ww)W)@fu~fvfmq4%wk;|mAs-&l7I7<~;LtRu&6cAoreN<UrG+r&xZ9ukmZ<#*FdlNvg9{C7es9UxU#OhhrG@;)%3W`_>U}2-3i1QdLrsQRo&ue;C1`q^k'
        '0A)la;$7psZ};eP97UW)$_D?O)l7Nzq8uk#G8;L0)_BC8LJ@bw52soaY&vc1lm}`MMSNl3Dw_E)Ht0d?M-g|p52p76)$esa_Oz{Kt#BWgo(#+J^nUaN03YBn'
        'm#+K8q!j&_e4Qi|&hpNT`(m*lvU~$D<8m!`gWeh{?Dyb(d<k%7!iDq-o;sM0gYNq~YA%yYb3q|U^Ab@+&#R(8`UEkT)lr0|o`CQ(-@}&CC>p!qHG&hAR{Y|r'
        '#p=q_01Rj4x8DPjBt#KGiy}dkiBiL<DAGiAM1u8jffS>tp1-{!1<8VyIbD@Ti6qk2n0d0gz5*Ev?=C{gC)ILo6;D2>O-{oTdhAUylygsoCPmJHC80-YnycKm'
        'RC?fq1E1A&HYcj=u#En*i16GM=(3IVH;o)T+63NW37)8kYHAGlh(mD75-=jL5qkLNL@AZl(IEu&mUJ2I<Xr%IpnDSZA!$?;ScfyoUj(AOvsama>du#SYtbL('
        '|ET3!DL(d)!hG$imqQt%0;_ULN@Vkj04!u~)a;pj_8#Ffd9pXr?N%+XNIKDESoV5{XGYRyY{OaYknR*p-ckWSUUd%uf?NSeNHV1Mq0AVRcvi@(oOj^j;l#wc'
        'f=H!9Ik|X{{$^n>hzFPwPG~5f$utptI2mk?c>41Op~7i`Z7y7tbNW~l>7Bg?kq&o+7NomEDa-&&jOhtv@uzr;P60O$Jh29`X$8h-xP;jQ$aEzSLWY{8H8SU*'
        'WCV*34vkc(6`Y=8@;USrLGlKhx!!M(M!lc*F+nnE32P!ZING36Muz1-lTsPNz^eYP3L8Eb1b)s$Fo<Y>6Ovs_XE4c@%tL!KGF36}Z9#$un&n4^2@Hq9Q1_#k'
        '#9i}}eC>Ya#$;d=uwOU#dnVc0Bn-oKb`Hdvy}EtgDmM1D%j^X_<>OQnK7Gvoebb&4hC3!{EStC`bC6u<ZX-f+VN<D0>|oiiu^0BVGJzbLrJZDO$_o=ur)}k}'
        '0_jS8vjN|rySY0+gXq1U)*a(7-!%8sM0a=3{>!zKx$eF;W*%ArYR)BsjFo34RuD7LOR6EY;xPQTZzlFti+qKlQ;%>OIf)<6=RykB0U6-gTP-ojspOnmF~@H^'
        'm{u)f^ZA@z4s<y6kzt5+8hdE}P{?kWo#*!Fxvx5uM6zQz>H6FQmoo1NigeD5>jMik_*qqu6i%o0A?A8H7WUGo8@(9PF&Y$2NF3$TjmrCH#{4dxyOCr@lMJ3N'
        ';rsU?fXiDi@ZRM%U&K1MKlkL<GaMt_6K?zZ*(YP3WaH!C8}n?gUmoGz5SP(J&(X0GO`z_FIqM<Q=sOKWlOaTVW1S&9d%Rk-#<R1LXCl_!0?)%CJbPk&Aw0n!'
        '62BACo)(C9hM#;W)5QKwnusxtOp`4geODOMgx6?3rhQ(itr6`E^3mQFh<1mbeVC7e!4E*RC+O^3v1m`2MSVfq5KTS5i<2@fMN{vAE!q?7-oHV64;uA-;Rfvu'
        'Kl<LLOyMtq24w=%sBb0ff$ENRwV+6X3AK1KG}aFPKlJExdARRWQRDXkNHMO;&u3*htFR}`ywOelqfHgbQs`8&Bcej;zpEwCvU!y!SSjzn?5Jm?x|7wzqJErp'
        'w@5HPu4<nCYmv5-eEeiKeo{o@D97u$?jxv+r<2$YqOo1Z5fIcwl<PsV$SE2+$$$6VN#O`O$skGTK7%B9ltn{oR+bc={E^~R9tq-*1g#V_6-Q964~Yt#R*KG^'
        'RZ&+Z5qdC`=Ct#onoWZNR9MyvuRtdJfyijE1D3-+G7Y5zL~<2C=FEV8fRx%*v(1YSz~(M=f>Y9*4xN;#gFQM%BU*o+&qxB0Hz$*@w%eYi#`(OQ&v0ZKOlPoX'
        'vUx?&V(6<(#+p{gO;^+6Lm5%j<7Yqsbhjw4@M$v56k@3Vhh8v(!kIJW4x;-BViTDgt#ci0x9LQYCJ|Qsi02e^4hW?(W1u&gNdu}TX5fb?fB}>g0x<1}rMx*Q'
        'KPtkb_yE$f?zLnY*m6W9#za6Q54NSd5ZM(&e>MFNh>?+Zp6oGCM>LNOQPrd7DBk>zosnco*J5U42d;kMe*n^I3;'
    ),
    'instances/I003/medium_04.json': (
        'c-p;MZEw?97XH4{{)ek-rAd}FZ*5vSh!3+n9cjf<l@U^<of%oib`z7>$=FU`sE|UT+X5}^FoiNuUJ48a7MilWw4}6^*zf#^om?mR#9!ERePhRV95?AmJ0F-}'
        '-}{{BoO|BxF;jp1143OnC3_|#NDMEioFe8lF)Md{iKfUq+goiiC&1$_eQOIZ&FMGZ=r=YirG34yUR}S0=dPo`$-n)5IM@|(?UPx_*oPnAu5RqtRyOd$T6OnH'
        'x4!bATq^0SCA_eRm*(-}&066?_04*9tBCh5!MfVRTY&lXx5M4TUpHX0z)up-v4ka)J#$vzG;xd)TP@(tMLd5~FYM@ZOZw`I&mZRT{EU7Te%ubkf{044uFcn;'
        'y{m5Btvso(LmYGZ<JPA~JToPpJ^%T`oj^Q@EPk~|_h3u);%>FDVy*v%tQVLmR^ebn{cU;sT79trj<3&GcXz7`TeaDR+Uz3P`|^=qTn>DC^>HgO9z8P7<k-pJ'
        '$1OfcWcJu(>Z=R*%38C`;g4JSFBp+5@3k+Vet|EnR$gAldo!M!G-fIl5)IW7K~%f=w6gneVv4<g;^O<t?MwJh32)rCHbp;fonZ2+!2ed5wk*#JoTw73kFko#'
        '!r7`|_3!9Qcs&tirqUrXboTt0h(f0cuwnAb)fd&-=e5G^>i#VLupWR_pz>U_JNEg*Wm5pbh_%Mhmr8j1N#j%w28(-vbpUXVvVrZjwLQG?P^>J!YGP#^l;`fa'
        '-)`4QdjY6*@ewulg$YH4;<?T0-d=>b*oQ*(%5-J=y=Y**tF62NsOtW`%Fas{THHj7TWF0CJOm(h{*Y<m2G;6R)2IMJy|D$vI5PzS5OR}QeQKjn*r74h0%DAr'
        '%4AtS<S>sNz;`zZi|m*`0VA|LEI~njFry<aOfqJKI0J)58>BzH`4b5^cls;72V5F%=)adAqZ3Y!dU4U(Mf9m>uOj4L!p9&=6Kid)giDJ}yY+kTEMWj(W~e%V'
        'zFgGjFIdSLG9_NPp}$z8%kW~6Iw&kCZ$GD=+$6zz11?_AvHQ35TSb?X+c((=;l-cu<|WVq@+H1=PhWlqzkwNKQ%h^Gf8|*T%7p&%R}bS$tSB=a7+zE0m*%v;'
        'ouGbU6aTtfefTfRsJvYORY6ugnCEU<#6Swz;?twRx!93&@!;{8jXhmm-nmxZ`5Bjf#<L~R;WwyW`^%sJeMpYVsASY*piFwHPgJ&ae0u@Ee_dT$tCXJTckegJ'
        '!yE6RiqMxpZHys~Z+OfpO9SwBC^qHoE45#iT*qXJq)RLqqXro$Bg7k=t9*ef%Ww5p4<NwptSWDcmGz=o4i~ELW+2JZm6ZRW4a%yTG)QSTfoEP<Uhe=@y}F{~'
        'sHt8y*`^UrG*YRjSgfdvMJ(?EYtv#`U%jwc-MnZ6E$__KZEpHM2^{L;b<8<U$#ZEYD`zHY3|b68ZP*6+)M>Yqr~iRpE>*4-^>=f%Umn*F+2zQiqLASkiOuCi'
        'IoW8!;EgEf@*2al8q27p=b>4~dT*>yHCE;XW0BEuZQLvGUDY3K<Nb@!tmz9IB&rPW1ZSn{;JZuugIRFH+G;_6HSM5G(yNdXxs1TDGSBczRu&jF2T5*J<XDq}'
        '>7Cc-?Ln<yDd?+3yf_Vl9f)iunN>tBCBa!L&>CujVxWNV>iVO~#)|&>2Hgf^Yj^L_=Xiex2sR=gq4N#PHh>r{%NQnf+eSu#dIGqy86@Hy#tO@MiQ)39mX!bm'
        'K^j0AK@K?ASnq=leNLc&)kvA(2U*RKXD-UIVqIo4C&wCx*i$HAkN9-5J;8?4hEF-5Mo_>N_U)n>55pr4v_TZGhx<sX6R1I_^D(DQEo+7Qxb!3~MN*yU2>>p@'
        'uWh<^ib*NDF}VgwD4gZp1^dOK6S7<raMb2n_6EH@RM_vp`}7LnjD!p66+Cq$6#?BlJ8CwQOR-)dNb?d=M9V9JJNkGbm(@^!rXG**Gv33Ni4dAR?=*rHl=b+<'
        'b1T)grydyA%I|&vB#{pxf)+x&AQ7d~$q-TnWlV(iaDfy;sFA;&B6+b6E3uj)P7q0?tugXsbz==O6y95bl25ATi*-Evpf)=XPw26?$WYcj6`B+&2bP2$rDd+N'
        '-%{y;6AoNf)tH>1Flh<>X9eM<OVDNO8*iIAIJEJ+#S%P07L?>9@DWDglto}fU<35<#|1H&($EnE^_FxQLGsQ6-P1h@`lvV|@QlTo<SznI-rcV(Kegw}hPCJq'
        '<A2n0?Gzt#NMXEo)XUKfQGrodIVmuCnFkgUJ7M%pE_;u$nLODW>$9ttmqm?el9rs_;h2$h={s;%yQDjXlDAsGkJs%3054Yn5~2jDeKa!(C7$8)3hNxWI5<Va'
        '2`^G9Ursh2q`$eb@5KX52`4m~&tzJN?umPwBa%AUAXGR_u&sp)Qcjy}A-(tLVWh(yp$+M_Q1UZCG#u^sWbvm+n@#~Y4?Ob%VzV9?2XOJT2arj`4?~8Uq&+g@'
        'P%^y5dxu8S*9uloG5Z{P3NLvhtz7SSNTc3Q`xq~ow1l;g>m6-SDFbQg&!klPFsN65TZQ$X3j#lDBIreQum#CPwAY(tTjrs?8JVgW_ckxV!>#gTH0l`+BfjoO'
        'FNu4`CHczz%C%X~C}6&6?f21mZ;LSW*V#Id`s~&2^Yvn5Ub~E5z)?O<wcs-l?c6ubNuj@ElE$)yTSgC)3+-)$PcCdJH5xu#_G|8i9j%NfhgNAP?w#`d#M5b8'
        'dAmTm64z|NHRx{b4$vSvucr;i_{+DgJvG+X*WY=$wlde9H~PZEdVm^p2`^*i8Ij?I4D^zUPp#;I|2k%3UbV<q7&`Uvr;!u6bUx=(unx%pFWzj6K~5p()Q&lR'
        '-@&wN5tGkBb~)7HG)9I#)@kmc-9sU>VYZ%|pXa{nmSgemblmp22QFpK5ftg1qqYw$(BNkkUX)pl)`zg|<)q(Bmu~c8NXKYUG$C=6OV=tNp6Sbbc<EX^IuVcJ'
        '`4YZ=9|E|%{SxnA>~ck{b^EhVejURx!aZiUuZw-$S^M4ekA@u%)VMst%TYF?3XY>=M6xIB$e%gmA()}rcbbUCeTc^T!#zGsd&2QfiQ13GA{r0J+92BFLo^ZY'
        '^RsAgxVLkQ#+!-8!ihGB_WD^g;XEl9)4uRPr$pn<BQlS^zYU@ZAEHOYF+YpO4s-MgFN+SeLA1}$qH*WpPP+9-bbj>xUKZ_XgJ{1G(E;CB8gTkWdpr|fJbT;V'
        'dDMqzudj!K1NU@Jbij*fUmHXRe27MUiAH@43V&%gH@P0dO2z>-&{pn>Mg2T@-~dGu{|`la!*N$_x4slLe;$CeV=MezR+6$ZbJ9o*eKc6R6oD*-MkPBY$fW$+'
        'Is!GDS2%)|bpFGRhN6v#Z-i9CNDZ%uMO|E#JpIQaT|-=CC>t3PkTAh=TCVRHN^o=#+f6h!t2hFJs(^C+ND^3CMMK>8-w*M}&`=bKa^D#w!lNu2RkD&ObL5XC'
        't8j=HMn&kPpr<&7asx<^;k1%;^sES)A_~xgp%km06O?QU44}ZWqwor3!XJoC2D@Q7>?6ZaIzJ>g0c4B}==Vo4s2E*dWEeIl&`DNKu^Kc|h7RWB7>%iec`hUJ'
        'K;9Tk!rDG_lp5jkQa;0yVK5!Rp2_BAUJawKGMW0YI%2q*8X3(9f)+Ug0-(7?d6`R*VJ06&gFhYxBgm{VQtl?YpCmSs*og+$k)TN@gjA8R8bll`qj4aV%uIsb'
        'WF!r!s*r&n0uKg|lL)}nV|C??LHTh39z}+cnzgSb%fOan0x>26B6+Ya-G#`mF#4<Ee?W{(yz^v_aXNx=Y>28JGA8lHXY7n9iJBTV`Z{p+^Zx_nsA>2'
    ),
    'instances/I004/small_01.json': (
        'c-pO5ZEw?97XH4{{)ek-rAd}FNz+#b@nLqSBdu7fGD51fGb78`ZekKU8QbX#6;dd4TcB^lw3LBTC@>V*wkZp=C4H0F@BE0JTqpU&U)XbfZO2X=lXjL55OVK*'
        '&U4N^Z}(*EkAFa@C8MM-r38uL1(j38j3%b#mM_s5S#zvvqZt9dZqavk@cfj%_*P%sDix0O+**0<2A;Zu0_Xqs_x@l@sOFr^O2#?-?0$LksIs()XI9Gx&s+7S'
        '$HhWHUoPO8IXpj&=k8W=*UE3#$~$>{cmwuTp4<b>ufOeY?f<$8n+AT8c!eb_ne?U00;h>Xl-P0(Z_VN9yLxU<pPJW~*FWt~<LL?gHhj1rXbU1Lxx6}EdAVKQ'
        'd02XG?n4}N@x#u?r#v$zUcUNi|3M%YL^i+5(-k;UzJ5^7E!q3OA^Qbpj8!-|V6GN-XU)w9IKDGoJ~$}P>{KRaDwA{M?8Z|)zYzHN`om6OIC^TB$*`lr4?BF2'
        '$ZU7W)R$-Qt<`#&{U3I+Uoaxs-r?LnzK*Xgmo{$V!wJtr8Z(v%iH2&OK~%Z^qIB?YVv56m;{5y4{Tui}0dL;74@E!hoMW=8!2gyTw=K^LoTw7353!2K!riK1'
        '_3!8+ERRH)v1CXLUB3DyqR>eKY?!=sd%ZmQs*<~3KAOb)YXR5=Do;gQ+dl2zv;+{0w#FFxd;#x1uinb%!D3!u#{jrO*}(D2>LK2IB9<0j*Re7#%JX#0?{v*g'
        'djY7X_=wu}g#|^0;;F6j;bDZh*nX~jYrHi6UNkVbD@$(ys(iFk+S{l>i&<zf8?73GCjg|*AF?c5#ae!085JO?H#UG6X2u`@LbYU;UpOe__Gk<>fEZ%NQfZbC'
        'xy<7P@I6h!B0c0!zz8i5OHhy>tmsGzql^_H?!chY2I&uP{X_z;HvQ$_11=3W^xvD$&^b3pJwIokBKnxwD-XGs@G*$e#9CP`;KE$pX?<ne76t%ThB5*4g}gp}'
        '%}&mcDe=srzP?Jg;ki6@P}or1eMLRFPJ+DxE^g-7qkH<je2tSk4><_oxu5XX4bTGeC4R7?FKokSU<TRL)*9?zdRc%np>O=^VSI@dWrhR8YYKeQ-1c`8)UR#f'
        'Uk}Pp{zVxTcXOaB$TEX@>aI-;q<}3xJ`G%HJ9Q-%Jlp1APj?shW{Z12<HFB)vH&{#2G#3m0TiHLlB+T*8TA+_lV0i*m2Dm0UBmC+lvh_vh3ERiM|JY>=6k3j'
        'bP=cxF~so=kGWuL0NxJ8rnq~n^2>b9HCZC*78}N>K?ceI@do!UU!c;$JN@-z2yiE>(%XD#EpL^>nez4oBw4zX^6zy(*;SJUDeWfk#GBHaJ%BQ+D>{qn>Sdj6'
        's^LT<m3oTJin>_D_AanCEtcl)nYr@Tbq8p1Z^E>><^LpbsEeDJQ<{?Hl1y4ojnWvj8Gzbw4DzYlZs#xl18>ZiX7l>?ROOdv<|WrS@}MZBct&C~8BvZ`n=n`r'
        '<xEy%cvfQ>mGnF`%h>D24pn1iPB1nZ9oObc@$k0(co!dChh|Nm*(6bAcqce3RR=$u*B?)U8&;Nc`s;BQWs+Wngvg}?hLw4SSJJY;s2NCdgCfUT6fEz&Gwlp&'
        '{Z>w2&f~dp5bQ!^Q}MJSY6%JMQi0Y`6BGjlgqPQzmNu94H;eQbkgYsiq2J@92_RUFe1xu6En5X*v@~Owu+}y*3YZCCaVto~xr`N-vl7E)RV^(62!b?#Qi2?C'
        '@3Gf|E`83SfZa%0;GeUaA<x>BVMSABJtx;5m)Hv^;EecWyg9*!(}pj&paxK&ChVI<GrkNDxX^l0z!~lXiQ_=^x}A@?XlYr=J;H_ONhy*zj-CKe1NgN=*W+SR'
        'inW+rl_V6-;=zpbVR0O?Tpe)K;abiHy*X4k@51}|8sLnC3+WX+bs!M|-H&(GY$}sry+V-YC8CIyRfO8;<AqFGLjjt4Ji^adha)2)G<wx-1Uo3r_{CF8<<%D+'
        '81~NZegGtq4<UjULcAamrIPUwQUzs5g#GY<6hf$)zuh8v(S(&)O%X?kB+}Lxd9u8@3K<F?E<wpB)pC6ePd=_pPQy3!+8bmj`<)6+ij)CMLXXlgS2<s)^uh@T'
        'F0E=zMo^ffg#NRH@ca$vvh~e(^&DK<c)nr@o*)ZKd=&TygK*0tFe0!4dileG7*A;E6oPt7x{M%M^Fa4>Pl7%ujtD$sb0+zVKok#-N((QX`Lb#)`oZ{zTCSPm'
        'V+|>cWmml%Oc50rg_Yw1la+a3A+aMy&s1aYAvTpIXWP1*s%2$SBbp>7w|BT^BrW<L+|>c;PNC#2=kT*N=K#RV6@Y{&L24gNjY5fM_^iUZ2QDs7(Qv01se~^l'
        '2M^NUEFO9B08_#Z4Q5lR2BO<z-sXrTK5q~zoF>@D!UZX#jW&?p(Q^{%@J47tx+9eQ3=j=RyFFR_Dbl1<z{>+qtV3*?f$<qGe)a$|ow1XUp(bgL%rKM;Z}Hxt'
        '5%;x%-BV1yf}X-l-asSQ`yJA#_tQScOC~L04di-98&t|bQu;F~l|Bs2>hGwq{&PX#XHNvZi1s!h*%|HdCfSsEXm3WQD#p9bOK^Xq{1}aThQolb`_V_@q47w*'
        '^{6yE=@|vgH;w&18tZ5fhW<L+7h=v{ojz|C8|&F+^a8H(aiIa9)6wJmrZp+_cTCb)HgL=6NphjHjqu5Z4W&lIC(C~Iy|Am5@#N4b?ZmuOo}YL+Z7c5PNLNxb'
        '8>ks{H+BbT5Z%wys$=}++s2;S*45R0{Bmt)t_N@RnI~p|8gmIRV`UkU;e{0Rl8R5QXoo+?W@0_H$gePT>fui#BXY@X#;0JNkO7{%+Z2P0Lhh*<bNs%GY1SeZ'
        'pU>IlM3++?8TweKzK5<I3Rw-a{k`?`+*hq~Pir#f__YV#WbO$RX`G{u-&df&Pb<7Avl=ZAVaMXA-(rnw^j%1&XizgDZxjo&rTv%s!XciYjYUUdQ9ND1j~+q%'
        '7I!!B(e;*^fVCfg&cUy1Hb%I&In7(o-j(fY_;-h0nW*}9gtb97r3$W_V?=@&b~Q~I^UIEU*Qp~K^C8+3?)Kr?6K+2~&(rlhqv7@@c((f)6jb#g3d?QBXBzcl'
        '+SLTp4nL+bU#8vermz{JQE#H1O%Uz$A$r=)<p1HKon9__x(S|LzAoDCck?yYaS?_8G;hyn%}&Mz)$Oo%&6K@<v<fljNSa()lF~AB-tf~ds%ncOkgbs9(?fzx'
        'Ql}%Es_Cr45v;iTNAaq8tM;mfZ#CgmBd{%6!&S-BAKF{`xJX|*(kCEcgypnM*BR8w(IHkV(b!6X2nebI%5)=1U}Y8cao>O6$DcucQ6$P;myifwrO}|0mPDB&'
        'f5lmaL%c93LKT99d<JDsBSD7iiqo;3B4~;zK>0!mR=px9=>!-+fo(mo1Tx_-M5ZdOupQ2kK@y$4kS+=t&n^1fjTlsn3K{8#!=30nD<@bDijbj$HFZNnYHyZH'
        'i9C=uhB~mf%Nj#PxU7^-v1E`&$5)rqS(#VE=&Mx99P~vDUsEH4DM8R8mp}kC1}H0Y2{H)c!>ISi9x#H;8soTDqWgJb6Nw$Eavca-bV5iK39DYju`(J4Lh;ln'
        '=uO6XfT{{9_#p6L06C5TOg&>NZwwjF3h-5=AE{~QUa}2rIV2EcA|R3l+tO2roC>4A8vX~w$h0s^&KS2N7}tiV>LFu_Y5WA35+zYn!$wgASHJo{bA{0T'
    ),
    'instances/I005/small_02.json': (
        'c-pO5ZEw?97XH4{{)ek-rAd}FZ?vTy#E03Pj<jN_$_S~_&WtQ$yNPM+WNfD|R7j!FZGpZG(^3XXp}<gJOH&qTOZq0U-}w<cxlZzlzp&@}#*XbcCh066AlUal'
        '=Q-z|w|hMP$3Gy{mQm6dQ-Z|sg32jkMibL=+m~pZytBR4#xeptZqs*m@WQmd^j2TmDix0O+<JNaI-b6b0_Xnr_x@m8$hA*qC1W3cdat~BR9W7{vuovpXYKm('
        'qhg_;uN3g?JYJZ=^LHw_tL3-r<()h}ybkLskM9EJ*WdQH_kUf3O#?qkyv!1oO#0#_fz!lcN^B*Ex90K89X+?FPcP^z8=v-P@XVxs3x3=S#Da)QF0aj0UTl|l'
        '9+aL{*CCF%@L}iU6P_6tFJ1Yxe?JfpB8y+;$tr9qUppx0maX;Qko5vH&MF*isJ<=k&Q%v1;Q01T`QV^DyHlB(txV06y|13=`NhD;*B^EQBheEhOokl`e%RrI'
        'MCM7GOnqe*-(0Jg+5cfD`voJC<sJ6r6C3#IO6k=Nd^qX3Nn^&7A<<B+Gl(kJo|g{(O-yn4Pn>^Wx_2GlFW}94)~4u(owH0<75LwB6PD$9ffH3?^<h>KSvXr2'
        'to|K+39m<^%=l193|+eNC8E$n1lTZn>DESh>SZN&uY5Fx_tyik3RIqsw#Pp0-!KIbj96m~eW8GNpVdy~^I&l=uoeI=Q#P=@vUZ3!AB&~M*LAFngYw)R_uK6{'
        'X)ge^Dn6pdzA&MvP&~a=K0J&N7u(O3Z%&jZ-irq2c4hf3K$VYHOM9<eXmJxQZlTpe@ECy9`9r3KYgjAKO``$?^~MGeBg{AiK*&vI<++VQZjZ)L1BhW}Je6ko'
        'ki$H70N>ptEYidN1dPz~umlD9!HkX}VT>^&#2FYg+93Vmt)EE1xzk_%J>b%CL;t<;6rFW))bsP!E}~C0d*vbb5<Uh|npi7q1zeb~+pVu|TfzXq%urPTeKD`k'
        'T(y!jWJ)}{q;IUzWq3YM9TXN6cVALZu9INB0T-|4*rU7p-Mq`m?VD_b@cd7B>pExw`4Zn>)fcznH!y>2YH1DjFTE&0nb2ST>S26|6=jA4!)prs(wz3U6V$J6'
        ';a?BRkN-s(6?b!>D#)q^^Yk5y7)SwIe0&nP96ND29y}AXv8StxdvnFTpK;-5JXHW4euL_Dv<M2&hvcY?N=7{f%A}Y2L}g3IcUSTIH|4dpQsJ5Y;9;FSy!jrg'
        '2z?3Eh8g1chR2+@GyrdhVpH6`S@~tbbxfv6y2OGpYLJ04K)k`Z$``1#_)dTQ2m;*Bs`NHrTF;y1aJIZX2}zc&r2KnrP*&BXK}x#`Jo%>dW)GmM)fJsVb@j5&'
        'Hnnh~kxD(qVntmnVtE%>n-<IJ>e>17)-@Ywac{C}bJPDx;7}K@VoqyHmK$Qya%zmmpv3^xhHa2fopw8S;UD<bLTN6qZ%<c#d0IVWmm?2~LW*Z3Hj@$MM6C&f'
        'H=>-$Y7Eb6ETfX1hh`b;y|F^oSeX-yMMlT9xmrBDr9axmN7tZP(`PqHR2kk0&Pvt64;J)CQ{aY`m7M;1!a<p&S0O2KDS=^Sp5c|WEHG*YlH8!ku_gu6J8#d}'
        'gId3t(^v9%egXtL5ZP2Bt%zDug0obhHPi&fKmp<9^(UpxW&O<(-3DYU4_4`Od^8CJYmtx8m6~O1K#Z1V3=_I-Bcnhy0W56=i8zO`!g5w(xU8zBB>+K?22e_n'
        '1I{(p`=CRgvnXISQYQH4tY*kF7iCznDzl!GV~s=Xc@(fm{7|Af!G_a@&pV(7P{0-T&7v6(!vhYqUKFs0`#`c4s9vY@F&9iNE4hcb@N7tmBwNuF09=4y+jMOe'
        'lTvhJay61rIEx3f_KQU;WVt%vsLi$P4SI8^u-}3A@io912^Z2Uc<Mkh0=l<$)NCq~WW7R=<|U$tmQ@6I^zlL_t)T!-Js#m_yoW8LAvAWyX#^`MtMQAcm&<F<'
        'Jus}5-~9kcA|FBoErfVMB1#P<LP!;qVG-8D1yTs1TK;y5<i#qi#A=E-N+glC#>kW9%{9nS_;49YKB<-)>v-x>WoibV&|`0qp{#o<G$~RBED1eI!(3&*rP2c@'
        '9JsWqF&RN&h9vZ#WrP>5Lzk^@zN_cp(8lu?OYj6)P!eOnM;L@t7J(6g4ba0M5yV7NLnjc_The6&$vY2pPxmC~gW{;bGZtr(zX(L};Hb3t+@3FM)}lX*f2ie}'
        'DL&?q!g%edmxC#y0;8~ULSV8o4=f~h)aaR9_8w+aS+Y0QWmhdLiyF~nNOF3IV@A@Z@4;CeknR*p-bxNXUAGSayj%fDh!Ujs!PFR(c!tj^taISv;1msadXY-{'
        'a<cIt{ms&m7Y{HcoX}u4m1-dRWZc^vk>uwMLWR==+gP|DWwfyd(mT43BOUGtO-Q$elAi&h;piz(7JrH~=@fADz>^ygo7KSh3>QCp0GZDCamY}UG)HCxN`|+1'
        '@6bs2TEXfmrd~o%;U#aNk?Z{qY1I2^ALAvHmaqnLy`v2(Wnf79Gbxom464=NR$=|;g22z32zn9iZ9uX!+Tl&IDf7_Yj7(LGdz+Ww{zmyR8ubi^0blo{m&8Nk'
        'l6>=FX>Q6h3Yc#i`+YRt(I5={b+!(qI(xPIe6`q^*Dj+MaFmbp4fym#TlY<KQt0oPq_J$^meJ$nLVFwGlM5S4jfRhx{px#RM=RsWp;6k2d#5}<@pRf&+|7}$'
        '#5Egm4Z0h<12l-v>uJp~{_<^OPmOhTooc;YTbb+rTYdI%H9(EIgqN|hjL7gp3VKP!r&gSVKP@vcuUh0Q44r!T)5wV2P&VUJu#U+9&);c^K}I3x)QmZP-@!C%'
        '5tGm7>~gHbsf`SMtW)1ZyN5z%!)!e_KhJ&DE_b&N#cf}E;7;b8K#|5dYWuzd{e4>DMVZxTc?jEHj`_WGsYdUGbczNw6Y@r}Fjv}tp)Vfdg}HciG#<q>1^n<K'
        '#BXu;6+XJw<_cKr@@F6XI%Z>pd(3WL7yDCTN2+ntk2zo0?vC(skWHzA<K!5T><K##Ib%Mocbz(-abKc6K16%M-Tx<^olWpO>BAFD7WKDi%S@x;j(Vo?aJ&ho'
        '9X?EZ{Et2!j<rhEwWXD#@AM_w<wLZ)b)GS2zuSsIyZnycrGNd=_cUY*|M5KeXgyKaLs-c;pibEoagEvQXRDyMEo*XVNlMGiIfHE%)wN9#$WqAi>0v=8xzm<T'
        ')pS<j2v)-RRlH{3n!#$7s1^Y=gT$gPu1c1EX>aS}B7NydpMZo>meVp_r%@+Ir&#SoV>1ULAgBr`a|%fUE32rF`~Ler{xs@~B2n(Th(vglMuSRP5@nA3m0%SP'
        '@xq`8We76zX_V<ff(*x%pmRG#&=gUC`h}9LdRb7?Nicu{%evte$b`QT8LPCza@a>ENp$!^+9+h)x9G<kF{l_NGSUy5JJC5-PO=(QAwvgq?1qNb-Yl0Ac_430'
        'bzp6mIfsgHSt*-h$s~==uP&yuGOvcwSE*EW(ibs&O^pnu1VM{j1Od<)psdU#$s~vmquw98!3Z*I%;VaL?&pY2BzCmMbs%Wc2_aP^ta=g0%4h@#B~oLcH<{-F'
        'sw$-5hrojY<OBjR^>kHvW6F3&fJc#jq^9j_$uh9zut1E7fJhc>OLrl%D~$eX_#Y4><H9W2W1Nm)92=slhm0|%@eME~N}{HQjj9N)e&v6&PSGU'
    ),
    'instances/I006/small_03.json': (
        'c-pO5>u=Lo7XQA|{ts8xN|P>WUeE`F_%OTEkyb2K86j2LnUQ5|H!+Q!jP3M6g%k?i7U*l3mNHNZ1%?9KHf4dfq%Vp6&L6Rp>m;A}7xr9V+p!(Tq@Cph1pD6K'
        '`JHpm>mHB(@ec^KWR=XNv>-9OpmK_s)x?b4@+BH2?;LNnk*olZTlDR1JU6K?yww*r%f&-Izgk(nfhX^v(D}dpy|=X`?Aa%?lCcjzyI<KjtS)Zg>6Oa<^EQ3)'
        'aj96;mx_3L7SB!L*}K*JwaVMo%60)C+<<k}C-(sJ>u-D8dcUs0W`Lh0USSDKCUfbsz-i(jCAO5uo3nW8uAbl3C+GB~wNHCfcxqg~4L|OO;;o2EuB=Q|Uv5>l'
        'AC{k+>k!9W{ILD;DbI|Gm#==>dk{*rBAZ|J=`w7oT;H$c7wz@mko5vH$|@XeFyEGTX3WI~IKDGg+25~BZ&xR#s}r+i@A^}{FdzE(`onf;D0X6q$+9D@AGY~c'
        'BJ-p}roJ?dZ>`kJ?ESEv`+^b4@>9;`V{7=@QhEI*J{b4iq%otZuxO~(-ioT%UzGR%O-ym{Ph5CkzJCKhDB_L#_NLf}?Q={{75LxsW47gaffH3?^+8q<SvXr2'
        'to|K+39pA^%;-Q^3}3$bC8E#+1lTZn`Sx06;#D<&zj8Q%_f|u&3RIqqwZ%W}-LwP{jCf-VeXfXip4U$0^I!=-up<Cmp=@A#b>#qWJQ2(Duj^PD2j#mv5wzQL'
        '(tZG{DL$&kzp$XFP&~O=IXH+C7u(BMZjF`4-irq2R(0_$KvfQx%e(6yw1kD0u+eHEcnm=5{9((&HLRr<mQewMdSe5KA!ZZ;AnYZx^uj?Qze{7N0mL9Pn$EC%'
        '*kv9kK;Ui?7Ma0d0!C>0Sb~E5U`5A(Fv3_7;tmWNZIJ%(=1(Nxyy>s-9&l;6q5s}|hR(S;>V;W*7tzPeUIoa#gpWa#Cf4do5f^9ccI(SqwlDy&GL#9R&lmKm'
        'Yj$#mOo^u#^tBbb49^y*gTjK+&MWH4brS41;NoVEJ-nyiD|npTxyeBY&;EorZ-5q%FY$wAeSQmm12f2`w$@<(^2;KW34Q%nALC1`C^H-wUQ^(g=C;3+pnh!='
        '|GHm!@-ND$w37!_L6#ZJlXq=mAO&pk@oDHv{KS<+>)E)2JzZVeohj}9jEg_xi6ZFm8&t2uc~F2pBu8abGU_o<CjHbWD%(1~yN2JtsjRG&i_i6kkLu*%jrUMR'
        '=u4nB$PmXjJm!L}0eCwUo6^p$>MwJiW3oijB{qyvgA9~D;tlRqfk5T?clztc5a3Q$<+p|MYQZXp)0M4pNV0S#<=^dqva2QyQrb=6@i*l+y8vZYS9BKD)yq2D'
        ')WV5ID)khb6?L(w?OkAPS}e`g)3cS$>kiP;?zm}l%l}E>P!~5bCp9I<4KNuwJwjv9W&mo#Hpr)LyPd!I54=8Co+;>Clht3InTPCg<bF{|^Nhr1v!a}=HDT~Z'
        'l(RXF;aQDkRMPX%EMvbnR;U^)bAqwR=(skPO9!|0$2<7&Iy7tg^ahD4!#lxQsXF-Koc?$M+_1Wo*I$phD3kOmq(m+)Fs#foypoXxM$JN!>lZoJqF{OFohfHf'
        '>$mdyQUTA7fnXORn@(mFQA<g1mI}0nnxGgcAiT2rw7jvXzgeK$fNb^QGJTE@$AMri@)5dPvuq8B(K3u-La%LP6fzUQ!e%QG=Q37A&PfcHQ?-l)APCX`N(*wx'
        'y~cju>eA;N3fYa61^zj!8S<<}SynV<)^l>Laf!WvLe7XENH!<faN5WP7gQe#dBVO~G~;2U&xO{FLe6mSOC1HO+wFYJMN7+S{t+%dACRJ{qv#0$9>A|1x*ipi'
        'QuJbSHIh&`OZ(H#i^WmMa&^Elhif?-^yW}uzYFi<Yk)HnE~HoR)V@>{bU)frv*~P#^$S6omxv--P7%D(#|znvhC(#;_=KPF9<~gJ(a2S|5$vEe;}=gZR#sm4'
        'VAw0a`vH(dK8y%j81aHclp08ekt!&IBCLlCq!326{OuOWizckZYKk~aB$2kp$di?g706KdU=d0_sg`T2c;az&VhWznV{ee5?0YISDN+_J2|Y@~T;;r_(gP<P'
        'xQwbXSwUe2B=ny}gy(KRm#uHStLNa-#`hLW@B~><k|V%J=!a7lff0cX(Ze4S#AHfCClJ(I(q*)gcRuL8?n%)5#bJSGY|bQq5s1?MVR`<AGhf!MMSmFoP|Gz_'
        'e5@gb@!C}{`_n`PMq%Zoz~p2eSV-)!(KC7MJ;<hWWN*B~saj4JHKNIY<n|8NjHE^1g|pfx-6@p3r96JN>Kp+0xdM<7B}nc4=@BUL44+e2_rS%)DHdt>Bb5r|'
        '<lsU2n}tI^9$-p1q5fPt-9YrogugkWsm~jP3a1ISv2a1kY9kG#pXxe}bhsllA>9#5K?aCLVx7J${uFJ}Dd6UT$JZb>&A|8!mmqrpnfAnS$WW6sM`j30hQE0K'
        '&`1Va!R{$0UO`XcC$F!O>-`RC)ca{4<0q4rum*DdqYWx$Xh8ZiDU|^X%<Au`u)%Xd;Ac++{fKrqAlV)}<xjFH^U&UmOjV3~o1fs`M)@%o^9_f-K=-4U!~^4!'
        'eCttpX2LfLm~R^UeJpXRK^O+>Y#)d@dv*G}S!}Fpm(dHj%EyHUd``!X?wi)6FxW9kW7)thW5>yb&Nd<-7dDg{iySZe)%U`#R>qe@qqLLoPkBM&>9no1lP6t?'
        'XExv&bT@VfXb|1k)0$)a<=e)d8t>@nJbJmdGuMN+`t%bsK#jSCpRsa`$nZiMdPyaqR-A-CM`mJOwa8Z(I`s&qkrlatTsEL!9g_i`z1tLntU}JI8FT!;gK5?x'
        '7N5`A<yePP8yN;zr@n{w4u!0S*?w+)p8Kjz?rIxIIKKA4oy<LfB8_v*@qGpQ`;5YiGON+@5OKU533};Kjou6C6b))7<c(5sro8u3pFhBJGl|%6B8I1m_|YSX'
        '-_p)HKD^%I30V8`=N$aHW@ChV+-Y7f`$WW*YdrkBBCgG~yCb~oXVa?SIypu(4%$_xv*yG0de^BVng}4;<%ad}>~w3<9M4!i&v>Mx37#hdcy>lk2k-=ci2t96'
        '#+x8|D){6BnZ}P}(oVmlk2S%xJ&0-CZ8Q(l({B45+ee!_`;Ne~5Asnkcw?gQpJtEV^AJ`tE~qYt!98R4`q?T3og-^<8A-~>%z4A;9aPm8MIcKd%V!1!ndDAK'
        'I#n|{g(Fx=_gC@San|fr^Nm`6RrA1j%)?d5(J$>SJzTUW6YUX@FwAmVw&M(H=jarxjc9D;Km-I;0cAUpB(SoIdbsbu@8Qp&o){A4j!Q^{M;X+wWF%4M$X`iT'
        ';SewMi%^CjBcDOp(@2ovxRP{krwE!N3Q)gLidC-&N+tycP+(aXyaJi<7b0VoHdqe($RvplUq~B;jQbY-cq6tdMv08}!sd2#o|RLq235$=!5X`vLA5)_r9~dd'
        '8&e%v+hNV2qFheOrCBmbqw}jvnVih45%g6$ZBF{4hOep7{<I)y(MuozIs=rGxfGcM@e$PhV;2}fW{r7V8`1qdv5CYE*SPkzT6Drl6$z_u#IZ6O0z%332<T1b'
        'd4Q@4Y4{=VU;sIZ08Bk&DsM~~&kFD;+KbeTb1hj0wj30QF%b~Sfo<t7M0Q2cUk(2QVq{#HBYTX~5sYI)RQ0ei#x%YGrbS8A)QC|P!PT$+4>&r}3;'
    ),
    'instances/I007/large_01.json': (
        'c-p;MTW{M&7Jgq~|HHsopz=nRDEZ!?58bT`EV>DtB7lKy3xXkOiM2?nB<0vK0w_+rb`sy3I&qsg7bj_)b`#6lT<plP4P@W*Beoh!dg@=;GaQm4DT<cdZt{>g'
        'oHOTq=YD3!Q-AyeLLE6ZdnO~wtRQN<D&=%3t8{#brpTIWRiDg>@VUd--p0#w#`PD*^{q<jz$k1~H!k71YbbK!Z+{=|?1=jIDV%KX!w+v(HxFv7n|NWpy7#Ed'
        'SiM&+m5j9#URc7*^LXh-t#G0GVxziU#QT?ku6F->;Q7ht!(GFl)Y)bMpDdl@2ue14=4+AHrEv;ut$??d@ca#<uxrdM8*5K~eKU{eXN;@x!_7#d6H&?4_4(RQ'
        'ud3U(D~~KX#IvX0ZohjVuv604=YM^3E0XL)4!+uhJFumCaj#lfb?84O^ddXOsXT13R?9n!7O}}3Uz@M)?Nt}HYqJZr*(I{~=>wy<5_$LR?RMlWbL=de<0d=b'
        'ZVR16X17bGv9^G(tT)OWe!HFjfRzY&kDGk@3BIsad3qV|&jfDL*{O6?GF9vCM74{LD|`PYrr7@{F21hZyo7I+@a9ct6Z3ZaGd8b@!Y_qs$MS;6OB%8IIHyV+'
        '_*Mg}e?b>vd4gf5#-dX6>+>HX%6g12Hcei+`lLGhbFFZ*dN7OMY(#(xRGwqH62HE=YzrVf63uxS%O$+?sP2`+nI(gmwZY&VMFZPw>-%`~zEoLx)_}@%RN(Gp'
        '*lwSvgBWO*__&t%z-C2-;<>Hr{(hW<*qcK2%5-J=wPf;qRa<=ltf~ihD!Wg8+>$o8q{FSAf=6ITgFk9pxXx?sv29dfL8Gw=i?i$$BtX;;X6>;HLSdKYP!ks8'
        '>{KSp2~m%E+zdi@leEZ=hXXKEE5H(z$yauEjER%1ogv=DpxFlH4{v=-63$=#im!n$O*i!4%Ma0KUW`U@$=OBpv8q=QYA?ZK0;PquwqC-erH0+comY-9U|?4$'
        'i-ECHH0Ccj#ThCkUbt>NS*K)psYnA92+BJ@(@1WR;H*H1TQ&CJd*l0}FUZ}ST!8S>w|MIkXaV&S-@0S0yn>$r8B|k8Yp{RirxLUY<LQq9#+NxsVR<mTuEI~c'
        '*ZyvR#)U2X<6iatzbK;eP61Q}SynR7-Ee?`6tKm+2a$7$W9O2cA0=GqDRp^wvAp{oE`5h*OQ6Fq(7g^;Kmq!ZxXSEgG-9Al2B}X}c65As0l$7;U0<)19vQdq'
        'Hps)9uc3?3MSwQWlE613=9HrWL_0K_^3Ijo56eC`*&->4!^Z4ECYKQs4PL5HMwOM9#<P2n;BHiv7sbj((Qbze)mJl6WGN-ZKjdQNbWNJ1beh03&nwS&ftA%='
        '(MPDEUpCmLo=!AVX{0!)Xo$s~=mKlgW@%9`ELFEIx|o)CXDplB@lO(mhPcIZPFM5%7@JixlQah%1fVu-gL>+<+lkZvz)zPei$&wrT<wR4mXm#fJSvG9ft9&j'
        'PEu0!Aq-X|C70J(fzvrwBQp=JGS0e5q3N8$izbmdac$ly?_V|U?cjrpFsvC1n<T5u=!9UU>fqbU#=Thx!`fQGcsA{UOv<a6miUawa*DtTYE}_hEeAzzRN^@s'
        'f*qaL=G{qcTqzi9MZ7c(f;}9$Oe(8NdRhiwsxTVrqH1yh;nj@?mCaS-`E|Mtz}9Zxq2KYr3;?WWK0@c~maQ{l^(<?e&~F<BMXUmFeXEm*^B60p<Yku6YkF1&'
        'CJ4#^%7{wDOXI9}di41WMVvv(W`3B}OnEj@j*~2zjhH+%9<irT#GUbDsn!IWK^r^eVKssxzO-+ZoB1&|;^8)gBJOk_Nw>pl$Qyj@X<N%$;Vv#c8k6JccJu@W'
        'K8ByTbZwU>h3MzW*Fi$#EblG24;Jl!<r^3?uF!H1=&f;u{T_bro&h_v;6izYNF7PXLHG7t&1G_FE+_?QT_TF;c~$ghpCIP4I*QQJ6Oex9I&7JUqRI1KBRENE'
        '<u9IFt*$=~;Nehy@fC2AgeW51qDT;BqSRO_iZoFjmw+A)kYW_o>$g{=AX#i>PFJM~B8iMOW}U2Vu0w^w`>W9MNw<8mfoJd4X6NAxb$gQv<(yMtNRe}3NtjWZ'
        ')++ZYl{%bY;Io>}=0ueplhJ=x5njFoQ?{}BvJrzvo4`{n;U_AhnwkVW;wX4o0z`yuggXDMD5cUmI)<R%k}0E;tOaln3{S#+RGJV4*1=5b7hzG}JE*KYcGt_g'
        'wdfD#Kh$!qG#~qt!d&+B%h3!`fmJyrC9-)%02DGeVa`lGdyjLOJlUJ*bE}qDB%Nq7CVQj9b4Su)?1HcM$aD%VZ>@kIZn!T1f<gg6NHUc6(aa>Ycvi@(ocF@T'
        'gNcdt27yY4Vshai^Ud{xARJ&y@X%;JlW8KlI~i<_c=~XIP~o(|HWx0+IeoH;^qzsENQW~*3({Sw6lMS>#`FiG_*1;apn#JHo_PYfX(h%XSi<Z9V0x2B0YgpF'
        '8kn=tGJ?eir$#E&3eHS1`!mcGLGnhLh2C$FMx&q3F+nnE3u_`bINP98M#khnlU5mm!0P_44jX<i2>6^E!62YRO+fZCJ;5MbG7p{2$gPTbZVM7T+^jw_Okg^U'
        'goYnIB<`Ds<STb8i?e}Qz<%01?wMpylQaz1*>Q+<_v(&$tJ&DcE^`*}w2xCw@C-8T$EJN#7#^5puxt{R%u#BgdyELFg-xY0v7=SL##z`i$^>F)R(6uXB`-`o'
        'y=^P+6v$NKyBqLbbT<zN7!bY3(|Tb1<@4r|n&|86Z@*nTmFw0EW8uD)pys_qkg@Wt#0p{tW=S=qS9HUlwvpIJE%FLOZ#}|c<RpG9p9^VNM?`>^ZnT6TrxHK4'
        'VvgVDm{u)f<2lSOM{-X6$}q$_jWe|WQpg^do$vPZ+{ax?qOWVL+x6T7hcfRK6q%eE*8>X-_*qqu6i%o8A?8|~3|sW+Mh}Mc8V#Bz6pnIfvGV38V`U#NFD99Z'
        'B!lNm`0iau;PTE>d~mVDm$A<2&wcajxf~<d6K?x9qW26rKKuhQ&*u8!5!Obzj3#<q$4aDl#XNO8XMRk?1{-6i0cbJ==%5!#1J1#AaWdX5IqTy<3pl&O4LTSC'
        '6qftjw`d{=DboVdo-m||LtNk8F3>~}P(a@T(B4qj_y4{j3SJHh(ViA?_J!aaIL!0R@8bDHO9t%^1sa}91MNG$`=}8*5FVieAwUP)k5J#mf^E>g7Jv?hCw-Vj'
        'L60Mpr=Fv_KEZ_Bv?n}Dn;RAW6Nr=vbiR+0^{^UjDL4{`w65OJ=;(bPiuAQqHWEi~ZQ!u}_o2u@ORX=_9a>lV!$WKE{V0-bMUl|f=o?}t!-uB-mnPk=!sL4~'
        'ZG0vJa@PRNXJt97uqVs_>Z52oRFROvz@8l!6*309CSxs|S9!uK<^2VxdJ@%Du6wy&p6jknFg~nmp8nEQ$4NeZG8;cBB5{J_^<3X^)XUQci7ukCJ<TEjsEH`o'
        'k7SWkG<1^x^2?LLadeVFlG1kuN$@F)M%An=DLnZr#i=|J#8C-O6fj#KN4Y^HD&VdZeS%R%U6n*Qil8*7ofFk;8VsNU*#InoO!y0t8}cq7hkfKxfZn5%6EQNc'
        '&geV5)Tx@Mo%k?p?nNg!CC%w@pfGi?Ur^AvHk9Wxk^tb%3wogKv!4{=d|u9HIPxe$pCZm=^NOIw(8rmK^=K0}V@->XW<*hsp8)}I$U}LBPm@c1A%=#&82}?F'
        'ocXlUMRY$wY$9_Lb*v+uHk>HZB!X%P@tlIr0-#i867(idGr(07Gw_2bfB}>g0%qEAOL_Cb=pzw6#fOoWb<+|uu;sW&jEMk99&Af@A+jrm{%Xb_03$Cyd9ug!'
        'j%d0KQPrd7i<J5692rTLbS-9{Zy?mq{|{D%6VU'
    ),
    'instances/I008/large_02.json': (
        'c-p;MTW=Fd7Jgr8|3fKSX`IFJE%!k@%q|&e#e%{JDbmi2T1|JyZsKlxy4$%BA(=}y0TPm70%0Ho0t^8*#9@IXI5&xX=SS?g+V&HFVNZ3r+uiMUV;i(QK<KLa'
        '&Ua3oTUBN9kAFa@Ev=-^CIyM%1(j38v?iwHwy)778MBRQ6KMfHx9Qv4cwt7r^+vz7S<D~m*|pNz6+Ckj1y26$?}P1aLDxE&m5g=x$=%Y%VR>l-&#jjBpLXa='
        '4-5IczMRK%^LSwv&)+U*FP7e{m9}&E;0nwuKe_{$$G;ow7(8BuO#weiJkJuAOzP}8fz!lMN^CicH|O!}Z9TiI&n)Q6>mT=K@$8g-9e%hQh_)jtxwJZ4e!f-O'
        'zF&M=nTI&$%=_&Rk9lTNJa^&a-n~Gq9a;R!k5^zx>GFOlyJXG(mdqEJNmk)tL1nbCbE7iZ0LM3HOZ)q!x$W}wTzPt)tbO@d&n*T%yn4SK7>gVkW76zI`}=La'
        'oyhF8$<&wU@U_)inS<}QGhZ<xnciieerX+FTrR%6iVvnd7ir97A}AWFb+@DP<!8nHe-l$2{1fNi74Kfb_wsn-uC*xge)|NIQ3d|@>?O<cyugVnvHB>hh%D@_'
        '3ReG~4#Mzwgqa)(iotUizD5*!ga8{RFJ50SO}{8-@0Jdy@!nbhW`W8xk&fucy{o1Gf)TBcp)cg|&eQ6yd>Sm~1=a+>dCCTsmsbz)#v`$~_^O7Lu~D9@V}7e$'
        'JM9IaR>X(Z=vO8b6^dszO9uyG;$nN*(zQ#)OYcMjbE~}c2B1oZE5+THF0`157PHW*A=m;Sb^f4f;VRbhGt;O5LA|jK#27OP0T6VPS$<}tklm#*R0m>|nM|fw'
        'KIkxy9l&=r35(RIKLI1OJS;&$el(+FM3`XA2yq4mjW$Ssc=KlxaPIV%dk45Q+|YloK0zm(9QEA1wTkFd$zD0gy@ZcJlqS~lY98n3YgX$kTb3{YFf&vIKwr%1'
        'vlp%844D$o-O|@r=`=i_qYera3Og^TC)Y@@M!>}@Iri|5ekbR0a{D41Aw2&x-n;@@K)%HHR`kU!_!*c%Hnp?{`xl?*p-kv6fAcWD#ELS*f#Ed;e$t%ww-eMa'
        'ZsOneOOO6V85MT2peo3!1oO;oix@}&TYPvNI3GQ7KGuFLYGY4l7j|zHc7MV7U+{Dubod>r*Wn^4KtGbLGAbGM7$}oo>JybM9p7HW?_QTySBv?l`uztr^6<tx'
        's3LR_sEsnj@ePkTZD|1B4#lRhbFKXAf@_;hk#vd$W7Hr6Wr%o#bCxeqaq+GG>LCQUomKHouDF&n%i&yUYYLJqok{r**r2ScNrRMj6L{)%@%1i1RjMmGhHC0%'
        'jcuyoL?e}Yip7e$SlIF|ur@80mDzLirOnGW(8BIi#pb5}lfa=aUcsEvlngh*q~zoTjX{e6s13^?pE~V!^2|T*%Z1{NoW3<v{`E;^lU<HHEDA}Uk=S%vl;hPV'
        '3`RsbozWPc)mTO)JrB(?*0?c4)mWJmj7dhvwXsq-xUN6k!H1WjS<~k>NK_f#3C>E@!S@&RhtuGO<>jpY>XL&pNv}de<dOoz$~?m>DOq6DG$grUkz-8?rgz?)'
        'wFk9+Evql*@cbnZ>_B9b@suKJ2?_R6f!0tH6axi>m)0H^H<t9*x9Bn;TfV<SzvIIxAXtrjgf3JqTLogY6l0jsZ5tT{Dhc4$W;+q*Fjh#;NDP-zwUh)P2+{yb'
        '3Ua_X#~N>U=yL)EtVYTN|CH4XdFG@vD^_IIa&pXZh&_!0_J|*eHzwF{+R$kS)DQ}|!oE>7<6~&Zfi{2w_HZ9cGy^r@bUx;csbx9)0Oy~MNZ~{?dIEq8@VHIa'
        'W-%#6Hzrpl35Bz;KW9H!G((oF0gl*Q%if?jh6?K)cpqK?oRM%Ly@IC>CBmS4b6d?O(+Soq1ZiF(if9={a7Q06q*EFS(A47*e#ST~84sd~3r-_gL0O4kJhN0<'
        'edd8-&HVmHKoa>NB4|Ox3ldRkBpyVnpp1$z9}bX05LNTHQzS1|U?o;l#Bm~tv^7SaEN!ephQbF+Q1VH&TwlY}56jcD@P%%BoeX82Q=v(b(qKvGQR?O@`ze)f'
        'IN`vhRE<ds3Ns?1|12TAa0R+-edBE{2ZuJEr&xj~$bu4|06xMn?6L@q2yB3E{+J-f6B;^#px%-$qn(U-pnJL}K_3>!1)i}ull(;>3j2q}#b@?>S+y4Z!T5(-'
        'u94znUQ!stj(RzqBq}fpE5`*UBlEyQV#kf1$z|_RHkl!7qdj)jGP0-<O-3ZAcR21y+Vox6t9{a)Ldjds;wNkN3ji-y01~1EseL#(0VST{GYadxaB*;ogu1;*'
        'C44#Ac#!_))}a><FeU8Ja3-0oBf2x@ZH{o_(*~i!X@adUT#(Y*L>=i}eXU4`GeQH>ZK336fJi9P>&fCz;Rc-oP9At_9b&T*7@y$cXAdCL9czUQHA!P+#-L<)'
        'i}wzVxUUtgo?`k1^b}t5hU&TAXGo*oPx}}znY4t}k?S38P$>f=(w|AG^kGn`{<aG1e=i99tQ$cuq62kEc1OCrNj792+MAJE7319IC3vu2evCvs!(qtR{pca_'
        'z&Ipddr-VF?HL8kxApx#66>lHhW<KR8&bJ@wflUf*qFyIqZe?LkJEMd^hcWaP4lME-!VyJS;s9St>i*`8{v}+>q?D;TFZX5y|AN|@#Ii1?ZmuOo}YMn+g8}g'
        'lCH#cH{iPHuI~=eAUcnyRmb?tclA9r+SAk9e7UwV*S$CT+@nf>8ut=j#>y}v!wX61B^94q(FuQ=W?~+-$SVxJ_3)>W7P*m3+NWT($N<mZZiqozA^X&bIX-V='
        '8nuYY=TmlRX>+PqhCbG*?V;V5LT1BkeK()yzUh#oJsl&Rw&xx=lsT`UNaq}}J+MH7pHg^HW;I$LLbkyPzd@I7^k7J@(V%ET;wa>A6!)I%iwAh&Ml3QOi{RNj'
        'e((SSxUlmQA6{;AMXYuDv)}wWF2@M>sNKFU_I)8ouBoN(NQTwJBMc6+NmX!c9V3$D<wQ&yAETkJTHmQ58uKOE<3qGR)ZZ-6sB=l$B;NqfP9L6NvR*%nMxEyQ'
        '42yO*z_iPUX}`1Wt0mgiEK%37%_Q2>0MTw=qJ9?bbB=xn&qiFd$8YOhCabk*XY))uy__`K0MlN7rcwW}Z(;8vUN-G(fN5Xr`6=3beyT$>(g4x^);GWZi-mn}'
        '14N?{{|wdXZ`1k#1^;Q(q^^%JlW{=xHRQ$7XzRJQ&&P|us3MKjjA+bXk!Y)B_zP;%-B7BIcKXI^Z>vS+3o6pvP%e*l`EQATJa_*;6zQ_%CD)s2?L!$fCbkxs'
        'OG#2nW=<Mr@1b?8O%cdcXxUSvf=n7=TW_qUG73kq;?7@jsw!G7e$`E`I%YLHMk6k+N{0U0RNE;od@2<_B_Ls(<+OCqQPj=RCy5TCvDwceAgBr`-HRlFl~r_#'
        '`{9RE{84l&f<(FJEE3^U3JohMNt8MASDaNi#0$eBoGGBYK8n))NRVN-;`9+l5i~^<;4p#`ta@HhQVB4C0@M0n2xP)vh}@BPz;swgo(1SlIyn;~<MNEY#Eb2U'
        'ao!0J!s2dpl9dyz21g1*2lEXDjj96~E-CUr-ngQNxjp8iLYT`)nIub|Md)M1*;Gd6)e!n7nXEk9gbi0y!^25I(86ay037pBM&=UaTAvT0fuH)o2r_Ftu5=LH'
        'PZFC*?0A*yP`gPdh*XiV8bBN?qcI>9Pfmc|<Z%X2RUrvK2s{`-jw1k5k5-g7o{WwO@F_fq)RcWLnFh8T6^Jnr5XpdT=_*84h0tFO{{v#=?I%Ol7`r1F+lHv>'
        'LE}xz_=S$7D2bXHGEO+)>KFb8?F|$m'
    ),
    'instances/I009/large_03.json': (
        'c-p;MTW{M&7Jgq~|HHsopz>ChDA|_n27TymU0{(-;1mH2Y+DcvNlUCnN+l`BjuAj{;<c0d*4ByJ#JM<0<FuPt&gNoAj%^_Oo*%K*P|{QW!k*!f6iHEx<Svqj'
        '#No_*=R0T4ZDu_E$3Gy{l~;3TvZBliqQ<LIUYBx8*GFiYjJZbjsk{iEyNsP3yfSZGeP&$Uu9gpt;%0605}yAaMNa(f?<3t^QQta+lg)Mb{`K0{VSQ~2FK*QK'
        'AM_Y&cPizwv0lcD%Xno0FJG${FVvoG)^<wx;1bNM-~ACVKmB~9XXMicY!3Lz(m9T>WOHY}7I|Hopv2aTczYQyTr-M$#{7!0{^;$i1-vk8d<#EZk0iPgm0a6c'
        'sQ>b!wsW)kz?z46_VnwWH}?c~TKf9@+gCRt$!_HEtKYi?OKKPQYsEEZ{%2&q$WC)A4-2f(%I=ai*#yVmFVyz;Yl}PexyAb2GFkiho>5wjym|6^Cvukg@GP6>'
        'rn+D62;D?xuS=$}zKE}EG|L=$y;JyrmB{oy_w<=Z_`-Vi@nw848@Nbkr!!H>RIR@o)h|A*?*E&Z;^3dS^s;*W624K!Ti2aM%<G-wY(W!+--<Ji<pq(KG-CA$'
        'PL(*=TMexK1s#OpNrs&sk4n+6&wqp{^f&=FO<w)>QEl$mdhvSga1OuPjKC~Vd7kM>ynS`q7C<l(tuc(1GTwdA*p+vKC4;~^060h4!1DUW0p7YRRac)hu`)L*'
        'aCI_lwQr|`05nT{TuXdlLs6l4e!F&X5GOA7s#v=+Q=NG!nV2u?YtI0xc6h70_t=M)w9%3dS|bFH07#ubYFoI0wf@jHDnL+gYyokWorVC2`pK+6bWteo(HLq0'
        'F~Lq}bDR+Mn8ytex|)PVZX%q38Cn6Bpdeq_(J?Mgv37)b1A|5zq(8j<9SJyp`YXKzTpDiZznAZ$<6e$NY1vst^s%y6334ytV-lr_wZ2it<>jW;#;q5QFaWSK'
        'lm%d{mW+i9PI87!i5IULk2dHuyj-FV3KJ^3zfw<blHiPhi(5JN@JHjvlF!NAi(G{8@^^Uq5@-SW65qIGtiFJsff-~|M{BTu^_Mb~3FGn40mhd(Nnv>~yspAe'
        'y4U`0g2shy{PTY8?!PFb%5D)<1zA=w&tG$hffTUCn|qOSi4V^uyFX62*wfjSy`{?D54ijTo-2b6zd`jnTm=Q_N3vCBC8Hh#Wim*8qOzmo^9%Up)7r*Hwfw-i'
        'dAms--g*gDgbo6=36?m%=`p7q4Zz!>*i?3})PGv>ZIdmMPH|w&8f2o35^wO%3I(dJJ~y7+fdF^2sy-`KH%oRoT&%sAg(OR7QvSm(D5q-DAf?>|o_$(<x(85J'
        'bwwYerh3_An?^X%NTr_Qu%a#&cf1R%O^c;9dvUq8ebEJ4*_*X&Zu>t89O~j0=De;J_;EI;WT$8hIt)N<SO)pjYqt}p|A8N`RF_J|i~0Ib_pMF#Ir5k!W(8K}'
        '@_9)~H<~aQk(7KvX9Z5@SdH{NG|M>S<_t~e6kaqZnH|^Gt;)f-#+_Y!coCX4V{wZ_mFb<}tW+I*bH%tb2X0tjFB(r~Jd{a#6*Cf_6<JOZSV7GxBCF*g$&E=o'
        'XH&4f^ZNyNP#af@#(D`a&wyYLB9~3)R7uasu$L;dhPtSlC?LGHd9S*)W<0%0mjT)O&0F+4KAZ)DjmSsne8aL0AXd+@rV0JFQBcH609UuWi8zn3VoE_~`GThB'
        'WB@^s22fU1BHlU9c(+HN<0#@ZQa1RztY*ryC*?WGlG)73Gsh$L6pFYbemvctVAE-1r#w)jDB=tIcG1j_u~84&Fp9XteKgYv)Uen2*weO__2O+@elRY_Go9!O'
        '06xG^UAlIPNh$g<`36ZSoR$4W_ranQvV0RT<8m!`gWeu0toPu(c>-`|!iDq-o;sR|gYKPeHJ8n2xS$ZEd5I{Z7gW(7eS(<J=_o=|PeAyY<FI5hil)wcjo<{O'
        '6~B0Xt+w$n0K=L2#aDnN2~kAQqDT;BqSSagiZoH3kYGL>AjK$Z<ZrJ?L9$?FPFJN#B8jv$W}d8VZ9s;?2WwFBNws{miRbRr=N8}#-S!q4$~mV(lOpHAlF*~H'
        '%vJ7FD&26xfzN3=n-^7fTt@#{LwMy9blJw%^JWenZ30iR1W!~%H9ZA<#4*@q2^bOB2;Ka%qLj|)=tBhcmUJ22WGnzZ&^-zIm^3L0tize)F9K27Kdi1kbmz;4'
        'wdfD#Kh$#V6d(JN!W{P0%dsp`fmJyrEwTkg02VSgY4%J$drxrL0$H0#xm7DDl1?-km%ZNMxg+T^_F%8}Np}h*Z@q}`Z@Mo4f?NSeNHV1MvFsF-cvdK=ocF@T'
        '!-<LY2a(Eza&qw?{ms?GARb^!*rBmPHrqmUZ!*{%@yxpoLWR==+gi9N=k=);()$LFA|1{MZAf>8QkVgl7&8#a;!p85odQlCc=i#*rWF|P;1XsJAk&{b3K?pW'
        '_Q;%tk`XLEI5g6sR&aWXxnH5D2$DD2%JqJSH0u4dj|q}VOIQoJ!O;elGBPgznUu;923GZVRoL)*LEz`y2nG=yZb7o2=?f;=mU(DzMs8Kib6b$$kyiPUVFJTp'
        'G}Qg*A@RUGBwx8*U78Dw0`{}ke$OQPT7+S^&d!Edcdu@rw~CE@>@s@+Px(02g3l1sxo_Gxh2f4#8p{@L$s8pYy4#45T-Z`76FXY=Ywm?TtxO<?R%s_0obtlN'
        ')7!SnZjp2)zPkb6MR#j=fCkZfJZ(6}Up{Z`sfko-p!0I=WUd>}jK#ZFfSUIbLB=Yu5-W&V=q1&VTG0!CI%Z-Ywa6<Bz4ZvEk(c=KLO!Hm9gzWEzSb6lyh`?|'
        '9drD?jcL~+HlKId<w%>;xH1f}PIC|KzZ9|?X6L*8JoibDl1TN8_qv{Y;85nhf+C$W<9c9$20y0?lEUe<KEzyuQ(=QX-RQxPUZX+Lgv3!PFI8XtVyqtEm8B#z'
        'nPl)n8Q;DQ0bJRAj1Mn%`6AXi{kd;`J(pvId%|sBKl?<?Q&)Zb2V))wY8)P6Y>dllqG#(^i6DBH<gJf`&A!t_G#Ns4Fg6s*Gtnu}WQ+;onQDV)Zz#`H2v6{b'
        'j)^j{!62f^Hi-6x?Yz$b%}fV7-}*q44z<CwKZNO!w?CcokES}eXsVef6#h1Nrot@hGg%YS-p&o03NmP48$<^}eY7`h=Y1)mJ&Q6&wdi2DMf*dezVH7O_5E!S'
        '9Xhf_2ajUVzN7L?Fh{p2?EO$ns_>uox1RCMWIa%QZKbb7BGlxG&|vF-KYFyaBgxS0HWa=g1MfqTff&<{BH@)UJo_>4Ll5wZcJ$~A50QcJ9qD}^nxtHH)AwB3'
        '{6+>niL3kNbF!RM*b^q(6fGfLsz|0nx1O62719H{+F~tNP<eut_WpKLBZeAvs9~GNb~ijY!T7kU1^OFPT_^eY$z1%Th{Q>b*Yl}ksGp~=5j{j>yOl*iP!myp'
        '0Ldb!Xy_#W<(DUgW9TG<BqenQN$@F$#?+iFDLnZr&8a*R#4!nu6VO;6L-`>jDzIH?`u?Jdx+;lq4nY}CJ145S3>ZL#X@f8XGT|>ouE%>|I;<lv0`wA{9EXv4'
        'Z$=;CrEb+c>cmH2aX&i2DH%?O(}bym{d|HZwBZ7ul>{Jf-p<3^l>MF%=L>Qn%aIom`VMg>S5O2khCaz=trwfP>1$eiEGvq7{0s<y6CNrke1_cU3o$hO%^(;-'
        ';mmiH9-{jRViTF0Y;Yazw&_HXCJ|P{i02e^76_%YQ=m6_mjP5w%)$?%00vOf2*9*smh$Fn(Z?cuijN>I=blTZfh{LQVoU@?3Se8h3XxSY^jFjWfEao9DUdbh'
        '?uh2LA*y=Re2y}Imm@35lCH(f!wtCl`TqfyUlU^'
    ),
    'instances/I010/medium_01.json': (
        'c-pO6ZEw?97XH4{{)ek-rAe1Gankoee3;$oNGq1AjF2kr%*Zmfo0!H<)^_?rg%k?i7U<hBEoGn-3Je9dG-ZLdq;C@YogcB2>m;A}3wy3_?AVE8lFrNrCgk4x'
        'oadZ--tGw#fBXYNEh#m5F(JyVAZolSrF1E&w0wys$eLqSA5V$!b&IjPix+2%<+sN2b|H6cWHyQ$*YV746gc;{zYnyw1gp*|oNS)MPwy4Cj!P?Bcy7IT_^i!X'
        'd6duPjMW^TTfmF6c;QYdbG7((qqv*JN7rFr>G55_{QBF0wt=rJuu0%2OP4vql1*N`B=Wj6LW!+r@b&_py<=qdjhRJbb@S7~ES{Y*Zo!9pfk-Q&l8fuJr58KJ'
        '-3Ntd<$Z`}FMQbj_(WhQq)S&m9o!E@TanGL^kfZ=6t5i?Gb{G~Z^(X;o#0d+4wP5(d-LVZCOE!5TRc20&h3__=StHH<m{^_Ms_Li@%4w@z$kNSludEttsi!U'
        'RwA?AA=6l$!#CG!We$AUO@F~kWP68m`{X9Rx>|U310PL!9@5!~cu+D`>ug1(YtIXZ{~@M0`WMc=FWkG1@8|H=J^K*zVfQSX)<ogg%%p93LF6TkSbc<3B@XUZ'
        '1FL^W7h!pfVJC)zQt;B1FA;?vCcvi23%53l(=SVzd&T2ve6SIKU7+#|(-!%3aKjQnFe3FajKv(@dsexX&x1w1z?uNKOxeKk()tnJdMp)|Ue~ZPFUs?D)bDiF'
        'O?v@oW$|Gx@`VLOh2oj*;?Yr<xY$9acyqEa`Cc+HcS<X70jhYsR@i@4g%-8YqBdG31Wy1+oj+(<xPrC%+%hUaP;aaQG0ILr00gVatUh;8$n4V?ssk~?P9&0?'
        '5OkTx3E+F0ghg`1pMV)!9+sdWKUmQ*ERM5Qgt!BPMjNC*y!|5yxa#zmeGj-a+|d7SJVj^S9F6RPeTwK)&R$u_y@ZcRlqS~FdJg9nYEBz#JGL+YurgE`z*x!}'
        'vsdlp44D$oEgPHbbQ@mCQU`?%`MsCalWQc{E8ybg9D97%xSOqVa_1ojA-wP--o6f6K)%HH*Nmkd_zcV-o7!4~{R=O0P$rC5zjzp5<|KvX!SK2YpLDnVodk`m'
        '+xVBm;^Ti)M)|!As0y;m!8~)vCI(W#79XDkE=NvXj<%kOIM~zO`ThC){!cjf6Q0h24!=V6I$i<==$GWG%t}T*2Fj$D`b1@0$9Grp`!~h)^+N8M@!(;NJiPTD'
        'st8>KY9lOheA8pj+ZuqkL$S&4-7NjQSanU7NV>&_F>8>CGDy6^y~`J<u=LJ&{Rjfw$*S-+TiD22<#4XJGX+VO?xg(t98h-Eq(Mr%2|V?t@Ma&N%GDK}K{fTV'
        '#x|93qLE5H#b!laENpuhSeq8h^6t5X;`TKMXnudHY;(*1N#IZyFJsQ=YMLKrlS*Qo#-Pmr)P`e_Pu+Gqci|uS)nZ{jYwXOFetufM<SIuVlEj3-%3LZXDX~fu'
        '1}l=1O6#n^=^U$(o`+@`d)?fj>72rg<|eb_+FHvW-7+5S;p1!2tQm7#B&tmB1ZSn{;0KGwqiJx%(rU(dJ?WxM(yJJk_=L!EiognLQW04#1xap5;yH_g<(;=@'
        'ok4Bf%owX#yf6uZU5H#FmQ*D@F2h}_&>HHZYNCMf;>MH0){60FnH~eOr3Y*Ddwe_v1S^q`(3Og1D?qHCWK9!R+eSfwaspW1ZYAPe#tJEEndQ@(o|FLuK^i~_'
        'Q3<&B*z2t>ea@nQ-AGyBpR<}N&)SsYq_WIfPOd#JvFB018S%rh#sr&A8#?cT8bpDrux}L2{4zA?LhC~TXSff>n}O<cJ0E+&(z29!h;z?|<#4<iJprH!@N0*z'
        '&0<oD)tG#RBoxm4;hghf(F|F>2AFZUma{=`3>D71@IJl<I5XiwdIe7%jE6z@=B}Dcq~e@c2-3Vn6w%YFSRH+Wm`ds>KvR!L_?hc)WGslruegn12W2^a@ytqb'
        '{kaE*z4N;t07(*ph@b_LAj(9k;aCu9qB<hMet1BNK~%}#ZjpjihLt&8mBxr9($<)HvbePl844e*K*=Z7a&rSuKPpYn!Z-BV>trbVoeE8goB~Tik5V^RIbW&t'
        '!U+dHsp)J=RM}w}{dWc7#p}>z8(Z&cIk>d(e8mzxQ4!VHIPejN;Fcv|L|_B-@<&A}7T3`!1of758Lec^1Kra-3Hp#UCJL<0ndC15kv}{xEIoJT%Zjz=2lIc_'
        'a*Y%pYe-=(yXxgof~df%oDvh+v?2ftnHw{ErYd`naEUZI8|iYYmR2O4XfiCjy~8ylX)*TUt`13e3MFqfgP(3V2LN8K03;+CQu|P197;SZq*cy6aB*>BLY-cu'
        ';=Y_5JV<}DeC)*oObItMlujh-h;EO1n<E_myg{gNnqcb-7v+>bUPpRI&q<`i8=(Q|j!^P5025-mJz4xI+@Mpy%L7ksLTr`;<1<|R>;YstqbDIlP0|>dQ79SS'
        ';=My7=4%DJr<i^TJ%yLN!FsOu8>CV1r+ti<Oj^R~$n}mksFZ<W`Ol<O`Y<S0e@BJ&p9=y%dm`vXw66}yPNu_~WJBhmy&0LRnC~_(!2|X3Bg1%x!=SJG(MRHu'
        '`AEL`urNRE83pV&_5GfScGL+&f1T|MDbHS=K3^_2*0am(1zhFhd>uZ$O!K~JO$z-TlQfof+>$v-E_AjLKDn^2R3>z?>{r_hyIL7f4)xMb)H~(*iKo-H{9cB1'
        'B~`P5szG;scYp@b{XDHW#$Udz@2QcluI}c`wVk={zcuC_mjl$COL!S8%}T5wCZLy8eQHHJ{MR%S>#0S4g`raqe;O%?A5N!y3f2i3;DtL4F-WQ8o*FU7Z@ZXA'
        'En@NcoLx?IIhB#2k9BH$=<1=6)iB%NTR+cz)uu$EZNpK=&pq%cbB~}%=gc^MV1WidsS1+9>9jtC9E;<Ai&eVOhanxKLD7W7k<ZN+4qg~bM|g2Q%8W%BJe$K0'
        'A3^}<_g>-SYb{j~Yrp=SlV8_xjBt-Q?OV&<mF}wecZXc5sPcG(wIME{iLR?-CG)0TfGP9KXee6iJ2gb3K16#$-99{fLha4-?5gD%3H3C<v)#|2kx+*ZQCN;N'
        '%QWg%&SKit0MiaXrcqy}-R`ciF`|qY(cT7#cKQ(Qbu;-rT(q~AC)3c?clo+#yWh<-ZtFB=(1;gNrU9beK18cbRufB28#Lm@6UaBfv&Y{<{er%?d4qZ;Cy3Yv'
        'i1zwtQ9p}<9zAuL!e2azGM+bIwUc#0bu<)e5$5Fepx4JYen&;RLfuux-TtYl_V)qsG)Lv<ld_yt*mGvC?V{n@qKafIbSlXaQ6cr;(GqCMw8|5#nEPLLRB}!w'
        '<}2P<F;c}ZB1{!mHBJAuNJ~E-?oWpMMI?@Kyq@YhjXHTciESeqTV)&pK}|%dZX}DGqM?5N`|taO)2N?8lG1e%N$^z?4XH_4Qh4%5j8l0eh(i*zQqWYKMyXyT'
        'DsWpdI(t?{U6n-W!BCvjE{ke14hB$RTMsOOO!xzl(O?^FhjU~aN(YGKDS*tG0sR3|YE{iPFFXK;JJC5#iE}!1Ql<{p=opP?eQ7=+2|(VQOv2tSYnB@3({eh&'
        'k!diU!Cp+J6+sK3uM&y!v^s3Mnid{Ph@u|82m+wHMQMePlWC?9LVf@20V61!Ia6*Ux}PI9k-4!7*TGhcP7rAlVbzCtPC=tUD3%xpy~#`(P&F|DA4CBRpu`Y>'
        'X{XD|o0IZ0B77AdKw8qdmuv%Dj)=sV2#BP?w)7Mtr$XqjrvCvkGV)H7Gv@7x=CvWJde9ujo4;cxBw5n6klEOQt6%v)qTp&5'
    ),
    'solutions/I001/05_medium_02.json': (
        'c-qxn%Z?+-b=?clKMZP}Q;K`z?X@;u7#6(oqI*CjnOWVGSVayWt)3ao!uH03A26V;AlTNz8^eazg6*G?H2Mrj@|h&hsTf&W*p0?a)j2nVac<m*ym`o~{_4Bm'
        '`Q(#_&9>d{HV=RF$-|$nw)5w9@zCt?<@AUBY&-wZPd>DZU0(vMJ_c{HP1c*_l9xl^X1ORq<<cQ0_{StUs*he$49Om1KD6t3J6-g{>wGmJ1>3H7vmZ^?%iVSi'
        '7s8b9-kiSs<P+0ezRshsWlZ=nA*ZiDJACo=k$mXZ%a{Ild`Ua{I+CdbHZ2)_tz^1x^mY1HGG@EYcKO_|C+%i4fA{j-zijX2e03S=L5Ahsi+>osz=LAgV%TBW'
        '5Ac31ui${ABZd=(Gag&a1wX-G-{k0J_dNN~zn{-a(M@)nzAKmP6MBevnD(3PWV+nFbiA^k=c~!Pc2xq*qd67wV&1je`SN8{$*Zys`xhuv>d%X`d|oa3Z9jQh'
        't|zl)*LRcW^54Zx*tY*T=|A7i%fS81te>pb%Mbgpp4!Fc9MykZmCd-vFRMJ>RO0kfUk{7<OW&>s*m%9v+Qa9&wp*9k&k8jPf7ieC>vovgrFP4<9>z7drT4y{'
        '{pkO|Ji6s`JAaw%r!(-HqPt}NWwTuudOO*EvFc0mcefjaPx&zL^@!hA$;}+M%SDk>7InC+|J0l=dnhyO-<9o41D@NDlMnOd;#6q%(c9#WCUqux&AI<nPIG>E'
        'YUhhmT>DfUw2l(EXLswp&^Mo*z}?Gcw^}XNhl;x3&;9oOa)2Jz{ZPN<oGb&M)47?nFWuyjq0Pf+Gp+k=flBOjw<-VMl)zm#-`2LsAhS$u-tG2_{;JCL^2d{Y'
        'y<V=bm7HG?aEH_WX)%BIe!u+Z1Acro9?yuYnj4OfvQ;<NH-+ol!u5^e`qofx4wr8}8xK1a_`5GAfBt?b7ndI;mTHP7q*7HTozJr7_noP~nvJ{qE?s?hxy!sV'
        'Rh#8eBv}p7NU*B$4>#3(HJxxhIrDAu=>4NL)`|7ex*XK~;U*{7OD<R6>D71s+vG9k$C$*1oUL;~?9JWlv&#w5^{c-8r<`HuMvUI5uDZ4TMmXHEMmx0YXY)-t'
        'OvVk^NAt!srjgG^H@FL|7`6la={@cU?g<_U9tocCbTSDSgX0CN6|7bcYVTo(VUOW};fUdc;f!IdQ;1G&2y8LzFzhiLFdQ+QFr3M}4Z#H#fW<;BUS~_H*J7oX'
        '6tBfnEtYDrR7<2<Ce>l74oh`p13N6$;YD>=sl!SgR_cgS$CP@k)MKR{7q!Pl?Xgggg?cR1ljF!Al_CO54OnWxQUjJ6u+)H;I*_9`V6A~@4P;dVIg(;SV8t*l'
        '--x9~EH#o19I@1h>o>AhjcipD)|#-^gjY3TsR>I>xULhf>x7jivZjfwX>JIt7{+UwvCvFficA(YW2qUhbtY0XTT>wol#mWeSPLbFv=xT*6^1kxtcMcPL<#Gn'
        '#9+~an?}J+qnw(?d)Q&vV>n<qVmM(qV;C*EoZCgY!3FCStW&T~!8!%&6s%LQPQf~b=)~=!;C4}PyC}F_6x=QfZWjf&i-Oxl!R?}uc2Uml;w^3)0xO0chCPM@'
        'h9ia(hBKMBAvhG|8UibZErvaY1BN4p6NWRHw;?zb<QoDjhAoC2h69Eph7*P}nYST06cic)D~2tG9fm!IBZd=(Gnuy`I205c0xO0sh8>1Ih69EZhBKMBAvhG2'
        '8UibZEruP2J%$5@BZf1Xw;?zblp6vohAoC2hCPM@h9ia(nYST06eOfi64EFM>6C=DN<w-iA<dGIZb?YHB&1&w<f92T6XjwietM5vf;)nHJbWPG5r-!X=i6RS'
        'h?OYBN)&7*3bqmjTZw|LM8Q^~U@K9ul_=Os6k;U`u@VJaiGr;}!B(PRD^akODA-CAY$Xb|5`|caGO`kHaoZ4BF^ntMVxblbwOFXdLM;|*iBL;~x`x1tVZ3!6'
        '7V5B2hlM&U)M25H2!%ePU>{Mik0{tj6zn4k_7Mg9h=P4YAwHsvd_;f?I=ccE8nDnnmNa0c0k1T&5e3_bLTp4KHlh$4QLv3D*hUm$BMP<=1>1;1Y(&8}qFii5'
        '5Dt7qVLqZ@A5pN6DA-37>>~>H5e55*f_+56KB5pGQHYNy*hduXBMR{m1^b9Xd_*BWqF^6Uu#YGsA5rdcyrx2WC)6tn^AUykh%)jK<sJ_tKC%}`<bq6aw7i15'
        'Md%_5b`b@;h=N^2!7id;7g4Z_DA+|5;v&k(MZCoY>lCb0uuj1`1?v>7Q?O3KI)&&IqEj0JTMRo4dkhB*M+_$nXEJX?a45(&1Xc_?40{X*3`Yzn3}-TLLvSd_'
        'H3U`+TMT;)2Mk9HCk$sYZ$oe>$TtL53|kC43<nHH3?~d{GH*k0C@3@pRt#GVI}CdaM+_$nXEJX?a40A?1Xc`N3_A>a3<nG+3}-TLLvSc4H3U`+TMRo4dkhB*'
        'M+|2&Z$oe>C^rOF3|kC440{X*3`YznGH*k0+$WGeNl2q4q*D^oDhcV8gfvS+x+Nj)l8}B0_Jw+J5kI}hmEiWau~p(CD)~&JUTnmBIFj&0@JvJ*f@8JE_E7F%'
        'OTrz&J;4LPBf%4zzJP~X9odP9z<NQOs24*Kggb(Jlr|-DmB>}Hx=QpaSzcvwZNqRSxI^Pxvb+`-^RZ!+J2;V1G9HC2u4QUn!*C_ICAcSeAb2ErLV0jluVZ>0'
        ')9V|CE5R+n9h#>nay^mj$@+Ry&7KMNOmJuzt^~Iz(}C>jK-N7F!GQ=4L~sChjgIWby9;8&a3#1UxFfhn`H6U2M|?QP`?s`|8IH;fN4*%109S%rf;)nHf(L>}'
        'f@d~=!w5ks%J^oKiQbH>ITN{=$UU}~_mhbvJP{n<i!yCBjvbfW<H|0ujDWW(VNI79)`zgZOIYJ2r1KKeVnG8^u>q;rfK+TiDmEY$8<2_(NW})EVgpi%0jb1*'
        'RBS*hHXs!nkctgR#RjBe15&X8sn~#2Vn8Y}AQc;siVaA`2BcyGQn3N4*nm`QKq@vMl^Bpp3`oTWq+$b7u>q;rfK+TiDmEY$8<2_(NF@fO5(84P0jb!4RBS*h'
        'HXs!nkctgR#RjBe15$|rsl<R(Y(OeDAQc;siVaA`2BcyGQn3N4*nm`GKq@gH6&sL>4M@cXq+$b7u>q;rfK+TiDmEaM7?4T~NW})EVgpjK0jb!4RBS*hHXs!n'
        'kctgRB?hDt15&X8sn~#2Y(OeDAQc;siVaA`2BcyGQi%bn#DG+6Kq@vM6&sL>4M@cXq+$b7u>q;rfK*~YDls6H7?4T~NF@fO5(83+0jb1*RAN9XF(8!~kV*{5'
        'FZb_QBTx}&5$F(j>q_mxfFdIT69O|D^X@_R%e~opf4v|{f+Pu&bl>>x!GOSsz=Xhzz`Jt&Qs3M^vg|=cphciV;N3&Y9t|ioA}}E^!$I$#NWWCHP>L2x(LyO&'
        'C`AjUXrUA>l%j>wHv&Z=(|5D~u<XqU8??(dXqRo!F5948wmI)I^BAm6BHkuzeaJRk#RPO=L|{VTu|ma!^Pln>Azf=bD)th^xfCUYY*O^sL8l5fHcN`p48Ouc'
        '^C(78<^*L<Q04?>PEh9VYh;5q^9F6^4cg2bw3#<>Gat}<O)FS9D_A+JQR$RiM>G24uEQ+6*o`i}W{!!;8r7>98(pcW^KT3~1_d~1q=P0rSMk?j#{@cesUq<r'
        'H`zGVTDYpU8`&_y0uw9^j#Y?Sh&qURhz5v8h$e_;tb&NUQ>UoX^ipUcJ8>Ze8-n<p?N!V%D=~TJ)tIEtXLZ*xryThxIpz|lWw(28{Z-WIj^t8ENy<>xyEr<$'
        'bX1LEd^%O5_t!DUe3r9BVsz1aFKQ&atDs|g#i`ifO|&r>>&^8@$J?0<yv<sUyi&38dZ1(O)eYK0^dV>{65@3t@p*VX(&;?3;xz<2ypj)U#v=(@Cs42Grnx~k'
        '%?-L~ZqQA0gKnA|bkp3Ro90GQohmF-#Z?LqL>(Q7(T(b~-2JYDj`<j>>QtyHrkfypy1QK}wJf^v*HNcR&7(@yB-cUs;JgVsCe)crt%?sWTt}UXHJ^*s=al`;'
        '+>g~-v|XxobWrQ)MAcwZI8>`GC3Z8ZbF~g_#QEGc_9hCgkiZo}6$(#Og(s@Q6IJ1fs_;Zrc%mviQ5Bx3iceI9Cu-lWXYj|t&V({zFW$$;P)b2deP*vw(p{Ki'
        '*Ly|;Mnp#3z0GiDGSzD+LsD@p0w<+u^*;IN#5nISJK!8=*#M3ao)Li&kr9aznGq}%yj--Qgk^+d#9n*!kI_mwGjupL%5C{BEU@b%BN8JrRb?nc1lxuZ$_U2@'
        '&xpW?y>{y#Rg#G&40qvj1p2$U#0JPzmZ1z$>>5faBP=64BLX8LBlg<8KDv^da>p&rSn0{c-Nj`p%TR_W_6;SJ5tb2$TeubhCc0D_Kd&w)y^9NMfXIl%h)iV}'
        '$`Hk&p@cHRGQu&!Ga@n~F(OkP2fI%EV=9eC>Dl)!mA{W8f@4DoWrSsfV}xf!U_@fXJ`>(Q`tm5@W3ZZyUVe||MU|m?iQv>wLK$Hh;TYi=5f~8}k*N+t897x;'
        'd5S76l6oge^X<0HEESohBC}LvmWs?$aeR*=<-y+2m`X(l89fo7!y>z$HC~x!CiDL4WE6+eVU?#NSK5GNt%mzJr6X9%ILdg+1j<Cpu#^aGMuqj9!uoPyeL4E<'
        '%b9SD@QetIh>S>#$W)-A4ACx3yD;s-v<uTNOuI1c!n6z1E>ycv?b=YnGQu&!Ga@h|G9ob|QyqpfM51jdp^R{h@QetIh>S>#$W(`+43X#>N+=^NBRnGlBO)Ub'
        'BQn)tC_^Orh7!sM%LvDaz=+6*#E49F7|IZdp`nB_!ZN}!!ZRW=A~7OU9fmSQVr(d(jIfMwjPQ&Ij7W^gREMDqk(e4vC?hN*93wm<0wW?LGSy)yLnP*g63Ph6'
        '2*(J|h`@-*h(vW5%CO#sc6>rxKA}CI(56pl*C({?6WaF)ZTy6Gez5Bu{%HsB-pL8y$E#?0Ub#FU#M`KSnyhh;#v8RZgluCPJ=Gk;4xcqKsf1k&?9tQ4G3;Q!'
        'M14#n`z7B-c{1a}2U2W)bmJ$ibQ^Z~h)TAPAzGiavtC@5ySeO>tkFLfP5bwdhxd{EZB%C2qiMzKAY>ix-y=EUN^nbXM{rN@K=4TLMDWaXQNg#0x9^u9z~>u|'
        'uwvL^*kRaXIAAzpIAJ&wIR@c^WeS!lSf*f^f@KPpDOjdpnSy14W!}zTx;Nm5nUA;<+!EXo+!H(yJQ6$+JQMu>vtD}wtm^?*3|kC440{X*3`Yzn3}+1At?Q3h'
        '?H8xpiQd7-4>5!r_;CBUi#~od(ci$wH`wzH><=#)Z{UCjiHGRhnH-M$$8-bd1FW}l41UeKvulsvAMQt(L@S0Zh8>1Ih69Eph7*P}k;7!(>Fh|cbfao9qc!SA'
        '<pRbzX2##*j^K9{(~U|7j2{V}2!2;J9V?rT)lEkVrz4fqk<#f%?R2DgI#N9yDW8tiPe%%<BNf!K66#0|eON5p?o>mPALW){7aTqeE%z5#a)BfGK1cb{-r|A8'
        'M}nuDU2wt=A7r<eZE#k$*PJe8bSALo`!YJ=EM5t23GN8)2_6U@37!a^nJy~$R`KF_`{k)v@*S)gzWwO@5#DFP-@*RoCU=Ab9wcHo;hAI{Ew?A@9+$hH4miS!'
        'VT)mhVUOW};fUdc;f&$CpX%7Yhd-)vgcZXU!w$n9!vVt)!wJI~!{AW?{`krfRt#GVI}Cda2Mk9HCk$sI=T_$7A1U4cBiitDbGN)!`059aZ!d6_0eyuJ6+Tw@'
        'RN-?iVbzSjp3+M#IkCozb3Qp+a+X-Ut&Ha?ysz+~!p91qDtxZ+m5fR)quSJXTj5=WKV>lbvScQEZ)EtmT4M2`GG46kslw-4K1?m(^^Do3#%qOl72a3)P~lG*'
        'v@Y8;d}`2@P2?oA_*5A$*YaU%0k3DwH8ox<yshxQ!iNeUEBq;gUQIc%Bqz1Os9b(V<@SPHONgljyq+@O)OfA%w!$BaSW0ybu68sjc_%Kh_)r-yR`^umb1fgH'
        '7Vvt;LQ~_l!rKb(D!i}ovBIYcpKJP$85D6jM4N+1%r@psFL*s;v8nM|;cbO?72a3)P~lUBKV`Js6HBtf{v9Hd!{vRbyM&lp#$HcZYHGYzcw6CJh4&RcRQOoo'
        'b4|ag1<1LIz1331rkq<jT|T^deL=2dG*>d3D;dp|jOI#4FK=n5WKDU>$SIXhOs!+_u`*t&@RbbbYL9<@u99G^m7L4pvJlpJdV$tPw6y?N3-GmoPz#8)fK&^}'
        ')x^D)TB$s-O67?aeZKUTcNN}O_)y_vg-;be*Yaa(0k3CJDjAeY2Bnfgsbo+p8I(!}rIJCZWKe1ulv)P0sqwbLy9)0se5mlT!lw$KYx+$s;PnjIrp9Z9cNN}O'
        '_)y_vg-;be*YulO!0Q=uO^w$IZ!5g7@S(!T3ZE)`uIV?mfY&qRn;Neb-d1>5;X{Rw6+Tt?T+?rA0k3B$G&No;yshxA!utvzD}1W(xu)OL0$$HhY-+q#cw6CJ'
        'h4&RcRQOckb4|ag1-zc2)YN#b@V3Ic3hyg?sPM7E=bC;~3wS+4xvBA5;cbO?72a3)P~l^RPc{9f7EtM^YY#0_duox|V~f<DTcq~jBDE(MsXe+#?b$_Y4=>}#'
        'zail3eb~cn`Lfxr+xg3OGFv{c7X5a<e3`6wFD3G;<3RJ5)owf4yl>Tq0zYIiT}ab*HkCO1ikZ}P(`lHsvp8*g7o5v!8lKu<+LXFH>&@&b&qPc}ww+F;eK^07'
        '+J77k>-_X7WS5<@(%O_=?4s$X&fDm$>!tV7huAqgn?3dI({%U^F})A7sWZMyA)bfbEEga8^=M@K6xz=8ej23=7CIYePwA=GP)2m!G}>u5sOhwy&TQy<W5wnt'
        '(JsuAbe%nqyzW2D`yY=+o<+6Y(=0{f%SGPjJ|*Y7?7h0DS@u?DQCcT`KaHAZQbJ9ZR+BGZ#9q%M&z4<(8TXj^g8$|}{_?l~@{3>n@)zIy<6pde``iEihu{9w'
        '-+uG=|NiTL{;RidfBm07{q;}&?wg<d^>2RmuW#S}z!)b5{I{R~>c9TxaM|0p#!rsfSof=TzV5rn)fa!rl>Giv997_lb}{eTp#qPyoVlky`X|$;nR)7`LDfFx'
        'Y2S&us3Eka0=nLrR0=P)rZ=sd`Mys!N{pH{J{%_b^(o73*RHl#rO~!hRHtla!D*LV4t?Jbzjr992~!EB;-0KG)7F$)c3y4BZ7IT%nVC*o$>#-ZcOU1AdAt5%'
        'a<g5&I=_0^Rl{bS%-;92A6?Dj_tts&v}+lEF@K(y3G^ki-DdbKPcWm;F0A`@kDeXNmr~KoRk?Eh<v#b5<$BV-w2Lpc^Vy{T*w1zYTCUixcm4Tr*)0~6VgJsS'
        'rMlX8{p7GW1~ub?_}<k4a|nI>;iimtsr*a8keJD;-E8{q=JonTyDI2NRS1tFl584&_nw4&cE#WA*30R9@?3V*;xOb8{^nG#=e<=z_c6ni|K$6B_Jhd}zJICe'
        ';TYMr+udd|?95TRPAAMhDTOR+y8l^`F@34y@m}6jNZgS+p1=L%sVu<os@>!?zx&`J_5J6&d3mY+W!6tt>yq4I+^2T2xryyRuKL+_&t6StKhyQRoi6$zL*i7M'
        '8-6i=>D%>QpjUs(e!gqFb<sJy$<JXK`j@iW!|cs1wOJ0YXU6E)H@Vnvk^fIK?v~G`hA;J|mtTx`Uf*+}Z@*aehuYcvFC-pb3cbefrvDW++vTF9q7>FJQ2(j9'
        '9;kE#+x}fS!75?T?Z?T7`EqgE3ii?4<c%gRXPMWW`%mRs-NREmUzEZ>oCK%cW$t5k>wS9Oe0ELkUN*bcYPmjC`z`z2Z{IHmqTI-b-L~5fFLhp)O*!_u$sxO&'
        'hs%}Y+&nC&KP;PR{$Y@8^)YypZ7O$&<kI;Upd3o(rJPvrm)pyU_{}eW`kSBs?0bJ)j;rq-3%u;x`E$FN6li}cKEC_%{K8)!zW8k1EsbjExm~U1FYhMhOr1Z?'
        '&u7ZMxBKpQ%HRJ1DG*(A'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-nn;cT|(jw=TU4N&G0%jS&k<l`cdO5Pu?3K?Ui8Ac*wdLN{~}6{H0#N(bp6p$gKX0trY7pb#W9=@3ZH<h$$Kb<bL7-9L8L%${fV`^+<Y@Ar*VA{ST4@{B7B'
        '-P7CUvAvtEf`X!)tB;2})3dzEGQ?Hy+*S4k2~2~eD!hI2#KhiNUOf?)E7|PZPwdKH48uYL9;7w~$aEZJl?pXWbL>6HE5rZz)T^XKLAFr)1nB!sQZ(u+`ru#^'
        'c{mSTlTv8vFC2OYMOSE{KUt;ic1VSX(nzbcumh)1WDAylFu5T`U+-9@?_|<7b&}}^w9MsG?zquy-nu&CHa(CzF2b}G%EiORlEWevc{wurQkB{nFY0Ug8_6}g'
        'HGcUG4;8c<{xm=octluCn6F5mhH$y@xUuoG^Rt+38M7s@#4-hZHoSa;$ZI99!%onPXtarA^7|~#yco>RGQ9PZ>jse`eaX69A1sUn7L+}{(D|EH$WbiwF)y<w'
        'cRyrWc|x4qb)1D+r}Oa%UB7YNh{alcV6MhDCUr!kDE{A;t?K02KDeu~?P^R(a2JiUG6#E74I_STM>Ewd#{(O|6x2FgV5^g`)2d%K=ejX&&-LxQR0@;CA(ZRJ'
        'SS7Te>X-DT2Up;&$X5m`a1MHwhG-0BsvyK?GUWIrKaa~1i&H5~BcEBBHTkv;BhZp0PVU8!Q!EoZWnb8|8}Sdh&aOr*cRa?%GS!6fG3)fE0-o4Q5sNxv%;7~y'
        'PVOQqg2nd**423Jjn<WD@Y5FHO=^G?v<yKCt^{bZm<4bEb7x!F#78sb(Ov?E7Rj8!Zp4RNMP;piUc?$mL0KPUy4zm^X6Db%(wz7)nGIP_k=FIQ3%^vTd;5)E'
        'wd@<+-8OAbp>stcV#T_FXOv5HjSn77DKx)4_FcL;=U9_&pq8>pwD{lDuW>Vi10OhM3hD9e<Kjvz0o|$(sKJ?Trd#D3?qf0+DlVzRCTNqN23DURG(F5A$?gOU'
        'slJM3ho?`^u9iL4gYxE)AM&kRRBHb5pllenHZI*i!tEZW0h`$8LDX;6q)!uwx>1(4@oaT1JlyV+9I*Dr0gjpO#z?>Ky(Y>CefCu&Pl^z*S^!;^ZY#Bf13TVU'
        'N_`mWNzoCD(eka3TO9in$A;x!F~Z2oN3zweh=E7~u!+V~z=UBF!AV~@>m)zv)^{*bUcbw;2hnDX*8V^uW9p|FVSj<JS3uY+AnfY*-D$#(8)U^Z+V4AI@G-!S'
        '14w{$TVcnP5r$I23Fw2k`*MK3vZ&O={>vln5|R~i{}~VB<90s;a_n=1rBCV8Lo?!t&bcl9C`)84TV4K}zip*t5LltD@wA7tD4?YYj02cEz+VJ}(&A&xZ{IY+'
        'JP>4Hi2z&C+W5iK`53?e#e&&^JqB1!K<YWb--u<iwNo_wb-Cm{AaS>wuR^YOLWPgJrOaI&7Ro)yh1eC%txTUz^!%b5Ro;Fqp3OE+nTNZD-#G;ck}_iT)xd1@'
        '2S(GwUZap_GIn|5pV+DPV3Vx|UaH0jS?=6|8Mdk7RnF^SOY`p^H3RIgs2P;jRlLb@{ro#P)7Mn~o%QNdchy7}IuvrHlMRNczoZJcqBRxfpu1oH+>%>#`cxu>'
        '(TgfZ3;TVtu+Z|juPU_np~B>%nunduKaG9j+?BIRY15pa!I}KEjMgqs!N9#SvVaqI5V#W`Q?XL4Tkpq7aeY~;1#XfPcK_9~VU*=gG`M1rFe^Y+Nmg!mZKq$+'
        'mZ>As6ZR2)Hy6r05xc&aOM3mgqZkZ3fs?yT8wQMryDUrqQNOJ%cHD|;bEN&G`!_k!$r=gZ=7h}-wN7C?m#Nang$So$R#b4e+sbLvKk;rcp3BZET)6i*{y^cp'
        '70nd3op2WJ@O$cFj2{sD5CNNwOVHDsxT%;nEvtNI(2#2<zgTzS<o@#l>t~I!Aig#$w^u#cFeU^a%_aqTX(ayFSrBd&dIS-(o1F}kYq=Bcnan<GP~OxFYDP8<'
        'GW+O6dlx8*#BzPT&_Bg`F(fl(4wzMQ^4RHPQ5Hu|xW5%GuzA*`D$X4)JHmxXIx5CZ?$nJUg{i>e2jcajNZ~3#KmQ^PF{y*?h6d3Xtz0{6fR_M?%K@9M{nG%Q'
        '`AOD=cP1j>v$ahY7|*|tq}!Z3vy-2;4HDxX=UG)g8YO;=B36`}vX|T2p1QjvD&$`@qvEzyFcZ6TPAo=h+kEV+U{l<?yrRG(mRh&}iq`s9&DJ#4W>EZ=%a(r!'
        'TQ@z@YOo=${4^;e{{P+X%bUU08z!1{D|XhyP4oX-@$!L;&jJ}=nFb+rh{jk7fO@x1ycA`bnhfrrliTZ2*nih9*xtgZO`Bu^_b|(7&nIFf#ocF?E=8f9d<I3l'
        '13C?f(P?<O|LVsAaJUQrTLAE(IRJB(B>EFgKrg^1gJwcz4F0=zS-Jm8Cxe~&#h@??Rk#AO?5us8UVsq!fUdRxEL77GkZ=Yhh=5snd`w_?uPbO!4?uGeG8Y~x'
        'yA8q-LGqS^<h6+h@oyWg6@EyHWJ4$QW*M!KKO~LpLQ)4RIc898$Ly>(8+BN?Y15#36->ktxkuyK(1gL$h}{nVc@Q6a6x?MQs9~K_(A2mI2Ja{!T?u3mAIs=Z'
        'jANYxvZ<s^57}R5^jSuus^Wm6npr6C^3w%@oR3bll`_b*fT9Z%1X>?K)cfUtu42bHqk~EzfuiZ}Q#9yzj%=1k86Et%)tIuC>*^yx)u^!{Ru-5(E_1ld0NwE|'
        '>i1h(FndWE{r**nNIE&`N}$X-P*~DWrX^!4UrdrzCig?~Bd9BX2&BJ!R-hXcTU79-PKz0>$&g6bCtZb>;8l>B6)@b_y0aAQyBJGl+6gEONlZ$P36#4pt{+1+'
        '0(M$|_x42+EA%)TrN0}A6Na6%>4ZQt_rpRuxTs=FiSEQ5L%mTFC)6H&3cd-?U)9s=K>|44SidtJEd+0;Res??Zl<bX($JS$J}P&OVKB;F8kn^V+Eqm7D>M&O'
        'XWK{G>tVY${P+Y}F9vm3{Uu&~ZAi=zW9+%w8|Dr;T*P4P)8jE|*jSAE<|Ao1|6w);am4sMqVtV!X(fCqQ!VL+g&p$Q;ZF<~)ei#QmW6uJWQ1W>;YpD_&>npR'
        'dldwVCrA(;9*g=L2Nf`tEI^~n(~^5&J-RW-n?VSeoXuMZ6q%vO3D=|NVz>@{j>9)mkE*}T*(iS29ez{YM!UI9Hq;-*azc+9!Qq>DJ;bh08>sj*6OZ6+*rLxu'
        'u+8m$bAmeb3T-_O3Ky<N&4oV()B&57yKwkKxt_lGzA6NIiZ=&?ak1xxdM)Ir*u<bW;$8*##6*VQ<a+WL5fi3`S!?i!k4f{0#iXsWre7z?VU4(US|Ctoo;pJw'
        'Iy3vy?(egt)~5ol_PaZ)9MJ8``Ha3$))1ZBe4N{%rZgQP)iBe^0V(sXudywW)+Dn-JG=41-kH`~6f#?Fr4c2!mE5$FaV_kZJN5T1QhlFJ!?4;)*}v|^f8F~G'
        'ch0}=*Z;cbhpvS=1pH{&Izs5WMH>AdZ(@-CczwNt#a=y7vT>la#kuVd^`kv0psF?12SMc{LH&k<w~IC>XeuUPkChQdYFrTvHbEuje+Tc6D8I^KwRP~SzYHoU'
        'SO^#>imhx=Ej1v1AH&3?CV~w>vtVaX`0)P}v+Z?JR?vUrJ7+reqUhg#C?FD!PVI__$8*f!GE`a{%@>=xb))Fj1S7<*$D?F`sV9ho$UdNN;6abkVSE<_gEtu#'
        'FqvVaEba`?1J+o;T89@b9RaU3b4J~t2b3OwjSMRL2^>&dJSQP_U-0w)TFYSPB={_uYz8%Ld4Vh7p`G=)tx5kh2r{41Q||!N0mou=P^w-Oic<}2+yQc|01~gj'
        '7toSB5<v2eFr@x-h|W|e{{P#IrwJXPyBu%+Kh5IBzWdVr@GVmET<*Qarpi3iYhh{xpQ7)Rqxg^STEuuYYlZ_ry8y6~1qMta&(%lG-`D%&YWQ<s^x>X`Kq%G6'
        '1K)+?X~fo%3AS4k_;H`Pa_<%L@*h#$VbOf}RDNH$pbydme;w!A05I9M?*K-aPGt=}!fzE-2nikhtSub6K9$d_<L7~AC)d}JIeiC1LgdtmU?JDvLq1$?Y;}20'
        'H<!6(w;z4m18t3i-u=B@97qkKcGclSLVk?{q;*)0?elT`_>*0YKS8WHxYouxWN1iJ9jfIsX}p-!!LJ|_PHUFyUX(5agau}MLqftKcPGa;q-rI9P36<ewz77%'
        'b3AY>%L1gSmF2xuI{{oBIRVcFQDyu4s0)h@H`AnN0Iu}U8+YGqTjbZ{i&4~bs0s4O`>+?MRyG!Y==_Qg2@P(MB<I?@2;p@bNV|<*`Du4c0k|7qY(_nY|3x18'
        '5cXwbclSa!ZJeHu#t*6q?AtGOhtkgCorj#A=Ht~;y&{HME3$*~6;O${Jr4fU{m-8qpvzF*m(SWLQufaF#jr<!_2&7eIx?%v-e>L9@q~~N$-0`=<)8^dL!Eq!'
        '_U;_^?4VxTM8)SL^h9wxRc1(e1yck>yZehz)!rPMHWl3_8CcTKytZ<Zbc4zFNiiWKP34IMT4wy7M>s3K!-+HE4ZWA`bXSuG=|nfrw&#;?hneXr4uit0St7YX'
        'RF#b>&CgdMsc9tWEuX<7On-U!nXtZ+Ol!vb91(a;B-5HbnVU(VK$t0XqKhd4-;~9)7AgGjo^kU-Gaq7k)XK)wqpKr>VKxJ;AuZR8(JkM{rj(18l2^rW8GcF^'
        '2_g*_UH4+KVo!3rd~A?gOZT<0F!)kfGfuM^zbveUCsSraX-vFG;;GuZ*qtChQ?HaB4^ze2WL)ECeDSda{1YHw^_5O52SSK>b3zNg_+|PKv0CES%fb-zB+3?X'
        'fJEXU3lF<$V>j}@1`QP5W!()@`Q*Kq8GuG+@BGAT?MV{Fs^05J*_5Y_H6f*bCe_r1?F~7Udwr$}>ZqviG}Mv1e}Ej-Q4Iih@i7S8ja0Vt)cD5BAOaY^>;?(c'
        'c`@7r&p96tQ1Sx1g1^=a?A&*ok5B|Kg-rFfGa8dLC3&nzg1iprTEP33{*NB4$|#!ywy9~YN%^B28jIZ_cJomZt(_&d*ZZHZ3K+SxCJH<iUTr14+WgzspIdpT'
        'y`f~ssc?bfaasASY+0RW2mi{)y=E%Tcz}}ODcNf8>fU!qfB#<lG9{Q*!CPGgSIvi}Vl=17{ci9cQ=5Q=;erzGh`?BOCaLESnAR*T_?e_$2r{j?Scoy{$WfSD'
        '$q!C4h1%U=zI4io|H8l(rxe4j-<{>w^xX~|P2h0o<=&zy{mZ$*!0u*K7<nlCOK0%BW0$5fDFov#Flg%+VC*^X+dpsY-#=sQ$A@D*Wh=2jl9qgPS71N!e*W7r'
        'aulb7YFoYY6Fh1hu9PoN>^L!XDkgVoxqY|KuzSt1e^T+{u?=57)R+F0nXg$RioW%~MI}0-E1kMAb|oWv7e$J><LX^bWCrk|+7nV{u9`PFOkGv~`)4#%C$2<Z'
        'N<Uw|WmP-ZUErdytX3TP{_XBHtI-9KeBPYW^ZC4%=Q|}VGkCo$uVe@CA*trReE8Vql$oRLCf#cYbN_xVZXqlobkNuVy*GOhnwGR9S2WHp5SN-V)3!FYINP>1'
        'qGwg5)&>a(e;d-hW*6woC#BS)7020uV$A&cq@Xqu8zy=sC|b<Io(VOV*)?S^-$}92dd;rW&F`;Wr|WS!jchwi&Sj-$hd>3mW*p}U|86VW9^%GI>M#6wvqR8a'
        '@an8@)3iqXl1P5W2f)pN@$}J8BVEyzcX_?OHi6@#5p@B40$)-X3r!BYf1I%?Gp0_?;0#NPBKa}OnsKLQ`U&`&YR@l)p{h0HYtxy8#jtFx;z{;^&}=J=mhpNZ'
        '&?Oh>lK2UzG@F|;)1W@47+RDI_9u!<Yz!K77K-?EkJY-CWUXrV6NIqB4filwgEGRilFy7+0VoM<=>eA|9HbdXhJSJhl&jK=!)JlJA{z`41W<aVLfHzA6IfkI'
        '*-#x)(Ny8IYt(Uf)357*^oIoz$)um)R&N#p70znSOC*)Z_o)$rT6$Ns%OAB_j4VffdHZESWC}BqRa(|&>r(UW_YI<Z+r0&C<no_!R4JLV{BzYhuqm<2R_$Jo'
        'dbMSbhVQ-8>d($sYnYwy-1z<+yZ*{xWCXitn7O!!3M#&4Pd|gTGBXeCbru#B%3uFu5F1+<8h+D$<_y;EU$+Ruea4XCPWjjEXf_(K=zMHsF}gLQA{&8`^{9F6'
        '5C|iz0EPX4!uAh<-X%aUHZh5g3_G9z%*`*!D9VEOFTy;7?Pg}C0RW5wIGYv&Fs68s`wkdPzX8Zle?C-HIglyJlGm$v3ZeVY@44@ap((ozIFf;4z-_<)!hqig'
        'aJ>?Ss^$Rx9ie++R`5FjRBFZH)72R$2K*)%R9s<X0b>?Y6CMbwt%1}v<{&UU&HkXK+NT%@kgFP147&b)z;z6`Je|O%+>!m6tLg;3iA9&E(weK9jQGxsD$`&f'
        'svLI3HAa9-104N0Bh`Mp9<CwYg813jVfua6j5ujcAnH1JkRBtTqaPpkgbIMaV$6ma@Mi#i55UW<1p)j91HQ<BGo&>0<GbE2?%?|k`faHI_RUrBh_1!8>$)ml'
        'kjLAs2At=am-&^L^Z31)A8^J-6h-UH%r8i%$7^VvX0N`7f*-Y>F;_ZjJ@-NK>*kH`x8Q=-%O83vPc+Y;^!|Q3wWuZhgX@{}q_S``_U+39FJNN}XN^X{r~lTA'
        '*!ck7y>8^;_7y*|fe!tSW?SchEtiAE#-4`liX83cHxD|H$$>PB+JLdIJM4wd!i8g9ThcGn@p9o7_OuqwjU{-FwG|~`aQ_+Z9?p~~Su_^SHQj_e=(Q5at=#{O'
        'YZ-k(lymx&NI7=l0d~7GP)FL_xIE}^oU}Yov~G@WFbNHwqGCO=Xx_GFRv{Hm0`Rwlch|3LKl&x({Wz=Qqxa)N`(cV>2j;lTh{ApS{f8oo(qXDeMup{Z(2nn='
        '_MH!XJwy~mv_%aOgH7TeI)lX6(qrxt_sCe<W+th}XQ_DcAOW+~oIO~M!3-8JfXVOXU@+ktES>|CiDpg4%0Tffm<%_IGFAqPrw`uWa+JA*%aynZ{?~*^!#7vs'
        'G2d{);E#@~ehh6HIJF?q{T)O71ybS7Gn=@314tzOP;F6oMe2Q;MO08tw(T*~e*G_kpVGLyM3gKQQ~GZjOJ^jE^*p<8^2_%$SClll^^AU}cuyoIi&X;(^^q2a'
        '-{*gO96o<Z6AT=s!N8rdKJ?)qpXm`t+BoiD4Lwa6W_b%~kb3787L4A?vQ4K@h7Qk`i*CqzBLg<}W9Y7mIQY&6N142SIsb+%jEJP~%k8=<;NX@A_K`geHgn<K'
        's&FDP4@Imixf`}8_>tE__{S*r@&Q%rF!X*uGi@X@M?(g_cv}d5O*#(4-3j%IWP=|E|N4Y_bboUppjRXRfrrWsjExHWxD1-$*63%?(3k7bc!iwugmp1i)VoFz'
        '4-shfUG2T(h72L$Phwx#eMI9>)q7`UaEfrZ@_XxICw^?7Jqaf6<^Ne1>nQwbWzFAdo>P1z%4nh;(bHD@8eI5N95mjt(7w~na!lcVeW|O6;-uS!B%|B`;QutD'
        '0QYh_azZB8Pvgdk!JpC?M00RE?tq3u9tb&2l%O`EOjth(_r^6yKGT_rEsE5ix4Ax}X6U#w@=v(K)XQR&zhbfd|8PFV#xiE}`x0zTsLN9ZGd$K)4uj*TG3V5s'
        'bW=1yu9Y8sW8ayTIHmyit`s%Ymn#7?UU1R|OdK>laZ=%af0v7h;{5BrNKv2f9J+{^5iuG~08NwSD`9bjSFu$=Ug4J4q~m(DG?+0bV4Hobp<8jb>E~$`$>7hn'
        'E}~281?E}cb62wj)Ews~iuOiQKnZHWVgWL(8{!qI4({NR{sK}A`id^De@hx<Bf99OhWds(FZu_rcT@T()N4MlE*ANR<P;3Kte>kk^>_w_&RhR69Ln%Yxdf*r'
        'W7J)m$J?=+C>3q+ciiNdMe={VzMTFhkJK2}*Iy`)#eB1k1C|0T5*T<EjvuavJ_+pho2L}p@~Sm7jTS(s6e8($NcxHZa`6f>JZMqHKGROvo=%q(q%HOL3|bu='
        'HyMSvLHv3Bk8X2qLsZ#wV$Qb-@g^Gme0%li%^ayKr7yL09(Qg`D*Rafdd-G<&(T(f#($#3=%;Uc!rK99FqnuDyqfc*0`8*BE&Eh8vEr=DBL#EB<FMT7cO0|#'
        'Vg$e5Gc->xnTv^a%nRgCy$Su*mk=2yAtBq-qW^;+0|ID*0G3zH)2nay*BNCW;Yh3=?Y^q~{DNhSV4;mNc+AVAcls50+Y=neWX>V_n$O`biVtCrM&KK_{TM;c'
        'f#*7Pg(kk;v#T&lMCV?(dv(LWJpF=NdqU8H2^a`~7<)1$S@z*vyk8T@pPYYh=+dw51P%uJFQ5B5s6X7C<q543;S=(TPkkeF*0qvL_O+0qIkd*JeTwyOAGuy$'
        'mW=P=!x9&%g1Xx$Ukm3{z=OTGWaI83><xar&hkjF))qPUqY7#A^Ul@rL?FdDm+aHpyo%Z3rs#_M(ks`20AavYlTiV;Xv!jKS=g3EE<4oVo)!3)g?JH;xjDnn'
        'lYhOHcwYSp!2FXyh;DEy|0pnU2B*jQFx*co(yGZ#c$#<ET%Uy5n{B^UqGnf2;;R?YZE(3gui;w;=Y{PJhJOJ1FH8V^zV?I<b225Edy?%5ky%&G6^E-pA1V>$'
        '%U6eX<jYHhT*R85C81Qq{I|V+3~SF63xVVGf+yVps#Ws<)kc8e=Z6fnoeTPp+O{a#QZ*fI;X%)11X-&R_U6ATdq2N4b>IEBlCDqT-b9Dn9c}tf4Dn)F-uc>3'
        'CuuN;3hvQkODy~xPa@Q!>mmfAQzJ6k&P?A|ka}iVCbS?%T<+*&Uq4nN(8MLnvOP1$yk|^!;@6%K7#0|GN$1U$y_&s2y-xE*Y3$g3#Z_}?sersdk8`~Vb!{;s'
        '`~`(|$S&ToG&SR$T*0^!$d2=;N{k4AwPPtmZ$F0KPl4XWVDKQi;;e=0v2#x!NS(T7U9AMN$`NE0q7MjcQ45rQ020{Z1xVH^c!|*qf%&_LzEjZ#ng_oeKPH;Z'
        '8=5PwP5{)Lu6g=75<snA1_SU}?-&HVgOKIekbNqc(FT|J>s2*uaE2F@#~pS1uI5Bg9(UXTs_QryfLy71%^<}I;5Cfs+udJp5ewYJz(Oq`^N17d83(y#L4|<X'
        'Dd6@8;VFE84aJxv(Ki>IwM=775k!<=oRu34@~#7JgCIWPDq{xN-{A*%Sw{SI!2Xf(3r6{YYIS@7qRIkEtJWcR`kRay9uU5m!TvUb{T5(<@}w+-y#_#?1zc}4'
        '*f5m54YFsoh^sGS&OrfpxizEBw3VTx-nxB^b(CLwwq10E-01aD$kOp8Avf4IS1nf`IS=1<kl>ikV`HP_{iCh#$x*E{Gjk{5r_MJw>;HZmmzjyl-CSFTrDwox'
        'Y~bEMI{U8an-m2G#rIqlmY0WW{F$X*)2AO`>07u1TP7wZI-Qm2a&EgK`Xn>ce*yOta_I'
    ),
    'solutions/I002/06_medium_03.json': (
        'c-qySOOGSTb%pl=^dAPb&aR1j<L$LJUKkd<@nU*FB$-*=lvqU$AFZAl%)<7@f*&xTtsvOe!W+Ye*MjXoBWd(A9LZ;rJf}jkw6Gg`RDb6(GR}>g!N^;z>aV~1'
        'olib_*lgSFZu9U*pFI5OYCC^!7Z1&zFQ-4~XWRLQe)6GR?D`U5{i7sfq75M>o2?!KH_Jr{DlZ*kL?2zqUZYEzQ*ize^PyeO+v%bouJiRk3fr!CvmZ{@%iVU2'
        'i(ty%K0E#GlTS=@`Pz=Ymaz~<U*~a<oWB12@WnSr@u6EUU;5wi@_sz>=<7K8TF2967oY7m+vRh=p0u0I{N2lQ|FXTG#MhUB9%NXc{gfX@<3A|IcEJ1mUSWr$'
        'J;nhK5^;3GIO9RYT=)rpbCaW&-Sgx_|9(CzWi#1r`fez%K|4e|O#97tGF|RoI$oR4^VQ^CyD9<Z(VR+gG4I;#eEBk}#Z_5{{RPUD`tu?!pI3{1+fSaB>&a}{'
        '_1)yT{O{r>Y}<dF^k3}eW#Im0)=yUJ<%j)PPwirJj_N<I%I&o0msK9$7UJ|$IuDEaOW&>sY`k8|?%|7F+pWv&XGI!?zw2N6bvw-LQm*C39L6=brT4y{{qX<5'
        'Ji6s`JAaw%r!(l9qPt}NWwTuuc{|yDx#~;uceghPpYmbg>k)rjCpUB4E*Hg4S=8ZW{Tp+7*+ZFG|E}D=G~l`YIQcMNE>49O9<6o38lPiw$vNM@IqzQ&PwjkB'
        'iff;WgV#|4_v&uFH~QJ<C%Ajr>{hGg`cP39{@ichF9-Cn?uYs<yIUFfoX*Xped#8L3~e4pH`BV`7F1%VyG{B3O$pp}^KI=G8ElrR&AZ)x(Fd1VVlq*zk5<Me'
        '*UKMG`t^FbzBY2c9?%Y3^wVPg?)`rC&%5$?XFP5ZS0y*>9_3EmT<_%9d-?Tle!ZVx@95Wi`e;`#`}+8jL+!u&a`NZz%VnLnkIBUlj5EQy^B&jyz83P;RNU3y'
        '@^3LQN%_$jn`2b*A!xRLxVg!7e$#b+&2KY1r;i~>w#loeBr)E+JA8h*1G|3Jm;Why#QCTK-Uv=7hS7OuUuh*YK9;S(X)L80j2NS(T>a>t==#}wQ*Ph!q2;6b'
        '%rvHv&qr@57pxfD0l&HD4u^Y;1I7{KgmETQ5rg9eIu-0x4o>f}!`NdSFpd}}j5EgArx2go5Nt7a7<-HZ#u4KLS5C1}JsJh^*r{y@Ryd5sRxP$_u~mz$T4L2='
        'tM+JB?zzBm9JcCkO*_2S4m)+&sl!ekE?$R?I#RrjEU9k@R*Wsi4&#7v#5iG`$-E8W&`@XyR*dm(9I(-V*EwLL0UHemqjEoSL*{~=#)e?U*kbH3_813@6ULd$'
        '+Yk;7rG{X<86~o$2|G>LX~IquUg?CLCbp!BSj`Q=iZOPYvD1v5=7Uo(O2pxb%-oP+4pwi=UC6OX3|UuUCnq6CCn0AiIUb(Cj3S9o?82D|@ZCo6SyAv=QBG&Y'
        'd+adw7zd0a#tGw$F}juId{UGfF4(7FpMre~_9@t>V4s403ic_)Cq5|(J}C-5DGEL*3O*?cJ}C-5Daz@jc#kugw;>!FvJJtCvBTJ7959X;CyX<hw;>!Fat*<X'
        'vBlV9959X;CyX<hw;>!F@(sa?vBlV7959X;CyX<hw;>!F3Jt-EvBlV7>@kiQCyX<hw;>!FiVeYvvBlV7>@f})CyX<hw;>!FN)5q^vBlV7>@f})M~pL>w;>!F'
        '$_>GavBlV7>@f})M~oAhw;>!F5^_!wa!?X-QWA1h5^`1&a##{_S`u<x5^`P=)It;7LloRYluHj$?y$qr9^-&<#5iGme*zZLLKM<M6x>1-+(H!GLKNIW6x>1-'
        '+(H!GLKNIW6w*Qz(n1v6LX=Aj@y$JVINW0#Fpd}}a?MO;Zb&?~Y8!$TV~4TFIKa7BY}Mj5wWN40vkIGtf}4nfn}~v&h=QAlf}4nfn}~v&h=QAlLYjy|nuvm%'
        'h=QAlf}4nfn}~v&h=QAlf}4nfn}|Z1h(el(f}4nfn}|Z1h=QAlf}4nfn}~v&h;nHnf@_l64a90}2v&?O#tvhTalklXoXNZm;m}ZO2v(S`MAkH6rwKbv*lEH`'
        'ov_oymNXHoxgl6F#!fSKnz7SNcI1q$X1vy!S<P(c6>@TdZA4*hL?LZNA#Fq%wGq)kk-Q+W7i4M<*%o|W6ntKUeMG^1M8SPT!F@!*eMG^1M8SPTA$>#{^$~Bm'
        'V4s403ic`3r(mCgeG2v|*ryPmLVRjNu*KM6>@f})M~oB3natY|4h`9cV8z&B>@f})M~oB3natY|4h^}6V8z&C>@f})M~oB3natY|4h{K+V8z&C>@W@(M~oB3'
        'natY|4h@BdV8z&C>@fBiM~oB3natY|4h_YIV8z&C>@fBi2aFTOnatY|4h^M-V8z&C>@fBi2aF@enatY|4h`joV8z&C>@fBi2aF@eiOky&j?W3?oFwF+B;=$d'
        '<ftU%tR&>HB;>Rt<hUf{yafA*dg&v+x#vo_CEOA2Z#$2A=_P{jNO&SV6IX_CY*&a~A$En>JsuGO4}?dQ9wBxGocnduRYU?dtPSH9O-PAfC4QCoRkFTH3@b6L'
        '%&;=UwqaZecZ7Sw1L2YIM0jTNH%!3Jz}ZnRJw_023HO8t!Xx2{@Qf<XF~5%aJ)R-u4l4<_gge3m;gRq}cxKZ#Ou&Xi!?+S|33r5h!Xx2{aJWeaW;igzv0+@%'
        '%17ci62Fo7jb!B`@f*nsM`k!O!>M6h3Acnh!aZ7<L<}dg@QD~s;Iq{_>O<bWAUBLF;g)cRuA9jMXW};#znLt2CdZCUj~(pzCG7kq>;NY01a>-dA|Ws#G9kg^'
        '3OR<6Qzz_3D(*%q?nWx^Mk?+`D(*%q?nWx^Mk?+`D(OZl=|(E<Mk?+`D(*%q?nWx^Mk?+`D(*%q?nWx<Mk?t>D(*%q?nWx^Mk?+`D(*%q?nWx^Mk?+`D(OZl'
        '=|(E<Mk?+`D(*%q?nWx^Mk?+`D(*%q?nWx<Mk?t>D(*%q?nWx^Mk?+`D(*%q?nWx^Mk?+`D(OZl=|(E<Mk?+`D(*%q?nWx^Mk?+`D(*%q?nWx<Mk?t>D(*%q'
        '?nWx^Mk?+`D(*%q?nWx^Mk?+`D(OZl=|(E<Mk?+`D(*%q?nWx^Mk?+`D(*%q?nWx<Mk?t>D(*%q?nWx^Mk?+`D(*%q?nWx^Mk?+`D(OZl=|(E<Mk?+`D(*%q'
        '?nWx^Mk?+`D(*%q?nWx<Mk?t>D(OZl=|(E)Mk?t>D(OZl=|(E)Mk?t>D(OZl=|+CF|Nb?Cir{URY7ZTX^auv@@`xf6f*HO1?pf!nedqQ5^@1$jAO7~xA?Ohd'
        '2u1`Gf*HZPa{WqAt0Xs25xjd;*;9u?J%RzgKBCZsV1}>1e+vIf(Ml;=DMc%#Xr&abl%kbVv{H&zN<R~53N?T?`_IqbjIcqs*#_NaoAYf}V6>+{nnY5%3UcU`'
        '9>JsYn3D5qg7{=za{ekNq8BCvPj{h6OvllDa^c$QF#%pe79X-xu}S47=upuT{A04CKcgT)nG}>sL7BX-nGL$TH|Xx(pu2m6?(Pk`yEo|W-oU&2K<_=RU?HtW'
        'l_VjAJo*!_!}Jn%qa4%X!f1JJV;sD+hxC}I6fZS#U16(HiB)Eu;1%+@R-&8=C3$y~mt(rZ@at^6%`TVvGydiRFx3K6jY@3=Yi$LKZ3U}s1<P#(>um)KZUrlD'
        '1xs#)Yi<RLPEpP2rR2nxgc@g(EBC)~ausvTiZw~o@atJL#gKx#iaAxDH|mDUOD;O&u4CMJt$o=6HKy#N@p=_=%AfPunX)^ktk#%(6%)?mWPc?b6DryH;wKp|'
        '<-ftktDs|keazXplx-=gP%K@=T&gnUQq{+*yuR4ED5DoS6{Ti-9RyZF&`N-cL~ocI^oF@XZ<rhOhPgp+m>cwlxj}E38%33<un-m3A>90QwE2}(mZ~^ZqDfcf'
        'G1~jeThpZ$-MBtR+u+RwF69>#mfv_E%$NF8@7+yQfEPICP~E8f<aTbyoCY10pG12dbg4gY%1)kbiqZO;e4XBlZAr#(%bAdJkeeX10s>b6RUq6G74C@&_e6zz'
        'qQX5<;hv~)PgJ-kD&7+n?umW7p1~jeIt$7K%LK=SeF|JCduU8$dv&GwqFlDeb6j8pL?$FAWa`&Yg``4QDuks%SSs$T;Vc9u?7cgA)a<NrWs^1K{z~C4F0lbJ'
        '6Id#ExoAU$eJZk+w~Uy?`|@t-B-}+g_HxgJz=X(z#Dq*u8LAM!wxNPD!7;%zAuu5_Au%CSABHN#qHCz2Ot4JwObASfOh`=Fdyn?9yqSrXCr&B1Prf&0s9oas'
        '*xDcN%{2U?Nv~=pX}Akh_Ik?%$ArLy$b`g%OkEkOkW7Sz3d#h_1jhu=gvf-%giL)Hst}8@p~BvKaF6PP59QIVJV0ueyD-aM@0j435SWmdkf|#}6=FCwR8S^Z'
        'CO9T|CIlu#CS>Yk@7<LHXt|+7IcS$NZNB_Q-Af!XoEs`A6D$+lv5G=DkNaS(&C%y@7v|aP0}~<>5_M&$!VXXLgemlhDfEmf^pFX@{cuqNRU%c=@yr^_19;Rp'
        '^nNsozYomZICL)T&@JrHE$q-O?9h!qxpEc)6Cx856EZbus6xC8^DfN0Fz>>=3-d0_yD;y<ybJX%)VnrRuuO1F@Jt9yh)hUK$kd0S3bAM#Dku{i6Fd_F6Cx85'
        '6EgK-s6s5dh6>6A%LLDaz=X(z#Dq+J7^)D9zM+CL!7{-yAuu5_Au%CSABHN#VrZzKOt4IFOz=#IOh`<~)Q6!8u^1aFC=)Cb91}bf0uvGwGWB7oLM*0+3d#h_'
        '1jhu=gusNzgiL)Hst}90p@K5OGQlyyGa)b`G9ghPhAQlALr;7{k9<PUd_oU>LQj1{k9|VVeL@d@LQj71)I0nG4d5FeCw};bxp$8-4}IYfjf%6kQTsI6Adlj5'
        '8oqasOpf6;%93jwzx&}I&FCR2x!bUP_HsG&UmDfn@}1mMR3I1G=TXZugUeQ9ut7Bhn{UJRNmY%H$>uP8doMa`<j!zr>7seWi5HUi`|o(1xDsv&cZ7Sw1L2YI'
        'M0jStsNq}3+xN>4;4>^otQcF29mXExfN{h)VVsE_gScRuf^7=6DcGi9n}Tf$wkg=AV4Gl>xAT|oGw@R|N3Mih!X4qB@IZJZJQ1D=zyDO$UI6QQz>2ZO*kSB3'
        '4j4y_6UG_iyLJ81s{Qix{-KZg1|L5`7;f<4{o-zr<7Yk74R(jIZ=?MI+Z%jzuQxd2u@j!)?dLvEb_^cnZtvRj`_27`Nwi{YF?JYxj046I<AiZ0c9_jOpB*Wd'
        'Zd5I1l-+JrE?}Iydg(?51LBV#J@vOdkoaSE+$~Qe{;p~|RyG~0n~oGtM=GZyrPGnx=}7T(q<T71J{_r_jucQwDyU;6)R7wcuvoU;xrRoIa}wmRxA<Fr{M@qM'
        'a(g%!KE_+Yk%2tnhtGbw%POCQNM4YLwSAKEWn()#JCu>XABkk?zK%|u#Vg^Ka7VZ&JP;lUPlRXYiyFRlym;Pzb*dJ<!?$lxM|}Ik2uJMjARgmzSl(M4adg7?'
        'u+;!R2F1(WNBNIfF}4^xj6KEy<A`y>IAeVGBN*HF@aIa7STVL3JB&TX0po~q!Z>3L9v0xwnjEoWY%z8idyE6d5#xk$CU$OZ9{wrM{l66rKL>ZKYelye-Bon('
        '(ckF3u<%eBE>`qZ(Q_?b)qK95P^lzTDhZWJLhp<0Ru2{ZltE{52tKNa7pvj?@AcljAXNs;6}^&Dsijn#ntn=YmK=r;LV2HKu%3mx%5c7-hl(C6daCHTmJU-3'
        'cs*gZsp(qLT}Ag5Jyi5q(NjgwHUFj-@Op+^Q`5Dg+luZhdZ_5JqNj?UM?ci&osA(GbuN3F4^vCn>lwRz+jQ8MjA-y;)CPO`L8sdnXk|cK(OpFk6+Kq;RMB%S'
        'A*L4adP+l6)3u`8itZ}9ujsL&r;46y{!K05^$f+Prk^qxY;?hAA43lOcoQobjg^eXN=9R)W@9Czv69hP%V?}+G&MC{E4r=duA=*j9x8gQ=(*<KoDakjjW-g#'
        '@z%viU+{Xya#Pc_qT7mo%4l#Bk~cB$zmchq#rw*5p`yo%o@)6pwSdYIzV^^0wWlVjJvK@0xe0v7`z|2V0%9%Tlu1_(%jN8xC3vG+s*%1TS2Ooo>ZI~KDwXF^'
        'sXUKL<#`l+eDqci6+Kq;RMB%SKc*J&dIqJEL8)X=DjAeY2Bnfgsbo+p8I(!}rItadWl)=%ZY#R0=)R(diXJO^s_41q-_!zL&ya0ux>j^o(S1b^6+Kq;RMB(I'
        'zo`Yho*~!Nbgk&NqWg*-DtfHwsiNnae^U#1Jwv{!=~~fkMRyfFRP<QUQ$^1;|E3o3dWJ$%)3u`8itZ}9ujsL&r;46y{!K05^$f+PrfWsF72Q>IU(rKFPZd4a'
        '{F_?9>lsQ-P1lNUE4r)bzM_YU9xHmT`8TzI*E5uxnywYyR&-a<eMJuyJy!Ho^KWVal@oRCp+#y>EmC`Ik=k>M)E-=<_T(b9M;EC*yGZTfW&HRz1bnj(dzdX>'
        'HrsVOf7woE%jeai-_DmWllAVUM1Fl7X#TR=Z6}-et@=>#Lp%Jkp|00fW;Rb-<2skL_c@u~gydX5O)5_&Os6w(CUvd&R?6S{JabR&Q+POko3#Hp8rJ#gQyDos'
        'XQj0%yVyn3Po1~XS=USNr4O-lb~bzJ+o!29(e^&frq1{-g?Juzvs`@W*Q1f`Q)oNW`)QOiSm<n=J*B69Xk+)Tn?^hBrtNInX+NFW(DlZO%}=6Tm?h~tdmee+'
        'f0*|_8jU=QYP+Xd8k$8`ywCmco8h|by}GAa_Eu(5S|@!!jhbdsLQR%dlP_PyUe6=XmR)}t_n7&@fBheS`I~?F`7eL*^Kbw0FW$cW&42&HZ~p0Tzy14v|J6VL'
        ')!Vnf`p=*I>c@Zg?T`QZ*FXK&w{O31jFSTY?PtIIufI9G?Co3QC&z58`&Bz%_ub>_%RgjFe*Y<sD)2+Qn0M_^fyY^vdg-HoGJTqvr+yk#?Ngriov4c%LR%`J'
        '>r08nX&c*8eXX1MzE3tvjG8q*947hADa&owuC`aD(Y8`tr)*}yX_s6Mec#)xX87f6QwgQwo~$>e%2Vo`R~vF$im+s6rqfpPc>&wq$N6I3uD_hz+%8|AuU_t|'
        ';bxr7-uJT~Ud`h7_Idd<YZ-qrf1Z~K^d+<1X8!{WX7tH~b>Hsk`2%AwrJ|Rs^2+&F``k~K>q-04F23B(XOsS8KidtoykfiF_2<oHw^&Su`**f1)z!Z1Cx?4u'
        'a5FB5Pp>wZL+IlVHf6j^<zE7Z#7tK0X47{!*XtMUs?d=u(Z`r#Hf4(`e}cXIT*kZIdO4j>p35z@IE*>Oe|9R^^UYO4_c6nq|Kxjr_WjBCzjrC?VISGH+udd|'
        '+?u0&owk^LR*F~_b@)vmWA#$U<9m58A#+FRxc~N(r?LRUMZ3vqdiTLY>iaKt^Kz;FW!6tt>yq4I+^2T2xryyRuKL+_uU<`NKhyQRoi6%)LY-=Jqc7$!eY@U&'
        'B+H*agm6~B*tOld_?+FO=dcR>OIht<_U2aFEQjlvG5zKy7yDb}|I>`S<#VawOSx%^?sk38g}(iA)gMY{^S`ioxD>j^@8<s%H{0c+q@onoFi`)-Tn|)E1l#^y'
        '*}*Dd&+W&_hxu}Gx)s8swJuoWb4;!r6ny_iu2cQ+)Xo>B@DDq|>E;44yY)UjpM8EU?Ory!)oQsuRQs*^+;8762cf)?4|m&cJ6!6#ESs|Jb(2GOHxHLrj&t*{'
        'oc^HPO!E(eW$Pa$4ablWQnJ}zZxJtL$9liqUUtN9fAN!F|Lmuq{;@Io>9N4eeLH_{7ZYP-zbihz`|5n*Zw_C4K0YmtYUsILt>!Q9CS^~ZKh4j3%KmKk-S3qD'
        '{11^2Ch7'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-n<`XIRtA6K;?kDN+(pK{^3J1;j{`-XhHcC{^i*C?z!MO{$?cl_EtC9zj|tDjlSW1qev50VzR3$Iu~nfBv86KKI-Gu*vM~yR+}i&P=lWarE@zvolU7sP3MR'
        'U2R>guUtW2cJgw=!k*{!l?iuxV2I4S{7fqSaYf&|if$go+Hiij{_4bqZ|gr(Z?#cZM=6#b^(Z&^Ew!g=1HaErv8PF~-<>=n5)b$4L#ao;)IYO3{LOpaZq$QU'
        'MCyhwkxG(l-mBkOAqH=Ct{tx*k*OhDd9&5C;~Oi7&)lr2n*`#~E`Q$f%I=k8(zx}IzD4uMeiV77;&@H+Gs1lvmPn2$WwmG?-A^F1-Vb#TuB60}<Br3M(6WV<'
        'J?M0%m!j2594EABG@m-<Cc-F6v^19ju<*j){)pE_jwplE7vMEy8Lsd;tLcCZhVru~1}InIh2(j9gJChm>#||3r*&3zVQ(e-U+5T&7IPsZ2;chzjB>+VXFs_L'
        'mhYxr6)wbj!3(jcz!;}DnDjwR*GZ(jt}EqY*Pq-9DBxyB|E}`vU9qT^gfGtdYCgS9>kBV*Wd(ysZ!jK$cpWjpPIGCzctefOKR){P(g_PXU*1zROA1V2@X#nQ'
        'q5uthAvMcR^`~`-7%-fa42A=x;l|Z1l!dY#ji+@}(J<<C6EDN1K)Mr8*p?GuFB(}-7;WE%$9B(ICeR<h3)YG-@TYU(#~z5o3s>yvdrh}J;DyWV^ai7jLTcJA'
        '@<0$pzQ!-#O`zNV-qVLLvJ5BBm3aw%R(<`SV2kzGZykg2bAWCw^7W@J0X0W;krM+xCidaYADpG>KbpR-uUWlE-<$4p?!<(TJllZJKVaDvE*pBAj-jZYjYfgF'
        'h>P7~hbP}wB(OPyw)o6oO~RnS4J9dOPWE^?CP@b^X?ncF7i@Aj^<ja!pNv$c`klia)3)`?Si5T3XZv?#*8*I>|D>!AzbmpNS(e|rU=`*rTys=!_o^r`$G20~'
        '_&{MT)wSr@drD&5h<Ule`4a=L_&`oR`s<C6L0wXnU6{9d8yDNezNc^v<&2Iy*;%Ni6dwVvZenA=2A^S@sACq6^nS(MYE3>lbX`!fI~lQ34<PpiT1v;Y!tYlD'
        'C^iO+D0ua1{zgmbfeT`_x25jF!vb!$AcYzs!H_2m!ZqGRU^*mudPq5CdZ-b6+e@p|P%@ZXc~6>g94#|xhTmt^4%dH1FWm0t%FTdPW?`EM5C-EkpvITLiVY^5'
        'oMDkO<G8gl5e>-k0&;Y~{&GU(ZVUx*S;K_iCjt&3TC)-NRjbr%+GvNaJ1Qm#wv_T~hu>EX152`CLv}>ut^-6uAFPlb1-X;uxg!;CmS3(L&jf~Z6Ttx3T!;fJ'
        'z&}6<${L+!v(xT?urdHEUVi!BggL-k0jw3kS^;b$#P>YF8ws{lo5c6+BDfzvj95=V)0V_t^<~x!cPrpdgcF0MPB1hbJ#-P?J$~hpJk9N{g=+Dgj@Ll#^}Orb'
        'ogS*l5~~emyw7Dwk`O1o8`FwenK&Ia)f#Y{QhVw^evouoeDU4lpR=-0iU^iweYg6SB$gN76;jUnJh|)o!h(>BUE=*fHvideUGZ!id_Ck?X^2q^FAjbA<gVLW'
        'OK80mTEEqp>7#t3?tOKCnWL^;Xh-xIMf~>ye&kMlNmb8B?nfN1t5>x(mOn5F*Z7R<xUcvmPmf8YOpld<?_hxz>t&S`#89vdef6r1r7PZBJDloSt%N`-y2!Cv'
        ')boQ)`d~;3w_hIT#JR7bxrH>9zB_T2q175LJTbk-7Nmv|Xld-!(r_tN(Q(-r*2C27UJ%|T2eS&dXArB<sP?tND|fHhSUs<ER%DwvWD(xI-!`S=zI7lV=rbtF'
        'W^s5~xMo)>d0KK;ikm;EH*Zj2VuptN?|@||bg>{C@)F>A2ofY<G_r3Rg4~k_Ip-w{a?S$eoQN66f2(>REeL8FK>}YB=!bLZ7*zPK0vD@*i_QXq?}EC&;4(Hp'
        'az#6fBP0VRjT7M<)?x6_+F`BmKu{h#RxxmXgt3mnn(RroLzgTxH-CgsvHI>e190J1!_h*5J$YPVxND9+E|^_;(^-KQ{W`7~xGLG{G~3~aV!&pK<PwjoT3B%6'
        '^cds8aSWE-(zf$JB_pOtT9JWybPTJ(B5e1SN;M+mtZ5lkP(v>9^cy3CFZQL~Muy%8440Rsar-czQmnNdF0Z`%58l?XfYGY$Ckvxh(8IwiN;D(m-+1ezJ8~u}'
        'oJS^p^Va+L`g(SjO-@1zUtdw*<*~`hZ~s5_V9r#9^OP=Wh_@szaaak2Fc>(7R{`<N1;YvqG*ru|meNiQ4Kr3}1XlTT-J+kw2~a(<pdxsL+aFUvci;n+*+d6Q'
        '8QK;o1FpdpTm!be?DBu*z&qY;&`F4Npr%FHemOBlMb>1us)3?qXTTnne4(ojDfwSL*E)-W;|N-yQFsACADo+~0d5g0Sb$YF1+}m5j99$_`j4*!EzrmT5`4nD'
        'PricoKmbrYRIls|9xKlWLAm|l`diN5EsMcv_yn*7I5e^WLPg2b=?3R$8A6y}pi`zf49^vBps(36x8k2leXe`t6AWiN{8!#ys0E)T#lm)2=O+X}W9Opa%|Cm1'
        'fQw#$838(>K!)D;S_`z}B=CL$ENy|TBmg#fP)JUKj!^>Q(_{jeTMr5Rax%4P9H3Ny_yxOyhU^WzGzGTsfO<8cj%5ejTtNK1OBMzaEjzKdjq4KUv&SmPBR%hV'
        '>k}#2m!9w*$Qv&zoPFZdS!S<Uuy4^BdwXTXdwCJUC*EEip*ZSRXYtm%pKElyQJp1Gk8{D?6re+L=%CpCpu!3NVrA-mX4G?UO*(yAL0v`ahKXZp4jqlFLpqu)'
        'lX@DH`2|8R?NuO=o3jF_Ic*f%iHn%XBV~lVv|S)daBeM1hoK#TRE6ztM<e&;7OkBumJ@Irs-x-}Bg7b7dGjfxEtLt=?o7Rji9D`CAor7G?nNHYG7DMo^}6X%'
        'M{&3?4;EA_RTmRUy^Eu#$|I1+UMSQdNdvR1@7zF7{mm@&KxEf6y|+6dvNw+oxe<~QgX_(U!u49yBHuKNpfo}yFpCayjU^SR<#f6Da%&sv<&c?7SK-Jb1swgs'
        '3mnehFp9pK-(J8I{y+cp1cn}+3*U&&45v9dxF6+$d8x*N5=q9i|8obo9)|Q1KphfdaO<iZs6)md{ag|n)IZV4%c6^_dejM=xa<`>K43c&*arS=536CA;$@IP'
        '(7-h8r$gS&1Me>P=IK$#a5z&cAVC#FB9Bc4Ti4R;X&K%SMNoEDBN~`RIp+_(ilUMJ5%e!kZr>QKPQaDB(IIV#Y)BGyFDlY+<3J5FvIC;Hb_$7>oZyl;G+{K`'
        '{pQ*nmOwO;u(g>N-8nkx6XHp9v-vG&Y{+SLpsvrvv>oC}a<kcxGdAZOIaD_e66GpZH9kXU5?XmFv3@`8AY>MMJl905iBqjzlUtqAUp+{u-~OvUg4Fl_s(=1f'
        'Z~avt{%InP<UGL!M|fAP$!)8H+J$oX6sT74i$Re}LCD#dgH-PX*_$LJSd#Y$fjxQ(VS4~p6<|XcL2ZJ55O5pdEp%`PtDImG0E&R{=x_Os>~Q-hPxlK#RSoPm'
        'g6avl1+e#kSqB~5xP(8z;sLh&b6sIr{{Qpq>-I((bmZd#(3IBdq|dS)e!9_?eBrj=tmcG+7*`}w#u;Mbn-l?W?i<n(j%No&+duSwixyO+3Nxrah)Z6dz^?@-'
        '8_P*cS3YodCcuE7hoNCL(0^pWFU>HhN^9ufNCWua1ITzhQz{P`P^JJj`+8u5G1wprHn^f%3L+%HpCBnPwm?6__6bb934>^it7}Z?fetfN3N=^I8V*2f*olJY'
        'v0%aGRq)4WGGDz$la6dhT-yeJwN^p!RzZJ^SO6U>3F@pMI?7C-E3|U+PbippIT6>sU~jJ+Oq%t)4{qijm;botYp-0eeS}>m4KxuG{>d5Jsjql*_aH>h<Ou{$'
        'y#1n<TT#J$VO3jqXNx4Jx=tZk5js>E>j>oExy?s~Bo#dAJOBIyi88U1pLNiXJN3{_HMW*O?&$Vju_DN*>H&GL)SEwHg1X1WQv=r*+|3SD<_OxfB3KU<tWqr8'
        '6Tvil3rxFfq3Kwo)r8XM8s+eMHciuRSE!Mjs-)jP#4x|pZh6C!O)6`YUoVG~hE}Ae53zl-R{TLn4Z~Y`#O-|d116qhm=9jRX=;sfKG)!Br6BG`Wx$!?+Tkrz'
        'kNL*j=Gfv@%AwY<{RDY0xU3Uw8@EXE#;XQ3PLlU5E1nU_Hzo*5Y8iF3`@^xSAx!}ap?bhux6tFl0hRB*t6LWaRDLP$I3HC=QcJR>w){i4J+_okNuDeDL87Wj'
        'PAfu9X-TZ2{q_mULfzKXotW{2t#+k*pOQ8cj+8EaN?PGQ$QC8$TD@HpWqJIxIxGWk$cg`5^=>|kBk6a|)Y*kZ*2mUITXXmiH&ect?*!z2ky)iEB{)x!6Y$nx'
        '+T;Lz%<lxKyf&F2`%ert4R6(ydf_FT_zpLd&N;rZ!H(ocQ*W_Izk+=h>Kf*FxxbXRrPLZORI)(N@c=g2w|O)uw(^D7Jy-e^%x}Pj*4<HpAej#r$>E(QP`B2y'
        '+~K)eVlc)6g7eAdqqG^;DYPPjke-@mJ5R}q5XvQtyb|B2+0WsX*_ePKlBQwnnIsw*e?Sw>wD})e7~x-0SkS6J&1X7mCYaxl-HFfI)~_F<5B@dmwp6XFPrA|5'
        'r0uceA(QVmCN|%uy-)UPTi<KnNg#f!Od(Uyv&%0?louO&o`I(W_)X<#?8T|lH2v0+x0}}+JUTf78&0k$m~ZSqYRL7Qy!N0sKd3>){-FeSKHqNsp97pVovLbp'
        'vi7fh%0W$5%(Wl06b=G%i_+{$*w`$Dsg^zD`|{qCP&u4DhF9HZujY1pH%nF|PPz4O1Z*QN^CaTaI}We%m@2D|yE1X>Z#Dh;Pit0XC&1$nq)AH+*@{5=bq+-S'
        'ECI~l`wcbbvUb>mIeQY3yr-k&fhVzVJhet6SQ!_h3H{~ASNs@Z8MuusM>lqlIb~zd&onk7UreR?@D-`-eteY{Fll>t{LU8}uJz=)eFv5@`ev4CcNkwA6Ks{|'
        'GS!Kx=Rp5MShH8{u&KR!E{W$mZIBe5eS=D1`aIcqizgx`vvuw3cIx5pVCUtMqoDpS5j&+0Z$~}m)+`uK+YGjDXm%2o^jIDi#AyQiTwv=8^J5{yK9g+E!-51%'
        'Xw*dQSfsnP?Gm*pbM3=r&D2#Q)to3I#ost@o!N12jdS+qlX$O(zFkscP1boB>#EU$W~)#~6;<7Z{Qg6-pls;Kaz<O`5@*(%pg)<R4u0``ISZ1p{;3c1PVvQ$'
        '!Zo`Rv!~EXoKgzWboQ%>3_aP2GrAe0XoB$WVflC0U9$a#U*pI55WauwG}moP`T*3~C!YSxJ&E>+iYyzP)KyRaPNfJ#GKG1ba`ECXO83va6|b^Imd|%9eLB~l'
        'm-M5R&WkBV6XJ|{+w5)g?ft}EK2?H`j|fwjTjK2(xgSrVgT9zOVbTv@0Y{euJi|-gwlteTAgCxri?%qDpNY1Zp7JQ35?0UtlClaGr~A-{lV5y0*M)a~bLPSc'
        'VB`7{XKo}X@7B%M3Rb+EuUGe8z-*T#fws%!Y|{0Tv%g~VV>*I!I}7CcgMzaZD_(XF!$bL6>V?*mF;AFSb(a%oghXz4f|(DP83AFr4;^H&JUaHPcBDAU@3K$Y'
        'DGw1H>>4<Q7ceM?4qxs^2emIR1C=FExoZJc_UQhM?zQ5mn!$d+mN&IiaUnBuh2La(1dlw8XO)x5)5fjRD{(mbG7&oDdE2}^D(!cT<bkss@(R%;l%sPT2?d<('
        '9G%n1R!#lQ+a`*E?9Q!%Q<T6d$)g}H=DckMdI`Ym!qI(yk(OD_hN+*v*(<g(zx;87eBp{^A{@V%(!>GTxY)#*+QLb62;sk+EsBSI#$Zf9$k_XS-mrqVmG*vm'
        'MGDdH-hNrknCo(JWo9Woo5izKBxV?CV(L^>Wl-cSGw6R|a4>7>=JTc4o8Fi8yl=fz;Qp`f(%qb-JC^ATj&FC5-Cg3VdI~JBle_%*>_2s0IR0Gh+wEXqdl4^h'
        'WQP4-%yQ=CtIayisQGsdn+CQ(t^8NbdgfE+=Duc>>$`>%hPJOR;?<4J9xfFl2A3i}r<G?3<D42yKvJ}hLBR$WBU}Q-*%-<UkVI@QJ|JOA6Op=CoCR~?&Zz=*'
        '>y?Wj6~-Yz0RV_Ag48JjLJ*W%e=}qdT#dW4Aa?MTFmAtINg<kmBtppq!IdC*F%awkT%!xXaS)syz-6)^I0~eqAjoKWHVBRaa6!oWHaIj=8O&_)L#+C(pU(a='
        '@lAt!IOLCkQeg=61s<sIwvoQ}0E;6~N;^VMWkTs<0`hvs4CHlzZunvi83Sd{BtVcL#J9v5uQ?;=;-Lewp^Go3fR7=K2`5=y1h20H#B&u`{R&kKWH5OU9h5i#'
        '!Lz{30D>Dpa2Z`hsgE%PhYG9^g1>+OgJ@|6ulPQ7ZMCWhJ+)$EX}E)g%s+$e>d!|dFDN`>c;uVRu=phT)CI*0a3fyft7vVyn44Xr>K9)R2C!u=GIpkBE?&|$'
        'e$ZU_=weE2nU9h2cASF5dCxxMq@u16!@)bKbCySiOUoQG_w^p+7Yi6i9Q|8TEiSEk|EucpZ(m}umyOj;=`L@s(A{Tu^FG~K+uE0^vD6;vM&|ZaDy!ZM4gR?i'
        '6#O(WSfnx0Jxd6eq0IeVZb9Xoh)O&@<kpR57Q=4A+?e8{nZwHTAXS2S?yR|W6R-N)HSmQdEK3mi8(eZ+14|oA%QQ<C5CnlTZ<V)=O>di`Ngjc>UXc+)JQ{C*'
        '*7?0hJGwSul9`2MjFVTS;{&o?IMHWHxwIk&wcBtpi&eJmN`D5gppvl6LJ!{rw&8Ra`>voorsmbo_lyhRgq6N`=Y{O{=Y@(9jrb=QxKWi`g|b8hGDo{=FB&(e'
        '6x%I_fs+iKn*>pENq4rGkrn<=vfOYw-T6O*G%=6(5*9dKprmN_=a+Hd=|BW;pHO}9q-q3Ds%k;hA2)5F48!#{%b_%=DhYaTsD}2(fA)8pjd!vG&{17%UHM;v'
        '>~Esk&zW{<h@7_n>e6xTsx~_8=B0;1cVp!f`rio9hiB6kAi(p74rRwOhrx7(S>SN;$<eqB+TV~6283E9Sl7?L(-o%ey_X((u-ZI*(7*2<d^S`%-R*0zM;Dpg'
        'lV200S+;g#hduDmOQ1^`Z%B^9SyLr;@;Ol+g2OvFZHK++i5PPZHXP3eu@b4fp{;`J{V~;){6)oLZ#(2+PKXM60Y+W=(apn-q+B?aavq`C4*!L#Q9F@>_^S2b'
        ')Es!qrQ+VIF(Osc7hIO(YNZ_utan2{q=xQI;?F(Y>eCIeUG4l9w-Jq05B!s2&8b3I$WJ(I#T6>oeU<DAo+s91xNssrX|wJ{)%I_@<Spb!fz=vig|CuKc}`y5'
        '@(6p^GFf_*$Eh>{y7Aa(!=x&1En#d<G_uOop$*qw>cokjbdiqN$?lFuZgragRi;dQhWpUGTEaEw2!Yh~MF#5OY+lm=Z_hQq8Rghk$=(K)P)p4j!_$D8a~3}C'
        'eRM_f;?cUxb5j1r!xQqMo=NZ4PqBxaGkaMM^sK#KFJx?1(^g8Bi>IH=zjWBDq-i=#*Z14<^eUQTeR)hAHy|Ia-Xo8XMkcZ6+qP%Njb5?q=>W7ytz24Nwd>JH'
        'ugm{J`pGLOPY+17==plV;)6Ou*YET*)#I6hJX<>nH4)U|jfJ4o&)jeutQ<+d)|ovv+IdnCIs%n=4|gH%6d}HOfz%Van6f1M#Y(R92-O}MY8o+YHtHsLG@k|U'
        'b~MI9AW?^27%_Tc6vq?BgSjIRgWJ6pQe-H9ZEN{dXm7Q_{u4`9O#A)LD#^nc(#6p1EJD*dU9jYT9KUe5odieg-8RDAP{F|MDAmPRml~5JaDM$?F_;F&2QrsB'
        '?rVjG?Df6*-zz`z_$nBlU@(F)hND072H6kZ*89a=FD$4515wn?*)=NVS>EwR0g*Zr7<{plLy@5#UQh2FF4J0PlT*H2IVoyq^^DQ8P$Kt>$TD(S(1lT!;eNQp'
        '*)u6sx?UpTvP9ObEG6g5t+B6f36;=~J!y@$i6}>zd$FHQozLG+tWpWCuKH+dL8mxpgL0B$5c^j)uKbdd^A$6UYa{>1{}yKMMMf14k`w0oWqzWTT<VY4e|&v|'
        '*?h@vBJB2$?e)zek&=wZWP}Oa^}Ox%UK8{r>X9s`c&ptSUAIxM3(}-ZQ>r!gK_-Cz2nXkWVh~Gpcm{-*k!QYD+J#)N47y_WwvDL&viQLsszm1{w{3@FsiN)m'
        'N+o)+)cIEc83GBqBTLx3oLEPa-_d_d0r+*hrt3fLz|Qki`uDu1HVOz__GP?zx7A0s8<<DQHgP;RF_Q7+sDPQsGqh-Ma6kocjRPDUkP>-DQzDju!*D#J1?6;b'
        'ROl)*unkTgk_9|nMS;N58XHz42PkX{g4u1LUV(`A*p%yZ`m362pC^mAYE*vWB^rA8xR$Udrr5{4<pmqZ7+PcB=G-zvQ+vS1F<oc|@$`gv67}yDy`4vuWY|6i'
        'p6da)$w_d8CkTuft8K^O4`HA=yQNrek?q)?A*z*;N1ioc_PLVsGC=k563?1(Tsi8oL*yA<F;Q`0*Mo_3vje0wt#s>7Mo;mShB08XSko+}L9aE|->f5OEA!!;'
        'D9rzRO$re<mpQ8y0#6oA=H5G_maC1ObA<UT)TaEh&Narq-Aflu=YD@YFTbEwM_o1YBA%5gUP!F4B9<R2+^fjn(0x2N3=0;iYdr9J+EBO@XBl}WCUA!Y^G_M%'
        'AV;3@|10+ma?~@3{oKYLNJ_Tu+ohFX9DxE_Ki}MRjeP1|3){DQYoa%fbR2$wtNfS^?o<pCWP$%fP>2EP2c^*EGq)B!7=2K#^Rh8dobu{<CK6-~1V0NU%Pq4M'
        'aYaY~k$QQ?7RsDvl)1_|@t-r0b$SPE<e9CW902D7s7(m23JDOL1HkPdI2yo_|AX6tMMlw*3|}M=VgbD58YDpXa2mRN8*t~_fJ|qIs`;DLj|sr=ILO|Q5#@GM'
        'D-b*wav}|=>w(~XatnNjL|j+sIrw&`89j;yPC;2Q1hV1*loe}GRt)JvGvKQU%Yvz}m?*$+9zA$Z%n*m{{{{rU3xGu|K+OvRZkdn<f-?hnF=T!Tf<G?-$!$Il'
        '7K<RbD}WCI>n7)II~s~n;`%R>S`Jxg^iS&3G=oTTr?Ltyvz4$9!MP*7Td<%7u-aDJq?K!zUpG@(3xb%$8Le;135oJH9Cm-zWsnS&^8DHQgBYJZ@K>$;SB?Cu'
        'Zim!H8=IT$x9j}&*i+IjH&J62`Hx9%)P+zQ7>r7#g{6PJ5rH^Q1N%SbIY(9'
    ),
    'solutions/I003/07_medium_04.json': (
        'c-qxn%dR8Iaor2hKMd}=hRTS1M5fo;cwt!Z#*66&QDhanso^C#d|dVPU>3GF7W{w#Z3V%$7Ty>(ycTT#j7Fo+a8~hEWW~8Tvb3-Vg68%)QCWE+B7;%E>N{V3'
        '|9hW&^0YtHhvWX~k3M<&)9qpTT(6$09^cG<+|Ccnmv;J6ua0dt5Sk=oo%fDR2#MunxZkX@QNFaZ31K3ZO!D5d%m0Lv%}c#o*0WXH-RG+g$=G3coPR#uZH|W_'
        'oC%Zv^x5T4pL}Af+s|R}vm5-(gP&=5K^pw*2S3a30=oSC_VmNoXY#4pZPxAYxWzc!E?Rhg+#fd2?QUA{_se(d=XQM<-{7m;LQm8MsNc@hVErfV;NFpUu+^=d'
        'ZtZnA=&<N;)Nh$|Yce<d0)PGBqxJE5`qI8%&U4yKkNdXCm-LZ3Sv<|!{b4%W9M=ub&FAHI`mWw)12Zv~R9r2a`mo%r2f4V-ap-T5x71#Pw0YjH+Cw{CY<AQ6'
        'rfHk$bN>I;gV~||Fm1m$F7v|edfraAyUk0#)}mhRuU74cZ9Yytev9((Sdime7C)_)>$cu?u<?9L+@~*&b+gO6pJ!@d{;plOySm%iEfw>@?AA4psrSB}fBt`9'
        'AI;{uUaqJ8b~>J;xSQwK`@=5Nhw0(VZJV8cd^{j{%cq6!SNyI@9`<<Htg@UO)b6tOQ**iODetU(mya(rc&<N8UzVHICDHsOh3I`u(b(vsqtJdzmrXw{>g6hD'
        'SMQ6H*ntOo_PFbne)jeP9@qQhcDvb~QtF03w}<ze4tm<PT>|IQl^4GHb3d)u&Gh7={nOwy?b<_zvhD1+&;Q<M!(+2Nl+H+}GjDC#9Q&xhE_1i}$+X?=HoJQ%'
        '*E=fQsRA!n%Xjbl1h^L6VR1ZHiMy=p3P?Vz`};zDU#jnm^`Knmf<0WQOX_!DPXGLUUd$z$usDeljU$)DU+Y)(`|i!(?S}6D<iE?_LY&0JHnH)B^7j64Ta&xZ'
        '*t<W;ci5WsZbF=_4`O_>mLIDA+uO-%+HITvFQ5Hu3jz!LU7ymY&#BZ861!>V%Y8nC!`9=2`OH+NqPH3Q^zzAY!x`Wf;11v(;Nk7y1L+0}FpmIF04IY8(r!#A'
        'y<=FHODDNw*aP#Rn+q_Hx_JWTC$S2y2bU|=2YeDchMf+3uy_Et06gl;C$#roERAtptgR5PM%;o#wm_~0axIW+K_*+E*Mi_$q}S=ebtkzrf-P9Z13Um+03P+-'
        'B(!;h2wkqP5Y7O%0CxZn02j@l9)#Be!5#_rpiqShz`EQ3<c5=68o?fz3&1156TpGo0OSe?uK>LQ^a=>C0KuYHYyo-&=oO?_&UzmM5P{yPSE~r*M!jZ7pf-Xe'
        'k09(3$c>;_MRa;og>Y4F(m$aR2yQybr4bx}x#+7$9R{IINGuus>=J6W$mn{>fc67*TV#M_LJb!g(1V;iE>g5<s;N>%)1|>2!&Zl#4tsFV0B`|#)R#{>tYtY}'
        'drNx2NtdekmZbNV1bR!-drP|XmSZ@ART98;t)$j#(pyW?TT8mMmY<GsubT&8E&z}EG6|ULS{bFb-dd90TGFMp9K#;05&$j$j{r|-_eS3jkn8l=I<<PyrL`Qx'
        '9+(G!3&5kkd_tQyh|uNw3gK#WJvh!D<hTcVJ<#hxcs&s8L3lmV8}#r75Z(av2B0^9xCfv&0KEa|4Jg0?2^L+j0KozT3lJ<ouz<h|5G+8jAi)A^a|8(;^@NT<'
        'Z`8|J1ac#g8$sM7kQ+fhM-<*vA)Enj0qy|q0UiJ@0FP+@s^EkK6KJ(Se@URfB+y^dwZByGfNmg&h+w4zwT)F1m|zl^U=o;M5}05Tm|)Uvf=MG-fO!OXLb41Z'
        'Mo}hxf=OV4N%{nnzyy=@2_}IFCfz2O3Z4Ky&UHc~Owvb~q>nJ^Ho{a^@c<717l23owh3+CAVQaGD}<{-w?MB2dM(gvfnKZYwLq^0(X~jf)1&KjwGO1X18SX~'
        '%MOTjx>yIqIuu-o)cOkH3~&o@2k-!J0eA#>(j4KDU=J!)r~s_X4M1+tD_8(g4?t}IY6FOGKym|+D<HfA^a{``AiM$u3kbUa!2$#e5-dP)1cIY}d?U~s_4r00'
        'Hv+j4#69ZS96_y$==3H%n-hp`0%{Y8ZUS->keh(q1frf$bQ2P+wV8y*m;}a{G#F!Q7kESjL<k}xxOal;G~MbTlWv1d#oPki0o?1$2VgF`c?9MOi86>#<*IEa'
        'fi{!$Hj_Y`NqU>94l@Z1GYJec2@Ep{3^Pd|W|BV4Brwb*eV9pLm`PxmN%}C8z%Y{r!%U6P^IPvRN$)Y$X(oYbCV^=tfoUdzX(oYbCV^=tp=l=R(@X->Owy;B'
        '1g4n;rkMn$nWRrM2~0ByO*08iGYL#HNuOpCm}U}~W)hfY5}0NZm}U}~W)hfY5}Ia`KFuUB%_K0*Brwe+FwG<|%_K0*Brwe+G|eP5%_M!ANnn~uV46u_nn_@q'
        'Nnn~uV46u_nn`GyNrP$Th=>)!)r^inaMbHq1bQRT8$sYB&>KNQM<h2@2xov>fIEPDfCqpJz$4nfL4>Z1K*vP}^dLsB(S%wq0zDU@rVF&01lr8oJX4c47R_Ls'
        '$zYtxV4TTdoXKFE$+vN)f(yXo<M@+r<4i@B0k|%gfLsD{3CN}KD<FIuXDa3b@ThHHYcv^*GZ~FDSs!PzKF(w?&SWsoWH8QTFwSIsoXKFE$!MI(Xq?GloXPq)'
        'lfgKX!8nt_IFoPVOd7!vm?yM*qi++)brr%H;1=K>-~r$Qa5cUT=yfQ*4hcRtn>2zMm|K85fCqpJz$3sD+P*=AE;v*OXMkIPJAiwD3&1156WYH)gsw~~gfqac'
        'mJ$L43lJ<I^a2D65G+WrAi=RhI0M`Q+-Zj|0>N?oH6w$mChJp822)K&Q%%;Vnhd6z45pfVn`(|>56pvZE;=01-i>aLnhm3?CDe3johGA+CZmZaqlqS?i6(=I'
        'CJ!c>nm9!rfliY^r%9mGB+zLR=rjp*nglvc_2o>~U(RIkawZSvnWN<i$R!|`fLsD{3CJZasr8vAgPA6SnI;crnxhNUR`WX4RLmW~J-`FN1>jNNPC~mkh|u-g'
        '3gHZJ2XGJY0B`|#1b9OGR|9Opv35YO(|T(Hy(WQPlR&RYpx3+(HWfSp90b^*0Q(Bz3~&o@2k-!J0eA#>Li;y}(3OP>;S6vKa0hS?Z~=G(ctZO(h){D{fM5ZF'
        '1qc=(Sb$&wp%)-n^v@(gdId!|RtRT+TkXaX=#4;c1bQO~d;|fGNN_}glm4lcfZhZGtoEDN+2$AyU=;y)M4LDI`l#nHx?DoNm)>v^YB&isoP-)qLJcQ@hLb?U'
        '31*ug`|s9O^zrYd_MlZwoo4DaFleA?;G?!4Oq%8BFCKsFN4ewc$KR3npw&R92&GZF_F&LJ(ZHyINdw2{^dny)MGqjWrdBh3JcT{z)$4<binc)1Zk2Qanl4f@'
        'khN&B7A;nz#h;NXj8tLDe7Q%XcC(~Q7%AKLuLVD>u)iL-NARpRu~_jE$$OK`?e~-HugCB4!gElA7$J5pGKov^&ZPGQPn<Vm&L+XzJCk!3lQq|W$Ru)iM!lEp'
        '#8@ArAsfY6Ywt~>w#D<gjh(jh{lz-Dcgpz~Q@6=P<YIKzxcgn6Dwyq*cpH;*DaAxX8`4}(n#;!tw%5wR{#p(mL9c;914RR)1}1g$x}>qDt(tM$YvrKeCobGG'
        'm%I~{ciTbYQ3!I+oINAn8F$M*x;HxKUvh~l$DNG?vBL!1-ZIdeywZ6i;=R8&I%lBcLHymlNmLzhNx^VC0yzcagO@Hj7@e`V9DKNe>UdHeuO;4A&AhFedRsO3'
        'wrcWi)$H4<>9<w$Z>uKYR?on#nu4rl;Ps=6Cpq>}tl^N@1c`iSQ!0Vi&ow*YT%L0Hf}!sB9l1M`LP6v~LR$9jl8`>#nVene;%ze`iTs_>B^`~8;gXJVa76f)'
        'k8EtWqnx<;7*ei-cSfZO$={_yvYMQ%<tA&XseS0~wGZ7rYkA39TC$dvtR<!PfxBldC0Wf#))P{#iM$=8WR9=9q@*AEd{7=AF1=)-A7o)pfqNsTUV8Z~4!1}L'
        '9@H=%)WU~LFCV|2y}y3^+J{Ro>E>_gMr8fN-jePS;3&<jq<U4$Dz)ITTJTscc&rvYRtp}h1&`H&$7;c2z2LE0@Y;Gezr7x!5sV0n2!{xdh=2$|MDL579Fwl!'
        'i-9HN-r)8t0<U%n>NSu7t{~(JLard>ip%RGDNKCGpU+Y90kpx>$S$A-1Q8Jt2@%K@I9<4cghhlyghxa`gdid!B0(JnGC-oOAi;=mi13IAh&T-!yqlz8lNWDt'
        '<<E6;WEar_3Cc2%0g7D(2}XoPghxa`gdid!B0(JnGC<<_>w)}9Ht`&N%pYW&KN4?GCs#X03s^)rL<B?#A|fIZlw}|TToEcrFd{4>93ng-1Q8Jt3F<JA0TQKx'
        '1S8@!+H!Hy4KY&g+Bg|zH?nhR0gs4)h=_;;Wf{l-#j%0}Bf=uWA;Ke~*UmN{$K1;r@+>KGl98RD1rn5HAOjSq3KEP6iwK7ZkBEQ>K}3W)3}jH71baz>%_PBY'
        'l3+VYu%9H@P!jAYm2V?%Ou|Z4sf7AzLj5$Mewt7}O{kwH)K3%Yr?q!su0(<Y4P=0JLfQ#wC#0Q_c0$?-X(yzekamLF32NsG5*85-5gri%5rT+_hy-;Q$N-79'
        'f&?SNA;KdfAVLrk5s{z{0~sLERghprSVVY41VjiTA|evhVITt}`U(<^2#W}Zh=2$|L_|b_It*lh#85$k5n&PG5aAIah=_<tP=|pGkSG--7!ei`4iO#^0TB@q'
        '3F<JA0TN>c2}XoPghPZ!L_mZfB0(JnGC*RgAi;>Rh;WGThzN)fL`0~=KnC?Tu;U}x@)7L$2sV8LyFP+#AHlwlVB<%y^HaOt?!RlHd{1$~PoomyiM5p6c~oNk'
        'qZxzCPY=u~O=$4IeEZ(uV%EFN8#i9SgM|aULckTLxpRmU$DUK{zIvmO9<37c19Xt?Q34(ve@k(}8Q>P+4&WZ(0pJ4g2=Ih-LBWrT5AQcG%DX6Mn046du+w3$'
        '!$F5dhocTBAjfDp=`u-|NxDqZWs)wFbeW{fBwZ%yGL<kNmg`1)mG6u*z%9TXz&*eNzy;tD;0fU4x2t-BfM5cG2?!=2n1Emcf(ZyFAeew)8o$)|lWqOw<r9J?'
        '=>dLB?=#Fge1133Kfq46KEKErAK;){pI_$W2l$-c;Q>zPZ?qrf7=3Y4b&jk283xv@!&Zl#4ts6qq<dw2=+AJ};RNI$nIoMINR|d<OEX9pJH{=rcffv>G0h-l'
        '6#G%mG<QievQGdXJE%c<(}2WjK;|?cbsCU64M?75kUa_>04@NJ08dC46#S_8WwoiBOAc}FJRb>k0iQ1z5xtL+a>eQO@pQ}63(<Qij&FVXs$x*UE=2Dp8RHS%'
        'I-TwyBXOsrBexvBGP>?@DqV17&j7aocL4VQ4*(Z{M}Q}!3krTzym~%-R9;>`!;eMh3|rmWo!*{$gnK815ghbIPW5KI!>F709`Iv5y#w3>PP$GS{e6lvY<1Y_'
        'u-D<B!=l4chm#JEI+4TskEA|0d?fY3;UlRJ4j)N<aJc>5kue-}Sadk*aMEGr!9o3dBxjg)*y^y;VXwnMhed~@4ksYzQReACU)ujCveoz49(gYCw!pgr?+bh='
        '@KWH%Z{xBF(IfLza#zuxuRD|q4yA%aso>CSl2P);80S3sKv9r&D6A$0J{I^?;0ykwl0UgB@wULb0`CiaDDYC?V}Va4{ibB_x`%94;<>=P0`CiaDDY<wlDA@='
        'i7v8pmV!n0v9Mk$`NNb9UiX-*N<0^MTi|_x4+UNdd@S&(q~DYbUiZ-Tn^5*PmoYC<j5RJ9hwQnqo-OdMz=r}a1wIz|RPu)@8NBY%P?dNt@V3Ca0`CjF6!=)+'
        'Q%S!m8NBWxsY*N-__GJeiSND$p<KkAH>i$D!J|^}s1$Nm3Lce$N2TOZDS0$jC7uhsE%2_u`vQOVAX_UYM~aM1A^5<^UJC1_l0Qtz;B}9ss>E}Fw*}r6cwgW{'
        'ftLawOZrX8pwOR}o`|UQNJOP)A}T!;QR%6ON{>ZUdM;AF$Q~J_qN85(6cwH=sqkz`g=b4DJX=!X*^&y+mQ;AQ)LsI8<WtE%reyHC2dUseDtM3z9;AW?so+5>'
        'c#sMnq=E;j<UuNVkgF1J3%o1vzQBh9F9kjp_*BwwN(Qfc$W|qu3%o1vzQBh9F9kjp_*BwwN(Qfc$W<kt3%o7xzQBh9F9kjp_*BwwN(Qfc$X6wv3%o7xuE2)^'
        'F9kjp_*BwwN(QfcC{!h$3%o7xuE6^OF9kjp_*BwwN(QfcNU9Rg1>P2TSKxht4+TCJ_*BwwN(QfcC{`t&3%o7xuE6^O9}2t__*BwwN(QfcC{-n%3%o7xuE6^O'
        '9}2t__*l|!N(P0Fy7bUOrKc7uJ+@HkxrIs(E>wDQq0*xZm7ZOw^zbr#{Ob(9?#-U&oAv&%tC#D;biR4suG+(Lv!3pb>umYed7<Tcdpu0{?`!rU!%r;-pCYxh'
        '`C{Qx2;HymS&&JxNR6G(47H(l>=rV!Y?@S?*`ke2Q#+aw%@_Q1{mQfbFj&_4*&-yDy6+0=?srE?Bc`1>Z^c>HQtR`=(l|SxFWP!BGe&Id!+hq9Z(@+^vir^I'
        'rQHoywu?|Vru8%FzLE%ymH8qrIvLcuW+ryl%<B29;Vj99rZtvqS`as39;s>Ub>&_AvTT1cSa~jNo5ehK(<V#ar#43Co8*1gKTqD$Tqp}~+nI2jQ#Lh;YK}ht'
        'AnnZ+^G(y<);)VZ<G=Zjzx?gL{PNeo`sKI(_!n>9{Pw^9;kW<vx8MH#zkl=3fA!|gH~;ywZ+`lB-~RNkfAjNyee>o=#yHC0zy0FZ|MfSg%ig>(etP!CuHDwl'
        'UE55yU;ZIo^80Ubkby7tYT49X2A+30cZ*j1!nAR27VRuB+eMnS4Y3mrq0Sl5w9Z7C)l!?*)NbzEHd-MOPApHSO@4jxa^2M1!(D3BHD%Q?nR#&B#GKA;+uFn?'
        'vI#Q^IpY@An^|pQY@BBsQk|19duGnFn$j&bj_dBEP3Q01`R8}H_`OBk-aO6gua?itd>Gs8wr1bGm=nz46@pz`_vm%txz6dj+2$*kAA846H@j)Qu2)|kmh)-*'
        'p`9N)G+%Mp9ouW=IIdRH?r_dGId$rH?evuRotj~^e{felPNtI|@AG=Mw7wa1j+t)j{l0A;?$@sBZAJ&GLYSnKh&bebb-xAVV*2j5+su~J=X_jNrzJb{&o0S$'
        'JviC4x9PV0CqMkNA5DMs!&}OBHR4boj{9kM>;~?-l#kvinanZmUql+xw<H}N)SlABovCwiZKsPIfbOo%^s>LPap(H>i{mois$I|9>2{Z$+pW8(SNjLs_QSTF'
        'AA0s~GyP6?%X+qI_x*2UV6Gnc)pFg|yI!DY|HyuEteaidIe+laDGcp8N4wj-d8GE6?tW&7e*NH!{)qg4+Htda&N+O`H;&>S<9ki?!<XCklso(Xg~ZdXw0rz+'
        '`d?9V*sQWEa$<E0wV#^%h4RP!p?#MtSi$VM{xE%6ZdRA0;3p|W?_-L_Mi*VKouAUZyr)IIT;<F^m4eIhGGm+LuJ_MpZ||w&dVkz*H@j21KeEs5;r*r~^2c;{'
        '+>VFtR@b=fbKPsEC-?53ZdVSS^R$`$IG?8FOQ%_Al8klUJ2D~ULVQ;w*12T8-yCiw@!Mbh>^Hyo`49fs82f{BhUbI3e6CkhW2i5SlXoAlH~#wc!`opmG)SW7'
        'db?e&-%WE-T`rc_qSAM6-~V3z-~RyYGCU9'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-mcedmxi<_&1S5a@gdM(QL%G5Go<sv>u0wd^<T+7@|<*5VD!WXbyAioTyafED6z8b52O*l;a46oMsGT@4fHuegAlWe>~5w=i2AF?(4cfpZnTwWTKcD^%>K9'
        '3(r5`>NUKti=LkTKJP%k>jHP4bQY^y26zlBe8q|pX0Jiy8q2C_dy#0ft5vOnMhBuFnS49*m0s{ZIJ|i~%cna>6Q7!!P?-|zb??0A4^qU+{W;!W>0utr7E4&0'
        'MMkV-4{tDS={zQuwtkzAL~d@@V2QjYq%&_Wgr^^2h)I%WA?e{8DWuiST;9qmX=8Y7j8h^_-y$1j9u*sT`lF2hHlr;^qs&~fk<%P%6LL*NH0p&J`rjRSjr}8|'
        'hr2R1`eZM5w6Z0&g{!8oS{V@~EF)X9qJ%4s7;d?^Vrr#MOoSrWvtsLabDcwSP@JF6ss!RwaYqTkoJf=zQP(nZ-8rg$qTV7}!bMbkFJbqVi=6z%hO?a7iHR#>'
        '`v%Oa;uriR#1G4Ukr^2qP!=y9*aEIY@Qc+d>KyAzDB7gbJLs$VY!0gGsOV(7Lba~2yu@?F7Vg23WMTW+C~zUb3)1kQyW!}M)Nq6SoG??182@p>&&RY`4p#H6'
        'wR-AROaAH{4~kjz$rNfmzK<Fs;4+bB<^Sh2RcaqGMdVq*%@|hO{Z(f%|MC9Rk<XQCOzS2oVUBArLY($x<!H3laJ;ZRt)T4F-Rw@)A0vX}mfEcH)RFcS)Tbv%'
        '%V=GeEC}YMcC=)n<7lJ_HeNU+BER#~lgTToE%H{;tR3xvsG}t#-(*HUe@}aAzq(V*f2=xfBsbdBYW`Cy2%Xi{`&7Z-Kq*>6`(I~Vn2vhh;(p=ZlkWqBIp`8I'
        'w8J+awU5-EqoZHxXxLK)!g=bp^L0sauqXW=H9Y6bSCtEn-U~(eD31A!Niq<bFiG^`%rb<h#Kgg*e*!EHZ7&J1Ft939w=Eo<NZnc0U$uJFe580xBdEem5k9~h'
        'Y-*D}0q!=AJ?%AVkC899HR+Gvls^gCV~G8S4ern0#YP7mgo|1po?Ck4x=%(o@xn3O!OB(`bHZK~^`(R=rt1fi^GByyEo7gkP&T_o(2UwP5$4IEkF{6)b9cfC'
        'Esxchqbbr*G`+<FryXWOq3rgH7js#(vl3%rlr#rwJ49fUqN42l)+g5~^Ty0%GKZ#-Dw8;5h-Q31Lga8;sQ%3g4r)&6bYL#JAEM~(RCT%Y{=jze8)1scVn{id'
        'Ri5AUAv7*R86tD7APyr1hpQUSNkd~)X8QDSn<A_ELr?l;m|7$g_~<sgD0&ns1F<(T6tQ&^80;iT0gdDBq{`ElI(%iGEk+VgFSWZ{QC^aiVR)V}0QONRH*QFw'
        'r&`w_s23YcDb3F5M9Y)f<6vvDOUP$fN%3b`71%SZ5V#D{IMObtzP1^Hes|!Y!D4+S9UQ4Gj=4`_reH1P9*SW}GKMoEwxYR*%MQVD5h@_*6Ht9s9u69KuW#XQ'
        'K2Uf70Sy!#Fr)2_?$Lwl|AyDW^rM8)`%<Ztstzw@sGf>ZgTX@9l5pw`m(JxZFxc+Z_G_LxzG0ABRq1fX%Xvne?Ole17Uujm-9paO9U{LDQp5yq65hx<_b$FZ'
        '6^d^&?2>#U5staEt;FlQA)UE7$Sz!)s2upT4n7PA>T0qs4RhmaLVL=m9}oK@=Wg92mRDzl3_)lV7u!l(l?-7Od-Z`ABZk=8>)^%Cn!@r9&B!R?X-VBcbuvK$'
        ';w)BD$^L$#X>G&mX)?1#GO$^qDtcfYf-?081{8-?soAc-A7-uQJLjUv4l6VmY<5ExtwGmB<7f(K!fcZnt}3O^3O0?gs}oxlTs(iImH}gyqqm6Tv4_x8B6Bg6'
        'Qe-^1V#O-yqHxA$7FCY6xZ*8?4~QY0mM-~g<-cN*Dl-}X0YqLoO19m2VkO3|kzr1CnBnrU<u}msn~sud14#dppUhxo*p2wmEr4!csJ_%l6jruqi+;Xq_8+MJ'
        'I93$hfE0U3m4Ak{ubU6fbai=Kr==o}0&JrI+g!N5G~CU>1C1W=LZJtG%%CIv2M}7gh@v>=UWs1?h-iCbG@oup#5Jh?TS*M%t4loPfjrnNxr9bD$aLa>=h$U2'
        'PlN4UenLwH0ljf*4CI_r6giX@;tOTcTaMyP;fLU`1?ygr%`tqSDsGb2)@QX-*-`TOt{I_~hDn-@rCYqAI7D8rhQU&V+G8lGSXmf~B#*{zDp4r-GS3|ILc$Ek'
        '!_e1Z@%8oI(q9>arTEs|_xQSde)*nXOD8fywj<<;Z&VKXu6daFI<Q~g>@A(j_*;ta%I(M3v|_?qO9w9x-x=rMe;`Z;uKj0ULk<~i=SyN3SO>SK?3Grp7prQe'
        '?WqCp&|cTzS?x#e&#Afu)lEc^{pS#{h{cr{vI94Z;=8F4D{PMx5`Tu#K;wwoQ2jX0A;zC2IAMOk7X}6+5+PppdrXy~Kvajjby}j(o}0TU^J#QVID_j<l`Z>S'
        'X^>=e+}B@sC9*e447np*?UVfm#)@*DE(@!Wgiz0yqZBEWV3G#dy^cT_vnd7?y)ZM{KXHGB!3<#fLYzV)QE?Pc9rS1q*n!HF`McS&;!KRant37jZ5(V-_E&*t'
        '?|v{fu!itaI7%8lYMlo3mJPPQix8}A$p`)XP?RHoYP2drdD^AAkMIR%IPHy}V5$Vmz?QXOu(9XcU}cCeij)^-8fdp;56YBuj_GylxhXsqTx%fKVYbBY9`aB_'
        '-`t`E6t^*K1=Y_U&5?oii?&5kzGA^n;9Uf=BRSRO**rC)PsI^M&_T=V16E=iEY(r24O|=#IA-uU4lCnV>I5nk?0q8w(@<!(H<Vi62Gx(cAYgcs3g3vQe5G%L'
        'JsTE5<LEYELX~!f!V-}tm_8|!cZ7VEo4%{BdaXZ}jh`Jab#K*d#W!Wy4jRw&vRbb9mi+;Waqj|(Y0CFYII>mwG3JuwdinH)VgIpGFc8?1V72m@|9R}Ev32@+'
        'nEwCkoxRXTt*c^=m_Z!UGO?gKkTYbw;J8vW(TER~_JJ19S_I9;as^h;wxm!gsYp?<tKexPyvA7a&%*&=V$6ZxinVYQs#xJ23jNE^PX<NeZ}9aYFgobcaNNcz'
        'sQ&$MEXAKBg7zN%8ZQ<?l7}-k$}AG99E^s*_!nHwM=qDcm_6GjRZ%n9|8Il~!QMyZO+vVfE8{q**Vd;H2w+H+;So)+Ukp@3x9<p(fq5lZL*xx@aDg6IxX8k2'
        '%RZ=QHznU$Bs#2*OR8Oz|4m1Xnru|0$t+K+qG#;U=tgrnwA<W>zKrpfhZM@+m?j)FgETGde14O<90z-BCjFJ(MeB4|Lmx`s1y~PU0<3p;0@ms9{i0|FFOwq1'
        '3q+y0wm!9DyzdB$YY3^$u8lf<@PoxOr6>;OgloWYJdo0+fecL6-3AyHGO)G#22SM7amk$JNYRZwmDFL1*ak@G9`6Kn<+yS|s?6FoRa~}?)MG137+wOl7KZ(z'
        'v?oSwNEP=YD*Oh|zt;k{;qmb(lvfFn3o3EAyp<@i4@7MO`i4<is!R@}=mw+9y-l;9`7z73qAu!4c5R4J>F={_f7edUY39dQwnHY$4(yf)qtfY&4S(1E+%@LM'
        '_qOc1sNmsqmC=otR%{%ln=Y;Vxo~@|czvm;?nV!Bt(#f3j`_g!A0TGaLX2i<wthy+Axup}<>Z>V41^RPE_vHM1c*ZtOn>EdRrIep2x<mYrvj>Rn-3}T3xH}j'
        'F7g<3anCMGz-y-}V^eVbIWjpgRR&CO^sj92x1l47lA0|GMtUHMVIQFcesXWQn-i>?uPEZNpJ;n2YSL)8i(q~)f%&}z=J)Rsuv1(lU}c<EnbY+B<5UG2M@xxZ'
        '@@va_J}UVzMSD{to~)<<2DnSIl2DpXYCMHg@w!X~hBY+U4qFI6TZhn@GHiT~f8}aMe}6kPC5FOzR+a|fN{CpoY=v+sh|DvF!8Rvx5GOm1GLQYRfaZ2wQA7ns'
        'lg`8DfbKTE(7*$}29rjAe>VgS2^f>K6KG(uF>#*$9AEDz5*^VcGY2Nk8c^L*2@d*Q38sdhEKFbD7Zmasg~PJ1u`Cix{W|p+FQWk1&xDef{m>dp;%&r|OXq}O'
        '_+d>ngQg2+f&Vc`J7UEm@#`EP920RG?uWG!ThF58x$M*d5~_7qg=Idl5?cjjF4oDwzN2f?_H%~elIQ{V!Ca?NYH+r1yx}r2fA>)DO3S@acc$irQ7V=1w2OGN'
        'd&pt!HE>Szkww|G#89j^-Gw%D0u>o3v~<6IC1+thpw?k6g*GSgk>tWTy-YO5a28mY2-a8+k;`oACz={=T;b4^UASzaBuS}@3AqlxCI^~yBM3uHtS;gd###HX'
        'vf)S3@b-01TZ+rd!fmAA%EEyE8qw6Hd8ev%<{EPAkgkN?f=aw)_{w;wem!z<P~js7@q=iJ4aYjw=r$#GZv3913AkOyD%I!;+~?*^)0A!J)`wGyXImGhR_cW^'
        '#an|Nv%Kwkss(B3T61HoCyL*vC}1Tpjgl0Xtw@&0JArOVWx-y_uMLE_;ikl48KhwMkB&xOH!D~7F@wc>5s2&{d2Dtz5E*AV9Ea)N_>2Q?KORiS_fQc$oAnz='
        'Qb%-;G55=Omd~yd!Z+5d>@-K@k;aqjysss#e>Fc`U&F{*BS;%`WAC+$%EzR}7K~Kl7k!<S$9?AOHZ0#GQ#H1OFU=z4S<98XSgd-Kq5ow)Ebl^BX4aoW+_ff#'
        'a@%wXapS`6%hmRm+a&022IjtAgH5d7;u}ahzuj4rK}GAKlc3#%`LPXt_s1}s^J6PSQ``Q-D+>)NqIB-DKaT%AK)lOklI~`7XbAMgb_^_ZuE;tGeBzpTY(5l}'
        '{`9D%<G5|J;QQ~vjN81!TPHK5N9K$joPB7X45djn>X#DvT@?Mh!WetgkF*p|(IiFEHJ_CXe~Ft^eJlLP>-#nV#n|<pGTz!GG0Q+XgIumh>@6vuUv-(Wc@rAC'
        'k$m?N>AC<V#9x3Tyd)5rVm2%=zw@`K07m$T;K<pp5&{?zcY%-P^0ERLF(I48<BC-8*|ko=2&VuzX4^+wj<`RO&=yOu>1D5}A9T*{%Rcb8b8CbXX?iy^M}bR5'
        'O8*_Zb?MRv`9Hf#`fe^(ckhy9=CTc)RWY9#wgrf!cMQ5zW1i?no+P%&Q~TED+U@MKEMo<v+-PnWwE<sEPj09^C6RJy;k)<5sM7Lk38}5Sr`ngcZ!@cQkUJdI'
        'P=&fo>X#d9{ITFLr{(2sF&l`~b;bfYkq3g29iqQ>t}GBRSz*YIrZGog9^O@xGFi94A)01WHD||Gub7V5TQ|l;S2I}$3rk?Of&w`U6(2XIuO#_Ue+guH?bQ^}'
        'lN>YrK5wuqi@PQ3wzi}IC#jb7WJ~xZd#^tqSwAid2p|*P&ADv%1$MQO;k@4RXiu48ZUfskXk=^XKH0Ns(GP8WL-$WhB`94t5R{oK6&N|KEfm>N86Xh4yjNgE'
        'w)l{Msc*2r$bn+G0OnV|z|*Urqh5tQ3OJarsTnc7c6*NZ*X5C9L}XdAW9CA#emm4;<aM)2*y~i2Z@Wj6a{IX^(_^eh5E5%2TirAL+^;G0qUc1<FYffodBr37'
        'Z7y;w^)`%xsbaZ!+yfQk5ALCQo<ZBC8wXSZiMKDTyU+A^Et!@ac=h)|$9<#0lk=HhW)!nB9953pK3UwUZ>s2XGfAw`NvA%h?2#))6B`iLH1AsYTX9!Xg-M)k'
        'Qt;t8P5kAidG*36#VlcjN?nF)IUC#xVyn*kq`RWUCsgX163hXhcNPFl_<%nBp1-@8NS_N0@e6Cs^Y1N)G$>g2Qw%c)<VJY+9^5Kq?$6lh)yuQ~41pAO@ng&-'
        'Ge6CL2Txflb(Um%5V8KZVix&95i*PHpi^IDkwIQ}OzX*|rIhV=X4Q93ADd*=+}}Ru94)H$90Ya?*`B@s#^E?owKw4DIWXK)K*-+mu7;R0dx-_t84X1@t+fHL'
        'ptuRYDzM=3-duN%Lth_o)c_YW3Al{-_4(UL+$hLB9^HEvlM=GsmJy#^J$szR<*de~<{Q{iE4ZuhnsD)5Nr7OQF^{JCvVeTBXaMNDMZ2AXv_-M}XnMK0MS|;#'
        '5a6<Cnun#;xQD_QgSOk^Jey22N@s#MO(PnUf~VNVV_{(ryFLhK?>7L!ay$zXMRUOFEnULLOk>i=RqA3+^JxNXh~}IE+?>0)9SJ+HaxCLt_aN&4&vy|bx9ucs'
        'q=I+f%`+`1(Cwlvcd_qJJ-ait?aLmgjwvPUifUr8+{BI#Uco98I~u%#i(cM3`11YFGe<JdT)MW$P=D`?&bahb`Q>|O?~cTN7(cf=6z^wzUfkK?+-H}gI@)`4'
        '_kNN{Jh6H#FV_6!KwDmE-ktTGa?5vaS>`wqWkTV08N!{ndJ;hA9QY-6{{f`k1u`fF9fA9Tf}`8OccoqWXmL-S`V3baIMjAYp05)=e1;F;>&qb+7=W<j^L#dF'
        'PFPd%>wxuJ8N#On?^`y_8;|ngTt3_jz(WBX$ES<JhnMl;`2R#A-05Qv@x?Q%h_M{y_Z!fo4gol07e6ch%QIbTfckFSz|{408T9|J2Ic>)2C!<o_r|=svJdJy'
        '``~dI^P5ljx-2&Vh)h1BPoI#S33dlr8N^TJ;{z%pLgC+>C>Po^#Gf}8^W!uRf~a92DvA$yb2zReO$osN<v)4z;hzD#2*9h0`K`?3!})vf84xo(|8SfJK3V_p'
        'Z?P*k{}sPdkr4N^@a3zgkBlg^wXNo&I)Z<t_6t6d3J|<38XK7(18GeBR!xgHHu-1kTPItz>?Nkde%VXod5@+Q<aBnQ>Fi3*uZcLF`x4sse(H2Zk8Zxx3H6);'
        '<ayG@bI+6UzCm&?yh~l~u<ylAcuB10VtJdQ?B>sj@p0AH-x^Qn^l6i7IvYoC#Shk!o4d>J5ZsG(y9zMv!-UtHgg0YscwcS(0Z)D9p(>>l^)r2EX!;jEd@s)>'
        '<Uq|?N5&C>gDNyuPKiUwbYr=*&)Z`A(g`_eps<zt$faAvQvHYC-m|-ZoT|%PX^DfSz4cbqpCKGfQVhl*EY!c+*HQE*yY<kdSxGgEOv^e-eb{}WyGDL7s_FAr'
        'bV!>E9i-JKrWY_LS`8tO$xcTa3Vk@`^P(iICG6lmKZ;m;P6^={bbZ&gaRl0p^^exDOxhz$`_(wgSJV8@C40?1w=A{x!D7L|PZS&`v%sMs9Q-x(I|lt8P6kdP'
        '*fWwJI6x4U?&5ek+1yn&z4el&i#4iTnDtw8Sn=!^s8OywRlGrQ{{{WzFQ=_lGZOlm@3@^B3;IVaTJN&VDO65$s?bh3a%OX$>MxwdR+J=o2=X{5vp@Cp(PnDW'
        'He6QYp24R}4ctSbyv>qf9*ILfh;_FAk#ZeWk(+910Fpi1ob!-yY?i89(s3!p?SK3_t8oM2y%VuU=+PaEztx9R!!`SZQHZql9dC4hsh(LG5>WWoYoD7swG_w;'
        'j3lx5cqPYEZrzV<hEq^(TW&xXRimu_JrL*%y$ih`(+smhr*GK<abiDbQi*AAj7>Heyqpm3$}p)_?{P}^f>zE@6T<UGc1q)dmRkDqZv=h+zM;v3+q18*It?N&'
        'zYERwR>XXt$noNSrc@nqYAi`=?w<;Hx~1}`Dn(t}I$GIROUdFx$8|;hpWRm#)2i-Ds>Su^$1#z0uc&dbu{O^-%Bp7p9vc0kWTD>vUOBJc5h0vLw#0MpXK!*h'
        '=J1V0?9P3^52oJA@qG|X@02_*bmV~j{Hc`od99$0d9%U5_0vibv01NM*Rz?xx?JoPIh*)-^@=1N*U_uuT8lrkaR3tPVk<mJ{PWG<WidN^C>$Z0Cfa1$e0s7='
        'Z<Of9*PK4WBI&&YklH1OI?8E<Aw9Pr=6rt{-*3eC2O0mHvyWet>52O6O%6+Us!|R!_l-iS(hI*s@uS3t=tJC}?7tSuX<q(^RHK^Zd3Z$H^rP*(yVCpj3~9i^'
        'UTFxtZX7>waAhTy70G+e&5mz|H-nQ5HjW}u4-=0P24|Q)igJ`P&|L=Qj#>WcmdCGGeWgg;%Tqr0yl!yDbkBBMv-%L5oYo)6)~pI<3f<cAK%18j$DMWdI7Jve'
        '`gUPvJIOafPdqJ#VssUp+}d|KQcv9Y{LfciT@`O|80rCsAzdJHT}yD7;~(g#;6Nt|dq#(Y3oOVkv2^E<BG&478w-=9wN+^n_o!b3$4wJ|-&Fx`Q)=O$P$+vy'
        '7(pJ49wZ-$K0@C8_$qzq;MlF#>bmDgu{jRspmvS6hhjeo*el+Ph1FtO(TAv|=qumF!$toZ#5F3;F06$v9Jaq$vg6lXXl6pAkTPgWw)v!iH*fcZ*^T>3iX>(h'
        'tpvXNp?5K{6z$b2rWNomv()Wrk!qn;_fN81i_`5=w4;`|R(eIks$9#PPp)ZF;aJC4>6a5r-PRt$?9^K`0YDxg-`Mn;I3AdJkg{}f_E6=elHg{a_!o|FJN34N'
        'Rr%vA@TNQod$l-y0xWd(I$4g@@dOyV$a2S7HV*oATp1861H^LvQetJdT_iE6e!YcZ8E@Y^ovv{z3t#8MVLK((-m`L2#G8L(h-*#Yg@NHFYp1Rw1q?LEQNDqY'
        '_~I{E>Fq|uw|9^5;UGUB1m673JAm>L#W!&KAA=Rv!BRe&z<pDnj&}6Yb9gaUn_ZZb9xM-h$*|>9-Al6B$Tts5B$QHaxO`XEEZLoYGa4l8C2RME9w?@jels0B'
        '<v#FBd#k)%{%Xrg#=X5)LG#n^S%6BuflTfmbx125Ab-eUuUQ8+`kW_3_<PUwPTwjz=6v!?oi!uj#by0r^i=~z?Qdu1G;NMleDDUj7A1kO<Der2p#4tQ7zsP='
        '`0c+7npKjpI^MGX+g$5y8g&PEvCmIUl1>mFuxilF7B>90&??HH-r+7*`>W~D38n*9ZMxZT!!t9jw;QMj*B2k&P-~+_1Pu%oEsyWZ)4d6^6P_9Lc9~6Ba|0YW'
        '&)r)Mxc@_;MqG=*zWz`*#D-XQ+yPb;(n_dKoO&BlL-_D`O5)Wgc#G4V=1C&c1E?guf={~^-#7%C){O#kIl)NqC_)!n-IHYGd-QpfTHX7Qt<9Fp_+Kh<NYggq'
        '8|nZl2i_&<0TM7fwZAd>(HlJY(r5>1IRa_4Eb`%4zQKnp0Js|;t`FcaKK!Kz9(=h?v+zL(3>XOjUTDNO0Nic|fG@j7fE!4rDFW;GEWHBk4#$4JoMTGehW_&5'
        'M1B!`;ne^mScC;`8ZqXF+t*vpxS;y<K~XB2pgM72JOM(TYv<Q`oc{!BwUe5#SJ%=6_{9y6*Cnai{P=%B0-phccGm%F90hWF$oKH!k^o-74?o3+Clvz19RcAj'
        '`FuDa+@lLbx7&?xs4YNi+ulq0#FY}X6|ohh^E;U)tu_NMl<fxdAo$aDMx3iOzS1?L)Uwpv0W(M7XOehseo+gpsZz^LXg)5kOGgKMW3-k~GJpK%KJuR%_Mf|+'
        '?>@J{cVGI?tuRb7UrOPzLwM74K>-0CPe?$r*x{<AhM>Uz0VUr0zy'
    ),
    'solutions/I004/08_small_01.json': (
        'c-qaJOOGSTamVih^c@B~&vGjwGNY<|*2M?I3txPg84yKQvYQf{r1<EanS~CvFBbfO0bK>bk`BHYHhdOre;MuLV>nqXvL5_L=PcHMJ!s5u{u#{rMPy_~vAR3H'
        '`tgrmy_y`3)$w$g{K>1ypYM*Vr)oWU-RRr-Ps8H4dJePaYJCdPfQxDF*lXrlGEc<*VtLrEqg8zG*@&iP;hbZav-5dT`21q@T<urYd>zhL`s%Di?YKWJem2{0'
        'PshF-2eSCTH`o8YdX>HIUUToY_Fm`Lm+vkwe$kFi>iu>TzUM`x_uBPdlL6vC1!QqL9JfzlKdTOh)x+i~Y>xLpUv(2r=)5Qm{-ihmgwJvlx`8a%+F{vaS-ZKf'
        '>MuraY)((J=kT~%#I>BA4xv6T`g!bPF`0+MaW>zcHuVcB^R(K{9;#im$fnsfLDs9fI<B^xUWV*qtePuCrf>`7_Gz~c$1q!N_p`;e4)yFQ{=FWV9mD%s`1xrS'
        'Ck~rMnC<r4=Vq>DwLaXe!uwrJ^G5GhqMxiPU1m(yt4*l(Q5E7Y`zAj>RrNlyFU~G^@<Z5!eRbyQO>x+sXU)dR@fa3A`#-0sw@=k-GizYZ<HS^SQQsVn`#5}@'
        '9Y5?s4E$-Fz$Wlz-r<Cw=*NigxLrqQ;&PrR3!i1zoi~YG;UR7=)8MIkKYLzn*Vh!|sT46c#g|N8N>L4;(KT$7WwlzzylNtGakUq}X7sdg{CxB7DxNln({8uj'
        'Uy`ZQpThBRdzL2qa8BKL5XFga(LBtmO+C9r=rHMRq<uI>Dca6YhxqRy8lLLaF||9+enzxaeQMVHWjFWRFK1!D-|mO5+^z`5F6ZfTy?S_Tmj8By_K&XifEeW5'
        '`Rs_>^e{YjhX?QQ=p7!u!{hhWH8q-}wttaxx<7oF{pDl4kRv}8QpyV#zevj4srLGZV)FpT5B`^b0vf4{XJg^xmoG%5;L(Zuu1oDY>_Yr2ZoOMowhz}q?QRzE'
        'a?JKps}76RA#Q_yF@B%D$zEr#>0Q)5yPnFO&W0}UdWU!?JHy-?x*B?prYD1jE;K-QhVJq7YMAFxXCr8A;IM(iMs)bXb1!2YF>u6)nix1@;D`|(F?gK8;|v~W'
        'gv}W|&fswdkH7HT%Zz0)W^snDhK^~}h>jZ3QG-Vf9yOw-kcX}(z`e{^7A!j~dn_xK8$ue%gh>dK5GEl^LYRcmF+|sWe=iG`9hN<o70ZxBFp1z$2__LtBA7%l'
        'iNhoglQ<kIhe;eJahSwo5|2qdCh<5_9+P-XqL@T6iDDAPB#J|&_atPLck0SJ-N|B@J45$|u7(aNQF$k$ypvJh372;=$~zh5os9BMMtLWrypvJhsVnbvC&S=~'
        'K_f=c#Gny_MvUl)5gljnID^L-QF8{5GkBcA;|(5f@OXpA8*%dnk2iSK-~qdzjPg!Kc_*X1Q&--HNd>Dr;p$Gfx)ZMMgsVH@>P}sCAIpSE2$K*dAxuJ;gfI!?'
        'P%$Q9Ov0FiF$rT5!6br1C747oiC_}JBo31}OyY2;942v?#9<PTNjxU;n8f2yc}(IliDDAPB#KEClPC@qsP1f3cQ!t}b64K!PIiX5H+01`IW(vHdkr><I~&EF'
        'yW$RXNJ9n<8!=-8hYg%|qtl(NhB?L&14oP{Y&SdI$=)zmLx%~~Zg;wqF^n@}<_sE#m&zHj@kVUCfde)@8-<;_!hSF3C<bc4r~#u!Y}BApBW4PN0}DIj!p^v`'
        'GcN3m3p?Y&&bY8MF6@j8JLAI6xUe%W?2HRL<HF9kurn^~j0-#C!p^v`GcN3m3p?Y&&bY8MF6@j8JLAI6xUe%W?2HRL<HF9kurn^~j0-#C!p^v`GcN3m3p?Y&'
        '&bY8MF6@j8JLAI6u&{q@KA9qMTtypEkflSSN21=(N$BeLo4FAMi4KV#iQ~oj$XDNKB;K8|jVj30A<-jI!KA=@M&2{>o{{&AyyrLIp~RtiL^3ixpnN#o@*$hj'
        'Kon%@km!-vu81oOEwhXY5y~m|IxuQe))$2qs)Z}dLcB`PhL9VC+_(?z0VUP}CDs8Y)&V6}Bj$JF4#s=e3plCfS?`Y<nzihXyKwo!kq)f{Uc&V*F&y#Th?d=-'
        'd}P)->4h`yt<}&7IZe=Mv^+bwK0CNTJGeqSxI{a+Mmw}fjMj*|CE}7Z&qYRM>4_zmfzfq=sEd(i`N-(%i;sg!r50HpgIx@bTGu!$z00XAh$z1F1Dn=Sr!Ee9'
        'a?TZ*<UFu3cG$q?y1_~&p-hULHTMH(LNNg=h|aD9I=c?&>^h*c>%eI77_J@MVBFha;=0w#@`80}h4z;e>V{UWFELWx`U#64T3r_~PL^L6FqhE<TW90i-BysP'
        'q@mHJXvS;xQ>GZ&pjZ%$1zI(@?-=eohWn1;zGJxW811`I?HAn>1~kCdK!fNdrZ0I`DcHpmQSZ#0^?q*+s5M}~w=vA)da}lCn`zEWxw|tH>;29e@YaA@0|p~o'
        '0cMMeEvohtiuh?B&kW77!aK=)ac8F1`wd317{yA0>r;v>pK>fut`rhwDa$)MZ%v@qfC1TlpmF8YpU;XSr&tcy>zx@}?-y&pTLWqh7>wQuq_?QNMdht5@D^43'
        'p(ih<>YNsZ%el-P`H`7gjA}8e#i$meS|L>&IkL_nvd$s&#N#&LtO0Kgs5M~Vl0`)p6<JhdQISPO78P4TWQ&R|Dz>QDqGF3mEGn^rC>E7iRANzyMdd6iXHhvT'
        'h|Z#N7L~K8yhY_LDsNGFD~R5r@)ng^RBBPFMWq&%T0sOy#`&i=!HwrtZ(zl_X<n3kzBwVf{nkRyjE%Qn9y(+)EqnJjxsJ^mKjP4|h#x&D)+Ei;moheMyejm3'
        '^Li`Uc`>$9g9W=zhU@otnpd3-T@2kBx;Jz+^fCYOar+D&ceFBNS+MM|?6Is!CQL$@gfIzV62c_+u{y3c^&9Y=zE)>L7ejZ3?hPH{fWTa2#<F19VcBDOO!DQf'
        '`f%OmJk^m*7uk>G_95z6mWwry<jW?W<|Da%nplox129MO{T^*)!ZKr7u<Wqxv8-6W<F1W>*S&}X`@4|Wy_nPeJkHR)F~1r*<_CeVjmXzV=xZbPwGsT<h<<H^'
        'zsB)@UT>@V8h^^V^t%p_@dj?+Amafs-rx+~8@gUHq8RJggZmY@>SX9_=wj&3(7mCnp^y33PsfkoI~1+VSQachEPE`s5gy8fNeGh=CLv5hn1t@WV|09k-?3_C'
        '#<F19VcBC@kxZC`FbQE2!X$)A?(^sJyHd?B$iio6<8e-mryfv`?OkF%pBPX1lfO9L#ahc!b0!s0&!xA_B{7{#jQhm6CdOZOhZD=k34TuScORw2yYsU$B~n)w'
        'zHrtXG%?}J4oSixN#x`0<2PmT(+_1CNhVZUxRO{ONw^~kce+pNt~`IMGJcRMT;?<KmOUrtlf<}BjB8^2Wq*8Pd3=K3C-{9LAAN$qdkl~l+4;LSj`KoummBM^'
        '34b)<k0$)lgg=^CFMV-6C~<sK;`l}nBFEz{G42!NnizlCKT7aZf}axnl;EcXKPC7%u|AyO=LA0|_&LGP34TfNOJaQ_!7mAZN$^X8-zE56g5M?9$0hh(g5M?h'
        'eS+U7_<e%kC)UR&_<e$36a1Rs*95;N_%*RU-TB)4ee_;$iMF}NYP*^3PyJRPtIh6ooE;u3_Dz?POtQs%PD@u+g`+BWQZGX+KY8Wi4Y9A4a$c0V(!8$AKt9NP'
        'Nrlu|R?W4n%1OUZNH?wX^QD%qbWW&}qI7wkXJPKV#4ET!!Bfz@cCuJ3L$#b|SuVlrVjgcY>R9-0(>7gk_Pv>9sa2f?KhG&nrnTgYWw8vbaYk3qbD7ukYB8@l'
        '%on0{h<8y^E{SVh6jax8n|U9eSK-Uv%!{0(^NS*n_c=n|mm%Ks_`38l9Lq%+KPN15svLzd&$(DoG|ft?xbX2s9(dCA_^3lSZ`au4oB#Oh@BZcYfBeJmzy0UG'
        'di(af|Nf`%e*5>|{^P%Y{ky+;`}XVq{MFaL{D*IU`M2Nv`d{C^{UXa8Me*N$^T+@CyUW|&zRmosjmAFgs?|Q!)7^*v&5-<X#9jt=jc8iRg<FQ)FSAfAvSpYn'
        'vn<PbsOj9~NVSR?PzRS4`Mk=jEM%2i_z()oDbKm&d@|}`Qq|S&I7p4EqUd!|W(##(7xAV)gdinn1!p=ZjTyHTpUtbRC~D_fVgkn`jFDOJyrM3b<CZz^vrFHS'
        '!6kmM6W!z2IRAR}w2GTC#IV)pCK94q?^EzTRE>Ije!7Y2x;=N7T77H+JKOGO)uvj1IIb46@IEX~ZBv$hBa`K6y`G&n=VBXEr+NspOX8os>96+ZgVW<;I{oP('
        '&Iel8TpGH-#wlT4?V{TAil-!85NGF~w>$sH$kp`WwBOEGm##xyw;b3B<=UBO@@GH!i!Wwh{AAE>>C$_v>0vbJ*>gEQnxNd8&*c44)GVnTLcX;_pVm03HU6ab'
        'N!Pw6povnVC(w&6fL?59^g>%B)ZA#?@5O4j^#7Xog~m*`wN15W`ZNb|tETVm{R_TW9h%zVR3oSBzWP4xoZ9!i*wm?KGj8qF4jB!eu0Y?n&C`8wCZE*Z=aMp;'
        'cvwAdkKJMT?H_*i&2N7F`Jcw>_IaD$anGI``pvS8ngenA@Nr@_8M+*_w;Xz^cDvQ)VHS_m)pB(^PnvtSAO9$R{SP%ye!K'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-mD~c{r49+aJqhEE6)wmNiCCS<0H3A(|{%W~`O%A<CdpCX78284*#6jD1PVlw_%CEH#g%yck*H!A#jAX6(yY-rMsX-}@f#ALn^r*L9rd?_7TOwJ4@RAf|<^'
        'K;FIUp}1>4!QMJLx>|vR5IiVnbQCY&CJttDL6HI$gF?NleWU$xk}Z%Nt5k5isg5K)ixts*S6$Pka7uI7ExBj>F2V(A;+|KqGf!_DY@$Z*++Pm~@s8on)=RVF'
        'VwTqirN`s?yyBLBv<;e4Kkly6Df2GT-@Q5`v|pKSZ*1+vqxOD{58H8fCZ&}iIlSmU1%v0HgC;w|@@FcGR1d>M__KF}2;SQ0a|zAx3lO3e19NlD<gOA^GqvQg'
        'huO<_vnb1!><1YocLR%<(4!LcBG!RKm19*6l31Jt_P6tymQqJFAQmknHVWWwo8k#Ce|-$>q8*GXzW+S|L;Mj0C%PWcXS=(aVEAnkl$q8~N|~_%3h1nFW>___'
        'q$1kwViD8RUl`ooDM$J->4@Q=ZlYV>F1?)M&6PB{&R_eSs#=sQi4rpcOYp?fSIo@3!7<A1jh*2vMz|89TniFl<0;;g^Io|~GtAP=X;y*f<JK$&H`z6)!Ao`o'
        'YB|BLSKceulas7eqzSF6UCc>VF6uIr=dr`x<VTbz+^W<Q=j0SIyvk|;qbn9>`5{8Qc?@U33kTWYDpcLPA+Bq}OJ<lgJLN$Fmb-xOB_Jrz!y|}tF~AA~hz=k?'
        'uA3#QOwDqeFQ?QG>0;s0GU;Z`lp5b+rrX8m`|3P~6Esu~52*VRj)AH_Dut^{D4@mr&CWyz+VP_u6B4~!w5o{4c>z#s-TZ*Wvb>-02fn9!MLPbJJDXQpRB#m9'
        'iTC&7OO^6ddA1~^=Hex6t-JLgx$N)^<Qpx|@h<#<imt92+KHs9c_=%h%qCdr*`eFB>nGosIUcRcgr(vv9Ba#k9t2XWtw^6?)!tpl&ngIhoDrLcS2rJcaO`zz'
        '*^CWTZDr@(j4L-3uRMU^G}vMeOOsj~bzm{WAsLDHU%xD6Qp63ym0esV&{-};@R~~izhfBA3lBi#1HD9aKSKd3fxn^CgrxF3p`<;q1YVPv=l-zYyv5{=Aq??c'
        '3-Iv7a$dYIW?l@diq!4N9K*scLSa-1?pds#B%Jg@N{HNlD^L0|R3<U;sy+<d9e7x1EcFxMbIua$2i8~opXhIknFU5*aQ89Mi4|i*&xx$3sGoJh9Tvt&TjRCo'
        'g@}iJS8a{ex+hm;E+6d3Hb#CmHsdG#Xf+g_UeWnA6u*fm01Qs6bx*GtNBAVEXf6p^IR5Rygp;VeHr^Q~zDmz{^R23zd9A1Kc)&>!uFsX9;oEKv=PqZITal1d'
        'k<`BNIAc;ti>sw0*dUWb7)xZZ2NgK^{G?;A?vyoXmg=j~J!R}Nd!Wzku(0~qdQ~yn?DZRJbi3m(Rdsiti@@ke^K1KYVJqn$460)EXD~RcYHlgNb+31c6^Z&e'
        '6Lvx~qbxw@JCM(5=L15Mz9r20qY15z7vMAC{6LEqE*4CmFpt3AJM9c~|DV11Ki!uuJ=lLI@v8qmHT-}8E$tKmq-cs>WdTrH5Wt7d>i=)|A6j&!VN>20F)ucj'
        'Fbigq6R%EY00Qh<$!}CQV1J`s_pyP-56KCUU8Dh459({5Qy2yURGR=RYyjr~z*#I1e(U{I;leJffa1-K+Ir>LcXt7gbkKy(EDS8)V-WWzaOm{HfavaWw3jv-'
        'h0}?sC$D2=zl^@rUV6gaQYjo7l-_(1iySY&$*)@%$FCv!bQbWjVRB6i%^Ti-a-*i_V!g*Vw`de?ltPyJ^}^cUMS5``+`CQS&~YHhL7VLQ53AJMCG&HU0(XAT'
        'rQKq*&#x_LY3@o7(Z~XM71!#Coq>iA2G?VeqIzB5@pDeDvNfXvl`r&sKG2<9KP*aKey8rE?sP@*J7tuuEr|5}e3%t<XVqu(l-3D?W@q++kor{_!Y>+mom&%&'
        ')b3u|SF_wGFS7pH>h`_HDH^%SoZ_)t_+{sf6sYRfJ>3zvy~y26$J?sE^>6GjLXjTlP`8?SHY{!Oc{zREPqTPt1@s1T_ol-6Q&fM`=PK-)hTXqMaI*Kvm-*=U'
        '8Ur4VL;O2Xv*}L16v*oj9Ox+@PmeJMbeoT_c`kG6M*XFE&GVlc+>yc0<`4s0tG=2+VU1(g-PbO!zb>9QUzlzXVHzQ-KbtF8bFMb>U1TsSyeZdqWESOr=dQ<I'
        'J{Qr&!LPpVjoFxd-w>^rpJ$pi6z=sg(O=6XMf!Dl=xRBgs+Gxo<SDy48rV3=C}P)9|2(w{P;`BGeKn@(*U;edd<DU~J0kxt8ac$klN&`FJnq&M!*fak6b=5`'
        '^t;Z$V)@H`P5E22xQq9;c>@jz3<cc`8_C@XU$w<wBp88$8|Ew@i^}1L*W_+;qQxm6*BX90Kk_qe4q+20io0`!bAG4<Y5feSbN*K;5bX<<hdJ^U3>v@s3bb*K'
        'z}Fm+X9A-2Q~8)-R+n4rDe;@rtT9QQWk1sOpMIgV(O1hgHx;C22PJ(MIC`gJ5WJ!YsHh^e8<7s^`$(vmBGdtuF2?Q}D_I_Xcly=fcY})RuQ3d3ReGB$hiqp-'
        'w{$8qvahhZLAK5EeQKNaqxcU}d~i*#ee$%ygdY)a;h;W!W#@`lu5#(SnYfS0_R4;rN>vUlrBKA-hWz{1YFJwb=WX+2jkjGR!_?k6p`O98hp2A@ohf(wl!>P@'
        '!cHRo`fi`xW+ZA?vnTwJlE1rYu2SKVyOU?BZLoTi|Hy1@HftWS<3}XDEd;_FJyD@sWINy2d2-_<8b1eQ0HjiQz#Pa&D(a+hy^P_f*s~ko`aPDw{_^ijHr!4K'
        'o63-VSF$x7<u!m(9Fik~KX-5zgl9-gC|UP;0N^~}TekuXzU&XS{fKR^;!Yyw^n0A$egy$#y8~s9oR-;bcsyXAY^qz)(P4`}7>n^(A->IKi4Ni7PHxMXyabXP'
        '0g|ha1ky@Dy*^eSc5>VL90Pz<4?T%6?9FC1rWS~F+X0?`NB(3uRJ31vD#FG-(QulO0;CQwtVlt@U-@}V0;yDMd?GlR$c&ZF0)xJ|e=rZb-~nF${sG892j}k>'
        '1%P`t09&p*HKG_FwOl7#5GCt@%6wYeIR5p*R;0S>q28;gM8%9|g2Sgyftu0s-rrYZ^+obj6@BD0GSjX<%kQZO{WvOnZN+~RvV1+s<H6y=l)C%uuB#J#pIM+7'
        '?J}7uKGsn?r>~|~x|*wcZ81vpw_7V_MCj<jq!5L5K9)%vH-VG>^QRfnGv<gDHka~zkHsxS(T)|SG+<z&XM^FyR$O?bHnABO3TPS*4`?dRK2oDP&eo|j8teCe'
        '&#3=DW-pe1pGcXz@9k2kwyKv$)wm>vc0@eXOIKlAFJ55irBXHM1nWMfB{D1_-P5`2VRGhrqM=)!@mSiA-ZEkIVlX2)(Qpt39MgK9+w5-2o<OcZRJQlkzTic#'
        'cJ(N!4Bw`o5fTb_uEnQZ(ZvL7?;38Z9PNU!>2V`dohlgEFD=+MTFp*^eRg%2d?j@~F(Mi+G&b)8C)THwGDnXnpcmm|35kQM>ZFn*&!$4iZ_h9qI0+n58IHxr'
        'a#w>2E4IhE6Lwn|FE|NC8sSRRV>rhRGm@nm(5x_PLaV9OJ1pZdCjl0g3fTL<<YS4-;^)maN|W>DA@OR2K48HgAFj0h<|_`hvAE+v8E=luder?K*(IPT691SW'
        'D~b{u-IM)t<%liziBV?B$vHEkKO>lvaBp5-;z@e~r?aessaQ6oi-aCfglON}NPykfW(%~=sqB;Fw@;Fh811s30)%ot4?^2xeX5*Y)<$;mvG0Ty!|w@Ousn=N'
        '|3X{7sozomORKDN|6UaW_}PEA$^sXrAgKi%C+8inMaeH_x(~{O#~TN*uyLdgh7%hk0UocD`cU;RLLKl(q5^a_{&Ta!X;m%20;7Gwn?1h6<%-7daTZeQS3MJv'
        '=?meP$_ybpPU~;h^@c}8T_)s`q|RuYr?LMENLrH4)!X^9(nGoYQr9K<dxL!-Qqj62i>O$+$h41SjtWjDtlI~OZz$D5wtr1k(~8OjiqWlU7&0dy$-FhZz;}3c'
        '>b##vNJbP9^(gc5VtdM=OED5(`{rG?&&Mg+!%dab?W;be?|w4BBoU+@<Zvxhb@7N|c8?0@A4I&#-@MGZ<x1;(H1We&{nXpe;0X*B<OG=<@jq6KSi~hQeXf+~'
        'lqhsCbf?hP0>mz<Ap}nxI%vKrh|@BUZ0&{INxE9wtq2M&(5;x3`xT8C^`u`DK;~e`#KXn(dKY5=WF~28UhFnztZ&gd;-R728pJ#;NxB%p>W7@5$=E_B1+|an'
        'grxW<E&Vti|G<?^aMh@_BK{}RzU{V2+i>5gvj;pwJxR9G2EI2|cO^+`oG_iV#10KA=uu%+et5PeMKutd98Vcc1m<YC!v)!5dW4WrF~TSEeSURFkA!ND#&LUi'
        'Nc^uPDM3*HR|DvzLxdCMkXO=D(mU}^30LKu`X-=kAAR$*koK7O`6S_w#rx=I0<t)2wN^%u$$3f|#&+Yw_}*6T9v=v_2Phfa-#;^Mfk6KT1R(j2'
    ),
    'solutions/I005/09_small_02.json': (
        'c-qaJO^+kVafa^#^dAO1&vG*&Gcv1u*2M?I3txPg84yKQvYQf{r1;T0GYcJTUo6Nr4CpEdwsr8uu;H^{`_E`Ueuk69BCA;SM&~S6fV~h#>^Gybo`}fIC|1wJ'
        'S3myIt5=i5u{xd(lRtSi`Saaz^;E4VuN!?k|7lztSI=?wT&+(r8CWwl61<e&1S!j4?8Wl1T_>w_?b(Q?WJ$a?E_h!!2^X8^YQL)H>v+D=S7#+@$Ng#Xv)O)o'
        'I`-u>VA4--u0OqcWnOomZSS-1eGb=;?=ByH(T+{({dN<-=S{fxnUtG51w=jtYH>Oow@-0Ds}6_N!{#Y&j$^p5x``%q&QIgYq&NSBv24$B6Wu%6VQay%?<Tpb'
        'zZkf&IX%su<Kt?P@;W;mVtvm4dF)~_na9I%Hs78$^$V-#X|<a@RJ&x646ci1y{fC@YP;#JmR*WfbBDwfZ-LxC?bh)aXUpw=w%FFOo;{^M*8{U-d_RjnKdsWl'
        'akGfC-G2Mr%(bl6hnrP=ze_8=(Ys9a7p}M6Dw(WTn^^77juCeYVDj@*Rqqq~B8_zGXz~y@abKOedQ%*>=UL5gaXiMw&;HLT>g`jt+RPf5^EfdTUDP*+<30@^'
        'XU7k_m;!$qE?^b-GVlF_pXkSc@VH$kXHq)Plf}=>b>~eISA0mDOEq|^-p`&_+x2yc@id4pjTGd9E2$_#{EV()n=Gr<I<2cF5*Jr{@oPp;`^L{V@2=u$b2#mG'
        '+x=xRb^230K5oy_WFOB<Hyui8;#)Kivuab%E)hCRdK+mUk4Z|l^V1>y{~;Nk>eVr~JI;P4v{ij-a{jWL`|X#rxZiL0_paRT2*xgF>vFw%cx=*tJ5KvYS9?I*'
        't-15rk+$jK{s_K5gzt~x`-3<g#oZ6@`qQ2l_``?UUp}6fQaW<VQaqV5NIG=*c8<ONp`i8-#@+qoKLL$`pE~1;(o)HVqw<f3=I>zS?x*kxXv{Jd_UEPIO<7ty'
        'IQ`#s+pLbenEpt|!0llH9Q0TF?t!9NN@vTd2nVu06ooNj(k3P8E&DnyR)@4j`wtE8%^UODyry?a`|MgVI-M2WD!Nm2dDkmQo$M9!fXqpuA%%t%8oJN`-79*4'
        'IxA6Qg@+X$R(M$9VTH#kJXVRDRd}qzV-+5&@HmCXDLhVzn^Sn)g=Z{d98qvY!4U;Vl(2~s9#MF_!s8Vlf8iO+PB9ln2b+toN5EKSEL$u)EDM%BmK#7C$b?A<'
        'lMp5$OhTB1aHtrEiZKae62>HqNf?t@Ok#1UEGDs-#9|VQNgO6|n8e{wIZWa(iNhp<Nd%J!CJ`Je!6br7JSOp&#A6bVNjwe}*xaPlcT(y*b@iP_vQx}O(LJVt'
        'kfgw%@=i*5C#AfTQr@X6??aiDn6ZMx3Jxnctl%)lu?mh=qGlBwtKhWToknti=1#$J3XW5v<`f*KM8_#SqVR~qBMOfwVH1T%aJIaH;}smQ;CKbcD`E5F+DW*$'
        '6E5zAi#y@sPPn)eF7DJ7_n}OfgfIzV62c^eNeGiL4i#e(#w3hM7?Ut2v6#f-P+3f3F^R<_7Lzzk;xLKBp>mkSVG@T)1d|9R5lkXDRDwwalXy(xF^R_{9+P++'
        'Dp1_HEAC^NherV`U){N@?PFOKbC1mfG)J|ayV_18*(v6t=w8ub#M(VhBiUkW3<EYfD|MZfZ|$rUc2){IcZHosvMA<W(J_uwaGZkUl=b8k9yfl@;I6I@two^`'
        'g+_1+MM<G3!I5zp<*urmk<3`OSjH^vrXSxE<%#gFhb5hHNoQQr8JBd%C7p3eXI#=5mvqJ@opDKLT+$hrbjBr}aY<)f(ixX@#wDF`NoQQr8JBd%C7p3eXI#=5'
        'mvqJ@opDKLT+$hrbjBr}aY<)f(ixX@#wDF`NoQQr8JBd%C7p3eXI#=5mvqJ@oncA;*nA~LA|r8FJ{!>?OF^O^Ury-mgzi4x%8lrdC`cS8=ObTzr-8^wwCHk&'
        'ECq?9qyHl#=NUQA$azN2Gjg8afG3ti^KN8ddO*wJfR@97dLb$8?LT&flRG1at`sD;2@*EOSs`znu}+FRn|1*QV{Pz-D{Zia*!~>}c}2)8LSBs{eL&0XfR@<-'
        'Ewe@pBXI}Azw5=Hybq@LpSw3>cySBwie3y0=6fUeX?GBKhijHXcLzs<E0Mbd-9?Gn!OZMnYIZO;JD8ju%+3y_hf#L8OHOjTpwg7=NQz$ExR)5uWyz-Cq72ri'
        'EZiBjo>(rdFT5w8rYo$yvuXXZrMI5SV8qh-_qumBt(RU>CW2*l!Ytt)D7UY;x3AKm7#j*QE?DtB8$tmA=|d;j0i9q6bb=kw33gzVIfjXY`-*$}im6LokV5$0'
        'szoQdWzQGZklb5c({~QmC4HP?Z|{v--<<2^kH`(ClIw}q%OFvCZ*)ze^?|M_WFDZSU=R!jN*mmD40j#FUB__OG2C^Gc3rIY3;2fNHqh{SJ9VWuREjrT_@W${'
        'S?zkK4Tv`2wE+cw9K+kd<>85nbU2r#m-B`%Ls^dOoHl`I16~_YAlt7fu9&hZJ&TkH$vZbPv)c7e8xU>4YXb_S)mDMkBHVs~5t^p+wkXB2p(2HOWG346UK>yt'
        'oyO=iMyG|;X;kgko8YD#Oj(8^uon(~WTr5R#wZ%2XpEwzU9`xxUwuTTfzSCcWeBOZl*5(gHAt^PdJWQRkk>aJR8E~CcP_h@$&w%0!AO#JE}^#|w*jjSIBh_*'
        '0j~`xxTH~$MnxJGX;h?9kw(Q@5Lu&QjfyoY)~HycvKp1uf@n1=t5I2v%4$?jqjDOR(}L(UDyLC7jY>2s(WpeD5-o_LQHe(7H7c)Bd5y|zR9*`rI5N(Exf48z'
        'UiAi+iKk-3JE8RWUU1-{+2ut9*=f;x;4yw^W|g~K-cA^vQdba17dJk+^Rqy3K0S|^^jz8fW$~+(S8jnFC&lscbLUlOMYoFX6kQbEEBcWC__%!r??76av23yI'
        'uq;^iNG41|n1nD1VG_b5<5(S6oB9p-OFga5if$F%DY_^+!~uc1$c$x+Wrt<K@{r`qUG?F*$$9Dr@@0=ti-F8owilTOa{GeO4rIAl^FVH2u*yIVh<m(8TbZ!T'
        'ShiSpSQadMERVQrCE#^0;=rDVL9CUS*S(;Fc|_4iVXu|A*Gk}PCGxcr`dW#7tpvYTqF*cFuW|gJ*W0ST#=i)i!`A^)E?`A(94NtnQ!WriZ#*b^OX50!T^Og}'
        's*|F#qFY6GiY|)o6@AFRemZ^xzqV*)#<In-!?IwxA@l>8FbQE2!X$)A2$Rt0*GR`l_-m|IW-MDQJ1h&9J(3BN5GEl^LYRaw$$0%-{#jS^&wAl2wc$8;X-%XV'
        '+stGxGcK9&oHOCY@o}Js<M#TFH;79Q)g^lgfeO;>U1mPXjQh;^%l>p<nO#U<5{xO+mxc7K?!0DiGxNF3xMaqCX8dJ;Y-TaqO#ZsB-a?kGHO2Y&fTi(;W-pof'
        'd}jP*e_X~Nm+{AC^5ru8-B<WveL><xOd*9cg=YV<Ka%lBGX6-$AIYpg$>gJZ2Oz?QO@De}NjunLd!O;gXZ-OQe|*ND+iL@&!ig=6cSI!x?Y!|X=7%zeIeHyA'
        '9JiTqml>DLxX+Bg>>p+LDZ@`0e#-DuhMzM0oXHPo_&LMR8Gg?2bB5n$_-!UXHp6c-{5HdHGyE>Y?=t)@lOLDicNu<{;g<}*WcVe+FPZ#EhF>!LKEv-b{653)'
        'GyFc2pYD9^{bTiBQ;fDN$!fcq?N9w4CacZvbetU?E0(6c%Ca`qf{SG>Qk2W|v0hd-aGb{?+KQJ|Q7=MpOAc;P&%Lpcd~N2IIeiS)O!^H@x@n!vm%enRbCxPw'
        'lrGf4#Ca+m!C4n63Pm4kXBUfQtd?_=>V6czm^&kN;lpj(rnAq!H?v*(sy0#Pfzo8Ywqda>mN7m4Qgrn^*m*s#7V|o}u&}<4#*!_U#I;`(RM+-4^FBVW;+MUd'
        '7lCcPTol1bx=5sq>7h*OGF51|T$EyI5vXz$<2-P&pk!)Fs<@E!Aw-^Z%}MIm&D(V(`Q|_W`n!Mq-5-AcyKn#Luin1>?tlLAyMO+>Z~x&xzW$fLdHeS3|N8aU'
        'zx?}efBCoH{N~@@zWu@&M@jtm-~Qphe|5R+?OP+WHX8f5t5*A1Pj?^wm?8P$h`klqb<k-k7j7AYEKMvHW*O(6*)Gd@tchJ<@2j)|>X;t*!n_KViKcQ3iLtPO'
        'Lg13aWYB!2s;k}cZfR5%C9jLpEWG17Jy81?qiwzl8b2qWR@~BxnOEs)yLQ6XmsMJXDKZP5S5$UO<Fq;NvrEI3yIcHVC%U(>Y5w)<X_Yo(Oku0f9VV<dz3;^P'
        'ST*YH1?eU&*X_AO*6L#u*x7bJt2Wj8!*R8k#rJV>YP-qwJFqNI>-FrsITzcsbgG9qyDa>(H~nmXes_9YOs79Rr1?P4ol7Sg*zqN<t6friUeS~b&*V&5mg%vP'
        'Z|yi9PW$bAb!nH>wfTW9T&^vZCV%#mzxZPI#ZT_~L|yuaHO-gqnhjl!k0vO$t~qqqz67;-YKM?>?a-&Sd}@t9sqxdb2?}Wcl<8*lV)LRGTQR-RkO{SA8a9W~'
        '8b$rT=6#{1)GfEU#!{c=AZ{}Cy}f_I7p=EcJDh7lb=_Fsrx8_q&5P}*dN#wRRPB(`n(7MleH&DbgEM)l7m%@c=fftQR*&0bcN%{C`(J<a+uwZtr^d+V?eb20'
        '_S}_lW(+ka;`HI;L~BWOIcaZe=&9Q6R-1=eI!{;2)$KfK9@>8Vqx8T31=10uQU'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-mD~dpy(o|97|KQmkmnJxz{;Ne!d1T>9E2w-CxLQ%J%va(B!z_r%;bw<76=+=kR~%WXpCu3QeWG55KAKYf3f$M5&Y^YwV`{eHeKd%oV=`z@OY0vQ!dd+{7T'
        'c!>ADbKm*mMU4wy{=Pn38RMfq((T6urZ`-|f<_~v0|ATC&Zvt#XKh?~*SJe(E^F?soT{vQSAIC>T%#UkxZrDgVBMtUAl-YgwpgZP5YC>HWlkXIyE7Z=RrH;e'
        'iduu_-I=$WJ9n$-q3q?+r9=8|U6W5iZQpFS?TEp_`rP<q#KF?!cO%XQdoofED+G?j-3I0Im>fHDe~EV_XqO)z)k<&qI&wXAz_>-r9z?jt!175(MYSuDTpn;&'
        '50~#t^Cz40pi-?(aBkXIu$=`MWrOuseZz>OeXWR!x?4g55C?z^0PA1%W)VtyAs{r70LOvt)WCU7Yd4KriZr3YU|cqB3YSfV_HvV>bZGoS6E?#D<!WbW=8!SY'
        'tr{z(TBpPJY3Bx(g?NOz+805$zBN_vB1kq=0rBaTky})xKnnq}7`{ifyT}yR%;m0<WkZ6wJjm0W3g8ZCdnik>Pz5Dd*dvL>&-O_2a%1ocQz~kFu#$;m{TcOg'
        'g(?Bh-mPZT%NO>HoZ+^3F36LA!=%L$0wS1W@#;71fh<M9o(><k1s=+i!??(|Cn9DACzvZ9V`ad3@)?GP6yJaG>6OGrl)|WtyfPR+z&sByVL*+4K%VR#!xl^P'
        '%qIpH)1LC8R>MPS7XxSVj&e75*o*K3CMxRE)D1q^cX!=q0utRgaC(9vPH6}SHWLBw**~@b>z#)Zu4H?Pm}%sAMiuA$fTp=z9uPLu$nzw}%$*fk^l`s^CgG%;'
        '+;bj^X?e@Zv|c9}V+hG5R}stcx+YIECAEA^0b8h$iy<cj(r9hPiqFNPXH2rc8s9iulLAh_8{K$RB9!J;Uv9dcZv_q4t~wT=gt`p@a>3KizltngFwZkx7`-=8'
        'xjFk4`GShQz!&RBh2|bLI)3XisTWl^wd@%tdBgpGj=@p>zOK_k`I$!n81*EcihEC;va2havI{PR{?{=eDX2cHvj&bqqeKy~7h4E`1_1E+zcfC*YsyDbs31oL'
        'xd;R4Bv7eC$kw-uShh>Kyd#$Nq8^|I7`5uY))mUP7W;kf*iQeqxEBn_8xQ214bGKOmX;HaWvFKBr4AZA7>)gzoh#!ZEe9tpO3v~gVSduf8f?qpZSMGPrahmc'
        'M;UA@bj4g2n_o{Ji`F<{mO27c8p`7*$LRcw>0(NrX0-)@iK@MkG}1kV=}^B5V3d7@{Bxg=5nWkD<PuX7`BvOVJnl&m^!q)2Ksj=;kg%6C89r=$gC7uD$L(EQ'
        '@q5LhBjWJWj8f=A_!oha<TV>vlN)2r44#BlW<?RyN6d@Y%&!(hF%`f_op-)Pd<Fw|0s7z*Xi$c@k@&iaqzP{9^jU}TZuxj~6I?Oyz3~>{-cQJ@7_o8@)I1W)'
        'YO1JDbm^daK?ydC03d+ka6r#UT8EIAlkgQQNnkG8U_Dg{0G0r>07U0V8i`gLw(1W2H`R*<ePa(qi)yRKNiPCF=vh)!5bgI^0o5}Fe@`&j%1-2e=cB6u0j2>0'
        'VAxZ!^w&kOUd00dAb@a&pZQS=XaZ5W6F=%ZwzFGZHGidKddyottl=dd7Ua;UWgcBO8j_ENbdL|SgZS~#t?5lw?(n^@Ba%DoVfsuOjNDMEzLw3|RVV<08?;1b'
        '5YY9${JW60@nKcxDo#i~2GTk{tZP7LF73n;bLiv4lD_E-)^hX{kql+u+Kt9Y#@KQV9pt&Z6wKRGQ#CIFb9Z*;%P93ut{pAfmV6baF9z%RCbMMw0_Gl?VcD)0'
        'dccI^L)<2VocZ)NH&8A9&dtpJ{^2oX2-`zOi(Sp$=hMjfwlJ6_Lb<b3cHRGd`)F1AKS7kZ2gw^t^NcY4s^K?b`o4#=oDiqH6Ti*S*2dn3e^QvffpgWZec7(%'
        'Hz&ECMXV#fpF0dba3~Ql!5*|*@Z44>^<nHEm3vf8?PJ2b1x!E(YPwust$%F!eskx9a1&WoBRbe$iuZUU9$e%GTRU(q*l6Opa(TI1Dinkw4(;-!xSZl)S)pIN'
        'bnGBq`ipn89QQTcs{@*Blj^G7A^rM`c*Tu-ZC;d-?)6s{Nq0A0w?boo!Sy%4HLNdDo_b{W<uNzj3{`eR)LvGd2y>?g(rv5StM%jl**LJN+EUnw$5=L*?5EGG'
        'U00-^j%N?g(!M=q5O1!3)@FM(m*6K|gTHw!azf~%u+0tPTm0k*yQ$RGxvw^-H%xyLUk@x6*}V)8p3s!w3gx#7pY&4n`1$rv73tgR2_0;oB{tj}g@|b7zTFUZ'
        '|NUeQ#mTXtmU3mg$z!G9m(KA?dSnDI->r(UH$RNm;;KbuYH~N^x75l;gTD%F(>nZlhc3M3kMPy<<=RI0bGPW^sB+N<$GBLPbD|MUZ85G!QT)yA&7S1L7fi?3'
        'unWXXSH^tA=ppGRnjD$_9zL}&1QCHu-GrZ#Awc92r}Kj$3W(D(p%6vDCqk4E+2yD~=<2uouA12++H8A$ME=Og%`3Yw2O`4wxT`_7!ry+HsK3~5Bq=fP*N45G'
        '^U*a!+AfZrkNRv+H|3FAD6hLaS>T3zVa)5%-%bJG$kx-gy)!n#H5(&2m$P#nI@$uR>e}8KiPWsR&};IvOcAW|GJRTw9H^=H$!~!)vt@N@-HkwML&pXEVx>>l'
        'B>_RBEWtD0l^XGz{i#(YCI)AyrmOvmxRT45Qd7S?VT@l*`ZOoJtCO`t3DLY#`)52=R>#c2^_H)@O}HH;URfo)&V3LQ*M9j2&^f0QtU*ryc8&E$rZM3$(KWP5'
        'q;Uc@Z}fRko}hzXNLyQhI4rvn{<@BiYkv=P@>e%Hu37XCgHsc&s_3}8P4Jw>G|!}Tm4}pbmOpFIaR&OO)#=k>Dfow)djopQ{eqvubS8eek><sBI$0(w?=EL6'
        ')P`%Ke1O_xqG7kKeU{v|qmzpBg!?Rhx)FS6=i2-wbWi0|q<0J7_xdFOiI>i`g<AdH39jn_J~#mTgGRDo+e<GWYU=3>0g61&6K3Kz00*D@uhdbhSV-pR?;^oK'
        'ktHDGFgkAQS!X9W`Tq4V*7%llQ>DlAeC6z*v~-(+c+UZSC1j~+j|r>oc#W>kN13^EgVbU6@tFsFPO-4&#`NVta;exFhtsuuogCfAznW|rGadF~$jaIS(V{0E'
        '!Hj_oG)g%2!v^<~!2XsP%N|`7nXxj#4?*P7NLE^%END_kM({&z(iZP@z^b1d$`Mg{z^Q6J{3l@N!N*t{0q$bdDuGV_e6E!j?GISCg(YBrSZIBwJloYs`lG=3'
        '|Gm0^8}EFQ@}%?OUVX^JCuN;KB?h9P;;MhjtH|JT{!YUb6RzQN%n_*yujq;8bqwP*GuE8BM8`RtUfClmRL1H%mNf?f{@^o}lMnZ&dk&{&3}x5sG<(hzd<^tv'
        'rC<{Ai`z;WiH3J5DSyC8`)G8xOW~i(_kJekz?_NVobi^_Psmn`0=|YIF;u5-ak7Aqx%nJQsKpqyHiW^2CYH6Z;J(>qV5KjT_ROSw$M&&Xbn%_(JQk_gZaNR@'
        'JqbJCC_y)26tmC-9HS7h){I;hdi#=@>j&NG05i)Elcv=;MhXi}s{hP8?ciR?JB>NxvuwESA5W16Jx2Hs0t=o#fpUANdhqb=!3O3ek)PvEzI9+a*xE3S2}HNG'
        '>P{zrM!#*<?Tod%J=Y4(v=jWGnywrjl%}dxE17MY4)99MqFX0TU%M;x@H1m<uk9I<;<MW$S!#;=hJ-tA(x$kl!E(gz4)`&rEZ8yP)-p$INcNL4L=bUg7KxLR'
        'jQddc0Njcy>{#7&Tz53h95MuE^q<GBp6Wf|CRK*QC3nJz`|Tlj;-Y*V{lUa}`$8xpp|EI*Gb|uP_x4_)h2*`B1+H2V;047G-~?**wFvNt&h!X84B6^wZVo@('
        '+L|PCYUucjj9)%wza|1xiMeR9r5hZi_8~9kq>4H+F}c$-W=-pQ&c3_7_B{yC%9knng5Q43K-Q*|(OQpvYH2iwN|>3BS^KC6QWIy!oJ?pQbBv$-#CZz0cNmHN'
        'o3*kdq^^7g%v`+*a6%O`&P~K(^9i=dM6uZ5x(3qZj7bo3XLI2yREg+lQej7tJ-qg?8o{Q*uUMsS%e^xtirXt4JPZonh}28M=5HTE?gUDiLooy?Y6|NWViw-%'
        '$UN;D(j6d!7X2h4s~+TFl@NqX{3u98&7@-wcwi@~jb(Qg!QynZ-{8x`<&n{prMuO{XITxE@8{)8#k(X5u6eF@TBD&Dq5ze<Z1<m$p@&Ns-niW_+x^x_B_#J{'
        ')mJtSYR)MEtsL)?a8Bx<v22UM9z?y%z|!@f9PdheyN9xOG<^y5`d-3bNe_@AKj!2Sb>z-`YIRn_^Y;mFb>zQXwnpyUt=Cq3w=Jx9F5_{p!%<{njPpwAqQu&F'
        'xs1m)PL%(|1b<+F)DXT{(Cm@!?s2QI`g|#>-W@+=Fz5O)d!?}>YT_~guX)S@ceWAW+ynG{frR=#wgw`-Vonz1?>y8wAsOx%-LEi>_Dp2~O%cSqMx7<8Pgz;b'
        '2OH{#f?QmOhrC>|%0^oi5nNpV2H-{mN&'
    ),
    'solutions/I006/10_small_03.json': (
        'c-qaJOOGSTamVih^c@B~&vG*&BO<GO*2M?I3txPg84yKQvYQf{r1+SfnS~CvFBbfO0bK>bk`BHYHhdOre;MuLV>qi=#VS@sboF8l*p1yD_CKStei@OEs3e(R'
        '{rE?(Ud>MD;(R&H{^Zr{&kyI#Q?Z@BuJ!%$r*U=OypN0b#r6`Dfp>F3&mvilxgce7wLI;&$tqo28M%2*Oqt`1U7n#xWAwf_Zi?kLR(JZUQj&H)URFO_9QT)V'
        'Urq%s{q?5(>(wjwx_j+=uch}ov@hRXU;Lseo0Z4?E`HCOpm9U$y@uXvehJ9xaysvy;&D-&PMe3_Q{0`$Kwotg&7cZOjX&$vKSN#im0WxDPA1)&by>PfTJ;x$'
        'X6!Cci}&$yvr4gCTu!k}mq1l^wU{mA>AYC(FT3)YF7vcGEFOwO-CtbWLAIN+IB)j5UJp4WU)6U=O!4N({nKF^&vCKd9~Y~A8Oy~}`n?^Po#Tf^{P|^*DvrBV'
        'TpW)3_jO(CVtcw-#Se$n&1=1jM8C6&?|Q~;yV=F!STzi=>wUAIUyAaW*jK5f>pQcDxQoZ4;_6j#+E=x@Vdr>^tDpU!Q<VFsVzXP+FjYAqWS!S{r}HrtpBLwk'
        'hnO6H8FpY3_*(CMg)eN!fbhKErpBajR+YuiTs!h+i7P&&!DSje6(1JwH~Ved#c=L(^m*_(ct^;=$IqZ0)U$Q5*`|I~d*a&Ep8x97%du|fn|G~v*_|$j!~S^f'
        'Or8D|&yV{`njK@+b<;$YD!zI1v?zAv;_9K(tT&L3@tmY&yS$vzzo%q)DL3b-(NVQCp>4`b9rNd#dE9@wh{xmpc;A%U9hI`{e7fFl9v<uP-=@(1)YVK7cYUs!'
        'JJK*c-A}vs6Yu@hn<n4xk9YlwsxJNTaq*XrRg^<M=R5>)<a`Jj-)64YKNQX1!O-1baQ7GA{S{t-O^)Vig=7f{TO?;0%((Bmu3g4MOuy35yRFLh<a)Pu*8#jv'
        'v%RiW#?|JOhCzQZ{@~uY*X}jEOWJ4ctla5n=-$xD(Am(%(8IglBGJlV;DCVx1`b?t#<CdZLDkXl8X7og;Gp3hG<Z<=jyG_;;WcmIcmu~9I9|sg1BVP8GQ36x'
        '4jDM4<FJ9l1`ZoIY<P_g95y<S7(8O|h`}QUj~H$fl?U1>U@W69dtD}7W?dFtt_fivgH8fE3FsuClYmYFT33R0+>d3i%cRS!%c9FFiPuTI?kca7c%8)SBwi;W'
        'orH7}(p^P53F#!Hldw+0Itl9}th<VJ64psXClQ@QbP~}?M0b^pNx)d&!C2p+Ti;<MlVQ&KT}78wMle{k#T|^r9lFI`(Z$e%s-xjEG<eY9L4yYk9yEBo!Q&0T'
        'd4tCrJk5BAk*wp8fkOrk8Ezv3hYa_S!NUd*8$4|Au;Df~cv$bvV&I5@BL<EbIAXX>#)~KDt2^kcJLs!B=&L*Et2^kcJ9Ml2PzId@bP~`>Kqmp61auPAU4=Rc'
        '>LjR>piY81iPuTI?kca7c%8)SBwi;WorH7}(p^P53F#!Hldw+0Itl9}th<VJ64psXClQ@QbP~}?M0b_4x?{Jxk7XQA1!z3Gqp`T7@$8QJ>W<y&J~G#qcQlrF'
        'G?sVlmUkG*Dh=o!)7EzE)^<0~`#;3lz>18k+0bh?o)d&D%e*)UE(pcXfCh#tt=Hq*F8tH=Hd6zPD$seg2YobB0qjx%7|HmuW|Pqc$lxPA)@0zZ?mjj;q%voq'
        'kr!Z>7mVeg`9zG4r_35?WCdts1=wW;V_EYI=o5#U6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-CK'
        'pq>?=o)w^;6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-CKpq>?=o)w^;6`-0Ge5#*oH4!y&_^e-xq*<~i%J_27?he}B$3wXmNfTKUhr#)T'
        'ZQEfWq9%^!*IFgblr>S5>y_4{)_T-hk6P<dYdyYEwlq%l4$Hvwr1giB)*nu{{*c7r+aJsTvh2=?v@2N?ul)mr=MqGuNviH^3pblgdUx&FfYvI|S_N9G#-2WD'
        '{p_Umvy;}(YB7w&gX;c6&;QW*p#HhHLiJjIa}Vbt;l7Z%iU%cZmUJ-*a9^S|3DhQO&OfN$KdA0MsQy2w0XV1;IA|e2EdtmDfFRETWG=__OR)Q-zzKW)mt?|}'
        '0ebc#l-(IMZAob@1oX)$%OR8e&ZcQuHFSg+2}x28OySO`X(&6NBc?GCP*@P|Y^H_}c0uEu)0oYwG&|%H`t^Y36D5M$M0L_8s*^TRowSMSgj(=Wjh#Atus3{2'
        'ZqZ9kC6arq1|6JZXv61yPWM)A{Bp{uiXRB1(6~WeZ3Kx@;WdJ}clo_h8$rHBkSptZBT-wVwI0;gYjILX8mc1=)scqkNJDj`p*GTDaa^gp54VDvPr^JT*9g0e'
        'Q^(9;Wah2w$tqy0K&%1-e(b|rfwv0CDyXSEr7`b0&m9tntXsowW@24$Frww)=HVk`b4+ecU9g(aglJ?&*7a-^v>O)A0aC~zgf#g;_2`ZxTLar$*zLZBpZg4}'
        'frnU4#UUuQw>uY=SF<#@T<S?73otTc>t13N7}(82O-R$N4{0nTJK@xGM`qW~J<mes(h`wc!a;2USv`p?XtJQmf@aItZ1r!psMzW)Y*95&LWFZ5_KvbV6AF~`'
        'z)mbku^`2Q6bn);pNj4}u%<6<7vxsptpc(N*eVdKz`zBI3M?wHsKBBEiwZ0%w48_*6<SniQK3bJ7L~WCyyZl1QF)8XTU6enB8!SFDzcnN78O}kWKpq2#TFG?'
        'RBSnsEh@IC#G(?5N-Qd|sKj!jGG$bs7F9CTR<B_(gn5<kh^NdEvGCCBx)I@E?jaX<&5JTOGV{h=t}7x#%3m>EcU=+3mtV6HfqBjzB`sr|G7=bCiE$IX>0mT{'
        'oS?Qk8oD=hGITa{G4vt-`EmbV*#v21)Mc;Bq|2<!qRF6>fKCEB3FsuClZ<_J-t5XZ%14759Sz+ZIvF|}x{9MX<|?BudtD}7W?deVe0eB7D#N^y8^GN4esUNX'
        'HJgpx-|2DP7FuJ~?7Z?oZs@b#4IqPjU{yB;=kD$nLnFBwA*QKF9OY>q@KAjhKn8|EYb@wK7ze45QJ1|glP<F^i!P72OCxyYUG(TKdag@WTRSwaZ$s9PP51tA'
        'Yo$ie!O)D2o4g=ur4hE$h+Am{t~4T78lfwV*p)``N+Wuu9=`Y6eNndI%e#@$>R{NTp<l!0=KU?#towFTYevT9Z0JpZCTi6iHx5p#gQ26LdqXEfXG0f5AM$UX'
        '&YzTbR~i|0+3PatGV8KjAGYsh&`Cfi0i6VN63|It^lsPrQGK_qkx`euE|V^^E{i6EP69d!=p>+%fKD>*Ki6-G)n5%(HwcI2%BFjUfMnVGiTY@woF~es+7q5F'
        'ANzV(?kCD=qP*qz<QO2!t4E0RJkc#;!wY1h!si==69McV@<R}olo$a7z?>{|ny8K^%A4Iu&!PIFdG(d^Oma-iBU@KI-#|anz}}7}bM;0+UTw4H5ZJ!wZ7Tt)'
        'cQO&k*FlooH(p2fJi#Cn<<GaV+ja;knFyFso}N1M#AVsH8=UA#IA>x6&g+kFv2}@`K;VgTnJ9n0i98WTo*0-s!Os&NmnZnUZ4OH5yh{m#=kz~jMhIl0Ju=ZA'
        'nP`tpv_~f5CC|nKCMJGuhjm!)C(3D}oF~d<qWt;x!2~}{@WTW@Oz^`5KTPoBM0{|9A1C;6f*&XNaf07Z@cW7Q_z8YL!S5&d{RBTv@Y4i8O~i*L_-TTlCir=R'
        'pC|Zvf}bbi!xQ{G!7mg1GQlqs{4&8W6Y=Th*WP#dd*^X92cm5DyT$R+KR#u%J6z6-(_?{LpX`#kq5$z2-3sy$y(`PC%$IBMg>d2WweTuZSpb2TP%QJ{mwvT$'
        '1!uCNay{#xt<qIXyj)98Igy9LXE}v3xVR+tfjmWs3{gT!ezjW1V!d=O_{g$arnI%pB;2a4PZB!zYW8a>N*8$<AXO%%536;yjwq={DwhebTo$WkiE+8|QpRd`'
        'BwquTvdW+={jKI>e7}ib_G(@Q^yPY0ZJ4KvnDdxr#AVKmv|i=xVHKbth;f;6q!lDnmqURWrxzjOtUDK_j9tCmVJP4H$6tT<FTeleAAbMsKmXO+x8MEuKYjPx'
        'zyJ0h|NZOV{mt9AU;pQ?zW(JueEZA4{pQ#I`u6P?F69A9{I}oy@xT7=dfD5zju(wLj`2`zj<K8{KK^gI<cA~ndSG{WPeZw)bqu_AF<ZHHTneIJ=gU}DpCU-P'
        'dXaiS8Odc~S%ktxSI~-M%zS_lFvl<(ocmIg#o>I{HBwJbt<G|{62dZNu@YnS)jJ{RWC@ab+}g8S7B0)ml(Txti_{5|XI8i@An&@yWmk=}>sc>%xA?)0=(d+r'
        '{oBpcCJn}z+*Y3Iw`5%J`S}=&TD^U0V3)e<zB-X>^Qm_1Vt-r|yJGwCyjd;chq$^l2if!we_3C)+eI}vSNqg;iifzkcKoU}{b+xFH+x)7=RZBA`jq2-u7}{L'
        'ht0%oaY$;fRWMJ(B+HPhoiG%4OKBf2$Nh41J*lZXVMskarajGR_Gdr&i!T;m{N(P4s_S`W^|?=X=Nw(9kJ>4>1AE}^h!^dIsisJ4TvPP2)215Z7o9oP9tNYF'
        'JT-BU(zE9#J$nk&GiO0*CqfMm(6P>_`hU&)%xPA)*iM~k^|A))=UaX6)<4r0>sYI%c<S`4c3^#<Gq9R#o;?YxXEQtxt0^*0#cF}R@7Y*m=geMoB+|9Z?9y!Y'
        'xIcHZ;kSSI)i=NS_2+-;oP6GN?=)tsQxF%<K|LeRA3n{jlbNnF?X3?z6^FxS_pnIw>1MsT%_nuz_TwL=|NaM|-@&&'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-l=?XIN9q77Z9Q^cDeWh9X5SC{K_UsX=ln2~Ck2iJ<f*Ep$Q+D1rilN{fPYM0!UALKTpzgwRB!N$&yP@xCAL{@C-KnX~qqJ!{SP&AuEDf#_t-I?<kacsaV-'
        'x?rwfmz8mP?Cu6i&KPnNtt*LMXZ4^6rL9<Ny_1ORDf$Z^p=7>j7yfMumg(}GdF%Ik^1QG9$<}~5hUt8?s?V{Ac`ml7=yZ4X<+IR}+4-}OfS{v|<8@#mCaXD='
        'N{X32D-GUmU{wpIZf+i}$Ang{e^*%JJNz88^0Fm}x>K__9Wp8Sy`|-l6$X)@gNCER6T*yI*?6El5Jfuv@boZODw(7wB*`}OoQu}#xt!?vV?G4iOe!KN?M>J{'
        '=ai6Wu)>vd1kDtYPn^1998pE;_`GEG_P`unJ`U{y1`ex~t3ddQ)?Sqt&A%EIYnj`VBw=bG>M!U7Gs?F>dfaIe(zxRjdmv%zqm3_G79h+q-A8V~SO3S!dRIX6'
        'cS?~u(W5GHrnFed=#2~=eP(PP(!;E}!|J|u`MKyY<NL5d$r%U_ofz%T6UXo{llwx6O+D2fjw&$nS2l2dZVtpy@2!ZsG_zKi1@AeU07E`D$AxYMF<P=QtW{bX'
        'oPWg~K*#{WlJuMW+z;%qRVSn_eW)I0=>@LMC4g$cN!4v%HNz}kG1I&XGGWV3%@bCa?oR-<P{NU{ZjLPA+ABI?maia#KVFA}YAOK$t?(Mz7(zQ@ECGZ!P{ehB'
        'wF6+(O-e0u_`4lJtR=IEDywXEYKE14ysL$ev%rJ;TXG?W6-DdnqpA0z5koI|kWeB&eKWr`Cw=n-CLD}um4WzwOLt&SBFYbelM0`{jfM6T#@Hq6Is4fpEtHsr'
        'r}Z8r#By~Z-u;Iw*0hsL_)7w-Ff&0jO?{*2W>l=OG2}%8GARWc3vIK58NW+Y6i$(aoJu^U6HY0QLfY!{32Waigc(<vU1X=+FolGSeq@tJFxV=y6+|itr+gp)'
        'xxBH1E6zjGd-l_s0a}_$LP&3v1V<+!0ldEFr`4t;n>e#H5iI`BOFl`$iVnCBQD8rNX8PYfU?5;WwK=tlMLt=l3w^Tw2AH~lgq8xAMk*FpW+g4^FP0Du_LB#Y'
        'P7)mC(O-bc=dd<%a&}Cj3}y-7fp*#db1txL6HA0-07xkil%$#TUqJ4{IYQgTcCwTiC!y^Q%%~Q)UuG3TpKf?EaFFk~buHy|&>(a)mvqHye(Xr?StH$gmdxao'
        'L~9m+nGMpd&v9xok(@rP_4XXbZVfrQoJh_XF8k$!{5`NVzS;)Swi{Hxt%E;i(87z`ssHG8(@_)-lrF7NyD5ym?upm6ff?Ib{)PD1w0YkwTHD**Y!h8Wa_`vs'
        '5+D5-8YmBwEu`x<7OjpviBtIQ$?>+kiiyzni#Ha^UE0eo$>6WyyV?sqFrlSCDM_+X)G04|E02hC6)<4SxmaS5l-3ciE(3Muc8x}q)8{cGltbBdh!fZmG2y6E'
        'b-c~Kb407zQ;w8qh;?&5ghShxAZ+~Wc|zCBdT*k{N4@ISm%$ttb%=xVNi*G7!XrJgLZ9p%weXMLGH?W)y;?>=gE>YMz<#-ain)M_DI!L-uK;%d%d!wYfL*)5'
        'k5M}M--S|ul<R=50$7{B^eR~a*L-z|9{;u*um(*O10Z?G4gE@h)E>yS|Hqm}3+D+0(c>b(%*6rc)X~B>@Zu5W3YV}pJAZq7i`Ev|0(lPr>%9J42LfVt*|jgU'
        'DcEIzR2B^1Pd*B)+4Sa&&HGJph5IE305h`T^6FHlN~l^YNpDu%XV-0>QLXveqIt4%K+R@U)&z+=WK1>F?9uYVNnxT|!@x*)!&5U=oBhoWFV(6|x3Ep_55d%#'
        'd6H`Lfs^*~^hu%p`P`pVuJD2Ek@|+Gi<gp*d}}u05yZ85-1(^0c}9%_%)a-eT?Zz6eZFpRq$seE)x5xDKQgA+nYy~4wK9+r+jsnh8^5U9%*KCwu*N2)Di~CM'
        'tY_&F80btApPO|*ZKFn|r+P{fQ;xjRyENWQs+l^@yTNeunf<Z9V21qOCS199f0GKT|EZdp^}#IR6w~8n&IpPPql%lmsU0$+nZ>e&mJC3@(y$Ne2KppDeEr|^'
        'jnMGQ+kpg}9CV}4t5f4K{R-LnDHJhKTR12i(odVceXUF$^yD0E>r5E!4F4|>6w|6VG**ZWSZ=(vlyhJIu0El9=ZIAG6sTUykV=e+vNAiHniAfAytvQP&6GYa'
        'UvH)Jn0{dQm4!DtAfLEckvdr`lh7|xzc7bnZV<l(9dQU=^0`mImH1gdPJj1%>cwg2unD@Pk+1oJU$JLK==|Y!R9%qN*OBqSuOELHo2?gEW%yJD!>=g{9Q)h2'
        'F9U;{^8RMyce%aI#tCmg@RD8rldYYR1`ufUXW6JP9i?v@%)q%Slr$Di?k(B3$KhEx)tjUl14|V=>y~p}*IVz?<||gj9~*nFC^I|?0kK|Gu#s|uqmywLGA~r2'
        'L2>z==S}TLxj~Jk#Wbyqy<m`yc^+uv>qiz)ne+{iKfep8bw05^?AhhBBT@iH4;|cUCf2)qc)e_AYY1x<GulNO8Q~7f$obHOV&cvWh$v(7%d7{+@ysJ&RLD|}'
        'yr!Q*EYLaV@o+EDJLrK@sO@&{Q>7Ilm!0LSWJNF|yRzsTP_FrQC>N`_QBdkgQ%0JLXJ>?sd7!|RtnmkKhoE(@SK%r?w`AemO<6n>48yPT`>#B<DT3iBLOD2I'
        '6@$+mM?$UvSH{qN)dD$cJA;dlGncn5{7^v++j9M5-hrr=T9nP2a!=pHn2X^1OAO;H?Hf-r*4jPFw-Z&4-<xh*4D8`DUi!#g9%q*u$bNsRdVXE2&tW{bbs?ZH'
        ';>S1iiw&*rO3u$!Up%o4B_Tk>ypvQNT)u%~QUee8U~6j}#G^0EXrh?*xdN~s6^1XA554YSsBx4kqs}FAbv&}Zwc76SR2HS5GlbU9@yz7O{KzgI{T`!kk=)>X'
        '<Rl&)Xz2y8<o@|MY4>pNMKPhj$)lM3n)uV57Ak)dBpW+`DB=9Pu0H&oFsqQ`=!F$~#DX&{PAT36R=*9ewr@=CRRZ<71NFIYw?io`xIrm*;H0lb{#KDCzwRQ;'
        'QV?jSeX&0qcy&c!)e^cDWup|-WZ^pYnQ3j7Z_?T(l>wmOR`$J~v>pI%3c&MD+Bf*`{2@r-H1SvY5pG8LS2<0)zF7YRUnN<x<+7jZ>CX24vpdg5jbpYG?1q&W'
        'KR>?E)u4TYPj!pQH_djkZs<o&@77)}0qXkNmjB_55i+=6<)igI7F=TPcu{cO2QtQ6@ZkinhzzT<_wLG^tDJl{XS*$}4P(JBPRAc<vc1h{EO$@3N^KqKd8~E|'
        '*63S&nN3ix;#`{)sgq_l>OqLQzm<z%qOgqn+q1&~wX-d2Tzp3q!t+@N(3HKg$h-#Te!~ll`>(%eTmz54ewCp>>>-UT2MGbsDPq=1*r=8Pcv%_ge_ySVQ^T~J'
        'me!x8<_i8~B+?OMp$f_d0)5=?YKI+{?>56aN>C;hTXd3<hbYtTl=|n_!06JEs34)Zh71|exXFy0qW)e68u$j?lg^g2g?Y8!1q~;eX10c@Q3|y<=(+yWPVSKD'
        'Q6-AoH76YDO>XIYFZlT8Y!DWGi^PpJyX;OWk1U3NYNz)S-O0(_Z`=%TbZ=a)dcO5=#lpgS>DhGLq7v7aPiSO;JWiz0N7G5anXS=FGifG;Q-Iz^$ricMLkLHB'
        'zQ3=7H$&-*#`(Yd>)_NmPP$5P9kS|=93Ar-A2$}?Ql(=xazaqpCCY2)UbN`C6-eQ-!py9CbqFJG8wXmo(kznwe$?DGUpA+R&)OPD_g+KZc~tNKup_5L5vI*E'
        'PBU9$<hB;J!6&Jp1fxa|8?ZuJ7Q9z3L{57vS6vM~+}S3r=aBEJ8a){)XcVEMMhlE^ItS9NCRtkvE(@cA6t{9_0$hv#p+s9H3xw4K*eIzfdty?bx$hVZcPI!w'
        'q?3$ue7CnCFss3-0_zB#B+<-vhyqS0+W}7NdaC=&b}Pf+G6n93OQeC8yVFyb3Y-r$CB&hGFNB0h&$dLKH$2FLJskD+0SdYBFOLfqfY((9sVMGMk#mZg{RQY&'
        'Kb1I>GI@ccLyMcA-lis4_)~8+31v#EYyPL%2KqD@5W+_A93s%P<#x_xsh(_vhMrQ@vO*6w%PF)<#u1)6-zZc=qh1rG^uj@9dW!>QJQtB$BR&Q%hu?akw`}yV'
        'vS)mxm~7;x=p*fy%qMu;@H)A~S}*6`z-1rgi=g0}ov_Cjdor@4w)TgM0&ey~@N+LOzh}jaU(D1WYJ3^;MEl_!`^Ig<%y}8`)IMfUcJu_7Wy6RGu)g;5SKagO'
        'xR|-dtk4dY$l2S5<QKTydU?!%rS;3c@X&VH@S11hqC2keUW<K2(PF_H{X6aU9Le1H3mWkfjad;fCrsP*Y#F@cbV2bxN?okdPIgx(+6tzEidS6T{%34$?2(d$'
        'NtX+?>t;$e98$rVe8HAi1IPCBm|n3^Tw6)wu<ij0&lMe!P3@BB)~K6x0MmUI6I!bmT_3-K9q+2+U4LX&UV@F}NalNn8l0oS+%|NBpVz=CMRF!DdN;nbUidl0'
        't})oQAuOTL$O~vzKo79wf)^G(C~M$6Qk&xMN_~-sSn&7)yNGKre*PaeRNpdC?R6Yoo`R6WVm?Q*+H$E6p6l6pKycD@)gR39H`7~+9}MtYI*@9ZgRMV%GGFTL'
        '!8zF{nuc!oC<A%RIT2s!dzj<dli#;60o;K4vw#1SCwKL8d^Y*RO}y9VtKfyDGF>1+1*j~pIm@6!bHInK^7<-RnhE{SvEe5^>`>;j+3B+r%o!^Pbar+QG`h<4'
        '1n4<H{{=<?O`Z'
    ),
    'solutions/I007/01_large_01.json': (
        'c-qyyOOGU5mYp{z!2eLlvEOLh%j~=~=0pQQ4NWwtDg+|KJ@1X~%#7%W$lLWm4J1uOP!a@iN)VDb(1f7CF+u6iupd7|=J9g(@b%@sQujd0?yAb%`?%TJYaiQY'
        'dmUeHfBdKa<X6A?@bGx``0e4tfA*^n|K;7|&6lgsA2v_++mC;-yMDa+d3X8q)#q=!b-=8PrH>x5O!Ksq-k%3P+<smMtsmWwi8@`V%x!ADm$pdHV}8E6zq$JO'
        'dAC2$ANQ8k_IUs8`Y$i<Z@)brn^(uQ{_EGT|N7Ohrp@8+_2}<0AOAx~|2T0h$NxA!R>bi?%In{M`}~(by*NK??{B~Ee#tcH0N39h9&f+w?k}$%9&Ud8`epa^'
        '@%%u4JRIml?33|y+7CxF{2*_h_vR-oPt1!SUA(#agET+7d-L$-nEb&bz%H;uq_G_AujW6!%fZ)gUoL;%{d9A^F2T!h54-JtsqTHxBR+iGJv?51y#4ld%j^8h'
        '&E4gXS9j}x>0)|a)}L>-SC2QhUys)H-J0j86RcC(y)A;<FL$4JkGsoHxA&LVx7*$J^2_?)pWh98-2Luy_gCL;)&uXpUhgjN?r(p7I@YJF&kt{-cE7t@FU=?W'
        'VHF);VsoDki~Gapo3Fd8`=`L9cCi1|x2x^_I{WLr>tOzI_jPxFwV&DHYFRJx{c)%FOZ%tY^<VyfU>@7sFIP8TFQ2Bf_qSf+fc)2o$NSa&c=`DIyWI-@xAzwy'
        'Px<-4r$_vyk-VGZ<L&1)oHeQYrMLTGDzA=pX1gEP@_+-rT>b9y=bPKluM4eT%(cxWRO%elSav_Wm9h_?u5LcBYwHP#=TMLEd-8s}e~R<hzkM}+`}*+h?(X*f'
        'c|jfQUv`f_-R?~v?sxm;yB5Ipz;9?iTwZ<MUOof#@ZsoMy5BvnrgiMcZx8GLKCA=3ZEqg4D`X$#I<=eax2K$cFUb4bzrNhv-{0P!2J&`3<9n{+pFZFG_|sGJ'
        '-wO9};eDwPCo67WJk|^K;k4MF-idzot9J6Qa`G>o{Hq@R@!R8*>=*lwzrXyie_BtZ78hFYq4ONG+N|a6=Jcn{KXl$Fx4>WhYB~8=#4ng#EcId;eV)5iN5ts='
        'h_j2+`JDc%{G!<{7i}n}w)9CF|CrF7W^$ZPPQPGsqhFNuv1ne_JIhl3ar1hb$$mPy>6aik^^4IoX$(!Xdh~a9)88H{)^>NdTmNgVsc(;o?#B5#r=y3-r)zUx'
        'P%mOC%euNtt5Zyq)(gBGRgvxP`sQJ+cgIhRzngwNZKh59_UImbFl%rA;oLrhees7W-dvx}<LFN>V}3WP`44w*9x$_*$PwhA;De%%g&Y=uc!u}fJbSZ0dOV|R'
        '?A0Hpd2{#X;myx*8hgNG0%8paHWsj3DCHNhJe2b5RDh(Oku>%O_U;cqVCoat0}c->Q?xP#XzB&cvk%N3&e<>6*~2;e%YOFja`x+T_E^qvozHZg&xGduf@WN-'
        '1-36s>+@QyYm~AU&-wk(nU1kMA7eWCGxztyJlu<id+~5Deo-$T?#08sc(|8mxXlcQ9}aLYFK`<>#1s&eU%3m^f#Q)Ya3d=o%HkJv@lX~IW$`Pwcq9u{fdW7l'
        '0I~p(1%NC7Wc5H+za*>2v3eZq22R<$xqI_~c~4;X*MFsITHlcT?(<0nU@Kkh%_G}9vdtsgJhIIr+u#P)JhaV2+W^`IOSHifZB#}ZK-pl8c8_HDNOq58_ek~)'
        'oU(dz^X38begblRTp!EYu*4Xp#T5H~e0e|8ui6gScDVdIJ)3sGc6e-u$96zNFg&<p1Lv&X+`PHN#3z^wU^%D)3;=Twn1inQfCeijXaT6h3TUwcdaRhB3xKvN'
        'psxyQtO6UTzz!;~g^G!u`zM4p0NQ|ieo%iE0Br!Y0aZ1q#iAZ72-~2w9D&$kM-{YcgPN*<u4=Wz$zS@d_s_vm-w#{hxHOMS=WFnR4)#F@BBZemi`RB*-#OG}'
        '=}T`@FN;b)>l{J|KK5V%O<2r?{!B#!8nl28EoQ<SnzVo}EvQWk?9&1pwK#NY=Z*zG0^mZ+70`3VLf9^VEwp0+{a8Rl7Sxf&LfB$c77Jp#U_Du|Rxcjh@N8mi'
        '?7c2t$;5N>;?2dIt2Z}q?%q7S***8h8+B;x5NJT80iizQ8}IDlaSV@RcpSsy7#_#)IEKeDJdOc42H+TgV*ri;IQrXLc+N09XBeI{jEy#M?CQ<Uo4Yp;nD+#B'
        '2*~3oz)^ss0LR(mIQwNfdmQHt9J_jR^XBf&1Li$}9Rdo7$m2Kzjx*r6cpMjx<Kma;vVmh)Z*Jb)y?MaAC$K|60TBg+<Z)a8$Kr7;9>?NwEPk05k7MyT7LQ}`'
        'I2ORM0FDK4EP!JH91GxBJ&x7mSUrx_<5)Lv%I3}8n+ME$0y_j05K%x#0Wo<To5!(v9Gl0nc^umYPFcOVd-H&KPhf|D0wM|sDIg|~WA`|Ak7M^Zc8_D<z$vRY'
        'H*X#=?+NS>P(VZhAqB+baU34U;c*-u$Ki1t8#rb4=H|^E<~@NO0t$#IAf$kpJdOc<PC%m*(CGxUIsv^-K(iCj?F6(t0sT%;V-wWb1hqCny-iF6Y5=Iz^-$YG'
        'eGfH0)cH{BL%k0*KiK_Xn}dB0HagVl1hhJ@M4qwFU|+ya=dECGVDDfb6xT!!ia02=px6LZ=z9VhpI3U$*cY(Vc`Mi(*gMz<#Wj(GA`S{UC^i5UnxKF#D4-4U'
        'v|Io!7eLDe&~ouc%NhHixF&K?#6ckk#q2<p=i}u0IC(x!o{y8~<K+1`c|J~_kCW%)1bm!;j}!250zOW_#|ij2c|J~_kCW%)<oP&xK2DyGljq~)`8WX|C*b1*'
        'e4K!f6Yy~YK2DyGljq~)`8at#PM(jG=i}u0IC(x!z{d&rH~}9g;Nt{*oPdv$=i}u0IC(x!o{y8~<K+1`c|J~_j}!250zOW_#|ij20Usye<K+1`c|J~_kCW%)'
        '<oP&xK2DyGljq|Ee4K!f6Yy~YK2E^LX+yW4;&Ch<$Kr7;ewh}JWAQi^k7MyT7QnFpjs<WmfMWq13*cBij@9E>J&x7mST}IW=FQ!k2h4i{I|LLEQ9wumF?k%D'
        '$FX@Fo5!(v9NPv?S-rV?^MH9zV26MLA_@p8ASRDv_c(TsWA`|Ak7M7!DXTX(Zyqr33G5J1Ktur{1;pfW93IEvaU34U;c*-rIA!(b=FJ`EJ%Jqp3Wz8mq=1+_'
        'jsbm6K%*1T=>)Vo0liK@vlGzm1hhK={Z3G06V%xRwKhS$4e)USK2E^L3HUexA1C1B1bm!;j}!250zOW}$BFnj5g#Yw<3xO%fR7XKaRNS0z{d&rH~}9g;Nt{*'
        'oPduL@o^$PPQ=HF_&5<CC*b1*e4K!f6Yy~YK2E^L3HUexA1C1BM0}ixj}!56B0f&U#|ij20Usye;{<%1fR7XKaRNS0z{d&rI1wKw;^RbooQRK;=i|bwZR4P}'
        'JvX0!|1P}PHoVw24q{t#l;($bZys=zb2Q^fU7LvOg7mgQdfOnqZGhf3yxumv-ZnsQ8wb7Zxw(3C^XBf&!<#+4R&E<0w+)cn2FPs#<hJ4Ew&CTr;pMgga@zp8'
        'ZGhZ1yxcat+%`aN8%J_mV;7tj)};VU`%UlgYTNK?+wf}J@M_!eYTNK?+wf}J0JUw9+BQgS8%Jte=a|W{ki)~dcsLgi=i=Aw;^AC8oQsFkeRn&&nl?yH8=$5Q'
        'P}2seX#>=>0czSfsA+#Vx62Qoy?OEG>dnoYyEhM*_yqO<J46%^Qb0@|$m*A5-S~^4dLXL@vTop<&6~S7519A__UEPX3-0U{z^wpo1#l}}@Xe#!{3>l8+~&b;'
        '9^B>^Z}Z?b4{if+8?4d>KsKtK4UlZGOuGlNdmy_9vU?!=22NSMxq0(|c~38^acU#x+S(X%sYN<ljh${y9nkHtOgr6}I-ol|y2GP8;IV&rc*h3LS-rV=bBBpf'
        'Fc-jb&~1LuQXPcmpsPNhjSA?af*PrSPAZ_4a(rKarZ$c=weG|NLyPxcH3-zy25M^KSW{~~fNj8?->PckNLA|`9$o6A0v`W^TB#s-gWwHX&|X&?q^k|o)yA=|'
        '_AHCgK3QFD9O-J;`nJE<E<GaJ)JmJq>svs#<v770aczLOHb7h(N8(yzC$xqAD>hdLCGC9C+R{o_pPNdVpMLD@Y%HvAXt}JmHjcEly6F2K!7FPDmcEoepFi#d'
        'G-v@G+MC*T|0osHT*p}EF`~5Qj@{rG9qa?_loM>--dM#S62WtzCO1%%8=%Pz(BuYbasxEE0h-(ZO>TfDH;y&A^F^7bG7Uwa*9VW$Pkz87NTnOcD&2Ql`MJzz'
        ';{uN$^dK@8{P3J)cuvx4cEf9S!)tcKYj(qHcEf9S!)tZ}G`j(s-2lyQfMz#9vl~a6-S_tJIEKeDJdUw}V^?o(-rT);c(cbb0LK6v18@w$F#t#TWh#%OJdWDH'
        'v8y*XZ|>eaVBQnhAs~;V07n6i0vu<L<LsB|>~WkoaO~>M&6~S75197^b_ggSB9G$?IL?6M;&EI&j*DNW%La~Jy}5aF_vQifp1=+P1w<4OlE-lY9E-=XcpQtz'
        'vG`?LJdVZVSUir!<5&R40yq}Hu>g(*a4djh^*C0KWA!*zk7M1yDVsNUZyqr33G5J1Ktur{1;pfWY#ztvacmyP=5cHrIA!(b?#%<{J%Jqp3Wz8mq=1+_j@{$f'
        'J&xVu*gcMY1E;Ls+`M_fyeF_jKmid2gcJ~y$8mTZhsSYv9EZnoY~YmDo0~UxnD+#B2q++;fRF-Wg6DAPa{?NjfKDf%)d}cz0-BwGZYQAK3Fvo%8k?ZbCaARu'
        '>TLp>n*dO$>!G%X`W|Y0sPm!Lhk74sez5z&HV6A0Y;>s8321fPcLW18y8)Wr0L^ZIW;Z~y8=%<@(Ch|jc7rs#L7Lql&2ErpH$bx+pxF)3>;`Cd12nq<n%w}+'
        'Zh&StK(ia9*$vX{25EMKG`m5X-2lyQfMz#9vm2n<4bbccXm$fMy8)Wr0L^ZYW;aN)8>HC{((DFlcEf9S!)tcKYj(qHcEf9S!)tcKYj(qHcEf9S12nq<n%w}+'
        'Zh&StK(iZ1n%(#I@HmFYF+7g3fn!&1Zr<Fzd3dwOF#yK^90PC+z%c+v`DH4Pqdbn<z_F`0H*fCVJYe1v*dZW~qX0(%jshHKkK^o@>FjZwH*oCg&CQ#;HxHQi'
        '1a=50AR>?B3^>k!<Kl5#JdTTBrppG7UA?(^bNA)}^Pa#C0R==95R%7{Za>B2SUir!<5>JMEgr|>aV#Fk;&Cj1V*wls;8+010yq}Hv3eY<$FX`GtH-f!;FQgq'
        'yEhM*_XKtbC?KMMkOE@zI5v-C^Eft-WAiw+4V<!ibNA)}^Pa#C0R==95K=%)9>?x+>>kJNaqJ$)zJXI#Z*JZ^VBQnhA)tVW0zwLi$>TUYj>F?PJdVTTI5u#~'
        '>dnoYJIs3mI|LLEQ9wumF~M^<^f>{IPC%y<(CP&AIswg2K(`an?gaEZL5)pNXA{)g1obw7%}oHP)b&u?Lwyf5KGgY8>qET{H9y$>V4H(|4mLW}=>)Voo{tmo'
        'aRNS0z{d&rH~}9g;Nt{*oQRJT@o^$PPQ=HF_&5O{C*b1*e4K!f6Yy~YK2E^L3HUexA1C7DM0}ixj}!56B0f&Q#|ij20Usye;{<%1fR7XKaRNS0z{iRBI1wKw'
        ';^Rbo9B6iR(Cq$jZkHc^cr{EdDovWEsm=4rHzjqD@tOm}JSq%tet7rh0YOe+53ob@=jiH4v1{zbM&-V3E-%>?NOlFU$d%XZ>Y&**!#mgq*gc$9wyPuAu5&=Z'
        '9#Hqqa~*WMXUCWMCan(2U1Kj`ul}?RhIg>r<!Qf2E_zk2NW3c&@9Idr>l{Aj88DrFWiWRt9pt;_C>89@ALa?sdeNh{I_9>2mHblU<crAyNv}xKE0XkzB)uX@'
        'uSn7>lJx2z={0tN{prm8LUY@HS$|QBUaQVvST=M*TNxHu$O|mwmpfTptT%yqUdp^rNt>5`qE*nb_P4LMjAia!qb{N4Nnr4P&gbGFff`t#2G)@p*rDxFDUgO2'
        'S}@McGYntAUcqkHdhz$R0xP@F$}Y6B3$5%zE4vV+g&?f}X@!+t0n-YYR{t3BLK4QAxx-Ng&3+;W#T67-P-H=&0j3QwZGdU>PZJFwec=n^%v@o32mA161xOn~'
        '+6dA{kT!y}5u_a;?fxd$VU>1(v~TFN)gQjW@ZpEQNp0TSDJnp;Ln-Y9XeU4i06ILN0{|WVX=3=Re!vnPfaidvJK(`~5TL`nx=|zt){z|8*llEvM-+&GMPgtb'
        'iGkzXPA9H(pavi4^npR4QEWlMLAyW=Sa1jS!X?JJ-Jd%MSZvO)I}3s~0NU_R1ddPCu@2ZdC^|qEJF!4y1xr?dEH!D4QPh#**L|Rpqrs6n*k6DhCx7~U7U=|^'
        '55fR&7U7Kjnd2CBr1drSnGUqT2MX9L9jL(vI@kw>Ho+%?f)0v0C^`am0bmyZb|GLFDh<@0y;6<N(cs+Oy_tIM?}rWeH~_s6(A13uwPOKom(}LVYjfqbx$@dv'
        'd2Oz|HdkJoE3eI!*X9bexdLsjK$|Pj<_fgA0&T9mHdkJoE3eI!*XGJ=bLF+U^4eT^ZLUC@E70Z&w7CLpu0WeB(B{f(bLF+U^4eT^ZLYjFS6-Vdug#U$<_fgA'
        '0&T89n=8=f3beTbZLYjFS6-Vdug#U$=E`ex<+Zu;+FW^Uu0WeB(B=xXxdLsjK$|Pj=E`ex<+Zu;+FW^UuDmu^UYjeg&6U^Y3beTbZLUC@E70Z&w7CLpuDmu^'
        'UYjeg&6U^Y%4>7wwYl=zTzPG-K$|Pj<_fgA0&T89n=8=f%4>7wwYl=zTzPG-yf#-}n=7x)mDlD9w7CLpu0WeB(B=xXxdLsjyf#-}n=7x)mDlFVYjfqbx$@dv'
        'd2Oyhn=8=f3beTbZLUC@E70c3Yjfqbx$@dvd2Oz|HdkJoE3eI!*X9bexdLsjK$|Pj<_fgA0&T9mHdkJoE3eI!*XGJ=bLF+U^4eT^ZLUC@E70Z&w7CLpu0WeB'
        '(B=xXxdLsjK$|Pj<_fgA0&T89n=8=f3beT*ZLUb0E7InQw7DW}u0WeB(B=xXxdLsjK$|Pj<_fgA0&T89n=8`hinO^RZLUb0E7Il)w7CLpu0WeB(B=xXxdLsj'
        'K$|Pj<_fgAB5kfnn=8`hinO^RZLUC@E70Z&w7CLpu0WeB(B=xXxdLsjK$|Pl=8CkrB5kfnn=8`h3beTbZLUC@E70Z&w7CLpu0WeB(B=xXxgu?@NSiCt=8Ckr'
        'B5kg`HdkJoE3eI!*XGJ=bLF+U^4eT^ZLYjFSD?)mXmbVHT!A)Mpv@I%bLF+U^4eT^ZLYjFS6-Vdug#U$=E`ex1=?JJHdmm{6=-t>+FXG)S6-Vdug#U$=E`ex'
        '<+Zu;+FW^UuDmu^pv@I%a|PO5fi_p5%@t^K<+Zu;+FW^UuDmu^UYjeg&6U^Y%4>54+FXG)SD?)mXmbVHT!A)MUYjeg&6U^Y%4>7wwYl=zTzPG-yf#;$%@t^K'
        '1=?JJHdmm{6=-wiwYl=zTzPG-yf#-}n=7x)mDlFVYjXwKT!A)Mpv@I%a|PO5fi_oOn=7x)mDlFVYjfqbx$@dvd2Oz|Hdmm{6=-t>+FXG)SD?)mXmjPYx$@dv'
        'd2Oz|HdkJoE3eI!*XGJ=a|PO5fi_p5%@t^K1=?JJHdkJoE3eI!*XGJ=bLF+U^4eT^ZLYjFSD?)mXmbVHT!A)Mpv@I%bLF+U^4eT^ZLYjFS6-Vdug#U$=E`ex'
        '1=?JJHdmm{6=-t>+FXG)SD?)mXmbVHT!A)Mpv@I%a|PO5fi_p5%@t{LMcQ1EHdmz06=`z?+FXG)SD?)mXmbVHT!A)Mpv@I%a|PO5kv3PP%@t{LMcQ1EHdmm{'
        '6=-t>+FXG)SD?)mXmbVHT!A)Mpv@I&b4A)*kv3PP%@t{L1=?JJHdmm{6=-t>+FXG)SD?)mXmbVHT#+_cq|Fs+b4A)*kv3PL%@t^K1=?JJHdmm{6=-t>+FXG)'
        'SD?)mX>&!|T#+_cq|Fs*bN}%4Rtsm8GtTGV0gPoi8M3&~+0)kZufDbzIvLa42j5;EvW}O^`mtWh)Q*K-PveFS_Pvzh*&5a=Yn`oiIk$#`HXO9)cc~}i;*7-^'
        't1~ud?9Mox@oYstTWw5Xg9;l}n6Tual7mVPDsAjBi!)YdY|hx7aoEXE)@ox48&ue+&Y{xl1sm^-a>m!!UM)*Zbu7J%x|dO&y!Ps8;Nm`AoUy*W$Eo&FYF)2C'
        '&2e_X=05AbLp;}$A;W#{T+;Py4sVt>&)&Qkv$=BRu3Wh*SMJJ{yK?2OT)8V(?#h+Ba`o%*c!kF+JYM1P3Xhi@UUGQJ;U$Nc9A0vG$>Al3mmFU5c*)}>kC!}N'
        'P7nX^^pf>=^LTJ~;s<vpet5eRPZzb#r7rUvO{MqcWXR$^SDf(`(z(9<i8|Nm^mxsEv^(RlvAsmxW0Lk$uDy@L?f&6#8(yCY)aSWJo7N$kMm-($0?4wAskb_&'
        'b+XG^*G>n$05rF<{@*&N^{Hqn?R3-&Mr~PZ*%OTOwEkzD4tg$wQOm_RK1sM7hRb2N9G(}B2Y1VVaJT#icgufpxBLfp%YSgU{0Do>f3Uaw2YbtZu($jNd&_^e'
        'nz-apl|xkyRXJ4UP}Rnsy*gua#_o*6PTq%PV+tEo*r>vWWl+7d1?SFIoV%lv6ScNe&&xd8^m@Upb!SXE9kkekmZO6nKL9MJ!(I|F&tn>EsaVunS9?E?_R9{|'
        '?M#M;;<Z4vs4dF0Xy05c?~eG=DeS93ABTF`-;H`fu=GjuG{)MX?2FzzoL;lKOfQw}rAWO$<!hDdFO~DGO5Oc>@@Ws7_ONMpRqD=`sXJSz?rfpDvz6-3ma02j'
        'tL|*Ey7SfQ&X=n@U$5?b!MgJm>&};~J6p5vY|*;2RqM`{tvg${?rh<@vz6=4maaQnyY6i9y7SfR&X=z{U%&2r0lV`R?9P@jxe9jZg`O|Rvi3I9dIgm@8S*kC'
        'Ez|mp6tR|+Qs<b;$)MzcN{6yG6l-M|ZBZ=hr>A<Echp$BqqQ`R9-8N)`lzD{w_eQJSGc-PxsLhtWUqM}eVNt)O<hy3y`2ntNn>lZtf!hH<~96UPsY3?by=f{'
        'J;zek$E6;J*Q7q^xb~G5z<uqTwLVtOr}KUzN!ACmX|0egmT7<H(?PG5udYD8R=(r<s9*GSreE@OrsJoxda^LWtrk=FTvzwty1EC~)jhbb?!k3+53Z|wa9!Pl'
        '>*^k4%bjeslPz|#wNAFw$yPeKLg#wF2iN;OxZdx<^?nbo_j_=?--GM@9$fGD;CjCY+43e^-DHcKY;BV*ZSs}PKAh?9q_&O4)wZKYHH|}YE4|dyLG$4nIjSe8'
        'V_vIUJF0GTDW`*8X0JHZx9IKYfkj7;a8sG*r<QW<<=S!OI(mSMwb-=R`nC={9rTjLuGjk3qAzWn4tmLInU4zGT;IWT_HY+-TMPNSNgY4j?F(32TjCXr{%+K3'
        '16p6ISB+)SI{e+R*(de9s;!;uI|S`A3A;>OQL_(ovJZ2z4|B2)bFvR}vJZ2z4|B2)bMg;!@(*+J4|DPlbMg;!@(**e4|B2)bFvR}vJZ2z4|B2)bFvR}vJZ2z'
        '4|B2)bMg;!@(*+J4|DPlbMg;!vJZ2+tNZK2Pr^Ef$T5>+AqSqklB1EMlVf0j6M8WAz~BR;4-B8c55hPI;~<P<gXgH^XyoYR7~~*~12GQ7I1uANj9<%0DeKKu'
        'nwKYTWE^fSFXKeZU4*y@aS`G#bz|1W)c23pOIz>e>odXGutuNn<QU{2{Dt@n@fYGR#GebyOo-34_-8_V-rzYZIT|_o^A6hFwf22&ea;$n{mcHRt#vkbU}zJ1'
        'FzUdt3HBLbpAq(jU|$IKmoI57YfHTJwtp~N)HD`@$g;t+R&q3QbaD)g?0KVTxrljf#z!0LCAR)=wKIKA#8NNz&ztMx<XRP$qv!X-IE01LvS3;kOiQ7(ynOLp'
        '<6>G4U&UBkjk9qx9bh3xB}XGiC&$3BCiGy$1bIQo3qoEH@=B0bx)Lg3TnXd4!IM8>yp)SY>%yy3oBC2!&xUpS{J^Lt^kBe&5eJ4G7&9T>2=PXUH$uD-;xFH+'
        'U)se~Ym_K!OIqitoeit>`A&|3QBCN<fCD2A3^_1nLc9~=oe=MYcqhdB22Wne(a13{jwg)OFX}R;R$H4#DRV9712N*jkON~544NPx1o<Gy2SGjv^0C2_S8_CR'
        'bc|y{4~F=RvC74~tdF*JtWQy;^r@c@#Fztv#&!vt)xd5wuw8xqM*lJ{#?pF^KG)Hvvqy-)_BF774QyZoJJ`S$Hn>v_ZdHSO)!=3|zSFI~kX-Y)Snp-MX}vh-'
        'd2P4K`9R?zX7nuR;R#jrH1u@z3=Vu^7snbLY;d%QKQ^yMB5?4`=vmOiGpOik=;`Qr0$jT2%e+1sEt>i$>r;{md}2%(l;GHdgGc<al@07=jh^7(S<u5XsOV|v'
        '>F608>BKHZAsB|>Xc2I1VgtKaqcu2q7WD88Dta1v`b#S}q*3Nr>fE%9^KpaYp4i2h1cMTciibal8V;g{gQ(#kYB-1*4x)yGsNo=LIEWe!q=o~j;XrCQkQxr8'
        'h6AbLAZj>>8V;g{gQ(#kYB-1*4x)yGsNq0rIFK3+q=o~j;XrEG{?hM@N3_627>h902G3E+(a6!sF))q^Js2WkEW}udu@K{#FrI0F&xG;3!E;n{G;(xu42)w!'
        '4~7^RBVjxv#xr8P5XK8(ywCz)Hh7Lojz*47j)8GZ=)n*JV+;(EFy@<KA&d)QTnOVr3%n4<g)lCJaUqNgVq6g8f*2RXxFE&_F|LGhC5$U!TnXd4!IL*~baD)g'
        'V?qyx7#L$<kbzMW#*Hv;gmEK`8)4iwc=Ae)PL6?bOz6Q717i#fGB8TQxD&>mFz$qLCye_BPhQE<$T2XE2|XBMV2pu521ZF355jm5#)B{(gz?zm$tyV;IXcEM'
        'p$9_@j4?3Cz$mc?!45F61q|!~1Dn9WE-<hS4D15~8^OR%Fu36h?)ZXRzTloOzSHyt0?z#)H-y{~a!bfPAvcBG6>?knoxbop?caC$zwb1F+yMr*fJCVVQmTQJ'
        'Y9OT=NT~)=s)3ZM{Y~VfNGEnN3c<k!M~i@CKN#2$5{DYdp$2lOfgEZehZ@MC26Cvu9BMF!8qA>vbEv@_Y9NOi$e{*usDT`6Acq>rp$2lO_Lr0op23k$>|zvx'
        'VF<>-11@4sMXafaH5IX@BGy#Inu=Ic5o;=9O@*wfkTn&urb5<K$eIdSQxR(_VogP?sfaZdv8E!{RK%K!SW_WuDr8NCtf`PS6|$y6)>Oorida(-Ybs(*MXafa'
        'H5IX@BGy#MnhIG{A!{mRO@*wfkTn&trXto<#F~m&QxR(_VogP?sfaZdvZg}TRLGhNSyLfvDr8MXtf`1K6|trw)>Oorida(-Ybs(*g{-NNH5Ia^Le^Bsnrg#0'
        '!$KGr!nhE|g%)@rj0<602;)K+7sR+A#sx7hh;c!T3u0Ue<4PD;!nhK~b%Q5w<mluW7{`Pj3^6dqz#s#oB#awj+z8`F7&pSWZSdrk9Gx5k<CxHcAqK`67-V3S'
        'gmEW~J7L@j<4zd&4W7J`qmg4^920sl#K0H>gA9z4Fdl^QAdClLJP6~l!IM{VG;(x|V?qyx7#L$<kbzNR4}u+FU<(-70|qvMfn8u=8yMIJ1~!6$onUao7u@j$'
        'w|v1pUwo(O3k00|L2d}SBjlEldqQpsxhv$h@H>6sciO-2^nc%J0J#GUYypWi6|$y6)>O!v3RzPjYbs<-g{-NVH5Id_V%Aj5nu=LdA!{mRO@*wfkTn&urb5<K'
        '$eIdSQz2_AW=+McshBktv!-I!RLGhNSyLfvDr8NCtf`PS6|$y6)>O!vidj=JYbs_<#jL6S?d#pw+wIQ$_R6dMX##y*)FZ{g;pd)SN9kD$78hgx+bc_vj(_Xq'
        'b=1?e>N;jBQy;C&qmB|Ms?nE`&p*UFO&9aAGNim8R-WY$x>)MlX%D}X`8ujXXir(Jy3jtR7iD0K_oJRN+Mj-?>h-(CZJdSnl-)L8=;({|^=u}AC<i%2j+q<_'
        'Ieh8^Qg3eRFLr@_2Kxebnok9L1A7Piptvw#ia03bpqPV#hAarOAjpCs3xX^NvY-vkr-HqKy@P#FTo^D#929a;%t1k)W#RFs+n>!3fxejK&9gTz-VCR#-rT&o'
        'd-H&BCa^=C0f7cY8aCAMFouUQJdCk{V;66(-rT&od-H&BCa^=C0f7cY>S2_JQ65Hl7`1_87jLfK+`PGa^MG(ButS^yfd)i+4&%+&?dwJT!?|5xfB$BS7xMzc'
        '3)m~z8`wM82iVVluKm?P0S85V{-f=$4hyNdz@N?X=GmL!*u|TxH#cwY-aH_j3G5JOK%fDUdKl$ll!s9sMs48O#ha@)H*fCVJRqD2>=0)_paGGd!T8sASHFMl'
        'U6u>Q7^StSb((bYa*vmBFTdP6j(;k<FXi2+XJ!3G9KDfe?LgiQn*B_c=g&^ZpY4ZVo_ZNoo=55Uoj+>t20j0V)!7+d-Y8PPJG+-RjFjWI3cU~W^%Wz>W2SS+'
        'rt@JYqSqhA9VdSdFEx1`_WGNVCmE<`Ck1q0^IwiXuCoN5J={In&-<Jgb9l47dG_YTn_(u^o0~UxZypd1g$Z#61R4-&K&T#ddDP`mmq%S5b$QgaftgfqZr<Fz'
        'c|bT6Cd3&KXh5U^p`N3@J*tVi7-b%9TBfL4FO_;y6t_oJ(HucwpTWL>{bhzHRd>YuQLp9h_$>ylE$@fDl)vM*9jK|lAJ$<m1MIJ5E{<Qx)a%*lpVO&yn!eB-'
        'eoX9b9D!*|-E?55-p2X-n_{<xYPW@Qw}pDQg@U(*inoQ5w}qOwg`&5Gs<)-Gx23wbrNXzR%D1J`x24**h2pn`>bHgRw}tw*g#x&R3b=(5xP=<Hg(A3xD!8RG'
        'xTQL{r9!x+O1Py`xP@By^XJ>E?c4KVJ9(rl{r#wbPYdi%^HV)~=9$}kcGLwvO>?a;KUX&&9=Gb@3FmcGgHLy`53s+~z2)e1OT^*j0&nA<w*ihG1DEOOT@7!;'
        '-hM;zZCq73oBeZY=i`L5rJtX4dHr>o1Hy-`hqqB4$@2>MY7ejr>@(OGu+w}h*c;e8*ayXh0aL_5AqT}A6f|T(kOe^&1X&PdL68M)Xg(F}4eTB4gW|$~DdM1z'
        'gJKQ}`Ya2dzdZiIyejj>EN_11zuvu*w$1NGE&jvBo2xfBZ|>(W#T|9L8#G=@*XetB-$(vj;7%Vb56_FQqv97GOE1724^lll*nIws7|Zk?zn53#p7zXLIvEx|'
        'b>UMNXVm43dGY4r&DEQmH+OFy-hB4r;a5Av84zedq+vsqhfy9zc^I{UV;66(-rT&od-H&BCa^=C0f7cYdIsa;Pxd9*FJ^i3?9Gce7jLfK+`PGa^YCV~Bk_mu'
        '`(u9yzd!be@cUzb2){pOUx@u;mN(Dd4970sT)nw@bNA)};Y?tMI0FI=h}6R<52HMc@-S)x$1dJny}5aF_vQiNOkjsN0|E_*^bE#NpKpHr>GAUM=F85$iR8Us'
        'iGNP~+4)Q2uZh1U{+{?phR>7@$PkPS!pJbpllXlUBgtYUS&Sr$vB}O~6MswmJ@JpkpJXwzEJl{a$g&t&7LWR=vedGy?e@Mwp4ynI|Adl@S4moxq*X~;50!C_'
        'K5K-cjoRndXnaeK*AxFp{7IUXrCC{;m8ChYxXLcpImzmrT+DNl)p?Vhzb5{c_+Q`hvVRv{Yi(%%Ma{PR;qYC~_n#OUB2zXX!z?n;lDy7YUgs>YOOn?m$?Myz'
        'V)idQT*f^1KX0os7}sT!&8Q~+miT+(9~mNVFO``}U*@UAwAPR1yD`0`dMT|h(Y3CxGEZvwfehCq^-GreB};utQhyNUs`nVn%b&R%UZ4B^19Nh~CGpq9-x7aM'
        '{38Qo$_8YRC21{LT1%GJlBKmKX|2f>U6U-<B#U*E&9A*(DpMW%*UB&R{w)HP#`olSBg13L24sju23cg7MFv`u)s|$nC0T7rR$G$QgCu#Wb**h{NgN~UXhGv^'
        'a=f1SM~26g4ag9S46?{Diwv|Rt3AnTPqNyRto9_UeUr_vCjOTAM;8C|c8^)s2le%ted(<hEi-;1gDf)4A_FZl)RMH0B&{P!>qyc%lC+LZHouzqTjK9o{8Kg{'
        'L+CAwDzWU}TR+y0bDmno4`i4{23p2fWVBRdyi{bw)RDw{8D$N;O>4w+8HcYqo_!#lbj=2|Y(UQjj1;&Oxk#al6uXSe$SJ7<AwKu9SMZHV5&IXI;|G)-an1%T'
        '*?@G?H5<^f0X-WqQsAa^L<&`;SVam}mg0<`GQ#z<0dqEB$p)m8tl5B;4d~f`*OW@NYM%O7`}ZlzEJkihu}#5^6ud~$%W|BtRguwEMlydkV95rgldRc*mJR6H'
        'fRO?<r6W=-BLy>3u(Fh9L{(%=l@aBi4Op@P=_G45pk)JIQ>syWS@sR`UdUdSj-MDQa#K1Y1vgT3BZc?7IgVu8FOqG)NVfeV+4hTM+b@!Bzeu+IBH8wfWZN&Y'
        'ZNJF2{UY1;i)`C3vTeV}w*4a6_KRfOFOqG)NVfeV+4hTM+b@!Bzeu+IBHQ+hY}+rgZNJF2{UY1;vv0~e9iZe|Rgy&|S=1&we@*-?@%O|(viPTLK!#9~MP*r3'
        'mPKV*oRcih$+bEsS)4c7`D@~DiN7cQk;Ok{12TjngDA=3oMmy&vbZE!T#_s<$+fy{vh&x(-x7aM{3DBh$_8WzMFvr17$sRupMFY`#gb&PBv~xUwOW!amL!WM'
        '$zn;eSh6gZEQ=+}V#%^tvMiP?i#5q&O|n>%EY>88b(77nCH|iHM;8B-4ag9R45G*|iVUPAi!I4wOS0IKEVd+zZIjKfCjOrIM;8B-4ag9R45G*|iVUPAi#^F='
        'PqNsPEcPUeeUr_vCjOTAM;8B-4ag9R45G*|iVUPAizCV6NU}JRERH0LW0TFVCjOTAdlvtc4ag9R45G*|iVUQz>(9uY$k?68=$**;oyZ8D$QYi;D4xhTp2$d^'
        'NJ*SXS)52|oJe_`$cdcDQkqgdDc6&dJt^Ch(mg5PlM+5D<C9Z9Ii-_xIytG6vO1B`I?3i(WSe7=ZH`5@ITqRGSY(@Hk!_CIm*<@WHKij`EF;A#Qn0d=W*kps'
        'Bu}yz7TI1{WP4$e?S)0Q7Z%xGSY&%)k?w^>x)&DdURb1iVUg~IMYb0f*<M&=dts67g+;a(7TI1{WP4%u&3|VDMheuFj!3bL6wFA`{BBB>Y<(%&`cks>rDW?%'
        '$<~*WtuG~8UrM&Vlx%$|+xk+r^`&g<OWD?!vaK&=TVG1HzLaczDcSl`vh}58>r2Vjmy)e7C0k$0w!V~YeJR`eQnvM_Z0k$e)|Zm4FC|-FO18d~Y<(%&`cks>'
        'rDW?%$<~*$tuJL;U&^+=lx=+}+xk+r^`&I%OUc%klC3W#TVG1HzLaczDcSl`vh}5G>r2_zm$I!dWm{j$w!V~YeJR=cQnK}>Wa~@G)|Zm4FC|-FO18d~Y<(%)'
        '`ck&_rEKd<+18h`tuJlTr=OB!u_Re6Nft|Tt(GK<CCOq*vRINVmMn`U%VNp0Sh6gZEQ=+}VokDGlPuOGi#5q&-DLA?iN7cQk;Ok{12TjngD5hLA_FPOVoS2v'
        'k}S3)i!I4w+hp^riN7cQk;Ok{12TjngD5hLA_FPOVo$QzlPvZmi#^F=-(>TviN7WOk;Ok{12TjngD5hLA_FPO;z+VMk}QrSizCV6*ktpoiN7WOp2a_912Tjn'
        'gD5hLA_FPw`ZIDTGIl32dM7e|Co+O3GKMEIiYGFTCo+;JQW7Up7AH~~CsH0Kav~?Pl%`Zq%JrmVPs;YBbWh6nq=Zk(_~evNPU+;FPEP8itWIRKPO|l-Z0k$e'
        ')|axaFJ)U_%C^3gZG9=*`ck^}rF82{>DHIhtuLipU&^+=lx=+}+xk+r^`&g<OWD?!vaK&=TVKkyzLai#Dc$-~y7i@W>r3g@m$I!dWm{j$w!V~YeJR`eQnvM_'
        'Z0k$e)|axaFQr>wO1Hk0Zha};`Z|5l>wdtWo`!w6zWw^}cz<>C_3`rh_RHPp-Q&&e*US5FU)Pa;d^ym~*Sl|zmk&Q(snpf{VJRP%>#J%0R6g~kUDtYDr!rkH'
        'vCQ%5s>FPKtr5FV+ofF9PfOqH=jUD7F1vOeQLaC{{Rrjmcc+K_RL3%w^)Od+A4}V|Y4>p{b6e(R7rPR>+P2Gj_)oj5PamhLtw*ibAD5|Ydu?xreYpMn^X~rW'
        '$n&RqwVih5V~h1*bvw7~PyN$Qbv@#;{n+M@+mBb*AGg|lyq@cJH_b7RPoZtS?y=p@Z%4l0{d}|g>!TxIH_h8m*S)O(%u&kN^}dwtC`HSs>;21NuUlL#vD<xY'
        '>esOjokm=#m-R1gr?(?t-)?t@<Gvuj+W+?7|F?htzyF*6^dJ7s-~BKD&2N75_y5=b{P+Ls|L}MJ)Bo`||J#4}o8SD+fBct!^Uwdszx(I^{onqpfBT!?{P{F3'
        'u^Ru~zy44E=f8OV*l&I_mCF}2?ss=rH}|{k#oh1!F(LVfPw{94{(SZMW_z_?fiJVXUOw$w`84hN_4H}?u}br&@o~2eElssvtt()=Tc+MVUbU-fH(f2)Ww+~d'
        'i`F#MK0HtIPp>FnZLjVgPnO2jRjg6>F<sY1+rEst+wJC|scWhqqpmCN(_E&HS5xonde&UW)w&2*WUlq`D#lv^ufF~6=JU<f{qHZ|T`qroJNtT7?Jvg5>z{Vl'
        'e|a*Ce{h_Kx1z1b|9tc1W}U!pMRxnJf2%^Bj(+#`es}d`eG`{|U03w&-TKL!KRjW7d3%3(_4VrW?;mfjFL%G&U4PqK*H1j&f7`tkmv5gxU+%Bp>)Um8UH!Pb'
        'e7-jJ(Ht*`KRYQf&qFW%;$c1BVdWnN?18zwyLx!oZQq@5_xb8>wH`$kb-L(niM3+v-^_FL_KqLF-QRw^x%{$TQlFoXxgY=Q*9H4_ajiq2#_Z?(U;MNG>d!C#'
        '{GT0`^}dcgUOj$$xZGcwM|i!Km?u<L=bF@~pMXDh9~ScQ#r))Q(Y?4{3h?go)0%<(S+|$3^E)5B$A0%$-)`1Z?Y>^`F7NJFboa;oboKe+-Pqml?snIYPu`Qs'
        'Jk9j}=IZ0;-P1bhQ*7S(Ki_=aUES}U(%Wz7y?OuY+tv1djq`dx;Jx$5-PbkU``J(LT@SbW^G(OrKfS}^=^FX}(~P&bU)Du@SZ}SDc%R?5mHznqyWR8JdH8=3'
        ';`6E8IsTu;|D9+aZ$Gb4tP5+uws${F<<z~#u={Z>Vac#BSHHXb`R4ZX>!r{y=Gx{GYuTG)8q4m7c!$xatDDd3x__<&uNT*JKIYr~6FR^C?WybA*N1O+cenS?'
        'i~YU#%kJ@~+r4AGk?$|IZ;$&^y=CQLEqmL`XK)`r96osr&4=5Mf3aRmH$U&55WZOY=&^s5!?cv%PfEnswPO8r`*^5`fA=5$<=_76fAweo`TF4UXD{n}y=-s3'
        'Tz$Trrg*A~7eD^t?Zkh2{>yKVpO%i6(3h*byPK~+UamFu=F`nvNqKs<`=|e8{r~?PV=5;>'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-oY@bzD_l*Dkziq*Gwipa`OX(hVXZU4qhxbW1l#=LQw&Zjn&BK@bq>R=T7?V$<=>#r>Q&&ikD2cg`R8y5}BijBAWJ*SxMd=1=G&v9ZVY7pzdP9o|^l8rv9h'
        'aXsR&a<aFBeQ28LfA}*_-_5>tm*H>nbm2vKlwy;-6qg0RE$^V;pk>YS?Zcf?gh;3e`|8E3SXl}yBCpZeq(|9WB`?*AuU74^E|0Ib>3y&Lu9oP1&-(nX8m>=M'
        '{7zO|uG_Cqz)zI{`|A<=tJCA_!_edFi@t03tDV#BgQ+7!--9c}_0_rGg<s3n#A??;i|=`Y_}t;ZF+%*h0e1~2ii8rUcf*heIUtK%mAbyDzq&Xb^Aqkr;cX@x'
        '*eFxDJZLyO(7nE3JKjvh5xYC2H>4Y#SYK2Bw@<TqEYCjw$aXx8&5wO^?y0{kn>U(5fEsEM?DH#jVqV7&FUG__iQ{}&Jj$1_wA;l=1*!BlW;=ME+S>82*qJsp'
        '6uGhE&MLL(dJJ#m&sSCJ<IHYyBi+eZwI3y;t}w}HXI8u7-PKZ3y!(~qN%-*87c$l+T1$B~PvL4tEBnx5H=oY5{6z=w_)}FkLe@0)JVPC+RxDhAYWlNZHPhg`'
        'dZtZF63&O!sXB7jftmwWRZnUJDl+d0k4D&;4r9Hfl~a5Cd4>0Omv?76_wm~5=i7Usb5)3+pSf`Se;VJZ)w2^%M_hMa3HZmMjuH&L8n^1w%G4B&L0z%*7RC8s'
        'RhBPNbhH5tvRXNgU6k(jIPK$Tgz0Qo;i=!Yud_-R)6JhoR&_i^mJW1V;ushz<Z6moSy!;D`rTep&DL{M#@H|oMa`?OBP(pF&qH0I60AYZtMX7}>|qbTq|E+2'
        '<NBQ=ZzlhDRppds!$;SYHxt8lMaQ4=W)uQEXNn}6wn`+LHgY8D*1+6^ypmD#Dhk-aAf!lYeJd%Xu#7Q=-PNa4Fn{`$ZTuFE#+A;Z$p#?>o-Cdm_H?>zxKNpU'
        'GKq`Pp7UKZCA_;ElPgK`54ww<#OYt(RS4H0wZz#U?dHQK8;Wl#eZ}okaPc{*X9B0jOr8)Wxzm}NX8eO)V0-egt-}kGdVB(F<(f9*zI9ihz9F81Ddeq2OVt`l'
        'W2KFw5{D}b^CPP5)b3;SM{~Qn2L}u@H0VzjcAge){*Jzdtdic8!H^Gbh(q~2PPFSk24AEt*O6*G(2eMzm$oY5?Gnzc!t}tZ9B0_|ABQi~3M5#^y8Z1BG4sHB'
        'NLTvT!QLcsIIy#Ql+NBRaj_jkW<;)RNK~}%@HZNZb^gR!r@_dJvbLtC{5FHYDKDj*rX&A8_zrJv@dVGTwS!5SW$VP+tiecB*<Mq9Ii~;60!`*-w8QOI3|RqO'
        'Ijg>-S%owmE2RUS^M|%i;Q4me_=h@ZMZCk-__^b%WxVyC<9cOn4_oqo7zC#HDpfR%cUvhP>$Gc}f5nlIOn47d9{u@D!hB<e$Df@b`V2ljVx5d^!rltV_t|bH'
        'bzfby^`Xm3VIGaKzM2pcD7|Hr(-5d6)jHnh7>z<b&0qsZuU3w+zC9@<ls=9vFk`>^l=@A(X<yxHzj@czmtATOTVW-+^X=Zu_jUQf_;%QQ(YR9#yS!Z9R3{Q6'
        'z2$9b9r;DZfnMQCPVIc%&d~(a)2cRbI=<SxNggp9XN@nGZzum&zY-ot;kp#ST^?Wj4ko?1#KTa+D{kY!U2f?=IqzyT0{fy=UT+<A@)+qIVHSpO$LxwvJe8Z2'
        'YaHu&|CvdL3_oeZpD^3EWBTtqLfpvCP00OG^17bEDEKZN;jJs4_Wfvs^>azDa)^g~Wh1t0{@Q+>3xD;VO^q?1q-w}5d(uL+5*W@OddF=+zl5M)Ij4iZ_ac;7'
        'o|<y(J|h3Tx>e8asgJb#L=fmY^MRISyS_*`>bHx=iNcvHv${tj@wRBZf4t3IBSzWq-}8H{YSbdhBvoxW>|hW=!o?~S4-1r~%;j@W{1n*M{(%;cE`P`9FIRA='
        '<q%tZXxT>}zPlUoy`@i^Vg*0=yC~kZ3N(i>5&#Bwd?9}N)F_%+8bWdd9#ZUS>yY?0u+4ab05g<Lgpx+x<K*2W^9TR$oFID<`ezf6lLo2+2@o2gDvDD)M={Hc'
        'W9vhHKBw(OD*bAkHwDq08tz=~&sG-BjSOYOJ@-yoQ3mew+}&__t)0y$5DMZ1LFRr{@FSr}*47~(WX~@aA{zqL&*twOc87!Pjd}ZAtiO*{vkflN<y(JC-Fk7R'
        'p3Uc80HVD>9gPSuSbc;n#24#haKT3ud+K+X^blauYq)WpBz_yw&;V-(-@X^`|K0ws(Y9>(nOgCx8k1EvTO99Dd|^haX9x*0M`M5oS(uUL`HkW4T1v5J8L`F@'
        'SmVTce%2f|Z`;2X0E3b?d9tlzZLou5{bgI$(<W!7Eu&Y?7OxVJFTE^YVWH(nkqT2nPD8D0gWWNhGO}*Z%OWSCrLY4_;RcrC1-Eb_1ugtnTO)uW_#++4;+jI|'
        'HY4BK15E<J{}(&nc(>jAw)W>u9E)70Sb?EM!jvM43vEVyTSk1&7O$}?vZP2G&@ioEVdZ2&nen0WETDK9DG<*E7vlLM{JLDmH54zsbVK#2hAWqV;!N8-S1?u}'
        'Z$(bgU{(^XQZPZ^7JRy!8vc7ob!~7oCge$Irz;Pc5Km1`)?ii}Eq*Y8(hhvOpBg^HTQA7}@u8o7@5%<@W6pc9$;MQa%nD3*9zr3WR%-_hdkcTrrA#SO5jYkt'
        'd|^mnZ4j@lExIX-kxnU)Kxxkc?rae?0l!R?sZ}4pcTl-f7MWCfmFXmeBC+a>>EECHXXwt_Add=*B*r>s5x>NeNb&_u^6Jp?>Yzkfn|^avI32z(LG+=;UndKo'
        'c{Rp7qt+*zTwNbqO0OM}SZN4Sn6p?vZ181{DEu!Ce4Dq{gP-U3`%`7fVTST6TcQ_NkK`^*9>I5qoL5J^5&6OenBMq1XG%&Z@R_3&#6!Q!NO455pN~uiK=N%`'
        'bHp4KQt3OjD0i~zmkmtQaB9Y^+0V!H;h7NRUC*iOFH)oLb5ZU)vnX}4nw*#?m>;bKD%o1(Xqe;WU-4^y0%;FT&kc3d{P0&AO6CFWnG1X^)$PxOWv0_?oMAyg'
        'zlW?Zt>5uM%!LrXbHDKZCeNVYZg<&;#A+jRi!xf;f4&eH6byx=!T1va4k7rC?uqs7g5HVWCeYHH<W?3M=4f<pz4)P)ZP4xg0T5XU5c3zrXels&2$r6OPAQTg'
        'Id6`xG}bn63CN)W$RVJ(u<)4{P&-5bXh_+e5R&p(z-?v#5tH}S)*%;c$uA%}#$*Gqj4p7LSFd!Vs_iG>rU9fZkHJPt&`kHmbbff(Xs-zU!E1JuO#%5)%+(wa'
        '%?I?Q0?;$HeKdzppx}nsfSEjCE02uQ;wb|*2;}V_iaLnPk4DZZg?nx{fFeu?@6LDGK-3lnWy~so38dxI0isi*TdjREpxA?CsSCu5<^MJM8`sk=u_~f*>xDNf'
        'inXD9>#zp!uZZ`bGZB+-C44L{pPFouPp1;?95~t{cv1UlqDAN;@#_R;m&t|!H4Op~+d)L#gK{m(oE;?+)M0IpAVCi6YGfODY|6g|4TDwSlx8+xZ7`%wx|l`Q'
        'lX_#DOnl%A)F#yjw#|^y;q5^2ct8m<xp}?>2J{2^VG2QX{C7t98ea64MJ9I$v=YYPGZ2E$;GXy`ur2vln}j(aHCkF$I4z!Y2;lD^72q>4zWU#dLy)H|TG}Ih'
        'P>eFP9g;yYBcPb^UMLT<@c&IkF*ly@wI~N5QniZzMX!NKfkOMBLU}53fbSsWt8r8PHe{@UjPsE3{f%+QA(MOfV+)5_{aIk|Iyx+6gbF5P?GH-KLZQQV4gneg'
        '>Yj({4uXtSkTK-OxCj}eAfq51fpcdyP=z}EOUc!3bXXdK8|FODg8*qpL_iv)11NVtlv@NcqKQJrL&!J`85MysA;eQ)u#Qgm>TE_GQ7qobzTt>EDpb}*rMlV3'
        '^BZ{O4T0Po(MJ}UPL|amtwK9M(M#SLl2{#fhXDR~@eJ1S%tNlX=n0%l&3+nAwA7uo{~S&R0%HdWjFT7?asY*-LLopCK*%~2qGs66e-$igmBzaT{j{WqlASwb'
        'I=Sdx)nB!b(L2*A!vt~&&0%X7RA;=t;pb<)7s(#c4MbT_FRgPnxeu%_SdNiNr@X!i|GY|RxT=U@s``<UWw_*4TQ)FQc1dpUXqZuC=(Oud(J|I^8O^DqKT->8'
        '5o^f*g5vA#s+5CvL2!^PgKZJQCexbmjTb@U^1d?%{qvn<CghWBcD0OL6IQhpTELYp?7Q>dKP%iK5*}v2=bId*?H@44AuL!my-!HN`cspR#z5WkWWRP?6;<nT'
        'ynk>I35xxsenjiKM;_CyZmryEciOvFkq3|N7Cr1YBXVykXBSD09Qlym|J^cz5MEFucHw*?&nE6;-K&{xw>T}|Dj!4QBEADoV9mx95@eCP+g+>hV^vg+$45LE'
        '0X468x$sh>YS=~G8<p07EZIh=Opr}|$apHo1oJTzQ3}^t9*Oto4<@{86*r)nefu<sq^jGT4TaN7yhzSRNNkD>{i#?N7t(rwUi;X9IsY$GT3RfB|FFkR!_$5B'
        'oVlt+R(yqaM}-x&7)Zq;P>pk~Y~Q_erw@g57qfJCH?&)7@}FMr9FHqWro*W)i^%Otw_J!**o0Z96=x(D%y0;C_=`k(ea(dBM>C{;(MxZ9KhA&JbTk`Zm@o@^'
        'nQuP#)!3({!gUs!6(y~Lz2M72gpO8mGexS_Gts!2NG=Zl@%C<50)^mHtVC?3=nEqz9^U=H@WIh;LY5~Qq~gG+bYt9ujIEFnO*|PgS}^exK$-!hd!k!VX`yYw'
        '@;+gKnbNV*9Uk7Pz_`It3qqME8abkrx0IrfAmcB{_!=_4hm1-`ukRd+_KA7?c5iXc;C>~&`zCp;mT(RyV?nc!ow^f4fHyP_rTNU1lD5?v|H4R>hj%wna%i*`'
        'F^iLteB736VKs~OKD)?+UNIuS(}#;KIr#`OPKMeCt3;pwE%}=S?kVeu`G?M)${ODL0!qkrxD>N^G6k5Yg#nmS`^2{bGhZIAWcb-otA*8uELu*{7kd1t{6D^r'
        'x$bXHEECS*W+Y$oI_>Vh`izo!=t>YfGWAkI-M#?jWeG}VRP=o(JhZ7yluW#s`y+T7UL{lvN-_B%{wHQ9qm;2SvKmejRJ3C)W>lCR<E*iU_!(U~5_etTqZG8~'
        'j&T3Ub4R+-7VS!2lHAjwk~oHDxUV$}D_ZXE^Ti46y*gd%(?)G8gx+1dzFU@s&ep1OQhB=XpLmO3jDL>Jm#+y4=6PPv`!Kg?xWtjMh0d4XS{kj}1I7IBOe$r~'
        '+ESO-^F4#GW6`g&QJjw!54e=^1Pbi?NGvCvtv`m9h0eiQdMYii_vHEA8utf8O$dKvRbxi+_}B9q<)Vz1+{$U@x?<<C9(b|Z>!=*5c-m#PB_~y+>m&=8pMi@E'
        't8R=h#~CuVG$7IIvxGHv5D{f1db@1)JKnP!$CLH({d8w{)|78sVf8UszHqU|eAfO+ms!rc<YJuYUH<c${8*lndft#+%drx{J4(fN_)N&E{UzC`d+8%nx*v|u'
        '7Jf#YdVH{rd1FL@DBg84q`Nq4A<lTLT#W7f&G}uc^hmlg=^0m2Kk4vQ%)`B^gLCDZC&B;2^R((fSZ`?aQ)rQA8s83=X(;YBmrI${A#MI&m&sbG`-Bz6UZV1&'
        '>@PtZz*r2m0r=qPod8F#doXAPtl2>Sp?-_Y-8OI(oKP-Y0#HxQ;{rMfaOf!)iTK#|fyU*|2mjy)ca3O^K=)w>;t!y^2|XCNaf8dj><qXZ)PS4KUp~-+)PQcf'
        '5%6gKVSE8+hSxvGKdvA+{)Ln^viVM&LD&GemYhJ>B$Y&Px5+RCcbhJ#8-E1i5k+3Me?1fztOEy_<3o2NSJ&kalPTq+k`v`yg`R{zCshdl9Ip9lqC;zOwBr$y'
        '6<=)ok(_?}AJD>lNdg^6h8Z|)`N3gZ3ob|6@+!LjOOa4N`hv!12f7Y4foV@SfPoK`|JV}bp8@$_@q_#gp#Ev7evbIiXJgzzy}lzLEdm#s1Tk=*>FI(N4=7}t'
        '2|y7U20fU&O`rt+|7aP~!Num8DCjg4H-<V0%+wK}$$0MxdW59WoN(ISTsqJ*upmJb!d)awDxCaG6#i>SapRUYvOWxIV4zzG4QR#6&0M+OdGdS>jDy0WZo=+B'
        'Va!k%<xK`TD1!`?;gCH~mRa~Lez*ear#PT`pnl2{hY-`+46D5WyrdL^LdrfsKu3oFsG<M>C5l4Ut#znWmH!3=P0S7gN&!GqH@#3yzB0nhmB+;sbTNi(qTq@%'
        'xIP4~ILZic#c}q8t~et(ZM2v2>qE;izIlfh&Y>;po-xoBX9-+!=)o1o`=2WgNV7eJj_}PtG)*?f<eK3kO*Bq~nZeCaNJE|(eKh9dvP?wlb>;PeePxn(p2D3a'
        '`7%W#OHx0@DNE9rcPb}oBq1pz%NDzRkmEu7AWN>X1!1+Zgq_l<MQ5cb=p<s-fAX~ZPbVW65DCq(<S2@3{pjx+gvsT0cJvtPc#m?jh7*2;pw#i6<jir|B4qq{'
        'q|P4qag}4iuZIQ_n|rzNx=V-|`l6Z@DKVGFDT(}g4ud~q8+~(N8C>@j05Izi3~?^;P{Mjh0J$ZLT#Loo;}NdPTgH^X15GJobt@#3Nqv%R!RSEpOn>Ca;z^je'
        '&Dj$zbS}o!TX)<9$k&|d`!U{~6X5Q-AUVI1Wg&B!Dw9jF!+g4ePkPRdrac&&E3TxInT(KWl#9BXhOb#smFJQeTWYRM^-i;{evW1Y8OXr)J*d#u&|9KVM^V`b'
        '=J~sAB3iA!vZF@+$igl$y^ktp&Wb9ws*dj6uL=Gu!9Gpx;+j9;L*C1%A@=v4?F8}E7~QK63FayKXd?!#J~CA%Y6gveB}d6PRzvp|Lom%BSVs5{6r|Mq513P8'
        'MtJC5wym0=Gh`qh`Fo4WpzNQ9p`Fa^(@1a7S`6fLqvx`b_&ZDAW{`?Qe|`Te$}MREhM%J=C@lCR{*K53D>zE)>Ub2&ypy#I%HKL(NB?H!YCf_6S_=*0-~Or~'
        'F&RpRE-1UE1p8z<hH2i(Pf@>hbruip`&Q|dYM&iQ+yD~qfW&o?Xp&;bnnA8c>`$m2$O4cES>nGQJkqVJL!kODRdjE<kx>k9I%7)KKMu%HD*|TNsYn#c@&Ol4'
        '?0^Q%i{%5bRs_AJ*fy;+5v^ydnn54w!AzalP{jtoVx>=k;Pfso)m|t#1gsW;3G9>xBo^!lxRb$4uDJhFqwT*Bgz~KKCoWgyzkMbK25S|aZ^OknwfzeJJVuQj'
        '_(>@t#+d^<{aiQClEHg>8uCl=9@lhuKah-L2Vp3IsM_@prA3ef`7{(y?W3&i_bLCsd@J)l48qgTU*;KsiwJ}f3NZf00t`9`LkeKHuR$1+Ac@G@fg`A%4ouw}'
        'n))L!^<>;(&5fV`Fvfx~#&|<?Eg5h4^#&l!1EYFl5<o=!UY=eQ7Cj|u39TT4SZ<Wj9fU@fntmECgWE(bk-26=NRU9zZ{9l{RAZ%VjQxeK(YG9Bs;rg6xIgI!'
        'K1o&EP9|H7vYIG_T+M<-a(*|EqkQ_E2DZK1{n+W5I*B*duOMGiDae-+^6kFy4S`^JAlRZCSbPZ9?gmyWU2VHP0>*-8j`~A173a>e14ryMoF0ljfnqyDp;&P!'
        '7KI7KDiJ}kK~OCBQ;-JE1i6yMnQNX`GWp*cNs=fycL3EaKtxu6!d^mQeI!s=A`~`q6Lt>@6Cnl}Fe9K0YLIIj(?H>osWgoABX_{Efii~B4CgB9k4vftN8(Kd'
        'jTb&63C~O|Bz5B$cfAbR4Mt{vwygemv}4HOi+FR$N_zDr<K<EY<>dQ;&wDD}*)93(Xr+E3(SA=PkOSp=D%govRD4%@Mns}%Wb+<yHn{^Ht=JVyn#_?aK7!V='
        'ljhhL61%_MlS=VEn-fZRuZzaFtpq)GK%G;F%WYwa|J7k*O7KXQYWPefB<uamBRJ3gJSCyrmdR6wF9_l+U-7P=Vc4_-C+2M2Vb4tEwkqNozYM6E#p`mV%MufL'
        'i6|v0DQf47=_AY&H$)DP714O#redWrFr!|Co#9fE&IhA$zShiiI&$v_mb610v1<6)MURsu0oGga+Ok%JCH3677<m$>QZa#;(JJNM-|TPI+xGQo^@`2I5<Ik5'
        '(s=l$$rjBxI*nr4lmAub=1gHgsT(s^{p|Oc@Y3TVJUc1YgF4)ES^86CY0{~I&~8=z#!vzsIz?j7sP=;#d+D`~S;S-KSM-R-t7p9)Exl2XOuVa<V(NCa@tR~U'
        '^WP?1pI_?mbj|L{{=Mi)d~)pS?3AeGhe~jdFcldRhs9yl$+d4JjK_>y-A<&7I%RBQDr7UQ7Sw<1KrQ6Rh|hFwTD;-0!%l`&9DcWEQ2!yfqT`yPctSv7?ueyC'
        'L9L}oEB7T2OXhE5O^GTgy%&Y9&ZZXBuUMrTh%~6CgH-clUdud?{<<?NC%x84r%UxlIHri8u89s!O)25PKcYSgd+q2kOXk$iLVr6>N5&!Bz6Yc;<Gt@>EJDpb'
        'hFe)b@faA4D1fW7q_6X4DLU(t$|q;jCaba(mr$90{k_hUnVi1|8&hUR{gftyp{e`6C)&zd{aJgZlv7W%xosaC|EChkl}-hB{QH*at`^F5dn5*d^6*01WDUE6'
        'jrz!6A#D*txZPVOJedmHCL$7GPoR7s&)v_QOx7IM+#bvXBe>@9i|xVGcb!(Dogc7Ne!(^9_C2kXJ=S={c?&vz{4Nq)k^Hi{^q{asw6E)hg!$GfB_RW424W9p'
        '7pxr3=2-1&B_Cc<r6DDsR5GSC_(46y+O&o@zhePJnzpB8XavfqmZrfqdz?#7Bfm*tU1hKI;JDb1W3bvdJ#Mx1;xk8EpGm`ao=s0y>hUfS$Q`=VKcTF|V%j`@'
        'v6LUcB5BMp9b(F$uGcP?`Xwz{W-)4el!wIJrXW8~#6&nW9_7ApD*o#e2cg)7_I3Xd>*+A5YK;*Yny+baKE6gqAzs@Kwy7dVlXl^3jRP5~3SL!iBJ9!t=Kf#G'
        'N;G|`+ovb?h)trA=TzPqTKEnoLj2vw>&pyt1@F;(Ch$mB?FwXK1>A&r13uL0UUpfchX>YZFw4<2rokoo8dZdN13P|96*1mXo>f+2q@JZrgG=qNZR2gCc9*B('
        '9kP|D;@>%W!<RV^f4aD}JxW7jZeP$D``F9+%JHX!^N(!F*X_Dl8aZ-QExdz|h*(RFb9?8S6T;}PqkU+zlcZY7qs-om#0ZbnqrAy|9~h)!j^%@wTY(nbvh*XQ'
        'g-UqW;p>9HPGinLKVE-bu<z^_PO=g36y7!Z=SPB#fQRtzi?0jI+l?kaLf+RLDBq=4neE^1Aw<sQU%fu$LyaBmqLeVdG$G5R`2)`P=mR`JZVh4`Mb;<QFTo*s'
        '51g<ATA)9Wjr+aoP6y6h_he%@SN_$!lZXuLuOOWX?1ToP2J?=QrODjQ-TSAtdH9DF)!Gulgd3YLhdNCD%O4K}@+pA>{&q;fD?V+%zjah7-K%DJ3>hhE;E-R0'
        '`K(6Gg6?2VpZJ9$eZ-(nKIjMtK~OVj6TCp1aBRB)9wz_pgqNbpEK7X!g!p$r9=5H-{U_GHK;28A8ybMx1U>-r3(71AT8mVuwXg)OMFD6n(!mMu5rKA?^5qeN'
        'sT^&O6_uJuiTH(|Gl-xB5RbsrnL&D!B+wDXfx1JA#h;I0gR>p92aQpv%LgP_Yy2iA_|isL<C;Ny44|{)l(sl6!aixN2Hlhpz&K3=vA;lOMbI3W!NHt)Fk=TS'
        '$rv&;Xfo%b@Rcyu`AwuWB;oG=F+A&=9Mp{U<>uod&%N=m1P3K~2N*_U?16L*XHvX1|GiCs0!<|0PX88zYT`eJ#9&C|2Zpx+oIax1533U!CRWx(2|ZY0Vw^Wn'
        '37v0wX6kRU>nGz3J8TYX#)jx7<i7<grEr6tSHy5>wl%CtbWayJpQL;#t^-A-fTHX`QFT-|MLCwbSaO6pl_)q#UVxA`hAR;Any5=BK_(D{C{#$MTIs_H7VSGZ'
        'l&~BNT`WbqrAmr*i3>mVqpN!fkaut29N2fDQsE?vikri+pmtYF`LGtM1|Am3oJ<Nu<KsA{yI87+9eh^Ed6H_bpG>|lvYD)fUbx}R5<5LoB=JTC9N8t|j4>4)'
        'N_dW`E|#xuARc#Ej^`yYLS+r!AX|l1d{!`#N;TC_roI6t@Njnt23HDf(23A0W4sei#l2Gl+K+~M9<h#JV|jZw!52ib+6kCp0`>Jgk~hUNE-r5j;}PG}P6!Eu'
        'W~%X&PEX$w^bo^PE8+}Vk@bICk-D)w(2A6B^pSuMn-CHXIgdPrR?CqILI%x<Rsv=OWG0oSQP+pF?Z<BX1{VusVN$uBZOzP)OIOevxs^{k%DBwbz3QSGbLonp'
        'HP@V=Wp_<g(|7xP^Ww|@`Nb-D0o^gWM(Kn4yTE2xHNo>Ih1z|K0PhZzGt8s`%^)q(h{0FjzVK1=HOg1=XA&_?RRh21K)<g<{8vzyUlFZyG{f6Y2Kw@7fYe}f'
        'rwB+G@>JLYDUk(y_9F|ZI?M-ceghyi)Oq_rgywQV$vA(EM^@2r7C0~iXys-Cks8p72y3muG^P}LtCbQY&IgI17GD97ITz4s5@I(*tAj^)WKQ*9;}w97mkzN3'
        '4lX!s1cMVlQWbz207`-jgS8;=2iz8u)j;<KpeHo#pxuwLq+~U#1+ncQaVQW20?@D1EW-K<|9Ao!dZ9!-=|4sufGo=bWCmJvfCEIK3W$MrGRSOA9TKs=K{%!e'
        'WGEFR7K}z+c8Wmb$w?L@&!WYawm<``bp@^&EkHsJK<-^giTE`r{(88zOFXJ67T0v523lYX^sff!-z=0kKmRQN0ECOOvbrzF{i&#k;olnj3-deQ3gjerjnRMd'
        'h=PGuAJc!}{1J}-fUc8dvf2zBcQ|TeTr<{8vjz&T=LHflRsw<90WFbnv4(JTH6&9Z*Ttv}J4h4F&|w*F+(4T8SS7@)IUo-c2n@>n{|^>+;|joLKs~>rVarbZ'
        '0A}U}272cNy-S7?jT?dPy@n-F0KmXOZ(Z^W%*75L3+zN|A;@(}GF@#3bpFrNAO#Qt3b6i<0svn|M#%RT<ST!Z@(Bb>3c+UHzy?FG_aWDpj01%`<xCRK+mj^T'
        'glYsV6Z}Je008I@0H7O*F0&K_Km`E|LIC+85C9(pP<NAyz(dA`lN~j&99-g$-~2Dqia`#0kV7;fgyjoip*@AL7$7WcaDS*V3xlwpLauD!{;*>UxL?g3pnN<9'
        '#K<112D*XRK{pT=>yHpZ`wapMgdhMR{0WB;R3U_L$TgY_R6`G{ae%6Eyg#^pB|ss!gD~0?|2;QU^Wz}y{uS{Wtdg4Y`|fhJAZO#;Nl=UZv;>UH-iTbhB7OTX'
        '5|N^Ef;)k)w|hV-zIf^7i8wCv;#AA{kdTy)nA}5j3H(j4V{^WQ7aSDAkqTVOr2O;J`~~4OwlGGq%3B?G(R~U;Y-eGtvx}IRuuV*fjgR~=^%@^ETz@AtBS$|w'
        'BeX#~*oSR>oMTv4UWkrc5pQaWO2Vu5@Kfg^KD~le-}sbfw)AFue=SEl*zHH@)c(9tu4tKCYy7aD7)LNjga)-Js;&>%Xjp|SM^!f&t5{4!$x=R~soSa_F|%AC'
        'I4DTo=v;+iUt_nLf0q?Gk)8M4lQ@55?lqny+<)eocQS!H-sKYOL60sbD)#N0I4VkOeSk{zIpT8Jlapn_Q+)2+;tze&F(b)UzYp3<19oTqU#F#lt8=m8c5!lQ'
        '12@knmli=`jE7IUNf)u3_;!ORCG7)690dck$-daZg!uL`GmTB=V29SJ)czv}o^~+hf#MlhYPxm{ihyXDBbtM!fd-E3EJq2iM?>!Kwe5GFIW-FRV`fW>|G2-5'
        '8^HIk`DF)d?DIvNw~e8O**nd`+*2IEk5cf1+aA1m7|d+1VXZW4SH$PpkT<)w{V^h^hW_Q8is9VpeD((O>iK$^9Ix2p=8UTd%_Zjf^Jf~-t6e?B)-iiXhvC_Y'
        'iDSg)-GUaTu@mew-!pdgXvBxzdkI#J2`GM7yPH@p>6>#Wai^Du+RJeIfH{?9Yt}(~*x7s-_8X6;sgd)E>awN*+A$jB;_ao&`@Ef3p3Y7!hK>U+dCncAbw}w3'
        'BEl0M;}eLM&zr+LVf=5{#2(LHAJZ`$llsUQ$P&3M4~wjN`JBokI}eZ#hFoB3>o~V`b@!I0umAom&^k8qOJBu=!?rPnV3%MQEn%|24lq&uYXdOAcS2{dH$p47'
        'pNBET+o^8kgFVDw<P!LbpUpMUioeJ;@C`qkTcBr6@oZXsb_sQ6S`T$*^lyHNb7wnPb&)tftYLHtUqbuP7j2N-XBy@#oxu;&AIcjZCD&KLui8<!-iYA%o?p7A'
        'Zo3h|xRPH=nSs30t~c@u=Rn^YqkPhB;B%QdBCV9QbJ??+Ksaz*zb$epB+-pxasH8L;VP?zz~YZf*axX;e4b8^ey??IuRl9%o3n3%E_APnWeHG3`RExlf8<Bx'
        'P`IBWi?#N8uUrCc46b`DpIUjkR16rF`W(BUlPlD79eH(n%(54Sl|}abj4OKgOuK(|wYVdLbAQLQ(9AQw#;<vpSKDKkSX0<)%ELNj!rciM#a0+W<PZ@li!Jb7'
        'niSQOr=F->`%#epKxN{S)=-@wqCv+mLH;qgC4xSs!E8dBqLmwmKdLLY4u`5McMgA5SN<KnyICq?a8SaAzBPfvXwmSIs8W{=-FE!;+oKI^6#aJyqQSerg8Vst'
        'aG*Osv+65S7$&3rl&<5l@ox01Mndj*TK%0W07AdFq>@$!6aUtg(R<l0?qk!Hxaa$GXNaS5=A_BVr`f!8=C@ZknRVs8QnbT!n4eVU@#0cv0lLC=(<?ziuN0rT'
        '>kE&i<163G{LA0FcYpsXK{y&F_+lo`=rcA`;9hRxI5thy^w(09@1V)erHRgsym>um=;v*ikeCr?#-9+H#6IhHb-v=)cvo+8@wjhJNpMd88Yf%%bD3d9lq0Rg'
        'hY{;8_m$InR~o~N+s7_bY8WeYM-v0vD--8Qe-5gWH(^X!27;y9*@mSwE58rIg8X!aPUs{>E>ecuj$yB|^8+{SW}SY8QpA`8T7$b1ER|}Y8AX6I-3bl(@{8yI'
        'K04UFx54fu@pnX{_V+-;f)(+26IIJ9%=pLZw09YK<xc)(o1`n^^Tw`bSqT|v9WV7934UdLiD^{uyB1}#kk1}=RP-HxkPqx({T^!nQj2rUO!nV(C~FZ{(6&vG'
        '*U)x;$U9oEP*TKRPnJ@jtxyF9A5!WUxtF(S2&xBSE3S)M_(Tp;tlN*MJX|Trj}8(d+b8!tEQiHN2TO|<GQ>#zTzs7Ol-%otdJXkyW5PCJ`UDQU``XNxZ+uRW'
        'u#v_Xu4U|Dvqzou_O}pU4(jWzGukZOP!_#P-OIv#o5j2d-_SBF!`vu#u6`noeMLpQO3@w&w$8*q@^uLi7|&}{-D@VKm=nJ=D4$C)dg?r<-psMTPqq1QtvM$1'
        '{s#Us@_>BS%IWA>H6t|fK64dP^ZHZqH^BkZ0nO{ezSV~``lQu@!TuVHc#QKO1QLiU-Pq7mNml>aju`=a*eLXGhl2c7+SZ=5b{Sdptvhik4rOg*JuguCHuzOz'
        'AZR>I3|9(QMW4iNWe@Hs`lQvjgazGZV&h4xT?r$)&3N*YR)Z2E)cV&C88a2Ma8UHWR)a0BV6CkGE`LoGIr<6g>W|Q_-Wk1H6kNb@iY;^f_x$?E&qts8-4XrJ'
        'S_b3qx6VYi-&~1o+Z~B)I%MU}%(3g|nc<h*=+S?PL$9db8k}HDUgJp$dq2(aW8-k{IFk1#of4At`BFkQ3ZK%EocU66dz7KeJz(NVfgrY)OMRe`nz=yOI1ep)'
        'X@&z)t?$RcR^)pE)QJICqB`H0JgbRwlQbB3<Ux-T=uuUxhj4FsaV++Se)Ua1GXAr8CrLfih6+HbrFp8Lh=n0BC7JODakcczum;u4>^#D=REowete()*i>4CA'
        'ia-eFqFaSkXw1gydJrN(&r^(zl&pwRrRQP4m3rXC{SohR3oTZg!C{wVdEqP#y7k74ByQ#cgF}-F*7oMJzAs*f@rHAQ6X$+W;uodJO@W0Nw6kMV1+25<N;1tx'
        'FQvleanfPG7ix0X#!8Hrp=ze@u1o~5k6tNa`PhBGcyu;>N)GQ&zf|Nk4HCvHc_WAof0Y}U$=K;ilzP$SNHi%<uUoenP<@&ced)Wn>LI>3d+oO#({Dz2xZbKK'
        '-n>8kVyVe9@wh2KtVt%bqmoX|OOc(Vs;hEV)k~3CS=Fo8d2rR>@L(y)?^H1L-cGiS8{Y4vC5FjFcN+92;y%ei>LFS%Xa|Eww!h}zGk#N7-ToWle`ZX}h-}x9'
        '+z1_eJ8IY&DZNqlhhZ{uj22z@OGu#6y>amEp9-vvAgRR7{8XYgf0z%9O}K=u5TN`ib0$h`sV;#hw#4LRPOjqzSQR`E>Q&jqPRh_Cc`P1%_t~EY2i_mv6s0Ul'
        'yWhs{9O&12wj{j%gD@|-{qV@Ege#q$*+I>E7%MnZ=Y6l6n)SO=4l5;|In$ExKlb+6nqIon-50jBj0ZLGLA`Fqn=A+V<MjZp%I@);bV&+`*vxloj@03=+sPhR'
        'qLAjWnpv)o)LBtt@wt9+AX4|ZE1Z(OG%!~bTl3sqx^Q}&Sk+HNiv&Ez!J~GI+~CdrlXgkk%yov}5e`J#9dE!?g)C4iX+OYdvBom++w+PKhu<eyeSEvmx7&eK'
        ';_!_+<!y62I>%=^swfM5AuD%jc9#*EQWZ4n=E&YexRN)l&d?I6yPn3%>GA+sM}2T1z<qq>xzhb(H9{~X(s2DD8|T;qjO}^U7oHkD3it|=QnlD0XFu+%FIW>u'
        '@6HvXKHr@sw|cu{n#Hj;d)o?)qM;{6qw{pnH*wp$>|2*YD&2%+vMBZzLcw_5^gbu=1B`~HH!nQ1dK7~5G70r|<T;;v6jhQP1}GS;f4|S^;ytu*@Y;6?XVk+}'
        'xR5Y^BJj+}Q@oH+uUVe+rAJXYnQix1vTa$Nh-wqv2-l?-I2~?T_nRD6@{;o;yeW!%6tq3BzpTDc=`Xu?vDoWE`}!nXioS!t)c?VPX_gqaJuXtxT_3<r%I}(Z'
        '6q&HCp;1&13%@k@^b)7K{d>uw!N&yn$G2h*0qjjFD|z442eCL_=N(rxYM$K>JlUicY>ipj&K!t7^o%`Ozhv0cAD7>?@+dN9)A?0N7Pk9M%hTki!b622yIfFC'
        'Ld~$3uEE9&tGOD20d2cOUs*l-l0U0xV(oWJ4_OitteXD}VxCh!Z;jv9&*GajxP3M`2`wSM0d<T5VV^$qjQ)RlA`}oy@vwU_E^l9pYvH`Pe8D~+_)1I**CO_m'
        'l5?$i$GbidQ=(n6vT&V2M?(N?8=4QWyg)vnLs*$h3=TfkUF!I(o9MM-De<U!8GSmErToPhb+b_vhiUHBD-1f%g~D!E(LS{n0>XC=0-E@-0ydk3vGsP_$8YKF'
        'j;O27?f?~Rh<~fMJC5_FN%vtl(ylRcx5-I_;B6CS9}p@)X=`}9<osD8z>pQd)}#Lke#q(GbMUcIQ1fUaRh_fUW0)wYdaIYAh5N<_4%MAHB3VhX0Jc1+K|=^z'
        'FJlVChyZ{kN1|G~K9Cz>$Hr>!elN4x7z6`tC<WS}N4SK6&pj|nkliFe@V4Xy0%(Jl6H#q*J<x7m8uZe#buj1P64Kh{k9nDmKZQ|{`e4<3Ub1&1D|KQwEgLh}'
        'SCVEV%P9nD&~@WL4WyukuoVUe(GkgcPdhMo51X`B<mC&To(8CJTadd36g~$PPR(gy;8E}V{!e^?0>9;d4&Up!t+ObxswCJA2kkrmYq$u8do0SV150WCXLRfs'
        'b-tg;m(RX{A~@!9Z>>1&0k=>9^F&au{uyb{!mv`ZDglJ>rq=mA%ZK*76rL;^j+yCY&suj<*>_8O$`U@%H$<3$qbTR)!&aojDNFR7&`5sEI}il(4*&sw20_R{'
        '5Hjx|h<5-YH*VQsoh1fxb-W{3?}oZDRYJDxS)&!ZIb$VR+TcxU9^1Z>A`nQ!G1o!0?0{mPLtVN+qMRy3K;gJJ>R1~^S`gD7oGRc#!?Ds)wB+#Uo(gT(i3~yE'
        '!C%+dqxMb7S(RO^@ZE3yGUC6eIJP<-Ejbw9i=hft5O(Yp(3=i7>0H=Xrr{=_a9>PxtnDD}ifWfm7cisYI9PtP6lTBdFBDo6*g;r^6;3}(NHTXf1A2D~!Tf+='
        'BE=w>BM9c33V=!Qg<wt~n3as^ovsjE36D~NasD^{v_GdL7dZh=OC$ZA=157$QUN`@2&eB0uT)dn2@(Pq^&D#%$W|lT?`8>T({SK?uUm9@$=XjIiYo=V!h4*)'
        '$IW%4xZ2ob`Ka1JI86ZO=Tqn<3xxAn4d75jKscHZ&i8BxhXTTBv&f;YT6m|HdWV1_djF1Ns{JxdI0np1+<@>bQvgiN5N$Z-eMi=*Mc1>%LHEj~JA1?bch7@6'
        'd!CIX5RJQ=!A`1ePOd@~gKJgjNCbX1Ys|E-D8|Pc`jj7Np|-%FGxCP0c6JzS<|#m?DL|%KdaSt3rk6N?zqbH?*#Lh_7$zD3nRYvI&we*}3WaF_1&9<Pc*`5z'
        '1z2bS(b$csRxAXN>X9v=12H&z2zG&pd?s5yD+l|g9qb#GB@CYt{R%<QUbtelW&d#?DzSu!4B8bR4nQPs&{qxEZi0u&zbCR!ojx%j@(Y6O5;?4)<Z6&j0HmIP'
        'WQ!L76i*2SY+6H1Yy?a+1;Gh`iG~mpsW>g(xtD;(BGMb;F;F4WUm)EoXyei$B14tyRV&YX<^vU2Ps=>h0n@ex)2;!j=Q?qd?-+PNeUS>*kXBHj#l4S#7R+GH'
        '&SpXWW3XnvbU?i>c@!i)5P&XT(6qmRX?KBX(=TBtk#GW*-PwBssQ%B;5l8_`_y{1}vs6I1XN!;ukN|0Ld?%pa82-NF)cu~2suqreD803G4vsEhuk$J70oV&X'
        '>Yu&uSO)@dNBRE*rVP0Pu!jH1UdZ?R|496AVM*^nt^&_e+kr6BLc;h02%~Wo!-Re_C~|#YDHZtIF9KhG$oFn4@a0(S0I*c|Knb{l(0qCz*H_BvcluAGX*A94'
        'u`KBg2=~Px%Haw_4wI0>H)ROR6~d~8uvXF_tiKReID{1`0=fSA@xG(3ISy^3v61%9)jl|af1XP&HZ0#{&wwIMp@<<U;-?rCaRPx4s{n8cKM4E+a>d9Ld6o*Q'
        'F_QHZmb>_mlN>Jss#F#74TOAY$ROV=2=>-@0IS9d!9IatDIwQkRWPXo0MoVSI*9ds58!k`<tRdNrrA&&DHN9l#VJTbaSuS;)CzdjsLurr@8&>5o}Tv|=ch6;'
        'n29xL9dn2YG%?nrrAye}vAM+A!1eyI-$}!2O(lI7S4PU00R*zRCV6Y1=6q+M@Nkv+aC0VLyUWtBC705WGh@nwHY<tQ+iuA7^j^BpY}p<2G>iTG#Y?K(EAI~j'
        'AFT!sOfJqIN;uNKN|fqAMkHLBl!|k%eBQ(!p+WK7=6-dVbh=eJ=I7lsv~qfipS`Uo`{ECFhJMXl{Pl`k+Z^|xOAwFj$yO_k_*t0&$(NmY;nPCulqy2cFTx9j'
        'qzz6{XXV0q^BUG}_lT?PwC&+lc7*MNvk%(`$McLWR;!IImST*J<~mI%*J_6F&@yats4>MRI=S$?KjE*UxD1su`QK_!lF;W##Tk`uuY(47qtY6-YopQ?RG3G0'
        'uI;Vkea4iNb%OY4)coySmG(cm2Bo?2(e!z0j58zuJi>EU6Cf;%{1yRY3E~c@XN7PU^fEbc?xDF1$>yHfUn32#E_c^3e_VBI_{mt1Rx?#%$P!QbBPfyP=pV1+'
        'vaX^eIK7t(#F+<i=zpybU^{=4wL9ZRjs6>#bfqr87P!(wh&0T<8pZgDEumB%g))l9hBN<Moln|`_ZNA<_hr?f@yFySY20KeX-;gYLgx2Tg;urDo%>DXZwc9J'
        '`xajFA@8Nt5c@mNcEW}|B2nGzzDg16^r;8kejhQYQ_YllAQs`@zp94rET%*}c<L-IvC6H;Cb_x<@`~qQ<sLjjjqUHElo0X@O1?h2+I{n7PuMi(ag$lUZ00HV'
        'L0u|~oW|>6!;$z~uR<P2CKf4@koMTT`uI3Bk>{=t_8U5$w^7*9iWZ$gKW)&cC?vK=Ixy=03fQs^qa;P(NjxFe`Kf*f_DuRVgKix9GOKz<k%}Lgpg)gB4;Ce;'
        '-j5#{%8gu?feC12*x@mxHLyxh&=nN?=f4|MA;1hQzzlNOQH2m$*lQyBz<{kGKj=}rFLfDOB)%>Z1<O6)!i?>wf4SgyJu!Ff_omF|YHd5U+s0Z{W!LXSpL*g^'
        'GF^^71^I4#m*LeEcPX>8=(kl&B>k@V;=uKGbr~9-C~Rw7_R|UX<Fb~6Q{-ITd1DNbXHad-pr1?7mItlTI*M3|Wp|4Z`48(d?K%xz!tye-jxqv=9d+830UwN0'
        '>#I7KTRGEXuK2EEsgBvxU4AC|p<F%BH2MjxCz^<uX^|F`o4K+}6MnWWDR-k>iOkZ8M%J2thijrMJAWY$IMAb!Ho~3A!A@P#(m;2$agm-6w8MuUO3)*i>91ss'
        'B62;@t`5vPp-9|k@F6pdR}GG~7RV8eI?BsNFz8eHUW$0KDm9`t-<0)<S2bDILj`Gzu4<-1UJtT>(q9NLXkbItuTVl3Sy!`*kNTyYX-wEK!(96KFjXgPa=<_~'
        '^>prfR$t?Yem8V=s`J3IxP{(Pf%CpNNxxwXs_-eX<JGrTW#8ASEnMaA=^0l!@wS#_dronkc9*-J?^{j~=L^2o<G9*rN%GL=_j#JxLbKTH-D_y*{ko-;UYume'
        'kN~CcI4<n!o5V4#d7K_gwc(|1m%;Iy5~=OxZq8~O5rh*C2U(6`mqX0h_SqBVuV?Cer>S9Hh=ttZ^W)%A?%EgLNnDC(W>ooT??bYpr$drjY1&(xtGc*w6U`FQ'
        '^Qq0yxbd9)9qD+8vR)Fm2K`aA$b8~-UsZ#5^$8kP^80}L!eaci`a=Hp)>)(-<z&4W9-8n(fw9q&CuPWyEfr>cVF6(N86RN2ct`*TydP~N+gKV#8UpBVAwXUj'
        '8R7&Ds0t&+7RUXryZlZs=d8t&=!cB9HnA;ZB!uhmrKmmd4(bp-m-pYp1xx+bWy#Ke5*ulVXHOVXPL3eTkraO_+RZK~{le$Q%~6qb#)-@lEj}G3EnI{4^eCI0'
        'c!yKYozoN12iiYVN}@NvTI!gWc1ik@tM#u&ZGLqW3NAI<TGj4)A-bdQDx+T_==;#G-{;|-RCVo~qbrl^?>z%uI<w3IZH3lS`0ec7lpz6P(Uz2JBiQY&ryL)R'
        'Gr5`ZrOvDI(K37-@z9!T>DnbYOU)?PzORU64mAJk&)dY#KWab^C+GoI&7uh39itA2?e6{~JR5z!_SSw=emomJ0<iciJYcaxz^c6g%f~tb6m(rAlS3Z*=d!e0'
        'qta7F68e>CxM1)@LjN$X^lC}`a>_3;WrUw3!dc=Y(}dp4fuq!8Cp}p?(QiR5&g>-qG}2np-a((lnQzHyEZapPQYtp<?M|^@_=&aFaW06xE!*7RWVXG`+nA7^'
        'H-GWFtaxv!(b8|ErOm>bcZB_W8R6i>C4x&wzhtb;uieSRB}!X6r)t1!rNMA-g?Ip7H7FP{`fxN|HVy@d8|pCmEr}2&+}I*HRFViAP!U!vPoB5G<BEN2;u$|t'
        'CKU>taxe-7pUfg#0xM0II%3c&pQ$qOpTAp8(*=rLQ-ZxV9mACA<Od91+<E9}4S-)QDQEBdXRsxN+)QBW7lN^8hSxd9&0}I%>eoTe64gv-u{m-+!4o&X(HWHD'
        'FyyrFpiqGd@<9b$Hx-1Q5o-9=_S&~&!?aIrDbePcT9nlMUuE*8FqJ1m=R@y5fAA|bpo;FCu0TBK0m<Vu(945F^|$>CK;!|yupp2~CrUKARU!;lgeCER`-|VS'
        'C010SGFcGH3(kfyV3^<n6G(srA_+_YoJ&HS&;;V1UCmve5MB@XUDjML&0Q^IT%F+RE+b|6JSxhY5mEbQ#%c5~SNgtria-9Df^jVV^=C>j%Sktv{q6b%=AVr('
        'Eg}($2WDB~VqcXU(cpI#zO;V++?zfAD_&<*s^Lv!vZeML$<kj($F2)w1L+tF>@jciFv{NMA<f#J@Nesv4=SCLJ#ZfJz`0$&Uimi9PN?Z^R*JIeZI_Xv(QG@R'
        'c->K@f_DlHY=0s=`Y-A&ua-T=T`G57+Hq?ua6eYhli4((U3%c~`P*W!ZzEmKPCdV#iyoAUJ}xssF21;R9ivuGJ^8X6YqD_T64rRX7DX?49Hmq<&~;N~1zxFZ'
        'A8+$_VQlKSx=qEY#fJ06WGNrc$J-*fAIGUN8vOM!aA!up8XddPTYmmB8(Ax2xa+xl8an55#j)j8sZWD{R-E=}anSIx$mnlgLTLb3)4S-iV(n@*KcqbWM%h)9'
        '{rj_GFxTy#x3tG5E3218VoR?x3Nmt<k@_^zuJd5x)9yI8h3qQd1`m`C;od&8j{3AXG0@*jza1{xl7F6leBhPbL|-A4&dS4l?A<b$TE-tJep$~znHMuZTIij7'
        'n<hSX^li>QLdU_I(?}J!zre_}q1m@^yEo&Sdhc-4s6>F$W^M}uw}D@_?Fm-@%ksehZjjNT^ldOf>PvDOv4uaSM#FiU_`lijPZTy~zlj8cy27SKuZG)I+P$Fm'
        'h_`t&Iv5Hm@fZqTRk(ae&8yGH8mEFz-lD;Er6y^MF9!8D*<P%bj(zf!aw{=tGx~X72~A%s5AHJYNiSzdC*EdMf75H~U43z_bnK}9_lIwDckbH}-*M4)jBIVh'
        '^eROftTrYnuU5Kz)$iK){$<{&tk(3#F%WX3y5p+tIKc3w;VTcm^ACC6jndBm^*4n2T`5p$=J_=D<c%{leEhFr#y<v4U~ndX37M6?KSVoL-zlSDtMqP`dGO}D'
        '*UW`S<s!?s&Lg2btNEWrdO1fz0Mwx1YxM8p+DM1Oric{mP%t!whPs$HL)h*aT@LtP*@f>ft@2wooRj!lg&XHE5q4-}<r((o^sP1piLJggMBwUU6>A3Wz`-_i'
        'o^Zea3r?jmO_)a<t2WJ(NfF-SP;4|=zE~RIRdOP-cbhY##)`Rrb%3xLi+Zfh2rcp)`*3)VA_gZUpMB@fAbYo=0Q(87QNgl1Sx0a%KcQbO2dOT!QE8wfTcR~B'
        '?y&oS{@lAMd{?BYYD~=U^S<chX95{7N^(Wr+WU#FT<nQ_4%%FmI*wQYv#wXjm~S{CTI@TFgAD_QwF$$mT}y@WXi75clvTf3@8)Px=b4ULefL52R5-)k#mN^H'
        'Cdbp&nr6+^F8Ei~{jesv%V1dyDQog$%(bcwP8#wDC1dA0mzzbuJeqxfTODp%6jx$;+K%@JI9Gg#@wELou2v>pM2pmM9Pu~kz4`_?J`s_Ed6;}ekxs5Ce4AX6'
        'y81q)XGyK2M45x%f_~ee_4g7~&#ZGVK0o<qnN?aPlmgZAU29Sf@$b~EONJj?l`O`fG@V@rYh#Rjs(71K1-{Us*a?LgIUcnZSmBy>s8)-TMZN$p?TZP7b=O7x'
        'qhloMUgEjX@4^_&Car0~R_z}x&f7F{33<+=)-QEr>EFJzl5INLz6=aOe2cQTr|0n|GxPR3&RodhTAFIW!lw_Wnwu51IAQHQIogqImo@IJaU+C_;cz!Mc@6$m'
        'OWfO@`6qOjj>nhGY)kzC*QTbKnsA!@!;O56I%#^Zf_ITZd*1dGEY$aKK58`rsY%69*qi|}<E-2^KEsnyV8mZuVnkTpWR#WihZ~ZsBn)7df4G)^s%a<5-&gPs'
        'x8720Zc6%Dx3_ZJw}>f?^78p{oZI75o^2dPfaCmCfa6LJft(hVd};<GcFHY_yqAMYCF+s&McQ_1{789@jr^-7{SPj^VmP;}iwA%p%eD=BYJ*_pgBNT0&A1>q'
        '<881VT;;jpTK>>|$}P&gmziCKK#<{(Am_Y`thWTy_)hKgx^38X8z_Vj2JU8>3P9-70_iI#fTYuaY4Mmt2vp>FuD!z#22HfA)cE^)z-qkwAw5F|W`QW|wZOog'
        'B5yJ>u6afFz(%VVq>W$&MZ5sfWYAQ;6rVle|6XKNZW3=6KvxWAVfh@)q6C@+vPu8&X^);-d8K}_k!8(SBg+ccwqb)b0Mb(cmhdb2180pRXc+{-B)UNf%<NT#'
        'DPP}2*0ZtK6{hTaHLTtG@bb>VA$re)cOIUorni5Hhz2~4d@WX#67f1cT_8#Nv5HD+FH=&%J!P}F-X+p|6=8q&!r#{^RLCLz^<8J2fnuga*xb1D{8#r8;4b%P'
        'J^VeCqT>gYV(~SU!jVM!aZ6E3Ho!u8?=D{<)EcidsI&)t;_n(iFlNZ4`BVrKpAz?tps}cdSpR2aAj$|tL1qB_znc*^-b-jKL-G|82(2RNnbG?-g(*6BDO@z-'
        'fc>u8>w^=CXJo%b#8gS71?DV1GDSGk(KCcIrFUV;Wp}Ucp}b>7_4M|?6A^S{&R)fmdo>ynz>?z}1-Jh2PR%?Tq8(GA{bBKj8anc%RgO$jRE&#6S{*?c^^|yQ'
        '35{9p^^Mv1#;kK=o`B5D$ct9FUY$pSuRq49S@)>}oR>N>CC_t@AorphcdHxssT=njbK8yi&5e2H2K+c$=3zGW?&)c4n9d`I2l8EoRa$IRRpa*`=8WHG^7a<H'
        '^ZzwkwlPg!VHj@42pE={IodH-EHNw*ZEzEYW<s}a(C7%!3VpG48mAQp3Jk*LVt^&EC5UK|RNc^kQV|gvwNk5Vkm$gQipYnZ!kpVWGXxu`P^2@YyPt=D`?Y_~'
        'mHV8Y^X6Q4p2|>p{rr84uRH(#q~Yd-*I&KlW5(f(Z!q=}E@K>B58NsVa$1Y3l#^Cdm3~?3?K8H@M2`1ze3Ig?lu$gGaX;fJ-h5Ua7oj=z&&;Yd;TM!2iWfM9'
        '*JQ(u+XwXy6E^%h8;7(1QR;N6{v6)j;dV!PbK4$!3#w-lhQ_g`_-)UgVp;Un1JkRO;suY@FC*n4`|{1R2aV;O_P)7gUvx~mqsC&oazvR~s@0aJ4bVU7@TQ3v'
        'd)=q8Bb`22_(VFU!(4S28joYHsw=ZNvTaRU-*_Nk^x1;ZM{|BKEmwHAD81!QLtYN%vNQ_>Xx0{LR@%lr4ac|pnznx4)h<yeF25-I-Z!m*btO`mV}wVeE%0cs'
        ';KMIRS@*$y#mH$5URON5E;U})z|3#4l?kpNf>Vbj!Kq<e&}ThV9S$tJfw|zcpT@i0+LDvUvd%%`BarwaNi0C(9+KFPD#~iTf@y9nT=7guM3Wq#62Uz5Q;Zsw'
        '(nY0IK^9+t#T8`nQdo>x1yz7cSa1oa$~B52v8k_J&$H;xx9R8-yP*HTEu2PAr*SophCMQ^3oeh;)duf1G)lipr!(vzMN0GEOcGlQC5qfkslwxm-8j^WV$FO>'
        '7kGp&&Blkx8#13=UNlgLGJ8g4mWeX+P?>E;nYDG;_b&?3!B1m(EA)4&1X${hYJvU*)mpf^>gH1DFEdDBtk_y<SR_Y0-iUa5t#<6tx<+YHy7KU*dujfRLe<J0'
        'hkCGDmyC65s4&DeytRQhr8fC5c5@o9>JrXo*5Yh7I-7vAWf(Z#_dj--!!w*#ifh{A!=^^)!L-x2&cL^pJS3iyV5E2t{poicf66$KaWCOlrwGqWBAnc7EdL9h'
        'rDZ*hc;BUX$9%UIGlo88J;h%i<hYOGYdN05yWHo^8D}&8jPWn<;Vs*?6KhSVk`(AKn2u<6Nt!v5!;v9c**Q%suQ2|S@vr=eUJ!oB_!~Ob**X1Te)k!hwXI6u'
        'QZWHV73dRL^!`w}JfwT^&rs1C>Lt8^aRg&0<L88Hic4kDduU2Yb&ka4AH|g7;kxXl3`zu<=e+bIUfM^vVv6vJ62j{l-)HRe7gQ(Ow*CGfCerNspwTe#qrJX='
        '#ehEW<lEWtz;Ix`NE8SJiQbFbd2FFPNc1mYMdw@'
    ),
    'solutions/I008/02_large_02.json': (
        'c-qx{O>bmLcHQ29{zIeIIaHkUUVM42jTeRmZ@icu5LwKuZc3~ohaasT4rXC{W5FLVpsgU-*1{XZhS!4aKO<@MGaQ*rGV>+RsoS<@VHZZNsvDOt;+`8X-n-}W'
        'Wd8d1{=qlje0X?VKR!Kt_=n$o_$POd*PqunA69$&?Z-dbUOis_u)X|Yee<*(4ihhcIboir+8R*Gi|51b&F~sOyK^cT7ZWk}hMaSs`isvG>-+2V$D8eLqF?VU'
        '!}fUpboIxV_qR`vr{*z`#=n04`mb-kNvq@E!IOW?rvuaJKTdySF@V#5EPg(}{{0s(fBDT}@WbZ*_RIFCEYn@!>gnO}_Vf1sa{cgd{oR+(+b@srFZAo<g+5@H'
        'js3JAPFDDV+C1&ddn^~`S(~%INYUo1%}txTHY4e!0LD&ZH<98b)K~Lw&T{bO>GS0e+wZTh#umJMdf0Bpk6<_U;_>0*_TlmJ<L%Rz%~v-1=j*%6@78z2BVDA|'
        'eSLGiSwCLiemU9LcO%jJ8OEBnZ@b|3^WDw%aeMjc_WttfcC+1Fejfk5Idgm5{&>0l<<s@J@b=5q_VVuj_J{qoKCN#a-n_Oy-i@1cZ$ECM(|c@c>A2ND++2Uz'
        'uJ8Aek@aZ*<<oj|KUROW8#<c5+kV;JuXigu-bdpu-(5GI@9pomSAYEfz&bX!pV!x4F89mXjn|fOME=Xe<NX+ZynOuC-FATgbbbf=CBIyFdBvX^$=MnoZ*N98'
        'BdNQ+xBXeluLEOc+waEtU>!cMf4uzR`u65^qw#`us#B?Xo+nOBW&5+Y1MtJA_4UozU3)BEf;~ZSKl*gPkM!ricr`wKd3d_JyS;zeQb+se?c?{iJJW~z?QR2)'
        'GjLq^4bO+m^_R`%3q%hePHw0B?c*>F-;YlZ<NrSl$EVHpV|0(~;v7r6-aPHIUM?CzB$kQ2^up69?{EL)a(jP&d%uk2Z9*~ja*}_#x&H3^eg5AL@6*Hga7rvT'
        '-R=Mx_v*v)z+XOEzWJss{xu!{@r%<7?e_F{zq<Tq-;ay6a*?KnhFZ}Qdwn~;R)626&5Olw@vr$OEDdwJ=#`vN8>f<b{@tx@@f7~%o4i^M{*=`vT%a@caX9BT'
        'UN-nUT-_3^x?CN9N?P+pL7m2ZIhBq+{Vo@`+;U4G+j8uu>_CjyHB5D+xv};%;dhzl<sR(I)%~PRnA$~7X-awQ#ME*>d%XYRc!F-WciZuwamK&BxcVpg;`Mfa'
        'P`o_TPfoDS_Uig!oVKSgtUsoor&U_v7bkB3M>Dl~(&ky4vo;rPuG-wRxob0$v70!t4;1h1CQ_JCA!CKc5gJEm9I-OjF4|nRxoLCPW{o2ZjyT{b>?Tr}P&JO!'
        '+msqdY8<&T*Dl&zwYh0?H|tKuZUWLc(%?vgBMpv|#&OcybkaCZD|79l%~hM5Hg~h`Wb9D)?__YC433k*aWXj08pm1VIO}aXugtZJHdk$K+T6{$ld+qCU?O_K'
        '5%2A@@t3h?jbqk0W{qRk+caw&v&J!N9J9tT8yvI2F&iAS*^k-am<^6a<5)C~MdMgBj%8)0tlHePxtnz-V>bc8L<AEOOiUWbs&T9u$EtCx8ppaaQx<J*+T6{$'
        'ld+qCU?PGE2_`0uW79Y`jbqa|HjQIjnJJ4lS8eWQ-O1QZKrj)(gai|l#<6Q0yT-9=9J|J`ugsK1o2xcAv+iW<CLoxIU_ye4$-IY~ItQlE!J*Q@d;4ts-Mq!v'
        'tFbp@?=CJE7+hrLmE6@fu*D4wsIKa9Wsj?ST;by?A6NRg+Q$_?w)(MUj;(WE3mu379h@n3hMmSf8M~g?R6#Ih5KJ8eQwYISLU5%JTrC7w^uSd;aAgln-2+qj'
        '4Etp4v$4B*i?LT@Z^qtTTuEkma-h1(2(AQztASvOAebr$rVJYP+1TB@#n`K{H)HQEuH*(>#Bd?Q#ry*5GI7v+95f#X&BsCWanO7mG#>}e$3gRP(0m*W9|yz7'
        'VWpp1Fnk;gABQ(S?i^ld9HDW9#t|AvXdIz&gvJpXM;IJoaD>4T21ghi^-~I(kAvppp!qmxJ`S3XgXZI)`8a4k4u+3|;p1TVI2b+-hL3~c<DmICXg&^_kAvpp'
        'p!qmxJ`S3XgXZI4_&BU4gX3gyoD7bW!ErJ;&Kk#A<2dVWI<L&Ni#AtnZra?<x|6Y+fM6nm2}$EP8yvI7F>4&N#xd({nl+AD<Cry$S>u=uj@jUt4UXC1m<^8E'
        ';8-+{MdMgBjz!~GR%Xho%}txTS$8sa6A(;9Fd@Ojq;aeo$EtCx8po<}tSd8R(dMSj-K;wqy9o#;BAAe1V$wJ^jbqa|HjQJ`IJT9UvS@SF=5E%VjNJqT6A?^E'
        'FfnNyyT-9=9J|J`YaIK^Oj)$KYI8H|PR4Emf{6$wB$${qjxco&OrZl)>A;jaFtrX$u>(`>z?3^M^$uKN16SF=l{Rp-jp5^9_&69o4u+3|;p1TVI2b+-hL3~c'
        '<6!tWI6e-JkAvgmaOC6EfDX=-I+~Az;p6be#|gWew-|dh_Gawe#g*KEix@66xY!J+rtX0$d^8^i!^gq!aWH%w3?B!>$HDM%IP!67z(oufGF)s1R8s`OR6#Ih'
        'kmloH_&69o4u+3|;p1TVI5<8Ij*o-m<KXx>9QnBA05u;+&BsymanyVqH6KUK$5Hcf)O;K@A4kK-(eQCJd>joQN5jX_@Nv|995o+D&BsymanyVqH6KUK$5Hcf'
        'G<+NlA4kK-(eQCJd>joQN6p7k^KsOC95o+D&BsymanyVqH6KUA$I<X{G<+NlA4kK-(eQE9d>l0&N6p7k^KsOC95o+D&BsymaWs4!4If9t$I<X{G<+NlA4ko{'
        'QS))sd>l0&N6p7k^KsOC95o+D!^hF^aWs4!4If9t$8qHzKUw3LHI7;1nDsWz8po`0%o@k6am)tCY;ep5$82!S2FGl0EE>n6aV#3gqH!!MGiBB0rp?`~I~ltP'
        '2qq$!kYHlcI982g)i_p-W7Rm;m6@_=bJON-)}4&q1OyWiOh_;>X&jrzv1uHe#<6J}+saH?w7F_?H|tKuZUTad2qq+$m^6-E<JdKhUE|m_j(ugOEZSVPxtVn*'
        'V>bc8L<AEOOiUU_m^ufh(1EFRU`idBS_h`sfvI+2${m<`2d=Pzt8Cy(8@SrW@NqPJ91R~w!^hF^aWs4!4If9t$I<X{G<+N#A4kW>(eZI~d>kDgN5jX_@NqPJ'
        '91R~w!^hF^aWs4!4If9t$I<a|bbK5gA4kW>(eZIKd>joQN5jX_@NqPJ91R~w!^hF^aWs4!9Un)>$I<a|bbK5gA4kK-(eQCJd>joQN5jX_@NqPJ91R~w!^hF_'
        'addnf9Un)>$5Hcf(0Wy9y(+X`6<V(ftyhKCt3vBlq4lcJdQ}*`DvVwgCwf(3H<7}Gs^Nvk5gJEm9I-OjF4|nRxoLCPW{o2ZjxadF;0S{w435;>lp05B9Jw;r'
        'F4|nRxoLAZ>rTdQ0@66r;7Efb4UUt>anjp#(l|~lbM2zdRhyeOceCzf>?R<Xh%}Cq!ErJ;&Kk#A<2dVWI<L&Ni#AtnZra?<x|6Y+fM6nm2}$GV9zR**m^F@B'
        '<Cyg}%^Jt7am*UWtZ~c+$82!S2FGl0%m&A7a4Z_fqH!!5$D(m8D>G%)=BCZvtUDRI2?!=4n2=y%(l}O)W7RlTjbqg~)|HvEXmiu%Zq}WQ-2?;^5ll!hF=-r|'
        '#<6J}o5rze9NWrFS+u!ob2sZw#%=<Fi3lbnn3yz<UE|m_j$Px}HI98{rYzcAwYiyfCu27O!9)ZT5=>0yJ>1keFoh0Gr2|vyz|=Z0#SToh15@t6)H`s64P0dd'
        'SK7eUHn7DF45+T^ab=IIdtBk;Dj!$+xZ1}RKeqa@Wsa?LY@y>S9hg!_@o_MERh;Nmh270tjJ+CrGxqM{N^ZbK3>O+)Yz9<Q_rMfBijRZQtHS72Vf3mndQ}*`'
        'DvVwgr+QU2;39?#87?*hswskCsvwv$NbzwndQ}*`DvVwgMz0E^SB2B7!s%7v^r~=rRh;Tomjlpz95f#X&BsCWanO7mG#>}e$3gRP(0m*W9|yz7!SHb~d>jlP'
        '2gAof^KsC895f#X&BsCWanO7mG#>}e$HDM%Fnk;g9|yz7!SHb~d>k|%2hGPp^KsC895f#X&BsCWanO7m3?B!>$HDM%Fnk;g9|yz7LGy9Yd>k|%2hGPp^KsC8'
        '95f#X&Bwv;aWH%w3?B!>$HDM%Fnk;|9|z6HLGy9Yd>k|%2hGPp^KsC891I@^!^gq!aWH%w3?GM;d;DaLW7arkjbql^G;18Q#xZLgv&JzS9J9eO8yvI2F&iAS'
        '!Leu@i^j2N9E--Wtjv^Eo0~Rwv+iW<CLoxIU_ye4N#j^Gj#cAWHI7x|SXXAsqRma4yIFTKb`uaxL@*)2#H4X-8poz_Y#PU=acnCyWzpuU&E2d!8M_GxCL)-S'
        'U}DlZc8z1#IChO=*Esf-nX+he)#hf_os8WC1QQWVNH8&(_i$6^z!W+#l@3g)15@k36gx204otZNQ}4hPHgJ^<TxkPW+rSn#Frd1s$CW*<?s0{Wt9)GP<7yvQ'
        '{MhQpmN~Z0v4xJSbYMyy&Bwv;aWH%w3?B!>$HDM%Fnk;g9|y<B!SQi$d>kAf2gk?3@NqDF91I@^!^gq!aWH%w3?B!>$HDM%aC{sb9|y<B!SQi$d>jlP2gAp~'
        '@NqDF91I@^!^gq!aWH%w3?B!_$HDP&aC{sb9|y<BQS))sd>l0&N6p7k^KsOC95o+D&BsymaWs4!4If9t$I<X{G<+NlA4ko{QS))sd>l0&N6p7k^KsOC95o+D'
        '!^hF^aWs4!4If9t$I<X{)O;K@A4ko{QS))sd>l0&N6p7k^KmqM91R~w!^hF^aWs4!4If9%$5Hcf)O;K@A4ko{QS))sd>l0&N5jX_@NqPJ91R~w!^hF^anyVq'
        'H6KUK$5Hcf)O;K@A4ko{QS)&$d>joQN5jX_@NqPJ99Qn~lQoW6<Cry$S#Q&<am*UWtZ~d5$82!S2FGl0%m&A7aLfkBqH!!5$D(m88ppCSQ&w$m+T6{$ld+qC'
        'U?PGE2_`0uW7RlTjbqg~R*hp_nJJ4lH*M}_-O1QZKrj)(gai|l#<6J}o5rze9Gk|mt<01~o2xc=v+iW<CLoxIU_ye4N#ocxj$Px}HI7~5*jHxCqRmyCn^|`<'
        'b`uaxL@*)2#AM#XO`QW%=)hDuFr^Mmtpii+z*IXh<qk}}16SC<RW@*?4P0#lTin2a>Z%@B_PDyo6+W)=aix!|eO&Qls~=nD*gD4+I<C@zDRnd-N5jX_@NqPJ'
        '91R~w!^hF^aWs4!9Un)>$I<a|bbK5gA4kK-(eQCJd>joQN5jX_@NqPJ91R~w!^hF_addnf9Un)>$I<a|G<+NlA4kK-(eQCJd>joQN5jX_@NqPJ933A=$H&p}'
        'addo~(W_GHRjKu=)OuBFy(+a{m0GV#tyiVit5WM#Y4oZzdQ}>|Dve&1Mz2bvSEbggQtMTz^{Ui*RcgH|wO*A+y(-?ByY|*N!r%ylBMgo(IKtpay-lfc6kjbw'
        'tyiVit5WM#sr9PVdQ}>|Dve&1Mz2bvSEbRb(&$yG^{Ui*RcgH|wO*A+y(-?BtM+c%+|9a^v73NkBGNcc2FJ<ZIBOgaPa?cCPukmDyJ&OO=BCZvtUDRI2}t8O'
        '8yshYqkH^hjbqmPF>4&N-lkdOm^F@B<Cry$+2EMP_x;l7RcZ99G<sDUy(+a{m0GXLqh1y7%(M13Q&w$m+T6{$ld+qCU?S2u7K39kI982g)i_qYAFIZ(uFRB0'
        'o0~Rwv+iW<CLqX@su~=t!Lb?~o5rze9Gk|mX&l?iOj)$KYI8U1PR4Emf{6(77HbB_W^n8p$F6bg8pp12>?<>6(dMen&8#~ay9o#;BAAdMU-7zo4>xrVOrZl)'
        '>A;jaFtrX$u>(`>z?3^M^$uKN16SF=l{Rp-4Qz1(1FEZfT-oF5o<re-_x57^tFbp@?=G(723%xtp~1ywKsBX~;^S!asx*348oerwUX>?$RlK)1<KJCe$ql%O'
        ';X;Fp&47BSd+^>)<3AbuZ0v5{V(it}o3VEnS8@Yz11@B^*bJzq2vU3;jb4>TuS%m=rO~U>=v8U-syxxFLd2C^z%F9Akl|uhphEL;(0m*;9|z6HLGy9Yd>k|%'
        '2hGPp^KmeI91I@^!^gq!aWH%w3?B#0$3gRP(0m*;9|z6HLGy7^uS%^~rO~U>=v8U-sx*348oerwUX@y}O08F=)~izMRjKu=)OuBFy(+a{l}4{hqgSQTtJ3II'
        'Y4oZzdR1z@Dz#pfTCYm2SEbggQtMTz^{Ui*RT{l2jb4>TuS%m=rO~U>=vArps?>T_YP~A8UX@y}O08F=)~izMRcZ99G<sDUy(*1fl}4{hqgSQYt5WM#sr9PV'
        'dR1z@Dz#pfTCYm2SEbRb(&$xb^r|#^RT{l2jb4>nuS%^~rPixb>s6`ss?>T_YP~A8UX@0#N~2e$(W}zvRcZ99G<sEPy(+a{m0GV#tyiVit5WM#sr9PVdQ}>|'
        'Dve&1Mz2bvSEbRb(&$yG^{Ui*RcgH|wO*B4uS%^~rPixb>s4v=sx*348oerwUX@0#N~2e$)~izMRjKu=)OuBFy(+a{m0GV#tyiVdtJ3IIY4oZzdQ}>|Dve&1'
        'Mz2bvSEbRb(&$xb^r|#^RT{l2jb4>TuS%y^rPHg@=~e0Us&sl)8oerwUX@0#N~2e$(W}zvRcZ99G<sDUy(*nvl}@ipr&p!ZtJ3LJY4oZzdQ}>|Dve&1Mz2bv'
        'SEbRb(&$xb^s01vRXV*YonDnruS%y^rO~U>=v8U-sx*348oerwUX@0#N~2e$(W}zwRq6Dqbb3`fy(*nvl}4{hqgSQTtJ3IIY4oZzdQ}>|Dve&1Mz2bzSEbXd'
        '(&<&{^s01vRcgH|wO*B4uS%^~rPixb>s6`ss?>T_YP~9rUX@0#N~2e$(W}zvRcZ99)OuBFy(+a{m0GV#tyiVit5WM#sr9NfdQ}>|Dve&1Mz2bvSEbRbQtMTz'
        '^{Ui*RcgH|wO*B4uS%^~rPiy`=v8U-sx*348oerwUX@0#O08F=)~izMRjKu=)OuBFy(+a{m0GV#qgSQTtJ3IIY4oZzdQ}>|Dz#pfTCYm2SEbggQtMTz^{Ui*'
        'RcgH|jb4>TuS%m=rO~U>=v8U-s?>T_YP~A8UX@y}O08F=)~izMRjKu=G<sDUy(*1fl}4{hqgSQTt5WM#sr9PVdR1z@Dz#pfTCYm2SEbgg(&$xb^r|#^RT{l2'
        'jb4>TuS%^~rPixb>s6`ss?>T_YP~A8UX@y}N~2e$(W}zvRcZ99G<sDUy(+a{m0GV#tyiVit5WM#sr9PVdR1z@Dve&1Mz2bvSEbRb(&$xb^s3Z)RcgH|wO*B4'
        'uS%^~rPixb>s6`ssx*348oerwUX@0#N~2e$(W}zvRcZ99G<sDUy(*1fl}4{hqgSQTtJ3II>GY~}dR02TDxF@HPOnO%SEbRb(&$xb^r|#^RT{l2jb4>TuS%m='
        'rPHg@=~e0Us&sl)I=w25UX@0#N~2e$(W}zvRcZ99G<sDUy(*1fl}@ipr&p!ZtJ3LJ>GY~JdQ}>|Dve&1Mz2bvSEbRb(&$xb^r|#^RXV*YonDnruS%y^rPHg@'
        '=v8U-sx*348oerwUX@0#N~2e$(W}zvRq6Dqbb3`fy(*nvl}4}ny#JyHWu!8m|Ni~nI4h%^s3>Dq#-@y2E<UO0-zkP(tdv$66+~E2P(eZU{;9J!&dQjTu_$9z'
        '#-@y28Q<-&7psg3GAPKXAi|=8iV7+!sJN2X%*t4lu_|Lz#x571q*cZQ85Cqx@1f%B4Tv)%m2px(F0Yx@j~8XE%Gi{#E8}~p_;c}w_+q8B%BU1n;s&I;0jX|4'
        'svD5%2Bf+Hsct~38<6S-q`UzsZ$Qc$kn#qkyaB0hK&l&%>IS5`0jX|4svD5%2Bf+Hsct~Z8<6q_q`UzsZ$PRW@L~Ve*vhz{i=|B$$V>?-Pr3Dl3twC^FWBd~'
        '=2F<(v~bz4g1t@`V-UMPb1loO?3cva>cyO=sW;3GXl3D(UwoJ^DmkvxQZKFMg-<#7@S>n%xV4_!!egHl=8g-bDNpm<^4ym$?HG0ARM3Y*o0p5}FB47uqV#Fb'
        'xz|!>EEn^VzyZs2(NZbBrm>_s*QL`Q<7ps!G0mmqamiHXdFgWid4%3eof0!jJ_GqB*K9Ripw>1`DUEfNv&r^2PndBrK%R4}=((S*dXMwOJ}xvaf;sm-@^$J2'
        'wOjDITSmC0rP_KQm#>Ru;&r?1d}=FWeYKAX7B16?3&w`&t<+^8hePb(!&*|B$;7ts$tTM}uSgxaa~VfjEGNx#&#5h!Q%_vxIZds$8D-(pPG+iepU`^ged*Ir'
        'e0GcNi38$gREG_-a~iOW6xOk)rg@1Vjxdj1Rr9zr=c&wRS32TcTdVse_qq%W)5&ZDAu^}J>1?+7#A$5JIgR*pUZRM@ty%g-9h)w(=BYKD_)zT_${kY{z)|m*'
        'wDeJ1W^M}?v17)Ky}XRtF>L`q^^QsN!bfeHk;{dT+%rqa)Rt*jE?I6FW-gu7mdR%qk~?PUqBhLp%%k2f^VxOOcBv;zzI%Nhy&QRyI`ZybA5T*nhj5*lGU{B$'
        '8Jd?)JUHcx%xN6_X?NC^rO)(s26H@qIHz$8<MigddwWLh57-QpGEL?5j=Fn&M2*FceV!Up89TM{>@wvr7ccU7s*F89Fi2;Cy=<U9j^J_J=W$MyaR8rPr=0{3'
        'j7QNxdOSgwPW`Z;d@*jwY4>y<o9JxOuaBwS^LbLw=ey%$YX9UIK=%PRJKKEb#p81v@;QEYd{ph8i*;<-GV)tH&T%?CtM<>KbbJn-d*yfM%H8Yp=_?1)-P_}8'
        '+{3$k&f`9BWgISL>BJMK-F-ZcjCSTS9bL+}i^thA-aB$$I?X3eX?V<S+#YS|lTYRv?^@&L8E+qT=~GVE)At)5iPO@lo;bB}Gh=M9-p{Voj!xr@${g2P9KCmM'
        '53LuU-R2oDU*+uPd3$Q@yqM<k-ZhVXn9kzI3EF+!svH}8T<i=19N{L$gLvE-X~H?+m`*0#oebk9Yqgw#fceC098_cf=kY#rel4|sDEH6ugreL(rRAlQ+CTa1'
        'LTUq{%u6S=ftGhN<p#=UK4Jr<zDz0g2EtirY6C6a$M4>rVapvfpZTZ_bhZ_#H_+V9oaFvF^HIB})br`o?n!4@zTZ4lmDC%*F{+Vy)D+{q-aTQ*VY_fStQ~cf'
        '6l0@~eLtS)ShySx&fYJ^Rw}z)(9<}#7e4dbWoqBO^NlSqoxZ;F_?&7xm?pM~WlBqra-3;ASL*Ju*Uqo<vP&xR#du<lH=${icje@j>WxI%$35o2cqWYZn7VX%'
        'c}Ah(g3~BnCf1sWrO(S28PDW49vQ=DyjPTVntq;?QoFGFe*cferMg`7>mzEcdiPu$J2&m#yw0YZ-j+S>9`+px<CtCg%x~+Sc9m$!z2uX32EIL=b`Q#n@isYg'
        'q&-b_KJkItE_i*jDdl3^S$P+78m|gm`0&(cyx7cblnM*n@cLr2_Zcs|b=2l_&kL9N)MaY9?J7*vg-<@6s_xFi@q*kIE@inI?8?vi>@xM#XC8=5yN$kZX(ujq'
        'ygZIqn|4x=z41y1my+7<on+3-m=4=zyf$6rvD#5k??{Pu=7bZcaUYERIo{>-v~=RpX}qP6O+FT#xy%Hn)9Ko7RT$^R(q}&P83*dPxyQy^?ghNQK+YF+_^_0D'
        '9yi44Y*ZVDdc$DhqV@}!7d~pgw8bK+HVpf;a8dgu^@WStFVpfWYP+0WMQ)dchuST3Sx%(4OFDBB+hy*hES=PLnV0y<-NLd=gxoHz)}@o$E<Bm-SV)bB&hQy)'
        '8jsdI-n`D7j*ll!Z;z+bv*d2^fExSj?E!UmrQ;)Nyx@*=y6-aEmOjTvR2k#rF^ygI!KKs5Gpf8kqvn&BSl%rkQ~CIqI=j-zbE-}wyqD+Hv~)UoP>s8CK0K(-'
        'f;)Lswd14e>`JfoRBpRV?H->wpO&t?TRy9HuYBW8q>c*cbQ9byA6DaL9PfRj@;ZHK=H2pPHEQIsxT%aM)^wiX<Kv2Bi_dj;^Db_GT~6^>PW3)&*6{*6UcLr|'
        '(=zV2XVxgRv3nOD)mj>hI&<REX;&yM@3gz)Q|sU~jlI2l!>&uGdEqpwpmEEdvRAx2KDZ7}V`tB!(oA{jRL<6v`gkeq^U|rFII-<Ya#WNvr?zk!2^$AiPFy<m'
        '#dMA1<q5r?VR<-_rs-n8^LL!hcyOOV@Vbd!ymA@;+a>1AiHl2(6LhQ|?QG?*htk1oEPo#7O)F<!^TKQQ);CI{v-sp5qTEAdT{_7<gr$$#Ld4mH)D}u*>7#bg'
        '@;Ia1K#6Bgasz=&C$)i2NkQHnpJ$5=G~;aDas!<QCwEXQ=U!?D<+Jeg4m$IZ`{&F@?Vja1ENZIl`u<9OqWIeY-N57qW;b9bFK(c^f#wFf4KUde8#`?9u+hVY'
        '@4$z{7!G4NjIpwF6gN=az{^8BU$p-AXGem*^Xu*c4suw?VIhZw92Rm|$m#Yw9pr}tE$>;B@vvx^%dU&@&dttP+(2~$%?)%LRk9;CV23y@;<SkS6J~OVPj2^5'
        'Zj(<dJIBlKpXBin9LN8>t9;6+q53<&>MqdSK(}EfJ7Ob-4cS3HS;!{~`RpJ+{4V3%E~ZlJocr#-CvSIeZj<|YJ7aMJ)eST^&}~%7j@W=5;<H73wusLb@$3-K'
        'Zj)z+adx{uJB+i#I6I89!#G=vU$tPY7imXZ?-+`->m0xLvk}9F3>&jUyg0;*L;Ro<+jSA=GLNcu9xwGLFaK|Dv-^3wl<EeW8|XHwWJhekun{}Ni$%Ox#H&NR'
        'I>f8n<JDnYS9bE^2AUh_HjZRRY={TWpkIvAY4<)fm%gK!-uu~*VPkfPH-~t0h&P9LbBMQ<oxHe#>IS-vBiRufB5aI@->YsHZ9M1Oc-XhyZz<IGel})@cz1|*'
        'hj@30cZYai*~yC=sBWOyIFcQ)A;QK88{}(8?*e=NZ<N&;)5$MP935SOVoOli8Wgq&g{?wi%TU-l6t)nBtwdo<QTU1zzT||jIpK>=e5LAy1>6^;z9RJ{>Fcjv'
        'Ocyope(P!XTT~S%Wb@In*h^G9((Fk0fhRxYLx+zYK6s12twDt<?l>~pk=c&;6%;%2LhJ8;)3<b@^}g#S)c20fUZVTJlOOV+z{d_Byv6@ek&YP0VKt-V(%X)j'
        'e(y(ng~^W0cEqoz*pX^SnjPsr?&OEyhdd1M(OURzbt<HG$C1g7%yz`DpxBXWN17e!hgZX1cE7t=#@k5U{feasJb6q!DDbGj!=mwrV|?KlUpU4Wj`4+KeBl^h'
        'IK~%_@r7f2VHsao#ut|Hg=KtU8DCh&7mo3TV|?KlUpU4Wj`4+KeATDhzYTOZ;4p^87#3q#jA1c`#h7k`(_u`9F;{ku;s&Z4Xl|g}IFcQ)Av%m{F{Z_s7URib'
        'Jh=@%IgF>3oujyc>IRw{=r)dIM{J0&F*=MVi}7SJo*l-s!+3TZd|uf(iW{hIpt*r=<4AVIh6o!YY>*CP|1iuB<Lofb4&&@Lcy<_PhjDfoXNPgN7-x%dwisuN'
        'akdy|i*a!n7l(0i7#D|eS=q^}8)$Bz+c=UPu_4072pc49ln&$SFs=^c>M*Vj<GQkw7dOz{K(}!uJ7PnGjS)6T*eD&w&0*Xe#?4{e9L8;BCogWGx`A%vNOr`A'
        '2pc18kg!oYjJw0QJB+)-xI2vd%1&O~Ky?Gn#*yrZ4G}g**dSq}v^9vW0AWi&*cuSF2!yQyVaq_+IuN!HgslYO3qJUY55DAsulewmq7N2uUl00%&{u@MB=j|*'
        'FA9BC=*z;d)P-Lu|GrZHeWd{O6(DR0=onU5h831!g=JV_8CLm?0LPJLN4k$R`5})2e6aA*TEJ~R2wM<35*3z2g(Xp8NmN)86_!MWB~jr?RCp2<o<xNwQQ=8c'
        'SP~VMM1>_$VM$b25*3z2g(Xp8NmTi50w<9sKjcw>hXEc34LBWZO2?Ygv8HsaDIIG{$C}cyrgW?+9cxO<n$ohSw5%yDYf8(S(z2#>tSKF9O2?Ygv8HsaDIIG{'
        '$C}cyrnIanEo(~4n$ohSw5%yDYf8tO(y^v=tSKF9O2?Ygv8HsaDIIG{%bL=%rnIanEo(~4n$ohSbgU^IYf8tO(y^v=tSKF9O2?Ygv8J@FDJ^SC%bL=%rnIan'
        'Eo(~0n$oeRbgU^IYf8tO(y^v=tSKF9O3RwkvZl1GDJ^SC%bIfKABNdsoE^s5VVvCt&kp14FwPF+>@dz2<7_d`7UOI&&KBcrF)j|{;xH}_<Ki$bD?5301I-O|'
        '8%MGuHbmGMVS|K?(qUX3#?@h59mdsRTvvAT;s%-<=r)dIM{J0&F~SB38>PdzIgFdbxH*iQ!?>;N<i!nCH_&Yy$&T0%VPk|15;jVQad#MZhjDipcZYFb*~yC='
        'sBWOyIFcQ)A;QK88zgL$wg#~kAZ!T;TLZ!tfv{B|Y#9h!2f`MDu$3Tu!3SUQ!IymSH6OlG^uYq|>p@=-`ijt(guW*9MWL?>eOdUGy6`LI-&g9tuM~j30)#CA'
        '9cxO<n$ohSw5%yDYf8(S(z2$stSLQfO3#|ov!?W{DLrdS%bL=%rnIanEo(~4n$ohSw5%yDYf8(S(zB-YtSLQfO3#|ov!=AHDJ^SC%bL=%rnIanEo(~4n$ohS'
        'w5%yTYf8_W(zB-Ytf~I?hwYc!%~pJ9+pB%QfXa(@@(b9<4`6xq+OMUzi+UnfJ$|sktJh@an2mkE);jM#Uhqwnkl)R{PgBVk{X|fF{D`ktuYJmLxgd5QZL|Mn'
        '`IAqmc=dYu$oq*G6PWT#xW^Bcc=g(+vZagZ<hO|HyKBKh3O7JE;E;oZ&g2;;&*BMwu+!KlW1o%Pt*01!HTGug-Nj`Cb`isc3>Pz8&?XBsS)j=RO%`afK$8Wo'
        '+<J<!S7UF+-d$WaU>7l5$Z#>k1^q4ykKf<^AineFV5T-t+B|EsnX+he)#j$n-Gq~j-NXqKC`_b~p+dt54I?y+Sea{QZ7$kewYh0?H{m2>H*vxQ3KOY@ks3y7'
        '7^z|8%3M2ZbJ6Ci%}txT2`3r5i4!JJm`LBlc>QIgZt52^wRzHJbM36nMVqTOH*M}FoMh}KPMAPpBGoWL!w3x{G>ll8YiDgP+FZ4{X>&K>Bx5&m!UPHvsfLjn'
        'Mrs(TVdTnOJ8N^%=Bmw2o4W}o8M}!SCQz72-@*7Nck5q?;^bgHd}r2l{P3%tu8(J4FCPc7`>gA?KRkY9^ug({py|X34gJjP@O^Oo#48;?2=3r?_|~oYt4=SU'
        '+qwT>|JOg$@xv4kPKR&hYKujkhxhUkVCNv5IUT;WtDHEUe17pOoDSwgcJsNN#(z2l_x0K4pX8O*9MC)B{jqg0Q=2Dkp0(Mmq-b;1=BCZvgyX_Aal!-&6Ddrn'
        '8g**asZpm!of>s&)VVS%DcW4MxoLAZ;kYnOoG^jHL<$q?d(=1P_}iSEf5J{<j}E!bPdeo`C&!$aq!@cO_Gawe1#QuIcT8>EIkov|2i4}Mom3llRBg;zwK0d)'
        '#++6gb6joAd9^VI*2bJz8*^lB%$c<@ht|fOS{rw4ZQQxFaR=ANom?AtbZyMpwK0d+#++Uob9`;g`L!_z*v6b-8*_wh%o(;ZhuFrQVjFjiZQMDwaR=GPon#wx'
        'l>KmXyWYGWWhGy<c}g>;w)^&@cJ2i8!!-8&^5%ZQ<3;D=w-3B}?blkSi}}Rs_-QGxUT)#V*sHNOWADcPlCHV!KGOINnST8I={LVUIP*B3Pr^99^S-(5u`0Ys'
        'CvNFI($gy~ewvT|4!grA7uN-NVpfgb`y=qx4r8aWPsTnQyIW5&_G;|S*t?6%2J9k+3mGnExS&lIXtF?)1)40-WPv6NT)FiWW3R^EjJ><KY``vJxRBvuh70;#'
        '7H&R2K8r7UKA5S^FQ1>sclN_8$+<b}s}yan+T66cYxCjYdT)OTbb3EvLOpzf`g{A!`{?-$&`3ffiFe;ye=yJ5oVB@VbJgai&0U+{eT)68-NXqKC`_b~p;E(0'
        '4I?#-T$yWUZ7$kewYh0?H{m2>H*vxQ3KQu&7$3iXhU_LiLw1v%A-hS>klmzb$ZpazWH;#<vYYe_*-d(e>?S=!caxr>yGhT`-K1yeZqhS!H|ZI&oAeCXO?rmx'
        'COt!Tlb#{FNzahoq-V%((lcZ?=^3({^bFlidWP;MJwtbso}s%*&(PhZXUJ~SGh{dE8M2%74B1V3hU_LiLw1v%A-hS>klmzb$ZpazbT{c4x|{S2-A#Ii?j}7$'
        'J;guWTz~id<K^S^=dJwijq`B^<5Msm&7Xtu5{%biyanSu!Y4%z5rT*yM1*0S#IK`>Ad3jHh#-qtMe~<nyawa1S!6DKe*H5Ysj74T9$YWTDx$0+$||C)BFZYF'
        'tTMQF8D#Z%49<P`U3GJvr#vd);@qR<lwiCD<1HBP5gaLUhyV+c$|$MfdCMrNQ;^gtxRs~iR-IPS{I6L=o_D_knA+6lT$q~sff`(}1>-#eBt;GpWQZ^e(mF+H'
        'ouahPL0XT$`#aa&_nFqY5Aes|j^8kO{sU8R!DvAx7_Y&23&wi{NQxXH$bz)aQCjCHt#g#t9Hcb|cWVx^n1j1H2U*NP7ITor9Aq&^Sv(Q3vNYzp`^wB(P>)|;'
        '_3j5E$Pi(M2(%!pCCF+CvU*g(qPJG3+BlBS%Hzj-pZm|j^`iCGV7vw6J;EbJ4iRFAAPcfuqO6uEt2M}K4YFE;d$k5xtgC2!B^YnPc#q;wkwb*gTNc?-dYM^M'
        'p1|Df4@8(D0xigD3$ogRthOMlEy!wHMe8fUcn!vT6n}~wB7_h@^p-`mQghvXPih`7g$ectBG7`Y_8_Z0$Z8L=+Jmh2RkXemjMreiMe(P|AwmcdM2IkY%OY#X'
        'wEI%@HVT396sP@(fCq@^CPaJ_BEks~<AjKELc}>CBApPiPKanHgtQVuUI`(wgpgT6Of4ZwX-GbW>{CcT9r-6txr~jv`v&*i*rwV3M2Rk0BZn3_^boledW6^^'
        '1P>v4QH~>~Nr<!GIZTnm965xGERn-&O38U@<5@OdVWvLSGTWbM(ItC`Tnarxa1nxs5WOhJN8*X(?mNZH?%UPpxlQ&57+rCS9OlR&Ty%*XYUI!&haLi#LJx!<'
        'A(#lkic%brP(p$J&S8oi=ExyjWQiPV<j^9A{#M3}s(e)DrMKQvt;HjkLTp2D5u%F_-mm5uK|c>cKMz4a4?#Z<K|c>cKMz4a4?#Z<K|c>sKMzqq4^cl4Q9ln+'
        'KMzqq4?#Z<K|c>cKMz4a4?#Z<K|fD@+0*%W55|KmBFZA7EF#JxqAViHB7=LCK^7Tgk*jF_5{%biyanSuia$jT5kf&08D)`C78zx63bHr__v#d6aau+5mtedG'
        '<1HBPQT!=#h!8>qQIN$c%HkAdaSpOL2U(nhdv#t#^Os<}2IDOl?@|0Ia)=N@1Q8;Pf-Ht_KRL)^4zieoEau=|%|RA(ki{HiF$Y=9Q5JKQ#T;cZM_J5K7IT!v'
        '5@fLiSu8;oOOVB~iq=<y@fM8tDE<^VL<k{*2oXkzKnk*0gDln{i#5n%4YF8Q(fUd--h%NS#h)UF2q8oeA;Jg|NI@1`ki`~cu?1OdK^EI8T3-pqYcSrU_*3K%'
        'A%qAbL>M6gDac|Eve<(x_8^Nr$YNhb>np){4aQp(e~KI;gb+c52qQ!wMOA-9?jT}!5Yan`_#H$94<d#K5ygXu<3U97AS7`RvN#B79E3a$Vj>4oN<*qA<a$D~'
        'CuDm<x+mm&Lc%9xd}7KcrgUOXCnj}5RtFKS6Ew>ZHOmk+%Mdlo5H-u>SH!(@Xput?fl8rAh$TX-5P}t@G~##=kvu^!3{fu(Q7;TpFAPyH3{fu(Q7;T(FAQNX'
        '3}G(}VJ{3}FAPyH3{fu(Q7;TpFAPyH3{fu(Q7;TpFHC;v-Fu)?=n-Ox5KM$<el?{GT3-xWUkqAb3|e0dT3-xWUkqAb3|e0dT3?J>UyNE`j9OoeT3?J>UyNE`'
        '3|e0dT3-xWUkqAb3|e0dT3-xWUkqAbj9OoeT3?J>UyNE`j9OoeT3-xWUkqAb3|e0dT3-xWUkqAb3|e0dT3?J>UyNE`j9OoeT3?J>UyNE`3|e0dT3-xWUkqAb'
        '3|e0dT3-xWUkqAbj9OoeT3?J>UyNE`j9OoeT3-xWUkqAb3|e0dT3-xWUkqAb3|e0dT3?J>UyNE`j9OoeT3?J>UtEQ6KRL)^4zieoEau=|%|RA(ki{HiF$Y=9'
        'Q5JKQ#T;cZM_J5K7IT!v5@fLiSu8;oOOVB~iq=<y@fM8tDE<^VL<k{*2oXkzKnk*0gDln{i#5n%4YF8Q(fUd--h%NS#h)UF2q8oeA;Jg|NI@1`ki`~cu?1Od'
        'K^EI8T3-pqYcSrU_*3K%A%qAbL>M6gDac|Eve<(x_8^Nr$YNhb>np){4aQp(e~KI;gb+c52qQ!wMOA-9?jT}!5Yan`_#H$94<d#K5ygXu<3U97AS7`RvN#B7'
        '9E3a$Vj>4oN<*qA<a$D~CuDm<x+mm&Lc%9xd}7KcrgUOXCnj}5RtFKS6STe<wZ0g&z8JN>7`46_wZ0g&z8JN>7`DC`w!Rp)z8JQ?7`DC`wZ0g&z8JN>7`46_'
        'wZ0g&z8JN>7`46_wZ0g(z8JQ?7`DC`w!Rp)z8JN>7`46_wZ0g&z8JN>7`46_wZ0g&z8JN>7`DC`w!Rp)z8JQ?mS1kVbNJ2P?ZegWmxssu_4Sv>%d6YZcQ@O|'
        '>)S7v_fKDj=dTYJy8d$a^mzI3{hGN9^M~|tF0HSpwENQ0a+T0p+x_1bQ@(2JQa-VK<fd%OdYWq9Y%0od#HUZ2;WA%+c>8q8?T;syo%6>}rO$o$k$mf^^|@|p'
        '+J2n#ROe~lVw<robu&*_SD&`)PajjN(>9l@k8{eKR_fbjA8v1c*xsL9dHPh=o3zazE5^mjW~x`8+NUkcxZ=F|Sf`JhkL#<C8*V>dO=Yu96Q=$NBZRAl&1QPL'
        '^8NOQ>+PSMT=}YU+I+fdHRbU`IrnXAbKdlvIe)t9dBRo2dd7D9v9euZxTcOZ+W;!nE#Izub-URfuX{j#*#Gvw|BJu-&wu&XfAyEY{SW{A+i(BwfBpNv`;Y(T'
        'xBu?H{mp;+m*0N-H~-_${^n2r?Qj3|U;XW$|CevS{lk=I4C8<Oi@*M#|N7;}zWp}k%L5ws+q?Dk{dRM4_p9F}B!B-Up6tLM);HIi^==0qR(Uml+SdFjZQE7)'
        'wEbAf=~Mr>-GFmtDeJKVHrqM1`f**?X`9ybRo-sfR8cEC>xY*`{^k|s^=5tdxY!!&HAd8}r>in^)8<~b+wIhu8dLd*GIrdjDW{L?)Y@jwoJwDhO*oLb;>R`m'
        'TLRZlKVIKlukU|#d3L+}`fc`cSM6@b%d79VSAV=%#os&5;}?aE>)%{|z8(wM4rDhEyUz?S>Er`l@3-r{_3h&~zKk7xdpCaa`gxE2<?a3D`pf#}SC7|Mm)jq='
        'S5G_Z_=(5+r|sL}@^o`^xx0U_ZpZFgf49ASxi@yvoNkEUUmP$mt`~pwFs^sp`A3HxFqe1hhllOvY`*Qy`fgZHq8dB(q7Mj4EBh~;dHbr0@1E{&KVDyc9(UBu'
        '%O!X2KY!h?Z}--4-TUm8{Ez?OpZ?+HAO68{SMQFI$MxgW!{zSIJb~-=gxP~K21ibJpLd;3hmZUC^j_W%so)Mnhx2!P`Dr9zH|yr|b$#!hchGNt`E)&|+J3p('
        'Uf$ggaCg`Jw7z*b^WFY<x4nAYk1iIoU+Mkz`s2-ZzfIcPNAbLk-&}v$uJ3n)B<uO;FQ3+%`w{2W&f$FUyX}{e?cM6r`Ow4dZoYJC{mmH``&;DyrxkB*KaV|p'
        '+;6pIoags#qd)%YZu_!#9{w*ve3?qk@qZToSE6~my%|u9jkVj`+n=Sp93C-jzZ)l5;P!d_<K++6w>Pi10xwvnI+dEoGoI5pVYffSG7TR-t*>v!&VM-yUT?4T'
        '-skClkI&D4u^f8(^6+$bcYFV`-OooqZy&$E-3^Q<`R;amdfZL*mY0Wd?rkn#;C=XT{K->rKHPr%qj5J~|FGR-d;!d9_nql=yaS<>#VPS+oLS%BJ|54+-~QE~'
        '{q0};`S1Uul-lnfw)nVnuRpJEE>pt(T)g=1`EBOky!_=Cr|(NAyXf=!?(X`_cbDT-z5aClcB<^(?tbqdjQ{;_#Axt('
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-o!1c_5W*+c&(-Q>Kb!ZlE>_A!IH?B_w0UqO^>Wd6qFUG)W|5nT3p*MO0#uLgt~YWX`b6>pjl3@8`Ym=f0o!``+*SV_*Bae(RXd^E!XO<GA+5cb}H_=IXc|'
        'Innu!t>bkEOEEF=lXkARoiI=8hC3xSJ(4}08VUT1&(<$*l-{}d+mN;?O>5w=@`cdwtQ+*zo<_J?E$v$^HM}m@ILMdO=A<Q349t1hzO5?lPNeQ`HtY^t5>o?-'
        'm4WN`1Bph&NzvVTC1S_uE}>zaK%C!b4<sBQZWIxFM(c^VhV=!Ur9$Aw_RTHkz@=S2;&c&lm$<WSnQDn6Znp>S5VVN?MZ5lefl7ISN-Lwd-=jJ^1l^sjuE2)8'
        'z=oC4TdNCt#GTi>JH3H{d4Yk^mO8f2T&pVjy@u+woD$wu4PAWxeCchxy7Z)*aG}$Ld;V2NO{!I)D^#n8E9ieqakD+CUDKcvD6Y#*J6hq%_T<A_dT`Qr#h8p6'
        '6<kH8{#K`K`aXM1dUQBQd%(?7O&@-8DJM;_=``Du`yA#}KRH`3t9+b&CUiWJCq4Ml_Y(cfr{un@!=*y^Yp-mPrcJhZjg1FqrM*pd3EV`DX4-gYvwfXmV*7gE'
        'SSY9O0eHSJr4lGz&Pls*nwRa#XLSihxJXAC`hSU7u3kAA{avc``q1k{Mr+RwhkK)?Hm9L*cRsc!?G|zLpQH-1f;UYn^3!g3FoN^zTquIAHR93t^5~2*Cn#Xy'
        'srZ)FTGIWS5JC%uh#J+Ecn+0UyP}NQ^uG-v=r7v1=BDkEKZRmC3L%0#im=0>W;^U*kuc(D?ctv?+&Y)^-EsDH;_w6^FL4+)v09I6^-U%CLoN3e;~<ER9_+=m'
        'P>yxTb-&|@3O&a!&cwnJ<~d63ZQ@*NY}Pnx;AZ{BgGhxqq2DjZZS!(6!?W`<IyqC)qs};ZWeFJ;(i+T~l<2$Isc|atFAu1b^PcIm-}k(P$EwK2FJdVF;N+q8'
        'FK&($O-ZjE`Hg$Z87b{+EAC$F=sV3)KsHDnEOmWw^<%Yd3&Q$Ovljd{C>UJhT6emHYw+%vlOIiRjW{oDZ^0a<DXE-?-?+4bg3`X<Bj}peAQMZ0%OF{>)NMKC'
        'VrnOv&Vi&Vp2NlxmFFm#@ji|dVii4wG?Q|}zGAJAyjH5ZJgeI@q{d#Ww9;erTFt^Y>}Ky6uW8SAVUuG;7M)p$oTHXR6}9wWQkFC0e5F*!IOotE`=l1B+6eaE'
        '-GR@}yA+?tF_@%gR%ODM{dcKl?1lP%Q75<FiE(PO73=#Yn5^y^<J4>`(>JDW*5mcMsjw=G%sk||i`J29>dMKaaJLwz59K%KB5HCw0~@_%F(;E3_6^*j#B?V0'
        'NmX_CN*4PHtTJJ(`pyjN&Z}Q3vec`g_WYGJ<-s`LEu}TjIrPdtX;`XCr%$rZ-Z}fVZ9v~I3v*5Tz&WDFE=A`c8Riy#juw+F^~v6u`L*rSzOj>LJz@*-jnpDX'
        '?yhD(Z2VLC@T-h{PTv@{MUQb&(}~)wCX0~gURs%Tf|X125{)HmeY<>krR4573XHR2ET-|QUOjasKB?7@(Wy(SV}o-jV}^63?ol;)#s$leEg$pD`qR0q645W`'
        'cd-3^WAhe$WkpRpb+274Gv)ktAlgo9+XgdZS{oULCvA$h%Gs%M>TH_s$2X&imd!~&c{ZekOxEQ7*z1?idj9CkarnOQp-6Z5&FDkR%y%~%jx?ypw+Cnh#9U0+'
        'iQVSxJ?ZP2)%V(S@(lk_%$%~bbp5%QLaxcX8z(!PJsU>!*oq$&(i?x!RnuDZ(%0Q5pCn`#tYHLC9C<-ZQ~Fda^6$>u1xL8>(DJr=@OyEL-W|Ih9U(ZiA3x4z'
        'm8!+IdeO#6t?q%WKH1E(yc{|>-AQ9_Q6N1wsU}x0r8ITFXiA@!&efzbu?mW&>u@fcIhZLUWSA}KeM5z=Eorh9KhUQtu+GmAl!=ApeVGv98$_tBUdj~oVmy+o'
        'VAkoL^A4Tro8X-Qr`lpd-j8{9CMUzfPcbhDk4X~x?S2D_c4jj8N{QEpn{bHadQizOSR&@-n%Ik(YZ)axv?HyaKFKKiZ5Q5)&;6MVzTO{&4OqKOCE}l(A?TG2'
        'P6R_(yCSSaF%HtNOG0}2&eeeyYX_R(xFsH1#a1t$!xxex=x-_I(i?9ZQWfmvWCTP{d+X~ewXH}Re8mYUn6s^hT)<sc+qv;YB8G1@^MVcsoxI_c*+O|szr{Xz'
        '-br5yu9zjMrp(CY%fGmj`c=|hu~rEy+#{FO>fE$u)4F6OOG3`#yIPp&U!2<~cifFhYc>bKH<@SgzfdtwP)rRJGvDgPZ!CcfV*bU;sVDQLDO>R$*vM=D8Z8#0'
        '9g!1qiyb#B(&GN-+oTDWDn$k#{w3W%z2>_nyU@G*N0}O7o#_vG*v_=My$*?l7&6fd%FY~<ph2V(OQFQB&#${hv#?lXnhT~8tseTY%t2l7cShhx1gd))|Ke^R'
        'uzdbDnTT1wgTZvPvtnfIgOC9kFBnjJA+Isy6^g)v2n;8I69|k(pe!%@84Z&ydx@S6W|?f@pSA{OtiTqTW_csiDP)@5_lw3z5{GJ2jzf!75P~gRK?V09@G>*Q'
        'i%H|HalBD7F=*KZgXwHTwUnU@-6)p2FN!sXVpSn<8o=yU0F#pz0JLiaFqh6Ub1+~T_^Xt+EJK_ogmPmRx0K_KU;+-EcU2T})9%=Sj8b^W_%#j6(0h!)m`w!E'
        'Ag~yLJtT0exJ&kVdBa+RERhU9j|t-Y@Ee3>gK6gs+Zp_e4R;~8PPsobkRKFasZs(IKrh{O<e_EuS$yr02JNs;Z;gN#^e>iUw~+(ShP#Mc=lG=}bG}x0WiJk('
        '(sjQG*LAVhzOYW&7Vq_W={7jYKY&ml{1ADc0~2l`72rmkMz3E&pNtZB^XQ_cf2%vc7birp{hP|S=2$=qCZb<Q`3Q*XlQAUb1-XZUyEQOM<_dV080hZfZd(UJ'
        '^OCp>N^ld-ZvvcO3pl@Ck;^NZ&+T)`*;Dg^!W;}5&ma|820?N@4Q#$eqV=SPma{f^UxNN*g_29wQ#9Ga$<<5FUbwrZt5&x@tgl<-?`iOLrvDt<qHhVRSq`a4'
        '0z~uV1SKGx-n-cK*5bKW^qlgdIQX}L67ae3!Y*AhXq-3)Lhy>-*e5STa2=}9;pH=Eyv?hWmlL?MZrd8SX%v_0bab_dsMxu>NeJY#mfK!jvi6IxR1An-TI^|y'
        'lVJ|)^r`?s(_mX27|e|FnJ&!Du<)MA`(Pptbqr+*joqqghHV&n`tU37X|xat5X6pkCQ46hd6uE~-pAd-1wAhR+Jo445YbHnQScVliYBa+qy_1bJp0c8LxtSJ'
        ')qzsc|09oYVQ>7q{r?m=6B)v(eb(vj<r@s*n9}MA@0CPku;Tpwe@_3;a5>0OH(lZ#Y-<(T)>HL8T*}c)%EdNN-yS3h2a}M2WEsk52l=}CL59-bf&!ciK?@P|'
        '1jCs5;;w_Xb44AO@JfxzOqeuT9<mj6E;S68A}u&aA&*SGkm(|dIgVnspqNo8CI=9QBn8%{AO)4ne9j|Gz!n*D%q^{DWIu)MJCJ=cvX@8pcTr%Z1mWsFs92DL'
        'w~}9*&*FUwc2<2;c=3TD2~M&YyX3w}+8h@PPQ-p&BnhvOBqZ1X`^`A#5m=4DB?L~9z(oYUiwNudR<Kh}?ATxyJ!ud1yp@G|kOsV!L>llV8LH3>0lJ^m+C<=Q'
        '`}O%cu}7S@7`M>l9I~kbWy*&|5hGwxyi6FGOlA<cZJtf30LIPD&TY;HT7Q3N_LgDw^+y_7MbBBn7%<tFUIdD;BU;O{19QUm#g$bU8Up^>+=PLkfgL%_1&+V}'
        'Wq+o}zAxK_hb09aBF@oqZpE0T#%*ZrHKR#zj4w_Au^wRaa{5@!fllZcb0c1{<^@TopESTUJygH4j~nzr=I?h;(bNu<5_RFNKlEBkpG+8}APibOk0$sCg9_AE'
        'p#F}St=JluH0GdAetX&dbsuFm96#+zIhJIQ1DW^Un^&Iw-C9MEAhiV`79&COM1sT%f;7^D)TH^m9do5CkHvXMP?O3f)ZV@L*Y7Q_C@ex7zOMvbcmQ`9CJV%9'
        'q)50c;C}%$CDm~o`g_~?-v{n10h_-~#Ff+u%J5Cf)#(p&FyA%^Z1MIf+}xKJ^j_4UaR4TSmBOgaZ@+Q6YCBG=YtZiB`q<~?jJ_VJUYg7mKy^GvbN4~eB^waM'
        '=P;o-O~~&*Q_2H%EWrF<PRIg1sLKaE;Dh?-(IzS&QAmIpqbeKpzyp8g85Y(Nv4jRKP{n&N8eBqzO(YRk3Q^GxQSmFHVlJYh9-?BFATaGx3@|OR2UsWrGu|Q+'
        '#~yeS_BP1=!@t}APk}X%Au#hG8ZZ8JQ2YN8BN4@rgcztp{9On7=`;M4n+U|$I|szi$|BW02X&*#Ktiet*lBkM8UA8oc=5Jyr#x|RgIVl04W_G>hb*WRjRTh$'
        'f&Gb`W5~V<*`vYW>mJ}y?jfL`o*u|VRx2{>SSs#HY#U&<IYYEhCQM>-Tt?!Kq_uk6CxJ&Hnhz?`d@#g`2d>(uAQ0(6rJxT2rxBQiz;qB5&r%rhrSVE*L)@4k'
        'S6BG%AZY<<JSaq3P>Hl)h@=JfNDB&)7F14=K%@osNDGExMa1C^%hYa9PZ%(U(SXs3jAi+du^%#CLB?MYsEa@we*~@}Z~%cWeC%fkWl)R`6eG`raaK?Ldnj0p'
        'pV{i%M%UQ?57+hh8M)-?@|o*qG@;G?Oq6i;I>(`nOr1-PSP1Y{$jdQ$1Cw=F0kn1=`y3dMwSYWDmw`nlaEdK*>G{1JkL1!>AO%3*7M#$AB;lL!ug)InmgKyk'
        'cp(2FnD1lJMDBz}bM%?<H=ogL?+G1!2+afk%3!bi%PX&(Z$n20;)ErG44u)|1Gi~3lb-|P+#>NA4d){NeK@ZZT$gWMPa0dkx4fvZC~wYIXSl~8+C<!dY=+jL'
        '06w)JmLE1Kv43y)K9>#Vk-dHc)<?@DI)F9((Q{Hw*$1I~8|b3XQ7i9x3auPuXbWTrCVasvB}7~;$PY9YtYStJNvir4-~Jaf<&nd%d!8U*LorLr&Ij=6UEZxQ'
        '04!y~0I>BdFDF4UT<CXvTrParutF4Gq=!dh_@tVwx#+xpK@(5@TYq7ug7n!aeI_DX9O9WgqS!L23;!nwry>(g<2o{Z_WS<v4r!TSoG3^{rt1H1{(pmP$Ws58'
        'eEUD!_}|kN>ARpCkzWJxo)=NxoAh1K-SY2XCb9&I-;#q;D*yi4;`ieE$CrUO>C2!SX@CZzKd;st0xJ+WguoCIIFG<;=)tn+KO9VM(>#N3YAorS8jS!I8vEq!'
        '-0G8TBq=0^v4Ys}Zc1!cw@6oL_fhQAZilXy-P~Oc_-Ts64CGY<+;of%j!a?H^{3m;Qdmn3X8Pds6V=ZRvZ$Y{DUJ?5eJCb;?HU(jW8q(X@$!S2vV7(8mRb^='
        'L8hgOv)=U(;z1V=9i^w|ah9Rs5@l!mS&f@GqtY1avEH$`-zjt5zv4Diin0ze&faYe{JQQZ)r`eB#b9!mH|*Y_JF=41jVKXX<#*0UyQTwV_S4Q!8}nC5vA+C`'
        '&!1MO5dL!M!Kc(B8%{>YvmA_bO{Y*|6``Q|Bu7b1<y441nPZ$_Xg`_18apNbA#Nx{X8$iYzF4Z@EhdH~gSny`xuLy}h0?z{#AEtB&F&T1-^RT-FtIgYc|niv'
        'vj4I0_0~0`Q~KnWMiUP;l<s_!*=i!*+&-3;Ko;a>5so?2BpQN=QKqL@XFT=%;x(!72ITiYrtdXr*QZ-dPTxBwn{Y7*e<>b=duwo39xu*0=FLTn#5-d6Qz{Py'
        'd5ut$O?Wd<tgE?3T*OLg3Y0z5rz^afPw6$HA<($&txqnWnzeUq!)=mb(J#C^D6wsWS)Pvqv*fpjtYul8mIbH5(YWvwpYw9$?wY(%BEPK=-2=CHkq3L?kDkxE'
        'c>4TV0h*)j>wkg-W3ukHZs<61VuJ9!d&nAH?WxJe-b!5$s@JYKtxqo3m30wIaaN%0>8rhCZ(l*h6$a$;m6`CM)Ouj-t#l@tM9nha&@44(;w=~XJ-ibOe@cxQ'
        'ON*;cd>4~Ld>1u$eB)*t*n3ODQZr!zyysv6&%oI`6zXo?V0L1Hy5&*bVo<jphjGiYgV0@`XXXOMWUe`sy-L{^u^X^q-X|e~1f<6~`jMr;j)_Sm6US^gF!%6c'
        'lq|UGkog?P`H8D~O-ECt*e?CIo0odkS-}_N?S-DTlx77-%G--P`>=dxH{^LcMp<6;9A>F@4|z-JRPb}JUSsEdxFmWf<fR1;Rgt%}sHB$)a>uez3^34lK7!+9'
        'aQY$pg7_l~-t|a0X2P3`^4_fuD(0nvlCeXOR34>?0NX_t2*!(oor7Rrzn;9#9aBk>VweB0>;mcAAU)qX^x8=2zh3m0vXv~O8N_0lW4pilc1az4Y4bbZR=rfY'
        'Cq__3BHAXzhO>iAOGbz5o(L_EYAmI4jS^Fsdi@!8%>3&^hdlIa!bAIY=Q#ITX_VVvyvOtHwKxK&NZ@`1UO}KP0&T*EbmxYHF|R!|$eV_F=z)kLEJH~g$jS;?'
        'MItNpaBxjJh(Ig?a}n4|0=W?A{DJ42;@>1>8EQ^fc4lrPZz^0OSw*0%e8?&Qxsn|QQ1BiC4<Rrdfrk*7bq`AE3C0|~q(S~-9z}_;zB|?{!YY?%UaC5q<I%CV'
        'By&LOQcJ8|pCke&N#H&NUPhoQ0*|Q8=d9gS!R&o{<nEXS6V;hvQK)5yN5mswYg_n2e3wrJa7jY|v*uaQzrnat^fH&ScsG_!t|4SMeos8+>u8A;zOt*~k(eR*'
        'm+4s=V$ZscayGnS?Q@tHW0fjF>eqmgjCVZa8|~IE)19!%3+>%2M3zFhLbq6}Con26{Sc%Ax0Ms>r5M+Z!L_aH{0ApRlWygP8a@_El%lwmAKH6I|H`s_iiQB)'
        'qpU}ak6u5bcy!&*TUmlc%25?-3?`+`nigGH;BsV7muGu7Z+s(DS=L_TOEW@u%gfRq8EAK4^#mGS86dS|E~S@~EwE$oH0P-vpq2-uA7UhHag~Pj<{W87k27`R'
        'S2&;Z3Z*j|3#FI8yg0T!R0*^W07Z#I(t<_IbOTz$=a3gK(At{=XpP7fA*RgpO&qq6CidbrimA-K#zY5L{VgN9MfnH_A&aOfR*%8C9@NUmNuu=Hh}kGT2jx9H'
        '3w2KBnT&i&5B~6r>UG`X24`oO<GcPK89WcQmw<blIJnOMvt4D0O&vEu3ll&KEsz${QGC_qNus}^;f@tL&+{!km)~7KA}jcR1p9S)I2o)o++Qy9z2@x!ie*C-'
        '?GVgT!CPd|8vK71$^%(KD43C*cqx=a;s&j0`BUOlg1mao9-PTLXRY!(he?YnH}i}n+soMBUHS;r``@4x0>A3B$mQu-tIXzfwvk?F(DE`Ihr(C~JbI<sQ;^_A'
        '5~|hiB(Nd339@Djh5*RPh``eb97kXl31q&b;ePt>)*I^Kdc5(ij|ZX~VtzJa{tLu>cRR%VT=8@_{hu$>WYKTbVJOdj^qW5V?dl;<eS9&0P=516U~B|=lL9vb'
        'Wu;&^vf@BiNC0vlB3By(a&jWj?l_OZ!NW0(C9pc_7FgZb1Gzj`6PBRR>GS+m+2`(#r9k&Iojf<46LkR*-`&m+#n~X0a1RCNM_?!d4<1G}lfc8Us&Fc@F^gDA'
        ';4D;AhpMrOM863jho{KlI&#QDAm=dzrXcVx0tKVK=*B;eQ;!<bePIjy{{oAGYP1Px9$2_ma$UoH<gHb6?C)CZ_u)L>yxXD}<?@ze*|<FP@jSw(;pNB~IzU{I'
        'h2qRJ3&tde606DB-$R`Ni-BB3x?iX-#~ljNUTou6KH?lowoUCF4q~DQjrlS(X5gJ-F7#u>e`vZ>vcTy^SNRSsCpMZ0H`JIhS>AJ)MeaBij907%N1ABT(o66+'
        '1%Dutrmy}R<uCe=_@{-w^B)9K4N3wLPDE3GcIXTodwURCoDH14=WzDs-(lSKGo?WUR$hY$@BxX@5TOA4C7>Ri4RorH5p8r;Qm3$C!YftD?!iE3g$CKouPo1u'
        '8ha}(^kxz0%}~J!Q{cP|WW=K$eHtQ_a#;eGA$4+RptCC{q_&0B*^oK~rM5=;(~`NjKL{&ycU1$(&kYUT71h8BVXO~=_j!<yX3|h`4}TM!6TsPm<je@p1-W|%'
        'f?(4Eb3>n|f=izv$Y(5+?H3JYp9Wtf9a(?t?ou+4Up9>FcTPBBC?ld4C!(noBAp$Ht0d-;SPb-=%?U@WjhWk~k*@sj-5ESN8UD|n|4dPW4B?0=bP}03DKLw*'
        '=+)KohQLMg0I>RtF}P_WkCUjLY7+my=>I#|f-Hgm`AE!c-~c@b8FGU4Ty=#qPj*0_YRLo0>Ka&SK1N^+H3GR1=#0P~5=iqlv$~q<u9^E$mI3IF4$S{W`UFIJ'
        'a}w!o5$RuvAKC@iWaJuh7F@OHQ9L0OuK>tuZ^F{}?Z1(A-#KKp2U&?Ds}IOk0)dQ-2$X6Wg#=tEffGv51j=D#43tOxe*7|jRWq90{q8k@ts)Arjsh%`0<fR}'
        'DhQ-yMNw4|$cjL<AF;nL!u<aLF&@>TjaGCO$ee&^Z%(4U?K70n7J;oK5YgT?4S|t|(K63JgcX@WEpxD<N<{cUC}y<Dsx9_+wd?y>o^S4LQ9N>aGtlEb^!s>('
        'J!W%W%Nfo>ETB5nF>hRAt>HdgLUOQv-w6)MJ7YxgU5c&^4w#5Rs-1&zZTy%c58}j>NBNf%;d3DLB32v*@~8SA$v+xi2>yZSK9~uu8wPS&Q|TmX&Pk=EAz+=W'
        '1hB3HSSJmv!`cjjFHFN$n~3nY;o$oMd4^EuRD{+?K%LY7Amg*|FF-J)F)X-Y7T_y1E%{KgO{YW{ojtDYiSM$4f&2uThDCsJN5C<z5FWVUJ3yWfsFMxDcrxnR'
        'oY1vxp=)Q0DO(<MJqe5lwo^d&K0#6@NS_I!75f@$4qu}3inW!zW+MaVR17j-2hJk3Aa#7RxQo|l4E5+78h-=fi%@DUNG%M4Qv`zJ{R+G-2C*M5fz~8KW?9tl'
        'IicV0hkl<VYj9SM<?mr*70vM=H?F*BNYVw;KL^*5VQk~)e<v&c#GcC<QmBL4*&&{OMcm3oJk>)4%R)TWLM%&4qPGG=c9;QqA-^}$I&n$}FHVcWnYx0lQw$;_'
        'sTud8D5fZYlh%KLv&a&T#B<m{2as!TX%L^Ge~jh2!$>&X?NKd-sEkTf!7yoD_-|l8vV>FW3B`P8gd-pgM_?GX(jK+<!ne@LE2l_Sd%(*66au>uXcK}!CIp^A'
        ';1a*5J^?l8o`=d<oe1(01s-ULi0#89w%eaaR)2v6RJI~8X&(YFBk%$O)x!|T28}g>ip-1=CVU<ys$jYQ>hi;+E>9Zs3sIM^L|uNE)aC8%5Lkl1DH6yHK}3P8'
        '#qfztxC7tnq_1qm^<KnvX!o#p9n7$IQpyOV1g@JNQAHpU04Y@j?gy&+{!P`io*fT}f~abb8as*hq;5aVDToS4LZAx*r%2#&1ZI#*Jq){2!jGYAgAUIZ0pAL7'
        '@SU(r&rW>1!{+~7-ZFQBkBWzKj{WOGzpUk5c-Tid$xgX_VVPZorRBtVmIBjal?Rn$LD%lPFgrXpF(-cAu$_>qJu)jP&NY(bmQ=;KkSaU(=6U^*l+(A#_y;H0'
        '_kfQW_+TD5Zn0zD%ngw%S17^L+#EdBL73xT?G~%=_c^~-F#jCBZ*F?xw3%mez;~_DZSB#@AVU`?G7&5JN=&cVzzNI^jRvZqSq^aLSqAqbPGtOYPdR8lFqL!G'
        '@=iz{l524|>k%~=I%_mbz?q-i^P_B=ZDU6llgei4GRj9)cF&su%jm*DzWdUhft~gb`%&7p6aD-$m1zNLjT;x&c5iU=bJ<Dpb3rIBtJ8<LCg7ihVXx~fGwfYL'
        'f7rVYuboJfN;bvZ`o20uF4O+ngJDdhX7fZ)=`3d@rt^(`luOX;mHeg|0gHWaG(QX8NT|~K@VecpR_p_wy;11RFuAennkmNqg9`)Zdorw|qlzlX;k7B|gUtxJ'
        '^65%gNtOwt#qFh}2g8uQ=Dp+DHDRx<W;_Fz$hNTCR*3o@|GA}^W!GsPU#k|y1bHX#h9BL5tAq)D>%!e#?*zZ$KMOq5q74le*SEHBPgN6VyxSWpv+<pl60Kf@'
        'fcf6F>XohDwpR;F!oGpTtu1dI{(}j-L!0h1TScqhGDU=)fFZy92CEt+tW)=7ndRI;@u?wk+=<(jeq4ADz8TjSZwR&Q#Q3Qlm2)vEliMZ>H~m`V-pCG?uOG=V'
        'KeslZ7%+FMkWjns)D&IIl=jQNRN7)9Am*)MZQ!TUsoIry7B%C(bG}M{wf0OdXYwEL(-^CnDp~Lg@b_u5mdDjF&sYSFdB)(er8_?3&r6nFSDhEq#yqKlGgAr7'
        'Uc|{%&$POP(iz3Z_m=tDJ3JG3_Mx6#lZv&+TRW3~dT8rc=6XFdadjhgp9u6svp)gt5sw1{bmtVLew2?F1q^LYuPF2_e;!G#7u~5{9e+yPFbn9!_nn#i(pG30'
        'uz^cnc(q%f(BR~KW+NHb|Mr$?g8c0bk3j!U3B`|V?SxmOmAf)Kw<bG#ELY}-4-CxTC326I@9-q};SN|^tVq7XjS*7BPbrF)bJ$x1s_ffN8W$yWDmjgA<pxZL'
        'HJl!zUpvNh|JJHYkut`ihi6Q|yaT@~HgPzI?(W>~hpTv_`eV<tZ$;M)zG|SIm0WTh4!$$d$EekAYN@mBIzuQF)d;ZIH`sZiNO1QttKZC)>r8v(sPvn<;Z2{3'
        'RPX66FxY+ZTvN%(Ut#&cN&k^QcYYB3KTQXlD*RE{bjQ3e;@+qtVw#u*cONnMuQpcNo7IdN;kNwWaRyr|%zHbIuD34m{qWh<Nswu_oT%MAxw*A>rtU-g_tbTH'
        '`z;H5b1t!P?zB;wdzRg8z9pM}ulr6CTlepD+1Kt`WDquL6TIhkyAB?rc{X+U!~mYq*;<WTw~pMdZt>A!Z5WAbT`M5WmT&E(>U0-vEi5!l)Kv%IQj6knj*aX)'
        '?&Mw#)V0TgSQqefKB9~B#9h`M59*3Fi`Na5^`l<(%wl}9jc=v-1M2uBCzl!L6zI&jWa5?IekS^9aP7(s_+mn?Nf>=x^1e1b{JDqV&h+BbnE&4ONkZ*fGohA1'
        'dvV;KciqqEBSEra<m#s$C#EbbFUuL?lF80SpZ)3<?L{m9En@u8;&30qxkRk;SJC5zt+%U*FE#?^=T-xPMz=hEV1{|dmcOqCtc(ou#(ju*SfumHs*X=-r`{w='
        'kmlJu2A7|*rNC&psByr*s)1N{%3o(}LHcKVDMyB-#|}R37;Y`V%#!BWogg=w{skIiUmafjF6RCN3J2F9!semPE$I(GO+~u-vWa^F*NpFwGv8cHA>vpS{Q?7g'
        '(($goSbn$tDSdOhDYT<X6CS#MIZ!u`jEI^o99-Y&s#P(gx8ibQg{>u=yN0ihHoIu`e4chet;P3b454OuNBa1EN#aavQQvZ)r9#19n|F5m>T698(HzGU>o-j`'
        'SANo^70!HZxWaTf1v9TxRIX+T|8BJ6={7nRgdduG9LJreNH%1Y_WcLuC*9bm<D(RAvdZ4n&nhhriRfVN&|f@v-J86sfg<Y)?Q-CB{5zk`K82cGj@}-k8TYF@'
        '=bMS{8WYSf9&PXX4L?{9@gU!n%V<!HnbApHRcJCV-E{YyU>;!cYT%wKA~5vgZ{?0$c-|)%IGneBPWr;GY{N)T%jTuu-Xr#{aJqNC68%zivX*0~KWyFqMDUMx'
        'dc91bdDu<(Wk1AsWwcVf%w#dUVYjZn6W140NL+QFDf$b?-Y{}oW+DEU@yyN_FS0fNBj@hZ1g^~Q)C~H@3@WKw{_$@wvfr*4EK*c#SnQTa4G8QQeK#OAu|RmU'
        'W5L_7Nnm(Ca4JLNyS>d8jt^J5@Ian$^*62mok-&R7{2C{Z<ep(g|_n0BikRN8%$*sE%)pA4*2GJOou6b{4=V+om!(T+!?jy`<r!l{`Tg=f#;UrM|2WBw?`J@'
        '`;HC2rENJ*EHHImST|`H(Ft4cUkhN9Ap|e?dgcc<^y3t!suE?ldYQ9Rcb0v<eNzS(UE8zc<9N1QX|nwnJbhD4`POhaTzU6^qvaou_CDtP+o`5Xdb`Uzz1iPz'
        'eM?KSwibU}+AAO9{c!ek%a<DkQY*J*Hhge-3!XFH{)KjN#U626zT>OHBQJbK4=G7I68teYi{4Vy;s*)I?h`wQ-FcM9?1#Cp)u-Z@A3Liq^pS<upPt>jcI$v*'
        '9EYV(Q;}AFpy;O&<{CoivO-ZIU7%L*s|{gGe@pvLLW^%<nmOf_N24YUR3JK<ica3L3p>?>Zv(ZfKWlG)FRohs)<|$=?dd%sir=Zm*q^u!29vu*3#JyaHQRl-'
        '6Gd%1ro*YG=Gt4e^)(eIUp7@K5y+m@+702a&YTG<Hj3M-?Vo;Up)j{ot!QsPmfz-YNw{uuVEebr0)f7MLqcWO_xkSdQ3bDtv+uo%TwhZ-$OgTwU6`~yxiC1_'
        '^pN5i!!}`PN%X*apXH*zXeKeFp#>)~V&Afyn87f);Cpa~Z(Cs3r+lHWYVAUNk;D|CBYKxv$!xM{v}g&>mQ}v+983bLKF0;teQqEI|3%~6w;^l6wd?jGQ0og}'
        'm}LB`A@%ffCBx2Or~r*~!seEx=;}g)vdR;Ar8T_Hy5DeQ)$PB^uPaOTZKj^b>s|Hw*bw1zJaXQuAu!;CtAD_WS$fJr{k_BQck$(#Tf-%5-t6ONg5Uf)Nl+rh'
        '-3m~A@?+9jD0(rbzJp6Cav3)bayv>`m={%?TyxTvRqlE2GWYoB3yD<Eee)Ed+-XGTARUgPR7%&6WZ_DUUbwK-8%vx`iFbmgnZ-u!%RFNjbSB>Z#Edg9rqJE0'
        'KbA3Ab%e%PX|8FjaCZ6h@B&545t{R!LG?<ND~b&_0{PNDl2s@*%3&7XtD21(n7YX}E@}4H;j&-M+&Q{m_3dGf$v!?@M(Wm|g@nrXR<Wa}eM5~Gh=jWvXM!Fb'
        'PoQkrp<DR&wdS$oXid)XPijrKHM}bC)Td7OncrpqlwroU?GdVTr$@qx?}^$Onieg~A{^OHHS71@BQ!ZUvcA5cZ>p9l<eNL++}%Nw=&R^e92vV4ZUt?fx}nvb'
        '0QyzGACxXf2Q&A^{{&c&S7|CZzT!@kCmYggtf)ZBc8@OVx<7S4LBOArsa>McU*$Rd;bgLtb$3W=*6g#nVE<O1#dfn{{>Jv4C9#h<vn-Vskn_Wp?T0Fl>a;3_'
        '>R_bcz1V$C>VCud>j%2YbzL(kbv-i}GsabERC|&bay!?~WA+W6>c&Jlrel@gSLjPNTA7Mqm1D;<SZA_jSqpx<9Sc@_F|JycHLcpXNq3CA7k4LPhQVfg0B^ZV'
        '_$%7H?Y!q6Wun8e!z;LwJkFh6V^s`X)Y0WUx?F?{$EC5m%|`pRRr5`>SL$-sCwX=V?*bb}Hx%c7&9F=}sR$2gmnpj?=kSJ(@E#lBx6^i0{#t0yoD*(v_j|`a'
        '@*mRoX&;V?98nD@HD=l9a2CI}?U78omZ79gdH;7u<Tb52x$ae8s-=MLt=cO~u6@^I{Nv+%_~to+0#dape-WGyD>sPRbES>;<TcLCvmUBBaU^uN_yNmi^Odu|'
        'm_t4uU1@X9Sg3op)n}Y2(TOJpW@G&?dD0F%b3SY`e&?{vbe!8^{y>Lg<bT>+;6|}mia+plK6z>OG0G3A?5u|aO@!`k+m`VE$sRv^Z#z+2)wkruy^0AL)>&0~'
        'ZOQ@-*TdHos`ru2h$qt;$JzRm_Z}(uU2UD%kfQT*)wPYdA+O@a)4Y$|DMBsu19Lm=Lq7JshXW5@WPjL@w6DpcU|zNF#Tz53zR!Ng?!?IbTClG=*H~XLty*?s'
        'Tvd$5UY7N9)5T-Kvc`ke)UL&`uw~P9WR*RK&;H218TvuzKGnn2@cT#qnA;?&*0*1J+_`a5Ld$CSX4Zv*n$MEcA@BZi7wMjmDEManY>#Sh<*kX|6v>v$8&4$G'
        '%<y{4Z)2~s9{N)W(MF-N(VIEXKX|hK7W`u#Tpj6`kmhuFQ~*JAe?!xmP5*dQhosdHw<i<%15fNHEUeF4Zq*eJEm`#YrOfW`UgnFtN%?^<E(|Uw&xTd{)xojk'
        'QSFJOzV|K?d+h1HZuOV@POvy0yU4<GEKlip`29=Mg_cEmSK0ap<@b%<F1_4%H9%4`OulY4f2X8~@R{9lh`Bq?=C4C5=HVAbDYxWbS{szf4(4H9V-3i5PpZ8-'
        '5K@<CV<3h(sqrcSZm%1Nk)J&C>OiP}!1}wIJ*NqLW0=&M?2xQ9U-@58Miuxd>oqS=-@J}eI^2WXu<J#3#%vA|np!_!UH9Mqw7$K!1AoBf&9K0a@hkd1_xtlr'
        '45?hl?&$kG?#~}Uw~zGwo*VNm(-=0cO<zx!eU`$W6f*6SF6-<qRA)465N6OFE|Q<Ib3Q*~uHR6t#-)J1(K9ix)_PW_;mzC5Y>zvNIxJ=q_)~^H)BX9sQN$~T'
        'eoOtrTX)%l1mr~|X~u2SWohFWI__#3{bajQ6tVEW&q28Nd+NZdd$e^NncnytL!ZCC<7xB?=}))4DqOLGgH%AD^-iE*<<1);HbW}wF$k{m9iQ!1ix;Dwq0zs#'
        '=V^9`qS}{973&8n%$yVl%D=RKviMdkWb(aC2s3)KaOKk*qw<0%k0XUptc!46)vN(eKKY{gn2@OG48HGb>gWs8t;p?d?osy#Q(6(S{Yu5;#SY929ZhRxUD+Sj'
        's=Bzbivz_}3X-0V{lUDPHK!d^m}AVjD$*iaUo)C^owM!>Kk+NQ#J-t*rK`XEI)e{(mSpbXI26p=c7*H_cROWMfXM!q%@X~_WAFV$*v0sl#m%}7jBmId<K*Ym'
        'R=uC3t!hty%!J=W`w9O=P?P~s6gOaB>Rd@4wNN`{vEuVEa^uvFD=G!j_o+%o_8eGY^RD=*T9)T_*yO9nVUr%0!`JFSUkV6Qs*OGi=;k^QcdJaOxYAcJXw@m5'
        'zqjU9u<-&rgH;{Z$(&#EZIi0S2Qp<@MeIN_rDDcGE}wy0ob%yp{vx288YZbht0jd|v#Xba8hXyE6zFJDl_;KIZ`qVI>+&3y&ED5-5xTG2P~=#K)GH7RS2@;V'
        '#W=WGl3^|8?brkzsT3-fMkn9+_`TI)eU_Q)CH%e3&MM|p2L~guqM-AJ1#OYnjv0d9_`5^OK9pMvZj6i}cX<K*ta%FEqUTj`znRP5+he6tkUbte&@NE}GV{av'
        'aDP;?wyGSfwklT%>=n)pWUCSi@Gj74+zbHkVdQNJ-j3j1`99cqG@RkLuug*06-)1Gx5t~GdR{&MYLs$v_+|Ycw`sxE_-sw-+#-4N>I?oqr@v^;3hNxWZDr}r'
        'i=$lk{rmN?%(OufHGYpdKaEdl*&UAnhjeZT5Pql14S`?&9o)x-EFF%wO(tRj(Myc8$;I?$UKI&ib>0wkf7JZ``PU0fP|`73v+4^kemGAf@YR2S9>}u)LhL+*'
        'sR@G@`IO$O&Q#={d%|riI$5*&NP!;^@9BePs$}D{ObN~iY(e0`V*rMcz&i;1{88Wshf*V%BC`(7btQS;mYo$pmi3dfEqm`&74OshF#b+k<WPjBTuCVR$$1C2'
        'Eh)2+$ihkIyT>YGn*~z(&oCYEwwjSKoBCKdc@GItbC1ecL|aHBGmhr&!Xq6Ao(N6F5_j&C8!f#qRloL`wvE3*AcGPDcO2ZLPn&H=N=-U%9P5p4rb;uDh+U=N'
        'R&M*_#<Jc%sWK*t!dP{w6O5YQrx}Yd9SE^1kuhV6dOzW;a-98svp_lm!w|@h!0QNnm2M^yyG_QFX6<|CSBRCbJni<}2LGbDAhJkA7B@4HTNH8=LSP93f0Dpx'
        '1fClBrR`XSee%4;B_N36mrM#1Inhi0SIC5yBCQ|edAZY(=a#!;wI;f}%B&xI*~$-;T&R`go$Ehp!5Qb_uvauj156THGkKo3Xig%-S4&vD;F6F0UPk?=bV2?K'
        '?DW_Cr8KGhBnxaxg2=9RIIE1>7;(Xf0o1=w4;(rH=ic-TYw<`09N{_O&<NkL!@a(xLf7g{1@HYkfq&UA{DzL2H>X;b14Pb3q*F`+&rC$aaJaEX{AD$yT4Tb2'
        'e4yitDA)|gSErfEzsI~(mUZ_1EKDRx&5>BGp2(opgFt`WPtbu&Pzt_6k!)t!n5~}+NF)vJKE^`8Vq;)&Rhnp}Ftj{TXnBS&_jM<sid}$#mWclOvaH4R)vI*I'
        'md$yMBR}D|CctsEgyZUeRRoA!l_t1k0<;(X;{pVB(594oI1I_TAvqo~xEUVIdXHUGfZ=Ck<<f%&cJMTX+>W3gmE*xlE%waEg6sNwBC*2%?7L($zOe9mQ~<sN'
        'D$j<l>kHbmP;wbK3$n=vvKg@Fz}KS|Kup1<JJW(vkqJQ53(4r&1>_*91vqcFH~Sx83xHnxp0{jx37*Lj+281+_%uqL$rO0&wgJ99z}utRK+(rCpch&bZYUtq'
        'lYawGBg_7yo&N)GkyY*ggX=#*D`Xj|HNlMp4XNpM5VQyoG|vr`;3p)|1|0yaMzC_DI|iUyG6G!?_yK``A@F_j(9zBf3hp1J*&)TuaWpP`Da_=fVK2b+fCn<|'
        'N2azUQv@b>B5(|Wk))t02=u=5Sf-EJISAJd+!u|bx!WL*W)H;@*tZR|Z$Dt)rZaRL_GY(}z-<JsAaH^NDj^W_Q_y9K*%`w#J<Y$^1JuvPhctSMA4j><P(dLm'
        'H&YbkRzaXZIs(HG$d1742z-?e3tC13vgFo9^M1*TWxZ`#Wvu4Xen@so7bR0g$@ag83iJ_Z1>o(3`&N&=YOcZapg?B-(UFs!KLwWp0)jH{e(oU~TWFgk<J-Tr'
        '<cC?`lH=dO5r5v^T`Njyc)25^zFc?kd*GbXmhRT-jz#(oPyDV&=z_oOmeKC_`^osK*sjm4*Y4L__l!#JlWfM;6D09PYqvxdBYg{dxW|2;7;c{lTsyn6uaET|'
        'JQi5({C138%08f?I@8DcRQ4U=UU_$5OmFJ?<D0nZ*auUzqmvb>mXo*uR{4d7ribd8eIj;ZUc=pL)_pveCEbQusrYnj<X&R6Yp#67YWs39&JCa99H^G$9C+&}'
        'S?1D)y*AovExD+2I;p#{t^b!g1)r5Q2cusoV;h-PcQHSPuKA&|o+LNDq*`+cy4fSCrf2(0QmynL<LvOPI)$lpM0aCnhpl9>i$rwzn&UynOWl_;@BWoEh`kmy'
        'CC>RQ!<oBle;5_nd0Gu}EnS)Y*r<09Xg?EmQby7C3LkMYa3i}Rqvp_-u>6kJ+2_RuXHA{;$+;He6L$sg{tTqbYPfKXz5d;o(W7GYmMYV?_dW|Pdaxo*x96Ra'
        '@@7rE7)|?k=3UWAC9S4Ym@XEPbC?cgdUCJ$Ct3o<NwY$C-~T{=_K-*E+<BR9ELl?^$TjOC20tW3mb}a%OopGEr6E=>r8<vLW8Qglk<;Q&(2o85#1!9U_w*uG'
        'Ja?~2yCL0JZ5+5P=TJH;Y6%1_PlGQ`%#ggZ4HENBDvkT?!Gtc0Q?hhg(oHGV6Fuwu*P}!OAAil4wfz3`_9L=KS&!%*y?%uGc=;pwNBs-INA=&RywSg-{HXO4'
        'jb!I8`roi)eo15)XT=T{j7+K^ZP)u&+j9bCNs#_hPH68NeR7#feY&xs3Mj(^9taw+jN7dj8{f)pH4&Y*k0sZT1v$@$W8S@GAa^Tq@yQD{EHyZLUsmXDc{JEA'
        'W1(aXBf2s9aEKsoKrR!9>TibnnW27pRKFOie`73gE23eSxM<VA5k(XD*l$63ORBSB_jb&;q9bk!?+5`amOC4L#8vJ-vT)w9k>sUYG}xLKGqiefVnu4nN^<X9'
        '2i$|YC|cZuuJT@+ChIMyo5QVGcg$dNX+F$|_FF!89xPtPY;7`}JW@o#t<d;(H+c0HP5<1M_Bh=+KCNpq+w*kMn$|&?bbFfnrS2A~{QSMgx=;QK>z*4A3{qHL'
        '|El;NsZW>OW0fCzdL@Ul6FZ|zm)vEjM>pI5Tj(yXOiG_T)z&_bQnAM{2QE)tQU&c~Nq_E|9ce<1*}SBA4&$HoN+l>uFpR8P%i~TCrN@cvi`RNi>7Vtj&_8SX'
        'R4AQiQ0Q*%$IQLYl6G<^vuvc}8^1bCDr$9jtc4H<*LCzt88MPlgDlE$LoO+0Y5Oy9>pAgNds|V}A5X^FK_iQe8tSz<;o@!c<=Zvqx9P<Km0B96g_eYI+dH(y'
        'xt88j3!KjiisY9)8KZlRQo!0~27WWAXm;m5Drw$!<%-3Wf2~`_qsK-+WHu_ze$_=dCvTg+UKu$jbNTm@ui8a=vzfXiu_WrGo04UPwvrT*gIGaqY<FXQc^j4;'
        'o78<2Tixx@wI@?H&4pVMlYW&YD0J$48l62;7`2FG+gS>Zq>#H=Il_!DvT~#|@7B!>W3SC@igEV8Rg9rN{W_w%tNsKq__wX3n3_Kq<0V}sbqZiU4M;#R=I9=v'
        'akumFuKkQ{=tit-zduzbafLwqSwvJnNoBM>;3{7lqtMFPcWlh);^r0^_DE%Smm+WG#z?Doz-r*mIegVgiTYDLqj8IM+4kE>fgYhx`&g4?$sHDru$wj1t#iW1'
        'cFZXz*W#mhU*C1vqCXed*I1=R^I6Ktm1q~J{&}lz>P+~}DXydqiwt5S+vwGmtw2v&^U|u#B0P?1$?S)=##gDt)Hb%=<Q-RWw%A<z%NhYH?nOtr^(8CP^~VKn'
        '?8&@)AqJM0%c@Rstkzha0$+1JGu?ksouY>W6p^#fT2d?~AEa#Z4tH0?=o^s1_J_)R0qyDNQi3i`%6er_sB1&bz<%M6IA?#ggF1y=0&L~v9S+7>Q*GG6Phuc{'
        'X0Ulr&{j^%r2U2dl%$x4PEu_!9sGG1;06M%#K-RL1a7tko|b-k`$EpkkQ=!_d>Kp*Xyr}CdOCeHywGUrq5sD2qmkI=^P?(XKt8@0+)+LiozVCG1vZ&@0CP??'
        'Jcyc>JET#HdUI5q)=aO<O^saTNCr;#LS6EjywE{@TcJe$X(74?d*VeNT#7$>{;UAkQB47wqqYTp%9FFV)5LcvaD@jkoGe{?$QW6$!OAqrrd&el-!8>>S^fQ2'
        ')s1gofp}DacvNP>gAz!JuLP*bFsO(psK^i_CKUY@LFcGJCvhFeNRho}{&V{=EGGX((2ty#^<#GMi_!)1qgnzCN6iK39;H8Ge3bi$;*pr4Vwww(t9hN-XxNbh'
        'GnP@qcn)LcTKO04WuYD$J-PxLkN8HbsecH0O8VYL^e5Jx5>N}S5FU7~1;)5L0~VE{iJ`6>7+Uma)}4oFFUx;9tbaEDs!;m-zyE+N$dw!1Kr+T^lVC01z`y8v'
        '0cCPRDc`nbYv4QYgW!9UmOr`S@H^tx0&$+W5l37P+@2iW$yVB3-|w=+#x`PNJZf~q%l`Tc%kJ^Qu+;#ydzI|{#HhWuPwZ(jdI>*p)@QsoWw2gi6CW{o7FU#`'
        '+aILzajyu!u<#qKn@1RXN7w8AjOznzW-JmFI}+wztEIQnU$JSVzoIHSt2xtgmZ7K2Gd;|9AiL|6<f`$l-Q5P4Z<7PwQPxdvFATA^)!IcZV&>V0W3p!SbGqGL'
        'L`fyR)@xGlaSzC1EE?@RSyncohrQXfJbOz)0)LON_1!Z+O-aWk$7f^5Hq7I0#eo6Jx#MMAWu;xbUFtUp6cYxKT=z7)&fF9Ja;<7pFP*yin<>?SJw~^cdZ-$%'
        '?%4UJht1h#c6|wkDp%Fh<86H!P6Y(qU;b{5Gv3LYUa5!*Y4R!;DHF4BJYd36<RR32y>?SCk}Sa@gSvJlN{X|{qDg)7oA3a(b`w{n#aUEOU+B>HdHG7xa&2Qh'
        'u}HQk<fe<*K)pHEmO?u{Os8mRKZNO~KM~#cD~!F>KKhe0N0GR&_}Hn7U$51wzvqnU%jwTp;$$<Ew3xhA9o%ZK7{*><UvZY9Mha@}NXqPbC)sfodp*f!zsa+#'
        'xAZ42^?d$h33tLJT}$4%&ObWunVl##rxCtDVU}?=CQDeT7h9bX3^xH;j@@qWMas&|b+I=qM;5%~H0B8tH*Uqb^4PPrWpuQk)%2}oIC04|8D3IF3c8s5l)g0h'
        'JDvl3Rlqi=J@0bnv<aKNq<Mbu{Ve;POGaPZ*t!G%zT7fm-8rVE_g@$Pc?3%S*JVPI?K@m<UU)jTw82_kI)yj*n%djG$|EiO6<htrDkjU`sJPpWO`77gmXV9-'
        'wH`ONN^*27{GYe}o&Ot{bYuHYY@I$Ma5bncx9f|oo$t*XDR`dtgE)6BAGB_5DlRaT80&IlBaky8A9P#!_bq0`NkRSLPP67~OGn`{x&aHUG*;v10>#8tbY$MZ'
        'ktrK1wUcKvJ)@PH@FxbRP|h>6oRk*8Q<zc6dg{HucAiJ{ga@WhZi}t*;vPBUA?7q`+lC3<$m`8fa^x!(b4J|p99acbRLZx%2fV);$$Za~j!yT=5$b0vkHnM8'
        'EY4E%nPnzC>Bd4qzsiS-ybP@dN^@GuZszapiM=WClyT-rZ}#K^S*yU2r|vwCMj9bkg`H@+xa!)D&(n0>ud{T?ZxOS9&qL<dLCAldNa3VT$I~%zJU8<ymw<<)'
        '{d<2hpMC4XBk|AHX7#Q5-%PY(>Ug(Nsa%FboM{PRsMMQfKB?9XqoN~4yOYsoeNPT}GW;^1D3TEp|7_yYfEg9p&9k4vR9`)-QF>bQH?}vUCDx{}N^{IYam1JJ'
        'pkv*hTEhhwo&qD9knh6toL%`JEtd*f%0hG_Z7GZd!U5agW#4YO^twgN?tLA(PvnNLN8m;5wXcRT+|dI<2Q!)98=O_otho3I`!&jxdZl{Vs8&e4@Qko{w4n<w'
        'Xyop0l#W0+BMQycO<J$Xdw&WarA=Yp_;qY_ih{?Q``UM%sp{C%ns(QE-`FsvweLNXR4$SWkwr=}uWl_-pKZQn)*44(=2V<K6;SKnwRkXLX>u+k99I?1cbiYr'
        'ul44(*H+rN#L3CFK^n$XmxD?pirDq&_VuMT6_RTuGpEwzDGxgK2kt^|u*uqC>{>m!{TXp}dQEDNy#lfrGUN7zJvFSQKXF2a;Y6Y50pO)8y`zHGvN!!4H5@IP'
        'vN}ZCTly2!6Hy}1vNrUwO_CkiRt#CTifm?LTFV=WCoif`xze8~s8R@HXCE?24_mFUz#hPAfKu9(f^+%tGBGVjgI%~QXi?S>{upd)$7Uj_RcCcSE7!=mTXHpZ'
        'IwQi^h7ZIdA9q%hAr{2eJd8an_ZEcsT>~Lj^*}UQ^)?uKBuxaU&!}Hu9}^cU!zQV}hxO!)W!Q2m^{6eia$m*T)_A198a@-o-Yb_1Dj;bJA(BW-(1j3F1>5kb'
        '8+kYO>LV(z&-5pfvaXh>^+*a=VUs3qRsUj*KUmoH&O=SKtk_hX{)B_!XNa*Md0Mf-&U`>mHGd9d{iO|67(x{#s0u?=MIKaP0#(Gl{LB{iw8EavWS|iA>S|5b'
        '7mF9*_e2LO`D6&8-Wb7F{LF!^czT13_iDOY&l5INNv*3*aDxJ*eLkF+t#R4r;pd(s$4k#oO|w3^dUSb(_LImXZy(B=>>uS7f=}JQk;1EzsCFt2nJ2YrT%J1l'
        '@vuCqMjKU=3)Kj{@%H&~gS}f`;SR}M7R+_xl1b6ENzsp?=no&G=pQcZ|0u6`XRn%MTwHRC-lK0SX6aNt`*q&4U(%CDFIxA;^2)sn`yrauUKHn<DvBVedz1u!'
        '{7-nDWUXkmx9}*#A{M>yLiEB7;Dxh&msix?t9Ck0=ZWgWj>&xjx}nSKsu%W8lVEugj6*Qx3WDhr5Uh&RdD4=@N^wd3BL`#e@k5y(IR$P?ny6hy=B!^y=Bvp3'
        '0?Ax|H0LU-nqeIC169`ENs6PoFIU$w7xud-C@Sw&v%oPwXeoeLHXk`+dPNRpb|;Zy*&*|X10?e`WL`otcOpd@Lhw;SOccAWDq+3${QmC>ilTefyl}Yts$cJs'
        'S?ius&n&<A0b6Ex;b4p*>$vpqORB8nlgo#6RoB=3&hI~{sK~ch?Oq%%LiOPUf?G(iED3%<f`2S8A9^Td)oA=Qy8D*J(+Azyn<&;pJTm{Wfy}*0=4mAJU!>rh'
        '2u>uyIVAYEw9s``)|ur={u29^pb~Rbm*$6G61S0H?{Lg}`f(o(_`D{k$h22UeT#>WCXz36CpIpmC9XT5txaX34cjm|$-iV>HoD~UU|oD*VO{3@Hpd*vEqYB('
        'iRn$s-U1{C9NDW#4hlgI6o2;WHBmjTN&zkpSt;aqeTgcC$;1;Tla#ZjIz4te=~`VCXKPdj8Rp1f%8}G^G_-n_W%y97=PNq3CU9!?^5N9l0R?2+egj+B2*8%6'
        'x&tQ0xA~A7;DAM6(Fn0>04(w`1QxBDM@Ggz0$I`p7D)<KfFe*G(CS%FJQ;Pm_ZiSo7=+D>&BWw3JJ7cT2813N2xY5?E){6>_%1BoC9e4f6Nh*xDGU*8P=swz'
        'HHqFKh%mF?q`%M$<V_ls%{IycX#tvEo<WGeGLRM+f)-@J8NY|*1O^~m6BvNBW<X9{9+dmQjAjBwI~9U9m1aQog{XQ%R8Kjo=S+NqnAV2ARoW3$ML}1F?WZV+'
        'Qvh4>3HGv0#qjl6&B6GvrylkPOa=--2#eN`8hQwWs@5RARuBrjp0ozi+II3Ixx5FGco<`C2T&DTq$&)6q%t3bKt8x{umM$>-b8^O&|F1?4JiOUfGj}UN&fuv'
        'Q}D_SRF~IfKEPxm#Y>X=pL!)!pkGu6F6ps<2k%E}lHhlP<bkw9<~-6QfKUA=tca}R02YSYOv2DhhT7~<ZEB~HIcvxNMHCVoN3w>K`5o<)1-!4X!vA>VdJhqP'
        '^#;^^9!f+>Wsv#9P6W4*;0+S2OoF=*th%x-bH0;PyzvIG?OMm)Q%MC^uc&7lfQo>*iUKmfOfvsUGAF@TNw6^q?j;2$!QKi=OpkP7JW>TgF?<5VRU;910GWW4'
        'fJrXN(}CnUh+s+rf<KaAHxfLI;7|gT^_o-snuumAw(L!4w7Rh7Cu~_1Egv7v$HVV{pl|Li!dntK<p+ek&q9LVli(!;-yy;LB={q~P32A>Xj9FNXvJj@x`Q#j'
        'C;!Uq7WzZ7ktf;UkSpy9a^35X;PWK7hXk)8_zDR&P6b%+2zB&}N8+4?dS|Iqy|@1QOCocXZx>J8ZP+1VFc>0{0>g+uKWBBA0`tEBou*|2'
    ),
    'solutions/I009/03_large_03.json': (
        'c-qx{%Z_A8cHEu-|6x$;m>4&^*I!z5qlF+s8!e^>iKvXI?j*A+bMn#b$-yinZA9n+0o)RVBrdcOBxp@Y`WceL&yYvtBjQGy)oF^ekQ#%Ys^cfFyP5m-dyjcr'
        '#IJw<_kQw|5BCq7hsXO5|L7+l{^{+*)#uIiht(l|^YM>%mk(Fp?=HUITtDtc!o+oDPfTShbIR<`iT5|xBWZkepHpjFmz3rT=7uum=bZ01cUPN_*Smc`zurei'
        '?BVY5@{cd>ZXO>_!=oXMzy196Z$J4-S{?tKPyUSQ^e;I1%c6m&e>uGt=F`9A*FXQ_`47K&Y5cIgyZN&Fdk(XhA-9u1cL!xLV7OsjKHfjveBRw%Z0_%`zWwrf'
        '_vPXJ@P2)~(g*CP_yFd^Ne3UO!_z)|n4v{@*4bHS7oA;oxan}$VI<urVB$1!gB0^I{u=(x*&KX%{Cx5K?z^kYv9K>5?|0krk;8;NXMFg$yMMU&c=PyW>+hb='
        'SGO16Zf-|HTBp~W<@##7dAPdya&ouaj(I+GFov{yTLd?sZ?AU`yNgdZcNdp8+uio!^Z57mS=z(yhl|}WAFsxRcV8}d7q@pe-yg2^X>)!5mbLrgcHHoX_;D4T'
        '-ndgs$Ghyq_0^Z%=I#KDtjG8-A2-{(G5X7W(=q(*?#u3Ovme><Mj2bj{<`UWX@9r7{Nw)z#<9Kmyt(>vaTw0Ny|#=a^Iz^C?nd*&#lx>|cZ2-L^Bd3)`T4@j'
        'EB;s{XJdT0xgK!Fr0$pA?x*Q>xA`zew)=K$4>sZR=7)>#uWqhi7aG^BQ=Ll9^E`1H>vZ?iw|(iur_I&%SX~D$p240lcxZjRJ0Sh}FJ6O>U+y1oZ*T6Nm((%-'
        'dH3+$%|7(uZns~+V`Ci`e&h50V)JEt@l4VEhm*VMZuc-kBlqLu{rLa;k@&d1dWi0kJ<c(-tL@`q*5`Ge>s+UtS}Svzaf<Tp=1(qmcXu~;OC)a{iniy+!>8-3'
        'Z@)Xt|JxJcbnkuHBo>QqzkiH-^?vyjSw2UWPm=L0IsWArrx)6<>2H5^@z1~8Pco)8C!{_e#kH4I=C|!@^$#7}v=~iY{B8OXW9wY^l%}!BN=`F!{oM^MF9y>V'
        'f9s3C;m3@0+yHCjlJlJFG*4}Azq_GgImPpGbn}my<7r;cZ7!@Gt&PXZ?{IL-Ip%V3_)!aRyaJA~wXyhWou>4=r0$HY<==kP?NRd@M5)X(_m5(pJ>7qC+(Eay'
        '+uiur*yG<`hSh`oZA(4AG9NaI{RY2A8vTszrj~@1ICh(SvZrl#msj^=|2=&#{vrK5t<nm=IC&>HhN;7o4$nHAb-3to)#0YYU5AlO+~9-(3WF2|DkN5D9-(=J'
        '<`FA%?V`g~hno&}9o9U;@Cd^r43988!thAFOsRRK=8-FN?V`g~hno&}Gwx*K29V~FhDRD6X?UD8kCR@eljd<+nQIpvt~%UwxSMe&6E}dKdBpqpWbzGE&Eu?j'
        'oHdWLUZ(TPT)XIS)#0YY-Hbb#xB&!%2nLeoaW*_=&12R)X3b;P%QR~qv*s~t9<$~#8y>UaF&iGU;V~N?v*EF59*gF&Xda8^v8+s&Rfn4ncQfu};sy{5A{a<8'
        'm^6=7^H?>HRr6Rik9B3bEIQnDxSMe&6E}ch5Wzr#!K8U?n#ZPjY?{ZWd2B1wWzpfP!`+NKnYaN2g9ru^3?|KE*F1L3W7j-(&0}AgE{hIV9d2ga$;1sH7(_6T'
        'U@)2Ya8u{N6gn`K4os;7Q|rJKJ22G_Ot}M7@4yu{aFq>QX#-c=z!o<!q`Io-rR>4`_-yiBzs1C>i8mAP4p(vw4w)g<7CNrdfhl!HoF+b*_-x{?-(up`#G8qC'
        'hbzh1ceM~)(F0fYz?D5Pbq`G8Gvbqp&nE8rEhb(~yqS1+xRPsdh~Xf^VKbzfA_%4mf+>SWd^T~{Z!z&|;?2an!<AfvLktHQ4znT^T91R)<Dm68Xgv;EkAv3Z'
        'p!GOtJq}urgVEz)^f(wj4n~iI(c|!@$Kfmv%_B6A&^$u(2+bojkI+0q^9aKu43988!te;gBg`_TUZ&JMQuD}_xpvXvs>4l(yBT*faRW&6NW&uyk2E|^n#V~m'
        '(@FC<t<1HH4p$v+I^4~;lZhKZFo-mdli_hPJkFZOS@SsSWje3SwTli{9d0_@&A5|^8$d9KU?6E8-Qy=~9<$~#YaX*+rdjitHIG^Im^F{t@R$vc+3=VRkJ<2;'
        '4Ua|hSTv7C^H?;GWo5doI^1-)n{g)-H-KOe!9aq+q<O5G$Eta(n#ZbntSi%H(cz}U-Hbb#xB&!%2nG@iCe35hJT}c^(>ylKV_TUniw;*E?q=M{#0?-AL@<zG'
        'FlipU=CNxYyXLWL9{b94S#-GSa5LjhCT;-1AcBDegGuuUQ|G`GIxv+EOsNA?>%bH{Fx3uBxdT)0z!f%dl?_~J16SJ^Jq|{XgVE#grpJl+Y~rrpV&c`rn~8Ua'
        'E4c=T3=SF`Hbbf@b+jG_qsPJMaWHxuj2;K0$HC}vFnS!0dYo!-h~c2YVKbzfx(BB4(Rv(=9tWex!RT=?dK`=%2cyTq>2Yv+9Go5pr^mtRaWHxuj2;K0$HC}v'
        'FnSz}9tWex!RT=?dK{b{2dBru>2Yv+9Go6Ut;bR8anyPowH`;U$5HEX)OsAX9!IUm(dcnBdK`@&N2ABl=y5c99JL-tt;bR8anyPowH`;U$5HEX)Os9^9!I0c'
        '(dcnBdK`@&N2AA4>v7b29JL-tt;bR8anyPowH`;U$I<9<G<qD39!I0c(dcnBdK|SLN3F+E>v7b29JL-tt;bR8anyPojUGp%$I<9<G<qD39!I0cQR{KkdK|SL'
        'N3F+E>v7b29JL-tt;f;maWr}yjUGp%$I<9<T)D?j);wm-W7a%oy-c&_F>4;P<}qs?v*9rt9<$*w8y>UaF&iF>=CNoVi{`Ot9?QyfS#`MSa5v*lCT;-1AcBDe'
        'gGuvPHIG&EST&DT^H^7=%c8?ghr1bfGI0Y41`!M-7)+YSrg?0d$EJB~n#Z;>T^1d#I^4~;lZhKZFo<9v!C=xncFkkgJa)}v*F5%>>9Xi>)!}BwolM*Sf<XiW'
        '2?mqq5vI<8DRf{e9hg!Frq+Qec3`R<m~scE-hnG@;3^xq(gv=!F?t-09!I0c(dcnBdK`@&N2ABl=y5c99E~1Fr^nIhaddhdogPQ0$I<9<G<qD39!I0c(dcnB'
        'dK`@&N2ABl=y7y<9GxCVr^nIhaddhdjUGp%$I<9<G<qD39!I0c(dcnBdK`@&N2kZp>2Y*=9GxCVr^nIgaWr}yjUGp%$I<9<G<qD39!I0c(dcn>dK{e|N2kZp'
        '>2cJ09JF5*+OG=jSB3Vg;^<e!yKvFjRfn4ncLOJxxWNen6b2~_R8225kI+0q^C%um(0)~Dzbdp}722-~<5z|8tHStIVf?BvepML1Dzsk}+OG=jSB3VgLi<&r'
        '{i@J@RcOB|j9(STuL|Q=h4HJx_*G&2s?dH_Xum47UlrP~3hh^g_NzksRiXW=Fn(1Szba1rsv<s_xPhv9oHdWL=5f}`bY7Wj7aguT+;q5`aVHZufM5{8K+-(A'
        '$4}NgX3b;PJZ8O2v*s~t9<$~#YaX-VF&iGU;qg_E!~3|wq<Jiw$D(;Gn#ZDfEGyGx)#0YY-Hbb#xB&!%2nG@iCe35jJXXzP)jU?sV_lgpiw-v(?q=M{#0?-A'
        'L@<zGFlio}=CNrWo93};9^1-vS#-GSa5v*lCT;-1AcBDegGuw)HIH5M*foz`^VnCW%c8?ohnpF9GI0Y41`!M-7)<6p+|)TRg$_)m15@fKJr2gN3gcIW@vFl4'
        'RpI=qaDG)dzba1sst^qt91N+h>TzX{t9xAG<0>Cl`ncN16+gE6v1N{}b8MmGDjk?oN9l1eepML1DvVzh#;*$FSB3Gb!uVBj>Q_|_4lx`wIBbSgQ}@6WK1z>+'
        '@vFl4Rbl+9Fn(1SzbcGh70$1UQ@<)igM$o*&5&w}Aebr$rVLVg9E@KT#;*$FSB3Gb!uVC;{Hkz%RXD#YoL?2Ee%0mtK<jbPdK|PK2d&3Rzbdp}722-~?N^2N'
        'tHStIVf?BvepML1DvVzhCw|rQI5dyYJVNt`mAQ7&;i|(;hr14I9$|Qd;Sq*M7#?AGq+X`fJW}(>mAQ7&;i|(;hr1bfGI0Y)^GL%Z4UaTDPMXI_FVji$IIYaJ'
        'iw;*EZaUn}xRZ$+Kro0jkCWkXGCa<j$650@>t#Bx%(aUSR~>FT+|9U?i5oyLh+rUT9%sX2);wm-W7a%oy-c&_F>4;P<}qs?v*9rt9<$*w8y>UaF&iF>=CNoV'
        'i{`Ot9?QyfS#`MSa5v*lCT;-1AcBDegGuvPHIG&EST&DT^H^7=%c8?ghr1bfGI0Y41`!M-7)+YSrg?0d$EJB~n#Z;>T^1d#I^4~;lZhKZFo<9v!C=xncFkkg'
        'Ja)}v*F5%>>9Xi>)!}BwolM*Sf<XiW2?mpS4>xrVOrZl)>A;jaFtrX$u>(`>z?3^M^$uKN16SF=l{Rp-4Qz1(L#nHKT-oF59#{Cd%Ey&HuJ&=okF9=enPcl5'
        'Tj;n-2d31~dK`=%2cyTq=y5Q59E=_ZqsPJMad3JZoE`_K$HD1waC#h!9tWex!RT=?dK`=%2cyTq=y5Q59E=_Zr^gw;Dx6;x&aVpRSB3Gb!uVBT{Hid1RT#f2'
        'j9(STuL|Q=h4HJx`BmZks&IZ)IKL{KUlrP~3hh^g_NzksRiXW=(0)~Dzbdp}722-~<5z|8tHStIVf?BvepQ_KRnOzlJVNsb%_COk+C_(}4mTa{I;?qw;Sq*M'
        '7#?AGgyE5TnNsse%_CRl+C_(}4mTa{X57id4Is@U4UaTD((pKG9w)s_C(YxuGS@CTTy?nVa5v*lCT;-1AksWehR4b9IBOnf&Eu?>>AW)6E;?Lwxan{=<4z`S'
        '0Kp)FfuwnKkDsi0%$mondCYp5X3b;PJZ8;f);wmzV>Ucy!(%o)X2WAPJQmGk(L5H-W6?a8mFcqTaMR&##+^*u0D?gT0|^F`=CNuXtLCw49;@cDu1uFjhno&}'
        'Gwx*K1`rG)7)UUfG>=X5*fft#^Vl?xZDqPFI$U+Qn{g)-H-KOe!9aq+q<QR`$F6zon#Znr>?_k{(c!AY&5S#lxB&!%2nG@iCi5O{>KvFt2d2`2DRp3K9hhPV'
        'rrLoicVOxrxWWdmvVkjY;A$J#;s%CPSM|8E$JITq@Nt!oD}7w;<BA_!{n#?c);YG&ag`2CsiXBc8a<9ikE7A!X!JN5J&s0?qtWB&^f)>_j!uuG)8pv$I2t{U'
        'MvtS><7o6a8a<9ikE7A!X!JN5J&sO~qtoN)^f)>_j!uuG(c@_JI2t{UMvtS><7o6a8a<9ikE7A!==3-`J&sO~qtoMzUzOUgO6^yr_N!9+RjGepl}EoS-i52q'
        'ZaUlzoMhq#Ck#*+q%cr5z0f>D^9ao&R_5A8hpP@Z9qu};d4%B+hDR74VR(f2&p4_5s?>f}YQHMAUzOUgO6^yr_N!9+RcZXHJn^dvoHY3cDGXG-9w*J?q?hTW'
        'd7M_}+C_(}LON+4C(Ywzc%007oD7eX;c+rNPKL)>^EhiBXT414mAQ7&;i|(;hr1bfGI0Y41`!OT_nsFTzbds~mD;aL?N_Dtt5W+_sr{-v`c?5R+|9U?i5oyL'
        'h+rVWVA4Dm&12C#7R_VPJeHN*l8ffC==E4MkHzp<43EX|SPYNF@K_9wRr6RikM;fU1ycJ}sr{<depPC}Dz#sg#;;1_SEcc*()d+r{Hip5RcgN~wO^ImuS)G#'
        'rS_{*`&Fs^syzBt@qXON;4y$;5Wzr#!K8WYn#Znr?3%}}dF(6GWzpfP!_AC4nYaN2g9!2#>xRef-os6u15@b0R64JE9Nx!Wzs1C>i8mAP4wnN4hYSvyc_+8U'
        '4GgKS>TzX{t9xAG<0>Cl`ncN16+gE6v1N{}b8MjlN2)1xlpaUpSEcc*()d+r{Hip5RT{r4jbD|{uS(}vrSq%O`Bmxssx*F8p7>SqK0cZJ*~DGH#l)+LHxus;'
        'S8@#wv01{d1cIx9UiCP<kJIE&CO(_E>$jMAHSuQR-Qh~E0j|M8hQq8#h1TPs^*Crf4qA_c*5jmKmD;aL?N_DttJ3&YY5b}*epMR3Dve*2#;;24SEcr=Qu|e@'
        '{i@V{RcgN~wO^ImuS(-rrSYrM_*H5Asx*F88ow&FUzOUgO6^yr_N!9+RjK`|)P7ZJzbcJimBz11<5#8etJ3&YY5c0xepPC}Dz#sg+OJCOSEcr=Qu|e@{i-y6'
        'RT{r4jbD|<uS(-rrSYp$`&Fs^s?>f}YQHMAUzOUgO6^yr_N&tPRcZXHG=5bYzbcJimBz11?N_Dtt5W+_sr{<depPC}Dz#sg+OJCESEcc*()d+r{Hip5RT{r4'
        'wO^ImuS)G#rS_{*`&Fs^s?>f}YQHLtUzNtMO5<0h@vGAKRcZXH)P7ZJzbds~mD;aL?N_Dtt5W+_sr{-nepMR3Dve*2#;;1_SEcc*Qu|e@{i@V{RcgN~wO^Im'
        'uS)G#rS_}R_*H5Asx*F88ow%yUzNtMO6^yr_N!9+RjK`|)P7ZJzbds~mD;aL<5#8etJ3&YY5b}*epMR3Dve*2#;;1_SEcc*()d+r{Hip5RT{r4jbD|{uS(}v'
        'rSq%O`Bmxssx*F88ow%yUzNtMO5<0h@vGAKRcZXHG=5b&zbc(ymCmn9=U1iktJ3&YY5b}*epMR3Dve*2#;;1_SEcc*()d;B{Hk<*RXV>aonMvCuS(-rrSYrM'
        '_*H5Asx*F88ow%yUzNtMO5<0h^Q+SNRq6bybbeJjzbcJimBz11<5#8etJ3&YY5b}*epMR3Dve*2&aX=6SEci-()m^C{HoM`RcgN~wO^ImuS)G#rS_{*`&Fs^'
        's?>f}8ow%yUzNtMO5<0h@vGAKRjK`|)P7ZJzbds~mD;aL?N_Dtt5W+_Y5b}*epMR3Dve*2#;;1_SEcr=Qu|e@{i@V{RcgN~wO^ImuS)G#rSYrM_*H5Asx*F8'
        '8ow%yUzOUgO6^yr_N!9+RjK`|)P7ZJzbds~mBz11<5#8etJ3&YY5b}*epPC}Dz#sg+OJCOSEcr=Qu|e@{i@V{RT{r4jbD|<uS(-rrSYrM_*JR>s?>f}YQHMA'
        'UzOUgO6^yr_N!9+RcZXHG=5bYzbcJimBz11<5#8jt5W+_sr{<depPC}Dz#sg+OJCOSEcc*()d+r{Hip5RT{r4jbD}8uS)G#rS_{*`&Fs^s?>f}YQHMAUzNtM'
        'O5<0h@vGAKRcZXHG=5cTzbds~mD;aL?N_Dtt5W+_sr{<depMR3Dve*2#;;1_SEcc*()d-W{i@V{RcgN~wO^ImuS)G#rS_{*`&DWDsx*F88ow%yUzNtMO5<0h'
        '@vGAKRcZXHG=5bYzbcJimBz11<5#8etJ3*Z>HMm6epNcZDxF`I#;;1_SEcc*()d+r{Hip5RT{r4jbD|<uS(}vrSq%O`Bmxss&sx;8ow%yUzNtMO5<0h@vGAK'
        'RcZXHG=5bYzbc(ymCmn9=U1iktJ3*ZY5b}*epMR3Dve*2#;;1_SEcc*()d+r{Hk<*RXV>aonMvCuS(}vrSYrM_*H5Asx*F88ow%yUzNtMO5<0h@vGALRq6by'
        'bbeJjzbcJi_37|K4=P9%Jpb>;55ZYwW|dh~W>vwaf?W<ish-|B0iUCkQHkoE=j!S39enSH07cdNr_Lcbt6)~aqJmWgn+kRne7C}$qY@J&C`eQgu&Ah_qKb+t'
        'uH-ed3KkWtD%e!8%fTlZm6#wwL85w36<=>aoCT?Zllu6qGPBAoDzmC!Q^Br+@2TR?#T(*tlrkz&DXPQ`NOc2J-GEd#Ak_^>bpuk}fK)di)eT5_15)0Als6#d'
        '4M=$dQr&=5Hz3swNOc2J-GEd#Ak_^>bpuk}fRr~N<qb%A15)0AR5#%L;is`x@X!})$?J|(b7twi<g&;)^vu%QI`@=v?{nsiWzJz7>~mkIX+p1cq!%ty=I5@a'
        'wl17oOLOBi&v}uPpSzmtdamesT#%_v%dQSH!JNx_Dy5ZaE?{3|)aRbi)^lp8ot<M)%d51Pp8C4Y1n0Sr0hMJ=Kj!qFQ47kr%rfVB4yS~^9s~}0*wVnh%z0+H'
        '6Kj@~%aqAnm+U;xFMA(@o@-9PJO<XLWzsXv4S8J?62^4R<BeyLGCz-J%vS0t&tqV1bhgYn&^!(1)^qFoNoP&<v@599g4fjouIn_T_dW(OATM%wlEXUJI!{ws'
        'UVA#GjG^TTb($*bB4<A4%&D^H&UsvKk&{oZ!!)(d%$$}v<+QKdrd-;@vPh|?sM?st!S6X8?c_3pvNqRopR{FH{p32+{w`?aK51MsnBJ0F!60!S_g-5vh$GD{'
        '=Q@>!v7*lS0Z)=@?Q@y{E(eY2BnRU@%45tt>uf&BDdV;sB%RUxyj<8=)~U=K%Xi#xi<^>axlk;Z)EAslu9mqkQq*e6%M`U(#`dwuQHy12ixjn1z~z9&VwwB2'
        '%u$OaFZohyWy;GD%e7J$b4<Nh$`Y4cE2*DdNG%qmB{I2M#-uEh)Oz9Ry1RXS96fLK^V?QGFLUs`mrdh!td~NxF|D;ObNHN-#=be82jgKdXDl|w+vDSDY_3xt'
        '50rV#Ts?g}-M&7b#zsD#D|xKNGPde*xn)j%+keMQ40`(5Xj3^$DleT)>r$EKLE~Ibx0Bn~N7R&9$D^fH%=0|P&bCZyFG*?5iG#<fj<KgRX#F&4tlKd!<Joz}'
        'V>&(*%GBxrh|^o>_T(WoxAp!NV824RxQA}vo>GUW-2gsKV_nW8?L2EbKJTcWcelp})!`vTwl<bqno~LB>0L3u55GK}zOp0TzCEmZ8VhVpK+b909bB%k*QeEU'
        'QW?!-TR?8hoava;=dt~ur3x%_=3`E+<27NL#tXyQfbz+84zrZT9kk@`^?CKu*?@)d9yRr4PCZ4opMb&N*c+Bf?c_qK<k8#M7t>j9{p3oyj3?3f_qfy<k?Acf'
        'Ph-qE&3UZXvr7RdSvB>Vrj*k;-{48sJT|kz<<vQyWgRKcGjbVkI%8$Oo8bB6TI1Dp?CC&0CseK=$`y3BM^P>zEa{<KLi5aJl2}8fpIu0;p~SLGQj2JA(=tgd'
        'qQT!XNv)!>GcJ?VDw@v5trpQ3))|#*5lv@9Qfp}L`K&*=hH5|WP_3aebaDkP?>3=)-&0jnZyLum9#U)M{l357C+f*F<W2H;-W$hi9S`hUbH}vEc^P`m>ygst'
        'R_F18o|e}+dCxDSTxfkf)K2a;E~=@FRMP(Cs-(V1DaWVqxC!=Uz$kT27Ur9Fau`h-kJdKs>G7cDva5D{Fpi}(3MrJ@mILm`+GUhm<JmEd_rbOV{_>zgPopfG'
        'CZ_Qe9k0;KzD~-iu{`#*+o&Y#S<dr=3Js%DYV9!Oa`IZlvudi3lrik_-k8rWbmST1wP3t7wpv-wu9V*<o@4Fr3&H)X(J3~l74!0t8V}=f_3>6aD)4DkbPM8M'
        'o>8wk9IIu#37uVgI!Pf)+LsH9nSOafy`&6~<H@~W5zC(PNzS-s#*4z(oR>Y7MNeZE=kZ2)vgf`jNUvSZxsP{=nirG!@_2f^&Y-M~iLP~#(ob<uW!$9$)^aqj'
        '>m~Q~SS({JKp%VWwCoBvCZX3c(bN8+y3FC}g)nyUL2;j#^k6!@5cYdhoqIp)Z9YvJ@BMxM-f`C33(@;cV01R;@zfgVPvKLo7s~aL=Df&J>t$YKh~-jFx7jyo'
        '>}<W1#j>MZFXOdvk)sw&Zi^JPUZ!3aIcmL>c{yaYV3yk^^@^FW%ux$w?n_*9#k4b`<%(%%BT@?nX-Sb>F(<EJT$WT*A4U9l&h87Dd6{&4Mm^Ui&(El7nRN1y'
        'D#wS^GUxb^N*rZp9^2li7tVS+**&42Qp=)hETPOYhMvy)I(bah=f_lECY(H@+P*A*enypL(#b=rsE5?;@+no1PpLBsPs*uLxsSp02IjNbcv(dWbv-y9{pE2j'
        '&gWS#ROh-bqXg!DMAPZp6VEED@pPE?n%?O1oa~pCw4d8F62|Hu|D4{|x}xG+MKz6AuJyje-Y@&{DvM>#%WW}@505>6ng;`?x(08L5384)dEA0C&r+sE%2<A5'
        '74|wUljcQI%HyADI?Kt6oVM3~#%tU%r<`>*>f3&*YVh{>z&a!qj4h+>_3N{wwz$&%WfJEE^(8@VYzpJ$az116Wd~wgk3o+ebCd(Q=QC`td(d;%Jc{UPznz_p'
        '>2(u&$r>*oZM<5aCrzhG;}tGVqkiLg*1WjXocff;>OM<Si-&UYlv<WaYV|Dl9m>@+m%2<+>u0&AP%a-XQ`G9=S&mpeW2v42Q>*7ZM=YM&&v2>LQ_sQ6)pIK9'
        '^7iBjwpcwipU;R|J@Xlpa`jB<JWH*fbl%_j>e+4XF6DQLzctV`Os-*e4Yu>=hf7-zvd1!L`+rR*hfZ&K)m@;uhHmjD+hVDJ<pP!rST@{Tz)=oIIUMC!**=PE'
        'sIH;8hVB|1$FLm3atzBcEXS|AW#*_H_i}M9qfk#LZ|g6KbjzQPayrWCD5s;Gj&eH6=_seA{B=W`xgJkn0vwh7D0uq&JlZQ*E?~)Ui+pm7Pj2;3j`3+_`zWrV'
        'zHB(-)o`!RjY4J=R>!jGEw8x?bPFrl7K<1bvZH*mluwrO*-<__%4fIw=aucFxQ6N)nrrA5N3tyzA}mH&kS~waw$9@Xr%!qR-aqI3KF_d`9pl+Co*m=at^Vv7'
        '&yMjIJJ_7pqZS&q-q;8B|7`}|rFDxc*%k{J7BMVjSj>*`;utTE@!}XSj`0`M*fg(mo_p$@C5`vZ>0MfNpKq?ATU5!mSirD|VIjj}c8piYcy)}|*YaV_R+z}K'
        '@zy-!UE1tEZ--J`Lvsz?qDr>K0)|EG7_XM`Y8h{i@#YwBZjCp`aa-BWi)*N^;lOc8>$WdQUj8{A1RPN%i`N2%MGOlW7PDi#JI1?XygSCbW4y0y=fyQt*U&7E'
        'WLqpmSd1^4*t{;|E*=lZ+DDz=^ZPuD+15a|Acd_+VN23iYuk9_jk>=~`*W>1w_4uk`SBFnQf*7KE#2exz~Pa@L$}q@S4vP=`h9ik%Tr&U`U2HgsJ=w?HL5RC'
        'zfz@sr5OE6HTsou6rONffeLfnv1PI?vu*JsD7K~AmS$VJN1A+-X8|58JX%Y*EkIw5bIj{0=TzI&N^PT5=KI9SUShT_en7>xRNK;QOZUK&Z}Ozrd%@SD@Wtq>'
        '!>)3jOHMu4S}^7JTe2-qVXIT&x;wV`@f6!qZA-H)-Q!Na3BJkG0MCP_A5QOu(|h6cUO2rMPVZIUTL0EiT|;vX-2zOu#bSpA4~rfaz9S!wV>piCIL6BMQCvfH'
        '4b3%l*WfsY<rtP@SdL*ihUJ)UfzxqJ$1zv7kK!7tYiO>aTO7%@Scr~eT8?Qsrsa5Y98Ye6PmbehW&0?up}L0V8oI@iY>R~mi_vjBS&k>m@$5LB9mlg<;PcA%'
        'QCvfH4b3%lizC?<3lSD0EJ(+(e;8)RadsSM$8mNGJUfoF<2XBxv*S2hj<e-BTaL5kI9rah<+wPGi{rRBj*H{CtZe7iH8j`IEskVcEJRq0upnVkI*zO3xH^uj'
        '<G4DG>&kXsTtjmW-Qq~L#X^L|2n!MxrQ^6cj+^7SIgXp-xUFpG#Whsd&@GN+TP#FajIbbKQ96#h<G4GHyW_Y!j{C}XUR*<U4b9?6w#7n(#Rv-$7NxC0Yy}8g'
        '0>ajSutgwj6$o1f!q$PXg&=Gt2w(8QSA6g#AAHS+uM~Z-g!_8X7lghd^d+IM34KxMt3qEEex)w_O8NJd`tK_RpsxU7OF$>7!b+;Jk}9mE3M;9?N~*AuDy*am'
        'FR8*ys_>F3yrc>*slrOC^0xtwEt74TZHpg4u`SiMG~3cW(&U>w3-C0+qqT(F;t;kvge?!9Y6`2G!m6gQswu2$3agsJtETX(DZFY5ubRTErgW+)ooY&_n$oGJ'
        'bgC(xYD%Y?(y69&swu5%N~@aEs;0E6DXnTstD4fOrgW+)ooY&_n$oGJbgC(xYD%Y?(yFGkswu5%N~@aEs;0E6DV=Icr<&5KrgW+)ooY&_n$oGJbgC(>YD%k`'
        '(yFGkswu5%N~@aEsit(QDV=Icr<&5KrgW+)ooY&_n$oJKw5lnsYD%k`(yFGkswtgnN~fCAsit(QDV=Icr<&5KrgW+)t!hfEn$oJKw5lnsYRZ*=7-q+Db{uEN'
        'adrzlJC3vCI6IEB<2YN6v*kEjj<e-BTaL5kxHyiB<G47Ei{rSgZ0FTAG}q8Aj$~UbL|BZlAYoBDj;rIiI*zO3xH^vO%648{Lvsz?;z+i|LWIQ#3lbKk<G4AF'
        'o8!1Sj+^7St!(GTHB{HoEskVcEJRq0upnVkI*z;JxI2!!<G4GH`^t7+TtjsY&EiP5#X^L|2n!MxrL9411qfRL!q$MWMIdYy2wMii)`75vAZ#TFU+}?KeDEb7'
        'e9eci6n(IS`+Cq9guWv5C84hgeNpJELSGhsr7rwR`S+Fj?<)nMuK;07K&P70s;0E6DXnTstD4fPrnIUlt!hfIn$oML^r|VnYD%w~(yFGkswu5%N~@aEs;0E6'
        'DXnTstD4fPru3>Qy=qFYn$oML^r|VXYD%k`(yFGkswu5%N~@aEs;0E6DXnTsubR@Uru3>Qy=tm|^<nqrX1fz#)b<*G{yutg-B11t;Nv&(zNQ@pQ}eo>{MXpW'
        '?~HlPnoK8$+39)RPmCY$`*1@)%u{Xaa`MFl$8RBe%{t6k!TyWa_TSWWa1&>oXC3CRm-Tewx~%6(&tHDC|2Dk*mc`@O@xD=KIfZMWYjDiHzqei+G+QteEgs=7'
        'ahmvK;<Jgn@e~uUCf-cEJ6sm9LktHQ4l^8RGYd4cKr;(8vp_QoG_$~!8&5IuYU0hryTfGxJH&91;V{F2em4sb-`#vKe(dHYOdXzdc-CRlWzpfP!%c^~fs;(!'
        ';DiARgA@`fG>y<SLeq$qxpvm!qQg~(n+|saCz-gx2?G=csiu*dMrs<VY2?aWJL_=K;i|(;hr5B3Ox)mv0SbfkJ&jjiw(6#S4pWCG9X8j_I$U(P>TuKHZr~&n'
        'H#lK{!XVW&LemIMBQ%XznQLbqE;?Lwxan{=aFU4|oG?IPkZKyKX{4r+nnte7wX+Tv9j-dubhsNh$;1s#7@#mn-_iIdx0_$RRwr2Je)7-pi+f*^UVb{Op5#;>'
        '9icB-{4tlB^e|q2U8|>)e~#bx`I7YfJ)P_Mt4S}vzV-E_mnkbJBW)*NrudT8e$1erzclY1pm)ER_Zo*L;N5(_#-G1r;C=jsu`>wgSy^56eW~&ih7MDQCmo)3'
        '*o>s;aMj_a!`;AfFbz%^pfE^bpla5sS*K>5nssW{safaBjHKvr)#0YY-N11$4Ne%KFi2sbzGr>=qqey1$sQ*@O%tC?d^Yi5^V**5UgFc$#9yXndDV3M5|Y=v'
        'Za)8ho7%d4YU?(tt=p-#KW?kqy1i;^Hmj}Kt+r;n+M4}pYc{N{*|D}}%i5YfYil;Gt=YA<Zrj?reQWDBuC3d-wr=a%y1i>_Hm|MOy|!li+M4}qYc{a0*}=AE'
        '3)`AKY-={Lt=Yx4ZX4UWeQfJCvaQ?6wr(rin!W7%>zmE?buTN2pXJzpnP;9c9e)kwH3{a!H1Wgma$Zj-7tK7+n$4#VLoM@~C!aoko!)C!F`up`-b}ok`15ql'
        'Q^3rDnj8)Gc_!x;F!DUFxdwece~n^U&nH>OA833_(^LL_`+JSU#A)J_iO(kP##2nZns_tu?r>Sa4lx{LILvUM%`DK&0?jPY%mU3U(98l?Zal@rtBE%g?+%v*'
        '>=462hQka8`rRyCe|~rpKjHimrVbyvo!^CLot<^K=y28Hro&x_UtYeZ_YF8JDqrKzNcq0u{N3v{{tWh<1ZXCqnZ&zaq<;y|I-GU5=y28Hro&x_-@V4Z#tlvw'
        'pfE@wp;FUGO(QjpT$yWU9WFXtb-3wpH*k`P8=NpeVUWI~@!`8C$m60X$m60X$m60X$m60X$m60X$m60X$m60X$m60X$m60X=;NX%=;NX%=;NX%=;NX%=;NX%'
        '$m60X$m60X$m60X$m60X$m60X$m60X$m60X$m60X$m60X=;NX%=;NX%=;NX%=;NX%=;NX%$m60X$m60X$m60X$m60X$m60X$m60X$m60X$m60X$m60X=;NX%'
        '=;NX%=;NX%=;NX%sHga+>#J|Sd$@SG`n;3Bt#RJYpnVG3qyBTy{z^Vu%KKlBDV1~I|3aJlKn*U~g7zK}mZF4+Qbe30A~l}XuhWWPS`kbuf@#Gn>c0f-HE3@^'
        'dk@-!Swu98h-MMdEFzl4lX_>Y{KK!%?tgMS<M?&%%MUQPnHkI~gIQ%Ts|;q9!K^ZvRR*)lXjV_Q)tNb`mgd@6TH#TXefJ4QmyAe7#A<M}PQkQJ!Oc7c(>kr9'
        '{!7sQI<2g=XY7BpyL9$;{0a5*547NdJt8DU2@z$8I18qAil%jnrgaXcbq=O=4({f874=_&_8PRepuI=<Q<M-fgoq+U9KFrr)R@XN^YGJ<`Q*30-+kiiwB}%1'
        'b1<zrnARNJ%{iFX98Bxcq&nxEdu@IH-#(M>p_7AY&e1gIXqt00%{iLp9Nnxrn$;4_Y6)hw1hZO#Sv?wI_e(UDGMChesng}x;Cd}+?-3s<N{ARkL>VH^5Rn$l'
        'Y7J(!2D5rJ+fGQ+{<qQ7{@3Qy@#iMb^XK4t(RfSH-h%cX@sXm0h%rQz1+!YCS*_8mwqRCUFsm)NS6eWPZ555L1no6wf1SlLc7w{-e_FSEq=>MHF+`Lh;tUaK'
        '!L0URR(mk3J($%V%xYgn<10aX4cc3TKSc=<Lx?DPn?=s^*vF>CsWLS-`+<nGNQj68C`1YrA_?lm$vkHw^|{pjZ*AK$8j&a^e9rF@YLw8TgdP$XGKY{lgxp0U'
        'MXWU;n&ME63gxI!j|v5;P>~8HsZf&&MX6YoidCmrc8YZ;gi{(RO~Q};E@6ri<|rW?WQh`Ll+dDt9uk$pjF3x&Tp=VYn$k#RI&pk6BTsFvCFMSz4|TGin4(M0'
        'Q9?NC5+&3qp+yNjWG;mnA-U0w9STke6{iz-c|~s>jr*U6ciJZ+1qzV_B@F2A62c*uD4|9PElTJiZ7Iw^m=ThRkj<}7FoM%O1gCijPV*3)<{>!EQ$MbB-d=<D'
        '7PR+>pA;oT3?iZs5r>FK3}zX@EFzdi1ha@$)PD)uYtY_;_8zncvxsOG5zQi^Swu98h-Q(&y~<z~8O$PAQU4`quR(hY+IxgQMF|l@!7MVGMMks8Xcnhn7N_7|'
        'oq}1MR#E>YXs<zg3)*{xKSc=<Lx?B}W^syUaf)Vf4rXx<W^oSg)p-^5UxM};w6~zWNBC2e5HW;^B19Yovlzbp<X{$aFpD{u#T?wLIhe&9%wi5^F$c4lqgl++'
        'Eaqqyb2N)Nn#CN=VhLuk1hZIzSuDXUmQ^&q8nm~dy+`;{ln^n5h$2KBAtEW5#Tv|F4Q8<hvsi;!tgC2zC1`I!dynv^C?R495k-hNLPSz9i!GSN7R+J`X0Zjc'
        '*jCZ_O3+?|_8#F+Q9{HJB8m`kgovbI7JD#@J($HF%wi8_v9F@>m7u)_?JdHeqJ)ScL=++72oXt9)gOsFh}0cK@(v<>2a&*oNZ~;w@gUN85Q#hpMI3}G4ni3R'
        'p^k%C$U!uvq0|#<J)zhWsy(6H6Y4#o;1eo7vE&m=I<ck`i#nmIgGkm1PR0<Oj3GK1Lv%8R=wuAh$rz%OF+?Y02v5cko{S+p8AEt7hVWzz(aD(n1-W+#Q<N}A'
        '3E?11lu)CD7A5qMs1#;|Tp}bBAz9IsMuHC_#Rrk(6C8aZI{HF%^o8i?3(?URqN6W_M_&k!z7QULAw2p*c=W~K=!?P87lWfO21j2Ej=mTieK9!tVsP}u;OL9d'
        '(HEnmFGfdSjE=q-9epu6`eJbO#o*|R!O<6kqb~+WUkr}E7#w{uIQn9A^u_4ti_y^+qoXfIM_-JNz8D;RF*y2SaP-CC=!?P87lWfO21j2Ej=mTjeK9)vVs!My'
        '=;({l(HEnmF9t_n4354S9DOl3`eJbO#o*|R!O<6kqc28BUyP2v7#)2vI{IRC^u_4ti^0(sgQG77M_&w%z8D;RF*y2SaP-CC=!?<O7o(#uMn_+aj=mTjeQ_1O'
        '{p4U4b1;iJn8h62t2vm(9L!=4W-$k|n4?+D(Jba@7IQR<Ihw^B&0+~=u>`YNf>|uVES6O?z8bW*puI=<Q<M-fgoq+U93dhpn8g~*Vhv`o2D4a$S*)vQd?jda'
        'L3@wzrzjy}2oXhyI6_2HFpDji#TLwB3udtev)ESA_)5@TgZ3WbPf<d|5F&~YafFDZU>18Yi#?dd9?W77X0flL@s*&x2JJ1vpQ40_Aw(1*;s_B*QPm%bJBZXB'
        'MDh+IeFu@igGk{)B=I29co2y^2t^!(Dh@&!2ceFGSja&%rJ>XlYCWOY6RJI-+!N|Oq2LoLKC$EzOFFTp6N@^bs)I<@368!P9epu6`eJnS#pvjZ(a{&9qc28B'
        'Uks1F7#@8wJo;jI^u_S#i_y^+qoXfIM_-JNz8D>SF*^EUbo9mO=!?<O7sI13hDTovkG>cleK9=xVs!My=;({l(HEnmFGfdSjE=q-9epu6`eJnS#qj8h;n5ev'
        'qc4U>U&|ja-6#C!koMv7=F9!V-RA1c!^P#z=iBSu!`01~i@V1!BlFiU7rOd#`}lBi|J{bUjPQrLE1NoPH=BOBy`0;oZ^~v{E_d8~n)BsmlXeqX_r^e`so~?a'
        ';r3JglzYwiH204m-o9IM_ru9$=lt<g>2sgw37e_)xo&IPeVp@D=V{(ym$55#J5QIFpLUy1A5*H+E|<%XbIRLR>f2@SZ?3=J-JM){`ZNZZcKKt)xLDav_3~5u'
        'v||}poVOqA^l|%fbNO-0-N(zRY<FqG)IWg(RKs>Vy<Pck_x;uGPfo6USvhS#UACI?_)yM$*V>%7J!j6JE_<GES+SY1+kLETml&z3W5brmAL@>8SH8U2?vB@e'
        'VSdE__J91#zxywL`PYB-m%sgw|Kgi({_cPOhrjzz|Ms{4{=fgtfBskBeDgQ|^Uwa~PygL-|MXw~?VtbGZ@&4%lxB?JfBTES{$Ky*`D5RFlk&w28+W_g&DGs*'
        'yT1L^?~;;#_z+K4;P;#BtL<jL0$)aXIe*&K{3-3)W%{)HSjg#9|G3+Nb7d);u>!WcIkoz6Q^&GPoB1;Dc5SMtm7Vp&^B{lo%JOErxqVnHjm-uFb?fP}%-puQ'
        'm)&kR_5GJsr1BAEthi58P9Ha^we6fam9g6Eb})0vj~n#23EVvXaCLpPx%<_{+3oV{x8BEHwZ9oJF2CDd{_$cI|6rWQ-vJxfzrOl>H3qO7%x>=wze<o!zRvY-'
        'w>d=LzVYeHSkX7P<C9lU2ktL!?k+Z8HrKy;xVpU9{jj@y+(*YJ9_}7@Z=1{G_4UR6{=K{zt84S^?&A60*rPdJ5I<XNFwd#$Ke`{+JFfg=!k(Cm+s*y`ZhO|>'
        '?s{`Oq9>?o?Q8Zaq12QT^4qu8eEWEJ^YQB9^SGm~pD(#j|M}~BeY>|t>LF)8<bU!9|LhMh{_qcut9rkUJZv5w?=SXu<_TS|JIsNU(KzOG|83XlwE4J>Pw(YJ'
        'lLGhB^s@i%E<TM3*!Q}<cpcyS<URGfUp`)qu6AE8cNe#JgWUafKW(n>&vJJ^-0m(P4y}v997cL~wfT6xJ1moyusUnMzWTD;-0d4Vw)FGXUp{WOcLV3;KH<Fa'
        '+ufHj+xyX{^QQZoeShgR`kON@4!6kvPb1#md>(7~xZY~ZIG^9Qh5qoX+uifpx&Oa__}rE1<L`(6D`*~Wt_KxkVeQxU?x!g)n+Jy7w_^tj(mro~xcL6+=KA$k'
        ';F@*XfAw-6&v;H_hu!@Y%W3%VX>)ZwR{rx=@Opct_c@Pu2Y!D3i)GW}m;1-t+nc-R<$m7!dH3+$&Awqg$@jP0<HNqIw|TiA``-5Ancn*k$4{P;^Wo;>AC0@|'
        '>igY+<Mr5o)BYPD%XkZ6Uu+Uz#+LQn&BJj^{Ow=;+28)fpa1M1r__J;vckuWd-Zv9eKB^h!?w8o_UWzT-#q`}7pJdFCyVIw=JxjL%eNO}Q@#3h^|q-TUhaPX'
        '_s0MJ5AWgk$N'
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-o!1c_5W-+c&xl88b&_3Jru5Av2*8k|B{HN@R%0%n~wXDBY!&Ib{~2OtFZlWG-Y{q6`@pA+xoQbKUR#eb4(m@80{{`;YtTx_*x7Jg@WjJC5r{=pG&2vEScs'
        'P?FqlIk{eOu{nBFM(T#=O*c$R?eI%EJ@3mtH|vSQ%eU>beqW#X{H1_3wCjY^L(E~e8@R;7Q^Qu9TT!*g>^k=4OH<!jd)D3_E93k%CdOigu(QyC-RQus=8%?%'
        'q=^pf+A0=-KBUEB(gc3zJAqU)nLwInAuSq`7UYSfRTk39dckBuhtME)t#K2(HL13}P1@YX2GymJc3QC8tNNs%;+>#AtXe)+ZJE&Vi(t6DYP7xCiN)t*@ymqk'
        'D@0?`_RF2^UMw~ri;cB0bb8`h`KI4@=<LH}kE%x}<i|ZF;@q02%`AqSX3WY49y9zhea`Sp+lBLsvx4{`zqtg4v$g@o8fRRH;)fp0Y3-6L3*y!O=pt|3_u1Rt'
        'yUj)34c+*(x$MOU1gQ!pF#O_hG1jPx>M}k5^2%<`zdpz3g(iMu6F>A+KyQ~=nMfRqSeZSawrlEA^;K`)GG~Vzj~WMW-Ws@BQ@P<VX`)d(e_o?D>P4tO6Y{Jw'
        'J%3CIif|Y=()j2iJFfN7#VhMj5#!`aj?df$ZV1p=X?2{hc^>zT6@R_W#RXC}8);O{uH<H1ZoDC$TYRksy!*~;e4NEW6;@XQ;nI5O?9Ah(>SZ?`2#^F7oQNBi'
        'D?1#l+veiU`PWQ)X6UVNil*m_Pnw)RmaMmHWp9ZIWOswu6EdoQeV%Ut|2N2=5Bw|83ix0J6>GIO99A#D3SbqpMWOy*b$9)I){zCv=z%~1)eOJ-ZMlWcI&{d!'
        'bXSkRm8w;0p2dB$AA0#z1uZ}%_~2E$j;xrIPQEztU%B6>^K;80uID~u=1a?qF_qBdtT8)cnqu*wndQUVHxEK0+gApf99$y%3wQ|oR&O->($&dY4XT%9JM+=?'
        'dbv_H@D{rYn=id)qIRx-bH`S{-#h4)8*eFK$KU8vJAZl;Jvx6ma;UeTnc8PuiFGJ$QN6^$m6ooza1PUedo3Vr-uQ-!+Ihe`#5Qh_nYGYwkRnvhUCF(-w`q>G'
        '0aqok-&di}nIp0^)lG$)Fg+3`BS_c#qo}J$E^dT($jTX4D_7ajD;wnOo>1hp(>r>?vWNO*L+YDsp37m$uKLE6G^>NS33n#9Dmncz-VrTEXRND(0*PY69fN86'
        'PL~nj6r)a+BKOGIi^{;h%9{}CTyd3;zL3OyrZ$jil6NS|nYTl(lCw`X!`c1#OQ%zPqu!T$?!W9}s(Mqn?Joayokc;K7Bl*mpCY7e;x?08xg681^_f~KT>onW'
        'pTBAze3|L{^0GmoI=jj$EWk_uVGWJXG|s_?X}(8JpU69u=ZquBRbBK+m+c;~*~F)kLYBNSnD#+7jDquDeWQYxdyW)0SXE|U8IicdWUfOwV<>Xx=S`73kKXge'
        '4NPydORd8!ef7g?Y2+7iIstKR<FD=KinrC;u?ks2P*xx+D?5<MtwSzuop&h18Mh=?sof_x6(Dwd*QtkfG^;DsIzg@%X0CIe8Q$zFDQ+09ed%Nqwi#eGUZ>-;'
        'wgJ&L)e@G3c-0fAFela9*f6PSO3ThBuV#HF`br%9bc5q!9&g8Q@tR6*3arbCTmDh{?QBvp>+_>8*ZmvuL$T4%SA+*PS>4z0BKU~cts|+^uV;oUndyA&(P1E-'
        'x1VWVySMJG*W|Z0-xrWiY4*yLf>AL)mtHVI{6?s*v9|ug6nfI)>}*KM$As!~pV419`jV=l5l$2foG9hkMfcvcG37w5*|NN6)*ol{bN3#L6t@*H=9FtVZeqlt'
        'oCJZc=RZ5(>o!jNB`V>8dP0AdH3xsQx3EGiQQe(;{LU!r<afO*3Fmhm3C^SBO3V+r?PB_cy2S{R`$L4cIEZjjKKKiD@fFe6k*!tCroK@ATku{u)=br)ml8?5'
        '6C_~z<z9y_=K{aFv36}dltJH~8G{>5K{w~M_1&e$b@kn|AAAwa_7pfL`-ZAvaLpjW6J?id*K#T&X2$q0!UpsT=7+qHhV(=eNIwGJBf7AXNf}6=?f~gqs;rZJ'
        'W9QTtWa_9ITDT1jMWdI_f1f>QN^y^nAM#qr^h<(_N`m;W$tP*qF&kCSa|)gXAD!mO&rLt)pS_qBEIUmva;N1}%1rHJ?m_3!7W=@PwplWD2Yh8c1Q}AbIFt@~'
        'G3(DJrZw{A=O(?37T9w#@__gGDSlkPMy98u9qrxr%xD45laV^!CR6;wP)vW^oVvR_6f?}tLhbB;3?BT8m#hC@UImn9!LX5q{~FB*qFvR!+b)wb^E&!p-X`b+'
        'GT{C8FX{fbmw-RNKfFux|0*-LQ&IL+mgeM>_S;9hAV%b(03EZvGHc;eRH6ea5%&#ca)eBoc?fJKgM$ckN8m^DVtmY}_*(~TlB-fkn5A2w4XucRA;^G25DaL1'
        'ndW~n=`Wy!?;v64?gZE@EoE`2ViAGO2;^sBOcg2Ge*JWMi#DZ)0;7;4f^qMaMW#Ju(<Nluj!cyiNTq_nWdwF3@Ekd4ZG>9gt-|evC5d)y{kj4MGdWI&Ns${s'
        '7LLdw3%RxZL2g3`^a9X$96*D%RRHBi0sImUwJeqX=~K&JQXoyQhVx?<Hq{eEFv0syd#WPSb!0k;Of!)GLj=ZcAaDkOB?#;xgPSFtipj6>fAESViphCQh|q^$'
        '@tFE`=IxW5Cnr<aZ;N}iEB&4^nMwiLFIF4}+8bwjjy$l*(VToMf;YI^4my#_kh&DVg&YLdZy)h$|9-C6N~rm^x-a+OozW|Sk)CTuoBQszD<UC~Z!z0d_#^k3'
        '^@l)2;ABMLi@*kcU_;v9yr!V;xF))w7u0-P*q0X~I0e#%HgdCEp93oMjm5r<@fVXZp<sLpTn-0!`@Cld6fS^gsi_eMf6E$>T2LfU<#PK9ZuFW9ZD<ml8|!9Y'
        'Vc+PbWxZr)P=WOPkh?CX^(W)OdkK`l{RD6lRpHKzh-?7f=O+DK?ND-AIQ&krw4uf+ImA1gM%uM&!zM<>K|ZEmX8N@_7XnIA%}Pi~kQVvys@(`(J;A=v`QMq$'
        'LM?<CxOC36eoTwA<j)HRb9B_#pbA4lA=CPsf@=A>*yS~+=7f!l3F&U4E5#($_LYrQtdPCZ*21EFV5E&|aO~njPfLOV%iVV0H{!O7x|}NmgIO{D(?uYTelz(W'
        'EM%aLp=|Nd>otwA4MUGXkxrn690y5iTZ1+Y^ci~ZcgQOOQEs>XY(^&!;{I{j(lE{IWJY#2F*Br+X$f*6?iHcq9j&H9yj-l0MAes@0524FL#_<jU;TIc|0!@5'
        'G6b$YLDPm4ypJ4sA8GJD%#R~`o&WPfOr~PpU-li4`dgouX;}Xe1Fhr804c(5rny{*G++dg-k{8Gkhya-9wH$v(8^Le;-zD;>3qCro#ki_6~@s(7gO7%!xjRj'
        'NDw+Pz>G|KPz5a!WfapF#au)&$56~>6f-{ZZhL?4&cNq6P=X37jJql@<`NQth-^QwM@qoMJBjQ&kbMRUd<q4AfC3)}GD|V7lyp`JI%Bufa$43|h_3$p7`gTt'
        '59%)p(s4lkDp{lm-AEDi%E<Ps2pmSBF9Mgy;2HwIH)>AafO1F^TakN{<X|)yB2O%VCR3MjOQ3~L?NGoA4I$2xNe6-e<Xw>qT(#yt6IT|29&vw=%@8c=E65wE'
        '5yl=CT1-k;B<S1D?rmN?O;C_SaGXteovH}FxmeRC{ejJRQf6_-hvKJwnH82myRa>ub-7@%jg8nXUi_Y*ARREjhs^(|E!r*1p~0XB1_MKQbINf<cjokFU)$iA'
        'rG?>}ZE$|Y7C{b9%L1dKUP4#p1|^8kgBv>2`sDLT;vu7_Me^vG$4|17k01{m!E0~?lN4A8tbM%sA&-Dmnwp#?@h`yV5jb000wrg1K^24$oll6|saQYR=N#Gt'
        'O#~f212{J+W6D8?Kbyc*P(aCb3m9#$hT5?{c-9oaJi&sxw9^(qXe=14VwQe>g51}csc(XNV3Xg5AR4mYr@v(I<y$?!tI!_t8R=2S1(35d;Ggaa{;Dmff9<`e'
        '23-C+mQY%YYEr5-fp&V+6x-zIU$nuIAM#$>w0^*tvt+p_X5;Ix4kPVtx0OG+&w{J`o%3@EFGs2u$MeJ*Pv2lk_N+Zo$}?!WeyiH0*+;mN2PTXI?OK_~2az!C'
        'z>+KFO~2?7tvFXcZKA;>9Tqi@MwPl)A-M*XxaWULl=>P@*(;@lp>`^WWHD;#{M0$bz^7ye${_~cKn(nX7?_6`XpE?xeE<k{E)M$g(;iSa1sDw$kUIAKGa7vP'
        '@bC8jQ(#?W2!!N8dT<o>^vd7z{{JV&QxpTuTc}0+T?hKnXZTSb5(Z-}5Qgk*a@`;dPtj;_T&@yGdE*u`oML87twKG05ai${ZN2u=wzj(xCFVL43<FPjN0D_s'
        'vJOSobU?g39zhgV8HM#lVHZ)@@hh3f6J85__S)%FAhuAPPfuALr_1#i!A$_QoN?e><OF^d%^(j$xJd*eQ7DQ=ppHKRrxBP7BpfaT61D*e<^N%_P5>D2&LM+x'
        '<n;}CMIaD2kHEJGTt^^HAOaVzWP18IV+*7xy?u82t}hP@U_v~7s4?wiHE>31P^2h?%!82mG6KIK@Dc(e$RN@LXQT-#NE1LU6%3Ik<cMVKynYuH8NBvsCFnZ&'
        's{8-py7g&ApnZ8@1%~{0SD+O%t}#z89Bpnqtc*s3iasO;1<=es{L0VmD~$j$^`S|b0mxMRH@h*ReJ2v3uV1G94?1go&SNk?lS|3<%7kL(G`LKf0RsdPk<pZ0'
        '!vn3^M?P_&aqe<4{Rom0K9CYukdg`oLmP%wvt37a&|KmNYA`N~_>0sCeP#q^LnVgX;NNi!{KugiDue$TH^Diy!#=i{UKN@$fvTg&w9EPZ`S-b;z~%V!@AEnJ'
        'I4?<DfUj;B`0DnE6%uR6QPH^&(2u6#wtj1lKpd3s1{|z}F@H+g_3zQ-^-a_IZuEt;nFaYrP)n~tPe<V^VbuxL=syN?A2eHBSB9@6HISs&2{0i|+rv`UpP<hx'
        'ME_DWYjwj+p#0Bw|G#!(-x!o05p0Rvdb1G!5)k$N2he0nnHR?HrEt(98JKX~(M)g@K9z9akm=R`H-9o{ge>96m7%R@g%>Fe9|$S`3<ZL5KzKhi3QTq(4bnwY'
        'AgKQzpg6M3?eu#CrFihcu;vOfP=Wq00#X27G!+Q8Ap_ZRXq;VN5NJ;Z=MY$lz#j-iV?i2x54S0|V?$sn51AlO<%s$LvJF`}lLbyX$JKk{96}wq^+OzZ+bH$9'
        '^+O$a+GzB7+bG(+(^Q3D35OK4J?O0OojC6}>g;($_NZBzO1@7W&PleM>56PQW2>VhN4KLR%bPCD5bn3p$1)Y5W9!ma*({1mxtYeaNr_j&82aG{>h3;~lnuiI'
        'jMNp)!6ttK<pv!wZcID5^WOyHc5;d9H*j6`f{t6daUB<r$I^`U(%nCqUVH%EakE;c7k>!Fi0;;<Or4L^x-*&<zbn*|LnA-94(BFYvcHWwZ)^QVc30<t@UBk5'
        'BPcQ7bIPfLZ#q=&&Z?(5JO4OpMhSFYysCj=e+Pv?2!qw{=E9Z45>}h9J7*uCbyUe?w`en?4+(0yyH@?@&ye4~y5j9evX3xdee9xcx?sh$#Ojw*d44Mm+QgL!'
        'ZP_$qDgAjcQIpr`GB~!5(RI>2KN><1F3Y1fduSzA@`PVJ^Yyt$m<}FsiZstWYTtGf`h^rru_jN!EQ+*>#dO~h8qAm<A7#{}E30r?#nBKOS)bf+voaISduJYX'
        'TD&<MG8tq-shqAWR=?x~F%0GFFdf&qnV$Hikm{FYFsvOdtm?`_VVK3haEdKAzxcDi1ROiE66q7O6ESBlex&?({!HlA{HtN2Cb!gI#Y(d{c02MqrjUMQQ(%1E'
        '+E_8l6%MSJG)oSeshO+JT4E(suKD37giSP^FF`iTd}?1eOR;)SC3x7h52Q#7IL>>tOo`Oc=7teYtJxRgJ5NI~R>erAp}cBBKUZ%??^<s}Ux-x(dtGDt1?6g3'
        'fD9}k!3msop>D+#(&)rdsJjvBW`Vku@7~c??#O2Ezw^zMlJ98bS=(*T{P4#@5MlBHL@<Vx4>j){^@ANd4zrtE1VxB1vleENA2KV3-w{od<2*NZ$++Ra-<*8m'
        'EdHdaEIag!GTeM9YYvT8mY!6rtlEufS~^C}+R-YkuIwyT8GSu&m;7R3-sl1F8bS`qzP%>y9340YHxvU5^mobsE-W3@N$XiRbmN70?Mer)N+ZO#_woX32QQ-_'
        'N~#5Ee51gY1qIs&!IV+3NP}q{gW!)#_6=dmLXh4MrI&&9E#&m4i@scZsG}875*P7jlv}@+*6N|gjqEy{gDj)$up_%{qvHw3>@NP!@TKxQA3{4dew@aXZ;qdL'
        '{83;}F*?u7Zm0X&`E-=P*O&YDd7IQ^hxZ%J@p2&00D&3^Ja89*oCq}gAn<iWl5X^dk0|TVa3&D3g|eY2nrsyTRyb~CbrrcjMPLLO<VBzh0;>>66FFow*Z4OH'
        '8&vois8`*OunzGGA*(=SwTP@HB2iXh1coAzZ9jkxQ3%|Rz!)e+RgzBqotJ3mv?@gLQQ)F;Yhy3X8j#a#ioel!giR^ms`1opuD3o10u2zTj6f=F1nxoLg&*-Z'
        'Y`Ca}uPCz9&Hp@~(X)LEYDsUfo2=--Cz{X~T`veX^E9Ef#Wu$bzrABErY}~oal7wgw<)CwK&dvGq_f#)L#8{-OG$=rBX+(jY&MW&cQ`to;B@z}svlf)WzAsg'
        'e}@SU8v-`tRDhOGfzjb-M`df1;Ap49DP1+AUwE5vHfnN-n`t31melkwv{c_->M7RYu9wDL&kHwuD4zM=1;k)7_xXgMa>7}5QGGE!Q7bW8(Z;pkpt}0&dZgm!'
        'b;5VNJqDB3Vo!%ItRYKFzTp%bZi)k0K$2b)%6m>w%i|Nks*1eCLVCwc_R%Uy2rC&UUGF)lqvde&Kl!<Q`_^(E`@o&^K+p^HMPjCu%Bw}}3Tmra?4y2UwjKvz'
        '$>RHO1U-)zpa05D9W}Xc_j%phu|?nyC4{W!Qcw7ufP`fQ)V^t2Vl^im4B+W_taSa-WgRL9132f3OmNO+sXNydcT+Zb(ouae66i9eRAL2%p^!1voMCzN#YRZy'
        '2)I2Ezq90tcEtnv`^VCJzTA#=_xxK^h0~INXV&j9w@o6mLm>!`VMM@mpT4oiuUuyRU3pn2WjUY6|LQcke==X|zra!extijCorW@=g1Ra)Q8an-Qb%2HBinQR'
        'yZyffX{gB(A1}-k_BM%Z4(&G*fXUfSkP7s5HwC;|I@S&x;|1N@jz>-le9g=g{@-;WQ2ZY-2Z5<L20Pu`H;%yhUsoV0Iqt?3?Np{F?8Eq`C1}6}$B2F`1wYQK'
        'f^<1FVckZLf_kp9D&-qzY0Tytw9&v?<oIDNU%U`Ft}&n6?x2CWm@Ja{pon>wU5yfuhKU|oi6X1}$jVp~T;s^#K?G(X@F5vwK%m5r_+R{7)b6(xfHdFF3s*+k'
        '-x=*~LRK7FV5PqsSsg>JpAo1<2AL3e0)aya4AX*AoS=<ni$E7<-W3{f5=x0<K~}1N#php^aztW~x4sW840xZ46Gp2IM<5S~K~4l2+<!~=cEm1<)8_HiCx@kB'
        'E~w>)xxgX1+lcc#5`te}kPsLnAuvEfa1sf@uP;aljFAu+AR#!3gy7dXM#}osc<N9k0S2#XLr}IL+Ivh&`AhAbeBLIL0um=?bK8~7Tp+7YVSh>1Nuqh_cjA9Q'
        'S9EWWl-iBQ{~Br!UcmB^=%-wPNeTNx3>HALMckpw()dN3b(Av}D}QpHzUUe>b=5rf(e;0bt(XSA+Ecj=+H5QdZfG#0ih^301%C9-<8`?+q;ZSS!QT@6v)Ik`'
        '0!&`1cbg;%Pm6yOMpMF|ED%u=XyDS09j!t%Z~z)40}bZiVS*}RM@%S{I&03_$^_+x_Z~w$K2N_egv2NfHR%)Jz5PG-*>H+qxy^KsI+>3=>ZE}RB%!e{DWEos'
        'G=R)!KAVt9MM#~37>GKZ6Qs_8)M<!;_JWV<nVXOTIEvp{(Y;8&zz@TaCmL_qAdEc^c%LRW>A&0Lf1|HG6F3)w1ckt+Ve`Ttr-Mr$lFoQ2JrKC>c>;XlL(DB3'
        '8oU8C_!QLO??TlPh)qoTyQY0i$fW(}IWLPB@lFoW_lBc59IZ}sIGm-au=EqK^g&qqO;~zi6;M*k{{P++XbbEQM$gb@91&wz{$?yF(ryZLp{!r(z6=7Phr&pq'
        '2-RfO=tiocXZ-IVlmV8rxi2TSXyub(L2eP4u__+23YCJ@UO2_wmyuPN#+Ja>7au_Yl61oQjjV7?z!N70DB;C40-M8zjI4%3)nA@ur<()1z9G{UF<nm!NG*lv'
        'Uo9(!;ypp2CmCcw;9&&jBCt$zKKCWi^<vJy(iJhiT2=;GA^Piy0Mn(~$e=6&zmQi!2AL4304!r*q`c3HSoTlPMx3vfRc#^|S)n1|wo@=FodPJHbO0!B#k&uI'
        '5eVFe!0aek4^ocq2kJSSUWZtRreOdFu0sHv7_xngY_E`Qqfvl^2uwrZ9dgtd1Re(AaD`e*1n8+(y$^Lx2ZI*QE1A#24}D(tLrwGMrS`hFhfD2R;(t}!zmFIA'
        'db=e?Kq-GFo>R%&q)$M?8(xo+8QGz*zbdOb9_D$qW-R8U5EW)21$5eAVV#@Wmijjv%@p5NRUka>JiVktUU+Y!_$A?Q;%DyjKl-A4Jpd-_ZfM5WXLNeh?Y9o5'
        '{p;(VJg~cSZ<`B{9S3AThc%&ep4JD_5D`}qadY7G3&MC?B@L&)W=RMdHh7{Bf-CSr5P4LcAnEA^)QQbxxA+VbjTjoHUjSjBgJUVsKLL&9llHQ<6J9%E$vqf#'
        'WkcYOG81Lf(jGL_x4(e4Z31oIjK1h+E;UFHq=)aB4(P|qEk{8vWa4N(?}lc{gPJ9DIZxE`S!r^!a5F~qv-LN`?=YFe#IYj>sf$7C{O&^P*XRLBl`|g``i+r1'
        '%A5lOhXD{S1u_13&RIuVO|fzcJ+bl~6M9K3ObhKuYSduuK4{#ifpMei-^uzGF+LmdR38xvN9L&<;^_^<(=Ui`d8o%48w0<xQIBpLhx`e!>#7kL2v0*X>Ib8>'
        'z}KQuFsneJhROZe83icH`*$#kZ0T*{;|UwshQTNk|54mt#CS`@csDY+Q5nB_Q3aO9{|*9IED_`9=b@MyC}tiV0lt42FNYZ4ix_Vi23BtRGzjEHpbG*U$sjEP'
        '1%YOQs6ivfPXps~{$ac&Vm!IwSIZ&B_aeqydXhoJcsa!QUc`7y#Q6CV_-6lpTDY<iX8r%w<t<T{|C{^dF5ml^9GMIvnv=VH?-03C=<@T|fUA!|HmpH5l*nK0'
        'FxwB4xlSJVi%^fRKs|n#+~b{5k1s+!z9NDQq8@+qZ>oA#6Oi~Q{nxBtO>XhMsKr~N7Vm~yd^Nen_o5bWiCVlHYVp<N7Ox7k{&zICjH6lK17>}phB16O{@Klk'
        'lOm>D+MODmZW`MLiA!vUcJ@D6u;H!{9>pKM*$_(7915jwsNTg#?Z?PW_lA45KL6{ljlK*+j$%vNyHA*IW+>_pMXWwZ^Zuq!U^7gvz}$EBV5FhzmBd`N90|oV'
        ')a?p!Q37<X1CW3kcp};jQ8B#ceLFuUm*Q-=x9t0=fa*%7K7kw??;d%4&#GjGX^JK09(RXih+M2UBj#JzO$uS9W^iwLyDMZi$`bP-UaXnol~xf=aip*Q2WFY%'
        '`>A6m_HD9lZtEp6QYlJePX*)YM$5)T<~Oy~?>(u&s2)}gt+SyHnbrNYde622yYHq(s4XFsDb$nk*F~wcgsa4h<Ct&f3n;#^7Sn%YErb6m=)YCYHZz8qSA>{7'
        's0iUIy-88@eTY)sTcrZi{;FV@Qla%_FyrWvnr6w6vRRxRzi`c$8w>u?ec`k0;4kLJ@oMH3pY-nERl7=JTq-bJ54O4Ld2d046O*u%<8Bnf$unG-S5IMY+9Y8)'
        'd1hgKmTwPSt$3pU!ObK2{x;pn&erx_CaxW}>g`J+5or>2BSaieSD&A5fYnCjN_tIa--wMz+QIhCXu|cHm6=}b{28p8Jw8pQ?yxV*>kY9EOVwgE>}>JZ$&rqs'
        'pwB!>!Gw*<ovo)f$MI?=1n1oA37Z{i6+505{!JUa&U11TH?{-w)k163oNslN%@wcD5~T>6x1EQQSJ}q4FNMXf7OU9={OO%kCejpI5^iqGY%E!a{n*%X66s=e'
        '?MsQvNiE)+*0)oa-iOyKUa(rOCD`LP{O#hVRDRzg(FOMH{^L2ql)_`U8GOZnFn%(m(<kmKL9*_*Q^zWi&~ZY#s?(=!(${(;eW@w1E=TcqH)GJn{R-AM>LyeP'
        'jeScWH#_iC&MW1slYVXuDsx5HpHB#p!F#s{yr&0?hz0~thjy9X${*X0SwyfEhnrVDoxc6<POwyq3s(I`(0i>)z>jx#SPISK3F)PV34$F(36}U-f>1!yKvuC{'
        'otxjlFoD=KOI*zv8ceDPt|4vRYfW2!RZCRE5;n$nHpe$zY6zYy^GVk3HO<>eRI^{LLnbz>N~QgA-Pace*%W(scJ4+Dk`AoBo@c(l9-JdswBk&aywDfXgYCOF'
        'HjEFJR$p`OneN*(TG4bL@1w>$4{grR%v>tN=hUn=+Fjl%XT%$fkMv3&YTj0qmzKQgr#QEC`FBujt5bqyu$!OaEKzqkr%tV+j{i@ov|r87pM@2Jvm-Zy<Yt#*'
        'E!EtD6lXn3yC)^3uLm{N2E4OSnepqexcKMO6`R!^#=w<AwaFbSYP^5{V9*;PrLD@G^oMj>ZcSSi;<hRw){ur|BsGbxRZb<1|Ms%pklOIJN{{_xonH7A&-Yfc'
        'Sb$q=dAnPUxbih1Xw!PA-LY?1cR<KtT5kV4C&p?^(ukrzs#QI7qIT-)ZxB~*zn#oju|80TZGK_%jHR|NU^-|{jre|`Y@X^lzwIz1w~fT+ahvdoYPDA_TtU{1'
        'Q|s1t#I4}PrJ96o-Y}0Jm`&CCrLVeJ9^Uo&anDOfg%s;cX?;7cNw*SxQuT^=f70Gr)t={7vJn{w;!Tfe*xZkuFD4d0CKwO>R95AD*Slib>^#CvTz9OCtW3z*'
        'Gm;Z(Q+M5qq%y7&V&`i!MY@$avN=M``!T$<`N>B-YNd^I@m7|P&2Zz_cSFzctJ{8tg3{$|9RXbPtKaMe71e!c&5M_}>0CWB`4XlgyV4cwu#rDMdOz5!zuYr*'
        '9FN`Y^Va4<F;kS(hC6B7CKo$Ww$`S<Te1EXqi+SN##B~n**-?Kh>FlzH~Tg{tB*pHxnx*qq0sl@f;H_hq0jCkMf@hCUG2pgB58AnzK>$hyUmlMn{+ZG+xL77'
        'Mm+ns4|4BLR?<{GNJ#j6->~#Nv!##j6QcHq)-HwB*B>shCu_(|tZs(X5x%mo9+kXSs=q4Vv|g9yLXf`nHa<hPo5yx|Yh`1%a372FCyGzT>NRsV`)CgtQg~Wl'
        'Z-4y*^HtF{b(7_ESJGt2<W76-8~zMs`p-dSo<A@@&x~H1T*9n>p!if)A0Xx>kns`SZR_u^nQDDlU&GW#@mJ%9=+Sw}qx@!*A%0`lVWH;fRKJJrooAo%te*=_'
        'G*73PHw-gjpQc{$xH#64+P$^PSntXBa%OvVKWS!D-)|<VWAJTplA4>*)+J|3y!FA?#EZs7pB3hgZHz~}Pp_#O>R7u$xOsR$F+f$`DZN6vx@w5@^TP2oV&c@$'
        '>cRJuZL#w`TaLuZ1|QqfwARdy03M5@Yb%4j0k5{>?N$|6KmJ;>j`+hAd}%x2((%>Jq&gd%Ta)Td2gmKvK4}S}lU?!3w)30Si8;&QbB~87mC^!IR+9%^(>lFv'
        'rYe>KYq9H79h*hh=QoLJXVasX2#Y&)LZzD@ETxx+_ingW6tC*F?_AsL72x5|?8si9e1y03-3Z98W)@znQYLM_c&W0{KI=!?ML8-kg=MkDc9at2wd?G|TEjf|'
        'MMdvisu;zs`SjNf_~Pv*1B{LjGPQlQBox)*d+J7<w>F8x6@dzVq~Pd|ot^E^dckh%UcdWtSCfZVzXb2B%=x(mDQvH{QWFxwJ+x2FIaLI%<9AY@@DR0iE^h?S'
        '^z5u3Z{Hj~G0ywsPpl<=4oiA}4Nv9s{`lO}iY;?uv%lKYkvaTD>B5h1Th@6Ads)Y8a+F%OCnW;f_(wN`w*u8TR;x*vD~1!>eQFuC7n2CYwbY7jO&h*HERKY}'
        'J&GMw7lpT8JF&Rir4orB`WSEvJ{<v@JN1EkkBZdUga=smOHm%~zF9;Fy)}~Vw{NhyNP2R6p!mei+j8?Wb+OKpAX`L<`EBcpx|G%Jp^djIKkIFxb(}XJCoQSI'
        'bnfhJ2Ztaln-&W!ST3yoG@a43R9Vcj^1oZmzvh?jUekHeaI21D78Gr9bA*DTL~w0&kEeh-UE#r<7_EUx*SH<6=W6Z2wC>7;hCj7bmdv&<7qM+w*xF{iioz|7'
        '&jb9<%6^hD$?swoDGUDryWuN+bEGwe_;TuY$N^gSi<jmi3%35CpR)eK=Y&kn3^z~iY({<<z81XW{}d~=xTmzHnLwym35JN6t+!cSq{Ya4TPuy)!JB_S6l`tv'
        '6>RAhZ+%lB)r>x#ob|Dj3XP;#s4MvLd*&L^O6x6F3$GRy!G6eQLImIYv=&ROujGh6@kk?S3ajR_GhE}>=b@#*`EK*vf{HFteqi<LpKbhRmW%k^h1+#)$!|A*'
        '1;0%iw;@z~uQSXXzx})0u#1ob$5fXv^F_vHFEQYqYs6GdU&rdW{m4|i*zfN@iB6L$n<+C6=E;X?pX^`^-;(&odvA6{_7REJ>aq7~{7&J6E$W|c4*7&zD&Gq6'
        'qBSS(eYnbSbuLH<1mF#cv5qR&n~K%y$0RN0&nCq{$L-@Kci9hJ!~|h~uHO6^ySU9*vC3)AO_QwhE>^C2_1cG8+OwILskgktSMU9{_A|6T6nTqnVTNLCmtRxL'
        'wrXhTp(G0YHvN*~xL-#EXv!(xoyzYsD+|S&HS_);L(7Ep&4TE<l%1-VR+d)G=i5o!RkaaQt&7B@z?iowJHazr%U_rAImLq^Vzh^HY?cpi+*n&0+Qe(y7+_=W'
        '#Mr8A`%t`mait_>=dD`Ug~Nq8q-wry^1p7U%1xMOrt!t97tTDNCRJh=<*^$bq`uYL*lmT65*7wuH2yM>RWDC<44qP7b7^W3h#~E(ma1RvV<fI7<OPz{#>I#6'
        'Espct^rY|er}$1aMl(lcukePZ&e2nxdZYcELS*n*Hzv__pOgB>H-B}$<qta}vTW$N-~8*e0rkC;jnR(!J<(iI@1jFi%2Mde)uvC?Z+tU2RhVvXDmSxTdJY4Z'
        '^XOuNF6NgDbxHoxSH?FtY~OEwzZIl3pU^;^ro83$QjtyamLgk`OzI(2?VTwFqqyLk2^_AhatBWe|LV=5HEGOOolD)G+5WRG@CQq{@L3}KR~rXqSm%-bvUF|7'
        'G~q_ny_?u}{#ewOcM9E~XKGO3ueNAg{aPiq`-Di2pFt0n1Mv}#%}<EYS1(tb^iQAXK1!#OLPwJ+?aa4Z)3AWDqDD7-_DwA7Mx&<Y6pJ2xrrPcU4?Be#qiv;|'
        'z4i~pxbL^<xwT&%`<$cU4A$i!Wp9hee%m0`-h;M5CkiM7a;{TurE)RY1zCvC7r)<>7+5vNFQyiB%rvW~bFuHo@}3R-kUo8?{P<wBqkTL_gQBqDLCW7*ifs3V'
        'hND$KrZ3*Me$pFUELNAk?`Ge=2qo&z8s}zsKWl`W-ud>Oo}!|0zosYaW44o%k$1yC*hD01|0td~RkF80iOuCbuK~4EX*P$I;@noulS#$N;n38J61m0hks*ra'
        't<j?#wl6p+)}1Z;Lbh%fGJG~Lq^nHjV%x7KDRL^<;&jxO>|de}i2J{Y{<aFo-5MM#Ag*jT%?Gfh$`mhUF`7J_sNa=;X74$v^ZFb8?ssmmuS;p@?<a`mM*pax'
        'lY6iQhoz!IJNyITG24Eu<&mhsq)fN{1nu194?gt2vOVkc&dZn1vwzVqtf9WmF(aihyxcX){$=x#_00MJLEb-jlVEy;C}lW&x{lFAJ`t<D@5dW$>JLH**U;rI'
        'T%?Td_5}r{C#2?vIi6&5)mC7eYr3_6Aj<36u4i+n=%0<BTG4HErx35*nK6}vH<1i)!j&tgh9rmYT?%qb_Z#5o)B2fpNhfN{Vc$Mj<XLH&08=N^a{0l0OmI@>'
        'r<sP4;s+0i6`{mQtix=<@X^c9&lWQVn6~BH@?Oq8Tf95Kv@zdS@N)dwVx|Do?<%xCn=H8@Gs9(?Ii&e3nTMy+xOl1d=5$Lm)nS*~^KG>*r<^TjBReTw&Ny4l'
        '9$<RK6jOK4Wcs#Uv3L<fy-%ii?S)xW0phX1;Lk#%nDm^Su=;dC7D}wYDqUbwQTNPyYg2Ph*AK762NKG~2jX2#%lTUJF@Z_B-386ore)$7!nOS6>e7pHZ(A|J'
        'TNv6-wlro+HDy8SU|)!^H@mx_#rkV${tU&PHUHJok1BsYsVr^0Py7DL)SvHL!40!rHRIi;{vzKBc+GZsj{Y|Fm-tq|P!Ou<{#3m7>8$Asd4UPr?Rtj#SIS40'
        's~!ll;KG&zJNYXeO-C*~-j*;^K6vb6z`^<Ix852OwXbJ4=>rNvW!%q5)K<-!N)|k;J%b(>#cT1fNOVgfQQJ6cDo0d|ZP=mU<PMvg&XDOBWZBsBEscejs_hb='
        'cSdA$A(K+4mT_-{z*Od8=SJq`&c9w?q4jtCG_Vsz@RPgdYVI$Hdv)T73XA?FzQ<{i*@ba>9pk>DA<_0vh5HlkhMKEAW?0L3lJK6A=BjE0<3_$x`ur&>P&G%R'
        '9+0Z<rx;JQMzf!q2BjMWrHkjFm?={+`>KBJDW>;&83<L`C77rkN`-rqzlYXwbi7H4GJ9lj>fV6CDd&?0)P<`pAao-jbi`q}Q7tsA_fI$5^~bw|x@1IhPm_Oz'
        '3G2+TokpQg<E|j4v~iF9{r9?3=(yynIT~=y?w}RtKs0m}*h*9%Lu!#C!}^VWGwnbA2kHq<nZms}FJJ)WVzdk5mCF5~JPDF>&mCmv=c)2+FK~7P=Sff;6_AbI'
        'tV`)3D^rj>0?s-U<E~P{#|(BVN4T2&xutTemF<<-=H5g8m=y)K*`^y%d+|JIGcUS9BF!+vQBwEV^iFN-af%%&aIZVU+2n6=Bx*(W^7%`C4n9yizX7%71K78N'
        '@1h+=P{B{Zd(s;UNLZmaCnSLPAb7hWZ%NLkjW_13GlT9LD?g^Y_45xJCb=Cbo$uBc7lpeE`~0fC9x{CFd68^#I!$W$x#n-L=>uGeIrrpC?<*(35>!Aqx6NVq'
        '?P2$=>dxH#;l6l)GqDjlFrxs9m#Yyt{V$-Kt;*%<Xij8lc7J^FTnN5RlcG?!44O^X5w3dw%D{)>AHI+2=L<*b$>)XgLtchkm0k$!{&$c=0$COc>#jnWVNH04'
        'db>(TB)OWZTjfi=_@xL<-5!;J9C|I^Dcg1AFE@&%m>*}}>tWZXaJe~JZrpv}!QR-$7i7@$R+~aIi+e~%V~<8ZO9HKjnu-v09ivjI1HaU46V9Wugu}V{d$&O$'
        'Pvku^NJL;g0@)1_sEoj+A2^RD6y^K0@IvFb#%SbZSiR3jltwHa(j*0<+{-BUHw4}#gTV;gLf|?AcV%2Y9=}4xuio<8i*>CPqDXhp-XYqZM`<+phHaVlhS?P>'
        'TxO1`9dp+>^e3iKEVEyNdGB2Wav|^v0$*efNyKkaFlX2YoSX`?3s9!pnp+oMusSd><=|X-ZclR4_hUvb?2(MxrDyo1INu-es5D35Ei$NsKpq4-{*~P15gbA_'
        'r2tw*@>QM+8$)8nbXw^|wANBry#83HZ@K+LUnk{((lc*m1?T!jt$7o?UD&1LbipL4IZGh9NpBn(zF2geJh14m%+6%;m_8&3j*o4SoZhZL*+PfX5Q<A}?ivJ#'
        'i+l#B3UI(*hJ(-KB!M)RC)r9y-oQzo0}hS|9o*j=P$q6$Yk44Q#SQpZ1N<Wb|7!W9rkshtpjGG3ohr{AKUI>wh)9bA&nzXliGUk>3m_mH5Re(zuX<!p(?$uf'
        'zY*AP2<-2%DpO>eeLo9B2=4DGDP)BQ=+p5N$cI#5@{KCR%#t~0KVKUCf;_nUqr+bU6uMHGAzdK>oRfac(Pj3WqYH;B_5jtfNr0OIMYfW<Y9OFZV}AX}&!-q{'
        '5(u9Sus`S$(Dzzp#(_nP78qH6Bl^3*T<`#i6+hxGsEA4<JY0s6MWqMam(ShDqlv{5a=QZYD!zx}nw(h<hSv52@lg>6p$MJlkT(DpUWW>pEQQK*E^+n;D07Sw'
        'OV6{;v|P|A6uP&oG<f&kFQV2!r~`|)rVq$PCjr6Eq@ZUHU_Y)2bm0bj&VPYT0QzzyH?8{~IGKB7PrbkD;}{)g%OfExUhCl7^FH~Dr~wfFp@LQQ8T~OY6cFU&'
        '-@y~evR|})9yX!|Hi8HnQ42H3?WCK?>h1r7>;DGrkY%*~7(cuVAM-;|D_8P_dn4b6n)|Gy1V15xLDEfRRS#BP^aladPC=jt0zV+|FaqDF42ia{Q}O>O%Lyw%'
        ')E7!)p(NZ*1=GFW$h04sI+0BgnB;@NQ3OVlgQg+S@76<wK1BW29w2N2?H#-_2#B6)DeT)i+P5FDZ`02VUD$J4$>0_Omk~Hd2GtOV`FX%&g2f#pFbx9I1Jut!'
        '0wQw=<<39_g`wQcF_2pWfxvtK?;?;3fmaX+%olB6LISer)k*t)(U*0tWl3YS2628GaXzQ@6iT)S=v{4sKsx|$Cf&1p=v!k8&x2xF{h}jMygv^t1_y^^-TB-@'
        'F-mM1rx4n+xfqC9+dMA3oj{r{CQTHlsdWeQXRQy#_HOpA-?Ld7NiP-}NWV0FGjeU{No?`fJ)26x%t_7Tx*;kXpY^dlfd-w?#Y=mo*B{^mo`}?QVI6YuPO8@r'
        'ulD(`I^l%`iKOH0mGP_-bm^Y22l{T5#Sum#1m{k^JEpsqQd(BmZ1Yx3zL@H{V*O<0%0WEAd1I4pL%DAs{|(uIwpTO{`vk0HeTFHtjr#<Q7I<FQghkQ3me7u)'
        'c^%o+IU<>rS)`YhnL4PW#pe@C^T$<LhbsMQ77tTke4Lx?!r>DUUG>-d-T6EBFfmfzKgv%ptKFEXZY;~s2saII^C-f=ST?z<ex%J!w&b=aH`DA;iVhW@e50cy'
        ';c-{}o;F$DC(o+lXtEszv+f*bXra(IGG`45cNgv4b64w5_8}DLyKTnd4Z8EB>6@e;H4^7A^EaXC>6`2W;YI8Nq3Bok37yOG^hZb{GTZu;WeX1;?;N;ew08O|'
        '_F=tf;PdDBGq$X%?A?T-a7A<UcMm)yCx*uqArZDbl#VnPSnCU(yNKWUdi5gxkpq!u9VLy$LOdhRVkR$(Q=}X>rBs+SqaRIaF{f9!d0lM{A4dvbI)PzrA7oWm'
        'xT%4WzUckm{-P0s{-RMKT~{mw{Y7Jn;YIq<z=%?IcU4GC;wI5g+GB)M6843-??fFXO>g6u-Z$$8uO~mZZd<35#y;GAU-r?t`(BTzPe+{PI-Px%T{JV1De*-j'
        'Ridn!YKF%j`A%*U#bnQJ41|xs)UV5Ggh-t*;1kdMdhSuDou*j%;}`7pRWG27H&A&+7Cfjy83D)5DBFj>vF!Mat9>70!i0OuQ?s^Pv1Z(h>p{QyEn>I$Y(!sp'
        'O&M%;jp;{~t0966EF>Y1z1}Yz>K8;Chw8rq^+%%mKhTm|)pn*y4{NT>NwnK+5f%F=aDt=Na(^CSGdqH7tJVWgMdAfANy$6mnY1BA8&Pc7ho5Kg>(=|XXGjJ$'
        '%&h()9bMBlWy<y4RE0Crxh(hnLjnqWZDt4DHdWvCip*kr4)CkgPkxRI7;jwYbsKey)7tGIwcAA2^NK>X!^?ZkAz$1QrTAWoa3=~UDDPY7EGp&5V;^XQQ}Hf~'
        'o%{VtF13M0K_0cY%k4+?lfAs+cRGsXOexbXB~0MbT4@Lu*c0h-wYJV<n9fNvUdky?2_{Nexx>3Vi%K49iIq4jno=e|&SW1bd%-^N%7lKd-;Dm8zTl(!FSEL0'
        'N9AhrsIwjTR-JCVDHGZvG-Gi%S4>9Uw+IZ}ux8|~pB5#x+K{9#?+>Q_3ok_By(p5oWkpr9#%8qh@{ZNkheO!Dda2;>zwpjG`g^fL4}KDLLmD=sjsSc$=+tAp'
        '^L*FFmR>qXpG-GDmBXBZ!_+aN`MI+O%}WXfzdQo8ng7~2OXO6%up^n|Pu$0^u(DOV|Jp98Ki2x(Omjbu@eX{D#Zll~WjSP99Bl~$_Ogt!ZI0}+!;U8$Bf9uI'
        '6_|NLI*-t)YkG=yo|B8zq~gNaXHx8L1Kxf?y#0cByMlNd1iZbR4!rIAhqo(;w{^hVTp{2sZ#)(5*%b{8dxXfHY)6GXjxiDT=!V-dMzy;GyR%7J&cQ!+Zs4>j'
        'dT+7V<YNEhc8Dx(M%<8&)~0XlgeRW}$kbM5ms-LCTkK9Sb$?I7k!7E@$;U6(zmmrA)dRP~-QqFhf7r0FaUPo=)L@4ygHEO4oo$D*sU~<U6vgeb#U?nOhUnkM'
        'SUptm(GMG+#<hO9A@JR|I>M{4czv&Kf8S4gg}07ZwW8m(ws7lE8T0ly+MX4Or7`d>jis45)(tCr(^W6pEW`VxX@#5V+}I5rs)v>Qw95?@uu1Q3iFVQwZXH6G'
        'Bj|FpbC2W;3TdG}8Q%Vyz*w3$Qm|d^*W`KoEBSS(HXlRum}9Xt*@u!~yRPvvoijSg>=@G>iV=0urPS~8KGeC#wFTWkprBJ(SP~0qS$e{HQIh_V*Zm`p0^J(+'
        'oXNlX4tuRYRQ;C8s~aD6cW)$%YIK{t(&#q5rG6~-(ZzcCQ$MzDeq|cJXpgCE&NyS{vzziSqCjK40Fhon_mJbMWkvD4Xt$26M2f`hMEb;+iI|V)KT>`)ITI=h'
        'VP2WsQcrCDL@V3AL&H0crNZDSGAJn8SUWLy4$yhkSG~?;w`en=mpt(IUreW1=2N@7S%N$&!NVpJ7kPWJ(V^7sQLOw9NBb~FUBO2S^L^{v*R4UU6ZeVN9WN(}'
        '6PXi>AbnQiMrc8hw;UF<4F}p*4cew9#wThlMk{)yFi?GbmX;K`DD<*=@F=EU+lMa#Q#s*g%$i}6-ImR6-Zm?K=ly3Wr_}`1Nek2!sq=NHCk^UZQf@w5ub2X5'
        'AcZ;#>U@PxI7N#!!}q!Nzp1kVxb;EhesYg6?F9wY?$(W<?9xctV?o)Efp04)JN8sKX_Y`4CM{Kvma$tsgzZLYHEHe3*i&~axO!LFct$MDCw0Aiov+jiv5gh&'
        '`lI%&$x=dVVY}5%(z9@ODRz6k(VW=e;Bk~YA)#=w_gzZh)%Xf7nhBABJ?6HzUWqcDZ)K3fy|60P(RwY>?^x}v&G#eTl@!Zo%{+I>(doUBqf<jcXSaV@=ez5l'
        'NA7ZEJEdzf_IRbCi$&%Or<1kpjk2jRM{wE3nc6*G;%^*r2D_3BdIJ8W5~LlhYHCR&xtC$v=lHBUQ>`4GXbm!p<TKO^GnqQyXx69?GP;I(?-^hkxa7#<nDu*='
        'Vllr-vt^d8BiLb{c(HJ$L+W=xIs0p7?AiCcv6fize%m4c0>?0x;*sEHrr_L-uYWWd2fylMzSz~FsW%g+$vFPiEc4Og#?IFT$MMZot&Y{DJ=-VExoE@uoNGGY'
        'y?t%W!@Sg+es*`|GP~U9i;IO_zAFqTc#EyObjH78n_atoS4<t9YF>4AyUjsBmAhQc&dPVWRBLr4%8%-2?X`H4EhCP-f@>~pQg1o*ky2UbE|-2!ZhyBE@8<Rs'
        '!KF=F#l9Gy{V%gj%e#Ez(mfb?i`Vy9^y9xVNV*Va?{c+kd+xE|E>>iejO~lnlo*#28T+A1z?<%*y>Gr<Xv)vn?CS7SK6Y^E(G$nRXQ(be(~N7D6z`pCln{q^'
        'Gj@G|OaJ0$O}#<RyN|t{IV}bXkCeZ<NXRL_UR0H~WZjlF^IOW><H(aY3Q+UsUSr2A)n)}-5z`j6>{OBkqD=0WIB&>W71+gPJDZktc@?EQ>ET|Exv6)1ar#hw'
        'W=z9dniKQ3-U^Kyss;oL7E~(TmvwzVeCK)V=dpS9?nzq@A7Q8Jm}H7GJ*GpuPp2T)F|TW9ct;aa+)Jf8J+CDy9jjvoDU!1bD)~yt#>uKR=$f5Z$y4Hl`(L-y'
        'o-ZqTY)4Mkju;Nj;z>8tXUubc^MRXEiAS{o#JnZ`#j)DpJ+FRWo^95&xEl*U)H+|E3AZ%p*5U8ldWoWzL-0>>k&UZFIsJgOqr9W;Pa@UWrD(n=y;morB+9*T'
        'BgIWbxwch~-`~=QS8tcZ$US+vXi_4#KfAK)%(VogA*PJgYxps<XxgX%u{0d}@}HEdV}BG@UGYXkLK#Un@DS|EM2r&ka?IStx8gGAtUUBWtSh%;eCU~sj74bs'
        'mlGA&xcO?s;|~-ied)^O^r4yhIz%YGTF_K}-6-0r)l4i~p!MuIzBdvwv1T4VA=YCmIvxQbBR{ueEX5+a#NAj&lWT2m$8p;pJKOA7u0zig*L&!27W{ytvlVZ%'
        '_!8peus1&Dtk^XbH(Fe2YS&*f){LnY+Tu(&yF1Hth&Q9+E`BVx>8Qo~HcX(;TER;;s%D3e+;P1}_GNX&Bp%}}8hebXwcgrn(G@R^HA~>K@3?H3vU*anc&2<z'
        'kfJtdi?ieGIZN(GPrTht?Vh|IQ>CbVy2VL6ySvP6h$mz9FZ}hToaZzSu3tY>col@lt5RR2=V==dKb&<*!i}|39(P@7vwRreO1Ox3*;BzdB{x~DAR)8c!UG>-'
        '?Y|RaC>Aj%G0)m5(P`sR&~()Cy$YrOz6}Y%N8B_;m3kq?y4bIB?nfOj9n%SWEOvGI!4t7-vW{va5{_%(t!s;B8jS}pHz)Wo@Tz`47W~$@bAdi-aXd9N!mu({'
        'h`6U*&9098$Wo3TWdk#=ZTaS8e5aBeZ&BJ6C*;UeL(TZ%B<CergB;C!+0!O2UDrqQMxUKgR_nQ2+8nK^Ct-c}F;~jn$GtU-lIMC9@4iXPURS>B9rlKEfC^63'
        '72L#eaStjFZLV`Yf#T)1xC!IZT|Kht3{p?B*SF5?eJ{MEc$dp;2vm{Lt*G;zzom3JV|iBRJK5Klz}aFC=*AnQ8y04E8Cj36Hpsqaki=zMmumNX0m9%mI=qa2'
        '%WNJhFR=>ZvaoR9V_`uQ2f<N+YK#dWx_L-+Wz#;{Jjw17m+6!_`wEj_1bQor^j2rrUj3f6r&9jP*W!<qms{0<dZlVI&ZHV<-gUx3IkIi!B^-i?o@P7nm<#H4'
        '1k}p`saIkDGbbG9Wm)~j<5tVEpJL4%uhcx-YtdiCeV6NmgagEgL7t@yP|H>HWVO!NvnPk0N}xcLalxF^LRP=P?q0T&se6}fQTp_=9K(qikSJK;oEaBL6sUf&'
        '0r-8&fl96+9sMQ&TXD<8E<;2Q)=}8`%;{4MY)9cJ+@JvZ4i7%}^c*NVJ@GI*@ASm<bmAq^rDd;=M-u(~tFLl>R93M%cJFFhn$%P6V+n>ypZDWha`YyoKJHf*'
        'FNgN?9u@^}*Gc>p*}Ust%?*+H)0`YVatg7sf1>kcAC9>yn0_D{#X2)~_~S3(mz|+bF*$aO*@x56dp-owaH27eX=z{t5zagVU#G-FiDdZdf5L&t8ih1V+~r%2'
        '-nSWg-{SDTV_XE&1*7*Tx8&$P`!KOM{ov5MbsejiL*0IX7NRk}g6Uk*`_o%;w4c#UEjm3o#O{yas5F3$L};GGCd%*@8fof0lso&$u{<V&Y@SOt|AovG$>zCa'
        'xPT1LAh??hSCZl4$sBFF-YAL#WmjW$oFCusa%@8qvHvwPKRt)cF9aa-ezJK5Im$daI2oQI!!=}>xbE~IidV+=2vROHq+H@ix%LMlLpr>X)BYGbAtC1I{f#Y='
        'TF>Yf7r);>bRjTMK{SS&47ZTs-v~|&3|0_*rL&v6HBn~cb1OTPbOgovy`{4&=FsoJKz`8}Wg#Kj=>457EgH{GFE4uBKeRsx!RN^E7c#tpV7s7Teo^l@?xSz?'
        'pe}EEo}h_2v__%E?f8VSri5?7U^~|0h#wypUbHVKfX|xD0C7#>^cMG=4}=Vk{iCGH%&w-hDFC5`vi^4K3Z87y=rs=gs($&wuJQ6T2FWMcD<&=tIYa*9mA34C'
        'OUJGLvMjvLX<^|3OkR*GFCQ^>oN=<4I}E+a40=;Qrb>pu-N)H^ZD)7GX?W#`vj7$v7XS-yAQsMDuRb(szJ0j7WNd^%@<`<>FnJD1$qJGZe<US!h>9IZ4C*9g'
        'x{MM*iqOH=K?gq<4nD71k9JoxZ&_!zw>FGM#W2aVA^q?M7V;t%wvjJpz+>3}F`APOXShaXBp`wVihyW{g9uK|I8YLAP?8!>P?8n$2-JlXDHek5fq_s~+XU3)'
        'eSVX=?q63a1d$-^;j{!f2n9LVKDSqe`IVV8Xqq#OKt*zllCEZ`dJu+lJ)a;%IjYAZ=l9<1!!VI~U4<$hAT_xJH2Di{#X1O*!iP`)GLa?UW{{ly8jK>ip;>el'
        'h0*;feXb|%5%*NT*rkw`mmnttsEQg?1&Le*&{L5160koZtPn`rqG1N?9~UkFs(Rcv1#MCIAPzj{zsmVhSryD31%+rY<%kwEi=?CX8z}z97WX@EG}P(S{$%ie'
        '6@~ne8u5$XL!m#CgT6ZbpKuG=8qSsr)TUd|iC!|)Rs^->eIT1Z`#*^CH@rx;hLafpJJp5Wm;XO+9Hb8LdoED-N01dTr<+9P-DKF845yRfDFlO{034MD@FftG'
        '&qz=%AwkjmTTqaBF4_DSGEXF%=aS(9GCV^LPKGPVa51pr*o`L4!$UkUZXn{4#}^P0F!@3@c}?DnIpleZ43CoGDl$Be;8$dL0hMJcLKAxp#uqcBP1nxw#F?>u'
        '2clj&wFU&`VpCORPSlP_NC>;iHiqEmWLSm_$CKe72o_!6QaC*i+T@ZH3oTy?Mxg;1EG)Fskj;ZhWb<Pkx!xhWJ|nwMBlzkDf-}i*J{g`_8W;Av(G*f@d`u_n'
        '_Sp}k$8V~MU2`bkX~dEUqzaM{216oIVJdzG-#@vZ3iE#fbqr~V'
    ),
    'solutions/I010/04_medium_01.json': (
        'c-qxnOOGSTalQ-Ce^~Un#Lb9&`>cx(h6P`I*clK-R`m=ec9Y9TYi1XFuzj)M2Mp*c2)1?b#jxSCVEfNVTKx=1@l_9g(K)houp7dv`}=}f@kK^vMg@zUufO}9'
        '&pvzDAL_$#|L{kjJ^bnRuzIT357i0ZEPmK75384U{!*`xtr%E0^WNC(Gm#0Fd^lU~H*2wy*LFsk{md8^(okkH>1^{-?^g9<-F6rHx<dpz?2gMH&3BvQVF(Lh'
        '<gYKTe|`3usruh(_(vN2ZU?{T;S1>c``hy`-(1LtX1956f5*#*!SAfO<%fjgu2Wo(pXB=TxIb*3+TFa~?^o}hpW5fcy@ap(kshd<-;>~n!37=|!?uG@vonGn'
        'w)Pkf7>*cD_>vjJWP1Dxe=~{E^YLl^(!O6UCF$nJecQ-OP60hzJS^J%VZPWLpPN@w`)ReEzpJ-mVP@u<$?H{9A6A>^K`L)$B2HHjpW53jZJxI4_R!8BH@o?A'
        ')3nX}N&dT@m>t>=^Y+W*N(OG9m+gGJ+q|5{daT#`n^pT^E6eeO_tQLFRphwO$cOdnxvh5{Y&`b~`S9hjZg%4RQmBFXyY{)=)tzU3BFnn&#x>L2d*3d9^nbvQ'
        'X7g09p64fbI-XN>edM3_hn>)e`QhWXmEa$zD@1qsJn(qLPgOGU@vvEo9GTSaW$pLO^<@v@S^G}buWImAf0)0lHtTDmNq)NMqV*=F;DQrly6zhfkM(LT$#n|F'
        'S?eHxC-%5I3H{>j6+AxgkK65Lch0CDe`*i!Hy!k_YrFiF%~1xvg>yfzpPTtPLi>loYTC62fy8!k+{^#(#qijy4y7g1$rRUC&G9tpVV0QW(BNP>ha7mQa<}>M'
        'yxr|KyRnkn1p#;7;vd(mckfTrf7{iEd*fx380B2If5=kZk57W}Suj2g#^*tIBJ_W~9gf>&_`8quKY!ol3)3tl*><8$vhjFpZ@XFb`?_jJ?!>Wk^eN6oan8tD'
        'Zjxc|Z4Q4p=hDa>H~Pzdf^U?AEC>@)c99)t=0BWoG@fKXj@;<4^eJIXJR_4SMCT=#KDo(>^|s#>ns(dDe`MRbRbSw6x~AQrL_6iam`1sjcP#rvl=@39Ckx0A'
        'mTA*2S9{q}hGp0X^M$EQMQ;bETn{sbEruP2J%$5@BZd=(Glt11IMhj4Ct;n0brRM|SSMkfgmn_uNs3NVbaJJ@7Q+t19>W2{5yJ_?S@GK_I22?n1!fF840{X*'
        '3`Yzn3}?k}qu@}Gs}z_qY%%OH955U)oG_dfzm0-JLB3L8#<0b(!*IZG#BjoJR{S;!4h4luff>UV!w$n9!x6&?!&&j$C^!@pD+Oi@TMRo4dkhB*Ck$uBZ=>K)'
        'P^uJ|F>EpHFzhiLFdQ+Q6~B#wLqWMxV8*b;u*0y&aKLcHa8mp>3XbaprA{KHP$H#LBBfL!rB))PSR$obBBfj+rCuUj7!j@u3D<>$>q5eHA>q1^a9v2aE+kwR'
        '60QqLsSD{=7t#bLtdp=#!a51-B&?ILPQp3~>m)@dDbviA0$U6_40{X*3`Yzn3}?k}qu@}GtrVCs>@e&x955U)oG_dfzm0-JL9S9@#<0b($8f-K#BjoJR{S;!'
        '4h8v2ff>UV!w$m%!x6&?!&&j$C^!@pDg|Z?TMRo4dkjYmCk$uBZ=>K)P^=V~F>EpHFzhiLFq|-)6~B#wLqVxhV8*b;u*0y&aKLcHa8~>_3JwM3N`V=}7Q+t1'
        '9>W2{5yMIG+bB2`L`t1RN})tbr9?`pL`tnhO0h&rwM0s}L`uB`>q5f)Lc;w*!u>+R{X)Y1Lc;w*!u>+R{X)Y1LK^f7=^lqV3F{=Rldw+0Itl9}tdp=#!a7l1'
        'NJ_tuaKDgnzmRahkZ`|{aKDgnzmRahkZ`|{lzt&8{X)Y1Lc;w*!u>+R{X)Y1Lc;w*!u>+(`-ODxw^8&!L9S9@#<0b($8f-K#BjoJR{S;!4h8v2ff>UV!w$m%'
        '!x6&?!&&j$C^!@pDg|Z?TMRo4dkjYmCk$uBZ=>K)P^=V~F>EpHFzhiLFq|-)6~B#wLqVxhV8*aTn?k}m6V{oq&V;8qVVz0QnG~J5Qeeig#jwM$$8f-K#Bfsl'
        'HVRH?DoCl5NGX&^sgy`5l}M?TNGX;`sg|yFA@Dyd_Gn@W*M)@ZLc(<+;kuA;T}ZetBwQB~t_um*g}7fxgMQ%@C#;jOPQp3~>m;m`uuj4{3F{<9Cn-9)QecZ='
        'hhdN5fZ>SYgyF3CZ4?{|vXufeh8>1Ih69Eph7*Rf;<r(7D9BX`%ow&9_81Nrju=iD&Whhg!J!~uDKKN$V%T9gU^rqpVK^&(8wH1gLZ!frVT)mhVUOX6;e_F='
        '_-zy%3W}8iGlngO9fm!I1BMfZv*Nc=a40BM3d|U`7<L%;7!DYY7|x2{M!}(=Tq!VP*kagW*kd?gIAS;{ej5eHb%IhSky0p;QYn#ADv?qvky0#?QZ12EE|F3%'
        '!Mc!fzmRdika53|aleppzmWTWA>F|dTPF->MUGK$sFScx!a51-B&-wEg^c@!-1iIV4$jyb>m)@dR|;$~>@e&x955U)oG_dfzYPitD>`kZz>HysVUOW};fOr6'
        'Sf|B0tumih(djA$W(-^8qQg2J*6HwkI;_)Soleo|6rGp4knUi{))vDK!vVt)!wJJ#@!Kdk)EO!TW+XpgodN3%c$x#&8L-ZPbp}OeP;|yhff>UV!w$n9!vVty'
        '!&&j$C^$^egmosYGhv;Vy6}E%kF5iSBZf1EvCgE-XRZ{OF>EpHFzhiLFdQ+Q6u*sv<2pg9lSnC)NU4-aDV45uA>HFav5yL#6g+FXfH1;!A>q1^a9v2aE+kwR'
        '!hRv+ej($2A>)1_EB!)N`h|@9g^c@!jQfR*`-P1Ag^c@!jQfR*`-QCZ3t8zGGVT{L?iVud7c%Y_GVT{L?iVud7c%Y_veGYPrC-RnU&y#$$hcp~xL?S)U&y#$'
        '$hcp~xL?RhzmS!FA>)1_<9;FIej($2A>)1_<9;FIej($2AuIhtR{DjE`-P1Ag^c@!jQfR*`-P1Ag^c@!jQfSG^b1+(7c%Y_GVT{L?iVud7c%Y_GVT{L?iVud'
        '7qZeXWTjuoxL?S)U&y#$$hcp~xL?S)U&y#$$hcp~O23emej($2A>)1_<9;FIej($2A>)1_<9;FIejzLULRR{PjQfR*`-P1Ag^c@!jQfR*`-P1Ag^c@!tn>?6'
        '=@+unFJz@($V$JEm3|>B{X$myg{<@oS?L$D(l2DCU-;GO4Q2!~0;es96X=koM_@o;L|{S}$_TvcC4F`3jouGRNYZ`rcLE&(Jpuy)BLWiwGXn3@^((&45=}rx'
        'phYit$kHP)ATS~@p$lc`JdgxtiP0=Enk7cF#Aucn%@U(oVl+#PW{J@(?N1M}BJiY>6Zu&tO2)_NgQt<nNi|2xvyi;EA+aasII=kf!IDoiipfO|F6H3;$i|&7'
        '72M2bA3~0tQXUWEZ{DPo$Pk5;c|1z!z40!ZoSDRaWD?J#<S<LlB+ACIbAEiKQ!uR|H*?Nf%h^ZIVPtX&t+mO_C_53Hk`bG6^vwBEY-e6BBo>xzux@O0im`Q;'
        'XY2!+Y{>f%?ZAl8<j{3;Y?jfT5g)Vd!aB0yfeq(K&SqnIY-4+yY@O?TkQo{~;087_dD(jFIgQ8hgKK%8Bol0uj2YR4flbaq;-5IWkx9In1S8Rqd<!;>y-5Ra'
        '*c&UEB1YpY<(o}nXH2rjTXsB-pt%{vl*MZ%nQJ#5=rTdZNM`z+oQpO(8YIK^x_ZttEjjF6$THbulk+fa)2vIlC<988)7Xa3HgYLule~nmTQ7cWWN(>gvaCm9'
        'l05bkBX=Gt_?gUk$TD4#QXJd(-XoIG7?&j!6OY2pBg(n^f)eIn;$)zBHcB*eS^V*0CX1cNM(MT*baQHR_x)LRVv}!cfd*^AO#*3dtJ6lbI=5edf}w*i3+dIl'
        'ysRrrCd|4y;@EwuP4Z(K9@xmn7}=8K&)CM^Y`WdX%S<}CXdD~4fsyP~shfh}Cm#9UsM|$?Bs)u*jg7*<$jR==vODHDF^YrB5oOL<Cf$u~(qJH2H!(Y7{WM6q'
        '4}heqWUBn`cp6F5TZz-IyP}C^5`z1wVssweN{REnEW1x~OtJui8`*Hb6lM1j3342`JTmFeBWBqUW&4*w{K&-h*(xt5FLNjR{P;?~&qL>ArG~)f`dx-so6vhB'
        'oDH(ixIqB8Up?8%A#0o*v9ePK8eghEkbE$b^)khQ2D>8nizoRRyI{l>8Pepj&EQCqGgelz3^F{CxIdBP5;NnS$wBtd?#rhJMuev4x^mdrnQQ<uuB0H3N58I|'
        'iw((1?M3q__}7(lwz0AVgT&3}FtTw&8@ZBAF?k-3<A>J@GDqEaBXJzrgn^Cgb}rxfl}0vkXd`PYMk$5D_*!XTBkNtZRhg!-^n5XKvm|+toK0fMV_BCab2gG)'
        'S@y{8XMC;83{eszOES|r${sYh*!W0tvMbAVn5QO#<rMqn<i|$+dg?a*%X%6dCETA$T@K4OCn4;zc(C{IcC@6rBkQ`P#x{c`m2XRm#x{c`CD$=`OKLk_Q=wl|'
        'W1GQ&BooH6L)lD&3W56*iMuFD@g@n~C6b-Su|JVms$^qLSD;Sf2)4QYL?U<osxq0(D5b+#&TU~Cnz0lOIc2FaJdJI5Xd_;Tn=;ne#*W6Z65*VD7~8m!jZ_es'
        '<dAe@BR?`q-52u7elsx&1EbiTBqkW|$2M^|kQ}qJvaFemlSUVF6eVwL8rxjXqnx`#OY%a>!8oYEcz7J0jL1@VL=sO!J)Neu-Ywy?NjHKu!fJ%m2(J;RSbCbp'
        ';PT}s<vXjWy*z0|R@EAnQ363)AV>=YX@MXu5chY)HzI1pNqgect(+8Mp}Q3@`OYkBuh$}>=L%OUVKu^Ogx83m5m6(OMr2jTNqgX~(v~}EDVGh);pFcP6~(qv'
        '3DyXw5ndyLMx47pEcg22HCZpWUc-9lW|y=9vMS4{jH1|8D#03Y?pqoww;5fpLvE|(emCbkJFg88G$Lw5(ul0eGAg4ezPw}BeP^W{c9$Ot(cjszHh|R#rx8IT'
        'qDCZ*$f_)(GD;{yr4lFY&dA+`<gT3OuIpkLe`ja40h~s7jffhNG$O0AjLImAW2F+T5mqCdMtF?~8j&<2t2&IzoFvMvmE6)uJ<UPN+t^p87rUfIB59FGS|l#-'
        '&pGaH6{IYZ5|?7O`OeI1uMZj#H6m+-7MG;vM6OhVHNt9y(+IB-K_j9@Bvpq|8LgmFYfe&&PExB*Qp?Wk`+A|feeqF#<fNyN-Mw8<M~EtuR3_`Xp>WcwaMG%9'
        '(yDOMs&LY(aP&;rjffhNG$N}4jmjw6Nz+c6cG9$yrkynHq-iHjJ89ZU)lRB*u2jNmgwqJG5kVuOMkI~Mst%(vibPwf1Z#xT2(J-ABcetmjmWAFqcVy_SE&SR'
        'gw+VI5kVuOMkI~Mst%(vibP+j1Z#xV2&WN2BcetmjmWAFqcV!bP^koKgw+VA5ndyrMkI~Mst%(vio{r{1Z#xV2&WNVBZ5XGjmWAFqcV!bRH+1Ogw+VA5ndyL'
        'MnsLsst%(vio{&01Z#xV2&WNVBZ5XmjYz5vqcU1;qgH&RmVBhve54kAq*i^TmVKnweWVtCq*i{g>h1pR5%6Z{6+b^(mGdlwTiu@eH{P#i=ZCF)p4slbt8*uT'
        '^3=*I7db^N+Zhk;A6=SSou9}e*F6SwbtU$l{Hxh1lp)Q!cZ~g|j~(w^Ik)X%objM-*FTbSHA{-eSqqmMM;v%k0)PJi*cE35w+ikQ+$(rc@TlNP!Lz1I6+BgZ'
        'c)xi8k6>P4#<0b(!?4G2z;MKH!f;mP7=#m+NmwRfnS^B$mPuG9VVQ(w5|#<3`LKF!&}^Pz#<0b(!?4G2z;MKH!f;mPK$(PP5|&9=CSjR`WfGQ2SSDeagk^%+'
        '{PDK_czXh17IOcS`X?JMM(0NS-D@w;=f=TnBS)TCT_39+Smpk$wTsc^0p4r|Kba;*mj`;oz{UnUb@mcP|LXP54-gidN*ALEoN*+t&uYhkdlHSiSQ2{q{V8&R'
        '6>G+@#jwM$$8f-K#BjoJR^(_h?{qewl%LHYLBXq8!3#Or43ZMO`VzM^m}nZ*N>{T&A~u6e1Q)qWzDCKu<`dJe(ekfR60lJ+uu)R5QF5?RlCV*-uu;;mQSz`+'
        '60uP-vC&eoQF8HRy{VgPE_x|)Ge?rDlcg+;X=<gtnic#MFPCO^FlxwCE2q5LD|k@wsNm`1#Za5IQ>#-fot?R%uXh1B#mNO(w7pgT%+$>c2kJf%uefH<3T_qL'
        'DY#egpx{x#lY(bWmnwLwc>Q$v3Vc}R0yBnBVaRu|!`2?d0mBi))4l5gpFiRR^cXY@VV#6^(%r|mF0jL}$8f-K#BjoJR^&`&9^S)Gs9j*ju*I;$u*Yz~aKv!J'
        'aK<pWJ%XQFyTFWLi(!XhkKusfh~b3ctjL+lJpbdsr+>X3J_<PHxxm{3?+Uyx@Ymq@u6IJ={Nwu%IZf?jVZ2n}b17cMfW974DnyhD5v4*zsSwfober<Az+WSn'
        'D5iXRfSgkI`3%iI7se|@lu8lhs>Is@?+Uyx@S(uR0-p+eF6qBUFi?uAd%h}pa!h^C^6nL{hs;(bo(sGy@V>x@0)Gi9arYQuGSMU-y|GTSPlfSvDITU|@Os2t'
        'RpPn8Uy_&%J6U#Qoj1V^KAJYQ_l5C7fsX|~75H3=hbbAn9<lzdW9zK(*PqCw*>hn$Ti{)R4+TCJ_*CF?DITU|@Onf;RpPG^baK<qY@^&Sk>sG&>}_E@SKxht'
        'j|Dyz_*{yIDH*&Tu~?OOF7UR%y8`bEd?@g#z~_>FQ!=<lC|fzbf{(fT#9(sDzLp9RO@)Z2LPYy_)E&D_scSUkY;%g5y)TRx3VbZ^xxg19oJu*Gs}j!z-WGUQ'
        ';C+D)1wIz|RMKxs28EKobQeXX+bAmCM^WiUYVf9i_jxfn2Q76ADfS;kxO+h;jTlP?sbr9gfqN}-RJcE-!u=@~?oX+3e@cb>Q}i6|l#c~I75H3=k0}|v9ziNZ'
        'kO~o`LIkN0K`KO$3K6721gQ`~Dn*b=5#*}G+XC+jyf5&fz{dig3Vbf<HzkADBV?-*&jsEUcwgW{fsX|~75H4zZ%PKQN61wro(sG!@V>x@0v`)}D)70a-;@kq'
        'kC3lQJQsLd;9Y?a1wIz|RN!+-zbP5K9-&Z`crNg^z`FwP3w$i_slexwep51dJwmZ6@m%0-fp-Po7x+-%Q-RMV{ibB_dW2F{;<>=v0`CgEFYuwj#{!>A`c28;'
        '^$6vv#B+hS1>O~SU*JQ5j|D!J^qZ1Fp`tF`v{31;g-W+ARJw1W(v1t1?p&yJ>q4b_7b@Mn3~&EBgKth|56jK-{;;c8&xiSP^R!*Jht=kJzB@jP<=2;iR?pkx'
        'VZMJ~vkwA4<b_#yvi!KLy>CM>E>LR{)ge&bw2w__7sT1S$gVcVnx@SuSZ-5ZJaP^Xx3^8(4})QyUp$8Fa`*i{wN2T@CYpBPyp7JfmRe73h>f$$<zrhvE{ut`'
        '^<lYi#y2U%+pzo1`la0sMz)WkZcOVJkz}yY*tmR5k1Yoo(KU-`7tNwxE*fqZOB<TD`@Y5eNZf>FqNcI8k$3IOs{Qd`<Yi>rJT6o0zP*RM&uvQ1H`#l3kIU>W'
        'EhE*A+IA5+ElEsGrkazNUt-I*k(ZmM?Z>@DUhv=i$6x;TUw-kcU;g6TfBcI#Z+`pV|M1&?`rB{+{@;K7&wusi&9DFSr@#Km-+lX&zy8h7{`Jk99~k3Ez<>Ms'
        'um0<A&M$lO#`yUq8oPE|uXb%S+kX5*hUE8magc#8^?KFRT?SsfT)M|L`bX2IrFm=@f!RLhMcWW}-v%0L$$+MHCdEY^Ytx$AEq&W28>#!oDUJ_kC%?Hyxo+z1'
        'VU!wmO`<wwvkZ=#<Z@`+)@C+|O;}KnjC-`+ENYWd<2>7tYe_<h%#s&1<=X_-#}BLZs@{E^PnOHqx2wyl>K5aC`MzELXynE3t+Ri!SH@qjo>t;OE0JyX-BY^3'
        '44zcjwe<<T^?aWtqc>Z5<?5?b?B|=^yne3N9}lbLy#3HFj~yznIP8w?ZF4!U*Yj@uE;o{0^}BX{UK^d7VM2U9+F;J6vmfqdygu`LgDx=hZN1;O&E$IRy50&p'
        'P?g!w*r(`S_svFwueEx2+-(-C`ID@u^?At7{EKV8-qx0wo@_do|K$6B_JjEkzTancw~ZX?!*M_FR^}jF*B#~*6d`3!Pfsun={}E#YxzVWaTn^c|F-i-nSk!9'
        '&HU=$y>S=%_RHf+F4aCS+xd1U!R^L<tk?UAZTn%{E)OSm<jl#_-Kt)!+b%-nn5zlDUOl(<?j*4PlDr%H<*{ydqH{Tk&v_c!XPNEJdo!i>o9=pMh<-DP#c7HB'
        'fAYB5JV_4s`Nrw?t$DZky(RkL<F-BL&i;QP@q8(Cjo(fGD{2m#wS+<vs~f2Oo*54$6~Uo>Cp%cd?5X}Re_3tT*QMZQQWLl+`)NwS1vwVKM|S*@$9lDv#6Rx@'
        '*VSe2ZH~KBc)oZ$rjF11<955*owI$)KDCGUn~so!yjyL@LwBj$wCrWuYv$+Z?jQPB4rBAMS^Q8I)9R(Yd=HVF``LHj4;i{IrX6h(&$4B`-yHfa@!Mbi^fy2M'
        '+2?<3$b5dua9Oykr+Pg%hECh!?A=$lD}QtT<?XOs8YIzEz1^;!-_2!HT|KUDo64!U`|fw-fByp@krxL'
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-obBcRbZ^*nfi}d~uBIaU3B^NGhw09MPb}F%uHU3>n9WWREngLLth|9vwoctjNk9+1ZY9PI#_Q-{0@|{9do;dH#6*xNrC8y03k`uj@Ye!)a(POpn<f*mJsX'
        'V{dL}cIuSWNn003hkehJ2BIXIoYhAdw)m-(SRz{@LRx5c!UQ;qHD6M_qjSA?Irg=m`$j>qLW2C=V2@;))LU+wIVK(5RStVw<4yUyt3&#G+dFb8)msZoyDJUu'
        'et*a>YkXD)Mv5i<)*AS0$n|m*<(e%ciV3CA=cnIZ!)}VQFKK5_Y0r^R?B~1PyviHLZ@2B=OlM^3<Z0C`e$vs-vwl*<$aj1-{6vkDr**UZNnpTw%O01IX<>Ub'
        '(Z;*!zwgB$^?ut5@dGzq<fz_FD>1)LrKmhiT#VYMH*|3SqE~U?>%7C|eBKoPgZt;aXbyCdu2a36H>bJYYk|IC68(6en<5WfsEzwq#>O(;OnQhP%d--=aM&MM'
        'OGIIDz|y9AhsS})I4o4?;W<MimFsRt@?KQ+`0sPe4cNy^l?6Apu+B5T&T|vIV3I9#!32-tdxyu<UhL*9KeO0>2=vgx5<B3^6b~E&Y7Z+*!MuGGtQe2idDdDq'
        'Sq=g7UrpLUsUkHvbsW4sO*JDB&jKGO!R=YFAcJD;BH4o06HdhPd0D2{d2s?4OeEDGR+<Lwb0Z!D^*NxHh(x6hQEebmJ;G1t`2brLvLNm%aDW01Y&-_v7eOl@'
        'M0MT}qS~MLs45B^;0=Hk1`Cw(g8lRC2fEzOf^szsU)agF!ZeaMxJt$J8hS1TEFa3y3|Rgr!zN&vJp&i8%$LzhHFibYh_<dOeu}nkAfBDJj>3`C={5A$giOE{'
        '4BH##AMf$)wILqIQHC-}S$7xQ-}GdsmW)Ii=4bWz>e~{J8&QVdld>EZ+~4<P*OiRCHOv?9jnP!j-Q?asZ#8=y>ol(#Gujg@SeqLiN>!%Bjv6F8VaiF&aMAfh'
        'G)L<iQ*|z#f#h88$pE#E5^>aEB?l~ROt~8lSjJ(YVD+Q;2P-$I#{OZ;IjU}_e=*?NVLeQkszeY~Ssn|mgUL~lIS=a)tdh@%%N!Ihma86|R~H_*@?^B<O3dhw'
        'TKdrOFa2r(MrDtw${eC#`GY$~<ByC|fVZBuC;WctwTl5pDPcfnpjG0XQcFGix)P)_g=%x#F9aBwomi>O%}*8>96K<teq|s|pf*=h9mwEA^)Zz9`JBgU&OAd9'
        'tUlZjw7i|>hgkyUT?<TEONXdw9fsIoF~AZ5A0;tcu1*@MXMNC5MB7sCg)%xQdIdNI@9znpD-8zmU^FbqSra%M4G!}~QKkIDj9r!yGt}~C&1_w#8q2IbU10jW'
        'JdGChr>i0ZyX<10C|G-~)P{xDxAck;cKL^WqEKynnT<b{@>oV0<Rq%w__?)~xz>#?&x6esSuMPMZF*LVpS<#pyBywd(Mymoc%A)i(4WCXZ|a|%nJj7d+Zy^W'
        'Dh|q57PjzOYxd3;SvBE0Nq%GAKa0}mNt{I!60=@DZNJZIRhp*A%C|ku>z!_mLaq}2y;}VDN>RQoD$jbleS`aJy3725o^WaR5VX##TQ*QuX~>opgc%Mg)`GC{'
        'ssTp5QEDrbuZ1p_yHU?~R}^Ofn=O{r`o~p(gb94i!Qz6|1Et9oQ7U)irmf@UGLZZ>XdVVhx(iolVnnZ|n!;fU7CWpWL1tIu_T;V6o@p%8qEi4VwT1Tv*v=HJ'
        '&8&X~3@(B?ujH5DAOl+URRbL7vq3dU78NLOe48lh(xeNRwSs#*8YB$i&>SOrGJysYhCjvy_1uK~E`rahhv(H3<c&e~5GeA2DpFJctM1@CBWSpXWsUo`4!nH8'
        'TfYzCRRP|5;I#nWCY1mqMvZ`L!8DjHS(#kHTFFEk#T6Z6LGZ(DrR$TI&eY`_m@ReP)+bD**M#iRwfWh$bhN(adM=o)7kVe2jK<v}0UU=30P7{8i(zyVe`WN+'
        'v;%fo{0#-*v_wbiK$J%fdLa&VJQ@9AzWy&bSThG{9{>)-4FDH;x8<Su0VHF+sUsVIiQf^TDnexAeO^&^^fy36zaUM#*|<Wha<%1uzspyWTZ}uj&zI#P8CHkZ'
        'FcCpDJpKXxnef6o2)%;j)(w)!jb-h*f(kT}1ISn0fe;;_>xbA;4W!lo+sfQ9S$-p>#6aQ1025aWOo!0sT+o><$mD?$L3YK24PdBH4L&GPOh%A|N4SN7`y`^d'
        'ke=4T=L+<u0XX4v4tS1$aYrm`S<?(KD<M-z3;OgQK(YSde_vsz`HmRT#V~2$^}_z!)6)8N|4oI5bPQDkM)=;kVYYU3`mx@ua`iD(V{&CSNIFV5QGa~TLWLbe'
        'ez2qd+;wk_8QuI2&0G_D)e&qEp<^~<0MJz!tTQ79alRiiNW2C<RD-c9<Q|3=KQhWLX~01UrWd2;lkrQpZYyRPnQ=mJ@u0{8+K&;rha8?nYH%JB_5};m%b-=y'
        'dg?fWi0r?JxPu@f3_-;4jlV<$5qA(ogt3{p-Oam$jEgW{6Wr7st}_y9tEg3}lai2attmGr<3f^{ZLD#U8z@TWCM8sO#kvZelPMc1>&9c9mi`~dC7-)_$-F~b'
        'M;Gm~V>PFH7;=tU<^AW-R&&OGzK~ijcL&Bq3NNkKuS?SqVoHFTxsPpt(>x2p-S(fgE+=t9fZ2jNgQy~*+A@+X<RuQHG=tl!JPqwfjTEL=4T@2MTtLF|LEC1~'
        '=Ttw_B`mAE3NJ{X3}vj&tvW{IK69H`xt0s*bu+`#>`{=%<}ftTY0OqBAD~t75UPQ}Nf>e*49pz2cTT!E3Q0k4Lw;*m>fiwqJV5KqKL}GxuFjs9)>mZk%#+cw'
        'I{T+vqKkwa+PWo+L8Mm=Ut;NFS@6)*OA}Mr<(K?r7Xp+UQsp3+VbDea50{=IWj}^>uEHZ_?-4=$3F`HMGP*+<mylLKFdqSZp#;w%`3ZEl(&>vcA4~W55G$Lv'
        'A)EXNy3eA%DQm#Y)q-TkA<v66WI-K4_&q=^GN*ej(K>^JzW>hWGB;X?-5z<1!4Efq+RR6nVahbw!t=pU1<#4B#B`Q)Z$VP_H{*KbO<|y%6Lnc)_NRvTgzJo}'
        'UIN~r0{~-=pd<)ENxw<w3+w;=KGe|-dkefJf9u@}$WVd;_#m;`BJ~#1QP{CW9%p#X&B6d1IKT!S!kY`c)jYsU4b_8`x*-!^>4_+xmk=EC;1wP^@qcDG9-8P!'
        'E$AJBF{B97!VAF@2e1iZS=-NdA~QTzV9@*_JS8OtKpw*`&ocQ_`90LZW0#wvN~5U!rgXTm%fWoI7Xy?@?`+1?JU+h=rt!1XJ2>BvP*HROvvng6o@joT?gO;D'
        'ud;_B{RE_fV30@$27AHA@QI6IA}{?(a~*g8=L$1{XK%oHAA<na=*)xj*<P=QV9xL(_XnV(ks;~|L+uID;sLM{0YDA#w6P-ixdBtug&rBW2ro?0$_J1cUI^zk'
        '@a7@B-N1YEFYmv<vl=GE4~C9!zd(M?AdSEP0xV$Q)Rlk7hSlO{2S9*GEb^=310Z5B6d4;=e@|!0xQMX3BGfksmCXd9BEL0Yc*It$iO%lsKENNU{!<w@Jsusf'
        'Xz%HDtW9CAqHMBaHSHC_D4C*^g?#)@izgUWdlcsmHve#up4RzBJi+hndC)BKVBDxFjp@8;GM%ZfWV_rv+vciqK^ejGWFLj7aP;>CTs)|VljJkW*<AG&dT`Lp'
        'dy2n%VC1k}t-C<f_=5d*ZQLesZ;1{K$7X5_PU}<<PdIvS`${TruTGfyu1rpX2BoahvdM6b8{Avt0TU==``QnSliTb(V31m4uzAf|yX=8vJHONrnW*4b=gPgg'
        '8ZIfhx%$Vy>&nvP_S(Cb{`un_6Df4N>ksH$kWiHmN_`v<^4h$M|2bTxXj3yQ!)HPA_$_5wXq`rq>IrR%OtFb^*qv#1izJru6XMpr?|D@@6Nf2X!GR0B{<4D;'
        '-YaPjDS;y!jwypfgn1vvRA=Hw`D}vs{U1A=7VE^UXR$9$d+|-)<!6>UT;KJRdPt4!U7GXc>ufR1rFJdPN?$6;h>kCGsFt1BEM0jP^w1=fN9mV2CCSmCQoG|>'
        ')2F0RmKQ4=X9(dvtsAD_znaC&tA8R4HjnI&>vPl}*uC*sLG{6C+R)aQWoDx=wP)hT(niWL9wBpUYm3iQ_#Z@Y_tK9HTnY(gs4+Eh7%Y@?oFc3}FDYAQ>E%x0'
        '<dbs0?vrz4z2K!Ow!QSk(tGKK{A)^%{YBT5a=s21%J~sVZWI3HjP|W>6X+FHl>{uAR$C>bcbd3;9Id>F3PFoUJn@9nxbnHDZ+8Y&Ch3P#%)|DIBNw*sR@U4f'
        '*v@?R&pK&b_0I~AIOTDFa^$pj-2Scd<(=WCdk*rl?PK0SSE)Q|w>$6ny<G3ujHt?}6kYZr?iM!<_iqeG_az^mPBEo-(o*sn`S!AL!^4M6yY>0nh*1AOLmWjW'
        '0}&FVy$uAvd%xQq2n-auMeXFX%TXht?N=_{*_(b&$N1@BCVtPZGMPK~&T8JT8lSQ+<k2eiXTLiXTi&`4F8a60v9W#1FW5Z8-~KAv3bmH_B<o=`{Rl;wkhno4'
        'rj+kL8KPX%YVRmosoapjp7aUdxU_TF@2*=vY4+%H>~eelc!l+^K9-4Jyjuw?mF@wJ!?a;;EBpU^8}?h0LT^kx$Y|vnO(y=~>l7~zHCfF)$RA2n%-(p{zn80T'
        '$WY{-xnoaFam;Lw{=TueS`mQpQCQSqrr12EOl#0lX#HaLinGgVwoEiegxpO1#yls4w$VS${!pSny5nT8dJVZ2`YAOIFa4}~M|s<BKR;umJQlr~a_pyXhXdh9'
        'pZu#{qiF6jOQ!dW`LEAu%r6X{j^5p1*)86iedee=waeG5^;>7sm+LDl<4@)A#6^B}!nEVY8j-(bF*9cA^?)5AYB3VOfuEj!=b;>F8B(Pf)K;pz;VX3FB#(6L'
        'Lh6#4I%NP~vrY_FlDfaSt2&dGP#RBQwDqGimh^+44yq~hrn|o9UNr4y4LZ8EzuxcI>*$^CF``UuM^~kLexgyh-pbFvg_kYdB{1i~MB+FlH$0zM=21<alXIAT'
        'nIb<;(f6qGy^!xbAyZGP$Tn}UsjY~Vs91S1PWZFLXgg1~FJ5m{tl#V%8J_OfQ6`?Knk~2S*&04;(y)0s?<Y~fYI9~cbVS~ZAUV6e<h2%GNocB-lk{=4_^{Et'
        'M_O#}@+k<<BWO6*tT^wTG2HKZrl(iZV#j-J_~ErFvdi?kY;S&&<<cj*wlZRK;f=LdPQAU=jGvx$><(7>@h^y+d}y7f=*zb-eX>$~^yj@1$B$NNLk!DyrR`>S'
        'DWTUs74fd~l0R&6W5}c*oky457gK6uc6lDOGwk)-@jQxKc*E#O$#f=c=<B;aomnx7Ew4XBm@%2Q@Z<e$pPRemvQB=aad?++Iaj%HSCEU3BC^me)ws_)eQWnK'
        'CBI~(Hk5AkX-(ztkB`j=eQzG(qn6Cxc5E^}zoE~u9J{tSaSoqn@+<yRdxTlL&#yBBB#ZOxqvAf>JN5UjdD!%3%a1145Ek%`)AxOA)b{x<rD!N@E^RiRw{pyH'
        'iVBpY=lh*pvtmMCo7PmW;Ux;!rs-^^?e0xw*Zk4<aTinmXaAoT`nG$GG}aOp&t+sRB4orZ+P>rbeiK_fcGk}7kN!Nu?$_~!!%Lzen!IOy?Cg&lwUMfx$2}yx'
        'P~qb<3GS^NeBln9^%fo0jmrk>FQlHyBugpKDoRgj2Sk^par3z-%?~`7axAuEP&k@qtsN6Cr5iGR2U8)MXS@1_v))BY!ouTZV+%)e_y_5r={p{c%f=C3IFtm_'
        't>~`>tar611fEM~yEnq!u-nN?i3>`a=a@ZTZmAidW4!e%m9suL!k}^a_Lmk8K6)Hy{UgC-sorz!7K<rXs#Woe{PFs{qo|+9J+2m8(YJ?g+&r4Xab7n>s|Ul;'
        'P@<EUD5bz*%juGIr}x(fKfTYV25KTVekp3?x7o2Nh*W|%YKj(H`yhBedOYYhSL|+hWG?i$+)^vR*-S~8TtF1sA@@#u7PMU{(p!ENZ$-a%rZ7Rud#3Ljh^$47'
        ')fRwk#82s<!xmthv5`mY^CPKew^{WKw!0$EJ$t?I!4HEUsVO3Pj($usPmIkCIBd}dV)5b@Th9|9j~p_HYzdGI5aS;%9dZ6DPJ79jIaacjLkS%VIjT$KtbbN;'
        't8p14(axcC>y{;?tt?_pb2*s|TZ~F(_xIoy*#WL1Qgxf|55=$Q&Iz$qcj?<78$qVGTH<Ano=?8Alh|HalK;dd|FeGSp=8u%#F*F$6u}}D3}~)*v0u}SU>%PV'
        '0%5_pU=UV^q#J*3;ZTyi0~{()G>n=h{S}qsSgE#zWU>tpmsr=i=iNAUSuR{F&SaPk*N!t8Wy5vgOvc%8KWLA7woZRwHKL5{mW)h$ii#KJ6;;lN7Zw&({uVDR'
        'Evj4=FRU!8Tu1hgTjB*v5=)b8eeSXDYe#;|H&Z;RH<BiKi3ccctI4MRKGvT4`JbwbKIZG+uE!1k6fYQ)SXy8+aO!d242wDJFJg|-6zyN-hy_?$+=YZ0K*CNb'
        'Sa_f=A-O7sTs=V`D=nRY4Zt2*!C;>Trt&j>K<EiTFO&`vxrnf1kOO25bFZBvnTq#4e=^kz*6~}inkqUW!G?{?=Tc>W%N4<`7s7>Thtg>lAllF9Dl5<)6Z@QN'
        '2-^2E79n(iN)$jPnQ9IB`ofVM2v89*-+-@pArd$#{J6Y30rRHZ!a%zjZqLcUZC=EfizTAJ1rg{*1V|uYfCv;|K;Q-D%}luk4mffU_wfiuRuLg}AbEfuswGIk'
        'D8fJbRAn$rL{s$gf)hedLFnQT!yp){6|&gk2}P3D0bhcb=7L285%t)o*Sq?d5xNvYM}QY-4H!^s{Ek`gF+7xeV2+cO`n0Zk?rY3juZzOYqW$v>xI>W#5;-x{'
        '#nM>1FEU?_h)TcvqUOkX(=v6Fe)Ry?`%E+oZj8g~SmC!1b06fa#Prh9*}U1u2sgyvh8bISTe#I1UQxfy_VvqLQ&!FJ&1>(`+&F5SY~RbLgZJNT+X?P%W#-qs'
        '&ubry5N>hnO%G{$rOdCoy!Ld77?zMTUK#VWK{Z+5e8+W8JsQs-j#G^(DoXX1vi_#RH&IldHP_39#?`ykzs+l>)O_??cQZBnKJe45`j&H}BYDD;lt*lnHS5(-'
        '9%$+1%9A<N>lM-7#-ZR?_(5OlsUB;ELRIV08|k`*9(op6JH6R1vTNVW50DTy&+1(X6w63et7FA=$DV3X>q<V=pwJa_s^Roa&G<X)S;w?v&Xxp<p)zs*WPP^b'
        '3PjUtRBYFm`H@%LC*$Ti?5m%k<uyvSRl;U?TBqp5p1QEUluV~-(}Dl1&~h5@;i8Wx2`+S9ZYIJ-YsbCnYzb+L*EO$r*+W>#)~e~>mF3Zoch512tzWwcA8auy'
        'd#BZo?6{zHXHvv<a5KubE&LmM`DMFl4c>x}chf%q-RuAEb$|CyfA{LYJMr)S@$X*ct&f{AdtEa~))&y7*$l$I839wi{9xAv%vFH}cd)<25~EU+uV(dTPgG)$'
        'Je|MG=oqvdztXI{)XNwO3Ufy*BgTAN5v7|%>t5^pipEM`H(tFdJcE<+Y<myW0(sJTJu#ncuq-oj<7drG?-43}r;+>zzKzY#=Na8ulk;T<zsis~>Ghq4GV-^C'
        'w2l2o#LJ&N#>RZZq7H3lnWpT#FI}Kqdtnv9_<mTxvOE9X@OgB1Hoe*<e;Tx|Kv)QSh~OP+Y32m#LM9ybc!-BT6<WcSD6$c*(?`gtS@!En@q;1X-tK$z%@Y2d'
        'sUAy4$dJyXYMGk5cQ?{dK4z-S^=V8#){8u3Yi_?9$_L-#w59AV*++%^S7s?(Vex#5v-0)97RrX5?in<5Uk<F#H(K!91cuQwv|K+Y5G<@sIxk}$mJ{{jR6_($'
        '@+tN68W?RU;kUxtQpetkXft2nq`g6ZIVMo-fGEI3N6dyP48zkf6+N;yo1JfdD^cN6L<x)Hr7c7K@6m~CJ`CO2UUjV7^0sa6Q!OcERV6~^8rM0E+3o5ebR_&~'
        'W3^GZ-0q%%ozU^BmQm-5?p#Y+p-8S)$j9IrVspk?GQO!Q@4Yk?|1$1Etv9_}xMRgIy->Aryz>w1eqH+O=R{>u86LcN+8b2eVCYfjr8?G*)0*+<#0=USYCj~*'
        '!|wHK$KSc$e;GEz*hjY44gUgLkG#Y0yG0;L#6`M7>gm<mW~c-LLfG?DLk#>m&_x%Hp|dZrqZ@XII-XZQnHRe<BaMoStSO=1B~1FcsU6wF3!tgdA*{P`Xx%Nd'
        'Ancgm6@(}_4kc6bS4%DY?)TvBNDrgM09GS?Ywm1Sr{gn?LP3x)<FVE!+wa^ijpRT#^fvx{;cKLvY%fF?Gp<$78#69nFQkL>wxXJmbmvVK(w&L+$G%afic#?s'
        'h0Zwz%_7Atw%(+Y{+&MxF3>t(NzrL#f0mYNC@GG9ThaX0lzKVRkVJ~Rfbeh8zKaH827)>4IjEi^Jv4N0K1`oeBj}GUq$EXK_0K0-nq+(MhZmR@T<sI>yNweI'
        '=&|`8mQIR(b}KTu<FI*nx|^U~OmSY|iKji01x2?-%)>27>IT@@C6nhKRYR2B!mx7Ga8gb-){wF8mL_*(t$Jr;lO}h!0?(rY_0AxsQf&YAI(AL&OMPe?3lw}A'
        '1fICt=Tyi3m8<rTO5xP7%i8pnmchzJ&IifQ&ZmDUVRMd&PCKU8Wyw^^5rPgpk$UWMAKLZ~a(GtY-bMBpcIq6kb!bi;>}1F3Gb=jRv3ESXT^;@=18f_vPo&$t'
        'IL!<0W~lTL1eDs}kC=&=boF=5n_Cl1F8AnRu0<B8uezd2Iqp}|7-6m?ftRP_m(Vsn9LDJlN>>f<FO<AHP1q~DRMR8-r84YS0#oVM@iW49Qv9vJ-+ByE@)K<r'
        'bJ_)>DgwLdt&O8-o3)AbR@;o$i;$VpQuhVRT;jok>8Hl?sKPw7%?(;3j6IimxaV0&UwW%Lq~ZrcI<#hjv6nq`)CR{dVy~xZ^r)bL-bkenjnjf#JSU_&SF`WV'
        'ZY~Jmnh_H9nh~a%`;j28AmwO7F<bleKC;^<kF6%nwc|EQh<A@68e>{I%^yU^&K=KDC6&7TZ=WKeI?2}{<7?`Dclat<O0mg@!LlURqwwO-O`6#!3H(wZd?FBp'
        'RcMV`icbM=m?jwg0A%r31q})jw|zYe19@0P^AnHWzyA88hv^p`|5Yw8!C>ldTC<ONj*8~LJ9_`NKvlu+_MgHXf(Cg_>vmE!u21}>omG*CNO*1b!=zf%Pqnv|'
        'Xdd(MyvuKhV~qaidD)Ah-vV~b<$uo!Lpi9@kbz*0!`}wl93G%bX?p*jzdQ8M8mZ0Kr|qA#x2f{>IQ6<(aUsa2Aj~o{`k5YY(NjUFw(Ro)^}-<LQfyB=^2H9h'
        'V-T^6$zg^s;m88L!gQH(Y^?XIoH>pcAppu)QQ!y#{#b1Y_9>F#afJ0E9Qxx&VB<7SS5>}x%ME+^CXG>xydJRW3faX-BmvvoaIn?|7108a7v@OSzy|t*eLz3c'
        '^LRwR7?j%@K#w~EY|V&236S_$YB;nu{$c-`m{hBNeyZtf;c?sz$TI#oTwD>dlUka>fZG)a={&+K0AJmRL)l=UiF_8<EqDy~UobNK|6v43o)*5aSv$r2vxf)>'
        'J3|jk=tBhekqA;Cg30iLhL0|gAqhsL*oa4AZKG)373ab%RV)fI@CMk}kO-tetvC|FW0ul*cjmy!ubn;dBey;!)e;{f8Tx{K$@G9V2XzbPOE$GUEuOlHMxL&R'
        'w(7_kn&#=G4MaJb&D-+}R`akKpR}%SU0iU)^Wx=6K_Ow;zhp+U;c%QLvl$;+xASvcaLDtUE0cm~VH0o95Ul3W6n->$M|p2&WS4*6zP-JJ`wE2*h>eQw-}fJc'
        'KhYW'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/constraint_validation.py': _define__shared_constraint_validation,
    '_shared/seeded_driver.py': _define__shared_seeded_driver,
    '_shared/source_paths.py': _define__shared_source_paths,
    '_shared/template_witness.py': _define__shared_template_witness,
    'solver_code/constraint_validation.py': _define_solver_code_constraint_validation,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
