#!/usr/bin/env python3
"""P0161: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0161'
_SOURCE_MANIFEST = {'id': 'P0161', 'solver': 'solver_code/solver_repaired.py'}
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
        d=raw["completed_model_data"];counts=old["validation"]["max_parked_by_node"]
        for j in d["nodes"]:
            d["pad_capacity"][str(j)]=max(1,int(counts[str(j)]))
        d["corridor_capacity"]=max(1,int(old["validation"]["max_corridor_occupancy"]))
        for key in d["cost"]:d["cost"][key]*=r.uniform(.8,1.3)
        return {"criterion":"Vertiport pads and corridor capacity sized to the reference time-expanded schedule","pads":d["pad_capacity"]}

    if __name__=="__main__":run("P0161",{"small":[1,8,10],"medium":[5,9],"large":[2,3,4]},design)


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
        parser.add_argument("--time-limit",type=float,default=3600)
        parser.add_argument('--clock-subdivisions',type=int,help='Number of fine clock intervals per archived time tick')
        args=parser.parse_args()
        if not 0<args.time_limit<=3600 or (args.clock_subdivisions is not None and args.clock_subdivisions<1):parser.error("Invalid time budget or clock refinement")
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
            deadline=__import__('time').monotonic()+args.time_limit
            calibration=design(raw,previous,values,random.Random(seed))
            if level=='large' or args.clock_subdivisions is not None:
                import passenger_clock
                factor=passenger_clock.refine_clock(raw,previous,seed,args.clock_subdivisions)
                lifted={}
                for k,val in values.items():
                    if k.startswith('flight_'):
                        prefix,t=k.rsplit('_',1);lifted[prefix+'_'+str(int(t)*factor)]=val
                    elif k.startswith(('arrival[','departure[')):lifted[k]=val*factor
                    else:lifted[k]=val
                reference_values={k:lifted.get(k,0) for k in passenger_clock.clock_names(raw['completed_model_data'])}
                check,_,_=passenger_clock.replay_clock(raw['completed_model_data'],reference_values)
                if not check['passed']:raise ValueError(('Original reference scheduling audit',check))
                del reference_values,lifted
                ans=passenger_clock.solve_clock(raw,previous,max(.01,deadline-__import__('time').monotonic()))
                folder.mkdir(parents=True,exist_ok=True)
                witness={'source_instance':instance_id,'seed':seed,'calibration':calibration,'lifted_source_schedule_validation':check,'physical_clock_subdivisions':factor}
                for name,obj in (('instance',raw),('solution',ans),('witness',witness)):
                    (folder/f'{name}.json').write_text(json.dumps(obj,ensure_ascii=False,allow_nan=False,separators=(',',':')),'utf8')
                print(pid,level,ans['status'],ans['solver_metadata'],flush=True)
                continue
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
    global GRB, _ValidationPath, _validation, _validation_import, _validation_spec, gp, math, solve
    import math,gurobipy as gp
    from gurobipy import GRB

    # Every coded constraint is checked; the accompanying review maps the complete TeX.
    from pathlib import Path as _ValidationPath
    import importlib.util as _validation_import
    _validation_spec=_inline_spec(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
    _validation=_validation_import.module_from_spec(_validation_spec)
    _validation_spec.loader.exec_module(_validation)

    def solve(data):
        d=data['completed_model_data'];V=d['nodes'];N=d['vehicles'];A=range(len(d['passengers']));passengers=d['passengers'];tick=d['tick_minutes'];H=round(d['horizon_minutes']/tick);turn=round(d['turnaround_minutes']/tick);rt={(i,j):round(d['flight_minutes'][f'{i}_{j}']/tick) for i in V for j in V if i!=j};E={(i,j):d['energy'][f'{i}_{j}'] for i,j in rt};C={(i,j):d['cost'][f'{i}_{j}'] for i,j in rt};minrt=min(rt.values());L=max(H*4,d['battery_capacity']*4+max(E.values())*2);bound=H//(turn+minrt);S=min(d['route_slots'],bound);M=range(1,S+1);vp=set(d['vertiports']);base=dict(zip(N,d['base']))
        if S<2:raise ValueError('Finite horizon cannot support compulsory departure and return')
        m=gp.Model('P161_full_physical_time_expansion');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.MIPGap=1e-7
        launch={};byarc={};bytrip={};dep_events={};arr_events={};corridor={}
        for n in N:
            for s in M:
                for i,j in rt:
                    if s==1 and i!=base[n]:continue
                    if s==S and j!=base[n]:continue
                    # At the last slot an active route must return to its base; this follows closed base flow.
                    lo=s*turn+(s-1)*minrt;hi=H-rt[i,j]
                    if j!=base[n]:hi=min(hi,H-rt[i,j]-turn-minrt)
                    for t in range(lo,hi+1):
                        v=m.addVar(vtype=GRB.BINARY,name=f'flight_{i}_{j}_{s}_{n}_{t}');launch[i,j,s,n,t]=v;byarc.setdefault((i,j,s,n),[]).append((t,v));bytrip.setdefault((s,n),[]).append((i,j,t,v));dep_events.setdefault((i,n,t),[]).append(v);arr_events.setdefault((j,n,t+rt[i,j]),[]).append(v)
                        for q in range(t+1,t+rt[i,j]+1):corridor.setdefault((i,j,q),[]).append(v)
        x={(i,j,s,n):gp.quicksum(v for t,v in byarc.get((i,j,s,n),[])) for i,j in rt for s in M for n in N};active={(s,n):gp.quicksum(x[i,j,s,n] for i,j in rt) for s in M for n in N};arr=m.addVars(range(S+1),N,lb=0,ub=H,name='arrival');dep=m.addVars(range(S+1),N,lb=0,ub=H,name='departure');u=m.addVars(range(S+1),N,lb=d['minimum_battery'],ub=d['battery_capacity'],name='battery');charge=m.addVars(M,N,lb=0,ub=d['battery_capacity'],name='charge')
        for n in N:
            arr[0,n].UB=0;dep[0,n].UB=0;u[0,n].LB=u[0,n].UB=d['battery_capacity'];m.addConstr(active[1,n]==1,name=f'forced_depart2_{n}')
            m.addConstr(gp.quicksum(x[base[n],j,s,n] for j in V if j!=base[n] for s in M)==gp.quicksum(x[i,base[n],s,n] for i in V if i!=base[n] for s in M),name=f'closed_base3_{n}')
            for s in M:
                m.addConstr(active[s,n]<=1,name=f'one_arc4_{s}_{n}')
                if s<S:
                    m.addConstr(active[s,n]>=active[s+1,n],name=f'prefix7_{s}_{n}')
                    for j in V:m.addConstr(gp.quicksum(x[i,j,s,n] for i in V if i!=j)>=gp.quicksum(x[j,i,s+1,n] for i in V if i!=j),name=f'continuity5_{j}_{s}_{n}')
                at=gp.quicksum((t+rt[i,j])*v for i,j,t,v in bytrip.get((s,n),[]));travel=gp.quicksum(rt[i,j]*x[i,j,s,n] for i,j in rt)
                m.addConstr(arr[s,n]>=at);m.addConstr(arr[s,n]<=at+H*(1-active[s,n]));m.addConstr(arr[s,n]>=arr[s-1,n]+turn*active[s,n]+travel,name=f'turn31_{s}_{n}');m.addConstr(arr[s,n]<=arr[s-1,n]+H*active[s,n]);m.addConstr(dep[s,n]==arr[s,n]-travel,name=f'dep32_{s}_{n}')
                en=gp.quicksum(E[i,j]*x[i,j,s,n] for i,j in rt);m.addConstr(u[s,n]==u[s-1,n]+charge[s,n]-en,name=f'energy_{s}_{n}');m.addConstr(u[s-1,n]+charge[s,n]<=d['battery_capacity'],name=f'preflight_capacity_{s}_{n}');m.addConstr(charge[s,n]<=d['battery_capacity']*active[s,n])
                if s==1:charge[s,n].UB=0
                else:
                    m.addConstr(charge[s,n]<=d['battery_capacity']*gp.quicksum(x[i,j,s,n] for i,j in rt if i in vp));m.addConstr(charge[s,n]<=d['charge_per_minute']*tick*(dep[s,n]-arr[s-1,n]),name=f'charge_rate29_{s}_{n}')
        # Exact parking balance, with source occupancy convention flight ticks (dep,arr].
        park={}
        for n in N:
            cumulative={j:gp.LinExpr(float(j==base[n])) for j in V}
            for t in range(H+1):
                if t:
                    for j in V:cumulative[j]+=gp.quicksum(arr_events.get((j,n,t-1),[]))-gp.quicksum(dep_events.get((j,n,t-1),[]))
                for j in V:
                    park[j,n,t]=gp.LinExpr(cumulative[j]);m.addConstr(park[j,n,t]>=0);m.addConstr(park[j,n,t]<=1)
        for j in V:
            for t in range(H+1):m.addConstr(gp.quicksum(park[j,n,t] for n in N)<=d['pad_capacity'][str(j)],name=f'pad42_43_{j}_{t}')
        for (i,j,t),items in corridor.items():m.addConstr(gp.quicksum(items)<=d['corridor_capacity'],name=f'corridor44_{i}_{j}_{t}')
        itineraries={};riders={(s,n):[] for s in M for n in N};serve={a:[] for a in A}
        for a in A:
            p=passengers[a];o=p['op_a'];q=p['dp_a'];request=p['dt_a']/tick;latest=min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick
            for n in N:
                for s in M:
                    if byarc.get((o,q,s,n)):
                        it=m.addVar(vtype=GRB.BINARY,name=f'direct_{a}_{s}_{n}');itineraries[a,s,n,-1]=it;serve[a].append(it);riders[s,n].append((a,it));m.addConstr(it<=x[o,q,s,n]);m.addConstr(arr[s-1,n]<=request+L*(1-it));m.addConstr(dep[s,n]>=request-L*(1-it));m.addConstr(dep[s,n]<=latest+L*(1-it))
                    if p['so_a'] and s<S:
                        for h in V:
                            if h in [o,q] or not byarc.get((o,h,s,n)) or not byarc.get((h,q,s+1,n)):continue
                            it=m.addVar(vtype=GRB.BINARY,name=f'stopover_{a}_{s}_{n}_{h}');itineraries[a,s,n,h]=it;serve[a].append(it);riders[s,n].append((a,it));riders[s+1,n].append((a,it));m.addConstr(it<=x[o,h,s,n]);m.addConstr(it<=x[h,q,s+1,n]);m.addConstr(arr[s-1,n]<=request+L*(1-it));m.addConstr(dep[s,n]>=request-L*(1-it));m.addConstr(dep[s,n]<=latest+L*(1-it));m.addConstr(dep[s+1,n]<=arr[s,n]+turn+L*(1-it),name=f'stopover33_{a}_{s}_{n}_{h}')
            m.addConstr(gp.quicksum(serve[a])<=1,name=f'unique_service19_{a}')
        for s,n in riders:
            m.addConstr(gp.quicksum(v for a,v in riders[s,n])<=2,name=f'two_groups8_{s}_{n}');m.addConstr(gp.quicksum(passengers[a]['q_a']*v for a,v in riders[s,n])<=d['seat_capacity'],name=f'seats23_{s}_{n}')
        m.setObjective(gp.quicksum(((p['fs'] if p['so_a'] else p['fd'])+p['p_a'])*gp.quicksum(serve[a])-p['p_a'] for a,p in enumerate(passengers))-gp.quicksum(C[i,j]*x[i,j,s,n] for i,j in rt for s in M for n in N),GRB.MAXIMIZE)
        m.optimize();out={'status':{2:'OPTIMAL',3:'INFEASIBLE',9:'TIME_LIMIT',13:'SUBOPTIMAL'}.get(m.Status,str(m.Status)),'objective_value':None,'best_bound':m.ObjBound if m.Status not in [3,4,5] else None,'solution_count':m.SolCount,'input_passenger_count':len(passengers),'input_vehicle_count':len(N),'original_slot_max':d['route_slots'],'proved_active_slot_bound':bound,'model_slot_count':S,'tick_minutes':tick}
        if not m.SolCount:return out
        flights=[]
        for (i,j,s,n,t),v in launch.items():
            if v.X>.5:flights.append({'vehicle':n,'sequence':s,'origin':i,'destination':j,'departure':t*tick,'arrival':(t+rt[i,j])*tick,'energy':E[i,j],'battery_before_charge':u[s-1,n].X,'charge':charge[s,n].X,'battery_after_flight':u[s,n].X})
        assignments=[]
        for (a,s,n,h),v in itineraries.items():
            if v.X>.5:assignments.append({'passenger':a,'vehicle':n,'first_sequence':s,'intermediate':None if h==-1 else h,'segments':1 if h==-1 else 2})
        peak=0;errs=[]
        for c in m.getConstrs():
            value=m.getRow(c).getValue();e=abs(value-c.RHS) if c.Sense=='=' else max(0,value-c.RHS) if c.Sense=='<' else max(0,c.RHS-value);peak=max(peak,e)
            if e>1e-5:errs.append([c.ConstrName,e])
        for v in m.getVars():
            e=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,e)
            if e>1e-5:errs.append([v.VarName,e])
        biz=[];selected={(f['vehicle'],f['sequence']):f for f in flights};assigned={a['passenger']:a for a in assignments};maxpad={str(j):0 for j in V};maxcorr=0
        for n in N:
            ff=sorted([f for f in flights if f['vehicle']==n],key=lambda f:f['sequence']);location=base[n];last=0;battery=d['battery_capacity']
            for f in ff:
                if f['origin']!=location or f['departure']+1e-6<last+d['turnaround_minutes']:biz.append(['route_or_turn',n,f['sequence']])
                if f['charge']>1e-6 and (location not in vp or f['sequence']==1):biz.append(['charging_site',n,f['sequence']])
                if f['charge']>d['charge_per_minute']*(f['departure']-last)+1e-5 or battery+f['charge']>d['battery_capacity']+1e-5:biz.append(['charging_limit',n,f['sequence']])
                battery+=f['charge']-f['energy']
                if battery<d['minimum_battery']-1e-5 or abs(battery-f['battery_after_flight'])>1e-5:biz.append(['battery',n,f['sequence']])
                group=[a for a in assignments if a['vehicle']==n and a['first_sequence']<=f['sequence']<a['first_sequence']+a['segments']]
                if len(group)>2 or sum(passengers[a['passenger']]['q_a'] for a in group)>d['seat_capacity']:biz.append(['seat_capacity',n,f['sequence']])
                location=f['destination'];last=f['arrival']
            if not ff or location!=base[n] or last>d['horizon_minutes']+1e-6:biz.append(['return_or_horizon',n])
        for a,q in assigned.items():
            p=passengers[a];first=selected[q['vehicle'],q['first_sequence']];last=selected[q['vehicle'],q['first_sequence']+q['segments']-1];prior=0 if q['first_sequence']==1 else selected[q['vehicle'],q['first_sequence']-1]['arrival']
            if first['origin']!=p['op_a'] or last['destination']!=p['dp_a'] or prior>p['dt_a']+1e-6 or first['departure']<p['dt_a']-1e-6 or first['departure']>min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])+1e-6:biz.append(['passenger_path_or_time',a])
            if q['segments']==2 and (not p['so_a'] or abs(last['departure']-first['arrival']-d['turnaround_minutes'])>1e-6):biz.append(['stopover',a])
        for tt in range(H+1):
            tm=tt*tick;pads={j:0 for j in V};air={}
            for n in N:
                ff=sorted([f for f in flights if f['vehicle']==n],key=lambda f:f['sequence']);flying=[f for f in ff if f['departure']+1e-7<tm<=f['arrival']+1e-7]
                if len(flying)>1:biz.append(['overlapping_flights',n,tm])
                if flying:
                    f=flying[0];key=f['origin'],f['destination'];air[key]=air.get(key,0)+1
                else:
                    completed=[f for f in ff if f['arrival']<tm-1e-7];loc=completed[-1]['destination'] if completed else base[n];pads[loc]+=1
            for j,num in pads.items():
                maxpad[str(j)]=max(maxpad[str(j)],num)
                if num>d['pad_capacity'][str(j)]:biz.append(['pad',j,tm,num])
            if air:maxcorr=max(maxcorr,max(air.values()))
            if any(v>d['corridor_capacity'] for v in air.values()):biz.append(['corridor',tm])
        obj=sum((p['fs'] if p['so_a'] else p['fd']) if a in assigned else -p['p_a'] for a,p in enumerate(passengers))-sum(C[f['origin'],f['destination']] for f in flights)
        out.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,flight_schedule=flights,passenger_assignments=assignments,unserved_passengers=[a for a in A if a not in assigned],validation={'passed':not errs and not biz and abs(obj-m.ObjVal)<1e-5,'max_residual':peak,'row_errors':errs[:20],'business_errors':biz[:30],'independent_objective':obj,'objective_error':abs(obj-m.ObjVal),'max_parked_by_node':maxpad,'max_corridor_occupancy':maxcorr,'all_original_requests_accounted_for':len(assigned)+len([a for a in A if a not in assigned])==len(passengers)})
        complete_check=_validation.audit_gurobi_model(m)
        out['validation']['coded_model']=complete_check
        out['validation']['passed']=out['validation']['passed'] and complete_check['passed']
        out['decision_values']={v.VarName:v.X for v in m.getVars()}
        if not out['validation']['passed']:out['status']='validation_failed'
        return out



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/04_sample_instance.json': (
        'c-qBROK;pZ5WWY<e;5eJZL8H|Wydjm2-+Oo7WLMbq7Z0_yGw+k6p~uU4gB9Tq_m<$$&a*$E?_So!*AxB7rEcwz5xgtS>JJ51s@>z^W!z#P<dnpg`46)%a${-'
        '4^~!AQLRwuo0;JBBaZ*-#sJakG>V5&(hdIZ7lL1(IN*uh{wVJD#RJ1A9Y&jBl=X1t>#<|n5J@VksT}jIo1C~QE<`wU>Vg=jPG^vq-EQ`Hvb0=+h^G+A6e95<'
        '^nbR36HS%QOWMqU(kakp3Y2+3UlvSBo;4-)5O(DZAoIwi(G+6i(^>Lq>VYI4Na9nGdWw;I#z%SLk<0zqS&1><-1A4$fqI(hg5u0q{N7ib`HDBb;`hGdji<OE'
        'P2P@926uTyzK)$0(7YHWMJJFm!Sp=rGlzTH?v5{IZM0zDv3V)Mo+y`5F&A~!a4hCBuj-QWyd-**FoD2D^`kB4NDr*wPoDFn8=@2y`>ve~@&hf`TO5RI7V%`Q'
        'tNtjQNKOhm^)|aAO~y;M>avMcrz@STsd{d}&QM6t!|b&7xO#?9yuc?};1fSbXtPKto)JnH2qjB|q8Xtic_pFfm4u$-lP&T|XM8qGe6m;ZF*z{s@sjb5D7u`s'
        'ktZqZR?}SZ+Ftv~(6c$)A9P+Zf!k`SZH@_^I_G4qZ=T*-GF$6gsJC{~;Wtu2<^JJ+>!!6@yh6^xGxIt3ZAjBFwV#<+<|lgB%r`pQ7NC-;a?jR7E!jV{7=>_@'
        'lYwT%=h0Ra#=}l41;MNk<!C=14w}p1o-n<*sVLDowscZ3{V=(8h{lK3!+6hKK#0Vuw#s`Uv*!#g4n*#0-cZ?VwAQAsM@!9`TIyGJX)CXE-Av?@SuZcgrv96|'
        '$)${xtgPi2&-t2FH0P{BcPd)cqO^5=7L6QAOB>@jisFmWeJ5!{n9T82f24wlV)Vekj?u~jT}JlPyX$PQ)Mb}T`3vVWR~T{T`;V!X@EqO9b_{RZnUagA&sw(q'
        'Ma^nqeu~@>GlK(BAZjoI(BjKu{b>tCl(4;u!Y~Wr=l*twTHv2#dnO2X;#YBmxv_$ZG(gbZN5a=#H(qyr%!(>N4=W5l6`DV+0Br$GD~D&GK-YG$%e56qstFTL'
        '21)Z$g|Iy^1@vpf8O9VGDYW4;YTB9i6NN4k);e%?1r;R%e{t<vehHtpSDD!lgP|k0-J2u$qti{%*$-&Qmlg@Fz&vGEfWa>$+2P!o)=}*`<oc9u>m8AF-C&Y%'
        '{Sd;9wP;K5w_y4KK^6WEL<8TgM)vjIG*#XYO~GKINrQEsq3|iIV`Go7HHw6+96IOrcVMF6Exx&caPCYr*OG#Ux60CpFHep#8-P`3VssqG#B4K5j#5KbAE>-%'
        'C|uGVX}MMjYFo!}dvl55z~EXlx~#HzT>xnr!ZlOsWTaKnNV=nvV(}<2g+|Lw_U_W@?p^+qYG{GkUVx$R5KUkN+#m2CDx~n+FK{H1QFOqyd4oc0$YN);(Z_yk'
        '5{49*dkE1O*9&Xypsz$VmHBQZF}b8L2239S&tT0#-_S8l(ck#cL<7DSw9zgNd)_vWT}p<5?Hh03Jbnj5mzv='
    ),
    'instances/I002/instance.json': (
        'c-pO5PjA~c6u%efcOV4x<|+~?S$2CWupYY&OV`UV2#iGA#AHb&r8HTa?><tJMM`{f)U`Pz=Hv6@`~S#azP@~ckXMW9u3%^H4f6hc_W|89anCb`ZnG21+k%%z'
        'Z`1L8d-qN8?1#m#dJzqaPkIp#ix1W!t16L8wf;*l(d7?9Vd(FB9{scRcl-YH-<ug@;0MIw+mi*paO+3gk#Xlo$r5Ae8$ROWC4oCXHVP&_*$#aAPtWX$Mp^c?'
        'r+YyfsulL5%}BtC5c+{3kU1fm62df?$_P6d#3zP8<{Z6@<U+um3`;2P6tiUDL667~dKnkLcw{bv%#9<1aTZ}_OEi}ebuuhXqd~^j5C#Y7^;7R-=D0ZWcXJo-'
        '=Pr)tE{>)ywq*1!-Wn}>7e_{D?_y&6E0`YJyV#O}hcNA@E>`I_cX2#*v2|?kVr&zlju6gW98FzJYyzGh8x4wumW$t+`uuuHc(1Bcs)dgw;N?9fuqaK>v-K^u'
        'f;LPxY0heWP-1U=?$}K^dxu=Dlf5AfhlV}jX|teJ;An*%tzsW9C>3t44lpPc&Xn3>N2%R2N<}M_3VgDp6tTA!lyW__eMTv=LMi2scqx8+KX_KF#L+7L?)VW$'
        'tDSxF)Kz;sw4diz^+`p3f~!K;RpHn;9IbYK@|;%02_Sw>E4;#0iGA`s)uU(Y&q;L>{0vu-MXm78PB=KLNci0axJs*F*;hNa0-XRRivhIm1sSc=)?AP7(ldR~'
        'tnrZ2-usW8moLk^`>`gxtm_iv_32y}tYLY2u5wnSIc=yl4@*U~E?3B^D`UAa!B`hf?>yc;JMpaeE?F}PHI<T;M<ymR#t=aR1sW*}L*?pN0TLS+E!J?cX|i&)'
        'I%peW)nwue@o96#q5!Z60~Xl>>FP)VY62KbR$TxF1&%?H>hi1XiB{TU&$6r2?3z7LfVQjbiPcSVok3)!L6bRnbrN2)C;=>r*QH$WBPmA!i*{3;m!~Mu@PJ8r'
        'Jw$*((T{{EghFJ`->Vb&ibVuSI=s#zyt*skl_5%|IxkP}Yi$nb3M5!pMUfx;+z62?22BS4l_DbH|88@btc}oWi-Kz*+ChyD$hl-?&H)xBb`{O$?j4m3p4#B2'
        '*|$a2HY}Az)yNUE(Z?42cxuu!FV(g*7Y+dB0B{Zf=>V_}0PO(q4gm20Fb@Fr0B{cg`2esF0Q~^)4*&rHFc1I*0dNoi37KOdCX+o@GI4waViMUelQ}Q~KqCM+'
        '0>C2xKmtG{07wGBBmhtXKqUZJ0>C8zU;;oU0B8chCID~(KqqtX#EMB)$p(l>F!eQdNyH^Zb5b9X840^2;*uO$*p-D{Rk14zyRwKYi@36gt15A2MXs#Kl@+<N'
        'qKm4th@2|H|E)@^g^jN*wcGIQA8RWxh+5N%lB%v)=GJ~Veo?*S(l3-Z;HG4>N!8PjX1sZ{?$N48Hw_by_TKmu)Ixd5&+R!K*t!fGTXA-x;>gmPiQ&vHb8&25'
        'Zld9JC7PwToAc6B{IaR)3ICcmVoh_~0xQ|4*jG4xHsk3toJ^Np|8c5G2%cBMKFtJ(pIKV)vx<RaSygubTp-)PiUP~Kt5X;R*angXt0@<0EvkD~(lWDwWm&Z%'
        'Q(mUW=^NOzDbuV?XEa?VH1=PxFXM48TUw;b@%+HmOWrwTzx>_K+5rUMRjL0)^Zr4FkC#W3vy7i<f%;*6BiQFwT}zPuibS-`(ff}`u!i!I<%pMPNLe3!;8JP<'
        'z0s(qf}WYmJc(M#&_{Y#F!C0u0y^?i$(I=|s6Z+MUsI8xN`0W60=nysC-~lYr)Ya1!TY1zLQGlyhz9jGNMjZoq#}_CdQj`}oZb%9&$pXP>~9WKu$x*%tY{v6'
        'bld6N>-a_ql}y~TFnF~=rgFnTnYux`PKS>=-&NFwmX*Yc`I2Ix)~D=htn-Mj3m<*@UHL03+FU!bD2$5wvL#Vnw6ZfJe2WgMb{p1hC`aZ}Nml2WZ|H5_8ONA5'
        'wmC8Jg)8Qq9cWuL606g0LiFkOEn=6*N~#0i%NzY`!ZsL#YQYXnFqO#?>8xjY6u+_pH@N(@tW~BQc!sq3MxqW(iN2iFFLfY8zx{&lso-6PXs}6VgVeoIxe)1&'
        'DV2saYYH9ATD!jNv>ng8BxK&|1gT1?V!)ddQr}SpfQFWgTJ7)hs1<m~Sgj)dP#0Xq`eJvhe1=TY`(9VXFJC<U2iUgEtN'
    ),
    'instances/I003/instance.json': (
        'c-qBTU2mK?6n(GM|6n2YZA$P51JgcL+CFx7we9w0wL%VfW~^m^+K?vO=D)8E3>a)?NEB&blK5h-?>*=G+MN7&{R#lD66I~qPTo7<{rTY&_{_u|PZ{`}9$D7p'
        'yf}E9cHYkqKh+!<^rK((i1dT6dJy)5PsSiEOOZ)6{!0(R`4<3@zl%2K0Sx`!t{eQlnN8gJ@i=kk!+2pH@gp=k#6FG|CWby7=k0ug79GZ0b0Q-BME$Fq?TK2Y'
        '_M@|VK>{^EKG_Tg)Ea`(faeA>HNYg8`hdL;JQ}nQWEx0oIA`yn-bXMR;M51|<1k(!Qv;s+z^xBsS=<L^yfVv$%zcpF2O14CALI;>9zS*%GYewm$8(6IImGcC'
        ';&=)%G7YFTL{o@~A5I}Q3}=X=Da6P$bTpAE#1jC6X<!}1#wxfEj9i5{o<eN+AiWQK3E~gq2K{lac(1Gys_enA2fVDaV8c?k7N~afXv}HNWSwNJ(vt(<@bGQ!'
        'V4vx5jhDM6AnXi}n}w*L6&13hB7U?G6^aJPhN#dyDl(4>?XE<Ht*8P!D!ho5YBF#h6`VyC#uiq)7r+WF2Nn7F8i89osNhOaWJOTHB7Zv{U84_&PcACFrl_zV'
        'E)`X5M>VG}!cRsjSQAxbE<KHEXQH@v1ETl^ifXqA6^yS3g<m2lXRjhlP;IXhi0!UGo=hNdl@(mZD!f+gabT6z87t$qlF}+^##`HMa-#RzS=hH|@8cJ<V|%xE'
        'L-bzS?#JO)cdBw$vn)B48OxK5*3>wq3uQF!e850pOma+N<cLhKV%{A)@-%;vubGF6O38`?6B8c;MJ|$D#j|kKT|Dd@h3(jHMt3r8vb3Yx>m2abkHWL@adROf'
        '=*S4UGBS_JiwC8n{2Yg+aa=kwf_6sO4^}0F9SH@lgzyE5CTFZ;mpjf`<D^|h5m86Pi!y{R<zpVt7fNpH$|qQrPY72ML{{b#Tqrp6WWP{v#_4`}2if(eyL|ZU'
        'f<x|t3zv6L?8?Y4xClR=AhNb61Zy*jra>>?D4y8mQ2al2x!nbdCby9b3E}4_q%cFzPiWyFBFhwQ*A*RhwQaI)8-@P!YmT^g5xhiExTY_}fnyiNs}kA<Mw^>m'
        'BW|f=?n{XCui4w8Y-*OsysYJ*jOkT#emK_2i5Kdz9PdvKDaj!wIpidVpyZI09HNp#R&oeS4r$3DE;-~Shrr~Jm>eRLLuPWQAP%X?AvQVWrnwq27P7|*CJqk{'
        'PLL@a%+)7{{^U@g92%5Eg>vXn4kgN=MLE<chaTlnq#T-*LzQyqQkOZ2=bTJ@&Go4ZoTR0!9gGB~yN;2W3EL(zH+786OvpB2+hqAdwl8FdifmuV_JwU<*!G3('
        'P_gZc*uIGEi`c%%In)^=$5QZr%fe`3#ut!R^YkC%Q82W3uWm#^RaY!B<N0ve@ziH&@}2V9`A{-iC+bU<ro4VIjuO?Q>zauN^V#ratDW+KpPEzBPiu>AXvOJ~'
        'iUUh3Ci*qIJ`s)|qN3(iDe9$9QR~B1&6jmqP3Eup<gI9CW?&TiR5yTA6#z}83OpUQd(+xYLh!5<=4vBB{KS%+pA-j@rDc(Im$JZMf$8HGZeb80Xh_L|Rg{aQ'
        '66GB$Xpx%gy(}A%DwOGA`bj_jn`LZRW7iljU62_6F`6UJWkd5s0nhiGW%eSw<#*d`drgCvh5k?2$9qK|FAgAMDL>I1bcgkgVBZ>bD*^fy322dlk6(abHRT1%'
        '053pavOf64rPL0(q(MamJuy{z5;T&5FZ4EN_&rb?=)eo*U#2vt0;mdnOGOGw^#^SO&|Pm>!S{wcMbqgb-XHBFz*OcBpbu{Yv;?yOiiuRvy&4beba{a8e7iYw'
        'f3v58-BgOPyngV(=Qidp#&^o8Wa5s&;LQe%I~N8j)eX@5wEt7ryJB5vUs0$gpGyqtc#3w9wTS3_;e)TgE4<RY$uy98K8C0-TM|@xBil6Kd$3n~w`T1F1!N|b'
        'XSL4whJMW3<QUV*)<-73b2T|*d)nl+L~6Ag2)=%P57?PmNj2e}zX9Kowmun93ASf~sY;eWS3S!}_{Jcvhy1OqRHf{B3UvCTM@>utz8}>OwIBn({Q~Z&;BAFy'
        '?MzpL)V)zb2z1AkDngppxhAvH&=+mA!+Pg}%o<%FWg!&@ygmZ;j@kgAZ^@w1cozp9z<tUp#rS=dbH(*J??zz;#-jJVb`!sT_4ps>un#-'
    ),
    'instances/I004/instance.json': (
        'c-pO5O^@3)5WNS;e;@?p=4iza+3VyKpgE>3x@j&&A#f$y7Ai{$C2e+_<iD4cWRVodwl?Wy*Bnv9H#3hz`uXe27YGHltnLeO4BnvN&vzftosbWCD$ree5Ls8`'
        '<vv*T^S-_NrsizN!LNG2#=$2&SdW7bdJqqTw5nv*sPSKVh)(|y!rPFpra=^LZim6&tNBD6Mw@BoHjK~AqsqlJP5C=FZxe1~d*NtvZs9mI6W8Hpdv4w~WYatn'
        'lJz)G{~IO;vQ-)QI@p6K!D@uVQ&7r4l!4j?stjaGkTS6T6>JQ#>jNjz+(29(xOb|OX$)*`i2GN_$v}Fi7BJF7x15p@X=DtnH>`~z?tM(qY46nXLC1VV#z0)B'
        'bVRx~h5_lR-~k)M$Hp*o%0{PaW1y~6Hs*8+Kc43_9>ce05I4AZ%*U-U4A6-le;?Q&JTg$b)Y|1{qSQzRHgRzzgM}g*Q_Ng4P`mb|_pzRnfx2WMCX#^+%s3s$'
        'u(1u;bxKC0*d;@3(?vU7+qI9};7(+qE*Y53ALa%(kil%$kqlOX*jP90lEDHtkb&BUfnm%g1GNp<P0&CFE4YCS7O;3sGPB6=&h*BwrzR3qb;73}+FP>0!YoVM'
        'TOzAT1qE+K(<Ygy`%;;<8GP<1V`JE58Z0q}VF8Q>!}rxsV8T{IbTR3EI|oJPpdt^{_6jKGfr@=ln-HHtMb>r_2UK*1irsps*cDWfhl+Tp=-KjNCyQ|Xd{AU_'
        '1r%M9s`zXH2@Y?sp`zGJRrG9Bk%ww~3Do-esk%ya9~Aaeg>6E+sMvK>o2`dxeFYU+kScn912UiL`056{$|}5o>XF@#Tu?M5*Y+RK6;AcDE?OzClg`{r?~@~c'
        ')L`PVO2PY&+V`mo1@{kA{({u%rt02$tP9bKEIC%0D3Xk~+&Z>PWwdU!$f|)!g^9@oW9l-yp9T-&kf+77yv{t-ylF(a7t--D)e7q2P#1^KmP@A#z$D;=u?lC~'
        'nhJPTN5IynyS^dbPlaPQ)Qblba5Molw2r4`@hB25iiZL5#85o;iFWZ!19lbA7p;?RQ9yLPFrWwshyVf63w*<~>YXDT6c5<|@kBo!4_#WI_yXgclk`GB6axi{'
        '78Qu7z8e2<L=h0t_Hsb$AFUAB68`53VW>jb-S+1X@CyNLwm?AZMHPy-ODjYcR)}6|at!JTcu|vExQ7-uIlQnZMD96r{@!q*$AL{7Kfh_u&f9z52>7%HKh55j'
        'Ro9B7DXO-y+DEV}^8KMrj(MpbH|EL#2uFZ)1c*m~d;|zcfP@5yNPvt42uXmH1c*t1oCF9;fTRS7N`R~c2upyp1c*z3yaWhLfW!odOn}S;2u*<01c*(5+yn?t'
        'bIHl<!a$Tl?w<fgQI{*O{sbscfCdGqP=F2vC{chG1*lPg9t9{;fF=c~Qh+W6C{uto1*lViJ_RULfJOzVRDezeC{=(~1*lbkUIi#tfMx}#R&(9TVpLi+Ex@P9'
        'WeV|4)HgBT6wgfqpJpcFo2YMMzR7b>eD}l;i1_Y_@1FSXsqdcp?x`OT_1#n7J@ef&-#zo)Ge02ayN`YMvF|?i-N(NB_!Q8LPlrn8|5l}S_)+t<ENJueAL~(M'
        '<lMHCC0FNZnOV=LJ92R3kI5IFx8TD@@HR<#&C|Snvc7z&)4gqle6pWSGJ<xRm-(?fCgZeze@usXdf;*|l3K`d&7mR3=DWUZ^SYAlxo`WPHlXG=ZB;w-pQkU>'
        'JhNl5Hmxh5VpqH&uDV0rA#;cQx#l$qDf6t7_Tr{;`B5ZAepJP2L|T>EaLbRZ@`$XzPU9#d_Kzr1)I66-EvpAn@-nr5RB5VCrYik>@5(9WR50hPIXKNN-unKF'
        'J((tNI$k8IBKa;CnZL;P{JVX$qq3A&rT)S7{iCXDUhYvQ()`E^G~EAgr1;#ai!RcyG>DfOdjAng(ek_$8OlpEaydjF@}|)ahM-Z+B|i#9$p&?eKp**iA?RDA'
        'cGf;GmH#H?1(!%s^EH<#s?-PG1JKQUS|JRkYic)WQo$enBP3MhPiTa<LRtu0AytV~@|_w_>kM(A;nHz)s{PH5OL0@HiWTisi0*pK1I9PXX(Qx=z|pG}GFuu)'
        'D%2Iy8+iPvH-f6V)V?;cntY-d)_BT(^Yt0g8zw}bepmTQi!RfNED8fr-`^Wl7hThbf#0H?+SIM+AE-oTjq<G4F>mO{c^{k*I@tCg<d<Ac&cu#)McWXy+6_jZ'
        '?%pDCs%*n`!3Td+eofiNU{Ec^PDr7c+#t<*k+JxdRk$(bubWyiWtXQ&hi^RU!j$OCLH$t+3iR7A=z+_;XNXoXH5(e;G*t?bZl#Sv$kVpa#jJJe%O35t-ieS|'
        'rwLM(jjBQ39*}xRZ2&a(YSig`mwOH1F%`9{_+wq<s@A8tJC!qJNFN6MCVu(i`+wdkWB>'
    ),
    'instances/I005/instance.json': (
        'c-pO4O>g5i5WO$3|A7#&H?Ja!mSt~F0h;5sMU&=I6apjBHc?s9l2kTnHvhdteUXwV$0+uah$9a9-pp|L<kycM5b`QfKIZJ?eL>!zH(${m6Hh#4=q^37tj>9H'
        '@K(*dA2&Z>&ZZmust2SSJm|r?8+^3}X<3R)!uT&eMEyU60)K~B{b20}ar^xDYBCS6eY_nehW>W5G%@zWVP51DvM?|3Lo&?U`rB@r{@2d+gaW*;t=$U}45QGG'
        'SA!wc#C>861Ps^@dIL^^u?ucoMl(pW#$X5=7i-b5*%sR~T9>FdkjBNDK^hlg8(O519>2BR*o<0aGtmwkvqw*DH>PH}^wc(EY8xMqsacEm)HY*k8?#GKZ8xT7'
        'ElN71JB!+lsj}BTzg}4-RIfE;+{;=^U|CdSiHH5bmQ%%~N-|by@7Omb<9(a1xX*OGo8t4@9Z1j`-c}2sf*GiA1`3-pnxYC#2nSSTf{JXWsKWI-sK^WzcA+9m'
        's6y))E})8|DJo3fK{ZbxnW5S)CJ;bHQ&8aq)CT_qP>uwymqQi!+jm1XM-~5!vReCi3DwRI-i=i}L$&KrS$#C6RZ^R);4wMTXT4a|ZQ$MBH^-zOK0XcTy;MJT'
        'NrOw|ROL*uEIE}K%ae>MYW1-KjMf!{tOyvAhQj1x@SfO_r}+gdO#CV;B`Xe0j68>QxXQ%Ue%uY{YzuNUAx9gs8j)?2rNdQIAh^9L?Ba6r2^@Sv2cJ>zI@`S*'
        '<?rZVRu6L!3TA}D*bgouL>z>$n-EzhWH-JugskRgb()JZ6m9(QvJ|;WjyM=?&y?J#X*ybgqj8=mG|$jF^5g$c$XRpib1AYL?zt4X7{wPcipZrY3NB}aml@g3'
        '`dp4;2cz9(MHkqNCOz<xO6KmH*3-mCl(k}s%u6MQ%Rz6J^TSakCtkp7Y1+F(gF95XLx($*xI>FO)VM>BI~2J?lRH$oLzhpLxv3M66-*pn9NeQZ(XmW-2z7^4'
        'cZhX|Tz3d|hh%q%c86?t2=}RUx45UJR1W6Bm}WRPk*TR=J~4%J)66lPJBD)*;oOnT9m(90^dKh8kEP)MmW5UNgC>Hvil_fruLAQCq-s%6I88-ny~l$isIBBX'
        '<;wX|GO7{~Xf);O#Xg3QR4FE2?017;(~I(gpXyW6O>0iq@MV`CsW`BtVxrr#DTgpJN=qnSl|n6Pt(h`|`BIhDX#TR2t7vB9wn}NNtnpaVhGQw;oTOQC3c<5d'
        '*vp$d@DodNeu7X-mX<~Hdk5JBR<N0F!gzy&ASBi&t6&x7BB@0A#0pxZ_Sd;AYmq`Q>0vBQ%^5UZ&D?6{>|rC4a5N1pmo?23h%euBkkzwIcFVpE+fI@5ve3U8'
        '-9AH>cyT}(OZkcBsO{xff_<yuu0q;HB3fkV_8tkQC@)xsc!9dg^wC!?rCy*VjVdbW2?W28sFn=f)5n~VYXs-yzzbMkrZlGlL7{!7B1I)U&<22RBEt^8H(WV&'
        'tM9!(npcPc^B2^?TOs`cu|klERM0()hkaTesBOzveeSRJRIsZGGM1|sAKf*WTZ~^|QOU#;!@;K&G6xg~Ky`)maqJ#-Swq%^UMr4Za$jOt<0+b>)I>y=zmFb%'
        'hj^uVo#{a4xq+x}V2P@{mJJPjjrMRv6>DBVATtRo!#>7Czvc}&#xz-VWa2xA$r;<zI#)7;-L5ctxVuKI&#a_6;q7`ud`;RqGN=-4&jf=?mPl7U%hu5+D{)=O'
        'Kg$X#WzSQj>6;aGVhZ&A2!CKhhJO16JyF4%3ejJFx*DWzfe=EZ8>0k-G*!7yW~D=4G-!wY`hv`AT_9y4AqQL?5%|CXKwalWwT?G@$^n4qlvR-N=PKur>z;QF'
        'F+-;4eXlvhA3wbP2MD8ts{'
    ),
    'instances/I006/instance.json': (
        'c-oy<OK;;g5WX+4|A7#&H?Ja+mLHo_faaLCXwqDYLSQ7?CMru>lFFmm{PzweS)wG$);5ROBxg9^H!~b^{Qmh9LS7;Br<5PPZ^--e<__I+`7C0N?&AYb%2Z@~'
        'Z&AtpxcLDx>t^t)8PI0%Xa>t>aAytTJeP@r@n2?$P9F$ipVlJgZ{>%${{Hu3AQ$+-x|Iw4)oMZxhkg*Yf|&Z7&4lFE?+hEQbt7j!YGF@mK>S|MdqIR@g#BRA'
        'P7p)g$K3>l3DWNC;V9^<;6}xgs8vqfJW{Dxo07_`r9vtd?32?3tyC<tv{JD)rIlGwG2@S#8^26#)!C@2ExRozsIB}>pIYeCJ~eC8nwq6T8gI}(wWZAj_cyJn'
        'fr>@#rpvSUQ-r;|h*+Dc)l5>)U~5L#Gb?}9O{Pq9rK5xwMjcyO<9#1)uuBXfOQJE+<krVx0u>&i3Pz|x+j0*SCanuwP-FmViHD$QZ~+vZ0Sa72r(6~IWQd9m'
        'P_0)(RD@nYMMkLT7?r=Cc2#%@R7ggk)<5m4aaIMk<sPW5zrB=G;mA>Va{*H@1Jimkr${i)sZpYj9EF3Qj-Df@$fTzL)kRk=x1;c#TxFH^m=#gk-A_-^k-Zwx'
        'u&HR??L(cz&G6~D#p=aYG~s4D7Ae;}iH>=~(<ot@S*10DN$cK27T*qd=M~z&th{G_5OF$Vhk;(fl;YW*%bsQ%4p-*7@?@eWo~??Gz&I+SRU7R&l@F4_s2UE-'
        'jUSxmJ{D&PVF#hWK`87)o-U}4lIkd`R#|oM!6QD9S?h2XAv%*#uN0px#*WJ8D9Bbxo)w{RJu^bYL5R8t`Rj8L3g_?%iG$C)jHBC`eC8gZpbvTS3OI9sLPvP;'
        'X5IlJGwB2~>8#Hjpx*6qt{^zVgM)c|pjr6e>E=8?<V<{e7ta|&%dI2d<^_nZ?20g`=TA&=_Z?t;8|cWq)I3sYu2p-{8Dpu~A9QpS87!;rs&e!JjwZ*^<~X_m'
        'N2}v#b{y@Fqv3J1JdUQv(e?}*pDs^4o^iQ<o5y`+n;rH+=eV!z7u2vDa`Z!vj>ypyIl3Z8Uo`BDEbeixw1au?d0I0cOwr*~&3rIL##19jGFBvG5M-=K$BJ~U'
        'NKYUJ%n!K~|K^#M`tAD;R<(%#v6h0a1=pp_7@VdovDVu%<-yA_dSOC47ZqnZg2yI{g?_V-;S<xE%Qt(ieSDftMJA5rF>1uBNQP|)4@~ZPRB+kYtdl(KUX4<V'
        'BA0sV-8gz>g1pjs(UYHkl@=_qaa*a>?}c#x#ZUUL_3BKIl2b~N<kH^0i-S1wC>2L=wc>G}C3V>hENAnidI{kmAWQ2P0m%y{WK_ufnP)7E?H@l>UdkAp$@cwc'
        'c6Zfw=d3%IU7g4F&qzbZ3RSW+0{@DgfEHn7WIL@}v2D5wk!R*-x!YHWlF0Tb;juWf6xFr-O7ia|+*Qb^D8#Y^-98}6H4_<6kjPMznLfG`N|_C6(x_mP9ie%V'
        '3YChZ2lkY5dX3<m>_rCqtC*!sB1p8aOvWgOFRTJ!ib!k0_u4C`ta}yjk7@~VVE%?0cnf5jp#_3S#FFh`+}f#mpt>wyonn8rW0GGL5V2Ih`RKmFTx0wOn<_4!'
        'IS#%oP<KFa08|&q9LMIXNo$C@G<&T>5I&_CHh8k?C{-RY>F=Y*-@#vTS|-MkY1%<FH?TrQTB?c$zD7GZqMBC=;K)S5&S0n0Fw3GM$GIV^4_v+o5Kj1xm8n()'
        'tX*OBcz=!fDYA;0fY<xA{_VonkU@pyJ1#k7vO*^7d9n<@Sb=L?{#6x_DLWA(L%-Y61SUf-2lxjDIr{Av^vtBFGQ@PTCL5F~f#5=93ZnvqEY_(BW?@{PRcKp#'
        'r-V#OlOTDfAO=Do5a_@GKuzUErSUhkr2ybH<^@FjwMYfT`oy~gpP?@4eXlyipFe&42mK(%8v'
    ),
    'instances/I007/instance.json': (
        'c-oy<QInfC5Pr{0{)2{@yg3|5V4stx%ruW_JH0e7oerY|+13;Tk>GOI<o<hCfRR9J$JduTv`DM{_FFCb{QdPSLV`xs_oX-n??~|Hhfm~As0Wz~a+e=O(Ur2='
        '2djSGj}Jd!&UzgDY6ff^d@+M`9DFi^WEkXitqKj}zs!)F{t*(VA-!EqBN}dp=f78riML_Ao#wG{yFN27W?{;#!)?gUdrVV1aT7-L%)}_%P&+XS)6?GO-!MB+'
        'Er9zz*n=pGVMN1I9AKbeh+PBg4Qp#i`XwifL7YW%A93%4xdztHSX;y3BRUyq@59-a_JJ|iFvJmCL(<Qf3~cnVwuX4VEgQi(OBQh?BbKc-#LF3UzHKssi_G|W'
        '$g%KJoVW?3{esOr#Vn-r6sOA+CvF0bk9C;NQ=D2KLyD7Sik)qT6gxiXh=k5lytalR#mqIt^KID(j?Pn@xcQ3a;F2*xixfNC4k-p7PKrO+Bl`VR@j=~W+%P<y'
        'fuI;H%(1k?99wK)EO{$*n-!ul(X-GV^x*5#!LBgTIfil5@vJ?s&P2t$sHhj!?L_f1C^+`pp9Qr^y`bWs1eJI}#eS;T*{G;J2vbya5mmBzaa2Bmkr!1IZq5XC'
        '>oWUw>2QeY<@7~Y&_~bK)HY0i#$G~~F;Vv7Joz!jYnP%qdx=Zz8TM|ysG>0{=cAJIChP1+^gcWCM>91YPj&F|vq2o4hW8IsMuWU3Gd+ENk4-6BQDn!u5M@^I'
        'mOIU~0;BVBCJrkWq=jHpoXo$N!Gk!+yu8BKVqL?v7S&#;*~*C+j2f&9o#{gtI}uViNH=l{+O_F=QN(7c?oVe()06Rebpa7W5K#n?+rut)u?v8lPUdtC1W@b&'
        'O4ru{N)SLXMiIM!Xx0IdQ-pNE%ZPl6Sb8lYtmq;Hk=r{jbx)*!A|3RlCCBKsc%myyj$SxJZs)yFaS8SDP<9=jIQ;+gU~pzF`(o3+RB*Qlpy;Y2#MWUn0a`S`'
        'd#(lEG@Yl#8dZ0#$aGn^+BtT?u9W*jn;m5ZueI&+h%P~t38GC9b%N*<M4=!W1yL!8PC=9kqE!&Jg6I`Qu^^fSQ7wpWL6i%kU6$&_mTw>`q4rM*C&@h9b18#}'
        '8AQ$?f(DT^h^Rqi4I*q1X@iIxMBX3*2a!04$U$TdB6JX`gNU7_+;KR`YuzG@L@vyMk%fu*retXv7+IL8Z(_d5^F@7M)DM;VzNqhu`M#L%i}|54-&f-MN_=05'
        '?<+Zlx?to`EBS9-IW26u;=<cj=KnaaBCCPhPE{PbVpTZr<7pvWp0jUUw&+VOc$>j}o9D89a@*-WZ(E_B+;`Lc+c=e#Ja)%yoYoicB>nRPS9_5)LXCU&J%^_D'
        'x~y8+)T%vqVfL=qFkiQIGn;?S#k}E#i@+)NxnzpxT7}Nl5StH8CHSXFDOuFY-OUmtk0LAO5jfByud8DCEJh9sqUgWWaTE=gnelfCB^oYO)~NbHRJ_XFpMrGV'
        'sT{J*_jBQ4yP)l1_Umo?M{IAbak|X7)EzG~NW9!hkWbzw+w*ICw4?Hpb!C26{rCv<$!bpuk;@}5$?&nhQQ~U{cM)QiXu_+4eEdw5Xt}IJL1ab7k`2ixskL!1'
        'fF=!B{0PEMY0_yyKJ)uhu=fNG&|X&HU+28!ia-Uv<tisNJn%jM)Agnu!eF{nbc1>e{^(y30mz@o7~YB)p|~QzM6UP_#?w9n4l;b-Zcg0a?6?v)4KP-=Pa(PM'
        'V;*9B2Trw64<e4<tcX3iaRg9T#GKRd(bPMzu8glu3X@MI7Mpmg{*3h*G3O#AUw(&t<z-ixM3$uu(Oj`KY06IbFyi-Q2WPhx{R>EBp}{lkV^^5hvIi%G0oxvg'
        '`X*s=A$GhgTTNlNo0xpLdr!oPS<MaMgTE=imbMWLX_VLrC7_ZuF;y>$Bz@x$H>UipZlF?jGA9PU^=OEx$hQOhfei)u?HBUEmFz3TD11{5+Vn<9Au%0OLxenU'
        'OG9R3QeXAaPWzn-vgk~K)RhJfWP2d61`YrjTQccPzCox%0FSw7fbqwsl)&`~cLzBmw&=s4Kg6$JJ^u&OJ^^('
    ),
    'instances/I008/instance.json': (
        'c-pO3OK;>h48AY0|A8>Dw^_&Xj3=ATDL`{fTQq4dMPVp5XGW-BE6I5@oBzI){E|INngV;tSQI6GBtMeM^T!VWK_lzC0?Xhl1b<#!!8OWzks(}X2h7_-RQq6M'
        '^}b(xC!KY__|+`pesSyWTse!Zu4S%h{g+w7@B<KsXKXbr&O+9G{=HhLu_WBYqaNFY>{ZQ8xZRAJU&8HauV{Wc?LcZm^4!UTC}qZj@N_i_Vk=k=0+vQ|4Q4f1'
        'I3N$=USmB8Sf^puFP&99GD=R(jc!~U(OiS|u;RH<=SbXp5<5mOrkFnuK?&+6<s^^BFa>!hi5-dVB%vcKxJISZ92?^t1$x^0wmiSfP4?H5ptG=!I>F28-JsYJ'
        's7=UT19ciEOHgb9YQvVG*ybmI+K!1h0+obc{tHx+EJ4KsD2KQiZ_?Jd&@J!Ml0O>NB<v6dmp3-X!}9Ka1RrGPvyTqdW7!m_F;B}n$0E(S<_<k85<1liP5>t0'
        '@w@_qdpwA&c=g;uyWvV<wMRMAA0zLJy^p7UroPEl4_iHabr|c)RJ}-_IjU^B!qa3BzO4SIL(Jol%knpQ?je<j>kivJ4n;=}5sQAZLvDq<StD;alqAOv#hZ6!'
        'Xv4yIa%e%vJFd`A+-RXG>sDi`idw62z8MpR*dKISii)<?R7;)-<C!s@DdU+lo=LNuHB+hrtWfTsJV>UY;u$=i(c>9Dp7FCBKn{|uR@#Fja(i`$V<zfwEJR0I'
        '@v&AsT))6^sHOO~uAC%|t&(=N$o_G*qG`PAR#u$yUggd{8xK+wP9M0?-c5yEr_{H3CiK(Tx-H|hM)~CKjeXo)Dk@R7W!kIRxF%yj4_xjsZBX_$Edk<WYQ<8E'
        'rk47h&DiQIT{koR_^4&)E?Os@^U=@dOUvOSMo200TDtd5;T9#Pg(xYa3bVSh56AU3a$<_67qBghqIm1Pb|f}j$dq2P_gL{NbDvzQZe>O><NNuDng+wf<f#>%'
        'IgifiGg-z@sFoKgg;DGT4b>wfXRn{N-uClY)RlRDUp`VY=)ny+W}@T;bj{^N;<uJsCYU1%c$LHD4M@~nRG5RPpeJAmS3)UsLFY6yT=J5}y;RUDgd0u|{q;Fe'
        'IqXG6_p6K-TmtdwGnX0E^ua9vQ@NvsFc^Da+s*ml54#0Oo<BhkZw2Q0umZ|NCi#xmqn*wV=sMHMko%Jzmw3`p#tQuu!nMWRVf;#$D*8tRS@dZIQysF1TwQ^w'
        'y8hF!m$EL+U8e~t4-{htPh~5{M#Qi@gxlXKURlxRCXhujK{SIvK~uEKy1~w2N0q42Zcrd|MK_b3>4e!9);UDutUjQ85Tu;rj<<zYF<CodaC?0YIAm6Flko1o'
        'F}_pUdS{@KxI>A=WCe!xm~WC#PU8BIe^w1KWhXK)?oT(G#8mKbpg&{~;kRGlo=agFV%~j*4a#&n3L%*OrwAd>bYYU&n9x@i?PzZxWZoKr)Rm$f2z>xLLj?eR'
        'gN4?_n;v%r;4#C7GXB^Uf^t3h-BQe8B7GRxBL4W{<p&YTS+f'
    ),
    'instances/I009/instance.json': (
        'c-qBROK;pZ5WWY<e;5eJZ6k}6ch?)A4Ae)rMV<Om6ap>H?h@5X3Q74<$NxP;>cy3`MuG;Y4_<LN<b3lUzPx`25LBwX&+!m^g5b}q8@NUFAX9|fbdOn`%VHNS'
        '9N*Wguf%iSE`GHO-Y)L!B5oHq-Xbkam1$c4WtY(X05BG=n$z|#4mZu`--|KdCX89n$1cM2ixZs0cs?-3Az!zQ_NU<vlp!cD4LyhwW`TzBq9<@7uyE56SP~s`'
        'Fvr2e4tc;Ghj)a#ONqm-UmK}75xNRj$3o+=P>-V#dLAy1g~nr{#Ni3O8jSwZStTf|L=Zjd?G$7Ug?kj^DCeQal?#K~BpFs#+d*C0`r^3bfw0YJec>H$B(POO'
        'cwL+T#U`Ml8BnX!p!gURAAwqL#-O?w`A?uOde2Nit-^~Rw-o0;0Tc__DNxZA6dQqx*JDs|)PnM|DHT;x4<+F~Ify5Vf7ymkaQ)ex?3VWrJ=7qzpRM7jN*t;j'
        '4Q9!q%rH+fVT6}61rfa(0-m}9aDH4Cf(P8oG(UN6#9axkvDl$H;_od#mpXIFGoL<hCeTb^%!G!QMm|lKQ&3y0!itRE(OwsC=)-38iDva#y`>MI>cc1ctT$7A'
        '_<BYkHqmFf3HkD;D&%MFn|b?#4&wa(agd+zZ>IcA($A#5m-yeM4_}At!9k<!x)&Pf^Dr85s<Jki=)5%Avv{!0<!*11gDhxU52azIi_i4&nNB{_%V)azxStQM'
        '3a~)6d!9kE@>|rnxzDusnFc@8;>S(iLz0%-%;1Rp>lz$Kqz1=`G~wb?F5X=~!m%%v{I@JTC-s$|c8yH`@wTEqS_4z7LXh8!%-d)ELFy^VqmX8HQ=>2mwIPv8'
        '^W1kL7jed*diMAFwq!4rg*?=Uq-Ap+?#HWiFVqf`3RNr9#ROjtokba0mCAf)Z*lzEl+_VGpLC$iN9(!sc#>hqOBd;rh)_yqrSk6^%q<U?<nllk)tHuro6h4^'
        '<k=K6R|8oTHS<wBQ7Wv2R0%y79<UHa>W{U$tW`=j6T9P%J4E?VT82_IL^tzB_vP4rQr99+$c%C;X-1d`*_=M>v~9-=Sr+z<bNxilpjQoKn9765p(!qB3cu7;'
        'GQl3vAc_pGKZ8OeWPusT0@?r!;YMn0FKCp8N+@xl=|yR%HNs~>uc`PFC>?gPp!;<ya-o3Y>7!67l=LAS0GqkJgfQr9VBL%@!5?l5kTidW7TyBvG_(NnM5@G='
        '*1eoY4`?dWS?Bw+tx$MYk;iiL9Kx-`++h4fmuh<LA&WjNV8}xjk*W)@S=WBr=q0Z!d)InN%w32vi>GiI<1AvMJcPU7$zEw*XV#E;K0vgMKtq+++Nr@VVN024'
        '&~1<*Gfg*>oZ*DsmQFcDtE}0hdX&VR;a1eS(VV26F}S<E1nfMkg>`syUvJ;RZLKm;Dcqt$iewEo>M=WCe()UEn*5`#C{ngE1*`sWqjgLHk9+z@0ug@u1s;Tw'
        'E<)@WYokHiN=GIHTmLj66sgIrGb?NQ!lCWubpe^xHbBZklMkfX1D&A+fVRLwZS767Dgk&(u_BK@Rk<WzcY4=kGZ=zC3|tbwfA{(gdw`rp'
    ),
    'instances/I010/instance.json': (
        'c-pO3O>f*b5WNS;e;5eJZ6k}Kw2tGGf%@pSs8e5xLZBt?E>W$dkd$LL@qf=yU!)|iZJ@pEio==VyqQN1`ThMnfS{4}eaVl(X9)hhx`A6RA4JaKHb3y9Ek(5t'
        'Hl5y&s~@OChrzFA5D$YpGf0NPjiZ*=wJa2l|1v`u{{Z6fV!Ig!Bo1lZ5B}aP6lq8=tYQ+z=?O)2LafX4aC>oDk*3xq2`L>k&0nt`NR2^%@8v<15gd^)+DwAj'
        'pbv=^&`x6vH6U3uHz9*bYy}IGxHEB_#@(`xNj#WLPU*19g%yycAnr}f__@c%Ux$_~q0#WuE6|cKnL~3-dT7ZKnqx9TOXtuWA3e00pof+^(5@`izK<0S>Lz0-'
        'kEWUjMK2+aME4RpWgCSh(_HDS;Ekz696BDpE*<O&9B&=tVTq&{Ja7I>RK#6+9#u5uaEgj9qDqowRPpwesK_cR>Wk`yT&1r?MORUg^C2o{ALgvdT6?(MXGivE'
        '7D$JT1lM1TuV@_JKTJ6da`QO^f+x|jDY@oFcB~6tW(CvC*#{L0opTDDy4YM;xO9HD1P}Zm^75pIg?7V~;?<tZnf_D+A31#VI6>PNiR+=RhrAAbU74!aQSA(d'
        'WE-ZV?0NHl03!34PjlYGFAwh>=D!ILrTvNdDj?zkME!tXtWf$EK-2?>oO=L~6(HO&wn7U!-ZRDh#Ell3vTilcR9S1~1Q_f}u|MeSC@P#*c2{}&i>G;d+NY<>'
        'cv`5ZiF(?or;&PEsi&EG+Uc^PT5<%u;&T7=Htfk7yX|W)VNcw{o~#X*eb&=yJ-yb`Z9V;V*>N50d9AbudE~CpBVUN<Qq&_~h~l+qWf-pw<8=`6+K{dd>DrKv'
        'K`f9TYAOD$D~I}1E5cbV@_(GE$liZ+D=UV(sVba#G8tl%%f2z8y_1SFonc>OxzJBjYwY&1)?7Zhb5ox*PDLe-?J*nFx*aiHxAFs%d!9914r_LWj#Jy<q!vvr'
        '^&4AUr>}I~%=Aw;(1sOm+zyqdXGUN8`7oZ}RXSd;$SI{LYU#SSbr46MmEwr0Ry?n(?yW+%k&|q0PF}JlQ51i2Zkm!eOvnr$PY=9eRqkG@Ro%)Qlgak;8-epY'
        'nZE4ya-TW&GhHTDsFsx(=2z?l-ey*dT%5M;&<+<NQCH^0cm0S}!Z#iiJQqh+LVuQ@N&dCP1_j1M0jmnQ{sNL~CMsTls9<1b2sc70<Ddr(4U_DM_bjQPRUE!B'
        'd|T2>z<sh875Y~>E13i&+D9gHsPTh!0hmK%S|JRkmecmvs^E`q3OFKvf+4&On0wm>uoAgsI~-5z^f;hDme0o8pY53BXAM@Y)K4MYb}{!cenzJX-@cqgA2wh&'
        'D2Wj22F!LGJ`Jt0>eBc+Pf>ZK7%}lw-B#){V(1^j-S3#Myle}T$g;E{n!c-`DO=USAeXSiEvk7pfr%^>dd79Eg_#x|IL-}Nec<w&K;?q(SX*ip<7#IF?rtxE'
        'kCj!-6ukF0<=2*N00WKWJ1#jgS%G0aFOu|wQ@A1JA60`)*@+wseCyE^rh;z={J{k|{PqhxFey5Qm<zXIgEB`TrVz}*s4zm7>(UgnF{!V*Xs7i?LKdwdNL?wc'
        'fzSs)8{7aeoV?JQeB)gj19;4NgB5>lN`bW=akrQ=u%r)zZWF(M_xux9N4k^'
    ),
    'solutions/I001/01_04_sample_instance.json': (
        'c-qa}O^@5g9mnx|fV>AoXUFC|&-B(~fELZ6x2!=><Y<?PR#GU+@g~Tj?WI8<P$1VJXq!VXMT?$;wr?hh^D;Ul^+4@P`Z{TY#t*v&e;jJ&!{Lww{NE2>f9=tu'
        '$+|7t&3f{qN0Xnu_47A>`s1HW9{1aq(|2Oo*3V=9yqIrd+TjhSp9q_N`C*S~T(|jjxmi>v!u4{#Y3t=8FVhZf+CdE4>&0r*=Br}8j*IKq>|-^KpU0cJoX34A'
        'w_R%L>v~bl^Ywh$=C{R*L$qp^&tsJrLy!A>*R$;&x63MSTi!ctTbJ+VxAkJv#?B#ovhC_^y~?kPRlg}4HqGYs^-Y_v%bQqj<{ir0-S$V1J{-QKUABGiT0P!x'
        'T*vn|aZ$#-L%($x&+(pBLQP}r=#F=;;;LxcP17G^*P%Wsnx;<Ys2kAH_PB`6^<CO*4%?<h+s5WDpT^m;Nx(Nna~&VF+;2YGx@%j^(zkq|=sIJbWWzomJ^r>B'
        '@&txBhmoDeP-igocgE;O^j$HsSHTe9+su$>Fw_rsW{B@?X6Q2*=Knl1x^K_6>(+iDO#i5_7q@ZIu1_s1`yG#md-4LC)lFKNPtUA+k$QC-tGZ~rWU-mg$Nty5'
        '4v2?+-7MCz=~mf&Uq(IMeS{n}NZNI^J4f503<K%b<+j<xZKFwA%kw6#>uS@Vpxsy|&GP*`HqCPQq-VR$)6KeG#P#}ARxi>Ni0R9s&G+}Phc~FBJ6wO5qx0DJ'
        'D9xmI({QJE`6Ass4r54hc05JJF|zEAbv*O?1D4A)2dib1FUxYXDi-D4sNJNP&-48)uIbL+x?QJRT7SDr{h0NA9J7_FTUFlQ*^YX5%DCVCb~TS}?2eQlw>{pm'
        'jW6=_`Q7Ex&7gd^yQbY{#e6;5FTPkM!9Ll4cz@oTx|q)UyQx<C@hF<7^Hy}j@G2Yy?`?{zNpqz<n#w7-?yk?HSusr2<@$hpVD7KVSibuM>r=J7E$Z|v)OD@D'
        'x}@>r^RigCP1>Q&+q>2Fv1k420~n5e|FHK*cA{JDa-PPqT_fTfnK@o3x@GCYF5QfNUN7hSRd~D#&Wd`T=2t)B{R7v%Jgw44*Y2>!Y*wpfGfb*+avR&5Ww&wC'
        '#BL&Qx=Z39moAh=l@Ai@$!PH!hMVpSWxej6NBgJQ5$^7pF3UywoxWz>wJi=S!Gl~JuM`h*3Aut?LvA3qkUPjd<l%BIGRVPCfS&+A0e%Af1o#Q?6W}MnPlBHW'
        'KM8&k{3Q5E@RQ&t!B2vp1V06S3j7rKDezO^r@&8vp8`JxehU0F_-XLd;HSY)gP#UJ4SpK@H27)oGvH^y&w!r+KLdUS{0#UR@H60Nz|Vr81wRXZ7W^#uS@5&q'
        'XTi^cp9Mb$eh&N`_&M-%;OD^4fu93E2YwFxJotI=^Wf*f&x4-_KM#H${5<%1@C)D<z%PJb0KWi!0sI2^1@H^t7cTqB?3|w*y`MbH`?l$?I`jT=$OW{QkSoYF'
        '<OXsJxr5w89xmqsd<FOk@Dt!Cz)ygm06zhK0{jH{N$`{4C&5pGp9DV%eiHm7_(|}S;HSV(fu90D1%3+r6!<CdQ{bn-Pl2BXKMj5w{51G!@YCR@!B2yq20smc'
        '2K)^88SpdUXTZ;Zp8-Dueg^yu_*w9?;Ag?lf}aIH3w{>-EcjXQv*72z&w-x<KL>se{2cf>@N?kjz|Vo72R{#f9{fD`dGPb#=fTf|p9en=egXUf_yzC_;1|Fz'
        'fL{Q=0Db}d!eu{w=KVw-y`P+W{}E^3Zw|SDTtcoO*N_{?E#wYz4|%wp3-A-*C%{jDp8!7reggai_zCb6;3vUPf}aFG34Rj%B=|}2li(-8PlBHUKLvgY{1o^p'
        '@KfNYz)yjn0zU<Q8vHc)Y4FqFr@>Eyp9Vh-ej5BV_!;ms;Ag<kfS&<B1AYel4EP!FGvH^z&w`%?KMQ^q{4Drc@U!4&!Ow!913w3T4*VSWIq-Af=fKZ_p94P!'
        'ejfZh_<8X2;OD{5gP#XK4}Ko}Jop9h3*Z;PFMwYFzW{y#`~vs|@C%py<k|oKB`?08i0vK<a{;-8TtTiOH;`M%9poPJa5)#?C%{jDp8!7reggai_zCb6;3vRO'
        'f}aFG34Rj%B=|}2li(-8PlBHWKLvgY{1o^p@KfNYz)yjn0zU<Q3j8$qY4FqFr@>Eyp9Vh-ej5BV_-XJn;Ag<kfS&<B1AYel4EP!FGvH^y&w`%?KMQ^q{4Drc'
        '@U!4&!Ow!91wRLV4*VSWIq-Af=fKZ_p94P!eh&OR_<8X2;OD{5gP#XK4}Ko}JotI=3*Z;PFMwYFzW{y#`~vs|@C)D<F8k>-?=SM)`^mO0^6l(#_Uv3D&Lm=J'
        'lirz5Wqm7kDw9JyeLCygnQ^wS>O9fQaVE}Y+n$Q-Oe!9X<B)E9tInn3!C1C6pu676laV+V?fPm?MdDl}cOyI%iTlw|ySn?RQ-L@g$a5{^L;bpm<?v>GZ%&R9'
        'ak7ovwmF?_+l<P)MkRFHD#xzYtJ#bzPlul^u)Zl||A;avWaVc%PK#J&E*d$j>{M1EvokGyRs`i@l)f^;hY+Ml59Yp%GOe#^39?d@lU>ica>>JCeVJk_({qxM'
        'uGHz+K{#P6Q%)<P{VW|umoB(MndwxCLQT!A5<Z%#b=6eF{bAS3`SaL}j$B1I6`7Qk_T6`#ZdFBAq~nP6P+fXi#`N+wO*inu%3!06u1FgTk@CvS+@Zrwd|t=*'
        'M@J5&F&#!V%god#6XBhk+A0)QXCn2o%o0J=-urau)Jtz<X;XK6m=z|5$+#l*aNI*h>ev7H<u`x%{L3#sfBDB>TwQ(h?>~I=r{BK({olX(^RKS1zWV1UUw!<$'
        'mmmN7>relBb@f&ztVkRG_Su*J`pwYn>MAq&R-;MRU785hlhxh-lH|Yd;%EjQ>Ylf~EcGlpGs~hcvss*4Db*}YV<n_^(%K?(s){=EZd$k^i&>#d6QfU$TF%Lk'
        'UU=`-61Vkj%;)uO-Bo#~53ag;#`NI3zgF6tCKmnHU6Jx+kxuw>m0H#x^j*uBO<pXD`CVI=d3+Je&9;nlTwpxg%;$MGy~}07FRo)gOr35}W3Q)2*Wa+~lXuqX'
        'c!!B`*rBfpJy{1H=fx^*9gRvnaXMtirQ2TcQpjvyzJ0xEmeYEuU_MmVzP&r2<J#F>mGk7SbmH=UP^+7}bzK%|be&~<u__i_dFbS*p11$eD1D{$QMvc|A8)d+'
        ')qPm_ez7$BTa{;jn-c8{W!g|xe6ck8VtMq166sTA(#JK)=S#SM!2P{g-u=oY-mfyibEV$r%e_x@_k2zFE0%s^`S+`ofL|yBzg!CbUCY7mOH3~Qc!=TDFVcE+'
        'vuqFR-ODdN`TDa@pT3!8;^}sprfaXhO)E*-)USC@u0Pm+;zz?jo{b+BMswk|Sgq>Cb)HttdRFh(h5o_j_1Ds${{T)OG#d'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-noF3s93+7ROoHZ97|7$3_t-2I($QRzMR!M3j)3&D20J;*x2L7&a0>`9MXA_yCk~Ruid@ATWR*0z(Nw3Q7SL%F_{Qj8KC?UK$AxE%It05JF5s_8z;nt+kyq'
        'cXH<cJNJLjz2}Sbx%b|al?}!$u^jpwKM=m3zhMK_GbSPKpw)Sm=8G`h3fYkU%)oy;CU(w;PUw4gFT3<`yVstQ?Zr3F>Id-HfV~g=6n6hUz3}|>#-&t4#};F+'
        'h)*tL_?|S5bTP=yrtx0UQbtqi%hA>xzLTc;*uvOMT+n*U%jsTcMvA3X7I!gj_<3bcDp}UrE?(3wj3_LIp@sIDCk;WZog4g|$(5qAa6yQposiQi4DbCqVl(Ds'
        'zr%KoFtGK^P|u+V`!7kN>}paq=?)4dieVI56ib#bS^fcvk5JH-)3SaHla3_}{=;CujxQ{v%%Y6n4GNPZBy7AKVrY*dugZ6hXimdV=9@YQVZwTwM2B(Oqo}Lx'
        'J9COWk+3CotH;}Pp^dGBBMpm;zSo&v<iceBBrNQsy{U5?2pSd@eZMoS$c@PrN`EQH8GY@)&_iiABBSM<8AYzlKw-9x$8Urlm!G8UA`j+n;Vqj34v%R!qN3a1'
        'CVbbnmigquva{Mfk-j@tJm2-W`EtRAmzs6Wrm*Y7Ed2hh;~2-mTYTMZ;(IC<HQ+0iPUgv!S*K?Ei0VTHt`k9A%7dD{W}MyX!dY3wBY5|j#1*tuXgRer2_9Nk'
        '&{DN?38xM&5z_JZk~Fz*Fric*y+qkI>yHb(#95TRka(j+2#Jq4gCd<>iwm}*<Srz1afVb|J0nRm`?3l9&SFX0U+8Qi7ZO`Kfl<F?Wl}z!i&nOsCv%9ths6OT'
        'W)g<SEMET_qn03c3s^2<Azj6Rq=clyxFAUE$*~!KSd#WJy&j{Mv2rMzbT5>TPDHNeRDiq-$yMdDbc#@CuWYL(Gl|@u2!GO(BpY176T5IKCa99M<8&crtFG`T'
        'StlboT<pf#K1nS}yFiy>)M{B4<<t3GWm^ZCOZ4?euu071?YIC(MO|xlDzOvRuAK8zRg$!u^lXe;E6bqF&xa`62FZa$h$<q0l$q>~3lhYr=m%8PO}~YC6g~<d'
        'H6-uH1;@l59CuAsN!l2atD0oll)L&qW!p>gZX#D55lAv7la*~&g(B<#Kl)$Xh;51*yMj>%^WG$V-aq4)X=Yy#TH2gFp~dEM3GJr25JJ0ou8+`enOig*;i;~U'
        'nvGL+b-@bbyQ=v3(gOYZx{={vI+M7w@2;|KNudkJecItyi5p5T|C~I_(`8Ydua#n9yla7(iXJYJQd^*W){0dA^&HG_xJe?fop9y&{bxNcIHky-*e$rfN~BuR'
        'YBXCv^aO)7kmO-ixA$ctz8~B<AP11%PuT?36m(X<q|C6<>op5R><BPVU?s?)0St1G!6X!gy(;4BSvMqQ#*LvMF_DzukM{iy_Q8#O;9wEjH=2(2IlV4ocTKYv'
        'ft3QwLhK4K?kk22c7OpqfDas;14S9qv7mHdp1@oY`$qDbAp;&5z-1Gl^Mg?2!D)B)&qhoIZ1)=s86fj!=(Q4>nt&F!NO0rqRA*M>w#r$%g4ET;z2=7Ly0iL3'
        'i>I&W!NG~euwy*c?N?&msY>I~q4;=fzFu=@WcZ!tAJk`L-`b`;ZFygO?!$%p)Rp9w-qZizxK83`N`D8Af>Ztq3EZ0fM+uuT3w^DFF4-t4m;5%7E5vTN);f|+'
        'nEre@Lwb&N&%f*2jgb=h(o4AVS?N6t*G5DVn8Am}Axx_;!<@TeH-Vn*Gx!){(9`h42*NqwAHd+OdSEc;@gEsF2c9hvI)jhF3k-x<B4Y@8h=qaM0(1G9Ro(7|'
        'dpd#v3^f)8$H5&>?tz1Q;eNy$3>m<{Z-PNK6v0qKm6+K?2j=<~h74e+vC!QCD1xEhEWr)&7vIjNps6F!@K&%|g{ssr|2XvTW~^FHI3f@`WDwDklDqFX7Zx%a'
        'O(Om(&BaQe$EC%CFFvs>TGkFU29v#OHs?2;yjGw8T<)%J3~k8o9-Gva>z?$F3I-Tv^Ne9cp$N*+jFk774U@z9PNg-qnkdyGHku#KJF%>1Y<kLgTpQJQR2V;V'
        '=2&-a%L&uM%$R}it=TtFF?@K%%5vXbPaE^hQ(x`)EWRpcO?ji?ep8sP>l0pu-%;(;rDBCz{n0o59W@u|%`rVKaoX|3`To0=vtI?bSf)*LPc6+XIsZexZcMQ)'
        'B}Q9LGaJ{co0Z>PeZcaroYTdnE_Sv2$;!%Nv9@ZL9=^RU!piD@hAM__'
    ),
    'solutions/I002/02_instance.json': (
        'c-qz6%Wfn2d4}=50pG(w>mHfk`+onbVs=>?NDwcwa}S6TSyIzOks2P_-8N>CWD_F?1n|}{l6a9#kRWR#$<5dvUq*_g4wRbYGY1dg<lu2wB_3WCsYf06@2B7W'
        '&PN|ztk&&%v%2_`k1qb=2Y>nfKmXG|yLh#`eR1`pZoHnp?M83g*{17H$haKrk6m@E_2_D`nNObGyjsjQ>*-=X8uy3R{UPmdpU&?#>(O1iT6OcAZuxk4czF12'
        '_hvetb&m)0{%I_yH`94L8?9!G_2{;J*B>hTLwC!?+io&y_s?>7{NXv>Kk)5h(%paMi>I`njz1mUPUo9-w|(t{%eeoF>D}n2z1!V%|EjKM)0;Qz(Q5prn`~y='
        'A%3{M{iBb5y8lOi%KdZSe$}hT8&}<Dn{Gbd-WpH0?qARIGbjC={cGG#*B|iVfxC9O-Yj?b(Oe#UNxNK5`|r#4_Tk~}-Mm}gyx-n@S)OjaYS-&-`F?cOT`!jX'
        '#BbW=&GtT34!`#C=E32u4`16}_x~8}$Jl<UFU$U%&tHAjIdo(WpPFNEd=3qd&*8y0n8Sx>eYH7sIp8_sn_nGq;_A?)28aI@N3WH<tWKTvI8|OY-|m$&xYXC3'
        '>e!VNU-im)_5z>AQT<{<f9-MlSNJu@iE^1dj=sI?=)^ctAHJkNvTH@(-nCL+R$t*$=8xm*@Hf9YbmHpp<?zJk%JAri?(p0G85Cc4j$>DczWUX1@)P6WbEWwb'
        'pDSN(DqqIeohlyRNZWsWa$iu7N!I_H>CODMo3B^L0_X9>=VKiGxW1k)`#L;6^>p4ptJ`ieZP(i)^UZ8__}#gAcmgNCt%pw}UY-ALfAB=&TY4h->U{eAA)m;>'
        'cW*Oab<1r5KR%a(@7=@b4|_a>&BMo8egDtq;12uibvk*t=I>wX{)KLvdcE9q_g{3;clc=8t)`RB{^Rhn6xHFXZkoZM45Iru9v<*wx%ly@TP_#-XZOj&%~zY%'
        'bl$C2$Bs?s{oAbT|7E@&J^mhY_^ZaV-%oaT@a%oCdw%`<^wWNvtM{XM|7*b0E9wsqo`2Kg`9-Sd-yuK$KXdy?&##Kz!;KgHJASfQjuzwb=B}NO-yeM4MLU~~'
        '9)FctZm)#Zde#5xvir59f0oy~S8zD-xPQ`<(e5{xXV3lE_hWbZ?cJ<fciVd!J^$M0C$779qyF)?A5Pn=akT#}sz2?zovjYe>)ze<`|gfBKKSk$Sx(!l+3vR{'
        '6+iuS?2pa*Z)m%FXJ(ec;gQca?PS?sS>tDKjQ+sQ_7iY-4L!SgwOBpP{516LQ?DC;`bYPyCX3s4+W+3WeRA7#>Y~FRYK!@5z3fj|kJj(+?tjHyeTA2>zx$W>'
        '`@w5F^2FAQS^rAzKXtl~2j%%E&-SDL%qiRJ`t5Wvd(47MX^>eBa;P$J_~3oM{hVv3v;Ml<t?>8@_u%>Q{wL?N_xk>GY;$+FSne;j!y~ud`psf{<HfSuUf`SU'
        'TjgoZ{tYyrjP~QKE)G5*_XG4ltH;yT_Rk}Be}Zu^_`~n?gHiPV-T&)g`-$-J!3W3(Cj^}!I>B^8(g}r5sOW^6PH5<aA)FAjWYCg9O9m|&v}DkdK}!ZL8MI{3'
        'lA<L=ONy2hEh$=3w4`WB(UPJiMN68NG%aab(zK*$Nz;<1B~443mNYGyv}DqfNlPXznY3iml1WP@Et#}r(vpRiEVN{yB?~QCXvsoL7Fx2<l7*Hmv}8p~R<vYA'
        'OIEaGMN3w+WOZ^$QKE<vMU*I_L=h#5C{aX-B1#ldqKFbjlqjM^5haQ!QACL%N)%C|h!RDVD569WC5k9fM2R9w6j7px5=E3KqC^oTiYQS;i6TlAQKE<vMU*I_'
        'L=h#5C{aX-B1#ldqKFbjlqjM^5haQ!QACL%N)%C|h!RDVD569WC5k9fM2R9w6j7px5=E3KqC^oTiYQS;i6TlAQKE<vMPD*eDq6ClB`aF8rX_1yvZf_#TC%1k'
        'Yg)3VC2Lx;rX_1yvN^e=DL75RX$nqLaGHYC6r85uGzF(AI8DK63QkjSnu605oTlJ31*a)EO~GjjPE&B2g3}b7rr<OMrztp1!D$LkQ*fGs(-fSh;4}rNDL75R'
        'X$nqLaGHYC6r85uGzF(AI8DK63QkjSnu605oTlJ31*a)EO~GjjPE&B2g3}b7rr<OMrztp1!D$LkQ*fGs(-fSh;4}rNDL75RX$nqLaGHYC6r85uGzF(AI8DK6'
        '3QkjSnu605oTlJ31*Z>!Gmacj>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G'
        '&7|H;>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G&7|H;>dmCyOzO>~-c0Jv'
        'q~1*G&7|H;>dmCyOzO>~-c0Jvq~1*G&7|JU^MAk@yFUZ%|2Oc2pc6zVm`+GKq0k8xolw&W4V^HA6GTgjmJ}^1T2i#6Xi3qMq9sL3ik37jX<E{>q-jahlBOk1'
        'OPZE6EooXZY00D|la@?cGHJ=AC6ks+S~6+Lq$LY2S!l^ZOBPzP(2|9gEVN{yB?~QCXvvC}tZ2!KmaJ&Wik7Ts$%>Y&XvvC}tZ2!amaJ*XnwG3-$(oj|X~|QW'
        'BuW%fqKFbjlqjM^5haQ!QACL%N)%C|h!RDVD569WC5k9fM2R9w6j7px5=E3KqC^oTiYQS;i6TlAQKE<vMU*I_L=h#5C{aX-B1#ldqKFbjlqjM^5haQ!QACL%'
        'N)%C|h!RDVD569WC5k9fM2R9w6j7px5=E3KqC^oTiYQS;i6TlAQKE<vMU*I_L=h#5C{aX-B1#ldqUcK}N=-}Fv}8?7Hne0zOE$D*LrXTaWJ60fv}8j|Hne0z'
        'OAb#gX$nqLaGHYC6r85uGzF(AI8DK63QkjSnu605oTlJ31*a)EO~GjjPE&B2g3}b7rr<OMrztp1!D$LkQ*fGs(-fSh;4}rNDL75RX$nqLaGHYC6r85uGzF(A'
        'I8DK63QkjSnu605oTlJ31*a)EO~GjjPE&B2g3}b7rr<OMrztp1!D$LkQ*fGs(-fSh;4}rNDL75RX$nqLaGHYC6r85uGzF(AI8DK63QkjSnu605oTlLPv*0{;'
        'oQ7;@$l>w-%wJM&Cgo;QZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZDCgo;Q'
        'ZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZDCgo;QZYJesQf?;YW>Rh@<z`ZD'
        'Cgo;QZYJesQf?;w`DRjYCiQ00pKtD&ognBh2>J_x{(_*tAm}d$`U`^of}p=3=r0KR3xfWFpuZsKF9`Yzg8qV_zaZ!@2>J_x{(_*tAm}d$`iuL&WD;kN(~zPe'
        'MMH{)6b&gFQZ%G#NYjv}OVYHYX-U(PrX@{FnwB&znY3iml1WP@Et#}r(vnF_CM}t?WYUs_mMpYnp(P6~S!l^ZOBPzP(2|9gEVN`rOIEaGMN3w+WJOC>wB&h2'
        'C&>8=a{hvxzaZ!Dp-|2pFLVd^Dr-8Sp%aF1LeP*wLk0~QG~{{aFNpaIV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl(3u69)n7<(AFNpaIV*Y}dzaZu>'
        'i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl(3u69)n7<(AFNpaIV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl(3u69)n7<(AFNpaIV*Y}dzb{iL6)joOk`*mk'
        '(~>nUS<{j=Em_l&H7!}wk~J+^(~>nUd7k+TV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl(3u69)n7<(AFNpaIV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwH'
        'f|$P`<}Zl(3u69)n7<(AFNpaIV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl(3u69)n7<(AFNpaIV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl('
        '3u69)n7<(AFNpaIV*Y}dzaZu>i1`a*{(_jlAm%TK`3qwHf|$P`<}Zl(3u69)n7<(A?;$wP9B<D0H9^c@5c3zr`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@HhK'
        'Ul8*b#QX&@e?iP&5c3zr`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@HhKUl8*b#QX&@e?iP&5c3zr`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@HhKUl8*b#QX&@'
        'e?iP&5c3zr`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@HhKUl8*b#QX&@e?iP&5c3zr`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@HhKUl8*b#QX&@e?iP&5c3zr'
        '`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@HhKUl8*b#QX&@e?iP&5c3zr`~@+8LCjwe^B2VY1u=g?%wG`m7sUJpF@JIYcTCP5ry)&4CJmW1WYUmHLnaNGG-T3{'
        'NtfiVlH$y98nV!kg@!CNWT7Do4OwW&LPHiBvd|@2XvvC}tZ2!KmaJ&Wik7Ts$%>Y&XvvC}tZ2!amaJ*XnwG3-$(oj|Y02|~P7v}Jg!}~|e?iD!5b_s<`~@L@'
        'LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s'
        '1tEVy$X^ih7lix;A%8*0Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0Ul8&ag#3M(M5$@XnwG3-$%d9}Xvv0_Y-q`bmTYLrhL&t-'
        '$%d9}Xvy=)Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0'
        'Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0Ul8&ag!}~|e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ih7lix;A%8*0Ul8&ag!}~|'
        'e?iD!5b_s<`~@L@LC9Ya@)v~s1tEVy$X^ihcP2PZ!D$LkQ*b5)XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3'
        'Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3w'
        'a3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(XHsw`1!q!lCIx3wa3%$3Qg9{(=U&+nF@GZFPsIF*m_HHoCu06Y%%6z)6ES}x=1;`@iI_hT^Cx2dM9iOv`4cgJ'
        'BIZxT{E3)95%VWv{&emynLM08ONy2hEh$=3w4`WB(UPVmO-q`VG%aab(zK*$Nz;<1B~42vEt#}r(vnF_CM}t?WYUsJOP=_TPd*)|Aqx#zXvjiC78<h9kcEaU'
        'G-RP63tf_hmaJ&Wik7Ts$%>Y&XvvC}Jdfyzm_HHoCu06Y%-`8U5fzH4P(+0yDil$nhzdniD563U6^f`(M1>+M6j7mw3Pn^XqCycBil|UTg(4~xQK5(mMN}xF'
        'LJ<{;s8B?OA}SP7p@<4aR4AfC5fzH4P(+0yDil$nhzdniD563U6^f`(M1`V*LOFW^Em>&ELQ57}ve1%+mMpYnp(P6~S!l^ZOIEaGMN3w+WJOC>v}8p~Vxm;E'
        'WJOC>v}8?7*0f|zOV+exO-t6aWKB!fv}8?7*0kh#=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MO'
        'PvrcGoIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcGoIjECCvyHo'
        '&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe`kZ!6r4%HnG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%6r4%H'
        'nG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%'
        '6r4%HnG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%6r4%HnG~E!!I>1CNx_*EoJql%6r6cJIQP(w2>KI2e<J8l1pSGiKN0jNg8oF%p9uOBL4P9X'
        'PXzsmpg$4xCxZS&(4PqU6G49>=uZUwiJ(6b^e2M;M9`lI`V&EaBIr-2|CY(q3AChX$)qKdmP}eQY00D|la@?cGHJ=AC6kscv}B<r3oTh_$wEsOTC&iRg_bO|'
        'WT7Q1TC$=gD_XLmB`aETmr3W2(~uPnS<#Rc4O!EWyGlBDoOY~f$C`Gm>5AM%Qk-yEM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{ffl'
        'pUC+WIe#MOPvrcGoIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcG'
        'oIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcGoIjECCvyHo&Y#Hn'
        '6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcGoIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?'
        '^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcGoIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&R'
        'BIi%!{E3`Dk@F{V{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcGoIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V'
        '{zT57$oUgFe<J5k<ot=8Kauk%a{fflpUC+WIe#MOPvrcGoIjECCvyHo&Y#Hn6FGk(=TGGPiJU)?^CxotM9!bc`4c&RBIi%!{E3`Dk@F{V{zT57$oUgFe<J5k'
        '<ot=8Kauk%a{fflpUC+WIe#YS&*c1>oIjKEXL9~b&Y#KoGdX`I=g;K)nVdh9^JjAYOwOOl`7=3xCg;!O{F$6Tlk;bC{!GrF$@w!me<tV8<oubOKa=xka{f%t'
        'pUL?%Ie#YS&*c1>oIjKEXL9~b&Y#KoGdX`I=g;K)nVdh9^JjAYOwOOl`7=3xKKFM_9!{Vocj<oaI1O27$U;LF8nV!kg@!CNWT7Do4O!78S<#XeEm_f$6)joO'
        'lIIZ}lk;bC{!GrF$@w!me<tV8<oubOKa=xka{f%tpUL?%Ie#YS&*c1>oIjKEXL9~b&Y#KoGdX`I=g;K)nVdh9^JjAYOwOOl`7=3xCg;!O{F$6Tlk;bC{!GrF'
        '$@w!me<tV8<orDpN}N8PG-T3{Nkb+LnKWe5kV!)(4Vg4#(j{4F$wEsOTC&iRg_bO|WT7PsEm>&ELQ7V(WJOC>v}8p~R<vYAOJbo^v}8p~R<vYIOV+exO-t6a'
        'WKB!fv}8?7*0f|zOV+gHdFIc={F#_P6Z2<c{!GlDiTN`ze<tS7#Qd3<KNIt3V*X6bpNaW1F@GlJ&&2$hm_HNqXJY<L%%6$*GckWA=Fi0ZnV3Hl^JilIOw6B&'
        '`7<$pCg#t?{F#_P6Z2<c{!GlDiTN`ze<tS7#Qd3<KNIt3V*X6bpNaW1F@GlJ&&2$hm_HNqXJY<L%%6$*GckWA=Fi0ZnV3Hl^JilIOw6B&`7<$pCg#t?{F#_P'
        '6Z2<c{!GlDiTN`ze<tS7#Qd3<KNIt3V*X6bpNaW1F@GlJ&&2$hm_HNqXJY<L%%6$*dkD^R$1A#nnoelwgdv;|G-S|_K|=-&88qa1<<F%2nUp`1@@G>1Ov;~0'
        '`7<ehCgsnh{F#(Llk#U${!GfBN%=D=e<tP6r2LtbKa=ujQvOWJpGo;MDSsyA&!qgBls}X5XHx!5%AZO3Gbw*2<<F%2nUp`1@@G>1Ov;~0`7<ehCgsnh{F#(L'
        'lk#U${!GfBN%=D=e<tP6r2LtbKa=ujQvOWJpGo;MDSsyA&!qgBls}X5XHx!5%AZO3Gbw*2<<F%2nUp`1@@G>1Ov;~0`7<ehCgsnh{F#(Llk#U${!GfBN%=D='
        'e<tP6r2LtbKa=ujQvOWJpGo;MDSsyA&!qgBls}X5XHx!5%AZO3Gbw*2<<F%2nUp`1@@G>1Ov;~0`7<ehCgsnh{F#(Llk#U${!GfBN%=D=e<tP6r2LtbKa=uj'
        'QvOWJpGo;MDSsyA&!_*6$<qn6WJOC>v}8p~*0f|zOV+exO-t6aWKBz+S9DC!p9%UiL4PLb&jkIMpg$AzXM+Ar(4PtVGeLhQ=+6ZGnV>%t^k;(pOwgYR`ZGa)'
        'Cg{%u{h6RY6ZB_-{!GxH3HmcZe<tY91pS$yKNIw4g8od<p9%UiL4PLb&jkIMpg$AzXM+Ar(4PtVGeLhQ=+6ZGnV>%t^k;(pOwgYR`ZGa)Cg{%u{h6RY6ZB_-'
        '{!GxH3HmcZe<tY91pS$yzlTJLGskJjnue@tNGz0^hOBAGnucs>$cBb&=#p$`$%d9}Xvv0_Y-q`bmTYLr^Uj~i`7=3xCg;!O{F$6Tlk;bC{!GrF$@w!me<tV8'
        '<oubOKa=xka{f%tpUL?%Ie#YS&*c1>oIjKEXL9~b&fi0Co;yxMnuatDX&TZrWYUmHLnaNGG-T2xnY3iml1WP@Et#}rp(P6~S!l^ZOBPzP(2|9gEVN{yB?~QC'
        '(UKJ{S<#XeEm_f$6)joOk`*mk(UKJ{S<{j=Em_l&H7!}wk~J+^(~>nUS<{j=E!ohL4K3Nwk_|1{(2@-;+0c>=E!ohL4J~<|`7<$pCg#t?{F#_P6Z2<c{!GlD'
        'iTN`ze<tS7#Qd3<KNIt3V*X6bpNaW1F@GlJ&&2$hm_HNqXJY<L%%6$*GckWA=Fi0ZnV3Hl^JilIOw6B&`7<$pCg#t?{F#_P6Z2<c{!GlDiTN`ze<tS7#Qd3<'
        'KNIt3V*X6bpNaW1F@GlJ&&2$hm_HNqXJY<L%%6$*GckWA=Fi0ZnV3Hl^JilIOw6B&`7<$pCg#t?{F#_P6Z2<c{!GlDiTN`ze<tS7#Qd3<KNIt3V*X6bpNaW9'
        '7M$&JIepvCemHnF_~iK?;XECQlSg#&h)*1e{o};&=&{`+MOMd-?H(&?9Xsaz*9|{Brv2l2FgSK>_jo#XpV~j(iLcu|UVl+N9h-D_?Q*?Yc1M;xJQin;>C7>o'
        'Jod0?bK>ZJQ|b88{i@j<Kf2%5!(&J9m(_4^{OEq$<M({OZvWwO{HQ<pzFf8Ib+>%~u&&CnLvi|$P9O5AL-)(dm*vAl`^Oqw>cc}ieaQEB7%vY!ta;=m-%lCk'
        'GCw?|(}(tt6;DrN{H9&rJYFyd-?qmCaq56h9q{o3I`tSj^%y$!82a$qpDw%cUTPSeJQC0UUxNonUj8UJIOL;uw*|-sCy&I*BRYA+N1t5YKhE(Z#~&w8K2F|0'
        'PJd*3;Pc(#i}7N<S})t_d_5X3ZtrH@db*g8mYaEh=1=eMU^>6stVgRi?LJ5^JZbFfNhzwXuZJGA&19U-z>~JUj;0KJU1!mto_Kg&Uuj&GVRfBx)sC+Qlk4I2'
        '#ltgOckd4Fwiyqjs`}s5`a7=2IT_T$sH2*c@ztdNM7nl1Ij)Cw>vDDFXnj?#C((4}s;Vbf(LLVnYB77;Ef4N_($!ZnkS5t||Cz3vcF^|s6V4bn8h4hiTo2kx'
        '!>UtPxBZQ6^v5UVx*k8?^Rjz8?S6c4&%<#kljb@n*MoA^WOo%!U0+p`VO!-O`e!*F42SBnX`247`)Apdevkg?G{ft*bi>Dc9xo={)BWBr-{1bb|N86S|J$#A'
        '^Xp%I@y~zt`t|Ss_n&_MFMt2VKmO-$|MhQPzy9ri|NOT<`-d-n_P4+L#lOFP{ewYN(ckzVzx>Vr{N4V`UcVlc(fu0B{^PX25GI#*@BfgKeDkMxa0T{1OsA7}'
        'dj;M<%W+<Jb-5mN&3JI#T~(5=hgaPs`rje@rf&zeCtVJj`l_wlK{se~T)M7t9d)gt>Wlr8{QU8Po8ES#+4OeWU(Q|sz?0SXXL>bwe6OtEEW37h>*J^7y#IzT'
        '?)tBs{$%&mMvLXBowu|1>*;vZz3axC?XCS+te2bav9mU_*=T!tj~D&;?M*k@Upm_tb-35}p1uF}r(XVO)!*OKh4FO4n{NE+=&oI@y2*>j>t^j;f9t`ksxGT~'
        'So&XMhr?mhkMVHk&1Si{nvQP!>ut8b$L-laeE4oYUU~hgyK}bB_y_&BZM1tycW>UWrsKAMZQCWgcX#c4HGO)v`?ue^U2j&S?G=5n<HI|1w^n~}Ghe?v`t<ET'
        'd<*Oj9edIDhweYNy3uw2joCivWc2XFKRkK+E$KenY_qMKkGs*`vLAhWzt`<-_2S(A)%Bm7yQ9yZ%<h>kr|s3O+g&Kd)vFiBXVZDtE_WrBW$^OoXPb7i>|f`2'
        '`)U00;7vF0uY%dJL#xI1@dk&te*R*M?f3Kl)ia(fZu@Kd=|Zgg9~>{gzmIQ#_4~VSf9b5g#!K8k)Un6-;Psz*!t2GXf3^L!vpu)_cu<}n?w@9N(|_E;X}9gW'
        '(c9@__Hec9QW|7dgB+^=0UGW;ju&5Y-A-rywY~okczFK|K0K!{=G{B`ljnyv^VR0=Zn4~7&@YePcI!8b?ScMB-1ZH%S#KZearssMi8mST2V7k|edXac7mKSO'
        '_3xMI+wDuvr)Jq-2=o5)>CIyO^!fM2uYdl#U;g5I-yaP0z5C0ye>YBV`_GoaAa<XDmp4Coe5}v+|K^j!bU3&&Zri)N>HKEYe}Yc0r;nc$yU_XWcl!VNKO!v%'
        'Jp'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-p0z2~<<p*2mkv`U+|t!r%-7A*hIeGFYcP2QUEwRVpB$X`C4(1qwxh<UJa-fXI+C6jbT}R1r`CF@mHIiGWCXf`H5|g9sQAnG=$Hd&gEyTNT!~SZjN-&+qPg'
        '?%ntN&)G-Ka3v-6tY6(fl6~dlc9`KwH!?C_;qJ@y`ru@<@Kjof_u2lw4}E4F->}xQ&f0N@_>1Xxq7Dnxf1Udu?FGuylLPM>_Wt(NBrAU-W!AscN`I5am5bX}'
        'Rm$kBfl9vQP9IxbCwrbR8%QF{!r5aLeX@QgdxXs%=we@&4%)E>BKZ<JUp$)3A4`@!7xTqpvb08|FCG=P^Xo(vC4G{vR_PtGq_Iz`*;`r5mv(ohJb=IIl<NKe'
        'gTJc%Rh_Bjw0H~nqru;1_&c#;rq$vtcfX@VpVQW{Jbv=z!g*^}hU`-+qr{ve>R28B{^as`&MS-deOE@|o+IheP9>f;`AoJx)Z{aFpQ?_Z%Bb86e|QxgAtqDY'
        'r&g){w3K51+|c{t($DRqQvXHUnD~+D6t}4lRo`^zx>-H^{^HVY_A#kjXw<|QS!k$<uDey$_dhMA+MiD)(n1qses{QWQzH`1+!_=b6|xU(6V2QkF1lSvrM=l$'
        'R`tbCmnin<QnhKv62nZ?{&4i4)d5G(<ubaz|EFhO%>3n?{rG>oEz(B6t+qsCi)Le5!40l$f7(&z8bNZ;uCK$$HAyD@zj{>_f16KLnfXkMw(jN$aA<%dkn%3a'
        'hKr$}jNp%%Zf*Y!#-7cI0bgkXCXOO$G$|lt)>w*5=6}N1^>;`|rzCjsK3PE!ToAX%e|f7@`(~+X<+DgSr`tjGz;?kM@G@?7-YqCqvtzFE5i~ZQbnPEC({U^)'
        'tSD8hM3)#{ADDyd=ZexAby-h{YyUst=enYbGPSI)e0>C~nohg+&oI|>TvrS(LvL`|qe~rKcPq+vgtGN4Gp)w0jeP`xO>p_*yv2?Mr3P?MpJ_fjo-QlhaV>qZ'
        'qaZWH)ii&qPYpV<(}|7-(!=^ZcmLRq%k?{A(hoRNGZS~|zIHGiM*=kLDx;cuj}#Oe<aZ4OTypX6>*|lmd#drj_7rCQ?H^05f4v^KDKfrj|HyF-!_e|)v)AvQ'
        'AK$Ehblv(L*UMr9uI%IL_q$S~_4~g>vk%Q7FhicoJi^R)RUW|(O(dAMru`O~H^12#tv_RTZAVymyeY4(V?QnP=8>IT{Zrt&C)jM=5tfbqXW(BQ1pXCtK&#_F'
        '<q?D)rLl+Tn=`kF=lke3)J5q(C_L^OI&9ium6N6Acs}?Qass@56KbgC8PYq#8siOp1j6z;ytd)aa93~f3m9ean6_h6VNkTb7rhWtR@oOLZ@~rT$VLF>qXR_K'
        'TU|A6|NRO~*;m+k20QhzvkW@F`8(H8Zg72Nnxn&5OyT(1#)0kyKRx5Er&q<d`UVzWG~{;;2T|#)O5yL_y1`@X^SZ1>F9N+P;|DuOn$8+_mw)T(EqXz8JYBf1'
        'OfAjO&S!sH<CmrKmY}<w`=?Ib!rWzLv7;@QX_>|5j)&oQzB{B+xFgB+QeT#~W7~o&W;{YGBNrg`bbv;j4r3g1UfW=&Mds?@BhmV{^xc@8IWJwCg4#9S(n&)X'
        '7hEmqGJow#S8bhb_18|wvIw$V1zC>9EDu7KFG7~JG0WYMWeWWjg5E_FY6!aZ)gihXBv}-OqZDYv``Cj+y$0_o%L(r9xcnvN-tY6Vk7=7wX^!J?-^_^M@si?<'
        '2L?$6ox_zbW=G0}$$6eH;u^`!`VNCUcFXlL7cW`Cer{fq^hi00$&(Dk(OP`OT?R>C`v@YmPrLF0_J6`_vz%?4d2<_wtM8@yTSwRei`9Q}SrsUeN@D|5Y@+o0'
        'mnAHA?Ac`mzUk;&fW9^0YYR5om{~lH5#kzZUi2{rphAEx@O`RAV@x8?sy{{x?;7Lkec?NzW787tGBxus$}1PlxNXHG@bAI9Uc=5u9q!?Ij?u4wLLg7PzzlC-'
        'fj7X;ZRl5h?Mf$PS->a1<a{Yyv;_GuyaCDa{5BIFA>w>l>>*WJ=9UYGe01kqaP=Q7Npuah^zIc(Z`Lz!H*1=UGxEgk2lzw&?53xAEzcs8B(;qa@9fs2`DCwQ'
        '7v@Mw1?vqsO8;6t%-f0$9af&hn=^|KkSEj#GY?$hBS=~gA7aJXaM%6=l@^%+*<IR>1@*qs`Ylg+rLjjN^m&9n?_Kb+OZ`B=NRB#=Z96h8GmG<GBV0q{dGmP$'
        'rmv}w?(QykU@B`$)tJL3KDh$%f6C-72!945+v!2jYIJ@5R#$95zX@+y|6@1&`7I6yl)QcwMx6dG7l`?8H(MC_!5A3y5BOLlUR&4Hm1SyV$0%y%C@;juM^LG@'
        '4`rR2d3@JlAJeDq-1OOf_w*d^WSa5j`{$O`T!oqZs_Ras*X{K!4UR2G0}FDq3WkOQJm^Pyh5faKFKQdxGlDxa@=9F9_gt8fdBd@JEgDRrKJ$$WV5SK5Q84ep'
        '$5eP7WGu@QT}dxpD>lsIyrok?uHUWbz383sw#Lv-ON24RnhvX=(+@zm22QH;2%3j-N@GX2T(HP2-a6mFM|VT@A;{}F%W&6FJ5y))+Gm!bzz?Ijfhyk!s-1Nh'
        '7K1u77^cSpSPXJe(i<#cF*vLv$I{i43oSF9gU07$FA8{rE%u^{-{4{pd`uw*@y8%*Utt?FErT*O@#nWMf8GohE{3c8qtdg4y^Tw+wGHNe>*OtJ*mz~e?UX~U'
        '?tz7|S;6VTF^9t8j2m4pV-0x?XPKQI6YB7ffmJh*`)4yJnPHWAGe}5#o6&Z3E%c8DIKNaaK5JJ;Sb5zFAGNkS-es?U3OYSt9=*tgw2w8&uOi`9c#C|*ni2Ez'
        'iEXowf8(d_hP(N&j4bSftOh|=J0bB)F!5uM_<NA}ZIJj&kprYRyJ4!o@S9KrZsZI%ax{S9rGvu1*nz{l3>p<wgAe7750$HkodjZ;4s_l_|H?nR$U{3UVS$Ln'
        'wPAlpShDD{xV%wFX1TQ0J^^W`w@BM3^-rt(pMUb&Qk^0BmmH$>y)LVDgeAF8d6x@B{c<e2ba|qNFN9t8dj!<n7$@)T8AONEU+9Ob>D5>%xI9$!Z7=7dzo9sc'
        '>kbPxH5VlOqBBgp?HRD-UaBQI0>(wG46tQLgkdKvg<qtXzR!hMr{jh0=t_K_Yd*S;qe}~KTl!ZQYbg84&^|uDpgEZ&mUIfGCiQ)W%#pM*7W+tkD@mMZpJp%B'
        'y2a0LPF5F7nuXGwM}2)>BWVH_`<r~S!SLoQ#e2xbR?DFgaBW1}q2N*AZ2jF&Z<neW4#WOqP9W^<!f(SjD`)}j-_r-$511oh(fX{Zmm^&J_c387UJvu%ZWyLM'
        '_x3woW#IBh*BNx_z0U>8y{~UExYlB<8Si!Bg|_J8qKo)G7wnbFT9VLD%M7?aLV`}1=<rz3k@n-!zir-vk9$guMds+zpI|!MZS<4B2Y5I3pTita4(ZW$99R8f'
        'jvQqTU3juz)D!3x89!Jv(xhS7o!-Y=zq`s2Hl+pYGOExel)D<_uAHpGuHgVTdT^z%zpC&Ss-YJMVfu-`-KYP(@c*vm6KH_U;u7QmGk(|<*P%q*xL2U0A3#aZ'
        'MoHhPh@qNCVCP=+&wZb(9bK!@g+d>}eV+@3ody$`u7a+Q-{<0@i-;~Nx?=vu^=f@E9ZT1=Fs!a?!g?T!C$9&5<@La0c|A}euLlz4^?<3o9`KMC5Wing4}04>'
        '*t!jx;>MSTx@P}g7jDX{(Pe@z+WTD7|FSoK`}Q3^i9x>!HDF_&J!!KS#{<Q3cP}J#&<~_tv<3xzkq+$mPvN7MC}OJ-JB^qvVtR<-gOxzFl+})y_wQH<c6iad'
        ';$S_{oUdZ|WW!%~{Szt^pd!1l8aMB!ag%O~J9s_ZeZwcPKtP4vbQ^pJmfkV1Fxo^+$cDBy&pm?Bmqztk+ZOLIC-3vCEv~HIc3Ruv^b*_I`nIZR->K<^*%ybY'
        '2$sq*o+xq2Q(Rw;wV7Na96KKxyF`_CWy`rkdvvE-sOWE7lIRq==|QoTY8c7k{O59{3=l~4xw$^NQw6YuFM&jFGVTBbX8GsvEgaiZ`X++jg>P@1rb`wdz5R%p'
        '+pIZ9oN+_kxF^rATqrfGC!dNqWxsIkBBuAkuU*?#ci$BBr?$^7u_)QPkZZX6nP$nyC)30w#>&20_bCa}7?wq@N~;KuHzh<H%_%y`;mtZgynoC{hp~b)Pk9<3'
        'PD+4mQt~CJZ%W`^omF(2b8OaQ;&P6W9z%=s86s3bY>T!75{HOtQ3xkxmO63yv8#(2OF2`Nt+kd@oTf510x}H{r>Lt2;B9=_(8Wf~yBdU|7*6c0IN}w~Ra%ji'
        'QsX-t$DrZ-vZ2i|;HW8kXkDQ=O=DPqSD#S3$tn7(dQliBca{UulLLqjAPcmvP#-BVXhoJv9t5*ZPTZ@rixN2zvuY6`0b;7Wc9WB==aa_r?}xpEo;W=(m@*y^'
        ';g%PonPn`Dd){uE+B~0Ca5u-LII=FmKYg@+ezn&;^6tG28SNz=HVX);dm5sQ)T(DF+Zzif)|g%G89iA8+5FD!0MVw{WEFw5Cvl##igCqBPH4gb%c3ndt8^IJ'
        'sXr)UzKDH>*lEOU5z|AAix?HK$BI}8VjBU=UJTey9OiP2rjFP&#HJ`>M8skc!)S4cStF*4SPWuR1<aE>3G=jeaKJdVKBK#9uT8c~b!ADyfxOh@NaG4G8d-C1'
        'Vsj#E!(EenQ%TTCH-8V&*j&X6wDF!8<_Zq27Ki46Lo>ypCF0O%I5d(1W=6CT<Y+OLrG5%&I!s9jbK6|>#p?tg=Uhs7g)Bnv#2VVEW7?B7Jj`VizI`toyE%@1'
        '0ggQa#{L*n?yIAKJwxmp#MUBq1~E*zFQ%M_kJv<2z&=6jTf{Jz1DNt7nDTWPO#`u+ir7eAjjVCn8Q0q}<L!@dmhiKrCD(pE!e&S!_x^W4dRL@b64E7!9U`Ba'
        'QYl{B%U(F`>_~jAY_<BjzN`$H_ws<2Ru@^j)AJ^xO^0*qWQ-w!<dZQ+S%p^{&IxtxwJ6$>IRtO1?r5}8w8w2qLTT=9MJx$18e$~GxQI~!Ye9^On7JYbS*jC7'
        '0TztWHXx>n*i6JuAh!7>Hp;ph>GBcDJwx-ORCl4)mzQfb-q&E9uf41Nej_<HBFz!COYa7<oh9Dv&fDY+=}rDXOR@vIiGH-tE}i_0d3z+SMsuXDMO@tzDGuzD'
        'xDAy^1TQapjF&NpHdmxZ1d;=LuChux876*>rfpGi&rChWo}m+5qido&)C4EVZ-{+`*lGnVaxq|AqX5&P05%&jCB!~PECjKQiWo+VMvQ_O5wRG=sE82}i&4NH'
        'y~C`#s0InC*Zh;QC@Ov$sm<6kyfxa$SbTw!kRaJcw7D-`LLePrt18=P^C=055{sgTPYnsF2iROAQ*jdKQayY)6;cwzeHb!5)6Ifw)F0(w^0&?D*c3!fsM*A2'
        '6$o+yt0VIg{F$PD_3CFda?75E+ubEDHu>g~fN-~wR86L_uw}5_AhkK^HH>Nk-%&zb_@oWac59sNDLC7!aDKYM{LC?d`RP0#=BGh~B8IcQ3TJyaVqYV+1~C+c'
        'I1~kIJq2tYV$%`(Ct^6;<4_dJQ55#0D6FI?U?jx2h@rrjqrmS+fnSNyen8Ad5lfo1vB1Eng!}QKujBo9V&LT%SRDh0zrq5mE7KC<MpBdQj1Br|<m5fhElI2m'
        'f}8?#Nl=*E5vFKNwfaTN;K0(<&fDEx_KFwC@Ah_`|LamParGzdY1oZpzKx>~#OD~sClcbI8*%tIK&*@p8!Cd0lQ-1KnzfWk8|q|@xOPz3s_E%FmO2>hAxeg|'
        'A)}kEG3{(#s_Y1?1&PuwSUld{aS-%<jsK(!*C=*PBInY>2Sl5cQzXVRKNDs9OBbjKR*PswU-TRzq;B8(2V#r}WXf+kAbTl*K#qIn0#XtM$niIkh3K7FL)-76'
        '_S+5JzGMW}538*Pie}!2Dk&FE{yW%UQ7f}7UTM+(4r|V-l`nKRZJjqpIEOu-E*cgNx0P#}vztQ-$zIZ1Q-aw|<9^db(wk$w>Vp#RfjWaH;`YZ`F8>=Tsi5cm'
        '*cX|^_uAO{>H;4E$&3v<y(B&eegz$r{Bag2`G6xR`ItT>;nBDn(Z*9c6|pIZg(zY%h*1HHMa&8@UBqG#qasFBz;Y*Tc3|LT7+4Jhhhbm~46KcTqm6RM!a0{J'
        '=tP^tQf-F&fVr}L5}%sTFitBfZvV7~XcK{gKM3v%;GQp`6+L_ci@gT(CvXqVRJKoNQxcpdn~NUyXv*DMjJE#c^Z%w<{lJ})F#2`Q8lp|m8fTcv8y02EP*zDk'
        '<p3IPw>5opQE}RZ8adbl>q7S-KRJGDiUbRXA2lP5GngC68hf2vLs;wX<`jbeq+9SbQUBa(k@{e}aq5u4lajqQy)F+TOA>1H&f^8B1uqTCc`eGh2g-Ra3P%IZ'
        '!NaH#W+;FQ6fu<ZT$J+$oOnXS{1L;gU<Rswt*rvK2BR%PYzAVu$IC#~uSM1GMb-C<Qow8x(?bm9ycSiz7ggU6ReufM^o$~AK52t`Sc}ToiyG;N4}A;ozY7De'
        'z`%19G2FZR;nUp0`!^%zg_t}Vs(LN$4{S(Y6!bzB0R<cs3sAt($aE;+y1P7Vu!ex7r6xnQ2PFhldx@+<sP+(+F9WFjYbVwy&e=I>V~p}Y7Z(C7=gcsn3o!2y'
        '_zLdgE7+@uVL4}p30;5*jlfrM7hgd;V%~_YR=|=lp)^b=38SeXri|Ffh+#QrwowtoXk5goh!GLPa?T9%o`iX)#VBC)lQulQP3s2Mw6U{;(2~i^h##c#GGe7f'
        'UPkN}$;*iH!Ix!3x4euntd^G%^i(V(3SM3a;W`@JV6QHOEgjDvYCG4pxTQaXJAYf;`KRH|zxow69kJtx;g<dk?)-njo&Q1H`L9B3o+5UFbICQ3l5j8g{f*LG'
        'T(UeWu{b%4Wy*RiSOQ_c!W&+WQFmheY(-E*he7uh;;P^-G@hXGmK(ym43BT!n(QF^fBpj>%A1BdX;Y88`)n)#4r2XLNrIvv83enB40E)GZ3ZQS%u^9eqrBTZ'
        's;gnPdMSg#Tm1a+iQz}7mTVOxQ&G~tFFk1e7#D#rVG;Nc76C+PKg$<^vk%t5a?ryhq&mo=jB-Vguo^PaCPS+A*QMbNMDG1_BfzqEp*$ii1_yI~fn{J`hVSq0'
        'yOoE=oQWrsABa|y7~>~vON^D<59Vw*MV(8&Fyw7hG&(OMaxYTB3%N!t%ii_`PX8)r%@RjOe^u3nQ!^JW&}<E773AbZ?!5rh;p||0N=op;PZq%>xTtApAZ!n)'
        'hRI?llG912rr7B)NSt}ftF-P@6O<XYMK(&lgaexrxJD{Pr#U~&dQ7~JM|mX9XD^XyfVe76BRt;Z6lFB0D1^hCrB1w$M|mqaQ<QzRmgAY>MmeI6CwQ}pVmQZU'
        '#Sxctt`Zqq99`vUTFdc3kXp1!$r_OuIg)}19?or7YJ6|w#;hCEM|ezkSnCSqeT~>z4tV}YV(4;AmG!l*P@R++co^tGaKNKHLQx_hwJ#9^Ks>ZO-+gfNYC{j('
        'e|e!cATQJku~4g&S9N3Zst)?Z!c>=Ykb;4Xlx8lgFgGW#sxmLmUn${`+l{vx%3I6<qD>AS-8tjYodF)*#o^JN^(r04`IH}`jUH6pSHwO;>@;Gwi0L85MT`pA'
        'W5j$FF%WU<?8SiXi~?*qMpH*@8e&rr3sJ;k5W{G3h*=}1i&zX|RK$o1*o{dW2Mnx_fz>c@7zVb$z}grXANmSK0c(yal!$!~pKIYty*<AMt&fpc1J?2~!Qf??'
        'a8X_+yscx#`#1Bi_WLlOA9_!$L0MEdY2!t-xj4g|K-zu+_G_2!z<%xFZ;<kyuV8uiyNTsWlOnbju``I-BBqBJ7cnYe&k*}Y5rbUzJco7LF924sHR~{%24XW2'
        '`vfs2tyS|NzcsOt{0ob38q7W|VR?w8tHqL9s2GOD8QtRcrz0-aBPI2Hd8vJo*{yG0U`HSw;KP0{yA`&5^?gZ`Hh6Y3f@e2@cy@Ce&u*a5z0Welz;h;Yb^{0%'
        '5YX<Y%r_A-BB0&FpxxPQi~`#I6tw#QXt$~O#G8oRJFy1+pv*3-Mm*ZJ`6H48d--3C##i52{9OEx8P}8&0)Ey~|4?P->SFCL$GZ>V|GSVE3HNS^x;ne)Bqw6l'
        '0iq|zNQa>V;=DlXKIIYqKZ~W(DuO@fs!LU5Nt}A#Ma@V911~CB!^OENhPCcS&P`oOfTx?cwW$A5Ra@L(`?VB-L3hbs>+m-(z^Sf|iV%)-*aD}zHqN2hFo$xK'
        'U=BIMw$8u+r@Hz^MGR+TG-4FOaBfO4U-wJx6bph;bd|Pp0>v%*W1EXPl#fW;orxc+EH#Mvcj))(Nq;h&_ZpbpR^hO#NwI+MyXriAk#5`Ii_BR9U!=3DG6W7&'
        '#JGsT_wDuou|tTNAeM+24Kb1e2D5nGMirRc)}Zgspzk$RFuCJE-*Z9VFQ<UM8-TvM;}T%K7QGW`xICyViHpm-m<(^2NhNE#IJd;GHr&W5(3J#vx`E7$J*s*U'
        'H#l%DrPBav3F~r~s@E6H!50p*I}Xp_tgTVdQ&8KgFfVTS!c8zQ^A#}^^b{2ID$GkaJXZYQ9nQTz!<*pY+-q!thjXv6PSRw}1P<pE&+z1%e^12B5R)IiVVPDg'
        'kA@F@ovMJb+(dlI9Zi<3pDhU=O6xW3esFx8FhI_-aUC1FC)nYdwaK-!^Bzld>uC_bu`WN0{=@#@{Pf=Dx~z%@e)G`K3YMt-4D%ab-av9;p;Ifr(D$}jG&D9s'
        'uFTH-CQ}+vlKBmtUl_?>5S%YgiRDY0Wm2K0bkvSLdM0j6S0H;~`)GXoZ|oy_U$c~-^9xiq@N-5g^O>8v#QSCUI_)eaVtVyhY<cqckAw2p@qNa))uZ*@(yB(X'
        'Av><8l|_1Hcuf)?Pu?jRKA0abyO$!nSWvj@ZkFru(XnfMlVLvGO*WcO9_KTigV}2v>sHwx^jq)iS6i3;`9a^$#5*sSBny*&`DN&7TGnC75A5~gs!DRD>zVqY'
        '<t!;TC;69gpJ7^8p5`;d-0^{@X~`kt$`@(b1!s9{8tbx?3(dsC@g4D2(#L&l@d>_IYM#I(3kyy9WouS?o8;-t+1lk_%x-O>H;k|~c%sBYlRnuR0=+uERzly}'
        '<{_%ODeI*K)95VWm_(B`VlL~y^dLNISaR=)OX6^Rq9k1Z>_5cTB~ro8=gDnB{Ojz%50&X>#Ie8C#P5U7F8zG^6sg5H;gW1%8C!a*kS>r|1?@V*C(!E(>A~WD'
        'Q8`=EClkv4@xcc&FguivC#5-j^uhlDIC@5G'
    ),
    'solutions/I003/03_instance.json': (
        'c-rOMOOG4rd4}P=0sn`A)-y7n=XuE@v&+&zf_RagH6VDXmgr%VZ64&2jaekw#K-{wyfus@USty_$l6HqXKasuMv7#2i!C+#mS^lB2iP+j^DB~7FF%&<7ChIF'
        'zWI%hK6<v@O?Lb3vp@Lg*`IvpPrv=gfA~kwK0ZFao_?>L?G~@w@$1QQ-*yK$&wHn}X}jHxr|bP{{@~&5db!^%)~oTXTiSI?IX%8u-RyVco5^<Du3omA`(^dc'
        '*I&1<7PDo0zgoBFv01!atR~CxcDde-uP2{(Oa0T*&1U_&osTD{(>$)<pVaAy>-D_7edgWE-mdHxv(LuYi`9PD9xlH3T({3y+>BpNZjKM#p5E1R@$%Jfyq&#j'
        '=lkVh65l;M{?SK2I{nfea(nKFXMKGC;I{q#zFo}@kLvBCr|Wrm<h+|_ca4YH-Cy|a!p&r}+i#AqF?@dZl*wkZ=suXk<D>J(+f}=H`R4HO^Wob^r<2{T-Mkr3'
        '+pG1a8}X~j=H>At?VmsQ{^8#Fqj%4pTy?*UPs2EU>^>dy#mB$xIQ+;s>e4uRkB`Hn$H$T0*BD24O<#2!dR{yZef`~$|3kY&AG|yA|6zCd>+cT#j&?`$``#V-'
        's^fTUclh_cJDLyL9r^0JW5DCc*WVqwusfRbjeWK|hR+9&jKjb0dxt;d-jNU99r|r|$Ainp-SJ`L@K?Tfbl=gtd&l9IPjB1jzNWf=SiD?ax2xUuu{60q@ZkkN'
        'dK11{Y`U;}e0MEY-C13?^TlL$SXu3t%kxj*<=qMB(noiGB7={g{=WaWoyh3pr=#U}c_L?@-hQ=hH-~n;KbN!5?(Qw_=5e>v?+U4Z`|I6JX?XU+-A-N1@AmiY'
        'C7&+%P{q5=zP)|Yv#zAan|8aH?~j}N?wX%%);}1xo6Y)kMxWk2Jl$^>t9HA6Y;CdXzCLaDx7BWZ|6{}XPX-TuoH)L~gS~$|m+t%bSvQdBoAIiP_P1x>E%zSg'
        'p&ot=e)vE0@PF3(JK^|tvvv2qp079K^=!7knXG1S&Yt&dvRsbufAH8GKK<=(+x?(%{2`({%d6uRoR4$Xo%DQs{CVTSxj#1h<Kfpg%XZfuUTOUBxepKAwV#i>'
        '_dnc%4m)ss`kALY>}s;yo*mbIe$&nOxN`sI$NjKbOs31@&p00V?auDjmfZ(BIb4UT2F>}(_xF?errSlc2VaJ6;pO43_h7%AHv9VcGt}K9U!33R+SzCS<IZZn'
        'zMd?)A5#w}cQ~eLn)AE!dbQncx&wCO-J6@+A4s>q#U-3x{@vGo@7f+YvE6#vUCHg8rv0SXe|Wb!-0q(^<gl+_FV@Su@Bi@maHwWj8a2J1+;{tl&hETdlf|;z'
        'cgHE*|9IScxZeGa_~5&Kx_9kwZq}RAW;<WGZg;QNhX<c++QSClAHFJYr`dghR`c;`INN7uH^tKcy5ECmi|yf$4~~D}a5nI}pTK)#b^q!9-aFh8J~_LAymx@;'
        '0Mh}X1Bwpl(*XlIprHeXbifD>5KU4vNzo)llN3!-G)d7UMUxawQZz}^Bu$evP0}<;(<DukG)>YpNz)`vlMGEVG|A8;Lz4_mGBnB1Btw%7O)@meqDdA_vS^Y;'
        'lPsEK(Ikr|Sv1L_Nfu4APm}D^B>ObUK25SulkC$Z`!vZuO|nmu?9(I%G|2%?azK+D&?E;m$pKArK$9HMBnLFf0Zp=@Nj5aeh9=q2BpaG!Lz8SSPSO;6rr0yZ'
        'o+<WBv1f`sQ|y^y&lG#6*fYhRDfUdUXNo;j?3rTE6nm!FGsT`M_Dr#7iak^8nPSfrd#2bk#hxklOtEK*JyYzNV$T$Nrr0yZo+<WBv1f`sQ|y^y&lG#6*fYhR'
        'DfUdUXNo;j?3rTE6nm!FGsT`M_Dr#7iak^8nPSfrd#2bk#hxklOtEK*JyYzNV$T$Nrr0yZo+<WBv1f`sQ|y^y&lG#6*fYhRDfaw<vDeTf8=7Q8lN?^0WGFa8'
        '!5Iq9P;iEVGZdVm;0y(4C^$pG84Au&aE5|26r7>p3<YN>I77i13eHe)hJrH`oT1<h1!pKYL%|se&QNfMf-@AHq2LS!XDB#B!5Iq9P;iEVGZdVm;0y(4C^$pG'
        '84Au&aE5|26r7>p3<YN>I77i13eHe)hJrH`oT1<h1!pKYL%|se&QNfMf-@AHq2LS!XDB#B!5Iq9P;iEVGZdVm;0y(4C^$pG84Au&aE5|26r7>p3<YN>IE#X_'
        'C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#'
        'IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%i-NN#IE#X_C^(CPvnV)=g0m<%'
        'i-NN#IO{Ap_1?OUe+Jt9b*Ylx9w0ivbU^5Uq67MLz<>^D=zt*|FoFY2lQd1zG)dDWO_MZD(lklaBu$evO)@me&?G~X3{5gL$<QQ2lMGEVG|A8;izZn#$)ZUX'
        'O|oc`MUyO=WYHvxCRsGeK25SulkC$Z`!vZuO|nmu?9(LsG|4_qvQLv7&?E;m$pKArK$9HMBnLFf0Znp1lN`__2Q<lsCfU#=8=7Q8lWb^`4NbD4Nj5aeh9=q2'
        'B!@J~Ax&~flN{0{hcw9{O>%f)lBU=*#hxklOtEK*JyYzNV$T$Nrr0yZo+<WBv1f`sQ|y^y&lG#6*fYhRDfUdUXNo;j?3rTE6nm!FGsT`M_Dr#7iak^8nPSfr'
        'd#2bk#hxklOtEK*JyYzNV$T$Nrr0yZo+<WBv1f`sQ|y^y&lG#6*fYhRDfUdUXNo;j?3rTE6nm!FGsT`M_Dr#7iak^8nPSfrd#2bk#hxklOtEK*JyYzNV$T$N'
        'rr0yZo+<WBvF8tty&+9<NRu4WBu5t}84Au&aE5|26r7>p3<YN>I77i13eHe)hJrH`oT1<h1!pKYL%|se&QNfMf-@AHq2LS!XDB#B!5Iq9P;iEVGZdVm;0y(4'
        'C^$pG84Au&aE5|26r7>p3<YN>I77i13eHe)hJrH`oT1<h1!pKYL%|se&QNfMf-@AHq2LS!XDB#B!5Iq9P;iEVGZdVm;0y(4C^$pG84Au&aE5|26r7>p3<YN>'
        'I77i13eHe)hJrH`oT1<h1!pKYL%|se&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|'
        ';4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Z6Kf3eKY7'
        'EDFw|;4BKxqTnnF&Z6Kf3eKY7EDFw|;4BKxqTnnF&Uz4>x*!&b^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qx'
        'lOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&'
        '(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#)&BogV9B7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RT'
        'Qlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ'
        '`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?U$q$LWh9=q2BpaIK)B2=HpA_knB7IV%Pm1(Okv=KXCq??CNS_qx'
        'lOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&'
        '(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq%LAWCoD*W'
        'Pm1tK5k4uxCq?+A2%i+;lOlXlging_NfACN!Y4)eqzIoB;gceKQiM;6@JSIqDZ(d3_@oG*6ycL1d{Tr@ittGhJ}JT{Mfju$pA_MfB79PWPm1tK5k4uxCq?+A'
        '2%i+;lOlXlging_NfACN!Y4)eqzIoB;gceKQiM;6@JSIqDZ(d3_@oG*6ycL1d{Tr@ittGhJ}JT{Mfju$pA_MfB79PWPm1tK5k4uxCq?+A2%i+;lOlXlging_'
        'NfACN!Y4)eqzIoB;gceK@`*p-)a{>vf<7tICq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*j'
        'pA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(O'
        'kv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>fkYyGQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qx'
        'lOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&'
        '(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=Piu6g5KKUWBH>61pX_7;l<kR}3NS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ'
        '`lLvo6zP*9eNv=Piu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lLvo6zP*9eNv=P'
        'iu6g5J}J^CMf#*jpA_knB7IV%Pm1(Okv=KXCq??CNS_qxlOlamq)&?UNs&G&(kDgwq)49>>60RTQlw9c^huFEDbgoJ`lK#mKt;V-)SE@US=5_Fy;;<oMZH<n'
        'n?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<o'
        'MZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?=1@)SE@US=5_Fy;;<oMZH<nn?--Xc@m3E`lLyp'
        'H0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGN'
        'K55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){'
        'CVkQb5}EW#lRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzE'
        'Cr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!A'
        'q)(dkNs~Tl(kD&&<cGvwLz8T1k_}DrA_f%d%}{TKdNb6Uq23JjW~etqy&3AwP;Z8MGt`@*-VF6-s5e8s8S2eYZ-#m^)SIE+4E1KHH$%M{>djDZhI%v9o1xwe'
        '^=7CyL%kX5%}{TKdNb6Uq23JjW~etqy&3AwP;Z8MGt`@*-VF6-s5e8s8S2eYZ-#m^)SIE+4E1KHH$%M{>djDZhI%v9o1xwe^=7CyL%kX5%}{TKdNb6Uq23Jj'
        'W~etqy&3AwP;Z8MGt`@*-VF6-s5e8snX}%!s0EqyNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^e'
        'lRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7'
        'lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl'
        '(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX'
        '(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM-<L?(UGq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6'
        '`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)'
        'n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLG`6014q)85Gl0%y01q>+Eo1xwe^=7CyL%kX5'
        '%}{TKdNb6Uq23JjW~etqy&3AwP;Z8MGt`@*-VF6-s5e8s8S2eYZ-#m^)SIE+4E1KHH$%M{>djDZhI%v9o1xwe^=7CyL%kX5%}{TKdNb6Uq23JjW~etqy&3Aw'
        'P;Z8MGt`@*-VF6-s5e8s8S2eYZ-#m^)SIE+4E1KHH$%M{>djDZhI%v9o1xwe^=7CyL%kX5%}{TKdNb6Uq23JjW~etqy&3AwP;Z8MGY@+6q84P*Cr$dKNuM<7'
        'lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl'
        '(kD&&q)DGN>60dX(xgwC^huLGY0@W6`lLypH0hHjebS^)n)FGNK55b?P5PuspET){CVkSRPnz^elRjzECr$dKNuM<7lO}!Aq)(dkNs~Tl(kD&&q)DGN>60dX'
        '(xgwC^huLGY0@V{`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1'
        '`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1`eaC-4C#|0eKMp^'
        'hV;phJ{i&{bNlb>=!tb2WJ7~&Xpm2PL?L`KginU>$q+sn!Y4!cWC))O;gcbJGK5ct@W~K98Nw$+_+$v54B?X@d@_VjhVaP{J{iI%L-=F}pA6xXA$&4~PloWx'
        '5Iz~gCqwvT2%ik$lOcREginU>$q+sn!Y4!cWC))O;gcbJGK5ct@W~K98Nw$+_+$v54B?X@d@_VjhVaP{J{iI%L-=F}pA6xXA$&4~PloWx5Iz~gCqwvT2%ik$'
        'lOcREginU>$q+sn!Y4!cWC))O;gcbJGK5ct@W~K9`602_&?Fn0WJ8l2KFKPD^vRGu8PX?1`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmG'
        'Cqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUF'
        'q)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDau'
        'WJsS3>60OSGNez2^vRGu8PX?1`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2'
        '^vRGu8PX?1`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1`eaC-'
        '4C#|0eKMp^hV;phJ{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1`eaC-4C#|0eKMp^hV;ph'
        'J{i&{L;7S$pA6}fA$>BWPloi#kUkmGCqw#VNS_SplOcUFq)&$Q$&fx7(kDauWJsS3>60OSGNez2^vRGu8PX?1`eaC-4C#|0eKMp^hV;phJ{i&{L;7S$pA6}f'
        'x&8NbbO8$r;gcbJGK5ct@W~K98Nw$+_+$v54B?X@d@_VjhVaP{J{iI%L-=F}pA6xXA$&4~PloWx5Iz~gCqwvT2%ik$lOcREginU>$q+sn!Y4!cWC))O;gcbJ'
        'GK5ct@W~K98Nw$+_+$v54B?X@d@_VjhVaP{J{iI%L-=F}pA6xXA$&4~PloWx5Iz~gCqwvT2%ik$lOcREginU>$q+sn!Y4!cWC))O;gcbJGK5ct@W~K98Nw$+'
        '_+$v54B?X@d@_VjhVaP{J{iI%L-=F}pUmZdH#-!Zq2LS!XDB#B!5Iq9P;iEVGZdVm;0y(4C^$pG84Au&aE5|26r7>p3<YN>I77i13eHe)hJrH`oT1<h1!pKY'
        'L%|se&QNfMf-@AHq2LS!XDB#B!5Iq9P;iEVGZdVm;0y(4C^$pG84Au&aE5|26r7>p3<YN>I77i13eHe)hJrH`oT1<h1!pKYL%|se&QNfMf-@AHq2LS!XDB#B'
        '!5Iq9P;iEVGZdVm;0y(4C^$pG84Au&aE5|26r4rDSrnW_!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r4rDSrnW_'
        '!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r4rD'
        'SrnW_!C4fXMZsAVoJGM|6r4rDSrnW_!C4fXMZsAVoJGM|6r6Q2I47IU;`L<t-QLH&PrIc@S9Ed37gus&MW^@C=+QMjvF0b%j_;=7;Qck9-Y>o0V{3Y1%}=c5'
        'y|sCJGuiC+oA!}Op0DYNH9xVIi)(ii9bQ<~ldFDm^)%PUkFDNL)}!9zt9o+PPp%%{*XN(-bh6vEn>TmUb^oy?U0(9#rCeINovicR?=R`{l5dyt{?h5a{Qk4<'
        'rm5%k{*o>)`F3gW{?h5g8@+wj?A2uR@_xgdjsAW?mlk|!A&)Qk(tG&Qd-&3O`2D@V*tD|~v-a-o>}*L7|Gz_LE57`sJic_0dwY+b#9>7jSA20LkFE?ZU((?A'
        'k}fRy(W@O?zNFFZTj|jiU4D`;FWtS>VdabC`m@=3wcTwdi`8yCTVLNS+udTl8gKTi?$96IzQSU4v)_%kuO_Dee&*41RI^cLgZ^|dY6k;NXN^Z`rqk}P%zMLm'
        ')wIcEbTyp~n|bC}YTId>UQ=!-SI_QFZP$K&_Oip-NP|K5lVQK_W>)iFGg70$yg!@HRl}>)ux8DunWW#nktUh;ujU%I-AOd_soMLO-L99f+s)Z4&)a6Io;|PO'
        ';nzwtob)E$>nNq!(6csnckaE(z@tIywwZJfPSmZ>`&Z5E{*^cF>qYy6vsWI?`u+Lvs^(X{{&ZOFRKup34(6lDpnB@ga@HG-+}3b7>|VM%%VFQML3cXC(bc5i'
        'j_zN1ww||dU-x$M-Q&Ohw?F^QKmGidzxer=fB$DMUi{`i|L!;c@Yi4d?Z5u&AOGUTi(mcwPk!~|zxndVfBEa5{_~3$-|1<f?!kZg*)RX&uTD>U@uJrs-%exG'
        '-M+h>Fn@mY=65-guYZbXJFxrBdoiCJcHr$<&g!ad`d7VnIO|=t(}A6<(X^eb`<b=-8Di3FGH<IlY^IZD(rbH@n)Taum_|*vA>BMXo#Yqyg)pDo>>g~5>1?JZ'
        '!^{WO_hj1ZU%9);nzd8UM#J)G=;5RW)3UDG!Ei9|4VuAllEJhcHPzMm{a#*Nx8vpFdeMDT+U}a>+e3m3diUSM-K$MIIX-&-o6D-(OY58NnTsDDuX?=Rj3=wf'
        '^385B8@Hdgv;E=G?istyzP(Sz{c<@zd~;^&?sJ{IY{#cvdAOSMkK$VozS^flpMP)Lz24hB_x6BS?d-Gh&1Ac6=kL5<yPVu~kDgtXde6HHQ&ZLJ^^&^(ee~si'
        'vz{)-*WF%To?h~B_;>Gi%KfhH4m}=oIOXqjTVi~?rkhu9wu{-MyST$B+s|(%tL@_L>7KsYyUA|99Us0eXM?=^)*r{!E$&yl!|=~n-)^n*uh((uv8%pay1gZ~'
        '<E!qIIlSq7e0SpSAAI;s+VAfV3EHk^?f7QXP5tn?SCi%TonyPJ>u$=&)dweYJk!l$GF`UEoicFm<9F7Vi&Z<>96pAsLG$kF_xF?ern}DB;rFk17hkrkZW}Bg'
        'TiUJ<@7Ftj^ow_9ariv{SDo>Eecf&Dw;QqPZVK;yzW3jN-J6^Cv~{*$;Sx`8_1Js7cl}SC@NT{AuD07dhhy7Mdi{sX-D$QjySo=0c0Kug{Ccro-tG3`^Wjj<'
        'urz9VJ-P4p6Ad0d<!Z86c6<AD7r6WW^xi+FtN-IS`qPI?`_*=TbF<!@HuSrz*X{1r`moUb_Idb1?RST_x}W^EyXDQtrvYxCy?y5SY@V&B-|N0Fi`VU`+<Onc'
        '_^a*)^=iF)djtIP7eD#+&wl!?Z+Ca6Z{2R&?%TMy?(Qw!1dcbs=P!SF|6X65{^8T}EIHd5*OQx@#p>m_yM->U7Wa3GV?=%P8{L2Z3-_O%<N'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-p<0dpy+n{>S&XXPwCIRzg>a1}i3}kS;h~bPO}vO+_e2wzeUx5nD$%N2(<fGK6ZkGHn;PlG&j+$0psZ&9z*2Q4Ye2*f8eze(6_h&bB9W{`md#d3?O)`F(%C'
        'pYQwoetj-9k0>g>pZb&MyVB43Ja6~iZpOx}MV|h?KJP>|^h63D1)S>b`FrYt6J<vqbvAAD8r~Si@(9|lynDLt6}GYE;PJVMo_Rr?c}ow3|0$1W`@FOKUma~*'
        '%L=9azE;wq{L|8b(;+XKtR#=!B*W_qhZ75>kEJ91iJ`fpBV{2&iKnG65@SMNR7gk8H%Y#;8XfhmZhBbarYXH%y<St=T__n@FC97@Ivjer&`H|c=4N*`?Lj%O'
        'J?DMrKQiM5?0aW+Jm6RGE3WV!<;->dkU51p#diMMTVLA5eyzP=-Jz(cxwDop4*OK`j!oRxj0Lubjz<~Ja$a2Y>6dqG;=k6_;~q^;HCZO*Xus@u^2=Mlxx<b>'
        '`|6k1f^a_f@5x~%3Z9e8RY$D+&gp;ba7_3o?yBT>O%-^PD^<q}Iy~FT<LC50aflPH<+79Gq(>u6bUba#kAI`jb~qzsa3hlA{!h4I<M6dmn|m-h(nQU3VfjV~'
        'y-k0M7p~@7Cr>t2<1MV*c<#c-4zVPpn0Qy_uq)R6rt?H<_2*<W&)RdmvqJ8xjxIMkIoZV2)3dztn+t3Q86kC2M)F8nZT}C)3zr=h{!)6v+F|5L)C1MRWi2Mf'
        'zTdyc?M+$2b~w6}<aEmv;V&-1Hq+Zuw799hhfMqmmYs{}E5#ol@|ySi<Citb=1p_UZ@zePO!xbxhsPt9A%7_sc>Sooe(vX%A)l5Df_~KgB$c|m$^}P$)OMKb'
        'XBo1)e6#A#4aKwCS|;gvi&;keVy%)WSHC-~1&*ow`?u9ZbC>XoS&&L0`I9tAQbKdgqT6aSH0VcmNvf+~1xwFyZovIJYK|KI{NgQ;Y9IxYln9AOQo=7wSo}@R'
        'Q;Kh^)o3X5i}#g;x%xF_&v%@=*N}qEBPjw>3#5G{IYK&766fmOdp^B2a!rhmxVhYeonijmDbB#hLeLuN0jU<!AW7Yj4#cR5o0~nXGn_|Qmg43o)H5G)ioLYc'
        '(K;h}tD4v|a8s-2!zzojB^6iMgGc8Xow(PnWwC8}VuRgZuZJ(nKi|Jse`}y`dv9Fc(|HvwX#tOJ2utjqUJ0^~Nvz#5cxvAI^#<O2oq3M6t+p#OE2+ssla1yI'
        'nyb`U<gCrO>0rmrxamQS`Ti~O28-OPTO%tHKM<>QdEHLf<+dhc?eJ{APHoLGg9inNTq6cdTWxbPwH(g`zeWy|8Ze=bn#jnlHL@;|^4E25hPZj)@ex<Q;b+zv'
        '-v+<XcC0VhA8X*_R&aY$WZM^aUa@n4ts_E=AANpTs%`$~=lpBM@jv0u6(H<E#1ql|pQKe8&ih;chR2vsPp}ftI0cV);I~rG4GXv0#HOGi%izU5jdgu#!7pxz'
        '+U$m(1^JdG4m=)gJY_TvD#$S^930rsa|`L|dQo1m5+fQL_}G{+-0Qa!BBnTD4BPNHV=n~nVqdI5?};1Qj?HU=Qd}d}cTpZKb47O&eyMNNb!<LB;)V6y#5}k`'
        'nfq+eOst~WSceF{2%m!Rx(JUuj+eA7RcsL+FQ5_pQrvL@8GemG)tFGHxXVDDqN`!Bkr-4lM!X$^&88Qc=|uN;G<=EGHZOly?CCe}@5D}CKv)q7WBeHPyHZoG'
        '(eUV=TL%*)ZEHL<r9ZBnCaNF3rlz+dHJ9^DP**sycJXaBy+}o>Xzegp@wW<VGR!|&d(6OIby{oWbnExT&1<Kv`c<->JJXi0v*>*tv5MZIIM;|dYuFi;v08kc'
        '3`n0rT0zpyufJwEHkW@KM;Cp9II4(ajX1Gm(!%2B3vtUxSHCk~YCEQWbOulH5hOF9DbT4NKe?$(KW>kwi?Z)*inzK9!FJ1Hx{lhPn21#(&fH0`QRQZ=J+q6i'
        'qhcLz5c^TGYsA_It+tHFSIG9;gitEa%p|1v7$KDHwJac7guFi<F>j63EQ?r^acHXs-}Gt6u}kibhh0C&Uk*>wa{MmCN8F(4@&i*e?4g|ZI55;})xLXOqt#*b'
        'QYGmMk4bk?zU$&MC{jNzs_*t?e&j1|Xmb9zk)L09?JL*TNSBWn@r#)s(HF0NoC;YXjlPRjJm|CEBu)0yOmg*8wxtgtten2;ulC^TlaTcOO^Uc$VV`lcfv4x#'
        '@w16|L*n^63Fa0Wt+w^2KIH2hT|Y^zQgi-*YeZkgs*IbGcB=0%`UFH@y^pJ@<dyF-9ChrIsX|trz`b?xIBa^H9dU1#wm`xsyx9`EHT2kD_1{Q7xY1JRDX!P{'
        'D*fSQkM7GQ>@k&X7#}wmV@UP5zzhU_+yVVjtLM!+i`!LMmvku$$&?aLe!#=3bWw@R@Ld<*7|}q2sBvCQS7&uyOLlO>UxQZWW|CYo5YXAx`>??0hQ++P8lpXh'
        '^PUgv-TmKH_9ayICRFxCRCX0A+Y^<24MpmV%4YJ_nsv6k?9m0N*@Y<MyC4?7Nz&O?u(Q?nMsT$2g_=w<w^36)$7Y4yl*~B~Q(Yq*vzCcfdj8^1T+x$O+v^8Q'
        '=?!J_5h)c9GT+hVdQHsBUVXtr#GH&D!+u9%K)SQ($c%NAMYjYzsSZX(i4ETL1_{I41W8RiyH|Gu;zS}2#(oi@7rvHUe9J@wn?#MLe7i2u3va4*q&yT{%cM8H'
        '-^+~>@uIq*qq?pyJ(%*=<|2E68Sco%9pTbdxTEPfX-3ahSo=i`-V=9B#vR{m)^GIlPN*MFsM9=fZHC-UG(Ar(=4Nl?HW#n04zI_XMp9!&PwX{E7SjWUvDRTs'
        'UBCi?VRF895}3UVwgS;KfPDyT5-`lwwW|p0LZ$<c{fc$`@ZwT%VWW>!YE&>%&{I=qCE`2_xgqht$B^rfE9B5sTU#UJJIJ`$0W{Qec~k%!8pzf!bd!f~{DQpw'
        'V*YEaQSQbEftMn13IcNxSQmlg5%>-TZji+e16u=3i?BhOqb>&F{uaRI0h=O=(U-Bog6zKPt)0ktPg<(5k<xRu7-tv8Ie>8nVVpN`pKY?(IwErMqc`+9zm=LY'
        'MZ<Q=9mCH9LwTzxDcwfQZ+d*~o+qkT4vNx-@KfCeNt(iQiT8!k^01-N+>HQ3T`m^pd{t1$ta5Yyn7#`2O8OuauE7m8V33m_QSuc6j=fESYX`u!PeRgro3s@Y'
        '=BP?|ctGsiB=~p-tok{8{I7Vz8}RW)5VR0uezQ~t3joo8AIJ26msFVF+)3EAiY9esPri=x4^)+5RL|-rRL@^gJu6T>Gj~zRucD+W&mNELfqGcBqh__O=CEsT'
        'OF;0rZckTlWkL51i*2<v^+7?`b27z)1ABRH{-l=|JZY?JNeeE$Au6#OP7d;oNgOa8Y@BD*<@NFctlqpZ6_}!sqfzP}sLPpelUg8|Lqcgs$G=TNWph!~(;>b0'
        'HYpww0}`B@8}~K|a~K!T<p4?bZPHcv)FbG-@d9AjrdVJn!=g*!&O75}FcT2?kqf=zccs}wia*x-2Nj&l6t@lRw{;t=KefKS^Hg1*esF_-kY!qCkWbn9{(!Qs'
        '7sm^_#TKW_Yb-=<4nuikFnt0;%Uf;FWlpSP9(>YT-bRCV)&)nYoZU)ptDVoJ#8%X>_{Hs=l->RSn$L%puam{@5Y__B512WyRABbN^nk_7U`oK=0~Q8s74AHr'
        'FnjVgH$B{Rx-1q4j17zdEDji=#RFplW5{CK!0>G65zPUZJ}^~ak-)6SVIfaD>-qVTnl&EH&xXa12Qrx{*X3+?^L1v^a{K|7<LhWSZbHlPGgyvC(~5l;R_teY'
        'y+WvR*Rg<5abr0iP0R6JSdO2i75i*jv5!Nbnop<`Ip<)yb(Z;t{ZVXn$H*AggJw=IOV_1d-||-Yku}97NqhV*{4#U8k-eIx$Ft(}W)IFk%r_J4q~yM?D0k{k'
        '#%|>ab?l3r75!DJS0}}1sTZY&Uz_@barvOJo;x#qnUa^*eYVrDh|{sGX+>e-(NonKyTh~QyDtb=P@1D<X!B6feO1vq#r#eCLJihwwtSsEv{_^J5#K82{b3iA'
        'p_y}{i$xuRClcnI;HU$)nq2~p^o^<?wY+8R(fi$xf;I_LBRGnkr0mWva#gfbd9vCm)_6uyWVm?hX2$)4S=#Q4!qt@gwJzHbVoivFiaH@#QwcdZHJ9zA=$`VQ'
        'I%()k9_v&y3=d}My6cCVD%ojWhRQA4py;I{SnU*VtR_efzmQeQ;2ccTbzf-sfs%te&n9WI-I}6}PP0{nMdil`IYfvF5UugZVN&-@tfOd`D|fS#!3oz{qM}<A'
        'H%n={`<<xph^$Z7(feMaVzxRdmQoTGuA%j`y1#`be3af^;=#G<QV~;<v{NM1jA51faINNfBsV07th{BCZz|av#S8Qr>YZ6J{(>cX?%Ki=@y63C3~iFW<f$__'
        'H%*jPbhjrfC{1UThJ{BY?Oau~mUDGJVOx&LV0OTCfW-l017iS-1I8vyAd5u;vj(OOES9j#h_)G+0WdXLj4OAei@+GoW!%3SfxQse6oHcwSQguDlN8CLJagu#'
        '2)EZ#o+~KNNoEXAaSr8KNO@*?zd}|(eQW3G4{Dh)T?$T?xh91=lKs1RA$CJA9+r;?`unoeUNGC+JnZ^h%F9XwPekWV$1qEM*;bk^$xU$~uP-RDN!rEpVQ_Lx'
        'ma6DFC(luu&Mb`%j}SarSG3m7e}Vg%G;yr)gYtS=Yz45B!0dtP0gDI5CafFS7qS?o)vj+oVf&5|wi40i0h<DB60ifZSR61!I|Xb#Fg;-Lz}UbTGT1g?M!;qO'
        'I|9ram^LsB;ku0s<|}uz6oFF^n2W%=2#i5r$Nd`-SO%L^F%nWUI%P(&Yr{<`nUg}<@Q&fK>>u}8c}th6uj~<ZS(SvfNxqe|IsJUyO(dPGd}^?7;Izj-`$C#V'
        '{SEgvPN@$)s!&FW&ahx`9@oCT(^~5!cVn!g%lDqCG+k^)_3k={vYzq50(b42L$SuOUf<ay-M;27i=_gy2c`!s9vGXjpMZT1%v=VGredyHcZ{$Fh&BzFBCz*>'
        'g#lY7iy>MpFdJYDU~$0Mz!<>dWU!BbsRD}xW(`am7=~~bH}$iM>sjxv-|hHJqHkC%;S^XMO#8M_P<^^+Lw%E7Cw?*#K0lwOI=HlA$iXRc_!4gnY{(f^6*Q0X'
        'okJ(vWwXg5e{CL+S*GnGv)o`pW~ooro~25kg;OL|yP@^}pUsQqZg_Zd6Fm8BJUJD6)^SR^lP#s)FpYdtP%eut2X+#eJup3B@xbsN+JWtn#VDUncPXESJIKQY'
        'ixF)WgR^o{(yF4H{(pPb{i9WH(%?DG^-N|D+v=3Fb7OqS%4<2-^(1>edHdE6^;VWYJJsKEA?>k6dx?YHy`b`#^8&&63v{W_nD7Gu3jH1meFqBt3JQG-)nkq!'
        ')uXdIup=_qV_kWh9VqlGDD+1Nyc>bd5Ey<SfFInG#g;KR*T~f`rcqj%<m#SqbvrVCXEOe(a>~5G>=mK`bz+?}X;s?tHVJqsckxno;Mo`B*=dGnrc=cWHpAx)'
        '7QDoIPt@k=N%lwb0@e?`P_5`V)!(Nttg>itbKqPGDla>qw0ZE{>GiDiZno9w?amGHA(q8C<1e_2c~Fh!!JNr74?1I3Psgmj8MFE&%<7vkt1q;X!7yE?V^-gc'
        'S^W}b^-Y-77b02$Fk4v+)Ac3H>YFgDUqrM`z!n0-tezezgH`Fu+ib#geG&JsLSRn>#;l%>S$#8R^-Hpt=^H2UH_!7LP$$;W7IwK*h@|^7N*^;vgT02_Jf?e`'
        '&pzV!gZWK!Ug~yNlSQmXlg91!CO)irvtwpz&R$aH&ET9nDp%7bccUS9b5ibRtK7{Ec9M-o5KTzS2PioKPbp0u52-#YvuR4c;6an~hLT2EFfiUYVL9d0Wh9@S'
        '^lfor${V}B+$Oj0%G2A2y`1t)gF`>C6A61V-P^1CC8mZA$pwXn(p)MAYqIuu4UNtg`1}gX`23!UTYE%S<q^3XShy!F{2DC07N+YBZ#IKB)3VO}LbNOf3$KNR'
        'cL56owgMO|yb@0DsV9SJ0Q(TwBwz=C!Rb5T^Z{`C<u)>y9<X>|Y+wvvaljDmBrtnf%o><BFbp9N(I~OkTeE3^i7NxipW;dusRaJK--%YRD|2%SbR>Is^MdV$'
        'dLNb#3Hn>I)1EVFn_<`KQXW$xs1}{mjA5qJl6Rhq^Y{yHz@NvO2Kb>5{1A(_ba;6+yu1@$9sn=Tlf|aI-OOM6Jtb5SII+$y-c`994?Gl$9;%j>WlV2)xf#5C'
        '4!k@XmVZkYGY6Im3~Tl|ShGiCh_^7r7GQp|7#8CxSd4SAX4gfu>A;kLy$3ApC3bXbAZ<HlRy?6?2TNFrZ3ia>+m0kNY&%%qKD6!dsI8}M$E_SOZ9AfP{^Ks-'
        '!t8}`aR->KKACMTE$3L?aB(xZcnVyc8!Ll7lDpv{un7Xg#m(U2DR6NvTwDkjuaL!le|Pp<W1sk*jc#!jqxcNt`5q%Xi7~FAk31=m7AveSLp;G2S@5Xb&G(Yj'
        'g5VLgXX;Y%>58%4h5yjl?!sP*-9=eDb{E6TBx75W^J80*w*Ij#N$M!JBrh+*+T22}hAnqvEq6ne>Ka7rFYy4a#Q0s0unoA14Z&yFkCahXYff=xK@+)~_vLQp'
        'stEaA^s&^;QyK8ixTcx=9;d2y%|AA#TfFMraH|*;W$Y;w_V{jX522|dFD`R<4quXH5F8bKOaGRAi%QE^z3MIJ{EqlN*n4wt#V=p7lv*<SS-S4^36{4Q_rr}B'
        'xa)?`Qd**Q-zEu1a2&-YDmzyv#Trj9iV8n5btmKgK|&T0;;(fd$6fYCu8RIDPgW<z8_y_84Hr*+0z{9HWlG98cvB=~wW2bPyN+c|EeZ=iI8~ith=Vt+a0NmP'
        'ZJcoMwt)}<5Y?i%@U*D{9C9(-^}}_P?6eGV$i*ha4oF;<3Ly!ETn^9DcGn44Q!>!HY~!TlZe3)nXrQtg=V~fNk%Vl<(V%rv?#oU}xVP5s_$+3)w@U88EH25p'
        '?1$<_W=eIdAL_chDAqA9Lw0`I(RF8rn<{zXgiYBUsu#`<alDuuer;+s&JJnQkeD>UvNWNOn{Cy&y_WV8E}VSYV;tepR>GInMOzG}kXEwSi*pDTB?Z#XL;b%i'
        'YZDi_n<Y3dnuX({C>$4&e{+^Bz!@0|_&$n%r!1BV%pTb5qqO^Qt|!3!fi084-gK1qpHJN0aFq5RPu$*gl=gckZVf54V=&2IiXB6sFLn%18?nWBbOT$At3egC'
        '#n?G0q%B5iH<z{;G8g1d?2zr>&f+Gp9)FF{Y@8H0vCfw`IFqyS!9y*@L(Rdn({d~cr)(U5WL%8bRWFOJ0Co}>Qt6M3i!sD{46z&77qS>q*@sl_Ln>Dy+B{%W'
        'fK38+Kn8n}-d-1K`B1$>U0U*R7flMuqc!CGrjksW6R_L(XJ2)H;jOT?^!Ctbg))~4>1^dwBB9h&eWfo~>Sef>rmG9z(Zp5x6Xm_*XUcoP-dI{!U$>zZ_BL8;'
        'e`rLj?!z-)V<~bs+@g&gyHtc5{`_*OexdRKgOhet*L`7tiIT&Gv+N{WjaNv?F+wP{l`J5X+JN^7@vtF;vfnXtJmLrS@Ps-MmD7&M-B4mX6c@NJARnGXR{c=X'
        'ecVyHuWxVNlsaYO(5JS3c0;2N6PgA6l5B%wX8W**W28&@U`d9m=v+_CR(&6KlV<*g`nUqCz_f35f?r=y#7_E`?N1EOp0v+Zbn`aQYHX`MRda?a<<>Eh7HtOB'
        'v}jAvwjpd9FhyC64U7RS4j7`v0<!_e02U{U(SkDJ45EDk>?2^Rz#@TJ1Jjnlvf1)B4-j}40-GRkG6HiESQmlgjjIwU`x%uCPC%Nj`$Yq)+O0gBqz+q3tt0KU'
        '@@S`3l|ZS@Fae@99-(Ar?D@4r$v7MyJvDG#XIc@hQMY;2V*kLohy6p60Q(0P6Z;1b=SJE;+{(GGga2#nv%~*2o(b@OjmIx9fa{GlcBo|>qE(cm`gmBxnc(zb'
        'HdP-JB`;Vfi=md=f$agd92ja@fReXE$>XeT9QHo2KLSH73sB4VP|G-Lt5}Si&XUFAfx*4+!M%6Dy%!_e31A#xy0RGDdk3EF3ZjjzL$M;oK^hAOX-NWW8H^t<'
        'Z*v9rA6t{}Mqo1pPC;N;`8`<qj@KCZ5bYG6RrmLq3LBC`3U1}NRFu^u1(H0w!iQ_+=24s8-sZ*0H<j#<=81%-Gg)0@Fl@aGX8+-YI@4L{>T)-jwQ+*RF+f5S'
        '@HXz^rR~7j7GrF)WHBT(0b?6GDtio!4-B(*I%e(7_A=PN9hJTPM9o&-6SYWrPt<&qN6QLFhw@{j|8h&WatoEzJ&G~N&){4h$>V27b}qcR(8yr8yYot4OGd_u'
        '`264oasBgv!7j(ou7*A=-O<(*9Go38^8EXN&pc~7^ZdnEI~TQfi#CsrCQ6_8Wfn?n+(I8LE@bx>HYlYuZTzLFJN$d!cSn4`C~8~UCGi?O@WTtgN1@w!{AHor'
        '+xh!OZ$4XbzN^Wou)WLeUQgOkOyQD(h_1q|$*x1Eo$_37opuTt4j@&tkoPonxUVNvdM{HtI4OOb)%}j;OHAu(PF&jJ_Sx4v{Z9lNRkaw6<UbOB&$(aF-sZMM'
        '8lv7*`gHklw^yHLh-u;dkRN!Vu}!7TblJVm`-P{wdUgh!3?5AB8Tt8=Wb>USNejJ}?_#X}67mc4XYO=qi_J*?i147)j}fvbq~ae^^XAhj!zlw2w*@oYDn^C-'
        'q<)`nZxzKJ`J{ebhu6@P(4dgPPNUGl!^4>aOGiXL!zmXfDJLFmjgfG_A1%FGY*anC<;zDS=6zQCeZr*5%LWsE>PXooNlECt+kNTB1nIZ6LoNf{uSQGn-!$x5'
        'Qqq%C6|7URBk+It1=8}6k>a6(4Q`L>KU;nF<nYrHqpnP8OQBRGo%GH-Qt2Pw>1yO``^xj(cm5Zga`&D'
    ),
    'solutions/I004/04_instance.json': (
        'c-qz6&2A%Un%(jJ0CNw8Tvw@i&UxO5kau1VV8gxeuB$*$WGIu}N=Z#oHC5B7h3$<8{(ynm4hEi?g*S!`uLrhoX8PkY93=HYWlH*IR=EMYy1TNHZ;%l@e97mC'
        'o%Q?8pZ>`gU%a{5F1EKfZ~n;_Z~n#4|K*?k^MCr!-h8>g{p#$O<8r(HcAS5^xVRms1HS6p$?ULrHr{OKXIHnEtEac$TwUC5*H@SG<+Qe))^fOgeR+MmonJ3*'
        'ZpO>E<K|)c^mzH(@!fiPF+MET-Gyw{Z`YTLi}}sP)pq`V@!ho44olaYt8d5Ed~vwW{rdey`EbPhtJQdS&-;hHTiLFcznZ^aU*2xV-Ls#a=<Xit>-pQo_5P;2'
        'XLWwDe*11azgfN;SGO0tD1NcK{fjStbNFRC<nG#c_xkeT#+&iix8vn<cdH(6Jv^VMN3Nzkr{}nf?&-m+@p`e@-fs4f(N2cPmBnVWo?e;V?fpr6ynVbJH*de+'
        'MSqgVThA8T?YQ}Vem0(8ZKjCdEjDj=kLmlDZhzFn&9mcM@9(=fpMIGi!r0waC;j1=AHMwDIQ&c;dMS?C^Kp1Meu9s2<jKW<W*pOV`jK&HI4O=pKYe%93%ldV'
        'MIP-AooIIam!1j7C;sE^6`u@0Hk{}7N`3xbIeij>KV#>7S~xy_bADbpvy+a)@lW45d2#2wxI>Qikx%NGaO(K8=Z~>-W+&~(hV$Ic$>;8z{-l2r&gXpQd|EiO'
        '<D)+BGp9S5aX9(uJI6n1=j8aU@eodbyr2FEJ7*e;-H#3Dxt-(B-8tQ7&8JU_WA~hXY#g%_-^H=}<(s<(^-#&Ce^|f0d_P`pZ=NeS4+lQY?AajC*PE#xKEK!2'
        'm(x|fA6M(ecDHhQdvS663cS6)0DXL|x0g5LX4m%~uI1=T?*q6$)%~k=AL{*E>^{ExF+UugV0wMltNT~=?x`Q1_^wfIH@D;6o!(3>biNsH)~nmY4nOJpF0C7K'
        'TGMQ4vo?OE`!l}TT>bfc+-$B6m;25A&1bha>&x-x=DD@?<+PK=>2H_Y`9l$ZQnjBn^!+0|*$4Y8oc7|crnt_&pI=Tj`0+VS%d@9LR8L<dKmBc<{<fa}w(U;*'
        '^o_PZ`|@hq@~f-O{A#(py<S`{zdyR)o5jV&{Gr)zc3b6UdowlpeM_G%`h5R{jx%3Q&tWy+7y2hp<+&GVfB5_Bi*Y;d9%=sczE2O_j^E9v^Y7lByX`tZ{7^9+'
        'cD}f{IXZ6q?s|%Qzw&VM{ifNh7iSmyA0j-o$G7LSb}_xci_QLho67OZuWuKt&9v2)Pd-1Ug}1v8g#D&^a`VmA&11}uLGM2V#^ta6pS!Bn)%(SI`Y~{Kal2!N'
        '8je55uP$%4o9Te<eEa?N-A{ZspYaq95C7rge)Qa)xv=fk#q><>K9<I>X6@-m)9#b-l|y#>`rGx@#luf(uf6eipM;C`#kBGEF+BVLI(xc4O^YXQ{=+BT?e+E5'
        '=CIq2SKg1?cUQX`-)zR+4!_;KS03Y>-a(hE`5~Q~H%A|#hXkhiv|Qipem>v-On;R4{m;0wxu*Y2f1m9>A-+2LK>6qZ(E+9dLI)Hb(CC1U4(RECfetu@14K!R'
        'k`yH=N>Y@hC`nP0q9jF0ijp)XX-d+Rq$x>LlBOh0Nt%*0C22}Blw>H$P?Dh}LrI2`3?&&#GL&Q}$)Y5Sk}OKHD9NHEi;^r#vM9--B#V-4lw_kM8ztE&$wo;w'
        'O0rRsjgoA`zF54xPC<4QWJf`E6l6z1b`)esL3R{mM?rS9B|A#8rzCqyvZo~b7n3v<F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU'
        '6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5erSd(9{b}'
        'z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$'
        '(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO}%{L)N7Pvqa+(8*(k|INj6Hdqa-^@vZEwBO0uIQJ4&*nBwzmip{T<Yb(o?KQ`BLKI!sZADe5pq9j2(m6m^)Q'
        '4pY=&iaJbDhbihXMIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ`BLKI!sZADe5pq9j2(m6m^)Q4pY=&iaJbDhbihX'
        'MIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ=iyjI!dymBzsD-rzCqyvZo|_O0uUUdrGpWBzsD-e=*5MeX>!XY}6+k'
        '^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k^~pwkvQeLG'
        ')F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k^~pwkvQeLG)F&JD$wqy$'
        'z1}Ca|35IN|Gm^79uE*5U^)P=q3D1{2Xu5mPX`Qiz$qMHO45|1DM?e3rX)>CnvygnX-d+RWGKl{lA$C+NrsXPB^gRGlw>H$P?AMS7A0AfWKohuNfsqplw?to'
        'MM)MV*(k|INj6HdQId_4Y?Nf9BpW5!D9J`ic9djCNp_TEM@e>+WJgJMlw?Oqc9djCN%oXvPf7NaB=(1%lI$tTo|5b-$)1wzDanD794N_wk{t5vpM^ISF;fvU'
        '6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5i=DrQxP*2'
        'F;fvU6){s0GZisY5i=DrQxP*2F;fvU6){s0GZisY5erSd(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$'
        '(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO})_63r)Sy)C*0$(9{b}z0lMPO}%{b)axk8j*{#s$&QljD9MhJ>?z5flI$tT'
        'o|5b-$)1wzDan_<ekkfNMIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ`BLKI!sZADe5pq9j2(m6m^)Q4pY=&iaJbD'
        'hbihXMIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ`BLKI!sZADe5pq9j2(m6m^)Q4pY=&iaJbDhbihXMIEN7!_+5t'
        'n4XgCDanD794N_wk{l?>fs!03$$^p_D9M4699~GWQJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RX'
        'eX>!XY}6+k^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+k'
        '^~pwkvQeLG)F&JD$wqy$QJ-woCmZ$2Mt!nTpKR188}-RXeX>!XY}6+YqM=BR7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPoo'
        'Bu9(nXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d('
        'v`CH?$<cc4UsJn3fRgMe$&QljD9MhJ>?p~OlI$qSj*{#s$&QljDaoFa>?z6D>1YuhEuy1EbhL<$7SYinI$A_Wi|A+(9WA1xMRc@?juz3;B05?`M~moa5gjd}'
        'qeXPIh>jM~(IPrpL`RG0Xb~MPqN7E0w1|!t(a|D0T0}>S=x7lgEuy1EbhL<$7SYinI$A_Wi|A+(9WA1xMRc@?juz3;B05?`M~moa5gjd}qeXPIh>jM~(IP}s'
        'L`RG0Xb~MPqN7E0w1|!t(a|D0T0}>S=x7lgEuy1EbhL<$7SYinI$A_Wi|A+(9WA1xMRc@?juz3;B05?`M~moa5gjd}qeXPIh>jM~(IPrpL`RG0Xb~MPqN7E0'
        'w1|!t(a|D0T0}>S=x7lgEuy1EbhL<$7SYinI$A_Wi|A+(9WA1xMRfG1Oua@)HcGNll8usVlw_kMJ4&*nBs)s7qa-^@vZEwBO7eAf@xH_8m37erm<|XXP;@|}'
        '13EeYV;JawQ#jytIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{f'
        'Ia(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?`co=QM@e>+WKT)<lw?my_LO8#N%oXvPf7NaWKT)H'
        'E=P;xXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d('
        'v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?S|mq{'
        '<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}'
        '7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL'
        '94(Tg_42=_W@=)lCT414rY2@;Vx}f$YGS4)W@=)lCT414rY2@;Vx}f$YGS4)W@=)lCT414rY2@;Vx}f$YGS4)W@=)lCT414rY2@;Vx}f$YGS4)W@=)lCT414'
        'rY2@;Vx}f$YGS4)W@=)lCT414rY2@;Vx}f$YGS4)W@=)lCT414rY2@;Vx}e*ntGwB7n*vZsTZ1hp{W;|dZDQontGwB7n*vZsTZ1hp{W;|dZDQontGwB7n*vZ'
        'sTZ1hp{W;|dZDQontGwB7n*vZsTZ1hp{W;|dZDQontGwB7n*vZsTZ1hp{W;|dZDQontGwB7n*vZsTZ1hp{W;|dZDQontGwB7n*vZsTZ1h`Q)kBQIZ`c*-?@m'
        'CD~Du9VOXQl07BaQ<6O;*;A4|CD~Jwud|CHI$A_Wi|A+(9WA1xMRc@?juz3;B05?`M~moa5gjd}qeXPIh>jM~(IPrpL`RG0Xb~MPqN7E0w1|!t(a|D0T0}>S'
        '=x7lgEuy1EbhL<$7SYinI$A_Wi|A+(9WA1xMRc@?juz3;B05?`M~moa5gjd}qeXPIh>jM~(IPrpL`RG0Xb~MPqN7E0w1|!t(a|D0T0}>S=x7lgEuy1EbhL<$'
        '7SYinI$A_Wi|FW2=`cMd*;A4OB{@)%10^|7k^?0<P?7^BIZ%=VCAp`g^#W)plA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL94(TgMRK%A'
        'juy$$A~{+lM~mcWksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oW}7Rk{fIa(w~i{xmL94(TgMRK%Ajuy$$A~{+lM~mcW'
        'ksK|OqeXJGNRAfC(IPooBu9(nXptN(lA}d(v`CH?$<ZP?S|mq{<Y<u`Es~=}a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj'
        '(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<am'
        'lA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`'
        '+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+'
        'hNel5zMpz}W!>}ucnL)ZG&-Q81A01OpaV|f08x;y!_g)<+5|_N;Aj&ZZGxjsaI^`IHo?&*INAh9o8V{@9BqQ5O>ndcjyA#3COFyzN1Nbi6C7=VqfKzM363_w'
        '(Iz<B1V@|TXcHW5f}>4vv<Z$j!O<o-+5|_N;Aj&ZZGxjsaI^`IHo?&*IQmnDUZW%%CD|y+MoBhGvQd&9CD~Du9VOXOk{u=4QIZ`c`MSFJYK1BK!M&)%6m^)Q'
        '4pY=&iaJbDhbihXMIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ`BLKI!sZADe5pq9j2(m6m^)Q4pY=&iaJbDhbihX'
        'MIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ`BLKI!sZADe5pq9j2(m)F*bBj*{#s$)1wzDaoFa>?z5flI$tTo|5b-'
        '$)1vYU5+-%(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?C'
        'BuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>'
        'v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt'
        '<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~'
        'Hp$T@Ioc#go8)Md9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zb`+9XGt<Y<!|ZIYu+a<oZ~Hp$T@Ioc#go8)Md'
        '9Bq=LO>(qJjyB2BCOO(9N1NnmlN@c5qfK(ONsczj(Iz?CBuAU%Xp<amlA}#>v`LOO$<Zc5^M2~Rwk}vVognZ41?vsgJ6P{weSr1T*VhdJ8Uoypy4ThrKSO?o'
        '{0#XS@-yUT$S;szAiqF<f&2pb1@a5z7sxM=Um(AN{0j0b$gd#3g8T~dE6A@Pzk>V<@@tS^gZvug*C4+J`8CL|L4FPLYmi@q{5r_5gZw(kuY>$L$ghL^I>@hs'
        '{5r_5gZz5PuZR44$ghX|ddRPb{Cdc5|LuWZaQsZ{vx$8+vCk&<*~C7Z*k=>_Y+|2H?6Zk|HnGnp_SwWfo7iU)`)p#LP3*IYeKxVrCidCHKAYHQ6Z>pppH1wu'
        'iG4P)&nEWS#6FwYXA}EuVxLXyvx$8+vCk&<*~C7Z*k=>_Y+|2H?6Zk|HnGnp_SwWfo7iU)`)p#LP3*IYeKxVrCidCHKAYHQ6Z>pppH1wuiG4P)&nEWS#6FwY'
        'XA}EuVxLXyvx$8+vCk&<*~C7Z*k=>_Y+|2H?6Zk|HnGnp_SwWfo7iU)`|LaR`9+S<<UX6+XOsJEa-U7^v&nrnxz8r|+2lT(+-H;fY;vDX?z72#Ho4Cx_u1q='
        'o7`uU`)qQbP42VFeKxtzCimIoKAYTUllyFPpH1$w$$d7t&nEZT<UX6+XOsJEa-U7^v&nrnxz8r|+2lT(+-H;fY;vDX?z72#Ho4Cx_u1q=o7`uU`)qQbP42VF'
        'eKxtzCimIoKAYTUllyFPpH1$w$$d7t&nEZT<UX6+XOsJEa-U7^v&nrnxz8r|+2lT(+~<({9CDvS?sLd}4!O@E_c`P~hur6o`y6tgL+*3PeGa+LA@@1tK8M`r'
        'koz2RpF{3*$bAmE&ms3Y<UWVo=aBmxa-T!)bI5%Txz8c@IpjWv+~<({9CDvS?sLd}4!O@E_c`P~hur6o`y6tgL+*3PeGa+LA@@1tK8M`rkoz2RpF{3*$bAmE'
        '&ms3Y<UWVo=aBmxa-T!)bI5%Txz8c@IpjWv+~<({9CDvS?sLd}4!O@E_c`P~hur6o`y6tg@0-|b>n{PAKI&nw-9NBiu-;(3gY_QP2UtISeO-{>3x7!NaUJp#'
        '<R{4Qb?7++J%^y@5cC{^o<q=c2zm}d&mrhJ1U-kK=MeN9f}TUra|n74LC+!RIRrh2pyv?u9D<%h&~pfS4nfZ$=s5&EhoI*W^c;eoL(p>wdJaL)A?P^-J%^y@'
        '5cC{^o<q=c$h-_e&#!*r5c<L)^o2v{3y07b4xuj`LSHz9zHkVA;Sl=5A@qeq=nIF?7Y?B>970nsH1$GLFEsT+Q!h02LQ^j^^+HoGH1$GLFEsT+Q!h02LQ^j^'
        '^+HoGH1$GLFEsT+Q!h02LQ^j^^+HoGH1$GLFEsT+Q!h02LQ^j^^+HoGH1$GLFEsT+Q!h02@`+QgQId_4Y?Nf9BpW5!D9MhJ>?p~OlI$qSj*{#s$&QkIT}cc{'
        '&mrkKBt3_u=aBRqlAc4-b4Yp)NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`eNO}%Q&mrkKBt3_u=aBRq'
        'lAc4-b4Yp)NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`eNO}%Q&mrkKBt3shhv_KEj*{#t$)1wzDaoFa'
        '>?z5flI$tTo|5b-$=9Xlkn|jqo<q`eNO}%Q&mrkKBt3_u=aBRqlAc4-b4Yp)NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0J'
        'J%^;{kn|jqo<q`eNO}%Q&mrkKBt3_u=aBRqlAc4-b4Yp)NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`e'
        'NO}%Q&mrkKBt3_u=aBRqlAc4-b4Yp)NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`eNO}%Q&mrkKBt3_u'
        '=aBRqlAc4-b4Yp)NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`eNO}%Q&mrkKBt3_u=aBRqlAc4-b4Yp)'
        'NzWnaIV3%Yr00<I9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`eNO}%Q&mrkKBt3_u=aBRqlAc4-b4Yp)NzWnaIV3%Yr00<I'
        '9Fm?x(sM|94oS};={Y1lhot9_^c<3&L(+3ddJaj?A?Z0JJ%^;{kn|jqo<q`eNO}%Q&mrkKBt3_u=aBS#-^BES!}!Y33k|){&<hQ{(9jDFz0lAL4ZYCN3k|){'
        '&<hQ{(9jDFz0lAL4ZYCN3k|){&<hQ{(9jDFz0lAL4ZYCN3k|){&<hQ{(9jDFz0lAL4ZYCN3k|){&<hQ{(9jDFz0lAL4ZYCN3k|){&<hQ{(9jDFz0lAL4ZYCN'
        '3k|){&<hQ{(9jEg{Sf;4A@ub_=<A2j*AJnuA3|S0guZ?Vef<#n`XTi7L+I;=(AN*4uOC8RKNNMCq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%te'
        'rl`Xdb(o?KQ`BLKI!sZADe5pq9j2(m6m^)Q4pY=&iaJbDhbihXMIEN7!xVLxq7GBkVTw9TQHLq&Fhw1vsKXR>n4%6-)M1J`Oi_m^>M%terl`Xdb(o?KQ`BLK'
        'I!sZADe5pq9j2(m6m^)Q4pY=&iaJbDhbihXMIEN7!xVLxq7GBkVd|4ROixMnl;l834wU3TNe-0cKuHdi<UmOdl;l83zHUW_tmu#x9kQZBR&>aU4q4G5D>`IF'
        'hpgz36&<poLsoRiiVj)PAuBp$MTe~DkQE)WqC-}6$cheG(IG23WJQOp=#Uj1vZ6y)bjXShS<xXYI%GwMtmu#x9kQZBR&>aU4q4G5D>`IFhpgz36&<poLsoRi'
        'iVj)PAuBp$MTe~DkQE)WqC-}6$cheG(IG23WJQOp=#Uj1vZ6y)bjXShS<xXYI%GwMtmu#x9kQZBR&>aU4q4G5D>`IFhpg!5`s8A>S%15@_{HqY**8yZyT=v1'
        'xZ)RA^1_M^=TYCDTic&W(sOJ3bIJAG+Wu_H@bQ`t=gVyN+?rll^DArlXl*rKFE-oT&G<}`$7_0J&9AKG#kKoH+wlDAA=B9l_dTRK)AOr&W%VxEX-hr7s>AB('
        '^Q-&wPH(E`SNG?gK0qH=&lcP5xcUA*UAO0!^zxElUdl^Lcgb2O{l`m(bNOWWc<FGi*-86&=@4jt(tWsem!^i3`gloq5BSWz4zFML@x}Z8#XIr+((>J6^Y&rG'
        '9Bqh)1--Q3mlpE;f?qm^Upj|hI)^{r`|HiP-0mfp4?i)Fmh|$HUtap)4{zM9wA~-?c=jT8D|&I|g%j<T^6Z`Z7f;l`c%uI06ZMZL+AaLBUw*T^y1dzL7VFFH'
        'e0lZ$`eNL!uP*1C+so<5-`qXG`ttgAJHL6iIJC7lXXQmZ&0>_!`q}v~%+AK;kX5Og&%1urceB;0#@Tq<mcwdUt<F|MU!%^4HaqX$++W#t{O;&shvlidZu&8%'
        'HTTO}&H7XI>Q-%ewo(n}siBtrX}?H2JBt=MYv(HsV>_Epd8YB<VQ;Q3z8yD5kGvZDGtKN(4ZB|}{jiuVrpHlA%fZVr_F4MbqVs7tdh8d|jSEfdt9ITmA0Bx#'
        'e!Cw3{OFNSm#wXa^IDzH+SyR!nTEbU>sF_Wu4bC9aydIa^;p9&Ob<O><<PwBrpp;l&lhbxeR$;M)oOfv+`Htb+kf{z{`DXJ%isUwKm7gg|MS24`s+XZ@Bj3N'
        'zy0^W|BwIuw}1C<zW(~R|MRbY`<MUW_ka0sfA`n__3N*HK2xXZ#{c#=|M<WD-QjLue?4pSyEHb_N9wc@Rwvir|KE({r(fdH4x9$+dbQZ?z`Ltl*7?}C^Vv8o'
        'XXoQtXXpI%Y+OyFzn=>4V%BFh)@<m{7X4y2&K9+7<2a;O-}}`4o5Mx^@G!Mki|g%^t#P(os?W4}yJ_z(&Svf0)03>_c;@BlP(B?zEUKHfyw1mN=vK3??}kOX'
        'v+=aAsY*WV<@Nh<ezAVPp57_r^qf{VyIRoA9^QuAcbjpszxClm_;T7ySJ%@$*MG5p*7K{)d~vzB_<p-y&d2Y@<?Zg)=^oq7?f6jRZZ9t8yLZm=YI<E4Z^!vz'
        'SMHw8@k{ZuCvWY;p(nq*nI7+P&pjUSZe0Fqe!aN48CM^iZ@gGsPq!XDEBPdSms!oGzmn6_hmrX9c5`*Mp1+?q^TpvYcgO$Yeycoe>*>(_F}rL2`LrkI`zLk%'
        '?)#hdaxp!-U6$i_*Ne-W_2cy(-rL*7_V#AJd%GMZdH=TG=QS<fUT$~kAFn>{t>gFCe(AZVeYbS?nK;hRr<Z1T($)O_!aqKE_o9ryzTNf0@p3uNuQyZdyT?6W'
        'T-<zc?DXuW59R&plZ)A3>1Mq+yBPOdWoX@(AFN-jFUQ4Z-yKr<aP`->i`8a&p3B`w{fCQh$IEFSTs*gQbG19)?D*CnKFDJCdj5ZP#jC6L)9!xUh(ist4`1Jh'
        'x4`!M>+!I4Zhpj5Je=yebA0stU%BAz)y4E|r@gZ~cKmAAo-R+9Ili4fzTmL;i|^*&uCFfccl*>?r?+eChMZ1sS+`jmztRWyIbW<Vrp<l$9Jqf2%|1S6>g4;k'
        '^fynJZZB_cudlB*haLUl>ico~?rOI%4ba^?>UO(3)kE|*(}&(_en{}<&Eq|f!+CRc_RHxFv;KDXoWDByiSe)%E~n3^cURlT&%odR!(aXGZ~ppce>R)d&+azv'
        '^nP5wpFUk?)6X!w&%u+ofAMg#9}fTU&2ck1+8gf|*VpUIxAW;!bbY>l_^jCXs6YLa>A(L6sb`_I'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-pm^d0bQ1w#PeKQ3Q>G;)GxbS8+g@QQ!iC1PD|qf@Nx)5JiwMH~>knq7;w<i719itzr?GN;O1<v?u~9Vg(sws(>Ie85sh^ByX+s-j?)Yi|>8jKikFce9z7~'
        'XP>>-`K_&L%=GE`DbM$PBsoa)IY9OG($-$LW?!Jc-v_6f2XZb~Y)|74B+wN0nzFW-NU{u-BCdT%`YP)D-W{K--{pEI&mL%Le$lgLdz5+tbNh(@^>DA@k)x8n'
        'D-6*KPOIb%M>5nS8Sl;&kGImtMP?FFu0(i+Hy$&5mcg$!le{sbi$)pZp;k$^K=L|{G1@$y8veGuUE<kuB~H@K6TfkkyeX6L8E$5|49SBkmbGTAgK=t*u}aYT'
        'm%E-+Tw+;i#yIGw`WhPr(O!0Bu#z2?8Xx)mBenI`o1*2FRMxHEwX382al#y;rHwUHUPEQe`b)cZRXk?SAz9j6v*q=Sd}uWtmnz1ph)+7cuOPF&BWY5;WvA#G'
        '?W6r!nDJ!Z_bY6i&Sxy6{4ANXnf;O8r#>@k=3QFxxl??`KPl!D1!l%33YksN)9|saIelrx7;jyItg_{IM9F7m%@>z4KX*#Vu%KA6XP_Wn`>U*SbuGL17Aqoi'
        'w$t1UYkNx4!gYGoeRpdjGUxnTV0SJ4L%3(gX6x$hTlhrxdmo$X^BHQC<Lr~Vv-YvGNDQB4PC=*5_E&EaU$fjiR^VqG-I`()G>>N#`pcHLoxb0Fmtv9fZJUAj'
        'XG==`ACV}FE%klc7W_b-TNY1Y8=mxia(CS>7U^5HNZkN=qf1dc%hdo;0EA`(h$SG40qKaJh?J$j4m#8LOx-cX(o}rvN`ZTwaujXO{-}BL6XMJ|yH|BRv--X;'
        'D(tPfqqkB0njNLi9qn;PjUVKkau1llZn?{1>xbn^XXoh9N`3C0a=%>o=`xqan?b5W=?F*xsz}*9tWcUy2&9!p-A!>1SiVlvWic5f7m%FWjz+l$Xrg4>+fvcq'
        'Z9B5`e*5mY`l8ci50>SJu8cctwL`FN=~~v^{``%e`ccjMkK8^*xYhOM@OF)mffxMscD+j<ws$l2%M%MP&!TDM_^{lgLZ1;`UR^xn9+eD1+g1IF#KJ5JO=Hb|'
        'IMxW#?ax<LC^^ovqm?cyjdthT<g2^f-g>P(F-G%)^2GWTRylVaR?sv;Y!kHdoub{NQnz;4_MTRE*>OdeOW1I^0uTxyK8UaYVFU665z<7&5)c(Y?#Bai5|H(X'
        'r~x7m$nNrq2%hNsTM+i${$zK4V$K0t>7ko9Dx9MtpO-u5XHjxSJ?r$jZ808=9nt<Feeqhw&#qhMjQZ6naN8buYyj~PiY+M8>-zIe(nrKaH@d1@cwHl5&xC@O'
        'w6&qF14SlYBgL(up~b!7Ji$m<gOEPZH}-=-)Y3S(dq7yk>3Yy2u*x|+AcQ9(2v5*z5f+y#4TKxeN<&*?-T5ttmV@3rL5eCXh;`5GDyT?2{LjYn#KRWYY-)r*'
        't+BDe#ugiUY#bUZ;M7BSYO4E*!>`k^OHJs~1iMs3{WwU1W$%)lqj_5_a<;xrB;WxS9w6cY?AGzGBy|@JaSnmoRy2UO7m9c0*%2)$p8pPsf)XoBnIZQro=$=u'
        'iz<}N9{0gOMEUvCO5=h;Sz7drMi?y1=9Z4=^j9NlE_ZTHy3e|`kfzt>@50QYx>)9%^q9q67!o|tH~b{`ZA)WM_vTOfi;6tQ6JZcchO<KbbFa|xXiYB2Y2#0e'
        'ICW0En}U&}uUrHzo{pk@EUjO1^|^#Uf>-enC`>76qbtR@2k@e;atggl)m@r$cO+=_yX2QE39?)}Y(<Yh;1YPcdF6?tng4=!-hb9Ang-qXC;0pNhs#~sx~83S'
        'k7`|{4dOu*OF?YPErBuc%3CIlpdW2osc0q4YTgV@lqx_vIGN<!c4bTXe-0kQi^49{QJVfv>H28p657+Y&4*C4L5+zR5wVKDko=08#qIuc!r!X4@B(`J(!Iw9'
        'TaF65wu^6bTEs`Tg|%ENXsgSLe)LB0vbNEz>K*@l4{uQGURtTpfbGr~$HE+y!1EV!U~=<d{)-RLG)DYk{xg!@qeL5Ea<{_dmcZi|9)iiugUKyk0?0tT)^KR3'
        '%wasqV2XhNmJf#Fl!BG~xfkFC_Fse73~#Y0IR-Ag65eh}C(LI?AiUx{E=;Rd_usKt_t??C?Y~8QF$JbKqq<zljF(`YGddQlODnDNzm%Xwr!R-YgNuCNJ#V$q'
        'bV>Fw;y!EJ99!{pkBdW2$WLppb*|<J-L_S@`3X4Jn4G45|Lq$7+~(FFY+Gozc)JsCzX)MGSb5|@pZJXPn=_4~)ma@APcY9h%-R*N^=PF^$Nkc{<1A?uU0^$n'
        '+jfmf#)C|d&Y?t_Oq#*Z8vOmB6&_50gWFM3<`VqZ|AVICx%=}D+uIM$!}4^_JVA@Ee_Y+=Rq(V9+oGzk-J|9&gmv3rcQ0^0kMT5p?1_Rs;l(t_NFDK6gthmV'
        'xuiJL%9Xqm7t=I;fJHvR85a3#u*mO9RC7_!YNCa1>_6@17gv@_d(g)(bn@exEIo98HK(lIf%{_QaMKD-)6%#NFU~Z!2V9u||A4sz-l$X>W{Ais1$>80800H8'
        'Fvw2(V31c_he1C5Wk>WO+tswv4VRU<ZK+#hV8Pw|?}+cP0!G^DK4R;UI5n9RbtqSbyLGMCa+g<q`{CiyD`5$juvuFCkMuQN+GhDW<lNP&PXR8^2>W$_YdFn<'
        'pMQbB{3&-I|4TFM>6klz*#A>*TTkl@T4^0msUtd<p;fNrCD{fEOPsyTB~0XIo-;bmVIru(UC1xCK`>DYRv^ek(9OS!Q{=^IN%Ifo`4yS8j?kNrh8FjUZVr!x'
        'H41}!`o?YudTJX74-C|0bGjN^awnbudA=nVvsxD1p=c!}1|AzFlFOPFT{~FqUEs=vPhn!v^&kOwQGS#11uzyxtuTE>FntGLwuLg_p$lPlx2VGG7Q@sNz)%#K'
        '$sl;5!4v}tcA+@6AlK6i1|k$PGylyntl5oq^Fj1Nks(djMR<3Z#^`JD7BQE#TEney@ZbT|7yTxU1`Oy!77K*~^rl-dyW3mfu&Tgs`ERqk_x^8_TmKe~cD*5y'
        'l~tLO;(j0mp7L;Q?s#ouPqx=^HmA;w_sY#bmqUNbY4P+IUG*<2Y8iKKJsMgxoK*~VqsJwD!U@6gkbahQL<^ligWUAg9MV!S6Qop>G*Ke|oiraM%xA%v$~^v7'
        'Vu93*k^xGTzmpVEvIJ=uFV*C)rA@qN9kxU8X*RXM7z4{G1%+OfqOQh1iRidj?m9ubzeM64TV<RYY`Q2&n!PH#V;(7|A24nV3whc5x`E<tkZuyB%-g)PBRaHs'
        '0k_T5z&fX}E*73g@Lx&}D8bDKx1(hEchX#xK0yhFu8tD_cM=&T7`k8<O2ogDoKTvFk`+n`e<x8;!t1I=N%!w09hBrzf(KkziI*D4@VIIgoG9$sD$2}i@;dv<'
        '(c^{q<`;}tD+P6z$DLfbyfshLZ{8OLXNqf_`*ZDvujJ4so&w+OH{qN8;v~Uh4AiC+G&zr`zi)E`9>vPWa-~CwFl%q!hpFtb8)kOS53%k6E)6i$S-#6<us*~>'
        '5Zi!QDq;?ZX(Gl#tOBs`fj<5ZP9sH}vIh<gf|jLgH|&Nl)!V(Nr*^;`Qa~?!syl@+ArEYTFR0TnZ4cddfIP4prgQ2K@HOtxKt_xxgLxpf2C?~w#Z0ta^Uzbt'
        'IJ0-#uK#joe_^}+%bEH9Va7@YJovybmNdf$zGwhG@CO*+0>UJ>VAT+|f){9&^n(`=A5ukB7>{TqqNY+*4N*lz;rSeC6pn~~x$s?EYYWA@lvfn_sEt?Dl?I-x'
        'KRwj1>MWPh&o%Mt6m!9<ofFC&P|k0IhAY!RvTibiMZI5jxywdDT!L1bu&i9EN(A$|OT3O&8Yo#Hi)kXpLaYL?cEkb@Gej%}F$Wn;6MLJBm>goCAa)Ef7~cN$'
        'Wq>)x%V1>0h=?%}BO^vcjENZjC`%TLM$8H^b;R%%u3&FYh^;_uo-9T}46p49_EwFU52i0T@U~Ded8k4wHLE&!(w$$WlcMJGc2M5CTuHL=&O|xXFZXPj^CJ^Z'
        'ogL3u(B!#R^r|UPYRvr5m{m!Q85fP2iPV^NNsU?4|J|4k^EYe%-1hZwK+>*&pT`aDe>9|qFDAJ)<(VqXUGuH0Y9x8S%eA;WcVl#F%cyTkm-Mu2f7l)mc*Kd>'
        'dx)zdw3k!WB2?sNsy(!Eoldnbv6!wyP_{@)$eUMkD&jICCjeOyVI*g#_K@s4gX&PSb$TG-j71U)kQ6{ViPs{uHK`haXdxm;H7~K9K9jJ`!ZkjRP;x9Hakerb'
        'dCLI#RBpf8DjV0CfP4u^t%WNyPq~B{aeej~;<XcbMC$4Y4MfO*kV~wm+Y$5;nFC1d>=3)5k#xp@&FzHt_Pk%H{B!;Z;=#Ppha6kU5!dj}OLyAbf_sM2BTG52'
        'lwX-C#`r(Yu3;=yZoTSuRkCqau`_2IaA8^O2=44!;=>bpB<h+7Jvk>Kmz?yhic(TT_akJC1hTZRrzb~bikgV_eO+qQeP)V)9I*k!5|E{U48{Wz3CKnn1Wz=W'
        'VlakXC{8JuD{N4H@8(oQl*re*<St!*Idz9wa)Ne#dZkT0j;}S0uRf0N92nnN7++r;JU1B98z+7b^4zKgWfnU*83S=A?)gz#RcFRFvy07?7v9nfXROi<**`9J'
        '-P>C`B+7qWpWQ9oc_Dw|3CAL$EOwfgY`T!YjC%30YrOWBy{l}J{-LW(w4b-ojzF3bt06b{#62crWW<PwF%csJc19M9M$8H^b;J??yN11OLre=XC0UGw7z;7%'
        'troHUi0L85MvNkZ`C@PSh%G{FmYmaxJvK=zbuCN2xS&GFm{A$8?Y!5IV&+*_ncZF1bCatlI_zP<$xzMh>8u@U4{mN^({JY_yH&^41qbdQ=il_305=frvy<W7'
        'x@m-g<&=WEH~CiY+XTQkHy6S<`!(4lxf=Kp?XN8|AdqTf7s<`-xfdG|72Iwui;)5AN9+({8xTuH%mFb?#8@(zB4VE*c03|V=na4Nr<>R$6*5MaQQO1~lZq@9'
        '9i<`}MWU=IsvR24R~gOj?%JvI+O4{(Y|pQpjP$t5pZqCis>%OqWz$XdKj!I)!hEOE_m7X&%fFp?0=y0?hZD4ak-u$|w0D{((O&mse*%g9F9W%`l|Lm%MD6(%'
        '##!ez2{9I8WWZX8_Ik%j)T=7Ga!!?B*(B|o2E(kgfRMrdIbQpz{K<&SJ=%z<0U|#UsYjJE#lR2)%P9q$biT2A-)8!9xTgrb^%A^wD%|>UZ2~E6yW(<c+qvP%'
        '!-Eqi_{2c?(@YQ3N1k6l-Kh}c_9VA#u`=h9SDeu*KQeD=plcJ8Zqk`os3AJ~kQ!h&KAd!??aWZmy2#Si-F3g80FzxIW*JpI(kfm%;f}gZQaLq&Xy1`%Lm<&y'
        'iE?v|R>5RntV~9Xh!_(wvJ5s4v1r7s5K~7i0kDhM+ZM$BA&XHEBO%5@414<pvAu}tBF2`%O7YruU~lUXTY#86VkZ%^L`-c0cApAaVDSy|6a&Zyi$iRt6qHks'
        'NQ^{gV$&;Gg4D3Z`o_L(dDYbUk;fIXs#1asOP^o7qoH81#4q6R%h%uBNmlR=7=26?Z@UZw{y{Yi_}4x#;6LdSNDIGOC^vVOHq7p6N!BHsKDLMV;=_#Jv2MhI'
        '5Hm(B6)^|IG!bJVMwY>*A$A-w7|@R&!s`9uo_N4?us0RN<Yh53VnoE4h+%K%5VJ>&gcwT}!)q(R-nJvQ3NdBGVi2=JOkD<RK+G30eZ-Oxqaa2?3~!-;EQ2W^'
        '7KxZ8VrqbOiYSHRZF~E3ONKcXfsFY%JSDd9!9h{><EGY=J^m*;#m4RoEnR`&`MBE!E^l^S>x@cK>~E*sg;U@cR_ekyPZ9)To`{@M5M|*M^WF^%>V*|BsE<!$'
        '+Pja5YBwY*_IgNE6cxy48K-11%xCv8?Y%&ZhL{mzDTp~B24nxYrl`BD`etTmbzI}kF>x-b#svN@%nW@JcO}3{a7op%J)@s&mUfTQ%%X3MO}?oqI=s*z*m0b%'
        '>-Q>csNJXOi`m-i{8mm+T40b!v_F+>OCa5&K(cPnfN37!L@v2om`SAWX!?SQ7+D5WLM$3FE5y{P`<mv-IkjilBrP<sDyb=4LCCmANzm5wi;l<)s3zLSCX)cs'
        'MT86pq|!nkL|A~ZCnB&~x9`DTAd?nC-o6KUTh9*`^Z*@1)FvV@b^!%sX%N-Z^^9omZdOO4wvBV)Evu`#4!Me+Ln*mC9C(00%1PhP(hd;0M<Qx0Mb!{hKs49}'
        'QA<SOSruy>4}DT~W#%vN#KQJZ6I@DntUNzJHcMxlx3cJ_ddG`F-#0DXaeS;semrexFjHm7q`S*W=OwP{e`@yPBL5>U^3QOQKY)w8KIAuZ$mo^lVb1S)Y%Pmn'
        'e(OUl1hEZ>r6T5lm?mN@8B77O&k#F~m^uD3%z2d{nDg?+_@hf?F&1KE#E6J75yRe65pzIHQx?M%9fa3*6MOSOYz<=b5sN|0N*2T3ni2Cu3^Vz87^2O!x5!C{'
        'cNI+@!oZ|wzl1UI);emFG};iolt7~2xHv%`ZyD;zj2tfNu5(iC39Zh(vb0u^;pK1A3wm~Bb27bXI1gmb(h&dg;o3X>6kf~GdZ67D8;SPAd63cn2sU6~Ii+Be'
        'VzSlyHj7|5BV*xN+_`6y^pd)hXg`#<jzBtEzd&xTi7(9drTW&g7#Xm3!~zgAL@Wg{2gEcHW65B0h<$?CF~rRAmtoW+DKP4HNcf|3WicjVWW<PwF%iSwScs7k'
        'Bg$fK)f~y_hOKM7j<4rrpyldxs|EvRI+)$fSh_9Us5@_TTQghSMdfGT)Du;qZQDOCwQaRSzuC5Kscj>Hb#a7`(DW<hr249AG+Qvy%?u{BZ2#@Y-fh|N#FnWB'
        '*oEoTg5Ito8@SR?v|9poxcUKD<LE8$qKj_BD=$2<mOvUA^ppiTlQ;a06)@Y=G#lWveUR8_lXN(37tH)BmM?tG9bv)*zCCR>%<)|F2KZv%|M?A;Hh<yiaH%sJ'
        'k$SQQsT<qVipGsSwF79{-rbPjyRmxjhVtHx<)51gt_@ay3t0V?*kI0tH^=zB7Ya^#`&*fLaw@Z5mW4OIJzU%E`=;T1L8&+Ek$(DW;|*aqx_dhdEWH)eHC!L%'
        '>HkbS89cqVjy%}Do%W*lRlJtBOQgHeE#r>+4Nuiv9_1)-X(7Soi3M4fImbMf(3D=jT18WO<Xz$XNxFthLf9F1EB<zxQY8rTAmop&;zr+rKh~Jq<uE-|xV9m?'
        'J61L%CS>h$v7TI53BuL-L{`=g7l)i^4<is>yhFfE7PiNy+<hTR9akHi<3TW=Tv!OgzItc;j|JqMlO7r%B>o{3w=8W`^j@3uhHpIBbS%u&(>u*AzN)N(;b(5D'
        'nyXW_y1c7BxRd+oSlI1H8#&9;<Lb_JDR&IY(mfBIAXR#&sZ-mG2jQE&?%Wkfm5(+;Rt@g-fvl<nGdm#l2z;XVJgk<YBt&(kC|MS*ibwP$qB>Gk4N-YSy`{Zc'
        'BC7Hyv_RTR^81E?(jFt<E93`f<XV-C{%bJq4)K(#p~TSs{r>R9GTibA6}d%f4<{+p96(k1k01pD@}z;Es2Flr+4Bo`Eb6m=g$yP%411Y3J7oVTBsNopMN0rt'
        ';z^P7h_p))_aN8lGYOp*uJPLQOO8cwXDefUj7VJ*p&=Kjwu+pD)j0R*c8D+mVMd&oeTKLy0uVJoW~yDo;-OWE#dIx#vW06x-t3ZSK(-;GPF)e9Bxi@n3_!L{'
        '-%mJW;flpWcEsh`wZv6eh+7e%hX@uADJ8amY(s=laxx-uwmudQ)u<W~v*fhYd~E=+1Y{AR)}lT>PZ^Nwfc!a4|6O1?^;ABjeM_>SIQ;GM8asP@g8BjV-FY#0'
        '%p;$AI~b?59sK1vAu?HkW4JNs@ZIN>NDe%3ZAR8Zv@d($Q|6yK;7iWK$NH?tkiMtwMWd#RMvaXwr}B3!5HTafQV>I<ri(_6jV`AWT~4Pgb__8zYCob;`x1@X'
        'YV1uJv6+Z{DvO~5`x1@XYV7R{Vs?mWAjU+DEQ4iZZ`%;lLQDy<XvEN{{fI{G%LEy0KVo`_u@OU~_9Gg#FYy+#@keWAv6G0QQTq{%+B3X`KJhU(Flee(%Bgyz'
        'w|rH-lOGvN1{G3gncl*s+R}SwRg2ew9*#aN$=?;+@lJi@XSyh8<n?yi?%sVYt+xRe;|e<N*FPn>+{@ADt`E6hk!ZU<@~cc@pv@Tw_CipO!9i5cLU0%r48BGs'
        '$!2}=dpCYWd!mW~fy6uo8JdjMHex#rGc#a0RlTAxK|5hrlPtCYu~fty5Yt4Ag%}yIe#8zT*1DX&(Zf(^(pFY|qTqk?2Yj{9f3y^qOv6y7cEIyqaAqe8G*L{$'
        'lAa@$^fa-g$HK}V8H<VF+nNtEwe$UMV;#{Gv9*ZJmvia?llCQ=w3}ekYQdykN0S!pgjGxUFl*LDgbWDQJADv=4>L4r!POIyJ=hDDJ0VTiLYlsgCM{S85%_j%'
        'mY<0HUOsKWn-D^ZC}}Xj>o0}{```!#@5i4&T9Xpa!ux{-e5SXV6jei15mCAgqLzrNA}VSb8q8K{N~Ra<9S^Op;_Nx-kAAGJ1^w9FBJ^Y5fPQ7qY(WMXxMlqm'
        'G;qL!fpbM~@~1`{tqOdeS1yD3y=S)dy9;#x#!?VNQ#Kt<Sp=H05;Q)~5j%*Op$zs7nzBu3%G9y9IfzY1>=VR}A!aU%VQ&eD*&s$ljENYUvTxA4ZDPt`|3GXW'
        'V$q063yo;XHsLK?#2?)vi?I>I^6EEOUfqPZa1qRyjR_oxtod%za3`3v3(*U}oPDnj6JPb}H!wz#D|bwg!Fi<}b%jT5GMravAUgVr8t`XFb_?Vl>VMg{|Jw?m'
        '=l<S}E*Kxzg<yPE!E|4G22GhAnlh}?-FbpG%10JUMGQ@u9h$PsXv&_Tjp{}$2r*+B>;amx-Dt|zV{a;m$s;xmvEzuD%VOBuImGM{BO%5@3{BYs^lrPEGT3ds'
        'aA6#esPv{(^N7@dc^6CVm`*F2v*B|rg+IKQ)WH=y|K{hi{3w#aKTO;{a5aJY;BSmz{)tj1-%0zAbDPRe+JBIi_c3dxQ#WgO={Z*K+pNKjw6kc=9-wvGjV5kA'
        '8nhKsKQ?(tBal49wt_#4al8)`flr3Sz1B2Sx>@EVbzvFO-8G7Ica42hy1N!Eb!4xkyK6O4UnX+`?yfnZAIrquwJ&gYZ6y{4m9XMxixofIHp5Dsg%g^vOx#`j'
        '0(aL|Vqq{*7Q<~bCv;w!xV!cRmKm>NZ_bFVL`+E*!)>!Ku*`TBdwYu5KE!Z$EdzJgoG3EbKI}~ov4x0Dvb&a-d*UA5F!V#^-1g2hL+!y$O-%ajZ<F1g#MK1^'
        '+Kuy#{rt#go@JG*yUThCxf-IwOAI)dRR06}Vx<r3e~U3tn^Lf&X-NHjn;#Rj*ZDoONm^iV0Bf20Sj$|5wM>})0o7pA3w@T$V10;%AhrRqRKy$*(?pDg7+D7U'
        '46)-_WmLeb;|44(_AkRy<GV!%sfhK;ej<vjKZ$Nns>=2}=3GjTt32;dHd9SDZ)MU=^^X^8;HFx*9d4?PpTSMFq1Cvl_HyD0Q!mi%d5pQ>CFX)4miAM5$oYF7'
        'Pr8lv7dvfuqW%<vU$F~?DFt&Yaf{(S8_eX|n8_DlCO?I@e$OW9@UHMvSa&R&JS4x<n)TKW_2frZW_Q=^#PV2f*;0K@hF6@4uOEfCG_<~nO*a|I<LZfy_EH1)'
        'j}O=1>701NB-Ode%5HyIor^|HT4hv643ks__U44x3dH8gVkE>cNo8Pf)rk2Zri&OGF^UYf2Yb^&Oa(D{#7-h6t%JhnePm_)1nmFOuH}g?cT3(h`tu~ClJUBp'
        'wRNpwp}l2JAtt-qPJ20W4VCJg)Er*CI2|tF`o4+`3^oxAv(7arc8wqH@A1~DQhii8+*If2ozF1jtnGSxt7?8v8N=hza7t$2jhrs`w1OUPd{^=HHv*ox%8M?%'
        '!+SfDb!JSXlo9Gs|90zho{44<UG8;j+FVoKkAkW|v+3EY;#3Ktg=aFB`pW}ehOjE-twZ;?x!`PvxUb@KP2SK*6|2=wG#dCSk~QM(@a&Lgm7=BysBt4RG3#X{'
        'i|_3~7p165DqlykTF1v4y~M90y%<6>v%SNr;=-}5b!KtrjBD$5=6qW@?E3vqA+0ww)6cBxP}!s5`a|iJj25rB@b0ekvSOicPuF;Vl1E(lXF>G-fp5oN)C-Ic'
        'NK#st#PqBaiWwCHl7=@&dv6VRF(m%~tQoEsconCMZtZMcId+Tj_63JA%2!NM6~~W0xhn~>dD}g9`Gll9e)PLRyN@N+YW%Lwvm>JPNcZrJwUt80$h+R-Pi_Ji'
        'ma#S#{;csHf0J&)ll0Z`gzd|_MmC83Q-pR;#hpn}JHyR7+v=O*o_k$v^&*Tg(yp3`mBPgHJDMC-(#8qdJR=R$`m^q$%KTp$>m~e}a>Wsi&l!QXVR^UHx2j(2'
        'FQbos#TXor4D;T4eel5t63NFOOq;J;aOvVlAN&vHf`dK'
    ),
    'solutions/I005/05_instance.json': (
        'c-qySOOGR0az^(9%zqGSt)?=*xR0cFUJhWxT6m`xh$NX+O^HQPeDrjWpoQ&?2Y$f7YzG6|v+%~S;q}1wpBX)VhHvs!WHrenwLE~WSG6)CZ{B<IW=2rrL4Wzv'
        'pM3Da-D=&eH><lp`rz)*KK}Ec{plb7$=!$B<MZKX?PxuD-40$i(@k3vUc`Q{+69O0YCRavH?#5i@zs2~Sx@G(!KlR6C8pi+$!xJ%4;Ia8)y^K;<uRO2!>`*{'
        'lhL$227Nz~<>X;9Yo>$MbiN)uHg8HO>_Us>{B=7XG`o3j<A+J@FZ?(kxBD}nO=&$DeLi@c%r@(`TYc5D{TY+R;GtP;5A9cVKb<_hS`SvESM7K+?NEHu9sl5i'
        'FLysm%6{(MSsxw`uG%j)?QGN?wWp)I^_*vp3(vB~4&8C#`@o`Et~bl=7>5aMBh7L-DR-tjZl}lFS-X6A+a2!ppN<Zj^}1cY9Sqz1`LZB>)hr*nF%?hGJsv*0'
        '(&60ZzWf;MV05Q?&vrRqefUFh=mHMEhNHTSLv|U5^doS1&)ye@^~5;r$L|jNfxAP!T%G=57vRL6|3UYP^?Uh!;au7)_Cxo|a|nKM=fqw(%hLOz>el<ds6sC='
        'D*gC<q$~UA#(p{3Rq5hGmU{6IyN~K#d|x=1_K|+*K1x^KIsMaJ@xyR*YkFTC<yE)G(f#;zUlosKw)|r9Fnerg>(!;Abxb_pIu}9SPnM<RU*2nzS((*iJDxP_'
        'E;8Fpr>A$|;V=Pvcdnb+s$F(9{5Y4BnH~Tfrg1<V_CMpvK;=G6#)rGNU*c|oT{o~^Zrc4xccp_EEZfy&yxHD5@5QKWo^oARRjjOiVTb#1x19fc&@Pwr-K;)6'
        '93E~~lUci3U5ZU+Wy7@PAG7t~*h8IlNoUQ~c7(Iry`5m$a-SC}!?%N3>0q9gRKnGHt+exdq4R(B6YQtskLG3Xj_1q4d^FlDn%U^>$$59pbUHY;UCZvCuhy&5'
        'W^G%jGOhdVlux0K$}Go&ZMStc*-Lj|oBp_%w(GVVX>fk-dE&Z#Gbq>Z9<y%W4R#%0NxN^RtCPI;&7uI^MvfQX?uzB48BVtyo+&*&Q6)Alx3KBf(YKRwPy%0U'
        'n(?x1rP0}YpadSe2Yb6|&JM5U+XnJ*<g3$%xgCA}e{E9Z`C~IF9eOvnF2}Ql(>pU;t(PTXJy^e8?3?k`4_Lu&_~+w3U)qIvt>@FSkp0W0eNn~p7fkm)yOGju'
        '>erL`^jO_`QWZj~LSM0R^OMKAd!03tY1wpJ2**zb)p@+U^3NXa-Ro+zSj?BZopu^|Y}c>m-NCzM+wJa6_nbVzEKkpDJlL^W-JQG#cK}L}8BJE*2dC|atrOmd'
        '4<FUQ%Ae(*RrmbAIC)*XlVFq}N^nXDln^N)Q9`DKniBeuU_{c0q!CFYl13zrNE(qeB56d@h@^<5h@^<5h@^<5h@^<5h@^<5h@=xqCz4Jiok%*7bRy|Q(ut%K'
        'NhgwlNCqMqh-4s=fk*}-8Hi-a=gs3g@fza&+woXI+#oK9JH!LTBg7NLfnNlE5%?wGmw;cQO_;83LQ%sYY8XTfgQ#H;H4LJLLDVpa8U|6rAZi#y4TGp*5H$><'
        'hC$RYh#Ce_!ysxHL=A(eVGuP8qJ}}#Fo+rkQNti=7(@+&s9_K_45EfX)G&w|22sNxY8XTfgQ#H;H4LJLLDVpa8U|6rAZi#y4TGp*5H$><hC$RY=%it|nLs21'
        'k&Hw#63Iv;Baw_mG7`y1B;!?*eo}euM%-usQG!!KpoB;Xi4qV)O$mKSxL$aj3a?Y)bt=40h1aR@Iu%~0!s}FcoeHm0;dLs!PKDR0@H!P<r^4%0c%2HbQ{i<g'
        'yiSGJsqi`#UZ=wARCt{VuT$Z5D!fjG*QxM26<(*p>r{B13a?Y)bt=40h1aR@Iu%~0!s}FcoeHm0;dLs!PKDR0@H!P<|DJ_663Iv;6Ol|rG7-r{BomQLL^2V{'
        'L?jcDOhhsh$xI|Ok<3Ig6Uj^@Gm*?hG84&6B<m|AZQGKTzwPpWYkG<s#07DOcz}3>c!GF_cn$IX?YMxSfS-V$fS-V$fS-WhwXWzXp{9gBBslHSYhBS(f+)c$'
        'Ay7i3ghUBM(ut%K$v`9nkqksK5XnF!1Cb0wG7!l?Bm<F*L^2Y|NF*bXj6^aL$w(w4k&Hw#63Ij)6Ol|rG7-r{BomQLL^2V{L?jcD%tSI1$xI}#bwz@9LC`J;'
        '+66(oAZQl^?Si0P5VQ+|c0tfC2-*cfyC7&61nq*LT@bVjf_6b??ZT}%@DuQJ;OD^4fuGX@aIH}gH436eLDVRS8U<0KAZipuje@9A5H$*-MnTjlh#Cb^qabP&'
        'M2&)|Q4lo>qDDc~D2N&bQKKMg6hw`Js8J9#3Zh0q)F_A=1yQ3QY7}(VDBOy}`|(<v;AaKaZp4iS5G6Pz1WJgMkSGB$)RfSNglqrT!p}<W%>*JTA}Jy%A}Jy%'
        'A}Jy%BI!iZiKG)rCz4Jiok%*7bRy|Q(urgsl7UDDA{mHeAd-Pd1|k`VWFV4(NJb(ViDV>_kw``&8Hr>hl95P8A{mKfB9e(nCL)=LWFnG@NG2kQg*Oq&L?knj'
        '%tSI1$xI|Ok<3Ig6Uj^@Gm*?hvL=!>k*tYiO(bg~Srf^cNY+HMCXzLg?BD!GyWRM{(IIX$fGEK!Ay7i3ghUCM5^755LxK@$Ba%iWjYt}iG$Lt4(ukxHNh6XX'
        'k|L5Kk|L5Kk|L5Kk|L5Kk|L5$B%Me)k#r*IMAC_*6G<nMP9&X31|k`VWFV4(NCqMqh-4s=H_adeGswUUGBAS-%pe0Z$iNITFoO)tAOkbVzzi}lgAB|d12f3L'
        '3^Fo<jLaY-GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+vgN)1|BQwaz3^Fo<jLaY-GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+vgN)1|BQwaz3^Fo<jLaY-'
        'GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+vgN)1|BQwaz3^Fo<jLaY-GswscGBSgV%pfB($jA&bGJ}lFAR{x#=nKj>E3Z@Kb*j8hmDj2AI#ph$%Ij2lohq+W'
        '<#npOPL<cG@;X&sr^@S8d7Ub+Q{{E4yiS$Zsq#8iUZ=|IRC%2$uT$l9s=Q8>*QxS4RbHpc>r{E2Dz8)Jb*j8hmDj2AI#ph$%Ij2lohq+W<#npOPL<cG@;X&s'
        'r^@S8d7Ub+Q{{E4yiS$Zsq#8iUZ=|IRC%2$uYb?V8;N8jl8HzrBAJL}B9e(nCL)=LWFnG@NG2kgiDV{{nMh_LnTcd3l9@<mBAJO~CX%<+AOkhXKn*fbgACLl'
        '12xD%4Kh%J4AdY4HON2>GEjpI)F1;j$UqG;P=gHAAOkhX_Fp}+8}S-8*ljb&$P6+vgN)1|BQwaz3^Fo<jLaY-GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+v'
        'gN)1|BQwaz3^Fo<jLaY-GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+vgN)1|BQwaz3^Fo<jLaY-GswscGBSgV%pfB($iNITFoO)tAOkbVzzi}lgAB|d12f3L'
        '3^Fi-49p+{GswUUGBAS-%pe0Z$iNITFoO)tAOkbVzzi}lgAB|dBQwaz3^Fo<jLaY-GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+vgN)1|BQwaz3^Fo<jLaY-'
        'GswscGBSgV%pfB($jA&bGJ}lFAR{x#$P6+vgN)1|12f3L3^MwH@}a=qOfX6iB{(GnN{Ez@C;>Utl+cF+5lInA5lInA5lInA5lInA5lInACz4Jiok%*7bRy|Q'
        '(ut%KNhgv{Bm<EQL^2S`KqLc^3`8;z$v`9nkqksK63Iv;Baw_mG7`y1BqNcGL^2Y|NF)=HOhhsf$wVX*kxWD~5lO7PiAW|QnTcd3l9@<mBAJO~CX$&*W+Iu1'
        'WG0d|k*tYiO(bg~Srf^cNY+HMCXzLgtcm1pHAwWk28rAtksBm(gG6qS$PE&?K_WLu<OYe{Adwp+a)U%}kjM=Zxj`Z~NaO~I+#rz~Byxj9Zji_g61hPlH%R0L'
        'iQFKO8zgdrL~fAC4HCIQA~#6n28rAtksBm(gG6qS$PE&?K_WLu<OYe{Adwp+a)U%}kjM=Zxj_OqNZ<wu+#rD)ByfWSZjitY61YJEH%Q<H3EUuo8zgXp1a6SP'
        '4HCIQ+JD37+BcX*YLG|`5~)EVHAtieiPRvG8YEJKL~4*o4HBtAA~i^)28q-lks2gYgG6eONDUIHK_WFsqy~x9Adwm*QiDWlkVp*@sX>Q+!EVF}qzI%FNGFg^'
        'Ae}%ufph}t1k!0sI+1iD8Hi*cl7UDDA{mHeAd-Pd1|k`VWFV4}NJb(ViDV>_kw``&8HwcW?<b4QAdwj)GJ`~BkjM-YnL#2mNMr_y%pj2&Br=0UW{}7X5}83F'
        'Ge~3xiOe9886+};L}rl43=)|^A~Q&228qldkr^a1gG6SK$P5yhK_W9qWCn@MAdwj)GJ`~BkjM-YnL#2mNMr_y%pj2&Br=0UW{}7X5}83FGe~3xiOe9886+};'
        'L}rl43=)|^A~Q&228qm|?^Agrk&Hw#5y?a(6Ol|rG7-r{BomQLL^2V{L?knj%tSI1$xI|Ok<3Ig6Uj^@Gm*?h^0pZyFoOhUkiZNQm_Y(FNMHsD%pidoBrt;n'
        'W{|)P5|}{(Ge}?t3CtjY86+@+M89c}NDUIHK_WFsqy~x9Adwm*QiDWlkVp*@sX-z&NTddd)F6=>BvOM!YLG|`5~)EVHAtieiPRvG8YEJKL~4*o4HBtAA~i^)'
        '28q-lks2gYgG6eONDUIHK_WFsqy~x9Adwm*QiDWlkVp*@sX-z&NTddd)F6=>Bv69{YLGw;5~x7}HAtWa3Dh8g8YEDI1Zt2#4HBq90yRjW1_{(4ff^)Gg9K`j'
        'Kn)V8K>{^Mpau!lAdwm*QiDWlkVp*@sX-z&NTddd)F6=>BvOM!YLG|`5~)EVHAtieiPRvG8YEJKL~4*o4HBtAA~i^)28q-lks2gYgG6f3p;53KaRQkLWFnA>'
        'Kqh!SCU`yG{(iE^3=)|^A~Q&228qldkr^a1gG6SK$P5yhK_W9qWCn@MAdwj)GJ`~BkjM-YnL#2mNMr_y%pj2&Br=0UW{}7X5}83FGe~3xiOe9886+};L}rl4'
        '3=)|^A~Q&228qldkr^a1gG6SK$P5yhK_W9qWCn@MAdwj)GJ`~BkjM-YnL#2mNMr_y%pj2&Br=0UW{}7X`aYF65y?a(Gm*?hG84&6Br}oBL^2b}Oe8ar%tW##'
        'k~NX6iDXSAYa&?_$(l&kM6xE5HIaPB3~H9k$?InNN%dj%>3OgE6tSxjU5VIkG_#Ab?RchqDYhNa(uMQ18?!WWmtxy7%PaU&Y&)j<{uCRxi)OjrEZYm~K8@Lp'
        'n6AbStFNv^?PgT((0Pg;7+7^Vx}$LI+#QEgw!>z<ZkKNl6cjIo?0QJoLVE=Ap1m8|t-s&P?}m1ZuY2)%=(zHp-VN;r488DfXixKLhND-_^5J-ostW<T7SQE@'
        't_`JYL+RbkGg-Ey-4_F^s}Z{z(Zxvj<^Jc-`$@>IhjjkYdmoAW@v4gvyBgWgt_ys%4d0FCv(<XpOlIrBX#TjEw(H4!Hdt<ECG*Su0F&8bvmUHoHM_RxF5lP9'
        'Ft;Hz_x<vqdp{>@>$*z)lzc27`?#@~VpB!Mrmnpo`?1!r^oAi1%O}jk%+~FjlVR&o-%=`{7h+T%g>jYpmMx9rXgIb|-+QRTDED*YaX55qd>HS?R=07O@_1<N'
        'aoE*-`np}7j6813Wh-eM>h5RoTsKuy#xV~zsx@j|8hWmpq<(7E=B6AhYcL<j`#d_1ylh`j+Ml0{+#kg_uJ6P6zKX*-v_q?N9;R`>Nujbb%Td+us||Hsm!Zon'
        '>!?vG)2aLSO>Fzekw^1!`!w#Jd^!HjfBfZl|MJ`4|L(Wn{^MV~eEHpf|HF6x^ta#s{l9<x&wusu<=6lDtFM3gci;Z<ufO^AzrK9=ab?NM!GHVB@Biy>cBj33'
        'S;fJg#<IMA%0?LX7H|JIk^J~6p6tL<Bqrmg+kyL8j>3JL<9*fEqw2mLrt-o5zCUcoRzAs;&a$bpkK0hydD!HpYO5xUV%yf9Eob%1C-B`QzdCNX$zwa1P97&^'
        'JGbS+<5jter|S5utY0nLW_$Gba+{SKK3|kGC%@QEZ7^RBnprb_yPk{&?VEPA>5i5&*2_(MtoEDfbkJ?@(Y(NK9@@cf>vW4c<@M3o^S4XweYPs&J#CDqgjen8'
        '^TDE7t=jRk>$THnQI4Ljs%NpEs^nGq!#y3}{tuhwd^j0AmJK)E4cVoCa=4wxtyfaFIo*^$F86J)UDM*#+tp;$l*M%@+c%45wwgRmclZ3QoAqWj=(h9;$it(#'
        '#Z`iv+4_0(>HeQS1KZH0RqsRl_f|W&FL$Q9=y-6L_`Av7J!!w#bp1#>8?}SQvQY2Fy>F(gXSro{<;A&;o=s*u)8(WYPTSSCrlsn`XYuJ|);7x$>|5o}gI{c#'
        '@v<y))V+<L2Orv5*#*-}q1C**Ty=W%t7j;>+xh=#!sGd4+1gLruspfp`Q1J4|MlBNyW2Rc_gLZXQkSmreEB!#yPi+WV#~(qF4DfJ;(55tvVABoTS$9s-V9z('
        '=F`JgSFiNaA*3pldRn=8`@)``a^Fm*Wn=GN0f&dDdN-%^m)pnr)AP_~w%RNf^W|<gKaW1P>sRwGPzqf4G;P-1rH<fN<$X6E?D(zjp3XdFb2lG;Rvwng>u$*}'
        'V!v0NJ@&KmdU`cqKfV6G{oSv=`OU9C`dL-QkM_H^Jd2aZ@@A<j+r9#O55G8G?5o``K0WOmPIks)vsg@K4}<aoo!n23?}=@n^V6S{zy1fKG9hR'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-obh2~<;O`o?Yl?SBN^#u}}xMFk~+P#w@JB4<EEq=B-;pd?U4kyUKiK}lx>6chtUh-Hzg2$D$H1PohRv@A)5vLldCBv;S?!6-xsN#^@-P6up7J@?#)=ly-p'
        '<%CP#`+isF;_~ITjNkn}R-PvN26_f~eEH>etY2`@sb!Z2#EF4NLK}v}{~9=#)tc@7P#GMB*+lOAEbz;<_D5~kh|T-=&%R{!i6Ye;KhbgxGbe?{comu}rk@t&'
        'a1@g>m6TbDM^4NPlXG@<sFkCX41(gKsM_Pq?28fQE6J<M9EIG$Vs40Pp?ETji<}#NUeq)7^m&eA>P3!1LRG#RWQmJ76lq|o4><h5;R_D`Qh%}!IQ+oj3l4v>'
        'zr;uK&A->6HmBaOw6?yax)HS-9pdsy!5XKOTuWQ)G*tuC5%gV`*n&0ADS4JSd<NPS@5@m9umwlUV3^?j80{_v1&5q(<)PmM`naTw3=>m7zxK{KjD3c>sj07D'
        'XJ>AKqw|%#13275K+m(skuvs}hWbA1?7USVbNITwv!KAvIX@4J%g(4Wnc9jA+8S37gyT9{T-Cf`g2f$b-<Gj1*U{9#=BBUHr2{>=>yob9>Z&_m*<o_rr|Gxk'
        '>$+A}@p&t78#8v8obciPCR}~fVE+}1OHb^qr#5HrIe%d0T)2JGtWwl|Tgf?<B>9_ouR5|?5bE1me$<5PG0gN!<1`RDwo#IdeaXexzc^35=c)ak=RQTvk4J(!'
        'u#x1_eToM^9uaq76Z|~QF;1-RMjdq%(Wm2jE)&3Nn21p0dWW$+jXIhp{se2*0P9v0zLL3#z-J{AL#xqb(|UmiE1ra6tB2u*e!ch<rYDHSlkgBAe!X3y?1*R-'
        '2^sh4@QGk`n2LhLqQVH-!7y5n|MTgT33QS4@%ZK;yt{EjzYUjJBe+ya%_T(Est4)#7D=LZ3HH6bTbzK8AodE;dyNCgH0{s1_=sb$+7UoTUE8>mt-5+;CNVBQ'
        'p2Vv6x{oEa6t^Q>t;1Es-471YF?83bWc>XrK5X(u8kTUm1gx3DwMK3-M(VnejC_HyViAv@Xrf)Yvw}^&LenK&F5Mwy#1S-w=;M!)naL-tSeEHHw(60c2momS'
        'I4=oO0k8wW2!IOVQXmlAqjGqU(wV*lH&z}gkS+PFu@vD_HF^I-88Fk=mBQTUF1-S%4J)0b#XcGqD)f5<=!rK0B2{47M`NCgQ<*5iW*T#RgRMtlKTm1YqOCNH'
        'D!WnFS3%J*($rEf)XY{7)Fi2oYx32#G|kn!%=S!mU6c2ZKK5xFed5zKI&>Sf7#g<NLC|8GK+h#E1Zdn4?Frg`DEkT8!QHkK{S6dHqna(oPS80+ae;z|au|p{'
        ';jLnRX4aBblX@GsSV-@X1Fu}E#7I5I>ObWC`^dw|$n9*&p&P59*uPuqju!P$kqPE_l-zZq?kH=%;J+>k=ZlB0i#zj0?dyU$UlhUuH1QwjsXv{J&bzk?oI29;'
        '4&mIuqbd+QssM28NXc7MWs_w&svW6%J^B-L>_p0K0CEBN0f1Nt7y#VStQt?noIh19<X-Q`vdN<rcC5wd*-+p2#N8qNdW2Q{ux6T7B?_iCf$A^}B!V@!6cERd'
        'k>3KX!NrA5T`Nu+{;@^_YfQL?XXPn~T@2TU&5i}+Clv($sp&l&Zhu=r+v(inzB|tZS9;&yCH3hZ93Z%XrJn_@>mSaZZvZzTTFX;>GSgdbHQaT$wzj2MT6PTC'
        'aKr5ihO>sBLF_s$Kfs!^4DlyJNQbbBI1@M8jc^@wKy7h00JOL5Ei7Ru&xy`F?NY$Q-(z$l=xlr{GlXEvs`tF5OBgC`PiCGz>f40BS7;*SI(EkscXRuaF*Zju'
        '$fz3uP529?x&&Qr9x-lPCInmn43-4V0O$db4uIQ|pn^E_)T^J2<WmEA_@+`LLd<OMLPpEkSFs3gxY3^i|IW+s?+g=ijrUh>CSV3wX$zoVKWOMc(BT!J!~5#K'
        'jco3kR^i#PDuP_y$>sEuh+j}Ew`-M+Bl7GO`dMf+qa;@2Gx<^VDeEqO|L(2$qMJtsU1}|8?(InlF%(Q~E?8B#M%nJtpOu%tOg;7WOIh$!J^s~EskGg$YJ1y7'
        'SK8^@1XhjHxb+``e;@I?x6Fv(UNDV@qW|7vl(nADTz~2!k49kB{-xmW5e5;o<{dE^h3yV!t8Nul6XP<ctXS=BQEXL$=sYp53{+<-V=mBE_pB~>jLhzfP0Sa`'
        'k_`kbu~lwFP2K8*$5XTWK201E$<nq8ip0)Y5kJ*A_&)wrw(nNL)-hR{zMxp_oDuN=LKJ|_W}W+f0TM&;uFbWYmMdDKRtaQQqTLZ<<HC{OYc0yJos%lMA@qW<'
        'XdYHVC;-ripc_$1jQgEWM*TaShhP47U=Dz^34qN2P~Q${=fa6(<aaGPad$)`=wZQk&F?@qDVV>Bx4{Z@bInco8`iPOlb1ou3mk>qpUo19Gg>!*6R%0yM2I=>'
        '<HDAh?Z3&T4eF}nS#zt}Zj+Jl3kPTzj+F^xK8nC78b$|nJgKCe6V&2HtcKL4*NdJc+dNjnYmonay7$DeVtMpf>35V^^RP$vEb6tZ0~W?{tbr3Zn`zYnA#5@|'
        '2}_tLZ9}-EomE6O?*JVW{%DkpU^PfE#9J8JE(D=?5Nb#Uq0eE+3WU6xKxhRF=@PE<;)!us(B@U3iAO;bU*~})#%3-FKoeu#AZP|aZ%M!dzzBc}0Qwh$nKCUe'
        '9?hbE`vMF4mo5B?jEtlXH~qIR(|V_Uk&2;Ic)632*05jgSaXjqM>fMXW47d^*%Lj2BA~HG$juqQO8;M2kaNs<Xm+s1;urV&DNZCMu{Ksjd7)Srt<s}>A~%>`'
        '%Thj+IgjZPm6_7~Ub}mWU1En4`e}L4;tP-DCiE!1Y5MNUOngR!Jm|3RV*qcx38UO?(<*Pa3zHt)c??AYB;aEN$XY0ypzMHR3B?J@F(~9kGWNlu`N5L)!9paX'
        'cCNK!)gL(4jPE@-;Bkyv9!*Iw@1BtBO}kc0>Aha#f_K1l{hqg;Df)t{9Gi>?QH-|l<3d?vZbIe6$U+Dv`U3+n(euGX|539_l)CNwMAd%o^=j-7<WZL0ZHUkS'
        'J%ES}5ep&=KwwT+!#Pa=GkgLK<}?Y;aAp(DDjW`a798~WMIi<Z;bDjiLU<TL!w>>O3>c!#hkkLBG80ij{33mP%Rne4R!)kk%_+>73YUU5w{4v00X?63nO_7R'
        '0D4;09^h$Uw<nAPdYv9J7Q@%^G=ADEud=9jZ!eL7t7~(;q)Z;o<AOU0%=(wl;0z?dSzkLp>$?yz1B<YP7~QB)wnVKBM0G4!x`ddyd-24X=fmn`q><|1^cu2C'
        'O@&;11$ZcMyOWvUz)d=BC0i8_w%{&cPyP+ulhbfZ0<Z<Afjv1M?8#lgo_r|)FG&Z$4S>MKVD8m-VB0?2SdO4W9;IU}Vu&`7X+ah$<WhBdQWiqBHc=D212*su'
        '?16Wn2kruDjp33k^}n`6cD9*D<%{iDXU1YY$cUE|Ea_Aag2wNa*9p0e6H-0GzA(;3SYzkc6{^uV8~tfHYC7Zc*JCown5otey;4H2|DGKs;-cc7kmJV&Jv@t^'
        'Ha)20)Vp`2B%Gzh)#h#f?2QZ21VO>Xdx-uA3-*IW_rs(njFa#Byib13=@)-#v?{8IFE((7@F0Y1=ixdC9U%M)!uAIM+I|M09u7dd34rde;T8Jr=!A|f`QWR~'
        '4i{64M+CJN_1B`|7k`5P4hRN)6d3fQd@vxw!Jrp_F&+ix`Y3-h0MxewTC^05aDh3U$PRDSBTVpvn^DG}XW8A!svcR38JS=|;IgB!CFF@~e;|Wn$bh*usPZq+'
        'f~D)=+9pB^-&qKfpxwhAQecP-Lo5*Df{+UvgwQaAaEsPtgP|Tb3g$m%KUnq9-2>*oYFhyrAzZKr^WQQggE)h_(IJFUeHb-?(GkV}NB>$HOgU%n{fN!^S-Wg('
        'VDMY&k+6xN;zmO=>8@U{^lX{N*mhoveC71j6AR-{$%vsDiIsICpGPYj14BMN8@#obb|Bm%VPM0~Ye~kOe6$gUtU%~w69}z<Azcvq$Dd!yxm4ZOH0E!xzv+OG'
        'cEU#d6G#OBv@;#FGYRzf5+D$Q`DO;dZAp*<fDHhkuWig)QZSUe!<vh%b91net26!;==QeD^EM*4{97=*sh-V}^Jd!jZy*lgd*e^=bi@%W)aVw2&p%JcQhplV'
        'Zs@LvZS-=joBKPpvH1I$e`r%ZRowpRno^94MZICPV)-84MMLVpdxiN`M1=WPM1}cRL{9ru1WzmWMz7rZkxrR)Sw|VZj8}#$>n|gfHI|X_;|wmooQWoMu^2>r'
        'H3NcX0Q3O>FJqH0SSp8CT8J}_Lz{3|4cLJ4NsV$9f*Qv$GX&ZMXsgdatL6%AZ21>=>|E9At6rPcz)Zbi;(-Y`_-E6*9GIjxOdd3c{=%#P=HVMAJ@(eahScJ_'
        'k6hQL@6@oXZ};}Hb?pl<RI$rU()08!E7@WgxN|-v_myVxq?P<&?4V9~EBg$EZ$2WCM?xr_hY=7CL6`vHE<rFhh^@*#BSZ@&Da>RZ_=jV476S%&J7a`}3K@M}'
        'DH!ceV<Z*h-bwkDi*k5o;f<hU$?Q)sK(;{H59K(NSSYzr9sn_rpe)(zK2p0*OpJ~D25Vh!xsATbQ#Z{nrFaeZ)<M_hh|?BB5L>$*#8g0x0b_U=L&F#i#ty-l'
        '9*7mdn9G9LH7j;acHqbB_pnVqQp+Z0d>?0z#r<Ttm9GEoUbgZo%~&u%`8APnTS%s?tjlA{s6&NAFG>5<R}CVvbCaf80?LXFE6<B1a@$uK_F{|p%=r7%6xmI%'
        'GDummdgXbY&C-)Y{(Cse&(n+5V?$M#|8%7Tvl5uz<i$p<)tr}HJULLd;xFyjDt5bf=@}veX~k*5&h<_$xVM5-0PFxT0-$osQXmilcu6_{Zhr>#!L6lwhEt&G'
        '47RCvYSmJ)GY{WlxL0au1J}q~3{m_P_~|s~Kj@p*eeL>d(cO0S^&0%C)Z)nl;k8=~YuZT0Dr!L?J%52;JXbUp$But-=V0%u`oyJ7_7`Km*OfD(9vy9Emj`K('
        '#OYSB_615fIFy5V;Uovw^(Ef@YuYXkPXqDDGah@SsHAi16stBXT7lNln>)qgTxAB;wKRI13lAPf243{cyedPg*)!yc8PT2m+DzGQ`XFVdwbg?%$LlekiB{ab'
        's+=LtvT`!nlV>S?jg-u2X*NgTke=DRcB|;&ah%_^?#V&@!L!Oiv$K6aE6+%hzTcqC9QKwZ{Y!c{XIjjW&ka*O>J+VJABEOvxEVJdQtvlz^iwx8ZV<%C{AG1}'
        'spjL4I7ziLf*f&AW{HG6_Hb7W#X@kYYlD}VBO2`4<u#7<W*V1L1_v)q(Y=B~>*Sc3yS7Tcjs-=2U&f&dHb(aSs5Dup@TT--!Jqb&zN^aM+YQFz8g*3<K}Y;t'
        '{`E=3Jg|YHyx(KYkttue(DR>(3LY0sM=_!poSfN4$KlCprLSCGRx&xl&HqK(+Q85*>dsG+TI4tM7d@9NyJO5z3iP!eXR!jUm=!B$jg@N4mMNA0w`|kLA|reK'
        'kCy!hXKm#O'
    ),
    'solutions/I006/06_instance.json': (
        'c-qySOOG4bd4~4}{2vCr*7Vf(e&<rmE=vOmGK=g+1ENS)ch?M?<nSU(Hnd2xiIEEecxxC*yvQa<khPKI&v-6BBd5qFn{1K&XygoF&qWgIt2%Y+sZ;fSl=whD'
        '|M8DL`six4Zq}RC)t`KH^%tN1<xl?nPyg)d#diCA^hG;fcdy#vt7f`s%MKQ=t6go>uGYiRd^4MzY+lW$n{_vz4acRlE+y@@ceBN2JzO-aRXe+FmxppbF28E;'
        'y79C<6#Zcu%kH+DHPhj0I$sa(o7bfjcBRE~{;Hh}o82t8_5GY4PJBO~v=2u<nbNu&e>uGGW}9`}Uwd_J4@Y#1;cc_nZhE+?n`w7@w;ry>ckN^|?LmCjZ~y3{'
        'pYMJuyFARjKkCI{<Es5?)6T|Qa*tbg*K@k(q~I*q*rPk$dD1SL<$AN+j$zliI{xQqzh=4Y%3bRB(&fF{S-ZS_)9-YBbn;QNUbo9P!%=%PUl#m#&GNQCpW^Xe'
        'ht1WwW1E}u({Kl>KQvrdyM5li_`axg29;exRh>trrx5%cD*5HTz9*{i;i&w5P}vW+s;X<f$Evc+d;Ni}D*NG9mA%)h(jU#L((k{j{Nkz#7v4_w864p{|FA2k'
        'y7mvnac<@K_kSPNXV*%6@>ux?!zowzfpAKErw2IwPoF<z>mjVmFS^^=eLGvP&PCs0$5U2kvEFpc(l?xk+s(?X?%PS%tozDrGo2pakK6qO?9z=qo=AN0eBQh>'
        '5&Q6o96{U6R_(HHNe**4LbgBs{#5(>wSQ33(LiN+bd&v}dbq^h1@_I&dbw#I4!SB0(Qw(Wy2)nufL-UDJf_+Qp{f+C*nVt#8duBtPlxStIp0m|^Zn-0X4TEw'
        ')#_ZWo0Wy!mLF#8;h`fuZu(9-#q9tm>ux*2@+5p&sEpnWXQd%~yrfdDP9G;bT@*UKZT{~4-;O_?mq%(cUk>Nv@n+G?#&3>p=~XkG4i8=AvcKo6^{RA@+m5hI'
        '>t;LUW2oaY%gJ!tJf2MU+#T5Ne!rNu>$V?hczW#Vj_daIu$;et`ulY^+%>Rex0`0VI@+&&y(mDpmBY!mt76$Tqv^I`H4PrImD;r2!KS~Cfmu2(e6?vN%d(Wl'
        'Cn!tdwtvHH7tP7$)qL9z@3*`?eyg<OFaOXcHJRTxUHQP#&#m9bYdd}s&S$Ijvh1)PuHP&kK3lB5#}({`e>(2dOFJ{K^?X_`<l*Jgeq6=V7fk<ReP)+_QNQZu'
        ')BP);zOHM_b+AF{Elg46sZK|)v!<JtMYn};_@Gmr)=LtdJlVU~)n>7nFLx{LxN_gF@8<o+t7Y4-?oI!kJi;tb&ulW>u~}Umy$5#yO7@MrRsT6~`^oW$_x`g~'
        'HMH_?`LU`_-xlxG4eElrLp?w}LOnq}L%oLj;Q6`%KLdUS{0#UR@H60Nz|ZnYxBPA$_!;mM@DuP8@DuP8@DuP8@Dr>*0Y3ph2YwFx9QZl#bKvK|&w-x<KL>se'
        '`~vU`z%Ky50Q>^*3&1Y`zX1FK@C(2%0>23SBJhjAF9N>^{37s+z%K&72>cT8OTaGyzXbde@Jqli0lx(N67WmFF9W{}{4(&%z%K*84E!?i%fK%KzYP59OZ)`='
        'p`bq$^oN4}P|zO=`a?l~DCiFb{h^>g6!eFJ{!q{#3i?Aqe<<h=1^uCp`orhyz|Vl6fS-V$fS-V$fS-V$fS-V$fS-V$13w3T4*VSWIq-Af=fKZ_p94P!egXIe'
        ';1_^j0Db}Z1>hHeUjTjq_yyn>fnNlE5%@*m7lB^{ei8UZ;1_}4#s1JCe;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$'
        '^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%Fe-'
        '@;3p$1pE^4OTaGyzXbd){Qit>JCO4Kg?xOh8`K4LhkAf|ggRYchI$S4!Si(iKLI}hKLI}hKLI}hKb`;cpT|1z6Yz83=fKZ_p94P!eh&N`_&KaU2YwFx0`LpK'
        'F95#)`~vU`z%Ky50Q>^*3&1Y|zX<#y@Qc7N0>23SBJhjAF9N>^{1Wg>z%K#61pE^4OTdrvF#*2>{1WiXz%K*84E!?i%fK%KzYP2`@XNq21HT&h)xfU?el_r`'
        'fnN>$YT#D`zZ&?}z;AG#pP)Y!^oN4}P|zO=`a?l~DCiFb{h^>g6!eFJ{!q{#3i?Aqe<<h=1^uC*Kh#No_*@<M3HUkibKvK|&w-x<KL>se{2cf>@N?i7fL{Q9'
        '0r&;r7l2;?egXIe;1_^j0DckpMc@~KUj%*;_(k9sfnNlE5%@*mmw;aaehK&`;Fo}30)7ejCE%BU--Z6rA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M'
        '9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$^4B4M9rD*9e;xAIA%7k6*CBr$'
        '^4B4M9rD*9e;xAIA%7k6*CBuXee*X1zYP2`@XNq21HTOXp8bBQf&XLR|JcL#OYE7t!|?&?5$be(8R|9E2hZ0H_!;nf*8ef^e+>K|1OLas|FLJjU$U<QKLdUO'
        'egb|1egb|1egb|1egb|1egb|D{2cf>@N?kjz|Vo713w3T4*VSW1>hHeUjTjq_yyn>fL{Q90r&;r7l2;`ei8UZ;1_{k1bz|tMc@~KUj%*;_$A<%fL{WB3HT-8'
        'mw;aaehK&`;Fo}327Vd%W#E^AUj}{|_)&kBfnNrG8TdWx{}}i`2L6wM|6}0)82CR1{*QtGW8nW7_&)~zkAeSV;Qtu-KL-Aff&XLR{}}i`2L6wM|6}0)82CR1'
        '{*QtGW8nW7_&)~zkAeSV;Qtu-KL-Aff&XLR{}}i`2L6wM|6}0)82CR1{*QtGW8nW7_&)~zkAeSV;Qtu-KL-Aff&XLR{}}i`2L6wM|6}0)82CR1{*QtGW8nW7'
        '_&)~zkAeSV@cm;0|Hr`pG4Ov3{2v4V$H4zF@P7>a9|Ql#!2dDue+>K|1OLas|1t1?4E!Gh|Hr`pG4Ov3{2v4V$H4zF@P7>a9|Ql#!2dDue+>K|1OLas|1t1?'
        '4E!Gh|Hr`pG4Ov3{2v4V$H4zF@P7>a9|Ql#!2dDue+>K|1OLas|1t1?4E!Gh|Hr`pG4Ov3{2v4V$H4zF@P7>a9|Ql#!2dDuf8Ha16YxvGF9E*<{1Wg>!0*}b'
        'Hyijr2L6wM|6}0)82CR1{*QtGV-Mdiv1jTv96xxzF5oBNC*UXGC*UXGC*Y?Hb>Ju9=fKZ_p94P!eh&N`_&M-%;OD^4fnNZA0r&;r7l2;?egXIe;1_^j0Db}Z'
        'Mc@~KUj%*;_(k9sfnNlE5%@*m7lB^_ehK&`;Fo}30)7ejQ9dT%mw;aaei`^>;Fp1427Vd%W#E^AUj}{|_+{W%1HT&h)xfU?el_r`fnN>$YT#D`zZ&>G>;D+|'
        'KL-Aff&XLR{}}i`2L6wM|6}0)82CR1{*QtGW8nW7_&)~zkAeSV;Qtu-KL-Aff&XLR{}}i`2L6wM|6}0)82CR1{*QtGW8nW7_&)~zkAeSV;Qtu-KL-Aff&XLR'
        '{}}i`2L6wM|6}0)82CR1{*QtGW8nW7_&)~zkAeSV;Qtu-KL-Aff&XLR{}}i`2L6wM|6}0)82CR1{*QtGWAOcB1OLas|1t1?4E!Gh|Hr`pG4Ov3{2v4V$H4zF'
        '@P7>a9|Ql#!2dDue+>K|1OLas|1t1?4E!Gh|Hr`pG4Ov3{2v4V$H4zF@P7>a9|Ql#!2dDue+>K|1OLas|1t1?4E!Gh|Hr`pG4Ov3{2v4V$H4zF@P7>a9|Ql#'
        '!2dDue+>K|1OLas|1t1?4E!Gh|Hr`pG4Ov3{2v4V$H4zF@PFPTe>3pQz%K*84E!?i%fRp1@0SYvAA$cP`1^kZ{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<'
        '0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$'
        'e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p'
        ';Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pU'
        'kHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbfU`^N(RN8tYm{2zh;v(I09rXJz=1oaH{8tTB$fS&<B1AYelp7nnO{*S=_5%@m>|3~2e'
        '2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}'
        '{}K2<0{`bd@;3p$1pE^4OTaGyzXbfA{eH8+{}K2<0{=(g{|Njaf&U}$e*}O3kHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<'
        '0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$'
        'e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p'
        ';Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{*S=_5%@m>|3~2e2>c&`|0D2!1pbe}{}K2<0{=(g{|Njaf&U}$e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pU'
        'kHG&C_&);wN8tYmzJDz6e+2%I!2c2WKLY<p;Qt8xAA$cP@P7pUkHG&C_&);wN8tYm{2zh;Bk+F&{?9&t?U_38bKvK|&w-x<KL>se{2cf>@N-yy4*UY}3&1Y`'
        'zX1FK@C(2%0KWkI0`LpKF9N>^{37s+z%K&72>c@Oi@+}ezX<#i@Jqli0lx(N67WmFF9E*<{1Wh^{LR2G1HTOXGVsg5F9W})zdzF~m))yo`dRg&`utMGE>?7*'
        'V!P2y`CM%~o|(?ov^%bTx2D~g<qdtVwjEPCTicFVp8Ut!q+K-2^=8?gx$fhdJyX-g+WzV-pRew&ztZ{YjzAU8Rrd^(&sTR8>_T<N;h62HS+CpWn>_`^b0xc6'
        '(xuV^0)=xWyIk50SY7+m(&6sEd({52&z5#H<8|7X#&^x~_Hd7m?%$zcmkK&x(50btX(+wBc)DdfUT^=1wz^ocixr)%=;CO)IGP?tvv(@7|4qV+mGh(ZmGg5;'
        '7w48P&MiG&X<vA|Enki2v(<XpbhGtvJilK|+jTde4VRl)+4JWQ19Y>+W<6ZpHM{)1YQm&$$GM%1#^n>$z{jeZdXg;Lq#9MF2^+LGgD|?OJPveoGigfSII?y;'
        'Zo;5x8eQ#Ywr*b^4O@=~mQv|KV^ki8NtFj>$TW%L(ZoW1<Dm}YJjjj5(a5dwQM{R0-NsSMlQRBc*wuXcs$Cw9JZbZ&yfHKhb^mklTsKuy#xV~zt~G958hNgo'
        'q(N%c=B8|Htkfs*CXWvzFWXmL`_rS52jdtg^-Y-ERB=>?c4T$Vqcj;bDO6TwIj#l+wV|%-GIW_`9W_p6I`!bDiS6Jp@_0UJAIE(lU$%eqUw{4Gzy0QSzx~a('
        '|NK`kUw-$$|McCz{QbB8_@7_@>)*V5`SpMQ^6Ovx!?(Zq+i!mL?=N3|T3NEP@jrh3yZ`yS-C-|ZR&n@1V_9BhWg$$i7jOPQk^KHsJX(PzaJos;ufT^{j>Aox'
        '<4x7p<LagzrSbvsW-w|eRyyU<%rsT@NgJv<kDA<6ZPkQvY}?wi<*Y&ZG`E}N+rxtE?%UzCyYI?!Zp(=$t8x}k)!|uL-!0o_yH)#5vvR}di*jW5v+dM|^X0Ia'
        'HPbiiZai#Xx8qH}wH&ctZrVfRu$fMW{qi2q3;gD`9qyJ+e^JN0J~?^*cDr7Gu`1&|E{w+=?%MH}!$q@NwUa03Yp2bkY(2WF5-XK?T|RPFRjAG5e%IU0az5&Y'
        '_hrFNcSH8Of40A!hox6`-R{#*`O|XWhTCge+`U<K<EC6(kFtHeXlASKak{(bZ{4gnt6{&Sk3jAp%`L7{+|1TbtB?2p_!-!i&Rz9G>EXTA4sXhx=}$Tt?kE24'
        '&iy@UzuNS@O*<R6!^N^t@5jAqrmH9Wma8i-&TaK%GTWIhyJj?PSKEGT;4hxkr`@b=mZdl_OHYemZJNolT;{lc8$T`HwzIMdrsqnld4Ia<c<b9IDEiy^$28%|'
        '{Jt#h$7Secr9Qp8hxNaHvuJk<XY~PBxI5Lkb3DELXXd+}Ps_!Yh0~v;{kV#!<uc3mw!Ca%xBKSx@KraT?w5LfUDuZD5}dg_w58W>KYnr(u5OxcS{C;16|jGJ'
        's(1G(z3TRH{`|DGnXNX9#eBJ2%}=ZM?fP!s7fQhOPt#`IpXva9Ro-`#;f~+x>hZ{9Hdph}7v*8;UbVZ9u{wF`XXWj5H(x)#{l5L}FTeTquRi%nRi#fJ7HxSH'
        'yZiEDDFn7}!0X$e9nST3_lwVu8;7HXao;Q!-RyQ)-k;q~cX&-~+ngW&sQmYT94V6H'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-qaEdsI_*w#T(r^oq(j3Mf`s;20aIK{Sy;(5x|Hffyge1BwI`A2rlR1wj-cbu3t<$lFM$Qm;uUK|(1a&nBb7MZi}BDWC!sp;X=v5lBdK_l|QFTw0yA`o~>o'
        't?fSF{rUaQG5dVaK3GIgoq9_0tN#bOF9Ns+cJB9Gy3~&1A9(2Cgl`(U&g`y@pL}08X<(+9XLxww-F)A&xz*Q>?>||7-n{<yj?wPK6>F5+g6^%1il60j()~iF'
        'Ti(&~n9=fdIZvy4($=IKsnVTL4Ia|=JuR1y_O|lq8kJ}5QMu|F|DI0M+LxZD?YKwR_HCqVx>Xz}?a;8UL-lMplcyVPlWRI`eVcrBqumFVQs>THKZ9ftZD44S'
        'X<%cJYB1lR*uc@?w80dEbc4kPd;|W3uQ$Y<?fk0qt6n&s!7&WSC>#?aCPaK#miS$WJ$a4g8cT*HgRDO)dg#lN-gKxa|Cesr{r#;?@t3R^&XLn}3rX<Lnd!#!'
        'tjFpvh00CIm#i5?q+~iVPqJ*wNMhWJWY6oBJ>OSsO1wm3up$N1Y4iM-)$9i0No@6t<h4rGCjKP~gA-XaJ!oG0vYI{r7A~Z$e_dikMoynG&ukfW_r6>A<1Sf_'
        '6_(ajjgbV)sC)J`npK)k6Qu}}WZS6Zuv~w4)!u61vpZ7Pr>TrYg?&1y-ew8w$E`(BWJcC~vSglL?$zC2-%%u3u3(NAF2!A1#5j14VmYlg(Y^HG)4o-V%b$E~'
        '>)==XY*>0}vquvDZ#lllPc+^Cm|4j@SGRPPEO6hEFSZEk?3`U@GsRQ6)(4A4Q8e~f)SS=G#F0!`vlOLb@*2Tb8q|xS?pHs@lC?k8N)#2u7E*H#ok<e6H#x<V'
        'R&0n@lva}61$7S2ZnK%`E?mEkIb_zA3qbzFp2PL)o8v5~b8?O+d2HM)%orJJ7DlzAt_FQ89rWj*M@`-W(j;R-u=O8hVV5~R+y1K{`)ZZpEK0XySO1#GXtjHB'
        '$zPhAWlD;zu%IA2ugcJl(j5w=v(ailD77@p>M6E=D=f&qR%OHdfF&qdbYEEUIVOuCiH2lm>IaGz;v|XHXuMBR>SD?geEYPB>QEiT4G?!ITGrQ!DpI7(#N`}5'
        '>9ZmV>+TWG7+^jC_QHykgD#278{z=41b_iRBmgtU0&V~#0YC<T4S*N`767RTh{gbm0AK=e4uB;9YzH78cW?zD;U#eXX@7$FHyV@M?DG#FMQPbTON3FWlaIO1'
        '_B8BIAa$FxEMj?6ZZQP~oVcT$kWt4hx^}AEfqD5vV0Te({$`oOQO@wgkDI<Nri>m)I&_y~s$EfO-zGKW&2LQ&tc{Sz1eiY8pYc`tn(bhm_@-MPbwRL1RKZk|'
        'S&fnn+<vbhx5Oa{TTrs~f+Fd`-Fr!-Y>#xRoz)(<*$dspn8b^ljl;NpYb&i--?(fOM$IBe>t)h9;U|jHualewbK`$>0onv1YlK7@swksZXRss_mn6fIE4YNf'
        'C3t}q2$2A)hbL&F)vGgDl1g>3qHzP(`YT$#t`Szu%3vlgbmx;k6;fDdT{wb|;-Q6BLEL78;9zd^Gz>E_{1t;q@Jw#A83uC<Rv1VS%)(1H3ksqyFa!nPV2HtR'
        '76OUJ;tFc0BCdONlGv5SekG{5+g??iS<niZ2hkApc*Khcs*Py-oKSL1FJ=?OdlmA8Q3O%=t{_kKrEvWSg2G+-?L=tWf(hJy%P-?dz8_5G_LCuL!o&`hNsu_8'
        '0tu`DUlYk-;M~6|N+lAov&0%KD{*t1oheCpi!=upo}tow$zWwd<N~@o-UxY25f(Y))>gPO88KY$F3M2<9)m>!i`K6d@jugXql%d#eH8S#RkYp{p4)zRu?_qn'
        '$H>*m#gvkgq^Fe}Qy-toBdt<HTiZQF0ksi){xZ(^WrFwha>v`fyns^T`kMGw|GsYUxA^yUgGZ%E!N%)7ZMlBpOg`1FT8SQSU&Ok7WH5oWx9GU*?B$%FUSKt0'
        'cee;4ds5tH*Bbe|yd|`23yywd{zJC9qw#RazhvF_Ld(@tI-h8MSAgp^Cwu<xw8MAERQ9Cz%dm#D;j=d<JrCkNahz#XSF4GCQS{UoSzNy`Hd}BbKUx$u$kLxh'
        'Q*&e)(9xzE=;$H;c+xNSc`ma%QoV#gEK!uI#3nB=(Z-!jw#wuh@&xkM$R{K3hCJ?=g}evynJ+OCt1MlK#RFJefyGoTvIHkC%Uu&=pV@Q!leHw)>gpz8#Zgr;'
        'bz~EdFTN=X=k{l4DJ+??NmNk|GA!ZXeiXbcA1}*<%dW)RT!1^z<oauWor2q+MwWrBB};lJl3FO6r)W{_bxG_<C4(RaAq54uKN7Z~;0nSb5YAEip2immxx>4-'
        '!l;e0HH%m$jtjf9BP=o{n!?^)M4sH#{Pgy?13cT&EkvH?r(QOpd_HtzBSAcDGNcp48w$l}tXIJh+@(a%=EZ?+mb^(KYmRM4BSwJD{L#2xXs&Z8iQX!eSu{Zd'
        '(jY()U7dxl_Q3sZ5HrS$psW4S)p=GgF*o*L`9$2!1Kpd6EP<>9Swb*+Jpn=mhMzIiC$I#gk0H!VqmWtJkO~q@dji9k7{02&>p#%?43n$%zk>L4b?D>r_4#ts'
        '@Y_e;nf`y7(kgVY1|1xZ4wj>XeZlCpX!H&~mEhek2DcBsWLF_^8l^Z`WR55UYR6q*wGpndWO>tne-+4Y2=F_g=X-i0${$Zu%kW8?(y7+^gun}-=dHyO-oI8i'
        '#){XCi2f~x;*|D*X_{dQv$Y*Z_3@XICrUVqkK<tW5xq-F1gQ}h+M~pJO&T+(UEesU1J<@9AbM?*GXQ`tT0s}rngKwC9k?!u3l(tySdIapi)#gn(ivT=MN#t~'
        'gt^VOzp73m9o#oWW<9#!%@!0~YDlLZW)yGaHb(}hAt)0f=!#$hf{PGjBFLxq$#~F2wHC@fYN(X-G@+;~5JnAY%JG~|;Wmfq4r4u*DF|ueb@oK0NhCS&a7rZq'
        '15b5^#0)x-F7bbJ;c&rZ2fgc+b^6!ALa?6_r!)=i9fS7POD-t6qm+b_=v@-Jbsf6(GMaibZt*b~)gMPS4NYz4JRU<oZ^k{oM{EmX=w~w=+A%n^*Cmg`_8~?^'
        'On?{*F?8~}M8sSH`&l>+D?*He7zHstVobnt-p}Z-r*Aa+pFgb+;<UC$6Q|;|zJvb#4gEWSUWf1S<qaj{F-s^eM=26{H1|BLp}F^hxf`aBgTx3W0hEFe8zDD<'
        ')^nRx*WVQ2V|wrud|!7=3FO&285z~xgLkHr(+>L3(2arKFEx*v4DZ2=|4)iIk5h0S-^Q`M7sqxkj&1lPAG`x!;;OwkwwL2%PGKQNLM#z6SHR#ieDKbG#8!;Q'
        'a2oH$X`GAGxE^=wL@XFF9NH<IaabUJTR7luA0ajqF`U;aIInO2dGq?M0$e`mKMZN++bm(=?~cH)0AodI`lr9>t?l)~^Idw+=jlEFeg&M(UO28j&}qr&p79ca'
        'uChiQ=W`xf*$b_lg;w@JD`&cl!*Dd`p_RSR%2{Y-543WoemAtTWITpe&O$4Dpp`Sx%1YeLA2AwYg7FwyITNj{#NFBv3qlMX?}d)fqKw06xSJVbGZ2H<Uu?=j'
        '_zXJ#bbLzRT@*rJNpoYp`8Dw83~qDXfxj${EGoa^WT#xUck-E>ZabUJw}WE0#rypbdb@H?V#6+v@8@=z=en2eA3ASr6Ion-#oM@eTA_8YaRAY2-6E+YZV`Ez'
        'ahd*}mYz!K8mWX6;Y|P_L7>aJRq}wS1Rx0jvgaMCyHvmtdDDvB3jKqV1C*Tr)B}*4X$8eIP_PD3a*N0Zp#g*-6uQO<4=haX-Ao*gt-pVz>9U5~=j0TvJHJFQ'
        '7<!dXxp+Fg&mxzV8y@?-t!$vzNxLg}-!Hyu^`s}qLacOl#ng^$4at-1$&xCh0&fwAR_IpjACMfZY_aZ=R46UC(+XGa&LnxB-mh$FkIO3ZUhpHq&tzO{4+y&D'
        '!I93ams9~1gb)Rx*0GQoLJWZXZviv|AxnU0xKkuR%D8b*B|t2M$Oz$1VuX?a5+KAL2Q3094|h6;Py#?+2r&`D8(&h`9-P-Ad8kaVIe79@?|?E|FSP2g(Wsq`'
        'r}u}v+m*)l*DZ1b$_Tw|s+SE=&ezL9D9?bt37~JZF6$Qm2gEJqRcI_18e0vG6+>fLuYgwndZpHVBu9NllhMCx$XLC-wY=Nrd3j}QgJ)-UvPE%rU78I&*f&S+'
        '8Qv-L<NYvN7gnbA(=VvN1<uk(Vb1Y3M}0T9R5p0dDGYeKl#Eg<NLx@M-X&2{Vxg1>($6jLlK3d$!Xqeg-X%>(i2+hs97uL8?~<UQLwWLm@Vlqf%iG$V3gm&9'
        'GW6*YOxgN02-98qG#JxBOrhaZ_}&Zpe}#sddqcxdLBo%I0Sz~z6s~N!4o?L_4o0%j=EeO9Hf`5SS}Kn%wJi)Vzs;0>J7wUHBnF%<f8T_SN$Yzi(cTV5d*k6c'
        'p9Hizop%N~_g3=24imfwE6=;9wzZ6ft{_B6OAO=xIBX14w`KeCPK;iV7s`smJ2HYCjV~T=uWJ(bFEzGj_jMbuJ8Kkp%yDScY+?UR@4^dJM|CA5JEe`cTZ?N)'
        'hRu6-N*nI3lHV;E8S2Onyq7)Dm)X0sd;1dliII-BY`UhagFg_et@)1Uc=UK}?cVNQ8J*U4DA1yDWVqL6peB{)IMV%-eD&x9r@Y^qHpoJUvQ;~Oe6%4vL`Rp!'
        'Zj2epPwe^d(P-$kJ1vfrEV5STwaRs))f;_f+NLQJ>sNmh^DyV{F?Sy3IK^b8<_sO;g@-J@DCo-vv8=1E*z{PKZ(~gBox1XDm67ghfTKxz&T+@*8$N?SUgoP!'
        'DlN3nMmj9$;S0isRiXYe-n^A3a_B^(eEI^JBCV)9?R5We|1S;qAGfZ`dkCUWBRflTGuBr=`Z%3OH~ZaU$Hi$~hs2|otJuk!J4w8K$E<UB7b^#B_7Aa7d)D=&'
        'C(s($do%-E)V2SelKz{f=CQF<P1c#MHm;#>9DI`f_>7t?zmYt|w(xm;NH>zE>(fn`FhQrAG-3O9wyNLA6DRyHI*e3>'
    ),
    'solutions/I007/07_instance.json': (
        'c-qz6%Z?lQd4}=50pG(w>rqd=@Ap*|JG(3mB#0N;jRr)KtZvc6COJIFl8sp;*~G{J0lYPgBwl0_B*@xGax=Eamyv&weITXoerCoo;`lH!Sk-Lu?IQWekbXb@'
        '?sq===*4!|?e^OjfArCdKl}clfA3HK_)lJZe7Joz`9VM3&ENFnH{D|2mlIy9sxGSI(MiAEjVG)9a`xVV?P{^#%~#9uv>e=(gF4<mU#|DN@w(e?`{i}Nxj)>T'
        '9)8omo=+G3{lU0>D4Y59eAz9=+r?@(zUkhULwP*3-mKpAvvGHPq=(~okIKh0ZdSAY_ABr1_V&nbKK*=rGhgm^{qX#&i`$2KGhdIdyY=Cw+h=vPm|wr%jknX+'
        '{cOJ&#`tu&{iBb5eEg-Ha{Jhaulo4@#%=$_zF$uJ`yCFq9-q(onX@uzd5*($=O@qlb+_5=H;4PEFXG`yx7p0g&t|y2y=We8@0b1N`rWY6>8+D)x9d0W#*_YP'
        'wJ8(7?l#xMeY(Clc^LOMSEsk$eQkGDei<Lf7{0W+$m2O*e*8`6@FR2RsX400=Wu(`R;T}ZbeuSQD&KIN@(jP_IOS(G;&Jr5Un}wCwbGo8qbIH$KQd07-unBv'
        'a`f%TdF;xGZ+hj7F7j*~e}gOM>y1;M;kUhVMi&i_<KN%AOq@Q*lWXPd-RBSNUB<t^cbWR@Tr1DL7yVzn=M2AmcKaE5|Djv{$NYME(=T_!2i~W*$M?%^zZpJ7'
        '?@!!5e8Am()4SE~p8Va@yL+hh$u}&E%x8D2-u|$Tk7D>--fi~%?H9c$pXK9Czn#za$1CijZJVf@QCybET~~GgQuW=*o7E4;{bsY;oILnpi~V-K?6=#;j?I_l'
        'C)t;OEO+DkpgAv=v(!1<#o5@0hgdF#&&xiOcjINLiH9du4p-;zK03eXe12KQ`Q?|x(eq3D@a?9na#_t*oAGKo-LJdl^xetVz33K;@qH0(hHHJh+m-@4)J=Jm'
        'SBGbCy7II<=-K!XLT8Wtu^-9d^qcjf-}S>ijnBXK{KQ@Vc3i&y@Cq1SZ{uT(mD8@e#rEX9{_VQ#dpL6c%@3E!X5LK}hxk&fhZW1QMfs6-!}E}$Jv;KnzME~z'
        '#Wg*fwj8(~US@~O=<Me0YWpzr!_bG9RzLmx5AIRTRyW<e<n!?0hI8ub<U5t0&2qcjloNL2-MjT|DQ~~QQ#juJ`}h07b9>~0?N*EOOm07B`j=JxaHu?-et3U*'
        '=9J;OeluS!?mv5;d#Mk_-OU%}!aK}xAMVxp@$&wB_HsYIm+jZ<)#iA$ogTUAcdu8&jW0I+aE0%O*UH13<rTD?jgRYWU!1&&9v3K|2-Ep?_<haccS9$O-~Ha8'
        '8ms)f{IeR~5?-FXgM4s;=mgUVK_?`gP}2zwozT(=BRb&{P7p0AT2i#6Xi3qMq9sL3ik1{DDO%FBq-jahlBOk1OPZE6EooZPw4`atpe2Kr3|ca1$)F{JmJC`l'
        'Xvv@@gO*HMGHJ=AC6ks+S~6+Lq$QJ<Oj<H&$(oj|X~~+FtPkn>%yAmBrXgz@vZf(x8nUJ#8yd2qAsZU9p-Zx%B^z3@d2&fpp_mHAR4ArGF%^obP)vnlDil+p'
        'm<q*ID5gR&6^f})Ood`96jPy?3dK|?rb00lim6acg<>icQ=ym&#Z)M!LNOJJsZdOXVk#6<p_mHAR4ArGF%^obP)vnlDil+pm<q*ID5gR&6^f})Ood`96jPy?'
        '3dK|?rb00licbpV*%N5VnwG3-$(oj|X~~+FY-q`bmTYLrhL&t-$%dB1L}_TrhL&t-$(ELEX~~wBY-!1smTYOs_Q@rKVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6'
        'f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkc'
        'VlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6l1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>'
        'EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Z'
        'sl<{>EUCnjN-U|wl1eP8#F9!Zsl@X664T-Ti7Eem>J#VT1k(vYCnTLv(+Lfo(9#JbI^hydFfD0X(zK*$Nz;<1B~443mNYGCS~6(Kpe2Kr3|ca1$)F{JmJC`l'
        'Xvv@@la@?cGHJ=AC6ks+S~6+Lq$QJ<Oj@$0C2Lx;rX_1yvZf_#TC%1kYg)3VC2Lv|KXDpbvY{m#TC$-f8(OlVB^z3@p(PtyvZW<kTC$}jTUxTEC0kmur6t?;'
        '(LbVPDil+pm<q*ID5gR&6^f})Ood`96jPy?3dK|?rb00lim6acg<>icQ=ym&#Z)M!LNOJJsZdOXVk#6<p_mHAR4ArGF%^obP)vnlDil+pm<q*ID5gR&6^f})'
        'Ood`96jPy?3dK|?rb00lim6acg<>icQ=ym&#Z)M!LNOJJsZdOXVk#6<p_mHAR4ArGF%^obP)vnlDil+p_^eQ#J%N^NX~_{SIie*;wB(4E9MO^^T5?27j-FUD'
        'DE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy'
        '_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FDUkcVlOE6f?_Wy_JU$BDE5M4FR8?mN-U|w'
        'l1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnj'
        'N-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#F9!Zsl<{>EUCnjN-U|wl1eP8#EyT}US$1<tRIo}BeH%(){n^g5m`SX>qlh$h^!xx^&_%=MAnbU`Vm<_BI`$F'
        '{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&ACdJVvVKI?kI4EFSwAA{M`ZnotRIo}BeH%(){n^g5m`SX>qlh$h^!xx^&_%=MAnbU`Vm<_BI`$F{fMj|k@X|8eni%f'
        'p8F%ccPG%2H7!}wk~J+^(~>nU+0c>=E!ohL4K3Nwk_|2S{NJP(VLu}5M}+-|upbfjBf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m{fMw15%wd('
        'eni-h2>TIXKO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfjBf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m{fMw15%wd(eni-h2>TIXKO*c$'
        'g#C!H9})H=!hS^9j|lq_VLu}5=j$X&LrXTaWJ61~v}8+5wzOnROSZIROG`eF{fMw15%wd(eni-h2>TIXKO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfj'
        'Bf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m{fMw15%wd(eni-h2>TIXKO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfjBf@?}*pCSN5n(?f'
        '>_>$C+{K=rIZi{?G-ORfHZ){ILpC&ILqj$+WJ5zXbV)X}WJ60fv}8+5wzOnROFnP?h^!xx^&_%=MAnbU`Vm<_BI`$F{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&'
        'ACdJVvVKI?kI4EFSwAA{M`ZnotRIo}BeH%(){n^g5m`SX>qlh$h^!xx^&_%=MAnbU`Vm<_BI`$F{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&ACdJVvVKI?kI4EF'
        'SwAA{M`ZnotRIo}BeH%(){n^g5m`SX>qlh$h^!xx^&_%=MAnbU`Vm<_BI`$F{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&ACdJVvVKI?kI4EFSwAA{M`ZnotRIo}'
        'BeH%(){n^g5m`SX>qlh$h^!xx^&_%=MAnbU`Vm<_BI`$F{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&ACdJVvVKI?kI4EFSwAA{M`ZnotRIo}BeH%(){n^g5m`SX'
        '>qqoA=|$L&2>TIXKO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfjBf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m{fMw15%wd(eni-h2>TIX'
        'KO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfjBf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m{fMw15%wd(eni-h2>bauiPF-NEiE~sB}cU6'
        'h?X4Dk|SDjL`#ln$>*^j5%wd(eni-h2>TIXKO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfjBf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m'
        '{fMw15%wd(eni-h2>TIXKO*c$g#C!H9})H=!hS^9j|lq_VLu}5M}+-|upbfjBf@?}*pCSN5n(?f>_>$Ch_D|K_9Mc6MA(lA`w?M3BJ4+m{fMw15%wd(eni-h'
        '2>TIXKO*c$g#C!H9})I*7khfb3lLd9BI`$F{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&ACdJVvVKI?kI4EFSwAA{M`ZnotRIo}BeH%(){n^g5m`SX>qlh$h^!xx'
        '^&_%=MAnbU`Vm<_BI`$F{fMj|k@X|8eni%f$odgkKO*Z#Wc`S&ACdJVvVKI?kI4EFSwAA{M`ZnotRIo}BeH%(){n^g5m`SX>qlh$h^!xx^<%PrOxBOd`Y~BQ'
        'ChNy!{g|vDll5b=eoWSn$@(!_KPKzPWc`?|ACvWCvVKg~kIDKmSwAN0$7KDOtRIv0W3qls){n{hF<Cz*>&ImM`1X(V>Y3v-WYCa7Lk0~QG-S|_K|=-&88l?l'
        'C7HBj(vnF_CM}t?WYUsJOC~Luv}8?7*0f|zOV+exO-t6aWKB!fv}8?7*0f|pOE$D*LrXTaWJ60fwB+-DkKRQ6n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZK=F'
        'eoWMliTW{7KPKwOME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@s2>ycW1@ac)Q^e!F;PDz>c>R=n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZK=FeoWMliTW{7KPKwO'
        'ME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@s2>ycW1@ac)Q^e!F;PDz>c>R=n5dtxlPC=>+0c>=E!onNEiKv7k}WOS(vmGL`8@SwqJB)&kBRy*Q9mZ?$3*>@s2>yc'
        'W1@ac)Q^e!F;PDz>c>R=n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZK=FeoWMliTW{7KPKwOME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@s2>ycW1@ac)Q^e!F;PDz'
        '>c>R=n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZP|K>;=VMQ0xW8UQp}>#a>YC1;t)a>;=VMQ0xW8UQp}>#a>YC1;t)a>;=VMQi&y%SW<~4l~_`VC6!oGi6xa-'
        'Qi&y%SW<~4l~_`VC6!oGi6xa-Qi&y%SW<~4l~_`VC6!oGi6xa-Qi&y%SW<~4l~_`VC6!oGi6xa-Qi&y%SW<~4l~_`VC6!oGi6xa-Qi&y%SW<~4l~_`VC6!oG'
        'i6xa-Qi&y%SW<~4l~_`VC6!oGi6xa-Qi&y%SW<~4l~_JsV#mK}Z?b+&){n{hF<Cz*>&ImMn5-X@^<%PrOxBOd`Y~BQChNy!{g|vDll5b=eoWSn$@(!_KPKzP'
        'Wc`?|ACvWCvVKg~kIDKmSwAN0$7KDOtRIv0W3qls){n{hF<Cz*>&ImMn5-X@^<%PrOxBOd`tj`_>D4pGX~>#}tZB%ahOB8w{J?2w$cBb&Xvl^x$%d9}Xvv0_'
        'Y-q`bmTYOsmX>U3$(ELEX~~wBY-!2o{~o=G`Y};IChEsT{g|j96ZK=FeoWMliTW{7KPKwOME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@s2>ycW1@ac)Q^e!F;PDz'
        '>c>R=n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZK=FeoWMliTW{7KPKwOME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@s2>ycW1@ac)Q^e!F;PDz>c>R=n5Z8U^<$!b'
        'Ow^Bw`Y};IUnfyoTC$}jN3`UKmK@QNBU*AqOO9yC5iR*V^<$!bOw^Bw`Y};IChEsT{g|j96ZK=FeoWMliTW{7KPKwOME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@'
        's2>ycW1@ac)Q^e!F;PDz>c>R=n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZK=FeoWMliTW{7KPKwOME#hk9~1RsqJB)&kBRy*Q9mZ?$3*>@s2>ycW1@ac)Q^e!'
        'F;PDz>c>R=n5Z8U^<$!bOw^Bw`Y};IChEsT{g|j96ZK=Fex8ZFq!LRiv7{19DzT&zODeIX5=$zvq!LRiv7{19DzT&zODeIX5=$zvq!LRiv7{19DzT&zODeIX'
        '5=$zvq!LRiv7{19DzT&zODeIX5=$zvq!LRiv7{19DzT&zODeIX5=$zvq!LRiv7{19DzT&zODeIX5=$zvq!LRiv7{19DzT&zODeIX5=$zvq!LRiv7{19DzSXB'
        '#JbI9{-#@eT76u7Rt`OSL{A>^6GwEsH?_@U$8<dA$BrHDQFVNH%*XqTs(S30o;h~7&ysHs$7cPy+wAt6{*mW>dQ8t8^OMK!p8e^wI6ZoN{&n;C(c=Q~=sn+V'
        '@WgYuU7-}*<42D>)F($L-EP-!-rcR>`msZL`jDSGbUT5oi~R7=@eXw{`tXpS`YPXT`r%jIK5dOInhy{8{jZw7?l#x=KckbC?+@sy1AhE~pSmkQbyxoI;+b#y'
        '=@8)_zyA_GIi#l#`SC-;ANH%BKBT7)-QD4E<jceH7t_^pyW4d0<!(G(-K-b=ZoXQMH~VEd^~bmOFki0syYcpQcl=~|QB|{kB2TYI<##{rw7VKb^i>y^Rn9!C'
        'no+cqdeY2vS-Y7;uUS)duG*>`8nu^`7k3YB*S|fv+tKt=O;eJquH8;^R<)OE)y(SYWTqTlMUHY>zF`;jWD@FPQeVw9>dUukXA|}Jce`CJ-t?Q3d!F^}M3p_u'
        '(eP_VJL;;g+>atP9eLV^J&CsJ8ecZO`?f1Lb}Gkb^;J8)zvoT=X5Rns<eo35bv+wh<?O1eC!;L0jM}z5^~<iwO65^btIJFGIU0@1U6)5Wsy%JW!x>#(b#;Gv'
        'f6vp^tbe%Q+vUsczxj{9{O!N|;#a@?#aI9M7q4FZ_P_t(xBv9FU;X{R|N5W*>eZ`X|L0GC{gc1@>L-8wo1gvbt5@Hz)TrF}Z$JOlfBntz%U->z>hbLwoARbn'
        'u7uge`rZHLB)|JZJh=kPTl;+04Oigpqnzed-_}=EKblro{iG?sH@do<^fQ$hEFaEY)yAyPYSd1;wyVlDnA5uN%k`(W^=0`@%<(~fd4IvpZ~F0KelstZb6>vk'
        'Y&(3yG}Zl!W%qj1cZXYjchj=`z*p<?mGd7R9@==d8F$NW@oqPtj{CR$bU)l$zGAo8_xGRC`^92BT;9`F8Na*k$Hz-&cv7c(eRB5tJDz&+gKfFLhYRE3gxCG_'
        '^YOadZu{AL->+YE>vHSKv#KweaxFFGL#L|BPq4awAHCjhR+IVord)7~<6RD?e|q=hyub9ysfTlhhy4BWa~mI?)B5$h?R?smCpS#lzg>6B?fl{49$$aEZnxi#'
        'hfDfo$h(*3VXks;zuXOP<EKX-e*UMgfy1H4p7rga+xM-0d{urj!#ACc?;iMvCl5c9{)_!k5&d%7kJp>B`f$Hj-D3ORx#iiFch1Anvj=l{q?>s+S@hdO^(a1m'
        '@AzWA?7PiyP|<#H^oxBr+mz=y9X>GLKX~0Q%Vn^5?9g^Ke81}S)-T`NV)%Lfzk0;8)lIp$A1=hYdhffRz5;gd*8TC)*?x<sc>Gq6eUA^G|1%GGw_22ETdtkq'
        '-2P=%pC2v{v%fCyw{Y4`_jdedzFOQ}?Yd~&ChGFpd70$}TUT}eQty4uRX1Ohi~IOCaQ6bLK0K$C;o&9y+4-UUa=TxzSDWJ%{r=ILe)oDc94H@h!z*gP8@|>3'
        '^xN{DHya-p+`f4D%F}UPtR_DwFPQn8;W@w5Nw^=cg=Kk<dcE2`ya#^u%b)({=Rf=8dsWqba(m^L7v%h=yuDPF4)22(*FU=dZeJe%$7iScaB^|nbnEqec|9)g'
        'qVucy{hP%hcE0<a@}K_!?HCDR'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-ozpdpy+n{>OLQoTWBugze%!Mj4`3h+-vWVmOgTHS(L1q+%PC&1E(zi!Q^YEV;B>EZU)LYlkxDXUU8%lx$g-IgJsy<c!UAj5+VOwqNWyyV>7ApU3<AdOtt!'
        'neX>A@7MP|x=G5)83q3gnx*)Rx&IL3pr3`s$`wJOA;IsRZtY79rtHd<_J0tn>X{vxKEmG=VPZhdU%jI~@%(r9^s>sER<*bBLaW2gH!QIH)>mR4StL8QODtlI'
        'm1eVKgPr`*c5}r*gWp6WU-7EPLEdVv=*;7fCk>YKM_y#dOw{<<Pdv$<7}jOUWvr0~-Jf-P+xhkrojV+&$Ndz2oemQ{*@`;F0eOtProST7(sqB?qZd~iggG2X'
        'V~#s1)6{l**o_zd4Z_PDCu8f(mau_(;R%9r@=60w|8E6fChHp-ZaQ`LwBDlit5W=z3BOFyH!^fRb>XzdqTQ<=`F|^<aK0fKQy(b4+K|3<^_u<6$C4|;EgTMM'
        '6V?6qf@Auu)k^#4JYINZ`ACt?qlMotck#-})uSFykF`_^nln{Mu`~+W{OJ6*%PC%8=Mt$x54S7Jw|J%GZlF@q39F6vZ+?9Kjo_R<XSK$DlgC@H<p13(Id|-e'
        'Fvf<GmYB^~@zT#Va66fnXrZy&q;l(*`N|-W+|Hz>Tddw4RQdSJd=;;DmgVaGL609_$^ZO8a_&Z|{9B>uUT<62d6rH5S+UwaP3>yk2Or~NgUf8~j_a9W3t5eM'
        'UCSm4JQ}u)d+R=`ii~to@9)#6-YT`;FTQ=70vFWuh>#G>a7b;<8J5zvwkrw4L!_yQ6Ck)*#s(xF5PL+hiW(r%E>n^AB0t-^D?dv%-qoVZdcR@&gX2jXq|YZt'
        '$Y~Fl^XdMHwBZ`R%CK#-13atC0cP0VP53;SysIrhl9*Szh$rqlw2>PTl>w3nq)wFND1DKUTu3OQv&mWi1l{__H9V6e9g@U-5Qw#d-MJB8W^l;6#LuA&N@ggX'
        '&fpYknkOU|Y8E9VliS)gC5a#Mlz3w2U`K95%1(A+0L_t`?yJNLI-(&7dg{$CWPotW*NC@Rx|_^fd?Xds6j1A0*Y3J~RlMd>O~%tbbscNl9_vK9cS=daPebj_'
        'S>LY7YXAI}iv1A1uAM5q-WjD6l5%d{@UIaKQN3$&Y6`8lFXR#WZ!BXPwFPXEY`#_ZwIDU(8|P&5p!;0r)wUo<ZdIgNIz7R9rzLPd1Tw2fYtre571v3$rC(eV'
        'YG~;lU{<RLK>FYYNXHKfQj>=N#U?-a)Jl?Q$DYR%&-ZuY{y4jdO?G#*l5GAyN1yh!(mWo)EKrad=$JuI(EMIF!yq1lFu_a$jZ!^7N#ahnIkVbKpv4nwN|NZQ'
        '5q9L)(c!rR&fFiBMh$2!u~Et7V8;sFV2$h<NHPsUZ+R`P7DqqALQ8PxM%)w{QfKX3ogEojF;-mr_Tq)fL`(CpRGPH2Ei0rf(P4Nfs=<4lSK67u71!NfCkoSG'
        'z3dy!E&P!~erfVjl2{JMy-J$!0khh-`UL$jO{zz0@m?#?II5vGMH25Zg#+mHiKQo~-5~M^+5QyfRr}iY+^T)sQ$Q<0Er7x_vVV{w*&LN+B!mJUSb&2C;0C>K'
        'VNG+UhWHat{8V@tTru2zVMH=~kzLaz{BCV1S))YddPa?$#X2OcgQY{TbjBMg3QOyv6ps=dY~e>dg702IYL|%<cLQw^)2OVLO@8Q|b*x<eggmaRFw1JrJ|-(I'
        '>Fv%hW!c^3X8pkh*?vV!*ahEpgF_+vni{=A6#XS)UNna+ZHa-OXRw20^V(8frcqY28jn!d2WQ?n<ixECmFd&EL%XIXb)Eg-xoAcwlckJT&fKcJhgu+RLQx0B'
        '<0u+G(&EjLDt#zP%x>P3OpXawGo+2T=xpSU@YbECOG6_+=7~FpESS}GeGFuN5@<M-#{UKyRjfHdPaWz02-D9d(?U#hFl~%=+_BCjtYd?9KKl*yQ#+$aGppd7'
        'q)U4)FZk_x{8->@p7@EAp+JMLv)GY4GFY$7tS*Y*$R@|Evy4SFc@ibk3@du$>C(t{L!k!W+CJrV*!WS@ahJ6nM_ATP?aNDL<w6|~UaN>Y6j9qZ5qzV@D|q-Q'
        'XI&PvoS)GvJ>M*E^*@)_^0J>4Ic<wGH{!;oWO7#T7D=LU<U*cUs6*w_qZ+hcN08(|@*zCKqjWfvj>A-Lm467+h!n{ouWW*L71~QSyA8o%kR^iDv|czGe>f15'
        'j1B4dx9QzC;Dk8QxXF5kfgDSy%_tBHvy$ji|2n*zP6OK7rck^kp1?aP#LMXIrH0249dC05vzoK+3~cZ)gk*!Dv6yT~`-yv+KCgTg^JevvS1E<};p)(ly^^33'
        'NM-o0;r-HED{Ks)xpS?`kJa``xk?>g!RL;eEz4#`-a6nodcL{ccW!N7i%$QJzuR{VMLdZeSYBFFu6f>rx32AGPSn&b(C~9>^=K<9u4KH9T4Gm$1?9lc>bE2j'
        'B_T*|C~@9O-d~2WjQ=x<?sh|v`s0=ySUhp@!euKi-msKy`+}Yjsgy`hNWvvU30%Gq7T8L{tyt|KR?B!Rc_+wB1aI_s)b&AUqO|mP5_mCqz}&@5qaF3&0kKwS'
        '`J5RBst|Os|2W7m?Yzq!c-;K!UfSo~eWTpM$6g_IM}4nm9gD2!F&Tt}FD*Z>Evvt5Gk8eU6K`;p&T_7&2RLzf>JG5D&1T?RS2e-sJi*or&!ZdeMSaolB$Fzm'
        '!09@=WCu!XP;&ool4lEd(;Hm_btTjtLE6fGD-n)b{f$Ssh)XFfo=>b&Aek!J+|rUJ*-USRr3Dvy8%D6eE+Z^N!9uTDkTiHfhYgpZjwZepzqa>leX11BS89Cx'
        'WUx`bc&nG+6WVa(->K2Qey!%~R}Y3qhx1ilCrw@_%YREcy-v=<q_<k;-a0CGq-U%^s4;wIF|#`Qn^W|Jij|Vhug-w?hk*A-?*Z>$0_QIJm}xY22hPhHk?TTG'
        'GiDeZ#uD)}3J#09;Qm5h!B5@#7~JHN+XDDz@KTd)G{>(8hE?$}X&Uwm5>}XmSG_3E@Lf_SO2#PRO&@t9b;-i>nI*&WvaP%(S&VN%OK&uPg?I2!h2KRJ>qt?N'
        'Yih>r{wG&!@3#&2cy<KzPr>a38X-ff%<7EWC+O0Eem&Z)*OEI*9F&MC3Ew3dfK-kfSD=*iE-4tL43tPH34bT;E&+SZxGhY5+6!(T0CsH!c6}Y~`aan8LA2`<'
        'aMz4z0U%CO5!?s{J+lBy$k~&Dc$oM~pEjNqXD>+<aq979Mi_(loX2{YDY6H<oVX(;I?)0R*3WyOPwS4|GoX!cKgWY7ytBRqp0HWqOL)SXmhgo4&P|6Wd_(Cz'
        'JmIF;=Wrkg9Yf(je#n`Mp9XhYjKkd>G^~|iSpQABgcADc9dy9M?~+KkQ3a(~kka+uC8eN*#!bRnly^zFxN$j3i6|NTk<{3!>F=OpwCz%CZh}T$&i>ui%LCJW'
        '4$ny^{h7oB=@cC#ecGki00Bsgrb*9Zb{0G^8E*Cr-^LSNC@862YI|2v5&3ZY#JXQL?i(Erw9D)eeWM+AfpzZ4BNUxc<dBoS!OFMqeG_!BAyA!BAij1(>n|_R'
        'x7(UFa%~C^8qzL#|By_6VA3qm*q3@pl2}p;ZM=Q&lIfT+VjRSTfb}7E1Tj0rG7)p1hS^~?ZN#8)L#{WWllS7pegy3tvPV;+`DW;neX>LOxfR?HQHU#grwkro'
        'eo;>|JVJ0(QHAJ2P<PMRko*Vq+0y>ftLbB96>qj4w7FZ?XNS`x^!s>A1qbI^1Dcq38;4$V9BGr@C551rff5NN;kzV#kfL$p<is5RE=h#L_2h1AoV+JXP;v6c'
        '(vt&v1&pIQW!5;v4wGP>?Xt&twKX0`R~b&RVY)cbzI4LbHX6s=GPOxq|99{{7_bkFZwGH!%!2+ey_4<C9a$U~I_b0jzjY7%JC{L|XUJiqzaIm$eSib}e=pHB'
        '1WP=}A-DC`pf9!~b{H`m#4aJ`j+pT@OdT;5#AYKFix~WQFUdwr_h18NESQE75lcagf*5+bM+#zCje{6vI_8WRI=DwNV0l>03$f*hEkrDFI)>jZ534mGwjVJ|'
        '#L^K%Ux%Z!ibNmIc<bv?;m@G!X<Au-8s2PbWWxk(1w(H)_-n8u*lzgTGQW!jJL|!9TVuhDyEVh$IhW>u7ndou7P&T>b-hJx@y|bwgnt^qf9>y_i*5cEy_B?_'
        'e!^Z=-Ryy*ZoE))IOp6?aY-lYYZ#BJox9pCq+;T$!)Z~6)yHhy{$Vo*aE5-|A{AHtdoDh67#k}+l|La|Sf7?$ys+|g+|~I3MAMTNhK%KJ5%<c?%Atg9>(e;J'
        'gvv{Csq>!`uf<syGmPTasF3yVQG8VX5Ak6aYgWd_-JGvUymqo!k6{+4q;f#t)Wv5m!?ALQ@?65tZ;=bcgK@<~hGCqM$`XB3%2Q<qrE;UPE5T~LPfGEE%9OY>'
        'ZxIcZ=Jh_w#b#3j*(G-G-KHM1!c{d<OM`8%O{B)F7P301@zv(u+P0=K`NtkIq^^w{@!C#XlfP9v%xBy)ypo~C-%72dD<2>{U+=@Q(5g(2<IVq>c<*GfK4V4P'
        'Je5%WgDz=v8BUd3a~2VDXWeI8Xat^$%m4HfqMK5>KEtH`BNeaX0US`RW*9uj5~?!_)Q{iM{L9PfxP(vlY^>anv(k`ZP@k4;u^{lCOPaD}0MTvs;&Q)--Q9Mx'
        '98}e`w<#pl_>+Ayv+uYSq<^*7-0CVWj^^hzHfkxwEIndtdQcP+6h7#ETsNMhI=6XOn9tKAga9~pi-(kZl(a75bD~=qVJ?AWo1mnko>>(em*BqJv2ug)bv?${'
        '93M7drY?YKPRCLZqaa2^ECn&Fb^$S0!Vr)1^kT_uH-CcbEYhk3qxaRns!IGK!ELwmKQ@rA8~l#}$7g{>GUb|bnt-?sF*0HrDu~4)RtXr10T>4{3Sd7I0Xskd'
        'Y&Bx(h*76uaKZwj713>P3LGd04)iO3m$X_UoH+^3e3g)GkxGFxcUy%B71X9T0ncw>Z1<oj<n!q3WBpHVRrtt<BX{{-n~*sdnQv3bbDwAxDq<RYk{Vh3p26yF'
        'zTeO!9tpUbidUh6ZE^Fz2I_?(t-rjSiA!kg-&k4IebkV#d$2s&Li$qKnm`KRFHuo1!E6&|doeo%*_E<ZN?MxyCDH9(%u&Sb5X(f&9Wi6XIMXmS#6Cpq1Y(YW'
        '4eJ3G$p&nl3t&3aF%DuB#E6KcAcobl5c5FHcsgdl5VtPaMRdDmSD6%-aCB3|<XxB(NNw8BoGYtpXt!L_Mn)3hes%q%0JoC?j*6=8r`_o;mJHkN3HKS0UA=B='
        'Ix7F!NBhEf%%N+lt}%S;ZSh8YzomsgrHDe#HZp|$v>L?A5!YuJn2xe77F>veE^)Ody2Tmk5=fOPa0(1zd|ZC9CDHBVRrqC?&QtMX?1whKU^T<w1+?)6)folq'
        'jOChtd4X0hUI?x3GY4AT^dz+Ug-W~$2HeC|3%Ci-kEdhCh;b030QL;A&k(ag>=I(`(=Y?9wg53@#AYM*@?u^0diCMvec_iAWP>GT^&36{FL{umnj|W)0aM-9'
        '@%2yQQj;@y9R|)@xT>po<h#uT(i|#LMg1fR9ALdVIKbruaDe&^DHdA-zjjGmX1RsvwlIAeVha&VM9dj61H_W2VS$KQB9@LA6)_TG9K<MqJ)Dl6Ld*#<eZZ>N'
        '7T)OM>%qk}z{LyD#ZLyfq?uSk(_d~vl{&*<4F*pC5y<Y}T*05U@+Iv_+4!8QA4R@B1LXPbF`s{Tx9HQ;vcAb=|C7n&Es-B4e~meg$$PSSKVXtp$&g;jh9)qU'
        '(}`|tUv$E+o#FsLe2+1nOIpMu4@0~@gLz8=DeG0kOvJEBk%FQzikUMI>-11Of#OFfe&X^c;z?0OrsF@VPQ;MjS63VRYPQ?ju6+axX-+m}s(5Q*23)&dpBfS|'
        'gcf(bzJ11F<ah~u?m3o~ih94aj>HfrCf*W77t&a5=KRJ&hyGGgcVqT&Psm_*olIVejy$Uc9r=To=*Y8%!I4GBW#Gu>{|k-`z24|Rbo*{XpAj^OX3TO)+aY(V'
        'eB7-|$lW&S%+{!KW*Gdb!%q*cj~z(<<3&2Q%M84d^}A&eSSKHPyU7o2-5hQGBHH?0G~&JBuoJ7MV`%H<XzLfz*6*SbcOb?@Yz<<UreNZL+BpPLaPBp|KL~fi'
        '1os2Zb-x8NC7!Kmqdb<beW5$Xk*n$&&ex;GUoG=v7yjhgYA$GG<iFICbQf<Op34mPDVTzrpc{Fk&6uFg!0Vim5B*=f75d+&zyRFH8@;W-Wg4~`v2?_!h>;LO'
        '(<;Dfjfe$J$D9yDyKh9h55j7z5nGJdq`AAK&2fbm_E}8Gt$aiR%Re;J0N)SVGYa6d%>VMT1aAUbxcD*pc(-gGudM!+{1n|ca4g1&yTbAiHNKJmYdu4{b1xdP'
        'i5(j8C>n7s8nMYy8`C*dc)_2{h3;P804{%dzcD!B_h^{Epkel*VXC5Geu&r!#9*Ae`~t?g`Y<+NwrIcF(=iTWXyz}_%)`*kZLwM=V(y3;Psh;A!_dsju$nJo'
        'D-hE{ED15^=@?dPMJyOGYs4}TL(hMKo*%}UhUp-thFCmeXvm|FU$G|oO8p!r{1id*VEN#1O+{8gjTgy%uzk5!-t%YY<^MAN{)KtxQ2QF$vrDWsM|J9=C%kr4'
        'pX;<A98<6!utq}fj1BY;FK=Yo?Hjn{kR==MeD#%iXGQ10QU3U^b$s~?KbFi{anIrAXn$Qo_E?^&LcT^Cs@N*wXUYaRtP#q+4vCtBY;5;)uO!6;gz}NGymjY{'
        'S>vM)<7@4`NBTWtCK|>bm>c&o2R{5@a8NRQWa4?JgZ#xs(L}%2`@8(kR=2P8su_@`748}QthYv&UnJ^Os~M9%Rb#ox<P*=HuGI-0^k`PA8Bcm>uK51fh~5u#'
        'WW(|oPouhDh|aE2G(7jBD4JO#qosVsSmdj3x<<FwD`e~hCux|V`ttZOL5FTpmTJDkE(dK-)-4ak;ennI{&-)uQ<37hVn>z-b-a8J>1<}_p7CPqY}*lq-B71_'
        'Hi0GZP=bV5Z8Sfcb+orfcc4ho&YC!<nEl>+3dINSh1yz6XLH_v@89V@7V`'
    ),
    'solutions/I008/08_instance.json': (
        'c-qaJOONBm5y$TV{2dlLuVq&CgHmoe8b}Zya`PAjMYU#VYb2SX);l(QNOFmh2LkwN7)gA{B}kC7k>tzRUVn@<Nj<0;Nx$83V%U$FT~>9g`p53B8q6Q{(Q7|?'
        '@?@~C^Ln!${P@Y>=WqSu&7b|`r-P^M^X25-P}JqKkUh)in-Co&al@oDPQtp*Cd<uYdi;F7oNwxKxyXuWtD{Z3=jCFxsk2qSUWdhXsP<;lH$MwEWib!;$1bb#'
        'x?JS*Y&~Dr*=_#(Fm6>XpM`0bcX77%T~OP>x65hRj=VQ*T^8?Ux8-6}hi3K3P_`q=Rd$`P+DF?}&F1CxO`WZan=swX8x(Ih&!0T`sQVUOwy`&(p6(y6!~2`C'
        'C|Y)hr`>vvJ*SapTw{Z7AK})p%By-)wR7lDlm0)wN%N{I<9lkn?9d&ahefEa@8V-SOb<^dd0mI<E}MkevWmcO^6I+z1l_&J)@%Pb=|A0#&1dmj)}d*JCPUNt'
        'eEjrP;phoCdJax<8cqz|9>LL5a5NpJM_%U9sN#AbiAvniGb;J+`$*30qoW{uJ4f%qkrQwt=Kt$HlJVo=oZ3h7s{6<c{mGr<hvu<3nl(KZhaKt`NAvBS?Y+0Z'
        'NaG*M>&0zY)az5%(%$iS!6y&otgPatetNH!ix|~yn3j3nSQeZ4y#EHScLB(`SJw|jo?d>V-&-L1JqFTydz-~NR88L6$I`yLtu=19a=P23+qk=^o3vI}o3Q<y'
        'K}>~N71rf+(;eSontJ2>$c*Dns4j8gb=jqYLACrK3str3e^#^YHtTW`*6UNYauE+kh+h_Uwyy?`^8Hbn(9UqQt=kCW(Rwegb#j+2VlF<cDVmexcOb`v_2Fx5'
        'CoGonP)?Uswk(RxDqj?Ly>WwlKF{_QL)E;xb-j)iLYw_#9J4mYKE@)3HO<;W;V8OO%v<-{)jZUpnJGISd+b<;=UM#x=Kg55Pu3MH(QTH`*FC@Rd=&|{mi>pf'
        '`=BcG$-FI2oE<&wndb48<;^ne*c}<(-{jLO?w#W3WJkkwb78f+<mmBw*_J-LCm;7OsZhN41B+?8yv@s4S~j7zN6RPuEVEp!>nb|bS$((KR*~zMUqCne{b}#7'
        '>_k}gavs;Qy&%Hti95a|np^sUOS7Y&mCN})XJ0zS&7G8&^SI?&2>X&YIkv}4c65@vJ7=?6Evs&y^)0udzF9U82UTeH_NF-{2bl5fET&lpXFcd$W*vc;JBxDN'
        'RQ&Bv2|eDssyWFd{u{q0&2fLdcRM_A5OPp*Fyvs#!I6U}hm;&f<S+&YA(BEQg-8mK6e1}^Qi!AwNg<L#B$Y@ikyIk7L{f>Q5=kYJN+gv?Dv>lq(hx~QBn^=?'
        'MA8sRLnIB6G(^%6NlPRxk+ek85=l!WEs?ZD(x%6?;sg5#?BmOJmw;Wsu3$G{w_tZ*_h1Kp4){6X=YgLGe*PRkrE);298f9;l*$36azLpZP$~zM$^oTvK&c#1'
        'DhHIx0i|+4sT@!$2b9VIrE);298f9;l*$36azLpZ&|Wzp7wiO538WH8C6G!Wl|U+iGz8KRNJCrF5J^KM4UsfN(hx~QBn^?YMA8yTOC&9kv_#SpNlPRxk+ek8'
        '5=loS9g%cI(h*5VB+pg_3RQtZRiIE6C{zUsRe?fPpf6Vycms9|cHrkv^OM#i{x1S{1-k*e1-k<~#h-$G1orV|yCz@<ehT~)_$lyH;HSXvTy8u#jL2aO4(D>?'
        '!9mDD$-$6=B?m_io*amzA(DnjS|VwQq$QG;NLnIkiKHcx7S6PVGi~8aJ2=x0&a{Iw?chv1IMWW!w1YG4fS&_?4)}TC=YgLGejfOF;OBuK<wOtsJn-|tF9m)n'
        '@JoSTdgcr(Bz=XXuaNW=lD<OHS4jE_Nnau9D<pk|q_2?l6_UOlCH+e;=-dy*dX)ArI(TwO$zeneV{kZ^_>~gBQsP%i{7Q*mDe)^Mex<~(l=zhrzf$5?O8iQR'
        'Un%h`C4QyEuax-pDDhu(Ad;3yIwI+aq$84!NVfT3F4*CEbZ|X7xE>u`j}ER!57(oI>(RsY=pns$NG~4vdEn=Pp9g*(_@%%v1%4^;OMzbs{8HeT0>AX)?+j)8'
        's}Q+h7n(rH!H|O`2S*N`91z2Z9LC^qSr{QCj1Uq=2ni#Egb_l*2q9sFkT60>7$GE#5E4cR2_uAr5kkTUAz_4&FhWQeAta0t5=ICKBZPzzLc$0kVT6z{LP!`P'
        'B#aOeMhFQbgoF`7!U!Q@gpe>oNEjg`j1Uq=2ni#Egb@P52mxV)fG|Qp7$G2x5D-QP2qOf95dy*p0bzuIFhW2WAs~zp5Jm_HBLsd0A|#9u5=ICKBZPzzLc$0k'
        'VT6z{LP!`PB#aOeMhFQbgoF`7!U!Q@gpe>oNEjg`j1Uq=2ni#Egb_l*2q9s_t{k{zCy+`Yl|U+iR0634QVFCXkcL1S+LDGy8X{?kq#=@qNE#w(h@>TwmPlG6'
        'X^EsIl9otXB58@FC6bm%IwI+aq$84!NID{UQ5Yd0j1Uk;2nZttgb@P52mxWlOH>6Hg%JY62mxV)fG|Qp7$G2x5D-QP2qOf95dy*p0bzuIFhW2WAs~zp5Jm_H'
        'BLsvI0>TIZVT6D%LP!`PB#aOeMhFQbgoF`7!U!Q@gpe>oNEjj8-;c-zJApI=(hx{XAT5Ek1kw^nOCT+QysV25&_xL7A_R010=ftRU4(!xLO>TGpo<XDMF{93'
        '1auJsx(ESXgn%wWKo=pPixAL72<RdNbP)o&2mxJ$fG$En7a^dF5YR;k=pux45dyjh0bPWEE<!*TA)t#8&_xL7A_R010=ftRU4(!xLO>TGq>B*JMF{C4gme)?'
        'x(Fd%gpe*mNEacbixAR92<ak(bP+<j2q9gBkS;<<7a^pJ5Yj~m=^})55kk5MAzg%!E<#8bA*72C(nSdAB7}4iLb?bcU4)P>Vwe9fI>7zt;C^&)KRUP{9o&x|'
        '?ne*zqlf#^Lw@m)Up(;hz|R9e5BxmvOMzbs{8HeT0>2darNA!*eh-8Z+jdKDCr^`ij)xvBa>gRv7_sh@tsNzrKD22!E(UYT){cuC?O@wCi#icy-zH~myGT_}'
        'Tf113lVf+$I(ypM#cTY*x@|1Ai?-LAt7npPrfsafZf8AH7wDn6)!wv?vT1bo(A15xL)|yvX&YkgKB~9uy+KYJ^xO!2NWZK?(ftzcp4g^mxqqc^O|l(y+9D^X'
        ')3amrFs9c=rPsY?+hC~asZwqFO`y6iiR+uZyVwUsVv32EVkW7~3eCOuiL=QhejU#=Dg10UQImUHi1E(Z(QM{MMH>Ga3k4V4U>8}_spv56s2Gd)vEXq|)51=Z'
        'bR0jxPhByYN}R;lkuB13nj1Hn7|G4V&89L6ZsODFM8baB^>Y3!RK1y}A)QE~I<=$byEW-3Px3gA7%Rm{i(phICQWj$V;?l6d3=~lv`^hEE%q~4;aM3z=*>JX'
        'oSTkjb~;PkWMsocMrk_n({WsVA~DJ$8ILvC(P$K>j!}-B7CweE8qabU#)Ez{sKdO6W>DY!^H<;g^^32*{Nlx*etC8E?SKCG?Vo@5;t&7$`Y*q}y88NGpML$x'
        '?_YfKn{Ph*+tt-uiFk<*|Ni+`|Nd<^?CL6U*_K8X4{O{A)8Xpwe~IL~huGVJhZbbpC<{9ashcHXR3x)7@$n~<*?1DBaU-QMOXf*xrokqobdsle5|Z2&E`*Uu'
        'B~5i4e}uT##;Y!GLpCpO%ci?p{NQQRH^?0NE)D9ND&+0c{VlPGFMPR*Bg+rl(6VKf<%@iNSC>T=o`+(y?V!}}?KRuX=UKD8i)DnLUx%#QI?bZ`yxurEf1T^_'
        '-F2MrurUq}ZSSR%E!o06U&W`rRmo6nI<m%($K!Y~6SM0rIk?_b%SqWa4?8rqdVBXi`)#Xs4aNp<#TS>gi(1{>t;-^ht7}+>=c|0tv|$<?wbE)^yS7crjykQK'
        'Z`8VPll8C%-NmkGuhbdsRl1{H=#T~ty)JeoyV#lRLU*!L9m<Z|ft~N3_5+UhVrR9N?ymMS3q03l?R=-T6XBk3r}mOv*B;Y(?Pa>JUFg7exeME4JF(q|GdS0$'
        'vD*lXcst!J>%;B$;>%CJ`TVmt-b|9w8{17APhxo+@0BEx_68hYf4Kj!kGns-(=Qx)JL5KAt;)r97Vpn;R_<?!w#<3$NAbV^0xmHlLI'
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-oDXeOQv`9>;B+<I9#>X=^#PQNxLr>jmai$`)CP;0s990=#BNC!{!0G|IHi($rd}p!t~QoPvncV`dFC*;$&35)EQzzBCoEZ0e*JG!u3|b<S$%+Ro1PT)!`$'
        '`}4d1c&>;0_dKg}t*yTh|HOLD{27NC_epHTh7B9NSc&m$i&I0N<gU{!v;1lL^JiAl3#T86Yt*6v*_t(y;d5{7{9f;2Gn%e+TV|Y!Rg!bvzi2ykNjcTKU(`I_'
        'mm<Sr(+<r(=`@;CjXJ8VZT=UvaoYTNsz-TQ>3_tizIOMn|H5R8%rrZaB|G{odOjMvF!QJ{?uhYGNIGwJX54HVlf_2F%8r`OJLBz;xbDzR0s=Cqo5b<(5e$Nh'
        'hWA3+gDV6Xf?rzk$qo{_I_BgL?|hBemGNcfJGR@M^3m?hld5;B5J4G*nHy{)omA**R3!?oXMTau7tr?qQ6wn;-=&IAQ1Nf^|D?iI;jfmd{as=J5&2s^-mZ=#'
        'otp?H6;ABn<fsPu{7N6bW92Hm{09QEBc?E)gcjv*N2eg8V&pgZU!id1OyQErO_zFZdf{4LKpNA1ScNf?_%f_f?4Hh>YN>dplfEA?*OTb)$Q{A1;EoMC>h{k#'
        '<ruy>bfO~FlcCb8q?O%OiGc+{<N0nyH;_cH(jbWDTZEP-xq>EdH)tS$%=%5JdsIH`{O`3lc-94e;|Rjk`K%4n#4=dC4g?Aa(eDHi2s98XAn-t_-?NR{vUEV('
        '{msMsjhPn}$0!wpeiydJxj$I;z>Ul<3%TIUf1JlH@JLaLLY(D?dz-rj1LJRTD9IRY&CjeZO1~yg(odMuvF-q1QgL-cx~&uf-5hSxl7`6DE(prH%C*OHPA45F'
        'G~|D|6qT%6w!DMnyS@B2epi>e>{O1LaSE>vCL)M_7&`G<r}_JkbUVg~ggKkYr_QpROwPI$ZBVBFF5ZcH;fONqMe7#z5S8y=PgVai?w-zg-Y~T?h}X;~Ez=o6'
        ';2_}tuxLkjW*4+5-Fck3Rmf1b{{cMzf%4oMooTa>AhkG+3h$5o+irp9&2y2Oq;eFMXa#Xz1$rH1cd3V>{ybUA^1bN=^c`Kz{cSBYj7v<Br|Z8?(`ye|dMArV'
        '5rel+<cK~y(Cv6;<oa?{*|pQiFzm^<gUSyr_b$Xr=hr20jQdpDsm99gp-%(B9p$^FT);ttN9~v#qYseddA}1(kq`$ZvwUB`o0wA7rRw{9VE|EtUN0M<D|*M`'
        '6pvWZuJH$j)XfhM?caPAD()PB?rVCn!#@)0qxCbFqYq;?pYg`1zjZ3^EP<FbV(%DHfv&UE&j_QPO3)3(*WHM*!iGR{qjhsOxzVP%o80(%vrTy88_j{?jZ1uY'
        ')bv}rY|<q=;i@n8dlh<IQNI-luj&Sa4|E9zm`kJ_ztadRTeMLtpG0p5dhJW7ftt8*KhN`u+WNoX!p#7=AmrW}o&3F|vmBj6^KPlZhF(ci=+mrU(A9O~u@5}<'
        'tP`Ilb>ust!q<tzHUU7A04#?g6o8=}KrjFm48&JpV^ua1BSbe;Ugx_N-Z}?sGPIX;0I#kPqKLVW5WSuSfd|UOs|{}tFANzHTE00tpF3;f%*Djpw#gV<o4J#>'
        '$@^r}KUdZID}N^U>-V(M_obKh7hP1ChjB24L@n^5vju&Z4|EHRaICxn!W#}M94R0)F;g>q&-nPxe9w9i61{K)R|mCZ+DlpNx3_9*r17(Pl4wR!7iIJNzS^4N'
        'l`b4jZ?2tmg6&%Po7Vwf3j1IwOCKPjVIEeH>mc3_D5|3M9v|K&f4NPdh`Z0x@xs`D5gl=vgY7v3OQeA-uB_r%!_nmk;v^iq;jo6I%fTwZr#(BP!dcb+QJ5Wb'
        'wA?)loe;`L5S<;Pc7x_B*bhf+Sv_QXotJKGovh`h&ppri=eh7a&Cheu)ydl8l8b5DU3O6my=Rt0Eig(sx*HIRI#pZD!9b#}E`i@cAx+vCE&mU611S6hNa#QW'
        ')mHF)&+e681pk8P!9oCfM^EaH=OcA;h+GT3#~?PaTzQy|8lGO`DA9jK1y4=HAWA1(k07av#CjnOW8Vg*nP<>=Q59d;g9-O|046+YNLM4S1rsjd7D<E`r#PDM'
        'AHi!t-rPeW?<=D5IuL&qb8cE1M>o;jF4sKH^Pu+Os%dolVh(r94p_JYQ4R!e^h=!UXuC@mwldq#j<?$(#o1uuJdN3N_2KV-2m!nkN)mWAp3iyu`gD$A{4os<'
        'tfNl(fVW0YnZ8q*Eg5bKbT|?kr)n?BJ6Pa0e4JK-o^jKHjyIyujX1TfDZ9WgG|u3tNc{Nk9wk;yc)nk#?OBdh4T3zi4Rc)XQk@wtU94FuDRPM!+}R;tQJuM0'
        '`Wjg4XJoiqXxyB+muqkFrbKV^9b%7S?J?j!waD6wv0r4@z$$yqnWO6j%Q>I#5EN{aWT{8l9g5sBWYQxbN0cmB-a&4`e?BUvS795ThUYj)LaNXJ@UMaZhQL38'
        'gsUxh=-XjBl1Q7b%Xh0w>Epi=cQa_lm8zD=kN=;X7rHM@<HDZaT^zPjO^0ZN6eefmP*t~8Qd4e${XJHZD5lNuQF-b%YRe9cE-5>l99%>IU_${A4jUL~0J>ko'
        '2X~Qcs6@Xl+8U-Pi-wtelqV6Ex^gs^)L`C|4|h@2!C>a^+(*3JG<U2nSZY{A2P3e!*;gmGO5(}|_V*_Eo~v(aP}HsE5^^252@y?NRTil$Jd78}E=N0fq{l1V'
        '$m)o+cS*70!~*xrx1=_X`zHpq+3UIN(e^@LZ)RjrDR{Y8-5^4@N#LV$`Ib*5XxcG9HhHawo46N#_&7ETJ|aHw5m6$Dtu{P6rh(Y?u%q|c$jr<&wQNrFWbO$@'
        'rj4a#X5tc-IeFKkS;N;2o1Pe&cGeE;rMHjjHDz8m;$j)s8Etpe@m~+z7X70w-Fzmi^NhcL+jRX{v%|qUZNjP}-1TeO8RMltDKvwOquxWwt5UgJJ{_{`1ZIU|'
        ';e%OmVf^Z?X{qMfX=>kQc0=o1Y5t;}1vR<1CN-xfb5o0<B5_F&FRejFm|Q6yc<`Y<jzt%;8Irb>MdFasRO6Mb&ee>yyvONJTjjUMa>Y-ki(?q$9Uso0Aw2ZG'
        '0L_}Njm=M+(#LXK1sfs=|Ma(+$(Tvq*lOB>VMk0*Vi;ML=J_XmU&TZ)=~;}csy^AmT!?v*g@xI?*rHCH(NmmeVeu>PQUHJ'
    ),
    'solutions/I009/09_instance.json': (
        'c-qaJO^@8h5r*#u{2zopOJi1bH$QUA(LjRukegQ^IAqT*?b(?zha+ok_>klh!$}apSHno+LoPvroQ))Z#<u)3(&T)R(#$-PoB-CxuFzH8tbSPRqV#I&<2T=U'
        '@Zf6Q7VTzz^^*rzzj)`DZ~y$KKf8L^k1wb1`LeB_`20yR-}vD0NG8$NHudW^pDs6xYBaoF&NpqnT;ydiwZWv@@p`e^wE3!7ul?f2HwUvFnxFXFx}5vx=PsN2'
        'rd|~Dd_7;b`Caien9SC+YL-uYl^5G6d;317-Q>Gv<##imTehvs_w&1Yv1xs`_h=%!8TBf^DOUZ^ZdbE;eRJF9>+;rDn|TM~-EREBgO9i0g3B)UZq~!Y;M#w%'
        '@r$w>mE-7kKV#1-;0$~0(2bodzbcw`)AVcX1L`eB)70U<bmL}Xj^lpeo16PE98coo=(K2C-`wX@KU+2d@omxEbZe>`u6Y<9U1>kJn1yfo7Djj3bYizYpFDh3'
        '9C`wWoWl{F#-XEaA93ht<FAIJ+tcgfkV(oo<cDX6zG8OBBs+n_3`hSD*`YF#*Tr!vJM>kvBWybw{?L=TVkYTp!;y)+ZmuK~-NEU;J>H#WhvPB)p}tw%`9-@v'
        'b=Vvn$J;-Nbyhdwq&}T%^&&)d=c~GCJIi7-pAYZH%{~BmG1kpu?VIlGJ;XAIbbpCGax<71xYyPG-tD%u-B5RGx6Q`yCS8S-K5zWGt~ULxG85-C5fdkA8bvM='
        '|47{4w^@Fe`=(iLqj<a@o^ICl!mrn-Z1p0fiw|EGZGNb9!(uk7fc*layW7VX^6mWqVS1l0LZLbCD43&h(#jaU4zLavESDiSt7Vff%W|_S7Ulh5-c>Q5=ZA9G'
        'boX@Ku0#3jOIwIz*2g%6Scb5wysv_z=uQ#u-S1X&-}-K)d^~sT*!rh=xPJE-b$OL<D{*j}74!AL&p%xSg1zN%@jeThx|q)U%4?J3BN$BcaL0;n8#Xg;X!u}L'
        'R87d7a+LMKaML}veU6NV*UP@H??*lvKC8Zb|3?;6wY)3p@ZQvg)<1J58y>yO#ky^RLz}nvtKBQo`sFvUUH$oGpWoSuu-fH3>|=Lw_(zc&pB~*|b-|^}=qL4Z'
        'ekffN)yUd7vYEQbh#5S?-C0%C^N?{pgTw1uG`5G+ee@h}&!Ww0wQRO&HniON_IB9~UNyc;?M?TP99f1(XHn%_HtVawA-4q(>PcCzySLf?{da(S|3(<)5`KoS'
        'QTMbD4vrV>-Q)i#y5OMXV93FegCmES91?O!$sq#=iO7LS3Xv2dDMV6;q!39Vl0qbfNGg$3BB?}DiKG%qC6Y=cl}IX)R3d4Jq#=@qNE#w(h@^4jx04s_G1wEZ'
        'r(n-6+ie7P0lR|TfZc)}_*vj*fuB9cPX`s`(Ip2V2PFqX4wf7oImG0UkV8ri88`@$6e1}^Qi!AwNg<L#B!x%{krX1SL{f>Q5=kYJN+gv?Dv?wosYFtVq#=@q'
        'NE#w(h@>HshDaJBX^5mDl7>iHB58@FC6bm%S|VwQq$QG;NLnIkiKHWvjz~Hp>4>Bwl8#6^BI$^vBa)6t#zZnElJOam(z}G;a{Be^VAlxj0(J$v0lNje1A7ei'
        '1neo;fu8|>2KX7^*PqUE!EPY|3;;9$&;URK01W`N0MG(J3ji%7poIjqz|R6d3;Znbv%t>*KL`9A@N>Y=0Y3-)9Po3%&jCLN{9@o21HTyf#lSBHelhTifnR*4'
        'jOnOCTyi+~Hm{=^anV7^!H|O`2S*MuIS{CGZ}U2;6_*?gku*fo5J^KM4UsfN(hx~QBn^=?MA8yTOC&9kv_#SpNlPRxk+ek85=l!W9g%cI(h*5VBps1-MA8vS'
        'M<gAQbVM>Hk};8tiR77LqEJi}iituo(NQtEWKY4KUA89?*ahqgcHox)zXbRtz%K!Q3GhpRUkd!vi-Ln(`q$*W1FoRtV93FegCmES91?O!$sq#=A(BEQg-8mK'
        '6e1}^Qi!AwNg<L#B$Y@ikyIk7L{f>Q5=kYJN+gv?Dv>lq(hx~QBn^=?MDn5_DIiD+2$BMVq<|nPAV>-bk^+LHfFLO#ND2s&0)nJ~ASob7%7y>ZqEtbYDu_}A'
        'QK}$H6-23mC{+-p3Zhg&lq!f)1yQOXN)<$@f+$rGr3#`{L6j<pQUy_}AW9WPse&j~5Ty#DR6&#~h*AYnsvt@gM5%%(RS=~LqEtbYDu@m$$VCStX^5mDl7>iH'
        'B58@FC6bm%S|VwQq$QG;NLnIkiKHWvjz~Hp>4>Bwl8#6^BI$^vBa)6t#zZnEl9%;J0X<Scj}*`&1@uS(JyJlA6wo6D^hg0cQb3Os&?5!(NC7=kK#!F3|Gs>5'
        'u;c&)4G=Uy&;UUL1T7G>K+pm~3mIr311<2gz|R6d3;ZnbbHL95KL`9A@N>Y=0Y3-)9Po3%&jG&}_{G3427WQ{i-BJZ{9@pDS&-b92sv-RtVaszkwSW;kRB<d'
        'M+)hYLVBc-9x0?p3h9wTdZdsZDWpdV>5)Quq>vsdq(=(rkwSW;kRB<dM+)hYLVBc-9x0?p3h9wTdZdsZDWpdV>5)Quq>vsdq(=(rkwSW;kRB<dM+)hYLVBc-'
        '9x0?p3h9wTdZd6JDWFFR=#c_?q<|hNphpVmkpg<8fF3EJM+)eX0(zu?9x0$l3h0pndZd6JDWFHn2|aT63Hx`WhtcEl)T2etSY$g#j5%fNXNhDl+H^ZFB-<%l'
        'KQB~>qwUZw;6#)|o1C@nBaO~j<$`q|?QoYv>o(ruK6kwY_R$V{GYm{}&a{v9*x+Jd+Fk6>&){I%McMVXc+s@oUNX_cht2yQ2>VM7wtX<jX@j1dp)b;}8((f^'
        'jOWkAfl0=%o;!<l8GCZM&LSr*dUlSUony|<F~>QB&lwLs-M#w&e)pl{W;1M&ux*jEzAd&jDdbAxs;u(SOo}os5@!pYW}3{>nK3r2W~EI`Bog~Hl}v*}oMefc'
        'm9uH)qwq?(kF5J7|8d#0%p{J(%UaiLp|n+$WRgf+xpG>G4Qt!fmSLg7xarhLVWw_YN$TA+PO7Q+!?Nq;{E2VI0Z%1Tt!&zTw<bx8s0izbu~Md5dZRiuNmRs|'
        '#a?|<guz0By>hdpJgnUKC$;}@uyR&9SEVys%_28Vt)EJoB-6Ocir7XHqAa5<Q*YBW4NHe8Q>SGd!b!7P;rtOr*YM!D?y*_IcmMqL_kaEBo3Fom_NQN6Uw{9f'
        'KYst`-#z=oKfe9TZ?3Pu{nzK;e){`opZ@l{FaCCY{Z1sYgu%am`OUvS+fKW_j$FQ@(S!#)BtkV=-TyC<{O}M58F*~av5T^_vyf}E$fspA^V2x|t!kD{eI?;F'
        'G90!=l$grfC{3nCQbax~Z0WpDO(IF6AtSGzYje@ocRrujcXij6BwV=aK3H$!=<uwxw~a6Q(Zk8I2seDW3N!1E`q1)alNXC(e&5z*?w|T{v+FQ0?0qrY%;$NR'
        '-sLjDFK&FkO`UF2Ltbx<p1-Z@<h^xR@0b`zhrT(%$%Z9<UaZ3CU{~P?k}Nz;(s!Uqvuxk6=;~(EET{FhxyG^S!@K+YIc)2&Z@_W&PPlP-zp2&j{kkrTu)B_>'
        'f4V9bU7v!hQLBl*t5@H|W7LV{e3!068;KV?v|Q{O@=BdUUZs1;g$^Rn@Zw_Ej*Fc;E_ClW)xl%jF5`T6ksooq7dwx<boY^$+2FY@B<DMkoCx=PyOEddO7a?='
        'NnWNq$%PIjm%Eg_Zl{vx*<79JVzf<zML3&om+kTFd-nC`-+lSTTW?2E_SP<C!*f{Qg;OPpq(A>AHy<6Y^~v@RkB6@fgS@yaR;zk(lZVr@p4EplqJPPG^NsN9'
        'zpcc)MF'
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-no`3sBP88US#oy|t~CZkd^G$zm%7CTbUKOVo@sLH|XjQi@o<8t}DJTE6dY4_94R6A>?{WFkryrj~{Hm^+!z%0f&nUm0Y+A~9cU%02&f?%np@J9o~UZ~lDW'
        '?_=hiGxH(R*RE|64>MP3e_%1fPlx$iTialnXCotYE)7il8ti4b=BXCd@P&9N{7h%Z3nTjFuRRWYRq(A%FcEj@{5?vJ!|0^F_b<(VY0TNO!>hUxKRV4V6$tzt'
        '3CYV3Ivfifv?JV7eaECFO=oGRqwiqi+=tgQL-fIwsV@KIh4%yVh(@1=w0p^Q%M(?E`sHqcAbDZzUgI`3*MDev<NDRFyN3O9Uj||RPR`9P39{%T>zSuymxILz'
        'O9oa7SV&@}HOAS=8R_EWf;{YW80qTdiX=IakYpz^(#^>Y>F(r?gq$EWL;`zEK$7Pua{kZulzaYbuNdxxoFVg1JGywx0quSlgLb=%Mw9Paph?l+_Wh(t&t@r#'
        'gj=IAXlFmN?y-B>dlY|OrB^gzK}mV$M$U^nf-hbFcy*7*u@zV2lCse^-Z_oenkjI&u`Agr13I?ylZov5$JKaY+k+VlWLijNXx`V6*(sx5JOZIYu6z~CLFspv'
        '<6<w+OFkzgKp;ROVZsK456B?=FDO9veooXd;Q}Iq3H&cua6B2#5I-gN#HI?xWel$9y2y{m<LNP&%>6>Kcq~gK5)uD9@uHv@hsST1<7oS_Be?$kSPhP5hh2s5'
        'x5IA2(+F5Id_MuZ2T!xd9>n+CV?FRR2W$Wy<yS+y#ops9@s{aIeWu25>Sk(%Lo3Ei{K!pRZ8FZt#rN5%bGvxINYb_x^RGXCD|vhB1I1J2lJE5@`Osb$;<JKd'
        '3^J3<z<joAw{KMo9FOw|)-GuV6VF|v0)|Y?kL;!uH>GBT=6qkt%Gk6sMsjSVNscGy_tv_k8ie-jiV9Ghm_xhi#lqCbp?7eVaT&R&n2Kj|g+d|6m5ECjl;dt)'
        '*F?D@C&&`I$n)W?!QaJgV48p;!xa>eAbACMOMw$IO27{b{04@P7*xm*k>?HA9gi*yRIVM4^3E7tv|i4Gg8UkrPwp!mef=S@hBJ#WeKI~xK$Ib>%c}~1e4?u%'
        'AjF7jS=9=0?4)zyC~@{R_VM+bT1ssjC%(5=+3p+`#!{hdZKW*3Z}>E6dIlsxRnMZR5rKj1a^B?0HZN$)EoJ-Vut}E6#WqIDGXF+Kld?1XB((NsEHxrHkZaLX'
        'RoTIb@9R~yKZIF`t)6teZH<5?<!2BjDAgpA%4W@Fm6P_xw{{Ej?UhWAC#Ebs`i#Dmms6cWljc8mme8KOF{1`nnP8~cGiR?_aI2-QoQ^)4GVSbnY`{aQosoE?'
        'zaX6w_3nwY$a@)$B?_Mx982}lcUjH!-O4Go+-g{AY0MF2@DB29nYxS@WoRLzSd;}49w0%66D5pNQI06Fsy0blWn6u^sgAxQbIiDN)-?8!_okV+tAr4{)Yy8G'
        'X>|!GnP>KS2hi2oEn${672LMK8g5?COQnsk`=g0yO<p)Eq>V#0s8+ViQctoB*}m(gnwWrGTCBZ|o1{*VXGx_~9_3m@?h5JPP&Zern5^M07GC<EA?4*S+@V1c'
        '2|kjL!ww*&fm4g?rM!MPZ2Jua8VD@6T%x2uTa{&TFKC~#-SVW~?<pqB9z{*~@rl>Xg;fRRp3|%MQ;SB{os;Z&X!MrmoM!b@O5W^$?X2Ohh6AIRqcF^eAr8R3'
        '3;-kKO-66~g{f9gW9wr~+3AaQbUT6m%bxhrnbS*g(+Lh?{*i^9DN_^OGmEzq>*E~|H5J^>(Fb$0bBhVR4Rl9<WhbC3Q+^WEgE=gfeL9|7-gdjbqdTZ~P{rI6'
        're@)dYrw;<f0;r9j0iLE{->9+084BI%s~kl;xiW8D{+<(!g|c8rZu5g%lrK5X^`H85x9uwRxJF!TmDKW%eS$$TX{d}s)Zv7xTI`J7WksJas)yPW&2UNA*-9M'
        'ANHR))y^?psfK;-GHsDm>mm90ogW%*&4F1v%v4Nwhp!I(uL9`zg8MOWKL_q7!^|9J+2zrijeq5qU$c=K-I&17=Jl`Zp5?{4zq>ph2ic?M4@TFEOxf{8we;he'
        'ZS@qt3UP~)UMA^L1hT9=dqT(mX!CM2P+z`Lk~)8|Tiz63#AJ-rQ#LSo?pehA5Jcy9M^_R=$fGNNgTo~_{0zd)(9l+ci5DiCrrMe-gi6URufh{O&oM_po+Fwo'
        'O(cP$Pf2QY_$@gQ-i(odP{7y4B9Qx%c$aLTe}&0LnXd0fL4>V0Al?OQPd;u#@`Zfd^r<piSck*<g%H-He`_p6quuo5-M@cAhKq`-jA4w71Wd`57r`N2lk-Hc'
        '9cs<SSv8XRXMr)`j7x8AWZ;a6AMysk)i}gGg0BW)9|B)ZrfD^}n!&@Fec)=;#VwQcGQG-Aa{y}Z`)piTWInHN<s6=%E8A6JRxA~(#z@NA_c9%fiz#?q%$b2n'
        '5f4v_dU#TNV(=`P$^xnFuqOf)1K0H6MkL^Ne?kQ?Iu4_DfR4Zj4I>pmr7+6*1AQNJKGm@09acQjJ7Dg)O(qLUn?LAh_AtH(n+hI{dtjPg=2m#YN@0G4@AxH+'
        'XPf->eH_U7@<7fKsxunTMGdZthTppue(wSJy(1W!ddiUJXlF$QVsM4+zgwMawYWO7i(-B5I9F@6`Mf{+#=F2M6WOxQ#+Jn0M+0K#y9blZ23p2(F-zTpqVc8P'
        '(x8UK#if~v76IK~G}OWm_}JB}w38M#n>KJeh(E~IHt)VKSc7N~WG2u5nm#;m{=+Nv5M;bEJJXVBRiTYrNP2Vs=tBkuB_@#U6ZX!}C-QG}DVDXj=cD-JY{l}t'
        '&B$^R-=tJ5YYcz6R0k!FEBR`He`EY1&3kRb?SkORY0>bCJ-fQ%Y<}>^=m^YIq+?w}!px9!cxS}k@VTAh1I9gj?dQ}*3sWf=?NWE_&yAgtwG%_ceaqz61ZBk?'
        'hbzqAI5jg*A5eeO^f+qAhIDjvwAwFpo+G#RoruuU`6pF|WR('
    ),
    'solutions/I010/10_instance.json': (
        'c-qaKOONB&eMk2O{2dy#o~hyQ|L47=vdhvyg3Kbj=>b7eR264blB`F&+lCj3H#YKs0dEb%k3}{?f~<`sU&izJ7`c>G64fo$scy%H=g~c*dr6T;6nVNaXYP-_'
        '`<)jrZq}Q6vt8f()r*_I`}FU>_qTujH#Z;cUSEvAXq!#<s;yqtvu&Ful*Mhf9~-ypO*LL@=aaLS*NfS9(=FyzlZG~F$o8*y^W}C^E$j8Vo!_;q<FF5hU$ysL'
        'Gi%@8cCqU2x_LdT*0aT?dZ=HYwp*?iui8mf?~igf{&-A>jUN`1_ORt!yWMonm(@cz-)`Fe+_PI9w&<4CUA^4BbU3T&th>A4RO{xxoor`4h|l`hU%dFy{--qM'
        'aP0k7A01y@x8L8k^QM1Qr&ssqb3SvDaHezY(Vb78w99(6*{*i`$Zv~m_{U&gy;^nYQ|f1h>$BQ<ySjVRPr4nv`MBO}+SQwC+)fv(g#W%?-SzKhVL0pfa&~Fk'
        'dYXQ!_MrMr^V@7c=f@wtFDko$O4m?jmr>bhc#tPJes=Khi6j4T9R3^}`s1%0yK?1(XI(kPZFvDseycz2wUXVAJ`~QSYsKF8S}ATvXK?I2uAJw=NoV+ha1?LL'
        '1DyV+&ky&#<Bc@^Lw7fSXy=>trQ6bR;`!-c{0dIHRl28NzVf<xI;w|u($$-OWWJrvhM&jX;{oW}2RS?t{TUBr0Bt*8x2yhfaXgj*G8;@xA9y!;yl4)mus?zR'
        '!LnIx+rwMlq=!+pYS-OlyT3+mL$E>~i?YnJkg5Gx;c@P2@q?;etrq)t{rvIe@pj$K+x7a=ST|4CX`6nSZ>r<Nc=)_Mdr0qgaCTYkjxSy4U#62Dzp3WwS$I05'
        'G@PA(TXc@v&i~c>U7vrvyZtwd^c|TjR@I_uw#$0nycukFQ_p7A@d3W-KhpJPogUb`hjBWr>F$t+Oq+C+lWO<eK0DY;AHZ(<!*bSc+I~;f`L^d1H|^^xy?_68'
        '?k}rq?+$6&w4SX8^V-+T1avoYeDmE!vFhsaZ08Cio$ixqXqG;}x<8E=a}5W+zpW>$bRjio*LNDY>+c`COXlq5^<sU3e8RlDXSB_ie__WoSv=HTGQIxL*1P+t'
        'hL3>7e7#wv37cy3W_ggh_47|)zxTIy`}Ub#IIPWLmd@jF<7hw5!uidkziB=(rN5$Ib&J_i#cqotdWfZu^7Lc~Sr~k$`+HU0&C(^egK#v=?0h^uX3oCX`+L!L'
        'xm>LF*V%C7q21gs`WJ6jZGUZV`)|n!X8P{TC)FO#`etyG+Y?9+wx(P60=`rB0q;kN%_^lo(~nvI?f-aivv_BMXoArMrwKVt2s9zmgn}lNG+_i2L?lHdMI=Qe'
        'MI=QeMI=QeMI=QejYt}iG$Lt4(ukxHNh6X*B#lTKk#r*IMAC_*6G<nMP9&X3I+1iD=|nOok~xvgiDXVBb0V1&$(%^$#o4ce-yJ8AIe`oWG7!i>AOnF61TqlF'
        'Kp+EMl7UDDA{mKfB$AOxMj{!BWF(T2NJb(ViDV>_1(7U>WI-egB3Tg0f=CubvLKQLkt~R0d6lG*ZyNcgk#8FLrjc(N`KFO?8u_M?ZyNcgk#8FLrjc(N`KFO?'
        '8u_M?ZyNcgk#8FLrjc(N`KFO?8u_M?ZyNcgk#8FLrjc(N`KFO?8u_M?ZyNcgk#8FLrjc(N`KFO?8u_M?ZyNcgk#8FLrjc(N`KFO?+Q2uToIoUVA{mHeAd-Pd'
        '1|k`VWFV4(NCqMqh-4s=kw``&8Hr>hl95P8A{mKfB$AOxUKdU$3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5'
        'a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQ'
        'vLGi5a<U*N3v#j`Ckt}2ASVm*XIfA}B(MFpn|7*|{=W9~KTW_r7)@}Rkkf=f6CzD0XhKO7MlivMq!CFYl13zrNE(qeB56d@h@=roCz4Jiok%*7bRy|Q(ut%K'
        'Nhgv{By%E}6Um%N=0q|lk~xvgiDXVBb0V1&$v`9nkqksK5XnF!1Cb0wG7!l?Bm<F*L^2Y|NF*bXj6^aL$w(w4k&Hw#63K!{;?ut%k_C}0h-5(|3nEz%$%050'
        'M6x83C6O$NWJx4TB3Tm2l1P?BvLuovksM_g|MLeU-!$?~Bi}UgO(Wkl@=YV(H1bU&-!$?~Bi}UgO(Wkl@=YV(H1bU&-!$?~Bi}UgO(Wkl@=YV(H1bU&-!$?~'
        'Bi}UgO(Wkl@=YV(H1bU&-!$?~Bi}UgO(Wkl@=YV(H1bU&-!$?~Bi}UgO(Wkl@=YV(H1bU&-!$?~Bi}UgO(Wkl@=YV(H1bU&-!$?~Bi}UgO(Wkl@=YV(H1bU&'
        '-!$?~Bi}UgO(Wkl@=YfTa<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5'
        'a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`Ckt}2ASVlQvLGi5a<U*N3v#j`CkygtTTn?P'
        '%O|4&QF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4_EOYdirPz2dnsx!MeU`iy%e>VqV`hMUW(dFQF|$BFGcO8'
        'sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*4Rss9S>aRQOdiDV#>fk*}-8Hi*cl7UDDA{mHeAd-PdMj{!BWF(T2NJb(ViDV>_kw``&8Hr>;Bnu*05Xpi_'
        '7DTcjk_C}0h-5(|3nKY+d?|`AMe(I5z7)lmqWDr2Uy9;OQG6+iFGcaCD83ZMm!kMm6km$sOHq6&iZ4a+r6|4>#h0S^QWRf`;!9C{DT*&e@ueuf6vdaK_)-*K'
        'isDOAd?|`AMe(I5z7)lmqWDr2Uy9;OQG6+iFGcaCD83ZMm!kMm6km$sOHq6&iZ4a+r6|4>#h0S^QWRf`;!9C{DT*&2g;P(A6UaayBY}(rG7`v0AR~c{1TqrH'
        'NS9<Jl22C$qV`hMUW(dFQF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4_EOYdirPz2dnsx!MeU`iy%e>VqV`hM'
        'UW(dFQF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4_EOYdirPz2dnsx!MeU`iy%e>VqV`hMUW(dFQF|$BFP~#U'
        '1(AHZz7VySqV`hMUW(dFQF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4_EOYdirPz2dnsx!MeU`iy%e>VqV`hM'
        'UW(dFQF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4_EOYdirPz2dnsx!MeU`iy%e>VqV`hMUW(dFQF|$BFGcO8'
        'sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr8sp}oA?C5YlnQG6+iFGcaCD83ZMm!kMm6km$sOHq6&iZ4a+r6|4>#h0S^QWRf`;!9C{DT*&e@ueuf6vdaK_)-*KisDOA'
        'd?|`AMe(I5z7)lmqWDr2Uy9;OQG6+iFGcaCD83ZMm!kMm6km$sOHq6&iZ4a+r6|4>#h0S^QWRf`;!9C{DT*&e@ueuf6vdaK_)-*KisDOAd?|`AMe(I5z7)lm'
        'qWDr2Uy9;OQG6+iFGcaCD876YPF;x#MD3-hy%e>VqV`hMUW(dFQF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4'
        '_EOYdirPz2dnsx!MeU`iy%e>VqV`hMUW(dFQF|$BFGcO8sJ#@mm!kGk)Lx3(OHq3%YA;3YrKr6WwU?syQq*3G+DlP;DQYi8?WL%_6t$P4_EOYdirPz2dnsx!'
        'MeU`iy%e>VqV`hMUW(dFQG0pmcij$4IDeLXlzo1_I__yiS4OnoMxnSgw%bZY`R<tQxAQE!G^TgPj>}PBILhIeu8ut(X<l3&)jQ{L8a*7Xjk3$5yKU1)a~eG?'
        'R{eOigT=oGL%KF}IM%^>>Vu*ER;LBCk3)|~>F;iJIK+Of?BgoJyG6Di-)eAT#{pd)uxne`yY#zN+w3chxBl;OgORr{$HS1WZlu9RgN0oO>**erJnmO{U2TVJ'
        'RCn{`c2lkI>;2>7#@cdJ25<7wcpQtd*Itk7NtTb=rU{|Q3ZKL>Z=#x5hqf-ga2sdST5Vf<NH@;ML+jU0KJB(_Mv5_cRlnMGlTWf@q(X5Ln(;(=IrTj4v=|j>'
        'ALFsB_Hmd_RJI`<#AK}YxZCw&_NrYC_B?5eu`;tsUiLrdUX*oKr~SxtHKjGJn~lB5>S&|bT3giV#ad~65~f9S-1Dk^)wMqu?0J+<cv4RD$utY&GH=H!i((un'
        'qdMl9(or_qXk=|(mSx&?I?6Iw6Vu_8qiJF@x*0A{ecJD7dFrqK>mR@Ux8MEY_rLq**Z=VH<+uO)^KXCi&)@v(e}47bpS*ne)qnrutDpVLH$VI7*T4MtmoGof'
        '6qR25k6-=afBtE|*~^z%s17t%>6@3Xgvssl&HpEoKmHI0SKw)d^utj$`Lr#<G;7Nyo3`VaegQNcjoXQm@ueql-Ct^Lo|VP8F6yk!>bwbUn=UvNg^kj$RNh)x'
        'eA7L&)vSBy`gP#b8&CR`j6G(@FU#hB)z-UL9~UscnWqnYu}oWbKinN!wOCd4yq>+;bWPR1Zkz34P3Pfi<J0YIR`r*6vq<pkySCb2I{irvd3|#B{o7By{bHT='
        'ce*f66LzaXUtBT1oz=_q>fo&GHp_~nwHl2^VKh1|7=O22Eymq`HS^Od+n+stoWpgrA6GoT`80iQ)$W{@_ixr+Q>T;bQMRv_^}Jsf`sQqH?@hhgu6L`ZpREMH'
        '|7z}V9oMuz8$Esg=L>pYU8eoLmTG^W<=UTEvK>|!e{z}hCzncpV!8B7OQxT%Pkwzl_rKudeR8SyXD|2uoD;mZ?ECel-!B~Q_4VDKxeWY=ECv6Z<=~%K68`CB'
        ';Xia~__yKQEXH4?uS)l-Kj-pfgZt}Xp6*Tei_PiY_s#Er@%68M`N{V(WuF|b+4M#19@1?k%e1@y-QNB1_+CHW|HJ1)Z5Uh_5A|}{&F`vo_w1(K@g}j8obP@o'
        '{q=vPkbRc'
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-ozp4K!4FAICep=Q*|8+tzNiN?BQo2^F#^wqzBJHe!mwp(3M9-ICC7&hu;(6~&m0u!Jy~>5b`T@I0q1##?!5yxXn02~Co>7%$K7S7)E}vYYdqIrBTe`}uwE'
        '%m3c{|K8tUEpo<;nylYhpG_Phd=7dXa9_Q8jUMX=+i%*L)}CxP+2Mcx(Q~rR^1iq1*#O%sr^RN*#?$rpeh*7EP0^IM3Gz~2nlvfn7wy?|ZIS4Qpc7YzeMF6+'
        '$``Vz<j~Pq%4GAgl5qElCv3Hl(Z0FK<9&BUq5hm9!Q9aCSM21%QAK#@SZ9gFcxOkuYmu+}_^X$)?vWQ%^7z2x?V-bP2z}X*ti4DXbfa@`ZJ98}bw#+{oWx6}'
        'CjLaHyr%3v{OaJB6XUWX%5Is>SE*i`?dvi#Pw&vUtYv-n9RE9`O{@!bE3;19You%0o{i(LHu7ZE)MaMbI$X)nqqnxlq-8lc@G|V^u6$D?f1j?py7c#eVVcj+'
        'wb2<H>6ZMkiA5{u|Kf)k&SovHG0gPYQu}L$`ea~Jo0g$XkKtz+(pmf(!!eqc55LYZ-N(K*He)N@f&XL)UD3MLgMZKPq|f}?`59K*Y%eZcqwC>(@76Cq^8irp'
        'p)+fjXJ~GVycoAyH^kSu=2oW9*4osJ=!{=K@_+He3i?L6`lP=$ed}NRJ59fvwC%!QXQXhUk8yv@%|AE)(K1t;Q^8#;)t{$d{^ho%^%sY)0BkeuvhzP$m(o?U'
        'W7GN?xxIf{S$fx&7~A^uTD)uxx}KvopP7BmkleY{hsZLm*%_N{d&zm8IaQX^RW6>F=szO)UYgrgZahEHe^jzpS^yN%aY>rA80goD{?iKN(#mWjlDNg93xC>C'
        'M@buTOAK48LgyG7Pw-GK?L?H1NCZeGct}Zyv;9e;h~+Bu>UA+9sDIYqVVZd4>M{Iw<&<+ZoVp1r0uVjFi=d+G!<gjWTy=)s?t`UV7pEmeZbbX%u{7D$b#keR'
        'U^Yoqvn++Gx0<49i*f*M70^kdmgOK+&25UMF>=;X(%pa}9vSl}sRtGtp?E0|iefAt7U+^hD{E-%grvWrob#iaXz$5m?)OV*t|_f6`g?75?H`)Wk=QS6;%rtE'
        'r9tUI3GHA?t2dOG`-hf7X;Bkri<<t18DA5Q>%YM8C5D+8W?`5OVZ$5^MseS2bw=^$Yt$K5-dji=Q%kAi0~LE=L{&85cr+|lkZO>|T#%?vWj~#zJz0_m)T4Zg'
        '$vH^=D4j~eHM1;|vld2$NndBu#1waes=BXF65daFOwyp=R@kC4qRDtZYwQ9oAS|Q|WNcI<Fs*tkuA@Q=iUpJS2Phwr9wX#TMgS>&<T1E}p$P3R<ypA&k`CUH'
        ')vl(#)d2-#-MfPeyA|%$O?|HHiJ*r`JwZy@&A}70=AxwBj{LUqfvX$Z2L?sniojCG!^V3cm_YD1vlK>jt3Xg<n7J6jlEn_f2pR@62<yWKwHZm4%2--;3P;NA'
        'xNlCezLAB<rAPKB6O_rV?c__<CLS|zj=~nTny9^i+A`1<qRbs-`Xs-Yv-W>lb&v&@I<5&1V=g$d{}V|DCekS;ex%Nm`?`!`)jL%7MN2W@r*Q($IjsaWb1A2s'
        '%Rbt#%P6dQAZ8BRS+^6E?b5MQF5ACfgR#3MCyv(M{nT1`;`(JZvgw$=oYh=^UT~0MEzEOW`UWV^4QMi&c~|wxrow%kvU)u|MR`4Wh#SyC4URjHEDj(GisA}?'
        'bM@;HrHc;pnw7qtzEdsz6eDn3bs?H|Mf3pXyRRWhj4Y-LF9AnH0XmAv6%kM1X|WZ;MhGm+)64}ln>)+}W*BTSxY)qm^TiO1ArgWK=Pb;B_dTWDTG_XRQDnU_'
        'LG>HG<x=1m5oI9K{umN8WPSf9--SF5xhA5rzd{R&Z|IQ`o-RD(IJkMJ+Ju9^E17{q!t-n3n1A_Gbe`ZAFa7~*cp(}%c(_-+p5C|16_1On4)K~xA`}166GtsF'
        'yX)$wrhhCfzs20`*{lGPBWX~1PAHFGH<-M`H8cblu!#?oLvl#0r<Am)Ji)2lhf_Ha=I33BJiF<X4x`wn&Q=(an8|~?zeAtY$xC%39Isjx$g>+Fo8;NM&NP8D'
        'c&sCJj$K{{&Tx?~bh^%Bz~Q`N;7E;cimy2!9wG|RF+{F!kxs<YD)58V=m!;ga2+?x;Sy94g(Ff2bfok>w0qTb+}i}tF$WLmfTM^-gy*n(gGNtPULq*#15f&v'
        '4?5*+iLXv*aLHZ1&%DQzT^|uUEICua?U^3b_FG%_0`0!QrNIKHw2BVSvmEF1Ym*n<5VNeLC)!Hi6g6KL;Wl|4DdXlhG6~9W9XMe^Wi&0|rV3FXF|@K2_$-nz'
        'PJk=+GLTDK4}`rHfZS5pQt2fH(KZxmGYXDx3`YT6_04z`IJ_r-bCttZ3w#1@>N2d1n?I3gKw|b@Qg3z=9<moaZNFoalH=F!Ych%xPU?|5Zn{Uy9DDsz;8F8t'
        'x)P2O*QXZ*j*_c3a5WEcz}@g(-1Ns$v*0T8_;AfRVC7zd_t9?2Kj2YUI>FPwS&!p~54o|6D<U2u>H{<&DJ(eP-W|vZZY+G*H!^sGlhZMv*r#-^?rtt0%uSMs'
        'c?#bRBDQ|BEXb|hEl>2$4$(BR$Ve_#_`-)?>FgkM?ya$YleH8+jKv}aMfzVLTSONGZW8*=*BKOZ@nE`di|-(HhMzkPw@xz8J~GNBsKMM#pmHkZHp{+zPe5{V'
        '@MK&R*`r8Wzp5>C6$<eD>C6TCb#|mqTV^8MZ+kN;`}mc?I6*4sAgR+No0O!BZ;5oBtVWtV9n;=TOfk{;FkwJKK+>U5_<J31Yjg7sgLI$Qsi{X>;U$$v7iivL'
        'x8>4!bw1O?U~>#??I);;ufVufQp>momSE#vr?ePVvmU%7dWs@f6qSSMD2nt@M1klIig=Sno~0m~g(7tjt-&LKaU0x=2GO@DvV2FRjUqf!28v=qbP+`kD3XF`'
        '+dHB-6yY#-p$G@%S;kenej2UrI`{?%NE8I1pz15MnR$PkSRYs}mqs<*>l;KfISn@pjADLub2E5~W|CM8eqpno%|>g18;`cpD=8>&q}e|T3`X~OZ%6Hqe9Rpy'
        'Qoy@Sj+TG?i+>(O8&CwZ*rXqOh-D~(_E9xR4x*^HBFe;2AKDT=wk4I=!aTtirVm?~Kx|<o*uuEIE7JnSO)MTjp71I33{gHJJw)Z7Lf9OEk&A-l(KPpgQgudQ'
        '*Lh3fiF%E2=5V(49P*`O6j;1q8JId_1MylIOA~D=(`JOs++jz)bU8&xx$T=`!Pgh2g0G9eqGD-9Cs$r!4(o0P+h?mwwHYPC*QP;B{=Xtvbm3Z<!c$7nQ`S;b'
        'OyKz`e4z<1%$q_2O}L`FbSepWPa#^4J30-t=St{9Nsa>T3wl;RcO`ll^sJL*38>J5Vm@-ezent5Sw8Ks65il=l|guc*BU%~?Gg>}-j`QgOBRcH@g5dzw!XpL'
        '5O5o>urYY&D`vg315WN>n8kOO!A!gs4)gMFQ4*pnh;S|kOFxA)5rHS&bwkAa6oPias{v1D27cr5`qbz*OHqk_bFB2O$jS>=T5DmYbsiUE6|flF3yZPkxEPCv'
        '#aJmW#@<Tc`NhLRYYGYYP@^@rC+27?g9$C;y?q^OMWYEtWMO`YvfQCvb+I^{KesZ$Qqj61m)jGS)4YdmA)rD+SNWYA2uNNhWQRlt248h73CVgAzI_7ruMQm^'
        '%^EjN3g0tolVtqGSod{yVVps`+JU*#6GG=#B^)0g_+2UTwrC&yx#aGD#L2IyqH{yjL$jzMwb1e5+K!2lC*6%Qr9=1NPMTeDW!8{;rFna@wArD@ynAF^vLTmk'
        '$LaG|?Xl=?NeUXOUD)1Ze5LLCUW?Jr#~l_Sk@B(a4GG_jPk2A;rGGY267R;Tx^3ogqDr4W`r>iN_Rv>FXKNRI_B^omPUzuN?F*|Dq+?MIIir~pi++Xm*kI4Z'
        '==O=()22;Kd_HYYUXjh3htsD07Y;ZY!~'
    ),
}

def _define_solver_code_passenger_clock():
    global clock_data, clock_counts, refine_clock, clock_names, replay_clock, check_submission, solve_clock, math, time, np, sparse
    import math
    import time
    import numpy as np
    from scipy import sparse


    def clock_data(d):
        v=d['nodes'];fleet=d['vehicles'];base=d['base'][0];tick=d['tick_minutes'];H=round(d['horizon_minutes']/tick);turn=round(d['turnaround_minutes']/tick)
        rt={(i,j):round(d['flight_minutes'][f'{i}_{j}']/tick) for i in v for j in v if i!=j}
        assert all(x==base for x in d['base']) and d['pad_capacity'][str(base)]>=len(fleet)
        assert min(d['route_slots'],H//(turn+min(rt.values())))==2 and all(p['op_a']!=p['dp_a'] for p in d['passengers'])
        buckets=[]
        for n in fleet:
            for s in (1,2):
                for i,j in rt:
                    if (s==1 and i!=base) or (s==2 and j!=base):continue
                    low=s*turn+(s-1)*min(rt.values());high=H-rt[i,j]-(turn+min(rt.values()) if j!=base else 0)
                    if low<=high:buckets.append((i,j,s,n,low,high))
        index={(i,j,s,n) for i,j,s,n,_,_ in buckets}
        tickets=[(a,s,n) for a,p in enumerate(d['passengers']) for n in fleet for s in (1,2) if (p['op_a'],p['dp_a'],s,n) in index]
        return base,H,turn,rt,buckets,tickets


    def clock_counts(d):
        base,H,turn,rt,buckets,tickets=clock_data(d);V=len(d['nodes']);N=len(d['vehicles']);corridors={}
        for i,j,s,n,lo,hi in buckets:
            span=(lo+1,hi+rt[i,j]);old=corridors.setdefault((i,j),span)
            assert old==span
        flights=sum(hi-lo+1 for i,j,s,n,lo,hi in buckets)
        rows=N*(23+V)+4*N+len(d['passengers'])+4*len(tickets)+(H+1)*V*(2*N+1)+sum(b-a+1 for a,b in corridors.values())
        return dict(variables=flights+11*N+len(tickets),constraints=rows,flight_departure_choices=flights)


    def refine_clock(raw,reference,seed,factor=None):
        d=raw['completed_model_data'];old=d['tick_minutes'];n=1
        if factor is None:
            def count(k):
                d['tick_minutes']=old/k
                return clock_counts(d)['variables']
            while count(n)<1_000_000:n*=2
            low=max(1,n//2);high=n
            while low<high:
                mid=(low+high)//2
                if count(mid)<1_000_000:low=mid+1
                else:high=mid
            factor=low
        d['tick_minutes']=old/factor
        # A newly clocked request retains its OD, party size and fare. Its original
        # rejection leaves the archived service plan feasible on the finer grid.
        skipped=reference['unserved_passengers']
        for a in skipped:
            p=d['passengers'][a];step=d['tick_minutes'];delta=((seed+a)%max(1,factor//2)+1)*step
            if p['dt_a']+delta<p['latest_dep']:p['dt_a']=round(p['dt_a']+delta,10)
            if isinstance(raw.get('A'),list) and a<len(raw['A']) and isinstance(raw['A'][a],dict) and 'dt_a' in raw['A'][a]:raw['A'][a]['dt_a']=p['dt_a']
        raw['passenger_clock']={'encoding':'event_intervals_v1','prior_tick_minutes':old,'subdivisions':factor}
        return factor


    def clock_names(d):
        base,H,turn,rt,buckets,tickets=clock_data(d)
        for i,j,s,n,lo,hi in buckets:
            prefix=f'flight_{i}_{j}_{s}_{n}_'
            for t in range(lo,hi+1):yield prefix+str(t)
        for family in ('arrival','departure','battery','charge'):
            for s in (range(1,3) if family=='charge' else range(3)):
                for n in d['vehicles']:yield f'{family}[{s},{n}]'
        for a,s,n in tickets:yield f'direct_{a}_{s}_{n}'


    def replay_clock(d,values):
        base,H,turn,rt,buckets,tickets=clock_data(d);keys=set();selected={};N=d['vehicles'];V=d['nodes'];pax=d['passengers'];tick=d['tick_minutes'];peak=0.;fail=[]
        def residual(x,label):
            nonlocal peak
            peak=max(peak,float(x))
            if x>1.e-5 and len(fail)<12:fail.append(label)
        def finite(it):
            if type(it) not in (int,float) or not math.isfinite(it):raise ValueError('Non-finite or nonnumeric decision')
            return it
        def read(name):
            keys.add(name);return finite(values[name])
        for i,j,s,n,lo,hi in buckets:
            prefix=f'flight_{i}_{j}_{s}_{n}_'
            for t in range(lo,hi+1):
                x=finite(values[prefix+str(t)])
                if x==0:continue
                residual(max(-x,x-1,abs(x-round(x))),'departure binary')
                if x>.5:
                    if (s,n) in selected:raise ValueError('Multiple departures in the same slot')
                    selected[s,n]=(i,j,t,t+rt[i,j])
        if len(selected)!=2*len(N):raise ValueError('Each active vehicle must depart once and return once')
        family={f:{(s,n):read(f'{f}[{s},{n}]') for s in (range(1,3) if f=='charge' else range(3)) for n in N} for f in ('arrival','departure','battery','charge')}
        ar,dep,b,ch=(family[f] for f in ('arrival','departure','battery','charge'));cap=d['battery_capacity'];minimum=d['minimum_battery'];intervals={};legs=[]
        def interval(k,left,right,limit):
            ev=intervals.setdefault(k,({},limit))[0];ev[left]=ev.get(left,0)+1;ev[right]=ev.get(right,0)-1
        for n in N:
            residual(max(abs(ar[0,n]),abs(dep[0,n]),abs(b[0,n]-cap)),'initial state')
            for s in (1,2):
                i,j,t,u=selected[s,n];e=d['energy'][f'{i}_{j}'];q=ch[s,n]
                if s==2 and selected[1,n][1]!=i:raise ValueError('Route continuity')
                residual(max(abs(ar[s,n]-u),abs(dep[s,n]-t),ar[s-1,n]+turn-t,u-H),'departure, arrival or turnaround')
                residual(max(abs(b[s,n]-(b[s-1,n]+q-e)),b[s-1,n]+q-cap,minimum-b[s,n],b[s,n]-cap,-q,q-cap),'battery or charging capacity')
                residual(q if s==1 or i not in d['vertiports'] else q-d['charge_per_minute']*tick*(t-ar[s-1,n]),'charging site or rate')
                interval(('corridor',i,j),t,u,d['corridor_capacity'])
                if s==2:interval(('pad',i),selected[1,n][3],t,d['pad_capacity'][str(i)])
                legs.append(dict(vehicle=n,sequence=s,origin=i,destination=j,departure=t*tick,arrival=u*tick,energy=e,battery_before_charge=b[s-1,n],charge=q,battery_after_flight=b[s,n]))
        for k,(events,limit) in intervals.items():
            num=0
            for t in sorted(events):
                num+=events[t];residual(max(num-limit,-num),'resource '+str(k))
        assigned={};counts={};seats={};it=[]
        for a,s,n in tickets:
            val=read(f'direct_{a}_{s}_{n}');residual(max(-val,val-1,abs(val-round(val))),'passenger binary')
            if val<=.5:continue
            if a in assigned:raise ValueError('Passenger assigned twice')
            p=pax[a];i,j,t,u=selected[s,n]
            if (i,j)!=(p['op_a'],p['dp_a']):raise ValueError('Passenger origin/destination')
            residual(max(ar[s-1,n]-p['dt_a']/tick,p['dt_a']/tick-t,t-min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick),'passenger time')
            key=(s,n);counts[key]=counts.get(key,0)+1;seats[key]=seats.get(key,0)+p['q_a'];assigned[a]=key
            residual(max(counts[key]-2,seats[key]-d['seat_capacity']),'number of parties or seats')
            it.append(dict(passenger=a,vehicle=n,first_sequence=s,intermediate=None,segments=1))
        if len(values)!=clock_counts(d)['variables']:raise ValueError('Unexpected number of original variables')
        obj=sum((p['fs'] if p['so_a'] else p['fd']) if a in assigned else -p['p_a'] for a,p in enumerate(pax))-sum(d['cost'][f'{i}_{j}'] for i,j,t,u in selected.values())
        return {'passed':not fail,'max_residual':peak,'violations':fail,'objective_recomputed':obj},legs,it


    def check_submission(raw,sub,ctx=None):
        try:
            d=raw['completed_model_data'];key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values');values=sub[key]
            if ctx and (not isinstance(values,dict) or ctx.get('name_map',{}).get('variables') or next(clock_names(d)) not in values):
                from field_alignment import align_variable_values
                names=list(clock_names(d));values=align_variable_values(ctx,names,values,key)
                if not isinstance(values,dict):values=dict(zip(names,values,strict=True))
            check,_,_=replay_clock(d,values)
            if 'objective_value' in sub:
                obj=sub['objective_value']
                if not math.isfinite(obj) or abs(check['objective_recomputed']-obj)>1e-5:raise ValueError('Fare and trip cost objective disagrees')
            if ctx and ctx.get('export_values'):ctx['exported_values']=values
            return check
        except (KeyError,ValueError,TypeError,OverflowError,IndexError) as ex:return {'passed':False,'violation':str(ex)}

    def solve_clock(raw,reference=None,budget=3600):
        import gurobipy as gp
        from gurobipy import GRB
        d=raw['completed_model_data'];base,H,turn,rt,buckets,tickets=clock_data(d);v=d['nodes'];N=d['vehicles'];pax=d['passengers'];tick=d['tick_minutes'];J=[j for j in v if j!=base];deadline=time.monotonic()+budget
        m=gp.Model('commercial passenger scheduling with shared pads and corridors')
        m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.IntFeasTol=1e-9;m.Params.FeasibilityTol=1e-8;m.Params.MIPGap=1e-9
        x=m.addVars(J,N,vtype=GRB.BINARY,name='via');dep=m.addVars([1,2],N,vtype=GRB.INTEGER,lb=0,ub=H,name='dep');arr=m.addVars([1,2],N,lb=0,ub=H,name='arr')
        take=m.addVars(tickets,vtype=GRB.BINARY,name='rider');charge=m.addVars(N,lb=0,ub=d['battery_capacity'],name='charge')
        for n in N:
            m.addConstr(x.sum('*',n)==1)
            m.addConstr(dep[1,n]>=turn);m.addConstr(dep[2,n]>=arr[1,n]+turn)
            m.addConstr(arr[1,n]==dep[1,n]+gp.quicksum(rt[base,j]*x[j,n] for j in J))
            m.addConstr(arr[2,n]==dep[2,n]+gp.quicksum(rt[j,base]*x[j,n] for j in J))
            energy1=gp.quicksum(d['energy'][f'{base}_{j}']*x[j,n] for j in J)
            energy2=gp.quicksum(d['energy'][f'{j}_{base}']*x[j,n] for j in J)
            usable=d['battery_capacity']-d['minimum_battery']
            m.addConstr(energy1<=usable);m.addConstr(charge[n]<=energy1)
            m.addConstr(energy1+energy2-charge[n]<=usable)
            m.addConstr(charge[n]<=d['battery_capacity']*gp.quicksum(x[j,n] for j in J if j in d['vertiports']))
            m.addConstr(charge[n]<=d['charge_per_minute']*tick*(dep[2,n]-arr[1,n]))
        for j in J:
            for label,cap,starts,ends in [('out',d['corridor_capacity'],dep.select(1,'*'),arr.select(1,'*')),
                                           ('in',d['corridor_capacity'],dep.select(2,'*'),arr.select(2,'*')),
                                           ('pad',d['pad_capacity'][str(j)],arr.select(1,'*'),dep.select(2,'*'))]:
                if cap>=len(N):continue
                chosen=m.addVars(N,range(cap),vtype=GRB.BINARY,name=f'{label}_{j}_lane')
                for h,n in enumerate(N):
                    m.addConstr(chosen.sum(n,'*')==x[j,n])
                    for q,other in enumerate(N[:h]):
                        first=m.addVar(vtype=GRB.BINARY)
                        for lane in range(cap):
                            unused=2-chosen[n,lane]-chosen[other,lane]
                            m.addConstr(ends[h]<=starts[q]+H*(1-first+unused))
                            m.addConstr(ends[q]<=starts[h]+H*(first+unused))
        for a,s,n in tickets:
            p=pax[a];j=p['dp_a'] if s==1 else p['op_a'];pick=take[a,s,n];requested=p['dt_a']/tick
            m.addConstr(pick<=x[j,n]);m.addConstr(dep[s,n]>=math.ceil(requested-1e-7)-H*(1-pick))
            m.addConstr(dep[s,n]<=math.floor(min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick+1e-7)+H*(1-pick))
            if s==2:m.addConstr(arr[1,n]<=math.floor(requested+1e-7)+H*(1-pick))
        for a,p in enumerate(pax):m.addConstr(take.sum(a,'*','*')<=1)
        for n in N:
            for s in (1,2):
                m.addConstr(take.sum('*',s,n)<=2)
                m.addConstr(gp.quicksum(pax[a]['q_a']*take[a,l,k] for a,l,k in tickets if (l,k)==(s,n))<=d['seat_capacity'])
        revenue=gp.quicksum(((pax[a]['fs'] if pax[a]['so_a'] else pax[a]['fd'])+pax[a]['p_a'])*take[a,s,n] for a,s,n in tickets)-sum(p['p_a'] for p in pax)
        m.setObjective(revenue-gp.quicksum((d['cost'][f'{base}_{j}']+d['cost'][f'{j}_{base}'])*x[j,n] for j in J for n in N),GRB.MAXIMIZE)
        if reference:
            for f in reference['flight_schedule']:
                s,n=f['sequence'],f['vehicle'];dep[s,n].Start=round(f['departure']/tick)
                if s==1:
                    for j in J:x[j,n].Start=int(j==f['destination'])
                else:charge[n].Start=f['charge']
            picked={(p['passenger'],p['first_sequence'],p['vehicle']) for p in reference['passenger_assignments']}
            for key,var in take.items():var.Start=int(key in picked)
        m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2)
        m.optimize()
        if not m.SolCount:raise ValueError('The shared-resource scheduling solve has no incumbent')
        compact={'variables':m.NumVars,'constraints':m.NumConstrs,'upper_bound':m.ObjBound,'objective':m.ObjVal,'status':m.Status,'seconds':m.Runtime}
        dests={n:max(J,key=lambda j:x[j,n].X) for n in N};departures={key:round(var.X) for key,var in dep.items()};before=m.getVars()
        for var in before:var.Start=var.X
        counts=clock_counts(d);total=counts['flight_departure_choices'];locations=np.arange(total,dtype=np.int32);row_group=np.empty(total,dtype=np.int32);row_time=np.empty(total,dtype=np.int32);clock=np.empty(total,dtype=float);start=np.zeros(total)
        cursor=0;rhs=[];departure_keys=list(dep.keys());ids={key:i for i,key in enumerate(departure_keys)};g=len(buckets)
        for group,(i,j,s,n,lo,hi) in enumerate(buckets):
            size=hi-lo+1;ix=slice(cursor,cursor+size);row_group[ix]=group;row_time[ix]=g+ids[s,n];clock[ix]=np.arange(lo,hi+1)/H
            via=j if s==1 else i;rhs.append(x[via,n])
            if via==dests[n]:start[cursor+departures[s,n]-lo]=1
            cursor+=size
        flights=m.addMVar(total,vtype=GRB.BINARY,name='launch');flights.Start=start
        matrix=sparse.coo_matrix((np.concatenate((np.ones(total),clock)),(np.concatenate((row_group,row_time)),np.concatenate((locations,locations)))),shape=(g+len(dep),total)).tocsr()
        scaled_dep=m.addVars(departure_keys,lb=0,ub=1,name='departure_fraction')
        for key,z in scaled_dep.items():m.addConstr(H*z==dep[key]);z.Start=departures[key]/H
        m.addConstr(matrix@flights==gp.MVar.fromlist(rhs+[scaled_dep[k] for k in departure_keys]))
        del matrix,clock,start,locations,row_time,row_group
        m.update();m.Params.BestObjStop=compact['objective']-1e-7;m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2)
        m.optimize()
        if not m.SolCount:raise ValueError('No feasible full dispatch with all departure variables')
        active=np.rint(flights.X).astype('int8');cost=m.ObjVal;point={};cursor=0
        for i,j,s,n,lo,hi in buckets:
            name=f'flight_{i}_{j}_{s}_{n}_';size=hi-lo+1;point.update((name+str(t),int(z)) for t,z in zip(range(lo,hi+1),active[cursor:cursor+size]));cursor+=size
        for n in N:
            j=max(J,key=lambda q:x[q,n].X);a=round(dep[1,n].X);b=round(dep[2,n].X);cap=d['battery_capacity'];e=d['energy'][f'{base}_{j}'];e2=d['energy'][f'{j}_{base}'];q=charge[n].X
            for tag,seq in [('arrival',(0,a+rt[base,j],b+rt[j,base])),('departure',(0,a,b)),('battery',(cap,cap-e,cap-e+q-e2))]:
                for s,value in enumerate(seq):point[f'{tag}[{s},{n}]']=value
            point[f'charge[1,{n}]']=0;point[f'charge[2,{n}]']=q
        for (a,s,n),var in take.items():point[f'direct_{a}_{s}_{n}']=round(var.X)
        test,legs,it=replay_clock(d,point)
        if not test['passed'] or abs(test['objective_recomputed']-cost)>1e-5:raise ValueError(test)
        bound=min(m.ObjBound,compact['upper_bound']);optimal=abs(bound-cost)<=1e-7+1e-9*abs(cost)
        solution=dict(status='optimal' if optimal else 'feasible_not_proven_optimal',objective_value=cost,best_bound=bound,native_status=int(m.Status),native_seconds=float(m.Runtime),
                      decision_values=point,flight_schedule=legs,passenger_assignments=it,validation=test,solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':counts,'compact_model':compact})
        m.dispose();return solution


_COMPONENTS = {
    'solver_code/passenger_clock.py': _define_solver_code_passenger_clock,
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
