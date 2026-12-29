#!/usr/bin/env python3
"""P0110: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0110'
_SOURCE_MANIFEST = {'id': 'P0110', 'solver': 'solver_code/solver_repaired.py'}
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

    def build(base,n,r,trips=None):
        d=_template_json(_template_files('instances/I001')[0])
        d["case_study"]={"description":"Synthetic riders on the reference bus corridor"}
        objectives = d["optimization_model_parameters"]
        objectives["objectives"] = ["fobj1: Minimize total passenger waiting time (min)", "fobj2: Minimize total absolute deviation from the nominal headway (min)", "fobj3: Number of selected vehicle connections (maximize)"]
        objectives["combined_objective_formula"] = "minimize w1*fobj1/N1 + w2*fobj2/N2 - w3*fobj3/N3, where [N1, N2, N3] = completed_operating_data.objective_normalization"
        a=d["completed_operating_data"]
        if trips is not None:
            if trips<2:raise ValueError('At least two trips are required')
            d['operational_parameters']['total_number_of_trips_n']=trips
            a['demand_window_min']=max(100,7*(trips-3))
            a['operation_duration_min']=max(a['operation_duration_min'],12*trips+100)
            a['objective_normalization']=[max(1,3*n),6*(trips-1),trips-1]
        passengers=[]
        for k in range(n):
            o,dest=r.sample(range(d["route_parameters"]["number_of_stops"]),2)
            arrival=r.randrange(0,100 if trips is None else a['demand_window_min']);booked=r.random()<.26
            passengers.append(dict(id=k,origin=o,destination=dest,arrival_min=arrival,booked=booked,
                                   booking_submission_min=max(0,arrival-r.randrange(1,10)) if booked else None))
        a["passengers"]=passengers
        a["objective_normalization"][0]=max(1,3*n)
        d["operational_parameters"]["vehicle_load_capacity_threshold_pax"]=max(30,n//4)
        return d

    def calibrate(d,result,v):
        cap=result["validation"]["max_load"]
        d["operational_parameters"]["vehicle_load_capacity_threshold_pax"]=cap
        return {"criterion":"Passenger capacity equals maximum onboard count over every reference trip and stop","seats":cap}

    if __name__=="__main__":run("P0110",{"small":80,"medium":210,"large":470},build,calibrate)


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
        ap.add_argument("--trips",type=int,help="Round trips on the same corridor and fleet")
        ap.add_argument("--weekend-depot",action="store_true",help="Allow the same route fleet to return to service after up to 72 hours at its shared depot")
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
        deadline=0.0
        def solve(data,start=None):
            evidence={}
            if physical:
                result=core.solve(data,time_limit=max(.01,deadline-__import__("time").monotonic()))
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
            deadline=__import__("time").monotonic()+min(args.time_limit,3600)
            pilot=build(base,n,random.Random(seed),args.trips if args.trips is not None else (1415 if level=="large" else None))
            if args.weekend_depot:
                pilot['reserve_depot']='shared_weekend_fleet'
                pilot['operational_parameters']['maximum_layover_time_min']=72*60
                pilot['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']=16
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
# solver_code/solver_repaired.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_repaired():
    global improve_chains, __doc__, _active_deadline, _check_deadline, _solve_core, math, random, simulate, solve, time, validate
    __doc__ = """Full-size timetable/vehicle-chain search with passenger-level queue conservation.
    Source ambiguities and separate repair are documented in the accompanying report.
    """
    import math, random, time
    _active_deadline=float('inf')
    def _check_deadline():
        if time.monotonic()>=_active_deadline:raise TimeoutError('3600 second instance limit')

    def simulate(d, headways, first=2):
        z=d['completed_operating_data']; pax=z['passengers']; stops=d['route_parameters']['stops']
        q=len(stops); n=d['operational_parameters']['total_number_of_trips_n']; fleet=d['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']
        cap=d['operational_parameters']['vehicle_load_capacity_threshold_pax']; h=d['optimization_model_parameters']['initial_timetable']['planned_headway_peak_min']
        op=d['operational_parameters']; b=op['boarding_time_per_passenger_s']/60; a=op['alighting_time_per_passenger_s']/60
        visits=list(range(q))+list(range(q-1,-1,-1)); travel=[stops[j]['running_time_to_next_min'] for j in range(q-1)]+[z['terminal_turnaround_min']]+[stops[j]['running_time_to_next_min'] for j in range(q-2,-1,-1)]
        groups={j:[] for j in range(2*q)}
        for p in pax:
            j=p['origin'] if p['destination']>p['origin'] else 2*q-1-p['origin']
            groups[j].append(p)
        served=set(); trips=[]
        for i in range(n):
            _check_deadline()
            prev=trips[i-fleet] if i>=fleet else None
            low=first if not trips else trips[-1]['departure']+headways[i-1]
            if prev: low=max(low,prev['stops'][-1]['arrival']+op['minimum_layover_time_min'])
            dep=math.ceil(low-1e-8)
            for attempt in range(30):
                _check_deadline()
                rows=[]; onboard=[]; assigned=[]
                for j,physical in enumerate(visits):
                    alight=[p for p in onboard if p['destination']==physical]; onboard=[p for p in onboard if p['destination']!=physical]
                    base=stops[physical]['dwell_time_min']; arrival=dep-base if j==0 else rows[-1]['departure']+travel[j-1]
                    close=dep if j==0 else arrival+base+len(alight)*a
                    for it in range(12):
                        available=sorted((p for p in groups[j] if p['id'] not in served and p['arrival_min']<=close+1e-9),key=lambda p:(not p['booked'],p['arrival_min'],p['id']))
                        board=available[:max(0,cap-len(onboard))]
                        dw=base+max(len(board)*b,len(alight)*a)
                        newclose=dep if j==0 else arrival+dw
                        if abs(newclose-close)<1e-9: break
                        close=newclose
                    if j==0:arrival=dep-dw
                    onboard+=board; assigned+=board
                    rows.append(dict(visit=j,physical_stop=physical,arrival=arrival,departure=close,dwell=dw,boarded=[p['id'] for p in board],alighted=[p['id'] for p in alight],load=len(onboard)))
                violation=max([0]+[trips[-1]['stops'][j]['departure']+h-rows[j]['arrival'] for j in range(2*q)]) if trips else 0
                if violation<=1e-7:break
                dep+=math.ceil(violation-1e-8)
            else:return None
            if prev and not op['minimum_layover_time_min']-1e-6<=dep-prev['stops'][-1]['arrival']<=op['maximum_layover_time_min']+1e-6:return None
            if rows[-1]['departure']>z['operation_duration_min']:return None
            trips.append(dict(trip=i+1,vehicle=i%fleet+1,departure=dep,stops=rows,predecessor=i-fleet+1 if prev else None))
            served.update(p['id'] for p in assigned)
        if len(served)!=len(pax):return None
        wait=sum(row['departure']-pax[k]['arrival_min'] for t in trips for row in t['stops'] for k in row['boarded'])
        dev=sum(abs(trips[i]['departure']-trips[i-1]['departure']-h) for i in range(1,n)); links=n-min(n,fleet)
        norms=z['objective_normalization']; w=d['optimization_model_parameters']['objective_weights']
        obj=w['w1']*wait/norms[0]+w['w2']*dev/norms[1]-w['w3']*links/norms[2]
        return dict(trips=trips,waiting_minutes=wait,headway_deviation_minutes=dev,connections=links,objective_value=obj)

    def validate(d,s):
        z=d['completed_operating_data']; pax=z['passengers']; q=d['route_parameters']['number_of_stops']; stops=d['route_parameters']['stops']; op=d['operational_parameters']; n=op['total_number_of_trips_n']; h=d['optimization_model_parameters']['initial_timetable']['planned_headway_peak_min']
        fleet=d['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']; cap=op['vehicle_load_capacity_threshold_pax']; seen=set(); delivered=set(); errors=[]; worst=0; waiting=0; maxload=0
        def check(ok,why):
            if not ok:errors.append(why)
        def eq(x,y,label):
            nonlocal worst
            worst=max(worst,abs(x-y));check(abs(x-y)<=1e-6,label)
        def finite_tree(x):
            if isinstance(x,dict):return all(finite_tree(v) for v in x.values())
            if isinstance(x,(list,tuple)):return all(finite_tree(v) for v in x)
            return not isinstance(x,(float,int)) or math.isfinite(x)
        check(finite_tree(s),'all candidate numbers finite')
        if errors:return dict(passed=False,errors=errors)
        check(len(s['trips'])==n,'trip count')
        check([t['trip'] for t in s['trips']]==list(range(1,n+1)),'unique increasing trip IDs')
        check(len({t['vehicle'] for t in s['trips']})<=fleet,'number of physical vehicle paths')
        for i,t in enumerate(s['trips']):
            on=set();check(len(t['stops'])==2*q,'all outbound/return visits')
            eq(t['departure'],round(t['departure']),'origin minute grid')
            eq(t['departure'],t['stops'][0]['departure'],'origin departure identity')
            prior=[a for a in s['trips'][:i] if a['vehicle']==t['vehicle']]
            check(t['predecessor']==(prior[-1]['trip'] if prior else None),'predecessor is unique immediate previous trip on vehicle')
            check(isinstance(t['vehicle'],int) and not isinstance(t['vehicle'],bool),'integer physical vehicle identity')
            for j,r in enumerate(t['stops']):
                physical=j if j<q else 2*q-1-j;eq(r['physical_stop'],physical,'physical visit')
                expectedal={k for k in on if pax[k]['destination']==physical};check(set(r['alighted'])==expectedal,'actual alight');on-=expectedal;delivered|=expectedal
                eligible=[p for p in pax if p['id'] not in seen and p['origin']==physical and (p['destination']>physical)==(j<q) and p['arrival_min']<=r['departure']+1e-9]
                expected=sorted(eligible,key=lambda p:(not p['booked'],p['arrival_min'],p['id']))[:cap-len(on)]
                check(r['boarded']==[p['id'] for p in expected],'booking priority/FIFO/capacity queue')
                for k in r['boarded']:
                    check(k not in seen,'duplicate passenger');seen.add(k);on.add(k);waiting+=r['departure']-pax[k]['arrival_min']
                maxload=max(maxload,len(on));check(len(on)<=cap,'capacity');eq(r['load'],len(on),'load conservation')
                dwell=stops[physical]['dwell_time_min']+max(len(r['boarded'])*op['boarding_time_per_passenger_s'],len(r['alighted'])*op['alighting_time_per_passenger_s'])/60
                eq(r['dwell'],dwell,'dwell');eq(r['departure']-r['arrival'],dwell,'A/D/dwell')
                check(r['arrival']+z['planning_start_absolute_min']>=0,'nonnegative absolute time')
                if j:
                    tr=stops[j-1]['running_time_to_next_min'] if j<q else z['terminal_turnaround_min'] if j==q else stops[2*q-1-j]['running_time_to_next_min']
                    eq(r['arrival']-t['stops'][j-1]['departure'],tr,'travel/turnaround')
                if i:check(r['arrival']-s['trips'][i-1]['stops'][j]['departure']>=h-1e-6,'minimum physical separation')
            check(not on,'empty after round trip');check(t['stops'][-1]['departure']<=z['operation_duration_min'],'operation horizon')
            check(1<=t['vehicle']<=fleet,'original fleet bound')
            if t['predecessor']:
                prev=s['trips'][t['predecessor']-1];check(prev['vehicle']==t['vehicle'],'vehicle chain');gap=t['departure']-prev['stops'][-1]['arrival'];check(op['minimum_layover_time_min']-1e-6<=gap<=op['maximum_layover_time_min']+1e-6,'layover interval')
        for v in range(1,fleet+1):
            chain=[t for t in s['trips'] if t['vehicle']==v]
            for p,t in zip(chain,chain[1:]):check(t['departure']>=p['stops'][-1]['departure']-1e-6,'fleet overlap')
        check(seen==delivered==set(range(len(pax))),'all original/completed passenger requests delivered once')
        norms=z['objective_normalization'];w=d['optimization_model_parameters']['objective_weights'];dev=sum(abs(t['departure']-p['departure']-h) for p,t in zip(s['trips'],s['trips'][1:]));links=sum(t['predecessor'] is not None for t in s['trips']);obj=w['w1']*waiting/norms[0]+w['w2']*dev/norms[1]-w['w3']*links/norms[2]
        eq(s['objective_value'],obj,'objective recomputation')
        return dict(passed=not errors,tolerance=1e-6,max_equality_residual=worst,errors=errors[:30],passengers=len(pax),served=len(seen),delivered=len(delivered),max_load=maxload,capacity=cap,trip_count=n,physical_stops=q,fleet_size=fleet,objective_recomputed=obj,scope='all passenger queues, booking priority, actual OD alighting, load, travel/dwell, separation, integer origin departure, unique vehicle chains, layover, fleet conflicts, objective')

    def solve(d,time_limit=3600):
        start=time.monotonic();n=d['operational_parameters']['total_number_of_trips_n'];rng=random.Random(11019);best=None;tested=0
        for head in [6,7,8,9,10]:
            for first in range(0,7):
                _check_deadline()
                s=simulate(d,[head]*(n-1),first);tested+=1
                if s and (best is None or s['objective_value']<best['objective_value']):best=s
        if best is None:return dict(status='no_feasible_schedule_found',objective_value=None,tested_candidates=tested)
        besthead=[best['trips'][i]['departure']-best['trips'][i-1]['departure'] for i in range(1,n)]
        for k in range(450):
            if time.monotonic()-start>time_limit:break
            hs=besthead[:];i=rng.randrange(n-1);hs[i]=max(6,min(10,hs[i]+rng.choice([-1,1])));first=max(0,min(6,best['trips'][0]['departure']+rng.choice([-1,0,0,1])))
            s=simulate(d,hs,first);tested+=1
            if s and s['objective_value']<best['objective_value']-1e-9:
                best=s;besthead=[best['trips'][i]['departure']-best['trips'][i-1]['departure'] for i in range(1,n)]
        validation=validate(d,best)
        return dict(status='feasible_not_proven_optimal' if validation['passed'] else 'validation_failed',objective_value=best['objective_value'],objective_bound=None,gap=None,proven_optimal=False,validation=validation,solution=best,tested_candidates=tested,elapsed_seconds=time.monotonic()-start,model_basis='Explicit separate repaired formulation; original contradictory 02 not claimed feasible.')

    def improve_chains(d, schedule, deadline):
        """Optimize immediate vehicle successors across all trip pairs for the candidate timetable."""
        if d.get('reserve_depot')=='shared_weekend_fleet':
            import depot_connections
            return depot_connections.improve(d,schedule,deadline)
        import numpy as np
        import scipy.sparse as sp
        import gurobipy as gp
        from gurobipy import GRB
        op=d['operational_parameters'];trips=schedule['trips'];n=len(trips)
        fleet=d['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']
        start=np.array([trip['departure'] for trip in trips]);end=np.array([trip['stops'][-1]['departure'] for trip in trips]);arrival=np.array([trip['stops'][-1]['arrival'] for trip in trips])
        first,last=np.triu_indices(n,1); positions=np.arange(len(first),dtype=np.int32)
        layover=start[last]-arrival[first]
        legal=((layover>=op['minimum_layover_time_min']-1.e-6)&(layover<=op['maximum_layover_time_min']+1.e-6)&(start[last]>=end[first]-1.e-6))
        incidence=sp.csc_matrix((np.ones(2*len(first)),(np.concatenate((first,last+n)),np.tile(positions,2))),shape=(2*n,len(first)))
        with gp.Model('complete_vehicle_successor_graph_for_fixed_departures') as model:
            model.Params.OutputFlag=0;model.Params.Threads=2;model.Params.MIPGap=0
            links=model.addMVar(len(first),vtype=GRB.BINARY,ub=legal.astype(float),name='y')
            model.addMConstr(incidence,links,'<',np.ones(2*n));model.addConstr(links.sum()>=n-fleet)
            model.setObjective(links.sum(),GRB.MAXIMIZE)
            warm=np.zeros(len(first))
            for j,trip in enumerate(trips):
                if trip['predecessor'] is not None:
                    i=trip['predecessor']-1
                    warm[i*(2*n-i-1)//2+(j-i-1)]=1.
            links.Start=warm;del warm
            model.update();remaining=deadline-time.monotonic()
            if remaining<=0:raise TimeoutError('No remaining fleet-link search time')
            model.Params.TimeLimit=remaining;model.optimize()
            if not model.SolCount:raise ValueError('No feasible fleet links at the proposed departures')
            selected=np.flatnonzero(links.X>.5);incoming={int(last[pos]):int(first[pos]) for pos in selected}
            next_vehicle=0
            for j,trip in enumerate(trips):
                i=incoming.get(j)
                if i is None:next_vehicle+=1;trip.update(predecessor=None,vehicle=next_vehicle)
                else:trip.update(predecessor=i+1,vehicle=trips[i]['vehicle'])
            old=schedule['connections'];schedule['connections']=len(selected)
            w=d['optimization_model_parameters']['objective_weights']['w3'];norm=d['completed_operating_data']['objective_normalization'][2]
            schedule['objective_value']-=w*(len(selected)-old)/norm
            return dict(variables=model.NumVars,constraints=model.NumConstrs,native_status=model.Status,
                        objective=float(model.ObjVal),best_bound=float(model.ObjBound),native_seconds=float(model.Runtime),
                        admissible_links=int(np.sum(legal)),model_scope='Vehicle successor optimization conditional on the independently searched timetable. Each original trip pair has its own binary variable. Incompatible layovers and overlaps give upper bound zero.')


    _solve_core=solve
    def solve(d,time_limit=3600):
        global _active_deadline
        _active_deadline=time.monotonic()+min(3600,time_limit)
        try:
            result=_solve_core(d,time_limit=max(0,min(3600,time_limit)-10))
            if result.get('objective_value') is not None and (len(result['solution']['trips'])>=1400 or d.get('reserve_depot')=='shared_weekend_fleet'):
                plan=result['solution'];stats=improve_chains(d,plan,_active_deadline)
                result.update(objective_value=plan['objective_value'],validation=validate(d,plan),native_link_master=stats)
            return result
        except TimeoutError:return {'status':'time_limit_without_completed_certificate','objective_value':None,'validation':{'passed':False,'reason':'No complete certificate returned'}}
        finally:_active_deadline=float('inf')




# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/001_04_sample_instance.json': (
        'c-qxn+j8Vaa(#D%{{cZiSh9zsx)(|je$cKW>=&(fSF#=94Mhjo#0*>0Y|wof&S*pb?n2*)?rF3Nz~N!@i69!6gG5%I%&e@$-~aI+vg~SHEXvVhxw`#)^=<a|'
        'dRN>zt;WT2QqAJ7tM69h57T0H`zHHS`I!B0S=9erz1bdlvs#R%lUZ3G`A=S0yZ`03SQev2wVIF1=4G;YM!Coyip8Rwy)Wn4xR~E&^}*R!caz1knoq{XG`p$d'
        '?#b-^H^p@F{%#q!vUxeK=C_ONak9M2{`32+zSwedUoMu#{lntx{f(=Ka=u1iOh<R|{)_td?pq<U;yzneSzd2G++Wp)|F%BqYF@3D<>;Z97x(3|T%WNM#pb7J'
        '#Jap2eYlUmNV~h!Y;}KA&PUa|D8TBWK1+(-Z@WEz+x(yHF1Y@2GP^B5)rY@n?3~4$*HC}_d|%DtbN;w|d)55?_OYB!NA(kr?kDxDk#9xw_eDA0y)${O4o;n~'
        'X0s^5&B@DZG%G(Xw-?cG#qPl0-kig#PGSA`dGT&p&9XntC%5m*^Kivm+X7cz>r}WZ6|O!h+Htj<6xpArZ~H>k*9H#NoPzq7Rawr4=zzJlaHRGW(jSWXeZ1%I'
        'V{MnJy>@VYb*HfYR6WkJ|0t%@zDV7*ha>f;kbYM!%Od;n|5nAk?5hI)I)|%3ehTa#Cm$!{?5Df3Sk8M}f&4na(S~->{;`}b`-?VQO958|DNc{C&(%Cq;`j64'
        'A7A_XY&L#wa9ooXPcq%ITE?HAIBhwfJS;|QaX+!zxSSR9Ni~YE`u4H-+&I7aYcYB#iw_O<&1!^izC7?I{lMzoyQ71pSRcJPcqiGbxNCC1x*tuW*gnQ5X$VN~'
        'k10O29h2`po2>`3`7sJ_wD(y?ivvZz+WRQ&$L_4r)yMK~GM+|{qAG4j<Km$hPnMrY%e#5GxT~hO@x(QIiR0s+4vh}aXkNr?Z;#!381iXkIdMt>BD%@1YaJNf'
        'SGQ%09#l8K)O!B0JaAvG-o^d$+w6y0ypvzcY^^R0Kkl)ZtlhL)1ld<nm|r*EV|}t}oV*y{mA9*DncbEjCu>B}``f70)2^>iUPd=A^KM#}%WP3^ezj5Dta_Ji'
        'MHXGctq^vy99Q=@(O114?H_UUuA1MkrbVqz^~JM)%O2&wtRFS|*X&WPH&wl<*PHsu%iLe$v8><z;YfItN2c!TQLXpr#vZ-iqmK0Vwj56u^(*=q6~DNdmWNmV'
        'G@6W-HQYZ;;>h^?CW<S*#pP;V){kC~*=&*(%gt+8He~lXo;Vpj%qJVGvO9fT&1M_3mfe)g$J*)GT_pO~lYeepp_o406^A!3R-Y!*N!-kKXtOBM&CMU9S*so!'
        '=YJpX|I3@~yUm}!ZvK4#KlR`Gnt!Th*R%3{Q46*4Sl<-$`Q&3U{bp-nzggS8jpyIE_<xNStMTTNe|g&c^QfBL>^9?w-fhMa8#h0EdD|y_emAWi*D@Gat66-#'
        'N3ZEa`FRv&w^+`L$!vKzRK73o>l34!v5lj$uXe*X-XWT^dE9F1^-u9(mTT$lM!}o-7K)GM_Bo?Co*ue+;(u>ceK(%!@%Po%sBK=tG!B&I$y0WS8bAHDnyxQ#'
        '7XkhnQLi3iTvi^BqK%C^VL58$oh-)lxO-y=qhQK;e08JR^h8-Tg%l6gB3m3Vnmn}ragS<P_$LT!DxOBIjYIkHMqAo`I&Qvsq|x?~8VoYp=;!Vf(SFY6fvfFn'
        'ma1{+;oY|b=;_!Ph{emt0P^bSl=snqN3&DwL2ZJfYE~cWTSgXmh=M9diz7@AF?OCcLB*(dzIQO(xg*Qj?d~C!5Jzf!GkHJyq3vz{AlE2F<LW=CFL&wfuA@sw'
        'BOQaSjfb*U?t^RBMrI^O`(eJ3^1FF;zYeD3Pi@Z@U;1{CY~JSPIM;sE-gDT!>LZ{}Tz$J9xQ80O-Zff&ekhOB_pz9MxIWU?hk1EjzsvIWl+x~%Z+oLi<I9b^'
        'uzuuvqyF{qKDy}?s;2X-n!lLlKeBn4wn-N_I7f;T@b_};fd25R>fjb_NSYyr%#+S<9%WBSJ}TILjMXN2L%pXDm`1&6x`d6#Igsl~8O5;{gP_T$Crfj9g~n!<'
        'H6P*d;@Lq0<M08qgIr8@5I<%I*@WY(9G)ki{`vV$5<+q2PVVs9$xo)voHrEVIr+-IQhP>(;tUEY&b;)q0)9q_=M>_s*l0pL_n%8wffqt3F7Pe))`ts3cr@TH'
        '9-(L;Jj*^iu1+Q&m24bkUsKuoBz<J9&Y%!|F+mZYLve`+#l;i2=qW?-LNZJzcXfg6C|(&t@r<tS^ZzGbC-)qM(z|SROG4p`WcDV5-H2WHS%Y<IcT}f#4<?<S'
        'E>SI(&6v}E5!IKoV!FP?NhsTN^)6$-JvLr1#(dih{->iEpsQU%VV|KsK5;WO^`?<Lm`%#t(S9nSdHDAFVmCSTTO(CJuI?YEWu4yI&f3It>k^4ZmVQx|b)rH_'
        'p@ec$$gqF#T>@y6A}Vec)wHf*IL@a$%?OQdSKE#49LWBK?9v~Hxw5DEpeWY3uTJu;=Cfj6t@gPl{Y7@Ay&9r^kb|kOYCd_tnbJC#@G2Kk61&2bgK5NVj(B_T'
        'a4@5~&BuJ3y(^}R^7xmvpjJ2clf~jm0JGI}`a4s0x5wohDVXzi%(>-YR$VdscFbCy#JrrZ(jY6909bbgY}x@k#}TptDzhOev+au6y}UBJu9$T@W=oQ@2kM5('
        'Ihb>#J_iow0Muv2A`}5+6r+Y&XX#Q9OW+Wc!VQBQL<;226sXQY)+E)?KtXFo0&Rex9m#M=3k2=$FpYLe8ja*ZCrM)NOoZ}`$1etoS*9RH(x74u!2opl{V*wC'
        '%M^!SAwxl929jV%K`fEMs~`n}NE&20qDmvfR}ytABnwJuNT{I!A<2PO4ye@mKyTD1*$xkM`5jB6b0Bw{fi9A?DTo6wjYLvrEr3#%B)3i@xzG-DICP5ltQ8Qk'
        '6ePb+YoMiLF`+g<jn<@Ou7<{gB=*)0nwMc&JP)+eilx-Zu#h$q0}wPTWncs$*@#Ciku)w?vQ|L%pOm>X8tImjEVY4hBFRu2XmH3<X$MRmuvFRuO&(39k>Q~q'
        '7z6l}7{COeH%&_5+0JYj&KM3BXbBvHtgNF&rb=0JZx$IK+AwSoT9bm<AYBfUcW04INK<GBG|-M!pyYw3gXMGB9GKo^l_=Q&jk8Ezhda%OvY)F&619_EL93Ua'
        'Q+BE=XmLi;q>P8tT|u9lq-B9NK%Hh4Wm=%1HOqLouAnc#FLfShJPgZt<VfSe(&>OS9;`}Z0hF{NIZR$6L6daaBMDIstYy2-QxIz)v3Qnl7@(LP$#i&&G}0ty'
        '@eZlb1Cs|Sb?Dv$0k=%TB?C@LcK94Q07+hw4?rpVf$I~DPFcCqnFG(IXNFcPB_T!<AS(-&E1;2+B>yOfav*CdmH~RAis5SHoe40!eD*v?5+EzI%Aq7ka_aIN'
        'sL(V?BZ-h?If8%&DI`gU&UARDButZh{(y`JZ9dRXO7WiqGCS%A`p+(fRsu3L%Bm#|7HOeLeo}BiA9`pxhfP_j7m!5AT96fxiBZ!0L_qSOl&m$8LcGH4*HP)`'
        'Pz9mM`Zb1zN6Y#LqGnBE9Zj_l)eyl#ZGrs4O6wk#j}P>iq;xFU9_i@OP$Ppx&1xhe!X@Qud{R4?)6A%PF(a)HTT2%j)l1N<(lFW5h(`5m&A_sIEsbdUX^5j~'
        'i0O*@95d!D)E0=^vdmsfJDPr|Sq#(Cjz%F{Z#@I*yen#X0le7Klct}!X3c#{)tMUIIfswMGD-qrD>JkMP!ePX)M^@?D~%kBEDNFxkj_1e&XonqIt)xnx+Kq9'
        'Ip8>C)d5N6f$AY?sPk8;)BzX|&{~#iWW;D_-83Z-wPhJ=t$>ab%}Lc7iJIYnXals>tiW7bWMDo}&Q>QuhDM5tFtaGN2SUzSv5W3Zh~^RuM?gkgtR_a%AQ_R@'
        's#yYEYL?A23aHnthEdXJpbcS_CrD$E88X^nM6#kBx|BgCm4Hj*fF2WT<(4!aISa#z6-^F|x(0s{C#l`L>CB7a8T;#`^z@c3&1!VNWqq_S0m!bX&qXe*sf?C('
        'HTp%m^J<#}S$Bn;pY!xswxgwEO+Wp}S)N`?%NpIw;#rzjyRN9i%YO(=wluBjC+je<t~yUM)j807c-l}5K-7UnFirqb(|UtS*O?dH1^A~<A=#W|tzBnoRF{wh'
        'ah<8rT*7#SQX^x5vvdw<LiEraY7$}()Mz`<KQ(C|*vf&XgVi2Lx&SpDtVEL+Kw;BrP(73rSq9G|IgzFy8YpVo=k5%UTAXKCJ#Sy5ayX#Tb1W~<dtd^@(PW(i'
        '2O@1U)Cb^5q!rEP$P6lNxlxYHpt6?l%Ul6vZ3bp-bkcX2bB$DLmf6dZ2~@}Ot8<HV^=POaFd~<<p@<9?X>;Xy4xP_n#V~mQst7H|9t1KR5CanmAtYgzK(*$q'
        '$_PkO<Slp(NMfXwtptP2k+DD{c~MH1u?`NXA)XZv1Z2cW>-7-w=eK*$fI1-ERFZ}$f#k(tS*VfB$f~JOLLp^6u;ZK0lORKhQL+SWfPyx(p=g1VbgV>~5)K*X'
        'Iu>e=EHz|-&Vis={V9|{@?t);O?*n*btRD%H>^dLN+L<o=Y)!1B^3}djb0?O5Y=fGYGkzN1q(HDdQq|#mn(^6MJ=BH+ZalEq?xA489KR0LmiNrUsjhGrJ%9m'
        'z!|TkPc|zBEx2JhdJ0)^!$XZMLUjW(?A9hhMh1$kY_(FzK#`S;R0=w^$XdRm6mo9Svz$GJoLlq*7c9D@SU^EZk@Z1g)zaF=^sAp8x^y^+6kGb*n0~$bSt{Mq'
        '*T(dV1Xw|NOJAFQsP(`(T;-D>o34=a&NU$Eg-uC_El|iqOR-dv=h4#Drl(%ewAmvq2Wz&drLj#vS<@2hEsbq@5(}#qOBsO_HcPRM1ll~-ryP{&Oo{&G`}8YA'
        'pu}fD-I*2j%NK+zgJj0Q$|RW1<oNP!rj$W)BW)p_GDvbXG+_sz<zv-^E8CeH&$Xu*7?qol1X&{0gJt$Ck{DSv%F1e>*)uEyVhzylu^O=}izG%hFm0ofsuC=c'
        '6<Mt*ltt2_VR?Hte~sa}4M5ba&+e#}{x-H>`y-YI($e0>_6*NiS=5&PHnyLa%Hs2u{x<zk4^HqU<s@5r+t_{?1(uvGP|mc_yrsKMzoBRb=GbLYU3E))8{6*_'
        'dIKW?pHv{!(%z;YWLg%rrM*p0-CzZZULeOI4Yfpaix@Z%Ly}YNk$lKnA*Fn0J`Cq1&7v0%<-|Z}qpZ9II;V;zXonOu4Ydc3MaN<o-<cQ9%YP+E`GB;0k}%1i'
        'Bf~_`l5>vbL>86j3aHdHvzKe2*<-cWQ@H^uHq8aek)h(zXRe<UwgU>Awn{tqz$hkX&1d8}P(@gIy&Or5wA%Y1fcBae<_2UAmGxOj6$mNR^tL=n)rLU>)uXK~'
        'PkLmYlp+fTIS>P(`;iKrIZ<@~j?^<Kw0n(N-{675rcH+iWENFXmJ5V{6f}ujv=B(tfrT0wE?U7t4P`{uT&NaER?KON-I*6JVD+CC78shdCi%5M=22N+8PLKb'
        'g8>%k9GWPj$r?Jp7zmXKS_+_2vnqbIl&{fPO9k{oSQS}XYNV4YS*W3TRGO@j6O1(PTDn)5Y1h&NQTu`Q3DzV*&Vi6wy{5Db$XRoidMM-!BdZ&kR>+W%=2<J~'
        '1S2cZRmh0Z4{hruk|0CVs4N4bkl~_~tRO}qY0(YT51l7L_Q>jc#}YI&T4c2a)G8n&a~8w2w77A-w3;RAmL@l@mtM<!==70F!mPSt))%mZShw`JaXqV1S*T4{'
        ')V4D*Vpk35mOeNAAWNZGl6JtMIFuFB!mgG^H~l2-XoAjxhME=%v^2WuNiR8}t*ADg8PU9aeYG}7N@SHbX`_Is4a-3_8mJ)yKjeEIk`No@Fl0qs#sX2ZTJ>w='
        'fZ8D?4YmgkMH;^tBrE1LvloD})&p5lC$XYMvLee+TZ#0kS#|8%Dqzf|hc??zLadPixnNlji=;(Xvs`UE)1th9te$m1S+hRFsjUYNMbAp=+0LveE+81N$XIdc'
        'vPG4Y)N=x8_gL#gwL`{=tQAMvb!J6%39`mABMY?wCaV=qLoCv7qG<>;gUWJ3oCg|f)@m5-a$po=X|hI!i!?XY3#jE|nLaOpMkEZZBXdbpM_vK7npSV)HPA`r'
        '1?L_~jkM_jZ;`Xlv{gJFnM<Xm_q+$9rmZaT&<RFIF?>j3q-8={n%#J0CL}%kn-u4^bh`09zwgFU>6T76JtfV`-n4YO>4!SdP@Ar(!;61)UAHv4@x5q~mfmaW'
        'bL0DcE1rhh0~Lf8d$shr>4%z@D{E<V<9ikxvQ#8MnQ>q-nQ}>xJ2RuZgqg2^WJbpd8G{BIKAOK5kjzL+l?4k#Z3a$4%cLr&;DAca`aGQu9%(@&p%;=4IWQa;'
        'S^$^S>sN;WgiLZzjX?4tErn`?1j1I9g<2sEo?)TZNOF-h*akQpX&PdIdd-Tvj6kxYWc1oI!oSL)*qIgOMOf>A^qN@0mI4`<57cUJk{}~#QM2T%fSCj}(AV=x'
        'h>?uQT2o@A0fx3TpGkIRM0EjkxJDu=QPEVyBj*KZ1|$cfW~JDTM3N$_mAq+ba+CKOjx-0grO8d+@5{+Umk{eD$f_&k3;6W9Y3Xp2_gu?Q(`o~R%}VQ;mM%B_'
        'P_w%InwBOvdB0^|G+BG31sVG7b&&))2SN@sL5HrW&$X~-IZj#tWvy}+Y6%>QwC?~Kt&qZ|p+-_;&d8BzBrCRsULC$RkQAG1Bq_3to_0u6J+PTjp5&iu540Vg'
        'HVC1dNMo0PM9pFsgXBb3WwkNLP*Jlq#2_h=6$uz5BU+ZNHb_=v)y^7&q(xft*C2V3MluE&E2@ER)3r;2jO0a6v(-pmWOZ*cEq!i6uX&h!;Cz=$QjeA{H~k>9'
        'KCNw9n%wk5Ed>p>?h5+?diI-^MmM2nl`<>y+tTSK^eft9xz;V6ZbHB2vn(gIrPEEg@N`p4tDAnBZD^<i5;ZF%aGkl)zx)aw<0R7dvHTFHfT-<2H`OF1oty^R'
        'J<Ez>oI!F7D`IpOs2=%1^>9h$Z>}>f%9n4uZJdAparg|VbD*WxhR{mQI3y)P<-FPWd3)kjb@NL(UQRxiqgge-FQ$`UcYyx3J4G5P-ae6Kv#fr%lIiFAPrUSR'
        '{|{M-afA'
    ),
    'solutions/I001/001_001_04_sample_instance.json': (
        'c-rk<O^+kpRo)}zKeT$?soZ<+ci6%j_L-<vwyS5H^t3y+d){{vWdUr6_z)6Xgn%sAAP{Q={F!|H463@Pd+OT9b#B$E54*w$iM)2T?Rw5R_uhJ*^YOFq{K3`L'
        '^=_Z<pLW;Zzq-CF^4)rIU)(-y_P3AQ&8OnwcJsJjf6VW%Z=SE+EPhlh_v=r^?Wg?ysVM(QX2QB)oY0`bJL~k}m5a^O!>YXU;pzVV<-Pa$WAxt#U-kW~yZnAv'
        'yu4R_&w7>b*PDm(^`BKQRezB0c187>`|Z=qb>)lu&3&=WAC}L*s`#$3uWx+Jzr8Jf@>G7%{`2j&*sWJj&)*_54N`ccoirdo2wi+v>es(2w%g6Ng5?K4ys3Zf'
        '!~5d-W$nc4>$_t6>G|i>URxFS<;`yoU#@=3{U)zo1@rpiGJnjM<&P_0RBu=Ax9i8-Wr^Lsy7ukm#}A)(>t%j_yW4LbtKT8t-nzRliv8_w{nH8o|N81zLu`xX'
        '=Huhj{`of@*$v+AX1RH+KH)mQzrT9B<*T1O6;H+P=4!Fo{CNHF{_1hN-fYVseRGvB_a&fLfAU9HCB*MP?8|p=uBw~7DeaSgD(=6x`lcvteYGnd^X;=OZ?4u4'
        '`=a{T@-yDAAFfu_Tl=SNadY+bur9yr>QnJyy}U23mLKx<L;1b;`RCG0wl`PLw|TYPJlx%{m;3Uaw>!M9?%?MyezV)$KOJ~Yh3K<EU;g{*^^LbTD_Cx7uYLIm'
        'hcCbV*76Nef8*68Klu7u^d&DJy56n#2Y-2NS?q#*yIp^J_T2B5))QXU{~ca@>PNo3S=r;o35btbZ1U~u*<pSVzjJk^L;T7QkACm7H@y7u(VJg_K-ORW`ArIN'
        'k^)Yi22N$72`H7BQ&5THw`$mob?-pkJDk3EgWO#0-fbqNt^IQiNJJMNU)kU^^2o)i*K`X{YVC%v%WZqK6@|7sjkZ64(>7rrGNEPT#a{y!OdGfz9K-Dl@|x-)'
        'm`!_#H3hLg4Y8CYY&DF_t4$in1B7}9WDJFjX+TDk_gY8BWWv?2ZdwG}>=0n}k*9(8j9^EX58TJoRt4SOFqSfmZ7_@{p{^SyWKuTo@?X~lExWGCO39n!*97v~'
        'G5E@2uQ`^9HMTr;aHKCLw(U*qC=<KWCI(3wt!Co#YO51>U8Oo7)r38^l0U{-OT-fbXLm+@%c?ZX`SzCcl;wPb<rHO$y5V$YLyF<b&}_3~Yb40DcF1eTtDaT{'
        'c?}rm!&Y!~X|TvIM4Ya4u)$0pDAR`q(>uzVb<_I{T<THTcRflZt-eSMm+^Wty;FTLqv-H>Cm42Ak~B^IaZhGm)}Mcy4nDg1INub~HXI{pCGr|#IfDd|G1DB@'
        'rDUwGN|RvMO=B_-iOVa4!T`|&k{u2h5*Q~8<tS|GK>AGiCcieF(Nn=As}HiONI<SbVnSdi5@dz*wh!h>bugP^oc*;xEm5<TmYJ?|D@{&sJ5w-9BO3{F=vD^V'
        '=aFYEWe_*O&J7y-JQnqnxUiN^nYLZY4#y6u84v1OQx>ngNBNu%iN_At=FAC5AcI978N_jLD?mI#VvlRcb#QDyKo$@PlH(=F7OF_f@lB-Z;1PyFYH3dyx$Y4@'
        'vnI_WY%AghIpTx1$ZH6}V-VvT%L;SsTx4$2_M^0Y23-_W7eH)bOAM70VUf68xem^08Kkxml)u%S)5y$47n{@DnQX&phvOAqBCC}|pp^zO0b(kNJVZ$^kn50@'
        'QzF+Pt^@-6Th7xudeFjlVuyq+7ChKGu2WaeF6S%9(YF-oZ*}j~nNmGG!yj2%Bi<<y?*xR&Mh?4Da`<u$B57v_B&M)U0F6B?Rzerwe)XI#tbu2!!p2g*P<I@g'
        'g*p|h8}{7pIw`WvxMQ=q<CO~m-XCv)?%1>ru`IGtdStN_$A21*w`YI+`|a^vT8_J;XB7NAlD36l+Xc3~V?mDwxF7J?85kKQCQx2oPZf|Eh?Ed0uQPq|pC_1r'
        'q{mV0p#nP|php4UeLF`Ne&jy>KiXUI$Y1}Xe*N|1wpbO*Vz=9DzoZwwzWFtPkd!aLQ@-F-%9o!c<*VFv(i6UX1924ZNw(F&8wso)m^c_W2dqjPp%O)6O1a@^'
        '*qwW}x(DdgxG7{(k<iqE)Q8;sh#5C(+;lH#$$PCM<FGugeu5NPcmX&ptJQ<0(y+3>0*YarK4Y{FU;p_A|ASWa81nqg)7b-Z?y!U5&dDtUAW^Mr<th{2CT87r'
        'mslYnhdGPUZO9&m<U=Y}#6YS%?#InO14|mCZaSAqWd}%cQOMJh(uM;#V1!n8m!QqxT|{T)mIcxzbpwVh-bQ>+d7T=01Sn&dlk}GumRb(BCUP>zlq8X^OY)F8'
        'kr-FHjaf93siP77LkZU6hN&mWH+OQ9?x#0S`j;}4Me63W8Kg4DsyFtdH``8?nH4D1>JW#_X(PV=GlM*W=~iT8pCwG3L@Es=ICY6wr9z237Ee&&#LA4)rWG`0'
        'Ae$!7lD$Q5H=b*RoFtDzPzNbAfi!^6h>=rp3{Vi1SNO&isMX<DAV(dGF>46Lj3hHCfn4YOL}`tj%ok%&m}BWpf$8`V-|~693##1@pS-LLkHS(1E@W}-h#e%I'
        'R<<hq=`%5zlQ&=`2~Mnid7CExwtA+LlJfwZx~k9?>V5!cN$^%tu-0v$Gv#F33B0>E2k60>^~gG|brdvp9DSyxOyCEI2ho;GYuY9z<?$0wfa&Ezh0BHNlw24s'
        '?c?c%QfHw#14{N*WsX%1VcEme2wp6$Fc4Z{IBbS6NY?}`lTiR`zZmQ&!_gN(l5p1fO~^#VhMJ!A9SKO<gXZv?oebFB1{@_5G>K~61|}0xnw##ebp=w$0f4>6'
        '353$rgH@4p)J<?CuCY{O(yTCm(r(AqAC(~QH7@a#vL;prH%KWQAUUw$kTbbQ$_$VsF@*{un0Up}DJ7OJ35m;+l;et*N@vI1;6cf#Y&yZV(UX-y4ygvqt~adg'
        '?3>Q3UaG^n;iPECt6`PRBALsMaumDkl`JbIhNstq?IbL1GGIW~8D5b!mFBdRAUTzK$*ZHmin`2MN{f~L(oC@H4Ez`p;)(U^ro9a(k`T4Skg7vjt{GwQ7Iqr*'
        'KI11!gykrSMo@Sil=G!Fyy^Rh2_x%>RVi6IFl7Lzdfhny!_f<krS7#3jLVcv^q4k}=gMLW8LLdLQ%Eyxz!5C1pkS?2ydv}Rf}E2hAXXYeIxsp@sm&C6%L7oU'
        'c>r=`3DH^#jXHE?T<gTHgxwR_0jr;Lb|Ma$B`^jGuR6FP^DePwqLsd=IQ%8H<aRR<!@)WFqLUP?H5)j{R2by!h&-XYiRyq@GNUsXLUjmjrlDb7=<TUSDx^@d'
        '1Ii;PhZ<K7^(o~rqRYoq4nZB18a7kULzOWhT`MlH))0KNeptRASH1W_%43i=krK%mK`NaQI@0#B2fJ~FMI}g_W6?mkdK#%3q${sPcwMQHDsqe`ZdG}EY}LeF'
        'T8yhbDpdjBXd0a*cf@AMISA<p0_z!pSj%JW^|7`oSg(OT+VFR23&qhYmCe!{UY8fgn}QxBwgBl51`2CuglH>TagNGZ?m()h7Dm=m18Iy{D1hXA3n%LT+VuAV'
        'tUDFb4g(PG8UiNPV4ue+fkF-^i90N|V5GaM8m@~aN14@%^ov;UP^q1LL#wJ%&W?yRdBJ4Y)Qur=6G-)8+FuzvHb=+RZHS}tV($|<w^nLBlC7_ho-_(c!_oqK'
        '4Qpb|*%YweQrJlk?E|2amNb<*2&s#Ua0F=WDXYijMnNa84z@QA0qZ%79Sjn8Ce$DOaOr*=ecAv8cwNy^nNAJh-V(;KNbWCcC(^QwrI3t;Gy%g5hOt=cHiDxS'
        '$ZKk%0tt@hZ3Tv9T;L<X4_+&!dug3zMi$1cBEhLcsY>7UiN#Vq7TXS&+|ClutvP_B5j$I+fqWX#(Q0Uea;#jq#PtHgnTqFug0(JUlxu~rT?{?d7bw7vbga(L'
        '*cdkDhO+@jr+12iwQhrQ4GBI?5A9E<2X&r0y)zUVu?A=5F!BswoC>%L6z82sL8`-8HC?JVJR79|y%WF_iR)fc2-SO&%FL$1c@F(ZI5N4{)V<b$F`3nk;o95s'
        'CeNUb*5GQmIi-e2Yu$KixRP0;)tU}wtyu5lV&~%|24qP%ddVE~76`$NG_Xd7Jz(w6v4aM}cJ!fRjV#tHOH7Bi2O_c_Myx-!7Qzxsaf~`LoFV9m1Vxrw?@6HJ'
        'W?>@A`|L<c9TT*yHhGW|P1rbVk$UzVxiDBu3g<eH3z?Mlov&$Qi|MOYHu8wDj+Mb7(IPFYa2N?cL<7{Rx{VoEv)7umPpsKlU4LS;!-)0@Q$n$k9+-;C;WdIB'
        'PFm#%^xBcY$K&9j&dxRV%4##z2rzm987-tF_8O=75}BgrleR}}VZf4@(_L=3Rhc8c8%f$cZe<5``U`YVg`Y}egFz8#%yKr>kaDywR{}(5Pu*12xcYfjJVqEK'
        'E;aKekqm2<JK-_GlCz*DJ(r*b1ZkT$zWQJtqoIQjPE)CEEM?tT6ZC!neLw?N5zI=6!!`wMY4BpOrt2Jqyegsd$+C^iv`XEAdz+1gJk5J7{RI<hx|n++(cJ17'
        'TtyW4h15ok?Yf;I$vhevGN+B4h!1D!<BozYZXg(3+90@ADWDoy^MZ{UuE`}wJ$HhFt1df~D~XqBl_A~J5R^9)C2??+bf+k6>Oks5AO~n%phuRsoofS38S1GX'
        'b`HRBG-ofUdyOS39cmYcQPNgmxY-yi&DkpojXHEXCV-lfr(%lSwUVEar+bVPLQXe;%q0O<gD83p?Oyc8(zd;&j8V6o%Y;d>T<d0<Nc9>k2??`)Y1QFuz|zJ8'
        '1#8^~A+vQhe3XX=jSfCe4JL$oOYI;CBdhTND0FM42r9FXVhW;pP0N$3><}v>i1ij1>+LDAK1!Y+QLGPbO4qd<BsU6~kEQkHm9A^utcI8Go91C0t-Adp)3cGh'
        'QqSq~)WtB<%-Piz#WrqrCx#!ZDJ4?Os<8bWsbx|~iiu_oqIH99@hn|DP^PHUwjvWDC0U_$yKHRh2uKyFV08>mZ5$uQm9q^{u*M>o6{#u3om>5Y#zbn#0^bi;'
        ';m1*_jiCUIhd4=_h<>YWSFo@}_8;%l7C%hc>SX-x`UXou4wOOSeu6Spc4}1;!D>$i0;z`;!_A82D83db1nY2DqhkF4Pvt7GlAi*W1v(sm#ZgtQjv;IoG)(4{'
        'PZKoSsjA2@T;Px(=+R6gVGxFU8fU4ho<cfqiU`IhYI*$;vR!O8ku>UnLMZNU=u+W4hw+{qJ<}QLUgL@>mozY)SNhvaC%ds{>pD+i6W2^Z>g4%zDDvTmkzP{w'
        'T4#96IIXvqgF!q@_0lJI?Aly!C~V?tDVMC#b$*Cb$iWhNnHoO20O~2cVjV)sL}j?Y{TAt*rc(O}!^om&kQ737EdeqGDZbh=O-AxkH0^*5?m4n$&=g#CY<1>U'
        '4_f{4Sz56=#0^+`&ygd8rQoV#TQz$3X%C;>*I1<alIKu4N(@Kpv-C$P1chgPw5TYT80XVcDf(-tt&zH>4h9-QlXSQy=}u~rVG>PJyDVs#-2QBkezr&kHj+ON'
        '$DAeN4H`)zKK74kT10d7&PqZcR0Gpj0~n;6mg8g~p_Us=EaNDfMq?<}VK(vj*<ogQNkDR56ld3Qi8)|?Tye5$9jB7}%=uW!bUm@35-ZR%teK3*i;xu^EZRK?'
        'IBI3pgU+^?;AHGX6P(<*I%3r?&bAofBtl{aL@VwDuolvYoaa~%U!sRyw7Zo!dZBd`@NtERlr}Nnq16mHj$Vi@|Fk{3R|Ps=(FlQH+_BE;0fItHPIK)O>;FxA'
        'qjo3HI1-`*3e~t_o%M;EXuHw6$RSU&q5!GOOkDhEf0#y9tXkeBx7Bqn1Cbak{jr>#%s7#%=mmvPoirAiONH~&RYk9;dyQ*i(tsJD08Nan5_;PPm=*ze4#2Qf'
        '!q6g=f=C4BOgx68`UTYnm@@7L8W@CRn*&lXudrqmQeL1U7%YZmO#g!kBR4+nhVN7=V4x6+2>mjuU1C%-CMOzf>`-6{g>E=Og(DP70TiMU{t!=fH@#Ij^0-^q'
        '!Cn)|hf-(?!w7K`k1FpA@xYqig#`$h;aV&6G(%587y%yQaZIDM6Aof}G0@{;pg$!BMm@sD69bLOLi2!2<NB%yQpo7m<E~tOq8>GjMW~|BDaL%nCy9}311)5R'
        '7`h_P`|de<mNkU!?Lj-)VcO0*<Y58n2rCUX8jv-)cQB5cC1`mH^;i-xsimu&0kBAd1J=(RISl}7lq7B7?lqDeb<If%_qaqr_#U{?<I^spym-NCFNoQ6Fbi;$'
        'GiNAJ<5~nMho}@*NPkpikjfz&CTimEcx4I%Y;}x%W^H2Y_*N|fC8tjTx=d+gnZjeKgCV=;rf_66FDUfmo?I?99Qy04iBte5Zv9w9(QeWGP{mQrDuE(7W~wR;'
        'E%_32%V&11B{$Yr_Dt*Zyr)pBL+s<4wP6|*XhfCQMod&V#8Kmdr0|N1F<fer8)v*HO!Q#QQSXALu&D!S;<`6?-cOw@^{$da(t#;s-6uYSGTKaG2{ev3+|vw}'
        'e#4Rot5OI8(SyPX7e=2to7(kGjV$xMQ1+=k(Vi)LF*bP0x$_kGq;M1*5qLgR@U?(d4AWpvVyVuP4dZ4Bcv4V+)!{9#_9_M5K7CW#0lSH_v^WVA91(abQzj9-'
        'R$3f~E5kN1nL3_h?EazUBN7E+1bDf0xN*9M9<K)>Os~lWT$7WhG`Z+`WIRpIsw|{e9Sk$a&S2x|kX}AW*7`)tK1aXvgofkei3WO*$p=#OG5NrZEB-k_K@(4q'
        '5RDyL8TE6>*fc3Q74xYxJM6f6V>PS3xf83?ab>O^NO8pGfg|*!M}|-aUh&3FKh~e7*3MbVJhA2y@kqVR3<6B0Li(M6?t?ZOyZ@&P6l`&sK<O)K7`Lk1lN{~?'
        '*;>1WQg<nZqbzzwfg0B%NS)Z)zLf=#(iX+)_$&oBof8eE!4@CKtA-$uuA9YXHhExK8!B1^WE31nphPz#4TG70B{F&n)wu7KgT#4ewpHyOQtk_!$N-mg98gG?'
        '&=X;LgZRx^s+E<11F06Rs!L1{yG_f1Kv<1m7Z;dFtqhhztq!rxTq?wuUiTLQb*~2nA8E+Upz!axx}pU%Wn9*qTlF?bL?NxIHPYN&`7n_{%h4e#d4|9(Lb;6N'
        'kl1aMp+q80@ylN}4ZFe=8UqE`LA8Y!De(5Hm8k($T9(jQ=@B9syh@Kq1@9cDPqJi0X{eixps|^P#IS8usK#pgU#^%)n8TTt21-w17$NR64-+}#=(-^Y>SpWE'
        'fXtK{dyy-5>@(E>K~r!<;FWQ2dWhtfTo$4xrH+B<APCANH86T0smXzGN)B{t5;@RGszlGJ-cs?8>+uk_U0+^_Ud6goM0;~n)IP@7A#vc4&=5#BPDEJ|9Ddo@'
        'vuwxdJY|P?sDnsVM;J2)kxB<CvDc7MT!2va;3q0$;pmQDQdq}BC6WpKR;CEpWMCGdultP1PS)-&&~Ri(T62j78f#PY+`11aL@HE3u?DQ3W!<B96q<4A1;|9`'
        'dn+@-&TGP@t%9A5*!?k>BT@!QVH=le03?=aaHuQfnbt~H@m?aQZ^o4(gQoC|hibTC%Ca@qbQ0NSlt*Y>$s3r5oENZfwsNpcB#w|-$t;#=*X2cG@_DPqqsk&`'
        '7NQp-L!dRV_7f~RdvliVX5^@sl_*4*>2L^0>QTV<Hv}Zyqy+A;o-vX3S=GxZn{FVTd6zipj!~<L)a+{m7g(!VRn!oG9aPkKKlr>nt>gt(Yd+V*_;ik2W?BqC'
        'F)v7DeU=l6fh?_6DhjX&UY+Us0W0*^uLD68d1_Xy5i+IS24kprnyhpbum@E)L93x>mI3m}2CU}>l{y{Xk1gwhpb$Nfi*)M1a@{I}nv=wi?w<->scsNk5B5aI'
        'Q<XtcSVxvA7pQt2up6T{q;dmhE3gD&uoN5-c&-E`(XD$E^2!zErhObt)fyH;3{msJuDsebUp<`SKDubEfV$Z_G)iTuS%W>+kOFqd7)&#UG|gDznz1^i8Ar?a'
        'h?;T8LUIEd-$=~J&Lw$BHy<SJ5$pMLtU|kq&g+cz$LnUvxqLr5@C`Fq5Mif0rz}$Y!B{MgZtN`uW<2Jjxek?4#M{f{1vj#`8>pJnAjYUE1*9-YB04KbtmPf6'
        'fXJjQOkSO(lpCN$MQM4lal_PL15!}}+FW4$XfP;9agB*=TtZqE<0AcY6jEuZ0C_+Jo(6>+=#eNyBd(LVr)hK>0&1><+8F6f$0nY~Csm9hLry;mD}6&s<QyVA'
        'Il&?zZW4|P`0DF1&rBRwA;wjit12Mr3^|6SvEHXuWu@R)1!0BI#R1%aZqxm^>{&XDM$K^03(hshXge91)hG&EpA#dT_K|6ZRaWAbbL2o52xgSQTgV!!RX9_T'
        'RsxDkqy$vuNNVUdLfZ6^o-M~#VWpwKIVea<gK~gERyn$=>RUk*GF9)L?T7I)X(rP8Sqf@ZJJbwLL<vJy9&FMSRN1O8iDjMK^l*ebOBk(+iy&E_F0YQdMXEs@'
        'wOo`Z%B0|FoIVCeQ`&{niBR^Zq@@mt9=%7dk`x?~x&evc4X~HM*dn9St)S6aJ)LKyQcF4D=tGvEs4N9X1fGkVvyNH9JNi^eEvTEVL!+xC(lOM2diC$F7^*bI'
        '5OBp%pHd8im_#x3J`02d&=WTX7|nG2(y<1J3|v9TsUCKFJFZX|RI^Z6zHhpA7C#!-r&w*)&QklU*m_Bj^#Xcm(|(+m&f(s{o@ImC;3=@`$c9X~#1aqFDt7>D'
        'Cx_?_0+~#P6l+R{O(@V4)!}N^^bAQseo(Gq`~a>GEZ3)@XP|3X{gyO^*8v|bA@PXUN(jf~BY{jDbDZTIQ4=jv_=)HWGF3y6a$KFSVz3E|9FW;EBradAY7Pvm'
        '^LWxhhp`$0V$#y(&azCjsuCe=bWl^`WDi3{T4s-615AgT(!!G2q@oZyC?aX@F4IbILn`rrbs)u7$+PScTa|%0MYa5bQD#>HQmfO=HdBdhATg*8sy-SE#xK3^'
        'YgIhqEXA)oJLd+k;7ACFkU9qlSbCNcR3IqX0Ku7f0ZVjJnuI`~|60Hjixe3M>H-3RCHZJF5cCBE0!!M_iiAL&e;}{~8f~aR(DwWTfhWWS$_tE`G7yra6`dxn'
        'C|p`GC#4lXiL?@I7Ltbr2R}$(DWogcRD;zy0WM^-RPxMs4nL~TPSmQOqmon;4$?>URYYjyZhoM0sXn|=kE@VWQw#`fA|zd0McG>)4jB+?53spmtkNhc2Ggl{'
        'LP(%+J)nAxPHZ;Q_YP=B7BM7H_j)k*K)A$y>fQV7DP-gcV9hN&l2<P{V*-wY#GdEOyeg}iu*5-Q8L1LGQT5h|&0r%4vFf!Ut=;|b!BZjv1^7W8woUE(!^p!H'
        'YMP@6OM?JOVRMj%9Zk%$WAvZswvl#Ezhj9DU?_wlJZ&ajYDcR6256kEm=Iz(43%naol2V%cJU&E0_tWD+Qg(mGY9cOnO4wP%E#s;O87Pbr9vV!a}X;uw1Gy$'
        'Wvw+V5kt2MD1Bi8#S=GL1(d$9fMSUrMz(>by!xU7iY0~^)h3{fzN~;^i6q9g@*00G0hJ`4m^AT3<Kl@uC7#HLL>Ny!shH?MO_l8{?HuVifVJE~ru-b2s~|1w'
        '#pM;JJkzWsvnt0a3>+*&l_ji5Nz|WIgsgzUTm4C7I)wyII~oaRS)x*9rHbU)F;#1c#ucJ_!#Zh@uG?6BTfi#S0!x+YWx?s*Z;&P3NQYVEfZR5&hq{%PoZoOI'
        'Su8;Z1ck;y?yK;FuQm#>26e3IIxv{GvSb<16rKlZw-Qo>bD~{UyX631`jZwSl{)xFjjXqTqmVpkh;AV<Vc`rWX7luu5Z`OFM=Ft7lQ_9f^;Z+4uq_YqJ~Nmu'
        'z|vGIHru3QTs}UV#5MOE9-mo?iE`A<9`wPmmjn$<G0~!p*Jzm@nHR5^=vD!xFD#%~ib=(0w}8eaLNf=&#E3S~7;#x^4NEaGtpdtiSU|B96Voc7%!LIMPcaFt'
        'pb3{1P%Op7$~FOI;j#jXrI=XL#%ruSmw-xAOl+EBVsOR8om5O>jb%K=L_&*#6DjpDlgyEJCHewOPAaaFq$-CmIg!F%V9kjPZE8+Hj8b#b%Se*3Yfb>#)SQ6I'
        'gia(OTXoZwtdXwRl5o@BKHXOWmTCcp0`-6gHhLmHa_p{I;Hi5(NTC&p=cfKz^kChy<Z#p@OK?y?0CbRbD=z2R#W8bkTi{a0-{qXnS#p4KSqnPWXBYIW%cAhL'
        'Y=Mi0<W=e734Glqkn}|b5|h67Z9FDqzc=K)X%kB3vO<YP-5cE^l#IEgy_!kf`!>M%?DvMYw{1enUREfvNPF8Rl<Z}N5{t68t_?6Q`~4y8LyJ&y;-W%{Mb|sk'
        '!eg91lTb<`>s=aIZ*j8TpCs!6rXlNrYH0*;=4%@#f-6pqq|wehQdtB!xXe&3OvQQMKa18@g0R1mnK*C%XK~6(QTMOT-Tzt4v9g5!D|hbx&!T!Y<^THZ{ogT@'
        '0tMBx)XbQ=)g~hg-OZdS+CbdD5$7KNJSx^u0btHP0C<$Ep>_b{vRQYMF;ocH^A7<Qg<5f3%>bx#-vfD6skIaUHk)<t7fXeJJO2=1QJ;<q0eAi(z@j)E#RIsr'
        '=K*+BrlW`eclJa8kFxX>59VRQ5J;jXeHu0CaB5PXq$ZV^h?=BYe<(3yYH|kD42zmn)T61g^QI;}W&bd1YEny@nwm2;sWnB-n0Zr^l>h56YiiO^{%_>0sY#T0'
        'I;bd}Gc{?b6S?v8rY0>F09MYMnzYmoV9mU#NlS%*_4B4C9VO2>Id5vR$_=8Dhh|Mp&ViR<QInnu0WarGO?rw4@M_-Fq^F1gZ)Z+TQao4?=T1$AG-}f0)Fhmy'
        'CfzjDq@pA<<z`Gx(pf`d*3_g1ikeZgrY1F|mT5b0YLcX;{H&=-lzBR=z?(5OX(<0UcHYz^<^RUdnwqqN;w9v)smT;#YTnc&6#&-Ho0@dg4&Y$k)TE<Az?qp-'
        'lT=@_CSqz1)FhoSB<D>{dMX6GnK?B{g@E_-rY3`+iK$srlYt@vf|@rq87LksxO1l_rAXr@1I|sVliZ{>({PiT(#*7(GdFqp+zgAGG}N=Hk+bF|>4G*rYi`n5'
        'nwy$6H+lKxY%FflQvPrCthvb<6tnTTNl*EIm^C-)s3W;k^X4WU6#&l8oSUR}059gvO?oN>yqY&R=_!5A+nIBdRK}1G^X4Y!K+LeX$v}lburuc-DIOsBS#y&h'
        '2qFN4oHaKIg5beGn6u|5WfC_TO<JyTllmk#8BNC>k()F?wi}u;H#q}thR01(&!#5Knwz96+F;h)q}4PxHD_*e2K8(#ZqiZy?_k#4<P56WSlpzedhIzkYi`n0'
        '+MJj3<|aKA0AA0VoAlHU;QhS0$v}lbkn`py1EtReJ#TI@I67r$&fMfIh#3wy2|`iCjGi?&3BpnU*qL*ao(h35Z*Ec&JQzrI_T1##l;1Dczg~O&O}^f*AKu@7'
        'Tt7VRi;7rO!ud?Y+sthJx_(@LDDu@e`RChJ@oAm!*PDm>U%f(nz1%!J6wB)EUHt@dy;=OIdihgvTjKguykKKpFivPFzt36sJSh9cq}S!gmN?ul^M}=XmA`z6'
        '_AlOaUEJr7yYk&#QGVNM_vN#U1OXug@5=x8vZ!5u+^mZG+eN-xS65yC@wbon>*acXwW|zRe(cq@{2%KQtgE}t_T$t2^L_o{)n>bXzkbN?ugcHgZ}Zi9x!-I*'
        'UkSK+*zB*C_xbu`^(RI7xr_TEyMFny^5R{2_4;9dyWD(yyf2<X+CDv$U;V{5uh$QcPy5^5ha8Npev$Eaxe`U8Y;M#d7a}*gTZyF?cUp_!j4)zpi(E@7b18j*'
        'J7ttLT7mbA++4rnyDz@2eJsc#tQJeHqzY2!kmp(%kWPr=PA-&O<Pz>ydbO}&xv);$!J=?W@T+C{sw=*J>~3@aso2&&S%_6`@2tzM)y3jYEEk2iTd3vI<#}GX'
        ')oN8bP*~`Nv8%9@i{Of7SePJ<Q8Ewi?UT2q8x`NwK6$zD#oZEC3+26Bu7X^EuV!|wK<ivt<%JZ^xYEMq_pcUUttqcBzvm82`K9^wR~K9rUqAP4Rk;4mfByOJ'
        '{`Hr?`mbO9_MiUj-MioY@8A9Ipa1%|fBPT5{+GXa_wLvK{rA8A#ozq)7k~MifB3g|@BUOsDasfB{U3kzKY#V|XYbw#bNdC2SEtDyKlcL3%P)Lg%&zlQ{<x1o'
        'zjIJJf)cqZR@#UVOs-8{4SCnz8DGF6EOKj>YN>=ToYGn=T{u$+&;n}El+L&>efM_xp;-Pn`iiB#EC1k56n-i0iiHJGcVSViBxqMcoeQT{g%;i|a+ixj<a%j}'
        '!Ye18g8*Oc`uzF#>yPVwEk2bM;_ZSD+j1q@)i&Pihtd%?kL6#kfBLerY__*~8GoPm>*a0nZLxf+UM>G(zkMoR|LE@N{{FUd`{kxIO8&mMeQ~MkZtAA~UKE!v'
        'mu5fOm7iBzv)(SKfVq9lcf03Rxc+_Es#88AfN-Tj%1AZlZAAU``={+@vA%s-ex5&bS6|bwUw-!6w|>kYAFE}!{Bi5M_1iZ;uZQ3HgYy6W4_@)fu>'
    ),
}

def _define_depot_connections():
    global heapq,time,np,legal_ranges,improve
    """Exact successor matching for one fixed fleet timetable, restricted to physically legal arcs."""
    import heapq
    import time
    import numpy as np


    def legal_ranges(data,trips):
        start=np.asarray([t['departure'] for t in trips],float)
        arrive=np.asarray([t['stops'][-1]['arrival'] for t in trips],float)
        end=np.asarray([t['stops'][-1]['departure'] for t in trips],float)
        op=data['operational_parameters'];n=len(trips)
        if np.any(start[1:]<=start[:-1]):raise ValueError('The fixed timetable must have strictly increasing departures')
        lo=np.maximum(np.arange(1,n+1),np.searchsorted(start,np.maximum(end,arrive+op['minimum_layover_time_min'])-1e-6,'left'))
        hi=np.maximum(lo,np.searchsorted(start,arrive+op['maximum_layover_time_min']+1e-6,'right'))
        return lo,hi


    def improve(data,schedule,deadline):
        import scipy.sparse as sp
        import gurobipy as gp
        from gurobipy import GRB
        trips=schedule['trips'];n=len(trips);lo,hi=legal_ranges(data,trips)
        counts=hi-lo;off=np.r_[0,np.cumsum(counts)];k=int(off[-1])
        a=np.repeat(np.arange(n,dtype=np.int32),counts)
        b=(np.arange(k,dtype=np.int32)-np.repeat(off[:-1]-lo,counts)).astype(np.int32)
        matrix=sp.csc_matrix((np.ones(2*k),np.stack((a,b+n),axis=1).ravel(),2*np.arange(k+1,dtype=np.int32)),shape=(2*n,k))
        # Maximum-cardinality matching between intervals and departure points.
        # Giving the current point to the eligible predecessor with the earliest
        # expiry never sacrifices a future match (exchange with any later expiry).
        pending=[];by_time=sorted(range(n),key=lo.__getitem__);cursor=0;w=np.zeros(k);target=0
        for j in range(n):
            while cursor<n and lo[by_time[cursor]]<=j:
                i=by_time[cursor];cursor+=1
                if hi[i]>j:heapq.heappush(pending,(hi[i],i))
            while pending and pending[0][0]<=j:heapq.heappop(pending)
            if pending:
                _,i=heapq.heappop(pending);w[off[i]+j-lo[i]]=1;target+=1
        fleet=data['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']
        if n-target>fleet:raise ValueError('The common fleet cannot cover this timetable')
        # The fleet row is part of the original successor model.
        matrix=sp.vstack([matrix,sp.csr_matrix(np.ones((1,k)))],format='csc')
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
            with gp.loadModel(env=env,numvars=k,numconstrs=2*n+1,modelsense=GRB.MAXIMIZE,obj=np.ones(k),
                              vtype=np.full(k,b'B'),rhs=np.r_[np.ones(2*n),n-fleet],
                              sense=np.r_[np.full(2*n,b'<'),np.array([b'>'])],constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix
                x=gp.MVar.fromlist(model.getVars());x.Start=w
                model.Params.BestObjStop=target-1e-7;model.Params.TimeLimit=max(.01,deadline-time.monotonic())
                model.optimize()
                if not model.SolCount or abs(model.ObjVal-target)>1e-6:raise ValueError('Native matching missed its interval certificate')
                picked=np.flatnonzero(x.X>.5);incoming={int(b[j]):int(a[j]) for j in picked}
                info=dict(variables=model.NumVars,constraints=model.NumConstrs,native_status=int(model.Status),
                          objective=float(model.ObjVal),best_bound=target,native_seconds=float(model.Runtime),admissible_links=k,
                          model_scope='The Gurobi successor matching is exact conditional on this timetable. Nonexistent layovers are omitted by time-window search.')
        cars=0
        for j,t in enumerate(trips):
            i=incoming.get(j)
            if i is None:cars+=1;t.update(predecessor=None,vehicle=cars)
            else:t.update(predecessor=i+1,vehicle=trips[i]['vehicle'])
        old=schedule['connections'];schedule['connections']=target
        weight=data['optimization_model_parameters']['objective_weights']['w3']
        schedule['objective_value']-=weight*(target-old)/data['completed_operating_data']['objective_normalization'][2]
        info.update(used_fleet=cars,available_fleet=fleet)
        return info


_COMPONENTS = {
    'solver_code/depot_connections.py':_define_depot_connections,
    'generator.py': _define_generator,
    '_shared/constraint_validation.py': _define__shared_constraint_validation,
    '_shared/seeded_driver.py': _define__shared_seeded_driver,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
