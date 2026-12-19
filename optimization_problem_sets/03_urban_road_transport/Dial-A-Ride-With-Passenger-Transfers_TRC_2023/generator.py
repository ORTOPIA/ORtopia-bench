#!/usr/bin/env python3
"""P0047: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0047'
_SOURCE_MANIFEST = {'id': 'P0047', 'solver': 'solver_code/solver_repaired.py'}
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
    global Path, build, calibrate, math, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    import math
    from pathlib import Path
    import sys
    from seeded_driver import run

    def build(base,n,r):
        O=2*n+1
        coords=[(0,0)]+[(r.randint(1,8),r.randint(1,8)) for _ in range(n)]+[(r.randint(13,22),r.randint(13,22)) for _ in range(n)]+[(10,10)]
        L=list(range(1,n+1));D=list(range(n+1,2*n+1));K=max(1,(n+2)//3)
        t=[[round(math.dist(a,b),3) for b in coords] for a in coords]
        node_list=[dict(id=i,coordinates=c,type="depot" if i==0 else "interchange" if i==O else "pickup" if i<=n else "delivery") for i,c in enumerate(coords)]
        A=[(a,b) for a in [0,*L] for b in [*L,O] if a!=b and (a,b)!=(0,O)]
        A += [(a,b) for a in [O+1,*D] for b in [*D,O+2] if a!=b and (a,b)!=(O+1,O+2)]
        def phys(k):return 0 if k==O+2 else O if k==O+1 else k
        costs={}
        for k in range(K):
            costs[str(k)]={}
            for a,b in A:costs[str(k)].setdefault(str(a),{})[str(b)]=round((1+.04*k)*t[phys(a)][phys(b)],3)
        horizon=90+12*n
        passengers=[dict(id=i,pickup_coordinates=coords[i],delivery_coordinates=coords[i+n],q_i=1,
                         e_i_pickup=0,l_i_pickup=horizon,e_i_delivery=0,l_i_delivery=horizon) for i in L]
        pars=dict(passenger_requests=passengers,n=n,K=K,Q_k=n,T_k=horizon,L=2*horizon,beta=1,alpha=5,gamma=1,
                  rho_crowding_factor=1,rho=.6,M=40*horizon,t_ij=t,A=A,c_ijk=costs,node_list=node_list,
                  virtual_node_time_windows={str(k):[0,horizon] for k in [0,O,O+1,O+2]})
        return {"instances":[{"name":"Synthetic two-trip dial-a-ride","parameters":pars}]}

    def calibrate(raw,result,v):
        p=raw["instances"][0]["parameters"]
        p["L"]=max(v[f"r_{i}"] for i in range(1,p["n"]+1))+1e-7
        for idx,req in enumerate(p["passenger_requests"],1):
            for suffix,node in [("pickup",idx),("delivery",idx+p["n"])]:
                times=[v[f"u_{node}_{k}"] for k in range(p["K"])]
                req["e_i_"+suffix]=max(0,min(times)-2)
                req["l_i_"+suffix]=max(times)+2
        return {"criterion":"Perceived maximum ride duration and per-request time windows enclosing reference vehicle times with two minutes of clearance","peak_perceived_ride":p["L"]}

    if __name__=="__main__":run("P0047",{"small":2,"medium":4,"large":150},build,calibrate)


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
        ap.add_argument("--time-limit",type=float)
        ap.add_argument("--out",type=Path)
        args=ap.parse_args()
        if args.time_limit is None:args.time_limit=3600 if args.level=="large" or args.batch else 12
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
            if level=="large" and n>=10:
                pilot=core.commuter_expand(build,base,n,random.Random(seed))
                final,incumbent,audit=core.commuter_probe(pilot,args.time_limit,calibrate)
                out=args.out or problem_root(pid)/"data_instances/generated"
                folder=out/f"I{i+1:03}" if args.batch else out
                folder.mkdir(parents=True,exist_ok=True)
                audit.update(seed=seed,size=n,level=level)
                for nm,value in (("instance",final),("solution",incumbent),("witness",audit)):
                    with (folder/(nm+".json")).open("w",encoding="utf8") as stream:
                        json.dump(value,stream,separators=(",",":"),allow_nan=False)
                print(pid,folder.name,level,incumbent["status"],flush=True)
                continue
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
    global memory_settings,commuter_axes,commuter_layout,commuter_complete,commuter_point,commuter_projected_layout,commuter_copy_for_calibration,commuter_load_separation,commuter_projected_run,commuter_matrix,commuter_audit,commuter_expand,commuter_independent_leg,commuter_encode,commuter_trace,commuter_unpack,commuter_check,commuter_probe
    global GRB, __doc__, _validate, _warm_start, checked_optimize, gp, json, math, os, solve
    global sys, time_module, validate_model_data
    __doc__ = """
    Solver for the Multi-vehicle Dial-a-Ride Problem with Interchange (DARPi).
    Implements the current complete perceived-time model with strict row/domain validation.

    Model structure
    ===============
    Each vehicle k in K makes TWO trips separated by a mandatory stop at the
    interchange point:

        Trip 1:  depot (o1) -> pickup nodes  (P) -> interchange (o2)
        Trip 2:  interchange (o3) -> delivery nodes (D) -> depot  (o4)

    Passengers may be transferred between vehicles at the interchange.
    The model includes perceived travel time via load-dependent delay factors.

    Decision variables (all from the mathematical model)
    -----------------------------------------------------
    x_{ij}^k        binary routing
    eta_i^k, theta_i^k   binary transfer indicators
    eta_tilde^k, theta_tilde^k   integer transfer-batch indicators
    u_i^k           actual arrival / service start time
    p_i^k           perceived arrival time
    nu_i^k          vehicle load at node i
    tau^k, w^k      interchange timing
    z_i             time request i becomes available at interchange
    r_i             ride time for request i
    u_tilde_i, p_tilde_i  vehicle-independent times (linearisation)
    sigma_{ji}^k    linearisation slack (shared by u_tilde and p_tilde)
    s_{ij}^k        load-propagation slack
    s_tilde_{ij}^k  perceived-time propagation slack
    g_i^k           excess load above crowding threshold
    delta_i^k       crowding binary indicator
    d_i^k           travel-time delay factor  (>= 1)
    """

    import json
    import math
    import os
    import sys
    import time as time_module

    import gurobipy as gp
    from gurobipy import GRB
    from constraint_validation import checked_optimize

    def validate_model_data(data):
        if len(data["instances"]) != 1:
            raise ValueError("One complete model instance is required per input")
        d = data["instances"][0]["parameters"]
        n, K = d["n"], d["K"]
        if not isinstance(n, int) or not isinstance(K, int) or min(n, K) < 1 or len(d["passenger_requests"]) != n:
            raise ValueError("Invalid complete request/vehicle dimensions")
        for name in ("Q_k", "T_k", "L", "beta", "alpha", "gamma", "rho", "M"):
            if not math.isfinite(float(d[name])):
                raise ValueError("Nonfinite model data: " + name)
        if d["M"] <= 0:
            raise ValueError("Common M must be positive")
        P, D = set(range(1, n + 1)), set(range(n + 1, 2*n + 1))
        o1, o2, o3, o4 = 0, 2*n + 1, 2*n + 2, 2*n + 3
        A = [tuple(a) for a in d["A"]]
        allowed = {(a,b) for a in P|{o1} for b in P|{o2} if a != b and (a,b) != (o1,o2)}
        allowed |= {(a,b) for a in D|{o3} for b in D|{o4} if a != b and (a,b) != (o3,o4)}
        if len(A) != len(set(A)) or not set(A) <= allowed:
            raise ValueError("Arc set must use the supplied two legal nonempty trip networks")
        depots = [x["id"] for x in d["node_list"] if x["type"] == "depot"]
        interchanges = [x["id"] for x in d["node_list"] if x["type"] == "interchange"]
        if len(depots) != 1 or len(interchanges) != 1:
            raise ValueError("Explicit unique depot and interchange are required")
        physical = set(range(1,2*n+1)) | set(depots) | set(interchanges)
        for i in physical:
            for j in physical:
                if not math.isfinite(float(d["t_ij"][i][j])):
                    raise ValueError("Every travel-time coefficient must be finite")
        for k in range(K):
            for i,j in A:
                if not math.isfinite(float(d["c_ijk"][str(k)][str(i)][str(j)])):
                    raise ValueError("Every vehicle-specific arc cost must be finite")
        return True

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

    """One interchange serving individual passengers, with independently assigned inbound and outbound vehicles."""

    def commuter_axes(data):
        import numpy as np
        p=data["instances"][0]["parameters"];req=p["passenger_requests"];n=len(req);K=p["K"];v=2*n+4
        nodes=(0,v-3,v-2,v-1);src,dst=np.asarray(p["A"],np.int32).T;A=len(src)
        arcs={(int(i),int(j)):a for a,(i,j) in enumerate(zip(src,dst))}
        if len(arcs)!=A or any((i,j) not in arcs for a,b,List in [(0,nodes[1],range(1,n+1)),(nodes[2],nodes[3],range(n+1,2*n+1))] for i in [a,*List] for j in [*List,b] if i!=j and (i,j)!=(a,b)) or A!=2*n*(n+1):raise ValueError("Expected complete original pickup and delivery arc sets")
        phys=np.r_[np.arange(v-2),v-3,0];mt=np.asarray(p["t_ij"],float)
        tt=mt[phys[src],phys[dst]];into=np.flatnonzero((dst>=1)&(dst<=2*n));out=np.flatnonzero((src>=1)&(src<=2*n))
        low=np.zeros(v);high=np.zeros(v)
        for j,x in enumerate(req):
            for a,k in ((j+1,"pickup"),(j+n+1,"delivery")):
                low[a]=x["e_i_"+k];high[a]=x["l_i_"+k]
        for x in nodes:low[x],high[x]=p["virtual_node_time_windows"][str(x)]
        q=np.r_[0,[i["q_i"] for i in req],[i["q_i"] for i in req],0,0,0]
        cost=np.asarray([[p["c_ijk"][str(k)][str(i)][str(j)] for i,j in zip(src,dst)] for k in range(K)])
        return dict(p=p,n=n,K=K,V=v,A=A,j=src,i=dst,ar=arcs,tt=tt,cost=cost,E=into,O=out,low=low,high=high,q=q,
                    signed=np.where((src==nodes[0])|((src>=1)&(src<=n)),q[dst],-q[dst]),nodes=nodes,
                    singleton=[int(j) for j in data["commuter_stop_population"].get("distinct_requests",[])])


    def commuter_layout(b):
        import numpy as np
        n,k,v,A,m=b["n"],b["K"],b["V"],b["A"],len(b["E"]);idx={};off=0
        shapes=dict(x=(k,A),eta=(k,n),theta=(k,n),etat=(k,),thet=(k,),u=(k,v),p=(k,v),nu=(k,v),
                    tau=(k,),w=(k,),z=(n,),r=(n,),ut=(2*n,),pt=(2*n,),sig=(k,m),sigp=(k,m),s=(k,A),st=(k,A),g=(k,v),dl=(k,v),d=(k,v))
        for name,shape in shapes.items():
            cnt=int(np.prod(shape));idx[name]=np.arange(off,off+cnt,dtype=np.int32).reshape(shape);off+=cnt
        return idx,off


    def commuter_complete(b,a):
        import numpy as np
        s,j,e=b["j"],b["i"],b["E"];p=a["p"];u=a["u"];load=a["nu"]
        return dict(a,sig=u[:,j[e]]-a["ut"][j[e]-1],sigp=p[:,j[e]]-a["pt"][j[e]-1],
                    s=load[:,s]+b["signed"]-load[:,j],st=u[:,j]+p[:,s]-u[:,s]+b["tt"]*(a["d"][:,s]-1)-p[:,j])


    def commuter_point(b,routes,alternative=False):
        import numpy as np
        idx,_=commuter_layout(b);v={k:np.zeros(i.shape) for k,i in idx.items() if k not in ("sig","sigp","s","st")}
        n,K=b["n"],b["K"];low=b["low"];p=b["p"];q=b["q"];v0,v1,v2,v3=b["nodes"];o=np.full(2*n,-1,int)
        for k in range(K):
            for drop in (0,1):
                row=routes[drop][k];leg=[(v2 if drop else v0),*row,(v3 if drop else v1)]
                if not row:raise ValueError("Each vehicle needs two nonempty route legs")
                for j in row:
                    if o[j-1]!=-1:raise ValueError("Repeated passenger stop")
                    o[j-1]=k
                for i,j in zip(leg,leg[1:]):v["x"][k,b["ar"][i,j]]=1
        if (o<0).any():raise ValueError("An individual passenger was missed")
        for i in range(n):
            if o[i]!=o[i+n]:v["eta"][o[i],i]=1;v["theta"][o[i+n],i]=1
        v["etat"]=v["eta"].max(1);v["thet"]=v["theta"].max(1)
        v["u"][:]=low;v["p"][:]=low
        if alternative:
            # Vary legal service times and occupancies only on unvisited nodes.
            # This supplies a second complete feasible assignment for measuring
            # how many source coordinates can actually take a different value.
            for k in range(K):
                for i in range(1,2*n+1):
                    if o[i-1]!=k:
                        f=(i+1)/(2*n+2)
                        v["u"][k,i]+=min(.4+f,b["high"][i]-low[i])
                        v["p"][k,i]+=2+.31*f
                        v["nu"][k,i]=f
        for k in range(K):
            prev=v0;clock=low[v0];count=0;offset=0
            for j in [*routes[0][k],v1]:
                travel=b["tt"][b["ar"][prev,j]];offset+=travel*p["gamma"]*max(0,count-p["rho"]*p["Q_k"])
                clock=max(clock+travel,low[j]);v["u"][k,j]=clock;v["p"][k,j]=clock+offset;count+=q[j];v["nu"][k,j]=count;prev=j
            v["tau"][k]=clock+p["alpha"]*v["etat"][k]+p["beta"]*(q[1:n+1]@v["eta"][k])
        for i in range(n):
            if o[i]!=o[i+n]:v["z"][i]=v["tau"][o[i]]
        for k in range(K):
            wait=max([v["tau"][k],*v["z"][v["theta"][k]>.5]])
            v["w"][k]=wait;clock=wait+p["alpha"]*v["thet"][k]+p["beta"]*(q[1:n+1]@v["theta"][k]);v["u"][k,v2]=clock
            offset=v["p"][k,v1]-v["u"][k,v1];v["p"][k,v2]=clock+offset
            count=sum(q[j] for j in routes[1][k]);v["nu"][k,v2]=count;prev=v2
            for j in [*routes[1][k],v3]:
                travel=b["tt"][b["ar"][prev,j]];offset+=travel*p["gamma"]*max(0,count-p["rho"]*p["Q_k"])
                clock=max(clock+travel,low[j]);v["u"][k,j]=clock;v["p"][k,j]=clock+offset;count-=q[j];v["nu"][k,j]=count;prev=j
        v["g"]=np.maximum(0,v["nu"]-p["rho"]*p["Q_k"]);v["dl"]=(v["nu"]<=p["rho"]*p["Q_k"]).astype(float);v["d"]=1+p["gamma"]*v["g"]
        j=np.arange(1,2*n+1);v["ut"]=v["u"][o,j];v["pt"]=v["p"][o,j];v["r"]=v["pt"][n:]-v["pt"][:n]
        return commuter_complete(b,v)


    def commuter_projected_layout(b):
        import numpy as np
        k, n, v, a = b["K"], b["n"], b["V"], b["A"]
        dimensions = dict(x=(k,a), eta=(k,n), theta=(k,n), etat=(k,), thet=(k,), u=(k,v),
                          p=(k,v), nu=(k,v), tau=(k,), w=(k,), z=(n,), r=(n,),
                          ut=(2*n,), pt=(2*n,), g=(k,v), dl=(k,v), d=(k,v),
                          visit=(k,2*n), offset=(k,v))
        indices = {}
        count = 0
        for key, shape in dimensions.items():
            size = int(np.prod(shape))
            indices[key] = np.arange(count,count+size,dtype=np.int32).reshape(shape)
            count += size
        return indices, count


    def commuter_copy_for_calibration(data):
        entries=list(data["instances"])
        item=dict(entries[0])
        parameters=dict(item["parameters"])
        parameters["passenger_requests"]=[dict(request) for request in parameters["passenger_requests"]]
        item["parameters"]=parameters
        entries[0]=item
        return dict(data,instances=entries)


    def commuter_load_separation(b, ix, model, travel_on_demand=False):
        """Separate projected passenger-load and perceived-clock rows on every integer point."""
        import gurobipy as gp
        import numpy as np
        source, target = b["j"],b["i"]
        big=b["p"]["M"]
        variables=model.getVars()
        allowance=2e-7
        counts=dict(candidate_solutions=0,load_rows=0,perceived_time_rows=0,travel_rows=0)
        failures=[]
        def callback(m, where):
            if where!=gp.GRB.Callback.MIPSOL:return
            try:
                counts["candidate_solutions"]+=1
                value=np.asarray(m.cbGetSolution(variables))
                offset=value[ix["offset"]];load=value[ix["nu"]];factor=value[ix["d"]]
                max_cuts=128
                for k in range(b["K"]):
                    decision=value[ix["x"][k]];relax=big*(1-decision)
                    load_delta=load[k,source]+b["signed"]-load[k,target]
                    clock_delta=offset[k,source]-offset[k,target]+b["tt"]*(factor[k,source]-1.)
                    groups=[("load_rows",load_delta),("perceived_time_rows",clock_delta)]
                    if travel_on_demand:
                        actual=value[ix["u"]][k]
                        groups.append(("travel_rows", b["tt"]+actual[source]-actual[target]))
                    for family,delta in groups:
                        failures_here=np.flatnonzero((delta if family=='travel_rows' else abs(delta))>relax+allowance)
                        if len(failures_here)>max_cuts:
                            # Active violated propagation rows get priority. The
                            # next visit still checks all inactive +/-M bounds.
                            failures_here=failures_here[np.argsort(-decision[failures_here],kind="stable")[:max_cuts]]
                        for arc in failures_here:
                            s,j=source[arc],target[arc]
                            if family=="travel_rows":
                                row=float(b["tt"][arc])+variables[ix["u"][k,s]]-variables[ix["u"][k,j]]
                            elif family=="load_rows":
                                row=variables[ix["nu"][k,s]]-variables[ix["nu"][k,j]]+float(b["signed"][arc])
                            else:
                                row=variables[ix["offset"][k,s]]-variables[ix["offset"][k,j]]+float(b["tt"][arc])*(variables[ix["d"][k,s]]-1.)
                            if delta[arc]<0:row=-row
                            m.cbLazy(row+big*variables[ix["x"][k,arc]]<=big)
                            counts[family]+=1
                            max_cuts-=1
                            if max_cuts==0:return
            except BaseException as exc:
                failures.append(repr(exc));m.terminate()
        return callback,counts,failures


    def commuter_projected_run(b,env,rr,bound,deadline,limit,mem,reference):
        """Solve one projected source MILP and restore its uniquely defined arc residuals."""
        import numpy as np
        import gurobipy as gp
        import os,time
        strict=not reference and os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN")=="1"
        a=commuter_point(b,rr)
        rep=commuter_audit(b,a,rr)
        if not rep["passed"]:raise ValueError(("Reference violates source rows",rep))
        ix,A,rhs,sense,c,lo,hi,vt=commuter_matrix(b,bound,strict)
        a["visit"]=np.zeros(ix["visit"].shape)
        for side in rr:
            for k,route in enumerate(side):a["visit"][k,np.array(route)-1]=1
        a["offset"]=a["p"]-a["u"]
        start=np.empty(len(c))
        for name,idx in ix.items():start[idx]=a[name]
        per=(b["cost"]*a["x"]).sum(1)
        start[-b["K"]-1:-1]=per;start[-1]=per.sum()
        if start[-1]<bound-1e-5:raise ValueError("Route bound exceeds a feasible dispatch")
        del a
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lo,ub=hi,
              vtype=vt,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as model:
            del A,rhs,sense,c,lo,hi,vt
            model.setAttr("Start",start);del start
            callback,cuts,failures=commuter_load_separation(b,ix,model,strict)
            model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.Params.FeasibilityTol=1e-8
            model.Params.IntFeasTol=1e-8;model.Params.LazyConstraints=1
            if reference:model.Params.SolutionLimit=1
            stages=[]
            if strict:
                tune(model)
                (value,vector,native_count),native_bound,stages=search_to_deadline(model,callback,deadline,gp)
            else:
                model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(35.,max(3.,limit*.07)))
                model.optimize(callback)
                if not model.SolCount:raise ValueError(("No native integrated route incumbent",model.Status))
                vector=np.array(model.getAttr("X"))
                value,native_count,native_bound=model.ObjVal,model.SolCount,model.ObjBound
            if failures:raise ValueError(("Source propagation separation failed",failures[0]))
            point={k:vector[j] for k,j in ix.items() if k not in ("visit","offset")}
            value=float(value)
            lower=max(bound,native_bound) if not reference else bound
            meta=dict(raw_status=model.Status,native_incumbents=native_count,
                 actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs),
                 runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=limit,
                 host_memory=mem,raw_gurobi_incumbent=value,separated_source_rows=cuts,
                 strict_reference_run=strict,native_search_stages=stages,search_deadline_monotonic=deadline,
                 projection="Four arc residuals defined by original equalities are eliminated exactly. Each selected or relaxed load/perceived-time inequality is separated on every MIPSOL. The remaining original equations, include travel-time rows either in the native matrix or in exact integer separation.")
        try:
            legs=commuter_trace(b,point["x"])
            point=commuter_complete(b,point)
            report=commuter_audit(b,point,legs)
            if not report["passed"]:raise ValueError(("Native route violates source",report))
        except ValueError:
            point=commuter_point(b,rr);legs=rr;value=rep["objective_recomputed"]
            meta["returned_prechecked_warm_route"]=True
        return point,legs,value,lower,meta


    def commuter_matrix(b,lower,defer_travel=False):
        import numpy as np
        from scipy import sparse
        ix,nv=commuter_projected_layout(b);x,eta,th,et,ht,u,pv,nu,tau,w,z,ride,ut,pt,g,dl,dist,visit,offset=ix.values()
        n,K,V,A=b["n"],b["K"],b["V"],b["A"];P=b["p"];M=P["M"];lo=b["low"];hi=b["high"]
        s,j,E,O=b["j"],b["i"],b["E"],b["O"];o1,o2,o3,o4=b["nodes"];q=b["q"];tt=b["tt"]
        rows=[];cols=[];coefs=[];rights=[];senses=[];total=0
        def row(shape,rhs,sense,*terms):
            nonlocal total
            count=int(np.prod(shape));ids=np.arange(total,total+count,dtype=np.int32).reshape(shape);total+=count
            rights.append(np.broadcast_to(rhs,shape).ravel());senses.append(np.full(count,sense,"S1"))
            for jj,coef,*where in terms:
                rr=ids[where[0]] if where else ids
                if rr.ndim<np.ndim(jj):rr=rr.reshape((*rr.shape,*(1 for _ in range(np.ndim(jj)-rr.ndim))))
                rr,jj,coef=np.broadcast_arrays(rr,jj,coef)
                rows.append(rr.ravel());cols.append(jj.ravel());coefs.append(coef.ravel())
        each=slice(None);G=(K,);GP=(K,n);GPD=(K,2*n);GA=(K,A);GE=(K,len(E));GV=(K,V)
        pp=O[s[O]<=n];dd=O[s[O]>n]
        row((2*n,),1,'=',(x[:,O].T,1,(s[O]-1,)))
        for act in (pp,dd):row(G,P["Q_k"],'<',(x[:,act],q[s[act]]))
        for selected in (s==o1,s==o3,j==o2,j==o4):row(G,1,'=',(x[:,selected],1))
        row(GPD,0,'=',(x[:,E],1,(each,j[E]-1)),(x[:,O],-1,(each,s[O]-1)))
        if not defer_travel:row(GA,tt-M,'>',(u[:,j],1),(u[:,s],-1),(x,-M))
        row(GPD,lo[1:2*n+1],'>',(u[:,1:2*n+1],1),(x[:,E],-np.maximum(0,lo[s[E]]+tt[E]-lo[j[E]]),(each,j[E]-1)))
        row(GPD,hi[1:2*n+1],'<',(u[:,1:2*n+1],1),(x[:,O],-np.maximum(0,hi[s[O]]+tt[O]-hi[j[O]]),(each,s[O]-1)))
        row(GP,0,'=',(eta,1),(th,-1),(x[:,pp],-1,(each,s[pp]-1)),(x[:,dd],1,(each,s[dd]-n-1)))
        row(GP,1,'<',(eta,1),(th,1))
        for group,status in ((eta,et),(th,ht)):
            row(G,0,'<',(group,1/M),(status,-1));row(G,0,'<',(status,1),(group,-1))
        row(G,0,'=',(tau,1),(u[:,o2],-1),(et,-P["alpha"]),(eta,-P["beta"]*q[1:n+1]))
        row(G,0,'>',(w,1),(tau,-1))
        row(G,0,'=',(u[:,o3],1),(w,-1),(ht,-P["alpha"]),(th,-P["beta"]*q[1:n+1]))
        row(GP,-M,'>',(w[:,None],1),(z,-1),(th,-M))
        row(GP,-M,'>',(z,1),(tau[:,None],-1),(eta,-M))
        for start,end in ((o1,o2),(o3,o4)):row(G,P["T_k"],'<',(u[:,end],1),(u[:,start],-1))
        row((n,),P["L"],'<',(ride,1))
        # A passenger has one incoming arc in the whole network. Thus visit
        # equals its incoming binary sum, and the link bound applies exactly
        # when the vehicle serves this passenger.
        row(GPD,0,'=',(visit,1),(x[:,E],-1,(each,j[E]-1)))
        for value,shared in ((u,ut),(pv,pt)):
            row(GPD,M,'<',(value[:,1:2*n+1],1),(shared,-1),(visit,M))
            row(GPD,-M,'>',(value[:,1:2*n+1],1),(shared,-1),(visit,-M))
        row(GV,0,'=',(offset,1),(pv,-1),(u,1))
        row(G,0,'=',(nu[:,o1],1));row(G,0,'=',(nu[:,o3],1),(x[:,dd],-q[s[dd]]))
        cutoff=P["rho"]*P["Q_k"]
        row(GV,-cutoff,'>',(g,1),(nu,-1));row(GV,-cutoff,'<',(g,1),(nu,-1),(dl,-M))
        row(GV,M,'<',(g,1),(dl,M));row(GV,1,'=',(dist,1),(g,-P["gamma"]))
        row(G,0,'=',(pv[:,o3],1),(u[:,o3],-1),(pv[:,o2],-1),(u[:,o2],1))
        row((n,),0,'=',(ride,1),(pt[n:],-1),(pt[:n],1));row(G,0,'=',(pv[:,o1],1),(u[:,o1],-1))
        # The extra per-vehicle costs carry the independently certified route
        # lower bound without modifying any original feasibility row.
        subtotals=np.arange(nv,nv+K,dtype=np.int32);objective=nv+K
        row(G,0,'=',(subtotals,1),(x,-b["cost"]));row((1,),0,'=',(objective,1),(subtotals,-1))
        lb=np.zeros(objective+1);ub=np.full(len(lb),np.inf);vt=np.full(len(lb),b'C');c=np.zeros(len(lb));c[-1]=1;lb[-1]=lower-1e-8
        for key in ("x","eta","theta","etat","thet","dl"):vt[ix[key]]=b'B';ub[ix[key]]=1
        lb[u]=lo;ub[u]=hi;ub[nu]=P["Q_k"];lb[dist]=1
        lb[offset]=-np.inf;ub[visit]=1
        mat=sparse.coo_matrix((np.concatenate(coefs),(np.concatenate(rows),np.concatenate(cols))),shape=(total,len(lb))).tocsc()
        mat.eliminate_zeros()
        return ix,mat,np.concatenate(rights),np.concatenate(senses),c,lb,ub,vt


    def commuter_audit(b,a,routes):
        import numpy as np
        n,k,V=b["n"],b["K"],b["V"];s,j,E,O=b["j"],b["i"],b["E"],b["O"];p=b["p"];M=p["M"];tt=b["tt"];q=b["q"];e,l=b["low"],b["high"]
        x,eta,th,et,ht,u,pv,nu,tau,w,z,r,ut,pt,sig,sigp,sl,st,g,dl,dist=[a[k] for k in ("x","eta","theta","etat","thet","u","p","nu","tau","w","z","r","ut","pt","sig","sigp","s","st","g","dl","d")]
        o1,o2,o3,o4=b["nodes"];violations={};peak=0.;nr=0;idx,nv=commuter_layout(b)
        def test(label,val,eq=False,domain=False):
            nonlocal peak,nr
            v=np.asarray(val);err=float(np.max(abs(v) if eq else v,initial=0));peak=max(peak,err)
            if err>1e-5:violations[label]=err
            if not domain:nr+=v.size
        for key,ids in idx.items():
            if a[key].shape!=ids.shape or not np.isfinite(a[key]).all():raise ValueError("Missing, nonfinite or incorrectly dimensioned "+key)
            if key not in ("sig","sigp","s","st"):test(key+"_nonnegative",-a[key],domain=True)
        for key in ("eta","theta","etat","thet","x","dl"):
            test(key+"_binary",a[key]-np.rint(a[key]),True,True);test(key+"_upper",a[key]-1,domain=True)
        for i in ("sig","sigp","s","st"):test(i+"_range",abs(a[i])-M,domain=True)
        test("window_low",e-u,domain=True);test("window_high",u-l,domain=True);test("load_cap",nu-p["Q_k"],domain=True);test("dist_domain",1-dist,domain=True)
        inbound=np.empty((k,V));out=np.empty_like(inbound);lower=np.empty_like(inbound);upper=np.empty_like(inbound)
        for vehicle in range(k):
            inbound[vehicle]=np.bincount(j,weights=x[vehicle],minlength=V);out[vehicle]=np.bincount(s,weights=x[vehicle],minlength=V)
            lower[vehicle]=np.bincount(j,weights=x[vehicle]*np.maximum(0,e[s]+tt-e[j]),minlength=V)
            upper[vehicle]=np.bincount(s,weights=x[vehicle]*np.maximum(0,l[s]+tt-l[j]),minlength=V)
        pd=slice(1,2*n+1);pu=slice(1,n+1);de=slice(n+1,2*n+1)
        test("C1",out[:,pd].sum(0)-1,True)
        for ns in (pu,de):test("C2",out[:,ns]@q[ns]-p["Q_k"])
        test("C3_depart",out[:,[o1,o3]]-1,True);test("C3_arrive",inbound[:,[o2,o4]]-1,True);test("C3_flow",out[:,pd]-inbound[:,pd],True)
        test("C4",u[:,s]+tt-u[:,j]-M*(1-x));test("C4tL",e[pd]+lower[:,pd]-u[:,pd]);test("C4tU",u[:,pd]-l[pd]-upper[:,pd])
        test("C5a",eta-th-out[:,pu]+out[:,de],True);test("C5b",eta+th-1)
        for key,flags,whole in (("eta",eta,et),("theta",th,ht)):
            test("transfer_lower_"+key,flags.sum(1)/M-whole);test("transfer_upper_"+key,whole-flags.sum(1))
        test("C5g",tau-u[:,o2]-p["alpha"]*et-p["beta"]*(eta@q[pu]),True);test("C5h",tau-w)
        test("C5i",u[:,o3]-w-p["alpha"]*ht-p["beta"]*(th@q[pu]),True)
        test("C5j",z-M*(1-th)-w[:,None]);test("C5k",tau[:,None]-M*(1-eta)-z);test("C5l",u[:,o2]-u[:,o1]-p["T_k"]);test("C5m",u[:,o4]-u[:,o3]-p["T_k"])
        test("C6a",r-p["L"])
        for key,common,diff,values in (("C6",ut,sig,u),("C9e",pt,sigp,pv)):
            test(key+"link",common[j[E]-1]+diff-values[:,j[E]],True);test(key+"upper",diff-M*(1-x[:,E]));test(key+"lower",-diff-M*(1-x[:,E]))
        test("C7a",nu[:,o1],True);test("C7b",nu[:,o3]-out[:,de]@q[de],True)
        test("C7cd",nu[:,j]+sl-nu[:,s]-b["signed"],True);test("C7e",sl-M*(1-x));test("C7f",-sl-M*(1-x))
        excess=nu-p["rho"]*p["Q_k"]
        test("C8a",excess-g);test("C8b",g-excess-M*dl);test("C8c",g-M*(1-dl));test("C8d",dist-1-p["gamma"]*g,True)
        test("C9a",pv[:,j]+st-u[:,j]-pv[:,s]+u[:,s]-tt*(dist[:,s]-1),True)
        test("C9b",st-M*(1-x));test("C9c",-st-M*(1-x));test("C9d",pv[:,o3]-u[:,o3]-pv[:,o2]+u[:,o2],True)
        test("C9f",r-pt[n:]+pt[:n],True);test("initial_perception",pv[:,o1]-u[:,o1],True)
        # Independently trace the physically served trips. A disconnected cycle
        # between distinct passengers with the same coordinates can cost zero.
        for leg,lo,hi,first,last in ((0,1,n,o1,o2),(1,n+1,2*n,o3,o4)):
            seen=set()
            for vehicle,route in enumerate(routes[leg]):
                if not route or any(type(i) is not int or i<lo or i>hi or i in seen for i in route) or len(route)!=len(set(route)):raise ValueError("Disconnected routes or duplicate passenger")
                seen.update(route);edges=[b["ar"][i,j] for i,j in zip([first,*route],[*route,last])]
                test("selected_tour",x[vehicle,edges]-1,True,True)
            if len(seen)!=n:raise ValueError("Missing passenger")
        obj=float((x*b["cost"]).sum())
        return dict(passed=not violations,variables=nv,constraints=nr,max_violation=peak,violations=violations,objective_recomputed=obj,
                    method="Every original passenger assignment, both connected routes per vehicle, interchange handling and synchronization, capacity, actual and perceived time, and all four original arc-slack families")


    def commuter_expand(build,base,n,r):
        data=build(base,n,r)
        data["commuter_stop_population"]={"sampling":"Original independent uniform pickup and delivery coordinates for every passenger"}
        return data


    def commuter_independent_leg(b,which):
        """Original random stops. Construct a route start and a path-cover relaxation."""
        import numpy as np
        from scipy.optimize import linear_sum_assignment
        from scipy.sparse import csr_matrix
        from scipy.sparse.csgraph import shortest_path
        n,K=b["n"],b["K"];start,end=b["nodes"][2*which:2*which+2]
        customers=np.arange(1+n*which,1+n*(which+1));labels=[start,*customers,end]
        lookup={old:new for new,old in enumerate(labels)}
        arc=np.flatnonzero(np.isin(b["j"],[start,*customers])&np.isin(b["i"],[*customers,end]))
        tail=np.asarray([lookup[b["j"][i]] for i in arc]);head=np.asarray([lookup[b["i"][i]] for i in arc])
        cost=np.full((K,n+2,n+2),np.inf);cost[:,tail,head]=b["cost"][:,arc]
        # Every connected vehicle path contains a distinct representative
        # passenger. The cheapest-vehicle part is a directed assignment bound;
        # the vehicle's nonnegative price increment pays both shortest paths
        # through its representative. Both remain valid after time calibration.
        cheapest=cost[0,tail,head]
        increment=b["cost"][:,arc]-cheapest
        if increment.min()<-1e-9:raise ValueError("Vehicle prices must dominate vehicle zero")
        scan=np.r_[np.arange(1,n+1),np.zeros(K,int)]
        stop=np.r_[np.arange(1,n+1),np.full(K,n+1,int)]
        cover=cost[0,scan[:,None],stop];ii,jj=linear_sum_assignment(cover)
        representatives=np.empty((K,n))
        for k in range(K):
            graph=csr_matrix((increment[k],(tail,head)),shape=(n+2,n+2))
            distances=shortest_path(graph,directed=True,method="D")
            representatives[k]=distances[0,1:n+1]+distances[1:n+1,-1]
        kk,cc=linear_sum_assignment(representatives)
        lower=float(cover[ii,jj].sum()+representatives[kk,cc].sum())
        # Build feasible nonempty paths, insert each remaining customer at its
        # least expensive position and then improve whole routes, reversals and
        # inter-vehicle relocations using the original vehicle-specific prices.
        full=np.arange(1,n+1)
        first=cost[:,0,full]+cost[:,full,-1]
        kk,cc=linear_sum_assignment(first)
        routes=[[0,int(cc[k]+1),n+1] for k in range(K)]
        available=np.ones(n+2,bool);available[[0,n+1,*list(cc+1)]]=False
        for _ in range(n-K):
            nodes=np.flatnonzero(available);choice=None
            for k,rr in enumerate(routes):
                left=np.array(rr[:-1]);right=np.array(rr[1:])
                inc=cost[k,left[:,None],nodes]+cost[k,nodes,right[:,None]]-cost[k,left,right][:,None]
                pos,one=np.unravel_index(inc.argmin(),inc.shape)
                value=(float(inc[pos,one]),k,int(pos+1),int(nodes[one]))
                if choice is None or value<choice:choice=value
            _,k,pos,one=choice;routes[k].insert(pos,one);available[one]=False
        for sweep in range(max(20,3*n)):
            oldroutes=[r[:] for r in routes]
            bestmove=None
            for k,rr in enumerate(routes):
                for a in range(1,len(rr)-2):
                    for z in range(a+1,len(rr)-1):
                        # Costs are symmetric between customers in the source.
                        delta=cost[k,rr[a-1],rr[z]]+cost[k,rr[a],rr[z+1]]-cost[k,rr[a-1],rr[a]]-cost[k,rr[z],rr[z+1]]
                        if delta<-1e-8 and (bestmove is None or delta<bestmove[0]):bestmove=(delta,"reverse",k,a,z)
                if len(rr)<4:continue
                for a in range(1,len(rr)-1):
                    j=rr[a];removed=cost[k,rr[a-1],rr[a+1]]-cost[k,rr[a-1],j]-cost[k,j,rr[a+1]]
                    for l,dest in enumerate(routes):
                        if k==l:continue
                        left=np.array(dest[:-1]);right=np.array(dest[1:])
                        delta=removed+cost[l,left,j]+cost[l,j,right]-cost[l,left,right]
                        z=int(delta.argmin())
                        if delta[z]<-1e-8 and (bestmove is None or delta[z]<bestmove[0]):bestmove=(delta[z],"relocate",k,a,l,z+1)
            if bestmove:
                _,kind,k,a,*rest=bestmove
                if kind=="reverse":
                    z=rest[0];routes[k][a:z+1]=reversed(routes[k][a:z+1])
                else:
                    l,pos=rest;routes[l].insert(pos,routes[k].pop(a))
            fees=np.stack([cost[:,r[:-1],r[1:]].sum(1) for r in routes],axis=1)
            rows,ids=linear_sum_assignment(fees)
            if fees[rows,ids].sum()<np.trace(fees)-1e-8:routes=[routes[j] for j in ids]
            if oldroutes==routes:break
        return [[int(labels[i]) for i in rr[1:-1]] for rr in routes],lower


    def commuter_encode(a,routes):
        import numpy as np
        keys=("eta","theta","etat","thet","u","p","nu","tau","w","z","r","ut","pt","g","dl","d")
        return dict(pickup_routes=routes[0],delivery_routes=routes[1],
                    arc_auxiliaries="source_equalities",**{k:(np.rint(a[k]).astype(int) if k in ("eta","theta","etat","thet","dl") else a[k]).tolist() for k in keys})


    def commuter_trace(b,x):
        import numpy as np
        routes=[]
        for first,last in (b["nodes"][:2],b["nodes"][2:]):
            legs=[]
            for k in range(b["K"]):
                row=[];seen={first};cur=first
                while cur!=last:
                    take=np.flatnonzero((b["j"]==cur)&(x[k]>.5))
                    if len(take)!=1:raise ValueError("Missing route successor")
                    cur=int(b["i"][take[0]])
                    if cur in seen:raise ValueError("Cycle on vehicle path")
                    seen.add(cur)
                    if cur!=last:row.append(cur)
                legs.append(row)
            routes.append(legs)
        return routes


    def commuter_unpack(b,sol):
        import numpy as np
        d=sol.get("decision_values",sol.get("variables"))
        n,K,V,A=b["n"],b["K"],b["V"],b["A"]
        if d is not None:
            a={}
            for k,name in (("eta","eta"),("theta","the")):
                a[k]=np.asarray([[d[f"{name}_{i}_{q}"] for i in range(1,n+1)] for q in range(K)],float)
            for k in ("u","p","nu","g","dl","d"):
                a[k]=np.asarray([[d[f"{k}_{i}_{q}"] for i in range(V)] for q in range(K)],float)
            for k in ("tau","w","etat","thet"):a[k]=np.asarray([d[f"{k}_{j}"] for j in range(K)],float)
            for k in ("r","z","ut","pt"):a[k]=np.asarray([d[f"{k}_{j}"] for j in range(1,1+(2*n if k in ("ut","pt") else n))],float)
            arcs=list(zip(b["j"],b["i"]))
            for k in ("x","s","st","sig","sigp"):
                pairs=[arcs[i] for i in b["E"]] if k in ("sig","sigp") else arcs
                a[k]=np.asarray([[d[f"{k}_{i}_{j}_{q}"] for i,j in pairs] for q in range(K)],float)
            return a,commuter_trace(b,a["x"])
        policy=sol["transfer_plan"]
        if policy.get("arc_auxiliaries")!="source_equalities":raise ValueError("Missing exact original arc reconstruction")
        routes=[policy["pickup_routes"],policy["delivery_routes"]]
        if any(len(r)!=K for r in routes):raise ValueError("Incorrect vehicle route axis")
        a={k:np.asarray(policy[k],float) for k in ("eta","theta","etat","thet","u","p","nu","tau","w","z","r","ut","pt","g","dl","d")}
        a["x"]=np.zeros((K,A))
        for h,(first,last) in enumerate((b["nodes"][:2],b["nodes"][2:])):
            for k,row in enumerate(routes[h]):
                for i,j in zip([first,*row],[*row,last]):a["x"][k,b["ar"][i,j]]=1
        return commuter_complete(b,a),routes


    def commuter_check(data,sol):
        import math
        try:
            b=commuter_axes(data);a,rr=commuter_unpack(b,sol);report=commuter_audit(b,a,rr)
            obj=float(sol.get("objective_value",sol.get("objective")))
            if not math.isfinite(obj):raise ValueError("Nonfinite objective")
            report["objective_error"]=abs(report["objective_recomputed"]-obj)
            report["passed"]=report["passed"] and report["objective_error"]<=1e-5
            if report["passed"] and b["n"]>=70:
                import numpy as np
                alt_routes=(commuter_independent_leg(b,0)[0],commuter_independent_leg(b,1)[0])
                alt=commuter_point(b,alt_routes,True)
                if commuter_audit(b,alt,alt_routes)["passed"]:
                    report["nonconstant_variables"]=sum(int(np.count_nonzero(abs(alt[k]-a[k])>1e-6)) for k in a)
            return report
        except (KeyError,ValueError,IndexError,TypeError) as exc:
            return dict(passed=False,method="original_interchange_route_state_and_arc_equations",error=str(exc))


    def commuter_probe(data,limit=3600,calibrate=None):
        import gurobipy as gp,numpy as np,os,time,copy
        begin=time.monotonic();limit=min(3600.,limit);deadline=min(begin+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")));mem=memory_settings()
        def native(b,env,rr,bound,reference=False):
            return commuter_projected_run(b,env,rr,bound,deadline,limit,mem,reference)
        b=commuter_axes(data)
        r0,b0=commuter_independent_leg(b,0);r1,b1=commuter_independent_leg(b,1);rr=(r0,r1);bound=b0+b1
        audit={}
        with gp.Env(empty=True) as env:
            env.setParam("Threads",1);env.setParam("LogToConsole",0);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
            if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
            env.start()
            if calibrate is not None:
                initial,legs,reference,_,md=native(b,env,rr,bound,True)
                source_values={f"r_{i}":float(initial["r"][i-1]) for i in range(1,b["n"]+1)}
                source_values.update({f"u_{i}_{k}":float(initial["u"][k,i]) for i in range(1,2*b["n"]+1) for k in range(b["K"])})
                data=commuter_copy_for_calibration(data)
                summary=calibrate(data,{},source_values)
                b=commuter_axes(data);checked=commuter_audit(b,initial,legs)
                if not checked["passed"]:raise ValueError("Initially solved reference does not satisfy the calibrated windows")
                audit.update(reference_objective=reference,reference_solver=md,calibration=summary,witness_feasible=True,
                             transfer_plan=commuter_encode(initial,legs),validation_against_final_model=checked)
                del initial
            a,legs,obj,lower,meta=native(b,env,rr,bound)
        alternate=commuter_point(b,rr,True)
        alternate_check=commuter_audit(b,alternate,rr)
        if not alternate_check["passed"]:raise ValueError(("Alternative assignment",alternate_check))
        different={k:int(np.count_nonzero(abs(a[k]-other)>1e-6)) for k,other in alternate.items()}
        sol=dict(status="optimal" if meta["raw_status"]==2 and (obj==lower if meta["strict_reference_run"] else abs(obj-lower)<=1e-5) else "feasible_not_proven_optimal",objective_value=obj,best_bound=lower,mip_gap=max(0,obj-lower)/max(1,abs(obj)),transfer_plan=commuter_encode(a,legs),solver_metadata=meta,
                 optimality_certificate=dict(route_lower_bound=bound,method=("Directed assignment on all passengers with interchangeable start/end copies prices travel at the least expensive vehicle's rate. For each vehicle the price increment along its route is at least its shortest increment through a representative passenger; a rectangular assignment chooses distinct representatives. The full two-leg routing and transfer MIP supplies any stronger global bound.")),
                 nonconstant_source_coordinates=dict(two_feasible_assignments_differ=sum(different.values()),by_family=different))
        sol["validation"]=commuter_check(data,sol)
        if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
        return data,sol,audit


    def tune(model):
        model.Params.MIPGap = 0
        model.Params.MIPGapAbs = 0
        model.Params.NodefileStart = .25
        model.Params.Method = 1
        model.Params.Cuts = 1


    def search_to_deadline(model, callback, deadline, gp):
        """Continue the same complete MILP with lower-memory settings after an early stop."""
        import time
        import numpy as np

        stages = []
        best = None
        best_bound = None
        while time.monotonic() < deadline:
            started = time.monotonic()
            assigned = max(0.0, deadline - started)
            model.Params.TimeLimit = assigned
            model.optimize(callback)
            finished = time.monotonic()
            stages.append(dict(status=int(model.Status), started_monotonic=started,
                               completed_monotonic=finished, time_limit_seconds=assigned,
                               native_seconds=float(model.Runtime), nodes=float(model.NodeCount),
                               solution_count=int(model.SolCount)))
            if model.SolCount and (best is None or model.ObjVal < best[0]):
                best = (float(model.ObjVal), np.asarray(model.getAttr("X")), int(model.SolCount))
            if model.Status not in (gp.GRB.INF_OR_UNBD, gp.GRB.UNBOUNDED, gp.GRB.NUMERIC):
                bound = float(model.ObjBound)
                if np.isfinite(bound):
                    best_bound = bound if best_bound is None else max(best_bound, bound)
            if (model.Status == gp.GRB.OPTIMAL and best is not None and best[0] == best_bound
                    or finished >= deadline - 0.05 and model.Status == gp.GRB.TIME_LIMIT):
                break
            if finished >= deadline:
                break
            if model.Status == gp.GRB.INFEASIBLE:
                raise ValueError("The complete solver contradicted a verified feasible start")

            model.reset()
            attempt = len(stages)
            if best is not None:
                model.setAttr("Start", best[1])
            model.Params.Cuts = 0
            model.Params.NumericFocus = min(attempt, 3)
            model.Params.NodefileStart = .05
            model.Params.MIPFocus = attempt % 4
            model.Params.Seed = 1 + attempt
            model.Params.Method = int(attempt % 2 == 0)
        if not stages or best is None or best_bound is None:
            raise ValueError(("Native search failed to provide an incumbent and a finite bound", stages))
        return best, best_bound, stages

    def solve(data):
        if data.get("commuter_stop_population"):return commuter_probe(data)[1]
        """
        Solve the DARPi instance.

        Parameters
        ----------
        data : dict
            JSON instance data.

        Returns
        -------
        dict
            Dictionary with status, objective_value, solve_time, routes,
            transfers, and passenger_info.
        """
        validate_model_data(data)
        wall_start = time_module.time()

        # ================================================================
        # 1.  PARSE INSTANCE DATA
        # ================================================================
        inst = data["instances"][0]
        params = inst["parameters"]

        n = params["n"]                                    # number of requests
        K_num = params["K"]                                # number of vehicles
        Q_cap = params["Q_k"]                              # Q_k (uniform here)
        T_max = params["T_k"]                              # T_k max trip duration
        L_ride = params["L"]                               # L  max ride time
        beta_svc = params["beta"]                          # beta  per-pax svc
        alpha_fix = params["alpha"]                        # alpha fixed setup

        # Load-impact / perceived-time parameters
        gamma_raw = params["gamma"]
        mcf = params["rho_crowding_factor"]
        gamma = gamma_raw  # Fixed model uses gamma directly.
        rho = params['rho']  # rho_crowding_factor does not define this threshold.

        requests = params["passenger_requests"]
        dist_mat = params["t_ij"]
        node_list = params["node_list"]
        vehicles = list(range(K_num))                       # K = {0 .. K_num-1}

        # ================================================================
        # 2.  NODE INDEXING  (model nodes 0 ... 2n+3)
        # ================================================================
        #   o1 = 0               depot start   (trip-1 origin)
        #   1  ... n             pickup nodes  P
        #   n+1 ... 2n           delivery nodes D  (delivery of i -> i+n)
        #   o2 = 2n+1            interchange arrival   (trip-1 terminus)
        #   o3 = 2n+2            interchange departure (trip-2 origin)
        #   o4 = 2n+3            depot return   (trip-2 terminus)

        o1 = 0
        P = list(range(1, n + 1))
        D = list(range(n + 1, 2 * n + 1))
        o2 = 2 * n + 1
        o3 = 2 * n + 2
        o4 = 2 * n + 3
        V = list(range(2 * n + 4))
        PD = P + D
        P_set = set(P)
        D_set = set(D)
        PD_set = set(PD)

        # ================================================================
        # 3.  PHYSICAL-NODE MAPPING  ->  distance-matrix index
        # ================================================================
        depot_phys = 0
        ic_phys = None
        for nd in node_list:
            if nd["type"] == "depot":
                depot_phys = nd["id"]
            elif nd["type"] == "interchange":
                ic_phys = nd["id"]
        if ic_phys is None:
            ic_phys = len(dist_mat) - 1          # last row by convention

        phys = {}
        phys[o1] = depot_phys
        for i in range(1, 2 * n + 1):
            phys[i] = i                           # pickups / deliveries 1-to-1
        phys[o2] = ic_phys
        phys[o3] = ic_phys
        phys[o4] = depot_phys

        coord_map = {nd["id"]: nd["coordinates"] for nd in node_list}

        def _dist(mi, mj):
            """Distance / travel-time between two model nodes."""
            pi, pj = phys[mi], phys[mj]
            if pi < len(dist_mat) and pj < len(dist_mat[pi]):
                return dist_mat[pi][pj]
            if pi in coord_map and pj in coord_map:
                return math.hypot(coord_map[pi][0] - coord_map[pj][0],
                                  coord_map[pi][1] - coord_map[pj][1])
            return 0.0

        # Pre-compute travel-time  t_{ij}  and arc-cost  c_{ij}
        tt = {}
        cc = {}
        for i in V:
            for j in V:
                if i != j:
                    d_val = _dist(i, j)
                    tt[i, j] = d_val
                    cc[i, j] = d_val

        # ================================================================
        # 4.  TIME WINDOWS  &  DEMANDS
        # ================================================================
        # All node windows are required; no synthetic global horizon.

        e = {}          # earliest service time
        ell = {}        # latest  service time

        for node in (o1,o2,o3,o4):
            e[node], ell[node] = params['virtual_node_time_windows'][str(node)]

        for idx, req in enumerate(requests):
            pi = idx + 1
            di = idx + 1 + n
            e[pi] = req["e_i_pickup"]
            ell[pi] = req["l_i_pickup"]
            e[di] = req["e_i_delivery"]
            ell[di] = req["l_i_delivery"]

        # Demand q (positive for both pickup and delivery; sign handled
        # by constraint structure)
        q = {i: 0 for i in V}
        for idx, req in enumerate(requests):
            q[idx + 1] = req["q_i"]
            q[idx + 1 + n] = req["q_i"]

        # ================================================================
        # 5.  ARC SET  A
        # ================================================================
        # Trip 1 arcs:  {o1} U P  ->  P U {o2}   (no self-loops)
        # Trip 2 arcs:  {o3} U D  ->  D U {o4}   (no self-loops)
        A = [tuple(a) for a in params['A']]

        arcs_out = {i: [] for i in V}
        arcs_in = {i: [] for i in V}
        for (i, j) in A:
            arcs_out[i].append((i, j))
            arcs_in[j].append((i, j))

        # Arcs whose destination is in P U D  (for sigma linearisation)
        A_into_PD = [(i, j) for (i, j) in A if j in PD_set]

        BM = params['M']  # Explicit model parameter, never an invented horizon.

        # ================================================================
        # 6.  BUILD GUROBI MODEL
        # ================================================================
        mdl = gp.Model("DARPi")
        mdl.Params.TimeLimit = 3600
        mdl.Params.Threads = 2
        mdl.Params.OutputFlag = 1

        # ---- decision variables -----------------------------------------

        # x_{ij}^k  binary routing variable
        x = {(i, j, k): mdl.addVar(vtype=GRB.BINARY, name=f"x_{i}_{j}_{k}")
             for (i, j) in A for k in vehicles}

        # eta_i^k, theta_i^k  transfer indicators
        eta_v = {(i, k): mdl.addVar(vtype=GRB.BINARY, name=f"eta_{i}_{k}")
                 for i in P for k in vehicles}
        theta_v = {(i, k): mdl.addVar(vtype=GRB.BINARY, name=f"the_{i}_{k}")
                   for i in P for k in vehicles}

        # tilde-eta^k, tilde-theta^k  integer transfer-batch indicators
        eta_t = {k: mdl.addVar(vtype=GRB.BINARY, lb=0, ub=1,
                               name=f"etat_{k}") for k in vehicles}
        theta_t = {k: mdl.addVar(vtype=GRB.BINARY, lb=0, ub=1,
                                 name=f"thet_{k}") for k in vehicles}

        # u_i^k  actual arrival time
        u = {(i, k): mdl.addVar(lb=max(0,e[i]), ub=ell[i], name=f"u_{i}_{k}")
             for i in V for k in vehicles}

        # p_i^k  perceived arrival time
        pv = {(i, k): mdl.addVar(lb=0, name=f"p_{i}_{k}")
              for i in V for k in vehicles}

        # nu_i^k  vehicle load at node i
        nu = {(i, k): mdl.addVar(lb=0, ub=Q_cap, name=f"nu_{i}_{k}")
              for i in V for k in vehicles}

        # tau^k, w^k  interchange timing
        tau_v = {k: mdl.addVar(lb=0, name=f"tau_{k}")
                 for k in vehicles}
        w_v = {k: mdl.addVar(lb=0, name=f"w_{k}")
               for k in vehicles}

        # z_i  time request i becomes available at interchange
        z_v = {i: mdl.addVar(lb=0, name=f"z_{i}") for i in P}

        # r_i  ride time for request i
        r_v = {i: mdl.addVar(lb=0, name=f"r_{i}") for i in P}

        # u_tilde_i, p_tilde_i  vehicle-independent times at P U D
        ut = {i: mdl.addVar(lb=0, name=f"ut_{i}") for i in PD}
        pt = {i: mdl.addVar(lb=0, name=f"pt_{i}") for i in PD}

        # sigma_{ji}^k  linearisation helper for u_tilde
        sig = {(j, i, k): mdl.addVar(lb=-BM, ub=BM, name=f"sig_{j}_{i}_{k}")
               for (j, i) in A_into_PD for k in vehicles}

        # Actual-time and perceived-time links use separate sigma families.
        sig_p = {(j,i,k):mdl.addVar(lb=-BM,ub=BM,name=f'sigp_{j}_{i}_{k}') for j,i in A_into_PD for k in vehicles}

        # s_{ij}^k  load-propagation helper
        sv = {(i, j, k): mdl.addVar(lb=-BM, ub=BM, name=f"s_{i}_{j}_{k}")
              for (i, j) in A for k in vehicles}

        # s_tilde_{ij}^k  perceived-time propagation helper
        stv = {(i, j, k): mdl.addVar(lb=-BM, ub=BM, name=f"st_{i}_{j}_{k}")
               for (i, j) in A for k in vehicles}

        # g_i^k  excess load above crowding threshold
        gv = {(i, k): mdl.addVar(lb=0, name=f"g_{i}_{k}")
              for i in V for k in vehicles}

        # delta_i^k  crowding binary indicator
        dlt = {(i, k): mdl.addVar(vtype=GRB.BINARY, name=f"dl_{i}_{k}")
               for i in V for k in vehicles}

        # d_i^k  travel-time delay factor (>= 1)
        dv = {(i, k): mdl.addVar(lb=1.0, name=f"d_{i}_{k}")
              for i in V for k in vehicles}

        mdl.update()

        # ---- objective --------------------------------------------------
        # min  sum_k  sum_{(i,j) in A}  c_{ij}^k * x_{ij}^k
        mdl.setObjective(
            gp.quicksum(params['c_ijk'][str(k)][str(i)][str(j)] * x[i, j, k]
                        for (i, j) in A for k in vehicles),
            GRB.MINIMIZE)

        # ================================================================
        # 7.  CONSTRAINTS
        # ================================================================

        # -- C1  Service: each P U D node visited exactly once ------------
        # sum_k  sum_{j:(i,j) in A}  x_{ij}^k = 1   for all i in P U D
        for h in PD:
            mdl.addConstr(
                gp.quicksum(x[a[0], a[1], k]
                            for a in arcs_out[h] for k in vehicles) == 1,
                f"C1_{h}")

        # -- C2  Vehicle capacity -----------------------------------------
        # sum_{i in P} sum_{j:(i,j) in A} q_i * x_{ij}^k <= Q_k   for all k
        # sum_{i in D} sum_{j:(i,j) in A} q_i * x_{ij}^k <= Q_k   for all k
        for k in vehicles:
            mdl.addConstr(
                gp.quicksum(q[i] * x[a[0], a[1], k]
                            for i in P for a in arcs_out[i]) <= Q_cap,
                f"C2P_{k}")
            mdl.addConstr(
                gp.quicksum(q[i] * x[a[0], a[1], k]
                            for i in D for a in arcs_out[i]) <= Q_cap,
                f"C2D_{k}")

        # -- C3  Depot / interchange flow + flow conservation -------------
        for k in vehicles:
            mdl.addConstr(
                gp.quicksum(x[a[0], a[1], k] for a in arcs_out[o1]) == 1,
                f"C3_o1out_{k}")
            mdl.addConstr(
                gp.quicksum(x[a[0], a[1], k] for a in arcs_out[o3]) == 1,
                f"C3_o3out_{k}")
            mdl.addConstr(
                gp.quicksum(x[a[0], a[1], k] for a in arcs_in[o2]) == 1,
                f"C3_o2in_{k}")
            mdl.addConstr(
                gp.quicksum(x[a[0], a[1], k] for a in arcs_in[o4]) == 1,
                f"C3_o4in_{k}")

        for h in PD:
            for k in vehicles:
                mdl.addConstr(
                    gp.quicksum(x[a[0], a[1], k] for a in arcs_in[h])
                    == gp.quicksum(x[a[0], a[1], k] for a in arcs_out[h]),
                    f"C3_flow_{h}_{k}")

        # -- C4  Time propagation  (Big-M subtour elimination) + windows --
        # u_j^k >= u_i^k + t_{ij} - M*(1 - x_{ij}^k)
        for (i, j) in A:
            for k in vehicles:
                mdl.addConstr(
                    u[j, k] >= u[i, k] + tt[i, j] - BM * (1 - x[i, j, k]),
                    f"C4_{i}_{j}_{k}")

        # Time-window bounds enforced via variable bounds  (e <= u <= ell)

        # Tightening (lower bound)
        # u_i^k >= e_i + sum_{j:(j,i) in A} max{0, e_j+t_{ji}-e_i} * x_{ji}^k
        for i in PD:
            for k in vehicles:
                tgt = gp.quicksum(
                    max(0.0, e[arc[0]] + tt[arc[1], arc[0]] - e[i])
                    * x[arc[0], arc[1], k]
                    for arc in arcs_in[i])
                mdl.addConstr(u[i, k] >= e[i] + tgt, f"C4tL_{i}_{k}")

        # Tightening (upper bound)
        # u_i^k <= l_i + sum_{j:(i,j) in A} max{0, l_i+t_{ij}-l_j} * x_{ij}^k
        for i in PD:
            for k in vehicles:
                tgt = gp.quicksum(
                    max(0.0, ell[i] + tt[arc[0], arc[1]] - ell[arc[1]])
                    * x[arc[0], arc[1], k]
                    for arc in arcs_out[i])
                mdl.addConstr(u[i, k] <= ell[i] + tgt, f"C4tU_{i}_{k}")

        # -- C5  Interchange / transfer logic -----------------------------

        # C5a: eta - theta definition
        # eta_i^k - theta_i^k = sum_{j in P U {o2}: j!=i} x_{ij}^k
        #                      - sum_{j in D U {o4}: j!=i+n} x_{i+n,j}^k
        for ip in P:
            id_ = ip + n
            for k in vehicles:
                mdl.addConstr(
                    eta_v[ip, k] - theta_v[ip, k]
                    == gp.quicksum(x[a[0], a[1], k] for a in arcs_out[ip])
                     - gp.quicksum(x[a[0], a[1], k] for a in arcs_out[id_]),
                    f"C5a_{ip}_{k}")

        # C5b: mutual exclusion   eta_i^k + theta_i^k <= 1
        for ip in P:
            for k in vehicles:
                mdl.addConstr(
                    eta_v[ip, k] + theta_v[ip, k] <= 1,
                    f"C5b_{ip}_{k}")

        # C5c-d: eta_tilde bounds
        # (1/M) * sum eta_i^k  <=  eta_tilde^k  <=  sum eta_i^k
        for k in vehicles:
            sum_eta = gp.quicksum(eta_v[i, k] for i in P)
            mdl.addConstr((1.0 / BM) * sum_eta <= eta_t[k], f"C5c_{k}")
            mdl.addConstr(eta_t[k] <= sum_eta,               f"C5d_{k}")

        # C5e-f: theta_tilde bounds
        for k in vehicles:
            sum_the = gp.quicksum(theta_v[i, k] for i in P)
            mdl.addConstr((1.0 / BM) * sum_the <= theta_t[k], f"C5e_{k}")
            mdl.addConstr(theta_t[k] <= sum_the,               f"C5f_{k}")

        # C5g: tau^k = u_{o2}^k + alpha*eta_tilde^k + beta*sum q_i*eta_i^k
        for k in vehicles:
            mdl.addConstr(
                tau_v[k] == u[o2, k]
                + alpha_fix * eta_t[k]
                + beta_svc * gp.quicksum(q[i] * eta_v[i, k] for i in P),
                f"C5g_{k}")

        # C5h: w^k >= tau^k
        for k in vehicles:
            mdl.addConstr(w_v[k] >= tau_v[k], f"C5h_{k}")

        # C5i: u_{o3}^k = w^k + alpha*theta_tilde^k + beta*sum q_i*theta_i^k
        for k in vehicles:
            mdl.addConstr(
                u[o3, k] == w_v[k]
                + alpha_fix * theta_t[k]
                + beta_svc * gp.quicksum(q[i] * theta_v[i, k] for i in P),
                f"C5i_{k}")

        # C5j: w^k >= z_i - M*(1 - theta_i^k)     for all i in P, k
        for i in P:
            for k in vehicles:
                mdl.addConstr(
                    w_v[k] >= z_v[i] - BM * (1 - theta_v[i, k]),
                    f"C5j_{i}_{k}")

        # C5k: z_i >= tau^k - M*(1 - eta_i^k)     for all i in P, k
        for i in P:
            for k in vehicles:
                mdl.addConstr(
                    z_v[i] >= tau_v[k] - BM * (1 - eta_v[i, k]),
                    f"C5k_{i}_{k}")

        # C5l-m: route duration per trip
        # u_{o2}^k - u_{o1}^k <= T_k
        # u_{o4}^k - u_{o3}^k <= T_k
        for k in vehicles:
            mdl.addConstr(u[o2, k] - u[o1, k] <= T_max, f"C5l_{k}")
            mdl.addConstr(u[o4, k] - u[o3, k] <= T_max, f"C5m_{k}")

        # -- C6  Ride-time constraints + u_tilde linearisation ------------

        # C6a: r_i <= L   for all i in P
        for i in P:
            mdl.addConstr(r_v[i] <= L_ride, f"C6a_{i}")

        # C6b: u_tilde_i + sigma_{ji}^k = u_i^k
        for (ja, ia) in A_into_PD:
            for k in vehicles:
                mdl.addConstr(
                    ut[ia] + sig[ja, ia, k] == u[ia, k],
                    f"C6b_{ja}_{ia}_{k}")

        # C6c-d: sigma bounds
        # sigma_{ji}^k <=  M*(1 - x_{ji}^k)
        # sigma_{ji}^k >= -M*(1 - x_{ji}^k)
        for (ja, ia) in A_into_PD:
            for k in vehicles:
                mdl.addConstr(
                    sig[ja, ia, k] <= BM * (1 - x[ja, ia, k]),
                    f"C6c_{ja}_{ia}_{k}")
                mdl.addConstr(
                    sig[ja, ia, k] >= -BM * (1 - x[ja, ia, k]),
                    f"C6d_{ja}_{ia}_{k}")

        # C6e: r_i = u_tilde_{i+n} - u_tilde_i    for all i in P
        for i in P:
            pass  # source p10 replaces actual ride definition with perceived definition(41)

        # -- C7  Load balance ---------------------------------------------

        # C7a: nu_{o1}^k = 0   (empty at depot start)
        for k in vehicles:
            mdl.addConstr(nu[o1, k] == 0, f"C7a_{k}")

        # C7b: nu_{o3}^k = sum_{i in D} sum_{j:(i,j) in A} q_i * x_{ij}^k
        for k in vehicles:
            mdl.addConstr(
                nu[o3, k] == gp.quicksum(
                    q[i] * x[a[0], a[1], k]
                    for i in D for a in arcs_out[i]),
                f"C7b_{k}")

        # C7c: nu_j^k + s_{ij}^k = nu_i^k + q_j   for (i,j): i in P U {o1}
        for (i, j) in A:
            if i in P_set or i == o1:
                for k in vehicles:
                    mdl.addConstr(
                        nu[j, k] + sv[i, j, k] == nu[i, k] + q[j],
                        f"C7c_{i}_{j}_{k}")

        # C7d: nu_j^k + s_{ij}^k = nu_i^k - q_j   for (i,j): i in D U {o3}
        for (i, j) in A:
            if i in D_set or i == o3:
                for k in vehicles:
                    mdl.addConstr(
                        nu[j, k] + sv[i, j, k] == nu[i, k] - q[j],
                        f"C7d_{i}_{j}_{k}")

        # C7e-f: s bounds
        for (i, j) in A:
            for k in vehicles:
                mdl.addConstr(
                    sv[i, j, k] <= BM * (1 - x[i, j, k]), f"C7e_{i}_{j}_{k}")
                mdl.addConstr(
                    sv[i, j, k] >= -BM * (1 - x[i, j, k]), f"C7f_{i}_{j}_{k}")

        # (C7g: 0 <= nu <= Q_k enforced via variable bounds)

        # -- C8  Load-impact factor linearisation -------------------------
        for i in V:
            for k in vehicles:
                # g_i^k >= nu_i^k - rho*Q_k
                mdl.addConstr(
                    gv[i, k] >= nu[i, k] - rho * Q_cap, f"C8a_{i}_{k}")
                # g_i^k >= 0  (already in variable lb)
                # g_i^k <= nu_i^k - rho*Q_k + M*delta_i^k
                mdl.addConstr(
                    gv[i, k] <= nu[i, k] - rho * Q_cap + BM * dlt[i, k],
                    f"C8b_{i}_{k}")
                # g_i^k <= M*(1 - delta_i^k)
                mdl.addConstr(
                    gv[i, k] <= BM * (1 - dlt[i, k]), f"C8c_{i}_{k}")
                # d_i^k = 1 + gamma * g_i^k
                mdl.addConstr(
                    dv[i, k] == 1 + gamma * gv[i, k], f"C8d_{i}_{k}")

        # -- C9  Perceived-time propagation -------------------------------

        # C9a: p_j^k + s_tilde_{ij}^k = u_j^k + (p_i^k - u_i^k)
        #                                + t_{ij}*d_i^k - t_{ij}
        for (i, j) in A:
            for k in vehicles:
                mdl.addConstr(
                    pv[j, k] + stv[i, j, k]
                    == u[j, k] + pv[i, k] - u[i, k]
                       + tt[i, j] * dv[i, k] - tt[i, j],
                    f"C9a_{i}_{j}_{k}")

        # C9b-c: s_tilde bounds
        for (i, j) in A:
            for k in vehicles:
                mdl.addConstr(
                    stv[i, j, k] <= BM * (1 - x[i, j, k]),
                    f"C9b_{i}_{j}_{k}")
                mdl.addConstr(
                    stv[i, j, k] >= -BM * (1 - x[i, j, k]),
                    f"C9c_{i}_{j}_{k}")

        # C9d: p_{o3}^k = u_{o3}^k + (p_{o2}^k - u_{o2}^k)
        for k in vehicles:
            mdl.addConstr(
                pv[o3, k] == u[o3, k] + pv[o2, k] - u[o2, k],
                f"C9d_{k}")

        # C9e: p_tilde_i + sigma_p_{ji}^k = p_i^k  (separate sigma for p_tilde)
        for (ja, ia) in A_into_PD:
            for k in vehicles:
                mdl.addConstr(
                    pt[ia] + sig_p[ja, ia, k] == pv[ia, k],
                    f"C9e_{ja}_{ia}_{k}")

        # C9e sigma_p bounds
        for (ja, ia) in A_into_PD:
            for k in vehicles:
                mdl.addConstr(
                    sig_p[ja, ia, k] <= BM * (1 - x[ja, ia, k]),
                    f"C9ec_{ja}_{ia}_{k}")
                mdl.addConstr(
                    sig_p[ja, ia, k] >= -BM * (1 - x[ja, ia, k]),
                    f"C9ed_{ja}_{ia}_{k}")

        # C9f: r_i = p_tilde_{i+n} - p_tilde_i   for all i in P
        for i in P:
            mdl.addConstr(r_v[i] == pt[i + n] - pt[i], f"C9f_{i}")

        # ================================================================
        # 8.  SOLVE
        # ================================================================
        for k in vehicles:mdl.addConstr(pv[o1,k]==u[o1,k],name=f'perceived_initial_{k}')
        _warm_start(mdl,params,x,eta_v,theta_v,P,D,o1,o2,o3,o4)
        mdl.Params.FeasibilityTol=1e-8;mdl.Params.IntFeasTol=1e-9
        checked_optimize(mdl)

        solve_time = time_module.time() - wall_start

        # ================================================================
        # 9.  EXTRACT  RESULTS
        # ================================================================
        def _label(nd):
            if nd == o1:
                return "depot_start(o1)"
            if nd == o2:
                return "interchange_in(o2)"
            if nd == o3:
                return "interchange_out(o3)"
            if nd == o4:
                return "depot_end(o4)"
            if nd in P_set:
                return f"P{nd}"
            if nd in D_set:
                return f"D{nd - n}"
            return str(nd)

        result = {
            "status": "UNKNOWN",
            "objective_value": None,
            "solve_time": round(solve_time, 3),
        }

        has_sol = (mdl.status == GRB.OPTIMAL
                   or (mdl.status in (GRB.TIME_LIMIT,
                                      GRB.SOLUTION_LIMIT,
                                      GRB.SUBOPTIMAL)
                       and mdl.SolCount > 0))

        if mdl.status == GRB.OPTIMAL:
            result["status"] = "OPTIMAL"
        elif mdl.status == GRB.INFEASIBLE:
            result["status"] = "INFEASIBLE"
            try:
                mdl.computeIIS()
                result["iis_constraints"] = [
                    c.ConstrName for c in mdl.getConstrs() if c.IISConstr
                ][:30]
            except Exception:
                pass
            return result
        elif mdl.status == GRB.TIME_LIMIT:
            result["status"] = "TIME_LIMIT"
            if not has_sol:
                result["note"] = "No feasible solution found within time limit"
                return result
            result["best_bound"] = mdl.ObjBound
            result["gap"] = mdl.MIPGap
        elif mdl.status == GRB.SUBOPTIMAL:
            result["status"] = "SUBOPTIMAL"
        else:
            result["status"] = f"GUROBI_STATUS_{mdl.status}"
            if not has_sol:
                return result

        # ---- extract solution values ------------------------------------
        if has_sol:
            result["objective_value"] = round(mdl.ObjVal, 4)

            # --- routes --------------------------------------------------
            routes = []
            for k in vehicles:
                def _trace(start_nd, end_nd, veh=k):
                    """Trace route of vehicle *veh* from start_nd to end_nd."""
                    path = [start_nd]
                    cur = start_nd
                    visited = set()
                    while cur != end_nd and cur not in visited:
                        visited.add(cur)
                        nxt = None
                        for a in arcs_out[cur]:
                            if x[a[0], a[1], veh].X > 0.5:
                                nxt = a[1]
                                break
                        if nxt is None:
                            break
                        path.append(nxt)
                        cur = nxt
                    return path

                t1 = _trace(o1, o2)
                t2 = _trace(o3, o4)

                routes.append({
                    "vehicle": k,
                    "trip1": {
                        "nodes": [_label(nd) for nd in t1],
                        "times": [round(u[nd, k].X, 2) for nd in t1],
                    },
                    "trip2": {
                        "nodes": [_label(nd) for nd in t2],
                        "times": [round(u[nd, k].X, 2) for nd in t2],
                    },
                })
            result["routes"] = routes

            # --- transfers -----------------------------------------------
            transfers = []
            for i in P:
                for k in vehicles:
                    if eta_v[i, k].X > 0.5:
                        transfers.append({
                            "request": i,
                            "type": "drop_at_interchange",
                            "vehicle": k,
                            "z_time": round(z_v[i].X, 2),
                        })
                    if theta_v[i, k].X > 0.5:
                        transfers.append({
                            "request": i,
                            "type": "pick_from_interchange",
                            "vehicle": k,
                            "w_time": round(w_v[k].X, 2),
                        })
            result["transfers"] = transfers

            # --- passenger info ------------------------------------------
            passengers = []
            for i in P:
                passengers.append({
                    "request": i,
                    "ride_time": round(r_v[i].X, 2),
                    "pickup_time": round(ut[i].X, 2),
                    "delivery_time": round(ut[i + n].X, 2),
                })
            result["passenger_info"] = passengers

            # --- active arcs (compact) -----------------------------------
            active_arcs = {}
            for (i, j) in A:
                for k in vehicles:
                    if x[i, j, k].X > 0.5:
                        active_arcs[f"{_label(i)}->{_label(j)} (v{k})"] = 1
            result["active_arcs"] = active_arcs

        if mdl.SolCount:
            result['objective_value']=mdl.ObjVal
            result['best_bound']=mdl.ObjBound;result['mip_gap']=mdl.MIPGap
            result['decisions']={v.VarName:v.X for v in mdl.getVars()}
            result['validation'] = mdl._full_constraint_validation
            result['retained_business_audit']=_validate(mdl,params,x,u,pv,nu,ut,pt,r_v,tau_v,w_v,eta_v,theta_v,A,P,D,o1,o2,o3,o4,tt)
        return result

    def _warm_start(m,d,x,eta,theta,P,D,o1,o2,o3,o4):
        groups=[[] for _ in range(d['K'])];loads=[0]*d['K']
        for i in sorted(P,key=lambda i:d['passenger_requests'][i-1]['e_i_pickup']):
            k=min(range(d['K']),key=lambda k:loads[k]);groups[k].append(i);loads[k]+=d['passenger_requests'][i-1]['q_i']
        if any(not g for g in groups) or max(loads)>d['Q_k']:return
        for var in x.values():var.Start=0
        for k,g in enumerate(groups):
            for route in [[o1]+g+[o2],[o3]+[p+len(P) for p in g]+[o4]]:
                for i,j in zip(route,route[1:]):x[i,j,k].Start=1
            for i in P:eta[i,k].Start=0;theta[i,k].Start=0

    def _validate(m,d,x,u,pv,nu,ut,pt,r,tau,w,eta,theta,A,P,D,o1,o2,o3,o4,tt):
        residuals=[]
        for row in m.getConstrs():
            lhs=m.getRow(row).getValue();residuals.append(abs(lhs-row.RHS) if row.Sense=='=' else max(0,lhs-row.RHS) if row.Sense=='<' else max(0,row.RHS-lhs))
        for v in m.getVars():
            residuals.extend([max(0,v.LB-v.X),max(0,v.X-v.UB)])
            if v.VType in ('B','I'):residuals.append(abs(v.X-round(v.X)))
        failures=[];owners={};routes=[];cost=0.;physical_times={};perceived_times={}
        for k in range(d['K']):
            offset=0
            for start,end,pickup in [(o1,o2,True),(o3,o4,False)]:
                route=[start];cur=start;load=0 if pickup else sum(d['passenger_requests'][i-1]['q_i'] for i in P if any(x[a,b,k].X>.5 for a,b in A if a==i+len(P)))
                for _ in range(2*len(P)+4):
                    outgoing=[j for i,j in A if i==cur and x[i,j,k].X>.5]
                    if len(outgoing)!=1:failures.append('route_degree');break
                    nxt=outgoing[0];route.append(nxt);cost+=d['c_ijk'][str(k)][str(cur)][str(nxt)]
                    offset+=tt[cur,nxt]*d['gamma']*max(0,load-d['rho']*d['Q_k'])
                    if abs(pv[nxt,k].X-(u[nxt,k].X+offset))>1e-5:failures.append('perceived_time_recurrence')
                    if nxt in P+D:
                        owners[nxt]=k;physical_times[nxt]=u[nxt,k].X;perceived_times[nxt]=u[nxt,k].X+offset
                        req=nxt if pickup else nxt-len(P);load+=(1 if pickup else -1)*d['passenger_requests'][req-1]['q_i']
                    if load< -1e-5 or load>d['Q_k']+1e-5:failures.append('physical_capacity')
                    if abs(nu[nxt,k].X-load)>1e-5:failures.append('load_recurrence')
                    if nxt==end:break
                    cur=nxt
                if route[-1]!=end:failures.append('route_terminal')
                routes.append({'vehicle':k,'pickup_leg':pickup,'nodes':route})
        if sorted(owners)!=sorted(P+D):failures.append('request_coverage')
        for i in P:
            if i not in owners or i+len(P) not in owners:continue
            if physical_times[i+len(P)]<physical_times[i]-1e-5:failures.append('delivery_before_pickup')
            if owners[i]!=owners[i+len(P)]:
                k1,k2=owners[i],owners[i+len(P)]
                if eta[i,k1].X<.5 or theta[i,k2].X<.5 or w[k2].X<tau[k1].X-1e-5:failures.append('transfer_synchronization')
            perceived=perceived_times[i+len(P)]-perceived_times[i]
            if abs(perceived-r[i].X)>1e-5 or perceived>d['L']+1e-5:failures.append('perceived_ride_limit')
        error=abs(cost-m.ObjVal)
        return {'passed':max(residuals,default=0)<=1e-5 and not failures and error<=1e-5,'max_constraint_domain_violation':max(residuals,default=0),'objective_error':error,'business_failures':sorted(set(failures)),'routes':routes,'physical_times':physical_times,'perceived_times':perceived_times,'checked_rows':m.NumConstrs}



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/large_01.json': (
        'c-rk<TW{M&7Je_#|3K);0c3{vOZ!w{f!#%0pegbecnMl!Y{s&vQj`-nHQ=U6)@hyC=%SlmvfWLZCf&Aiy4WId;#`2;_x^~jCEHK=3wws7B#Lt=i9<C{%0m)y'
        'X3m`NJ7><ELk-3AufD=@rH1d#*PLam>NG39+X!5*UV4o?Pudc#!D_>S%cai4hwbf+&SyV&KKtq5@$=65-NU;V+Z&&9GjIR#t#^)<%BgX6dpR7}-o4YgdTamD'
        '=LcV2Y~TL!@adhyXO}yleAnLkv2){U`{SEO*LRL?ea_AN?u~cfar<&SP-xkG-zI8V-uxM-61XdoCO6jGKW())|Ju2--nnrlk_gf}>wAYcH;?}LptG^vx$)zR'
        'C!6i7|K^t6I`_*rzkI`0{<LJBch9W-=i#~df27By2m8DCx=s7Lk0WVI?Hk{<pWK~s%V&=5?|uxzlaha3ztB^&>Qvk&QE|ogT^o=$LB&&1BQ$rXdX0+(cRs)0'
        '-oCTHckS@w3kMe-xslxV#!u1bGcTTO2(#jgCs(>NfRK|Q#O+BSeV;vxhZES>9~@o(8O9wx|N3C>-r&#^gF|n8*B^KI^l5wN*3qB0U}$94!J+SxfnYc2<VNhm'
        '2M{!LzO#U~ytvjKczFL|=U*4x2sF$dd%}fBi-*s@0_f4_KITZyT$kJ>XVvNwJjiS3{uTfNZF;6Te0U$+lBl)w99*h%?OOl{GyS^$;nDhsz*zMEo(3@R=;q`0'
        '<E=peNxj<}mya%8C47hUQN1EqM>p0F@5FLp0^&J;`F?-*``%2wCa^j*MS8<U5ZwEiklo(C7#WEyn9$Y{<Lys3qXiRvOmnqtyLGDqJOw`dFQDiGjgr`iMMH`}'
        'Y{bveM^D?&FCE?7Ywv7=pC>emkvzWB`P<)LJoz#ble8uP+uvP}knHb%0)Mx+uMr})Hx9Nh$Le3cba?BB_ST(V&uIR{JQ2<9ok!r5{n_^RIv2M<Mtfr~a#`@y'
        '|6RF#BB@|F!@>90d!v#hCRrm&UHb5FXZLXPqxM%ssiYVPEVu6_y*wfBhZya>EA3~Oh?vWl=v4uFLAW^jVw*w*?%95JF<LSZJNI|5weM{oT)W?SuyORoZJO*z'
        '^GN6I&Cb1VBURE?KkYiTs<mu48g6}|AHAW)tv6bMRkZ`#YLeI)t)O0e*rOTP^@`IxCCr79dgtr?XP<QbvD<$B5pdkOy3<!H)tztHKE(IH@rlq<6vEqE7hqVa'
        'J7leoso&cQJS)^WtxTPpi5wF|93wI_rsM0aWy^QoYdKBu@uYqqy!iphh_;t8WUM%gZiR&F0U3V)8U2Mjh8S3Cj$c`{>kE$6@WO?c6nLVmQsmV`#l;#~6}w?q'
        '++cM;&`B`zInXV1(J0mt@A&NbP?0dk^1W8zSk;yvZlwc4-%1Ki`tfL?Zq>11gLW`;M@|>`txC}H9m>)kBpj#ah7ucffpKoN%#jSF%$+N9t7Wd~_$zLu52wsk'
        'on^aDdVw<5S+`#G&aMrBgm}2()Iw#O!zNAi16l&#JqNqk<IRJ;Fyq;~m|6^!*@uXxd-uRauwd?b^R(lKv#(*C_A(%d@yiXb?tqZY#gxi~h-#1k(Ev}mbEnSC'
        'asR!}^;4pa_Wei6#A=Cbgr9EqcV|#5`cL>zq+%a=f7|JYqHZeqd#CPz*_<jjqjTLgT;^o1yB3cn;^1IbT6&`uc(V&V0b#Ppb!RPMp(e#i!av}jYOo0HvLGal'
        'T6G#;0Q`D>)vd!c1A8d>lk5$j`XA<o`o=Jk>Yz+DOK8JxHXV@Y_k&+b()r{EqDB>Zh~?DPhFe)`HHK+K{)kFBeMy!Fugs+-SDhNTr@uN%wjoopHDiSA_be9!'
        '<5;d00fJT`-C9ew4w||*x~p{7_(Z!Y2+0m><&oq|Y~-61KaxHn?lqN?ZORkiUQ~yZPq+W(<jZX2%L2{5Fe&y$O17a-fPHy{>&q|S^_7Xmoyqw=!u}+DUm4;1'
        '%FFkCm5qH#quJLc74;1|>T45VUmM~3+ROKSjgfsM@=R*a)oIHb;sn^&NBF+}@_k=tjQjM?D4D;V?;Fwt*f&S`zBy^%&&W;V!lL3e1FHcUYOC%BM0tK7yY7~^'
        'r`>Z-HSA3K2*O}5Qu<jnH*6f8-ckU%cdNrxzLahqVJCV4rg#3Fz9?p?7uzV^9H;gcK6nB-d(i|okN#3l{l`dqi>82i)R%LrKThIUG>OWizf#<Nit?`((O=D}'
        '|2WA@(TzNh{#suB$JqXhZiRXD*Yo=S7#nC#{f+GC9&b?-4WQ%Pn8=C1EQTO&2py-q&%1>Q#USJjqvO=bc_E0!ASe@nP}B-iF$j5s={VI|UI=nA2zle_I3-VB'
        '2ud*sdT}dIbwgeVnR{~Lu65qLS*5owb!h67QAgBM9F^Wo1(4DSYbhO*N+-i>iZO8UEpln_?*6<J*mPB5*BXoDvXrVr7VPC^q`SZ9Sry+q3v4V{r|nAM`E(~R'
        '_n9<LDbfaKi}p|6NE=5ocqQ$|vc?P4HGx+|x}UBi{n9?As62ItN)&WHy<A06rj-!|jhE=rGKEeQ1>_p=mR3;&Lr7^Ib%ECh*6v`rd}=h4^z1rsq$z``wRE7>'
        'XtibDFexa!mgYthd6@zNyrvQB22b54(M4WO&!HK#b_Osg(efx~FpxQ9lQ+gE6>~*|LYiku;;Fc)(xmFVKzkgY=1Kx{q&YPdKCPIc@hYXP$*0xOHC~ZurbJqr'
        'kS5OrzfaGg0EQf1imYSI0Wtmrj6cLYl1MF0UQy_4GU9#|3j%LaGr&@i=(S2st1Gm13Hh`oO)T1t&nXfI=>@Eg#U8@3#0$!3j$z#++)>_Q$h5A&i6qe+Qwc1L'
        'rBZ!EqQ{zWE$yTduS<EHl-fkl_=hZC%>57sX`W%u^gvj<ChccPbX5^|l+&7N8jS#G)(zTisj)!4N<~tcH<esYYK*aeAmI;Nz6i|-frvM2yr|Ix(g9IMd=eHF'
        '<+~EE>9pTdxrKqmI8&hAM*+i)zw)sx2HSwK4Fm~*$Qnjm5Tg)rXOT`vz$>-18k$URTB^yLl=s4Zr_dfv8wsK*MTwec&&Se0EQ3LI;EWxFih}qmrkoJt5J{m0'
        'B&Rd!921;Clc`NXrp&AGR1pc+3@WRJuw#x-DwaoMIUttAV4E<yksy%}UC4+ZVk~0mGnQP?6$h+KonAInh7XRZ(uIkt<nUFb62a1FEDyxe7!74hmd6N%*h<Fy'
        '5aEy}TA|%sLAXakk%VM5G87RxIHe0YtO~*MXfzE(QW<nFMz#_x5@PEZb3&RzBzB0rNs+4Z)Lknem8!VFAbOqvK+lfVaY!YC<<VF!h$S=FUW{!eNFc-(G3JCA'
        'he+aKqV7xiy~q!K|1pA8<X!?=2_wZER*FdIhDxV{*ewGjbf9|)5(lw$jJY93;&>Gc<W)+J5P;o|!R{tt1u;_3Ar%RhQDX@qmd{|@F|w6lkq}$Rh#QVqvM44$'
        '_*KzRQp4L>*xeZHhQb)P|H7IMt4Xkw8p{Z=ga+G<k<A1Ph1g2QybvRirh0(Zj626~jJn;Lw(8inqHbp~kCd55D$FBQ=8+onNPYa^!pyD6%&o}Gt;o!+$jq(C'
        '%&o-i@e(t)5;M0FGq(~mw-PhAGBdX_v&YNK+{(<{%FNu#%-kx>+$zl6D$E|QFmtOgbE`0Ot1@$|GIOgkbE`6Yyvoe2%FM0C%&o@Et;Wo)#>}n8?C}~iw>mSo'
        'Iy1LAGq*Z3w>mSo`ouB}k$vkG*>@I^J#gk2s<IE&*oW%uL#bN<2K!KxeW)lD7%LVSD-{?k7Z^MKk~NrFHrPov*f}=XDK^*{HrNR^nOA_xPO!;Nu*pua$xg7z'
        'PB3-A*I*xNvJcG@CxilVLMRX?gaRy!>@17yEQ<vqxmbW@u>i|r0hT3pmL+zUr2;HV1=fL7fMuxw%Q8F5GCRw10hZ+gEXxJffn0!Pg`H)Eon@r}%Sr*3l>#g)'
        '6U<C>_B~fGu#@No;-g+*)$0X(SubEAeVlJ~{6&vE<2&#rQ)$KZgO**h!Uu&DKkAeEy&vc)(9bGR35zzwy-T86Sb|nqf}USO|3mVLkkZ@anFvWzQcpTmEceV3'
        'N?!U2666}ukUXS;9Jz-ki9A?=92|!xIs9=3`nybMQo^4!p})F^CN&yGo$!DrEgnTbGgH#TU+Lf#b+BbE{g{i0;v*oClkPDF?8tVEf&MZ%Mu455jS*l6L1P5i'
        'amKEbQfK)QbW*1EhM+?ZpU3FbOmxUu;66G%0~~TLvkQ(oSC4>`Gr?sTNE(g~I}sk^Lr!gV;UUL!V|>UN)1K|pN8Ay3N+vwi$)qg%$itywhaF;UIO^Ch#VpIE'
        '51S*<)J$j@%S6idF*#FFWjH$I#B_`fIriH#T>98If=<guhp%)gbD7B59;RgCR)>PaP8;=Xmp*@upwqKg9UiQt?4>Set`a5F$<#~(X(P~42cZ#k28zy%_8BZ<'
        'ie!Vt4tkO{F@mmPVIW$sGUjL@Ey&?9(xyah1~y$3baY-G0n$W48Y4jB&K6?C4q$dMVh0I(Ad%B>U69C;t{%qlIQ6KFUC2b4VJ>qxNCgY75kv(aB@c1P5F#Fx'
        'V>^<w&7&}i*%)!RGly797!DFS=-C5_oK{SL6r@a$GB1q6C}m>AmybEb>4YKH5=VhF@o`FIWg*j9h0z%0OpF<Ez#OuAgduJx4zZRr3M9Ul#wf{I+)*%<VK9x1'
        'C7BTjgdqz^9O8FUwz=d{Aj5;Pqd<nq4SiY54!X$E%NRR$0<-7G^hwN~8zUz&yV$XlnO*SM3C*tEsN=2}_AohE%l>@=tlXNGn9~w-T4GL1%xQ@^EitDh=Cs6|'
        'mYCBLb6R3fOU!ABIV~|+N=#{5VopoUX^A;4F{dTww8Wg2n9~w-T4GL1%xQ@^EitDh=Cs6QEip5W*ZNMwc73bidn-;od@E`COl{L^`4z`%*bCV2s8i2Jmq$Em'
        'ST68LRmt`%R?{JGSt>c_>`K4|XT90LcN<)!C0BJ$yLFeme)V;(?r~Mucc7QE+z3{=@a;;oiC>K8KpbaRt4?+Bx8vg@+$CP)LTL`y{qb}T=2}>Ae2%=%w&sv`'
        'x;87oo9}vD?;WmXm^t9QdGgj@=&)kfTB#qW4-Yk$V%b&4cS*lR&v)PV>c@L?&3mnSTC>#A@$R|u2;1=_Hm^ZmI!ollg1Ke;+>CUx?3{C(;q@B%W&D8az6Ide'
        '>l}1kaO)th_uf`6o{MYMBe`jXmOU760n1+e_N~}oxP~ZjO?$P;fgTlyAe>ReV;uNf&8|324y*@?&q(sI*%?WJ$(s&g5D1A{W(ia<puJG{K;H`R=)3lO%>f*%'
        '+`PjrIgNmuZv~vsxlOQt&8e;SC*wl}LSG<wx|a!2wohL0%sKDDEL}aIyUqn}t?JA=fqgt!gul6Y;KE;x%t@$?4Bx5;O`dz(Z8iysOV9#b6OXfNig{cW0Ae%n'
        'e3;8_cHa>^+iW-$_q1Dior~TOJRdcO25a~*84<vj5{ndjZSmZzudMwaX##Iz'
    ),
    'instances/I002/large_02.json': (
        'c-rk<TW{M&7Je_#|3K);0c?i%OZ!w{f!#%0pegbecnMl!Y{s&vQj}viHQ=Uk)@hyC=%SlmvfWLZCf&Aiy4WId;#`2;_x^~jCEHK=3wwqXC5m$>i9<C{%0m-z'
        'X3m`NJ7>;C9Z45neTCynb>Ew-I!ji?X_S4p9=Kku^cr`8j3q{c)w%<ZOYMgbTRWTW&wg%y_S50x=k4{oM|Ur^Hb3R2-u~lT@0=)2r`FZ%rEpzq?@s&bt%FCO'
        'AAWhMb^FVsr+1E?U2cE!U2FTt_KmBpk8d7d-#xzdIXCsYH{N~6?aA>#p(Xcyo2X@ZbLX6L;4Vj++*oh@wB6eJYx~N2`^J?>B1mtq?;qXVI{xQ__U2Ce#*Z(a'
        'Y_+cbn_F^g+%Mn!@(ox1)1r03J-7Cshbx_bkr^8g4)*TFLkD}0BWa7R8{f5_+?{f#&z(5f`xt~LCI7m9v8!gqDZ34#;<D|#HXv_+if5uh7>>7kjq3<*e}2EU'
        'bLU|H+R?`s4=+A)Be|{3pQ6|2UOd?pX2cgyuEaZlkkcT<?MfhXpFQg=C$O(SIKKWftUG%C_2K@#{-vk-m)`iUx9;fa)7I{-<3Df1(#Wj+OW!36!EP|gjo5`3'
        'AZXxz=K<~X!dkrW=>Eg@zb?8FXxP2u2^SwN96kREphvHJm?Jr}F}aJ*sudI5&ujbsHUI)`x~4gLcpu!7sI~hXT&jKTTL1_<{ks0)@%o3rSoH6%2C(q>=Hu4m'
        '?S24By<3}?k2kIozC-$`SrM$`8|z1RI&xtH;yHi${$TI>?oQnyusRGydc#8y+<lpl-P*Yn8HpU2(AE*-txvb20~5VWbG2l<HLDCf1wQ;Mpy&dPlGunvLyACb'
        '#Lw|ZPg~D7j&JU_cDKOK6B>1pJigQZ+uvV2`7#odv?c&M*jtZ~9PE7p|84DDBSh?M9`0Q3sDF9m=++Od?K|C>(f)~jBAQ#fkH9H=yY26{FKvU2*5-cXvf!!z'
        'yK?(fQo(SC!|$(mS0zbIvPP8J`0!|V?`Z3z)>lNSq!<V+x9=vsJR$Fg4%&NHTF*9!n9CdVsQ|qoTpWL~L!koqY(2Xa9T|w72Yc6A_jV4i-ETkGJpSS~O?ISt'
        'r1Q>J``)*aDru{qb)9O(TC(ePw>IC4-Z0|U>dnBa*nw>|NbHPGP<K3>(Fp8X*=d{+X2VFm`}M)IPul<3Yd!x6IBs9v?WvWT&ev@p;(OruL})1r;jQh9u&fj>'
        'S?giy&9(y13Uy8^Q{$#0#{>~4h|G-b_*!$x@}2jZP6K>Asow{0egHC}^fH2sWoN-HlW^T9;}0OCcW_4#14qsA%L{gG-m&Ulc<_<}PsJ)lUOiA;M<c6j*X^<!'
        'to8{y4Mtu8-9i_QVjc00&z=ty32Q9hYX**0Y5HL*?GyS|QfShThYNKpjs*$Y!OR^wUEnv%LDP3AOM6gooS7X+Y%~Sdxs_>-R3Ovb$~3n+%{3f<*)8|rOmh`y'
        '$*z%Epp13ityR49YkeRg9xgl8P}#<yO%wBgmcVycAd5ZTI@}K{p8ZRy!$6sRfM|Ml7hD7j_O3O~I)1qO8pdh20)iO7RQGBQ2+2H5sY-~b1_cle@Qgcq=G-jz'
        '-|JkjB-(7<f0Qh&7D*!fbgP%0L9OT?;a`!8J><Q#(+fp$DfoM*=78Cp3OA*5@fn`xWG+67ClYb6zbY-g(G0wq`L2MlSmfeeOIWB$agy*4_^T2uz_=_3NuySr'
        'x)%Vyo?mfmuuWeMC4Z8$;Z^U&>_FcbBvS2{sb&eS+l__;68&EAOG&zrd_mNxzzlIZ^|bDm7n}7#8j(L@dL0K`^*@<SORhLoa8G}Am~2g;WSjC3+3#5{2F9^m'
        'D*^<gX|bhha<t#n-PN(uS?d$yrqIX0+VoKJB{uR^iXUT4)El%}4QUM2i|SzR>G9v3dzp=U$)FgL%yBusPP1>0fqi+1=gTkO^Odo&FDv8nedJh;BkU+cd|!F_'
        'zORmr{c!~zU7|#5;|M(35ZBjUzUym@<eL;j>bT;LM%z^#1Nr(8&(~kR=j)8+4qcK+<6_@1ew&<Y4sm^R+^(Ndn0C5~veyW#I+Ul)ni~-1`M%OR?rqPyD^4Yx'
        'Oy&qe|18q?SyeY29A4W}0OGf*!#ci{9vxyQ+6B@DZ%$tnv()R@C_UV%>n(io7z*~H)oUL8rJVW?uX&5se|fZ*b80_I)mXHG%A>zhTz{(WDq4f&(O)gDe?j-r'
        'im0#UReyNyFPaDQsITXZJtJh#ocbHtp}muz#u`0Gc}pTE0<#!`yzz6C&OUGc5{f~{8$?HGkMlwhi$Ta6M@Q)~^Fok{LC70QN9ok^LXe9=$Qw>a>38x%P>Mmw'
        '8&XGU8uCKO%*cuNtMeAkDjhi0fn{e#6H!ZXRC+TNKuV{q#dJ(6oerNVM&HA?$fN%E_2-<xrdtxbT3;ZKrBo9#Z!aw&)BOd{D*N7fU}N4oYnKDhrze5A&!u@v'
        'k=DOkSZay9nKq8eE9q0C2)vw*XNtlL>7|m%Q$a&Q<VhNDrk{zTz-tEeP~|0!dMNS=^~~VYi%pdm(%OiE&TG^|ume@c=>o5d$w&RI@|od8(sWA_rKG6yf=oYC'
        '(x4@sS}F@Xm3vh_{X{qES%%K1IWR<CPLpbiG=UoMOi`utIz_(3o0QAQe1A?FNGawwG=Hd1Q!!Ikz?f-aGHoA)7fsq2I_*UwFHtTiXuLp~SCFV(M8V{#L}6(3'
        'aWV~Fk`d>pY$EciIx?@=VaB`=<B?`trAZVqUg?u)@Jd>|PJpDJDfG!A^U?(B2Ct^~P-*QnosKdFz|!c$rHp?3v0#XuV$2U|9g)DH(T_};Q;1_!`~|?&Gs2%p'
        '&r_&*5KhwdgDUY<KG$TPGKa<+3LV3wkts!U2^|EnQ!I|c9}+ltQKKDKPd_su>`Eg<O2g#SvBXs9vx~(7l{a)cnMvtqik`<uu|$le5G)8{2N-ieghIrbbzY^I'
        'k$HK93<A$6>NQ#ooh}dzgN|k<L_I1;5qpfzDN@MLDHu&5Nch8!FXn+5fi%sA!ea?trJYTu-IVeQoo3#E)TYzc&_vozMSWyS(K-+-V$dXvWe_X^qKBCFL4-rZ'
        'pJh6z8+1m&d_|VAI)aW&0$o`^$`REZtRjUpQU;<$OjZgOM~H&xDMs87BatQoP-y9u3UX*fq`y!p>*|zzAXUvnDiUXqIvOhiu@VML!B`eSjv{@C5f8-JLpU~g'
        'Q>P;iRm)(!OLUM`Bwkf=P>S?%BG$(tc@rxEu@VMJ!&nx<!XS2t5h5@S1*|MiPZCWkdmuSgfn+v%AEl1g#bF%?Qb42iA7%{tY#=!V3xL?^#T*c!4-d|iH>-4#'
        'f@i|$c^`cn0d0ek77lAckO~^B0<kIvOT!`>I!AF_+W#;H(YH1z+d_$Bj7}-`CJdH6unrjO;IIw^tD><g5G!M_B&=gR(C<DVjRod{G=((Jq&^*;)bLF#>|Ge_'
        '9R#ccMmjjG3BihJtO~?x7%T;2IRuG;*cry05aW<$x{uY2cZ=T`_7-c}Sw}V%<w(pcW#*L%^GcO@rN+E6M^C}bt;o!+$jq(C%&o}Gt;o!+#O(1BGq(~mw-PhA'
        '5;M0FGq*A`w=%QG%go%$%-qV%+{(<{D$Lv}%-kx>9<MNSt1xq`FmtOibE`6Qt1@$|GJCwr%&p4It;Wo)#>}n8%&o@Et;X!}8Z);#Gq*Z3w>mSoIy1LAGq?KK'
        'Dh!c5^@{A7MPv`0IhLyIOEvbTI{Q+pKQ-8wn(RwOp}<<Pz*?!mTDid5(T}Xb%(B5wvcb-=!A`Nk&alBwu*rM^Om>1zc7jcIf=zaUO?HB*OT7mBQj>jYo;V>C'
        'h!aAAI3W~ZS!8EfWM^3{5Xr>?EQ<wL77MT}v9m0(vn&;0St@W2qyj8U1z48ZS(e#ZmJ6^f7hqW~a1P`GEGz6RE9@*Q1z1)Ju&fkdSs7zxqO<2*y+9_>3&cmg'
        'z^T^@__AKWLi#BGSI1xQ$cK9S{ugX%+4X~_UA4kb1}DD4C-v<<FjJsEpFkBX+5q=1iE3d9T44!#ehIx7$xnfl-X@=ekR&Db>4vi9o?Ar8OMhwvc}6r0zt4rf'
        'iUdOv`PdtMy%9#_@G}|ojb|8A$PjXI7lw#EunVX#q(wv6UWCE$f=K_!TKbbMA_|XSKrXm<Fkm;dI~cHw#xVvRlc$B>+`=Ot+zTPl7Z_s~r7rLz;G|63WrM@6'
        'ns>lqH>P87^wr<kKFAf;4mj*CW(<$IM~}dhGvQ@eNE(b!#V~~E!~y68DFYpHt29PO-DpS9DTB~qP9|lWNFInz%S2~pqQmaT#^};_%MoyDwr8TpM9TCrInzGM'
        'Ky1iGkQf?r&9{5%^x=lnvLhyb(538SB4_)Ul5HS$Fh1nUau;9v$~A&d&%}pDD=GV=%h|_7$@Vcd+eX?jc<JlU2s{IYXGRW)9WIfiNaTtq84}|(gp7sf6}fXq'
        '#zJNU%y&g4awGvcC1KqVUD_T3(nLWTLqKAeR%4V39uK7Gc%lTzkw`fMq>jRmAd(x@!!o;&i4ixJIRqhgk+cgD56L0K3}%!l4P(iu15)IbVHm}1JK|nvW-BBN'
        '!${xp>{`)8>l7t34s{S3{4hrqrA&kwXU81ial!yoiGv|xS1-F}L~anqAj2!a!$8WJAn_nzW}h4(+rVPBrKDj9>HCmfD~9)Phapt5&4|Y`Gcy7R0}hUu?Qzlo'
        'L&-xRhWBBIK@4je`mvUY9J_KEA5rAyW!JjM4a{y7HnPpD;wdUD`jMNNvDK(st{C>PCRoe<E&{C2nzWXa)^gHXPFl-JYdL8xC#~hAwVbq;lh$(5T25NaNozT2'
        'E%UUN(xkPVw3d_Ba?)B(TFXgmIcY5?t>vV(oV1pc)^gHXPFl-JYnivT%(zDDJ9XRjt-9|mJGJn)M$>m^8(z~dJ67GE$G#(-`W*E1kdG8j7x?H@$@a@u!y!MP'
        'RB~4Aa=-=Wy_vvw>s+KIS8>j|HJALT>g!z1<0`K2z$|B}9;|ZV&nC?zz73uOahzSLIF<hIh3{O|F7X-{N^`jQi_tmQYkuDGIr1a5RfqgiYoiRj`L4%xf0=a}'
        'b`Cgij{KG{Ojx$7&D0mqhnJU29oZGfcgeg3&v)PVYA3sU&3VmQTC>y@@%a9DgzaP!n^z}4B}?RV1anLF%9M0^+F5ZM;qxl_*86~qzv2JH>l{p+cWWT7`)jOR'
        'XD_Z<i{z#iTJm7M1uT1=pVjL43s)Bfu3@h>IMAc)5QI~Tc!C3etJ-C!!GZNa@hM3@F*7A8uzABF3<4q1$P9rB2DImE9_U*J9(~uIt2%&Vm78<8MW-HcbIpMB'
        'Iky4!uR7J$-e!ELK<EnuPyCn=W&7l3n>pt_*d^8jrt4hbRx8eo6WAw%1^6#F2VD58kvR#qk>Q)Qpuux*yNw1RaS=v<YvOTsRWVPh0zhm8o)3H3jrf;;XBu^<'
        '?4EVYuXEAw{?0|ip~31tY(@m|rNkk{evEkb)mPU34-sHy-T'
    ),
    'instances/I003/large_03.json': (
        'c-rk<TW{M&7Je_#|3K);0c3{vOZ!w{f!#%0pegbecnMl!Y{s&vQj`-nHQ=U6)@hyC=%SlmvfWLZCf&Aiy4WId;#`2;_x^~jDceu^3wub45;b$E%TUde{E%3j'
        'nKS46&Y5%0&_nV3tFLfeso{I`HD}qXI?amjHUihHmtNz}M{SwbV71}E<x>0M!*F|}{n^j$&we_1{Jgz>_weq;aN|>M=IuYe_0F+UnHX2Mm*a8a?w$74Tl<eb'
        'Klt)uc>Bx4r*{sYU2cE!UAXmQ`^MGq<C{m<caCm-&dvPpjd$O1dvZKbXxV+=j?}We`7=%>a90vdZmfqtZH1eEZC_b$-?)-U1nKSdy~CTENB?}#-q>#6`0>S)'
        '&G72Kxn;M`{qoH(-*A;bEm`N?Gi(2Oc&_tX)Z@~F{oQ+M)Bf(`MA}k#<Gb+5-5Ixh=Ggx3#~?f_`PcOeT{Wvt#cf6^uGqe71M()Qcq(ax=5(spxQ^iV=l8?y'
        'JNtXr4nMwdaN&`g$PG7sN<N=?@nl1o6<<8LlFk4^PJ$4(D<SIp>{(}c1pE4fqw7DzxWngPAMD-hA9|vH=#B4s;|`xb4R>xG{do(9CT8s)`ffB3>;|3OgkAUm'
        'f(Fia7SNU#*V2K9_aC<Zb-_(Q!|WYTxbSH4@cCB&J^9?joXD9=$z5_*t(4$?UfcJ#01#-?HO=9}`{0(5T076drP|lN1%NQquj?Nkt$zrNCBJtyfPqIhABT^('
        '`T=D14mU0zUAh|a9n(kkN?;w`SU<eekqZ+<p7WRQ_jkYV&eUxJt3y+wH(Uh4-H#dB;r7MENYR3cZJjV4e!7_~nB*hL)w1o@tqSlI`0!gm(FGc1u|*b*DFU$x'
        'KSv)u4WC~+y15tbY=WO>H0mIEe5d`lzrT3$Wg;ePO#rsPyPhD~-~9ys4Y#jFL~L&yY+vrEfBDkktslazJKdhi{F!+Yn!}w(;FP`D_V(Hrw?Ia?v6r|kc<TSI'
        '+&+<2FrMMy`|I6NSrW6XMM_=z@Nj4MaPy<^t4OJ=7zix4?`FL`BkzX}+Iv^RXO|)|moL$)0`!7#arDJDg$mp=e0DKeG7vlWcdv!_whyk|Z$H>L`r<ZCcA|Nr'
        '^Y&)@-nWS=q}5NmPOWM!+l_`>U+6_|XmRU}R$x`_z_yxE>`Ycrw>|FB4D5QvX`T}1;z+&o_5QO@+W*)MpML}#x3BK>)FQg`4cmwK9yop^w3LMKaO(mLE2Tr$'
        'dYF2>t-!Nlok?Zt+)Uz_AmUggGiN%!-deVN=e?HG1Ru}p_raSVfQ%%)j38shS#&E=xbBnj2awTQxFd*xrRMmRMZ3P>SPd^;cv*obQk4>~9w@G(kyWu9cEt@='
        '`vjc?BcB7^Vi!$fUF02~Js&6%##p}B3LLB2^5az6C-kkX(5xR17wT3W3lg-0nLBa1z;9K8mhVuO_MqT6H8+shqzjC5t7R^#K+4>?GPhdhnvTEXR(f#CT-8~&'
        '>rpRI#yacPtKQkQK9CR(SDad`Y;(}0nSMY^;JfD_i#^^v*o!Nky^F+Rpv*o%G~K%kE`bGe*PEvuKc0OJ<Fs1=L5yE+cy$Ma<Sr(n5{guV0*D59%AGrPW{&&s'
        'b*@(uZG`t9WecmNC=q_T*~`wLR`N^yU!r0Uc`xnsLQz@@{@$rOU^b`9&FEaZhRdAHrEBq6CJy#jrKLAofj7I*6%ZGTTsmtB3pE5M8UKL)s=*?(%Yu+KYSn3Y'
        '0r2bjRkse)^ySd#C)*o7^*+oE^o>Cx)qa_3p3sKfY&sy(?*%_X()sL%NR2A=5X;2XhFe)`H3n%E{YX-oyd*3ASLR5`Ri_5->8}oxt*ex5!yF>}J<G+wIF@TA'
        'fS^?%TWi_Yep7cxr%LCI&$OF@knONm9!kE%NWMW4BncBDUo$D$syYGkMRhRybo+14zRbwJMzb$XihWwPCQpEUd5G`JFW>hSM)qYoI82IsTC}Q9fP7_$>nktc'
        '^;I_V<=>EeffB7xf_!a==W8$D^EEc|MI`R%6Jp<>qrN$bxT6noef{OTzRt$J_EJ5666KCL#PiKbdwxz~+Syf9yk=lEpge8W-5^q)?<=j-z3plDoKuZEM|}jL'
        'zgM*HvubYKIJ~x{0Hn97<2t@XwhplqZ6>nj8q*WSJoP#@BAYvPy@d~+K*3(LdL2i9X<YqBsCkRlf8*#ckE{O(Rb$Z#Y8?HQarGab`is^e<EXEWslGgM^|d1E'
        'Yh$WEO71V32glK0A5(vA((D`gp}muzCK^3Qxg{|s0<#!`apUJG`}%S7mrxACxFK|u&GEPp#9|P}jiRG$F~@}<6@xHtBpqd=HZBCY7=&@7=_tFMaUm$hAm|gY'
        'LcxF}<|gFK{pxXxW|h`c9ay&IY$ECeN2NE308%<(Es-&)bTYoC7=0JtiZ1ov*PnL+o8FSxwZ>v}St2$e3-<Cd(%oP5tcvfQ1vVC}({?5Be7X~u`wYnwL0bQ8'
        '(T^hVq-|t{S48@nKrRJI;bm&9%$sCCS>$Chr;4;DqNwpQxq1wPmq_<FMf#ed(DRx)uaN;vlnh=cFPbJ#UeX0#7qgf8x5=l5l8E3_d8*JAC0-*(N*XVa>VVeN'
        'SWuemCW9ViH(jIIS4Cc-u1P!@C={I+NJmh0TATr@kYiPYCv7Q9yrhoIDdvS3g*4F;Z%{nTv^mgARQQ%u+VKsUSIB-UIQ}SHsRD13+G#2;ll++~Po*wR=c$Y='
        '>%24$rxX~}1!)Eme}?5R(FUS~i6So=bm*Xr3#`)Krcf&rNR>t+RpF_k&V(pI%F{HOd|BfSV`NsbIEXD`%;OLa5vCCz7ho-s-E^v(snOlQ+jNo`&EyS|drhXt'
        '>JW!aN;@RZ8UpQUiplqvLW6x3$s|}9#8}0=kme9!Ri)y%gpi8lAC*oa;DA)+2F^?UMMj53NpmXlI(bo7X+{(X9i!(dEE6MX1dD^{Dn^_Tp%CF2@(;P@3>awA'
        'tePZ+n#gNZn7~|G<EiCu&{0P-=$NWNVKsW9LOcu0!&oB0!XUDW5g)`D!~%!LEA$ek@|j2%Uf^sZWg@Jg5)B@!2S}O)NGYRJij{&`A%kUNERSGu5G^ASC&WlZ'
        'Os*g%*Lf8wq^Wfz0$(DX8B{7&8@xcyp#UqR7XVl}jTVDgHAClOER`UU5L?EG8)6jFL>s(Hg#<c@N;0og<*Y=j0jrX_Zvy7fMqmDDHlS;1v=&5488j0knFI@i'
        '*gD315TTIfS%VGG2<11_p9T`aOgdF)W4I}@n?pAvNZp6lf=DTYrD80PV1W=@#E26j6ylW}m4J}EAW77^f*7G|qdO`Ry)m!Eb|Y9Zjn#r!ErTRtG?5@d5L?BV'
        '6Ji`9AzG$Wy+qr?;QQ}(4bD{9{RC`3jP2*J?Fd>;qvar0&0yIW%OqGRL{>89hZu_p*R;2)#yC|Ka!&@irGV{-u?-!z9l^?JtQthB87vW_nFNc3G&9mD^r2Oz'
        'Hu^3#zN3ZRkwI=KVB2AAGly+Puv!``2C+H@OT<_r!Qvpcj4=<yNTjLmqc!Kg@f*W#wvuX&Y%3}zF^`m)M=H!CRpyZz^GJR4h|SEc$jq(C%&o}Gt;o!+$jq(8'
        '?C}yaw-PhA5;M0FGq(~mw=y%gGPB3a%-qV%+{(<{%FNs<%-kx>+$zi-uP}3~FmtOgbE`6Qt1@$|GIOgkd%Vibt;)=;#>}n8%&o@Et;Wo)#_aJLGq*Z3w>mSo'
        'Iy1LAGq*Z3xBA2?43RzcitL$1WDlHU3{}~OYV1RG_My~yP=kG_$v#vR3XByCjFk$El?#j=eaRZkEF0`38|)k#>=Ya93>)kOo6IY~WGC2UC)i{s*kmWzWG9$9'
        '-fOTAHQ9%b6DNcMaY85%Cxikli|j0m>@14~BDq+AWw8LuVgZ&Vc9tb}mZbtLO9j?}RDflv0LwBv%Q8F5asig*0xZh~)`47rWrdw(g`H)k0Lw}NmX!i5D-*0t'
        'boQL97sw=ff%vEwSoL}VU)Bp)NFU{|I{u;;J>J{*H|x@h>jy2nX2s74XTHpb_?{o=DbP<U(1$VyxOYiZ3ro-nOVG!c(EE^m9;Ebk^hAUtDa3OQ70W%dgpx--'
        'KZ0C~G>jj#;OR%_N>co_7xdq)p-E1f1o~O8k`g_Oft=%oCN=&N6Z&t((4@uRE<+!ofF?bDV1y^0M_D5uaS>5;QvApak31I}W5AAVrx=iP#~lpV;n@xb<P2yB'
        '0(O!ybyDg)KY~xnwcY@H$no<IJmj!%2OZv`B`wH9Sur~7OlB7yaj+f%C+CC1EhG&Fha3h^(W$7s7#?ykH-(2Ug9ILV#2vw><l@V5Gbz^)@(_GNp7pRZ#_96X'
        'u|Y99>Zmz_PR&P$uaqI^)Z9fm0G-O`fRhG*BhP#z;Iv$D_*$3p7mA$kWJ<n))WPVG<I7!m<mqb!o}LRYCtykWt6k1tDN3%FsktW7hQOmvLL=}D6rP!+FEkzt'
        'i9RZ}+{I)ZW<W8vJ96?aYU`|76^oEDGsr2Zw0KBPa1ViLqA-miFp<-%DM}3uFfmB%C}9c`I}MkD#Ex~PAmh{2!xFrZ3o^%E<}i%9m}f{lrN$VM(|uh#BB#_+'
        'i1F#>VGzYZcEsGy%(s;=7$SDkvunnjbQhbEK2X=SVszMe7(^)-V$SL@2l$*Yz*gcAkl69dE=V+G#Aeiq<JTBQIUge)1<V0!N67a%ae%F)ArR$!J0?eQhk;b`'
        'LE_=e91sMA0jo#M_c|%pR`Oto(V^I30OPWTzO3cqR`8W*Cccf;G)cBW4q~Rbu>+Z1;K;$u6gqZ5vuk<sv?~Tat_#-kznlQuZ%ucY(;en?hdJG0PIs8o9p-e0'
        'Io)AScbL;1=5&WS-C<65nA065!wyrL?l7l2%;^quy2G6AFsD1r=?-(c!<_Cgr#sB)4s*K0obE8EJ50tMX3p7K-)Y#cZ#8^x#i_@yA|(&hHocZ#ajb^DfPIBJ'
        '^>B1~$a99}0?$*GY`<bPo#^dKCFh)73Ao^_HyikFgG;pJs?KS*?nduieVwa&T-Eg*=;bUof>kbltI}-d%i=i@$Jy1YQ|<rS_|Ez560dQwG>1#SH=TpI78V?z'
        'i{4>dbD|fyHY>oJ?|NMK#jRzSIpDnc=vBYaVa2Ysi0`G3Pc)Z0va62oM*S8&-+kY!AMegJ@3rcrX2iMi^iX+%?RXZO*NEOU8_DSi=9cYqGt$YjbIxtX*K5(2'
        ';s;#%0)S($bI@_Yt%JDk%UZe4TwJT3$R!n8_F%jPEPI`|Zgu>HYls5Zv{#!P=uvSZgfohGj01nG*%hbBf%QP~8A(1iJ0mGDdDDp)1VWOQ*$65a&|au}pl=0u'
        '^j&+t<^YaWZr<URoJPRSw*t=R+$Pw+=G0bulku?vu`fh;(#sK1wjaIKnRDKQSyDZqyUqn}t?JA=fqgt!gnzkt;KE-`%o$Oe7`{~xnmqTm+iXT8E<p=$9eJEx'
        'Q_SP401%sj=fhlfGkr1eY_s81+|zF5buM`=@O;u78?52OWRU>Alv$+MyNc&teP!+c1zByT'
    ),
    'instances/I004/medium_01.json': (
        'c-rk;TW=f36@Cwp|1jW_1W@a}bD2B^D9{#3fH?4*p)OYBSXznVGRvhb#StJomMbT+C8S85i<;JsW2Z?hr)XfymTdv;dwxWtrKl(Wg`U~rlFOM{UY1Ip<Of+h'
        'mowjYZgVuV<fT_%K`2-Ay_pJLw9B|&^4(hCdez)(=o0Bm^ad+649&Ub<HzClM)T93nxFo7^z@*)cE5H1YPj(Unt1z<Z@n{_%QN$;&SEq#+`HGjap&;KXGdRL'
        '4ex%@dVa6<;#%|LZ^Nx0nmaebk8U5|+C9GW8JhUr8}Gj3cI9{gXwiM&A+T(3W*(OUcZnj|Sqp#M3OE1SyuQ}lxlSd5^yb=r>-OgHKOZ$WwwpUYynMD9-uO3K'
        'bgSs+uYdj;mHxC~UvlSH|MPgc{Tmsv{^)S;LELq?_moOo2zR~>pWUBu^YfF3dmn-Dq~u@Lu5@6QamlR{h)a&|I>5XR5YN+2=#H0q4YdU~KYJK%-#gsD+4|_p'
        '(Um7Il^bsSNT26lKHHF|l$X!0$18x4b0Ea+NFZZhyl77+v~N8+zV#E#YaM)bwEv)Y>e=3@JKuKawVpo@ckdkkc?+gev-VDXmrMk^!627v7al-R-}Np6+x*;W'
        'JhAogar0kSTuK^NZ+pU(Cv&ZXFM&FJ?sBGbreozU;1xSoaIapQ54V62py`;V_4pyUC4sej04~+M`3(?+m3~>fe7trUG)8~#Ab^R-x1WYjw|WUAafch%j@NGx'
        'eMjo!Mp0VFJ8P|bZMm=j@tnVWcewXmXQfUTSRJ}3ZfFF-oyUaiaQiAX5(${d)>Px+Cz~{2=p(DEMaQk$CD2pg!*2nnE<lvzMl2es2*gtT9Dn#cJXk-zy&vvw'
        'f}bZ4wV6D<*ZkYxUq1VSib+}%h#l^&Q6`6bAH&aZ`zBGu_QuinwKn`~>#aNAhg<hLBkB5yb*P%d-6!Cb-PQK@n^(6$M!2z0T^2m`f7kDxO#+NoIQs5ZXI4^)'
        'Nv#o3>z7-*d#%k6!!HS_q!>snckd^?JR$G<Hrof+!x!sB%(ZnsDgYOxi{sC?Iac7F;ft#@WFU7Q?%fO@Y#-fx*nG5c{P|s8*%Ud&yuI0c@C}8+TK$5HD`k7p'
        'sny)-Y&UyDk6W!Z0=w)4j$J3YlSWXdKN?XFoN5Wz&&$(Mrr!PP@Wsc?f9!<^AA*jXH+H+QnBh{*@gctl*e61BG=+y-S72H$p0e8I)E#XHo*iLk!Bo)%bxaU3'
        'No1xhCsiAZwvXRy;5ztt65j`JegHD)_A-QwB|PVrNV@Kk@duF64csBbK&WBAH0M-jv0d|`z)K1|8$+UA-B(;2kzI0XPRR{cdIX&VBQFEC$VF+cBi`}pL0^$D'
        '$M(HOfbDX_kG9etp>HLHCjEG@P`8Y2*r2h<+|=m;zflSrKISa#LBVl;y02pC5SZtd^N3U+d9<8ID|uAM{*qhj(#fMTUUaHt6o9cWy4A9GakYme<ijOgiNMzT'
        'Et(hyY6*OI8FsO!n@9Um#j}5v2?oyWeMIx4JLD)WSi4%kfc<FoRgq3R6%ge3#hO>eAS5-Im`aF1g93;rc;1~pKR=EBdkb|-qK)w3lVoAFKsLfpHoLnsz@ooI'
        '|51ot=G|?ln~LI6@b|ci!ECsUCJYqEa2}~Bj>XAD9_+13b8j>PZ)&z9ASxD7ylPIAY8ag)`~&_g2XoM`$#T-DWnA+D(68s0-6|~8vxky@$<grCeVFd+8~sEY'
        'y)un7p*5#o#~{(~CO<~frQ`#FQHBvpo@uSQrG-YVA0qNk)$(kU+1oJ93NGUcc&EQINOZyEL|gg*+3(q|hzqt|oAQBPneDA4dwVV2nH_^po1f?}%5rkRYJQ;Z'
        ')oi*~1PVGK-J3;Dv{5_(-77|a<@5c&y7IMb$}eyVDx8q+Enc)KpMdVQ0gkWz_KvTgSkh69lhVG*Yu`8l?dt<PU;phr-^i$a{Z~sn0@t@rLiy$Z*Edhv^;7od'
        'c41ZW>VaK@9lB9<0|H*^sV?I3{(`%V%h6ymMwWX=k<!<$xKZce?VTeKpVmdCOpfgxU?-U~6Put$bVVf%UfV`&ce}K)#goUcS;pPKM}e=72!Duef7~r_6!_YR'
        '@CR?4<8C6Opx4Lu9d7FxHw}-1-xw9Ye$vikre~IRdOXqK9p<ls5g8Q5V=!v`4pUo?$iNzp!KfiTOocikgW`A$Mh)X(s=QIRFnK%*#`s3C#-)(D4JS@2My(YL'
        'zF08&I!j9JRAqFOdy|R1+*x~pwL|V))TUcKjc<{r-V>b}95{R>=2U8Pq*-NZuUThtQ83(}^X!uET?B2++83Ns;Q9O@F!wyGCq`+#tI=&oDzNre3X;W!O;KW7'
        ')Pkh5DN{8hHslpWlT<d16lJNv%2Q-RGA*uAmrOPW6;+W;cAWx<RFX}-_5At4w0Y$ec;t#H$r`5{POB2P9Ts&-09j$>TL4Vw+jLF`GU$M1U_hHXv<^gO7BJ@3'
        '0({MZ?qTuMOv&O@ph*UspDdWl<_imeDFWZ%bY<w0tPiaM9(Ia-&4Ef0X%pHwVT!Ct8mBB-DzY0#(U6KJ??e`-21Sty>?)=V1BZ_WK`0jmW-kuGSrkQbfj1{-'
        'VpEe$7DU0~1F2AuG(m7#tQ+aNG<+-w5|<!`Es@nZ3k&!PVn~%_R&}Px@gby(e4EC3OHtC<aXPdOpACe0nonAyC>Hy)z{Vohf;~y#`Kl>#DX_=~4a9=XIf5!#'
        '!)FA+&Lqmy!o($rVv$#i>@4CeNHUfnq3FCfXk;T`R{+(FusMi!W8vl`AR|g$qEHq&x5&@})<dNkP%1l0vm{L$K?{QNL$n=>_9s!Y79}rHI17DSVCbQ84HTK2'
        'H)xRXMo12#ic4662sdTn7A4BrqAVr~X`z1`LlNiIV?fvr?-Eg+DXP0fg@|ZZ7Hm_3ye-IKqIed0x5&~W%DiHFl#ue*(i?;R#9+-gv}QT$WuB>Jo~dV^X$&7s'
        'nRzOic`BKCDw%nznLR<x%u~(GQ_aj%%gj^D><L<Co?2#}dS;$_W}bRxPtY^-G&1uvGV?St^E6H@vX$%ss$}<hCA%9b*)21|RD~<)vrjE#pK4{FTFgFGk%yjZ'
        'X69;UrfOzpYGx-|$m|b=%tQ;Bi59XGwK5a6GW&v+nW&YWXfZR<VrHVn%)U^}PL#V!GP6%DWS?qfpE^c_YuRH)%kG6*cDriX)x^wA`CHDP^T-=KlG*c;kn0Bx'
        'r(#F10VQ5pX5MCokurZP$DjH4an78gj4eSOTY@&agziJ~?lbo`x&2dBow?I1+3x&;P<iZKsi2J@B=>}Z`zq)n>_vz0&_!tRC-%^x6LEqAf9Ntummz7r9jolU'
        'tRjR-un4Y?+E7IIDs3?QO+ySt61-GGorb&V62MebwV4i6aMja6SrntRMDQs{_AW{QQcDGyqA|5E$`ofXXqQM{gp|835+K!6kqQl{rs+)U4^wcW8KY!xbOa!c'
        '^av6<lbU8gEnQ>!0F=zFivXo5L|LHGR}`4mB3=B!IP??=PQhU@K_f?RUht=<an_?(J_E28gjmh~SVbrHF<8MVb_`Z@tQ&)kE@lQ`wbHQ)l~?EwHO0s><u0db'
        'HM%(&fV7y3G{u;Obk$h{pvvh=rS}_y(!HDxR_tAcbX!`f$}0}S8r?w*!W!*Oe6yNLL2$Aj$D-hXz0E*$&fcaVI&P1Z$lWxE7(_e5YWfRSqV4yzayYFVPAiAg'
        '%HgzfIISE`D~Hp{p))4sq{7EF$Mx-+?=9hK^zn7}c%tq#{1Ucn&aCL=YwoN+Kj0KMKj^%w&wWhJ@k@3claHh2@Ul}1P;k+k3VgSQC`weu7u>2#KBxaWs(PsG'
        '`WQyx#agg}qK~0XC0;W}APza@GA{SNaNa%*%Sk4Rq+t}lagAWD*;(u(^1TNYOg{WyFM-~C*F&8T`{!Zh0C_Xy>mgvkl2d6gZ?s3}L%Fu>GWK0EZqD=F_r2<w'
        '&RR2Gqsk&<PT}GsI?C-#lABi}-%dc}v<0I@XL&+Bm&eO)J!-Fz*XaWke{^8-bp!)v-71Lde83;I*FuddmCFKJ^kBXXTK3u>Q*8SSswpz6J1cbrI7*l>oY0j?'
        '1pZcWO1O@|dH{Sv)h4GVR2>$tW1>M&2<@37RKbAGY}Et2B@}<B74TR=GZ-!4T7YI60rHVs2m4oWWu?2A6ak2Qf$)i&iJ}~zd=m)5@4+fD4j5iQfm<o#DI7Rw'
        'f;sq!W<VGI3N<HDEj4_j8q_89wp*_gB`!b@@}h5sa4LH7j3EQXdf@r6mQ#<vOk%2D!zK5ETY4SQuacOd-I2j+J}gEANV!CiioV}s`qfuf{|_%*xOV'
    ),
    'instances/I005/medium_02.json': (
        'c-rk;TW=f36@D*}|1jW_3{Y$ColKqr6ljYiKpgnZP!}t5Ev-axndMTJ;s{V2%as$^5>lkjMNMnRvC|}$Q#7z;%eH{_JwKw+Qq+_GLeK1S$>q#hUPfx3<Okc_'
        'nK|=)-#K&UXlBLBul$CPT;2DktImQ|aT;actp~1G%e_i2)3#J=uv~ZGajy0Fak#bK`t+yPr#~J(-EXblZ{NQfu75%%-ulCvZ=cEKnQ=9HAsQF%-fP{sbMWM|'
        '!!NFecfV*qzt?_ot@ZJ@;pPvm?Hl1ow~ub^9NqbhO#Jrsciwh;c02&I;J#;5Se7?E=ad6?F-Eez8veK$Zv3TneYLfHJ+=teTdRBR+Z#v!c+^_oYHk1U^4Ugs'
        '<6mUKt&yL<{`qTC{^PuL*_~VY_v59`|7ef3M+dtPlBR>*r?Iv9aQoZv+5HJOKX>L}_aiW#w*1TLl`hPRQ+68^;-c-lHZX4h#0zmFG$&KNN;-yHpFIq>?j7vi'
        'Y=3m+@X8Z6wi~Yh7=NC7`E0!~DZhMnJ(&TFoChOr*8=VP;zegTrG4ws(XF3gTzmhk!@URnL(laO-Tt;WuKoOZxO3;|Pn$3_c5DC8cj!Ry8+3AGb>RaT8aUr2'
        'V4I&^Nd~qbK5qT<iW`%L**lSN<;iS&|4X1Af9`RP?Mx-&&O6IiB5=R1t%sXH2+(w0(|-IA!ji(;*@uv7-TVd!!c4!cesHw<0Vo##zl#6{9^HN#KHcmmkj5RZ'
        'Uprd6LG_O0<9fxkj<#3Z_d0fA0vb7g{_bG+yY5WgCh$5m#kk=i818;d*$%g^#!jLOCh~Qxc=*XiykO#wtX2!QTeHfbQ{cn@0!}VKl;%b~8c76ZV||W3d>-zv'
        '9o^mwcQzo-Q;0fDp5ANy^=~hqeG!{UdlQHq?5@U44t76=zr(GYREVwh!>wx__}A9jcfJod?{#~|^QY#CWe#_qKv4E(+uLhh-2@xq`d%Ee5UKyYe)n7&U^K(w'
        'celEu(jul+qoCG4Xz%Q{H$Du%q@dDfAhF!NpN{gBz3)40A6yS#tWh)9*7#KcxFB5|eZIx9g76GqT#c6u<j#ZLo8g14!<!FVkJgVqzsrjqBabm}ZL}VI6GLIW'
        'e$jQR6>Gt+*WKDoFMC6aTdOw%t6~SX)u6dEUP0aVs7E8PYh|Z#p)eI?>Yc9+UVPm8`);`ZA!yvXvD1UabeHP35BWWCd}=for|@v|3Jl97Lsoj6dcCc{vm(qa'
        'm>QXg0~1V~p*Az7lWNTc%Xi*wIt_^NG`{!Wcpq%U+sg<x7M)qQOw)Crjo*Wf-ohQh3@kOrFVEVw8ON%7(ZWj`JeNR<qk5pZ4kD{;*X^<!EcY2Y4^CbJY*C2D'
        'xsFE1r~3m<!Whf<nt@|gntrsE_8EOMZ8ROn!;QKX$AS&o!Q34OUEnv%LDP3QPkT^sT$matY}^ILxs^Pj6-b^e<;ilMG#r1?E%)f;NyS;PYqS@Du`ao_ig#(H'
        'k0j*7MW-5pZ48<;)emF|e0K?Uv8Nk{dr`%+ca>QToZAPO=6iR^#k64VTH~VQN3*YBnszH7$ngtxujYV}%*Di1LKGSlKs><<?$m|3De|9Nq*oHHhYz2m3#)m$'
        '5q`4K+noVc{GaHb7-ElkZ`<jmqNEi3ol|qbZBB(u=p<Rgd7_YHEuKl`!Tzc=_j)t%CTF?^qGFLGv*xf=!)TI<5BR4N%tE_bD5RZQaq3<G`g(rFt-&;Xdno;r'
        '?hT)MAEpMz#vqe=zfC>MXx(l!9I)v3k{@H~a{2>>QGp(Eo_Sh#%k$0pAVl<!Qp~fD^!^7^tl^4Nh3NE`hnY4CoM}TDV*6do#ke?@YsGw^l{K5Ird#_x-5s5P'
        '&KjR;FBJ;u4lDVg+AD(E%bY;UNr`Woob94{0^-a1VD<U-|GWCCp!y|FAz3*o^?BQR=>*hQhs3`6>&Lz(roO83u`i!g;^A$Z#tEpe4T*j2*N=Vu<kVMBNc|$B'
        '{z+sWV@T{9Cms74`*WwbDtnE<s>3ebthoUNFZERzNr`{aU2-Z>XWFMw=<h|#U#sdyjl;KijzDr^7nL(PwsnY~_}#g{cxlX7l(XP<e8e_)${PzGeEhoQxSRMm'
        '@Rf1lkFfP0cN-iBzdA1d5jM}`ZY1O2*T%#@%Jy^IR6GuT{RHr<$HQ-AXO~WjJkbR_%1;MlGBA(FVB9r4N{KxtgW~ZRjJt|QDO1N}P&yuiao6!ErQW#PSmAgS'
        '#$C#z)Jx-1$lQukCl=$@3p&4G^??;bM*UP{G|Iifti9YhYo7H(?tJu2EA~BnlRoM{*_n0%o3F;~YJHYIR+##0#$H%Jy8E-9RrbA0pvH`K(Jlv`&vycM&#^i&'
        'qV>-fmo1XU#<;3T1{*Z0EU9cVP)m}`<|wToDeSYNA#v4_EE|%{J}ea_gMVZy+*p;L#4Jc=--g*=(_a`)8xcpAWHx`8Qh`mgK*eNn%Rq&tXXuj3jxFhu&QZ~L'
        'y-d)W)26`5r2~o5$SPot#yIoJ$hxF(lo4z2OlB$TDlb=2m2`HjVM+>{iVTC7zgUn;tb}S&QpV5$32w~K2x(rLl2qhWkR?upqQvFdVo55nL1{o7aq*!@8YhA#'
        'v9oHbq$#6ofGlP-un{jKl##{6J<)(~iH~!Yg`t-ugXL==Fif5InW{?0=pta*3tP!pSR+p6Df6;urlhffV46H(2pEmsMGc62b|@^Q5}&(Eqo+nJTVt6ETgF&a'
        'V_wEc^U|mVJ^{!jNnzKBtno3Uzzhbze#eLfe1}5PHI}=urHq9(=4p&Jx^eRf%9QwhRx(%}G+io=ECaG9WBU`DtdZP>tz|5<F+XFJ5n)tG)%i8dS2+bqHO7&F'
        't3$9o8QY++e2wKVWI1D@jd&U3j3@(-xOD=7YL2lckje`wL$ECw*`ct6jU_O2F(ZMExfvskWMOcJHnI#+t%+4$SQUcp%Gf4_C2cH$A&VJ{Y|PIXX<nK>88Uum'
        'dVSar8Z7dWwdI0Vc%&*kQWGAjkG_<IdCI~(WnrGOFi%A|5)@&ciZD+_n5QbtQx%Q`RhXwL%u^HQsR{Gcgd;%{=BW$w)P;HK!aVg8TiLSs0+q#MUKS4{S==*Y'
        '4CQ_{HpGXT;zNt#LrdaA<-*8g4PmZ^FjYgCsUc3(6pjZ|n5ZdC)D$OL6ed~}j)kHy(V{rfk}%PdFwv55ER@8Fau-U5_)t@PXi<FVF;=)LzGhVMC{)G$s*20R'
        'jLrC2&Y$(@yF7hA#OD@WKWN%jD|#U)^#U{VZZq^O@ON{ZyNm(BnUm#XTTqT|K^@;h??d_qH1`(015^}^x!EgQ?%X^o9(!YoJfjHdZ6R{L0Zo)Wc9jE7YV-;$'
        'f4c!q8f`)j{h>*Zt}!KrdHrF9y`Ys*q!bQzi`0RGT&#4^VAl;DG}s}05<1+S7lKsD)-)R_cHfgg#pTxHCfUq@%3Vt#P}NMRxN^#1q{!V&0+he7NN{pjM+i<W'
        '6K94Wm2BPAfk63dl&+ra?GA!d&&G)dm6Gj5HB&ZiFi!Rc2El2dIL+uKYyNB<nu-(*a!d|QCEA1>9aB6sy<i8bNfwOme}-T+QLM&btl05=f|WngPM~7vyb09!'
        'ie?DbVkXuM@yx+kv9tCrSUf>TVChB55U8bWsJJuDOznz8kYdN;DWvAm)L+QNnh{)Pwlj;_(v^l_jc+7|fsHmQ{;`s+H*(V6;eZ^tcPL=z?g@nw8c&gm+}#7l'
        'AlemHvR}Kx_Ttk@;<S=Dtt3t>iPK8rw30ZjBu*=d%t|8TB*S;=w(DDU-&=HQ(J#BR#}^H+>6aa=ZqHz^XmfV~`5~vg`C;c-1MX{bwqLdy4*kWooU>$?0}@>F'
        'CIjEClNcqbI2YZTOMk2XHB$3P#q}NN<t)^LWfJ|u+GOfwbOPpxU8y*g{@2nwr)4?GAdxkPB=2Ptm}_Rn@d^EwgsMZoDxgsY-F(+0-LD47!^{Ekrs<bSK!-)U'
        '+GO5)kIs*B9orShcWJ*_&v)PRYG=E1O?%B6i;Ov?OOEhjZfDcnygL0Z18S#Zm@L>!6UzC#v*b3S=T-XBeL#|5FgWuXfsQk74a{}F4uEv#BF$QCmj$%o!FUT)'
        '_By}N*ohZXmkXp}FE<F_C_9wlgeIRM5N}nx>@)~?4}ec7>Y2$2MT5y34pk5YiCZQqRdAp^Q}Y0CnIzwU1w59?v_s~ddO)U|0r8330RLB=>T+)~DFP710_BrD'
        'rb5|1{oWAbybH4=IH0>p0=HUmCY``O8_dGrWE!;amt%KQX=BGXYe7RIZ@G;I6>%O~h!=g2gk9B2XY~S5Yy_SUbJ>mLt0yKKb*JoJbjz=i_=_i|<L1a=bsr|9'
        '2BchSkz(J5G4;xCR{jSPcfq3'
    ),
    'instances/I006/medium_03.json': (
        'c-rk;TW{M&7Je_#|1i*#4akgmkwmpm1s2#{v;~?XZ-JMfCB~*Li7H7sc2fgR8fTr>iH$D0>BZaKq-oM^8>fpc5+_b#VE4U0Vr$CsQ~tu9Aw`LrIn-tB_Q`p0'
        'EY8fC@B7Y~Ge;bnmtK8^kW9mMW~x@rs90XvwHv<e)HAP<OSCP~>Mu7exSVM{ejIGAw?6%;_34j?Pxo7^_uKcc2J4@YiMRjw);p7#EHkcd*1~bY?!DHHI|olb'
        'JN)8maQBP$^Ly<V*IFNc8*Kj2+P)Edbo=Pm&e5IE$i(m7c=sK<XU73RHT!*&!ZMthd8_Q(ixHCT)!@g?VB@c?>#MEp>ybsU-df#j-`+U-=cCs8R%`o*m(MnW'
        '8~-LXyH0-o`sc4n`A-YRC3}A5KaZC>ztJ9Rj}CSp#7zggPa|s!!S=Vov-=Zvc7F0;_aiW#wEWBJl`hPRRkl3}anW>b6PSAd@qE+>&GA&Pk&fZkXAgs|dk1?r'
        '+aFyyyz<13>;~&UMxW<jK3mUC$uFN>k7ocQ=fH^FwLts6c+nY7Y2SKubn7P=*WUl?aPL9?(6jwRx4-R;Yd?P;?A$r}^Ck?9+}c0%T{;l_2A%9kUHAZo2F`a8'
        '*k<Qe;(_glk6Zt`Vn?K5_D&>Rc{11D{}QN2pL?7mJJYea3)Zp`3*4`3>)|F40yJIMv>!i&u%xhd_93KNH@^XbFw-xqmycF2gJRL|T?8=j==Rg#>1IEHB<^7S'
        '+R@q#s&^<K*DIoRw7uHC*Rcx|(8&4AcL%%Qb!X}}f!Coa!VMR}aQ9=vcCd9dauQuIp|2ywgHJZ11rvQ_wW^tR-6(@jz6-zkoLqn?$&Gq6lnBg5`W$`uJlJ15'
        'y1f_dY(ShR5OtV5z1RBN-(NoaA~KWoCJ;N=U5%I=?0yVCgRPrXh^_U*t!o|l*Vfv1z7IC<b$dqhC+3M{4tAbEQ1)iq+iP9j1RKHnUKFwrssFov_iPeiIK$z0'
        'x4NT}A|_R%pw=$8cXrzw9|m7iP)Re8Snl3WMtQ>C_Z_wmt_LsHsF`bP{Hg$4kS>ls-{M$7cm^-7MoR{A=fUpH;KA16&4;Z=>qnp8<;9MWN0_%ZS`WU7ps-%Q'
        'U|ZFSQ8OD2yFS~?-q2##8%^J+n7(OvG<QZTsM{X)@O-mgw!HJX=`d68e0A{R<JLcRgZ&Rd<JOIx9xSH2)G%Gh@4n?yqnRj$2b))5SSB8_(&N<YZTOB6VrIeA'
        '$wU;GU}BQmOqouqH*1D#z1Orni18%858nI$Y((432sRe2IlD~Lb)SttfQ{b59l;DNHOno}ne|!AXgJ}*OBy^ILyDq$pt%krqii<Jvh6ST89E0}UIJ`kh(@`N'
        'M#rc715Lsh!*!azWmKAOxRv%9eJg1+8OOto+7-)y4cfxo9R;25Hp_m~wKz{ZP;i`|9w=<o1;*KxETI)hmMmq-a+Y|OyJ(ktbh4yk)yz8W1z?PecD>?UT<IeT'
        '`Eb#yhG4xxlP3CsEWT?m!7lc6<8Uvmc=oO`i-B|d0MmT$F1d&n%w6{`SZ+A`3Z`kd0)iZ0YdCcajHE6mrV^sipa9|tp0}sZ&rg&8-Xgt{XgzrNBw1K3(2eku'
        'jo$7Iu%chW|00Mz=DlsFmx|(2@b^~T0=HQeGLa|o8qN}h#A|Ufkq7&$(##u8-<g{28VHL;63?2!QVpX?B0k{1ia!VKYA%;_YQ<_eKIrSX6}t}8^zEVaU$QrR'
        '>V23V7#o93=KF2t(~LGu&$Gay+e?0orAx^V6h;Ml$XVuU!!9p08-ozhe|na^qUHLpOtXe7Ru!VtT^?q-nB#003qx$bXV@4Q%dm}z545soGu32kzo)ySW6){i'
        '6YZs3p8_k{q1r2A+ABp)Ah~o>;`5Hpmrg)@IX_r^zWrBMUlmhd);NU}?S$0VWj^#zLVa~e?5n?h>}!ItU*Hr{f5pV37f(QaZAk2EzkTfI#ne}Mg=G1pVn5H>'
        'E-5FVeql)L7fw3%Q}*XhaaDFa-)O)t-K^U_1uykg7;%Yz!CtZ|VQ1PWm+S9E%U`2vhmFIxc#c4P$1W^qGHmM*Kk*^JuD>y3QBH%`@e$kHDQ^sX@bT-G<8I>P'
        'z*okEKg!mB+--0i{OXwaN7+1&yOE58UmI8d5w@S>rs8q%=f}i9N&+7fe<3})bW-GrF5pqV9gNAKcsvH<uHjKi>@gYW$73+=Djuaw9g{)ncnq}TM-f-*jk}HI'
        'jz?kKr94W#G%khItvGSVV%&Nm&r6*jm@-r9r#hoi=1pepWzHH4tRFJx!fTq|ckwNHssGN-jOCkrHD*>DbM&&p)L*k^t%h`W=NzN#Iu}8WS>u9P_8ph+1n!<^'
        'bz(&8pDij<q$0aSR8`8cxko8VTzXMU5}V;vSt_yNBj;2}W$l%U5^GMDRf+qyF3Yl1V0Qvp$xGaZSp+71J5GO5e||V`UL8f}k;_FX$BqOy<~bD$5}Q1Vz=iEr'
        'RHQtcCUr$Ba`bq?N{Uos7nTMZ7DrYA^)$knR|b4lQaN8qIo5x=lt)xxFBLRNXXn(xL&!DmJ8emo6xN=qONEg|z(N~yGDaB{MpO9kD6rRx1->7|0=Ihff>dD9'
        '>6)al=t|%=E*LaP8+}P2%NdJn%*z;QM4A%ctDy4BJ6}SA2I&WK<ygvk9$AU9)c;*zunb5FL)J19*qEC!&b%@Z4BVP4z=GF#b~*kM*A0>@mKbz(WD(GujixVt'
        'F=LU9xfvsk1dYxoYMGx@migo@^XpYrBz<HNkUa{^)>!hwRx%dWn3FNa$kvpT6fVz{Bw67%^P<Z48zV2E`!cpgp&1)VU)WkkA{+5CMjB1Qh2fVp1@@9LL_q2g'
        'WKYI+C@fv4<SsrKkhn&?jPOHr0sAtqLT>b}5-q&2G6dU{u^kFa*I4#K*D?~>nClVNyf%4FDvVw?g|#MDc_DQOwkKm76qc`%?1e35EV3~_W1M+q`cz2y&h*Bx'
        'FB+^9MwXU~cHxn#@JLN~<QNG>n5QhvQx@ha3-eTjBS8`7sR;8_gn6pMJXPUHP=$G_!aOx$o|-UEO*j%XVV-$mo_S%Od10RU6I<D`_yU#1V_p^yBU#)tV+`dg'
        'u7dc`qWDl<d}v90sGJ*lY(bc7L6~Ymm}x<rXi+#Gio!&T!bFSWM0H`Jx^OJ$!bEj(q9tLXC1Ii^;aDh%6Xgz+3gSbH;zM=up~qO^s`#2w#iLLa_p2%{6EimD'
        'yPP}c&}Vu2zNuywZP#y_RU>>LDDeO@^K3Kp%<*S)oVyAGf-@t_$F`sx+k!g2h2Dqc325eRdIqQ{8gsH&HthKYR6O>?6uCwbhDVG1ok3_)!Y3{HlN@NGw6OCH'
        'Xwv8?{+2(q<iqD?rBc4XWraPTl~JG+4R(gqL4%#FbkJa@4KW=427DYj+=&;0R7sU|5K`p4r-Kwb1L+_|&IMwm?5Pw2R80k%qMI@VC~`2<0g9bgbTwrUju5C?'
        'x~8}vm2~0M!BDY7l&+}k;SK^dp9&R^D<##BYPxXR5TM)v3<9)(0xeR@I=b}rNK*u9siQW6h9(&7hH9J#qr;yeP>U$k!eFS_{re79?5=hU7Q53MgQbTwL!j#E'
        'P*LfMgOMWlm}8(RO`)jaDasI}r9nt@DM)eQ^dU%*yW%~l^sHl8^3SDWO^K~yx+l}YmWE*sPb7w64R<R3vXV*xxzpa0Ta$4H*nRg71?={FEFyRGfH4R+hL!Zk'
        'uCUGcw30ZjBu*=d(@NsBk~pm-PAiGiN+PwANV${YS`E{7jfU$iTJ`Xc-Pzk0p3`*8meDY0u}8GIvw-Z7yS&+9_p=6^*JMn$Y<L#^!?ldHWR`v6Uv#E?*KUvq'
        'C8<~!?7B_=s{eITcSyx{E$C&{8vZf~|6pw@@i008bHuDvtV;i5>7Bb}8L2=*YZi&0%O)__?5yPy`j&*MMPC)*l|eVxc1ZWt09lyXC(aCgnFMrLG^<VKx%cq?'
        'QKn<NV!1Z$H|Mza`%e8#cdi+yS!a<kcj@9=coDZVNp4PqzRQ5x=@=$8b7?|3m$jB`FT7r*58eAD{sV)_*9ml-wd-K6`#J#9nTs^*kzE#0&4KX-sO)t9ps^D#'
        'q#@^sXD)jLaFi{|a6*$O3B+5~EL$D{?*Z@$MV*|QP&Am_v#5d~NYpY#se%K|*}4OG%OrjS7VuamGZtB}8a|n6`otx+2mY^G)#ct~QV1Z71<EJBOocLC`rZ&?'
        'y$7?zIG}rx_;$5oO<BHq#-D?qWCpZwmm_ylX(Pus>%J$Ew{6d(A}&A+al-dVm{qNGCZ7X}p6|FYm+8f?o|y6)R@uH_mtQB*izjBH=Fnjc7bc?yq)cLwVsFEk'
        'e)W}={{!GU!4m'
    ),
    'instances/I007/medium_04.json': (
        'c-rk;TXWmS6@Jf5{=*KRq!|h(ZoDK<Y5UMll9@R5n@7b!;97!25)1&!QXI`Fj^)a>Y-!xO&P7dY$FbccmfR+_WyzLi+V}j3Mxe+i|An3fc)?{s04qJp53-2e'
        'J^Ov%IeYd93*yq7Zy=Own#NQO*Oe-^G*fTdy3xqJg)WgcU#q>?#Be#+e*WCqSZ&|=seR|^(e6Qe`BCT56=(G}8hihD?|m?y%ZJ7_)Ve#)*?HK$dH?Xm=SN>&'
        'aUOixdG)Zff3<z%v9ta|d-JAq{a*L(R`>qrXzVxdeE5Mrv||9Ey8f|BU@6AbEY@s&-b1pv>^xm}*8bAIw%p#l=2-;m?d84By|wN?p0!su+M7STe!1q{{1Mgl'
        '2KxD%pT9xcALf)x`s~two-g!%BRy809qv5oHy!Tmde-Kg&BxBmM`L<^cKmSXIvDp`{$=^{0A>|yx<w$)tER33a|<Az_Zp$OKh;~PXSn_OwzKi@aPL;<`sJg`'
        'FLckYv-;HgJp20PYGHzZ{qkCW1~76CjOYUkr0@QIZ#bcS_gVMuPcW`?@b%H&li<*^!J(UvhvPc0UO8L$yMJ7Vp`KfVLq8+~!Eew>_tb?CU})rg7lCblW~o20'
        'v;DmN&&#?;8fNcB!sQn;orAA{y7zg=*|Rg*7k3UXDt&>2y0*91fe@e>xTf=b8^V&n+B$%cYTx=62*OOiEPvWv{uC7Rejgx!f!%w%&hC1UfFHNBdbPW9lj!Zr'
        '7wP5E>TWJ~9`@|Q1SE3)^xfgkcY~P*P2hEC@^HgNFg*C^v+ZnL@ti~!jO%Mpap(4$w_v=FVXf+_-cU5q$u{9PJ0ce#@^d2|btM9`o<7~rUO5LV-Fth^)*8gQ'
        '4^fZF?!)$9|MvRjm!28FH-XsU&a%hkaOVd6bT)1gAvRWzHm>&IUtQ_k|K3@DIOyrk@0-Vy+1YvlK{=dlZ?Ao29c(zOdtS&wr2g;PgR_2s?hHrY-5rebi|AL4'
        'fLi&qv$fM%`^@=@fbyGx#PZ;gKgxafzVESpa?ROaA!e?wL{|mif^^aSVk5!|!qeHm;w>4-orgQOoF^Mcx3=5QR=Zz3h>GnY_b_j)wV!<JK?!^Pf{trdrLH!c'
        'dSiN+y`e>KG+VY(Rc%$VNbdAj(4gJzVcBX!!`Au2q?@U?zCPT)(f<36bMP5x+`hRrgca(}HB}SxyNyj^H0PyoXZ<n^%k_sW4LJ>aE4HDyn8RQiXv_;tFfmSS'
        '#!SaGT6M+5AGNRrG499r$-AF`4R3o%VPhW8=o(4a0UN&s8^eX0!VD}mY-%%VV;U<>!(DiOgJ=7Yyr>>&u7^m`)TXNG_F}-$IdJj<U~@y%%XK6=?i`FX31bw~'
        'XxUh)woG>`4H$jTZ`2>h$wu`mR$zn1G<SPJXPYg}ZkagZX#)z5^OGZm^}4_~y_!d)0?DI=JX*{n3!C%0Hl&kBRa{paq!)luF6xb{ad9a?67u0ZuDM{XQIq=m'
        'fh@MEFTgIgyLPnaRy=!GLW?2d_7SF|y$9qxS}=FRx`0i0_9dF8g9-?8e7$KjFc^tlOrc7MK!XA(O7Ofsd46^h{r4^!mPD)0_6vVuHAgnW+iSz!8DM$8xc_+&'
        'hs=lD&M+1AOTpjQ)mjY=x}vdjq+mkgxG(($i_zTCpC2FY-fI8*MrZrZ(ZBYO?rj}y-EIGP2XOuhG}C4#!1)uuZrOm3?3Yj1p(<@ZzUSpKU!fMrLLs?)p#%R_'
        '?HOq2g@WJTRopaeklrw>dPB8?RUY~0?+u@ZA0|hJ%_x&{(54(`w5eJa28-q}FNQ2#@_!&Os)S)abhW8#bFJnmMC2b|$cHZph2WLRu;nVQLFAf?Nw&*T+odGi'
        'A1OMG3|4f-BLuBsv$>kTHR$TW=ssxZQKTC1br1^ym`nLY^#wNd1v#P+FQ1h9QQO6nP+v@tUrv&r;-Ikp#jN^^jL{#}NII$LFGZujET4e>#RUD!iTan5^p}LJ'
        '`b%v3OHqyZlhVH!wOu)h_^*uCU*MDU7o<e}%USi8+4L8q8i^;Be=1Si@=53)lRkzHkdhn#={>;#axe=l#cb8R5==8JTWP|E-D>DILC6J)js7137xV>Obvu(j'
        'g+j0wDUy|%?lvax_7MX8`+9C=lMA;dxGL(Yu%j}DBOeE^=cRCSuhLQIgHND@Iqr6z1;3CHf0`oTxZ7bC{9;!9Q*5Hg-A=OLmonl{vk4tH9cRHWXT+Z-iD$%L'
        'j88AU9C@NEIL#jl85xw0#~|w(PE%}WWKcdHgRHAKO}UzpLFIT1vaaJa1z*;EtZ+OES(kE}nkg%V*uB_y_abY-AZNuHQ$RIB8s**%t-ah?WiIT8+&TA}6v!I6'
        '_acQ|ZVKCKv>a1w%^B709K1fQ*6UvP0048wP&CuH2x?3#7gWtQOt(`2Hn@8>tW!v|;B2m9A{R*;g20L4<SP`pN_aJkMXnI;Cy87k?CgrfiQ#p`7m8fiUPa)-'
        'DX&!K!q!R!t`xq;^E_AfUkVoW=aV@{l@SH5Af!-%FLQ<PH9?LF9i5>lMMuhIPUMq^(z?0kQj0)yGL3R{?v#XS#!3PgNd;w@lccDRBaCIPlB`Rm!0}Rg4JhtR'
        '>tc#7Jja()jHLOFCJe2gBypv%s8S)?uUz1YLTVjo3pu5iX{6IhlXgK+Rwe~5?OLhG@x|04&@xxbu%>C1P8bOiy_g*7v~EI)6T<yqJCUgQGPMe{TupI7+IW@I'
        'QKm$U1PeKZq|`J<i3Op;1^=EMsRC_xq6H^4cTuFF26oiVG}2LNXhBI~Op)FdD}5+Lw_|GRO1C?uj0CEWqlD9?m^h_UOF$_<<WyS|El*R!lCp@?hIGo*ONptB'
        'B2Wshv>v8xP1Nj7$y;e-T24i|aLh<>E6fzD+ATn6n=x%~N>SOmd5bYX(q02?0y@O}o%Bx99~WUaq!u^gQ|6H(^GJz#WQJ{pnJ3T8lV|41GxHRfBSB#1DKPUC'
        'n0boKJVoY65Se+3%seG#o)R-pi8&G^W}Y%LPnnsg%*<0hv6aoUFHoL6=6Uuo;@LfuVJIIaTVx+vVjo&&A6j7_8a#a(Ikw2mwa84h$jr3JPPD`v4<%-zC1#=}'
        'cA{lwqGje-C^Hi+vlFc_6Rj{4tuV(zg`H^R5UI#Mw8TEN%s%uOD_mq>Ga`EwitK(B*<}iijrm*7oH57)JX|sGjF4{HEw!e&PXYNJU=BUo3_T0c^SFq+iX(zE'
        '$MeUwAROC*nBBtgga6bs_dYoatW<>1X`ZI&vvXAO!l$H^YXl)VnWP+6K@(w5yAJ?Ogcj`-1DYiFxz^|%0BDj41#$~K*s>Hpl;x>N2^`v;@nkr(d*?kklv_Lf'
        '(21ONQIHC;nvOsk14oL5Bgflwkw#9WC`iRvq%pz?qmk0?4ECVLjB=qy4vi>KrC6vjmW5d5!~~@DCKqYsWQT%Oju({*M_>+&kx0X*FBGIjD$)|MOu3T@P38DW'
        'EAe@OFT}5YHy65RKM7b%RIJ6(Sm}aSM!+FZDK~rjNZs?91f=D7q;%;@Bay~Axe%YITulWoX-QRLfyOwp6fayk0cnhrT&U!*BPsb8VzI^mD#bc-bYP4Gnqp14'
        'i|<nOvJfve<xYD)D(HSF$J0)V?a1K+je@%^EX6-+Mca!{D~Z!e;<S=Dtt3t>iPK8rw30ZjBw{Oxm^&FJZmPPeG)-e3H^^7&BeyRsqh)GXX{yt-$Fd`50r`Zx'
        'y!oX2StHJCa;m8*7AD_T%i#r8vypw#n6OQ~i9D33iZAF5oqY5EZPYMORW~v8!u6)Th}>_fP52%_M_>-A)hezAA4TuoEz5C5<XXe1|136wxu&PFiO35SYS_kA'
        'WNDzAsT*kUYJfb<Y$Iceyk`PB%&WCl=vjC7{!y-HyNXSn^qVnE{bQqXW-!;3(Q1T|h3?YzZ{c~|&iJ_*O-x>I0d{(ZQC(da6VB!Ff^NCjYve(D8}+|bF#a}z'
        'j?;Pr%ne=#fO>PGR>QL!22?j-yaFm4y>Bu0;srJN0<zRa3jq!d6NY0FKaL>YYAShg19%UBj|t-V#F!w#<Q66hf*@YY1fdEJRHqvT;MGw7<ygRD5lvw<hnqH<'
        'YT3v{x&{8P;o9PGGR_6y#scBfzf6QuP4Y?+gg=5=`Z%C_3E6tBiYKtGp0Q`(Cz=8+%tg<gL|V`Bt%hxJ=zZO?h=_C0f(-Xv6KYMWoRJGa(XtH_=29)x`x@qi'
        ')x?^9LD$|!-peVbyk^&7O%o;~2DqGWk<wn2G5O{jOaBMhe%Yr'
    ),
    'instances/I008/small_01.json': (
        'c-rk+TTdLx6@HJD|4^DIkcRe5&y86>S&EcI>y_3kzai3Ux(g_n>27!TU|25_#^7KZ8|28b*Go3B*NYwR8XRS1W3Y{syzh_5(!<P?|3Xf6^~`iv*IXeFk<0@y'
        'b@|SBzH_STbWLCR^{)_0ShhJ)!evFrj%E|fC8m-11YMzhp<Z{v!qA+kzJBd(u2t{-RK54|c>l1v^tASL#ap|JhCciK`Ok+FNp7B@mi>9&-gfo&<D)kZjvuag'
        'Paf9ZZP(skuikp*ZTwi>y6xS3RKLGdfBXOq{pQ>kpOY4j353ezOO?`6%!wJSxnzzp*;?{mZg}f|uHIOxZrxyrfL>iXs6AS*|NT{UZL_-d<A=BF-tB*)GBME4'
        '-~Id@(*7{3Tp=@y|9U+i{6|NuzB<}_(datb+h=IA-qthk?b9KWoEbjay9wZ7<X@JSn>2N-5r<NoQ*EMx=MGRDW1Z05F!c!vfU6I7z0K{TgFCgG%g4)a2*dT('
        'Ub4?KAKtE|M$#YN-e_0=kc$99nh134`}e_g>h}Ft_4_};yxQTn#|JN>Q!hlPZar(wtG#>Y?L4mkaRa8ZutukTK_^1oU=U&I!Uq8AXzwz3o19*3Osws`uKr`0'
        'FsH$KkO|9grfY}afa~mY%V&l&-Vk>dFDMOxqq<giH^3oa(+o}R^)93(rL}ViDOJ7mJva!Kep$L&U%Cp4vHzP4U}F8zzPG;-bs)^!Tf1Igy-oG@<%^ACZq>Jz'
        'YTE%W7@(Q+r{_m|&zqK-T@ZEXV!WXdfSVsf*xu#}3ld#0eyo||-raS!VAw}qtFlTAMFX8&8~$@+asi{TZ#1I5L;%b5sb72N9j?|N9e6wIkmn&rfhYUh)xZ4p'
        '!`p`pCLB$0>}YR^d2+OO3x0c>cc>7XYsZ_{1NzrjYma~MHny81nf;I*CbPHm29mO6?ckugvH=+0+5t;h$khMbcyb|3(6?~>{C;y*Sj4bul+^0g+Rk2W{hId;'
        'B^8E&jpfPHaF&Pgeh9pMal?DRN@1?A##aUKg6*RI^=8Z~NKfzm3R^O;cOLEC@m_2m-`TCcTC0EkBrY~%&Ny$bS6_V3sPIvrB)Ft2W!18XG1c0=p@$e&#Z`3G'
        'RTYQsoood)`~4A)s~Q@1#!}<{PQCN((feD~zwLR4*FfXy?VT1aZn$KrHtg>%wkc?WZQ<U=GE7S}rYyF6YK>N0Q}H?TWDGRK5)&YXDP|jUl2IuuHojEB4&->4'
        '-&dc01sLpj=>cO7PZN!9*Aa~00Y+=#_5cG*4cpqZYD{6pGW~@Y2E5Rq#Im|0T);@tR7=%}yAT1o2tl3)Zhnfgy^dzby~B=>Fh{Y?ii;J!V*5vF1oV6uG@QrX'
        'L5YqPIH0j8+$`x_yP~-j8^<DTLcuXM-ceXK1m+PviD(6qMDt0skVFo)=ZMyFCy8`iRt-7|$S9YIp_`W%BTmA8IEPC<S*MfH&^VCAwaGl3V*BgI2Y$tKu)-~d'
        'SlBy2$457vV{U<M!<odkZ+%guX|n=?J-%$21_qF}i;1g*C^aa6;tr0H@v)h4^zZwqRT8avyKlmU)hs;-@2<B_XQ0LY@&7Q2EzeuWPHQV_l!Cv-28OU<9Svnr'
        'V+|*fj2dfkIJ6H&tJ1`|iffKcH39r$5jCtPL|YA~Nhm+ykM2%Ge<qa*2UW+G>4LtdtrG*xM9xt96CMqpS|7$c=0+#TTog0c4%AW|2Lqzr+Wa`AE8!26h7Kdr'
        'Nv_o*+HA$@#EAZ6Qc1pPG}<uE1M9d1*=a9ygD&P`(1l_b>`Mv}`GOUqFn^$zXPhX7d!vzV&Tf!yH$T*0Or^pD7L#4Imj}~cF2)2(7fwn1f*`KxQxHF$>#Tmf'
        '|9`H2X28ss<LakQN&V4G47+$5>Swy-e&)1uzs(*M959;cxQYckRmC7KB`-yG*+!W&N#?Qc52j;Mspu$L0w^WocXr?AVh%KJE&MG#!S{BFQ+$!|8PI1grrXgA'
        'V#Id`Tf8EkeDb~fq#Id3^yNP3_p<$+bSvnGf2Lpgd)Pqw<ezPy-N6z))dcG0gznRW+{rxXH-~yT=KAy?e=-mH&7xk8iatFkwDTZTulBoB=Hf!<IwpIYlf&R7'
        'N_@&iJ#j&q^^b|@Gcj$;jz${K)23)$KY?8}eh#T6YnnF8+{rVgmdk?S_Oz*Jws{%Um{KNH%{A@#Ac*!1uM;O))SACz00_T8G8ri^$J=szTBK!Y<a0BfDoClk'
        'U}T!lfkH|uMA9l+e~fh}8h57{w=GMtd@klCnIATqkz{_aD~?LpQLZhUmvVCNtOZgEIK~|*2<D}v9IrqjFQxb`wwRXkd|Rd{rTbzX3${Q;0Y^bZGE$bGIGT#%'
        '7jsg9N6TiU(R|OWh3O~?wMa-2&A2miPD=3!k<Lp+KDBeeB-=Z2(UKA6qbS-UEk!ir&H!=VKqfDZ7W)!BwyH&IMwF4Fc#EVIu#CHslcjv7XWstCBU;v?MI%Z{'
        'QM5%$ide>diSTZ7MxE=nvGc0+EJiHF2cFq`0MY~7Ob={R9#|oHV4InNZDvkQp~Ap^76xY9`^?zsI`GWgz%zS4VX_0;%nocbH?Tsvfo<jowwXUQg^C0FSsa*c'
        'v6rnFYH@n$BjqFaO2l?6YDw{LjzYKn+!p~bG8KQ6iIq(GRC^Z^g_8n|o)n<iKS1k4_+c^e8GT-o<t+CUq`{NStWY`r;Zo2Bt!e+-H~zc;U9x{C882L+E5o{S'
        'nP|@<|5%z9+N8jO%09pqRL?;uW6u);i*j2p+gmIMeWVs+&jJFAnYI?ip2!_7#_D*1#jMa`j#?B{v(S~NPr!nLF-TDMG|<IpPG~gS)o8YjO}~)uVl&^?W*cvE'
        'oo)I>co&;A2v=gQqivapD%yaFsIU#ZidEqPCPkk~``aVY>iW3KKd$nRtNj0bmA9z?Y;38-RxI0`!-oGl1%K>2X2sU9VyRQ2YhZp|@XE%nB4XE-d_#waw1jGF'
        'ii7Fbf(bmYYA$jwn<K7GEW}tM9ZwR2(Dz2pBEv*Fu`!IoWy@Va{?~ycp$l&Wa7fj4tVgfDgAy|#<&lquQRD6xfvu@2Y$N&}P6^YOQ5+3)vx$kCFP|jAvWv_K'
        '`nnPfm{Us??rz<$yAlDmj%`B6O`A6P(lpLAZB3XJgJ;H-wvD=%`F1Akn`zOvWhhPnjLPc#kbE(T=ZWLDm*~a5iyGfy44*|XaEcfJ*L>jw1-4MdV7NS?G8Eh;'
        '1ynYJuZx3xK~_429Cg7#z(d2-!=Y??7(u?3R1G@_q6fr><jnBMkemhM4yFo%AgpJEx(WeQrwkMLYN+v!HTbcBCNP@CmWw7TF0v7EApRv>T4))Qd;)$hP=6ZD'
        'R4CP^Z>Ax939K}D!0-ZcNlC{e*j3NC)9@QjfEM-w3n!J91-@dqj)XoVjzdM9g&t)3Zz`#!Z1GGk1ui<SX@f1*X}sJt;#gQClSDg<*sDzwtlJNmWrHyaASFVJ'
        'RP??Tl<|xI1^HcV4g'
    ),
    'instances/I009/small_02.json': (
        'c-rk+T~FLd7JXl7|3j&tKx&-sc7INuBCWK$nnaq6@`hN;xC<!gwjJ9|U@}OAK$avVpscdVWZ2nFCPT8B31qdSgg^q)?)&_R9o%$3<uB|lm%H08SAW91jKTxZ'
        'uBvm-J@?kFYqzid_BRN{Ov@NA;j&W1wq_C2A%-6N1YM<Lfl+7P#Be!Qee=fMSgqdwv3md2@!nx|@mcNJvb%Z@4PE%-`Ok)9ac-Timc4cE?pF2AlcTo}j~^|&'
        'PaoCZZ`BTNRBu0b*MF#P-f?d|u0PnWKY56Tes}Kk&qxc$077N*g-U5D#`rYW95Tz8Y%aR5*4?$gR&Op=H*YdTK(8+D*B-Cc|M|MQx>4Qy;lsN%_s+jjnds=J'
        'Z-4q0X@8ngu9E46|Gb&=|D!WjULWngYz!Uk?lH6(ck{XX?%5EDPY)mM-U9F-^3RJ)O`1il5t~w+RV|`|=QdCrWrHx>F!c%YfvXR9+>NcH{kyeWOUFxZ3Bz?)'
        'U$M{AAKtAdMv@=i-E3F@kV^nUnh136!GXV=y8YmF{lSm0u6Fp%@&3#3(u?7xo6lS8YVY5>+fV9$UWcVDtl_1f(}fT>m_(Sm@Bx52+PebY#-|n<3u`-Xs{dLd'
        '%xSRhXTs9ksoLS!;5z%<@|od`HN>64^GZYDu&&jeb#MsSG(%H+vjb^KX>A`uN>%TE2M&UzpBJyy7q5Y0?EfYMSXh6&=kBeC9SHJvS8vo;?ohow`69EJTlLMw'
        '+Ln(C259E|<;BtNi>9UK5JVk@7;m@;z|D^VY<FXs1&MALFV;+P_ud-YFzh3*RaqsvqJd711^+n_xqwm7HyTk-B7kN3)UUsH4_E4s_ucI^$nyXr-;=$q>fiqU'
        ';oTz!6O1M}cC@?5JUQCE4Zq!uyHtpc)#HsDKK&ajwI|=Z>s!s4%znTQliA&V3rX3sw!dFpUIz?!b)TgyWa|HJKD`(u=vg>^@u0aXC}L1GN^0d=ZF{%2cHRA&'
        'k_y5=VR`y2nB@Vy?|pAy-gFOED9nwO=&k@>P%i3UZA83+^mGrF*_MIYd9-`ieYtUbcc=P#wf@!9sMw4-<Gis}efb@u!bg3A;8Ia3tENfx$yW7-5u%$FM=7d~'
        's@Sx4vK`bM_h#6Rs%zLDO^kV!di$HBgWJ`A?7D~7LF4M3?G`O=x@4*r)OQD46g0+4xVydt%VLcs3oV~ovlYisJkC5B9SyO>1c+gZ*~XltSIUZoFITV)IUeNq'
        '<)>c)20LDQz?j8TM5E<8gz*Q!Xl>jcU|_3ZOPf;lNvxQLxAB627aNpVR(FK+87Z1-sv2?TLqL}x$aBEWOHo$qXm;E`><9^K6w9bMSSeO4?<fs{o)3Zs^SC=G'
        'DPjc<Xe<ghOFGA@Ximk#kw_cRaEy+16qZeab)*<av;&Ewxj34SBO6<@L~FSdM@3v#bvg^kC|8JHG_EX!oP>Hfi%T9^yOYttJdnk)$Q+zvduzx0UdOY)%x#89'
        '*gHT+XE&W=Zh>vxp1_u8eL<vYvjc(}Up5UL14!G=#C1ZH8Z<yr2S>@+==2!+?*r6oiB{d6x5370h8~3X)>@}C&|?31e;CD<=dEL>Rf-y|;P0`HA#AvahGf*('
        '!*P^CjlDP=sDt6IG<L4y7$cKS0Iyj@4XZIxso^vU<OlpII#Vz%ClbM+7O`nKps!&Si4JB$XDIy%&W2B|4`Us3qZ4E%jG1W%YO1!40nus|KMv_?@B^h$gc->='
        'chw}?OvUWPi2kJbbqLAH@Rczhxrj@Up4NOf>|8E_ozHZ^zN`?DGgu)Ca|lKg{AejS8V+@Hb%S)f^?~t1A`zUh5br8}YB2F-IU-Q9a7yB5^AYUAX^5Z9bXGq)'
        '{)?+G52k)0D!zPL;%B0npE?Ec<u0i&pLXiEsZss`qZziNm{6%II&mm@DO6<}ZO#Ol!$og0os&p}XVDfwDG_h5dzp(k(0FR$mGl@t+9ghjNSG2_l=@7?WIK9('
        'jQC-{#4F;(r%=03TFCn0pX!r;FXiu~rJx`Fa-aNrC?I{(Pq)u*e~X@K0`+o0_vu0AWFGXJLcN@FeR_~RnFswQQ7=bDpC07ec@XGV`>m9jXsOI}td(s}4xN)I'
        '_9++j*hOW=J0`;S#PnJ^AG&y+UJCd1<JeK7=a5=5r|9Jrck)cC<+5P9HDxH8Wn2L@CY1?Qa||mw38FpC>%@r`w&oSQoRsFbxSW>~d=e)!Ql8(-$z)o}79tn3'
        'Ql8JaWCCXLW^xHB7djil{l{o`qEUCic!AHgR8q?FgmO74$1~3rB;G(aC&~Qglfji-@3ci)3P?s>Nu{M+I!aOI>rq|?K2d425#AZ_rDxuvc#DJ-v5fjsC`gHP'
        'Bqtz$BhKWdJnu{<Bc<ftiHnl5O}Hakig*f=OqSAoiA<&>nJ1o3OQ}A13-*m5B}L&DN-1I~^hM@Pr1Mg`_Y4>AZPCUNC8a3dA}K{Q1;q?fJl!*Kul|TOw`k*t'
        'a#9d(k&+^kQCC8=+niMAx|MfcwVt(z6rX`t_OVk3wwWB*W@=!CQUlwR2ev7nnnJmO{mc!_w)d6%0hu0nWoF=&y&sL~fo-M-wwW1Nq0GQGvjf}Ao|;01f&DBD'
        '%(l==DTa=mKKhZep{Gm4aw=*`@tz+Ap80cM2f)lk^oAzVGi4L)U5MpQ3Xnf3K%swt)`#FNW9$OGYf7ck+`W(n_cJp><@j4n!8N#=r1y1#y9O9a(IG)+4nwl{'
        'KpC3f@W=vxbD9*|q`;!~-Uk+S(0(u@w-o}LskVN0vMK1$8#eh{0)b7rt<5&hq&nM-bn^n6X`#&w^;6K)!cdkD3ED<KP1!v`7o!=W(R3H1g1)qAls5ETjAq*#'
        '6}yw^V$^HKyBMWmxEi^dZ%akc*!oOF{jKj+q!$+uDR@NMKS~m9vX7hn<7WT3*?%3Iy-h!0VN)fRVp_&5*1cCO_$I(MDwc*7Q=Jq&8jd`8h<9%NBabj6_t710'
        '*<z}tDK@5G6~^$KsyWEHVvINzF%e^lig<$PguY917U>2m5(~pDTsEC~<b6dr5_kxX01m0eA})p>hx-j@Ov)k;4Wq{MU<9@%C$WX-yE!FHUr@0%(9I$SYQB&X'
        '2g?pJ#_20eFkx0LRk-KvUKbYgv5VLubl#L<kuMDWOw-o5QPFv3T%+6Qf|+k;g1#9heS?PL_`s;F&JCq5#qk`mz3V0Vu-`$A?=^<cBA7TybbxEVgo1oqsG>7m'
        'o=_Ru?~(#48~#_we!d_xnLxHWZzJHLVd~*fIysCW-%6^6Z3NK+;zKEUcw{J*2IDrS3W6YPWQ4j30aPb-1NdsF@!mD~F^|SEn!%=n#w!l85V0ZtC0v?s8IwE$'
        'UM^678keb1szu*cL-;aSY4CvQIpmO15szR;J>yKlZ!`{CSo18LR9Y7JitgAFx<G83iZ}x!$nf4?QcLN=nM?v)v>n3&TdLi7;c3J+u|_6{b{4VMoyOU)7ckQT'
        'V-!G&1vaVZ9V}?-7yb`(hjAh'
    ),
    'instances/I010/small_03.json': (
        'c-rk+-%s4w6@IVO|KVz$KpLF+J<R4QQl+-qth8C>4N=S37q~EEJGO_wW|0Vilq4jeRB5tVx^1#ql4duMs;h)R5~TKh|A;OgW}fmd^ju$i#=gGu6Z%joJOJZ+'
        '?{~iQopaAU_V~)Le}z!Ow2X-|uE-j;Rg0JoG4#YI=n5SRjXDb^hRccC>(}n)TJ7FXwR<m*_YZ4JPwP)t+_k%C=(FFS|9m)+<ksm*#arj@ZP#u;K6>-u_~DBC'
        '<YE2YcK!YJ+O22q#*ekF+wRRrjr%)|#}ClZZ_a)3Iceb-K&V2#R46Ukn3%z;L*^KhttI#6hP(df+Kr{!)(wUT=(VMT`lI#6-(S_%Hfviyet5g?-u@@55FP#e'
        '-Ot}4^$)Z16*9B<uh;Ybe{{y`tE0Ua!O+p(K0}*zx1PCgpAM1a%<$3PO#lxg|FX2)q^V(**p%X&Vi5&Aw}Ijq8-(G&)F;RXu07awH@A-t?$mECA1}Wl4A)(I'
        '$v)3~c)OMwNq=~IBd`D<7XgGc5$N3a@BQV}?fb79_kV(Q^}}zE4_-u<UWhK;de&N3fA`MadEEHp1}tS^jV}FyE`+$jB*N5%4*=BB-evGMIlUMxtna?A{bQLh'
        'r@^|P3CnM$>xbWf>+EyOXNEH#h&ziH<Uru4uC?6_a0u8mLsNgf3u#Gd?Hoc%)$V)`4uYj$maaCIu7YCh|0V-i*m$(>?r%gL2=jK=t~XY1Q@uU;VzZcAjjg5n'
        'wvP)2Xy*Ls`O)6<rlsZ(L>-10Z@37+&5t2$cXNdWiEbD#)=Y8t?mF8r>?5yLMIpMZf=-SF|2Z+afKk{t8c|OofMxnLuDx>)R~wHG+?{pE^AIE7ll|@5U;g^x'
        '?L!6=jwU#Ew70}OIoi7gzunC{REW*B<IU?n{p+js$3M6m+s&EGe#j1!+1+^qN!hY?a8O&>01S8SfTb*C>VIxLxezAkSvY=vzqu+bVpugwYV~S;XRp3~&HaXw'
        '3d2BQdGa)z<srNud~aXeaNn;|nCq+YT>-qHTr|GkjClp=>AqiKTLx<9(cT^R#pdyy-P)_Q#@A2cVl(E9^X7W(#rKQ~AN5Is%bHwKOq1wSt?CUUL^rFBtSOEn'
        '+q8DF9n>86X4sCRtJoe(jeC`P=i8(Aw`zaea}Te9#<kl!En3`k$y6+;?+&&oXo8h+cViirC4wc3EuUJmWyg>`&O8|%4Y9-oh+&G^#+;;AE3$<zRj~~@9_IJe'
        'r(XdEJ6?Lgn8VXVrR6$;@jJk1ZQLGUV5?zEomTWIESrY6@xp)?0!l2aJHq*lWK}U0l{gC#po<XXdEn-yD64feJMJBJgoHJ+WmFw3YgNlTN+Y1>!=T|j?hZ;c'
        'EW-hfMd4;i=U7$MsaiM|X#*OLvGI<=vMI2RXh}pnkR+N<qJ<=~u{B53mODwL;fkWuSwKd<Omxk-ycls3>fszNdt~iSMnm&J7RMs<aEk4(A0K!f&%p|}8De4Y'
        '03Dy*bdI?Nwsm_FTb}hrk*3WK2x@%AG;|CgZ8sCw2~ld$0L2{~BjaN;<LKY_QL80db9di_8>?A*5Z+yHoz6gu{p0;%6kDFRj-6I13R=P6VjV-+u!e@RDA>bE'
        'ltIB>91hjNXjhszS9Oe$sV0EeETX__LR4xvO+xtre>7(r#<QtZIH(#n4F~i!ERE=3CUS<-pYUw>)cP>qF*iCv=A)STcA%zW+ZYh7R`KJIu7p2O8XC+<C%LO8'
        'QD>`WCr0!qlS=ZJa;fN*aUNO2Wk^qJp&Rz-XbgL_)CK#JOhnFLnaIo`809G^%Hh#ysGF+;((TrV#!IP)0*lG6;%5dEKV66klrEi?_@%h`sZ$U?o$suEeEff|'
        'es;jrkEdrgcS`CP(lP8};S|)*cFFzhY3F{MBITbjs$n~_38kv46Ni$QB4sw{b0*0=*1XAdPAV0hMSB3bOuWJFbuQ*W@Yuqu=?Q+cOPu1>kKZGG=3=@XJwHbL'
        'uwUb4@#0e`-Y2bO{qWE9$-kHSchXwW5C3ex`u9*l`sAN$pWgl+J=F~A<%sUngZ#-n=r@OYIp_NHpl~t|`pu$V&Wb)gD7Nz;)UozkD)aGTlkX^Wo1;VLBuaeB'
        'MLlsrp7qX&=v^_rmK%*+JWnr0JNpUjDDi_xDVx*ua)vv4rj$xWFx{FqWYsb*gBnxvq@p^86`usrp5b-kM2lMU%5zRC@)@4VNu#;=ycEBY(wV#ztC;C@Nh<K+'
        'E)}I5zq*)`is|sBX#X+RooC#eOj^qF1tcAxHky@2d9Y$hD)PSMb5fqamQ72AOwY7MQi@2%If9Itbj+2Ml;eq)APD>pFJ^!wAHjl@>Pzo<ynACQ&>KAFt75Sr'
        '@xtV@QjQ196s6wP7AB-9*g_#iEaSeEq!e!<Q<6%>c<SWxy%QI08c{|HgB@2=KvJ+-Mx|K4kSp~ew`f<3wu~qng|QasC?Y9#CEGJ^ukwhtwP?o(@=+9OfsP`M'
        'aZe(w+niA6x|MZ4y?d4-Cgi{?dzU{wu+8+qHZub&lo{A&c3_*?Q&Xrou%E?&+4jCNR(%FunICv%q4y(kV4JytZRQ77C_k{x!oW5Qr>0P8U_VO(vn};filGyy'
        '&wQjp<gpU5oT^fmy$463r~TX)0WdQazmbVG7==`O7ZSyj0*sy%pwvG=>qGcfG4UC_Tgqf|+&z#A_c60V<@j4m!8N#=rm%wB1sKZETP{IM4ntYCDwU6pEb=#{'
        'X`xLISkTw|z=F=%k7ew3LSQn}*3C{P1)aHXGj=B+u$gUZQ|wEovq`><7g)>*E#~PX;CMF+BLxa8=otMJW%mMIZ03bFbDeDpI?}+V*T#3TS!ipsjW_wuM!hb)'
        'i%lAWE3vDiZJCH#TAzuavkeK8?LwsF5o!PMNVL5^Zu5`Z{NpzNf8XY9dH@TX3bAC<GUl-Ey->j){I*fGR4kjyl;|;V>{&yybGu)PJqe0EzwFTaD3&VQn0_yq'
        '!1IdgAm_3%;#kB)j3v_WB+&_dbL1@24WtnZ!z^4eodx85A2<?v;EezdDVm10=%a7H$xKKE<e^~{Jo`mpYibHxh`xza#`JX*TLs-LVxZ>hCrPmEAY+2Qumlt4'
        'lya4Ow(fOa2_IX-7NPT|4U2qf=x3U?CXA}iGvk`upz~$EoeBG9nDl)aisJ*LiZVZxxtPTB#P+V2>4SX-1>a!|pG7cnis%5>eB}iBwop}PxICc>wA^JGR5twY'
        'i~W2-W;%szWx+<kL&em?p<H?xLB5q07261+2gHXm+2N6)Ob(3Om?{W@u#pk!Dg;oO(hcCNqTnrS@M8f@U^I(O2TfERWFcZh{L8q!&@v`@1iW0J{sfn)P>Mz0'
        'O+)w+SP6K*^dfRdS;HgPQO-Ei@Ec8l7S;j_CzX~3zN$O6ggzs-O+}oA5oCDpDk<e$=}bNaF4~S^fi1-jUT+$)O{|hhqMk+U<)#TX>;=rUz!(LP5}{2hdgBTj'
        '`NjVNGT&`v'
    ),
    'solutions/I001/01_large_01.json': (
        'c-rlK%dR9za^0Q)|DkbLO<?Lyn7O%ogcbu3s0{%LDhS%K2Z_9yajSCXR%T2-svm<{P}+zPDG1<}AS7|2jUYj5LekH09-pDejJMmdyx!B@LoL)8O!qxuX8t(G'
        '%{{_BGJg5TfAraB52y3`d^tV*v(Fy><-33VXaC|)|M|m@ZusHpXZ7a1`&6$!tzRy6YY>a#(MvV{Q+9@@!%J&)-hI5<&?ASc!;go{xxNPe^Xs3VefG=lU+tAo'
        '^@rW&<!WC1Xavv4T|+H2nzh*eu$@Qf(QVxv&a1ZG$Mfe0`jdwrEv~+EDG(E2w?Eg%&4=~=eZAW4KR@uFJWSVrI<tMaHcFLWJQj<1v3iUPph_)>{9{S8GKT;B'
        ')w21V)%<z&+b;h6;L<L5D+$o`SiRqVevoh1Sn_3C^<`@+_ZSukSK%?B=5_xuv=Rw`egFY*3Z&ifj(%80aQP_99ul9JcuIg)G=ETuq@DEE{g9gBLLQx8LPU>#'
        '*-MV1(Fv~$iGKhgg%t2Va3)DrQqp52l}dvD1L`F0gSTlmeVca5TlyZARB0s@j~o*v@uN$u+98-i&Lw%;NjnJdsO|c%u8wV&uJ@<s`Ut19WBrRueL5%E?Ca(#'
        '%ZKgp(5%+y)vT+h?!k%hn{hI28#aswt^K>jHoMKwSI@`8$5#uU4V*8>f?doi*!}+PEl_)Z|6=poOW&cr@?8opzTblX5W<T8H2lUNRL`?v-K<Zix(#$}qdp(9'
        '$M$izoff<$&(g}Ro|k60xR~YJJowTsr;lF`S8o~V_1<8k;C8ksE34$?5=0k$n~%TMNL!Tc=&=k|*^33SF8Vg_e=Er^ik9-xEP1iaQYGIOuCEvDt%8GH@N%No'
        'ZN5!MuNNJRqS?>qytKRTHoBWHztxyq7QL8TlcE=QI)G`OT0I+e>+ZI4ecYU;RZ6-Rd-Icb{MqN9+C|wk^ni_PZHiZHLTkedn|Iv8qQbv(EgV(EchbV7twRfY'
        '9h=_#M6V0Aw>Qj^XwfiRRuL@Z-u&dP?m%oOnelW-zHK}5ty9IkZ5#KNv~}BKZ=;6WHonyz`L^xI#nMq*IBk(sM6^ZM(yKu?9v+_B5wLnXT=rZ0A;-sEvwFX7'
        't`l1?`BrF~-D!8&&qe&zs#wvgXpuM5(CATuC<Byl5fn(b=PL=w+S1+JDFq2x0(XJ+7g&FR_4hD>hY>uC5Ks>U)P!*JPZ}Fx1tP3K1Qnp30*w+xQ3MAgI2ggf'
        '2%<ZIAP)q2Ajktj9tiS4Jr5csh@uD)Mu;#1qJrUgVmO`{jwgmxFr<PZ6^y9ho(f7q)|MVtz{3i7Sb+c|1Q;Q}2oXkzFajdNK_VO^!a*V&990gEDhEfEgUQLk'
        'LE+$_aF7cJxp0sR2f1*N3kSJyJr|UMD!sX$i3KP<5eigll%9sf60snV1%WIG98dxWl)wQckOhG(2xLJZ3j$dX$b!HTA#g+p91$Ll2oFbuha<v6E<EJILoR&J'
        'g#rnhq5uM`ATWZ!2mwY2FhYP4B8(7W1VlxER0K#xfK&uXMSxTUNJT(Y1V}}IR0K#xfK&uXMd-(s0tta?;S?Yb0rC(a4-xVZArBGq5Frl{@(>{p5vHdIiHMMh'
        '2#JW0hzN;@Fu_Hb;37<L5ss<|M^!Y|UgXgVlDwWNZYW%Q;iU`VwF}`1lkl8N9?f`!(>>uCgYc9AgLv2>9@fJTA(8<Cs}XQD0<K0Jf{;Q98>=~-!m0$+UQw{F'
        'zQT;)3a!nru-3;FMb)4J)}w`CMOqxzgh=;D2NQ};xGs#_Lu^!rjmkLOCWkBIv`((D7?lyDGANCdkfO3@NTVo1&k%qK!!QWpAcTVu4g#KQl$f0olT!}d0GKcg'
        'g9r{HI0#~<>Ia}k38E+h8avfM3@Ma>Ex}4aS}IISg@;Xrd8sfj73QVFyi}N%3iDE7UMkE>+fRs?8%!96K`M{}ihkT_lmQC4>2NY|SQDJp3L~o(Mpi2@Lmf^A'
        'j^l_CM~pa-Cc-okrin03gl8~<`SAwBATUFAI2kyO!$ur7;;<3N8F8Eu#~E?Nh$BWE$P~k+24kYQCyEjj^2C@Y#yqjX6B|6S!4n%JlZ}zd#>ixYCpLIugC{n4'
        ';(;dsgD?&cD2I7+ctAN!l*2?hOq4T-at2Y(Aj%m;IfE!?5ao=4>5PHtjDhI}q5w=7)<Z!sO@e6>Op{=m1k)s#CNXFdgC;R(5`!i&XcB`af$PH#CJdwQg^PE='
        'i+34@WV+&uaG?qw(B4o6%e9DCG7+z2qA}G*xC-f`kcRa-goYrbVZzopM@1t?MVzCeF@ho<LD3k9(NIb>6c-J}={WUyt)HWJVA8oAi2ND(>zvY|D1h3j?LdO2'
        'tjp39M~8wI2=e#PUp)@#K-7Q$0|XQxpbA9P0TFh9rttis))aOiLDOWQUO_!GbSUYlYOnnYI_U3G209QmK++!QK!T<yfJZ&xVE~U>5MT=e3=mL&2m?gag(_FJ'
        '#GZi!&OpIuQ1%&g-Wl}$IW70HQup3hh&040MB1^_o2MnFJUgwCUt*M;*1LgMU$?aElr}qCcf+pUu2|Z!!a9+OUt$C>R#>O6P%JS5821O^iYh%mb2I3K78k)g'
        'nWY#jtkYOkEHMHYE3DLnm73{pp*24w-hx$M?835JWG&ukxS?7pKx6&d>UIdy51kapvxA+5j?_OMoxOR}p#&_oH-maG@a=SWJFGZzD8;-)2O>ETsT1Mt>|q#N'
        'S<y@ldM$kc3+c<SioTsC94i%NM$+&!{rZyCB)u4xCcRc>7QR|qa33VhSf$X9+0u^PX?ST;l3Q5ZVqafom@M2pMyK!FdsGYbHoUKI#Y|0i)xzR7*kzV_8lBo2'
        'o!T0m+8UkO8j#u=o!Xi{wFy(1z$&{ndLC^+Zfo>`wMMUj8htRQ0g0{AtDi>Cn~h%hG$^YD=VdYoI!w@EbWUqPPHXh6+2|7>jm~I|&S(wFXpMfZ*}#0(=zP|I'
        'eAc|0&l-@=8ko--kk1;B&l-@=8j#N#oX-lOd65o;0?LC4O*qbkKtPH*p*1+6xsqojy_(UQS2J3JGg|X{Mr&TpXbsM25_w(@NNLThDXoDiZ4Z`fd$3;Hg9Y0j'
        'tl0L$lFcQU_GRF!PU7w_I;rh1`tELj(OGSO(P?de(Rpn@tk^igw66!g9+cY&WEn32-vE5ovD^KyNaF<4z7f>91m%{%w*<Zw@T~wx719P079nL3lor$$A$O!M'
        'Lh{n7Y<~eyyY^@~wnyu+{kR}Y^o~TPQ`UZ3ge^f2`0n$POF`fs!0_l(kFvbomMp=DDv#u*pNpN>m#%CVjU;%rpy5S1m|(9KI=_DTO588IsEg~f%=%>)a(Q`L'
        'D1HO#RJMtCx}G%jo0ZemDg1O<bi6WD({-Q53n>tF0mBPx567;)vp3{gh{t!=itZmOLzphR;q@}FZXu6db!RVtwUAF<&1#`AzB1L9z)q&Cad@i<PQI73zL)Qw'
        '9xU(C&$o&$?#9oz>Md@b&$sH?_r&L0UE|UvrgyOCRjF=G&#Ow`gtm1r?%rIs2BhvITk!sEUu)p*-_5laa_=Us(Y@MCz3Ru1-p^K4x{Dj##SQ4<#R9$WVtJf~'
        'V^KyoyPo!U1Nyr`{oTCQ-wo>T2KIL$%ySC|R-2)mTL@T0y0KlS-TUcPq<Oy&7m_?Vz>Mwt$E4&YwiZertYFlB8D54*?`F<nX{F|}0lqzml$i{M3yd!a4kWm8'
        'Y5~>3{gZLFhVEcRSyr%!fa@7>Jp&FBagd0EL==Rw*d@#^WwA?`U9#9Ei(SI(5@we$yOhN)WwA?`UBc`VW|uI#gxMv`E@5`rN&<|N09#3bF^6n%$QFl;Ib_Ts'
        'V-7isL(bxmF^7yfWXvIB4jFUEm_x=KI*UVxIdm3>E^DYeJk(v*P<NPJhuL+QU6;kK%VO7Ib{%HdVRjv6*I{-YX4heM#bQ@5yJE2`S?mgCSF+d@oCL&50%9cr'
        '$zoWt7#7U1V1@-VESO=z3=3vhFvH$r*kgvh#jwv}*kgu$7Q-Gh>@9}9#jwYTz~e;VaU$@TLytN1m_v^_^q51BISdwu0dp8E4nr1)0dp9#I1HG>U~w2M4g=;e'
        'U=9Q3Fk}t&kTui;9_j%z95BNHGaN03BW5^S496^nBW5^eF&r_&(PB7S3`fjx#0*EwaLi&jW-%Nw!x1Nfh!a6H7SzLQQ*RbG_v0n9FX3q2ljl&)9|4Y+$Z)yw'
        'uzZrxUmFf&nhz8vI~;sCq4{b6f;Sf93s-LzPb{WuY+maXZ$3nt>?qR?_xNz;+I|={8B(sHQIrg97*Dk(JIb^J1(l|VO01#MmQb0epwbXfnWvx9kWXo=r?kaW'
        '=4q$QlTK+Ur_2;inW>x7kWHDVnleu`rJ<S1Ok<Uq#VVY{syxY5hGeQd$yA19DqAv@Etx7$GF6^rDnl|=revy2$yA19syxY5d6KCN$xQFX>G`d&r@q3N`U-pM'
        'D~zeHxHI(?){Io#nURV+Gg6T`BNdr5Qen+VMedAL<jzQiH6s<7Gg6T`BNdiZ$d(G(QXxYsWJ`q%sn8v%Q06L$tW^?au97HILX;^XvLr;g5~5rQktHF@ln`Y~'
        'h%5=QEg`lg#D;{}mJk~f;yV)JObM|iA<mQ#TWO8&q&2>i);L!xoGTT!q{5j};Y_KpB^75&#o1DEhE$v_6=z7r-I0pRl!~*Y;xeV;EUCCVQgL^r;xf~h%S>O+'
        'N?$HhC@xbd&Jv2)LJ?aiVhBZSp@<<Axg!+G6pC0vkxZe8B^0?M6uBc5$rOrY3PmiTNN)0y+~g%Vc{S$AhsHSi(3oc*n(^?1Ftyjb3}=c8ugv<RYa$#%OI%xB'
        'Uj?q;kdD|fJv;nTQbFtzJM@sRnGQw7<-@#YIu!w~^n-MMcxJqUd!&Eg40!a9`^-}}qZ#FyVGjE@)6BCwqZ#Fyb!QO0lw1`OqIcJmVGhs}jc)H>OsvoqhF2(0'
        'Jd`gU$`lV7;vrK!WQvDO@sJ@NGQ~rA;-Nh8kRcw*6A$Hyhw{ZkhIq&n51Ha&GmEj2#n{YZY{-F4Ij|`QHs!#E9N3ft=gEQd<iLg;I8P3oCkM`#0~>N+Qx0s('
        '!I^S!h8&zJ2bY(ZTz+11nR&^X;&Fy}oGBicCmxq49%qQh<%!4TiO1!O#~I>rrg)qw9x=ruhIqsjkK~C*^2H;W;t?Z@iJ8U3%wm!!9?27r7~+vU@kpL{BwsvY'
        'h(}EEh$$X#ipLw`@uqluo_Kt|czmXKydfTMipQJc@n#nDMi%pC7V~)$@p%&Q`4aJlM7${xZ%QPX5($Pxf+>-ZCy|gZk&r2oU`QmG5(%b6f+>+;NF<mN33<6H'
        '<mIYh<f>rkA((myrXHfHhiK>_ntF(NdWiXYh?#nbh907+hiK{{ntF(a9-^s-n5T!Br-x|hA?78fn3tI1x44Ni&*?OG4(c@4Nu6f)TgU3rU1J^AY3`lYX>yP2'
        'H0F7o=FWi~Uy8CMd|zpw*=g<_+G*@lJM&kOW|rX5U*U=pSQ-rAr+@R;nr4>Z@t^oI0!ynj_)t1|MXIsS@3=|=utcSmcf?g1+A8lztISkZX$h;$)m3T9s=TAB'
        '@{Xv=Tuqg^k}54lmAQf{bM;hOaw>DxROX7Qw6s*&nXj@FUuERIDpN_7rKBoXNtLCf>W-4CJ4&i@l~m;_sj`$*<tnMlRZ?XssmfJSm8+!6Qj&e*r@3?Fr?Jlb'
        'G}ECUI2{(&BwE~?L<@6XEAGu}#l3m0$e!1V?0Ky)=d~hxUMsTawZfd&itKr<$ez~<Q$ch`L3Bq!WGRU5DTpiu(LDuG?lO$bWf)~I!zf!?lr1eXrA67&qHJlA'
        'DJ{yD7G+C|Olk2QY4IItu_Z0OCoQ(5#rLGexzb`&TAVE{HZvjL%Y=L{6LPkII9ot$3W&1>#MuI3Q$X&HfZQDcIZHt9o`9SsAa_qdE>}R#6p+gnkTV73?g_}<'
        '6OhZ!cP=~MIWyn6Yyr7!0Xb7Zaz{XNM?hi;NbU(pECI<q0ZFca#1xQZ3rI`>$vpwdJpoC!fFxT$VhTvI^PObpJ9x%uJYYmA*u_jy)~1a7^&5fXVWGrQKbIVj'
        '1u0A5E~xZ=NGTNfd*ts?@%`_HCul(a0r>~i`Tb8$Q;GursH;z?^M@liE(L)*==|YWjiexO7gW0Xalg}eh$gZ0$lasTQQs5l`{5jnq#)~dqP`zaw@3=A>N6TR'
        '<JX)O3j9Im4~JMd1%bPu;`Q_Q@yJSI>5;ofrK8Sg)cM1y6HY<abwZs#oF(BDRMj6&kZ=m>tmRPW52r>r1y%1kG;oHaADn`kdxv^|IPSqINXU{w(182{@&~<-'
        'j$@2xF(?I9?FA_x9ljV(UL=-`+*wmEsPECqiSgKkOF`i7QRyDJqplYu{Nd1pOF`BZMZzDBGPo2})%U3HJrw?Ma=|S@M*cwf!(oKP9dy1&)AexTAaNH|IvO{_'
        'DTBm6Apd}h59u#;o~ExeQ;GursEZG%^8@Vs;Y>gRGV%wVKmIz#5(J$eQ0EVO`H8!r(oyFR`}c{zNB$laueV{RPcl=A0{^IsANJv03hK^}DD4b;?=A&Z=SP%w'
        'h7EL1K|+?mT~O($^COxuhJA9Ef`lv?1P#bPAb+@68a@}y3MOdG%9wGC=@ZNvW;C07AfxdU%x|26br8WdnZChH3TBjEQ4o)7;=$LCPqVKuvx0Su=_||$Vftgx'
        'r`cDSoq}~^&}W!W(+LGqsLGAw!GuDg1W^=0|AzHxcItpM41*93LO2NFAdG`B4g#_@{QUB1b|`=}%*a}B5Wzt}?ihFV6{?5bxSOBY4o`11Oc;hi2nQh?gm4hX'
        'K^O;Np!R9QofJ$M?oKZyu;3tqgY-wB7D^j8$tgwEpc%itoR~sp;5PVd4?Hy{9D`sC!Z8@fU>F0@Qej#u@I&yY*{7E!fd$797z2?q?KhKx3B!!w3I{>MZrWQ;'
        'tsyn@J!OsKIBdjWBMxF{wnt1FCj-|k&31oD<7D7~DZ)$<W{NOVgqb4D6k(<a55(EWmjRCBun~uiIFKnam?DEIGMFNRDKeNMgDJ*LF=h&Fj?Q*QNx^_9)}P5Z'
        '&9_2H<7D743>jg_2tzoGGr~9{jKjT)Sz?2w>D$Z8K698QhglkSAk!EXjsaO3wjEOxv*Zkx#?3_)hKw*|gdrS;jWBG4K~LMAL6S2_f;)b*?LJa4VOUp1Fh_zp'
        '8g}+lW6Y5l9F6;T3ML~A8DR*AVIvG1VHkEU9*|-T$Z=CmtuVnOR`liN)AZ%#bZr76RN#}zr|G-PMLKDM5YuOu0jz@%4njBx;UJ8IFb=}tQ`9H?&E?bVo67*!'
        'cXon<2o5rSZ+TAcdE7HC6iN_ffc9b)rr^~jf)46asyE!hs_5^j_Anz@e^s@IQAPBpRd2BVx@r#-hEb>J53BYtVHm}Tus`%CR(qH=Og1?L$svOrg5(e;hcG#W'
        '$stG%VR8tQLzo<b<Pau@FgXOtAxI8katM<%Y`bc17>>X3hXhh`hW%F*2of~@i~yIZeNPcH73vDA(y;c5=><OoVy~_Ms>Z!p-MBDBl0sbpgblm2AW}5D3Gz0+'
        '_Mf)F!K^uM+B%Ih#LdAu?B61n?uV#TdpNYleOwi$f3}vI!@)J|<~j}IX2Ib#?CFYzag+$VI3n>3d%FodzF(h|DR6j=@762pk*0J|2+X15R~urAJEJ;qkdAN3'
        'Q)=$jH_LmNP#<`sRsAkXp<pnkh7DjHB^phF18Ud@POQgQ*^|1Do529rDcR3>Vy`aYKzOzr_J*~+gX78L32%HMU4<8;I)b|=Ai~GZVhy9tiAIYe(w@gN*7!ns'
        'B9C$77~r}tVMdhbOE?fFYS>5C_QP-PYa9?Yz7`H}TpdW%_(nKsoD3XwPc+&T5#Iq*72y;$ZZZRFhPXLJ4g1Z=rTdg#YVTl$92^ScE87Z(6WzG|TxoNZw<4bD'
        '#&@%w#&P$+scwAvnlz5W5Zd-U<1Oj)v?r}rhu&UJdc2-A)?5x(Xtp&CE}&U_+Md=^u*Y*Sp01`XYCRWtYm&gDYY3!smA8@@3KVf4O`FvfxB%Hl8`kG(#~Q$l'
        ';Hv+0J-9&F9)<xM*JtB>`SWb+TH|EIAtMeMaoC8%MjSTcI3tcT;y5FY7;(giBOp#`uvJ2`O2}1-sVXs3B_^uGJe8QH60=ldl1j``i76^ELnS7t#Qc<)o)WWD'
        'Vsgfv?3A4fj>rlQ$Z0oQM}Y)Yn4oD#8^j?Thj1J=<1miHIF2*pI2^~}IAX>T90!p#?r;N`Fbsnj*|Wgev%uN2FtT1@WWB=3dWDho3M1<kM%F8gtXCLWuQ0M+'
        'VPw6+$a;mr6=ALjb48ddvbZA56=AN(nCZxv>ByMr$l!_$uE^ku46exFiVUvE;ED{c$l!`GSB$x0%oST)G3JUfS8Q;_23Krw#m4w#V|=nPKH1=k4X)VWiVd#V'
        ';ED~d9OlYlt{mpdSzI~HmBU;)gDYon<qWQz!Id+(at2q<7@y7<pUxPc&fv-!Tsea)!CVREN-$SqaV3~5!CZ;Kl^9%!!Ic<XiNTc^T#3Pz7+i_Ll^EkwjPWVv'
        'YBJ*0WW=k<h!;B1T<Ao+(22$*9F0jh8k2A|CWvTE5Yd<*qLI9!k-VajyrMC%qA{?dF|eXRdNfFn2I(r!`;{6GSBNyE97#Kpb|me{+L5&*Ye%OYopyBEQM99I'
        'N70U6J9_QtwPVnZK|2QR7`0>6j)2EfJC@q9)Q**Qth8eV1OTK%Ks$uQgVclM1N1{cKm-&-KtcpGL_kCYR75~V1aw3|NCcEbKuQF(L_kag)I>l|1oT8eP&zYg'
        'U;5NQ2}S^8g%R*2;7h=lfiDAJ2EGpXI^gSouK-^Gz5;wb@b$pg1K$9A1Mm&NHv-=Xd?WBJfo}<XOW<1p-wOCvNE=94gp@^4T2Nb1Tu5Dn<V8qdgak%NVT2?`'
        'NMnRVMo49ZWJXA5goH*&X@sOkNNa?|Mo4Xh<fcynZb3Q$*#smLkV`-+0ht6O5|Bqg8Ua}ZBoUB9KnejF1SAlUKS25b*#jgGkUK!?0GR_M4v;rM+5lMtBn^-='
        'K*|6a10@WUFHpKb*#adClq*oGK$!w13X~^Mnm}0sB?*)xP>Mhq0woBPA5eNg*#RX7lp9cLm}Q15^sC#2hfnL5-FAK69ro>|U-q`m`gE$dEpR?w>LI}9@UeNR'
        '&-Lp0a9nK;+j_hD*#7@ZVs@^-TGhX}?ApNfep9cS<KfdS*7N%1G+NbPHTC9v!}~&Sbvf?VPcQZ9x~E^z@LN*tm6zSVULUVJ&Vl0u|KhUV9^1-qt_!FMeqZnF'
        '<N9R@o(|WrMfdlw#zuXpH$VTUug3Q9alPBGZne1;TUI>v`~Gx3wwKSV^Vdz?cKv04K4sRp3%rb&HYBOb`S8+KyQS``mHN%}EBkE?>i6|=Wg2{3f3^CwJG=~X'
        'y8hIA@TI39RS>GG`7gacuXiu4gl<jl+BEB^+tthQ)}TNC=>T5#r%Tfuj-75M{9}FoaJWJb$NH+$%lR63?6%Wtz2C07o;W?sw12G6E!5gRT~6)4Pp#o)yF0%&'
        '5U$Ofk<xRQ-SETH&syp4KGm!Gcsv|$Ba&PwL+N5<3KWX#PvVb1c{f%L_Q~<kw)O@M<c_kq3Zwq8+q~2Z30|AE+x+~}tX}H(%ck8f?%P4V2zdQx?*7?lZt+)K'
        '{6&8H>!-ti{_01+Z|&w;!>-;;^0z-}`Dgq+szl#shw<VsS=R2mcOQMf-B&GZRDAc&<nOaHmzDM3z5DokR^M`XP(t@o3uQ*<cK<OB`R2pdr`=}#vO4cR*2{^&'
        'T~CNjUmj_ZxIC}dB6M3A%zmq}#kzyuk1~T~dGzh-*dnu!v$RNcn{Q^nTY0s*{oaf5bCvD&usp=pBECfyUnseLjAa(k-AXaO1ba1*TZ#Ci!q@BF8A1Hf+V*;R'
        'y?p(l&txKO>f@$v^Yr%rck~b2(fuN9bv%4|nypFtS$a0r_Dj%ql3g7y^9Ac}-%k3g(}y+tYqKAo==uwz+tO_daYdxflk;0wtT*fRrrws@ZOLxqc~i%lo;J^G'
        'anH{pB+tB!{)xlGd^J0TrLyp@jZ1!A70)qxw|SyS#dA&D4LwugeI2$^5;@0lUDnS9ZJtA@*H7zhsQeiAba?sHuB4{Om8&8@Rk5gr3%9K{TY8S`){m;<Y27x)'
        'dlHJ<?K4-;RBa1KPvuiv=gs=5c#2cxWBqAYe>scH-W8>6%XP_BRropzZPw2m%eLiVyLt9cQmy0qTH9@V(M9I4U2kI@iJw}ZhiM(Ut*5xtQ25RN{5QY*uYdoK'
        '|M2&}{ZD`K#TUQ(KmYM}|M{<e`yc+tum8)x{o;#X|F6IK^<Vz=Z~yY&{pN4~+ZSKFD+-A%_}~BTAOH8i@7%ulqVTJ}H;#3)-W}`hWApX**(Kk-iZcaHw@ZC3'
        'H}YIZ|6J7Nrj@}{V0O>dQ@tgY$RVtY=(e>KWqfM8xTuS@Y<yj}OFe2AdlkorWGt+=>*l<WMp3VeYWv)Za}%H15f$pH6;mt4=gl*<ee~@4xm?%VP2tPRUF)+h'
        '#czGJElY`hCXIHD-6pbb$-OAzJ2zq+F4y=kyN|neFt$ta{q{PZT`0!I@A<>AUf<C1{$}6G_0Y7QyKinCyJ~MQ*ZcL$*X<3}s{X3pT>4e@d=375d1>dr`nnKr'
        'rL%rtuR7shTQg_-$BXRInLhsP)W!q1SKYk`T=Um2>!w9#t)j=Wk}8&b{S;YjN7;BA^!{=@Jng!h<LQ<TuFr=X=!ds|`mf&Y9_A~J(|LWqoNhPT=@O+KFSkA!'
        'Z<`iZ(H;G;wgFA+FXi3c_r_WG_`NN<(|_%@_3rKV-J9+^x8CRmJY64J&jkM8uJE0w2P3<$JwwQBA%31<KUIMBwH_e!mtT9%FpQmV@wB0Lx%<pvW|Q7!_m_<4'
        '4?}&v?NbQdH`B9$>)NediFrXQwW}!hZ9e*NI8XWRxBu`rzxlhr{qdg_1^swfP&LQh$M!y<g>E_T@%=Xs)=fp1OGlM_TsO^b|9;hG%-!>D%o(?3*&qK=`@jDS'
        '=~7#z'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-l>RbzD@@7A_?WQZpi5!wg{14j~{2NQr<VEe+D$IS5iigMc92$k5&0(%m2kN;lH_&Uo*8@BXpZ*|GMwz7^-pKEE?eVIUAk#i}LFUwcOj8$)Y-9v)sUOD8*9'
        'td!KHeVuxTt^?e4hVbU!ci*36zigEUgXqjNsqOI$;oU(btzMBiMH)qxZY0@--B}+}k|vmfRsJGUT5k`ZKfgWhP5<-b_4B{yWFIbSfvH}y1D`(wz(Du%_Q2=j'
        'aN@)5&CM^e4<6df)3qDHzdqcKy#8=?v+?&<b2+Z{@1NR3`Bi=*!Mn8_O%ipfM$iV8)6CqoG5;)1EiXxDk@&WGr7?ajFJ<Sv_b;5O2p`{1H~p#}`dUSmH}}P+'
        '#r^c1EughG4Of|N=NxjVO+8xtB>Xk;9Tk<CiubZo;Mzo(v6&;g!2NEz?q8m?Kojl~%rtxBU1IjuyQG)7CBNG^tiwqtdF|v#1FCnbUU)x!+d}53o>Af8zNavt'
        'j}J7S=B(x<6=09Dcge58(t>0&Za{4-eoaMm39476VfSAiG~o1Fjr99zOQVe{?ygLGL><yjXNpH#-82{?2%h?^`XB%zA7})z>`7L{p(AGsKug)OLD%<WUFeMD'
        'U8s(5fVuZ`E8lvf%`kjvyTT$?cQN2V`vT^^vcj;U#IS13YHfPsjqYXd&iAB0*}0Srm06vWnGy*!>l__fceUms2Dm7iy4`)<%>klH-AG=WP$-r>vdB{pba$ZB'
        '1-wkdG}5E2%IOTic+Q0mS)PXT^gF=P9N^$wqQ1kgd5o6}55;Dje!6`Xnc4qeCL;f3BG6TP1NVA#KV2J?doS7x)QuI*_6ja8w~YsSnYdoSqKFf~@<3d!;~BeK'
        'wlz)wl^Upz)z6DR7fJYgO0`+Ny)_9v_n2B!#YOuLffd@d@VlYnlpTdmQ2{Nfb<ra_Qg4h12gLAW?0OaifTnQT$NkAA^mVEf-Tm};AwgQ|OQuS`by8ti4k5#Q'
        'jk^LoRXVP8Pv3Dhl5lV)Ea9hp9<aq#88E5!E8MWW)@+}4oU{FIRc|fGQ=?O(y?_UrX#q#S+D^1Ma|^HqSVv$n6C#Rj>ycpSKlaW%g^BV=-e{z1Arb-o^IeiF'
        'Po6<bS8XG5kgNFab8aiO)DY*7QSH89>Gb5>hh~yG=<a|wfeTO6R4aL+^$N6T<m_ByYfQE!hkB%ZGEL23t#8P$>D0y+5{W^|!vVPol(gP0x-gGqKOOR?hWa5l'
        'l73Xb!P+@wi)E!!!uf4v*LQQM?$VbNd}VEYYY>WrcjYEw!%E`G-=3h4DZrQd#ctv`8dl1~h4U|qX`z=J?<g@M?)<S>a}gtWYvUapdfa;Av^@3M(!&=uP>my{'
        'Q-U~oB>+n_Bf5_ElNaYA+^v*G_DLB_qP7)4YPf`FhWOT1(z<;C2xe7ImSfqB?PX$=tlVAl%NO_VAoQk;>ADlaXj*bfirgl4HGjfP%O}jLsgG9N-AoN2P(B-+'
        'E`<0UEC(h&o+*K9ed#vpvQr9LoUBV?oodeHkv8>(ic4beYEC;p^;BRlFSDv)i^;i`Axy(0K13&8`J39gma*hl3>SMicg5{tNIC49ES-kE0{f`E{G*@=jsWf)'
        'e$QchIZU88=yfE;lHbLl<`^exB#L6m{{o~nrZ_9(3o=BA2k^)@?snGTNP!lxVT=Viiv#Mr{Nj#=OTdi(uEt!rK^u}apr}3I4S&q6d_2Zowg7ZQz&s1xto=%~'
        '4%G!lQd2wVgQudh@1VfbxKg0(!2ut73^o~<Is6m%wZkqJgiJUAt3S~1(Yem*qR<nbjTRh9HDlN{z0LQ2QQvKu!}XSXl9TTxbsot|y29rj^BN%$LK91<;gqd~'
        'ni*hcJ%B9}lCZQXDjrY<fl5-d>bqup`Q|Ke>ti!JOB^RR31z*Qc`ukHF|$4dxvghgfb9K`$XfvB{#Q8cVL|j^kFY-xEyQ_v%q&wvB{hjKboIM6Y=47LRdnaX'
        's8cRHu_f}7B#3uIX+WK3GU1U)#>W8j9(<W44cOlfB5D_X!b~)CW>UGI$~g(70Ta{MXmo%FaAgPl|JKCgqRok|tdfN<rG8TU_GkBs+B+NUn8Iyr!$%U7#YD=n'
        'emb#;X#IzdyOXuUv*ju)BF4Q+$dkbfcvIb5Q|y?zhM{-jIa`Q7^a&pZGUq@jK0g6mNga;mu>$(}yU{u`q@bfS`IgEsmKs{HhYddwI5SK{SGN?C20Cn505bhL'
        '{rN3ROU*dx#J;xoyQ5&^b51?bJQk|oC(&hP?Ig@u(`Ch1XUuRCiG3VPG`~8I45JDa#@<qR%F)1mq>Bu3zZcC`3_Q+0^7L<OPb0~rl|Cvz6dRdqV<|k)B7;LU'
        'CLfA5OW`_k<XuqT=We+WB?KpIUbB3-8cA3C#l*E(>z-*&9&JlRio5@+>B4u4^m>mj`sc3wN=tXXkVsQ4_mLvuHeL?W^{L&;T6gW)11!<fEZ`^Omo*no08GL0'
        '&v)Y!$)kE$DPGP?Cxwb_Z#z7YbgHio#8fM-oQF_uXFhdpLdJ=DCjA(89I<MlT>5c!Yf39xpV^cq=$8>~P`<`b`*E?>q4aI@;IQAU!b9VR8OV@f?l7h?BLSwG'
        'IkS{O|K*=ShpOLJKO=hzbO?epK+mgYJtuzA*nvNwESh{o)(qLMeSVm^2Oqvr$`%xXE*>8u3V0$#EZjh)9v2_&2RcWpI#|-2o#p)wlY)WmT}4+t1Aq2bgy#^w'
        'JfD!?U-1Kq?!g$v`<;Btr!5ZxW}YoFV{p1JSIE5Pz^RHUdPGu8Z;Prc)jUNJO-CK0SNKO}`3ZmWBFN3La`Fcz5yfjXjd}z@>5i62L{I6)mfmZ3SjsE^t?;Pi'
        'gWslUZIaND#hyde$kY%@Q}f!;)dFe+@$;Qcnyo#i;=fe`gz1l{BF$?fSL>_%R`aX!-`o6w|7uKA>4$Euaj-fOk5qFKKd)B1-mma@u0584b*TMhMAzX~z!sV2'
        '%r5t1@QRd??t5t2>Z_5;V!Hc%T?`%a-2yo~&+|2G9xOt{x+8Bz7r)16dVW_j@RFpe4QZ?Y^7YSBp~u35T~NAqSY)sR!}OeNIn7?M-EU=Und{Xg<o)C^A5BxH'
        'Zqq6zpE=oTU`h8sOYz9Ap-sd*B?K4c{d}IRayR=BbY&QiRBaqvrV99_H4jder!iCN=A)y?nkY7B!e6bAL*&1Z+XAQR#qmO~(hpvk(cQiuSyaj#U>2UKh6=9)'
        'Mj~o0sf39F^52;TZt`iL3>MG&595#3e<B?-A`>3jwaqk<teW>zB7nB?n8{C(I@=Pr&iZ*uJdOX!^J#;0lEjbCZkgv<f>WN>o;cFLoy*k7y#kkW#Pm<jNJ=5+'
        'S8gDJHpH)MGDaAW>E(zjxPpG8snaaAgI4<~t2jlp9V7@B_aroAuZ+kV@H;HY8ZxBze`gHDw9NXK1lm^+Ag{myFK+u3H@QGM){<`0n%0tJZu|ZfQrCvV$Tw-`'
        '&j;(tzTMvo7CM)x&${LLB^J#&&$Gz;jH+_jp7)s4X}{CVrRoo$d%;nY`2$$@ru>k_*v-?FS13q4(k-rjk}2@5?eL@~WR<+ri8p$Rxr>8%q;#;yexORD&$0!Z'
        'q1wp(aUN}u*@s<fii*%!f=&_O4#E%0w?Icvv6h4z11=l7bKzGc9Y_XK5Wm)5cpQ{(L|pOMHM5hpJAbAJbN;diX=MI8K|T_j!L6t88Zk@;j!DIDyyw+P#@T--'
        'XVd&UZfZMf(~+F8_c+jDj!gH{hueZK87>zs!q%*=d<21GoA6J!pXbARkHnhwU9vAuM%<~RE{B*5=$lo%lS;)NitUwll3kxpnAHgn#YUVx-7V)n6rxEdgZ{ly'
        'X?r?Y!CiI%<{@p}9np{^JJ}t9o`@S>KPQFnjbt3L&^7%$k3X8(9WVOj-x*Sat4QuXYxM!S@Tu_a@Q#P34bUa`v)U(5B@lk==hHRJ=gLr?)<h%Heqi;3s%~~b'
        'iO!PVb%8rt^@G^O{_&o^u2b53QMtPLvmx5m^uAuhj$53WhEl=9$9pJ7v(v6kA1NlPx_NiwKOYWy=Cw?N>CTCCYz7wn9W<TNpKpA?qYmair%4-Uj`E@JStMV6'
        'GJ&LTStMUV<a^P}ERu`r`3xG;=PmjV4`MS0!_TF>OtGRmqrI{;wzDIFYloX{cw}eH^{0~K3Kt=I6<rl}$EPffEq~6}SEDcI_5S)F*gp)I*Z&i?`!rQpZ6sfr'
        'YVzbFxX0`!Rne`%6<zl_L5bpg>zhe;#0L?Y{0G6^ODi|7R-6MP+Upj>1@g~_o@#C7-{!I3@-6N^MjAs<@+)uf`Ok{?nv89}`WH<$4pmMH#!0Jh+f*a;gE`Mv'
        'K6o?Tpjg#zR)=oC<<O0Frd`ML96eSd7Gu?0uv_YeU)k^Z=t2|fadECZT0F#DZ+_dQwK}Sr``y4-pDi}&hn!@tlR6nNeqJsOC(MIP1XeJD`B`Peb6UyY)o~qO'
        'vwU6(GCMNx^Q>&UOWDWo6tlj(T*L|;XV<b4&p|()2_RDAggUB;0!<TgRuXKM+Ky8%M}|sfED56oi|V+EqZn)M@ni)T--CP3azMui%s8Rr^x6;BN`h_hh!#)F'
        'h7A045L6+XhT7OM`uz;x0(1{QvuE9uubdh`5lV+bJ)obV!&=n9Q5OzXX!^z?<7|223r?L^Z$l~BBvX$SG~-Emc6*Yb_+pn(bvu*GAMe--SD#~0X971T#c*M*'
        'pBTaQk4p&03XlX+Xv;VNnWPAnC*q>nw%+hg9HqpNn%IbJqXw7{(tri8eOIe|H&@GXU{v+Eu%ROksl~IyqIMiX(Px~R(3wFBxTpJXU%AqCdf<4mh653OhVh>L'
        'Uj%f|%MyHFx_FR)#yV}g7SGCR0UoB9aQv1aLNR<C@db<Eo%=#W@brPz@&g0EWHCKfO=$5@w;KG)T}wRYkv=A#IxJaHGa!`C6fqEi>8?>^lRCiFRU9R@9GKWB'
        'w#=^yjj!i~+FrQ}z7s#?y-a#>{vRQf{9^B34S|%;rMh^|RBb)ivC`RF9N6v9?ps{gZSHo5$#+RLAgpR+0I(_Yo07{hXa1(@gKS4km+hBszOYujiZeP^P3S;)'
        's=r>fHDP;QM`^A=X?Y_qb$eY;X{<m`R(w6d4qxgWGJa>xlIgq49iqwPJFaEo=(##MDJE?a)Tw;Z9jTJLRvj)(v2I)FsQx17rQY?|S0+rcx|m_f>3|s9`M4TW'
        'tk+gURDUaG)u3Vf$21PC*}IqkK#tg1D~VblrmWlg@e|04Dc8O7SLPx>-OarM>aK5QUEks+hLObnSinEslK3m7a(&Y<=o#N1YnD|9=?8SNA1Y(?%w_uK=x+x7'
        'W53Ycxc-RR$|h6VH$60t%yA74*KOjUNoy|^SsRF?ePXt}Wk|wAX_Qx%p|fdyc$&$^B&w6O%)#5iI*w+L;2n!1UXN0}JhYGStnRrx(^oB<J5`Vs`=G)5vwetX'
        'r4&hmTzsrrgB~@-`e!cwM}3^SrNnm~6=wEQpad@cyb_e#4XO9u7jOx&^r`5U4uTxjX4v5$Q>I)*m>07sZ1DqX%>%36roP&AeRhHRT$e;Dmd)z8Dj~5ngs(q#'
        'S1`NXtxEE7^5D#E2V?LJASr`6W{X{)zHi@OXczyy``O>`*&I@Yx-Walkth0PqdpDs`-y!Gd|a*SYgeA#d&Tw$YS##LxiCYg%SF<lr7YGG{LcNcd-aDI8T<I1'
        'X@CiTL$4}Hu4DnZjlh0!AG<@96e-SQ@5^6LC6-|m2_K?jYx%;$^)Iti!cz4AXbl^vRQCNL@kxo*vkVBQ#tnP+eUnNUcMx~i5?oZ#!MZ(kPecbcge3X4;YeBZ'
        'u9JUzik7k@#)|CQmMwkJd?!W$t^?ChGEqMh*SxuJjWmQFW|yjw;Q9QnZs7r6Y|WtYah~72)29L5;8`~>4srOf)S&kU*Mg09HhfHvjLXkl-^>yx)Y07kxq8n+'
        'QS*&Vt$&AWUC&g8IjatQYWd@nM*90h9jvza(pIbY>Kz{oc^STmwqv+?V<A3-`nDki_k0sAJ@i~lp1TSzMSAxMI-7}WNaS;>RjmI<q*WuseQTrS#gkLUCzc}<'
        'vZw;l*JR%|T%pcnGj+5eWS~`!%YwgS13f4^;MF2=fO046+YM{SS}J@Tuf@GUzqT4z6<j}?-QOMJ2JprLzqS?^FB52)+LA2+j>wE6DP9eFVNcwku%X|Nhx7fU'
        'cp_&PASCK__HBNG66)p_25Gor)c1%(w;bsQDYzUEq(4b9C6>-`^Ojvu;Bv0Lv>HE7T9vDmH>(%>a{8vS_*4=ux&9PtCwz4@-NfBrNa`~fKUor8PebtjH9_ls'
        'D0icL-&cn+OH_eF*+<8EdV<2hSBv5PQ=LGC>q_u0?ORV1&(zJ&agYJ!{lWt2z1sMf$YwX{c;GJ)awm%0`}#ws+HFkhpOs><+09l)bEh=(s?qvCeJg)!1#{h!'
        'Pb|Lt`WPv?_lt>r(|qjlsLu++ak*u|^f0S1cg*uw)uT;+sOgD(d;K|13!mfv!r@sbUfm;(qSW$|exrvcBFTYF)&2ObJs&+DtKeENcK6KmPMCThtyMyX>0$oX'
        'xQeRl7G^RKQjC@VBcf&3qj)PDDFj9vo*mqaQ~mSx7Z)RQ{;A?<D3lx=ui8upY5Z&+H~=ZPicqhofi%)`$3&rYwFB1SMl*~OY#Hs*w2;PO5PD1G7zBZ5aRu$m'
        'NG$>P0lY)LN>Uic@%2k1#E=rWabQK#?2C~gB6<065FG?26EFn22k-crbGmwGK^-qQ*Gfe4m~+@Rka_I1SO#T&WeQ<QYT*xhKT*plu@!Fxmz0{Q?H|>h5R6i<'
        'v$(3sq8QJ!lZapBM{)z!6j!XOI&3D+GjgOR&MBF*w!EUCW2dR|^6CC%*Wnpe&W*AFWD9k}Le(ilv3;Wj4ePrN%ZVqCxtV3V%0Tj^C*}a9u1(^l2ox{yAd%@x'
        '9J{-PqLxquCd&U!%#Piyg&X1DVUy`9!su23^o`!W+%l&8y$gx^yibprOu+zb{nIQlk1vGq3UV{oJk^6qSvxezM9;3(@j45_nt(urgAOnT4m0xhWdcUb1Ct@E'
        'jK%gMuxAf>cwyeMC~8QdR5Udt4DjH4S%UN%VVHUtm=~sQwrML>1i@%dhpX4qLIyktd1144jGj_u4x*<hgB{OJ&fyYB9A$eA2%??BpgOz+ofUnzY6{-P>;k#I'
        'kud^WM}c`kzeAzCpxOFq0;$Q4>1tuvnxSP^q9?2Iwk74WS5@XA1BQnj6WJ!VdF_=w-}#Rn4tWqp#~z1o7?tzBcE=@w$g1IwOM~9Qdb-%BGJ;A3`1Kv{aVnR7'
        'HXpn9xpgJOQ|En4B&t8Z?Zpu4iL`R_1(B2Qtwn;9FN4JgL((#$y;>(<U5mee2eE7NZaqoMg!UXs%P97^2eDnVZv%zeT&r4n2nGQY_}Y-{pT2kaorMVAg#eFq'
        '++vwm>rNSWrktvaJuueJEJGMM9qP+HKCeD^X|hl1?i`9P{B#mcuHk)WG%r~5Fy<@4B6H#l!fTeB!TQLTAM1dz-IKE19g<n!t$Ia0tvO1vYq~?u#c0_T=T5nU'
        'ZAP4gmkql&V!Zk~=~-csd;D%pk=aiUO_ScjbqdieTJjN-)dTdi!bxDIzetR-YQ4;z;)t{(bbyJko5{^Xee3A)TxFh(+t*;;HMK60jALzX5{jC(gp^0to}~#g'
        'ceR&xJhRHinoq?I3%!;`$ZJ{>7#~<8OB3=48&`I64Lc|=8q!&vg2EOfK5ebSJSavoDoP0Y7gu3!PF=6+<hWL{g&R|0w!rvBmv$X0`n7be{+wvJbc_DnvvTg1'
        'jpdNkL!_w0EWwKB$1?Jkg9jjyAKI_Mu07|k$ODFsZpZNqgS}T?M^AN1@3ZyM0ww~BGSDRt`i|{m8VM`Z0Z68)xjno&R-JX*kGr&7p9aj#ZsT$J8A}3FQkbm^'
        '243(pn&XYKd$9@(Z}iiWtuyDiy|PZ<nc!!%?2SvJisw8{P?~jbqxDN5&!!C1sHdf=u5ypBf?9^4H(kvqpRB2s<jHU%^rV~ozxLVwlHp|6+px5stoWgJ>;`^D'
        '|EHs$j!ff4iTtpn63QC;v}65id+hgZP$U5@^ZTnQQ!G8(Sj$82x@V{#nd%C<HgT4R(eBMmkJQ)H_GLn++~b?xay%~Gi812T+px{ijM9J{K+!G07=all_7<Yt'
        '+N#Y<!|w~6=nLikpdn>lcZ}JcJ9)`q7+dMUO}68nK`H5(Qzr2NY0z8QhoXWcnJFwq#I>Olez`uI41H9eY$<}jVT+cPb{2i=8KF^6N58bDb{x8|9HC1Vx%@+I'
        'A77T~=<ynZeRs76zU=q)T8vy06nctN*wW1R6sNYOza5fzvX|Qqxj5SMw8#7HJ>d^8`>}BQ9khFqN6?$d%SzCDNFC>IEG6ySY(^^rFdyN2)g-SshCr9^wDV$I'
        'vmc}^g)L)i=zK7-FSGjlt)7WY@P!iU6w4DB3voyNb<bds^t3O-{(!{mtCWkN>gTV-{oBC{<$F5&apr;FGu5a^LQlQBGU(|UDaOve+ecwMX~B5%`)g0hxk6!A'
        ';o{yG^$3mrm3E8ilYVHtuME~EOBT7|<tt(=1&buSb)@V3uJ<HCYX^?_vuyR(BB@bl85&QEoy5ld{qBlWX;{!<k1j~@!2;M6&fX;9W3N3?#8GG>96VD^qQsV*'
        'V1wESvnN{hrW3-m?!{PE7~yG>rqq|9w{}lUE~O%5+MwccNm!`7%8Brw{!fIl!?2hwaG^=VN^W1sdU<djW7p?Qy#8s-OKpy~u2JBMbDUNgT976`!6I(%2n-4n'
        'E$5tE$YZQ3B*oJjCRR5P?9@Cs#}M26n1Nn3o>A;Kif;4O-f!-xU2F{=GgEN%V`i>OkL^PVX7ScPDfPxj<r-w%i`LII#Y5#;C0b577n4KzNN|oZgE{A+5HR2e'
        '%*Cu^YY^laI6=K}0`qwfxMC%It0eaLqkbkNTH|8N@|YRSVSzOopYzf;Q8C}DKVOum42xPG@P9=hLeh7$!LL3|a)JjZAWueo*#*~$vqjIu_}}M><H6LQu=I|$'
        'HW-xqaN_y;3DqWrQepIn9)?y_-UN7Eh2nyO7HfOiYu?BEBhFs?>(;2(uMJ+3W4UA}EBQuOfxw)Cyi?mUzXE-AVl{A%KRYQ@H;s9~CC#_-)(b?CLSoatelLCN'
        '#!{E*(#_lKjIcA3_MK-h4spJ9S>zoF-C@}}9a=BIBQwBTpSZ_?5RUR?b-|hpawEa%YIak^q_*0!p&A5Eupl?s@?OHkr4fk0yo|Wdm$oO#6<dI4*lI&$SK?A9'
        'VtviS9kBiei10{UgO_wzW6mTTl?6#9e#SB@mx4INz(g@0Cce4k%zTFE;Bh`ea6&&}*)zz$=v%`a6|2F~`fP`To7YznSa7Ia1Ag9@!aWn*iSU-}5unB_Cio8r'
        'b!@ol+)YoVy?iFZuwv>J#kmMM5LdRMx~zpjCJ})59jaux1>^t{9bTe4dE!n1pAb-yFenpV&~Ni@CxWkO?+jT=kJP{L9KqIOEOjFwykvbMUJ}$k-`EV};sj`f'
        '0+rX25m^CaW;V!f0eBXfm!TABr%rdGqk$JzqG=btp1Wc(lIKDq6IarYq9$i(WDGpg)>3$=n+%DOE1SBoCLX_2Lz^BdalqisFGl9S45GI3rp7PaR#?X+F5(x%'
        '@mEu1Ih=$0K*+!j)#|<=!({N0f^ssexT9euz8shJ+n-0wFv@8hz%2HsgI5n&ThSvzPWUMBPwY=*W&Lvp^0TDTI*AEb{pWfHO-C>9DNsY!rb&kB(xL68V}2R='
        '*fccZC_0u|yLJgk_*0nLUG4CPhRG0SVx7A04?!}I;gYjYWV%w#4Ue}hM1A6iQTGI>{bHLynY(U}25FQ#DB+)1_S--I@Tb|7ZcE5U(3scwa?0lO;&B^_Z${#o'
        'DKRyVwk0ia^Rc))T?Yo?xkZj>8t4uOj8}tWZtDc$1tofS$vs4VfBcfLHyg$abLM9|w%rYUyOLYdjvD3v(wAKRgWOiy)wtJe@xmQfMgZ>N=i)tF+$ZAJ`(P=w'
        '$;Hiky138Ftv7!u)V4p8tcd~{yL-{6J*GQ%R8X6>P@zFaoojO^d~;BqKSO&$z71rfjw|DwuS~P~yNZ%WUYm@1Ec5%`9W%ni0R@@3CuUOj>8QQiFR{a|Wu$_$'
        'x;0#avwAhohMN5Qsp!FA9!`U}8l~{vQ2`toi)3uLaFsI2CaDcOFw4M`^+F`xZ+}z|SH^sY5*W1~5Va(Ya8J-Ef5V4w1s{|8=pWj6`#{X3_#RUG+;DnNSI3Or'
        'h6JTIkEWYn9=Ywkr1kXq-7$o$@>L%9Yy(-ueOO90#t;AW6EI}(hGcV}Uc?}vMhizqf&cVx(!SDv#isT_Q6ZeUk$kT;4-n6<&?4lK0sBf-f9HvoLjEv)$V|=2'
        '{5zw!sZ@#$&#Au?9xZb@bMA70ot+cm`;v2XUlpf8XbD&5r8ai#2p<oQe`(@Gp)Z8myD=r^o19O78v${P+OV9l)G6DA?~RS4PmEu{zTzRazg+}DI6-)H4Jf9$'
        '-WA~6h^N41qw>ea&X$OpwfK(0GFGy@_{!uth?>;~KfKPt*3rM)_%D*1&9T?gj%}P>V3zzo8ejY4nn!tiWQJ<Dsc+mAZqCm>5STgqIf1+(BUEzsF3_+2Ag{@Z'
        '{fVfMUwqtx_wmY2ZW-p|7g_Xa>3Fu|%Bz201<9hF4-iU%hvey(ZQK=K`b<)lzCRE<^$Q8bBfYhCA?*m~WiIA*Fs(Q)bbjBpa@1>q>$8RnrG>{r$Wd?{?e1Ya'
        '6J8kCtZBzFl|`J7JE_HZVbwP|3KZ`rDy{6rPN%qGyIjQEJ5Q(~4G+&ORr$=;qN{1N!V|@zXJ^%UyMg6RJ)S0#{3e3$RaJiX1ekwYrhzEV5x^=QUB8#o;W3ls'
        'Gto!&<?SXz#^SPhK2iP6SRBZs??IV=8~X=|e$;Cq$+wXhj>@Bt_7oO??e>=^etTtY&DN&5o|keb^Y_O(tuOZ?gd!j}TM|C0LExG^t&N0jg^dJTQa14v1RsQ!'
        'W%z<qNF_`9myy(i&uGI>4NBY_fse+%>e0k(r=Z*QABxy1g!r5dgWi93T7N^TxL=2Sf*oao_%WDhMEQh!={pjUw_e;acqtKh?V|R6z1W!s{`Q^m&zs49?g>bY'
        '-~>N4<b|!GjH*0UykAplNw*wDf(Ifi&IXO;@?t5Tkaw|$*9gb&bYkoNO=F?4o9VGv2ctrwXM6~8t(kr2{BR<;Ht}h4?16?Cd}7ihIhQB)yp1Cs;%@1$-xJ-='
        'J^W;xy8o5U=V4R<k+_=g%KDFlFX8LwqgpADf^hjZ7hyrfC5iKNhuoib6ZNlH!u@Nq!;1W-Xd_z0mTZ8Q$UTV<w5^%#iT4G+K+>blT;3<O*oV<L{7u;;BfVty'
        '$dZsV)4|iViKlUy8%%_3n5yEdkdW<!tNIbk92+6fSP64{W-^1?+TrWzau0+9oVUB9o@I@~*8RD0@}9)%BdS1VlNqVyJ&E^cz9^G~Dlw<}Lz;)*=Y<MI*se~J'
        'gxWHv215q@YQ88Z6jPZ>`MW;$XEu`+{72BE-UW@FaJlPG!z*(2UaIQhRbYwON2MyF%jod$Y61v0YChuI+^7t4-50{#aL-4^KNmNSn`x0RG`LQrR-z+^KtK6}'
        'gPk2^x)k0|2LBLBfq0BjA}qOuzLHMn{}3XATdwf3BhZU%Q@&U3&&-Uah9c*_#Ekcesq3$#JK@U>LCB)Li^>f(gKK8kw1eK#Uk9pr#ZL6IMN<uPimNtz5J6SI'
        'B6nW+lpRCF*T#pilq0sQp0hYCqFZp}6rZkO$0aPSajr$zPN?C^*+_oA6AhMqAu+wUjh)qVK#QHjMtBu;)fN#_!<=5%-gg)5FeSiz`1L0jUZ&mGsHH@6`r~@K'
        'aBAl5?-3!xhW5w!2vMVen)dMd);$_t$z<8^(H^yo$dyDdSq1das}Sk|8ZKNHoM5Uj>da#4@KMT135|J~E|3kvC_vz=e{SRC*mE89ONOP+T+hj|XF3(q3`3o)'
        'B9mhxIu#NO#ht9z6PT_j1G1B~abiqBr$VUN^S>Xt<y&?Y*n#IsB`vg`=f`egP1V2037DC<V&s7Xo^D89=Ckn5u_ue$dHb8x`1uY}-(1Bv#zzs04ZLGdh?Uks'
        'Rhc$l$u{h(h->#1or(QbgkU!CjDQ*%s3e^lHgbY_yaq?!d;$BD)s7CnuGJ2IhNI0Aj+A+4s<^U<UA`=F*sii?S6Lrht}O8Y(Ydqdx3a!uVNny!b=}moCmdJ%'
        'FQaHEm$FVX497&}U(-?|aTz#)U@`Ja(rNfL1xNnhfSEw;vW;aGN^Cx(`l~Z-`plepjId#G)mV@YVde(ee*U70|0g_mB5Dln<p~fXMvgY-wD|eXJSuRunV*#Z'
        'KzEf7An>XP6lA`R_<d9Z0A2%=G4B-Snaeh(I)20uK8e*In5ov+>x?HFYRb$s*)9jf%LWYdic6845S3TY6f5ZLXXisk>0|I4r2tY+6n%_K0K7Jk!iWL!-<ynp'
        'i6Ov58EMk4@)M%uUFGAu$=hSn>V^}d4Snp^Xjv+)K*h67SbkYQqwe~Bfw}Cklnyp8=NOgQ_faKl!1iJc!@HBBK2!I2>ucTt4ye}?t45W~18jGIbwdW{sca(7'
        '7h;wEz?q5J8j|I8U-5-ljX#)=<Z_l&<}q`H>=-}s@SZ^)P*l@jltnG!KxAqD8w70tVh@NVKTvy7`o%H|CB<4m%~>-wewxOWdWiXdLb=`MxVg5U%fsqoEXX`g'
        'rMPaj9*iwv+Nx`P-t$mG+0qKYI0I;Y9Lk&&fXkSlVEPe$lQjTY0eL`6hKD$=#t_h|23A^1{m<>Dnzs*0S_6or$vXn6pLa|RZSmY)DYR2A?u2`nrv23m7QOgW'
        '+(5@L{N3xUxWJ|E<G~8rYjhRVqA?OvGRLfgq5*StrD&;LPi+Am4iJ^ma8W2h!DlMaNVj|7p-y<ZR;s*$zddu_i#o8AshT2vI-vJ7fQZ*jeTsl^1)LV9b*ICL'
        'cV`fNv6WX%+!2_FzbZNSMeWkTkR+VSk*$YFlqX>7z8=w!z_f^?`ZVNEbsvsdiXTp*3p{$8LKE!I@9st(NshF+XA&G2_8hr}Q+ZMXo1*o3W85B5>z`bN9)0e8'
        ';gdf;0qAd0bDxU)=x%)hu1^82m0#ye>GnjLk9>^1J-gP#imFNh?HPpL&E4N(9Kb;Gb*Fn~e)>_~DKP+yVdK*ym}_R(G+N0kHe(#Ef3z^O@VMuf=OBRYcSD++'
        'Z`?GB_}5p;?d8?m)cTLbO^Z7K<zgf6l6(oDg#Y1EJB|Rf8~|`=s~X8>4PhU}nWQ*Z!4H%=qJa)u@-19k?jwf=f8I6beH0J$GI|ru=AsXDl6`f?+Y|~7MKQ0U'
        'hM2#|S@4(2J`k6q{ZGFlm>kN&i4(vwSd}zi366f16c6lJHE51q=;>_teBc%l?0=?YOG`$ule&mtB%KziH+e>1<mTAx{#5f|J?O~3Y`On-?cav(e;dMVf!y)^'
        '%Q1TE2QH8+!hgBqck`C016ML*KCTy`Ln<E!{4)A1@h{&)NmKv7NESLb{$G)xn^(Dj<j+w6$-f>%FH-LZ9Z4$n0$B_yOX~14Y8w3k#3!XbUb~~2S8T#K_kMWo'
        'vp))@vt(jNLH|h$!SO<Tnjet+E=*q}E-et~_gv__4!lvy%vTQ|IaB?owIlx;z%?^?wsm>l`gf=Gh8qhD>+fG&EQ6C7v+X2otp5YUO5+*'
    ),
    'solutions/I002/02_large_02.json': (
        'c-rlKOOGVUk=}iQ{SSjW4FPsC%={Ih1AztlvVa5)1l@LsL{?=~caqgr!OX0l2f>4+ixzr7z+M*%Nqf*mkf8HI(w|vAeug44-fo{|T61QW5}*OWnfk)a+}-SR'
        'bB}O~$Y1^GpM3V&-RZnLzn<>?(Pwx6^oxJ~=l|r-{_)+9FZj#-&+CWt;bXo1xO;l7TY*^8hGH@OL%rbX<*5}qA3k(4Zo`~<{P^;Et~<kj(f#?^XTR$I)n55n'
        'zdt-Yb>hX3C-8hcG}J<qSc^Ts?3We>bYC|w=WW~X<N5O!`qABwS69E_97s7pIp8zk@O-Y15AS!+@9OR0`STb4(cOIgXA9Z8ZrGxS#im%<OT6K7g;cpn6*ja2'
        'h<Fp?8gkVp#YIQP|NQmZi)`}Za*S=HK7Vn!C*Q^#a5<2BvJXxDy#M^gf11yz^zGnQ)|gv1`3y=Mmr1#>@w|eZj~haM>i=VO7a}D60EBcuEW3QMacl0RVw3nE'
        'kSF2$V?iu8A+1?oxlMHIkeB5qhCeL8`~w6ypC@00A2^?c94Onwy!IN0){*~!9LTfo+dQYfP2Xd#2qITFF$>uFjn9bV(k4{vToKZyOjo$n{j2X%>#*JP>9Ib-'
        'MeSJs^0hvlGm3rFbfml6A77g7?z~+%a`pyZ55FCkREj*MeaY;r%{GUJUu++bFCT6;yioq?QyX^QrQzcHZP@B)0*<a|N}JbO^?#i3`af29!*^+zP{Te=x#<%d'
        'wmO=Tqm9kRKNg+i_dH%>v+0k+=k$Z}d6Bi7-RV@fhK{Y($CvA=dqLOZVPDVGX;+s;n_Wj=n<;NB_wMbo_SD`q9lsf`_WRRMO5dxdL%AuO*7W+$0<_(&il3B7'
        'S8bPRQv|K;^}bWKec7siQeIoN&D5^TTHD#(5g2&4_J2}}Sv5{=%+$u$yDianzhV8P>AvP#xxDMi+g@({fX}--rcauC>!w%Rqnzf&)uu07D>?gi{WFB!@!>RY'
        'HS-Pio1cEcpMCzZ_|akt0vXrJ&<&Z`%J53&3u<96%zwcxoFp7uI7lO@g-J@gH$Rn|d(q7=ydsua3yRpfFJL$R=BIDjC>KQUuv`?~d)s>KtryL_ZGG@oy5?;='
        '=C?^oxBh+Wq;wmk)eV7^2vTA_j<-ol^o@4{{d~B)Z)d>v{^j*~KRwavFMK#O+jqOBTh#`hx9oa2oDMI~OXhyPEw;2RTI9_<9|n{l$^hky1<FBMv_64I-(B<t'
        'NYbdg=x3514#2|!c-VmeEd*#Gpe{r-f`~j2FY4K_5>ih{J;~N-@V@{Ffk54X(bM36i84UFBmfNo5R#w+0rfv1^?=kPQjbVIBJ~7^pWyHl7(T-p#Bc^NoIwmj'
        'z%T?1L%>4_1V~VnrD%XX2+%-)J&4dkgcc&SkR**527=K%a6=pfNC*V#jMN#aGg3!s$iWaen1&ph2M)~xhvtDp^T45b;Ltp9C<!@~gdB3dN6z=i`5rmnBj<bM'
        'e2<*(;RNz<0(m%rJaWEA&iBaq9y#A5=X>OQkDTw3^F4BYK+X@y`2jgUAm<0<{D7Pvpz{NCet^yoaP9;+cLJO{0cM|o0uWFD0t!Gt0SG7n5d|Qk07MjkhyoB%'
        '03r%NgaL>!01*Zt!T>}VfCvK+(fo;U{fNT^qBWS1enKt)0Z2mtC<h5i%I+r=frKKEPy`Z;K!OoSFailiAi)SE7=eT$kWdCoD1#-G!4jH432&na?&1h;<0zml'
        '2;n^l;Y|nyxP}s3L<burP_z;ZCP<)YEekLkp<V=NB8(=o=|FHkAqx?AB4K|f?9YUaP~4Vid)&c<VQ8enMk;Kik`8H6DgePQFf`KQjKm3B0jZ*gp%KPLShB2#'
        'p%Dk}nl3P5X=udbo_NJ6VDDcJ(Gega5U3A<c_U%MFe8{yCs0^Q7?lzRr5s}-QDnj4fjB%6hX>+eH$3bH2uC%{H~|s@fjSIFg~L(da8xiH)ff&SEGBFP<59tQ'
        'R4^XZ7!QfUPB=Ue4{dnZ3-olN7~(+!1v9KbA!$*V{|cP{ieZ)s7^bcQr>+90t^%j70*0lBp%I7214Gl}ctjp|#^cVQ@DQ3V7nC51EL6|}3=W|b*hQd#Ht^y^'
        'c-D0|V>1j#1EWK5+Vn7C7#i`|h{r}eSh5+0hGA$JhK6Bi7_Chg6j^|g;W07*hDHb*A#8-O5r>U9Y{X$B9vku42%0hu@97*)X%6q{91M+vp>Z%YZVU}cn6NZ7'
        'La-k&G!BQx;d$rqymNToIUE{?L*sC0Je)EfP8koUjE8aYIGcGG7?0<S$AR%mGV?ex9&aLg9QK8=6~=vGY{X$B4jXZBcL*L&Ur>UwXg`zSUL@iDOu|cV!b@gS'
        'R^EiOd&1d0Da#c)_vj)3&rW!>LlTDbCgFLL@VrSl!U;z>DP&9ef>ob)@+n>q5(0CFbf`E8?LmT~$bj5e^(aZR4jS;N2Of<;q@NB9$N>SV2jstq)FT{!MEVK!'
        'K0$rKg7f<t9K`h~K@=EZXh5Wz9?S;Nf#R0F2Z6dn&5H%32T}JuYCgd3i)UXw$Uror{zugRi29#U{}WP2)9(zTe+JY)gQ1^6$IoEgLicqm*18TN32_efY+KaJ'
        'T`-bjLbIn?SMHXo@t?BvOM%Xeqp;Sx^nHc(gmbP~gEUmM6{Gd&n8Q+nrP`1?x?;32bt}cRl(-lUYb_R7&%;=(F#;Hm6=>6YSk70oK+ngtGTzfM$5>!J8LMKA'
        '5x_3KScCmG>{9JWbBLBMEC*AW8cVPmI+B5eKpyKH3mk!AXV#Y^&M&WpawP&x51X_cCDb=UET*AvT`A(+uv<tlv^6{vy_6A7YCgu5h@4w)7^mB?n_W@Gl?VYf'
        'G)gb0xZIV$j$87+_-`I!S~_<)8|YqMn<t4+aV2sgXt7BXbz)4slDN#|%Udl|JF!}}Gi2iKJu<DGej@ZQ8L3t-4RvprXjb}Za(T&Yg?6_4SCdxoWv*P_GMSp>'
        '$y_6oX(N+qBa>+Zl4&E8X(N+qb1RuPa`|qCRO+dWVF^3g`&+rRkt=y~Gm|!QOV-E@StGY&jogeix3Xv>w`Gl7(;JXO8<0aAxt=$2GuGTpppCqzZHDxzC$~o4'
        '+&1!wLvu5aHn;O=1MYU4F^hWkaq;SAcY$Qb2=Vtu8g0P+ZgV?{HXw;Mx07fCl4vs~(Qc57S5~_V9&`;b`DPw%Zs*bFW*%*B=h5bN9&K*t(dKp@ZD1a4a2{=L'
        '=Fw-cD}4sr(r2(QeI7TaF2gR{uMCsA;uiLK+>OQzle#_KVuq2h=YVccEuUesT@Q2v@Kpf5>gmEOECSsK+7<V!&*Ki0GfcLdK%Yy{ZVB2gfo`7!DF+FGa>Vkf'
        '>+`f}j5){>BoJkp>YiW0vEcKxON==P)DgwTl$L{F?1X4Gq%aaFAyJ?o08eFg$@8?y%X%8o)Qm{ICtN0(0BZ<QPCg|&?_T?%cQ2N~B-TmL@a8DYxSaq`?;fI5'
        '`PGdkzUoJMMW3(gf7|cI+@|E|a^z~hd`sP38{fBEe?vW7?ftjgctby3y?z|L)4hsT&Fl4ina5Y?80~bAm(lgFxs6N8^uk+v)lV;?EtVXfuZQVfvH7DYwCG%%'
        '-shUEQ?<}f(@R(I-l=~avwB?8KaJ6!gPboTy7D07+z(2BWO2TXN`Jy|zKm-1;NW~2$m(&xd0Sq88gSlL*Kge0!QZ%VZzbsJ4R$NQ*YBiT33vUbxs~wOcV;q5'
        '&5bBEGD@imadG*2jG7xUYK9p3&2mUHu^Sn%=2pO(TLEis2CTUiu;ymKnwtS@ZU*dhcsISnweY|QUmhJVqd8t+e1Wl{etl-&W-gv`Lzpw?D0Q*g?rK*|neUT&'
        'v0(`>t4*AS6v*X5ggVl%>1$mVGjDi2h~Ytcd*_CUI7+cWYIxF4IcYf;Bbykb4o5tWh+Px0k%WyTY-G4GDY6TMi9se}kc}8*AqHV$kcAk8i9se}kck*%BL>-s'
        'L6{hXi9whcgo#0z7=(#I8Zj8B9@bJ1YpI7V(PtcewnU$C^w|`BHbtLp(Pvxq8AqRS^chE=ar7BSpK<hAi@w9rcUttF7JY~Fi!<dHXUi`R6Tq1W;7kN?HUc;s'
        '0URcP!vt`c01gwtVFEZz0H+baV*+@M0A3@2#{}>u0(ct%yd}kWoMOBs#durzy)FD6hu`DydmMg`!|!qUJr2Lu!XI$>gBJdvg+Ji%2UGZiE&Ra}{(!?DEa4A0'
        '!30x+38n-SaPR{Te!#&GIQRhvKWM>^IQUTue$;{=aqy!l_|X>pXbFDA!H<^UM;!cU3Vt*NKibkuw56Ab(@VtUh?pEvBS*sINE$hkMvjEZkxb-BHgY5jIT9vE'
        'vXCQTawHQul8GG2Mvi17N5bStIQ=A?ev)$M5#`~>gkKIJqThsaeg>I@6dR=aLy{PmVJX-NDKbgnamYI9`NG9+;!T_%>{MQgu|;e+a*1IR;w)B5u}f&xCsMPV'
        'GMu55qKF$ew-cNcBTfH8RQ-w9DCji54KEPsPsC=y-g9x2W*T!YHM~@P{qfo2eMyTT@Lg$PTWKL%iMduPR4YwPD@{ZzO*|`YG%FRBl_rvv3dc$##Y%-?rIBEz'
        'g<qwSUZs&;r9!R>r_0KcEh|g1tQ2xpCUR9Ka#bdBRW@=}3b`s1xhjQRm62SPLaxe4uF68L%1ExtNUlmD*YtWT!f!9eg=sM^Op9@0T8s;2F)nPYWMNz-3vHDw'
        'Y^!9Ut&)Xxl`OPXvaqg_g=v*6tgB>UT_p>RYou_EOk5)q*T}>*GI5O*u93F!BiqK0Y#TqaQH?aJk(FwsQH`urBNNrgN;R@ljWnvULNzu~jZIWz6V=#6HCCv`'
        '8r9fFHMUWWZP}BJ*^{;G$r{tx$}~1Hjjc>$E7MqGnp2qOOiXhora2SSoQY{pVVcvJ=4?!JHl{fn)0~lMPGg$0B~Pa%PiIY@&Pp|BrJB>I<`t@W6V<$lYTiUO'
        'Z=#x4sOB}Qc^lQdjcVRTHE*Pv*Qn-gRP!3uyp?KR%bwnvJ-s1&HcCBFqZSl3YDH0_loT~nP0<^*u51$PU)4!f_oO$wIJ_^N)t*gXeV@hp0^4@f?8(JcIf{W@'
        '{e}u5%DKgo3i2V7^UA1(DXy2hO>%6K8=mT_)p3&;*~A$3diZ*#T4Ohfkxgu<e0Ejn-mxkZhg4An?oNsuhnK!9bcNv+Qiw)2qR};?k&S3%CmI=vMhel$NHj7M'
        'jci0C8_`H18rg_OHlmT8XrvI0RHBheG*+@BtJ#s&?8r7^v7K0KBo-^gVk5EGNG!Gyi*3YWg;;DO7Tbu$c4DzYELMrdDzThGET<C7sl;+hHgvXZ=&of$r%=Zk'
        'spE{)aW?8W8+DvQ9cQDCvr)&{spAytIF&k1rH)sq<5lW-l{#Lbj<-?AU!#t<<vVZBcix!qyp2rWMkcS2$=k@}ZDjIxGI@neUL})P$rKba1(i%eB~wty6l`P)'
        '*T@uXWD0gN1tXb)k^zG;0|sLT3^qCi8=ZokPC=nlQ0Wv@Iz@#}QKeH<=@b<@MH`*sH9AEbouZvi(MYGL&?y?}6peI>wj3C3IWQ_YFe==MDtDsFouqIlsoY5_'
        'cap-LWaCb{#+_v2PO@_+8M%`b?j$33l94;f#+_v2PExp&YzZ&f5?=a*8$?``)+|1CufI(=3tl`~Zi<y3IhU)(=f&FFhqEAA1sV4pK4@*0-_6(Ga9l|C-veQf'
        '?9ezG{o!e2El+FI`m|<IpmzN^X`|MtHRd9<My*n7%w=lLqE1coo#o`9F&C&cYK2-em8jh!Q)wh!sc^2;C|6n;S6(ArY2;gJq+6-6t+bM@)VNk!sa9%CE3HH;'
        'ukoz3(yX+ytkg(WDM_?4=FrNPLMx49m6c=FHI7wAj#WmERT{@CE5|C0W0jR-mBz8k%CYJi$0{qwDl5k-jblp1TC?~~hFdFjVO*&T>q=c%SL#ArsSE2mT3FZ7'
        'LS07-^Ez6n>u6zKM+<cwEzIj^adjOn%<E`jUPlX+ex%Wltn?!z{m4o`veJ(<`jNU(B=bg*u5J{`Ogd6YM`qHIN;)!=j;@l9%%meT=}09VYouc<>DWj*wvvvm'
        'q+^YAtdfq+q~oikV{2ArYgT17tFlTtHdBtTQjX1(V>9JgrJU0!=d6@-M#?!W<(!prPNSStDd)_Tb5|+ntdw(B$~l#C&YV-7np2%Qr#dtJoSA-3rJvX6=dJYf'
        'M*4Xx{k)ZaUZbB^>F3S#^H=HTt@QI&`gxUp-b_EQ($Aae=hgh`&H2@9`E@FJd&4<;F&uI<`>^E+*163^ZXrj3{_q4j<S0q24(Sh*)8#1YfJX+z&z_#9!ZHE&'
        'AzPyn=||YUd@*>c1<S1_)PW@XKh}S_93&(O)EyweSkV=85a`S2@KcqRkOb=D!=k6D+A8Is^!`{`<#P};51dc(TehdEI4b3!=>1p{^+uqCM1lTze3GNW`HY-D'
        '7Bj7b$H@DPygwExaSn>%GxYvge#AKlng`xTMMP5tQOZHl`>}4w=O77}I^_MaRw(8m(r2Xa<;<Ikfqaev{oea22Pt={gWex2cv23c_JRAyLY$C;pnc%}vG#^@'
        'kdP!$XBj<@@|H)=pDJnuDyEJ{Q)jG;2{|aZ=b`h*ikFasp!>l0W8I3&LC`$#eSph$fXnt+q~g{fShfRPw#QnOOdl=V=qo}~aY?3+mhAwS?XhYk69vm|fXnWp'
        '{$mNEWjCN@clr|05{xhc5z&7v>&PTQ03xFQSiF&`BmYN4|LHS6YY_QAqLpK;vdHwot|_AFgUThQT8TH5qd-5&=23mbTpST{RLq~TCW3Pi=`+%Iz<uabIa5JH'
        'rtiV{6QqAaYsXlY;Bt_VB!i|R(vPrxxN)KYMnK~?;e$XK>{CV?PQbzjV;gR?AyJa+9W>!b6NNxYCU|HfOe66ECXi$ZP6=ou!hXc5A6ZmK8!TYL(sD3UNr*)I'
        'k2VRIf$;Ebp%if6k3!&*ViEjg!)aN<5hc#Tfs0ZNfD>vJB#cE7hL<?B!q6|^W`0>&LEr*3<FS9`FFKqS#StqjQ)L8E4$CAkmOZSe>Qwabh6OD7HWfI$Nf|uE'
        'N5X>mQ{94Sk+BViHW*BvsT@I!(LsldKkl9z@z|?FWP(7Yk+Gbh%0bFA_E<QOsSi;p1quv|F$oz=a($Q%{wsls**l%_JAon#42R+5{mp!CFNKi_w9Zb4@s&X3'
        '#7D>Oi!*mA%wqYQ&eN$7xMbFJSne`(oF-A?1lk;;;&Yf4D~zo$91y{$Mg^WL^EtMFz2X=&Tjs;*H9Ve7OO!-Lm=2+f46VR+dOl!YPv+@7IUD|Tn(QSEyE4wb'
        'nB$E0R?`77!qJ$9AUO%+LCIeZIxP=;gT!%fJTSvBNQ{Ft9okX`!zi&5C5CI(eEjMq4Eq9Ct;HEDNt_fMkcM%XSPK*5g=cX}8YE7NJg_sKe@av=9`i|OE<D7k'
        '5-?$D5GHtJxj3%`(jZFnv1E|ASOVrV$1F(miDQsBG{e|2V~i?^Lo+Z$9_<h21HvR=Xrn^x^~zlGI7l9DH5R9ON#YD~u-#ak)se(Olsw#X%%^bD3}e@zjmP4+'
        'jetDd3WCSm<@md0QJ`oKmBi1s4KQI?-YXQ75eds9o?<j2mZT(~mG>~AB?BE)F*d^32t${2AwWkq4*R6Xr4^4o+v9}Ab1P@~y^!;Ccq&n3fuRNPJLm)6-{4Xi'
        'aux84=mU;A1AYkof_vB<`TOSs%m|jhf<C~6VdNJ11Ly-x7)CY{9E<!Z^Z^#XhTh@?<3mb(NRJOG@gW!=QsP4}K7`{#I6j2qLpVMJ<3l(;gyTanJ_O@KI6kDr'
        'hv5vIzDSV=Xgq|K@nI!C<5?^)HC9wmnX7o%r?E6B$qPfDs=Nspsp*pu9HhK9IvB6%vk>c|kn?m}i!3ELxHJ}`1aSe?ot&q`+c&w#9Za9o7aycJYj*G?oqjb('
        'M$S!#B2HcaGi>^x1DE-Q@iA;F#04<Rrt@9d@bF$>9&3lE+IY?j3?*%7aKeozzF9{-oNv?D7Bc@#-&znjLo35i8zhO3S+&Xy;aNK#1IvcTA1%mnIMc@CV3N{!'
        'Sa6n&hr*(dQL&Psa}r|U^b0i^KAjI|BbrW#0WMSYct|Xzhe(AWaAp0QeuO4T9Crw>fYZ5glz6{44*~~^;B<N{VZt!-PExv(P`rb(giQy@8EvM|1OQxiW;{-o'
        '(&O)iNO>hx(@(~PAaL9v9IEMvS;!Be0`eeK^RK^1oD>}SCn=ptDB@8GR)YC&ek)(%eKr;s7@8Skl`W!aUa|5pCM5xmC(*J;!<}l(aSuD>VH%y@op<5_%%juG'
        '@lN83e_$q^&ZkM@&<>%a-Sd1(4PZvQ$$&SRLEU9)8!<N@c{^|g?t7H2fydpN&aJ^>jF+wX@LDbkL0c{G92*VElohmGh72V<wD}mj0v9j=(B}=#^I>*XfD6~Z'
        'uzH?Pw}E!0nXS+*5d2QTd2z%I3{8jJ6k=B~pIs%bXN0!Z_^Siw#c?;X#EK<WEIDP2PO;<W5xNa$t|zZp^NKYOdQ~bB91p)GI{Xrq&WaMpayknKu#(hEEsFEY'
        '{qTyVi>w)D)i9e3J3Mx$nsw9gUD%Z6`l83yylTzg?&Nr?{-!L#@*6D$WkQ#U=QrhSCx%?+R*sm?;NO%kZN!z!Jz%Sy<J!!g&f_U={QM1T$GObKKV|7QVSYm>'
        'mbsLi5YusenHIk*R}jTqsBeK*-wdi!E(Kd~qese3nO`CGik1uJ!~HUG-qgSpcm*V>0xuKeDL;VmQ;q4UU!=_fW|rx!A7%4G&E|!g2o~r5*dnVIS+~g7EIRBt'
        'ZR#&xYTwYzG>%kdQeH9ab;Dlm=vX8m)kxb5kYz70Rt^Z=N;3*~0#oS#>Yuh5psSmKsf<8s!3CU@1$?R_fL(KnsVi&vTv31wdc`1|x2#5$wWzWss*Iz`T2vWF'
        'mG!8y8dbg;)v4@2YQYU2D;qr4qsmHD`D#>Ik18usWhJT(XJa?5&EUe2k1u<P`5n@=l#-gqx`ZmyhVu(!KFNpcl&$+zpHN*{su$%7SCgPqSAeO0A;pas7p`=g'
        'ReM7rLwkp|SlBBkq!z~K>61x$#Wg(*%JnKg*Eyg*kHrqHn>LOrWx{%Gx_irXAB!O>E_3ZlGYcpDTn|w$KPp&NK}acPug(3bOroNzgTa}=E16)bnxK||8}HGt'
        'nw*t)na_(V3W>YX6{Wa9ih`D2U@^scuBJfu1j%wwFqnPg+pTA{xG5-v7}><&?h<x>uEBtNnRI0@Gxi!Sph;Okld=pXJ!>Z=YbTtw@hGR#4DX7KU*wh$g_xcM'
        '2HU=*4K1^PkiyIoJ$|<p>AQnSLPC+GB1uJ(iYygbDza2`Qqf68Cl$R^^it7F#UK@fR18uvO2sG@qf|^%F-b)b$5JYmQn8eZRbB=9Zpii-BnbehLx4Mk$b;B}'
        '=mYpefItKoM1VpBI5gy8pJ7thOHUEt5dk6*U=jf;5#SO5G7(@C0Xh-j69GcW%&>pjir0=V7y*n0MnIQ<E&*Kzx(sv~=sKY5fUX0&9_V_Y>w#_nx&i10pc{d1'
        '1iBIECZL;uZUVX`&=oo3f=OL*V|c*`V1OHlSTb|;AW$dJHbHVBb`hc%A$}1e7$Js@PkD+Q1^OQK9?^^t&j=BX5Yq@zjS$xek&O`B2+@rY-(>0Q9^?~{PCzyR'
        '$pqvQkV-%%0f_|U5s*ee76C~F<PeZTKn4K`1mq8pK0x*W$phpLkUBu-0Eq+SjUjDhkWj4hcVG5H&d4B106-lA+#y6B#2!Q+z#ot+P^v(g0wszuPlODUx?Xw;'
        '<Oq}^P=-JW0_6vk9#D2b$pPgClo}S9p@V*Xxp4P!_jK6r&WD%h_R_Bg*=Bb-)%zAWA7AUyz{AUj=BYl{+sBvV_Tgn;@3$Y?|9{HF&h^*Z`j@YV)^Pp&P;Z;#'
        '%g2kY$KBIulB&OM>WA|M9~!;%<#^cLKh>wM2&I^ge%dQfhv#~C?Dl|>(+vOeb+<pZoqy=^`V7CTpX=l9X$_uUI<rOp_phfxy{{jB@yGAR{^i5&@VveB=F)6g'
        '@$C2K)A`t5K5x(8G<ECx*XQ%e*yG;t+G0MCtS{%6r?%T|=sK>{Z{~-XZ4c^q^>M2TeAs=x{djnJ8tK&i{zKwelA|h-3)Sl9HXe6}r<OyPG53R7c<OTX^>`W4'
        'U;JzYU!PB}P4jZ>i8JFL>ht@T4!S$m9Zg@)o#DxEr|s@}zwKRdx?7O{Sf5*{mA!vGwf{b~g0K6-`PNM6#<_^f5Ip<HU+#b2lK=3r-qy$C%keTN$;C33E+wW&'
        'vFPNd$6r(Lpi_=7?Qk#97~Y8(9X0Crhli(nMZ#`ehlgLhHruEA-Fj@7i_h(}UK#BES*m~b8L$3ItG{UVmtS8C^Itz3|MS;B{zH4d%qe=;7Zc+0r(6HI9$C4*'
        'nErtN()a0U_uc(R-?RVtySs?LPZzDb7rwj0`1^HOweHb+evmhKv;U82$~W)7IUOE$Puuh1L%m)Kx)omgL8bO`T9?|l$Z+T~ck0e}l+k{bsMBzlB2nd&pPj&^'
        'd{_IPYAaB7*R{{cw%5A`mcPGLMaRqQblJyfA1-YL;<|XVMM8%tzm3#ht}Z=NJ}=v~cqxokzS!Db_m}JWS9i0ewW*H}b({D1|37g5Zv}4HCT@=}U!4}arePbg'
        '*b5As<aQUZJ-#lt)Q9JGSF%05-*M>1c(*J3V|>`{)8pf=E~&1{z2EJNd)_&Id`P=}T@?>SRgl|1>>qYi+}}Sw)}h@Z)b|graCgi7_H35QBD5~wQ`l9-V@kn2'
        '+*6|Bv8Me4JyH=u9rwN@a*orktRD+{c#N^$-S76X3X|E>%hShpuQyw+T$T8~N=5CtaQo_EPmgKW>QPnPx1-?@$Wz+yAGvy@YF{|IFYh0{f7sm@_i46#tUn&='
        'uNIa$xT5s?a#wOy6`@X^9(IqM%9`%u{^2p)`)ZeVU2pg8#dc%Gao>8bPQ>@E&fUCI-q*9;d20RkfBehe|Chi0`@j3!-~Gpb@#UAl|KI=N_y6hN{_fxZ_uu^I'
        'fA!^;zxkhk^_#!^cfb3~fBoCP{;ywt`9({|)Pn!*Z~p#&{hMCx%P)(t9lUX@o8949?>Egi-=|BydlwfBoNwrcUOxE8I)%rgE+1MN+{ZQnJXZJhp4hir)VM2>'
        '+t<D*(|zmWqAqs+A=Gud6{U7FT5-C|=E82jYtAcb6!osC_K)OS;@(%4k9F0OsiorM!y~mmdJOzn?&|$Rn@cL!^=DW5un*O~O>rqKsL|d8w2865Cs;M{od+>Z'
        'm(Kpv;lrVwjP1R`^S+zUUAmhD-XH7T1)c7|o?E)UG_B_0+lynj?G5nmdH3{9d&{@2zpfu%hi(7zCgJh*sa>Dz?oOel&hA~k?TO!wW*P0Dtg=Thy7~F3wFhnh'
        '`<o?rQ&K<enigG-s?BM!^>CjVy`OGb@7}#0U+xe6?fZPw3GW}qTl~AXfA-J5INU9_KBx2U{Cc`P3dr|N?R>fTWV)|gZiwJBhjFt7hBjQXJ%1R4O-~^PS@bO8'
        '){XVm2Le|g3tV|PfF2R#8&>V9#sA$MzVduyiteqa9L5piCm#B957=Mr5yx=(){~HN?tIGgkU{6_Q;~&C{up4mq&y)RJM^i~Nu+b;hZo(f?y4a`C40|`=Qbg|'
        'e>u+y?{|OqSHJz6zy8Ue7X|-h+)*{h!-w`prq#V9z0JFC@3gy~KABE5`LJu6!}Ggsn=%iNhbd`X_GN$iC++|K57E}>{r'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-l33bzD@>_cz^*bb|uYxYD>Fts)_fv~;TEl1s@dwJRdcQqqE?fKt+(OLuqdN{7$o^Zh-4%=?}*b7sz*n7QZfYdNBch*&F^opJuXeedLE?P@6|CNARa>EVu*'
        'o-to`U+R6tA^ABQeZztiya##zM&N@uTs-V|iz#FG=gA)xhX-H~d{B%#ab&KZCgQphBNp<B&0yfN`SAAY3i%Ix)BNuw>fhyo<?YG8rmH?}Wbiri@OE8$eJJGe'
        'py2QyCTcSz_)LMLuj{fR@a)?1-_4C>NYGUXM{n-+&CuaSV!w;MyRCZ)1lLn8yr{sNZ<mMu=t;LMxm_4UP8r*UZ#NaMse6WIk)`xkw+`3UW7V3^K@DPbp0X<P'
        'v3nRl*=dIoJ@InTOZ^PnOuCoekAB{-pabnf#M1h!tV-dK+DAUTwKh`O^#};FCJ*LuGR1~)IWvnbk}~z#sS{mVc#yVwtnedk28RSlt@L;3g$4*EkmAt#7?5Su'
        'bY0N-o&aI)=e%P|HtojJ_r@xnqW3VQ<0-~^NqrXG;MfAAO6}Ecg43Mu{ybOmnOdh1dEC7KQ~99J5car)Aj2m?q4jn8CofN(q;ugx4YIgZau~l4h#+=tK%Bk5'
        'tU&oK*`uMh6kDX7OL~vn)N9A4Zu$9Jw?{)^Dfs=E=*?2wOngvm|CkkXa<uT$o-LBsnWA#&tdn*Rvy1Y&+d2Z$Ae}sQ?Y|xg82$S*gg)kt4Td~R>XCN%wrwVX'
        'XMRoe2lTTICowIck@jOgpkHp7h?T%0^!>$FA|h#h-C(yu)PK+l_9&F-mN!p-wz0ipWrO)(8VzWcOewGo7O#LP?>`47&UVX_Z)omPk=Mwj6tt27T2ibsrN(^#'
        '!URxP)%yD(B8LiIg7b|A-gmD93*PXIM=@fYn2O8#Ljj2s4ZN7HqX&%ABC$8wqO(f~V%8S6MRwwvj^86Ud>Wma(<b1kt5<D|FYNq@y@XTk<%liac;Ul_(lAyD'
        'yR=ZwJGg%b`~a9d;H2z{!J?+ImuXHl+_e?uX2#1a&azHbO-o4#GF7YX1`G4R3s`5#RtbZ84bnmt*PnM3a_ZLafQAdrPMBc&WtU|70!cvxvWb0Q-0WUEWaz8)'
        '%Apxv#jS%#sC-_W6MfJ`?A}=EiQ1{tgsi>E9LZKVka)b)o5xv<CMX<X0yIn#_hNu%lm|7>GFn=k8kc8kz!i-OwG2lo#SSX^w0)0jg~C2Ik;eyWP&jbDTrehs'
        'CBMD;HsM51Fq&*{$Jto@awfD0&WsDu$OsKg;XSPpLd&FdM+eH%atk;fT)ZnPl%$2|bGip{p$iok{b^pS;L}VpD5;>5HKIwp%J_6%SQv162R%^H2Puv&6Mvdy'
        ';c7yjlfbTnF%+=J#i}ypHfPn&ig~M^CW>pix`Qr#o0~h>h%yv2HbT8a=FsN5JSX~(sh}eI$6%i5-cx_qEFe{NvOWp#DO5`R=sL}9X8Ka`ZI-gVLUq2YT~W!4'
        'gWvXrB!{Ezi&OSO+ZVM93uJ5Yf%gbTH-$(x8jAUZKZzq0Ty&XfFUII2D>KeA5?d9UbP_@Xvj=TGezPXra9_!1y*#}blf~aN7-K55do7s}YEf%9#>8*`S|TIV'
        'wzg>doQHsR`m{w+Vzzj<R2J9iV8@12o1OQU<na#!Yfekv63w-GP;afHtP5G*u5CuBSH@9AS(tfLedlJwrx{!p@U(&c>T;F2s#_>I$Dx2Tsq1-!QR@paS~_AB'
        '<UHL-cT%oRz424S5)*je!1l0)nhK&1;zSqnucLD&4WTgB1FW8esfYW;_yOcFulfdjm0Nz^yvE`e97HabQ2G2;MfOn@t7v$7sC*EAnL!1q<h{w_OM2(5vY-b*'
        'm@KY7t*PQ)&aiO%zpaL9&`SF&=9NhBukX-E+XF#>+y!FP05^_}%1OTpPo*IgJ8{3hItTly-4)K7xCFsyBu?T!F^m8Yu}=z*dd$?V{2ovLUv|6wc!<g#R3lgE'
        '<G`Btw2NY%ZauyVJKg$gZ{!)YJNGW4st=9kH`xJm1Oan6H(wH0e4u%qkf!rxDwW2D{6TF#GZoz(;NQVXjT*T|^XFu21mQX`w+2Q<Ugx8@rm)D5jZmw3xV)3|'
        'TNqfz^lrbs2Dk_R-%XsG=H|DG_II0gBS3R3-NQp4xNuelVWTZmq5Y?k-EW+UV7r#MiTi?xTV_Jr+H#d!Qbwwo1-QT;G?Xg32Isz|@bh}d7Q+{SV+`&LF?ilk'
        'C-QR!hdaKQ5HRUu$pxi?X$IMvxD0SI^6Ki13kDP|^n~g^CdV{KM`!ip04D(FK4o-sTG0<RMc5B}=vsKI-(i06cLzbmN;$;9ogEHqF7?J`hPd3qXZCm5?pBrq'
        'q&{CoELKlbO09Ch)pF8d2X5WI&O+17CTUGKShQH#D*zYGgFTa77gRGexkWYCgac8DS~w*jDym?6KWoG(e5~wt<qX_4SY8!s343FC-h5ZpwQ{^B*Xi{hl|vy)'
        'X27+x6Z(+8*^yoC6ha=WrpQiZZ)_Ia#Th_7e4le*imUVn&7n|;l=!J^bVUM#Nn&3dHjz%H!M29Sn{b?{**?!0T|IV)$~m=1Dh!TNJl!t|VjtqX3Jm3)+O*u8'
        '@v0mGNitwx;8=f%x-1Ij;>?J)=m8_6;~r*0dVeE=QXd`KBJ=yjJ61j&CIHtJ@ZyS*>EE_&N4q}O9;+cqEoc?$E+evMO5JRI{CFt*Lb9qk_@3o2%8b1M*@4k)'
        'M59T8gy+_q<`uJrRb6ci{sx4frF2Y(LU+%IwcDK%b2HmqbJ=5P6<?QWsc~FIwm0O3fXMY*KUQeQ$qFL8;z_q)|9*X%)W4b3@a_+;6)lGkFRPRTiv7)X(_8RO'
        '1ltnml_?B=<7*lcAB#3%)S4H+-^Jac^_r-2GItO?+q}tpWIKcd?b*jwC=P`T49F$Fb`Q2^?L5tI4hREyw*Dc1n=4RPR)#4{yu~8RvCx8rWD6BbhPqzMLc~o9'
        'CiaEuDZ!~gCc&xC?eSu*h@@V*!;G$$1V%kTwCB;pGs--JQd;a9Ke4?Mv&Kk8$-{toM~ae3j>g7+H~aEVTcvpVMl#YRMCnOe^X!<LvCDKmH;n?mn<*29!phW|'
        'sG74sQ%BZp+g@yLS@jyFPanYa5d9<aln&W4c_@xI%?_xcN=bf_>lD3N%8+KTw}Md_UEWa7YxdhKvDC5s2*E#_b_<<v&JRO}f(RC}l-~L_`!o9~UzQHmj}9GZ'
        'AQ9z=V99YxGaXapW^LKek1f=t-%pY^(>>zaAqGsh#)l!9PXia}#~mte_M=qJOk6{*xQ2u1XBUGDJ&~x>pByuD{|$-#Z>TS*Y3BA+Ir~Z|?_=<mC-NQUiuICK'
        'ia$!}%p~1l<_c#wdfwxZWyx!#GiAS|(Sw6-$qV%%)SG=O<;pC3FE`wqy$5SII_OZ^Q$f{?Vgh1DT8c40lm>nGX{>@mnEOhtGVEP4>l<g$g9LBcjR{?TO>qx`'
        'Ft1sIrCVhw`&%#VH|2)LEe`@W)nsGGNmG%y{h1+sm{lzTf}r5VqF>n%c3ovmbZj}2j*DGz3p{*nKf6o2T`hhs^r_FSTr>}3Fz2WR2@0NrtiRSFwb}e7kXk@3'
        'tc*#^I1DSUo4qKD``a<-OCI6j(?t4d&3*G1>ozcCs<F5i$nXU|cX1E~ow+#p)ZQ_8Hp~|Cs@Fros|)$%?=0o?G2geFQ)S2NkL`;eHfRU5Aru2_0~o6bCy}@f'
        'g)bdQjpGbIxcgJg-@GYhlk1OomS}g!%y}WkZ@`|(Z0Xd@)G?tO7rmOmK?*J1V42mWPc3lR`Wm~j`MYB^j;rLt-DmvM#&)m1GG;Gxun=y*_~c%II>yUxM-lV*'
        'C0%7hd#`lrreM{uJS9OT$?U}Qf>#XH<@G_TSJlpBXaROvj)`utIoqzSN70kG<y38!G+X4?IGO2!NLRS|9Q>7h+TNI-Dc4nXAah=lWVWM+Epk%Z1#b=8I_ww!'
        'mLyTPk>lqe;0E$rOM(FvQKMB2P>x1<_aABc(&zqHzp9;nz3jr<q*RMp=m8HHao8d^cBz(vFK&(akxo7IzO1HmEP)FTihCx*-tl{S?8y){@X28SGUV5%3;6ae'
        'LC=7~2^H|fj@G`Z)x2fU?>;p?m6LHp+RAm8Q0^1XSZEJ&?cN-A1!J-?id_Sjm!X4c+UA5iQd>W3{(|ULAl1J0ZdVtBQSaeLbDjS8u6PmySyPvW9GrL1>P*c+'
        'PJ*j=`&dK$#!s3LGoC$ZZ$)x}yyY+DOn2+mqF$YYZ1c;bP8Qp~vw*!>3-z8{XFG~hj2s#H?GbyxVw4|W(`EWUKQxI^eiWFqf0Bl`N=1fr4KY9Ai1I(T?dn^('
        'kXC8ulLZ9@urjZV&43^QtTZcQ{*7gd@ybsFE3drQeOTYGylxVWm|Zp&I<cGfl>VYsGileqtRr93DDr|LYNzPNTh}8!EO#ef&*L`$0h*U>XVU+g^n8Es#_4(g'
        '-ig!mY(LnF_rPG|p59|MC`rdzH7`j=uK=*JVprl?nig$1t)pu6y)rwl%+yZ#p?OU&m-_9bW$@b1kWslWYKrOc2)$^w$~BJ|;?9ra)YBv|P~=VhYQ>`H2Ck29'
        'l+{IAIH-SlQ(oG`dO*4DdI!6ixcnx$dGpP<4_abrjNt)W!-hx1%`snXy;c)7auJ#Gjj-JWYb@bHqK}AmDi&9S?>hTwhqz+_A*KAdAf@0Dy!mBJiOVO3Pl-^C'
        'lI#hf?kF}>5Xo@{-lQnp6@6S1apU_2O~Gyi?W$KpJE7qvr{&S|W;G%6*vMv;GCZL7^#hCQW)sD^>gJl3)|XeW`3RHtJ$R1ZqHZN|DV=hejFKEfUSlJS+9+Vx'
        '-^0ula&BIe12wBXHrGtEH6nQ`seb~OdoihB5~mXn^s#>Dcmo?*zDNR#X7@<*8(D3{YkwJk#w=a8eeAxrRM{0kDsOh;cNiK~ohCb(uyqW^<^KNR;O@nL!sGw@'
        '5HNuG0jEklr4Y?Y!=#K5K*rOH<#eg@skwqXiC}31UCDqI16^;?oHK!?&^jkf1umhK8<<q4&J|;VOKIc=7CwSYj<0>DaRUb^=8;RN1C`M`{Ew2z|5aQnY1+Wr'
        'G&9?PnzR6N#*q#8c9`TDJ(ZN(!IQUdQ5)dyHq>pKLrcLkUrJc?O_b=0Xxg0b(sFT+5wU#Uesx`zN`fdU>{@v8uI{P}R!J!TU(E${mr|eD%+(tz!gwv^tW**X'
        'm0}#x=C~{QJwNd&%2ETR&~H&|_jf7oAnq40-$&oV`L0uF-E`0%oiu>1B77$+=QLE?ETb>TVSgWNN0zAne%e$G)Qvz*^s_F(wZvjzH*ZX9dPS>u?~Cw3UPp1#'
        'Us<OLOj$=p-ZTX0ezpJG`5oV~&nJ3c8uv|uXt|y`z3RG2YAOcd18)L~y-w_;vH69zU6Q-}kvoFNVXf}a@U#FQA1Et&DjPhw*RC@j+;G<)4=#HL>?I2vdwE@#'
        '>qMN82@iFwo|<4O9F5=J5&)e1qE>uWRzf{&syG(|odDv%ll4x<JPrzEjuB55WQmInJGSJ--pd&ZST(ahG3>FxsP_e3euQyEy7uPKE#vMD*Dp}W{WY}U%gFFS'
        'ilsAh&*0Z59fM#VlO#(&0oMNRr%j`SFzKt=XItb8p|W@HdF#*f+LUsCt;z#9xupG6chXnIH-1HVcE&LKOJ4~GF?K~oij3lOJWW|163CRBQ4gRDY$-S$R-Ora'
        '6VWfTh%Sf<#6vxZV?0~t!i`P``>nl+1ZNp<v@H^@%FwCnyPa!YU1ReiAN<uV4;&v>Hx<caF8`IH#EfoWd6>svBGn-Ku=fSUz0Y4J*X6k)A?9(kH0hJ;kGW1D'
        '^AxnNa@XaoGupSjWuDJ*6K>x>rspyWZ?DfEXFaCoGJ4bQu(opYaOG*NIR&*PBD#cWMeaSqkl1N-=cY<4^>5ScbA(dkq0g&4BM%uRjUNk1JQ06)g8*{yj;!7f'
        'l2g*yU3eb>A8!;@?-oIXdqwOqa~bj2dPWveSH6xgi-phgFqFr`*~X{ViKapC-$^Lds*8*Ya1p03=D+BUgHJ|vbCaiAmJ71#`@F64HO+%#W_=^W>1DbN{Sh|o'
        'zhkA?c%uJemiB*Nu$tU2+?_lTp&1WnIL%M6O{DWL+%7nP*QY!vA&BJt&{Hg7>z?0JOn>PINiSu-^M^@I6nG~wp88UwFA|w!SWaMZJ?GV!#(zEaAO4SK^u9yZ'
        '8vmb1D}+Vsvylu6a^{D%deI!2WxiKM9hBOWeW5m>zi^6s7<fH1KmB+LGk>k}hI3Xm&81&ZR&`c`JK^)H;VzV-lki`}SDEcIv_V(&y@259cVJ45ADc-Wq=bVM'
        'WdtNWXV>p-m#x$(MiY5uESp6j6<HohxRED8zgYQ&j%L><iqD4I1}2K*hgF-Fo~9H*MxWT0Z9KEgj-T9oM)_&iCo_iTvM!Y`_XBuT)xoW~2=Zq%_*WWV>E6#@'
        'kUx(??#SaiGOXGE3}X}2+ynXZIrvvPpU~FNKFFW<cjTB7r4+`tc38Dx3B+IZD+9%v9p&X9;m~ciUuv&o{u9@(?9P%Dxxa`q+3hQ|-FWohpkOv{z>>wyNj*}+'
        'ST-~Ad!v^ZC#XNIFxEA}CrrAyk>fW@u@e{4obMF;+G>t|0LKm2E)lRr(L}-vA#zUAyXT%&O7E{h*t^5!DWPMiWA5xyW8ZD&_Wf%V*kaK%d;FhCW?_ZS&cEwF'
        '2xijtn<3Hkq6(d*e?pWfWB#p>4Lu2PUeub<_?ZHxg1PZBIAG#nP1f@~(_H$E!`@gMOunTea>&)R-0jlco5DpQu<!>C2yGL>*j4=P^j*VSpOKD+a-z_v!BNk!'
        'i3J4dueTL1bnMQL%=}k|MI_KV9`eR(TxkKn@E%Bs@9kCRn)|P1FZeMc2;~#1_K!~=C2fANIxnM*_DIS)N2`bW9utMWQyTunNlQhSESvXcl7@?6)pn8@0$;T?'
        'dUN2MzBj{7nFRE(L+Y9Meo@@1A0oOV{nu8U)5kkR4mzLBBcjsY**rkQ<7i2rAGoI{tFpUyeyr(k+n27$I&YV*pyskkpNioW*NP$0WV@_zQ`Knlo~h;GUzFW9'
        'WNcvJ_^!t8-lbmE-G@4Nj5UWHkN5)zE?$zG!Du!2rO!JlaH=}6qWWt@lviMN*1|!jx+tLXc*JFG*(dNXpyGT>SP6h9VF2h`?Z_kM9U_2b{^O&$Dhzhyl-z5d'
        '=c=&(HFVP7XooTaw+F6Gb$15}%9vq3M-CI`rj)|9>F-vS<y6zr^~JR*?QR=@GRmRf%5mE3yt7g4XXdg|)Qsj7=i~((_0e{S9pL+^p90VWXQUeAS+iH{r-KaR'
        '+PH5VNGe-!Q~pfjDn}%h48U1_)v+)w019~80@k?LnApds=DUxWAazVk2Z*Ry#PU<}Pl#nXrS@*)2VnpJ2ACx@3f=L-cYFqy_@fCJJPlD{zxFgfX1#wtmdtRX'
        'OF`_Bu`9<<p73wJ-V;3w5=v#Y>a&2$W^>u}r{{;Ko}k}?9-qSG=O|*?^s^b6XL(e}VjH<N$jB$=QO_RM{1`49dJcIdk)x^G`K9RGwB3v>t{|Gd9-gpDOhHht'
        ')-~1<V`erOSHKcKH%As<5Z?iAFuh?Dms(wA()buSl@Xt{P$v08n}NQ*&`88|?awG(>C@wS;}cnKUL>Qov)Y%3p9K2W`>iDAEt8o_v#v-%;Rc>bpm00S<_xCN'
        'v?~`-`1<=hGVw~`5y)8KY&WI#eM4W0HM_VksLgO~)!p7$$0G@pn+U|I-%;W{Vkn0G-Xh9pdpk!}WG4~WYu%jKlldbzR&TF9+ElKHcwsva3`F*LxW`0wS2vD1'
        '%*P&;G4%EV-pstUZ5ySvlSun@W!*$XyO03xhu(i?qPdLwa#}7n)53Iboi)ckL!nvS_M3rrrfGmIQ$>RRx^1Ucd$D?CRDAPC!jVi1!@X}C$i_FlW#9mn4qo=~'
        'fL9Xv?(7i({uNWvWogugbMs>@+M-WRUmgCAnR;O%Q@UKf>(rKW+rTa<v@0s(V%%-%KmNnL`GAjH@M5>-X`AzHLncV*pnO-n&H3M`-UrmJw}R~kS;iX3-k)eb'
        'Hks*5a=Msj)bKp?m_~MFeML88K91q%aL>HgF}-XLDIhN_Wg~QUxEsVsdVA%=()sD%L{%jIZIHriWAtMA0R7jSvlG|lUszZEwMTBD-yKL7>8H-B>`sQCfnQG$'
        'W&fJ44EvN&Wd|XeANX3M#3%aYg}%ejD!U{=h3mA0*JlQ@#rtr=Kl0i1O1@)}hh#?;V$Q#h8nMAlY6mIj6Ie)!+zh`h6`@;_tXY#bDax|=k41@xyj$TmnfkGX'
        'eed+5J1m@Ur-k$P4ytmw^=S*fQtKJ<6nte0K!6Iq7EZZGX$cG7`D^daU#)sKJLAcG`pR3*d*e$*xBfCd&PQe;jcjrfex=O|aT(0=Q{{08h!O}oURFw=jhWna'
        'Ga+Z+Di_`Fb3Wn>Y2=VJv=P1dQNgU|+t!&gn$Xs1syR>2vRlE>ctD>xb@HQvDWIN3a-$;Y_rgVfguLzs@jg`pi)0{2*ifQw+XoMoqmf7NwT?1~!4_(APT2{8'
        '#~1DqVB3vnvB`i~>pW3_+Z5hU&OILo!`V+6X8Zj!aT#kR3%P$1a`Ptv5s7&lQGZl`zSU%I{@GODeBn0FDfdK%U|EkY?VOL}WG-*r?y$T1%eRy{=JBaZ^eVsD'
        'C0f}&@&Y}$Iop6tpyL@Jb1`heBGF17<@3b3GbY0<Hg&mzwqi$j+5E7tGp=#%s?x+}$K6sg*X9?y+?b81?;D5OsTY~JO_W^mc@QO@h=Wdw#i*rlr}3%fS(-q}'
        '*mTCg*I`2iBU(ON_bmgPgtN7afRmqpC-#MCu$Z`uV(}x<V4*H;Tfp9$^WHfu17;9Ua_GNT*JXjOSQP{$<J3EN&m2qI$LHDIP<QE$sl`JYU|M00D(S5h+_Ka@'
        'VAZG=td?;BEgXGKtq7PCHdLDyt?tT=mX-HlIeG}XHwKA@4t=>8hKX^vEA6XA5Rp`oQ(lRS5f#da5kn0h;8Z;^(2T~a(Mp4Pt(dgB%2CL13s7$>nTX>E5f0jp'
        'If=wVwV*^!RGdnwSdYcC_P&f=#C(0$!mZd|jZHPQGE)?f84>(TTp&3}_+88jOL5X0hZ$R4Lram5^H8=VdAG<W6%S_j9tWLYlI-j#E0Etn+?~`zf(_Zw5>Jhn'
        'U-o_y=>R^C2vvi^if|R<2WiD&-DwB<@Cz#1xE|~+XR351aisAdjtb)LH?sKF;MfQy=S1l5^i*ojhBE8Qf=@-Xa8W%LyfyPlvB{Mrsfl!~3cw&lJqYFXiiqy~'
        'VJpFAgqZF}V0NM*m@~qE>z;A=>Qm|bJ9l9Xcf>7y(G1s9l;-7AYOltEmgVkjr9o3`+xhWeWh}{i4{ey$pvDCwu<luRtIF(s0_<?C3atdFymtX_&!)!_pAZgu'
        '*-Ick5KVwxu+?4QuEVYsgczDz(iX!}(IAKB*Wwk}bUQc=Z%Lz+z>?t#);MA+;xG9)k;|UcoT=_MWd*PvQf$c1ZyNYn`kONI{uds2Ykg}OP<hV+&MrdZqt5Mn'
        't6>;HKkE#lzJGi8P`KaTm&vd<g8cb<rmJrRfQKsSV8K$n8277>U5fI#xqQ<36wuFpuH@X~N-w!pbdue;3Z_i)3X>(NzgqB1+Q067_=^TX8SaL+wu?72J)S|h'
        'GW{h<j%sM@obWb+80suPJedD`F4RXYO8%_|3l_?kyt=AL#Fsn|BwN!;B!;EGSThRKm@G=vg2ISBg}<N-d9k-^zR~e<HqO<A)f<{m_VRMa7t!OO?Qr%rGjoR('
        '<vbzvE}WV5Gq#d|nmxQ*9s+EE{AUrc9&E?r_NPxgz3W}FfMGjHouRESxMh4LDzL~$JW6<x)9e?SWhQ)_9Qcw%V#f||Y70K~5bNw#!@8qFvkgt7dMyNF#$8Dl'
        'P3``SMmzJ6$FAg{xT#-up;C0-El=(XthG(>(n1I&9h4$fE$gEgv)n+4azjx~*biCvN&e^zsyBHX_|q&r5R~ss<#rtbk4+;lt&NhGtKX;SBtP+-2^SDI4e<&y'
        'hw>j4yOo$|$w1EX<BvSoT;#-o_D<BJOra+^@3CWFa<Gpo+LCHfWS2tw>DgHR2-f0sqLm0Lgk{+yl1*@UIc%y3G=c{*zl8WF!+2b<dAN76KTl5Q;pk8j*T~?i'
        '(9QhCqRD<o?1jShB-Ctjw7|I^Pv#{Jj?I0A52fjf@)(BWKa7i;S#ra1d>1%Opsk>@8umu=Tr?#nJ#-|AcX%~y^)aJK%o@W3_}Y0X+3oJr1X8WutU5!x`|&PJ'
        'v@16CVkZW{Or{ysx>hb?IXJm<z9tuaDb#|s$vUAKJq0{Mk~o~hBNuelEm=b&)^zu1wmbtL<CBY0ZJnEuP!xl#Arnt?R#*AXm3e6;EX^Fa7Y(4#yEdP{)ld8Q'
        'xY&Y()`=vbHT?~TEOn;}SUbQe2KIx0_j%Hmofx;F%OkEoVK08m?_{s$x(5#8hIHGvS2~RzJ4u1tLVX0;IQ#_B@8^#ZQnFdu)Fbe$zLop=gqj2YZmBuH&g&hV'
        'uf2YIfTO+vc<nVd_vdHZ<vYav?hmX~B)=1AvZv}|zkU5G+k`YL5LHSDBO-qe)l#;yd89j*p-cEIo)WyI5X@E4@%?LD4m*dlA`3jOm_5U~<w1BQJJL$=32vo@'
        'S0J`9)0Tg$HU6AK)?Q@SJt`268rh5_F7J>-E=kKq9@CT|v^(Met5<nfA9p-m-=&ct#<<2En@1^}TWmT#>lk01Q0H4{Cj;xfmXKZ*6(2rWVCzGybWNR$bM=3J'
        '%?rYN8Lrom4YUT}fNVM4P0-EDpSi;f*JVgUt7<5<x1@gyEL*aWz&0R`iBllA4OipdY?i?Ajf_tV%sUM*)V1(z#N!}EjCWM@JzGap{uONp_*VSM{<iMkDsm80'
        'psA)3kTYHo!n>%u<AN^nQ2$omIGn+Mg0B!+Ab?>OyD;MWiA6oIt&inpvN;TB8wT!MB~JnDotL+)l#J9fBvf?F_nsOxXcP8`p6kjQkZT0DY7ajY8NLp)Ob3lJ'
        '>L$>uDBQ}(Nb$jfTjP5exIl{IsgM@f0p7Ied582r2|2}fm04h?zU~6p-?UHMuyd4vEPw8%N3MZzj>poisdd0An$ozWQ>fVv5J!MtOrF_u&%dRdz~(CM)v(JW'
        'X=i+PC=mO{6uQY0tLqQV+m+}gqUxi*71+A)2vs}ADuS3ALXB@XF%&xZhA*INp(tif$VY<(Y#7ofZU#qX+;|_zkJW`Fl%+!pOag;NjbOX@7fBgnWdlM)c|Q+r'
        'K3b;K)W6?O+q*iB9kRU2VanG2*nY`6s(~OxU!AOZSi+tFWHZ7`n-A_lY&%cW)2f?g7`cILWJU|Imc;X(h1T?H(80t%Cz<5pv{>#PBS)EvaF}9Xb^K>5B;Zug'
        'JNIiQlbCdTdNKHwz*Qv!ufFAJZ$D|!G`aYEQlognncbmgVbdNi6Dld_5!Yp<98Zqum6FP--C_)^i8T`O`<9Rny4PoY$Hh`pGpt*jtTSo?Oae733HQARS^!K>'
        'yP1T@67RAnT4-bZyDp@$-ISil#I*4E!_wc9hVxwJSH&_84mg85?>`VI*ZHLV%lr6cZ+JUK(JNfRLHw_heG$7Y(%%{{Cl|N(gV6^sFRk^g1{4de9}&wx)eJ7k'
        '#>`uOLfOC-<zYH7Q*XK9foAe`awNQwYSv!Ee9Oq1K;*A(SJ@}y$z$O+8fLmiZ}9Gybm*wV*y}f!e-J3I6gTklJgSQB#a^^y?*CB3NRu>C!-QycD<+t9nos0<'
        '7dqbwTaRwcrfK-ybTEjQzW=nOmJpPm{4r(*;o-0%zZ|~nDQfSiK4?_lNS$DGYeE9DS++0gPcL4y>4fVVO_(tA6d1Mxo)<rv)L|+t*%3-Wc%Gv<R%5!m3(4B)'
        'yuS{pfV~}rW74k{p`kcS7-8u&RC3WLr~W)kCi{Jj<TzI`PoJ$Ny5#<?!~QB+o8fGEGT!GOyjE2I^10c!|J?Xk$%PDPMZQU7s_RmE;n1mh+W}!lVP^)nYB;En'
        'QL@CWq3reX%aZz2sH@uOc~%5>RHosSf0imfG;py+Qi~_11dixP<*kb4Xgl?%3(s75%7R3z`Fo?h9;=Cw>nP^6iRUQvr05ENV&>*RPzMg$6Ew|?ZT|fe<2a(_'
        't*D^l(3z||mMdkC_TSYf6k+&IY2W^L3rK;yLats<5btwX;9Iq$hiOdbJ}p$murf*DR#A~v2ygD!{zCoaT#dO}^7+TxKWYpeDzeXbjAg#iZi~fQHRWb*Jzq?1'
        'OVN3KRFNE-PC!K$HWxnh2bRiS^@wNJ?bU;B^K;jj!eenckgVjZMAR{v=O9**%nJ7Bc*(ES-d1voU&iH3)JjE(zK%T;UV5Wg7d(d}U@7N;ZG#Rseyr2C$)l)W'
        'bxFo~vOeU5)NtwA-w}k4C*dz*e_>cy$yk9ipbT&|+!DUx!-?WH!Zdexuye{NT=3wmy!`jkCaf`jQ0PwQFiDo4uV+C2nN<271%;#xbW<)|TU8e^v<b^%R)oaq'
        '>XT`0S>>z7kd>+53q~+v_Jx%dDR@gPTA6e&&S%-hZSd>CNAHIC8`yN6yeyu#8xOvHR>&jw+qfMzW!nDMXSPii{?y!yZW+c%y&S_>;jcsa!nZ7UN+ZfwtRe+E'
        '|4!DL^;_42fGJ(bT9rIw1=fh=Bi4?t6QwiRo%q1Kt|%BYw)f933G&Gl6Sx|Lzi@U$j0ISyXAN;wJ~&Hc@t?TKPvF2^)J|$^utum)p$(>*`oi1#aLSSx^_vZH'
        'KRQ-TpSKqGuHH0;++qU2M}yZL;5Oa)HINFpbb~U_M=|5<EfVSfsL<npp?ocln-9tNYBRU|Y!btCM1SPqR*GU@y%9#xlF;Dm1kJ#5Z+p68g+k<6cF!sc&yC_+'
        'uvN_Wt#30;2`NEGoH_Z<IaQQ~uPMzk>2wTU$z@s8pZbd2m#ywQUiLkd$STeg%0f%z6$q_!J<y6b8GZO5CI$<ky(0a@*~DTheYowb>Vejl^$XdO`v>0sE0w?B'
        '&lg0A^u1sR_D4UG{&_#<b7r$px!I9=G(VeN{12m?H5!D`r8tjT*A_JaU(5KJlS7sJQ42ng=;a&r7&4!)L;==Mbxqfmwf@9cL1`8P*iZ)G9Tl@lUFY=#?Q@Vi'
        'v|G^uYaRD<o+0@1zF8NY^`j;>-Evns9dGiur`g&VX7P(cuju4J;*7p<k?~d=zj!g~1z56C+1TK>*5)0Gu)jpKPs?D`F0e%Faxai`dElexcqpufZToTSi@bZc'
        '{q&rVhS?P_9_3K5uqM)!t;UEkA=SqP=QYEGIMV(gYk7Ff+s(OoE&mLxA3vA!h!&%^h)y<YfOtCn9vui!NhW%)7Gtbj8pG>5pVumRdoVCe!8zv}GV*v~5fb8O'
        'e7{?=5#KVed$e94U?K|J7F*?t_4x_6i6KXMr3QQ*W8iZs5rmMR&B4@Fy<Fq2sck&kx2B6P#AF{{v`Cmz|Lt9QkG*|JQSucgo8&9sD`nH-zLc%To&#MJRbC41'
        'd*(J`<VNk;-l)T5T%$fr>Jt52gku6Ngj6rNiWjLSO*8}le(*ewaJXYVD7&yPs^0bW-y%7veqrGn8X^*-ue2qfbi%lrrW*M%%HRF%?-%!+qYD|zPDt(Mmy(mr'
        '$0DX+^5cOS_U*8m_1;!%9c1{y$ko+&cvCH1JyrGrtVh|+Os4MHvX;9<7<wsHwV(9$7t}c~)Xz4ghMn{IQ)4&0@qwUlI>)MWGh2_{ist%vI>V8KB0Cw;bahmA'
        'RE{Ffh=7lb^}UU1$rDb7luf$7=8DS}xP?R~7I*-!v%7w@B=%5CCK}>Vi(uGuwf*4Rp57efv_8^2jU>~U;YUO>h+Og{i&J@6p6E6=?t~LY%dZK_nYOP92JqJ_'
        '1na-vQEm<bF;Kr0V`x3MwlEMQ?N=3J>Bm@6JUdlC`GJv*nBq_<?wikUxjol4-=^3<>56}eKh|o72Wm0H^RzeE|5*@TPh=ljPqfir>{sRi!N$llmRn^Kt~wYN'
        'kmLjX`QiVKr6z%aS*uneVKP+>`v2)L1Z0!F?Y%b(_{;6AEIcs;8{EmDl2<5W-2ILj&1#0@7AiwMKVg7ytsYvPc5p}C#MKDSY#zHR2T%{CSa@H(-;X<mT<nFO'
        'a<g}PFra?3?RQ)X0rHB$9V!dovVsQo1!rEnQ(j~UWPUj1&WyX0D=+cmor(5i-B*=g+&CMvRQNQ>e4s3JZG&tw^yPT8%n;DGzw2bFDj$V+-eJ)`HVicF0KH=}'
        'VBNb-ojWb+%aa1LS@to0WawE{dBYKKd>0we17FNu*>)6NVFFs{wH94`ZX?VgyAei+7NnS+|DF}Zu3h4Y>>A^2e$g>D3`RzM&;4)E-T6>*#G-xmziGv1g9o+5'
        '-8?)0{l$^TbdTCs3J1--6N^PnV_RP=K2M0vo%ak%L`-9j$~%aL>cQ8%=T+9k$u(=v(M{?PI4$$7@nCQ<l(SX*|NR#6N53THNjetwD7RunM2g{?0N`U2ZvTLj'
        'avS~w+!M6QWgYZ+wp01f<$d4SsECti?#z_Ly9sk3cA5#kdOP|1rP}Yi{4|V_Yafp9Cfuz2H$hbj$ePDMOE)nHP~`wZoAO_Hi#Os#fnHa!p>PuiLsYv79T4oV'
        '|4WfniITf~f&RzLaEK6kQupHkEd`a)T;+a<vmqgMmpxTOrM(%;?vBXvfrC4zaFymCWdg)I!2jv>i2;8aN5IjW`$eMFKj&^W%crQo`{esoXvmDzf58th9niiC'
        'J+%qC3p8i5^7kPnAYs(5<TFVwGPpBMfp`@#|2I_jfAP{jzMftDcY(a+z{2|X4;QOI;;i^j9yZqh1IA&`od'
    ),
    'solutions/I003/03_large_03.json': (
        'c-rk<%Z@C^aoroxKM=E`0NznW<g3yP0RrwufDIFdccRefnXb9FrMc6k?w-qsz=iFN1wUXwTS2g`g*S!`uLavbBZ>M9SJ%5TPE;q!D_IK@g2*|Q85x=9L}XTF'
        'R@aZe@kj5ycXK*#&(EiuKYs7#&p!N%@BZm`{^aI^7C+qmpt?Wr-&UKq+sEgsDd5@OM$=tA9Uhx2=lz?@1#|0q_;`3eR~KX7yZrgydq3{})m(X7z24tHUP>1q'
        'jNtjWuc?8?Vh#3m*v&2U=&q^{=S}15@%;XQzIpS(;_8Ps1zZB`pU&0s{`L0hRkhhay?@|u-b~lOKP!84>62)`xGfg;tV@8hyk%M-WSU{&StG-Le!lEKXZ3&X'
        'e>2AKA51z1FVivThOBzpy??M@uD9fD<NC5UKHhS<fVe5e7Im=ukD;GP1N1x4fJp)V-D<$t+rlpqN@Zaj-~K)|!0${0CYal$1We@H(k;WFq}w8XH3{(VKms8J'
        'd<xLJ)kK+!BBlU0NLU7rDTI_vBNO*~)JYmEFVlf~nGV#;bZlR`cc-=J60O-LlF9^f=GG^WFK?+#6zS7MY-MgPgTrCj%l7iG&h2K{w@;^s>If&bWA&rw>U6$L'
        'fit2$tuOk%*&Pq{W_#Yu=$J+f=fcm%8TAr<S`4kWTJP_FxOq4p-dt^W7Jwgr$#&gW?`;8k+s!v$so8he-5KZg_H?QmJIBW8!(pBH8GFb5Zd?-4Qkt!w&-K{u'
        'A_Fv$^VqDjj-L*fJ6&HN55{eWFwfIz(~CJuG~FfnFQvSB)25jaf>+yK%$Ty<ZO~tD+bToeEKgY-a=Y5?Zh7;i6gY3%F8N%xyi7l`*X{M|O?ypf4PjPmJDGiC'
        '<84yC-gr>xj*D!YG#=MQ-ezhUeB17(V|%<mO|xA(@xS=?hvvQa-!?0NDFQ(m+mtD;lnG54UX=OJG%ySEAKC_X!s3U%fk_$(4eTXMFTO3;9I_ZI#S)jCQf%oW'
        'SP;DU_Dk7AT+RsZa5*{HFPqN3l;iud8Q+(3XkIo0`BDz#%Vr>7Ite!;v{-S7-n_K3MB<;5CAwBF1-f{+xoaX|b9Z=t+9kKZZ}#=()waIOX}!)Hb=~hz`@_>*'
        'xu0x`4Q+}Bc`?O9j}k-~pbRZAw7}4UX)OrwVt`VRWl7ssrxYYq5>$7nbqC#d(0vaFz(WfjS_sI6fO-(x`is62WPl(81R0>70f`bskp&AaSZKjQ3l3Uv(1L>&'
        'Jhb4U1rIF*Xdyrg0a#!dPYmOUVLUO428L8Hq=F$845?s91w$$rQo)c4hEy=5f*}<QsbEM2Ln;iU!aynvq{8%pB|wpwOdnQBNedmY&;bh_aL|H-796zTp#={u'
        'cxWL&3jta{L|90Kg+y3LgoPQ-!VG6&hO;okSr}FphL!EPpcE8I+CnBQWWquwEM&q$CM;yaLM9w!!a*h+WWqrv9Av^lCLCnKK_(nz!oj$5Fs>YoD+jr7kP8R7'
        'aF7cJxp0sR-*X{ALZF!RJtV?IB0MC*Ln1sR!b2iFB*H@?JS4)y1m|Ib^DwMDB*H@?JR~B(pa?K10t|`(xd@Pp0J#W|i_mi+KxDu|0~Weqp#=vmIB3B^3tlQZ'
        '^g$&+u#6?V0wj=QTU3}}Y=Q?9vM^jW;7OP8tlJw&XEBGTJcs8zhm$p!aU2{D2i@@44UgUM&_=*E0=5xwSIBQlMC}D83_~MP>Z?Tsw=K$`EEUj10~3ZBm?o0E'
        'bTI4;5q5>~kPs_o7!L{=#g4&!GKv|in6ZjGD2bFkMG_^5A`3l5045AWBZQ3*HbU44SpJs-KN5u|3^ZY&3Gi^E#JrRPEfN)ijWG5i47~^=FJew2<|JZHBIYDw'
        'P9o+c;;4x@Xd-4M;*g00EdYi_EH+}X5%|obz<II2d9lEGv4BC>!h~UH1k%&tq~O>ND|T4118$u!uu;qy#f$;Dx=_+up`^7!;fXL$gn1&&6JeeR^F){@!m-%l'
        'q~O>ND|T41!-^fF*fEM7qu8;E9jn-ZOfhDPF;k40V$2j{rWiBD3RA2w#R^lbL?$bd$x39h!W1h^vBDG&OaYiMEaThsG)a^oDnr{~jtu6=V2+H!kx@7@14jZT'
        '#SAHCNO6Z1JFM7Y#g2u;3n?;6C|Ssn#gSxjBw5Uo#VlFOl2ur;3QJarB&*P56`HI<lZ7k84ko3z6tGp|(JJw1wFP3p3&enzx&bd{zz$R#Y>+_l#2=KY7Hnj7'
        'FrEhjxVs{3g$64k=>#R!1trx5m}1bdbTE#_pvWaCL<favX{S1G!E>q(O~$1IkpYGVq-Z;orC9?Fh@ILFL>^dZz(Nl!v>={|bRfZ^$bg3~cr=P08VJxpKn5g_'
        '=hu~d@Y{g|i?S@rsJ^%>?LgGNLG=x6Uo5IGphfj9YTqLF<@2NtB~%nN?@{v}y6;i@0o4z%egHvm1_C^T2sneb&!Fiu==eG9_wz<PxVk_jp-aVbfpv15pX+Nu'
        'LLf`9Q`_ulUW-w3UatjNf~IeLiBWRmt_9oL%aWbatXpDT?F3{Ac0#+HVJqVJ56!Q)mVB|S#1iZzXM$UTm+C3T!_l@dHd&5`;F=Ph`r^WTCq9#cEDDx=<pdNm'
        '=+<K0S<Pbn$4mvHR8#Don4P3=QI;+C%Q1-(M0q$sNfQlWR-%8LdO7DfAGAdYWSO9E41Hs0p_8oDB_f~SJrB#X)K(|p?$qKq<UCV&za~%XS!m7no_W=?ej>cQ'
        '$}^3t4`ETHrS$Tm#{%sl?Q*Vv2KzqFt!}SV{QUKc4sGqt4$5E9PUr25IA&r!nne+6``F~Ua%#~nO0?-L%uLrZ6V@^l)*utsa^kJ!>ZwLqu$FUfjgny9Cqc^;'
        '7qF4lK^Cm#`L-J5z`D<Ymbpw|QF}cH)_o4NoOIVoOI~)t%fY*r0Bbq@)_wkq3C02|Wz|x;a3%TGGWpdo`PFg{sUA{aGxRpa36xz;ef8DUR}ZOAwnxA>AX2$o'
        'QD04aHAs6k*tDpxCcPRwh^WC+i27>6tFI@#8Ya9NC%pQ4!mDAzt6{>cuP40vYQn2w!g~U1zbCNxdm2`MON>C>PE$U?+D<Jn26a0<ae~Qq4X7(_6rYB5-_jRx'
        'p!aE5_NC=yyPZln!3dO-bvs4)1S5d4Xd{5S0kkU~G(0`ay!HfEbx*^xZrN@Gbt9-7!8j8VR-eg4$u>NfAk-Ft#`|oQ*kmwdeZCSP5Vk?p4Qky0ZTE@ErywCv'
        'QbtH;ef|+3Xx#&e_vuD}m+Ec_1~l?WZu0rqdHZ}N@m)%YymtX*8vXc+sgI?hk2^DS=(E)E&$`LqFCZhU*|eHl_2#pUPb-8aaO@aJ)(+Ezc5EG+zs1%-W_-JB'
        'tYOJc*X{5I*nEno>AFi^(`q0;zCJZAV8YCcFudUeZw}7j=Kc)s&d;6eiyQHC>#kiEb8Gj}=hoYmd){;FZd`g(uHK-YH&Nb<Hr*;#ZzY=ow0bAm6j;CEYYLdv'
        'ySS!+U0tVuv9H0{*I?{xIrjDX*w@#_zLsNOUm5!vjeUJ>?CWb|Utb&h`r6pn*T(*|e>J|)H0$sH6NVYV{gd(qjl&hf6`-B|f%%2yV)hTGr3hE<?xoyqw96|N'
        '_t8r24Hp<+aM(~kkA)_u#mVcK7UJuLx_Pc_lHWurkxvV?4_~<v7nbo*432TYeF)lM1Z0L($_Z0Wm~zUZoG|62Qcjq1(kLg5a>A5T4&{_XIpt7Jd6W~ToG|62'
        'QBIh0#;JmFs$iTdIE!z_e6z|oW4>AAn>D@}^UXPYa}M8}!#C&g&6sb-e6z+kW4;aM+hD#8=G&-w!r(k%aGo%jV51RiG=dE#*yIpwatJm#1e-j94JO!Nf{jM7'
        '!30}Ou*C#hOt4i6wwPdx3AR~@!Q#YV)x=;i-8P4An?twFq1)!sZ86;z(`_}nEvDOHx*ew5VY;14x5IQhOt;IT+hMw$O1Hyl!f9#3X=%dc(CYGNb(mI%X>}T{'
        '4%6x}tsc|rF|A&u)ni&crqyTB>M^ZerPX6vy+*6oX!ST9_?&d$bJBswq<W21k4X)f)PPA1nAD(>8ZfB=lNz!}4VcuRk{U3nK_fM2qy|iC$RRc4kQ#E5LC8x6'
        'L0O{@uY6fU_=&+-s%=Dl95EKdjr7M$mrpCkYoyd^pQsk$meMN2_FgkGYu@zF$TNyzuL(xO^bT1t#ch}|!?GCX6zk%}(%Svn_{LdAF{L*{IB8FArgCjN*58^*'
        'Pr=G!N;~~lIGJ@n``z*D#XvKquBZ|Vs#Nt<X343{Qd6mjsZ_L7W=W~cQc{^Eq%uoKr6Qv;Peo;xh)P96WtN1>ECrQ{fMQPGi&<$e;;a|5WEHby6%|=UMOHCO'
        'RxwLfF-ul4OIA^lRm_uB%#u}9WEHby6|-a&6<Lk13a-zmMc#Z`DD!EtGM^U8d|K%9X`xMYMczbL<V|!%-b7dAO>~7e(G{5!U6D7@71~5s<V|!%-b7buf}$)z'
        'QJ$bk5frTmiWEVSE-1=dpi$lejkE<C<q3-N1Vx&lC{s|BCn(YcMR|gvJVB8rD9#cT=Lw1xLGg;9SP>NKg5o?uah{-96BKKSkn<8D=OseU6cpzPiZwxTo}f5S'
        'P^<~cWC_aT3CbvfGAn{IilB@xD3d2BlP4&n3Cd`KGI@eBd4e)|iO}RFLZc-@lcy(>rzfN7$!6)v=IO~Qda^5evWlLpt|yzPC!41ytLe#Vda`+XvUz&4d3v&W'
        'da|0HY-S#`d3n&{JXlY^o|`_xtEZpP#h0+P;qm7DpwM`Ulq%g3^RkrJ`Y~9XF&ZynbNySJX8vT9taCOghn{rS;|Y}HwEB3BJ4(bAr&t?aPT*Ds;$mw~J5JP>'
        '>fiR%Pe_gBD6<@<u74>sqAR4-K$b`s0VyJ&6%mjw0#ZaknIa%X1hgUoQbj<D2xv_NlqCYn6ai(5fD{psDgshOK#B-h&nv9w6;|>J>l$E11DvS=Ry4pX8emle'
        'tZ0DOG{9LJ;7kp0rUqEi0IM2cMFXs8z~~w<x(1A*0i&lCqoftHl2(kuyIJAgsJt76ceBR3$>QB)@@_JDHwy1Y<=rT}8-;hP^KNzCt-`z2dAADhc7=DVrxL5A'
        '5}TPytRe!tCIXu!0-GrUn<)aTh`_2Mu!;z*A_Aw2!094ziU^!80;h<;t%$(sB5;ZbT&4(|l2_bHUU6z(ahbfkOx~TsyHk003hz$g-Rr!2op-PB?seY1!n<GL'
        '-Rr!2g?FFHyH|MkE4+J^cdw)pzm`gTRx0r-)n1|6D^v%a>Y!5{6sm(xbx^1dD^v%a>Yz{^GN}#<)nSF|pi&(as>2%9A&csenLR>g_6XW-!}#OKYY&|2%(F7J'
        'c37rfJ1tXd$7Sm2yo^$7csxZV+v&4%^UIyj?FZDR=R&BU;xv3RRnJb#ST4flsS~)|I<CHxG#2cG$FAQ;PQT5ZQ&8(o#*?Xfc3LK@pw^Zh`sJ^<YlnVaFNoSI'
        'SCmyM!YWsERj$ga%v4pWiK^5zRjx{^%v4mFDX212Po*ZOGE+@urkF}iOJ$~%%1kAdnvh~%E{u7pFe;fauF5NB$}4K}ikiIQs=Q*Ryke%jVy3*JCa;(&ub3&X'
        'sL3m4$}48dD{AtZesKHB99m?~wS_j<7He~Dq0P0$+FV<xGhwkl6BfBMVUar%7P&KFq0WRw?o3$Z&V+?J6BfBMVUar%7OKK1Q(=^;Fwzu8YYHPxVYH?&T3^jk'
        '?rM(I)g0w2jB*u5s=_E&VU(*dQWZwI3Zq<wk*YAxR2XL}j5USvn!;F97_TXe*A>RO3S(7atY%4G&yt**B{^4DoU1EVb;Y^5;#^&^sw<PJE0d`!qv^`5>B?xj'
        'GHbdr>$)<zx-zP+jH)ZMt}BzPE0dcWO>S;9YHl>Sx-z-CGODg@rmk$JuB@gjyQV9v>B_F@%C76m=IY9-y0WUS?7FUOuC8pZu57NZtg0)Un;UIzZiI(##*;Uc'
        'f~`rHqU|v85@lqd@4rA<7B#58d^S2As!6<(k3q-tGqNaXzyBF+ff6bT>i17KU5XM!8MGCkg@8Pe&%no%E|h|_{JFE!biic^8dTk+Kj3zn4z%zR1q2LdS11KR'
        '^Jx5s(<&haL47p-!x0op!Q^-UPSar%m!hEkkp2SQX*^;=DcEg1q^KM}M&m!6ClMuO0HC8I(^slZin4495ilGTF)0Y@BLc?rA0|Z^v=yL*fII*JU=Ri4*$$hc'
        'LP7=w5IW5<9_0v25D+kao!X`-sE-I3e|IDWL48EPco4&;D5q(`!0{i>TW|_;niqzX7My}20xgVy;cSHfMFO*E1{uy$a0-%i6a^4EFfpE%2q_4f_v1_OOO#Mi'
        'DgW`bgH2K30FeK1#=)eZoPZo0|KV7JNkKV<J4C>6j=`iLNmmg8!(jzZL4rj=`#l3DMUeqS!Fce%q$tV800qNwgOGxvIyz!7o-YU~C<0(OR$!K(LDfM3Oveb8'
        'sQ3xj(|BTlQV=xX#g9utl0G?9J;?0qk@|-d01KT2H1q+gfBfh)Em1}Wkot$6{=@-;>I3zUJNtHtg3%99{loTs(mojefYz_$Pg*QNFNZ(C*g+fbv#(9FfJrXa'
        '<foBOv#(9FfC(0s8aCL*^tEXcuu$UkwP_Nt=!(UDj31jW1WF+BLL1}frma8;qDa)pM8IxLADdoM=;iNepQh6j5|wLf@TKV!J|QtX9+8@mKdyb6ABgZ0XH=Z9'
        '6@so1DZca%0KCLW!Q~yxbauf@9C~Bqq&GX2;3ZB9E;K(LIG_|Ih|1Y}`p`59xU~@kEG0jEXqp5}7>1to^aKGDhQ+W>Cjo+hp(E&)c-rL;0wxR#$&MTNl%fPt'
        '!ED65M9fPB-)KM0zBMgj!Z0Hk(GoE&<0iUGP=jq4?1+)sC}LJ3W@X&^UdC<#X&JY<oj_&a7BJ+-y=*5?87{N0Oq0Zsm4O*y22nHHmL`b{rOmdWgT$dX;7R0c'
        'b2&&HI|G(O)4nkYm@q6mM3^FiX>r;LPGJ~;v)$hyaVZy4I3gTB(>|_CVWXHaxKk*GX8W^2;-ug*jE1dOCs2YY(C)CQ>I6y<W$E0wiRvT_hGhD%v?x#53_)Lp'
        'SQO3}Bp1d(G<{V%9oc~(k~k?iSnC+bkik)eb||OqNheTfBBJgXOp#GyXxw%by@3=NJdw?|8ihBE2G=ODIPMz?Z>(a*DrUfAk8wZH36vlT#>GO4EDWM?f6pf{'
        'WXLK(G<{RrrZ{0U1brC@63#$^tTLg&4Y>L48%Z2`WALI@{^sZOMQMqmB@3_+p@s2#(mtIffr;sB(x9|V*MyA_bY%LNv`;flkWV_MZ%G3f<rHYdU{A&`Nt=`}'
        'WW-`mEcmGP={)Y7F5fLVkDI3mPy2J8wojda2^Q``CwbN6JZ_^J2_rk;Be5+mcQVe?W~!xV<t6dG*cNxtkkbu;&&9Sl_+o62ryq^&VKm0_Td_Tii3-5T_<I72'
        'Pet|@z)MEwakmw)HU63a2YEp;hAA6%UqOX|wd6gZ^Yl#%oA$(Mww!JY6E|$j1}EU|0Tjy%XwduT@=Wpq!Q#@$utS>?$4a0M+q9ClajVt|m_W1rHyt^3e%P^n'
        'A?&DuHtgIs#yG9y6k|>|<_2TpN*``s;vn3H?OZfc0nyJ&$PL@N($KKCn+A$e$Qw3zU!;LDzPO)^lYyDmjIk@&GgHI~Tp93T+gCL06iZIG)Q4LN_q<sraKPKJ'
        '3k(LSpBE*J2RmRpR+$@zO<}3Lac4N~g2fZ$ustk?$j+$av=W>ohrMECt6$fN*3tZC<@Ygrlu-xp%r<NsTP{EiWr*PXHtZmy!4BAxQ+RVKZ{v<~nlc>b&8fV('
        '8E@he<jtwPO|QwPI9lKgTg?(h+&hIhrxG{rIm<DE#5t8XHxidv8sB$MoEr9^(@5}eF*?2H?&Sr7=G7(6>?L<6E?`@Dh2zJ3D=LgDoOHy!vcmCW#trg<Y74J$'
        '#y8m0b;YoEEyo<KPKN#Kbech5bU4G;*3Z*R>q)PIwloboZ{r*5UgC-^%-gW9{US<SSxg3nwqc7~nsT}+%-XQsost%`g=tV0rlhWwhdow!1ujpu6&yLZuI$ag'
        '#gew7fTql}|12kPJi`rp&|s<@ZOKW+!K|y=n(d3rJf}wRFz)CAj5|$K8i4^@8u!U#0WJ_O56wg{OmMgSJZ+bQMu%+&OU9y$q*jAoft~a7Z0lTUhE(rZ8?62j'
        '9lnBHGm2|QwPX}aR`trNwk)tUZm6dfO2}iW&^Ya?%iLCKB$k-NX>%P^P)RH`4##bF0Fzc8dSz6vjAqGTOBOq1H8Y60sDyEZQ9SIqzmUcC_=_5I<Mul;hvF};'
        'FgNbQ3z(G-D$I?0@yIKKy)v35qgt|>S5~uSv90Ob4)QtG_#!&21aiW#O%KxBuvL$2DOq{ku!rVGE|K3_DxJR80BfPg8u&Hx^K1tnyJr+zMzLjA{IZHI6q4g+'
        'zUch0oe%saEi%V#eE_SrB6e$Kj-5W5Ap1{hoKO4w_=;|jb%O?XclfbpXwK;7tm>a#F{lMAgX4wg+1u8z0;3Abj5{6%z*k^U@yfhA9SlG?^h}$0r^5kCJEXd2'
        'bc;rD&M3}VJpMRDSqV|2g{V=9G?++(!_%lN8jVG>7N168(I_k$Wd&^3C^RaCMvZf$ByFQ4ZKFn{Q8+XThZcvTRT;FHL92$MRY|lOiFPd%twN$zNVIw=+BF`n'
        '%A>{0;OVFV!m(#Y_sl4!lyz`WSJVOCd{Dp(#ef%g0WO4lBWN|$8^WuKpe~}ITlf^hd3Fo|PsTx=f3)G6&Lk+8a4-fXO9VB2VN+Ij%<9%Gu=Z*r&dy&Tl8~rK'
        'vLeZfBrCG4$g(2Kibhs6vZ9d{t*mHeMJp>hS<%UgPFD1?qL&rDtQcg)AS(hMOIfj$6-!w$%8F4|j6eWDIs~*sNIXbANIpP61O!AtK?Ed3KtlvXL_kFZWJEwm'
        '1cXFDNd%-sKuZL~L_kdh<U~ME1Oz2B!|t(94U}L6Fcuhrx&-PHsLP-(gSrgr8c^4Ox(3v>psodVEvV~2T?gtqP}hUH9@O=qZUA)ys2f1t64Wh0-4fJ|pl$?p'
        'Bhm&E79nL3lor$$6c<t#A$bwf7a@TWQWznL5z-hTkr7fEA(;`<86lw&QW_zt5z-nVu@O=mA-Tx|kvou1KsEu%1mqHsN<bz7i3H>kkVZfj0Z9bp5RgJZ1_22K'
        '<PVTOK=uI11LO{nIzZ+Ci38*fkTyWp07(Pn43IKF#y|-J<qMQ9P_{tH0_6&nDp00Ci2~&blqOJ?KuH4S2$UjFhCm4d<p-1=P<BAc0p$ji8fKZ{0)5_IxOuyM'
        '-0!yM{o$#(^y9v4y*-_(T?3qt&(&by{_v)Ltj^Wu;c(pCA9mGl^QQU#$E4V~`eal6=y~55uAc6zO?^DPZEZblA5UYc>XW*<Keu?_XzR;yzrA~`PM1Rf1r0xv'
        ')m(YpKULe~<u=lDnBX5hZ+FMW`TNTPYJy)?Pt|ezxCBp!i`k<4`}46=udDkX{@=T?JG|NMpEj*GZL?+MY22Sq=VNpEyg7ebSIy8rKb=pR9(RV97SoO-zMKz_'
        'joS@%7p+t;it*Rt8V{;h)p4U1c(eUv^LBrD9OOi|);Wsgm`me*>9~49<Ik);Z1<0ihT1-NotlkQd-eI)_UL=xAHe6Q({o)Pj-7BO{7rR!eYik3$Lb=}=kvwz'
        'IBuuS_G!22hT?QH6aTR~H&9dd?)lXG`_vSC-tEuVBH_}{87n<``8_|}{h$&5{%y6Xj>p5XEl<XmzBC~)dGdv6%8x$@IC=*M<#=ei+d>1qqcASgs9x{yAFG83'
        'Fa6rz|M0oqJXWukeQPg1HDSFlc==~u{k`|>;xD)Oi`?|r_lN)d{DZIR-8^sT?#)Es{z=O}!&h*L-sOOq#b5mO2aMkBfW@yrUi>b{D=hv>$o=}G$M0BfOXq3H'
        'cDcN`j2+^Pk?;Ov4Eg%?r>Fh>_HlFGzp0i}fxRU4>6BH2xCT*v>aw{??J`06an0tsY0vykAINE-_Us-l+K3lu{?noj7M7=H8^m7*Ui*N|#h2uG^9AZ2Q9Jl8'
        '<I8o^_80%UW^=u4=Q#XRtC#BSa4A3fdb!>n=1WH}nK0|>cwaTyeE0u!{2|cMFX=YN!^fxD3a6j)XY+QyplxRC&GC7@{M|n_D~QeM^_JabjBf6mX?%MZttlQ{'
        'N&eoN=yz-*adh@>%i+OQOb;fwonaS^qq5pYUy|AJ*2Q=;UmH(mn?Z1fc}H#=i-!=Lxxb@8#Y08AdwQV4xytWsNn{L%ZCO1ObpPOewY}T!d~~DP)8X-Lvo4z~'
        'M-v0z#ZXk13$u&&J9-G)rXI!OZd+Jx7AKa%Zuh|Pf#R+(bXVRzSbM*{EAGN%`B=T(S0B$Tvol3$cjdO^7z<YgOZVFc4rN7mes}-i?rhwK?Zw+&bI}B5zuWFY'
        '6^QSeIycj*c2`Yyr-1p*fBw~P|MeHY`sFXa_@}@8=%e5M&p-b5pa1TQfB27I|I1&0^wF>X>!-i|$=`qRlfU`R&;ISBk3K948yfK6fBvig{@bqFM;{e#(~rin'
        's<-=NwY#l9eV0S>^<A7PaJu>Gy}Y*%Rd5eQRo*u;xbw{BA>LIxVjI}|Z4u0_vPBv0njtQ#Vr%bRRW-{-Y8H->!%Y$k+ugQ4FQida+am5B$UfYMyBMvnVk4$T'
        'iVyb>)Qr)C<A-uv?d}U#Msx9JTUxhsao6OA;AYZj7VJ&B>(=j!Ccbtj#&EgVf84*>H^JDf>z{U~?$r2rlW=~0thOyW-Yq>fay`^d&HZQXz;2qG)$P;v@zdt^'
        'Y*T$w-9PtB^!bAR;rX$dORLMOzLC!MRki7af9cJf?QbozM_2Ur2dBm!xLNCNY~T$<^|-AYbl$7mve70N<s}JIn0_Go)${Rix9{$>r~5;=)F1A~Z(e@q&p+JX'
        '%-1ld^Y;9FYVX?9#ZMD1?U0POVDr@qd^|9$nn2I`OL>n9`odWc4EnO@vB9-_;MIHg)jRl=`*?IWpRPQ$2MmAM4zE0l7}>q{Kq9k;_~C^9hywbnJ&ouuUwddV'
        '#Lky_bkWyYeSk45lisoSmz0MYgF|2Tk%k<c={dvYwNbXW(JTW0sYybw59cY#eeuhm{^sXD`_^}xHQBd@RaAZ4ziDnXih|licl+wI8||*7OQ54R-fZi7|MY6p'
        'q{;ome#{i@TI?Ht)co&%0UV7@lm'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-lpJby$>N&^91QNjE6ny&x&wNJ%cWbi*PI!qT;L3DPJ?NF&{_bc=K<-LaH3-|~Ck>;3+id(S*GbI+Wav(I(@cxYlUFzA1-IiNhbxY>ivolJRo0o)GmADxjt'
        '=d4t|9!Ls1A)EK+^#BuGK5YOEI5D_b?Qnd;Uu68mp$ho-Cb@br8pGBD{vQ9VEJ`~y1N3G}`yt`v@vMg@@O~}u@nR#d^R6fGVWU;@@qTTf)Bj)OpTa*+$E|sR'
        '*PS$`Pd6)nR*V1L_}?C1b|QlE0v;}&Iy6pxO9nm(h-v%8!?44@u(rwgMD@MJ!t3)u$SaJhVsdCMvA^Ar?M41BVQf2HOU`?<!)#VD^w1sEwWPFImBk+Wp;TCp'
        'z;N7pkNj{`NzdlV*K7TW@7MZxm4~s#w%R^*dQ6%=n0()|RkA?hsWNa^Phd12OYvK1m4Zew!u8ob?AqpnGdkhYDLP@vG~}B4;77)~ta$wgNICl495E0~Omnb@'
        'knYPIg=gxCe1tT2^nt{T@~=N=j1bf8+oP>-sOXguQ;*ma(~Rule;h8uK@h4UgcB;XH6z$Ja2F#7|CSp+;y7GJhIp)lkiWN?XZtzpmg1oZ*}2sNn)qu%%5AkF'
        'ZFH*mrm!>03|Ilz8Y?mNQIA5ni?(rrCPY}IKpP?^@?u@hHBK2`lPeFep*A+wHs;ral-Sxt<6Wv6n`j%?YC+125mY<If3~9?asPiMelyK%64SMWeUZL;5k9p*'
        'P&guUDnfA9{d|a;M8g$@NF6`;l)nVd>C71t(@cyPU4NM9pAnd;=SReNeS6+{%Zl!t^Z)jQ0{>&FqsBA&bN`@1GpXA2v>hKcGJ>xA#YvDdQ*<zSlPQrE2rGZ`'
        '3;m|;Qp!XnS8n<>rM!sRo9sqUn}+&ww#%^KS_WPtsmCV42jbJ$@0l@tiRaj4F=A$c0|ZkTmz$5^I6Xt`Gn6Bs!V1Mgxe(usaZSdX<p+ToqbEu%qp>~E*_zOd'
        'kqagEyL(~rLqC#n#a<<t!l`19+nEAVVb6gZ`wZF7Q2q>U6;ULL@Raqqe6%2rrWQ=zS${-D(=OjY-Ssj-NzbLbd{cw~>~q$8tQ|wwdt#JjvH6!o3{`uR1z&t)'
        'K5H&#c5C@S<S%F51;GpZH)5h=Nk3k+nt{>Dao{oKB(KICThbSn!M>clb#20z&?}X$#lVlRKK)fZBdbI+1Ips?mf1p6f5~Lp3<k|q?JYxB(5F86qFtZCYwF9)'
        'Y@urw*$#apq<-2X@xojMN%oK*pPNS5f`^u+;0HFns)tKo2fq0^s_7w7(#C$43ck%lgA{DYux@<;oUcc!RPIO;oPIK8zfimMzJfW?g#t(xHrdB<BB<kt)vG#B'
        '2qo~Ue1OR?BDK|qhYw0IBc^e@kS}AE&u1<tz#Ll|AJ&?JOa{J@L8Sp}zTvA$WZlM09+SF%rEEbPph~|MvU44?m5lYGrf66S6WP%D-=V_3YH#Mt7i&|3W<_9c'
        'bM9vZ{f7q6X!Hqfxem-x6_nQi-Xd|CZm4KO$z5zn1$OByHJo8JIV_nVtK_PZ>&9RfV0~EzJ-$~~?Ja$8L$9Z6HwL;%9S+l+N#`y7%a`kfwoYU@ltwGTpXP+K'
        'u5CF4O2U>9N?T@X{+ohOQm`f7r9lYRH!O#MbQ02O5Q=qKtD!mbBNPBELJG#AUKrk(s{chQwvsFHv~<dD56soTnWzusKmp+S!4_?e;><eynPbbx!!!jFU1p%9'
        '#tr`q)W%n24lZjQv^Ct-&&bQWE<smG=|=)3m_@Y+n;c$pJCvnWm?wr3D8zg`sQDP2&XSWNWnpeM+-@^J!_efGhsjXJXRaf_Xe=JW^)G|B^d*tPj2vv1;nuBh'
        'j)Br00iy1GrVX~FN}Nul!Q|$3XARW0L<oK~1V7@xN(ewBSY;n)g1QI=<AVAuzUNUhzLZh3o6zNyUsn1m0t7SV3q6Ct|A7Dh!4JYHeYqwXV<XyabVg-bco^8w'
        '+plj`o>oC0QNM!Y36`t3beM8yByB9G{_Qq9!RwZZpp5ddup7D$GO%e2w1i`Rf~R>j)s~4cP2D7ydj0O=yAW~^2(e*W#&_o0h+o91QsDS_xSW|nYXK6$W^}j|'
        'nEKrs<2j~Fs{kZY!hG^Mvs>Y5J2QioAWnSDVA0B3$0iDB$5Oe|f{0r9$F&umRQkk{tXVBIa}RjV@~h6(@<MF-GyznCZQZpuIXM+f_~!@1T#41V9Hy&k4l|rk'
        'eLXG|K<C}2h4;B`mQ-vtH$KDRQsEPP1MhgP$G6GLG>EqmcjQ>5O|uS}^;qa<RFF?5ZsRdFKJ%UVjDNIu#RKnt2a<WCs8b6M9RB(Z_X^8b5&2Lge#I0d2Fy8;'
        '0Myb3HTZV%SX7X{=76=AWW#ZI5O2L-p-%zE+`?thDkhW!Ct4`F1GJs+bXV|cx|7;u`HN4jLsn4rEH2ftcH6?r8|vjR*Devb=!i0I!Xap1DW&7qHz-7x8+oLB'
        'qTaPNYQV=ZG7)dwU-{QQeJ<fE6xjR(_*j`4>phs6O}%iU0Z+Z?1fY{33XCGN31*|hhu%jeof4#vf3ct7T9!-I(^Izao}4<`pt_A_W5@ulr)SfEq^D<D<gm{4'
        '4@*IztOuvH)WtU|&1*5(H^7`69DBVs>JPr@`gM=U9m$>BF?lZC{pTJy+Imb>l_I2Xulw}nT5<LjcN~9*>^)oLfFv22uN%W95lkAlj|a-b{Ag@!H{{sPVgGc+'
        'lc!k9D5YT^8gDj)Z>oCV{Oeb?=@{V#M=y=9aGUfsUGd?C^Z1{~v-(BMyfR#W->E!4+WTzw_&h}ZwF!CCl8AMoUd5x5E!4@#bivuyw%;G0_J?vEsU<U3-Gc4X'
        'i_V-ciAs<@U*k>eWEMoS2gOSXc1iust^oQO-Z;vS5k;uSCln_<R6?>+SlaNtw1iM>u7)!(c8jrS8O#_{L%Kx#%q7`v`O;aejqJ&fdp%LrUE4dTwi-oQH^S(6'
        'GILs^f>IjsgPN%(m!-M?ihrs&xt*(fb3VG1nJ9tX_{Dn*l@G;b27+u`2po(JZjC0zDp$%wv6T<T3D*95j3MRLMe?ofBK5ZZ@ZSRSfs|;T<G;m#%BsLOs$+83'
        '%RK78Z^1=v8SRemoEn5`y}^+KSKC*WM=tZLu|Iy{1|E%(M<4OdtsZvNzu8{Qf)g#SmA5Z|9pA;)3oSQv7;Z6JP>0#uf~7s$K7zrr5Ra3Y+vakcxkcZIQ~n$k'
        '136+^3z41QtA~buFNnXpnq1(@aUL1(%xl^C%Xp+u`b%GorPb$QQyXD}8KL8AxE@v*2}0!?#z)q5I#65|`?t`J`O0|rA7fsgub^H_GXP`^e*5gQxU3l<iGYkC'
        '{hH2L*cw^Z3}(fhL#-$_Y~cZ1OHVkyDmK*xx%p!=aO$)DGQ!kJXD8#ObAc#X#K3PsgsM$uCFexZm<ka4+<=A9HOb1KR!BVszK@Z5dZI3qdP=J=gEi;m7M(Qb'
        'WV#S$#(spE<vUM9$vXz8hLXskf3@epr8W4&;j39MABbd1&-=B9S3<4RJ!^LvuV#bSh<YYGdrv(hvO2u3{UlS`4NqUMgsn}EUiAFFy8+fJ9{n)$xp<J$An8%z'
        'O%m@e?YF)BHw_SrEWmq}VEa;!q=jVc4tDxFz5^geoMNu~jejjKlRqMoKLtDD%dW;)b?Fq;o}7AI^_ZO6KW>V@+@X!==#zyHr;WLf7=Lvs{Hpd#*xI-BWPn(C'
        '5lWeZ`sr?=79?GuQ1iZ-qRYn#wy;Y<OrwFgH2MUXfn7tD;aTfFH$S4*dnl`_+nUP0!?F7!&$T)F6z6`JxcX;JPO(Yk=1IfN3xUR_Q%MK;*Qdh<LI{^B7k@=a'
        'vjgH~5M#?h9Jsqjo^U`#h1xC<jdxz`iGZ8a5sAmsgE5;Hn%M;w;Z>D?Jz{snAFpm7TqYiU3y-RQKkk2iqrPY=O{N&wx*M24wt4#N5jSG&>#mm^u%Liul4}|e'
        'KOexKdM>4S4LE@2m>)Kl-C<8tkSp!rct}EOO~(y#h+cgQn78TdD(^Th*}gt<H*{t(#JxygH(uOp-z2I)_Z{_7x!8w#$tAe+4Y$s8WZDxk7trjAooIw+Jp|}G'
        'b_TpnD7om-zq>5>#Q2?Ne37FqLhqBLaXru{rtKsk-JxptaXRxjvfzq-z}>r%CSoxrC+TSskLQS_o!aR8!|9C4ZoK$J0J&qH9-nvv`CTvPV8WYz2|A`T_s~j>'
        '!31NPcZd`JbMtC`eZTn5ruNa}kJD`4an{)F)JJ!Nz*|QlgFs5eWhBthnfpK^=7{}3qjt>pVXuD0`k|k*Y48?@%{Aqc>THAgK!|ZfZI;G)Iq&J3s1qw?m3kVD'
        'z}X8|<JeTL=}F9~nFsZ;BaGvWcjpnU57s~nYs7m)x<ZB$Xmj=>ZA$2ASVW5S#pWqP4DH|6fk)>?qEghpKg_Yys09DIl3L87&4npiGzHOIS8>PZoWX%PXZ~j@'
        'r&}RAoWV<dmy2-!it+4$8;Nqp>vK)`*}n2q$5ecFABK6Zje4g2>Y^^1`K+W+cW(=?<xif&q{tvx=8!giO|^V4$b5(EC5C(&BL;AuiO348l~_7GoJ*Its9J@g'
        'pV(_Jq>1&A4>eG8KD>6bw0eZ_Uf28!mjcu@a6s7-tJOw2{jy4)w}yK(-QtR%Ku|giO}mxWLN^rJT3V_73O~j;#6=e*BwbW$L>Oi;lZIwl+CpNXs@up8jVX0j'
        'J0;Uy5mu=zZNcd_)%DD>2;<eDVu|~)-+(B$lchVXMbt*sQ+FkX78bIni(gZ!5cWszg8QrfJiZ*K6QTKV6OVM0^>PTnT8t1-6st(uD^HO?e;va|olOd~7R&rw'
        'HSFU7kZF1h<?sItPY>ZekW4eP0Hp)QQsJs07-iNr(qW}Gbg(b*a+K(B0qI_tD1motgh($^%^({_qhoput@gA#_IiE^knmn!lSe(dEZ;=_6e!<bN=`Q#(RX7R'
        '?dvI>o^K+H=zwa*akMX&beMf}1FekiJA$<sUt8pGm=}Q@XE~uOaC-Bz*E3w9%d6Sgd;3Af(ae8?dAifZd$+Bc*j6)=|9*`2F5*;x>iIK|r!@K4mWDuW-HVvh'
        '^~s7N{QM6X|4g@cc_x1pRfVg&y^rKsRleHg?Rz(b|E9=?h2rZ*r4P%^w;tjXMoEwB^&BfGu67&0w{*J4h%9d(Z}zJdR-+J~4q*Bx?8h4ubJB4_?G`3%*r+vI'
        '2&Q{d+vMK+FWLVGZNF~5dJG}uRC)}ZWg}oc`%9rpe6gS6A>)9%1S{yLSTV<nA)@{Y!S3|m71^(fJPz=C<@aXUu451?6YyPl3tC{kww-b;{x(}i!F|M#-g#%B'
        'n_03pyNNJ`#18L}$QId$<o$jO>WonhCDk*f8}ZK<%CdAj+7<R4Bd5|SY`0un926nS25w;x04$9m?EJmn4<B<TfC1l*w6H*X)*r^lg?-;7hR-nsa#(9Ua4yCA'
        'rL5O<rm?@aFyN4w!~EKeo?<hbJU6Je57o*3TqR(lX!6TzI?~Ey?7(k%j=Ug-A%e3$41;+5eP%x|@jWW5VeUD>!3Ypu%S(}}gP-<^1g+eDFK>R1G`#w0{pE;!'
        'bEI-4LR#>s<&bQ1v2w%<5JUMl-)OY-C5El9n>y$!dSM2Gtil3UK&ssE`?PLBx(bfVB+Itmi?IBm(-rS5dOpa%tz78qKSvF6o2SPk+tLvy9ZuAnPtHqXgO4i>'
        'pAw&1d9u(Ky6=8|N_^MGlQp335EQdrQ%gyky*GyGxgh4H%V7LAVPzVr#vw@yIA)0_&?SF9uZ@ErQ}m$IazMQ)97C2Gab%gaGs?q_HWQ<21K-wKrQ~wUytypA'
        'P}ZfhajzS6B0b?P)Ywn{w8}}kFtMIfWD~}w&}2`>!6hQoL2f=m0D}zDhaZdf4;$dZ+pNotH!*5ll1zYVmRrn<gJcXIA~NM!T3n{}aeW$3+anF#8ZT_;1g~%Y'
        '+<yn3%62W(;{>1zOWIN0le=^*k#PmE3jYDel1kENuZ-KlWnniz!Jp|Ao9w8phY2iJ=)<{}6c*f|F%6n2ujz<Q<b7A_;|w=3$iM}9&v}x|mg{lO7W!gLHyWfn'
        '-gRQ6>1ZfW*WtL$-*{GEC>zmLf)kUtS23x`#HkLpeuArOO`Mj@c-rSdT8_!h^Gx;JicRxO0!cDozy)d|z4A+TD)IOlO-fa*4U;La*Yd#^oQfEpwL2y!i!Y6i'
        'FA)S=CZHv=gmwvgDyLfDoZ!4(6&}L0_iU;$;aPe~b#Qgr5L0pCu+-0*+-yfxFigO`*pJWV(WpWRig&3|p_GlspJ*JcY^?;OAu>3|av?ILz{gJ};#yx)oUHq|'
        'xX#h;<ou~pDdk{5oVA;y`!vw)_e%UZfk9oes>L|RTvadlHi#dV%+Pz@f@ay$|30~Smy%<IfV-uikj-OGKrfZS*duOc6Jrg+lLY#b^<7{SpA3Oph)F3`3Q0Hz'
        '(@Yue)^@^^utQ|rAI7L#tAD8nYVUCWon*#-b1CF^3X{Qph|@5!`@{vKv}`)`NE?<pxgX1IuKvXpxFJi{0r~YYe8yLD>czvEkRNK#q6*!y({X(x42!r2^N8^$'
        'LqMrhaXJ3yf6en6m8{3pWI1s^QwB*PDs~XPF?BVZq^gKr2Polqx)K8<W0%>Eoi#GAmY7hb;QLU=w6}URR{d5vK5+jXS-;bd6JrvR14pc8w#%G%cm!W=$7Sg%'
        'r@eEr_zQE%WQ(TH^`JbL$;958`|?&J)<3@FM>MftYR%xAi<2ZNG)$`iKcrV$vofYBC~MyrS$-)jIV`Ct`Cy_Jd;Px3Kyz(+CO@(4eN}2CZ>mX_j8oxUC9n3L'
        'C$ANIyLvdnL&cRW)kMC?SkG6*0b2I{qX7=Vwj+_f6-T=+TKL{#ri_LC=eL*Ag^k}>fqP(f_OwQFxL<q&35hyL1FOa_K9_=jW+g_($@5<+ul7niz^b&>JN$b8'
        'Sk{$nW<}o1SkK!O!MlHKgy7x9|6y6?XN4BdCK~-8?~$};LJ=!)rGSGyO^6&mBVLrh{=*2XW=34lG9V9-k}u=W&#~!{2f)TNfA6mseyx?K=1Nv5Azx~ocKaH^'
        'tCgpXL%@7U{K-ni-x)3ZraD<h#y&=?M3VJVmw4;Fzpi}W86`u<G!UpG<|#|pFg<5A`b9LW_BbqZY}~1n%d^3LB^b}oHhf-ffE$ZHE1v7;#?KaSZCPX8f5#3`'
        'Ud2YGH%2Rd?5wK6?a$LIr|4*Lw;1udJ_|56Fi+|t(@w8JdxVw3-0n5i0F}L_#<t_L*Vt58{Dj38&ZYMP{p)~rzCeHxpmN-OSlQL}TPJH0%L?nLJiu!Tj#7q_'
        'cOq)S0Bv)<e8_LfU*DRL1-K&DXuiw)ENoPNt{hbhdIyfG)qU2f>Za0!-~Bw-jH<=?&tCJa*POTXE@b93^p5Dn^1y!*@4Rn=in%hGq*zdY_8G%!V}rAwZ9AX9'
        'DGN#gXDj4taRgt;?iwMva`!<Kj<IwDgFs7FkqClL)J+;<-(aH<*Q1)a5k-|j4a;-A9PT9G%|#pDSNQ_o#yk^}v#}|DVWpYS-jtD!N=c)2c~3QIx}uxCPc%}I'
        '3KN*Prr<M5xh(<-jtl=7>=rI@r4CA~1L<{x6ZWCwTnb;D<V)Hchs1nzz^!$qK;{#H8t9{MB1AxGE|mP?bJ&5VqB+B-g$UR<+;>`Ip4$X(3A45Tpe3t1stv+#'
        'PW9==1g3E2JO6%O)nqOwtYXV^MX5j0()cn7utjduA@8u_l~l7u4pg&Z7E#~~D1FuHL{~cqs1zM6cYDQ<tM&2Eaq;|*)y5?@uhPa9wHkqTng$ZDl7F5?<~_c5'
        '4Y0J!D{#2l!9#ULwQGCT64uiET}wqd^FWgWN7)Eq6cSU{0_JcW22?H%8zKlztmmzb7L?;%XY{<%EPK}%h<9Y!jkV1Z?ys_==g8IK&3nC(#TRsIM4UCse5AEy'
        '0!;fzn<am)%Y)T!0+JWl$clB-Ba#<{$k6rDofEYuLpRH$OQ{)E<Fj=XK!T~+E!2#rID8kh3Z3s8M>>+Hem^@jP&3Z*<fe{)$zh6#Eapl0>4T%WNv;4P`4u{z'
        '+_y1(EEPjG&7^Z*jDsw(Xk-m%_3T(Nwual)i%%jF%Y(eqk}qh1IfYi@O68p;u`NfOh5OQ#qAK>j_ywkgOJG|zSv<EHgW+k!NU}Y*8fs60$c@FIHeb19#2#-P'
        'gB4j!+Pdhwn`)~cCW=jVH5^eOvj$<8rj_qvP9I}VIAKSP114=Hg+I{WRkR5B)=xRGCph0JkN75*1^kYtX3V`TN<M7Jt1Cip-e;*ekd6%)ulHTj=>7NNvLO#z'
        'g<g8ZvVIVBTapL;i2A&ydR}A9bxItvz;3JN9^~|&X8sYaT>}4T-2R#l4ftKGP<5*e{N&Nvxo?E$R^Lgfj7K<e`$5@jNkd^W)c7(*^O9CUa>uash~=KE`v{q$'
        '3J~$S2bzcC`&;9>4B1b$AA6DT>>;cZ>4UBHU;xbY1yq*LSaR(I`Cf#Ar<8s8GG*cI<=4E?%E__-K3(dSs}zw-THu2fw>UJzGu5i`t}GSNQUqSo);yjcAWQHu'
        '5PiTDw)Uc@B(RMprWeKUi=sr$&QDL5`+UtniZo-th}!$Gf3es1gZyo6F~>)|ZXe`uq*|X=LV}5@{+Wo#zdmeUEc63301Vztmm0XT&|@tbfpfkf0n>e}3hXjh'
        'L035g>QeNc9X0IeYqpngo>6z+FAQNu_@7^x!g+d3W=J1$zAJap+2dDZK&f;@K#qQl^4!JdW9VAHXk1&SAjD{DQ}*)b0OIVxW<uB8M0qKOE<0GgmnZOy7B)J?'
        '_!p8viQF{buz$u(pIe-aA#5tE*wsAW2MQb6BP^R@fR@Omzm|M3l@Jb*_e61PA}$`|P>=muC@c>0lj_CRM{SB)lnW#K;wD-TVMir18I#-Om2{v(<d|s)2T~E('
        '<U6pyj8EAs8@bv=qj>r2F`zs?#Y4lkqKNt^OV@?b_d|;Ph80D4KOnh~txYl3+X}Y@DM(=&E!qbx)>4^t(RQg#F~aN&k>+8JS<oigOF60X9~*{Cu!C?6e$945'
        'O&Aw&V5Y%y?j0i8OJt^H_Z%C>yoRnkL`S?|77q>Da-Nc$co5$}(O&W)!?*vv#l3MtyJb*MNz~9aQ;rMrIrqy9UKd7tWO#|cZL4mrin5L~t&f^+538rXr`$|Q'
        'kAe#4*f4h)A2V}b)#bAjz~#miq#(`j#NSEW1aX%XOS0gKf4vYM6P7p)Iym-Ny>5F!T8{}m%5@WUg8W8)K@sHeHaKZJUdRVI6-nF2?E9p_%eOUUL}sKPap*_I'
        ')*LLi;Bs8_*(GXWZ0&I);yI-`QP8_?Zq(jFbal!%DpGwo>WkGtG2Y*Yny6^8Z$%@6nAA|#v8k`^JnoUIdR~6*PiAkj>j9mzr`xSJA=6{wfAGF1NDXq?a&SNm'
        'o6;fT7BCKdha4L8dg6ewO9@t(3kRvFWd-SLsiTIOXrK{+TawGn^40w65jeSkG@XT@n<4?Bk%1S>5E!S9`Zp>Qsj2h@*%&p-hi<tIA|w}noo@N8hW+=<U7RLt'
        'a=qs|F7=>=R0XMJ%=ava9QD*ihr^7B+0oOtRZfS*+xHu}-|{<HFe-8@S7b!#lP=idS?MaQ%ds%vSi>(1*H^AyfI<nTi1)1+k9Sj@n{#@!4r~}r`qR>R&u3h!'
        '(#GD{fy1L-Pq>uD3WMs*Ux4lhyqQNmaF|EYip{(I3}P^aKv_xG4OJn{{kA^8_(EFyS-f~P)1h~4O^y&@^gsnmSjoO>(-0-}?+fL7Hf`D+zTX1G#trDU&N`<H'
        ')UTT~6$zEZtQoL-M;E^K6{E-4p(v2VX4Flh5*glmet7wdU-lj#%WE@RBn6|o6%~GwsoQ{N$qZ)h?ww<({(GH>eQVhjQn0~=su=|ZWnfXirg5Z`_|EUPpN}JS'
        '?E-<InZ|cPH+ne2s{5c>)nm{M0PjXG0m;Qq)hINhMwdKFJ8*4LTkS0Jt-@$n#W>X7Du%Svz&wRO$UG*g=`s{B5UKEs2Cx5h9znMpGyO54+2|4aCC2P>z=s60'
        'ad<P{J>45jqxioQN9bD^xH+N+!HMBeu7P%nD3<cVUZv}LYn7(6hSx^yvAsmITGouqbPaMUf66Pzp;=YkN=?Of*ULsfx8_fWghUO4$*lPaw*7k)|0K6N2|=#o'
        '#x-aSt}n8L#ex%~p<IIz8eQ;jnC0czy~<R*P03E5u=+OxOhPbQ9Y^XOJJ?kSRmB{cuo>IP>t)#f9{kklPFLno<8>WC($>h<?aJdLcZD%Cz%4>*SmNpa;w{9I'
        'gY1sr@E5UGa)<J5!L7yWufJZR`)R!9?V_2&sHrz-HOsD}OTP{=U_*w0XPL+wzZ&tnqP-nPHqGY3?jJSe2#Mm!GP{6JJlN-U?`+Wg<DbmnokQZiy^g%Ur%S<P'
        'a0F<MqJEUC=G)W$wL>I1Ura1poDi7zBp#?v$NbJ-mlmFV$&Al$pOcn{m11j#(XW(+64hz#n4=Yhl~M@qPDgvA%nJv9l%1$r9F`lXx-Da-47dWqagI71IEYp{'
        '_IWbxuHZat_H2`fWgTx3fLED;c%rfLiRr&5wxrOEIs;To8}RSjsmpB1V$6Qkr9(v7nJI2vbKBV=uD{dF)<O790rylMh8nyN*JL}YR?Moo!8-$;+&g$bRLKqE'
        'q6mFga5yF5j&6^i>F`q?|K3E=#JS&w?y&^$jsI?tS{GSTrnUJk$koX+3VO~3?Cu2ysj>a7+G$0!X%Qc~An1JNZ+mZTyc84lnkXx(I>l4)DYkTcJ5O_F;f}vk'
        'dN=Ci5pfwxd>#0nOvy*(H_@Lv19NR!8(5muXe@mEW50&=Wi~3|g#I`RCdW_Pjx!^3MDt>|m=k|l>}8CsVo{+0_yy4jO}g*)9{e{`Xs$s@4{x6&&erfkM8-N3'
        'AonkbC@}9Ij99+&67p>A-TQC8pzQ!wsqGiv{7Xs*E{XL}h;8WZ&9GkAX6D-_^KIv3K26VDAzzBkS>IhzYS+R|M{n>QQx(GpVp|qBb-%Jk5tBAxd6JIHIA5?<'
        '5M^+Eqx1g7?(3|iAt=YMmUIA&7H#)4^kgKzvy&-ed1TIa<dt~IZ$12;BZG`rx)E(%{fQhivq|<>N1p9C5npM0TStAfVw)Yn*cp#fe{6PxJ95e0(U#cQzM3^('
        '`<kOt+i@bo)?vG!ajshnk}39I_02^}r1QdPadyKnHLLvr8@|eaM(4c=u96Z<k3%H+7~tRIU~=6;M*!U<di02T0UK)LRt4KvXl}{z!8-p?Sok$ix%;F2vMgvm'
        '6Z(AG!pe)HaQ~E(L6G+;CE21ykB@_)lGDa=J6Ko=Lo`dqxOdyEzcgz!Xrzm*rWv1I@MPPDnR_ucoz+KotrSE7=ztMwr+@lDT*jxjzFJR7zfyKEDyAt!&H+Cf'
        '&Ufna-FnkwIGXMY$|A_}$oh?ZQb;ir+Y~Y%PEmzJ_)WYiZ#9nME?}|ao%XdLDDy-d|EJK5AD>&PHd`Z^w$4w;n<XlMx23q2MejZp8^7*)zkrr>|8i%%PR1Z$'
        'G95}ar1Tl%YTWaC_p97Xb_sjFEiGrpVN~xY(cd<`q`iYtY-QZC)E=f)3}iOcgJr70ZQUPa2WJija|lfFKJn@v#w`sJ0gS44g|8GZqjMSZQo8fPaxJ}W=2<hM'
        'noLy8VV6lV8Go@G-r7LA)5brKHOu@k!){PjfXILD`wT>nl0vtGOr%8iGvs{h2IdFP7KkfYemzjyu`7{82P=xI$Uca~QGATVsiWTefHOlg>Hj@c;B&`NtZUE9'
        '#e~p*`|F{Cvb%y&rFKz(jfgmfy<hDedgQ+OReUzf)sw6&MFN(J2d|o2>_Rh|xPL*up9@{jg1_D<DZ231WI#Q??IBjsX@x0QiRvo!#rSiB_I$X~fGcFeK4^9W'
        '^4A2fj(R85SN=R{eCs;5iqM~LV{C1b%(Bw>owaP^nS#Z3a9a|E`-~_nLj=FYK*^}^xo>R$2V;^@$nK&46CmQN(|Q~mD?`GO-GK+LAkE6no6vT}&&-Zq$rFhc'
        'W&Ab-iAg}T_0cH6f}M+ZbuD)9$GIK+^mdA@y10wmG%4!cC6rpfiN3o*^wywMw5_WTWf-j7aq>9ycSVhvK~8Ix+^hw-?@)8jYx;Ink^54EnHlpgy9b$jUta-!'
        'g<KT-zpA6XX~F{_?@C9%kTl7P9L9{7_%3`U>u;>BBj&d&D<OPidH5~;{_jL4R$c9&NHAU!y939t>YA#u<{I&M?~h=OWIk<T%NbpH3Qu~r%&hi|mi+RLZ>$A)'
        'ZXtN6nlyFf!|(woX4Q4II>x>qv<?~~lc~md(cbx7%}z(^7mR&twELl%Um<XH59Ybh#T+};GXPzzYViDm5ei?eB8BusU<@9+@&|R$5K8n6i8{Jv;J6l=MWFyP'
        'g?%E%(nmDrmgJ=)ROZZN4;!d)PWZ2agCjX3H_0FR7fd(T_)G*jL*S}LqKcu1YKzI7O?NqR`>=VHqjHdx*HuK&{h_Abyb2hEQnTL>RNm50vBp!+g*~|EC@*C~'
        'b4;`ALGVeuV25EZjNrx`^uhIN@;u376gukeE0G*enRJ`>b@?(jH*xcY;&(Y;Ild@LJ$H=><sz0ZAYYwiJetWoJrXjZ{Z(Qj9*>>nF45U3VPe}0wLWtHY%2XB'
        '-^Ye^3x5VS=Gn+fCK?6$WE8N9M7-R%i0BsxV^k@39ruksp+XB{$W$o&Q$m=Z8Z@Myw6Znm&r!HkT@|7-<>~-^B23Z4(P#9wn%QJSH|AACwQSqLy_Lc|N!pv;'
        ';h)sy#qpbocjPVNiM>A`%PFSd0W@jC;+bizU`lkG-5^oJOh|gv_sp-$Xn0&|uHU0NI+AOK(6e~?Ni1z#0Ox;g{K4Vk^FoK;rG(<Lv^R#-;M`a-EUv)5-jpU0'
        'fkP1dI2y1RVG%2+8h!gWS#{RNU#rUsyttuGdXqT=iYHshyp+D=<`XQdT9xmx@%Iupv2xZkYL6)&b13spsxdeM-M!Zaba(&_vFh9hmDm1Zaj?ku5vA8!tYeO5'
        'lRjd#x#@n^oFlfJHh=%tdk<vibf(E#D*9__bK?WKLD;p*iHv(nf}AFCW)_4qI)qO;fx8`>OWjori(eN2f0f_I7O$9;GD&jvHDKh!*Bk|P9NW~YpTvmGaWLn0'
        '4}XH28C5&z>2p?*_K|;bf=r<AXMT-s;>ItC1FO4Z4H8lplQf`e9lpY7wD2XfssAp#1Txgq7xPzJPHDMu)CDX&8K}8>k!H=CNhoy+5^uA(vX83f&wrR#UXHFg'
        '^VLEy#|XmBQ2aF0f%+si!~t0plI=n#P6m;!H*8|ut3A{A#Lm5=49j3yJdSggf3(M<uSfHiwVMujc>;Y;xb-7H-lW`Z?TWr0$y;q5nO@U*yyy@G;K1V2an}?^'
        'n@h){GVq;yIWdGR#&rb}wkk4c#Yp-2!v-w2n@fA5ejsdb|Fe05U2zc$<}fP2PHBr@Vl$l>X)PhbZ??H~oLe6aL5TGq;c>lzqi3v;+sl3`@n2yeG862LxZF5+'
        'O|E}sMZ5bv#fGJLt6AHmJ9pKcjM-5HTtQ>NrvQC+u6{!tu)1qN{_&#gHZ#6W8+QGAz&4i0RjmBP#g`pHhO-ezt^a55;#I7WFEc{_Q+X08xkk#Xecyk58dr07'
        'x+XF3MOY#azOXBD-#CFF?(-=q&Vl#s?IB2?qqZqbb8^Gs3KRX;`WnHPU<HjKa+(7+wEu{YFWw?tL=nW*9X)#)h!9SMZstGc_{&=j;r8RXa*|nZ5pfd4h7fh*'
        'm7jR|KJSv~zxYE+j}_G3Xv60Z<ErIbsaLR&6||VTltOgJE7cm+gOc82@Ftsmt38+o6PPiAQ7n|-02c)gaxtMymoh;~VH`)do*z-km2;37FoBEphZ2~)$)wNU'
        '1J)fZG7#XaP-X<_|6VimuU_i!>Ap4dj*ASv>~^NaLq7;z;itx(MQ^nhdtHv_HQ*zxPjeUncd3?`e^~!7pzptcm|CeO0&Tiws0eVzGj9R0pg>GFyKMh<+!(QN'
        '!bs>Vch?0C7*N100c8kZ_sY@(fimePf~o%r0^`kvxiHvB|7TgEI!0ZqNzZvc1{1pVR6QWT>YzQMYf?mBARoN{ozc$XBG=j~In5p$8xvxd_swlKlGo8Z2sfSo'
        'nwvE>g%~=;e?#{wwl!~?tOZESrkMLjPNwkp5BR!uKc5Y6(dXgk#>2nwbUxkWJ;9%lkdU69ULYy)D9`|Nkdgi$*$c*X'
    ),
    'solutions/I004/04_medium_01.json': (
        'c-rk<OV1;@b=@2Ae`tKGF)*#+`;o-}2EL7f1Zf1>rHw*KDye1blWL?=zl<!BY+}R?0(ff}NxaA=NRYLW<j;5>KO?Mn6?s@<&m+zvgTZvqtwZvj%TwgNC9(9g'
        '?|<*vvxjSySGViKA3b~c(-(jKqd)oKA3uED*w5>q6r1Ysy2xJV$6Mh5Lg<ySlYc~uyq=E^RUMvc5Lq$FTl?jFtBShkzo`HB*|VRuf4D2Ji&uxuv4MX)7^};n'
        'q|P+Job7bpPJ8IA+oC*InREP7eRQTjc=&jB^#%70%r^+na5z=PW%DXO?ThSi`smDl@GxHg@dW!&vkV*}D>Cbk2L`($YGx5;W#<;lS5!?#?f?3h^9Zq|2u%sO'
        'S@`J8{U|+B-ynU1AEie>u<bk)r|m~)@nI38lCQ+9Giud}%`A*)r=_`x>6OuQ6BjEx?}`huQVfN%{YxKFq(}N4=+Te#3;Es3PwJJPYfJeMO6*GfFN%$Qi^^fX'
        'a<tQuCmkhLj4mjk{-Yhs@yt)xU2%a6)us6CR$MDj81KqjDi7sh^V4j1IX`8S2#iGWD)**eC@H7?6oi6Y9Cv#;mswuj9d*+5{RfW9zW%5LjY`F^xP9QT=|QGn'
        'KgjYAG`aG-o7{=Q%lvvRTt64r>F%5?^UGmdj6Iu`7;n2KI=8aFI$v<y&3$xf!{y!3xL(>nX!7SnixpR~q31hmICQf%+#j3cu^E|dF8<ilRW%s8-I(qVEh4nF'
        '%MfU6=z01Oj@|5&AEdw8*kZQxdSk0)+Rd&ViZE|;$^5dpj+=_Vb3Xs{1%39>Yqy1tN(310Fl2^#L7iC!O<yo)79pBDGYie)`KRGl9KvJ-HXj@8iqAiNq(OHW'
        '$AbPI9mPi(G=FqXKZXH$bWT2o%pYAqW_xcq3=a`)A2pyA)5F@yCtIIyr|m*n@N_7%eO@*-K`R(Hm7Bx$a6U~X@HQhE&Bz2c80+kd&W)@=J}17FhV6L+rM?j$'
        '1?*HbP~R#cRst-A&eG0V-^wADL#%*U0kJX+E$!T$g@&O?VBI7<_pHcS2AyS{v(z`za4ZRXMWN-Lv!NAXS?B>rlHoA090ry{Z#nc<KyL-~RzT4RC>jChLBM$s'
        '&|d-ll}HM*bJsH>Zzc3rLT@GXR>GN(5s6a@?+1#t3(*XtIY#py?N2BTl_qe{vImFO;MSxpQ(?!AHE_aNHMrwzE9%#v$kk?w%od|9bb}I%cJ{Dy)p;FS5!OJg'
        'fmjQ%7GgV>X<!Zb>25}z2UZHK24W4wT8Om}3q!1NgbnoAK#vWa4FhMxbRGvr1ceS8?68FnTj;Qb4qNE3?WTkJ#$b{y_Sa&6ol${1kHEW>K!+PM?Ac(n!DtIs'
        '3xaM_=NgCi2jxif9XPZGON;5Tp%sN0^lN);zz(|H+I@Uc<zVk^t)9=dF-R0zBkDEqxHTfEKu`gp68aisYt^eF3$~ip==WM%!#%pSf?hd<29s7B16r*SASH5D'
        'q5xE20xIBV1$qo{w~Y8M)+XwkXoza#*gV!C{XdL|5zvNo`tYGKHXg`nPi;UsncHY!Yopne^}~pC+IbsUG3&eytRiz84QyTZVAYBaMVc|nOc6m?+6BrI&q({H'
        'DwD2;X9W(?u2jv#4?ZBcWm7~jR=Z#|Pc76~MzSd&oVIp$o97K<`AO9bK|=~%-c^6xB1Z~T&JYdD`WZPHXG2W8?v@J4S0hU!wVpv*Ik0#yojU5zD=6gMt!d5k'
        'Y%*5ZL$zLp8ZSeQm!ZbXdm1k%8Xw}MxKwJ22nK2yF}oU_tsChnB4{*<e;i3DHU$K2WXLF#ehH;7852`P(6<izz9;+=3SVkrrifr9Bz&hLJw-J4J*`DDojs&}'
        'DXE-6LLC6{E2`-Xu`K=)i(gpIXOLy_mstFB?)TJx0!#b}tnnwX$e(UQK|6VLWvH3<-V$ZARt)qW<T|H*l~*%cD|GJJ!u}-iw$B3M-YU?$0=;X{y9PJ|a0cKk'
        'U~kbJ5D-oZXNv+VLunk3K&MPGZx>`bryEE)PdAXAR{5<ZSAT#7w~HD<`_EpW)Zer{xa)YUcyp)y`{6on|2|`j9=^}`oYebF_y)P?!KL%Sti-sq5jI|C!{;=8'
        'YcBM7nGYYO^p~}uljfrTykoq{`RM<p^-jcAx?6Q8TdNxX=E+*sI5o?`s>Y9a3RX3KsCg5$oLE(vUe1@Q%q*u%Rc04cBS(HQ4Jz+MryQdb+2-3&O}BJoIG1_?'
        '5R2P)7`PGzZniDo3tWi;H`{Je;AYzkjNDXM*Ta7JY~pz|fIZ4vIa)LGSDD`26hF)@RAZlYw{sZBtvMb`V02e$^0}<#@bO^>leo1+V^PeDrtzYf7sb3N=0($Z'
        'QOt{CUMy*{8J=v0X)#QTVOlJW7Q?g{rp1$JaZHQjx#nqe%`r`$Mw4Tj9Mcp@GzF$9Finw0Q{cH5c<u$JB`__SL`z~?64R1tv?Qh_F)fMbS|;A9EPQ-A*qiq8'
        'ZMMU;d97w@CCxaH4p0=1Vj`n=&sgJIbceH%_T7{4=nme&D2cT15@coBO3Q(kna#dR;jS=sg_)}~;tKOtNwigjwMrtbv0!wXUNoky(`ai<TPM-h5!yP5w!ySb'
        '8f}xJ6oZvwFlm!S+C)g3B+?d>wrQko3TcZ;TdWhCrV|@sZIf7|kCX;`%9==$)<hCn6G>!EB#CPxiL8kvMKEPr>Rm>1?=q5nmt*!FFL^p#yZM=w8&VM^2xZO-'
        'N{i=|2FR9Av_|T1BH~fELwY4t=u!9ikP3T{Fa|Ud1DY5Enj8a~7y}xK0ZohnjmCgRV!+a5#3C|c$su5gAz+aZu*49sXb4y&1UxMSJQ4yPQ4vp65swh&iG+ES'
        'Fpm%xX@o_Du!s;AiG)S6W<;W9L^K2<5(1eP0vQQ`jD$cYhCn8VKqiJjMpPtIR}NfYl+g-f`aG%!cHi2FKbIPT6c1%$KEOS7`b4V-+E@?$M@5vf73KYm2OMBV'
        'Qck~`<v$Xe@5?GN3Mvu=6^VgL41tP7KqUo0#rUg4`Z^*bov0!mp|2C^>j-_FL|@0~>qPn{Lf<6PH;L*o5%rh|eUn7r#ORwu`Zhw}CepWw^lgN`ji|>as>j9x'
        'U=srnsY%LcQ4%hrBy|}jv1OFRmQj+rjFQ+gO77}tC`{;T^5BdbYUhylLq|i6HC7NVg)~x0xBsyzuKRM<<kQLPP@;Io@L}9oddRu8`}#EVt)SQ7+gaD?d4|Ym'
        't=I8%!$K73z+<5s-gmPcsiD9SOXH2amoRsI>YvXpLVRTol?IQG&JuOeR~>BLKbmY*P7JjKog1b9vHEp-z#_`FuOAk|+Sd+h2@<B1Lk*$lMgi`MzFhF2G7MB-'
        '7Rb0WeT5*FAt`eu!mo*3hf;ygjXazH0cW*O_=Ru0H&^oh;?(E-GlwNyiTZS(Ee#0Pr6H;3OKzZ5s!!+H(#_YO%HT`)d4KN0y9fHVp}9jZ-3AnRJe&qu))Eb)'
        'BvM9|Q?{NtSb|`Y1CNSa$8v@TR)jSWYarH!Hv~E-a-EbTG&Be3zVcwcF`VbV$Y8z^L2c;4@BxNr1=-W2a+raKGa|ybBCG+b)X?AIj0p3s2-_cF;DI?r8|blt'
        '9*=pvZ$((-v4I{N?6JWf4~Im!Z$(%g&Ygu0qbz$&u{~(-FAK~eddQyV=t=JEnKigM2=sYKibE>|Td+=$nCij4g${{a;USUhcu0hJa|*BqVl6mOavcwe_%tX;'
        'pT;91Q*?!nA9q%S?Y<SgQi3bRsW4V+ZN==dRyAhu(reDg=A3AwwIbHiuz7e!pfQWY(ZkaMjX69p(3wM~bY#l4)y5D_EY*~IV^PeMj!f?~hfL|n^iFfglwzh7'
        'G95l3xHs5v8rtKEzWGxP*?IsL5G+s_`ix!9zfV7Yx30q=uXrl0;n=h{ILg<n@u7b(oPcP7g1{4a4QHu6w?rzh;efR#4gq<M&-Q&ghiDF?AQFfTS-j`h@WkFz'
        't%NJlkgqQdCGpKU9K~L43-8P!YhP{~xh;n;cHg_LDaCgxg*OkSv0H#bQBoR{7KM{dX>7)5N-!W9n5tJeSFgro-B@oZ9|YSPJd(j^i_u+f;GIQjuYtU{nxyfw'
        'Gg$75N?@ZP83nm0NJT*=Do#XU9x6s-Nb#3=XgHxm#=qRuz@|2(X_Vzy6fAcTA#I>;4P<E&=Gnk`HgN7toRz_IXJRxgq|uiSVgELPN?%Q&)&`DdqIk$=C@TbG'
        '{!K{mdNPz2egKB*VsS|siVe`*;PFhffyE8_ISn`|R3TKj^r*(#<DRZL)EgYiV6?^Pp&kKiB*9H42iIo-+lNQn_TkC4eOSBf!*pREW<2}w9NRw3boSvlefMFW'
        'w-3*-?ZdA)@5AJKA1ZbqE+hM}Zr_JX#y(WzK3qNbp#=BgbE!SJ`S#$6)E?vud$8N@`-5q|EyRH-2nD!3X2C<V#zq4h1vm<D4B!~Rae(6hCjd?WoCG)ta0=iQ'
        'z-fTf0A~Qs0GtIli{gwXgu)qtQ-bD%qDi4>Rw$a5@Vy*cARC|>AR3?<AQ_+-AQ+$*AQzw(AQqq%AQhk#AQYezAQPYxAQGSvBoU+#BoL$zBoCwxB#wzTCU5n7'
        'ogWX|ygHmulh^Y#FAuF>^H*JNMc={Z{8S!`s>pWdOSU<0i*5Gg{(JObRq-|}KD!-U$Hi$=WaZ`jy6J0|AFl(dcv}{ms<BVr$edpe`TE$r|5uyIt1gd+Q;}bq'
        'vw?K-8p_XZ`S#*`-^^dgx-U+}B|pxM*K^$~nZF+MVe_ik{PYj*#rFJ^A5K~0%(Xez%gGq^)3v&|%T-ptE!GA8cB-yv4!8ZzJM?*Yu2kov^V-c@eYto}<n)b|'
        '_1k2lfT#Rz_WE!>_F6J4Lb#NiYpDp;%1q1sU4A$^{WOeQN|QJ>S8td0HPAmE4!xePx3WB6TG5R5r=ogwu1yb@qL%2bsyiN{cFpqBHftkseV7RUQdG|5u<P5^'
        '{dsl3+xAf1y9;WXlR4?8E}8iFg8kxhIbY^m{NM=;fd6LwXS26-qgNA;Z*e^q`#F#Jo4vi4*w0_FJ%643{Eggn@zvrV>g#m1h&xN?9x3mA=ks^%&;HNMq5Nw&'
        'PruDT)A`%nzj<isw;NiW5U=(xgJ8>7@2-bUe$4uJx{pg158kBA!uL8aoy>Qa7f<24>x)O^-Swp-_U`iH5&gRRg#-5PvJ76DjL)`v>u*_HHicUrw*Mcr^q_US'
        'cy>9zxlXpVZlRy7)?EtY*6HkWn<hMmliN44>#Ll}IzkV`@LX|DB-v~!({{}YN=0EfE0mNQD`{Rxu5+e}-EO^R>n%~56jE4K7?}@0qS0hSW4F{0$r;;HnOm~c'
        'TJp`h_I6j$?S}3sk+M)*VcdSrna)kIBXqM<s>s**R@vbvB-&qJxlDR?Vb*MIoezQ$zO~Nnoz7i5YRNh$f=NjQ)!Xfk*&Vf8!s*(qcS3CPHCgMi=S%VWP`sJ+'
        '%p@m9Y)x*MwL}(L&`rK$+7xuHwws+?3!Ce__IB$oa?P09=38B8%GR#U!<flzi?QEP)?fU`Uw`#4zy1C1e*5J={?*HuU;Xz#eDzPi`10@n{qukRo0l&?|Ic52'
        '{_|gc`SZX1;@AKB^5qLcgm%V%`_1qF>+jlTFJBUwb<wyKWq!C6+g17Q+YHG!cX6V?G2QOG+=yMF<&G3)<7BW_jPada7fy9TGo^B(`L+<m=(P(mDM&6hvT#Dw'
        'RBL9Le(>&ve4CfmOd6!fiQVp~*lqOM-L9&zPE1aUyUmWe80{q6nY`F;h%}bh{^Ul;t+ZQXgq9O&xHQczN^RCQ8{!+27;cxk|Ks85;BH2j&7HRO{an9bW_;)0'
        'rN|rW@M+7*$@N^imWTIEU^7>q<fr`j&ZXp8@wV99y2Nan#_euLw=WfSF6X3^?~AMze$8e&+n>x<j~2T6$<_4-67)8mg=u4P%u8pTup%oV6lGM`YZ`O&Fnrl~'
        'f4iL5hqkyHivpPS^#$0&;}8Gr#bNq;E8R~#HHF&jcNW^!qlw9odC#t*im*>30JZK?T6Ng}?nO$C*kMtnc&G4Ltk)K+wuRaaRd9YL7ON@$Py4%2eGYSbuLeyc'
        'i0jdKRSMmW6`+&fC0eRe`y1y2s@1N^V$C|i_=Q_{DN?`o{(NW^8^&g=E#tq>(2L^aR-;$vYFzEU{N1m<_|30B`H|bcKIzk`@^W}`*}Kain-y=hfBz6m_1l$n'
        'P{~tXmWR_mbL-_{cNkWTCMo;=_uRk#1HGMqh5'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-jGU5{vC0iwFn<u;FR~|8R0?ZDDL*FfcJLYIARH0GwUXjvTp>d_Um+!O*j}QOP8kq<`gb7|0l5Zh<|au^!pR8vb|BSdc~;k()WRo)(LU$R;D1T@}^S{f`fS'
        '{rKz8AOHNzr@wso)BpVA!_S`|KmGl~pZ;+D@edz9fBgSXFaP=B?+@35JX{}M{?}hW{_^GZ|6RB1pMQKq3!&vlw0Lv_bo1Ijfw&S}l9$o}tzH~n${=*6JptYG'
        '7j6WX488z9a`jE{R9(EIQti43;dA{4crEmm@VR~me6jg52%qauz>mD+jo?|!i#NAb=V=o>eevxAe6jgW2%qaW!1wf2H6?g<tXc<n(fMr<K7aMzTE)#Lyb(Uv'
        'Ux07<?ref*yQ3Gti^f+WeERCO0lwIMRl?``-rZj9z7E3Y`V;Wg+ldiA*I$4y&X#V%r~3T@e6jys2%qbFe@8KTx)MBnyX^okcE1n8=dXSOzS#Y4gwORC;EU7M'
        'H{nzLfp5D~wEqw$<P~r>mlc!=d4-Piu&OYakTuc3Ba8*`s?8XmuK-<^{1A-I`0VX{g3Ik;rVE(D`1HcFA>Pv0Kb7(6>+gtPxx;fXA$4F*B<!MsF(KWeg?PD&'
        '3Oit=i!g8VL>CAzgwORG;0qT_37_kCz!x6aAbhSr0go0y+nF&w^Vqz{hNp~P&nA3+2X+Cz*#9Mj&-EMNi~V0p_*}mOzB&SHFd?tt9bT0K%Lt$AFTfWkY;D4)'
        '`uhU>PUq+rg6HxL@Rb2unUGiT7VpY{JqVxcPrw%jY$JTGzW~3|39&c9vjHL31^CJUxr7--kOFVU7kWShWkSA+js&Y#F_=-TVj^QzHH;ZWjfISzx-HjcLb_9e'
        '@5oZcP9n_6OW@GP5=2lYq}dQeTZ<|XVK5<I1D@(~4aS7rYay>|D|SFBLdGBc{`CB@3KPU7U0(^Q7cS{~#phX$xTxzZzF0vALg9o9yT0O!0uu<mC}4yy3M?Ru'
        '%7aaW)B~4zJ^$aQhx~3(T;lZ=pRd40Uay2I3wN2<S3<sm4)`(*A4EtGv<tmn@rB7Q^!kd=^%vkrVZkPRk><lee$Mr~AUxgw4hC21itt?hM|ZzGT=~|!#OoEE'
        'ZoJF8zEqD1T-x;o`+nHX=JoAgySnEt$Au%H`*ux_-+=dfH1P4u<=}7tl%CcIz$J$_2Z!$O>$cw(F0c@ne|^D|&}kvwZ8!*%UfBS+<Z$md#zuSIWPkg&)?A)!'
        'Ku%k0c*Eh6a$khsfcJ)*-ue%(tquP)&D#&xmQDL@>vyv5=E(x&bY0W;0$gIYX16uJm+DYSfty$It$_Cy?Xp|z-%E*ayE%|7`TkEB1uzS?-d-&FzW)OIZ%Fp;'
        'UHjIrw<FTwwfa^Oya*b4dvk9MGtb`0hEdV7+U7e4uOhWyw<*8prwNi>={EbVUHi=<PyVry?$um(;oH5M>n?h`S99G3Z}+pg?n1bGG}pg(&D1er^9{)PqLxF0'
        'Q*GbgcKWrH?-Ccz-Kz^87tP(Hf&aFuK7CWTnC@O(`YhiC#m4}a0y-b}%eO%~?ni6h*)@Qiufz9&73(lSpA7ru`yd_m!@7SHTN}vfs<!WgblAVlCEs#efb8G-'
        '<#o0|Io}NV#2*8O@K$8!Yl9h)4gC2s>O6TM`DEa4-z@pS?_1Tg4cR9HfBWvq2R?hck^TOO-&|byxw@2ZE-U<8UCTEY6n?HQ=9`NNKY!r|?{BMkdAnb*lJ3c1'
        'V8dDi;rU9Yhv)fJb4lT6x|*K|Umgy_T@k(!p1yVgkMn`vL=X=5f|&~fj?a80q6p7d0v=njl7aAC9Xwuzx*<GQ2aoe0xXDI%s@}k3n$w6E!sq&Uk|j5`Dd7*g'
        'sDaNojXPEwgik+y+ra4}3~tQ`pYN6nk3N0@tEDG5F3p97uVlXzmE^6Yx#aL~Q1^xU`!_Akg@}JUtNLSi{KnL*syb>r*eI7V{`R1mBQ9S2?V+dG>9FHuBYtd@'
        'UvVSWt-oCbUd=O?WBPq~xqj5|_dD8Q2e)IYzdU=n^8EgKt&1<}GRR;3uDsma-1ggbgTm&!Jn~oAq@G<AHkVC)c|N$cYc8jJp|&)!Yd)uZ_IsoBA>857{oRRL'
        '^P%Ol-;POz%%kV~6R+k&%jXAs|6NM+0p|0=dVeC-e46?Eu-_dqHJ@z0`2GIOsJWQ)e$*>2<-7;I^7|=3bCKsA8t2E``n6PtKaVc|ya#RcyZ7nMWuf<~ja>M7'
        'PumFZq??OE?`Lh~V$plrMtHB=Tq=4`+X!!TnhQnmc^}cxaT)1fetzP===mvcCl{1{6G*QDTv+;*(empImymvA_{T`?<=W@%MZUgHuP{lWxVCXQ={H8cu0@Pq'
        ')Yt*TuS@-S9orvBmx+E=C~jk15c-XguFJ4Rr1Hx&U>x~nofHbcYy^yaU6UAvUuFU0%&$cXm0vqxr0ZJP6YcOwF9`(ll8qRJT}uN-UZWGEuxpKgab(w;q)^zk'
        'EMVm8!j{leyLKRumfROHiW9vhU>u$3-AJLZZ)?CfvTt`%DD2xKVB~v=Ez%F|+ZG7qB^NO&`*y%Mu}`my6!H_UmjsOb@7WqLMo~ipMqUG3Vw~Bf*9Zjil9L#%'
        'Se6BhGrJZkRCeuvk*-TFV&o@UMFPgjiB_R&kyd=jRz)L<ubSUns&tlsjMdt_jrI1*%?pf3Am81|lvS+MA`0|PdONGKSYj7dcSM1z*^RKaixnh);-XDLj(?o6'
        '+s(#zPnJK(4O?lRdD=AKr<S%(jKa}20>+V{ZIVLaXS0BDWalD*(#;)F4$M?+A*;rMO29ap3ff4auv0Z)9NDRz6bd_a1dJ0qb&^13r&>fgu@hTpm3Hocab#z|'
        'Na1K6bP4$BJm`%Wg_&Ig#)+A|lR#x=9}(ri%#IDTD>J(Vj59MADV&+P1Ac1exQJ0qgCPOqXc~-03YD8fBg%oBgRX_DKXcMCBFd4UW3t4Np~E79+|k99%F-QC'
        'jy#<gOB7RKN<=vs3z!1mPh()k82Dc1z=}EWy$pgCgW!9R1m}-16qDdPN5Sj%vb=fCeo1>-vB;;NM7)SaBCzA>;}FHP_+G}vigEEh$cy1Y3a%dW;(PFQQj@+H'
        'MIut_tx-c&p|P4qlp}Agv&6BtHX@NDZ*8(f;jLLjIrDb0MD6X4NU67rdgw4<)+LcbUbHdg*xIF$$dR?HvqWL-8WH8l+BI3Cw02oU%6FMsNKdWZkwRK@UrZ@x'
        '#g>S2G%I#viNeUO5#`9p-C3eEa*v3V?<qCRVJxlNB89x@VoGJ?jwmNa_UmGa)5*{;i9}8&L%$kJRMz%OBU1XkS{Jp@VT9eU5h>(FCsT53`(+X3%-Y2g=hp5>'
        '<j7jNSR$VlT_mEM%!)324ONBRT{Prm_geTFm@Ylg!0(yJKMT`kgc@m&$qYEFSg(bg?2ZdRd(&kF8oQ{wLk|4eh)BDMemjPKm)jL66nF2vNlb$E!bg6Z*PynV'
        'r|ve5BvNx*XG-C18xiHm+BR9DaJE@QIWcyzK<VoaIVZL%^-~prca?~8G%K{RL}9CHL^-lmJ4+O{>WC-@w(4Yo%2u_Ib7U)Z(<*J<5#`9%ezC;ijOY?c<lh+D'
        'm{Qo<HKH8Y+B*wWw)PQnPHgSeO;sq~yG4{UTNg{5+PWi&)Yfq^rI-;zBFfQ>7>y+=V~2*E6JrNoJXQI4A0y-(SvzK+ap>)^P$M^Y1)R#=9deHBomZey42vlt'
        '=U`g+oSZ{)x&82o99gnGTZs*Sj<sa%wO{TE$IHf!IbLpNe0%xKJot$O!8H#eWPbwIeLP-%OuG9dJcz*u5*85fdzBj!HWAVl_=ubHZNdxT@f(Vgzsc)9=?;EA'
        'A@2#FdUND0dGQWxrQ&5v`Mf&_yL-NX3G~3vjBZ3fS^okyeO@qSZ(^sj&IjL|dTY8;A9{1*{SK>q2+j#O9vz=|2VplJPM>a<(RTOIHs{)S)_ji5A+{pk2!C=m'
        'eVol%cHWvk%H|w<rfi>Tmyve&kv8YqhWG~fUc3|d^qQk<D$oHx@@DfXHAmDV-!9)7lvd|M$cNRORKMeF`S6;PYg+CmeAfEI$JCrrE8>Ol>De7Vf9CMHBVGxA'
        'aJGhzp*e$2-}Z)&pgDhT_+lsEi|d}@(`SyJTfVpj?EETd_>4ISnA5k0;q&F-w<d5qe7elha=tpjOBVXshT`Qa^Cfjd@O_0U5@Rp}You$OIJ~9WQ)7m_djt)^'
        '`BD9ngls09tgvCzL@s)UFeCl-jRuWUJ$@KXnUGiLNU(e?w!wtF!bHL<Di{;;3JVE4ed`!)Ga;?uv)$-H0UjS8?M6=tsD}5No(bS0e2g3Xgay5%4un+{7=$kh'
        'Od#xHkBsm|fdzyjPZ~anjWT^K;e*%Uhb-`2+{dg@fRBU*gjGypAF&2uJrOz(b}@N<o*H~WohnQq(3kn+q4wcv6vI;uZ}zI4*hI)H_*^tf*pVPaC@M4{R8IH+'
        'H28EmRp>w{o$z62l$=uy?>7Ik1(h%&6crW_@-NUDKEMoq+X4&tw6e^<hfgYl@S6%WAdnAeHH4A7_5rd-&b7J5U`A16BE#|_4*6s7`xeAl$XG>*&4j!JM37}N'
        'Js^V&KEF*R@a<ZP`$<zKq!$E+W4!n_uwjD<d4-9ipsHX@$SdH%E`C5`*k(dnVUg96hjL>{z{qPjub;~wT^>I7doDkUKYZ@@%+D3{HoMNL($_Y#-SJ~q!$*P7'
        '!IK6IEPNRF%+DJBT~seyX7k!xf}+L}>G#7A9|=D5^M`k=bhAYIP4UBLfzSL*V$#nH3Num%H}r@E4ytWi>#}Q$iPE~ZvPACS?#R&NqJt%J2lqrqKQ3x4Q8>7e'
        'Q98Jpk^W5K1x>;qsxKEdFJTRM9~oG-AtfKe^HL_HZ8EQpj9!!&Oh}tzUK1JM&+y+l?!RDcUdHrl-=HJ(Ke21G2IPjgP`QwjKUbI{OemHn4Jn0RqD;tJLOL>z'
        '{F1@+YU7|o`hVb;7;C_@Qd;OjO6AvPLb0@VA*DFNO_)&hL~BSnGOQ`ni=AuGBK#@$N$VO+$$vd}A_1Q(6w5N^=Z)VMGW4wCW_~^z^+HBJs;I*J^v!ZAU5oJ7'
        'B3DOEHPA@CRC<>w68NbjU=-&-Cynf?iUo|~L@P~=vdRt^#R==w8T1GtZ;dX2Kx$IQ)~FsS%&q|=uhEGCA;Q|QEYBYSKd(56v5Hk$z{qPXV(g;E4j9l9{L2<|'
        'Ttq8!?l~l)<iBDx2eiUGb7?5k(+wOQ357>vFd?rnkx)1^j0x{BXd$cgX9tYJo(XNhk0Nq^rZ7L<z1fhk&I&5?^MV}-`>fz#e(m0z$fBsWC~JX0WhS&t^*01_'
        'ZYHFgX%`ZXPO}Nq^Lh;l#aT0DLhY7yWL0O)M!+cSG3bfvZvmzm6RMvqnzoR1X3=JPS#w=TDu(V7Ce&3Lk}8)lA?3#(y)~|bR~FSr`zNNN!6OiE2Mk8}DM;=V'
        'rlP?^k)Y@zQf1W+7*!dJLd$0(6Qj`J;Yj4wrpt@s>B8I^Fw!Bk=^ccA+B$b?k3b+VIcdC9%d&ux*PuaB*4P1~I<|IkFBFCBl890?ow<zjsrWH3a{=d5@mpTz'
        '!p*1R$&9&V^Qnj@%%z%7MRH^=#C$4#xyxLB`Seij`v!EX?Lx|@B0V&hP(BsE+GXOs9EG+5I@k7I&O&<tI@k7ITA^)#&b7UltI*znPPLo&G9T8~1kky*_p*4?'
        'wx$Tr)!}3oN3#ut=jz^1DGp~dgy-ts(P}KVjqp_6MS_pNJmeoHG?xJW8!joldAJnnitt>$dw46<2f}mp>ET+a8^Uw-<>9?h-w03DJGh$v-J5kmc&-kv&O%)g'
        'o~whaR;Ukz=j!0<D%1_(xjMMI3-yigRDFP}#V3Dl2;p;mJgvoX9ZL9IADorqz>Y!qTpzqGKH+1-2%qaacdJq9lD5ZcQo4-ou^N;vQG2ZBq>IxYt1;=qv&U*m'
        'y5#J!8j>z2d#q-p%f}w85$VFP$7(`O?`1I{=LU4DZQjdbJemMH*Y;i(!_gGbxwiMR7>zanoojn9i@|6H=v>=-S&c>82v5})oXp~AE<t#%?)|Jr;!=d?>fX_6'
        'Ag+OMQvct7{`Y_V3jhHB{{sLc{$Yp^q5uG#ym0^'
    ),
    'solutions/I005/05_medium_02.json': (
        'c-rk<ORwC>b>18Be-Q3U1B`m=$tq?sfPuR)kRU>kU1SjKCi|-GzTF%)TO-NH!pSB^Vk3aJhLOaJY=Q(?8%h3*=kYUAe3Ny)>Ra;6Bw0id=4uYVI&~f&t4@)u'
        'x<CE?_ntkwyEJ)oz1;oLv%5ci`R70UlOO!?-N&8$y!~;xYYuP9>`i{WmJXnV*(4^N|L7ihIUgOWIXt!?wh>9%%j@&CDO=5d(f;qVXFu(KxGQhU*N5G)gMT~;'
        'oBB|3Cz@bRb~+bJ4TH2Ot8<e%!|UexnSXTm@#^YJ?hB+ZP`*HWg2SmP>)q@8^iXDp)AO_V=x)CLqXqV^b(>hoHf*I&*o{&viPRg-R}!T+GFeFyUrow4DPPzz'
        '{_`)_K@?FzT)OBI_53XTK;HXdx);8{kK4T;>ONKFsd#=?9~MI{rSo>BjVEH0+O^2CjqyaO@S`m_+t@WqvUH;?3TFS0F{X&L{5v46_-+{}#U{}!iD8>m{ST6f'
        'f2Yh)=|;<S&fP6$`Hcj(Kl;v`qxtEwFKakh)#Yc`^3r&De^<3kxGU;&mE}#g2*B(o9_QYVLnY^8x}PcCZgyK8c0bAX_4)D1ju(wT|Im)bH|dytyB)^{nu9>M'
        '<EElnuky>Kbb4y1bbpRceSIjV*^UdoVd;FW4bQb2udauE$M~b0PV0A5<Bqf+6pdBi%5Jy}^}W8~Y2V$r`E=hh(6@23l?nE}n%qd={b>Aj-zv~IcV&nO^}U`('
        'so&ic@^s%i(6?O8EneTN37dA^%}bPqd0%Da_3ko{wf=PR;?tM>+4DE-qXicMMmP*#VP0}4mZa%R>BNePl@n_!7B4=f6B6x92ViS$V6u4e={+avFpe61@2tD0'
        'M&CPM?gbS)BkyTI?p>T#QxY-fUQ$G_qXqP2y4yPXWZU!gRNN?-9}iXbkXK!`+!My7a(B2K&Zi{>-exT08Ebo(cr^(5qU|6Q9g+w+Z7w_H3+78XkSd5(5UU|p'
        '11uk`rBZ~IGzNSy*F!3(RY9#9Vv)6C$O4rjtb|wzu?k`p#A=8|_R7ItB1BM>2niD*2XnbE<g_mhwIX8`46cIKDrl{O)+(3?1rwnLd$}(po@r>UhSq9mt%lZW'
        'Xsw3UYDgQ665-6^kmek7mjmL65$xq1YL-~Df|?Zu>k-U}lsYJ~gevZ&#AGKmC>X7nBeBJ3i_s|<rCKSnnKP`~$*JxHnw>za6KHe-ZB7Q0sT5(M$qBaD3`wC<'
        'gtZWBAvUGSHqc-*8qA55B*a2<Ei~7{WLTIC3j=JSy%q=9LW5Iia0(4h2ZOmU1X?ZBY7rD#n_@aRA+om<L$m?6G(#pksRg$k!}lnI`RK%u@sgU+NjadEge2w?'
        'ry5i=b_Dwol{nB6MgyXIxo=3><g~i%g`VbCNT;%1%4vHNwq6L7DyUQ;s76Z31l_zY!35n)Jxg1m@ZIl)9JD7+^+E(y2&y1dBdA8HYCxtM;8O!!BDibD{Ek}@'
        '_eFguyQdgz{KG9bOGMj9vQ@Jota>fu-a`o|?1S1pEtvIdkt`9t{-vruzU?|+&nv6MECIX+EE@HZPS{$;iL4)}QsxQy__#)l9a_7za~Na0hbogROfCT=y8X!2'
        'KMa|gBwQ{Lq|s1iv`;bSg{4tT0H+R&b7A)cVm8mN5H$UL{=2shb0cL}h_+SxC|OR{*d$#b1~RmdY}stESs^$<Se-0<8b-DLk^N+eGAl%@q<iK&E14avDB~;2'
        '_-euU$scVKo-7fhk)Wyp-Kz!N*{ocO6@n-SY<ICSO8{v@$zIX1vZ9r9^(51)CDSJYYQvWR($RwHQ=3Gja)}^~5Yx31O8`yZg6C5L6PBzHwAIXWHa8M>g}BM{'
        '3iDhmy+YjPd9~vC94M|=h?_h=fua2b#`e>d&i$t=CHLt{*?qdwdH*yH=E9RveLbP2C+kMym8>VR@?=zB0_;lw&H(!iz*(Tr0$d9GNKu>_3N*|J2QJga_h}kc'
        'l`jNH3EZK@W0PNdE4vpoXs~Y)e7H;CJ@EOg01fn?_r|R*FWLWoz7G3;pNU(&zt7~_qxYHe1$r&0`yRVDIAez*od@i?>#={!G8QLB&2vHBb=kiOnJ1;iWi`I6'
        ';EQ<3`MRE7D4;31ui9=DUrlG<x}<74n{HH8O=nfOcxpPURy9$RCAX`eCNnpSpC+@n3!NrQZx%H!6gSJ4YK~Q4+MZ*jM)g*tdU0Leo|-}2R?{$zTlG}jszu!3'
        'RJw>8o;Fe3mQ&<1ZfH8Z93G}u3=7LgaTim=H#(W9B<8I2s9{~$vRwODI8rNdZ^Ke5NZcN!aN}ulwI+3H)-a7*Yh)-7dd9J59DBy2Jmc6i9_Jayo^kA%zzG*o'
        '2^ZK)5#^=8UWzy`1@=;4FD3R;MtLcN$(K0!5_=}&Jd@Zni9J);GZp2T3VNonX9_1=MI~He#}sx<W5;xqV>;-V#*S(1n2vHx<9zGL`*nP2VKj4v{?rMlC^XOr'
        '`h0YfcfAK^;sIs@&4-7k;fZ>{rGfT+^=qWrFfldv2D<6p2W>t+I}T3sEiS>%CsDp9*!3jN^8`Dd#Q2>A+)m=WHZg=Tm@fu9ZQ`6Z*l82vv<WzE;+(cIPFw7>'
        '#Wb-|G_lxc8{@ML_-x~RPGfvdvCk>?IgRo;#VkqVSds?3PUF0uUJ%_L5LsYAWPt&Z#SMroFd(wX0g(j;L>9r9Do}q{Qvv=Wys8;+!^9U{+)S|k=|Ez%TeE5{'
        't*~wy73B-=_bdYz4O3%ynKa;3p#3mA23Ju7Ob40|FGdpo3Xcl`j}HM4gn&nefCoar<3hj#A>hFfhyaU3B#T7AVG-%D2skX_92NnGMbKdxa9Bn<EaNyM<2fS('
        'A&_w)kbw}$U<gzo1S&EFDlP;nJ_IVjA{EIZ6^MZf#y|&Rpd(|T<6@xWW1s^u(2+6F0UGJZp<`TIya+#dnt>b*GI)Ja`3ns6$ZEvdkb>om3ZH3>z%-;`_*NtM'
        '&}+oOf}|qrjKE{DDzMO~yp={U2uUCYNn{9;Km?Mw03;#*lSubXB#lgfMJC|CiS*wD{5Ns_n~?t|(tjK2zYX|r1N5<R^sxc=ZJhfy<i3q`KaF%h4Y;2M+)v}&'
        'PXp{pBiWON{7)nOpFdf9Y8YjqVU&f2Q5HFjvd}QfVuw){8b;aEG=dA0X;s44Lh>Qi1-<~7_a1Ox3X~3ChY4RgJf2%ghwsg$FC}WnwSw@4#8$Khm=*w@P6fQ;'
        '(9~()f$*h7Evo6~$MkC<3hP+Adr%bCxlCV6QCP>Ce5GJ4$BB@5H5T5|7m@^^f_ko|^;)Vy03?d)ST##u*e%u9Lh_dVGF8LLS}3XaW6|sBq!sQ|-mZ{iWvhH4'
        '@o21JwJ#(Q9cxqR3xQ5WJ<<V2k2?V*5pzJw5v_<AFkl1=BBrXRO$I>BX?!@iyEN8371feR>98T_2iKRmcJ{Fr>a`G?g7FCKFt{wrUqQtLJ?$@$zLZ8{+FwAV'
        '2%CaT&jsvSI(|?th?t_s;*<yx)FP;b&=i<ppuMoZTo#v0@mx##QiMgxurL`G2G~M_Ee^277LVnh@P!CU%bZ1-x0YI@)j}x!Z0fSC-d4P3^dqp#VtauPHfRQB'
        '&}3MIEh;b{oT8DCg(wdSj0Aj~b(uF92qGm|3-wxvowgT9BIUqox^LmK*j%tgH?VwcruuR9#ds&DAB_)Uq*_AN^keZ(tRR?vB;JWN1k*3YotR^rr(LYRj~tpk'
        'JyI6Nzn~y|n1hA(yVVdrJUJ6;ePP<u>RB%W37ShxP2?czQ<+KNFz!>O$*CMfUP5lo-*)(Nm?t^s$&)Lnyf>UE(GaXrP!u$K`f$TbsKRDXyIqwpmr(h@E}}(4'
        'v_?*9X!rD8hVtdm?rGm^;=?6WE@5&sOwLr8l3S5;cvFm39%VTX-WD8;L=tx(7ajPy4p4x@q-u<x%T#|z5@-X<c!AmvpY=AlT5a%y-3HgI4K7%lxncz-f|{xc'
        'RISZiw)%<^X#7;UQn-ciGz7=y&lN1ZLVGZQR2i5l14D11?FI(k1PnJg>;_wH16EsTwT1MuFhLetZ39+YY_-K!rva;{l9paThEHWJg<A->AviRCE^o=b!9w>n'
        '!}m4A_cg=!HN*Ec!}m4A_caUO7&3TcNJw8UF(D<S4MbavPBD6_cv0kG3t09((9JgwbnndrolYO<&YK6i@#cY6!w+=!e8_-ZilP)nX^PSml~7bdQHG)nMOlin'
        '6qQm`3Ze>v&r$SI_(A+RNB{>J;2;H*8^tjrE80%RiHrjr2RH$60^lUTNq|!TrvOd^oCdfA;1Yl{0A~Qs0-Oc76yQ=6XOs{QGXhhBa>7wkILZn~X`!bJ6o58>'
        'HGnjLGk`LHF@P|DFMuw9Er2Y5D}XA1DS#+|Cx9k^C4eM=BZwl1A&4M|ABY}^9f%wYZY<6ldy^jzMcy3Fr^Ufx-NA<K0c1^mEk^~r^J8@^n=;#<>uh%}$|8Go'
        '|2=xJrhJ=~pIr}5ae3O6Syi9kbh`HW@iL*xw^g}oI{D&&)Vx0A+hccNr?HDe_>PBDnb+NBIled`@3U)O)Xw(Z`n1T0@>JIOaV@-@Tdiz;aNphTb-DY=|GE{$'
        '`7uA7vd)-Gx93l?IqIiNQ@hJe)}CbP0)IU<mpFray=#TOAD$`A`RJ^6d2271FPL7QrPrQx83a7$Z?iXt^Ks--`>B&uh6&9@BDl57FP--J;pq6&dEC3Sh*Nj<'
        'TKDI+{%G37ce-4w>Rk7vndOgV^ZMM1?&`9o=(TATPf@#M`KieINL=m~#IMW7i5zx&y||wj2fP-C=Bc}&b#sxEA$8G?&xc}{b$#xVu;DVXiIv6(p74Z8ho9cV'
        'PsYKR_y=S^Tb;Cvj#8bEoII8fYuCc3^R7<<ULTyhJ~MZHYV!KLV1E1L=?}GhIh=$|=VE;T_WA_lwS8+hy)&WZA7DKHHp4Eyc`*668_XmkLj6A`!d9=}T@Jha'
        'n2qN$&!gDQ&C2fj&3(!4`mJrr?y@GwtKQl&>@MHhlH8hmYeTWSesjmNyDsPvyLh*+H$Ycqy(``LQT%@h|IiQ)lYUm8Kff$y!C_ul4DLh4<A(LDzAo#d!^urE'
        '+2wUEblc<IF5Ph{wt2aer6{*)k(m8fD6`Lv)@6}sCCfA|w%YFYg)OC$yD~L;CkrmbmhbMC#nY_T#ZF5h3a;~%?TyiLw{5N6m%P~VJ!ejNQYh=DcPUJ6%RS?}'
        'eUg;<HZPKNI$OX01q<~;b1G9Kwy9yI5=<89uHbu<yLLQf+ngz(HCNme#a^U)o)%2<t=;aG+T~leHM8crd~+y2UuYIuGOG%kTbBZ+OQZNM-wR_)zD<hVUT;;J'
        'o4mEQa2KT!A}R91l!l9~YjZajK1Dg}ok{-XzyH<O|NPtE|L(V6{lm{*z54pU{{HKK{JXDy`EOtR(_g=O^~Hbu>WiQM;;Wzk&6mIamshV|wnzLp;lKXo_y75~'
        'eY01un9hc1)Mb?)>ay5W@4n5Dd~*{Q44kX;!OET5mqzbdX?KnW+e8StPq(GxkuoAla%N;vDrU{rg_xBrS36ynuDIZ?yhw$)^X`Sb$g5^W4OZqXE%sdPcV?TW'
        'Dk)P(CP&5nZqHqe_FC+1UKTs1Z7N%Pa;tQq)52Qi=sr`!RdsHN>WjQp7vI>4>2_)L9}kZQcQd-;?^Lw+vrO3H@UpthJL&Xc;>pqVT)CEq_g!E!x0=aM`SG2r'
        ';Ir~=xw{T^+_LK1Uyp9iD%;Y}Q73;Wv!3{^H_L2)vKl>l=;p^4rw`Qgef0~g%<`C5PP*`lwIBU6ZEW|QrBHK;_;9Vy+e5z=o7WJqA{^IiclST|vzLeE?^76l'
        'i%YkzTb&r+j~-o2rb2yn6)hmg5(Bt4T#8#vjz{>%EGY*pT39}@PP)0gySd1_vD8BgKEFx}EkXZJ+k0cNI_37MC2O36c=;M$#6ojJ>(#~Y9l5ov9dDcuSlkXx'
        'ZZ2^b7=KYWTna3AM|(bW(Mw}9FGa%#&5xuwxzXtLxtT}1uYUKdFMspvPkzXl{$wnts`~KgDtlK{b|c>A;r(4`8PJcU6H6ZRsydt=GB;ix_J?W2=!&xMf6x8>'
        'Z}Oy=F8'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-kFTc|6nqA0HWG?sJZsqo`z#O2~ahiH36Dp`4N19BFPsDT)Y5xyw15YmQu*<LjKUiICV_xwqeb{q=gh-=F9E^?E*E@6YG+c)p;iAP`3_$%~QpB=E7Xi;t6n'
        'f+Ec8slOi}+X3%q-=BqWa;9~T)Rn<)_P1*wU|lfV9D_%EZ|=8r#S^luoP@b>*3ii4xHC7;%zgM<g3M7Zu3huw^e4GJ`h>iodAiZ%L_MnEYLAXS*~M|i99kUi'
        '6lx-<2knJz)Rn{-&1{y)i_kV|O?%AA#$Xf8vuT^G)n1f7@>i-QEC?91Hyi7RY+QOBq<y326r98rXUAL!Aft{X!^+zjGz0haD3%0FX#(CfObSu$#IUd}H4Z9x'
        'FT4&Avh#mVIjks*70UBZrJ&kwG`Z^WP`NcHYJikQqSZgN{NHwE?8?zuiYskh98pa^^=+nsoS1OSH;4vLC-e?1+XXuI>rwA`)V-@8Fu;`CuVYtg=JW6qBzkTX'
        'l?gL_+6XFK_wPvk<&{YJ5-lGK{emWd3Q+h~wBAOvKN9B@#X<*Z(m`e&sRS~e2$dNF@jd0%#8aP<(b9ioAbev$_WU1jxSB>Gg;AeG&L$Swb~@{}G5R<+#Pu9t'
        '01-ZiEVBWS!nf+3OGgUhKod8FM`vY{6AD<TC_#IK&#E<u??hs-`dDL)+|;cvETUTvx_M1IjHYTaIE$IuGzuyjh*5C4{!i(xRW5quqYT6~<Yrn?VDdiKuu$xZ'
        'kPDE4eddeA?a30&)Gmfdg~1jWGMKerZFC+~_BY-LtJqjbr5vs=#0qgVa*-@fEdcT&L<s5WDO=bCpiEKXDlzPNh7yq-y8_OQby_=AO(m{XEC7TE!JMS=><|1M'
        '6&p>iL)@xt7$G6|XRmwN;U!XTrEb^(x>O53)|)u*0oOR|Zo^)<XmD=UlmbGp@r{4BFyA*bM-P?SsxQP!MZL=6pWNIe;cmOU+xLJz-mNJ;X&9!ND)0PQN%LMP'
        '2W|HReqkK88qrx+@kD3p1}4SWVQf#=2>0qvOB<=@S+MaGSktM433L0l!{nZBAK0gZ>uW6imKWR|aI_s`!&2Brgv3YA=H_+Lwv>-8Jepc1F!GThw;&p`4wPpz'
        '5f6ep^EmQPYjdANcdr8rg;qy;aVQ{xyFhKO)1`EtyP$&hh@6x7(my>F-Bz?yqxwm&YqaKgGV+j$Ym_r{)D9`NEpo+^zH%^QxjI@Atv^WZahEu`?vC{OPUCG2'
        '-xv63Co~YJG$uNWphwLO0gkl0?Y=Os<G9w*0MUddsG8fDtSF#KY?BLss8?SiS;y|*YAVEkUYKgV;rC4oZ~%|V!OzwRzW#+`X<kDWP_J}&{_t9ET)2F9r}Ptp'
        's{C>WV}eQD{BVQ@TScVbnd)V<)~U^h)D4RmpXo-8aB)>9p)}@Pj_-aeRfV>Rw&4Ei$;(aSjyK$KKl`b<5YCiIzcP&P7jkuYrVshme(rqcGL9p<*k^g}2;aHZ'
        'wySg=J+`+Fn)NU3JS)^gn8*&*nRB=sF4RRRxkU5oogPPwx0q~JYvNk;H({F%3PRrrdr6^>=QKpNmVG6v7!Lue4oTo&n`=l~MAC`Q6A6MtR0m-`{5mo8Oc-pl'
        '3fC@Os{x2|Z}In!x<+tfAzA-IftwGDPZX0r9ebDBWE5^5161XLPZW*Hj#nq1ax{luh+)UhP-j2Y9kgn3^oPqqK%GAF{-x!GmY(8=SRXBF=2Bf$&_buD#Nhya'
        '^&hhCbYmKlt!YF(oN;t8Ik1UB*1)7rDmA;Tgt()rlDsLu$2xIN|NVFh6FE6CFxmYbM_=lz!5yv~yw$9?LdqjoYN8@l*tZfW&!5m{g#8~gTDd$4MT%m_r~HUs'
        'ny8BF$d%v3-vj#uX6)18C&8&xZS+^?d4){q1Si&FkF7dIzTWHqpX+qh8))7vs4&D5=ox^0Nu~dzxaLy;m`Q^JM2tQE?iTn@+r-khl9oSY(HV;G1|js*@4${2'
        'CieyO(q|a=35!pm+hU}7@C*^kuy@+fl1s@*jBqI>DB5`>4zkh0RxgF9{W1EgbuM+mg|xR`baP?KA)_7i8FuA_AU}81W^;UQyK=L}y?l@(W?z;TQS{V%ePed`'
        'szdAndV!@bIPY)Q+M@!m7iuTB-YliGw%BihyOH54Rt|j!ukFTVD}L+sdbVE=4|x!^bnxef%nxii4qABn%cSLTX!!2QVa2Q8UEfy{_r^yp_H>qZx~PX&z8u}#'
        'J|vw4saQsxKb$x%#6^@3%8)zz!)bBtEr{)N`T5k-z0HV|OMy1a8Y%{4rvfV>`}sNx<P?4)J~uQt#U2^n9+F}o7oK4{8ky5P0nFWB<!_DrVe60|Zf3?~k9;8H'
        'G2dmeJAdCjc=Xpobkw5OP!WFKu7i^3KjS+zWn)enK_hnz0PQ@d%D$(g0sX&1&5tg1#plVhZ>jcPc())-y;Fv`-D0_8@FDf3j5BfHKDznb0t7aUfI}9!c&<2q'
        'v_nxcr_EFvZM6pmgIq!1CqWP^F}qhxNH=d_n)eG|^LsDe$7cC0_gcX3+xdebR<jXSyxf}`f(q5mO*dIV`+q@@oH_g}eq>}MFl|mlU1B>U^)D;LYVKw{Q&1`t'
        'Y_v9DdLiM-pZeH<{;%W4Iw~QC9eq>rWyP}JhuI)GV)*kEK6;64s)W_0?mm2r02m@P+w%H0qh7WTgOrotxfBU@Z+E6Na6*HUv9`$M0GrX_fU;t?i;T0q;t(6_'
        'k^^CgvG;YgpJAc#s{F&ri%rxBls_}09IsK+q?*MW>(!)-(WPspkL&u`?D!pcdW3$+d*%7QQ7QhNe36=3(&$&(CK&H#2?kqJ4Q^Km20A~l1Ft>UI)B&Q%a`G2'
        'N?F6J*xLFRboQfa#ySvNtB&Ty73sG69sO)sKV^0O^;zpjf|T(uBbODCZ>xZ5cRU(R*|0;(jJ?3C`15T_byZ1${U+)<$Hi}Dh-Dssb=ei!TYzb@T_5Oubo?u*'
        '01KPBx%E0Hik{CgL|uF3T}~A6WNz>-`|>iqjTo_brtT{cI_yUr+*k*tYO9Z0{PiJ2clq6WH+{x0g>Fg)5VZ&TsHIg8p!-_##T@nb@fW)9<qE=KCcv~fvJ%)Y'
        '7r3CxPQ5_8T<ju(;94Z^iY6zFQZ$Z?%TNhbiiY^$nAU3*h0%)E0}llP2*~g)4N%&SzrKicZ>X^FjkGkfjz@lU&X|Hy+u%^MiwA-$`m7gkGH13!eMo~5sl1`0'
        'E~Pdkoi20sx{a<inoj272A#}C@<r_I-CIV$AzwRv)HT@<cUG4rKc3~6S?D^XLSRNxU{9ZhjSd85r4Kh8d-iy&j}HzL4rjY#pU3`PGQQ#!$?^fuWPu>O+B#BA'
        '7UYdfqUY1QWfVWQQJEC@WA+EHP?bg&*1$XRQsqlrisO}H`?mtEmTw@%Ua1#RO|2us=7+)ZQpNULjXC|iIhYN11Gb!2LS->VgHEF9fwd%5kU&2K5hNU3<zJp_'
        'Uka@c@-8ww0{c&%8Ro4xD<RW78$srL=XW)8y7&*9YUkc0I&>ij|E!lM*sSl_vPbCVt}P>Lz}9?4&qw0+X)8WDqSUQam+VN_>*}{rDUPY4m;csi`i6UWQh+WF'
        'ZKHD(p*t*KC;GlDIN17H>iIF7(aRRdnks|rJ8g}_yx1va$pHZ;{6pZfx1Gew%bKA4zwS<E=d+Gx!4}<_tMq2DCp+5cOwazmgg3eJgU^Q4lKt0)@yBXbz8kVH'
        '`+Nx|@WujqZzti_Izve=Jj-Kgkk=QoYf9qtW!pHZ6w7Lnn}(mW)NXoo@JzlC2!w^B&#=00va06Hy}vNRUFT}shf=zNFoo%DZ|Vh__H8xgMoA6_sE}Al;}(mr'
        'Hi^m1md-p9P94nZR7Xn#tOVnHG*kO```B15`T0y|eWM&=iT7|-08sPun<lkTsPUkB%dz^qu1684d=!VUKP4;Tq0(Sw?gWLIl_4>upR(ILbwfF5T+VZR4v!N<'
        '&1}c5{(LEmXPjXZ%$nC<NV=Uj5&x`A;Za=a+D*aq^K<ago$=oEN{1NZ&-MK;H5fwkF~TYVO-MxRd`op8*3A)BS?U*ckcdP~Pd0IkQx1Dv6U)=iP)L&t*e6|)'
        'spE?&Zv$x3c4(xl)|}2li?YO>`rw25*Ch|e_L(gPW_h$gg;egg3`<qBvq?@!98{o|VPS0ND#CO?;!;~QG$l|ng?glaElDq+GlAT_`x#&#ciqE!GP~=Exdli4'
        '4D(fUD56$aV=FeqOHuF2naH<Z+&>k%zWuZs_1m+K_cH0Tf_FYiL64GWb2B60H+i?6KAsC!kf>3}s_hXG<lANwWxWLn$jy8}v2o=$`I)>o>XLoif`fcr>jbdh'
        'zmfoFOh<Ae<!rH@NS!$oBr8(NBN2C|<dHC|C}@{&X{p=A(6P%iN=%e*9wg6ZDeeRRK=*>H+A6NE5V1lAokqFZ-0(39$sTen*=2Y3BgRNYzfbl+92O?V*qEO|'
        'DpnU_6#$h>AQlDVn~YYqGdW1(^$K4M5^m(h*_7APbNYxc=@2N%HvAone3@+AA#IG%bfAl@z-Mi4t&i8lS#Qn)`>-m8rQbC<q?360gztz+_jMIx_=QD<?XLV('
        'kdSA{vZg#@^6}~GE*9e#J_wPE7WS&_Med&I#7g)rMg(w3F9}GSGBzaiATf-}jmh5C!SsGiFExa<bWIB?Y>N!9dkR10f@Wwu9lqNxsEN@1E2d8fJ0(ed^Arx@'
        'f@Wz9=Cved^cARX_;pYBtrmB?=pLORb*((aZAWjAo`3V?#K<Ui_`h<@?`3Z;N)gjKtBQSbH5cH-E4OH}1kxLJW#kvGKS~#K?{{J3U)yEZro4x4r&bTSn)KtJ'
        'yh+KHuDJH;ql40&TZTCX%obysZ`~!``Xo~?JuVw!9Ig=k<f&>B3+4Qfs4Dm|$uHkysKZbHw!v+oj9ed++LQai582_a3KCk@%mo#B`DJp_VK<rO+@uU<19Elt'
        'qp)XG!RFgDDiw;I+vAS1=16FRqC^uWZuxibk_`(V26|0sT|Z^J1m>}{Z;floDn3y$;g*|bGuH<zyTws3qc_nYUr%oaJxl}6@XY*D-hEL9nJ7u`ylZzRTpx7Y'
        'YrNM!cv;3dDS`a3t$a+*ImvBqlzJJ;a5WOF@<qOt&n>wjEjDW^w|ly{mkko0em70ZD?c_%YsvkEu2|NEVHchY4ugOdRYxvI8#hzOk5Vq{lFwDcvyzb|saJko'
        'v{N>}Xw7aUBVJnZmPj4rP))xSo}R)qdYL{2){JC{i@0-2gY<ssr+B?WF&egUDn!wcqKTItr{B*MPxz@szxvC(NYM&Ko#wA<=Gmg&OlgR-#Dh`4${v2cyJ+RW'
        'Y>7nH@;+D}k4AGk>o+5V7fQhAE#e7W1H|LV(Oze38Gq-3+{u1?j!bXxwqg(8Pc`9Qv!QjB^jplog16h2lAoO|+rqRb&M&NOH8Xqxenco<TQzv7i38EK8b8;a'
        'ux5~|(b15nPiqot?gD=u|Fh|lOexKVw#M*gh}y!cBYDl}p*)f|hdfvsWVUFdH+X>_;Ch4cPt7FPonX0<5%=<<0q?!g+MCAqrSd|(8p&l{ayyQkMFhZm?@0Nw'
        'k#n)b4XrtM9?5I3%+3$W)pLEY*!bN#B(qb_ylRh+yfmL`<qN`16kRp&o_t2JCmcU6R$bQ(tKK|&|LWIs$g<xsqsWsDiFQ606l8-&dV{S<%)94LKY>oPD$=Bz'
        'bTcl0-6#oltA%s(@kcsg<@22rSrwsrVbz?~rbYArT>PEST>tF7;BPPqrPdsQ{69{!<9+~sM8xpG9*VwSzy63mXm{H1aol7kJ&mF~n4A0BD~YHk&)qK>Tei#a'
        'GH>x&hjZK(^42I<T~n&MbzR!w!`|mlAMezio5&1;PnNvPg7rjLN{wBx&hXMTC6_`ncK~V=j`MdE&*d<vP5pIDAvKG9c<M`klI{)ox6#=w_-{ibbzNNj{=&%H'
        ';_FRxA^XwgS<RyKF@*eCBq>rn|3BLL0__k=V*vnYv@?K=>~Q_^0s!ED{)#4;'
    ),
    'solutions/I006/06_medium_03.json': (
        'c-rk<%dX_eaor2hKQwC915DpxzB9cTK)~Gyu;GT`om(JSMb_<->Q-@BtbPez*xp$10|vAe1lwA8W7zOou>CWd$7eYCCNoY}vuAoNFFX>aXAUDH<3t1_BUxn5'
        '&wu!XCr>t)I;*dj%^y73{PFWY{qZ0D=npraw)lDb(_&X2UKQ!9?07A_fVAR{yV+l=lf0adUaCGkHbTjr*0#f|^R+G-&41SX>ysxx@BZ*tUKKA7yJIW<=?K=<'
        'p=2H!#XNR8=W`7`niu7{PQBq({q)Q}*?hXV`down3xLC^E~?$j?DSBihttzD|70^=|H({t(~u(bCwIw0p9leI?h>~Yk?hXS<{19*&zJQ1D*AKty^EioMd*Ti'
        '9sr%kic|jdEI*8_u=36>l$j*CQ)~%2dnXv;*Zspl6J-GV9x_0MK<JO>^7~B*O>=}eO)z$+bdV<ee>F|Q8{<B_b?!q?-ph}eSt`gZ$?V<IA(Gx(QUo%F`q65I'
        '{n)2t^G9c(_h)vx?28K4sjB$mT3qTNOW&4F-fr^hT&7u_&ip+22A8;ZLzNU-3<lDB<L0d8VfV9iU!5P{JMV1p>kpilf0ucak2>#KFSBp&W$}B7t@u7;J4^5~'
        'yIcydr}9eo=hazW9rAHa7lzG?S8M0B9Ih@`J6{lvzG<l5j+dL8`h!A0pIRpK0uam`6jd^Hw^DsjC_Z5B`87hix%~c#<+qu5S?(z5_WJwhR*_iSd3_D$*0)JF'
        'rI{vR)^(9twYyB~R=9#c`~10h^7K{m$t(+jjPf#UA@iJjSW;Mcm=TT7m4`W%X3svS9RM9IBVtQ!VBvlC`8``H$H}z!-nx51hTnUN_tYWxp5i@q$i4T|Vy&jr'
        'NGj3kXau@c+H8IDq}%iLl;7A8JRZvQAuHS6K$kB*l)J;_a6Zjb;7yvOEKNM}Y|5)1WdP++mP1+5%CZn-Gn;x)Lah>NRjn)mSvVDgwlZid>usedl9f<aQevz('
        '_8CE`S`Nd&VHh|xmqT-TZ!Q6e!#K2-_tq{z(HqM`5J;jZ2p9!{OcgK<1hiE^&r0Z72|X*Jxe}TyVH6~cf`s-;Xs?3yDrm2Q_Nv}qwgd$f6;Q2&vJ&183?xH~'
        'GMaZRlI08r8A=N*EeC0e0$;F*kCA4^Q%yCuD6Kj?HNYDU3Kd&aAR3r~`5YE@ST#$qxW}oy?#-qslC{(wy0@7vL5CzAWv8*Z8e41nfKU|4S}1Fwtb?)+%0i0`'
        'w%9_8EwtFeSXdYfi#%+h!4?~A2ZI-pb13B<G}l3M9W>XW)NwEt4x8%+bC+qIz*{td274G;+`>@WLe&-vJFMEFyMqaIdoY314fIoH5Dr5saHIuxw7`xQpuQzo'
        'y2C@|MV--3p#za9UCTO@Q3V2N#Rib3q5~NP6_TV&bp5gbOLT_@rZylCP3=IWRY0u*X_Zh^LbVFYD&T?|xU~k;*MJj|yQWF#&<0{5)cLY`gkgtGj5dj$3$Xr4'
        '!)#RNR>9N~93)jT>QZ{9t8=kfs1p6CIoA1CswKvT&A%G8TV*DR&eM9Ksq^y^)6_9trJ6r}^<Y=0Ou$FX1)5QA>6)%y5s(cJMJCW8$*xqHB~3P)v@guTu)Z$O'
        '9}YKY7v1*9mj&9ovU%1%L;IM{e(vbdR(AHNx<R`@w!eBzuCaU}(Tr=KLl0<4Q?jHfS>lwGiJVK2L7b|7Up|%~A4|GNE@=@f-<ypkt!E`j#*!vuiITC5B%_%N'
        'w4=C_3z3-$OQ!;PS<<Ga#93))x)}&9%E=PuWC?S!ggIHloGfEGsTUF?Cr_YGo<N~I4V97ySR2s=#(}=h;^kPfik_}C`A$PI)B)CdV1X$hM;^_bhVrKajOsIh'
        'hXH&o&}RW(2lP4Q=L9IEZSrX>Z#)Dk7si3J`#h3MPyjP&pI2wsE;XCq9OfVk!PivoHI;gYAWk7cA-S~dU8<Hq)v0cO!bpa{_*71-cAohocMk~)NeZdpdHLqr'
        '^&#<gqV7n=dxW~9IA7fAcIq1|f883Qmt!<p(CgIPT+i#&l0~{s-Oc6L^G!&NgHD()VDIxnNxe|M&kH5>LJ7Q3VlT|q5HFO_3wA-6c;Rw*7$0xXbPaG@9~8fH'
        'V@?XcbS<U&n^xXQHwsDrzfg*yDFmKbVClZ2=UPYHJBY#23eTmGG+RZBVOk8+Vwe_NM~h)v4AWwm7RRCHt3u5&EskmNb+kC9#W5|8X$eeAtfD1Wg<9ZHi*+mo'
        'W+^aBfmuq-Qm$etSFx0srNoh!IPwy+l9-jktkf!2Y85MmSt-m)VODBgq*dfL9UhQBTh#gS5*}jUtvx&`XU;8HYa58!ev3vG*vN!k_s6WglX6sS4Uxj5`<_rL'
        'eJAN9Fh*mBdKEz(<EJq_y@s8}<aCsqj!-kvcpDsU6Qg4=9kYgx!E{WNj)~B*Q92gWu{gALRcP%RZWeR1QEoQE%|*F6%*|nLZWT8di?hRVc2Pbq!e@Na4{A*k'
        'sWnNY)+Fm{O%km&Nu<^!t7=UGV_ZgB)^d6$Bi`2ca{Yt!cy~X_;rT^m{{8{GpjZ0kBfd8n<?xLCBWjJVpb=~(M;778A{<$iBU{OlML4o3M;778BYD7A<^hjz'
        '<WY`%B}X3N$fF#2grkUX6e~H3m3bf{c_3CY77@lG%2-4g%Lrq+lCfOLSVkDjNLI*bR>&wv8R4iR9MwvWY9&V%;iw`URg|MznFlI%cSl>`GS&l^u_m~jx?st<'
        '1Q+`^8l-^NB2)E0Oh+G~OmYzg!|(CoGnO*i1DBB|xE#A+L{P{1=?Fc&j-8H>(>J*37&Q}*xQPVZ#F?20GqaAFi7+!an3)(e8)s%C%xomi_C}oTI%+mT&EBA9'
        'W7J%nnu}0#5o+!RH5U)Giv-%;pyOh6;@xl=Ylq8NKU_`?F)TaDjk1%(%1*Mf?4VwFdNrAaXj{b95+%Q{T&6dZ1C*`~V{;ow_N#&l(N-&8q6*5=6>@A|MF=*M'
        'Y6*()_od6&qnaf+EMOrT{J?aXI#Cg#!7po<>8)fIqKqg&?dI5P29n6FsHvPfN)@6kbPH-Fr#@0GQBK_|V6u!2q6|@*0%J2MLzM6ux<D0zRO`_2nGhr%7+O0W'
        'f+PiomX3uWiIqZzPJP@G1%{#)ZS2o<2og#|U&ca^Mv8$KfG^XF$Uz1UF934_qa0x9Hke*S7C{vI*GC8n9D!t~_mG$O{n%q_0@E6Uddu01$RdC()@*4}99zkR'
        'pv2F!u2EB*M0@BKRS42#8=FKHqQn(LbErZP%s*Jm2u%Di_J1ZsiQcjAGa*VmHuifgM9JbX^>&89<c=SEIu@cd(JTtX`2KN#Iwb0-yDauC?9`?<&4eh;gz^1j'
        '7NQJjuu!iBH-*FQ9ec6h=1ic2r&o|g00S3KZy@Ucwpg{rhB&C&p*w?tLOi~K93&<K>-+cuvJQd@^p5Wz^T3}#uLCc<TxM?{YYK-MSHlOX_1Hfy-Y0Ew@JeZq'
        'GoVF4-Sl137N)P0_At^+-y-c{D$F8AkKeh4EE%+WeC)|hcmY~I^p!w8G=BW%EtDS{%#Z+&L}~o?jShgWpMI$~^aAzg*l%*B$OS4cV1|u9&6^O%!4gxj0vtMD'
        'OwJE*=zB5weu0nQ#RckR#PdTR8nTk`{usZGBidn@#)ec8nCc$Ckkb@LmJf|-7*ho;A3v1S6bF`%PY#(PIJ#dMgZJOqO41u7euprel98Nbu{4P00mIIZdLPN7'
        'ujd9BN*gRaG=V&cyj|Rhfp_1B3vf0UlXqAiz5701p(8Y;qgS!f5i%Nb(Ge;dGSM+28uKtPh(oh`lZJ`V7}{Slcp>8=W8I3e5sFiTd}H+3FNdQo%-ivsJt`gx'
        '^+L!2?^+l+3tn^|U@GlmG#sSiVl><u8sO``9z`=j8V=K#x@&UdCAf|xF(y-!eTxeE>TiJIYz|9D?mYpE0%&<_+;`Vg<9$1?hL81VTEfX(bb!MHX5Rw>N7Eq>'
        '^jn7q`l-VMZL1#W7dH>|JBJ6lqCe1v_aOy#Nh&3&l%i6KN@*&ksg$8ohDuo~WvP^-QVw_(IG-W!BliRUGY|j<BEUchXl~@kJ~>!`F@iB5$ABCMavaDBASZyF'
        '1acC{DIlkSoCb0l$QdAKfSd(#7RWgu=a8RKKp2b&3<-(}LqTCEDh!2%?(}nzHXv(2(tw-+DFZSFBn-$GkS-uwK(c^b0jUBq1tbc{6Obk#OF)u<96>39G6W?E'
        '$`6ztC_7Mc%yMIPT+*xTc*wK*a6Zk>J!(&6YtB!qt7|bR*qtBCV^J6B{#>QIb6(`>qyPIc5UYzfY4OGN;1w6AU6Gd6`BkfHpB*owRPm-Pc6E!-j@-<uL$*D('
        '2QeBuJLBtkI2Bpd*lyVDc&{(6SzdYDcgu6`9*R>@Wyd9WIX7B^6VEogm&NX9zjrJ0^J8{6rL8f|b;d+8dHr;$D}T98n?v}#<FBXsvd-X6?^0pNBQT{tAHCH+'
        'Zq4Q5S)%4gfi*|;MFk$SH|eXx`8ecKbMTf-jAooWD=e3)c*e$~y!P4Q=o6@=+;N&Ys=a!xx&t|XGJeW+x?IchTy<G9;g3cA^4vh1s%UcbS~rSEw_Vcgl&765'
        'E}L2AS4Hh1FT1^7{GS&uc+C&>`)-4V=PW3F?A9}%PAx8~>Rc@s`Oy^Uf$+HECyO&y(V36a`FO|TVM!!@E^BZu?Bd^+2gEXV^C;L4wQgP^;^r~FJY02Yk@yxC'
        'v5)C5wfMKCt@68jk9}P41*g(3?OPIaD;(YZ!<ew;%eR-qE<2{f@w!vd66A!+Ti>Pn%eOua^_LYn{PE@&oc{XFuQmPk@XJgOg&$rvR)^nJdJKM%8Wh^HsCI>~'
        '0{Q>@hWMsmmDB3{`Z8Ol`no+UzI{vL%Whg-=MBu^<d=c;@-pM9F?Hju7cA#{qxRP2YR{P4=VHeN-|l5ornfd@dzJ5uwKCbNj0whtblZY8a(XlGZYH(NCQ5Lg'
        'GnKhyZ;TSVZDZ}eVEK;iS)x>-b7}qhE4ayQu}|1;uXT}avs}CJ=<4o(`f8@x31|4$nWT_B5xLvtY;Q6@j=5x;C6X(}Br|!w=Wfqjo(Q(Jo{QXN+hl7d%~kR0'
        'P`sXL=1L@1<~Fn3xkMF4vR$_4#ujX=^W9!;rOQm#SeyHc!f>whEH{N=eCx+-rp_cUCcRVke)S)J`OUxl=6ApS&Da0<7cX9X^WXpQ%|HF^*MI--U;gu7y?F8E'
        'fBy2zU;N$IzxeB~e)X>}UOZ0{X*~FEzy95S{Y^LQ#fwCxy*H|&%nntN-<5Aarc1uNiL(rx+UMTNo!l2b%aX$Gd>U*u=VI^EC}&(6u633ekry(tX6s#?6iFs`'
        'swk{5%oy&t*#!4OmS<(XNR6b(5|{6p-0#fRIjIZhlgX#zez#}dM|;KhHY@U7qO22*J(-m%S1$LtZPY9^eAne`PuGMkrufbz#@nUQe>^-M{LSc_vr~R)k4H#m'
        'CnHrw)}rItG$)^~=hBZnylWks`t3$`%8qY+i=7s4iruyEv*umd{(AJQOwqJvK6SE(BJC2tVKa~RXN&65iQfJ6;`M=syX#J27g!v#(xWq0$({8zSu)+!G|qgA'
        'j!$#0)p>j9HcL~J4|}*_L$$g8(Vsj&%n!2f|0@{n#%pmHbyq!FpNx(4d{u`#yrF*p)cQ;7c6-C|;A{4Ly)4@Ky=NnHbN_X77j|PWhIV9O3l`fW{-3t@#%^+q'
        '?fdqW>j>igWqg+j&5dm+Xa9|eTl>!8#`%!lXFulV9&{!X?!)>^k^Sgk(1-3ysdJ{SV*DiQAuCS49KAf(Q@Q*4x4-=A*T4Gg$4R0;8~UlTIz0MjJV{tv^6nnq'
        'ZDO5!S4zh;dCbc4aC%66!945_W65Z{vLF7y|Nnmgp=}Wv'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-jF~5vuMViwFo7u;FR~|8R0?ZDDL*FfcJLYIARH0F<5GiXBH1gzp#j9gME+p|bwVud*yc%ZOQnR~+P#ZPxhRcf_n@WkeEr+P*O+zRa$Us_H&5=XC$^=GS*0'
        'e|q<?pWpxT=Er~h@#d!wkMDnf^W%5r`|sX-c=w<8FaP=G_qXM(y)AEE{@1VXe*X0N|NT%N%Aeo=B{!0rl2?#dUA>W9R_`EhzPfq!AhjzFwI`^%KJrC!dE^`9'
        '!&e9OA+?Ednzz)llWs<OdF)m}-;(-`^tyfreRAq;kX{*U6XYW)zeukS-+Nor6?I6jmsA0La{8;0Ue~Xn?{aR|MshVdYX^C9_Uj<MGPinj8=ibTnniM1eS<t%'
        'S@n=!p88fmuTOn5lI!vn^vStzjr6*{_qJy<zYWss`V;io)nt)g*WaK|R#rQt*O#jT`sDm~BfYNg{T<o)?~U}jeg}PW{`(-k+8X)<d2;&uBE3HR4f^D|(huon'
        '{ejnA)0@vQ)~nrT;Kpo;zoRjrN6>LQ%sLDPbO&6**a7v6^=b|c^f(>CVL*;xg3I;olp~nNdNqPsQNQFYnvL~(03Cs?PthC<$UEnW`ja$R4Co<j1gs=2PC&>W'
        '%lkah2GSepb^QwZEvM0HBv-R&b&wxjeUMx^ye7!A)4vu2`s{dz7cMf=AJXg3Uj_8Z8rVj9UB7}pSpvI}Uf1uS&m7o;0o}oSyfX*(BE7D^L7%LzeMm3sp8|Tl'
        '0*;Yfm#?7D3^<JewStd#_#~H^Gf1wFe}X<a{b!M0*WaMm+uJ!L*B`P=0U$g7R*VUm6BM`-m&5`qje%qo9f_5VVla{Pm`Lno7>j|V#YW;}!#GUHOv~_cY)y~C'
        'i~&6g!#&${o@mw>kTVLBtxX;Hm<AKcC~#rtJr)z%3$i=!aRMYs8NYS>{qwsd$}yL7z3P(&6@V-!by3$VAkUM_x<2cZ`Q);$SA8;q34qRv%*9==dO2TR-t}2O'
        'lKO}AdH^o)dj9wOG%IzH*DD|`aFN$%ebpAY$m>;~jGzOMhT($%J%S1PEDd+5*DH_=VFQo_;x6}k1>`j9u#%s(2i;IEPf!Pov+51yy85^NetKK<0&t1fXSF^r'
        ')2U(Z_w`Wr`Tsw2mFd|9tn1VY_1aDk%b?jn{Q*7IALZ-8jp+~0C1Ia%Ni_QVje*>>ygE6ohmIq0DcC1m4bALfjISfvV|m!y4=ZERp$(9mmiq~i++L0aYFE75'
        'egGG|<#1=Yz{2L)1FY+HXnIZWINV_ddIP;53wb`h=O?Y-K=0}=Z@T%hPwzQ?un3wB1pH`v17{{Id|3Id+r#$2LcmYrUJ>x#8?N`=5jY6=4toHwyyJKWxXylP'
        'e@(AlJ!}ZOZhKO<Z~ebz+pr7EZrL{Mva(yU4foPLJOI|Mrc>8s7z@-__F$Kw-O@eS1!%YAyAkH%vs-rC>B6(y#T|Hi=aW0o-9W83;O(tXHsC!#oov9{yPa&n'
        'Fzf}a?^RECG&J_!C!hEC0d=w$A8)?S)$ACk)lR(qIF9$;l4XAy%9DNgz{*ee;WH3O_Tl5FK)w&3g+Q_oAMbUx55oyK2<v^gy4dYQc0XKQ=Jp}GA+9cQ`#^WZ'
        '73B@(ezl{#dwETceW2Xr!AvjLpY^K?**<(qHr(nGwhwgEOG7;<_p=DUAq1`tUEK`j@*6(}uFj--L%BY7aCK={ZJ=Dv83R{$a_kG`a?TjIdXi&5D3^1lf~&ZF'
        ';=xxVz4W!>YE71FZKRjZR&dsIc2nyhz2E;)58ft;a;=N>`uw|G<=rRP`e%c^)um^j^``YMJo_!H?vk_L(%Rp8``=XEoVq6J?$j+&52x<(tBBKShtz)S=0_Oe'
        'dbumH^5viE@A<0>%s%?z_Ck%0Q#Y-4S=mQF+(2zkJ^ZZ#-0oDDlzoEWOU6yrrDiW^z5kO)^%2@L7*0bPUfu8itWbTR_UzBcq)yALr@Wi5K0$kayY5a?st?ni'
        '-)?z>U44A^{Px_PT~r^Xy;xl29dLD7+D%Uh_~=_*uy(sPCtR*}%jSfO)o$13gv;1&*_?10+bx|FE@HbSa{`X*cr=+4E?~RqIpJ^etIOJM`J8ZB+b=&o@sC32'
        ';95ZVJD*V>&et8ay?lK21v(YLi+z9S=PTb|{`Cb$P(XiCd=imd|6K_8h0r}V5%|}em*Y^g*Tr&QD#)HLmwP32W>Q@k_l3|saE91LyH*Pd=$4&`#I7|0Lid<N'
        'T(oPgpn~qXiOB3a0il1jfK#Go3wm2XTv^b&Qh~&--2y@ns}ph2u04VZy5}S!v1_k@&^>TUwA8K>5LfIvg$i6-(8q!Ta+IeManZfgf(p84Cn9n0jDXNRaEA2E'
        'y|V)1l6#v9Ty*aQ1=J{8DMaY?-HHW-?oo*tNskr~x(CjPk+{{$2#5=AwKA!|CAV5xK><C=O+@C_2?*K43K7@Vb2AGn=$>>RLchlNfo|HHwTRM<IwLFjZQh6w'
        'AE=$<jGo(9m|S7wA1A5piXc6>%?Kosw)aEtUypQyaVIJud)C4T=97KQ2fuWxg_Q1ub7W@D)fNy}jH{grq`uV=FnVB<h)b^374W*_CgKjyP6Ww54JXICV^uc`'
        'Al;@Ck=oQ+!00ZWh)XuL5%9X>BqFz|tq9V6a60UJY&roX+w?+2vVgk<#FYiyD;2opS#JTa2ib|pJ?kTabRV1>=MK;M3LxEP6Onm#0^*8iqfmi#H4h6IIj~WQ'
        '$bA|uf^;9c;V5?)HAY0~Mw5}ms<9&El2@B6<Yt`+l7pLtkxL7CT2w&ygc)*6<I{%m=`DD!j?Us62B^2-SvxwCZy2H8(hRj>hI&gw)P^DIjZ@Sg8bO;O{BWWF'
        '4A3x0y`@QN!zA^_QR)wqAd4W~hh~gj^=`GOgznlINxWMlLK5%RWay%IYegmW=r$v{cPD~mpG|Wl%U0XA2)VS{cjXd^ce_PM;@$2HUG#2`sDwVJlabWBy&_2W'
        'p*hl0?@okV^6nHaadEXDi%Q6`p32BYCr^t?=&qfS)X6g<NcW)`lZCGBtO&X0<mM7rojg$qHP&7VBYN%kViBU(elL}w%)4G%1nKe69LXZsUPgpm@vfK2C9Zkb'
        '%Zf_qv2I2(?@ojy-dSPj+G_7+Q3*LZ<NKI9;@EC2#B{43F#2Olw-GY%z53dTn*oQ93+e2^3Nbyb9WeM)diiCKZYL}u+tv~=^gIRnqDZe6bGjMLk}QzzwM9s3'
        'T<whIzSR*?dPtLzYp&H5RnSd0BlmcALQJ-5G(YYLWP7uS(v2!3xnr$Gly1}+x#n0KQ3c&}GIEDwZH1U_MU!LS<JgHP*{ByrlGWTTLekaTD`VFz>n*CFhu0ao'
        '!?Hd?Ot+%haYr=U`-&*tXfu*ob|NITY!t@w<vc8+<d8;X<PMug3o+e_?>z2EX8RZ+rd!Q`Nt_xhWOA!^z}?~12{AdWSpw$TN}d*$&~4ou2_AG#Pa|yv_}lJ*'
        'KnFnoUZwlMHF(-N0TY1avxCoCIcTN&8}#^@fku1?@FS@B#MT19NILj9HO*4H&r&%^ZK!XgclGIbI_R7H%~SW0Dd(jN^%L~;u?>Mmfcnu>_rYk8ic*6^fcnK;'
        '_laom_;Z|fJ`WATP&^`^ex}i9_t7Wko>aesK3fJp<4gn2?gP#s-J}MK0QI}V?vu?l*6cpk3^GkTARl6Kf{6#@6U*R1=r}2SUKxayIIn#=89WP}4ygk$vJQg)'
        '>9P+cIgzAux=5dlU;_Xq;NIfHMot<lKF+#;zRBN@4j(ge#@JC`K|l24vVFM7$znsjcX%WQ3?C~-nIZxc0BykViD4QS4j&hCR!9aM(o2JVOvo7_J+ItIFIVv}'
        'yc%au`?kh_^w@B(rssXrpa&DlC?@WX$t7+0>@RvOI*kL@GWNi^XNLj(@OU&k>rjmWxgm`Tc60iRGqyG+^e8$4`UBCZg8^+tok;9#6pIP@kovk2ILRmu19DyX'
        '$S%xtaTGqUi=tfg+sAdB<KhPEgSy}m={N;_Oc%trcw&7jmnOHvM{*q7(g+sm^%>frCl_c0hY2~Cd;%9Fvv?Kq`5T9_I0hfQ1&J&*XavZ)>O;05iKQVA0@R1L'
        ';iI)Eb)_LJCgi=057mOSmBw%g(3`6d(>P|uLHigjcwRaI6@X+d`1FjkR2;ES&Y~cdh{1$h&OR{<0#x+b$7R7&)6r+2lLe1Wr!gD?OdgVt$AZL^03$$O;2;S*'
        '`Er0Lj8jsYt&oKU87ZD9NW+4Mr_(ql63LQ)JS=#2I$jeY5eqU=8pdHlpDM`2I1I&MKqi((pJU;5+L8|vt1%$A@P%7=@+_UP1_LG!Y2sdxjbSk$uX78Rb~=W`'
        'fb?OL)7c=l1%!V8k@NaF{qphf>DV*p-1IEr;RCW~PP*xF!ox>o&*@i-htJ5K)3AH^jO>}y?ncB$B6*bX@HyFY`W52gbFya+yeARHgl++bTW-c_j2M0O37C#d'
        ';>Q^bz(%-;naE_0oW(>sl#NVk%3&huG7DJGK{y#Ri!r0u;w%-BmbYol$fYt%M}mIayNDUg$k&FIi2z2jb<j{2Gr9?wpJn5-90vS#ghp-!k!(p$Ge-26{H9ez'
        'lEpHuF_AUth$L%e+F&AU0><-;LwP8Rkz}RVMg;$8!A2fN<m{>iftHP=8Y6l!)`|oM=hUMyp~nHX^Q%P3_c|C!9H|o#bcEJ>U5x0FYy?_5lEa90q!lD^dn8Mm'
        'F(L=j=sKT->9e(f$Szxrc6!UNTWti89?hg(H5<(eh-71FwB#+_S=tF0IhIcDTe@1h1&r>3{--Y<?JXd5k50r&dW?X82&ESBtn%3>Rmk2RG5ZP_J+e*2NxPhY'
        'kzGb1B7J+r92P;k56p$^8`N_&1}?cYIu=Mx8iNr%s);~q(O8V=9vgu>3_1a$Uw{kqU}Z~n8Uyg1J!#LZ$fx$q#)xj|@s4<E)*Osn={OP3t(z-guJnZI!nuCX'
        '^DrZ4%PI)0w8=7Nk_GMgioE^{<XnvbJ*tjC^7@9kMnLEuFeT0%_N>K>Zn6=$!=A&;6?=9;UcbX*Zeu`>3Uk7f+Jix1`d#UXIbrZu06uk?6sF&ko){GdZ&3}}'
        'tN^-X(WU~KM<*cU$S^+SzYP#!0ik=)y+o3G&(i`z_n?bK+G7O7g^e4N#Nbt{JSQ+r-1)$0Z@8z;2_X5p^}_QY@3V?Uly3CxWOz#6?y_8t_>{cdWw{LTDT&>d'
        'OAnut_i8N{9X=&*c3Cbod`c38<r2fEB=%k|E__NJnz&q2_>{ayYq^l{DG3agc`rv&yMbEQ_Fm4U_5ii6?Y&${?FDLG+k3f_+6UCKcJ*HBje1oBwXW^GOfJ={'
        'Hk9k?uriaSSqI8>b?>Joi?c42>+0Uo<hruzLAk8%g1yI|aYHne8_G?}tCw3+y`fxJ?_OS$>I3Dv`t<UaR9`69)wh@Tr20X*tlq&@{k`+m4duEzxH^;S4duEz'
        'xVn<+1Le9pxVn?-3+1{xxO$T62j#N*09P$ptiwpJ>*H!omg{Jw*Y&~K<aJkT4ASfR;H@P~b}Z8C`p(^Kt8}5-W42SeK<zQxC|#QNnC+7;JA2HwNf(<vX1k<I'
        '$sV&!(gkFX*&gZgu*YnRbV=A_wnI+uWwJre18P}&c`uXgaT%y}ZSQ5WIj#n3UE6z^Y>jJxTG#eoCL7~gpw_j$m)W+s4$5Wq4J$KQn%hvWt9w7QEpa!L>+0Uo'
        'Y(v}w<y8HjfByY%{{sL3|NjF3D;$p+X`285K+D#Z'
    ),
    'solutions/I007/07_medium_04.json': (
        'c-rk<O|K)lb=@2Ae`vf_4>0dd@vBH?F@S-$F_0jQAiK07lvE|PY(1%_RO&AyizJ&Ev4a5K8b%T?vI!DoZ6x_Ko{ygqs=mp4SgOwSV6sSKFx~IgA$iZ`sauy+'
        'iSOq>{K2zlcjr2*FXy{IdUp4xFaG?;fAXV0zWcPXpVmJuHue5>v3i{yE`<X~!ylMzubxi_cctDxT`wdLoTsh5I$i4G+S^}Te|+}r=j~ta%Io6QesgHxpAN>l'
        '+Lz3k2AH!QPx-Wm&YBnHsa`o}tNQtgeRB7ycl8Ai4J<J1k9ARPUS-E!vDzP>pZF(t<Mp3Ruy<EdWc=hI@%j^?A>|JV_biO34~d!#(*N@>eg1qA|Ed2j#?Mb8'
        'jKQM{3~k7YWB&XkKa4F`{6VvTFbRQ990>7i|IyP#5@6qf1Vm_%p+SAOnn*)~4GoMFi;V^GI}%BFqdbN;%3~PENBI$TB|=?s?d}ron_NtIs6O@}tZ!ocLHP}Z'
        'YnbX8MPC1Ey>vm%j^}Mr!CX}pUtEfF9SHSZd6n*6UY*KSR<9<(9s`8a-1|OLGG&IGK<|&)VaxsIXRB>>db&CAr16`6V9wc~v$=u!_rsTeUwqZK894d411}9U'
        '1A+F2oyfe*&ga5)RJmTar^Q;Y_IWXOZ64To?=|tcl>Jrzx#x1j!IccvyP<J&FMp5#ys@R19fGmFhcF$w$t<^r7O|ndloQgP9lA|dw}+Ooh<m9m7~0Mc-K512'
        '(%*DwX1w10k^RRPVC^nb31)2-nN^$f_z(*p=J%h!;Lo1FPCl9F5MYGEFc0&BJ2N9qUkGQG6fK=uQ8T;$oE8JLQx$>vy@99j{pXK-Ax@EDADwrPl=-7${>Z4='
        'F@L1YA02b=!A%j0B3ehTfL2R)Yp0&o`gA$w!GhpvU#@mp*{lXyjkxLC?9cntaXRg9SILU45@)#|wbWS|u<{1WLL-}u(-}pBBt}M?OE|uS<12_&0LwaGsTE-b'
        '#0rR&5Gx^8K`io@ck{qPBZ)1C-tx}dz$hV9LI)JYB4-5@jew#Na3Tbp2+{dVj6^n~^EL^Mv{TtRON<DLe3j5w38z6q(MaU2?7a1ODdem|GEkkb#0ZecQw2R$'
        'P%)~Tf<VU%NVc&8Au<Nl#js>pL|=H)AX;Ly>e19nCWG-+O0kU<-0Xa%Ay~tX4ay8xGwj)7w8dzafO%=mWMb0J>3d>jz-lPLv~!vHMhknju-DFAV5Vq|W<+-r'
        '!h9nNv4#=W&|eMx)!1K+{WYDx)Jmqpz^O2BDop1vF_JJC?5@G?TIjBYg169L3;nflGAx`7i#@hbzs`nk(F6t9S&_$$nIW^mXoJxfqa&IZSn~oaPGH3eC=G}<'
        '7;SqrwbHDW^k85PqFvM(EofR}=)~2^5tKtHCD&Sk0}?_d>{dZ6c|zB(3Q+sBRsiJ?$`O=ILu+K9y@b6=h*e=^TO$ZT4d$Q*p4Om8g1fAekk8e`LQ@;d>8?d%'
        'B)B$^BCs)HYonM3Hb!i12yI|v#MXt62S!GXDHyp;Ld~X2V*5YRjsT6iZ?jReUy=^3QZWMByfob#XpF4i>M-M2lc=`&iA%3lo1L0nig7F<)5&BcUFiLJOS<8F'
        'Yj?{xAGLVqCScdi^)U{XO(?N;f}2k|MhG|BgEVouZd#9!bn0q5`^_gI({VgR<MwrDdgR+*FR5rtD%x@)TGsWTZOYOqfVAoO*@t1&pbe*O1oeh$xuk2R5=gnE'
        'OOO%?xunn2@|KQETKSf@R9w<xvb?3?l2$$CO$C>|g1L<cpP^Zvh*=KJln0oXbqQsyjZJ*WtgK5YYv+jY5LDJKf`hY1kdKcbAs_pU%mW+6kw^CNLN$E6P!S(5'
        'bRXz=p(;N18QJ$m0bHwN;n`AvOF@4c;56vZ0Gt6lEWlY5XEY%U&Ip_m27F{_QaXW2--xD#mT`4<X?tuwIGS2n|0xGl{+rfg|N11Gzq!%=eH&PB)b}e6Y@%_P'
        'iLn>SwB;i}-U2A<Njhxz-&LKb*AHEi_7Ag0tMNJ?J{ak)a|e;*b<ux%fl^x4_}6^G0JB%sxaS;>q^?U_dHDrY-T34cMs?#x>YHR(?$qsQ+_$B(HB7zIv(-wy'
        'GP89_y|VKah+{|!kaDDrAHi)1;*VPzkCMit1o0?u#G||skMc%5%3JX$yLiMOXXpKH*w&wT-kY1!-xExGh2sV!r?+N-(E_6-MoWxV7_AVRVZRynn_<5h_M2h9'
        '8TOlDzZv$M;|b!?3F6pwj$P;2b&g%<*maIw7ua<XbzR^&5_paTc3oiC1$JFv*ClpcMqQWKb%|Y<c#b5VBZ*y?*mZ?nS5em$c3olD6?R==*A<>46}dC|ee`=S'
        'g0#sA4!7?%?wE?C)d7Z^cRP8E`&oB*k7C5(_TAo|jwR&*hMUt`Z@d6nq>JdLm~Fa@Y>K(2i>RiUX&ND#MtJIFvd~x+dKpoTiRwi}H72SfM0JFySw_@gqGpjC'
        '43>jg#M5A&Cc@K1c-mz=E#_$#@wAwyU8V+$)nFq;ZG`CXvBRy5mP9gIvMi$|k&Kos%xFm@qb18SS^{NJMykuwFE6Ksxej1F(!AU9=QE{kITWAwDeXW+{Oz{P'
        'ExLkRs6N2x5^BOCtk^PEEXs;SSg|N87GcHWtXPB<k4!aRHq|`Jibq)SC@UUe#pA4agq4V}63bYL$W)7EQ!SztMTDY=Qxp-3GD1-<qbMU3<uZygI`1+v?=ntN'
        'MkuNXMYW8gicnO`D5@w$6``o2^R8ky>{vO+HXKG=q=W836Wx&*agh$XM@@9gV#Gx{=$<w4J&h3<=>a~S%Si=&Kf4`LjwSVc7}7`-(q%zNBQZ!9h9HeZAdLke'
        'UCLiC(~*wINH62BBmDJ3{yM^6$N1}|{LM1{Cc@t=laGnW$1LP;BK%E^zgf!PF5_<_{OvOSHp1U7laGza$HwT}rSvED`g|TuVtF)Km`9UX9!(bJ(Il2flcjkS'
        'Rqf+@-Ym2RA7Pzgc|O$U0g}8AbcRLvP=T}1$be4@LA!TW_|)2$+{8#c?W=1M8i}WURV_jz^|UXiMQEg+qB44@p_y+KloKkJhf0};M(Sx_BJ<ElJrz(WePJ9x'
        'fl&GyI6#8wN5$??>9WvBNlEBwU*8Jf2t4ge*#HS7-Pf$#H!6grrRq?p`i}Nhs`QP((Y_!JkigNt@)W*NBBZ307<f7QJigL>F9P)<S{$Rtce*(-QxQsx9^dH>'
        'BZ<%oyo!E?FLj^C0-6O@4Y3;bYarHuICJ`%z<DfyMPLO_ze(xqp~tP`&`N_m?i7bsLT)HvS!g9O8{g-qW&$3{Qeq`8Xy~n`?_iwAa+6reOla)wP*-|j1HJ8Q'
        '#`^%PAy$KX!$5ygF*tdhn-MbsTj=lbHn;Gt8e%(trEfJ5Yd{<<c6hAZ{2MNTE)Qjy@AG6Am6)m5lTA}%2Bk#;CuMx0J5)FQ_-uTiJCq#24sUY@%0O5HUe7+m'
        'SGmvQtK3OI1A*bI+~;~I9vu&1WTKKJ5z;8FWO2_zAZpH+HmC3OHfH)-Z)Zk>(RX`0GXjGbd^<ZuqaEIQs5eDuZk<;C!i4JpgNA7tnAw&Rw(RJz*`|maDp2cj'
        'msf=L+vNJ1mA1W2Z>VBP+XV!Nx;AJ$RJJO*R;-6YH*Ct6G=)OwYhPeS11ThR0q1NefX$3o5)vA|={VmM5*qe)fgO#c5Pb<5jg>N+@k>EUed&CwE#!nZb8EPj'
        'TaO#Lg4)qt$r#KVjNuzGawoEws+Y+c%YZGD5Dqw7I9sUoP>0VZNVKnAk9GNcqC<6hJr?TWTa{sBgBy3>qY(3rEp7}-`FdK*C;pYboKLBlcHh_Y;lnJ2O!|`E'
        '`x;4SN9ewcn^RdD<1y6vDYetV`cgloW(2m7wT3(<_5Pe@b&SZk1mN@n9d1|!q|}bk7V$Qa$z&y<XPB56lW}oi=mk35xIW<Y0)iVz+`>5=7YX5Q<#DkwF2k~6'
        'HkXWx2-<u}IvJJ~p#74JGAuMe`z1+bSbESb(SPN0j(>`4`|;bQv+Ol)J$~DCmb<~Nhb7DXEOU!n<3&t8S;hE~+R^X8?C4iucC--Q(RyP?mjXNbV&#s$RJo%C'
        '#g4vAxub=|j=n9rqczlyZf@=9{k)^wT043h@92isj^4gIx|Ow~32O(Qd^@mdu>;l54ipf({<|)rjpD!*P&ws?6*)Aau`yy}0LK810~`l90dNA~B*004Qvjy`'
        'E(N$0;55K#fHMGR0L}uOMR7(G!r+X+DM53>(4;UlD-2Bw-FC@=Y=CNjXn<ybWPoCTV1QnLT!31DSb$c5RDe=|P=HQ=On^#&NPtF=M36#|K#)F=Jdiq&I40Vd'
        'oX_<-JM8nU-k*+>L${hk0Ivsj)zziwJJ_6_%0p2XtL>>;ZBBWSub$lh4*{$$-mZ!-E_>H;aoiNEvO2wP`r2lP^MESemc^!S?33eOvudBM56v;4+N9&bafkh}'
        '$f~A%VUzRZzPMz0<$T}xM=S1%V^L)X-*`S<drkav?(R0Pip|fycQ5kOQ?@^@8fVT;ktdQd>c?|kxy$wHdhDYM{N-4mmpR<_>vtIP2wbU82j{h$x9jENe*7Ne'
        '_3XLpsgO~?Q}%ZCdVf0fTDoqfYMvS<nAJ=uE2dki+iZVu0%|C?oF;*4u3oD4IM|;IU$Z-&FJ*bETGfp9r=os!x|;5);;PY0eeHM%+j*58^Hm#)^W8-GRZ%;W'
        '!>%u9_xITWFZsT{bsJoHP9~+ByXDNsW3r2?I#vEdesBdwAUrGknRmi3I%ae{k?~OMd?N8vf&BxAgEOlApXLuD{!s6x86xf;3p@(WM;8AJm)OS)nDBm*-cRb='
        'hmU>S@c9QKr`}J-Kb(3&oZEj4f-PUYJMTByVbve*JSHtpj$>u?a9HxST4xjFFjYy;I92rQ(Ydd@y32Fln01%uz7Xp!<L|=;skJPsP2ukQ{QsjdK6zKw>CJia'
        'DC%<aB*AuNhfA%i>M|`-_D7fMSLat5S66@U)J7KxOVlQn+ai^Pu{zV1ubD6=H9AvjojSYB%_d)GiO34O5pu&expQ<a?cKD38M|dBQG)ZFsmvx@t(DlUuikD8'
        'mT%bB4XBDVm&QF~1=pD=wh7y8)3nIeS)SVA2>JFmAXJl{t+1M}txgKb6Or3Z&bB&p?U+rRgOV%7B-44m<#x+#o(Q%!>#dZVY@Mw2*mG69-WP8sJ#!@z<A`R4'
        'TbrmtOSZ|jT$_Te(|og4j&A0n<Gjt?MfbGgX`bb}(2TELo4c|4$cwSxQLkV9$6tT*FTeZ4?|=98KmOIrm*4#NKYa5~zx?{||NYB<{+pLCzx>Z%fBB1Fef^8S'
        '{pvUW`ts$AB$3(~|LwPb_^-cfo4tIQs8tt@swlI4RpbxlyN?-?Z|~wnfn$l>dAV@{(`uU(X5(bAPB|A_yDoCZrF-tDS)xT=$i(Qi3vp5;ncS$NFhVn}x#jvU'
        'xEHcKD{D_0Ns%Qs-!i$~=(W4M(!x41IVo;8TjpZ4ReWo*BHtv+SaJ0yGg9Ts=Eg{^Cem<~mCH75q2&$ntw{{G%eDW*{%P-SMpu9x^XvUA(qwY_R#jw;b$F5V'
        '=;V4TUCaIZCa^2Fq{xoh;hig^SH;_6bLncSY2~%O9Nd$nxRzf|I@zvRwZgx$na=iSUiN6A4?jJ-{y<UPR-mxbD-K!dtP@trgLLJb=GXTFSR$-Y!{+bqQk~ZO'
        'c11K+@~}|rS50@1Kl-y5`|0mW=zh0Kv%2!mIB(NO6O^G^_O7C3TwfyqZr!D2OS=Bl`6Uax4vUs|H&!dNi>%qD*35znExW=pE4C2)Kke_#l5v>ZTMNf!1o0v='
        'zLbRS##W7!Uqdptxa@D74_RV%ZDtpm6HK_+>MlhVoxMXJy7Z*M8P|jU`RKh8jxGniI@M#2`}+64{_3~C`RvC@qCe}4sIuBWxhmTwr6$ik?B3tSO7b>;4$^qa'
        '%5s0)tz4GeZ}&r*XiBjk{=ohBKN@M3rT'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-k#jbyU;;`yDYlq(fm+Lurr@gH9<ya4-f)D>Z6>v}2T@loA3GB1ngH4iIS=IT(T)N{OUQCJ6lI_w)Pfx#ymH?(00y`+Z)|eSwnb=!EJB9+Vfp{!hFey&UA^'
        '<Yhbp;68v?c6KRO2HC<`Q!g%Us<M}!bo_!K@r8I)62(T{{ayC{xQnodtqT@uT$xa_I8E;0H*-xl^4b<1R?bepZGhCy&j!sdLXWe0&JTCvHwMkryG}<7YSb^b'
        'mVXUKMYdmTbQB2I(1x|HEMH)I)XzyLYZqNTYOtR3KayYQd>HHj_Th+MoA(|=u6U?uKpZY(@-bkwVL;$ar2@SS#Fe6R`$sOmq5Y{5Gf)1$UWi=}pc_n-Bp}Xc'
        'NG=D}9QIgHv{~j?FaZ$(hxbYYtKD+(72Bi0eHUU9n|-D%z>K@cvTyqt22dasxrM?KyV{g;-Cf!3u@2E@%8*4=7I7O$0+&IRkd^fh8POdz_VhLCohmJaRgq2('
        'SQgoRzT32K`-E|Sc)lWczag>%Pz&kd>wVoa9=4P*0Dp}?9BroP-29P`Z#V&jG#q-f+t>c33|E-Lfjdt~0zG~vDSv&Evxt7zY!&80U6HWD6<;PdhJ1P`g$lev'
        'E~k(S<1%x*5dL{IK+Cu74wFq3@3%FIWF)E_C_x5_pJcszH;pm+a;bG3vBT8Wb*YcCzIZy*Qa3G@wmdDQ58Q>Lvh?K`@mY#bA0j1F+^IsG&_7Ywf=Ga1RsmfG'
        'J+$}soeVo=mEO6NDn|S;x3ykK#1jahpz5N6Jdexxk3@(3f1*y`GkSIU+GZ>iVAhPqp|U_x4$)s5BAVG?O_MT!$;>DScyn@(d1di%&osm?3ZQ0lahJY!TNW*T'
        '*$dt$zV#W18l&t;=Bv=%LCUU5=4b|4fgi`lp>hOt-1QpnQ}Id8WRDpraw`Ot*5?!{G4-TMGv<wDr#;3mOejg*V1E(!?&{noS>YR;YpOdA=9mR2iVT_~d2c@&'
        'S|%ven8|`ZQjfdB;3UyrDUEB18e-wXnCMiS9se2?q<t|3NlFx<iM=eOiUOjfzzB2fWzC@Uq;~uBgX>*Hd>>iFeJy$t>6;bY#nz}n72dE2!xQ7Mf~}vn8HEBC'
        'b?xCO9Y>0y?R>mKtx7oidcS?-6fsu_b_;`EtqRp`tvRpmsb$Ry!n)c!VEm~%hPJuFqF%8=4oLJNb`h$IijiU@npVTs(GL6iZQ5RDd?{g|w`fhJR}yW~-&MA-'
        '8@n&CpNa3P6|v2w_l0zSQIBl<4ZpzshQSYwSzW1CJjV|R{5_s8e(dEu9VHk~b1ysJKx^wS#<zD1X2FSs%Ycb%Mk3V=A+@e++83d)CT6qWXVE+yMB%2F)JAl5'
        'GY2lEU$9+apLOEk?O~9yTDyAYszYzbx<5v;UmHf>yzNTc=_tX%7yD(`kL-}{afm+JV;AiPhlNw~lv=gWA1wj_qclxPvp$Q3L5VnN{@LF>DT>E()+sEoYQ-!3'
        '5lf&*b&|#tN{FO%ys4=z>{F1@MoZFy&oHxb0L7BDz}L~+%NeU&nBjf<mF@2pQ3wst*zQ`_+r(+=qu%di?)5cqGPSew0^6JGO?5OpyVA|<>yag`GFmf~+2Ptx'
        'oj?<EYB!d0xSSTIFw(Net~#=T<EayGVAcEc+gn8c&sm}7QxTiw!!UKk1!}Y<;wUdan1^TYuDkfkKy27#;JV!<d$yWN6;^DomS6eGFHeP*q@<&_4jH|6u(!v5'
        '-`x525SC4@#=EQOo$j}OeU4T1wMyA_iu3)dMMn$Kx9AdvMFsgHz;n0zi0-ryh(&}jtlb0u!?Xg9+8!K0TNx>P%9HPdR@;mns03jR$KyMn&TM;&V0RW5vadYs'
        'Y?On-Zht$>O{v}AIz@UWty;9pQhy~4d^$GwOIwaY)0@R^KVR+ZxX3GyT%uCfZu!O5&bhY{pWd4r1L?s%?1`)jQs<C)yCl#e;1~ZbsQ&7^erV*9Xn~(JHvZIR'
        'V5#S{g@k%%_Y(T|HStWx?K~y)g1dRWe964B>^VpOsseg4GH3TTEN_!5i#GCiWuSwFUnT^mOkywx0lfxXV}e7>*{lzy@JS9YG&gsrOzggKf|$F}nmkA|R?yc7'
        'E{kwu(xF_>X+tq-Xn)Ny;uxWIa6lOCKR@TVSpE2^qx@F&bs6JMpviue>`D?NHym^6(4(_8^&k@wpTrBd32u!($P9{S<b~@m6AlNK%!6A$90bh@$UN!HN5mTm'
        'z!wBgD(YGn4jk0)9Dw>UAJ>&0k(Pw+xWn)yJ&8nPR^G!ZwC+oI^7qbu-IqP`jh}_}{Cn}m17CS9`qvW4d_!++0-2}5`Q(5;(lAv|C8Uw$!_XN17~Vus0GX&y'
        'Nc&Sy6*p_W`E<CM&=8&G-EWof%DTY=jftO5NV9GT{ZB0BNftkA#?Gb-$SD~8)-7=n_hIBcydNZ_=QLbHq3x;YB%1kCP>y`m+p~I;#T$=GGNpuFGk-=GvAnnE'
        'kv}r6$^tS~n<u3G-I}qYiksJ1`l#Mp4q+u*6Zv%{633W$PwsQeD;Nc#Q~86~L{4p07<r*F-Ah|3$}3q68|cWkYCW+=4`&9ol_z$2YLIPnp!BV5<YXB1KzyY+'
        'B9ZSkrXuM&iF(tr?B`sNrRMX@r0a&e)=9Bfs$-UKuy{);T`Ls3EYD&hb@xM|60Q7%l++C}!y|7&6|9pc!FB5L*5}+q6IgAN;P?1ZH5n`>__;mW(WH=8O-SRj'
        'cGsDbSO9M?pam>b-|Pr~UMz)kb7InCdEL*O_{rb}Z%$OTK4&%3uEFfg^9K109(k6tB~6O!i?U8vcK`VN&pM57!INwh2oA`<wGd{hRmoDC_jJMCQZq@WG_Sq&'
        '9lHerW~{n&+F#57<qX}(1m|;QOe|d_-s&-#DXYb_YWXiC+csXrOdc!5*Jj78+@y<8Hwe-b?J6es{^1-v{nEgK_7}!>|L|%%@V-1p*ZZQ!`Ln_{5>WRS*Tj9s'
        'KXX~MxTP4J;AtLMw5%r^K;7lnZhyhC88JwEBuU+<9u*!Lj<b)IEb*!4Pdn;WDkTHKw8n`?_jc#suo*F$+s@8b3z(aJ!SO&0l#iMd{2Pjb2@K_k4n5Jf;tqMS'
        '7N6sU_pu-Jr-QHT@R`4?vV{qK^wEDswT(mg#d-y|j0&fRA52<hr$ezd{Pm5Ohz2KdC6)gZD79)Gu9kS}y%O2xh746Nu^HBUurnSG3citK0F9s2MRG#!4r8j~'
        '#2URAZ-(#*7a$+c_p?KTsIPQhN;A8!nCnO{-9gD>pSW2j`(~#uZdMwCHmq^6t<Oev==fx4c`LE(NGnwovbM;tjeVJZ#{dnKTf^WK-myaw@?uIs@p&Q+l8D(m'
        'dE9fw42O?A9Y=C%oAkIEA3Ki})i&viHU4;XZ{0IrXk!fWqYUw5`=!KYi=e%+>SgwE^4Dr4dto1vy_)33el-zO1HOB{i^RouH}hFxXgjj~H_3W~sYv-XFN44&'
        'iN{lYug2!>wI|Z5^UVrsv>n1&jW+uQC^p6x)&BJa%+rPkTWj?w6B%yCzjLy-*4}O}Wmw@)*()Xfk&hol!K2M;-h^9@smjlRqOp5&9%>w>RD^XZN7I<{b8zP{'
        'kZ343h(@XO^#|!8Te4Rj`XGHqwBZY*hH%|*@y<YWd}rRi#hD@L(=#CIEuB}NCvA8|u3r1NetX`=Dg_CUHDh~n=k@+H1?Y>vhY|5Mp@~YZeyuf=8cg7z?Ho`N'
        '2v93qOXUWJOXTV`jO#b#4O*O0l3bYn{8VDL&t<h&MZ7=B-^V$DTK#b&C_`%Ealv?e<&y?nc*97&$AC(VLp0VwaasREUIF(f9`tcZq*!O<$F|^BcbY)Z8-FL<'
        'C3Qe8^QIbT&G*$0S+qNiSD#T#1j7j1wXTz8I$37rzk(Ah9zL(>BQvIi@P*A|F5BclL}RKqTS!$fCO3}m%JcMc8+ta&h|BljbdHN$RKNMQ%e^~mgqk@1)kwR~'
        'nDZ9Lkvx-Vm5!r==5A8MztlKR-S#mel_by>c--sAc`qaG_*Mv-m;N<f=mS!!T<BX~`h2=+j{;hnDFu3C;UOPlufx&EQztJs1A5Re;4^u)WIF$}@DiT8oXMzr'
        ')DhIo`#Fqi?cWx7PKO2qr;;`d9Tl{VLf%1k`@qN*Cbeftf;+lMHqEHXKdsVqK88i?<Qz6RSFD1`&~lH<+<&+?OIwf)+$$`zf@&B<Ea>brgy1$Z>NgW%qP%Q@'
        'vYIr_0U}qa85OLY&^*M~Pzp_6+S2bp9mlDU%|qk_`New3U}s?r6R9E0O<nYXBFB1PBGd_wMI7ELP?O~N&Xjj^@ImYZ_0tiG-h~k^Fvs`csZY!K5?<gT`lg|6'
        'V<#K(?LV>2!_u}lKQ~u%Dt2zQ)P8wNtxM&Dd0QN}x52fI;(X7cW7S|#Ntf>xwFLQ`B33UUp{KP0$2K^l6W_pNN1Rb=B2O{zgGL%f-QSjhUtiPXl9y8{+ybM%'
        'RvVk`8DrxWQvnlF)hanPL~eErcm|pK=bkSN!()@GCgV&Q9?$;%>e{D9KdVyr=gil|n_pDkxclIWfvSQJEaOj(=n;eXzTGlP5bM_cldB{3{!8ldY}uC6I%IOG'
        '!@PQxf;PxfTMPRw!kRqK=oNfn<Q5`#42xu>Uo-Z-;c(eX#>KL|Cxz4b`JD=jR7{53wby)5$~Qs=M<z9}EtrNRi|8xufngwfEw@4gZK3|6aaz2UtY~8us6t-X'
        '6SJk4ex3p)ud_ngbjx?N$u8+w%?y&)D=Z%;hE`9cZz9fO`QHZkApX-gScy^MvB^)ic89{ryHI8lw4TjbFrU6rki0x%cu5?h4~!-XqcdTj&<?`oP=8uriAzsH'
        '+82M`W#Q-Ny6ICzuA9wNCWH3m5x*C56ytGz7hL-I#WPg?U#aoUjO$Qmp=VBNcUw+a7(~yRHmSNnnl#Mhw(87N>(T{z$!!%2IlAAKyY-;)vj*j0UFhmdKFc8{'
        'WDT8<)qaup`jB=m54+nua3;H0iGe+68u*d?t161tX&>rNIR7rxTE(Ec>3p0pzS$Y7Cm3#aHylmC4gKd;jP#P8F|Ni_{6PBeY>|u4^s@tZ_x9=fO}o2_CSh`$'
        '$v#1Kn^&h7hZ*$>dUsMZ5NumN{{m+)_&B;sC*hG}o%9F1WBM_+qR%Aq?J%s%9uC3G3`6J3M<&|oiIp9+T#f66<(3(3ac}<Z)F=2<xAjdHiEHCe{W!!_Y}Z}c'
        '#I|y`6lTl5L!wHPj0@61XE`#`5%(zZTYXbyqF=LRcp~ok&>3eT)x>01^JD-Kp+oZ#RM7b#n~evDhvQr6<7J|)+3Q_D4R;tG+bxBursD)K?ajyj;3n}xg!kUs'
        'JrB6XC~hFE92A>70I2p1lg*Hvwvp&VAQp0l=cNP)?d``i>EkwFGPCzsnR`^PwQ860^B~CYDt{j{0ZbU^moEP=YReiDU;5fbgoKz>n4z|RjP~1FM2Ns1!toW6'
        '_EE~(tu-t)FH8QtpIB-pN<#Jj)tZtMoqu(=<b>?I()%w}tNeee#*tt55x&ZQ_!<{)lhOWsy7ZDb8Ep6{OW1*rvrX=0eZK1!GY#}hS<DN({>51tY)46^4S9O*'
        'x@k{~!BZBK1M8QZm4)p-{mwQSB6Jzkd|!ypY$`ie;7ghLuUEoN$$w*TRp580ZLHZLOTOhr&o^~tEn4SYCN!KN^K-n$UFooMT?LB<FfQ^mf)y_(REp$PT<l=g'
        '&j~#M0N~<+3cx6Q$grLd0Q?`JFuUp'
    ),
    'solutions/I008/08_small_01.json': (
        'c-qxlOONG772Ze6e`wv+jFi6PdfO~UiZq)@AX<nW9a+A1`L>hWcE$GXc|<IL4G|9^WgA667HklRbp-sGB$J;(`R%GYzSo_ZAux%idro~m?>bedT>kj&w=OO='
        'RUOsGYV(7O&5y5s`reP;{o&@FmR{^Wka3;e$?z^Z9Hj<OUu;?6O@By-tcrt1)!A(W^0ppB9lb1$wQM;5toi4~#mC(bJ#r^+viQ)#-x-N@nJJ`6BTUosBAIjO'
        'sfkoY9csnP`ayvnZr(9QuaHe379q=PS;jX}zL#N^KPd3S%{2c047+KJa^!0h4Sob^n@tMY`o2LCVk_uO$nfjWP5bdG`{(*=A3rFF?Sm)SB6Kd3dGes3_p=sZ'
        'PpfWlLriQrF-VxxEe{|AyI%%7p&USOAP4Xp4msI!YzEl>?*`b;=_lwlMjSa27j#R6Nea-GP-`O4?Wr7SestosFQU9kWeJvtQhs!lRc)olbJZlvCMgRQMs+yz'
        '(PTMXSzZjqDG0_Oxe0kvs><RI!?Y}J&&r)W{Pdo3@vF%7UaQ=-UPj;D%jA2BEqRl%oh7)6s!D1;rDmEItFye!l5r_T+}q+{8f)}Cs$tYzb@X&U=(W0hK0e$|'
        '&wIt*kd5iqLyNMF^5@EK*N1z>!jMh9Ee%e{o~^B}?6y+5@rb&;OjO3zRD$hQ<nr+qx_EHsJ)8vvz+jC*2IdNBGI1Wg!k3TTmB)RWEWk`|z^ZWh_z7N#BaYZ7'
        'TI>_#lC>?y;^88&i|ABn0A0j4J00V2R~+-?#MbdPQ{g^R-M+CSB{I&ctjOnKdKP*i3cW_cxDfY5G<&uu;uh%;k^4Alk(ZuLMGh79TwN-JC9bZhXKNsFZ`Gwk'
        'MF5q6SV&s}@+FYF2xu5tFie0>5TLrk4Fm3>$dn~qcaa`xJnn}Skl#=dKxHo1h6r%wuBHvq(UkT)O-Zz8YEuEOwC8F<8E6&*&0;-Um+E49&(|S3hH=m^zF=4Y'
        '85X!)S&wvx$W<x;<vUPWM{XhLh_<E;)u{v>5xLJ3h^aGU>l@jNcZe3xhKOyR9TDJ3Af5!!vj)_x0ogSm+QA)lt+V7dBxI91i|6}|me}BkXCQHpWF`?=TLw++'
        'EN<8GaZNyD)6oJt{&P-UItQLbMB{d6T3^O3f=2X(pxu<rgz-57xs18%oW3SBTMQnIf5gnLu9UUi{wN9)G6ys)+HMgB_?@<G*S&;jwP?FE7}3q9wkP)|J*k0c'
        '-P<&515vr@pxks&P&z1gWl`?rQ&1|XbE%-*X{g-7rq1SpI-3W|T^*F01?p@TsB>AM&Sil*n+57@7O1mXpr9<sfvS)LWg$Phg*YF|0yk(~BG@$KJliD#wrH+g'
        '3g|}x90PC+(2oN+4(KNU{RDvX0l#$7GM^0qxz37LN5`(}1q*R*0O%Cp>FMX6o__kpxnX>In4B6eJMXo9?rhGAX&jHe=xoNaX`BrG;*{Ycm@0eSC-{8ns#~V!'
        'dQ`WJmY1VCq^B2|I%KEUm^$RAiw2;o0#sFJR8{9xRp(Sy=Txn-{n(GqGIb!giO&6Pz|4`Z3}9a?=G!9(VntvHeZylrU_6U#VQ5htg2f?N99kz1!|uR~?!d4('
        'yiOc}#gRpEWYHZ2cE`|a3D4hhHe~^}LEy6t(r#$J1jX~j@`(xR`<v70H?(J#2ntK4Yb4Wkk|`{it??Iw{l(TvX0T+wMly#bbJ$;eg}>B72~cAVxHM{6Khz&K'
        'v?Xm!Z^~R40y&cfiNmZ}s){WPt&@%xq@xAtXq|Mt;4ZxEF1#QSuaig?B$8!`WSxu1f{Vrjn&stZ#KF%qP~)L=TrRI#J#NiRQVZonEz}P+9r2uzPglyP3-Z}Y'
        '|FH%Cv6b@Kf_%PGK3|Z}7yQRp_z$cnQ!!yCwNF!rid+W$u_>~t*2cY>>I1c@R?kp@wO}j+Von^UJ-3O-ku*$qW)rQ}p&DnlLv&p=&1jp7T>S;$s^NIo(yD_}'
        'o9Hkl?m2KZp6;5Ge7Cc!#!_J+8H8kj{lMvN1<wEJbQjswma8zS9K`m=utr>_No`Xdw=$6JFk200bC4@EF{jgAWK&yZxoJY+x{JDPX*HhiIz(r(a0toW6XU7|'
        'Yd}2~0pql>r2_|!JskmD2*}$#Y1Cx2z<PY+W9x!I?&ID73v*z6^J5FZ3$~80f7}N^0|@BJu|p6x9X6Lt=2~_M&{_dIXDAnd@&bqy0lAZjyFvG%bK#!u@`g%B'
        'J=PAF2M5s{;5^n3n+aWDJ{A#Zz~#>t>>OVdxdV{$<GUgo&KLM|(2pGSBVRN%STZ#LO$|WJgC)%aP#1^w-aXsgyGNUQck1lj1Ma<hz`b|t&fYBxd-qUt@2-4%'
        '*Xw)N<$L$YdhbSk@8;9qonm`;F7ErYOpD~80vF}@J~{NxM-~k^Gz8!ffWrU|12_WU2!NvijsiFa;22;p2XGwVCjguPa6W+Z0bBs!oYgh~!U04B2nG-fAQV6('
        'fIt9o0Kx!70SH1L1B2v-0Ehq(0Kor%`vLC*&YyfgyB>2F9kL{<vm&3}b7?P)HTPxe@+gPr<Kk8wWG%zAD8sl&WD?%$zYi9ymd`@@(J|AEWgg2=mBn4lD~%4-'
        'h?38gjO&&@yNVl?S+qN}H$lnl=I7>+<uWR}lc0(E(J@L&t$J+U#M{eUmeIi^Rz<_qGw*_J;u{%%_<bvp6t_{9hpjHnI2+k(m*-Vo>d`uEE(vO{AM?6er*6mA'
        ';Aa_O=}{L4t+EbTlOytSI+1DaaWxkR7Xi1?v+yn}4nrEDEoDr%?hIp}aPBiKFVT2wD~+;)&YjlY&Z3!@+R<a#T?T%Cd~1<cN2Q9gOPGm%E9;x0A#F<8r0212'
        '7>`b?!YEI|&JopSmh`2pHA!Q4$4dXKH1L>Y^|=|)*f|SHAGr0FPoFZ#vMkEB>*78o6!|{)eEnYo9}mw)<v^d<Uo~79_qm}vs?!z5gWQ{@E#Cn*@0%m@p0#=N'
        '{N%0k`zklD7R%b1A2*mEKLp=FAM`q%g<sh{=(W0s8~>u`oz?v^W}LctUS)A~2#4GHQx!t)Mc`9!2lepDcYk^uyVrY9z75pl@cTxq$|+gKQcuC;|JsUv;R?&*'
        'X*Ct|zPimyRKI5H;uMz0`3j%qx>$zQO@vva&_?<@nj$Pc;S)k4ri+pAcg#nAwBrQrydd(Z41DTQOob+Sg8F_M?<m0m!v1Ey{7-C=?=gaLf>;!IsSu3BJ0y^o'
        'N|eMXMIK|4C)7uX5G*2JrXGq@&SkWV5+1OTZToFkIpZ7<?X_JXJV~)fk|0h{DkA+H3cQ`x73(@okw}sh2Pp~?PaEOyQcB}!=k3JAxs-RAd^+Qd8S#9Y_>qr;'
        'z++NS6h|o*zC=5o#3|d+AQDldZK4N>z?dgdBBVfgr=QtOt9K$NzEhfg^N(MC`<E}i`tpmHfBePu^|$~2!?%C>?aSZ){p&yf>iYWYe}4M)C%=37$*;fp?623?'
        'SDr_OCjRa7um1I$?y>7@kA=NAN~xl(l*v{-f1NIQbrokBIPEWcEn}KW!BS89u}*^>$C#wSP9{j_73Mth1W6>->9^A^_M{ilm`UjqfrP*T78`3SL`kG-BQ-o3'
        'c|npQn#N)m1eD7_CzDRaG)|HBQOa=YM>2^$<_DzFC-NyvSdjQW6>OFodT*kOM7LEjM7**Q<8*2GAF|s_Pe#3k$&+>;$GzEw$x=owb=(!^I$aB;pUhsgjt%vG'
        'Jj$cPbG-`<<ue%{``yTV?~)!5x^T;81EW(X+RLy@{KlGjv>zGOql0cgs5C!dQ`+s}z`c?@L`qX<R(V@Qgsv*Md4-F7jHdfH`(s(`vaX$&Hp1Y>W@tG!Pu~5>'
        'RW|?Dtp9?vZB2|1O1kpVI%V8%8lzATG%UJ+ZT--?erWi{XH8esW1-&Y%x?cwi*mA2Ink~_O^dy4S?Z$xm(^YFx5mJp>$=vN2X<hKeHf_gQp+{_KJ!#(Hq4p('
        '^k@AuC%d#6#_mh{p@oiZQ0TsWo9mpZnOgp=XGn=$m!g}Zo=V-zFF*a}^Uof=r*~G5hOLw;vs=Bl)f>3B+->(SHcK1fu8fXJavLd?<@-<<%Ph^tYSHe<-hNB}'
        '{~x0r$Ab'
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-jH)2oU!liwFocqTy-+|8R0?ZDDL*FfcJLYIARH0F+zZYMe(5y)X0~im%gUG@9SMN-4%=%{Gu46R*>dkazDUCGno4LGt)2gmd(bbTl*Cv)_KX`FQu?-Q8dB'
        '@1Jho{_*AJ-NW(z)6Lu8(wpCI9`63Rzx?y&(`~wy+jMjJua9@{pTGT|9Mab}FK97nxke{MXF_L;O=vY}aaK|Ytr+`v3SJFdJa_}R@X8t94cv`B2(E6;r$Ku)'
        '7ZfzJpu83lgLl_1neaj3MGfAMkHTuW{%Y`Uc^bh3Wu+UuzkJrV2l1!DyYVy2+uc2t#lXEyl{01A-OkKv;O=pN(vI8W*Ctnk_iNJ#U;Wj019w+H2;Th4PXqTV'
        'uc&L`wR5g22JhBJGvWQ!s~Wf;9;L03v|0_`kKYL2g81Fw{rD(u<MlIq8n}B`C4vXy7BP5t^@YWq?&^ygxVw7RcDmcDR0H?6RcVy#3~JL2-VJ{(?EU#Jm~YB7'
        'aJTX`5#Aqhsu;Le`I-st4+>Qc+$&AJ*7f}NJ(q^z)xh1gH-cw>?cKoLwGV=;zxHY1-r5_fdUluIgwby7j7te(E2G`m*NQ%0rd+QktrFO)cWVHqPSMLcD!@Cz'
        'A+{!tJ^-FMdL{TII7Zh)%P^cLfK#Vj;A5m8f6@z3g{YJVeG15crYmG})?EpX(oQ*O`MIz(25?bn9&~CyG`&iy0k;xY{AHr_{@l<zfib6E4%+6=zm7U#7trY0'
        '`=P&-BdY>+5)~fXheI9M9fK;FlgAa}Vzya4E;b9@dbyQD8!weA$W`KETS_@hfL}MuV{j~tN?`9;7!APDu`oKp-Pi-b{>3^bf&C+4CV=l82~&vb<uEgV{h@Ly'
        'fj7>Bi4t#}2eT5_%?K6uPlMSBym1;#lz-<mn3JflKMf>dXKWn@l7z?`=Yb^bm8}Cok`mcJ5hPvr%R@9ONU99?EvSa@z*9_};Sjwsd?1`o1_PfA_eLlI|Lnnx'
        '3z^}<aJMqxo;^GVCxU=^_F!fN11D8$5WO<ot-Fw_Er{M3?$@1E?Lplq!`<kaR2_atW?{H^i^-&_|M6S0GTc=aY_s#-GmVwgJ5<0z`^J?G?zP_kZauXFbLW}Y'
        'UGRB}If0p9&jjo3^Q~?$uiNAUbzn<}Jg@HSj?@g)j2A^YB)Ph-D^eAxuwE(YP+qQyJ{wZuW5bzm2^!Y~T)GQ9yF-<LNq2$ktA{E9zwSaUuOEE`yt@mxzJBx('
        'F!C<k_WA)uz}0&UiwUOQV^~b^^d7g03I5*WUNOP!d)zA~IDe0u#k}sFr*|j&O{Dprs4p0JOt*2EB*HKx8Xxkw)Q4&^7bN${23zodhHp>_ID<bJXg#v#imHQI'
        '_$`9GA~moKe~|ptieW^l)dgcOHExa^HAn3WM${a27*dqlTrjp$YuqUsrPgG@h*E3WkmBZOx*+*qu5xpj@A!HehgM&X0Xzj-UGV)UHp2*}-qsfk{DfHY^-(qO'
        '(r?4?`OB!_tZQ=-!OgOBmy{^WE(^v+mOUH(W|mzS5&SH<d+J{I^t#~tPi%&<n`K`_@Sn;3(>Al53%>irkqjf~o*@gyM)wTrp2zq)AG)H@S!#x=Q7nt!==eTc'
        '{XBt7r3iHu!LMhtl;ENmeMJ#or!&-z!4YIP)47V^W;&Cl1es1*QFbz&rg_5ae(H)6HP0-T6=hdfl&$Pc^Mp74>?=x`-LR~^hM98}!F@+2nTD}%`S_nea*|aD'
        '|Ebwh{1YxGT~V;6{>Po1iVd-Md*oDCA^coT|CBJ-zM|~qI&6sDT<0o;o2!^^s=M7JvI^lpHCxJNuA-|D{!>jiwe4K%Dun;kW+_28NncU6x(U4Ar*JmNVD>&O'
        '27}74F(xAL!Dk3!2yWfL@qJpner#T>R73Dz#DsQO-1UVC)et;4KZCpb6yEC@Jl!XIsdvVs#^wq)>zM{GZo-;~KnbwKDhBVF`dLw8b4we%8ob}6T8Ln7XC_ob'
        'aGO+F;vO`qc0&-iq^vPLz(_U?-hW>>QNqE?&P5Df+=L5iJc94za#4eKcX26%56;$74c_k|v`yoelF>Acrw#N=7q2CojHe-B27FGSRk|80m>`CLPvDJ-#^`E<'
        'V1gQgyA9A1T}=y2sD>ckzCr(UH5f3V8-gn{I-iRdl+6RCA)p9+yf>EF|Bf^_F?ctF#v(`Y)!^Oh5}i%^nzD&s4c<K|(8oN-GZEUDXFC*`w=6R{muEW`nKvyn'
        'T9xN`FhZyD96BQzjmoo~jMOkPG9*p|y~y+87h1Mj=tiF72?_1T^TPMIREIevyZyP=BAISEf%1JYMdQaz%khO7q<v&;<RO-TGnpya$V>^vA8IKqK2wbL!Q?Tj'
        'B}5H2jP^YgWpvB&f3!3>`6!cV2|=|c={~|&pYs$;ar2m&3Bf2e)e<CFRAEZ=6R&CseikITou?M7>Xs8FGMLih$4txda?wPp*HCp$VkzRUOH*b}@XNKNmJmLK'
        'ly9%drCN$#uf~KLB+@NGf<+nOXC%C)X*q5pVubf+Ar-NNND;}LeDn~t1V4>y%}>D_unOMVDR==^!B#s3*Pw!<b_!mLS1`{`(QoR(Iy(i^n}Tn43I-kp)9e(y'
        '`l?`=ouVIDf?sxu_EttMgN>Cdq5asXWpMiBPG~<iYT1L>lhAH#MJ-40dtV{69~-p{wx%kf{n*!99^doE<ljw$DfS)i{>&OYu?t*+=$+wy^nvgkM4t?Iqk|oG'
        'f&0G(RdB<;!~N(P;U$Q!4ELjxsx^pS8SeH>Ayr!ty))cjJE_`(=#$}Y^h&Dwucm7ihWpV;)fq%rhWpV$)o81N?RAWHDwtl!XrqGTb&U2Y_+7_nn}XSOjCLtF'
        'UB_sXg3on~_9(bq$7qX!$90T$XhSW74caQ9{n)5wusvHRv>zL_3^r$*gmz<h)H2wbT?p;RMlFMl*_F^H_McyW{pCLZ009600|3!i9@gba000IYeSi'
    ),
    'solutions/I009/09_small_02.json': (
        'c-qxlORwZc72Ze6f4J(^j5N2$^|Z}mq)2xY3B(m*$BnFNyWH1FU%O(v?>r(FfejH4A!QpyKo)Eeh;;<~nIw~+LHTW0o$B^vCOksKOg?`;?>eqySAX>OTNf9b'
        'suuOJ+Wg>R^W*EEzWbwhez<wm;>GTL8Q0mpjPAwZC^dm{Z|iyC^bhHnRdLX)I=gE~n!<t(FN<R>8_7Rw{`2DEqwWuV<zC)q@u8(Z8o|2E6w=U0(^y_4a|u0~'
        'NLAF4HoUAK6zJjR(c<bgHh?UzWf|X!d@rLce^B6uo9X&{Gw!DG!BVF^TF4{8)(aMhPqviKL=J!b`O-PO%DK6<I)D!fVmf$544{jL%##NNeKp@WC0mayq;Wsk'
        '5`O`OP2wT{y1xu=Lit7CLw-&7uhI9LaBN3}cve*qy5;_Vun0`2ukahI3gUC^%R(B(-Zn5G?J>a%h%vN9>_nwBe{}kFFhpLZvIHAMDL*{Qs@9kAEPT&ZQ&O9x'
        'EL0@wXcnZ&b-1^@7}`@v$E9kQ?MbaFi$93cvbZ~|cUJRH2fc)`u{=&GCa<H|0~B+N^$Pz^ir2;&0dZdVJIlHfRVB5cQcF#X)2W}yEwf~N!k}d-w(&WtQSoAB'
        '>P2wSkFfIjaJj4FS1N$HZW8h>rcT|9CxflKT`;edin(sO^lYix=uwvLuB+Sm5ZxnQlyNmRCbI!wKDovh5AMB(v!nnVqB&^6xh5J$HjFNx*ge{&VFzt#2+%7p'
        'pIq5mVIHyMU1{sCuyy;Dwr0^%Z3eL!o#=+pWqh;KIgWP4F;7nHsO~Zq?S<;LQyrAZIIFTEpQq_r<V7g*G;%qWMvo!@#Vr?^Ae!mvLDDiU5Sh25UZ!V)wtCbH'
        'wNaakLANmI76#>FP%i1^TA<|^fgB?a$9yOTzAY5@ObbM|CLeH$^wcF9MAX*bfR_FsVt~{Jg`{%Z)&{g}rM*-OwDi+n=A~z%wtfbA#d@y{5R%G3sl1nJqY#&Y'
        'Tqs&J3PI08$lMTeEVRSLd!_{%GG#67y6!;J(gwA<KnFrp0!g*nKz%EL_1d9^sSSuhDu$#I)6@<GOsxT@YCvQSNVIrI-Rum<8wi;YvRR$S^G%2bJCEnPgBEPH'
        'vN^Hymk@6WqVWOm4gX+15vXlOSI_NchmQ{zM(D&~_Dx-3x4RTH-h?Tc7~MkSZd14&q^^;*Bl395@QR=(v>|Ker^(g;vxyOOYTH?L6v5G)(28ir7Key#CAEX>'
        '9BgjuhL!<UcJ7s(du8WdLAh5@?v?$_RrXR-=Mt~%#H+K3S9apn*~F`JiC1>w)w#s0vx!&d60goCUO|ahVB&LN)#t#n&w+KH4+|eJFssw%!?NcKi~#biE}IVv'
        'og0|VV*rl<esDl92Y5c<hY$E00K5R;g@9h`saA_)mpbYwpoV~kQ4`Gm(=HC}1PqkV(=)ffFim<9;Zp{^h{#EKWtS@F+ALe~?TATc%W!r-F~-2nu?C(ubth->'
        'xT)KF-4BsEqNg7ib;M3T9O{UlY!QH^3b0h2u~eP2RGqU_ow2ma_S0Oouy?p(ltl+y^TGhPyA@1kK6Y2SRj+#xABz*AkeDPu8G@A|r!urg8G@BzXDBcn3cN-c'
        'hLsVgG6E|ja43i~6vMQ1>8_xG2B;e+D0g`cH1KW?89Pi>mnTb-u2W56)f84uSE**}V#eT@F<3QQrJAo(&0*DiUCcNbGv)3A%FzatqYtR55iFWrf2n_gflmZN'
        'IeLL|Gy^qt16w0nrx7_cVs}`uBP@8GM(of?+!~2PBXNX<xWlrpH7G}KP%E2*a&!mfXb);#e^4tMgmQEU<!BLVU5`*Jn}l+73FT-LYF(dDD;tG!bPBbyRVc7m'
        'jEw@BU~9O6+I2Z~2ew2BB-LIbU=NrzfF%kD9acJ?gTpenz;<?8f&^j`bJVHEg^WzlatT_$)8eH|>-(3b$V4rv*nU@Ajc;J-QWYe0d;_~c$Hu`;)G}b~5!^(P'
        '85XD=jJ;sN99O=DTKb1Y&P>o^j_VnjXt%LiqJY$K;VuM>>(n<<TkN<deG^51x1l-pR^tm;!v%oJ>;beIU%*<R$*ji?V51NhgIxQKU<(5;1$*2UjX==|7L6RD'
        '5hxmi9**B+4B6Nrd;BhA@TVudaRUKEICKYq?r_xy<Klyk`k<q}!*Jha2_zi&Skt2rmw{XcayiK50GEPtDJYkMaw#a6fxa=&HwMaOpj-~h<)B;+`o<l;g`jUC'
        'Xm1GG8-g~3pbZvxZ@+Qe+b<mV_QKoSi(+rD{Js62d2hdK+}o>tZwGvDM|*FFdT+;hZzp<hXL)b0xxKx9_Wc`11F~45&9Y*j9QxoR149;u03HH(7~o+*F9CQ2'
        'kVgR?1$g#n$`-VV91zF>o)7SRfENI~0N{lH&w4N?Kt6zU0NDVN0p!B|!k7S=01^S@0Z2oi1p~5Jb_#$D00{u%4}>3xJ`nsV_Oo*-_u`NxqRxtZcEF@Pt<@Y<'
        'smr4r?vIN*b&$1;(xQywB9TdSr~m(8&}#WCk{=#3Em-EUj8s|Nx3W@ks7982res{V`0V(oC^NA;v<DN3KRa%9$Z{#l=BpB&9nkvlD3Vf}9xso;?PV@Yaae*?'
        '(FpaHhp;yBt&BhTZyS*mcOuK9)|Tcv8^!C8=T%+mt98^I&eKsp=5@8s+)nI5p5cUHM_nAW$vS0CjmS%n%@0sDC-<C$JMk>K&x*rPMrcbJLm^@q2ZZy0VR?zh'
        '&o8OS4!U+)e>;z6QEIOq%kFIId*erjygDjXlwHA0_?@h8iw4@1vMJAF-3T6oRz)IDqAn2CW>)m2tTm*$yJMyQtTgeMWc9ff(D*q^NuRj&o=->XWmy(wJ2>%x'
        '5{iO=dx8F6Lm%H;jK+a6F;CfFERGjLheM~sg9o`^y5>HTY#fPRo_{}i?D<vAnfC{`J<AjLe0g5|JJ^HXWO$Y*>d|Wl3%$``(dC)#^P%hhGFF_reO_g;I7GwY'
        '@u>@8`xNY{Z*BVWsgHg7GO~~Kp8Wi$uft#ej3%dK8B4talmBNY`o~sO7Ei0GmG`}E)}Z<)wr)*Pd7MArvs|~zsJa!HH6Cu_fcTPnLduXJ&RFUryz_U$C%cfw'
        '(!(L4n4&P|C<xgu^ogbl#&DQ2&gA$Dg!bV-iA90O2*wFwBJ@(<XC&SsA9<-nNsLnDF(!FJ1B3{{z6fOMp*ZDSik(P!$VRd4FOABX<dB3u)^>PO2a_aWoS@Vf'
        '`aTqTJK<5RyD&w5lBC*16eb=)yI_}68jGE`^C!urywBv*nPkj}7tkaS0S-ftNuQ!vq&mqG?RXNWY)3=ki^keSUnD-pJQ0a6n~>>yHq)~^k(1o1%D(ygFTVZr'
        '7hiq(#mhf@d~@^dzkdJiAAj@mcYpi(Prtmm`T8H9e*MXBUw-ndZ$A6W&CRvvQD1|9{rszc{<^#E=Eh@DAB|Efk(Dyps^@PqB(HDctOBRqWp8CnQ|YtRlR>P@'
        'V8<~gX}FUK!qmr{3(qHsuEd}zKH*7E(3nZ7%M<xN4za&6mV!uxsu!i<N#TV_if9`9yD+3&hPs$^DW-9Xbc|Al(?G~1_E->-#vTz+mas4h0_w9_Y3QAa?h)Na'
        'WufA=ofwx(Bma=yWqL8{4NRW2yEyL6PAQgBwCK1e%yqdIO5d5iXagJR-MGlb;kn*}M)H}AkNsX`zH>>B2i>-1vwhK}Bla@t3cvAYp6$nr?$J@V?^jwLuqEww'
        'aNtf!9)!~9%qwq;d_rh@>OJrfCe!zs{jn@|SvO2f+hA~8GYlM?t9O2Koy~vv)c>Bb9ZVL#<LKH)8<cUkxwr~VK*J*!@U6eJZW<bXS+iy)>bcNlbY`!AYCt(T'
        'rkog7ppnJgw76!d|7COC)7F^Sb2HaE_rUqfIfa3?x(2S<j|ET7Wy6|zmFcX%=j4nw<Cs%Pf5|bg4F<jH)Mf`~8l~L7rWr~i*RANbsHax<^2<-Z`TVoT@9KLV'
        '4_hf!W_NmL>v^bccia7ojcXg+wb8Li?u1fVzK?XX%+hS^7VVDg?YH#5{|0k+cxw'
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-jHF2u1fFiwFokqTy-+|8R0?ZDDL*FfcJLYIARH0F+$YZd^wWd|zPyA<%OybT|8&Us)^!1tZKF@Ct%8PJ#sa_lzCLQ574-IeIdLDzeF9cT+s)_>a3^9zTD4'
        '{Q1+<>)lWP`Qz^6^XcigyPtkYKmKs{{P_Q;>p$;)dq@xYA>Cbn^~>X@FJFK6A>F4xfBXlY9Xu;|A$URS8PVp@V4Q4MLL1s9baUt|R?-2TdEI1tIJ8X4B)I96'
        'F9(;_Gb&m_MYF?e`-Skq^0PU-wvW0Rub<(~!IiMN6I?5shlA_Iv$jK<Uk<JoUs&29w^PXuuJ%(Y6zkB!7IS!g7ND^6p~~Ep=HN0no!~84{cw1_`bqe%bH5y1'
        '<=#-)%ByF1c5sy&D+KR4H)akmb7QD%3zW6y;4(Lz;L+-b!|T<fvYl7&@XO(){hA0LRA$W%ukEwCE3j`4FRxh^cS&(;b8uCfwNtQ5ZmT*RT(14Sv`?4E;4Z1l'
        '!DZ%KBD`*IT6S=4z7Rg>aLmC~=G%K+FaLXr`h?aTUZuWuf|tPjaCo`;NpRDtUk)x)-$~hvwB9qLWp7z<ErD%gw6y(R)GyaIR~1Ze1Xg<X4q&~J`XDe^w#4uW'
        'aH<rW_h|xr5gaqps5wu7raCd>UOp2XjF&O*ZKSuK(t%olsxQG|1O`8~r2E;|+fTC!TvS>23ZoGi9a+7%{M}Kh23!=KF5WJaF^H;)YhVFT<2mfU*6(gogJKwq'
        's90*(@cKV_oTb4ZVptlJ!mD<l?7Q2ZftrbmZbw&cu}<j5Tb=)0G=hVx*7AKu^Y5$UB{&0SBe0Tbb^z-$U=9N7Ghj}DM`yrX1Xt@`3BdXqU75hQ9{{TWRUZJ$'
        '2z=lGSSYbR09GULfdgQn;ztgEHHaz|LiLXv0BaHTzyXjGR>qMNAg4^+14lqkSSryOkdqNUI0SNfUn0*@E09xTc$V;v@L)!h2E%bvF?=Fix79f<hJ*Fa^R9$&'
        'eH>(%k3D}0y6Oz$v1iu>xWyR5wRKXp1=btGrK*`!?LlS+!?kr%RS&OnUJREtQ%KdRt(VMjZJkure*@=Y440XK$=K!b3mpbkoPHU`WM8>>3bm$AAsCwdO0`sq'
        'IQ(FI_UkdH@9W_AATtZF<@UV5MD6znJFq~Qu6?ErDevVBleW*eUR(XX*t?sSyc$qp!8N&|I{XQ637V@6BeyHO$mS};$n6TZn_Hj^)3+<N-rm(@n8aPV?e<0`'
        '!&L6d?Kd|n83uGOVJ=}l_Y&q3#&a)+atV{Vmt(nvvE9qDT*3_R<ybD?SI+Cl^X7@-CZl6RlIH>p_WouB4{~6(_r|~(P%+jH27G^$s9U%;Uj6$adA+kRkudRl'
        '<IBKc=J%BmJ$uYB_IqQ5fmKI37FgTxbzoc=<%Ys&V?)wzrehonY;E|`W9J&N8v^TjL(*=FV+4iKZNrEPqjO=n$8;ZpgQvHR1sz&<41Pos99Vs9ENGw8F@kQl'
        'uMGp!sgK6Ng;I}(Ir7GW409C62*Mn;VH^sRE2tf<pwTuKbeP>SqA<sXaVShKpnf>awXq<>oXIf`R?y5F3)&}D(92CX`m`NOJF1=%oN%-4D5#=u$Y%E}euqW('
        'WpnH-=;$U>!i#;b9VLoxCC@q*-O4))GP>o8<d)lg*^Z?hRZlq>UE5jEPF=y=a>cK)V`)dzQ-UH{Yexx+q$F1)N3Z#k^3H^OzbF+?Id*=PWIGeuYxNX;Ih53P'
        'lmoXzNv>q-;ZVoUgbsCjN)+naQI3R~T`e8G@Jr4+6Ef6XJS7M<+m3Q5R98y<aHwr(LWkNt<zOx4u`{8)LM{1A-@R+N93E541Q^)9hL?STiS6s=rf*CrM9{B@'
        '6d2mRhF5xlsqJfcpBI?azV0q_CUhc10St#%L+w&fVs~Xb{Bn4F3dQe-Cc>MxZ`tA1gPdY0utg<m=I~NrtAq~(w&w6CaAg7u%x~Pf2!<o*2w33}M6etl9~Sc)'
        'y@?`@0;t&$^eItMW8bE5QB-pTnW9<=-y#Ri5#)QxI1!DT4;+U2&coS9jeVct2+I*<hHwb#TMFLxIP~=WgtLzl`|g1Qz=@~t6+ZC6g40glDYyul!|N)=;pV0*'
        '7)%(B5QH#^&>|1Z5p)clWnS{xa_QOO_51lOb7bEfUX~F~F8!Ot4&NMJ+Xsy=z9Vvk;R)KqWI}M^;7Ib~dm?@pvfvEz;+rD(K4ih6<0bBkaOQZ48zUS!UVLZd'
        '!>G)N!)TtO!yvs&r1uz}KwHkmF_{v_u{<U4GD-B!^uoEB*>hyNW?@2!otWon;inTm=xAp11RaNyJ@PO-ArfSA+#}A_@*Ek+BGtq1tycB~?V&KC1s=>3w1>)s'
        'pm|!&6SN1CyM{3gPtYDF6QUTFC+Kg-Na^tVtCT%Kdniokfd}&h?SYi;VGPX^w1>`w;2XO%JVASKO0U4f@&xH2JEa2;IeUWkP&nwwgL#7X@LuV2@LsCHyzCsj'
        'mTE96I|moG!Bp%VTyO>hv2)PV7>vWt!Tae3v#@jUMykOi>>Ttl24k>uw5?zWc8>N`K`ny~RT`nSZPYS2aLORGwvAej!1f}vv~8&6)V3`XTH8h~gRN;sXl?tw'
        'mZwj=G5M2X7<PSw%P){&)OCgD!1`dgwmuOa{5KOY=K2PgnSm+S6|Tpy1~aa2aJhDva9!awux<?3)=Aai+hePZ@!CAe+JnUphHL92>j<nbhD+;>WYuqsTgwdB'
        ')=AbCST}}i>mX~iS7DxYinb~Yvrf@Yg-O;a+NdzbIz{^wW>}}-i(rER)+yShFupoPn-qpur)ZDD=;{=0(T-ZSz;+|FwvAc_+p`ZsYul)0usQo8w6r}?%V2Ac'
        'OlWNzwG1}qFhV=q|NZmd|N0960RR630PCW+A6`iS0K@cHzy'
    ),
    'solutions/I010/10_small_03.json': (
        'c-qZdORwZc72Ze6e;D;@BIS1KT{eqIk?tlEh%3a78(GzMxv!JHcExtzc|<IL4G|9^WgA667HklRbp-sGB$J;(`CWD$clVG9WHQRV^ZE06pW`Zb^+&J2_UO^3'
        's#SfgHa~c@`SHz9-~G`$Kis_8;>GTL9oN}|jvmzEs4anUv1J@he|X2Nii2g<*?mJoTf}jPm&LKxjpUy-|9tf5qwa^j@}Tds_|Ved9KpKG47Sinvshjvu7n;<'
        'v?=Py8eZ0q3;f3B&Dqr(ya2Mi)@6LB^1Y6-{Bc3v*i6^obGVzv2Tz^#XeN)btt2x<iY;Z1$l=$Y&z&O|Ip<ny1NgY0O9!u)4qlT5&;>~6$>V~(oU<6yE#Wh1'
        'SjerMBi3OlW)KN&ZBQr%-7iBZpc=s6K@BV;aznq{q9AM=uw|K`c_1aWq5U7034LW%5fZN`2->n>9s(@4;i(d6essF5pDM3XU4ql0)E^#oRohF%iOe(8)XK(W'
        '@dr^_7Wa`8fyq&Lv^*K6Q|riDMV{1~l!b{@eO9Ye%+DdMP7sW$DsAPIR%lwBj)Wt&%#v~1VnVjzl!i7sM>AZVPb!=LgB|DPv+?Gpv0o|}Gu0e#L$aoN-VeU&'
        'c7mMOO<~=#88#=pb{fxD-Bzxj4b?sDR2f%O11`tR)!R4t(c=g7hLaM2Lo5f+I5)(?)Q9oa+x{f-G~Cb?+FTki6RzIA_6>%4zIE5ux@+Ryer<i3%@UtMeMTp`'
        'A#@4f>}-moU2)8l6Kjk6%tU)-x`jmtB|6TktjOIoJ&jO=Bh+XZ2XhZ%=iVM9Ez<+Be>;Vk)R&1NnYfp^04c--WRl(^4+NMLVp88D3dy99ObU5KVUMIA`33~+'
        'l#rbg(k>zG()TEcn6JG7J()qoeVGjiFa^XEzIN8j^gvH0gJiN^<_zS$M;-_;1;hko3P`4aWC|!s0`@3`JPIK@LqAF!VhTv6=$X##x>kNAcOdpb0x=0BlR`|d'
        'H|sm?YwtjSNtV8MAi$)MObU2Z17_Asf9%aQpt@elJKB+ke8^*U9=mIb7HoJF&6u6X6!STV7wZBGb{^B&-JQekQ`~}mlRI0H7W9nl+p$?*@NoEp-Rs^hT@Qt5'
        '0pek;AV)bNb3E?`RJ-*XA6i7r2#tt#(LaGfXP>*vYEe8a6DP3igmz;^1_OeS2$#`@v{`qLj8KdsjGtKJC)PlTHGU}@zl{u(RO6SifpTh~oEkr;=1fkFpHt({'
        'MRPWz=3GV%lu-j_)Ib?EXESQfWi$tRH3ynCKl-bo{OIR2Kl(|{kN#-PkA70~p;O5WV}M=;=;eSs4)6rP697*FdL>|Am#!t|`x^p!y$4pUj;Cv;A$W!Gq#HPM'
        '$YVWUDtjIgpF`)IvM+MGE1Zg)QZ`*D!`2P^tyH$++RfFp5GUa{aO$CpohLxuN^B+oow_Q-fkU9)IIkn-P4hb9rzUqDiPP;17-uHqn1gxt7{DHL+8%Sxo+{gq'
        'dlDx>1KbuS=UWmCamI}EIg9k;0&TIF@`0Bm3~A`v^$NRg4p)F1@FmJHtPHOz!>}>}hlN}e7P6|1z}hIRjb5aUUJ@4y$0hLB+yjhT2i$V&u5kDU-rulNiyf&O'
        'lv0LUP9{Uek^~saV7=@Tz3dXb4A#rx0P)oT@k^9(Seby8iB)9+j*7S-DrTkg&Di=^vpLmY>PqdZ9ak#_X;wPkOfAnAePLF5-i%FuMk8L)h}SjZ6^&#iEMz?_'
        'WL*nc(Lz_W&~+{JvQW^KP{6Hj)_dKoG`qQ|+s)YSS0^7pW~JlJO3Ryzdftppe@;7F(au-G#n;2dFI34_REiaqVqK+JiP8B90Ji_w`*;p|uLmly$HxZ8OR%%W'
        'MaQT467+-)JxrFMFBIzC>6twT0ZXA~1v_<YQ#uEMI1TN%uwMEyhu4u;3qxgJR7=!%pMqTKzr3u#X#l;Fti~aLmmt6t5YsPqu(h4Oo}&Vy3V=Ga>^y)|!_H9w'
        'go=Z51t?d5a)*ZWQOLE>j~DQAvKn7bdZ5P?5K{om8XN%iI00s_%UT?GW7gx4Z2zrU5Bp@iB6^qxS4&$kEPb2_Oa3qxu9h0einHSbodn#w;5$G^`92PbA6M)P'
        '=@g75G%V_ATKKlhHD@JgyIipyVnbu22Ioc%t{!S|a@6DK2$7HbYz9hZpk%fpnSqiy=pP6D<13OmD0v(rOS%Ask8{MQ!(N79L_*N+5cDww%?Q`b@aTL0z2Dw{'
        '?YH-*&fb6NxA))q?fvH1`)~aAeuM7)obLUY@BNzE`=Q?ZPouq`?!Di!d%vCb{d>Lz<gr4Z<;6ZZ^ufmq40{*`co^UjfJXox1$Y$TF@VPa9tU_F;0b^y0G<SR'
        '65s^@F93KU!1F%)OMr9$*#MFO<N`<qkO?3WKpucJ09gQ%0OSBj0gwS80YLnL@B`5Yf<MLHIkxej4q2k=tjL}77wu7|<{U>|9`$g4T-=+3u62|aWfT{QPNIAJ'
        '|HFb->!*?a@R(V_I*)Z^%HpAwm8wHEvh-7<<GRJ2GlZ(l)b7w8SfkQ8Z*<6Vt;*(A5p#|xeRxz!X-$vkr^EI-*QGkl!K!G4qWKY}O?;>05B}dqB*neT@~E|?'
        'xz49Oa9re7UD~U4)Er#1Q9tH&b(y)H*qOYA6AL@);$Tg-DQjv(Urldkn)5}?v9?vhy?PowWW`}9BfMpt;}CN~0xCqniN3<)emYgz!PZXeZ|9K{rS|Hv?9ME{'
        'H-21@S4U%tvMZPgzt{C$(LkG0H|2S(8^L4Hsz~KY)CHp2I7MIT+CrAQJ685*Wr@cmtIu^n<EN97K5>_OKApkVWmz;?;9C(e%5V?}6xjb7`uN$#XdD=m<#Fss'
        'vs0$fxyk8h-9hi?uC1R;ou7-v^AoTqPrtsbIqrN|w`YDxb$&*7ex^12FRa6_GFbCd<@8&J4!_dSiSxngei<vy+&!zZSRJC_Q1LW{uzx&t`4OCjPJ9AquM+>9'
        'DfQ2P!XMKuMw!uNtZknq-+xp4M^IE2PpWAw_jAe_HvQArj+v-Dy3gt?w_`7=?iAsoJ=rX{6mqA-kcWwiWr%bv0vVu`X~DSWI8a#8Kq9HR);mPPRPJz+vR$k&'
        'XB+oHK8eKv;*^jCa}}agN>1Y)mKdcPCoxVj;#`Y_1sGFGqzZJ3aGVOE)lMZM<fGX3>m{WlIi#T^yHFy{2%<?CCpeYL-iJf9Q-~2eQ5lv=l3Gh~m>`OG!7gPi'
        'Ry(wlljKrAWcrCCnQ)2%mINvwVTibv496-ZGSGM@k~rl%7AmP4YZH5sN<u`U5~(F7JA2P&dJZRgk~`JX*Z=tCH-Gv3%P&5E@yB1>-hT7%KYa72-@f?$-@p3v'
        'uWoO@`sXKKef+x@AOHI6Pyc#*dxH>@7W~_1U;gVi-EFtGh(~=iN^MkD>SSx4y~>b$dlQ`soK}jxl`%`T<SEiYY|CIL2%%}X(+MU_5+M|lG|>zNa%V$~G*T?K'
        '1s70>r6eJdn?)<AM45V48b~V?CMjlVEO)kfgbr;n*-}j76x$f3oTP!$NsM?9(#9SYFrL`L4+18+QyO-aVJAVi=$NVa)=rG=(#St#_nB=*yBNunc10$Tb6Bs`'
        'szt~3U2e;@F!s*uc^lZsuB=tA4$tg*GSW|VeC*d1?kXfb9_$F#%~Hgcj@s*}EBwYAH`{N`rbkEJzF%2+!1A(Nje)BkeNe`tj#p@FgO5<ye5gh_LUye)Zn%$S'
        'vCF!R!L+0Wmng&LVRQY?Pi`{z%Pswv*xF6T>>CT+_-KPNt{i7qq20{zzyy5jFI~2?8NNYs$^NG2Lc5$Z>-JNdjgwoB6B`d``>|YdtnG)s&*rZ0oW{hS+dp0A'
        '9=MlU-BE$Iu5F&2?|+@zV+}p?GCQsQo|F46hqK&a^p{rlUV}j|y94usGi{63zc@0KL~cjXT~SY??!_0MeEr#{Z@r5!dTUrpnKHY#t5k$=JMOmo=bN=9Z8t{8'
        'BDq(_Wcfa_!!k>=aay!1ve#d;fByr7)&|)'
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-jH32vPSRiwFogqTy-+|8R0?ZDDL*FfcJLYIARH0F+zXj$6kOd=HR+F!tFZrsqEXl^_r{puh-F77Hz98#es!p%tu`RXwTRvrmFhRWm)+eWuww{QcqQ$FH9s'
        '|Mlh5%fnCq`2FGY)A`e{4?q2oe*EF#>G40GZvTAv^<(;IAJfC_zkYuF^6k(6vs3!x$2YV&wB4f<qBEg0Y7@FRw27TmLKmss99r$W1KNUp4~JITlhAtK%b}IF'
        'p_!S@WVkuFRL=z0Tesri%1=W>OSJdq;BxPs;M!6f4ldQ%)S-)LIk>DMc6G?TXLE3=o+;Eoy*RjXHKVKZW0fb9n}f@}cY-&)_u=4DeG<HD_2uB|WD2@kdG8E2'
        '2UmM9nc#Zwr8u}$M^_uW%JAmkQoR#A*!ysBsgADpXz$Cxm3mDC*BM#O!KFI8y0m(6aH-C&E}4<FIk;5s6l$>d;o!0xxOer_^)a|T>T+<k_m&8*Z;xgUuJ+zC'
        '!Gl(&IJn&Vy{p%Me+o{fH3ygKo#0vKOdAd^)hEG&lUWWfyF7CBD#g1oT6x+tZsjVEr58raecwC!?bgi7Z8ri-<qlxVlv+<C1AGu1v`b?332@4kVvXR7;GmxC'
        'X;$dM6Tm4`3is?rXro9|19%2FH!*#j2EYr!)u9ixliPsNPou5ZKLchXrd$TSr8{-8Sz{0!vpuI%9e?d=Rmh8hMpHw13#ioe`j<OW7g1r^VW$kfOf-Gc*;!${'
        '5gz1MW;ohTH&$N#RP*Z*%#}NE3vn@hZJgF$+|_Z}`;2%F3Vb#K%MYI&z)^wEL2#)(0j#gcxd^O_dnJGepP7xoy0%vacvRb~5L}(fLMIQ@_G-kG%b=~gUtWX2'
        '2P%7^$44rAEu!kmwuF|4rESTGpljO_`hKXmEfpfazq&2mC&g2Afm><}*CU{g@L-;o2E(=bM0hYpNsHlf1O)S|r*F}K3FcQ%?iSAs&j{C}2!r|6Q*?`)k*h7('
        'dt<m(Cs%u*J{Ydm$<<(dWsBkR+%vgKrR?CwaG5iiT-6^dEf<FCktck5di-|afoCwx`jZ<xkYJki3-xCnJpdhP-#h$U5c2|T*2*x)`t4(p6XAPnzw*VCPwVaC'
        'DWxJc0~I!9%}&eq_o%^W>nrZ>=3g!8&A^3BXw0v!jlf>XV9IraXYOdq+pW56BDW*A$d1Ke<aL8r*|8Xmyl(LJ-X_Fg`gLRW_qPfLqp;`j_+S+Fyg5G12N;Dt'
        'hbIQ3u;=i^U=;Rz<iubq_I&Wf?z7<K^TmG~#{~sbvR4K^j9WY9`I_Ok?a{eRCy==jN+;`YMMB}O4PQQ8V3zhj23_+X%-IJMwO5i}CKJPs1qM^LSH51cI>tK!'
        'Ya5bYhLa@xmamNs<4BUU=>*;p+1ilwS9F{i;dg-DHjE>Y_3Q)=Wl1j^z7CSJWCmYASZ^DK;pw{vSnrM$G^BlO7_^Lf@b&5V)TEBFPA$J3C4QpnYr~gEIXGWx'
        '6yvZB<3NlfJN}^<N7?XojGQjfcWpM>h7qO9=#F$Ou(9Fmz&Krc7}(k{qQGWyq##G8Z5Rh~WKxbi$G7+_I|{Dp8>U%3iymGdzV}W4_vts=PC>uu&^?9k0^fbj'
        'v193lCR6NabZe&|7hTCy;^>y`Sb8CsB;hT-%8n8x$*P|9j)>Zhr6Y2Q5#HWw>?mPG)3c5x##%cC{RWOpjOg0V$##_Bd6iT4tl*`VRCbj2Ke2MEUZ8V-CqKF5'
        ')OHg3NL|9zFw(K39Eo&#fuoVGorH|kT=GPhcsAQnqU5pcSqH<jvXju^x%BB_cx^`s!|R?EWQ>g+<v_;3Wb`Gx$}@~cU;I7J@4LZl^u^!c4sQ;xU+&9<FM)n>'
        'csea6fcu+I*^F-vuLJ0WFM<AW_#gmuIJ$>(UJkFO-?=2h2M!c-czHkt9gc3@T#CcvYa5KOgby;bG>6yc!v;t1pALsdgWUpb@Zd)x6P6?B6sn0rj#jAV2-4$<'
        '9*4b0Ee@~sE8+FKsJS+W*ZQ6CJ<uNxul3R5u#v#2<*tk1*OC(vf>(iYUg=u|zW_Sy8U&ZsIG^0L2TZ6$=s}X=Xwvrqo`5d*IELW}!3vWIEs9||f?lDs(fS?O'
        '+|A+j3+wE&{<<>v;_zC(QoxaZb9k)}9$({z2*-+7-x0aj1T#(&uf8dAuL@=y9$w?V2xo^^-xw9gFwf9SWF%M|2F?eszB~HhPYWl6SKlG|NSbGatB~)mP5Q8j'
        'W_V6u{g_PQVMU&9ndLe9XC35y@v%6Hc}ft<%uM0V*hMmnr|3wW_d)YCn<qrpPiOrIt)IhlbR?5QAE779Q{)<pd=J~GWuBl{$V><tkySiFuTYr~y~vwa^Ax=X'
        '86LJ%Yj}cQVKO0(VtI=EnNK3O!yhRn^8~#@W<nH2NySt28sxWcsy2%>&(Vu?CbW2w;W>H{=lKf!Se_tPFz0x%f|)1i6*33C!h^EnIeL+M%P+y(p#?^1m*C~l'
        '0wc6b(7P3wo?U`hLko<`F41qjVNiAnF1i9^vP<w@Xn`TwC1?i<jL0t0QvwELm#DHbdf5W)Mrf^#UIsss%!ANc8@(KX_9C>@F6iY9ewb>6*4pT0Q2(V6T5I2X'
        'dH%wM$-mcyIoNl&{53F)!ESI1)Ca@0`b2mR)EC30I?TUra6REHF#Y-t*XkMJHBc`M*XrbI@GI=v7_QaH)gGu1hHG_lbp+~*;ZnVkt5d5tW4Kl)S68537_Qa9'
        ')u>cq(shn16~<iWs8C_Xb&l#323+T;Okuipj;a(!Tj!`qVX$?MY81v==cq(ssCAAiw4;|nf%Zmdt&Ls=<=F?JwKjSg6lY(Amf8co3`%ntp|v)885HIygm&8h'
        '{NwL``!4_h0RR6309Q!mGkr(^0MYVxm;'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/constraint_validation.py': _define__shared_constraint_validation,
    '_shared/seeded_driver.py': _define__shared_seeded_driver,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/constraint_validation.py': _define_solver_code_constraint_validation,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

def _strict_reference_cli():
    import argparse
    import json
    import os
    from pathlib import Path
    import sys
    import time

    parser=argparse.ArgumentParser(description="Search the original frozen large instance")
    parser.add_argument("--published-instance", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--time-limit", type=float, default=3600.0)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error("Budget must be in (0, 3600]")
    if args.output.exists():parser.error("Output already exists")
    started=time.monotonic()
    cap=min(started+args.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    os.environ["BENCHMARK_INSTANCE_DEADLINE_MONOTONIC"]=str(cap)
    os.environ["BENCHMARK_STRICT_REFERENCE_RUN"]="1"
    budget=args.time_limit
    data=json.loads(args.published_instance.read_bytes())
    solver=_load_component("solver_code/solver_repaired.py")
    result=solver.commuter_probe(data, limit=budget)[1]
    result["solver_metadata"]["strict_request_seconds"]=args.time_limit
    result["solver_metadata"]["strict_process_elapsed_seconds"]=time.monotonic()-started
    tmp=args.output.with_suffix(".writing")
    tmp.write_text(json.dumps(result,ensure_ascii=False,allow_nan=False,separators=(",",":"))+"\n",encoding="utf8")
    tmp.replace(args.output)


if __name__ == '__main__':
    if '--published-instance' in _sys.argv[1:]:
        _strict_reference_cli()
        raise SystemExit(0)
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
