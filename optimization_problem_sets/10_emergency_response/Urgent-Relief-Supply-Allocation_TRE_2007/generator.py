#!/usr/bin/env python3
"""P0310: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0310'
_SOURCE_MANIFEST = {'id': 'P0310', 'solver': 'solver_code/solver.py'}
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


"""Per-instance native solve deadline, shared by building, retries and solver children."""
import os as _budget_os
import time as _budget_time


def _begin_case_budget(seconds):
    if not 0 < seconds <= 3600:
        raise ValueError("The per-instance time limit must be in (0, 3600] seconds")
    _budget_os.environ["BENCHMARK_CASE_DEADLINE"] = str(_budget_time.monotonic() + seconds)


def _case_seconds_left():
    end = _budget_os.environ.get("BENCHMARK_CASE_DEADLINE")
    if end is None:
        return 3600.
    remaining = float(end) - _budget_time.monotonic()
    if remaining <= 0:
        raise TimeoutError("The per-instance time limit was reached")
    return remaining


def _solver_memory_gb():
    # Gurobi's soft limit protects one machine's physically available memory
    # and Windows commit headroom, while retaining an available incumbent.
    if _budget_os.name == "nt":
        import ctypes
        from ctypes import wintypes
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length",wintypes.DWORD),("load",wintypes.DWORD),
                        *[(k,ctypes.c_ulonglong) for k in ("physical","free_physical","commit","free_commit","virtual","free_virtual","extended")]]
        state=MemoryStatus()
        state.length=ctypes.sizeof(state)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)):
            raise OSError("GlobalMemoryStatusEx failed")
        available=min(state.free_physical,state.free_commit)
    else:
        available=_budget_os.sysconf("SC_AVPHYS_PAGES")*_budget_os.sysconf("SC_PAGE_SIZE")
    # Leave one fifth for the serialized result, independent checks and host process.
    return max(0.01,0.8*available/1e9)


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
        _begin_case_budget=_begin_case_budget, _case_seconds_left=_case_seconds_left, _solver_memory_gb=_solver_memory_gb,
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
    global Path, __doc__, construct, entry, problem_id, problem_root, solve_generated, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    from pathlib import Path
    import sys
    from native_batch import entry

    __doc__ = """Size = disaster regions. Stock and truck limits are calibrated separately."""
    def construct(rng,n):
        if n<4:raise ValueError("use at least four regions")
        areas=[f"area{i}" for i in range(n)]
        hubs=["west","east"]
        items=["water","kits"]
        demand={a:{k:rng.randint(3,9) for k in items} for a in areas}
        x={h:{a:{k:demand[a][k]-1 if i%2==j else 0 for k in items} for i,a in enumerate(areas)} for j,h in enumerate(hubs)}
        used={h:{k:sum(row[k] for row in x[h].values()) for k in items} for h in hubs}
        vol={"water":2,"kits":1}
        cap={h:sum(used[h][k]*vol[k] for k in items) for h in hubs}
        stock={h:{k:used[h][k]+(0 if h=="west" and k=="water" else 3) for k in items} for h in hubs}
        cap["west"]+=3
        groups={"priority":areas[::2],"ordinary":areas[1::2]}
        d=dict(L=items,M=hubs,V=hubs,groups=groups,D=demand,Q=stock,Omega={"priority":3,"ordinary":1},omega_r=.9,omega_c=.1,UNV=vol,UNL=cap,NV={h:{v:int(v==h) for v in hubs} for h in hubs},CS={h:{k:1 for k in items} for h in hubs},CT={h:{a:{k:rng.randint(1,5) for k in items} for a in areas} for h in hubs},u={a:rng.randint(1,4) for a in areas},normalization={g:dict(F1_min=0,F1_max=1,F2_min=0,F2_max=10*sum(sum(demand[a].values()) for a in aa)) for g,aa in groups.items()})
        return d,dict(shipments=x),dict(witness_feasible=all(used[h][k]<=stock[h][k] for h in hubs for k in items),perturbation_rejected=used["west"]["water"]+1>stock["west"]["water"] and sum(used["east"][k]*vol[k] for k in items)+1>cap["east"],test="one extra water unit from west violates stock with spare truck space; one extra kit from east violates truck capacity with spare stock")

    def solve_generated(data, solver):
        from native_batch import load_module
        if sum(map(len, data["groups"].values())) < 5000:
            return load_module(solver).solve(data)
        import numpy as np
        import gurobipy as gp
        from gurobipy import GRB
        hubs, items, groups = data['M'],data['L'],data['groups']
        areas = [area for group in groups.values() for area in group]
        H,N,I=len(hubs),len(areas),len(items)
        if len(set(areas))!=N:raise ValueError("Area groups must be disjoint")
        dem=np.array([[data['D'][a][j] for j in items] for a in areas],dtype=float)
        inventory=np.array([[data['Q'][h][j] for j in items] for h in hubs])
        volumes=np.array([data['UNV'][j] for j in items])
        capacity=np.array([sum(data['UNL'][v]*data['NV'][h][v] for v in data['V']) for h in hubs])
        total_urgency=sum(data['Omega'].values())
        costs=np.empty((H,N,I));obj=np.empty_like(costs);constant=0.
        for h,hub in enumerate(hubs):
            for j,item in enumerate(items):
                costs[h,:,j]=np.fromiter((data['CS'][hub][item]*data['u'][a]+data['CT'][hub][a][item] for a in areas),dtype=float,count=N)
        at=0
        for g,group in groups.items():
            stop=at+len(group);want=dem[at:stop].sum()
            if want:
                limits=data['normalization'][g];lo1,hi1,lo2,hi2=[limits[k] for k in ('F1_min','F1_max','F2_min','F2_max')]
                w=data['Omega'][g]/total_urgency;wr=data['omega_r']/(hi1-lo1);wc=data['omega_c']/(hi2-lo2)
                obj[:,at:stop,:]=w*(wr/want-wc*costs[:,at:stop,:]);constant+=w*(-wr*lo1+wc*lo2)
            else:obj[:,at:stop,:]=0.
            at=stop
        # Each column has precisely demand, hub-item inventory and vehicle-volume coefficients.
        n=H*N*I;rows=np.empty((n,3),dtype=np.int32)
        rows[:,0]=np.tile(np.arange(N*I,dtype=np.int32),H)
        rows[:,1]=N*I+np.repeat(np.arange(H,dtype=np.int32)*I,N*I)+np.tile(np.arange(I,dtype=np.int32),H*N)
        rows[:,2]=N*I+H*I+np.repeat(np.arange(H,dtype=np.int32),N*I)
        vals=np.ones((n,3),dtype=float);vals[:,2]=np.tile(volumes,H*N)
        rhs=np.r_[dem.ravel(),inventory.ravel(),capacity]
        with gp.Env(empty=True) as env:
            env.setParam('Threads',1);env.setParam('TimeLimit',_case_seconds_left())
            env.setParam('SoftMemLimit',_solver_memory_gb());env.setParam('Method',1);env.start()
            # Positive uniform scaling keeps the small normalized objective differences
            # numerically meaningful under simplex feasibility and optimality tolerances.
            factor=max(1.,1/max(np.max(abs(obj)),1e-12))
            with gp.loadModel(env=env,numvars=n,numconstrs=len(rhs),modelsense=GRB.MAXIMIZE,
                    obj=obj.ravel()*factor,rhs=rhs,sense=np.full(len(rhs),b'<',dtype='S1'),
                    constr_csc=(vals.ravel(),rows.ravel(),np.arange(0,n*3+1,3,dtype=np.int32))) as model:
                model.optimize()
                if not model.SolCount:raise RuntimeError("No verified allocation; Gurobi status "+str(model.Status))
                point=np.asarray(model.getAttr('X')).reshape((H,N,I))
                shipped=point.sum(axis=1)
                violation=max(0.,float(np.max(-point)),float(np.max(point.sum(axis=0)-dem)),float(np.max(shipped-inventory)),float(np.max(shipped@volumes-capacity)))
                objective=float(np.vdot(obj,point)+constant)
                if violation>1e-5 or abs(objective-(model.ObjVal/factor+constant))>1e-6:raise ValueError("Relief LP fails resource or objective checks")
                names={f'X[{h},{a},{j}]':float(point[hi,ai,ji]) for hi,h in enumerate(hubs) for ai,a in enumerate(areas) for ji,j in enumerate(items)}
                return dict(status='optimal' if model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal',objective_value=objective,variables=names,
                            runtime_seconds=model.Runtime,validation=dict(passed=True,variables_checked=n,linear_rows_checked=len(rhs),max_violation=violation,objective_recomputed=objective),
                            solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status),
                            best_bound=model.ObjBound/factor+constant)

    if __name__=="__main__":
        entry(__file__,construct,dict(small=4,medium=16,large=500000))


# ========================================================================
# _shared/native_batch.py: complete in-file implementation
# ========================================================================
def _define__shared_native_batch():
    global Path, ROOT, TIERS, __doc__, argparse, entry, importlib, inspect, json, load_module
    global problem_id, problem_root, random, solve_file, solver_path, subprocess, sys, tempfile, write
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Generate native instances, then solve them with the solver in the local problem manifest."""
    import argparse
    import importlib.util
    import inspect
    import json
    import random
    import subprocess
    import sys
    import tempfile
    from pathlib import Path

    ROOT = Path(__file__).resolve().parent
    TIERS = ("small",) * 3 + ("medium",) * 4 + ("large",) * 3

    def write(path, value):
        with path.open("w", encoding="utf8") as stream:
            json.dump(value, stream, ensure_ascii=False, allow_nan=False, separators=(",", ":"))

    def load_module(path):
        spec = _inline_spec("local_native_solver", path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module

    def solve_file(problem, instance, output):
        adapter = load_module(problem_root(problem) / "generator.py")
        if not getattr(adapter, "NATIVE_SOLVER_REQUIRED", True):
            write(output, adapter.solve_generated(json.loads(instance.read_text("utf8"))))
            return
        folder = problem_root(problem)
        manifest = _source_manifest()
        solver = folder / manifest["solver"]
        pass
        if hasattr(adapter, "solve_generated"):
            write(output, adapter.solve_generated(json.loads(instance.read_text("utf8")), solver))
            return
        module = load_module(solver)
        if callable(getattr(module, "solve", None)):
            data=json.loads(instance.read_text("utf8"))
            param=inspect.signature(module.solve).parameters.get("time_limit")
            kwargs={"time_limit":_case_seconds_left()} if param is not None and param.default is inspect.Parameter.empty else {}
            write(output, module.solve(data,**kwargs))
        else:
            _inline_subprocess_run([sys.executable, str(solver), "--instance", str(instance),
                            "--output", str(output), "--time-limit", "3600"], check=True)

    def entry(script, construct, sizes):
        folder = Path(script).resolve().parent
        pid = problem_id(folder)
        parser = argparse.ArgumentParser()
        parser.add_argument("--tier", choices=("small", "medium", "large"))
        parser.add_argument("--seed", type=int, default=20261112)
        parser.add_argument("--size", type=int, help="problem-specific structural dimension")
        parser.add_argument("--out", type=Path, default=folder / "data_instances/generated")
        parser.add_argument("--time-limit", type=float, default=3600, help="Shared seconds per generated instance, up to 3600")
        args = parser.parse_args()
        if args.size is not None and not args.tier:
            parser.error("--size requires --tier")
        args.out.mkdir(parents=True, exist_ok=True)
        for index, tier in enumerate((args.tier,) if args.tier else TIERS, 1):
            _begin_case_budget(args.time_limit)
            n = args.size if args.size is not None else sizes[tier]
            seed = args.seed if args.tier else args.seed + index
            case_id = f"{tier}-{seed}"
            data, witness, audit = construct(random.Random(seed), n)
            if not audit["witness_feasible"] or not audit["perturbation_rejected"]:
                raise ValueError(f"{case_id}: witness or constraint sensitivity check failed")
            data["metadata"] = dict(instance_id=case_id, size=tier, scale=data.pop("_native_scale", n), seed=seed, generator=pid)
            dest = args.out / case_id
            with tempfile.TemporaryDirectory(dir=args.out) as work:
                tmp = Path(work)
                write(tmp / "instance.json", data)
                write(tmp / "witness.json", witness)
                del data, witness
                proc = _inline_subprocess_run([sys.executable, "-X", "utf8", str(Path(__file__).resolve()),
                                       pid, str(tmp / "instance.json"), str(tmp / "solution.json")],
                                      capture_output=True, text=True, encoding="utf8", errors="replace", timeout=_case_seconds_left())
                if proc.returncode or not (tmp / "solution.json").exists():
                    raise RuntimeError((proc.stdout + proc.stderr)[-2500:])
                sol = json.loads((tmp / "solution.json").read_text("utf8"))
                optimal = str(sol.get("status")).lower() == "optimal" or sol.get("status") == 2
                if sol.get("status") == "case_results":
                    optimal = bool(sol["cases"]) and all(item["status"] == "optimal" for item in sol["cases"])
                verified_feasible = (sol.get("status") in ("feasible_heuristic","time_limit","feasible_not_proven_optimal")
                                     and sol.get("validation", {}).get("passed") is True
                                     and any(sol.get(k) is not None for k in ("objective","objective_value")))
                if not (optimal or verified_feasible) or sol.get("validation", {}).get("passed") is False:
                    raise RuntimeError(str(sol)[:1800])
                write(tmp / "audit.json", audit)
                dest.mkdir(exist_ok=True)
                for f in tmp.iterdir():
                    f.replace(dest / f.name)
            print(pid, case_id, sol["status"], flush=True)

    if __name__ == "__main__":
        solve_file(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]))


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
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global GRB, checked_optimize, cli, gp, number, solve, unique

    import gurobipy as gp
    from gurobipy import GRB
    from solver_support import cli, number, unique, checked_optimize

    def solve(data):
        L=unique(data["L"],"L");M=unique(data["M"],"M");V=unique(data["V"],"V")
        groups=data["groups"];G=list(groups)
        I=unique([i for group in groups.values() for i in group],"disjoint grouped areas")
        demand={(i,l):number(data["D"][i][l],"D",0) for i in I for l in L}
        inventory={(m,l):number(data["Q"][m][l],"Q",0) for m in M for l in L}
        wr=number(data["omega_r"],"omega_r",0);wc=number(data["omega_c"],"omega_c",0)
        if abs(wr+wc-1)>1e-9:raise ValueError("weights must sum to one")
        urgency={g:number(data["Omega"][g],"Omega") for g in G}
        den=sum(urgency.values())
        if den==0:raise ValueError("Sum of urgencies must be nonzero")
        volume={l:number(data["UNV"][l],"UNV",0) for l in L}
        cap={m:sum(number(data["UNL"][v],"UNL",0)*number(data["NV"][m][v],"NV",0,integer=True) for v in V) for m in M}
        costs={(m,i,l):number(data["CS"][m][l],"CS")*number(data["u"][i],"elapsed time",0)+number(data["CT"][m][i][l],"CT")
               for m in M for i in I for l in L}
        model=gp.Model("P0310_emergency_allocation");model.Params.OutputFlag=0
        x=model.addVars(M,I,L,lb=0,name="X")
        objective=gp.LinExpr()
        bounds={}
        for g,areas in groups.items():
            total=sum(demand[i,l] for i in areas for l in L)
            if total==0:continue
            lo1,hi1,lo2,hi2=[number(data["normalization"][g][k],k) for k in ("F1_min","F1_max","F2_min","F2_max")]
            if hi1<=lo1 or hi2<=lo2:raise ValueError("Normalization intervals must be positive")
            bounds[g]=(total,lo1,hi1,lo2,hi2)
            F1=gp.quicksum(x[m,i,l] for m in M for i in areas for l in L)/total
            F2=gp.quicksum(costs[m,i,l]*x[m,i,l] for m in M for i in areas for l in L)
            objective+=(urgency[g]/den)*(wr*(F1-lo1)/(hi1-lo1)-wc*(F2-lo2)/(hi2-lo2))
        for i in I:
            for l in L:model.addConstr(gp.quicksum(x[m,i,l] for m in M)<=demand[i,l],name=f"22[{i},{l}]")
        for m in M:
            for l in L:model.addConstr(gp.quicksum(x[m,i,l] for i in I)<=inventory[m,l],name=f"23[{m},{l}]")
            model.addConstr(gp.quicksum(volume[l]*x[m,i,l] for i in I for l in L)<=cap[m],name=f"24[{m}]")
        model.setObjective(objective,GRB.MAXIMIZE);checked_optimize(model,data)
        result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
                "objective_value":model.ObjVal if model.SolCount else None}
        if model.SolCount:
            result["validation"]=model._full_constraint_validation
            result["variables"]={v.VarName:v.X for v in model.getVars()}
            result["shipments"]={m:{i:{l:x[m,i,l].X for l in L} for i in I} for m in M}
            obj=0
            for g,(total,lo1,hi1,lo2,hi2) in bounds.items():
                f1=sum(x[m,i,l].X for m in M for i in groups[g] for l in L)/total
                f2=sum(costs[m,i,l]*x[m,i,l].X for m in M for i in groups[g] for l in L)
                obj+=urgency[g]/den*(wr*(f1-lo1)/(hi1-lo1)-wc*(f2-lo2)/(hi2-lo2))
            result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-6}
        if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
        return result

    if __name__=="__main__":cli(solve)


# ========================================================================
# solver_code/solver_support.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_support():
    global CHECKS, Path, checked_optimize, cli, json, math, number, require_gurobi_feasible, sys, unique

    import json
    import math
    import sys
    from pathlib import Path

    from constraint_validation import require_gurobi_feasible

    CHECKS = []

    def number(value, label, minimum=None, strict=False, integer=False):
        if isinstance(value, bool):
            raise ValueError(f"{label} must be numeric, not boolean")
        x = float(value)
        if not math.isfinite(x):
            raise ValueError(f"{label} must be finite")
        if minimum is not None and (x <= minimum if strict else x < minimum):
            raise ValueError(f"{label} outside domain")
        if integer and x != int(x):
            raise ValueError(f"{label} must be an integer")
        return int(x) if integer else x

    def unique(values, label, nonempty=True):
        if not isinstance(values, list) or (nonempty and not values):
            raise ValueError(f"{label} must be a {'nonempty ' if nonempty else ''}list")
        names = list(map(str, values))
        if len(names) != len(set(names)):
            raise ValueError(f"{label} contains duplicate identifiers")
        return names

    def checked_optimize(model, data):
        import gurobipy as gp
        limit = 3600
        model.Params.TimeLimit = limit
        model.Params.Threads = 2
        model.Params.OutputFlag = int(bool(data.get("solver_log", False)))
        model.optimize()
        if model.SolCount:require_gurobi_feasible(model)
        info = {"status_code": model.Status, "variables": model.NumVars,
                "linear_constraints": model.NumConstrs, "quadratic_constraints": model.NumQConstrs,
                "general_constraints": model.NumGenConstrs, "runtime": model.Runtime,
                "has_incumbent": model.SolCount > 0}
        if model.IsMIP:
            for attr in ("ObjBound", "MIPGap"):
                try:
                    v = float(getattr(model, attr))
                    info[attr] = v if math.isfinite(v) else None
                except (AttributeError, gp.GurobiError):
                    pass
        if model.SolCount:
            info["complete_constraint_validation"] = model._full_constraint_validation
            variables = model.getVars()
            x = [v.X for v in variables]
            residual = 0.0
            for con in model.getConstrs():
                row = model.getRow(con)
                lhs = sum(row.getCoeff(i)*row.getVar(i).X for i in range(row.size()))
                violation = abs(lhs-con.RHS) if con.Sense == "=" else (
                    lhs-con.RHS if con.Sense == "<" else con.RHS-lhs)
                residual = max(residual, violation)
            bounds = max([0.0]+[max(v.LB-v.X, v.X-v.UB, 0) for v in variables])
            integrality = max([0.0]+[abs(v.X-round(v.X)) for v in variables if v.VType in ("B", "I")])
            obj = model.getObjective().getValue()
            info.update(objective_value=model.ObjVal, objective_recomputed=obj,
                        objective_error=abs(obj-model.ObjVal), max_linear_violation=residual,
                        max_bound_violation=bounds, max_integrality_violation=integrality,
                        solver_constraint_violation=float(model.ConstrVio),
                        primal_values={v.VarName: v.X for v in variables})
            info["passed"] = max(residual,bounds,integrality,abs(obj-model.ObjVal),
                                 model.ConstrVio) <= 1e-4
        else:
            info["passed"] = None
        CHECKS.append(info)

    def cli(solve):
        import argparse
        parser = argparse.ArgumentParser()
        parser.add_argument("input")
        parser.add_argument("--output")
        parser.add_argument("--time-limit", type=float)
        args = parser.parse_args()
        try:
            data = json.loads(Path(args.input).read_text("utf-8-sig"))
            if args.time_limit is not None:
                data["time_limit_seconds"] = args.time_limit
                for key in ("generation_time_limit", "route_generation_time_limit", "path_generation_time_limit"):
                    data[key] = min(data.get(key, args.time_limit), args.time_limit)
            CHECKS.clear()
            result = solve(data)
            result.setdefault("verification", {})["model_checks"] = CHECKS.copy()
            result["input_file"] = str(Path(args.input).resolve())
        except KeyError as exc:
            result = {"status": "Error", "error": "Missing required input field or identifier: " + str(exc), "objective_value": None}
        except Exception as exc:
            result = {"status": "Error", "error": str(exc), "objective_value": None}
        text = json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False)
        if args.output:
            target = Path(args.output)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text+"\n", "utf-8")
        print(text)
        if result.get("status", "").lower() == "error":
            raise SystemExit(2)



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/synthetic_core.json': (
        'c-oCpJx{|h5Z#gZ52wrpC1I(`2x2NlsI&{JD$6;7MPggVDTONk9XoE)YZ4(Q``*X-o$bTr1wb^9X7K8FZvVwBn#dQMNkcvoGDEE_CD(+srs5xz%#Et_r&An`'
        'iaa^VUC9ixC{!E2)WLR79F3$ayLdB5;sDje_)Lr;>6mjmG(MG>vwqH$2$UCWy*s|1QiwND8lcr;O`3E`NuSkXP88w7+F6d0vmV1KI?r&5yXC*;A9KF^>FhrO'
        'X_mHFJ?vTy-|>dfQkjw!;)hwGWdHI{hd(6SQg}X|oMCM5XCYWRqDxy{Jn~(%Q9G1Oa&(Gl`7P}`TET&<QWt3PN=RK<*tw8d6B6FU-c|;0K`ILdx$_&$081^5'
        ';H&`6G#YSf|F7Lyzbit$kN'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-oWi=HTF7@*s=pe?d`ZZemWnfq|i3R&jnF!>TYXZ=F*<KBqi&!!~uT3p;hj+jDKerXYh0fdQwy&-k($O;uVH9K`*}yF{ovNVxQruy;^*($t1ashyTf6)L%H'
        'n{VBSiqm5Ng8%=S8BA-IKlcW*0qrL%?f'
    ),
    'solutions/I001/synthetic_core.json': (
        'c-qZZOOM<{5WYvse~5e@cDwDiyUjn~1V^NumDP{x83&K;__5hdlmkTK0zybRfCP&2IKT<S4Jn8G8TR!rC_l$Dnb|BN5{yP8xvE@U^>sbId3^WIy?ahs$*L}$'
        'kMB93=2g6si8E{EnYs_UiccUqkx30`Ko0zXOh0aCiTc>cD$Y_gdfbRmn9H&RgMzB4Vb%+Ew#pNzAhKBz>CAwMR`{E2nN@Ha!Gk(R$B=4>@*+EFeOZ~5qZORy'
        '7+@>!4{c*9VyO~n5~8zFoWv=}0%hJ>_Mn!gz_4|b+FHDT6bhMa3d^i<NV?}IV>(OFU;LK=m~18EG-~6R9*97vWmTZAimJ055bHXv%G(6mx!f20*7;SIV5oRS'
        'jXius{6T>S!vczEufa;5MkjHW3}r(OhGZQp;{*$%O{xog0!6E>i#F<`<3U)bWu50)(N)7*zJh9*H6o{gruOQpaXeyEMlv-~mvQMd?>reQdX3Fc(4QX}$g^rD'
        '3y`yivV!6mwc>zG-Yb`JzJd*;o%XE_<QorD0g76GYj-WkJ=W8(pond(w_7bv@eIHpyzQ}T_xI~YZ$nXJ#U}n6ojW;wQd4~&V;E6UZ-#;xN99twe$c=Ugh{2j'
        'tBAJL5G6e$d<Mz~55mBu(rT_K<yr<>O5aFETxm=wEb#+wl`|a)Yq!b@mofr6&>%DsghL>;724-a3adaHpC|(!m-raiklD}+LS-x`!U#FKEwcncop{y((}GdW'
        'LK^zML5Exilq(WQ3QAF?JSsRf!U8w0r9^wGNsqf4li_0YT);^T4=0{O>Ic-5Zh)DFMuV2zqQLh&3&L>U6$Ug=p@mC4#(YMs?}F#zIX<`{IP2avu=cwytBXIr'
        'y87kyUvFMtzW8!Jzk2)q)yr=$zx)0C)zkU>;>DlmZ=YWL`ttnwH}m=R55HZ%`tkawujlj6h)2nMPW-5Y;vhf!kTCqquqGw9UNS?74A1s0X$ruC3S8H-p#no)'
        '#t~#mxMzS7!Ik8a0Fg}l0K(&xb2oJP2MTehpl<&3v6+zJ4YLq0&hr)H$_sp9T^1^h<;aN9(hFP+FbuKWLneqtBSEPrJd`MBd(Oryh>~~}V{hRgOHDIiJZ$dK'
        'V2LxOm5x20V)bRsMvou0utm6XWh#?1TsRS&g0A~9GTpqkPLinUHH{m$kPC>qI&PAhqI9@13_8<;`z89@v4OftzLO9@B6E~Zvcf?me9sS?Pk^n!f^lao>LOEd'
        '#~9W-?`XKj={y}+h11?r1S=?Tt?IK#CP~&0(AmVkBS9@CnP51Kh!&}F716177x(E^yAtkIx8p&*@vYcUZ@Y^V-MH`f(~}!X$_-Ry7h&l)+7<}!vZw!RsQY-<'
        'c%AQKTenGU2lLv)zjnsBk81Vm_c5}earW}E-rz=dHnG{}XuWC=QyWhIr+n>QB%E6@pzhvN96rmIob|))^3Ai0=RY5QLI^$V%M;tJ`BN03s2y+zi$~5DMLV97'
        'lu0eDWS+<ABI;<{CZ)Q22fu#<)8EwM'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/native_batch.py': _define__shared_native_batch,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/constraint_validation.py': _define_solver_code_constraint_validation,
    'solver_code/solver.py': _define_solver_code_solver,
    'solver_code/solver_support.py': _define_solver_code_solver_support,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
