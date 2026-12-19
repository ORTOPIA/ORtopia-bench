#!/usr/bin/env python3
"""P0331: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0331'
_SOURCE_MANIFEST = {'id': 'P0331', 'solver': 'solver_code/solver.py'}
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



def _set_incumbent_checkpoint(path):
    _budget_os.environ["BENCHMARK_LATEST_INCUMBENT"] = str(path)


def _save_native_incumbents(model, variables=None):
    # The native optimizer continues until convergence, its remaining time budget,
    # or a real resource stop. Atomically retain its most recent improving MIP point.
    from pathlib import Path
    import numpy as np
    from gurobipy import GRB, MVar
    target=Path(_budget_os.environ["BENCHMARK_LATEST_INCUMBENT"])
    target.parent.mkdir(parents=True,exist_ok=True)
    temp=target.with_name(target.name+".tmp")
    if variables is None:
        import gzip
        native_variables=model.getVars()
        indexes=MVar.fromlist(native_variables)
        names=target.with_name(target.stem+".names.txt.gz")
        interim=names.with_name(names.name+".tmp")
        with gzip.open(interim,'wt',encoding='utf8',compresslevel=1) as stream:
            for item in model.getAttr("VarName",native_variables):
                stream.write(item+"\n")
        interim.replace(names)
    else:
        indexes=variables
    sense=model.ModelSense
    best=[float('inf')]
    def callback(native, where):
        if where!=GRB.Callback.MIPSOL:return
        objective=native.cbGet(GRB.Callback.MIPSOL_OBJ)
        if objective*sense>=best[0]:return
        values=native.cbGetSolution(indexes)
        with temp.open('wb') as stream:
            np.savez(stream,objective=objective,bound_at_checkpoint=native.cbGet(GRB.Callback.MIPSOL_OBJBND),native_seconds=native.cbGet(GRB.Callback.RUNTIME),values=values)
        temp.replace(target)
        best[0]=objective*sense
    model.optimize(callback)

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
        _set_incumbent_checkpoint=_set_incumbent_checkpoint,_save_native_incumbents=_save_native_incumbents,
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
    global Path, __doc__, generate, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Generate schema-native benchmark data with a constructed feasible witness."""
    from pathlib import Path
    import sys
    sys.dont_write_bytecode = True
    from native_batch_runtime import run

    def generate(rng,size):
        import math
        if size<2:raise ValueError("Choose at least two delivery customers")
        D=[f"D{i}" for i in range(size)];K=[f"K{i}" for i in range(size)];L=[f"L{i}" for i in range((size+1)//2)]
        demand={i:rng.randint(1,4) for i in D+K}
        paired=size>=40 and size%2==0
        if paired:
            # Each original pickup pair shares a locker and has at least seven units.
            # A delivery carries one or two units, within the original unit-demand range.
            for i,k in enumerate(K):demand[k]=rng.choice((3,4)) if i%2==0 else 4
            for c in D:demand[c]=rng.choice((1,2))
        coords={n:(rng.randint(0,30),rng.randint(0,30)) for n in ["O"]+D+L}
        cost={i:{j:max(1,math.ceil(math.dist(x,y))) for j,y in coords.items() if j!=i} for i,x in coords.items()}
        pickup={k:L[i//2] for i,k in enumerate(K)}
        assigned=dict(zip(K,D));willing={k:sorted({c,rng.choice(D)}) for k,c in assigned.items()}
        sums={l:sum(demand[k]+demand[assigned[k]] for k in K if pickup[k]==l) for l in L}
        fleets={a:dict(capacity=max(demand.values()),cost=cost) for a in ["PF"]+["LF:"+l for l in L]}
        fleets["SUP"]=dict(capacity=max(sums.values()),cost=cost)
        return dict(lockers=L,delivery_customers=D,pickup_customers=K,depot="O",demand=demand,willing=willing,pickup_at=pickup,**({'locker_profile':'paired_mandatory_pickups'} if paired else {}),
            compensation={k:{c:round(rng.uniform(.51,.94) if c==assigned[k] else rng.uniform(1.,4.5),2) if paired else round(rng.uniform(.5,4.5),2) for c in willing[k]} for k in K},locker_capacity=sums,fleets=fleets),dict(
            occasional_couriers=assigned,supply_routes=[["O",l,"O"] for l in L],inventory_by_locker=sums),dict(
                binding_locker_capacities=len(L),occupied_couriers=len(K),supply_capacity_binding=True)

    if __name__=="__main__":
        run("P0331",{"small":2,"medium":4,"large":126},generate,"number of delivery customers")


# ========================================================================
# _shared/native_batch_runtime.py: complete in-file implementation
# ========================================================================
def _define__shared_native_batch_runtime():
    global Path, __doc__, argparse, file_json, hashlib, importlib, json, os, problem_id, problem_root
    global random, run, solver_path, subprocess, sys, tempfile
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """CLI for the P0048, P0075 and P0164 generators using the checked native solver."""
    import argparse
    import hashlib
    import importlib.util
    import json
    import os
    from pathlib import Path
    import random
    import sys
    import tempfile
    import subprocess

    def file_json(path, value):
        with path.open("w", encoding="utf-8") as fh:
            json.dump(value, fh, ensure_ascii=False, separators=(",", ":"), allow_nan=False)

    def run(pid, sizes, generate, size_name):
        parser = argparse.ArgumentParser(description=f"Generate and solve {pid} benchmark instances.")
        parser.add_argument("--scale", choices=list(sizes))
        parser.add_argument("--size", type=int, help=size_name)
        parser.add_argument("--seed", type=int, default=20261112)
        parser.add_argument("--out", type=Path, help="Fresh output directory for one case, or a batch parent")
        parser.add_argument("--time-limit", type=float, default=3600, help="Shared seconds per generated instance, up to 3600")
        parser.add_argument('--two-delivery-locker-buffer',action='store_true',help='Permit any pair of last-mile parcels after reserving capacity for mandatory locker pickups')
        args = parser.parse_args()
        if args.size is not None and not args.scale:
            parser.error("--size requires --scale")
        destination = args.out or problem_root(pid) / "data_instances/generated"
        entry = solver_path(pid)
        pass
        spec = _inline_spec("native_solver", entry)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        levels = ["small"] * 3 + ["medium"] * 4 + ["large"] * 3
        if args.scale:
            levels = [args.scale]
        for i, scale in enumerate(levels):
            _begin_case_budget(args.time_limit)
            seed = args.seed if args.scale else args.seed + int(pid[1:]) * 100 + i
            size = args.size or sizes[scale]
            folder = destination if args.scale and args.out else destination / (f"{scale}-{seed}" if args.scale else f"I{i+1:03}")
            _set_incumbent_checkpoint(folder.parent / (folder.name+".latest-incumbent.npz"))
            if folder.exists():
                raise FileExistsError(f"Choose a fresh output location: {folder}")
            args_for_generator = (random.Random(seed), size, module) if pid=="P0364" else (random.Random(seed), size)
            data, witness, audit = generate(*args_for_generator)
            if args.two_delivery_locker_buffer:
                if data.get('locker_profile')!='paired_mandatory_pickups':raise ValueError('Shared pickup-pair locker data required')
                buffers=sorted((data['demand'][j] for j in data['delivery_customers']),reverse=True)[:2]
                mandatory={l:sum(data['demand'][k] for k in data['pickup_customers'] if data['pickup_at'][k]==l) for l in data['lockers']}
                data['locker_capacity']={l:v+sum(buffers) for l,v in mandatory.items()}
                data['fleets']['SUP']['capacity']=max(data['locker_capacity'].values())
                audit['binding_locker_capacities']=sum(witness['inventory_by_locker'][l]==v for l,v in data['locker_capacity'].items())
                audit['supply_capacity_binding']=max(witness['inventory_by_locker'].values())==data['fleets']['SUP']['capacity']
            if pid in ("P0209","P0197"):
                data["metadata"].update(seed=seed, size=scale, instance_id=f"{pid}-{scale}-{seed}")
            if pid in ("P0197","P0435"):
                model = module.build(data)[1 if pid=="P0197" else 0]
                model.Params.OutputFlag = 0
                module.checked_optimize(model)
                if not model.SolCount:
                    raise ValueError(f"Native solve returned no incumbent for {pid}")
                result = dict(status=module.status_name(model.Status),objective_value=model.ObjVal,
                              decision_values={v.VarName:v.X for v in model.getVars()},
                              validation=model._full_constraint_validation, best_bound=model.ObjBound)
                model.dispose()
            elif pid == "P0429":
                with tempfile.TemporaryDirectory() as invocation:
                    input_path = Path(invocation) / "instance.json"
                    output_path = Path(invocation) / "solution.json"
                    file_json(input_path, data)
                    _inline_subprocess_run([sys.executable, str(entry), "--instance", str(input_path), "--output", str(output_path), "--time-limit", "120"], check=True)
                    result = json.loads(output_path.read_text(encoding="utf-8"))
            elif pid in ("P0414","P0213","P0353","P0363","P0183"):
                result = module.solve(data,_case_seconds_left())
            elif pid=="P0360":
                result = module.solve(data,1.5)
            elif pid=="P0364":
                result = module.solve(data,60)
                if len(result["scenarios"])==1 and result["validation"]["passed"]:
                    result["objective_value"] = result["scenarios"][0]["objective"]
                    result["status"] = "feasible_policy_evaluated"
            else:
                result = module.solve(data)
            if "objective_value" not in result and "objective" in result:
                result["objective_value"] = result["objective"]
            if result.get("objective_value") is None or not (result.get("verification") or result.get("validation") or {}).get("passed"):
                raise RuntimeError(f"Failed native solve: {str(result)[:1500]}")
            check = result.get("full_constraint_validation") or result.get("validation") or result.get("verification", {}).get("coded_model")
            if not check or not check.get("passed"):
                raise RuntimeError(f"Missing full constraint check: {str(check)[:500]}")
            audit.update(problem=pid, scale=scale, seed=seed, size=size, size_parameter=size_name,
                         generator_sha256=hashlib.sha256(_SCRIPT.read_bytes()).hexdigest(),
                         full_constraint_check_passed=True, solver_status=result["status"])
            folder.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=folder.parent) as temp:
                stage = Path(temp) / "case"
                stage.mkdir()
                for name, content in (("instance", data), ("witness", witness), ("audit", audit), ("solution", result)):
                    file_json(stage / f"{name}.json", content)
                os.rename(stage, folder)
            print(f"{pid} {folder.name} {scale} {result['status']} {result['objective_value']}", flush=True)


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
        L=unique(data["lockers"],"lockers",False);D=unique(data["delivery_customers"],"delivery_customers")
        K=unique(data["pickup_customers"],"pickup_customers",False);o=str(data["depot"])
        if len(set(L+D+K+[o]))!=len(L+D+K+[o]):raise ValueError("Node identifiers must be disjoint")
        q={c:number(data["demand"][c],"demand",0,strict=True) for c in D+K}
        S={k:unique(data["willing"][k],"willing",False) for k in K}
        for k in K:
            if not set(S[k])<=set(D) or str(data["pickup_at"][k]) not in L+[o]:raise ValueError("Invalid OC customer or pickup point")
        model=gp.Model("P0331_complete_two_echelon");model.Params.OutputFlag=0
        z=model.addVars(D,vtype=GRB.BINARY,name="zPF")
        zl=model.addVars(L,D,vtype=GRB.BINARY,name="zLF")
        zs=model.addVars(L,vtype=GRB.BINARY,name="zSUP")
        w={(c,k):model.addVar(vtype=GRB.BINARY,name=f"w[{c},{k}]") for k in K for c in S[k]}
        dl={l:gp.quicksum(q[k]+gp.quicksum(q[c]*w[c,k] for c in S[k]) for k in K if str(data["pickup_at"][k])==l)+gp.quicksum(q[c]*zl[l,c] for c in D) for l in L}
        for c in D:model.addConstr(z[c]+gp.quicksum(zl[l,c] for l in L)+gp.quicksum(w[c,k] for k in K if c in S[k])==1)
        for k in K:model.addConstr(gp.quicksum(w[c,k] for c in S[k])<=1)
        for l in L:model.addConstr(dl[l]<=number(data["locker_capacity"][l],"locker_capacity",0)*zs[l])
        routes={};costs=[]
        fleets=[("PF",o,D,z,{c:q[c]*z[c] for c in D}),("SUP",o,L,zs,dl)]
        fleets += [("LF:"+l,l,D,{c:zl[l,c] for c in D},{c:q[c]*zl[l,c] for c in D}) for l in L]
        for label,base,J,visit,demand in fleets:
            f=data["fleets"][label];cap=number(f["capacity"],"capacity",0,strict=True)
            nodes=[base]+J;A=[(i,j) for i in nodes for j in nodes if i!=j]
            x=model.addVars(A,vtype=GRB.BINARY,name="x"+label)
            y=model.addVars(A,lb=0,name="y"+label)
            for i in J:
                model.addConstr(gp.quicksum(x[i,j] for j in nodes if j!=i)==visit[i])
                model.addConstr(gp.quicksum(x[j,i] for j in nodes if j!=i)==visit[i])
                model.addConstr(gp.quicksum(y[j,i]-y[i,j] for j in nodes if j!=i)==demand[i])
                model.addConstr(y[i,base]==0)
            model.addConstr(gp.quicksum(x[base,j]-x[j,base] for j in J)==0)
            model.addConstr(gp.quicksum(y[j,base]-y[base,j] for j in J)==-gp.quicksum(demand.values()))
            for i,j in A:
                model.addConstr(y[i,j]<=cap*x[i,j])
                costs.append((number(f["cost"][i][j],"arc cost",0),x[i,j]))
            routes[label]=(x,y)
        costs += [(number(data["compensation"][k][c],"compensation",0),v) for (c,k),v in w.items()]
        if len(D)>=100 or data.get('locker_profile')=='paired_mandatory_pickups':
            # Start at the generator's courier and depot-supply routes; Gurobi can improve them.
            assigned=dict(zip(K,D))
            if len(assigned)==len(D) and all(c in S[k] for k,c in assigned.items()):
                model.update()
                initial={}
                for k,c in assigned.items():
                    initial[w[c,k].VarName]=1.
                xx,yy=routes['SUP']
                for locker in L:
                    qty=sum(q[k]+q[assigned[k]] for k in K if str(data['pickup_at'][k])==locker)
                    if qty:
                        initial[zs[locker].VarName]=1.
                        initial[xx[o,locker].VarName]=initial[xx[locker,o].VarName]=1.
                        initial[yy[o,locker].VarName]=qty
                variables=model.getVars()
                model.setAttr('Start', variables, [initial.get(v.VarName,0.) for v in variables])
        model.setObjective(gp.quicksum(c*v for c,v in costs),GRB.MINIMIZE);checked_optimize(model,data)
        result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
        if (len(D)>=100 or data.get('locker_profile')=='paired_mandatory_pickups') and model.SolCount:
            import math
            result.update(raw_status=model.Status,best_bound=model.ObjBound if math.isfinite(model.ObjBound) else None,mip_gap=model.MIPGap if math.isfinite(model.MIPGap) else None,runtime_seconds=model.Runtime)
            result['native_resource_limits']={'soft_memory_gb':model.Params.SoftMemLimit,'requested_case_seconds':3600,'remaining_native_seconds':model.Params.TimeLimit}
            lower=getattr(model,'_original_cost_bound',None)
            if lower is not None and abs(lower-model.ObjVal)<1e-6:result.update(status='Optimal',best_bound=lower,mip_gap=0.,original_cost_bound=lower)
            elif model.Status==GRB.MEM_LIMIT: result['status']='feasible_memory_limit'
            elif model.Status==GRB.TIME_LIMIT: result['status']='feasible_time_limit'
        if model.SolCount:
            result["validation"]=model._full_constraint_validation
            result["variables"]={v.VarName:v.X for v in model.getVars()}
            result["fleet_arcs"]={a:[{"from":i,"to":j,"load":y[i,j].X} for (i,j),v in x.items() if v.X>0.5] for a,(x,y) in routes.items()}
            result["oc_assignments"]=[[c,k] for (c,k),v in w.items() if v.X>0.5]
            obj=sum(c*v.X for c,v in costs)
            result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-5}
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
        large = len(data.get("delivery_customers", [])) >= 100 or data.get("locker_profile")=="paired_mandatory_pickups"
        limit = _case_seconds_left()
        model.Params.TimeLimit = limit
        model.Params.Threads = 1 if large else 2
        if large: model.Params.SoftMemLimit = _solver_memory_gb()
        model.Params.OutputFlag = int(bool(data.get("solver_log", False)))
        if large:
            model.Params.TimeLimit=max(.001,_case_seconds_left()-60)
            if data.get('locker_profile')=='paired_mandatory_pickups':
                from locker_fleets import cost_bound
                bound=cost_bound(data)
            else:bound=None
            if bound is not None:
                def certified(native,where):
                    if where==gp.GRB.Callback.MIPSOL and abs(native.cbGet(gp.GRB.Callback.MIPSOL_OBJ)-bound)<1e-6:native.terminate()
                model._original_cost_bound=bound
                model.optimize(certified)
            else:_save_native_incumbents(model)
        else:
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
        'c-rlgO;5ux42JJW{0FP&f;MSf%6%selO|3GO_A$C)HI1wcTiRP?<DKTl8OVIp(p$G<JYMr_qR6ynKD?BYqA1fLLQVX1h4s}T#}L}a@_&jhE1K47?W0F)!J{l'
        'Ds{AmeK9lHB-BEeUg>As0@nH5>yr?l2l_)QCG}f`SJz4NoBXt>XMCFAMc4SNBZa26q#MD~=mpqE_64l&ABOxKbq{+yps)fZcaeee@g^dViin#C*lp7hSBp)4'
        'RZYV&24R6oK8{-FiG<VshVL9zFL-KTerJF`F;EMGDI9~zFxx-x{`cUyr){DB^djQRb>>7`Xryqi`%d#au|x>Bs)*@MYTGiLgp%duaN#IFxpnji+Augm-|wgd'
        's;zVqg#s%qIq<ab$M0u-0R`avDg'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-jHz02lusiwFoZq~K}-|8R0?ZDDL*FfcJLYIARH0F2VT4uUWc2k_m*cOW-6hJyIP128d=7^jAzRtDk;iADqo?=DOp2Ptl(`Tg&%JzA*rBi9$qo)D@Q^5UA+'
        '5IU}KpwRcM|AbExDU(8fQfYh*NAAY$#1Bh~<4B>fa*y)UIZ-&$a;$x#-^z%a4Q~mq`>{*=Bmv__ls3L2yjiZkXMCahfete~ODU`mbL1XbedZ<IX*1WrV*$wn'
        'XupA^o2}z0#HC+B`jdoVL-7P%ar0M?V3L^Yk#_6V7XSeN{{sL$rC;F=0{{RV4{VD'
    ),
    'solutions/I001/synthetic_core.json': (
        'c-qZZ%W51)6x|#A52n`>xw@<R<qr@93=xE^G^VJ>?NQq`UE_Yp8W}GVLpCuXkVOIs#*am^O2{tYg?}cJ?7v7=zh~4VE5wk17->%3K7H=3TeprL-@I|_mQ$3h'
        'tP1DOE$6dUnJ$@fW;L$)eGp}O4D^_(3QT~v=Qm3RNF^&%of-78g$%f2MFG+PWnRIo1%+O&6qG;{ol~JDNV+tiYAdXS6ABNj)DS}^fUa_VTyrH%6@3((tc;=>'
        'Z(mw#$y3G^*bLlY*5fM8faO+oIDii;CUYZP7#t1o0y4;%+5`)2DN*zNNuSUWhzI|z1gV!S&1kK}uH#^+c2<<RSuAO}UV$lim6gS{v^Jz;w#@{#G?ZEyxn`>@'
        '4Sa(9Zo#}87Le1O0ZVp5k5jF>_Cb4H!cM|cWg4VTtkFIyN4;9*weZ7x9av>WwOZ-C>52hgLV2Vu<m6y`uqrKaU!H=pOwuOj!m-ah={kETPuJL|2m6QO-lo*k'
        'yZeV~b_xCbi-SXDL3aQj9g5k5E$qZl>PwGXRLt}ix}J<(PsW~D0eZGAp@vlxJ%ZPxXm1Nvm$~om-%%4uH@IkM#tL`Dueahy)lU>aNm(w&<v-Zp*jXdae(!p;'
        '?`->cu9tSpwKE%`rM8&bz?5dPNxB1{%&uZo6O4L_5ses|KYHOd?K+cD!dg%>HPc15gyx{OdG+ZzVt9-5z-cM%uX}C7LY^k6*dE4dCSe8U!;FG{kdH?A_Picx'
        '8V!+ldK+q*SDW<aMA71id46DPAt8uE9QhI<=_g?%kmm--_me0|T#qLa;xYJ`NX%mv3+@vU`*9ROh(Z#Ffiu1c23p2LE@kMtCMt*%!lM{tpT)>yo`8f!LUNP@'
        'G9c2th;byOBoT3A97;d*-JZ74$`oqE%sql!5ebOG2wY&;i@hY2grFcogyX;uV(f8-Sx7ibum~a{fUqbg2smRsa}LKTJQ_0xNzA>-6>bs{9{LHwEWiN~Vd&#T'
        '`jTMAjbzRfOXvAWGE*evaW@9c2WER)4!pwzKmX&acfY*;>&@$n7hlfj@7{j*?&Y(KZ+|~~^>jWzfAQzp+o$KhzC3&W&3yj;hu_}6`tkiwU(e?U2xE6XM?P&z'
        'vA0@(%rg8-S)-O4tVJtPkOXWM!8BC@Jn%eh3JlWqNazItLm`$xP!w_&G6aYb;R8fCbi>eO6MiI#T?aL{O{-1DM4EEMK6u#YB(w#K5|6}OL`gu96buKR5g5lF'
        'Gr<u`Oi<*yIKl?u&i1XEE`h3anVPd@uB}Wq*E{NGXL*zZt5L6mGShw98n^VcE*mvQi)Bo$jm4mF0-|b1!`N>nl~UB6HDP>K&K5wMKDJ4Xt8{x~7&M`K_Y1=}'
        'VL6(6d(sAiVk?7=vO;?<LT3LwWPXtVlitKEs$BE5v5AApnH>0?m2~P&qP^KHA888aQ8fr{#z1X#Yaco)VK*V_LiN7G9j{Iq-gap!-)?qa%lvki%5^Mo8#`r$'
        'ul9FWIMOS9=@ssD%A;=IrMoQi|5xlzbKURhhb;EBa+|W-yG-|_&RzbxUH*^_?+(yTGu|1Xt1S5_X4{yzOFQg&_x68k(l1xSnKn1gW@l#T9O-fxY8P+5KY#x7'
        '?N1SMZ?|1(&YAt6ml~)ZY<r7SXP1L(24=tiOSW32*@89}Y|~2JykUO+2CIiKCI'
    ),
}

def _define_locker_fleets():
    global np,math,cost_bound,names,check_canonical,check_submission
    """Physical row replay and cost certificate for the two-echelon locker/courier model."""
    import math
    import numpy as np


    def cost_bound(data):
        L=data['lockers'];D=data['delivery_customers'];K=data['pickup_customers'];q=data['demand'];root=data['depot'];sup=data['fleets']['SUP'];loc=data['pickup_at'];assigned=dict(zip(K,D))
        if len(L)<2 or not len(D)==len(K) or len(set(loc.values())-set(L)):return None
        minimums=sorted(sum(q[c] for c in K if loc[c]==l) for l in L)
        if minimums[0]<=0 or sum(minimums[:2])<=sup['capacity'] or any(d not in data['willing'][k] for k,d in assigned.items()):return None
        designated={d:data['compensation'][k][d] for k,d in assigned.items()}
        if any(fee<designated[d] for k,choices in data['compensation'].items() for d,fee in choices.items()):return None
        # Every professional or local delivery has a paid incoming arc of its own.
        # The same shared cost table is often referenced by every fleet in generated data.
        uncovered=set()
        for l,base in [('PF',root),*[(f'LF:{l}',l) for l in L]]:
            costs=data['fleets'][l]['cost'];ident=id(costs)
            if ident not in uncovered:
                if any(costs[i][d]<designated[d] for i in D for d in D if i!=d):return None
                uncovered.add(ident)
            if any(costs[base][d]<designated[d] for d in D):return None
        return math.fsum([sup['cost'][root][l]+sup['cost'][l][root] for l in L]+list(designated.values()))


    def names(data):
        L,D,K,o=(data[k] for k in ('lockers','delivery_customers','pickup_customers','depot'))
        for d in D:yield f'zPF[{d}]'
        for l in L:
            for d in D:yield f'zLF[{l},{d}]'
        for l in L:yield f'zSUP[{l}]'
        for k in K:
            for d in data['willing'][k]:yield f'w[{d},{k}]'
        for fleet,b,clients in [('PF',o,D),('SUP',o,L),*[(f'LF:{l}',l,D) for l in L]]:
            nodes=[b]+clients
            for v in ('x','y'):
                for i in nodes:
                    for j in nodes:
                        if i!=j:yield f'{v}{fleet}[{i},{j}]'


    def check_canonical(data,candidate):
        L,D,K,o=(data[k] for k in ('lockers','delivery_customers','pickup_customers','depot'));q=data['demand'];offers=data['willing'];z=candidate['variables'];worst=0.;count=0;rows=0;cost=0.
        try:
            def read(key,binary=False):
                nonlocal count,worst
                val=z[key];count+=1
                if type(val) not in (float,int) or not math.isfinite(val):raise ValueError('Nonfinite decision '+key)
                worst=max(worst,-val)
                if binary:worst=max(worst,val-1,abs(val-round(val)))
                return val
            def eq(gap):
                nonlocal worst,rows
                worst=max(worst,abs(gap));rows+=1
            pf={d:read(f'zPF[{d}]',True) for d in D};lf={l:{d:read(f'zLF[{l},{d}]',True) for d in D} for l in L};sup={l:read(f'zSUP[{l}]',True) for l in L};served={d:0. for d in D};demand={l:sum(q[d]*lf[l][d] for d in D) for l in L}
            for k in K:
                items={d:read(f'w[{d},{k}]',True) for d in offers[k]};worst=max(worst,sum(items.values())-1);rows+=1
                for d,w in items.items():served[d]+=w;cost+=data['compensation'][k][d]*w
                if data['pickup_at'][k] in demand:demand[data['pickup_at'][k]]+=q[k]+sum(q[d]*w for d,w in items.items())
            for d in D:eq(pf[d]+sum(lf[l][d] for l in L)+served[d]-1)
            for l in L:worst=max(worst,demand[l]-data['locker_capacity'][l]*sup[l]);rows+=1
            jobs=[('PF',o,D,pf,{d:q[d]*pf[d] for d in D}),('SUP',o,L,sup,demand)]+[(f'LF:{l}',l,D,lf[l],{d:q[d]*lf[l][d] for d in D}) for l in L]
            for fleet,base,clients,visit,amount in jobs:
                nodes=[base]+clients;f=data['fleets'][fleet];C=len(nodes);xx=np.zeros((C,C));yy=np.zeros((C,C));cc=np.zeros((C,C))
                for ia,i in enumerate(nodes):
                    for jb,j in enumerate(nodes):
                        if i==j:continue
                        xx[ia,jb]=read(f'x{fleet}[{i},{j}]',True);yy[ia,jb]=read(f'y{fleet}[{i},{j}]');cc[ia,jb]=f['cost'][i][j]
                worst=max(worst,float(np.max(yy-f['capacity']*xx)));rows+=C*(C-1);cost+=float(np.sum(xx*cc))
                departures=xx.sum(axis=1);arrivals=xx.sum(axis=0);balance=yy.sum(axis=0)-yy.sum(axis=1)
                for j,client in enumerate(clients,1):eq(departures[j]-visit[client]);eq(arrivals[j]-visit[client]);eq(balance[j]-amount[client]);eq(yy[j,0])
                eq(departures[0]-arrivals[0]);eq(balance[0]+sum(amount.values()))
            if len(z)!=count:raise ValueError('Missing or additional coordinates')
            obj=candidate.get('objective_value')
            if obj is not None:
                if type(obj) not in (int,float) or not math.isfinite(obj):raise ValueError('Nonfinite reported objective')
                worst=max(worst,abs(obj-cost))
            return dict(passed=bool(worst<=1e-5),max_violation=float(worst),objective_recomputed=cost,variables_checked=count,constraints_checked=rows)
        except (KeyError,ValueError,TypeError,IndexError) as exc:return dict(passed=False,error=str(exc))


    def check_submission(data,candidate,ctx):
        source=next((s for s in ('decision_values','primal_values','variable_values','variables') if s in candidate),'variables');values=candidate.get(source)
        if not isinstance(values,dict) or ctx['name_map'].get('variables') or not all(k in values for k in names(data)):
            from field_alignment import align_variable_values
            keys=list(names(data));aligned=align_variable_values(ctx,keys,values,source);values=aligned if isinstance(aligned,dict) else dict(zip(keys,aligned,strict=True))
        if 'variables' in candidate and source!='variables' and candidate['variables']!=values:return dict(passed=False,error='Conflicting locker-fleet decision forms')
        result=check_canonical(data,dict(candidate,variables=values))
        if result['passed'] and ctx['export_values']:ctx['exported_values']=values
        return result


_COMPONENTS = {
    'solver_code/locker_fleets.py':_define_locker_fleets,
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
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
