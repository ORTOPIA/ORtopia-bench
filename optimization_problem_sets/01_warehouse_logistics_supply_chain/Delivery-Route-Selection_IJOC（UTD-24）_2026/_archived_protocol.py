#!/usr/bin/env python3
"""P0433: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0433'
_SOURCE_MANIFEST = {'id': 'P0433', 'solver': 'solver_code/solver.py'}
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
        _begin_case_budget=_begin_case_budget,_case_seconds_left=_case_seconds_left,_solver_memory_gb=_solver_memory_gb,_set_incumbent_checkpoint=_set_incumbent_checkpoint,_save_native_incumbents=_save_native_incumbents,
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
    global Path, __doc__, construct, entry, problem_id, problem_root, solver_path, sys, solve_generated
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    from pathlib import Path
    import sys
    from native_batch import entry

    __doc__ = """Size = number of customers. Cover equalities are fixed by the source model."""
    def make_sparse_partition(rng,n):
        import numpy as np
        import route_incidence_check as codec
        # Preserve route construction order and all randomness of the dense generator.
        nblocks=(n+1)//2;nr=nblocks+4*n;lengths=np.empty(nr,dtype=np.uint8)
        lengths[:nblocks]=2
        if n%2:lengths[nblocks-1]=1
        lengths[nblocks:nblocks+n]=1
        customer_order=list(range(n));rng.shuffle(customer_order)
        flat=np.empty(2*n+15*n,dtype=np.int32);flat[:n]=customer_order;flat[n:2*n]=np.arange(n)
        k=2*n;population=range(n)
        for col in range(nblocks+n,nr):
            size=rng.randint(2,min(5,n));group=rng.sample(population,size);lengths[col]=size;flat[k:k+size]=group;k+=size
        prices=np.empty(nr,dtype=np.uint16)
        for col,count in enumerate(lengths):
            prices[col]=round(round(3+int(count)*rng.uniform(2,8),3)*1000)
        if n>=200:
            from route_dual_prices import calibrate
            calibrate(rng,n,lengths,flat[:k],prices)
        enc=dict(encoding='csc-index-v1',byte_order='little',compression='zlib+base64',customer_count=n,route_count=nr,
                 customer_id_format='v{zero_based_index}',route_id_format='r{zero_based_index}',route_lengths=codec.encode(lengths,'u1'),
                 customer_indices=codec.encode(flat[:k],'<i4'),route_costs_in_thousandths=codec.encode(prices,'<u2'))
        counts=np.bincount(flat[:n],minlength=n);valid=bool(np.all(counts==1))
        return dict(sparse_route_data=enc,route_cost_profile='customer_charge_partition'),{'selected_route_indices':list(range(nblocks)),'omitted_lambda':0},dict(witness_feasible=valid,perturbation_rejected=bool(counts[flat[0]]==1),test='The selected two-customer blocks partition all customers. Removing the first selected route leaves its first customer uncovered.')


    def solve_generated(data,solver):
        import route_incidence_check as codec
        if 'sparse_route_data' not in data:
            import json,sys,tempfile
            from pathlib import Path
            with tempfile.TemporaryDirectory() as work:
                inp=Path(work)/'instance.json';out=Path(work)/'solution.json';inp.write_text(json.dumps(data),encoding='utf8')
                _inline_subprocess_run([sys.executable,str(solver),'--instance',str(inp),'--output',str(out),'--time-limit',str(_case_seconds_left())],check=True)
                return json.loads(out.read_bytes())
        import gurobipy as gp
        import numpy as np
        from gurobipy import GRB
        if data.get('route_cost_profile')=='customer_charge_partition':
            from route_dual_prices import solve_priced
            projected=solve_priced(data,codec,_case_seconds_left,_solver_memory_gb)
            if projected is not None:return projected
        n,nr,ip,ix,c=codec.decode_column_data(data);start=np.zeros(nr);start[:(n+1)//2]=1
        # All variables and every original customer-cover row reach the native solver.
        with gp.Env(empty=True) as env:
            env.setParam('Threads',1);env.setParam('SoftMemLimit',_solver_memory_gb());env.setParam('TimeLimit',_case_seconds_left());env.start()
            with gp.loadModel(env=env,numvars=nr,numconstrs=n,modelsense=GRB.MINIMIZE,obj=c.astype(float)/1000,
                              vtype=np.full(nr,b'B',dtype='S1'),rhs=np.ones(n),sense=np.full(n,b'=',dtype='S1'),
                              constr_csc=(np.ones(len(ix)),ix,ip)) as model:
                coords=gp.MVar.fromlist(model.getVars());coords.Start=start;model.Params.MIPGap=0;model.Params.TimeLimit=max(.001,_case_seconds_left()-35);_save_native_incumbents(model,coords)
                if not model.SolCount:raise RuntimeError('Gurobi returned no complete route partition, status '+str(model.Status))
                x=coords.X
                if np.max(abs(x-np.rint(x)))>=1e-6:raise ValueError('Incomplete integer route partition')
                ret=dict(status='optimal' if model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal',objective_value=model.ObjVal,variables={'lambda':np.rint(x).astype(np.uint8).tolist()},
                         best_bound=model.ObjBound if np.isfinite(model.ObjBound) else None,mip_gap=model.MIPGap if np.isfinite(model.MIPGap) else None,runtime_seconds=model.Runtime,
                         solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status,soft_memory_gb=model.Params.SoftMemLimit))
                ret['validation']=codec.check_canonical(data,ret)
                if not ret['validation']['passed']:raise ValueError(str(ret['validation']))
                return ret

    def construct(rng, n):
        if n>=200:return make_sparse_partition(rng,n)
        if n < 4:
            raise ValueError("at least four customers required")
        customers = [f"v{i}" for i in range(n)]
        shuffled = customers.copy()
        rng.shuffle(shuffled)
        blocks = [shuffled[i:i+2] for i in range(0,n,2)]
        selected = [f"r{i}" for i in range(len(blocks))]
        routes = blocks + [[v] for v in customers] + [rng.sample(customers,rng.randint(2,min(5,n))) for _ in range(3*n)]
        ids = [f"r{i}" for i in range(len(routes))]
        incidence = {v:{r:int(v in group) for r,group in zip(ids,routes)} for v in customers}
        use = {r:int(r in selected) for r in ids}
        counts = {v:sum(row[r]*use[r] for r in ids) for v,row in incidence.items()}
        probe = {v:c-incidence[v][selected[0]] for v,c in counts.items()}
        data = dict(V=customers,R=ids,a=incidence,c={r:round(3+len(g)*rng.uniform(2,8),3) for r,g in zip(ids,routes)})
        return data,{"lambda":use},{"witness_feasible":all(c==1 for c in counts.values()),"perturbation_rejected":0 in probe.values(),"test":"drop selected route; at least one customer's exact cover fails"}

    if __name__ == "__main__":
        entry(__file__,construct,dict(small=8,medium=22,large=1000000))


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
        with path.open("w",encoding="utf8") as stream:
            json.dump(value,stream,ensure_ascii=False,allow_nan=False,separators=(",",":"))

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
            kwargs={"time_limit":120} if param is not None and param.default is inspect.Parameter.empty else {}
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
        parser.add_argument("--time-limit",type=float,default=3600,help="Shared seconds per generated instance")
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
            _set_incumbent_checkpoint(args.out/(case_id+".latest-incumbent.npz"))
            with tempfile.TemporaryDirectory(dir=args.out) as work:
                tmp = Path(work)
                write(tmp / "instance.json", data)
                write(tmp / "witness.json", witness)
                del data,witness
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
# solver_code/selected_model_check.py: complete in-file implementation
# ========================================================================
def _define_solver_code_selected_model_check():
    global __doc__, check_partition, math
    __doc__ = """Independent check of every selected set-partitioning equation and domain."""
    import math

    def check_partition(incidence, costs, values, objective_value, tolerance=1e-5):
        errors=[];maximum=0.;checks=0
        if len(values)!=len(costs) or any(len(row)!=len(costs) for row in incidence):
            return {"passed":False,"errors":["missing/mismatched decision dimension"]}
        def test(name, violation):
            nonlocal maximum,checks
            checks+=1
            if not math.isfinite(violation): errors.append({"constraint":name,"violation":"nonfinite"});return
            maximum=max(maximum,violation)
            if violation>tolerance:errors.append({"constraint":name,"violation":violation})
        for j,x in enumerate(values):
            if not isinstance(x,(int,float)) or not math.isfinite(x):test("binary[%s]"%j,float("inf"));continue
            test("binary[%s]"%j,max(0.,-x,x-1,abs(x-round(x))))
        if not errors:
            for i,row in enumerate(incidence):test("exact_partition[%s]"%i,abs(math.fsum(a*x for a,x in zip(row,values))-1))
            objective=math.fsum(c*x for c,x in zip(costs,values));test("objective",abs(objective-objective_value))
        else:objective=None
        return {"passed":not errors,"complete_for_selected_tex":True,"checked":checks,"max_violation":maximum,"errors":errors,"objective_recomputed":objective,"tolerance":tolerance,"groups":["exact_partition","binary_domain","objective"]}


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global GRB, Path, argparse, benchmark_tools, check_partition, checked_optimize, coefficient_statistics, exc, gp, json
    global main, math, quality, remaining, set_budget, status_name, sys, time, validate_instance, write_result
    from pathlib import Path
    import sys
    benchmark_tools = _ROOT
    pass
    pass
    #!/usr/bin/env python3
    import argparse
    import json
    import math
    import sys
    import time

    import gurobipy as gp
    from gurobipy import GRB
    from constraint_validation import checked_optimize
    from selected_model_check import check_partition

    def validate_instance(data):
        if not isinstance(data, dict):
            raise ValueError("Input instance must be a JSON object")

        if "metadata" not in data:
            raise ValueError("Missing required field: metadata")
        metadata = data["metadata"]
        if not isinstance(metadata, dict):
            raise ValueError("Field metadata must be an object")

        for field in ("instance_id", "size", "scale", "seed", "generator"):
            if field not in metadata:
                raise ValueError(f"Missing required field: metadata.{field}")

        instance_id = metadata["instance_id"]
        if not isinstance(instance_id, str):
            raise ValueError("metadata.instance_id must be a string")
        if metadata["size"] not in {"small", "medium", "large"}:
            raise ValueError("metadata.size must be one of small, medium, large")
        if (
            isinstance(metadata["scale"], bool)
            or not isinstance(metadata["scale"], int)
            or metadata["scale"] < 1
        ):
            raise ValueError("metadata.scale must be a positive integer")
        if isinstance(metadata["seed"], bool) or not isinstance(metadata["seed"], int):
            raise ValueError("metadata.seed must be an integer")
        if not isinstance(metadata["generator"], str):
            raise ValueError("metadata.generator must be a string")

        # Accept the fixed-model V/R/a/c representation without changing its values.
        if all(key in data for key in ('V', 'R', 'a', 'c')):
            V, R = data['V'], data['R']
            if len(set(V)) != len(V) or len(set(R)) != len(R):
                raise ValueError('V and R identifiers must be unique')
            if set(data['a']) != set(V) or set(data['c']) != set(R):
                raise ValueError('a/c keys must exactly cover V/R')
            if any(set(data['a'][i]) != set(R) for i in V):
                raise ValueError('Each a row must exactly cover R')
            data = dict(data, incidence=[[data['a'][i][r] for r in R] for i in V],
                        route_costs=[data['c'][r] for r in R])
        if "incidence" not in data:
            raise ValueError("Missing required field: incidence")
        if "route_costs" not in data:
            raise ValueError("Missing required field: route_costs")

        incidence = data["incidence"]
        costs = data["route_costs"]
        if not isinstance(incidence, list):
            raise ValueError("incidence must be a two-dimensional array")
        if not isinstance(costs, list):
            raise ValueError("route_costs must be an array")

        n_customers = len(incidence)
        n_routes = len(costs)

        for i, row in enumerate(incidence):
            if not isinstance(row, list):
                raise ValueError(f"incidence[{i}] must be an array")
            if len(row) != n_routes:
                raise ValueError(
                    f"incidence must have shape {n_customers} by {n_routes}; "
                    f"row {i} has length {len(row)}"
                )
            for r, value in enumerate(row):
                if isinstance(value, bool) or not isinstance(value, (int, float)):
                    raise ValueError(f"incidence[{i}][{r}] must be 0 or 1")
                if value not in (0, 1):
                    raise ValueError(f"incidence[{i}][{r}] must be 0 or 1")

        for r, value in enumerate(costs):
            if (
                isinstance(value, bool)
                or not isinstance(value, (int, float))
                or not math.isfinite(float(value))
            ):
                raise ValueError(f"route_costs[{r}] must be a finite real number")

        return instance_id, incidence, costs

    def status_name(code):
        names = {
            GRB.LOADED: "LOADED",
            GRB.OPTIMAL: "OPTIMAL",
            GRB.INFEASIBLE: "INFEASIBLE",
            GRB.INF_OR_UNBD: "INF_OR_UNBD",
            GRB.UNBOUNDED: "UNBOUNDED",
            GRB.CUTOFF: "CUTOFF",
            GRB.ITERATION_LIMIT: "ITERATION_LIMIT",
            GRB.NODE_LIMIT: "NODE_LIMIT",
            GRB.TIME_LIMIT: "TIME_LIMIT",
            GRB.SOLUTION_LIMIT: "SOLUTION_LIMIT",
            GRB.INTERRUPTED: "INTERRUPTED",
            GRB.NUMERIC: "NUMERIC",
            GRB.SUBOPTIMAL: "SUBOPTIMAL",
            GRB.USER_OBJ_LIMIT: "USER_OBJ_LIMIT",
            GRB.WORK_LIMIT: "WORK_LIMIT",
            GRB.MEM_LIMIT: "MEM_LIMIT",
        }
        return names.get(code, f"STATUS_{code}")

    def remaining(deadline):
        return max(0.0, deadline - time.monotonic())

    def set_budget(model, deadline):
        model.Params.TimeLimit = remaining(deadline)

    def coefficient_statistics(model):
        matrix_values = []
        objective_values = []
        bound_values = []

        for var in model.getVars():
            objective_values.append(float(var.Obj))
            bound_values.append(float(var.LB))
            bound_values.append(float(var.UB))

        for constr in model.getConstrs():
            expr = model.getRow(constr)
            for position in range(expr.size()):
                matrix_values.append(float(expr.getCoeff(position)))

        def stats(values):
            if not values:
                return None
            absolute = [abs(value) for value in values]
            return {
                "min": min(values),
                "max": max(values),
                "min_abs": min(absolute),
                "max_abs": max(absolute),
            }

        return {
            "matrix": stats(matrix_values),
            "objective": stats(objective_values),
            "bounds": stats(bound_values),
        }

    def quality(model):
        if int(model.SolCount) <= 0:
            return {}
        result = {"sol_count": int(model.SolCount)}
        for key, attribute in (
            ("constr_vio", "ConstrVio"),
            ("bound_vio", "BoundVio"),
            ("int_vio", "IntVio"),
        ):
            try:
                result[key] = float(model.getAttr(attribute))
            except Exception:
                pass
        return result

    def write_result(path, result):
        with open(path, "w", encoding="utf-8") as output:
            json.dump(result, output, indent=2, allow_nan=False)

    def main():
        parser = argparse.ArgumentParser()
        parser.add_argument("--instance", required=True)
        parser.add_argument("--output", required=True)
        parser.add_argument("--time-limit", required=True, type=float)
        parser.add_argument("--validate-only", action="store_true")
        args = parser.parse_args()

        if args.time_limit < 0 or not math.isfinite(args.time_limit):
            raise ValueError("--time-limit must be a finite nonnegative number")

        start = time.monotonic()
        deadline = start + args.time_limit
        instance_id = None
        result = None

        try:
            with open(args.instance, "r", encoding="utf-8") as input_file:
                data = json.load(input_file)

            instance_id, incidence, costs = validate_instance(data)

            model = gp.Model("binary_set_partitioning")
            model.Params.Threads = 2
            model.Params.TimeLimit = max(0.0, args.time_limit)
            try:
                model.Params.InfUnbdInfo = 1
            except Exception:
                pass

            n_routes = len(costs)
            route_vars = model.addVars(n_routes, vtype=GRB.BINARY, name="lambda")

            for customer, row in enumerate(incidence):
                model.addConstr(
                    gp.quicksum(row[route] * route_vars[route] for route in range(n_routes))
                    == 1,
                    name=f"ExactCustomerCoverage[{customer}]",
                )

            model.setObjective(
                gp.quicksum(costs[route] * route_vars[route] for route in range(n_routes)),
                GRB.MINIMIZE,
            )
            model.update()
            statistics = coefficient_statistics(model)

            if args.validate_only:
                result = {
                    "instance_id": instance_id,
                    "status": "VALIDATED",
                    "objective_value": None,
                    "variables": {},
                    "runtime_seconds": time.monotonic() - start,
                    "mip_gap": None,
                    "solver_metadata": {"coefficient_statistics": statistics},
                    "error": None,
                }
                write_result(args.output, result)
                return

            set_budget(model, deadline)
            checked_optimize(model,)

            initial_code = int(model.Status)
            solver_metadata = {
                "raw_status": initial_code,
                "coefficient_statistics": statistics,
                "status_rechecks": [],
            }

            if initial_code == GRB.INF_OR_UNBD:
                solver_metadata["initial_status"] = status_name(initial_code)
                if remaining(deadline) > 0.01:
                    model.Params.DualReductions = 0
                    set_budget(model, deadline)
                    model.reset()
                    checked_optimize(model,)
                    solver_metadata["status_rechecks"].append(
                        {
                            "parameter_changes": {"DualReductions": 0},
                            "raw_status": int(model.Status),
                            "status": status_name(int(model.Status)),
                            "incumbent_found": int(model.SolCount) > 0,
                        }
                    )
                else:
                    solver_metadata["diagnostics_skipped_due_to_budget"] = [
                        "DualReductions recheck"
                    ]

            code = int(model.Status)
            solver_metadata["raw_status"] = code

            if code == GRB.INFEASIBLE:
                if remaining(deadline) > 0.01:
                    try:
                        set_budget(model, deadline)
                        model.computeIIS()
                        solver_metadata["iis_constraints"] = [
                            constraint.ConstrName
                            for constraint in model.getConstrs()
                            if constraint.IISConstr
                        ]
                    except Exception as exc:
                        solver_metadata["iis_error"] = str(exc)
                else:
                    solver_metadata["diagnostics_skipped_due_to_budget"] = ["IIS"]

            solver_metadata.update(quality(model))

            values = {}
            objective_value = None
            mip_gap = None
            if int(model.SolCount) > 0:
                values = {
                    "lambda": [float(route_vars[route].X) for route in range(n_routes)]
                }
                objective_value = float(model.ObjVal)
                validation = check_partition(incidence, costs, values["lambda"], objective_value)
                if not validation["passed"]: raise ValueError("Selected TeX partition/domain check failed")
                try:
                    mip_gap = float(model.MIPGap)
                except Exception:
                    pass

            result = {
                "instance_id": instance_id,
                "status": status_name(code),
                "objective_value": objective_value,
                "variables": values,
                "runtime_seconds": float(model.Runtime),
                "mip_gap": mip_gap,
                "solver_metadata": solver_metadata,
                "error": None,
                "validation": validation if int(model.SolCount)>0 else None,
                "coded_model_validation": getattr(model,"_full_constraint_validation",None),
            }
        except Exception as exc:
            result = {
                "instance_id": instance_id,
                "status": "ERROR",
                "objective_value": None,
                "variables": {},
                "runtime_seconds": time.monotonic() - start,
                "mip_gap": None,
                "solver_metadata": {},
                "error": str(exc),
            }

        write_result(args.output, result)

    if __name__ == "__main__":
        try:
            main()
        except Exception as exc:
            print(str(exc), file=sys.stderr)
            sys.exit(1)



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/large_01.json': (
        'c-rlmO>g5i5Qgvh6@<@OK|@g@mEKwuz3-uyqBR(aPKdRnfRfV9e*E_iWk((^1FU1@tBx;0IO50q&ND+f&et=>7L6Hntp~lhU|(^J5!?2IZY#62H3k=J?XJu+'
        'g~j>iac{qvIX(v~z4lR&-Up2Ft9i<cRAyouy)vzFdgz?rpz7**{q}+F+U2cY+j{zSmV^^7yRofJ-I~5%R@bKbG;Ke)(VRat1+|ThX$ODKueR0hj=63e47=6N'
        '>dUq1*_FLDOtY13EyjB@ux`cpKi@unW4iC{RqNOHOt&@D>-Bbd)%8B+%ywO}n2&GJ&U#r}T-Kxbo~XyC)z}YRW1J5|alU&n?dzjlkZ3#Qay$M$pD|5dR{BO)'
        'cDP%j&at`KrfTuWCWod*mFux-dv>kS;!W4v!F#=zz-rT=tBtjx8}xb`VR~Q<8f5neFi^kj2DWEokGps6`VQCODOf0OtOm9+y0@6rIZ4y;BsV^7%Xz-197_Lf'
        'PHSy$y5YmnjgI|3R#*u}x2(3CitO3HcDP1peKRBZU=jLfHdw<hozb6+J7;~zhHG;-Z8+Qa2HUQkROoj2QJvH6l?j<O){Eni@JwY=5j>6lj8C#sCaL5~stA-<'
        'Y}*RA-4OHs0>%rJ^2NAriL=n8Z?~#5tCg*+FFTKaK5(&{gUvCT{vnxZBoFRYo!$SO^ez6xXMb(l?sl2(8ru&z9b|MM=pd(qf(|4dC^{&~08%=j3V<pAssN}0'
        'pbDT^;O~D==05JsIcm;PbB>yG)SRQ{95v^tIY-SoYR*w}j+%4SoTKI(HRq@~H<=>?ssN}0pb9uuz^MXG6>zG6i(L|{-OFH;L@cHhk{lBSB1kBfsZ2yJ(n1Eg'
        'y<laYaFr<)Wch+Ak>G44vmoIYOcsfNtju_jdyGROIS3h0z-`JTEx5>K00d?7EGdetP<a3c<v@ZfdBFotQ=At?Da!zvzkHJd+g{0lUUVC5LE`)}fef+?0;VW5'
        'Pk@V*s{rrht1LhU=X$@nNDzfkJb;cm%cSIpJPY`vVWko&xXe{h3wSxD1uDhcNd<L*4)PpxC-PDSHR4yOgoDgW5!4I4=Yrb7tt8R}RZvx2Ox1#0<)!3ezIDh4'
        'jN5HZ%`f-4$j)hm(_3w>t1u#>NFGIsC?cbXiX!EYk*Qq52t<)cGenvp(hQMih%`f_86wRPY37k;9_5)wnkTm5oJsQ;dB<(v77sv7BZzQ<_(+Jb2gGy_h-m~7'
        'B8b_35aUjS6GVCuAJmD5L5w?5911b+L^yTgGhC<pK+K;GV%&*vg7_lWY4My8<4%O5fCvY@6XDseQ~9zG<4%Mlg?Lye!a)$#YeS4X5l){@9|^I1dl2JJgd>Fr'
        'dvxL+e<w~EdGiqCPJ|=v#KR!M{}W=|iSXt>oj%(K8{o$RG44coHxRSqg&21tyy`bLaL_w(ABf^TL5w>QUKQd~bz=U$A;z5uFL<3kRVNlFh(GH@c)_pT9s$w+'
        'bMfr^*?-8N3%3'
    ),
    'instances/I002/large_02.json': (
        'c-rk*O>^5e5WV|XV02bET<`;gduylDdk(#HS`AFXHYOtJ0Z2Da;{V<SB~c5*GjSE$aUxwj+Qrv<`|tor{(Q#RqSb?H)SwpU>@&ugF`XM!SL>B&Fu7POd!<(?'
        'Uo1Dx&V15yeooeE?X!8hOK9y!^OTpV$ck<DN_X0-p|^g5x^L$3+XmBjt6Q};&Gd1GgdHyWv1@eGY3Ek;wXQ!*(+_sk%g4GPwz1XS;Me)pbjsc_+mC~0x5^rI'
        'vDS`VnOn^iyEL7_ywd~gFB$*m%lj`(IcKgqKi)CbHB7D7+u?QZe9r3axMVRe-y)s$sxdgsA$Uj7V{1LSp>MVIX(*TbhG|}(<vGcAQ!Tgg{k+E1c~z?$Rh!{%'
        'g*eCdW?QPoADbHL22rlZwsY)SA;p{CnZa}2L12w;k=2IU&<|?8%`i2v774Q50t~8O_JMJ1bU1t8t?zIgu7VrIj`hGUwQ>fFIu~hLp47&dZ8i7zDu>X2o6Fkh'
        'n|^pV^rL0Jk2UTDtvc42&5m^JUo%{zXs(?ld1p}ck8CiSU0AI?XuD*tXT!C=n<kv;dxBlxO(;}1JVa+zccnwkTI0cqBnQYjC+f87qZcfbi4>xgGSbNdHeHRg'
        'ZUpo60*M!h<de4j3VR_(@3y+vmzSnCe%E>Rv$^lS4|-$N?lF{U1P^wo&USw%e2YJ^?XQjNZdYjvI}7@N(;%ZkPJ@C5B@F}(DjG-<KuQCO04M^W2!J90iU7(5'
        'e*SwR_kK^#QgW7(vy_~r<SZp;DLG5YSxU}Qa+Z>_l$@pHEG1_tIZMgei5v+i0-y+hBH$DOrwBMjz$pTr?~7RP?}AMc&zUTfoM(`hK|Rk|DU+%aTtZOVbC!vu'
        '$^}*_s4_aBNV2Lzib27rc?4#6F5A`~*M$VCwBjO=;ha@~cnS_#pvaUjGBjoth=XPTNO(~QAp@Zvx_c`bri-L1xS;cZ=UXApOo~88WD7|qiyX>8QAD35z>#1P'
        'h>No$%7V*W1Uh5?G$}-$mNJkWSIv?PYYZ|_AFByvg0tkoL^3#<f?a`i;CUkOKF+FOhu{b<5-Cf_WUyOsgr5rO6jiWuu%QwO=asA=*hSbN(nMBSmgn=CLtYoR'
        '+Z{FE?7J-nOPb;IOq;h=n8~9|5oO9KBce<dW#q%mv{%9mM41RPM3^DM3=w9CFhhhHBFqqB<`HHdVdfEL9$}tD-MmHagS+Ap5z|OSIEnbpBEpM_m_1Fz*oklw'
        '@td6pk%$n92u~0(KUBoniEt8;hzJKAr*M!Hi{}$Db|M^&i11zS#PTIYjGYK45nn(=@wy_$PK49z^nV_w5Q$iQZxLfB!qMD`@JvpWZ%@S7iEuOzn}bB0D)Qz<'
        'jGYLlFZ;o7v_GVXu@m7HMTA!r5x#yW0{>Y=jGYK?{&o6HcOqmzuZXb|;RifUpW?*)m_&@72ygyj^Ms$>pg3+3V<*BvcOo401NdRbY3#)EB;wbc2ygRs>i@ZT'
        'c7OICJ_QRh'
    ),
    'instances/I003/large_03.json': (
        'c-rk+O>g5i5WVMD5I$!G4M|a?duvhjzK33l)?g$iA=Z`xN=i4ooB!UCY|F!C&~5{7HXqI*@C?7+n>UYAjC?+0Y_V~@t!-}?OZFLK%=o73ZBx0GuQ9n;+i>Mp'
        'xmcWUhdckt&G|W5+4Y!}`99&?xSHo&<)u)&?3HU=uzefG4XU=D*Y5^=+pKQw+Sk*^84^yoXoseDb>q5jRb9L4!?b-L26z6@6vQ@cT+@%|{OlVW?pSDt-mzO7'
        'yuDbvj$Qd%$1J<_jmLcFde&Yt{@0iHUzqJWf7OiZJ7$}j+4Xw2ylT5K7u;@LwwRCKAf5H9_PDG=@Et*qqt(#$?Z$;M4eI<bFzq{Lxg^<Us^u=epU;>kuPS?E'
        'E8pL(5a+PD*_CSX+qQ<TMwIJe({$|GBE_4w^Zm$m4}sNggRHjH`nI?0U5447ZIB?_AHYEWbO?OMh7NacoAn*8!&9(P!cg_>(%H^qQRgB}$CKKOWn0bjN0npf'
        'zszN=-A&uS>)Ro)Uxx}i!P$n@e%p~9``h=|C|b9fC3)vj^pC9fj$H(2Ke%wtx|a3V?rz#}rauyF+GavwoBnHb!8TVe)@<WPa2&Eyg3(m8jr}-|s3Ma(SF%Wi'
        '8WH=Z!fm&Tjr<~w7YOB(3+)PLA<5BhRqHM<edWit!@0uDa}RUS9E0l~f|)1qV2|o-|9ir>_#Mao*xK%PmFKYc;23Zk2pUKl6f{sYC~2T+U`PNt4JZPj2!J90'
        'iU24APz(J0=S1%Pfn1>E0wotHxj@MUN-j`xfszZ9T%hCvB^M~UK*<G4E>LoTk_!_#5>Ny{5dcNNDFRLraEgFa1Y919SREb)+afNRf{b&nKt}akGR-qkrPM`K'
        '+9fMY#tWf&8C7}8>)hy~j0(PFCC`Ke!HcN&IA3N;nlk5+4CoG?sX|MoBSmnZ65Xmz5ov=k%M5g`rHEugS~4>V@+d#j6}U|<lo645$z`z95$|e*Bk%wnNxEc4'
        'XIk^zm`L4;E|fwT9tn+}&5MjHC1nwbjswPIqSR%sq6WYLP+4h=l00e#genAbRzjGlF_5!DtoReP2yRqDRsb)!irR%<b5ZMT!4{?FV4^m{0aUpFC5)Ue9rAv0'
        'yKAZW*}m^FIHws-FSWU^;*3l(MUqiTrc5$A$(XM*Q@g|&NHPg#NH9Z!84}EpV1@)UB$y$=%oEH!!ORoPJi$DPx_ukDj~*5eh?plL!b!w`6%mdkB0Ne&@ogfe'
        'PK1+)&&G-Ju_C5Ugp-IwL^zU&@C_ms#}hGiBAlG~Bu-S{Q^eGX@G3-vM~MhW5)l#+%cm7Fbt1fBC&H0lZ1j&7F?AxGuG9Z1qIrHIrcQ(xc%8!2i8xi{*^8Ju'
        '5l&8wzNCGTBBoA+SMevtqn?StUyF#T6XBUT5x$!f#p@L@bs{{ouicLHb_((>iI_SOe&}_2ED?*hEn@0Kc!4iA>LlWSIT4QZjm@#XJB7o4G@RX^{R6co3zY'
    ),
    'instances/I004/medium_01.json': (
        'c-qxfO^@3k5WVMDAfK}q*s&d_w^mi}d+4QVE!HLpS{ow3>1IFvdj~slVA)F1s=IA3QRV^j-kTZl!wjLQV}>@=&}fAoAO?gBZK$YO#Tx)&L&N*7!X%oH>zd!Q'
        '^TLGIw6$=8PXJ@h5GOe<(i6I2f+=dGvKeaGu*hHFQdE1|@@DuuiGmF`vKI|&1k<{zx2(P$(i_#Y`Ab`<+VmY0#`1jRf~o^jvNsIvsp9meWg2bxo*|0XTyVfO'
        'Gf1vc^5gOP5mBxAM%eQjQPCjUw#VbO)D~0hcrK16`VQ>0Rm0(!2JzZa536;rjqI4R@N#~}hqM+XiGzxvbjSE<q8K(;HQmvgn?nUM`)+rvRP<#mA!|Tn+jl~v'
        'Ed_@=skyOMPYO`OIxsalGt$uZh#+cE2ma8B0FmW~bHFv~HDs5fJ-|6&fk{z)ZP1!g&7r1KjRtzBG`4EhwBI(_m;Pz0YQuKYTp8Ib^trEL5EvDx;p0eZ^pl${'
        '^h|eCN3J;Z{0<q;(2ZjBmZ>??5}7SK3<)Ru)}WALP(g)xu1-<0VSdXxZpD#ByeLXch|`{q-r1EB$7NcOtPC1u6?0KT+OcESpV#9Eq}($lE7%1l?R~2yTd#S|'
        '?bJCpX}FT7J#aUAreBhYLwP4vv(xXOFZv2=-^N?FukiU|+aPg+)D0GHkhwwb28A0eBl!P)AiX}5DwkBbq{<~#E~#=!l}oBzQZ<k|LFohpyMe2KBxj-Z`6V2M'
        '!ga+lA&X_6dzypEILcq4tcY=vrA6sES)rncQ(Pvc=V^t?G{y@;aPHX~(xiEor@7}8<P>p|E>oO%rU550$+IF!JpWcEiE-hohe`m9VS391G<a2U$J(oqO_ar1'
        'nHSR}IbV(au~yT2eJUQAyGY_r>QpcvSp-NHAbEfk0kRB`@;NdT!bbwlgZ1$#e)4Y03ubX(mi%L8$*at!mzfPaOa4Q%i`SYBJ4@coEV*Ee@dakHKW8@VEP2Py'
        'hGt1%Hh)XAVQ0ykJy4gJE#B8`*je(9W4!#^X2Z^sSDF3o17$zDv!~fFOLOzM'
    ),
    'instances/I005/medium_02.json': (
        'c-qZY%Wm5+5WM><2%Q~4)LZVYMbUc>y%ep$NVH8vA`Oyq<2?SoOWBslFb5;ZqnE%tT<*^7EbTlj5DI##NlP>dR_Fm@Kp0n=@P^i`1rQQiHuQBA2g~ERV)t}D'
        'n9zoF29BdMKxsS1aUK;3KA{`RsU%uRQ=t(p4cr4Jc)cebYsZfhDM+{x18-@|sZw>brOoYFUdw?lUrHfzGxU^e)8{MWL>`b7gQjRtBqKK+RcOQZ6cMy$oB^(='
        'Mq-WPKabash$zK2+}u})@D`D-J6&&tGMJ>NdtorO??Fyiw+yZ+Ag?U;aM}z?i=IjYm&+L+%Nh{J7Rtxbo#Lmd#h6?-WJemN4>iyn`rT<#!H?qzX$vH~q2~&1'
        '2`JnN#k7%nW`J7SgQ%l2Ei~y)2qGHwpbwoJAY6W#1E$cRpt|7Q0q#K;*c3T58m%c&3}!mbXl!qd#!RiA@{P$Z^>5QuTe=haN{d0F??VHNKnX`JJFcWcf0^Eb'
        'XR4nZxnkh?9ny@V8%fD6l}n@q(p!2M3r_NlKrZ;mf^hwuog{oiUCVlA$fZSCrbQGdmOVYWgOj8v!z{&lianzYW5ydOdvwg`b36`!$~~2$hAa?i-diK+dd(VU'
        'w$9j}PPuaqyp4gXmuN;Fy@}Q0{CDIR{DiY#$5*$nqX?g$pb26-NbDfBgUk+cJ1Fd+4B+$cvFY{PRN76Y-Bj95rQKB8O{Lvb+D+xy)Cwvqz>yu;3~)RXZRT&n'
        'BT;y+ahQ}@l~fLAz^kyRQXFRveQ#q<N+3T9^DKf&j;Ix?(y+uyT$YZ$70QyZN}@C`9I23>gh^Ir5q4CsP*H@q!bO%l1As*+vM?&kB(9uc*bD3o26nH=Ltu(?'
        'XGTydPs60jlcb!s$@=BkpXN1vXP*a%mo^gH+d2)+MN$vRJS6v!!b3_Ash%U_Bpin02;7`_dQVTzYk5Iz<cY<fDi*&=Y~+beE)(lJi$B%b=vB_9uNCV%i~qAV'
        '_MOe%POR@N{=hZH7l_T@Q>^bSez!Ho7p!sdv0{B^@f)r2CC-+gE!KAyzmZrx{|mQxTKof+p!D1'
    ),
    'instances/I006/medium_03.json': (
        'c-qZX%Wm5+5WMFr2%Q~))LZVYMbUc>y%ep$NVH8vA_J0g^JxCPOUahWFa?63d0Y(daJe(HyR`4m5Q+w7Xh#i=*61E$K)BF`ik3CJ0}v8AJ`N2|qt$$_`5ikQ'
        'ENDx63n%ypFxE|RQs6R84(OH%rl^t1R%m6%BL9F((d=o@yXos93KA~mC_2^&rghWqSbH^<H)>?7r&6fejsp|M@_goks#~PwXc*d4#pz|wG}`h#LlkYe;DBpp'
        'kldi;*Pn|&h-%HZ!rs@2iVo4fKU{C6wwPjvdvUbT4`8QnIu6$~h}VvKIBiF5<iM1LtJMjg%36>l4l1VB9pZ<DVoGjWdQDqyZX1v}4%dfHMc?KYvJOP{;~+HJ'
        'QE+%IH8<AkQ32}M0H$VVMjF~55JU|cz#lpiAX0rg1ze+1Lv<<oTet@-uqkS64caiOIrMbt(M0dG#&)e)^6ij)>0g$vcI;Z3b0bHEzK$&{0;2+Td|pY7esi;f'
        'ndxDf$T^3Z-yp*ox>Sr_F||TkBC}(+Q^Cc)H7KN*R8V0at5Z~LnLo0DTXAU?S7})#wKJZ9-q-<^I3`6w@-i5dRm?>TW#@@mf8LBEkaEYAY#<9v+V|E<w%PEO'
        '+pV+JizWAz18-ww`YD+>kVlTH&W@jxzUVug{g_|fzQLFrpP&sAH%Q$ebA#Ls3O6X-po-x8&x!QnM5<g;<&r9wRJo+eB~>n|a!J)h>IAhD5bOr70+O7Bwx?gh'
        'Stx8k6=xM8wI?}PjDz|$DvG$y3OMqNtWloEWsZ}Kc%C4?jB!!dMd8_7qq2-s$gXnFDbz{gqRP`U^-M#49^<^qirn+>uBq1xSda`D@~kAO*OxV_NsO}$On5D_'
        'E1AVmv#6I{a{f2=hi)yu*vIyfm5U_qt}Z?Ekt{&+04V~b43H{7>c@KKMtDe|dGbELrU&n>JYg0GX34vn#erEIn8krv9GFd?XEvNH`CyZMj@j&`X2Z#n4`w!8'
        '<NW`b4JS)p%`AS=n=M|`Y&co+hHo}BTfVK?aI)kL*SLCbv*BdPi`Mv`X6>Ku*~8giK+g1V'
    ),
    'instances/I007/medium_04.json': (
        'c-qZX$!^;)6ukQ@2%Q~4)GqhdqUb$`UW!&=B-$n-kp@Y*ah8AYqc&4v3Isvx<YM>@mzjC<Xg{nF@>;4%O*HW~=mBa#7+0F`ik7Sf5H{4TYs(<^*2B7D_w>9l'
        'qZMfk90n6WY2DXh8e~y4qC3i|Bw9#wLnUhJEf<*J<&iY3?!V5WV8e~*cui|gl`5+}t#144we0Bnr7cA6x|VWncs?^u<Oxa9X^M_SGIG;Ug?8*n5kXtV8Q_X)'
        'B(^C0^?3b=h*E6F&3T0guMugQ@pvVa!6Y5e`QA+5f}N(U85~m}URmm4wd#}>EtLk&*Jr%H)_^#)P~Nw0te<9zesfuo1F4ukl_0Zg4`ZjiZ$k@d4I-Pa<qGWy'
        'I6Mf&w6QuVKs9Z_)Zk1DO_~uwM57k`p@{(D{L{H$3Uvx@7rZ&aIbeZFkzJ+HmJ-FFr*n^bdaE_2YvsJ(guImgW$tQC4?<sQ(Mj~Rt6&f);izWANGkN3={;no'
        '+BuOc2ASU>%_zE&l-yFeMoJ*Pr>FkH*}gHz1@Bc5uAi%ugzxAwvX=ER<bIasL2QTCk~_14LqAE1BFmhhjAF(sxOPa)_*-P`fs}hHMG3pWq<L?ZpxZ60n3=l%'
        '_IdAl54??zs+VL2jyyc6T1}t5KJPoM{TN=|u?zw{Jwa21b`jY{Y!``Lq;`?nMef1(pFQdInN-@O(k7KQskBL@O)70tX_LyH)G7+Az=2)Z3UGK9TAhCh2ca93'
        '#C{Q_Ns%u!!!s`YG*7ZTUdZ2|wD9u`7gK<vlO7MVq=@js6x?s_$)hM<_=5m(<i|Kl<8<K_h*Q9eB*qKd&Zv$Zum^R~4PeMKKMxC>#EZ_rLXrDPnxxU9NgI^K'
        'AQjH0^E6ri9LKR=^KbUl!1E+etqT@N<RGzwBo2}~Nai59gA~v842@VIj^^I`@SdI)ujK`^fnyfGtJ%OY8#rbI$86x3jb3NgO%{K!WM5-8eydqGS$x4{-!{g{'
        'zccG5i$B;Hr~lKen=HQI50q;*yR2C^S$x4{^Y=FECX3%>_OHpBKi$>S>JK`-^#u'
    ),
    'instances/I008/small_01.json': (
        'c-pO$!H%0S5Qgu0iV^2*1Oy1#-da_?@1d8fMP4&WtOYx=O}g3LynDw$z?2-Ks+TD9WB>EbjP3UYKv1J)C9^Degm;Qb5z<&DIToTMF)%f&sv?YnW%t>LHyrdq'
        '<g9XP6kY{Hw>u8wEZoGKUfrWa&8*VSfU6RN=?9@?ablGy+rI-6EqGRqEU}bmOu-MxUs`*s8(iL6!t}nWQCgShvye=mL950hoR}8uxk3YbaYA6Q6H<_F(1O}Q'
        '{OjZC1DG*lFWr6vOqM`}_S?BKPSe=$TLnY<n#!q)QqVR-@W!L3ue>o<)u^4EEJwYybz<g;vh8FaUxp0r+Jdtq<HDW`qHOA8->BeQ*Fh|av1)2*;J~QBqcXy}'
        'O0NJ=Vof!5g;`};)hoa()Knf^6F`)I8UtaVG32gfb*6okg^r1CxP=`uBdDcAi`w*FXI#^YVZEF26#dK4)Dn-%K3LUg_}Xwf2goFpqC1ZUehYh`k+mnU%l05>'
        '<gZ`_!m~#9f_e!?fj!{4H5|%!1xh7b3MTE}behRMPA66i2N!Qw+kBmGa&J5}dvybfvQ@fCHfb~)lp_|BlWjLKSD!!PfJoj@tAZ9$jqa{-g}a^L!ksx<I;0E6'
        'C3G<wG`AqbIoy?Las6%Sg75V0M|b5;ML1q+7sP(B_Jbs#|36!Ur_n(B2HH2!zJYEHydd?1Y_#U%6VzGLP03eLn6BgPB+G0neL{aGljM((W~+6c<@t8P(I&{E'
        'EK4UuG^vDaHpw;}8t1)_ryg#2o36Cc(pO@CFazOKNoGnq^Km@gTX2~S>jpqL1Bm_;Kr{nb-v==7Ky(K{ct;14e+8I#Ai4t}8gJ6#viJjeZ_By'
    ),
    'instances/I009/small_02.json': (
        'c-pO$O^=%}5Qgvh6(i1B#Aiabw^mi}d+4QVk=INTYr&3elWz9ozjq7-OxZ(J^%7-X+wVLxWAnNK2pY7kVwMH>@JcZ$LK@2?$5K=z2Bu+kT}DZ;?w5^t!BHPY'
        '&T6N|(N#cnr;{kzMBAho)B{S?%qr~+xT-LiF9;>eGpj|_{T-2L!=q|tg_T5ON`6HC)Y)6z;`*a4Odr|?rFD5e3(52av}!HFnQ6fuYcy~WX9Na&AqD9MEvP*t'
        'zuq3+fEgnW(w#TJWCc{{aGWdSG>yZ#Fc{M}R8C!1f{q!2Hy%B$^43_@pmuV$p7hSvi5pLpT_=b5eaz79Ejc?eF6^Zw%C<QTjS9Z?9mI+l>$Z^wj*JRCDI=__'
        '^a=nKHdIqzm{pe5g96M#L*>CW0mQ|pDG&x)L+(n}7dl5-=$h!3Ti7Erf?7JZs7vp4#x<=R_q!R-(Z7sMt?;DmomH)duPvv0fJ{Oq`uk|$x3EVVS$FgLY<Gf2'
        '{tQ+iJZfZ5sMlZ=*dty#!?Ao<pj5J>VAB3gr<pw9d}57oaA^`|MV>{uH=c$)(@If<$!@dVZ5MNLz(R6z?FZ({^Cuh-$O~#!(k3d=JvFXyzZYD%E9bn&t<x5I'
        '7cH8P7^4MSd}Uf)e>=M1JFWfbU);HjqWJp!T#)!d>IYds|9^G{50ioR4YY5deFNPYctP$5o5`9_U!dOFYw;}0VkkpGdRS>#6nUOyv)t7AU6@93lFul}J_*w-'
        'Np|TB=pMFFSZp_&G#&fqeI3sO+xTU=!p3V~N&LBtfO92VDEUHhJpGs8eKxBP0HOsz{GR~g1weWmz_J7J4FK^C9mxI_VA+BA27q{aNUQhNADW)aH~'
    ),
    'instances/I010/small_03.json': (
        'c-pm8%Wm5+5WM><7CJiu^|X`TS`@wK&`Z$@47Ik2NTfkhZk#m#-lg8EatMm{B4~%p+1VYEFB^cMM#oF;cyI?V6cZwqbzBK7WJzFPYhG0aOM-2;Y~?eK_y`JK'
        'c{E}JfarI}EY8_3zU|Q?Dm2__;|YW=F<350t%?h;WZC|Xk|^OpH>$)^p|yoLp?GZRooR6URth)Arbgv_osUv+a|NRthj8IW@`nm79OVUp!$B%ZxJ3v00P&As'
        '_rHK!E04<Wx4=~i)M&q5XzMY9{k||5%h%LSRg{vpSrTt&>S<Lp*6A9JhtutZx3nJ2XP{~)*~hPAg*LYk{LF=P*Md|w^|>EZ@THp|mZY(2YGvWXsll_h()msY'
        '0Z?L1J#~#a?ReEAz#Y`o9t;H_+JBe=X`!*iu2prVeN=^xiD`s`19B^Aq~nO%^0UeKp%r7k_joD&(>T-;&)VHM-5B`X2s#JI6_m0&j~0GPcOuK$lh;+dk!1N3'
        'IEnCJkUyf?g4N(ocx?&C_I-m&t5yY9?oV}wt0OKQt7U6L7RC{acDtE9HGlFe@jgt`beF7r@`9xj#M&9=+nYNakdS9Ix}YR#(O)&8@o<nr`XlGLqcL~Np^MR='
        'eM=-;iyK63hHon`_)2Tvx+`}n7>kDc=Yx12B=aB*=>L05a6b{4If0oIm^p!I31&ey5AumxOixfpO(SDrma#O;7gY$~hqo+`qI^;C4zhi?i_$#XEo!e^>}AY6'
        'TqyE*9`2KfCF9^`@8hKxH@;1S+R3y*CtD!N3Q1Q;w&KZ0J6{)Oy&-_D1VsN$K=M8T>j^~vNI?3x0@f3V-XVZZH)->_`3-6u%T@'
    ),
    'solutions/I001/008_large_01.json': (
        'c-qZZ%Z}Yd5Zxo?A4Yc_Cf#<s+h)fy5{N9=<wjP!yZTNCU)%9xGLt9^U_&H8NZCdR$bt<LVjUrVhGg;?lpoh_-^XNzM1s+1#;PuNRac!lef;>w2S-N>n^m>U'
        '6vS39J~~>YvRpw-=;CI#ifeUKwF{r!`TX{$AAd5~^W;9L+MYsuD$@qgff7#~bI%LC-s4o3RwgO5FF$TANA2e8L`yW>?F~mq<e1#t_e>AiukuW<V5isgC)a%U'
        'UCxC*{o}p%-;=(aWs}u*4RHl3&vaW<e1(t*e>@R*L<BSneA+v&Z4s|z(K`)|%+pgS<2BS$%UU{3Ddod>Y_m6Hu~0b}W0i%h?pAG8Tjlh!jUwyPp1Gzjbk>5w'
        'IZo$!w#R6*SSHn8?`dIUe=>SZ*xMW0qsN{f`Xby-z>mZ+5ni~pHs*2Y)nR#heNR$J-t=wR&4^s9800F&=pQ!WhbfIqP$!_iXr1rg8`ttQR+wBp?=DV#8K2sG'
        '7O_9YuGu08Mxz5tD9gM=Yu2RcX6jRm__BHCAgqv81ueVOWdl<R>mr33Vw0DM>J(cFI<Dbt+pj%R_co&&TU!*&C*1^cQteWjS772QED%O*>TbI&!a~P7PoZqN'
        'uw8`@Nw8U1m3dQCE^jU1OsYCAWLeuT2?q%_ljV7=^R=|DeS+=obgNwB;n(;#jsIl{oh`Q9u%<CQXe@3FEzuWce%kG2WLk}0a8`6Jn2oqg;vSpMlG+Sp+j+_-'
        '<AX-(5))T#M<(+MGOTJkH&%Iv^(`Dvz5dTq=-U>LgCw?QMz*t1pBK;%RduCY2P`<d%@44Z!$BNkY*-<SA9T26FpRV*0;D_GNC>mlriA(6G+EUYMPBx(nCy6o'
        'oaCKam<B4I%2UM>Nu)n>wV0uNtl$7$%reHC%>la2aJ#rVkzT;t2tH?_WJYN&MPz)R1=JYswU5H{1y7=oM$BUZLKSc&IRO<4&XbTQ#K>^rPJy$n4wX@!0V?no'
        '72Nnlkc3B37$GCbgo-FZ3x*AYD8Or0YR}V}b3&QVgkCuG+TN?v&O9QK;64fb$PYXZl+e->J~zszq3;JG@Fiv3;ARv;i6IDsC;`w3B%z|?&Lx~$c<AhGC@?A$'
        'pHmWIRWOiICLubJni@uuAd09~i89D+%JV^MAX*v`GVZmHiwVgZrhO;)zW(E@H^094`{j#^pT1l!-~9E%o1eeE`2P1-zkI!1zWVdotEb;xJpJbN^WT=sJB0cE'
        'a#_d%%H@&-abJex;{1J<;2lzOpf>U8ke*@&L|_Oah8Rfj3h)g^*A!9YaW0AQH82v2L<&iONTvb+)CE)s57pLtNN>FFddlyHa>$M)CJ>P?laPf0<(g8%2}@Lh'
        'Df)?EB;rb$NFa2*gi1|39%(KF^?|CyY;Kp4Oi=C>^$ejz(-5mpnWBVp>JcuqM<E~zi@<Q21Ohw&#<dQxAyOE|BBmu{n35No388}~?P=Q$@xDsD==M+T+SZQp'
        '^*I@dt3D|~>X~%SaBA`b-?Wdqw#Rro%1ox`crV0o2C5m@(Y+)MN|;uCATuG5<*F46?fkW;al3qLMq<6|@%?I205g{B$ae4D4XG^9I@9ww*Mt%r;|S}(!Y~^3'
        'M^omBb-^+dBQwc42!M?YslZVwHd`%RaXIM5mJgf)Zg{OL(~fo=F1lTfGA!*o?XYw;y)rmoNwth(Y*)KnekETbA}*B@mk5e|vSRx);gHJt|0a7-4~;#2n<~1}'
        '+4d=<Lpo`1o`)pSu>3aV<a}-I*H44Pr7Ftt+166S(g8)aiGE#OwOfhV$MMb=PT%tkndc<0CuX~N`Rw(N&u`r(gx(s!iQ{J1GL6yHvD@+L(PHcC^Pa1$92l%+'
        'Q6SO8$c@(6kqSB;c;f^7{Rd3v;)4'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-jH%02BWoiwFqupW$i(|8R0?ZDDL*FfcJLYIARH0DRNS3WG2Zh2edn?;u%A$r-QlRm4R^7lOKIsT9O_uU!?H;p`;*lPI6r-4>ry?C0_2ns#^7I*cFJBtA{t'
        '8kg~WbaPz#A-2AA=i(OU_ixod{E_~9=pL*W-OHuNwa;{)vHf%1=d3SuU$DN^eaZSt_Z9ozTK6^EKj=QN{b2yZ(+P_hbizP}(7(uFMn=ytph2Z!P@|w{7}zN3'
        'gu#u9zLfzEDh`7jf!;a8T&TGi=ECo_b+M_r80MnQyW@WQ0ssL2{{sNJ`QC1=1ONbN$$VJ'
    ),
    'solutions/I002/009_large_02.json': (
        'c-qZaOOM<{5WXYjKdk1QO!{TF&5dIu5IJzmL{_`IdbWedc5KgNH&G72g-C#qa*Ys>0~aL3IYRsylFiSc{1`vxvDv^%u-b=JU9PIG`l{-ieRAW2larZC%Sxph'
        'B4=hFp3D+eEFmIncC$Ifvua(|2cO>k?9L}2ecZ{j_yOq3Z6MmHWDTeg3OSd83O@+juU2uR3a8=(Y8y{#$w}>F6&r<ud#&K)gwDy$cRiCUJk$5oq1R-GTvPlz'
        '&+X&=`p?rgoy9t>+zO%+be5Vrsi;O6!LN`DpOAp#Ppi9fd9+k{tJ9S;OEyqME2xxFl^WHgP>-U%*sKd;rZceCX$NW5oVv1ddQ{5Vi>eBDHWoFmQ<RKv-)Np4'
        '5V|x{ad}XCIM~Xc_8J2M54x6fL8)MD-#_EwJe1P!0J;~(kvF^3;q3z<#o4;8$$mWKy;4E0l8W|W>%QyMr~rKm`tw@(-u?b8OCpWIRnyvH=NHk&WfPC>E%wC@'
        'A<zp)h=iiZ3Y4bnB-yrn;t*XfOGo(1RartkVX9&cLkO!pfeIp<6$t4B3koKx;A~f~zEbnHpj%m;6pSa?I-+yR{lE{nl#Ke+Cme23zSVA`oF-)$VVE-vWL-5L'
        '`Z>16$E?Z{DC!Yedx2ZT+a4^7Y@L_mIW~hcrK>1cMdg~fM&NL%D$XO5t&|(f2ORHryUq;eV}-wy=pSZvWMW4R(;UIWwL`;D&;Pv0HjOQ-lCsx=v%IOwr02&&'
        'or&QtiAzD%V4(gWe7IJoz`%74ok6^W6tkL4g=N;je+Sw_`Tw&J+OkD`Z^@lDQgwS&=Q*@}R$eLA4hth|(+ljxa1@8=8<sfMk1Fi;%BZcaatQ*YxmZ6VCa3EH'
        'rj4^s%XOY-MT?3-j$7q4Ye>Y<P|=W{GEz8K+B=uC3CjBncF@HrBiwW&pt}^!Mdhhto?m;2tzjCZ7i()3kdR0cYp$fBzSYtfM%b8w2#65E5>II&w31=03}MU{'
        'YBuhI!7Mj{wwhU>5;v;!Ew2sZv=2hY0u@s<ff8-}zzaPRhRQHzjPDaFxR7Qxnz;3%9W47H38l}8$3yNh23i`$B*$nu4LJ9t#}y78i^eDf3SAHZVGLkmhyzV~'
        '%LQy4JQ`WHcu%Tg?o$%@B0xu0+n5-<E46~eUKmoNF;SE-%{UkX#3(BR;j{X2HXzx+V0VD;o8P~D`^(F}UcJ2d@r%Xc?VsPj{pp*F?|ysz^H+<->pz~qe)jFf'
        'v#;O0_;s<kO9bbOMXquv77OA<Z5rnJ`E{n?UxYM*+AvSM@U*Z9C`%yF#6s*d#w~g`lnKdvUlGX-2olIxNkxDtp*;ZHHxxHc$mBJI*RQ~K<Tp*(MJHnG$&jl!'
        '5P?U1L#g$Nh;@u1@>mKI`dZsiB6L|yYnc0?@uj33sE+M+yY#~Z`Cnd55K0UUFzZxkN^pTP;!DFQctm3o1jW6G0QW%n#&}o|C9M#lFiHpvi3N5*Xvb08u|0Ni'
        'T`8V5_7k^q)rbjmq`$qwX#vVixNM4DljZoPd)$;g!tJP1m7L>Vh~NzLx|@#UC25h>)Pw{l69QQ+YqC)HUwxZ#m2XdmSgSgJP!0@WGUb|KdvJF{qH>f@_&wz`'
        '46$zrp`1y=dQ!7o7g_AaV40AS2@CBAz?O!TFk&e#UCzdQv!jyrJQyW#JJ*^t?a|3@(d~1T?&#2MyQ8b|l}`CetfePo``qR7m3#?_xRgp<LMRT=irr5R$5_t)'
        'H`t?msITd}Skaa4c8DPz<4FhOJVuGS<99Kq(Fd@@{Has8ltqnncDYn{bc9iDy}vK7+Rwz~)AHf})ND(i;s83$s$sxgyn6oThZnc+5W;SE7{#u0E0shzk(wbl'
        'Up}7gd@j8|CRightW=)kyoqo`I_vt0(9ppfAK>@j!!qin'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-jH#02TiqiwFqGpW$i(|8R0?ZDDL*FfcJLYIARH0DRNC3WGoph2cJscaW_m>>01?tBA#l7J^zNL;~Ww$5cUPIGrs2xC0-%yDdJa*w5q3HSO-Ebr?UcNqm~P'
        'H7?`%>E^ifLu`HL&ciLv@82mN{z(5lbPv{x?uGT4?z2npuYIojob`q73)YvqFWLT;?ko2HTK6^UgYE<MGJwH_En={pU?77k!(aw=h5-#K4TBm5-O9j5N$)VY'
        'QPDdLaMX0dAV*+ZiD53DP8jAw&Bc1yLMIG!(dON8zkLA!0RR630JGH1(5(aj01!NN-T'
    ),
    'solutions/I003/010_large_03.json': (
        'c-qZaOOM<{5WYvse^|{qneA@d-8MIlkwE0YEfZPo?&{eN9^3I_vzsUf;6fxoNV!G`$bkzI;v6CV49VtaP=4F<*zA%>V6Aqo>guZM>aVIk?~|K1j*b>KDN30r'
        '2(4axbhL<NzJ`!Ei(Abqu9a0$FMM|Q^E;n@{7ENIqX(c$dkW#Hj4MEez+p>IxYYMsjZ>Lh8O2a<eo{-0YU7(oOBCE|1xH78NpAJ;Wb%Gp`5_&8&AsG3{F3)L'
        '%a%_2dcXejv`uGTC8ga!Sb$0sT_+XQ2nq0E!ec~uH1HhSDsOBSu4UFLbr+e&r;vvmD5aLAoLovSABDp;vo4B-O2HVbEF@*KYKzjU$z9f7WSQHusi<+Cpk#WS'
        'M)Pcs&?cdbioM$7LN9+hXpGp~>zdIeqA>9JZUBsXOV=md_4dbcXluVbY~K@9lveGv>_$Ycl?-x~WVA26`>smE9MlP@FKXp`_lLDK4iyGh&Tkj1J`YcAI`i0`'
        'VpnVt1cPt_O33pxM`=>UabNYZMSR&bnIJ5aMFDkpDf0@(5H?v1C4?r;5!EqXDd@0-vu(ZlNX>4S_Od!D7*E_gqD$&<pZkswjB?6}1GlNuYd2BOlQOn1%ozq!'
        'm5qm?hl!wldi^quA+Nh+?F?>{9zctAo>o~g?Pv=)ld23enU}T+Z-Nn<$oxFi=|<YAd<67v-K$h%S~mDQ4*z9xCnmPkFxw$KtSlOadIV&7dfM1BGA;%!ILn&L'
        'nHB%Ey)$<_OKcO6H74j-MT>`()Hw#OY6OkqH6)nTcrGl`rV6$YKBC}13!%NXa40dcRZX(4lJY!*w%m#<#oA$EVr_natr!mC5PicM`};wK?UI>Pw~;nRfHVgi'
        'TE%R&%3)qVRZ>)0mgX%gMmdg`leFOxV_k(~dWukDduh*HEM_PlGT1>EqYQE8O@M9_G#3^pl6k!LKqBKtMn;4Oz6T13$Bpp?i;Q+X&L{();6#*$3I{ySaT{<B'
        'krY6r;CeBwg3+v_ePt9gKn2cM!Hq)%iFgqB0b{<5s0bpID9wE@@NfW2&6w7l6Y4sy7|nJQceKm{5(w^KP=Vty21;njgu{(;sP8zQ@El29ZqOJ7U!n`*LJ$Gy'
        '2qIt6!Ez3#79LG38wxI!k;5tRx$C1NqfA6}BsDcIiM$}7T1CoG!W45rYam)0;k%sGuZt1M8b-S#eBb=>)!ScR{{8CZ#ZO<ZR&W3M;qA}gUVQ)i>tDWJtzQ56'
        '{PnZ%E}nh!=EZNT)m`E`&T5s(4D!{Acww7{Wp@4{Q}7-kO`taR(=I&a8W5f#;45Mv;*2>4y=%%`!8n&hI2v5y3j~oQ2qRZ{062Ci4j$xTA0WJ861FYBDatN7'
        'M7t*fM@GKudz5QR4JU4-A`H=qgi8XhlnDevmqk=+!g!#$5Yz#xBGXTop_w2N%*q);iAMS^5y*-XoTH3zp&12_C`<w}BUd26J#e|!UQ}0-aoxbx(seN;=9>|r'
        '9b0YN_SD6PO7WtxAKQ&BC!E;fWN2LFNe)uaNNs{ulV-TnK5ni(#OWv#8K2`^2;mG=)pf_|kTghcYF>h!34tuvHD{>nuRhK6mXBvmtW{k;C`JY_>vB!A-8;J>'
        'mKjQCOrMf~c%o+e-19j;1OKS<G_q5$%*e=$jCKT|ry&JQSc*;7iz)5w7-iiLCJF5OT9c+7R@n`@U5?T%?K^F^bTz)xDPM`T3}kGVyIek!FCh_^Qi)3l#XefG'
        '{Q+@^<@|qxJ;;ZKJAD@`y3*P9F{DF0X>Xi|C{efkF6K1(4%^S4I)zJF)I?{SOLa>J7*+56y1Z&P6SL3et$)_^cb;J9IZ4a0vt7J;{^rLQ$9D*EjyrH-x!H}3'
        'LqcfN-InXei>>d{`%`8$fx$**88(^_d!sdWXax-qym<qE{sEo&=@<'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-jH$02KcpiwFqJpW$i(|8R0?ZDDL*FfcJLYIARH0DRNC3WGoph2cJscaW_m>=`eszKU3^Xd$RYLL?x*drTE%hSSON&!~Lt?zZ@xVn2^B*R;Ev)?xg(Ch=+F'
        '*0_x4qnqQ>53%)~I}f)wzkjEA_#^%I&^<1_zxJYgVf!=PXKa72`<(4BbYHOjrS41C2i*tuJ(cb&*4MhPsh0r^&;9@wF*SyP451SSGpI8RXi#Yw)S%WdutBw9'
        'a3jzO0~{5dFvvm8#V{9YE{3^)zQelM^k$1;F50|1?zb-h009600{{-&{qd~?004d+bsP'
    ),
    'solutions/I004/004_medium_01.json': (
        'c-qZZOOM<{5WYvse^|{qZ2DolZEhSRfyjYdCbIfbp6%eV9X}?!iE;ogL;{4AYlMItxF8|U5#rB~Y<>pi$Jp)JnawUlg4Jr*sw!7iS66*s`N_>2M@I{rRkh4C'
        '#MUf6JX);5*k&CQy13P;QCT-ttNHZqXLmmN=;J}2s|TQKyMcHk(+1Fhi|E+*B1#15fBfEZBTFk)3ayhTtpsJMTq`3{aIY5}9noWQYx_*D`An~AbBTTbc)$Jk'
        'v`@cmvf8d8u0ZFRX%B&BghcqmgwKfZY2<U-8?S8<uVm314F$~84V3X3YH4IGog$R-Q9PEH4OuL74oPCQg{<zhwyLdmYS%`Qb!kssQ5QNxiF>rp@^p{TX0cS&'
        'Uh7G*l|LOVraRvs+B^0{L@3>pKtzrsE~p<J$m77PTlM(*o}^UX^w)ARBXX@`kgF7<f7pf}rXwyvpMd_nHNJO$)a7ZcF}ZqvyEtxTys`N#Vt<N@Vv9{M3Z15e'
        'vdl}AW=)!Ir!2MDUpCL24l86;K|9uU*}#;-x=5jhILS-w>J+aOOkBh1u3dYi?rpZcm#!$7Pr41{q}ru4ufT*6SRjnr)SbHnK!GpRc?x9<Ms3yMgGsR}^QNd='
        'yjZ}g)OB3QvbJ3^PDj{GmS?fa*V4N3seLa_xy}t1VU2&&_#c+iaj|2DwT<CnW6?3RNL!Tort_7^v>L78wCJv4HtH^TQZ}6>wHe5^1Hwu6u#u+3ymfmqlXwLg'
        '7B!s<tGsLZopzqC{J+YezqEK9CmzfvN467DpB2!LR&}LRhfZ+3&GO$#;b0SDXjmbXA2hgRIudD9?2hhSBPz_aO$qbqX|k#*ioEPwVv-}1oa7x>Pg507)v02M'
        'NYWp<TFhE}Ea1?$m}QLg=5)Eu&|O@eNahD^gve+k7~v7|La8a&!s8UYNHC#!<S|J@nrNjI@s&}WaOoRG6oB%njDlq0j=<!Wn@}g3B|uvU5JAEb3sewAVZ>M{'
        '6%~;}i8ev#M?P|`G>jP&1cZ9r6K3IHY)h__=O7}H2srV1#C^s<3nQ7}L83VgIroLnCG~;?olyuSh9Dk9n6OcxLQO}{C2TA_ay%z^ZYmWIC<y~E#6XEo6fsH~'
        'ns`L{QACYaI-!JV#=#gMMkXTk0@gk*rbad}`JKA=&F^2n{pICfuU?-2_{DPh_RsI%{`AfHcfY;<`K#sf^&ih)Kl}Fl+1GDg{JLD;B_8L?Wg!bFmrLTueHo66'
        'v-eqof02^YY7>|a>1i(k;U@$_O%hN6V?4p=hB8mEAdp0G10D&5l0p(7($hXbi1aT6!<Fkjq&JdYkN4eB4%vAs@kPX?3cb*$fuS@Bh^Mr|6uA-}i2|*YNMP$S'
        'MWrDuh)f^^<v_Jcw$w6#NxM3xc5Q2Cf#d-hN54KPL7LeHm|@@L1-@w?cZG|QTx2HGGX&NcPC+*VzPKEd;3m+LIL<b<f?Tzn+jek!D7Q|xXE4y49zUoi0-fPR'
        '2UmNk4^mm6biNjc0$Dw5DLtfwvx&Z&GFR3u_l(PDo7=#jTNbatA$gmv7VeHVtY7U!IR)GzLszB?E7-sk7b$*F?K|zDx*FXN##bW!ahJJB{g-pvVG_QSiZ3DL'
        'eYCv0Y#&+@{<pavTqnjGeb-WPrK9azFb=F4d(%9$Q4H#LEgsGn%l`FaFt~IHacp*1kwJA}A=yU1?pkuO60;A?gI@{#)n^DlCwV==+xe^KZ+>`j`wk)A?V&|+'
        '=ImOgF(I^rxZ~C1#m<-9eRn}|x?wGg0?{T$fV7Dn@t|9$Zr;G(zX20kp%D'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-jH308#%RiwFpnp5ST%|8R0?ZDDL*FfcJLYIARH0DRFs3WQJ$1mIrSJ4k9-694roViEBb!qZ|GMG)_<Rw5(m!tfCiW}`)agLdBisctqJrrxboha818>FCap'
        'ypCP34YzcLi~9LW<;#0?dqFP`&rcttk1d~|Pb{CJPc5IJ&#ZrQ^trXaKwntCL|<C>ROl<Sua|;_t&8NXV(hrxKfwV20RR630P;Tj&s72d0Q_iD>H'
    ),
    'solutions/I005/005_medium_02.json': (
        'c-qZZ%Z}Yd5Zxo?A4YebnRL5tx6O`aBoJA!%Z;plRNv{~Ydd~SW)fuqY={I1DccAES+GGutRuwFkW4;<^5fd=`<P515=fbhr>fjtU481D^5YvH933reR@EX?'
        'kXXI=@My6HZJTvMyv5DVjn2BMTF<9<KD+(NM;{ONT;2y&+cQYcMA`rb_z^i_G^UL95oe;bLZ;BZ{J6ECEfs621sd-5hNGinazbuy{&1h^0sHZxpyPv4*Lnk='
        '`^S6juP6N($|kGr8j=cBp6T`^7)B_;pD>77%orts&->uDEs~We`k<kDd3pwAvW8k{Q46OMrFfW(we^N97Agm0tg?{Ro!3^iRZaohT|`~lbJx^uouS1&TNio0'
        '$7r)e$ZBu&<k;Asj1kj?@7>zxCy~#I$95B7JUR({8v1m99*15X+|%oOl9GATU(0Sr<eiE^u2YQuVYB_v8c7N26x8Q!@ZEc(FHaMN$<_1Q#a=6uGn>zL>`$?4'
        'wg`gJ=ztQ+GB44ZHEFtOwbUZMY@Rs?D@0X6+tYQ~z?8zeNTG(r<Rzjy#VZA!)NsBX*B+^R+uK}QR}{=A-E8Ef+NCtFz(f#OAl$X7yXCf60t4$jg|cO!w%Tw^'
        'f{kNU=1oz#WU+vAq3Wa%Wo^4893<FGloyH4*TTB?3AVf4t#XZrU*rF2@()YsEU^`aHBI0_V{u_<>9r{Hvu-UT(rS!?^P;<gS&O^ONxkVTsm(yNHy=&52aV7r'
        '=B?TbnanH5u&C+WSmhnmw_rS7^?#K?e`(3sMl76njA%Qdz9^t?sp?v(4oGlTo8`Zi!a)$?*04efKNxUDR~TVaL`Qe7kqu_vri6LdG+EUYMPBxhnCz$^r+FvP'
        'Q#U13b*e-lgY-wP7Bh&C1srgTStclJ4$5tY%O%yR@Pe@20lAh3GLFM2;zkBiM?}&{#-Y*FP!`IVdnOQZ5cpF0UZ{d7FjV_Npgg68T(~VTEz5MIjPeXnj{3<%'
        '!w4rbjN>TwyhupOV~G}}!zhRY630S&p4MSVsLy<^7Y?_!qB^Y{#w6w;BLNC>;CZ0979MAzQH(~61w3Ga`k1~BDMSLdAU?zrKueI3qT|XXoLPA2tZXRwR7e(5'
        '5`}(*8yRIJ(NbV3d?JH5rdmm5DDjlXKx-gc7#{hd*FG*LAZwV`ozVOG_b=c4^5U<TFD`%lV!3?t=l5@Z`sVVx-(LOv)pGgjk7uu*etY@!>(|eJT`unspRwh#'
        '5CxRWB?*$g3@63K`z*n~NXdcPM5aS}$~V9RLm*PbfDAp48Qfh{&*xqk3c{HNpF~^=E(j3es{kNkoO15P9)Az%jbhjHeb<yjcD^(LkC~8>9|bhjl$wwrwk4*>'
        'B=<=iDrI7h(Dfu0ns{NXL(VA!s-)RS%S0ya$e7x-t)0P<g=B2~`m_Y0XOmxsxXTNC(?047m!P<aOr#e`tO=ZhY6gCBHOAls(26(qHbOzHTCHsn+#brU)2$f|'
        '^r0vBt4Tm-JkinBUg?8W6lk4~!w4--X^edw#MrFyDBn$)OY4?<rscDVZP3q+idW!>yv<e%cQzZwuC}9`0&bY0E7Q*CH7Lcd#1F20ryX3^llvj~TB1MBGP}}$'
        'wWb{w;VY&13PIi{%iBZtp&{Xao9n@GV!Y9}4Hefq+P(qfz?iW&%|jE#;C|cS;e4s=A3uhGD~Av#W_uJFTn7e{&F=3ymh4ty_F=j6b<kgVhO~2<*AuN>zI^uj'
        'hv&C$6B67SpozU^*CI{u)4Zd$lhvce)|cBocQA2KuogvuER!HHT4P5Z=*FlUAK<^g0h>Ua^8'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-jHC07(BIiwFprp5ST%|8R0?ZDDL*FfcJLYIARH0IF6hODxJvOv*_uR<eq&R?5svNv%+_QZUd_P|8cpO$9QQauRcsQWB#LVwHe`Wr;bZAW>ZdJ%d^uga$)Q'
        '4TdNh(9|1Ysy9MWZ-}bi7*oA5KJ!g5)tlh;fGMU1Q+y6G!&GmE*8+1)4d!??SYT?fz~^O4O!b!dd|-$rk_`#OGPY>OjOW-|UM>It009600|4u6M95kK007Wq'
        'ON{'
    ),
    'solutions/I006/006_medium_03.json': (
        'c-qZZOOM<{5WYvse^|{q+4RHiwz+YP1R@7+naFB)muEY8Y{!qyZlWB33y}gs$~8hj4qT8B=Lqp<NH#x%@?-4wJT@DM1gm{`tIOS0)n9#I&ExCWj*b>Kt7?^L'
        'h^$$BbhKE5vCTRnd~u^&#>Kj++Lh1le17}Wk3Sjgd3+yqZBHRORcQn0z=eM-Ly!BS_c&FhRdEXK%a2<N+ETTSjY7lS-f(n8j>(P9Gd=KplN|cz(DVDhf#>y)'
        '_u4;C`V`70tL+-13Ur>CHW7S<FoItp_XHsU$DiJJZHs87ir#0aU7nso8LgpKM%BuxL#ZA{V`bS8#6stgBvxC<>TcCmwbf4f+EY|r+B4VG9i5@Ytyt%Iw#R6*'
        'NX6A&?`dIUe=>SZ*S+^>?i~kQ1}xkSfJt&pg`mFNAIG6rhvn(@Jwe5J)8EQ&MC84SL9SAa{$X?c&=^q(`ULbBt@GV`<653Z8iT9nw~L)tMyEEPo!DowYqki2'
        '(db|j$}%s}nl)*<X|&WLzHFX32rE=oLEF)F*}xRSx=5jhD9K9%b&6LCCaU3V+pkTjdz;aXtt|@1lWq=jLhVADS74$CED)aB)ZKPl9D$B?o<iC3Pg`xcN&L;i'
        's?3|Ba;ahgXG+&mp~~8JK{!aTnJUjCldqL^?GtQwn_K4wlV9WSH2Q}nbhg-X!<t6$ps~0ywB%Zp`DwRTqS9*gg0rH#f?12Zyh+)VOKLMv?ac?1?LnhViE-=p'
        'LMHPHGAwF3H&%HE^(`1rSN&f_&|g|Kwh<Tej!|tV)aM2CEmd79)By?3ZnOBeLO2LQJQ`L=;RhWq>54?z6w%S;HL}5MwJBlVHBDAEMUj_1Bqlp5$VuMG^VChz'
        'RGlhP$RK^n)nW$mv48_^G0F&4%|W@%aJ#5FQOp<Z3BqFlih8k6bYen~00D#=00?-2po04`*IdOhGXT;T0g<r+t%5*ELtx>yz_cwlflf3_fJ#(PDH2X3iA5L&'
        'A!C7xsSIPZXd?nY^hp>h!<aEb5bAMHnuWuyt*ANyha{AO6Q76NXAHD7ib*aK&1t~7FMW>bhy*vI5GXu?co4<_CWbiBblkawQwtBBof8TkRWTQo1OjspNuraO'
        'm{=K_cqI12kQyE9gc7D12V;O3mB_#otbJTeKsGS#JE8Z@?_a(B<>g<mUS9n8<#PG<&+p&<^z7oh-(LUx^>X?8kLRzSetYrsn>R0hT`unskMrfSPz99BCGn%a'
        '49CU!hb+Or2+4ukM5aS{+Di~934uV91Y*G$Pw;d@nJ1YLib!t2BLU(_Dgs1#+DFuJNu^{VlOG_wQS5rY@0xOm&WjUYh6w1u3w$aJrHLS3tYZw3$I>IA&^iev'
        'LYKu<8Nx(pgp`y6)p4?smWfQ-i7~ZnTRU?j$6;}FI4MDy+2ofY?(zcPw2!*NMJO&RQ|UPpYXoPYn}J_kjY)6<XvG_Q8=;_9t=6^(Zj*BBbZbTfz3cJ)Y7)>H'
        'Pjqy(SNb4T1zP9RaL6bjm>i)TyOxKed^cqtTesXZEuT$ngMMyQyaGq$ZMIstv)M3qwH@UYaKj8;nRZ66K`C}6epuR<?XYw;xgVUbB>Lklvn&0VYuaHEzEp}Y'
        '5#)Wcygg(e8WR4uu^t>J#v6UtP;sTy_6-;Z#*DpT9-1hI<#!Dp&L@@q<Hz7|=@8=hY>y(t(t&|wbNc&^CA*cFeX!j5bkJXUhO~2%*AuN>yn6oThZnbQBk|lC'
        'pozU^*D8&WhdOFIUOifDeR8|!4kiu?)~YCwWg;X-o7j;Dx-shdHT?b?PQ;!K'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-jH808IZMiwFppp5ST%|8R0?ZDDL*FfcJLYIARH0DO_X3WP8a2KxiwLALgeMC0$Ph{cL2gv8>G6G41;wUYSBcFQsYyUa>6e@E_}{ZZ4dG){wEsEJh))5P8$'
        'BRTf{z^&@&SkCPJ=T?2xmR!6>UI)Am`4st7;xpv4fPdc(GAI~P$Wh3pj|=1ri7$~a#e*soDp9CWsKsUvk+od;DKmENw&=A3009600|2JN-Z5DM004EeR%i'
    ),
    'solutions/I007/007_medium_04.json': (
        'c-qZZOOM<{5WYvse^|{q*>txbZFA!o2}BOuGLhAf>e&t++wo(wn<xk1LZpC@a*Ys>0~aL3IYRsylFiSc{204EkIe=mfwY>ns>)rD{;Iz6<LlRsjutknYLO{O'
        'tX_O{v{-|-%{n3e;zp-NW!+S*=CeDW-~RODPX>7|?}MuCDI}*NZ2%4YfE{}=i9*_2oQl#4nL_*W<5q&QRIH^ID7f1Tj*iGNxv_bs&a*4OdC2IXg1-0L_}o9<'
        'YyUmzQz)CPwrfZ#P<f`?M9_@TIF6$rAU+KUCLFTfcx{VhC5ql?C|;hPLYb_g7FyK8DMTqACSz&Y5XC~}V2o83vbxjSs<z6hU+YEGr9E>+o$CxGZf>3B*&d<I'
        '5+SR-){|l*e==H3_r2FOi;j615kJ}ufKhfF1aZvy{x}Z3x>1j>?+HrgO@A%B5s~*Q2DwTx`iG7Cp)-;a)Cs6BTI0L-MqQpJ3WKZXw~MV-CZ{%^dF->;6<Y+s'
        'D0DyxWto>K&6+gbbXsZ=UpCJigcYKypl#{8Y+wpuU8GP$V)7DEo#K^(PHH&Ywrf-B-ez<oYm0*Mq#H+0s9i|&3QY3>3xr;qx;t)bNT6Yzr%<*7sI4~KB*8|p'
        'D)XkO+*z@JGok9F5M^z<ARHvvOqAz|&ey`a@(H%P-K}zs$*=J@P5xmCog=o)u%-z-Xe=HK?Q|{5{IomEh_o85;H>DbVAkU9;G}HICAArd_U5NnSv+WjE-`M^'
        'UdSX~L54+5=fW!QpuPp;>8k&$2>MG)#y0Z8dB=#h6YBE<`j)D$6zYHk=d@Y;TOk|-A-aYYj_`v9mvn^@Hbr!Fd5zOxrfo`?cTJO3O;O}!4~a>R404ip{5*A2'
        'GF7Ka1Wu4X<!Uj5_*lRJw-{xDwC14PW_Vmuod_0$tp{l$68ln^$m2p1(26q=@jz%TLStf(p{GJAG$o-jVH_!t0)!t$vEjaw3%3QPV?7-yqnH882_ZZ*9^piW'
        'NTo4jk&u+f5+zE9Q4j|tj)i7S>o6qL_k6Aw&TMT-bvikWNz6l!1YYa~jDg}>Fz$s$c{K98fCrwSerWJ83Xwn;#D`b{XbCb>bUe9)QwtBBlMMx*3h9LuCzc<f'
        'BcqHYx=r5rL?SOyt)w!PFvUF38i*E#M}ElK$HfF>4b!<3df)v1)!ScQ{`KnR#gAVumv8_4{_RiCF24Ki_0L}~m#_bL{`%>+7f-)=^WxX#@(%GmZ@DZ)0p)T@'
        'f}}6QadG}3OYkp3a-cR1(;+<N8{mN<5Gi61Ka6<>y=%&R&caX-?rHEz#HHYZ01>_l01$taa~3oH0m2)}uAlc^Qx4Jj(gZyAgpB+sprNMJgv6IhVu+sPK8Zu6'
        'Ow19wOj4l<3u7H}PCcMXnhmu~!=zmqQ@ggcvp9Mo8C$<TDM9Gj=9eMv@&ezqkGjGoNG>81={XM81kOM;!+dc$#^46fk~j7?LP4xru5A(ACgs-Y)@%&)rpNcI'
        'i9ly_q8nFxsSi?7pme?tbHXUrh!79KO&K5QyD4*N-Ez;ke73O-{JCNA3LKKR*=phLX2aUmc9c`V&1C4xw6l5*OtDMxgKA&4gX(H@KNw$$^v7Lhm-;W~w8JEP'
        'DHUHr$opt{d&xeuB>Zn<J-AMcH~Oxn;!3IQTQCl+8GFM#v{4M|cP$>ym&*S2V=%aM32|(;SCK(=U?JIff8Vuaw-U1t%bl--{>n2PJ12QPjkSwc&)@v;;?`~4'
        'BW?}Q#9p&&ktX<g-i@~7)uYAMm)kveF>z3^7Da(mCc(jIjUDGew?<vRhJSwp3Y(tp'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-jHB07?HJiwFptp5ST%|8R0?ZDDL*FfcJLYIARH0DRF+3WGol1>k+bJ4n{HB>wAF#6`qe2&0RZN<qAP?W&AVvKzwp<^{6Rs?SLW?_Sh)8%@jTKGepX#I)$_'
        'jwgAYhfzE3=@_o+-@hq8cu)Rb&`aPY^eOt(`aeUT1^#{t<QT}Ug$neASx{o2v<fQpmE~*nwYgA(fyOG3iyI4@6>@cEfxGp4bo&AT0RR630C2l*uUP^B0LIK&'
        '!2'
    ),
    'solutions/I008/001_small_01.json': (
        'c-qZaOOM<{5WYvse^|{qne@wTn;XYSAadZAiL7>adA5VccKn#^CdvW05Gf#}Tq6YJzy%3$ju3x_Wb-p9zwLQ!HV_GRSG!hqxvRSRtNOm#$Jei&oGffolq%5>'
        'ShM)(WKnEX90!ChZZxa7R#rv5@Y$WuZ-4snC!IYF?}IMw7J{vcD?kUv=+bdL=K0;1*LrSMZdDjVy~*R+g0@&~LZi@dw>6xckR`cs=$T&O8U5SGd-b0uZP>g@'
        'O1pue0G%eL4vubw)QK_IVZ?Q)?{L~WZ)_H<Rn|In2T$WI<iQ3?WmKsq$>-`}FqDOLSuAu4QDn7+q-<7gQCdAYa~(yMxjmbjn$QVarpIYK&kh)E5~#2^=shm<'
        '_9uhKcvlBQGk@uO+;hDH2~dewDzH?C^EmcupUv?4fuzE;YOiHKBl2FwAXh0y`_PB)P#xr;PeFfCJKw!Gtfg_FF}ZSnyVxapu(jzdVta~xvqcaL#tA4P&(j>O'
        'NfpO^cf=O)Wz%GWuuK&N)ZJL-6^totvKUGTqBKWT$9Sb+f)dVl{puq%Z`1zTnxbGnaUX~+J;A6;e8GvpZwfc5=$)G+=QSC-9ZQCJRAm#OZ+XA>E7KVAdYIJF'
        ';U;nVg>{}*Sut(+1)M2e2ARrB+hjF?hD}s{9+-5a?9@Kuc)#6sYOop`{2d4Xu%?qOcHFSY0X(QIZVdIL%<^>G>=miF7`)&tYwl#$^V8`k$D_nH0aYVGjJ5}r'
        'GC8KLYuJqDH6&Qmcy27x2Kqa&9<TmCN}#>6VCX99%^OJ7jZvOw&~{jHl}tMrOg5XPzmvgH1Y%@Z<3K;^u-hY(c8-*d5gN_0hS@M%t#X)mOqCQ>mZf=%htZCF'
        'a+)?oJ9bhq7N-al&Xe}Y#bSo<p?)1`G0Ol+ZUS+e;C4ZAs+c3|2nv7`Khjh?A=82yDmh5cSDH%3g(D1ir7_@yzVS8ovGBD+j0u$&)hmlB{>N>(@pPnF1UNtl'
        'ab?7bOG1f+?=$A9kh*?|7Hy>G_zp6zGK?7`C82@~cigt4*l}m+6W^7bINawBW1wB5n9F6PIrTVqT!$+vWQ3bh@Dzq10{jrbgb;d~4m;<tweWDVb3{Q<6>>?5'
        'CxwTBA{~VUk7{TnNa*-JH9FK0B}_98SQTPa<a$D~`f)Mh*uc2&2;MipfA#j4mw&x_dGX_ytJT{-zkmDFvy1P3d;Rm*tJUj2p1*$j?Zwk?-n{sAwYozD=c`qw'
        'GRRje;sk9Omf87-EWy7>X#%xzl6L875rOMO1UyY52qj}Y!sv!F;W8-|ak&9OJU3LXB0!YT4uHp9>beYt*9S;%puTq4H%-}PC&I{aeXc@Jcn+0@(nt~!>JU@p'
        'p(}_lwT^rjq02(53}MnY(sd~Zs>7(~m2sHV0y4H6TTWyomt<)D@-zo!W;!rI+@%@5X&*I(3y@h<qT+L$s{x#WuDba$C71~HKuzV?+Xw}<u6edbaDAw0oo>y>'
        'K<m1^UySTIn-k5rI>>tvs|>AkaqRgX5uy>uRQh7j1M4bJLpv?^jL2vDts~E#!V8!%yiL}NsZ#4iSlv;R0``-kDbt=1>xg2X-@Bzlr|p)m#`T@^l^A~zGW)!L'
        'DWx5!;7f`45;{Ia%DamDm_qo!rg~IM4EOmiMRApr9a0xZG{(U!kI9K{`CY1G@}cFh_UIfgRUi|eT^-Ub9Z@5F^!L>y`<0k|#ys+$fd1waoIR&$InK6=SI^)4'
        '@Z#2OLcCiYK(XQMM#TXkw3%<q^`phkhq-%Gbut0NMr9d}ngFMxjqETC8ZCAG8vgtZ-nW@0'
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-jGt0CN8yiwFpBp5ST%|8R0?ZDDL*FfcJLYIARH0IF6hODxJvOv*_uR<eq&R?5svNv%+_QZUd_P|8cpO$9QQauRcsQWB#LVwHe`Wr;bZAW;K7gIXPgdP7Y0'
        'hWOMQVX8MmQE!N<-WXH8F+TMsnCeaNsW-(`Z;Ijm*jipL00000|NjF3^f#J0F#!Mo8@@V`'
    ),
    'solutions/I009/002_small_02.json': (
        'c-qZZ&yU?S5WZLH|FC-JvbCMWj=6EH1fmCSeO2Vx<6W1$Bu(<R+g3dQ7b*cl>a{{Z4_uHC=L+%9&~E<>CO=-{ydT>wRD#uNHyTeopU2<KH+g*h+R@R%<#nTS'
        '4T&?0504i0N@ZC>*y2XFifhffZWlhi{n@QgKKgjD7wJ9FjXQ(nOl5082S$Qp62(%4y~mlVoJuojUw+(L(3YuHY7`po^oFA&dQ5I?o{9H-$iC&%Ki+NsJ?X<%'
        '>%4I*NNUhUZrb4Z3JD1QFd}0T2chJ&_g%R%IZ<WrGn}``&Y((G&?uuC<zcVXgJjGG8$c{{0oFS0AaA-=S2s?3M{c92rgG=LsSBN>#Xn`|dA`T!@<gTeUhipP'
        'V}CMwOjoowbij_oI0{L$3m}e<ndCx>{V)!_IV_KF?}3yS>;6u5@sM{)1-VKp`iD*Ufyzk*`V{o%t@E9`<64m=8o@R5yT#I|k~3G#BKD`)H9MrhX!IBfRaI1I'
        '&DUABDUHk_yIhfb{3=ylLtBDPwT218s?4B)#1<7&I>QSElQeL??bjZudz;dYtxXEz$u@yJs2!wv2Bw0>1Yy*5(`~m^)#%t18B}e<XoJBABMlZORk1E>zql80'
        'u5^=>s%l&Z!efHVRrN42#Y#EfK9P2}v~^+d@GJbACI2vm-WFSKn9~IAuN`g-Z8t2d;;h@ts;nNp;JoavU{>IMr{mL6GM9sDFFu@X_t(l)2wS)JF_}*w$DC$!'
        'V_kGi-(vA})Bh2G{>qZEh-f^o7uD85^RR@zpz5n29cbWfHiN%~;2;ArGMr%dKIm{sNm%7Fq(*nFu@%f#*A>i5W}VmTvMj2e50f3m<Fx3+bSkA}N=}_9Y#;rR'
        '>&1-UWBvxxBFY2>&7-)>al52GRV?Cdgn*}#+bBqdj)bOGGOBUSYAS6SgCWWa8w!*>LqZC16fjM>Ae@3>64b)yzqhT4wbjf56)2p7+kgm?aw%iUSgcYiWQrDT'
        'cpS-yNU02C#&Aw(7=*$syvEw<>9jMKL<$~|D3C$K7-(S>69Kn6pm7jHA_^1@xy8*8uEG!`1epSu6w+AJapwxo96a!LwiH6D(tuME^DxFhR@;=AR2gbRl15Te'
        'qf>1uVVVVC3=o6qi9^oX$Hl~B1Jk|}d0+qj<(pq#{Ppt1#gAVsmv8?3{>@L{TzvQ2tDnDGE?@oe?A6n6FP?t=`uVTR<!urM!E#xu5~}5rL`k29<MQGAOu@f^'
        '<WX(vqys!1S`d*X5Nl!~<%|UuqZ`UX!8lh$1O`G9i&P0kfT&PM0C6Cw5KJ=h9^j2i*EjpFC<k<5Y9k>7mBu)PP;Mx-oP?=P5h7MWNF>+VN`cg6DOH9rE)5rg'
        '20(RcH@Y%4lXh6l+{!iH$QW=kmVR?ufikn9FGt=LCBEq%b%{$*SyZmFhuBvWI0wBR`in0x7UjQHZmeyjf;wr1wq<a8C_hg(XKkQ&J-$~@>N)EZUAx+=dyuIT'
        't@A-Rj(8}Al#(+k@y15&UROox{B+NRd^WBP;<=IV8a#z}`N_f`%!Zk(ttc;no6gXsX=m;lgko3Uhoya|9hR=9^@H=36n`9Kc6I+!NjogTmkRMEa=cHJw+HM)'
        '6T<%$>cLrJywA5y6jwRfzUkt?jIkHxp>bkZe%sXHeWUE3JqCwMClJqPdkz_v4ooAP=<hm{>}F#2LAmo?(BF8DJ?FG&rk-~3^4aSjp5MGhh`c!v6AR6)RF)7z'
        'yS{dO@@TR3&34zHN<0#*R9Rw+Nw6zA>&7O~%~02`;qTv*+mPn'
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-jGt0CN8yiwFp9p5ST%|8R0?ZDDL*FfcJLYIARH0IF6hODxJvOv*_uR<eq&R?5svNv%+_QZUd_P|8cpO$9QQauRcsQWB#LVwHe`Wr;bZAW=g-gIXPgdP7Y0'
        'hA8R{P}Lh@syD)CzA>hHV|?bDV5&F4r`{A(y(xx!VrzN100000|NjF3A@)ZNF#!Mo{na@R'
    ),
    'solutions/I010/003_small_03.json': (
        'c-qZZOOM<{5WYvse^|{q?DoTU+uS%t0+9o^Ok}mYt7kiSY{!qyZlWB33y}aJ<r*O%2QEm6bA<RaB%7Z>`7w5T9-9qBg4Jr*sw#Iq`m6fNk8j>MI$GGQs%54i'
        'wtDg5(V|+*G>r*g-0HNbtDCA-e0t}z+n;>&@gUEW`=Dxj2Jx9p8$bif!eh_#1n&*bWNBrRLi_IHR)Vrrt`jX$aJLs69g$;l>s_AdT;4z4YyUmz-Ih&O+cm@$'
        's65lHb2K9)!XGAlMublzpVQuWZHss%i{5C+H&4%?jMq?0Eo<onU&@E^SPeEru~0b}W0i%h?zFb5t#Wd1y~w(>=dP%8owYS{(&;SE_Xuqk%cR<CJt;QwC!@u5'
        'Mf+X*$BYsx#GU|VH@O?efj2km&D(oIO7f<^l-+p9JC%Z5rxg9e#{B^0xCC_y>hsq4?!8f$r?JA|>iOMbYn1Vs&1W9_EOx~fAutLZNJ3fWB}%g<O*g%fT11!4'
        'GY4OVtSV?*ur3>zLRc3m)DWAzL`<i6p`ha$&bRH_l)ASm-N@RaU_9x@krQec(!2swLt}x^Yg6~fZDC<i=P8u!yl9p10r5AARhc(M<u>;M&ZVm3LYB4dVsL<9'
        'Gg)55I$ulc$|ub3wzkSO=Dx<iY5Wf>=p3<Sh9!;RL1Xb?Xoq1@=4ahmMyAzh1?NR~1GD~iCtWb5lG+Spd+**Pd(cQ-V%Vy^j!C?N3~QRsg;m}GeGA0XMgK<u'
        '^j8*-Jw(HKyU4Z;>Wc#UeyXk$=>P-guvz$95gbGydWIDa?}G+cbcB&MMQC(sjgw%eZAzGTOp{ejQRHQhhe?jyahi8rI(1S!6{m_NPLDq2YB9t2Sib?Z7-fuv'
        '=0MzLcwAhaO6CWx2NDLMF9aizpga)VQxs?tY8D2JdCGVuU_R<d<V(R4LwpiyUwB+_8Ac>pxcHxr<vLVGF#}W}d5XYrB1jTMQ5Z26%7lt2L5b4nJ@S!VrDja)'
        'ARyG^p3n<tuC{bKogAQ35pd%3i2ICz5?V6B1EV+%IroLnCG`S>hfxS6x*#4z34l%@2^AerF5%3=L+4~e!J{(a0mY(tAv!Y3Bt$1tQ{$1uk0Pp7q6{TWF%DV-'
        '(b9;}3t0QOm~gCNI(Gu^>)*e8^UI6BUcR{e@r&j1&7a@D`RSX>?|ysr^H<B|t3RH-diw3<)30AY|8=>%Lp;ux%R&}VE|<iQ`!XCC7w@wK{~{y@YSSbg!c(3B'
        ';Tr;>A_fw~5jW^vQ|1X41d<4@!6Ttaq>u!N^pp<}a)BEG!zJrIgf|jhKkU1v9HR3Q<BN#PB=ka`2AWb65HC>)hR74)ktk5gL;|795-K%eL8JqL-2qf3X2UDf'
        'Flm>?)UIvqtc*M$W9!$aB}hHn`7*>^Uf`SdQCGManMGzYy}-E|!#SvCm@h8D7-avJxUshp3Ubx*Y>VJFDYs51voX+{9^bDf_MFX$Zd~o<JxFDN()l7BQAQai'
        'M+nE8iYD%E$~>`dxo1Q^+tvp1+)#K04#V4QwQ%>cVdZK&$|>MxGIV9yS-S?J*yZ;@wJ+O2bv>>hjIYJ`<07-m`&UxhVG6#Ih_9gIeWbj-Umw~K{;#1P+$F~Q'
        'eA`BGoy_)a7YBBXy-^-oCkFM~whreLW&iFm7+kr5I5yjR$e=o~jcmNX>rS#;iP`t$-cQ6T!;y2E*V9P5eEID456@3-6G~17Tw<TuwM=6|XgAi5SC1B3Uu^f>'
        'rNqI&S{4OPm>7qmHFlf<-3oQ{2LApH{=|*('
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-jGs0CWEziwFpDp5ST%|8R0?ZDDL*FfcJLYIARH0IF6hODxJvOv*_uR<eq&R?5svNv%+_QZUd_P|8cpO$9QQauRcsQWB#LVwHe`Wr;bZAW;K7gIXPgdP7Y0'
        'hWOMQVX8O6r`{M-y)i!ZCYb6?P}CcusyD?{Z;D}lY%MPr00030{{sN1A_Ao`0RRBZ<~U9'
    ),
}

def _define_route_incidence_check():
    global np, zlib, base64, check_canonical, encode, decode_column_data
    """Exact compressed sparse columns for the binary customer-route incidence matrix."""
    import base64
    import zlib
    import numpy as np


    def encode(vector, dtype):
        vector=np.ascontiguousarray(vector,dtype=np.dtype(dtype))
        return base64.b64encode(zlib.compress(vector.tobytes(),level=4)).decode('ascii')


    def decode_column_data(data):
        enc=data['sparse_route_data']
        if enc.get('encoding')!='csc-index-v1' or enc.get('byte_order')!='little' or enc.get('compression')!='zlib+base64':
            raise ValueError('Unknown route incidence encoding')
        n=enc['customer_count'];nr=enc['route_count']
        if type(n)!=int or type(nr)!=int or n<1 or nr<1:raise ValueError('Invalid route dimensions')
        def read(name,limit,dtype):
            # Limit decompressed bytes to the declared scalar count.
            size=np.dtype(dtype).itemsize;decoder=zlib.decompressobj();raw=decoder.decompress(base64.b64decode(enc[name],validate=True),size*limit+1)
            if len(raw)!=size*limit or decoder.unconsumed_tail or decoder.unused_data or not decoder.eof:
                raise ValueError('Compressed route table size does not match '+name)
            return np.frombuffer(raw,dtype)
        lengths=read('route_lengths',nr,'u1')
        if not np.all((lengths>=1)&(lengths<=5)):raise ValueError('Expected one to five distinct customers per route')
        indptr=np.empty(nr+1,dtype=np.int32);indptr[0]=0;np.cumsum(lengths,dtype=np.int32,out=indptr[1:])
        if indptr[-1]!=int(lengths.sum(dtype=np.int64)):raise ValueError('Index exceeds the supported signed 32-bit range')
        indices=read('customer_indices',int(indptr[-1]),'<i4');prices=read('route_costs_in_thousandths',nr,'<u2')
        if np.any(indices<0) or np.any(indices>=n):raise ValueError('Customer outside the supplied index set')
        for pos in range(1,5):
            here=indptr[:-1][lengths>pos]
            for earlier in range(pos):
                if np.any(indices[here+earlier]==indices[here+pos]):raise ValueError('Duplicate customer within route')
        return n,nr,indptr,indices,prices


    def check_canonical(data,candidate,tolerance=1e-5):
        from scipy.sparse import csc_matrix
        try:
            n,nr,ip,ix,c=decode_column_data(data)
            values=candidate['variables']['lambda']
            if isinstance(values,dict):
                def route_name(key):
                    if key.startswith('r'):return int(key[1:])
                    if key.startswith('lambda[') and key.endswith(']'):return int(key[7:-1])
                    return int(key)
                if len(values)!=nr:return dict(passed=False,reason='Incomplete route decisions')
                x=np.full(nr,np.nan)
                for k,v in values.items():
                    i=route_name(k)
                    if not 0<=i<nr or np.isfinite(x[i]):return dict(passed=False,reason='Extraneous or duplicate route')
                    x[i]=v
            else:x=np.asarray(values,dtype=float)
            if x.shape!=(nr,) or not np.isfinite(x).all():raise ValueError('Expected one finite decision per route')
            matrix=csc_matrix((np.ones(len(ix),dtype=np.uint8),ix,ip),shape=(n,nr))
            worst=max(0.,float(np.max(-x)),float(np.max(x-1)),float(np.max(abs(x-np.rint(x)))),float(np.max(abs(matrix@x-1))))
            objective=float(x@c/1000.)
            if candidate.get('objective_value') is not None:
                given=float(candidate['objective_value'])
                if not np.isfinite(given):raise ValueError('Nonfinite objective')
                worst=max(worst,abs(given-objective))
            return dict(passed=bool(worst<=tolerance),max_violation=worst,objective_recomputed=objective,variables_checked=nr,rows_checked=n)
        except (KeyError,TypeError,ValueError,IndexError,OverflowError) as exc:
            return dict(passed=False,error=str(exc))


def _define_route_dual_prices():
    global np,charges,route_sums,calibrate,solve_priced
    """Route-price calibration and exact integer evaluation of the partition-master dual."""
    import numpy as np


    def charges(n,ip,ix,c):
        blocks=(n+1)//2;lengths=np.diff(ip[:blocks+1])
        if len(c)<blocks+n or ip[blocks]!=n or np.any((lengths!=1)&(lengths!=2)):return None
        first=ix[:n]
        if not np.all(np.bincount(first,minlength=n)==1):return None
        if not np.all(np.diff(ip[blocks:blocks+n+1])==1) or not np.array_equal(ix[n:2*n],np.arange(n)):return None
        potential=np.zeros(n,dtype=np.int32);potential[first]=np.repeat((2*c[:blocks].astype(np.int32))//lengths,lengths)
        return potential


    def route_sums(ip,ix,potentials,first,end):
        for a in range(first,end,150000):
            b=min(a+150000,end);low=ip[a];high=ip[b]
            w=np.add.reduceat(potentials[ix[low:high]],ip[a:b]-low,dtype=np.int32)
            yield a,b,w


    def calibrate(rng,n,lengths,indices,prices):
        # Costs continue to be fixed vehicle overhead plus nonnegative service cost.
        # A planted block receives a sampled cost in its original size-dependent range.
        # Remaining quotes must recover at least the corresponding customer charges.
        blocks=(n+1)//2
        for j in range(blocks):prices[j]=rng.randint(7100,7900) if lengths[j]==2 else rng.randint(5100,5450)
        ip=np.r_[0,np.cumsum(lengths,dtype=np.int32)].astype(np.int32);potentials=charges(n,ip,indices,prices)
        if potentials is None:raise ValueError('Generated starter columns do not form their original partition')
        for a,b,w in route_sums(ip,indices,potentials,blocks,len(prices)):
            minimum=(w+2)//2;prices[a:b]=np.maximum(prices[a:b],minimum)
        if np.any(prices<(3+2*lengths.astype(np.int32))*1000) or np.any(prices>(3+8*lengths.astype(np.int32))*1000):raise ValueError('Route quote outside the original cost interval')


    def solve_priced(data,codec,left,memory):
        import gurobipy as gp
        from gurobipy import GRB
        n,nr,ip,ix,c=codec.decode_column_data(data);blocks=(n+1)//2;core=blocks+n;potentials=charges(n,ip,ix,c)
        if potentials is None:return None
        # The integer quantities are twice the monetary units in the stored price table.
        # Bounds and equality tests are exact even for half-thousandth customer prices.
        if any(np.any(2*c[a:b].astype(np.int32)<w) for a,b,w in route_sums(ip,ix,potentials,0,nr)):return None
        lower=float(potentials.sum(dtype=np.int64))/2000;warm=np.zeros(core);warm[:blocks]=1
        with gp.Env(empty=True) as env:
            env.setParam('Threads',1);env.setParam('SoftMemLimit',memory());env.start()
            with gp.loadModel(env=env,numvars=core,numconstrs=n,modelsense=GRB.MINIMIZE,obj=c[:core].astype(float)/1000,vtype=np.full(core,b'B',dtype='S1'),rhs=np.ones(n),sense=np.full(n,b'=',dtype='S1'),constr_csc=(np.ones(ip[core]),ix[:ip[core]],ip[:core+1])) as model:
                x=gp.MVar.fromlist(model.getVars());x.Start=warm;model.Params.TimeLimit=max(.01,left()-10)
                def certified(native,where):
                    if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-lower)<1e-5:native.terminate()
                model.optimize(certified)
                if not model.SolCount or abs(model.ObjVal-lower)>1e-5:raise ValueError('Native partition master failed to attain the complete pricing bound')
                full=np.zeros(nr,dtype=np.uint8);raw=x.X
                if np.max(abs(raw-np.rint(raw)))>1e-6:raise ValueError('Fractional native route variable')
                full[:core]=np.rint(raw).astype(np.uint8);z=dict(status='optimal',objective_value=model.ObjVal,best_bound=lower,mip_gap=0.,runtime_seconds=model.Runtime,variables={'lambda':full.tolist()},solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),total_generated_route_variables=nr,priced_optional_columns=nr-core,raw_status=model.Status),pricing_certificate=dict(dual_objective=lower,all_original_reduced_costs_nonnegative=True,units='twice thousandths'))
        z['validation']=codec.check_canonical(data,z)
        if not z['validation']['passed']:raise ValueError(str(z['validation']))
        return z


_COMPONENTS = {
    'solver_code/route_dual_prices.py':_define_route_dual_prices,
    'solver_code/route_incidence_check.py': _define_route_incidence_check,
    'generator.py': _define_generator,
    '_shared/native_batch.py': _define__shared_native_batch,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/constraint_validation.py': _define_solver_code_constraint_validation,
    'solver_code/selected_model_check.py': _define_solver_code_selected_model_check,
    'solver_code/solver.py': _define_solver_code_solver,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
