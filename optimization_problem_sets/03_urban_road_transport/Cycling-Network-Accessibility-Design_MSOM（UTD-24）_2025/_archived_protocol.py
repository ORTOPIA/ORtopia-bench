#!/usr/bin/env python3
"""P0429: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0429'
_SOURCE_MANIFEST = {'id': 'P0429', 'solver': 'solver_code/solver.py'}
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
    global Path, __doc__, generate, json, key, problem_id, problem_root, run, solver_path, sys
    from pathlib import Path
    import sys
    pass
    from source_paths import problem_root, problem_id, solver_path
    __doc__ = """Generate schema-native benchmark data with a constructed feasible witness."""
    from pathlib import Path
    import sys
    sys.dont_write_bytecode = True
    from native_batch_runtime import run

    import json

    def key(endpoints):
        return json.dumps(endpoints,separators=(",",":"))

    def generate(rng,size):
        if size<5:
            raise ValueError("Use at least five graph nodes")
        nodes=[f"N{i}" for i in range(size)]
        base=[[n,nodes[(i+1)%size]] for i,n in enumerate(nodes)]
        candidates=[[n,nodes[(i+2)%size]] for i,n in enumerate(nodes)]
        edges=base+candidates
        selected=candidates[::2]
        upgraded=nodes[::2]
        ods=[[nodes[i],nodes[(i+3)%size]] for i in range(size)]
        path={key(od):[base[(i+j)%size] for j in range(3)] for i,od in enumerate(ods)}
        costs={key(e):rng.randint(3,10) for e in candidates}
        node_cost={n:rng.randint(2,7) for n in nodes}
        times={key(e):rng.randint(3,6) for e in base}
        times.update({key(e):rng.randint(2,4) for e in candidates})
        cuts=lambda n,k:[e for e in candidates if e[k]==n]
        duration={od:sum(times[key(e)] for e in chain) for od,chain in path.items()}
        data=dict(sets=dict(N=nodes,R=nodes,E=edges,E_h=candidates,N_h=nodes,S=ods,
                  E_h_minus={n:cuts(n,1) for n in nodes},E_h_plus={n:cuts(n,0) for n in nodes}),
                  q={key(od):rng.randint(1,8) for od in ods},c=costs,b=node_cost,
                  B_edge=sum(costs[key(e)] for e in selected),B_node=sum(node_cost[n] for n in upgraded),
                  A=[[int(a==n)-int(b==n) for a,b in edges] for n in nodes],
                  e={key((a,b)):[int(a==n)-int(b==n) for n in nodes] for a,b in ods},
                  t=times,beta_1=.01,beta_2=.03,T_1=9)
        value={od:min(1-.01*t,1+.02*9-.03*t) for od,t in duration.items()}
        return data,{"purchased_edges":selected,"purchased_nodes":upgraded,"routes":path,"accessibility":value},dict(edge_budget_headroom=0,node_budget_headroom=0)

    if __name__ == "__main__":
        run("P0429", {"small":5,"medium":9,"large":707}, generate, "number of directed infrastructure nodes")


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

    global solve_sparse
    def solve_sparse(data, witness, checker):
        import gurobipy as gp
        import numpy as np
        from gurobipy import GRB
        from scipy import sparse
        s=data['sets']
        edges,upgrade,nodes,ods=([checker.label(v) for v in s[k]] for k in ('E','E_h','N_h','S'))
        edge_index={k:i for i,k in enumerate(edges)}
        upgrade_index={k:i for i,k in enumerate(upgrade)}
        ns=len(ods);ne=len(edges);nu=len(upgrade);nh=len(nodes);nr=len(s['R'])
        from ring_access_design import choose_design
        projected=choose_design(data,max(.001,min(_case_seconds_left()*.20,180)))
        proof=None
        if projected is not None:witness,proof=projected
        # One common design, followed by the complete arc-flow vector and accessibility for each OD.
        rr=[];cc=[];value=[];sr=[];sc=[];sv=[]
        def design(row,col,weight):
            sr.append(row);sc.append(col);sv.append(weight)
        def recourse(row,col,weight):
            rr.append(row);cc.append(col);value.append(weight)
        incidence=sparse.coo_matrix(data['A'])
        rr.extend(incidence.row);cc.extend(incidence.col);value.extend(incidence.data)
        row=nr
        for i,e in enumerate(upgrade):
            recourse(row,edge_index[e],1);design(row,i,-1);row+=1
        for beta in (data['beta_1'],data['beta_2']):
            for j,e in enumerate(edges):recourse(row,j,beta*data['t'][e])
            recourse(row,ne,1);row+=1
        for j,n in enumerate(s['N_h']):
            arriving=[checker.label(e) for e in s['E_h_minus'][n]]
            incident=dict.fromkeys(arriving+[checker.label(e) for e in s['E_h_plus'][n]])
            for e in arriving:
                for other in incident:
                    recourse(row,edge_index[e],1);design(row,upgrade_index[other],-1);design(row,nu+j,-1);row+=1
        shared=sparse.csr_matrix((sv,(sr,sc)),shape=(row,nu+nh))
        local=sparse.csr_matrix((value,(rr,cc)),shape=(row,ne+1))
        demand=sparse.hstack([sparse.kron(np.ones((ns,1)),shared,format='csr'),
                              sparse.kron(sparse.eye(ns),local,format='csr')],format='csr')
        budgets=sparse.block_diag([[data['c'][e] for e in upgrade],[data['b'][n] for n in s['N_h']]],format='csr')
        mat=sparse.vstack([sparse.hstack([budgets,sparse.csr_matrix((2,ns*(ne+1)))]), demand],format='csc')
        del demand
        x0=nu+nh;nc=mat.shape[1];start=np.zeros(nc)
        selected={checker.label(e) for e in witness['purchased_edges']}
        start[:nu]=[e in selected for e in upgrade]; selected=set(witness['purchased_nodes']);start[nu:x0]=[n in selected for n in s['N_h']]
        rhs=np.zeros(2+ns*row);rhs[:2]=[data['B_edge'],data['B_node']]
        objective=np.zeros(nc);upper=np.ones(nc)
        senses=np.full(len(rhs),b'<',dtype='S1')
        for i,od in enumerate(ods):
            rr0=2+i*row;base=x0+i*(ne+1);vv=base+ne
            rhs[rr0:rr0+nr]=data['e'][od];senses[rr0:rr0+nr]=b'='
            rhs[rr0+nr+nu:rr0+nr+nu+2]=[1,1+(data['beta_2']-data['beta_1'])*data['T_1']]
            for edge in witness['routes'][od]:start[base+edge_index[checker.label(edge)]]=1
            start[vv]=witness['accessibility'][od];objective[vv]=data['q'][od];upper[vv]=GRB.INFINITY
        types=np.full(nc,b'C',dtype='S1');types[:x0]=b'B'
        with gp.Env(empty=True) as env:
            env.setParam('Threads',1);env.setParam('TimeLimit',_case_seconds_left());env.setParam('SoftMemLimit',_solver_memory_gb());env.start()
            with gp.loadModel(env=env,numvars=nc,numconstrs=len(rhs),modelsense=GRB.MAXIMIZE,obj=objective,vtype=types,
                              ub=upper,sense=senses,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
                del mat
                variables=gp.MVar.fromlist(model.getVars());variables.Start=start;model.Params.TimeLimit=max(.001,_case_seconds_left()-12)
                if proof is not None and proof['global_proof']:
                    def certify(native,where):
                        if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-proof['projected_bound'])<1e-5:native.terminate()
                    model.optimize(certify)
                else:_save_native_incumbents(model,variables)
                if not model.SolCount:raise RuntimeError('No feasible network design, native status '+str(model.Status))
                point=variables.X;units=point[x0:].reshape(ns,ne+1)
                values=dict(x=dict(zip(upgrade,point[:nu])),z=dict(zip(nodes,point[nu:x0])),
                            y={od:dict(zip(edges,units[i,:ne])) for i,od in enumerate(ods)},
                            v=dict(zip(ods,units[:,ne])))
                status={GRB.OPTIMAL:'OPTIMAL',GRB.TIME_LIMIT:'FEASIBLE_TIME_LIMIT',GRB.MEM_LIMIT:'FEASIBLE_MEMORY_LIMIT'}.get(model.Status,'FEASIBLE_'+str(model.Status))
                result=dict(status=status,objective_value=model.ObjVal,variables=values,runtime_seconds=model.Runtime,
                            best_bound=model.ObjBound if np.isfinite(model.ObjBound) else None,
                            mip_gap=model.MIPGap if np.isfinite(model.MIPGap) else None,
                            solver_metadata=dict(raw_status=model.Status,soft_memory_gb=model.Params.SoftMemLimit,remaining_native_seconds=model.Params.TimeLimit,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs)))
                if proof is not None:
                    result['ring_recourse_certificate']=proof
                    if proof['global_proof'] and abs(model.ObjVal-proof['projected_bound'])<1e-5:result.update(status='OPTIMAL',best_bound=proof['projected_bound'],mip_gap=0.)
                result['validation']=result['full_constraint_validation']=checker.check_canonical(data,result)
                if not result['validation']['passed']:raise ValueError(str(result['validation']))
                return result

    def file_json(path, value):
        with path.open("w", encoding="utf-8") as fh:
            json.dump(value, fh, ensure_ascii=False, separators=(",",":"), allow_nan=False)

    def run(pid, sizes, generate, size_name):
        parser = argparse.ArgumentParser(description=f"Generate and solve {pid} benchmark instances.")
        parser.add_argument("--scale", choices=list(sizes))
        parser.add_argument("--size", type=int, help=size_name)
        parser.add_argument("--seed", type=int, default=20261112)
        parser.add_argument("--out", type=Path, help="Fresh output directory for one case, or a batch parent")
        parser.add_argument("--time-limit", type=float, default=3600, help="Shared seconds per generated instance, up to 3600")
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
            elif pid == "P0429" and size>=30:
                import accessibility_check
                result=solve_sparse(data,witness,accessibility_check)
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
    global GRB, Path, Real, ValidationError, argparse, benchmark_tools, checked_optimize, gp, is_num, json
    global main, mapping_lookup, math, os, pair_key, pair_value, path_get, remaining, result_base, scalar_key
    global status_name, sys, time, validate_instance, write_result
    from pathlib import Path
    import sys
    benchmark_tools = _ROOT
    pass
    pass
    import argparse
    import json
    import math
    import os
    import time
    from numbers import Real

    import gurobipy as gp
    from gurobipy import GRB
    from constraint_validation import checked_optimize

    class ValidationError(ValueError):
        pass

    def path_get(data, path):
        cur = data
        for part in path.split('.'):
            if not isinstance(cur, dict) or part not in cur:
                raise ValidationError(f"Missing required field '{path}'")
            cur = cur[part]
        return cur

    def is_num(x):
        return isinstance(x, Real) and not isinstance(x, bool) and math.isfinite(float(x))

    def pair_value(v, label):
        if isinstance(v, (list, tuple)) and len(v) == 2:
            return (v[0], v[1])
        if isinstance(v, dict):
            if 'i' in v and 'j' in v:
                return (v['i'], v['j'])
            if 'u' in v and 'v' in v:
                return (v['u'], v['v'])
            if 'from' in v and 'to' in v:
                return (v['from'], v['to'])
        raise ValidationError(f"{label} must be an ordered pair encoded as a two-element array")

    def scalar_key(x):
        return json.dumps(x, ensure_ascii=False, separators=(',', ':'), sort_keys=True)

    def pair_key(p):
        return json.dumps(list(p), ensure_ascii=False, separators=(',', ':'))

    def mapping_lookup(obj, key, label):
        candidates = [scalar_key(key), str(key), key]
        if isinstance(key, tuple):
            candidates = [pair_key(key), str(list(key)), str(key), f"{key[0]},{key[1]}"]
        for c in candidates:
            try:
                if c in obj:
                    return obj[c]
            except TypeError:
                pass
        raise ValidationError(f"Missing required mapping entry {label}")

    def validate_instance(d):
        if not isinstance(d, dict):
            raise ValidationError("Input instance must be a JSON object")
        required = ['sets', 'q', 'c', 'b', 'B_edge', 'B_node', 'A', 'e', 't',
                    'beta_1', 'beta_2', 'T_1']
        for f in required:
            if f not in d:
                raise ValidationError(f"Missing required field '{f}'")
        s = d['sets']
        if not isinstance(s, dict):
            raise ValidationError("sets must be an object")
        for f in ['N', 'E', 'E_h', 'N_h', 'E_h_minus', 'E_h_plus', 'S', 'R']:
            if f not in s:
                raise ValidationError(f"Missing required field 'sets.{f}'")
        if not all(isinstance(s[f], list) for f in ['N', 'E', 'E_h', 'N_h', 'S', 'R']):
            raise ValidationError("Canonical set fields N, E, E_h, N_h, S, and R must be arrays")
        N = list(s['N']); R = list(s['R'])
        if len({scalar_key(x) for x in R}) != len(R):
            raise ValidationError('R contains duplicate identifiers')
        if len({scalar_key(x) for x in N}) != len(N):
            raise ValidationError("N contains duplicate identifiers")
        E = [pair_value(x, 'E entry') for x in s['E']]
        Eh = [pair_value(x, 'E_h entry') for x in s['E_h']]
        S = [pair_value(x, 'S entry') for x in s['S']]
        Nh = list(s['N_h'])
        if len({pair_key(x) for x in E}) != len(E) or len({pair_key(x) for x in Eh}) != len(Eh):
            raise ValidationError("E or E_h contains duplicate edges")
        if len({pair_key(x) for x in S}) != len(S):
            raise ValidationError("S contains duplicate origin-destination pairs")
        nkeys = {scalar_key(x) for x in N}; ekeys = {pair_key(x) for x in E}
        if any(x[0] not in N or x[1] not in N for x in E):
            raise ValidationError("E must be a subset of N x N")
        if any(pair_key(x) not in ekeys for x in Eh):
            raise ValidationError("E_h must be a subset of E")
        if any(scalar_key(x) not in nkeys for x in Nh):
            raise ValidationError("N_h must be a subset of N")
        if any(x[0] not in N or x[1] not in N for x in S):
            raise ValidationError("S must be a subset of N x N")
        if len({scalar_key(x) for x in Nh}) != len(Nh):
            raise ValidationError("N_h contains duplicate identifiers")
        minus = s['E_h_minus']; plus = s['E_h_plus']
        if not isinstance(minus, dict) or not isinstance(plus, dict):
            raise ValidationError("E_h_minus and E_h_plus must be objects")
        minus_sets = {}; plus_sets = {}
        for i in Nh:
            a = mapping_lookup(minus, i, f"E_h_minus[{i!r}]")
            b = mapping_lookup(plus, i, f"E_h_plus[{i!r}]")
            if not isinstance(a, list) or not isinstance(b, list):
                raise ValidationError(f"E_h_minus and E_h_plus entries for {i!r} must be arrays")
            minus_sets[i] = [pair_value(x, 'E_h_minus entry') for x in a]
            plus_sets[i] = [pair_value(x, 'E_h_plus entry') for x in b]
            for x in minus_sets[i] + plus_sets[i]:
                if pair_key(x) not in {pair_key(y) for y in Eh}:
                    raise ValidationError(f"Incident partition edge {x!r} is not in E_h")
        if not isinstance(d['q'], dict) or not isinstance(d['c'], dict) or not isinstance(d['b'], dict) or not isinstance(d['e'], dict) or not isinstance(d['t'], dict):
            raise ValidationError("q, c, b, e, and t must be objects")
        q = {}; c = {}; b = {}; t = {}; e_rhs = {}
        for od in S:
            q[od] = mapping_lookup(d['q'], od, f"q[{od!r}]")
            e_rhs[od] = mapping_lookup(d['e'], od, f"e[{od!r}]")
            if not is_num(q[od]) or q[od] < 0:
                raise ValidationError(f"q[{od!r}] must be a finite nonnegative number")
            if not isinstance(e_rhs[od], list) or len(e_rhs[od]) != len(R) or not all(is_num(x) for x in e_rhs[od]):
                raise ValidationError(f"e[{od!r}] must be a numeric vector of length |R|")
        for edge in Eh:
            c[edge] = mapping_lookup(d['c'], edge, f"c[{edge!r}]")
            if not is_num(c[edge]): raise ValidationError(f"c[{edge!r}] must be numeric")
        for i in Nh:
            b[i] = mapping_lookup(d['b'], i, f"b[{i!r}]")
            if not is_num(b[i]): raise ValidationError(f"b[{i!r}] must be numeric")
        for edge in E:
            t[edge] = mapping_lookup(d['t'], edge, f"t[{edge!r}]")
            if not is_num(t[edge]): raise ValidationError(f"t[{edge!r}] must be numeric")
        for f in ['B_edge', 'B_node', 'beta_1', 'beta_2', 'T_1']:
            if not is_num(d[f]): raise ValidationError(f"{f} must be a finite number")
        if d['beta_1'] > d['beta_2']:
            raise ValidationError("beta_1 must be less than or equal to beta_2")
        A = d['A']
        if not isinstance(A, list) or len(A) != len(R) or any(not isinstance(row, list) or len(row) != len(E) or not all(is_num(x) for x in row) for row in A):
            raise ValidationError("A must have dimensions |R| x |E| and contain finite numbers")
        a1 = 1.0; a2 = 1.0 + (d['beta_2'] - d['beta_1']) * d['T_1']
        if not is_num(a2):
            raise ValidationError('Computed alpha_2 must be finite')
        for k, expected in [('alpha_1',a1), ('alpha_2',a2)]:
            if k in d.get('derived', {}):
                actual = d['derived'][k]
                if not is_num(actual) or not math.isclose(actual,expected,rel_tol=1e-12,abs_tol=1e-12):
                    raise ValidationError('derived.'+k+' is inconsistent with defining formula')
        return dict(N=N, E=E, Eh=Eh, Nh=Nh, S=S, R=R, minus=minus_sets, plus=plus_sets,
                    q=q, c=c, b=b, e=e_rhs, t=t, A=A, alpha1=a1, alpha2=a2)

    def status_name(code):
        names = {GRB.OPTIMAL:'OPTIMAL', GRB.INFEASIBLE:'INFEASIBLE', GRB.UNBOUNDED:'UNBOUNDED',
                 GRB.INF_OR_UNBD:'INF_OR_UNBD', GRB.TIME_LIMIT:'TIME_LIMIT', GRB.NUMERIC:'NUMERIC',
                 GRB.SUBOPTIMAL:'SUBOPTIMAL', GRB.INTERRUPTED:'INTERRUPTED', GRB.SOLUTION_LIMIT:'SOLUTION_LIMIT'}
        return names.get(code, f"STATUS_{code}")

    def remaining(start, limit):
        return max(0.0, limit - (time.monotonic() - start))

    def result_base(instance_id):
        return {'instance_id': instance_id, 'status': None, 'objective_value': None, 'variables': {},
                'runtime_seconds': None, 'mip_gap': None, 'solver_metadata': {}, 'error': None}

    def write_result(path, out):
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(out, f, ensure_ascii=False, allow_nan=False, indent=2)

    def main():
        ap = argparse.ArgumentParser()
        ap.add_argument('--instance', required=True)
        ap.add_argument('--output', required=True)
        ap.add_argument('--time-limit', required=True, type=float)
        ap.add_argument('--validate-only', action='store_true')
        args = ap.parse_args()
        start = time.monotonic()
        out = result_base(None)
        try:
            if args.time_limit < 0 or not math.isfinite(args.time_limit):
                raise ValidationError('--time-limit must be a finite nonnegative number')
            with open(args.instance, encoding='utf-8') as f: data = json.load(f)
            out['instance_id'] = data.get('metadata',{}).get('instance_id')
            p = validate_instance(data)
            m = gp.Model('piecewise_linear_value_reformulation')
            m.Params.Threads = 2
            m.Params.MIPGap = 0
            x = {e: m.addVar(vtype=GRB.BINARY, name=f"x_{pair_key(e)}") for e in p['Eh']}
            z = {i: m.addVar(vtype=GRB.BINARY, name=f"z_{scalar_key(i)}") for i in p['Nh']}
            y = {(od,e): m.addVar(lb=0.0, ub=1.0, vtype=GRB.CONTINUOUS, name=f"y_{pair_key(od)}_{pair_key(e)}") for od in p['S'] for e in p['E']}
            v = {od: m.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"v_{pair_key(od)}") for od in p['S']}
            m.setObjective(gp.quicksum(p['q'][od] * v[od] for od in p['S']), GRB.MAXIMIZE)
            m.addConstr(gp.quicksum(p['c'][e] * x[e] for e in p['Eh']) <= data['B_edge'], name='edge-budget')
            m.addConstr(gp.quicksum(p['b'][i] * z[i] for i in p['Nh']) <= data['B_node'], name='node-budget')
            ehset = {pair_key(e) for e in p['Eh']}
            for od in p['S']:
                for r in range(len(p['R'])):
                    m.addConstr(gp.quicksum(p['A'][r][k] * y[od, e] for k, e in enumerate(p['E'])) == p['e'][od][r], name=f"flow-balance_{pair_key(od)}_{r}")
                for e in p['Eh']:
                    m.addConstr(y[od,e] <= x[e], name=f"edge-linking_{pair_key(od)}_{pair_key(e)}")
                travel = gp.quicksum(p['t'][e] * y[od,e] for e in p['E'])
                m.addConstr(v[od] <= p['alpha1'] - data['beta_1'] * travel, name=f"piece-one_{pair_key(od)}")
                m.addConstr(v[od] <= p['alpha2'] - data['beta_2'] * travel, name=f"piece-two_{pair_key(od)}")
                for i in p['Nh']:
                    incident = {pair_key(e): e for e in p['minus'][i] + p['plus'][i]}
                    for e in p['minus'][i]:
                        for wl in incident.values():
                            m.addConstr(y[od,e] <= x[wl] + z[i], name=f"node-linking_{scalar_key(i)}_{pair_key(e)}_{pair_key(wl)}_{pair_key(od)}")
            m.update()
            coeffs = []
            for cst in m.getConstrs():
                row = m.getRow(cst)
                coeffs.extend(abs(row.getCoeff(k)) for k in range(row.size()) if row.getCoeff(k) != 0)
            objvals = [abs(var.Obj) for var in m.getVars() if var.Obj != 0]
            allc = coeffs + objvals
            meta = {'coefficient_statistics': {'nonzero_count': len(allc), 'min_abs': min(allc) if allc else 0.0, 'max_abs': max(allc) if allc else 0.0}, 'numerical_warnings': [], 'status_rechecks': [], 'diagnostics_skipped_due_to_budget': []}
            if args.validate_only:
                out.update(status='VALIDATED', objective_value=None, variables={}, runtime_seconds=time.monotonic()-start, mip_gap=None, solver_metadata=meta, error=None)
                write_result(args.output, out); return
            m.Params.TimeLimit = remaining(start, args.time_limit)
            m.Params.InfUnbdInfo = 1
            checked_optimize(m,)
            code = m.Status; meta['raw_status'] = int(code); meta['status_name'] = status_name(code)
            if code == GRB.INF_OR_UNBD and remaining(start, args.time_limit) > 0.01:
                meta['initial_status'] = status_name(code)
                m.Params.DualReductions = 0
                m.reset(); m.Params.TimeLimit = remaining(start, args.time_limit); checked_optimize(m,)
                meta['status_rechecks'].append({'parameter_changes': {'DualReductions': 0}, 'raw_status': int(m.Status), 'status': status_name(m.Status), 'incumbent_found': bool(m.SolCount > 0)})
                code = m.Status; meta['raw_status'] = int(code); meta['status_name'] = status_name(code)
            elif code == GRB.INF_OR_UNBD:
                meta['diagnostics_skipped_due_to_budget'].append('DualReductions recheck')
            if code == GRB.INFEASIBLE and remaining(start, args.time_limit) > 0.01:
                try:
                    m.Params.TimeLimit = remaining(start, args.time_limit); m.computeIIS(); meta['iis_constraints'] = [c.ConstrName for c in m.getConstrs() if c.IISConstr]
                except Exception as ex: meta['iis_error'] = str(ex)
            elif code == GRB.INFEASIBLE: meta['diagnostics_skipped_due_to_budget'].append('IIS computation')
            out['status'] = status_name(code); out['solver_metadata'] = meta; out['runtime_seconds'] = time.monotonic()-start
            if m.SolCount > 0:
                out['objective_value'] = float(m.ObjVal); out['variables'] = {'x': {pair_key(e): float(x[e].X) for e in p['Eh']}, 'z': {scalar_key(i): float(z[i].X) for i in p['Nh']}, 'y': {pair_key(od): {pair_key(e): float(y[od,e].X) for e in p['E']} for od in p['S']}, 'v': {pair_key(od): float(v[od].X) for od in p['S']}}
                meta.update({'sol_count': int(m.SolCount), 'constr_vio': float(m.ConstrVio), 'bound_vio': float(m.BoundVio), 'int_vio': float(m.IntVio)})
                out['validation']=m._full_constraint_validation
                if code not in (GRB.INF_OR_UNBD, GRB.INFEASIBLE, GRB.UNBOUNDED): out['mip_gap'] = float(m.MIPGap) if m.IsMIP else 0.0
            write_result(args.output, out)
        except Exception as ex:
            out['status'] = 'ERROR'; out['error'] = str(ex); out['runtime_seconds'] = time.monotonic()-start
            write_result(args.output, out)

    if __name__ == '__main__':
        main()



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/large_01.json': (
        'c-rk<OLN;e629kGuymGLXuL@7oMx-G_LjrU+?14xmKdA6vgDAIH#1ZD?+fq&0uT%ZjvtcD%S;G1z<zw)073ZE-yfoAc2_j{I&bpXKcc_IwP-1~b(3#b#j;$B'
        '#@QyXZi*#>*}S`5mwy$iT{W)qjcf&$4J}0>yJLhoN(k*+Z;EYE<;|{=Bdm67H9&u(+-;W+`KDaA|5Q3jJ%#XQxvt8Ga(lB}mv_as79zDKBcwjcNA?eE8~!C4'
        'IM*ANw^GkkYx>wVf!6f9Y|y*?W)Iw2ycFK6%9U<-d$Zc@8>!|)UX}UvrjS|!V!W65K8Vh?`@2F6uoNC|%DO36mOWpWRldC`j7I5<Qu+pBKnTx`8~Hb>XiOOb'
        ')&70154e`k*{&Mt=Y6M{Zs;oCuBH2nWw91<U+wC~rvr;Q5SI=BF{KH2D&cyDL#@==Wh;PiR4p7QDNP(|B{5BTdPJ-75e}_%m^4-XAW+!|H2MRDFk=pFNG$S$'
        'IknM;KGed1^shqU?O#Q;6FTp=jeMXU5^?`<fQ6>a73iuV{bB^sXQ!vcpyj%d#iD(*KP1TM0pv8l1;+JW{I^+tsq$4@8FpWm&92EeZEQqm6jPjHP5~oI5=21H'
        '!8VA;M_`%AAxcmRJf++i;aZf&CA3lq5k$pv?7O(X%W;w#c>Sa8h;d9fLdjv`*G;uwHTz1ca$BtaYvp|{lor0-?Asc*6#icBx8>KpsFHQv^=Qkh7^TpjdY6lG'
        '^sN=IZfmVdKHkL@%lo`)%EsSsE$Y@ou@=3WqFNRAjYqbNLcJ`$35!Hj>S9x@+5(wxg#CjC^<mH5^?#(~gUm_c5uu)_k)qR|ONsYh{=m6vmRaU?y}!F}`iWu$'
        '{p{a^$kpn0R~Oqz0-~Nr|0~LyTlo*6RMh2QBy+Hi@~VhxS?!z6pV9rUE~Q%0mt7V0MLgd`a#9dxwViX>eOn7(3Z<hj<+f~!D`k%u?nZRmHorv8Z4tGzTXbJk'
        'cV$z{mb!?#T#aXXCP!s^H(HmK7^hfA66IHUwTe{qq7DSD4n@AYjl@VoR_NLHUG1u>sPA{e>q1olt0vl2<xRQ0S{JfRv{P?%op0nKpzmvF@rM}Xy6jXCqQdS<'
        'j#TgO?>D9J)O9WbTyEu)w%gX+vib9us4j#rM3{y9`Tz<2Rq!JbhiY9%tE!M!LY4An8|52;E~(Lj^hB@1=l1{KKlCA&$ug!-y98LM`4yqrIN7R2OnZU#3!-08'
        '{etNiT)#;4i&VeJv<uKR09^ynH2_@$&@}*E1JE@9T?5cH09^yDYk+kPu&x0norC*I-!7d7M{1d)yR>)e2WyI0n70jS?3c!-H1SIlQ=0mvsVU9;(#(|Reraw>'
        'Cw}R~lurH9sVSZLr87fXpwA}_W-P%UOE6;z{#b$;OYp}M%vgdymSDyb{ILWxmf(*in6U(ZEWwN=_+trXEWsa3Fk^}RvBYL9u|JmBj3xHR5}UEa{#arwFHum1'
        'KtUA(f+_?Kst_coLeQWJ!GbCT52_GJNQF33eXI&`r25zu0tHnF2&xb`s6vpS3PFP^1PiJVJg7n>Ar<0C^|30%k?Lbt2ozKyAf!SZsXo?<<4E<fvp5UEHx8Sn'
        'vLIC9kjNja$PiMiEX0P@lOx$+)v6<iwW}tCAU14nfUuP*38|V#vcZ~nj`@U!MBb`wfw4s9Ta;Stw|k(ADV?Ttn$qd#)9Is;PWJu+f5OHAeQY1Yc!xK(E{ym7'
        '!Dm{+FYn6jUf+0Z_0+e?^j%^rN6Z)-`@?20<n3kqy7kWEDj11phRdUZ5#obh4i!?V!e=8ckL!dEM$f#Xi@16QORd31gt-T!L4#4h-QXLH*=B-wFpPb1v^5)('
        ')CVQ%>*cVAT5-f)*Jt+VM_ixy21{($CqH5!@%1vdKear*--M*`k3Gar$b<BF66WU51bcr%h6d7y3S&WIE@{FOGPn?V6Ed){b_scq9#5)j&y}Ixgv7S%(T^nL'
        'VS4nRMw+*s>E_Rxjwdibo^Szp8g^f=Y|P(&_Mg8>iSn))=FeK#PGF^RuBCK-Q7fX~AKA#T_8gDxl|s<VFACY+w|9iIkX>>d^wsUi>#V)IpN8!5LiUVb3$5=X'
        'NA~M2>0{eW^yRiD>~CEx=zD7#^es1aZ#Mj<Z#DGiHkQW8hp`b{jo8&lT#eM#$Xt!w)tI;%Q&(f=Xatu<;Iar@7J<tma9IQ{i@;?OxGVyfMc}dsyDY*ki?GWg'
        'bz(yuh50(3gIRo%;QTb3f0D@gH2d5hL`>48KRVb6KraA;0OwS@k5G3XvEe>tDbWNV=?BP^Kt}W@0PX}ZRstNTLjdtk0LLWBGF@QMK^c)!47w56)&USVlpL&7'
        'IwToObu)P{K-42hN*w~2j3Z#f3fe141}iXTx)mtvM?mTkI7#M*u^L@Hp6)gLFa)zZ<?DEa9&MZ`Y^+Rdph4r_YiW!*Wsc`5n}tRU8AcP+@jT|38jfd{<3YH^'
        'aIDl-hX;!@$cO`>gJW5o5N3?PP5c0gDM@wDqW&2&MxVPgz}UzFG=Ml!N+eu&J?ia1Fc?aBssjiQ7)5FXL=6C8Gtu;O)1822XDXD;s1HCWmPhM#31XU&#F!ec'
        '8bYpeu{}UbTrlP;VDc2V%bChjftpN#?0N)Q_lnKL0C>={dwJzCP1)F#woO^4pw+$Hu^7fQ?_Rc;tQ}($ZJR_W$FV>i@gADmmjf0fJdRG=bH^a0ln}DcjQ49<'
        'VI1Z}8TZfjyt-6Zq!w`2H_9`Za!4wmN!ystepOTQFfpq$*61SsF`gN}x-iS&HJ$gwf%N6y;$YBA4alV-?NxCFKMgR)V<x1%_kY0i6)+#3C!k$)ae88Z_-TYq'
        'P<!`_u_vk#h_4A~(|q^>GvoxcX{vnc&_9i^32IZ}ddUhl0d0bnXXF>a*95dnn(KZRmM;mg32E>3T~dqus{m|5+WUPWcwK-^NP8!<=bHm;LfSi-E8iMl6VNWQ'
        '$ie9WY(m;aR<hH>*95dng5C+^YXaK2%#>Gf<_MdhcD_^PS>bB}+SzPPoH@WIq@BPr?F!xjz$T=f_*8i*_?m!r3UlTayaR;2Z>XK#R<8Op^%i8a!vAOLiwpfQ'
        'Ykcr`{{8*pB0e1+sW47vfhYZ)>^Xe!Kd{`UOjw*vsriX@v6Bm8aZ#JHj~uObl3Xm_B6Z<S&~CAJEMC5h!D-~VO-pjtdk;VQ4b{oFvbfYug~M6RB9d9WWvzNi'
        '7d&b?J_XBP>(Hi?`e$((>lS#0m|K)Ii!=T*@x$N1oMcUlv)&;Od1J9zs1|1f<STd{w7<CJ@W!ut7N=Ze@rEIj3kzZ}Ipq|S6&`rX0Dw5Su!e%!{R*yw$O_Rx'
        '05QfLL{=JCTAFbeVV5G615R9oZYUW95-`}$22L=f*wzS`j9#h9p9V3>Oh&KFWXi%ZC&WqU27^Gx3_>q^9VG;?!CN=HR)AuiLkVXthBi7V$vAZpegRWv5}dgx'
        '-1x`<=wM$1<wwr3lOQlvu}lFR3~(cRABMybIAG3W)QIIkzJ`?_AxW@fmt}bGBsL<4rTR$k2Nnw*G5Otuqcek~P=Q_v0Kth1^h(JjNx=pBktmTFjzZQtqa_G*'
        'f?fqX<qW$(uY#S?47)(D(grc^Vt*UbMnn@EM0f+}$F$M-*^KwWOvM6`)CGDK?j$jJ5V4&$zzshr(2wCJDR+Thd2;-HZWHu$jHby+$?de^z@4xkJqeh*U_T}f'
        'F=7FkP4_79f*r6Q5~tO{347&9$P7#>*u&^*aKU~g@5I=w)D}l1j;Z<`Y$wa4cmy$M4G&l*W5(Rk92rJUdPkdNQn)%r;Nh4Qk03sZNm*brFU4fc(#%6JDbogF'
        '55c6ED;Nh4!K9?_OqqvZQq*aReFT$208{QEm=u`C$j4BMV}{Lno7j*=jQHp!WBdq7sx~VpnTK3bCMF-bCEdTr{@5?E+rPoyw)H<-J}znU&HZgRDhxkR-?!ne'
        'Ex|;T51bGYkXDxu-#`2xX9Scj'
    ),
    'instances/I002/large_02.json': (
        'c-rk<OLOBk628x`VCihL(2W<lIc2N1_Lf7En=+-MC63KqjpRtQH;<bCz92<{00cwEShi(}ml+dkHv94Q2M83|e}77n$=9+j7DZi5{*nBxj@3xD+SbKtUe2n8'
        '8k{VP&22d&IJw$=ysiE!^|&6K7t3Z8vb-ND%jR?>D2SxI8@(-8<)*0Dn?}QYz0eA}532QQ_E;>dMf<0=sj*WDFK3HQ^;oTLXN&4<x!Nj`ts$eNerhh6T@3^O'
        'QUlT&nB6rpXbk<-4gocWerZiN27Y!Gw;s<_^fuMpbiDm=vwo->GarjhRopDg#!BFVbQ0fs(aGxJYpE2>RK)9QTUT?(pWkPjVs%?ugH151CN?C^sW2|vd{F$+'
        '7@A5-m>&OjWhz`W*ICW$Ce9D7WtOA!Vzp?(U(U*f%KLo1twT1jl+zqMHUOkqMyS^a-!(jDq4$)P0>VMFXqvOkW0g#~$m9W|hAZqFWuc_r6psp&wE|<v7)S{<'
        'ozd3N6oG)(8dLSY6;c|aKPrP)f0diHviV_E@1SOVzOP_v7;|l<kC+F8ZJ)i7Qc9~u*>FXB=}-_bCEf@Sulp@7ZXVRX_3X>0n772R{xYlAb+K%7)8d~Kgp3eI'
        'fl@-j1WcR6XJ}xM^Gsll0y4!^hK3u(j5BDZ+Dk|Z?x)y&Dg>dD8K3^zo`_P_09D5A)%~{KJk0BdO=HSkIsdOy_FHANitX~DrMQ`j_v~R+{r;dxa=YD~(Xy-3'
        'QW{tNS|~R9qZQxWZ4Huq`V?O-?~6@c)#39Ninbohg*vM)H}mqo4#@7Zu$`5ED34TDw&k*%xBOTvmH)j3+x;`wH~(oQADfy~5mDwTic}~4IcxCV$?pYMPcpM&'
        'yM6e2Uw8Aw0Q$+ldy(t;-FjQDk_HgltK@%Wb$i$Rp^Qp)HJCItxJ`;pnQR-fua|!&_v>xdn3a54Z<3C~i)GTx3CgYZ<f1u!wN<fHMkimYRaKYQ+8?FvR-Lx0'
        'e@N=PGHEBb<i6Z|t?F$vvMrNct)>&Rl9Q_aG+9&|rKemZ4a%>J%{<ZBOLib=Z77TRU7|E8S!HK;?tH!3l-v8Yin=mY!KzNyo9eb&T`$UpCfb=dxha;-8lXGZ'
        'vf@{z<fhu0phT75n?}?2;r@PEsYu-vD#6vNxzcLYx?9zM{*Y`-6$_PS6}~P(%6^^vMCD<#*e3H$*&HcTs@qjkEET#MiyoUubS8Xm|Nr)>OL<c)L;18TfT^Bd'
        '37HIYEdlcY%>!y4F!O+$2f{p%=0Rp2<i-J*7Jz91m==I(0hktmX#toPfN24k7Jz91niimG0h$(|X#tuRplJb`7NFcErJEhv)m9&TquR_gbcy)nOe<6SV@n#t'
        '(r8Q5ur#%$Sy-Cc(mX89ZD|pf7PhnuOG{fi3rlCVbRL$@Eop_=kTlr2gm5mw&LxC%33e_aoJ+8C3E^CVol6Mk66{<;IG14O62iFzJC_j7CD^%ya4x~lC5Cf}'
        'b}liTOSE%|;asAfOAO}{?Ob9wmuTk_!?{E|ml)0^+PTDVF43t=62)vJirFBF*)WRPXcV)tC}!hP%qF6kO~x?W0oHVw?Eq`K%toS^4WgJ0qnM3GF&m3wHXg-n'
        'B8u5$46_|zO^4YIu%^pwB#PM}irFxV*=Q8Au_$KaG0b*=HJugS0oEjO)sV+{=`ci`-3Kt}@HfU)v4~=bEQ;A^496bGj>9JywH_o<>#9Te#+bPQ`3u(ehj=iH'
        'vD=;JX$<=uV0&jSK2$p*ihX#@OybyW#M}N-*lw>+M;aJuV5EV|rGcL;8gRDRtZgZKpN>DZOJ;3Y!IRs0_LdnuwasSlh4G0?VY9E*>cQNmZ#^(KmCbu9P7Lk1'
        'Sa(yLvmkVqn}t^XX%mR6Y#=JHGSVvhY{mX*?N-6tCGXX)au*S;0ds!8L(0HahV&Vsw@Q2OERR1J^2ZJRP|g0(hy1Zf-X@ZOKYQ6H2mBGCkW$wl5mpw&CA!Ms'
        'IsWj_SsoKY)oHQ5&HH}5g_3QNt4*(dWo=n?w=oQcxnIT*OtcH|-FQ6~TaoW)t7D-&NNLd!qem>69i=^&U|_F?vS$#?v&%ga(csP;!QulKxx>;jzWC4$1QE|D'
        'zT-~X&zijU%DuZ~Tfg?2B1{w~uoAf%N$I=SSy%5*WmgxnrVCT<)wmK2CE~j#l+#^5hNrNrw^((CC%&tru2tWAy8Pv-4a7X=o@eA84Hk2M&%Gxkqwc%Qm`$g+'
        'JERczD-;s7)x)Fi35lrt*CJ-S@zA}jC@<kf_uXZbB{F8)?tmq(?kq|-M&Shgn|wc;TYTMb2xr!>@P<L~4We(5`UaVAkoyLOZ&3OMGv8qD83dn4;PVK49)Zsz'
        '@OcD2kHF^<_&friN8s}aeIB9DBlLNMK9A7n5&AqrpGW%Fh5DzSzYo9joc`9(|8JA4=70Qc^11z?y#VNbhTRIF+zFuA31A8gjn4_&eGa5oK&Svy0d@*xF93kl'
        '6d<ku6V@dl>ueO-M%h1_u(P2PfKI@Cs$(Z0It|*$OoFKap%dV}mqeIRAjFLV%k3*r*GAxkn@;o^^c5JO=_T&lh-lgXT_6ec0$k>q&juYx3Ow^&LJMTT%v6AI'
        'FOka}d>XRe3*;H|X}}?nnKu<$pnK3}2hX_!&(3G)4N|G))B;BbU}RcCg-v+S(dSO2S;lfta-k1P8+uEkg9n0^pm}CRj@l3uDI+BJWDmN?nNR)Ll}HCGGGbnX'
        'NV`z-G^1$d7rI(R(hC6Q%mcz6=IR=d<(413Q$c$(CHGZxk8_@apwblR6cE-62x>>WCk)mbiG&DGx%Vc>=0T*)lZ`%7Dxt#WtWE%MNEhc8Ciot%Bog!h8F4@!'
        'L*elhw4Fp|;3Jg*nu0*Cv3@gPeYa_~d$g+4u-gtYp2F((SsG;Nl<f9BSc(kvdF?&~ODV~?Rz=%Pa8+qq3R_)yj#}03yqs#>?!LyV^N7aC?rSAasTj;^zvgj8'
        '6?Cv2I~&Mg18*-#MTR;8|7@RLYd|1Vk?kG~Q-jST8IA8*s#v;JF!@ohiu$#Yev*h>%pb#JX4e<!Jse5qo&PWw`_sL2UUFV95!B?wKn*X(vWKlkP>(qMkh~n4'
        'f=5t~1pN${ypzV~p?QS$2<tbf0eGpRNHmYI9%22yv<=6j<`LB+s!w)R@^Ubbs2)*$BHtvBhvgB}=Ll*zyWNZt)FV@$KJZ@?%Oj}A<;Pnl{!Oqvg8GAi`U8~P'
        'HJl8ZM_7-m>Q^kYcLMW>>W`0VI61C<Z!nLjKI?Tgyy+_EWWYS4`ZB&P!nu3_96>#PTYSZ$IAJi4s6HiBU&CeJG8s{Q8C-pQgWv+dJfixoQ2imp`Z2LQf_hw5'
        'pC6b<RKGc@-=}h(^|bA|fO$mqN88tf<JZ*Lfq6vr8GKp1hRa@OjIcf`tgpv!fFr6$vVQXg2V5kUM^MLu`g(lKWJL94Q}y+GKL7Wr1N5W}zbSS4YUY2id!^pj'
        '#9lNR>_x|YN$&L3(Qv}E$Ub(QHv~`5lPBX}b>e+J^7K+-@vP{$?}na!oQVfszp~sHV^2@ig==^Z-f`awK7E-r=kxkI?<>)#XE6=Iv9Lq@>m9hj^^PYxG@6y+'
        '-1aP=j*i<3VEO^4npe5&=Iw(pJr5MTe6!Ho1Y-Ig#R8{VS#Af6>2ZAd_%}_w?LVd;dbj52l_gG~vQF_e72d`#)AQK!J2rM+eQ)q1Vuu_zI_Iz&)E!W2XOo%O'
        'B!nr?r1bT^(fzt|M$JA`ea9r-Mko~^eN!aU9h{JJ&tB!w3JcL{@znRuA-Wfqw3}%WXP&`SSS_3SK1My4K+1^KL#W@jXtvzDPFGehrG6{E-%iDpW_GhB;<Wcs'
        '3al`K(;<ka2n2lXnrMHCj56>weA02uIZ976CeU#db}Oa6)e`8IVVHAYFD;Nm>$TkKlqBt*Qjli3uagq!I1;<_m2RFz`Y;gt3VQQV2a;vEug4J%?YyLw3ca~Y'
        'js9^~!zk)B@Ji8cdxgyHoJMo-HDW>?NY3mIbHeQ~M`gx6cQ1zCYd{71%8m@(+XVHM-B7sF>fWa7P9qM4t%2Evt0GCP?rns-mCJa}eRbD&_e!O(>qfej%c$Mv'
        'E^`~i<=(;@Di@etSH!JchK&0PPX{t%O!^8>2a-8G%&1$s0Co#HW|yu4bq?HDcx=d(^cEi18Zx`vo3u-pHthm)U*+jQirh9bcS~1*)yu7~yrFiPupp@`Pe)Q@'
        'Rv$H8c|+}TA$*mGL+eJnB_VTbR}%C!doyZRQeVfxp>_cT58OAT4Whue(WXgI!NE7-4O~y{Dbwu`sQAN~PBOQ-qpDpVY7m%GYBij5`vWRBh1G-5Z4Zd4s%;Fk'
        '2W)0ti{$p&1G*&Vb_Z0oDKZi04yfGZjEA}drZTtdg1dMiz(k-sVAFSxh(LEh<)+MOpgW+N(g<OJ?tn@I<$0hxU<3O+)Euz!l81T&s>vXyq1J$kC9UFiI|C{k'
        'g=B%wfU2-C6GLObvMy%OHZoPtQ;-yfaqPy0P>ZHk>Ezc|7-gzhigsP}7UiaTEEmJ_vRK~V?X;>ozcR;gHzug$6d9!qdE2D$)3;Cm2U!l;;s'
    ),
    'instances/I003/large_03.json': (
        'c-rk<Npssc7QW|KsC2ejcn|yZsi$gcZhh$Po0C$>5@T~lksOKk^iuin18yKd!IY7Bkz`yF6MO{U_I(coK=JPnlgac;Ue1^Eaz6dX<Zp9qT8j0qoUa%8tXP`H'
        '>1w{c$!CO4FPhW4;;-Dc+s4IwRkb4Mt|iZ_%aNcUl8UzVCST{<dAZqEJuEg$+d+Gx*sNy{^Hs5||Fk+)dK%%?Y`HBSiuKKGS$xUYJ0r4lWQ^1==8)n=-|#Qf'
        'po!ZsyRFm`PSY=S6L6>Lw@QXN4ZjXMt}UJ!?`?~PYj}NfySXnbH6P~NVt&2KceR8dt;DxZbh^I(lA8`@#^YtND~rXzp0Bg*e0`I9jg>Qs$~TY^CLKen6Z1c+'
        'TV+~-wC&$6+zyx3eb$Sz^7DP8nQQ1`zFt=D&u974#C@^Zm18=v%%~s(Isj(Us25ZsbdP{qB6!K#B*H<pj0dEo0kxz#f%<?}{Vn#j^3tT-&L2!xmL?ky1WHK^'
        'XhSnZA%fbtUGHn*rS#86;q_nnc4KtDUzgPlm4AM}gDXdwOK?>q?g7}pKLtHyIxUuYMHcm~$3sGb9w0&U>%_ReH~*Hi&)fN;W`@n@S-C0at2#F3Vv=z#C@>}{'
        'O3o!Xi8!r;c(@0~HAteRU_znRZq8jBYMenWMF=I7YC1fN?O6_>(Y^cc^@UVqC>Y~%5BR%sd%q~}x0Ncl`QpC=-0zIi#<#2cn&W21-?RI5@%7%Y<ZjnoQPZpG'
        'C3o)nWp3!`k6L_tyK`9b@k>Inyqj;!q8z_&X?W`)Uz)4Re7nf+$`RQn3cFeUhq1^+WtXq=MNN?Nm9f9mV7Gte=K4RC<U@r?;}N5t;Yf4QpR+38Tlqcb+A1@f'
        '?{@cJ?#i}M^hrPccPDbWxZUjX^`uIO-Nod8d2w@F{b7`vG#H#z7~D<f+kCRC*uGr-Il0^Hib}1?=goG~lK6ZzsfvOztG;+%UB2EKUmB$+pNn--=9ktU)7_1^'
        'Y+e2|DR1*hUEL;k`Swdu?y8nuK54L;O<g2Uiu&wiS!_)|`EpWa`Q?1OnAqq|nk1-o$mfgOiRsD68a>-<7n|)i-`#DD*Nv(st;)$}Tig`u%Vl2CL|u9(*Yj01'
        '2xzbMwD{e0a$Phk7*S*Qw(4nje|NVkjHj;WCcwqIy3=}Hn_HBB{xsR;#up~c#(iyojQ%$G6BCE+ayMCQ^XkZ`QrxU3^Oec2N~4F$6RirL>i@reXhU9srH4;F'
        '1h}&Gm5^y)Yzepr=pIn_fVl_UJrM4JbPtq!pq&G7H2_xwa5Vr|18_9}R|9Z009ONWH2_xwbTvR%19UY&R|9l4Kvx5FH9%JbbTvR%1L|r(p$TMLQR*RD7cd8*'
        'Zs^+JeHfIYEB~}7jpNejOVe>_>Pxe6Y357wacS;Li*ae;OUrR-=}W6|Y2{1nacS*In=Bub20xZC9!v0J3FEN@Kb9~aOYma}<FN!kmM|Vm@M8(%u>?PsFdj?r'
        'V+rH21V5HA9!v0JiQ}<EKbANiOY~!j<FQ0PmN*_u^ka$Ru|z+XI37#%V~OLjL_d}|9!vCNiQ}<EKbANiOY~z&$74zTSkm!W(gDYkC`Kkxj0{nXj8TkCqZpY*'
        'F*1*0WD&*4GKP^4u>F9M53v1^kx3LILlh%p6eH6pMrKir%%d1tL@~0AVdMjBKVakoY(HdV62-_6#mE@N$TW(PSrjAlC`J}hj4Wdq`2gDw82JF(4;c9X+mk4^'
        'AMhYXaqOY|7BMIu@ZbT47<w=YI|m{^;K2ioJmA<vIT%$h2S_`B`9Up)C^Q_Zt|Er3hR+Qw20I5T_kd3h<u{9|QbT`>n7$8TM@4C(qc}FI?hHpW5XIk7m_LwJ'
        'L$=rc?2ny1sMl_;5`885O7xZJ>(uD$7mvP%6SDfTNoju?Sv)om?a$8g$0onMxn6&c{L$HFf3BBKhon6FQmpUYMXlO4cL~N_fgG^4pBLWR<KQaxJy&@dxOdes'
        's<r&%isPQ*dbBg6vgz!T7t0a13=QnTHRcvIcGbR4CWA%{q{Gg{xPfY5pvl6K-uEIX$78`qI`ayaU$Vlgj%B1*MSR4MxZY!ly{iKD4AX&(ro&$E<AEh&m~1jC'
        '+2m8uq{glaSgb}=pnDNi<DJpkzz@#)Z_Pe;t04J28Pr3D=qvX#@=8Mm&l-&H<O>$3_$Xz0V@!XP8BacYa02=QAS7ccxlg9}0u($>k}{H1_;VJlJ>;+$KBrGf'
        'z}PA<PLjg}1pWk)d@AFDdP?*odAgzHr;=ne<I<?|uAdUHCk+brXt~{_Qoe_A;R}?Ii)S5!zOTY_al9k!?<;cS5KN`<IqS_2Jat?=YZ*R*XO&Ye{1?yqOmzgq'
        'g;RZsyEv<1&2Nt^KS0!;!QpNU_KefvBx--fV28?qNzu5yGQ+(DQF~<|YWK^5-2sCs>$qJF&$@0t-02~srmRWSE-4+gR|aGD62wjVAMzmif!&J-c3{z{-7iB;'
        'qV^^oSY8_}^f^mO-emf(?gBx(D}UzgYwsH&)QF)*8fs*rMjmPup+*^MRG~&4XoQeO5V8nD7D31&2w4Oniy&kXge-!PMG&$GLl$AkA`DrCA&W3%5r!<nkVP1>'
        '2tyWO$RZlD$nNL2FJye}-^RH5Se3$$(~FN)b@({_RKE#EN&CuKbDj*(OC-V(AkYW^?*veH@8LB9?HvFc0mw9X9mwW9%I-W0<q2?K1;~V8(h)#xd*Gb_<$)W3'
        'v?g{hi#6wUd%5kue|57FP^|!T9e{9sgsp`Xx(=A;DqsOx7Z?j&6+!zdLZ(1y_ZF<}fpjVe0vPaeWlXCh_2S5fQIK4_0;CNz^hRpm%X-gB8ty^&sf0RUC9$c('
        '1b1&iVQ6Lbu59QQ)(R$x=g8Ji#KxK{;)a5DJ=lEKObd&Sg^!M5;B<yeFjpbw2To_4yI}#*o~PY;ttAcQR%emOxP52WQy5hvpfcdhH5oer(Fm}N1A0CI-zVCn'
        'uc85rTl|>(l*+qD*9Ga6KtgB$0$uF2$#6e81~j1zMyS_Ai&BD}fI`ns(z#M~w;)<!0LNWu-PfPJ3?{VmwE`{zDC<((gj;eN3O960YN1rf4{b1jWYxQ?fi5f;'
        'kW6WxuatiinGxkBRcD9o!cZpHUc8i_mMRlE=uFaq*}z?Tgkc#+T0JHAXtB%fE@JIl<!&DxeA=ww1|3pcuwD0HYbKhd@wa8xW(t>OgxU}^lcUXR;$2fc?I<#<'
        'Su>r-Oa`<5GF89L42t!g%fXxI?L?ByD7BQ+OzhB#B5YGV(ZVxDq_R?t3P_k$qMnEl8SCk*nHZp%0M#p@YE^;IUJ2SL!8x;j`e*$re(m9kfEc!|)%&GYpEBdv'
        'fNlD-9gudzQv3cmNq;zh^zYSQCJzPwfR}Um(b?=i)LreVn-XL^K@x&a9-H3_+YoR9SEd9>2s+mK|3-HmMNWcHf=~k0ca)rjpoE~)8CpfD0k4aj1fT?<(}BzJ'
        ')SCpL1fX|=QFuw*BmgA<o&VJHO9Ce$C?V(s$8c~oxJdv?06Kd_z9eoEfD(Ytbzb3BaFYO(0Q9DC8S~~PoC0zZgx)=b&c&WL0!~8EJ44XfmC&~aPC`%`#+@WK'
        'j|MmiK?y;pRJo21I0-@Lh#)u*+`%aTCn4zc5p<G8@o7q*0&)_B(lGAmz<E-@NeFtc2s%D9P7^o@L1%;@NYl{?KnXza15)RLn*^X^0?-LyGoWIm)@KKugrPK@'
        '{R%bgd~uTi^zNtPUJz~X05=Ihrv{)?D1h$?I0->ViJ;3gsg@9w5Oj|7ZI_UMlMr+)2s-g)r39RWptPPEebpr-;3NdS4T4VFtqC^?Kxt?8cLV1`3!Z5{{t>*Z'
        'H`V&Ye)=T%nZQ@@;Q26l@B?XA$7Szv?>!BEX!7a}a_D4#XfpUI&Z~DrXwUG*P4HW#>4(;1JvjWB>(zT%aDR>;Qwo0X_UKXk)}*=b!NC`Sug+oS|0M&k@4>+*'
        'ldsOfaWDUXGV)RBt22Kb{o&X=T8j~Xz=Lqw1C$?ps?#r0NnX_{@V29w!FSuw<7J;0#LJ^kb=`;UU+k&w9DgIQK{1bhE`HVAIf0o4;(w9-6~C>0`dhKQPu8FL'
        'Xy&=bK%vo0mxKD%bMW+kxy~ESkRO>@cw;=itp_Q*v(e0R?&bDTjBkhH)1IS-c0^5{_nGARe!uMKJxIG8WXFW!Bi@y37mvTyi^rwEc-%pnv_l)n1VtKH*(2Bq'
        'NUoVH&`x<*k2;kAW*~Lw5r}mi5Do5m<`*`a5k*yKRYG((P>gtY5I(3dV_K`goN_g<*Qme=gTRDe_n3y6B$Ni`RDpCoC_-pp3Ar0&8!rgOT><d96EbvdfYysZ'
        'yVF3KcLVC@J!S+M3s6h91dEwgULfp~l=Y+FLb?LNpD@9UQY~D8Zf@TCkx_8{2+AMknOF*<0;8C&2Afb3FH}hUsaNABV6GJi{=67wTo4gjg0cB18P$QgNo2ha'
        'oQ9@7xHS`{8%ylw=7bd>#PtITe<>0&jl$ERTdPzyr?nSN?53c#O*l<u=$VA{uv02PloT8tRA4+rNFOW#A?Vv%m}m!~-v^5$hOlpwp6d|w`=nQ1Mh+JwO-=*n'
        'A?VwrH_5<4&=);75FUblpY)1_pigY5r1o=~_~c;-PDu<w-};dN<stA}KT@iK;Kv@iT!g@HlU|E3_$>=_@N(LM-zL4{Ves3er(P&5_HE89>3Q1D$M!idl?Y%T'
        'bPp@VLfE&CRKR5j`_QE{q7WhMTSp@CKw+_O9clc?LfG$9lCmK7ZAzkGB7}YGNG-zHmpuo1uI{jpeLYhs1K3Af&$#k3uERd<vClnEl0Ei7g=%Dd!i)?2eCWX4'
        '=Y!^+A8f{1^c(sS0ciFmlbO05GE?<6(W|PqnppHB6#-=S;O9OKci8Sr0cwqblq7awU@{H@8P_MZ^1(mcI#uNhhVrE+QB#&xfCPJBajkS{^kQ?C`+n#WsvpA%'
        'kPv_cwZj`mJz&{r+kD}YW5^F~)(1N1ktrF5h}t1Z1tCz_4!|2{;vPRy<@wpx5_<!teAqD`m&OSaA&}91q?jqnA@b-MjtXtZ=GS>SpMhy7nHgQ05vZnpJGSi{'
        'KsR8Y{$2}HQ85f_;5%LB+u|W#_M`my>h8Ab)fA=+w+)*%$puo0C<URa(&fXq5B~=geb9p'
    ),
    'instances/I004/medium_01.json': (
        'c-rk-OK;ma5WeSE2tFqQAL2vXQx{n5t%tTZHxLwwO|<LCt|VvMF8behNWDmzQL4mAx=m3aHHROEGv5qJX=wj@5(KMj)uegaq^sY8f1wSMqO6;=%v4h3AOt{O'
        '?5`7qSEp@%U3^tz#~{tpjTTGX3zX912_hT`iaP0~Dpi#>+e&N5wz*ol9mTdxZqiMWn~#H0+E4&*lDsNzit;kai)&TZ0I4kupx!_e)6-G#2MB0n3z92srX_h}'
        'B;1m`gSN2RZ>L&~w+V1p6`AF<>8rN;Mw@t(Rz-TTQQAU6We51yBUk1ATEXxH*lvotDYA(xpOPvqFO?(IJQSK16von?Rd=MH^-LiZhz{~^r?$de&r@cNrg(1*'
        'v%SpHGS|ebMCF$%$+mSfXF?Q8#yu9qA?AX6E%427Xp{7gC?WoL+C;*Lu-Ic14+R#{9Y&2)92#Y(M^mLYkc$oE;G8iyL=^cLq9MUdc#W}D9~$8#@@ufS{Hm%g'
        'n7l6=ZKHI$567=9Th5&9L3RTVpU=HKfzl#ZdW$eK-@$=5Ns-rklNA?x_}e5Ot28s)!S-X)Y@2jrB4bjY2_%GIBt|iT&$iblgm-I*h>Qt^zlaNlDYG<Oz=oJ$'
        'gF-0AGGb)fOWIycWgOYrwt8;{ViF1h|HQ$PubXP0HTz1Na;37rCo8@Nqk-Ga-fV0M@SW_-;?o|s#=34tm^~G=C~Ma16t<zy23}p&*4B9Y5ML~JY1I_X{J0!;'
        'tQ(cXs76(p+BGxSHVSp3K7&UPm0E37W_HGO1OE3G)Q2Ot7k_Ewjb4$!2$%=EBMkbI=ydP!2jmV%OOn?0{(9GRr^A@^t3P|lS$4IpRT=1ns854`RB?HwKY&p|'
        'y95Kh1nVHJR8Z?(zS(>UcH6qpW(6O&RnTqU=_b&J0k~xbr+Ro<1D9ZQ@UbY1Mx71*fVxW<RyMDK=1K+TNDFqVx-ObpOKKIgYc*WiD>*1kZ;%%i=uvr~v-~Wr'
        'vS5f_&?bSgL8aMM0Ga>`c6MX4ZB?myw*}V0R7k5P*jB}5QJ&>WZxiOc4KC7+KKi?{jur1g$wkqc08sF|(wgf1Znr6bsf!c>T$FmIvNY}%&6ig}t$+&%Gtk!s'
        '2<#t%A3z+cybiKT=@yt$T$Vw)f$Y*2-DoB{6VA>5-%h%a>%}rIA9L=nhm#ed)p*PfPcEiG>;|<Pk=<Z+gWC;ZH>BN&tp>I&z_taLv>tU^t9d}_Ew@tD_M!9Q'
        'WU?o(-EId>=F!AO(|I&?(a}6Qa?xxa&0I8}M{^e~=F!4M%XzeP(eXSwcF+*+IW%@-iRWX9-B{xJSmH@6(V{#-i}D07$`i6EPw1jNi5BGvTa+h!QJ#n;d2&Y%'
        'PV(fA9GvC}T9PMs<ltoYS(t-l3Ey{FA{RxTE{bKmC{GsgJ<X~`>(b)HJuJ+t>iSm*o-YJ%oDfVO2=HykzWb~p-N%b*j1zcy+S@M&W*V6F+?mQ1VC+2X+V6T3'
        'DqQ!Rx4g+HJU41erg3s&q?`))oRM@g-IzPpbSKthzaeY4@p5%sCZ?mtWb!jH8;k>5(IW%{PZOk#&V#t0M)o#ka;hwvS7x%}FtXk2P4g?dw?y{`SnWS<J{@nD'
        'd3W2Piy!jD%N8A@@evQ*WzU&YyZItC@gJja?L)LHJ0#AF`zXXdA@K>RPZ;@x%qQeNq3{W%PZ)cI*yj=Uc{CITh7!l8vA(hXptJ46>hy!A^uy}Bt)lX-`e^!5'
        ')b+Er-@YSg0ki|eEdYmvvDgRTJ%ABPEC5DR4U$vovtiH>5k`H0!HMp^qIEf&xJ+EM43WT&I?)0&H|N9UgAI_KhNuNZp_B~I_-tKkwEeNmst6Imj)E>Mnwu8D'
        'xrjYBq5*&f7CsG~6Fd|VVgn}^BPZ?Q*Is6vo>+&Geeuy94lKk{3?OP;qoS{McRMZ%1*ap58|_qZG0gtExvSBa4>%MgVx3TzAkD2<NJwllVD)-f(*437t{Bkc'
        'e;DsG&Yp5wd@QSxy*;iEx}U|TCuQ=1v|}HC9-e<%A|E`*EP*eH$$PHy@8j=RN*;^A7nzc?liioV7r^8he#{K~>6pa#10RpS7fIw}@b}ZLZTw99{d7e76g>%n'
        '{|6@T$?_R~S_XeSDv$FPa?)|QQu8&i_2az`edjUfExoOuWnmwhH7WS5AFH16-A|?7lH0?~x-V@9W=)Hm&vSs>o?H9@xpjQDriI)^EAeP+b5b#H+}#585ygG6'
        '88f#!JlRg{uWYw~z5q>o4T1~m%jKvCFe>J%@+72)IvSW8UlPWII^|*B0YnR+A&!NwzAXEGM0w<^fyWjNo)ULo!EV2w?pYaqff|RLAiD<MZ_9Y#k#gc(91yn#'
        'jzba&=8MD#;4Xk1#FE6^7m4wD1i8VE+*sl;l9Kr%F~l+=6#F7E#F9st`$93sk|E{`h3IX-6ieTAgB$=+9M9}hU;~!i7Yj7-KxyoWMITMbr-(WEg4}2l$Op_$'
        'Z@-qoA(KSTT+4tBm_#$zGUld<&0a-O8sV9H8PE{Rc;;RP5(Y(c_cD5AMl;tkIFwAt@mj|JLxJ0VA~5}NfRT0IryqB%bhEo^wGO|W=wzgou{e%6<&24##@d#X'
        'Zzul&GuD97'
    ),
    'instances/I005/medium_02.json': (
        'c-rk;OLN;e62ALauynRrc$1hp%~oygEr*%8DJd3BAvSkqN+Bt4GE@HV+u#EPAeagrdF>>=#3I;ebbtM!0jQz;eGx^gJJsf!yv<j?M1R9Gw3JoT=2fAxas!PZ'
        'uqh9B86vC8{(V#arKT6AwaB-+S&FeiDczqSB2Yr{(0ZdPRp;%l)*6c4My=cz<*v%^^KH55J{qI6p&-1?Hg$PlRyWzEyi-*JB8?>jQt#jq^UJB>pU}XN-H_dC'
        '8N2CS*OXW-e`rsv=ihy`ox2%;SC@t5b@#5`9a?SUeO{OO^;T&UsX&9k!zj6`4tEN=X8?CwHf>pWzI@8+yt+|NqXweXxZoI3VVSI7<exR*F=Em*KU~`SHhP$<'
        'Xf?!#&Mw=@BCj?Yc$KNmjmnB$)6QAIV=kEpSb$M18KyxSLSr0T<wR%dQUL`{nnhyHg20HF3&u`ZH4SlWl}(Vg&hLSaEzs~pln4)DL}P-}pe?rMV;dYQ{|4q('
        'f2n#079Xk>UZ?Ks<Nj;Qlq+l-hU^DyK7R<p1WL<|(n+El`2++(|54EUjuqDj__xhI)_Kt-gx$xi-L?6)3k-BdF()Dsf^wOp1Pe|q4P69JYhV;}E;&nNf*=&q'
        'p4``v6Eob2AtV?=i283y{}vM}zz*x}pIt{RW0W$6`O&0r+WJtmhg#cmtBU`4bG`wq0o?7O%WW9|o*k<4(*d$$)AT*Mv<h03HR@dsiRg1DUf(uWc6_``D46@a'
        'Zp(JQ-v)Blz1l#pR@H^tw==SR7@ACd29F>tjoPZB%Z>RK{2wi7j(hH||E(qO^^62Wz&yy0(CJI2`98=WfooQmEN_~_-M$?bh>7*9e~ltn#qF+9RiqiwTt@#@'
        '<;|`B07gaq9E|iFY@)nYQKR#GyZsXFcTK6yiaze@Xh`7sHqy%hxYc#eb@!?PEWzmLV_B80x-$NNx*O<LwZBH~t%|x;E!wO4u526K(x|APtntd8%2C<9jW%Ts'
        'dekP;G{4I0A~Mm7dJ=RtsJyt1KoiJ<okQPZSJ$f9?*Mf$6=>B)ySlt7tE-LDd7@i#qw9RDSO1}}W5u7K<htxl08#L})|#5be!ndNsp}j9TvmFds_NV=+b_RH'
        'jRGtn%mCjIAh6#AKY}>an<gr1rJul*@}`RNEwD>lbgz*ZO!(0KeYhAxt|!YheY&N8ZPr$VR?|X@u>C;n2Wmes`+?gJ!hT5Xhtz(M)&sUJz_tb0wgB4}VAlIO'
        'WZiD}GWukZ*!FJl@4`#hYxlJyP3EPED^2I6sVmLqrI{<u=cTzTE#{?#E1k?sC$4llFP*y5a$Z_G(m;ecY3#-l&&LwGvBdMS#BMC{d@QjWOFSP-?8Oo-;vibY'
        'LA;2AWDy7HA`Y@e9OR2QC>C)rS;D~+{Ps9_g5N#|(IO7wMI0ncICz5JUe-LpZy#^I2ottsHk`6sF5-8xh~I2UEIodoh>mafqB(yGLH-yf?gH8!?bmPN{V~J)'
        '&Izx-x08=;=P-M0*N45$p--j^4z&mS%+`%*pD^qbwuh1HiF3C0dhxklK5pG8V8RE-+ZmfuUpt@G4ro2D%$XQ&VCNhpbG-r%GS5Lg3%c;NpMa0fDNB5`Xh7M8'
        'br9`%vfnPE$x=Mz`8jvg3(cD_OR<Fn#(sR!9Os;*=BBl<cH(RA0)8B{;Vj)g`}`(Pnlw+!3a^+Xvw7(9tkil1+3T!iex;f3k4H9J-WdQbIx(C&MTsTbC+~c5'
        'V*BKui})E&+sn3Q-Uf8xHzzc_efr(rJPlv`WzJV;QzH&Fl29WJHL_464>gKVV-jjiLya=fh(jLXkViP=5e|7|zN#}{M}C^Vi(J3gY<R!Ae6Pv=e)XX*%;B+K'
        '<_d5lz@+saiQzrz-{TmGgxd<}AV5a}N>gV9<c@%2ArJ|efQ<%%d1~9h1_5L=P>gL2*dJo5OZFPLZzLB~7|;qAG?aSk`dVUOK+JlHB%bOsy$bC5WY;Ns0qNn2'
        'V#+zQB@)+W5hsGo!h&KUDGdY<PlI5T$dDOmbc7P-SV4SG8IoxT+F^_|ra~qL+Up70eiOsv5r%$mV3$gVwVK9)u`#~=+R0*0Br{UXlv0fp>6!=~i)h2T0!^G@'
        'W6nRilCM?>8d-lM02*~6qpPmRL?oSetKUpo8k3W$RHB#oFcnI#Ue*wNc88{S_QJ3}l6xh7zcBvik4OmhK$za(|9T>Sl^?UXzXjl#0)V~__BZ^`n|~If{!_w#'
        'e%1J?u)op&TUh_isK3Gg1fS1``i~3$`Q3O1)PE-S<EP0yC+cr&?~9QAhr=I#4=Lv7rvDXweXxJ$_+R1glkMLp{@;qW)!$T7I_y_!zLK(jCHrBgmKLh$tY6|J'
        '`Zb37rKR<^S@SHbO|ZnZeu<NOz|Uht(f>X4_-TlGCBOA6$tuSj^=fSEXW#x@JrPm-a<d*UG1M=`K5a5R*D=-<3R|xvJkBg^D$ESaK*4uRW+YA}4b)Lbw@J)7'
        'atgv@l3}9&W|#!1I92LJk_3y~!VEzL4kg@V6p#rGRh&~Z0+o)9V_{sHN_~oxKsni})FYY%G87(gq%lU022)u#_YE-Rd?s~(6EYEjY&}-2X^f<>Lxq{UlItrC'
        'F4EW+AZeP0f@!=UI1R<pkbz0(PK1f&bZLU1U{#$N0gnyBWdqfO<e^|1Hb~5ID45AOL;^^L?gpgO5R!+M8$$=gWhj;gN5&n(nOK@xl?um36H5amku(&`>Fx+)'
        'sl#dHvH@Z#=;h2^59`O$!K)r1kO($&)dR=eyT0OI^@wRg`OHlZh(zKV>8(P*r-aJ6iypBQu94EGG$YQm^6z<o4am7;<KOcD4Jo11J&*9ul^^?|vi}q1u5I{L'
        '@05A-?f$mcYJR{yw2?kFV44bv62z(g-v%Bo9xna|U6fV`'
    ),
    'instances/I006/medium_03.json': (
        'c-rk;O>^5g620eFuymGLXnYbor`f8lz2z`7HzmcQCB){gOgSXwO=c?peF1&~6byy7WP1`_60_L=U-x@xKvb9hdKX2DJ5^_!tj-qyi2l;o+L9MlofT`9<{NF)'
        '4x4;`mm;!Qw)d<2Pc_~ctm|xR%mC0^lrj@wggFufch(zKs4}Z}rI}*A+o*+mBi|M2L$=K~&7T7*gH$_j(@mK_<i$<8$?sHAX_w0K(O&Nj2C*Cs|I!A^Z9{r%'
        'e6VGD-<T51@_Q4CW%zA6Zxe8;(^uweJMQLYx!czU<wI8H+4WW#kPPw8;al&yDE4<sk56^R>%6M-^(30lX_*x_$}yT$<R&u^<3w7KnH$*`lk%AHgbwy^OMAkN'
        'c}}seO_ui!FbDZMD>f$iDpi{sm9BSH9l}6k;0Sv#0E#v3i5G<L86H^JJEYJuI0}ozm^12uC1NZo96>cc;t-WBlDf<uv?OaS#V}8ZGT{M3Vn{ggg0ZJQ1mWoU'
        'SB<y$Q<Xand0*7}w#3fu!|^K%%N5wjkbN=c>7zGKdeVHOOsQy|d?W|n1R!tpjV!MB`rkVJRA%d@D(pU`^{&pg4KsQ$ikaXD1Z4z(BvjZkZYVrH14+1G5`+K&'
        'JOM$hDXw*8Ordc@i0c(45ANdbuEY#uJL!Kk10jheP8dF1_f=i)*Y&<MSZ>w&zmsKOY1BHo+kI2uQl0R0U*w<nx<po0JEEzrdKP6p^)A!J=u6{X-d0wLe0+$H'
        '%=@gY^Ey0kqs!KV+UQZWD%a}14*0e-RH^!+Bhs`~YOB^wdCayt{vJVfIC6LWALIF8mZZ*zhNnxU9`rRedhh%Xk~?fMX;xMHyZgG^B}UaR{@uG=t#5agDk7tZ'
        'Y8m}c<u|wH4-G16*I;DUU=?MhiYim<>+RR*eplrNR`h9CMqLfhwvpKqbXd*c%nUCool6Zm`ji)Wt*(Z6^mI3RSW*8H)we2YwzlYAm3Mhv8B3+2cCp3_dnreG'
        'b2r-LrJhG^A|vywtXxL}dr>Qb27}7hw~?Mn`)Zus*!8X~Rdv79S=Ugttm<f2<~Mn9wNa){H2ZFJoo&q-pd0I;_(M-}owpFQtB$)gGgbTh`)#f>b)9K~^TIr-'
        'D4KBd`s*)IrF1Sd%{qM@K^p%+ex!LQH&wJQmATST@|z;cwpv{V(SylE2jOG$|F?G?<z}&r%ct4@SHt#-&|=(c5!e^lz99AmwJ(@`!R-rSUnKU0v@XC#05$@!'
        '5rB;VYy@B<0N!SytH;gZrjOQ=w;gvE`MXIWU%9s(Zyff<t~UvL6W5!Dy{YTX!rsjF=3#H{dW*2PaJ`eTcj9`>u(x!)wM0VR;BpCJF2Usz!d!yOC4{*ImrDq9'
        '2`-lq<`P^kA<QLAxJ0w`jb`Z^X6YNx(l?o<Z#qlgY?i+HEPabP`aZIDCi*_IcBcA9v-AzK^o?ifo6OQTouls~YiCmJkE|Vpo{^Iys+#2Fm`;*e`o?n<JIVL4'
        'l?Jn_51ymJ>1vp_7t=Wv;uw<TF>m)!(Yy^=U8Hl7&Rprdcce2payv(1_r%N|J%7u`&c*#MZmBlC%Zt7JQMv(OfAF(kd`!~oCb$pGN=FmG<C8hex;b**pG+XI'
        'Cyh!%qYi;<e+~Sjlkh+!WSSNho}GqrJcT;SG87<$MtLB}Nq|775jWg*pB*j9+;3+oW{PWE?k9|<)!6}mr_JzO3566BR`FwsIpFV9%QU1%XPa?18b8#~ns@d?'
        'cSp1)JJ4MBvZg+}?t+Osty=%KRq^evs&E}%o^&m~f$IG;tp490J6Q8sM>jF&bLw<%JnMaioOQ%c=FENM<HPjud(yXi^FC~lXB?HSxt;UsZ}vgCd)=NoFRVu+'
        '_>9<RBt9ec8JW+>eMaFkCO)I|7{M12_#y&dMBs}Ed=Y^!qTz-4@O8oG@w<Z62cw%0i>3LWepq}QzB^x94x)7c+&dtY@TF&l!GTaLZ3ogh$kqYkgi2vKK<|+B'
        '4&xX5&I|y(15Ntx8(Rn2&A`Vfd=N!Ho=HS(2kJWDm?GpwfchDvL{6HL=_4fNe8~EGl6B+;#A1nt#t|nataY&a3|fZ?Vn8t!g!mBA(SsxVA%-zKYa*7I*+Bv8'
        '97qq7AkOR=po^oMA&Di2#GV09@`hq03HMP4gNJFH@I0gsgvTs#<6!PXl9);+JgMj%bQ~DSK+g3@PJ0Y(yCk{^+5;Yog_MJ-IXY2I+90#`D8pkwmKSXX0_htP'
        'x~-nY6c0<N-LUP3jc(heF{TU#kpFC&Ma*a#6aAFVXubh8S>xKsTH~)nW$o+h&>4W<#vfzP#noGb2Fn-BnY|&d4l?p)Q}gCXduBWyUBdT~^?f5RtUaHa=PxX@'
        'ypZ-nRs9@fU08d0YOdhfY+YzO*RuJZ>iJZ%F08!*kIyFS!rF^1u@jPYVeL$Zz+s*<aCIT=OvIj(s|#r-shIZLn-`($C*bYswO%*9sFp6P?Ypz^N?iT8q`?oj'
        't}dkgow@p%$|L+JT>VU>%^W|p88n0~RJhGx^*kUiRLs2%5UW@CbbAF)gFb1^SUv9nFPim9)5z*v@J{;L&fCtideygC@RY3geJQJ#6UCFtO`rv6bv8677tFLh'
        'Y4v75)Eq*mPlpb#_QKZN(sh2VpW+KrZ?oCkeE~gbKCJz1aDDF=j#1+6FB^LcCC1#>!bW-rF1@XT{lUZh<_z|>{;|=46Hj+pUsxcPjEZ1)Ar|f<gu5Z&m`I-Z'
        '_>{dvA~1N0Td!4}2O^zLJ#^3^$($}t0QVH59faG2*>~y<nH0il)a$o37&=7>b{Y=*mPBAf9<cPa6T;A?NeMU(eI~~)OU%5jfP;hJ$g2k!8#yKO>0wY5fYW(7'
        '=z)xqqdqy%0V8+G<gTD}A~6v@IgDw*5`w*?i6G3k*9{G`<1Z{Zau{1~C2~7EVcO4%38y|ejEQ8zD+fG=>2$;nav=R9IKo~z44D)z6}=o_$RtP9Sy;#w6p0aX'
        'yK>P%6iDDepDm8DbQA{%oxw~{9%{3VnIrmXlWn8OP?N2Gg4+u`ZL&2O1q(IV##C|^=&{wJM<4<%wt8(RI0>}aY6tL^un_}eV(eah<j15Q`x&X}4@fn(?l+gl'
        'EhO9C-?p<3Kd;r<aBE{oNX<88M5`Y)Xx@E$_kZLwQcV'
    ),
    'instances/I007/medium_04.json': (
        'c-rk;OLN;e62ALauymGLXgo-8=QLZjwYMB*=BA`rw8Yrll_`a!yva=Ezb^n%AOOK|=!Yy#bg@OS(fGQ*Zh)ZB`s*r+X7^=RtctFf{UiEIT#J^fZo8shmU*=j'
        'jY42m?e23#XY>AkTm4y%H+1W=Sj%R>$-bp5r2>p_f>J_;*4wf!o1)t^QpIw!DrfeMYE$PA#kyLlj~bOkDumbhs;M5T`Zixx_hsD*k=BqAQXeFSY(6&pOEfTS'
        'Hsp6wh8j&DRFm23cPT=QhTmMh%HUkMuc?-%-Rfqu*>w`-L(x>l&AOBzlQbCwzV9Vx_3pkD{d3{*u4=n#=~(k6Z;JZ1v>K%=D(M-B0VtnaH;S*)<#CD<uG_!Q'
        'O@%8tPQC1;mv;)7W#_V}SJL@qUaoG-e7R}65C#^LjHMn70C7Tb;sxOw!vl+YyVN2Ko`i+tj1ugDmBtJu><Luk5QnJD5a^oXL4;%{LNUw}qMUfZkQig)caf?3'
        '5QG)azY4tdpJlTVkau+_2Sn7mf2d$#fVl<}8Zs|HfBxiklu%l&N;y}kp`UPq*8|9FzKV;Ro%q}3pPOQ-riIPtyxVleT2Ui9qnI+BG6cXF12M;#8K^k?0Sy=f'
        'VVGq}!sI7I!;P33b5K$UQI>I%xp(n!H$w<h)8~Jvj*!Kiu$1zHyl=Z^x9oO}gmPCd|LdfED?kh1u6JsJ%Z0!5U0r?Ii7B#e`yOg;6<SJT)cZnAMqib9bJrSE'
        '<l|j@TyBe|tGaN%m6*03%9ZHVmCdr;b^+O*g*Gq03X23QZMiO&YI-cz!u~yi_OR#X=08&ML8heeh=3=iNYUwAF5`WWKX9&IV)CMGclX<FSS7}wpZ$9;a=pCU'
        'v}GO1fN1B@|H|t2PJR%eqCN*BnS*UqG-cGvxxQO}i?*A#lCYxBn<g6O@M0awB|(^_Iv28g-3ng{(9!3ruDbGC+auK7if(oHOVr(!ky_fKZQ0ycT`ODKGU{_R'
        'o|%~(RqAfEsv4oETtza<uZw0GY4)N%2o#30Sl&fKlaLiShrY{A)0FLYBfKu4im>XUO;g=g_4TTh(}Y@gqnlzap8<xx7K%TFlAEfBAVh`Tjnvfcw%c_jJatnD'
        'f~#7NRM*Pfs{8g!)Rw{*f@a~qfgpijlOG8lnpGPun^Im0DAjEp6>AY)648V7!~o%w`v3iEpj;-)m_BO#U+Co(q1m|BA}}woc|ptzYF;q&A~7#g^MacfnQ;Lo'
        '0x%JPi2zIlU?Kn$0hkEDL;$?^&oEJ|$DX|(jKDWNGWg`mnc)}qZA%)5rLiqd!qUW+reSGnOS7;vv!#=;bYe@VVd>PC=3!}WOJ`x}%#s$t6Osm-O9*obHkT0Q'
        '5^OFZ%q7@dLYPaixr8v6U~>s!F2Uv!!d!yQC4{*Ihf6dmchIEVfl0Z8C*=;Alsj}%?yyO@lT6B;bV}|#k(W;HJdu}f?x0Dz1Cw$GPs$xKDR=0k++mY)Cz+Bv'
        'PvoVuN<EdAbV{7KNXR54=@jOl$V)c{$rN^;T1lpH36o|Y`jSjzld>33iddMG4SW*wU_XHB2QBsPXmJV4OIV&#Sbng=(%pJ6d*|@TcE#SvB#-W%kiC&{(<8sH'
        '>Ye$9L!mME<L2uq$9uMo){7{+m*tm(Uam)#4<3hr4j{0wG9I#rxypE08IsCASv*Ye)|i2Q?TM=$hqPl?JN^+avQV!>OvtrZL{R_}cl}8`+OLe4LMjTk>q$Wf'
        't_d#)r^yk(Uu?b`PLC;bvj&kL;P<dsI6Z;^JT+MQ0De|B%%3&mc<jM$4uyPtI5VYhF`ucFISl*Z&0zOhp+7&@S$qEe$vJ=372<SL`gvJ+wiCe#teqz?^}OC{'
        '{rh7ZD*krwX(v9ilb5`$W0T$lvPs(*nDn*|zvg=tG)ecQt)2U(dy-F#w_euP<TrDJG<@NeTf3RD5qyo<*GPPg)Yr&-jft-@^)+%|W9DfDpGDxa2z(ZS&m!<y'
        '1U`$vXA$@;(qCceulBx--|H<t%KZO0n}3vn_;L10o$^2&4W}2BfV`mucrO5Ph7dOdAn64F_5$M(nqGhm8nghxNoo$U7hoDgvOlTP3*Z9*gv}9<J%YGTnPtR)'
        'Q7Y;M2)7^rb=@G3`}l^ydm|W06H@?OD>KFtj|O0S0ggEJ3D7+T%y^=STROx!hylgeK{QY+{r^dwE27Ny%6`CfFEAcF>NQ~7=rqPOV?M78Ljc5-5bB8zlxdhG'
        'qtwIA-Y=Qp#va7+ERO+YnW=%=A)3T#Y6)nVY;Q-Jf;oglXB$d6hER|TZ$oOKWP=3Xo53N$K5v8e)o_}t=l5phx8F+$GZM5v<JUi>lNe#nbrW}vWercU{ei4~'
        'lX|KoW^nXRd5P$VGc6^bx@gQ2(7M!95Q{m%BM73JfZ$By{--)|Cflh9dCZ1Jd5oezuOos=DVY7L7l-{4p^r(SQ~fZW<hnk6u<)!~uQs~*B(ON}+8Md;45)s!'
        'u%6c6N3logh3nI#?}z#aIlhp6c4R-B;tSVjvbevT;S1I0m+{Y~_`>yRrtBLqe4+Y1SJ~rIeBt^;L*)%9zHohf9^suRzHt4<3opEP5?`o3I{6-~*Kk~pFJvG8'
        'RrNbD{Bu)%+<D=>DgK$b{@ZMsE>xewUK&oA;tSU=uo=!FiGL=lkFq461I2$kuHmS!P4wA9Mf0o-pDkRR&zo9nFX%l7xj3WU^MNt$akj-7y>vS?#yMZQc-IXG'
        'yo?$5EbQVrBc8x_8Qycdi|2UlRE%*C86P3c;O&@k4n!|r=6-lzX6Q+-Gw`x7dmU!pH_Y6l+sB-m;jJbBV8>cC;nl+RabxHy88hYJi#~wf*-xG5pcsTPY?TXu'
        'TgpMx%v)|kbSVe1&id;`T32ci%)Au|Y{URo$;(hJAm`y;fU*qxCTLxd!Vx3Ex*VE<S^j~zQ+W|5$ObtSJ;+e#hsb~sUyNu^@&pr4dV?;jNioel1tg$7NvK^l'
        'LF_P;AZ-oQPC9{sW!zVHp*;x+C%$LhbgcbJEe)w%xgmz&Y33=UL1?V~$-oy;+LII#=8GupNs=Yh7g5@i31IAtDD6qW9Qz`Qjv(!jOWc@*%pM|jW0DX%CY}8p'
        'i4n7^WONyg_9VvCR|7T1Bu<g9ifW8WkyyTxq_Ns8;S_ukrL!AnDfLB^_9Vv0Tgjt6nQ`W;Y1+qR|C__Uh)T2uu*=Q38<Wfl805wzMYfr4`IoFm!hz~9F$6|w'
        'p!y5q6afiTe}RmLEL8m!V`RmoTl^(Lj%0z-FC3#ZSo$R}+Maexzs%o-_LhD@%qb33eu=yy6bH*2v&5bqm`fGnhy@D2<OD?cSoh`sP2|UZ4cYx2WYsqObnv(k'
        '7VGU@uT}p@^w5U;HlB*!iA=7HN+?&~ul^5%PjP?'
    ),
    'instances/I008/small_01.json': (
        'c-q}rO^@3)5WVlOAau3`k`g7kIi*0+TMkKX&O)FiuFY1K9FgAU1N+}Qq-2?rxpJK?(nT*>b2uEnc{Ah;mG5^51$&`+$u$ptLEm8v5?L$F>q6wR1Yw}|ysC0c'
        'f<-s2<To+M2Vuc0BaP`vAcR>>F->qv(_Xq2wP?9+T4SJSN)e1FWK-vlyppB;IY2TnLAlDyRzAvlo0oDgY6U9F(E+V@FzolT<KJLRGFOoA3`$4x&PpOj@?kQ5'
        'KQU^3&4IU87LLnyu5FIm0DR=F<eN$ud@SzgpH7NFecTIJodeNYDlLnNAD{D<*IO|X8WN=8goJ65lEr9(e=%f-I2xo+3)fs}cBu<(*gaZQu7?G$OT)RyMY$Du'
        '(I`C!APHA7^XyM>$TGI_Lhx;I2`cuks3G=OLB%19vebhr36nUbS3sS&m}g42{1Ng{L;lT&2ovH9Q52GlFfSO_^d*Q<7QY3&^*7Nr0Qp#JV>cO1U#?#}Se7GX'
        '*d37J_q~@VFe*!7E(g2w6%PD4>h<1c#pVeA>inVQg}n-zhg>(BS2i-R81joIEFqL)#?lmyfn&jj@VbRK!Gx~ZDqf`#W0@P=4P1pev09ig!lIFVJ4?G+nh_dB'
        'Znl233)7GhOylh0z$@Jz3w>-2lAS32oSb(Bn1R~rXz#Qf=+2L|{CtF4QK@c)y-vZ3a5mj@xP!h}^>(M6Tk-iNzEB=`tEHY_SHgYuC`wqRMO%o2p3&`spmOmA'
        'Jc6JoQHjD{i>8tc2-M}uX7h*9d^86V7y)>2H^QQ?xyklk|AO41s^na$<Nl!g!f?*{;P;ctve-3B)X3z6TA;s#-0sW|0EM~}h|CF8h_?bMbH(fGD>^hv8d&I|'
        'X;FW9^9q?t0B+gE+$^sZa0#H%gRG?%%fTNow}oZ3euMN*AY0AQL9~0Rm60fcx}zEf?m<S<&Z1JbU`Le5B>9rJ1sbA<x+Jg|1TS_7EP*cI?AI1e+X{7PfOUWh'
        'X{Axq%B`%Ir7*XIEwyOFD^v6PwIdWC!N^8-5I`0DZjB{%JRB+sOl>#>Sk`8zy0-30{q+q}0=R%M1ATpf0RIqt1aW9fg^E^~5kQgK8u1FU%OH9*O!N@$?cb-n'
        'KIG=GoR5z!`Rk#sVjP@{?9j8=0d)tFJBZx@a|cO>p}z}lJ8{~}NiKKSe&4&vCAuC@kF@E$HXUn6^V-o^JD%5$$J%UOn~k-TdF^DZjc?)v-^2;Ii4%GgC(%uu'
        '#5Zwrg>QTl-}EK6qnn}=-=v+45AtxBY~#KDKe+O4<jVBoVdINuN<t3p($Vb)?0PVFKeFMLGq;(W&^0FP1k`cQVwf?8r^X_Wu{);#TOSUU*M;XcA=6Fbz}I+Q'
        'Tb0cF$)+q?$1lP6wN$@O2VQB^KRkDMZ@c5jzf*xmhw8n182iR1AGHQ&A@K>RPZ;@xu}{c+!c!|Tv@xI0J<R%(apqI7Fn`&n;NCu;GSWXzx_L64KYs=26j-m2'
        'bPD~~fNry5vKbv4b6)h_JnrYCZaxiT%2FSixKqeNnh@W759a)7pu@8{<LOQsywY+1#O)K`ebD#mJ3Qq(Bfr{j3C23$TXpYk5Skv@LLymeoeJI#32{n`;RTFu'
        '`Eh<YFMrGc`3Dm0=JNVtzZY)&gTQAj5+7a<Wj_`8oboK*{~Gv`{3zg8g#1RpKLz>n<tg!MIA4;XmRQh%n6D)-b!k*xeZ^>f%lW&KFy3Oeej%xo+N&pgoyr{<'
        'N@o(sK7Z+{_@2M-jtgpEFr$#Lc%%@G3nmTIc=*qfbwA-!8iklf(QJLES(+_8QO5(w70G;F3<_~Zsm}{Cc##q2^MVdU;g!#c=(GdNd@c+m5X$1kTobg4;>6dO'
        'Btw^!MczQL(-u)elbO~AFknn(S{tyi%Gg|Q6Q&tHcO}n!MSkx4@#M>~74;um&q>Ow!>%(rd{ysdv=4L|V-`mlNi&idD0feHe*-&~pLq'
    ),
    'instances/I009/small_02.json': (
        'c-rMzOLN;c5Wf3YV0e}|00@v`b4q7Az2%VPreru22}@`xQXwHXkMV!+0(=OhU^<N5jN4vpVX;_z`|V<}B){Dt<Q;`d^HinYFX$VLK_bgWrDY}(nS;=4j%iUO'
        'n0l*rx{+VSARmNTT4*W9y+8=PnqnH_h;BORUX-FvRaI*PS(OWKJRz$xxl0R~o1X(D4HJ}$B(LS2EcZz+kD_cqrLlBC>kSOMz0CMG4T0E#<e*Vnk~c=eEXljc'
        '`0d1~@ihV7YMEIso4L9=D-G~2t!26^gvPgF-TZy8=#}TAfYk{Qtz@HQHu2+AQm5r!jD(s5sW~A&W!wU!C(_T_Q=e~waFE}xY=gPpr_7Y*_iS+4K4xi|Yt}^~'
        '^1Vp1s!?+gLO-A+azG&1r!i$t46Z${QE}&r62ku|D(c6Sh7MGb&nTsjfVylkPnD|EJ4i(ZDfmc~Fs2SLflneDIl<VbuR)9w`8D7zzlyp7$mddNjC3@8y?$$9'
        'SrZ!>wg+VR{n5!27?ruu^}*~s&jEI(DRz2qvSN3Jzbd({)67(Z>NZi8N(&PiSd4v!3FkP*9EY4mL2OwtA$;5d$D9)qhXId57R6Q`dpoFx2{BrjFb0)tGo7XF'
        'ETv?FV|(_!Ss1|qV4EPmI`fUH&zU;c8p%Oqe@>2k1DJu@;%v%V0(2+mQhqu^VQiXqg{i1uMOd32Qz%29je31(tit&45?3fsX|1H1UzbD4x)V99QliepNzLfC'
        'L1+^389aiZG@=lhsf_wE84xtrE34ffTJugHNMHouL3xBlUlN_|o&FWM!^M)MO>;h;RChOAa^CyBS6OF=su3m9`OvJ;UqbE=`UikQ?FmHs1U4wG1!{DaSH%}}'
        'sv4<bq1&oPUHwiAq%Q+-%Pday^0EOg0W`XmrBq@)_ygwlu&h+CkU9utE;Mu!^--!uOB#XNqw0J1K}OQdqFmNsN90H+`8usLG(-=zNnkLDG&>-$1iFB;TbosN'
        'Et*pWtOHa?D}}0B?q#{og{~6jwne+N(AR#qc7)<R7}?1d0;q!DwYJopPp3ixQ@a!bEK9vpSsHhx`tk}j0=R%M1ASe90RIqt1aYYI24%I-BY-0JB}xm(E{*6;'
        'Gtoi#X#U^dbRpM=<#K$?t-l?vR*b#NJ&TDwp!OiJ2h1LDdl1@#s0Gv&M$=yO8(W!XL+C)<Oe*SjJU!B;^V)Q*9n5P7V{JCC&Boe%UYn1#!+Gs+tR2m3M`LZg'
        'h(WxFL9&QJx`@GG5rb?IgM1N#k3<JAiVl8?m(ikFhKpj!7I6}c>&tMg%_G6~|L6Fdk>jIf(}Ed}3+9x+1RB7z-QgHx_I+%3qZ6veWc45|*9@2$V|Z#T@LWyp'
        'cDm!tDhGsc4g#4P3+Ih-ZLGWIEE-S6A{LjrU|78J=?d4Af_CLo*SDzW%8u2uvhiQbsppH`yN8P6vfFoA*AOf!q3ofXeN>;`+C{GGdXrJ#co7npkh+9{OUPV8'
        '?h=MBVc%~Kjqj&R*Sr0oJ^bLU^nd)p`#5<u)GF{!A?y`m-oLnM6@pG78Z2xWvlUpUKw5?2B~uG1n*hR{cF>t?-v_x6bsNThOaiiU_|!q(_>9D{tw1{k)+*R9'
        'qgsV%3<9=@85<z)E|A-@!+jj}&-q;$uwNy0$CCS$4xY4!Yk05J8vfP1*wS8ae9Xe26Y2-HmI@YxW*hJIkb!+34)0^|5B<2j&sjgw5?L)lWS^_;6@ur2@>HK@'
        'OwYUG;P>C))2u5m#;5PnUX$;0<^@M;y)-Z{#woJ!<o_ToKh>u-`3HRYxlYabNrr~O_~VKBhT++2_Nc*fbspR2V&QtHNei=mT4K8^kFyurE{e>f><x{CdZ4Ky'
        'eUHY1D0H<<wC~Y^(A6*nLlYR0*u@|lHh`wg<v8y*pg1Bk(GGkZj=Q>W93-$1^`FPaO&jhN2&Td6;nbx*-f-e_bD$}X$20|Fn%XaME;k3FF5mFRZeEBYVd!#`'
        'UqVG(UWUCBVa!*KP!H`mAM-rvuYn~R&ve(Yf5hgxYe*FyM>E|u>_B2V(_O;@LBQfmckTXy_RzPp$yYNY>OM4G4nbO+4z1DQi()6Et&E41#sS-~m>VQF_cwn7'
        'wIXDX'
    ),
    'instances/I010/small_03.json': (
        'c-rk+O>f&c5WVMD2tL~aKSWaAp1QzdZ#}fVxrHE0jICWoawR$2c9H+SLrSJenNgx73#3Iai8Xp0zIj6qKkR?6f?#nYyEIR`bn#p8FFb>#sM;>AGMN-P7#HnL'
        'T9yf-i)H`1Ext=*H^wY2m6gROgOsW@L4+eg)`N8?E7_!7-6#iHoy&#$qNuCnHZ6->e>9X7O#qik-W0b*wM+8iMpi9AS_=cHcknp$rJw&$6e8P@?7_q>%R6mh'
        'mgU3f`TfYLjx_<@nj*78*6*77*eQayX;Y-zQYwC!paF1qLN2P~jfCb2DBTrpS7f6=z9dar?WAK=Dilf-98w{yUe$~As|qzF>xdfr-O_fLtA47iQvx3~F+0dC'
        't#T#1Ok}>3NmjSr6on{cf=3<-7=?%<KL=kQm#nzAMFshPkQE6Trao3I<Pnb_Aa(9yTB@!|Z(%HUFb1cygkmH-WN3)lJqp>bFG)Bf`7Q9RzRRWt%EzixIf<Ru'
        'm+dzemld{|A^QQF&!4?Ifzu+FszB(TAJD)%Op!NwJu0?G_}eAdO`7R)P+uoq-KC|@3^Ya|W0X*VX-qH{h}o&pDSX%i$1LV?3@&0y1+{hCLOD#ZMj?VCCdl|D'
        '8D6gGTG$EssGG4+Q1HtyW_;T<$E-UxipO4Ne~%`73yeY7@~Ep?0%9k}s`zq*y4bdT3tdpbi?lkuNudgT)$nHDT6OXMCcZ=-(xxlA>2^63tXr8wt4=nVJaiM-'
        'J_T(ezd}Til2(>7(}hv3C5AzJ*|OgLrI5F3I)WlV4~io+`j)7%KHx9JHS0=}w(are&<#t&dBiXNJV933zHVg|sL{|agMVbP+p7;iD(L55pypp2q>T((Rph(!'
        'TX3k`LeUDY>n0egcUlH&Er76e<5V@TTF??m2iHYabaG|l0e3rSR&{TJZZ8A9o&^Wl+!S4_EUgUsi5f2KX&e;#ZIBlY_>p;_hWILNvcP07=m&x3Ak%CgfG5BL'
        '&!KHrH;rr$HK-0$VOVuR-4wf`TIEvJ2))<_+q6`x{?OK8@e!PCi=F~NA?`+bYLACQS%6a86cSuis;8>b;TGMuH$f{w3rI7_HzWx7o8$+OhbC`>tdZ&os1&;@'
        'NJ|)9iqWl7VxaI@|G&E$Qm!V;dHU!@e`6L_gcj#j7Ge8=*bmfxi0lVuKXCg&*bi~fZm5xZt8rps4Lh69!02jJTsQ7(2Ti8Y#6{C-G<DI@G&*w8Y#Pm6G@nLu'
        '7cHjI!bQi^=-5T0S$d;cdgEDolUaJxS$apa^k%d4=CkyEAeU%XE~8lrvRMk^Sy77TjH-B+Ce$r^roiZf%I23$(=xqtWEvOx`xgh{R{gQ`32bPO_MT09ws#oz'
        '?s}xM%h%agk6NLrR%3NEeu9D+J44gX)c$qz+0kTV;8We<ad+I)-IcX*)4Co?udI&_a;{?d$ssHs-721@AYL+QIwhB~4!gtdCmONKUqfJG2)x{^{BYkgGjGp<'
        'W})e<ofVn2pP~0HN=}h~Z!a6eVJLA{jI$B@jKpW8K4auFGM|zAjKXI;9Y@R|>C5?qwE3h&`m|W8|Iw$#XMHszP(0k7^Z+yloNpO>0386h2au3p<N(M3U?%_~'
        'ocTN;<DtK=>=|bx#?gQ#Jvt6Ki^$Rw672!@rDPAl1AzAc7Sc5pHbA(9Sct`%`aHxvfQOW=*FMz-4(I#NKBnzCroQ~zca%dp>~ANH3F|vT9<8}C35{X|V`JhP'
        'g}C6Ruiy2(s_FxTWt0v^bz`8fp+m-r?q>1UjP=uqH`jsac^}UAimR7$iDz|tZf4K!%?0ko*}Yi2k5S-k@kQy8<<*5dv;Ab4KTW(V{J1z@U%>xIHh=VRpBm-s'
        '3wILz>@a_b^uAn_uR6VE6RAU8$mvbw%g<eBOYYm2Zl1R*cvP38jqc_#yNxH;KkwFg^OVZ7!cU44xm`|qc}kRKd)kf05^`1UzZUoHy~*i7!XoU`jGFfpQ(uJU'
        'L_;`s4lI$YI_#&{H1?e^_{jr~Vr~QY01)O>6%*_`VZ??5b{xcR7VKXQxGI=4Q%uC#CxbbbAt8iM2BYH|v$anKBP7Ss^8Q&*LW)`BQ-PTv1zP)5;Kl=-{CqNq'
        '6M#o<ve8&a7E^C7O_VW<Ck~5nyp3Wpaae@o62j|=!y*g@GI>~pC<P)@hs7{L?0i)8{`BCUA03Q-ZlF!WH}vOemX?Qo@6!AbW3Z9l#xMbgRA4NK;&F9%^&f=L'
        'FSh'
    ),
    'solutions/I001/008_large_large_01.json': (
        'c-rlqOOM>f5y$Ta{2c_IrBzq6n@#5CqW~M$!8eUSG|A?Q@(ej9IjfZnACg>RzzG8QY6MAq$R$9Kvk~OWM30Y=;*gvnxqPf5Wml^$K+>+dYig>C^{@U-&+FSy'
        'Ke=<qO46d#X=wZ;vVL{PTI>AO_zbMO`&pbTcSSYv<-@NYeDT@m&3G0(HDQ^Y8UIYLcLoi(IuXEK&*str<|tJgp6NW%!P-<lzO6=Z?ELsU{_oMsN|{($cdMV?'
        '%6g2m_t*)$+p_>xTX4I!fC~n8Z2;3QWMjc6E!^f#CM`HLflh|uGzQL;3)b8ThzS==H3n+ZMY9qHlW{ibVr<d}Z|()A!Wb-d#D&+Si%q$(7gr*dG7h4jP?*f;'
        'F^YQryT;CX(W|#6uA!^uF2;u4{V*F2d;8&g!|^JP5%X#tV_sm~OO=qZaW?LTv(eD2#Mjn?lsvy6LEc^~w@%|>woNnZ*IYM(Va4!i6W%YXF_R_`CZ<i=nvl~b'
        'vR^i1CaqM}v`HgH=1!Zq{nj;R;`J+Z#H4L+Fr8h1e)}3TX*E5a-9ww4&TgwXn9lB@l}=~3ZG<qLT~Pg!8#8hHU46`C(1k`!+HT0Fv)eXyKAm08`&-bMiQR9z'
        'b0T5OB7tR*@MV$M%OVlWB9Y4?ah64*7DX~6wN@lEQagx*EsF$}MZ%XwVlRtCEQ>@gi^N$LiCPp%D>axFNh>v&5eb_%;eDyWv`AX1jhHaDD77In&eRLPL_74B'
        'FC$;P0CUX)7S%XJ#~B^Xl+=(O=VT9y9rF@h3N8Tz_M+@(y7!PGXNrL@3-&VEJ;u^nd^i3upj|t`62TI|(oKOSAXp+;dJ9-$%do_jVTmon5?h8Pb{k;{J~~)}'
        'TLeo77?PKRC0K?fScWB7h9y{rB_LQLSfZ09f+d0_f+adxqLZcnH!K}Q>Cwp&!P2$B5-h_K5G)Za5iAib5iAibT_Y^<{{0aw5iHTk62a2Vh9y{rB_LS3URb)a'
        '*DL|S62a1Yg{9UR!P3o#C0K?fAXp+;qLU?pB|2FmSh`KH1n&e(tlz8%mgr=OV2NPqx?l;GVF?J92$l$z2$rt?-Ef><vqZ2&utcy#CrboNSNYKa1WN=<H|=S-'
        '!Cp+T^nt??5G)Za5iAib(a93Q62a2desqA-SO4vUC0K?fppzwnC4wb_r3<hG1WN=<R}M=+uyn1k#0i!NmI#&zmI#*UWa;CAC3-g;!P48n5==i0H|VYOG#tHV'
        'iD2m?f+bjnC0K?fAXp+;qLU?prCa@OxM9=;O9V><OLVeCCrboN1WN=<R|HFNGu{nnzuniJTp29U*PRe75iAib5iH$ASfVe|y)EAjcdOnF$NF-jlO=*Bf+d2b'
        '4;Yr{bC&*RSc3QR(E)U_L?=tP@??p51WN=<1WN=<bh1RSM6g7#M6lF>rTUkanXI!eA@!>IxS4s1xm*hA+BRp5!Qh!Z7^cs2ZRL7OI?{CqY{rI7*mD$j9p<24'
        '7yt74@A<8KJ03{o*aDo3u?)ZJu8Q509+%wqY(D=@FO_d@gK{_n>CAu7`F@QK2LNshb}{bZXMOJN8Q7I;<;;K7720~hJX?aTn3(^hhiZM&#sqT7gggI6$I8}m'
        'h4O^7#r(_sYqy?oTrMP^f0bJmF1NYBi^zqTf0DQIi>8W6sXRV^##xnyBZLF4va1XaFE#TnmZ@}caoq9bzBHOjuYT0!ZsohQOg6?ZOqiunvA>nz3TqoY&vU`4'
        'ZeN>jlC6KLw;g?1MYcXOxxX=`j&!My!m+~4#BmZPCN2G<)MZkXNm%rhm1gM+lV^UIVGKCqaNb$aCP{rA)B!PO0|zA}>lDgHpEm{oCqgJ^AmenmF?kZ|wf{`#'
        'X_B5+rjH)C(^XKr!p}|k#Drh>=b}WPrrADXzxX=YZcXGzJL8v`AMB!2Q}(QL{mieu;V>WgPxZ#&u=VA`uO58y+2___I$IwWF7F<amKJ61pCwu4>4bBJSDOhG'
        'D<;4;_n=+A72r*y#_-tftOT=t80=hSljm8Eqv>wFu1C)FI>AepWNGK3ZFNzY2nWi1XO2N_wrf)wKhAOtIl^3Q@Za^otTgAo`DT}(W0Qu)-{#rb-dC*G#lgy)'
        'Z%tV4$B%_@rt?GxYg1p#ZdI?7)aZOaEIUH_W~ZYZgAc2P9*0j&YI42q4;I<Jh6cs4zv$N=MwD$d*7>0X(ZAO(23=j!^7+=()lytC;@WZF<8UE^SjudTVdJH%'
        'rp-MjJ4IzqQRR~cl@hV))@?b>R&K15HI~qR$p;0n?(8l%eL3#ZVz=F9d0jWhacnzJvTDde6=Rj|%F6K}ZH2E<BXuSUtD}ZaW}D*1xP9z|9VsL!y7P-CnoFm;'
        '2NPk>1&vz;Q#uH^2!ySTSB-{R#(}E>M{-X_Q3w#=9}|O&KxhO6r95SIb<%OmW7l@Wh)E}Q!pPPN_c`tASTNTFu>@?u8b>0>L^cbsB|CuoppKb}<5=--KdCzL'
        '(X$(Qb{I+%;+7F`J5(X|bRIdv<=Qo|62ddKvF#XHz_Eicz%2s%zKOYVHSXgF&$&5E%(ISX^kuv-(g+-Z-~p~*g#stJ*3to+nV8AY7}pUzHZf)h7ox&Abd<ta'
        'm~9;^JTgbW$FhF)&)>ZH+t2^`<>%Lb{`G40=HGvO^Oql9|KT4m|N7h2>gB(FeEI$FUw{9*S3muIwR*?|_g1T|-kN;1V$!eEaI$^=K2z`xA$3aa*m0ZiLJ=D!'
        'V`kit#U{Y*&yKyoM1VNJ9Y-@|M+WOa1zKrlm=?GegCGe?agQr&AYj~rw`H#eLR(1|d7i?n0=SvuJpebh4qX|W2#W|yRsxr?fC!TlD5a!~l`CxK0*k_94K$Qc'
        'x6R&Nyz3$kx~TlGlTA`~Sj0wZIT$?2jgESIY>IW6ZSj`Li+y5!+@W-;*Uzyh`{vw)yQU*`H>w!-K)+I9h#OR{PmNz!c(t1DWxn5Q6Se8d(*pgCbm+RBjqaaj'
        't+zPZBP<1;;|Wx=hrK~Kc58dO%d;S<_t)dD@Te`r?zwHd2V2|3gyvaNRN1S#dsS$=YEigfZ+1;n?mir9$fQzVCz)***{AFRnl#(ZMP_KG##Y`;U5+0b<4aLQ'
        'V>`wYOB>_thCaKk&us2vTm0}Geu_Fi?0{$Z<ZyMDDCLqX94D4(ZW)bt3Q?NrC6ehpvbZeIG&h;0nvTtoZJMbG!fE4qTh6(d8!HQ*qF9o%z2w!20Pf<$f84Jb'
        'Zp*zEkYc-fl9k7H`1+S0U;XK)`w#H(<Nc<BQJ2XEA6enhz9pWVzOV+zDUZ9r)2Wh;-fr>1n2!xLiIYRm*yGu!pWvVW0yrUwrv'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-obic_7u>`o_tSnaV67b&h!|Dvlv4-Kb>m$~?=o4JSp}W>Hrt9g(3>2bs5-2zyH@(=HXV)mCY%h!dHIyWTHny1(<g_uPNp)_1M7`{P;9`n=B~b(w=hqkPD7'
        '-HP974{t|;y_%Z3il@J?4^zfXa)Qfa@BK6Ei~NSAj}BZVON-45bsC7aR0v3WIkvF$M=lTcrxgSQ9&i~X5?!4yxZLl$)Y1|tyW`Cpy`}ldu;q`8u!Tw0m2V$s'
        '!e$5Z^p}R;gw1`<d$Z!RI8lEzY;I0J^!#E|=JNa_{l(djs<NSrQ!R{@`mn{Rp1emZi=Vs0mdCqS7MkM1B*RvQR_r|=nRqWwn`a(Xt@5@1$WUbXmhPM~X3RbN'
        'Hf_FMHGVQ@Dd7G{&gXOa0|WJ}%lYS*p9T|MBlWEq&l+q?TOWm0cAtDXpvb-WG^BBAY)LX^x}`2<(c364!j9;ZJLH=}kXmsbqaA+t;_c?JY1)y@nk9bUl;xpJ'
        '-I|^o@6!pNx1aS>eC2A~dRg*Y@MEb_xvA2nAd{tWsW;1IQuiICRNMIN>F>_%4O@uJ+eH~WM_!(0>-N35FsZ1wQlUS;Y4Y6O;Kj(@C6Ajmiy0?_Uo%TJZoSgP'
        'tWuDmudZho>s+QkK5}K5(tCMHzbSF0i{iW?Y~H&tUL@pwT?>D1pUx0ptQfAtzVb4|sY{T!pek!n_E?bkJu$+GENHFz>Vbb*t01w)BEkvHR`j^N)mJ)US{AC_'
        '^n-|3ZeQqAsm#mjtPNL;**Q33m?}h^yZzN;n23SO($b>q8aqyhhdXeb3ruHT7b!z;zsrF(h0pBiVqzu>IDC5%Hg{LlsCmJ{3wDuCPEyft!)MM@nVB!k&_h@Q'
        '4Vs-e{K9_x{M9B-hQ8FqGjXdp|1O^p_x`i)%*nU4E1A%jvVnX7i?VywZEb4g%M<wZR%U$r&t|dZa26PCJR*X>xGe*BOj26f2ujLrZ3BZ`D9KQ&q4?}S8y+qm'
        '`-zF!HS!Z5r~aVSb?yS4ZHqPpg#wnEk3zAZ3`piCW`i<A3@3To)~%c;<qesY?^=zxO+2Z7rrCV`o0-9S<-3QQIpgtTl-&IX#^o!e-*@tn)9>z?-WZo)WtOK='
        '%cOIbQ<>v%!XV}SrG|d%R1fmYJ|j^Zs^k+b$K3seb++z%Ir55WoU-ex_b~-^tFZQ+l-PS{IzXef&Ba#)7iT&humgs^xuU6~{i3Ft8m}rGQ5~olLX}pbp6cmx'
        '&rSA*r%Qud)KGZm3_(qr#GJ_+!>Tn@LC$JE5UeFC+!xm!=NQ2|*MWvfFpS5B8QAPR41dOEv0)K5yU<a6TOZ$f@vVL(mrpE{<juBvCxc2ZJt3Cc3GcH-1<r1>'
        'k7Yh){1wl0N&8xggMqu7FFBmr)hNWWRrrG$&n1f+xoFeRA7hy}aQiE;?^Ei)CQa0(og8zW3?5LFV0#4{i=j?;v8X_qfDu}eF;$bU^sn{X#W}VaSH@!%&5_+S'
        '<Yj$`KcY98>zkj@A!+VX5AJ%A5UXcS+>)I0XL!kZBx{vTHvBrzPP-QD%_xySvu(F^iNGn7*}0CYq&ktrD)Sqj4mCF0JMN!5Y&~-DYEceN$4J=RiTS>7%BEpe'
        'd3t0WeUh(kv%GzQ*!h_s_uv}w{^hc^eAiW9*zJ!pu4=^-uk&tsaV`Jhsi+kHVG~U)iH6Ne_624A^kJ7d^Y~77Rpa&)PlA>O5BHhBUHbmtf&?l`j%6NFNOCf$'
        '<wDAoP);C;pKSrPUtyY#VM82}YLX8`B+4UsN6|r8^yMHWN!FmTZ)<oso0O3{-SCB}y2EYH5>b*_mAt4xf4?yY`@VqbGC>wTys{9Bc)^KC=ER#Jm43$m936F5'
        'Ox|1QU^L=8@v0+f%evA|p-)d0`UKk|y*y<`Uo*d{*?wl*dt8lRFjsxfb$U==V$t<{_8&cwu<q4oq$q@c27mH-Lc1Jrsb1|xv(HD|4dPH*5Qik^wc#iCces$Z'
        '3)2?@$|qV!t(Q8o?7MENzG&m;ogbzl9T%UkO<ehPg0?n6psF&uQaoL>MpFD4CYl-&Q|)z=IpV2n`#RV|G?YmFSw~~ov?Qh;lbTOOZQ<c2XpNBn?@+aZ%&_<2'
        'h>1?=ryq-VjOb+7MTRF(qkbQXw5&_#o!4j$C#5N}?<*wbg6kCpSt!RXKz6HqIDzBXuo#9_;9!OT564&rI-IhrB~WnSWz5hi$m)jRcf({T)lhuM;c5~^GNJ<C'
        '>AS-97>1$=|IbN|z$9u{m0)}G@q^%e#hi=HUS82bwOrQH+$A3Tjx&b6HJr%!m9`V|qsh8#y)6mPvrRQG_1GC2M^?DzsaYFl2FUxX(qxoPHA&Xf!XNBvbBS;O'
        'Ro97bZIomSgYf|*TS(*lqb8Gfc1&4<*10`_jd<q@GA3*~uN~;#N0>PMC3w~LNcQQOb=c-ne)iR6d!B|29dr-$#dd>mete*R2Bsv#!NQ?}yyxGi^VF3{nGzWf'
        'NzI`?e&V3>5og%w0cW&3{?{%2^h$Fcj>0PNKeDnFn-sbZs&i>h2G0{|7=DnvpAKRd;_G%%fmi)-6)KR@6DFQL*6LZ=p4biGYYo2??SX#VZB-Az$pD#m2m+rr'
        'qT~7jyFf~<;ceU%2wJKg%Ax{GCG<EM+A%|&i}L6m2&hc$nxZC&;XcYtyfVz*a`tD7b(Vf_V+8|L&x9mV6SI!qVaufWh*|sTjvn-q!|}d7lS)mb6Y6YkC=U&O'
        'NrQ{f#^qQLF?d?p@k^^$8ag8v<>A+2`f`R&%#FUKma~tpyC2=~n2dLplD+m2@0=-ntqYB}UHd8jq252XMWK3Vn+PsGH2I(gIuNzXa2)-nh(V??Y}yh^s|DOV'
        'iN|5~zJqkV$t(OHi`JjZG#;rP4QeCy*hHhRli5fmoj~M&$^06SecB8Vqy?}U0H2PdTc9_p2wF~?19$R)I~dz*K<d}A%ui*T9-?2}n$tu~4<70DBZp7q+dHF9'
        'aAipx^$)!{A5O%fghYzu_HzF?b0wCO+0n}}rQV9VthVXA(Lu9JhMRypDx-Gq=Shg`?|VoB!CX>T+)Y65<R|#3-Bla4H>N4KSRuW8c6clLs|LRv7RVLvQy#of'
        'CsLAMPfe7zETQS#aXWm`M5%dZj6#|9yp~i>uDz*~iNK=f!{~C;bepl>@!N-nMBG5#q$Q%tyMQmjCuA%By!ZEIXALE4xA-j{?x~iT?_1U_RSqHa==<Doj0k(J'
        'hQ6DJ94xXjcW*`;WG^E7hko!=Q=;-qV)r2qyC59D4=*8>9JfZqu!=@Vc&eaulIPM1$HT4RcV&w)?X8fHWvQ6)3t3tCCKT6~S*g+c?!H3J!J;i2pz~kwgIY9$'
        '04G=nE!tBK^^7D=_6q?jB46aPZ+a;p!<)%W?F#lb0lS-LZz(b4bQ#k02Ilk%Yj2$L;D=^g%~^6$GT%1UQy@<_I)T-#ozJoQg5Fq8$9?yUXSi^@qsg`u+U4F#'
        'wD#B&dA*#pU6{HMKrE>U8z1L=I7aSTzTdP<wB~!Ag_-5o4zw*}qi+_7Q9lx^*ES5TZOHp|!}!{UMr=dLz~s#(VwkTVFQ{jOfu$GIP!r?Lf1G{@eV`qi5Ci_G'
        'VEl0f{?roW*)O~>hZ|rHH$VsxzYjwU7It>QQPjbWc%0{8;KCS|0q}slk$F(C5qLk+7qGJju0}5OWz&-odob4Uki$oM!+ULFnb#Mf7SDTJ5sN_4I)~gDbwce~'
        '34&PTrTo@-A3)<3ml?GinYTdf(2Iw@>zV|8_crRgdlaiN+{6I&Rd65dDvgr4al8#FmRR2{5zyYa%}ai!>uU7&GNv~*Cb{!x?POe|KCc=3tWKa_VPZf1-m1a<'
        '2D@%{qb^&!W^|hxe?|rBvL$PV?;WGf6(Rg!)9Jk50Xn{Gp|lew&WD=(fkyvBAz%fE@KXm}Ru{qj_=p)&-%%dWgSp)n&fpV7Aag8W5;>4(UxU|4w!oXCAh#r-'
        '{jXyXIlQfFPYfK{=3G&~ER=(&t2t<oF>1DGE!jz|mP;OtpED(J&b!!*|D+?g3t6*D2Eem(llI219%<Zq`v*0=xk`*B<&~2l@t8p3F*R|l-g(X&dEf71B?KN1'
        'YY=`Ogl~s_8)>4HH8VCH%vkh{Nh~Kf=)RdNI&doLJh2gzbP}zA#2?mz%p^42>ORTxRL|0Kavoj*>$t5UUh-=R=*C(C>cC>o9x>s*Zr%?r;NcAL@Qt6q_Wlru'
        '9FBnDJFpwT^WTPXf9ki<nu6#YEU>6Kj0GL+AQ0_uCsZPgB=LSY1Se4l9zTJugi;X%_^Svwvzl~M96Er5VEQ&_3Rf{SnLw=11p+C-aS@=<BAF3(u)yOQ>q=Ef'
        ';$GslAHWB3G*p}2y;w+MEuTosB@wef7hXtU4Y5+56<i7kdMS*ezBxZc{c4nhx{}8z1kR9GxK!d(zK<CBiJbnbc0GdV1Pb8<3^DF&a+kP85!Fx&^^?G%$X>Gp'
        'hDURekH0uTl(&PPN_z|$$QB!R!mtxm#`r;E2VA_w)Dj1&Eil4(se#lOTZ+j4wmBK1jDy(k!~VbQv$qpmAV+Q+_ycRm;c^m6f#BR>KsgyuPW~^f0hHfTK~Oq>'
        '1SZ9>cNaD(4}qrp*9LnFXX6ho)|w|esFKSO1)9Sx(SzK!Qn-<W)VvLmM;&Y8w%2Y6`1v4+d;k;qDTpj?4I*0_Vb7`WkmV1ja6_(4f?Rpcf~m>oSk0UM<)B+B'
        '<>Y%yUDIIj&(k4{inNM_V)RJWvZxuyKtu9*gMr6kuyGuLs0nAYx-c%-JGOwKr)XdXLy^T}l7U;)UzOJXrBorVc<O?w-H|y@WFv0e>;9B4s%BPY##3unl><&c'
        '0)RgYf_)K2>5zuegCC^y1}O(1cvd3$T^I;9i8p8d5PN{_J{X%6*;$pQL;>wP;PiBDYVYg|_@XY<PQWW)fN&$P%W7w>@Vw=?T!d0Xt}^zdQif<#Ei)^4wq0wJ'
        '%@u9)bVU>;pXX8&sf2!E3c+LIRkFs+ZAmA2i1b#NzlDJ?NcpLZw*miTn`%VtZVK(rA&`7m;XS$r?S(bgH?A`N?=E9_(G>$Pe-8$p#u#%8jNgYbhKMl+dvdLA'
        'mc-V`e>p@?O^PRys>Ber*g`5iZV6bj0k{9`iXo;1hS(dZ6y8z|@LHlA0{M@F{DqKNUjAj)0kp&bT5MorDiljV%W7Yx0a~65%u6&>Yrtd5A6&1=R!&bl!BH=A'
        'uQ3^7yduPSOU(72;QE(H-V9|TN5%Fjk93g!nTo0A$m7F<SYHi*=hO>$&t{|dEMMIZDQ=;fJG}bo7{xpP^rlLueZOfQC~xJLX*z<UOE;`w`0r%*?MC+i!Dnm^'
        'sjek~bqCa7(;Xwa*mpsD^#Ofp7-?oO^k7d^KmNZt?TzJ{PEa37RUC=pq`Q#PZ%^5B>`yn>A>S8)yIri+q{}C#QLyPhUk|;s7T7)u4Rr$kb~6E8l@6AtV<Uh*'
        '-5Sil8T8IuOFJC5a19JWo{@xtXg_1lu^&?Yy}w@3en!LIQK-RANk&M1cV^p2j~`^qhk`)&3mPw^-C8%o5y(dOZ=BzGD3!Ru@+k$+QtwJ|{1WYTF9veGNnK!!'
        'k`kET7McHNsp3;n3(!ANe_a6VpuYMA<H&mk`wRw_ul}nmubcwgP8Fc!(-^YakN><MMIg-Mf#7la5y&W}e^LHMzA5^1U)=)9z7mTzw$M=_@1W;9INuHw)L~=U'
        '5)j(BeiYa;0%jipjY${bE@;7B7{hW7{55S9PNdI7Ei1zQ;cN6maVJM;3ltyNcApJB-v&gDYIF7lg(mH2-64_epWV9Q<gV*_k)<kvQ@@xiMW{Nt;`$!2GzD%y'
        '^WFOw#&yCEVqbl@LlZ8#67&<V#FKDmQU>QBXJ_h_(<(e^F{M5VI5nD_Fy(5L-ho-UnhSewSo8~u3&wOL)q9vm{{v5t|2kh$7-Z+(vL2Vf!y`2uC(jsdT%dbV'
        'gIs3icBP(nIW;RMVp`Yglf>W1S)3Ph<@DnuS?3nxI;SU^I&8rcuI{?KgOi-^I{aiL@l$qWJfGCCs6yZ9#Ic0zNM3&IV+#9-U;S8IT@k=OSbxD*RzG;29#F%R'
        'WZvG{Y{ZtnRqu&9o}~Wv4h{d{QhW5)0}X;E8)WTb(O1fCL3IkdQ1PV=T6g<mMIEE8j5f#;%-UJioxD{=9$c!rpS$(I!B(#QaaUuj1l0`{PAE8Cz!#Z6;K;W?'
        'KQb??M$7y8V0q`>I62GUB!BdeRd7;ztf-8T7?e8rzudTXWmybZ#s)b=JrSOl{PC>yN4belo^r}eD*IEJ#O(S{J4(Eh&&s7{k=ztnyWdV*n%r3D7gc~iu%(S~'
        'otiZ<WvOhM*;i3@y<gNPX$z$-s;5=UQR|`NfXYre9!tf*fg7>Ocf%!y(|bnko77u|Po3+1H)vTFbVSOz4_EwySAV;5HSxr_Ro%VJPtT7rOd8K8XzH}<NKHOE'
        'H(IE^n14d5s<C6|!s)|x-p9L04T}rYmhJXFQMN>Hd%c<9d%3<{B~8WtmMepL#m_Dl2NyWI-TdXN-q0_hdFiR$qKt*9&eU(EZ+JHM&Uo;pXR7AkD)qS4JEg5P'
        'urR5Z+$sJG{`)T7tE%hAA8DmsIZXfj<L6nt+x?<<HQN2hbY2EGX83yze6D}jol+q?;H=x!nNqx@J=i~x_sH3w_=Ek?rU%n82X&u3f9I1wJ^5`k#d;(r?9@K1'
        '-o=KfTN5O8yXAqBVwZ34;-_h!cRdfCU(jFaSz%^kT3KOX%IabC)SEIh{R^FlR$>'
    ),
    'solutions/I002/009_large_large_02.json': (
        'c-rlqOOM>f5rFRo{2z=tORKJK_A56Z1=z3-zG(!ahitAW&&!;d)x*dk$t4DyAb_t%ki>^v0t7i5LH<ni_!%kAkTWD_np{1z+ATnkR^2tt>guZMkF`DIcb|Up'
        '*=M7CzFNC^;^RCW{pz#P)D`DGW_)yO+lzhc&8qD9>fYCPzx@1*s(mqe<db!N;o}Q8-FOrb(V39S7z>f&+D3LKc;SlNO{Tsa<GZp2+nyYL#{b<PkLHYzN4M}_'
        'fbr-7_TFY^>{d$x>`sD5I|=9tFjEPrkN~T$p+f>tjZi6Ztb?dVP$7YO8YUpXs#!1*(m_``gp`D+5@10~Rr6#rq@}Ee5TPM>H4hfDC9j5HQD~x-nh+8I(^ew5'
        '8Z4}3B~e=av=XxIRma9ul@felo*)93sC8fmx7_vrx{@0`YdL!*+Pzja($O?4J9MvH&Fz$Usp+Y9E>2#xwB5<82E<k1s&HC7I;lGkT$IaNyko<s#|fhjq-y2%'
        'y`5lZCt|tlU_30s+dg<oM1&)u6APyTvg4^tg+(e~WjZWUB@br8B30Ox_6vzrrUe!hsZ$JutqVQD+0B+=>+Umd*t&H>gs^q%ga={k)|mjp)&(6-?wzCtVe9Vq'
        'v9NVH3-3dnw8O*Jt#ddJTbGOWo_b28-fqIyt#c#~TbHZ$u69bK_FXm{uxvPBVK`t<<os^His68bh67d(2do+nSUni9Jz>9R0y`YAY&c+HIAHm3z>493jfMkO'
        '4hO6n4p==Husva42W(H+?*o<%2P_N+EFTV7F&wbbaKOsJfb9wUdK2ymdv*zzvV-b&*}q4Zo|W$7|4ZBfT;d+!5_bWC`+%M};=}ti8{QlH{Dlu@DK0NfL47f8'
        '26gG)74(E!PYUYZ81&?qzEG2ciL85jut(bi+y=slfR=!kfR=#v^?{ZV&=SxR(7rX$0s-xt0xct;z41W1HxK*xfEEa731|su323i0&;kK10WDQ%321Ks(83j{'
        '(DL?z-@FPf5YQ6P63`ORQiYa)mVow}11(%3parVXz6YRXHyvoHLQ6pV;ei&0ffj~=76@nwXs<8O0s-xN1X`d9Emdf*9njWuXLN>^fR=!kDzpT&1hhA<LJL%('
        'C7`{&6<WASXJ}2^vj}JjXbEVq5zqnw?Ma{o0@^nPTA(8b1hk+B^9vn0pbG7W2U^wM+~^D~0WAS70WDQ%325mIEdec^p(UXGxX#c*d#UIt2L!YPv~=WvfR=!k'
        'fR=!kjvNrsUO}LRaD|r9b7%=@31|su31|su31~lx=g<NHEdec6Xio#JxT0SQgLhJ)1p-<ES^`=ES^`=ETB^_z&=SyI_op1NcEnMImVlOkmVlOk_VjtX4$uMt'
        'EdlLo04;o6Knn!41hgO78QL5Fr7!|o0@{xiXo0>IMip8DTB^`eg_eMpfVSy2_0B~=OF&CNOBLEqT7Y4og_{Vp@J?QR3k0+Tv;?$o4YWW&OJ`_BJI~*|Gqm*B'
        'E&^HtTB^`eg_eMpfR-w>1hm)V$bqKk&=SxR&=SxR&=Szno5GHO7KVWquH6}00@`cwrm!1z<UqaNkpm#0C7>msr57s@&=Sy6g_bI`^kM}9+SdVE_)ryELlxQ}'
        '&;kK10WDQ%31|susX|K?TB^_z&|dutEvGMqQH7R(mVow6f%Xz#3IhUK0@@D_v_KVF0$Msld#x(8J#PwoO`yHRkprM32L!YPv~=WvDzpT&bmV}5mW~_{(7wkC'
        '?e2$~YeyGNify~eUInYI(jXxM5p_;197UrwDgth;P}X+XIqGJ5s|9Eakq}Zb#-KAc?}o9}S}UeB*W7euk3!xmCXECzLP{K)cM8*{>s!_^CasE?V4|b9=?0%w'
        '+;A<q1!V*G2aP!zWfTr-ZAXXwBFToVw3b;kNdF6pOHn16vRqmg^}qYARM!|5;o?De-0o{Nwz3MX78#u4i6uFno+;Olqp>5=|3EmD6=+|ng#aG)KWhVJrACdp'
        '6dXkV*BDD#UQW*lYk2<&@lsYqQN)c_Ao~yBpll>94yvUUvj6uQrK}O?J4)!IwL6xT7P!#NSY8EV`OhvQN5y8o&SySe`D8IqSKALrFd7HO^<V}UUGF4k`7%Ct'
        '%SHwmtrpV@U&J%NcBxytLuikZh0n4)$^CpCuhwpzuhx08YQ_G1F@NTZMVu^91?;h48`GZU^Vm&x`Y<%NRDx?^c&Sv=O=j*%B?oYZekVHlX1<yEB2U~je(Z{Q'
        'K0hx-??0%!OWiiBxbVqCpM2BqOLKQVUu+eRSKs8zrBCB@<Ky)ro@~-{zivqv?s2>u4V!sq{JEQXY#x1e@9Vo?e*VR1-@Tab=fD39F2rhG#25LZY(3+pw<#83'
        '@G%T2e;ZUSIl+&nmEa*Qk8(8nzOk{^z9<$2w$3-x>8|C%O><nid@*mV-O{aAKE;N0vGE6`X3MEx`#4(^sB((7nBm{kj@a5iiT$^m90&IE#K+5Gaj_jMbJNvc'
        '%0F59WW8-a_``)OayOa!?OL|NWtz{uD-{RbOswB-Tw0*=NjcF&^SPh<!cE(atHsupI?l0O^#8va>0;*4-S;jC%E-1exN=F?PnUk@Evrjvyc@VZVs|1PUDk^!'
        's*OumcKh2*Hk`_zW3UGW%1A`7o7V2s>$#cBr|3f4DeohIHG4OOZ-?V%zS=C8i(=<Dhjz?94;N+A2%{Libh9o8-kWU|JB*Q?C03(GG&C$*IXCJZV?JzzLO#dg'
        ';?+aPr7Eu=vPmW;QIx7wNS|nkBArcyP{yU6Cz*)2PPkQB1}aHdl4O7ztQX#ccHY@hGfob}dY&0!l9Wl6sU#In1GCP!EMmq_GTb2X0@#u&p9(gy)+)eF!evZn'
        'S*Ce2pOgvtFtSOlND@?4sc6DQg4)T5rz$es8K2>%XHh#LGHJOIlVoD0Lfr8g*TyLh`;iNOk^9F@QzY8kBy~zelZa1P;&c*WCwERN5X@&xCf*~S@yutb7B~@|'
        'WQjtiDzRsD@bJ_h#yz<8i+}z0)!%>q?=L^U{L62~<5&Or)2qM!@bZuUeEzrJjmOXb{p0iR|M2qr-@o|jALH>o7I8ZsFWu4?<1v%*&J1VEr|;4PZ=q7d)eafA'
        'QZI=zuVu!(Nm%A5igS_KiBAz)G*`+oEmDtupeIf{=9!CdF5U<YT64?ws1v}r6ED{-A4r6jEVWkSs(>|sR{-vXON`8XicX{?m&iU@1SuM4g48QzrcET60hT5Q'
        'AE;Pimo{6Mc-u+r<DwjYn$PlegGdC@`d;8+;a%F=W9R6XizR+Cf3`Jjj60N@yXjNR$+3UplTDS8nj2Mydth8fVS*b};m&=$^YC&u&1JsRN)tQLvqvi&??i^)'
        'rL&X!r=PkdwzfFSU>I;7VK{5NZBRAUjLtX3Vv_In*Tb%GzjnjsF9GU3c(lxY;veU$(t2ffFCA@DP73$y*``X$&HJ{BOv>nM7_-hITaz83NwwV^GegyNYUWkf'
        '<@lizz7$1NvZq*LXk+Z%(0jM_p3VK#7T^7)PKY|Lw!%GpvR~aHO1b0=PZLX+TTbd5LX@g|h-4af7MJCj>La~W(~#-1P1O}3oLZmP<(y;Nj24qe7%cfkIb{)@'
        'VbU?>4K?m}HnOc0FvoQDaIrq5!<WDO_~Oq$-MPyczf*ZI#$`UkJ1e{)+or^`^Jk+@-RD6Qcp6?ZbIT>(jK!Ex^DN)zj4hsh`U(E|9~#G<AO'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-oDac|4VA|HqM?NE}Ipcr4knR7jS{GEs!53}s0<EsnJ)J6WQn)sih+n25qbia05gEt!N9Iti6M;o#tReXp5$o|%3#uX+AC=f1D&bKShI_x<^PKi3hz#K}o}'
        'NIS){;^}>o<m~3CqN1vN%E!Z<DK)L-{;?LXBg5<rK7;s^QUe-NGxAvyuT(f#j`1lbT~+$jdt|j=NAKLnq9=2kuF*va74ixPKfb)UbC|JMQM>#(WO+JcnOe)3'
        'cdT7n(nDh*%S|CG)3rg1i?#M4^lFcg`HmI(^vFsunp%j~3tnvciasbKAuY@FG4a|b%k#w{3yCW;OZ_WN3&kUP%abdPr{WWP=0mp5Fea@Qmu@XHvZn`bEiK=g'
        '3LIRR@|{~eG&Fr{cEBT;aYtO2sG~<@&{NRtQs7`)L)u*NyEeZ?7t*1}E2-0ggUeG|b=+yg)h*)1hvf+ACy(jXB>sCsui(h*{9s16e#mUH>9R}MI@5mzxL#kO'
        'mnzh0*W|p8k5v2i+Dy4cR(y6~!?=auxw^CdcW<nm8=H#=T)eV%-X=rnV*CXCy5-UUWvASlkq(a+AC@-wE`BRjwn+%ym$x!)q319)&Nem0*1z&gwMYH*l&tRK'
        '4+A`3rovf5vh->`EM9*S)DRqa`P@p?@RaOEM$9x_WMXAc;fst<b0LzWQ``Y7vSN-EgVYJhbVm((*A)HHlfIQ0$J+6gr2yJWYqN)aAIpYA+XS0~=eJITlVp-Y'
        'tgh*@Z;-L|oYCYHRID14TPIkk+kH%zU0tRt{&wXK&LQ&>@qi_k;A?fPix0L3tt3{|UFVt|sO@5@6JZH{8Oh9Yee=`CB9-+l%QELeLyvLNQ-~~R?0sJIdWkzo'
        'A}^};{wOE?BpW-YToe;E)p?!aQwuG1eSK9{#@HEF7<Bwdi$n_~wD1Da%2h0}o1YHc5FC8r#LK)qt+|TxL{w;o?w3!zjceX7{VXu%q7uclQpFLvYsB&!6PuY4'
        'zy53AE&fccYkOnGLUYE7J~5m2h#B!)z7~V2@m#nkg^Njebt`{jUYocnR*Z?oSKgnAvkOhhQL70$Osu15m4s7#7Ds4kkPy0Ww))1jMnwknUc33PR+`HpeUc3f'
        '=7Q3$eU<)GHzR%~W_5Vn5T}3Wvq8m7LfEsxq&pn>nqr6CHUu)8XmL@tn>n{wzR{GXudn}H_Av8K{Fbzc-8$OYpO`;g7jFo+eBEPL|2*cWY$fYo*y8pj@GPpx'
        'pClW|^)`x;axFL0Dv#finDk^Rwd?AddPExJWy_8$*+BWZWoP}5Y;O*iO6QCA#J89?uF1)9RW97ntP${VlA69{=6%cc7~>tZme?3$Us}uU7~#=JBpJJhE;Q$?'
        'YjNjFDSM=}r-m-Y7?VG=#KjoTerQQU@`0B1!d>o<wJ0pqD;h*wr^TruULH5YzEtP1vBng2#S*3SK2dCBS&zDsr#l9fM1;HUKW0PXgbF7l{wj>bE`8xh+-$F+'
        'SW<MJ2Z=SXco@XvkEM|~y<%I#MyG9unwgJ#L>=Xm3s5Kc=y#{&Caq#TIHWKX`cR_+Mty{QLc0T4eL@dfo2hV|*nT`#OG5Z1k}BHB4Taj~+cYyju!Kc3M-||{'
        'C~4KvOk-7!X9k<<Hr{#jZEZ8N-M*Bgd>12q8#b=t*#ygX!tyg)ko?m@wEUI53dc98^CJQ~MP8j+;2dJQH|P+1BiqASfk-@Yff{-C!uDg)?>(*-roB{NrB`sq'
        '*La46{<n)AMVf1y`*iAqx$h0?#=epGLgcDeFZ6IRkdAiOQnoQW(JmNHGvrSen)QF|o|{_gR3_|844i2YZdEIpZRK2M_Z!wSh|;&#F|*Z3@~AlPv+TX|l|Q{A'
        'Y+7BEN~ztKn$g}RwoLlSxcq!}(nEciSk~rGkLL-!9Rv5)!^Cam=#UNCdf5+j7}R(3>*Gdgi==VJW#ie&AXUW@oj^wfg1>(q+HA^PL&?*B7}h|Pq9>liKrf;s'
        'R<i*VelE670d#k~Bn}~^RsTWkE99f!9*8#b;oE(x95<hg$7<afov}nni}L{96ExpFf{?s)=nvPDxaTDfOy~!iox@I-y8r-AYXo4;eFSZ@0YJ+EQgT459Y`JJ'
        '8Dc7uF$VBn=vj*f$}n{jrd|WYWAF|%!aHzPI%!qeZMVz|%tbO4PJAVHLvs81YS{)ydEXW#l(?5f-Q-$k|5^T!?|S+VxuxnqdE7z|*>C3cucRk$fZ%ab!>Khh'
        '+v~@9N9;FcUN@{5l?H+&Ab4`!tbe8Zrk7eg#%9ibQ9HV%Q;)yeck8kJq(-IooUj_}?Njk3?wb9|(`+lbM@@ACYg^JX+8f1c`iENEP8{R!_wYfm9!5`8R3WtU'
        '+JBzUn3>dj=$V2zUi)n&P#?$CH7G2-6!9pwN6~t`JZJbrM1((yEvqQL(qTB;-U*;nO7!O@qn*RXY5ac{u3!zG#xs9CXs^m4Lc;z+ds{)bH&f*}6JLuQb|;0Q'
        'bf`JgvdpqM^FWzRvvc+dw7m~++bZEtd)4U3thl3mpWG8i06+=y-_bgA#4o%G@nhowNC^O`kkv>3pkODk=c2-Z8~RI%T?Y`b_hz66XR`T$UJQ#YGB1P`$~;DX'
        'fAiYj%bTtwM<hOWmnz&)xH*_L<ifEAE8q3selXmroxLE8-kJ~FgiH+h*IhJq){A_jw)cVPo}jW4ZOVeMeg4N!T5JMRz|f185-oP!tZRh!D0j=SqDV_*@A@96'
        'D9?njat&)hNaR}2vTwURcHv0c+d~0#uj;<@LFLin|9HEumlCqaOh&Yu5>K6J9l58&s5~<9xTc2^e-wOk0DPkt3%)TybyJ6N0(>Lh0w&8wMOG|$8<;HK6~ygW'
        'eEWNG3Jkn(wWXIuue2*^Q0nt^7$)1IA}s>w@h9*S-z`H-+2vrkIaJSd?-GA!+O3T?+2-dL=<-(JVYrlqN~*pEys`y$y#t`QLgh?CP;^Vb$PF=x+m!>QjbKer'
        'wCY(s7uYscsF~)xUED9(8rJNGHJbJ?yB;1ij9vsW$MS@ue3M-6GD)kx7!7+Pmj3iA0~HSXnbKRaH!kEk4q3Ifp6j)<)wnQ1W()DDbk81Do4m1?Nc`rcYmeT$'
        'yyoN&rYZp~kxN4VZYr}ZWIy1sWwe#=ZBfMDE8?rV4a)Zjr;*tx(eZp`0#H>=w1}A}Y9e~q>(;dI(`<U$GonmSq09*zL_H;%`E!r3PmihjEhqDv)rbc>47DaA'
        'GwN;i88+KSoF*lmsJl;f&U(<6`=mK-YkL<*2Ud*UIEfVt?PYa)Tr&0rBx^fnJ>bt<9mTfrxvZ{4UoU+Jvf*$CJB4K_w8sg^C1VUX02EOT$e9DVjGqCsI>sym'
        'nA?v1NxZZvSeU}HsLfD}Vw?4&|A@yG5W99OD5n30Vp?<%`Xi}fqvdQTLQ^`2w)tU2BCw_c$_`~f$p-||0LvpFcLvye!ky3rimEtF2SB;)k^%WxxR(CC?o2fA'
        'oCo#xNUT<<Z1S)>mciPtY?#Bvx_K>h#phs1@55f+-;^$U`#v8@sDD%^swPd}@UPQ$-N)a{-fC^luW3R5o93p5YfiK2(xZ7Lc4F3uU&!IEH0L1g%{JcOv>Cg$'
        'fFJX~kKT4&BRa2Sdr?sh=8+n0eZ}4;(5jX{+i4eGo0)E?B&f!kd`f9u=juWG-tkhM+Fy(dq8%$1-JnV`9`zCzq20Y5)1|fnM%S$WH+qb})_tx!*jOrnezv-8'
        'RvlTim>NWex*NP6Xl%uu?Ktdu?PWlh2%U|g2Iw4d8*IYpw6K^6;z2A<#bWGGZ!B*8PF(B+X7v!yP6kdC$Tb_#Zolj^1&+qhFE#7{@dG@SokTI7_XV0aaK!n`'
        '_68+(GuX`lVbX8Q^afAwig)6Bb?OusYLa)M{2D;{jpPQ7(B6c9g15m2=OQHlFADAP?iFZ{vsS4agLsNk(`b*%c}84M=#8ymtiJxH;5R?o^glxXKq~ozDPL`*'
        'z^t{c(xTkK3;F$KK$9wC<NYat8hMIK$v@hO{>spoJ3z;w!m9O06+514^|HDrk)^zaPXbWEuAbI~h?6FbGHFHAyLk`dw)tf8S?nnt1{zo!H%4;=-?{OxsQK0G'
        'aS5O&R!vJo00LJwF4Eo}9}k4YgI$Rd&u?r0sk!}e5a9{Ha2+r}9DODl{(0C0Ad#Vvp1unq#s~P>fd$`Uiyj1vmV-r$Np%~qzA1}y;%hwBa|N23BLH{@04f2%'
        'q$Tvc0%(-D@j-xO!=dQp@1Y0<A(%2q0*IafQ2?GH32(w4U@T+z$w~iS3_@9$pc;FF;;~yxn{u{E8oJ}j@Y>xEU*9^y9&Gh_^zs+`yAV)qHge5OYTI{NIF~mU'
        '*{;sgH3580Qh={K0^xgPt`hiZ^I*LL|Jx!1En?k?E#Sm^5rFSacx_#875VDsS2m|3&Qj)mtMslf8RY&#nfTpC{o|!ekTw^6GsYm_^kaVpby8Mr13Z57UJ&-)'
        'yf&leH+Rnc?#|y8y?FCA@aE&j7=W$S_qW3+2dM+smcL6se~L*?6S*Cw1XNVfp&;oACQ1Yc&Lx34<Kd(+7Xg<R@^E<*9JL=}=a3s9AOgWuR1ck;i*u6<@0_@s'
        'WSDj0ev)D4iOeL!>=OmZyzP5cIF4-(C<pknJ+WGfLMT<K2#x(^HiGxW%?x6Wt3B6H=ud;>gQ**Xd0uv}FQ#&iu%EuTsjgq*$C{f**n_MRp{!P+e^K)+lvRK3'
        '#Vv&i4sg_Xf-+2}M!$iyql%$%enMkbg?Qa$X7sbQkW`%^sro=t71^A6+-WRMh_QOS^#B+#PPmg4Hk>m`eRqE8A&;pJBk0%Q`8VISlzyC9yZ`wcH#<Mv{n7wk'
        '2)0u{wv!*W(~<vm7=y;IMF{5K-|~lHw4awd!FOYDuILj(hsaqm@a1?e+>>Cc_dZ;1!fg&`og-i*U)<VoWDx_ji@+xd_&5Wf`bzK}jymSth`;Mz7%YRqZk&?f'
        'O=t$2dM3c2OSqP1W$`b%%4bwwZB3p-3!Tb$6=-TPgm0Fj8rT6X(whwDM)lv$jqEd|POIk4mfISxUA@uf?W||?#`~b$L2EfX?&?y?S%u8&QWdFhAmr$r=85u9'
        '>EVR3nw?r|xy`<Q{IZ*8Gcx8+Ph5V_I3kBDggRFbQOEp;>0i`I!@f^^0%wxRKGl6%H4Em{sv{E{zp0bPT*}ZfKO|ZY#nlVJcgLh|t0MC*zq{{urC7Ja*Zr;b'
        'i$fVFwbAUry|%JVxX}&Z&Bu){9&fuBG&;RH;2;Z!!(~<glY!HZAQr=UpJt%~Vy^GS|H5LNer{l~+J92ckHD)1ryO^nIP~9?lK`%4!bg9ca{jWf{o%Y1({SQc'
        'EW-`)2=vmwKJSA(9vJH4SHuj;YPSrORVqQ&q`&?kq*N<g4O>HBI5qYZ{iiF=LdNNhm8u&}!x`tw7St8R*ZC4{`(+~b^7VRK<tMz#!U;!BX>{gXFWI{_yxq7f'
        'Epv6N0G#{NQD}OX77r(mnaUD(m45d&KZn}U20Q+h*}z|q^Z_-${s5rUKfhk7>nzoL+gCrj4<1Ezv<ik%9nGLl<3r@~{~N$Tazzm!gb2gV>s<mi8Q5HH_*_E7'
        '&U3*+5iG%hC;opO#)&5$9o|%KLjiqj2q@F>>E8;vA^zzm2v3>dva1pu{U(t9=2?t%5`}U~tR1HnY&cH9b`3CP0lPgw^&(K+jHzw}KYql&;@k%L8IZ3Bxf)JL'
        'K(!H3WgH#*C=9AAuj){cGEw2MRXV+8|CO3ZbmaK75NWLpU6KG@QXX~5<EB3V&YvLUB*2m5bi|U-!KR(DZ|-a=NrWS0Ck{Dd2IUdLy_-dJzg^w$T>N6>Ae7eA'
        '_(uSHIB!s;0Oukn!g+S9bFWhk3ad+l#GZ82BWoGvR3Fs-5;IN)peVZhRh`s^nx7-`U=?bHO>Jd5s9{dGl?CnDAOpbvI~amO67hdM?El*Cum(@#nZFy<9ixTp'
        'S|x@~9LeP2jVMaa_Sl&n;J83D_u`1A9ljPFN;7y69YM2dj}E8por;d4*$G@+O(E4uT<v{aA9rVssfPpY%7-;qx$R^3=*u??T?(~HQV?Y>D6!ndV&z<Lku|4&'
        'uPT>mWO>%wtK8IZGm)Hn<Eva3Y`PA(u~^Z}+R;?X2f?e{enxT<1hLoy`trL7xuG`axc1Yoa(iS}q0jzsoA+NoXLD*V%ip}Q-J#mHzK0gOR))SQO7U>F|77&7'
        '{clV9jO4ADlUFy~@f0=TSyWWcct98ola?^<B6~f#BqikMmQfY)HRj*i`!qS7Onz9W$W(kJ%3Fp)v+5#0P<G|Y6FVGN%2rFE`nqpEP|`fadD`S-?{Ueg5og;k'
        '3)Dw(KV{G^>xlKczG?Gp9qJ|7F7d7#?diRXZh!8qrdBSjzu(1jHsz2WWqZJ`n$?9Fv>oVsANr0$tBgC_Jfn5Q))}%<S1R7{5{%zgyXHH|G8KFB5=J@S6Ru>2'
        'r!haSSG6fI3_YY7#qG;I$^F8z?h3O5O+>y+>#4#<LpE*BbCE7+5i@xQy5Yt*L}vU1m0zF0j-N1qpD?Sjgs0*c9BE`pg62CpE9Z$9gkn#VYuqL@*DY4e9p}ui'
        'aVI?=h_!jTE!{GQ<?d9DBta!EkG0_GOLZkvwuSR63hxf)9If-rHf75>dPR~@Qkjv9E<Yqm60XLgb^7xA<*b+sGz(zxrUb$E{C*y*uv^1!M)L0+yo|4L=kFSp'
        'vkJ>EDHkf>6loPIFcoPf6v&AvvlfKDbWw<W&S4{FFKx=UOSR`z!@H?NnW^NM@(s>oyv4l&3_b%_^35WSVA~t}sjDbek_6`2AJqY_J@=xbVuow39KRxSXFWM?'
        'B#o3=xiwWz>ZV10kE@9$r@o1*V>sLUav$r~W16Wv)E&PVO|RLnQz;t29UNUj+Pe7wZ}AbH)6vu8y+Jh<y97%7G#2{4?s?kR`#GRVkU7Bb-b7K~^%X*ElIKUA'
        'c}H3*mr38v6@qe-XU0C(blP>U7yDU9dzXG&%7CTenc?Z2wkkHS1etlFxcw!aezx3g!K%1k{!>h-v>}_0K*_QEJF+YZyo7Iio?gddH4vM9FD78|Q4k-*;#e$J'
        '1@S$r9G2+QM)FRgZx13|UU3L(Ts$xf0GyTk0OuIs9AA^eqF|8+L>>thgxZ`@K$t!iAxv2azp0V9k-P)}78P{e1-8`ybW^yE(_r@&Q?`TYM}Vy_Eb6jH`UWx3'
        'F9Pc%cma-@U*#^`HDEBXN}(-6f>0T_Uw-IHE%#vAzCzeng_mx16Dr5lUv^&5D?HN^H8ZY=)|Z;7%B4Pk5g8<$*d`eJ_32tqD{!W^G&nOa5;=3xjV2MgY4EZW'
        '^Ru2!gXU57^LF**)o0rikvDDQf~wy8UFko<8FTd9n3b(|lHc<9BT|s$`-%J1PFa@!-t>Ll4tHZpj#7WP{VOH9amRZc2YXzJ_gDjfynhZr-eDlx0K}6BK*q5+'
        '4U5%5?1#mz--#!kKrDvE7eIV20)aY=ic^Q?UO?0ih^`<S<^v)|@}8pNfOOajklqGlui20TZ)Bp4mb3<12|&jU5L6Km%#XmK5j>fNXViAfmwdem#>+DRc`gjf'
        '8_B<#Ip$DgYV_38{#tAV&G=euIPD5N-k&Ruzi<}`Dr)!rByB~@BCwsA^O&d6=d}zz!_Fc%9Xe%i9?5pXAH6)<KPs?CcAVSloY64olajT|)8(DA8<l>s!ccB}'
        'Qns?jS}w!3+>eWcc~q{NjYp!>U4f{!(LI8+VdR5ueF4Xzfgi*BY5N<JuFBcEzKATRocF7Cul`)ku9IJRq@vfc=JeJ6`_%ER{o5No-je1LCqzG1jF1<b{8oRZ'
        'o~14gR<qBKJsP_^A^MH(`ga27{P(gf(V5{HoExLKgC#vh<moX_|1{_?x#kj}c!r(zKm@_kSNtD`olzBaVRfM4YB>b#$WSdG<bv~x&<>q+1C}mSJar(4C2vX~'
        'heh6kz7{?!!DXI@a!{uOqV+&DG7%x-_5h+aK$H$dC#Ar7wqQaoYa|!A4=(^Fngc}TK;90<JPNF3jZXwR4aT5F${AHcKGBXw@_D4kzMr8nUf&Fj(fZfMNG<6*'
        'j+~slui?(C=~@SxaTn2RzBwDJXE~zuwpuN-k`kkTlV?!yo^Pb*nx|K+w%9T~@XbyA*|SoZOe(xo9%;>g|M~Xt{<_`4zX+^lYjWF)UY5QmDWv$oIQ_@yYnQ-9'
        'ztXX5vMf{XWSy^jB>Gy&CTRPryJs5(!_H|?#m-BvnQ*19l4U_{5X$F=UbldcG5T(JuT$_|yJ7@jqwj_h#uUKl25eP$35-2X7_f@Xq+l4POtGx9V2uI|uOXYB'
        'fXHvcZ`)Z^QMnU=^5Y~bZVfHY3obKoxBCHKg6*bG;!D)?(m7KRJB2o_SQ`m>ZzUsn-Y9h=`HfLNM)E9CJVx?sqs)xtxuX<}<VB-UCEmeX!G>DdjnmN3Zj1oN'
        '5-5=M=w126&h-0LyXEhE%_)CHM_MxS_+W>zs-Nv0b1l+9`LuN5ru%a4;r-5y?`{=wgxG#ATRoDNCrR*>^?{}rfD=s(N;Dg?<4Z`|4%H~pXbLpi8q7!hl;&K&'
        'n@M|br4#eHG0B_i>-iE<TRf|}S99k5sf|kXv;n`0$USvx8>9+1UGwu8A}Cw1e(iOm4#w!$q>!q22{ihZk`iTE=H1C-2wr~+`A9nF$Lel!lZ9|AOcj5pxB+C2'
        'LA?yaZn@e3CGa7(k1&+LMr@oPp#(}?`d-|E#TfJsEXL%!u^2Ny2E{dO6q$-oBi82qHeF;a<u(WWxdTXf90F*3a5-TEm&#BAM}>i0A2?(dNOU3gw(p3@f0q_<'
        'V(|h83BtS#xXzpl*@$Qdt*jL8n^9Cz&II)O@~!B#u<|m8-iKGoLMZaF0?TPhgXQuFJ}(?2y?bOj-6P5=gu#t<6Ys0CI<3g*QM8<n*{7cOq4LJ=uG@D1R=qAy'
        '6S2tZW}XxH>BZ@a$PYE1S(hz!Gf%zUiOB8T+r1X0(X?bpqldf5naT-~o?pV=R4TI7Ubw(`xOQ#BWKVgC@8svov&p2b!IG1_8s?f(@h{L_aj^yK7d5JbV+Q9h'
        '$H`A>bOrL8+ya7vBrOxWXFtfY#20_~%URsCUSbGZ03jbYEdoHegTsssgqbjIAZA$yVtI_0?Rzl}Gd2)r!uDb@4m0xT$<^%tPJj{#n|m_V9;&C-?>M*J&xQ7<'
        '1_%=sAiNj=hg(qn3SjRK;IKjlY@z_*EX0^^Fw+i+CF=;(#b{_}JE2>4fa|g#s~F+3ssj)g@LOO85O=@};<ipy-1fXLr&U<f@c#eg&C}5My6q>mdAr4qkJO1D'
        '+)1MNYoJw)qjKzQ6QVW)^}3guh9k0em9Uy~Q+M3=vo`R0F{`C?)1t7aH1YzI@6GjfEEmhQUncWLX`8`eLQD|SruaGrp9fVo0y!@L1(sC5+7|N4LV%Wka9OFv'
        '#Du!wCB~XOaj(A7R^rau{toShRDQ47>7|c(dACa`v-82Lo0?v}eaQb{Xg;0Mp|m{uBw%KCY<hF+`RDV83Hyr=6{)72OUroswg2dh$EwlV<tW;tq7J*_+!lg@'
        '?z0EOJ6rNn-klWhAAGS8cyXXjbLphV;OOViZ&S2}2Zm#ZMZ5EEEfa>ze;RpQQ_1iAb>6pg_+(l2LGcj6O~#tx>zz~cYIDsm8Nn8x;wOfaJM}b5E>UVed>ct='
        'JFhe+wJAWyn%b{86WDe-B<MPWo}PY^lrdMl|MAyh=|bmauejFX(`SAdNz5IZldY%<I;Th0T{&E#xg1m=+Zt%PIpFR$k2%9d5m~hkV#S+i&E@&U^W4;*52al!'
        'bv(P^l1gVR9p3A*|FPy+m$*;kSD$CfUJlgc7Y@^sqv9(AdMkM=JWNb0E323kA5<SG{KCxie@?cX76'
    ),
    'solutions/I003/010_large_large_03.json': (
        'c-rlqOONct7035Td<WEP80yr+<;spF5(pOT7-Uu3<++A_(T}+gltq$Fkdi18TNEW>kxis1YZT?n1TG&V<!-y%_PFdpcjnFv^GAq#DW5J^ojUce^PA)LeD&rV'
        'Z@o1s7MrbIq%JA4$*<m;%<THYB}`1--e2|Cw!2Mv;iHc~dH=)rKB(H4)6ZSHEiPShX=gj<4WvGcIcXM=lu8nl2g6IdF6?yX%09j-TYTHI)8GC7eR@7wFm*n8'
        '+yBY=`Q$TymCo4PZ3B5QAbl`kT?2|L0}(J_ab>^*27*;%hy!EbwLugb104*Q4)j2E4=Qwvx(61x1sByUOvq7H4-~wGu5J<X1FJn5@&hxKfea0@GGHP!hH5nh'
        'jV*V`;OK|YTGTyoJ{AwbTbPj^c-)Rj3VD)IsE2xxV^PgQ`-0aS=M)cz>%Xq-CNEl>t(s4_tEz{d=F*SdkyT#nYmR!GOJDaim(%WRR{fm>#@#<a);~bjKS0v`'
        'eFw%Z>gJBGpI;F+s^XMYd*yhw4iOd(k<O0p+px6>4{x~Iq%)8{lPVgS3g4&-Hx`9WqP7V3nbZ;#hfS)z#Z1_wmLV22sr8n^-mNv8!rmnwK3Y1<OkwYm3=4B@'
        'qS~U?XA*_a!P-Q(^}Ej`Zl5B3Cbjy7y?Z<l!``jWGamLXue{5{-mS%+%dm-TpR9c*Dtvs`CQ(?AJI5yvd$&Fpc-Xu3*&@Q;t<w<^_O2Mn7P{iW#>Hbmg2cE4'
        '$+iRyiH95)4>c|x(YSc%QSlg%pjtczB<Ls}Y+O8OTs#IONRCU83TI_q@lfO95siz79u<!P397|oK!T3q!N$dd#>In=i-#B&4>>L#YFs>`aq-Zj;xQmWN0u?8'
        ';xQmWY+Qo6;5MKPL-7)ghW8M@1psd7$cjey^niGDF>WAs2XwcKas%p3;~_O9&C%#?974JP)D7&Tp?Hy_ayW!`*MPeK-VN;|KDrwRVs{Agu7P>i0KEX}9r5D?'
        'Al;MewL%92blfd;uyN>M<IuqX9e@r%2cQGc0q6j9+*|0N#|Rw+=(t7bVB^q1LFnj)&AovR2Iv5E06G92fDS+hpaakW=(zut4nm~^&@o==V4VX6m5zH39R%nA'
        'bO1U49e@r%2cQGcfyb+E6FLacaSPC)+xJ7IqX#+&l@371YljXRhYkXC06KmKbP%8e&;jVc<5hr;`&Q|o#{?bfo_?nTk5>UYQ0YLW;|`&NQ0V}406G92sB{22'
        'Q0cfi=s2n(zS9Bd0CZdfI%pg^XdF5S(1A(^paakW=m2y8IshGy@$o9c<5hqTKnE%vfQ}o64gz%CEp!l|1JD8JcsS5OfR0}{beOhS0Xl9CItb7K=m2z}(gEl|'
        'rQ^1tg8&_X4t%Er&~Y!JBW|lApaYc-KnI`$&~Yv3pc|=l5TN6cKnJ1HaktPxsB{2203CPyoet4n2S5j)1JLn`&_RF>R60=U0CeE-DpWcE9rqSG2+(n-Z?EDU'
        '&;jTGbfD4!=m2y8IshH0bO1U~=>T-x0(2bZ7hfa?bO1U49e@r%$D{iqIRQFQ=>T*9IshH7<?$-n7EVA1pyNS82LU<&9e@r%$0Mk85TFCl@!Fw-03Cpin|ZuS'
        'v`?;k104kD0Cb?z0q6j9ToXD7zmXh|R{=Tz9jJ8N9CQ$%;}#yTQtiEhN(Z0=&;jTGbfD4^f({yo4jP9J0(1a603Co1R5~7ArK6MfjzI^FLkEpR2cgmd=m2y8'
        'IshGbyb90(=m2y8I#B6&G~ekkcx5i21JD8J7=#WQhYkXC06G92fDS+hpaYc-K*u#I9R|<==(rQ;pmFFRKnE%vfDS+hpySa(2aQ7qJuK)TKnI}XW}$-~)GKrA'
        'Q}p#f$IU!mMSu=eIshGj4nW7Fg$}|ib5ZF)r326b=y<J_4tf>n5QJCe0y=&Hl@7cz7tjIdK&1nfj>lW+V5oEeI#B6&IFDCxe3AS?KnJ1Hfl3FU1JD8J0Cb?z'
        'fl3FU179S6Xs^tb?GQ$#1C<Uy2cQGc@kpVAUe_yg0Udx2K*y^?2LU=z>3CSsQE!BLH31!f4nPN>1JHp=$L&@+uJL<1=tjQN0q6j9;PEOz2Oh7wJLow4rDl)G'
        'Ws@{oXUysBH4#_Dgb-Rsj4|pIOV}0rm`NFH8FM4A+Fy-SV+08$xiK;C|ApzNt!!d#jHW0eAv?CZ>pE{oj7u(*D97FH`$~>s43UybYZj}{n}vCI8~Zsj8EM5;'
        'WctTJjd8?rEJ-nCM90>2&k7S$WTf<yRNe8$-2=?83zs@JaV$DMt~bVMdzn}X@@paeGWPr76x+r~Eo4M~5mo<t2O4vWl`^Cv!G!LNL3Yn%qYYC!G9+Ttzs{!w'
        '%7=ntBI1U{V)*x2?)@u-)J(;C__xrMriwA&H<?&m4bAQgr1#;bq#tf%3?F{)+kQD>t$if>30@7i?kgL-z4HFx%xG!M)v<^xDUDIa2d5uP%*60RlKaqSCSr>7'
        'zIk@*n+JQQNyS&TRrkjddmjqFu?%s+D>W(qI7rH5y<2RHxl1-KT`scC{u42aBjFd`Z*V2)Fqp}_SS1&B)ljg>W;wfb>tyb>HnUrMlBP+zba`H+g<EWs&DL&<'
        '&9+E4E$vz?7cbm;nWRfUf>MBa6g9$kUMvzjJ&cDj!A&gVIPyN-|I?WC+&-%eiJxgEbw@E5ySZBzshuTH?RrrxE=to+KdUd7quXtgwM(D4^o#bjtgsi0<$mbN'
        '=8Iyra#@n?T(Vsz(_MDqwk_+meVQD4^Ub`||H96lZ=QVg@h9(p_}&MT<K^Y-=z-&B{7P)L>*TUnmaS);dwq_WH02f};ohOBww(HpW|iUTV3`!&?Z?K(V!QQv'
        'x%RD#-E4MfxwNywuU)ZRG*)kAHyfAvhV6RiPJ^1SW^U_}e7W{R&b%+?{=c)1+15Qv+?Tt;ckC9aOIGXU<-V`n&NfFY_iW|T?Y{jK5tnvd*y+se{l|GD7-q%7'
        '*>d1qh|}pg`EqBowI6(1PW04#;TCRfXYIz#avw{b;Mgzv-47#M&aIF4V+eA=bUPSqxuo0YD|d*N%{51S=(ycucOsp!Y?m`XY`=8nj&koX)d(tg;kSFxpxlW*'
        '>SlE~4MuKmi<u9h{gjV8fHkk~)~>xBcZ<z#wOXzZadT?-`txL2Hck94_EEaqmK`76wn?ntBL`1xCXL<D@N5;_e%y%{#Ku-A7QVY=^ThhZp}d39B2K3)o2JrA'
        'r)<PiC8u76(>xYano>k5m&R&Ik&7IQ%+zaF&LSn0_2<~6xlc~rI_^Inrx{aG9;KPE<#}LZn@bkEX|9N(*!q?%a+zRLuYeI5-(${np68l3^`w;KQ_pc`M4Bp>'
        'Mv<Iyk?NHD)GdpAwr69PYblKrPKaC?9*Jo>H7eqoyPWIT&+atfwYx0b(?-v}FK5!sMnX;{pR&|y?-Z`MwaTY^%;ij_&c%`Bxyv&x{6ut`r;$%fBgw?%6ycdW'
        '^?M5IAOHQ^pZ@XP|Gxk3<zIhue*V*c|NPV6{_yfo|N7zYzdJww;XmK}@bw>Ge*OC&zy0U=`Nzy>qvz)<yK?LEbEcAm8_rhGZ_)*?Fr-GPofNkkUMh2^RnA<T'
        'vfNF5k|=UBbs70&(VvNyX^}Y}2YPC?WsX_t=i*|aNo#Jno^&>_KZ{q}Rt%)Vr%_p%hYRL2De`w9?u1QamAlNA(dmhSt6Wm%oio*1E0yb53KkQ~(o+mn$-+T4'
        'Teo=CNgVe@+5fDV7u!ZkQu4sj;K|zAtaZjNd|WP9{*%Rvy<-!9LfM6#J@=ZNxMwciRf^O+sB(V>Cgm<n{Q<SM7cMzOcsZNqGQZoBiG%6c=NsQ&k3t{htoQtM'
        'GrRJwjaktd8J|ybu}`!-LDXsA<YKp8PK(3&dO8(8t;4WcYO2rR$*ORvds=Kt@0IFa2HLKils~WMyGoRs<XL4V<?d@ZvsRJ4%dVs*)p2t*XQ(dq&AhsFz5Jmv'
        'zE&1d+4kiUV+Z5lfj)Sw4;=1&M|`(*7|J^C_kaiTljG`+WhvL3VSmOF&RcrN8%j~C%VU{LgDkF_&r}~7%xW4o-Q1?S6v%Mu@%-F8=c;ce%jxHSvlN%*l%+oN'
        '8Hr})PYyiiG1-!Ug_o-*%k4=HUw;41kAM00-S<6>y<0`F-<QSQla(jdy(FGpyqI);a`jm=;b}z4+^$w0#u6{6MP3{=W1pVA`G)`Z|8|m3$p'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-oy=cR&=^*A)e&S}9`3M(>6qh=LIey@{;!BCD`Vm7-Ls$%=?dl_nx6N=Ft}I%W~6HtNz1q5=XUy?t{ZnrME_eE-benRnle$vOAjb052}Ff!Wb_t~yqc62^Z'
        'v>=#?iHVEYx;WUcicfgaxc?XXgi*Gcoq-h7t%?#gdnN@sf^veVmHaYTwx6ltoa!<O7_pyT;661NPr0!txh>Y0s^W7Uzjx@U@9a?0a%=g*Z29t#+0wM=@{HE<'
        'Y+d;RZF#27cj42u<(#Fl4cKkc@}QaN@{s8Ac+>Ldr)EpUf!)5dPlkLSFONqbUHmlXyFA&nJU3dtv^-LtS-#k}?E5k?snd7)Zh~l%arxriqYCFIM{bVK-W*?$'
        'o~Q9HPVi2@xtUwmh4(FM^749F?whBu95-2_H9ybWI=kSIILKSR95*|AbFrjjbouR^SHZ-Bwbwjty&+TdiO(aue{!Tu8K3YeGZCFp9-)M`OrNDM(=E<OnVovU'
        'w$wbR^vPkj3Efh2o$8#j`qr6qr6FwIpG%faE9VM)=CcpaIln!U-s|sOy2z5^+bsGpz321Y?Bx&h&5u|Y9*$3Wy1r(brWq6+o1d(+o$IF1WiL(G&Xq4OjBJ>H'
        'zh-d!^6bLprMb&yT#fgR{_eF{kzM!4tNn)8HoP9((DvrW+{C&Cr&og$>-xtpFDzVMEV|p&bNr7tW-|-;t52m%E0QM1HAKho-d?ZV6ndV#iJNNbdE(>ss(dP2'
        'Yxm4-+|p6skPk*r=Uq9L-j6zpuKzfqF8)TjWqn$V%NuKlw6><@Xf5gu{;AA|ne>G?^<0Mr+sizUHt1z^do;INHn7i&>|rCZ=?&8sa1#_mk+e4VU+4s)S?PMN'
        'zFbB3Y~z>-;d(IdaX;C@?I(l%MwhwP(C<I)N7S^t$y4#^YOuF(^~N!)bqtIrgICEp$j{k{2d^5EF8(#U_(1Tgd3%39KTF1$+-qy-*^gID6FHq<TQZJ0(97(('
        'y>)fjP+35xhB*C#n332T5>IbP&Yi1=j{9*9c2YNvd2jiEwwA4PI#ywU{c<s*-zC=ltLQ>__SCFn<7H1(qLT0Ezmw9_5m+_He<FR=yForxhGR!F`8ZZBhThR%'
        '_1To9OZS{cpQ@DCD#FKcqjWu%L|4j@x|;rifGPvyJKYH8jn7qd1dbgmyrb{uw+oi@*|FtNCe<Ko2V-r4{hnJ$y2-q)Mp#nCT}Xlt(YZj9x*+zB7@Y{_Bd(@u'
        'P7eYe#O^tDa+*LfKUFhL2)cdh<P3q>N8yrCFyi03E_6-Q-s5Y__0Fs8xPOM_rNx-03XbPoX}j)J?yo|Um2%;xvHYrmXMT;9*z`QBLcM)!ipANesxWGALez6%'
        '3ufEe37vqU%*dzVe1Zj=E{S%mjuo|tsakrQc45C^L*!(z%;d%_wkgvdRo?*jTeb2*tp-&YAug4v8LPU_3w~OgO$>|;sxrHhTD0ebgOi2DV)yU$Rk60#);62e'
        'f8zB#Nl4qqeG9i=@2Yx(5Gh@`+J-YEUHPpIXM_H}0Ld#B53WCp9ii&)OOd3pvJl*C;w&z+H4!9*a^A-hgM$jk+f%kZsiG|m>s+<yBl=C<ug<ABc#h1?*~Zu)'
        '^<;HiGEPD$hv(J-EW87uI0{oBR7Bxj2z5}H3ZVrG({SQKIZn4Yu<#y)mv5cot7dpeq!#riq*)sOIwwFa+BoUT{zmEbX~F8C``J37EIPhXuwv!!q_|yPWGmOB'
        '$}J=(9?nLCP?lUrU2&1$tN5`^EQ5U2L54D!Te&RzLM@HQ%5BXctAqZHzf>FAwH~rcIo>D<T@b)h-|1repQ~W|l?t)<2knC8eC*3Yp-j~bL`P#Wk#hlC;G^-v'
        '^5OwfGW;Hl3YSu3HV-@O8%fxNd*vTe!6cKCu`#FHOZaS|(fwOYyZl4zqWe$23%xCRR^;}gzv$V~P@AZ1_9=;)9bS>og<pJp68%ZNx%ZOY0A)bAS@~V*JHl_Y'
        '&2RZXIN1M*dI5&|?qi+bp^h)osO9QSAon|rbtuQ+!Y`ST*zV*<M|aLjcd6HQEZmSYd%*2^uTp<szEt@ijnTH1M@+`mK6<4q+Yo)8C5SfHWHg9UCQ`S>7R(-S'
        'FZ(miy5%kQ4&AHu9r9Z_+cFvgEG{?vXef<gSTJj2Xr3?CgE6S(Z5*t5VGP2>IRrCE*-bR$RM-&9xc`={h1RV93R$T|<^>pTC9m``u#-}^a@|q528a`Y3$hrB'
        'AME%sE{JXkW$7@dm>WM|D+n;X1_EfOV}K{C0*X5Uz-9p57M9~vfeJB@evJhKbSw~1&IkPC^?^FDsR~}tsVNB5Nr5*-Ly}Zw(QP&|Y|1$fEGP})wRyf)j$y-P'
        'p-25EbIJ=Ixhq?{vg}&TYkn<H>G`F&)M2+xI4l2<V{f)mubXe+J}XkOSjFdwm&rdERLXj3@VXXL*XEB3$`{j^@r#c>b#B&(<xZZylc1AvpkD8Fk7ex3>*hb5'
        'ZZS%><uTs=p){BLvInaN39Y_@NU@<8#=jmIU>Vai8khDU?yDF2*}F}b;HX`|!g6$U=5B_t2nOt}T=#A2KS|hKL7*po`L!WBt$>emFz~4>;FF71z~}q|eidLO'
        '9FG-x%am)WEMOG`I2y_P=kSCWg!KP3qyh)XZ9o`KL>S8uOXHjl49f2FSXJKd0r-7(1M<ZfRIf)t0Fu<iMSk|a1yH_X!0I_B8H0)kRjoRJjsp-sLH*YNC&Ceu'
        'AR0jufMgUxQVBRhg!D*Ae}E{Y0~7+yNLB_mpcjQf`HvOB*R&WRB=r5p{iyOL1}|qAz`yhSXlTu0VGqW5KYRp-e~Xdm*}^L|wp--sx1AOYqxU>1=tB3A>rA`c'
        'lh|hd;j_18FCg^K0Q%mA2>o5j(^UyCge(%PmZY%CA1ihj&&rVg{e7S#F=x8bU~c<Daq1WN`;52poB6qSkjg9Vwp-X#?%rplmRqUVEFu)2^igfTxxnb-LPqt{'
        'aEGwFj{%0QcU?kKbBzmeK1%NB!`$)`H@I(0GA$lxY_c78$nJ6;#22{ZXsx?5&?D;>vIAuzA7cm63a}xvvJ6w;N@yWp1%$|$PUC1&P^+|RC}|qhKXE(2NyNjJ'
        '5tN*Ol7S&KH<a9nlDRp%ZHQ)`*^)vf4IR6h(Ox;&J7NxdccQ&WSKI=>p#p<%U?H@Dr$B(+nIH-nM2G06G1=CrAo@F1CiQnAUEfJ^68<dLU<3ea0=~rn?J$tQ'
        '0&(OBpz4fCh~Y^jA&&uCNi50bA9D!Qpa7|XAgDnE&><4k;1p7WtDpvQYV9L?^TL>Rt-d<M7Z%vfL%Alw)$7xT^gxr@ll$EIdx7>$?z>fx9GoAZ9JnQc5A0@f'
        'S1t{_$UJWpx1t8y`yU-Il4|qx6kKGxODfijy*JjO8Z+rA@+d;IV)PM*Z$PV5RlWb~CSAhD$wH%#@#WLg9aF;YjXm?8fd1g<VkxlU=29tHrNH_@E{^uEixbmJ'
        'rnItw##v9_Y+(nA%TjlbT^$vGqX1IET!7SoB_L%CNJU)%q?~~gMk0XnO7eNMR{dW?j8%t%8K#Vlw!u47(JKz4Q1Y+vdo=*Cbw;rsJr))4*#P1cAOi9OVwFYV'
        'Y&NJ&_W|I)18f_i9q^!bu!CCkoIVsiL{tz3lxbiGicA1TIm8mEeT#blvk4Gj3IrhsQ3?403MAbHK@dZmxWNz9BR>#>`2lMl4i*1J;nY&ey@Ez#8)fKRkRAww'
        '9ta>k;0Hb62R%>)JvfE*Kp*LWD$;`jqzBuO9^k6vgBC|(zQX?*sX=1qXK9an>GgUZ!~^x0WVpgG^yP@up5B71V)=U}OWC*oyf|`0ZrRahcDm!!H%@?DvZC@)'
        'UsN8gUB?-jIuEL0t)lKri?|3aqAg<tRxyf*2|fS83x=66FyJ9#KmpJtlN0ld84YCyR)!vN1xFr;|5fwY5{7RxV$vDlg#qHl*>6Hj)icN(Z~WbFLC?=*f5WUl'
        '!dG3OQ(zD(s8awsFba*JG|t?(W^EmYhjqXJbb?B#Vg@b1%M?IdfGQpX<a+^m9#qAME(ZUVE*n{1z;;VS3~&z?agbgJrSBL5;WTGrjN<lAK;8mV`gvN^RO7E1'
        'UEl<Zkoh0bbu0cg<51=C+fJ#NHiX=T%IAqJm5j&5R++B7bsV$)eINHl;vYD+;02q6Uqn2^tbZqWGiCyZ9nPw%_%|El9DaSp+}B|~n)x^6RloCqbNLAQCl~QI'
        'dw6iW8|C5_)<2tb>~8<V{bWnXMB~Bo<9Q14?ozWmZ%p=;<Ubn?&)6`Spy3l@?JYA(P-*D+@cmX>ge7XvKN23c+x{;XthU*ntoF>x47Rv@q}AX_&M`dk+Y1IV'
        '9yJpjpzekkk-$N6s<g!_4*M_N8l7UBy7lyJTNUxFs}Bk+jemP^)zY}PA@?Z;q2HX<!L3|*l~y9?ihw5r@M?gZ0U$RFz~=z4<{0oXeorws*DGB6R0F8;6cOg>'
        'aSUvK2iTGbTS@@z8L0YRkb+7y4+vq>Va$m2iuPV6F6bD60KOHAR{d=@W#(P0ag5aKtUmW%c5`3nKsG?UmRWI#h-^T|K@Y}5S((_Fz+)84;#i)8z?Z{p;Gqx`'
        'rNY4CYnk$TKaHs!#;-VmBTAz|aw*18`NA6SPv+bb9Ab02h1tO2QcC2~+R;Oi7n!p&192M$l~iX}m%K7qU^AsLO0wvhspTrZ?y(<C805Vfkw<os8(qk-8BSQM'
        'hn0HcND1ob3ABrYc&ygt3MWvfcf-;#bC5C8*@&5g>o^)EVZ}6{-BO*R7vd30gHYWxS%lJhgwlU|d=Kp7$RYFq(c=}$xCNa;6ZwJjKpnY;?~)S=*uKALd_M`o'
        'P&erU7C;Lo!6XbL?H+6paMk_^kTDnKf@`*Rs9iG9=Xf(V3aT`#if0{b4zo1ge#(wowE5I_0GbRK$1qg~5po(B-Y7}6aRTxLF#S0&37A8zSB3#s))5g4zzq7M'
        'hGFmT#Iv2?4&p%$0o|b$j{VNsZte**aKy~MuM4=rPn`1fn#XpZ4Z1zaiQ0b^{f5ic9Hf28(y15tT<Au)4o3hFt|JkMfKf2zIMRQZ2Dnd$KKFdlcz+tH04*Yn'
        '{vjo=d*eO1K)ZlacZbySN;!?QiB)!j7A;RGIjLTB-RA|D&;bBLdQ)l}HvboPQhc3l`0a+k41Q(7ToeM?sK*(R0IgwyzhV$GGQYUK$uGXK49wsk6f)}SLrAB8'
        'FhnHqMk2ofNHA#uYYISumJlGp9BLN3|DKHe|6}gILaa6oiGtM(qlduyyTj0j8h#mu?`QeDSZz9HW#Ye5praS5IWM4F4@EBqYHoqXI;7^WNKVO2GDr#XF#%b3'
        'N)ljfbVgTZY7yrHtlQ)@9kDhLs2+IN@!zTASP#^Z;RHVHpjB;=v<|T1_oxX7%C?RL7Z?jJ5XZ91|6p$$pCEmvv{|h^*YyER4K6K7Wq}-I)iXRY+j@Gc(b482'
        '<^luU&nOlCTzt)GAXXrLvb)wr?a*1T!0sz<%3IW8?&XvR@$Y0Za5-Dbqqz^G!LH3l?;XZ8|1yDr-`fCBeyLyQXd_2x<6Bg8Tcir72}d7(^#PPp{5%fh!`rFE'
        '5g<Yw&65laAli?%Bk2EQ!VQ4sARzREVH&dcq<<6k*u^2r@B<6}B}AGcg~;+2iA=n9D2o9NYYlQ5pab_n2a+%-Z~5H=Zh#u-^q{d2^=KN5g>BFil98oHa{zL5'
        'bI=ps0X?208;Hz+I9U2H)YoAwtb&sUmYa~ChS&uCKnz(!ObIIdGYi-U4(G%(H3oT&ooZxwucS01z~%4Cv(GD%R%Io5H!$0ozm0Kk|0zwK15bJ~9)+wo%wpgX'
        '_sUNZVlVng;NNb>7#rKWpT&nGjd6=DU$%2?gkd<d9{J_k*aG$`sbB|k;1s3zvE%^%!#>y6+LU^>x~tExa#^=Ti&?K(cq*0coOXz>O`$8&bzSV_#;o=3Rz0fa'
        'Po(2&<Ef`l`!n?7`gEuK9LOA$C#R*W_CFEc6SenBPEVKf`y_l>1huqQR<H4099vp^{>}kTjiYtfojM;HOAOS=e>{~H<7~ZWTEIQVnR=!|IMF9+-#*G|ibd`9'
        '*!WDNV~av6!Oq#vtQ-V^X@RHOmDMXZBIstV3%Zd&H_9tFQs^dl<>oM6kXxY5<KwBYWdDXi(}Ar5ZGPxR;~lzr<A~CfSN2>$H>xY&S-H`~Kg7~*!=AnGo=Q-)'
        'H+`NeQraY8Y%i!3>>$O#6CiwBb(2Kf>JNNMYmJT-?6uBecnx6%juc+W>8QR@BIC+a2A(I6J+NITsqLh2MFC9#rM2lYsf^rr`*)nE*~4)UdyRg)P9Ur93pFh1'
        'MBE;0LoOO@YD>nF?iB8|4ku|srU`7H!``3%&H&O=uw~0ASQb~T$q@--Q3`f-Qi5;h2d%R=<l<#eQ5<}0I=~)KwP=60ODd3X#*tlqD?TE~za=3vm2izEO0rVt'
        'c6hrkE3+HBQEi6bJhM@){dP?WBmUt_tUUy#kuCOm1b!_Ww(MeqL~naT`#^hEX&oE2nEafc*w~l19c53q?6huCDmwg*&&KGz`;3iVZ2rs#)tpr_g7tSxR`(DD'
        'eL}MB1AhrN@)JG5Wl>&iO*`tgNkwyf_y*CemfJhOGQvtv9(x+?Od#Q-3G=#P8Y^qL{D~%cBWkiz)O<CvH~-T#54UGz(SbJhCXx23)E#mCI5GX_{D}<584`Xp'
        'BnC4drsg+jE8g=Ua|^s<Z<2zwcANXR_2g-+92ZFVxMY9Laf0OElB3Ytv%f-aQh1-U(IyG6{B%Zc0v!T7Tm^`b2b|c0LR)^|L@c0L2WT21G|2#$Dxi4^&;;V7'
        '-v=~x0L^}(6EzhN&CCYWH|B+iDAZA4w-)5c7y*HPL4;uk!l3j=@HR<!(IxC__;0zx!^qu2?XFrQopB|>KgC?&j5uG(5&QFnY&=7pI~X=p?>d`Y;VP}xzUz2R'
        'HN8ruk`zg?FHE8~qhg+<<3{tip}}0dONc{HY5sRwgid08e~9v{+I%gUOE!oCWl>^yi}H!HssU94#yEF|x*$i_obB@+->O0du1~F2aIAsc?>_TEIR>kZBH<HU'
        '>!OO|wY!d9d>qw3JJLCoAOAvnyE=yQ1dTF+|9||t-~m2&K<fv?4Z);B{=_4-;sEnHpuk139||4d9TSKWWr#oSd`iJ}#1l1R4QWvN!@7a2WIt~V9%1uB^gst5'
        '7$bTd1UxQ4o!S7NHJKQGd-b5;Q3cBbh`=8GKM*BAAMPOi81N6bFv-vciU0>rq(ZvDiJH|Er=38DX4q+qIDteZ1~_mHv|v0C!Y0mLMHVLV{4&gG{d{YK=DV)D'
        '(HuX=BN9l~DqSARiq1O{9A3Z_<{y;75m2==H4=Aunj>?Vy!+<xi>q=$CL5wiBFWzUL{&j8n_Pwqf=vp2@7`~EEZ+Td!{)a_AKk6KupqphsqcfMbYkXbIjl13'
        'abB(m3|A#`>>J>iu`wE#^K#v%j@5<bR}x%Jl6rE6#8v1*YjRfZA&6nMEowhVP8#S=^_b#|22x!40`mX*WwFA5EfE8JelT<lW}Xu=l>u;rpx%ElJOM;7rT;7Z'
        '`FjfdjEWx9b#s<q4FLSD5Vom-Ads0rpNsccvm6=tZ6_&Q*br+YYt!4(LB^v2RiKXkFsMPU3P3Fa_?`#+)wu#$hb)8lT00v20qfUc(_Yjsc0m&AEY7g~wJtCP'
        'vCSFSX26JjHJ3bA!8T->+RGP1!o+^M_=X#8W1elL&X{?I4kxp*JD#6r#n>)hsgo1FlX}}xMHUG`$}o9+zZ}*Ja`fXjckp(n?HG6_MD|+|f=0%!tqylCF}ZL~'
        '7fYooCMUIDaXZ_kXd@T+@JUxu;mgsn9+61dE7@7}EEV~8Qom~k6+);PB+wd@s&B{icQq1^*1h2G20hr3uyUJ=AMbawpT~u1jw4dMV;}u@w;JP9XjfeS2o(y`'
        '6RNt~6lA)P3t;-Mk7--6GIrPw4~U2sM3iwA+5j1Ckpjxls{fu0LQ*n<k`qvJ$X@HBP7IkI0@mJ*{Gx#jGf@7k9Do61NC^x<2{vNbyr%9H0fZO<yIiRHp9PeH'
        'eTL4d@GEiVbm{~Wo;V|cPzKdE1#tglk0F;kC`21-2$(PE&1l2wKAvM9dy1#p!y7$;2!8+(u74vtKm_qZM1(XTf<6!-0*FAsh~N^j13JQK)Ddc-BN#wO&_zVh'
        'g^q9vb%ax>Bj_g9Te958JVDh9y?qy~N`5<xd4i&zoqF5YMFwjh2h=BmOMH_b=@a50^(PDZPhMmwYd2U}Z`Q?lleN&#lq6E+<6cMh)#O#U=W*>wyD-fs$}_tE'
        'NF9UTM-$StP+_d|Fs{VA4g<W6-JvHB6+5kvumU_}Tj{MVV|<8OA(5E=*biQ?@)ZGi>kt<x0Iw(_$ABfkYYgy4UjcZX#s8Lk9<5dX6>@%W2@C*fbL0auz!Fp_'
        'L+AzS;D<G7ZLU`)8zt^vc@LhT3LGA@766BkUI2K<pvwE8$?rw|K}@mcwuns;z`qaB{T<dfAr(*s6+l+<1#GuOA_A?z64`-5WD7$eoJOsn6Iy|#Ahd!gK)=gB'
        'rMI$31;^*uHK0p=x-st%$Uv&4c2UY*3Bj?ly^&o~iPo`IS?knJL_Jp+mpTy1n~zzYNPLpx=Rc4N*di5>z*L}QZygK?nFxNc1HQ%jZ-vSpZx&kBM7r^b*(*PD'
        'W@p*sO$WK{>G1rI8Rxr368@OjqT7KhDJi|VfJ1Y_4o^-|htd7MQC3a;1K4^KW)7nZ-EUy3z;D{!{mYUNW(O~N^3Fot|4RaLb!U-g|45kB&-M>53H{BM_dVkJ'
        '+f#NNr_$I*abds_+n^N*s5htR2i99qbOVLVDJhKY!2@SD<pmC41bDr=7Q=E~lq6soMFASr!CVkT1n{B&ybJ)Z4Tb>=sQ)Uc{~%FVw)YQLG!b$~TSI^_J&-RC'
        '+Tp<ugaNKpfhYuB1Hu@>auq#Kz+=Nc=pdmR16k8NIE*}c*CyGXz6%1N4FV7j6gUT+AQW{1Pt*ydfC5D51no!wGNBXDP$w8hoq&KkK^N)-Q-}l3hy#aG75kjC'
        'GURFq!H%v)+XoHic9ymO#ej(K8BoA(61ezLkDR$IV(MK>p6sDM)M_U$6?;tb({{;zbJOC>m921=HaFVee2-wXY*I28K^!W-ayluGxadCq0oC$OD9?vape9|R'
        'mb2F*s4SqC4?~fj4oU7OlBPWZeYXm9r+Hj+MpmvFE&XulMUrOa_>3#rh71IvgvR$CKpm>Q0(pQK<N>%()M&HF*zqg5nageoWc|>O6M+_xue2$T0rs&*shz0V'
        '5haLux+pnPIMFbRgGbHK9#H{A+yWDEFCX`M2A+T>g=;|oJ`K<n0`Lt1{2T=S836w(ESte{CxGwK$pBY*EM9)mIxZ~lh<@33FzEGR`tCFM(tf+rTVWaIU7-rK'
        'N{VsQTTlb2f(F0|4PY~jg`_RmSg4hE(xNpWb+78VB*!>srHc|*g!i1eIK`x*75e;Y-@y;V2kLP}M-*rgYlG@2c^~)WBPZbDklNE1r*XEi|Dj;z>RtK$FBA$R'
        'PWQ$UsiWreotPu+T<!d)4!jDW7pBUgLSC5-d+uMfM?&y5K;3~u50n4KFLm#}lAu@O@<k95XmZb>UyQN?{s~CS^#DV664a?C>g)VK7CEHl_b{^Lf4L3<le%S5'
        'Hlj}g;?oa2zJ=ZmqSAdHy?f{P9l-=T!gJIS9;1T;6xtxJAj^)<31pxlSfU{j&3bwO<XdP6KqX!A6h_?TBe?8T#`eqDj3_a)+k4U(Bw>pAL=C4<AqS77p$G?$'
        'i(wW!4~yYPJ|(gR#UN0~f`TbZ1Bv`~+x;s<#6U8p2_GzJSXWRqA*faAh;gKCjp%bQ=pY`i$zV|VdVb^uk`No$%cot_0RsXx5=S@9F#?p3(6VT?nz2y>O1#XH'
        'kNv6SBcjB$Ye0zyR!9@X{?vp((1fRd(}eJEHDMvWs9WvDiMCOZcDIG$_h(40Uk(N4(4heSKm78Wnynlb41GB)@LoAA$QE5WEO3<oh2RC~{zvG|nSC?aU*SqC'
        'ReM~D>KTP>A?o}?mOm6K03BLGfDUs=my)pAEgCCWtO`IA;OK`yH;9gj&Z7q@@SqgN#@iY&@r{6955vUw0!@7PfDULDKm)=Bm>S+ej}V6efQqqaX0{8n1~cu0'
        'fsl%ZfrB6pAVujh=$r_|ff~Bk`d1Q8ZByQwx>#sGc+`aOL3^yngt{|893IOEGN@eEuh(U*9g`LuA+L$DtJGob8RlbQAa*~Ef=Mx!DQtBRL0z1$O{Y2nm|z8G'
        'MtQmHZb#5TB2yv1RqajOIXbIM`T5SAPOLlF->Hrk!#kC`{OJ!bF`f=7&izgsdVTw(M83?5Z3^BnCmcg_!u$n$ngwZkMnEBf<`#q8Vc3x?(n*cPVlPeycqmJa'
        '(;6h3XpX;qMIlD(mCRy02H3w}vO%>;fZ@N}stX<O#3517hgseMnSus53o2<x0>5(o1!TT^KP+khMSe6yBE$YysQ-PB&_{FPPJsVD>Ji%z6VRL(22Ovx=pP;Z'
        'q@UXY10os^<RIxYIw1sqcn3|1yJ345N{8io=quuAIB<gDKof=oCp0DYBX6Js-rzcTgY)1G;xTVv=w8->`9p@f*j~PqHE^t`v~%E;W-P}!vvGlY!{itHJtNh='
        '%E7s~PXhP8>H)=qvgxsS$Ir8QSc`Z)YC52PUVBfrN2CkPi^72qU5c~`f{W{yM|8iO9tN=0{@c^T1X}k|jkWKEx*x_%4uqDqo7c+HbkICllkbu3{48RhUdd^S'
        'W$ktT?uVTgwH$VI=ybuFG%X;lE-OKuaFr`u6jDj^K*zfzbk>_l^^CN-Z;ox04Q7`5pEvSmamoG~<LCgHeH5K0|FfH>(-QhQ*uQVbafZ15(pqtS`qCqf-%CUd'
        'I!Ka7=SG<z4zdtxBX-o%!&xGl9+?5t0<6xjaSD7Z`hP!B+{5t{HhCC>xbPwhWx~YBi*3#CkAOpk|H&zMK^tZsgI#m=9NE=R!1!RIR!n5X754JY$f{n;)9!s7'
        'mrA(CV{PT1k`Yin#kV#{u9h!<^{Ak7JMqmgQph~2GmUI<&{GEQV2&C^6Y>tVEt}s84ZD*uUKGU(4rQ5Bu=&Bw%II%L%7kCOogc}o@>AdSS2#y+c`(G=Tfp9g'
        'h=5p;%b&P%i15#UWuazc(Gl>Eh5!5<n&ICcJAZ$KP$7a&j*v@m6NCr55H(Qu`2I{NoYV=JNr2*818_AMnjXo|9vTZOMdftzDH+^176uxeg>6D;8@NbP2W%67'
        'ZJ<Z#_fvos%^25kIw-`$QyHWZZ(yrDI#gcy<AN4*n18wqSV(vH)57qhUOo@8L>*4m6x<7BAv?fAwt$6viAD$mI74t{F5b1k`T!FMkGPjulOWKoj1ZRs?L(z?'
        '@&jeB%y-3n{kwvjQqkegt9VQqu>U14oMt9WoPOQ+X9alwY!djuU$B8X8`0pX-gs-z@CMPQ18MTa6TizAwB(5vEa2=)vzzTk6^gy5QVry7z27~Sw75>gca*<w'
        'Z#q0WUH%IHwuH6E(l`BP)8WC9%^uA;1GIf_TFYOx+C9K$PB;16)H@H#KAccXn7BV-r590HKHcH^GXJewf{&+zTXEsX?kGXtve&Wrgp0)vu|7nRDWAp4iMpOa'
        'X~ju1-&YSr;!0a@efGZe_)Xomyups8?r_mJmWQ914mp-bO-CPInwo$7`EjhbWppX$bo6LlqTSrnu*J?S-lut%)LGp@N}BJZ6xZ1@n}PJ)ccMMT14dFJ8>&pt'
        '4Uj(J7AHq1jGK-o_RkO(e;&@yEAMV`k<Fe~d>?N-<f>6##`vyXVVH8)S3bJjdy;p0s7X)KEV{p>JdGkuRTymk&D3|8cdD%0XE7R2zL`Bb(z<MK*CapMl%yut'
        'ebh8I{`8uQU1r&$W(o82^Tpn-<TQiFJxgzWaNYAG2j8@w88VzoX`XYrxNK8(q(!mh)<{gq@`#r2eD?CdGTo|G%gbw4$uxD<pGsT3>i+=Kjs9%'
    ),
    'solutions/I004/004_medium_medium_01.json': (
        'c-rk-OONBm5xyJne^~Imp6wU=kz0-i62ynxRtuupEY8rTNScq?*)@Dfa*2T?2;i#`#P%VV071@1kUx`s{EQSuQX)B&xQ-J)VhV%NO!uc^b=B8j6{XfkZ@=~6'
        'ftO@eZ8HZ!5_vy);O!wwnted1_wX={lXX+IGrxH6m+$`kr$6h*^YDFeb#e>AtxX$10Hs%y8>5sI%%_YP(;;tdnb<Ie*2qWg2#(#I{>J|v@4Sq%o%ax*2|hn*'
        'tzD6a697>ifYJ`|4!MWWy$Nv^!Fz-}cM;PA{Ie!#?*>`%laN&tqm^`kk9(l^d=j7DDvnKT^`;hvX*W#gXufPjFAvMX$jrHC_mfAb$ve&tD<=JXzvA(wW<eQD'
        'EI|f}@beHprN9zIOjEoB@uxIdg2*1C&O-(w=<|?)vF1F)O!>9|p=8RZCCEUzh21sZfMh*KWIac8Jx6RkM|?d;Vm(LxdXD6Jj?`+7E@XPh(S=M?x}Isan(1My'
        'QMPJ@oF~IvY%j${tY=!Tht6MR-G#W!HTRO0(~1Vf$1{1J3B(Uc%;=9%%*ZBYo0wfnz>itX_%u~pXSRvi`BK5x8-xFQF{7K9{ik9^zb!G7o0x54wsmG(XSVvT'
        '-uJgNo2P0MvrWu4G21$`ANG4@TW7Y3+5bSy=+>ESo!Pf8X4|Kko0xrFF{7K9ZJpV7DrU3O8n>&bHOQ4w%=pyTT3-Grv_)zyd_)s1E`QR1SgIw}igC&1<u~#W'
        'tCbScaD0ire4pI<;2U8C^$pXP+t3y(i1L-<TIkCvk64L|Gx(59_d#r*x=4Culhw%{f(l%oMO7DchOQ7v2%*v#=650S_DK<3+hUYDugcR~D1$xJHnO!H9ffi^'
        '#Bt&h$m*ayY?V}X;;Ko~vOIeZWgfU3eP{)Qkx}sXNfy|!cZe7veP2pWsX07GID6OQ%oUYN&UlhFdnglU)8MHsvn0E2k&mAY)7?3+pagdV?t|%El-TPmKlmL~'
        'A0$NqQ4lo{)Oip#(KXZ)bZMUk$5Ul&W<RrgxOdpBi{Eki$JbyYs=5qrlYFvEybyuW{ow>7d>kBQ7RoX&aWrevbU3n>CYYuq&qj$VY*j&fMy@U!IJvMdQm7$_'
        '^Aa75aOHdaoz7r2+y(Gqlb~T}&)OAbetWPL+q62O;I05yAI49~A0MA%{wSYml7Vggre;L#4;vem=(=l{c^bZk3`(0$2dn(Rni&xe3I48~i1NKfULVQEw3=q!'
        'w%M$o70}V5dNX%BvlDx>Ma=xD^Augil(n<)4)I51f@|E-X94YYL$;*@jYdR_ZIU8U4vRaodNSLTFx_HJRy9SDmmND!<0vRM`QhLu?o8xjQ@4hX5vl@<JE2>3'
        '<&8K$3Sv)T^fEw=8xcOq&|Fa6Smw+23LzJfa>9WXgbA<~oB<=ajTtx+2^*V8QV2tVDBl3lHk1%4V?!QkPQ3AMIGF_&Ypz{Hd>Km@ajPgXR@+z*4Poq4Dz(Lt'
        '2yJl^w)#vB_iap69LI`{HKNtnlVu$l?wk)!N)a;dltYPTkrbL)4Y3l!00+)vtR#|$E;PPmib2ejwvy4K<q~cacsjC-w!pZ^N-jddLgFkg87G;wzNDN$One8R'
        'rC>3{k>a=z<zgq5LSG2?PGpYYWcS42mw*5D>%V;Yudlv*_2*yhcCY{W$Jd|#?$sau_Tr1*>~=5y@#%|Ce*fx|-@g3pue;rQL@=}46}EtKw<CVgh2g4r_TLP_'
        'H*jf0wUe&)?l}>I@?!$pkr+bB7>`W|5oJO#DJ@Yv0_1@Tt+E7&6}T4ATv3HB3sc@~yJB%I>InxNS3Zf1QJ59n-W0Du8F1^gA47yBl74$y*^dQ9a<fn=<@>SH'
        'f)h<i<W3yu>whPYlS_QlMI84<Yd=l)Nj>T^IJOr@z)cA@n$*n<d6^gZ%H;VWumRQ~o7waks&4>y;F?~4#^or+N*A=d&|w)W?KK1)!`s!2)BI>66CL#G{R-_Z'
        'h;b)pi&YX*Tj1!VccNTyjxu44z}`&Lp?rAPO__&DS4K|-;PJr2@!j}PYP})>2Tzl#4PUF}-Jx_`6_(|F(`)d!iSFBtcKeN@ImpN%X7~DyzO>wL4f?62rT0^B'
        ')+Y4eH)<Ao>{83HQUotm?u+&NLKR=C<@5Je&NUa`XLrxHA;-k7H6w4fyv4@kY<sfk>$y&(pI&QNMt2FzZA%Zh*u0D|^A@I`I@8DuSO2>0%>785zL|3VJ1Il{'
        'GnA#9ygtd^tFJzN`KQkwy-SFA)Ke9=U$V!$BD}{tNZ-}<b8mL9{bbzOj2N-EMS(X`0SadlCr4>Gv|(?*g+KoW5z1V1'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-l>pYdG6y7{;THC046c)Tvad)S+>{ik2-^h6ti_NVU;m4r!FAQ(HtyM=9+RDnZLiW|cZNLEDAvs)$aV7uradMrGZcqKs@#`~TN{*q8fy-uHPw{O<d`58cwx'
        'sDAV=anJ7M)PzgX#0yBIy<H+XnFOI#|9l(f13SG@v9<4qsp*%Sf`Pd(NL|~|p1mEdu?3}y3~qnP$*8j18ZHl_KZb@~sTDjR-)*TJ*~iPxRLsq8dfK&|&wYMP'
        'u{OVXyfW<go1fv8n0>tGyq%SgbK-f|N{lSo?syB2JHMQKe2TZTC0`lI-F=%w`t|&d=XkogXzSEC(eWcI-F<QcH8tz43oYFq%`|db;=P?IYaX~`e6Dl(=9^hI'
        'XA^GB+SlZKc`Pd@c<tI$M_n%O>a!24O3dXJ@rFpe%;gy4nM$JWi%+dzY+EZxy*-|$>B{`=%C&2!w*I^>6LnPWZWnO}T8Q@*>wnZxUKfSqrtx@8g<2k3P4DRX'
        'rRZCfxuUbUaQoJr!y7Ka2FiwI7pfp}(1pQSRs3*ot+WMVqaR)qGoi=V$1ffsbCCQzR*QakWVOA7cSTby3!ORL+R#;08-XC@Pk!6jwKv2(AVv4#nJ%fNZ>dH<'
        'y4>JSG1Jt!UW-&e`K?)3QHXh?)Dmf0A+hu;wTk}S1@Glz;q0Z-(607C6p)||af`KTQi2LXEp0D5()9{t5ubUdsbGZ=1!+mU>vxY3^3X+m40)lHa_3c>p|UxX'
        'kfD|?G;$@a<H75}UV&`d9lSmSEg{~%?tpARk<N#30Lhz>by2jz`7`XyX=K=p$_TMQYMC9^1TYiQKvIGgDgT#*fPY8Oj=lxJOK|B!(+nnHt`wySRoCFeAsxMF'
        'nt>yI(hC`@oySG6mAqId=#vn&p@x7+i7Yfyhw;rLM7{Yvz)=R-SYKx(fX0~BR6FA`KnIx~IRZ?N`+5Z<MpH2W^SN7qm6QV@vorX}0hEhSJd<Fr*7~YVUwK*<'
        '9+jfoN0l~;cez+}KU!|~l`Y74wwM{us(1Dd>^wUb&_*_8SZ4>G*6PF1jD#UNX>eoFNsjOU$}sy9DhO71^9jO+Z*{WS*5Z^YIzn4g!{{_J?HHn|d|`Lbx&xk-'
        '=y&wXs~d4m;bn0xh@?F^nB^|y`^6+Cv{cOF^p8$!6RoNICHz%F{DL0G5M{pku-nn8J&2)>GB<3<a&T%7VPsIxr2CQis+>@Uqg^X|ygG%#rpp>Ki{r;&m@%>z'
        '*28<m_S_0A*0(^4cv<e-kENN79l!)rUj%u0AKZ_X!{U5x`mp!Rf{R&#LSjA(i5f5X<zSp|&t0?f#%3)=V8a!qDtgqQj$HYE1*+<~U?S9Qe{HgVo5?usiqcOk'
        'b&<gJ>tauX1Ze4Eg}ULOx)TRyvT)?k=rk#-m43~O@N};4{6{5l$^36=`Dt16X_@oy@<s|}>3?Dl!<g9~z`P^R7qjHu+8{OISZzJ@pg&+mU<IB#5Wu<0GE>tr'
        'rbmL<nn|Tf5vkFQ62wsX>q5YRz{rp4#b~#axYLEIF+v*)RJqn81dw_U?Y7EqqSXFuU#w77QTy24GqEn0)a`}>XbeCXNe)hbzkhWxp2$51d;%$=w60CuUII!r'
        'DEXl1!#|KBO0?3rHhk3{oG{d*u(Kgk^F9ty>*jV-2*W5>-$-oCWPEtiElu$04Du-aZ6jm_W-LjHlEZ2xNhmqY<XsYW1y<ve<PXf!B#Y)@E7T0*Q|j_SbR@hy'
        'LeGzyH)1Oe0aC|e-S$@}yTInn&=GL?)$9S)zkInkd#83>k1J3C{|rKW3^xsIgZ~CTexaL$q4G@@)`v$wd?&t9*XHx|x`Wd?k?UwTdh=;b3T3gvq(p0NWeM4j'
        '^(FUX*Jcg_ZD~>f^_aB%-WmwDs4lbE;YcIcnebwk6{=nZ6HSfL^(Z`ew=q+5H&+7=j%LlnNR$H|N^y#f>diRD))F*V`%z8dsbJ0wKcD<nw(F;yw|-@MWV~D5'
        'QTc0ensHwIcjT<zes@7l<XJL%AuI@&b!+gXWuR_7Q5(0)7;VdP-ZtvEf98p7C^)5ojT@TwtXh5c<7;bcc4abhb?dd!Ge*^=^%I0SwT@wX_2r4KQ?org22)|H'
        '>!LExEoBH~cUKt#EqL#I6b*s=1AhrGRR'
    ),
    'solutions/I005/005_medium_medium_02.json': (
        'c-rk;OOM>f5xyJne-L<<SN(1>w;T;5h!44G1foe6XK8atnvc~=h7U<DG2jFNd^Lh3KI9T0$k_<;XQIc?NOAZWk~1V%a1v`56a?+6``co5)z@Fu^iIzgAAa!Y'
        'krgFHX%ZjYD6oF=$T~m}RR@<a>+x|KC(Ej+XMXX?FF*eIPk+{qr{1UFm(dNlHzuwC0hC`+Y70&Tkv3Oc@&<Wh^2m5G)JDFjM{w-+^gaIX>CQ@sy|W(IU**nv'
        'R$IFwk4FGX8vqqE0MY??1NexXA)NLZY!;zgL~G+5AliqJIWJTTV5?q`xo5EPO3wjuybg4tng6oISuaQNZJ|?lTVJM6XdiF^T|0Eih`4Bkvdgx4H$3tA#Th3k'
        '8%L_2?czY%d3qkG2`RczU4pRroOcl3Lc}~ojQM*B(xpw!Lt6IKJe-4c6t(9e-ClC$A<me`7a+8aE}f5VzbEIT+vSkXN0;(>zIPBYW&&NvG+ECyUC%UI&op1p'
        'v{=uyT+g&x&$M36^a5YHOfT@I&oo)jG@Z>+pJ}$5=>@)Y+kSyB(`vG`BC$%TC10F%zUXznh}Gy$>&lWZ>pNg6bn<LP9pcN!m*rV*^1R9O8uK=JzLPxDb$O=i'
        '@=WiSJkxb~CYwCJqdfN%W}7^3^8B#nnLfDgncT1Ld6VarqnY#WnU5E?CeL(Tp6R+g(@ma#TzRJ3;l?J<n>@e&hZ|%&+}OJ3?Qr8gJlwcv^1K~x{14BbDc|Jz'
        'p~y4c<az6!x9<5toIOvx-sE}fo;P{k<oUtNGrb?(Gu;k1HhJFU`F_50V>{e<=-sn?w_goz^1R9O|6iWzx;)dZd)~U|2O!Urn<_V}H&w`$qXoB_bR35|%Ws=T'
        'tdO?0sZgBA<@fN_b}12B3c+l({Du<5a%$T|38K&m{ImQUPQ)us1yw{kS}z~BBi1H1l}r<&+49*>jYX@<QBvD{`Gp8#WgQ7yFeYt62wkp>wQc4oP8p%1%~JiP'
        'NtKmXNf{l$Ex=Ecpg8^jWm-6b*0!a>ST<3#4pHXrO*Y_$RiyC^<n94V6PVHruCMtigkj`Ikd$tHK`tuF$S+2$NYdmb<f-eY=mX9$A_j3fM2Ty>#vwwKRNU4?'
        't9r$wH6P4vi=#D7D4#GfsSc1wzKPxECQqVdUqhch>!zE_du|T?HTa*6=Yq)Wll17gTYMH}83b-nfm^1oR|R`0N9f!<cl)b=Y+^q#2ROSS*aWa&f0uZST~d^}'
        'dlRLjeQ0?I49<rm3~@g=NG;@fn&W6v#c_AfFpe-!QJM@gm6@V|`eI|5S8#ISki}4f8>Trr7~ske_-{Ocm2m6A=T(G;p}ruQ<>}4QR%qg)N5O3det8@}Wq)|*'
        'kq<X&93^0CzquZy`SZ#IIlAuG%RCM5A%Wb)<G~_5(q=-0V}gHdCxY}~kk~!h1S8|Dn>w52iwqiC6nAsCF*~w1S;WMTGL6w?Oj*5e;G<qtYcjzexAZKa-fzgZ'
        'xTDd4h@pvMB+7AdJ*!8vRSx4VRwYH1Woh29<1~(na-AM;+v3hdE>>l2xQ|fb8r%uZstaqt`9Tm{3Zs`Uirj$kQG({&;@U8&>L)0wLJ*-;K`4l4Na!fv;{e3d'
        'B5;)9ia5*!zP1H~DhL9{rU9d#aZrwYUs}W6a54)lw7KmEM5<8v0XJBd9Ag`Nhz(vSDOI+?kw8JfiHF5UQHM(t5*>!2W<!mrMfPOb4jhip1z#!QG45-hNx=do'
        'Y-Vf-wGa+);5?KLQ{3}CM=GWngiPB;G1^<s;U<FT1IuU&96vCM3r{eQ_(uBzCz&x=2{?g}NFTsff`t$Un&U#WANopb^o4NiMCJfac25j`{f}S2{p)xC{{Fi+'
        'fBMyK_x4|Zc>CwC-~9gXum19z-R{*tzj^i5@7{d%+t=UzZMXXbtAVrIWhR4sw<FSR!f=(n_-}^b2e>q#+DTVi_k0n8mLUP#Cn0!>F&;V|1e6KQlrlu~0FVdT'
        'GujX!M&Me&#(k<abC|X!+ZC&8R*pE}b1g~WV6VdoMMB~eC<AVMTZRxIiIilLG8qaQU~oLGwUnW*FQ40#1pbKwZ3EEA<LD7TbP@f&sO`tmAu0!L2JWg}8p`V&'
        'OfagO3Gy<{@F$~}$H2N+hfHGP7pT52+=5@V`ZFv?AyzuK-i1Dvq1^1jZ5Up!W|-zDBbjKRSDzMW?}8XNa(1ywLToY|9W_tf#vajTb(dmup;cei_f?*HQBy`w'
        '1>kAN!{G@=S8A;+0w117MIF9c%bQOUz*S*cK2)s+58L#%-Ke+UAex<w9AkFYZ?vW5yftX2E-k&Cx?7vjg74HUwAf26!%7ics@#k9d!dS7s^!!3sJZ6ieRg-g'
        '4e1lR){NY3c^4a#+4kh3uXCM9JH6Jh3|=N&Zd+QwV)HV<Ok0?CYNnCtp8l@w%y}eEA15;ZK_XrL6O^Uvv^>e)oA1AQ{l{;gd`yUZ(oz+-Uv$7%MfhUsD1BG^'
        'm)7Lf{Ig+WGhoEQWEsAYa#1*=FzTh@*oJ-h0sj3DhFIN_'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-obec{tSj9>-@fwqZgslO>$Ft!RcC<Vd39bdyLT#!hJLrfV&sGjxwpWJ&gU3WF>sN-~(nUY3b$5o6z%u@xiE@27jt?RoC~r+>ch@ALV6f6w!Mec$iTM?P9m'
        'u()WL1l#fPyW#2JVTZ@79w(8#y&!4n@9xVsN}l`7zqN<;>;`sGNq$rEvY1;k5~_w)zt|-8WibUB)p66p|Ce*V`i}RgZTYFb&tVz`ljXVX^4nimqV8-hbI%wL'
        '?JV_owr6f{aC>qWYup#BLpE23?c_6eHdbei&oJ(6ewg6p2H@`W@N(rdGj@0@QFhzB<(>7<>*Jp?vGe$jx!LpYR^mdpTD-BNUSmTa=h>Plo8r!Y;ZHu$Z=7ZG'
        'jH_fU8{;;#hWtabziK|Oxqq%x?m=-`x^cjPUpMcv24bum<JLF}gSg1@*{Pi~RrfVz?4zKw{>)DUEqmZITYE=BneWCkMVo35k8LE(ED43`WXbC&wh1t75Ia1Q'
        '+MQD2>TY_~c3oS6d%Sq50HOv>q$ZR3R~qis&l)p-@^`9RhK?=Nr-}1i9-`_Z#6u8u$h1rK55;)~uY~G;7w5fHRaWTU|HoQb)@Mg5e69=1FUz6Aw|ncu;Ay_h'
        '@=T16E*@3F!5^T)mF4FS1(=Cg(4qPJX(n*96Q(qNx=Vtds99@~3H&Pg$Onjabe;)(NjXVRlv(NlBZ#$k@R1ZUvXwqSP)#OuhsnVfGdff@_Mi!zt6aIni3m*6'
        'w{&GfkIq9Cn#UwK_ZBSwiGp+~U!mT2nSja0!7l^}>qWmbt#Ea7IXHL8?R`?2K-N2LU){V@S%<I&6Jb_V%wu@4Q(coRJ4PH!)(tSAwm?r~RMiAloxx%>SX=}T'
        'X^leE1#UJ#Jy26rc&{uTBT#b69*+u4hA-4x)A%Kj6zQxKtRyLnbl;R7p5G@)$|9jC(qXPn#{euDLmEG)4<JHmSBB`M9x@qamWHSTFX6Z*LXlPw*u}ydX7P{o'
        '&9UwxNBU&nYQg8D0WLQe!!Yb?S3^GteL}5%%FX3CQ+$5P5ajaD_G@RiT<A@=H~!@#oPGU(+>!v-rWNY0=ID&N23|evMFTzVEHg!w<SbD#L6zQ*c!qdl-~x4T'
        'rpGxjt$?z0N%ww&8tR%;8gl~bPL=G{wU6P#QUzNuxRN*~71#>3Sf3R%LsAs!IZ49$CPsz(BAF@v6vdJpeFs6UZig!lf+MLa6vcbqgM5*?)fGY_;kU>Zm<R@k'
        'hUW`<1AJbNc*GQI(pY4j5FJb1bG?dIHJE)H+U6-#_S<Kbf8erGB99hDk;&mnY$Qz^`=(1KZ$Lw{Tw-1Mm7d;5H2d*0n@P<<vn6d6*$;=FxXcYmJy}13lfC3c'
        'Fo<bIRxWTagR=fjw!aDg@~)u1iPWw%2ZpzOx6}s?JJ`MoFjuv;Z<nyFV2PP^3WJb|AY{RRAn$n-_C+dGcbQ=#zL*;Vq(pC+zQWLJ5OTH%;G;#c#KtHY!uql3'
        ';N7B4V1Br<_3b0GqCqr69xSb2!cAzgKb8?j(z@t-IxQ7h_M0u{?Fk9%Dr_Q;f6|<lfv{+bT}K3F%iziia;Y9Yj$RfI_V*Pv4isgacy1G4VRPEex$-!<GPtA3'
        '-*du$jUG3@*)l(4iR~w(^mo-7yqrB*UXUB((L(}$l<9M3=uT303FEo2bhOkc;&n|42FLzN85h>ivN|GimSB^I=c~SSRaoENsFEditrIYc>uChix*rueyJ+^}'
        '5S~v?XW0d&&z{D51DI9jU3w0J!NvL6EU{I`t4iUD{6i{ptSh1;spYh1<$8p~b%bX5LAJ!8Mm#`D%6WC5trcOVhf7|j@>vvT`wejhF7%digjH|Yg;{KV(axZx'
        'ptr`>oRI|Fmu6nG)H1L6Fz!g|fZbBOMuN(!Mnd{!C%el!LBIBmZAWA>o_hG*d1E|is$NmUIb3`cIOpTa(5=axqoSwKiRoNcEyJhA6)}oX#|7eT?N=hAltjWw'
        '09MyYQwPEP8wo72y7DQIHwxS(3+r<%@X8d$rJpe=Ks3uwhAYN;PlG0^0e0h@kBOYMZIZyiGDAv{#)Me!QweL4jM$E9$mB~tD;CfEA=<>~-M*gMiV9uBDT--E'
        '9A~D`Y(XZCC=?=Pt$1)AxpYCpb!Bjntb+5{Y?C3V|EO#dW3-+$Oi<cDAJah}wMG#yYdCkoE&nJ&3nyZMfq|yvPoD=<`{ets9O(xL#fBP8fz+y}f`B)`)aEDw'
        'SjoVvgnAP}!sLT^zGYAU;XM9jPt^4)MchTe9WoK7GJKo(5Y2hSeLNDZseyL;x9!^JY;EjtvE0S+YQ@Z=-OfxZ!!eaUIlEQ{A7~D^{hb{3|51?!eLLsGU`|ln'
        '07Jd?2o1<B3z`~Wq+ar0Mt%T|%u5903IwwICXnM>r9h6ktx15T8bDjJgP!{A#YD7WDL|;dsMP+?__^|J{7B|U0C%rY2~S$8ri>xXI`Q>uK3>P!5({hpXZ&yy'
        'y`GcbFa9k5*X#jYF&YZ`G1=|O|1OSyFMbq76P10DSt;hnM8a!yX!|0=PPkmQaXA0e3$Q5*bHKP-fo2Bp#lSYYjqC--hyfJECgf=_sH?zSVz3Rt;w~Oh{%x?n'
        '?bP2vRR^al>WcNA$qASW4IK$~<Kp@8>NgdMC9ZEI)t=sl+D;R3w{*6DkL>@$-T7kii=;y0<Be+*Zdr+h#<IEhGv+RG&R*5L=}`4<KeL?nP#!Y$qpv#G$Fiv8'
        '6tTTKvv_8sy)Z#8`{O8bwzea<fY4A#J;OL7v$wb}C-Fgd<j~tX?zXmnQ%XB|x}Yc7S1G=+uXi*$|B+Se&Eh_*QevJ~8~wo0%ydCiQ0dn4=%bqL@c;+}va<t+'
        ';A6C^9+DxDKLKX~z9a'
    ),
    'solutions/I006/006_medium_medium_03.json': (
        'c-rk;Nsr{V6}}tre;Cwx+{2wzZaErA5Fc`z8VHm`b<0*svX-8nF?>jJi2)}F;HwcN@gWxjM$U%eKa*L0MxIJbNh&QJ%;FvlfkrRnSLEa4_ultdrREnOesJ&J'
        'E=r10C%$o`VE3zgyMqa$>fj=}yMOG4&ax`%p5J})`;UM7>)*8PsrRYz%jnv;*E+5Y00_Q74i$n5hf5)(Xn@x`kF*z?dW<jX7HGRU{SJRU-0u>E_PhJ=6XX5v'
        '5%j`X_eTIs8vx=B;3IT~U@bx}A&_bjtU;UuNDB~4R`3=;mqx(tI>Z71w^LxWFa>hjDe%S=-703*$+zZEXMm>v%NDnLI@+Oj)~Pk^2xm65Gt9ti%Vyzhq1~CE'
        'mCcWiy5`Aho}BYdjGfr`PWU*t3)6id%Mh|mmkvUgIoUzjnEG=NJ|^xQM2y2@4kBBKT84BX<Sav+F}Y?ScoOY%kS>sxz1xS<vUj_zftS78r4797-7f0!vUhRk'
        'U9`;?w9Oa1%@?xG7rM<CcAg=oeBsLwxy?GY%{ph3bsb+;Sl9CfZSw_h^M!2lg>LhOZSrM>b-g5tZOHbDR+7h5IM=q3ZF5&_`eluncsta{=1#9^=z@x_1j*V&'
        '>I~8$zMM#|95c%b&WzyTw<S1uTX3)yoHr;qXj^cQ6&x!#R&dq@2QLeb7{{#@9DBlfCj|#@3l6p?94k0haDL$v4johY&Ik_P794B^#|qASeZs+3aIE0Gb-}@}'
        'A~^j%D0{-Of@1~e4hasvLxO{?;M{q^!SB=wr`swkI971pvf$ut!NITPEj9ZY&iiu0!S;l6X9dR@yT=NS6&!oQc}2m&+k%5%%L&H{jy>VLYl1ULzwe*mU@JIQ'
        'aO?@k3XT<=w<0*~-4&c$JT!o<;8?-2f@1~83eH{o3<ue#)U4oG!Lfp41;+}`8+=M_8VL3?94k0haNfM&U@JIQaNds-&g8b6>&@G4(1jx$tQ4bEQNDgr0bn_k'
        'gbRWMXY2oC3Ro&IrUWzUkoA8Ls<DU>M@oUYSbws+wt+a9I>?b?{h2&~!k|QOq_|S+k5klcU`j~pV4*NV2(Nz{26#X+LOFtEuD_94n=F;YOkqOt`WdvbnF)e9'
        'm1@0w0IZV2p%{VfyxsZwN3;FAyh_UGVBEs^X%ZC2S76Lxv$^9q5`$A@gFHl;d#SSl-F8J9Uz^-Lm{JG2)Pozl{M3YD<VPkc-TF$fs3;@97!fT=lcy$6T|WgA'
        '>ifW)A+-)s;%cw42O*(=e-z=N#}E3ZMPPIxkW>>|C)L5^k*{O-vCfkyxvZfNA9dZ$MP+Vo{43*sHtq`|eVL?3lilL8D9cRX29<Hk)b*<1(v%}~t{=PowP$29'
        'exeWN>^8K<b*Giz@4c23W$s=_=_sgo9sq;$<_MhIHxBmH<awGyYf{B=cd1$&!45@fGT5U`7lo-WaVzu6oJ=@mu_=ukra2fGz{(HsJ)XcybK{!Ns|W@*^<{8b'
        'o?aiv3UyrcD07n;zdW{|_I-H48}RqEp>dQLUE9ssV4FX$bdZDTe!a|7^QB2luH$iIksb*%A;NKke`zCv^q_&#J=wUF<6YPFZkA6n)6k;0ow?1hqwyw-nAlOK'
        'F_;WnR>zI`2=M`#%q0Z#BA|{pU|ZbLXh6hJM==oPxVWCxquwev;}ENoqRO%~Z`g5ahg@=%9&Z+e$OJA{Wj%23p~BS=3C*gD-GK80C$<y@D_zKL1HwlM4CfYC'
        '8q}$tfif<&;E>QIV_qoWyAa9=DMLzO8VVEYK!k#X0e2{IG{K=Jh$<(bf%fQb7!9Xk4G9%het<Z<)(@zbkbJe$Aq;E0kYi8}4K0B%0Yx69S%D$<=@7{<3?&)n'
        'h&sKVMpl7CeV-d&2<8#$OP_E?0uUvll?lOq$52CQ$U)Jl=X(ywup}lVQfZKje&pO-N9OU+6}~i%A80|D$B2h~Eqw-^L~AY}^O_KG-xvjI7Md`S6c!@=&=(-b'
        'f}xWu>XdOB_r&1m|M}y~e}DJiAHRF?k3a19FMs~q%YT0T;;%nE``4fL`)5CW^X#j?y!h(R&%gbCzyG9G`TaiAnaTHi#NEaX7ul27>4H}<X+X78UTw|uS!g5='
        'kx@PhjVB19q2rkV6R3%V&`8q201u?6rA7v625T{jN-QOmA#yhfSJ2h09C5&>lB1xOX3#?iss$()h@sk7JTw82NN~b2;UU8TILDJxavn;k-4N6)fq&vatNcxR'
        '98K}6i|FH`9zTu_Q8}nDs6c&cD6ev(gOP3~z{@m)S4K~dj&(tYbfV)YkbPZqWBjVkKSMbRLFwE&3Vo2FTwfZuVR*fo;Wj@QrHKZ5@o53$%_QR{oz1GGiFF38'
        'qpFEACYe-F7E&Y`=Y4*^tn$>08W}waz{8G*!#8+3soiCf@y+9?sNGlR^5)i5SQW_fp=xvRu;y>ejXL}W-t5xI(PwA%Mk_7nr9s;@xAeB_c4a~fzE!c%V&_VR'
        '4G~;Z?p6I>QSmt~pT1qUR9xI;bC=7Ieq*<ak=reAwlG;NPiAdhszloEt%7B6OqefQTEJ@YGQdnrn6_)7km+Xsf6JM3Pn@n!Uc5B9+x`Ty(p6fXvfhgyzj^-m'
        'Zy$UNC#VN4Qz81I100Ir^m@#E7ne_WlXnIl4eOc#Ar3mr;2h;b-i*Si&kV;Z?86V>>wk0v0<i'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-nPVdpOkF8g|L38Mk6$2+7`+<T?qtg?2ZIkjjKf_J|Xc$j}Up7$m~kC%IqJMs86qxeZO4opLLLCdTZt*@)3F#&ynG_Bs1`_H)kuXRY<E@3;PVzxVy#@27ru'
        '^XBW796vGPwd=nAm#%v1>l^6$1rY;8va&nxY5uY`dKR%N!_4}z;M<d@C!g%v!chKTO)ZO(*7HW)Bqfz$!eZRLk93@1=pK4aAW(*?+5^^C=a+h|=)(B{b^6M9'
        '?*q@Z)%mrgTPrg~MS8*mbU|-#QttZtFi&W?HvjdUr`4JXbHKsVTsSa2RYc6m5iawJ)YliL*ep+`p69CYc;gP=IaW$Rz`a#o=&fQ;+0F;HDm#=178^ZeIx}sF'
        '_d2Fh)~|n|PzrB^H!fWFHjn5G3%4gP1&@E$Tv^W0oBhE2OlqunQtvrZZV}NLzBue*$znYn%uk9Zw-88nNZD}Kap4kwOxnuC_AX02BK%J5p40~q&L??3)Rj~S'
        'y%T1->&4b^Q!lFs=c(%>O9E<m7;TO#a*HJ*TrZF3+4GugQGQ2^k51PZtHzmX{+5+*p;R>*_oY2<Otp9<9<Aw0iX&+s#8idF4%K;e#x1<f-M_O|scImlGIEg6'
        '##dDuKE0bM8bW+N5^o?=IdDO2hg^bqgt}g<=nIq4g_EsR@!Nr|Q#FyIlAAtL2ig;VBkF_CtgOr5A-j_YokC-luWFl%ho{<dFcZ%X(0rBzHX81n3!+typ@`-E'
        '&K%56|I}9Ok&jto-EzLq&^e-#Uz|b_JCbo6%(cVPG@n+{ACcW6zHcRRG~T;zRwTz&-;Y-+Cfs+l4?c0$xp?<CLXB6ji@h%*PwZ-bH~v>uMzL+VfxW?@JZ7-O'
        'y}WM1UU^lQphEr0QQy=aAIIrYYDAQcR(~g<?X`=sqUO=UhI)*FVgCXi!~@K@l*bj>TQ!~CB{f6z`iCz%-7xg>E}8Oz$prC))jhq09oLNehe0jy&hA*S414Wp'
        'Eo^vYLbbnfH&7&V(si%7t=D6&RC36D2KMkrBXmxrC9a$+wJ`K&Eox(7#$T-4v4o||l}ZT#@hCML+1<0RKminB8ay|_*TKu?O#t?c&c$hs_aBwwGc=6kC-0O6'
        'yrkXUMgF+?)%2adN7f>xjy81~p{z7U+e_8=@f=Af9P;~1E&e~&7G!*sD^xRg#^$rR`~~a%shT+#^!>b<Si7T%QelKw#S*yQ_Tm(S?lO##;dr_ZxV=fpJfpct'
        ';$Jzl|Cj~2S}XNgj_GHK5SmX{Xyh;_9qWPr3@;AO!lQUDJkG(RX6}-!Ag0f2FU59kdm&ePb?P=vn}T|@9m(GI_-96)jo;5)=>^;=8ZoZ<ofvy3`SKP@)O2Dw'
        'S2|21mSOybb^vC6N3!L}SOvNUpMV7E&TSP44RX*vzsf?LJ_V1!v2A|H@C;m_MTzf;Aknk=rzVU;(eApZ4i9Re<EOUT?nAphj3{*?Sd{&)uzROv@AhTsQq?9o'
        'Vj(qE)M4dIsdA>M18QtzQyD9DOCHcDy8rF0PWx1H@9CuyCZV<0>5t9zkIn6m&0}M04~^`i{xm0+Et>gvOQQnay5=#&S;sIQB-(LQrt1L01(q_B?bxE@EQne5'
        'uV)yyji6x#&LJs{m5U*SawkDdQ)MA6LO+t7toUIgu7$D1Cb~60Kps}1PTQ}z&@4K`W?)tURH4Bx(4y?|0YyC8ZNm8Yx8~?Aac17y6_QeO1`2KuRo=yDJyRQ='
        'HM*Eay%IF886EL5m(`DIS-H|~%vI%gNgDBG=r2c>@|YtG(x91o-ym5aLmrP(Cd;!g%~BjM&;DvQoh|D(?N5nq=2<5;C(TxpEQ_m*zim7=6mKx_z+>}N0Q-M;'
        '#KL2v7A4BB0#qOqa2&cAybq}3Hz<Tm2O6=M-GrvUh`>S4!%-AlcI~2)7~2ssuTLYsMsZ*%b}7(J5B0hT5bEDM!q^L{B5^yc$7L;`3S6;PaJWo<VNa27{1k_$'
        '@u;3!lB_YW@?BV=zUZY`Z>@@B?R$%C?D~j9Z^~kg+!>pqt2=b&Ra{C}hL&zs^cmtY1%TS?M-w}#=mek(ZH&>fweG9pDoo{WnDK)dS$-F>Z%|5rpIwFFh6eV0'
        'mN+DSnu!WVWF;t0NSR>tdN9`vJ@T-l-c5&nT8EJAo{kJVPNqf;5P<t4-w|+MZqHGftP6q24=K>|Bc>p*g0oNyWC-jl=%B2Apc*eC5q85rKr?xq2h9|AslL_t'
        '^$42Lztem6<PXww{`Vc7Czg$988*2Ut`}whv9D9&JPqLbZb=P5RDEh6XyNrbgq9koVfL>JNq!B^X;i@}y9wj65H2I4*WC?a{x$oF-_^ft-iU<Wk)@KOgjSQk'
        '3D>&L0qU8*M~s&$uN`q<qUJR%BtJ_mr{_e?iLE(yzX*+tC@C`V$Wx#41w|RZsSJ`Ya)1Tox$UDwB_-=X=vSc#2%su_mXiRn;;&5+@4hFij$|u8PH#1?mXsnz'
        '5|f+NAl>F@x`tjT&``H?4vd>%EZ8PM3{BylD@RW!<`?H@#B4F5Rmdv(A)ln|QWz-6h=EOU5;jE|V^bS2L|_bFTGi2Owf8T`=29%9w`}e{U=M1+A64si#p2By'
        '*!BHVN=Y-M03&f`!Adr+iwXl%aZ8XHlM+lsjK^TO{5PC;Yh5}%t;ZJ4>as-Dhi5-sN9>0J_}^vK!Au`W0dD{oe;V<)zYIiPs0EN8bcZ6qKtt$sfrgOEFc#o;'
        'IdfDRYO{2>(oadc5Py(1CCVz(5LlsJHF)N6<s2}Do_wH%eCJUWZ{mY%Mw^FN&S#>G{DJ%znt?Io@?9?iu3-;Uo`U$tHnd<9Xt7%J$mPnNW&itzQ<v<E^hM{='
        'YkP?2zmC#YuR-p4FEQL|QkSexYww7uRhFm&dHfM})W7S{*X*CVsERe-K>VQ}&BkM~qrS6Q>Rr^L=AZ}@@c@YSQ-b24R2twvQ#42)v^-vhiMopD08;3rnkwm4'
        'V)Tze4*>9%BcHuPvhgiI1eI*yZhgdqunDlx6+172e7+SblE{6qzF&g=B6s;2bU{3L_w9BKutEu76Qi;o0ni#Op({3QITw}OJQJ^6@;DYW!%YY10v_=I;Lr6U'
        'r9Cz+*8g1DwtMGHa`|&LgYROX2V8nncFagx5l#j<Fc~ZaIg^f9{80lS?vAts<#bVO#u?3AR7RCjjrXm9P^{mp^${+<@Ad3$f^q?9gi}6!ucgv38((4|v<)Zt'
        'f6HCCyam(1=p5{O8%X&{D1j0PxpZSh)cj{etX3@o+Jzri<bbZtfJJ;`1VfZ?4C-|Ni8Sfk!OJY@6Fw-2I_OXDlZB}L<EPHp<1$diNL2`%gp`*HIsV|+n{CNC'
        'NS!k+H?*IreF)wnFK4l~n~YjRSk?88goOvorWG~wmM7Ho0o@DlEbuw}uBifYE6~Hhu@+RuMv`RBt0sBOt8pKGfbRI$FF!%!d%j_OSZI6%XndV;N^T58W9X1G'
        't^!1VDnyFos7%x;+j4L_jhqFk$2-w<v=fR(lm|ZtU?e3df6tY!s$(h$Vg_*qXu9;HS_L}Bi3Pj<Dzrg;XDA0<_|g98QtP&nr!IYt_T_LMvK0K{D^lLL{dXV&'
        'Z6|+$ZEn^EeK4*Oa<2xtU)cC7*ao<7USNzb_VR9ekOOeqny!81bo!fl_qLfg{0vLN7&-lhaCnEeR|XBo<S!bo?2{)QW8F)kHx~6%_V5DgR+pAHePI3c&A;lG'
        '85MNn3PI)*tDE?0oOiseX5_8lEP?&1HK+ST<z?2zgUrfBr$C`I{e6Jd-ABLhYTh@cw3l{-UzwTgPkn11;61rMj=h)baJnv@zC@8pqzH3ai<9*)nY?kA77FjJ'
        'x{&KBA|fIbii?OStr3367ZLe4c$1Fy'
    ),
    'solutions/I007/007_medium_medium_04.json': (
        'c-rlqOOM>f5y$Ta{2hcjuU7qHKXS{_K!W&?n?@j-WOJ7G3`vum)k=mBNiH$q1Oa?Cf+RlV5+KOg2=Zm3$Hz$Zki#K4e5@hGD`^`L^k~)=tE>NAziO^__~pkR'
        'J$SH6(z4QNX#6Bv{p`VNXQE`k^ATHJ94^DfYG2wbzxwpopZxOYzi7s@;4>3e$+hvX^>%N-fUrwW8KqQmLM5hL)|S`0NOZ6@*2$N41jcSoe}{iPUawNj)~gHn'
        '6N&Ze30%dO=%Q~RYXeLt3=nDz8V?WAnG4d~gVYx128|0urwn*wpr-DD8Vl@A%>y?s@YFnxnUG6SPTj&r*PZ9X$$8+ZAZ+*-P1Z+)XtRw^_oxlNY7AG;dyCxI'
        '4sX`nYiw8^hS6{sjSky6k2&Gv)@0Ngjr+EetA__Oe0DBl*_Uy9b&$5>>UVE-G{Ms<J(`edogPhSW5T9QSYJnDCXEcNs;5kNf5u}bVp`Eh6WQNbV<wHNtpFxW'
        '@IaJfCQWwnbaszr0#9cbH`&GPeE$pz8lKK>yUC`r+iuk9>|!y!RfnoX%c?`ms>92wBg?9z%c^6`s`Hjr$Cp(n7F9Q+-L@X9W!0f&)!}8;&1jb`YuD>*cTRQQ'
        'vg-Jv>SnatQbaD!Xsj`~MQbq89Ly}hjCSYxgNY7dM!R#_#mifb-Cmg9vb@Q%81S;B<nl_Nyc{jQ8gv!|S~!G`Bn5wP2t^K|4xtXAKLtY3GD49<=zEON;r$#!'
        '@5L$9A=Dw%A=DxCJ|GnTzY$9Nb9V@J2z3Z`2>tO0#mflA4x#r1q4+*M$ff<L-x-ABWrSjfP=`>5P<IM-2z95>J47hC3xr~aP=`>5P=`>5P>0a>{(GUwJ;;4`'
        '5Q-f_9YP&K9YWoM-1q1d%KITXgt}AcJw_;AMkroJC|*V=b_jI{b*In|;uOl<&xJaKI)u7Ys6*(T{amO+=m+s2_wAiRu|uePkn0fY5b6->9^~E!gktx-P<IM-'
        '2z3Z`2z3Z`2z`T7DE2-`gkpzKhfs%5hfs&mw}(*tQ$5JV?-xRuL#RWjL#RXOJC9K85b6+mrwAQ<^8EGUC(olxB|Jv4AXp)Z5W@2xvkUf$5=s$LMDY2~6STHS'
        'c}NmTv6}zjBpZjMoMG${jORZg!rBT?AgPF=eEvsa!In$Tv4;sA`o(A@289V>lqfa-pPQ{;j|)zy@Ccp%UtBg1j3LN^;)=|FyV}M;Fj7={n9}*@^42dwf)UJ='
        ';`0w6tY5@Eg**ZaH{WU5xxq3hh7|a=nrLKY|ERUKD)woW?2KQUFiWHI@KqR7yCU!f4AKpmtW9@G?r(J75%a3dw%4Zccc#*ju5{;>A7N(VI0+MzR=$0yNK#fw'
        'SoUO`X6bWNWPX@I3~+@C)k)MYNqrsE0YM;=Af^bcQpZByG!__Naz^-I)1>>IDUwic{inJ}lXPQEA3r%>u3vTH7bd(i;phEpQKC0#b_m%oKTq=9M1Hh4ewF#b'
        'KH8Y7XI<#0e*5ASGVq`3ojH4-N}alP=H5k{wY01X|2oNfC1VwUVRSy6Kyur`&Z3&4$O;%u_uK99tt{IFRw&8R&Kl*qERB5)OjYd7DTH0VHI?z>tbhO`nE4KV'
        '-ww<wbK{#Y_6ayP_H{COkzF5r#d=$|R^}!*VRaZkt$X(kF#>n?(KbnqwsCVIPorP#byPs;p`GSwcw<si=xu+n%npJX2;s26cO68O?KDWb6`Sy6f7P{J&FWch'
        'YFU)G3%7RL^Ea5pAdV{ALddXWcHfwX$m@v7Y+y4_8rb~?YTF)V)DdE=lPw74Fu7LMy{r4e^taePE%$kz6}37}<4{YkvctQHU}u6B_my?rW~lTv?1XyO<*K9k'
        'P7)glLzF(0w~pYG6x{jcl_nmyckpCv!bmcT;@Bujg4pw79C$1yEDWd$1dWlWNhlSIDGO+%0**+`Lav#P<*K_IPHqi}C6!@>JRb8fqFMk5wA3*}(!f11=2F8*'
        '#7#s|prGhuMLiuO5y!D0-5O!b>&df>6b(bqgq*X0&`^ZLV<h5G9<?;FU`!cmD2+WuI1R!;d7KDhVj`sG1h<|GbDfx{9nav)s4&tTrpZWvLM=iD7m3y$#}pYz'
        'L}-kJIvblf5)>vP!Z_qYKrD!^PGXMC$?r+QFaP!1*MI;1zdwBc>My@puV4S?Pp|*_&8t8D^TpqOw_d;a_qQ*;{==)UfB*8kf2`M^B1Y7Do$K5b>oxNHIt`ck'
        'v$vUoHwdXCwNqVf!V6h!gcl<tLlm2U1F~Wjm<SUl2<I9J8X3@m2(-}1AkAPdMpA)=utZ-CwkvQouX-8?p;JMTQUX>5D+z55#l%n@N-s7Mh=_Xxu<gYRN06LA'
        'K#%3c!m3<i6on@ZH0ZC(WA7GkI*E2)SpVB(msFhwgL2fChU%&?I_hyV1zl!2d}Z?dkXRo$q*J|p2G!R$HzwRS^{0!Y7)a;aT^Is}3cWFYt#CV=?lM2>m5JK)'
        '^0N~BjTGa$oQ+b_Y;_K!y|xLGhap4IHc<vWcsrrZzQ}^4rs%2uKR(K^`#kJO+Et#I&^%2_n>|~~>({Qqq=3r1eN%$F2a2ZKu)D95%wrWfr0lHSXvlKj88ny1'
        'X5L)7U6;@p->O$=Y{xo=1qRN6dlug_5FbPN@ag7MZ}BdNJKcq}3%k^d+-`cKeaU2ZG8*etBhp-6>Q_3agz>JWF_`ULIyS=&rnxlH#~kneW4oF2Oq|}mIQ`be'
        '<NBvim9DbtRP|o{@a@Y#fA{DUgv6sps<8c%9UO|_IC!Xhmz(FS!E=Wv-M*%yh@H-JI7j(VH<LJNOT(cH`}iaH^*{4K)rJ'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-obhdpOi-|HrXZj8dB%I!U&2Y@CvE>c?h1N`!T05Gv7Fl;dEnVb@ttq;goEHBLFxP|P^&lzlKlmU0+67>5|g85xJ){TX}h?|Po=ci7)QZ}<26xo_9?eP6H7'
        '`~Hkf!meGKRpZ_QTYmmGecgO;s;X+Iy#w&K`LeQGk~Lp`7sJ}IzNa<krksY7MyYAVaS?&tOUEuuv_uQrM~^ylJ1&I=J@Y!AZ~m1@;1%0D1l$!Lv!JcnS*FY;'
        'H^pH6Wp2d!(hxq9Lna$+F6SC-ew-y!t5^|B>^`xrmG@jKW#gk5mAg56s++~2gl!deu^16s>`iLq=D7LR((D$OI>exIx8ycLKde#Z2#xycr@whbIQ)6_;g%Op'
        '?8tyvQc7P^oRLg&=S-T6jQ9JMv^#p$2Fb%?f!y=GDMn2$-93#FMUmk}RDFMEgQW*b&s@X;4RVkBJ&kZSW=u>3J0E4XZ%nP9mny;8_L4(3=B}ww4wj}c6JGU5'
        'N4i{!+-Q3#TS2cmz4P_V7i<2_YoX2W6}me3*=tcN!Odh0d-^{6<Nmder(&G-WnCf+S3gD#T>G&;t2da?%uLv%;<8rEhY0pNB<V*JPFQuG)48Zdi{5XeY2_2X'
        '{y>m+(n>iu_+8bYdpzOTx>-6l!IxxbFy)n!M9Xyl`~E3E(qL%s*GChCtUk3pWfVo)C(1VG{xn}DWz>xI?cnGCL3Zqc7b_~NW$&1bU@&D)9bVwg_Uw`p<)><?'
        'U1)aQwOaR3K;WKi^Qi%szsrsdYzavC#=1LL`^b}o1U(c<7a10p)Krcgb5v8A<Ue<yPe8z50aZTOT*mB@-+wtF^g@HH!|N{;#Zko@&R8pgD3C5zmBDUrczkV%'
        'b{DB+N~}a_jbqfO`Da`EzmD{sw1^en<m)lr6BUplaHVKxpu+Ebf`OO>35BBcqfxsiPppcb86P!e2qxTp<j>!%TBx*JNI6M5KDs%pE3bWDm%XBPp2qVp=TF@I'
        'n>0boDzS4iK%Lf}s4vM|YM>=0QNh@2`Qv3Z^?y{j#_M%VrbM1R!h7<FPm?C730D5A=ypw}(4+(g6DiXFjaaFvDB8r|<mZ15U&gjZA2kT(xZ-KGQG92utcQvo'
        'DV1jzIqa&w$lwgex;nnzIc(Wemgilt`uo*7o0vmIZ><w`Eb0p6&t9!7)0V6nBbgvMZ6~?%1!pfsrA_auOzRn9R;Z%fMWtWUouZg!Le&;le!1~RV<rzOL-W#{'
        'rZA~Q)fRk_Mp%8XS<iHmMY+J?DT`;K4zg+SX=9D)?w7RjWvN2lv-3gu-S6)$KF`%ktmw~b5_w!~d@|U;R~lEEwr|ut?8Sh$M=Yn0v`}|Y`rStDt?)8q5-J};'
        'Wyjfww`VCfasiFGTFDjt?Z;R@xP5Q7s4pckC=bi7#T-$LPbSC1&b6=cRGYvdrk=FKpf2mT%H|!R=CMLrJz-DZx!CzC&RtagU^$#%*IrgHS!F>2DF?{|G5QYc'
        'o@eQY{e<~8I?N4MWP>&q6+`6`RM3C;)$lRMbC5U?v6iMvY@i4u-wikUWx2wKT1ROGCs|XM=B1~C)vmb7GHt=6z(-&csaNtCMnjO=GN&8YYu+=RUF;;J-D?Rp'
        ')f|w^8<L)|_7P_KDtNTq3Uzf0cMx+ZH}FxHDXD7Mtn3IcdNHxqrnQuJ@bQcow=>S$2NgB9i+$Tgo9$v)*LG10iV<qcuNopW{-R)MO_guaH_sKTTMZ}NE>X8d'
        '>yl~<v@Wei294NyA~QzpJPYcB^1W5+C0B@*3Op^SAF!xHj)or+Jxgo)zN7(J6Ak`Ei_w~X6fy_Fwlo!CW61L=2Um#m3Qkt-#aPc@{D|@){B+063lg6&<MBqX'
        'OypwvF-hX4xG3eXMIwyMC4Q7I$j$FRR0duZ2TIo)X1IT~Tz2xQ`z1|$n|SrBh9m6k$c>0^7xfn62u!0hY|?5Q1vwFByY9yLY%yzJ9_cY&$qFyZ7+%tN2a6Y@'
        'Qjvo}`qpv*gv0D?vHo@^8Qw|tftPS1sdFU_p;VrNPzoS?)h6(GMh>CmB!f_zSTjK=4Sb`nT-l(14^j8WR&`|DBPE2Ewfr1W?2>eR*gi};$hRQ<AZHG6j!Sq8'
        '&k+fEPsdyaCEtpp=eO|kJgh>|LGwMP$S2}yklP?R0O90`@Pt@G9@)=Kwy^JhTK)m`^hQ3WZ!9<#Aiw8(IWxBvLpieo>;(xgOvDc(Ay>dKod^C0#!Se)p07mg'
        'Nm9aHL;kdk8>2Sz9xVYnm3zqn8&f-&_1QD#LE1aBXJl%YrX+Ze9PO90PLa=kJ9nG8*5^$BPG=zZc0lq_!)9P^z%YHK@KE;qyX6c~OyK`2KIJkmz$`c3QX)Rg'
        'tq#$n$KPxD9X3?(m-Kfo%c3T?XiYzrn9-Uh6;hvybMjwa0P^ho_75k>5T~QV#%nC}z?g7(WNR?AZLk6exV&nOcFq@|z8rIeW_4>N-x!o^CEgM_mt<iaZ)1X('
        '>UI?IXrb&a&=yRtCH5!e(w{5~wHqq8;45`r+N>!!G_~C?jWRy(G^Kunm}rq0GvO;r%kUeul*Qx>jh~ge%L!V2A4shk**LPPJ;L${ii|V3!qFKTVT`BrZP5Q8'
        'Ws_K9VZ-Kv8j7L|26TOCiAm<0Q$Q7>=#_abHdbgYjZLe(z+7{;`#FFB4NE~jJ+X-oy9x<}!Og1j*n!V~4IbUF0ztiLH@SBh!~G+Iz@k9d69^V9TMuIx0o6RT'
        ';Q2C~$vj;z$tFtk+?v>n!YYuYZdq$cx+gi`SjXc@5%J{QI!!cwWQuFXZ>Y84Cxce6H9%ZB=RphR1xnW%+9(<up2QUleo1#!0-)B96dQEi%a}3e(gz@WW_56-'
        'D41$l;bkb8`Y20vD470A5wWxEIIYztkUeu2Eb2q??v%@8NfR2cP)&KBRdUVlXPnJ-v~_6u$pKEQw-uram#so;8q0ZCi$Z8US!qO^bFyS2J`D3M2BJp>IuLc!'
        'Zc2TXASa)aItnlJ!PanO85X}>1~H~egM>nM5o8Tf-pj^9qaG*Xdn&PC3lE6<A1q50FW-9tI~L+7U_XD6RCOTk=d?ZhZLpfX7Ha|?ZZTtL2eV&V09|tFrF`Ew'
        'm_GOqC68M7ue9-2RVT8@1>1MvFO6LKXWdyH=Ews&^CsgQi*iRF84$v$TMBs_M1Ri8?(U-mj1m^YbJ*ESbB~!zwXCcloL+7rf!WBN`{QW$bzTZ3KnmGI;~|pH'
        '4@iP{=pB9K-;m0H+Yd;n1x9L>=7{)w$Y$bEup%488DxZ)ISK%Z3p_W0NhCOP8Hme-dr}pWz4bDjwukMRDiBd_SH>UZpY3Bh{nKPz<m#e87THt4z7nf!dpO$o'
        'nW0_NE0aqwD5OU-T!UN+maS?-ZIx{KlLHl<ca*0VND0%2Y<zy2@O^A3ah|;K?yS^e1Yyp#<Xi)`W~WtB*NV<V0EA|JEnwp|2_eJrfcp*0TY8nGHBdS;y*<jY'
        '*X&#)<8VA=)B%|XYRDx@BDmxUaReIz2+}}T2hfGPjpFHy?eI*I10>C=1w;!kUtmg@hkl!f31IA!A9fn^aXW9om~oJOAZpNM$HAw3SmndYT?8e)YzDgQ*u+5?'
        'pY~XxU~0DjTlRr1iFqiQG>Pc4)4WgNvzJm?-Mz7g`obFExuyWVC^_#aOVy;Aw11e2SLtc=+|KT?AXY_1AEk!TM5SEe(jz#VYv*TmxFg(|nOfGTzgmoU`+lUN'
        ';=kySl9+VD{VPO|0irH|Xb+49;L9ZVG6}v+f-jTc%PZbwL<S%<A%`wYqDX2L1vbus8(xr0op2@-CN9-N*y#ke1z?axZV!1DeFTfjA-mfx7X@<2;_cA{xAb>='
        'wR<I?yDXu*R9f(=0~KWe4jCDg6!;u&w>NoG!Vkm6{><(rs$9dm?s{ky>(k=W{0xm!)4^&emE_W0{L3TJ%Yuou2=r$)WOdW7>meeBg=(h_#HhGWI?vI;i0y+z'
        'zy^bdkrrS?=3$fs7|jAk`0Id?4q!9{(*Yv~Zn=L)23gYr));1j)Pux8rnv6{IxHb$OhFt#NKjS=;|9T=HgGSN=TQvLBefWGza1$~6faB7`yix?S4kD(wr2i0'
        'g~#?v9@Y&i=z{?>s~lX?xQ{aE{Qc8E*qD$YgZ>QcuolCT1`1C1I@jvV^@>(r_iR6@4{#EgK9MCTnI*g5Y+9qf!{*d%6r(2F-k>!=4W_dTQ7c9+WX+oQ5B|^C'
        'cmZ87S5nZO=fs;0Sm-({HG@z5zp@2T>iiN=^5LNbJ12M)IU=vz9=>y#7yZozCihB+YPa2R;E6cpVjHE>w4RjO*Z)Tf<&aN+Pj6wiBny{H9=xeU;GbAK0x2|V'
        'G*x(GWzHJ?T)C+L-8KS0SImH=3_}TBa<}sO`pV-E>HpMIitC>D?dV(&DE{o(_xZXwhkaBn_D%8|T*vB4Vovw+=+h3HC*#~(59>3e%_Y}zZUsKGU2XgM#T|?H'
        'Q{-yB>t>ER>|iNtmyTbT)LH7cu_+6|T6d1zZ#wvz{o~;(nF&(G^*-~SLDoXZ-9&peO2)&1nvhXnHocZJQ_Cn@uImidFKT<!SfM|3Ej=Z!=G>DHOs^pwAFtrK'
        'jTO@dJ-tH)&VFGj!!`?)L~6zY({oXk#!|u;&T=%?PT5koxYW%K13o^!t*tNkxXJiOmw)Hu`%fOK;x+'
    ),
    'solutions/I008/001_small_small_01.json': (
        'c-rk)OOMn>5WXYvACS+m^uzA9bITDaQ8?trAgkT3o^9~h#*f(t;*jJLq$G;O6-7xn<Ps^$8AbUsf#qkUJobzqJCBWm1c^Y1UAn%lt*ZX2zUp~={o0Kij!nx-'
        'r5ZvTJ0IO}%7sdjkWlC5%8ItCE*ryVcR#=L>BpaR=UMasbY+(iE>%(k0=y$02*xQBzL3<XtOYJrVO5ks<KuC2f@i1w_xQhiGbbf%=G<()dNb!fTImtFIR=mp'
        'z;^*?2XI@!EwU3KdPEC&(gB_GQDEKA;MvGm7v?mGF1Qvw@q2bTVKGj4W1Z$pTl+AAX+CT>gpI4V4Z_ED+XivRv2KHS<JxY6tTQHuGa`pGqK7kLhcn`bGjb1S'
        'w1u?OYZQkw+EZO}I9z%-TzV;%HR8#RPI-Ieq#wxnZplgB3OVU}K+ef+{?8^S{XowD)a0Bf{qmsFlcPWq;d4m|q5l5Ci&)q9r67WPjPCCP#0rmd>T)in+lAG9'
        'X=8JWI<4#i!V+|r#$}rZ^<39ugb*hEKn9-MViz_K=PDmm!zr_52}QVoO2w*DgKbV{V2srk(kg7$MO#)@m!mqQS$Ymd7U~RxKns&@pUlFhp^7#EaYlXVNiIqA'
        'XOQ$lopv}%jy&HBCZ$j71r%1RBs@_?YSVcGy?1|YZa3Mm0DTPl;n)^iHBYlu++q39<~hV+Ttir8VN}O+s7B~QorIgcm`(hrY5|wl<+gsC^w&vY>2Ucj!llhd'
        '#B(A9#+Q#RR(NwbxLPQRtiaQ>PLlQ3omjjko27$`%2ioHv*cGr4SfiUJb?;AlNA_XjF~U+-(&)-;539swMEC!JQngITdsT=m6RJ4oaXo{Se^HmKYRg*!M!Io'
        '1=WP@%Kq?Ct>OX$*G-cB@f=bpR5Cs+vlVG3G+15lyA2`E779tdA)55Z7p|I%tj=<18Bty-*4F9J+c<$q3{{q3xOi0!-{2PU1|)(xcJfX@(`U%CWKEv|0gbW='
        '5@eOwhRq{uUBI}t>a?u$JS$pO^yfH8j<eN^6FU+)SXYhXO?k>tVF$E1m(GCeg9>)k#VA7@ZUds*6y1g8v0|QRenTXsQG!Ws2+=f%B@OVIN|j4}SNS}0wUH#y'
        'krziyGerCNevJZVV#Z@n1<tSwdbhxg&wU*ePZ*(Nu5hFW%2&oEK19Z&RQL){VgWHHQ4j=z2HaDINMnp-!`aZx*50!p2V83pv=DB@xR#oEE{lchGv$Mkt{VUc'
        '&W#r^!6O|79;U~@;26h5>Be&bOA99h&*%#R9V@}z$Yl}HN@^F4Oes%LPQVaP1Ng#a223nDCL*=bLQ0H<aHnT-487l;zOR4(^35+V{(AZ1;>Ry$vp0W!|K_J}'
        'F24Ki)z4qeX0QHu_Uh@k7f-)_{ruP2>@IOxFq`EnhhjD(Uf7o5C_j6fCHNO14XD=7(=I&i8jzkL;A>(a5{z*ZL=aQvN+yINlE;8Nkdcy#08uXH0*&fR$pR*w'
        'X}dPkoY;k}1_I3m*)&&mT!4y4ij(5aW;y<(Jzs?u;sjTzO3rY0g>VYG?mBol$PH>l*zj26058-W!j>aVQo};s9yMAEJ$g{0zb&(@9SB?X1rn9x>1gesxc~UB'
        '#D?%ZU;67I=gjLOi)^bu{q(%IzR2OGzt$)xx1iy~mQD4VS=fFag-M~FE$VKF4HvpjryKqbin;E?Rmm<1bvKwVYieiOmU(Bon!a}6E2(UU-KMqsC1j82?UlYg'
        '0=P{Er?0kMs{H;2yHme6cX~+0uaw(1Mc<|CTjSg%;hp)A(hv6P?Rwt<_Nx8>Gu8giv||HU|Mq{n2VAa1|6%mbkD=FBpW-k&&Z>UcUA%nu`iJMY?-1hO?l_8F'
        'XBYU2z{kgG;2q7+oyl|W{%|1}uwkL{93LJbj!SFoW+JTCm+RN?@83mqy%+'
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-jFW0^a=}iwFn<ui$C||8R0?ZDDL*FfcJLYIARH0GyWHP8%^0h3_l%9gwfn%JXM?c@=_Cs^$WT=Au<2T9kJOL{N9VIA^9;AmaJ7>+j4VPwBY(dB6Miu>X~='
        'Z=TZq;rsqEU0>zRRXXf`>|cIOk9RlQbjZ9-o7bPVO}FXg<Kyn(_v`2MHJ>*BCTTsH&y#X_lGl@Tp44vgOJ0u3c(i~~osIszJ5SCBy7RU=Z_D%DTb0#$xyY}x'
        '^MBr6rOa-Ad85?5T*qo2*84^AW!B_j@xXM)qU?dmKz<J+4@?K??P2VJ*&tgzOgymnzhnT@h)e{th)s|(DiNC?W>h0KQO;V#Cd%0qu?bp|b7ajy&X^)L!3Ho#'
        'o(u?JiG&si;Lrx3JNsY*=zn{biw8C;+CCc919LVlHxJC&v^;rW&Zd>@fjOI2$OCgWt#HI9f=R?C$eC!wCTLo*h)s|)DG{3>XHp|JQO;Uq(NWH(h)wW6Ky&2D'
        'fB>aPXn_C?Z2-74{a^#;YaMD@RS(Shl~&CIb2hCO56s!LT0Jml(`xg;Mors?cJjcSO=~$~6Tv8A6XeV|ViV-dBw`cf%rs&X<jgE$6XeWFWYIxuSdG|3Pu3z&'
        'h6GHJ&;kJ^v;pAG%6tQk$lX+PX;LX?Y6}XlDKw^NYqjJe#<ZZwnlk<}Hx&~h6{%HEx2Mmao&f*=|NjF3pw%(Mm=XX0F0KnD'
    ),
    'solutions/I009/002_small_small_02.json': (
        'c-rk*Nsrvd6}}tLe-L<<Mzt52TaE@2#0THh0#Pi!>M5H|Qd~wO89vy)*nk}b&{Z&O>yS%;AZH`UpNW>Ak;f*xN%lJNDjOOJGt#S%uix^$r8pnmdgu1-z~^;i'
        'atpCfgFoC3>Xpf|n6Ti^`V`Naw(bu8^4|OJ{`rr88stUt0ocZ0L40Mh77(B=6w!nUA&CwZ{^@~Nrt&7qpwsbDCqdcu_;38*{Y8)yvIy>UKlvhffT!ew+?fO9'
        '0MI>v?g8ikP(9%8z6v%V#4#0mZbYY|2YfsLgC{e~hi7(m4Jr<a)mlt;#d0Iw`MAgXf!er9dK<T=yMd(pf!tNWjzie-bZj7e9?e4#F+k*Th@5Bb5Jb&0e+Z)I'
        'K{@3#*-!qi)AYR4?7Y+bywl>m)AGF2CqhTghmPFbTzx*e>O7^yd5=b0Hi(apbOZIftOEK=RRMWh1;6Dg;B%ASm@1&>tAM^iv*2wN{NO5}Z$K4@d8*!SL_b><'
        '(DPM5&sPC`I}3h_D%iOyT%Eltkc&t~A!9Pq5oM<rD#S{uR7e?Rnw=gyh-H%Uh_H~6?u(r+P{iX6kq}9BB%|(YaHadv`x8`c-uM;7HP|9g>)v%5h7vypKY)cq'
        'Xs&zg%9rudl#>Vsb&*{`6|bN%scFpQ>S+sb&RY+86L)u8UpL;?v)JWD{sgKbwgno2CnBVyLo1)hCfOK-HV`g})M|n-*8_r*3l=f4lc>C1LFKK<;zy>+eZK6V'
        '_aAJI`wMqmfxQI#;ruN1W|<dji{tu3UzU)@X$x^v#7Ubjp_!p8^C;e4-`S4-+^k^lR^LZ%>-hE=%t75$@s%$+=>=m%2t@>@op8$GF5S2vB=~4L07pIt9;3Y#'
        'PSOljRa7X=+br9>F33El%oq72X{D)a=-y5=RSTn0t1^QIVpmjXa*DB7;rDC@*1&ZP4_l9lp?k|wR>jp?mor(tMZt9mwpq(ZB1~UhM0(6{=5sKe+0o=0|FAV_'
        'g@)VC$x*z794eE|g>|te&<-)y3IBCXNQ;$0f^Vrusho4bbeU`(m(Y`>zLBxL)|tAw3p-XcMTQ1rvbsm$E|C)&!4m8GD4?r7<XN^M&`GX3<1-}9+Sx7V$@H|X'
        'U|xW2UbkggR6SEhIX0ThV*UCI>lS(0Hl5;a#Ol~!RrFz~g9-m9K^^FfcE{NKCgk@ys*CGO!=&myAq**mhDF>Z+^G~awwP3da*2c_WWw-BM9vCjNrb&yC>bWy'
        '2qqw;Tu2*CD`Qj(%!NF(DUr%4n{uNmiA-pmAR#19QmR6Ol2k#;NrGKl(TGdqh<46tHtir?@0}Q&M%-EnRw<D%Znb4nuvCeVnGl>7A_5MaI~g&>6PrX*q2b_|'
        '4vk`TtGR+J5056AQ5QruHHwQwu!LBnt-wQOj8v2pa70>wPzmP1rJAE7+B&PWMq3CEMslYx>Kz&V@?W36{`>R)e*gT{H=isPumAJ6*WZ5m>aYKN@!e;O#fyJG'
        'eeuOtufF*F<+Fb*7Vi<kqQ#;#B~*(Ak#Qe}i}LYL8G;{S(u8Vbj~&dj!hx2KKxm1BL@~x)lt4<E&`c>qG*1C}pcA7F0b&ID0wLE_Yn*U8*ePHfx@9xtfaO|}'
        'G>SB4g+{nmFish8V?*g6MG`5AI|P$X&=iA{XsxAmIux9Ql%x~Vc3VN_SH79-23(PC-8PpMm~=MsawJVr;*<W#+UpnxhRIF#7+Ylw*I?VBT}<bO!;utsC1P=2'
        'RAvcrPruHaX%6nqYPg49d{Cpl1D&()H3!ETWTr&vY~!I!b@kirR9sO^#Rj}=t0M9Jyc@gq{S8T`SD?*I3`!3c9{IWpU)Op27x(BD&d*glw9M%OI&2DEZA_xM'
        'squBp_Ev>q4(!kH;pmX-!_m#=`2fDrR3EU1X8Y-hbz;b#9JMC~?xC@}d!0SD1-!Y&9^V(XNj<kU+{n3u8^p0a;-IC+R)*pD+-5P^?QgnY43C`LGA5YaU1K;p'
        'vT<ze`G5D0{n(7Z$vgTxybT?4>`<3QGj_mN-#>l%^|O2L5)$1Tc#D<jS9rG}gs!{b#qvq8b7g%nT|g!TS(&oL>rjk6)H}cJ66<y8);sw3e+I+MH2'
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-oWi=HS>l=V2Dp|AL~-+{B!C0|P_7tm6DUhAA`dW=R_gw7%!AZQpP`Z(^E>vgZ0pGag)uVYw7za%Bl`<@Z|;F8%%ZZsz0JEnA=6?tLaLYxe%|#}A)het7%y'
        'W9g2))$;S=_Sx^_-EN*)ZoEgP&SqYn>^-@6@7kwNdDnjT=kj~}zaM`2`tie`*MDk%&9W=|ul;$`CB3PoVKbLc-L&S+bg%iLbu;gVOkY~0se9X8_w=b<pW4sm'
        'XDz;D&p-WCZ}iWky?N`_cYn2uwXdGHEh2yR>)#oF-@mMzU$u9BnQimB<s5JBi!yGIY4p6{-g%(p=rl_o<qbtUlNiF345B3)Ezc+!#Lqlpc}97I)visft9zs}'
        't7D3juQ*&PbK_N5s{$fYKm^BPwh3WV0+~IuTP>R!wj}ZJm>!tPwm^Nc8pB&jQ$~;8b0xxWX2#8I`1sP5wd)y&j)aDmV1z+Hi1LPn1sR<Oni?00HLhhn^=3(E'
        'KZs+>#Ld=a=ElqNx<|_4)+7njhApbbSqz!o1|Y%+NO&h+VQ5b_e8$0aNi02K1>@9AhAN{hrVH}|g&D4FI0CXRb|!=DTLDoGHIPj{Ae$mO514$j%LZE|^Gq<}'
        '1Mkr+7BL=?Y><jIKnrH5gM5<?BDjHGx;8bCd5%<^gsH=V9fm+l@6J@_@OVA7aUq+@GR6n-`F_3(H#U3uG6XD6TQ)o4{Hv*)8jC%bFf9ccIweX8Xk$qCfu?+o'
        'tI8W5NPDdX*^&hmXbh?bDVQc<DxhPW_2jK%{-G6$49j|?xDr}{VR*X-M9cvZTE#4knbFA!53Xd)&19(91h&u*WFhxu-wo-tHjM5j*X~veZ;Y#+#<^5S^L2WH'
        'd2xQ^rYo99r-{VA4HG|oYqE*w^Yc@lcn3xD9-WuveX{87we$1){~mwtU(d+E@c%zE!<XJQyb&@C3;+UpP4N'
    ),
    'solutions/I010/003_small_small_03.json': (
        'c-rk+%Z}Vc7v3ZB4w2VkQungiu|xvFf?YbY%2mfb2Dfc|nM{IM{68Cz03oqOh|7Wv5@L-IFGDVm!ExK&zD##}5Cj6uD9R*tzBxYUJ6BiFdoR9l>z0>fRc$g0'
        'VdA`(Z+X?mq-jXFcY7;ES>05v;EgxmdiC{JUhB{E=xwldaslCmNgF_bf2IN+D8X0|P{FC}fET7rOq4>a<GuC-&n}05<Nxliyo`vIcf0-0R^C07zC_N*?I}X`'
        '2!0endxYu`^a?=t0J5mUKZ+nzGw>mu{QVy1J)Ah#L+9r7nhqV)?J=1j>%+%tr(|ZugR2zp2o#;=d+FRW+R4X{n$yFML)es`Ll8bS<Pc<+4)QoePNRJYqI!rv'
        '4$;$qAA<PPtU1LCS>}Z<^TL*S;mf>;t5q=PMK1HAmU%hBE?H(*EITciou<p?>g$KmU-oFQWrukGNTYb(%8lNX+cPXTa#L>4u-xeJa^us0-%Pi^v)t%%xzU?)'
        '`zKE~HYNF{+@AAt`^%;q{nwQneGbZvPoH;FZqKaT=*@Kd4^Fq)?a9UB?Fl&xBvYL8AfW8@n;$}j6hdeo5OI2IMJV+-VU#K2pPsnn%+~>vgb80z%})0V1WTfc'
        '<eC!%6GD53+i#uMUfE=IvVpJyn`f@-2x3HVG>8!Hv-YdA-`gZbxHiRzXRpfB3n;@4)W(_GjBfjE4so2=1hP78uM?B1PHZ({ILot#Q0Ae{(Fl|%O$UcINfw%D'
        'XAq;rCxIeJeEX$GICI(KC;|~N3u@MEpiHbu!~3Spl5E{V@7~*qyPM9i1bYtlovF+vW}W3*yTj_8q$t3Ju7R-5!>Dm<s3+*s+z<EnrfjA^GaI;ao!arYcYpsg'
        '7>TMb!;2)Jq_h_y&|N)Fkm3E|D6~+Pd5Nc4lcu{{*)+j0C3!XqRAH(L+DqWNY+x{9Q>0Ks80RG#=+N^G{+-TXHC%@9Zj+#5XfKnCGQZgBicMPWQE*v+t+(ex'
        '@W(gAl&c}2X_A3y?WSy$-|sfYm1w$c-5ieBkU?qE>0y;`(`J?k+W`OFM!0-qFtPW^Mx{TEx@n_XKPaF}i|Tsjc4{a3W=_oPsPhy}#*npAc!|hSGQk=v`Y52S'
        'H_Wzlmqw#Rj7^eaqHLYpXZ1wdlrSx^CaapF$jdG}hI4Ev=lS-N39L-a#ini*?-{B>gO$*EU3sINACcInFj^U6lN%*`lA*e=IyX$J_6gQ#ZItsPjVCtZ%tV9|'
        'ty~m9Oq3BWqJn^mv7y<(Nh5(#t0SkJRXot%xEcnvz+#{K))A><WgRz~lEC;T7Q}}rmXs>r;E7Y<IEk>UDH?ETVxr?X)@<A(+8#S-_FcfOm0*<;5#v@{CIxd!'
        '_{{haYas&Qz<DeK99EHy0;!m05Hsx?#pqsh2^R_6A8AHi5Ljmv7m;8QL29f(Au~oQ$_erzEr72CLpGe|=!mwlRa&DhyN{2yad0r`9WwawkN<!A-M7E~^zD<c'
        '{<m5^{pGW#Uw{1M(;psv^TBHM=;zNLee}tbk3M|-#rLb#n?$f+wJJ;j<!VJ_*wJuSJoqyy_yZ=5Qf=s~y?Iu|pk++Jw<Ly0F~;K{0!Nw9OesS&cYt}IBclxg'
        'Vg&jEKG#%h7BKD2$`yxeQBQKfaxIC&Nr+LQfsYl=DFbe-FJo|+L`pJAnT!Q>NKT}+mNM49;KZlI*&zq|1)yt>lSlkfC-!yG>Q9qRQjgXQuE@SM)aNA_H<_Cm'
        '=4D>sPbLqy#D+MBOlHyt*nLB|1l#oeXFQH#oOEGZg%-z9Y1R;S8Qyv`4)dK!o9LitZ&#@AKr`;z*}*9ZsVVSuvOG~1P(?*s&O&lO*mY@d-IRHhbYpZF0C#tJ'
        'IDWa?jasirz{35cYUyixdH1m^dWB<o)AT)fyz%zyMq7R(Hg|1g%h{EEqaQ6-SA$-3$n{=yy)~f+Uu#+Dv4>WMg&}xqa-W>vC#LwJSw4SNKek*v&*mOqL-v7P'
        'T1Kwt-oeG>=z4O{)?=GUFJ4+$Mz0Bn*One|a(NkH<||AuI<m;@p8k8+nX60;zk6}?w=Q<!&#)_<=k?I_p8WLr<1fFs^D3@2clu1l>Pt5GQiLys+s=2ke(25K'
        'i|>v1no&Y*Oi|!_RET{uiIaV2*luAjzJPyz1B$%$!T'
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-oWi=HPH&_%Ms<e?d`ZZemWnfq|i3R&jnF!<?CC^MoA*THbr?VZK%D@Yi_%9<I&+0ZRo(K7~aLr*<c+D8IS8W_4GvQuVLfA49HgS^ICR&7HcxCBGkjzPtVD'
        '+uiY}m;dfB?>~JzyzFb%&i#Lj%72ts*8G20wR3yX-k85XrLUhpTU7D;;kVD<?ceX;X8x_@>-sC(mwt_ywZLTC(mI{o)j{^_&*Y}she=gr+^m1Wu(UKf%UZs4'
        '>;1BzpP&D3d~oR3zQ}y>>-}e|?Bn<UQYqfNFFxk|Hq8ui^C!!<{V2@qZr+@C&i{P)^6hn11_t*H-$+g4(J3p5J<P>?dUCklK`rLrvrls+^fq3dyJKzQ+{Ues'
        'wPg>mF~7E+8FN^TS=ze%@Gm=~qv;&ay3RW=DT&N)WO325W9IBw^kYrTKDEVQ_Oc&5Dhj(E8Bb`CIQ5i6NFX>+I6~PMM8tLq3n(}T3a1zc-;@+k=w75|wK-iV'
        ';s0&(&4vb>^3&22QtqEQcwo|Q(;_1vUo08O*Ex6K#J<R;#)-9?RhX53r)hSb7gz(bN5l7{q=&;xkV8%d)UfTdoVF5Z@q$?(i(i36voxkFdpP*I`X=;7iI_H;'
        'W`#a#Vae#4r7(M|wzV@8kE`zo=G}Ia8*FweFWGmq2V{dK$OdjUw}1C?P6DmH$pzxC=IMDedo9R;+dyu)+4jhoWp>y3KSgtPY1(l!6dz4jV6+7V#g~v8HlYjM'
        'AP2;Wg80i~`V<)VYG*Z_-pKFjo6@`T2q%Yu577U`J2n|B9N=*EEl7JjljTU~{iXXXL3TY`0kUf`$gVz+U6yPh!5JXI%Mubd&6gVkWzGfEv?T!j`sHjS$ksEf'
        'fZk3p1G!?ew%zInXWBpxuoRuY(6e=Bk@cd$)}4#grII5xnig43TPmb!Ft=2@Yf0O;u&H|;MQ1J2wAs#mzs+Y}@vVf6Hw!MSIVY>n&Ex5nE!|~oQg-d-!3#GM'
        'm#aG`FP|GHA!YsU%c%<|>|Wgy*)Qp_xBO^+UxxF?XoXuLf7&()Ec?Nmsu=T8`jk`4Bl9V(9!K*vxC5u$7D`oIwMcW9?qbbZPVFVCkpZm>GrEH0gKtU)Df(U%'
        'nS1-@nIDW#Gp=RKv|N7NQgxfi?d4OVyk1(aofBN-ee$lKUG0*i2i?rhX{LI2-qq>1TO2hdaL;<X;Jf$FhJ6fN8+~?O*@GEBFQ2`9T6{kv1H=FS%na!|AFuvX'
        'XJ7yTNTJTw'
    ),
}

def _define_accessibility_check():
    global np, json, csr_matrix, math, label, check_canonical
    """Evaluate the accessibility design equations on a complete canonical point."""
    import json
    import math
    import numpy as np
    from scipy.sparse import csr_matrix


    def label(value):
        return json.dumps(value, ensure_ascii=False, separators=(',', ':'))


    def check_canonical(data, candidate, tolerance=1e-5):
        sets = data['sets']
        edges, upgrade, nodes, ods = ([label(k) for k in sets[field]] for field in ['E', 'E_h', 'N_h', 'S'])
        ei = {edge:i for i,edge in enumerate(edges)}
        ui = {edge:i for i,edge in enumerate(upgrade)}
        values = candidate['variables']
        def ordered(row, keys):
            if set(row) != set(keys):
                raise ValueError('Candidate coordinates differ from instance index set')
            vector = np.asarray([row[k] for k in keys], dtype=float)
            if not np.all(np.isfinite(vector)):
                raise ValueError('Nonfinite decision')
            return vector
        try:
            x = ordered(values['x'], upgrade)
            z = ordered(values['z'], nodes)
            v = ordered(values['v'], ods)
            if set(values['y']) != set(ods):
                raise ValueError('Missing or extra OD rows')
            y = np.vstack([ordered(values['y'][key], edges) for key in ods])
            travel = y @ np.asarray([data['t'][e] for e in edges])
            flow = csr_matrix(data['A']) @ y.T
            residual = np.asarray([data['e'][od] for od in ods]).T - flow
            worst = max(0., np.max(abs(residual)), np.max(-y), np.max(y-1), np.max(-v),
                        np.max(-x), np.max(x-1), np.max(abs(x-np.rint(x))),
                        np.max(-z), np.max(z-1), np.max(abs(z-np.rint(z))),
                        x @ [data['c'][e] for e in upgrade] - data['B_edge'],
                        z @ [data['b'][n] for n in sets['N_h']] - data['B_node'],
                        np.max(y[:,[ei[e] for e in upgrade]]-x),
                        np.max(v+data['beta_1']*travel-1),
                        np.max(v+data['beta_2']*travel-1-(data['beta_2']-data['beta_1'])*data['T_1']))
            incidence_rows = 0
            for i,n in enumerate(sets['N_h']):
                incoming = [label(e) for e in sets['E_h_minus'][n]]
                incident = set(incoming+[label(e) for e in sets['E_h_plus'][n]])
                for edge in incoming:
                    for other in incident:
                        worst = max(worst,np.max(y[:,ei[edge]]-x[ui[other]]-z[i]))
                        incidence_rows += 1
            q=np.asarray([data['q'][od] for od in ods])
            objective=float(q@v)
            if candidate.get('objective_value') is not None:
                given=float(candidate['objective_value'])
                if not math.isfinite(given):raise ValueError('Nonfinite objective')
                worst=max(worst,abs(given-objective))
            return dict(passed=bool(worst<=tolerance),max_violation=float(worst),objective_recomputed=objective,
                        variables_checked=len(x)+len(z)+len(v)+y.size,
                        constraints_checked=2+len(ods)*(len(sets['R'])+len(upgrade)+2+incidence_rows))
        except (KeyError,TypeError,ValueError,IndexError) as exc:
            return dict(passed=False,error=str(exc))


def _define_ring_access_design():
    global math,json,choose_design
    """Exact projected design master for the directed +1/+2 access-network generator."""
    import json
    import math


    def choose_design(data,seconds):
        import gurobipy as gp
        from gurobipy import GRB
        s=data['sets'];nodes=s['N'];n=len(nodes);key=lambda v:json.dumps(v,separators=(',',':'),ensure_ascii=False)
        base=[[node,nodes[(i+1)%n]] for i,node in enumerate(nodes)];skip=[[node,nodes[(i+2)%n]] for i,node in enumerate(nodes)]
        ods=[[node,nodes[(i+3)%n]] for i,node in enumerate(nodes)];t=data['t']
        if s['E']!=base+skip or s['E_h']!=skip or s['S']!=ods or s['N_h']!=nodes or s['R']!=nodes:return None
        if any(s['E_h_plus'][node]!=[skip[i]] or s['E_h_minus'][node]!=[skip[(i-2)%n]] for i,node in enumerate(nodes)):return None
        import numpy as np
        incidence=np.asarray(data['A']);demand=np.asarray([data['e'][key(od)] for od in ods]);idx=np.arange(n);full=np.arange(2*n)
        if incidence.shape!=(n,2*n) or np.count_nonzero(incidence)!=4*n or not np.all(incidence[full%n,full]==1) or not np.all(incidence[(full%n+1+(full>=n))%n,full]==-1):return None
        if demand.shape!=(n,n) or np.count_nonzero(demand)!=2*n or not np.all(demand[idx,idx]==1) or not np.all(demand[idx,(idx+3)%n]==-1):return None
        if any(data['q'][key(od)]<=0 for od in ods) or min(data['beta_1'],data['beta_2'])<=0:return None
        low=min(t.values());fastest_wrapped=math.ceil((n+3)/2)*low
        if low<=0 or fastest_wrapped<=max(sum(t[key(base[(i+j)%n])] for j in range(3)) for i in range(n)):return None
        def access(length):return min(1-data['beta_1']*length,1+(data['beta_2']-data['beta_1'])*data['T_1']-data['beta_2']*length)
        with gp.Env(empty=True) as env:
            env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
            with gp.Model('access_upgrade_projection',env=env) as m:
                m.Params.TimeLimit=seconds;m.Params.MIPGap=0
                x=m.addVars(n,vtype=GRB.BINARY);z=m.addVars(n,vtype=GRB.BINARY);enabled=m.addVars(n,ub=1);either=m.addVars(n,ub=1)
                m.addConstr(gp.quicksum(data['c'][key(skip[i])]*x[i] for i in range(n))<=data['B_edge']);m.addConstr(gp.quicksum(data['b'][nodes[i]]*z[i] for i in range(n))<=data['B_node'])
                value=gp.LinExpr();routes=[]
                for i,od in enumerate(ods):
                    j=(i+1)%n;k=(i+2)%n
                    m.addConstr(enabled[i]<=x[i]);m.addConstr(enabled[i]<=x[k]+z[k]);m.addConstr(either[i]<=enabled[i]+enabled[j])
                    paths=[[base[i],base[j],base[k]],[skip[i],base[k]],[base[i],skip[j]]];benefits=[access(sum(t[key(e)] for e in path)) for path in paths];baseline=benefits[0]
                    if baseline<0:return None
                    first=max(0,benefits[1]-baseline);second=max(0,benefits[2]-baseline);both=min(first,second)
                    value+=data['q'][key(od)]*(baseline+(first-both)*enabled[i]+(second-both)*enabled[j]+both*either[i]);routes.append((paths,benefits))
                m.setObjective(value,GRB.MAXIMIZE);m.optimize()
                if not m.SolCount:return None
                xs=[x[i].X>.5 for i in range(n)];zs=[z[i].X>.5 for i in range(n)];admit=[xs[i] and (xs[(i+2)%n] or zs[(i+2)%n]) for i in range(n)]
                result=dict(purchased_edges=[e for e,b in zip(skip,xs) if b],purchased_nodes=[v for v,b in zip(nodes,zs) if b],accessibility={},routes={})
                for i,(paths,benefits) in enumerate(routes):
                    choice=max((j for j,b in enumerate([True,admit[i],admit[(i+1)%n]]) if b),key=lambda j:benefits[j]);name=key(ods[i]);result['routes'][name]=paths[choice];result['accessibility'][name]=benefits[choice]
                actual=sum(data['q'][od]*v for od,v in result['accessibility'].items());assert abs(actual-m.ObjVal)<=1e-5
                return result,dict(projected_bound=m.ObjBound,projected_objective=m.ObjVal,status=m.Status,seconds=m.Runtime,global_proof=m.Status==GRB.OPTIMAL and abs(m.ObjBound-actual)<1e-5)


_COMPONENTS = {
    'solver_code/ring_access_design.py':_define_ring_access_design,
    'solver_code/accessibility_check.py': _define_accessibility_check,
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/constraint_validation.py': _define_solver_code_constraint_validation,
    'solver_code/solver.py': _define_solver_code_solver,
}

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
