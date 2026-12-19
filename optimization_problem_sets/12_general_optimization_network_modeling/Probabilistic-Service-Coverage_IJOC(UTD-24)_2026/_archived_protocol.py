#!/usr/bin/env python3
"""P0432: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0432'
_SOURCE_MANIFEST = {'id': 'P0432', 'solver': 'solver_code/solver.py'}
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
        # A worker may already belong to a scheduler's process-tree commit limit.
        # Account for its actual ceiling before allowing native solver allocations.
        class BasicJob(ctypes.Structure):
            _fields_=[('process_time',ctypes.c_longlong),('job_time',ctypes.c_longlong),('flags',wintypes.DWORD),
                      ('min_ws',ctypes.c_size_t),('max_ws',ctypes.c_size_t),('processes',wintypes.DWORD),
                      ('affinity',ctypes.c_size_t),('priority',wintypes.DWORD),('scheduling',wintypes.DWORD)]
        class ExtendedJob(ctypes.Structure):
            _fields_=[('basic',BasicJob),('io',ctypes.c_ulonglong*6),('process_limit',ctypes.c_size_t),
                      ('job_limit',ctypes.c_size_t),('process_peak',ctypes.c_size_t),('job_peak',ctypes.c_size_t)]
        job=ExtendedJob()
        if ctypes.windll.kernel32.QueryInformationJobObject(None,9,ctypes.byref(job),ctypes.sizeof(job),None):
            if job.basic.flags&0x200:
                class JobUsage(ctypes.Structure):
                    _fields_=[('current',ctypes.c_ulonglong),('peak',ctypes.c_ulonglong)]
                usage=JobUsage()
                committed=job.job_peak
                if ctypes.windll.kernel32.QueryInformationJobObject(None,28,ctypes.byref(usage),ctypes.sizeof(usage),None):
                    committed=usage.current
                available=min(available,max(0,job.job_limit-committed))
            if job.basic.flags&0x100:available=min(available,max(0,job.process_limit-job.process_peak))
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
    accepted=[None]
    def callback(native, where):
        if where!=GRB.Callback.MIPSOL:return
        objective=native.cbGet(GRB.Callback.MIPSOL_OBJ)
        if objective*sense>=best[0]:return
        values=native.cbGetSolution(indexes)
        with temp.open('wb') as stream:
            np.savez(stream,objective=objective,bound_at_checkpoint=native.cbGet(GRB.Callback.MIPSOL_OBJBND),native_seconds=native.cbGet(GRB.Callback.RUNTIME),values=values)
        temp.replace(target)
        best[0]=objective*sense
        accepted[0]=(values,float(objective),float(native.cbGet(GRB.Callback.MIPSOL_OBJBND)))
    from gurobipy import GurobiError
    try:
        model.optimize(callback)
    except GurobiError as error:
        if error.errno==GRB.Error.OUT_OF_MEMORY and accepted[0] is not None:
            return (*accepted[0],None,error.errno)
        raise
    if model.Status==GRB.MEM_LIMIT and not model.SolCount and accepted[0] is not None:
        return (*accepted[0],int(model.Status),None)
    return None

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

    __doc__ = """Size = number of demand components. Supply a chance constraint with positive and negative scenarios."""
    def make_sparse_cover(rng,m):
        from math import fsum
        actions=2*m;s=3*m;indices=list(range(m));rng.shuffle(indices);covered=set(indices[:-2]);pool=sorted(covered)
        a=[]
        for i in range(m):
            support=[rng.randrange(m//2)] if i in covered else []
            support+=rng.sample(range(m//2,actions),3);a.append(sorted(support))
        xi=[];z=[]
        for t in range(s):
            support=rng.sample(pool,rng.randint(1,min(3,len(covered))))
            if t%5==0:support.append(indices[-1-t%2])
            xi.append(sorted(support));z.append(int(all(i in covered for i in support)))
        v=[int(i in covered) for i in range(m)];x=[int(j<m//2) for j in range(actions)];eps=1-sum(z)/s
        data=dict(n=actions,m=m,s=s,action_indices_by_component=a,required_components_by_scenario=xi,
                  c=[rng.randint(2,18) for _ in x],epsilon=eps,p=[1/s]*s)
        return data,dict(x=x,v=v,z=z),dict(witness_feasible=all(sum(x[j] for j in row)>=req for row,req in zip(a,v)) and 0<eps<1,perturbation_rejected=(sum(z)-1)/s<1-eps-1e-8,test='Dropping a satisfied scenario violates the prescribed chance requirement.')


    def solve_generated(data,solver):
        import chance_cover_check as check
        if 'action_indices_by_component' not in data:
            import json,sys,tempfile
            from pathlib import Path
            with tempfile.TemporaryDirectory() as work:
                inp=Path(work)/'instance.json';out=Path(work)/'solution.json';inp.write_text(json.dumps(data),encoding='utf8')
                _inline_subprocess_run([sys.executable,str(solver),'--instance',str(inp),'--output',str(out),'--time-limit',str(_case_seconds_left())],check=True)
                return json.loads(out.read_bytes())
        from gurobipy import GRB
        import gurobipy as gp
        import numpy as np
        from scipy import sparse
        incidence,original,groups,probability,lift=check.sparse_inputs(data)
        n,m=data['n'],data['m'];g=len(groups);ns=[];flat=[]
        for row in incidence:ns.append(len(row));flat.extend(row)
        actions=sparse.csr_matrix((np.ones(len(flat)),flat,np.r_[0,np.cumsum(ns)]),shape=(m,n));del flat
        endpoints=np.fromiter((i for grp in groups for i in grp),dtype=np.int32);lengths=np.array([len(grp) for grp in groups],dtype=np.int32);gi=np.repeat(np.arange(g),lengths);ids=np.arange(len(endpoints))
        cv=sparse.csr_matrix((np.ones(len(ids)),(ids,endpoints)),shape=(len(ids),m))
        link=sparse.csr_matrix((-np.ones(len(ids)),(ids,gi)),shape=(len(ids),g))
        matrix=sparse.bmat([[actions,-sparse.eye(m),None],[None,cv,link],[sparse.csr_matrix((1,n)),None,sparse.csr_matrix(probability.reshape(1,-1))]],format='csc')
        rhs=np.zeros(matrix.shape[0]);rhs[-1]=1-data['epsilon'];k=n+m+g
        start_x=np.r_[np.ones(m//2),np.zeros(n-m//2)];start_v=np.asarray(actions@start_x>0,dtype=float);start_z=np.array([float(all(start_v[i] for i in row)) for row in groups]);starts=np.r_[start_x,start_v,start_z]
        from chance_cover_start import cover_actions,lower_cost
        paired=data.get('district_service_catalogue',{}).get('encoding')=='paired_sites_v1'
        if paired:
            import service_market
            better,bound=service_market.certified_plan(data)
        else:
            better=cover_actions(data)
            bound=lower_cost(data)
        if better is not None:
            xx=np.array(better['x']);vv=np.array(better['v'])
            zz=np.array([all(vv[i] for i in row) for row in groups],dtype=np.uint8)
            if np.dot(xx,data['c'])<np.dot(start_x,data['c']) and float(zz@probability)+1e-12>=1-data['epsilon']:
                starts=np.r_[xx,vv,zz]
            del better,xx,vv,zz
        lower=np.zeros(k);lower[n+m:]=lengths==0
        with gp.Env(empty=True)as env:
            env.setParam('Threads',1);env.setParam('SoftMemLimit',_solver_memory_gb());env.setParam('TimeLimit',_case_seconds_left());env.start()
            with gp.loadModel(env=env,numvars=k,numconstrs=len(rhs),modelsense=GRB.MINIMIZE,obj=np.r_[data['c'],np.zeros(m+g)],lb=lower,
                              vtype=np.full(k,b'B',dtype='S1'),sense=np.full(len(rhs),b'>',dtype='S1'),rhs=rhs,
                              constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix
                values=gp.MVar.fromlist(model.getVars());values.Start=starts;model.Params.MIPGap=0
                if paired:model.Params.BestObjStop=float(bound)
                model.Params.TimeLimit=max(.001,_case_seconds_left()-min(40.,max(8.,k/90000)))
                model.update()
                source_count=len(lift);row_count=model.NumConstrs;variable_count=model.NumVars
                assert (variable_count,row_count)==(k,len(rhs))
                del actions,cv,link,endpoints,lengths,gi,ids,incidence,original,groups,starts,start_x,start_v,start_z,lower,lift
                import time
                start_time=time.monotonic()
                soft_limit=model.Params.SoftMemLimit;search_limit=model.Params.TimeLimit
                recovered=_save_native_incumbents(model,values)
                if recovered is None:
                    if not model.SolCount:raise RuntimeError('No complete chance-constrained service decision, native status '+str(model.Status))
                    point=values.X;obj=float(model.ObjVal);raw_bound=float(model.ObjBound);native_status=int(model.Status);native_gap=float(model.MIPGap);elapsed=float(model.Runtime)
                    result_status='optimal' if model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal'
                else:
                    point,obj,raw_bound,native_status,native_error=recovered
                    result_status='feasible_native_memory_limit';native_gap=None;elapsed=time.monotonic()-start_time
                raw_bound=raw_bound if np.isfinite(raw_bound) and abs(raw_bound)<1e90 else None
        if np.max(abs(point-np.rint(point)))>1e-5:raise ValueError('Non-integral native service decision')
        point=np.rint(point).astype(np.uint8);z=dict(x=point[:n].tolist(),v=point[n:n+m].tolist(),z_groups=point[n+m:].tolist(),group_order='first_appearance_in_input')
        out=dict(status=result_status,variables=z,objective_value=obj,runtime_seconds=elapsed,best_bound=raw_bound,mip_gap=native_gap,
            solver_metadata=dict(raw_status=native_status,native_error_code=native_error if recovered is not None else None,
                incumbent_from_current_native_callback=recovered is not None,soft_memory_gb=soft_limit,native_search_cap=search_limit,
                actual_counts=dict(variables=variable_count,constraints=row_count),original_scenarios=source_count,distinct_patterns=g))
        if bound is not None:
            raw=out['best_bound']
            out['solver_metadata'].update(native_best_bound=raw,native_mip_gap=out['mip_gap'])
            out['best_bound']=max(raw if raw is not None else 0,bound)
            out['mip_gap']=abs(out['objective_value']-out['best_bound'])/max(1e-12,abs(out['objective_value']))
            out['component_cost_certificate']=dict(lower_bound=bound,units='rounded-down integer millionths',
                proof='Every action covers at most its cost in component prices. Split each component price over all scenarios requiring it. The required number of satisfied scenarios costs at least the sum of the cheapest such scenario prices.')
        if paired:
            out['component_cost_certificate']=dict(lower_bound=bound,proof='Each selected action covers two sites. Each covered site accounts for one singleton event and at most half a paired event. An action can cover at most three events and costs at least two. The returned integer design attains this lower bound.')
            if abs(out['objective_value']-bound)<1e-8:out['status']='optimal'
        out['validation']=check.check_canonical(data,out)
        if not out['validation']['passed']:raise ValueError(str(out['validation']))
        return out

    def construct(rng,n):
        if n>=200:return make_sparse_cover(rng,n)
        if n < 5:
            raise ValueError("at least five components required")
        actions=2*n
        count=3*n
        x=[int(i<n//2) for i in range(actions)]
        indices=list(range(n))
        rng.shuffle(indices)
        covered=set(indices[:-2])
        A=[]
        for i in range(n):
            row=[0]*actions
            if i in covered:
                row[rng.randrange(n//2)]=1
            for j in rng.sample(range(n//2,actions),3):
                row[j]=1
            A.append(row)
        xi=[]
        for j in range(count):
            pick=rng.sample(sorted(covered),rng.randint(1,min(3,len(covered))))
            if j%5==0:
                pick.append(indices[-1-j%2])
            xi.append([int(i in pick) for i in range(n)])
        v=[int(i in covered) for i in range(n)]
        z=[int(all(not need or v[i] for i,need in enumerate(scenario))) for scenario in xi]
        eps=1-sum(z)/count
        data=dict(n=actions,m=n,s=count,A=A,c=[rng.randint(2,18) for _ in x],epsilon=eps,xi=xi,p=[1/count]*count)
        return data,dict(x=x,v=v,z=z),dict(witness_feasible=all(sum(a*b for a,b in zip(row,x))>=req for row,req in zip(A,v)) and 0<eps<1,perturbation_rejected=(sum(z)-1)/count<1-eps-1e-8,test="drop one satisfied scenario indicator: the chance constraint fails while all covering and linking rows remain satisfied")

    if __name__=="__main__":
        entry(__file__,construct,dict(small=6,medium=16,large=190000))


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
        parser.add_argument('--paired-service-districts',action='store_true',help='Generate connected cross-district service offers under one risk budget')
        parser.add_argument('--exact-out',action='store_true',help='Write one case directly in the specified output directory')
        args = parser.parse_args()
        if args.size is not None and not args.tier:
            parser.error("--size requires --tier")
        args.out.mkdir(parents=True, exist_ok=True)
        for index, tier in enumerate((args.tier,) if args.tier else TIERS, 1):
            _begin_case_budget(args.time_limit)
            n = args.size if args.size is not None else sizes[tier]
            seed = args.seed if args.tier else args.seed + index
            case_id = f"{tier}-{seed}"
            if args.paired_service_districts:
                import service_market
                data,witness,audit=service_market.market_data(random.Random(seed),n)
            else:
                data,witness,audit=construct(random.Random(seed),n)
            if not audit["witness_feasible"] or not audit["perturbation_rejected"]:
                raise ValueError(f"{case_id}: witness or constraint sensitivity check failed")
            data["metadata"] = dict(instance_id=case_id, size=tier, scale=data.pop("_native_scale", n), seed=seed, generator=pid)
            dest = args.out if args.exact_out else args.out / case_id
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
                verified_feasible = (sol.get("status") in ("feasible_heuristic","time_limit","feasible_not_proven_optimal","feasible_native_memory_limit")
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
    global __doc__, check_cover, math
    __doc__ = """Check the complete original finite-scenario TeX, with exact z lifting."""
    import math

    def check_cover(d, values, objective_value, tolerance=1e-5):
        errors=[];peak=0.;count=0
        def test(group,v):
            nonlocal peak,count
            count+=1
            if not math.isfinite(v):errors.append({"group":group,"violation":"nonfinite"});return
            peak=max(peak,v)
            if v>tolerance:errors.append({"group":group,"violation":v})
        try:
            x=values['x'];v=values['v'];zg=values['z_groups'];groups=values['scenario_groups']
            if len(x)!=d['n'] or len(v)!=d['m'] or len(zg)!=len(groups):raise ValueError('decision dimensions')
            zmap={tuple(g['pattern']):z for g,z in zip(groups,zg)}
            if len(zmap)!=len(groups):raise ValueError('duplicate pattern values')
            for kind,seq in [('x',x),('v',v),('z',zg)]:
                for k,q in enumerate(seq):
                    if not isinstance(q,(int,float)) or not math.isfinite(q):raise ValueError('nonfinite decision')
                    test(kind+'_binary',max(0.,-q,q-1,abs(q-round(q))))
            for row,vk in zip(d['A'],v):test('1_Ax_ge_v',max(0.,vk-math.fsum(a*b for a,b in zip(row,x))))
            mass_terms=[];seen=set();link_count=0
            # Same-pattern links are identical. Check each distinct row exactly once,
            # but derive the mass from every ORIGINAL scenario probability.
            for row in d['xi']:
                key=tuple(row);zi=zmap[key];link_count+=sum(row)
                if key not in seen:
                    for k,bit in enumerate(row):
                        if bit:test('2_original_scenario_link',max(0.,zi-v[k]))
                    seen.add(key)
            if seen!=set(zmap):raise ValueError('extraneous or missing pattern')
            mass=math.fsum(weight*zmap[tuple(row)] for row,weight in zip(d['xi'],d['p']))
            test('3_original_probability',max(0.,1-d['epsilon']-mass))
            objective=math.fsum(a*b for a,b in zip(d['c'],x));test('objective',abs(objective-objective_value))
        except (KeyError,TypeError,ValueError,IndexError,OverflowError) as exc:
            return {"passed":False,"errors":[str(exc)]}
        return {"passed":not errors,"complete_for_selected_tex":True,"checked":count,"max_violation":peak,"errors":errors[:100],"original_scenarios_checked":len(d['xi']),"original_links_covered":link_count,"original_binary_z_domains_covered":len(d['xi']),"probability":mass,"objective_recomputed":objective,"tolerance":tolerance}


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global GRB, OPTIONAL_DIAGNOSTIC_MIN_SECONDS, PROGRAM_START, SHUTDOWN_RESERVE_SECONDS, STATUS_NAMES, __doc__, argparse, base_result, build_model, check_cover
    global checked_optimize, coefficient_statistics, collect_iis, collect_solution_quality, finite_number, gp, incumbent_snapshot, integer_value, json, main
    global math, numerical_warnings_from_statistics, os, parse_arguments, remaining_budget, require_key, safe_model_attr, set_time_limit, solve, status_name
    global sys, time, traceback, validate_instance, write_result
    #!/usr/bin/env python3
    __doc__ = """Standalone Gurobi solver for the deterministic mixed-integer linear reformulation."""

    import argparse
    import json
    import math
    import os
    import sys
    import time
    import traceback

    import gurobipy as gp
    from gurobipy import GRB
    from constraint_validation import checked_optimize
    from selected_model_check import check_cover

    PROGRAM_START = time.monotonic()
    SHUTDOWN_RESERVE_SECONDS = 0.10
    OPTIONAL_DIAGNOSTIC_MIN_SECONDS = 0.05

    STATUS_NAMES = {
        1: "LOADED",
        2: "OPTIMAL",
        3: "INFEASIBLE",
        4: "INF_OR_UNBD",
        5: "UNBOUNDED",
        6: "CUTOFF",
        7: "ITERATION_LIMIT",
        8: "NODE_LIMIT",
        9: "TIME_LIMIT",
        10: "SOLUTION_LIMIT",
        11: "INTERRUPTED",
        12: "NUMERIC",
        13: "SUBOPTIMAL",
        14: "INPROGRESS",
        15: "USER_OBJ_LIMIT",
        16: "WORK_LIMIT",
        17: "MEM_LIMIT",
    }

    def status_name(raw_status):
        if raw_status is None:
            return None
        code = int(raw_status)
        return STATUS_NAMES.get(code, "STATUS_{}".format(code))

    def finite_number(value, path):
        if isinstance(value, bool) or not isinstance(value, (int, float)):
            raise ValueError("{} must be a JSON number".format(path))
        result = float(value)
        if not math.isfinite(result):
            raise ValueError("{} must be finite".format(path))
        return result

    def integer_value(value, path, positive=False):
        if isinstance(value, bool) or not isinstance(value, int):
            raise ValueError("{} must be a JSON integer".format(path))
        if positive and value <= 0:
            raise ValueError("{} must be a positive integer".format(path))
        return value

    def require_key(obj, key, path):
        if not isinstance(obj, dict):
            raise ValueError("{} must be a JSON object".format(path))
        if key not in obj:
            full_path = key if path == "input_data" else "{}.{}".format(path, key)
            raise ValueError("missing required field {}".format(full_path))
        return obj[key]

    def validate_instance(data):
        if not isinstance(data, dict):
            raise ValueError("input_data must be a JSON object")

        # Metadata describes the experiment and is not a mathematical input.
        metadata = data.get("metadata", {})
        instance_id = metadata.get("instance_id") if isinstance(metadata, dict) else None

        n = integer_value(require_key(data, "n", "input_data"), "n", positive=True)
        m = integer_value(require_key(data, "m", "input_data"), "m", positive=True)
        s = integer_value(require_key(data, "s", "input_data"), "s", positive=True)

        A_raw = require_key(data, "A", "input_data")
        if not isinstance(A_raw, list):
            raise ValueError("A must be a two-dimensional JSON array")
        if len(A_raw) != m:
            raise ValueError("A must have exactly m={} rows; found {}".format(m, len(A_raw)))
        A = []
        for k, row in enumerate(A_raw):
            if not isinstance(row, list):
                raise ValueError("A[{}] must be a JSON array".format(k))
            if len(row) != n:
                raise ValueError("A[{}] must have exactly n={} entries; found {}".format(k, n, len(row)))
            A.append([finite_number(value, "A[{}][{}]".format(k, j)) for j, value in enumerate(row)])

        c_raw = require_key(data, "c", "input_data")
        if not isinstance(c_raw, list):
            raise ValueError("c must be a one-dimensional JSON array")
        if len(c_raw) != n:
            raise ValueError("c must have exactly n={} entries; found {}".format(n, len(c_raw)))
        c = [finite_number(value, "c[{}]".format(j)) for j, value in enumerate(c_raw)]

        epsilon = finite_number(require_key(data, "epsilon", "input_data"), "epsilon")
        if not 0.0 <= epsilon < 1.0:
            raise ValueError("epsilon must lie in [0,1), as specified in the fixed model")

        xi_raw = require_key(data, "xi", "input_data")
        if not isinstance(xi_raw, list):
            raise ValueError("xi must be a two-dimensional JSON array")
        if len(xi_raw) != s:
            raise ValueError("xi must have exactly s={} rows; found {}".format(s, len(xi_raw)))
        xi = []
        for i, row in enumerate(xi_raw):
            if not isinstance(row, list):
                raise ValueError("xi[{}] must be a JSON array".format(i))
            if len(row) != m:
                raise ValueError("xi[{}] must have exactly m={} entries; found {}".format(i, m, len(row)))
            validated_row = []
            for k, value in enumerate(row):
                if isinstance(value, bool) or not isinstance(value, (int, float)):
                    raise ValueError("xi[{}][{}] must be binary (0 or 1)".format(i, k))
                numeric = float(value)
                if not math.isfinite(numeric) or numeric not in (0.0, 1.0):
                    raise ValueError("xi[{}][{}] must be binary (0 or 1)".format(i, k))
                validated_row.append(int(numeric))
            xi.append(validated_row)

        p_raw = require_key(data, "p", "input_data")
        if not isinstance(p_raw, list):
            raise ValueError("p must be a one-dimensional JSON array")
        if len(p_raw) != s:
            raise ValueError("p must have exactly s={} entries; found {}".format(s, len(p_raw)))
        p = []
        for i, value in enumerate(p_raw):
            numeric = finite_number(value, "p[{}]".format(i))
            if numeric < 0.0:
                raise ValueError("p[{}] must be nonnegative".format(i))
            p.append(numeric)
        probability_sum = math.fsum(p)
        if not math.isclose(probability_sum, 1.0, rel_tol=1e-12, abs_tol=1e-12):
            raise ValueError("scenario probabilities must sum to 1; computed sum is {!r}".format(probability_sum))

        return {
            "instance_id": instance_id,
            "metadata": metadata,
            "n": n,
            "m": m,
            "s": s,
            "A": A,
            "c": c,
            "epsilon": epsilon,
            "xi": xi,
            "p": p,
            "probability_sum": probability_sum,
        }

    def build_model(instance):
        n = instance["n"]
        m = instance["m"]
        s = instance["s"]
        A = instance["A"]
        c = instance["c"]
        epsilon = instance["epsilon"]
        xi = instance["xi"]
        p = instance["p"]

        # Exact aggregation, not scenario sampling: equal binary requirement rows
        # have identical links to v. Because p>=0, z has no objective coefficient,
        # and its only other role is a probability lower bound, a feasible solution
        # can set all z of an allowed pattern to 1 simultaneously. Thus one binary
        # per pattern with summed probability preserves the feasible (x,v) set.
        groups = {}
        for row, weight in zip(xi, p):
            groups.setdefault(tuple(row), []).append(weight)
        patterns = list(groups)
        probabilities = [math.fsum(groups[row]) for row in patterns]
        counts = [len(groups[row]) for row in patterns]
        original_s = s
        s = len(patterns)
        xi, p = patterns, probabilities

        model = gp.Model("Deterministic_Mixed_Integer_Linear_Reformulation")
        model.ModelSense = GRB.MINIMIZE
        model.Params.Threads = 2
        model.Params.MIPGap = 0
        model._scenario_groups = [dict(pattern=list(row), probability=probability,
                                       original_count=count)
                                  for row, probability, count in zip(patterns, probabilities, counts)]
        model._original_scenario_count = original_s

        x = model.addVars(n, vtype=GRB.BINARY, name="x")
        v = model.addVars(m, vtype=GRB.BINARY, name="v")
        z = model.addVars(s, vtype=GRB.BINARY, name="z_group")
        # The fixed model explicitly permits zero scenarios to be fixed satisfied.
        for i, row in enumerate(patterns):
            if not any(row):
                z[i].LB = 1

        model.setObjective(gp.quicksum(c[j] * x[j] for j in range(n)), GRB.MINIMIZE)

        for k in range(m):
            model.addConstr(
                gp.quicksum(A[k][j] * x[j] for j in range(n)) >= v[k],
                name="covering[{}]".format(k + 1),
            )

        for i in range(s):
            for k in range(m):
                if xi[i][k] == 1:
                    model.addConstr(
                        v[k] >= z[i],
                        name="scenario_link[k={},i={}]".format(k + 1, i + 1),
                    )

        model.addConstr(
            gp.quicksum(p[i] * z[i] for i in range(s)) >= 1.0 - epsilon,
            name="chance_probability_requirement",
        )

        model.update()
        return model, {"x": x, "v": v, "z": z}

    def safe_model_attr(model, name):
        try:
            value = model.getAttr(name)
        except Exception:
            try:
                value = getattr(model, name)
            except Exception:
                return None
        if isinstance(value, bool):
            return bool(value)
        if isinstance(value, int):
            return int(value)
        if isinstance(value, float):
            return float(value) if math.isfinite(value) else None
        return value

    def coefficient_statistics(model):
        attribute_map = {
            "num_variables": "NumVars",
            "num_binary_variables": "NumBinVars",
            "num_integer_variables": "NumIntVars",
            "num_continuous_variables": "NumVars",
            "num_constraints": "NumConstrs",
            "num_nonzeros": "NumNZs",
            "min_constraint_coefficient": "MinCoeff",
            "max_constraint_coefficient": "MaxCoeff",
            "min_objective_coefficient": "MinObjCoeff",
            "max_objective_coefficient": "MaxObjCoeff",
            "min_rhs": "MinRHS",
            "max_rhs": "MaxRHS",
            "min_variable_bound": "MinBound",
            "max_variable_bound": "MaxBound",
        }
        stats = {}
        for output_name, attr_name in attribute_map.items():
            value = safe_model_attr(model, attr_name)
            if value is not None:
                stats[output_name] = value

        num_vars = safe_model_attr(model, "NumVars")
        num_continuous = safe_model_attr(model, "NumVars")
        num_binary = safe_model_attr(model, "NumBinVars")
        num_integer = safe_model_attr(model, "NumIntVars")
        if None not in (num_vars, num_binary, num_integer):
            stats["num_continuous_variables"] = int(num_vars) - int(num_integer)
        elif num_continuous is None:
            stats.pop("num_continuous_variables", None)
        return stats

    def numerical_warnings_from_statistics(stats):
        warnings = []
        ranges = [
            ("constraint coefficients", stats.get("min_constraint_coefficient"), stats.get("max_constraint_coefficient")),
            ("objective coefficients", stats.get("min_objective_coefficient"), stats.get("max_objective_coefficient")),
            ("right-hand sides", stats.get("min_rhs"), stats.get("max_rhs")),
            ("variable bounds", stats.get("min_variable_bound"), stats.get("max_variable_bound")),
        ]
        for label, minimum, maximum in ranges:
            if isinstance(minimum, (int, float)) and isinstance(maximum, (int, float)):
                abs_min = abs(float(minimum))
                abs_max = abs(float(maximum))
                if abs_min > 0.0 and abs_max / abs_min >= 1.0e9:
                    warnings.append("Large {} range: maximum/minimum magnitude is {:.6g}".format(label, abs_max / abs_min))
        return warnings

    def remaining_budget(deadline, reserve=SHUTDOWN_RESERVE_SECONDS):
        return max(0.0, deadline - time.monotonic() - reserve)

    def set_time_limit(model, seconds):
        model.Params.TimeLimit = max(0.0, float(seconds))

    def incumbent_snapshot(model, variables):
        try:
            sol_count = int(model.SolCount)
        except Exception:
            return None
        if sol_count <= 0:
            return None
        try:
            return {
                "objective_value": float(model.ObjVal),
                "variables": {
                    "x": [float(variables["x"][j].X) for j in range(len(variables["x"]))],
                    "v": [float(variables["v"][k].X) for k in range(len(variables["v"]))],
                    "z_groups": [float(variables["z"][i].X) for i in range(len(variables["z"]))],
                    "scenario_groups": model._scenario_groups,
                    "lifting_rule": "Every original scenario receives the z_groups value of its identical pattern.",
                },
                "quality": collect_solution_quality(model),
            }
        except Exception:
            return None

    def collect_solution_quality(model):
        quality = {}
        mapping = {
            "sol_count": "SolCount",
            "constr_vio": "ConstrVio",
            "bound_vio": "BoundVio",
            "int_vio": "IntVio",
        }
        for output_name, attr_name in mapping.items():
            value = safe_model_attr(model, attr_name)
            if value is not None:
                quality[output_name] = value
        return quality

    def collect_iis(model, metadata, deadline):
        available = remaining_budget(deadline)
        if available < OPTIONAL_DIAGNOSTIC_MIN_SECONDS:
            metadata.setdefault("diagnostics_skipped_due_to_budget", []).append("IIS computation")
            return
        try:
            set_time_limit(model, available)
            model.computeIIS()
            names = []
            for constr in model.getConstrs():
                try:
                    if int(constr.IISConstr) == 1:
                        names.append(constr.ConstrName)
                except Exception:
                    pass
            metadata["iis_constraint_names"] = names
            minimal = safe_model_attr(model, "IISMinimal")
            if minimal is not None:
                metadata["iis_minimal"] = bool(minimal)
        except Exception as exc:
            metadata["iis_error"] = "{}: {}".format(type(exc).__name__, str(exc))

    def write_result(path, result):
        directory = os.path.dirname(os.path.abspath(path))
        if directory and not os.path.exists(directory):
            os.makedirs(directory, exist_ok=True)
        temporary = path + ".tmp"
        with open(temporary, "w", encoding="utf-8") as handle:
            json.dump(result, handle, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
            handle.write("\n")
        os.replace(temporary, path)

    def base_result(instance_id=None):
        return {
            "instance_id": instance_id,
            "status": "ERROR",
            "objective_value": None,
            "variables": {},
            "runtime_seconds": None,
            "mip_gap": None,
            "solver_metadata": {"raw_status": None},
            "error": None,
        }

    def parse_arguments():
        parser = argparse.ArgumentParser(description="Solve the deterministic MIP with Gurobi.")
        parser.add_argument("--instance", required=True, help="Input instance JSON path")
        parser.add_argument("--output", required=True, help="Output result JSON path")
        parser.add_argument("--time-limit", required=True, type=float, help="Total execution budget in seconds")
        parser.add_argument("--validate-only", action="store_true", help="Validate and construct without optimizing")
        args = parser.parse_args()
        if not math.isfinite(args.time_limit) or args.time_limit < 0.0:
            parser.error("--time-limit must be a finite nonnegative number")
        return args

    def main():
        args = parse_arguments()
        deadline = PROGRAM_START + args.time_limit
        result = base_result()
        model = None
        variables = None

        try:
            with open(args.instance, "r", encoding="utf-8") as handle:
                input_data = json.load(handle)

            if isinstance(input_data, dict) and isinstance(input_data.get("metadata"), dict):
                candidate_id = input_data["metadata"].get("instance_id")
                if isinstance(candidate_id, str):
                    result["instance_id"] = candidate_id

            instance = validate_instance(input_data)
            result["instance_id"] = instance["instance_id"]

            model, variables = build_model(instance)
            stats = coefficient_statistics(model)
            solver_metadata = {
                "raw_status": None,
                "gurobi_version": list(gp.gurobi.version()),
                "coefficient_statistics": stats,
                "numerical_warnings": numerical_warnings_from_statistics(stats),
                "status_rechecks": [],
                "probability_sum": instance["probability_sum"],
                "original_scenarios": instance["s"],
                "aggregated_scenarios": len(model._scenario_groups),
                "aggregation": "exact identical-pattern probability aggregation; no renormalization",
            }
            result["solver_metadata"] = solver_metadata

            if args.validate_only:
                result["status"] = "VALIDATED"
                result["objective_value"] = None
                result["variables"] = {}
                result["mip_gap"] = None
                result["error"] = None
                result["runtime_seconds"] = time.monotonic() - PROGRAM_START
                write_result(args.output, result)
                return 0

            try:
                model.Params.OutputFlag = 0
                try:
                    model.Params.InfUnbdInfo = 1
                    solver_metadata["inf_unbd_info_enabled"] = True
                except Exception as exc:
                    solver_metadata["inf_unbd_info_enabled"] = False
                    solver_metadata["inf_unbd_info_error"] = "{}: {}".format(type(exc).__name__, str(exc))

                set_time_limit(model, remaining_budget(deadline))
                checked_optimize(model)

                raw_status = int(model.Status)
                initial_snapshot = incumbent_snapshot(model, variables)

                if raw_status == GRB.INF_OR_UNBD:
                    solver_metadata["initial_status"] = {
                        "raw_status": raw_status,
                        "status": status_name(raw_status),
                    }
                    available = remaining_budget(deadline)
                    if available >= OPTIONAL_DIAGNOSTIC_MIN_SECONDS:
                        model.Params.DualReductions = 0
                        set_time_limit(model, available)
                        model.reset()
                        checked_optimize(model)
                        recheck_raw = int(model.Status)
                        recheck_snapshot = incumbent_snapshot(model, variables)
                        solver_metadata["status_rechecks"].append({
                            "parameter_changes": {"DualReductions": 0, "TimeLimit": available},
                            "raw_status": recheck_raw,
                            "status": status_name(recheck_raw),
                            "incumbent_found": recheck_snapshot is not None,
                        })
                        raw_status = recheck_raw
                    else:
                        solver_metadata.setdefault("diagnostics_skipped_due_to_budget", []).append(
                            "INF_OR_UNBD recheck with DualReductions=0"
                        )

                result["status"] = status_name(raw_status)
                solver_metadata["raw_status"] = raw_status

                final_snapshot = incumbent_snapshot(model, variables)
                selected_snapshot = final_snapshot
                if selected_snapshot is None and initial_snapshot is not None:
                    selected_snapshot = initial_snapshot
                    solver_metadata["incumbent_source"] = "initial_optimization_before_status_recheck"
                elif selected_snapshot is not None:
                    solver_metadata["incumbent_source"] = "final_optimization"

                if selected_snapshot is not None:
                    result["objective_value"] = selected_snapshot["objective_value"]
                    result["variables"] = selected_snapshot["variables"]
                    result["validation"] = check_cover(instance, result["variables"], result["objective_value"])
                    if not result["validation"]["passed"]: raise ValueError("Original TeX constraint check failed")
                    result["coded_model_validation"] = getattr(model,"_full_constraint_validation",None)
                    solver_metadata.update(selected_snapshot["quality"])
                    gap = safe_model_attr(model, "MIPGap")
                    if gap is not None:
                        result["mip_gap"] = gap
                else:
                    result["objective_value"] = None
                    result["variables"] = {}
                    result["mip_gap"] = None
                    sol_count = safe_model_attr(model, "SolCount")
                    if sol_count is not None:
                        solver_metadata["sol_count"] = sol_count

                if raw_status == GRB.INFEASIBLE:
                    collect_iis(model, solver_metadata, deadline)
                elif raw_status == GRB.UNBOUNDED:
                    solver_metadata["unbounded_ray"] = None
                    solver_metadata["unbounded_ray_note"] = (
                        "The exact model contains integer variables; Gurobi does not generally provide "
                        "an unbounded ray for a mixed-integer model."
                    )

                if raw_status in (GRB.NUMERIC, GRB.SUBOPTIMAL):
                    solver_metadata["numerical_warnings"].append(
                        "Gurobi terminated with status {}".format(status_name(raw_status))
                    )

                result["error"] = None

            except Exception as exc:
                result["status"] = "ERROR"
                result["objective_value"] = None
                result["variables"] = {}
                result["mip_gap"] = None
                result["error"] = "{}: {}".format(type(exc).__name__, str(exc))
                result["solver_metadata"]["exception_traceback"] = traceback.format_exc()
                if model is not None:
                    raw = safe_model_attr(model, "Status")
                    if raw is not None:
                        result["solver_metadata"]["raw_status"] = int(raw)

        except Exception as exc:
            result["status"] = "ERROR"
            result["objective_value"] = None
            result["variables"] = {}
            result["mip_gap"] = None
            result["error"] = "{}: {}".format(type(exc).__name__, str(exc))
            result.setdefault("solver_metadata", {"raw_status": None})
            result["solver_metadata"]["exception_traceback"] = traceback.format_exc()

        result["runtime_seconds"] = time.monotonic() - PROGRAM_START
        try:
            write_result(args.output, result)
        except Exception as write_exc:
            sys.stderr.write("Failed to write result JSON: {}: {}\n".format(type(write_exc).__name__, str(write_exc)))
            return 2
        return 0 if result["status"] != "ERROR" else 1

    def solve(data):
        instance = validate_instance(data)
        model, variables = build_model(instance)
        model.Params.TimeLimit = 3600
        model.Params.DualReductions = 0
        checked_optimize(model)
        answer = {"status": status_name(model.Status), "objective": None,
                  "original_scenarios": instance["s"],
                  "aggregated_scenarios": len(model._scenario_groups)}
        if model.SolCount:
            snapshot = incumbent_snapshot(model, variables)
            answer.update(snapshot)
            answer["validation"] = check_cover(instance, snapshot["variables"], snapshot["objective_value"])
            answer["coded_model_validation"] = model._full_constraint_validation
            if not answer["validation"]["passed"]: raise ValueError("Original TeX constraint check failed")
            answer["objective"] = model.ObjVal
            z_by_pattern = {tuple(group["pattern"]): variables["z"][i].X
                            for i, group in enumerate(model._scenario_groups)}
            lifted_probability = math.fsum(weight*z_by_pattern[tuple(row)]
                                          for row, weight in zip(instance["xi"], instance["p"]))
            link_violation = max([0.0] + [z_by_pattern[tuple(row)] - variables["v"][k].X
                                         for row in z_by_pattern for k, bit in enumerate(row) if bit])
            answer["original_instance_lift_check"] = {
                "probability": lifted_probability,
                "probability_violation": max(0.0, 1-instance["epsilon"]-lifted_probability),
                "link_violation": link_violation,
                "probability_mass": instance["probability_sum"],
            }
            answer["bound"] = model.ObjBound
            answer["gap"] = model.MIPGap
        return answer

    if __name__ == "__main__":
        sys.exit(main())



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I004/medium_01.json': (
        'c-ri}-I688aix2&rzqn!jh3F75t%u6dXBMUFbvp|+71cO0O)VV=G~8fzCjSNN=L@-+B-8MGAM}xx_Z~np9l~4<!defKmYLd_PalS`uW>Ge*5#czxy9=|HuE`'
        '|K#)cKmGje_uqZ`=JOx@5B)Fv@$<j_`J2gp_xs1sfBO8tKmF|ozy9fW-~Nd|PSZ5~^^ZP%;y29GoTqL1>!1Gfr|&=g`0dX>{K)V4?uS2q`d#^h&p&+s&A)y7'
        'r_X<kfBf~bxK#hkfBNQ+KYsqV&)@&^H-G&6=TG1N<bUO--~1i_Ti?f5{{C-&@Mr%6`|Th6^vh-b@+bfIuRr?TPe1(YkAC0(^!YzN{qdWh{_^R&&wd^MJFY{%'
        '<R8EJU!TAK_Q(J9KmGZ~fBp2EU;ZDT|9^k<(>LG#=}$lWdps2R(Wk%s^!ZPI<K<s?cY)vj^wYoo`7d!j-~7`LKYsJ;v;5|}fBE63Pv3v@%bWb4zq!)4Pv8Ii'
        '<L6I5y?y)Rr?=1F|MAmbKKXxr|MQ>z^X-?9fBNIw<C5RL`{CdG5B~X+|HG$$`lrv|efGci)7!s){`p_tK7IS$zr6kU!@s}z_kQP}`2L6Q|M#aKfB3`iesdS!'
        '72oxf|KoRj&0l`_>GRK@|LxP;zkTaJ{Nvj{eg6LQ&wR&EKmSyG{y#o{$;JNk-6#M5pMQA!_B;RWkGJ&u$Ho5qFQ5Ede*Ed@_kZd8e}4PqH~F93OY!A@dHd{N'
        '`(Ir3_dopjXV!s#^S^!i&L8&MA3ymT<VJq{;m>kY|NiOoKmQB2^~*2*e|~*;|M<->kL;UY?$O`Vw*2PDfBgKDU*2~=f8$s7&0oI#`R7kR#<Kg{+Wp;k-~9PA'
        '>)ZaYEH>}UZ-4OZfA|m9KkWOF4*Sgye*Lw+ss1&-^>4d_)%wHtpMG;id71KWfBN$eKY#nD-~60?^S6)x<(KQ3{@{OVd0JE6wrxLb%1hpU``6;?;;+r?l;^xp'
        'HqFPe?&)uT>&GAd*SG)c^PfKd{GZ?WGWR9@>AU|o_JaN4u~+}^Km4*8ezVDcv%P=a*zqs_`0GCS>u&h<x_|u#d-o61@1OIR|DI3%cYpE^zgay0^9#Q2i!SMd'
        'm;K-Up8x9lpY@RK+4p$z^MCq3*xz^kAAF==^Z-A&N9@0S{$I2>zii)q-PQhm>wkLsw>)dLf9?K#){1)8JNnY~^Yq95tlvC+`1(J%Sw6bh9@qa5zud#`zWens'
        'Uj8s0enzjq|K;CyTk<deGXEiYrLh0<`^!{j{=>SjX`3JaW`9WQk@Ei6pG}AV?5`i2k2(D{`I!H3tc$Jruitje>+#p0l}Qv|zOU=?*Pk8hIv@LAf9Evq+iHLP'
        'Ewle;&%b`oj{NKG<UFPA*N<(#e%bnmv}gPE){^aO&c8mMU()|bk>c-o>h&&tvEM)YAHFb1ecd7P@l@dN`a91HxYO5e%cuRr*KYnVySobR<!Om*P51KAwf%y7'
        '`S{zn_TNi|yYh+A@~V|w`M20b5#}os!B>{e=d3YnZCBbw_j1D%*($yltNXp!D>K-0-pl3RV$Eh3U1myF@fx!Vvc9R}U1?(_pH+!JEuekv6SMkq7#nZDg8gFc'
        'BUgRLF{>%^pZxail}N8ugIeDtx3rG1@#bn|yZT#3HeN%=%351vc8|)!&drppk&e}<_&Vr|z4WX+rz>iW^!V%r@5L@UU#ztb@8$i<4!YHS*ZW^aY;CsUvyM7e'
        '_R9BSFW_Cgf+BoX)@LIozqP@IYqwu%&x<hU5XYw$DvO>tz4l79$9k;zI$#c0b&6TV@5NquFLsX;*<RTbw{tu1)<`~PSJ#yz^4D4Kw_ClQlU>-kyRw6d&o1Ki'
        'Sx5c-cCo%zSOhQ4$GT)hJWT*Q_DfA%xR;({%`qVd7p_<A;`zoO6)+;KzRJSd=k;B__w6=yWrdZ6otr1u+23yq=eLf&r4@Xvxr%SR{i}Mfb{z_LPA}<XbhKt('
        'U!BSnYazEhCmX*H<L+4&w^eC)M|RQEy;zSixs`m(x{mynD^h#f`%N&q@58sWbD3QyzkO>qgKfgSp-#n6-wai&W+mG|6l+qWf1KN69i1;W_%K8LbRD;6_>kPW'
        'vKUY7ty7j-6CQURxHJ!rV$&zGwHe23Jh3k|5V(!L^0v8UPaH+-F^6eR$<<uW-=!Y;Ds0@kt}Lu;#@)#SXrG9}*(s>C-57<t+)b-yw?=y<o;)-oReg)y7#|zo'
        'Qq|<I3i)GW#?Wb<#OIG@ADWR)(H^^5FUgv%E1#IbT93$8ml|Gct={jlGh+AXiFc_-zE8K>I_ip6=-qL-$6dP~MD1#<tPvE>I$}dvkLSzRNmP1roNjmTU!~=_'
        'A)Z{%)N<>QKW3vRej8?&jsDB{mQKA0dg6~=<)Ue=p>TKe?x_4kwr20;qXY7W&Z4Gz->T&Hbb!EH3!M?G3GF#&CHI8&-Gm2g=XMjWsw?}R^lcS9v9>zzU;4ys'
        'RN@t^<R<d5p6W`wsNQdd3wLtw)h^mE=bXsrOlIj|0>~>eSnC?O>Pe6M#F+e2XRw}7xZ$T%!-?F4w)%#-<(Ox2=X>dCwxG3u!PeR3vHB3jS7b_kPXT!1O17?f'
        'eJ}O8X~jGJwl12jcy_&FjakKcvW>TYx<h-HPs|1z>c%WJ>!@4Z(;Bm@yF7MEHf~ks{KMy}r#$&`+;Ys~e5-(=I(3Bf);TA!iML<F6B{!irn+n7tFS&h1?#hB'
        'asH9@)!9v`aC&K--RcV6v|g&MwpX%lPVT=nH-mflTh{4BVdJcPK}@!RTHnt{vBH>aU;Fl7>JnfBQ@U}4`O4Nz?|!h>6z{@XW87Wt)%nt?<yIv^a@%M*T${c='
        'FRI%c%Ie!MPwesC#2f0R*~JsFK0BAA_=@_)UJzkyba;Do&bRjW{>UzFSc&)D6YtWs$tt*)b2ubD#j$}X4*h-~k>8qPL)~XyQd_!LJB1N(pV=Hw&n~RB2=npm'
        '!tRlc--LBj6{GvM2+33>qFB$AnO0cPAN7`RB#znDC$f$1+Y<>(6-1b)3HmC)lRMyB*5f#B_o$JrqpYtLw8x&e#_GW>yPRM+l=YoO{;!LTC(li=j@H->ec^1N'
        '3gcVGY{6T8%T2gFx9y4B=vcMv)j2Yy@h#`$mNmz*;n`IK>*k3*B<FOjthFAWwa<v?iA8YL)IY13rDh%R`s|dwKk~5_GuWQgPd1)d-4W&{{YvYIqxjOUXa_FM'
        'UumS%(frDnRu;`6@D)zTwd+pgp60*wJzegjZ>po2kJf&s^ioX8PC?-YHeUJOAKp;+=_9w2^V?t#-e#`oInI+eLE-Ek`^Bp4zSZM)ausj9m3e&jLCmCX-ndoM'
        ';eBG~-R{xl`O>{_BTqgBx9q9+YCUFsAKx!svO2HgC%=?KGWh%#uCXpB8TI6+G#uNi>R4Hi80_#-{CI@18)p|+O~|#2qUGRQo*$FznPS#cCEkIS=ZmaD?3E|-'
        '4J+}>cV#Q}i+$a4t($N8(#U@~>*gkNMXzEJj9CLWM6RBAB3rZQ=<tERp{u!dR99M4NUyba?)Q!L4KKB~-Z{N@i!iOYHMXKiz1z1`j#^taIse^Gv8v|0H_=O~'
        'bJ}l(Do%Ul`SPWF{w8J$TWjy-oNl#Ulv~<B6&mp&8J@#+cHb)JCtKI(sGX9J*(vAC<=VIAW~N+)D%9D3xqK?q<-H_p4O1GGc;!#bUJxz&u959(MnnfV|DD<C'
        '*3=UluI8sjn7d74wGm-noWa`F$dwJWr%Jx1RZ}Amf6J%jmR(N$Yl}l-?PE%Io1TTW(5?Qs@2ItgTXxy8vcc@S-+Qs~#4d6KwXt7XR&kDbuN}PoJ1d6l+$UC{'
        '7lB>G?&wKh*^1-z-Ex>N=f2r(&PqEaj$Or0KPM(vcrWL$ZaVOTwJPzkCfpl3z{jk|Olf>e(>-x(fvfO}o_M=jp5Z*%T%K$-^~9UVF0AgJxHZckvuD>Y)<|7>'
        'a!j_4xN!E$y3)F4503u+6Hd=65qKMY<gqJjQghhz@Z`Z9?zP?@-}2S9*h}XnSvC3C<+<fJE5AOyX<uR2rBc}1uPm$)HdHHb-#TJMR9NpfH))~+SHR(F-U>V2'
        '>dRrynJIi9KP9WC`(};Q$Q8~^v5Wd*!y)9W7x2k>vc0m8{P76WoFcVmR%dfnl6Ax(xrwVr2i_g8z+r~MuGen0jk>Zm_Mp80Rj^U-4;I0gC;l3j06VvOt;+Gh'
        'TIjvra5}@&27lbI7MohA#D_Ma&K}>FMoYU0=fBEr-d=gW*vMczW!*e2EpN@MbJY76)?(J$Sy>N4VprdbwT6%k47T0M!d`ib^`x-7GuOI8rLdjL?x-{CyW7;i'
        'alX{h;T_$#s@Q{e560ce_}EPp5clyP`zT!5{(gCd*UjH$z|w5T>f_os8|VJGmj;<#SJf|5eGH-}_QjsKlCSE%)f1D)-oG$fTC?^3RkH<q((qQ^O|TYDv8x<H'
        'tb+RGwmw%^snQ0j@WqE$YfQ*jxX#+S><$}s<@lCPXW7)bE6>5lo|TWaJ7dUNV-MD&OKN2%m$jBD*|WO|)@;t-oWtQ&_?W$bqd3@u-7_NU$@%RbY$zN1rS5OB'
        'fsc*%Qhgk&+!55qez~ZAu@5`wcIlpNUDq#mZoOZpdxM=D$82PMHD%*=`)<NHvurw;j$Nl#^zvzpBOm+tS!o^d$Id~mt=UfE-O$kvrkU7{^ReLw+5u|aH+C_y'
        'i$31|M~meOG$S=nm}+<G-`@qNRNzF>#93)ovZ1cZ$Lwl$$H}OIjeM*o_Mp|Y_nTm;UDX#G(@eVWi`l?o2CMVl%wene6#KZ_NxQw*nwi7RO=qxbzNIIx&Q@^#'
        'kMEb7T>`8T-bI(wvM!&<R=MAW-2>;h*4R*XR~%;alFnbrHY)MK93Gxs&v4bSu2=F6y$5TK$vtU#tZUTT22ZJFf0znqbM(X>w7Spz%co@iJp(1J?p@iO*G*dp'
        'i8XufH^;ZMi}JC*XDErahL24b^()&&d&aEiSND=m_Ei{4;h`FMbyw6{s4MM$-M5=yeV6->jdQ>9bH4_E{tEjqtz;J+oG%r6-BcbepCzubaaO*DKUN___2iC~'
        '4L;1!CX87&ZFZ{%>!znuY#Q~;SyRlK;9A#!_MF@kf2mjJV0R2W`NC*vSNAK=$&{>pgyiz6vge$YQzQH_JNK+?4pFpbdluFaZh5j!yzjH}@>$Q#>BOzs>b38g'
        '_2a!*1z6wRw4(OPCuTiXe0I^d*tvLeyV-?Z)O)>;V#qo=k)JlMx}%PjosuWl8TqZ^y>GY4U~O>W&UMo|CyuqtBKUif1bb!o?c}}xQdVaN$km+@lDqLP2DhgM'
        'Z2T%;>keGaFZWQjS9Yu_@4edZpHyjflqof*fUq7T{|z16>|8F~-TYuj*7r<^Z%oMT9f7w~xNtpnd8}F9#ce0$-OxqzE7$Gd!+gB(A9Jhk=Q%vMJvH?BUh1Q0'
        '%|5XT(b4ASi+%j<TMHfDR(eUdo%v{0)?zj)@z!eOb1I7toQ_WBDqN)#AL!_F`;|?&&09@-|D0OPnySQmLg8A`ik|$$>>|cp-#pltM*ccon})aTInzwOnr(ae'
        ')QsV&a@ra@IUBcEaujRUS5`GA(W=46#{8ENE&J$-j(HZZ$YE;Giq`C?(?Km}qbEKx*wgpE4LrG1CD&K_&sW(;wq`Tfb6hl=P^8)^xn;Xp-xGJG-Ru+_^Iq%3'
        'VJhd1+Y9((HFvDKbON^?(Vh-?urKvc9hJp1!)7B6hnG7Z*jUNeF^7Aak=m0Ra0mRcb8;BF8FF<pc44E(*D`zXwmE-QZjB!#LACN;y2O+F_UIn-EV{2=?dk|~'
        'RqwTfIq!BqZqIF9XGgT`zBBScI)QbR!`Q%+uR}=AaXGV&SOl%O(AW#!i#5gWxKEF7C{pXhldZ>o<<nY<bx$ttyRxv0SOit^E$tMR+Ni{*(SP~4dbHX8ek;x`'
        'C(o|6*18EDoXFNuC$R~Kke+5eSEb|Yi34vfVB<FOu@CQkd*yo>o%gCLi#q!+!*9F;mYP-h#O!AM%A0toj&uLjd2&y4t8HX`W0Fzt*~NJK7d|n2CA*_bh21$G'
        'cQsdh?do6b-0HQ?w{K7CzgQzr%tp_mcLq^~3J4on-&kX3IZs;q(Q<stsKuJ@SK2)~BUPb2_DTlP-7qB^Im}z<n)eFpm!6y_$9{Qhgr#Qf*DqER(pz(nuQ|_Q'
        'tA?raM5VA*(-pN*@!iHt%}%NKUb@BxceKtP-&G!}?Y@0$q!RC7ntV?gtkt*1uHuc`Dd+wTxz?8}xUE?Zi8b~1?KV08n8n#{J~o^uE6-u<1-sHt!C-B?{kNeR'
        'X-3OqE#PC;e($x;c^1#gEv>a(X+55m*7f;fBPPGt<IY+`M{PuyMjUm9Dy;*5%Q_W9cGvpl73cooD7JFGRF1(~Q&rN1xuta!$E>N&$P+nN_29|YNaua9ZmL2^'
        'x|{+q{9*2#CtKY-B|8`C?SKc{lZR@}jBcwNhp{JR7w62gu--fGJ)sKL0@nA^IqyA1n7)y#QHwRblIxjWYZvwRhlaQ58rkj|EnAsoQ?rwvjjZp+`=!fszugGa'
        '?i#zwMf0j!%tjomKrdD~0{_x`v3tZZ>$?B)#CqSVc`tTRm*=HV%&M&TY@9FcPcFU+Q)<qC%s$+&93ByMPBgfD+OK`lVrwlXKXJd<VBHL@XkU}^#ys(XTiz!d'
        'Z`T>@CY{95;XVJ{Z-sYJp##+`a?5k(@eOyNR?htndVJPV4rBMoU@L$7_B`yO9<--#$AfmKWY+Wc+r{~<YaFIaH?6_$c*-f(WzV8!j|dw$Ov?!T$yJhd6#2*0'
        'jOOOQ{5|!HoqLK|v*(MQi}khJ<Lk07)&X+$(lus1vIwm1o<#>UxZA=mdYWI^N*p`ce{3M|Z#5|(Y%n7J+g_3lRAGEe1(E;bam?ChcMQ%|mkzpP7U$b*^pzFn'
        '{B`nSY@A}l+x9w~-<myN#(d;DT>{Rj_^cy@#40|K?S3)YDrVhOj#^s_nNpqkm~|cbPtIYiwYNX=<f`(q3NhGL`22QtOt!i!i@q!ItNfI#qi8w$Vi%ssRv&}t'
        '&PuMYQ`lK+oe{e_=N~GYw-57^JD9_3RaUQ0v!WUd)poSiJ@xnP+3&?hXQUmE2&*qsst3EMK{I0Yoyc}dhu7M#k?m?sY0P`=6&ttqIVAPW;I?xach>&fACo5D'
        's${6v=|VF+?Qf_WupaCECgzG(K7qZ<y>E@M)T|?pVq25H#?-&J`>{I5l*~TxF}oSk+Z>{3H_I+;oG(=(y><HZ+OrCZjwTw|{W^&q%(3dyx2Gq)SWo^iBkQvp'
        'BfU0wN>!fw)_(PBJyzoNaNup=Fui*a4gay8rZe<}!`zUk^fY_G_IpWp*1X#*^JMFh4Q2JkF&k&)V5;1ET9)0c;<HAwzE@-yC$rQB6LNY%$Li!+oaf}0)+5?u'
        'tz~_7SI(8y9mnjVY`lYd-!AHj+x_z7w)FdUKRo%RJ|trbK)d_JT0`JJNLOn&hp|&C@!`?^cDm1%eGn~gf7)*clO~$0UhM@dxk4S^ohM7yJnOkjzwy!Kxiivh'
        'qe}YfMEyGC%DT=i+f{Ja>~=C-n%@Sew=b^sIUOq-Z~r#x+McGC_vD^^lljOe--|V?<GU&*kIwsBr;NLSD)jm-)&fE@H199s!*rmowR5rY+wOhq8X<WpBf>gD'
        'uB@gwHuU?WMjrRlD+X&daY$~0!`MYE0vr3~I(COOTfaOFkZFW-^@=$o)><5URwzEXMy_fyi`|tCWi|0GYG$g`iNJS>_Sh>|vbBJYTKlz_-IzgS9X+wBsr@pL'
        'tJBul6SX{DdUl-?`MX@n)?;U+o++8<V0|y0Xi%qyw;q17-Gg)0ZU$QqtJB)Qmv(D08@!9N_?Dw5J~~#X-HYA6TU|K@YhTyu9qf+#>5=c_Jvea7o@Q~rv@>EC'
        'oiElk+S6`?X)e2HMPF&>qCGXU2(H2{ZRBIU=P;E|%Ii}3Xg#iEYZe_Hb>-m0j3?G2I(oSqu#NrF@@$T~G45=fVs$ej>}$0NWA;;>Ga#%fM#P1u*l;-fY6q&j'
        'xde>)VpSnm)?+1pl}~R~YQcICMH}3nw~sotT9rL<8#w<9)EwuyH(1xW<%lq+os~oTR=GC8Uce%-+jmCBxAf8BZK4wINy&A?dcO%g*+z%=HjX+yO_a8)5yh%z'
        'bKF+RH5lD*oigt3=5c4Qj4-2@^i~0H{3_>`=I+G?=W681Eu#wO_+5<2EFI*@?RFEa8dSmVmnZk66h5c>W_Qi`txBwKco1DRRko*j;&s;hcKcq^4d*1*^Y+_y'
        '2eQ^y^2v^%x2=-SIbY71TRn1^=Dx*VnT=bswb)hOP%rg^wVIILF4Y`%SDunJlJ(iS9p1}b0<3N}lvRwv*~l&$$@;8<>a~fP^}|=;!Z>DESK{|!-3&EH-w4Tl'
        '+_P=qFymY9=Xfyg<*fpK@>LTIhqrCzEBU3~9ripF&aPf#HZs^|{VuAS$Y!VXk?kI*m|ea1?Kap&&FB70k=~xBF<RHzxHZd$x|_4HjcoijmAKXP#G2?=-jE47'
        'HMRF&`o!!7jEHmQR-eou>S@2&DV;>?G4kJV2E+#$iDPzc4fxnA{4MPs-Rhq7mF-sIc5WQI{9CN<+_K%e(kjMbrj9VBp?`U6nG4sJcluzcercIzUyF{~DZM1S'
        '>nT<P@1m!kc!gfjeY?%ujX5NCN;jd2uILk|GgMxQ*Q4URN|n~rgsJ8#zMHrKcR4YqCnxY5x&jUtnydO^cE7#<G^>z~T+N@z>^i3>K2)4<g9lry>bVJ5z?V*$'
        '>H8FG*E{{ro+?&xH{s6g^q0=&uof!u${DJC?|r)n>$@uQTTPf!6B%qzPOV@1_U)B<a?LYR@9d^^+k3GaGa~HVzL>qTdL8~_H_?lAFo*X(9^E&Y{ba91t?S_@'
        '+ZT35Mohj+S#N`-R%INsSN6rKn!{@saTRLTC7q1(e|5Lo&dro=Qi<0v&%&CjEUYGuV$HhOs$9;d9@!m3Vb|^yfL1v0HJ_Dszy5v`*hN(s?3j>i&x^_S0#xB9'
        'oL)P(k8G{6ZZ1cyt(t7yM!#~XpSqZ0HasG}_;eUd`z~;Ps|M*Eosp_CrOGF<j_GpEdEMA}`){3V->k<Bwn7}HDp!qXwOuM_cG*SwnDy9yd4)5W-K-Y7kE_PX'
        '^Z2^-9B!96Y$Jy`rNetp&TlvFyw}sMZiU-p=hl@?V10H!rb-7K#k(O_)?@e0uD+L6l)^97@|?qiJ(+FWicWmGD<9_MIQB$@#O~1<v1XC0dUoYGYivx)tBON%'
        'XMS?cUC}NX5!O*9UX_aTs`}-LT<hULWjDt8hl6eheitYA`0Nz4r|<n@HB}Zp?MkaS=RZed)l-%9)q1g$W3s&<ySS}ZwDSJ`@EfnwRilGmQd_D4tD6yF^;LX>'
        '3E4fS)Kibodh8?)RN;pBnBC)vSx4E$R5wCm^{wO@CQ4h^G5NOKo~pVDJx$FR+UgEYWV;&YzfWhR%lR)haLfCh`&Mzs%6g1r&7p915jNhO^JIndD{b_WzIu>l'
        'vsj;<dm@i+Let!yb2L`<pw{+bc1H(%{+{;!;9b<|4b|34t~`f1dBT)cgIu+{#$Lg=vqsLBr%6S6jL9|VUu>{$z7`*|o1J1$?7UlRxMhWXWb67w9*pk$^eeAo'
        's&rXd*p0hyHhO$R`}Uf-305&jvGQ-RYM$6jT{NwcUD*>0x=a0j&AH`p)fiddz?8n`ds~}maPkC@cAdaK&LOe(SF%+c$Ly4xe>k>%b>&q#&fg{0XJ7Y%uB-R$'
        '6m0x%vpGJ_wI0~`OFO);m}F$t^!Kf!HFgf7Sk=sw3Qy#L_Ka_N%HFqEW*1Le(gU{~oZg{&uH%WF!?&zzMrwsMa^+q(LtA~r_tL~X@h<zwb}oa+s@(f_k3RBM'
        '>ZgxK7<=BiZ}s)~M)f-0%iG{vetFlpmAP;AsM6|0dV9)~dz$|9LF<Dj=9X5?+qV(<YvNqJbd8;(<Es-<w2>)Y#D=nQB9AW5ExSB+^|^2DM;N;Z?Wxl}d(7q-'
        'sKTo;C99Z0bg~Q0SjkmI7(3;BnVOCK_O;pgvw9XICXc=Ulx+No*@abuTiVEBZan*GsGh(2U0eGsf-Z5G%Ig=auYRdqXJPfl<U4D4@5Uh+{xEN?@h#8Ul|8x5'
        '+vr!09$)o*n1NkXwUX_5o%age8ej1(Rxu-@IcKoTSvN05tt-zitXX{QCTu9H=G<@B3)(KK_|A!zH+0mouJ?Y0dGeUX*mN(ciF~YG*I8?JSK5b9v7VUrP54~d'
        'IK@7`PY0s-rH^jROFFCGx7M=pCNiZO^vD(FFgNK}R;5R_+w=PBWOSdy=eH-N<xh-bAO9A+S&e-1)W17VEuT8-BtA_BRny-8x+C)A9uck7FE!7v9N9%@*m%wQ'
        '$}YP+%{k~=-AolbmqGM(R_)EL<S)z5d!GSulgMw)_V;UML7yDQMs8Wvw^*||%sF+XwHA}DeN>@B7fov)g|qhAP)|fin!qgwOYQ4}z-`omO|YQHN<Qsd27{>k'
        'dl`MPIyoeEE+gV5s^`8Lsy%hAUcrd4j-J@b&iR!yh|ZZ=--M%1RXEH!s^>2Cm7_`;6<?k8zSVS!oimNGt=#fHlZ$JvUj~2dZ8)`#Z@Cn=w43!SyHwWObtm!%'
        'omz)?$Je)y&t(wV^K#3<hk5IQ2|4<equy@?g**A}*Whn?Tc2L*nnThP0$<g1hT)uV&F&Yw=w8~@RyQ~A^%c{ytYUo3>dyH)$S&-Z&imBk6SIo*F}rcrXC1LS'
        '&Z)%)ceDdf`;)ValXI9>us-X$uDl%Qx7MQN=p$E!^u8ifvggIIE~fz4)hL{O(VtY{snT~oX6<9+Rt<7hC(`>tQy@F#iS;zMx^iyM<+GlxkyC7F->y0<?Rk;^'
        '&N=^33Xf?foz<0g^;vn<uCyNa{u8;Qc5anqBl3SO*ZR&=%ey?0J3y{#_ENKpdg3pg|6<L){plj?qAIM<s=+S$uEfVA*0&ow9a(D(B75aZt_SC@li6iW@yDzY'
        '22m?4=z;Z($t?HbDGi6iURgIcL9MMdrplOKc`_HS-Hw&DU+<rj^IId)vdei%qmNv9K4#<Xx2CPGXJU?x8o5Em&`Wzs_4tlXqnq&7r(d7ll|5Mbe6eSpmDbw%'
        'QV&n52Gz6O4C}i}UE3w5WUuUsc3Ho?0w3#X0*F<~AFGE6dCtVocBcT?2OBZ3jAKL1@%A<}Bg5bF<&ocd?C-yH?wi$zjazFhwR2_++31Vik9A``_ADy*h&bo%'
        '*Nnqhvk}Jbk&Snm!B$o8TYU)0$voJrx;%d;JH2K`gq?Ekw>xLV&Rxk}x|~_vxaB#OxZRa;_odGHFGWXB-j#OOeC!p@lcN@ECAYjGLelpdvsY&0c6+Sv724{d'
        'fao=jb?FBD(wV|da1?uTIjg*SeZ>>Ai@v3&m~8c-qgE3J`!p$c-F_D*&wsJ6#rmv;n0!v})ml4W>;)_N@~MCJJQS{7&B)WFBEzw5Oki)PuC&qLZ{+RU*e{(b'
        'Qu}78*5eZJ)$gT3?VF9g|J3PnH_^Y?&5+(3PW`j1EAgv%7j_TS+FE-rV>U-CePkOs|G+NBx73>R51*^&?n<ks^L{zb-+?ROIX+i+p3HKND_{q1Cu4T)<&JG5'
        'hk42qyIhfKcdaaH&{$bV_}En{&bu)pT0wipiQK^~n^)Y6-2+vy+pMv3nD);C6YR!y<?tJ?vl6#g=9bp=O180I>aJd!tN5&i^Q9+e<H5K5JM(1g5g)56=kLj{'
        'uS;$9$<8g-b-%Ljy0SSJ&6E4c_DYUomz{STjJw;+<Fl*d*q8zF)iClnk>6_K!r6@x__lKX4kk>!qO$mSAGrw(*3QkxtanC4PtIW0!YOuD{nEj7Y-_FFKN%hE'
        'JBP86k9ArlwcB|==iDDo;4ftnwA-=jfD3mOtMladVm0lTnjNSHAEwS-IliTaY~03sd24lUf_2n?ImZpy8hQJJ&p)#9&c4M4+Ee#Tu5+;QuV&p?3mlRg`oi_?'
        '+GHbx9c!#p{fk}wEl<?EfA#rd^>Ik1jyNPw+?7_}-tTF;+)I@yb$WDLM?JoiQH7dk4OshK(K|bV_oNql8fkFg$@iO>W20X=c(8T6my=!2h8u8~E}A{@lkdYG'
        'oCbTa?mluoajXNykln1mKeE0W-pg<Vec~FkQHz~58~rA;Y^<jDGG;wLF}tuA?ENue>Z&JZjr5Z0(Z5&)ajYlzxp7u@iSygw_B6Qnhfe$^{`~DaQCOAVGMrk+'
        'r0*ATdn)87k9kRTqN6<_Btu*MRugyh<KI%xezA*~D%NAB)Ki4%$r;Sf&0z*du|*7a8Z5Oj&7?|yemmt`&WSKK>ixQPNv%Yfb3E;P(u`Pr?2a*&sj7P4s;n%m'
        'eJ<S7$efK#|M{X(eb(ApdCoM(|8Az?aMS9GJ6ezCeQ-#6?Z4c1(!}skt?KPtBX#9)Z)l}w(YN1)jc8c`s$l2V$X%Yu)?>~;JiA7OX>o$#@P~P;lGj%i6S6G@'
        'L@S<Mm*+5*N6QL3BR!ojCs*QCeM=L2-)cJd&vDRg%U8kfhxFPhm4(%JFE{jusoAm3Zk$_wkjeAa(@XE>*k+C7{C0a(!S2T&dl~`bItGz7wJV1M)msH@+YV+x'
        'RE{XtTqW7Lb>;N6nbK9KnEgF8%SL9US!?;&RNvcgWh&F)^^MN^i*lHgk>1OD7IrlT+ky7&<ld|Gn2k5*re!@cReI8jT9w&&J$~b3LhflX`EGu&Hgf*AHWYTv'
        '`6^gP-_ny0iH#m#vz*>``}-fSE1zb3QPa6^)$lHcYM@s{(V9i!Zi`x5kEdAWvj*zP$87A%QN5mpz*~>Kq&nY=z4E<u>DXp>#m2i-an`AP>}h7o^hGqGSKf<V'
        '&Fs42)N;ESd(f_C5wz<#-FKecr6zIsz+c!$Zq9Xf;K@DBOtD6I7uJ4<_Z2yeU0v~6BiY3V*|yeN|HV2&;44?AG&(iI>PF$LzPhseKC%tQUDvMW=de1zng?rl'
        '?IzrC*7Nw5X>{Ii)8(;yFjee%O0IhFWV;Sks5u|AktdHlx#jHQrF~=@*~Qyss^^!gpL)_*eI-Hk9y7Q<zV~e~h(`5V{lw3wHDW4oo*emDmp+O^FLv5~vFGJu'
        'S7m*6SA47k)$`C-))4vaq6pLX+rM+S+D6V_ftKfPPs|!Y6>P+@i{@F}P-oGEE1->fzb0kM$&BuoGKhxC=I?wgHqMvPN3Lu_?!YZa|D`H6)Kx0ZI(vLC^-peM'
        'DpOBR6g~CCPe!eW)6wXRjBlwVyRgB!xvt)~`mzffz1Oo&u_v+z?e-Y#IgSTb<=(%1UeZ-=jVHSVbXiw6hbr7em1YAUs}j4Y(?iu>ko66uw}V}Ic~9J0>+sg2'
        'usf#~vl}B<70$7;n!43iab<B;w6uZr-mi~r6`%_Bu+%QcEpJ$f5BA_WyV9zxD|_-$yvhsOs(CL%%k%bDwF08fJo%-rfJ0|dXU;$J<g4cJ4(G|L>dHFR98L7Z'
        'JLn}@mDoj3KD}d>&A69WcdMVgU;g2jZ~EO|e)m6q`LgK`(==H=(t4QXwAs9@%liAj{cN@=FJ{NOPyQ2|mf!wt_D|Zj=A71jvm+IsTi2amI@^--wv|7ck9o6Y'
        '_s`FJmajY3Bippiwxxag?dR-R{L8jEZS!=@mWt0U(>5)B3Con0eYg3yKbve$c{khqCsWS9{h96l%Ql-*o|0ddmEULcp0@Q^{ljavz4+P6pJcy>V_(;$_`YRc'
        '^SaxSQ%bwvY4N%3IJUfQTi%vDExEXsee*ZrSGaFSnp5#Hzk@CLyV%p3=B0cK$2Qrvr+ggyG3|TtII|u8E7Rn^)vu)Z*)*@4zw*VubzYC+NAtcc{-E<Z?Z@U{'
        '_}fd_CcnCUPsg794vRNy`?_qCzoKJbEN!V=5dJGyUk}UVOKC11X6B~-1{Z%WepSVd^T{;tt1Xi)^HILL-9NA&$Kkgw56rJ^o&EXxqMf&+T+*{Y$;02d-w1EF'
        'd|=D8PV4GVVB7b#e67p2&0L}-zmTJRb%%c<Z^t@q=~(u1srWiS7GEj8mewT|pUeBa*gmtB=DbhEt?$167yqwp{+j%^7MJOJ>sV7P34cE2WzN~}%-8(3_`eme'
        'Zn1TleDnCj_Dxwl6aL(nU-lPZo8{um{M&rT&VCcVQHu3EuaoZ)e`0=>{uax3;E}=R!`8{nA89K0!NJ<{1+=i_t-SF$9sWJ*wD@M(bNM@$m0#t1VD=EPln>fp'
        'ng@Yp&2!Ghmh{(s*zQYrS^Xc@;;DErNxn$@)%fG`<yKzilzi#=T41T~MR=H}Y4vzGFTTBe<CU+~pYc5TuVsmCRtA8ydSqi8&Hi?aZ{xas_xNgG{U=tw)g>oi'
        'B_36L&6d~UztC^V!{U~ft^AFf|H6E1ertX!vz43NH=?gdzhmDk(<Iwx_SLwvRy^QrbNR|A4;oy%Ka?`)FCK4JUtS*geOVsm&G|!_{9*W?`+_J}*y2&&W6<P*'
        '-xtJG-1(e#Ut<0iw%y;)B4N>k#&WPv{Fx=$<-WO6_8nrrQp%v>k<I_QFE4-ZNAYdGXno`HJoxWzEg$AGEy-g;_Sj%WDDn&Ub-wypxvqqx@>hCbIP&aK%y-sW'
        '?qh!m{$PBid&KoKrF;h-yppfxmB1mF;?Z<j=d^fW@SwU%%=ai|toOZmJ-)H>&ez5HDofT+Ie!WMoHNU|JU=~Na1DN9`RC<~^sDqA`YZ6K><_I>57vG0_>|Io'
        'WI2;99iAL4>F^s*M;WH}<Zr=KihVkG^<@b26MV{Cp+Aybo@dkM2d6)nv@GRL^=;#;!NaM)2qHxBlzq+m%k+C#cHg&id9p6aZ-Uj}PiK;dZ$t$012%IJh;|Q>'
        'ewl|SMScV2&hjVW*X^J4?V2S%`>ye%!mq>EnE$<U&H9rj+W0#>e21hm0{B|x`iU*YAu{_dbFy&Qd$wZbLGBA~;;VM^tx#^B$seTuHebyCP|N*4?H;-l;gZKH'
        'ADdRc6yH|9GY>r}{H*d*+T##kT5j>pb4y?FyN3Z=%Ed5qNH6|K58shxv`Kyv`&#zb>nBecX0z}4!ykrkbWbVe?D1Pjq>3C~p01QPN6hnA<J)nw^5{vvyAMA%'
        'Sr)$2Wm)<gI#vQik}&Is_nwj;7M_AyxeFGLyuL~NH*;=DAo39Euf<awUna$=<VgrSlEcj3-%;Mc%%1T-OP(#2TYM&5_@nZlEFKtA8Hm=!@5=AM*R((ET;BNN'
        'Z^e8A=vDge@nnM?caVfm^1OTpPplx{dz$xnsGRml>wInQi!2o0U1pabW!k`r8Nu5VDn4AiIZyU>&!IA@)FxS7;)I-%FKd4l<?-ofxThzc9{9I$IG3+A!mocM'
        'QrqH3{&cq`(ogdUT&@ORbAA~6(Mt?3ca|S;{#t!crH#6zJPdrX`&Rbs*>m0HD3eG}XDNLm&@N^6yv+n=Pd0qvmN~2EzGNDHO8N@i7fG$T=Z!$)>0r6SX1_J+'
        'qJ5b;F3Y>~W8dGo$92-)DNAX$Z~kihEbu5Op~xexZ}Vj%58ZQF0r-06sP=%gQ<s!$Z1GDZnjXHrR@q$Kp6AFM+f(rt$Phhzd#H@XzL(eOFJ_OtnnPQ17}n74'
        'vB*EXu4RTfd7A98ZRM$^r3}K<e4eOK1o+*R>68bY&3BcT2Oj5A8BQaS_d7_OuUna#uD(;rD;CniatE3JfnTDh6>}MjJf!%J^(B9JzLlkp^c?*l9ruMa%QNw)'
        '>|xXIVW%j3e`@)IT>bG+av}T98SV#yUxo+NGQM$u_#*KI?<tN+J?J~fm$L8lnLS-DF{%oGmK#U!CZU6m_@2xp2xSHBY5zvbKKpJs%EXS7FmvnzJZ$Bi&;H;&'
        't2kIE9(l^kB!>Ae@W{X}Dpnuawh{lh{$zR!9^8z3Bc&}r=kI3oxaY+t5he-fkfY@D`=C6Mot`Q87FLaw0o?C_I?M~`opO1We1vkzSA}P4Y17~7iIJaYYlQeR'
        'kMZ-|&jhdcJ(<bnbMX-62Z=9ce{}wuOBf&#8T|!%dMhPbikIf;mIt`GJn-^NLC4<mbyP;93^d}8(Z9?WZMn;d`<`c!UifX4&w1xSn0*KN#yU!5#8X5+X%bb3'
        'r&R)D_$u*dvXLivK;0yA_zPb-YCPshV&U;Ljx#SNv*Ku*r?p-|uaQTWx%b9dk;oQfla<A=B@e_lKPrS0yxKUN$mP8fAYm-G7k~oKnZG65#Q(16exCa*Cb#F;'
        'z50gc`0><zEkEXa&hOaME&qp9E(fn9J!<BK9Ca`8J`Ys}2;iZG@?$S=;qYqKJW->hoJ_De&-gsfdY0y|zdXG1%1!$lk2O<%jyL2hEm575QkR7jf08Lx{P&iX'
        'IT`3N?Y{B+KIEKXse5wnsifzHC3>~Zkzum<eB~Y`?%==4ccdpQi{D9^7?PVFiSXwuG?lNxZ`oGxA3sXAvJ#j{t~bB;#cQ?W5ERE>0I8_w*`9RDllJHAYwrND'
        'T-GuO`0Mkd-dD9zF_$}*1?X4faokF*)=zuiRbJB*Im<MMLN~F#{Avz~Do1|cAO1T%6A;A6Ye9b)URn4aDN*ByH=fyfvNKchmn&rgZ}wxGom4*M9VCpsFcXo='
        'U+M9jWX22JwFF0fC3rARR6rD0WvxFGPW)#au&KnEJPdhiPKD%AGn+(34+0yz$n&l;^8+PYeHll7UKTRD=VBg(e5L#UlP^mkT7E|QCrz%AlVS<r+w15OkMs<f'
        '41v&){8^TZ#NW05XW16AdD+Hm4&>8+?7Lx>XiBcKM$p{KC~RPn{=Xc89{S6~D5_|nFz&xZ*gXb$prx4iEhG`;;NEs(^zQFBmubwwBJw@L`xD3;IK>xoCNAs}'
        'H2gAFP__ezx6DpAAVSu^f1m$X8HlL1{4)8p$F@}}#(<x)C(FKA%3ZuriGXkJfr6H|=U3qYHSvEX*be}ksg%KTOOVrl=J9^@-Q#OliX5+XJ!q4?689!)$B;E`'
        'fkiKQlZTQ?q{vr1T$ZtB-u>LA?3>AD%CGZ3_Po{uibwSl@mh`mX|n&&19*8MG@FvYG*1nV@|d8Fa!>%R;Eq$ddHh86bSRUAE@g-{cE4vEp2K+oS}r|G_LVHy'
        'Pr_8<iqz$avLda%X$9i+V9489{CLdep~M!TALhR=`{`5y>>g@JL=HcCeU->TNBZRj7ctL^@N#`6K+5!Jo@k!6?IfjSz5ZGG8Gz)rcqO_KjRZ9X`SCaE`*A8y'
        '3DQ7+$o`T%oAhJ1OriaC8+{>vYH2NR-Rl$HAn$z5Wpwsv?GMW0@XX~ILcpXD-at+~cakE_bLtH8<Bw<F1x@xEldRUu2oG6hDomTnD;*wmE-#at^Qy_KqYPkN'
        'ZY^s48I=E!_sTl~luH~hyHuw%I46$3fTILBoq!|ubbvpWuhq8*>wo6GOQGzci8jnc5kqNP=4YAkyn|5LEVvxSHQ#6K|8i&fVdVS7uY^6jNHO9?rl&5znTKHL'
        '{&z`t031`fedxOR7x{mDb0+DA(Qfbx&EL&TbEFI@3zy(!mY*<XrO$TFk>&bHB47ph02v>l%}*~0v-D{x*@2?>vV8M5u&|c_`^!|2Y{6!FG=cq;>Fi8`<-Zg('
        's!XK38UZ%&d!P}p2`ZE#1Exj02?*_b%9E&x=*Ozn#vE|!N@tv`wM6aw(A-G){L{1a-~D}gGDpKwyFxP+lkchM-wFtjsV*aVNxpex6Kq6ZTG+nD^hy$omaNsY'
        '#qx8JEdU7n9`=V&CeMp6+XZZxi!77wOrdWe^pltRCdo*m(K7EqD{`4$Nca}n*mI`)z#og}oTROOEUa16(rCK)V$hs>@lzsOKumsIOL;>Z6Bv>8oCW*!XGnFo'
        '(>%(O&{E)d(DVDCd9=yz^z_S*3a_pG+?4~!lPw;mM|a;uC8&}ql|9hTG@S&a2F0L$^{pgD-%d$R3(7OfwM;6aBj-!ZAEdt{L9TpDtw%r@htzx|>7Kgy+B1rP'
        'S@;no!2Y^v;>uZmEWjKqF~8i&d!`{o@5dKKiGA#=Kc$@mee<+;5yZ=Hi6Bc)d6J9tEtQDeevKtyyg(N5P5EeRX8{f-QgJHaqXd3E+^-xf0A>F8cL9AeZ~~3h'
        'z3g$&)CRQ=O!+7`mO)UMsMP%${RQg5%KGsCedPINxwLp-Bm?#AVn2jDkhl)2hglnh9!EXL-FPyKEOg^`y*}OpZ!Xc#eGil}?hu%*gg0n|MPBWBq4W=_{Q0?`'
        '<R%?lk}SWB1IWb#h`d&Rv3@rCvh$}R@S2Bu->)3j{@GPpMjlaUV{#*hkT@of8+7HPr7VXXSukL$FNi~GCXXhWSn8(`(O7yQ8<h`CDW%v<^eZV2jNXyZZxWCw'
        'gsbdfu{`a(0P)Jemrw$BD6=Ux_d#!%WK3|(m5%&QeL3yYhD!8KqGRVL^Clf*P#Ee@uUdsz<=fRC;sKDdP%sL4D*670UIZE;!TX3e&$%^AABrxff7G8pgqreM'
        '!s#J5^W<$3Qj(t@Gl7z(bGe8zz#6A3TdAxZ4i*@_BEJxS*kyv5cG4TlZaSJ}WeVBAg1zIfUY=K=bOunlCdoy7(fM-scsS8x-z2XCYTfAZq;h$27W*6bhvLzG'
        'Q|LYT2L6w}?*#m0t^3ySbH*R%DmTtc%>c~nBn+<X1#9LFc~(`P1YUyBINUM~VCg08{_7}l>3^2psSOm?SBO8%Z7yjHkwE#;>gl2%R@#E{*GZewvpvr*g_-A<'
        'Z|pcah$RWg>w@eX(jx;&$DtuOlbk$Cprq*%9D#Wbc9Ep<eCCMy|B&cR$j*rdx|fiG?`>57Gy50>tqj3A5aF3_V9rvqCLUsr-6rr19fg%b$s_t9q&BaDyv&%Q'
        'YL!CD-<ao}zLX)9m~_|ts=Y=AvZ6Co21F0cnYK6J!Cbal$mRTFL2z0Y$*VW;KmW?;PVf5W$m?j4`9m##W%P9;t)Qo0ZYv0AD<N^BJW?#!6O`z@`!*>X#{Sz_'
        'ShQ;BrpQ^qt^wEDIVh9B^}dXJQRbkNmg`}sO!V>?<k0V@ycW7duo1R+>T>pYe5UI5#5xNa5tuFDrKc9T4BZ}r=<O!@EUOd;6K$s8Rr>9fDJuwU{LdEL1i?$m'
        'n-{oPzU+nA;xC9;<u#g>WXu`t71|-pgGKm5+|^9f@z*NQ0Jt)=$Vu}yfBumCJai;Md;M0u^zsEcrO19taNGja^crhk%0L8uzrZM<^_GPR<7;Xr_u@IePhUI^'
        '!BjX7*&u#Q`Pn^l3`E9NCRx6R!TwiY4Tnib1k#6xybPF9Rw%5K<e@0T65h+ihI+sg8cMT8!ZrjT-}f6p2`{MZP<RgOrP&rWyGa%j1Oko_kEz1u@vyOzFVLag'
        'g#G}o=^xm+5&6E%O0~#MjpkeV$S9ROSNAn2#7|&E`T`!~e8uik|5Lxf0tVFC^l7dJ1Jd`gM@`Ady(Z(uaw_d5mCTcM&kSIbddgRVU{o3_4JZ!YLweKXq#01n'
        'qh<*WP&@mpo8X{PZU~GYkgh+IEv+W>XYf#fH{T%w_xeiq<?gXz_tm~j(sM+b>v?Bcv;jZByiY(dsVosaNhEmr3fh$c7|k}QP2koN^ne~9Ds#fjg6KxA>Qw^?'
        '+meL50TYfY%QK#`sp~c49zd#X!6eDj1}Br4A7Ncq*8#xlN8nEJxeMjkV+qZC|Ku(_1<-^eNSq$wq@73?Z)FE~WKOdn^`098*7@FIWt0gwj8!j5{Zsoc#}c}M'
        'jnWjl#ZlflT(V3-u|pOqPnUy^N1%-YFHdl#z*hj~N{q#L{8aT5)r(Y@E6*tiDzun3>A$l0s9-d?q(l!`hy3^u7N%c0At30hCBo`iDn!2x2*ciOaGHDm8UL+b'
        '0SGbbKvO`k2a-_Mqs#;M9^1U+>ly{m1RDoz>6qk%U!xcA5jB;il0OY30{KBe6KobdkWRke;x^~9bf(R)!A9HzB`Ws;ZE*k1zE<XZXxD>kmQ~HhEl&|*GKKeM'
        'k}_~U`s4KCGDQQo1X7{NQ7CzWSyt5mITHs$Vmt0B$sw{mNKBhxvwnEe`C>uS$dEpl@6_aLgu;0(n}+*N@;H0s^57^Hspkv8iF~2&c9T46CF(7ddW*edyTc0S'
        'Khjr*e7X9?($zi60wq=~X*bAPNmPt8(DSbZ4c(F+$Mi!Ug%XuRiMDMUJyBk&?SlOK&*&Ls$Ulo@6!ZQ-6ceO;X{pmrI0ynkcrBNDHj<MB9`CWGJaa+I=w<sZ'
        'PSWP)P))E%X3!;RiLyaJ1Q$?<MGlb(91F<g$fB9>m#`#2+w4)N#K3|!5B1ywcZnc*trP4<$|7I5LViXckS&;b(lP|CUMO0Pq`K_<lR<gJ^9M51AQOHJSz>G~'
        '8j?cooR;7#^I?GusU8!lDWpVsKcrGn4Q5!(NeG9tF9iSp9=S`BToB=WjlqW{``m<b1JMfd56zh}xcSi-yalu(<q?8d#s9}I-u(9p!NOPhMBfSCY7)uO#8r5i'
        '3-&41tpCac-of1oFKA|gt#k0`g-E&wyA%{@qV*=xnF5mz{{cf&!mQ_=TnCAKNr2fmURjEZrBhc{6MK$o$P04Ld(j+`ctc)If*wa$URTnBBrF~3`#FV}3V={}'
        '(H_`HW5JkIt2hOTXa!2iqO|fo?`dFA_LoIcy3Iq8?;6i9ZI_VZ5pU0AU!F27LZl$;%v5#2(j`53--D#hLYRe)H-`|+<N3y8EBVc_Z(<ECM|l>^tkpFrE2wXz'
        'J)UVF)2s4dct~x=?ZMg)YMGGa7mf(3NKmA5EhLnU)Wr}`Bs@du=BS4GEsYrplOt-43GDA(mkS0r@RH4<eOiw-L~E?US;{3;n4ZfcR}y{J9@qtJF78BhcL7<G'
        '5Fy|YCZ%s<ziTR=xzs)p-6;0_*0*`x<#VwegD>t6pj;|(6tMZBewMu+3kFC)o6v(4KnA(=tds0#DkCN&L|!<>?j)>8qRJ9&7SCIAlH<US|A~}?7`TX17Ucv|'
        'MGl`b-0ZNESu6D8MM>sq#TwfSDwCX%z&VqjR={NCEBB*k_7l?Uq9hr>wnV34rCEi(R!$MGx(PKI?p=8>!P2E!wFO6W(}an7G^0zNrA?fmN~A#R-?8MQBL#Mx'
        'OaMM;fu8ZvV?7ROm6AhEac9zShgh~mp35;f3GECX2ZAI&u%`SDY(Q+Z^Gk%^<9mzt3$28CE!Pk-7{3hksf$gL*6p!5Xb$*cV26OS1WJIq8D`V03HeTvhFVb-'
        '-2MT?fqp<vB1fM60{!l1DkeW+l4PHLc+z`a*qvo=Kw?L43V2znc#rGR<@eYiRCixsp|A^al=9NSbjY^mwJZ#1DrE{gq{wn$(bo$>)CvqPX}kw7@X(FqyWIR9'
        'F^-TE1B@Q!j`QdYh6mEJ!?h^+TrkWNS;!_TMH&#W=UHGPp8?zB{N6Y%b~&j@w{z6Z%4+mtJI$ftg;ZB=)Rh|Jpi0@0B9y&EdY&E`P!$R;3rBr_&^42(o&bXM'
        'L@U&juk!j6yilH32Jcan6uA^N44AZV`+T{jo&LS&6N`jc#P|^1d=KsA&pe}nDoD%2cnM`<;5X=7i=8DM!Gju@b}j|eyQ+Y?d53d%NOxkQi3&F9n?Qv12f0gL'
        'VXFD_7V?O%^O+~TA>fkk{SL**zsmzl-lg>C`hoH3LS*eF(Cy5@Kvw<Y4iHV(8P>XxIS_Lo_qOnUkZtAF=7HocOEV<HFM=KyMiE)0rw7cx=)-Sv4j@)ZU{an`'
        'o3JENf%_$b$f=r*YXPGUVWR-Eehft?YYxV_)YM49U|kaY<m(QwV}!<}6JoQ#*4;=sJp>5Nh{_|d38=H>-LV~)nXXGBuNE=8=NG;r(BqhdSif*jF;GwtQ3dlj'
        'fTTPw96|Ff>vY;9p1~l!kn;+}A6#z<Dut-ojz=l$rQ1}>OF=-%utHU{%2}KtTzgo?+##3k4hz0w-U53$_Ep966yed0qv=+j#=z$OJ0Y`{f!mLDz<cnNB)SYP'
        'Z%sjEg+wxI&zvuV%<6}hbm@RQJ)<Fc5y?jO;FghJ!y4Qrzo(Ay^$LM$5pRQi3E?Sq4+=Bsy!aFLNEPH>ImC_jBg`$x)Q3toJjr-)0`^sk_&844C%Z?wEStoC'
        '7uf-99AVVVp(6E1xeICwk;(HK$j*qBRdPS?@H`P^h+t!5LnRVHz&O!aLw$jagD6FO4?;9-@cU=X14_(u0VYNCv}EnIALMvI2B`G}G9+gSv;dS$n351EX!t{!'
        'E`2FrY{0P&E+~4@GJ)jiM_UHOS&|8(1x|0k;^mc<8`&P&Z)Agqw5xrEJUD3{%cRovx(#&ch%QmNR6Nd-60N?0W)&hLdP2TUgIuJw6qkT;6S+;fT@OA5Wj)it'
        'EQ3CBlEk&lIp}fHncZTm%t#|87{wtDca&s63`aNz6ARW4!b5BdP~vAq!hR<1??8NyZnzF?l3enb7GDet2im5Goi8jJ>nq@YSs=&hPKSl-5?6;~hD7!7Fe!tZ'
        '2a=hF9AtJ$05;A|T#Wpg>dWDni;joqBJbcaKY!SeP(I$3Sou-xLFE@N^b%bu5`pNu34XETZRG!zf=?wu1vHH}NYySjMf*dVxxb?>dqjzr$QBs?ChT~^uzxxV'
        'sq(FEQ`C7>K3SByMx)DMY;WpW<L4?AU8wztcFQ9YyQ3WbIjAgjV}+sy618ZQf$FHyIFm(4#Q8vRMi^S9sm7+EuMf>t<OvhKbfaC322)jY;F?=hFnJN0C++Wz'
        '!^~f+Xb_+S%#^B&UrLf@9NkU?>pTSEAMHVh@F<OFquj+XMm@MKV6T!kAd{jZXNQ$31@-S9Ebv73y^3fvBk6=hu*iW7{liyIG*BV4i?BHYR0wv(%>q#jsyA{3'
        '3ez%19e~SQ&^(mBhvyVIDPm=bUo__?dcYG9m{8+s<zjb5=5vU?0(R?4Ld0n&c%t6~7Bh&!H|d)r4MWBXIYxjWghZGukYFy_GBoOQT1CgZ$i2d>pgj&(K_Kuo'
        'RHrj_ei97=$!yR-!6N4@n-x}1F#lF%z*4y^bm`&TOUKGzj918PO^~8@itiO2k>97k^;sXMCjdKWHOegIY|<$Pk0T6}&y4PoUn?AvS^cvRScS9Iv`F)x@VX!j'
        'pj|0cb}q)hEE9TAQ<vo~t7P|;2Axyb8OUv*^6q$PsgMF<FM7M6Qf#6c;u7Ht(T-i-<!=-CInUq_{z9TF2lSLAz0Qz1kv6QLJ^~|=gkXvSiYNO7;u!uD$Oa*w'
        '3lVui?!dvD1(PSspV26VTgxI&GVuN>|7a3Q8<~@ue18HcD9_0U6LF6I^DY3OCy|hbQOK-WdN-)E{rnAD_bO&3p3Nru6;MT0Ep@;X_XGi&Qh6yszzp@=Vbc1b'
        '*a#dGHO?_Bdv3)`h9Y1R3ez4vN?0rY*rqJ@fe_<%AR2Oh;r;_4F9CL28Tf;h8Q5B)X<Y`gFmRfn)u71{Q8x(~9o)2(wp>W1A;P1t%bRq&{7rj`fOMIZUR^6Z'
        'Hj-TXfh{E7aG)@{ebL$xa{%B2{tJ5%J<sXP(Eq2b)K1tIjm;&*2xXeK0F01Uk?5;LZry?==L-qoQCnynXqlH|f)ZeE0Mdj2ivvZFrsIM21B*#p`*_?N?p5iX'
        'PZLjjr8YU1EGBeV`C;RhKvlCG3qS}|6`r>U8k6aSM_+4A0w+yyfAN~*055B0%>FzM=O7fXvS@Q~o>3Rrnl!4w8p2T^o8+hd3u#Dzd>wM;Wi(%b`;fz~dL;=i'
        '1A?i2*90P1d@K7)oN^}G1_$Xf`GxAlJzw%@xzVr_LGFs;gKTVp+g3t2I|polyQ0S<EkL1+FPu=|NrOGvFg&AR(PyzF<C9SquVvc7xtxF-mj{X<y;kJEU>1B%'
        '=)rReR+!Dv`4wS0%FMvpyw(wU<^~}t4z4V#VW+mBr-dPrC<?+l$d@{>Z_=f*5{c(v><AeV%T#Q#01($*>cy3+5Yj4XfEux&s^QZfQj}zdJp+sctXw5~MaefO'
        'm}%g(i#D}={~|xfQcI~(kil4l%W_CDw!>leJPxA2P)T=MjVz*QsL0QJRU(E%*?<^cD2Mziywf)E`ozd|hbB)oqf6|FejGW3@_hUdM=XI5`4IQ588%W1b&cOi'
        '8KCJ9(B#Yhc8;vN&N*`VEvRxLg4u(RG==I*;wA1sobr!gT_!jL3_R*EuoDT%is*Ug6oF4t2EK(a#B~)1R4uB4(gn_jTZBk3FkkU>5X&EF1Q1Lgy}oH$S8dB<'
        'x)Ii|<bP$G25&)MVh7p}(X-I$M~4joViDGng=NZytaBBIO0-$HUGNO><S0Rv{RnX+L35Flkh?lU`ISYJ&&NO}FpcwFv}iMfdU8cCFNbT2bYu$Qqd=!9x2CAw'
        'qqI~W0Q%nzht0Bjpt8X13pT=}n-w9<8hy<CPGO3+BRZVvz3K+eF(@-MbUEa4$-+?qo5}LlFp0pcct>+|2rLZbg|35b{!W(8a>koWOPuI@dg14J-)@3WZ>;YP'
        '5;oo_?~ET&6Q&0$w8(iz=Hju746ZyWHt>dU$AG3R3>08AlyH7?syBRCaL=?6yu!&!TmkfkB9Pv}6&xadc=Cg}6zgp`sjXn}5URyri+)mq2M7sG)ds%dCVDGD'
        '5f-Q!u5ku+1%emJ<N>2+Ibaq_CQL;^&I+B>1h7bZWcqmUZo+Gspmy4$CyClZX;TLkJ;vU%fb3qG!NJ_A0kTpAIec(ZSOazv{~SC?Q8N2SWw%aYQv%SN=2iLD'
        'Tm%(3{0Q|dN3}utj&e*m4mo`NV1<^gfHmCNz+5xTO0gnB{^oV-5&mjrcq45_3gg!byRuxHGp1F(Izyu=e9MgN1Vqd?gOX_dC6E^Gd}CSbhpgML1(A#dOw7nU'
        'FksJVv)XHT5GECygTg6GnvKo@g&bMlPrM%JzWES9c@F2GaM7~x?=BOn<ToC9%qEIZ^g$k|jK4rpKdUw>@#4uURByG+LFGXa&I(nvC>=eFB~w{8!6EP{1y>_&'
        'qGQJ17}RA6`yjC_#W*?~s+L(vd%z=skL<LRB#f<yUBIGD{P0l1pjY<ygnQ>El`{I?aG(-J&x25gP0qUDaw}X@FM`QVvD+-y3TLVx%1F=_ge`)|B1{1xu}MZ6'
        'tYMB!#T(==HO0&<h21}$%Sw3*t8!QlOO(ATJESpUSa~VzMTK%iDv$J5Ab5~%`gU+A$~F~zQDjxy8f<jw-c#}|=+o%Nl`Dk@v!Ul-1cIk|g9VD8hU+fL)*K;-'
        'hS@|A(bf<WDTv9qmzO8y60KOQ;la(N*@<UlEN93D;@NdPQ2S{`vGESi#N@+&CEr~NR42@ze8EKNC8`~$EvSlfh~-OEIs8+p__N?|{^qd4%H(OYxV-u!-cZo5'
        'b7aE;b8J+TNQe(n^dR5#j0B1x#>QguPEP~b!D3oAO^7t`Xqn@~GH`-(Cldhu!b+-83W?noCY`g;pa413Be)0|<&l;%>H!j=*wjwpFzH`<nE2ggEHT-`7OpZS'
        'J_V2qjEk&FWHex+q}`Sjm<!)pS_P0Z%8twuJp@`IBqNe?;DAnbLp<8b_ME392<c{Q7exmM37um+*mR2+F+%Ku@PMId`DJi15RsC0Pr|k&>-2@-M^MZr5mB3$'
        'VD{kRh#Ur)e+J;pN4Vk(RKaP5&Pip{(89xK7CJn7Au%0V@$$qrWs(*zj%vX_qE&d5>vGxx<D(OR-HNCx>0>~7pyR9(B7`!;^yv`aGz7%qC4n{Wu?zP&K<EGv'
        'CUIMcvuVp%O88or-f;GZPd<_N{{pzjya|O(^r~eXK#I2hv9DrFyrm;HDX`phEb2N0EyiCE=zhr@S>P=}*IwRJ>`B%AKuhX84!{o0ccvF77dSHoVGkYlCYo^H'
        'O7KvyTsD<AXIwfM?ZAc=8>v0Klxz=7OZ3M4Y$M39ss&<N0zAy2O_E*(EUfU~1A5p5r}Wekq8Yv;n~wCLpGqs&W4#y%qnE_$X5)P)CEy*Q*X6Uj$)E!-F5y6V'
        'T-=jd4&;ZsB*?JP=y4;1_zmnUAZ)OdH-w$o`fb9-oWrKoPtQYrq~HS4JUlq##nA@5&VaQUeIa%PbL>N8jPv%+obHG-5Hg+m&}XE#I|3oJra~X4N1O3}SfogX'
        'i<!U$d38y>L2w(u5EZkZ@{J>z#GnS)MB^8JNJOIW$`wQl=X5HRILBp$C4hX!4gs(o!equBYr!lFV5=<pz`~gaKme4p(|=PAl8RwXw@CBU6REJog2^p0(PKFU'
        'CZF5|s@S;#MvV9&vuu*Tph*BO#_X@OB&Ni|trP-2rsrkiMsFG%5MrhDKsOkDYs{nhFKkTxwxT~p1d()Oe@uP?3)p2o&jG7t<ur+vCPMlx<a7%rT<Um7JCjBm'
        '1!3892+=;^B79WAlKG{<z=1n03{WOt!CF2j#FP~ae#T;1q^%W8C`Q|CBm&~tMa~*MkWElP#EcMSz(<lcz5yv#w9^^4wN<3~TX?&&ptJg6;B|$t3Tm7fi=pqv'
        'OB?RELMjR9EywUO(X~%8M1(kuZ;T8kzyZxaO5Q!mF-RVdG}1rhe<!`K4JeiI`&rA9X``788h%XgCb=+qWDT!;&#T0sat+7(9S@;hY6^@pd9AoO?qUQ&KNu-G'
        '7J`S=k)#>nG3^WVos~IBHx3k_bDEF`_uhCxIz9y+07N^&is<j*8(?68$j*;!^^C!gXMqF;`XIf<&{k!Jh`qBpIT$1YhPanPny{D4!OdUaxo@Lp@F0gD=_Uw3'
        'AT%j#f@Y~cNw>q!Y+o4RB|hMLcrZ<CNH#>V!~iwAR{`)YQWTMPdp<ZtRW7u61orrqC2<1A#e|6q_HeyYe^=;fJ00;gmEyK=>O+lcgxXC74PoyRlLBOfjV~VG'
        'Uluc6q{^qEh4=n^Z0eQIcj582FTpnvKJdc)J*>`l)kw_9AeLy%Pw!36503FA9NEj5h{zPPcqS=ILlT!0tXLO}SEcz5hr@#XHEV|u^(>4Ex&tB;WQXH<8x2XR'
        '4Pt!VK4CtTMWJR`Sz%5=U8ExkFjGf-uwji{Zb$lKXw0MDlA%872#=kI4XR3#rbrk4;F7rlF|P2y?=}m>4EDN3PK6Lv3eP#b9VkcvF_QRXFGxJmTB{ibH7q>H'
        '4K0VL<QP9=VP?AO^qM_}bIlC=5$abIUu&qe7D+Gp>pSHH`H8l(@KS+Sj0?glBO~!c!(d~DUR5Tun1T}Kq5G>_FJs5j6uCj#wSwOwea4${Q*-k`J`b^3wns;e'
        '5uCJIvrO}&vpF%jlQLjc)*<|CeAJmwDQzzBlb9@qag8)!5$iDJWJ>Q$k!j>%zMfW5c5aWcLPp*V!BA$I#(W9S?e}-SVGO$phrASH*TgECQEGFnuvPL^!}t$s'
        'HzaLM=zIml%r3g;(u2X^Bt1-K*{$UsIOzW$VG$&F2=)78L=u?dCUV}Ley{&9beF2d+VEP7=_pd9fUjbY4U<GrTM`h=jpq0VfqFL7*l{q5p&%SAm_rL5Xfj`i'
        'a561GFWd3XeR2*nUW56*CK(-K9MSk$kVIv{&6vS-M9=HJ1tVmmm;#79y2Q#vdy~<GIz-}#NvwwN8O*%$ls*WF^ga(ZrsnAw?&mOhTGe=e#$F#1Zpw;tZPX@A'
        '6=8~#nAXzD$E0*KF^kItjEAfMhO49}*a^~0Na6b~Xgr?QQ!uBJitNH|-J=o4!D3_pXh1`H1wT%@RA|9~OPlyl<%h))fCH0+O6-i?&y<4&YX7dY%#gJtMi7dj'
        '3XJ}Zfoi@|b`=QI>m|dbGcSNUcvFlJ_Uubd=IJBAX3of0-t8aW4Am*hca?tP<-0(rWIs#2hnXetWpLueohk<qzJ}d|J{3HBa!lYXpGu%WHihZ+G)X&ahQ*W+'
        '%%@4_Pvnp*#Xt*_fC^!VgAi6IKL6t6nd2QK;GjjV)>oVZJh$-&CM=nmp-<~$_T?-&(M;{OM+%u`svo4f<uTud%&6Q6oPkJ=sQ_fv;y4o4Di%IF>L-J}0K-Rj'
        'A-==Y;rLm3h59t9Y$%cs;2rIu1N_0Jve2WcH3#Xo|FvaX)LnpdVmW}<_FVw&IdV1_=_D93A#DqX_T|BG-^HVqjy44<oM72|6JB!|t213u;BL$}h#=73#K=6d'
        'd^Q(;Gm;{2F{=m&prmQyThBqm2vH7G`IRY#;_c~O)*aJu8RAOTKCN=+(d5QQ6IbO$<nkNH2k~qXu9Yn@g_?oK`4Dt=eQ>5ot)wX$UU^eYuUW;96sajf+%OiL'
        'mGFuKScnqU)RKnP6fE;uKm!<Vywr(_3X?d{W5tas4z{&S(%oam7mmC@=i<{A1FJ$}8(KjjKS8Hl!um}iclu2<4WP*hXJU?#xM+S?IS-=EmA1$jag8s5oA3=-'
        '1GvhHH{yVr13KKZq{57Y-ot<nAG<~D-5BaZ`({%0Bs0tr*kJFt$ixd)E4)V>Wp&C_aEGQaCCm~yc-y3ed*~#^Lz9}q3n`QYyz^bB2tzUh15IKf!bk)n5*XAj'
        'nHWIw9=((!L`HHfV|R-|1ZTH|T7Sx6J9wZvl};E=GdY|nHxb$`$UI>=03av<B}I~nl0^w9^hNL%d(cp4Ws(G`9J->+^~MbT0X@aIdV$CgoMBR%wSh^uZib1<'
        'jOSJ5M`TqC4`eO}u27m%M&cz&MJaxA2%*UgF}I$i36OZNR1d2d_dxB2Y(VRJQmqhc2d>{vk9ty1V&MFRQ%f}2ggjjQ!2xYr)I#*YZYoT`7ag>@Z%~*auM7H2'
        '`xUXqiat_}li{;LL?p3Q1K}_prCWs7QyRsH?dRChzEY%yo=Ec7`OzE{WI8&?j7Lkpos~t8dj*XE<U%q59x)8+sTrc6)E&`^nWh+c`d*^PM88?4D$X&Z5wg({'
        'Lr27x2+uyaGY}KYqsMD#tY5YmnIV{4P-9?D!w(jdFua;DYhZfMCRYN{G7z%T*=ml_urym@_O&EM_@0myWK3^F6B0It2knw6y*vEFvUd*~KxtC=6WJKRJ2A6l'
        'd*?}rYK7@Z@V+HA#i9ddxF22OSVB)45P+7hsT>Q|Q&^p|Ow{jdi81MzUy0$G?~Wzd)F474CV3bg(I!4*W)J>V*aRL6Q%iQ~XEQ+~;xmYl9zUTvirLF)lj$J<'
        'LY`q~2$1u;TnfH8eoaYjC|5tq>7robKF<;pb4ZNS9!AGf6VjnzexQYpN;Jkf;t8<IBs$M!2`Ucy@1ykQj;UP>Lcl$Uj^fV4hzUYKhRP{ag@dL$^dM9ca@d6y'
        'nv>$#<m+&7Hi~fSc6sS3#+3p~<aeXY!f8DPESl3hQ%rw%VF!%Ovn)VA#6#;z4_e0uz&Ieducc%Jqzq+jtf5t=onw{>a1KtHOdn<t<WQTfWm`VZL4pI6iA@MJ'
        'c;rQJ2Qn>n*Eox!CS~#yY;uXTc&*Z9p<AY7(!nWX)+t?mA(CZi19{s5-O}XRg6>D7eU_bo#>*dMSV1TYkPOY&`4OHC(qqD~5fuX)DXFxQ&U#Fw)sf(#wgl=1'
        'coE~J1wJSa*I~pdoWmK#>5h?@sO8X5lez&RT9zr4Xc?II8FLWD%mIuR&0;vVWNiXY(9D>}vIuj+Q|@*8CDlCUq-s=j)c6+eS<LODbfyzdIVBSrWBh0AIkby9'
        'QwGfyGgAF;t!mH}v-A)*L+%v}@rZG=behEKX{R0GYmmfFo+bv`VNuJRrbUD;kulM~X2_Vr0Gw!yT!0b0$ZU%kI7$B#2N`Mm7!6Y-p1b5K2TgZa1ke?fah(G<'
        '3h#zh6?lN!YYf}Og;3RiL{bEVo5Xes6&$*;e6i)-Xn7o9J>QMGSZdIXY;waKe>)_<rhA5Y=@F^Ej2PrpV9qrOjZBB2kPJ#J9nun!SR=MUJ}}|lZ8$0i^JCMY'
        'eoUsDXpyX>-lB-1dA7xD!mXT98I9|h3LAXiti5*}4^SCP#!fO%@rTR^`Kx%gJiZfzY8K5o91T8{BSZ+Dgc{UvHbSu=FfKqQ>d`esS4mQYBd!SBd`YkA!P2cv'
        '!K=;!Qqy$b0~ngM5rVTNQ3W63Nhcwo--TEmj_A?|nYYk8Gc0k|k)Ju5eHog>EVQ;fKXi*z>;+j5E9V)=?7Rv(0(iyD={?*;1ykn6AwOg4qCN`Y&B9zy=2?}O'
        '664NeJl?9GTf)1K6FbTD4tSQ(XK@;3%Zl0=ZF{0dn&)?yLRJsQ&39K>G6oWhf#eE#tVF0bz;Ik}a2uP%As(|a$g)s+W^wRbqQm)c>XWL9U5;Z2-angA8BzcY'
        'K~>*n!cFjU9yUy~%*+Gi^xT~RpG*@G!?zUU+Eal4+dKdGn2ZfmU{YIf`gSY)JdZtMN{LGXdk6OVQjW&O*fd8>p%J#0IQ$ay+7#1j_ENut9UQA9niD46qXV5I'
        '9B8r{@zy#bb6@6A@2DxIZy&NP#NPC~WPqP%BdmI){AH$w2@A>+)cS|$VsLuIrxS4h-H=#@9YU{WI*U{h%mRaOg$Ig;X-^PhP7esGXs_oG3oTfYt};d`>SRD_'
        'XmiqJh=DmNqTeAXNVo|>4TF9?YkLyB6K=wySdCY%hFCqyA*Bj~nRua$M0pceYCu|K=ZLzuWXkc{g4754ttxO{UA%MA+D1zPn9)O^4wj?1_V^5ji@~%IFHsRC'
        'r2jZHYD+p^+ltqcXi72#W6Wzy!FiB2)`6KQz=TXE#MYbP*^uVc<^pL2s?jjXSN{?o6H<UBxZ@&`;3UOpfP_tZ@q3^M0Jf9r!(jAJG36agRhc|N>5e$ji%Kym'
        '#uWs;98AgMkkz+@i8rU{A;ap(GlQPD#3*ke#==8KH_8JO^IWFzk<SGER7UZle&69b2j@=aN8@N0&0HDV2oGVwIb!-{idp#<;1Vp445$oLsQUMqG{lfBQ<Q`m'
        'LtD5$ZX$n8q_({AMPdrHcH%4qi$gAiY7;&ILz!rxi29B6G<Yi8q4@(w*AOouCuOx*SOA-tfvG}v2-cC+!&)pca|Y^C{9vIq9g6}eNcZVr9&3`k9oiKQF8VPt'
        'GJGNt3BEkzrA37k9v}4La4Hi2rbMa0R1h!8l60IhzjFfxPU3X!PZP2!1QPhm<$*WDZvj-oQbTLCEjn35q!MYzdVpgIP<B_;l^h4vKfu!_yN;SR#uII7%-|ab'
        'mGR2FBw0gj4eU9>SXAjMU~l2dcZh7BAWAb};ry2p!NR?m+%-IYv`-K{V;DuNtOdfXuXBub7nuYRHYX&nNR&liWPHsY$J#2|qlro4Sh)oHsJttBF3fU*ASy|1'
        'ijko!uvzKj7ik|}!x<C3RfhjiZ(!wx=u$>!#Bf-i$P}Qmf>cyou^{}A6bQkfsYbtfdUsSHb@WplcEa(l&ATxS9`3H{zbH9yp5<~5(T!!YQ>MpZA|-sf>0yl@'
        '$oC>_6`+%hzr~~tXQCF?njv6XgjoWRIY%nx$CLIn>DSWfBtIx)H;%h#D>wKC>Trr}PK>2T#3~l-BwyeTG<A1T;^Kgjd}R`HOr4uNcu_DCcGS_5>8m(qgo&vT'
        'Zcs{57*c%b@M74<oP;smF^S2_F~x9JIEZ4nLktQWmqJOR@DgJ>V$`h%IcZIh5+<z2m%ON0?J;37=2;3<jYbUhIHO-o$R3ofdl+m}*~^T)u(+BL&b?!2AroPS'
        'Hx|dUyxBb_2cuxvC09Xq21>)AL1r6D$7aTV0e~2$h!|UgEv60I5R-w=NbO_DZDNvx0KHSVMd3#TuX`3J`NXn>^I?Zf0ofUD#=Ii<Y*HD91v_gy=seoF%t7L#'
        'B$g5=sy})<(YX=B7lc&sdnFMgpfEEO{EinZlj4#8XRrr!=7Jj?;n)>DB$KW><{b}8+MGl!bp)gKpom??q0-`U`5p-qdX<pTWQ6ueu6(GBhhE!^Z-bc%#nyn}'
        'B9w{u40Eo4hK^YV2L`%BBt=`}C9`D1A!nXY{Z2}>+$iEg!5I85o!93P{9p)0=`;;HjG-w2Tw$(N26x0s%M!}dL*6PwgQ;Y;7=rXpg0RB?Iyg#&MvV!h(dB}5'
        'FWi`Lp29R5Hd~U>PT~8+^yB<aE`?_c9cMfigyqX<tpni?D@|U{5q`Zy>pibJMT_ab99~FClq`W7CFXDJf<^5pf0<uF=3N^7Z83B(gb$RAGBfcpzMT;kCdPX!'
        ';Rd(~^iFtG7_(uX6Cc*`roWsQE3%@jxVTryOm_ym6KX~b4Bt>M0d0z-JlaMMb-q#jB^WKh_@+at=ix_jAPxZ@)+o$=M20}iM!l}!O7ZTNW0hHWVJQj?hSAP~'
        'r~9R&dzvtdnM#<K0vZW8JSsn)ML>?<9xi`4)vwx?VMGvMEkK<}H)GNg<~zr_$dndZDE9DpHSuO3MAL-xg><YsHr2>6G06xDy;!xwk6{>)7$VH^T^6Psn=sn3'
        'Tg6L&^LIx<AO&jVqF_f^+>J7mUwwaUOy!XyZ3}C3=E6adRf02Ip-55JO$}}6SYj%_mj>byyXP28fJ#w4!l`#jU*}EaBaxmWm!?B5!`1>BM~#PBWKtUv%m}9-'
        'yT}5A-HR|C27)K&@1zt^?{iFXQ-cqj3BXi#DZO(H&}QH@RI5p+UOXCE6Kr2Gx=KrMOL%OhKQ(=LRP}45Mq=s|W6}|q$1q%(jKV+;GNL3dtic$zp!Gx^Aamq!'
        'b$%R5V&Ow)3rAP<V^Sp3YoQ?kV5Hx+P-M~xp_8R(B#l5=my8t^0o4v`BY1{hq6rlesvV9l9Q{H-U=kcIFu^*L(Fi2z5R(vL&)Rlnpwfy};UQPKg`GG2U(D-8'
        '=E86nQXa|<wR=PI3&kIpQ0kQ6j6pYJY^@XyemX`uNFu2ox$x1#gqdNz<paaafuAw`TRN-Jb;aNlCwy^f-opBn42D^(lMcJ0Y9M4Vr(9A`?5oM<J)P1iKzLlD'
        'x5s>Mm2pHlhEwk`ML_m3E%+e717&E>9D`Y+Av!CyImfbcr97Wwps7#-IG7lo23KF%cG#h8xVp+rZtM(}5dJZIbbXgSPvIMgPEme_5jf3}9AoGOJw(i7OaRT|'
        'a2!rvQQ6@#BSW-UB=DukhgC3z<)nwU4a{{j0T9;5Fh+`K)#9yi7X#@yq<)(pvLVb{r_e^1n_-FL7!ye`BAG+wpMnjwOP@4|aS$PB!ym%i-jT@T@&$`YpXX!l'
        'fd9@l=Hp140A&W7VHH6nl%H@7L^OGbYHE#Y8QKY+iL-)>P+tsDYL*IzCf0$9A7+#Ead5$b2mvf^NmGE3HZewTmRSeB!FOoU*i)b#6cji7SHik_Qj>}BF^J~#'
        'Vmi_nh{tb}BzaPX*#t_phA*e^oA)*Bji@-bDT{RAhzLX10w2^>M+j#GKjCjA!NrycMgY>{l}(AgV5mmpRYvo1obX8Kqew-9?~Ki1smNpk!L~DEJy;5+&7m9)'
        'In1|5C@zj;G?ZEC0Jf8W892Dcv<9fMqNcX+tpo8~(>tTDcxI^J@xsw5Dd|BBhhru-nlXgWLOf-QC~Qbnhyi;Tsz~@}NYIW~!A9ItOlc1l3hpUMk}A(3$$24u'
        'hy${}@9?&SJS1*DC@|p22Ma*Pu3)3)Ux(AFYKrHWl$S$bnANZk@(k1(8GHAT@y&rmVUw(0QJDYu#V45Wi+28*_({y%#q}-pl8kpu%%fjLtOO1N9K&dDo%olJ'
        'n0C0+3{X9Sg?UR%C&<E|V{`-r`pD1~76RFU8<PbK1mBIpZ1Atdc!P16VTZjjA5Y5K{V@?EVI4o|a0NtW5Z88@S&nkxh{;|2ZXv-jw-+S^e#SCf$?H$lG4MzZ'
        'nGS<^W~DL$f)WA=$|t~s$j-$p7s4tnwiI16QCcLXz%ii9MA-q{9C)<<a7!v^M___qB*%|1x)_ZV4mvngiYMQU9V8N!to$VSObmsFCozfXH6j=k6KLLdwTghi'
        '6TSzWveMQI)+V(zO-QjfKo&)zLzy@0;MicS!+4!dkmv<UJG-3YSLne^(IFU9itYlbFp-YwaD-E(#voUDXc1)7!2*pbHJ(^_ZZGT0V>&=)W@4)tVK5Q{OScT5'
        'AtwxT;mON6T}zh49K(n3eL%M>9t>DP9RY34S$R~*EJ7g&$RmOY=6N!XX`h8vvMgcF=4aWSb+j5@--)&m)`Gjte!!Xq`X$-ODt<j{Ouj*mAd+#KQ0VxWS*(+S'
        '=;;Go0V~XlppFbpz_FVON=IKJTRq^wF4$g3cQH%_nTH`{C~9@we1rI%_jg>pDJEC%h@+H}LDh&+E?pVndSL;EuW*{x7-7L!Vu}omDMe+uLWafo%IMZEDh_01'
        'WDZi0dazJplIzEy9`ONy9EM@i68_!g@5F*GP$ovwl+_XR5GH+4(F>P#-6BiG)kVy1EE@M7-@u#lBC;=7-3x49XkAhU01Ys54&}$9-DWmOIESrb^tGa$joHaL'
        'Cyk|0;D7OUmr*T2;s{oqP8iHFwgEfyz;T75Jh6w<4h$gHfq|Xj^G}8%<C=mR%IGK%dnt`#3My74<V&LJ!uE}6(T_QT(!Rov3yxpX8TByV>Am92%ON8+B?pa>'
        '1y7_&N<ZGUr|H=FqWe;ZZO8+da;)N0L`Dq`MyAV3EPn<nztZVtgpFX=bc|MxM`Xz|IF3C@bR#2Flkk|*0B3rd4n=<$)3Bz<d}KOY!sBm3$AlbRhXgR23^Hy~'
        'HI=VO-@@3_Cn+<T0-li>@K+>t1J4SXY2@qT$pw4rVARR<9*L#P&dUo^B{7VjQUnOrp9y;zCH0P<!2=~(b=CxJ&^Zt|(Y((=P|iV-7wh*Jy~@NU#D0tN7Px+|'
        '9WXN31z0%(!=Mq5{kC{igx+IkmeZlFnmq`nq-jhhlH+cHOn6M;L?!LAFs8DQ9?ePWQx6bxjGNdQ9wWz$he{?7!C{bn63vlBR|W=?^o@`etYHL*M`iimv3#=_'
        '6+NqNW!-}uL*2UQd_oex5P<n7b)-4Q4jZpE<>j4)poRVW5w8CweP;t(piLO06ydC6#~SVd$daV42rbAuQ=0EO3&6Kyj%jF8#_&{vJ%M|-w#D=Qa80I2ou!~c'
        'R81dr!+uCcba9@MjKt6q5os|jV~$KwlUkHBKsb=?4rv-K;pc&~^)^X=ggiflA25`48r37@PvLX0isgUII|jQ1z@K!A)f~i%jbd8rKB__#Lg?PIQsc08V7}6('
        'oEiXBV;qZz@$$}N5G?iqK?T?S8s-KWC=Sy#;pyy*)56;lQLg}@l*xd46V|C>#fo5>t}I-tcM51c;S6vq%Ydt>`f%s)z<Efc?J;sHMvY_Aoi$}NSQ2cdBoibj'
        '_`O&KWic!Bhq9BC!(y9v9d>~F3Hm`kbYz?VW#Sv1xJ{@rD7%(mHNff;yeOu}AvoV<GII_GIsyZeWkgNNI)(-x)`-&ahu;a-L>ZG8?YZvJB@JMCeg`@LroesE'
        'u~A1rTF1i#QL0m%`6BDU+(sR2$VeX2Jf&9fc;{$f0r9I7?HV&MS4{S_Z<px~B@7vr_7@^&82L2y-}wNB6${X~41fu83o8sutZd>+u!T_^W4preSL*T&X$DM0'
        '&1xA=vxObFnuOw`xPh!a8YPm!F})%v4M`@Y;sl3$#20k<5{q@$4rUTE$R#VMgcK8D8(5SeBlK37uYw($^bq`6t_=LaXt%sKj15;jm2oALk<`puiSfNl5a<=X'
        'ULhvNcyLp%463voUfY`5?J<da3YP<6B}97%>nO0%EX5Y~LY#q=zS51Nt>B?+i4<Kd6{x^)B{~A}FM|{+kwCQ2>&VbaoT8Ch%$wTR=E#1i<YDTUb<7;<TIfKF'
        'z)Vopm~k?#(V~-a$SV*mD(Hu+lsIB+G4nk*8zN1kxd0h;Ax|+8eIb1gC$uCbC{8R4*kE7I>H-RspJMpnvb-~m{>6eLEke`BJ!8XG0VGPMf`@ngfqjyx*&?S^'
        '@SW#u@7jStYbn&S%PN|o6z&eZAqDeu!b;_M5L0E#Sv*GSro+VV7UAuIME#vzd?^1ykWAcrhc`yS9v05!#~$-!{YcvJl@om&CO&x3Vr7`#5%l-S0%@^{ke4H$'
        'ZD;_|i=;N5?*u>tV?$lX;Rf)An9n8ScIl4tjG-Tih!m9+#=7AjY62aAdSG1vYitv|&TsAj79xQw=Mz&%GQ-Z#Rs3*e5wVW9(Ayk~m}LRUg%Tpi0A1<n@h~BB'
        'qFs8|zyV^;47y!R{CE7305d0Eg$~&w)14#JI%LW{xiy;=yN_AN)hAT&<RJ7(7p;Xc2=O&d8&_CrF?RzG!da{#E$Hpc#Iku4&rbX-cxp^D5;-0yIGDs7Lw+^?'
        'pRiLRV#s{*IXvx&ur|@l6m1y_JqFZZ31fn_uBZ$A1V5BW41I<~1(n`0izO@?UN$7l=$&B%(q)n<+-=0OCo0f2SfFAkhXq=!5sxW{bU+!vMH3rp3vN2n+@6@e'
        '14n#O$0eLX8OAn04CKmQ--@NjF(FSEXe1ofLnN_cV_{-e!WiKL#D1})zC(;nfQ7?k2pNwZ-vrk3j)Sv=xoeE@oK(Mv4hr~o3;Ce>mH0sb{E-7SdpFfMTn4#0'
        'ZGbTLJW80DbgL;QxK*gV<eca6#&5=DcNg%=f*zHifoJJ^hd36s>k=TL3`(XbW#suHM`TRsT;Y$yuGeAXEA0_4ek?|%>cG4;%p!2ND#1n15o5FkbjCx9a)6YO'
        'b^8xYhAu%I#o(2;3)XVwTi9|8s$!toAr`!hh{v}ualVNdem{a>%~?9j4D9VOn*e1eB6WG3K^~#S6^C&7J2CE}AAm8XxJFNFm{jJNG%vl_jX6fRx$f_J#xx%N'
        '*p14=G>0ZxM70vRyY#)W5sgWzTP~Y(F)uV|&5WfLI#f)~!<>(4ufm$iVJ^GyxlMf6*vnfGTp_x?YwFRx0%6DGQ`kM27KQFTgssAsvY0;x?OE!@74IbINnYFT'
        'V$*<}1rJEtP+}AgI?C7*dPCy)9p^Ulc^IM~qvAu-ACrB9H@qpwl`(^4NSJY!Ck9hC!V)yg-046!=Ag|p|4&4BBnc?0(X$=zNNMyBsK=O5B4=LSV<<W$pe#S8'
        'i=nulh>vAH7E_lN2n{G#<;=jpA?Ajn|6Eob>4+gMnw;sqBZjYa*zdbA14HePdWrbC3+BoL^M_2)wTU<wvD6wv_|{lWGMWI64Yt!kdQeC3J;m5u=2exy5>O;e'
        'r!b_Db7l*H0&@vuY98ZeaYqNuu<e~n1Ur1lWz=bsY#woX9h|hg@JH8}uCic1il1tE2U`qgf#|vle}c9HKu3ZeB3v&B{{GakRq-`bo@>DAIdlW4ON2H;0|Zu6'
        'UMDq`hjxZ5R%rKS1O(fMA)X9jlw<~3O_(ooiXO_&WDpu2qq9s`3h&M>I7?KH>NT;2B0P8tLS2TV2$v8MX_7)3uJgtj%7__hIFtV!p#CuA)W0H(C=n3Sk;-!G'
        '3$GzT#+g*^#sGyC>S-$NMZ#I|z>Y1gBEh7t1)@e;Gp$*tJ!1@!{0t7>v(9V46%56jD#d2>?m>eHr#F=<hDeZBynt+TyiX*Ren^$AmC!XaE)PQSmgHmcN-2fj'
        '87NxJgkaWd*x+d=AXFzo#nJghOef`}Wbn!=^(MLvroo40mhj4g22NIw7iW1~FhB5E<7iq<^mE}i?~5~LEQ=WxonBulkak7(gh2{k=wS+~>V>d$#ytRc7_md8'
        ';-DStNnR4vi?fA{WeIOG;aOY24r}-)iD(Gl11#WxS4~J6loe}UV&q)Or=d)MskMeZ&n{&NL;V<5m*!HhGS3g!o((A_PA5W5f^fAx<S9uN%s|%+<XKfruthGy'
        'a8;x_D#l?XroSBwmdXqV?z{o~vP6}+y@e^$8qkK!(>pQ=jvv>XP8#qpLq>6c25Q4^%`uIZjhsr#I-MGObkjrDE1WXAD#WOmZL$c0=nsB<%>LDWI-|$1+43NZ'
        'eTssyq~0lvL4}K!A6AF3Vv-PC;6OqyO^_6YR^l~g0zq4u#4IuK2><(#9SiV4N$;sMR^uiUK|wI4DO^6bMcN0)5w^LY#@jS$Nsj?l@SOz+oI|3>sAq<s?`rzV'
        '3SUEIDq~9)&>O!Rv=^(~0YghRf+)DsB9<et#{4r;#>#+l8rYmyU`_%PFgXQ=AOhf3;N&e*7tl_)S>?;wVy^6l6Ua16zcM_*b4*wf!x0>jXvbpR!0=U>6}n)T'
        'K-kNZD6Lo63={49O|7}sm@<a09Sa*3)!>&6%PWhmH1HfWA|`6%Z&z+R45p@FNYGytHw6%fjoc2a0&z7CXL9N{5;#30gGmQDDG8JF;WGo<G^uE7d)S!;7h+e2'
        'xR*r89)Y~Fq!dfA@Hfm!C6&S~j}#JnlSPgR>L`F89LUuq8HEv}%aJiHB0gu53vzd4dIBf0S^<nVXll~J!OaxQ={;ugXhuF!!$hBSS6~Ps6f<!GNE2+1SQ3+s'
        'i96*H4~~Bzsb$!Ma<Vb2SoSy!g);|>hKVnDEr>vQi!=jRzZ_GALTTd+#GP)RXPrzO4A1vG4Umro%OJx^M=PlfQg2KRn1u6B`-TDQ8$%YP>_I<4waWP}s!WV{'
        'V(j9&yz>R1K}J!|xIK}hVV>uw(j3z&4h1sdesg+~RFv=y!g!+T9)67C+(IN-V>Frn;&)aG7(p$O;xEbz2Vk4S%U#CUr-z^J9$C4%)P{@Wl%rCS(|Fp09{~_3'
        '<3hr*3Qh~GIGsvL$0%lZE;1;XA(b=_CyZA$&^&TkK!|cEaYzr*r_kETiwSRPBKh*iKeIZ;odBO;V5j%0IjRgMP2)_QO((<h>ZqR=nWPPW1n<;6d_v2RP45z|'
        'Jz_Nh$zcr5!9vBdP+A8BvyD-dFs{_CVu>lWh&(Opkg70BKu@~M*sJAXN&^*UlL<ZKCamHZ1}<yTqJ+S`BbiP|z^s#bCQP-P<!1~hI@nk^wF^^e_Y;TKNKgp{'
        'B|l<_7)Lu&jxwJk(xaw@1SFm(H2Ee>Yjz@OnKYwHJ|cyL!!Gv72Y3#|sx*sVd5ZB{4Clr{r|gR`&kNoVk_??#OyivO=POP0Z4)g|KcqHT3StR~Of5Y05~NC*'
        '@csz(cxxqrkC?;2xrvFHX%ZN;ye;0{D%>ZOd43lV84>7+ER*WO!iP*!aRAYvF-2?_orXu|=;;{hBGDw_LJvfTx0cv7aM%#jXd27>O-Qut$shyBrrTod27_(E'
        'v!zkNSk=rD1eaH6-D0>SSztMI)lZK{(wVR(UxZbJ)5&94W)^NS!T~?leV3z*Hy!DR?++5=eO6aamMjkTsI_EZQ<%=N<DepKI^HJIZRlU{LKbmj#v^o%5k)1T'
        'JU9UGA45Jh3wJtLp&&jC1UbaG4J9ii_Em?`L01ks27|Sv5Tq7j1pUE7OQMd2(hCp_m|%yH&6!(F3FA9rlTO(l*7pl70FGJlGTwqO8<>`qbfEtXp@<>mqO+TT'
        'byt>WE>nXrT%BV`fWIple`mpB+$nN>#mG)TtBv<78aE*wpt8ealQ=EfqOe}VI|r0c>^j4=Y7RBzs+Cy|3>EBOnC%&oGtyl|0us9?*iW3C$C3p30~%(aG~S!D'
        'I(mDN&gchbKy1Q<gV*{Prg4}KCR~EFA62#ZKC@Ywz_~z=&T?AQEJ3Z|7dpw3_0WV-OW<RNpnKTYGm)9vCFxWth7QB>PIQsPqhpO6g!~g@Y&DMoEd<HJ3R57K'
        '5d6_?@YSxJH->U>1~EKR$?aGc#f%h8MP=GSikXch$;jQyXGX&pG0+4TQj{+#lv;rNhvaowvaC=KCmDpmxEzYQBhr$^ba)CF5%ej<+vQHCH5eSh!*r<G%;vy3'
        '9gczQy7ZX2zA=bv7LbL}a0!_jl=^Acsb)|vAVRHTI~;yZJ2DT`Y2i7<!W>Xgh}1IxLGKKB4hurYkJ5?7LYw)Mq9O_cTEZM-PcnvU<2umczRO~QUP^mCkO)D7'
        '_K7|hN(K(aO@`tE2Qon*T%e^G!9JFO8{s!En;F+yoD}HJ%i)9;#=@Rgo&1O<8JH-3r<kcOF?Tp3PExl%k}&8uyFft!ou_!=F-T1`1UsTK{E!4chONN-t#uLB'
        'R4iqfQHY>LB^0g-K@13%s${ef<Pxg5m`W*KywHA5nB0iP8o)B$UNYi238xCLpO86+P535wC>+Ni=S*r6w?$8J0TL3GApAxA-KQA3u72uR%+i(G)#Zi8+3|oy'
        'gxWnn>`u{>Zov~4vvqpG%mobbUb(Fp&l%I|!arE-!V*@>zC-9Di=7UJ_Ztd{l$GBcT=65!{8Cck-W+HZ!W=ca%}n(ns;wfpd?-rMIv-f7>kFVQ0~X}(d)2XO'
        'G3F5}y{sYpJ0E_o=<EcLN-+m0g@uVwtqx|R@Hb+-s{HJT85OIxb2F0Ng_X{LRcWw#{XqvGE^Ja((H^u1<d5^ZN}-s8EIqAZ8zSm^@=|&Q9D}RKVg1gw$D}+V'
        'Bkf@$O8*iTN){*)tGPX@XK|zr$s3_}Wd(|?6&1W6R|j~6c#M!4>_J-~mz`!E;c|qt013>YQ#ctu#O4PE*f$+lvNJ1&x3CFHM7#smh2Xpi0SLf=u|7!0Rj0`i'
        'A!PaQ=B|bo4C5%@-J2THgiky+zVs(H?N&ok++%2=a)Y41=1^QONsAjlhPPm+ZqUNYQ`N%!hW}f%T*CF6(1sAGj2T$cquqPVftI%ubHFSN;AEsX^A^L`7`rVI'
        'E8`Ih-F3?96qth+x#Hrzt*Z{p3pHc#btJL@Y>-u>{Mco<1~e3!FEI{h)2S&8lfo<lOEATBLV_IzkRsAXNs4lk>&%DvS^&?}QTF0E$p`~vZ95e{#`E%a$g~ld'
        '(TkTMj^QqBOb=n;tn50@vPUgDOX&##0X<lZ<?)44W(Bm95pFS9$;6Ecqg}c~(X>?teM*l>^Y{VkdfxCJj^(nyt6va>5K^aIoj_KOD%3-B%tsT&!OR81*_Rd<'
        'SUFz%_}(pQHOw}^Yc8yX<uuEf+;SGi-;f4auvTHUV-c5is1n+mGzUDQ(|6#<(p6e?xFu8Od@*sb?&AH;Ez^z*@}!cEakF5o9Sn7CACs*`zMf|t+CvA61P5Kh'
        'Au?3LE327QeiDQH1>#&NF6l*za~!tKp@xHRq$18E%qsmmX_m@bfzY+13Qv=`lSZ}RX)?|nlUUgzMncxb5Mu4P9pTfDN2fm(Q3%CoxE<hEbg1E~LN^yEX3o26'
        'IAg{Jb^Ii%qXYIV<Y<4GkP$TKMD+qsb(I_wAx5~o&=OV|bnMm`GA}9L|JT;Nq)D!$Ihda3Y9x`mEvA-|dr!Wwm<V3|bXN}|PlUUfME)1xgRAKXOzj;<1C64b'
        '+oOJJSB@<lrT?qJtBzdbmAK4z_Up>cr~0|`Y!)SPBqtq2pbp|ac1sKG-_*FC_BXCdL!GaVbf+A{N!0h1fYx<3=5Lm?*EsbJ#b7rjyGA)lemTGt(8}6x6|>6s'
        'okW3^<SaU&JH*(~<6OljcEvilhep4YO)g`##jxX;^&W(91Z#oH(0IHkgZ50qi{irjw?i>J)c2*bgm$n%U)|^NXX9?-qox=&1!J|^f5!m1Z<XW-i%(LnQHv@i'
        '>>_qs9qaxj7HENoSJ_}>d;hehTvlKP=UaU23ps$$%W`^dHQL1i5+*Fwp=Ocm&PoccVylu*R24RT{P43diqb-`@gQ!l60^K;f{DoS9d!S{uDr0nx2+nLUvLeh'
        'pku0z+9TFozBNf_wf_g&-2ds@-@TR&<T$jMM+X!7SI8(>!|w0nhZc%ou3T<*JE4*P_F1o1Mg8!g-Vw6Iu=JL=(av020{CpNQ=f$5vI><><e;StZTl??5fO;+'
        'rY(UARf(D5?_2zxS3Q|d{9g#KcI7HlXx<)<^4T_R9R)TL8qig-k&h{4lC8D^lMRl}^@y!=<GBk;Nnpskxku)EwBjZ)+aBE(S-=)jP48!=tgtEZdj?%!h_`qZ'
        'HgQt#+3;w#k26*!U3u;6asX!yc$XYk`*LS&@|zr%iu??>>k1LQDt-66q5IouP$yp3t%)yscW`kE`6tNpqwl!`xyBXR!9Wg_;5=y7Iwx;Em5&l7<mK-h;6`;I'
        'u8+C>RH<pg(!0K^dOCMO1K|gh85t%g?vf;8my}(ej<ax!s<;A5TvW`FVd+$IGX7(zZ?$_ea`Kh9JB1&Vu~STh9sXXp=?F4*0}me6qqCUr`R|u5<+5kQP|0h2'
        '6jJ(it_h4@U+k>tbXEz7XI1Ms8UP^rL%J=vd<|b|uJPSuUf0lek7*b_qy)7IYG1FMyoXTjii;4S4fxyH`is?_J?~G;T@V`XeswAdEXr*S>TdnU>$R*QcQ)rb'
        'rI|rf1r{5J+L(OZ*%<HqV{kF-(!EE~Cg%El<{yRoE2_p;;Of3$SVo!JV2Rdh$ud`g?0>S?mdh~rrmG74v7rcrG5gUGtqCdI<?ZoTlxg*dg#a~|39!_(rcvua'
        'ww%63OQ`HGPrWQ;&L3xItig#dJA35zuh!O|mM=qqg})VesOR64Uh({~FuwaXK4a79!3c7-1A)wl2=pi+UVan-pXU$2T@vc|rw{e8yw9Je8vtOnWqUhW1Qc<J'
        '7{A`#3I>%+`LkC{JAi0Vg?C~tYraH_?VtPYo&Gf4Tt6s+BoN;LEP>HFqpqMKN{QeiJ`=4qio%d0csE^^R#uabC}81VIn0Z53iB}%W&V}w2!W+}27GubXa0%n'
        'Dy8Rp?;Qd>lLa|l$4})X(V|jcUjFdy(o)RY36@jHyU=#7-{)C%^ZrY{ph|h)uD9{EHZ2jN*7r!1C3@V6@TyV6%csG{a&Vc?BDgX2cvJdGKp|OwVgBk_4rZU?'
        '577I^fRuq7j32>My>oA{rvctd>N{)lJmOOma`(>Kq9z~Bv2DOn4`q;54EEdGL?O+WA)lzl>MX5*h5<9W|97JnsGG5EsO{yOGc-pddie%Nt?31jnoS=i*S7YO'
        'zvN?ndboV$)0jubA?2;N8{<ES?Du=Qg#YnIHB`t!m!f>*RaI}bS6+v%DfPPT4q?mR4$5irQ){kAr3<q`1xckl?xL<={yoS#;_wECvC-Hx<a0X;mvqGs9{+Q7'
        'UX(WGcqIJAm^~tgx7kqJ^|wRB>T*32cU=tU>0A`$Fv{PeqaR5*c-XgV7$+=x^=t%>ck$b#plP-**ThwNA`rhbp;LDUxqwxzQ*E+lmWtJMIa%J@_dMZt8u^#<'
        'seFrLX;_9KlC!E-TG#q|)a|k?XDeQ4wSN9P8_|xY&!XW;PkGP!xQ<9sVxD;W!6YN33BVc{-;>m{Y@>#rwU<0RG79Pgj)>wu-pPcxHQYgP^<YLeq#mq9PpMdu'
        '3Y1dYR{BvU>IiYoQp;CHl!9Kn%|KVakAtbS1|I*Uls{Mc`f0vdU#lO`)d~X8YR}bW_#3yliL0SL)A?dW_%80ha7RNM#GBHq5a6HIf{CI(E8RvxLApTM*3=zy'
        'R=a^`RCBrB;2}s&yvkPYQOP0%xtrNvU9Aw)Ph`lFefDyXT0#u>nT>r%w6p%qXqAp?i9}xrEu5VZxo2s1XIl+C->8^$tXnFdg1$-8IU+SaIw@_RfvSgxS;@y&'
        'aPwB{?ve`V$-K$Z6M(CLL+j;WPgoTNX<ns}#$Vv=8sBIl)VFn}8!4{pucLDxhmkBbsc2ifsOAhIL-SuLNf`><foQcP_Y5k=DtLZJQkI+c5W3IVUVTaBrg8HJ'
        'U;SPeSSui>Y>2f{^m5UU3FqG0;?H);OSOx<ucT;RJL<(*9v4lbQMPIKUJvc>?mxrYzrVy0=8q`r+2D`%#?HX*tcd{>%W>}wr#Hxks-%X)gNz1xl;CsNd0;vm'
        'SB3LTbZV;RTfARYOk1*V*_w-I6`$jq0f2~}mfTqftP7dT^Uoylww5(JD=e>t%t*=$*jHtR_>##k9THXE_`UT^N3w|D(V?2B%p1D%GEuLBf*(lrDfqAj-?lTx'
        'GrYXx52ox$7@|OlX2k>*aRhc%JHDX&)+Yu&e$;)v8nb=>(W%F`bI6)!;N6H=dU|O4LZ+Lcmc{J|YC~?ESzdjbd!`?TRxmUbMa8>IHG7e)9UXeS=P35$^nUD~'
        'LJeiXZyl$luQ8t0a21(<Jw3TbK^ESkQaI^VWAZPbGX7=jDKB)pJNuinAqW;xm+d-ZIl*FE?_Vu$d^>hah!mq#yqCKWbI+YtE2{*y3;|ugE9eieT+rx4uRD5C'
        '6zerm_*quz5tGO(_bQB}Dx<@8mE^M3Gq%p%E&e_e*Rx<a7#MO!<TLNJq@;IePaf|$n^NLvrt93#w?bAGlRz`np7-6|ozo%0;-hYgb<T_AJ`xU7Nw+UgW=56N'
        'g9Wwo)4#bWtNhX2ouRu$DYMsDF>RRml=rww{b1R>nFT+21xq7mume7Ez72PTXM)H}WMwCXz}l@3%QT=vE?LOKi?wcTKbYHvwnk6#e6PYOO#KaywV-|Lze)x<'
        'r{DdDra~2IG!#Z^X*;%<99S`~7Lp|@{>JXD-8!ulvv3>})d?793x}D>LOiNxG$6+}^eUIY0kR^Q5mx0z17E+l3y8#duOH<UGB!fQJu7vRQ1#&j%ktx>9r+1G'
        'W}>entG;jop+h<-tx6gdh4!_2ow&Zst9t_xtV0)+zB(>dq<L|I&bwdn6+H>(*!n+XArUf2dsooTL|<7H#Q5^PgS_L@dg{+;kzl~kS0G3ow(ABN?~z^I+blMc'
        'XQ6>G7>z6SPnl%oI<0ra>u4S>J+4p#p{mY^ggQPuftseiQmaeuvd&<y>AGo}#A=4WnZ@48yDBfwzkG+lXj>R*Z<gir(HP*oiS!pw<HIs|K!nO3vywPpkLI52'
        'y!YxI2dV4&zkELA<lj#PbDrCsKmM%;?9Oo;m_>QQ=;IVDM`yi;qCko;Lo2;|fBqzXjNR{eT66f!gxO6luL^nKez5bh%quIIqsX_tE9#5=sL(QOG5LM!#Kcr*'
        '9nKo0#~h3+k1q&puOKo8#la38SHoDdbYoCE|4{Ld!2S*)e*36CU}QVaJao?PsW8(h^@%RaXM(wt6i9~ZT0d_IY7vwSLQ%x|=lvz_t$w+BF;Tsg`Mj$hvU=|#'
        'B9ZY?Q17HDhPkNMX~1*v@axXzhOc}G=}AI8HfZeY=vX=m!!v%ZyM8+xCR>?(^^CPzd;*8e9`0$`F*6122Yl+Re8wYg>TDg$7{#*YMr55hdmO{ud8H{UgkZ>l'
        '59P!p9PPY1)uK=>qt%LSjaZSVcRX8%g@_hdZ|(IbEB=Xs&e1$8wj?lOTM%=E`|c}^()#pFGQ4%`XH!gCaMxZ4?3zt;oAIxgU}ts7K1wp5yCl#Y(e^2PAx8;>'
        'MpURUdwcm>eWj|itgj0=;5m`&b4krR{!Gj0AJL*-bL=Xpz<3njED&vXc@naS&EF#W03JOgxDGXYBnz_SFygw(8*Q)sq@!<;E*O{j4fQ~m&@-s=HxrdwON7!I'
        '8{_fRNF|B64i%4Oj}|a0kpL2mSN(Tj6&wkru(it6QpF%``~9bHLVW<wslv|qPomkLWQFTbCaMU?JBiK}t`xw^{>xlwKB|asM*!ARwK3u(_GJ5#$uxie#3RpW'
        '@_R-B%=1&4&eaGMZ^pP-Q2P6|9O^mT^iw$NUe=)ZH{_7fdNh-Cy{WtL0yAAD_*!UhUV>V4SZST1#hu)8^~UX?e(7WOqjCUVE`Kh7bvQh=uON96Vr6Pvvb!i5'
        'hQT-Z@YTM88#r|2X8!&H&l6qXD#UvE8QMbxQ{$}bLmIU%<Uy1!c^O$F0EQpu9)CIisRJ!6zp`%-QY0&#@^w{wjV;R&Q1iW)v-?M~pt8&>*`R+vpRV<(Fy|)&'
        'nlr4fk{e%#apLd}6QP%1|1skSkm+9cIYKIj)}hJx9zqsHN3hR(2}1Io2DeQ6P&^c@Ux$k6VQHewO0ya@>#J3nnVY=htU61uwj+lR2glI~x9gGhlTvqdLfw{t'
        'UdzDI3i**$Dk+}-{~zkqi@rE1CTmeCs);1WO<0p6XZAc&To)Se7t}gtC=4~$y&!3!XX67Z#d?^g_WRECvSw1%3Z1=1CBLc9?HO*$j=M>gpqfZ3If6<{_%GAf'
        'P_=yZpsZYA>k>O_Y-nVm=@u{kZb#S6256?>wG?5Oa+SX8m^@m~nHrsW$u{=s-OZ}~$fZ|@zn2<sq$xVm68tgNjG$^<>;;5=CBMru)7mtz22hf~#AfX+r-*C{'
        'IDZm>dOuzP(8>_*-qQYoYypYAXmsUzUMKk=IM}0EEl@eK9bNEwRA`d?U0lHR?cCL#I79u$4z=T~LvQ-3`JRooOIv>aaC`I57Z4DS5i+l2GiOC`>-MPlOCV}R'
        '_9(jEyUGZw#?;EN!FyK<{DR_Vui^_TAGVCZuO8-P^+1(ORlk?s3yM4Di{SYR92fEHn=NHCdha0P5;=A^+Q-r4gT{jxUHNXwcMf2CulXch{6pu1;ZxERxC*vS'
        '>Y=)a0|UDfSlqe7VF5m&%3WVESjOX|ZX314RuC(D8!{^J=B;C2ub-sj4iTZK?hxkZuMw#}JhwWk7qn-OoCdfAq<ee+=)`VPqR1cLYCpIq9%w8*a9K9)2sHGS'
        '$bjEV0_*dlv}d}hT7sRE3U;q(*W>sJ7@g*>)biVi$kg3FX|l@iMXo|u_*T|XdS7dKxkqm;XSizD8??T+@uwI)0*IGiEz_?$X6I{Im9^6W48c{Sew<gk8X$3H'
        '8(0mD3R1#zx*`buO46?J<0xDSee9jB2akVuwxrqUjeO1z|5nAhj(<*J-T7Oe2py6~?r<LNb=dexRK%A2r6;-#j(*KP^yGI+DtzU2wQN!N7w{x6-H`Wv^&4{2'
        'ERVzkmn_@<k5(-CSakrbb8S$pSh#Q3|0CTXI;FR~XGwgq+#dk|39k6Id6s6zKf5lY%*LVEr3xG!B4d4a&$xNdYPE;OU{ogWp9O_+U&Ni9qILG++Ts%?Cb-e%'
        '>z2dtR>l-vO1$<)6M)%M-d`&O8Q=tYrDfm4QOl48pXFP39={Z#pK0&=fh9Q5v0^RI?%xN3lu9Xlpl^e<A$PCW{Es#`9!ve|J1eUvJ;)8jx5ayLHY0x93>tn3'
        '6$QY{PUDVozTSkmQco_Ivkm~N;q`$HtnqWU;oI*ZP@0ggootp5VnEh;b9Z&NKF7;$Mf-j=Qp02hN@>;$>oU_CB4b=v=W;$g+i5tCr)fg#+dgRI-;|3*mx0vt'
        'z^Koj^0T{Pgoceu`EePukR+w@=rO4>fD~q4<7rE$zBktT5)G^3*H!1lnaA7Y*j+NyX=h!!8aG`yn+}LtdEUfvrrQpXyJHPF{NHFTD>Y0j?J%+ay8jT{A<<5d'
        'm9aM;%lG=`4H=c%fNxLls_TIctK(EL8{G8wWpye}=XSzY=2^F{xQF{(XWXnAsVhgscbJBS)g#FwG^S~J|IEcPLK94P)zng6qH+8BAdzuP<p;%a8AQ)+zmQ{S'
        'smD*l{QU)1Z}o&4{XCVPDWLhz&_gy|+2-h|<dccD+L}KMlEVFeH*V|oos#jJ^0r)>z|wO>N87Oz;5@lxEOzUrVB5nRd?@5gdLC?s2ix)1819E~h<Nj@M0L#7'
        '-{{iISG&ED<}Fz<>*~GQyZGjt7b0Bt-dKC?aQWuhX%$g#m{G7I&pv70)`Xf**+9KiwtFOyO~*2MF=<<e$G17#BIG0K-kR)hplqkU9wXTywO0zDfTR!zq!5_6'
        'fG4IA7jT&&=~71E*?S>@oi|g~P{6DOS$X2IkOM|qT(9Jtt-zjKtBP(zo|6-v3#IZl62TNp^t|u4qt?7QcQk8Pk)=maDhW&@NBmBnvM=z~J@X5s-!rL#+s5qd'
        'BwPS^p2nkn51PS{eH5pSSPk)9wYz6EQ*(nrWbfFmiy(_lbSJLoEJ9|qpzHoWGmNV+n=4!TRs2UicNf6_kpV`;%}!Ac*z1U)@PbYHmH-=lOeV|HZYu8kj^^Vb'
        'KPhKgP&QgBgqO4V3@;WsrXKTP<;*3(%^`iX`}YQdg(g20e(lu{)J;81c=RoQNU+4CNBB8f0F*6P^pRH)@R|G9%YbNee;2SLfC7uX@SsaaCa>18(IBb^#qI+c'
        '3-LNtwPpKnf9&8nJE;TjVIz4zM<-WZR_<~I6ZrYv)+=Gw?+tEPL4fFziLiqRt|ifxdFZ5!dX6H<lQG$4%kI8f)VA6KfWLKGueZLCDmETicdN)K-UR|pn0(+a'
        'HIO%;Oz7($x(+%kS>f|$zFzTrr{MI*?R-|s%H!`k&FZl}p4#a0HyA-#k(X!yF@Wd>45WJ3to&AC$J^CdkqdI`42FD`Jov;YSx@yHUU6YJN1B@vRaozqb&XRe'
        'SJHI~=cI2*YMb?vAgl*0XaW5_Ygb>ScANOq*LycX-Yz)gic!*TXf|cCIp7!HM6L&m_B_JZD<6lF^1ZU!-5QvX165<V9?HV7!ovmCjW|-NqX2Uk{Dcgkj)`$q'
        'Y_N0dPrs5~)gD>b8D-&kI&AHX%k1^C@BM)7oIYEi7iXtP87A#Hsw$B53}KFqoQm=86tg1;V?}yRV#P;+zS-gz3FDNcVD7?uR5qGDrJG6gRe?_i{8OmbhJQSJ'
        'Wuk;*Q(nJek-W{UJrS~Q%Kvy0Qs^MogIUfmXmGJDrWxDbLPdKZgR9PMx{@Ga!g%)LTxT$jq-0%<$+o>WD1K8u^ziKh4uQ0QK)(80r34ilP$~+{;KXhb$~99I'
        '++ebr($H1fouWcmrf`F{^A3sc)81L1T8qf_vpuqg_yCS3j@yi0KPFlIn7af6_v0)!-TeyzlsG)9QD(lyQ(ax^hFn+q7*}E%Um*wef;?7vsMZ?PqD!2}I_q7X'
        'f{`k4XRaqKi21w2u+wqakdc=iX9qaG+O!N2%Cc*2hs|yY&~j>yDOM9qm@+^Cd>xrE-ZdH}Zch6gSVWbP(Hf(ebNrsoQl4QnLUz}gF_a*pWMNwFcEa<|Djl{`'
        '!n<s9XRg<I{7KM$Dcwv|X3y89xZKpIMz~L>4aODadOX^pp=izI2ZrwLM%iokz}LO?(rH;QyL|mj<yGWgBzB_&-p@Zn!0ay#f7$>^%@2k*h<3}^k(B1&1gB??'
        '+m)sKn{4OSmb{5zTQyFx&kfbV;@*+nTN(YPz5i~Cv;OkBs+0fC@OJ#sW-0+0^2v%T7VL-@)279XdDJR~ehgQHAF#s9=)K<fgHf-)<&qlzAqxhlKRRUX&aZOT'
        'hhm%`xY-#Q+0%b^=jTZ7Yo|d<%u?weq}^{{<aeSS-u>FU)gs^>IY9nk%9#9R&IQ!kYSv%dezBE4t?1$$JPioGf(h;0l<0CQ%3DoH+c<P-&-PU4unrMq<<QiB'
        'tE^STK43yLi0#RHqcUEV{`!#b%4qj|fa}by@0a8~YwF>3%6?`}MkRH|+Fnh$5N-X9Ra8MmRJxE*<7^IDILRl2e|&Fu&32M_D+BNSKI*ExBjfe^Zv^HJV|z*K'
        '^@4S3<0dXO-r^cZB%L&&0$bf7_Fu8p$cY$lWfkv+|L=^&xcp}*DhN^rb5-`(bUk4j%V(+L`LWdY!i`8Q%bxl(cTT2|T1X825ZA*N8&mH;u8avX5ARY$wionP'
        'fN3Re&TVCU?Fy|O)r_hZi22<AOp^qra<7l4Ub`!ypzB$h*j!)X5M8WJ9V}w2d?}g~T4U)=^~Db9C3^CwE8QnL@~MNnW_@`V!PkjLZoyMl5r{&;)>#&OHJwjb'
        '{e0ubh*!blkLQ=`y8qc$aA~FbC&n&U_%9Nga9c3dADps6@Wt#Xf<9sFx{~QMjz-f-<lrbjqTsHn<C))Dep{vIQZxqZY?1SQlP&9%71EEsJ!I;FBx<cs@~A4<'
        'Hh#D+PIJ|oj3z(hw(cs`0Wp!auF9f4QFtA~uHRhNPgSMd7tpVJS?gdI_rzW6Ufu@QL&&Y(U(!j90O??^WT*iJ6&UP!g24?_yfCars#h$~M={;$LLad<TG_in'
        'aD&L03uLQ0SD@ULH14O|dh7bvcAW`s6jjoJ31%~IoB@USa&j|6#2;AhW-qskg4UuO9a}>4ygTLI1eY8cGSEubBFr25OMVB2DI5&kvnpMld<j{pB_h!Gwf3Ix'
        'Br88GlJ3qFS_gJgXG6BCZ|Bjqo%Y`6-5;eoO0LFUt*k^k(lUg#hHH%ElOjeO>@K~9jYUUJca>54ISQYUxAv=-sfXF}o83sQ2K_TLr&lZ8l+B<#220g9yA(G;'
        '9AOF8H!$*T4rZHCcPD!&lEoWacoiF3hWq$&|3^vPHnv-tT00DGM?GJ0U!Y~QQwkN&uJ4IAztm4!($^9Y<n;T1@j*e33!Z7YA@QYK*TY`pmk3>L<b=(4W>}2u'
        '%8-f$NczGQ-WfjAckqO%sq~q?@s9BlRqux!y+7x%A#CPGo_8Y!6blEf>Z+tF?uB_}r!_MvFPEF_QPJ7SkojK4tG;@WV-20Y=!QK*bKk&w{pr5ov4U$ns>O<N'
        'A&6fi$GV9PSGM%Ab?R9tNS#3ki!QIppGIj(cJINt6OVEJ&Q`V9En5E*MD~0dXT_i7Ce9qFW*2NKTtD!6P1_tkd=#Ivavtx?&KYSbN`;Ozrtm(E#>UYjVx^#S'
        'R*hH-d5|BAkM#-^7w{KoDq`d)a_RcDPC!6oxVL6i)D^xtLX78V!R-+vtDmz5%Yr@kb)dW2dzg!>x1aN$B&0T}g4YKIGd5ax3^Vpid0Sf{9r#-357SmZ=8>Nv'
        'UV<Iys4~>G8L8QzERHfZZ^_1`v>ufYYi%22Iz{`RZO;`6${mU4-Er=$3(rsA+1AS`TuUpzSNC<LQV$iWmmzo$$siyse9GZZYDD-LJx}?59V$F5`E|bk-n#Th'
        '=19JeQZU#J9Z3`0-=6%RcLXwoG>vn8-@w}_jju)rU8I5M`P<Nb&!`dIcG|gnHX)WpJoz5U8!ps6pF5!}7gdGhkc$$70KxWFZJ3TnpjO8vTEP0moQr4q8nm3k'
        'nH(P9=vdz>ZK~bHK3lX#-_Gg5D0!Ae{JAqgLDi^%y0JHSo1pQdPUm%dP|XLT)uB}P9+)uah0X5wpL0=-5Yx`m$T7IN4qm9&Z&#fF8KguTn2u3%N1qPcEul6='
        'm*Jwi1v-ye{+F3lqhBP-)*ZKbC~N%nr(TV)KZ8vq&u)M%CwNjEFLmUD-91~Nk8k0~j^OWb{FK*sjbE|vg}S7CF6hRYG;RK*qaHpd2LGW-z3TX10GXfu<QpDk'
        'b2m5t0T-L&&pJA3DWT%t0@fqzn-j}LY=j;nq<P9-$D2Wqm|l3fQ2_?XTPVUqDe%3oDd*pe_TP*o8^U^p{ZAEDSJS$3lj8OJ)9*GRimGH_wVKMW`<qPztyjUM'
        'N)L#Dx}!qRve-zyalW<T2kE?7m}LvKQN%z4Nogh^uo53R6xi*K8YX%lK@ZkhbiW-0``Ev@>&~KMJjO=hiLMH|q<X7IH3NQpL$j0r)`194aB15r_LRROu6Z%t'
        'Mb>&HtP1Nq+bevN3E;<H=>S?JAEx;gWJk$-`D$ote%rS1-)T~x*kIPvD#F4HrjYTERuB0T@}fH3@7^8v`W2)C{UVybJzYA_AWC^)zXu03kq#eTsQ<eVk7e1}'
        'Uvzq=IhQk7O;{*pA13CpC2VDzLW4@)p?$0ugbyE3AfYL}ROb$J#UAZ0<Ii}1NtfGk7sZgol!lHyYnF2WJCMtVYqr)G<oJPj5i^$pP!kI_Zs1;HV&p)t+eTB+'
        'iBDpuvT-1%sxFvQC-w7POJ|Y6>t_)TycfFMHqg_+hTIcyI-_Ys0hLhCS8g+^67t!4>#*7xj1v@9B40ZaM*JfoKi@x#fAokITGd!z51P0+_&Udm5g&OK4XlE)'
        'kbK_7_eyR^L5yJ|>|U=Z+loN4WrTEP=2kM;cZ>EyRL9;J0i&+LIzLO;bo>@D>uv<fY?Y4r-8#f3qEqdN$@HzTlejxuyd>&6NtT6{SB>-5h*%`$DZRj{E*q|q'
        'E_M-a<a^v<y4)qZCHx_eF^jBLkp))xq`2F?Y1cVXBW`$0-u&iBr@cE%jSM2SiiX#4&Dy78oy~`a1I2{xTc?D&5^nM+pQVr`LsX_!Y2Fpx%(eE0lvlOLdiau0'
        'Vp>$flW5aN)SXGJt(G?B7my*8SJO-88;{K9>#GPEdEHMCua1zy7sbM{N?y~E8uP`z@g!XKE^NJUF9{KQ%HEn-Lmnhlb<RJCpFOUL7x}g@OC0<H<5Kf(J@vs<'
        '<*yr~QlB-N`_Ht^``PJK!@oC03Lalg5iF_z8uVHYm*Uw7@*}|YSXYbidMugAbr<DwI!x+W^xpB-U2=|$7e>}IHQ`)0!upTa$zmHZD+UbE6FPAHn{OZPkVp^{'
        'M`<mO(B(w(5FHi@B7zk`**0Zm5&|hrOe7C;MZ({Xbqx+L*7v83H3CdT(n^_`W=JD|Pa=QoLos6ehcGB2;gxa3FznxZ340~k$fV5wcT@-%<2GCw*I9|)F`uNm'
        'tiNKfH-Y3+?X<p$ttKvrg31-$X%#ERvld;U@cymSg0VPfmZp_XVF$jB&Uex)wORz&T8i;pe?c>2BgJ?F!uSqO-k96q%g(oA`J&-7gR|MG+?^0Q&=>(bs>bmj'
        '(2Bh(`VuSCJti}86%dtHa7Z^fM4XD=tkp;`lEQkVi+;PN@e2o}7cYx2hXxU^q=TAXnY7ZaAn3~hD{TsRqq1nd=v8i6K})rS?JxZ{NW>&mW=*UkT9)PRjNaeo'
        '++gd<iq)phDnVbYdzLrPZ8Jk)_kx23$f<WcJ|BG13ePdC;1`Y0>8(54mok$9GCKj>$_iz2Xt4ie3RC}veKITE*i=#Kv8Y>{!kTj0x1grb(La@gBfx-|$q87y'
        'NIP8~psT0yo;eEpm!9?L(K`z37T?tQC-ZGRBS(Vy_HtA(6#?kdgSRR=mDZM2G`sviE>s3kG@^RYtx`-g*6;jO((1ZBd>jdWErC`#F!kcPm{%Q83p*Ub8C+U5'
        'TRTAn#0uim7$u4fHeBF9RC0~$*kpVfeH`D>qI2eEz7I+FsjUeoqTUt{sp2qLb51Q4;N4Nu=XH3KBhoj{@_s4^Ez7L(njSEIa<@Rlzt1e0H1^7s;eA~`^B1Om'
        'N7P!yNNDU?5hPf#3Kcfx&_~x<^c^N$$sEGZkZn~0XPhyV5Ju;k&9A3#ea5T~#b6WNiV+jt*K7^r8;+u?<2}kwhHs(<CviM$8G|bqQxTfU-T*zO<iQwzb+EgM'
        'iI5OpvzltL?X90-9r%cg_0_F^huKPEa;fCR$k`|bTyws?2@t6YST`#%CI$c}@pQ(Ox@M1KTrKm=I^S-%jw>^EKTORJqOT=V9_`J;k&uT&Xi+m&(sD!SOF33W'
        '*cRKJ8NjY5t~P)&aD;$bxvBd`1(bB~DohjVM&Q30M(w48Lk)EuOUf$vgPxAaYCVEqCXWr92gEp4QT{D3qavBf$u3g_4P}x?)(0|+Tn#TtM=9&LD%LmAVT6Oc'
        '(G?w>5r9YKY>6Co_?2vkme08bwa-3gxR$EGPCeSH3Al?Z&)x>Zh}>EHd_PN0%b2?jcaNf1aM#^puZVrCsFSUGh|j(M!~hW8%!o7Zii<u*vdB$*jmm4Jl3ceu'
        'J}Hk%0thf8Dr2?^ll$3W!lrN*h}o=kKSPl0GR1t!OM1DZN)?SkCYi^Gx1%))5q;9}saCEKk*?1Dm{rpGa-fe*#GbAEXYee%a0v*iakr13T>9wMPCPdnd~5r{'
        'V6E$$V2{RWy+5;%hbFCxOemK6=cLypS5LioHIZZ+i47W~LYl0s<iP_4+%-{wptw~3Z>H~c$6G)>LAA^}q24`iulLSqzEm<6v2t48do)-mwBW2_Do{Zq&jW`E'
        'Gu~1@g`rGDw!tOVSKvr{QF6g4zrUPh8Xg4ZsI4cX>xRF=xjrhD_Q=c%!-cY?&{PQeBXFUkB$$*`Gy7u7+P>!abpsDNo2NuK1o2PVyp;y~dhDfD-Ph9&9|RZR'
        'T*}p2nhq9iLXx`+e8wOV?T*C0bwopIA%SM@)~vV~nVYvdVvjIhmGJD;ZJirRt6?y*9)+h2H?}=78*gV>+7;u>ZyRJ|Q8J!0#2a)S*3_a0;U9?PW4A6qvCL5O'
        'Zo!+a@jsJbXaRDU2WDMn;lwDkI@b}0k4D1_yVv8j=}+EB&(Hf?M`60W+POiTQau*klUbwfXh*t={@dNRcO_G(F)pq;CHHy!`Nqk_cOdzz4yiDvuFT5!^1`zx'
        'uaYh3u=}ju1}X8ne}vWc;~@+9xZ}pyYh8q?C8P08I8>1sw20w*K6OnP1I;I@2(;+>GvqV*$61=!>hON7ZnI9Q+AMNClY{jxj6XhwhbEPI?&;bl`3wf|<LIzL'
        '@0-iwL~AM}vO8;?m`t+Oq6jN`!VP<7Z5%R}y|PBG_;0NsMb|D(a<znYUOqD=!=)~0&H67N6ok0g>{<BQARFg=4-|V;(OPdViWVGMDg0K5b#-QXo*ae>Qm`M='
        ';I8idDtUjrS6*VxVD0g@>$h`<?D!^|+%{)4SlYd<p2&>b1AH@GxmrUlLef<`zO!EQyCX*FAJDIMPg`7uR4}u5y4H-B>|2wby4<Jl8tHPY8swo(PGGQgOL-wp'
        '7jM8p%A)(v=5{ws^mG+*dUwG1<`@RgD(#(F;}>r*dQQ4Zu84rH3Jr|pW*ze0?rpDh0+UzBlPHz8r#Xt3;S$Gpoih=kTOt!j?L}_LV!#!>PPK1Ud8J5A(&f>p'
        'yYVAI8u>j}*-;;*&;%5?N{?rA3_`RDm@S5ZZ~v}91Vc4I{%S1$<x*yWR9UuRkY({^WL*+>)#~k%KO4KuHgaJr8|CcvXDUPWxzTaii~)&lOJg`FLJo6;Vb2xY'
        'U@aMR7pql(2Ph1o?H-*T3+Y~wbw)$i4^;SEeM8vBZ(88~D@XLG&(ECk-Qx4hibG0{<aL(sU;WB@^}rwAg;AgoRReNL*Nh&(gT7yh{L~VK;QRr!TLn`YQoybf'
        '>YS>e^LW^k8O7Jzf3z~#z!t@XD(7m!y@i2NtMLS=1Qy_LD2zSJp%0@*JR9m{w0CZ4d#dagii^<ZU)zfDj-V)6M?}<D%o;q&P-dSAk)Ea7PMc&c`1Hg{CX1)@'
        '$4)HYzkcS)&4NMs{X31)55?E@Hr7Q)nva<RyZD%-1mHn(Oh;Sl{b#CGkn8VB6g8`)nEd{AmMTUsea%(ldu#mFvXO10>&<Er85d1;!AeVs3}yL(4(@;C5_Hri'
        '*xs?{>B$8?@43DwXvk_cj`O#>WC$s9k3FLmBgSSo@S!jHEYmd<PTvIaPFi})VAh*K+^i0K%j~@hhVauVbH25u5VZ%*Zhe$ilvN`pR3=SlSqfN}{W%`}@trI?'
        '^mh;ZmW^kP_O4JWWN}<?F^Zz0f>LlSbvxm%Q<!N?E9>3lUbjjRUa}O7XXrd#OjEahQCxP;>uoK8O!5v%3X>OENbTh8czp~@iV3oZjYIWub$P>*4sC#1TXT95'
        'MdRnHXA!Jl?=^e5^~SSoDN}^QDMAjPts3=#p(PIXe4jtjGCBsq^k<R$nBvTHY!m+qG^UNTFo(UF;m{Y9pJ)S}`6#?C)^uXZ&NYI-iVZ6?sc&Df4q9cA2CV_7'
        '>AA6bB^lPD@rKdlU|fgMpRKJXUzZ$RXU%#KjxAYukuns8nZSxX=$xY{lN<Ml-cCkk5tCd%D4@jm<Bz>bIqOEhy4%<UEnYEH>}8&t@z2t2t*g64GBkeHC06;>'
        'EJ5<+Fjha+%Fu3a1GC{_uHw{nzUyB^<-QFYrwO=1f-lP4`YavOhJX7XU<E#hH(?dZofq)n7l`;lEbTM|dR;EQXV%gaLyk|uMe;V9k|N`$(%jw>yQN-_vz!aI'
        '!io=hTpByVyu#z?9G&1Yt!vsl2tn}{^H7)lVJCjNexT{1az1G2qQgkuXN#XU#nx)_|1=gk#WF<lyO&`)t0Us(?K@I{>Vm(ylYjPA-Y2HnWrlXsf!CQ&Bv2GY'
        'q9`#cQ;Ic2h5GIo>y!c9-KEzxr{)Y2qFH)<&(+DclVY@z+YqZ(Gc4BbYY&KJY9v-{qUd~&b_nkQ-*_MOhI9A3c&*La8!PZf{1+<HRWNum_~4e`WBjr38bQXR'
        'wbyM;U=%JuQiA87={P2TU_RgB*_$k3$DiW0;5fq4)z43-W^7a}`Rig?Di4M^kMD<}dMh)<zVi;=>r@||26-m_*h6$QA|IKO#2nReuThZpCwY(@C0E}tp3Kd;'
        'Egq*6!+ZgEvPJ9BLwdTyxyk^#`mkw8w8a7RT|-cVzDMw6g$|}s;rKw1SqD*NR)Vl{Mv+DQi6DvbdJvc$?b^msf+M}ltLIUsM+<Fvbgm5e66HB+_iV8tkn|3z'
        '(WU%Dm1?_m6g$tbR2;m*i2k|Inn{I<ob>v$01NTt$@c52Ej<~yN$RWKs8H^}WeFmDIW_MkB!q3kmnr!_(72WPD$7Ut1~0O=%pe^OXW6~)_@WbNTh;)xF@+?<'
        'YEc%cGefO02dk%<hSYZ8z3y(qOsR1of{`rQ@Re$nNx@ZFDEuSI6BLJ|%*LTTfZUMO)kSwlRRdzanOs#Tx&I4j-~_JHhQi28qJjB3H;$<7R}r!WqEoUah~N7F'
        '0q&SSKG0WU`t4e%V<QAp0t{^13Khn<W0TRqjAHqk-WX%^`L?cGHS|Md)7O13<e!fZf_gk1gu#1etYbb`kAo9$sLIuF<zigbeTJKAkt#loZcmljJpUTgXYyrd'
        'cCc?r@rY`7&Iq4Q^{tlYQ<D5!b^~f0_NFaRlqTptVRU7!P-7p$zsW~hApFR{asRBGAu!s`VzEvqRZoi1>?Y{`OygQg<b85O1vPkdpyT-?ZS3j$ioPa6)-N_&'
        'iWei{IyTmSl&7s=@e{cI4Tkn<EV}79X)G;H=`y?odfhWJvMOiwz`TmbR*S({jU!K7@55eFJgng?zxPr6yY-;rC5kb53Up(Lx7&=<;*Iaj_uiv^rNBDAA-)#Q'
        'cLcH+icd#qxb|;T$G1}1HcJncr6oXJ6n0?y?@&DV3jKp@Q=!~JS2fBexp>Z-!sBch%K)wS21{3^)Xgt3qvG%6MF!s_Q;ZI7=YGM)2f!*f$Pv)1!_UoAq3)W_'
        'lSuN4OyPS3D@du`xqSXu5yfhQ0C{HX_9v&Y4;Fs(R4n}w3UTs6OED<C@<=q~ZmZkb-~?UlwF>rH`0UxsY5@L#VD!v1*e2x_Eqi4P&v2!JC><DkJ-wL(p}iFM'
        '8T9i_owJy30X;++Fsj0|Qgbb*blbOrv%Io#Py_hC>zL9ez6tnYvN_7#=)9SEQ`)Kg&)#r?b$vnKmR+Pl%(u30B}1}{Ph2(D*sRp5k%aJPv^@3>{8vZo+pXXH'
        'K;=km^?p=2m1*&dA^E(O?Fl07b>N4)tG+qzUqCU~$RA$-t-S~H;;}0sc*5Y~$TK)CEgrVCcSvJc+CPonj9u}n;N~pIaYu0ZkMsFcqq!-tu6q#^VR=GVwuVKp'
        '>14oh{F&{>L~7SZdDElh2uH04uH&xhbad`W5}V?>leZ+k@sryyG+1*yP#%m$e+0!xGMHc3z)BBrM7#P!F`12-p!cN9*)ty~)lI6HnU%}YP{9Ob**;%IXoT!A'
        '_8BptmbNBodz4`O4|j=*tO)Vj3@e`UICFd<1g__3cH{+q9Am`0Ri?dy)*Y*pZ{QfH)=kN$V65E_Ejw-C8Ik4Fk;1h42GnoaZq`@++kTMaZ=D%KE={Ab1NYYa'
        'Gij7GD08ox-5LHw8g-4cO+I=sJ)_g$dvxpp2)s6IXQ}Rz=VPw`+*h%b8(graZ(4EBcJfePoL-2t0Eas7i6d`i(e0^klX~%I#jId=B1@Z&HxY>6u>(!cozlEb'
        'mA_yMIP2u)eAgpaMlEs770TB@#TL+A+6jC2_;F;kd3Yv8k`*Cq>T~ZEQnBZ2n8;gm?@1Z>R$`6p1ZpN^Fer}6sJUhYLXh6%!+`k~=V;X;!5=EQnoT_t85}-n'
        'g)O3lcu-tIogBW$Sn1~(HD;c{H;HPw8~g+vU~what4^c!`CV|z34(6n*G~w<ePfwXyJj&ZR}!MWgX=w?A{@4jOl5LzMAXR~J6kTI<D=ABPwuJ*+K=c(MW@;K'
        'Z<;Mzhi^4;tITQNS1ahIM5^B{Fr^CFesic2gPXA=vYGy)mgO%o4kh1aj!?M4*W^jY&MHSnPwdwxOoX~#pHirJg47gy^#A1>IuqtIGJ*dt#Q1ohCsbIeGbIAz'
        'FsF53QF+RZI06;6^EQX7;A4aeXpzYB3zk8Az30b$z63FcQJ~2bhqG|^d@w&A$Y#q}3RDyQO~@dEK+Q*--uQr*vH156O^%DXo`GJa{BGI({&=`=5sA;>EAm2&'
        'CSEdc5hhsF)G+hT{4nA4IIlHUCHSGrr;co*%$qt5o9C>&Im9Jhnz`4}$(_cVS0*ld0r+$=^U3UC`{Tp_(tAeuXnkitcLKG<uYiny@0s7kFAeEc2uF|%YyC6f'
        '1GUgxpS?iV%SH6`c3Ua=CMmG`UQ@YPcB0$s5;YQTbzI36k;?B|cP`AlrZKm516Rngw*x;6D3P|V=86wa?6X9iu@$h)DjMrvhR~R`&D8gzKiJ-vavk~9i0-;a'
        'B2tRG1i}v5yLTL5^sII{ST9GV-6xz-nArS-2nFWRVwk1xr9OD<Tjcj`85cAG{rW*8xGTORi+nYQa%z=aCGFY$eg@U-@3jrMpalr{YLcF2^C$ZpB4X<cLRR^?'
        'H5e?4dd(bkAi&;L;zXBwnl@!W+0n391lgllO;!(NbifJwH=ZKI+8e`3YEdO#{ELH!WS-?ucOzY98c9$rLs+gD5g^ywLNt>yeSn<Zjur7YQVEmZm+<=yt$zfz'
        'Q)z4%Epne&1fEV}$wdFm0CF!Q*(K@vpH-pG(uqW967$SrTCa!7qW_Y?xBl5bF~|0N>pj+Ol_@u#;t=sl$SeS8CTuDZafMuh6s3^5C?sooegCXmbJSmHNpQvi'
        'oc~G5u~;0LdA4_*EJbl+Eemt_*^Zh*Te}Om)w6esn;!aSKw~re)+tl^OfoK?iV5@m2o~j)mo8lC;l@-<zOJY5vpgbRC(A-E`L;ziJC}EH!oz%zJ>nIA-?~@d'
        'R*hnxjFGVHr*Kkls?%_j?FlO%1hG^s+1Y+QV?amZ;rG7wdX4!F_AFOTh%3%)Ju9wp9bo<L>law3@(kv@iYAb@H#uTt(%<%gr}d#)UZ2=^pv*3zD@t-?p%Ki5'
        'c@c&Y=>C?XUmI<IWmeb&IKLD<GoRe7Zvne+pfJD_m0~V;v3xhrO%0pr095;l;w<>ss`n=8U$W4yQuX-orJ1WLzW-f(CgA(V1U0mD%^mn1R|xl|*S^Dfy6r>T'
        '?TaRRX$T#Jg>sRc0Q;O-N6k(s&AE?g0{>(g8Tajg!DmrkA3c6#@B6HI^O<Z8@BjP@E6{<ON&Y55h0Mc0b1j_(0}ck&1GpOL<`M&m2K~C-0Z4xfEtjp4gGp(x'
        'e@|NZ^<yTM@!Q;u{YSlqw>#RMv+85DR3dJ^kKcGA(AfgpX%z=pgeRM+sSXx<%=J{t%$Vo+!xq@q7lbTc5}e&=n<Ac!f7DBPrnOr?h(Nv~0=d+(XJ60zTXF5i'
        'HyGUU8ay?_*$H<6_3m;`GNJQ@J#fvlhvLi_gI?h3y(GiPMtxIH^KBr0XbzBeI!$8L8wkT_kL4J-a->TNSp7{){xUq}cCxuFq0?>k^~QowK?iR_ik@f}bl<g~'
        'H=Q0N^P_8kM<1-^f-Npw!FtkJ89jg%E)*yfJ^c&U($b^jNA}#9<!Zf+BuauO+vXdRXa+dOuigk>wzPCSNwn{TMis!3ot_{R!=w&)x}j(_(md*=Bk)zoz8p`<'
        's~-xXCu!W<R@QvV&?9=sd49Fy<l%dEy*GDUb#EAbu*?#=iX6oOk*yO&S}ngWE;?~$)=Ql(WKod7z_X(oMywFJ)axz*g%yv7<o3B$DL*_8>6o|$kK$o$;><vz'
        'wmwbi{1{;Tl(YXkMjH3O8??rwFMox(9(u&yTmSWs>BADWT1O_kQ#5>ndMm*@PA%86#Z9fu`4fO!jq1w~Z{_5m1^6t?JFvIpbsuF-cy>}U*Y5G74}1#}PG+ml'
        'Nvu~wTo;VXOqNjX64~gyt02B_t#Y7@uxqTq|InPxlkPhj<?@Z<+uy2hx~$r@&#0u_p_QF@{9-y)BYVZ)V(f`xB>aCz{gCTi<3x)by`vK?7EI^V6-P7kGG|{6'
        '!niwWf{gH-=T6*T(xmXnXh5t|zg;o|nl}Yqs5JT;Q_m4}?_H|w#H*vAN$zQAlqm`qNIJM8)pN`+q|wtqSDgS9nS7pV<sxGmc@4LS>SFI|go#2-bbi<#ze_vR'
        'IPPcdYwwu7%&lv!Y$D{)cLJ+qI{yXBXXA8v+VmG=;rp8soL7yZIgOGA77Wj~I<@Q@Biy#S%7KMEwu2G0scW8Bxm_5xB~=f=Y9toCW?@NOxhcbsY>%pA<jf}m'
        'YYqDdvo-Xp??8w*KXP;{l|SBN+$wtJ?4qiLHh@`Gir=FuzMN9*c3T1%>Jeg6)fg%!%hRvtOWwgYD%TelNlc!&$*rzdBhxd1z))s&Q%nFIRS#`ewIgN?_s>rB'
        'j7nts4eX(E*ww#n?K%`5T+Bz!-u%%sLxLnu)uR{ne$rS=uwj=10R}{;pe!wi$N9?6c$8hxfAgwV%&y9v#B`<!3qZX_-kz_-_mM)+%8fb&mQW1AKv&V~=(EXW'
        '&*)VEx&Nu!y|+rDv97bCRtL`>ylK0==|9wHIix9%-h6{qhQ;Y<1CO3Ns-M4S65#O>s`Oda?(>F=0TOxtS;vI90+CdY5tgpyH&^5~o=z<`x96ZZdw8W8!Hynj'
        '7aOT<kfA2eja=A8x+>CrVS)7~xX+02q{n`@WnO%T$(tLcEZLhNH@nw+o`uqLfgcexyshRGgW_4i6mET3s4+=vej3PP?;%ubXQ6Jyt#BcS04jB1`VAx<9}Fqw'
        '=QLlMngmp=&Q6uZMsXu2qLu*ukDD`!`=bGA($3b?JmWcON{!Dm#o|^Z-e3umQMor?b$#@EQrCV-+%<E!GXe<Ev5E=|PAFPALp9hk+716H-ArBO)U=cIYMUK|'
        'L@#fo^+sw`iS({jk-pCU1{Mk}ig|he^SbUor<xr?QBbx7OTd|sfD|f(6ez4`nMh@JSZ{tXVzWAjxG%Ft%gChwFk1wV_Bh5xHAM@K=H)Ma%7()(b0uF*7gv|0'
        'dg2Vm_V_co;(&h?pW`_GDhXXc>+TxYY!R#Q1rH2Hb|p68e*B^wN@|Oa`eyO|-e2tmb1%fvz%<}HtynM656;bXu5@}bwgvUU7M5}kwuLplHi&Qk(H?0iC*&ww'
        'CjEytOiaht)%whcla$cX;#*>_&-ho0?4ucc>lZK{HLR?q>OPb59>>${ay`fon^lv=0xQO8938{lswST(0$kwIP>ME13&eOuEqGofQb~}OtmDFq+Ns8}IoH|u'
        '-j$h^WR@$y7IUHR^jgbA=kSYkFNY39$K@rzt~Qo{V(;vB!>Fd<{v#r&WV%;FND{KgpPa4H_b>uZoDBEmOJ`AWc|D0S=2lu0J4YLaTQc_O8truPT1_-}Lf37k'
        'kOa6{QAs}#@^8CaF%XfhSSIVB#{DOLaJ<p6)qVtWl^*+6ZjFuu|0NV`XCmTj9OlWy9@UW*gg2HUE<D7*y0(7Vqh98#p{2sSh3X|6uON@I#l1$*S5IYJob(}X'
        '%BR9FgLz_3ih#d5Q1BO0xie(HQs=D8-2oW#Uw7pYX!<4Z^w->Xg!~hajLA<gGmaqr5Sx#!<_g;JD?VTT<(feOTg`ul<eKgn&;%W)#6GJ$mEmWGka)MF@q@W|'
        'Rj7qvm_i$FtPv{HBA02wLdETXW$;J9#q)AF*2a%T{2agJ<8tu*P+NK&d)4jgn3!Y~hs$3A#MKG@k}s`SI}3vK$E1*-vg#4XQF44c$2Mt!<iL8I8cA%IVc7b*'
        '$>WZW6F7f7S&+Ws5L{8!`|_UF(h)}pkAx{HOj4$%WQnE$Z-?WJfZO%2Wt>k4MDo!7bgr%?jug>4bxe)yG43<Ft*1`Y(<Mh=zBT=0m26_A5jC%Zt5K^nSc8zO'
        'h+8;Hc=^8BtyDLR&2?GJsSNAagJsF5EgPVn?8h6WaL}d&>AIMONRr&M4S@$eN(e*M^6S7nBR#gdy7mrq0U`6%?FE%4ofM4|dZfnvd)*0woOhysipz9!SEoy0'
        'I(_@9c=GiTK-6|IL(XY$N!9rl67W<}fl6+LxZe$oU`qwDwUtFQ*e~wRhu%B^rr#%U^1G<AW~Mtew6OQmh!a6((?>qm;xNJL(%@(YIt+#*>h*8+T+1uDCp9Qy'
        '{JVTLo-I?!*s}_b#o8~oDi)veA^BP_@i=Fh|JOfqgw>b)_(BHW=3sZWzehRbGUJ%xL<!y7OLRq_Vw`cG``e+R=6wl$entt_kBF|;?;#ZUZN3S@>Y?B&7Euzz'
        'Gu-l*f8WX<Z}Sl8II2^Y3gqQ^RZZ0@d$iD2k_UHGPHaYV`lj6qsL~Au6~&jkmyTd0;z~xj@$uP79urbuV|%<`-PkUP`muH0ufLf{W<2sI&SLZ@`eQSN-R@3U'
        '7c#`ZENyph5~r8{j10Wl(J?eUIg9RZE+vCecFiQUM{QLFwZj_O+`naJGatkQ#@)VqGM98;AiKR{jV;&luJoaAXKs3^*1x!Abyw$N<WmsvQt3;p?sCT;KkcFJ'
        '7Pk>5W!Co=rG!O4vC$_mNEN)oMAu`!{zb~tn*6u}hftfeW#6W1j3_8kYtG*IC-dAvJqz&bi^Z|j7C%>gWI*BTnn+mRu{C2An<^pef3|GC15U(YdR+n}-tjk3'
        'v2AO~_UWY6mKy~Yn#v~TQQB^!d0nu^6q|AF7yg=6M|$Sd|5(u1;SkdPl_g-kyidf}e35OCze2Ll`nWC<ku^`yGjGE`<Z#^J6ZsdPl0tbCr$+QHW##;Bz6ZQ<'
        'aa4H$&KG`F1y|34mR#`hJUUC2_UH^G{e1rrU0=3XvFy&rw`ac>h|ePyeZRZxyBP+;ZtQ>0B_p%h8n7~Ah{rZQ-81X0n$72j&?Y>Ud?v_6&hH-oR*gV*(1~BT'
        '>+!|lm~XrWgt(yl>=itbKG-cScl$aoHG^TY6vk?KL2Tm&dycK=6|1UKqsGTuF@>tj7|{MGD2b!f9prfUb{ye!*inmosgcB)$#l{r=T`HBQ!$l{8+_WLvsfr+'
        'IaJis&C{nu-p|nLt46cXLp{0+XMvYSk-Q#<!XnZi4h2K<Y<dT(@xBtTZTe6LCRQay@X`JR=D6@xIrES6>ao4w(4j~+TlAk-!Q_YBj-x*>mu<}TrCCmd93A1c'
        '(OjMF|EEERX1Qle*w-a#_wdUdE%U`@uDEKWRM~|F7AMa8FaNYhF&SM)a&p$%D~2aD_`tVHBp{OuBZC2}0z)2a<_AY|>oj7JF25V4!`&AQ&KjL7vT*tM38P#y'
        'xI$M&`G!jMh8b}7J#U4Zw4t+8_eh9ei>*6Yo<cCg%G<!JN&1+Y6c>;Ib!19rdGBn?Z_Jgt%29C-y*H~wSs}K#y~(`BUiYBpj3iT?bF`BC&TRqf(gC24)&Q*Z'
        '9#zV(%I8fJ=OHT;0ro19%?y?AtqPMq=gJzcceQpV;n_^~=CaKZKzYgMIeJ0G@%#+pi22rzH_2GX8<J;bYCIMy28CdSm6vvHvHh$L{Nx^~a2e-G5IFa!Fv45s'
        'JrSv`L2Go%Cwf?lXW3cXGWgJFb$f4TWlHtCxe5zz6mpQO)daX^9KPyRsl;wl&>d6|ZNLU7Q-nEC20!9uDN|WI^!a4Z@vK(?J%6U4v{bVVX~bV|R@7D2UA7LV'
        'NAr1G|2d!E3&{pj`KC7*&uS6KAorF?o<FktH6kJ^NsKw`q&Vs9ABp44p6eDpw!M8z5YUXZ*m_4}o!*Q;1f0zJb|j=p|CP4&9e}Pcj2de)X5JkP;6J<+pRZ+8'
        'jfL+g;2q=9y>?BHHvdjAbkPAVu%Qv}#Cg|DHETWS3Z9udi%|7bk(&gb<?p4E<ocdqD%D-{|J!4piA?(rPPn!t1376+03v0HZh?pAsgQQN=~rSotHkjqEM*TR'
        'h#6_GcX{1fhI-g1cg?Ryq<P_aUw?ESv<y}?ThHG%{E1gors-axHwlm2JVv91prlyf8ze5RB$e=g=rVP_`*!}Zf@TN0zM;D&h(B@rhSOM1L#tuc(t4VjC4G4f'
        'NbRC9?8NT-XK--@RE&pZCf#ln<fR5YlbY^-a+Y)K4TH^`bL-(Ku_;lK5p(5yk0iu-@pdT-qhrA&&RrA@vm^Wr0qm2uGG8lbA4ebU_;+0VgzZW8mU&tE^8(b@'
        'qUBd849??pn!iMpx;;nIe<H)VtMtiCVUMXy0$bZh=O)*7{}Vm&>i~dqP0{<sqBWs61@*2M8H7A^Fo>78COgwqM97`>+n>4oM)0rSeQPJ4HrcAWTz}x10=|BX'
        '-4ZMui9!<(!m6|P*-g8~{4Q(kESChic`OF|Xwe8Eida`5*+TqVJo<3nv(^|S9{^wOlKm(MlUZaky!ezWllM-LXb3aU@ds)RvI2%@o^<z3=)@el)=G(6Prtwv'
        'Cab-10$PWpGr#o0-!qseGucLxlS&3HvRy}EI9eVzMIie-O;!mqDWj}uU3RsCavIXg>;Zk(a`YWJy6DDhdYfIItH(yEMp`O1Gm+$!wd@T)k6Qb9kB(8K>w{&G'
        'cr(grV_yf|;>amQ>AbT(K=^w*iR2Qfv!1Tt>5E`$w<*_}+_q&E>cI71!CgI93rceaocYqLlBeCY9<d;*C~RYM53`cu{U)3G4j{w4S)8L?MG_Ys83BHM*_kb$'
        'rZkzoml_Zej{e!~dX}?nMpHF@OXHfutj55cW$Ko<rc50QNSPvA6VN9C<r8hf`{l^4Z%EfbUEmTbFrp+Fl<+K^zjqb@uKJA^ryS`IXB?;y1IbwuPy=tYVdnE$'
        'Z!0sQ<ln^he7l&RT4~UK?sW*8zRoONpRykrz{=IW)0j5PYfIX_Mc_Io&H~})GDt%Ge!Ts8Q5G4y&#SEo=5n;tucb>#cem*Cxo7vzHnm@xdB;5ywZO?HBi&kQ'
        'TY&ZHw50<+<y12SoLmBa;G-(OlctLLu(foTEax-gmhmSc6XxzoTb|*3g&4(5GmQd^cW13`YlVmX*1#L;8|P|$l%A>jTF<1M@SE)&+>E2-OHcSw_44YTnBYgv'
        '`Cv=l9CPDu>JC868K&sFy+z)p?qb}8Tf2IMb~?S+f2TREg&wZKDn{nPt@|a=QGabwB|DF+rA_dk`RLQ+`lQF1U!sV2)b%PienZtUDyC>e@%wN$KW7QK&Yv(}'
        'i#kh-u^vfQ`U}^oCvVV(PChb+s{<Frf+nUE=(D~97s6qgv>xiJ0IVo&cI-H61!YhikMbj8r+xzihg;gpUfW~~hhasw1<q81B<}WvY@N+X2y92hlBq&vcAz;}'
        '{djP{>y#ZLdwqt}lKLp%y?oNwG6_GYZA8hk2A!eZE7@4Gf6-~*9$SN=2^>7v9aJm3<BD7MNo4p{KPIURCx8{xw*?EhAUbw$dU5hY<jca&(SP^gI?FoAhbF%@'
        'CO0&QiF&U*TTI$(gwUqKzIvs)VYlefiV?B-p!}my`QM%?{x;k*u$x(qIt!fWXuRqr4T)^!N5q^(pi{AWhvo0>qqkZ!Fh7wWjViZ-*)g($*zJY!@yi&xtd$%3'
        'c37)KsK58n1ghWvpjURDg!`ATIj*nG%bz8)+D7Fbe?p`$8#$Q6o^ZZK#Z-i5fmJ~#B*Ou1-d)lHBST){t7%W5D`zH^lTP|>N7i*^mk~Z<fv4C?2@;4)|8S4a'
        'k#U{9cr`dTh>?)Od5xkU=8QreO%C(bS&>%ElJvfmybN#OXte=z-^%$TSfZJUP^ZR<t6Y*G0<LwBK4}vpy&ZQU>u9E}Dun%1%6jm3ztYA-_%yBp*_DHI`+niC'
        '(JivX>iX_73say7@)&7sTj+TI)CE|cZzuD(s!r~HM3noFm4mSGfH*sAAMpdNCI-CTewsZWi`3V<FI_PBb?&J!tD|LNy+gg^7A*0a(v(nPv^*Duj3mb;el`S#'
        '3^O_*eQ4)k?jYs?mX7WRx1Vfzm8SdE1ExWEjFufwO1(WgP>z_(&DARJ2jwp<XiW#eJ?`vh;2w$=u<9_6wBNj4rOZWs@h!BtD&F=y6vUWYWtd(pwv2R0Nfiqf'
        'c_-z;5dhfeh*m;KNAav#@+N^@!@=oZTh1fpuB^E$Hj%;=AC$W$S0!53eZB4-L)^ExC#DeVlO}!}l`H~dKGzcgT_DE220vQ@l%DXZ{w6Kon4EJj^}g}gMQfMb'
        '_!4U6cF8Uf$n1Mb0#+~to^OX}vQC}xI+!q4?XYdgO97l|DC<>#73N20elBY{Rz<eBZ|k66@!s1Uq&U5-z&z4i(90BWnY>AG-_H79Z^8osZj!z}@dEnpL4dk?'
        '_OgzI2e8g`2hMr6+ZG0&5KWB0RyrqZDX%PCRN17(dsFNM0Q4uN)ht*6)BGZUR?J(d?5iWW*O~6SW)b`DO??ATK=UuPOijsuxk37N=%C7svSOP+D{zrl<p4=X'
        'PzSu%-ocxk6VFU?Vk?%f<YbS4*1m7go7}o}x#GGtH`#E?KJT$zEWsjq^d@x)fTA1*cfc3noF1h@fwu6@8AF$uiwA5K-ysf_Cec_#>h1dnjjU^ppI%SVm^*Qj'
        'rlx~J?2k}0?|{;?xSF0~D*$4x?fWr5;R4GfyZ(f!0tg)8RbGE$q{&lICFqDsR;{MH`L0PqiViGiB{CVUWO?b{gll-+?((Uxuis|pvC}EaujV&BSRSQ%xZ<%z'
        'RJUbr**^QUa!Bmg>^o$Az-m6WxvEmMsuLC+Pou_)^NA}C@98SD30k*w5Tl#DeCj~or&Yvk8co_Aw&m<%TB^i6BwNg1@%_FNOeb7Zv3!>D&M-@A@bkW9x}1id'
        'ud40Dd@IN7xWl6G;*`+O1X(MQDxj+8EhX;$i>NDR8?sW=AOghBKMUyfr!VSHk%3ia4|<<<WAA8Avv;6KJdsKy%&_>*820_<Fjy3O58bPGC5sR%QNlrPZhQHX'
        'rsvAu8bYe3U8}|zVPwLX*0h-Jo7~5wrkAZo#oiue<J-IU#69oPIe#YyZ$e)bDWMT{48ZM7^x5#V*EY<@1rS_EuyaphYLwT-x^@^k9pn^OhB@HZumntyRCypk'
        'x?D>yyk8+3^Co)uo~<8-Gn;%<x3hp5wpivDKU~XOq+#v9?LhCWSV`8Acn5WG{=uQLL4W~Z?|1SmpOZB2+BcfB5G&)@3KuJNI;6}K*xp_J@!={;$exXU4Jos8'
        'C%bXh7VO!p0R&<t-0<%=(_RO|QNR*=NEI9R-P7hZV_g;}NXptNA_6Bq@8MhizK<6Xqnsrh=Gh&E@EM1C1xfAE%_nWadvgAXpP!~E#sYm&czdkJ&G??qOdv$|'
        '1sP~Hwul5C;Ab2aa{T6D$+Vazp#aiB@tMhE+EwhZNKO?zDnqSBs1t_b#@SLndsCk4NoiAK4^`Be?M6`R-=|30-G=N1meTN8yMN}p2)Mo<bbS5er*e9WP&kcy'
        'I4776Iz2S6V#e|XtJ9n?I~`GscixSQSHF=?y0Bk71;l=yv)YC2Tlxm$+2`mvGGOjx$7DpT4W|JZT;RTMHN+GibeZ4SJbovw`BHx_!<zr!+TblYlC{id)e#(O'
        'EpJ}Yk`L$J>hq;?RSf8=+Tiq_Xm7qnq9tay-ys~<pSiDp{N-NO!Fn0i-=!%?dfqV6g)S>2NuuZRjuB!<r=o3f(Gb0M%nz=J;~8M>sz*U8BmMxf$X9QW{U4Df'
        '1Fs69<!9uE#AI*rfYuFf%Lmb?OD<E$lcWSQinC(JH`P_5Bvx<sG@(?TwSGvQP0@6Yq*@aQ7%7|`^O-BsC}or)OhCB4?8;kE@xfE?Pla+cq}MMtbk+K|r!w4+'
        'cpLV_KUe*qU6E#eeQH<hsg9W2hMs7vvLS{`B~hST_tR2^Np9f(RA|q;XNWrepNf3Aeg+fQnZ<r@4u!_6C(iG6r=VHK@S_WRdh;RY!?%}@vL$pcR)F%Yrr9GZ'
        'Oa!rnc@#1SbIG4d%e%`+vi|ps(^zO{VUj5n?en%KejGom60n80tY~2CkLC|1zSox{NZAyeI&)U+lkiIev@5Qk(x1S^_%Q#`_nVQxT6Cp&s6Fx%VA05-(qecw'
        '=yCp@_^W=-taD<8BrT|2u|g!~j^i%A6|?(Hw8@{`nmr^z&Fm~t?@niK5KHY_IRvsU^$q6*$zOx+WJm15Jk=lwpm)7iXuGP<UiqGYI2ralHFy%p=das;$s*tL'
        'lv9g(9a*6y&S>W&%mNM5tZVlT9yavS?^(nh`6M+dNXkD}84F`}vA0cVQEvu)zU>{jexyLQ$tV&xv?x%;dZuZeOR$qb<sg__-;h+zV1(?Ry0?CRHz9e)*<jh{'
        'O6)<5YV{CBNpaGO=#ndbTe;_AIF8aAa1^{-@)T&wYrKS4dL_^Jt)vK)pgl*}_*34548;!@kyKHssfHY0DMh}Y=4Oat2?gj@huA9KNd2&`s|S!@Dg&7G=uhAS'
        ')hS<i&fwZAWZobZ{^~IKk;=}k#>rlTNO?%tneeotk381(R8>d;PyLZYmQExQT;J)&!!<c|G5c(gm|Wo7drU-AbvIizmX5!=CMKqJmwgrRN(WtNa`A^YMRr}u'
        'f{51R5*TtTTA&#6c~xbEtzui{pK}%7ZRjysTZNMczGk9ZFvBsBe<y<ozGwRDb=lM^^|iCwLv1b_6SWORA?^rNd9i4c24|mmY^8R2Dc6~!6@aB`U7w0#@sP(}'
        'iB@iDEFhQm)(F)Y*Cqz+D0wq0@|Ap_t9>7dYj8F=^N*`p6Jjw2e7uQJQAW)^JSp2K>NFG2iI{tu!MuN_BH;m@EP|s`PKE3xI8y9b^-Mo>uJp<h=3aL&@SEnS'
        '#jtppDlHTKvGrhQ|EUq!IQH!imN9yM8qcjAqo;$Iju?Wm)DK>BxP!B~MG2=5s}p~&_rcs}QnV72^)1Wo5)$6Pa9;qjg!-AS<BWZO%EyPLPdF>Pau5v&)_T3}'
        ')#sCFB@N*z{YjeiJwO`HmBK#&^hjDzzEzX#SvamA45>tUGN4!(MKSK*Ig*f{xo2KH{|F;V@=h)w1@SBoy3qjB;(hO1y9x-O4VnM2G>+JwP8B!d<o6zoPGZl~'
        'a`$f+q$$D3dHsQ!K1_@wif|OHx+=C`@cC07r?`XX4~bI-8<zw9-v~l&*1iP3pEz2$<ERv$Nb=3D$?HnzXY+Jgf}vy9Px4E3+C?IjFK;I9$ns-9-sVl280c~I'
        'clE%cxZRe-XQiLJXb+VG@!35(K6D)<DN*KmSK^6(AA<|>?++Mrr`uF)FsGEAm*qRQui3idk%o@VS;R`6L#x0%$=Q&HzTFZ@&M!#He)IdU5kJyOtk$!=JXVtz'
        'fH37_P2C}&BWwR-sW$(oHSnyDuXdC6#1vo%!5UBVt59~>jrau01q{FaW*eldZ<dkb_(_0kN2ALMF<5xQl`j9*lu3GW7hYv(5ptQxr*%<Q{>lhYlSv?m>mpIb'
        'X0;yYXR8q1uu&g57a&SiC{q4h@lA?#sHOt5Z^E+7QM(Ur6%N14MxwMehIQ-z-QG-wODy6Zq_HH(K57d-e`EE_60>IOXGDdo(m&2tZV?j6-C|DbRng6^;|eqs'
        'FNw(`{t0_%pM?)t|C&6fb+QTPuAr_#$tvXHxH|EG?L_j51#+oYQ=Yx4=Y1Qq*OVI{nYyiF$JhTpl_zdC99<DQH&<hpx6e~K&B+C&i`<^RVLU7B0e;wWX)2>2'
        'dd_fM>h0pimMy%Vy}c1A*DE|!V5uOclC)fj?)LQ+sb$YtG28C*u2gl_LWO74PvsDh8NYrACHtIz^3RWSgNY5BWqJ=L^fhuRXCb);r)Vn767#;vs{+8rmE4Pt'
        'AaKe~<!#?|7`sUcSDqa;=a-aV<P*R7cdly&5oeJDq;uj%e8THzdiwKv0{-_|UT49yJng8tGrIknt*u^fWLk+resx|INp6xsjw-xIXr}Nla6sidejH#%zkCVb'
        '2l@gt*GURdD1qaisIF8LvsGW~{|Bq$<E|=9pnXOI))5WI7VH7H?H4V|u#u?F=lJ^z93B;X*o)@1%-AE!6cO&<@Unxp=CYf*e>$gLD_Y5${H%|)5->0*#H_7v'
        ';ja7oUA>0wnQO0XM-O%i@wxlHR(+{DRZ<7(=i8=a0*JUE)`wj-x^;3B#I18>E8B$D!EoAvdY+x|j>kq$c7BV1JuXG>tU=#Z0fshmzu3#GfQD|+3o%sk`&Zd{'
        '?FkH$N_=+=kvjsi3)SeFf6fi7GE38UziJLkUlmQ&({fjQ15AN<RIUmYCE$$r#tHp4WOO&Ln;{d{FrPM-*zL*|=X>ua5QHGc2Dfk$dqVdTk#UwhP+#*4aA!ej'
        'Q{_)iMRZ(8m@kMzD1wj*pM?o!Ih2l9bt^a|%I4&5t9;WV*N>j)t9FIid*d><8Y+zvQ-_lFHGCeO*gy(?3O2lJ4I?Lz1sjHUv=qTIGE{9n+_$92^gP6_Z^M^1'
        'KH=>Kx7YWszT@#h2{o!c+aI{z*7Ze?-wgVDekrbHV8*!fEocGwNC~&6)ETP1BO&znc6G@7Ont-Nc(or)PZoNO+@qeCWU($6b(<}G;!ao<4_C#kc7unBSHdK0'
        'b&-t`f8o#Mh&+3ZgB(B5q{89vwx2LtLXsdy9i<ebfk_0UsZ}L$u<?lG7CBf`YgHr*Ixb;tyKa`<>x>HEXfY^T0OhSK{o90Lky5}VE~pgdF`y-rvff2DqvUg('
        '*j)wFmQ0FRc+jlZ`dsD0oi!t)tMlYdz-p3Nt5&~~h=XcDyj|zQnY@$Kz_aZq@<P`~g^W-s*hgY`a&Ll{m!fS-m>faM&;5@Yf%Q~_S;YoMu)WQC8&$f60N@JX'
        'rzR_^?6s6b7d^H1yYv+9PU9D_(9)Qnj^@ny$z97iFyqA1{J(dH-&`@DCEe`o0B|MKokMP~o!0e>V@dp1$2ll$4$p-o!tV(ztMdf&cm!ZnOFNU}$&b_`Gie)>'
        'UObsvO%l(vcaJKvh7sa)_~3Y2ziTV5+*Q^oSmj?-vf<_LwB3opv-W4a6zRe`ERlF_J$JNQ?_QSh!8n_x*SY@utbBHj_q5l!>T7kg$P+;i!9%M9AiSLH4vs3j'
        'J+|AGpuzhoLA!;+CA(ydk}8FDgBgh_+3s`=+B!((&sPYPk9pO5;BZ$*RS+(tI3!p1_@lP+Xle=pmY(*mKT>+dYRnFuaWRRtR`He|JObeuV!4ES`H3Bp&DFl0'
        'f1*zv0{+FenXcl%%Gd5>FD;xf9blm+Suk}3@R1y3rdq#x9`MBoA6Z{}Pfm%kZZ1zoXT;ba`Mpe(S7lO+lPf+2(v?co0L2GR(Ca?60~}FISXpH|^!+oJmVeWl'
        '^V>2BN<V&i4kEU{9ROV_Vg|ltxi=_YkBp_Ab(K#BS<C@=eP25b6T6E6lkAg1Y5ITcMfMC_>xUE~u#3Ps%7yWUG)2<#9*r$#a>VrWyYH>#4}&fN(*_)0v4scB'
        '>iVXKt69EmT3OLkzg6AA5Zy7ouCqjf_bQQJL#sLN2F92N-I*<}g1zQzLLj#Ijt~^9A@l~DPLVpb$~;r%sSNw7%zwc~Fj+&0cICjiEkftWWU~39WQXB!uV1hh'
        'k{00sBpIadf6(~eIqS7f2BmY>?g5^(#BQkJNFD7?OS+cQK*WuG%ys-xYR>cL2EMMY7<I1LaTFA#tDH$Niq!6`TvrhBBv8K&$yy(nEv(Zf>WMOqOKzL%B)cI&'
        '3z~Z*eCZYa$i`jzPl>1o!*BUJS8+-b3J8WuS>W%N@#7TzSB{E2u8;3-eZA#)%_{#%#N1IZ5Eq5r0fhCp-5o*LZ!*5nqf1B2?z;a3-c{2YDWHW*M&H}Xe3Hac'
        'r|%VSym=CQ0XoH}aGBhOqAU|x)A~mb<Vf<NWo0=(*Dpt3ocE_xQ+Gs@`#HN#xs#?L!{#lXF`*0H!|<FRr7{6$5+f9n@LR2<`K;(tzk5N@67I3u{9$-9Iu7Mo'
        '-!<qgomoNi6Ui%!WBsp6VB@wTbvz@qY0>_DM-;AWxhwkT`Q3R>?!%h2?53sMsjU%G^f@rDV4|-w`ozz28qIxOa;ONTQ`jnvlos9<N3~`0EP;TWkezI7`$P3L'
        '=Q0zf#i|L@mQiYmW%u{3!W<zOpTGlK=c^FwNLhRL)^{q{unZDKR;oN?$1QN7X~|q8K*L704Y~i(U`X-VleKF*D^KI{f+Pv5vdFLKQm<rmoh7h~#^2~>eO{wf'
        'p|1xE0GVv({S)&byV)N3sNhVg%(qCyeM=N%*-SMKR^8h*$_~3H_e)kR`%2MWn2YbYuo@`6CDkNr<h`u-clf$aA|vgsPO06bJlx{?DIJOUz<cBh#c;~<^9m36'
        'Zb|<yn$Re~saZls6lZpkgb~-1!hnhku{Xj&V1v(+=DGp4!lQ^I0!l5>#3P?fxxb5<F47@pg*B97_pMol1RjB{)MT|B9cF7ItI<-*IvdnjaRW0FeZRat4%wM#'
        'xjHc&z%&!gw|m9TZV6EWROn!)7mv?nps}hM^CmVcE%dh6u|62Z(nqR|ib28SNL)Wt1XXDLot#Szc3bQ(E6mf~!sA^FuLKc~3|o)UAIcS1`&3d^1l~xQjPHER'
        '4s|3EcDt<iaaH@}_FJ9$_6tqkD@-UZI#m%kO6{$FvmIGUPbc_Uvxw^^v+JPIB(QEn!2F*+MLTY8Fq?e8?w3gHPyDW@{qQ=a?89_urHwiXN`p^$j#7S|Hp1g|'
        '8QzULMMYx(CjKsL>`lyPp+Fmbb!Po5eMmug?^|UnB(;5uW8^JFTBfasHth9pR@*0_%xcIgrjW8B0jvkm6r^^)@kSd<@N!j=yh^5UyV6$Fs#&PHCEB#8sZ)PE'
        'nFk|@jS59|c%#jYkRjT#U~u}gGyIu<KoYEyYFE*p>yQ5LKmYyD{{Uh~=H&'
    ),
    'instances/I005/medium_02.json': (
        'c-ri}+ma>6k)3@%PtnF}8ZAA~sk?a&nG6O2Ju_`T3D5w{Nix0r@1O4mh*%|!vAg!pjEHneMv+}rd*>m-!+rT$%m4R3eE9H(zkK}V+wZ^q<=a2}w-5i@|F{3k'
        'ryqX)<=Y>=`}obL@BJVB7ry`WuYdVw82|9c$IpNM^uIp-?FYa8>v!M&nSWk}Vfgi*K7QmA#$jBCZL-h*`p+MK`1sSezx?<UpYh#~-+%l=`GZeC{_xGeef#H6'
        '-^YLb?XtL3|K&e_^Zies{_WEb|NPDOpZ@akhoAjde*WF>_;2wi<MhYB{lj1UAIyID4?lmt%+LSwe}4VZAAbJvUw`uZ{-;m>@$vg_e*Wvn?>_l;{I9qU`I3M9'
        '=6`<r;oG17)Bp9CpZ@jZ?>_uLKK(y`^z%30{`t>8{(C$W`O(L}{`~3Be&gjYyt%+{fByMj|MJ(ko^Sr?$Dh9W?OA^F-M{?!^T!{)`TQpT`|qyw!^a<f`RUWg'
        'pFe#2)5i~=e)#_5UqAYP{P4@4|MSD=KmYjshsPy<`0mGl^MCl~kN#gi{?k8w`tFne-p?QY{nIc1^5NsR-~G#npML!J5B|O1`Ct6-;}8Gq<4-^S=?}lVi|>l>'
        '`q}^McYMuXfBgB=FQ5MH<A;Cy)_?f@hkyF?!>3>Pj-P+|x%m74`1B<g`}21n{r~^;<A-m*^G|=gr9VC{_LqP8=-=|w&%eC=r62zJ!$-f#|KwhZFaPU@PyV(4'
        'm#hBa$DjVfI`D7)w~ycX!~XF7M_+^7$WK51MQ-ZfKYse>f8n-1fAIhK?cM$3H=iHbH=pm(-_ySR?#JJM`q?k<yI;QXEBofJ-~RH;$Dd-^{cY|3;k$4C@`?35'
        '{ApjeeH?%PgKz)Ce=z@P8*Cny-~HgXkM&LUuko#a+a0XdAAk7xyDM6DD}MURkH38T=imSQZ~L2P_S^ONzuGzs+c9s`JkHC!{r;EY+TxeSd9Y#I=Y1X4Z5ogD'
        'Z@>1_kN@-A|M}_9pMLqzZ+w;eivIZB{})?f_|qZ(C;sOD{KMz1@w+YmyUqUFHjn@DkH77TU-!muPjz_nU;c|9eckW8?w21y?DH!7@6Y+Vciz5z$$$ATKG6Ql'
        'TeCl&_a49K&+YGdApf^p8~*s5|6)(NNBg>e`N9QhPudZ~AHQaWe9?E+^VaO?ap~{7HGA1UdisC)>IiAiUWe~|`~TIqzk5O2>#u(}<<?#oB5DpJ_N=G<tZ#qZ'
        '+CO~0y+3^STh=xG$+mg@HI<$JG?OQO{$FJ_YkykzZJ9o2q2r%y_H^-cLOcCwo#%C3e*3$98tvCVn+_X}{nuZdhiTmQ-+pGRZNL4G#m3?I^%sZH#%25Me@!;p'
        '`s@EP8@I)N{a=So^R)hYUF)<Q<8Pli+Ay!%uXndDv(3N#Y+3i|*9)8fG|kKQw@>lUUw_TG%jA9jlkMYfzdg&(CE_EIj^FY8{QsTRKL5YG^7I?N@I-okW_NNZ'
        'eRp^}`R;~`zRtS7yO(~Qox4=N@&rC*saP(RR}{hLCNf>VJ8Ny5H?a}yd8fI(;Op#W5A&sWXPG>F;qhv>KkvSBZ?<;4+6xXKJNMn$lm4ZZrE=SS_tF!=?oqvF'
        'vHW*}{Z<WX)b6{p7V^xVLbO#31)SU(9l9>KT0tHz-*<LOT5A=@%np`H2Ql;O`myiNRWgWmu<u?0ecMH~`A|)5e$_U&MB4KJ$_`ic@TnyP*AZ%DckP>Bb$1!W'
        '^6NSaVtFF;UEkR~x+K;<TH6+Z#Oh8Sx`e*%mDQ`|iExk3at9}ZUBrUxNsnMn9j|p#3NNRnJ#DRK(ti5G{5lQ&Rl-V3`1Cd^r+21;)*A9)759Le%T=uF4ws!<'
        'BUoZ$?dO^H%Dc0>B7XUGePd$QT9?E!W_B$Z8#=1Ztw$Iq&$~?gKAc6mv&QqxzPUzLL1)?WG(V*Rx?4GUmC?}9b-S=9<AtnV?dra{ePQxo^|cE-fKM}vzC2gS'
        'ch?H8VjbOG2M#25(ec`M|E`G|;Y<0Mb}oGS&RoU5FlnzDX}7HJuJbi|`i|(^(DJMC%&%nICazMYvukG2RgvzjKBV26g-@+wprZr%L(Oe^JEgv}dq4qwp9t1k'
        '5VHiSGFSOpwDzR}fy?KTywsB_{WD+cWd44lvSl;$l^~Thg^8U5?6(qC>Iu;|*>~1H$FCl*082Jbl}p8{*>_eS(DDA+%RPDHoI|>M`cU7m&NHq31ITV)lB5++'
        'e%<-!oi$Yfb&%HPM(C0rW4RGt(Hu!F$>~|N-Gd%uc_OrrXAUjknRx&;w=$bsD)l&SS$!~0CJ$A0mMi4=WuBQQLLXg{dQv0Hn0aHLcKhSY`WIDBv#rNg!s-iR'
        'f9LUPS9iGj_VKe<W@6TOh_*}~PCw0G+6=X7*f_5U(e|<msLT2;OOjr{F5P2Zdfr)m@aapJO3irY`$4L!3@y8yRAo1V;ClKxtC+ZDiHYTDUQ_jIR})AopZ9uI'
        '1!NbUcj;^N3L$Ft?^<!?wT?)4R`J(aH5(yE*nCJ9+-s8dzGtXeQys2$TTa$>-#ocSeNSDvv;Hn=X~VfBgf1r$TgBv`zBzt&j|!-#AZ7{d--cvvS2L+<#xpHx'
        'X>||rw5}<IFI}10oy@Ph;dxi{$hMx4_C$>`t^Mj;CDruVP)q3h!|6^4Jv~h8x{r{2l^iD6%ERp2`_x*)RlcZ8V%fGhx4!GrVKOVAcKIq#6vQ<rk$x7(@1<yM'
        'Chdud)k#9Io7D*Ubsw6grM<M(`wGO*I;zdjsqgHr#I3e$;p^N8S5Yi1Q=|49YW8)@Dd!_}+EBBK8`+la!n((PeUY=}$*Nw<k|d#k92WnKk|cqS+v1shYbULd'
        '(>&i@PcvmI9P;u+ukQ|g+Uv3FOrmnO3vY-#eC0rjgub8H49YC}#SOLB6<k*3d3O_F|MKa6?OOU<<IPaZlB7y*ZI`TX>$*!~7vU=H^2AOSGoC|2xQW$jJqOSe'
        '3$Dw@G1y%RB)1i!TBb%dZ3H`obk~zjuHCG&oNfAZXxJ|WhbtuiG-pr!Qlhd|jQCxpP_vuOP|KO2RpBaqa~`aPn0aT3bn8faD^pkO9<{l(k7wQlV6<1B=2vMa'
        't-f+H$Dnk8)>@BfZGN4di)ZFGe`YtfwV9#k#LTaR{_4KFyD4R?M_O9VJh4_z^V{n0tm|f|^++J;fH{2IVS-&Aujfnvx2|JmTM(SJmiQ%Vl#GsNZnqbpwLQ5u'
        'ePz|$Y~p7<!Z_Kcw;m~l37=L@{z(`5^rU)4h_1?N)w1_mu|0L=a=*(hK~A1+Vbz@GmgJw)4<LJbQ?f@^K)W_dmU(8g7RNWi#4e{;T=jMKJXU~pv=Op@_eAl&'
        'byO@{eE{P*N*TMlO>Y;KlO3E0eWONp*H&+e_j52-Rk=#d;~1>jhT2Q5Ry(kKOuc!R#(GUCvaP0vY1zo``ZTY(zN_=@x=fAiu4rx2V>+nKt>WHmD}D2;6lz@('
        'Car5+rAsKFiDB{fg0FjGN%CGs(>;o1Yb0q;EV^AArOW%~J!R3Ck7Gy@LdqY$bmLpIsZmc$#co!TST*J3<@`*$2PW3;ySuziZ+YI;4KVgJMY_wCX-~h+X5C}b'
        'wW)&>;bdBxH9PGnmx^Ut+X%34cP*A%i7HQHPIkTTGI^+q^N{7_6M4}+b(Rxp?{ZY)<!S9#t9tF~+Wab{-Lk`VZg<jJdv|?1yY@Y0%sL{FSk?$V^2E-m5o$i~'
        'tfqHo^|dX&l4SDkhFZ<7-Yy-tZgRZl!@SS&n&XFh5_fcI=W;iD>YT&X+-&*;I?mbV)_!enS68n$iJ6wQc{28^Y&kWzGOeR>vgYx!SuCd&&xdBYwU!SvxA{BH'
        'JG*^{>$YA2_U_Z%dOXeT-1^R*op4%BOQq2h;hZ5a?+?-T&Qho~pY{r)%E=GY8p)!QIourLXRmyBmL0BC7q$j;e9@w{Mw&7eLf@8c`Y)^zF1M%d;NA5-GxVjp'
        'S8FphYDEB^PIv9v2EH?Ac;e`&MB1%caQJd-ackcKtIPgfj*hadUK`m6?T)aqYEFbFl7B1{zXUp7DH*e?A-LwcBsY<+SQ1Fm^!|SJoz+)P-d1LtC&Ei0h;xU$'
        'bRd6drFwn()c8A}=Fd6^tjc|t@(0TU=-gsCvFN<JUW?^dYy_*A(Q#Gc*KUWa3CqWG9;UT_BDA~j(iT1`^sTt1S$!0XujcsK)k`I(j5XJtv<zYw1u?rCdC2qb'
        'L;K!19r%e^Ywg19y=G_G^1Qpvd<5%}QrMP;%kFW!R?e+GXCqkG#H~DD^Xt+ZCznco-G?uiw_jep_T*%4dEPaPXSVfqC-1u_s+=tI%;%91tfM|c5+-v%PY3P7'
        'lWEvlBYbF$FlpH($*;SOWXw*XrL`;fvlja1cGrE^)A4GJfK+!I1Zfw&JFEC%+PjyE-8HSXQ&``Ynb`eC*raCpCQId|V^HiKK*voCPiofRS!?H=-4*DleDJX~'
        'Rgye$KEla<V%9#z;$+mQX0w_EsVcv_n~W%ZqMAO3cqX+egV;*|_SRax_1IHeuFMbpjQ#3BDPvay9hH}p$>^|(TTWe~waF8!9D?h6V8Lxml2@3KS|SfU5=bm-'
        '^DkWg)-^b6=Z5IMtqHE`-`UNA*iE8JD+9;vly;%L0BLWFeQLSyDnO0wqU51b7{?N=ty1@Txv`$TlDJh5lj^F1>xr}JD^%0lxp?L|nV8jG0kt)3!rDh`6Z$@f'
        '4r<SfnK=)r%cXKTgVCOs8V$+uOIO~SY?N-&46QIVvLqp#Ws_TvX89&uqne|NWsPuSPJ2DfVS8n<T;YVc+;^3?daas*tM9(K)qUPs9ze}bL`_ju&L#Qk5Z&(A'
        'RVYM#e>2n)6YILZ>)Q?c9G+NCM16%NNW1l&W$!g*w)u70F03+Xw~LxGS>NT|eW;S3d6V<b8tLCzk4>4o;h8mi<5+8`(NzwUSDklu_1#r28M79?t~pzHySl@5'
        'a^L*6Ccu~L&7Zhb>S2A`jVTt^csbdM+|Lq%Yu0hg?%Gi6X%3gQkcss@PQ524RnkFw!lIK~TW1CI{&LcCsl5B{>}tf%>N^qa+*~DVgygg*NY(4zJ<*ECo`t;C'
        '-IQt6#p3<Pt98wJxQV<y2V?a;qO>aJ@Y7iV)+{TaUDU{0;Hy~O57VyZJXlAydF#U_&f%-r3%2<=CcufbHz(CRd7OF^X{|NVogCWFGutw&$^PA)(c1UUWoVW;'
        '{8AR2-6N_bNcDb7VV4~)%l_S6EspP;JhUY{`a3<TEEB)>zwRc+de&pxqHjFYZcnl3QYmw{#LsS)XWBh*6>AOHx7)AGb_cLFVFLU_DBx}$`*t;2+gwA<uI}I2'
        'MajcCQN^lpk7>@=s5zdPRYPq`0eD&*w-TZ|FwL-g6wB5WU#0J1@h`=q(**dLpiQ%<c@xy8liL>Q^Kc*N+b)6vt{QyYrS8?L0Xoj<-@V_i)82R9S+<;NN*=nD'
        'YTE6)lXvqqvex`F?P`j}mt`+m-(81^wUuXfX?SuIuYjC(^y;OO#I3tcJIb%isB-6bXBESzl@I8#yXGntvfx^&&8?bpvbl$Oj<c&((<QlENn$r^s9F0>nUgL3'
        'JD6Q)O}#s7_Pom)p{KFVc1oUkx0aJtNg%n2GSvR~9LUi!i1luP^(?1H%ZJ&ls<&^{$P(ztnE9He(w5<g)wD7#_g#J4yr-o7rS{Zcmm0M~!?vq2vCB)6b}d0J'
        'H{Z@&r2|atr9rGY(+sN^@#~;Aw~LBp%OIBQ)0)c3WWoJiQnj3Ik*QH%A=>KO2+d*9Rt;*@rPEzKU6PEM7k-^RJ(`_D+_J7aT)8saElI4kZJyMocD=rPB23=R'
        'oXuJ|fUG9u!7}lC!C2>de2qFd%`IC__t<xqSoDW}q$};JoU-7u9;?@M2R;Amtm5;oX6U=QrDFA+<}ZyZmYLXxbdTxNJ;rVp#I7RUS;YjB+;?~88l_i2a}@fQ'
        'hG=VZsZ=$0(r(WavmQ$l%kwUc_3~lfW&(HzgvnH>oy^Z{?s&C45jr9&ze0ak;gqo~mMh-~R$obS6QxY%ndgM)4yaA_49~4<Qk7K$Qdu6aH=9l0fo<Rut;H=5'
        'p!$ks%Uq=<fbpfsgC(W#l>Xf-CJ|qL-sNP*bIv=vI<3v)wT2quZn(<j=bc?$a5Xow?PR{n-J(i8CQ(Vcs|r_1v^K^2=Yv#Mak1P%Q>F<qqh0iMS-pO^pSa`l'
        'ZGN)eyu#tR=?+>01ZPQ)Y0X+ZYlPdX>8<YM!J3MhH3TuceTS<FZmlIqRi$fFo_DYC9PWvITH(ylE=9!F5wM>m^AyB&|8;gsh_>7aU7NF=?1W%FrnPq0hnZjZ'
        ')wznDyHwJQG!ef#vuLaMyn6*dvpEmOMr|c5Yx8C`%O^8BEc<sAP@8hxUXE<*DHBUtTAll@1NLb>Qq5OXuU*cjw`aAwT9f<L<Cb=^s<(0x@yX|%Jsqv;$Q$SK'
        '+WZw2kTn7@UcNG|Vv0qb^AYTiFRM*@blghLLl(=gu3qoP9Pa7v>}I{!Y-Fd`_YFJCSK%ssn{Q_yA?E?rStD2rxymaxf^`HATg8Z9bDW2IJcq5L{++eYg3IGI'
        'DfIbuH3YGm9Z2egaZVQRzqjzoeV1R?vT=Ha1(#L4?`~+kU{4Cs&3Sa#T`7gB$bN-Op=G=9l%)OSR<AYNrtb+8yW4=C%aQgD24kfjA-!>GNc`-SeV5?yIg>l;'
        'No(tDIaz&C#kx-Xx|EDHL67<BVH0-O(>x7Na!^POT%+ug*v)8Z_Jz5MRnxYx`ck8Iy-#l&#IliH`FYn<XSr|R+H-n9SD9v<JY4B3&)K@M=z8kAoAh22g1fLr'
        '$m#7@WnxzG-Q5sZv8zM0b=^0&Y8*)V=Co&b@+L;IPc*Bsq!f1TuadY*VqzaoC%Yz5IavXjiQTza?z{JDFMv;TBXpTOJdtaZMCCi1v-OSE);!<5-5yYq5Gp)?'
        'tdR<+Z~fincb6(BJLO@fdrWg}`sNhbHCy^yDrMU5aM>%FRCbU0&XTXvT55Fiq$)eN_u4m%W6dTHcKddr-8E+3M1N;pzq?FpPrEz2`rTF7C9%8iyDm8omL0CT'
        'r$2P5CFx*dPG-@WiS^VaNuF2-6btLRq1HiDCJ&%4XZ60+U&Y#2_1d}J$;&4Qq`0GUYXWQP-KE!eqDGzNnP0a7YuE_ZLTdEHT*cn`%3gWA_RXZSi;h=oHhHj{'
        'ArDWa(A%@}+a8mLSGdPmW@0yXDNJh9RZu|I<{eb8*8bh~)KIfLfa-g9*?WCv309NL_UT;`s~fHD$pXuszC<%uNw4o0r$*NPzPqhGwcVbLQ@K0nJMX0@wAR|E'
        'HobIZTH`D@yI+X5n}Nf2S8({thO~AKQuWQGvQxT~FFo&4_u5<q)FskxJq9s*Uef-2ps#D_+iJ?9?dqi6x~3G`EBofwOH-yxaM<oql33k6peE){wi`23OH%p6'
        'v~yQxN;O{r4(9~$=9Hm!?#i_KkoI%H;V0JSRx!Z%(i*{T7NT1bci7c=X4ZEdSQ9isLdca_Lyhp#6QOTbfZgo8>$`tv_vqi<&4bapF1Wf(+O4BZtU_SFONzzi'
        ')Fx}cHczzHI*KZ<FlV#&k5@~e<K2m$RopJLu7M8gkp<Vpl(C#U`Aq1ekr`@svl=0%t|WovLtk{zlT8t8=4U2xtGROWrJZH#r~<NT+7@>E9#FCZZV16yecSvM'
        '9j>-=6>GLTS@TSp3}V?wIDci@T}cS-N~CX__*rY52kViqQX%`agCJ&2<tjPk<wI+PNxMfgH1*~m8X>z{*ENFOgWA;7+{vtfE(EDAZ(HOP>B~FI)@&x0gCLtD'
        'Zdv<$6-#<dvo(Ts4She$yu!}K#PT$MBKN>90y<7+!KIk-LzRXnUuI9*qr+sK$Ezh;dk;)3^UNfWWJyvd@?aGluWfl!T|Q;Z+6Ov%%2ljK0!iQ1>p9)YtPz?M'
        'GoHN7>oNGUTq>!1t!V)3dp$|=yvxzRXE~6(w2$y!^VPI`OjbaCT@tshXk^>f(Dyl*nB9z0ShLE>8fnVhM8lQV1Sws4;!SlxvAAu))#csY?L<hI!t9$@6*I4D'
        'hFWG~sZcvzc62hZZ`lkzmmZTtJnx)5ykA6Yx$k<MOJaBJBUt-U#qR3bWQ}~C<-^Qv-t1DjTX)j3MmTr2h4t7+Xr;dEl8s|GTPk0Pv~;a5w5~f`Rawtja{TJc'
        '#Qx5<g=Ny7Bf0N^wA;C9?VXEdYaGV0=k2@Z{KW2dBG{L_JIj_+8te7tQus9gw1nXL;%C|)Uq%l|(p~Rr3%mO3tm_lOIy%jhKytaQg!R}^vuqcBXw1Ob>RXvz'
        '`aD=8N&9Vqj?23wUu~>+6L8p?>MYwS`_2+q>0PRMx0rd=R86}*o|y!aR|GM;D9>zHc9bfo9CO*+yUSU<mG@pP@2;af^KuWybdS07X?~OLq}}Z6zSNWIS=QpO'
        '@U6`eHVJfGSd!%N+JWx1!Xch_(*b3!Qo}Y+ukS3DJE(xH*{`#X8fw-QU#0S9s8vJU>Y(7VgmHSD-rm9Js5ED5MXG661N$i=?lLv%z>4P_j-T}yRnDP<T5|lV'
        '+2-wz<j%CVUD=T(6p(k<+TFdBeR{bW={fE(FKwt*h^tupUsto^)+_d%CD*9#nV~sKqd6GIZqKCZ`(ZXmDa`sVhY2S1-D~gF8t;-k(Z#}g?7b$XFd2+bEbFYJ'
        '`tEKUA?K2O`1_oG?P_XMyUozcHOuF~r{^ROZ9xG~WChebMY@$d)9z7lWo_Qd%6uu;$ew;Qv?gY}i92X+^BUTP_VffSL-hMA@dP>=aa695uaYsd`(|kNfKGOH'
        'wf0GO)&jNZrAfQpmC=#a>uC?uE`s1L&&2GaOw202yL09NHRscAnHs%v9*}i}v|9_?JbjI-LLRb@Q2E2Ot242y?#?Pk9<0g=$liI(wPrMQlL4%jo#j-9<`n5n'
        '9$quMumi7vE?1_t*_5%b?VI1NUD)n;S-VGvD=GBnR6yr+Cllys*Lv=p5Zxuf_|Av<(jaD8BV^K^YWmwe%yV4mEmvk*f>hZzw`|i_X|-yn<e6XBVmq1I^nUq6'
        'yE>q5rrBDRn3!EnAW02ZE6m}f#|-shV%8eaaTOiZ>TAkm^_pK-Cu)?ATe<Ht6MJ=iXXiq2%}wsGdu(&NM-a<tws&@IvSf7JV*<FH!dJ2SI$Z5io9vZ+1iO7h'
        'tvU1UwuoCjjk&b;llBg5l$!7y?rAQGCGt>Z;%7;ZNnpS0aq5*9T$XK%W^)z0J>qv0wS{$kcj+)$ISt#g;OddnesZ2!q3p=&uFb6@v^JB6e3;F-SXedSustt`'
        'os6{G&HCo`Bo943%$Kgrnn?)OeupcSGMTHiaw4?S>a}|y54V-sCZ|0~=CA%b>-y_n*Ck0h=!YA#Pdl)lv#THG-C&$NfHI5DyGs&6RzS&DX}tnU`9pqPE92Dr'
        'o_5s4{JU2y6+8FttjGRcLU5J8yJUU8KZw~~`*(H^ibbNeeb;xESah>Ysze@Y=x|+S>ED6#kKMJy^<}o$X@PZmh_;KsVXGL%X}5pZfi;0O4s=-i$b+?3a9LA4'
        'G3#ilblJ$ZY|~e;@2rJ#^0th9>j?3)_MvaP8LrZbWXzu3t+3WWswOb8%14ymR&QRRsLHDBPTs^g{VGhXOJLvLx9=<~piZg0)<VlE`6{gd9hStcyt~9zuJaS?'
        'dn9+xa_Y&&;%>$ZNh!SZ@tShKR`y*_^7f=y46mf6onvvFitL-%b><+*o(`bO`*(J;cW1Xx{IUXi3A5q_U)S!)whFCQbKhlW`TbdR<zp`EnMB;TCCK|9re#z~'
        '8g{e8bF+W<(!p3=I&OX0ZT@{R)1Gw#wsxA=tXZ~ZS7rx6%o2HML`#wb$DgRkw(Pw=Ps4T9cv(vrC%>*oT&1TVX4Q-+J?8*=V*jq@JoBYP&8(xeHU;2+XArY$'
        's7)0newGDSvI44v0<8U*Y0ci9bzQwSf%xSh$PYCUCN1I9Q&OXZzH^(mi)XgN6FX;Eyj_&E_iZ%P#FR0sdsc5-ruWuJjbP7PDv61mb9Z)8XZfnr+-}bkt8-=A'
        'Da5Ut_|{r|cXt&gcGX6(i-K6Y^AU!GzVl)BjyybVmfyQWv|Y^#$ob~yNHv?Avuy9oE8fit=*hRX!eZI3#>DKEnV4nF{P02-`lMJ?wauHrqH`WlVq)jF3)69{'
        'xtXEqVsX{GJ4dQ%H->SZrcmx^BP5=gdV~+HF^6+ywhL07qjGB3uCwpj+-`ON<<ymz=9wuF=)OzR1Y^JN+T6~CzFQeD`*dMWRf0IXD+G5F(~KuFsh$N%S@wWh'
        '<3+dfFzcDRk|VjZ2bASxXVvRX+|q7B<+bFiWNluhJE(nK<Vg#xnr1n@|L)ovSYVl}-1xjZ$I1L@+bz2!?K7#87k%2hvy0mFcC&qFcg3Q=dM=6GtZ!a(AK~(W'
        '1(wxo?@7DWM{T-l%Gl-lyI0KN>Oi`3vKL&Uwatk;PJVZG(KfF+HL5eJSbbRZRmOVfa30PfZrRQ9OzSAEeJ`ad%gOw@zIw0iy3kuvo4(E+=v<O{!Z;t21$X0I'
        '<tj#p<x;tybftqKo_BK~x!iO3CN37%WB;x>J%aV}?#?+8QeBw2%7>Pzyq9NU)??ekzJ!Ex6KB^XOrC!L-Hp?pBe|QiQL<{9p_!|6Fw3bz6X52Ccy^$Befm6<'
        '_Z!Jt0{izs{45Wk+qhxZGt|s(RsmVUIIk4uWJ9g0hxt-}73-)*IJv`RSx)BHeQil%JpvupBl2)t=CED85pEk*?0J}24q)w|0<!w@OiPgJIs!?}<J6n;=&-9n'
        's+x`UPHq>zG>E-)M)uv(+8h+pLEGY-sA8=huXmf(+hq^PDu%wll(==brP3~O%PzvApO)|4gQ%SK-F;9atA-VDH>=gltqH7aD4+%i&Z=o-CoABkeS{ABcjsi$'
        '?;YaY(Inzz1*9I~{M6`aN7A`9!dH)Ds2PIGaeI}=%zBu^J&769TKua+wAGhIw~Ixm?C2(`QM-)&zS|b{=w7WyfbpC@f@Q&#)TRms7Ffl1moUz0E7P(9>d`jP'
        'I!gSm8a7cg3+|;JjOVym<cW}Y=7*YSX?8UxmNvOVYb1oLh+7?WC+h*JteT~g=iU3)jNRjSJ;xS4g*op}(G&5@rcAPNsw$TA-E|KIB=XRTyxne3+^Uc#W<A0<'
        'In*p;X65hBIzo+Jx-x4PfTs|(&XVMb<>b@tIx7#+=jdLo>(l&c6Y*MGD(OO>m{@Z#jy3!4GG=B;@*zog_k#lRyvr_0#>`h^(bf^J()YfzyT;6R4Nuy#r#|QI'
        'x@4brnP+Bw*PJy$2O&B&Tvyo!_A~~?x(?BoGZ>p&DppO1u1DNq_kh0dHZkWMEr~s^;IfPE?rzRMmOw|gdSAonus=Tgj5uYfSf;hvd%bb;V7XLo48h$^5NC-R'
        'wQse0^2D4>{F<97lQP?^fD$#jPcyV0pu?K2UUT174h1Cnr@7AZvz#6?s+^B!p7Su%ajPeVT8;+3iH6JCf0&j@d#VdNGG54~^8VOWxz9s|j$2(?99vQf>pou3'
        'nIK?KI)D<SdL}k?4+dig0HbA7=0nx?)K83=mei&eL{-*x?=^YRPvDJY%&Z`3Pvl{^YY<CDM{}rAmL$y~?N{ZQU){(~j$bxqnj?_(1btsVsmgA~HTqKHbi4Xt'
        '-oy*eGOayj-&rFe+NxP9mR*v>#OiK2)!YNJX5U>;^Ip@nsV9d?%MMpAmDV1nCBT?XnNAC?dX87i5dEQ5dAl`Y&Sp33-(AkFJ=xO#iR@F$1E}lnq+JwM?4rca'
        '?z%E9A-L<3cKbX2%iRRvtvGH~=mlr3wdpU{0VO8(iosYlyEbKqt5*Waa1TbuOTW&}ZKypfhS)t?y=fBlim$Uo9&R)5)vCe7DtvcVcfr+xGBoYW+6`jXOCO;X'
        'zDiDS?@9OCrEhIQ0Uek`opS)$xqXDbQKOTs3DR*Z`{o}$G|$*?j!E@p`ubM}v38}Jc5au%uHFcJ7hD-LEo0_c)&y1`=iw?mvpLR#^$4FPqhqL#CzdW2RRu9S'
        'rA=R9R7s`G$*gZXH#JJ)R#j<jPw?q&4V?2~S|cI4p3~g!+5_rIDbu$VPrE)3cO%_(DSyc0wQp}6Ywf)2(os2wyyQ~3&jIxOmg@^@bL%J*%axhbruzULc8|ob'
        '9_fnZzB_lRTty(Uu1|!jJgJ@@%}!>)oy=FU%*1lqQG<SBtxxxR=>gOM8>cz7MTN@H%V%UiaU)!=49&SDsRPQd`%sguL@RCjFTzOc(N0?X$wO)<Q_OhhhML_2'
        't*s}j*hS@JCJ$A?r*<ya$X?mDI7iHQmE~iXdIY;i|1PoUb{)5@nzlu|dUMO}WRIRy?P6kf*Z$pY0Y<Ba(UF|?8WKOdS)SQ09kd=jf^~Fv^&k(ao$To}x9lwE'
        '%Di8}m0gltD!uYmDx9-y7f}jxsiZLH3D2;7Un8q;-&r2770i^m+#S@i;A+ik)vg8@?FAd*D*407Gi5AOqt@gPDG<0xv1~PEVs_UqNj)7d>$>;arH`K_eA=3-'
        'H`^8o!F_0ixRt<uI&M94&1B1|H5Ob_3Ug)lnu%pOndaNAAb!?k!Bx-KS#I+ir?qzVHgEU5v%5BB(#P+dW~jBl5v-$_Y0paITa&lj)ekd8RbPDoUBy1NMpmXJ'
        'jFVs2TCP%$X+{Uh!)>!@YYlm@YLEx(5v{FfhT1un{wEtae_8p^EJ$U|)(DqRf3SP-RV>lkcYj^q#qv46Mrl3Q?g5k}bIXVMp$)gRY|7-<U6}Y;H5=h7rA*&r'
        'zgp3o+skT%I_Ge`^Ju8*ytA9d%nE`14#=+7{)D(M3cuEDT3a)>*4jrNF0X)YqH;Q?!(~@56+7j4tuW6_aQH&xp&pCl3a39<v&ZYuNI98Q-kZ4c_LN22Jq{qN'
        'CN*jW3aHt~@3sY3j{T}Lc{q7gVz!*VdPer$EFartbkx(xwwvucs|N8)EV_eCtX;3~_t)ljF6W`GE{WX?V6<}^*;aQC$nJq>_T(PZXpLZ1KFr&m2v?2LuydJI'
        'CkL_HX3<$Abl;S*t4op&ggMWmi&&LRD!WG?A$zZRcU?}*`D$F{WX{9i!>zTB-d$=Zdm6{kWt-k!2?f|G$U{9ydr#JLc8_gt8KU!H=D>m%%O83|YoEqo?~$=@'
        'x$i!-q2aRIW6_rNUHjq=%c#=GeDhYOw?8YYRJAg#akSQw6>u9xcFpq<tV*Ecivn_U6#DntjP#g^S$z;(yB5bM+f(PL#IMFxdKy18+&+k9YLxQ!3qdNoN4v0Z'
        '?^DbAt~E-bRnv0H^X?o=kaJvlt$koW2aad|uJRgTXqJ|i`n#OWctfYV3g?nEk+k1=Vvc3?n#XG@vTx&!)96f@EJ;4pB&zD^G`Fr>PBlB-bpYdJhby}zHK0cC'
        'wJXe|J-2ygVo5?cv47Xr{JYCJ?K#%Dm9+M%m}$+1=sXe9qa%yuUU8M1v<t01Hcr+Exy>{2YZ2J5XGG~MNOvbA?RF7JWf#GxmXyM5^?t2*{~XlFPTA&p09Cc`'
        'tl~aG->P2g5fiJ~KeJAx-J046mL*BL^7e&ApPU-CWh>F#D2*p-C#{+qp(S&+fB5{BfB5Sk{@dqo9sV>7gKhILnhpCp?c2N_(;xr#vvFM4^;qY1Tlw+4{{Cmv'
        'IE=%#F7q%f+j1<$&(`f2k9l79c{;{%|NYN~X;{`_v2n6-9_HWu$X36YW7^j7*r&yg?e{<1_SMFHJC4JDaulCv{@dfohxrYRzrPUMZCj_~Shsyy_GK$>Zm_||'
        '!S8TBw*9cFxRUiS^Xprdaq_<}zHL1G8f{#LZJOq3FTTz%VBN-b-{)mI_To}jzwfw^edp85uN#i-7^W>gaVa0Af7x^_lP!lo@qI2X#UILatmCkZ`?~8@PU~os'
        'zoy-vXz^0#ZJ2G|wr$?$aV;M5at!l$tc$<ZX)RyCIuBgtG;Pc1Pp-UgzcT-#d9lUsVBX8MFii74ZvFzc;mzyW*I_$+)$M-o<$e3&J2smSe@&ao*X^vW!B^fs'
        '>^6_Z-SIRQTX+A@saVbS_#?k>zlw3S^2Pb{-~9T0-PwMu<;xj&R>STO&eufoXFRFhpVjW)wUv)~@_$<9b>Xe=L-CQL9SgTMFTOOF@}2rJ9+$=6w?A$6UvUGz'
        '8U|ndeviKIw&L6Tz3hDIy3PKErg8}#qyM_^IDZMFl}l*%<+#nhcYJwH<)7`_WPXF2|CRq*@pgvw@ax-oH2b!jm4C;*`%?8M$BHR;@iF_7^%&r<&EHb_#%C7K'
        'w9LNrc8Ltj&WD-5L;vA1m+x-$-}b-uy*F-a@mT!-F22is_4$kNM^wJNjkvch+u>oS{Ihl2%=fXsA>Xl6`NTYU4Qyf$D9gH!vQ(zsM&FUgG|9sB$M1o`FVr^Q'
        'm3y(E{rmledSJ87Jd~A>#n+BUK99ch=JBPx7QgLr_8am4@SRzFrhnHs%{HyR0f(bpw##GR_%`MpmaBc*{KYJB`@4sb@(oQMgH~?P7w%AoFyB@FOnmYBb<9ig'
        'cOEGRTYOpghCbG{d}POT@E_ac$IP;p8+P>HpU2rBtB1_345uD({4K4%q4#wx{%j{E`VTy``y$-RH_MUa5o+>>;E%365PYi=YWRW2{&IV5!{MQ0^%KZ<VDXV2'
        'hCOO-yrjiXw=!t@J$PiES=`5Lhy0yKw|Vw>x{nfa{1W!qBZKdR;^ww>H5U53daT;ZXX$}q^0U}?*ye|Y9Lav_#)9|#wQfThqWv77JcxN*^{`Z4$?osf*Q_50'
        '3oE0HaNEdo-F-<MbGgsg&G)G<5rX$vJ`ztjh_<W0A>VrCBJwxxAL;?egUDP2MqfA{d_8tdz9l_=7oX{C!+#v-gkNX5?|garZ;)*GdsxcEVel{V^Ue=f4_9UC'
        '<KfwJ7!TZj@Ga$IKKxN`gj0W9i~qFvwt1e3_coJxEajj13!mcj^<`NelD@w^hw(kM#xg4NB@YObUn?=+Uq|t6zUfDD2LDl+Quxt7`}5jjRr@w7Z_UqI)}{ww'
        'KWNIW>ZhQ`S%1KO^HZ6ncrxV&`Roap@6~;ltMo<Zq0+C%Q?zN+tcbPh35Q?MQvS>jkBzlAdvaI29Xt4og^bD{j=xt~dYd2T{zyIZlxV}F@;})9Ir{D^ww&)_'
        'BXsW`GdY=yKl8-E!;L><f3fo{!N#M)>SvSxl1a4jBfw7<&um6cF3EL$NBM<#3|Rg5)<v>bzZ_nz@8UA~@qOTdJ0dB$$1Xw9@9)?-v=%b9@>*t+TE91ccgHG;'
        'k?&Gp569s@*~*h}B1`o3<%fbNY2||Ot?0+ZLdf?UDUTn&<C%@(3A^oOLNc%*{pB7L$K^7~iS0|*kEMlMIEuTQ7S9kk^873uWpDZU@0rNLS9*p}2I$RCI?pZ!'
        'U!VTA$~QE6ibBlu__viW!QX%%h9q5n@UC)zdaUtK<eALwfu*dA{30e&2R6{LYRLD9b9fTzi@V(Ao_4c4d=vQ9j&r#Yyj<{m;|G4sj}lG&9r$VNrNLfi4*ph`'
        'Sk!(rv6aiP?irltDE<`v@{hSpn*2}v7yP05OIXXS!YemVCH*w<3}=$mo786Uba)_#S>>?v=jb(u5nVj&mPymN&J;d=P5yo)_D$<de!WgJ+pEkM{p97mBa!w>'
        'v|P0wnkgT=uo#z3@=QMleJy#c^Q@vgM?97+zAM*bp$^?7<oKFi35}lAFH$`$<ez-g$TE}j+TWjV0xuZ-*elnHhi6|aT&yQuLmA=*%A2T3Hh<pb_w9c8u;u&('
        '`GHxkXpayci~UYKi7Sf)qL4>7&$;|8_d~5b@ci9+3ObNX`G3l0_9(=Q8tqN(=j*^9zt=iM@S<|^<uH=p_=55mENAE#nWpbN-<kfIo0LE^SLtioa{(*AZg_wa'
        'o{o*0Mo)ekvk82Md3IWcDz1Se&rj1bFpjZQye9V#H$R~_S(_8(^TF$|@}Z2IKmL_COI2J(Du2qJa!|{Vf0rqt|E{kwe&9D_lH2)FIS+&gKkkQ3PFQ~+J5>zX'
        'wA90%TN}H<&*1VS4{}}V8-Kh0J64wTTjV#MkN6&w-NotZOTlwnKizi09sG+tH>Vi#{7+yG!rsJ+^&@yM-;cj(|F-4eWFGc1!S=WxMWcT*_gd~|ugVV()MJ!N'
        '<x#nAeq$cScGl7$kJ>1G{Bijk91hJUH-9~zmy90V%it09gWsPo`eBm{+iPWy4}R9LqKiMH0w8{QQ9?ypriBEfiSs;?vbBuv9&;9QJYTkYa(TS<9qpIm5wZxI'
        'MiT88$VT^|I|%CKN6A52LEM=o3H2xt(Tb&ArU4#<0F@4Zb^e~@T=rE$w3#@8C8OtAdAQ^a`30AVlBYKQ*htMey2=MV>=CMW%1PO;9!EW}c$IKy@#+~9t7zgI'
        '$pgw_*`JEXD1Q;;IisEld>GHu14{|I__Oo_k<-mzdAZvC(DK;k+uzfNZ5jn8^cS=ECh=r{l%?Xadx*+#2j^TR0be|4_Xy~R-ZGRM!FQX#BvuIlsl@cWeqm#='
        '=$Ea82_~?Z4RB%O$SaSFft1m!{gEJDJQXkHefj%4^$<U9<>Bk6g=b<Dm@98ykO!|E7XExD_b)R|KYGZQ{gheCtk-|$=U`-%egFyH<T(oe=((Y9k}{xD^sXEs'
        '9$9>wmn)Op!gu5Di{d!mL`FZ8d>8qB?8hz;4>hJgYzn1AQuBq4a<FkXy%0`TAWi?wqg)N1@E%?y9iRcjScW1BLr;3W9+)L}1zF`?dm_NM4&@C1HG2}{1>m%<'
        'QrP;k;s*SAdD^>Z(dz~FGyrRkgFt@19(`B(4N}u=g5u2Fm?!6c_e*)1JJ6_~lPh?ll>3A(PYH=r>#_=P@28J{8yk01+&Gq(0RZiSiTg3`YYb>)@P#5z+Ot_w'
        'aP|q+TKRpx9zB;H!8@l}U_G#M7N8f?LmBmbZ~1ndiJ9aBB@nf8DLgR0O4(Wm(Uf=LNn@Eu`+N4?L6BH@uI2mj-##dVJV4Cld-Vd7e9-H$fWOOA*<Yv!25MXK'
        '=rVWp2SM=j_+=%C<Ilve-}mxJm{>Fxd3f;cc7VPt(vAW1@*nv+^7B(lV&6T!3fK=O0eYe-v6=_OV-%p%Ysh(^D>VB;7gWO2DBs3jJ$X81Wu-~O$ct%T1~YxA'
        'a{n*UD*($ePcAf3_V?;9Vx_z-*DL{LrLi)wRmy_jj~{^c(f=#GgrnS&o)xX07|t8#^IBHKk*Up--{)$2#CYo9?`Vq3Sn4~lA&RnzwO9O^r<lIUBkS-7T?Q3$'
        'S6^YC;CRhd7Ph{^JVzk_czIO9Y=At`AfaAf<v5s0=>3uSCST2@aPp<#o7|V#?5Bw&F*M~o+w%P}$&Ypti#Zm?Sk@d9y%<kW{ZA-`%464$g9XrZc$^Dme&e?U'
        'e7pO;+vGEs4KRHIbnwJzl4Z027y)B>pemP<CoUWo0KJQ*-lRPAAlT@08Hqe#_;CTIZ->+e1IQb1Z!P1OMc2e%C!2CEp#|RtzV`W>m2_m2OQfg+{a{r}z8<|+'
        '510P1C8|>_`D+1hTFQ>AQRstBQ<JQ_!2Mo%#>3_m+67GpOXABsd@KS5`s4MR@S|`98<%s*WAjXcInmCNw84X#uLH8lRhFf%M$Y+xB+K(0Ijuc|^4GIb?s~>i'
        'E@wK6o}>&O^@eHD#>&PE_d<Bl_`D9J@tzS;f)7&RfZ$N1u{s4`j82B1<X*#g#1u>dpvL3g<{NX}<?tDJZT<j!*GYNc7ZNow5PW%*`@&?udE^*LHzjZkgx@h5'
        'skFh$zyW0LQNWij9i-yc{peqIuu%SPke(8F<T85#J$YCvm%G2B#gk}{_`Zb%8Cp4USxB6Dg5)l&PJhT=)~}j0`FG8{bT3DwQ*H67p3d%s=`xA&famLZq+Bc;'
        '&R(e;glI3B{G{{+P~Nz|b1#uMkKMH5%a8Qkaqv|O8JeVoYjngs4tsEsrXL+m_8r~mrA&+{Xm_$4PgJIoTtQ2fk6Om)0NI<k;#+~Y<aci6Iq&81uyTAZKu6^}'
        '*r*%Gp#9+1K7!{XgU2M_e4507tI`7|<d%2mCukgN#EIEVb{E+9>Wk8s_CA!m`G`&8>&$;X2sr2E&_<gr9!r@J9)ZP<Y!D85=@0XyCU)d(qvQ^LJo?j~$vH|;'
        'Z{)QEHsCMaV_KP3%xh#np8J`!WPIx!D@WiKoeRO>Jv6Kwi2elT5>ocO*>_xEJ08IWtT=#97ib<kv9m1v4$7v;LN`GyHyZF<<T}W1o%}L`h~rz*<NqcNeCnx#'
        'r)5$f3`91<@jxD2?mEghKm0uhn6**~sLLxHzd~PXB?z!W2^s=yIy74x35WhY!yXO3vKICO-h+uhM&Fm4WY@4D;+JSump?mr^8U~~b$|&|hIU{T@Jyfufe(Cl'
        '`?<T4IQe5K4_J^Gzr)#&P)RdA_R(qb*FAteZqiWqoew6y&?PFrjx;2=4U4Z(`N)V=JK#4}Ou39aYHTc9zqzqwLr{e7zDqnI^z>mUA{^()MrG|e-fBW?U=jId'
        '@D=J6hSa?DwkBXpPcKH3gBk9U-<Llv?d(VQ&aZD7f-X@$un`{7%#$0-CJD79%&~=@%iycDd}8#B{AgW{IEJ-n?vcvhn}?T4GB{s99-ckh4Bn8$ea|-n-|@dR'
        'D{F+AzL=k_WUiaWoNbLh$%9}a8`jfSm`1)5r8M8^uo8$ok(Q<DPk#*Pcc6zkNq=Y~^&lv%$5_Jbft4HVH_%r>5IrpNZ0O)iN03(2=+D!47%lZhUJ&n^oA4vw'
        '%H(0(fbWBgx0LiA&O4wqaOhE5w!UXLdc3+IH<Yw6z;b_R1OHhzj_BTdA+XXN7q-B%0XX`9`u`IoeT&@4*DQZ6F&|vlR|sS(Tcu5~03lIL%~Jk=jBKDB{?Z2D'
        'dvca9fi#f=cnp*~@KEHZ)*MN*v=<`zW`!+F*@zEno5xXKC7uwM3*CdckthNcl(?xs*bOAZml(VN!L<)?&k5`S7@>Tr2J6LBO|Q{R7>IiuF>yxvE?UY1!FM(|'
        '4R{y0ne<luGilfQ<DP}&=1<v^@&g=jl>Nv{qwg4mD3ks@$o94o1^loV(A(2)|I-Jlsk}^IM8S<2ppKL*N?+eIFVr8_4vkOByA7Vy#uEVP6qu7wJ77I{jVk!T'
        '$ljlfrBUMcY<f?Y)~H7gN&Bb|qPOoWtvo|{t1Rf1U{h8rY`b9h4bfRDk5E62H#h_S1K{iODk&(B<uij;A{Z1{kBgK-0{sBraukrPk%^TBkQt0Do)^C%Y>16j'
        'JMMHBM!{4({efKJhf@i+csjcgyhr$>!ZPyH#g86;AjB$p<(!avp#A&o>B^$ar9E;HAh<GekmQs2@j#{$r#XP^y_E6;jVB<mqi;ITjn?CU8&@W2^xyoEc-&jb'
        '2FgIiBbzvyA%SfIE)e;43e{zoeNI!4XE{*89fB@!%nVyl5d;`M=zMQfd2lRetpaxNK~DfYt_bC6TPHe@UXv;HbYnB}%1K<e5-XdaQTy{ZZnE546ZFc*`C}AH'
        'lEwICz-FOD5)6^n6(n8%S}Xb2>^m@;0a&?Y8F<R(2_emj73PBQBv#LH2&H7-LIQz!Ks?&mKe{8KdP5dCpi)Ysa3zoNpfn!RmL$g-S=4mnOVTscF)%`7i3wGg'
        'UcZM*sO%8GmGS7malks;gnvN)10K6)O`b{1DY-scEgs?`bC>4*>N}O^9Q64z)CNfk2zc8^At`glFFP^Sizn^sJ(|10GMfd7^4K@fk?<HzU8VVTe9=m8Z;+bG'
        'GdH4Tuyo3nA3UOIiI@p#O4=t6raQsd<o*B-#`zKFCIMsz=qP@T7AbF;z^za={npGM_9!&bA!G(*Qyh8%J@Q83DEa#-*Cwey*wqM=P4<X~29LtNtb;9HW{Xsx'
        '3pmy8=~$WB5rs*^f(N$9iiS<S&CyV@5+2!LbnVdz^ffpt|9=4!<M3Kca9q+6$a=sTyY2)(eBfV9(ZrMGPE0pAjwmB$J+kRKdhRh%WtXYN80{&Z=3GK2ffxbk'
        '5y;nFGG*?aW^bhRQg)DR02Tn}tP=eIyo~b5i^j4fj$#JX!Otg<bD^yI;_<8S4NF&~jEoaN^|4Oip}L)YWBERqsV3!0yky`sA--+9=1nV~NOlN)q+AdjgP|qi'
        'm@UuHs2X=j?Q@x*j)W9nNVF`5xr8NQK`av;G4dHH7(HYFo_HcaQ&$ck8b=4c3*Qo}az`lCAjA7smu+r*;tWdXZ&t#}_L(6vP;d%&j*M{fb16>QGCCNPA==zQ'
        'PY^N(Nd*xgx=}&`u{aQBkeWfkz@6qDEZ9kS!y~D(-y9@(qDvY4AXkCC!FQ4j4t@_v(jN4gP4Mjn4$cVmu}ow<_4d~XI^=t-1XeB5OW%8bjr$;!yB#Ebj0X+^'
        'EX|1(fsLoxzREV~0mHB6REVxk$@2B{3IePLOuyVR#2Ia9&&385BfdB!J`BX7U^pMb;8`aUeZrCFcdPuFuUaro=w;d$V|k%X88?XLo4`gSF^F<N!OPreVX=@X'
        '07dIb;-$_(uXGR`0RCbyMExSm1e?AuJuk>3($Dm55$!^FL3;T3uJH%#In{z*N!rHXjh>c*l9&*vpbdNV#u+0-4gx#eDv#XbA+5B@f`jO%Jr%Ze{Gv5N%I+zL'
        'b^~ENk6s!;MxF$WouVUl07HrL#CJW3D=oOOyb@0D1py7+9AS<@lYzxM`4b*TAs8Hf1D+sHG-O5eu*d%+#%jlp+QCEN6e_-1I8xj;>FEH$N|;VFBo2QOET1yx'
        'BdW0$_V{aoVf=d*cxt4YCTf+H>}7&(D;<du<(9t~UyxRA8*=9r8DD_#(lcIzWxOI+qb(!i7}%>`g?K(V2{XiVS<ir>V(bWuHtANt1>$ss7A!n)k3$pmT|b@5'
        'WaB_^6JfzGNJ<!g<Nmg1#Dj;4VrYwsef3v_T45I~4^bV74d>b_kP4E3HFRmx*8+_XxzP5eSpn<ifO<5^MUK!nJP|s`_TcYIOJyXXAW7a2Q5v9k8~{@m()nE)'
        'RG>uA>1j%qS+GZA5O~V#QoIn!nIG`L3P6Zb002r21QjX(Nyz;y1=Xg#vq=){NfJF*UnOv<M=2v&2A*g7RhGnMKUj7uWEjDawaR04iy{rGrx#2TH3HKj41wyI'
        'HYJhb!MEF2A=R&RVaGU}Xd{&T0&q1yt~Qv7atr>#f#3a%EQ2iJ92pKRj!_X4=-~s$lp%u?5tS#19)@PmIu|(yyv&H+cAx;l(*Pa^<DVnXl}_dkKMx_#F_pn4'
        'f~65@1_Tl18j2bOfkFTzB90*mp@Kx$HENdYrNjnR(<H-!oWe0q0wP2@%0&8FE1f{$x09+Z>{r-_qH&`=F_G{^?@BZ$G%Ia<s9%KPdF-gXLn*!s*L0zNhe;O*'
        'Te+G8G5K7om(O{m9`#`A36!67!yBP11S3BnyyBAti#&>kx1U_5TNT1C-Cy#1A^V{5h!zDRKEb+>Isl-tBPZd!_=Y)X2%)!|6(#q3L!>{4I7p(DClZ0;K_o2O'
        '6rMCj1$A&Lmtc_5VVfR|IPLo`{(69YM*q`AqcaL$%1)5cP2}Ew<*;Er^p8S)CoQI-Knk|05(k+vz&!flQZVEv(HsHFLlix)@)-9=7%9<?WKHPPLjZ>d0o;=S'
        'd7KdHA+N1u>e6%|t2D$5a5~FV3s})3l?N*2UDLN(qU8ePS8Eh>nH~Tp=(x%@n;zUAdeQr^>?$oGG(&`%c4-8745pX9?+A)Y^&CnshzZn$@Hxv;p3{E@h~d!+'
        'R!Js8<+;tmN;qf;0StH*;DJ>bEM8<x5b4OoM6Pd?f#giUa;s*~Bz;j~!?qKJ#X|cOcytkP0QMoQON&id#<2lK4Q=CflE!HWEZ7WaNMxVjJwY1dWyLIvA9x=y'
        'C;S0GR+H^KKvp6-_0m9kxbV9INdavwMP2AGVMvAwX%<*y#vsEJVZ<4$v=-MmXpTUyRXZ253&;-s#)bLn=K<;628T%c?-ZS^FkhdGWGWL|AKK1BYfE|8eq%7R'
        'a5#{~XOC7na+OsS(POC3xm5Ztt7w93j1(GRUmFq>Z6sr`-&I~g<H}#3L8mQ&H|Y7E4nil{$6crnaA*f=rhQfRE)RGMh2<oL3eXy~ONjkmhm9%<LTBi=K&Muv'
        ')PYDL)>FWHf{VFwa8InwNehH&j=$T7w-W3f#Kfc7CUOTN^B7dSnTRXe#se|RPOdXcVa@JGXo)|A0R1dtkCt=vF&1evQNsJWoDqeVL;#Oa{(ihzB>k~BzAh~2'
        '!RrHD6-4d{tuGkfo=$5Q-S0X8dyN`oFrep%fEQ6W`{Rc`ja3Qq$8sNg((R8B2LB+K4oqzPDps^=g4Gd6Cq$n+L@8n50g(;#M~*=x{zqg8E2b2%DCINhX2I3O'
        'M`9Oj5J-nE^|Y&q96G7j#~b7j!C;XV&?MOC_zUK{FTtwxT<T3pyVK=-xQ<XpPa-%8)0gn<StYmu+k)03DP9Cg86l~1{`>aXg|dW>h6nBGrhkOwIEc9hY!P_L'
        'QrZRF1yDCnLieFLxC1{SGcDKbL|sJh-iy>hTyn;pHZ0AbK}~)ZRKWvPdAP#J7KsjpZ?Ho#J{w4XrY&l35m>^j0VzFZJ&rMn@e`az<|N=4866xzM317bToId0'
        '!KxV5P=GqnqZ2v<|CK>x{P;>xXp)DHqFx3;M*9UkGK)Ad!WQt1sUFq;3|oU`jtdr@C&1YlqUTY%6blzHQ9G{!o%@$~4L@;k0r{4Z&7TJvH5v<2mWKHXj9J7}'
        'C77}S9r+z>As7^eIN2%-9Nl{PKnzZ+e;3U>Apz3&13TCkA!uQCG6hWrI_$oSn3j0#Df<J5R1O_H6U6LLKNdB)*dTFwQUpgpNaLO`jKR>CRuKLve)5cDP<*A7'
        'FgyA$cwfsb6<;VceHVb6lpBEO8$lV~no^&jQ_n#fqWdA;9zSSV$}sTChcaOb;427{>^Nz&(N7iRw8SV8IbdA??;Fk5AuS@m5R{q_E6WpN3$hd!@0sT&oeL5c'
        'l3-ZzyBs=nvbTreWK>cVeR^t}Wso{?0_6p}@jXLCl$brkck#yzIB-bo9I?*?q~ISb+HfFZT&r+|T9l5=&bJxH*DwjaiIof>MZ-WzBnLif#1vmN0xpx*dxEtA'
        '1j$Fz1|EYZe~7B`cqASW!dKpfP%yAGK)vVJBjg~@<vcP#eL}7}2}Tb?3&RH--{kH>Z-satrbroud~ZXP9WbpEPbz$uV8OFqwZ_N!%F|qU)g}UId^^U2Q=Xo@'
        'Jd_E6+D@f7ijI!v+z|vWoF2sHDuVI={SGG>fzJJndPE#{nn;K2R=nOoXuPf&MQ0Dz7VqMXa0<Em;R^!6rii%MKFBxyF{AAhlRH=l2Ob<tna){cR|h)#nTCA1'
        '`*+}8s^(p`2pzTPY~l~Gm$eu1j&uiyk6l_$u}&TU`6w@ZKzPhPhS<5AfUN9ujK8qY5xMdbh=M;F=>fx)h6nFuqKSrqjk*Ko&@?v*D7apckx`tO<k~@IB}vCl'
        'Ls-%KL+!C*sWpfb9|SmvIxJ9mSR?GP0WU$*#up?}+RC=714p<mKsbZaIgM|UlQFzwW)`*3V<|czeStBHCjsJ2*kdg9NiaM*X1?iw1s1Kf{i%dm*ht4$3Cw<d'
        '{$J1m_~Mi63>jcp_|1CGQGnoxF~D6fJFoO3*KoQd3E2fZ!#2~;B|0}H$clQ%SF(W{Kv58fs5u&!ek!1)-6X8jTJ_wAj=ZF?doW&uVONGyP;(yh0y$WT_nxHS'
        'WC9*Ki!UQ7D(UYKu%g784bt}kD-RY~`B1QPf(PbVsTfjjoc|b$Y_MviD}dFMe=s(lqxx7uAcMt7b4da>=oNh=s=(RAh-*ia8+7<x%&NdA)-dA%3YRrTA__f;'
        'V`~!32G%1kYQa|4*Mo=RNQQ#9sj#ys<BoVJB8T5X`3294(peTJP7DKViA{un2M`1xBQAeZ1s>2%AW4MatZZgM{PpKFg@{wT9xO}DN9g$OvW(zTVnhf?VPc~?'
        '<Amm!Wt5$($jPzw7@+b(xfEXN;I9*FN<-sTrrhu~u=m@bH<U*flsXzZo*9%?CmagT?C^NnDG<aWg))L52Mfdm)$l;<rPmPuN65htYd2h=fS`pVOD7(?5)uj%'
        '>6!%*iXa}Qsmc!a!yke-)r#2ZtkAMN6nWU6<?m=GMC3#fsFesx3P=iz9Fha~?MZ-#7GPhIRg<RAsCuShTr|nYl7*0i6`$yK!Hu9UP)dn5*T06xhIATivjo9+'
        '%30#rJj*#ro0kT`#!fb&@lBNY`=dUPSUbnNey}zUF-0Zq@nabm$nlN%!NZ<sXkIWLhq4=uDhgw)U<pd?8D_~#FqWl7xy0(ECYkj|_-2A#uA{~jU*pjV57LTM'
        ')tCyPBIALn!`0%C3ts1gu3PS(nPZD%0#j!xt7(WDjTEGQn>Z8gVW5ajh&VtUSX`oQ^(RKNTlnA;DolJowpkqTR@M<~ate1gjVeSy2$k}EV-WPnkj6l|Mzx(o'
        'zJ}q<cBo+IpwBf%8$fizJO7uM2&Y19P}XgJWSaCj%fAX$`xZf8+zco`J*N1QB$X5WBW<TCa^4{Gl}L(3AHnm&S)H~H=*T-TKs-@JZ8sc*23R~Ieu7Bu#|Xm6'
        'S-AWIj0a!-K(Ol~W)qa;p;Jd;Gb-6ABroW9SD{5v4C0OnG`h$h+4s;m@<hh6A&;^nfL^c}|4Io|(1m?1%u|q{%U-MR)+hu*BQ2DV@aLgnwVL{}ZLB`eA6B?s'
        'yGTZ(*d3wR47>VZ<4C=eg)fJA?vmor3qriBbYsX_czI4xTeSZ?;qI~!!)3A4c*buI;`BJG%NP=pCBn0cm9{NN0|3k>+;j*&tM7CA!Gk=NFyHYP>Mwp&3wH9N'
        '-NQ7B9U8Ue`HI_~k@?ZQH$llJ6!v6BySkKyIW^^Xw2URCCtRWq_oZ8sMaBn?jRoVnm?WAzzfBSfSbj*hj~6dera81>iqEbV%v9My2u2|f!Bq71p!O-4q=bX-'
        'F>FdBc>v(_`UIWAeFQ&Bh<wv75V<dN+DqIVY#D*w@fsh(BxRF2;L)&~v87w2R^tqr=n8D;+oY-BD;?nwCN|RWIp}S!bnHj;T2ct?l-V1oMUl{>H1kJ>vlXs-'
        'lO{16kRAz;2qSPHh8r8@@1cpZAD^_{aCA8YBABSIVba7|xrzd1BGVrrRS(muZWK`);j$!VM-+^hzWXB7uI`LxpQZugVv%9cvH~`Qv@awEwp~CsnDCSZJ^J5$'
        '4(rT8&TA0l7;L~ViT5WE%mMa>X=O<=1JH)Pj7fk8VQF;@fW0u@ckH~CCj(A~u#otz-E*Ko(zI3Fb5Yy^0fL8>fMjIAL=)DJFAT90rJYT4cf@`~)*k(DoQ|0L'
        'APpuA{ONpzAXy!&XNFGjYRPKLEgsbQ5gPxYMs+J-CCtt^ht%7`<0*s>B*r4f#!iZJi-w#e0pV{+MY&M~s{Cn*pTb@}#I_#oCO#u<NHeL$CK|f5C1&j4R&90z'
        '9c*A_Yk8gQ0XjE+Tmq4*(K^}P5>`P+nZN<Xpbgl=V7qL#3>bKMlKrskpOh#U&IFv5W!l6#7=wDd&zsU@ju1%udsrd93iS(>I^km(R?Vmm-&ae-*{Mv8qFX`T'
        '5dI_5p@mh85fIL&A{?Mn8RB8iLkR?;XZ5uLAhy#Io3+ry>yZxBAsxUYcvD_MAn#bzqc2>|gHt`M(uPHu4_J=-pE?P_FSkf@CSjOE{YOGW@-qntO_B!37Ap#I'
        '_k^o5hGQ+MsAz|xX}aLHyo+=-z6@7}AcaWoL&xgj=44`ViJ~o>v*B8o$Z2qbAl}o$6mvy#Z-adXuTb*Ahb=h3Fh(^3X2PRn=!?e>DLGb<dEe*24*Mj1Ib;ji'
        'D~1ntNs&3CX}}>FB9$^WtQem2#Ap_Xn{~vDDQs`VOT!O;s(=ZiJXC*S9gg(+XwIpFA{;?PKA0VD^CoFgOrQb6296d#6Hqz2kKw~3$9&LTXCi@>p8Q-3>{~dF'
        'uqVVynXw{#X8BMI5~iPoaeIgKnfzqo{o(61$fFD<{7#2<71lREIPTc=P6P82S1CLh!+sszyTV~$Q$V?+I8T#$dP0F*i6+!8*kbT*Htdj8LxQ^{GGBDeqjFch'
        'sD0?Q4{;5L@)0^re>B46Gf-xl$*^)pv7*}vh5jVr^GamE8I33k5^I_ifeg$v-n=?efdF_Vq7F<O#maGt=>(tWCP)K;ii$Qqv}xrO(l8#D>0t>fUO>ntVPPFI'
        'F^Pj5WekE|SboBOrsQ72QeisY^w6P00)rf4-8J%AXrE&u#3auIW$=zPWfEaWXygf{Aj2gC3-%(DaA-)b>me%HD9po<Kv=~qlC;%=Gb(B}8l}(^W_F3368=xv'
        'Frk6l#oG>&Kc#c98&;_XNxSK<;{vejC<SbhFlF2Mj7cq3d`Cf=*d<1VA2mG{Dq0cpfgB7EkIrQh6b7Ih7i0|LK}e)+x=&Ha!+D*=xENQLo#F_84nb6pDO7nA'
        '5Y{U8kfB`1lX1b$S#+KLPAT@F7Ouif+ov$|M`JGsQ@9q>O@ocSEpHs|D4Ie>rjG?90La0RMWoxm(f0vWgvRj3AQlCnJs!*PW?WQ|=)*)wMzk3UIA#g}9mveI'
        'fQ0wY*nu2p_~H4V(jJw@=>wCCOn4EuV9qNL&H<h8wrM63`b+4Rl%bLUpgtMGut`p2vac}=vrs9{LQJK!fyay*Q}QLh4BtEecW(%cw8{*MDU%Gu^_MptLIvTa'
        'j^UOtAVLqzGG#DgtxN(s&*Cxsu-gV%q<bnUtD)1g2Pb!u4zH1a&S8@x&JWw?Vg$299q}<o-L|r!SMdqsRN<7QA-IU=XE-n*qr+lNdJg_Bd1NcSD7m?VE#sR3'
        'fyBJNX?blC$|9z$;-v>mG1$YVLWZ3pisRpqbuI$0<1HVayX&lWKVtwl+hgSlGRm&=Hvp+{)`Of5FE9XdaJ6NpRSxlXUMFcDfa5X0Y?%3cImsUyUwnj*{dfby'
        'jA8lb(MlwmL0a8l9Mdr>@BHuxMqxUIL&EfCdIl66)L(-bRK$=RxY2Zm7qM3KWC-wVTsSAisR@nv82pr3O{nnL;Pq@}!57ZLp=k43WZQK1SxmXuu|l$CQU_)K'
        '12AT41Tlx4134U-xU>uJ2y;?67s%%&Iq>>vK0?`ri;XxHaKi_Or-$fuSKjRsXYVY7-OxCNFmDQD-Euhtqq2&4;rpA|hQ6OI>knH!G@uFK<H!WGO;Wx%c0p<b'
        '9M)lKGYRC(U@H-QKy!^zH%OQdRRBN<jhQ^i`lT0(mI9c9F(>7c#oJ+_<LnPxu*enq{EVpzQBkO0Q)HeYYZImT2w0445MMcI(^8rFlVTSsqXgh!i(Vx&(PS|M'
        'K|7K<wVK1MXC6_!jH**+p5h#qpD>Grp5}L8F%NDdB55#P)}XulpUY7f@+SO4a4`@H^D;*nO!H<wbS}gAn6Ut*XDKTt24K>snQ=80>$IKL90&XsnttIT@03w9'
        'nZu}b1#C?5>fK_pm^g&MtQ|c?F!8*hgbC0tgm}VbV9n9k-KLnQB%Z8M<BSXxnhptlYfP(v-)&+}K2bz5nq(b<i(S42-=<-YatQJ<;v#ogK=NR_l7z*JM=A=j'
        'RXdU%R*)?Y;f+w%<Y+0WvVxy3EE}5Z+&s0W@b3sYn3<5)%V0!59%v5&*Dvbm<LA-A*ajphGMyH0y*TTUw@d$K`P=}&L3UFwKq~T>y)v6BTKqh~>WGPiyA0gH'
        '2s*S%L9LeOJcr%$V|1O+zR{o1yJt3yaC)%eMoIxcLV8m>?B|(*tb{X}YT`i{hy#<o;mzzuq~y4}9VQwkBa_7(ezkd)!J?4(eJ4;jOk%e0`3F;Jj6E*q6Jr2_'
        'LyVxcRcbUy1qaj3-p(6jgas3n;Ly)1LWP_*J$y&z-L$p?1Vl8tso8$8WP@rq4r)ca#B{xhrJ}uqV17~pkPse{<;UzL#KWUF@2oK~2r4}Am2xAF5NKjyIY|E&'
        '0TzYN6e>rZ!y4mL@JE`}50BGl#}x*58X@#fYtU=QkcO0T7E<d-<HtAFB2f1h93T`s+8l&N9)}$^+_P|mViXM+fWHYjVd%C_09_bkir+Mp9r|q)#3jNs#Nefv'
        'zPqV~I>K#M5$sFlRQumR;FuuMjxrG14^|5KDU^)6j_;tCf)|LSQnU?5bc{gjl2M@S0NO*NzAw^7qD>Oa_7#4c6bB<>afWB&;UJR`&~412c$p^=XwEUK4<RY<'
        'La0%mZoth4IF&6<c0<t@b(08oK|D!$7!xP;zn>Dc1(APiBqhj$e5_%~F7rl*=`n{iq>947#~>rR=Y(3ZR5)Ua9Y+fsVp;2;s9~Kv9Fz2|=7)dC7PefHTd(v!'
        'dG7-$v1l}zp&j7vUfO_#P4yORKtN+v!iMP!yKB&Xw=a;0mli@!(Qt6Gpr6>HtuMkN2wpH|NdeU41Vs`eG>)w@OGep@v>4x86V3rUfrAIbAu;V(A*gKOwsuS^'
        'Y$0ku>083(TVYtX!bmYD!|AaBMX-N_{#)pGs9p9cD6EqV{y?@#4mtW(V&r}KGZ=PMvrJi<WgZ{un}ex9Iw=Lezda1eHkn}@(-T6)%uE;Yg#=AxsK&&&14*D6'
        '6|#qpJm$!i;Q@aEl7qv~JGt>G{HgGNz<)qm&?^=%K=!kk?{MvNG(W?HNl@m2bSOL^)>#A+zJds0AmOX{LLz6SokC7H4JLRBUhOzlN_s~5i~$Jx?l<0?8!inH'
        '7UqyF$apW0Q%7h!0XfBb6!jUx&hd>X)I-VkAYN0a>7+3jEjz9s9;lZ$PAxE9=CG0yn*%hwbf)$&WD<*-7y$!gY}E0sSjNyQ4*8XIVqz8zf~}3Y0n+rr3KTy%'
        'u$EZ|x<DrZ9TCs8Xah1r&1(_urh=eHM{?56CsRYwpyM}i2*ZJnG!?)QgUw`lF%ghd5cqZzf3pEn&4Ea2(?NsKuO^hp3;-2E-xP|m1I%cYdN5RDQv@<We6|=&'
        'i!INg!w2|4sH7HjhUM)R4@{H>f}Ai@tQ_d8>me?uJPNpCP+leCQy$}?%Z1KTxvivFTqmfIc&eaT1u26yzw0pdg`rWQH<6noui;Vc%vlqWkZ0l(>~{SA4k0UU'
        ')VQ$1IV5LMb`Jqj`uhQ07jgZ#KRl*rA4o=y9RlECcu|Tl3`GxZGQitXly5OG!%z#bDugl>^RD-p^TsSS(P#s1Lcqo3THYPz4R|93!+Vs$Uq@^b487jmg0BR;'
        'PyBIt&Lq`tOfe3R?qS+gm>bC(eocF6rcJk%N(7o;XhDP?4O%=f&|aN%9y&&ZUdy5ur{UTaB$`R|EBMdj4T^V-@b*cGJO$;=&88i%&~HL_1~AeQaTs3%vQdhN'
        'R&#jxr5sVuC}xUz(D9hjt^t$F1O^yQJ<tFu=FoqVPwHUgd10)?Lu)I}B3M7gELdD47qMF$0C1ry!oCr|oKTG-cE;C3<-kBqc<EEKtC$Pi1cCsr1ma;0s7nQe'
        '*@WH#BNC=CkK0Se3x?Rf%fnAvOf-lZD?-3&dt>PZ1~9~kUz++l36j8nAczTac=-~7C}^ZkhxR|%`k_{1>W7MVNt2n%xeWUo_cZj|=u~ic5gA+jAJA#}Kn^p1'
        '<Duu!p3oYTf?|G|$Yt^0W5fUjxcE<Eg&D#z<P}rt=flo=42eVAz6iII-t>+m7{`d{;tpaEj9yff!Z|>ThQc1_C8_NutZ5;`Sai$OXg`L_LhKUWK7%sWnC$F%'
        'uwVd;dBock&vN#I%=d%<40VutME$a{abY>bwwI9x%N}Zro!JCs3J^SO+FH2qi#}opiJ`Z!$^0Qyv=hpTo#R}qauU*+SsF0rC+*QfcU_}eQ765yBc{ThWw<OM'
        '9~((8Ko5n&aID0t90%uBTAX2=9J4VQc{EC@IK@~x=o7oh3)ZNpW|+P@=qcP_7<S84YvGa{xb<MT!09StIy^<jHAW#Uha|#Ks&LqaOD2vHEURcL!V{8?9r`GL'
        'z+pxu9+h}SAb(mgB~pu^AlZWj;NCf^nG}Av%&O!_kv_SFy<LzTB-us0OLuXfW2l>qCt@J)4w?b)e^<UWbJ1~}mc2X%2JK6b?J!EoPMIDX64w8&gua18cRs>_'
        'SU3VZ$ifUU5=&nZxNk9?=Lo5am<xd-TX@t@I=Gd{HgF)XGTCs9VIT+2DwAfXL)fWp#~5Q-1T=+TA9I12^dy)z4*UMjX_gDcmN@|yT8tRqE+LF+&r^hbpVbsU'
        'rlHT_95GCbI=qiS&Ft1e1SL~UDGzvXkf0KdWXORb9?E1Qx-WE;uso1{*Gig9<v?#$$Ay7QjdXW*9aQ7jj%*y6En83~QE++DG}%l}aauQ!m@$En*Nw6jR`L|?'
        '_F_-%B~BE&F;HEdQ!GXhVt+OYuYHUmmqEl7*M%)KOjr{TsD)sMDL>Z3C{8vRsfP#(D)s?qUdAs{9*~vK0cr~(1Rara)ie6TN&D+T{syvBPs#b=>j#FhtvXF3'
        'rsG1&BTp4I6Semo0d*ChGlUEV`3ZDQ<{?HG7ltsi>BRJI2$wH%GY=AS3*nYa@yE&*Zqd%phyT4UoBEv7<p%={$={(qT49~&ujmjjS~O+8z~TfgClGmdLz@y5'
        '4W9w&(!ke6l8#@nw30%|xS?Yol-9b&fQtba(Zy8vkD*L-NH=AEaX`#K+B4Y5rc;~Qct>~>$!QSQRbe~0iBTie`vF%!QWDXOGQ}GcSNv~8&Kwh^hZv49D%m<L'
        'G4~kUyvo25e61M)5SB_ZmyAb@u+0nTT@Jx;HydO9NhTFsL_c#Lewiio0d5$>V8f+NfGJGAA%o$Aw95cEPH0qwL%^^i3W-rN<j$+ow<se00%3O?f=ey<H+uC*'
        'xum>xV$2-#$LJkO7SF735QISooiGoBgF0jirMV5j4jXh{KUc)kuUj!xVO-8CyrLMF8&FN~No6s|u=E3V;Bl;Ps$E)=^z6n_Y<A~xpJxL0HVlJ0j8Ji~3uqt8'
        'b?#i|iXv<k!{R9hPcwQ2j8}pb<OtZo;pr)usc%S#eo!vwLsmNo3<J-@F+d1*AYn94&{vucszWsqV}a*U=<o;Dl<4`eliZ~tNy&%KjA1-NNF0Bi^$|XAI!=!!'
        '*}lgpJ0WpkROmVDi0w(qPY(_>WCj-Qu?q2c!ew_uLk0IkI^|H!4u+R9&tQ3DgSOKt@R%#JXgKMxI>o4Q6C1iMbl#6zvUGExT!o%T??L651As3m;EJn`h=e%C'
        'nWV$SYMrMQAs9|S?FfN{2yN8Xcp8f{EP6&Lx@)+Mh*X%-zhUz>%))ww>bgWV7Q$`uNg4ylhxl5`1dmX?VPLrn<NEQGY1@PUn)HjtFnEr+9_0uW+6_UiWuW7*'
        '>bi^*k~)QQS#7vh$QTpojR2CkQGtx0y&gpG2kir+XV#IhQ~Zs@Xa&d-GM<7a3Jh<O1DTINM+inCmSu-Hg|8t$foQ%koNX02Xg{F4j3Gl6RT%2$4XhbD_o7ox'
        ';SXW$z38A}#$__X$sgA$V_cx622B<=hOo)#l+&o8^CJ^w!iRDQvJ%uji2xXapw*sfWvn7f@+yCZ2JO3iEstdn2xPQ0Y2h8o-0&$3Nr7)f*oOBF_U;SNmdqBh'
        'aIj$x>?&SD6fd6EkoMr`D8O$Fon#ss?e9s1TDa+qF-K9Pd0Y#H<OYbam@Z9*C`Jbt$23WIV;Dm4IBeIT5;?bpiSVEXmJg?>m~XbK>D&@-h7<#D`gze%UPBiz'
        'tb`dhpr_G{(o*8y8WRs5?!qRWxh-bxZo%9?)Y6HTHm)l`aIzd?p7s*3zKR`SDj5vC9jddSVGJM-Lwy~=P75G>9I;3^L<>MIPML{l#uTFEiEzX&;!ei-h}wDz'
        'TvE(V7Krv?Ojy!F;DX>piB5AiA>Ys_wmH1<_EkqEPxz7JS?Y(G_;!!*ML?{=>%D{=BXOFyF^oUOlr*g0q1PXx7>!|c6UNco6eBBSm<B?w9b@uU40s{k;08zt'
        'XV!ShmW5;knzW!m5cdR{H=Y&Y$f8jr2wE!?>Q$9M2V;tuMhkOPit8}dLXoA{IPc6&LbnG2UoFt*=<zc-c2!cC1+|7TkE)afJg3o**U=)u23;*x0R1AhY=gKp'
        '0~}C3OU_3U#WDwl(fJi{vAvd>W5A*;2674-yi6t&4HOA0dn8Qabox3V<-Wz3mrbXFhd_n-1gkWs9`4#CBuqD!1}Mq%hD#rQh(bZ3KnbTLvF-%C3^Fo;Uom5+'
        'HHIDe9!5#C0*CN77Cf039WuNHGXit_MNi!$BvVH?$l($rh5Qg}i&Ri3C<Db5L&6?Dk>b%s&4UGZNS4Hn9Vi9k=M^5hG`zN8&#(y=F&J4HsJ7Ae0e3SQc}znH'
        'J0zx8tvZ{Fl8JE~vQk+8oE1wrbc&z{cftwNFyKX<bih0#u;)z&M+8E%2SiBkr@XhB#tq%_Sprx{Kk$XdXWxG=z{iXqpda*u3@0BW-SN;DVnHzyU1K^4@COWN'
        'Iq1TV0DmY8pj!6<cq)5m7mt0=P<AB<ff~*ZU>j3NNoe?$XXk{F-cvC)o=l=dzP$#?b`i-q_O>%CDU6lGog2R?Uyz_Q(T^-EAIRxJ;bi=h3|@jxLV7=m>u-41'
        'z%W|_?33=4U&R2TMb5OzR06DR$3PsBU5aJv#*i9vR<^B9E=Fz=#mXifDAX`fNWrQYg@wvG03c-KkJtnl7Mx31)``6c`=99Sk8+b%E7Oc%jfNMR%+wAw853$D'
        '%Wm4bM)VqH?bD*O%jvC!)zh@gy8}z$St6*JCQ+M$P2nQK^Agbra0=aPk5uwf*YIv2lcF)K6VE5I2?78}_%3ydXUJ=e@xdxpkONXBP*WTtWLzuVEI2Qi$4TNd'
        'MspY6AyJ{*W2!V$mth{P;+c0u>VW)P^j5gd!C!}nCNFM7_ekk7<Cib}20Y&_EbL{3I&<14yh9j2Af_ELqGDL-E8@OZzMCURvKwC1n?iuLKZb%0F%nNlIgg=p'
        '+F%%pVKXjfa9cQMgiB8EY-5f_3`r}W$*{n<TrqB)hBv<6*y$p#8>I&TUxkUD3?%VO)yxg2j}4wZ$A}o0g3Qnagf}8H?x{TSjT@LYJ_*i3t_1pq-f2`419Lzp'
        '1mbUcCcxPYP{RR1iDt~G2+-GrU~_!VF&Ty|#+adRLYD;T$aE$y?(lT%cggr-OeoKaXe4uc9)dh9b^w}JsX`d_wLTJuL!=Sw`VijEvt&|!*GzCUCW7cnM?i}P'
        '7$i_US(%@+KgI|#R=ZpaGY}D#4`}Ktw7dh%V}`RT={SNa)D1Me%CXV#BBv<D;c19sXA2M57$eREs7YEyB&>9(sZM9HsfW9|@=H2e6lpLXPB_lZIwXjTpfxxm'
        'JrLVPYD99+g`K30sSuPNTQo;XtQdyb1jz&zm%!F=<XAtGj>`kF*n-fzW9%=(ewiN#GzJHAlOqrk1`4}bM&*v-hDYv$U_t!d-~@SsOu;?QG7uB$8M_fuk_-yN'
        'pmL|P;ZZ|ugm>HsVu1P(gR{y^imKUDWYTNJ!N<o8dPqfw99IX=!lKrmq(ScKz=Cs_MOrFeY-6C<tWG*svvd{kJKndLR;}K|I|U~(ks<K%%CSFXwB3Ryh=|Zh'
        'eXx^TR3`_2F`UV1K#xKPIY1(g@OV(a7((_OI+H=xNu;pgvIK%rvP*kVIOlMs7a{`2AzmzjXdlvaqs_|xCySS+^$5EG!VM0?CMqD>S%{$hZ1Gns=^hGz1BWy+'
        '3vs?(nR^9~lPOi@wNSvLl!;LslNys^q3i`8Y*Zx=M&}HX4e;ou(=;C0IL$!S=FY*(onb}EoI0w`0SJA<xl{(01XK^K01;a}f1_oG$>#iq0>~_~2~##J?SMIX'
        '9>JSTzSKsA$tHc>0KjZk`(gM<9Lj1Y!}Qs4dyH3|RTDNv*T(R!T2vCUBF~CO*&!rtOhU0gi76anzD4CmW0oe2!aXEc;F`<!)|DNvNW2rMP!<*D<Ip?BpH9+x'
        'W`V#MMJ6X}h*?EwZ{iMR0um=X&MA0Nis?La-zTs?1|kSE+BXP{FP!@(@!y0Q!`Q`muA=%HW8NKmU&`aq9EI&Y&Na)Mu_S(6FKeirCI2GVW8_oNtV9FEreYp3'
        'BL)Z2eKDhK;`j(zfy9(4g2zTyxXDR@|HS^7(n}XwdVJ7128{J386OZ-(ysy|^G7YG$iuB2fL44aq1BA6a!(#+QN!WdHbRvm(h8Iff0lQKcA$(l!ICHBg9OR!'
        '4)m_fDThEh<3%Z)0t_5!|6!yo4zG+HI%ur#;(58zhQsHXha>1L!$4UkVGgguviNOS13XbZ2*Y^{HZNbf3S$cIIpnUKc?ugGOrik54EJ7P-hn9&p?}__xfxR@'
        '$ikqD3!@+RI+`#G=Y=rdL(8y*>69w5qpqfz0vIM3EUJl6MgScMM-!{#6?Aii(JQI-5$tBe13?;q5YL%d2Iop`i7=sJN;)W?`0P#;!Hf{1YdV=)prM8JNE&5;'
        'WPKcvV|W6TX0tR!r#SBpD5{H6!o2`KBB|0DP%HjA`2BJqPKUY=`w_v|$mI>E4Vo{!99+gGag^D@&npfT*oac*hhG5+J4;Y{c}%f|fE%;HHt}kNpXMKo-HGsd'
        'he$ZUE6EH+aRm(cm?1kzbvne<+&yNcsl3?2IDzR<J7Gc+M*L~xv{Um0I5uJaKzX3ElIXq7Vc-FEv@FD624Ygd(e>uf7<i6>%Af=QC@<*fSih3*4p<y9fD8(X'
        '0Ikr^`94_OGOTqEy(y%(VNvEibIe9;wwbpf$p|c3Vj!jw0(S=~4FTOgDpw4Ia%QRq%m|qVNY@8~9jLX;;-K$=j0Amz&SluA$M86GAycUegFi>NGzRYKpb@sm'
        '@tA2aj<O{oO<^ZT19O<(v|%C2(g~kre&UXuJ|a9w^pkS2vCE}N874N9Kw-clh9kA<jEFrX7%?Ut#X|Xg2X?zLxJ|^2SQ=B_;Ma(`{Hz4EV-LfrO^j8L<uK%x'
        'L~bzcQ!<<&jJ+qF!Fe$41WPPrJwl=l*<o<BN6lLyw9K3a)2gFr=WrMb=k9gV{SWz(Au5O!h2l)_76SBRI-zs{7*4)m;<mwaD(?<wiw9b9Y|@t-W7M&Q$GXgB'
        '8UY5`jR!NUWa#IFKn;8__^S$<(h@~t2zyny(F}&iygNp5h^q&KF|oLh!$C%dkvA}vbt#7%0Rv(c1eX-C!1zY!#L>mZ71`?m$A@GEtXvg_be|zyF?(SXDllUe'
        'qLPfMP(sv3*|Nrj^RlUpf5IB4HDeuB3A8-?XqY4=V|*q`&v^<G(XvYyZF*Qz;}}GGQHF;hm_Ff^B2$(ip~mz$R8S%*jlYUpBk-4BhhNNyv;0OQPDP8jZ$ZYy'
        '`?ow|)`yaw!Du?g*3Y_!S5>5C;!_m|GoBMmnY>z<CLiIu%yd@aPQtB6j5$SXPN2CM`3NC!EM4p%X~X;EXi&5=`bba}gR>_SU8vX1f{-<93}Z}X%<I|TjQN`2'
        'Z3J_`OsqR1677#xrx0HF?J&m1yj*&HSod%PG}^JplX+vD)c6Puf|LVyVT&L0wS+B;rXPZ&*D;$Iw$ti^iA0{dtLryNKGWmizK(*GVKl>8|M{s(<-}pm$krec'
        '$ed@CvOJLRxD<M~;rkcdSTzbj#|4gt9!1RP28<lWNN#L=!`TCE*^u_lZ?IqH@Uh5ZET^>ID76MGAeMP}>zFei!Q)(n`?-B4t$~|N;?_h|-to)Ex<^Lf&=Ns0'
        'hS8wtT9`f<1J<^A)};<fj@OL~zi3;J2#7erQ<~^lX=Aj``Tz;#BmKN09ijVB`m%x{0ppBJ&zOZDgo)i6eG?mmRW#sb9H6j=QXL+{OJyn@ViTn?PGK0uNm_Pc'
        'qu0O=f-Pc#h2hVMTObTO5fFmq4PnXZZ&&i*1Ccr0KrmI2exZh42pO|5VTTy|iF@5Plp2&V#)L5W0RqaV&T4c&Aeuh>;ba`mjJlrDrt|Q|svTPU!CZ`0gxX93'
        '!7c;c?kdBYaqr)F(sYcZvkUtIi4ComZBh4hufYIF7MKDuy9|V5Vuli|7;&(t8ew_|^EPF21oQNQZgfO1Srp!wkMObnr>k1+B7_d}VjZ1F3vGx=I~?g{OpjQE'
        'PZB5L8(^NE(1v4#c&?BN5wj2a)~gW4iHa~1&^k}jl&9&7F#!$Ba%6T4t0RVn+1#R8E7NkI??VtMwM_F70LU7njl{+Q)Ee*Na7f$LZ*mS#GDyk07MKH*1eQ22'
        '%1t*1mLJ&RAf!BI8dGzSG`umDhReIf$wgr(!%N5bWQuH=Yf37QSs<hdv4<YQN_ND7Z{N2~r<y^U!dWVW9Ab6GkgAxC$G%k+iUnA-PvTQgu7S=E-W>sO6w(B4'
        '2Em+M#JwA)75UT})Ixa)1N3`DvoJdaRfS%TrZmRP3SE?Q0EYxrC&J8QrpFX=CN5buT=X08<KCA;j=_z$!$>{SCGoN5D2@>j1ZtU=NGFm^gMk{OP*+IYjxl^!'
        'b+w@IhU&Wn17}yODv}5AWYC>51W>Z$Mm3?OIn?wchS+c6G4y6;>H*mW#}lc&k8tn70S3jtPL^N8au(jwEO)n!4->@C-Zv_PMoGU>#0W0@t1~W|Y{{SJJ=8nM'
        'EtZnl&Nd$)TQFE}R3AhV01hltdL=m{B3gqAG;I3rVq8v`g0HG<@yd0jk7@DD7J;^dih#`VO^b?|v_PwS?DSm+@2)|wJxGEkna_%iFbK#xiBrH9-hOke(M>nW'
        '6e3Muc(V@qTw_KoHTfu$3!u-%Ku&ytz0i@v5LA8+FDietqFG{{Y=Nas(zAf_5{BC|BXrA;+{vB2wnGZ6mP{61ISw`Q&sF@@h;0l+;>Z)$J{r3%0+uaW!~_Ko'
        'y3JtHJ^^PBpXfIP2}o18+#f;K5-PwF(?rAaSTI}^o?8qX3T>5edc!F-Ffp=WIZGC#wp7bB+69_py3&A6JVs(dCdcXc0In#93B)i2Dimh0qg#^s?2+h9F~~x@'
        '*Lag63ZKNR#Y27AmgC4js(}?wU~6!Jg%=X^S`X~OsS*M-VS(TPiBOtXm{4F&4y{5uk~l-793Fz+x~r2rWO92r!3Zbx2-$1Mip1m9Ll;A&8G$7hA<QaU;6A}@'
        'Rk;|(V!Sy*`YIA3v<rcT@4Is7X_OzacQ~N5Gq-JlS>d^=OrHS9$;yX81j$%sLY$s~v{Z1pV6ufUHzr7k=_+BFA>PL(9L)*1<A^1~V7XC-rB5+Ok)!7j#~7GO'
        ';Gf9y*OHQiO%Rib)==1r>jlw}#sE|Ssc!=OMC&tzpM=z`G;zl0{7fS6A|Kxg30QmXs=yy&csv4?d6A!4*a$8(#Z4TB_OQ+O4IBg{32x{<u<r)zo8&V+zJe~{'
        '+PaC05cK;IOT6gkjtX00b9`W^Da70ua}Q$!U(hnK+j$)5<>SOCD+h92EDeW6w?E=RYz6SCe49r;ya_Q?7}Rh+CY!D?NLAbuEjl-Z^<&T=JB2%Z7&fn~!i^BP'
        'V144ErUP9WQp0E*roAX-j68p)oj0m&RG2CuDS}<KYiu^An(Zk2m08HknV5wTltv*QV4o1Dj;%VO>wpW#95l!nWk`p@KvjfFMP@+3@A6QzBaSc~mOO{r9hanV'
        'J}qA>a`Bbs`-(-3I5kmq&oNNzcw<$IT?yQYU5ElmY!{>jAbRT|-BHvlP@V9XeKXs`!#Xl7u=ic<U$6>XV?2%o_QO{z0NQ|)oiLBsHAsl@=vjr`$?*}#6)s)M'
        '5<)@5q;CLfb&bNjiXmy6PGvblg+8FAJw!l2D$8-V2e2c$@dcY|WbxdKz>0_wm~#X9N_b9axMDanz=XCc!_#|)WxvT=-6Q_OFWffKlI`>_340d7OgwWTXp-Gq'
        '$+!%NW+Bm=keZk(5*dcZ<Je`i=fiUel0Pa|LF*wtO$%ecpqk2%5z=4;S=%BhiiON?oq`awNke#zjy;7UR`)`9UqUm*kP1SkjOc)jJu&Ux*ONFv&Zs8Ae8W7h'
        '3;-Lkf%(JpAk;4s!JS6BU+}!V*>q@Danus~bi!ps?ePfGh%9FoR+vW}GM9<m5*-jD=}bIc>2y;~VE-=j8e(!Bn!P<nOssm;jR&<0k4%`rv}k9<-8dmHQZ-E2'
        'PH%y)3BZBYWr<g+qeNMF0~%r)HH*4wl8=lJZbvyFW(*Im3F`<<=?@*K5tje7gV3YMFc)KbbeKQMWK3q!pyoM3%_W^MXw&$@Y`{e&sTXhxXZz3!s_r-jHu(yr'
        'w_8Fxfrv0D3CLT9N38%bTMTpEv>gF16O?gMia{tNICl)uF2-qR7Y)G@3a_2Uw+N3wB#$sI8Wu@!!WkZ*ADcw+_6%v%W9}5jg_7EBW5AiAvXQwN2YJ@xQ%CXq'
        'VejMMI|MhR3{+&~xRm<~+=WUXwxlz!7crzX?J>5+4~R!zzI4F606ICMbPg0J0!+via7bE7<iG>qN61a2UJoM*@(bpPPC^oZ#1JhN-iFM%BU=aLWm1pOkD-wm'
        '<@3IYU$F0>1=DsWst>b}AkgkJU51w>1Of;Nbdxvg<y|ILVFj|p9GgMRLPE*`Ov`B}RDh9@pPoRF%n)?T0|V2TfgU>*vFKaLyYVetXbVeOg<>&W8F8f%Hs|o@'
        'GSizsWM)7}kAj=L&9VZGOpDR%z^JP!(VJ)-RpIc4bBbvT!2Zf_i3!BR`Vubpx+)bVR0iDRu6`QWB=}>V=9p(Gn)2xK4q+85gFyhoux%Y5wnpV%#}0)i8VrI>'
        'sEc8cGhpldX5m7upzw`^Q&2mG^o`MNrs@}ZVl;gpgUUullkhYGOON?9GM5V70zN$qMtnQGc?eH?(YJw@$80=21_T>H!oJe^i4jfPA=buJXxQxmPi%_nBOHZZ'
        'Fo;_<6U<_s5ILg`&%xAhi7DkmCC1(Xa~!~_V^$ti06q|HCQ-OdFmajYf|;JlFg}KVM08uk5QJ<Utea6qhv*qm`eDl8iLHk$f%|bMf|$HN+?QmYwZ#T!|0%oZ'
        'p>D;XG@yhsIl_|!92YYS86kxM)MNbICd^Sx;QS`Y5Q4oVhM~x$;Nen~$(RLPbdX9cqyiF$F?b*y^XzF7;sHYQg%XIIQWymB?|TpsMD`ETa^UMT#z1JvP@^f#'
        '0Q5}(Nw~-OztMx%uVa=a9Ek&hgfKw;N2D=3p#Gpk>#4i_li_OY0#{&Jx`3C{z!IL&%#<?bI-x<B-WdPV=A=v&3DO!^q=$e7j}CQ$KOR{)wt(W^0UnQ8H4A&&'
        'MLdf21Fd=3J(D`|fmp!4mVqw-E`XVYb{n+GPVzcYKfq3qHU~W8K)=S#v_U!q?Gial*{k)}GjkwAX_$ePN(cvJn>%DouJGkBzC~I=akZ#lKoAb-DDB&!{ylK7'
        'K}XR{$=F>ebYLrsP82_4BoGxdIL)B0Z8KC8#<m?IRbhD17*ma=5VWYb4+DpTW^8Y8RX<rm>NO4O19^bb1U|ishypP)lit=4Xbn1p4X-VfBEu+cyEvvFJ;_ZS'
        'HGHo!p5@`QEDGuk4I$MZwWx4Zz;6JQAW4hCFNWxN*kJCrNskKulpR<ihLWqI9?mt9ctXb~t|mA(9Gp;xa#TnQ0=z;GIm`GwY{(a6N{e>w9>)P))j{lGVnQxy'
        'G{za@q|!3pK=i#QS+sG=EZEisX?s)cGS>5`yjKz8vQ`$7E#|$+q*#<{V<_L3S#k;vD?kEF1(!)YV!=P)(%}a!+C`2t4gwULG(%*r6Kpb)Pq-JNNt@O&X4c2~'
        'B-%1YElh|(Og&a<>S6wgL#&RNghAk!0rHAWR^6pn2HFnr5On@DxB_R>B-9G}tkAi~(8$Onf-vwp#(<T@!f%U-dki=p#Uw4}QZwGbx6h$Yd`wE`T*W?1XF<>)'
        'W6Oq0S7!W$pfvhv%k*aK35L^=xcP0bI#Lk5TBy#&9|}Jv8X!}2sfEQwVGy#~H#oWtp#tB7iLZW$F+&-85%w{wBvkNrqH^Ef++M(v^dmR=5E6tL=d|EjKZ&dn'
        'X&;kkq0>oUI1=YM%#Z=v^oX3-0KR<HiVrkc69xp)xm%PA7&CKbpdT6e9KQ@s7z1Qvm^W%47&<XMY*QC<v~f^@)GC!m@d~#J$^9y3wUo04g<}Z9X$eFT@feaD'
        '>;&OmLGgeS2j(ZLl9+XM;DtD91Aa9C3y;AQ2eWwNj@Vpr8BvFqmqPCf<G2~01#yo+>_i=aJDbEC+>i+Zaj1=QHnIGGIAT<*h`or;1AnK(F5xR;A&dTZmMO-='
        '{xGqRP_0x)e2-Bml0^&dO?JJ+$jyC~ymgv`Fi&L{9@HW{n>oyUxe)nf*gEYD!T>OrYG%Mq$=sGVEQmd%o&ahd|CB?p;0*=$YLHqh2(k3T5Cuzcz~T})I(2DD'
        '^4hVl+JU_=6*;6`8&ugD>!`)lj00?gr@sT_ESgnpSo`8oA|o9Zkg!Om4w<VJT|j@|(TzDoDFBfkRxbt8Cb>vVZKg*khdfQ3WeSqh!EiLu39yV;nlgAIOv;xZ'
        'pcaNLo!FD`LCj!7V=nD7e7ItQ`GQ_l2M!xK-x?G)^_|`5-ZQTP3yd--M%GDl74cXZiD=a@yToDwn$EKD0L-K-)ZXG3hS?0*#!N@He9U`vVHgYK(M|2B5IQ1n'
        'K`Je-0DydZcuOCP20j{@aFv&sKOvYtCkxXJ5Os+cFL@*~*m0c&`H1Oj2$tqZ0wjsV@R<60lA+r>pd+52!Rwb)ieXi243NPSNvzlA1*>pq!b(tCW1`DMmL*nI'
        'bPhwzgiWM~M%JJhhpo|8x=IG#i0qJ-(<BB9ew>9NNceQA!zHv)k}ybbrj}rgU|fUWDv&qL3<g~XH*pf<|0rw*?6x2-OS>P;DN0$)BSkKQe`m<)OadF?6EbSw'
        'A4*EZwqU_)<A^4=XdPkt2k^v93&{+C(Pw;T57Rd1e9S0DXjv+01lcmpAB!<J!UbMg%2ZOvt}dx_%)h3%nFitCg#w4sdE0iV=lnw+#nhTfgm#EHVm7lybSPu<'
        '98-iC^)yaG;#d&2&8vmZMlu5cR$N3M`f;(G^6HX*1t$|19t5sDW#ll6lC@zYZ4B$4#B2|9XvmaEJmIj&$oCk#NZT0Qsq(Ebg2D~)V2g>wFhu7o3`m(h4G@lj'
        '$4*B^%+kYIVvAuUNK0msl#s#G%KiV_I=3|0Z8S-~Yc&9IUyPPgdoP$XUudD}`MPK7w2m?(NZ`M?n;%7WCH->015Bi|0$Bxj%+tb*N`)4~dVnZI@;IBmBld-)'
        'wB}a{%~&w$1SO-LqOA(ce7*rZq`K?|p-lj!uu942j+SgCQV7C-lNSZZBZ3FCTyls$9D6<5<)73Y44w^n1ey#{$jI6#_*c#l9-DAk{`=s2vMQ@5H?@WftfT$@'
        '>?Fpb?K?+oIhsYvyL<G{V;g@m!~2^WuWe_-Dw*PNaO#l<jgPrHlPaBYsD3H8Xdl$2Eg}kAV$tqhsC5O?ZU%YxhHk^{Jk>SxkCi2{2!Bk9D0VZ-{&s$0hM#bl'
        'WWJgRSP?G|GPG4~J<;{&g4M@TqUJzFIMc&@JLN(=3kL|J!0%)ML+9-uG7M00H(!i;th$1!CisK&`gk5x2XvGnyYF|TF1Po6Cn3xx($M+}tgnEW;BRV%!#Iro'
        '5A~w7HV5fM{ts8X!hV@-KU7<IS(p1XNO(Ybw}}D^LucCTXL#&zYha>Zft*U>g0~+fL`@v<vrK$`8`MGknGSJkd~$N`C#MlLN>wuCP;N=a&Z&~&+<j%$tI!Xk'
        'BU;o=Lsq=T;1PM*dNibAOGBqgqHK{uEZGw2$$?kOFqp`LC!vu;DuXnb^r-yZUnLH@WmHgL-Jh?vk7wWkvOvxOSgUUZ!9@avCibT9{rmLS_=o;iR!LsD3EOeu'
        'O|!LWy)FyJh|W{N+05vK(TbCDQ-acv3^x}5j|oNq58_^I(n;QjfvaX3uFs#0w<mjSxv5Ai2=pa1au|L><jYJHg-Tmy>*#?PbsSyJe7;b;LDVSpx&z}tl@cV3'
        'J~1RNg=~RjBueVdHQQnsJk=Q*h%!*t@>XiQRpS=!zzB7~-FhS8dkFX}xeYv&5FO+oO)UiNa}w^Cw&_#=pkP>&kX$7JDQ*vn9N*e;6w%ruv+9=ck${24wS~y2'
        '<#qySSN!gdr)1yE3_A#0#Z02y3icA@m1<&i6(nL$E%o@mSo(qbxOet&diA6`Bv4AQiwEj4dg=6J!x0VSPiB6i<hlU@19Hs?$4pXOxLe@_QLo4n$*FL!F8+T*'
        '+swgsb^PSXb0q;p!r?;GqMrm?V4wN@tJF||+%p7VhO%V8VupSXKA!erUK|;P?9p$rBU%CtG(3U&_7huR)Dg*3(!j-bL!69C6p!CyrBq;+8*J_Q${_eD5E3HI'
        'BCyqrg3J-<Xx2A@4rTMEKC1adk0<a{X>5-p?EFpxSanj0;Ge4|l0{2>D~M+ltF{i!VMs>a)*MPcZnUh$h2^I8<GZEU@-P5j911y}rfF>%O#rrA!wMOn7V^Lu'
        'cu3H2Z#pb+_eCxa-#L&ep#!ll&=H-doc51$OBWus%Nw%2AAhks8}^jL%Q2KM3I?ikSgay)WU_TI%6-M4z*}|#C1FBo?1H(Ro1Qq$WvcbSvW0IVnZSx_3gC6I'
        'SVCAMO4!M^w#IR&M~vDOX3hP9&CrQ(u;qJrmZ}wcAbf}m+18Mvn6RjGTaVe*df<29ER9j|D69lOH83ocRNBdK{{vRLKg+BFfw92_RzS6*+Z=^2a<k2{Lq{~!'
        '-FFZ@`?8Lx27xg#e@t`q?%zu9-&xV?3Pn0W>O;D1hhel(d+ver1uawre8i&MFSj`YnFk%zKUH$A%KKtCLR>TETxX7ygn%$0)kuQ|_5K;CLTXXrAi!&4N8@U!'
        'Y7t20iXN)T!N4%;9w!O@9)>MJHxIuNFPyrS79lH%-~hJ2f5i1qCM(<Y?=#E9DFG&ca?bZ(hX!XR`(Y#~Rm+Em1Z4JJOA(b}gCh546)biOCMwu%89#Pc94lsC'
        'Dl5%^kPHug(2S41Ga!hBsN8Ywe_I5QRs}O9(T_(5M;O@^FbGBSFx~BTnk5YWzMSwHKrIH@$vjST9zG2`miHl3i9iBx5+Jwmdn5}DG*YnpiohWt3Aw8QRA>Z@'
        'c>E-x9>%5hsx$H;mV5R4p}^weu5TDAj<@MZ+bSoHqmgJCa^SBYli!ofRKRG95u_BiQB@!?#Yv(`JG?qd4w`|Xh&twFbjt7g_4~GlsKFcbn6&_!st_7of1<Qu'
        '@s-?Z2n|(I0WwBAN0fO{SOI3EMz6*INNR_XEG*=EivTOj7M_HXoT6|yc(?bNZlU(8)B==HqE@ZS*ExCHlCMiAs%_2W%#JX|Mx@Or$-6<=rv?(#R}K02Q5exP'
        '5;E1|!tO<IkR7rN1qJ1lub261rN{FqXNHv$*A?1-i9=gfo$S&d>2u-7by}q}r6IcKC|?Tu;bl&KyhoHg;0V5ZXylQ>ak3fLB~DL`1N^o<AXp?)&ANymi8oK&'
        'vx$meCQVlSNtm1Mr8lnc)R7N})A?RoD1rrHWY|pLTW8Xyb;b)yU^Ggn<sd9-!4}My$fDE}w>HV#<Y<YAfWN2iB*I=-Pp5(!uwfCo=!!o*9-syrbx1N7`U+F?'
        '(Nv?vSHngFNS;>yj6M^)%uV_I{SX9aKhGFvC^j)U1PDlR6}U)7Je?Lgq+<zA7~fOopD%y+Hu?3*{)#eQ6$Q2>hS!C<uXVpZFIWQ;sU8+SrVdD|b7e@OhvE-r'
        '&22&DvgW3%7(qMs3vKnW&YcAB^fR1!$&flY;EdeWUAN>F6)fa(r6U4O{6@tPK4k$$HqlcC7*UVd@t%nsEI^BufRdnTvR=<@HV3g^T#<b0I*5gbumc9?S_vkn'
        '90%+G#V_>%vpFtM3RJ~7MGTF-Cj6#tX%CBPP66nIPK;sb!}D;y<7<w4pa%e6alC5m4JeDq5+EX?i*x=l7fSw{Uaw>s(x4G5w+z0%r`4jIJiR!%gWV<Sk+lVY'
        'ezI<E2w7AtHnIap<n+&v1u*CjM6+4RSQ6OK=dR?I6bIP9cCh<|mY>WhK-DeGY$fgDKD}i@D}lADy3Q~bmMPE+ak8)uV#Z<VBmioDX_Bw*>-EUQvofK5dZI1m'
        'ifrMkCz{KwMd)Vt=V@Sxk7ft=Qw|Bs;epI;5(2`e-75W5<ZJ^WbJ?c&WVp^iVrgPbUev?sJh@2q4Pcpx>2MetO(HXe!5^1m3XI4Okx2$cuh7YnNiYMUr~e*C'
        'aF5>5>BzQ~+l8(=DM6z+LzunT8>a_JPPbatHwVS(wsHZ1A{$n$dG?oW0^phLR2e%nJwO#09<a6q3G?NMp9<RMWksMzkPaYZsS`2CqFUNXJQL1qaE6i8h;Un>'
        'tM^-rC7|dN;|ju*mB99OWD7{dNd{0jfFw^Yu~{Kqex@VRpi<0idaD#E*f5iqMI5GP`cK?ka2Tsn9CHt#uIOT^;M9f7Q87U4D_}L)v4W5rSBl6RYX@pwxm-;u'
        'eNYUp@QC%#HHr@6a6wQVakAKLBtfX?{wx6zbJO#1HO~i=3Jr^ZKv{WQZnZ@}LKm$)ZboDs=+nI`rO;!?#=*!PquCVU0m%MlGH!(=&$H0kw}|x}ttNAPb|i94'
        '(=f1EWIa$seIrGZ#NpFyXQv{a(I&=nEQJeS*ao$dykCJs8EY?iYprXc2ksHja(~TbqK8M-I3sV;?E19|7WzVSJ~yxb{a2Oz@>8-5o=qO4g*ndo_8BI#R#>ti'
        'FfrtR0r2>d!2&i~;Z}`~N9$|$PaS!6kwrFtQOi#cXG(Sf_T?m3Mr3#tfp&|@o`eVqRRJ^-{J>{(3)*fE(n%)tgco(ZRV~Sk=#peIlt-st@H7nvN++b5!5jC2'
        'CII&{Mt_)0PZ{c%GcbHZ)}$6EnO3xRv_H}`=3Ks2WY1*&2hu*1Y?n;%C6>p?@+6QM;i7qA`9~OJYFTlMUE2R(3cj;&hQ$-SAtsUK*N#_zCG~!-pQy$Koc|=m'
        'Qrobk-I0JsE}?z{{;bAG;En!)2OW`j;<lHNX`z(e@9mK?9)Lz_V~&O*H^)R>0G5V}dB{(EOUH2A08sCuT9>y5@jLl@N^u_yG5b58D(b^BL^=tLP&U*9I)GI_'
        '3mN~7cmfzlVzQ7!8LQACbCh{R*H4M&g%QY@W&LolW=XA!>RgC@WM{mS4Bw=IVCKdS0J+<6n(@dzK#{ENE_+|hFEyd-+O}ZAN%}}f?Iwy5MjTW|vngh0B3fo4'
        '3$jij0h=HlHo~Cax-&fwl4Z09tu5~>@qsh-?a3LD%XPIdWCny_jk_|UVarQJqJJNy(hBV7k<JFs2Hvw0roY@**iA!s#j>GvfldVX&PAd}WixB+Ih^fRO&a@y'
        'bbbakCp#38KJWpV0u2*k=t8Kkza)0ZJB=yD07tG<B`og-kO(>SkDUwZ0SbQQqo<C?TitS~cBj0tcSpU~`*A3Fiq;lMj6hlBdVx5H^V6(d2FOWi^OI4Zfg)YQ'
        'q%qM<h=vaCR^mIY5deJ9cJLKn{tT{h+8;In&6~GQMScJ=cUh$y+v!TS)ggHKd;3I<#iQ)(3Qi3YVKHu3{mVcJ^u%{gwRI7UEX-{q3n0zpv5zMhi<zDzaWO4F'
        'ab9jcdX#90g#kwD&rZnOGm*qoLI84rXh)VU+pva+Ss^GxrPRIPa`iygDOLo7j>Imrm{<-+?BLXz(HPC&Y$3EJz{r-oLI|#z;q8R787a1~?-Ob-^f9$DoC6Bi'
        '=0F(M5G(vPkHMh1B9<*#B8iqtoGOfgR)o~ZDt{$kr~M4i(XZpuX8`kf9vAT~&^@JjuBa@-L>GdYk`s<)4gbNbGvaT^Fd!S&)fe%)Ou-N;s5%B8uwOw-6R(Pj'
        'l7P_LETuFM7lY}^t*+QA2&Mkg#2P22nWqh#7Qn|fhDYltNFPq^oJ8M;ypc)|Q34&E_Pqf2NNA(lb3?Z&U7mo?odY%_Hb1x_irTN9dE9J4x7ql@<CPd{Cht;4'
        'u7In{6V#suFjV7QJ2SnFyCsY$8*|u_?UIt8nBv#9Eiozaxtz^Ua%l9kkaq_zg<f~tuw6%zGMaNvXa4XZ(jiML1t3HI&vR6!8f)rDW^Ob^($IzHG;l150z(Q1'
        '(d|f~!Mn-rK*$mjYBV3xPTxBd9yDZq4@(a+rj-ly9#d*4R`yoU>md=fl7ZHJ`R`XRzWIHtPBagUpoXN(g>)09aqLv5Smdvzp<}e2N+K9f#s-8YX^_uGH@L@J'
        'h4f~EDKU+d>%fL(yCQd(AMyVB!=Zlgs`%C(lp8<HU5>R15LWeS@_}NB$qZd#j6E_2LUxMg@e8y99pXAlM#6c->5amxXfTMNXwPH{?H_dz#?Z*AIBcc9Wr?|R'
        'l)*%6l8nEJ#hegdUmtVS$lZvHRIU)YmGp?n`G)bhEWo&9sM*9HcnAr^F%J%3&N1wv>{>HkUiNYz3@rJyl{s(%1!R81<XRFL1WHM#XLYBFjxbhIA5PLhBo__m'
        'A5nHMmRj+Fz@B0=Rke2C0Q(54<Ydym4xknx4D<lPz@To9Mu}cmNfPW?kYcbt6(kcY$-{sTK#Lt9CAJuD?Js<i{WI|nys*7Xy+z7IaL}{`_1Nh(?|Xxpdq}kc'
        'QwCi)iL2e|bjbA?3#LIeejb2L7-jRDVe+Iapw?y7sKrf~9)#Cco*H2U3aS<AFbJs<GM6L+)%eS0=B|nIfu1J~2C5(OYXSI(>3pwao^+zV!Z?)9g6$CV!GM8;'
        ')_>T-vaaVu`c4!Hi{c+-z@{ZwoG?9c@^bdEcga5CzTma0EkOB@n!5;(hn<d<Fdv6gv=8E!sPhr6sfY)s4|!-xIE)Jb@C{Ts<R#w)1-TCAHdrLJPdSe<Ix&Pm'
        'KBwy#FVlS=lSm};{H>UiVKRs$bq*tg<w{Q0MkymDVh%NWH-?ZJ>4Xmh0b)ua_b~0i3|V>qyN=n3dJ7_ARp<^uYRG>u;-XL2gU$$ipp7o`m%$O1a8G)o>|cd3'
        '(fwqg;a17dQG%>k9oA1F%mf(+^e9KWStR*`=?YfkA1wl`mT00L!Fo$hJ^aO`aaL)385K|Z!D2L4k06{W##edIHXA<`aVvd@*ThxVUr---J*hXCBlZMuh^zaG'
        'b^7awkrn+mqa_vyC}iSU!w?H}jvNfb2f)KJjHDOr-CkSFz<3Ur<$r&cjZieWa&mfyXUH|UK#-No>^N|T1LYc<K82abM2Ol-S0qwa5PV$8PQC9erm+Ktc%%|}'
        'B9!U0NH%jaszQp#!a-FqI51TA*d2eg;*lT#kXzo(Fau(i%h&$cUdUjnfEeuGgc;^E$iUD{G5_1vOOC`FKv)##DWDBrpV`F7M&ZOmNtz@ujV-M!Ixvp0r>M1t'
        '<q8~=_v>pqV#IP1KT9F0!6qE;C#Hy^WW9s~wb;=ijHrv830tJdWc6b-5r-)qns}5{r3AFjV63Ks7QtOWE{nc&{}}Xd4YDacjYPlS0c9x$Uh$s!t&!f07+9)N'
        '{)m6q9~E7aV)AE+MZrg{t<(lRi@FQ^fJOjpNr6r!pP^b^f+`yMqdyd6@KApSf49P$63$H1Q(V&_VZqrxe}dGAmf;awY!vNbx+lfVk3nzkWZGMUGhe}Ct*rpb'
        '%n2xK(Y;CIkEM|RK^~UE4FTsPdggvA#YR&)sar8|a~*A~g98O7kD*-?092wJv77{ISv$f<tkv{O_EWW!q;m%3dKv)IvYpM5D4Z6SDBMPL9S$C+L+?q90#ab5'
        'PQzjrW5|%6mAE~iGfBfU=XM0Ko|0*L_m2Y~r{(x66`#m~4s^d~y9BGyu<o%(n2l3PXC#F?q-#56xva9Epds{NlN4f_=h~MV13VA324I_2JOc_woxNWJfQN${'
        'A{7#??!7d*3+&wsSEwE%ID0eQAZV!{JXAiIh5_EbDF%FR<vKO!TZw$>F*)B;yc?5*{Bb~gR3~yj6}owbnX@|&7IGi+O^nGRFw;Yo6R5Q|up4B=Ll_>?87(3q'
        '{t%(XLQCRvv|&g|gVg#i!8l4$_;N4JZ*0)R`_Ec5q5~r?NP|1brpez@A50W6X_v{+l)#aUC2S9*?if1DSeF1tu24lBwm|GyiJ}K~97zl&K#Z4@(?cPK*N{S4'
        'G9~g48yl_rzaZx)g6Qb+CF5apdt#@|F{s#@Kmf?>yQgMVhzZdSo4)nY+e+CL<{9gkZ8cb$2ZTR7wB2}^EY_iU3#LAT%tDvn3~YI`3vP?kgNzs1V=}yL8O3Pa'
        '_(HqbnTl3jPiDP5foxmsb$Nl#+*(B5$}1M69~bug2?y<@r7#S}1>x;RPRmKfq!%(MrV*jSF3Mopfl&fw24+{K<?V@sCBR;vb6GuTyqDdog%x9K4t<Or>P4bd'
        'ZV44HKQ_~uW-!wYxdTx0O|Fm@MV`tcZV{}s!ypR&!b9EzZW8GUUZ^BO^4$%iqYqpJ)5;c^#eLjH<0m|Chn@;+2H&T~;NuS#zF5X+n{r$0*D?r%RDt(=lX;|5'
        'v}(_t1XCoKY)x(53gZ%Dmgl9}3qtxxkbxd&3Q!oSb8BG516Q(&VY*|h8@uxo1oYCJmFx=yRwKIO?pP#bBupE#hLIfv`vN+6bR^ALr3q(3Jgo99wD3bH4>NI{'
        '_-wflv@+Bd*%P_o{aGNj4X?lvNzjE*Ic!Z+@tr{FV-&OPgCV96s0`JOKs9*l>G@!1S<;CZgd}yRw>Oq_NX%LiN0gw+N`sLDu<%F62FgTGmG|$K6$y9zcrz%L'
        'ralkYd900Ov??&=b{p)?$e2XIw0;-Xyaou0B=LE2S*4_!Z5yGEGKTJ;b>9Z}sbv<=L$=(k6aRs_8KKKCo9u*bvEmhLZWYISrV`$$nKew3%r7;yIw`|YFYt&y'
        'RbvDEQc2)_EXO7GFuiNSB(-mdjfy{Gk*x7~M6&o0;;E1{sK&@gRjx4dfi(jqJp6LSLGqul!=(9XVz2is<54~WR_RK#0UEQSThV99WH}xtTtdEE*<`MaVApaE'
        'Ch`)Lx(f)lR6~dKCCqaY$TJk=q(vT6l~kSsjDHW8))Wl+iM0t$?omg}3JLjZ@SM9!q_p8AW|+w;X)C(m@ai#iTg~x6a8RGODX(G+pi&HDJOLEnSDD<`R9Qpp'
        '%k0iceTCAwY|BS%$Hbayxk`f#C4@mSxTh(GL#TwaM+x&?Dsaak9K5F++Zw}hvy&qN>Bl;B;)}vqxS!%sE~xGIn~fjV!n7#okpIHIkp>I*3=WhQSFhA(2%;JE'
        'lTl-*1wLj7|B=#4c+b@|A~F#P4yy$~T5iHxB{^h}Pk%ra<PcESCM_nm-UUl%eSlfCGG!VX7;hZ1pl5fThGW*OQ}#@_t0G0Xj-gT_$<W$oh4(gj|JL-WiF1>~'
        'AWV1#W${tx@$H5--xse(3wQs*y`9-h7Sl;Qi%tksoxwa8NCx6?kybSDjRM<h3XHukGKet*1~O@Isz*;9?`U&rfsz@aMtkHmZGrfb_p(k^qnX2$-8{J!-70M+'
        'riUiSp$<UvCJflKb}@$dB<_L@)VA@9ts^5RWD62wkP8fr0%N|8qXot7T_gAjn-t^>!>B5kb|d%^4haQhemTzO$!kl}f~E(+z_AW>-l8KF%8W9QH$=`{xMMAu'
        'zK~ud(xR8mle<Ojf!jq!eaCCv^^_1mo$w}RdfMjmL1CQ0Qz8CN%!6QQ84sw^r|#>Sx3p=p09Ga5krSo;_bEvTC~CMOZ})>r9LW*O<l<7FM*x-O6Q8O$M~lU0'
        '3#{G`<*ebL;%q%KenPZhft8>wt-BFUk@*(bqkzYork3~Ti0zPeF}d3doT8FVp2!Z6`c+%Z;LH$DM3S7-;=s?4>ehaQOdQ)SgYuz#1w`{3z9(vNa|2*olJBu}'
        '=z+7k-2t;Hh8VJn-Q)i@Kg?~AC3#`j)8_LAd3)PmkRE<EXNpmIy#OjOW8aBMLU?$La!kvFLDCgUQWRmmIr|WK??$onV+!Z~$Js<G@#&6lyyrpX*G9N2g(D_E'
        '49Dyahtj36!7-h}fn(-CAkp`e)3=Z}ob<1J0@8}&#$i1Rp<J;>02z7TC^ldx{P3t*s?r|}moP7Njb5xZ1MC<k7dWKhw|<ZN5_8G@dFl`TfEsg!wSZc1d9$!y'
        '4(t--kw>$Dvj~J)B}~tr;H^Wt-a6RV3>`p^ND1GPO?#Wj5rV={Az4;TrjbUAvo`{9q=5MrOb5J6Jjn!29w*FEy3%(K2eCq6V(U|rS)p#8_GQOzWyN<Itt4`;'
        'M_{Y?aQEK^x9fRc(LWVz7DtNwo->r{uGn0|sX$ixZAIu#o1sH&XQ9j}12n0kPZVDXTea6eZ5XI5b<iuZf*itq>F!6j%__Eohm$oJh}LGMCmR_`75-BSH(DwQ'
        'UdtQp$lu@}Wa5QKzKTh~BMhYd$PpNh{2Wra2JWv`z7Q}7AWUe8A45-OS#(C)5TA?$UqOZ;X$SwNb$xckEQMQ>e(s>=M3WXayIQy4(g?IA+EAIvg@YNJMR{aX'
        'j&KzV6FwQ4o55%%diH)cL(<{I?f%W|mt!e2F(hDnPRX+dt6LoOL-`58^kJKO4p=gaFqrW%sUsXud0`CBup@%6IbKcQ_a-Z&jA%V6?m3ntQ<QOQXQjL1pA(sr'
        'H5ke><|68&;#WV3Xco?o2j@h&+VjY3P(&)&NVdwBB7bKqFrqPWNyo^fM87m1L3Z!)d!C324A`teizBR~gEs3X{<ofUMx<j-9tQp7G2E|5It${58cHN4E+&by'
        'y}>%LOdjT#0og@f=h07sMjk78N&d=ECMud0HZzPPBxqS2GFaiJvs_4@#kx%U*ffwQhnTai!-V<ahA<L7Xy_gZ3I~N7QzzD8-SMS~{n#P@OLaG+yaAK^1wPeC'
        'M1XXYeI=k!#m$|y^f1pdZg0Atx|AA`<DXQB_55T~Gd8B?=}cc$@!YDWwq$%S+a3z3aMasuZS3hF9t|iqFNcIKhX)dsA}SM|=uikrRXXH26irJxuS?Xuf}8LL'
        'JPEo^o~tTxENOr(d+|kpmyWp@xc#l8?cqpf7~BImRWR_(&h})I++?Z&%7ZulS(-@&&^qbjp(<(p-}utlWi!Xuh`)vRhJAJ}rDBzs*aoE(G%VR6Ar0Qb<w@|8'
        '*bLzz<T-CLvmVSxT&n27ERoOom5k+898nA%2Y3Mo!FN6m0}DAj8~$zIcAyoAhMHyK(Z38_JY(9gN|JEGOz;{hB4tDg|0H9~HFX4{G@q=eyMqJ}8m_lfKk|bd'
        'wv-rJcUM9m{7>`{H6a}q!j$ydXoRfXej{~>9~n|-ut&i9!1i)%LqoX3dwn&p-&3|{QO{WPhXr?=_rxSYf|N@MUdF&$gT_&j+mPNW7QJ$|1M^BSScBYo$qCqt'
        ';XdXzlbDU683SZC@@EL+#de#?KRzq1tFs2hs@udi<)P$$uPGk%lrSknW_jN(sjuh{Z;dpuo$nuK|KVXBFe0==!7YR~8Rxueeij0_^wDN|<AGdp)042^^sIm|'
        'GsGd}VSN9HG<VP?_bOg$BTyG1QNA^O^eW$C=sv@ZV~SaKlM<h}44TBmQ0W{6hy>#DF-@KENTZUtCnm(`?*Vmh2`;)Meu*E+?2GN+q3qPlNG~>%rm+lIB3y{O'
        '9mz@+==Mos5z%Sv(1z9;Gjl}tGFAIfM#9K+a7>k-@H8kM*nDo$T+DiTS(}iZMDmW*C@W^<h~JJai!Z=?QSnrX|1jd*=j5ImtWtf&$2^m4F8Qbk#8|QEE)6^m'
        'reLNyY{;d+qOQR!O%h6%_xi-1-=KiqPfRxb84p&Ehe2i|CJBf#fC@bZjsw5xS!ZjI*a4*t4&Rt)bmfvr*iw#n4_DD^Eg~S<vDi*P>fH?CxBrw&yl_00^v>Pu'
        '#E!PH97p~le_NbS_ueEQTZXkc5VGI4ph+}Hf)%|PTd?&_zM+U`$lC%5l<$NjIZ*4=v$fc}d>~ygW+ARpLyf=>PXZpq++?y0S>m3L0NTI5!+ZloQOM3MIQ@<V'
        '1MEA8@%L-xLf|(+bzu50iZdFDq4aTt^*k&aLW_jd3A(^CNxHXFu_NZBj;hWAW!*%}21npjEfY_eZsD5QJr3F@;}x9z+f&*5RYweY<fM2)8jr_{cI#X4HIRJF'
        '1u82PEfbST2tgO3m@*fMs67c$_IjVu2?fu<!YHtI2sSf0y_%E+1A9M9)K}jP9VFM0gP}C<G@<n1Y6=chv16Ihok%d`9m__Y@%1iVu0nZZSxa@iG_FM>7~x{}'
        'ewtwMhNClL4*dKqCR>(R4?|h`W>dlJcUdZC<Ne*3&BZ~kJt&c}Baqcc_I=)4AZXjGrsUPYTS~UelAE(d5?E9JE^SW{(&L4|L)DM6Itbs4$_<IATKf=&unTT+'
        '3tNNP$P}2GL6Zc8-Y11ww(V++sdGbfAZgd$Wz;!1C1{;h<dW-BU~w)HUD?8rSk4laLtLV*1N`n59Z+)wUxsOlf{$BC`*b!T6AuC&O2rC|c%cYkV4@&~1)UeC'
        'KBtGA2GrF9!~)NfWi#z15i=7}eT=EALNiG{X>MLD>jTAuXbuaG0$z6BJqeB2p|KYq<cOIN$KZne%2;S6?|p#MSH{v!dPw?(WCM)14f~n3LsDD`V3XvIgPD49'
        '{s0kBxb&I)g<XoJl9)YO;&Z-e)0#2P6Nc2+O-%pJ7c+=_>C3Vi=DDP9un9gMG~Sc2CKm3<J&Hbx2?X<{Z%bMue<zAEp)cxyOF9w85%+jpn(jedDGAt`itR;9'
        'gAVz5(MQUmME-Gaf{@*XLmLF0<)44Lgqb~dT;B8Z$Z%5<5neL}R@@aE{fAH#PEI)#fRo<ekeyT$)-+_Y<OGv+szC}pEM|}3J!Nxa(6tt_zwmH1`eUU|FTNk`'
        'dG?M={NQeO7|aVs<`H7BCMf9rs`+dNLn+zg2Z)iLydt$QB+WwF*(*d|x$!YIlYoQe_DjHPIDVe@OaHOsv)rD^AsRZqLyo0Se~wpzG5u$14joI2>e#vN&w3BH'
        'M?9TIOjL9@aC(GZEeIQ7x+7Wte9m}BCwjDa5hMV~dVwA}^DHN%lFP+US-MulG?GXZ`7cSt?hjA;X)j5ZmK+)~LGa}qW+tWa9jsVPchwdvN|c0jAK8!&Pu+RP'
        'v+ZZbLMt0=a~FLPSuIQKF{0X(xV$BR6R?Z8KghA5d$DOGsziWAYCevrrQF_^j7izUef|^15jI>$0VCT}9G!%m-j5BVoF=f*=|7<Y>!ss!gk8Skd;U%USn`gN'
        'wYjDWoKlSTf$DZUQXmshB;u72QXIMu%l1h^s^%N`B;XRkv;D@#R`?zdr)&yQxm?K43#RWD*s8-IeuYSfX-d?&jxdn`9JD7|#6!(#VVB&dR*^NZ6%sB;;G}LC'
        'F6ot3ktFa>M)5mXha?T_yW_-wA<N^YT;k+3(zD*{!mx3&R93oEq<`O6va{BsRTn;zR;sb|V}d(}Cvu3WRu5}wXgLsh5)tkwT!aNhRX;NZY*tcdB=XQc;&l18'
        'brq#I#R24vVgDj<AYg9nRP0K@c!hZ&19rXV6(W3(_RVMpoKW09P<5RZOg(Y<L|4~jofR^h%?eA!{6z#H`3Jo>NK*$<2)scxy|^d;Hqh!vD<l*{%)$_7Nwq<='
        'bB+I$7NZK7L|asn_1W#0*ib%d2541PW>Se6s%M8|C*m9--3Ifc(MQ-N8&jxUa4~^(I0P)by`ANZjf`+=AH;dSUm@YDrlpmDZ1J8YdqC9FdwIc$Y6<t2>}1_1'
        '6SO3qsHXL3|4%0D+Z-J3;|To9mH@HPr_seH5LA^z)D`@s`YdY{Dv+C>_p$zd1$}3W+CcTmzz8apLIg4O_nGAwW;=PSq9m|?zk>93D=C59(`jZbz)7{Qrlh8>'
        'OLy`70I<P7Ce+UDBBLh^E}Ub_Q6q&<7j-4Uo4V|F7Hap|N*r((@PXr!_!z=uCDOYuePgoSO0!KI^K0I>DqlS!=}y&@Rcp74AGH=PjK{{41VPp?MITM_o;NXe'
        'VaRJv?OiFs4$rLyObFo5dF>F}ynP_aNx^FPI<&&zzj`_*M(KLckyekGS(aL17B>+>k(Y85(u!0NUL4v2wX`SCNlJttsxIklPp<KzdnsYWooQn4Tl>-%e#wOC'
        '9&i%4wj{8y$J|p;omb=v%Li(R_ocT+ZY?1UnlF>`K!Qa4P}RRT3kS;ey$qfnPndey5Du+i$*{re23S&>`iEv>=Y4Klhk6atbhB)gl(6P&rI&?vQ<R^Xv<4Ur'
        'F??GQjAoqWd#OL+KM25~NGvzdu$OuYb~F*vX2du9aJ!slRU=y_wwE9r9=kobjt^kkqC%KVHYiCa+RG{3KRDp~TYxKbpm|9Y8ODy^N~=cp-V&eVW`qP*#{YCd'
        '0<01l@Q`h^t7ji%D=>1TcawIUjykrv1-8ivMuhnyj9|ZhoOA~&fsIJ<-U`AbqLVm^1YqiUJ2=5qq(HEs950+GT4z&$VF4o*@kqN-_z7_zu;B2$in5wHcpMKR'
        'MK%;J$xBqg<h_T%tTBe5UT%soTBwMlQJmW96o%k%6z2H}Ay|p#9wD=+-n)GW9=VnGPew3Ky+ES3h&wdYOwU2)R@n$5@Me%gxuMkt?pB_D=(0w2J}~;3MIuL9'
        'x^r27v4{o7X|42qK?<(t`~9?MTJy}Xq)}wmW2z&Sd=3q=CT$*xKXZWNle~;XmXfXm;D|ox3@X^P@?|J73HUnq<NYbik&SO4@yvzS)xJHice#@QrZEi9L$Ap_'
        'tAu<B4RpV?@aiHW(DbJK1u(EF`+m~!C{R9c2Ax_LlNj`lVUJ)ciA-uRp-K_}Ww8RXM5%&0MWU_)0rVC!KjVm;`QT0CmK02hhZ6fWmM#(tzt<MwBoL`#x0%$9'
        'yb-Tjyw*eOPZn-Zd9gObsL})xQ0tE>l@Ht0K%}Z&2%wdpp!|{)Axj6@bK${u2_`XDpaP04Vg9&+vhRoWEU7V)EzIfk!ovexqB_wCY{i0Pj>HprKmXDM0AuM3'
        'a1=9TG3bI{9I2QC5%(+muk9`S%-pQVd_ZI=O$hlL$LakNGJ*eAiueU@N%}+xr?@AEjlfMB$C+eZ<j(SaADB2IPg2vJ;M`Yp`Z;Sd$XoXX+qRD+NWOziYcg4q'
        'Y1sLP`Dli0b0a!lz&mx?D9+XzdVbJuk_SRezOMq-tH<j8uxB9-_UhYuPkz8>XLqu#U<{iU>BNz?V`WZ3V?g}&<BE1L<U1pSHrG=q(iRiDSq+M0z)ogWZC}wB'
        'l9q&Al6fa@a4K)I8R-Cyg<W(2?624@3frEjmvD{<`jqp8$BVh#JwF6?n>!b4^rQ~LWfXot{~n5<{Mkq*(Lg=7`Lu<P_9fUeh<K`DRvH0(AJvmsN(~CdlNo}P'
        'E1Q!Kfm9!+K6BJe1_x(5`?zL!y@FZLlnjq9Lsg_nG7W(k00V}8pqXI6N}dfMoECBJ1Bs_}g5EgwIWu;H&V)eodtsl%ky0-vBShi>s`${lfjnwy2Y2^i>BdR9'
        '9MgzXAB1@kuPb@HAa-ZQM$&`dGjFgN0jZ{VHejy^s?hrCD`yHxat4jzQFPmgsW_XVE;a??tkxo<aaT*<85Y~dE>$IXNvH;UmmdKK>tON^i4^<JBOfGr6XGok'
        '3&98i3_-yS1b7JY2g97DKZC8V#3wLHG=v8;k~m)lu1Gn$k0S}e#1iC=rt9fDYxJaRn8C)Rg0&A(9Yy-=goV^UX`7XzNszwBMmHflY;R7e_~2w+Oq;l(#&(7W'
        'c*YJi^)&6?OEk|}A#_)?+^xu_%LzJN#OLy6I%AKkCf)LmJ}d4tiGv;(nY<>4=uUk**lL&+A=?qkkI5egB{REi0UGr^!NKIC%C*IQ^BIvMogaC`UL$<a`!%Vv'
        '<0(M7%})bkLxd^txwsU_9@U|8ubnjBT)pyx3>aXLkI+czMtd;1Y%KT1QAE*;-1nQUt8DJjf@3i0MdJ@f9wV_R_nN8Skt5?<egZs$q{3{g#c^L9{Dwm!CypTW'
        'D-q^tjfM!Bnr<gE*Bq&L)_?m(XZ#=`;@^V~MJ|$&Ojj=XDQP!$&fA{7`EhPyVySQW=Zj_sxbg3kkmRPhU57#P!vzlwTEdA6_k~$2C`~zh$;<*`dLQ~~-BIFf'
        '_+~A3AMrhMKfwpJvKYoZr~Vka2ZN+%PRrO`GN=1{M=kS^N2I=${+Pvll42x5;jPJ01pr9u0p>?7X7SP=Zxt{oZF<lx(N23)ibovg-%5DFZ)64YL?UL>V@J6f'
        '|EN(N)X6X~29C<5J!Zlu!h=>-2RC@ttly>>#>shto6L^mdj>PhPa()KP+Ke1<IwXagu3QPk<QhLW##_va#E9Ko!Ag=SbcMB76)Z1=ae0{lb-fKvpCvLzf(Rk'
        '7KQ~$*>i)6!2qeR0RMEqwF@oX_^mu2l=3m<D!HK{(yWO9P_h{`bj-$$UFLR{9ZKuXM0L1J2|}udg!x^H^t2MR8pL@V1E%>O)D);_#8SSME`e@wv>B1xkkAs='
        'iSGM*Lfzvq7-<y1U!c%>^L98if%#Z71*@JQjBaQK%0i-q7&ne0#ur8F{eR%No#y!Cj@w9%Wgb9_xKLo1U^4_TZ>bO?#gf6ASpwJYids%i(2#>Gt<>uBvhu*P'
        'onhnXlMTHkGuqR=m5K|irFiLL6TljU$<*s|FxFygPIS)wNtDx*)Ph^BvF-Y*PZ?7M=6K6$B<S)(;_*Q>Mc}%p_>}JV<OObQzc2_P22yA{WOpX)WF&=PeCefG'
        'SW|fgKmQYyOy7dho4KeY<ZR<Bdw$mZ`Y4$eBFV=TqOuK;AoDG5F{KGSSy#6N7gismF<=k^8MWLpssE5`Tw(9}3`#y9W4^BG*kC8K-?c&!X_#>#)Ki4~MQujU'
        'av!@f$&BCW47ivl(^R;$+6-{vL}Yf4s_z+lzkrEq5_(qAr&$t8R)f!;4!OF&b0RVrEXciFSoI?5TnI)Lo^w$5%vboh4PeBpjv6#9HI+jV-jG_=eH)Yh)1y`{'
        '-Xeu(%8?ONp+*}C_`Jm>n1nK&b>D;cB&lR-5rzSv6RcJ25K2FE%ZXZE(WE3M_bWv=h$wWcx=f|VXp~LI&!hCxe^~K|`?F43Pvl5jnl>hUO!*nV6?s~y=+4P&'
        '7C4adr&=uLhtQoSa`64m34==jn`99=`hb`K$kAS5MZbRA&$Sc|RG}p>C}AQxv|Ssh#25=8w(z<uYtzQ}r+lNQ#G*vOgx*x6N<5AjwAi0(lbrE4yu^isQUr<n'
        'nzOPa4M*vw1XJ;)lL`52KzTq`QWiccMX1l17Ng@XYE4^km4HTwMc+ylLhtb;E3#_(#4+~p*<kDuw2pMM6`$#mZIzii_v67C*~D46SIod!bJC7{|3W-ZRAH3C'
        'Q^;|yLT&|8yo;$vFhMY27s2yLbnc1fm`kCD2{!D+J*~j9mlGQ3moOKc@5KwD3oQvWt0^~fZrz8?d#r6*^bwP~K&4QVSVPB-2wQYAeZGGuQCNs|vP)iSgE4i1'
        'rXz4gyLXHQn6QWGlenm65De7#a*{I{n4xBk?N#4lm;e<ThMA}9=mRnPA8!xg5ZrH}@f{uI13Z7CoBK5EUPM`eax*AKsO*#-Fr!r@UVAp(YY0scMsm6ca7taq'
        'V1(qIvqiiIBGzKNEh+>uGhs8wkhvV`G+8e(wr1#7?S{Xf3r-DmxXme3_d8(L2rO>=*pBYEL$Jmq3QS0Nl8+e3V>22O%bvIDrfD*(fO9<&fV^oUeUQ#Tj%+GG'
        'tpVl?k)u(vAN4Uv-4?Mod`-;`FJKtKDjrQS2&@H_L*}r_A{g4J?|ODl;$#D#i2!ZbphME?K-_uzk+QtHBAK4VxVc4CE|C<V+s)SEJ90<@J3_yS;#B=S$na#6'
        '1KHJW&uoF%xce6_$s-|oqw|DhGF+^!nGYF}y)qZFwc`+3iM@AZ?;>81vUoJ1={l+%t|!_ny<b$)STf0L&~<n}D#lj)?(zw~UST#hFd&?{bV6F6#A3Ki-E;~W'
        'm?0<rUNhuRGl}N)Gk-2IGVwC(Q-07+L4AiTCac3q>Lr0i{R>>q1bycr9K%E?w5w!up-}4z9zt3JI(+6`{(c3VW67eR8WVL0{o3EsqW-)<;c7vkzgLP1JT`Ms'
        '%$VUg-5K;8lVRW-%H^e#1_MT;%{WIRNlw1|pkay?LMthVBXRLf5~=Vx2t%FOQ-8l8@@I&f##{GD!NQUT4;#Jov9KQy6EUMlBkF@5E=#ua&1uL4iiRGT?-T+Q'
        'tsJbAz(kIO2k7?UMw8wlELW`BJS~%#LE|^fz=?K9w1r}v?m6>7#JZoQD5hMZsH;};CLX!N!kD3zW});gh$DT01=gmZa4gSo^wI-XHL>^oz;F>Le%I_FCJ-h='
        '(PM}@)&fvTO@b)EJgEV~ohSrF9VKTT^*WH7;xOiu7z#Qzr1SEK-usS=i1p9-VTDl9^A&=DkyRztRszkOBEV#HMfisIT6&WnUGhPDs#RxPqW3TYq1;58&FC65'
        '&WrTZTKs|20_+T%g}#T-yBBU<P!K<3%fdSFghwfoCX)h0O{gB_5kq&;UX{_K?>0du88}yU+oVH4fkGd*)io!^ab>+qK#~0;ocwr^I4Q&egu8-N5DuMC=(iL('
        'Vd+7%@QjFMdckEn#ov9n3@JJgdg|)JB+Af({J*8bm-%qiY*V)rS3wVNrw3-QA^eOMph0=jrO+b4hYLja)YN_C*gJ8hclj&mAR6o<PF~quZvji2@j9@bi%qcx'
        'JoVlHij^Y+Cd0>FrbbfaY~m|L9Hy-?u7gAd{D5s)zcEDNvMEwYzS(4?l9Pv|2Awm1gi$cvi&A~Y91lzI>qACEaF0MTU`Ym&uB<1~Ic)N;ga4^-Zs!A2&Nlan'
        'MC#xGIb+NpXlV&d3kCe}bd2O^I2?@7L_q|?#mF3|mGyg2f+pQn*Hn`oPoS13Yi>Cjh%F-`b!v8$nttvu3zwn-qG=q+1v;U@Te9qp*1N|eD^eh7*;%I(WGArS'
        '$;c>?PR}>I=Y?#;NpGAy-Gg!bgama3Q!NEQ%)*$+s@jrT5(7o*Ikl}+r{!Uei1p-1cftMuR0=K@ypM`kK#=`VRsE=pk{huRJc4eQca~(f`yjyRuL?CdF>a8?'
        'H>43|2aik;`sEQJmG`*eP(B2l=_jE*Ku5VLtG>M&>mksj_*^u9z`NUbdhRI!T#ZV4pBx2ZdSmvOi4qSuP&GmeOqOheC2JW{k{N*bkX9)3I~0;AKx8ybAXp*X'
        '3oD<(d)aAV#+&!v{(b?;fSv((vOyA0kL`3%e<)e@$rzBy5*EuTmU*W>+hOaNP_*8dc$ULMT8{I;Ryx^IOV-0N`T){|<LuyNHuqGGTo=Z<JltdhLtyoQVK8w`'
        'pK#Q@GS4_+A%bkyKpIO416?vTmMk@yj^dGBO|z&Sg8uzp3t1Z)-60j^O(nOfSZPPX+jui8Wn{+`L(kEEB&_JWu=nolsvN<EQJSm(Rs+gUf;mG-RCFa<!whr>'
        'fmtcm<0OO^3)ra5!G1B0K_o}o_^7K5Bjuq-=w>LL64?*q;bzYq&k){o0ITwj5yFt<oBb%oj;57KGt3}Ji%O10>PL^6#z~c1jo}CMQgKWb0(OXc_xBXcZNwqX'
        'cdK)a^b~gAaiR%iK_&(}2wtly8SdokB64k=u5JXq7%xF$;~x#F+pFkfqSq8>mRbS|4>RLO+sTun8gC*S7CHOSL9)M}$>Y<+XcITNZr3nHCql!O6a%(Ir<fBy'
        'p2XsSVL4K%odaC$z6bsLqcHzS&Nf}DFC}Kwi&m|5N0#&_yJ5sa^M^pjDRi%qmioZ53w*7NYj11r(Hu5fMjy$f5}ttEmnU!5o;DId)_D@7+@<<IEF^$#?c~v^'
        'n`e;Oa=&|!LH$yR+k*6{L~RUgY=UV<x`MH|Zpki&6CnaD_G+kE^}U&WdG2`s$fO){S5TNSj3yXNL-_n&*bL?)iE(42)Uj*Qocg@^Bh3#ok5u=tzrwQoh+7II'
        'f8kDMq}1f?!LrGj!q|K{E91T#PtuUEDHUV3S?ZEOagV?+!|xfdk~jlYMVI58#5zF*c8uX=D@2mRCbh+>F~k)?3qP>2MV4hijnak%>$iH|(T4?3UN!eAf%`E#'
        'UTauyM(4a=&5U&=3vUA9e22NL%MG;HfGVews%X4Mecn|mEWhvJ-H|+Dy&US@u()=*|EC&H!a2ibP3^6b5XAd<8d>QGJel0PUT_5rWx3yv0?5)62ZF+DFlu!Q'
        'F#b~QT_-8^yow$7RaZpP%o-nohy~z`vq#Nv>S>Z|C7>6A#Ehlj`;xy1<uyEg-|r-nvTl%BEl+b#unTmO;Z9`I5dga)cS5=)=nIfn@yH1b29q%B0oDvc7o+xL'
        'vl82?_f0bjSQ6ld(8c$K!*a2M4(&=wB_Rz-4V2jLRdHr4#(X(N-XzwF2vwOlc8feS%tON(8kTxp3Lkg^Kq(|)g`ZN`5ipaGZZSUAo*WozX-#)y<)GzdMfCm7'
        'In{eiVys1#Fpw!GhzJ&I-@|CJr??*^`lV%NNK2|&4sYFsi4S4|)s)qgD!)PgVAZ6w2HYXB3#4?AJBcZ0<RGM_JUXIzU{CfZ&m+kVgM$zzaQOX<v{;dn5Q|Di'
        'K~9XI;mzY4(#Of8)CeKzSluLfJd7(V!QTdvGAkjp48qAS@=MP5l&eSwrB+W0L|kCSc}63u@=!{&_UEO#pVbbOyJ_dln6`(T&DW~&%{v$3z_l0mex)6<W=~YA'
        'kO53M*G~M9++%dQsUG%EEKX)Ot7mH|B{3B{9Z_eU^XM*Tx5(O=3HDDB!zvByEc09W1(DjEgnppv7QCFbG2$mg*$T&gayHYEETKj-hJ`}9Q(}BSN-$OQbQ=(!'
        'C%fPY?qLcoPS44T+LRCixI8+(nKd$0AhBDPz&90hJPEjSU4)={qF}0uSIDfJ!1h5WDdF|Tjt<n}Y$pjaB2M@slUiLD#NLx)^8f(SvbJPPR)bR&M`2-sM=I2z'
        'l!>c(Pcf#?>m`-RU$stvwzswY<%x11r0#8X8l?uZf{hX7nnFlXGwkp^zLB&HUJwSh@KxI52;9S#eMRx0S@=_5(F}{pxgF65V2)U}wq<f7ZWnJ>i)>i8MO+4G'
        '0C$m`V+3Gu2)SsY6w*Y`oGF|139lZ}ad%EeA**n?6MEX?k2SgNFCb%Z<B7S8xg;UV_r077>LmyaJ{Ee1t_qDegHIIGmgLYF{xFbL4;-<*0o6wIuaxncfV%r#'
        '!^qYrx!)yqpcJ>R|0(9d5E2miqs}Di7`a{8IgSyE4G(GNXi~;Sy29dddRi9&NXg_@BgJ&rmF%uMn(!AZnllOujE!~@!4ceKlRUC=a8e>Z=BU~~$}v<94`l^k'
        'tn7{`RdY1(x@!DH(EIH=&|b@%kT@oQ%>cQpZ2Gti8;=jP1Wm0_>cSG*iOv;c?G-gq`AAhune<>vWicl!0TP=|=aVt!_qE#TeOQDs($hi+Brwk=+ASe+b6nnE'
        'nqiHMl7}(HMjjHxw`>hTb!Fnvek_|P1nLWCmhuXOVu9yOWgw0MYf%d9`>*;w%^3TFjw_M>DGD9?2V1RsdW)or%#Pc*1!<u!2BUG}y;%w=U=V*a_ZGsj?}>=6'
        'uQ3*7tn&qwz#w2dgQkR8jBZGz>I-}$peT9j#!6*MT10hAyU;&PPNcKFNJ<mQkqIl$X9`HO`(JS8<WIc!2d6e@4K)>T)Oq}Bw#whebmoPnr|MH;b}pD`o0%Ai'
        '1p7q4#?`Y0dxxqQ;n9jz)cL~%C?lS#j}#+MOxwX#-n&pEN9-nr`2iVeDy1s!5JoZGRG=sVi4lJiboZS_Ogf&KN#Aok3d0iEnTp(7Yv{AYr5AMmwnw1@R-neG'
        'R}|v6kg>qL1W1g~vo%aZjG$75yl&Wu0^;WYV|Cc*FsC}}NFTt?JW*6g?VP6z{Xd9l1AL;LuYk`ii-0+oUvEl!NIqrfM4>3s<+%CU5H_I4(C9XmL=9PPN!ErP'
        '5daszpIr@1dpV!kG7U{Bi3;k$ny#tTOZq3?@c`!)*??Mr<Tp0@Qu8nfCZCHuL(RDWao+<Qa`=$`n**;yABA~ZHF+YJdqkAERXCHcGa20C>TmvXfN-K=EqLmT'
        'EunObdD8Co{eGQ20S3DH0i<wR0{v;S(nd`VPw)QQ<R~Krf^MiUB}P9lsSXzpQK5cq0BSAJrt|#B7#q=Ij6<eU&@ysHiZjvi4Ci5jws<$6N?t&{5O+GexFrEQ'
        '()_{;zyd%eH6qgy5GmM6RsJBs$dx+;l!^jNm=+pZ%t7A|IvzGMN|Mu~a-u*Ce`vmjAXZ57CjA+>L<vkvuuMR#@N8+QOGk9iAd))1lT=D~es4M{Bs3oQ-iG>J'
        'r;>^*-vzrM_yf3c#4Q{QofsM-6SmExznJn&0e*6O3m^;9;iZRVgo?Ww@tQyZ5J^$k?Ks`!DQy`m9mZVNhV#WFDfGl8rr)l`AhBzL66FRaB$&n$>X9Rqz#mX@'
        'b0B%khrxhIUm#y%z15&jS>aUIf;_EIaVq>S4YRoTL)68erhU+T1-Ke-4f-4nSx6|LN#y<!BmvDAqPvw&{rg1YVj0xXoU_Xb3}8)}vEQF)%KL)P@pf!8Kc-O#'
        '49+niJ`xTkArz7NJpr~rC<mo%3j%vfqz+O(wL!u*s{_xt!vP6Fve&r?cJkH?JY-*eYDQ;FJaInNZTKQO(^~*AP5J&LOrp~1PR9a-b^_n)o-WwO<&<P`-pZeI'
        'R^!t9T4I5?$L-eS2`bS&6A5Q%s=4XKDVN9uc)r-_z;xh4L(OW%Tw}s{PgxnUNu#+V(*(xp5R51yM;;jQS|%Hccx7NAbS0OdCfw1q3fWFP9~r#FQA=zPz!T6L'
        '4$bMRtp?7=kXf()B$9MT@Rg*u@2eWR5;E-K{r}`;1UwMsb<t}~@&bF2C-Fs2)w+L1dlDgrD$j)gF7t*Tl3gdw400sh=}_7!+JV9GAXWH|@NB&_Buh-s4x#%#'
        'eS=Z4coXzz$?mPq7|7=}SEbWG+L*+$6e}AuW@TXD)?|qJ_%cWAk}Nm0)!z{%uSiy`m6d7}?T8U}oYG(CHJ;|&bto;?&%dpQ(Tj)Ll0tgehg}g#3mO^nXVi)>'
        '3POrc$oGW3-0xT4_zpDsKAGDJXHI8^p=^qX3V$>vj@tyJiS|-6Nx$qxw{kr<R_L%RN|ho!Qlhu)i*QoIUYMnn>7<%3J8T}d69onP)R{h^*rjkPMZ4!2wLWZ^'
        'IV8`3oJ?X-A;?3tW9sHL=f*3fe4iGA8?Ohef#bAL+=YQM$fDc8mW6Mb?UE**pt86ml4mZ{KN|xML|PSzb-4O~^X<SDrNQKqgAE7E`T3E;LrA3F&<>UiA+)N8'
        't?9JFyaYGT%(?&MtBje%Dhhq|S!80O37W~{l&-GkO6EBqqK~2Be-bM>h!TAqsWo~+5%0BH)s>F%!l>>QB@#cvEf{Z4LgHk*q#^43jSQu%f~&9a8Rg*AZ@}Mo'
        'pLh;UX<bnu^+<O1mp;Nm<W^Z+obd^K+qw+Kh*-KeuN){XJP?9}?{o3}=D;<v-a=MCOtEFdfHNRng*D12G^~-F!EdP%K?^X>QLN6O!AHu1pQ6}S4pxkiB|<}+'
        '<GJI-Vvu~wj|jH0wRxfKGXBqCAT~7K;|Px^<d7Aj8Ivk1Ikrdukzt85%t?E%t2j1wi2xCtNd0j<D~k`k<UPh1>-77jdvgnU5vudvT|Nvh$$+OH)UXQFCYShm'
        '{YOhvBq9qD7P4%uq8%~C%S?e0qT{6yFuZd9pIeLkHGDM5IFaHA1UFAS^EF{^1DB_^Kt3gl9p;SjWHs`wka@6b<lBn5;%dp%9Fj$I_A=uXS~POl^kkyoFW3e;'
        ';|*~h&x+L^*N(u&*+TG;?6h|pfhFV}G2&1R>|siW?k+ld>2YubAT&-$_Y{!n@E^Bav2xwuAxqpgGrRB8JQ$<gW4lnK$RRy3y<$pUKYWNk$ss}?t=k)cpLoSW'
        'G}F8q4LhYX@(n@iz#lNTL>MV>d4-<D1fyj<F5mkmBL=YqL!Tq_43cTMct_wk-~o)c2l?JV2=z_MYUb)~dlw&VHVtq20dzvC<Ld3)2ZE>Z#Njq4;lgR{Bjkky'
        'MMx@vf&!#V0FYt@b+kk+&d(xGTjU&xh^t*bp3rhhZo7x@k1&;>fB?ur+)F%za|AAHytncklGt<)p+W=s{NUzL-J<4@CW_;P+a0wL0yPzpD+dvdUO6{5h>-}v'
        's?5>I0V70Yk*&EosaKS$J-vuDU5j*N3<oSCt2SUE@Q`02=>=<H`p$c7ESJZF?wCpt*{u>_@;()w=U89$Z)?PMAnNdUlL0p~H=Gm(oifR$Wg>TF_%4HR%9Q#3'
        'i!~34?w_P5>ZTv$LTBn0Go}PXut(rDJligcMHKrJf^Vi5j!0n(RHNkAOqAUh1ayes-o2t{gx40FhD@@Ij(PLJ{h30yle&b~RcTa+D##yZ?yJZ~AO^f{wZ5IT'
        'cILRXZsEh|R*MTt=NXJ{(O=0dl>ISmk@1+xP9|e^C0lMnGCfIa=Fs2b3*&i+T980j5Vk^MM^s9Y{1~5p;zXHz2}i|J0=*)BVR$A8z%4;~?uxDC3r2`77R%1w'
        'Nj6^sV`nVa#~RVd`ZEw2LgF$@3s(7lLsikSD80aFQ=yF_*Eefa6iCd+WqLqduxAoXN0+}ZqM-Y|P0CC;8{c4Go(TjN0wJBiin%%cj`zQykd}46R%6Trp1_m$'
        'qa0Xrh0&cRA6pA))V);q9Qsv{5n_8TYci#*SmjxdA$k57{K$R5<4?csKmcMHiM_Ap8<5lfoETupkWyhY0RATZVz}joPMgTX9WIk>qDeGQ2(+whC7K4-MQpns'
        'N09FLTv&6<6;1lf{Xj6mM}(<dxgF(9&2{zz3c}pPH(`K7O%ftgfZn=mYJ`;!7!VDDvYjB~{niIe-o$t%Rt9I?64ECmu*$6kw&y#%B*2}T2gmBrQirn{%iMaw'
        'a@wSD;!ub{JC`N}2G4E$$uuphfpKJ@k!UrHn8#J=U^@n5O-5>3=Dw(CS(F)I$u~nuzK5iXuviKs1q>0-S9e06c&~vIXR0`~jH8%X-~U#dNv*uw50^C#D7ni5'
        'T4AZ44X%tlPuM(6DKvO~`kSbewZacc0^#LE_p2-N@ZzxfgVNXJzeZbvznWdFP#6_{7~@2Mr%T2&7WnPGYJL{yBkAaDE4xE_S2B8PRQ%0;{FR7!61<wso(Lr='
        'Mox6T-%6J`DC3EO<xZtKGaZ)eL5Ik4kN%t384h=2qjt0eZ2ylaZ?REhBnOhA*?&QBMtA|_WfgCjtY+-l_k~sZC7mEauQ1ZIwc(vY3>Mm;B?H8T)vSxQ+{>)-'
        'vS=a4O=3F+CV_(9vr5t5bWjv`LA4b%BIE$jX|n>*vXP;B%+e=vFJ((ZlrO{+Xkx%RJ{2euGY#W+vP9XAJ@rQv#Lsb`mJ;`~{)j0)8p?oUb%LP}Tj26%(=6+R'
        'zjv@PJ?igg)G=T-S+1M&Naz<{im26nfKAr*Yu2C4+{S{EyR0|6OKwMr8~>C5bB$xZKLyiU_8VHx6!Z{>D8Zu8B0_IDgP4UZ?L*#aG(tYoSG0Ie>@rrd@?)`r'
        'MZ^!tG+uWulOe!JEUmiJKpPLk!)j-^RA+P?tJL|X%|*l-<tY4ajk$TL28wzNWYU!0o2uYZMuDLeq|7b|yustBwagAMp7$Fz&-e2`(S|cH*`_E|BuP=$a4yP&'
        'cs~o6_Yj42?;w?JNdY3wP+Q=n5hZ?*)tlUeltY;bPL(}S*z>pXsV$}A@}=IVl9lPBaJzAmO7tcmD7>OSSUFG(x)DLv!x5Gq-7;?&FN4FR3#40-zmRPZcCUEL'
        'p&ekFfxcs|^(2dEL!#Uo7))ANuvLSb*JUCw4dCb}@vvGZhL1{n4IfTJ;``50QQY^{@f*N|DssV-)<FrJ*)8+(?WXug^t5PZVc2S!00&{crsg3|Fad%j*xYiV'
        'cDt|WNE23yiMa{mLqrB*;=X^37XzBXeP;pIYC5(f7Rmts(e5Ip4GGIGCty)w8_lPz$e5EHbEZ7WWRa}26T!ngh@h&kT7}u^34On~P-g~2b$?$GoFeWnDQZY~'
        'q2Lw9nTZqIS&@HYcUmb*$8jVs%@S4>Zlr3XBs($2dkg<tH>QKh9!se%iVC_C)-Hs5(=3X-hd}Z^vuufu$*{a3otL$W3c@PxcBL3o>Ds03twGzL6KbZ=S}y|!'
        'hmLp@NC-wCC8>smJUNukTueW)w^T@w>GHP=84GamHehVlms};>bKLz;;2!fQs|}~q!H}k|hq-EJ<&Mbbn6V$c0-}r`v3*`jhQYil@_@Afeeb1pq5%Gh+Kw5N'
        '`SJIL?0|xqqY^G8r#?pM2l~xGhB2%OUNtcKAhf>i(!DD}A}r7bguSidmT-rbCV}-zAOR6I*%!-Auz6_tc$Un#En9^9N%t&F1eZZP4wU9RKgr$=Z&FRbq5@QD'
        '$XVgBZ0JQ!oOgu`8Jk^Eb68lgjwCPZ6PqYOURu&Ic0K<{OH9|0=doZhzTZ)cYgJ7v3{Aq}hXL><$?HJi?=zwOS5IUgu3@eV1<t}{E0i|O<@5r<qCm5SRN`BM'
        'k^P7}6eatd-WkTN9>wc)${q>4w3hcM>x%rozZ;$f8gApx8Ch-O*zZ55pnwT&2S@jKy3PGyUx^TGwue>n57-#8Zg&#pJuH|Z(dCz=(B+lr=d^7|k-xPYa&CT@'
        'rZMDs>xNr`_3p7}Fi5D>X78#*9+07vZvf4WDhj?+m>|$;mEQtz4NLjJbFO_s7^^rF2vL{v7mGxwKk`AK*IW>23FY|qP_Sp~n>0<i;bIo}$O`BDDaIW<$eOaZ'
        'S<52`@O|v*(3corkBxw-#q#zGa#CP{RFFTg(Kj6A@Ovts?qu5@RjsMXlR;385xiCN<dYDP7)sr$XasX|!{`$#5v&Jg%ZgiA&)uFc_>2FmFEy!D8Q8WT8Ggt%'
        'j2oSBf=Y`$G<}pl|ClamRqwyBYGf9^Z<{&Tr&h!G5jiRL`B|Qh=>34FsW>U*%fJx~lc7nZLXpILYsjp~j+XRH8d#==(=i{Qdda6FKtP`{!J_vCX^Ph5yT;6P'
        'i_w!e$nghsugoR4Qg=9!0Z<UTtJx6v=z>fez*|u@TH!GP1H??%3_&2B`8GD-_B8Wn(8ksaNr}ud93||wxe2~<nF<FGCmFG6-!HW#6BPsuEGNlADZVE;pJPrr'
        '7LbwxCg$sV?BeJU(qbePYL{^zV9$tH1%}uen^G%{(5b%<3d!H0u{~3vs61c~AJ_fM(e-K{3q6bh$~}Rt$HElSvp2S)oDMr)zmxOyyTE=GCAqi-hC(g(+TE(o'
        'P*kS(a^s{S0YN{=J$LV`3dpw$oK~qLqUvEjp{ox|K9g$BDT%-Nq(D?5l9ZtIi6j{YCzDQX#iDIZcbQ~j{V2>I3Ou$}6(dK-62H<CPU0<%@Va7F)Rp<54;*CV'
        '{>+U4xF7>2RddP(QIo#{Fc0Rcr;jbVM2MhUkgEMA$=t^Tsm=5e3ymHu4CS1TuuhqsH?uj+qeT;Q5P_Djo1B^k+YjNONz)Ol?F5uwxdB!8qu{{1!?vWU@`AQV'
        '$`=UIrjsKb5_TuN+%h`=?x0}6A*n7M7Gp;$40u5-gN0od>Tw0mDy1-Pty_wO`tu`UVYtPh9d*+8H@IgnHxerpO;B^7=c>5<s6vxanzF%0Ei1w@;Q3%Z@zcn9'
        '*qHX`!7ibUiQUNwci-|8tdz;w=q(UlGdcMFECW?PSkI;n*O{@ymPCCCZ&TuDJeZ8AK)=l@bGjM3S=9s&Wn1`tBO5+xyxG^HZ<#`V<<~Cpp;Zn3h`~6hgc(L}'
        '=bNC~p(^H4Q2mvP9@;ZuS=+hQ<0Z26AUqTv4w`5srLc8vxPZJQN|B>cNuDnj1AD@7{4wBYLPMB&E?JWb=gr6wqIgCaB_LxTayi8_y~ib<623VhamfQjK>?j}'
        'S&_*|;K?1M{<h%&Kp6taK;<@B9Z(JjONg-@vXHFtK)SZ|m@kd;;p=vju@K?#;64^tBoZES2fv3TUWM^Bt6UBboqI&qQrP2=u%Ps?t3(k{Rf%`(CuoI!V;iXo'
        'k`G(5-v7Q+4`t1p<J6RG4#0r<7t7Q3eU?!i-!_hDXI@Joml3wXMF6g7n-d=fdkY2z9)3ZTWzTjii@wd7q19j%e48an%IL=MUEbeA(_`xN!*5NX0O?x_OuVNI'
        'Waa(y{Sf9A*&#+fEtP`Gf2sOU7qy(2bn?34fys89f)?m7`xiaV5KMu*<HVWT9N{D(5RqH($3xsHXOWYV2Q7z3v|PxD=CjnJgNEOvCf*ND-`+ic5UTN;#Q~?Z'
        'djx7&B`AaRw2WYRJ4dQk5b^8hMrI)V{H$~CzY@3nSz5}*!NF-scxAD!4~a<Syt#+FRz$pDL=@1-tE(opiK!UX)>Mc&J_7a=vYMlV>`ClI3$4=)_ct$3Vkkul'
        '-z?b@&(ttNNs!IE8k=;L=I^kzgD_MchkFDW!4&wG1?9;3%BluV)?un3%VN}1wBxunT*|XSnQzpYf-u>Wz`V$OPTc{8a5SzIIO6E=lP}<;_s7|iV>9R^fEuyD'
        'DPF!L^7$lg-B=|?muO}dyC9)?c+vp{qi(2LG;oh6xuol$LQ4XIDx^KFAi*>xjdxY0ZScC1*A3sMc!hee98{&VCy_(D&?iN0&@d+7;T;H?6q-R7j|I&MDuj(7'
        'T4MuVoRWq5BZV7*+NjR>>TP^`lbHxazJ0CSfP_z?!GRmE<V|?jJHaxTe58u)*<{gt^Dh<3j14On{rp+&Lr1{^(iq7r=m8rJquh*&TprBK=Q*pVM)B;MUf2u@'
        '=BnV`24pw>l4-pYYFbL!y)BwaI`BY5G30i_dW$lLXsY_72fnAplgvmIqI#YwD+Wf0hFf3qDkhA;9=U#%{J6pho|zsy4j_KT6E%zSb~et?lKtZsZ%f@wg$U$q'
        'obT1d0w3GRJ;u&lkFyo{+S>gQu|sN%3YeH3GCDW4!X;`F9Gi#<ZR}$pnh*u1MWTUli{Ebo8eK8*0H+q^+X)*=p@Xd9U{U7&R_+!fQz}z@UERPu@><Zxjjdn|'
        '(3U))pvfPdIN@p2SX2ZdLds;9o%o;nlemL*>HfQ*+&s2Wu{tX&iEG+jU@Xg*5j}qQTyYTMzHs?8i4?#E+`l)gt|Pl$&lo(MM@7LrF~xAbqSbNY$$GmjT6VQ|'
        '^%cRPZ5CW9w+~sE3wNm-Be*xnD4{?~HNgErO~SNZN<1!6w24`^suOMuGcfQR=g6^)x=jqJNZa_1LSB4B0(aD}gQ@N(V72PpDT;>^WJa?LJh$Kk6C{TLH1gP^'
        'Yj>>Z?WG5X0miV+*_zaWF!8e&6^erE8k$TAJ5n$(3UyvN=0^HE(Ls{_ML?OhllY2R#qE4Hx+6&jWlcwRiB|tT`3K~v-D6QCl>0p+1wp|#We?@Y!2f(dvpG$i'
        'o#B=<{lr!(CCFhgLjD62G{632s<1}o=V_+HruHeB8-K5Zgft+w=b2IBAk$BNN*vvFdokN%CeE(c8@%LsCy)IbVo2I5(bGsG8{)0+AgPy>c9o||oLcs3te&&z'
        'lTn>qrIi!2{<JvkZZe)fBF7=9A^nQXvp!tQ6LyOv09K&kB=NCjb*8SCc{LFgL?zsJS|3>Cp8)WpvzBj$4NZTuuZPm*z|i8ZAXrPD`5hJ2$`YYVy!;Tf2(cxR'
        'lHYS3CP5*jHtUZej2JWR+fsl$5!fs2$|qo~Rqd_>XMiGisVv75e?LqlPN$1Si7M?O$`hWMW20l=<1odmvrSQ|_t-;Wf>hT`HZ*sQN!b@a_(VoM86rS15;!({'
        'fJi>TM}MpNET4e;vUvZJWl#~c=!t-h4(~Y<o(xR0h&P$(A*y*)dy;f=wj-iqbaf;dSh3t>-ZJfE-}&EfFNsKE{G>9#oDPvg2=AVNA@0uogO#N5i!KlhyVj8e'
        'L1D#ZiJ+Y+VS6Wd%X2j5VE(~sk<UOWSHM?@_#xx<TZ~M)4IrV1m8()Ku{yA^&fcgy^7|q544HyL6z;c1Zv6<QyL#q;BLbKEao0rskL#L(L^lvILdaaO>G$f;'
        'Yfj)m8SwGy&$vWa;`OG#xzt)w`E_NzHRwq3Ru&-!D*~mU5NEa^3ajWj16aRFaDxCD!#p61rGEFm7k?4wXh~I+Lo?2E4k%f1mP`ntjnNQ4DsO0cu!4YI6?2Bk'
        'AmHm;>klDr5V=wgy+Mmg3uE0&0g<(wKV~{|RG+O^1C&wmp!Qz!NW&)IP*4i?_eVJJ3OJv35jUceDyTg%WTuvvX?`PvLl))8O)3|fNvOc}7=jF2wS@X@E;)YG'
        '6FVdsnCc?oZBRY1os*F*fPO4NV4f8e%ib5(+k<*w+Tuz~-TRH}$0Yu?wahucC|8=E5-vPT$Nl}Y9smAezJ?xp+V=~u0gjbjx=i_2vJzQUNI#YgPLNX7xu9%l'
        '0vJaeBqQ5`j7l+l|KzxgN85|SYS^LMM-)gSx2|`U03cXa;HRw8iI9x>1_~(ilnKR?lpU%cr=1W>biZ!Oo^9kZ<1skmgCLJ#YcJc2q?K14q~xrhcjWcG;8X4}'
        '^1%CQ7AWs9w>Q<S7O}t>!EYk#TtCA34gLVkP(MqaW^9BzT_2l1)kKIu2N~?uvk0V|D;cH>HJ`MskZh13^M^moES&vB!4&i1o}kXqZ8e8E<=;3nAJ|IaiyesI'
        '@fs$Zj7EF~xZu#O%KAsg(ZF#ekVaZOw6PRz5Uiz@<`!(Y5!O(DgT;kyV@Fi4y&J|CqI*)2>*<3GhgXP(q*=FJQSZY2J4N;vL<O;CA#V{u0sjll2#3{JRcpn;'
        '4gPk#MF{Q?n@fNb-|v<Dk&Uo!hf}NXbzqUKq3H~Vv@^JY7J?SWS;H}_5>JThOtV9JbOha%5$U7$h9JkY-te67ZMIvor<mewEurujhE#XRYZ0LX=^{@&P_b%_'
        '91=?2pU3iYM70rjQBM^!v-r2sz3m|^L%e0Uu%{hxVTELul22Tc!WKYjF5NDbD0dICwav0nNv{yng5#VyTJ>2HOm@FOh6Vb5kjv7xj>OVUb?khdfPFyOsbbxk'
        'pz|c%mr@ead&#X=ZB?c*Dd<mL!|qn8ODJp7)<;r9)=x@br#r=+u6gl+83Tb8<yHTQC<}9rfuypoAB<0wH+=>sD{T(urH<8PDdrpLSFi?Sm{&`tEQDmXwMVXW'
        'c0WXZppSp1VvPVE5??rTWXS~Ez+>>`t*Uw53A$jw1+2sPrH8&WLgw8RGQxNUn_r7PN|z|Qx7$vXoG()cc+z+fqmA+7T7d=E*<?-`VO}ywmTzZizSe>*#@(zK'
        '_K*UJu-)v1`q%R{k(jcMXmM&)k@E<;W26u6QI!}z=_dr>Z7L8PE*!ax?t}(L+R~61p)_r>$g@R<2*GN5X%bU#`EYQcA)hv_2T)csWOEUkobvjH!K&+nufjI!'
        'KMGr(f|0Q!MyKka1daiMGph6389y_kqD~NrEWdnEn3y=kX9SFk=V)R!bzIV%8C*dXdPEJxCqvT9%x?DkNf%_!gN(-Q0Anl#J(5AX$=|dWUfKD!je^}V!s(z`'
        'g_q~yq%!P51Q#JPNBpj^JTNmJ>HG(buUj0lTNYIq(h`cYo)kdg?&xU)ik7^%#lKYIYVB3BD=Lo3>h6uglQ^tng&~ix=mCVf8>wmwfbRQ{;gm&j!XQJaORzhK'
        'xEHzF&`gkSPF(WTL>Y!9?yP<<mDOzlcyH#MOR~vD4@@lbakWo~K#$6vPei8*1zPTOtR}iHI1*8Kur8BAdabNE=6qvqzbicsu+ZRIZ@Sc0XKXca01A)=oD|hd'
        'URR~g%=moaGayAbs;hEO9*9v&QeHjZ*W8I=`|dd@R^plf2J*dR7}N3}M)I=-$ZIF<F!qe45{I%NdkNI7DgqE<9W>cY%0wtbnj9#fav+je$)_3Rqyi~Ur!|GH'
        '9hasCb|`&PaZ!Z(cjH*tD+Hur{xS@C*1uChs?0;eApzAPlRul*Y-vZ3G0qEWydrTUYn>OoA08!c7_Gt<<7xhM52YSPR77w#TC}g^@_FI&D3b$)70veckgZ1-'
        '<3wkM*;HsN3DcU`wb-BOxK0;Mp+>DVdH)B=ui|*KBqvj3n0s8piU~G2$OSFLm_1N);Azv^3k_XJn9VV9Z%%AurL?}5Blu+x!XzS5h<6izeuJN1i3YI-2Q&P7'
        'qy99@$a;1s@R2r3`cJYk`G>hiGz$od96QEh*y-|=!8UfWJtXty2Efj|-?{hqeB<!z01ybv&@kYz8itc`A4M5TCWD<aqqcKsE$hA$0L76s<X*W1sqG3G*a_b`'
        'GKn1=+H*2c4JT{P$CSdBSUF4}P=qA2O%h@D4&&ETg~lGd%zgQeHm)cqq3#ZCcWG2O7?H%>CtFuM156r{10_K30cPG8OQ~~;QlVg?ubE@%oO(Aqq)S0Y_`V`p'
        '$lm{nLGlMpl@TD6AJuNWag%tckdK9tK$lC8Kun1;9Z!0L{eCuT3hB|prGwuxq}%~gmXCXD0~Hg%iwJ2=Yk7P^8+GntovV#KETYBAQnI~ZrJu+nP!{MPqn8Es'
        'PDkjUpQ!<3A08!1pboajN!#=2=cgFr-Dr<|YfLH{CILpq>$`i0m=)eJ(!FX_Doq{xgn6864kcp2h%69Mg@Sorhf|V4Ol?Jqn4)uOX<EW$!uUca#g=Z0ChT1i'
        'HrW;Mk+52O`S>Qp-y@IupINg$<Cflyd%7tjf-`|s$tZj0vn@)dXaibPx>x8U&dn0OnW}q?{8SA4@m)OL3_4tvRsB$`5jc+6D7dd)B&8x@I?ckuv>Erq!ked='
        'X>8Uc%>iwbE}woJSxt?KR>MeA5?jpK_Z7Chn+oc_G>8X{3=Xmy5pWToJp14X4(oq}v#?KT`!C?@7l)p4{)t)T{>i`p{O_Ot0}~^di~'
    ),
    'instances/I006/medium_03.json': (
        'c-ri}+mhx+a;1B(rzq>|wl+A<n7et7v28RCyCjwEZnBM}PBS*|zWwu`q!=qT+qyCV!~vm}D0XG#j~_sUhx_uimjCa6`1I)yfBpRPw}1Zj=WqY;-#-0s|L^`M'
        'U%vn8=WoCN?(;Wa{_KC~f8ozx{^hUV4AUR}`1<)zU;fwU|NOykfBN0Gf8mdpVHke>qtBoDgmD<xVVlNZ{`8+dfB*T%Z-4&bM?T}bAO8IL59trS{P6uZ|N8A;'
        'zWh1<^|!CZSM|UAmv8?3<ClN^^8G)3^XD&r{rvq;{#Snb-QV%Q#jlL(AOG_Y{_1~V<M009r(eG2FMslXe*MuOe){2Ge)RkP$1nf>`On|{^taF7eev({zv6qy'
        'MgIFY|MScD-~RX?{-;0x_%EM-_u>Ek<^TGlpT7C_FMs*r-{PUjk3RqHr!Rl;8&Chjn=kn7Pe1+3U;h^0=bL~0;m2=&dzRmP_s>84^!fX5etDDs<9FZm)93Gh'
        '{_)G_pFVy2<L6IbzW?**zkT+9eE;)b{^QdxzyA5ppI%@2(|14otN+12efEF({Ez?m<-0Hb_kQ~HZ(n}?=TD!%{qCPX{rJPbee&ym=fCm&58wZ<&p-a~r$7Ae'
        'F1|~y^^^bWcU<OgKm7FN=P&>I`P09C>p%SSr+@tN{g<D)#!o;0l>Gj`fBBj(`_p%y{r`XY;nTO@`KQ0$(jQ-6_UC{8>{t2mr=Q>crSJdg(`UcQ|KMJdi~sG@'
        '7r*R(@vXoA;m5zS4*bgh`uRJ5*q{FV+1DU9^5YMGm7Dsv&tLxOpSi7HKKTFn?cM$NZ+>}X-~4iqEX!g4-OvC0<tP7s-~IfJf3<J^_U+F<fBrGn-G46LKYaJi'
        'U%#-xhd=GZG%UaW^Kbv%|9t+_u`biP|LzCBeX4J&e~GL9=k8#&{_y?h-+iO)NPqhC4?lnVm*4$-9e&&2JhR`vj{m7G$FUB}w2Zqg>o`om|7-E>;;)U<aZENI'
        'yKUpRPvd{y#NU4W;eUSnKfnCt%g_JujjwZG)1SZle`7P)pI)2w|NO%*yWw}c{CE5Nx1AmT<-h;75q{kczkTud{fqtI|HS_9e`k2t-x<E<TL1Yk|M0st_dmYo'
        '7yphg@Kq0F_~Yfz{6GKl|L<LY@WbDCk9PK5{}(^{ukQMTt9SU=GO+7!|L?qOJA19#yPm^o;pOk!*YEo#cG(?$a68ynuJF@#*2f;>2cwF;H=3Oua_yvp@9%o}'
        '?|s*H((yWc?Bu=qu5aCjAKOI3SDx1&OjoXp>ca(h{lU1D`7HkXWB5P(a_4{e?zg1e{xt8NtN)Vzr-jS(r(@Zsd3*i0;ZMi@D|}#on#_j7e*Jr+&Fk^YZ;gK%'
        '=XIXPUq5l&=H>YHFK*K^{aV`0f116_vGunP@&9`K`WgOl>#w!T{HNW<;kS?9_W9Vh-#%lV*Y&s0pJrQZ{`E_4n}3hrzT`Ie1?<<G*;lW7e*2R9vaQql>+h|b'
        '|8)B8Z~kYEH~(qa`IKM3$~11<`rCiAZ5n<pr2OKGKf3+5NB#@85cOAl39swkltv%ie(x?$&RThw9xeAI=%@Y5dDs2An&IBW#j+ownclCxw*>m=7P~hcA8Ol2'
        'XJuFKP83Rx8`+=paPN6^MIu<v`@I6Psq20}zOL++`?Z4Oq*e8P-wi>25KGM!Cv$-mLnZmu`B?wMo^w&>(RH|R+j*=#EYJDcxMAhRtJ4~~=e6QWjvIDmePk`h'
        'XS??twDR8X*L{Jq>y(n?)fG6>Jxx9<58t>nKA+y5wM=pH-Sndmb}_A(df(1#WES{-+pa@<zH!gFZ<+9RD;O8;^>0gktH1O8TBdyC^zL@{cr|pKuz-F__WocM'
        'eLA}!f9~tKu6nS{bKi>DzgBsl-R?aH?HTd8f%C}j#Z@Xj7c6%jn!Wyg$a!SF?!KTuXcz3Gd(I>4{Ea$!eNFbePh8Kr@Mn7}&i_&ITiNmIW`3-dhx1!`efCT1'
        'P^<Gf*K)rl$4Seyf6L)NTQU5chxC6RlE>P4eY%o$6DR7e?B4wOd|>A*`ABue$p-W(_Ava}n&u<brQ@^m@T+=t<!$SLPBRF5hCb9X)e9X5F8us0r|!0f@OJy-'
        'WfAOQdYpTV$%d!$zU;mDRe^Y&bzG(MMtWWL{~IT7?*HbB8)vy9+{62_EBjUt;UVAL-@h4WuuSKm)zB}q-0`{OerR=l_9p9;^XaLbhy3ZeI%}({k5f)vW*3~l'
        'RvsVe-Er~`$NBo#^ND%Rg+om$@i(i&7oz*f)uLNGeKwMnbPifoeLA}!URkDm^7P4bSNLvOk5`rClMm7HSus4BTzdAiW>|jhbH3+(OYRRA=o9#NJ+AII(tXrR'
        '8dq5tAL&vY*sjc<J6>0ykIjkoLfbm)hwz}v>6ck1Jg3t9`5rvha^pFL`)xjU&V@adZ}zl$;rvScmU`jizVX@5g(l}|K24`tVBF~X{VQ<qTyfIg1<F}@c}|n{'
        'QP)}5tK<7%U&CsP&mYY|Zdq4WcHAfszp7o|or`~ECE@)2JnFpqOY_Ov{oLB-t61(jv=$xTbv)!;^HNXLrCQT<iWQu1Jftsa1?P2^yZ*IIal?x2hg$CEd^(@O'
        '%EmV;?Uz~8yb-GwXQ*rL@QJ#%a&S@0gnQ@eYqZ@jv)-pGxDK^U=dV4i&wgqBTbCb{HPlZja4w!bqc3^$x+<q0ya#8vSube?<4A4mar*qhKF_*e_tS&<gb%^_'
        '{~mpc-EzNe^MMQOFW8m&M#*z6EjO>AoOz2@N!>jZQ!jL%&jNLt_ssvjf=^f%?wy?%WR>*GN}j9LQXSg;z6#{4Sb1^dX*k0b^N!2m6WWLKt9NSUy3Q-pe0Hm?'
        '-tRi=T=Qb?sedhZpYAk6*J}IDc3$1x^;T8X`+c5uuJ~NIuXs82zV*0Kr+%=<=fd&2r_Ggq8t;0j^M0?uC*M7Pp~tHawll7XS9b6HR?7D-vtMSJ&Lb-(KHHV+'
        '*>dAKwdb++Fn(QiJc@F7P#+xmQOg{nOV7cx%(N}{y0Y5(`_}tq_xhU^m|xk4<3`CizZHXfThDXutrxQU6JB~A*?D-5Wy&`yo$q`Fesxyg+3w9JyWjOaefFDq'
        'U)FTLyZ4WV-iK`wzq0cB?1lT*+DVT$mp^cI{42}EN2+~(S(*21_wpHPKlksM18C>vb(QwZ?8ADE)9dc)^v)dzzBz7K4f&N-ixWQNJhFb>UWYa`H{9;!1)UC{'
        '<?=IcTSw4<|71(&ujS_TT_@;!NWGuE-`&sOOIB~DJl5{zZ)Eo~uTGC+x8Si>C(d96;~OXPHZ6BQ<*~k|SNQYyIT!u9*6XrL^r4US>CNtI+T&!s_{N3fEi&bk'
        '_3|g}@%_QC`;*RdE1NHBnXdb^e)ko4jy0FZT5deH%sDmX%zY@3_to{?_0~rZxo)qIsyKfe@S(~+x3v4Jwd7BD+PLsuAAP!&Z+1n$th)Z76|=7FB!srQIa8-K'
        '+%wG`wif%aZReAA9{y}+<2hx{nX;;QZrS;DH_w~6XI^Sc^`JehzhB_}Udku5>$Yvzr+g~WKgTNPBiX}nB&&q4@-*J2<>uFwqnET>?ziOmbdNm;?Y;b~&i5|x'
        'y7u_|s+@VLm*Qr2Wxi3x-0*wyNxP-qzuC|H3cp+{xNr5*XY!TT&CdI(Vtz{Yyzb+^dG;{g$ffh1?DR4rH*dr;^%t&~N1t71{c-=gx_D4l4BnpIH{c<@dDiRS'
        'Pc8d<TiJE!g#*NI!DFpjT*aE+M;9j2598N8&F9lH)kl5q(x*!Jbyo0tz7!X=g5ySYeD6x<Abh+ov(C>cufK2iuB$72sP2hZb~d7A4dJmZ%}FoWfAR`Hw<_ku'
        'U3$Nl;=t!S72liJ)jJ=jWdHVDd7YJaF5HZ7+&mwrmig?D_5CPk-o(v5`IZU4%I;hHG=DRDSYNV0Kl763dA05T-1~I3;NDflXS)|iy0q_n>ABzizUtEdc7D!@'
        '_5R0w11_|k%rtMp%Fc7@nhSs8JfQ46WXqkmUr`^~Q{!az`A6CLId*S8S#rK%HSp_->RVYc`Lk8Uld)Uy*mC@@F2y&jD&Ch>%PTlhhui(zYxj+>PLES^ob1=l'
        'HD9v2xwNM*?B4Hg;C`PrSIer!8M5<`D?RsnUiXmeT9JKND~3m51?L-0>gen83#!GBqMZ2)mMNcXX&#W(nYY`+aQ;hun0ua6psw7CsRyl+Jjb3|@7u?&TR4xR'
        '*Jb^>O~wt&6rXG7$<*?kdz|bzLz6gv$#Yw*q5e^JoZ)?5D1T=@X=iPpYUfSZ1=lTbj)`UJALa5Zup0W3-5<DZ9N6mTZ=5Dnx#e7Fl85}*Ia7A!`D<6=z+De}'
        'TBovF|8}eY{I%=x_A=)^)#WE+nc{N;{=n7>{@ii?GV9-x&tGeZ*Ec*PKA+BWvr6(S>o`M;zG`*VDVDoV`8Xe`uJ~-3;^brJ5i~IGIG2xl_vi2PVs5Uxt=jtc'
        'e1o-~=Uma<ei$DqJKwwT>)IbL+tIc0HXrLd-EqQ}^ksH$zVS5vWasl&fyY|?{3|Oj->}E`%dW_CtcJeEWBttSVSTHQ_m3<$pP`EPdqtnFoH=p1>Tau+uQD`U'
        'r#u92zi>=j)Af;+w~wxvM{x7|wSw`<EAWjI{h;hRLe#_jMK7JtZq>%ClJQAv8ozpoPvB$yz1z-no;HW589dfn#5b(>HFD48sn>Vf%3D{~P`v7MTb?%W*e-}0'
        '_ON`T86Veo&v&*=e6w=m^Vhiz^f@NA>77f?+wB?roQLrFo8+rpF^|AH&d_->7x0nnq=wyzeGR*pM_~`+$yimmid9?xcK$~1|2Ek#yV)1Qp4u<7^70%j7zfVP'
        '-@hksw;m_EuUbhy3HSJl_w%=HK9V(u6Iv#`z25$BU2}QtVf>uJ=Z0IIc%3!fU$FCV?>?{mtd?}W&)Kf52m4&wKF_Pq5qp{sWcKxJAFhwA^8D)N`3v>xV!9r-'
        '<b0#;{=yaU*{<X>RLZNr2ahc<&&d_9?7Z{H8j4p|43EMpKL_n$Jelfvj7{dxT`$?6bLY8r-@M1xDY@!>JCEmP<>6*0_7}42yX(@Wp6H8c_x1;^^V|yN6As1T'
        '&wV~lnf?7L_OCrGkL`1&EH_?vv#u@s+?Jbp^_Kg7Z$1Zy-1y|z<{MTFPH5%zopa&*b{@`eC%uBUeZ{*T=iU7yYx;gm=G9y7bMR80YW9A&J%bnY(Kp`b@HRa^'
        '^iuq)oVhK9p9{HoLDu(C4LVJ`lFwi@@HcwiUS0iL*F0<M{e@e2jF#!TxqMwt%&)GPe`KeBlS**!OZ}1R!Y9k=cUvVmgFQaav3vUqmFgBhelA#5eT@_2My~Uy'
        '>j&%NKlixtWL(rvr$61x8+qECWviBt)bpH@^Nm{O0(@1zacRAOPyeX%C;PmoOZ{`~B%tHO{Mj<~_uKaOKI>>M(`T&Di>XvEX_eGR{rv5|;^p|)wS;f<xKSXV'
        '!ODKl=etc7<BwE0AGp$eR1Tg~RJ~xmkJHLNYI2^YJ+)u<wD??a{cF81+2Wj<^NEEm&Ub!yz0l92O6O`-hqrg1leTq0ZO1EnSiS$g^3#fmSB1|Fw_@<vw)M`|'
        '^Y%LDrCKrd!lk(P)8;NUaKF|f52`&KkTt|}v!?5XhxmKH?_79Vy>IXBr)1~3HR(%i<;9Js%}uj9>#{x%_iOL>X>*oKKKHZxLRi`L!Uu7Ndwk>V%5%SpcxC1B'
        '3LY|#pt?Czb@_|h!>-$L?}y-`g}>hddDnIe&XDU|Xl5S4LwK8(yFPj>@49W?NK3jlYv}#f-Ve26aHO{9wshX+&AMZ&4QI%eUtO9%Tf22xEqSb+1({xO{(hVX'
        'Wtq<3_kr718!xE9{=#GDFIdOTo-v2l3dYUq^^>u_j~c>}?D72+YY`Xi^9XLP2QM`6xrIkz)%F*%>*=h{xM2_L?{}Y*67tDh{#V`C<%5(zyOPgf1@EJlbh!46'
        '_1t}mx*uaLK1I3m_Ok|T*~99=ejXLx*XTH5Is8e>oyR`SzrFKhdY<!;b=Bv1)`D*|pdYmNQEsaB8?o#AgN5taZ}z{kvkSCKb@VOe?RIayUzhK6b$uMm)c>tC'
        'pR`KO-;U>ekSJ>%S9yky>qGF^?7lAjIp1?#>$vx)TYUpMpZ`<SdaH-%L@ZOi(9%A#-XE<0{H;PKa<g9Y-Fe+<H&vT2qFoj@>^%J0dVl|3oX~RTSN5>Ht^vQG'
        '0{tlLmOiZ2aPHfO`=K}csn#{u!&=NI@99hCnwM%HOM!0YZ&+>~RCRtqmK(3@z7RL_8LS4Jzoj{kR&c*8J0Gb5zb`Aef0XO}UeUL@bnf9<41c?z9<+O(b2;;#'
        '3iLHClXq>+;rvCNM>pset9!rpc)nQ!c)L}eU)6gKX7?MhI(b34{0Z$Dypde~DmUXuweSk;q^i>{=<m0*k4|ssJk}TDME{K|&i&4RzNf#?d2ZSBD|;&5UPa%k'
        'CH-&rCGOX)#rNYZzKS)Ct8{;}?r&BmU*&1*>MR~|lRlsJ;W=XE_?z9MKe}iCcAaJwb?C?EFPuN_;Tit?)#=*oY~-QL^C)}X{=qJ@Rg%YAG3ReC{X(BV*!^Q$'
        '(zTsNr2H@*YgN_V-JhY}y1V53s?TYCaz1G%b=7aKLtCnkvd1gCvL9N7PoO=OU-wwwc<c2-i}m2w_F+$_J^!74j8^b^wqkJ6OLcrz%!jR)7t{>z%c@;h?{nnn'
        'b$8qAsun(fc7L-=eO*2(%BbJ>vUZ+o+vjiLddcov`;fV%ryopBu4j8{er5IJv6a@LmT6tRyZ>vq<aL$y7wpP7S&r|ewO9|@GwN=u3U9yJXUuM?yRF*1-LB8C'
        '>|UIq@H*xEbiKBDKwXF1ap02cL3?k0RmB`J%XHlac#KwXf4>$Ug|*u+E7Ld6S~&-+^J6@1@Whqp;1xOo>;0pSdl$2RtD7fsa~@mi9HQ#<3q4*{%8#v1r}+?l'
        'sMUGDxy}Wv?L2xKPWUuEPWF7GE?mW`ea_uC{_C{KndTr=*AMOb?gse$<;*R$g6}sw&R`$zJC~!Qufnguo)I^!$H{7W_4cs-Z}(^DKHJ&x$rJDQ9=}}69j~m0'
        '_nUn#-idkL)BM{@_7|-e&#`;&*Q&xdI{*1npFk_79<+wy<U@FF59wRgb?(1Af3`Z$-v;JsTEYG9$L^!v*J#NH(mEbno1giGgJUYuiP%ZFSuWo#s}1KLYQV4R'
        '<&BigW4w8uwH3_2D)U^hV(JAuyJEW8_oEhHm!3aozhCQov)uEKZpLGqe81V}Ox2~MuSLILmGhClcJ6S=IzB6}E_*lbZTH4!%Uy@ou4}Vf>N3kz|2Dw;s!R8D'
        '&pxtDefC=TW|lk8v4ZQewtb3n`2;rUYg*1cTzgo*J3F7SE<W%*dMmp!kF9Gyti88RIStY3a~>P=6@SQcw%okF2K3HPn-6PG?H|=OC+<>Th^O(}8_=^`ro6q<'
        '{!!t6jCNU_VkP1HLo0kUyOMuZ;B&rI@7(>b%Hf$;=kHxtzLBd>*ODIAZpoidBgz)pr@L?vQunbbKu2FYAL$|bGQ0QOFVG*@YO5EX)^{$Dhn&mz!wSZ)uJ8-8'
        'YWX>*yVP2>JgAcMt1I$nE0~XDx$}*u&By8U_}bRRG%!EqvHG%)c34W%#Wcg)v`qY*TIP6`<NI;54(R+Za9-T#{y8oAY~QT6vKDb*E2a*$I?us--mg8QuThSV'
        'YtP#Y_t}2mnQryRjb3+`Jm<0AIm?y$12>>AtJHteIzIW}_?%rA^H{%;CVi+Ls~>EpPI;Qo=hylbG~*k8g}%(5S}!!fue%4ovKsgdU)PMd*Dol09a^1!@M*Y8'
        '$8-9+>V5^e=EFAN&tUhy-vaa4o9DEa+%J3DJid4PF?Qa_LwIie-0yxtwfMJp{#6xowd@wW-KxSFdVTaMpYEw-{$yP~ki&cX3-)-Po3*&E9)gSZ`l!kIp|$%l'
        'KF#;C-uPTjJ$OZZbX{I|qMw`Hf=^bF=e#>^SPk{B6<n8PpBvt`FR|t3jdXv8d-_(@<vFK0M3r5qWS`%CkN!7TzEPn6bLZz|uYbFK@QVFA^m_2#`skiGX*J*~'
        '_xNlV$oGEQc~p44aN4wmO6pK6rXTu{d72%6uEKY^aDMFRzNR<xpRGka$C~c%U#j!6>(ZOD=g~jSAIT~|7oMhv{X6H=S$X`rD*77MBJZmuf3rTHF1!Dg_4Qod'
        'dcMbB#R~3gSf>7OOTInUP@m4uO0=G#6FE_TbhDp%Iq}&#PT2jQJHP!?gL>!eyxe;0qbqo-R&c-jAv)Yjburm_*R{+^uic-}p0Tc~<Hr`*PqAC#q;)<+L+9Y>'
        'b;`Tz?zY#J^}4KSpI)nKU1jeNT8r!1%Io9wbMWJQB+GOj*)yJV_eE@JeoFWEZZfayzCBg&bE@M%+hutBJv?N~)c?H)H?!LE94olqx6aSWjkkB+S4%vKo9m+{'
        '>u!6-{aRIdtQFIT?ejFt)U{>Tr53o4a`{nQ+PAvSK>nWnTZ_+F6@HAD`t{l4`-9drj?{g{+x9cJI`g_*_gnZJ?duvVb_;%WbDq<AL67D07uA=v%6T$YKhG`u'
        'xlqM?XRDw0Wu32b<@tLvFV`LxC%a!zU3mM)`wJiaQEhRu!1!zp;Yju|UV*(A7p)5iwqp86R)1fz3cbeD_`o;&^V>7}-Pz}OTHi;XTK0|aevB>k7iyUwYL#Et'
        '8sa0_2N@kD&0DnVuUlPz;nIFtfx2TWre9{A&v1*MxfRTVst&)Zi+6pg&scU{OrHbz@%*ayHEy2oYz3c3R$IKXOgM0MADfOp*EQd{7Jr7nYXnTweo%IAf3R)8'
        'uLAk8Rn#dB=*lbQ<rcNB>|^WdX@0p@a9`5u$C2*oFWjsn$gZdB_|;>5P0R6b&%S@HHeO%b`IS}0lgZB8wA#*vhv;FO;kUn=ANx@jLD}a~U2}-4=)+pmd2BiJ'
        'C9jxoWgm_k*7N6n9%VZBEqA~B>l8Zm^Eb-Dk*x2dhs`f*$tU3+U5xc}@B-eoo!zIi3vd-H7zZxAUZ`Tug<XKh+Liq>>p1^YeNL=~{*j$`F7$k|rFpn^9Z{#q'
        'KD(6{H*(?6z29AhzjvRjb!ITUH(qsqdo6zT7Xq`-n8#=5@%rrEK3$XkIob7tb~*xZ!FgmC@Kx+#b$5aOW|li{*adtfYq2kxi@#AaURRE9tvw!B85%klDxF7v'
        '^IW_W^VpL08in_9+S^C9^quXg@v3AWbt|}kbhDm47jM(<%_r;ipDa0lw({b$mCfI<%JcTe&WY=O1ts*Y?4%^wia7^+{aYs9UQS+jh5v^2_j^)-W|{a%-LK%D'
        'IN1Qd-KxrC3qODDZ03wLjq_i6U27WW&%Te|DFnV{zVl;!d#dZxJ!F3OJ-iY7<MqUbOnpf!DbKNX&)>FrP@N}Z_tw83&o>@&?psy$Z#lfa>gtqS`V_07k8^WA'
        'Y4!7hvg21)XT8uso@2N0k*xD%8k##?&OG`mbg6bh-?>R2n`U&2W#U&>UVp!Bzs;xh>8$epzIC2VL-<D9d7b6P32*juvx4~>)$wDWcE5e@LlwF<%Z=Cd^Y_Wu'
        'wa(vYQJ-S%;taLmDpmvT{qa7|S%kMf_o3%?EnU}oALmo|t8WKKy3{AXud6HYoF?aKmW;PsU(dD8eXvY@_5$nfk4{v1FCJ@E@hI9p_v_{7*yDK=P3p>P_l5Yl'
        'KX4U%!j^mj+vdsG=?LC?>p{zuUp)kWuJpRq&5Nmv2W9og=St`DSdsIdvh!na)>&H(>)A5J=dV)1U)pzWfUjZ?s|T%VoUpz5DGm5-+6Cu=o!((73BR&d`jVC#'
        '&$$`DvTEbxJ@ueHp083@zEO*w-3sQ(SpDz!qaOGL_cg5d+3TMNRN%a)T>f>1<G^+c&S0Hy*7-;+_6MzBxAWV}(|32>;-&osEBIWn`uiz2&*iD&Ia{^)Rd!s('
        'o{?Ww;g?&>dbY~(No%pc-|_Zx_R)!ae!GRwPz9g=v3a{SjptliFO<W(F0j8)UBAql&SS04djDzh>ajjWmU~@wo?F}cqk6B~_S{m-T@PB%+ppw}Snl)4ior#@'
        'j_*=_>|^KgwWM3Lv+>x+=9Bg?UQl+QvF=lJE$rOu?oS2zoV4dB)6#Q(Hy&%n>|d)quRF0XS;ahSD>Bb{8h_IM_!a+B7tgK9`Q283UUyo_*8AP(*-lz+o|_eO'
        'F5KL=%08d{YjN+#^3Cp9&vwhYvW|;(U(*`!E6aVqkL45Ilec&MV3YkpyP*GD*Brp?al`J-H@>$1y_r90nQ)ctyiKcoJ=d$#yocvzxAYfk*DYFY`9{}?WS_ra'
        '591Z|`nTkLWEY%A*72O${5H$sxjk(zKo$I}o9kb@w@$Gu`(>4$gKgss-LL*qeB&M+uGMhARyOY|mw!%n-IJBKkGfA$1AQyI_guKymnm0Y(#q?XT{>UVs;X10'
        '<0{4Y$+R?AD?8rak`CzRI>kEws_T!wikp3bKYx=tzMJ>2mDi`Uf_Z%{;oep7>uS-{UAm77<XxXNqR2{$llHJY$FApJSxLN+lHYIJx``@uK=00D>(cMrE%=6A'
        'i4)$;gR))^7NgT_@;UdpOZWKX+jT%?*?r0LZ~Pg)(+`PPmWgjxFMqPf=X>TL<nk-1bdL7TIRD3eY}%f8oLz@o*Ltpwhiv8XuiBnhZfEE1SJY+p_<XVf{a|+g'
        '_6GFqT?dq1zkimW+ZB3^ch7yWg8OB;^13SU$rEt~D~7*e#o*po+;0^=kWJ17uv@NMpuXE4cJ7z#lW+I-7YgTnl{{y;z<qRSpWW)`Up4H1Rk*)*E`Kv?y3hVJ'
        'JjWjYob7bvzr}f851HR>7w}d3x~j`(+j?K4?75aL#mNild`;(d)^vZ+GOa7Spr2Ajyt4E7SGD`MmpO;G8682Be3kC6Qp?=%r`3Z`yKXtWg7bwN_v-lUz4d<E'
        'd2FRRFMC+ruxH?P{W*UezdB8l+~T~6miW)zSFM4(-I`m^mZ=WyIDbpHO1-*?vjoUiNuRy@ZMM|!uGC-U3cs(q&i(50_U!ZMFZEHcUDwvOAH}7-&5s&UR?^q7'
        'hw)X0s`gQJ`?u2h&Q||E`shhf()+!E|J-qgCi@Gu_~xCCq~+4J-Q54}^Q^Dvcb~|wv#Rio>gM5ECOozrzL{Owhdqlh(~@6M_PGxQ&PnfiUEy;~`uqjURF~Pk'
        '`NpMsoEvmNmZ{$V__=Ql@i)HCiuPgry0&!$mZ?wo(H#33c}~~wm%z`lcAxVVzT)NhBiZ9|m3sAq_KbM-QLo5`{LR|F?mLCvE%r4Yn?D!Mqo`}1h+VmlIxbp8'
        'AGU2jnOuGLj`P>+mwQEju)Y3*bv)<8by+Td{&M>41>y`=Qk=X{9@6{HpSmw`LAs~Ypsh?kHr35fDbP>G8j2g1sXtiq`)x^goZUaR?K-sfIbv7nM66)m*Uj}p'
        ';XWtX^@Dx>Z`(dpc5l6Z-Faj!_Cs^&fEu`8dl=4eej!|&Zt-ScmjZp&vg5H<3_e-Q+!lLkpDvd^wCiy$orilqZL;io|3ac{@26aO4qCN*vnq6LU9a(OUZ1sy'
        'Z&-QzxAUO7zgdBLNy~KIoB6=m^`V#6DJ{*#yYzmoxqb8ypY0R*{PxtkyGcCf9=^(j3#{7sYz5!%&GG8v=TS3#=eBuY+5J>IUia~MRkBZSnZAg2*>$_mNiBI@'
        '+jDBHs{6GI>QKA4-(9kAyp`8KdaTb_f6i^=IfdgJR(T$q%Ri?jo?9;d^T&B^r~7+%Ux>naU)D-rGS_^%&fBba|60Mgnbm(DSth=jwb-ZYK4TBT>vGj)R@MF5'
        'l{^Z&H@_;751d`MXwSf}tTz10YT(yd{pW&pJhq1Z;ED6uJKsC|b??!6*)4co75<`DZT|ca|BYPx_jLUE<9y(I_@Z^qS<cRLv)uPvrj8&xuiie`1gu2&ls(_D'
        '-e0I(7jwm2t&-za$Df<bW9`HJ?koJhO6F}g$$z$!s=q7pI;)DmQA>Z&a`%5P#l5Yn{-8aBuVVG%-c_uta{5QL<n49w3cfA}s}_H@_a&cY`+M8t`;x;g&pFrm'
        'Yc<q^1?rxv<H^`9JPON%1E21{akI|aGWF@2toK`*yJVTJ`?Ps&)(T(cA^hi?`|S3x=WMy(@5k|toBe^U>AqxveY%!><m`{vCm!|l+Z*t6D|!BcRkeTX<pX!0'
        '&+6vVR_Z(5fIg-BZk2<_TIVBuB@elrxx<#bE~~U&u+HndvTtSe=aW_V$XWgM;HCTxyX@T0HD4oF+^`n=`}fofH}h1x&q>LBt6JtCWzQ$OPhg)HlN}ee+HfR0'
        '9a(B<E_{>umEFs~dPsbJNFLkuzx}#Z=ojkMvs<S7z1e@`G-ucP`*c<4_%7vL+gJK+-cavfdfi%dB337^a)mC{?yVO-=vQzepWiNs&*ju9+5J?lhC0-m=E=0A'
        'o3Nhed<?(J#p^4acYXRi>!Rl2R_f<=^L6`tx~{i+H^05Ed0rpSpRLD@TX4d&_|H~S{#;jlw%qu}70>yDc6pYY2W2JIzZb&YMe;>0cfD`L;0)ID$%go`&EO1e'
        '<0?1f&n@x#O3vG@U|i+z<c(M{_*Kd0?_>2xweYX3s(xtCuO8yBVzr&Wc6J$PxpA{xK7qC1gqDeq)cYDY^O5TEb+IdPGwb<P?(15$eLB0BpOYPr&E*5x=ZIMi'
        '`NkFXes#PrYh^vx;xF0^FQ}Hew9Vu>4e$y|p5NUhZg%Nh_zw<%XmbBrd2<l#7Q8O|{a%{4TSMo5fw<XY`$r|u4Sz^K<>UOiOMOi(cibpvo>yPb4e%Lq)q~yl'
        'qpte*X>p^vxoJ<E_jEo|n#m`jsD9{$G?iO$6}xg>^?c)L^MLHUK8~FP)Ac;(9=^&w{#Om~zDnk~Sws0%E+3oICQY9=7tcCxq&!|<OLI(au8*wXbMPL0nH5uq'
        'ew<%tnXY?}KC}v7#O}Xw^PJ@->lAC~-0yh%kSRWQyuBR!*?PTj-rTe%&%r8i(TCtU?<^&%Js0ePbHVPdQ!a$}oAw#ILN`$|PFU}JcDn_Cw(D_VYY3mTE3cc&'
        'pP^FTb?1F`-223Hzi^*k%XHmx@b-u3_pO+HbkF;(be`rtz8~H1t6tyf(*_dN?=xoS@novtPhN4q<>-K#<Ztx3v~BbG`*Uv6XWO32qsZ=Wc7Dg9Y(B&3jI0yu'
        '1#4(sbwA`Qc$;>8{(R3|ynE)tXYc=he7<D%_xo6W`$rkG57RwW$1~66$M``fuABRz_smHj?#1g0yx*I3soifgm!E3e^9UNymsuwMRTaL7<;)Ygw9jrGpS<N9'
        '%#}aeExZxy_+*QE_IrG6PBSVj>HQWs2k^1`s3kq!g*Ftm`N&=B4}77#tJ*mT+2e-Yd)@BOpNqHob)I17)kjusozi`_v*UHv^PKW{P?me%#MAW7h0o!&>(bXE'
        '`Oi1xvAK97@5V*#Vdp}wIj!ZyNqa_p)b%*!=m@OZ=bXL&YsJ)|<viyCb@bNPRoV4X$@|E<ze;U=y6k=S0^@Um^Fyu3ee_uW*oWM&U4IV#ow&E%(jV;pIhFe4'
        'H{fgfkUI3{cx6qW3znO2b|E3E>lZGC2dka)_)!IP(>~00-dyRr{I7<m)<-SPX|<=;gLYnBW(A)MC-PLShWo9zPgmfa<&PSDUw}{M(l1!<eyHV+&zJhfTR-=o'
        'I&ZOFALi_H)2h(3H+k-VojKSoenFl8{E+@pc3-u^=XhET_+;l3KIDF{@X5E{->>2QTG@Ec@Ob>$n!c{p$?LQ8`p%W=Q|wCo>TC5@*U5jZHhxZ@S6<HhE!mHv'
        'Oy3X7olic^$EKWl)^<z1-+hYe;saMVAEz8Y)qCc7m8^$tNf&eT{DphwdVI8}d|q94`U1OR|CY0!ty-MFE<SKM^SkTy_qO`;$@9^S+Wa@N*Mn#A3aspWqx+4N'
        '!=J3zpRg{U6RV%UVfW_k9S81l@}mu%-iIx~_p(4;c`jb=JwEE)pZ{sRT)P+Fs6C(T{u?KTsdDBKG{Eb#d(VA)Mtrt=@toTI+_K}qP3F&iF2Kz?>wEI{2F^h%'
        '2A|BOcebi{1@@JFoU`m)s>98!PCTdH^Y@;5&}uk;t)cVxv{3f2xl3JNR$V`|CH+F@A>Ul@TUEG9U(a95gR+Ok$<rin@6Frq!E@|h+^n4Q$R389m5h7a<DawD'
        'f8AU@R6XCgLP!5t-^=X&NY?pv1<z}{RL5uK)eH78o?F}TDtlj}U$?sWY&GzL?5X+2J$)R@^nUN*U0eNqtB0&-tMh*CVR55@xd7Sc)MW4f+6DJ}!<@Ji>uxJJ'
        'KHG=!oJxJRi{h);=})zoI>j>KIaY~ZpI!NWue;4M`AFs5Zx#F38sdGGJhvtLbGAzIjRNaI%M>T8IDhNqo7uzqgH~QW_|8z)v=4@5>X&stnU2?$z~5-^x+l&-'
        'uonA+rwL^0zu(8sJGNrZ{eBMid2RRf7pn6otO5rvoTqB#_35(DBdEgn()zj3>$0ZTRhje33!Ja<ko{}D-f!A}<01ON)BUfWR)<=V@AvdUqL1~vzLfu*i?3p}'
        ')kpT!I>jpQYt)-xm8{=y0FSN07s9H=V;`cMxcOYT!6%_5KGLQB&z0t}4ZL5w<y`1<mpbnKki4#5KbeQ{k#hNLm($0wXXH8d)HwOrd0uvJUn9G|yU$C#v>$4x'
        'pA_AXqUW)d^sO%Stu3eCKQV4t=U?^tDZT#fbK(1XuFc2hqfFf*=kR8qM_{eQE2}oo$?g-_0M1~!uluyQ(&sz&cRz}fbei{^`_^1vvh&<N&PTHTe#`4i-ZMAN'
        '%H}hi?mubu^Ed1koWIg@!Op8wZuaf5%KN{U*4@?dfgf9^*x3=x%I=q0CcesJ=MHDr@jb*hzOUz@MVzoMU8>cV=TxE7EZKMK#OG|qocjg#VeMX=-=5Lmw}yCM'
        'R?N9yuO6og{em_9euwh<`_^JzR@eN{hxmP2dHvsq_<h}@d$Oi+!nWtLmvjD>qodExC$uZ`XZvv6xM99k1Nha~<zQvk-9v6(UoJhYW#VsGCVpM*{?GN+`&G>0'
        'y=P9V-NHA!biP$~oY3mbWBdJ<i6hxFu6wg@Ue|}V&4a4_x>iZOkV`kw9-pulzIQHt%FVu}_Kba04u7&zp1EDnAME)?b#+;#=dabzld)&igPoT<)PO&C->s*`'
        '=Q8Jd*faQbH(b{qme*M&eVhXQ+rLg?|1kf_di$Z5=CQT+t#0=Bu6G|<RXAbyCwy98(r&@)?7cYfJ#o^?!+~$U-@5dJSJZ>nag~C7KC|P5e`md4Y1}Bsug~7='
        'D{dV(%M_oj;67c?>q=P9R$jkssJt$-7W<O-_yk(72XD~<*#+_0o*Flr+`r}2gO-V3_Ygg773aR?&L^$5^T_^qPQqii^t+p^2Mfgc?P2%Z_PXl65G~E4w;KAt'
        'eO*=8-?wM<HSBDnT`u2`di@HTtjkKq>#p!q&83&Tu1>LM^fk)dN0$2>yzmQje}?+&!4vU~DtPsFL4Uu=IYgZobXqFXP@J@C&tEH#H)7@C{Pp(f%JEmRXYimt'
        'xO%M;UeM`jmF3<?)#dFior6|YUia}l$I9Ek*7MkV*VWVfpeof7Jj8GF()D~|UT636pxWboJx$Nvwm+fe&Nr^e+pU=RT;2T80{wGt)@fR9e6srzXU}8pJY3Z3'
        '<WY3J^H4u-W;O85thPF(B_2f;&-p|?l4a_5m&5zA-1Skee6k83b?bTEy>;2s_;q#*E?P35q30W)K3%92Y103yoc^yBgU2?hXD<h@yF!m+y-q2QH`4ZVu0=Ot'
        '&DGtt_-vP)$2L$eoIdZkx;ffa@J8$_@hiLcIp4s~u`B!RkM#+(O8Q6Fz2EBU{q9R#4!%*~+_XO5ssWs#-nkE7MQpHM|91XHC2{f|A9c&!Pie-V&?@OK)PDY6'
        'p?k8&=Nq-)NPWI!+w;q=^JTJ3=YE;Krk06+m1`csg+>iU&hxUW&fll;&2G+PbM;f&o^w%hU((*&$9W&FQm?<+L*_1J@0S&L-9G=f<8@X{pS`8$Y#+u&t*_^g'
        ';jvc#dGyhh_6#1fRkDw)_m8TY%X8`ch0Ytv?kirVpId=^?|Xcwo6(n5=QCFOJg<A!v)xiJ*n8`;8~i9N6ApYSu40w!qwMoF3gmrRro6rT1ok?m79H+&vXoqY'
        'BUW}_GJD_I?&Y~z?z+1iU&J0KZ`L1KRdsih=h2CEO7GJ(fD>AIeaXk(uhof9R#y*N@9+2e_X6H^+xSMVxery$OSSU$uXX(D({uTgmHJ+mlW$lt^--BRAnW_L'
        'Djc|QA6F}{k8`Q6+{)|kTjlGy=Nq3InhW1?;FjhOK4e{4L-kSZenHuJeO6n2)X#+i{gGPYQCL;|1?&07Ejs#-<5%xYdMnw#*89JG&f_iX>U|ap_6)qvs_l38'
        '`JpBAH|$}3*pKIvb<GXWe(v{qZ6)Bb1?mTH?rWSyL4O)PS&N>oz<F(#@^c<L_o1H)H|vh=%KdvYFUXq9bM86!t^Pdr=D7gn=$>w#CsLOWmEDU!*P`>Xld>B7'
        'aDHXE`B(N--iT#72kl-wCwpFJ1^4$0?@L<2b!dV9z?KOov`qandwieHGWB8a$#ZhyD%t(6EmL3PA%1Sw5RQ~<Zuq77hE?7l>^@ZW*1vX3UDnLJRIB9NFOcVE'
        '7xaIvDqi1^DW9w*UfE^melFff*QcC_Us*AEj%A7)PxGTFyl-Wh>XaM&kh@-^fxO*nn}=)t9IR?CKubQ5Rs*lE7JS3*jT@EDFDp<_*EVi;g&x+b%5z$p(^{QA'
        'w050W13v0E`xUgUAGF-OpzQNCnt8uX>K4oKRV(~FvUgQOmZ@LX{l0SH3|35iRQS2j{h%IFhuQ~eb(Pc$c6!6TY~GiBtjzEI{apT6!!z)WTs(6t1h4ytU#|U!'
        'zy0CA{c`!?Ps1>b!@BIYZR0SS9pk?K@%KNQ=4G75;jm$yrfvV-&um?X<Jg8{oaSLZ=H&OLY2DXh@K2qFY1w}NYuhv|^ES=%eysa8EWiKRVf(fW%Q_x5FVm8I'
        '<Tx#UNwZ}h7F&+wGxuRR?AZ2gTV|W)E&07;KFqdpT-Rgu3nV|=H~-<Xt@Ao>^CsVA*`~?H+172cEqyGD?Z>zdwha58e5CEuYUAe5&E|31$1!<gwsXtlvJLaT'
        '49P7V$8MwfH=Jg_>M$oi+r~K_<g||FPa*l)G_1Bv<GilZJf_#%mz@W`**YD|oP14x@Pm!RJg@%yo257IUw<9ec|QDB_TN90(MEq1{F*;F|F-ET?*8Ite>eNE'
        'Z%1+i>#|J#=>5&C+q#a)NBV2^KlQ&dj?0{WNq<`N>|cG{)_vO7^uG6T8`oprN56-4Ka!8!4wlj~_)X5sHYTsm*PgGuW%L&}_$Mc~z_;|3FtT*V^!NOAF6(xz'
        '{`>3f8z%X^b)Lp!I)>eM$|k?Z?H{Wzvw7U6<Y#vHrTklL^U4!T7N$QY-<0g2W7%wyjlip(mf1I_zle189gDAraq(~Hzdxog=$J?UnZMO}S&|pzUwiQPxeva*'
        '{3mm=5q6uo_hH))|C@8VqWyV#T<|9|_->w(?>YIS;#t|WF58iYj?rI%ujJ8R!?359+x+$pUk`+(VLH;6xBGYS0O4!euec;X^LvOuwV40I?;*W~apo7zZ^Ktw'
        '`VQt}_vo-}zK+t3ux|clrk%UkJyNXcxAYe``qml_-;hK4O-BC}*15mGIaw*AO}tLN=IVP{;;G-QuakYAjFp?dpWPSo?oWI4r*bS)8jO}>@|C>s=%#H-BfvQO'
        'm+&XLPX2Ayba%~u9p7}XODEsOm$LtD9;h#D|BK1>{HKGz^3l%=f4^h8^9GN<%VNH5i3rIf^ZWLXT!>Oc-Q?a6k9-ksSM#-!uIa^(Ab(h^KbmDq-|M~{%Rc+z'
        '<SR;!5)Y)uu`GNcj+EqE`uSlt@4gXyryX(!`|kf(29ClhUG08LE2o#gdH+6Ja?DKrRs0JM{xk>qHUF@g*uKra{?Y^1|8Uq3f7%QC#1~-lk$%GN>oWOA?;hjQ'
        'Bf(D|UzM}RDL?h5^!NBPe=x_u_Dt99I{FeDIl5*Ku7ez1{xJMD{1oLxOg__(U4J{oc7Km^`tlBcX4Bwd;_xuyJ1x21v=5{I={~Oh)GduUzPtSoV_`1So<>c-'
        ')OwJcj2`0Cr@0x&m&b2khx?qyfYqP%=1b_9Ej@!g4_N%g?7q+aJfCHI`Ns2~`13a70_oimyL|^uo-3r^h2=i_8(2Lo85c;d=MUQRqtWB3KNfi^9I+%w9*)-~'
        '-9jGQhRNRrL1|0!fYDDFKknHG{(zDL!#6Xj5s}Jck4<UR^zXKL*f>0w@l}z&^MOF*@!fMAPyZyr^DpBE!%iF+G_b6k+#Xu|lu5(BFV<n@=w4^Cxb*#O=0~~*'
        'mu1^E5Ac8Z1wE<Uh`8xzdKT&*=l|UNzQ;7I`1A6#(eK+&?BUR)Dx$hy%-=*B!2K+oe5oHi8Q<;6&parSSNW0Q`(aL_k?-`~<Hs_R7AA|<&jY^-tIvNlCEvsY'
        '__BGNHs30-FJ({q8R^M@pP-{=cZWw)KMOZ<u{0QY_TvYJFCX6uyR0Bz&;A8RUfwDRz26W=u16P>^ylz!y85QtJb3$Qo~Dw#FHdUybn^Idq}TIY!_Q?844#h6'
        '>6`P&?g7>2cp`H2`leZVV}2SezM#_(y?Q+Ktkxs0N8vQ1A3Rw2CSXG@Yx;HwdcHD!nfY-zjA;Sk`Nl+wy-wVHS_t@~_wVj;-%p$LeDy_S{-XU9iTq;I<aJ=_'
        '`D^fPyi3;ZYskNh|BHE$U(-CmpN#+0pPL^WY4+fWu%F6goc>(5IZZ-6M0tVWC$H}w$<jDt=8ey@RUVih6lAXc$T%F*1A*P@htf)XoYU3k@68{gpNC#I`TtAq'
        '-2Zp;y%10Bkibq-;YARkc;BWp-W;1}Fdps?@^*PaymWsq9tp^&(?V^EtikINKZepE<%@?5&Udpv&@==uT*$YZ=K$N9CSv|dcn$u7{9O#`J|@rbJNCaad-0kU'
        'KnoGp7s|wg9MjBoWjT9><Kfv~(2-U^9)vdjc-nlyq)~CE`1S|mQQzh?&Tes3cvRtoB^mbB<Bxw@76Ruax8RS=W8dL5hlen!A3S9G+8Q}M$26GwiX}pM%$X>~'
        'r#C4FnW-P2!;n7c$yX!KjTCm;(zDJVzvp3oV)$Cy*R<gB6bu}J3d0k?H1v73;zy7F;?9|nMjYQGe%krU^}Czo4Ux=G6DhjK;q)x`h0c@qr{k|@l7!KN0vm_4'
        'a7i};=a%O;ewz4M;rmFELJz3E8T^@fij;mPi5siZKbG?{#U=dzd|xemrq>>6=!n4PPn#;~ko0@vk?bRz*}qL1rFrB2p?)mS6x~vec}462Wo1)K?mCgx6FAvs'
        '=}PiMnatG7?Z8Nq-y_g^nDz}D$xiy2<Y1o1d3^NTAw3j)X>wlskv8oq!a&5EJ<0SJ?D54+a!CTNM{f_f<E{u0m-IE}4`3WNNt;L>Je%~A*mL;weDVt1Z|@+1'
        'O6z4`s~%K#PIFJAr9Sd=((5$dn`cInn)?nQGhF=8o72VO8^t%RuU+2^inUQv`lIySz|mn+_a2nzJkHhRWcJv==}W2VX_BRD#TPU62=9>fomRKLdRDUjJ;Iu-'
        'u@QL1SB#%ImeyRpmOTY0x@=Nd8JR%@UH_(@_NH&oGa!#{{=eHa$hzf(B(VF#S$w@ra<F+w+9(|TYI+EHNb!iZa_miMfL}@Xy*Bm}nhU45;7fAwywOt+3i9-F'
        '8+nuewr3;?F&wi;vxE0=m{i5KMI}CyGjGc%n3MlnK&*b)nABr~NAT5O#Y~Q##{PjcVUKLoFPbJ0o~jKC>jM19B<jrmOCIF?;GU=Sa->uK9}nZ6&zUS~f7_ru'
        '3sqP8YX?QSuXF!Sa|(=k`1VYBT=vb2@O4f>O+V}XKmNM?u-_~V#h%&vmmo>=4UrzCE0NTbLjO*__|l}&|77w+6HwP9$0Eh17q&a4il6FBdXV~d_59ku$--(o'
        '(g)_5lcxgyab7dd3LSa6>EX{0a8Fkx+^!TyzJX?TSek@;#9$ft+w~inQ%sNuJ^+z;b+t>e=BKA0^`3nA|C`g7FoBZ#skcPxpRNYaa;W=!eNBg~uhCB?w(&~#'
        'k;cW5s6GPOSn_NBfgE`hEuM?XdFNll<J;o<(ND^BQTp}=YbOmzSCAjAepq?%^=#!J;tE_#l}6U<zqJe2=_}^|wL3;BqA9s4{(y$oS*kS8fhi+>x0%UqG};ng'
        'k}rh0DGiuFwf>lPPNsR3yxg;BZrzvdy2{J;EYZ)VnPPD;!FVY+{NDYA@+{Ls%j2#e|GwBs-P4VFM5n~h2u^jmIX|yFL-u?3+%Me%8(1eveiX*CJr3gR0h;N1'
        'cusHJOD!@jPeXlon4AU_nZ5x)Er+z)ryt?(&f`rWRq2-FeNz1GlP5o;fR;3gcGiV2mlR4PE%&u-{&LtkX~g%O&)3~Za{|mTU9>AW&CHYYYE4472mO)G%A2q0'
        'Yvlmt<)Iyu<dVw><VA(Pqz`Q3QTYP_E%$wyLJ})EK3x=6X!@K7uyD>t&+rDp-+XtI=6j;KzIk^mJsi*B{Hg3|G6M1qfa7PNAE35R(%~Xc^U{MpoTOnhu*5>1'
        '<8N4zPJh#L6eqq#q)cPodD219OAp;~-J+Xw?5x5;u(>Fa*~tET>E(Py^P>H}eJ>B`>+uYeVuoUDInu95X6J>xpLNSC>6a?hSXm$eG|y7J&tINb9GpF#3kX^k'
        'oe;X4aX6<d(}PJgL^j$QyR<wB&i*PqA(<zMnO@LuerRpnL>kt;Xfm)UKh1VebJFb8S2#JNpY?u@q(!!$?Bp;0TG^Zu^yi6U6YQQuE{#W?HvnwWg54I$Ku6Lj'
        'e{P-=?t|PO)uL}7(!z8v8}-COX!J^an`GVc-l;}>w@;GUdDQfic=H9}mzAu7e%eIou>jSjX_23t{vSVi=_5%($mz)G@3C4QG@UvBf!9vN+cd!@C5+$V?A_Bv'
        '#z_MHIn%Wrq`2kFds5}cT|k9trb0dF5$6b;Aw^_-%YvFMQ3|9zci+PijHt<MOZOKLjW1jZfB)!ojnTy3=V%ijY0&Y5=~d$Z@d&cI(8Kls<{`jqW@(N2UHRJF'
        '3B;oSUn{@jInL~n)*q_WRQ_Bxnr-WDZ+>m?lGoS7YJ(Icp5Xh}r&x@dBn8a<+fj-6+x5pO;m?0S89mYbGuh}v0A?Wc{shu&g>uC>KzW6NyZXVi5gI%Y+rG(0'
        'FxHa4146O1qx{P(fDDtgvc0N1K>I);(|VD_g8rNzOoTCE6YLa(zC{j_zI7D9{P54)Iii+b!Qo@@*G*0fOJSDMfi41D-76V6)%?lBcOYM%Qh?D<q!sAeSIn69'
        'ln!=}=XZdiCf}a`<x$Veb0CdH3ecTc<g3hg>MpUH@{3NJA9<RLZ1Ge)IDiBQ6hmC}gO`reCaJo?cQCJS{CTBeZ}fo47WS0NcU=13W{zX9BtL3Q`jW&UFE<Fp'
        'i}Y4!!Zyj9Cl_g<1?=W;05*U}hE3XYp49qTPHW2#3+cm897$f+fMJ=m5$Q)B9LOMl=_}>U4Rpl3T1+9RVf55;0kdQM%dzBtY#jFVv!_LH7~hCHBp0A4=}Y?e'
        'povD~e3nj)Z;TxZj?ra3CONVOb`-V2C>=4_HuN7nw0nG;cFiibs04j~r6;6kv}3eZfKQeq-5#D!kX#Ny-AIx7jc^`4oMRZJPW0fkdOjQ2h^%HhoohgT8%VSO'
        '+r-$QtIUhE5dBq8UIVZzZILXDT*-@8&ul!`7ud&_7B#8O{!&x&2vB9fiqSAnlc{6zcfD~$&cHh<@@6mmj}M--spr+_8a?sYF6o+`JkEP^x_U@YVPP-s{c!Yq'
        'pGelz7akkI!`{Y8BKw#$YNaLSad?okjDwT*?+o2RqYbS9|LN-I`zk#>BF64@Jp7(P77?9{gVZx>k#tA;eQiKK#El`{2$YF_i=JDrK>q3V$bgsQMHbkEmjzPp'
        'zjkbN5_OLNG%p<EHVhKOcA}xj)D@I04eGw{HkvX1cf7txYaez8<?KF7;~PeruO9lA9!`g8mJ)55>6Ll$1Og=G6xc7k1>bfl+)7d4p=0o+Hn0cN6|vJt+i0i*'
        '<fIubv>6I|C<-YVZ<_-V@dFu(%ORlm!WILY3MN)skodZVW8ulqHVgY|nu5?26u-1RH_?FGAk}za9i;*#jUQ+o`-Wc>`i+7k&R&JWJfrbsiki<)%XEqP1|NyH'
        '2W7p<Ay3W*1nuj75N0EtQ7^u|U;=;>MuUGlkJED$c`2Qc_D^sHw-ruXdUH_9j0}I$E}}16KXE-TuqikJX%yRuJ1e>8s<n^TuC%;85PPk^3+e#Hj}<eHT14|W'
        '26#HY|7Ph1(&}WDfRRZBu)+@Uqh}i;xl0cx4@bV$0Ut*FCOZ(V*A#x9E6}uq+LN#Q-&%E#(A7Q;`c#5qdKN|3&U2s5_hfQ55o^iP{op<1*rM+R1&>tB-)Y*z'
        'fy?SY@IB%u)Q~<CBmapW)jFkdiY7~N@d#M5E&<;lrP2W2S#0SsxqBc!*dF^ZE09bh*Eb{Jw4jm076}+<lRwH$h>gDFCN?>=#}rubDCA)c#*CMg!ndP_q@ts^'
        'NK=O`Qb-#2B;9lR!2GQ8b9aU}=dVd1sGU}yFEW3k>DlB@!UI*%bVgxB)4`<=4Z+#d>rI~5L8yt7WD&BRm%1YnYUh8_O?QCl9=;1!lC=~=^G6J#K(kLOa?kk2'
        '1p?_x&XUH&173n3puXJa!-SaR4~0%M4Z1_ABL;1jOoR=R769yF5*Z%2*I8-y!-|+;bgkS=dJCQv5VSpTcp9o4axZjkT%yA>9|B4GpLoIoA7kD19>8`cpz;xH'
        'Q5#17zsnrFpFx{ftOqEj{scCms_b4h`7Vj4F6Y4x{07~9ClQe3ffN0BWn*#+a2hA_6c4#dLi88oY2Oy@)oBuh7a}MGF<&aPFk`%knLMuVu%?$)X!o$&K%rnU'
        '%4(Tt8++sik(CpaZjr}PF98TFtMHfoiu@ZHv9^?_5&q=_*L6<IjuEcr9(66myL2IWpn)FmZ}><74i9<|*@F~Bq)1DI5op^31X)%3T7jAYI5_r%cm=3RpPlaN'
        'nj#0(*1iN6KzfZg(c{?Z_DT29?~Kp^r+JDdX?nD-Fu(j@^$od=((v~bdXAECPWkF!%rq<gS7wMJ>5BEc;s}DRz6(lW6TILJyhZ5H?CzCnX{PUzKL5>6mq?OV'
        '=&xy$cHpZ6mT#nz!lu~*VA_FT#$75EuzIR?;98Lyc=G1IIF7GY#~V(`K(81+zcfzhDR|1a(gr=!upYIrpD{3)eUqex5#NNC*9@6;5qb;laz8?mOT0;iqgUzC'
        'lA?GO3>tW5CUhJo{jimO*Um*D-OfUb8CW6le^T%sQ1xj=0afZ#@eGo~(3cr0S9%M+&&YKN8S|{74p3xICq1q3Rhkxs6wvh0VBC*`N^3~rg3>;x84kA&t<<*)'
        'N7V8rpPHcK(f5_OF~GS10fBIGNdJ>wkyjL+ajnAq1$+&Ree|?&l^7NcQ+5wMcscMqP=;!V2$m{<Li;m7j_~C^h?ar`6dt?BMljiQn;=IzUb*I;!k_G~fnK>M'
        'Eq?!kLDP9#MmRB(#OF2m!V_UYSyCIz*^|0ylg2Nr&ZD<)S+BSB*GL2Dx<-N^N*AyXn&=!g`g>mXMI45BxohO`t>f>U{6NCx4!f8no*SHn>EuW9LCe+aPa!n>'
        'i8}MLNl=Bg1IO4`k3Z)zrS7gPa)$s1{Mgxrv<x)s=c8x&CR|j1vXq}kq+lkzSTChuIzz-=MSitR=mbdh!3WZ%Oolb_$@EUr`~`j|ATt29Y9S1Q5MgK<lsySq'
        '-0#`f4q5pwJtj{j{Ohyxb+s;3Of%g||KM~FgQfaTJ}e|T={e#52ib~c;Aw-j&{ojTC1gC4=IUf2Koo>UkzYYu^Yw#XBHcLjs{%)fjBY!GQp!>$sBb|_PdCo6'
        'M*|bm@+yLWg942f6b!c%PI+OQ3kTC8lpTV(hi)?U*{?ULxY0M`NGSGIZE{5VVGWK4Lt|5J-Wc@|xT92&e#9TsLU9&Il|&(`k!W1`iTI}D?MoAG>^jXtN$`Zg'
        '%en*Z7lgDlC4y4HliWd@<qX-VQ5GbcBB59VdqR6aIU`MI%0c8{fTro5q%(E!<|u7bcGpOo>p;8%&qOpQp7KnHvnX)LOVfAfJBk`~f_9$X`82Y-JXzn-w3(<t'
        'sKflMhXb~1$Cw<;ci8$y`2()*k?Td`()JUu;2PESBArA31OEj&t`uX7vT{Op77U2=9YB>M`7z?o8}bbVwP=~bYBnLb`<@%d-~yO5O=ke+6-bt5K>DD`80JuJ'
        't&0$eNr6d(eP7OOBB2lY9n<GHpn%IJnJA4oJ>OuX><yA~PZT|g6Uw5;lR)&)EeNF#1`0~TeG6)mq+tPypj<MrZK=>;+3v57zqIXxM!Q7`aL6n2*WyusWs8`c'
        'gDdy#$Ip&>Sa3|3VgwCvWr525jPs377P4~Iqz{@!;#uhu5NUc`OvE>sHYA`TpM_ww`H6iH=%f-}s1UfhnXR6N4$m6=00Oe`a3pjLzv+=yu`ji8P*9k<bEHW#'
        '3cqMZX^a{Kj+amw7tTO>eFGv}0mEi!P(u*ymR*?){#Lm~KP4AANhmfzy`XWW5KW|qE3e((qO=I%0799B4wXW*aFVw`2WZqvbJ~}d7p1_X6ttpjWC77pg`~eJ'
        'Bs8%cf(brIN)Co*+yE?NDHc6x+WF9x>_ezP3$N&aP&=#86;UVqj^41QIOD=Thv;CcVi{nzBJmxCZpi|JPagdpt)}4S5(3C;(?=4|3(d4|1d|jEY>F@nmw8K-'
        'DzJ@VS$YhPLVuRmgSL|Tc@qIMta!w%o&oH;03UH$MN{t>XOSk*Y$ZbRaRRQ*;O-*=KN#K8g92?dnAZdQA&p-UihQwi#w_-Rwl_v<gUU*1@4oQCHu;%gYX@Ce'
        'kCc;dxJeoZ)H)tyS4f6~+&9Ip|2D|)ybH|lAGV<d0J|E~jwD$|v`s+k(gb>=YeQ=ddEC6oYF??mQQZPBq=#0>_*aTM0FqHO889t22;&~+WcPra?F2?tUFo5<'
        '2ckly?19mQyb6cJU*KWeE@)6ZdMHlo1`{PsIH<Nswh*Q-T3#ZMfYrMSEgYzRLf=7<la9~`18+xvxa#hKE<FvApzVub1Bmno`Y+M)nj{H>oaY;FqxqZG<9nPG'
        'a}Yy>7zI<Ad}M(%m-bs>EBF=<+U_Jwm}w1UV?v-e2{Ye!4HAhxxU!3+e4Z$R83f&0kQO?w9s}5r>m<m4Cop8mq&|vLAnOf0b@LS~mAZd#Dp@2Oha7a&2Z;Vi'
        'O*KIy0??Q9mA*=bNt4z?uVHN<``DK^eEflI_()|a)I>AMHHHp{^v~#A4+vZ+RfHwXDn@{VYA%(e6C0)_+SY!Yi%Z0^gh|GT&RCiLwBt~O5ZVtVaCjaCVC7+I'
        '6TS|F;~+~-9<C<oG7nL4(8J-GOS6bCgOdlXq*;*LnFf{Z(dbM2n}{<!uG9Qj4p9W}Py~YNFJ;3V{DBeXgiV5#c%phh71`j23cZQgHIbje3X#fmn_s83A2EV0'
        '5$_?3Eg;|`n)m$57Eqm_KFJwESfCdH-FH>BHZ2d&5ErSs{f4PJLyEP|>LxOvY1_%+Y3NHy1jBjcy8;r*I-v=JOm9L8m3H!0RIJAlV((4TFV9f?xE+InGYi6p'
        'dT-#6Bqd2V<h+K6ZAG!LtRi<j4q8`pkW>X!hz6l2XEYZylKQIy!1Z-KNaE@7FhUf)u0u{wx~XH3j&Rr!ymSi6cc`6(WV%H`;HNS4?nN}SzKUlH);?$5EPc@h'
        'FN7)NLsEm$6TzB=S0&;~Uvyq;AeZrVG%Hcz;N7ulSFxSI8e_+Fhmu}sM=N;yf@lFD(V%*6f8(CyPSN5?yE^by=u`NE5$4K<Cj&I!6|)Xi;j-WSrV$pUSt(FF'
        'w+5?4*+U2wkQM^Lq~#^uOHXXrR`3~Cf%!a(hvIvv=63+kCFQ2GK1msJgx+tZ88jZk6`}piQVzDYB#JY{v<2Xez$w|_#8DTbQ-AM*>5?!6Ro1t%1PA;=g1io<'
        'rz-Xx{wA$re?t;EqM)<TNJ=7tqZX~o1M3sXotKbIvfx)aUck9I!)H)J>5=1Q10)LcqpT_7D;j<>l4B4E(DUl)C4k_srZ8U^1^~MQ3<whzZ9j6W^%$fQoPrz~'
        'aF*x*{G^}<LyEPE1TqXK0-Rwd57GyN)r|d(@BKjw9~%FZY~k@UN^m2hfUeDlfI0xXRLztzviZYbVdkxIvI!G@!`1^H&yeC17OmHT$QEgbw23E}2pj#zbrXmW'
        'oM8@A41h2xkFg2yWMf9PBf@cPW1@5JUsrNxIzXTrbi5QRrk}v!%4?@M5FCsK<rbzvqVB+z1>Pro9ic`dsDwW_k)92kw0qza&j^L^zYvHFMmVg?m4jDATu{Mw'
        'y8JY>g#rWyf!~IopHdW|C4&-+qzr~ydh6VqKa)j_$l?WIMFy0wZ0Z9qp|B8H=(tL+?j-{P&NDF?peu%WFepoda1M_dEf$Vq^Kpnf7Kt4&*@&7p-N?SbiA4Sq'
        'Miu+|HjT9q0{&HaBs7^<B4Wy}C0rVmJ$B!GNCVTiK6<@ni*r|!sbFXMeS4ZHd?Wl*BDSLwo~5e>gOSn=+a`hCX<cxDdJPR7OOzH{kPf||Se4$m5;K-TrJMNm'
        '0BA=wqJ0m<%D#w?&_yWm1dVAd={XHGC@3sEe+Kv&DJg}0;m0Poj5Z+6UUrPH!WMCpJKH!xyeNYzGVPl>Twzm3b?*x>t>_LEB($A2qO1^{F@^B^#>HYA6o&BR'
        'WrsuJk4%KovsdU7)aV&qn;`DKKIj+FhEd%B9KMBwZX%Bs(zGvqJZu14#Z?9t9(G!<Tv(im2KtTEC>!nIH$b-+Oa`yr1ls^j^s{)~XeBAdbmh&El5TH0?hE!P'
        'Fs4Sa0YEP??u62LUnI}nIQ$@|`U5qsE}?plbeH`gNzuf0r)P!g028w9jiCvwX^c)Lv225zL7oLpL0dsPDbcYeIIG_j*8y|_1K&i9JmA3rM<W=tQWI^S`EZ&|'
        'vbWGZlg;`XL?k&0Q3U1Pgzp8po0!}!ICo$-$a$E))jc@FwEsQ0$lfA_gpCNnL7YM``15mzKKCpFlw(BCg23(wT9}9jJexy|u?9GzWO%55NDKEAAtRg|Aaw&Q'
        'M=iqEFg0BGHU5$AN;K=FX0S7)JLrpjc|o&_8sPCnaPQ!_GpS%W&O#=$E&>iv-5{|I^581^=rPJ}j@|tb@EkIDunH%DML}+f=ONs}$xDR{el<ToZHmnx+jR$o'
        'LH#ZGEaBNJ5!ef!a0m|uMj(`<4HRu$B-_PE0$KsUx|D8^h7Avx$d$!tklr6f1r_$DHbXE3{9yrl3+t0a>z9&TI`#_*-0^yD>)XQN0BFRWHbwaec%e=Ub2C$p'
        'W;lsLGLMfHBMrC(z8XOEr5iMcUE>j!JIkyumiUegYTu-r3Pa034ga`plvo=+zVK}Z{Qack5c)YdF98-y60n3uedRRS7Ii3uuRDfalK87ZRi04EEs|Eeu!FeX'
        'q8fFNwR9n|NukOVJa`}}^(eJdC#OFfu!{BnY^X<OvBmMwc0k08CZZ^v0e3tAV8$RUvkib|V^Ndrr!N+KaQmgzB7PsRJwspT2d3u(lk(G-my2iQ!osNz;_eEc'
        '`jFPny3peEs6y*b+)PMwX=3iAi_05UIMN;rn|#yDuAGT(69C+pnk|C~ll{|*nWZrb9R|Jl9OzK0)!Kn!{V;`}qLsdd#nTaT5s_lV(&TYd*G^K^?)K94_`(&n'
        'FFqkO4R#1P(#xatMq{($Xf*1LBZ`NF?w>0BC*QCBcA!A}Vv?m9CVfN5Q&&+Xfk0tlO6@)^vZ7}gs}N8ru{RNv!3CuwIqZjN(*#KZM;lr+F<zoqhiV)}yg2m%'
        '-U1Y?;aQm$p+q9e8{jT6mprghhU{-Jiv>#}k0-a9M%X?nW*6r+{JCur16{Bipz;Gb^Cl86`uGRd5u{Ix&}cX8$FQW6OonSfGM$mdi*fbN&G|#a(qvV)8C=k4'
        '9|ky_hK`L-1Ue-eq=1n@!i0zcISNX-Z1W*J1gJDcso_`S7^3ov{5MTIX6&52%)!G|OwW)&LpekSzRl^A4j*ufBpkI`dL}?O^z@09G>Y`q9|z5P2yn+D)i=pE'
        '5eN4`SrGK0$r8dheR{)>^3xSl8X9!z*Bo&`g7iVnBDaSD4=RTZ&6N;vSXm2_*>zFZWRhJNcIXpFbyN-$IZW_4@x&uM8azQb^#UV>N20uj3dqKk{B8|(<;x9s'
        'mL|vn6u?%-zD4LTgt3>+{-$K}3GV<X^SGUerffbio(-&ESHbxKw-(U}E=A(Y0s-X(jU9+A#H$!VKiCREM&2xIHvHWo+XzDnyc=3F5)p+ngZ47h%-Pen5jYM4'
        'M5=*JEZsnNNxP7OQ=6n=V3=O2e?LlQLE)l*g4hWoR5?w6D&QrCGmX%TVVS`vWA*N`;1NiLYyWu2i7~|KL$w34EJ^CL25g5E&r$&|uY8Pl)4EHaZA2fj;=~ML'
        ';SI;*1#?<>kW2!m<Hrt|Kv612#Zx$K5d>7`1s`^YJnHGYXwLBo3NrnGf=><_a%Gy>Kz<_n!@dGVDh)iEL}@C6UOQMZ(_qrGzz!eB1AgfcuRfAK3@m~bB#(tJ'
        'vLWEZ3_HbF4zP)dgn6d+*KG;O3p~S%jahg}N6fZ}kpR-s7<s42=|_HXlokV~wF7qf;yDZkMCDAfIjUbBh$Uyyf>1|nZi19xq0><~dc?UFRzDp@X%0;!RA^i&'
        'Y9y=Y<~$Q1tKwm&A2|hw*y9bqs}9bv8S$A!u_16lZ1Mrz_K+j}2)P<Qzssg-PPo`Kz6LrolX`YTd%;d{kU&h^cqcoDgCtx)N>TW^TTt9YEbQS8%Y3>Xi}(!S'
        'gG(!vyLh9w$Bo?RC3u#X=I!IlHyqq-P}XlyD{#*W`)A>tTe$uOJzP8_U(oh(L_sDsB@|rj35G57r78R{(W`-bFwfF~7)gZz#Xw6{#NxRM(s5s4yF}q5WM3>i'
        'tbs(5<u&Dk7Ih!QE72bcR{wFh`H7%nTXcuycdW8i(#a)2MtW_l{2H!wkbC^Fm<0RA?H?D?0efm8R>HL*iVaX3gp)m!9EH(0QwD^}g=sGxRP`>TYW0k9fV)a2'
        'Af5maD}#4tDTw7q0O1g1Z?;*>9CGy_UWTenl!80vatq;h)FzzacV;xJCUM6ydr3osI(mpXbr2ztwtyRL(gDJgGE~8XN$1F3ogQp1us#!b3p{`vhAMT{)qtdg'
        'uS&=CjhJiS!d`I{n`YF-RN5%BMLHhs!W|RsiP1PBw%_0^?Vv}}?O1|5vMeF85`z`?H!PuvsR^_8Pxt+0(>$mn5Va=<>=GeU8PZWf4_oxH(mjXq)kvRkkfa>8'
        '*bJaPfm^QXZX8@}RC+RYgz_3-dk@D!iS|2|AQMq+kVF`VF_LmlAoVok_ZEz0;a&>=gZdzhv5?yc833;e;8R*5!s#W7f+#P;8<P}ND1_1R4PHbY9GnqS24VZd'
        'a`5vTuQq|FjwOU&es3VB!~EuZ_~Y6`94ZlZB60KT=a>ggCX6%j2%<dwJ4rm5MzXUMgr7DrNPx2^{OqJO9l~51l3>bR!-i!7(n4*u3~J)=G9(+LeX7(#NKP2H'
        'Q)Ns0En0vE&qIh)KoIz@`Eer_!xIdqmsJ)tAyHey2IFwS7EZMC;r#|GI^#Jpsg8a_<%RXHv`ta?V{(ATQ9g0O0v}2l$|N!EU}g#M*hH`qfO8Co-eroMb=C$b'
        '&8|6==F;Gy?tqZHhMTA;6=5o_SdtOIr2L{w4xuHCL>FbQzZmfoS|FiR?le}weD;)JW3j2}D3KT}VuG|oL18!(euv^DzC}NtL15%e;*bPM9&RUlU(XK4I)NY!'
        't8@qeZ^>>MFtMkQ5BSW%Ylv>dsse5=F{oun3FdTX(d)o(pzoWW(I9z{-9Y8VZHnp;)f(hN;9niqgWXpQ_*lh(CzMurPQm67razBA43zO87G8*_LL*rV(|l5B'
        '?O2gH&7f8&1r9-cHVP#S{{~TM#uzLBP-fa~Len&iZ&}Pc!f|1Y^OTQRyyC{c19qVdTf-PkJZC9?X;3dQi9lY^7%s5<tyMieq8Co)41%5hj85Oagidu+CScI{'
        'V6jksjwzP65y65R3DPbV@DZ$QPh*!!B2GBQjNwJIsLf6oVgWNDtrRuZ{xXN6J-Lc#cLZ1hb|ZCDW-A#M^EhS<QCHoR?BQs#3sp0auvpnJFGM)az$57Qw7#W='
        '2U9%IlKQU+m2sxExV|dfO$Y{S3`UwMR)<-H%rv1PwTv^`0-5WA%OUDE@D@4YE!?DFwcx7x#s(!yz?aL02o?qgav+SR8WwX%l=+c#9MdBB+00m>nK>;8oj1kh'
        'G24o@I}GA6dW4BpOtuj2A@m$rFJs6@M`hqJY;M6COvcuL=V16XQws}*bYN+81n+GdRVh4i=200VCl?hrX$<U8Y;XlQq<zMv);ErTVFR`XCh5n8NCCsE=!h=W'
        's+Q(+M14RqY|3?#CZQwP8bX)#NHsG)XbIaD0qY>(U}Ad&1iCAT&KMl5qM<LPJBT@w3nI2@)_Dk|oe2GX^Gz~8kSSMCJc8vW8aq7ICoE#OH#KRvX+dkp3{HAN'
        'VJ;MS&XFb$BcDSzW{nS)4k(;T8nJ6=281-a4M0R#bnT-K!`tR?{lGFv$l(^o90#fECMFy}P9ZH{i4dbUg#v#WLPb2ksoNq)fGZ##Rt!xt3s<Q@ylBUeeh#k|'
        '`=YJPu&La`BytrKE8irT_RwqI-`K-ibO4c0u9C51KLhXtCy=2^>9WN+9?D!eJ_^nXIg~;KVS-LLqpyHHJ5*t@&4kH;<_v=psloQ`*93^BtvGQWF*F6U!A-tp'
        'DB_L{o32qzWzZjN!L+AXk<*C=ba+8-vses47lQ1CCj%wkuJgzshDR65q>DR;PBx5c4|T?x!mfV@B17^m^UvS|K!9IV%)KJ23<VPABsxVjl6Gw10MZ2Y1p)L('
        'FhQ3T(hPiSMrKBPM4iDgHl);nS|a(Rmq!rM3A>AWW-!PURvPTe>5cSy3>Hq{j+>5u#I$*X#*?0-V^C`RdCV{I$tpTeMCXyJ?#fjK^%-9iCDl}CLePY6d!j`o'
        ')i*>h+6$oKoAQhddNQ3O@!Ul?g4-w@(kL8-BaUB_f7xXiq}D`J4;X>4ZWT=+qHBD<k>YPcJBL0Qrn?Zu7ZJeI8z$&avo_(eK{|p<4BRXY5LAt%-{g+FOpPSP'
        '1GX2o?HJsv`8EFJ5EJ<wLv6p>9+TQk-Z<?yn9`o+2>mV0-l3(fZz$q~L<~V9H5$bQA4)S~qg9K2Kg-sbr4-|`gxnXt@jGd+uuZ_v{Oo5AnCZ$R>j4-Ad7E@&'
        '1+&K^cXS8@<PRr33&n;EDL|WmO{GT<I<dQU!q9WU=^0YPaDYP`C&&S&UA+)MvLO?194JEc4!T|B4k#alJ5CUS>B$z+F$?sP$JbD=Sr`(4ih&7(0*Pr3^Z;7o'
        'xHk*nNVgUKKK&cP<VPgEWbH%De2{8$i!&C!?Wndz>k)qXH2V(WJjVX#kucR$1!UVEwH0~Aw5eav5sgF0f1?=uacm7-6rfOeWi<KmX7>twl4kkAIOZ`Zfro@C'
        '3rAs0KhUg;Pr|T<dnA1!e<4B)_SeVgkR>FOGTUVy@$Uh|+67-9V{kzbOi{ea=3>U|5QW?{={%k=#z2nCmD7$fV%%5bVV$JW%u!*;PDUlhS*Yr~B<2ZhS_4J*'
        '8ABeNP15oe4K#CHnIds$Ivh*@yp(M+HJ1mKW_};kZ^<lX@FaR$=$F!0&bC{Fodmclc0A$e27(=oA{pOugc*6znnWZ@IXQ&}eqE&ZhMJSqU<@xs`NW9^4wG*O'
        '8IZ`H3uXKebXKu7gdM<ylOrTHl4;Tz4Lj07JU1bIKvf@r{1mij4KXO=7-P18c<vo9u`PJ>sx&DAnFUot`C(pN(4>MZz+fmn?npOwzN_@LHiqCpnne_u+V~)P'
        '1}33}I}UPk!D+%L+d`^qG8&C^o`HUhc1h1kn!!xJWN3#zPYPJvYG)|zDv-zZ5Of$gK#qmzmC*;Kzm*<`wB)d@0eV_Tsln~l7F$89Wkt-PP+(q(rK8G#M`^oR'
        '5Vj-`vs*zmuu~8Ka)4TiKje&pL=a-!YFA3-Js9c|+?k`cQDtx1?PqZJf;l6rPgu`EK7d9f=?DU<1x^TJkxd2n0U>%F9ZY2<kD{mrrk@Xy8!(^5s90j;yA1kS'
        'aTozxITjK4&M~b5@dA?oM4b_%b5_v3NqOhdQrQseo6If8RAzh)pTM`#bif4u_>9ql>Ltx<EJMOM93yFYbs?tqr?ucGx~dCS__iQB7TwLjI}P*PL(e-(wXh+<'
        '4|Z3mV@4IUz@PF^C(QFO{)v$aGJhtT5^#_`UWN6z5JOm7_>kZ&pxY;$AYSL56kHR=Ao%qSVoD2xfA<S=WQZY(1u<uQjkuMr-Vxfr7|OvIH<3M#zbG6KQz&RY'
        ';qw<Bvg;cfbx`i<e5Hg7ZkQ5|*(a0CMG9dsi6PQ%;efKZ@JWd&Eu#rAgws=q)q)-?@iI&np({;d8$iB*@FE17>457fIl}P)TCJGRO^k~Lf!l(IBa3JtVV`IL'
        'OKbx}oS26J)%B3tZk}K23Kp*L0a3U|qXeU&wCPPBE@+@kycBTQViYxA%Xn@m3=bZL_>sI=_#Iek?J;81ciEtkFPiLOx-H!T?9LA4i8S@4FY~flAUc3m%Mi^2'
        'guo7vu|<@3bayA}R}}JEBt*9j3)xNUObb4=?>A<Jis1`>^)Oz1BkwY({)i_HCL8M}#R!<w5`Jn7IFjin_??o8ZIUvDizUezGWS6Y$|$<0u=!p^&lV$wpszs;'
        'fi3w49HGR=2Sj{s2F7dAU_qFkmcq=1pJ+Qx;pLw$251LMaBw!UQiL#qwm!~0f$d<bk85!EN1;wmaWWngGYnQ8Hyy@Hf#i6>C4_p0W*yVZa74O1YjivrwS?#R'
        'q@AOKw;l6tMwu(R$4bVb)Wj1djLnhUP%n$)R(u$Gqj<mRW@REc=sgZ=gHA=lrvSzDq=nJJ<W0`WV-73qH09gFwr!7@-!cy3*vFUI@*Yq?x<e>ruxw?XmFUty'
        '@}_XmmW-Be9x{UErP-0=n(0j|w+Ovex;5kaQZKF;_De4m!6&jBW^C=!bY@oWOF8TdQ!)-P1ctC|o2c2sx|tdQS8$<@$17)81TDyI74ufq*Q^CVSCKcO{b5Wl'
        '#@aGVhB2U&t#C4D>61<|4Hsb{Q0J&=7=%81mF>GuGTu<}5Ny>LI0_XqqewqRDjvkKu)~>VHB2Hq#&gKGxx8}{LQW;fH1ivDdkp3tRz>jKB~meK8mcBk>&2ML'
        'AUx2~*aW8ytbvXviG^(Q>1D`^d_f?>mw!Kq1R2XJL*=6fgc01JolwpIPFI7bAXyRGnEgd#T}*ifOH4PRn>!9~8X>ft86nJu-K77x?=cs4mx1gt$esBFF=ZxY'
        'L%{9YsZyA_B%@!~n6wzlitr@DQ3w<nk(u~J;Q|TdgSJBRS!f509LGU_Th*l$yG@3mAv+WjMcB7*jKUIxBQzzi0o#WVczDXtesB)JQ(a;=_XOIH{joUDj6ovY'
        'c1Ux>q33^44k>SF%Lok>8iDyL8je*s@%S&mwDntODz0Ecq!KWcpn&SIvX=ohWxjB(_do{-w=fT-gMihbAL70k7;ddDUu$H;^UF9vt)17H*fGzLqSQK=E>9Gq'
        'VksWZ+A$s;D#0c()1y5}ez-8nD48(hC#pxwP)sJmI(Ls)D>f_$fB|Y^x}{9?Vyx>F!f2ER=~kxm^$T6#&7G6fF44JDQyz;f%Y*bvUroF<0=!^=@JI*|HPI0o'
        '6?}^KV}Bzkd?|nlA*K_=0L!Daop%KfAg1}lBEOb4Heg-271B`>?a~CLi*gVanFJgJF0|^wEYs&jNTGMh=o-NR7phu{5wbgxyMxY<mJf%{`i9Buha=qSZI>}j'
        '+Zv4m3w%fD2aARA90s9CZsgwZf+rg@BAHTALlcgUQf42Z@!xURL!PP{-ywR+^Au)&lMn)sXNSIYmToN+)DSc+@GGT7Pq!r`mWTRl5N4@`V`jXV?pw@!v}iZ4'
        'vyyv)GK=*zvKg@s!~1Lu{gfQnSdJ}YbXAddY2z4k>;*c`BC}gifn#{dzwA1_I=~y|Xe{G8zcGD;M?1#Yr$Z5AP{#l)2OXlzKw&7np*9qQ)-4#R9O(E$q<0Xc'
        '&fxMLyD~56ani_`VVCMiY-F2L)GU)u2-{*NCdaFcPv^YFS775P8pNL&FOpD<ET#i}kpoTv%O64)!u1W6E94i$<0vh?!wrW6jOMEj^8v)bng_zLXdXemHyFd4'
        'PHJS?0*jI?s&oCggoYeB-6p^`gOu^I##Vv55nm3fXITAM2c++A#77Z>K!n3etM#48q-iuOYH^5O01*MYr9)V}M-;?(>zTb7MGudih78nIIblMQxeSbCTE&PB'
        'qy~dvYTr>@dFI#T01W!YIh2V?F+@TFCWRYgqIO0Z9)cX85}++lj5uVDF?c96cd!`K`MTt+=r5VjBs^Uv&xN_*VM;E=tC}7>0J^X)SUvO=@a&U0lWZC+LI6ev'
        'nK)>O_cqWC{*KrwS@h;Cm{f<V)PfX`#iSo>LiR=k0aJsAB4s&z6F&=vZP3AJ@ND6G<1=BqmckRN5^`Q(Wnou^)M?toD?&b#c|`Q60$Y)^J5IXTL6gZab{Ot!'
        '+{z+_K1Jk!GJXhEvy@?!DF-HHC?OO)Ae9Iozu+jnk-oqkgL5j;jT1Rk%HtZkZxL)BaNCeW9XcO%h>6xg7}#X+J+8d02wK?tC<Z%BjDwL7#nGyR;qf*GjDQuH'
        'M(7!IcMc2oO=glGB#|D#!i_bBr;#9sBm?@QJk1eZ%s_T(!>CR8ZHh7A1M2!w8z4dV0fDwvP2p&`FtEr%zm(=vAWBqm^pj<{1E@V7heHtLR42vE7g~t`mxr*&'
        'd{^POI0O5s51{W4++P{HJc}To(dm#Y5Zs7Dj1CoK{1Nu0d`+-*0OhdZoyBGAfb4+V)Gl_i%uHYrMyZp+95`@o480CZY3bwoj~Sf;@UZSG?*%nxGIs#n()60c'
        'hl#;Gv+Cb~bpgyqh7(HohLi-Tf-})5@PWS|A|^XU^2IQxWkNl3Y(yJ}G8swM8X8jJvH2kh<O=j7fH-I|)AxpOhLk1E!i4LJ$Uz90Q-~h|6DJo+BSg$q11Jc0'
        'QRzzJ7K>XhoF=&k9D-pVEno;T($6C}Rs{P?YAut!nLtlNb~)10;x+r4mY;=gQzrTaN=tTtEJs|g83+Xh9yN>zuxYB`<pEtn{1K^X2k`fp6uk@X#WIHk8){vV'
        '6?i=T<pb5}+*7#Mt3W2NBgEkDAeZLNPm5aj#u%iSe6gC+7cqZ{QE1Yp#+`wYxJ$UFh$4wHU}km__@t^~m_@dRr-k5GxSn8=3~^&pf8iBfAOnHKEkDxXZH!sS'
        'hq`*MI6ns01M_G}spcVU?Sc&Pc2q<BYVdfaSiv4~U|2iPM$*hcqUp0Q%I5^<^z31eIRdLpYu-6{p}tWli`k(^lOQk!XHtA3UeF3%XO*Vl%EO#g5)dK4p`V#w'
        'rU1)-;falyJsjnZL-e+|HEb4hP!_3ALzFoO30wGRI3hr0h;he@j=Tg;LDH>oKaG|V>ChHrU2&$ta+HD{t88gzFk28e5wZ%=5-(V&glIzgVWa>k^61j|>mJ3<'
        'i#Zt7M@)HJb!s#w`WxoTo{~uwK%X$?kz${&L}Qd-`11omN?y)r_yPY25flKm?7#R_5*H)~MWYlW0%E{j8ZX0{5b)$!#EltOJ1?=rV_PPmqSV3r#DgU#lUm}g'
        '3_wMPuQpj+g3*FoSm{UuYh`rMMEXZ060@?X?GOrjE;*|C(FDdu<s_(<#TWw=_Xng}wYh-Qv|&mv^9mp|VG1xH8IyXEQ3jaM|3WJhKarTHja3OITSD9cm}7P?'
        '2)KIl(R?QheNBOvdDHa!U&B3>@l2Udg9<kS6C9UR*j~;Oi_8}}VhZh!B_N|04wY2SF-u~kd=hC5@aGgWP^L}l=<zjA1CcDgv*HJeM#DnFY$CyqIRMn(G2253'
        'L9xk46n5*Nwq2<8{PjUlJ|>}24##T*?4Z~;r`F6u8sMy^uW#ZsJ7U(<p^l)u&ncAtLGqP}^GBFW;3p#8;RTt5|7Z@!1l6t%@#VvOYgbz#w7hFf;hcpT{EK0J'
        'RC9wE#Nzfu_DPm@=zLyeO3Y9~gd#qOaOu(Vp`lM>dkp7XLf?eJj!b2b=I}tz9jrv6Gy=KtH3drcCBZ7@z-@@eq)71n9a9ar#neS67>GvKL%8@8$SN}u*NDVv'
        '0AI1)!d(;|l6)Y1l$cdBh<yRHvf0AQeq5*NEn|xv07p?`K-fQq5n#-RnB^4=WGYw%Zqh?oIZV)yP`wJ(GwcDkC7i5>MF=%(c-1aY_tsTf$7={T!6%kg@?8(X'
        ';}ZC)uO#8<(U}`!xZPq(g#dS<If47{A)yNPQ8*dUY!@>45`-(%Fc|5HRu)SL&)mY_O^liOsb~2RriMj?Uo^nc`9WISb-p5W0gRXsS4-n^Vou5!4&VE#qwk>H'
        'zk~>bTI&E~y-amSwSQcO=p_1jpLApvK<sNM^|l@2O$r<vmcYao$t_~`2vA{|3+cg3mmVhdDqet~pHobGJ{V1IA{_F>Vv6A_yL6-Jp1}9QuX)#m7q`4A^eWOT'
        'Fa&S(NU7{6VLT#WN18Tjhkgrk;cE}cASCE-3}m57K=rQ{h`z~#J~9i}#!EDh3y>w}V^?4ZVFrZM5c@7-Y#A9`P}8N87WU&y3>gp`&G4fc7^XvQD*kgM$}vGy'
        'r{XY}5A5)umX>FXs0rbASSqHbTcr1M=+PpoOP64#j6_sT4<tSRkMIG+8fB0$L?tyNtYLb+4B_?41sNtTjcJ>M!C@noq`okLDkecOFyzDTX^<*EDiMrNKv%{4'
        '5c@*-mOz%H__i?Z4$3&@j`OC>5Zq||w?hCacqQzw{pJ2OiTSwa15<Q4=)uWT_OFLj8t02y_%bUHRLrPlpu0@`*v3$s?KlO<*mcJ9Z1_TiV}wAN)FD%pyz{o`'
        '(u*XXV@c3M?h3Ta!gxgEA>1#LD5_<p=Xq`&Q1YtNG=h)FG{7;)m9vOPSbp0PD_a;pVV1N~@*Rt)CCO0m>l@I{96Bi^s&qK)+b*4L|I=6NcVj%<sva}Q<|eEP'
        'O$I=1$et}QrbS3GVTHJ2nF4)8LOL2fFlAcpX_x&)*94yD5SKZWunI6UrxmhDmKB40cbq9au*(o3Ha9IxAkB5qX-y+J1I(R4hIarg!Z4;MXv+DSpp8Ivpe$E-'
        'mwpWm-eb_0H>}}c%`BrqEMvw{Rm6lfrhKPIH3ab)1r`V0n?a$T=5Fz*WeV?(y(z9ijC#-r3=fJ$633$$zM+Mr>3m360(u+Xl#o;{r605FnEe`M&LDGk2x5Tz'
        'SR*dl#lih#3e?Ips-t)u7;)qKU#t(j-UEoG2Lu6G;!Ws<>C#TAGJ%W-UMo#|23##Vk8vU}P88;wSU=B<`XDd!6lD{GscCx|X5*_a9w$s>AJ7@S`89lnprU{j'
        'iArJ$(LJLxVhX${8Zh=Jv=7Rx<cLGAMd2p%>u5>FQ4Q%uhd<%!ADydp5>xdUAh4lPn;0=9(_heft}z%(w1l+eH}YHNx#$>lhG7QRV%CXeP(K*ihXKeWl8hZ8'
        '9#lXECo48c+Xn-TH5$OXN>P9>S(K!hV*iP~3DcxVo5Ws@xr0Xp>EjTD1_v`rl?}TnQ9_Z?u`4|V9@PAV!F7S^(s7z(5K^Rid?DPj#U*m3aeu((TqGzWyrew?'
        'L3~w#{IZ3}9gDw3UIUXt@IFV$x=AnvZ)CY3*_F9oVSZ^$C8Y8ekq(oXVS%pn{3K<X=oEQmgSfD(Zy-%f4^^z{H|6t;`vkQoc&7~g#z=-y0h<h!49fN~L|CCV'
        'm24c&5iu^Lz(N9_W94~HAtryX5y>?D0ev=+E|GE2i1z12jixi8K(ra}2T+;@D$cub!5gLLPnE@(hZx`O8IDZi3gfLKhN25Mg!;^4+RhlGNR_<@n+8IOr7~rU'
        '<{>n9f~~Yh;Hl8QA=%l4|1kz_aXDg2j`ZIQIV<%u%zx=(46m*uDp+~1YuNfDxn<8wCvXZKBEFQ<E<6I<b7M;U98<yNTaLU`BFCTuPdwLnVcRPQiuUFr@9{kI'
        'jpZGE%%D(Ua4e&$!cYoRH8^uJzYjOWIUr>r_cNQAC_BbX#8niJOeP6yHT0vKN>!jo%*32jEgfFVBLxu2lNg7>DhgIojB=3amw~`gvNG>QI7<tqC-AQwil{C)'
        'qcaM|ztEsq5%Rd`if^eO7V^r0d2V>FiFs>qB#$r^+T-74($EsKeZqrGPD2nVk5R8l_bPFDS>o@|lSG&?G4cn?%{dCkbc?VYu$W}3i^*8ig<*BUI2YeB!z+n`'
        'Y>NSrVv7vBf>{m|R^e%;4_}P=KIGX7nNkNM^@18I`l=zUB4Kfo%E<!528iY5>CB=hf`v;obK9lA6EHu=<ct54u4f!a$s)F(HH$syL1)fy(qw?jh|e-pV2_xm'
        '@n)DHHfBR~7&o1^>9t#^iGmW8?pB0<(e~d_W{4dY5pf6#|B%kxg`I>;28vA>-2ys7JBFHwfo)3Y#z_k6mYH%zT&S=ij;zIEERCwVIiL{!9ivDP$PbL9#g;=L'
        'N4P8SITu!v+Gu$w9T?C<dqwt^Xa5Yqn*f@{^Wm_tpoD}ooAjEFP(z}}otH(r4q;Cl*ytN}JfvSZ#x(EW*nL@urEt+$bVe*-49>PQtrPK!h6{r?2j{QJ4AMDr'
        '#<1QwCTXkAA&&)?z@SCu{>0qlnAN>2^LmdNBH{DCm<n#GaZojyK&=$|4BHFJoD3nx^$v$8-iERrW1JgO6f6Q#x+B8m0fi1SzFp>f#rWbK4*aCyfdPX7EMOTg'
        'Hs({fH=~{zl$;DH1bHId0s%5$5wFm10EA8S5HSM!V3rO;F2zX?)3-T<S>g(}Gxr*zVPH9nMipi&u3_l2>iCKYtG3sO1YHeydHv!wIm_50Dj6&=7|tZ644Oa&'
        '@%Z_ay0>%Utb|P>CJZc@5r=s#QwRwv=@((x;~Hb4@U<5wlED8FL(vi!))hul6a#c(q$FA92sUUN=3SA@{WZhd*R2w(W(=BQkl!G+U+C@Tz_19$QXDZ7aSf|H'
        '6M|m!K2XUMAjCpq2qzI=wjg>c#^o6CgepY)0`|?mOwj!u6js{g#8EMZD59<tju(#;H+g^up<^I?0it;;qy*Mtyv7CtM<~rC_|OHJU9_f0+DoBK?Sy~ws4R{N'
        'Eej43TWUy-K>?LHt*v#{`IrOWj-SVAlBQvMSYUzV&%!X=Vz@mxA@M=T47?vduF(A|QxKXrb%@2<R#Vwf@6s~T;~L9HSjZer!qJ6s$*@t2`Co77+Sp<kPehzd'
        'xnpdmY59xYukS=273YQ8gAegL^rujPr6(3#o}hp-yhwB^L8|g?>H$YR(N=gNkj7?Huq8MX3={N~FdWKAfakac?ky5(xaQo%3Kv>v<J>iEHM-U!&xunURq&#P'
        '+a4TmB!qtcrD#`J4DGMEjQc32iJ0-wyhS>9$SZ*T2tG}_^^noNH2#1xVh)#xaBzj#ULza^`IgAVU=R;6fLS~gn0tWtGrZpPeTV2Eru8g`pjKn><PZ%WqvWI@'
        '?f_wP*z%`fT{t>n%|v=Fr|lB$SziS-lG1g@VgRTF&oUh_6O|h()pYnRMCS1B7{ZBK$*_1GP$~fv3lfRKGn~{{!KJ_^L5i63K1wYf%Dag^5xsnoUB@IftTC9h'
        'E7<0O4K}=@ZP2DPB8)g*CfrHHM;=>XRuBe^I;$t#FmTu;GZ4*UC_g}2u`Uw4CyY**j4+#=?Mx*kPenE^i7ZNP*q~lT9y&cIhFPI$z$i*oFDM)khC;6sO*v+x'
        'OJp^G2{ME3h?9k=KF?}E&&)UYE?dm{5Dp35bI_$X#<Udb(Zd5!6t@;AaJYw$N61IgQ-FDw9K;?{#P|!T0@Vb<V;K=hatNF_<7+fYnE`N#qH#mWzP%}2)-b0%'
        'hPORwXfxqQ2W?z7IA`icpMD;c0z6QIM@QXKH~}Ze82PZp6h7hlTg<TMTptICY^&D@c!upzOm=BZA-wUdVPYc6CbG8}SHnmyCT9x8kvUf(0%t^!;JUnmFfTcT'
        'm@>wQ4qA$&XK$Q3W5(%h(dZO$4$l!%9}QQTkU`wTK`sgaN&NR1HoG$4VV4LDL=mhnvV1W$BG-ZL4t5|jM3*H-7i}~-QWYf3b&Mcaq;~2Y#oQt?J`nGe|6^ed'
        '<Leazh3!x~Am(SxQBhAaS7*UXipR~W75N(MWKO`??1I+A3K}dpG}4!X#DlYdp+=FpEw~9&RpMl^OYivz0YGH;GPVUA*O-SM{Cm+{qoV*SrFnCxdlG}&Q0B~9'
        '{2mt8HDm^dlFwtN1>@yN($kfWJL(u2K@4mc88@vGtRZ}}+o)hq(08IcAUafr05esTp-tj_7lt?()bJ)2?YSX+h)Je8e#sb@6viWhc7&7e9tt6R`44eVLJm74'
        '%{>IGjwvH>5Mz*!ppz2>mthZdQhSXciG)OC@hM3s2Hkq#I2bIdYBHu9EU!^jt5R#J@9>APaCs2tF2<xC=;<M!$z1gq<9URnMO;}|#yCT;4Gz7SS0E|EhKG3<'
        'X|fcu0g9`bOd`HfXk(bGx-rLW6&>CDn$CvnsnqBYsX?;o5sEbwq8vtGE%;H21|!tbeh*QIOG^=}f*C)SNz-kpxRK_frB$2j71Vi)(ZVv%W{&ZFFuLYr5<L}8'
        'ZolZl2NS9x-AP<1wq4gHBORfyZPe*<a*{$q(BsbKh=}n73);H~`f2cmC&^ho44Q-hsZJrM+D&Fz0un^qGlp{r0UL;9{$-w(LL?)z7uRURO6?wl86jV-=xfE<'
        '21yg-5t`$Q-^Um=xFV3m);Gg^X%fQ@khyHkszJIvLb9|)oUtRK&x~kMRXf#1`10(t$ux_B5hXE%jLKi;;E)C(PeY`sLtQuM!cz#tr3Pna6SXB&t96u_LO8u6'
        'i<~f=k$^bi;|4#DK9~r__ORBOIpg1Ct4mBchgl<>dr}(DUHG0Dp-O`v??X^OJW@onwnJaQBy1TZ!HVH`3r!v-AkBiNGpXX3un|xX|8P!1jRQGG?2a*ffJ4rq'
        'w5ro26%k`F2DMe3f*rPo9#07hXk3QS&0$_Qiu@TRJO+1Ubt2n>iMQiKyX&$H84t}Ua=MhhfLLz=y<UP@rvq&$`Co{rcxI!$UBc~W38zz;uo(01%|iwpK+&JR'
        '>NQMbWNzjZd^3QCm()#_-!TmhzjpEE;FST^4A{a9(ou`8$Qy^{s(dehts89GjlykIcRpy6D}%~Jed1N+7PID=nW&v5JY_?{I5Q<y{PG|T9zpLN2ASW4>Ldm@'
        'y&`A&JvWSD(2U2_8)2UEkp~fJTNIFb^^GQmrEcN?3FU?$46>7Ufyf1c?{G&j8OR&fy%3vrzzrdnFCYSQkln?J4zzy=jrJQN6|fzeR}T*<6Cad~(YYhQz#%@|'
        'a84K)HN|r?onONEY!C_=SUZM77Kv~?64?jgZ^o!Z%mSoJ<cPzU9Feb#C!J$^ae6{qNe^APO&)5{S+3GRAv41xbcsO;;#L4ndY<FHrK(0?fZg<t*Owe3C`!<C'
        ';EyU^tw2=F#%1=F_J^bVhd>=%G3jqXJ7?D26uevQy#}Lrgr6#T&(3pZuamPXfeGlB+0>?P%`lL6{Ow}sv#50$<cEgG!cSD*9eq*=X%pk_#2AY9G4Ywdk%HJ{'
        '|3gd+!pvTT<QQ!;jq{BY*cJmN_^yOL8Gc4~4?qOzM2s?`91V;+W?KG#ZQWU#<T{$8;rm*RBvR92YALn%;tPws5Ip<op*l~V2zN7y{0HE}_m^|k8RgpQ-Ze-$'
        '!n#py{P9vgaP(WAiLEU3Omo)kSG;nw^SJLoM<w=@&cHy^>d#KF%7Z<~nlr=At!%vVW@Cv+xWU(3=L|v)5ym_33OzkB3Blo0_EuAOyOIF{MqNLq$Ka4MpS~Fo'
        'vG$$9Hio<6i`ZIUSkgf7)t*`O)aysJdyI8jL8@054zXV4b+9}w_MomXfo+JBh-*9Xjg7X9P3YBU82rbmy(OfbN-LovZNgOY#ejVsJ&K=-d?CJPPkTIZk}Mz7'
        '?!q?=f(1XPo3bEU<nPce=h3_i;Iknj8WgJ|o#c2L8YDfjj9Eq@8%)9bbPTx;ge1V4?wE~JNZ)g(Fudwho>b{t`139qe+;eeajiwslTV@GPvRTzVzJ#2YzYUx'
        'P2Y<6%gx~(*u7#^WO|X!d*DiHGLV()9uanls0ff_*)kh_%W+4Bt4&1cdaoYGi!#vMfHl>xo{c!~+?+=NEYCL+UjyH=dx`!*Y{yg@ohQ8gRP)^U<NK&UzC6Kq'
        'I%!LD66ZgS!D+W&Nh1U}C>k7zTknrZwo|Cxbt>X1N^}`PIhAbTFw1`>-oB;ayM7C4dE#eDB~53-?G^vsp9t#}(Tvx%2iD>IB-ibG#?q=gEFL!45(;ek2EjP*'
        'Xk9k?JF8UScGYr&R-Y-YJN8>(Q`&9ydb8c`<mDu6Yg7wHSHwH@gaGn%Gz8B4rS~rHFZwPL#1TntL6t$Bn1eXCN_O!^@vP>dm#)@8_^)WunXN;oop6C@r|wD#'
        'aAg|QA#HD^8?hh>6ZQ{<{z@Ax#`-TkA|mgf^ZBX7Kv2E#mNoj-;hQo_;5ibY{(S?aSiaWmNqa6C2dj$hmp-?erKy`RTRP6#THeH1v`5ybNB6+=MS8urA~2(*'
        'Ga^k=dc`1(M5}L+@Rrn@cGrH<c4?GBL>+-kNg%m?fqvnPj!0h)^XIk_A8()sXDz_wtKEEhh#`&FQ&oo?xZ2sq^6l7Px5fXJ=B=D1tAFHAG*fL)ZK`|Cn_sfl'
        'Aq)fNMbdWqeGOBCOf3_Y?>CDddL*Fn?5dk2>{%y0Mq*iz8KJ<>#03;m(RL1r)pTPoH-2bW?4j!;nI)K6ujCnyOo>})An89{ujlCDGT=cvh5#E2nmB1+a{`P;'
        '1_-0$adYYyh|$Q?mAcO0Q9~=@1UICLhmoo1Mi=XxV(S_mQjxY_)E(49OCfxkkHN@Mb7H%YgDM8tWEOOg0&M);_-E}X)-RU8QO>PWF6_G1^|dj%e^Wh(_7&<6'
        '3$={rub9J1U<7_5lDU2ZfpXy(KHZ3nWUg^A-4(eIO#4OgBtGt_*l@GUXxO%f1S^Sj_j04kFR;ol5*6Ru-r+-sv5oK>Q<$wv&sBcCS?c_eRy~Gw>i`Bio2|kJ'
        'Q~p`3i%~+aV;h9Ydv~(Md=f0bt`IuBPRtYFB2R7`MUvxzI)8?5Q<yR*m`Xba&Vn&RBI-e6I%EF(9&aP*ak5U%Qob6p%CEZ!7r)6P87HhagogSw>-sZ*F*3Pg'
        '?VOcSkw~JnyIWIAth2Qm<l~K?<V$@s1$+wC?ELZIGVMOitI%ms+OjC#M{}>ouPL>msX_9Huvc#o7)i+`B)1#l&N=J3-S{>y9+T})0I*@B_ti?`ts($)9dnHI'
        'ttOmT_In$u?D;3NR?(n^KDWI$)=&7th;~nhRD{p$@R-T}tlb(OPk4auETGyc<>bx<yzRB=HhZCJ`Q@RMK7)wR?kv3ALTimII46Wd?HrhY=|eA;<gJ!8=rPl0'
        'X;aw|vm<kuRavl&)dpw#ol~aMrThgIylBCq5NMg+<hb)vx4n`6$czaH-X^&$bZ&A(x%273O(=+frhTH7#mCv;$W1s<jR3YNV9{fn!OwM~Fw}1}MAWi~R5zI>'
        ')mKFPAQWgl4>cXIdzzsG>=mE;QkcB5sxXvm2k71LzbSGXA@1c^b-Z`^EW!s335Mb7kG_eubmsKAl)*=37VSwgGqij6@~kTSps20nhE$!3m_ChL$u`zsS~rlG'
        '!PT7EFP<f^v=Tw(y0bSe`8$R8Wx`ahK{`BxdUB$#Vv}!)m>C$|KkH*kw|IK*j=RJ&i2(vyh;Fln-H%Q_u^+ScMYnJ<tLY~$t#3O*Wb8$^!)cX5HreW}yR2+x'
        '>xr%rC31cx_1s>=h)L1UdQ#}|Nnw>yMH$TZOpCc1G|{7O!)&2a%<mPZlcA{96f^UvCB~IapGX>(s@XAIYI?aO<=xhZL~%n7+7neloJ1)hR5r*%=Vnb95A=A;'
        '`Dioj7T!zl;$OOh-!~E}I188%E@$Gg$~(7icqz6c=-x_R+UYjWBqR6fEz>YU5tVUW=Y9l8g@f6ul3SIh@#6q`ROQF%X^Oz^QW9S!Ej^`MWS0HUF~bT0hqblE'
        'FBay1%*e9qkK`Ggq2(5^gW{gY#q_6EnV{tMBF>4Dh?`Eu?;t7dPd}`W<cAuw$G0;`M~11pGsX9xTGCSXC_Q@StWzXQrLLKEz0Ci~&MM8S%l!-)+IQMHAw=bG'
        'jD~e%-M=}&`6dm!;vs#haLZSR+=gzZ=DVGxN5eBLIE^Z=ua-)mwBrd;4?TbQ3mZ^&<~!w-R47^#i@19G+?&?iF$|TDAmP!H;nr{P*1wh$!PGOv@;<-(nE%pQ'
        '>$sGK8S}p#=G8Ob2z;Z~+eTUIi9qSLE`?;t)noFY?*~UL+{hWf;1RHL)jgmTSF&it3D=ww4FNB4J-D;xd6%5$>lad9p^W~x<4$<tyS4ai2A4+1XDCxDlRfeP'
        '?1}deAVUy}=~;Gq#pE>QMk+ntiZc=9=IgfmyvknwNK%K@TG!TFy#xBhd!`Q!4!D+i%#Pkl*K4^6XPCt3I&RonKQjeCC`Y4M)4nuLJ=Vpq*gZSpjThJ1S5W|='
        '5&dSIf3h@eZvi&Emfsg>bE<E7;^ViePy$I$bfyMeC4abS%t>ONtDh9qpe@RyyYi-tVFjcGRZ`SI2dT9$gH>OUBqq`cLwc{L$n1cN@QGus2Jg3v%nn*8Wsw%H'
        'FxceFUj?V+mKk_9H`CMn8%7ynSOUO`r5`oiBdV^Du*b=#An84ezE0u|l~(Y|{g&uk*n&;Os>`?9jM!0H$lU;XZ^bLI&Wzw2=T*G4J75`o2=;IZ{XOpy<*%!L'
        'D`1Z_aibH5bj3YeCOH!gB;3Ch^|WEg2$4MgSUORi80hKA3y!J=j#Y2{PfZZl!zAHij#~V9kY=J<LUAsqTZG%|3)-{Xu6uH-FZ~?f8M~fMs}XM9(Ka!%G3Dgs'
        'tu5iYyWIJ98u65_YLgA~1m4}XFu@01#1XT5^&<%_`*9IRi$V==939@1n$td_Om^$X+U{5)Z4vsUWGc$cdS9tVo=T3gBqO?AZ-0dA--E+uc2#b77m9h*T}#6_'
        '^Q=-{N*c#{P=;@<9I=DQUD6zVzcxug{5sYk)f`+YUlQT_))9R11e$u>CG|@P<p>5S+SKx8QgEGNoV=wyPj<qT*LL-&(m5X-7Y<g9!rASEMSK|!znvm#6YPf)'
        'ri9k7vf1sJ0Z2^^T)Ej}7-$wpLCa=Ct8A(<k`c<0loZpzyN~q@%5a#<w8{7TBrW-O!`4_kHb^O5wH0E9N~|2%XqV$Nw$VKj$GzJu{XOX5w%5Ic?D2}6qj@bv'
        '0Z}0*l_&GOn}|XJ=tSg*sY24uYKF(Vx8CIm=}+L2C%wp%N4Bj;mT+C(;PN}D&YJRV43Y28>-rRgjo03ia7GbV4;TZlnT?-xuU(S0?e!ZnwLSn5mH!OksM;PR'
        'f%gpN%b)uFGx<Rdh~L%imMWhTgsIDR>MiN&I-7)VZKOcwTR<KfhYKrhZ*ia(+X_(3;CILj9{HdQh$w!mS-K-DNQ`6Oayi=kdRJpq{)6i$h6BoKmvIh5eucfa'
        '<Yt?pgWN}P{5H-1uzHA{y|%^rchl+ny9u+t{9*Uk%Xk*@<jIiVyf8SCV)0yzDMtpWH7|v$Td&AzJT}VYj%{;7nkFK-b|%I;5V_YVlW}l6$udR{8x7)6il4%{'
        'j(V7%2p=-sc{`ZgLYPt}#))2p(>EZkZLRa&vTWo_oqy{ZUe?p_DcJ}WAgGnFX7Q~S5&)^yy%a<A+frWpa2k$=up@Dh_mQ;hC1(|1>!f{H8w=VL>c^efgsbAF'
        'FCMau_$<Xssp|y^C-PS|+_#_D;*R6hr`qeF`i&;#jS!=DqnBBvxoAxxWHbrcoIxp942utn9|6tcdOIBL<S;f}uHmdF0rh=<|9FFxGDn1lft1(u#mWQl&=|RF'
        'R#DbEHKgX1XJvH-r(yy<q723B_OOu-1pN7C7?5q6Ufw^NNWmQL5H;AWOB(p(-o*VGaVu6H<^_RI#!#$#z}*8<+`sy#=H#<iwAl*H&i+t@hayrd@^x%II-YcH'
        'cYz6<ClF*;1zpgkjEEbUiCg<1_daIUBL=l<WU*Ber*Kq@6(PQ`j?E;w1z1i>&Uu!qnq3}mybZQ|&)Xuu(|(=3hUBYc7@C1!3}Ws1!#1>}%SOLfERWcYEfbM@'
        'Yg?C)qV*0)F{s8&CXY)#MMdq-XcuAURTWp6L~&4Mf$;*BXX4)Sjq*$$-zfw{yn6*R)mpf)!Hyc@rgePR1`{DIx(+X1#l+Ya0JNI>mi&)U?@n8~Hwo#E0Qsb{'
        'L@NB=N_W`!){x`w#aY5XAjr$H&H)4#dJ#8mwclGc8J3g({JF|KH;$kuqp&T-geFu;kqo3_7be&~e7NhXpqr>D#vAS5RX6;>LUAQFO)7cmC0<IOV2IDNqDbI}'
        'MLJo>RT3-yo!V0tW~U2hwwW7wJf##P*|Ko+T8_5IYRlNnqERUmNg`7$i;o6KhVuL`?7Wr<W`>V1iQuIm9ZZ{m?pA+iv%Q9U>9Pvb+f@1)oS6xp^yiKSGPig#'
        'r++F}`Et0?6*6XTwX)8F$t>vF8X@fqGEy5y3DX5iCzMy2R)bVaf+H{?)BJMd2h4guQQdTy?1{#q&X}E62rIRIC*wPM(2nMo+j(KEUln`(i-QG+q;YC4+r^f*'
        '4+UfG6R(6`$MSae3`OS>u8cgcuPl}7{xVg1vgoh!?C@q$TgkaDFVZ@oju@&i%D(5bIA0p`EqsPj)~+8?ibRe0DN`))<;ZzWN;RCf^<=uM(WQ0mA+*VDR}vY('
        '-97k=Yb#=S+@4uhUClM1rTV2^Qkahpa3nDRC_TGAzFnFWB78N)=b|8y0ZQy~m2Nw33GKo<8j6c!8)aq?c}9t>P4zu|>+f9OeEDj#LbW`z)NPj^It*ud2hAsg'
        'afhTd*Z7tp_Jl^uFGT0}QBEp}Ot(ZJmH@_<NJW$(er=>#+5e?^6%9SWj5EQFrHEpEXHKS2sDeS5@N2Kn7f@`HE%*_VXoAZ+^0b>9JJD8vr-MfV=kz>6Qm&ve'
        'Zrv+z*h*;C?(qIYuB|Ghf6Vo*(R>Xja{&V|JrijyvuZTfKr6@ru)lwp?W%$^JGzo5BytK{eLE8ZSbaZ0rE#LYbB&e5w|+AbtfanxJJ*58tG}0?&>Se|kVuM>'
        '$VN*)v#vdga*r(GZap<dg_aoZqTu&nq(_6vs3K!qpR=aejHT=5oOJcI{o5lorjJb=&)d;Vi48<csACT-bjw{~GhF~*jhpR@nyE%Q+SPTqjWZWl@#^;x9hrm)'
        'Xqvwv;Tfo3&17_%58s`MPrb0t1eSK*;DY-O$161zoPVX@2{p?q<#kt7>>;Z-4ur{6i|cI>^|JOFRn}cpu8djd-DU86!tdTf`tNp0s`^fxesvK0j0GG2{(Ap}'
        'xnM6HK_1ogST-oI-<@>5j?hlc^UUCQi%oX9aqo};j@E7(32IJ-d3^sm%TBu`-AiqAc!O=K6VX^&uZ&R>J-Z(Dqc2Dr*ZVheuO{ooH459I#QIyX*f+7@s7p{l'
        '<h+u=a*VxU=#fKSUh<l*8q%8&-MFMx-`^ok$Gp7n<&{+QyJDnC*C}OG1AQ;xa&&r+)z@xsu_XtqL{!#@?rfTmGFc9($A^QZ@`wC&^r)5{qr92wlh8mz_pa5~'
        '<^dufDf4_H;!ZNloI-`^Qub&&HMDp6^q`lF+{RyYC!cZV;_^^N>0(@hE)lrBrs9Ry#MCmX$3n{+>5XL+ogE(GjuR{HV{2_3Pwf_V=j;@#6Vzq38?Pd>hfAyG'
        '->Ho7fNL{urR-6@oqVN1@KabkoskZ9d+AvCPi@hkCK)1nVWodMh(ztZKVfHw;DWVYR}S_XHBJf%%w?#}3L#kqlrtzNZ6(i=@4SZaM80iw3-V+aXZ{}LN{7UE'
        'l|P9Atx>QM*)Bi$>BUp>YRE@c-|hRW#UKCW`D)-sH~E4D=5JlS?cHbn><zawx6IT))VxKhEZ&OG1W5Gl(R!7h&=<fPOFs9Vo}t0Ko~0~(YH)k|G<i(lch&(H'
        'CGHWia-}nAuGXvIZxh^B-2qg!x*Ug~Q2ejEmcUx$_9rscnj+z4jGuSy@MCSnq#c$0x36;)BMX@4`zBZbk>jau-`SJM*c7bV1x=K+UT(vcA@VFG+sXKBKzme3'
        '1k?qd_G3-_JY{e2tXjjEw7$(LL9(;jgODs_${r`H<-q#e-oolV5*T1?%SsvVgZY;M8`pm2hFW#4YkqFc)4lhwt(n>|ZLU8l=2zg@^E;UG`rLR36Ikn8-5f`d'
        '6N!&{Dy=v95%G`P-hL0GH@WU`L|bg8J^5UJ-S4Ho&vuG$vEv5K^X+jim}ibuRn8Z*K>F(SH<aGCrhASEx1i&%*`4qkz1y=6crMNwXhYc>(Q+JC9H)g`uxNIT'
        '-+#ssaLAuBm8jgwb;m#9Er7)rmr??AqCWwzo~~7F2G)}ouy*w^k!%I|P&;IkF1F%u#_Q3%qRMnyF|U-D)LrO9TczDrdGUi5iH?HZ?5#Y`H<l0etG}@E0N^t)'
        'e)kt6r)?T3U5}91Y5{0$D@COc{@Jq(4oB?v%58~})NKzdT5|SPPvogR5}DLey)+IlFJILhVK_f2Ypqp_Buun1|0P|vusKVcRo0%x;g`G?J3FEL*-TUdK=YCs'
        '55T3+3qke1U-^q#OKR|yX!^6L4%UYH-2^9>li%M%x%G0Dc1jU`#Cb=QewUIm*cLjGQE+8#Lj?CE{w?r-e=PL(mp)swqQOAVKr@0Ds;>aDZBxnIMcuh!?~&2`'
        'I5p&t8H~MR`=diR()uS2{@(hogD&xzOo{b-%>Xc6*4+s>TKbD*5R;Z4v>+vjme8D(=21B?$1ib%3oE$Dx|)8-_IOmwLdQ-IH8A6I?iB|8<(+(mwg;lzUF6ib'
        '72n_B3;}?g`jnJe`B@%GZZPABPGPqnc--U#ZZ$l+@G+*bN>e=Vgp@IG{x`kxoyW*-y|TQ;teK3yfnJr`E7_h_{n&_g9gy72WVg*4V(e##PiL~EN?5y|hShyS'
        'T7m<X#AlB|hV-w15Xlt8U^+u9J*s*OVf>81wEd?KdXS_66!wm#vW{DKoh3n$r`0_<8xp_zZC-g@Y)$uHOj{|fF|rKA{i0RjNWa<=>o{95#Tu=f+>c0CzTL{p'
        'AZI<m?N<+{AzJ1>!TEl_Ssn~QN+&*N5mPVdEOXPUg@rC8<1>tn3VYxhg55}2Qj_;pOH3aoyhwd29!;tUJL9`1da7!we1X;dp8q1i7!ly)iaCUFa7XrW92LSC'
        ')u}cpW6;tmpFcuK$hPCpb&-(;r*_4B-^Rr@R}w|`viW6}A}CG>R`C(`=uGy^ND3xN0YGwWi1XBi2Y?_i<kkf>!{M}LnhAG3ipz=iyxpM%5VqFz%Ho3(@ad?5'
        'OJ&OMZ){#l*ZIqYO!V7vG`wbutB97Qfd#jBRhr^^H)Mn7PBR(l+AKYiaZ4su7E0}Z7+m;>7<<RW$ds{3zY{u8U%Ia+M(%gkOj0b<lyE8?WUCN8>N025$?MSV'
        '%8QbPNqE#KKwzq?UL*Pz!|9EU(cZxz>ic%lz>&hOrt1B!5oC~B4Pn2&>}cOF=m-*1zTRx(2fDjA*^;CdH9z?e88D?>K~OwKB2`^^R{_^9I~fFp-jxMqq6FII'
        'MwTX;L+Rv&eZCQz_EIr-+iHIk-(sLc!Sg1ZHQ726oe^!=QQ6rX2<xOhA_i!-wntJ^{(}}3m)8rT0CLmrtt?2%ZA|^WfK(~3r5G5X=~#Jk`A<xEAz~WMc_iA^'
        'x!9&7jA@o+8O>$huzxbjCt9t)jb1GVv^TTFa@WXmkswE;^L>xKrl?5IHYy97_|)akpTc)o`)T7YwSX^umOdrKLJN!0(@ay3n-2yz<2$?}d80nFwm;g(<i>r('
        '_-V|`Pci8#xDm}=3qemo6g~xsaMiBsVtKMYMQXeM#H|__J&<xG*j04nt(>RNrj}I9fAoX?%0Fg4&xqymb{4Yq%I%^sA_lxWk#s%G;A0N)?=?bVXJ8=$r~`ui'
        '0^&2B#(Oy}UZ16z8CZBp?<WqDe5}>vRrM41Mm|qA=hA+h(4%mScJvjKDTI*7b~IHX-q|-Pj4`8C3ly%}6<Ao!c;UbDaS7io?bLdUS8+7SQ@?uTL~fxO@ZDd3'
        '#MT;D!=VFn;@io*2t60A`PfQ$7!$AWVjM-;kWOUzYgJaR$v0gb^X+xNeLf?ZTVQE+&LX@pBtX2J!My*;wMDQ?&HuD@JtBxbPOjQ>!st*jast(`&pYCYm?Brc'
        'Ybb47I4GLG@2*BNC>tg{U8P_}cB}vP^_61Z>Qqs9C-t?U2}Ey7G(Z1VqL;%CfU}mK<a`UPJQJNYqm(G&s+Ubt58Ft+$FQ{?JSg4Dbh0O4fV`8-UDG#^*{RDs'
        '$_t-TeXuZ(r<~900V3>TLOD8lgVc?FHqy(Uq1h7P^Tf4ZbGebQ1=g1PYW1CUhMvI`u4mVxYnU`b13#<qxrtLUNpI!=Qq#KPVd}fr_rwLb^fw=zWGvy-$2?21'
        'pDO>z%;J4VPoRXdSyW_9`+bIt4>ndzs;d&3(Si$a*HzV$iU|WBbxS1aU9sG>idkN6?XOv%d{m?4BUcA~2&`07A(_<6YQ$^}x2H^~Y(S>eJ)Pg!o6UQ%D^vT;'
        'KYI8lLdO_{ZSafS^^?&XA0E}Doq&E8^qVNDvQ4E_M;%ODbM0Mcq8qt#>g7sdFuml7M=$s7l{!-@QSnwtr_skpipA2XX|sebtuOGdHq5t|@|xSEwyuo8lfOtn'
        'bxoQtb6;PpEVV+)Q%~R)%Z#a+K6%bM8;J0lDL<mUjU{_LSIytXk1mpA$^z9<eHd4qTeC$X#X|dn^!z&S_9#Ds`kpLJWq>BL(=Ux0fUr|4!Hj^P^Ur$ZVUG|F'
        'aerYE2}VdSJf4b~IbyQ6YPzzAZ+0r1HEZqo<5afgd=hhB*rYI@_tW`MnIk;YCV5Q7_fd`F^-Hq0+-29OQ=Ju?ismSt2@Q-nCxygaP7Her6JhRyvtK!_V=_Ep'
        'bZXS1x<dS8qV31Tlv7)69CLO0v_|F%JfIAw*iOt+>g2oTWFFydz2?{PySa;!K}5g4Jz1)InRW&vO2Sh{?PAxBL(C5kd+pUdzX8H|KkogHD(*)KTt&>YmG59Z'
        '_)2K$)AxJVe(H#;n|Jjt@Y5S6A(Yg5EGnP*j)7dsns}Q(-IS3^p3Fb&`YWFnE9qUqpxi9$C1n+8UPq+<KhIK&G0$Is%bPgMYHohZ%@KcBow4V${@X%Zp-9Sb'
        'A;!~ZnKaJ2$49Ufe)XnWhe~6c|Gr-W$Pp=t^lU<#($EH~D<;+2Zm;lc26F5i;O@5xO;&bWgvH-R(cSs*th@mk7omaT(hG|(c9dH`0(rm3)`}!n%7X^d_x-mz'
        'rbgb`oT}P0yd<(QZ7C$_6I3_Ggm<ASry5*yes4j|SnPw@`*BlBxJKNi^N(ez79+_eJq#n?vdAK;8p%yhdkt<8`63Nu{wQ3mCXwcQqYmp?w?dEjLxo>KUNZTV'
        'Wz;0K9dK!`rwiCkFmS<7RNBds+{zgBcywS&5JF1zO0{k`vL`&ZgzK59ad2XDJ;fUXyS@a7)X)%0d0pYiMs|{;<2co;tE^sCN`*dbDQGUzr0*?lH}Txbm0s`M'
        'HR`^4Gbnl@7H+fX9;;*m6{@=AS`D>W5%R5^S*62bJrY{fWEZ-la2Tlw>Vdw}7GH7Q)?Coc2Y(52xdbRj28qcI=s-xSB4?4ttmy4fzB6mixmVbw9Q#eOv7hJq'
        'lkLE*a4NIzzB<E2PP@B4>(2SW)&XJE<(B0;Y}6~-snT0LHbFd!&u`#g5|q{Hg(YndQ_H+p7cMUO=}=mdwM>uUKK44L#xD<sGr!V2oW4dns6>B=q=+w?FP5Gf'
        'd%8SUai)kbz`5zf>LJ(vgNisRBHj^3&zJ>jL(Ct#wZVse)Z3#+4_N&8GESo<9W${G&>L-3w%LHWP)l8%l)P>xiqiXTflzpSaZT)71MNJrP$Q<(vww5x_RmiU'
        'R4JLrI-CkIuv9h@M*fCqGp{=F=_nLo0IxNMJW_|87=iQc0H+@t;Ld)mR-e`~co6UJ%&kmq4Ll2ai7H*Wrk94!<M=~cHZE|(=o5=jEkVkLlf>jti?~OonK-|r'
        'f}d{O5{jdckxJI;%dt(lj*1o&5wrd_0Z-d^+-qd;o8O6_FMHjct=OK_s9E{TPgs|NQAG%C4W^8}W?WI5R9T&*4$vLs{%_p?6T1#gX^W#|p}7PpF=h-471@_Q'
        '5e{SC9j<wT5&p73I|q}P-TZi+!IkdjeEJ3Y&hXD_Df<4DpLej=-vS^BI!QAe_u0w2>)#9&ZGOLVvzcGsDo)hiL|7j2LwK0UVAYVp?}HSX_jZ~G9p>cJdg`i3'
        's@j{Z7~$Hbuwe#crnVC=vBkPM)h~kyvRTHw{#*Dg9Xpga=Lzxg>Vt}?)y@|#_9&mz5wXDoCU+F=>d3`Kr?GCYxixg)&ZZHt=PA<C@WSz^a2*t)bv<BPU{Q8}'
        'Pd5OV38u?uCuO0AD40Th_>&)mnkv8Qx~~pd7m!8eb5)8d7>X(6I#0Vp{xN37G2Irb#b5-6Pe#UB5+`uUb@USX%Bt&d2QssfNSNv<JR-s~O~AkQ$35W~;8AEW'
        'b-1nnsvx=}`2F7Kpf=1cme*06&0BXcenRN_rCD9CWY;#D!bs+#t4TOtwU$~MQx}fRvcg_J9o+jQU;F#jK(<&H@`OL-G=sBYDhv|(dmALtRup#PCJP3~hJ`4P'
        'C{g|D*k)+tFOPRAqwTg{zh!2hRf$+w@yLe{RI60mwx|yG??_i7)R{2e?7R13Fwsj6WmJCXDhDlQF^BcQRi+SLyicHng_%D|<a6e&Po)?9E&?+VStobTg5Ad_'
        'p6s6y#mk@PQ=4@p#!>jHqOy1^bU=uqjt7-%qk)8E#ou&y=s;XuF74~8@Y5@u^Dp+QBcCT<C$-A)ly$}1Xd-CYxPN;TNp~oDH{fl-1~cyf1{NMVI;U9X=AD$o'
        'eg26|dO~(g!dXY0%DGt&tnqQJHt3gVx;9N+MY{@GCT_^o=V`2?5YY9%T!J-h*m4<6o&47@Vo9uuy7I`j#3B<SCuv%r?-{l3qa#V?aY5FMg|gey(9XVKX|cLp'
        '$%H=ZVE|OX?H9^b8rcBbUP#;H{xcxvEO1L-v%!EFd{LK**e;Eq1XhNn>pDAhD}spOOWP~I(8$St-<s%;audtuPT)<?1uk3^g(s=ew^yRMmC*zxOTAEx{1F(0'
        'YT_G=K(`?D^bSa=jtoD+>Iz8q&a1Y$o8--82j0hCE8A0II4lk4P2=+q4pP%&3eV5gBcc0^WbGEFd-T<FC#c9ou~$UIr$@GKUpUbI6IV^!c4YK6Igfu8tyq$3'
        'ZPsVy-J4hw#g`UYJFNzv0HMCRItuu7F;cn8PO*+CGV`5vt?J_;?d{D`P<@Z#*_&)b&GnzSr3u~|*Vy@20h7W1)-KuA^Q>16-WVgYECp9Gq8~txE(1M7LAzah'
        '`&oblb@03CakH~dgazc_W}7_ceukFngY1MBKrqX#<F1u}aLGH)f%DsL?}<^_l6z!)RA>Dv7KCIS2~H}v1Q#H(#PL<08-|3_<0>1a2olZq1~WK1YSg-w$VPhE'
        '-E41}n}o(3lTT;CAv&F`fg1S&<Y4Ve<Pv7T*Vv4w&|5BHqq;|zGiD|}aOuOWRZy7K5_ctC+Noq{lWAi;CY*CmXf{_L3}Goh5DsreCZY2yNGFZxU5n++P{}||'
        'bk5pvL!M*Y5)#zYJOoZCbe%a>wK=vPH7@x6UHncKE8hCIZZfL))s#gY)8=#e4u^qSGFaOS1|D%`%H8aS0GZR0dM-<fYdJ6T^^JC}pb7exJtoI_*GY;7_41MC'
        '4DU465bm+;pPIjrTyXhvJ)NUxcz0IIM}R%|AKk3;0qOQQiZ^y00lt#LR|SbK$-#7nY;iT4%3gcI!W_*8%+o`-?K-a3GC9{SV=9ZP+a9&!ZV3LgtRZ;IU~B5q'
        '6|j&HW|@0U$0Q`U>4==AH66oP38ovbf3Nr4HfQ}9@NQ=@77g}=A1BuP=uoR);ys^85ozz|$A~+vC(F@}4WMcT4gHp8w$qB|6S%S79!Y-QA9CZP7D0xmBNA6*'
        '>!XZRr_=xj=yP68tQSRo+TFi*rI?#_x_IW^naEcdWk$|>0ocZG1-veCl-L3Qpf<DVzV-H7K@eS!z{|H9G7!oQk_0e<_Obz?io2cbFYFMXfZJTW$2SR5>%|!;'
        'Bzmt|RfOM;(pUq!leJyA!lkbr3M%F<Ohcu9Jk15-%{G{jPFs6RIxiEhC&d2JzFlEMt2mxNfYSXJ(oK^;n+$gDoM~Ase{Yy42A(6`LMJfoK6#7#7_sZwd$I_%'
        '6nx9-8jT)_$6$@_jVHW`_GCR471zZkdIG&V#gExuf@eS%W`t26H7%p*Duzj$=WvBA60Jm^ayQ%DNgG>dW22j%cz;Mbd0xAy6LEM%l6#e0z}`RVzxCK3<;ROd'
        'T<LF8T8vMhnJk6)4a+VN?}gQ~D1u6!dbqRhU|+Td!HNZ<uYTIr?cYe>f7(c2CFst9j<a&i`b>}#l{R<eRb@WkQ%)0Qz!ZObS-+fGaE!NngAYOMll!wA`Rnmu'
        '&t7#ih+9*20Y$bXfc{y<Kd8%>LT1$TWrx}pX~Mx&#SJf-uwAO327_L~#KLQ^O<fI<o5>B^({U6mf^jpPuji~t2XbboBf`|)nENB~7Z3e^ZF_i=<ES-~FTD2_'
        '#M-r+-ps1`o+PU<tWj<sWq43-fZ;ebE0A}@;&La-=4hIlTWK8ut6VPEIsl7V2*+D(J$CXOS_u-%+H*TLsYZ^d=So8z#~M`q{NCdShZK(Gh747cEate)QpDVF'
        '^ek?tPF_F6+fDEt^qObOD5Bo+-A;Mt96oy~U@~KOWZhQcerWvHpu0o<>|D<?J?_099bJ?J(Cn3015mAVf<~|819m}<(s3~Eynn10YzH(M?-t*8=ke{B8Ub^a'
        'QGzY@OkQFYf?Gi8K-c?Lu;(a<_pFxJYgbiI{EULs?Sg94vnm4!CeFFDX3GRyXaYRxEmTX%>99AnEic#a)4v0<emVl@4R_1JYSy%E=#3Mzwz~PcbPdx(*SNQD'
        's-q>r6~p#O(!<p$(b{p*pf2+78;6O%dYC71FlXu89Ohg<rje!DkbJkkBT*`~XWV0xW=YvgZ8|~)&T(PO-_Ehf==mY;tMnD}X7h~jQMF5IYH1{xKP_ZQBE3zO'
        'C+w}?T!C+3b(YMQ@QS+Vb?EK0#3Q=um!Q$ktRhI(<InGB-?V-GEh!qDX(w|@y{Reb1Sz1KmO)fVtZ~{S_wP@A?<`LO%iQljc^dT2GtSccPhV;nN;dkGDqD-e'
        'ZiWlBwLo7m%f5<yMclXbgk|#xB2Ug@LEkekswFtJdz}sQ$Ae_8-#WsS-g2`5+p9sI<HxeuaSX0D>4xrYP5*~=hb^NqxZfhFx&v>Mx*hi5`if4{Rru`;o=cwa'
        '+6Uq*T%;bAMZ6=XS%i$I(Tzq7emDN2qW>nj5a0X$A&$SZn~;|8td~j!0zS^CqM`b8DZy>uIZ^Lox~0?(9w&;5I>98ooDq5yzvu~GRl{eh(`X~t#Ls9~m9s4R'
        'Hz1|a7FPS19W#LEp}h`~GvE2;3crABWJD=UajyUsbzH>$^p%AvBk6TeX6#;}+krVG1J|(rTi~y+(rP9C{|0&TzEb;Jral!Ci!4uQ@8zlf{>(3E-LWp2w$lQe'
        '7;dbBVr%fBM>8xU9?;q+P-}vsAJ)~i_BW0^k{Qs00YetDKW4kp7HY&T5ccp*E3|3g)hZpdKDAF*OC(xC7*Vr&k+^R8k%Vg{&`&_7OQB50x6Gy~4e*y`_5Bry'
        'U-?In{J)haq88%<PvF*S0o{wRAdtG^imnHRnqg1}?cYyq%;@ir(4=P>5N(2(vdquVyFxtZ(c?}&w@UKf<Ll8TBHdJ?089rzx*F}S#lX4$ws*G2m7SXqW$9N>'
        'QgX`pv;H&rxVptoRNsFJ2^G6*szmOwtMaUk5_If8S5G*4e=lVg>nGV0UuhFi%>?m~PlQiXyL!j^miV=!e3>q@_*8}tqkBavrN^*~I^z2dt!LfUMvXA5NF&9i'
        'Mj-j9wc+6Pwh9ioqD{{LOa>P7tKy5wQWX=Q{$69s@Lr~ae4C}XxtzqdBax-nF!HzCHwc^i+p&n`7Zldw(F+T(e#k4m$kj&n=>A3o0JS^E4c>#~A6(eAA4qmy'
        'vN8EAs&+8dyfT}vR7Aw#q!=6lUR2A0V+PY=b~W3xX*H8bs<T!*If%Iry{{FKA<F7ZI50<bF`>_-EGCnqh`vX91_d-}RJW~~C4JFlwp-oSmHZYXYn0UQulEw$'
        'i4Q>esLeuFtyU)db7#Ytjbb@o&QdUQConefo$gOVTDjxUC;YY5`4KRz>jJmdAM#z(#HGM2%_P=dHg>g#%zFFInG%XL6OXQdEtRa}2*$*4b+#7-`;E%s{39G*'
        'Kg_gs@G8%$v7Mys*+Lm=@IzO-&aszHpmuX^G{jyl*;@swc^6ySBS&(pwXb;AXfWZJ%1V7|($@FJ|6F+(Tc{MPUR<ZZQMO@2C`$KNrBLd#K-y^NoM>CcOj&jj'
        'Fd_aICD;Hb4Cw1>3ppn75zs!a`uADMGCW)*EAPq`gYBa%dX1v$8RPK1BHHr~ew!zW^_*54zfO_Zg5(hk{r)+uT+O+Ck1kjc*udDJYDe)m*K>S&Bx#RI5DFYf'
        'x|KO}(KCqrPNpb<1XYf)*39b-fv4I@eXZTedPDpy-8uyr<3srqp-F(|8x2{uozL`_YKQwC&0}8&2B=+<#ml<&UIa-v)JN4axw|e-{&>Z{-@q%xXlB1&FkpEE'
        'dd7!tvJTXn--S14Yx6vFWje9<CoTFenoOW|WOVP_9~K_HOTOGv%8ZdkI#J760dz3{28Jnltfn!migT7qwi&ZwQ5!D_z5bVGffBXKMW~cBbd*BFCnT2*!x*IS'
        '1*S!3xN03qGB%0>(J+>sg~LSNygdw}g{x=8e8#rMBdq)Nq9NxF7%&vYyW$C4mxWsHt|Sm*HplOKo`2RAKsOr~<73KJQeOThF*$e^)frN0tU`g;wVEL6*}zRq'
        '%eK<Vpa<^3)b~#K%CzZCo78Ius|?aeIrFuy+z4Uxi}ZI}g-ON3w@1X)J;_92ejF)JVOl{sxp_iJ@0gY|DTSPFPfwa;Nlc0&!@}>wY$PIT4L-3xk>qM?h)>7L'
        'w{Eb~OSeUoQ}zZsE6x;v(_%UxGf+L=TCzf|MKYm5&z)RTVWJ|t0e5zDq8u}r_Bw@GAvy#Ozzj9wFcdQ1H!$lZKMjLx;(7~W?1)8{(Zq3Y6vD%caiVcXS5%Q5'
        '>(nsGkD9t#w0I&ci{2&;{A7CE6k@mktlddZRa8}VE0RaD>{VLZUr-?@E-Y+W=S-%Pv@i{7Y7XmKwHY|i=Wn*`8(bs_dDT%jc?u=N1b@FvAVdj<jbq7v7Iy;k'
        'aU%=qe`e?i+28`~^}4L5E37BIU(GlS7T%cW?yVTW(~T=?#amRef>bu#jeBoeGb>eM?Qe7LWR0KXi0Bl1Z(3+QhDP`NV`fq6fpO_|>%<EtKX6L>w+i%lhm2t?'
        'h5ac*p(jjlO5I#J@+?Lg_5d^r%fJOjwq_-KjefuklJUZbWNUAIr<?!LK<gEOofJ)J_B9&~c$<M{B(#3>5@Mz7ga&xFo*oi(yc}Bo@L8ZMxg)~<GWq+K<Lg+9'
        'Vn30c<$w<`hj6bNgUHN$F-hhgPp8vev5;@@g_UHY3IR$p{;iNnHL8s<YHDxgXmzgavng+C;w>cC{XG*RScAEo!WII>ygz;k?M%6MErnFaVndxsbML<3%@1#B'
        'Jnv=z<L8H(;V7svCnM51qB<Cb>G-*@35VFMo{su(8U<f4uP!zMVbH@2^q^9&Btk@mbL@>ovd7#s(pEj4UqhayRIziafr==_8)M>aj9gI41`?64f4{t_bJiam'
        'ZA5`ODDsXNqMozHmD)f|+Y@}Mp0OV=o_y*qRR~@zcb4z(sWWFC%Q;l8WaXA!7ft=z*Z*Q59F3QX!-<Wj^tA%2Xt6FaLDlNIdsypN9VI8=`=~s=zxCTs%hjVX'
        '?b?ZdviI49eW^TjuYfS+&zj8VOpL_b#e1Qc#upCO@jFnl`ryrzS6YYW`g5fE{0tK1aIlYGl}}s(WoZxR0w2^fSjW*iGjkS^sLa~T1NP1EeBVN%sM~M_b^@?6'
        'D(_d&n(Lr4tgLmPoC3K$s=K;gFTO#8<G>&8mcvkRCzNd~6xsB>xff_B3Z7%YPEe&puGJ%r3Dg}SgU;}KRoaf;5*4mvD<q%vNf*!?zFRTXMF6H9TpfFR`EGZ-'
        'wSM@u6|6Mw$VT6*$ze&+m?Zr!@6ueKk&=@*uI8tGIdlg<(^83gA#lTBjHa{*_3Imz1Ymerbg+o_5h2Wtdqzl8^m3qIXQ!ZULLn^S&UB5<&wGF28-H1Zm$m&V'
        '3gAzsGO@W$frowe3Q_F)k#vQ-oJEG~Gke}q>li#Lac9}OR9?<{{i)jBY1y#UtE^M<ZEIKB)y7M%9)X4^tp>2e#&=ux`rv_Fx-zH7HoA=oqYz%EOu(TmjZ8k!'
        'SdV50yPIe(k3T^>1c}V;>fS%#XLEOAZLs4WM%;VyDX+P=z5YS%wn1rd5bO_GY2sQ+Q36B8jeIacoi*~I15h%WDwMteZNaWd3g5R`*?${jPuD&>H^GpOTsdR8'
        'yW%UcZcJOmZIyN90(T`Xi1@wUkacRr0&PH8I<43aY%;CdYUoSiMCzl-d|Da$Wa|@NX@xky2@y3?Syk_MCE>ODxfTDw>*;wfqXU0gZQ!l*NSV=c-}2r`-TY@!'
        'DT_x^Ura^<D;zz84RPp4gs6L$D>Z7T?X96gcy+KFFRoxI^Yvedd!jOnOs$L7kFO`Ca-r83sz5eHjj*Rg5L+Y*$vbMaS;BQp`Si7Q%1%Lv?7>Aa#xKiY{Y{=@'
        't@Wj;sZAX%d&eAuy=`e(&caV)a)=jtp=3I#b=^}*oK9v*ZAbHGt_u(Q<*he_Ey@ctWDMTzW0WSdC5Wozn6H@6@I;U5y(7p#9oYXk3rvHZC0gRQets4+L6bhv'
        '`6r^vo>tR)7nRO1l%Xn9){cI5%J>lXB&e0c?g~jwg8lvcai(+EP&D|03XJrGtWOy^>u87|Ni?##;Z-mUa=#-W1Ad2+9zE7Y8me_9HaY-bldg|-bg!Y}YprTY'
        'dsL>}n=EW_YO~lPNd&liQY^q$AC-cxG9qVu@7gqP1{~XOjMG{g?O<X!lVVlqPy?z6Y+to`jl$;^;WWK{k+%-MX{!U`<Zm+qbdAWn2}>(=&J#FA>fN@(JbLvr'
        'T<DS|C56#jB6O{Sv;!1W{u}L_?e<Z}Isv?16@hdm>NoU?65tO^XOqFmlIvmjCs7Xs&s<VE$Lp3Q^S2f>-J^!}j0G$F)m(Y+MZ*aZEGaXE!+kv|ezqpl>!AY_'
        't&_-pCf08BrZMZlly1gmGoQ9xJe(r$=DWU1J9T(iowXZ!XywqYe;|;D!eQ_EP2$Z`B0Se#!9tc7+Eq`*EZGa~fMDkkS4%v3XBR~3ytVj?{RR}4;BvIfoZ00B'
        '^D09eGo$iR2Q!Y2!_nAq6-DCFiINX@J@wRC3zNKxh>kO|{;u1?zeZ<$Ypj^mDiN1q7?)f*6f-yZUW`)H<98KvA+B8|N1y}_0qA`SiZYVf8(-d8sHm|;h0VBH'
        '_MvsVakY^3f_WEcDZ~(9p5tu<gXfN?6tuEcE9=k(FsBmyx>|_jT&elJyOb46xeg$~gXRXEnznup_B-gwT1uhc{v4sRV;j~7ks4-WUo9z?J@$H9RYjxP0#;J7'
        'kHIZ&mG&9xzBCwA(Yr^qnS!qmTKQiKAEyxC7Y=Z(QUfDIDdBl9-(*a5m-YJ5@$U5a7U2rvic`@ZC(V0(JK{`g4z_ECAaW|BmJ(K}PBS6p=;>}S0eer_Z^ep4'
        'Q_$0rixm9;I84iMJ!SU=f)fuk(mBk=h8jf>N1Sc%KouB)6cg|74ZIlA!B9XfWU4jTB~6;L7uhX38Ks1@+^50kNC519-9RE>l0`+0G&<FikT!;<5}DzUnJ`iG'
        '{tf#ym~r{hmDhVL(;5)k7OC<?GABR*Rpf6Sxk?T4#41=A?-&FUp2+%A&-!}pL#)R!+iU!MX1PDJo-GO+F9VzqcF0|02w{@ptzCYus>gq6Fm967WY&p~8X`K('
        'T)v7FUihER2W|W<P5=DC7-oXkzg2@>!@8GFDEL2Q6vaP|aRt~464GTP%xh~<*(#(A-1Wj&$&Iq&;3pfbYemAl-*D7Ty&D$!qSEq)?&^mgDT4HJ3SPy0H&2{#'
        '*(4OaBARwmxh>fTTg4@0a(G9FQNeFlib1n*I>ut38kDXlZ+$&?C*43!&wxW&*h*KE+cneHM)~|AjwPzSHHSdxwj5u-Ub31?`2gwipGn=;^6#JIkQw_bG%(4^'
        'D@#Tj->KIp>4Wujxlo9|^>u*OXJ;orF&FD;|3djLo&sZ;myD!*Z3hW7h?_Y@VVKk#ves#s3YrLiu-=lG;R}7{@EZOL$)@>UK9Bof9mw2WG24#@Q(z|XYcK51'
        'nD1R&wcB;(c^8AA-rL@7pmyJRuePG5Q1HZ(c=i)!IXe@12ijlR^+NQvBop6X8Jy$>$HUIq(^zM}80o!Po_e+fW)>940iz}<Y^xht=zW&U)Go@<<8_T5<-{CT'
        'fUY?*h64GS;+t?^A|bxBUgperbIEUOJ7aD^gEb7TYhgM$igkLk#Lr@gR6cVHkhq3p`p(>S4dkLnx%Q;Nrg*Ig2?8cC3{`%gmf^aYDU4Fw$p_}tjw7Z<je3dQ'
        'hGv6WEPw6ehxpk)-Y@3<i1&&1Vf_!!G1@>t^~Z7bmUR8FE=^*RDdbT}x%dt5^~22k**Dr4-Z?W@$6E=GWYZ%*?S7QPY`htJAUt2COhr@p5q9H|{C-DA(!gD='
        'Z`Wt>DeQ<v&podGXU4?VFz%VXlL*MxPz6bM>t`YM;v7XbD2~QdxshTc7X1k<l}~SXi;gr35Ke54Q*(~8uw7?V`Oc}gl7MA=ZT4pg2`G5@M%siA=5{T{i&}Um'
        '_}u3oafGc5vQ0Ls-#1nba?@{M54Q}61N2nX-<6PIX+Y5_$aQS{A9}d!+%TfFye}wGU|!?cI_A`=d5#E9+5w>sLA!Hb9+gzEPHhu6)7z&clP^OfLoyyk@z15X'
        't+)70xAk;F+ek=BwgeUPbxVe38h;vii=}Yb$RY96Es~%FI*z$_4BJd-$o`8KzpMNVhEPw-mRz$z0n<iZg5_K3GaWT#nD5?dE4#}X8fLAm>>(w*V<)Y9>8N_$'
        '6Da_6{d#XN|G2v+W8(96^clB*Zt+HG952D}6I#=(bxE>_Kt4SWdmW2G*RS7V+)YfyHwZ{BKF(^vWJjzI%t`%cQfDy(Hh$N;|KwPs%NvP$Zvi7fCPjbA#ca>{'
        'fY<-c9af8c=Gvs2DJ82n&;+ZeYzU4&NigT6%e|8T{jKp=seSOt+JzPC%Rp*<SnMZ94Uv*S7UlCkYdI5OwI9aHq#P)R&)>6d7*yGSGCJ3Bfipci5LTY%9qaT}'
        '+B6@>x(q0C-;MwmV_`ceM5;0{UNbC;HcS47G`Rdot%N%?Xqh*~ZYt-|chndSowdNMZSO&UmFO>A-r2UVx#u7~I~Un{g|g&u_0&Aqkqhg(^JTV1{D}yLm8pcY'
        '>uF82HdVkkIl~hBOh%TWXN5t)3C#Bgh1tK?k)uhb8$sAz0ZXeETEDNsE#AdZA&XdS?+7C3d>Wx8NQl4Y?%>8FZg#!_EUcO*daCf9Y|v_iw7bP@`DTurO03z*'
        'rLxbuuYM}k|JHlNt5xxt3F_N~65m}6u4?Ewl0ZM|tn~4sCXV^GzR?06AoNKLcoiu5s8G30t?Mq9gM^n38g<nOiO63@Q5@rCDRSPMh#pDv?5bOX20Ju6&eCQ8'
        'w&S<$s*FNWmFQFHRyrGKm8?5$!+I&d2JbySb3|xkx3|-&iL>6IOe*6?;`mg7%4q2~D44)Gv1IllEkjQ`SQxH)>SjQ0t@avPm5NM`%H}5XB=+9$i4y1VDi;|-'
        'o`M(4?OR?&a4o2*Jxj@2-IC33o@a{C@9imNlp-<WfR@!rZL%C>9BT9G`qSdN0V*#fDGH*mKnhmjN=ZkuW%dyiGm3i)WRL%$Gq;Eg^dVTkdu=z#$nE(}w6+?d'
        'KY3^0-?F=&hY__GOV~aBEC-Au<`3PqcS3UzXat#0`N767z!inYw7dgj01zZFBOuq144nGmm=J?m`3Fon(#5k5FIhesKafL`;<~iv9kvVFj~Y4Bb7&O-LAM&`'
        'KglpLh8`7!mrry4U>UTBg^TyB@M%l7-`kdF3X{>$_oalXTy^9*BX6A@PJ4vba>hbg0P**iQf~pP4ej`2trpn8y1*)}<O$tIpu|yy#jXL})3zJG-xV<z`1xu)'
        'SW#<o{lrTNpkSa;A|`Ti+v(?N()0sjHw9_Dv%c8qG-Ge4PrJ*adUDr>+*QD-xMfuV{)bU=%ZzWOeI^{^YCFjt8Xz~uUV1%l2G*}aN|~LR;NVaNXw#3M`R=PT'
        'Dtp9?@jVExv$mghts`^-u!9m#^XmbnMBhJ~OhSo78t^=g9!?;^X*6}s7FC;tA<CR#f_?uzA26l?BHFj&eMp0N+t{`CdfKx<Jfi+S>LqdCUxfBP%*M6s+$pq!'
        'vjm5Gh->aUG|Dmwn`cqbDV48|${-{itOc`=hgBU&wRw_<`F)q8-6WezFaMr}7Z;h7n@h^rECfFmGk4VU4TVb#&7OcNe*0>@nV$%0LaV4@^19eWJCKI`+1an>'
        '$UlP4+5c3VT=5Pfv+~}C-;w}-O?xF`Wc-c{v8s=`Rg;kDr&aDyd2X$0v*ZnY{3r+ekyPQ(EY_#iUJVEi!*aDp&9#j50@}W-iB|haXs26wij3*Hjx~a8`nVh1'
        'Pcp*UPKjE-fmNQ0YI~|gIFomkoYSMdE$+_!7kGAld$Dz~Fp~?Y24xtPCb>$n=gxef_pLGAX<jKADo5|#e@sA<>dKlqg0_Pfq=6{%b;NQbfV`4aNVU_+C-2}b'
        '4$mZx3a??7K3x(H)6^A(M8QIM80^<>ONn~TZDK@a0HriuB{(w%FgTDJD6jKoy(62F?0W7$q`Ehm-cQwitB%CIbOeqbh4GpB?aojqx-#Ozlu2~_2`oF3u{FhW'
        'U*CrEfdf7gu;;tIo2Hv+S1DFK<;W1tymE-Qy2>7z)q-K`H>xSh6FkW?P_3u(ZvVxtthYm;Q{fSuC`xwwzMcXm=OD+}(Zx5<r<JN@VCevIcY3Vvy-Z2d7q_0H'
        'e6fXc7F%h)Fzg-AwtwwskOfHIf25IgaKp{Ds)U;7fr)!j)f)x4!IV*?k%rVJ;K&yJOaerul>=9}BN3Dt2)@ncdQ;=_QVoCqHL6+@xDCajeZW}lgZv9$y{UQh'
        'e+iH16kz(42{C#?wigaW&8MfLwb_~_=BXwv=AyrgeY0+?NHimisRH}gixBjG$IMx_plk&4S>MmPPo=TEv3XZC<b_*2B^_-|bKkQy9i08oRcFHvg8YUeGR{AH'
        '?Gt%9i4FDhyJ4iGzF`A@OTIJ9!I_BNnjj=h<~3^OD=U}k1|YEGdN=WBn4c-^N;1hP?{Hwism~E9FoBDEW<4EbgpN#mI>r}~&JS{iA<Deohy$Ya9nTPpwg!>_'
        '467nIpM;1MoeXeDmo`jeOM+&QZ@eRmx&FHKia!q7O%d5z(RI|40AZ+=ig9Xn0Z{g{oRfA%+JZgTNM|_VKWz!;7*~znBa<g{uzoLXhlwxk5Ci)+d}O`An*jP3'
        '>!X$jG?+K~+5@0i$%#b16fC^VZ|&EvL^<6_5~z#y34tszwBULj&G`g^?sw^l7@CC}%^}x-VIMvg!%<dko7O#}l-HHe_2v4I@9>HPqyP3I$)cEyg|kKU7t0Hx'
        'im118R9(1=fCjeg&B_SwiyBMq*WzIUfM757N;;yxp+ph+Riun5$xO14%$X9(-}-Gl^z}EkOmi2hk|0!DqoS2uiE+KN{`tO>S28HA3b@5er(w2xrpyv@Rnz7t'
        'OzhZ|X4&Wnj;NKl&fj}pphtP>qu}bE1lJPq#{8SqNO;b(us)lT9FsN~4)9ETf5cP2gJL^JQ^M>-A_a=mq~>J)GKO&~mEv>9qew*~mHTer4fJcQTHjUi9v4MM'
        'c9kp|G8oyjdHyT`=bpsvGyZ&*-S4YoAkOQ|c3EF3i}Mr5<yj!QxRphHvJO0@-mpbw7Rk)9!m0U?*FVE){zlM_@cwmWp{rGIsW2YG(GsTdeMZhm5?r5KLuRf-'
        '91EIwT&r!aG4f&17@g*wtgjpD#-H0sKyvP7pVHs-PH1G9FKVDD4moMogOKU;sQc{IvP!kGwAed@l1eiv51k-J;Q&=Yj@hU=j#fUaSPN!(%%smrEmr>gL4Amf'
        'N+*Bp9q~kBHm=w)YF?5|i#KYXS<P7j$#_;IY#yZ!P_Qyv(2dQlNjdo28*A&>8kldMBdd`Qs0J9n#OU?&i*0B)l@kT=`>a!gw)mOJwltHdbdH<yJ3Fk3jHSP}'
        '3bsVw%1aIm@e1tZxvF-_5lR1asV~cNWL>&PjqP9SK_1L&EZ*<iG!y0&`b_aXM^`X5&2Nx1SM7JAQAqCa>mI2BU^O>pv|P4NC5#PJDBFJUt#5I#dM_SeHS$@('
        'Bp`W2Yg7=G>h&b$H-1WS=q0GwgcC7A-JOB>jvx9B)9|b@i{Qj7(FwDO;Fu5oFtX{bwwYljT1i}~WWK-Lrrx%{e(PCBJ$o#@pG1t6|G}N<Alnq5)%U0t)(`(0'
        '!0m0sg8QFwu2!HtSs{6V>!iHoK)XzN55?G3Yhiy~sH9`NJ2r05CeT>wsF4VCr8fCZUS?;!g{3xPYbk8P9=9Tg7yMR{G-2qGIUNAsTUTy1hwql);zHCU2IK_C'
        'KbmFYYq<kfKA-ZLK+5m==^GgF24og}$5o?ENt21+7=l46mn`LT@B-Vc#ZJ0ShsT`-Wce+acoSSWi*fiSUGQc<fjO)BGM3*=Oj3;@LVgB}<zOs=kpD2jqj9e^'
        'Y>l(qHick$6go9)gQ&lswg8(B<-pJKrvOj95nD*=ogy-$_2q4IgH{A;GMQv-oU{GZXNI%#g+`C8Ew#A@rRm<~TmSLzkxYbf75u<82^M^-5584}_}5%{>mVz5'
        'AS39WeaU_n!^K6hU2r&=kk{qIKTIw*w%TeBIvA@uA4zdcD8+a!*0Fxp=xk<*Vv<rLVnc~N9`yASmNYO*FR?J0T-W_^JPGAZx?q`u(e*Sw&)Yoa^~d=%0T;dD'
        '^_X1xA@}Weev$uBi+5%(CZhLIfLcOPG|MC}m46<EWlGpy55*|E3*d4RF_DSui3Ovd+-r=&-xJaKJCyP)Nwr8J;2?ZvR;c-fgp-jW-nw8b;|;6K)GS#8btJ|i'
        'lt`An_rd7ek*FW#l6#Yrr|Z$$)cR#wL28mc@}&-BD!4{|3oD23qqosmCo}%OD;+t?sG059UYyTR+LJCmTA8!$Nit62-*dcurvD_bknQy+M#yK~k^b`Rt<9T|'
        'XPW$4TD!h8fJs(c1<{O%_^vp(kCMu)Z)N}4B4%C3x35*Gl-FmkU=kRrH&+YQ)m1?iXClbpn46NZW8PfMsR=%*vU`9+KcPR@XcI(*H+A*84eedWB>0isqOJ0l'
        'g>SuEmP==QpVj_SU~&u;KQN*r6tR~)siFz?V8=&}qP-Kie}I{hJk#2dlRrkUBZ#LiLVX75gch{0qeOJN5Dh{Fo}fArnJ^=7<%S0;*}?%ffchTZKXW0=&O8f`'
        'h>>adxhLeaPL(^ZDI}c&xZXb;q=<we)3^ly>*~?mLD5xnplwK+z*hP0O2GB9KJ;l3E!5*~9GdEE+d9+q6!k)oc^2iA6NER#wRIE|+nJNm><EavRH5t140_l%'
        '-hwjapkh72za4IicJVmFzJf*hg6l%&zqN&_`5y|)n<Sp6a7$46)|WF8H`RE@IH^L@(N^FT)%xQTUDd|u@Qb7XQ;k+wqlQ4-pG2Uol0q>&Y<gxvZGZ6gn31=@'
        'xoRxsdpn?e_wI-wSg!~awzhV!&-ZsDaMSL^^Gf&#1H-QHE9(a^9Wa`eT-}7?6V|=6g~HvTSQ1wsIu{DAjz<@k5x86FXI7bx++>(<m{I;TLnc^qCwRMP6UFgt'
        '@9)~EBH7pTdhqV=fWx^hhk}27FN6-ICb7iCcDR}`rAfIH12fu0>pbP5J6Ahd$=$x|hYoAV+bGA|s^l{>c?+s4xl-?sFLpewZ!+<{eBTHMwKbecbJfe96$h3N'
        'DQA({!1ukvmcG-?a}SiUnC)h@*Q?liO1X{``-{;N1zF*#q}DLnM^SC<kU6J>@PvR;X@HXsb$cQJC@Jv#0rqC}3%!9|mo1jjOt@-!<<}`|6e+i5?^tq^H+dlY'
        '*KKKs#i_^Qy$;hVM(&95xNi0~*WAf{^v2HW{_h_Ig9I|@xAGhb^*N7d_Np8Fg=}G@ZoT!mWHp{-&^7)$l0=1>5Ub_WQPfmt8(-&p)cw!E$)Lhy-o9x|cl*5='
        'nNuZ*8)RYZ2RmNZKNJ_AvXR7HNp9)cPWca4WlH{hle>TvC3I!70#}^mhTRj{YMx;V?LB)=0*brfek&)Gu?7&@aHh<nzqmFoCDlg9UPkMGFi2J;=FLB9NimXI'
        '@;zjKY8K-Qhi2irw)8ibx%^e5AlPcf;NX6!#E1x@B|NMb>^ZJhQZT%Dl;2_;c!AX*7di4QuE3VHzhs|v(3bEqIMqO*w^F4|r^Q3EvYR3muv_&>&ASSz8d9J-'
        '`&shess$1)yy2h!LXpam<uoW1(tGFSy!lDAX-BUx?)cM_lX}%wdi)|iGh&{l#yN5S3}()}w&h36Er<HBoi+V43G((+2sTG<=VW-uUD|g*P3ILket64bOg+r$'
        'GeXMJ&O~o^=0M-()=8%}Zsa}Bm>uN&{LW=l^?LZMG@o$RpPpwW^=48kZAH+ugkkNlv$jVrYN~f&KcckwV{!7F=<=_#as}*&2sg8nzP?T$5z{95&al1o#%Z|O'
        '3j|oy0U!p9<sKn?uO!`#3r@)P&9q<JQtGSeTP=0-dM?p1!uoZ))b+ByAMwwCg*7&`RF6|E0XMTS+U7U=jI6HSV-q=}Qh0!Z!USotJ`Y)3^D8b<kZta1m;6?o'
        '*>ypTtp8_9hk`{y_?-%^r%GL!mq+TMX*yD~U_!&>SKsBE&QqYD-4Y>P6%omX^o{q=FZV<MPs+dU-ZHfvPA=K$WH3kNuC12_OiG`1RU3lX?Op<#_`-t`JQGE='
        'hZpk{=T9)yh*sgOE&i?;N(Pd;y9GWnVKE_|tHf;2FFr%-vNZ>2l}Q(R{rK4@`<OCXx-&4Ttqvz9xr?Zsr_;xj1>Vd+?V7|C74>hLS7HO!hCrM(B;5e`l5}+D'
        'R<%U3@#W?lrDtdJop&<)R2QXKr5@vkxg>^HbgxXVD>|9bsJ>l_&G|_5_f}px!j$!}Jns*%S(xxALiTlIIm+sQ8<OL}mAQFK>>d#X9>}&X!wwMPoDzmkQBt}='
        '8$hKS&FWiFg}^+`eN0<g)^&>eRXXrH)uwy~k|Y7C)|gu0nVb_w!Tm1})2Xp5ub<`|(_1+JEBwWEu-jw)QvlX75>Db|dA*+!OrJ!SH{paww6NFgcS$CmCBn2c'
        'aS7sb7AMyvJ8_isr<Gu**i&xM7Suo(LY9r|)easNRcYBm;6zJOi|{b&<Cd#n^6YX)oF*VA-=99qAh=@bxZiij6x<i^#0g&`3N%cTk33Md1y|8tmT|LJH^a*c'
        'thavq%0cAyGy7Wy>HVjIIe_Lctqe0t5P4+Smg4Sim%QBzC&C_X%J(z{7w1M0H&NvvNyqOG=KU&YLfn?_<}!rOAT%(A@3O)XmVwW^xP+nq5xYS8gO!Y}tycM{'
        'S*@<EN5v{}_VRe_OGIWiF@x82Fw}!$ZhiAb@vc>L0*(<W21dZ!2yIkhZ7nl;1sU;5?1`#xD>EY8D(S=o+<T28f^J$jEa2QxIS0rU!J@1BYHFReEY+48wG!$$'
        '5F8y_p>UHHr%9iqLPALRDDfl3Joj=x0%Su!nf-P43(u_!CbwO!BCbTnc^idoeAQ)OOP-XY1fLns3UL)3c6Xrs>MQe&zKJgEA=rrHa9#9hjb&&vCBCwjo}I&V'
        'CUD^thjDf+c2LqIq@1&a6r`g#jjQjjCDM8aiTqZ{QH6*?aU|H%V7GSQKv8H=`j@d4cxOGXzo*)c`Hy%pr^)*NwFY(-QVCq<ek>x?@FWjmGv`%iUaPhQ9~hF2'
        'qL{&SdA3+n>-f48GCcqqpVBT52LFd81!uk2V3s<pk}{6YKYUh##y9SgyJ!C+bLEpmx)t~2!XR0zO1?{(wkKbg?cr+1VdgrjvzyJLx4H+p+9azfvinA?1`MHA'
        'zY8*DFUny`xK=^iR~`evgeh&OuB;jB45;-VB(xS%;v!9PcSWbr0rtgITy^_|(ttdK$5>1oTK!<dN8z>A0#syna?dt9AIXj2u~o9x7@tSXILv0QdzfD&m!|0W'
        'Cei9l^D7fae&q(9yX}k#E){AmG4~(LRIX1AiurJ+Ae!}Nl~r_0q;!`3Z?XP}{8+}h@%}_tVlz6InK1TtHUO2K*<KW}Ba-tiqL00_XBi-qN>9V}tLDq8_qatl'
        ')ko(TZfU%q<Z0C=(isuddL>&8QDvvWAn<r2?SDzY>y;f_v+0k#3RtUq_sHgZj!iR(d36w@d;h$`qIrvVX-dyYIqzQM!E!&znkhW+9uz6X+U7IsNUy|>fD%Il'
        '7Vpwzeg6fI&2BJ97Gr3$+fn0x8CB#P7%w#wr9HJlhKByqwKEJ^ufA4<rlnW~m-H(CQW)Z2&0W0iWW|K?rI0t_BW}XO@2Y`HZXHJMk<my<fF>w!>dvmEh->al'
        'GAdT!cmJPzgvVuj6zysoFG~158>6c+yS9W$)Z}vuk(6lgY*qJ2wu2CgyFk+H6|A61w5ViMm=*=A%iuY?c`+ZL2|q_u`RKeE21(NjM~0Wa`Zi~6(}>JOwm21r'
        '1M_=aQsEoAXU11TR|Cg&29bP?wi7TftoGh6sQTkogb#BTI>s8U3rK%w=I2RissW%n_Vl`Ll{Kd+8g>J3Ldhy8=NGlK#ZvgzEcFWiXvC;kB1MxKXY+nG-8D=L'
        'dG3z>qLJ_6ad9_jeMTL#F0?Bu#Zk-{KmV0TdOMK2%vo#-n4Gk9_4f^Fp1yN_y!sZjduo6gzE!8Lzy3x$g}nt6SG;BGdDuI^#pGos$j6AZA}Cx2^wQujCDs)w'
        '_5-_a$6snXG?ME3>7?H*Ht%SBj%r|rLMbTCY?LbbnNgSB7@D-Ux}sF?=(@Krm(TFbg|$xbY`aSHX_w89PjOLBi%=0Tdm;y~!{|s()=Yq9EhE>*c)2_&2s-x;'
        'A62l^eK~N;c7qWtvWx_;FB#Q{AICVbkoU>uObP;TetA=_0ETq=B@Z%QLHkilo<&uK#Ier~Ugc@j2bkLS-z>np&@te5uUC0f?7KqXG;BTJwg;1^uT$J^aWCi%'
        'M!t<0e`H%i_E_%cQFYz=Im~59Bi^fHyJ3-N4t@aW+WP1j0Jc)g^d?Ds+xpV4g2`l*H4HXYF|&A|af)CmyspyTwUSer^qqw{l9zc$|Er#F=4F6=Vm6Lmg?YNX'
        'aZJE9M@B~-VOZO`lxuAhUqC^Rm|Z9gf2cKC`jOfJ-f<35H}6jsF;^f?mt~8Nq*B%6(`QU8jy~?=`o--J#e#OY1EGa=-nvf8ksm}GMbbq!RiP@!k8}3K#$AX#'
        'tkcBJK1HF+^wwO>V>xS8X+)4cC;R{2u=({^u1gsXrx-zTn5P(_u&;&+AqS&|MExjd_eDhu<MPC_U;4A8pCEhQ{nl+1#W$<zRTvYIkd|bb6m+d3WmZ`6=CrPG'
        'A=047y8iqli=rQwdP{${*QXM-r~&y%P4<1al7+Javeq%2rh`*NvDKq6b>Q$f(H6}P7aF8|L0dPf*{o=l^R`7>ZM8Y)JxTVX>%rff4L@|I9AnkcAAWkECh(fA'
        '^4)}XNyC0dvZyLNmS;7p%P+8l-Terpdfz%LE8#Q5K@_Sb2^ZzHhu#Z2Q2V0iwZ0HvMIZY8<#>*m$?SH%U%`1LGU}0cQce<!C#Y6M8iQ1uhm9n$KAuuP8Iu!k'
        '%9ZVlp8MCVnP6{}GE$uE$W|Y)slGZzA65zE;%FG~mY|I@XqCdSBp<~Su}-=gUGsZzXl@A#?O)IKP?p?gGEtxO`Z@C99M3!3H+2$|Gh5HuyWdqaJfg{NO?IjF'
        'JkRStB`R$&@%h7u-YI8#xR{hPX`%Qbox=Gh+t$TfxkM^OcUFcfwF!hpf&1l?9L-xGB7Ja~SMgMX?Z?X}6B*{Mye6tps~8pNTZ_lXo3L^2tfH#|0Zt-j3%IA&'
        'Oc?xEoCle0wRHkiI$qni6LsmyXDVe@=n|R^&b?{zRg-ON0vdMKTu#A~Ro?M`z6n^Vn^|EXQ{FJ+y|4dfBDirq8nlNI0{MAuji_2T{Q1vAx1NcL+kQPkY!#-p'
        '6$mhCO{Gq71zdla`D*voKFO*qb&koq4xP%N@&^DC3=e*ZueH!So<Jkm_A8nB4&NEC!Dgu@z!9&Xruwr-*pUBEmPc<zuOi#LG#A2)&j$Y^SCF?c+te^Xxh@ui'
        'zxr*&EhH2ZyR}{iW8&o~=GNi)hi!9nE}!6i@6*bcXWe?iQC}^&c0AkxP0a!VX6kB+kff)wCDO16axqtGyPRubeSbiG-xW23nttC((B!zV^XqX%s#6cw_Bt>u'
        'CcKju|GQYRV}{but#lG%;wvtgm-p-I`Gv`?qfLV1wZHA#k2CoSEvu$YA<ZN$3<$lHc1I8o53uXoK2BYLoA7OshXwEHld`J*N~`$mvDhe=58{{_4O?EDqC}<t'
        '{SpMjfs-ba_xl@YMfmJ>mE}B;XPRZsaqb1TLtPBC%QajqAY)0g>csw3f20f3;9b9~xVO~q&wVSoY<zEI-|oS$=#sS~=iVNr)7xwB^*1H`CZMEdZO_SK%W_gu'
        'jfdiRqh(fpx83(OI8~$du6CNE`#+}uqN@yNl&epokXy0@P4I4Uj+9qBuDw0+U;8(+L3nTyzkSfNH_AkXEH7b#Uw<Nvl1ymrP+;jhHJT}|pQhq_R|Rkh&Y9U#'
        '*8zPb1uYu=t7*dbKUXEuN%=q1jBK{>SBa0D>w8}Db)D6uP@chhxUi4Q1$FTh$Ah;QuFP#sc17~?Yy}s*69D}L9^08lk+iHE$x&OW%P~OQBb(KI?^!J?KVc$-'
        '*x62#6cfKJk+)Y{yJ<M#b&;PKpaj?-2?j1tl3K(Eee{P6F>$Mm=p;**Bc6{M{tD1!|HCUt@c0O}wdy*r9NmOhuCA9*N9{YV`SsFC(nBg`+xOm<nOTm8Jx7AX'
        'dTOk-aL=y?uO__XjZIKg-z@sWC8v(kw4kaXB2IJIt-v)A0(vH&pm^UurZ5_yL3va80w(>&rXcTC%x-Lc!k<aiJHg6yN`UCe7PEE080&y^$n}fdt>VV&#CF&#'
        'hR@L)>BCHPd^v$M4v^Z4ru%3~Z}hzDuX<{%U`sIs={)oJM)w-fga@JQxy#ACCE-QJyQIXrjR(!OpA-Y4qkEs@-yYq*uQppO@hC6e&GTta6Pb?>u9LzUopNrx'
        '!C%zs9_M(55ODqx5R&;$Z%QjXoyw?v<KNp=W*J?95a(-_ui|IAv@Q#C`srciLGt%TCfJf|Vi>;G_pEBk{NuetL3k=w^7U#l7~eqsHMR%dAtkv{F$-^fP)`8&'
        'R9&Exvs$>HBxe?98@Ey^coxa*XW<ar4Mkmdixle2DTbb}JmYL#S61_X^d#Iyc+!;L#hKb@xIq6`ce8c4;uc5vgJ^ziO)@mFvw-Fb>m}QW@#4i~DEYc)^~%TM'
        'U$1HS8Rz|=2I|9&AH*D1yvR`io<T>-(<l782oHNgw)vCqW0r&%Q#7g4s{H*=Xz@IANXhuDD%h%!*)J*M6%fI6>=m%6D$s!i&GkcE-_=?RJ9Q}PhmRJ__zVFv'
        '?x*+&>&xS2dPa0rrAiR9p+R>4pPksWyUqDP-mWM(l?U@1d(|l1=c)upR@Z-q<vSZGY^)dT?LsjQhhJ>PUW}SRL;$S8?P}I?nm_Guxo@o<R%^2fR$3?cEb2|9'
        'E&5rmnTCsrj3nlpnM}6UbfW@vr#;nn`w3{d&F#ltsWKV*>i+kw#6XE8gtfJ9*(w-!efH0hK$HC{)=Z*aU)A&8QMDFcS;pkieR{4PpoA0pIP0r}nY(?Y%z`y%'
        'e$)gJlw4)Gd>{K%f9})f2^L3R_nx|ZR5j?zb?gg@sh4~zFtfeB-lo^uL&w-Z_Qq(Q@qZ>=v0$tan+BPysEa(W{6)if_sBZ4Cb4@m0=$uWpr?!+PvVJe+6qy-'
        '9xNF5FyLz@w<jnpId&FQohwh?!Xbg_P?XA$_H(#@BPaIE65L5VDP1Cu-=t+b|71Cj$W3IMMqlt$D&t5@Cw}ehU!3Lr*ME*ujS*ysvCSQSeGmO?pK=P=b(C?}'
        'R5Zkppbg5+JS`p~g*;}5of*qOHf^53j<HY~DO)=m5AZ_i2^mrjmK|4}Ou&?;Bse=N;ln4-@>5>Hq;nvC?IlZMxge7_)URL`K@2}79T#MUouv{!^#yDhb!kDW'
        'B%%m4y9zr8*A}H*(PVx6^4gTGTMbfNAMYJ;())Div_YJoHFZVxQvCIp7c&y+Z=G)zDdTbA^p}M26^kbYdEZOr97uo@{H*LgjNEk_1&jASZNR^NiGNR$p6dm1'
        's@yqtuD9XHp-D3ma;a4OHJZQu&h{tRi)LqV3V>x4$}G*Vx18s--Z^ItvF-YLdr#&mM*G8Zt%Ko;hD$MZ7VrnF5Qi2L_Ids$<{H^%hg(2Nr>u>s-RV~Ja1IoJ'
        'W}Z0@#CKQufTR3!NeTpNlKO@*KO)8Jj7xX~GuWqwvk(TsUIcLeCrSuRM`nxFYYoA){Wh+q?ls#Cq<*Fht)P(oX9RLkjSe5Vqt^rOu%{}$pWE?`*8Dv?D4p;P'
        'wo55iDYmSI`8*8Yzl+~HA+J}E-)-F8b4*>CEEKAR0{y;z`L{<0&e+u>*xR9Rh5N9JU}T!9fWD9Bw&fq4uJbam;7yX0%@APkf{4us&JDWHVlEIffhU|#Q`HT6'
        'z28t;o|&Q`D;`$q!@yPzn!p0~PehZBO2ulqwwx+kX+Q9oWN}V%?-CHHwck6F!>it8Rp5|<eE%s8Wa%i7?U_pr1GVfbXPE0(%d>tbJbK@1ux@e&zI8~U7zO)>'
        'F(V07%N*Tq*b9d0Ij%oAFwcteEiY_YTL{V>mZa|$jq4_+)s!W+_X?e)FEspGvTTvw%=jbr4*U$`&<wxykw-LP>`Iia-#`xoa~lyw2OU&ZMC%VVs$>JNyK{S@'
        'oaD5*uNsINIm>rSBUvkS*{FADfo0-?!;9C=ysKhWJzOkm_M(-{6X5bM&0wEfLA??|MM!JUT)09@c_<^ig0Hhx4*ejT$||)OZzPpdjr#;?T)@%|@?v9AIgcv9'
        '9GKaOY**8(ctwy*BqCRgT_8Y2?dLPj4$V6w5!(DjH6H(obqvr3cy$?3V%xd&6=&Q1ZGlHbQ+MC-?#~$vNSF=ZBN3bSK?2pve@|!q09pGw#hRp>k+U@sMPqdo'
        'et`4%!LTd3%Yz`kg=gldGG))^S%qnvSBrdXu)+Ox6>0uQ2sRviC>`7MCagq(JlaYF3?96orQ%tZgflu@HoyXbdS373ADL|2&Cylj%Z%FY!sTs0Kn=yKZtVMf'
        'aTZ<43O&nq%s`j;=y5-lK90Y6Ck229x9!RaoP$AQ`l*ZO;FP&oV&CePOo@_86y#)4w%u+t0oY?TiCks1h+cP-5$N|xaji^aJZrKVn7TU2n~or0ic82mE41v|'
        '{<vW^J_N}QvRWzZVCyOdF}EddU<Wljw7aav?N)|t|8}W=48oc{z~!r=F*hLa^<gX6&ypP*6|aL)VDS0fC>#kR+w8O5kTnaY0E!jkPXcLT%TLq9{cm=asKeYL'
        '`sCWcKng{wc$X=WSN>+E6^gST<+#X!5DCWYqMH|H-sWV!^)kd<yxmYV_IYQwQlROUaeGmYX`juHo{)BmD2eVW-tzpDVsEO>O#Oy6SGVAOBqWG6eC&U@3d~xG'
        'Tq$=Erzlkc6xD1O2PfwG%{)wh9?ZeHjjQtF*Iy+R2_e;<t5_|2)-QgLDP{Jl(t1nGu-rZjkMAd~Z8q3QMs$rSBBCdfp`or|C;=_xFbet7i#<e~G=$G~b<VpJ'
        '^-xOP&!6Qp^m~*Yyh7D~9wd`Pv$@yCVckh$my}I}!lM<C(ET@B)^|s)eaBqknE5l6ciEvzI19GIt^_JTfG6ak-5~(NRD@f>z<*h&L?-LP-tIculhBLd_Pc7z'
        'k)`1{vrnnX=fsARH*ARfl<3AvH2S);WxK-;*$b-xuPuxvJsk)r!ShG8BFRuV2h>RYdumJLpd%?H-$MtAW~L+;7F(MgK@KB&gjtv9wg;VvuV#KzKHM!2(2<Dt'
        '+G!gV&m>Zo6Pmf+8VtZ^`-Z3*jJ?Q-XTtr;sCHzUDnBf_p`Cp7hPhzwQ(W(D)l$3=uaC6Cn#_Z6uDtSfq&`Qqax*dCS8HWAqW{;qbJY?mgCtIY3-GNn{~|=N'
        '7{wDT!cBO<zwW!%)4OUTsaj!_6=dYLEH^fOTsB1n&qK6nBaXY*j;0N~|L*Nl%I&nuRsk3ocgOG%^PDElXWRbow2Ov_vk8Q+?14QsYKsKDl~>FXXLm=Np)e=_'
        '&vZLL&ZvQtIPv{r&0i$C68t~KoD?U!GtD})%0!LIbR<;rs21qQ{fXbyt#&kX%5K53cJ!J_$MJ@mCF-$;v=^74l5!hO_DKB+rgfRJw|>i<OdWxdS7||>k@!k;'
        'AlH(8l@`A;{H!=i=bnR4l)_mERXOXycY!FLwGT_6jyh<I<MVrX0Lo-xdzSMr8yLO=K@oKb@XG4S&n(hgUJT)qFhIRi(S472-A@NhjnPfdhrUYC?_SD^m&#10'
        '(R)}&)rxmw`-nB!s$9N>n;!v{(MeVsQj7^c?`%AKO&EbS6=%(%HI6XxQQF;qii-m`W;}nQ<ky2vyJ=T8zjAv0g{3bYjl;ECX_l*b|I@d9e*tyetuP)}iC1&D'
        'A7<=E6K6U9E-Q)KUpMM8x@RU=GFJ9}%ZF66$c6XX??j+3ZAyp!)Ho(}-DQTgH)qsJJYOt*?Nc6|JrWz>pS^OdJm+384)>#Z!55S9#s$WEdKO8D)Etd#AA5lm'
        'R1fkjrlD--*oD8ks<`V<Dj3q<x@Hu__xZ<k#^R+Kxc}4->^oPQp}pynPyWbhwYS>X`cVK)Y>tnRPrtW?DUVf-5A`k^^3N*iR@^EFmWzvQLe#(<P0#m1F$NmJ'
        '&!&IaV<1SL1=a{^gC2guw|`GDzgzSeNr|ZtQnQ-q9Ky7_s}OL4ZNFTN`puJYzP|2#Hb>z|@XC6ksc`SJqae%{o=iG>b?;)18Wp_d?So(EW%z12Q@JhFg(Ol|'
        'tj)5fK%aLW_Pa*12!Dh<IE(N1^b5TJ?dDCs?%6*liII%*^V`^md%Rw)&85;~*O}1mU(#yD4MD5~1|1~M*+xC!59jG#&KM~$?s7WY^)0S{^uPb}fB*CUjIm#='
    ),
    'instances/I007/medium_04.json': (
        'c-rip>y9Nya-{$3DG2^1i1fVY{?l_T76e81%rtg}9I$&vBQ5sb*FQf^PKT9NU{{^Yj2pBoHM_db$xDQXySbV9|M{1%zWVwv?>>J2<M$uG|N4J?^?&@o{cqm?'
        '^x@<8KmG9TyZ1l(U;01z@%`Wa^4&0h{mtX&AKw4xyMO-Rx4-@2`#<y7%P<VT{?)s8e8M=4>#$AJr@#H<yPw|u^8Lr3f8jHJ`1!|oU#CBK|MO4Z{r&qtzyC4*'
        '_}gW1ss4}u{N0bgy#M?ApZ@sWkMIBT?xzp_Pd<G1Z~R~JE93FaKmXz{{uefV_7@*MUFN61`M<yZ=<5$Z|LqsQ??1f%$GacD`|#IyKfL$r_|Lcw`I3MA?%&@3'
        '^!+dY;eY$_m%qLH?8E=@{{Q=<58r+N=Rg1a@9|LNNALdn;r*Ze#?ycB;sU?_@ZoQN`D<LycYpZ#m+yXimf!vGr=LH(`{}z+Z}NYBcBNmv`|0B^@85m+>ib{b'
        'ef9pQAK(4;o&T?&KK}VXzWVg*?|%I1amio(@blmOFaG$>|M2b)e|Z1Hd;fPIzWVp~AOG~#yYGMa(^tRz{O@1+_x|9&@zc*g{pY)1e*X6B&+g)f<hwrjAAjI$'
        '{`&KW_aEQ?{oPl8|K5N2<5z!p|I_=Ae8-26AClky$NMk2*bhIv^Z)z)=dZs1!9V@+mcDsh?8iU7^Kbd(!^fBZ=%+t^_0DhdKe(6V%m4b-d;i-1;;Mi8`Io=2'
        '4*Z+{{_Y2V*kAql&etF}^2^VEk(>JWckloBCvNN02mi0%-rc``_vw*+_vs#ES&pCm{Kxkn{Q7?Q_?=(ccYpo<<HvWu{PZDNykGzD-Cy3bz=v=5W87{1{0HCv'
        'gLVC_FYIyKKl{ONAM3m7Z}GMN+#W2~pMQGy*(Gi3vVQ*4k3WC>{?DKNeEsJJ=b`;}J^r`04#To7%Rc*-U-otT{GY|u#XlQo|7XW~jN`o6GJN(3{`$+$|MvaA'
        'z5nz3kN@$VFLYnj?|%5-u^a5$$8P<<|MF=&e74O$+u*-#?f8#>{cR`wx*vYKaC`BG;s5^!`;y;!-H(PZ`K>RyjDP-{fB9@Z{?8}h_3N(o_x$LKuIJ0%)E7RG'
        '*S%0X?bnC5EvNtDlYid>dHQABtFHEqTln{^8O!E@*wf$j>puC-G2~hQ_>D1Scv4V$^#i#js@RjFiaqavJnQ!D*@x`YcJ6=sK;D>IT=^V^C+)BQa)sE1>C-EB'
        '`tLa}ZVIZ;N=NPdY<4(dg`AfoUGQ6HtdQYt>Gac2ZF}|=etIDP^68;`{ljmSURoGW-!9`cZ=cHD@mm|mb+_MswoKE${q|oJu<Nh?a$S#UU4H%9Y}>HTkN=v#'
        'J<JZ<fBl#HG)}+%*YxeWd*N%p{%rDpczpVX;oD;vZTsyrw`rU0x9>aV-M{hI|C+bSi{pP@=R6O;-NUgA`?3CdEq1Ky`l*7pZ?|!r#^tw98TZ-7U;k_Kd-(NJ'
        '{4=NBzvS278*SJ>-ChbH_$}<yY|F1-w;jhe{PxI>ar^C}r*C(g=6_y_Kb3vhetSco0ImlH5FhvTKi<En&+VHF|M2Ebbw)C67uKI=T)@Ro;H|L532Wf(uVDD*'
        'x<6R+PvF!Gu$xZze4fA)FW|(`^!tjm6LY>SUx5|13-Y-Dd)@`u1=U53ui%wIqsAwYVIcbNHb@&!;NsJ;$_u!-G`pY~^Y$ljdqQGuY(pzNA-M)0C?Y3ptvIze'
        'WAUY*1^qP4r#3tTBYJ+p-dIv<*PezwAIP~hyCxFawXeV`+J@G5!8aGai;B(yJK-#-reR?>wQQak39Y|^5)Pw_yXRH{EvX+yRz6aCMVXv;MwD|_+@ad1G2`1f'
        '4RgK#%R42z;8g0(>x(O+Gt%-RdPYO@f#}rEslBmIe_rd>o)?I2CpMoahr0_Ss=IM%8HeJ#7!=lgahhR1aC^tZGEPXW{Puk#?E1b9d&}l7{y<qI7Q5**w5oGL'
        '%jN=ZFV8!ht~C~o)q)e&6bJGlFj#&lS<i|)t+#W@a)xO7BE04}wo9<$^VqFcb<e0@fIV*;7ApC)Hb^WP_KaFP4K3s5b$<ocDwWIbeg*l2V!NqlWY;#W8Y#_A'
        '1n?_z<FPW6QtPK-MTe1fgd{%>Nx6N)+lx~xs$tQH%BE0DsG2w==ecyA3RLEd5tYI#w$7&O7tk-@oAZ;jszEAizBskJQ?e?1MpkB0TBX>nJ1{iz1nh2%sL;-7'
        'PsuJm3oPS?#i<w2XINZ(9NV>7v0VTWf8n&td{QziY8O~Vk+3Xox#gD+<dcv*(JuIDW=)NC&#e%AV92IzcL7jfH}#C{CKk=bs@s}8DsQK9RV;da`!=-v;CgGm'
        'G|QP)YaJ)-`hxPw?HN|b)&`Tx$}CJOVAEAhX0xgxntUi6HT4be>K8oSwcC2{xYgl$mLHWXpI2~~$|j%c*xuYRxyFN{;y7T1bk9p~+1Ry}QI~q%1=ZTMDOqbA'
        'l8Tkr)>uwx*LKbNaeVPExE&>{d!$rP$ugYq*r)kqcp6&9`9Qf-ze`6*s(b?0M$_u)O#$mLU5%R4)<~_d^MAXYOJ)@v$GvA%=y6<uO=zcZJe}2Vmz)JwQR_Az'
        'u(}%{Jb%J$8z7Z6e*xVb?^Lzjvv%mK@d4{lZJ84uOA$Ji#VhXSc=>F@Qx{?BYP;6_imm)z&~w5fo`79@7Fc8XK<Tw%J`jyv+coQx-!psyIiuzF-xjACvg=Q*'
        ')5{mR^vbATz^Uzf%ceH$(|$Wze!D4F&U8L20id{j7nF;Tls;ZCXQ0v=tB$R)_I<|*^Kop>$D6JKgrr%WQL}}K6@DC7DSp3r;Bpc8z_Z%Bjo5%#s{ln!>id2H'
        'y?NdB1=f+$xAiOg*zs~FJX#4@ah2xz`NV+>rfFCQD0)V8Q$Ao7y@FGfR=3ZxDQon+Rh<=|xEj00q!9Q1ej1i_7MwB5#!5iTZx6+mUp{a<o9@+`(;kZLN!!0q'
        'bm}-^l|3UXs%e!WvDr?@39aJ;-8}zHp_A1DQuQ$+!xu`udTsc+2y7L#Y^<+=E`08m(Pb7Uw+Etp;QFqzc{``ndhfWXv%u~~O6xAos-bY$nQc4EuQ+W4AFv(?'
        'FNuV9UaKf?iAS#uuk<aqERSP5kG7Ow=k#`%t|ls1cVf9K6k8jO%iDLsiR7+AEF$m12`_j8cg;8K%<5~{barMOcv=tlc~q`^X4%*Y07cJ;I<GkAS5WAT%Tgx0'
        'S*uULI)5O)F{4%#o9-@3XU;5|Zk%4O?%3Y8!0Zwp(OVPdKF_EPHl1Y?39VQjk)4*3l|p8Fej?P5;||q!Vsjftsa6q4Wo5pC-&HhK)V9lKqEojGuRv*KcPFKm'
        'O;(&CkH|7^-DW6wY*yltb4q5#9!6FsR-E%7l_#oht(RtH(s+9Nz7hWcYvVL5G!WSd(r;^?M`RhZXsYz4vsRneR(RK}6yx+FG9oLgGU_dx+b29)e+A7$G(9aJ'
        'Dk3n{$ENH0f-}_j*BnOHSiiuUr}4C=J-72~QY!=>xSif_eH&(jko4N{E~!@$J)<ho@<Qu^eA;$aQEgZRvH6<n_{2xiyl;8tESl2mf_?!PH!Q5i<M{URg87)`'
        'mR=WFjotG`X5E%PT(4Zi<b3LaLep})b{jS_@7S{Gm~?XcH6#|x51_cXI=<k0t!j{}ri8>wz=|6YyPdZf?CuNb6b`#7C+uXlFWm*Vd)N0F7TpM?nhPjb_FEQQ'
        'e|u%r$BecHR$G2dD(h!K)gvaYOa{eWY&y#(4qPMoyd5LT$CaxB&8bz_x;^6wJZ)KCJ8-$&wEV=0Ds4!;y5_V>yI^aBN7Oqe&(byYI8f7R*cw>f0<qbuhHBrA'
        '5q(iA*d3emne1jakyxs1SXeDUWou5Y`FPV=Hd%4qs@qdX%T+VU<>DC@mLEiuv(n058;C5Mj!Di#Hg6{|Sg{a|70w}fds<#id0rElEkn&|p(-1zx_O=R<oAm$'
        'qpin*n-Y=?cflD?z^W@wD`;F+IYPp!%ZRM}uGw9+;nM+9%O(&N2iIG@y<@8=AGjDLyCx~M2GH_GK&n^IJGSQA_Z8E4>;#DBl{)c0Zn&{YuYHb5vz^nNO)yH~'
        '6?dq%8o{GIPi13m#DUW5f_#$FCmzR^F-m54(|D{*h^EJZ&MB?Z3Z~gL@XE2Uc~{3RNWZO(MR->nC}Omn<qcN1;K<a7*sVAdjIK9)dKz%X8nB{5v6Yq++TA>&'
        'YP4oGx%cOD0l!BReU1D-=Q*dh8z9&vq1ZA`$ucxX>nK^3DVaS9qG|0FSRrx13h$m*KxE39LvoirpcPe|+D&yqBMyyL)Ec;pRr_W0;PRg2QVmGeo7Z<~&B}G_'
        'wfy=8Rwj+7CW(h-+%d^e{GMT5V0TAC>r}4SW<+*DVo;;Z=k12c)~Q^5wq4=GW-AIKI@O`E2osD_pxQpgqcw#^3p%5V85CzUtt?|M+3lKBE2?ps`B`AKU_{-E'
        'rrha%-HD}ijfu6I5!nf$_%2p$&QNWy3vzbv&)Fi<n!kWX_=I1k{;1lmw_M}&j*v8!l39(dTg$I;dAkEc1sCu-MCk2Su~r>aTMDuHcH3~v?=-Atu300l-5EA6'
        'yB$z}0^P6pcAHQuKOw1x-f#JJPWx=TUK@56&0W0W%yYuBj^iq2KD~3=9U5=HfFh>-UNdGiANT(Hj$^yKZ&;igPamRD#BprdK($5S16EpXSl?N2@rcPUo$QvO'
        'Mda-Rm&+>6tkuJ)CL0jz2}zj=$*B#CjuqcNU@=3LjoowsmR~5g5@5Ovo7b6-mg~*yYMwy9fG&0`7q0Ka^-hGQJCmw|)rAx$Pd93QHB9$3Jy&B$X<77sD<l;6'
        '2@VxsKn1N^D<LE5$8otmqYl-Uo|acIdOjc9a4Q_3Xl?3uBd4L2Sr=GiXMt6O54<iU=Hpk~z3F;wSOGpz)^U8h*zMv#ba6glW%7tD<CM%Q0w_);u~_qGK@px*'
        'mT_8M<t!WPKxI+-f<`1BWr0+u%6#mm-m#ULkXYUbNehNZ#f=kc7NEF&md#x`;azgS((8h^BP5+!-GU*KbqYuMBc<-z1y(|3)F~V_HLZHr?D;(EYh5@lZr$1m'
        'IAQlGZPqybSukA%U9+-Yf!&Q2_j$)><b?H&6}x8cx%KM!Zjh?kMVNErvXS<EpYE685DhCK4itA5Jbwyp_oh4Z6;yB*bbR1;Uh!S#cvf#^RNS~>yD1buU1$BJ'
        'P;EXanH7bQyb{W5!w|_z+lKl06L#%+3)QjZjg;Pw6IwPT7CS8vS>C6i)xx0YqSq>i?ON4~(3)R__M|$f?%{ftU-P<IN~hhF72iJB?2QDfz6iTb=<PV+#d5!9'
        'JEs+>?d&v!wm6&6vH*%^ZNqDt>eZCa$O_p78D7A}!*uQ%Db+<TcZFg*jlf_x6{pQ2r8T8w-JP#b^SM~&V@1Jqb*t~~ZCG3%HQVFBP<6+oj~DD{c@b1DYolw{'
        'IV5#YbSlCO$6ja5cnO;>A6G6rvpTl?cEK5A$L-oRkf95Qm6;D%tB294Pry1x)P>L87_E;P&E^8^+S9NskjgHJ1J?Ni*Q#!<a1Kd^j?Gphk0>9IswRBk0))gm'
        'P<i*fV=K0EYG<P5x2NUS(eeuiD&=W_U}dIcy<<{$aaxugkX_p^=<fZuUx3|&kaT8sXI7uerYn6LT7H#L1qKKwg14m|MpjfDuxvu{+j~ZKcTRZmc)>neuJm!k'
        'U&e3AvSnk{y@I|Aavr!`cO<mCiA+VveCi&$osZb9N+XnKWoy^?4-_}y(F(^2Z*N|A>30!RJgk>yr6HxaOFW8r0{K`%UEH>-a-vgNf#_njofUo@+w-1)-Si6X'
        ';t}0$1yfev(3(fd@)<8^6(OaCUVwE1L$O$K5kof1BD3YprYkoqw&t<oE`D#s5Xp)<j4~W6*5&_ws#i@zG@2bBV4X=-CaczJ+=e+LrFLfb{C3~+ejHb0fRG_b'
        'Rl!Uvdls>$dr(x3mRF!Pv!X7*uDyUh_q=pJqSg$PEAT1pL$!L-s#$>IJe<%9;Sm+;$dqBfz#5AK)+$nJcOS<Y!u3U*hE_;%njxLf&U^*ccvf3BV0CdAk=23`'
        'm8&&7Z_?|<UNoIS(a1cbBIx}&r{#82b$l16)UIt<+)iS#=dFPgW%%8ftPo?ge3DYjxMT9l?6eL40qbaa8^-DOJQ~k=Rk>Z8l4VHYu=3A>oI9sgIyT!k=dX%l'
        'Tep3@;KlZUR!jT76sy?V&w_joqxy(UR!CZ2x;Nb!d_wEBVZEwbYa<Zl>{VL<PG~juj=KRuuZ{~{1J)ZBXD&i3fk%|HWpt->HZs8>=i0E!NNCsAh9}OLtEf1&'
        'R@-)#P2aE&UcVhBdtHC00yiGJDJQ&r(yMhQRpA(s<=wW+kX38-=7h}>nTng_(wb|xeRExQ`ozNIb!4{8sog`Fg~{#m|9l{tX6Kq&MQpmERSt>uj!AWBxs}Et'
        '$xwS<y4tQL0z(nHW6S0Os%+m|nWdR^21R~Pz#7X5i}NeC!q0+ynpRJ=g1J~{WMxLe4pyHE(VU1{H`cVW#*)(R)cW@M1=d4x0~cV|w(Xucbi1r^!&ZLJ==R=m'
        '&V<IdPKWO%nQib1PfbcKo2=NfsSB*4&gm5`)T-0+i>G=OA#&*&ldd<sD=D?+pTIQ~jv_K5E3JKBgdvjUw+k{Hyk1=E)(Y<zRA7K$cXv$ewC}wbrW@|w1^Li='
        '`{4C%4VSYAMFj$fBAQlx#AF5dKnE(j!XjtcZ-!I7tc0_`@=i$d87pSBfK(M2rB=KPEK8)cnuO$u)v*<x6*p^`-06H70u<IpAR0P_BO7}_s|cXD%bm}9LeeU;'
        'x*Cm1J~?5BYCDt4Zt5Ld`B-uHEgu@_8&*l@vzt!Ci#@Bqh`Vc-V8zxUnv5l%JrY(qLc;oSTvU192dh<38``sa<&BM&yB#4Z7pSxnlG2>3<J-OKt#8BfLvc0R'
        'uvvWIt~g*B6PboqiA)(XD6BE0)XLul_RaaHL#q^yYeva*o6x=p`&_dk=9pA4->{K6r+2M^Y5<DfvKh+n9hWs)t`TFjSN6(#>$VUEh4q{;<BZ6vL(4B#T3OEt'
        'YjkSu)p0(@v1J^Jt@%Y*od1Ajla|{Bor^*Yk=}S5TYk0SUF!R;IlT+2ePSdmYrvx24b`4{0oGx<5|mcGYu2m-gVmT7KPxG<VtGV4kD9eh5)!+K#&bd2t~g65'
        '%O(`tv&c?uaLMeZ!>EEMP#>i;!wax8E2Ago1AVkyr*zh*IkisXsk&cKlkmB88<2dC<F~i%a^{j{7zwRal*~$q19o>DxOli;hFGzc7K*zqSPR8zBXdkFztiv<'
        '{(wCXC#)DBcr{pUy=`|BL}QmEBu#l#p79F4?4@MsRa>ae$V#{XyEYDV$!D`XqV7+a&vBd&x4iDosr5jVAGy8z4|Is8CQj+=*h&|l1$IeJ*axXpJny(Bheo@p'
        'VPR(?rCs<uv>J%4c`n)0H8t0;YP(ZwBa>e3k|$u#?w;qYytXzL;awR~xufN-aE5HmfuT=$tiX+@KJ$F5=m``GR^P=Vx>)8@<+$M@TsSgBNUSu7=0wIwHUbB0'
        'gG*+eO;^zquzHKrDzjqC_$+9I(rL}N?=8Q>=nS;no|U3h{R;9KBl7B|mEGMnyXy($)4I)P!lQMZ@H_={)rQHZHZ1HWgv4%o0#CQ+vTH>y<-&ADu<5!NO-D$o'
        'oMCZ=QFGq~#S)q9rd`mP)hG7vDw_P>DIBdaC@kZ?;TbL*tud?nHmqja@9l@tsc`-6EgLJG#M1MDQeZl3pnGn`Lba{sgcYmrJG1)YK$H)M<ca+Py9A`Nj9a(X'
        'al&hlV=Lha+&=F(!`XJPj)a9$I<3a8nO(aLb2d)5n-*bNX}M){0e8)|v;30Md=4Y~eM#x<y5mB*<yKT2u->%FhD%nH56Lxl!KDYHGY+Fhs^jwt6KkU|vAa{U'
        'x?8u_TeojK9}DrIxZQyv!=%)%J&vCxyDN^+c!lDr(|EG%n7mO}bq!c;y>pr|i{^<iT|NNCiEedy$AM?5eXWhosg+4)voqts6A27ohCg4j1~TN9TSbSFeRE+S'
        '|AdUFrYRmhEw{our*|19H~R#-H(f8y3RPNJMFfV6dBv7r*Q_Q-rZ+z444qmp=8)VzKA?!Uon-^joDqtxF&0gq_Io=(ku!(Hde7+Y?zy!Zh^&M-V3))JE1@`j'
        'ds1rGHZ1JgobU>Nu&SF@UFek0tXnIM#B$<@?blv_-NYr!2OqFrnADq=+a(;5YYda^60rK|kcFK<;kezQ@!|mrMS#^c`IcuW_sbBXv1|Z}Gpb`NoIzo2xN<dX'
        'oL<wkU&}8NmTrV%eHU~#U9o;dr5C5StM9F%x*(rd@HDsZss}DNVu)nf!~wgBP1oAw_tLXsD<2`bt6y-U(6T3`chmXo?$RtDOQ<vE8<w>TEblmwPw%)xG*&o3'
        'Vf`?=cGhi%Bc<;0Ex&l0kG0V?yJoy#Stc0$0&*rYU97ZfR^n0R1cw&HZe4p`r3*({jZ3@f3A~!b@<l01&XZh9;gVU#{eql3r!^_BOLuIxR`~<hEJC{pCmc$^'
        '32SoeJ<q1tuI(FI`3#ENQ8K%`ZFiT_%Blk>a-Q~kjdOcGqSp!l3Tp!&u$~j<H+a2+RL^?gzZ0U#2dcFW)n4EYRsJim5)cw=9;C8t8kgOHp@-sfO)xID2dubt'
        'YiAzEcU?e+Gp+98lATImu)+(Iat#toCotR&R$KEq;awh;b^=)415sK1f_!vF70CUnp>p+IP_8f8?bCiOo3>rY2fAHw>1nxDeHd8@+whF6*z#KgMNqlADOMw_'
        '+6+Cb8<}~XA(QHN;Tt_C>=u!QlxEGgZtEK(QcBP0>8J3kL$PHH)!HSM(Hq@AY8t9lx^1}ihDFtfQ5U`TeBjiStWe>zWwQ<MdId%33oM&JWO;AHr>(S`+IHpg'
        'iZ7VzWoHJW+wFp@9Hdexhs16oFjVQ@UmuOf+Q11rP+5V#;0nO7YMGDSbR3^CN~Q?$yPf$2a;A0{VU$`NLSlE<1v%%0R@543Eg{L!x4h?sPb9HeQB0~nX7nzp'
        'SEu#%rd3(5pvuCeCnSZoZf_?tH8NPOS(#4}7hq@h3ob^<>?WkNj}bYeYj$Nqa=Sm_6BQPALL9ILB4IxbD>#nxnR(q>Mr7IG1Em8LR!F~~(4kt^DvRbCgd}H+'
        '$lL7!t8`||XAwTVjox*~w+kMvr(~`A5m_M&iVRJ$>{^g2AK~-Galo?an&l(&$*?Z4yLZ7gL$~d2Dp%=DDm$}dQUpq7CA4m9vW&L;UO^FTx<;PB#r^|UBTCjw'
        'Gb;)os0k;`r!Z-44V3O%-a)D=)ADW=+nd*&UEeR@c6NOci_o&kiZ2$sS&hZ%)7ukv?JLModtRkiZMT4^`w3jpsVRigX+^Q=3gwWL8;Gp2_WkW(^<9J2^5GAh'
        '=-Jr3E7$EHRVOqyqB9yY2CMD04U674d|IkdW6Q?QWKuQTHLH(N*|FjZs9aAwFR~mdWl!Rg)r}8WHXV~w)%Vp<IKEVAWz}WH8NPx}>ut@m`WmqM;u#hhDz7b@'
        'U0^ru0_$0Eem*4DQL^V5B9)bpSVe)Tvuf{BURUGPdKZtVyY*HHQ1mBovF_Mvsg5hihzeERo-xTK=Qv;|oCO&^0c)&r*{Az;fTHV+`Y!0K+AH`=eGzturmuni'
        '1iH?s>iLGZPxHxV%I6u2&`JO*?QVp`S|zbq#w?nP2@I_bTJ6Q@TPG`BGDxKtCfDo&>uGt7wV^#7j_9sj{WR>MxHRqgU5(2tM&6&$H>}A9#InH$?CwC6GrRt2'
        'y!SS&<I5F3=hMEw-G`);*~*$@a!nwz-ms`eb6ScIiS@o=zko88R{79)tdm%7f@o@b0(Z%Ltc1hJYJ3HyPj<`DvAJC5_S+j46}xg>JaXFFsEn!{Etk)v*Aro@'
        '=3haczGOKkB-XiPmxSW((3rE_&x$&ZFNW*OV$oP>P;F~0nk%1x-3`;(O&pRZM#59u_f`~@>y`Goy<d>`IH5j3p^M!regf9xK-Kv`hR*H1dv4hzB%NKK;c<M1'
        'bGy|D(KKs{RgFPnm0q>hDpK0j_pNnKtLYtgpVHfRLAf-ZYRdDW!*n+>Dy;-6SLTjPZ=@@9Td><vvesNW?UJ@#hiGnZ-`ll|FrUt;6<(M$LTD_jIDI>{+pg`H'
        'SapR-xz(|i@C2+4jL5D%j_szL&<gLE*d+~%x6U7LJ`%pVZ)o|2;%4WVSjHe#K2tu6>lawz-SaPt+n4y3zum33h(W70(Rki?#9zD%>h_?pqF_49rY^YHHoQ~2'
        'Gh|X-1J^$-HlA6WzFp*EB|x>!I<-D6SE*>6(5c;X%eZlAjkWE{a%Ov?-taCOj}^WK@<B+NonvA*h2qxa|7Bf(brww_W;mq}T<#N}FYX)W+%KqUs+VOPitj>7'
        'tudr@I1enksV=y9d_WIG8BY5>!=2B1ar!)|mz4n1S;lR<o|M*PmRqR8!dl%0*0*6dK<M)SGud>vL$xP%F0L(3?Ir?4_o6ATFsTo$wqnnMXYm-VMwqV8J8rEq'
        'YK>88*#HzRNWbeIrqf7ak~5jjDk{y&N=mJKpz;b%d)1-%E+-Z{p*%lvh)>6e&h(%-Lu1l)Mn%MdZUxhtXSMZh*r)jvm6Z0TRdKA^3^AhDWkh`uRxm=s?nX$S'
        'HO;U!FPe)Rmv8k9DL*T|re{<{ZFs7Aexc)p?Aqh_iI!0Hq2<l0Zgb9vESu8Iu5H^{UjvPe5xFZVwKl5b(uqvgF`{gC!KrpYjm$5w5_Z88-FPhH#$`S;t(sNY'
        '*iB8VW|>s2we74oF0)}$Sx?C>!3izDj3{TI@*3OleDVQnjL1|3gTmTCO6wc8YuE0AW&w)U<{RE+oNjG!NM5(n?h?J`90}h(Os83;)$QX2hsO8=_4yT->sxLY'
        'oJ!>zCR+!oI*H|yIB?hG_YPKDHWZEw8I|_Uldd-JS8zr5st{|qZiG_SVbrBww<|6i86jb9lxEG^gj(}GBkOIu3*^SVIxb}B_7%Fn?m<ztLt`UeG~J2i)C;h?'
        'BVjMi`f*$+LSnshdbek_oj_!|t95Jnbxa!38<sA7E~0OEjr992h^8#@dj-REI)9*7$E7!|D&P|~;>L5=tlPU%vc3rI*=@>l2dkCduxQqi$ttP~E;yHerzMnK'
        'OJvGW^x6fF-MhYf)7ee0;FTuKH_3i`@3>GS6uYD{%24uY9il1CxBU4PS?88#LtwBh+xM1VN@lGR80_xj`1#Wc%Fl|sDOS#AIDPbd&RKEJhRJ6%ttt>a)@PDw'
        'jrEMq@T9U@BB3>w6V|i{Tk{{VY|3+cTjF<@Yj-|rxpg8_u}rG&SKMDgK3MTxRIVbtXd1zaZznR@H|L{9rR9XycfqrC4QE2NeXN+Zfe}5eb5Y0?kJr&@?2_`_'
        'E=fx5?w(QUg2!^(_f`v&D(6>VcZXu@P;DFKd57t&H?Pku%{q}OXN1H`C`>HN$|yrWBD*#zy#SxI(jwv03k16xEw|EoMkhk1Hzg#NcO-lxJXjW$%U+uiJxzpF'
        '2vT}+$D~hsElYLVl~(zT5y^Snuw{c2+9fF2sdPTOws&mJSI5>WNL8rFrDMf)Q@L*6hE_OQ-W{2&>I<+-pxQn{qAWusyXh>j-aEd8&X;o}wER%Ai+RNtOTC(H'
        'UVjn6?}_gHr4Q4&CM&l5S~gbESx~XWqcbWmUIUg*zo3!2;E6LVF7~Lr-G9J}%7`rEK$M{$k@c*&gVm+MboD7Lta+%`vO&wO2cpJoK&&wukKLV+SdE=i>p5Xj'
        '07VgWz6yqDSS=)$Yq;h1ylFnxDuLldSBk1f%~sGgvs#kUoJ}%sSKpV?u&`d5bso`qvb($ulkKMN`5QS2Z|@oP-tp~`uu!pE&UC)wyz8$>1v^&U3zHgsNS+AQ'
        'mTm)5<u>e3pmc?W_2RS_r=>YG+THE@D;V8{pykh^lw0$mIOo2h727v_n)LF7IB-qx*siUPyG3MKallUC5oMSYTE-dC?K-0j1&>x5jmPpMFtj#au=|$xHDLKg'
        '!VEJa%ceH$DcPx#&!>0K-|o(5Wwz~3B{E$@YQ25twbhG|<QWND=p9={NohXhcFV6ev{pf?FC(6Hv^-0&`br*=mESWe!YtQ{O-MRg{wzS)GA>N2G{w630*X*v'
        '+D#~#HGdpiMKqoaeakK5Ct!CMr*;XEsjLx`on2o6m#n+@_wfPMnB&#mIkg%Sk`{zcdCGq4vxvN_Z`g^=b?XhUq4hpp=JPxG17*4Q_Y3F{O+NH~dtT4T&JRRZ'
        'HCSEKBCKZO^IewFziZx2Y0~d6>XY71X0y9#JQd6}v!{deHPU!)S6t>i^}8mmnf3C#bIDpo$*gb^OS#5qMGV=rssW19pFkshL%ZZKy4|C)2&dM57`?Sd>(hMl'
        'p6*wT+^;Xf3`b1bwF$}Xjmv8Y3|3}RYQ1~j1JMaou6&SE>x;141>bFkQvs*+cK7}(Qlo2+V`~+nxoe_RN6Cs<1Km3Qnu$*N9LIJ^C?0ytrp7o>sLrSYYq;l&'
        'dirtPs>mfnpHj;kEq@(1((=QItm;L0@q|Y!yl-gbuK~M>MUxMSC1-ZMo%sYhi>4X^L(YxMa&tm^(#Evsy#hPoIJPpkp;gqd$hmoK9iS+oIDMj7uHAhBcNr#I'
        'bs3TMj3__jbnB7urqj@R+wRRGm!}1UiULvHwqU(^eX&btUjwhJg-<<>TN6H8eo$@2OsYP^BJ)6$GfHOJyaLN64qSr|SbjaDd<H6Y5=(~W`F9=1)<#m=cR`=x'
        'adA#~yYSgEE==A!WFgCWMqT{gB_4%#%`9Vp!ir7F%DR9I*TAdefPHfzTGdOlYe6cjn#k1JBD`kKX`yVop(42cuEA<o*brUv3ha`$-CG&3<qzGyrZ%j2s#kvk'
        'x7UW&E2F%9NHT2Q+D(U14@9j6BCBo<^b4@&i__vvvr8YOV);=xiqoE#E`GO+A(}pB^wp!~p2aJ+H>c%R-8Q^kZ+K19>aJ-%PxPp~i^Ou*ctLv`L+{jSzm{?P'
        '{+fP)H3rpI16KFub)RF>B_6l4>+d45+-{C{@hh-PF2M2&#g=hl@<c-<s}3Qt=CNYCdkvgA)9Q(Z$?cQht(MkpcWCTGw{IVyV0R~_6(}yP2cn|Jj8>2p5Barh'
        '&Pxocq;O;?_q)ad!g@w@ch}7FBe7hJ5n0tFmLeuTU(+>fZS;KUrdU={!=fy`VG%~D*4Q8w%eZ4wx9ry{$_LIn6l%hVF7~9d!V43t8mhhBm#njBy3nb=f_zLe'
        '%Oy73g{NT!B$l@#mc`nJKh2Zj5}?xZ11PNOP;58hg#9?KsXWhFZ)k<D0V{SFSmDL#UHQPNX!-2`g=Jh9log7rbmMvAS&*~v*)Dkn)*+he#P8NTN@k^{<t@y#'
        'YDDm8cQdKFBh&50>BVD4yXtl*0jj-ge8AhiXmTDYl@EWQEOve7`~fQ*rn@*Fu$!`CyD2TVY<7WVlNH<Dg-Q1<@3ZY18L;?#!>(dOai{ZDQypLIM`TrZ&#kef'
        'v=bW3+J-}8NU4=iV#!Bs*KFU=TH1z|C5PlnVslN$v7Om7%8=Onv}^0-c}25sd-uFg@yKu&*i9F3&6Lj!eaWo1?`t$ht9YhW1=Q|F7?l|g(dfG%pPrF5Mq=rF'
        '!am#X_R;ef!}azg6rzHOPW>#fTEOa@Cq9>pmcJ3Yw8nNp&eic<t=oKDxnAwsZTTf6PaGd$MFk>jBOkD$lF~lat0wLFdFb55ZoTC)C{7$*Q3$8h?!JJIkX&I('
        'bIC}l)><~*skJvOGMsaoVZY#1k&8VqA+f?MquZ_FtmA~`lUj2&Mzd>^(n1HTy?x$s*O>H_><Y*<%i`27jD&X6D>!xTxn%>@wx+bQ6A}_D{1set7Fgkp%YGWZ'
        'Iucq5g-Jf_`h4O*xdRq&Pe`mWkg9Z;?hKTytd7YU8BteQG|M5m9VN@hGP;Pi-Cg4MD!pjz0`5w;gu0}8ZFeW7t&J1v-SgXLTz0tLGG2t%YC_Usy4%-4xp4i{'
        'FCgcE%XRmTtsh30G%hm~IP`?%i9lr$G@d?A=#7iPnr~cQqdUHaOLlQqY=w8vtudhTVy&5#&^s<}7qr$leEQVynylgaRIefsk}A1m-6Hb5jcJ!u$K}p1D1E+R'
        '1xRVLYCEg0VPW|-t?Y!9%<^mB|E?>^n@eWZ6{pSi3+lFtwfw5%FVa3(8>QJ9YrqPxj?2Z0t$7lQ<=4EnjDgB#F`}N5ozb?lTAEf?2uPJ7KG4sCvfB677?<pt'
        'rj^~4754!Ow>z;Es<5#90#R!u7R#@1*a?lD+Fe}ZvWMcQ!*n_4gjV%o^!CnaH4`4KqRPnHNXxBExV|4o*Q8`t0+*~TTCd%m6<dwlur;u{h~qdzYPWr1O4i4S'
        'l+G)*HsE?IGa+eBacOTp4SQkIEKq5^Fv*z4^HwwGn=m3fvoOh!Ni~!P)17w#mQ7N64W+ZDiB4ALacsq2K%ZYQ)Y7)Iih9Qvds3BE9lsUNDa`<(TgB%53aqhL'
        'kl`Y%N$!_V^V%+;)0{a_>31!Uj+R$s4`^iql~xE)nR9J;vCOBeP~4hVZB0HTS9I%o^E#V+z%Cg#+!{b}S4#FeR$KQg?lUZEvWm46LUBh(N~dsGv0byi1~N3m'
        'DZOu4!4t5eo`Bt57ucKAa=T#nmCqru5(o@^nomEDD-gX_Bl~@#BU2-WNFAtrI!d2&+s>Nr7i8YHvog0~KCj@eVLEnG-|&_HIPdm-#|cZ<o?EeKc|N*htM@Rv'
        'c<Oh#!*t3j&Fsw6@cH&5&&vniI{L69B!zfX_TKS{vt25(hO@g#ERFb()Hi1I_5q95Dp1+AX89B*b~jFVs=y)V*6pd&{hp{fz1@K!AM1F#X&2Z9ef&$9)y0w9'
        'trjX*O-8AAord<!`IW*Yap3kyXuV(1F``z*Zq0H^`!+n)jmIuY%S)$pepxT0E3FEFX!>#7FTmc`%IsRRy8Vi+%(mU_vurNL2dvnXET8hc*^Wt{{N5RrrMvT4'
        '&x%_$Og^J;nDh96oE4W=5r3f9h84?v8nKQ)BPF|?*nIm83+tiyS-jJ{cR@bW{m$d_SRq}rioI$}@g>XW6<EfL(AsEPS<i@WlK<B?`MoBX&Pq6ryB|^AufQ_i'
        'hS%th?Twx8Hu?n>O!4S2UCxZkLM5M>E3dm>aS<#UD=HtT+pqYHKy<-2w5rSVe1>dV^Bj^_j}gi6Fv`%A$}S<XT;T`uyeII=aNW&tvg{XRINz`}0z=LumZu*R'
        'RnD}s<`WXTyE3xQB|E{p{&osS>3&3wxOC<-Os5e}sg<w|tueUX&cuo@?wmf|0p`@&@Kjr{(kDLKO_4C4l<Z<wZEKy=Mh2@{38C0BhU;5%V7PsfOFn188C0&)'
        'JEvW3*V}e|4OHnt(a2!6E^^6v!lRYYIkjth$G1Z?uhijYc^K7aigmlrs1q2<WmelwfvA()pU$M}rdXZ8a7{{Py=m1KVF}}e?532g`;=w~*V}6|qO$x4${n_Q'
        'MJ}3mB)oka-ab<5JVnXHPvByp(mGJt7^^m)wA@M{v$a;7e$n#C)0xe(p>Wtu35k7k;i=TOVK>DpWYTNJY`VI;=XO&d%7@IBb11gwJ%NjJLMs6wxfrar8d)^f'
        'Qd(Z+X?VuKWxEL}?OL<p?pJVy1Uv7#z%J-q+>MmhJxb<O=XT3)7u3WbsKzon=LwHiBS!Q}XYagg!$Li)&sc=^w%vD4QfeJ3t+6<@RtXFldRCVXP;}*W1r3Ya'
        'r+Rf(?bAxpR*B8lYCdo~P}!_=dux&Kt;a;(^9%A3yWOR@tfpac&3M5o8I_hz%f_k$DD2wf_`hrYG~Ye9Lhu2r1s|}+Aeu&aL`4i-e&T6pwZsAIozv3hm{?;^'
        'AVW^6^~0#U@pO?(pJ!CUNGU7x71$+cd2z#btFege#Aa*kG|ag$xwvg-*@WW02pef!=3@o(M5|b9pmTb0K47ix0&6}H-A-WWhtbej&!{6L`FPP-MT^if#s@5$'
        '%E+n?MAm9~Zu#+uI)kE6hepefLz3YuIAgL~O@2g$TESRRrCFcsmif5hUYL~bS$*mSSjK_KZfagvskAB!BeINvN;{KHXU$_oIafwje!rkBo6tg=R%durS~eY%'
        'UYeb{2(4=VfR%}oWk_JCfYe&L+%KQGW>zd#-0Y;+LU}}1CWqvjp3xHruiGX4g7X%k6^jovJ6x}HI$ycM=b@IKQMq=(RtrYdA(|qdz^Owv?`qvzUxfKpM&-^q'
        'EuwE|y=#{7;B~tes=a-Rhc(}}yIuVL%2K5bm(FITUbk09mdzSywqbEiZFsR=u(i>$>5|VY_)C3;Mem+hgp}TO99u25q2*l}b*T2dWAS#I(9WXiO{>l!shiT-'
        'n^w(sOfDWJQz%+)y*e(oVbK~~Z#^Z;X6SZz;kdnFVYQ^?olTdsMWj8id)|mgrQJkg$+>TsVO?PP9mjX^h-w<JXy;KH3h5cW5g@hZF{0u`ulcz1_0sI=LW5>)'
        '!}}PKoF}>5#i%T9v|I<N%4%3xQH6<>zX;ztgt3q(VD)Cj)@t9dlr_*SR$QO@zHT3qyB49f@dSEO+U$72oL_;}5{Npd^kRI#-i!}eEeXln9hofSoY3yhicc+0'
        'E#t;zS%JvfNJy;4j!9=$_a|T_q~*O|P}5;#7qE9agQ9APrtV2Dmhls?yPH;J8Kqj)5KURybL;K<O9+jx&I!xvo_7XCpYUjxJb^}V!lw~b&eWJ#)y?aicR{ll'
        'krmaj=*{bX0aa$j&0@t?cuHm+C%i=T+N<M2FTfhZ37hpRu3(796?UEF`;ge(XMw%3i0G`^^3ih3reBbu<}~NwdUj@IWOujitc1Q{J{M4B*Ua+E3Cs1QdKPcN'
        '8be54vk3p?(?xv!*RTJ_r|THL9fo1FVPCdmnznKGKTYd5|NNP4!?;ZIzHQUI95ybW{cIf9-E7~tX|#PlEcwwqZTmRcG1)X7NBV2qcI@lAAO4Yp4b$g8vt#zJ'
        'TjzONY*~jbxs-JqX8*cz8-{(K$K+>+U&^xBw)>x^^w<1j{gcLR+Sh4Fu5y@%W#7lmHuEc9Kfg-zs~^T`pSNY7rz!o}wom&s?BlQ=`?ij2atE6~$HV+m4zqEa'
        'KmXa}x5j7s^Bip2l53g#ix$6*;W%twmPw!Hu^z`T?f$<k`98lK8;@mJZ1xwKe4XFldW?R3{-DQYPp)$D=j>OqtbP+~^1Rmhm`8t9%i`~JU6NNf*|2T9Kk9jy'
        '4*%2VzjsW-x=qV5`vv*37}JNc`y~#mfBJEZM|yL|I<0;!{)x+Q49V&{wq@Lp)mFb=Ulqx(*|GaW^ylxF>W?(}x^ZANAFIEkaY}yAU(dL#lRuSx;#DMf=P!F*'
        '=gogS4E`39uiMwn7r8$V|0hGbFjro>zp|O@-;%}dKO2`}_qBES%HGEGt@3%k?#5y9m6Sf{g=f9`o1J{c>vNtre@Eskdmht^+>Y6A!k3<J6<?&u&z57Gxs+pC'
        '_i;`xk~gre9s#)RA>9VPJjTgCc3*vi?djWDeNzqo8hji0$EP>vJ8oV4olX91j`R+88+=(#zJL6B_vA-@Y5tju*)aNr9?2u|2jLsTFLj-F-$BVs9r+?Y%rAFM'
        'Hjl4o^S$b;dKi3v&B@no%RxNxM>TkCOJCf?gZ5oDEL=|Vb^C1oJHs&fzw&#Ofa$?zn`eJV>)<;t`OMAZ>^OTw9hZ4aBA<Ck@z=5*#G++LLYObib@ipb`zDyj'
        '^donF&x?PjZ=ZcKORi+|w>HkZzgA+>mac}ygZJU#c^$ZgWcLgnfBnk+&y&ZnG<N&{^N-y9745z=(+9Trs`YQ<%ox+?yzGPTMqdVggIgL({eFCxdZhGt==&%Q'
        '>f7wW-k--lc@#^2b_{W2eyIa7EWMIpnMZ$Ot1sI@UXQPSk14~-DRcM}P51b|`{S5r^YhN1cN%W|aqfPUd8j(ZA^q7n`}yd5&cnVxoAf1kF!kfg=3_BGFO%={'
        'IPY73_JHrJ)7M0LwtB?zUl=!{V;Y5xBf>X|A71_*mvm|Rb^5`%vl-IW=Qlk(!p5=s>A6X~IXrOrir=}MF+E_G!*|`X&VE*UFi5Us8rk{7;o)ja*X$6%Z6pI&'
        '{ZGkOj&qfb>PyWpGF>aauttxReqX+5(*>~~oAK}c#I}7&1Bc&&AFuwD{S$^Q-ID%kz8d@x9sFlw8dUtO*o^!0mwKeTjy3I1lBC1euPg_Dh?{TX-Q(V-pXukI'
        'M?~LUek7!^X!PgnM;7~J+~t9J81)rl3y18OCIG&C{E+eM=R;-Dda^-8@`&QwJq?+@FgbSocMi|EBn$K9er&!~d`T~xe4R(`-Q&Z)_=S4JNgn3xZ`O}a-+7~-'
        'cIhheZ}BJWk-=ZaDw|~Uhvuh@?<^MYEYWCNJxcg-=kFtlMxI~#uPpuw{c6YboHt&8Z}OcuzL*3EUd`rDZ1v^2t?6R%r7*>MUi?uXa=h;TN&fsNe_)orK7R@R'
        'HU8fH*L-8A=Y^mBzWnA#7&y{rMvlU!Tq5I2A14>$L2)6hq$v(5mgfLO9M6{1H0B_)8_Z9=(f^R{^NlrO{u2C7hUCtDlkEN+4-&?C_t+y(bM%+XM{eov^36=1'
        '>{mFE{mFsnN7KStGkS)QtUrF_i`wJ6hln(Sc^c@;nf!*xw@C`%1%q!&|IAIYR<enOGn-^LjkA8segnSz*bY;Av~Hes`c;y+rzzOL*}sy&c+_9VH1qLn&hKYk'
        'RzHPSjVQi`DKtFJdZwRlp2_ocf0qj@FZ~fmw13&ck+2=<{_yk0Ux~jp->M!?)0chlg}x#q-%TS5$+jOB%ghQ~BsVzx-aYjB!RkRhO+`G(<=*{aPSgo$>Epq|'
        'R{`alZ{t;d&l7on%6`83(@viz>(z5RzkXk^mcDRyso&koLrdc<VP<9%__kbDdE<V1_)$i_<liWP$hWv3{X~;=@B1ejOOdzZ#ltSadG;3+uV^09sNe^HA4;B<'
        'lOd1k3-^oj$j3|YiguN!?0e%NIpAbU1Di+m*@Kk-wI@^QQ}%<*e2Mw0^oP1^X;DX@B)6F+-a>kB9=VCzM9eKc{C&ZBaP=I~Ly%`HX)xJ6EbYEnM>2pk%y_i-'
        'l+&LTFDcCveJe&b&Z1p+*{BnT`{-}oW7wwkCB^nkZRY2JWV4>w`Qw=4qtlbX9>3r_*pEs}6A_NN$s*(NT1?)LuTxKueHZ(3o)^hP7LWnYR0is|G_d)p?<ubD'
        '6MwH``gN?4oqWi5!!e~xW#VypYT%dSyD~lg1E3)I@pR_&Qam6|{=g2(&@p|~+_M*1o=$m~*v7PY+t_rTF8Z%+vW$Ec&A!h4oSc2Fr@!Wj$fLCO#c;?H3(UvA'
        '$>S-3G5JhC_B|)?=N3^oT}BIK3VEUjf%Js;`}MNNUyetqG?uPJ65qk3H~t3Fq#;sAzxyb~(o@ctxF^9LzI?HHyiAipU;Q4S{iZiB0n${LqS`YUKfXy<BvYh>'
        '@-oC1r&j>!*HIl%6S82^t>ydMvmOs@9v*fn2R*I#v(!VozwINfe7simHR;)jry5?x$O4-wio7P@`QWs`^s30W$1wsvr2)W?K&nm;MEfGa&0_7(p0WBGvt1wM'
        'NG0WO)JwngF_T((!Zdif<cE+PXX7*lbU;Y-sG2@ze+w*l&ntYLrQ5)R30uSKZtgM-!v2^RKYP7^@%SQ%wO5h;27I@A1WPeRPc8j{u3##D{7Vwz;m}v>GWm;;'
        '64_tR;zxmBpC_z~pml!3#3$blD~P2W6$f|dZ-)~ljrp^A0q<w|9FRqN3i`vJ_`fUQsU#x)e|-H>#K=4FtMnW6^w4)C;Zus;#q+4B*Y_n|>V87*q!qp-JWwTz'
        'Z>PWlqu9vCr$rW~7nZ&PJ+S!o%8mP{dO0z8lIX{|rnw&2{M`U7F6lw&FAe|+FqZF3pEJMaLCRmloW@epbU$_dNE^r+(%9e!Kb5fuvTdJVWFmV+9Ixd!KTFf&'
        '+M`84%oE9c8fTA{$LS}wEs_F^Y#j1fzaA31v_>I!3oy&CH$_aQX&^W7w@1xB3lQeD5EUqe(Jla>M`n*XfOfo~v<&uQ)nl7)6fa)VQ^b=puR})Sl;7zhPlez$'
        'QS15x-P5#aB5m*wJiyBiiF|$sew_Iw5!us9%2$&A`sQi=DkX!z?U^*+qc|X7il+ES`T_4rtAF|^fFrMG2|UQxdW!n&q+wpS0<)#1hNmzy6$9(SG<)+vLb^3^'
        'VoB#<x7Y>4$OWaxpdXF|+cj#YBMriy8V@|OgUBM;6a^^<r7zfJl&Tw$m|lYin<+gGJk9dsgG?51eUMtj<7Axk{=}vPY4wkshiwl;$cs8z>J!_1KW3n-G&S|4'
        '->;BFD%urGdj8Lp8MYWT%$)vg0t)x~>=@QjdLO&*xP#N5T0QMxkaYXm@0;AixE#n^RN7<Y@@W&s^MZjM5*UqVVp72@)YP7^duW+cfHp!tu_~@<kmJCQiH-FK'
        '5|-=%PmH&b%w`BgU&>3sU{8fT(@OhU0P(*6{T+BdF-gN@r{16>ng+?^4GeggHV>z(R79R`?p~aEV&tbq+V-H|;~UZUn}?OONawIMdNy&6NY3qR(pL_-p6{(A'
        'y+*$`UwmF@c?o&!QttWY_d{d`piB?=_?`_A%=fwUQOsi#tH+B$FxYgN?^L9|#=Jr^sdGJ;fjDs_jB?_RK>L2z9&01{PS-NG?YHP3>8VN@^gOll&;(i>t5cQ&'
        'Tb!EC(~%TE@`L~I5(->{LpyzSzJobC0{t9P_`;uwCrdOaXe^`<k>7)7rH>|Ndc@PQin^2<e%>s_f!0SKZ{`qPkM#EZ?^mjj5ezzo<JgWshyGB(`qJZn=fTVb'
        'Fpprn*0U=Q*&~$4xb)7!B7Cpz3psCkcU}l?9Lat-O^1XiKZ|`s`OEh}mZscbM*|uBMC4D85N;0qC<>KL7W)noIho(zB+awI7iIL$2;1u_{iP8Mf+KJToJw0T'
        '6D1<Q7w|{AB|V=21R(G!UJ|`VPtjISg=c~O{C(1|q9x=@UV3DnODr6Qo~@^Fw(lNa&qT~+NKbLVBO(s%C%~EX?DQ<(Bfb|lU==BpLQBy@7g2j#_B8PMp|lX_'
        '4Jb?!MG`3A2>yPCSz6D2a)UqlJ$sx=VV39zlRFc@(?-7E_eL!8^)Rt&Qh<_I?n!|kOwpoEvj#5GKXv5^q(?OngqItB&d@7Y5XLtMcj)QEe#qB7Dn8!~zCZ;e'
        '=9vs6*U@iCw*gJCJ<4tpJV|wZ_s~qB*)5H{l>p^I(~}foMGUYLX3qGTBviNoe!p>(YXInJiA?snk*4@gk*)#Tl@rA4;eFf{_w>V<FyuF$asvkXmL3;3l7>wR'
        'CjX1+@I-8(jgh_sYA}FVj}R}C6fcMTu4x(!ha~yFDmM;!4-$SSb6R177aqP~yjZ7NPPaLU*=*D@)0CcfBo5=uZ~0j?Y27e@Nf{X1EM2!PQbZ3?lYgsVKK@pz'
        'Q0N6M3bb%C`HrJju_f)2gO=`(=r|pM^Bo=){BeK=EkZ`{x4>!50p!R1F^!Uvdu8Cqu0Ky-sOh;pbI)v+kw(8@jt8w++Pa=Wq?^(o6^R%ah#$3SmcQ^pbdioY'
        'HqxEvYn<--L9Uqg8pt^)ql17W?OU%{J?QPxJ=~=iNp$dM1#q(1B29TZ!7M(TmD1ut-D|rcI%_t|k>E!!XEm#L6|jrE4@hXDVqavR+dxgkLQ0>>>iG-p>4ROO'
        'LEozazX?+8!5^2j060KBz4Y>Dmj;pz0eX4`HjSHt{2oRp_!Iy@X-(ug>+EGGO>|4KLBAt{&I*}gOnWKdU|wqkRcT8}D<cG#Il#Y_bt2)7{wzDz(~iRgI9P#E'
        'hJZd&&Ic`U&t2eR0V<^Fjfb_!b!p<IJ*k0(K+E^=xIfEL4h_T4CO>)nO4163NJC}kv4130mW}KYc;nbR#z6=`1BmJ5XOL+Z+%v?3XSow5BocYJAibpG-6Y}g'
        'f9g@p>p>DU%@u*kN%bdT*1*3oNLZe_j?$^8X)t-p0~jYL9!!djK6r!;$?0g35;%MTF0yY}0yBgmfz>=}ZT@<e2yatz7;}Bc5}?6O>{=wJ^Z!p)?(rr)2sm&z'
        'nwda$n*gF7c^2QDAi*zT=VS040z5|dT~d^Tl^@5T32f^pF2Tn`3=3fy<yak-NV0a1h*A^n^uYbu`vMy!eerv<#cLwaVqt=<pnse=8_`S72uK&4{{GQgW^rnO'
        'V@0~OPSV;~M!+%OTE4o{_ypt2kN5)&-2}GrQfcIPI3nJppof3nMmhzOwa-Gq1b-R%d*8!y26_#%L(7=`43Su4LFxo14mw*}4+1RFPaFVggl08(#^wv&<Li=='
        'U`VVFPTM)ICnep0!+AMG5CAQbJD=vD@f|={!YP`eX!@0mYuYp<So%VuI}nFg`VIyX#GrIc!j_^8*{F_TRHkod8V=93{k2iGOWn54QSFj$cq%9-zh{YY7eMvt'
        '8z3XwX-xwMr6CFk0yKo`Wu5jH*ts7aGpCDxv$QXUJt`acqmuwn_UJZD0L-(LOP(4pe!_VYvJyVhJrcOWgF<o)+ELh{kU(dJ@0zBpU|7^AkmPoum+b&1Bbn5!'
        '0eFWf85{}#qx2|<wGfSP=?om6DXjs4?|`@IDdFE?^aaUorbALX=m!9RzE(!9m;AIMZ6*XSl7#@-dU*m<<Pg??m%v_Uc+wfwdb(By7Uo2O18GMnz5wb$sxiqt'
        'N4||7H<V6VoatIwSe?E!`3G`9ZuD&Yq~87hOdyOsDv=GcwX7r0KtMz|mBAgQHh?a*(#A09)pJ<*MR-oV0CWg3i1dGj_(fk;n@E9^`NAc66QT~}2UwpR4RVgd'
        'P?&-!ZgTwdfIXTnY~)2U5&BA=W&{{S+96A93lbmw<Sj+l2(n(W!i%O_PKzS{ABfb1=k%QP<;bxb>>%ILDGE;fr2(*zG|p)!0)QF7#Itfg4<x?%!S4wQJmh&2'
        '67~^W*>7%zWhGsTJs7PU=TM5Sji9i8J@j8Tc+8STQk#)p!u(Em5Pd(39-0Y#6QE*`2Ko+#Ya8WUh9~Eb5=Mq}&;}3FK{#Ihd8Tmvy1^p#NaQubyl5+*zJdSG'
        'N)eNmOLT6iTxU~!24ELt!_S5>&B)<qjbxt(HR~v>^_7+>O-xufvNY-YEgr>}c_Eb$+{*k2TxSB^m=dFD&~j&c&?DrSJUl?NR1Q{I3UGRy<uy!E!U-^HbRrj|'
        '0i%+)c_tPB+^+ivh;M>Wu>c9n5en`$7@aQ99nz3FkSrN+$|^KP(%l_a`x=b}QAGrQ-V=iv`g3}7a7<<(Ek90nNyHvN-A>4ygabDtr|{S33lo@HD7mn(=&u9i'
        'PI4kl>_y)x5wuct4WPvX2b^Q6bu9pK!n#+H+b(n@FSi#|E9;~^c_O}_p#IU8E->H~qBMZ2FL>3hK)wp#4mxkTE@>fo%`wy698}8#_t`^>-}R;$Z`7AF9H1?w'
        'TJNy<eCGpHE{71|QQXk^^R2qfhd?*csi!OLfpeAc<_B)jh8N^Al8E^!kLH6_BPn!H(*2C2{jmwj5(e-RXDpFSB4&^tR&*&#`gTTYXM#P1qa)>Xt|Uc%r0v08'
        'lk?ht%c7?csk@Yseu&O+%ptxB4c0iX{He^O%xM8lTXv@J4#j(yEAbR^A_96wCD_vv1XFtKoat$JUO2D<m4luxNcg@3-=d4!)5Hj7JX!_6?PXphCG>dh#|Huc'
        'QqeT1z+DJ(-5OnL3D8EX9#X35JC6nEJ0K)K)2e~W7c3n0Y1?GA`*}2xV~%tycG(H=cwrTzTan;LS`9wEgO5y_{Sd)`V!deJMLgi8u;1IT2u0h1{O30~)4e@J'
        'QRT-LZ59e0U!}X!w`PhF^7cup6^PNWk-R{qMJ3(h$a=R>=1B({h~LjpTI*X1wi^97Kjk5|th|f#&CY|rgoVb5Htfg!ll}u5qtNTXd^`aq6-`TJG7V31CP+I{'
        'o<jNpuJU})v&MB07NGyiLNDduJxsz|TfqJ{s!GXlAfOQ1JY@RAOiN{m-V_iM<<YFIcVAl^YOqEI!TBJNaAYhHJf$z^N8qEfVv(gMuWz?4@MUOil3*iEi4ExW'
        '(JqHf@CJ|QyI8t`cxis2fZl$p9io(@5#jkh7}_LcYe3&2$Ues*+|Plg^$4xX1J9^E@13sd5i*ET<Xtm_5l^I}NjgeO1yBi}cY%<Qo+ZKC@I(|aO+ik7Enr@r'
        '{_V<gG};)T{R{s~a9>X{5hadLxkc7uRM|X}LHbi@{bm9?IFEwU1GFKJ9fm|_72Z94O5d8JavTXb{`dh_{S1<--5+gqV>t1KL+EJ(r_8XRNti{7#TGIYBXqH6'
        'xwiuX4WY$%i%@nT&utdxbBgWyl?OG4Ce!gE0Yyqc3FB`DU^0EHC>(vG()|_Y2cRh2RHG(Iw{jFBJ4}s*3QAyRg6tlTWS&yy#1Xq^iBe`(oS!Z-$I~FY2fUR8'
        'Im&5YLYt^5sGvPV^?XxEG#kXVmCR?O+Dumi-5!r%^hbv@-b_JE_XJ?!N+fm@^gLk%WluLUL2dD3V+{r6ke=A+DZSu8qw4WZ(0niU7KjPc^5X5#aq#o*(IQE6'
        '0FH4qSi6U46Q~*Cr$2liXL^(yt!zJJV(raBs61dHdm2JAWg_kJ4}y9(jBq1lUm<Xq7h3BiK%=OpB1Z4X1cX=&F<=1$@EaecH{}r@eil{HAc_zu6VN-@kegB!'
        '$q6T#d_<yAFo!LkH9fLPNDf};!`Jgl=8#ltMKL(gMWUy->KVd^t<-}W*nnqYyc~gnh(v1(@Wx~Nl-5NaP<%i7weLX-OP2{<6tFT-k!g^G7Kt#Al7`%-T&n?$'
        'Js3LD_9cvLfLej`EYco?AAk7o@>Ye77}QzMMChW80v$k-rH@H-TkDDuc6lgihePyr6ss$;4;bVA!6`oAIq4jIzC{ZoQbbRgQ2QdM6`q!-0Fy5lT32!i1}hTH'
        '1WeRPXnB;nhD_s-UItCdeF`-)DN>qlY#{~p+|}!Of0Jn|3DxjU+td>uNnv)j4exL=-$g>x-Xq@c5E2iO&_T<C89r`)4$1vdkn?f@hX-lClezc_IYhp@$%95a'
        'Ja8TkFB;dtB503^JA3-_jt6<&SQN7$Y-nBmy+uNMnEV<&#{)I`D6*a1pVA7b1$v*J{~nwCY~o7T*69NaE%ih{bzWpegA6V~M?xncwh)jr=cvGENTotvS<$X@'
        'DU0OR8!r#udT?fyBLwyS!L@_)pFYeLkd~~}&x%c90Jiu>W@yLo0z_k(kU$(Naa@q{9D)6;qOn;bwor9=q!Z=z7(I5HU&|&N2w5R@COFI>eN(?(2+sa%vlPlx'
        'z*aQ$eG95a*w@DZ<&~;ylwOTTUw}?OMk(t@5pgV_BEDbg;z|>d3eyX?aNrOgP4ok2z}8(#fN6wMJfVfdeL#}(AP9Ks>H$V>fF|NhLFnnqAsteP0RBpYOEZhA'
        'Y64UAvx3H5x(lFbEpSDkjispw;J^g-h98EYEnY~?A<^0b9Tj>c$|rW@sLb4zkYI2_mreSr8>#pJ>~lyH9q@4FY7nET{$UO+zdvbzX`=uf3td9rj4MV0ViDk_'
        '87<RgMHH7F6u~Oo0%{R9DM0}Vlpl4|3kv-nQXXHEhsKiw-Nr%R3aW`VlPEH<Zh^BWjJK7J1f1}7UbNk^fWJoBMo>(5I5`h}W7zIO*db{nS@m4Q^Aw?5dD%(-'
        'ig>cFO4Rh_>QT>k_aW`kD1;~f15eXL^F~hXcmE)UOFtQ9DhbsXGG>zo6>J2^+LXdlxRK%P6H9&;-JyS#FY=vZS<F`ayqQM!AsL07)&2q|l$HpwO;~2WZ9cUM'
        'cWpsIlOeXDqMfx~TB46UBAgsHS+fQmd;+Q^W0xj0!5f+k2i_=p_a(v<Tr1l|v@=77-$R?DY&c(d^ay9jxtpM-%Lcp2W7Hs81<yJ?+x7PuA}4{+X@yx(@J*PX'
        'ermw4-_Wm2gDIzNfkc2nRj&Vtcs&u07Kof;_CfJR{RJyA{n?JQ&cU0Yl{6~VpS09}83amvQ-HI4IR~#ijh0aL{rhNJi3%86)4*rVNaBRNHIlOpOJv@XxX}uS'
        '<vat?ijd?0Qi#|vDLa)04Xk!#g`$OnnLYE<5DA+|&~ZNU#f2@@t~slRH+wLk=CsL#?gLTPgK8<v58yAfpds;8KQBB{EV`r9sODP-tevQ~Ot|Y{Ryb?G;2aK7'
        'X>5RbB;%g(rh+jJZ#tkG0)*oQHyVo!-kv9(QV;IoB{9*D^aC_qnCK#Cl0j@2cr#j<`$ijPftw-ar{Si8lF<)@T?!mPiV4lwstYrEH>}+w-C3|eNtrNsQaUg0'
        '2W<Z(BylFM4lfuFa(lo4DXw<l%i+lb-Wrk$g8a?2is-zh^r#K#ydSNQYel@y8Uo1M=zXp!WzSd1M8e<;7L&J4P~<hhzc^*mgoti9eOnmkil0+V`E7YtKpR%g'
        'a7YAUn|ZFk2%bfT0toQ1IY}3vpSRJ1S)q5P^)t)|%3=D+Qsh&S!dzYVLu52C1AXVwi?m%<Ec$C)XrP12(p!gvs6ovz2z~Q_HjQrz+{m;npbDl=r&LPiXa3jF'
        'q6ZXeLggPp6X{CLp)HmU40|zb={R$xVM^5Fyal)x$ARcp(H8Z1q_52*DUFgHT|tUN!0)kW#TsY7NOr==V|oydMfL4RJJ6;-$W3}=SnsXW#*mRx6$89jf6jYQ'
        'MaGoP1N5>Xx?98BP7?0WU!$n@^i7=6LMOYiHDK6_S}7tWWRYP>o894e7xelEr+QU^Gb|?zV?3)H)qDmzqkj|47@=t`2&Uqf7L}Qi0!~A)&@~KgXz}TFk@Ahg'
        ';RHQGedCqJE|hj(Vg6+gw~tNFC6u)XJ)&LOb$FQY8aRD+QTkzjh-04zssX8%uz4x)7ZAWD)#X7@L%qGi1r~*K_@0ck`aKofWcMErjf$T;WI)2$q2QbmTZfKT'
        'G71a@!T(ni;v`5n4ILOZqLYOb1?_7lVy;TR8|~qfW!TdRf!mXQ{y&xTz6fCqAY{YZ(R1Bd>Gi;q=oA*;MDk)`$kBNZ5su)Eewe{r$2&oQn-RnlF2&@@&#0Xg'
        'd$b(s5(wpBox{~*#Ir=&<apu4j^2hvvO(yLe&<A4e<&}y4Orv=M((pvAjgo&1BOHFNuLQ#kzpcX8Yam-gS$Zg6;~6<xiQHCj2J@Bn}+orsS<499i%8lJ(g&g'
        'M1v`n6_7-P*gsaY&=_!A^QQ$_#9xPWFtFUf$zvv89JCw+_&tE?eR+yJ1^VNJ_#P>fn*D%ykNZQksM;dmbs;nN&6V!E9WK>)pfTEoL_dUC2kbk1OC>PkDH3cy'
        'c;%u%nGjoeEzc!w0*L?}QE*UD4N8rGjdXBsEvZgsM(v8wl)7S6Vg&JR2;;~UDMl8&qhdg-oYF=7XG<gw!6M$ZuwKHi0A{XiI=?oH|5-t_gtj&WT|79B$0~aq'
        'BT_g_er%amZuHfs=#=e3J4SPSa3pMq!bQ0@O@R=NNRrbV@URe>ex&8wuI9UFiYSl=F|`1jz(gmiQ+ojugVn8omxHL45hXkz>vfTa!$=<}I*Jw?!!+ab52UJ|'
        '(S|Gjk5S1HjjJUMQY5nM*n_1oh^FGe6>6d|nvX%d=co!{gzWfXZqo5x$gBOY5f4eu3hf5Y5q=)R8<;o+XtC0Q*5jJUKq=xMA;KsKZ9^Qn<YFSQ^NJQroEe`d'
        ')fW2&`ZGb}EmYqi2Sg!1ikTnS%MRS_*%|I468MIIgS<jH79}|&w}f&COCvr1ai4@_KRi0SFVHh&t9Td*pC5S7>u20GL&YIt(gn9QkI=)G5}>KONyfwcO<mI_'
        '$k|lvz!B-0yG7=PLC~}*rJD123v3F$uNVuBLDGiSzoaPZMoJOs5>73n^!T^v=C1Tig;+d=bbCeP1wlByOi~`qypC|^QAQ|6D+f_qWEx?bh#T1gf+S+)IkfT*'
        '&6UU;*sTYmYmX}8#mZuYnGf#}ZFssPEoiC6s@znEg+r6CJxGA6lt&ddVMJ$Y;6`tJ4*3%tKmjQSRK62(nq}7nCfr+T$<0y$L~=5Oj}a^&AzS-H!8diomMrBP'
        'Q4`>Ly~5i+)YLA_Mi$7elgJ`Bc)WP9ped2w*@EQ-W-7bA5M#h!42BhfW0&gLXl8*K4w4~T;K1-mM>NSI*+0T6E{?(!q(rQb&uYNr;|n*uV|jEvs2r8{js2OQ'
        'tP29LO@1%9sW>riyCf80gon;#QA?<3LPDcQl#pIXh}pe#hQPE)jSS*uh7XNsv|;^X#XLiKK*A<9n7@ND3cf8(bbU2*<yflQ{32_hXXe3V4Ta_l({ZTcct(U%'
        'kOa5s;j%X&c@f$ZbYeL2{=iq2IFp6o?@6cVh2uRQBBTvVs-mHm3J`yU8!)La7dx2B8)W_ks|(J$pW_Gg$xYJ~6w}y`kJ8&bVqsyZxF|p4Kmo*$0y_~5fV~DO'
        'I_iy0y6z-)Q6$eo-t>GN)c{td%O-}z(-PVnzf9DLVxsSt7G~x6)@bU9Y7&<qIv<Bn*1{OguaPQK!VT&6KsHM^TN0+AFL(`rQYJkNF#CXIf|_TSwKq*cbU}4>'
        'NX`&`QC`i`<(9*r>xZA<_01xu_(GT;q7^5_r6&Y9k<4VZ`W&&k^@Tz_^ixe%P$1PKG(P%n5{S?vV|P0W;s#j~0uMl?pLgOV0}=x7W{4K2xN?lauY_Z!#*Q1x'
        '2MVbpMe4bVC0uD~c`PDkr}K*R1VfflCFEmpFVXXgV*<YUo}vWXMeZyZgg5{#LIbsMG@ilg{R0It9Q?drFm(1Xx~|IEV$22p#;`2KJs%JVRo%?HRqN@{%+HvS'
        '2s^<Oj|Uli4KpLj{CS*VE(cRYJQ2tw@C?T^S-eO-p|%imC#8CZx6T^*&?K}V-%J~_%~@UDjMQ*Nt4D85Y%o^z?-M$34s6lDY$2F{54nqz0_6t{`q+u;o=E}A'
        '=zxI#Hz7U2Up=PSma`Oe2e5cpfDR%|`xMYEv@A;Rg&i8bf)F1n5tQ0v!}md2B_xor^+6ND)iOOF;cQ`s0c}I9DLKPXRI?jqbxfbIkiahaknn~1akP&xI@&ba'
        '0M`r%yC!lG>9Vpx!rug*SsG+VEL#1=v(IOZH(@>Pk%8B!%+rknbqb22);8eB>`01TaR`D$wNO>;p>2@~4i7tG()n>7Ur;j+Fjxe{i_rDy{Uh`rk!Xn<&W>eD'
        'D2rZLYa7}I^f10r1`#<=4~Y}$yh)EAU%imE4H$(93zkVY2e*xmOxsdOjX;q7jG43@zXe^zV}wagaX<v|d;!-Rd<%qV0q#8Dzp;o08k!3x4NO-U6{wiP;s_Q7'
        '|4Ti<Y14V)1N0-_m1G;-0+sZ->bV=p6Q&oU0i4l+Ov5MKUJloA^dco0bVR@&eKSrkg$)iwH~80(Dhl%~<go`%-cckdv6hq0^BzXj2*(#!G^B7Ik|rhV;%XJ='
        '!HyVMG+J@T0p|&&m@tg13gTN&1w@1ar-gPmF-|<3D5lmxDmDS1VaH-JF$8ye6_Hk0u{{zUu_VLtfjKx#^$|BIEEOk&g}$&cR!GezJSl>51Fo|R=Cdy`P6^rm'
        'u*m2a4g_QvaCy^)5TsxZSp&UZwcelv4u6e9AyKUQAS&P$whb~k1?UgUdmNIb_2EH#A~_gfy6-P0IN;ERt{;JT+RFC?C(;?1TB;pHChJFu*F|arI^$;pCk1cy'
        'P26dA#`d6QK`}q+#1#bSfRXzuM`fJY(5b-CL=;MBUt%_bpCsw4qYo3ZF67;^`sk+wM?hJ13r$vxg;o-I38r`l4>2!i6jmx`8J~n840=%rb|>$K|1a+06xM+|'
        'F`GxOWJYg9Kbyd(2lha1?FS{)g7oFEn|uQ=fd2v_`T9a3LRkyMDV#y(n;_7HG$M>?Wd6Q{U}g=w7-g~tLh=95H;M2eA}t0gqbQ$n<{&_=fgMO8kC2}Z;4UTp'
        '1F)t^Ltxz01u!soKj;}DAUzRKTZ9%fsKKHJ&NE;Tgx%EXlk7B#80e~#=JInm5%?kJ_b|(Od~ir|Sim_@8e$wCM`+B|@!In#ENlHrCP}dIbbz!;_})bvz}`X5'
        'ftpXs+2~i#0Vy7<xXi-PK~qS9CIvYNpQjqZ=J9Pb=|M+Demv|-MY0buGc+dQ7ARFWJkc#|7X{a)trRXak3~BP>t=x1w4hQtL=*)uiqAHEPC4Y+ha_-tI7h)+'
        'JpM9$2BryOGm{X;0gC79zVAZU0r-d}4eFFdN%>H3aK-c8ndTH@B%ynVgeTL<JgB?TpbXnAavhu|{I8eL${iY@2b?=F+A;NN@wKopb134!dN|MFu#Y963_1id'
        'jR|2M-If=MDQJ{4G{Iw4W2M*&n96MGCmS<ZW-Rl!7Y@4^n6FfMAUvWm!J96ofDF4HOu&~5%wZO=1V);C^zy+zS5+LMeLy#`vD!CrqGgKF9-5+Aeg<NVMTNom'
        ')-gv5zVG|=(w^GGBzxJbie2<479$XN_7FG*>3s}H$U;UV6%N$b0l_zQ!>&0W05}ZH@z4o~1Z6Y~acYm!*D-uu0ZmP1q;UBN{Fo2=y@&xC%m+9XV{l@`Jiu5#'
        'C<Jx<(au~h=rCa@p?$tJ1l3ziy^-;V7SlE7@YoxrQVE|Uyrz~&)Y7HGz&~OJNSaJQTrrN?iGiB`<D7<g69$SzVc6#=w?jZ9eF}e!jQT)rG0!Hn)ioGL5Z;+K'
        'Az2Y<;t+379E->>54fwSnUx4n<+A-sq?baO`E+A=dQU<>i?#xs0??SWP{txKw6}x?kt0WwiNhMmOak;kqhe%!V>F=EH)W2ok>Tql!U4M0OAPc2YPbw60glAE'
        'ZxTNY;4AEDk&Ds{(9pL$e8uTdiMKVoipaj=*eFLYjy`_-5vPSmy5g3@xEz^Rgt-HUfUgC$nedE=A0j<v*h#uU08NP-!2=LZ?t+ZhbG|U(7hAp~Sn%W)gOtyP'
        '%mN+g60~sPHcWv{PbA8#sS_jqnbEdRh0mms9LacILzUgco&v-xYS&Q%(Gm-SCA0}qoJ7ihibX3FE%83UgK<X1sM89E&=Q9wIXJkq-D7ksK3R(ZUJM51bOh-X'
        '+Rei#KSUymP4m7v;V>S>T}YS@9=Kq2koLXQtR2B}4_9*`v?6RG@tjswrGdoz#s=gRhyu9n;bIOFAQO9Nmo5iY<Z`GC341->YFMO+1`ZKFZNZqYIqCNyL)xel'
        'HR}QW2a>0d8U;3G-d*5M(6eNn;H<SUqlRu*`g>GaLr9Q9<uB&Qn2YZ*N(ym=uvVr>2zR<T!UqqA?<e}eGN?)kW4>h$My8OdJp#vg3LLnl;xHOh^N7e~Jj4ul'
        '0@|d#Lm4CEHxV{OzX<zENm3v#QL`Si8d@+w5=u3GEUS*#nph|(YiLFa7hxF>W+qR2BxEvMcziUWwY<T0ig|+opsTbhLi>l|GB|{q*M&(j1}*fa(zIb3L79M)'
        'J-Q3in%x@|x+5gjFOAa?S{;~q%(9}<o<pU05w@vT8KTG8vj}O0&c_75hhtP1G?C37exUoIpw&*X`+%wEm(CQ7TbW~W(j+_*-Ya?}{3LZFK=`8dFz<@m<3R$C'
        'Ig~Augh2yFzC}?a#oK|)6wYoTj#8wRDc}r@gXX+SKDfjFV|Im%^odC`6Ran|gYCuis+e{+VUHqu!x$4xL4@Iwc%9-zw1&wCYG4t&T67jjh&RDZET$tY&??c{'
        'q__?evkkKj@*^>6!PP3TLqF}tS&5|UW2yv>GBW<1X;%k?LNu+WdeD6Y(3@df9|A~(3<fvpU8p|cxfr8B!wFnY5-<lW$&RR0(nU5fo0ItO??9|CsaeM(NCz(v'
        '++ZX#Hp+K}=$}GA8pZ>I@JwT<7vd9UclhH}EjiWk_}DFiT_N2VY2l10LJtx1B8+76*D(mzPe};oi_^&>&gy;^%;>iPaK}v~93g=KQuYc}=GOolFwtOPmZcDq'
        '@$-qw!_yV{M6{xCIHLP1O;_J0fLCw<7Kye&SFn)m9?K@yc2ig`ks40Yb;Z3t0tj%p_A_aX;0DT(v1}&rG~$}jq1hrs(pFFa*bkWJFPcn}kH`3Q)M$#EEOelt'
        'g`1AB<gE0ZZ}7mh=|}^*J6K8|FOaPz%w-veHV7jDBj+i4953DhqkPAhetoDt`ouu?70vE~ouRha4ni?*;8V)lv7iTngE4U;9aIBN1JiQ&n;2%U+O1eDhPE?@'
        '<K-)#gXj!EEkhEpjVDxLtt4Uw+z;t;()1EU-~W5Tl@#UMC`wam9>08lmbgfZL1);w9)Zh`I(-On2o__58VmSCCcD|f3}@6Mdj!#jdpin^c8h6x3$D^Sb_K>7'
        '3THp{CgFX9_$)*Pz-HZ8<3qm5Jl#WZD@em&ZxFF&nH3b|kL8F8Lb*!hS<Dt3mbCC5VWyH!Vk`Z^UWZDGXgi@6lZ2f$3Abify(j=6Hu+n)v2Q{w!Y>i9l0r<U'
        '3xrG47DAapx%YDjt=DjYmnF0Y*Oe*8;p{D4?_&zs8^zzOZu8R=P8onMGGG{U21cO}`-N{k?6J(l*K?QQwiuE4@v$+ER=gHqn!uqCHLdi~DPPve3S&#Eo9WJ+'
        'nkl>*)7~2v$e3FXG3ihVqdOf7`1O);_#Ffpi16)?Mucdg#~Z_FN~8+*m?yz36rDr^KLezDWCX;bb8qR2GI{wWJz_u+7p`O`ib|Xf7;fna=qO4O{2rKdjw3U+'
        's*)DbLZjfAb($%%yNT`^x{*PLk~~n#0osz(KEb>p*~L9cSb!X;AYBW(=|w%uAqTROr76Ef4{VAN@5c+MXbF#x15`xvmj?iSP^Gf0CEkx1&oKkV#4j6QnmH$='
        'FS|5p!k`xGim-r|#s~vpm_oZm0sF%36AlCZXOleU84@sA?E_^OKNUdy5#KFU?D&JWprHctNj=5cK81NBuCuy`$Xb~?$}C=CEMYuI_X!`(O$D3`rwR&$+yR6^'
        'uts`Nt2D|;6~eZ~-`phAlb}Y1bpr;0Ql}t93On<KUWJH4qEn8jigHGp+RR*lS;exI(|?ZV&t-0lI-CU=2%WR&13gn9aD!%nD629uW|_wzV~N}JLrH-l#z|R6'
        'qYn}-(*UGM*{G32T^5vm={Pc10A4-Q*ws3nmK9ot=x8b%nIixLgh}%`Je_g*3}*__XKgWn4_r&w)Yw_kx7{8(Uv-$XF~*`(U&>KNrwgS|DAYxG!$fFA$`I9b'
        'COHFdjB#v}xFUqx13AWGFK8Wxl<JW*n0OJ)u%Rr*UfQn82Uy0zaaeTZ{fZ;vhQtqz_95c=9dg}9aUuhdW1B)6Kta2RuGs5TO!mW?Ym||<&@Vttd@0W|&6Ael'
        'jFkfYV5x@oaL4poHX?*{L}G3)?9JoFltb8$k%Q>SUe-5~BHaHZo`*x}2>1yOF3OsTRwy(KKq2va!VYZ-TbErX_E6`braYp}BJA1;7mt`H2_Hd~Ph%L(W7WB+'
        '*Z&-L1QXpZwV&X81VM@!Ix^A&b}(4a082}<M5>u3y3!ujgyRFSIncwzDMFxioS3n#56gno?skZVj_>ms+fbeE3crDb0q&>pQV!}Xrn!KYEJ6?T9WXN(o>FgB'
        '@5Y$o8dh^JJ&w1)$Dm`$kG2OU4fTFD9TC9#@h}x4(=@wZa0uBUcdRn`70Er}B&>N~KnA38hWHnkAjx{x$jah*3nM4SyX>@*R@B=<CdGgbJ_tUvqVk!rTxXcx'
        'KFQHZ_A&EbXKhQ<`iyR{p{q3Y>cUTeTou8OSPJ2LOy+=Po%UccgFqk<P9`$k2@na~8M1JCEUiJz#L7f8Yw$Cpq5-Jb)fAZ*y#z^XRjm%Q3h=t!m7&0H+$pk_'
        'pb-l}Zj32j!66kybU0AQf?0dqmeqwwoQ|Nc*<EJ1Qeh+M2>&)6CCz+X>|hrj%J`y-Pd6Se)}GSYaQ&N+gEQ=h3{=_%dvs_gsHQS1GdkS7pOyH%s1X*zdDPM`'
        'a+fehfKI)oG#D^lRFUxRFjPq&G}KXM$%ZM65GEf4S~|K6{1zJh8Urz4)~+UaHaG`kJ{c^q3hKGV!B5kgdR}d$5T;F`!JfrUb$ZMQ*mZ`J|Ii4r5xUcan}z~X'
        'S5(_j!i11ZfL*X!2OAKaAq>NVhp4i9`b5kmKOU;$bg|Enrg6`pEEVq78a-!v%cC#@aRz#LVKB`^6u=9Bdk8%6T3)5ONr?6|%xK~Y#y>`+ngi<>;mY)2+@W{X'
        'vDRpc=naJ7kZ8!U$(iBSz@O6z?oe)#<|(z2!Z6ZRlogBeV?YA2DBWHRN5$a^$6)#}CXyl;It)NTDL*O9IIdAG4Kep#Du1{t<ccvSc~WQw!6e-*>4F`BMpN?4'
        'yN(_5V~X24!VOncWav84J{mKp)s7ocCyHGnq~w>3c8ghOi#qu->>-$Ca2y4#3KuNITQII?9bAEz$FWCn5Sb#)L`H{(j9->BEfGMCknPCWq4)(Dm5_3j*}#A_'
        '_SQZ~Yn^$QY}4>=;9ySQU05x9%m}nWjIb=mhtT~yL};=^$T+yaL5GqNOs7CS;8Mv5G{(J9sLzoRi%mX*)2Lwlu#-au{wUA*G3{8=Px_v*m<H*kE{rx@!Y<_y'
        'SQB%31U(S^cbP!30rcQ+#BvcuD|~6{0%#Lyf=T{FeL@cD1&1uLg?kzvb1ep?_^gkOM{;3e6%DR5Li81K21d0DvjJc+$)WpzLW4OYtrwD^sF?!mktq_a@na3w'
        'jb&Ho7F?+xdB`9_QS|C)l`%&+B<05Zk~uAY1M?u&J=D`9M7dL1L2`n?2n=TNE{2J87MLNmdHS`fs|(d!%wtAMslADCpZBzg)N|1>lu%aumBJO3qXz_R0}|oS'
        'LNCRPj2>6)zw{Q66Rspom}iKO7Y^oFP+=-8nI|LKpgmAN3(*w`A{;}A?&<`KH%90%mr!e|`!Dl4;jH_wn^55J)Ct?*W0natj79<tCE5xXna0ExbI^~_N2MJI'
        'xGYE5hT9;MFz`HFqX7syn07AkA%@$DW7?5oDWT+xaYW-TOgHX*4i7r0R$@i~-DAQ2C=4xy?G6sQBGALWQDzEYynn>tD-!}eBpsYVi5-(1yEH<O!f&X%)ySK9'
        'U6256mc_>)Utf6`2P>g)i^F0M7mZPrh2cL5x((e>aJmIP-V_5rcPT^;4nU^X&|;Rf8wu?m9{Dl7b``2#H1BBj$bc|V6lOsIy6=kNQM^Rm&D$0Kj4}M<BOw~p'
        'eu97!W{dE!)DLn2@Cg;#@!~j}ndAqt26HjlcU$=FjZw%bX(hN20mP`VgZXpB2B;RZWB@D!L;(0%XdGU`K@T<#kx_>P``O629tLy^G=+Meaxi8|>8LEa@H-eX'
        'oFgeK$m>Ytq3nq(ho57Zjo^i|PrA{0uK+X*uu(oJ_L^+ynK7M`USraT7pa9iff$5Q6VA+6-zOp7BS^&689!+8$qK_8t_6btosBS3pM@sW--0PY2s?Ymw2Ahf'
        'c!d8xB%ARN%zBIY83+imR#RRfq&xh)H=WkH&oLbkFPxR7FY+e>D#*!%tXvWV&u$JVXr88t!zQ#g(jsEVi~7wEbzlx$y(XQxIEK&hzV6~jGQ>pOC49+dp*T`T'
        'LR6xcC*;Q=yoix;Z_+M>rsv5zEldP6BH!3UdJ~f-Oh|`>1x7wFLSqtzH)mj|Z&%o)I{3khVW=+nqKYFSPH+eD>eyz1Xqcu*1-4R}>zWNR`1)y5n2h^_{zJV%'
        'x+Ol1j2ok!wU~Ijpx;E>K1PRGv3#<aIb4{T@S@|Xm^(sIGK#$;d{>t37>qX^HNS=l26=+uKF9Xpw3A96VkHMLVF-_gWmTM#+!*8v?>ZAjsAmj&D7lY8$cT_z'
        'n1G0#roK6k!Z<X+Ks{s|Gw9cIgOKYjFTi|121&J6IGpOyyu_&7X^ZxNI7VPWjUC3WvT(Km6rZq|pCxKA6Cms$$77Yk8`EkgA0fn=WatBauJC7PXz<e5L6!$*'
        'O^hCNf_3oi{X%%Hl3(K^0X92R7RtD3s8sZ^hZtEV;M5vc6Z8&c=v|B&@wbhx(4^`E^Boyo&zu^mGDFTz%XEoR>Own?@n^_rptj0Lhz(#1<|A{ZXB`Vif{LWl'
        'WR4zAw{&;6<&b%CWY+$$c&W@mO4ACu4)6w-O(v6%pN0~Wmm&$@C0UH*VF}r&hOjmIfcqK)1hiGm(+E&;9%XOQS7TTlhBAw2Xka37@jJ$2t5PsFf)K)WjF;0|'
        'm`ZD=^NBJ_pgwf)#~O|fYWD95{s8laMJNM=!i51}3rJzB>2TYH<eQvAhJ8Iwpe5J}Y8hoPYpBr}Q$2_dV~b;l&@)OKfNY6mg$!v|194nT8L~z3n_8Jtir`s~'
        'oB|kdRgu$1XJn2cfzrZ(uD1lu>ID?L;TgqY2cj-kvjbO%($S<i@*{19vWtD7*E?z-fD{3eAPzhlHG|9-Q`^PZZhw&B$=<e2n9Kw1vn^P?%P5uR@!&p(<<~5('
        '>J!w4`BRY7Dcp>jkFwpvwM?jp@P#t+SOwmN-AC7iB2*?W;Yfh_CaTI+mMpL$(}SlljT4g{?kYy<Zih@j7#>z1Be3`)&+DOxWyBMu*s2P_8Qxt?Ymf;JNV=d('
        'q4*I9YLD4<5W8YHjHKmZfWj~1<g7eJ56nz(SOE*usE>4oGG`4BUdi5o9H9RiE$S4Y_9J<FNOOl>7~BjpTf))n*rbhqcx3m|AtXYRtRmkV<P>!DalRAm7w5p`'
        'Atx2g7&2lc-ng|%IufH)fV;51T@+9X?#g36xk}q(JlX>FOB~C>mj@yZ6CTxMXdOb&h6ThReg!~m1b}S`eYhYz3nJ(MCw4v5K*AwT!d#b8=pfK5^i*aDY@#k^'
        'TH9)2E(j?!tsWlsRYOQyW;Nj^`-v8UrPH72iH~uD(VAFAATd~=&5+QBT^Zvj5@TEmQw^oX8yV>G;Ki%2)E-(!*1dS*4Z!HMz1J{%PES#0md_EB79oGYb%Q$;'
        '6F6sK(IZj84jpFlEbewR+M`v*P?|KS3WpRjcj#^MOepBdDX{mF)&p##9gG0!n2u1NV#vT6{zETZr{G$~r2BNFIc(4v0>%h|)CYZxQX}~AOcD?nC&ueMT2+D>'
        'Gs0~RtF7S53JsekC-fp}ZzbQw=vW5Fia9)VA0R|TT;znK8a83!#w_7w6VpQW@s1Vn!369V&<XA}G;*YO3S^0f*jFw^vBZ6d0}xS|8Y@;}RCP2F$#Etftg-{{'
        'QmGA!QUmNTmMCm7#Hwlv7b?6J@bwT!23kCxuY;WLqT*!6Sxge8rz8$38*D#+)U?D>jy6Ei#+;U!Hr6Db^4NXQE!>y{A+>98!Ff-E82;=bAcR4{Taa3x@j6)k'
        'j;M1agoV`>rQ9l2yD^_;n;znvH65spSpy?gNES_yADsSZG-I4(;{O0``w^Y}8#i(FMVN~X66#|)(m2e<Ah(zpvJ!sBfXoR6!s4Jeg<HWMJ!SDMh0%sqgqduk'
        'P+rIBVFATnST(MLK@;Bns22lR=5|wo&M*Q;rG{*L+kj`W>I50>I6+|@qO&BNQJ~m86lt5Dgu@hC3*QYdI9_<(bL+cm2WTvgG_No`J0x&0sf1AmYmD38#a|$}'
        '%uGB6P!|AUifMT?$Aq9xRm9*DjL?=t5`;OJVH5%W8I!_LktpNJbVwNh2QcufIT#|+`VKV!Wu@LjWH_i@fbI58v_)ggo5K@dU=^AG;A9>W*?ux(m?j9`5G+rf'
        'pb#!$F+P$RB|>mRpmD^^_Du%~(83O<y8{48{B(oqgjow#gz4LZFb9VV!+KfM%n6{e%xvk@-wK2t5i3;aJq2ViumID?%MyWvuzrv`uF+Ip#r87>1;Hm>0oJAI'
        'Pkcj0xvr)o|BwnIZC@7wqOo7(rPAEmmsz0Gjr!HY6kMB0hUVdHjY<u8Tf+B>PgVSMfIKZl@9+?fM88%!830gWiFPOk&v)Sa!}gRDVGB~f#{rs<+AF|daIqL^'
        'vh6ablFFK`g_GSeiQMEMZD4l!qN6sUISmiP>P_Ixu=V4#^ZlwG{m8LV%rI1H5hW03Io-l3riKW+GET#XS5#`h`pGDrXT1dzT!zO%f!@LeNBX2OpgM+C;;b=g'
        '0|nPcFLXH7Wq=nf?}LdU%Os=FnHdyi0A!S1NCrSZP}vZ8Y{HvkXfgg!3@%l~d=2q9u;rk_7ler`?iiTB&oWAo&kL#kY-(i19i!c42H`5LF@#^y2St&kDy}uC'
        'j@x7Qq_l@3C7;8mMj{m>PYeTptP7?W_5`#@QHQGiHI6?sI@M(tD0(G{`P7n{Md8jFzK65#hM}-TBfR#A5Ex^K<0kzN^o}#kAVH(U?=U>~Mj12^Gg;YQWAFwg'
        '5rAZaiSHWjc(cwYB+F)i3>rNd3$X6k1|Tg-SqQ%Jc9LC^CR+Sr*~GMMWM>TclNe1hW?T{n?4%VJ-fCgIB-9K%L7Aw<`K*oy(LW74QmXUxVdCxy)ow<1BD6-l'
        '?*jnBbxh!<o#g`cl%z^}<BURtVTIkrA^;Y67&ZT(K7&hWN-&6ACFyvS0_gfdAXHScL3Nxk>+tk&QpXcKPY%Wn%bA8JcudAZ2tB_T+T^bsn(KN9p>_^PDTdCj'
        'V*l&u_^=0&Js?l9CxL#v#57J@Ubx^=iyYBE*X};EQ2a14yk})_20l)lSPQ*<LGIvxFbjQPPT?*yDX6{SzQ9G?q=mv`hX0D_VbT^p%@cZ2ke;Qf0S68op0V?)'
        'O@tl8sYfe*5OxV8dLCoq=2gViba@Hwh?+!;%3zWho9(HB8uc^I5dAcUk18UbIkS-y+A22WQ;<WjFvi4F46SjLhY1E(I!(47T>@k&K`xi;$5Dck#vj~^!QTK)'
        ';Pha_qM-6z3%`^ZmDn!P6t10xjrV5qk?`IOjxKb<P0~KbH6AluNvYwuyqE|$J_^|sik`#FVv25@9Q5=h@b`?mOQLX)N0?eS>)6I)h|UWGhZ!TM14Uy=??;>n'
        'hjbXon&udGC8!EH9}P_kM>&&eLv4(>rMo9hI%*O~EVI!-7GG0FGJ(H?;EN)VDl^(4s}3&$t@DRZM8_!l1x=q>BQtoB*khtxL(o7hqqq=SP>cl~aopKPp+jQV'
        'x&{z6i!L5MS6E+xT!?sK0s??`Py1MSZcLZ(#fcsCx*eh<TpwF9WaV;->>-dNstQzl5H?_sQmTnX3`xcuMgkCIq!42q<rEwWu|WtU9jZ<228HSc(S8qx-a07+'
        '4>x?8V#*jWr+9P>TX+;j>=)E)4Rcsl5cIM|ol9s<E+J=~U)YU<eKF+%ctYwX3s;#HO0K#W;iUu@j{{v;I_RGVS}4$=bs##4e#{%)WpG2xGlAd_`*cln0G=el'
        'mptYW3M@}#57Oqw$WfW3ib*_!;&2WXE<~u@5%`3>Ts-0)y)@=h3HrNXtu`MqBS)NUU?I-<NO8cflG8qLbUaFTX&sT7dU^~9kN9`g+7+7wrbx>4LIwkb>jxhw'
        'Qk)|O>&#57g0U_#{1{}<D0n~8NA1_rVj%G8FdGnYhLHGOkLqWCgaH#JD1(K?t8NT>KSGJ)Q0DxI$;KSirD<4H8H=k49#JN3WyY?>JUf5ynBYmyL`Jm)*YFUn'
        '1lcO(*ghzFFyShNFq_Vi^x9{v(wH8(j{+F&pDd54nPeCjo*g?!6IrBK0?|SPf<tdGrd?`Z!hR`XxiaY2g}7(ONIhmu>Le&2kvaT{(_y1yOcR7w4z4PT(qiA!'
        '&=?QVY|x8Ex->^~NL@OE4$PdA$%L#54mJ%Bv*Af}`1nI0=4LktNBo#Wn}k2ggmso^Qc+prDYmI^HYqJ4e!@VStusn<iYcr>Z8B+?CZHemv5UoTW+aRdx(uR='
        'Do-brTwo)3{zwrPYmX_)o|_IYT%fRp+2b^jcYcKL)B)RRR&oW3UrJUmjzK!W%;}>ZM!leB*65`1FQ1S3zc5+H+A}6=%7E_)mPS~HgNaLS4ahNo4CB`={hw%P'
        'BIbq|EuowI6Qf!b_cAkpiH?{8PE1?V$&I^(l_*T>dDU@H=<R)_?a)u8VTSqG;~1jm5>nk1pe418POUgX)j)*}(L<W6kLf5Ysri)7>t&!a5H-l$G|Patbq$+N'
        'ED>fk$P0tskyLFG7ffO_W);zPHferimmXwDbf0Q$0F(mj-Voi1Z3AurkO{_^7%zZ1q*|bFlXlG*shxi))>G5EyfEDIV{(n7+twG=3bhZJ2PzJ+S!D>u7S-LN'
        'o>VY8V?a_2K+`E%kd$ahZ6@e8V=0)!gj=RIbC5MZX6sF&?1r1YQS-t_F;RrF6##nC(Tmt6#);Fa3hSaYGv8u7&mOa|O}f|&8(|iSF^^yt?{J8=q?;UuGUFU|'
        '^YVD@5b#t3#1C<&Wz3n<DCq0c^_w?kbj&0&kCZvp`R~yW8!*`y-};!t0?{35>LjFfCghOtlAtP^XpYH_M1ozIp#GQ$9?SrKL2TUS@L<H!R@db*hc6?|cumoe'
        'JgoSL!IzeI1AmmA2Lh!q4X{o~GvF0U%>kT>Y2JdeR-EwBkTIEuM9y@uGmYV}r(9Ms@<eNhC+z;{S)}g<&jyU1NY$j9#(ZxG;wU3u5EN$?2sVH8)<nd#h0iLb'
        '>m(iEg})j>sNi9}D6qqz5O&fg!YEGTux|++y|_~0s6o@2>{S3gaByrG;UA2e+j;c1aFTx^k%!TQc_YpcgE*gzP!lKG=@^cRkR+M~9{L#CA%H*XIWHNx)KLwq'
        '5XTKfe3V*JeN(LL5#}Z_6@bq?#oU0y1~G)i_7r`?3eQ)@#m69GoG$msb7bC4xGaFUq*Yp|D2yp*6PGE?Z<rxV4DW)Zxalwt=3NFVnOf_EX&YxGn&VwDoRMh|'
        'Xbm8;j0%ULbct~hyN;Q{eIm4!hXB-o6hS`>`IE4WaLptqhW{*Z9?g?A@Pl25!DzM)Zi3kjVoEuGnqk89u@|go20jh34Mf|B+3Ae<oS43da*I3z-+a^ylK@w|'
        'Z5tm_rBzlC?OI=vXeOkHAxYlx1z9i@lWHDk$p!h@ItjzgFf?UCZdehoGE9z*8gTO@CU=-Jf&45KhB7__aE7tqY})j=B3*zhjI-HpFRbx!oF70PcWHZvFnc8>'
        'q;n-iPdc@X&zNF@i!3gR=K<c^n$BQ>^un+K5^`9eQgdL@Jnw<JZgO%$_V%P`U80Yu4unWIRw^{Yf0`79&D##em2t$HFd@za8=YmY%VS9btcuAJvN_HbKyj1B'
        'OftV&IG$omzl&+j&WK!$&!$zqO{SREH-+n_3`K*gIfo8gI(?y_M7%)Xb&^pEe!?w~r(zU?Fb_C2qjQKSl1#clNqyk!a&YdhY7*;zg$A8ysz6z6?qQ0t+p~7c'
        'EZ!3Bsh5+YU=J+lhV5l~8MP52i$Prq2JDg_##Ca{8N>5XpHtmRpK0SH$ET7tEo?`iJbd%<rxsW{_Bn(E0J_0mzy~;PGAB=VIoE->7GQhVQ61Z3O74WciCF*P'
        'pC1Jf^`cCC2>m<W4j`_x4hTg$PuqTcX?+ed0-gzvXBKx5CO0fGk4p_*A#yRz22F%WhGxGz;yq%kN%@*#Aq(>Z+)Lc-AZ$fPi3zGND=mQjkOxTP-k&?uzvpOl'
        'noJd9nbYSbYaB({#K0Xag$^Co0fB`UCaPWk5UGVJ(ioJxhw3I>?RdQn!HPq=qN)@NtK^MAK|(sE8ev{ECe89#P)Hyn-%w4bF%wjNWfW%ENyx_YJHUt7-`}iO'
        '3lGy-LWdAU16jvimSjZ-F$0z{!hA%BvFgJd9$IlIhUuzB3Q1@Pk)N11fOYYgOj?;`X-+Zal*THzAPiU9-TvC5u$3wjzb!JeBT8OLA~{##%3#Nm-W>4{XHQVV'
        'MdKUh3m99#{E>l4u#bS0q4&=+wZhj2C=v!+qM7ysoF?BKsCNotY{3RJY}Nwll*TC>WM~tc`XSSD!?`Kg4wDc=mT1Ln;9?&CR2j6#^IyXVFwLhRBLqkh!y-&j'
        'Xew4(7R#*TP0&}-6ApUjAu|Udhe4#F1Q3n~pw<yQ6cfJ-xT-M&gpmcpi<<)Q*}_}o|CM!jNs=OIvWD+_HGlyIi<zbL-rFAaoC`EWj*Og{s>+OT2ea=-_0{%0'
        '5sf}n$m=Dk_1hB{<(5$E8c)Z#jc>*+v43Zhf(G4X8C+I`EAp~;$92*lGvyl=%&*ey$%hsuBbD#pCP|fL$Ovw)Y+l4C#zx4>_3gJT=^@E50Nwud>xm5EB)>Wf'
        '(<P#73aPi<jaP8G&ZxbVv2L`9{Ur6ZG<axBk5E4Lnwpoaf;FmfS64^Eop>pcJi@S++t@7se1EyH-z`UsAbX(GfAO-O9Q45Vsp%lO@0$w9d;2HWas7UDM52dF'
        ';BH|5WSCW;+d$`NwBQ~0;yPTA4L~>A<O+lGow5yT^GBr)<Fk$Inx4Y$?Z387c))&DlGhP7<LWLAs#|GBK47?e-_^qS-!EOFhjyEtT5p@QZcvwHX<m-tnYI!A'
        'Z*{?2GVL#ILi@nx2zk<c+LXE?xh{G!qg^M_Yyr^^=$z=MqA(<0KEtF@kSwq7gYP8&xmLeO31@1Kqtghj`onZ3Jg>Y<f<3)yg2#$4i$;2S(uc^>YH;jm9=Jqe'
        'rgkn+?wo=vn_OdV{`v)hPX1V*O%y>iI9VEeFfv5DLvbrDDiRSreJBnks{qQ$g7ab5Ej=R$F@KY{s4NIKmd_g*%G<60^9je!O#FHcu6(PU)L2DFX#rS@*UwLA'
        'T^X&Jmu!UPXK{cILw?>(g#EK5v%GqEaHomn(c*E?1GFh=CiUix#C+~-v|B;Gx!+7p<oT2U`TgYvY`TD}?oYP|)(4K$Q7?K<F__<V+dq|`p(m1lGOCu3$?y(w'
        'e~#nqa!?#EbfwwI)gpGQIluet!)U@02eZ@hlWayeS+=XGz(P-&ZW+~kSD1VWzB^=>Vmnc3Snww4``qdk*`mb=(xQf47`UM&-}op6d{+*__K6T`^>Nl=z!P`#'
        '8@C_tK=50<AjL&Ky{}sU0`1FMkJTH((S20Rl;Sb-f%grwprl$%f8ZHsox*03>O~Lq`<-EKK^zI=ShYb(mXo~A>wybV)4KIg8WfAcEW(E^vR63_khe_mPIg^P'
        'b8v$jTJ;w_cB9CQkx;iJ4jqN^BZ(BO<+d1m&A}NG*WJW`d6am~5=h&i!{5)h*%{E2%vFD0n`y&5BC;(><(+<Y*wvPZVSNgx1!hR5XDc))fYtXpw|cVtYBPYA'
        'tNdSB!ZDVe`Sre^KV{JgVyq1KK0Z3j)5a-B&DqTo(Gf@8)@EBBh4?H(-x5vc5?sF?y!5ExoWnpDkx$xPSC`bo1`%d+m2^o@>={>d&q4}Y=brh{#5&cWRi_#W'
        'zP(4K&*PBn2^TI*y!O(*iu?F1S&mZmq2hp@A0=em?uZ2ChMz?TebcnKiC2X`YYL7TE`#Wv&4O@vo<@98C6&XKwu=Y;NYX_GF^f$1W6}})$wf8wAx91uwwOEo'
        't#Qn4yi(sui~HmKg~@eBCVU<$R7{K|WstHOrGh`Riez4m%_d{~;qhB*XgJmrQ%;oKwL-}gpJ5F~*NJz8PnC&7g;oX~&Id57?$P0r!re(>FRTmx2uv^&`O&-z'
        'bXs|kOrrgkT*<N%@ly%LXMnD!676al^g|M&;XD3>qS3)iVWUC)=0V<E<A-xOsG>@{=JowK1^$|@pab1;yLnGNU>iB*ndYa)V5?X{eD*BumEe=Zfu>^!PA`2L'
        'adB9xuhB_OQ;9^BAxzC>s{j?H%D-~?)~efp$!Z7ny{sCmUc>RhK3*kUZEqEhkK|LcpOWoDd?4G$25}YcngnPaAV~X-(7VjF6-<du`tD34Ahf?U9jJsh|1XPv'
        'P4?A!o`PA-yX!7-eUGpp>>J-^FoEPMr(~TL>*gT5H|s{kEd9p3Gg~w8Kg-le2lM{JpH|7Y&gOt%p2VG3fFrPA!nF>WNkyk~sj2>-r!;Yp(AHBU^V@Q=Vg-=A'
        '82>(fNE^jWA_p?nvSy!h121Z>S&Mm@e4x<DRott{G^KpQ%r#0Yg3hKIVg5_kQkq!TL9lL56(sz*1h`lUZMmm1vEU(3emgMQ*P}JnRJA2FbTfJd&0meR=}Xw1'
        '=2iFtlUeXhaVw*+gAn1d=_lFg`<-LGF$M!+R6G!}2_5mB=%a7dI&+*tMmhPvKjaCeKpsRwQH4{o8TTJJ<U3Mf9K8a`o9_KObdaPHxNgZ<NN=O^1lLg879~Pr'
        'x57gJWT`F>%O}%hGRUf&esz(G?Yrh=jRiLj&E{@2h#iLtE|{Dep{?J_XF}HdmKKYGVTkOd$Y@N23q9zjI|}6QudrGlt~u_@yN*U0CIRQ*65q&6_3kf40O;>7'
        'CEbA;$d`p*S4aPyR0yMRrPB9z7sB%L46etfq(Hs|X8`z10n4fVsR038j-o|9em67tH-z8%Sk$Hz%`$dM9qxzlflV{EGKiV{JXv&ZvyKjI4A3fN|6QU4c=Sze'
        'F~DrgoS=**K%h>1s&Gmte<xA4xa8;=cSxJm6KDBHlajJ70I2HnfoZvn^R5V~JMGH`%UAC2tZvdNM?{bcq~2$^m?0Xn%wueLJUC<tZ=K&yuq@{C$5XQ;N;s+<'
        '9MGphX1c!D=IW^e;+LGVajl2nQs6|I<tJp)KH!q`8+XhO6j+dIJ>wnB+}TD#!x8notjN!&b^a!PMg@t}_)geN?Ma=__IXi2qrcN#9fd?7658+(&{T>fWjd2f'
        '#8CWhlrCh@Ok?#26MTAugD)AK#m1J!SY}yq7yg}l;`HOhtX6O;H7ISHB}dDTDR<v!`i@dwr{Zu6nH<%cBZ733{xfFL@5f?Gf%{0nbCmK(#{ou4TUk4hxH)gz'
        '(?3j(1V1LD8~V0N`oWuUCiiaCV2&PaCaL9k3pgUwCW}*dLyg#mpD=-Dh<Rs8;z)X8GZ+QaH)w%Xr#b(lSxS_9=!j);HMqW#4{>%s8ELm?aNS!tW^FT$HtE#D'
        'oh^EccOQqL2`2ZM4MB9aTgl15$ksnL0PZR6#s#Vr&=g-yayQkT0zkKtc&(ps6*vL0oPPkqurhwslXmiH)68wiG^6l(Yic)rpXvsQj2#AGB=32#Q7auMtK^-0'
        'g|qlMFA*w<5GwuqC0*=^b_evEvty3^g$TMDi8gc)&>0o1$M0<Wh%BHzMi8^8f@`65&E$_pMo@8*>r#uRd8-=K=V_p}KIlX})J&h?Bv|HHbz5<=`pHnq?ysDN'
        '7ETpl>aVUUZN<&49$MMa9gF!u0zQ7#$M+5e-%5@8T!p9;2bLu6RrBuk9qAa)Sbt2*uZCZ*YhwQqmx?O#Bk*sc@6IZ1NipIVHa#f^wlgY_LGz)i&8f+qapWx}'
        '*1(qmXn0}M>U#B*9Y0Obtf7*@-kCH?0OhwF0qe%yVQwScsQEl}+k~j>IQlp9@XUset0po(?1a42r=n=p*xUl5(4N*^>>SaOxIzOPCHl3K;q&*scfh!UpN(lY'
        'uyFNl>xz7IG=kzv)hNbg9k(u%DwWwGLlO4NHR{W8f+m;9){;rV=>FCT-m)IN#F%g<_h7F*^+={0q14v2V?cAK!z#(fpO=f$4v;MpvU-f>Pu_mnIhBwoPQ1fr'
        ';%x-9T@IvAGJ^^N1kGhlN-A1nXtY>LwLMX`MP!wuseZkKrM)U9;wBd&e6G-6{M2<mQczPFm7WW^Mb{xPu{aojQCnJ|bplk#<^F5@7&?w#RS7L}(cDBSrCczJ'
        '$D4OxHF=N~&Jd5Q?c1f^%oqEaOQ@`;PwF_D*~hA<<ICO|Ui%%v<o7q&tkOpmCZ$hQ<bx^5bFYCXugaFuzyDd&Ns^ij(?)Y0ECe(v-q!Od1?ic5i!j&T@AxE)'
        '+I45yo6UM*6F`V=pjqie-D?Ccc5&Dijowo1$@VCG@{;}vAqqUHR)V478;NNp*7;aBvwX~#ZF=9H0{3l#YQzv+du^Q6`C+Gr)?J1ntMMegqJ!5Gn+7bJfWk!?'
        'IX?jw+gVkd<MF7RG<owah4^@rPsX_9iS9jI^!5hrg<-N{e7TTjY=iZJg#Ke_wEmT+H|955%%)*1P{fgxQA!uy&u_PXWO&Rn*-VFZmAkU;<lL51_ofgTG~mYI'
        'dp(uw=c8(%#wqMzd@p{&-RV$*x}VqGHgtRk>W|I{z}{4{D`kFjtM*L;^%k$42#W5fuVl{3;Jy=IU+uMiegxk@{$3*j3$O=dSkd@LsN#!-UmwNlVZ;wFfp(^|'
        '0@jUevTa20%*xZqWAYQ~z*^N|bBWxVcfufMN4c+i=S?b4apiY3`2eM5>wecVq0yh(P&Uf5goL)l8-Mw#rkliOL+6zvoT-FW^YBn>o*FJ3k^UxZXnm%&(3RUM'
        '#ZKQ_X7ERJw;|(pZLNbqM7wBd@3(ZZt8$wvbGn&^IslG)JE+c!wwR!b(*f+Un0*xh0?ac3>@_3M$2giT8lJiy`9Q&^_KIsy2nW3B<`1rQ+LpjChk|JNf&}Mu'
        'wt2l9tnLNSDf_^#&SXE{7~>3--%)G0^>dT_&>2#)));q2B5jpbtJj@~^<3}b>%zLq8;cTWit}_-z$GC{th}xB)5ddB8y88{-3R{`2^(i-L)X>S*ZA4^$Jdpf'
        'oN(Ty5hTjDTfDBUmXTD-cy6&j5(<icUmSv1)g$XeF)T;-V^K(K&h${DUjQkD23YozG^%*As)n9vz|{5=oJ1?t7SKukX6^Fye2@m^dDyP@?^4+ns3{*t*hgC-'
        'NUF@dVj(M0CIA%Uxus}P*R=~0e-CZLC^5%0&-W#HS?dAg9=Fn<Bih?q5`P#S;ogNVr4Ne2A1a;amGSbBmik>$fv<rx?L>$j78vctRLNSOl-4P+ofdyoB%{(}'
        'Z!Wc&Q{w2GE*2^g%cDbhvK!?alhD|kYFfFmURROsbvmyy<N9qROt5NED3&D~jjNilJFwF8CY3C~CRs-G5hGN(?`fk|x}ur&uM{!hiQDnL!fhx~je(FjzA%>y'
        '8YJNvPJcZQ6;B=qj3hz8+`2-n7DvqJM!(->Eksw$j`!Vt2!*SO>bjhoasEOp*+y@FQbZ6bG7F>%+G|{tY);pc>bPW=TBw9MF`twe{SMxIFrBqRa#d|yj~tfG'
        'vd{=VPcmuG%Hh_1Sg!tJ$i4^Pxg~np#^LH+AQi`?Thj5hT-zXjOQQQ-YrE|irpLHY>9;gld*=MBU7ts*RJRaA*#8R(zww0FK(Dj=tR#(xkn7;fwDqf8pDW4m'
        'cH(-s@8yXjVl6_1SgE;B(3Ce`-BoPbRA*P@hes*xvH+QM)l(<mY!g^1x1iedPq><s!DeXGgYuAbSW{C{Jfo4R(I5WeO-HLd2Rcyf`m->`yVAvDCQhjGoWVIR'
        'GuIh&&G$aAg}(Om9A8l;YloL>{fE~d4iVX*{EfH*d(a}VWH?THE>FQ`kg{$kI{cRKtzVF<$Lz2sl~>k>LsNIm8fig*vS!N}ED3?pW-OZtl=vI0g2$sSERDyJ'
        'PZ>$_PXzHxN^~WET>^83FJ|2w-^<pv7$VS3^P|rxeHe|3r^HQj%+66IhT>b;_hJsmID5uKR*Mnh%1o!o4{Fg2b?^x4+bfQCn*!<u-)r5v0b6%fG9PH6uacrF'
        'j)fm+U#fBof^{RYI=azy3W5JP87tOL#~Bggy>9KE_%ctgbLbHtQ;SSrjUf<`-gg|A){9ywNZ9JDiKNKChgiP?ue@2FT@gIBObu&&L|OGzbeC+JBkPT*da9DT'
        'o+w;_8_GDgs*f#^J+Y-+e;$P`S@c0-*R_-d#-6zGY7<?kuW?G8bJcnRe?8$6JVn@lox!o_`1h(QLJP?Hccc!jf)-{YX&PrsVo+dq&6#(ynn9Fhsc{ce)LY(o'
        'Yj^*Hy?0iSwKzH^BynOrCAuZDn?HRq^M^Q`@ym!4-ZeT+_{uo(%JJ9Cao+;e^r%t(K;j!L77Y!1>9`HhD1$37*eW@ZK38C=qtibA*>tw@Ub{nrBL`-w%q3Rt'
        'l)}-=mxd@&;Mw}v!S!N?wfqfFxF!m&)eyN%<nGdG93Bwku|50F+6r4%{#5mM4>zr{_}{fMCEvIDH0>fl+MCP(@|&sS`nP5Y4^B%D?!>nMhOiC(!;$4%Ez-4@'
        'S>-Y)R?|mmYEHH%VXn~Ok6m55pZohfP@p&vRpoW!JW1t%3VN?mwa-Ldf~C0TUQ2Wci(ybkw>^s}x^8#^f<P&&qgCSSFO7RTNC!JAKPA9QF|}aL59vbKSVi~n'
        '(-`)~_<Yvi7k6=%_FFlZO>HytP5wc7lcrmqEtdG81^x+fn<0u-go7~P*IJccy64$jLV}?FTLQX%fj2Irqdo3!eeVu%|1l~({*BZpQlYyGE%|O%JN!)F_s$;!'
        ')@kBECs{0fxen*d(E9uy(GRIsfV_JdFU2IA=Xhod8_X`di4C~Q6k`R!NC1d-lq1s>0Ah#jUK%u*KKRZ(<E&YUL;wR%KwaZYAlaWEzCwng*?Ac+<)2;2tbTiu'
        '5)_ybADMfNFE#P*^F2cE;_-^4fM@p=RpiZ)OdEV=;fvMlS}@~uU?P88K4<7UY`i@C+k0uzgSWD_-$yGVZ@?t!+bcMdMSTVyA@%dSy~yS~V_mmU3wkc{LKD#W'
        'baGOp{Tb&~t~7RjpxY7e&eEZJ&aLscqZ|$Ev)EWeWM#DfD>;*N52FFn%J57T+>mudCHO5VL3iP?$(JrO8XZo#3xm@qAY8xkpLpI!@Tes5dzPU5AJF5U^Qvbo'
        'Czy<_N6SIP6smAjJ(M2{!DU8mW}@1&cv(JT55`@K6iM_*hzTV<DvaI$QgwY=i_Xq!6~`4!;%IyV;N46d^V_pvF}i?R!sZwv%BH#wjE7=W-*Z+*GJsOZ?L}-1'
        'g>G{^Xx6t%x^ViQIa#i1bXR{xI5-hx#@$0V{UKHBC=<>TwKC>HUcO4bzKooeF8F2jnNX5Snhfc#Do9IUP1t%-D*g=GlKD>XSfxyn$n8HQ`dvu2keO-sMdlWJ'
        ';F{U}Z2>cVw-D+lFn(Rk)$)795^Cx>D<u!9kox%yyKK}x#{+f>Z7?_aem4Mct3dv>h1H@YdFI&?K66w$*g7aqLWIl>JCu*hBiQ-74+b+qK49CUuN*?^!k#2;'
        'BfgT|1rz29dA1(u2qxiY0A_y6x<fddUSvJ5TV1!_G-1FdIu&IhrF7MSTV$;*lf%9ZR-T}2uZlFGwhEa29L+2M_cpIK7C1|2e#IEKPVKKRNyHx`Ln5Nz^8E9('
        '@aXLECX8ksG2tV7yfq{qG13zxQYlro_3JJ4O}MsdGT^O0(M->_Mo>MTKLO;dq<J@7f^=nl-9;sNK*ku!&#T8d((c#Yazz<XN+Wo;(6rWpIT}m2jxC;Ddj6{d'
        '<-OuzSPR41n<$Y@H`(|sjSG8I;vgRdQ0?hfiEa^pj>6E;Hd^;yWY#rC*#gU$$s;Q0lCYh52YPODSpFe`e4A%~c0aMcx}EWReS3SQLNm($kW=p;3iRVBVr07Z'
        'a(`V<QZ!w6*B>o^$_&(XGQK+YOuqB(K~Z+mV-R%TX%&ywiaylJWTpznD$P_I3fc~`P!-^TCg-LGPfxUv>w%Zo(QX*^7tMg<yG#W!;hvYco~;izbIBm?g7v87'
        'g$R|ybNi0oR-G0b^GY$&&DWCzRu;T>{_#~NXTvPzn-^efD_-H4(KX)Hizk%#OybZe;l0uD?!}9j<|%uMIJ9FXfuPeOqmmNI$=&yzP$&XLdQ!S<9nBzan3qvY'
        'U9D2WlZm19)^#C2vYjcr*M-p}r;EYnOfYZj9yx{iAc3!nrI`#&!FkNaRjMCvD76@hZ_B7;ZoRo-j^<k$jM?E`=P`TkL_QHgs3@;G@r_@8lJBG8_%M8{)?<4c'
        '?PMYmRo#o0x&Gui_}Yzo&^?<X>d4^}+DZfiykjvV{(ZfcNBeV;svcvQb3RSWaEqH(&u`ibWj#ph#0o4IvG(=Ahm@&WolQawWA2)x=C&&9*Q^y#wBk^RFV?Nf'
        'SaF`C>B(Fc?=PdQD!$b`83f_3Y;P~m8K#DX$La^aW9gUb>ZT61f-ST{JZ2gh!A%u-d&j=!QMkW#!=7tj$h@TYR^vLPMmSKl&v}$7$qcD?&gz1tz=HY0aw!q-'
        'W>S4-dfE9=cXk59SiT&b171iv`bqLM%Ca{!83~Ln$0(~g0uszg<;OiqNI4;D&xXTi;gqz8<GkC^`~D!5dsO%3AWrQ+*edJ#4~Z5l3|YD^k@YcqSlt%BxTiiZ'
        '^UNr|kEXm&Z4a2?WA9vgl_yvUs4VOAGBItxxQ#zaV@j~~%b&J6m&IHu7YRKSkXMUU#arzOf!VH3ePynH;vHZKE}0w4!1@;q97j75eivPG)GF10?hGb@{o(3$'
        '50v!3u+r)vuWY&vv5xotQ<oZfY*cc4hu!YDYEcYsM-5o_UxS~NyQ`2HIZNh9QB)BTTYN!8TO+BxHAkT(yaO0I|CrR*Hx8CBx%aKMlwOO~WotnvY9cZCbrmU8'
        '(UQ{s`9+b|u|1VhN4(^3?eM++V&q>3T;rtVff~*nWku54xFX<?pF&%*SY3eL7K$~^g*P<W;P7ep#XC}w8qkcRZup7ClB~3|@}T2(7eJa(L+O60W$y^+#KG@1'
        'd>!XcfE=20DVq=i=n1qwSACl61+c|l-S=HrJQ>kcqCDUVB_QQKH8kJA@v7YLd>IleY0o;}3_=Jc-Y|ITU|;_M6^M=2TR-QUq9ON)4OFEF<i0|;C3OG(GaKSq'
        'JgFjTh3u%@&C0G(qcs^LfyP=ibx^V7Tx8ZvBkJR{qc>zBL8)BiOIb>=$}#t6QZ#5VEOsjnHYzq!Yt!dZffJKcoNmw`TFX=ioW0FGE4C%D>=7lLK!;-Au5)E>'
        'zrd}##75cRulI@#=qwB$dD3wvrL+M)Z@5cxGw)+If(tW-g=tWqoaMi;lL?Fdse~VuQaFOn{G*1tBapP~%($f~-HDEafwdAYi#maRq|u~nl|XPZ?O}{Dcor*6'
        'il3AU)`ptAnPda2MCxB){8QA>h7Y}!1}g+uGbYo+r#J!LauhrJk};k?DiU61=-X00O&a*ac=XvCApqxoy1JQfD{9#to_M3@DYdS(tk70*mJKzscfs!+&i+!0'
        't8|a#(35^uzsqEH&_gzu1WP-br>FocH<)kGOU3RtYE(gpc<w((TV>GWLTyJjB1g-;aZ|=GueZ8uae)v2Hu>*Yo@F$>$>G6<*=y+u5dzxeWN*jU6@Ir;eij{J'
        'GR7sO110G@F}0Qf>c0|CRWzzIIk9`lWCg!8^4ZR8X;w+qd15w=vL%lDPi_I?-Fi`TP1RzMlNwRSQ82f+-LQEe<6W;{j7%eEw%Ja>J~I7!1T<rIhTH|Mcmi3D'
        '@&S+J)^hGsD|{QOJ)S&;?PiL3_oR%h<7LS{JDM6>?fEG@s!tAl_#t_DqAac?FF`_El<Q4N6zF=!U{mp|DNirwr7rXMP8Ns|Ol!<yzsqy(3Ttyaw0o}<%-9Vm'
        'F;|gLix?>uj2%BPPHh~B^`&{TXcWpoXouN=f$J!H_l2Ti=ry+j0%m&lNIyo~+M8u?Sn8ZtwlFoj%C_PcidegfNK*uB$sgMP<RM^!pLQ5=p?rUq{Z3VJLnW1f'
        'hEs%^Uou*$#ZLt8Z3l`fxBoj5$7$ezqxwg#qyM}}v5!9kcGi;E4!_*2BRhf{s4KRWA}@M21?My%F81vSc}mh#ylGJa9PR6PuXX7eCBlz|S_VJFq06w_hP+x1'
        '3OR2EElDk{Umug0X%oAnWJCGjqqdkG9|4az;$e#5qn^E?{0T3ca=)fbdpKzsme<fx64H){MGt;-!e?4A&8BCjs=j*<%V~5tuma~2*2gn=Y&F}-QELQE?p72_'
        'ErhC-ai`*ABK_mE+H>RAfI7pOz&&Qc8I#PE#Fw|SEHIDVK<j0sE&8tO@d)l8-+we3AKaIwJrKXE8ciW9sEll%U3$l*u}b+tB3Zv3OFqT!Q?)S3#_Hb8(Jjhr'
        'J<WM<=jiAzvBj`Vg#wedQY~l#O00LT7PJDxsuh2!?{)Cu-r~Q{3Ma}IZzq)E?QC1Bok7HPX9;pOG44Sh3K!b<%W;kn-8-QRE4x9!MjyLJHC{O?6iDG6zgu~?'
        'Sj&@4369?&v`Bw5D=PpY5yc%B_G+5GZ7t85o#|%T(cqN%#&UbR=jy>D*w!yS0s)R*gcGyzl9zI8t`Ab`^g2f6ZFQh1FpQNiqWh?59K&w1g8)z}X5>0Uckw-K'
        'Z|gd|{AK`G3Fy%Y69r8(T7_u}8zFYj`xc0kRczHnClKkkg^6r%{e>nx$DhCxSbN*Dx4j^^c9xh&JcZ@56cH$o>8#Y8gM!&}XJ&QOh5IJO<pPp<>s<R8T;v4t'
        'v3H;u5Vn)quU&j$%pFi;Q<2K>WoUR+dOzLfQNB%g3tZM-{ur~wRTF>+lfqX+!S=}8L9||2LTLtMLEG5>4ups{Q-YNGG69^D(y<2aj?;7)#s<EQ<_=%BGaP|i'
        'R*0pV%lEf_yRCo5oh0gq@o@ZBi~sOK8Q>H~*qUWM`pCJKNqec6G|!2Y+^?gfPOd;7+~Tzddm~HB7Mc38#J>Vo@sa;H_-#XFof?K6Rl{FzG+=D^&sm7~(7Lur'
        'T>tDT)j8Bd!i0(-vFhS8IqxE*DmG@Daiy8c&9-|&d<{-y66Uwgll4nU$BqH$YL!^Lzp%%5<+YheNsTlcxb9X{pz-WpW&Hahu{|8k=u|OVmu%&Y*lW*sSkVM2'
        'BFSps5^rQD6_k5tL`OwTOT2EtGUKdQR6xR!Z?Bvzx7%6z6HH7?ijv9^YNzOeu0edU4lqm8niS&_UycvuUI{u~M*_$p&^kL7KV9u_DqQW}x^sRaS5a1XIXBj!'
        '_*<AfoeviSJQUN|D_I^6$`;`E6y3dv7<-tb`oQ+^$_jF~uHx)FR-?hfPPZ*NN<kVe&W@cr$_6e&{8V_Y8-A;P&c_!LhmmJVwoOVlMg;2WZ?H;eC=8~o8%CVP'
        '<y>Dl4Beifp88N2tRyAh+aGFwEP42#mF^v_9{HJ}X+cicqyJhx6Lvm(tDEc^l!(VDrO2D4uq{l)8n;<-DX%<AjVT+!k|zwrN~`dv>!vk~=UuMBCJs$>#LA^w'
        '0I2%M#e#U%vW_0m+K{Q^saxWrlf0p_)dki4&M;0jd;8tN(f+Hf0P&zYDez=*NrXVXshVC~v|)U6ce-dYAYV4{n)U|X<$30(EW53hI!<f8)jHG3pjFO;EvJ;;'
        'SrEOf3775E_p$utO0t3e$*<z*aB}~!Y6Y!(#}Dw8=en${3Y+Qto3s2jJ`{6hX3_r5<GUaaCv~k%ISt;7aNccQR}Y?$4AjJ+HTMT!Qt`DnaVv^v!KJd5YRVN1'
        'x>RH7o!|2dXzV?>M`eunm^;!;Ys&rjvuE97N59PM|4?V#`Z|t#|N3K5Mtv_ySKq!L^byB7OwD?lS~kGIE+jr1=1P=$8T?L9rEj5W`ZxQoQ8;$P_tM>YPD8>w'
        '3r7mJH4-I|nAEn%>l|llzLKrc{iQiZ&EN0Yk@U#|GG-~a#}>Q5k7Qi+2J!C|r?TATvnRK5GuJCQ&-#x9Z=7Nvsg9fa>RcHCscdzu-y!PE+>rfbu0AhP#B{Vx'
        'BP88gN3d|R%9}({^^QwWJzBGdqOAl-fK^?QevTOmV0$*6yvH`8>$NSnG!Y}2>ya3-df0a{4L^@^l_}y3(kh9EefC~qsswol&!ZM(mNG};ZHC6}djjP5K9fiP'
        '9UzHX92sbAywqhc6P-Zj?p$qAUZ9jS6!fQv<%uhn8pE!;-zCXO@~<MH<+>Id@V|-Gt@I1&N1*vR#B2KZkSZAJ1Zg@8JZ`pe$sezjw~WqxKVUD{cf_Ci7@N+d'
        'yOyaQKb>y4spC6<`NelJpdgO@!Nzk}Z(h2T*WU*ahJMpRm$LJ<`Lz9C?|&x`G5AEAN?UkzYSaeZZ>3f_2*Lnu)z9Nc-YH?{h>3U8*%dB@CHRtItJCanN4W2u'
        'EqSq7_N1t6k*7ZG;5))+^)6JljU(~Q1lFvl%;i`qB18Z{N67|RE056akvYrePT?=POw@K4@}%=o`LV8cmIkRf$l|J1zWx7khhhu}g)-MJzDbUI#GqAnybYqu'
        'zRlLBlIr-m{UG|!w?-d`qQPrSmX^9E6&AD#RQa{ZOFJL(5jos<mGVR=2N6<Xu4Iv<r!XH8_B2HIMvA45s$}UwTz5J5Ihc-qMP`2WB>&b{7iq}Kem&N$Or2Wx'
        'J({XoY(PPUEu$)|E<cJrYbSxbRZ21%L|-d9w`_=yKhDm_l(ndbQCZWBlNa5Mb<r3g!xB^UOZg_&W4s9&s8ANpji^HB_nFqX8g^|o74KUL;TzR#KGrR^AGHSC'
        '6;!*7s}iozyN*b)1GcJyengY=+9GxJO;JF~m-@8$!SSCfVU92Kl`3~V&rIJ~tEF7C(K$kQR|=HQ98mRkPm&RrPnpFj_H+x{=TAZheH8Hh)uBK%Kw^aV(U9=O'
        '6J6Q%%`S!|uPFA3C!X>R8g!dxTk<!x<`hn%wA)4#-;6jnV8L}Um-J4@jhvU?@B7vTHnPQidNw^zKKVg?R$Dy2F6I1#LOq}RkDrPfE{wmu&c(~~D1G_a{uuTy'
        '9B=mKnfIlPQR*Hwh4JBAn-n4~Stt35n!;)YMg{f9b&IGVJkB`j`Gen=$&mE&^|0N2Mn}R-LHsA`HEC|LC<OxEwbt2*WTgqQ1Qm=#^<ahO%Bg0I)^}iUxo(P1'
        'i+6<xXGu`GIp>dnXnOq?8aW6iCd{3)_<R1ruWl4a3^Qf2+0kyU$ifTieGv5-ZQa82dIb6lbhC<hYHPJo0PWe0dJ1Qcwbw~CE^x84%-dK4F69f_d$#pc<No+3'
        'Tj|p+P0jm(6ZgGnQFb#5du3c%+6j(AafjZj$uGSgW!{SrH2*;30r`F*UZszWuORPNy<OyZyfnAJtK@vypAlr*HIIH1M5nM7Y+qK%FAwd#qL;es_eR{4h?)Aj'
        'hP&7~=xD2tn;nNrRfnCStiLLeTCVac((s5@-F5##0Ic%V7`KvA4G^wCCXz5!v~s?XmlkF{z2%JzGMdB_B49TA;7BC%o1IGGVwfg`ES@#F9{z352xxqJ3(5GY'
        '4Wn$Y-{1lyTem#_P^luKG0{c`RCLyIL=ubGVutZb7Z7@Lc?R=dejg&irG!I9T%~N6-ZJCN-RssOQ{472!q=BnE_3M?2`?Q*u1WAR#B{Q@XVGqX>VNgoS<+Rl'
        '3Zd3+*Imd28<?4(aTJHWd_Zr2?=!=kv)q0_el)v$Hsycjtut=%uI?p$;#VK6Q=`f-?sT?LWTAI<#h&bVV$o}FaQ&TdxjRi<H60HfGbzc_snbD0Mbbg|)Xpz{'
        'oine(^Yq|Xn>?;PX?LZwc#`a;t9=?qhFmNm7P_jK$S(<BVza?%_dhK_0H<=cN_i*pIQu%t;r{L3D}L}qaeXIj`gka-7}pyPjv#+Nk-gnpxmVa$y$GP`r2-xi'
        '1zB@w=sSK90#vI>M7tMI&DSR30+_#;HqKr#B98%N)4@j)ZWwp(((FDC8ahlrP=&4}Wfa;)opN@Z;7QJ^&%f(zAPKj2UoXn4{Juv%nY<-}GrWV6jWERX@XQ|j'
        'pAFS|>5eC<sg0*2>jDZjs`_3dk^?lYXVQQwUIb4iE~53?*7Lw8_NKB{j5KA=c#TkLRMt2f9DDcn#0Xh;-IjRk=VyN{o%wA}p<edRe-Gi)q;-pTx)Z_nz%vzw'
        'Ef_~O4B~-$u4WP$8=M?_hIG{*pf@~$3LjVR%70Jao(P1e@(`2D9G>UsQ+T(3c1CPz0L!^64RAZJ+`%QO&VLAMA46>o{AcWWpqMpiBKSJJU*x`Z$56bXgGH`b'
        'JZ~nI!)9Uq-djN^U+A<`Ff(vmr>=~+kMAJpE5aN6?A%*pnz`_qW$o3wvh-3klaBow3nLV%!vGF3tiEH6<EIhUKHL@FcLgHJ+&Z6*vQOT?23&czn=}|uy~cWx'
        '?}ib*!fRAokCeY}jZAh!^d=y*Ga;DN6J)=h%=%fbnd8u0>?jZ9FCbSu!2YM&{Q+9`Y_YfJ&)nM{2WQVe>Szv#e=#AW_@UCnWXIxfpMNsxXRI*jjc2)t4A!*K'
        'BRrxW3)4RXRjAc!=)fyu>TUE>^W8V93q1UBG+sc;j`<s4OSuPp>rYPMtJ*2Y%sQ7tO>+Dd9aWCFVKYlmML7k%t#m_%smYJn=KTlRdTL!BT_6SFeirYF+W4|{'
        'wClKP@H4nK@*dNOe4G6{DjU7)>1M9SAt=^+rXFqx-K)V=LzF8q^VTC!yD|1ZY23c^88Ai-r%ub0{FPf1;Q-K&NbuU5zlEPAbAFc9G(;^>9trVZL-LQbf^lqS'
        'RK&qezvHHtIalFg>*X~U@wisrNJ8BHLBijT+#X<ED*sHVs;#>dxBCn5tU;_B*D{}k?JAd6Omtud>X=H8pDtw6Th7oDi@s+DznjQ~=d2;8+UAL2X*63Xazqk`'
        '<Q#k_u@TupVkD;OTjjq&rh}u*Lc0m?yAsTCD<*6Hj=85w&N{R!CSEu1_&XbPg1nt*I|XF}Gu|ln0lofMuAe+FzFS7nLS=jLk}6`pQ#v}+0bUL1a5Y9xd>Wz9'
        'I+jYO>AQV@Q2DbHAQK}BFD~)0i3RFT8l81d7OB+<WKzpz^p>Ucru;gSGkAA!;d%X%KEx#!u{7z@RtrRR_aCB+N*DU+YHFvVd&b%o<93-sJTHF3tAa}jv=OZ@'
        '7sJ>a&F$}tlIZ-xPShAucP_W`R<)KP^8i%_C)iq#dGn5*$uK|9-j|~m{r|60uH_L5AadkYQ|J-rCryLzr{<i1IU|(Kt7ePvFe-dYm+Nlys7@Jh&0SwJf;$7*'
        'N3>01RLj4cNP|u0!m)SYGZCQ&;wia5rX?{Q{6iTe{AUP0(Ehy#I4O_xIM8L)15o@>hn{7s@Eu6DS>N{7L_#sUI2Dsb^5`K`a^Y;}iY}&VlTfY~n@24xUO@)n'
        '{Wp#1UeMbo`}<AVS7}R@Pj867>nV8(pP++wqcJX4!4Yi7PpM)-Tmnh+qD#Sa-IdJs+hZUNfW{Xo<l*bM-n@5(TnpPSMw&)<ISrwv63AIKUldEZUej4r*QZ|m'
        'u~izZw*K`in`ox)I-$*dUUuhSig61CJjn!Bh5_X-7X0FoNtWfetPshV@?c&CvDj=rHio(Lsi~0hw2f`%dIq)y7hR9txy6i9k|utTJyQ;fhO6P$hWz@Qw^ok<'
        'O>R&oPn*|<r-<%SuUS|u6AW}KO3l&y=PQF2e$-~C6M*p@$Z&f*odZyQ9g4@y>0NpT=^?)Nn7NKWbDCU29@0YCxRK~{CqHTNj{IsEZ|<R^njGLU7-!;yZ&njA'
        'Z0IUDDSJ&a`4nt$xCA>KR~id>m;quXwi?JK=QUMm`Nk8Dwthaq@VlP&w6n5i-m=l5gb&gL{-HlFLN3F^E4CdVxDfK5L}%Aux32#6D#Tm8*RUe4i|3B1;cR{A'
        'u1a0CtKYm{pcCtilJbhNx$wfM5ln{H)8~2yDjw*dDoff&1?rtOg6LJo15>qL9`LyO$R5e$z!!6j;zN0A%@{}gm{;$GuzrcJ?t-08FTiPgx;4EM)+dViSXA3L'
        '0ur}FT|HO9#~<<=BaDP?)$-IA2PU`|5k!3jQm1G-uRmg8B6NzFcXkhbY34_8^rMvhyR1(O{k(tQTZYn+fk-mpRg)k3LF4(IdS-M}g|(-QmK|Bm9nQ!bt%lXm'
        'w{;rXyNbpLkN*2}f<T5>2^dm>VE`*Qss!?UPY%PdH0<|VvLDa+6@SH>{p7c=TA#EPyfg4SX_Btw6DCH@2;y7N12%3ywZNaC8d7`Q-gS{wmfQ8i%l%8<uH_;e'
        'ex}OT+wR=3R~)t1w|hXRztp8Oz=uCHeP8YRJ0oWA2^FB8RY9cz-q{yv^3%RPwXY;1e1pv#dxt}98t*4@2Y)66Mkz-oiCwY3cY;YBEhV-!mWvr6fT(`|ZyBj3'
        'kLM_1A2)-y5+1r_aRI-I#~!NB60#GO8*8n?;ws50=?#7P{p(RH0FIq6kG007Efi=}>A&l^u^9y#am_q$Z4ma~(pTZImv-!lAvp014Xc?D!ctPnqKj}#QxDUu'
        'E}Y*UAQTRQZjO~}HoK6M2m{wbvz#&O00#d}yI73KGl^vqbNwzYFAz!M^)I>1?P}QxPG+)inwzCVfQObaT0Y1lDzsG;j#3xU0zcf-BgXMr$4z93REt*uqL0L&'
        'zfoUbb=f6v;Y<?ks)5Ssr5<68L4zAd&lc>W!;P;<?PPN?c%P};`vo$-M!>T=n$?F{Q4=*D*Y`P!DdtJc2z+jh^x`067%;|uD@j<AeG=AI<y#Y;IACsVZH0-)'
        'pO;jH^$(8{;&R}eE_6hL!d$K^7pR7>#tN)x2expiMksmR2W;CfNNjsXFR6t}PKk51n2Zt-dR>6jQ;rVtlpbnzM-lTK3mM?OAU#_X{P=U;Y@;g2<~7rYq{NUP'
        'vqV{&<#1S!SJ5FdOR?<xWh_?ks+f%}6NxG-xRZ`&-;>l=OPuvXNSzKlYE<ibhaeZCKxdQwo)zfdFDcnh#Z=*lMyQT%X07`QX>hM&=vJ44VwHM`VHAy-<lyXW'
        'vJd$D1xJ-DIjorD3<!CY!#)5T))~9InlZ04<R+v!<C`nDMld>N4M%zD?%xJRnOu<l!_*vm!UXUur~rntOEo_`zgMvf@RaY6C3Eo|1_K&_gEd8IDkXYRrZ_lC'
        'Aid{A6VJP@G%TRP0rELI)#g#yl+#KMe~T!zdIpB1)h{qtJvB)tSv4v_;qOQMpgay99+AD|JjmX75+ie>?}@Hjm4brCTMEcn%H)!{jLYl5y6zo3Uc{E~8=P(G'
        'kymajprLv1$=<WRsd1M{%K3Z#QieLT!xMz&cq{m7Op)OL9Gfa+@2Ezp-bcn^h4s5B-)%YXxG!40`e6DT31;br;=LnaiT1jd6?ftvlf&_)oui+DprXd^Ux{Ec'
        't)2+7lOa}eY{T32pjqZ!TT_>u^5#r-vIVK~=&jep#;!Q^nCmJ<iOc)=6N5<2V{jn5w49f`S}$9T=B8NH2q@kJm2RPc^zuh`kL%FeYu@d^Ka%oXR$(=4exL^)'
        'cJ^!HLW-GY92Ef(_bRs67KY9DmiTR&UvBokJ7cd9eI2lD6?~h5TwPv4Xh(9DaJ?aOiyQUi;#VFJLYGWv`(@22mWp?1_=(5#CJ6Rv4b;ZBth}kRCzkW`Qq!GV'
        ';q)xaut2SUSew6BwK%YQ&lveClhI=jgCL(bx-L2)7F1zx<v4S4b3<W*CJ6d_1`NlCD<-wi_YF!o3F|-TQei!|`<LK7abHW6$YtPhzxp_W7!d7gdN97TJba{w'
        '%5ME;PhUW!(Fy2%Gec~l(+wa^f4r565^a~n_L#HUS>3dI@`!)&Z0j$fa5CPaBKWRi{55X~t4Eo16jI<_vW||cXzwxU<ontFL?I&P0szyo6j*w=NHrAK+fzAZ'
        '7MTsa<lDx-3%ZY;&Sv|2g4=@O(i;&1B7Dn-FpHiTW6F5}dP<b3<mgNdg*u+r1)TK<3!3CS60mi3x8*5vXRC)ABtfc>p@dEJJdGa%QH%xT8$c`=g9%ws@6$1S'
        'KX&5%^E}twE%>wx>wdrg7*bXD#5ouYrJm%K#2Pp}pvCVtjW<@@_YVEp?R+ScB4j-}a9%USQP@E*jCf|guFI<~lEfgysP>ewGFb>DRj*B8M};Rp@wHMdNrm2I'
        '{1{GW6{knYZ-}`n!s1(QX45Zs5f@Tzen&V|0@USg_STU}73cDKD>|NmXq!>sUA5Ty7s?7Tei~C0+f&!T{-K7hVCjbjI4YuTyDQjavo5iKuY{Ff29Z@$wrEGY'
        'ukllJ|Lm3D6)yZLa@-2l1rxW*#91FG!+PCJzcv4BM0Pb5PaI%I+efWoyu4$}c3>2ThckBuvbnyCx4&}DkaFL2uok0qM;;|Q`!YO=AKN35jH;&qmy&a+mQJze'
        'MV&U`C#~MMS+@^>m1W>e&~s5)FLD#$xzUgg)wA|-eWB87T9vro0nASjl~G%C{;;I#RIE{qaqJ;9are_m=NGFD<&yTT>bE_9dP~l`Qo7>WGzr7A`F@&W8E$2T'
        '+4StLD!eRXD+HqYSZ-yqq=&2H)lkGRjj;U~BAS0I<^mk&>U6~e&f&FF(RkFhpZb`DUyyALpj3+MGug6>ssoPVO8O|uWw|fef=O6uAn%&4*&Lo$b4-P$UorZW'
        'Wb5dEOGtMykB;llL;H$>xmehAehvM!NzzK5^C&Yk+=-9GC0~U;J>_lZ`tr}#YTo$I>vNuO4|cgK_N4f_G-|EQFN{xYlv0F+JE<(OQD1K(o3It{+r!>t7Wv|!'
        '+KK(E*hN9D>$3!zsg%_B4ElBxCD1D2>y2^ovGA*qG1Imm)a9z5-=y)d6U{4ExB!quHLcIG)G$w^HH00>(CS5te*vWrCACL`r>25!b{iFvx@XK{;eWhO$3wHs'
        'Wl+o?R!5j``q5k*rDRZ}ysCd=+N)iqt9T*Mm%!K~p*uG+q|<Q~%k8n*%*xffTnUQnP)C+yqiWd^#|s11o4>Q%K$e{A*D_n_p^7b6@ZT=A>iW)b#xe%H{#06T'
        '(AT6|1qBd5Z1N5*b@VJh`CR+I;=HCpSHg4y`KhIXY>Ybri&$OtIiFC%`3ujosn{1fYHgwC_qKlcLd>Y_K<^s)uA`N#dTj8%9anW+;j*}&n(Y0HuS6l*XJ;46'
        'w)=S&pNftoEZ#vx2~D0l_h1gGmW74y+h}$UD}zgR6q|JWEy>UDm#@3F(}Qm9vcr7pad6%RV2gKJ3337yY+*QAuF5B;?}U&+1FeJ)xp7u(XAbwCPt7EaS%vRy'
        '!!d(Bv!T)>Re`fdj&X7sRWD*9#B@dq{8rZo?=P5wIJ~Vd>B3T0ZO?Nxp4=&gp2`4IQ-@b=%}_(E-rkDIJYh*|LSK$&i{>f7<SEx5Uy^SC(5fovb>M&ukO#a^'
        '&4n#tS<T2=wj#^VI|5GK)?Ho9L(}?WYm_;eB$<|mMyMmML#goF$tQn0DSdtTTNw9ur9{Z$u<$}>ziVsCsD1J}=DV+#D?Hgdj?x}a0dbnPtZUxH>#VcyjR{4J'
        '*(kH%bG`9hUdi<79y2SuB;A$dH=t4XAg4{mHceiQkk7?ESB~FBJs_zd>EGp4O$SEx;%zAn)OzXwpKf9C)ucsfa*?l8F7RMR<vf=FTzJXVu&;i}!v&REJ|c>J'
        ';^e&NTi30EN;C+DfhERp6NpQ3zt%kBPC)SxAAi=g?}m;-Qr)9vt;ZIG;7Wb8m&PW?Ju7%nvGswOXx&h$XJ^mAZQnm$n#D^|7Bd5&z&*<)E&VQHRKaKU7$u?%'
        'N^#gjmCsQ1AS-5)s}|wk^F;_?L{$o7kL*pK8-zrkj7GHo0$%Q3QH3o3Y*`fk@gF4$$8x2(r&LOB(%BtwSG#+UFd$(0>igkl0E8j{Z%qQp1nD^JOPRnpRZr&;'
        'pFu%<t;H;Ou5=Lfy>2X745n9ey4UqGM|Ls}<8MO+Wxq4&BUDvxuw<<}oVn}jyU=<NYZ%I-oUF##5rIKJ-feNSR7r(B=C^Cgr;_0E%`s56h9OPVr#<e@4)P|i'
        '2k_OI?0;Hw6uF%ZZ*-JGawJF(AR4}pE!PFrt7_+He*CJql26;&fMCs9d0>>c?Dk-3MEKDdRAf!$!>TGU#nKNwq|DYsz~^QBx1Ku<PjxxPJm1okNP|7@QksY*'
        'khipFg;e|XfxB>6Pk*BUH&-2Jn4$L<qmszF>lbkU9JMZc;vTX)&<s4KV{jqMdZE6qh0;9DrBB<_Hk|`_V4)Z?o~?+>&Kt?zfWDGVI7j2XdcWbb7K}m99;>3-'
        '8YljMiFmPI^X&r6k>JfU*=?huU?Qj-Ng_RuGM%134<bi>`|x;hM7u(ZR)7ST{gG58rl!)$&4|tHlFsd_jjSoHq;>Sx@}piqcve_4y%;)vmc_sg<{uFJeTfFf'
        'vuo(%9xmOMS$MsVajEF29x0-ge7K%ITi&4E-x8dgn<o8iZ{<{Q^b=9IINo_M*RMssDy^a^M9lQ4&gPlVpD0|@;Smt-(K$p0L&lkWR&}G98dH9WyenWxLdDQ{'
        '^>?*7nUSf^GdQc-iihW91AIPD*Jw{xO-TsbJ1pUp_De^*m-p(K@he56TSnHHUr10*j7l`RN_bn<{Wk#Zug-!Swq}aZ_?C-;Tc<;M&aHF=R5v4dM2UA5ICv&8'
        'l-8tZ0&=Pn6213*95R%?)kdNKG0ewgraWn-y^&2op(Q-1z!LUgYEr+(GrroJo3>E7gst(%u6akuO=dfLUzrv=Zl?2nitckJrZ)o5Yd)QJ4GVs!a45rI{Apq}'
        '94gHVpoBB|8g~to_dB~O_K0K^c7Co!g)y0oliKjw5kA4F0ch0rO?3=Wnax&7!!wUuCywW=oSsA>RLM{mWv(*Ldjh3@3ovI^7KZ+vB}m}``R{1nFU9g(=OVzA'
        '`$gA0{xFUePL_+?*V9SNE4Q8`@qGItxk3&4CC$DqtAx#nSFb{Hk2^%zBcZjG$i=yf(eXr%RiDblx1g%Dzp5R)Wy{aRJDMu^2<SPJmSRg)p1{lppNN0XvWJX2'
        '_}^6^;Lns!T|B+3@VE<1w;psycm%;`*<%f$TqT;1IyfFMOVuo3R|%I$1W5^!eN<h{`a9+iDERbKl&4M#?q79PaF$Gi+bo`gS(%L7_ZJy?RH^{kUF-=Jzd}b8'
        '{)&eAKAJiOG!lr<sF|0;(xWmn-l-Oi4aFfPee<sCV9!|YN}yzoNAFO0{0?T~MK4k!ON0=s(>ekFH$M@Q@2sDbpyKczWHR<$@Fd5a<~OdPnga}jOoWTOi6Lhk'
        '3pB=7E8j2ZmpAU;7+=h^i7Td#ut;BB?MKZ=^ja#yx(S_%$=2~sc1B)q-Xw0xRQx{c20S#nmeute{I(`i#cN1t9cF8BAQ+cs6dX5-%wR8jck+Zza=|HAe?u}N'
        'cTev#Dhki~kQYEzRZ0{VFfS0<{8sV;B8-5;f&zbPtojq%SxR($kP6wXIjirgBvIyfU(LF?jz;|pV&M=S7GTx6LW;_tH|zLbGE{pBnHAVsieIM~sZ=<h#cmYO'
        '4#9L06^@2o8gYbW^#^GA#$K9+_&ZG6e^@4^z_@#_vgL=nFELT&VSDAJnP%QLx%Kb~&q48JpDHadS<86_^Ldvc2q-a0Acs8SQrc^vWA{P3+zUG)HuXfczH0C|'
        '6XwD3aBel3vt{=xAM<rWZ>>y{5c1eEiu?K&5AyM1l&DG{Tn6#=K&#lF8be#`OdkzMWzBcjSrSRYO@VZ`aLjxZByZN6?C8o2o`&eE4GD7SK|;ugSWi)QMs%0S'
        '3vWLSsQ`KM{rypnG)3q6^UfBiH0!1-`WNtw>ks}fQ}HMH#NXP1Rr?BZ<SO8cSA5-&bg)Q%C1@JXo7GqOqbs^nlJ=Hps_`5pBS3shd>#{a$8s6yv09&~#cerB'
        '3_6d}GinC9em-)A<R~1K@hq7G*xtbCs78$^c%otEvu(`6CKsA8dKL;(-)#zI#52A!mfa-JAa)u~lvAI~HZlP%(9yo<m>Okm&!WYp2sH<dKd$nra6y2g#$Td$'
        'HsWqQE3A6;lrayc8V_92kw+*DAPwGyZ-L6jYU>}S)lnJmajSD@NR;ZB;Q4zDaecox^Y3{X0XtSJFr#D9NbsfAEW=dj;U&JC24hUY-<r(gV(2oy$s>CiQ@%gH'
        'HU~{@ADwx{MsOsTk0`tp<VOM{W6s)}Drh<E7JO3mH%Hq)+Wf(9!SW{@RaO=p?|1n;-tYqMByo%uCunj;&;d18HH<;}oLE0~mDsH8KT!2mX^U56j%l8rPLn;O'
        'L56Q3cCYE&c*1I@f32iBd=dm&(12M`a&r!)$Gx7v3MP5q-(FdK>rscMWL@b;<V&*xC2UrbzyXEXe1`Q?Op`?s!+VWm9!FH(yR1a(S)pup0?gx&W{VKypas7>'
        'x+9}^AS~>j600J}CcFasx%SbPlLFVS{OUyrq8D%?$^H6H*-76W?a5IoSC%$8h9`=)l9oSq#vGcZL58Jxe=|##t}-vHF@N8n0GS#?9sCAVR^!j1f4B%J?#!aU'
        'r<<ezZB-($N_IZ6dToE`$2){45%ia|-zs^h9V%JEo4Bv5Ju7O8)v%e4jj{$|sRUp>XH7w_Jy>;^iLLHlBa;{du4q0=FeJ~%s#81m{S|hV3hSs=yKELON1P^B'
        '8rt^+7}WIHa_qfJdqAyKVKTF8m!Ud6aZ318x=53a4v%pOh$_jJJ|!}b>uoC%yrhY%A<%LEf#pNgW{BD`VQ+4%>o@bOamDEh&s#fMh;xB?4f@&Rs$ui{v%jN7'
        '@1x~VNh~ld2vwylBxZWZ(A#LpK2hfS4{Z~wSKj8&`kG;GH5Tjcq3=PiD><inC}MREhND;C3_xUAS%_A$@DXygMd;Z3MTSZmjAFB-mjjzJ+3uEY=btI4xI0>?'
        'n(2uLiNy25XlXGQZ*2UudwYVjuK+)c$E+a0ht_pkV~?%qb7cF!YvHQ#2wDY9kC=oqE*gaME=**{io3OG&ioLittgCoGsepU+OZc=1S3Z>QvYDEjNR8;<-%iU'
        '`}Q2Fw)xM7U4g`g6x=vzS4PRX6&vJNVJ;UzX1ndE9=nj*+npK5IHL=xaVLnFs_&-$|2_(n=WqU|!?VNkyxiW&^}Uu@kji^KTtbqLa@^(PO0Mg=0gq-g-BeCj'
        '#yADSHt*dd3M_pD?GRkR#wy%G^*eJ+O~Y~Y@yiVe%o<4kTfx=O44|3pqEuIVR9Dv){%MsjyU;brO0)9229iQRc>h>qI!eO$3@^l@`K-w(10PxsxmGRv*5xna'
        '#q_kyc$$e<j;ox2S=v#PR*N!X=qm7yBd7d;>u&k9CrAwKhGWs{2p^|Cfl~LV^LH4xJkiC~IrJlRzDXFIrKXD+Fi{bHjdlbnjs3jp?ka6gd%5EhmUYyGgEIOD'
        'HXCnoaDRCzyko>(b!-eeb*neQJry>)x+@2In9HqgG4FCLJAW&rf!mCFKx}+v`W}e@_L=;$*GimdHh=u!TC<|)tgg3AfY$|F);|Y5)lM=23n69F<o_ySu(kxz'
        '!?}8e<}`8#Kq2doq;ps3by@~zAOluaH|yHn0*eDI{=OzuZvtZoo9Y;*$jI4pW(Zf>5Cle1;1Pm+Avjxpgal4@Fe$G$<Dgx_dvq@53~6l>*3uufk|7P!_SQMJ'
        '3PnL6lJxu{-y6Yu2U0ncGW2I-?zAQPnKd6(%Q6j%zWj4ddQ={h-fJr_B?sml=@~~`o7NGbb=pnh?yEQSNw&z0Z7bHVMPSSnQA|_|x;p2d;`1yv1GV<F5G38)'
        '8&Pn@eDV{l6<d7OxEYC?sE=YZ01c!frsl8v70vdSpp->WWsq8C?4I|#c6aU*Y{MzZx<w#4Ic}^a)mU9@#>M0~Zios&0UqaTxNYxS)A>+pnCZ_^+kg<&ZsPQ#'
        '-^!DZ;6Y4!kF#@5_I>{i*+*UWOn+B)0qc3*3#WD_t@`C%eF{+vt;>`v#;?=u<C~>-(%u%LG1)KoZ#Xy3_PP?}`x4dDog|hJP6?m)UiPxg^i?`hr#`(LGW53t'
        'I$9YgF59ew*QkvMhjWEa$0a-eq%wovU7p*T@e&HW_WM_7&iw*xWg%rEUH)dN(wDkd`CW@6mNr!rkzZjs-Q~wGv+XG>;uAL2tB-lEn&JF{?_EKBx!*t0;lLr|'
        'Z?23TCL-z!i|^7`J^(kj=jbd~r_6az3f^0kmfum#!H9Sh8MI+ifE!udIYda+*o5A8y(b|Ll$QOsDl<yD&yHh=QV`$uDzovU!B5J;fb**~dS;f0TNusDh`7EQ'
        '^{yZD?N`gUO|-#WQ$M9VP@I@chx>gC05TMQk7Z+RNabNDdI9^+KU-?yoFZiJLivUC5s3Ivac0)kOv?69toH>Zw|dxpH_bSmSIkH!N#i?89G{e<1gR1tjE+FC'
        'QOU5s*r*9!y_K5^)xz>(Iuf}Gi2IY1_y!ekhTV5LURAWq9N)9)X2Vo8ti0OmU!0KPHokYo2c$xNBj=*S>p&Tt0l?vNt146n`tq2-W&VlNdz~|^`m>H3Hw^Wg'
        'k9yPs*!lC2WQI~$-2Rd6&day<lp9Q*1muMWW6ln#S^dN1rY9ep{j9$!-F6e;S={8T;Gq$VVW>2t{Z9gW_Z@q5YGkTgy&@L&=FrGywR9!eTK`d^6UJS9osgVl'
        'lfE|o_0~O!0%X~T9sQm}R`Zh~YIQ-KbMm<R)39F!brQ(tWz6QjLM2zH!eWg>yVt3{Uc>agKm1WSWJ&GRMTkXv0Y}wLwxB>WEjcH{|AnI*#YK*uB-$`?<Mx;P'
        'PC<}~V5(~mg5e2dcD9ZGjSEDFQOmb10kWpvM+FvfNI^(ESp}46?$+{Zl<&Qg1q?V4t3WGTzq{v66*y};*SQ?Ppl)#^<w~)}O-ECte=XRON>EUcM9nG<f+Ajj'
        'sO*vZzW!v8?@k*5zfWhz5J`g5+iyJ`*$f4x?Z>BWL6fyFh17PmNdMoDzxuzYdu4L;J0~rPa@E#O452cr<j%wJb?=sJU^-9RNC~zvShqjPgo&093H_?1=Toal'
        'ma*#gqZUTC`MmJT#rADqUOT>-r$EdxSItDY>>bR($A2f8;C$;JnRRL0Rxh@FhhYRevc>3ZMr}BmP%P2V$m-Gs_;M#dfJ1jx6fj;RL>ni5S^rdz>N)8MPd$4M'
        'yhBj+DDbJuiugMundhqx3&aLBY2EQ4N1eE6c0T7{LZ;1P)(&PhdtLuYgOUNa-h}q|CwS;(@U7snQ>`K8oldt}<Pkd^W$&~1DonH^QiK6@&!&amT@fwsrLyB;'
        'cZ>$#UOJ~Y5LE<>qrx2tkM;<%f9uHaskeTTM+LH;^`nIL=g&E(H5!F<ux1F2LVC|#pNS!gsi<$FE*G$M4M#|FMK5u$$aX{%+}p2yr4zDq7+3F+-o$UM9(tCR'
        'iLNsN_anr(0uhHmx+O!il}Aw-6U{2`YH3P&r}Q@+y(<4`WMRtBZFEw!L@8e)ROLdHKHv#GKgjNqx353SoK+opRYaJaObK*(72ZmmC)76ljgs&vFtu6=S%wt9'
        'nW%Tty9w#`rnB1huhJ_sk*6qMY%Iner=G3==dZd_;G8LZsi1aH_w}rkd;SRmTHlQEZ^F5%d^ThzNA(eO;@|uw633oUdY`08UUKaJY^N;V5sK)mN}3~BL?XQz'
        'Z%JQ|;C7NPqF=u&C)7}iPW@61R@t2hLB!s_F?%O01F*PZZpn{lbd|;_{iPFgYr%XQW2+E#rmFZnEn~K3#U>h!w12chY7-AnRKY)62?5~VQczEwYbziKRAaV2'
        'Mk!QQ;X`$8zI_+roES-p<q;-A>1mTR0mk$09UeesMjwR&GU_7yQTc*K-?rKyoJqpM53E($E6DKu<x|b0@Mh*EzbZy}Z{-U~`Ph;urKc?aGTHcKv+7Jq94nJi'
        'BY^9x^?7ZfNSvSr%S1&%jXGlrfEZhpl>`we8Rr+tYhtozC9dE->oH=(z4NtsY-+KMb{WkNg5~#1xW@b$0|pOV@d0gH@%Idy>eB>73l5@hNjoDBSD#96prIL0'
        '%L5nXsQ4{A_ABe{3g~8ijY8^jjg*umqGY_GOj}APDC5cQNI6;La|<?EB}9ZhyLlqA0Wp98t7)C&1FNmbC#pds|6YZs(6z3$OxW>RqSzdrg2<EY?LUiP{6dio'
        '0bQe>Jq?I$lD*zhle{2XG_^odclE&*E$qpJUT-~M+wa~bd+V_%h)tN>glMB2qDF3qb*rgXtzzyYN@)-EUUh{rs{~@^m)4*hi2*10ecMTpJDJ_~t+Xs-%Jtr5'
        'DMUe9b0lv7Nrg1S^0#EjZAivcSPqIw<)k7JZr#DkM`#@<n0LWsN5GAzG?uoO&&Z=}CDeU2!r1;n8z^TB$;Ab_+M$#Bb=E@p`Eg1uVN6u&{TXp}T}X>tt-Pq%'
        '&3k^0adk{VS-WE@Rsgv%oYV1U9dlROf>=VBh4|>dkL{Zl2t{vJUS@h|)UZ8*tg|Aqu*hI5l4koo7b6REI9l|S+bdtW_0B9!v%im7H;3+@$T{03U!6Fa(Wwyb'
        'Ga67gNAbvs$-F50J9_@H`o49<M%w?p=O3Ldd+d!o*c(}yHu6-GS9cYR)!O(Wolk*O04+`C`cbVd>UIh+>bmG#ngC*^`20HdBI0gObcsAEf4>Auf^{YEN*p!G'
        'u$Z^~L?ggPt4T)YoTA#^qs;oQyY-}KLhtW*hskA&_@8{F6E7&4c1q{@1?<H|XgA7UTjvAS!pI^fp_!$@*?$Hftnyg|5Yy$Mt)LgIujfqew-mwci`O!Sof6rj'
        'TCN@SZzrVerW$(+x)CakbdGsc;}p#``&f?u@4;yLY$dU7wqkAwr{ImJ?U%Ax#}O#adT2x1FS#F8xooH7zS{VM4hD2CA--I-xbK3j5BjjS)EP+-JY1Dr6V2*o'
        'Ixu93*B!%C3z<y>UVMzu9L5_P_EyclKgj$ujN_|!Z(@nO3h`){_VA5ji;TFEw2aX3hz~%it(MnB6@n4Aq)nB4BE&^sh8T{cwvHQPk2s0-U{<|oz-IJ-vQXtI'
        'jROI~8J$<v<xU&jicb2g!?AB!FRD%9JzEv)btFB0k@t$O<4V@V-gk2h#UyLEuyC6xl2tMMy{$?u2_PUc!M2BfDzF56#<}pM>aV#3y&zhw%CJP)a&&%-y{*>$'
        'HeKdh+g0pmDWKPt1^U@SqWy<XA223YU#|)Z!k9@gShLZjYrKL>uk-F1A!6L^i7&_xxkY4&m(6z}5l%W{UWT5I1dy}oY^`KV3%nnZjjeA60RQSe6Sb@(<^EpD'
        'E-?)H^Or_htZeFBisy~&ypkB8Gp;PR<BR%!&c<uEyq|Xzms7qjH05tWU$l{HCeH%~eD8eDd*&=<gnRpmr2x0+XHcq3ewDL~V_0S78*!(`3xuxuTrCkWoEQJ>'
        '?X2CR@ZN|Y*56hSvwC8nqC7ot-Sl-=l4#E=laZ-rtb+4TR@N_11<5_}%ry@aeJx*Ll<yp6z&_XsUQ#<dgTTm?;9JF?tnV{U4<q*VB^?bM3s!WUi;YIK0X=?`'
        'ZIjwjVtUJI4&QfFmhdaS;f(i^BdrEhhRN&w7%GyoEp2at_Q0Y>N7b(vH4t|<!zdjdIo0YDwqFKjt=OO^M5~S2INbG}Q)yj}p`&HQM-tx7ToyI%Gl@~9ta5St'
        '9$;CbznKC;R@5XT1ryogdc_J_b9(LGBc8jxie0=acO60VTb=&DQSSPrk6PhoauRMLCw3`6B0k<!D(_cYWC7(${zZknmAYs*;<LVc1QiLm3EUPTL+ut#VfBN-'
        'NELijdOFU$v%Q?)*B!s(8GCTCX|r^E6Qx^IlMy&WqUfdib>3gtud4jnrKxmF+qJ-cYIh}#ReOE?F5t4O(rmxMU_DJ8Hm21fJll5uz0aVq*6X@1^Y8q6W^#Yi'
        'Rn&0j_;EVOB-cZ@7udi)OFc`KU0lwe0h2ALvSGb$0a#Ppmv?9Suuyt*-*>xW9y8<h1+p4-Q2k3_Pi}wRC0?=fy}iQrIAuak>vKx38eiC5yiTSwd#cT@BZrXM'
        'RllvG<C`3R1njjw4d>=8xU2gSQ&2~^mwLsRmLeg1qlQv!_`q+34qv!Lc+t`HY=&QVhpPRQ2N!i~1uhKw{nM3QAlB&W#=1a8Oeuwgc7{#p1GLD>G#3w|h09W~'
        'v;_pS=o<6wBGPIQ>Oy(c89cN+<|eDFsO0r^ZElwG2xV7?C%=)V&L2p;2VQP!j&A2lJ?X!P<(C;*+v)fHWtCcbwL)+;DB=o;467H3CFXE{KKtHCv>!Fq$nmN0'
        'S3J>c6<Zmaj&BiZ*h267hCkW5HUuwq6mjclj$e?%;kZ|(8aF!53gg@J)ex`W&w^^zS-zvn*<PQR$_VxLe2<c3C+7IffU&IQR0D`K#3sl)MLEtG9E_y;Pnt2Z'
        '{+G!1s_pNM03l=!_4eE4>m&ImZJY`=^7HPVQ6*OC245bK{2lT{(R`sIU7Yu5rOckhI<SqmTrtPbZnpj*L;YTvK6+e5>zPvVJ2%jgUrI?<uA0we6U}BgDmQ*k'
        '?twE5v(ee<CNrWDY!<%v)d_MZONR=7^g?CbVsUspPnjT71}821x=Im3wP7#isO>;3S~fsvAo{*RpfMZ{$yBZ#03<5+h@JD^j)hSELT@jQKmyY?x<YG$yLSC}'
        'X}PhsSvkP#i-dD?sGNT^VH3aOb*!zAvlZ3mETE}#mdVz$P38LrvsPPEGMM?3k~A4Z8g4LHdj(qsj~Q}dR)Kq2e)9g0EZE+<Ikz~0F$A7jqXtM2;IfEiJJxzt'
        'dr#iUngyAkx|I@yR032B${l)1RehE6)<8aCDi#1wCBvt|*=9JudkuVt)$eNq(&^hG_iWd*aHzbCjMb%bpS3@;0mDN4nQiZybzdl|Tl@v<@F<eqc#Uj*J6GY`'
        'trH#EuM6lZ4Xu1kgWFVX9dmYxMqNK;<*?A|A91e;`W|m%I*nj&)W%8yAIa6RAy;GW<qAC=U+9^mEeAgM<PdLvY>ro=i%fLx%2N*QgvyG|X*6w*p2c+Ew7PVD'
        'GgKnFydVa?P1}ZkbtV$#EXCersM^j5%uD;Y&f`0>BM(@;aqw40A#AP3*=(YjDps=S*=VBGxr1UA1Urb^U8*8&W7}3FYFuvsaLRy^Q}MNC6H%M)btpLPIIi}s'
        'hy*lS$%9-ER<CX5uL(4&dg^5iWONe9?@x{B2+T>+Y;K=Q&M;n)860#^?HXrtvp`_?g8!?(-+&5cBn97FUy$gV`Pbe)(|^117!oVbTKOkZ*sF84@cE99-bRG9'
        '<@><KFzs+VMvItsF;@z#M^#i7H269pu@knxD(VS72)N+DujS^9!=C7C7NO!cdpX%*pQDCVWEOJ-<%+W24>KLh`t=MHN`gHTLgZsRI+{MK7rg!bXp5FZgoVdh'
        'QcFW48yF+-yYE73T|2h^dz#C;OuJtE_e>c3J-#cVaBP2}T<dRqYt)lP7TMcVIUcz3q8M)%%exh;$plXuJIU9|g0A7=!uGGV1`|q{&Vb(X&td8ApP4~asNhc>'
        'WB>B(HNYePiMqr`Q))_MLUC8|iImlJhVY^>v;6M>BLG1<a}e0OZJ~tGkHGYDw6Ph<-AcGbwZD42-|b>rSHqB#!yc+2eNh2C`8rK}vGbY(FPcEWG5^WlsE-G-'
        'F=&Ab8zKxIL4!7Na*wB)ADb|-T^Nw(-Vy@aexSExK&02M!aqZ0^LVrWB3My9>WF5-k!Shtz}iVq?(Znx8yO1CTt~n)EA8@0=rP4H^l3|xtUPT7aky(cF$0ni'
        '^HnAp*^=iGj@olq^5Mp3rJ3--lt*p@GK*J&FQNx==aZ-#zkQ9ItOfbKuq_&ltI@d>VTLGYYadS(E^@KA(5us~Fe9tI>eWyS<(usRfLF8$81)I6x0PY)vE8=w'
        '2Ro^_3PU@C7j^gkc5n-K)_T8@#v5@xMrt!s-=mDv_|QOsR}>-NcbrCvU}6gpr;G!qMlO!Sr`~_j-akjw-OSHuPT-em?rRz1m@!;gpXpVcrUz7>d27tz4!<i1'
        'gVJktoHpbIK;gh5p-<39NnK_H0r@Dmp4i4{L14BTo9Y=zS#K8T<Zl*mc3lwb%C$1>z>QV(2#GmGv7XKLcI+W)u4A#J@Dvj1Mrg^eg3cpy!GM8<eJwfJl%A$J'
        'TVmEqAt$X;G7?Tw{j;Qu?Q+1$Ez2HsDKH12UjY&vDO8(=(p$SCj)=^eDz{2tyQ5mWjmFgD<&uGAM$5V|2up7W8avl__e&0_;94uL^rWol6@jr{q9cC8qmbH('
        'yLOIU$rwKVGNa6A<-cCNm^E;-vNd+BKa=SAnu#%Mqi=GEly2+{^&o{Tw9aQ4s1;0?Pz;6(Ot!63vS3(lxFxZ&B_YY%VM;u&Hewh+KB{2_SrINLcoj*_*jl%t'
        'X???o`-5sBHk|whTvtW=N=oh?iGD5W=$=D1-kx%O7#(qnB@(vsFIKlfo9>`0z0k&MpwM{DE=xBv-2OjiS;dpA5)qq5()ayclya8i*B|kjyq(7dpl4SdXU<bG'
        'c>2VloxSTFkEnj;QK7@A_tAQvaQi3N`;O_zVDp-*c#E5V&_X@oG?d8iOkCp4+F0hs)N+vQ0k0Hkn?NyT{yUn7C$$V!kh|e5m8Cb11<2;?F5#oV%AHo+YN~O^'
        'S?SIh>hxLdEPg7ZGHiHdOhYiPvzt80r1g7X5{QkAY_F=_gos44cFtbYdn~8SCL_WxqXx(w0Ek>|{B`n~k_z^Ci)cJDhdu+YyZXV5sCm`t4x37@KLOy8<>9sq'
        'y9_#();Tu1QsjrcY*RmKTfK+SZz!;5XFdOLG!e7C%-zxIhHlnJ5wsn4i}DQ144}MKy`IFu^$zSkNge+xG#>M&i@tf14(SC@>*a4gLoQw&ZS`j&n*>B5xzq}R'
        ';DRM&eWtUO3pS|i{mHK{e5e&rl#g;)JK)O!3y>O2YJ+XyAVU4Q+ha}vH`91lpB0_}2}S0zZzBcB_t0>jZ@_O-I#=6rU$Lxw$H1QcfzN^r`S$H7z<7_4x{N$W'
        'IJ<1}GP1tM2_b+bDmzyF*6SJBf(n;bUP}@VeWkp0!qf31rYRziAM@qn>_h0lN%4Mm3XhGY()ul~AV`6!Pb_zLZAn%=w39*YdnU7`txBljBP3;eJ8ut6dq@Qy'
        'Z}Z!vR9O*6EYRn@`zX86qB`UmioeI_RvoLPOM6+iiCNcD+~a0^6pA%TL7u!q=XX<-Ph7+>b<25|1_b@X+4lbU!bQV<$!si@ue*5jlf+*$<o&t!tFw^gpxKdc'
        'CGLU8*b_yC7h8WF3zaU6qq+pCdmhQ8TvvV%3;Vj@cZs9ptvDK@D~L?ogRR~=7&e;k@uSK<jqguBad<1W4#ijC1`D}+&gN6D(_5wgblRx+t{Ez)(CfPiy91S+'
        '4ZfhAW`l3Ch~NIt<O{E>$|E?=&S#ekAywuUWL(+Weh@A?yX6Kr8L|$0X*Fm$pX|8+Nm32A^Ett6SMas9>rD){1%ONDEy9fO5?A4Umb@=K(m+e+ew39rF(KTM'
        'GB=wf6-t(bxK$o}%TgqmRmFO*n8`|!3RFaQITLkN-fhI|^&dY*`Yn07VdKF6>nqPH=*jq#p`wr@SKPBn8-1=n@noLaJBzC-p92cKgAO{z`Br2#H?QctW=$VK'
        '%8!skoFLyTZ3`V}9WRl<eyb5Yi+ni;CVj8ZvatRA*{vpe6Vq)?@OG${{)W@UDPDk(ll*mk%pT9J{O-K&M<_sy0e6$AiP>JOlNv{6A^O;V&$|jL^wz9zc`8fx'
        'JdgnMEd02u-yJM5>kIm#B&)^YwXW;+)m!U6olbvEPs7dicK5E{9BC#g_9&aoW3UdQbKv)Xzu6-(14*;uNv>L-!12bKm~X`f`srmiYiZqywbU|%zJ6hfXOSZ}'
        'wax1ctc2h<>gwRNB3CSzu&6r!LL=D^bO+6a5l)i;P}SBSMc*@u051;+X(}ho{39GdX%O7&b}xB=m_-J5%ilf*tYXQ45VFhPz-VUtd`8Yw-c^ObJ(J>kRE15='
        'VTL2az7iI!@oaYtC6C%jV(=?%F>#yrb=gcOZrblxk+7>3ev`*{l`CxBYcC1!u0=imq~OpfUh(~(e+G|2FfY>6qpXZZVRzzx?w;EH(8!4gb~csQ!c8bsXs-t7'
        'NJ<B#`w;o|{YdN$Anq;EX3YWaUseD9fx^ttgT(@caaZonJ)mtzE_F~%gy^CUHQ-j5_k+g5IzO|=Z_&<`DqeC}u2kHU#5SjwSU2m??>u~-$@<mgR8{pO#`|is'
        'LH#~_CKY=!7_E+u{_1|qm0|f+Q&k`Ej5W8QrtUfYf#3$H>k?Wqt%W|qlHOV#>UkQWtwmU8qP!W#{3+i;z%atd`=+g(g-$|u8PQzK9-^gEV^N<yBeV#E!voa4'
        'zB%o`tYIp230ZwVNgc=UVqK~IwGQI;FNhxgCa#lNznZ&vUhZ1z;l@HS5^&X3NyJF(p4{j^&LS3o!~h@tAaNdB%ZJWYG~_Fp0qWsdHer9qdKrjG*VEb0w7>)P'
        'ABs|el5@3k0OmhzwKzEyoV^`F_0nGQV0ZtZd$`s(dC2yz(PlDO5<k!zx5D>#NGS>=MEP1=-5{>j#0sdYO3vg4uLtQYT7#Px=nUTPD#cqGbh(Ic!scrn@Q>th'
        'VvQF)-kK(@W65%lc)~APL;m}HFS?b;Js+h|^Xl@}bv=|pSI>U=WU>BMIpaC{9yx3gAW83^DfF;Gi?GGKpx3{yiuFGgq<8z!1$9V-y^HR<3WHU5T-=*3lJ?(w'
        'Et%<`HYB>l&k#CHA?u?w9QC7KQYk9&WCmRqjeS$GjB!@ogvheDV1Eyk`iR*7DtQ6GI_cy(sYY#aU8@;~ulnJgoo>d%oI>X=MsIQ|FrU52WkbgaqT|Y}sq()<'
        '1P1jW=O`_WSl|J;vw3aHZJyxpEEY5w%^w=SDfV7SM!JuU-}q&zysK7`Xc?iy9#v-bf1=hOB+jk&zk7xRJm(y2C9QBUtb-JTw5*e=A{NzoCl#Q`(*z)x1vVa4'
        '2aKT^AQ-R}E9JKuM;5*2|LEDo4H9r<MO60oH(odtJ}r9ryH2k1^<WsaU;WS08n4Ss>{GobBB-T4+{tn)8MlxKmP3DTDKE~%XS`XO-yL=10wsGjU8?tMa;N(M'
        '^e*4i51Sp6avlA>L$Q0LbZ~oZCF<4cycv7O-CNoO$30}T(MOG{pCqbF?c8gGf}K2Bi?Jnod<0extOIV;SQck3pcBRK-V%IDb0XLE<J?~x#DJtT)!<X_;jzt('
        'h3`?x4T+eP=tt3bG#k@A`V{o1Ij%j)!3{`~EyS(Ff`XSe4r7zQiU7;9if3~_3U+^D9e5^W!hKJcIG?Ux!9|?)t&XBZu?SgB!Pa~t*YWy@o$^(k^MzcQ?7#OP'
        '$%8=l^$J}XfR&wzRoMFYI{wt><{5;bw3lrGmvCreefs|u5m9yRJA$}qzbOx)_zd-2-Ff6(K(KLg6wAt*j-&i-JsKy{x+?j7W=H+0**#)zsd752nIv9wwiM2p'
        'luLVLTzI#cfzUBI1Q<ViV}>7!QuNYh3H{6dFjn(GAAiz%Kq^3rO86t59xmu+=6EaY;%ARK^6nHd*t5c{am8y~+^mDyoT+Knh9dhieQShDHSvrV0Q5th@R!)6'
        'v$b??>+}{RnDZ^3hZ1x;y?+v=@)4j6Mxf-wDc4v+7}tM0f}^RipLG;<II?W%wLu(&O)3?>)o^l>?3-oQU1hqsdAkmyjz8$UpTTa`0j}pJ4f2IrWr4c2pLtrc'
        'gD7t$qRMOI`MNXvtGxydh^#J(+pRMu_<^#PvNde~_e(vS%!m5VVCrI`B3rH5iT2YayPDD35&3X2zdUzy@6C*795R=LvDSr=YP}=bq}4nCM@lK#3iSxhrJnlb'
        '4)%oc<s33!;P@$DHG9sHu<4#(?F7%f@;9zlEp5!9{mLV0li$}r7>XIJd4=eDaLzc4&LnU)reA2_ItTm_HD&|g0y#OKf+d>NB&F20<9#dEjf(3s!A4N3eR^;c'
        'WX6#O_QJz7H&czS2?_D;8Q;|`5mn;QaG7WRw>sROXy-y2tY7X*a722{POsPL+t>zbR>8a^P3JGUVK0W~o$F6R4Y9z}6_acU*iWQ{Zk5$xbO_A&HCCZ8K6tLi'
        'UK*Da8@eX!@cy95$EmFF4hn#KXJ0c2H@c`z@;Me%^w;&4N73Vw(Pngvg0M8Z;)rn@d~sgUS@?^)3QGdD!*7&gICdJrJY=;cxQ8ZV4a<<^dmnpk$N{Onx1t)7'
        'av71Dvz4m^Ch)Qf5Y}3d+Za8jGoVmaxgpmZjxoD>=Jr<EU|}rFN3V!1M65%VrCh3;!XLx|6MAle95e{gJ6~^!8m3k5DpJ%Ub#ia8U3+$uhOTW#v1S`;MwM6{'
        'nASgZj~&@-uzd)M@l;f<y^$nz+8e=SF%9#hPm_S^q3LsHP~&`A-vcb!eMwr2TeC(&j2zeTZ$9$9Ui`i%l@+Sgs8oX^P}3jBw{jLwx<8!y=l*j_fnL0JnmEe^'
        '61?6l#bl7wF-wn09&%hw*|~r5MZ}ZuH#;w<tb>H0cz(xSkk~YfQjfmIH&`VaX&yt3U-M|!3v&GejLK9wWFZRr3YoSd9cjl{;dw(FZ@sP#oC+THO4OP03K$)Z'
        '>g2<zH8>o5`qE1Ay~D(QgAzH{Kl;D_{P#cq10518L;'
    ),
    'instances/I008/small_01.json': (
        'c-rlq+j3mTkwxG26$m{$6m`GMo4;dXf<cpzgcylb5VU-m@W0Pq1&YEh*$$HwfbPbTEt~Aq-KS1fUUp{g%>KWxuCBiR@%sJC*Dv3{{QAGH{!f3`D>rX$-@knG'
        '>iWgaYrXjO?T;^i_~Au}U;p9m^6kyvuRp&2@x@m!f8f;^LipvS>uWxrLTaI>{^8Z{uHRh0d-?wDJHF!8+t=4$`-PjgZ(jWT@`sz(>yIB7#X|MwA6~qEck}bj'
        'o9|w{zWMR`&8^;Yd+$AZ7axh~55K<fqh9Fu{(k#ml^<UD$1j(@zJ2@WcY5e=Z~l7y`o--}*RO80jK8mCZ1?!%i$C4GdHL>ddiDLgKVRSb^1t5v%S*Q}v|Vri'
        'vi4-Vbp6xq%@2BRf5UGU`11Dl&p-aO*7M@qx9?tj+{zcPzJGgr{pQ7oWBl)XE4{jY^Zwn<_3hQmch^@pZ(d*jbgln+^ZtjwU48iY_3Nv<C11UI`?Fs7?plAi'
        '{`T9OS2ud!?bTmy-hY2}{qoiKSMT2b<x2N`rBA$h`{wW0@7{j%^}VNfW%s((A762spWfcyyubPR`s(MGy7>C)+nYBx@43hA`&;|`UvEBTvA3_T_5U|-uU@{='
        'x8I%8AMO_W{`+g)<=yT3-@fV1cURYX$iML{cJrUEZgks!vg$W)-~EUj=*~Z1ztU!3y}p(R@*wZt{<uBVU#@Sy`<}=8@Wuc0@$CNi;=`7``0$K6r`+#detmPR'
        '<-L0ULMwam)64houiq`P`}IAqUi^52bcb)|NGaC)7he8V7s@v?)s*AC3m?B#D)r}e(_eK1VSW4N`rd*@ocAxjfBXLB5BDzjkGjo<eO!%R?Q@n<LX)Cv0VUpl'
        '*IF9yigET(OQ^HOSlX}edH42DFaLD&!_E7@y^w%Qn6F>`@6v+!&7GG1<Esy9a8J8`)$5NMz5epYj|%XM8hl)H{LLT2zy3q~4=(-shp+CP_J9BDw|&a({-am^'
        '*?q%jJzad1`-U&uf$(qlIs8t?8b0@Y|DA+<o)CWG^Tyxl2tM5Rs}J}7`qf9Jir+M;Zy9&*EZ>A2N6vSDOW#Pf%P%%0ebY-Bzt}jpP4SyDS`G7;zr~(o`}i#>'
        'v>JcCK`3MX^0!)R7$3hf_A=53L-LDN{J7>1PW8_CEMqB~_8a36KkLZ8T>j&~73t4Zr7zZw@Wrc&Uo69)s{Y||AMio<>UUgKJjt*6)CY`bA`J11b@1^YFn*r<'
        'I3Ifz&(?}Qgqw(uWn@l#uRaZFUzW!?7e5%E&d9{$1fQ8OoXc0mb2G>%g|7}B{Gz16qem0*QJ`A9bR!c_8`j1P1>0X9@LpKt6%T{_6h`L4BKoJ&!4psX9timp'
        'sys)w_RKTe&-|<6`Rm{z49_k55uYw)5s#$PQ-tBCxmWShbA5+x|L0ZXBW?JI>U?1_PCS#yD;`1Ir$_X^qh+}G(DHEfXKG~P8PeY3k@)>RPB31?UR_cNJD!i?'
        '#KYq}1B&36^V{R+?p1t#jy@c0!=s?^Y*P2}+>!&Q06*fvXLyQLeRl8CL2fxxtQT(?;@Ntf)0FmeY#F<FSQ`)1_b_r5pEsZ3@Xn`}LypfchkR0)A)aJB7$3c`'
        'e({qK;^Xes<10=)H;Q0<IxKoFiIjM@a&^|LikIaF;}eBT@d)CcSynARO1}N1Mu@~yqEp5b$g0Jo0Q!jJ;ZLilKYE{6Jh&g{Nwkj7Z&eQ(O?>LG)(7=CPe}6o'
        'JjzWxNm%>%47ww|b1<Ebuev(<W``qn|J>?0U(RAZT3nC9dN{)HgUWSodlgSR9UUK1aW0-la$wQZ@y^G%;G??qRP#mS5yU;k3I2{Oi}-Xd^#G8EAADp#7#}^e'
        'eM$2fjz+e_G90n<?_Tq|05aaivsjN+U8G!{%M7}BIIoBAcRoUZ0~8${pwDyL<7EZB584J5zxb;zY@}p7ZK!q(**mprcs!pIe1`3H4^b?RC*Zsuhg*99$jb}E'
        'kDq;f1lt}@pa2>Vg4vm~ES~f4@SdiK#?$sV7dF5BU=ExGLOwbaj;}ht>WrlQ=%{)G%1u0Hs1^?qy|`_U&#%;Y;zNwTJl7WwSo;|!{RE6mJQIU_@d58c44{bT'
        ';|DLmGCW$B&;?X@<MU1%KKZY09wER*x`~U=GsNGoHgRN%9tdB>rxS*g`d!O-R7_5+o8v)i6Y(gY9hvP@3d1kHe0J8q1{KfN^c|JB6A1y%sIA~|6Hk(@y#Ufw'
        'e1LrWA??r2w#TO%(e^mAcMeB?xYRF4GV$OP9Y3}6jMX`wWQz5qI`!hC6hNPOJb3Xei{q=#s3a6Gv`}?496jx}$CIQ+9G2lQGS7U1*;7pf`s|8HJQLLSgund$'
        '*|_~+g<YLIo$|;td`@NIoZD66rTfA7#i{!v6?RmY4mWZ2FtoQvBk&(Oc<j~jQ#*&pxjMJr@J}0mdOmw~nry>IW?7s|a^T`80>uL%|L4iE2X1jayG+p&misRr'
        'A)iZL^oX5LM6S-|M*|OT?U6`1k^|=zc^%Sz{1D#riM-<TLo$!XtvzwMif1dLzhglmKAT$VQ6GG`RUH8G)P8E`QfY5rZrjg#z}Ln9^y*V#hEH{=@ocGF&+}Ii'
        '56tka<SIVz&@w(ij1w<ZuEI$|wRk2K-gsH2FP<AzJCd1?iACdoLRh+pfcHUvUFCpkN6O-)s^Rg{!|-?%^)BVdz8^GO8=s}(98B`(nIu2WQCjgL_UbgpLmfJJ'
        'c|Uh`VS`QLLng^THP;s(mqv0@b3eYkQ1#gfy7-LigBSk;K=HK8{l^b#966bDbg4)G;PcFjK4ClXF{kKo^rsMpKd6Ytvjs&*X8YU~CmyKp^pH$^6w46LIc*r9'
        'vB$ZLUnaeHn(oEx;DgTnh)0>@RMq*y#;rU=CGHp`eld!3jt>~0$n;%&lKi2oO9xNp^uOxSdg9KPZ5W>oPv*pn#TPaY`3Xn=J<d<Bo<breKAXhvqvnvm`tWsM'
        '|Mc~LefY-kO$cF>5__m^mQY&k^$)*ZnsdgQN((90n$rC%we%QAXk*S^`@KsshR}2GxwTfazWm;$kV|W!j5^btDUAD{sxhZf;wZC^9`D_1w5e6Kky@Bx%zXb+'
        '*1~hEqfdRN^!u0eP%WnvQW`Z*TVS4{j-u6ttefWhm*R+d=-(Jq8Rh;1x1byJUS`X6mT9-rwzV?z2z}<*?N&+qrzZ}*4K2s^R{PUpi(&K@tF67|tlPvKQY+>D'
        'r5L(SBhId+_gL>QJybnYEvcn4YqnF2DYUMo=^VA`)z+s6PO<1eLu;@H)-e<vOG~NgqCJ(4Bz4_tYTrk=|EUo}=}1k}O@}{lZn{(9vYtHnHtAlHz}}_~JGT3u'
        '()Ve3t#Op2+Y`rFBuAkjJ<U!;a;KddEo2>I%(e<0o`fYM7WMvP1u4L&9ElF3_UUIOamrlFzJIB<mRpyEwUnbtS??*%F_Bwo#JIn_P}dQnLrv0Xr&yxSYf7X?'
        'bG1rUQWR^^7mk{3;WOnWGdhpno9pSUQr)bB(H)a*QXJZX)Vg*`@3{Y1G6cG&yG7p9T|?Npl#$&cS-bzKF<Q~pP)ZtF=KXu=oOGio+3m?6I5sUBn=!ghz|>&2'
        's>khoFb-Rwwjt^57>lOcnoW?YlE~<SOh#_Dg*p#uLX$+4R8qAgnX*|!3v9E7W+E-^l(C96to=9BB!d<>-WHcxF!hn~Yef>RhpYa?Y#@@|)6^%;$Vh9_%()bn'
        'X$Kj2uhc}(Ej2fhF0<q!@svGIdM*<uZEKw|G(AGHRY)4NecFevyH@+Y!P0}|H%tkyeP6F5>kYDlRWfWU*L21bCkgK~-PQw@kZO=!O2rJPq<k)88jCJhd)$#_'
        'T4XoN&`t&uPGmtUAn_=&Ft)r@^@Z9!wnQg=e;G4XDZaicOWsDif2qWzqwmsHotTTX9!K&j<-#eoVJmEUMM})_MzR&kSu`A`mRar#jBcgP(N|@5Dg?WgHUT3n'
        'yDn8N!_-lmEioE$pQV|KXoF;aiqwbC+g9joCFXJ@Rc_TjluFJywJOJ?CpT+5vpfOzs>>9bg6NIfpdxwJ0!>`BIL<*kD6gNh+Ytm=mWf+s+dkAH4>VFoX?j2P'
        'O?3t=_lU*iugP9^>0QtcX7g7vA63s(wRbfNd${?=9?A4e!5zlLDRq=<mQPKalhdvzJ=l<`$=Q6c7F{G3RR^!{wv&>fkU@}==p2LXg#ZPcB;694G9M>bA>TXk'
        'wvwD`h)IWvp0a@<SC`F>^OmuYrO^|+@##qlnPtWGDYItszBNgns{})?v-m-l&VQTqWV%<E+m=XUhSNyV&8@yofS_SeQg-Voy;_b|FwkvkW~1aWfnwd&Tf(aM'
        'Hz|)~r@MB`%tpN|gWQG*np7$afyI%Mj@T~gxRyZ6UCD^rrKyMN0xOj-xUUFWg)ZhS<0B18Zf>)ztsYIgo8|AKnOmVLId|d80x~vd286B1Z`Pr?K@$>@Sa34{'
        'vN;6&N|xmjBxr6t<AT@%Vmg&#y2{?xoaJk^%+}mv$v(?!4eaZ5gQh(SnBu-{!*paMCoH+uvFZ3-k9A%gR{?3b)5l!kbcJtQ+H80!S$<aX3%E0tWV;*pOTZkv'
        'L=Yf>7f{tUMFRxfO&&5dolYE%Et4+E!6YqYxVGx7unS4%E_q}j+^vmJ6v1O9M_URIs)B(eSDfOu@sbH`qwuKAhe?f0mjGIjm&9S%+9QZV)&$W>?$C;WAj^<y'
        'Dkd@QC+3m46)wb5nH0+I$|``VW!_BhDuJ1R2g)FG>0UwZl!w)GRnzfF2vLE)g25iPg(XYc)-2rF?1(uFt)yf?wfVCsNf!`PC|CjTw(kHsIY|8@x8{JFQ<A69'
        '#{@%a*`64@O>CiOG@PSPW#Gq(60_Y)c2)Z=w17RDt|kHy!V(#ylk;$kEMHQw3s?x#R!Lw1!wL7vJK3j@>#$;9>9`?TtZ)G5O6R)C#nAGk#xg(>3`6{bgO{Ys'
        '>I(C9`@)XQj1ErJftln=Gh{Oa1uK$e8ZM(5K%KJJO}5YDgh}`)gQtgf&_}?;@+AS<u;Pe6Dd6oy5p5Qa+GT;JVB{3sPQ@fG$q;sVAR%KJ%Hn2M7xV~<5an*F'
        'TS-tl9zgy&xYyOXLC9RF!%j;Md`NZ`$^^dKH;P~c1(NJ~c)`(Y4U%1AX%BGqRA69<A%NRl>x%#7g9NXHLR?P>0|h69;A^S=DHhqWMY3WZ8_8wVKzP<_b^%BP'
        'y@<S&$ah}yRRgyZ1V9o@g|b3V{g3veS-^s?P>e`Kjq!4etk*DGO}j2r?^Z2IE{GzfKV{44=&0~{0zz^v-Jy`~q&?DBc7tj|yRNU4uuGw1_brrj5+ZEGD{+H<'
        'x(ktsbRv2_0_!PJB3U3@=3CeZOQm`WB-0j02--=3h~lz>LfhPlE0YP8T$u5f4<ePeJP9D*L`^;fFsx`b%d?sVC7)AQOr_8I1C#Zrgc3U7YGz!AD+ns%BugEe'
        'L3mj+-AEBt>G(=J5djw*Nh6ow*)p96K%CS}$a^Fvn<_~opdP{9QzC^>B}_@aqk6cdaIXXJ1t?PUCtmVP6eKgWJ+e%H0;tJ!cqk#IlbaFF(2=FoH;kM>v;+rR'
        'TsqRwvnG6$K5l0saG^*o$&|_#4*QhUQAj}{3le7unn2Q1OVb@?Z9FRmGA4}FQuMX<DPaj=Yi+I~&*-35h@lfEkx#X}0}ymQfoy<GxmlWlZ&(>0;YIWCGH7H|'
        'gsi(<Uf=Rqh@fDBP(j%669JiYSe`~mG<#enHIF==9E4qIUA9ZF7Cz=qNM1n?Gz8@^dgiNvpE4!^=#{qQp=?>jM@mc5W@z-9fTk=1pSLT*XOo>+NiGu%!4e6S'
        '%#cuKxF0+LSheMPC|QS@k|%)+&`9AHAj(X2Cv`3$F1cnIwzmP?G{Cdb^K6mmQcjt(x6p*t2nM-nahWW-i3PcC`Bxd;X6YV+bh!$Ujtu{F#L$YiP5KoU25Fvp'
        'm#AYi23b1)Ld8=;&W$Wc@aRsKTMl=UCzq`>B_YYDC+37lc9_xSy93Zf5M|mbQ1~SAl%nGK?1@ub=#J2-Y_YgpTEuZ>ZAkD>=}dreg1}qwi71hkkR8dMpIIPC'
        'W{tdxsqmDC)1iYDWF5R{pj{A<C9OM&YiyHbRmlSq*w1WEkRVd~rW4fm2KTB8>ZEis@QQbu;cf7voN<*Ja6G1s<krEAicL!J1Ov`Vj!<!_j?0Wp`Vi4J68>&U'
        'I+tZmDi&>c&@V8khm##7QR!(Dtiq6P<0Kt$DMA>Cx<JFWb|kt|Xpjx+bxXlvD~en+NW>w5&<e#XjybwnUC2a%0s-bG?i2@fVp#%0Na)1|gfEa45Z)+T7%6cg'
        '*+TkmxIAe;3Wirc%{QKf5m(Cuk@Giq(a6r}V+2<wPhH_RYTiIEwuN%C6juZYwR-os5ks30HI_KG@Tjs=2}c(ken_>@a570VxYN?Z$X3gh38aT$CbAMWWpD%s'
        'Q@r}8#Y@iQ#7ErVv3$$=R3SfQu%EJ90;|i2S~@`TEL%4a0U3tq$|a*(3)wc34B4~2a(C3v1PfDl4=&Lq@~5nshsUKL1wkV)Mt5zEq?brwD=uxmPk4K6u>uTP'
        'cgOZgd(jlrO7!K6yW?$w3|TtRf&&Q<)gX?<K6sH&CK6+qiJ_89nigG%jL1lP5<!P3M5|jx!-{Oh#BR=o2&`}rNe(N9B+WtOXUmiACSWE5Hp~g?2s^PQTj{W='
        'VPhIFgGzuWswpt*x#TUVpIVBGpbbIHJaY8<fI>@Ie{EFpkT2jmWg_)$<R(1FF3FTXXmYK?)8!ID$y1}eB`jvL1U8;oSWI7+t7nPykwh`Jlw>Ih3U7j(GVZ8e'
        'a6}Elmb~i2igRqA<X_q<u8^>-Tgb1cBIuZyfZ-pK|G>`?8YeGYuEK$IN|tNe3kkaf7M$H2M999SWlu7Q!PSb0Naj=F1qx&;ENCp#BzHWbr+Wew7fF$@Z{H3?'
        'o;$8YB~?C;!L)Bg#4Kl`<fd^Gh$fHGOU^EW0s)kwA_q2;CvJKoB`W+zy2ax?FgCF$;BI&TLG)WF=Y-9kQC6d>fy*0PQirO6TwMelH7`*S8m;u!vNR5J&|D-i'
        ')lD4}m_@6@9D5F%L==S<Iq9({i4p<0B5H-cTb>2A*1^by%MzPr5m9zI;T08^x}}!DDsUvSL-%z`i8@B1qUi2y@irFH(x*M_r~^MuzJCrwZ?FaQH3&ONGpk?q'
        'NhA|67Zsf8EDcEw`Eco<e`=C7(7S6`X+6&a7l;XkVgz@yGa)gj&lQ>E<W3Ny1_mdZPSaHg3Db3joMZ0RB=?q=Y-<@CE|p|b7N&aVt`6j$(Yiq7l3lw<m^J}|'
        '5;l`D5GG<b8HVicr?iz;kQJ44cLWy~F#<;pzr!oT(v*a3&#H&_AUxis#G4l1JmRYhNTRS>r59&1NmdYzJbd(OkAf}IXmAlW=1f9QDfHk|>sG()3zL$H?e2ou'
        '?}>5J&bu#$y|Wk;fM-uS5&Luk25D=v!pG1~$XatN)WnoQkqzEN&pi=VQ)HQ@1W!jo>Kiy$K_-&8cZiPtCTS{7ZxAdzVIuKMi?l)!c%w2&;K2oySv?)0k5IuN'
        'h%8>fj3jvpPI{XbHW7L#8kMmjCM;e%klJHRz+BUfIF&;^YwF-xchl?=Wi+y8eM>o{L`j6@_3n0N#byx@R=2ROBQv;G!uKs2z(12qE7UMe07-|kkBKC5^vrxC'
        'oFRW9V`vL()VgJq3spI%=}aoali;(p?HtJ_OA#d&GUhI42veoxo>rmXGfqhsS)s+$TBqr^MEov=Db(D}Zz<w~^g(bG<RqI{j$~#iG~x$~mjHGCtuDq&-iQI@'
        'FC>^UU9I&^y(<Op8YLd1dre7Bi$tViUE|C}#DYqrZr44HsxT00N!A9#3Gt-Jq5^6mk_#`C0r*!Am;_z+YExQN5)d+c5=Xf@2}#>Zs*Jpux?C6Uk;;*0Da)eU'
        'umZC3Ugg8VKsjvii27y}gwoo=&e=VQo~Oy>V*<Q_T1bY;BQI8%mzomANl7SGsJgM71WV+5z-g&_F^m+Nu%{v&&v_O2K~jBznz+aMP@;6elk}e_s3V691Oo<p'
        'x<o;YbS4n(5!#vJQ*g}$TZBxG2PA)SnOiM>co~lX5IWA-D!<DZ>6v>`aBMXVX*Z>Z3bSLY)r>`B()JE0BU?BxWg<a|Ky7hqnZj8Lv;$0?(KpKB%Dc$Xf{#3x'
        '2XiqHdFJN1a1sy&vr7K2mCfqwn`GxAPT!7^vV`s*AgSg#-IYli;19;d*>#5+SJAQxS2?XlFkCu=qoWSlJ+5Srh!wOc#V>`Xqs`chE(`vfqCu0MPF#;Cs1>7D'
        'WM(Y6-dr?6xy&lLX6K^HIAS^#dTz8=N=R7Yv@n`O;{nS+yI+!L2NIDZ^h+}R&c(oLli-n|NnW>*2rB4S9IZEi3Eg33^m|1gX(RBo1&IRekM3;fPW&=S9?ADO'
        '2AfnRSIS)xh$9G@F-eWgMT6+Hk#BLQja;L?Gr9+qPbUcM%j%kVQso}d&L*JMTs{P8KpRO%_t60JDvKeN@Px=BP9?(S(!nRrxWQGCyAo_lo{=Xvgw>*yxTP;M'
        'Tv*IEc|zYqN+5g_oQs||TP#bBm4Q~gb7vCp1B$M2oo6@D@`xquLbxvPIxlkG@JTizdV`h?Ls+jn(G6jeK~wBR&e1_Q8A>_fMnK}(bt=$k&q|H<;FuIDEy>RW'
        '1HdzfGBbq7i+$uMLbwvV6`&Y-7$f(S2tFl`)8Rm(f(&nb0>hk&6Ctvpm<`PD+9hSwwt}C=Y|cwtC~?SSgMsag3y})0dJ@BVrLI!~`w$FzwUdI?B+tiXr|q^?'
        'MwXG;oJk;2DrZNjmVm`;q}n+s8Iy3eY`NU9xc@{1DL6V>xw=R)NFKvui%h0pJ0hdkrx!vCg(-^a6o5VRRcN1(3{s@@PYKVh9J-vIT&aU&ogW-GX-Oz$V^7oo'
        'HL1gg+fEsxBcM+Lx<N5HP=QDJ-IkpO&IZMGzJWBx*8c&OAD6O`#k6z<FsV|ii=LGwX(^ngPm%#CUf&}_EmWXSN&=kEfY)7?nZ&qPFY?k8`Q!%U+ECSEPz%dQ'
        'N2(_yk-x?j-7I(m$fN*Ng_!kNu3HOsQmK)Yw&~d(L?uInY0ZzA+@S!!mPYNu5eU?YRcE3$?Wr%k>WX{?WqaP)BH9S@jtYX}X4GU=!B&u9Jy58N?6Rm@uoFD0'
        '%ebyVc<0<$QminBh>?<a709qc&}alD8}Dagp$Y47*$zwv5_B;vs9ufSLs+L%k0d^zFSrkq+m-4y480TIS55(o0Y7__CrUC9iL{ej2g8IvEV0fj?c-z&YMF7h'
        'NaZcihT)PHJ*jx-&7g(@pDtG@jZTil0@Axg6)JjJ3sz^sy+%yKW=-_CnL>E7UM-3|W2FKEIfCiFM3J%p7g1V@TV<7u4y9Al$gbh#&L|9`b0^N|sT6KjI!KJ='
        'x>%S3eyd?;2ji)b>K%}@a789)fND6VI3e!=q2q>*2LN|;{?=jw77m&w8>d?dloBThEygV{QS63<l0K46^9tHr#Lt9*h?|Dv6&C);Ic-%f!lnu*8Pn!ep%(cz'
        'X?LGabAx!Cv0N0V-8ab)5@f_hJm1(hWKqfM4i`Zx4VCg!h8pi8ofVBV8Z8=0Tf3DEEz1DBbJ>nqno*&Vq~M@n<<aQLqd}wx=K@QP7a;FAmF%al9U!nHtLznR'
        '>fnpfC;Jt)9D(d7{e5s*-E(59R#J`=G4Df5!FuEtSf|^4xhj&;MPKQ;Euvq@zG*>gFN5mcZAC!DNNKYP<c``MesYWk0K?kq4;y5uU?vuh(Q95Mlb#|jt9f#G'
        't&{R3bTsKv+MqpKPQ+3LxNQfaR7{%LbolN@CglR%U!LDHig{4n#d6X}=<I89lM!A%)s2lNB9q$Npm)GSu*tSzgyFw<OgCYA(p*@!_JzA%6PX}*Q=Z_(&XHB5'
        'auFR(4>DSWF_rAU)1D#PXfvcj(c5k!lp{SfL3s4sWnjDMd!S#!1wAg86Dj<9+vFmMg}f49AZ_mjB|W;hfNgjc9vTv)%ta-MZc#f_1tQK>LiMB}ENVe40gx~^'
        'O<blHp8(qSC`RH%I~&-@i7cxn5&}V$%i7FbUEvULZ)bDs)Du;1$ys-re<bHyX{Dg)$!kg4qC)yn(WgwlJ80TLaWC2qe`2!W0%9=mv=?)uKgd*(oD}@=5?LW3'
        '2f&n$$Ks^~IRdzll)ty~&eXd}V+1{c73!#U!iHRiFtoX`dTLxnZAs(U4M~9qOa$awN}f*&nW;aN>1i~Wl9{4ln{z`<ed-%^orvFq2kNErjKJ*X-8yvkjJTNU'
        '^igbGP0${ZGX-ECjLM0uDrbXExz((64_cFkoKN@1BHKwxLr3QR{*DbxZxdZoaZ3S_69#H4R&ae>c{$jeq-!_6E>S3gI5rC9Tzyb;@iR7PP9G8EbijxA)9O(s'
        'bw*+7oXXb5!`|lAP+7MUXr&Yb;#|$APWC`;^ru|w1`+WAbZzTos`n?r<dC$4#T*`v^_Mx33U%p%hbfe+!E@9{w@P7K?e2lBaN2rqWa=7pqk(gA3d@8zR3XNc'
        '>F#gkgy!lpiXNoO<}ca<)#tgFGD#cK^`(=Ho|Hu>*4O~;uCssf!C}>5A(}fQj`lrvKNFR>jiG#47C*G~xWO#CZ)q}15O<v>ORF@3L2q&2l8rOb+lhzqJmekS'
        'W6{8ecOV7wJ2bSx^b8woVhDdh^CARuwl0_rCOqn6?d^Aj4?Q;Avf>eT1o<|aDp#!UBy@-o+Wkg{r1vH&3MOkrQ^_{5q0p*Ps0&Kd{fQ<2WWq^!#pIkl$}mv6'
        's3p$enKEr(Pc)b(g;HMazz-7mU`{s8C*6=}b4{)YwD%*3K;q&Jp+t-Hi#2#G$*bw)7zKQE#@V@C<e%0F3W9CrKq~Kgp3e9R(-BTVeu9ov?Xhn<nR?pRNYzL8'
        'B2&BG*7OJ3WVaR$s+IJ?%1nDnt;0iU<SugZJQ;Zg+U7`MgQ}cS3Wv86bdchAk~Ey^LA9pFjjBQphcr}eDQ@XM0agByr|!-}TpYQ(2(bn4XCXHLR~E1uoLLP-'
        'WdKAY@w#D4ti41QE`N1+n<SJNH6O6BDCsS(Apjw?xiwoB5}}}ZvVd-iCoR*d<<+WVy3;8KVlq}3w!z}UAPShd%{@My5r80iG|cBi<CVPyp9AzAco1}#H9e#K'
        'rk#IngrpkYvlqrYofs6=h<lR@H9Q$ID+&DU;q_`>534NRyjLhuoRgZ+Xc|0Yh*if>YaOF*i6$A0mKJehY?DhU6EhcN6@Z)pD79x)0qq!0?<Q4894fF7`!>Zz'
        'uj_oJ!HA82-)eG`lUxjNryysD!IU&Smjtzrf<4KX-Nq!yM09ZJ->pSs#W7ePIxe>62wBqzRalsyIviMJIJBV9%-|*cJK_p-#Nw7Dt}dWV>{>T(I{{iNRRg5<'
        'kg}5ZfkF#u!HdB#z+g(k*l}1)pa1GfmCP5{1bL6Sq9_{l(}o~{j`&T9hZB(&`j&M>Je<q}F?rHiyaKl^@e4@~go8p1Pfe~aKr)dq1?)%^LzUIKQ#aeW+S&ym'
        'Aw|UQ-Kt?taB1`sq`E0MU1e~`u=`~z;H(iobj7u>5fL+Ubr!KOH|OKx91C3mY>QJ1Xk{z%!)ehAlVjYvQdA^tHp)rCTr6lZeSPvEwCrVhZ!Obvr?M0)x3>u3'
        'TT6e!O&2ml$qV3vs%VFVvv>~Pi9!2#UIN-2Ly~pLYpN28<nf4rPs8NP25h647&uTsf_g01@3ImD4dfa3R3}toUZp9~%Mt??_n;dsJNLI_y32A08+$XId|RiY'
        'OVVYdwv<KaAkn~4duX<B{#{n2?V}@#{@Y+Xwk_#PzXWOc&ZGsmB=l?3o7LCYmaUzizLQlrDPDFYvj^LMwU4_ODcqewS6dzo7nmn)I|>nio?EMDBh^Hw#Vi|('
        'p)lu)C)<jZ5EiL7fjqj8;Q~YiTEGIyK_Bz6W++sun<SXM45JW*7&@))2_Fs;KJ*YVV8Q7@b@5zL;7W_5_rxw9VUZo&nj$MhPh>wKnTKuM02)QxL4o<?0T>py'
        'tZs)*+UFuf1hOmii*1#xx&}OvaUIdrF%hn>eIiNafi&?A7%Z&;1K!Jk@q_|Ir?|IN$Y(OxB($vwm~zf)I)uaPl0j31gs`r%X)fCk8Vdc1#5z+2{8FPD#b~!O'
        '9Bsi()HAOfN6R~;Vk#8IK{3QWHH|?P)Q`qiXfMop%P`-5(+CKCiIya$_*lIkcMFrXu303-=}iShbvHsFc2C$z-3a9bFN#O1)EhJNYcgfkjohE0>FMK`{jsG{'
        'RyPKRHMbmETEiM(<V%9x@K-|0EV!fH-G)@uHA7{>zuX6+K+sqP8d4(;&}px3lzuwIRxf4IbiGD>jIAdYq0MMXA-b3wkYI!q9XfOCmev^$%7G-(+LpY`l9fW4'
        'lW5cr5)LoT{$r6YygwX&RVcOf?oHr<%BbMZ>S*)f224N1;jiTf2f&OXEVO=vt)p}H)prD;%ENi)0+H{`lesNkp&_0}`hXt3M{O0b+F~W_1UqI!%!TiYR{|CH'
        'EL21QwDF?@c4x(3K52%)aiulrD+<FCd1dkZXwKrM%`>4Aa+nvwES`;*;x;*B$|Je9jn2Gi<agCY4}I#q<Ai5=m&-Op41kF;M(+)#w;+;hhsIq!+WV#PZBn`O'
        'qAi_e3)D^T^rG2)W%7tFd^(#%HqhWwXnplcl^g^diPE=&kBg+mJb_H<edpHAJ3a@~C_RoMn*f=s+*S5`tWKgnEla#|vhMR&yBT4E)*n6dE95<Cl}^E%R5>eh'
        '`-84_2h0p%YIP+=w*E>m1)cLc+rF{iNtg2}D9L3zc`C^Tc4e&Ioij)b_Pd!d&3nml&g%^6BpDlVk?aJ`Pv9w!Vdz?H6mu6ua#kC2X;ybj2pbKXJ}<C2?Td9Q'
        '2ax3gVh3yeUV}u)8o{k3D&6J}P-tdY$J_|5tKT{j8q#dB*FB|-;AnwdAMQbeBK1oe!8QPyY5!n!0>dQS!W7bb+W1a0Sanh;oQ26BV%r;(ao&`I2!B0Ox9F;K'
        '_3U~+J2GqIj%c9o^H_9^30dv&d8<o|C7N|v_3jf-C%h!-<Xls_dfuzliUK1;JL}G<UL*0y0&Nk80w1c~1#aVp1z-|NGAZ`b=4k2zGpPY%(679C7g8b6IiU@2'
        'mxQt_;g3L$7mApjM6Vx=7w^}scOI1<bjq-<K$VJwa3vEK+Li!<?M4QJl)aycFgxS^+SqLST!~8=_ePZH<#L?PopP0}FuEXGX{%*_q^)|)TpYr^?hTBreLYeo'
        '=TXy^FQyj?RJ~$z&-|_dP7<fyw@YMo<y=7f-FpbA_c3~vd>zAqU0XAARO5O&_oz)^E;7bYv7JZ6dZI<SRSf3beX^5{<WU77*BvDcc7$=lzlmVw;p!Ssv<+5<'
        'B+T>^scTM7kM66=Mj@**xXMkMl&V1Sp-i()o|0{3upDzUwwi??DzOm?G~8>+6^u0}7v6wZS~Hb=Mq0@0Z^>yKAt%C+CeJdHBwsnoCD-1HsHls)U}k*I*eFBH'
        '0>W4`zHj3n4(h1%iflpK>f(xPzHM|;HHGDbIbjF4D%Z-QFtK;@6)WD5TPNMPwT8)M!_SY4`sXmF_PL1KlpejcDS==U1LVf^p$Y-Vqj0S(9-q6Bu%<Vc#Yykp'
        'l|@hk9$kqoA9AtyeoQM%8yH~V<f@=U35*`guLM0E25aPo+wa7bi!xSUl=E<zPsK#hOoO^N`rP#j_YcEDww9Pk3sRLE-vX>aKsMGK;Z(Ni2+WZtQpTRS?ldAP'
        '0GH5joLj38Jd`!!w{2vn)tj2fnyoOlA<pTppOA5S$%$2cm4Im|jXTAMZXL2RWRGIl=TVWLDq;0*d7CUf|BZ>MB+<NbM~i2Y9jUo)!`a3fr6r{t!|@L#W7<3w'
        '{1+d=LucS!Q#-ZJeb^gqF;EiWD0u>MMH7ReoN3E>Bp9cCu`XfRc%)3ejg;J!3)(`CPU(=*ywf^7SFW4ru#uG6lDG_{qLrbt``*4bS7^WqQw?^UvqqH)r>!!k'
        'yR5a6Wvcatjg~4T)!_$)JYDZra~l22vR`$pOhAqW6E<dpI~xzsR~H$xM^6nhDle=79&~T`6lWOjfHdk_KC}~1uMne-1thk4o+xu)GxeeyD8}#8MNMzf^oo$8'
        'C<>KR$eB#vRsrp6x)hMwqu!Op?TpPS*;@z}2-DK2;&@IDtOYt}T8R^Y7Vo_<B9H*MY;z=NH)OnX^fnfvwpAnMALrr$DOVRIAafh{!=(BSjkRu>FhnJf)$+6H'
        '@ZI3~$_PeSK)w-^x!;U^pec917d{=#=ZDC6o<x~AEUV=VDoCZ!l?%Ti;PlN-0*$_cTK1j;+UOW^-kHAW!Py#FKNk9}+h`&B0#R=n0H<iuJwP1I#gaEt2^s?P'
        'O3Mq|Fln@;u5c!9T&PZi*O~#=#$HU%lpJ~5;Pd8aqk*H4*XS!R1<y4m1kw|IsM|<=1|w+Q(&L?IzbKH60ju~DPoR+#LPzMw-+F8Hnk+^pm+UZy)XJJ=A6H@3'
        '3kKvgD2<`%+ZV3TqL5SSyTKr^tZP=4;|0b$(y)~mHPxGGs1V(?Z87f2=RJj0kb)>2$42XBRuv+g=v;TpN{lO{o7Y5P&ywaf-x1PAo<8$9VL_p4>IA%UMout6'
        'U?P1~Hx^J{`~jw*4F5TeNl)g|68+n}_l@eT3_xjjU~yx6P(jjLaEA`IS34YQtb|D3oyTY#0c27qE^JJ{p^`+j-#kYI36`839IU+cpz}K*YxwOxRt~Ddr0M=H'
        'eDZ20g}A$Z^XzFp?a!L=9ANtFlO%e&o9PIwaH9(ch;G!}H@DRpS3%-`&E6Q>gt$r~l7gjc&}y-S^VFa%cruDwTU!%3ruPEC%b_-!XzJak?-3p@aKB{DTQHba'
        '!bDEG?HnO>kQ%$epeS$6lO&N2U4xgmA*y&trrQe9bWcYyuY%tNP;^Y`&j%u6qgIuXMiGxnNGa0)t26enL}yR3mNSDNV`%&?_{N0p4OnG$&=MKYl;n}S);HrC'
        'u-?5BNZ~?X6y-I-%X!PxRWhQ6$@DqiRL$2f>TCm_R?|>jDb(m4IBODFSv{L|ag01`$2@ZkGKDSI@RfU8_297m*ap3;tLVnud(R&%MmntAxaCp9;z>cjV%T4='
        '{G8EO|M=?v0T-)>QU'
    ),
    'instances/I009/small_02.json': (
        'c-rlq*>YXSk+tvj6bN2B7&Q-l=jZ6?V9+EaBYufg5VSmW_}zPb1&G2bb^A9(0Xzq1dyvR8>|MJmhn1Nt^ZfTWS6457xc>P1?dy-PU;M|_f9vmh<>uY($Jg)P'
        'T)(<`s~2C~{_y(y?_Y)V;tzLk-`@P=`qS&5UVQWVdtQwpgr8r!zUKQWq!xM__pg3;{qFk1>yPh0aEUkX-(J7)H*Vg)d-c=n?{D6&KYm&i3)P3efA#jm%}+P)'
        'zI*ld=7;NdxBAHKgU{$wd?l7Y{PMyNdSN{H`|bTI?_c@n&u_iBegBsadgyO&{&xNL)$NbhZ*H`Vf2?I}_xR(hKi#~0{o(I=_2Y-XTtB$@-){cTw{Bl)yWanG'
        '?aB7m^^dnV-|M;k1HW3}>)YGE{P5#i&#Q0We|Yt2D__0&^ZVQDcdzb`@joA|^y>QE#}7Bxw^y$}TwmS1dwc!kwf^z$<M)5Ry8rt1+pD`JU%h$%lV14lT7S6y'
        '_S>5`H~QS|)n9Ku{`u<q^_xFmeR%)ZE8X{vzVYt;yMJ7Nc>nUngQs|7_qx>|-*B5B-{0PRy!q++>ZjLw^X=8QH}7sfa*x}OxAy(N-F(hsZ{J+&-#72CUcb@R'
        '?@s9tcZ>b_=WE^N!|lgkf9TzJSJ!&Tzw<11^B=Enbld-B)$iVa_yIZ4oqxK1qs_j0do2;<K|Z|yVSA{*Uf+E8XCCYR!vFQ@?Ed)be#>6nKcmj6)CX_By}8x$'
        '-h6zemA(4$^~aCbAC}mC65SVXUj1-`bcdI{$B^U0H(vjZ>%D9}&XFFx@#(5kslTk7{-PTQ>-%@t4;D0Lc=+bW_a9$>|M2Zky3K}tT8&=qv*naVm?6bd`+WGR'
        'wKP5z<4iI2oJO8K*U*0X)Q9(fdi|%H?{7Z-{gp&q;(Yz)|1CX;FYom9pWoao!UO&OMYBKY^!m#mKdHdaituUGPw<CN$8xvudkOf@{oQ}(5C7ugpLd;qxsvc@'
        '_x<uc3BPG2;melvxu+Ap?7{!lBLBTT`E8r?d58POauR;i!G+J<lP3_}eNVo*U(Jg*pNva>*-MN0?t}5=oTG(%gPvc`B0GG45jV?GUn@2DpFbIE`q>Ypm!pSJ'
        '?=60KIdX4t{QSXIOPs%avX0s2&!2qg5aP>NM$Pl*PtG_)C_gWy<{Df3^f>p(V_E3+ecAnAna}uT<|lrpfPcAw{Kh|=<Tc~-diMC0p8a=}rFgdMJn?gX8hwwa'
        'bVgq;^YIZJ>=WCNc)>RLUm=$-2Fs^#M)66`D4wl<zd+3JG{MkUeD?VJol*Qs&wehx_{*O?o{7H4C&7wG%=N!-^~F4U_~K{(9pj^T;LqP9+5D)_9?u_p$1}-?'
        'oRsf~ryUnRr##qc`uF$<I5{4<i^Io#Ssv_b*^u8{<a~^Lay+-V;}mj1@iOrIam}xL&G?wME}k}Cil>yfiC;Shc*L;J_?q$D@-|1k<H%Khby+$v*mK>__{DsN'
        'r;*Qil6jkR;aP<zA$2~F-0xA}Jh07y87>(s#>dR1pE&R0^NjO>!A?x(<Js~mpBaDY#B)LMg7H#3ax7;k^YKY)kq7>~sQmmXaEYJT$30D5JDw!|j7MJa^KJ4I'
        '=d9wn)r;e4=j+a;7J2jvT|EvrJ0A78i>#d;x%4B}K4j_a;^KG$If3)-Vf@WClz4f16fcik__gFSo_3w<iP!mD>qqfvZE`&FU`Ji%gzKB9*~|8|{Cj-vaq;hn'
        'Y2#6Uf2ulHd=@$CBi?*6JvzHN5>FF%oWlINc<9klM|k`?*JJ2WJd<l)a=jxST#l2^S^Z{?#50%|^jtYn&#4A|;(ZhG$O&9FpZ3K2WsbP`h-FT>CUsIVLOc^3'
        'a>+UW_#9)d=h1(3cD?Ecf9VwbQ9Q{!?N^NB;=wgKa%<<gpTD`s;g}cn%<9^gqwnWCr}W@i9oPI?x_R`}Umcvi^UP8IX5Lynf9}CEh>M^7%&~YTb*{7PlR95t'
        'd{XgdJOPfxQGb7CwcU8c??)fX37^ry13Y5G6MXiAL;hs8E<Ovt8IOG3lg}+YO__h1-wnK+p5^1Wo3EanXBAH}?|tNxpK(6qs2^Rpe?MgD8P_}Fp_@;|d5(v^'
        'e*s4~9ya;OXH&%Ij=kd%cN{bE{=fHq?mWOR@0*B6P3pi)kH5~#`Mrr_M#1yIVDVyds_}>o5AN%Q`OSC&HY6T6<Z<TPJnHP|c<_RbKK<jGr>#fv1Z-VAY{<cV'
        'eKfmtb~EwfBh+P%9^0#f_j?)G=6o?&Jo3q3b+-8v&$K^cnX5D8{l?Q?=PBgt;@SGRr@^0>Gt()4rMgUfa*o+0*I_RtuXxy{ugf`!N6!EFU7<^@=^wufeER2p'
        'QqLZbc=O-|okOhsG<|$Wuh1Fckn^2G9-n*8>NMlc$LMJ~@wuAuupv+No1W*wt310od-146p8Q;+<F__0s%Cn2aq)@Iue-o!KYqXCvDbOjq>lXj7v=yT6@Omx'
        '?*gBTZl1zCtN8oX4dYjexqiprFFx|~r{<61GvYu#`#M)V|7SmVzgHK)DSZZYu6TLa=EP^sox;qAc(&ZFW8UxKJI-Q1<CE~gPW(5j;^pO+4$j^g<p7VI|3$@I'
        'r&*hb2Y2gy_Vbw0de&I+sK=e!vp;c<SiC%2_cUj8;=HwZk~!+*nkO3@9_N1WmoCk3Uh=Ht<9Ec)D7W^+{E#P`of4l>{2nha|9OEn`It}p`^wV!{tn|Q=zBaF'
        '-Haz$kGo_Wayh?6_{6_^6@S0nT0EtET|DaA&w|Ht<Swob4*7A-<C@2;&hwA8Py9Cm;?w3TPZQHV&AiHZ!JLy5kF}57+JR}$LgtU!+0`Te4o*Bb8*=mlAHM~2'
        'I=`v(xw!5za#pAFTZG4NDm~*I%PIVhLp<u6N51YnF<AIY_06M>aHjS%ex<zP+0~#gaNb(H;27cA|88LXN*L^ji?7a*PaBW9#24_}C5OIWeZlXY9hl+j;3r?I'
        'KZ-}b?vXi=m)zg+JI<2*H)kcqGr<h;Yv)ui@HfBW!4o+A=7q`pW7Hy_ea=7rHsEwhGwqLD(A8znHF}I((Bb1QGf#Vgzu|j<^De%8MnSyboYhg6IsE$*@GegL'
        'H$l#K{?Z{!k8MBWBiQ-)nerLG*e1uX#1lAt$8pUI;qYAY?*gCrJpT*)-IjQ^vCPxRQan@L{O10;FMfRSANQ9IFGGki*BMH#C5Kwu%zyawRv4wG7)l6b&NycK'
        '<*gW!zLk3|dcWpaAAW0wn)0lr#;(7m2X9S%bfm7^q)}U&55JYe3_a!;<IFidcq_)HH(RMq->Eh9hZl?~h1rHK+)GN)7C(FGxwkrV8?8LNVCr%7Qbw&Kmsag9'
        'J&%?VO4lVHzR{!BTt=$Bw2&XZ6Sbz0I@^?ME)Ul*Mw_wE8f#A}*~*6=tMw9Nn5l&H@PhhljrvH?<JN3@n_6sL&!fB5@Ng?)=xOThtOuL3SNm4Zx#>P7ros_C'
        'e5=LYau}T*jyc%{b1Qvlt3n#VHc9InJ%yBG%IV<)&mMAYp><ujj}h$@)9g(fI8w~rq$2C>lq6zWqQ3R;t<*T+P?Gi`^!D(rRwPC}*O+uRwi7&O%Oy5#RZjLy'
        '5=tF;Mb652DC@K6GGQ!*h%MStg*it{qvbdy+z-!QU(j;~EhLT_q6u`YbvA8X$@-_Qywp%TJC%z5YsY~|>V9eJ@g#u{Z&gPsy;tpDNzK-mi{xnLQAR0g+w`n2'
        'AcNY7U<$1J>u%cnQnh+h56Mc1l3htf3${FcCB_j;>e`1fO%rv#Qo+`BAiY0a-{>{yJd#X?F4#<W#yZI<`D*%Wc2U=Dw798Dj+tFSs`enKCXvu%+pfowyUc>#'
        '(#AiOrNI}cEFIUAIWaMl;OQh}wxmS1=~bIFqC`fTGEHiwE;5ikX^)32p{=h;%OtohV|}tqt-h)64jGYVXBDb+N&B8=3R10y*UJ$Fj;*qdv6)#4dJEe(Wox>b'
        'P08%k=IeU3rc&(iWw55Kw3K^JGwc|~5Vh}t1-fDHG9+n?JKNoo->bJ)rNc5OJ^8m}IqO=9bjWp1=h0HESS>{K!CPI%TY9C(E%*~VVr?!~Q2LE7nC3T($&?+_'
        '^^zIYC1A3+Ixy{GcY8ZzqnmW6B5vm8v|=fP_FwAlTd0lFD)e^lxlBJ|`4_D}b!l@lna;86dh!)T@*Vt0LYL#wd)T~gMpb$p@SIhOSN*ACEmO`#zL94(dm%9o'
        'ZHa|+Ihp~&N64P)os`;U9;MlBVxoGpt<^E;i$xouWdvKFtnf$@!=zQV(%m0Og}Qu2KoQ&lN~>iE<&bp4hqg(#YPyGHMTge9$$Q8J-9@71<6P+~>OZr-T!*6s'
        '>65I8R2&$wVGDe>e5ZCq=)!Hg{I>j`+_MaMH@6g6ymo$MfffT0+VWhqyYkR_s%-bFS?kl$_vOOPHVv$W_DLr#Au$=0I+iXKiFz^}jNc20BNdUaF1AgwrGh?M'
        's9arkTPMG#ccLtzAFx~n?pJHK&&x;1Z%1rC4$EwX1W$r4Lm?C2&CU%@O14q|!mzu^l2l-)rS(ym;NjZjFtw>NRx(hv*){~(-=dSO($hTb;015u)L|7t)ifNM'
        'H6b>+Vs5&F$|^i3MI8-~>K038MCd^pDL-SYs1gTliKGP&V<J(2ZPF0z^f2=+6%Ybsha?&!IgHk^^HjQAwX>C0VM#IIdc@);nv>F|H<=oTjzI=d_-9}hTrQ<$'
        'NkBmVlNPv3(#PeqwSFzmJh${SbIOviicvM~NJ|4aXFah=k`RXkBZn*tXcrW`)>A2%&>_p2Rg)Mrr$<m5fYl6)jGI2LBhf;&Atn~W4xk5FT?E18LT^o7QtKzQ'
        'upN{VCd5XdK(5`?P5RW>JlW^uA_%tbz<<R|Ih*mBvM^aHg^h`>qyz9HofAaV$tCv`aveHpNmVoS6S16<B`{T%R5^xCAb}}^I)Nv)LRkrfN=iR!Hj_1Q!EuST'
        'c4IockVn_Ggl9r?q?H4ZQ>T(}C=OR-_#&83=4rF~Swbe4F4KyhnQqA+p*f1#f@vMPDkvh9s=bo-xml1EMq>1ds1U+%f=nWqL<mgk;-Vpyla9!Z$Tyh@)TuXu'
        '1BG}pkhTgz3PBlZm1NKY4(+=Pps<5rm9*94S^-<(O_?T{@6cWO`+}Vj^s5sv%c^?|j{+lgTyFGrBC_d;{c6pFIYsKczdU3%zYeI!KT09CBUaEQq$luzR6E4&'
        'M5m4Yoz-_xQdGf3#Ho7IZMd)&wp9?qArsbE3abSwtgMdq<b9=BIv76U5zK-zDJh&Qb|V2?S?VYoE=lTU++`h!8RcqX@_h~RaPlECY>JoNbV|S~@LX0Xd8DZ|'
        '3(HC8WH<bgCN7;gv~czgEIKME5mSig9#}?NTdtr|cT3%MK;B=wpleExlSkG<917A2MSAiD%0eWf4LLJyli7ADg$y-$mjZIOdqo0CxeF<r@U$gJ^h}lAW!DY*'
        '2*k@Z5_;?PXyCg@akS_xcbew5f$~QBj)GyGl)DjOKgEBtcFP<4o#ZVgU0S{Dq+L)^y`EOSg3OdbY?3!JW4bO-+jfw26{0e*xZT0B{w|Ow<B1N>zR6P24JFZu'
        'FnU9`L@A~7{&ZuJS7tz8uX<t=G}2278};ofjOpLfhl$B+<NRGbWtS3(0X<pWY^pH!isJy{DLKd%9+APwEC1qnMKE6)Cj+E=xqEEF=5mhm(co<}32FIsSytWE'
        '&qRS=#h})*9IV|+!Z!$`iDEshkXpsw2icQo8Ah2zE(w;92lA*#lGLOM`l3|GL&`|>KqN;z7Y*F%Hj*cz(7K^-#p&8vtzHLWXnqv!YDOs&kLFq|%}StK5=Yac'
        'gS2vEx}h}5tyx{WC%~@g##29vc4gM3rB$L6tEXy6SjjVDQax8gv?+<mguB53srFPsMHTRnxwfo<5T6WMSwTQ8W;u269Y8GCqFBY&UU0Sr9iM2qAF!ejvLxt<'
        'Z-(}WOl83&Cik_oW%iZ_tFEcbwgZSs)wzMJ+(9OAO0gU;SB!x`q&&Ay%K^l~`Vwg!e~g~o!{%z|0{P=)Foshac`RtM0f?*{Ws(y)@Z=_eaxa3+5r14glq0zW'
        '%+|?(gFM&-9!LOifx#Y`2stGIOMy4}VFSitc`Lbl(zo5yF2tfZA#GN+3ofj$_oTu4(%fuQkzwy>tY@brgu2$UtkrBCj~P2~K#<=vlgRs$F%ZshgBBJHU?=1='
        '%J5J?f{R5H*3$!QVVllylAhE<x8e{7)5uvX9++E{FhCHB&b0BCP!O)fA$NfVEhl*NGYB~q5mX`!6R1k`%2%~3zIb6*vTl7{ZhG24TP3w3pq_>VWweQk2vWCg'
        '*WT8I&sXSA$-p*{m{ver+a5jBE_o*YuF}=$Mp{^DmcZ&Kg$d8M3Vh3Rmj>iBi6(hhsinv^Y@Q;K!K+QDsUT~UGT^3UmIIq{GZ#AZNW53JL}JE#2SR-0Y>Qw>'
        'eG^`S!iOh>shKFk5i*Xha~!W?%PLRSwz7>}BL-#pndbO0vwY#Bl!f^`W3A;&nDH*c;I6|(jzxkN<)DhCeI;gO$+X8<X*WQ^4vHou?lNB~_zE%8LMx*ak2a6K'
        'NbU*Vk#%r*(X>yv^Z}0bSR~6fD$2{`Yc|lX*kRUH9;pt$h1!Gs4wko?{7rHvpjFA!aFo!6-CDd)CT~_+&P>*>YCp7H2HnsY9ia?rD2`$Q%6f@?=$?uL0m^`9'
        'z>%D>tF}&0LKvuw^ycA^%mCuqq*!xqI9r<y1SgME+-)jYl%Pu|2`^2gwX6C{28&P2K4Jp_qN@y&H(#O9a4C2vp&6s+)}m~IZbK!lMGq|$`7iek@@!s(5pZkd'
        'g5?sX*L%nnq4<fct0#cKzGMJo$xWnX<T{u@-lda{H{Y}BmH;qfBhwN6eG<{Fl)C4_=5h&0G~tmQzpj?F4RW?w_SkF*T0*6_A*ox+kcx4icNI0OqY8UX%FtAU'
        'WcTbX3WHS<6_&C#uWXb4ocLA6B;B!sEO90aq1~G9q~*j&DNzd?Gw!n1N#deH7R!_W!KPvEQr;p<#b%PJ!q#skJ-sq0e_*w?h>n~~A@FIWbL>bI$;rr&)9Mbi'
        'Ddtg<ow!b`5$c?zZw0ulXL92Sn!@B)ypV6;Aj42d%>1e{La3|{NNh7M&*PgxQBMI?nU3C2JMH2sa@FP<DXm&on)JrZZtP_AW&ae<qeX2`yvV0ZYO>_i!$<i='
        '0Isx{!l=i$APBiL0tq)l0@>PxK-IRo<YFNQ1!4u5b}Lz~lC%JF=lZhelN4x9;;0I?bJ_s)@J{Z9^qOlim|2iiSdg@giThmi39YYF&UF3hNPrxmaI2?(sC>+^'
        '(tPrVrU{k0rZ$1RwS2NaR>!DOY;}(d;vB3+rd$W@WCNiNt)xYu+U)L328q)sJ*slaUWWm=X$?~I?3Hh53+pf>pRKuDtz^LpenA?Mw{#*Y3QmkXg71c040cf4'
        'RJI^2_eAQ9(p{LINI@4nNiB(^-%1u-rjQH_e$Ra*+Loa`$o~2h%YRCy3RQcd0~7c}^-eM)<sYsl@*pz%a2QhX)ITK^nL*hUJ+4DL;TsB8ZRJ6?rBf;c3ladi'
        'D_M0uFecCDp?Rgg&c6x~xV<H$T`9UGY=fhEnKK|CiOud&EQKc&A+lZ3D+V&ALb?jS6lX;TLHcX~+fg{HTVNE4*poC|Vz5<~JEl03eJ@@ykC?SAL#WM7o0Y_y'
        'Xs0q_lO3i>ZR9`eq5%|_&qg5As`QUQ(&G-|N*xEdFP5#ovufUgLNZ~_T$;e7L7|x3UG-R@Yk@L$$V~TQ!m4s4N*W|BJp7rYkEG#>-kkfus)fRdaP{17G;}SH'
        '3$nc#yf~2N&{qx8GifM&LquRRIL?^RQ>1&5N4B+3LY#`jQ1IeBAK4_CakiiOiWwTcAYG8rZY~(oRar<a4Vx#3<OL0#{D6FchG);cb`ERRsPc4!48TJs5=ETo'
        'xo{bODFbD+?1dV%PBL1FtDKKFNnl9W^w4CLz05EuJ4?0LVWT5}s2c#eQ!((Z9oi{rWJE|^-X-RNiW)kRy?)#iCQk-bQs$t5Jjn{Er2fURn4-fwZpLDYcnUbd'
        '$W#0#d24AarnmLP62a^>)y}7dkR(%PJV60MTOcvHv@H#UM#0zsl9%DyLtZNrD0EV$X6+O(k&cwr^-v)a$}1!hp3#0dIV}qeQs1L`?usALDWTxHQjx`tC#NCh'
        'mQ*+Q`zSWfL~<QAyd_K|E8XR9M{~}d&?uBY84N{2Zr(A&6_YG?QZ2CKn6!LQMuiYkws2Y}JRw|?igEr$0ubt7BnvD&mqXXaQ-@XL95+%HsT68mx?=R*RS+gD'
        'NNHUM<Hl3KNIpNqz6nm3z^ONCC(_os<=CVK(2->BTJb&9vZ&H5UP5$UB~=nR_qNzeZU#w%PKxmQNAmDZCqfZcCQ`R@W1@v?^C_ImIyg?F5Ln2|%Eyej1(<^S'
        'P(sN|ID{i7uM5ij%aaU)CK55l1aetq?TSMkuy)`}I7<)u^(8b2(oFJ0f!mPau#7!*JQfi|x<Zz6D_+3)gd8Y~J<DbYA<Eq)OG|5B`YT8xS+nE`Y>Hi#3>@l^'
        'hX-Q93URFJnV!xQ43GvX1IX67H6atOM@DX|u}dhK-z8J$Du=qc11(gLNl{qhnF8rQJl;Tc!>Mv4jsc5s7o9nc`Q}cI+G-0M)kb0s!EL3AqZh+6L>sc+Fot~#'
        'BXlF~mNw*9mgPtgchV?^#vm1jRd<7hx>cAb2^D}y4o+ys8*3NI`6fqWFwh_p3$euP#$RV5djXwuf}h>^!w!<wBbo?d?zIxiVU$aQ>m;O<PMjluBAqrR&!k#Y'
        'gOOVtFA%aq@FX~Go_mlX=9mXuUN2}Pd@JuM*zha14ME9(HZzB(jw6*EJPCwNFY)R>3HCdV)#DO5MuJ_EmNJ+gR0*pP;V2Z7^g80!Ls1eV({KJ0tgU-<miWow'
        'Xi;|qF{~tq0|rRa@-uo_*vd1@u<j;;A#k$S8>r(Hvb}Oq8@~j?Fnm*4&`oA=fz)N>54*FvNb}>1;aE4%o5;<{G$>+F7#Tco0uKk(lQGgAZ3|_S%1SOQR30~R'
        ';+!KKyXM7`%o-!HHnD-HU<LaGyY&AJJmp1nCtQVd<NPOT<itU3rLwp3n%0=%YRKkTDno11Mu1m~=a8^LjlzDS|G=NA6R;LaG8-oj$dvR{00&QECBgvYTpAlU'
        'OdxAt&?{h4c9NJLO8z#&NUNT8;=~nOCK-eooeE1s1sufz?b7-7Iynj$LGh<&-`QF?k7U^>8k$sq6d*QsENC2iQB&BB=uDW^`6>{)aFK&bsx7b=Y%O*36t|v<'
        'yqL)ZB<|YtVr2>Q6YLCcn9=p+khJTv3w84d0vN(93ppENg_<r)Mgv5ho(G&@bGYeu+vvFfc^G;osPLz>fe)yN70w><_NMm=ZX(>|Vk9OCaqv^|@nfT&Nc0G9'
        '6)yz>b(i%@jaDk(voTi}w^Bf?HQe}gb||SM?LF~B-|F<z_GLl}2Q&Swr1{8Y#qDm*Lxa4mEcJ5cPJFDD8j9kKS+;BnsXQoZxpWH?$-K!WRbmJ-$WG@BOB=IH'
        'V67g~W8vUnkT-SvjUhl}s5fO#mqO+fUQyI6!|sO_7l~!!)o0zvazd5*my`iDc3%cc2kyiD@kFZhaX><Z^6uq7h&}p9hhH`w<*rHz6c_TPX0vqvtdpt~-Exgi'
        'f(I%PVk(03R5|<-jzSnL^s?2?6B!fWR^I%uOlOoJN-1ZFeWx~(76ar|uTiZeBs_uyQ^>0WlXy=%(y2c?V|TGQ=?S2O;jJeMeFnlYF#(>l7mm$@;IIagv&*F6'
        'n8$%nYt7}IT8Y-d`l^3R2f~STa$MCD5;{Ju4X6#L*i#EaZ!{kPUGj8mlAtdGO3R)T9epKJWEg-8w!1_kNH)QxXQLu<1uRhb{~oWhNf3%<6lCf>HwR(@IuTd-'
        '0?9+J>#f9{^KCk$8bNwlrx-nW>!c0~zy%taZ$_uD0u*02bCLk*W5rWxOXvzX%CxR@fCBaIZVRfIP6q0Q<5iuL;vUj{GJEM)eNzNs1bE3?+yvan@{>(dgwnhR'
        '2C0zkq<-P4&%1)-MC^q@nseS|d?+OsFqNn6K=ry*2aLJMX9~ZS^2{v$7P(JI(Wx!Ev=e`{J;3I&3QSvnW8?pDWSsZ`KS8!ro|R07bJB?RAa#<p-#QCvsR5s7'
        '#L2BB{WKU$VjM>;)JXawosJD&W{6Q_ETG<RObA#6a4*QTdooBeLDa0>rJ811B2zq8@{kgM_XCktz=l_hrH3)OuB7tZ*q)@(6!pq*rX|HLob>j<OG(LT$S?<m'
        '#z0m;W~b*xtXw9G8Fw}`Z9970LP=_G>#D2hiTYcA0_cNMa>AWSDx8|4I3=v^Tgpo=OB8rlyh_W48>c!+=q1w1TN|i+V4JJ3Kx)^+SOxk8CLVP_=bpjuC$Gb!'
        'H)q!u9Oobu>)2Pb;<VyGiyYZ;J^DzQl%9>%W9<gMkcOK8iR9@ci~`kS5>i`(o}9}>ZZU;hKDV#-1K18Z<*h+)5y(=bgVil{S(sJgtR3ld2jZ)%m}0p<RbJr_'
        'jCNXLyt+omQKu*md%=lk67x#G(v;QC4xAM{Vt`uoLKz=yt8c4=S-dzDV6xEML2bYrC}i|Gd+6EG1A1z7WhJ9Mpc_RPcjdL05I7fE9y8FqzV_Z*+~%r!Ng!5_'
        'u=6$(U2$`ueseRABmv0)D?~C^%mD>J1WEqZosl@mQV_|)Y>%7ShoVKNM0d_9F)ZXG8abxRAFJ19&@bd^nFZ;gCoKEZw-VGUhW9}k!kgHD`hiA~UY#OX=p?T&'
        '<5F?<33O<h>2PV5<s<bbIG5=o!}B|MqZy#|6=iJ<vZ_Fk(u(3kxdUg%bm*xQ!Y{ept!hwLfe$F@Jhp|i#|pIeMl4jI0JP%t<`~)`X>%_C#=a%Iz-E0#GSlm~'
        '^!<{Y%(3^aFt8v@T?7d4yOy5eTsS2P4(=!bQ;54D;?}Q{!YcR|^10p{18^jxK-;6Ymvj;`&}~Q>yUQe%saJ9Ot?U<!m_BqTZ!JXB=JRS$=sR#DMvSXXUjAe&'
        'XeF4LmCH#iym55W(nXH~qV9|@+HFWg!KL)t4=)8sLNF=4nMD%A5*m=nb3AgjWnnsft-At8!bT~U+*RKwhn>1Q{+XEGV?Fv~;8cXwJ!f_aHc+Iafu^vwk&Ow9'
        '$om(k!Vj97=`MuE)T~=A@P>r%uHV49h@C>iL>sK4N(#KfC?2GYlXHuJ!i~BL%@<zShrkPxTim{l@v&-%GV9B`j~%QC{&dD5c(#F^kVC~}P`LJj)}my?&Y=_2'
        'HA^0X>I3XnukKVh@{Bc*-`si?Ng$J{zwhtxRxmlYxY|lfaI{?Rsxfl+i$`x;SXL34ri|hQ`nWRug;EzywcZI>frsSCspGT_o{`V#G%gjdxU3eamB)iR>g-!a'
        'zEA^`Ro>dkwc+&T0;YliEkp&UJ=QJf)>_D;CDQ9y!_7L?)sxbQ0m?=qspT%<jEeSs77XReJ2Snd1}h#gV16L2dBTC7^?(Y)({ctLZSozzMa<_pptvL{(fHil'
        'Z!*57L(SAfZ~5#_47<8D>eieGdB0+u8dq@AGXYGZTd`)(C(;)_R$(yaErUw0eOXvaUVZQ4kcEzY^$urm)u0}bxmsIXWUpq|b+~;^>S$Y215LSD_u<VwaW(Ll'
        'JK1%Ard?<Y3J@~+w!<uezQbIA5}e&i#}b1usJnVJKibNoR9f1ad#y+V8KeXnyFJ6(FlllPm<%uN!7C|uDM(M9FBAb=w$dO`_NI_U9i_3wg(8yMPb4vN@|{T1'
        'dZDs4^d)Q)eXu`N5`@6F4sb~fJ&AaJ!)-8{^1{iBA?UoK0Bvk$vMznjEypKEv8ET%_2UG38B}?M)pEL(t5=1chD}nC9!9}?z?x;?gh!%F<+KFKF==>HKG~*-'
        '7Xp)d<*}^J^}EJ)7mGzGTzNd<f-MG|=>A<rz3xmuIqA4sq#P};$yLl*fdOGikYu9F^r|nWjr0mzt56GprRIL5(aS>VVfqA-xljr)EqEUEe!LUNj?}bgG_>k9'
        '6@csRaZRV_*=35EKD6O8I`*kD(Cq6B#kR(I$xGL{jm@Bco`Dn;@TSwe7*r8;{Hw>`Gxz}#Y^9;Uc{+}ujPWZH(YzTthTFjJU$ma!RG+#?^>qD&GB=7pS+lxo'
        'cQbD^8^~9BrnHi8)9+O~gcOAv#aq%EQ7iNXD$m|fH3m@tosTr{xdSBm&B!Ef=4^NL6QUm>SoFr+)n6H?b!<JrnVMW*G^J5D_9r5qAgEF;bebF!sD$YgtMD0L'
        'i!Ct#z_Mp)>#>FXFL;B=?><XswW6(J+}54Gvd_%*xtm7jq-KVR(LY1H+_u>iG9>r&Vw}#An9+bdMXzx+y4C}!WbzCfD;Rb~UdcP3d?URkC$(lhQP$mfcO8sM'
        '1lxQA^Gejf`<Kb+4pqqn#k-y>A3!%LXhTD!t;=UZtny`~)-s7x9A_~Vj+RKkZ1TPjTFJ>TL$GvBr9U6f!z`9<3_>9f+esOaA>C5N)S+q6Og_Tsj)J^M^>R(w'
        '=V(!eUPCB)o?EG4MTblmqB_2{#7^3DNZ|A>JKC8OLTf}B!Ig*57QzlsP#m`_5CwBeS#@mQn+Gpw4Vzl6T^nS|t6i4SA9L#?A>^e=I;Ff(<v?cCVrV<d8^A#Y'
        'R#VW%Hh?-u8WVcDrxD=`B@{d2OWd5H@-jSm6%q3`xNa_*hc4Eg8x-jwp@V0ADQ)S|wld2E#bYC6PDt7~NBE>()`6=@%!4^DUM6fHy|fq)TZ1UcC+=8RC$P(4'
        'S(NJz!NsMMVPfl~n3LgdIKmCUvBGSxTOJJENwlT(Ef1!vq2>}?TBWx}TFOJfTePcqwuXc&?LcX41#YsUD-1&}wqW#bz9TBx+Qz(u@S5r8EVVfdtE<V4W(H;l'
        'Y%_nt%EFg5tj~MxWCsUnOI%tQTkj~{S#px}nRsNe=B;RLbhEnb0(=Q>m(2J^Ngc6v<g}b#xq84;Olzpg@Z2AjjEWB7Ydr0S1y73`+P8U@%!;HBtO7OM*sW1r'
        'G~NQV9V!3-6ZnVrDR)1DZJj1FDskQ`64tQFQdf7RCn=b?$aoE4qMI!`e07GM{^jEI8f`gHyWh10cm<vmyCQ%!Dsju5cIZdUm7@*IyUQ5Q62Z&O2WvnOAVh@o'
        'w6$6>O0%zGFC!7BPb;D?LK{TY*6|9AhspeeRWGeuX{ixE>I2}Dt(_8<40tuqEq4WRnTZ#1<(2j^j)O)4xyj;3+=wd}BSYoc>HA0*Dc{t+d53zK_BAh(>hLK+'
        '0=UvpMmx}{v9+aC#skUmfS^3j4Xl(4OyHKS5ks5DI7G1i+^Xzs-CdzilDL%vFbJfX*Vsds+)0@zL%#@KgaN5Y2I=Omb!(;t>M?(i8d2T~fgA`B4T{djh`Dc3'
        'hfnO~w6Guxy-~exlQpSIbXc6r5BanPp@cz8A_uVb=P~bN5d#_M=Sdz4Q2@_H_S$&W3>hFu-KhP2=|`nc9R|NoIwhMPSP7H~dn%m5SR>f>jCO(Wu*fgnxwvcv'
        'WN>0%=i-u%rD#T%ZE7B1!|@=y3;jE9lNxhp`Wn2;)IDXy_<;sH6>@`n{YoKAt5B2{Jtb3_@YYz%_*K=G79hrKWkymt&%M(8$i#zLoRvZR#}Fn6;oB(I4rorK'
        'gc;lAoWO!@XQ*NGF%txq1Q(c1vL##NBi;{0TDMLx`ly-B3|q8p-Pe`*GIezk%q?l%=t!jHZ*H?LR@jfoQVeudch?$DuQ$P>_Ylm*&W3x}eSMNG!bdU}IeEqL'
        'u1{9zvM`y*ORN+Upa;Qdt=q^S>dmk`nDy*XhJiG7NetTRJxnC7A+BWf&X>XDCO81n|IL8wVFvYPdRDw*(HFmC^@&ZN3bA<eixsw}6j<Cl)^J|=Mh2;QXC_o;'
        'hK~?pIuU`Pu9Tx`oXeijUMMAZSg58V3Sd|0%ao?R&DYC`fTJ$r|HgwHi@TIpAKliTv+6_49AqG;GhoviiB#^IcQ#@e^vT6Dg?H|dDJ<43g~hq04OU|tdz|)G'
        'L`l<_i`nfHM&YdqCde*QFwbL~6TE7rR5{Ar@}r5YC6K-+H^h;_<#_Ma>9=vo7;1?BroVO@cpx39=m4!HTgI@!L86_%`LtD;d))%T?x4qQh)lzGW?G+o&;Y$A'
        'a}9}2$%%RptO5FjzS%=P$ovp17*tk0$YS<I%8R(T@qXs&Oeg&D3KE&Rq35B<+bMt==42cMBYnsLIfIKS4T(NJs$+8_mMdl)^w#QYVGApS4j?D2P-Sa|gn0zn'
        'iWH2Gg#;+g)j$dO^g;$xr|C9=P3G*BM7Np5kjW2DC1O<f8ZWY{I9?Xz^U&-oLzVpS3sqvK=a=c@w`c>B$JFiGKI)rsT@+In&Bs-)YLA#jwg@QBcFC)?ArE-i'
        '8$$s+42_=uRUdFw*1U*TSK(<JzRrku(nb=tx(yF63{dM(&lxM=92EGr^l{Sf>C??|nUDy_+$e^OX-63vjWOFOAb2ZyliIeaa?IY9+GOUXhiwKEGcX~#&NZ0U'
        'tyW*H>5R-C+XP{7C@F4cX4fs8UvmNE%n+H)C5*K{P&E67W#VFSG3=CfRhK6+Ypcf}YwoZKA{N8t7~Ph)UwEj9HN=}#HslWDwot(Zp?ig!XmVA2ONrZXDLU9z'
        'x*b~O7JgSUL@=wQ$Z;bENjg{DE41o)T#2mWx`gaDPk0h?q}A->L!wB!S4v_lTJ|Z00OHD|ZzABnr#)s|vjb)L_qpPWo<s#KL=QSTIYAVGw(zY=Ox}`KFQzqY'
        'HI>|!b%zvV(upKfc;?47yqr&i3bg6Ul=E#`(H$d*S&BaEo3gj!C(`3=`i7c_hL{twjn}7wg_4kspIiSI(^1HplYed7Ks@5Wv`)VJ2y5ndG8Ax)7v7Qspa+=8'
        'c-6W!N)7rDN?e&Ew?F)50sjq@%)R4Prz$C03R_&SkUS;@A(&1(C2zSVc1`*rJxDEUA}26mBe<^Y-&~_^2`=q<8K2l0DoL_#n+TBR-K?$XlQ<Y{S6BC8or}9;'
        '_acqFesP0IV4gApQ^r-cYFiy0;0<GO^<MRD*lF&GdJz`VOR3Di;I}~Ft@f?52>A@=1uW<-8w(*31Xi|(Vq`+7cfNgYb5$7{&dg*|C@#@3WgGdQ+FUjlm4B`w'
        '5-5=yedd=ne#eH{_FF2Rc!U1rv|;_ps`=R$RLEyFLPuYtN_3z;<qZ%kJ3)hY8rxenEZz;7=I+4_KOB>A1epnJ9(*Ac)aXj|HchCKB*E64GM|7;Gkse>7gER8'
        'Qr{WAFz!aY4u4!`&@qk`3ewi;#;5=~_h;}~RFmH`U@-jxxXv<?4TUKd7=r3^k0AR(I_-=k%iDxZ<}iW}$g0-K&lY|2&u{(*lx-w?'
    ),
    'instances/I010/small_03.json': (
        'c-rlq>y8}9m978lDH{4M2pRW?`RC^t91t|wwi`zx1(KF81Hb!OUlc|43i%8ylGUAARrYvD)+IACVqe!@d)NPbb9eXckM|#5zJB@P<+uNJ_doi#UU_)){=>^R'
        'ukK$wyw;1~zW?#%4?n!v(zoB8-hTh^&-+iWe|quN%O7|(Y}@wBOZWGDKW?#ZEsl?`{`vmR{kxYR-oE1!uin1C|JL7lc>CtX&o6&?cs>96X;CaxAO7LR>vs=7'
        'KfL+#i`Nf7-oJUTkGy~M8GVYcg!<jDFZ`$%#-o3~|G3JJul(zmx4wP<_OI{s(0_XP`~B+|?|-^~^`K?^b1q}K#~)t&@!`$OcmL3<AKv}-{?Wz%{_y{O>-`ID'
        '*W16%Jz3tm|LOh14|;C@z;71#^8Ne2{`k{e&x=33efQ$iR=#-km$&cl-@N#EjQ{;;rFZvlKD>Lle}DJ#-TmFeo7eY0-Ru9o`S8O(?mm9~{`K8y$#<{b{;U`N'
        'e6PRU|LIQ;uO9Td_jiAL`0$sz`<Ji&a`*1--|lqZSNg`Aw{QM=|L*Pg-#&VZS9Y)W`s*uh^V8e+4<8<WzQ6nVrQUpf_os(94<ES4`w#E!`+tA<J&S$+>Rx|7'
        'yuEw*N>@Lf(s!rDe)!A1?(**ahu?na&7be?^^pJIS?uON-96~G|7O*1-oE=0InbSdzJI07zI%Ny5#&MMz5Q`{sK4Dm{P{0D*2fF~pHFA^hZi5W?8V1t)H&ty'
        '=<U}J@3p*FA6{r>FMfLY;lusADR!Sk_uE%5etekH{e8%Jl=S$Gmw)Ga-?xw+zx?T%QmDVqTmGsUi0a!n_m7qn^q<G?et7%g<qwbEAD>j4{rb3=?R&l2x2>kF'
        'gdS>)W7Nl=nk(Z|A#Sn+y@u4&2#-JX?(H96{_)|5hY$aFApw^#-@p35QwzfPCoTQgHy_pDk#_&8*Pk?c{^Jjy6yO&%__XN%<uBns_{;X)=UnjDx4wBK5&!)k'
        'eE!S+^7}6Mzpm{+xp?@j5C2Es`kiZg$_)(vZf)Vqwrl&W?fN$#{?FF-g=ZQ*Z~eb>ZQFNGr_14U*Y>qc$M4mJuXVdGRO*jw`{v{NzJ2w{5U20U)^cyBPv-Aa'
        '8>z<AzvA~>%ssSU{#8fTf4}?qJw6%pFW>vsyQS|#?W6Qx-pQ$MzeJes9<%;6Qi#9&tB&5cPw%xYh4E=!`qtQf{a4jW+AsI3sgGaWWB7iI(YF5SQ9s6SCr3A('
        'y8P#F{80GrEB)n*jrCXb1lt#1JbW!@_T($yzE-U8d@KJ_M|jSahp)Ht@VP4wpXb8A-nN8;Xy`?5OE`#}@6#$iu|5BC4GqUX(C{P&8V)OpVSjrbjwXuXAaed('
        '>c8zfK7ZnHE?lU|4VP%R!Wn|1@Z5VI4iXey;l;yOLP&SDEk{}Tm*SO2vx?!Sp*uU!u;XnB&zEq8XF@FwXSj9<THYM=(?_}CAc5#vLyNF)bZ$R#9*&m#Uvu1Y'
        'k)jy(?L)&Zw<TPwgARwaE#VB6+>6hNt~ON+dnyx$+kswIX+9jJAaVie`Qbpzv*w{^CC`KlA{9K1CkoG<wuC346kfdgUlLFpZlL9!q$M1`s<;PA;W@C}aQyT<'
        '98Frnj_vs#q$TW+I~UGSRtQ(jwfK)Z`YsDs3|G%s2<Pmzdq%7HT-BCvH1$6m-V$zwzvok;uy4clg)Q9A$h9~G+<M+-`#t4EHx&BZavly_$_a<1T3uV;+~G(C'
        'Up`MK9QHuNEmpi5U||oG!VBnwKAf|-Y)0`Vsed?HAo|&)f^gBCqFb@`t9YXDB#eddw2;VtW-RPn6vG7p3*l<wmT-yo{3xaQi$v!R7b}KmDxW=L-T!dZ*^2~<'
        'uVk)8xEkAXj#Tlvlqg)Wn>&i(3i|`+&oMOPE7n5~ho3)9`$>4(1AUrp2^Vyrw?2y_LL%4Pdw!8s#c*T&-Dp40VHLx5aOa+W(D$C(!*4{6z0o0#+pTZ|&~8IY'
        'Z*++B;pd0b&~VW}@dW^Ahs%l1(I0xv%$(2s5xxr@Qx<MW(e2_p<NROtfVFVxsKv7<Tw&j_;+_ZEhfA-vgo6NR;c3gn;hZJQqe#nhwTIuvH$A<ygf9;MpR2%q'
        'B@;Qq4L|=HJ-KJ)6opHKxOX0(hoco+FKG%&xZ)c0jj(jhM2>LI9<FdSI>ghM+-q+6x#lQ0JPA6tpHV_#PjSmRqTJh$2<($P7cRPd7M^cgo`$h-k&sB(cMbZi'
        '&f=^*uCLhJa{GC*i>J;$d$ZDUS%2YzN;%i8MByL~`jQUxHZtqbA@ug#NYNGk^x-*vTIIL{*3Qwx6`q!{@D=fvu;UE+>4_Zs>4Z858!DV(TQ0J|eE~#{odamk'
        'h5X-sTj4-u;+_8-{L_?jp8XfZ!u65Fo~A+UX@KHqFXim2z#VS6|B?6n*?*xR+(hvrNMhlFK+7vcME8^X@AJ2bZ-WGHCim_}`aOaY9c5bnS$kV{ND>RjcXQ$T'
        'z?^XWZ3(+n|Lw{muBYM7T^N3TWBrAzL5g<Xl79gu%kX;`3*l;l|L|q}pPhI7g*_RrJu6YzH&A?=BzDBmA{-Ve3SSnH-r|-UXt|Rp_riSW4%Pp-Gjqb#*z?21'
        'EoWszg>yn8S3B0`xIZHB75OdURz5pm@E;D#K-&*@?r<UWuBM=zwc+<^3V-3bt1V$qd%nY7#lty^u<xAc+13A2dAY~^CF`eY$_xA3^QVc=zuXhue){n4Jgv&N'
        '-^#f#6gpg@4-HpLK?!FtxljBvA3Oh9)o^@_D?DvI^fssHhWuaW%EQw#(4O%pC&KY5h1<1m%dHdYI$0vOi~sN8N;sM*hTV`Mk4qA}HMZYf7GLohQ^lK`+ttLp'
        'n-V>l5`D#=gbTMM_h{38!u7@H7hqe$EhoD4C^wve_7e_Un%{Pb&OO&i+kH+~J}bR#KckzEI~evT-Nd)9`71QJ=h&9puUYN3tZ>`&FLxG4X@uNQ!W9m(E#YWx'
        '?#rpOXRQ<MFc7`eO74DoTW%rrZpkyhYh%M<F|K{C{E3^Do{O&-c2E#`;#TFb8_@DLdFJjoe8t<I-*Ck<r7efsmaoX;+NXwwa~4D{V5r@d_|UK?=<hRS^0IKn'
        '8zOpKmdHMT;xk-yP!#r*hhE9A{2Z<}w+9~@4qLMP!Xi}I0Z{zxGc7MZv<MfJo`*AFxfd`r<FaQIUjS%%qo7>swuHmxM4$aj);Br7o(wwN$_f|S+Y&DHK*MgN'
        '<tvuv!>#alyZFH`9zKgobc+=)%qpI>%QEa6ZoP%jcSokTT|kl>&X6jG9ap%H!VwKm8*%NtH2>Kw?j8Q%RJinT?$%{_yZGHc=H)(d5h~n5i%YLrgqz{IP5XHc'
        '4gHG4)z3<Y2scl3cZ}c34ZDQ6cRuZB&)vi~I>g;xf1fB^P~k6JF(P`|od0l3&o4q+&Pw}vuHO&6!ZBsx_;P;xIh&hRyoMTdxS-G?+zKK$Hq;kD+_zSU>*N$Y'
        '&CHyysG;G?@bhr|^gLW>!gbtne3vx2{RUb-BRKyw476*`iLUnNgTwWyf4HF*M`jd%#cInX{SwDT=AlnBqxd!e`AbahvqRkB3`%r6(7P+<&g~N^y6g^-Jur&T'
        '5s2<^z*=}dNaTh>U;G&1+q~Re8Ls1|=i$a!xS<y3*U)e@dRutzYReP<X6r3I|9uz#=Hm^%{ps8P`go7+`)%8LX}!b{QjTNft$z3GTch=!YA!*4i7`ETD}=G7'
        'yk-4SOA8}Dek;}9Mlai_t&Ydn>v0=>%caHI^gVlPE2Wi^bB`sp^!R$)2yygWa;dHBnvcJgV`yC;sk&*c{qZVV%1u|>TGn?)dHmMaw#eGbR=3S=Rci`e&ze)o'
        'bv(XP4SFwbnMV#GKHjAoV(Tr$7_zQh9={bs<(c$}5^~CqZ&lJ3vKFT8%iES7-z(J;D&OG2TX_7f*!w6|_tYP;SKFqPQ>cyY)$Tuj;4SpP!|AC)&e`57MYpS^'
        'Y}%_>A1`Bso`%-0k0i;*<9#1v%UXl>za(vpt$m9lH&$BGc)SX2p*FWg?Rf25i|O%+6rG5kI%|<V+BWHtg0?CKeK!O<;h_sj0&*H#+){h|RvoExh$*DDCEHv*'
        'Y1Qf_AE|HY@dfo<Sz8hGjf}jR<Z6X_0DYiq{dUGRrjdpOTT-w0Z3p9M?0!yNnq~LWskfLrQayAD6T)23$}My0Xy4K!2aaBERqdf&u;?gtx1y(y(Ue4=%+jEk'
        '8jAV&EiJf6oFr+5{dl}~=|-)(Y?ciermG`0oo(;Pwj|$FOCR6#hQurmiHT`=FH#jGO7<q%8Ru47mAdL~+1A%vjnX(7o2|6wU#hxFt$MT^vfZfYE>UMOq*i(W'
        '6B+G#O=Wc5att#iqmHPv?XodFWE0$xv^Tx#VfFXe-2j!KceRT}yXE#r3KUz@mgwwFn0Q^w&Owh9>_A3Bbb}-;_Pm@`8dWx00@}2<)lN9bGDR&hMXjXTfkdrh'
        '#H8J-GDh8%SldyfF4trjOr~{GGO4Mx(shz%?WEt4Q^s7!7~MG4Ayv^fH>t60(-h?(k<t!!JI5^j?Cf9L^exl<p?hdIWSM%1W}5V7FR~&TEqH92v<O+i4c+NO'
        'syFOg+a?nu&5_AV_N|~Bjfka`z$`AN1bG-;41qU$5wvI-pI&t}*(ck;4cDpv;_8N3G;O&=Eyro(i`nTgQq|{UkxWTWZ58rvG8D3A+I<%^ZBMQeBz;Ton<uW)'
        'n>yW(>~8i4mLpDbb}|Z*`TQHZD(RJ{*v!XBhqFwG+)|J*N=-~3bzE9REgQRH3zYaty|>z$L^_+e>v5$Fx|am1+TqI==sr5lT(irq{D>k9IiP?sHqDZ|)ZrJ5'
        'Of-Ls(oK8Yv`ewXVcVnwmgAH<N_x%h4;lU<39Tokef*_BR3S?t1(&XNj}>GLWL^daY%_PORmt)v*<87XVcWD}ho@@EC~vk+Qef$al%UqEi!M5saGN<0s+p$h'
        'shWIeDR}bcE0hz|J!HgXY`RA?krn6xWd3_|<0Q+8u(Tj^>>-sdqd-RfLQ>Q1OBp{XB`rGYHq0u>#mO;AhqXF=(^N}aI;6>Hkh^^?OQD4hk+ZUu7sVF1`zY(R'
        'c>pAjD81G;DmdxxM|6{-ZPfZv7TYE5x(sSAGN71U({G|T9b_bEb(fGNF0!dv+b-|mwo_-JLy}aZ4`m5*lY9cvuN+i&{b>ljjIjcm%~Z7^wmLESV;N@OTxpFg'
        'bZEL`4{jDZ2DwW<qz)<g;`KmsT6!u45+1NhttAmUQ5h49739xl6BJ%5g6zXJvYrBPMLF7Jw~;JE`l>ua9=1d`LBu0X);h`(nRlNdkQ_zC(YT)uM8;YQ?`6{<'
        '#St}6^C0hImT*QZoQEuqw$V>n(VL8TD9F{YD6%Umk+s0E${>44Ks12*D0b6snS{!@%jQX6<M7B%r?1t?TqK1r<*{WY&Mq^O(AvAlRPtzrh)Q=<=x0mML%~kL'
        'T+6k)&`5c-b}e0TOLLElOH=x_$r2{da^wI@RFboymC@gle^xGqkJLVPGp$lR*||FPE-ucl#De8j7+x)UmvG4ql8-96h_>&t$93jQ$d#$26uF^aCzT!^&a@%7'
        'P;?i0<>Gm)gf|d}DP$?V`x(#3zH?+UTo&ncd_pBWk#4zRzz`?0+(g7{x7tXgwY8F7m(D!&>V}6eYjUAHRQ^tJI;ZT34EZ4jUShxKi0nedElER=YcnRwymX~g'
        'R&Uw)z#}C2RSBt7HY};20wnE{%u00g9;YLbA>0UP%%lwr@`e!h#U3l5lY}NY)f_zo&)@@ku7d2CTU9cx3>%-jrNt)@G|Oquz**MXg$X+t^-y6ZtoFbd>Qk!1'
        'Hru^6#l(_p9Qd%uA|#2(iqxRED^ZM%=yjx}nDNwd3*to((%sV$3t|RkcokAqcY=j|nrZ!FWE7bxWtRO`aN4WKRMY!O{1hOM$I*;VgmgsbQpl;2%f&{%u3gY('
        '<nB6GlME=TvMHEwfJoM)6K^9ij@oF$wLHmD-#ql(WH(7T<ZTuCxi&UbPIgI=OK~JcI?~Bu6v4@8*wV2DvV@UmtFbwfqR4Ix0#?bDr#K2>ly)joA89k#t5378'
        'SYPjG>x&~;+NFfECdu{qQm51j@39W<Z?$f;3*FCdv{2!O_2)(|)5?c17#Uolba$%q#CY|IMO9Ney_u#}khO>=XfoY#W`c;Dhn|7Qk^lha)Z)>WA|QE1c{M4D'
        '*&k_+9tnReA?&udIV71fW!Saa^5jM2S8!GvF4qHe8B@t0IeV9_arN%VOqh^auy{ohq<kpXDe#N=(Ki(LZbXotw<&JS^8mNFxlr^$#347R*h9~2)>{vxr&Vg4'
        '@PKwbT&V)BT%}eX#wrh#M9WT)blS!$Y*Rcf>D)Ld7Ya#n#Ky=r*eXz9NxwF+<lNl7Y^163+!9XhR9-+dnQy7CLX#0v^FT&&-U)p{bjM;6Buon674h|9dWwY0'
        'zN85r`vs#ci*g)70)5vLONBm?7Sda#d}iCbA_S=-Szp-}HwUh!5R%k4R<{XSyhKki!nTAY3RdK6<=CYqma33HCvd(%)bGA5maH4;^vM<+(*{(Mvsa+daKw&;'
        'D~y%MDwP3Qa*V11UP!I<ndauFgBI&*@@UDTMAThdsGz9h`aO_QP$9#u?{x(cp2q~x-L0JhMaN|2Nn}uYsGNqoTM#*b4`AaJ$yHX)#%6rKhx<}~GHh~Ihw|`&'
        '30DF7wz=7t1&;s$THqE<bd{IO(A9DZ7krzPwdn&S(<$513(y*es2%h~@Z<u?9+Z9C1}d4reM?aaVTqX%)Jo4Qn^gf++!3?sg$S)#pg<H$!Y3h<{pt(&uWQbD'
        'UP*KC!_vyhq-Ay&BwT7W2$_|GDOdDpMT=Gl%kFc;w(GJZQUw`XFo5Rqtwg0!XV6(KW>C+BGIpKu5-{r^uvuCGIHrdy)Ffisra|^Z>XZ)^^hbMd4rTyS5eCU?'
        'da$1X*oc=E)kU+OShTF@O~C^8$qq!~qI+m7l+BpAkpIPz6ht6&H(J~Plp>O<*d|Hgr8~gCAT5r0kR{>B6iY4nYm17eDV{02v;$G>t%Oo?sfQyWwdd7>GbpJ<'
        '+T)_YwrhhnC68+<hGZj6gfbi0#MV}psb`j{EW_;?h+>h+&w5}74Z#bf9g+?}cGI3h3|=FpwYVhM+8`O4K+VsRR5I~dx2qIslBY!aq_$qs@`lH?N7hFbk95M7'
        'Ru))OfxEsSEk^%M(5T$Wi7PhIpN^kv-x>%@q2!kB_$d&g1*66#+Ml_t!t+Lbpjf#`IgIjyPQgg2nCZ77Qms9fG4Yh*#S`s0)+7NAc}-~WsywZ3);*w_X|g<^'
        'yij(pPgO#3cAjzH@Wg^}Qx~Gb6Aa4%>6i&Az<YGtd5Y{LI+FLk92O-v3MW*97erPu2dZDGB)a?7?tvRB_gW!C8Dk}n@;`(;cBjI*BiC~M(NR}vxNI#}b67o4'
        '9#DC_&M!)!YFz|Z<`1}72Cr;hDWv|Y=mOL=dw3y_mB3dhnhmd3Pe3?LQA*un>1`Ic;)Igw;=8*<Q1XRGh@O<oCy{an&cC_kOk|>2N3Ss4eVI&Zr0gt#>7IOb'
        'QUnR6VuakX2YdrJSBXA=4lFWKuqqXmNsvpc4&o|DQ2?xvPp&q!<Qa!TW&JN<t^KfwC>4>QKBX*Gp9sh!(G89?v{|qxZ{z?L@&Ko$e1k7rJfDipEgp5N&9ehc'
        'Qqdl5vejN`8(2RO)JieCI|>%?m+}cj`yT8yG>}TdK-3+iPZ3f9k==rvHV`vvVihicNxJS2K%(_g<T6J=w489Mnfiop5;pdPcX!JggE9&VnF<oB)Y~gG344@y'
        'ykY1gDg~S*-=y^ix5G0@l|7)!xg<AiAJt}=F+D?cK!!xF6HK+{=(Db)U{%g^Bbqf~*S)pvlRDDYii%#B_{Hv_3I!3s?+BnS-|0z!lnqcrijX{~*c7d2$?^b-'
        '=*^uAwLFqX@&vQ$(m(J7?QqkH*ak{gC9RnhUrOM?vh)mGiU7PX@O=Q|0@YP;T!IJEI@wC}!QZ{U(4yiEEuk){u%c>tD~x*aLZ!qaqKKK$t}LZvJYOfy*8V0p'
        'jl3}kUh{%2$L-`HWa*+Kae#N)T=_k1iHi$S2i{PQ7L>_s2#=$^sPKl|0SBrMI>)YiRd?Gm^*Tr@0aS0j_9Z6^ABNOt4EN1C5#=txy1*U23@j&Gs5rsHEMj%w'
        'iG=Dkhe%}2W}v;1x~9c!R<N~<w_8HGN(o7~BDi(GEkOaYl(0qTC@5zo)d9Wl!(mhTQQbu$4B$#%$T|R@i9&I)h?B~a1coe_47GY)42X`nQ7$BOH-gj^l)}if'
        ')FmcvQ~}6%r&0E5ev@h`;n3deXgnDXah5nqp_WW3kx<GCQ&&t5nhzp9K!8Lb?c^1OJ@5*EW9rI80M(b~NhgY>4id|WCIG_Ape+y{B|5kOlAdO7b#z;a2<fZ&'
        'm~bLARSHETI7*@i(jRi|3V^oklGbFTL5sD=j;+8y(EdP%0HZK*k`}NMwo;xodqpA^v|p*eVq(h<>m*p@iApzv&&aA3pav*8O57YilX+=~6Q}Bxpy>-Fxl-dL'
        'nvzlA*b77>hxerLGMNR!T_o)H6j1pFWFojS)v0g|I2P_*FN=96OaX^&<Zes&O;wb5y<_-1l+F|vNg?p<PXCff@IV3F%PYYR(%2wuQ%dEewpka=q&~@+YYK=;'
        'gvccg&wY5MWu|Lc;hQX!v!o=qa)gLLbLt<L1fb;4&8uR>l{gZz17kdC5ok7yrdj65E*DyPpF{+O3tl43vr0VCY$pr`h-~_52C5mW;nF=i-U6(7VOYRzf<BVs'
        'VoT(-Ci|31%W%M2uSy`a!@=<mg?e$qB-3$vowp$o+6^T|9^yc@M81@BL{CuRb-|nKpa-5P$$re#w37=j_!wX>fkLk<xd!Z!Fs96Ul~-qEqe)Y!5XF+5k|TXD'
        'K&>#&T*|1uW+-|yEODCv;=0Y8F%8r1SrAKrOf#T&(h&I_;YS%x@FG%3<X06hxDat+AW=Mq9h*F>2y89&BiS=AIw>ZWctHo0)vzsu1qb3vg*z;4H%OWjS&^D2'
        'k0WG6NXj9UWY0K=%@cTQ0U~n<iX5&_I;7l;OXuMHJAp}x&c&o~ErIX&yS5b5B5XlQjx8*jif4)>zsd)a<D*-I&?4y!E8kKFEWwDdSW0tq0jZ!;9MieD*_XbT'
        '0l$~3xo7_bo)Y#1Rj)48&XfSBbw|mk^NSTjLaN#ta8C1*BLFA`+FYHEr`#VF<fLRm@AL;I%YyjQyC+O!YkF$P)>3~jv2Jm~wAu%3gF{eqoDG<PLQz_Xa7s0K'
        'T)A6!2s)rN$ue4o7w3Qz$P=V@l!0vvb@ti>#g=e?-31PeiF8p;+I_U#gHkE5^E6X)uQvzor=%pq-uAkV0!%36*do_D_$OcuaNozmHPCH<5dpfZGgm4#?+iWx'
        '^KwaHrCh`w?5)Rqp`I-3HaR(_S$Z(ZlJeIEj^@URgsM@_%4La~6JjHiMM=mJ1;xa(evql9JMOzp76NdrV|c(2l4a0QphOR4^uV(0dNjGn;VaikLGX*42eN@2'
        'r;XDMle<k=q}1dih_&0|FhdAElQgV*hNE>6TC|xljRo~1mWhDwOCv=m_M!YS7PgQMc9t74b!7_+U_?nuo-=KW9f6@d>f}oYXD-m~K%h^Pf~-beh(zS<aD^Ap'
        'cR=4_AzFkU%e}}36ju;2SfdM_I%6Fhl{BlA58&WH)e$JlbF<7-D^8WNmhLs`32IOvqVvGbMWd!2bsiF=w9rW!7|MW#3pvgG+^inbHPIG`0*Zq46wS$f$$cPa'
        'O3=tjgU1Ro6!I}-q<ZcJsw)#o%w(O-U6xWn#R`~kz);U`ar-h$b@o0u#l23%b%0?QsS>!AzLEfU$tYZ58VjwGls!8^TU!phXNKTBw?{{juo7<UitctwSc-3F'
        '0p1h{-h%9e>`Ny=_m&ef^N5;4q;S#*L6)+ML2B=5(Ku1YKzFOT+c0@r+9fT0D;`YC_W&TnGpZgNP1-Y|hr;8~JW-V{$U0G?lVkF%ok&JmjzXlmCfV^6aLNB{'
        '*{gHhfxH~V(+|Hk$WFj<6ycnBL9iMM0JV~fh1JrC&~=Ih&X5J}vNObP9q=kIh4~0j0;Nv5O!jyc%%8kGHm|ah`%y8M=jq;Xf>J^KX>gMqVi~7k8ESwcS|bDk'
        'Ag9UFN-!54E}oD&G^m7I^?ONZw7I(I<`yGBjZ<>lbkw<cJtaa<BgO8<=@0Dtw5-zQ=#4{^n~@Emh|L4-IQ!PHlu)(otR!E0WwuNVPZH2XfblV#Y&>wMIe<)='
        '&ImW2kgN+J3S@`{Jq1FR0UVH(`%?RwU3u7j*+B=p$^9hi2y|GYivT~o(01VYFm(#)s-%e0NM6WTlane#T^6RGVoIc1F*cTHxXN`XlO&|u5}f15ATH&TJ#=W0'
        '+Iu8VApLMthseZ9-&;}@@DsRkAjU0va5*7O!l1#;JZhS>5FHwEcwTT)vdxm<a`n6fIhYK95t2Js;`trDjjLNYIWonS8jXTyM?(|Fm;`%v19-LflpxG{Omijz'
        '9dv!7Xi|l^a3J9s0HMoCE-4t<DC~gATK5jC*kC8o!v+W5dBWg)AXRj9n1iGTj^~o!jl&b%x*-%OGG&JD2nIY3B)e?QRT4~=<|Q_xdOO?%y~E^+mxbQfDA-FC'
        'Hq5e{&kQRBMw<+5@|+GE)5#%ck;m@^niDWz)S;ZGFkouU0(@%={etbQQ05~v2R}-MXw;m+?iNtKLKReY3oplm?F~{lJb?{B%7H_<JBkJgVw8Jh2@QR%at%6W'
        'kH)b5+)s`nc*ofwEddlSvNYA30SF2}jYfoM;hl{$;Ep)Y#ZeP=Z1i6c&IE_4poCF)DezjIwgFkbgxMuxfdsxqmXgLma(IsxDpfqp4RM!OxE1)x0ZA@qdhbL&'
        's+E9LP#)dxc36a?Y?BD>?STYT)MyEvHa933<U)`fx41koF(H&aLY?NIypk<Nt5giLt0WGW9#px>=;=?M+;}QYkVU+93+*lv^vxb2+rfyj$+M#;T7D*xt%zU7'
        'i!Rg*nN46zx^Se&&3lfBgDN@>|IdwUCOK)-Pq`@sx&|(l@@&cJtmKEYa;c~D6o?|MLK#Tcy*d?+A{|wnN>b(09w&t$O<>polUWv$A?g!tahpbz4dI87+yQUd'
        'D@mu0QC@OsVAIE?!L)0)>VQrGK;I^vYb^C!Xq{b#Zp^hW?ygN1qGU8~OUrAb9x!G#enqg9w^d3gFx4FPlHMpRoqV{p*#n|0&NYB77f(G1{FJM}t@LKOjZR1z'
        'ahl1C2T#2abkVC1aI=UfO{SCC#?E*Gl%Y_;&ROgaU38PD4foGc5n0p|NrC=QCyW9OD~OP|(Z*m$JgM|h%BZo81*yPuBJUjb!np<2qR(4SzzYq5auUt!8MxUs'
        '0a$)w%g}F}w+bb1z*PqvNzP{`qJadh2QLdROTs4KBLgJG^(_QH7=+0M8jGXobeX~m_HI7V+yq}fQXCu$z+M<~K%b(X*I^*ihcUbS$i>WHbb9f@sVUZ)t&?Nv'
        'lSK&^!%J>5?zF=K>&0bg!K7ru`KOSw@F%HTWEhn0&R{suUIn3|EUq)m0u;T|lWuHp1$um|ZZ_vCEQIw)*HOZWdVGX)tn`#A601x1s)7<atM$(C`r{x+t#s%>'
        ')%FZSu6Cl$xcAL_q48C-T^q)FTiRheeBfC)G8Bt!CPEualkn`>5fzP2BP^8&uc7E@(Vt9F){{3#>vHf43nfyEG*RxK#7_u3o*K^(t<=eYTI@SGKCN`vx}}wO'
        'FkS>MIi*8S2V=^#cCh}X02JxGl7HrJr7Wb@6ep8hB9ed8Ut3SS>6Sc^AUA8!|7ZzWTF0P!O#BtIoR%J(M1GkdjXQu8CW)j|UXz7)x;P^Q5}vD5QSj&!t3hEE'
        'EHy4|uL?}sDd|di5vV%*&E=!;0$wtN$_qsd50N})9k@HWRw^Q{uK0X(pH@)!?~0u^Lc1`VC%TJ`wvOsco(v>cSH<-NeI1eX-d1)(R+8QiuU`;IY(Sh4XPh)e'
        'a57=+0&wBEU1BN#2}U1llriE2zfO3cvjxbECwBoy?+B8T(sW{h2G3dXlF+KDqxrW8ib<>_)uTCBH6u(k6$86Ww15u`kbpuu$%zu)AfN`Vaz{9;jKs)eVg~+L'
        'F!(t!Eyz_t>ur;qJ^|c??<yIqy)P`@SydfyUla;==a|z8O;^zXI9b|%dz#(G1fNT3U+<yDTu|S3`<_53>AXd-o%+^Mt3;0jG3yc^!BbP{0#(c-IKtcx`Wd^A'
        '@R<6jkQ%zUJhm56py1`{hZt$&V{ZD1RoXBNj!4N3LeNmKp4`4GE~?Bp!7CT1mQ9)_P3B{G<%*uClNs?M^9F205xmofycjKd=V`N(!dW{&m~)I~^C~HvcL0JM'
        '(nJ7hbD4nwt3*pjM|xTNSklLpPYQrjSE1?B0Rum3ncJlOrX{z|zBkADVN&55WwKnmp*P7R$Wg==y*ve<2FgA2DdIwANHblPnDqtxq6w9mDLPw#iFFi^RzhS)'
        'UEWzedJ{yNZqFt6ot}cKCiut_mdvR=VIqZfZ9t#xEtFW688V#-Ml}0%G8Z?}u)9IZ3y;4{82~bqLQ?&8(>`;pG-E#lfw4yuk>vlDRTOp*MgxtdPNE%DLv$<{'
        '_u~FQF&2&@&){k4_M+=-5-;&1j=#=<3d{kL?{eg$!wm(Cij0=>l$j1ZM6J**?;8*M`&8c8vUe$xb?7UNp;?~bwh2{shzC7*e5uf)!0kZ4mN5<O)aQ;TuHI-&'
        'dm!JGz}02Ki0mpL+8kEpw?c(U`Q-S6^QC|&XwN8<u<LD#5`L*pqH%mIZHjasl*#9#e`lF6!I4ne4@*TR&q--aB`Ss-ZWDT?pdoWh1BLU47#k!Zl+9lVQ^dnm'
        'K@ywpKwr+=2~>=r)n3*B8&VuO`!l?^arWOZXF{U6%oZAx$lYLE^ypM*==nHXP~zwq5JXtY>J*@TR6v;|%8KDlo{eHPDJiw^n-0}P#gze9V`T}^b%YwU$?kU&'
        '0Z=G!Q)Bj;8!MDfkz+AQ$j6N_BZzKsAYEr<Z?lvD1(%shjzk5{i3hK1rLN6#+iY-Ia0(_RVF_WxF4JltC4l|Q&gABVA2=zBvNGe!g2!i!321W)9YALF$er<Z'
        'Bw*3oE$B0CliUr|<A`#U+RQewM3=@w_acgheBJB9AA^%Qn**bF@S__jgRCuixJe+C7yxGq=#KvKP;+Jy{BVcY#;lK?_$OW_fhjRv!5}SlHk!iatYeW-G`Dk7'
        'Pe$;N>cjZ)8V|Env`x&y%S*Rrge#Lll$?x@!PFT6<f52f!W*X^CLDWMJ3AyP4arT(k?@Uy0Qoe20&cGNofKN;=>d(4(dUflKp+=w&XbN4eW6ukjD?ADYUg8C'
        'jm~Bn^9CZuOb<5LVSKoVc@i|B4?7=e(tQFI`31}2%;`WSQt%4I#>sa`Ht>9%umHgrGI^yDJueN6v?t@}O7MM`lVvE&1YfK7Z;(mDi-_#8leOo}#W(?zTD|Q}'
        '7Kt<~;jf10J+m65oE<tta&44mQ%WEt=-bkP06}&m&)4F8)(@EaYzt{=>8uC!fMNjVu{j-N1Gl8DkfK3c7%=qt$*gzQo;+KMv<6Zj-yGMZ&I!8S0p+*FXN3$?'
        'j&9@8oxa0_6_}wMTk@V2W;alaAuwL9N5{$lVr|7)E--YU<R_>i!*LnL%21gErw+>)RP7N=n^P;W<C+<L%X4C6Sv}p>0;Nf)ylo+s;=reiFH1lbA;)MZI`-3J'
        '86q>CQzz9f%K(B50!XQmbl<D~%s;3DMo{-}<=OE#v%wbqjA@f(7N*oYE?A!IaR7PCvn1v=oatb=R5r}lPM*xrDa1Q_lY}mq%0!)%iq+-#nNCSeN|Uu${%A6#'
        'RgHiwFX%eG+If-_yj_x!W3qST(jhNkV}+$pxv;jS8z&I7(c;1U&$4(rW}(u$+@0tN*ByvrBhqo##2J!p>OaL3V$zr>s|x;Hmk_eoLXuxd7M2PgA_)C~Tz)~j'
        'X-W^1)l-)U9At;k9lXJ9@f_Ycg+Ar6M0KErByTx7rF1Y3gwkGR6qzSQG~D92bYji9MWluOL<)eX<FOIBa+)Jgx8Xg$)9cen%M{nJbTtDq#W_r1Ym1d(s4|oR'
        'vPdskQbMM>tW$H6Dsl(6qcK!z!Mn+pBs2&}a(70Ym59SPn3O&{0g4D^LX_3nPXORB6#;YBCgg!tBaB#j<h3|@vTImps*;vdScV2zotDXHnc40k<yj&(=+QCE'
        '%DxhdWoS>E0Va`7Z%cP0dMI%wBUyH08q+W_-0JDqD05mCrHQyytC=GjCf8~JYuo-6s3J_a`OPdHop?=?AT#^Ld>J$t0Z?EV`ihVi+Oe6><H>U7ZgBC-a4rBB'
        '1g-%;2V_}jiW$z_L~@rAWhqRfJI6$Mrx+0t#pO0T;JoCbolTQ#3dd=|lyER|2QU?VG!CQ(YTRs9_Da$WZzGIiW)E3KV`eLGsJEHdg=MVWscARN`h-(<+1ZJD'
        'Fy6qnml4KQiIMg;uXBA0?W6rPBgz{W6kAT=ofKj(KqQ#lX_h>~(zSaU9s{KzrG?<e0HFdLmKHv*((X=#6#I;MmzoRknan~TPAmj6hQWlW#<-9+DOZNcq3-L%'
        'JE?vKN5i2lLj!3Zt$;%*mu2Qlg{_(T#JU$MH?-C~hX6om@=m7$%VoAId-ai-^YJ5w(S1@hXd?vC=~c!epJ|SuV;HKVIn0lavwb4u;pf<y2e9Qy`3r7y<x8kp'
        'GvXsJ)Bj*@0RU|b#vTi`nKApM($$BHQ#%fm@kPS#%q_UCGv<OI-j~_kP*0feS$&(}@kjCpII-K7*ZJ&e4#r{xQ~FI0vqErEKiZSL{c$kPkP0pwO&{UGWNOB~'
        '&dQ3nR?Okkk<r@AobX9;%v3cQC+xWleOLrJ9T<Iq(Xf(f23KKQD)Dp?QlXf%PVaN0bjHjiYS&InVAL^y^7M8-9eak=WL?t~_*kde)<rLWYAfxGscnF-QwiPt'
        'SB0Z<%tr`Ixv(?3nPg0{&N9J(`E)cqVdcG(brLujc}jo2L(~cL-)B>Dc27;uEd3Z6;5L?}>cR}OHj6e(L)+;!2BJo9rKc{59SWp74py87{4%YR=){2~I#-ml'
        'lu23h$&2!}jL7DP5rWs4%RDP60njJ2S8(|m1D(h^dz=^!@q}u_WSGT)P8UO4RjUrOK?Ip_AAL(+)0*QD3pg(wMNYw+ttJF_5P1F98Bpy&)whQwYK5;SXTw;u'
        'rJtk_>`n&eSZu!pLT|_!mN_ZTY5o~lOYhOaw+uU`-=q`ycW-v;@Z<+D>qKGvhzE_YX%69Qo}%SCyTK@1Z9bwYW0_827bAvzx-Y*40o=@ZI}e=;z~-C_S(?K$'
        '5#z)(<~+-)3vZXLpP_$Vrks~Duhy5&&e>VWQ0)e@!c(pJ(+13>SGKiG!<Yk;(wx)2RqyOXfu!DaQZFLSbYp(mfPpc6=@p}2fJD4FFB`ok_AE43IawOhlo@QY'
        'P41ij-~|1dG>6ks;5<(<sX<AIQH0A6SV*trduU!N9@@b>8Q|8kpUXu0NG?dx1yyw%fT#`_1(>RO-#Y^y86Mvu9C~?~BB8W^p2TIkP=;zDsbTJ&^Y!t!ZT?Ee'
        '9AUX|p0QYILiIixnLeS75k@-R>f>FcR}<H!1JS4VL}n5L4gf^@!80=@&6>sv^uUs2qBk8Qo4fCgxok8~F|N;hqCq+vJwXsIoMpk}7fKdHeAUHbmQx$-8_+<<'
        'A|~A(Iwv7bT@ECbG=HFhy2m=ogNY3TnBRdu#%;{djykC09*{lcdFHsU6_}x4j<EsrcRgHgfeabgBCAywk`>(6M%hSP#;+KC^RI9IA8cFFwg'
    ),
    'solutions/I001/008_large_large_01.json': (
        'c-qZeOONBm5xyJne-LzDYy17kEkJTGU?WD5TgDKYWOJ6bMv^INGP?^O5?^8<2?F?P1WA0zB|wm~5#-OrUjK}IO}#kMh@`ZX=*8|rB8%N!T~%Lw)y>xHci$Nd'
        'hKs@#%f;{~gW)ee`qld%{`7<4v-0{Z`ozaYcJFaZj0hLj^7WlOyUnI<GG4@f>hf$Bo~ESyvyyPPx4FM{g-;&ID6!Y{_})#HhaKGG0T)etc;<Duf@=@>{Oi@{'
        '!QeeITJ?1B<>-x;UuegVtUiCdzBatCYC(@Qa;)*a&wEY38sFx#<$O`?p=C>*e<m$HpW04W?UM^%r*ENeS943=qMfehq_5A1k+FfGCj#X4<^#m$t|)vyt==x%'
        'd)CRf-ItG_RXfdRk&CiPR=f-#Ix?1VYJ^hEa6*iKkEp8n7JB2^a$4XCwz>KFvlDb8&pP?mN+&WB#we;RVMbG{8x(@DwE8Tq=vB3%j9Si_)l6`yrL9*hNE^|k'
        'v1m)Rh~XBtGJ-1=3|Frfgf+RUR`e`m5v62MM>DOYgj%&)L0Dc|E82kz5>O_gC?bYff`76;vcRvp@IZRuz#@!DB`s`47)&K;0|G+2PZw+*Sd=nFHD!iM3S%)|'
        '4;YZPJzA@^S|ILHO3JNN)CwZ0sMQP7^s4B7CSXt{cz|p!LS-VEuD2GXZRbwdo?f(8ivTAip^PDH2$x2fTD>6CxewCragY!yh%f;yh!Rv9R<9Q2=EBD61PI}H'
        'Tmd(T6p{!f8v@JnOGj2G#-dCJW;rN^wG8ZuHV`Kvx=`!lS&IaepqkN;v@~N)$yoMDa$BQ2)FDE1t~65&&RCzc7)1)`F|yhxEeS3pj0U(fNf@iA7}5&fBOPq7'
        '72w>MP-4Ms!Zc)J#GmTi1uuYt1l6N8l3608g@e_*AcWaf6Y;rPafK|z%5<ec-y2F2NRz7u*17ybXr&EPKtsVeD*1X8)S6v2u+G&=Y2Y>Gk{G6S6AA|59<^!@'
        '7YHUQfbXar1Hj7$(u6|us(5j(u_#p`ZwV>15Dg0$l*;Q?S?4OnkgOCF+8ETvoY?w2Y?Qe$Z|?@$DOXGhtHE<EN9vLdv|aJ5Qo*x}tWf5o!Z(y_ZAg6{)>QV0'
        '?CsG4*k^?_V0c;?!c9H2BL`eKuDVIXj7lbmG+Y5IP!>1v+cVLEUYXufD8u1^mI;ts)wDP*B)@9qcs8;tYf<P6ZLLIA+_Z$IiSDr=rYHEIkko1lnxQo)Zc~vZ'
        '*@d03qeU4@7(tmu1fvAyV|}4-I@$H17d4h0X$}@hjR@6<u>L(#pRvx=sT*=}0<;6tr9o6_@IftD18G-1F5sRJRaQ|jCTW#r1}V8d3p0ChBG?UBAoC)mP~Hm='
        'C#qC^R3T0Gi0r3mMH$!~2TVw))vzp$AiS!r&gOwkGXxb!J%aL)Sz6DT5PCfpSSJ{ZS{tYZ2O~66k%qkyYdQz^OVlESqrx{xt^o>I({3ui!0y~7ieW;vL?Mjg'
        'J?xGk!WyWc7Co+>o#28>im-0Rl_Hc-*|4E6Rgc`_q|G@V-cATgX#qOeusJ7s+!#5fa0FelsIE|78E%bjSe9lNhKskil^6wLYf%kSlvkX|Mj|L!kLxifn2Mno'
        'Rw`^BSk3^44Wx<jtH#wiAgD)%aY0c9OU)5mywO&=&wNE&I-oH?Jz=C30ViY&4>UbergmD%5%{c;oDv&q_hw6-`6@{_?_9Lg$&9ErVW*L5jzlb3qf&<UxW;)3'
        '2@Ee?Ahx7Hd1XXXC2V^{^|q!mNWh@9s^o%<Hokppdt8S(#Zposq@bDsXJWcx<(5i))pvf*aX>y&+9*S*;EZ9wN;cX`T-8?R({;{BC={ucObAJvUSwiDRv~R|'
        '1;^u|OcdZ3+;Y(fft>c}fuyBYjE9{#8_q3RDfo{~sdLbRji8AN5GXCt;T6<otw@h?)mAGM9n=tOwWVR_piwC%uF3$<J1T<gt3{xJ;T>?@Y$-~6RH|)Vr39sx'
        'NQN4iFwmuDTC1<hE6&jhw3aX>LqKU^g>2>(vd5~bt^0A%J_VYDBG_8i98;Ag+r9HylPoQ=>FqdQPQqEx;m_}V{&KKsV6Zv9HOPJJvwOc76fgW>bKG%I9w8mf'
        '(m_@%23g{#MHb_!^&E|cp_A1#4nJGE_3$^RN*A+A&~L^Q&!&qaAKz!QRZ`wuk06*FUe2b)?qa1k3@l4rk<F%+4(D#M@Chyy`O@z?yqiya;m7GLA20mG$Km8`'
        ';UD(pUikRa@@cj$%!haGA#^|4^i&y{&+}Pco_E{M_2Jpw@vhbC8Q!YwB%6K;xf$$I%7ybWQXYs!_&<L+el<>JcP^V&pV(`8pZ8eK!A_-OmRJoe+cv#DC=A<U'
        'l9ol;+N0CL5G!UApSx)syr*=;iWTBng1NlI|C8~V7O6C`Ck7LZ{b$Pz4SRGyhF<q&TdA8Ywo?9KURre5>E0RV$|?(jVd`C8E}QSx$%5x5IYu6b>Dpbs^;0N5'
        'd3<qEp0!>>)8~i2)880Yez9`6aG%M&m~$bPikEZ03d%*R(XLv3)ZCs9d&4+zmr5l2Tc3}Q3e?0}>aq#Eq||K-DUa?hbN@INm(#^^KA+_)*VtXZ^Tmr<xHQ~('
        '{dhM)i?IU?tz)bTZ`(k`^&$*^9FTQ2q^iTW48DroF{J}A9J^P2{0=czCXFgSmT-D-_W#z+EA3SMVjYv{2$`Z9!Pyj3G+w-LP$JA)!jYD=Lt!W)6WJ(A7>}(~'
        'GU9^A2}^Y(5*rKUQ=br#crJA$iKCWAF;Qe#4ewpEDrTT2F*Q+Yw9q{EKH*@?B6Sg(mbjb7k<+oU+F2DxoF<M2%_0;Dk>56pqyt>6v>bt-rg5SakBwJe2!qrb'
        'c@*v1Ye#^!&L|(scO9veIIUD96YA3>kx|Oow&mR4XZ|;pmQhY(1d&sM>sVnXh)caly;B^mNEVS)W4bKyF^Ltmjz>viQbu*+5|!BDE<O{#Yj+ov-~an}Km6mH'
        '|9$(-o4@|{=H`e0{`rT${o&1@{`KA8zqq;i?mu6B_vIhoeEIwDzy9aV%|`^a`pwPU&3%4zL*#fh4Ws$XE~nrvhE#F2U7}bIFUFi{nG$belKMz7##0;lgfgL-'
        'QjTbzctMPY{T=bdiCB7Xf*)#TneJeCTVAlrWo1;aN9W;eRL2Q?lEfI8j*Qodh#bZdR<pbzX&h>wm~k$sWzxso>y%?QrHIsU4<KFQ=EWlqO=FWnQRoAsFcRyy'
        '-1s#vrqs*S#LzcEP+6GBa)5}Xu_RP!7zh1FTR(Ek2S7rg342lddfPjKyU6bRnwL~Z(Uld3W&4xtF2eu-vD0Kx?&$6aO7SB1uDrU<P*VifY>p?hSEXl+!3-SG'
        '_9Zgn*gyDqxyHaMK}eUANg#47D&%ehkqIFhw5dA6^G7(h5*>ZAKzmOl$W@MclDGJYn=itzuI#i5>(Aksdbznnh}b5x+a(Y>tGd(CpGMelpW)BIiSoN_nk|CX'
        'A7&5e>-}}s{GiOZ<6nAkrn}`jB~(j-)i2GIbgDA38%Qjt?|_W2GyfrP+m=Fyv#`F^j>D~mTQRw{>{EQMo}<+9s#<nc!?B)XTKh%gG3NIp9_?|CxHW4NQ*5Q('
        'ldSP5cYJcF$7tgEb`zW2#MV(xxfZBpmKB+Oe!0GNgk^4eKb319&cyLwirN@`3Q&46D|Vpw=G(8n|I63U-zS7VU%MwFF1rJF#ibJXMz^nq#}*7$fVy>qJ2#()'
        '^#j0WmS$TtD5>VV@8IwM0a!#78U'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-jFN0_Xi7iwFpM+~H~h|8R0?ZDDL*FfcJLYIARH0EE`vY7<cu#qoQ=cPMjRCHw4;Gt*ZoMIr_%)GC#RV(GhEuk0QdfA5m8_L<4~Wu3|May~xX9zWlmelAzn'
        '&&%!om($a7b#b`7SniMCPOmSQr|ZMb^7{UKynFof!H2`g!^`F0thKCRcC_qh*<I9I)N$Ep*}!bJY+|-rwlF(ecDAhb=-Q$yF1xkt#uA;){^PcTGrDE#ayEGB'
        'j%TcAZ~4x<U)%mZvSs<6t7Y-mX0v4-*IipSFuS#EQg*!M`}OJT!}rG@yWQB=$;1Ti$rxf{;Dn0_+@BF*0(WVonBcuCF;O@%#RS%LtYTutiA_vwG~vqJ5ZxuZ'
        ';fPW<K7JLup}Q-0LwHy4hVriDt?;`jdP93x_O{|x6uxaV5=wudeklEcoe$Z0EPW{b;do<8f1rLS{gHSTr9ZIvq4dYZt0?_})eogVP(PKv<Kr)tzN3CBeaG&n'
        'Jo2&osq`K7Q|UW)Kb5|teky&(?x)gs)K8`Fs9#Dyu=}O-15f@^`hohT^aJ%vKJih%lzw3MOX&xm{H62*^-Jjop8Tcs1E2d-=_l$>rJvaSsq_=|r_xV6`KQv)'
        'z!CX}5A~<gPt>1EKk?+BN<UG5D*eRnuS&mAe^vU0-Cvb{q5i7$>)-C*yu5$+8vp?R{{sMrD8Pn15C8x_*e?1'
    ),
    'solutions/I002/009_large_large_02.json': (
        'c-qZfOOGSTalQ-Ce`xSL!_COZ%*gOffOS|vf);{q>IG3OCVMEcNs5ow%r5p|>*57$!+@@WVM_;H3<x?4g8z*7@iQD*eARRhD~mNGs~R&6b}=g}qvG{NL_WU!'
        ';ScWadaHG|-mH56aM%0UXTSLLr$72h?^SVqKKxb4*OR9pU%5UT<>deF2X;-ClZVMHn+{fam}Se!Jaz-yCfgR-!^1K>Wa}_`zm0a!9x`~!rkjdKJ;|-va2n#>'
        'U&bqP?X7(N<@WR4-D}m~KC|f`aN@H%@fm9Mdg}9wJGP%c-(BlHoumyu?(?(fd@*=f&NqwIwI0{_^Hm0Mu};qyqu1(EWBRxo&L8aS^QHcBG=1E={kTUoARI3E'
        '-Y&@JtBnzEaQp3t)k4P?)wnDF@yvzn9s377$(Q>N(rl5f*I_v;e_fFG>I#1y|M>h>c?iq-FdI&$ll40phVL5!O@@up<h*s^wW4zK1H8%So7p<Tmi?Dsy*h(J'
        '^{UxlP}Q;)g~BVxK*lgzW579ZmGntt=Wa@4CH*yN1O*zM)nJ*Jz*o~)wC2tbS(lMUp+Tn<veL$TT}fkXY%kA9xH65(fFTQxG+7G<u$o9P&fJv7izuWbB^C!Y'
        'D#getPD<lzD<oW8Ar&BL)@T(N>&3iswML?_`=&%*hLOTW@?KfxNjv4L85vpL8Shb_kz^2!QA7@f!i0AeN7JVFfM$I3#)B7^V1-Oe43#u`BP{QXLe{3yMm929'
        '2MpSysie^wY0`*BXp@iP^E7%>xJhF9T#W;y^(9aM+!X4F_W);{SR2D6mWQfoB)Ga^J;Th_Hag-ktY+sOc@tq>wbe0VfLqkarbL4Es62Y>9g9s#fL0LA?Tob6'
        'CQ^G3<Wa&378j|jJ)|_&-I3P%8Yxy)MHGO-Opq|L+Ui(RSH`SYa39JNg8bItg<eQtR%vXn>^`mm=admhN6stJHKVk(iSR?2&IDNX@thEe0?jom!D?P5fVs#t'
        'w@74Djnq1VI+j?HtaH8^?MUM`gO8?Q2bkHDlMs?TB%qEK;l8Q!xQs#?cFu{Hj42&a$pmVZ)~ZDh*_4k?%&N$$X9+$8@>DCNG^U#Z^UE+&435McUj7Tc5@%Jr'
        '$Y`D}PUQ7nq|!)8+87NHc8h9OQ;FOe98lk~f)T4DPzSZKPROlxA6Dtk<mb+y(d(ErCvC|9lBza4;ITWga(yBdD;9-Rj7o^~36*4k&gAFLfB}MZ&>D>H!`Vde'
        'f!f^^vtGvN$gnL&2SU~hBNOQWEwAF@F7o;bbBQ}V85L;+*49)LX&dU}h5SWReIzi%5yObp5jTQ~ybg9I&sv*C4azyzOcFwBbjDZ9Dk$O>4QoST1?NEvI7hEz'
        'nU1UZ2#%OL16t2;k=7U+%?=tXL~5VF0akY={5XS1?Sz#!Mv$Nc^d!KJzDO|=ZtOsi6^INnpvWS*YDS{4x-;p3`ZRh%i(W}^g<vdJ0|9BwEedPnbbxXsCQ}K8'
        'PCQ_ONNLS2I?1L)DrcFz(juv(8BDctb+$WYfipm>CjmPYOOaX=a4KbvEuz-Od^FMTd1H(>;wyDEk%pi%IG{cs4LFU8BCG>U23XSC-ZUL>8DtK^J+LI0RT~x$'
        'n4Ed#JCnUS2b#w^9g`-(tvXe4MRNfXZ(ODms1ql85IeCr#^^-!0a~joC+Mz1Bt>h3!q4bL7!shB{I%oAt7IXOB*==hu7pNKu6i~Ll5Y{SHqKpX4Hm7K6X00H'
        '!bE)sZc5{Yavn}#T%571&<c%-IS}q5F7lR`)%FRrg_vR`LQ+1wR@F4xHd9xPkq!W8i9Rd}I%mbHdMjU<jaM-_P?YJ|NOY*IGl@9axfW{zjl(OeSUJT4aoB=S'
        'fB>+dJ5y3V!>(FD>rv2-x5$nX`Uvjg!g_rWAPVUP<VgJMn8_t-JHVYuC7+SfQPFD%53NF{A+h8GmF3Rlt<I@miF}gRD1c7<V<MT%j$1_Kjh%<K5?hHT3YOC;'
        '616og!qw*fQN<i<gseu?Q9&w#)He-0E`;T@w;CCRR1z102}XL;83%cWKBBkmVx?6HCYK<D5}9Pz8HKDzWZag(i9J=Zh${A#lYrH6XJV@}WYuGI9!5JAVL-Jy'
        'USsORb(2=uCyI1|5jjQ2o|0@t-=fKBBB{`~LYy<gK*6ep3?^v=*O^oYoCD>Qu}%OTE8|g9BJhAVW8@}8n!eD4z(_)+M3FYhN25Da)j5ZcM)Z)BQQldOU?8#H'
        'gImn!GzU5+PPs-l0EC7Tlaj&s&SY560s+pmm)OIYxZK>B8-RdYPA;c@OyWqy<dEe@nWRP%cE;$O16T#$7$5fwu*9enG-~BKQ!zg$i)?_3qJU_nvt)Fq=IdU{'
        '>@a$=mf47D1)Ew+$F9Xm$&Hh9F$-WAP!*x1g;e#5J7advD(qk^wn_*r-jcy3P%CvOQm(rji`Ir5pw&X0_>rV-_0XABX6K+CfdSqciIv5RNVt`nsbf21cIu*5'
        '@&d|rlvuC4f;4Jvb4^Qg)Eei@IkxC+%tWT5j}Fc6IIGg?B($=c$$0HjtCY2-&di}dgGdL809>3=rkyBdbyf$kGtzoaIT;Y0sH1>7Lbg6ZqwCD9va|95C?Eih'
        'W34oKNaX`eXRyvWA(p}zWg)~O9l69*9aOqARe^d$>b`I=F4%ES@Ic%MD(OEoc4o@eS&Rf50f5(}#fv1Wt<t(hu+zls_`Xvbh`slUB*03~@bKL!DA$EL5=^+b'
        '!kk4J(WKJ>raN<y&M~akh*2#j>>?7I)N+s8Rw6$>=i&N>twJs)vXDUYbZy7pbfV73lc@VF?w=$^c5zM;+O({q>dacfvt(6kk3@!<fD@atfmNMZX<palh&>fu'
        'v@tm+L4~eS6yO$VY~ndgKkirRjE&`Tu2uIiEqV@UREGqIV2Y&>h9VS5tD|nwsy3k!V)@Dog*L7bRJu+bQg_C4)J3bxcrmEt7%U2@HP9+_rk-3^9oZ-rm>Q?+'
        '#wfCeKKd5t1vHaY@DlZEt66x+py67w3az<E7q_|;R%##jp54i6Vn65>QBJd2<uOTReO&tBH2^0mw4GsMT|p(K<Lp((asOk_X=McJjN^d1Tx3EI9P>Ed(3O~Y'
        'jR^rz)B79mtkUF)I(d!753O#f*DQ?_SI!eNC`O^s-NrB8a=M&wktFQ*fE>4*HMe0R+;qBw0@SP`6c;3})0#+Erts1{w0$cc!wHQN7kg~MU0k<P<@*u@t4N>M'
        'aaZIdf!$ev1hoSx16~x-$GpEscdbAQTFd(jI7J(4;>>YJT?e}TK<e_7Ry8^o4}K%T;Ox>a5wJyD(+s)^Tq7i=SoIgX<E{nWpv9O!E;@FI79EJ+z;uiOond2L'
        'bgB?Z34Ibl8Di~P_ZpYZYEZGOHGl=Sq_*~^UB7?noQCel4dujTfYxza3YV5s><m1uYf<A4$Y_lKa1uFHX>_AIvznuBkP%ah0!?*XUrnfQ!o*unrs7zcqIixD'
        '7!&vBy3!G4&{{04V|LLp8B}6x2mxEr#Oq=k?pucuzJYTj(%J?SuUkMBgetNrQKGlt#p1v@ZvWY7g44-(J()cWmYZoj4!HN@r?7l?x4-{xf7syNGUQ?M6jpcZ'
        'H{ou7itSx-itychd^cII?k1x!TTgPiYxl<bz4(yrOYQw;lkJATKTmiyFZt~Kc=GvdwO$UMCi88HaesX%4M#68PiE`m#nRJcV3Sd{p3G;Z2QISJDvad9dbtV5'
        '2R<&QVI2nJ`Esxd(~!s0lh@(x^LB4S{_Emy%lm~Ey~pfreEf9(B;PNN;4l!k-2_3M;q_sSZ7(dB^JQ^f<KgYUJkfb@d`|gf=W^TWWcF)mHy2J7?Y!Xl!_xX='
        'v!VQ6z8ico7|kEE$*g?Gv!0*Vb=j&2y0F;PMjuusmQIfrX^_{pSr@(SkC5IsThFIqna%PjPeo$C#Fu<NlDGRPzo&zSJSuhZteG%v5Pq|nNXJ1QKM=Z}ioV9#'
        'baiMI-YyCrA0PVcylW^OpeFh;3)!+LdLEb8L}4B+W$1Z)U&qT2VJ4JM-@mvjj^N&D_E#^(sl`ETC1WdctD<{)Uk|gWU+Z^^uvOGmz2R=VeXqY~L_8bE3yCSI'
        'cX$ZP!N~^C6|iI)#@S>lf>IE7uru#{yIF?!)p0XhZ5E69aw{Fj>yKgmW*#r~j)FfpzM<716Wg>?v$D-Q=%QR-$Kem6x!n$_Eb}$>uhi}o(a|=X`mTKYqo~<7'
        'fGiESu(7Algn!5ur4GvyveQp_qWF=rHcw{qt_G_&nNSg5pB=N#!pPH*hn!hE9{NBg&v=-#(?i8pj~OT*VLsNB8LNhF9IF!}I}(3xdSz8VcI)!E-A@jFIF7qH'
        'VjjW>jZ<cv4ec;4ao}-2%qaIv8M}OlFv{ZQ`Z#1X!*J+UT$0$xQqMzVKh8%IW9L4&V2sz^4MUv694J%P+RVF9)J<fhDwAk@Xh#snqmdnsQ6G9<hNnsRZK-Dk'
        'C?gnV617wAhQpD{#=(q3=1_XE@-oIWLSz+kl{?@Jhog}nYoJj!awF~?HFXq@{T|ix+rR$v_kaG=|NZSx-~HD=-QR!zzyI<5fB)-u|NfV6{`kB5`)~gK`)|Jf'
        'x9`6Gmv8^@Klk^aDTDg{evvK0^8Q}g!S*%u7w<0l3O-^;B~d#%jot8ad1qwDD)?ND!_aAsV;+VPXhYh$OhE1^#O=(5|CtIZGr0{R9&-|RHPv*1;T=%J)~^-n'
        'y&GK+VT<xCGO2PI7)5~}nPDd5VDDtqYMc`T=Ni$({nkT{fyO9r)0&~{J+qYAC|j)GlhASQ$3m#kBTUgMr<{E}A}h-Qf*t!@=pC66v#^M<m^zW$xST?mBhMcm'
        '<S5&`726OY!!xb@^6+#~?)Bs`>@Z4s6qn*cujqd|d7Q`q#MaJ6(M-jYcn=NUEJIdY-A^{_%|x;03%PUhMIjjjK?#|d-FM;}2jOkVH#=ik1`FfObQ)pa78Yd>'
        '5!6H#jntF{;gk35+_q`|S1al71FmxGY(9u#!ZcgR)iPCmXLQ^Jii^FGyxLFn>^*G6R8Pv{bn=+*Jr3&qqu`_E<775jMXG-~c`MKQbmu;QQn=p1&x7En$IZ?+'
        'l;Z{QPV3F8fL5g!yElo&>w5v!cNpL$hC75!FW<uMt9p2D*SHp{+qL}=wo9OuDu`7Hv?}1%hd|f!2=f#Q?DB9=<HZAGQ>d{Xc^^cOCvoHl$9f7f?!HbT%e{J?'
        '#Fx7Ul_;~+<~i2feRTqH?w@`x?tJ+sjzQZ=V7F)gObpbU`TA%8zx&(ozx~fYeDbM)&`)-fD%v-B6hJHY7DllD@I~)bYGG?!4+8O+Efz7;ASQG&o*XPgfj@uv'
        '1Nry=W6ZnV'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-jGh1AhD;iwFpS+~H~h|8R0?ZDDL*FfcJLYIARH0EC&{YE(fGgzp94LH0VzbkAQ;UL^!sF-Rari6jI=-re=e%<@@%x4TrcXQ#fcnN#QG@N|5*J$|{n`E|Iw'
        'dO6(Qf4zA=Tz)7Q9}f4&?>DEHhv%zueK@^;I^I40{orHyR9-LsX>HS*)cU4%sjZu~N^RS;O=|n5?VHwi>DZ)0N#`b=oAm4gVv~lFu1&hs1=#MHC8nLZrfsv`'
        'H*<B(wi{<vig)KsTW7m>*0uVreNP$1a}%3f>e#d{wQJK>rS-CDo7CE-l^DBkTFJ4$b?^7*Zx25ne<n-k4MyYwdWQ+Qj6PsOFXn^^y`%vXdSMq#$mOjCCZ?P)'
        'm<T!HFd?&}lIdp&az28l>lmqIyGh?G`EJtqO2(UXzLN7Mt*>OgN$(qZZ_@lm=3D5!knA_<e<S~0`rpWZm;d^P|9WYEBl}(2-^hN~`${AKUGFZ90B{LFCjeXm'
        '&<Oz70CWPtB><fOs5<sL5l|%ood~FsfR4d03Ft&XO%8=bK$Qv534kgA7z99-01N`4Y5)cSP?w$|0-B6~K>#!fz#sscz7H5gK-2dF12=!U2Mi*h=?oZzKpS#q'
        '5(91O8G@k6L%<{knhb$S2y}_SBm}xX1x#X~%Mh4^K-UONLZC|oCLRD~2uvcNYXX7@=rRR@0O%5cAON}!fgl2gBp`@@p$P~gU`PUj2pF1xAOeOYAc%mWLm==b'
        'KqIgSfgurCguu`n!6F8R41q-mOnnkq#K6=HEMj2lonR3JQ$w%_f+-<b1i_Rsu!w;<bYFwFf_fvcLKMtMh6sbXk|6>iivCFiLL}W%AreBDDuqahntTzV5J}@y'
        '2!=?Cr$RV{#=!`On0f}gfrJJl8X}>=h=!GQjD*9|)tV6vOVeOP!%Ao{qG2`tMFhi2U@(GVjihiT8deexPB<)iN-)Q=NH@*Sbx}eC*Muc&p0P73o=jnFR1zex'
        'GCYM^GKJ+)>3RvVJ}NpQusl4)n!Y|P5Kp<5Oks;ul9=EkF?$yApDr;WgWE()$lyZJ5;C|`)TN?vtC&5s;9}8|yx?xp5;VA8O!`IRg3%H*uwyh&(7>9}JVB#z'
        '(VU=xWutk52KJ4X6pn_CqfzB}{rdjh9{>OV|NjF3EK+=RryT$QF#VDg'
    ),
    'solutions/I003/010_large_large_03.json': (
        'c-qxnOOGSTalQ-Ce`xf1m&%C9jL7iKfPD}k!GhtNM`#qu;w+_}?iQOp-UoEBb+G{3Frceo*w(=p1BTCn;Xh+(^)np7esOwcm_<%KQawAfY%*DuQ5hNW#WTP8'
        '?sv}4&TqHP_U`ulPtMN&;zxh={U84656(Z^y?;IbNxRst-?sJ<&5%hjK76uSzg}N8mlwB-_Nv*eul?H)c0czcn%A#4?dxXSF5el0L@%y=@wU0Vd;bn^?HkSf'
        'vh^>0<L}seU)t-xzJGmo_Ia4y-^zbr@AW$$O#e%_Q7;L&fBoZ!_s-w$Qw|^bUYFP5<6~aj^6QJ&o9nxq+x<I-Pq_1#uR~8`hL}UB?D>R0@^w6x#!%Ta37^0-'
        'p)x)U1J5n=v|fEZ&mra$dU_6FfcuX5OkiOC>1*AGnDfxjGYlY$y1f28O!R<;-Xvqr?NjFb`Ow@q#Q4uY<w7T5@%Q2PqXqK;Nc_#?3mbORY`5*^YX9TiG(Q{s'
        'x94Ae{Mr75HrMlJzP?;<zp_bXGq4g$R2IM>Ikuk%*&qI7)h({?uC{K`J%0G}&yJuseD?9*;Ka{f{MLzHTSrKogV~&lktJh}hsjL>v3HVt`mH0$#2i#PNg`lH'
        ';DZ#~Xh1rNWEgyvq3bFKTjxxgi6jS2tXx=Tt#pw)Q%r(6Q?RAxAjL%%+w=od3<I-u5EjKOD#4aIX+B7?usxhnW!C@{GiKYvYO9BmVmM5(4Tdo48V@0@6-Yu5'
        'B32Vi1z~MNxCe@1LSY?JNTQHUR3k*A{vgFZSbC=z#+6(l<Q$oqBIhg-4g(MyJF2K2fT<M#BW6s(oH@fmdTlVJO4V^^ii2@;f|$Xumy!wX!~2*Kd#8BhZA?PO'
        '$(kWEVT@Q%$0pT#pm<Wj6%xjr+2}S=ZHs*vf!N?QA>@Ky1Q##`5DuKOZ~{pswx)r#)8Lp3Le!{;ifTI=wV;rF^r$;|2-&64z@>?72*%tL50h+zWkUS~y--X!'
        'B4IM-CR4X~n61gMN;SY5PNdkDIAsJBiAHretdec8RAVllNHLmCj3%jr*vp^?>9w&818-v(0cE0rOjA3_UlSch*0~o;q9=uPD#ZpbF~?|NBohi9*2pZO(lzeB'
        'jU^+dC}s${9aVA(WDKKPi$nOiOhSXLuSN_msj+~pX#nd9Mus3{dKgS1WnW<}Kx-SFs8XQWo#dznFwH<FRThPkGt+i{rEdCTu(cS(G?q3DDJoRL)_F>ku^-q4'
        '$<{d<b1T{!8iN;>Inls2<KXVS5X_Ruz=@({hu4L03@VH&zJ?%~Fq^=JEM_YQ&V_iJ>Fr#pFQofkCN*Yt%P1-bGc5|i2@Sc@*hF`dO-gIzAO=Q|H63Pa8!VMN'
        'HQ@*|8ErR%@iZZ@Qo&5dR4EWS2757LVB66N!JtS%UK7_Ej_FP^2C`i&sDfZ<gbU(2^y1_jLPsBAMUjMLFcO%u*^g2P$xttWRrqWGPyP|X^9bT*MMiM7oC|<6'
        'Ql*jA?yJnCM3mM3Cz7?`^Wr!%!X5%{qUmDdm?IeavL|qOD{}}FD&?O1n&^(790Q^;I2XXCjZVD-?6CuH0bOo|6bN!O1a{c7i520HQ-zmtv?oWH*=U$krQr06'
        'C%ST>9#^hyWQGJ_1Vaot6Bc%I;(^(Ect>9VHIZea%l#pSvP;-YbETfX?mi$)*(^s7pF6z;jckK+HDL2pz6N()V`L{gneZyCag6mW^2x|6lPIFu3Q+{J946WL'
        'ztZHN?iA+~4Pq)oPD}+5k`vYA88~%`ldW(vg>1Gm*)oU2NYh5+s32qzX>AJ^m_t%jf)rw5m8H_0fg_AYwKWcjjbQ;ZANKL7YBlcqlV!E%X#yorTQuNR5Y<3B'
        'q2TJrm<W_Im|9lwOg=5d(22**sUKn+8*o&xzh*)OU^u*sIVG($7q|O1PLMOJdo*o3>){nnprO(wJ}PA(ig9%iOv&^U7S>n?rg(Tu!ekbzi2akvlv6Im8Ey20'
        'T-}r72hdiROk#`4>!Rn!L|iqVpObMly6?x#i4+8K#CUj_ZFDuOe7X~tnH0o$+5|Uq!4m?UD$Qv-B03?4EdxPBQ%|WBoRGwof{<<$(+s@I&7oJyh(cbyS;*Cd'
        '2@{Y%o#Hr4=yiRF46<`x7b%WIuki>u62{KpK7o+DhyoAqV;fveVD;pXn=v-UXrP+aIhzZjD~y}DIK(2OZDm0;Yu^~$ehP6_plX7Qr=yVMAsA#fOF0(O>iwyV'
        'x{(KgnmIz&sNkp*v0zWwXsI-KeniC0w6JSrlFTHb5IRpRl~xiQA-iHWVVx=Fs95Cdn5mki>yv?IGLF^+l5>hgdf3^Ol&XoGpAM}hs~L^iOl6K{I2Me?!BhBP'
        '1aB8*V`p{A6{J`bL^3MS97I1E#uW6V>tMpmP-h{k3OZr*si#GbrjW^q4Pux}upqCaq)KDwM~G{5*N+iv5Sz`8D&Y``m8O{=gRU_}&!|ttWM+RVg_0``xg9}q'
        'vL7Kb9OC=5P(P7UJ!QHlYbYV_jS_=n5Q+r@N+?e#u6vSQj;e(*8XPgyg@pv<A#BF6i&kxA!E9u&ceC}jjam@b6soCAKHZO-(RQ&ZDpn>g<VRqpO1ml?BfF4;'
        '2W2p*m<?4(7r<0$i-9B3>J48;QV*|+ZRtXrBSYXiY8liZo&hkkDWd;@$WrnQ07<1jz9V+BM$f7@h3r|HsStNFkzQ#!+cCI{1S!P`8Z#uxrFxM(YH)QB*EJ>a'
        '8cqq`Z2*kwf&(a3npJ;{LE%kd6aj+nO5O?v1;+_<e|mymW<~_BfdWs-MJyzSP(3YSP8MDqgZDYo9M}ue3!V6A+~!V$H1I<4c2<;>J>;k*qfx?y8mcF@P6n+x'
        'CtGUo8Y_kLpTO0?kW(}i&$5a*tz?3WNZQW}i6K&HJ<u_weW)QDt_CKr<t$`{5Z06Kbc*E4vrHKwxL=cU3Q~-oXPMAQ?r9ezW6TCJA$w<-g2BjKO|OvCGjY9Q'
        'Gh;HSnGJ#z{2&0K8US(%$#LfS^qvud-m6S9mvcg5HB}R*Now?t8Q?i>Ub|VOm+SF@oD8@~lF2S_8;~f(QnK{`HP~ZU+6S-GBTp~K$T5~OLL^j^*>%bq)65&*'
        'BuUZzK5jXcbJ@5WP<;x;GRxj1HO1)JnYNdU1dCRhymwT9F_<>?w8az*V-}k5#gr>8j5*5dqiC>N$;${(wbY@l)|C2VNak#Ci=$}tE)r7c63bdC=sGH<O36$J'
        'Z=DJuYoTz$Wcq~e%%1kLt*$rh^6Wk4SU}b}gi8HfT|pON@S_(b0f7b@3U&3fsC~s$qp@|);wiYH=&+7)LW)Cgbs`+1M<gh^t&COGiS(_Y@+`){DY+F0M5*i$'
        'NR^sSM|rDvsS$pBOfq;4g$5z@B>bG7t{5O2sh(2ruqzhAivcUm6X?d&I78FK68!81L;)>wHBzO{YUpT6n4rq`pL_Kv0F+G$tR|WMbf!j7Z}f~5Lreu!jW8jq'
        '{&Z!`GZWF74Q6ppW+|7!hg6e{dYU@`TrFia%n>3=7k5CIFsj&Bj<so{EM^ZG$c#X_)F&0IA^DU=#+gSG?Jotx)eL2>##l|A*C(`AOu>`(vgu@_yU-aHVyZNB'
        'e3S>o<TC>q_&_gVEOl&;l~&jvL$ce(o{hSTs3I3g)>IARIz5)EIf+RvL)MWDXqJSROc<2tE3{}3#H~fI12VIb4ucRxs<edhn5abX6U|KZh<7)Ng$fa@wleo9'
        'k|}$jjqOj&Bqfrm(sa~g#Fs<shz3Nw<ytBoYzA5>_UhV5LBg*0i>ap=xr{@o)_T6K^d>*=DnUx<YPsyo9Qg#wz6nOpZHiF|6%Ak~EF(>=)IZ;iV4VST${ECQ'
        'b%1iFPqhbY9M!1ZPY@AK;<B0xhZB<IN-Kc6k(_3(kkmj(G6Pw)?DZME@9(hHFghbc9j2C)cg5Fbf_pi9ayoA{n}M7hUz#G0?%NwD<}^q~>M;$=vj+0q2-OUs'
        'P{(JZt2qSeG$#nKr@bIXCSz_cFEZkUE`d+CoYE|0-@!?QQZ^7$mRnG%x4Iiw!wgeM*+jG}Cx{&~_5iEFTc<EJ%%Z0@N%Y8KGz+2}f`K^d8uu-^;%t}Yg8&At'
        'ZHaR^36&<ajQiNdl1yG@FnkF>v1~&mskA<#t1?y&o|-7$ri;oPJwQh0n1x+=7PDrTSd=(}PLdliW&w=Mlx*ih0(9$GYRktQCK|yU{fs9+&CAbJEoJI)HI9$d'
        '^ioE&EzE3oM2<0*nHt7568qo999R^^cCwL-Jk&0RO4_~f%(J)LO2k0gMG^OMwE1)$LTP5?M(+XZ$E3v2!Agu!X`WtJZ(fL*MFOIVw^J-zOku)J{OOWfX9Pi5'
        '1xyWN>|inJlxcc>WClbsqnM-QXxg}g!Gy6IFTiOYc?voES)yRFnz1ak2&<{SJ#7#3?wnXa^)`D_Mq60Vfs3a(0U|P)0%iqw^mNFzg;Y%rS2)Q(4G9ycoG^F}'
        'M2Eu6NgX}CfGy8OL=rY5B4da8YOa*vt|pVn&Pw!7WFQfXJp*#3tv|Zb%cgy^#^fhRbSYAlJZc1@Z{z_pb*Pm>$e@tBu=L<qYiNIb+9d+`v64Vqc57j(w79w}'
        '^6=D$=vh6UFW*HI_mXKlT^(wiB~!y{V9WM#C$$uFrENbtOD(VMG5MVQ%#17pN$DXf*G>~!?wQ`5_5<GJR)#`aP)YmKJR=U6beF}18p>)|tI<l~BrNS|JZiiQ'
        '$y=a8*<6Bp@_FE-Xv?mP4N|ma*4&}`G~uXTt-f<Ta3&nYTiSZx=GcK?lxhNqr{NA}G>SFtYV~r;Q&1d6b>k(kD^A|a#*ZiK5MjbpsUNRvkXU07510B8d||i5'
        'g;wO1y79VJ7aO`#G)p*{*aC9BRH)OdwBu>#Bmnftk|%8Wp%ESI!$_4{OI<03q`{jq<(Q4~B16Y&3T;ml(k`zcMl*>GM~B=&E#*o}*1AHiAStqXXA?;n%f=GG'
        'ggKYcLpTjly-%QI-ZhyoYbBye6FoXN{*2yQ-oUgs;Od~2q*5&1)h}(v!_H&rXTK22Kw20o5n6F3!DUvIkTfTn0Ca>=11)GsBdf>JfW7(FIN6rd9rg<bq&=EO'
        'l7oq@4w*~9)kv(<`q+w}<17%OH-LzhMIHL*Xu_Cwy%Ehm<POC=K-C!kr{z0@ki2KF328GQPzUm7g~6jNo&8z6lTdB{LI|38oFL0|CGuwaN6oH&Au2`D=`H`E'
        'UDA@ln;>NNEXyu33oFe#>}vWOa^_@~e-36lFiqf+9y8e?8oimw{T)gyJOQR0v%ZvOUaG`FcimhSq|DDWp?mhz%|hG2QQ0tu+5L<iAf;5p&Zos2LX?PpDrRE6'
        '4+>A~sT`J{afT9&i-i<4<ol-TL&)dhyL)zp9NuWk?0xcXQy@gsTS+i5=1?Ovr)b*OGfPzl5?N490Z$S?z{XTChn#Yr97PZ7sw6|vDC&_F&>S-j<cx+&vJJh`'
        '!BZ=dy#Ak{%+FkDHGJn}!{m)jc^3)Kq@$SqQ<jt(zDkj!H}UXFyis)U5C^$*^~;)o&KiTE4&&>*D`Xj-p~Hljl8KUHa!koN6A$IMgGxdTI?HATd(|+w10aqP'
        '51!7iV^)%=r`~xsDP&ce9C8fH(P&l@d(RS%Y6QpHtirxM?=ssp#PeQ{JL3@2K(VvoqobW0Y2_4>nz&NsIM@Qi;5w;umjh4K@x$YS+5cH8Q%RwJvk)Yh29Bnf'
        'K(R~X4yZKN&^f_DH34&o7&Hi%U3XAv4ol~<ERXa{Qa|4`D*X|;c1~=t6evYOHc5>!rYT(SW9ACe3?g~sPBaOf1!)RL$Cy=FW(en<3oB;B9GdZu)^6wuD^Vb1'
        'Kjbq9NlZKe%o_7R51x5u14e^brkX<JQ8JWZvK_1@vizjHU{;c6IgC@!F`Y^>v(V24H2WwSU+)|{W1EFx)L?^hf*8RwXAO7+soE^;ql(mH-ys2o=pkVp1!7IN'
        'z=kQw^lyk}DUlOg2GRADRGx;hf|n(s#~EVCz<HGL8BCT#Y8;)+5=Mz=A}c0N1F<wzk~EuV1j*o}2b1(6)4yIB-H%xqa{>k9=O__)lm&(fTXuT6UG(0DfTW~x'
        '0*)Rt+@Ld~l+6l;B&rbL2#&sg@p$p`%k^rzzIuJJxw~v_-1(osZ8u+?J%0b}cF|rnoAveCrd_n_x9#oO_KWuH>x<W$>${uVv$xIVU3+%DI$LjV&(_QKYP(+8'
        'w;mqf?A&j1|AfzfcGo=2{^3EN-(K&5gva?TuCH#ln~S&W>-#o;kMGZI;PU;q*H_!;H}~#l6I(Bv?fUv^?}j(c?QOfXH@2I*_W6cyZZ6wxd$GFST->&o?PA+5'
        'FShNMFUNh+E`GZEHb8nj66gF)^QGVa^6^%CQ)@Sy>&>mR(9^?yT9(JhdV8^V*|7V0Z|vpz>ZdmD+7@OvPRSTt-WxWze>Y!Ue0{OJe$%Y4_P_Ds$}d|fs^M3W'
        'l+5T>71pOq&wpYM!xsI*7T=!I-FA01GvSy7AG<A{Z?7-gO>?zy_Sv;F+gpak_0k^Z8~gY2;>0D{yTprOwni82&+gWC;nr?{VRXISU2D}`-ad_Lzr5Kk>GMr@'
        '?6Fxl^UL;jm!A22q@-<!tG3y=($ME)kDPax8=LyVpV#x-uiGo5{PNv5Z?FBL4}$CG?{m+Dlep)MdzSOhMdaOW*Z6kYes$B{@5|e6)4jj!JJ)+b#EW^n$1!`m'
        'xqaPkE<QToz;;_T>q}#l9dS=$<(*IOHtoCH@$TyO?&jutbI%>m@4socUtIfJ=g*9P@%)5tFB%g?58G^C#69grdw=WGzi{b#Kc#)1@3{Z=#(j)vmkl5LZ2#+T'
        'Y@6LH%Dw6CMC!{8eg3++*}Kj@V?1n2yOC*&{Y|{SvPX1r`$dC^{i!Wh^JOw-uwUDSaI4%bA}p~1niD`Eq9BC23M-Ik`m0f#3)6C`O|xji`Th=nzAP`$%+3Ym'
        '`O1&LrA6B=$&Bx~YUXK9$v#~z=8Y_}N~656do3G?W}45H;=FyjtSKH7jeA#~ljhZ8$xMsfavMEIgXb-SnYYpeTbd?w8_>|yoL8X{=6PB|yIL;Od`0+l<xTr`'
        '-Tuwql>?B?VBT;fS@3+m49%*ItF~dXt0bI<l`Ku5hjtMb4BF6qxy&mBSvE^v>iP2qUAE8HecqM7|L?#1!+-qd|9<<MZ~yggU%mRn|NiqI{_P*W{ipx>-M|0h'
        ')vMqA&#!*>%YXd#mw*5JU;pQ;S3e4o@YSoE=BC}edKJ>e{bQKjeAVY8_=G9#vD&k)c$nV8o|&XoX!9bh+BqB4Tj{)A?qDBtWBjyi4epAqe-ql!#6@b`OajJ+'
        'iqgaMp0L5aI@|5)huO8pY#@uJ@nl%o#AKdZS;l!|^U%yT>#$mgf-aCKf|^ympjK97Pcy|ipT7{0&9b@KzQdubMP7+-Q?NzBu#ko3WF~8~0BF-HFO1%0T&mg<'
        'c|H{@EK&d#TO7Op{E3g6yDv>7I8u1AYrlEAyKV06`c3-)P4;Ke*D9Rvu7A0Hv$hGCh`n06bRvGnDBCYKZL@p#32I&0#=5?-Z?3=IamIy#gT|!oSEdp#+ArJ1'
        '-GdC=#|W#t%S#7y_h_hj?O4XQs8h4g2;X~0&fO24{p8lJ_W=!guVX$4UE0g$#@^khYL-nD+7372&VfRHQf9C3OhT{s+39xQ;MliE9^udVpBXILyjfqZZ=LEN'
        'uD`T<eg8pg{$QtZFaEMM*!1S^K_%>41*Vj?cegu4wfA5jMdI%9y$8r2RR8<X?a5Ml|0z6t)D6Zx4DJNx9>#tM(iK3;A!KzBUmZYMAHrHMjmnRKznZ7}ahUkD'
        'uqCkAjl2&6$B)9t56<;tNb%w05}<tCULS>(4+9Q@%e^r#A?CwJ9|4+=cRv<xzW*eiZMF9ewEI=RGP(4{_4Zlref!&A{r+Em{k`vpK;L^{P}_9tHwIrrfSv4{'
        'z5e?AV}65snfk;BZ<?DMcO#hOT(8zo0%3<Xzxy5g@BaZ&m!|~'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-l>oc~}y59EXjjQay>LQ#y!Z9vvQ}Ip%=^Qf`__q?y;4LtUO^X5KPI@<Ln*sE<p;9>(KL^9X%Rm#K-R?h%_uQ>JOdVMdBFNE8_M`1I_b_j#Z9`}zI#gO&h+'
        'zl!E#0ov;~ViF?a32^us``BbsqF#P=Z}AatWBnBaEv2e0UKJIX61WtU50A5@p;)D~{AOWKW>#wkaB%jD@1i1pu;JaGmE#pNJRXR|&Pi7;KAag2A|#ULw5r8*'
        'sTed^0!>_D=a7@NYl@8tnd+8S$>XI$wQ51xp#R{Mg?3^QU+tUF#7#MAr*4trXCAc^V!I~kzEa`zIzBU2+C6@;F}z}$%iqLzK?aziHM^83`){+U7QBknPr^2k'
        '=7f!bU5h?&Iy~sMiygZYL%TfE0ro`xe0PxD?ZD6Rq5CGpB-r!);+F9<{PytJg87D=`U$tNH+VO`BJ?I%yERkb>7m)UUI8V%$T#Yl+UL4OCrN~xvqlnO*Bk)i'
        '<+j(AfsGS#+(QcJT*z+M_FKm5lCfA|cs-)-=)f#6laXoj9@H<Dq0hg*|F_#6<(a8H>i*`;tcYhGdwWc`PN*-+eV0<}2tGY;s)AJaBo!~A*dF;SP#wWF({Rjz'
        '>sgp{QjOMabj62kto}uAI7ZqLdKQ;_KqvlnbMkj=Y|lw`xdd@<(`Jk`3`jnpZs$`asoRUD?FCcwjlAn6`@^#!Rk<#E7Ug`BskR+xaJmH2CC!Nvv8Bpu$)V1Z'
        'q3J_p`H)T29J$39)OACL48;ySnHret2l*+iHb7M(Vf&Cx)t8q@b>vg((iJ6BW3A%VsQu*r$jxdAJ41mO`?#o=f0ATlO+87KY^-(Jay9!gU6r!x|72;30~`?}'
        '8M&Qm{v{yGjY+{bFHCX357w4(My!91F(?zi72IfcH{=|#?FiFh6unwT&NjAWP{b}k@pqX<7?)SFqeH#+<OBvq>T+VJSCNkUzah8ZBMqsCu5GUL!=6)~YF1V)'
        'YXRM(L0Trx5K^OWmaE*;5QMQvgSO;YF)#&X`e*Z$$Cn*I1H$=SltUV{Z8pE?`MjU4A=2c5;a{NJ`kcdk&9Ix^U{?M?-Kh`+G^fgJ^c(upU{}orrn!&d;v!T;'
        '<yz|gd(;*i05?K($bcU)WSYAGPc)*u-M*$*u3>9EXq)}DDB9s?wU`U**jns1&R<yP30{Ltw)!sx6eU%F8AVCe;PIj)HrT8<={`81IHm^3*v5GAQVr0oB&iJ?'
        'P@*$NNm5tk3#jb|4b=-q(9i>w@0|cvM3JL`Gg0JZaE|!c(;4R+od&~wDM%pV5YZnl@1_z(Ul}loB9~}cL8)dOB?T+#Xc-t$hW;0vT87>Lca)*km4BG#0vr>M'
        'QT96WYyeh~B8-7^q{z$QT%-say>2M<_yTuckPwOUUX){Ne;QdTLRnR9j1+^c`x+y0zR?*l+y%k!k({a#x%07r@+3sC#M&vF++;NCv-<h*@$w|kV2RC}yjC1e'
        'us@2!p`9MWoU00)&A)S1HQ9>8N2iebzP2Tpc==VOWSCli??+njV~YJM3;Egq8kx>FwF(2HGhw(Zf`lke<A?%V+eF(O!Vs#Yx(_&rU{M8*O}6`(QKH~0GR57|'
        '!UeU}Trf5!xWFb)X%3nT`=|hJ6l65MY{9zRcNnu1Iv?3GSScT1w>bO<{RN+e4Bv<gF0Gh$KXA?Nw1=fIg!M4a;$ysKH=KHSUt?4!-}Vtpyje<}Y!!u=hYYVl'
        '1{bWnJ6Hp8^hCR5vN;54(*5?T1`03kfP{ydueh<i^AJb3&0Y19D4QfAovhMiEnB_0v#ryz5iZ=!ZuDlvsi$F2G%9tfR!>h)tKF^lzFif1{H&hde@TMshy'
    ),
    'solutions/I004/004_medium_medium_01.json': (
        'c-rM%OK&4da=tIH|3T1swkIPZGa}PB1NLEnU3g*m=3WRzvZ&##TGCQfdmh+>?TZ(%4Fh{!7`FG|ivh#uh2cNrdHf82L8&G7izQL4VwOD9=$6Q0RWT|aU%bEh'
        '@sEy<j;~hD>iX*VkB*N2?B{>++0Xv?r^lbHU%!}q(N0&3*Dc;kFEqq#di&0Dak@Bf&Q7kT?Rm3YT==I`2;t`K=Ja&go;Is?_SOL`@tqT&yl&2}-#`6pe4?40'
        'wf>=R{1v?RC4T<Po1c%4eiB~XT&lufsLzkw{QQgC*N$Ir5`{i;MtaC)cli08d-?k0ba`=odG)a8L_Pfcqzmlr?t1^4d%L-+?{qwjPz4zubQ3!$9eUCm{R>$C'
        'Piuc)t`|mm;xncH=eM*!{vMB>sn9C-B+~~}Ok+}m1An@Iv)z-pKk<!icl8dKe&aTM08@YS<_8>h*{oLW@_h5{_4z(I=x_JG{Nj_%n_XT^n#tm9vHA)(3|fRh'
        'T2d@TnvCEb-uj2P$KN@b(~Il#6+Uuz;$MIA2x5d!9{L-7vfJmj{`OE}P)^1%q(YIc5a+F=C~+rR?D`G&^tp#KMh+#Da?(I0s%__s*fU@B!ZQ!01s4)c(Q+ax'
        'DJ9!3BJq&K=vzoQDl0@piZMwn+eyKk_CSk1lmhKVVI<I?#K0O8<Bx2mhS@0iVn>Am0fF{}uAp4Bl<lODz3@dZ3UVKO5jflk2<!-{2yd4Xs+2GGA|tRL2@pdv'
        'Yq1iyn-R7=3V^YzQN{N&C{2o~WHF@<LsF^k+>4B;uuvqm6cu)2yG<36LBZC*v`Co?v}TMPsc7D=J2{tXbY~wRTr3BHn3QBWYX{iUG71@?T^*7P;LS_{B4QxM'
        'c84TYqdOn&sXoFXkwU@QBY-HZq}!$BfX-R(4oQGX)f{usPy*)|x6@)Ax^q_<iB^;(feLKy!f(gmazK4S{o{+2vX!jS5`!^1@P$-^J8A#8GvsI@3fL*Y;JIwK'
        'BQcJGFLtFxu~=YM6O0Hn$98;?sAqL?&=_Bc0xuN`)W{;ibKh=7c<*dc5!8Z)un2Pse<bHrIQ8L<3?97MSwu>N?lg)eQVQE?5r>7HG%#Nz32KypvG8A@)Zw!a'
        'YDQ?-@I{C*K~93D#EL(;e|<4{!0*9Oi@_KSdIT{ARknL(wW5o?hzPI+C3i^FN|Cf3Xt5kJ+Sxz4APb<wI_Q}V@N;{NFONcX?ux*Pf<Rq(A#F&p1A*%(vSz!I'
        'B2$8ErUslv#cVt3jC4SB(Z7f!GFmGP=nIgg!-{A%L9IR<Gd70Do;}T;0l_;m%N4=SJ~D_*oC|PgVHnof744Ktvm^Uq3}FQf=S*M@wyre0_H0uRn<;{}D498h'
        '5(BVS$vqg70lx2k@CBR@VaSOX9Ft7BcYG20h;;8K3eF6lBxx+dg|&1f&S(_MbLVhp7GSIlhdq?U#rjXDhFu?U??Mt{h?-M`GZOF@lk|`u8605kSg@tRN>ELr'
        '&>kJJ91<Ed$TxH_2O0yG1VUno;F=WeU13n~+VcstNDvUP1c~I5l2ofbsdu==Dg-2+qQxZ9dPx@1IEqmmapnM^<%OQbI&#Yz4oHjs{q`W4BY_rKW0n}QR%A)`'
        '1UMe<lfYe##vq1BOqn`L`O*kW`5sOTO6qbV$vmIPYSjYq{_&PVE=0&6Cr}x(U3*HXG<UWiOF|5+RdQGdxPZe`MN!Y81HfvQi&upgi7M8SRFyH-9Xz7DC?)ku'
        'r2vY+l5`Pc6ba^?omF;QYA~(|N+Wf3PK=@mV`qrrQ7r=YWK(0?Zbwq3(eV8sPk>H_u1M>~BDn9{NfAfrw$md-#MB!RC1+5hm#zsKNyQdrfUN|I<mmatvOP&s'
        'Mv-gZIg!XIyW-3q2kz(~i9BeEWIw3$G3~lVrC7)@!d3Np*WTN8soK&UZ$ONIoCE+GwF_zu+-5a&NqB-sqRG1^@V9mNsXMmc(MSqXf_N~;G{Pq#*wh2Z!s)=4'
        '!~!rlAVw@92j!7ik{%L9B*FEjX9gHhoVJ@1)lu|WJ;5K*QcNgB2nxsk(N?Ip5E}lN_tdClvKYH8iBwv*Mf<`SP!kf#v#J6>9xK8aVK4Jh9$`wz68l_`Ts+yF'
        'I{J%fgl(#i@XyFX^a5Z_6r>~Oc~HF7zf%IxnasQzC2&!tvBWTX;fojzWDxS<Ib9NR$j;3EEs2&;U_t~eQQ(|(G-jr13`sAwN`(QnB6)Z#LR8X0MT8ETA_)wT'
        '0lzHyj4j|Tixrh&3|;8ya7$C52pbYiEIo(PgWZeROc|ak2^DD2e#)T-uUp%_$saOeDFb(A$=WfFjw>~*`@x>#9TcuJic$$(L5y&~jL`r^DU=zQ)8Tl?Nx2ss'
        'K6n@6u8a{NB4Y4WAug5%s7V<*2>b|d6?DiFa`rBxBDvZ~Ul;&yDYzj>)B;Kvm1<p*{)-#QYZ~FLvjBPJ(verqJx8|=tvd}!ypV8o{25ZU@tpo;M0~as)F(Vu'
        '?_!Sq_ZU&{DWfO!k{DA0cR)yrbz}ypn#5`^`U1crM<A_W9>XYHZR2kLNoG!(qNWlHJd)BSBT{K*U|)O@U`u`ESfZdg$iRG26D@o?IDB?Z0>c`*%!nPZ-D(I&'
        '71UVgRlQL&rCgJvIy5neyw8dRK%9bcM~RMB6X@%u4kLN#RsggxQ|t0aa-~LfPkfQ0Pp>TID+YwBYTOM2x1OnQ7VsVtaENrxkeB_(e``v&hZ1}U8#HGDB}(ig'
        'F+d~fBOxJgvMMnv`~0!(86z8Eb>m~kngW3b_6e4q_(Dd}=D#x~GGHg*R$_yz${kI+aTMJ}J7?OXJ0w|4VxNxPF$%*f?b+Q^vIu^N26mco3fT@k^5C#x@Bn_0'
        'bW_q-lubqw*XpG;lVMBYtta)O6wCda5vsP0B(N~7sn5qw33hexz!p_BR0+gbuV(Q!3L_~zu#i+$7p{?kJOx6MImM15c^Sp@hbJUdqt9$4FMSn_nGagnNQaH)'
        'fGq$mKnpT2^W?*B!RrH)Kc@cI=h4BA1o$P%A=kjAN>z<jV&dfCEn$U^R#czCysh1H?b#D(z~ce>f^$hDnK9K%E1owb`o13c?gfUWBc#J4>=}5(^mO53nE<)S'
        's}DNdRU1Xiz|Jaz6cAk8IbpFB^q_9ZfyY>8&k3*sim%I|OYhBRRBZ&9d~;@wCFONMTzjubsW(YNq|vL`82?aLr@vNHwABj^&lHjZX02BwLX%dsXP1W7oDuNb'
        'yhJ_`CF6lNd{s5IQA~>fhi8cd!#XrA25?*-QxqOTa`bI*O|)y>8CP1Iv#)5law=Msl6Xx@8A(pHk3b*!I1rbQNJ_w3x%YzC!MWryalS|nFDMmBCX%WR^bHa8'
        'gdv5bh|ftO%E3li@=E(E^DMqqHo_x;@+dSCf25ZZd5M{`5>%&n3$ID<cD3F$U%^LtdREnfGWU~Y9=ua`SM_NY3KxLR0tbyd>OA8pgk<-9PF8?9y*M0ZggZ)7'
        '>e)u!i%VjuIJhW2<5Y4ld_f~AVWZ$RYz!FAAWO{k!ma+(XH<d$ekK7D_pNx_ZE84RjeP&XU-+s8K-||(Xj181s#;C)K|l3;>&;f4H%k(gaz%w0gHI9yx+nnz'
        'Ndjw<I(${BCSBBv!pJO?a}muXA!V-Cs1BeoGW1098QCeqWtIM`8*83;poL&ji)r@#6GbYDdJaApnsOqF>=RDOS6!87x83Ry+7oohB}9r5GExqlZ0`l6KBf#q'
        'eGy(VulNMupo+%l(C|_MyBd>Euq>3qVQF#TN%Ca6UT_76RXJ)nY^~>k3t!2@THb*d1Q;XmI43vmi8GP~jmi7DZzk0BUhG-#%H06LFv;-Kyn`T^jIwTPPvLO)'
        'M|=r!_Q_+Md+FSzgVriNs@Bs>fQ2Izhk1?4GZ;&^d!i($Xebg{By~>*sb*|=Kb)a#5E37Z3{Op{A|yWepcGQCV_P@Yq!=YtON#+AXv{*sGt!f2*&<czp$z~r'
        'R73P;=Hi>3x+e5V&nfrAmh=TRcqME;iVbL7t)f`po+5vbh;K0vC#XQ`y}MDXt?3&8dX}t_i<3lIv}?gtHDxLN^tZ!&Fnp1cvw1D>LG{If8*3;FSth3F;}77X'
        'j1qb7YfmD;w-jIYB}|eJt32tT)5n0qOHoxL3G2CRR&Dq0AoGxgJ&ES?Jgt;C634xlY$8kWY9(5`?^=f5-A)yavGipNtYj+DOO_;76!jcjdBzybJD3akg6g6&'
        'N+H=3^o%}1J<~e$NjX!hsBvKEoVz#eGJ`D)$kPf9-Jw}mLy51pg8EDxO=4G%X04O;_a-GdN6uc8l0{0kgG$MPCxlRe()6)H>m^s3@+ghTo>Yd#>=6u=;LXfd'
        'k>@^m+f^j^sy>0tf*PcyA{iOpTlJax6d5GRpa)w;se!>mIs|Z0Ji`peD5Mp;?gLEfV;|}%ZcLy<GvzpvfOtOz2t^B<K!t)JT?3YCO_c0yjV5IU77q~^G^&hp'
        '2wB)yW49NwsRc<!p=-)%J+o4JQJ?V60*tD6HT&e0YP+rmP@ZJuiINP)5GM$a#FF%b!%aB)I-}&XPV-olXFnC<>yd2u-{(zf(2Cmeh96D`QV2tJCIQf}Jj$Br'
        'J^3WS;W>jPNT4z(J-<19kI5#A3c(jq^**#`*j@9eEpQxz0c#Z>cbcW5NZ;Tx0$OM)IjT7ZC$5$jG(?`nhbu*2fVLhIV%3)P4Im`s)qEgEN^VwZ@L9lB)uoWJ'
        '7h|MYQZe6EJ<540dlD0mc}k)zA;PY7Onf~g+#0}FWnc^_QDW~ma#48(>k@a*xwAwl&SFV~Ir2yvO8O}e=LEzFUsaVt%tflrlME2)17Bp{-4jE~3Xn0h=U&yg'
        'smSV8I=+K~N*ug}w<?W67DI-pSk_p8K;@wBDjhbY!vxp8P!0*6YsjjjOdIVBi+e9~fTwEF{Sx773%G`ee3oJbP%CN?Z?zeT`s{@kz8NoYCIdNONzzEh$MiD}'
        'xMcFN$e@Iz*b(50BWyu?-0lSd?9AR^<26fZB-*nV7tJSS=Ny5$N=n?%oRFbIpHG;8pfLh<DMfIITB=BW9>8Ixbw3{alGQlC%oM73Tp#(AKFI)}A&c*+eg^Tr'
        'Cp32x{#%cW4#ZS36dz&)LJG-8aKV8uY#l>WYE_?m8=6v}Heggej|Pd6iqdF%T1fDyIvuwmYz9b9CC5=l#rK6Wzzp6|0tM>Z0?RX~)7f20imJm-ixGH(nMcy0'
        '*bifnuf@yB&8k;&jb$2HKaNR&m{<<QEWu|r8D*)?-fBKm%D(K%U|J&_*k>?->k0X0b>=Vtap=%cQbjSY;pf!BsCp@aFSqyJcd6F04pAo_I9e{yoRXNej4~{~'
        'uUR2NNuWKw*&W6;_CA_z@U+^a)<_0mt;~Xdx;B;YD7u=TvN<tFO&mR~2-Ptbh0#wra1OyOEA)kCpwOBc2!@Yw1psj`ZS&Q{i7h>Y-23iWT(WA3WSZ6;1o5B='
        'lLMz%V<@a7q`DTEkg9cA2kALV>`SjqLi9bOhppE+@McY~*O7IJpEr7UO@JLox#JUv!I6ZEdQ}@!s<(l45YsA!tpI((oRrA%8F*<=&>23X4Sstfg?qy38R(2B'
        '<kGUSFJd4C?26eA8uL5!U<gwU4A<Q!wHX<WWa3gkoktniLN!_{ZcM1!lnD(`6->!DQ+QD@+_i_-&fom-=IqC3i}`ACetNRJK5KE@@t?kKmtP&d`TWt<v^{T@'
        'i;JUWJ8c)Q+pDA1=k3wgC#TDc>&vU7*Ui~=dvq~BTCA>)7PIzzwV2{lx3qn6>=(Hq|M9P`o7>yJeG11{7aLVHZ|-M$aelR0p1fXM+<ehDuTOB`?ERM)=d1e{'
        'H?D>oTg;l(;^KVcf|t$JRXf8AtL1fjf5BImXYHyznO`hVuG+J9x@u=9tM<!xkNdox{&M|k3U@uS$FG_%{rYEbF12xM?Q(gsymJ1!Blg{6c|+E#ll#-UAMxIS'
        'XN&V+;-CvWmGwa?cYT=m2Tkzz@~e}tPi7adn#K9%@tY@omx+825<`+A(3#KRxjXOV3lISh`veai)VW^Woa%)JDC4`!uP)BoWph4twxRYXA#IR<dNBhLU*Yew'
        'lN}$$#wp%84A17I{nhmXCvI{16MV1N>vPSUv#YzK+AlBHkMjPaYqnS}n#oz~kA*j8i$e^~+h*z8z~tWCIM2?Oxb>;i>;C1__8i~*?Clq?F8rjon*G=BbIk#7'
        ';)X45Sk2$JJ7sYzZjFo4>Z{B4Mjo#ocDpyHed~Phe2I7N<2{bqkmB~VU7mdOfGuJ+Zx&}@l=YXpQzvh|d%bMm7Q^fFtLw|li{%Y>+`s;+U44GxFCE`A{>eRs'
        'u1*@Lpj#Q+RBd;Hh}Tzs`zNkdZ*FOm=N~A48^?X@OS@Y5*n68Fe+4mfTE3+l*Q)egfj&NME;r7z$r!g{i3`C>Yzpz>93(oq`n=(!PPH7H$$aibP-)V@Qa2?@'
        'Da{ODu$jYR=XTacZQ`8EG$fmrW}2*}CfIyBpUkJnn-YG1TAecR@s#ppo(*pGv~6eJkRIpFBuxaKRGCjFjZNWfH$|rtp;<$*6qyu>llJbkFgVbQ8)u$K$@A$<'
        'Ri?SsHm(;FPg<p5tu-N~)MRY~=V%k1hXz<|l4jJ-XR|b!3*Vi2*}h)1f3<PuK%RY?G#bUGI+@HuGjHR(ZB%fU#FH?$nMeukG)$FBBa_)I&zWr2%yd?c?*(+$'
        '-k<kgD!==$zxm<cfB(OK`2F|)^4Bk4{_sEl^uxdY{rCU)pWpu5-@bhL?SKFF+u!`d_rLkO?|%0mFJJyVMB$e&FPqDD`SN8*CpTnxarxCgN$`YQ+F-SNTXB1P'
        'Q_#%PJhXWl=Iun8WnL!j3_ND63f2+uRLF+s--I?aahlpT`=nN5_?LUQy*o^BW6su6eS3E;n2l^Y15bu2Zp<dRwOO1rxDWT|+8pLnD^#XFp@<5nb}FsS1=LJ&'
        'qQ~zj$Y$1DuHNF%`83Zx2ycXk!eI)b$q9~PGbL)%JWug`XK_{v9#MgdpoOO1=U{j^xc=mxL!lTKui9I@v3ZGok@$Fh{<Foa1#|-R=lRT4kLW!BS$)22oAs-A'
        '_U9Z@b8(4JF1}tr_7hnC2CDQc*t?VV%XWHwtKc>P!2J5`%n{lR&S_2^sJQ(3x7mEkpT4EUZVr9%#TCx?0rPibKt6~|+Oy^ouWo#+@PZ_P;_LA-ky5%V1wKB#'
        'hW=e_GRxJbkFn{3ya6}Ie*)06e6=`VT>01j+2TuF?6X^&_|vsLJ^Aw%py<{0t-{~L`Y<`G>#H?h+Mw(kg}0{PdocUfu)hz??wq6d$#DDD!$8{Y!4HCJx5s`6'
        'uysI?ZMbPGdfI}aK7^#+^&>w9?P|W=kAuLw2ipY&ANKV=2n#<74nKIWAH#vSZ+F4PH{$hC(0F^mR_M5K%)0>c_N|Y=$TwGiESP+s68E0i`|j7xQ$L4d`ut*b'
        'ulT<I!*9R)=ihz$8MM-;w+srQTf71|4T09m@5SlY#~+IZ+$hyMK6uq!UV3l<s&g@4+$n@Lmi+OL@aO*kibk0z'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-mEseLT|%9LHTkST}5W-71zOo0F#%cXQ@>L#q9x<EA(j*2K!aqD6MZJX@HDk!DyaFAvFbwbc$Q$JC^GEEcscUdb$Z+{1Nscdys|^L~9k-|y%9`NH!yZQ=;0'
        'NE<X~5>CZMo{n&EaI_=+LXOwUsC-Te_B8U9>S#RQ{KQH6I1yo7l<m2ZjL-#?Nj=tczrFZamT|LxSL|}s@C|r5uS!fNhu`O^5-3Z`9@$*hNQcx;Y+l+!w}Zz|'
        'O2Y;Gl;rU6qs>z31b=;PUGGreGsTAm7Qu|$#yu;cH8tVlxZJshxI1^?+==1By2R0OisWDzuW&pnb{XKg<w35PBrFe5646sL_1BXhTDwtF(5t=L5`Vlo`yg%W'
        'QXI=jhMW~5#DKLQrFg-mmzTU>KFRy~%L76-KqrVD#(@{_?BC<!I=HVIxGTraxzC21>k`MtFG}J=!Zf<eDp{2nE=UbX9IzoS<lWM353S&O;kag-(Y7Pw?C!xP'
        'ZM5wxG`qXF*${0ze~;bWGJ+kADv$Gim-x}S>wVHR_C-{u%LdlzzJdW!8(BCxFD`f~8YKHfm{Kj3ZH*5gYPskEMANEtwM!NWK8pn~PvJTR&J#e?tt<Z%R3kMh'
        'M6+XUXb|orAgpO8U8EL+yCPHyxKKb)Us?$fQH?aDRq%Ag9*w86QRbdQy{)ufAeU)&sUIs?Lc!RO`@(2PBh^F|J#(m5YOC^Jtm3%mq~2b%eo8J=?_8T0jPMbJ'
        't>wK<(!eeltK%2!yQF*6nIo7y>OZbTJSG%`sq<EnL{x|-a+N&ouB@gW)}kF#SFM2mo7rj#mQz2wa?NgK_p~&F8mhDrQcb1aUsWjFpufU$jB7Xb&qicBIaJNF'
        'jrxU;p}C!lxz}Fm{VtS11G)k;4zO(lSvr8}k8h?BAW@bllvbMY39{}T2HlECqs&OFzp?6&-PL++-V@%M0``quMQrqqT#vIr=(|F0Lo=&=ED#3IasPt1ZXVEO'
        '-V65uMllASe<Lm74;;JAEZ~mLQu@PrL!xdAE{p8tA8Zm!PnTafzf$f61gGr4L&6WyU#r-AY%nH7!<IikMNR~#AVOgmVj47l-YorLS}$a~Y1T~1_Wq2N-J#~u'
        ';KWh5jlRyeKJ!KoO`eAN+`=xJ0|=8X7%0(1cBB@~I|(;v&rzU(w-8xo?Eu22IIt#|(UI%b)Zo|5AewIJtu~R>@{d7heJKJ2G+#jj8orU4)#<t)m$N-Y4YS^9'
        'mB1v*z_*Tn3VIVev<pJqCOcO*;L>M^W1kJ)9}h*C$(ri$t~afg_wS`EW`Ppc53Bf^i;NMvm!_dCQ1531KOKtpqv#{sFOzx~^>Y0v5M*$X!Y&A5Ii$j*IS0Aj'
        '1!^ucT#5<G?*?NwaO(M`P?G;Smi}U~;&>2o_fSb-%@v8Cv%zA?Rtyw@kZtDRfj-v&c0Hqm;dKBxkL0deaK#&M22etfjMA-Rcw<_Zp~xc=Nw(E4;6yvgvz`Ry'
        'w1XIBieaY#LSL-NBkslwt{5LiDtt|!p3-sWWK0L;+y(6|SIj!$kCCkEVk&Y=>o>?aWh|^W1xdEop5yQzfF$Jv479;sri!W&NGf{;^caE?w9O`vk_CI~z*Wr{'
        '6CJrFoj(1-C8kFnvc*w*-!*;@Xt6@E6NNu%<H$_geb`lB=UyO%3G1voh=G=7RV%S+PN;x3Kz`+fe<4`H1X64UqG=t>G-nk5F{qtcG}`Y`1+((kneCUOQTQ0z'
        '2r~_h;y=lMggTRY-J=>79-}+kk9U^jv%l=&v`<%4Jr>$g(dU^k1j>>b4*pbg;MRwu^&`yAOGV)^kEmG7lIry9miNV=tMvRbKJ;3b*iRSik8L|5zfuopfUYtE'
        'Q=;Xq^~=mO42qP{=)s2V``&YaNOP%lJWpJbhVoZd<(>9gT3Q;7wif0CIMH{XmeyZm)$P&'
    ),
    'solutions/I005/005_medium_medium_02.json': (
        'c-q}vNsnaNRo)}{Ka_G^T|UD-!)1pA3rn`J5If3B#qgp!?5xam4n=ocUH}^`0YdWDLVy=+kPvGN@n`VxGdL%5imK|2$cT(LWmR`6GvdX2FV4H?-0wT%&%X0V'
        'uU;KpUQMp9FOUBC)zP2-@GrmjgFpHH(d*UgXVV`yv#aHYCf?#V=2ob}-Jf!M%*FEE@^o@?d^u}QCl|}JJdectH*Zhgy}M}MO|F{xM+cDUCzm+>Fgdy2bfFLN'
        '*~#>z$&ddmUy0Ygil6`L=I2+hzJND37yaxPeC&<Ke}UaUvd2~SxIXT6$2UL!==Qav59@M!?Cc%<{K;*7bNue&?E3uj(Wi<d|M@xJrFB6J`vOnXyS^UI&R==w'
        'Z_vupdDh(>>>)s>kNHU_g)u7m?u+e<PVe=3&$ffhwJ(k@pdER1tFSM2`~0GPgV@fKf-!xer=i|mAN(`*p^Hx(&?<a!NP^PA*WKfbKz}fD_nYeC+D{hlC$#F0'
        'cz+AK`q|wNaoG9f>Z-XoU4MIZzSjf#?ctXny<Wfdi?iuux;$B4eI2(S(f~j!K#1VVZbd7vAAj$(n4MjpUd2c5PyF-OJBS8e_xan$qJgK1hKd?{RWwD0QgyRn'
        'NDd$xJj_?z_qQjn8nIGq^`cBr$m>SYQ0;Ni;9-t@vSgHy$XL~=Z~@#X8HSc6g9BPKHKYMp1V|AJZeBCRM`&pFlMGd43sYlKEPlRq<34I<iqK$0gKaMw4I^V<'
        'K%&mL#m=xmr;@=w)hSfTEp{ent+{L4M$riND47Gv_vw(vSW1c2P*I3bw^*7HYSW&G2Ar(0ay14w*@9>ajd0EEsZGVSSV}}fqpad)8%%5iT{PIjzD?E8m}{&V'
        's34oQ31#&A_LB`wiM?3dg*ZrpgKkzQ0v`+v#<oQR<m9nlP{0bomfZ<Uk1)7vOH&x6RIY_Eu+3({#O^g1$zc14CjAh?Ovq?Kp*ABL8oejt>DpAn`qnTo5{rgl'
        '3)|jLFgQZyl$_FIa}qIv0+lvz+eHVuWLns@k%5CEkj7uLSUVdfqcRE)&0#=rky@+<3f2<pRJQEed~nI&P_>C_4TVZJX%xCtwm2eMVB6U7d$5C>yavpJTAc{O'
        '4qFRea_o1X-di$mf%OW<iqSAOYOMzla2)&qNCZmFO*_aFx@;B<kI)A1xoCoDTPb1zfU6SN7AHB3-VyQiHRB0pf>}DDB5&abWgOwSgP7n%zQGDeIrIuQ$5jxt'
        '$8Ec73v5~u3wTjNL&D8=hJExF_~|IPs#K9$31Z<0ZPuo0BXrR0i-M6^i-DSX?%H)T*s~r1P1l?fiHm?&XHV3(dCllx=s^b<SW4EbC<o~_6yI!SMxjfG5e%VM'
        '<Qn{`NLb)4ylJSRxHe)37<7^<moUDb3#bJn(}wn7`$h&lP;d<ag_#Kmym`&Y=p+94bT6<tvna%-1nhP5l94ic|M=6X0ZM36CE*%ksUVv(^?dY>tEWqb)7z;K'
        'oT+$h*<0)k9s<pb1OWq73EBjqQLGUE;b09-$0iul2^{|fdn$~ve{bHKq-Av)P#`Y!sZ<C;=`~mrnrsQ*(qIT>2R4`(MJ*UYsi-U+lY`DPKX=FyA*W!HY>1#+'
        'a;{nk_#Y-bfGsQ;K+~X-ny@CYjr&Lv?Du9-PnQf43DklTR#+IRYtgj7rSB~oRHAg~p|JpQ9nhk|UL{jv!ww9r$gwYp%VrZyWiX;?AJL#tR`4K@S2x~_Xv9Vz'
        'Z+f~7R?k?Iv5QLKx-E}<FjX1tW4$mkK`hgqSA+|0D{>lr2F(soZ&m!oK`hNeo0L2DkPkSn&6(I4I2f#WEFT-L!xK9X`6I=qlq$tFId|7Fe;jJ!D==h0n_0=I'
        'TH(@fA~_Bxv>p3(7~iTEpbwyuc91TO9iy1NfiSBGxQ7*Hw!3y{ZMq^l&s^MBpEQeBN)@bBOn3`<s-5anzZ?N-?A+uardWeMSqn~2>>AP?C|ggR3z=c90s5Hw'
        '^+vRBX?F0_1TSEx!j6<RE8c>o!PmoCLOV!?U{&T+N(Id1=>cVUVz1TyKvY2j*LW<LVpOD8(F_Uh5lBX!!rm0~P^~R+4@RHKxI?%ygae+<5FFCja2rS%$Cwx#'
        'T+*y^W%XD=>RW0m>nO6X4wSGLf4s(u3010KFr>UR?A3(@%2qAd6J$l@meP!I)bkvORvJUetUWK}L87SND%>IEGAaq>-c+p;haGOCO%J{vkke*|?irOt!vuS_'
        'FDhF^Q%0CfzPAMyMoG?8ifEwW+Cu&nj<I`2R{M*frX!+KaBdk(^uL2nY06}z35Ubhl+Ec^<Rgr)?9I0eY9-ZBD31TDckJ22p*Fn&6%aQN#MriJTeOl!A4Axs'
        'wNow`tYU#{wpI?79`igqFT+h3V-$AAsE}>zEYfE#P3NLXY7n&2Lq@bMj?1I(gs_7))$Gwj*>;85c#9uGdi3jc9;>vh7z{&9Atm4Dps6GDlJA`rQG#KYpxmNr'
        'TXGqF6d~Nh$VEIBO-0X&e+*F5Mn_y6V<(#I>y#<eVpttft+XDDgRv0Gl?6t1D8gZEctDcDek%~9N|yCd*qN|6+e+F;pBTJLERG7+?1>A>nXH3|Q|Cr^-%VRI'
        'Q_|9TRe~mLiTb0DB2IZA-c+))G;2^MQa7Oiac%6E9GI(@3N`!KXL>}(&4O{T`!*v=HXU@LjIQ`gNY^`%p^0rt%`&_#j%8cA-f&Wb+pmvH%9MMyLP4mw#oyUy'
        'Fs}28e-orwIR>sFm@U+)4kl;13&|AD4%1X}Z*p!yFhf$N9qdfOvg%B(Vo4R+Ff%>3z}<JrWcLh0ik;io3iYZ>IH2}%;2FLpt+8r?R&L3<8e?(X{yD*3sR~MZ'
        'Y2qjA)!B)I>TPNnP;tpLJt1=GxVh<YlNeWHGRTcXlbn>K*X|iZN)r(QE#N7b*rm{i6xYUnTST}jmM}65VQ0Agy$Q!+f!Q;A5rMN;gxQv`3XRY|v$tr9ItFnf'
        'mS6{2*xq{a!B_$-IZ-dzq**}Vgf-Y}_!bA`Bu7UszM9R0E`&T-M%i_OJ?4lNh#e|;r4&&aP}8fPv0e>U;9giN1c550V-!5x9&+jbWvm=jTPbMw7V1QU@ppF7'
        '!N`Mf2hnCDDa>2=HV!7evjZC}%$T$iIA>M5b(|AC+{D)vr14NB_AJYAC<Ch8ZpB>hP|8ysRcej36Igi5*diS$tHf5a7;~VhGX-^$EW{n`ERpW}AXEumvVb+D'
        'M$Rw1CF3q(|IjA{BdCZL459t7Ka8b3IZRA!OJQVIDdk&y5i*Lf|KWU|6q`11hPSIx$1cwSH-9AvS{Xu7$Tt50ZU)pL0(*@*LC$C|k~!oEsaZTAiqNmqGn?5P'
        'niEhKgL(U28XQS64`jb~gB)Y8tC8(3NCsc`xmWGYofN9tYRpPTD%)>o-?Nx@spZK{TZ?D_Vv!fnqUTT(Xae8WoC={XqQys&UDN?R5ObyU2WPfOESte5On098'
        'nyGq0vNh0N@NUAvx*@P@Gvk?gwW_F$AM2JiQ$|?ig!@ZIFo+Wo6%i`~5=_q_T&dXvAwX~mKB-%LdOV8e5O|;}C(bG4MyqcB?!&EeI#62DE>zp|Z}wqawNmy`'
        'R;*wvUWmGiJ3$y<wGdDlEY$0~YEYSjZddWbS)^Qhtu*Z*Qn!N*Rxl1gle3dcJN4{1N*fI9ENGI`>!l)<!MbO<uX17)ESZ~@`FgA!H+32?aiU;N>QrkO;Go^m'
        'b;xPJgK#~>5qna|1i@Xs{SKb}j_=$B(^ORr<ExCsv40OJW4h<o+ms_kyn+R(tX4YjLo?tcPw|{nnO4SVYZ2~nirTUDe7)>Iqk(8hk+MX&Uv(N%t6<0pX(kSd'
        'YqY{}xl`8z2Qz}3C6%sOyW(47aow(&p21$p0rr_=&sl)rQhKfS$JUwDZvEP;W@$!=Wz#*_8*WW|_C|AOg=$cU5qKo7hz=G_u<gReHGSk6V;N;f+*Ss7VnwsC'
        'zXp<B{!8mNcr4QovXMPeF-5T8m$i%p1$R(^z&W)j^(jXm1gIHFntcbYopSPlWQU%>Gh{Z(a9k^H@>LivXD|kB3f5g|lx}ipC%BRoJ*8;S?m`A*Db462SwusT'
        'INO260@^lrd;G0vc3L#qdwZ2*gpfTn2J7?ee3l4%LFD9<K`kB2D6>V{X*>uLbbB>$FgSNX9uTByL-TOAe7$UlAVq4dpE6w0K*y^FC6G*}c?R*$l3X277`NwS'
        'a<5_@hIrL4jdd)nvID+dvH}5}F~FW+p}{hQ&bd<|RS>KtCn!5x>9`6E2TZuDIC6kt3A!EP;Q?Wqo-1()lp*_Pgtf^~!iy`ad`8VbRAP?3NxZ6~j-;xxi$2qw'
        '8J@L*C$2G<7eFizRqJF$$zubrnNTiuKovbbQ|{~t7Unl7_o^{24pyD8``%YjlXas56K|VbM1zSubpUG8Hxpon%qyX=(MZ@+2gFhtC9H4BK7<ZPz4pF>A!Ur1'
        '7ZDa0qo500qW^~<1UB3`!GLOlL7R{y>~ZZN-M;HN_RqpJIifO=O_mbkD6?tWF~X3^uK{doaYqCir3<T-?pG9`Mu0Vkq&e2AgN@~OE}Hbz1Qg~>-SdK=BLRHf'
        '#4L?PF%-(cWWcPub5w(FS<@5SH)f|jAChQ#o_ocn0;~DkTC{9QgdKkm!d;@d!a1vwix6?_-n~|y4ys{KMO@88&>VfWE!9W{Q(oCYoIBP^5d_bGC8)HaP1q}8'
        'dPbkU>Z(wbOUZIM9tjfeB1M=@IA9I9RH}vW#W_BoQT?wWpX#`p8Qe<sKlWSa^o;4-LA6);_Sp`$=tv+<2cpqcUGAzAYz__9UVT_ND9MBlWz{LTgDTNrAx-BM'
        'ELr`(niEmcK(Gv`yt3zV<-(P-D<cDGC>85~YJ0Hn3;<Jy$_0Zdco%W*o{OM%(I=8jDn|y%0fhX*U06FQ6qg{}UZob1GM4sW9V{9ZN#B*k&P3aC8hI2B;low1'
        '1Z^rgIylry23uX(J#_*uM%kS_J0rM`q?JY|9X-=e4kj4<i5&UGd4r!3LlERpqh#D<Mk7hV>ZDRm)JO=uP;ubFy01E~J0%hqbT;Li&dMVxVCet_2R{fl$!3`x'
        '!Np}HiAG&yr)likIkr6qxNjRSLZhhTK3E?@%0!yXpJszrT%J8wZtu^WEE7EoQ3wV|Y_P3qy6>C@Oqo$*n7wHL<b`+b*`;GdhE_z;R8fUxKvTF|Arrgk6O;^9'
        'a$(P?9QWEXVo;9q>?v0@a7~a(P{8s6I<OoH36~74)GU9}tau+uL!&N=+^ZL@P>`}%uG)ZV5&BLm51dzPU}2=9NiJUis5z9SakVhStG>!Pr_o2^DaS61uw(Jc'
        'nym=Iu-~#L98xw71~Vw41(>t1Q5kH*z3!)0raKtfJVTaN)kj&u(n|CHOo1gR78|&_RvK)01-eGUQaD@fRYlH@8rp00e^6;gK`KiPo)G5OMa^lj;s4HaJ+XrG'
        's@C01NjeZs*9lqA7*Y-uVKo9v#JCJL1FLhFFfnsxGuB`VZbUDj>giCG++lY;8?j`{o_ZZn23F6I235($tgIR&7>}fXWfw(+6t>qm{&5AB;r7YxyscaSni_vm'
        '$u!6A>5Hpg**|TMpo(Va9xV(#hjNECp0OZG>eFg)Fqyn?(d?9(=8if4imYf(U>Q)rvS+Xt6afJ=ha;G_R6^Kq^mhLUi(4&)2`iEpqfurWwSsAs&0UIXHIIK~'
        'KpBnLMw0a|zVc$cszE?3Dqdb(DEAquMzLzLrIDDpfb^TW*M2v`orYi;WyNXD8q1193b6EC#vS_P6g!kifEp!!;r`$qeG%Dux;l$E&~V$zb&iCwG8&h_!kIuq'
        'b)0<~+wn%Yp~U}|SQxhrjX1p9bGSnq(@PGHgh8N$ReiAaV4b&eN5euaTB<siYV-nX+z*vc6G~JA@=?`5d@l9^Qp@pR`O_uX0r{%o6SIu6rBO?1BT}>PX%48V'
        'Vql|GsFsEiW|9%-XwOV=9B}(I?7F@OYw>K&jcP#_6nG?vuM65u>?WDGC$V(6>VT4Ad(XSq><~tQhcWhV;E`nSbwMssNhPo_Q*7dD<ps1)JJb%PX=O;H6t1O<'
        'HY`2&4BLe#R6@wSk=U%9u~(kZ!C01EU`^E|P=!nO3VU(!+-FSp%*-@n3BZ@#+{+7ZVYyQ~_aIPJ0J0uIi^+gO-M!Q9oMaiB6hdrHLA^%_h1)8#M9Wc@32G4P'
        'VEI$${Sm?j*H9&>Nu)^ot>+$8#wP*CcI_mwa4I4VHtW87r*N$(IW0G%a$#)BD09@>>Gx!wZSECn4sC>@FRp6&8Qt7NkvK%7N;RkE4z|Fj`<**e%Zp3N`qRvm'
        'cyY10{j&fNQA_MjAsQU8<ForQVVG@%bDVonC!``H>G{+}Pgu%!8ig5hqhcIM6-yU^gy2pP)RH{s31c0l+q11cVMQ#+wow*^@qjj`zB4|NYRUP^>^a;BWkBlG'
        '^X7!HSp#JZK`0$H+N-a8P*Y)PHN{=D=E%L`g<f1H)-w_tgHvKQ|IeX>)keaex+rwd3|P%p_b4tj5{GaHyAx|jrLNLOEc?{-I(>Rr^$3Z6jdO~nd1%yAwdv-E'
        'yR#piEEiYH(|5-g*C$OJcl2i;nv1Vr-F^Pm<*YfKTrAICT{N?1`JuUdb@gTQ>YL+t7iZV!m#;odPOh6*XNy<MtIJo*d2@QToW-YZCH>|oFLLuRj(&PQxxM|{'
        'XL59Tw)W`m?q_y(dU<tm{9$=^^F{AopT>dn&tG1iUOl|HcD1;%<$Q9rJUd;x;Q8e8vYE#VR~OgK!v)`;pEOs^@#5^___8@^W>?Mp_^SEp)8oEuW<ObdI>mnX'
        '>ifx8dHs{SOO-b{I<pc~Pggx@^Tqv$=cDH0;_Tuw*WbPP?;q5ipf8UfE)-{g&kj6Up8g~bI*aFYbI?O;*N20q@$bdg$KM>!&)!d#rym`^cG6FmRh10afd<?m'
        'qx<N~(b@FJA(nXj$FU4TUe{NvQ}G*fdl(sYbai&pTue@9xsb5=0%Yxh%+BT^*7x!6$?={KXYCZ992QUOxcTYzGEUsY<&WcgeOR4qF*&)sKdSlaeD!c2F1lJM'
        '7t6`?q{+v^_@IrU7^ltTB3^ZUusXSl=NED7vy|7v%kP@g_~s`czj%3;C%rXxKmU9k^>`CE%i?CK<@=T4V+EX~VqJZG-rQ*D<<oBW=CmK3?~^a_$$fmbV%GG!'
        'dDmPVKYGBYinnGH7L(;kER@xkyEiZ&y?cGpe5{7or<d2~=Vuo;tK;GI_s!LpXZh06!@@s)kkIAvB#hFnj;$NJdqs@buk!Yf)6U-9()yZzqW-NN_t=+Cv+&q^'
        '>mPp~YIbw2PyVdk{mRy^={MZ{xw)aEca!tA3#_l0TYZf?hz(_3yO*aSyW`6*CnTEUoX@M#oMK}qff+6qO*5U&puySHz0|qS78LAaHdUhOe7<NL7FOrA!ReIe'
        'SdZ3K|KYScBdl>gpDyCgjb}|W=b}&+lc`LDtYBTtrW2cawMo_4lyN@6QY%j@muYi<+Sr@IV6L5c%GDRMxhl`R(WYd+rcN70u*N1JA`{mJvi@zV3z(SdROZ+$'
        '=5v`YnC{Pf(R^4of4z2QK#n_@PPDMibUK~GWYLsGGf|GS2u<Ug&zUPUGngsX35P&@L1^>IT;~s>Nc;G3-UoI4-GBe>AO7Rl|M#0;|NdY9=Iz@*{O>>i;ott@'
        '_y6=?zy0^Wd;9jc|MSb={^B2h|BJu>-LL-h?b{zhVS4-ad~)7gynPFDd?SW8=U*RE1kbpowWap3iQL}aEM#V~fW~LAXma83qE4GRQZZ7UfbqP^xz_RgC(yv8'
        '%%o{N6O%1Ci5=kf?%~7DKDSc$+q-LGv7yc8u_j>_H)d0BY+k05xR2@zxxi;uvCh&VlihKf88^1zkfxNW9(`gtC-ceq)kiCIG4n-MM;XRLA(+`LFo=RrW{8a}'
        'd=}q#UgovNBg(oDtvHj_?B?kru0MTPp<ywX@0(j7vVMs}iTG%B{*&eVW!Qu;tf%wUR-zBc<m$_dX0m$q9vPm7)|{QkCzs!>9{X`Xf=SreuVW)TZoX<}*SD5$'
        '9T_aHPfild-2kA;yF@UlfB9|JpYnG<GGaG}zWMQGobOxq#habwTLDXRGC7Y|*S;0JL6)E}EBjf)uHXBSj^15|VP38;mdkZ=vd&%ZP|wky1{%6}zdT)D=GXqg'
        '@~gPm_ii`K@2@u6<G*MEExo_K-3iudLF`3W*Ox0GwI<m+gSV33XNdfE$NwC$-LtCC#c=!9)6m=P!B4_)x5s`PlG}n!HUX-QuxbOi`ZkF5DFJ;9^9}iSA4iAx'
        '4|W?yeA?IhR=oHqYW&uFeGDMpzP$}c-l^B4X!7=ejhJ%nm`{=A?OTuF%e$-ZiZVZ!!~;cp9Jk#)|I;v0U!Gk(n84rv=9j<wmtTGNdjRs?+oc-nw|pP?6#!Re'
        '@Xfn#jvjL%+?dz<74d#@ex4qMFrv%F^4>J8@a1>@DE|9@v1BFO'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-lphdpHvcAIBXXnW-p4k>*maxka2b5p6Ensj=1==91iU&C6VOI7FMvE7oBp*R7G;^x}|9%nrH79L~sMxvadLF^6@qvwEMN_n*)6e81n%^ZV-uCISF;eG4Iy'
        'qR8mrFyDJv6BARTkoytg66v#?TqWqqzJ>b=8$D~L<m!*zj5>KglN0u7K_>E=3-exiRny?@XAgM~Mo{pvq_GapN@iZee0Tiz(Cjqc8iMBw7e-!TvG@es0b_eD'
        'Gc&Fs1;4*rDp%_5X$(Fi+T%~n%83s0zzwDK#$yMV7yfmN9^laA+Nrkxs9neGh5k)%>2KzuFE6s=YfJjsI@hP^G0g5*aA=%oA~<y8Y2T?Q^@6{r3g)6CtqKaZ'
        'KAJ(61Tnuoe_A>!K~i9yD))O}Wsm$35tz;9w<a&sPFIboCsRt<f&VtDf35S2&#?)tw2%)yxb&Hh;!Q6^)#ga2uFzYU&7aV-Ty}D;TGW4&YfJd=+jE-@>Zj-y'
        'D4GzR*xwu&E<78AmEPGI>+TeB8Kul(&f$9xAGXR|-aP8llUtNB+o%;=_O4OOq8!_(^;fxUY#%Cykvo$!@8fXK@%i}u8&(g_xNQ`+`>mDu-5&0ATPO6y0liIy'
        'SKk=GY;-^Cw343Z=@ce+wH^UtP4}<zE>mrEllukI-dn<4Gu@Q_U1{dVNm1FZ8n+bG?Y~#B7}p`t`BGJVt?)w*2UUBRVZ7^sq4&Om-2RsVlZ|)XGyJVv_dtn@'
        '1>uQ&V?y`R4FGX7!c+tm?%;&t+`p^L<oNFq7dM1lM(?YX19>`4!dl74?Yo5Yuc?v(^iOc9RsLsAAwEwSF^KQmvs|(%3=ep+2{skMg?Tt(1OeYSgy*_pT|`uY'
        '!~gN!_aIRgp92yN_lw0b+&-sJlr8**wdx}AA^(H+Kilxj)~uh}HqX?&9&U+5NZk#9BGX83Rx3`_;sC1^O6OPbnIVlpXgdw?Vg;W?Zj4sA21lETB75ah+kh4N'
        'wVqN4#otSIZYsp4X0p=jIx@+PYO`7)y+&kpG0+HPM#&4Gn%>dOv}&2lmOTK;HW{k++T8bU3hQ6tTu=>+y8?2#^($uH9{wwL<SJEjt__ewh+NS$*Y7PMj?(~f'
        'Mt1h9?c9wr`mrT#6QH;7rmb>PhwL&u=-Tad$&c^3VU4(g)SEF&R_Z6N%*$+P_f;4uOIH8MM-^FWob+NIIz;s4KjNw0MW2=%e(=XpW+b{Ru@`j*0{Y~;Y)=Q@'
        'wFSvmMC;ASHxqY4W(aFpc8<u$*EG)QV=4~2Me{XJTtXN*r&iEh2zG8r7_?kp|7FFv;?m;3&P`M_83Lma?#dY*w8z&|yJ)DVAjj+wsDXC3|G<u13@jiB<Xq{&'
        'pHQJA+*LE?Xlprkk;oy6Z4^@5q5M*f^2>7rxr6Jv=?($$povOgB5U#X4W_-+W@W-#AjmNw4Wv?a!49bCTC9<AtlArLOC1^lYPQW`4K&;4ArCv1JAR3UNR(4p'
        'icWEaI-p?if?kzVz!T7770mRnG|B)(PvA6?B(g0-DmiN)^i?VHdL)wTKq0y9IDj<h$|G{z#yVtF^Xn#pNQ3C$KIf6$cvco^&?A`TTn8yi_pDwc!5UbDmCmaq'
        'kItea4Cgyd=8q_-`g9yl!zMuGt*g6XPDu5wBX7zv`V7i(Bhu1@?k{ZS+G#c=He5=KXLsyhvCc5hs<&uvQSyyR`xDFMkG=MiW(Y1tuwJBvOQr9}QHm{trDi>w'
        'RWwKlM!LLXI;G}TA1Q_nu&jxCi1W}Em&yQrf2!)3m7)%m8}-~1_`xM`)I9H!_f(<bG3$Ua^8{)`lB;^)XZ;_60v9aQK;ArA(NZ1+w>dr{3hO;ZGXN_B$SBhf'
        '!~T(NimSz=&w>Rm%3oo&4I7U+4A%;>`k8v%+$)={3Z2XdQh`pon~zlHi^0gB(mk+T)*>>}bk1&NRmH<D5UKIb6HMQppC1*ArAP6o3CMX~g(Ae5x2Tjx<@w#6'
        '$Rdxr6~HEAe96xsKVVKPXOY91QK>aNyNfwByjn7BD#l<`_6|Jock?EyS*VKpq|_I5{$M<QvBYa~mAuZJ4#HKn)1;cHTWAX6;yYsCH$5@RyDYRl5?&da@FDYC'
        '=@8{v7HXB}AwE*MOI93XD|1@KFaEy?CH9Nj&3mb4_f&i*nI9+!3u_`nGI-Jq4}r2{sBo<?t4V6UMM>~WuRXQw#ZR~yLNVs;xP^5bT^3`y6}K&K*-40aUml)N'
        'J(E#~Hj4E%Y>KcDz?HlH7`HsyCEOg^;p`uhkPwLuNm$NF%y(arkoX7R9)pV'
    ),
    'solutions/I006/006_medium_medium_03.json': (
        'c-rlK%Wh=Za@|~j{-IFgR^J`(2+s`Ig9}KoV0h*hh$NY;=2dmEM6%l5_d)|(6AQ2n1DXnkZ4EpzV0bJT{u$rLXE-8R5B7`6!^*SIKH1gPRdp(vJj{&TJNAl*'
        '6)S%8$A9$f+4Gy*&F!0;=l|r{^MCQ@|LT{2_D}!x`DeSwuTFopJ-fa9dYfOO&p}j--hSo!^2Oz=&C8RUv+b+R_2pH4x3t#ozPx$y;(GgHbGtqN&J#HNdpAD$'
        'dh_zl4{!f<e#hqY<+i@*H}yz9_Dx>@>$~e`&;F!+e)ppu{s;WT^>?21xLYmq4|vqGo^a#5zPtR3w+}u4`o4ML5jN~_{k@m?>ysDPS8rb5+<&EyvKCBTAMjDD'
        'YlQ3R+W-z_uvuRA6Sl<|=3DH;{dE25`qTBN>rdC8u0LIWy8d+i>H5?4r|VDGpRPY$f4cs3{ptGC^{4B{=ilFza(*NY|C@Ig`Lx%Y+uQB+tNUNx-S4wu|MlS?'
        'fAQJ<H*$S-x;edkd3pP7zM1xUYYm%<gBdmi2z0&w{P#t%v#U3+Zu48--}tXTn_#H+*<=3&pFQpSo_d$Z8wwSOM8I4bP=y}06U}U>C%@sRKJ(Fr0x@lD%)&rI'
        'jUP0WcePW8e?8Jp;0TP(DR-WR+k-}mHjbI#(O-ju?7Id=P1uOpL*1Ip;Gkfj74%e34vNquHynDpayC2iefLEF#2}~+=s=#X3Lmr*wqx^8k6usg0ErD6N#h24'
        '%tUc;Gr?zzB8bQPCpR(zMAL*&i1DDMc+lkpGaq*iJX%w>M&t(YFenIF1<agq&qpsOO9ajsAWT~D;6Xc)9>7kpLiE%y(EtcxdUF;fe;5-WtpYyHvF#|4lSY8M'
        'dLDTXgD15W?z;n_CvK`9Kq$@;{_u)gznz}Ap2!0|<GOHi-vcora24PQW^hly&<xU(Yr6E@gAW_39UB^d{JwLx(7;eul>|`_qbD2&X7=89;FiG(qNviI)g-a{'
        '82G8DU2q_R3tOIdCJ#p~;a$Br3}mOu^@`<63Wl&fs6g7xyKau8?_tn*hAryM6q4ax9(j5U+3`7|U<=D=MF2Az29<}=6SpISnU7yk0SKy^KwMhmhod{Tnf*BQ'
        '_FWV9U2sOiiJ@4VTl}nQQja&2fD?lyCaAo@9ygA9WU%1z-ia)OVDmih5|rDXZ3nT!TFYV96GCL*g1PnB)Y=|9wXR@%Ao$cWSTSiKO;nmYJe;JX)knckJ?%8O'
        '00DB-reY5#eMtu0ceCfl3uUTf8VE@&q140hDF&q$bU;t(zL_=6)wod9!|+K~j|-k^rzR23B9IO$w8fq(!U~g5hv61P)i#5~t0ZjkFn(h18V18a+^4E*vYDx('
        'wW<s+O2HVnh|o9@Ik#dMu#&btRrA&R@h6^lOe~(DJZ;n*WKY-vhlpEXq-bvnIn#4Zc`*xAJob?ekIa!jK0A&C;Tg41{!O;WO3DX!P;d~p4)ZT4$fJ(SPbDtM'
        'Xt>Rv&s^uu%Z;arHZemOPnQn8BjJU)P>;{7XvTHv#9QT8!uN19y=w+)q>Mp^D-E;}Yas5StKc}?@!o-O!to+QQ(;X^FU11^s1E%5$Ga!AT2b{sh3US1xBjyE'
        '(@D`qd`k302@(`!j?4<IpVpIG4I%NRs8tqf&w9djtfx6L<V4sKVWzQiQSrV^9oPy(yaVxA6BQ(MY5@wN`zoDn^^wa{Q+2`-38I36F_<34<7lg=k3ZE;Y$QxU'
        'p60?37zsgj0P>HwQ~n3&7|zs;sJES9_Aur!`>sJ^%nXOk*)Ze0u+FI!SV@FeE<8O`D0wcc_OO{`7)D+HHlV7WOZq3sZD;$4tX)%@BQ2-2k|%hI+<zeKtRtl~'
        'VIa;*1Y5$WYCNw!XuT<#z1z*7jL6-ETII+sOmq%v4-DHcH6akbQ!o%WMZtakNsbJUPmp<N0<tT0T2Z8BSqjv+2?I56nr@t<8WZ;9RfuOUB#hh72`CVh{u?V@'
        '5D!;`^~n0ACh*5eG^#~7*OKr)rkKuLz#G_&X9!Gcp%Tq<+u1;EiX)+d<|swZL=&hqIm`~n7fv`m)lMa5WD&{^>7w?8cXVX!cN6@RAY-Uz<O1Lg9>xW<WIyM^'
        'og0klm53DyBab|lRdS$U_DVwa;9*!3;_6p~aRE6j3N%Y@EyFu-O3Z1r$B|Q4#!82^HYKr=4qS*zFe|E#w-RbkcMs)(iO4y(U3KOMESjksH^NJ(2@xg!6p5l7'
        'V0Nept84~pthwDl$WSp@fM!4O*14dVEQ1%IJogOuu{067+G!}(uceI=j|Vo2ieOe5yUdTEn&ggykO=0mJp5*lU0{t8Pz`b|p(fC*$R#c2ogMjFN>iZKS!UG&'
        'D=NCD9mt0%C3FW+iaTOYVuGfnB(ln!!Tjr~z<35PLg~<hVJN}q4s7$s+o`ntoW#JHQBdYL6pTc@pRn;D9l5cxilgo!i_wv_2~UuFKyFkWctWUxdvq~CSJ9O)'
        '&w_HT)(wwl8a79pFbu1fHG$hh>7dvYO9)vk;t1M0XOU{B1mhLw<!Y)Rrp?j50qbv9Y#IEbRexF4I`e{$L6Bw^;hwaOlOhNhdJo|q_-vpsdBV=~uxJq`!05WC'
        'uM<~@$q(hCq&abv)TlQ{qeWd5jGJ7^kcCXWMG;ssfLZ6*jUL)PxtJ6L*&2xKY0;0agfSS&MOA}Ykye0el2UYDPHSl}Yu3_}2S>)jjAStoj~wRb=}+-bWC;o~'
        '#uLscMu%0#fJI{$WVEK$FC6*X_l<YM6*f*C2$N&^rVNG66P7ohC26p52IVk2&q9=u#k4ww_fYQFNUb|iV?t@QOH|LI0Pc%jboIdC$tNC3E+Z)A9!FB*fe`sn'
        '$vSM(kjhAquDsc@9gE|tM7CgP!0I&+ullHtj#+o0)`Z-8&5D1R+b?hrQ&SdPPp~Z1M2bq18}3GM2pwO`;(=xf@5B!omC~WRTlb#oh06<5x)ZcI6lyFN30Uu$'
        'fv}c5xqI<dsuLDD_ARIA+U+uu=mQW#bqP0diHJQ8YE*_#hjM}gq19khjw(`huP3Y}c0uGF99K5Y#l?GqVOV`>_#+B0oZ$<lKd<3jd)gD0<o+&v;xTCrRun=|'
        'FQL{&3smC{2m-R2a;{M0ri@1F?;J@Es>O~11;XK&fu7GEyTCg8g%!zn>Z5t=rL8*8gol-gtuzNTh^V|l?mYF`0XeLbxROVlntR%*M&&y9X4b7_TxTN?&`5*{'
        'x&OqvCx2IipSXzR#c6f$l4u=>F*cH&zz_&jD^p(bJ-8^#U|c-|z&z~|VoEx5K~h*W5*~M6CzunPa7o-#+gEgn)#In9<4hvXu#Py7z2b}wB!AdJr)5GMOoAco'
        '8RU`d!I?Nrt+TgodkKz0?l?q*j9>_tEhRwbuT3$OHmp|t3|ul6M&yBtog+CYK~}DWW*Ul|d5#gV;|fAeaZs8_Gf@=O*v__6S(*;46(ut_2NRKfl?3o%4!qu@'
        'a$%QzDuwM<^7gPwT|bz;6|aS3^>#u{JufbK=RDoQ0wa^oyMzN70!L`%dcsw544{LaW+WKkbWXYXifyoHf_z+Y40JB=1eIKAx@R@@&5sY2_*Doi<xvzefF_G-'
        '84Ns8nAph`EX>#yN1ANffe<xC{;*ktnjR>OOg^lgW(lXKv~L7UREtZZgPK)6kXqeP4T})yQR@k-sakZ{guyIS&nfX;lwh55^|~}+UX+P3u3Vk8B8y>(w|k-l'
        'n?GRytE}Kj18V}9zP$8A_7HoP9DK7dvqzkmEZw*>f_W?|A~NtS?=+E<DpYfs(jElGgHka%FniRiIUl5E0yN%JaiOjaupRvWlu|+-cHyqAx#y9mN0%`;P^psz'
        'S_Z={(I({{gn`J>^OHFzAWcNBW*`l18ND<b2$2s}NkG~S^Dd47mvGjwl_^-ZbneZg1}ru$1;n3MoA8tX&rFG;CZ1dDoy-NRpsc_gsTJ@%?lK;Bf+pw#OFk^i'
        'fg;M|jsWuDOJENB)WvMj+If%0P9$tty6yGbgI1Y@nm?-v)t+yV;R_TxkJ(w|LycCNQ0#16`eFi{PCXoFD0VJO#5_<ajN~e$VNDB1?a7kEDsn3@M?*EzPSy_!'
        'mDfOkpB2=clqAm(7}HLoEi#C)BXH!iU?`HPS(J$j5|PiNWD7@-ByS8A1?NhV(*0eyj5n@!Pbs!%2uvtav&{Cy!lTm2dn7fX6p>44rS#aa_sE2{5^XU^{{*#='
        '^1!PWPaLRyV<i8SfIN2`Q**GuwkN0QGw-{BXP9Y-F?y~mPB676r#a3@m+r+W$#^ADBE!2t_ho5NBl~f0iduPch;-xJxrn!LGsmP{U5$a&+;q99U>4fSP#QE('
        'orwqKoC=SZcJw}49jt<XI13F*i=UahFCoHiZs(!^3VK6`Nku$$_nj(+N#oA@uD3ePN2rlAN-O4J3EYpHfLgX22sk7R5|FnH?tD-ChOMye{6HK7@ERHDx#NQN'
        'iv8-KxBz-=yOIsjngoj`>~;hsgPBTG)q9>Xo~JvXhukyNl+GsyE&>TNE&r@3r#MhvWvIS$CQ<VsuIZhDFp$hj8woy<XUHN>jyqZMfzrN1aSsuyg__z<G0TPV'
        '=(_U{R1p?~sPXVSTB{-r>z@`Uvy!(`II3B>7A^xVsG-P*+9)@iH|5ak${UDn-$o*{a`P}jBoQv!%Cf>@<LZqz3jk~`8QyWCPUx(BxE3k$rfM8fuAH&N4_8^i'
        '>(GaXiJcOZE3#BjOuQ00D|A2dqB`*+xb!h7mZg!8t5nw%nk39Ls9|OvcmyZjEOufo@k4Mmvf6;W$`<_&lT9(BV9+3JrH?`Sv+8r1G^8Zm6H9}lw2~h~1IHYt'
        'sdC?fmb=afWFMJz$(a(%HVQ)xG)0PV^*s1wT;-l+`=%g~lNxFj&(m18thCs`6RN`-vkU8P#v+U)EjAP|z!pu4a_@|R85OTGS@%@XFsT!-8C6PC*h-S7cRSF+'
        '%;{-RGt@&dGT2j;MQP+PuDTck811O6!Oa@3q%EO)d5UbOva-t>gzV!V;tF}1hnfz=Oo2s(N_gNBGhnEZ#&SKK_v?t|&avd!g68K(59QY<)Th*<gbb=<u_l}j'
        'E4H%idcvIso7bE-%vf*FST4ZT7d$`W#7qB_fv|;DlUd`H=+*VcQ0c=XN*IF;Ok$sy!8qx<?%@j+L9>A)Vb!XLk3f2K7Oti+<$5AW6eYT^``ic38_eHh)`)7@'
        'l(JJ(Fh?3lDRQXM5<5wZXc-Ha#Mqu*;dLyiIZB?uEw~1Ha|Xs?1En=#DES^Ws(c;QG;d9WFc776enU;7{w5-q(mCRWxeIw%oufGtqSFMS5)mXSAW8@|OI{Ne'
        'ZQD51EG0`&u4y7pXf9(dsF8+nFqUMNDzl001)6YV2i}B@CkP0Tv2X%ShLDwTp`dqVxCkpdMW|||+Cv$WVS4eplcY<K+?X<asrm4_C%b~HU>eM$-lGsDiL6jF'
        'DY<tfye#V;rf^zG6J<J74l4Epczk4#d{W@j!ks+AtC)a`RujhU;(!9>W)8(RNN28#>iUgLX>}q16LbSZgK?9;uy8q{B`}cUA+~hpd&<H~c6Y+E<tfCl8vd%e'
        '`ACCxl_6e-E)LN!4+G)ccgiD;F@urpL{TzFJJH{C=WQ)hV4*t)5da9Vl^R>FEt!FX2uG0mZRCxrIOVyp5^?s{(}b1qF<MOqs-iGL277!I6vSB&lo*i~{jhXw'
        'QRde(7-<(y@lS5rb|jx@CccvC%e`gTfSh+z6RICCGK3jcP7@YptrSrckP>QEr>Cs5{k+3@=V~p{Q#vUlWr{_6f?(KgVQ5lfD}ad#$WV0A)bF_Zti>$=B}NcO'
        '*~io5t_g#Yh~$XgP+^xMujZ+7$zsdOKBNm5_2NhewXo>jJGHQM#uS`c?ukXXy7ielH&w$*C{S&uN5eI#nxxpjE0G=T4xm^X@A`zX3FWaz1C{WGBHU{_^BR1E'
        '>CS<S22wK^>%hy11wH+F0PmAIg7pLPj~GVTl&Z{`MxqAd!;-~j=_{VF@i=j~RX??47!$teiPwDq@stcX1G%b3sP9eH;R;zR2cp|kC^I?+?gpUqK&^OfB*i*}'
        '5^h&1JvQ=vqMGX;V)o<(Rr2<dZoK8HQpJ@>NOzaoMi-7!I;w!UL+Td>I`5`c5^_NSN}>X7P6JhhJJ@ha<(xQon~RB87I>hF%TNmURTIY0n$A^2-*hEvE8W*q'
        'nux)KtJ_7TQD-}?Wn#ikHp?3k8@sddqTN8_${zwtSQ;oOcIt<^XnPq9%UEfc5gv#N8fyl4W-Fl>bRWS1#%4uW!Kis9-MJVGqlPJc!UmK80d{^WY*DV*!1`jA'
        'xT#@v;6?DhS(LmAZqGb+YGzS$IKarL#iDlVo=l&#?`jlf?!ClM(tIV|KnG&xO(Ct2NBZ%WYl$1vDi6F4d6lTCflQviGtk?o>emKMk$0LowWHR7r>g??Mdj+c'
        'cbiQbE|GzY5{jmiij@F^?!w45CZWpa;^@^~y^>U2>+Q&iTZkkc7jsoO20fZt?4(r=W&&j?-F96xRX4DxAJ-VAJn6*9(^AN*Tu@ym0koZdG&)<Q$))pwx0;4('
        'q;gHI=1P#UI1Z%UGgR!t)kj?gg-Bq4BX7OMJ3EQpqs9vpL<=9Nvva7<DGI2xLCp!uMKw<v3O*Z_oiSye5;j)$YCJD#10J@A1D1tRkf5L@aY#ZabJO{^-Z}@C'
        'Bp?8*fr}O7Wu&)~IYA4|m+%(RDsPYw%Jt`!Hki`vqPiP>V<gpuE}fgFmQ9pTs!(})r)sCJ$t7ZO1hrw9hfJ=>4u+wvCZMlU^`XN|O4!X7t}a*zGJ}yuz73_`'
        'ZYC}g&f2P3p9d=C4OJS38k?XsxwBa~=qgF~Ju;h)cU~%dH)>*)nR4jRKGlq@Mx16eoC|8%tU>S6@D$QmhQaEVm>>f^Hs+P&p`dq+hfq2Or55RlHo<)*!Epak'
        'W{}3IW-}3@HdO6pEC`jD+`U>k5@$BXID#N=mLfW1hAf^3UR3X*^i~*yMHR*-Nv<?yhTU{ZR3bjQ#>GQPt~4hlPmG|X`?7UBjGYcdBc9TN?vXGmO;yxZrh%mW'
        'I?(baG`xsgLh*`S&~f1^`p9EA2)O1jLrEZVz_?fw7VS_d!3TGR^iv5A_CZY=v{k<cErSTFGF;=TnfItjV^^{PjFi=cs&*R1E@Pe;3XiTe=uoT-Xc~}*T_PxH'
        '0&5u*)P1}#M3v8l5*7#op{=r%*JDypXu5H48NIlw*wOK!4n_br7IiO@Gyvl<OyZbjVo9ZcX~)LE8t)y)P8|CP5JduFMPT8!F9W=O0r#hiWF){eu3t3>2W56)'
        '&7sCuPZ@!efB+oXi|wPUOd51(c_H(Rg*oFEWAr`l30G*RgH_P2Lg7kBg=SPdZarby;3dHT341y7mY{PeWpbFm17^~YQ=-NRI2(ppTZ`g$_X3qkZoEc`pCFOB'
        'cjk=E-$Hz#Shz^i6%LbBvW``byc_oEineGVh@O9!sx%KIKsuH}vL<Yj5X?1|v7R1*e%36Zuq%OtF*o6XapuD9F5!l`o>;^w_RT&YRTZjB0%}({&o$-BK*#6B'
        ';ZU>{Q^oY*QuR*dk;G|+8dw4jk_d_cG0`|R8z=z<Bl+?4OpZpX(IEF<3^dbwqy>d7OwBY`5;C*!{AwaFkfA13r=k+RH6=(g6rQDLc%-@TPfz`tG<2bsv9L=F'
        'R6g%;I8KT1impNixd9z;+#ZgldlO1#TLEeiPTMznYROvX!rh(Z9_haw^2*v;8uk0n^p12;U>-`vkk)}p!eg;}B)zvvAZjI|h>xz6a46wl#iC-6lz<j13@bmn'
        'u-cKC5mysz31ztPqNx=a85bmWl9C}+Lkgr-(#1N|I?GTB)oEsdt$Wkr!ma5OGMYQwBq$EnY>!?fuL2p&1E54Xw_ZjsK$f6<B~6R{Tg)=VtI<;m9LU^`Ay+pG'
        'GC*h&Y6&zetGRCk&XU43OY7FPn!ju!+*Ea6Ibn^gIyjiXUqSHz#9C8BY2DA?Jv?a|hoDkLFjPc?Skz81FrPI~IuH$VbK<3WP$R3cB`i=4N3VIzEI81L8mjJ6'
        'MHh@3G@RZ%7ue5A6lxN|hseBC4a5zl;XpfYq{+E$H<gkBTX62b7<Xj#!flI0)x|-i+R|Q41`1zbB-J|K&3&u6u!O2ci)uo_$PNljy@>Z!9c~^+$7nsA{%AtY'
        '>K9fivh+%t@%rnuYE6oVqDor>BKlcTq$lk><Qm9~4nTq?N3f!1F;opX6-x-^jQ~4HiNHt<*GUVCLYnO~v@A#mN<?*d<`hHaTGG-rsHH_JD~a;Di}-*Q;h+>U'
        'P@B;4HC7);#0NYKqqtB;Q4G74REN9EXWhv@xJyZEa!BV4@M^FDl4JyvOUV;JiO@<CoBavp)#GA?G6NEw52a`TV<k3?EfPI}I*_RhL^l|U5QPK@q9AdU=e`p-'
        '25c~sR;v=1MtM^XJ~{+-us&G#N@^xL2xozT=um@c-CJS;O$-IpmY&qrd!ost7*8z$IftSIs_N0z6AlH*wG|<Q!=#a+@+xDO9tR#UB#5d3RNP#ZkAR3cOV$8e'
        'HJZ7#0I8zhDoGg~$Oh@XAt;YM@w5_*tJJ!9$4f3IO&3M!ouuh18_jwQr-XD-dDJBu4`g&%NzY67BM%XzGEp^g*dW4INkr_SgD8kt%H$2WnylwoQSjNQ7=2PO'
        'tccad0c81$=m@$OXF2o0#HexEEBBzlkqbb41cq|38vMrAP%(zhlf%NbVNW0BqKyLqeW>oBvGSTuO_;>cL(EivRtkSp&b*zHbW^Npd2L^bY8^W6Gm-Bz5;j(a'
        '+<2A|@exdTnTJ%4RuP`La_O};A2!3X_|SOJ^iYaQkx>lT(X}ZYXzM9j6BlB&-F&k}Mg9hE%_Fbb3BlkPU_OhC*1}4o2jgW_J<r)26ZG$US$OcolpG5o6G|dY'
        '1MeXN0V6RJr}%QI^nn)(UmUbI#}3v*M)dG%%HtrXeOm6LQdl~mgX-jHLZz_D21tuCSh}|@OxbzJ+7cOX4Mhjxfw*IXxu}d_s(ZK<#WjqMoQ(MNkQf?CA@WkW'
        'Z7~pt8cKSbO57lggrs8Fa9qu?#oP8vETi(|HA}%=hRv2Q-L`Ma(X{5_sLuk*7w#%MRBn@5!dzRGKTTxVuKk5mcFd)$nfRbl!cB#dq-r`8ttMs5(~GxsPl+_8'
        '1J!5Y(Rd$GRnQtToNFpKA2mI40hW(gP)#!!E=Nx0c7#XX;U;#0iRK?vag6biyQrsEh|5Bp*c{583yv!iwRD&V)(A8*g5d_ZZ1tskr{1Jlp03`4J#tAgE{Zn0'
        'pNG?$VoL<rLeYYZkD%FeCK)@1s#78Dn$qRygdh&3RAVK4FDk}6I`B$_HoJ#;#7fNS8U>^pjwHc7R7;0*+DNzsvY`=l)*M@SR_qkzR!~qRXw_^z%X%8gC4Gca'
        'O|#1UYK^55SeTd5y&-K1-=G<=cxgnT^0=`JEF8O_H{jfMiJz!h_)4PT{?j?qPE^$wb(SDoXWF2{G%A%wO)LO}g4?p=Jclm5fTMY1lxkT3AGSEWxKfP<Rr7EL'
        '#6@yFy19Y}vXdA}z>c|sdHBIVO^idyM>3mx2E+M3S4BYv5?~qZ$fLwixss^%Un3p1MF^G_BrQoFvIeb{fTSI{EFydaeMJ&&M*hOaZUfOWI?(N=gu`NP6ppNg'
        '%Vk(@>%wAMh%CiKWWh97h^(?ZugAFW8cF5O>B?DTp7QWeb<U?}ScCv-o<b}BN*sY$4a`D_atW^?CUy4FQ0>EGsYEFjD@ubyOXOgnnrDXu!<29st<}KqYI+eQ'
        'Kk|;Vr}r>6i54wgx#gcnU-SHkUeBG8T)-GO1drT9J-z6e=NzXC4@qBz#;XM7Js5V%#Kn|ORFDXrSHjBZpEj@z?<i40R6|D#J_2FHdFJAH9&@f1Dp)h&j$kg%'
        'OoP!Kyhh_-Gi*HYY{8}TP@2K87NI;50(7q^EUP*;X+brws0D*Fa%ng&)?8TcFRf#OC6{ap`ydpq-cBDePnR=x0gwjOV@<fqDtZ@P5iUJ<1!h;8$3=DES9EaY'
        'K`0DO6HP$^sg-Eo_fG&5bLF7e!=v@DQ7t>HV^Z26_Z-&@lMIY&2Jz3zP?J`aRKJ;0E~(JgeJ~CzTRNVkR0D}LT_yh%UFq0~9xB`r8QztkR=RavTHRp&n!?9)'
        '4?A#i$1vBEimkHor3Vc-5rHLqib9+caO7RqA5o-gA&xt319dYScIPb|=;fh@oFQI%b8KlS`dO)tO`3966#SrSiQOH2E0Ik;%u1ZL^-4-Bol`^}fUy$RW_Mvk'
        'E)5nWlZ;-t2EPm|?7lEx8q`3lnJS|gt#t4zhraZXP0lmVd?y1@xYGw(P#t{Pq@<lvwGRVB>5m<OvIxw?%xDS7#hTT?fM%<dMQmLJGmu?t0xF`*NRmEdd2%y1'
        '4Hc0BQ(`L#U;2+8-tp@|S-c=8^q!6b%OdtED~fXW8I&@qq(5J@{L)=oV+w|<jaNg2$br4XFl$)0HR0)o$~c%H!KUrz$R7dMXD0qVVtR0BmXRK{ID)jnObs2*'
        'iO4f*5oDlM%8~XM-jxuOnOY&JT|?t4bvAqKyK1f$VG|cug_SU(`g0LATpC6G4K2WrVanM|Lz*RB6V_xLR)_GF^aph>DWr=^_mn{%N(mo1{;V20CK-xaE~bV='
        '#m%5qW(|7iKmcWs7nW-&%vp|ZJsrwU^*f+uF(xE;;bAKZuxv1l2+*WiG40HU8Xz>kohDK2YDTO_;&Nk>4pZ}%l^OX6Pp%mXSDylsw><j>O0U33$|B%tC2b5D'
        '5NrDKb%H495a$*3p54<<VU^t+Xe3n|sVjEZjh=|S*apoAaM;Y|!s17}LGn^lgqlOmL0u)s4tj|CFfdW<rlTYB(H(jRgPWSCo{=a-4OLi)_EG<mLPE@zD5|BQ'
        '(n*=EgjWvzoAYuNVFoYOYSNk8Dj88dIu)R~fkex|xWq+dB`&JFb}KkQ`td^NHGZPe(P{b|s#8JD^4vo%eKwv)yA_Us!2;@~AnB@UC(ncL=mrHGj94C?Xfwk+'
        'Ck<?P1WA^;3RMw+%3`3HHd{#m1HDyPphi)dR?1G&Yzq_12W}EV2-ec{Ne@L;(|e?$?k?Wl{rStwi`&arFHWxCyxivVp8xZ&x7Xi3d-wg%ZqBx^HrJO|&#t#;'
        '+sm)FH_vXr+&=sD$&2f&H?MD=eZ6`4X8Y{w;@Rcx&9lq%?W^0%v;3~NcK`f&{gAtl=J{W}*}Q%EZ$F{uH&-8C-@Bve`PtR0o7?M?uP?9e-sro>PxFcAKYaM|'
        ')$NA|@BOrVVVCEd+smt0_kQ5(&CSjBJRi8dezX1X1HXFxa(lZyxwyJMx!Jzlp51QGPj0v0eE)f0ZqNR5_uYwJ-@n|iHs93GfBEi5-Fs=<>+7rQn_7GCjs5;('
        'd1uy}lMlDe<=%eq#Fv+^{xY9*m7mJ)Nfz%rRzE!HH2=K*_T<+m=T~2CE??b${{5SNe-VYYbVv!sqr}|bC&-^)o&G9~kRSF*e&}hPH@CZ6(dSSTVcvPJ=eJic'
        'x7V9jXSHl#`zKBAng8tSJdOBO{`vCci66ziTYT?n`PrOo|LV<U-guio{v_Ym*SmXNY+l~Hf7bS!*SnAM!w=mpi|fnH>C0_>EOM_&I=8{A?dH1PiQQw0*P=bY'
        '&ewic2K(^vi|wm?>o33i;LTOt_3aM+>mM$gC11te!nj*(^>xtZ-`#PW+DW(HzTVz#$(zT$;Jf>N_lDnpAK!Z^KUg;Rw(|DH_WI-}pYXt5yVzX5%+<1cfA4+D'
        'cfR`Odi&kI_~zBko7b<euJ4w}hsVF#-hO#i4?X{|`cFRC=;maTe(3E+yYJuL@5X%mwqE{8xz@XvbbsMLaueQr-cP;h@(n-rwfo=xRqnO2<#!z9&YynR)fn&o'
        'yE|~7zu3IKcgOpS<n1oaADM^7{XKp8Dvfn=^W_Fb%YIwf!bP0(X|pZH#YH;>Xs6qAJUu@XYL4gJ&dllT{2cIHMD$cP*0$tZA&2er`y2klZS^dVzIFzFdf~=K'
        'XWQ*Lu{OTgoXROle)Zz)bYo{8wh28uB{<(yhc=xC@#%-#=J}Iu^4^_KDg5H>T$Rpzt6OGA*VC;+z5&~`e1#j=Z9``})r+=Cm~txTu)R1xm(vTv_jkVDeto(9'
        'H}~#bGc!0&H=0q`nVz1Wx6Q?tFSZ+{yo=yzyRdVjXxp=PrVtxCJwNvg1UuiH>v=r?uvyQyAMX2MhyLz=|GPi@kAL`o|M(BT|F8e{i!c80fB*9z{@Z`}{eSvj'
        'zy0rj^Tijx{Xc*A+rRyfzyI5R|GU5cpI?0O=Zy)!_~P~E_4fLUFPfa(nc?%--yYHgAMujzEwv9v$J>{8mNqlFXj?yP7u!=sq>IQU1vOVnb<>Q_x7^(F^WU^>'
        '+whrex24~1xx~>9@bcb6guByix4+-Mx@|5tu(R`AlkF^Dn4S98a{X`eb%bla>UMEv0da;z41uyeqpe*~T2uH`pMTF)Zq7HaZ@;rbFV6fT-)O#{{7^7=&soM_'
        '>3TP309(26vwXkjd>)Y>Q4p90oJqy~`QhZxKmD*m(?wo>wS5ae?*E8GnfUqc{x2`Tx=f#tp7hmuIU&*yc;xoW>+NRu=)17-`K#PDSFiIsFMqxJ*iRA&Y|^QI'
        'n}^@Y_M7e5o42m+J|4Ju^YUc@wmaCfc~Q8f_Fui5`=9bJzT?F1p8EN(Zt{LVaunVjB|i#Nwl6oY^U-_ns(p@F-JPEPv+A9$@BR3TH|dEl?=O~{`{Bs_XyqN&'
        'dH&B516_Z0`Rekf-u9neev?1!mv2wUKiwUzC;xJr80o7wZ(aX==%0tr?VFn&e7a}ZcMfl7zaOCPw}<=>aoYPh>W5}{`=!TWwzp4y6mom}+#kbld*H}}DC$8h'
        '^#G#!F<kZinDeKQ-q5f20ZjP*v)zXbANK}-93}oVR{YVI`%|#+?U(nV$9H?|Co$yPCp?HG?>*=Hc=GL+egaj#`{`4$<qs|KAv*hENOt$Zze?})<<;#6@AvzE'
        '{JY=%m%snTFI&@Jyj`TZ^De(itlApvJmBXqe*OHXG6Z*?_5DitYV-PaB@EJkUS3?j_X;~``Nw~h|Nnn|$|?W'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-obcdt8$D9>+Dy%aKH1r5=<Z^DM2%(y5J8VAM3XoaU(&mh+0_Qo*5?&I?N{nn`&kd&ta^%<8nE3G1RMYF<i-H0NvyYL0`Kl7PIRsj%l!Tcw`0^UwSB{C=O$'
        '_xAff=#$3Ab#*<57U^PXU&e$+2XEZy>~tuOO3};c?94>{Vs)%1t|mDfzxO}b-oOzV??m(}LyO7n&iAd9sTzFip{|MqGKu#OQdY^eq2c`>(koLEH4?Z|IHjIa'
        'ZU|1DdMtu_&^6j-P6=Lu*A2@1j(Akkr<yq)Rb9fQq$xG?h=*3K)2Zu6<)fND-H$v;N9&C;9;;X(=@9aG6Rl<IR~#s(?Br<8MkO6nH%G;-vYW##7e*_1xCBMQ'
        'f#f7}P1`fOo14m#ViWv|x0IJ3+^6_Kss3f`S#rAEq8(S;kvf8Fc!_+DBIUQ=DR&4!MZEBDD13lxV!OFf@r?7N7oRlbJis+3eplv@TU4c>8;$pf?FYmc5>7$A'
        '^u@%)gLQs5eW{BQHImzwaNtgS3?=Hw7m`~yn8o>${R&!%q+{pfuDEqei@O(JX&kA_nNZS&It9lgE%oP<x2SB>!~G@Bwu36a2g{??xAuiF>G79CPmYoe4@V}G'
        'Ys?fagV$@jsd3d-baylPi%J_<P);yAWk43{|FY=OhD_n4>EAPjt`nY5ILE6TCtHWDi<BGcJqI{=KdU12XLSEpkA{y-N~2zFF4C!l(ly%1$<6g>7X8YYEZ9WB'
        'rn~C$U!Lx*+O1We*7+`pTwgs60)(URw5c&Pn;xY#l6Rlg5yo$&O~Ny)+_a3}sPtE$@Vrk~Fm|sBk9X8Pn)GX;Pm1aP(r>t+=OCQ8q3_@p^3%H*){g~cv>y05'
        'VDR+PBFy?~&n3j5Z%+R0`mjl?zjo(Pl`6_Zth+eL>7`E}9d$+H!E9ZtQMIR9X`_Qck74Vy)hJub5UTFjRsD%E)U|413S7G+M1$LtKBdC7rFX`V3T*~CN-heS'
        'r{u0e24!4ag;e9(7`4f}=3s0eK}qn3oBaXbSzI-`qFLF-_&M49S<L{>c;x9YD&y<eui@KpA5|I=maAT$ZdVv_QGs2I%kPKRikB$Yp=|4;5wSz7SDFch&8f>)'
        'J?i~pt6fTJ;l%2Ui(<()K4Y(ZHJ_dE%+u(Xsz!J(^31c`sf!uhlcA{@uu6-p<Hg78qx&gD7}JSaAK!nNn8hq+)~EER5n(6b-Fw5g#c#)aTu1Z7km_hVe#}Qa'
        'u|3Krs=W$60K&t#tAV&MuEX963*$`rMWT16{4()GrX_XpwJ_{DtMV``#;Pd{yS}}qd%w!7zzG-%<8A;9!nqrPW#L?Bz&@PovNzd28zIUsHMfbXuyAC_+lY}Y'
        'w=Uzl1{-Q!V>jicSHUKL5zhSx$O-3Sfx>X^KLJ5FcXNB9y*WxGFU>}Y6s6|qs3iMcXwi6S3tFVlchXv2+O%jXA8BW5$v<ajx`N+ct42m=>?UzNfp8Mn3y33S'
        '+ec|+Yw!PCjzSFIr)9&^NoC$-8Fi;pXky#58sXYVW5X_z%04yxoPX{E1}5OecLWZG*|^dN5RrDR7JcdBog;Tg{M1N0=cD#tLS6ifg!MB_;!7PE_y99Dp#Wpu'
        'RIm$J7Ln~JV!1@J<=%*on`lL_wGr6ehPiy{nq_$5Z>+6XF`TA?J;3gW?6o4EOXT-*BBHK|#)BP-!0t0F<4e~uf&$C{!gY+bsDKFMM4UbCnq+?#?v`ZVf{~FC'
        '_?CV$!c}xTz)<W$0SJPuyol-h`B%9;3`&>rU$P?bV_;VNtA29sX=K{4mrA{3lSnlV!NeN`0)ia`X9xrk1py6Wmq_3%0qksq6ceX9N~A7^z8GZ0Tyge_jB*l%'
        '*!T9d!`$!As1F(sUaGX1>su%k7kKrq*KF5iW73LEi~ek+LNEva5k}x4y-^EBxkH(fWp|dRErmlK7L?TMEu)P51gaPfWdY5nm{DhbHJ-It2bX|9{(?R!#`djr'
        '55{A+Tif=`SO!(!ubX)f+xJuqgmZ3{TFhD~!sC6cNFlS2wN(%eMS$py`V~^2%z>n~GOdEs2jx*fn2MFr$0(P<hv9dEMgKRRhyK?9TmaaFWEMw+CC}d~xG)B{'
        '_!!hckJ;UQSP(6&0gIx`Y89-f2c#50thwEZ$)nQlfU+Et#h{#$KV2Xh)msOyJv0dRM^!)JW954b&WA9uo$;shX_!fV(BcS?`wgBXYMF5Qws$Z80@j>2k<GNZ'
        'uw`&4bR!ZRiq--S^%m~NrB_%$Yr+0s5Em9!Scq#2p;#Go_ZnMptx)EJ$!Au6yZe$9V<e`{0qXK6X3fin!2k4Ao_rpBaaor2;OflI%ID$X!w-As6`Vy5Ge9u&'
        'oXB~=CJq*WyPz%9%`BMAUF890e%yEg^8EGzaEue+7<iX&TWxCuj-43h6@O4}E`(%nNY0s_^4`L5I`8`o+y!!hZq7}G`eNO~=x6qvV#Nvqq2|k`W4O@x9f@JQ'
        'X3P%AdW?*v0H#oD*3jrquA;9Xd)yYEl6zin&acBQ{hUW<UUb{S(O9(B(;zxyp1v=Ue`Drt-l_AZt%oD3lE4uAH@d!HvRCQnF^<;L)6?k;^v;cb{;6|}p5E^%'
        '-NEJ'
    ),
    'solutions/I007/007_medium_medium_04.json': (
        'c-rlKO>bmba@}5l{zIYGJv}$RBfK+UF9wic!SK#45J@sw%~5@cWVO3T(8Bh{0&K&8wt`_>3vUb<UJHi*jOXKLI3mfaVpn%DD_QyOyYH0?JsdKbeEBl+-Wzcu'
        'PMr9wKmMa9Po7@iY;N9MKmA8fp8m5x`xn3Z(|`OYPruqd{_6DC+q0X?@3#3X`I^1C;N5SoE}vb#+&n+IKHI+BTwT7Zzn0e8?XNe_o?UI9ZEm*bA3VW6xbVq$'
        'o9AzSdin42FE*#oxAjMVRgdIj-{<%L^7i{DPvGm@SE_%%Xovssh(CdYe=*&?9QTI@pLP5FpWi+9^t+FJ3WI$A!R`L$<k{7$H?Obn-}Og7y#N3G0V{pDi^5uO'
        'wChbQ|D&1w9US}upZ5ok@JOpY;ifnJXI<!cPlC_-m^<G`-<MwRaXa|x{=EAhV__W6#GSpsH1|55y~o&aeHZIwm~;B$esCXr#2qmq{vN}zbXZ2y2U-)kqR)-N'
        '$AfUAgsRJggA+vsM_ksEt=JxsUk~$snUUb&_uV5o0%M%squ2(P10i9UDCUDI!`m9y&lDT}>g_lAwAY)Po9)%h`@h~@@2iFU^!|rG|LXqRx_WiGIlX*-dGkZQ'
        'wX|$&2+hTU$grw<r1ziyu6B6#>dniW{F8SV{_C#}FkAa->Yv~^*Zfqo5tY&0P0UmQ9=4gvqpSwAS_Y19wFcmv>y1f~x#7c0O$Rkv=cU#lw<xCRkW`KH{~xs4'
        'oJ;M~Eeew_wZ<)|5xBZI8`;B)4F^5fI`2>p_6EvLs6{Y8Y%^&KwAumo{Zy+#`hduj4Gq&RL_BCUk5wD(Q<oZeC~!zFxiBQA2aT4?auHU8$pa5F0n4~U#e)sx'
        ';mE`1G#d=F*cwDr0-$hZRB(HEwaL+~HdI*h>7fTIac)ni+^3E8;W*chU^N(Nbv@E*7`e<agsGXL>;VU(25g-Vwq_aPHql18+R}OtJ5iEh+yTsLHO`PDS`&83'
        'lg;-8Y;=UR28$0pTFYn+Lvy8Nyhe?2DQj&KpYrMFS^`kF^rN{uO+of#iq;0H;E{`s5Uj$FmLMU40`18a4H|lM-lD8*3@nf!K{M#xcd${{*yA{9k4ch6NaDFs'
        'ouWbcgb7k?1LJ{5q60`s<!tE`++CYLoMF>J*IMt`BX$mfDk+)q$HPvPml3c{52=)>5U4ftmSFT@Z$P-ftj7da1IiHBG2H+fOWOnAl@}kd!Eu0S6ELxW=Aen='
        'A2u7bMIg}*TNKH1i;}lI+47Woc#BS55uG_BazJgb3I-~X;Vx;5fdY^23-16R3Ski9xjRKgrU#-cfbZlaX|fD+Srdou0aSsDKvZ4AH8a;-Wt>idrVrO(+$zGS'
        'XC(<SG#42f=9h=}r!CNdPGB^2;~+7nun61}bug~19{R{U5io(|_SA|w2=!qHYPdi=HH8O-C?-)uE)cJK65!AlQ4XEn7i4U!LE#>rzzX&R9uP<O2C&2`a!VHw'
        'mM}EPLKBke^s5b)PnK*&lgzKed8}o`_OL@>?&?LyEh8r^AQcA3R$f$fnMYgi#YURgJtA7hAh0LD1~v?MpSd84-Y8EtwuDrBiY+wfu?7QSgO(^NktnJVxd1&}'
        'HlS6fazDL_4Cy<;8HkYs1*Yc|jhg`ZbgPjx50JuBt&r$G-rwTU!EunNh8SW(gDAc!?Lh|<RFRjNDx$`a5pMcV4^sr2g2Fca5e0n_eBlF*G#6QM0MjQ7)Jg@t'
        '^O=WqYUE05;o2-(o^hQUHRh$aJ$|j_zuKKmB2-Lh*uK4yVzvxB!ZXfAK}T`K&Wz?olCdCnXS+St622?%;m63JtfKBnG_59K2}4C%o^90Ii^3AQ9=XtfRPu1k'
        '-72|N_vAfb)iK)vZdA$H#G8XC?MoNYjEilgj4l@uJXm&gaN3gx$8mZ!=IuIYikvVW%@vy~=&+fOk-FcxHId+uw4Ol2DQYgTy39utC#x1TrKn{$`BH=Bw>#!i'
        'BOzA{F&Ey`C5mkkS?~^;0g{25C2m*C=*{+|CTYeE3L_y=Fpixkfb^!Yr@RLXY^|N*SOe4`lOi-L*gmW2s-3|B95#+zZmk$>s4X4_qQhziKzHWfuKz6UMrgVR'
        'hq5k^Wjcj7aBk|_qzP6K^03ixfyAO|6a&H=VZnDRqUo?Ka2RNRCY(~K%p^#nDpy}5bnmW<1&IhSJwXT(NbgR^p-}w+Aug+1!YCpD7SYvl7N!W+gsam4bG1Q0'
        'gNLcPIBM~|_Xgz*anm0VQ^JC_M}G|#Nc5Pb(=l>`CitW(@$G9qv$jAqH3g}tRl7T|syb4-QyfX{4~8uwm$YOsqIhmph&^fnOVmM`1Q;Mfq9_vL77`B|jbYGE'
        's{Y}cYe>3L^8BXlsl4lqDanx%xh<Myd@C(YCT8v7lq7d`2jf!b6S+g048k+^@I8{&IBMT}?{h6znnRvwU<uxFPhTxBBJ$`#mBi{fsD{U?Q|;l-!!Z)MumVKY'
        'M7ijtCCn^j^H%ki(xn0Bm?)Gm?H0CA{586|(1H7?61TfRG&fexO*(nt0iEdylQ@H&(r_4sCXml{Co9lTpFY2ad7Rm<t%Y3`_TW%hcdsKHQbTqR)d;TMAf0{)'
        '35?qbf50BCYzH?7ungE>ilhguttY5u+@V;x@AL?wdvxm%SH>uM^jcGZQnV(fkUHds<;IM()|%yUCRCZWgjC|%8B;CuT&t#9#uCMnVta&+)a(f3cI^cxJb+wl'
        'Qpy3?ThpUAbU0E)lr-&TB~>KpNcRvuaDjpWlQe0dR822KT;KKA;!>J4=9Ub|7?+wcwsZ@zN92hX$i$kY`JF^iI4GS$WTe|$(_^UVXosK!z$OG@i9<_ea`KZ6'
        'hV`k3Kv8csz(o=uBq;Sg^*vZ%@G%j0zWB`fjqi%_G!TakhSgzfn7AOSZ!d9aW!iYyF76J-KLCv8GE?^iqRmN6W@WL#Vj4BH26-v6DjG<eLZ4!&CbJ_|UDTp^'
        '5bU_%dnl7JDBYubfe*si@?0~hk$cK8>&XW5whSF&wltY%pvzoAh|@y$=*%D<o9zUeAvbEFc$?g8YtVUW#G+=At~8{mr!*{W5{9ZM8xU#nvIJd6Dkygkd=J4@'
        'N<qX%=}$dS78&XuM~mzLKZ?21O1@6j8-h)O5a6q26iN@`vIXpPo-B8$gHKR+fv*<QHu~uYo0sfgsTD;v@WJ}#1x<mgFsN*HtConoPuPP8Eg^I#gp+Gc4YCq8'
        'B{Cgoxb(OpG61<VccTiS5m9H=fMx2>XN-$!FLn~Ic9-ef_h5?5fA3lqHgOHm3_&mq_Sg+p<_#WQtcr}-ETddN;yn%U0~O(C=Km?&W+k~sumbxRRTq79`<^qJ'
        'm3Tjk(7u{W%!sH)N`vE0t|-G?H5LuldBe4tjd(zm+d#pkF>yrOGwt9g%;ptH=av(##sjJekHux1o+mSN&-RgG4~W=FJYghyN5(H$RP2Chg~bCGO-~9c5o?$x'
        '+M!Yvxi_08E^yT9cbT9G9y;&I4hc4JO-x{<=?ko}EV5&xdo3AD4+XKt-vG)UN|w&(Lx*aD=Ss0fsZ|gc<zoe{Xpc_&e)?J~1{<+N<%;rT;|cO>&{;>U2O}#{'
        'J6WV3&0VS}+_{px(CS`w!8ZY<sL?n3uqX`LW!pPoE171g-h)ycb}-jP9&N|r{~b~kMM@}&xl=3DRbM8Pt+!SMH0K(WtfWnaVxT~G+~5OB$kcPS8N0Gr_X*Rm'
        'NY#ZJ<KnK>$(PWo?F)66F~y}rB0SWYHGL_y5Z)8&%F1$+k8T*n#P1E5xw4b{L>IK{7VSRC>JZTd#f&@5p_D4L;jp3ZNJ4gvD)Ojyv;^=OhRi#!a5-&N1{^hz'
        'gfn9EfMt$}=zg+^Yt`T-Bez_3IDIF4_wlNeB#amnz-O?F#<F+x9?nRb?9l6R$R2GBf{CX9QBhaG(4D>+ErVMm!iqks{IZ9;u*i9Z6FG!Z`AD~rtIjAu25Jx*'
        '7sEG7|5@x@42P;AjN8@Sp%DG)X7e3gri7osVP6v;4->S_-Lnzt4;p%618fNu=A{6_Qb0UdahqAvY|88)EAQ$)QmYGSU~bf~R*gcTv=E3eFHcvvavoNM87AB_'
        '6Ag979=@RjjI<bS%D}~B*jKKaQ?FvEdKK3$6)V+AsBHKm#j;?A)<;asRa+XiJl|+oe=rg$oJ6fgABcM5E8bU$w?#xBFulwNQe{3$TpdV#PYGd(g_lYEfk=jH'
        '(5U9%VB53Sa8Uk2cYqL7Mr+0zg!{m#3|e^UUQ*6oDYlbs#?oig&V3s&tC-Q_<%^0s=@HDPx_9sr48vcTxs8vM%9Bz;gpyAjmSEJO)Np`&07v;x=3-IqJJ)y-'
        'WtR?1tyWq{0fV-aZ(fK-_{@Fq+FU%Ut{h&1G7nnKS4Nb9$44GJ=425VDsrRABM%sMtsRt^M52fiRo{&$!9{|D?pxF>mzc1n&6-IJ)MpFB<|Pr#GwJ|IUy6y~'
        'rFZM&%si||w+K-~^Oiww5oTD1RTmq{YRE`Np6Gyp3HFVQz+t-hX3rIY*C3q0+^AwQZ^;D~QgW$o7jKSU1=5o094VnYu%b*=MWy<=Ei|zxuc6zegDRVHjf#k-'
        'tqL#5699xMnnq{mE?~wVrT!!=8Ghi(*=$FW`49uCsqo^}BeX|ay>nr-I}!Sj7G=yW8k}((SC(=hQux3_BRJ1APAJdi8VHG3KxXUU5HQUKR3HIVAv%iy!Xk~9'
        'wyH)K5<+(Z0-1G-E@jYHlSu!`f-2Pzzb9m)1@6#khRS&^HVm{hAHq=XVB9voMpP`*^rVU5Yr@>hM@}C}&kkyS5Ls?h^9Y+{6d%m03@}Y9T&rIcu`E~0S-$dy'
        'v?EQGOS2V&4PBg+y0`HSRq;EZN2uD8cZ5@6rRXjqFqA~#Au9gNM2(<KsC&|Eyy{%|VeJP*VOkwl;s(Bu%m>U15WED{83C#c&maRWwt-u1wdQ+)nzdGa%G2Y6'
        'DN?iDyZ9i)S`AQcz*Y!hATHa$bW^4Tp&Ae%4IGDJv%#?aXn=XH5l}?4wAmgp-BCM)`gd(ai}apVddW??PZ)NI1%ydN1d5>BoD*F&QitBethUgKGIHUms_-FY'
        '<TkE6%2*ZU(&)sfqpez%fftf8f_a4iH4xP@U_<igFgIe}k^vm8SY_s3qc%8q=rV;DdV5h|B`6(T0q595o%9)dHahSc4&fI?Mr=|V>xK%w<xQ8$%GxD9K!Qtn'
        '(oDaojP7R)eN4N70Y;*Ej~J*MZQwb4UZtu$*{sSgX}Hz(@J%BVjzy6Hj&L_N9G5sbR303(lz0%_ce9rkqtrQb-lJ4aMM<2&g~uJXF;tF?tT;s(=UUXkhB~=+'
        ';<ytG51PyB=wXuBN`Y{s99#GF?g5JQ7&T<nC?gP>Mv{J9JAH;wR%>3}qG-q_;R{I?O`@88NJ1Bo6wzBGI^eL?H9t-gd|(0i(xf*<iZ;naoN@K*J|kUJnhRti'
        '3FdRVt}b0P&HMwZ)`QXqul`YxfgHlXq^ufj4o$>>LEVv8R~Mb+WYdb+nglu&|HEeGF3fz)9k4~4SJ@>&Jb6>sSqpqKcgi17gIBbI@vZu*q%%5zd28;E<`y-p'
        'O0t&pQ_1iQt0&VziSiJ1kWp@Rj51>ETWh0Eb?M(8B)QUvtVlBA-Fpv4QsFtI?Qu6#&NIp_lt69zWYI_>{*SNkL5*7yHxJx96n=qi@Y5(hp=-@%<r1Wi@P))3'
        '^NI%~YBvqz40Y3qBET}CL3e^K=Jv#dqA0W*9pQ`YbD5z~C8kc1=skS`xOPslEwhEMnU*KWrA9T&FtGD<l6j{Yenv4_T|%iL3sh!u*u@4TiP?dcE*k|x4H?~&'
        'E7Czjw(hy2lBy6*R3!wyZ!A16A_?9BACy0kn#8AC%51oTLRE((c!nGSVGXLf2a{mYaYx8~1{Yksn)gb>h&gZ}f$q$j3oOAA<cLj#2xkTGZC-`N15{DGSq2=c'
        'RP@O`-hdXt_UI7iLPTNE##jT=80Y0RFGW@z8gMXGUN;nEk4Toxm<AtdENf|WVp$GJcgt>E{XZC}HK@i#uu<_%6CIF;F47_Nh6m{dRIO$Q86X0}B1!c9TWqzt'
        'wTP0+a*BcR!AR|UX|~*;Y&AXz%w;Jj+sup2B*7?GMY)-q^-i+ELU{`;>V}SL=^4mp%@)m!77nOY)r`#MP0&<?X`ouwz={h<&Q_HdcFx#MY?0N28Hz5bM7t5A'
        'rTR1y;bY)oRpOK&Ua=XGJJ_(~qM^nv)lAk>V?&b+ceS(8Ml#_c%3?JT-b%_&n>2=jrpb-lm)sPCss>-9MT<c{P>!v8qu(KE4=<$!E=AaC8iiSX=)C=r2SF;W'
        'B)E7+yI$jPR-hfwA<i|+7`N7&BU#(yM0wC0TYpXUnwQKH>gf>jaO-@sEj6Kw(zFK3K{`<hr`2uIN$B7;{MS9dqK5bALmO8e{IKakqKw)U3}BL0(SavpKDtsR'
        'lp9mheG)VK<b^62S3dEO(LrvxJ-KS|HQKy$!DX2;6~Hah8`Ov@<j_5|W?RHGmrm6^^pfTzGXq??hTYL35AcAX-OS|b>Rx2Qr8_uqGDZqlR!;NrK&<A0n;tXR'
        'sA@7=Gr^!`mPGqEJvyf+@W_zOz3t0P!XkKV9YiX2vksi4k?ktUYZ&L!gP^ODs37-gV1oHQDt6;=WMF0?8EA<Ob_2SZbDPe)M`!L)IK*tCk_etHzgkoNf<3}v'
        'nu*e+CVY8ReeX+FdpbzA2*pAZSYgfTmPIyncMsZXUJxn?WDJtguB<>wrbB8Htc4m;o^M3TtOM1m23~BOI}<b-q3<}(G;A+ghtcr|&0NZ$1HhYGS&dden}i;u'
        'EN$$CsxoG4in>VozwUDncFLydNpsO*LM&Q=klpkiA+6@rj3E&z;vS-m42r9|D@|skTVq_(Xi>3l8!7iOvU~t>dVv~?R&yWu%VK;yo&d-}j8-}Vgu18qfEH2X'
        '>#)|sjfKPk3&Z0==-@Cj9UQsRlFC+ua5EaHU9@{<=@14WK$;G7uVxI=gGE1-e$1mo4>hQ95y-hyS$UE2V%=p?DxV9v;%bW`IuAr;gJC6jT4GRQsgdT5szDhS'
        'nfT~#HipU<VQ$p48(Z(`zp&IAA0o6wRT;LSQFoavSZH!GN(&Zqs}@~mn&@LF-SnfSi^ROBx`_`A+DPf5-rWcX4cVy4zbKG9HA=#NA+3)vZ;ueR1P3jHU1>FR'
        'iI+JEr#t18Jdpv02bpBd8w(M$o7<7PRlcZsgM<l03!yK}Y_*JX(Q=U$hcXX2mqnWGNG3hRY=(`HTEwm=-d4x@m}rj{yT~ikW(tjU1)H=-Gkl(E(Y)%(*0{kU'
        '`?_b4FG8_hGhcWK^5Cq<YB6R*3W5MjZ(1GkJ}gytsHV|UY;LBc-oiv+bp+>0P&{V9Rx}w61VL)Pauk28p0pCHh(rb%=@Pb)`h*6aZVt*+beWoOUb(jQjp?3*'
        'Dx)AEQC(?)E_*UYzQA7FX$HGETjUo6!1Sg*?wszS3Rd8xWR_4q-9lmnUP#Bw%=t;?BC}=Wkqa)ECy|BiT~zKeM#x=M8fi3SmxWMHC$aV+L0cVfgr%<DYN+k7'
        'HH4wWc(8<FOGp4}pwP_9Pm7V2p-L9z|E!h7I!otJ7nUh$hb^iw>QLRI39e+3p>F?-Q5a(EC?B4P6nzC``bT#w9MUMHBCXoeAhA_{O4~?&^sr>OF#|wCQkMu>'
        '2!V2DKMEnaH#I^%jF544XWKN>x+~Wfm8DFS03E1+Fi;=b=L{P4D8Wg=40J^X%1^?uDWi%!xO#5ApeU%XPJm$=iZf@h3*-nzHA3&)lQvQ={Gg1Hsk65r5Gl#A'
        'Vfpkhl7b>OkKCi?R1-&eATT<z46&6KPm?MiR2aewVNcH7UX^BR6??E4V*oBvSf+m$f;O)4=86{O5ojTCF3jCGYO3mazFCwQgDn!n_m^)5GK12+_NrUyxEZ6N'
        'T7}YVLSk58l%2S@*=DA&J$l#|s$1>OTyzXE@31deN=+HOG>j6yw}9EHx{ImA=ORNdDq!`zFo6xkmKnIDTt%1aN2?*DCcul7p6s8~wHlgPYJh4U0lLWU?*6sW'
        'qM9Nmu%a5w$LkB)+7w*~=?f&?r!qGs3yVdjC;Ja*wOnRGrQvKDeDKP7fJbXo4pfo!1;}k8V)#gT+@tN$#P5V6xks&3*N5eObnq63sLK>pw}zzUxyB+sY+L+L'
        'Q<O>685~uaOb8Y^9{xxcJw&;JHHvM@-UwTCwi?XZNctIWR47=TYF4Y~+WVp=em$P6n}#DxhfrhE_Lcc?f$YhNh~c{iWiFCY#59Svd1X@CM3s1@ga{sDZZWf9'
        '_;TizShNy>YHZ*_WGm=P>);V6U1%7fC`rvjSb_3&kJ3w`DXU>jZX$}ll#biEQ*8-GOQcQQ5|CohBGchBuuhGjq+y$<FV)aRI@10s&Kc%fY10F;1Su~BkIr1^'
        '<6ZY?HIGWo=!;p~H<r@{X$UpQkRzdKF1FQ4Fia(7B-W~J!&wP5R-nPqqtIt*x3rlU5b`u_2m`C|JX%^;U>E5kH3E~7ro<1-proB_XJ|yt1*RAXjt*=!1hy7H'
        'C3vbWBaxMhv>lHc?jfzIatT4rTIO3&>!@YOhMqvaQf+If#CISt<gP?*VJ1zz?cp!bj6M`bsvwY5^G0sXL{=t@vI1&WmziGxqO7*-MBrFCf<KnlSVF2an`2OT'
        'smm-xwqovq=ZOp&Mko|f*O7*873$zt4l0gjh%4zrm8gDNx!lLGv}G_+0T-7(t;Z&~x=42#LBJh3i<`BY`UN;FtQxC0if+(^oE>Ut>mqg5k5uwIz-m&%(rQ{-'
        'Xi4($umlDesVAO-wDOXSs#?+Ru;Xz?>K%nV*gz=MbEVbj^9QY_gSye~gtnT605!k6_9_RAJDYE)Je#ENY`Hr@TrrpyGADlKiZX)K2&RS{Ts3)KU8p;eaD_&$'
        'H|83tOfyenT1=!%0gSte=QXoLc_9Vm+12TZEVLTpo5R4Wx<iF*2rd9xP4VKsP!eEw@<Ii=Py=3?RSV?wSQNe**1;ZvMH7gcp#c?{%@%@1VcxaIE&ZpenP_+}'
        'x^Y2O2eR{Ft$a{kp}IHR&{kegKAJ{KQz3G<v>JpC1gc<M;Yq~6be|4pBn-`l#iB!{+0tyFpta^&FvJR~RXsvB%pjLIq8Va~Wl{i-G!pU<Dt#VmH7kDS5)9`}'
        '7cGV=Q*+{LdUsk6L|Vg@mqw4~MoVK1Nhk!wXqje%?)nRE8R}*L!U(xlVGTk89g2Kn(nP6c{6V2OZ%!9__wIeh9<_p2g+`6VmpO-NhLNMqilyt#T$|5J`dH4y'
        '(N^+_P<@c07BiDR=H+P}g5nh{0(du4NH|um&~~icM}l|8(s8yb!{Z8yRXxyXlbzB!OU**)G4pGB-cT2bl;X*h{d709WFdOtb1Pq)duceAYA3g8n7Z)Qs5Gt5'
        'k%zTJqos~QkU{V2I3E*<>WVNYw({JeA*PEI8tZ?uC3dHsY-h{pO?{dCX6T*!$laNM3ZSa+s3c37Rx<l)Yb;zDT`9Q_q(wT?{!Iu~8Kp4TRbLcVC(w4lLOg^l'
        'gI0tOOp{3v$qM?bdW;2bh7Q5G(poqS73_}Oq-<8b@BmQhaEFB~w%Ny5Md_Q?)bpK`;z;bt?oHtbL4;~cV<rWzZoU=l(MKEqAUz(@R>CrfT<V=)aH{RFvNB+E'
        'Nt;#cXe=dan|tPHf&`D&(l1!cpqE!5$OAou?OII)R;E&?=MFO@dZ#ESnwQ3<*;#X_O+#>XZ3xqloQ1eXmgF)csLAKUvYf|CwgqBAcy(>1T%n638bN=-kHiNh'
        '_n|7L`#ANZdW8PbZe_x&2chLgohGw8lIX(Gv;@*vWYM@fZ=J^#<r!-721H2$>TY&-F1YoLd6@)RVIFPNpd{9<rp7N5kV0>{u@a>>ul_X6XcvK2S0SCK<u<&!'
        'ylX;VbE1KAZ38!OWPF<uTl$4ubUW#ah0M5}B+Yw>*%V!Xr6i5gr_$;=IHoBhpqAi=SHdV)o{to@jjT83HI~mbkGG86#v;{s&(R%3*bPOCbfN4H<ipnEhoXmP'
        'u&d=o(`E!2e=L)+J3~EQOSyt;CUv!OEM@ZO%u?&v@^GVIHgr{CUY!ubBmoFQNz729(gg9GPIZx<v_Gvr1g%MRSczh@MTTwNQ<R_~oQn->0I4C2G)1DjT*x7N'
        '6eGxXlZDKtVTjKwQa=%C*ChcwJ3~ex&}aqh(++8)(p#4%g%F4*QJ@@ZOy-fcD0xJfB~I|2g6FU&+gM7@HTbLLxt2h_V8YrR!m+YOnzo8+8Ui!|UR^#MrrD#3'
        '-%U${vbu+2ArdollPF0-D_PVu(rB<qVV?e~;SHr>b*LFB(4H#7I6}@d&ym22a1&9LSPHu=Bw;i=&6$~`Q4@oj;JuVi$VnXRL3O_7TqAOvIoMX<M0@0mN;6B)'
        'IM26ggp`#Rtd7>w=Os!^rJ)tpR2M0gGD9vr4>e3k8V2O(YiL*Q;YN{nqJZg1Tjh)Vi#prjGt?BrU9dVi!kLDxAi(r#@`J!AtK=3H+KppcB=Mtvan#)_TV$nC'
        'A11U&Ts6b^?nXs#Zcy_6fwIUd-*GV4f#bW;q@-r*lw)5c6|lRSB2qJlCYU$@bJ@}A%6wCeHLO9J!T?+?xV!?Xwk}Op!b;GBmD4i}rC-sVIew7jsj+9|R&#QI'
        'f>tgBb+k>|2*P%<A61uMNU%Ezsy|4GA$O+Lq?ej@i?|SS*6f`69TiYo<J_RoogLnm8SUoY3`k(5RNN09*CC9h4CskO*@demAvfwG8#uZ*D}#eEpd*%4tTTU6'
        'Y~9ZoE|dttNt~$YGBNB(rs=gT4l2c014jv^lzxSNQF2C~Ap)h6PJpWH5;6^}nt9N{H0}UOgtAph8I*02`Z8^XTsTn6Eh^lUXZ8k*p`2oqP^Cih8F-M{>V#6J'
        '8un5ng-S*-J%XbxggrSo@dLo9+DDaKGYrv%;Da`AdXg*ws5LLy3IfG}q${8|#rF`aksGNZLrZ_qXdz~sIn9Ro4~Q9CIE~Ev7_8&Pkr{HGMILU`6kcH13Ke_?'
        '%gAdW0+%;6<S)u<k3ZR*E5hZXFyz^W!%}rS_=-bd6<divr7Q4SZ)?aGb<yqglD=+4?BYTTNqx*d_#C(yhHEo#=$(ZWM@s1)w$_Mhm3bOXQFH}zA6?|eSOuF='
        '31Qbz$XWO3%sKNzf)9Xb)xd$J8_px?R*XFP98h^@x`YRL(8(7i_wgBp_+7>*P@9w#Hh;lVMh7J*m1_hTW6l3USwW($$I+&sp%_|y@rZ3HeEQj$;gkkrD4`Tr'
        'CS3@9vdxUFYFxaVs5K=LUi%=4V-Xk(K%7vkjRTE*b%1mtl@#UOAa5cScEE**+s$mYTx1!xA!?vIi+xeqkIzU@HiKd@Fy(*f!)8Cm8i-JefCR0XQvy<716Q{T'
        'pT6kLMVCoL8m6=Y>548I^;*Lq(<em2craXKigE^RJFd1DwHhl#pB{ePe)IO~PoH02++4nVc5?OR`8J>T^q+pWz53zF+rNKueYSnMxw?Gy<Z64iz5H%_{p9A`'
        '?UUb}JiB`J=JoZH?>5ihY@fWkcyf7j{p9j|`|{@UEdT26Q~3I6y~ync_4F^_Z0>IV?(=$j{pwy0_3izfy?S|lb9M6F<*VB_`u6eDeB${}AHIBf^Zvnmua-A<'
        'dA_;1eD(6)3%=f5UvJOzft#y0+xIW{;`Q_G&GzKt)z!)M_WAbgW_x~ev;F?V=Y6|9`-|OQrxSjAB0hbw`MzHN`P-NBuWPEQGlb<wgo4{&yrW4x-CkY2y1K5l'
        '`Of_BKB%{bzCL;XLXsczPoDVv^5tLTlV0WLw0n~2yFBarC!OZks~=8&b8`Ob#pd$m{pa7m=!eTH1dvU=1?{wp-d*?f*J+mg_)l^fq`ltU++ONy_L`*D-u`=M'
        'mYY}4w^y5&XSJkY`->*`KAN*v=V{;<`Stn9BR{5lm-ygm`MI5J|MJacUU-`?f0FO;yWO=eHqWo$J!|{@>)prv{zZ37=IU~D`g~g-knnqAZElg5+s#$I6T7D%'
        'Squ97D)0TQO!xlbXWN(g)}R0Q!RuFb)w|vO*FRlSbKb@661iP=_4|9A#k<|Osa<yS!|UzscD??z8@|2nk1zP)`}p8iezI)tZS(E3?bXRgpYY*6ymv%gY%ZVY'
        'YT3QNcjwKIe*5NX`{P~t=H>O9*RNk)-7b;$kH6U7eEX^%dis7JoV>Tu^~omBsJkt9|Ll9WFZ1!6y8V+nc5iR#{=)yn?Rf8bAA8evN_^~h_y7Dw?zOVzj}Fh>'
        'S$l7P-#+?m^ZMR(?k|nIy_qkRZsh(>zI>S`I=TLKgQ8`%?L~`IJ15(0^0KE)r@B48fb+9Wf*S`x_H8KD{IZKJw)4%|MZjh&Py$Wo;7{*w^Y@q4Gt5B$4E*%M'
        'E&ujxyFDjPzj(1Zl~a=Z?Zw&Y#?Cw}U+L_W;Cz#@M$l;xpKjk>Ha$`vllQKCO5qo0=lSwyzSS+WqwDEbq1o0pO++@X+lJ0|suyizs;6=e+l%vaIlUl!cjc??'
        'cbD6Lb??dzDDU8Oqv^ZP^z`(+Z7#NavE3-;Rnj=^A`L~+wrA~3AvSb+e(o0tcD^~+^LYAxi=J=aU-$jK{N4ZhH-Gr=fB%2~;qQO{U;gzs-~8eK{HH(s*MI-}'
        '|M)+D```ZUH{bmBfB)@o|K>mZ{%`)>@BZ$8eDlqpwS-3BeDiwqdVBTFH%(4%&G7Z>AC75)&$y*~OYObGxVycxw3*38+xl6%*q&A!>qVSy&uizP>ZTc;Z@IbU'
        '=f7#&w&63`ZoN2phJkj3+j|!@-1@ZLuD-jwZ7w#jv-4b&?JRH1PJL_Ve7ec|sN(Y0+r^m$#93*tL!fNWXloag))YR~rym@UoAb@<n;)&vi!;B-H=6G!KNM_d'
        'b{1Z<WHx62Te<MFe81;>9+4kWb;4=DnbZvS{BZL1Pv5W5JQy!uZ12L4`!8`U6F=Qu|M}&M%RCeE{Cs&{M-S=yc;x2WtL<j@=(~9EW$v0+uk$Z2f3y48PtyHw'
        '@+kcwUEay|`|a7Ay94fi6maq8`SS|lZo{6<vx-}4|JA#>|0)0SM~B$$Q@{T8bzbjh9N?`3`PtxP`+V~{AHDak+SetGmT0iTB4`?K9plqyZ}RxPyuVhi@1vFb'
        'VCHRr^You&;B)oj^5x}qz3V@{{61gnS9dP)Pj>$F<ezUdFnaOk?!3Q`1=8c(yt&@RO!o}?_PpDf?<ZmSooD}PaP|&n{nQF~zxuR5?e58+6t3Mp_veDPJu%3G'
        'q0@r_)B|DE&jnK-Leh_gcSGOr1A*YX&vsup_-SwO=R?Df2Z%p=yB~`M?|!{6WPH2FJ{maQJ>kLd@!oSj3?lD-^^s8W?W-ReQ2x{s@4?xJ5!>4j{$(Cc-@dwe'
        'fB60WAO7}t|M~BJ`K#9Kmv@Uaci!cT3{dm1+8uyjKl{zokEIN557u`p;l<|l>&hVH@p*Z1`R-KM#gl*hNBQ6X10IiVR{'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-no^dpwi-9{_MgbDPv5N-jqi<}|m>kV1xaam%H$b6m19vDFreSR_n0M@|mSbli&4NbQs*xh=%@#7SDnWtGK=lUsAQ-}5-9&gJ*}oqyi1*Yo{+zTeMf)4Qmk'
        'u)a|gzEVny2s;`?2{bb^HwllV9+OG#?J3>TsF5OytB<~XVl*o^^_*bpfL4YED{Vlr5vShYJNP4Ma@zi*&!$7B+C}&7)#R*Qe9xb+tffy&SReZr=OzYO_JK9?'
        '<2})}we;Dp@!3#Q`<g{j?+5#ug(dOKuY;fZ`)e1MDif9*>Bkp7&DOfSy=$TCB8}cD6cdmB+8xU__U}o*Uq%)ZM`PKGhlk^ly>rC2=5B9cK>Gdc^2d5)s@ogp'
        'x7u?_Z<7YF2~+5YV?%G4{xLD*uBJO{V#J#KL-w059X;NR=8dg+%Ou2H8W)%!OSrc4imL}IZ?AYvYhl27$Wx4NokC1*2#L*{y@axDrQ?`dA$CQs>8L!<;@wPX'
        '+Qj32?GG{RPN8oj)D|6V>pQ5e`MW2FyFd9pIx!m0wmmUA>l-)R{o(FGYWgREu?2VOYiqaiyp|N4P@48z`W>m1?@_zB&=fe}PdhKgsT`WQbALc-^Z=EM?ddf1'
        'E719%T;5*%N#)Ry{+BBb9r<vuZe90d=Ylv{O-A`G(|x@?T!f_kwdSC%)<WTc<CVZn`jM%Ng{nZjx1>NsRkF8ObQ>-yt~FYGF=bUF#{A{$hJAGp^@2TS$!)x('
        'DZy*u)_9(JLimDVW1yCF?|3$JH0Tj+*f)idUYRfjq}LZ*0vG>`dM?};4^&SGThMIm*OEGqS3*Z+ca|<br@BcSrs;0d!l~~%Y7vW)w*KW5Hz>t>p=`WgUHW{6'
        'dI7v@)mUq>#Cj751x?eWO`&#a(&Cxyni=Z81Qopj)z$=mccjl5Oa&Zsct@#@PvR&pa=-k^IgHO)|9F-AhbsdeF|YV{>Qkk*$@|=1#p<2Q-$XIR?qB;rQ~#zy'
        '$-nYmLLQ6EpZ@xme90Gtb@%r=b7A*yZ1R)sGr))@47U6a)N{^Q72H(JhL~<oE;M-E2NCar_@-gh8N~K-yr<eRD)vvj)qYzszcF!0*MzWHtF_KDCT8Ph`M^AH'
        'hP_hR(AAn=2NRoxzB67ka}{qi^*8ABDNZ#Ao7X*7Xc_x-s?ii{ZL<KYrwv7{*DG-RDEGGDLy(zXl^#sCP?=z+U!@P*T)2&3wz+CE%(2jgV79etD~v$k8o(k5'
        '@P73sl80npz7eB{kpB&XL&)ETbMIFm8s=)q9yQn2ls#ddt0{ZhTzkE2ih1sO*);R;AvqK=Gy2Ut>V|4HM4Bg$BS#=|EnyKvt`+Po@r4EE%ne!;+^3m#5+2n|'
        'i-Bi0(_-O2HxG%9ubefHjmhQC^cdE9=R4q3qm_c69-*$X3AT2E?F*i=@H$&YOM}0AN=t{!wa_x)TUuyW;7%>Rjz;ZUc|oXSOI{I(Rd0g1?y!kqq_OiRk0vdK'
        '_ZkE*1?7q0okwLLcxk9#5WEc3S|i?%C{H6E6P01ayM|I-Dvh0Y_Ek)6b-D@9Zgsi^FKKlug;%yZ-M$ogb+=;~{C%raIefa+=?+|;?^FTT<U8Gk8}i{l1&-~@'
        '$1{pTHhs&u9a8vhQ(e}1$_AlD(Yb5fYBhyyQ3Ml_EsA39$v&<kd+A)ZD3*CMTSR9z5{(0trueivS2+Q9(Jt}KhUs?2Edm<P)j~jf;_4*eK2|$-^|<P_T}_wb'
        'R1XCi`JvRdqK}z6PyXCtR`Yu2*t@b_Ew0&ucMi=CP(+ow3QMvHHux7-$Ein*ug{HMxfSgXU0H^x71!);9b(``YN8eG;=5J~oWAg`{%P1F**4r9EjT{d=DAD#'
        'WX3UOi`owz0SdZ5xSFo=*jp81&<5eL&wa<%7~kjS=(T7L!z-UuobGBsAgy-1a%$oQyK*H4eVT?^i|&Bpzte1}W{mDdeI{;5jzF>@fp_M%gcODpw|R*hi(UjM'
        'UKdQAYITAJ{fu6zYqB8f>EH0<`GZ5rx432sqFMwj`H|FgT?BLZ2POm_!Q8%wR1jS30wUJ691hy%hf;>d|4g*1biP78PUX;ejdK6%)GTICt>U&Pf+zv<iQx70'
        '*zTZh&xl+l^6}Ly>$@87D}*}R(bv$*e`i~a{j+wZDM3^l@(-#P4kqR@?HKr*%<Y08jR=xW=x62-qykbg`FGZRe6H1JcNyKWo%08g0|M+bK^$ULEUAwNqahp3'
        'e#9%}3=^3tKQWU+HDXCs5UY!roz)4{7}>DC2CM4C{39>T)n)f`V9$|#wYKn3jU1AWBYF*n@5%W;l%UDueeMa$4jpWfb{6&pTeLF^+lkC;LplK$L~@EFPtN3|'
        '+{E*a8>f`w%X2_@!^SCWyj>ywX3k(Ko@KQ-m%7FWi0DN6027J;_62e`2wVG^X1zQ7eT{l4X*QXpAD&f28rL0Lfw@?jxFcMHDyO%fV|Q=eYnOUfy$*PoBpj>H'
        'j81+OuJKVZx)a&AE`S%giVD9Ya!)MBCy_O(NDm=Y9CK1C@Vv_;fBK%fG2g_W@$RgY|H4+=C%KH)jl2#-Kul}^uw85iOXU!bpXCQ}(dO!}6j=8eB}$n<L>DC!'
        'n6Q19R)ObJ*QMRV$5}Tjxrpv{Ay|W7z&s@tQC@z{Iz5)LDgLT@D`_^9w3(8{gYXEmtXlpizucZnV_X~42XLM2NNc_to|B8&i03>jP#ek_Ebpq92Vx8_WB7PZ'
        '#y=q+25>Ktp&)EB*E64-^@vpT1x-EsD3#C^1fz0MuWS%U+j3(N2lk4R3`}eXa6)7>2)iD$(VxR`0C2C^E1>uvNh9Jbw-^BydhVFq-RCR1nrU0M{<I&%1>cnn'
        '<N%@Gb8N8f2OJQI`P52(PA~M#GU){x3M^Y!vg8esU#)>)*+Lt5kWRL2Anl-hMzx{~OsWI7Aff4=0OM_ciA%(9M;Hh5DJNGqzang7oC0v&l#(yx3Bk4NiZL6*'
        'IM*yePEVc!@AJVT5^&8E=BWYTZ&NOcA&w+37ZuWO@9Lst1Gp~eYBHdEm^0h%(ogTBkKA}fnyk;ZyVFIV8m!A%%;+$EtWIAFQEd(&8u?*Z>2)Kb(Ik)hsFxHw'
        '`3`8?J^w)U3B?Bp;IW#4(8ASv4(*sY8o1LDjQ08OZ>%@4)NCNlKM`YvlxQHOylV%eUzL0}lB*PVm&{eVDC%j`Y$eT0CQpooJ&gCUfhIRe2KspTSzo18Af=*<'
        'S0~0oou}OEGGT##z|#Sd`jiJeG4>TWiQiDpX!*ml9{VMg>0s`ATFI`ikxAY1hJ)5eO|AncyZ!dCM(3dtk0>UYfFu!maWzXhh@%7b73gSm!Q-W5<0`O4u#9jd'
        'Zia=a_$rBP5(VhOpp4~iBq~G7{>z2Q5Aup0?#J{Th%5+~<mcR;t@|Xx{X!R4Rj%}mRO!f3J`kxBU$X0kUyYPr5N2WpG$ssw&k|!h{LD&cI|K9LC#+;-WTaAA'
        'naFy<v?EPM=08&1=t2'
    ),
    'solutions/I008/001_small_small_01.json': (
        'c-qxmOONBm5xyJne-LzD&sO!Lx;wW3$zcH-F@oGOhR`IN8rpi9q9!xD@FDRf29h9vuSSr>hg<>#IU7O#O!o0JQlwrS&4{DXijuro3^Zi3yT7igufA%r=hcTF'
        'bUNK>;fvX{`;$)h7oYy>#V0@gxcjWSK8`*QagkjIz9lcvS|c<p|H(z0JnLs8Kj=;4F!FgeF8e{gKfmq!{XF!25t2I%wB8t@ckKtWrg5(MQ6CLL`Sh#u3SYb7'
        '&%d63?sPtai}{#`{{{DYWd8B9#ij0beX_XAP&<C!80TfLpO0sg>DINumOt;dj;)W}N=NTCLOTnyho`o0>D^;#!+Vz`@qiP*T7KYW6JHb|AJuPHoj+^gxAiZd'
        'J*!V4A4fjQ23c{-(_kb3Rw*=~$th5TM%SCKcrqT(Mn%by%bQ<4djdjuc8K5ZB7|KLYHgKvNKTVvj+WF2P}2z!!d?j3d?YM714c_p%?4Bg_5z3}1c*S6-IKs6'
        'tE9Be9ty{`VAI0v9EGTi6Cku8_D?CqBSEN+YC=4K2^k?<P@z=-h(>{F10kFep|+?5YE5iJMv9F93C@OQc6L&0P#CrzhoM9xRU<%aTLy@Sw;(W)BAZbw305%7'
        'Mug(vL5MB$DCc_ZKp|)(ql{3l*@OqM;J$G8%=L^=GQ}8W38YXKWeaKs55p__nh=de;zX~x+T?`ax(N^Cqq_@Ivcxiti)j`#%8BMgVa^8N&K8txI*`nwS_%}R'
        'S<Og!LbbMUNg;^6l(DfL0kwG~*UPghDR!4@k_2Z!a=>wDt!XYPP#!fE9>z(TW*qw|^C^PT%>bo2A;7(z)LEx3A)=GQYH?B@#l!O`3XldB3mK;cgMB0uik6do'
        '3q*?SpU51lj5g?mY9k2olvN>UM`(=Z08}IdHb>zp%iewEngs`v3`zr%EohD`X4==IQaDb5K+1CI<Q|cu@@#fyc4ryGZfT6=!a{3>^a#tCv++@ULQ!apbBYPo'
        'STa`1)~muJ^C$=qTn-|#mvT{vS|7RYZG8(E9WjAQrPxCqiRQ8w-BDBFVTcqt-D^^4fwc?@sgGRuV(U!GdQ^}k#ZrcGf^EY|547L3Z?4d&6qof>Zs=QPo#u`F'
        '6Yj6={auqQH%Ac!T67LTopg7mon&D(31E;Um3}NAo=>uPLfr(UEvG>T#-YO2qwv`HG?x@)NXl}vl&Cof_1OgB6Nr?fP&u|DD6%BQ8SRiBrfR}+gB#dG4GJRF'
        '3c>@`5&H@@u6hltHS1*QqIkYvRP3Mal@ZLJRx?V)De;UD9_YI!E0wXz39b%}YX#teAiakqh4Rf3#qbE_X<sa9g=oN8!}$VOtvUPH_643W8RFiRq1A>MB9WF>'
        'sWZy<hlxV4LbKAANWi9aN}f@!ILtnGwZUC}buS5&vPzt^GHgS!vE{g`&{A_+1h%35k=XDFl_9GcK^D0vRF0*oIr26lw!VMCJOi8~KpRj@srr01+x`dzmrl%~'
        '8kuf{b|*#H%G)yxQjz5H*Mbn7I8K@lTlh+i5n}l^skE%Uwb6pkDB&Nfc5*_MuUfJpE$L$eY@bSj@s-~hI!W4borq_PaQ`rrEZMj)6vk);^dqV7p8}8>#%WN@'
        'F`O}M`|o%iTXvVPTC#^)1S<DwXxCh^aV%kwrA0RC_ww1GJfzh9`E|%|JIm)g%To)TJj5Zp4%1F?6*|k4IGyTjQ)irZvSQlFk}xW=n4elK*hRM-WWJ`|FK2!+'
        '`{g00>9|%GEawxCN7EwjU1#Gt&gJ!p8z%QJXQN_$u{Ih{EK7WmjYqWsCw@8&312AkSy&G^oD4z{dg(atO~W9><&mx;+-$bH3h@`!(*l=k-5vUya`?e=q}t3v'
        'o{#hDn8#|Z@1H2^t$SUaEUPyhWTP**(U^@=HL~lWS8XExncwza_LA|?XQO)adY_vf<TP1U!cH)q>vh>yJGjOs=e3y?RaaY1uki!Lco1?wic9yw@Db>m8RBum'
        'i#g<<gWjGdsdcf@jBV5lU(Pb_IPma2MtEKImHNSS)hgUfDwD1U-8ge+))gy9!zlQ?dbzxIm0dT<dFFAsaO=zcFk;|?yBDX`DZoV-e|6t^PB(|Sd(1tqyf4H?'
        '(D^c$irYz;N9A;<+0J{t)7=J!jcMF-ms%)?e#m=U8#Dx4>aziRNri32DR=J9@^Cj8XQSzCG8yM{*H~X4hT>{mUh1y>zqekXY0oncEkdo%Z>xCZ>qR;JUP-O<'
        'Db*c*$1tq5+XlKMhi&)jj}JM<%C)>hkQJXcoJ#HcNv+4ahb*F#hvcMDkL7H{i`AQ6d7-IXzo4T8WpDwUp%`3Zy-gDDV<VLiE(nu|$cQvey~V_<5R)S>Q;1^Y'
        'g0$Uwps%~7m<bqSv{7n}GBOS!k);|<eWW9<@X@7l<V|dy@s8q1a_5{Xos67RQCM}$`G<+J)^jACP2+?}#x_t;$_h(SAOsVP2d%ZY6hK&IB1*v<qDUtg(j?JQ'
        'D#fbjJX~ktH?^JtCC?!8q@;-{iW2Z?P-*Zaxfd-WNKGQ8gAhYZ=)8=Q#HIpG;uA_-cO9uoSogaQ&o}@6-MfE$|Gyu;fBV<pUS7WY@1NiO?GJDN^sm={|N8Rs'
        '^?$y7{mmcWe)Ib`-~IFQ@>5`KdwDtWlaOCtg6_?i;bL-o$R&7>Db-wUoiY~Fi+RnAP9fMB(h!jlGIdc%P$(maJQ$e-#nOoF?;(I!u@1pXgT@Fa%mJpik_hvx'
        'R>k*Xc7dG@O`Nb#Ld+90kqstMk>`0hOFU~x*|pKdLQ2I|ln${BCY8LJT1C{|ph}<kNpZ(R)7YjAl<}}p1jHtGRufnsBL<z?nDHhmaU65PNi^gz)_`Q#I6Qu|'
        '_E4tCY#0{$qdvr;mbhE>Kgfm|a{@EzC@D!u(pr%eS9$Q&)m0)Iany__{ABjBGJB5&fM-&@<;2$uHzA%asIIO9(%E283bwiM@%>V{l<`-hsayH^9TJ;2z4&~}'
        '{XLKe=c(jDc@hSGGA)n&uTYi84^fgc<?e<q50xw{s&0SAOq|u7W$V%3rN-(0jI~cb%tqO?g#Af&!-Kt8WXF%I%-Z{9U~M#<EvUaP{pWx3pps3sm0c2EwSM<h'
        '_aejJ*JrB&=>9S+ZtbSk7L9jOY>T!J>9%Gq(xjgnRaAqPdPq@imWtaH-Wkt!yB1uT^)W@b6S@c0;Z}|K;8eHC!Nu*zRO2$Xwra;kgGL2eYqO~%7q_;k$>r!z'
        ')s**FVwXQzvNZpQ`RQt0toiTl58uA|%XiOT0NCdXN9EYdhOAZru;Rdr{>$#RJ%Ty6t{h_MCzEo^fEhGPvlTB?;_|}}`2YU_5L@Uo'
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-jH!0T%uriwFoB!r^KH|8R0?ZDDL*FfcJLYIARH0ECyzN&`U@1^0sgAhTAPzK`ySzak<Lg9yHe7)0^k)s^0GsO*wZcM`g)dnTXLZoR!<-#lzyr;E$a>Hg_<'
        '^FCdi%%>;Q)B17q^KyE>oUf*z_q+AO+wTWw^ZERB`p34yHe{`^hO8IXk&VIzvRT+fwimV|I|@4r+bX&gbivE63cF$z)mu9tZqHn!pWObd+wCQ>&w61wi53Mm'
        'yl@uQk?n;IWJh5W*`=@@+5hrBuJ5+bZ!ZUSlg(lT%~%r?xQu3E0vFR<OyH7QhzVR+OEH1VYh6s>#<L+N7Mxhb1n)vq)(`AOm)g<0EAI`(yAt2fyesn!)w@#P'
        '(7h}74duI%-_X7*`wjKG(%;y>EB}TkW+?rJ`a^De)E`Q}q5e?%4fTi8Z+xE(<=@bMDE~J2Yg7P+0fY*`Ryd;kJNi%M-_d_6|IUw8DGz>rv`STgV*#lOa6AA~'
        '1>hJ!ssJ1hfK>h+{ipKpd;p{hATWTg0tkL`>Z*X?0=g<7@CfMg-j4xv6+mDBT?G&rKvw|-2GCUifdO<CKyUzE1(5s%FjN7_1q@X{asfjXkXXP_1*G_wb@g?8'
        '^bG(2|NjF3{A6(RQw{(C%ZBZA'
    ),
    'solutions/I009/002_small_small_02.json': (
        'c-qxmOOGSB5xyJne-L!ujH~!47IO=b91Pfq5#*LJgnqDR+tx^Ot2NnO!-pi77)XKuz8XOiA94v0<ZJ}_GqKk{BSk%XG$V~>R^8G9i&=@yCRwbiuf8HFe*W$|'
        'y<UG>C-rRF|8cMX^N)V{{)a#Lp#N-MK2ARgSzX=)d1NjOIYM4OsmiNzlne*cER2$>9LKj202YsvtE(zpC3VPeRUqDKcW{#oXLnn_kr$G57~(sh#}X-fA)kM>'
        '_}uHk#iFBQe#QgJ@vt@*A3t6e^>20!9gp{UtIJn|t7<%(Oy8tuI8vQA`3xs|_pwTUlkvcb<{w)A{8$-})z=&9Ys-^X_;rs%eZKl2)h0<@hicS(Ja6w=>)$qC'
        'K7Q65P&H1Iv>cZ8OBs~N4v5-%Fxnao){@uF>T5vH#<Ni!!F=`bi)W9J7oI)s8y^1Nq4Kf@6gio_*95?OrDffzxNvlFHG8eeTFu6K<@{c0HS-C@#bapK8#2Vi'
        'td#dwtG)7i`y_Gke8dIM&Ug<D#%dJ*-S4~5vU;&?d6BJm4mF|n;M7C%`V-1~6tJ=ej3AZM8Vnjw`{lK!Q+sX!oWY4+J+ro&lxTRbxbAGQ8J}v+Ob!_wN3&+s'
        '?OQV*$6ueQU6c@{k&OpJBYNH|uR2qvaX7OgVC9`8u%5jo+Al60U0m#xX@FHk5{j(1&VhRfs`Sx~xm#id0?AfeAf=5pxL;bWPiV_W3cSj&Vh~oP6>0SVRPhP5'
        'dmMQYB@+T|kWs}i`{h+F2j13+MpP`ZR;U~iD7&9H>rSz%jY#B;6^LR|N|B^U>YR9U3-Y33<v_AsCelE>pID(j(=_n#&}+q@fiy9a5a$QX*`8^Vf3Ua;jS~9E'
        'j1Ih252#nE6Q;e#iM?XQQC>2V{c5{kT<uy8My-1<C?HRc9cY%E7pZIFjNNAWfM6^-abPbvEnL#Iz9fmKBv+E#dyh^#C*oS;aId(g(=@OJv=a3SmGs6VMuLSW'
        'R&V><inK9WaGBU@at|!9(+R!zNND94yhdb@q}RLFnIxWa4F}L$l#pw+kY_9KY|dy=;}Ldnu)NwU)@UH^EGTbUhpMMabR1+>2-bKfnLdFrhFVuHo_6`wpd`J@'
        'dIIO1>3I1SI}W?n3CSR*w01~n+E|}EPT)C`E$g_;tBi<i$XPOHyZm~b98eNJLXRvF*Rod~BNcWYheWgDyXXuk#cWTSBXqDp=LpamaBQ^j<_9<=o{cp>S-)|6'
        '*K3m8R{@Lrc1)T(-c0}_JVSEb_&=Z!j+3t7VCy-N0JDpHnH(_?Xx#!_;rVP9iGakKB@Urvy`bzFWeII;1){_vqm+^aP@LF+>-dmW*D1c0B%cflY1Ue!)3$Z@'
        '#ZxZ8#)B!EEitLMpdobQq=`cNc@eOR$E=(a+98TIrUiS(Gm1uH&8T7?sN$YJfNx#ilWzBd@|J-;BBLg6A4mmtr{Sm-d4aW9v@`Ln75fLa6wY-61s}7c;3UgO'
        'CE}7{OK-_hoF}hZDR$r`^Hq}TEA6|s=dSq%c<+q|N6J}+-gXSnoiD<I^A?0jM!+IEBXDkGa~oJ7*<(Cb7S-FqiG4inh62V|q?i?3AsyH;Hg_#9cythrStAR-'
        'I_b|buytb=W+geVV{M&x5{S-M-eW<Pb~OLZjrec$;*)|^`+NBy**#k$OatQvs4{2t^P)$v>PLXHi;0o&$$0YD;rV9z$61#Ij>q-EGerkhtj@@P+hCF)yvnk%'
        'k|r1hp3aC_wXq{8=Inq#*cB)eB1vzFdY>MSBuxMVaZivH@)>z=D|rIzxSasjf_22oy_M@4kCInXU-U{zb|eT*Z%JbG^mQxcSQ!J6JhRZOvps5cq?3aPjLJHv'
        'L3>BqpHXUrt(=tfYQCyL){p_GPl{LVpM;G(L%1_4aFKARL+yF%*Zae=sLRpSpqdTiH6#6>-Gu68Z}om}_2d3t6|zv?glVsS9(t?GGkWveNqXa=SJu;BnTJtb'
        'X7bi@`Y!shlf?}8Kbs}X(XTEnnT{LVc&qVb<I%LP1~=t+A?K<*m5TY@;&N1P3LCx2z{)(S%kiku;Ut+(LoNk%H4B>#uP4J$he0u}2GcMMS-g~`4llOrJrCKZ'
        '^S9Od)N%hhc@euGu6k;WEL7FFn%{=7p6k1J!VEU8uJ49vRveb2Po>gWlrpcx{%)OA{#GvsuLk+}Iw?oZ>diK{Ey#l*&E$be=#0X3yX&iGMCCF!vwGgtt@~%B'
        'T0I_yDj8+bXfXT;Y-94XaV}GMEq{lDCn}=R#8x%Y%piO=E2ZHe-48^rn|WJBGMuh!g%^{#A~&6G-J0V!ekVRK3P}|Oahs?g4K}Z2<XN1qP4QJ2iQvQAh12=%'
        'Jxk~P;;zY@ZVU^fSlC&7t{mKUwIsSw{c;i(zBoN-w2M}6HMb?h)-djvOT&S~Rj39#E9`NxA}NPrC3D%<NOJ4xtO~bXa5kFGCX;csFpW+5b*P_@V^M!&^@Gg>'
        'O$Ujf&(gt~sJ8Y(DX-)32N6&gLuwlQfzH>cw@c^<3A>&(U%wU~i*tDk7Uw8>=QgRUWYTD-X%|bMl#V1oG(ET+$rKHy&l6=S&RWJHx0EUsl8kiD%1R(+Yl6yy'
        '%c(%8z4cV+)D&cbHk4szvOLquhoDuz>E4@WDO2bnLrx2J#_24CT;2s!B&khxT+lDFG;tYwmw3ujjd_B`d!2f1(y(q;VvT@eqvce4F0!0R%g`y9_?u2j10lHJ'
        '63GH=!W2NUaVZs$2tiJ5j-kkNn-+}$SK+1%zizZVKcnN*gp76>rD+aH5lj&h($b1mDHJZ(+C#`769S&-G|#zE=<+0|-1j&BnTJig8>jsK-@pCgAK(1%+iza~'
        '^*5K7Km7O4Km6?vumAL~@BaR~%ggWn^VN4>{_*vfzyJR0e_mdG1V*dN%Skc`)#WAF!D1RNCNGaU1#d8<hN*1=#d3I=%$c(V1kRucDJi83pN1Tjaf&DrikAnW'
        '^G@`iK!C(#HU!r39F6kI9btHDI<SakbFW^GE{L(A%W|<v$YfwHWifP<CNd6TW-@9hGUw4}!b**#SvF)kxI)WpT9Z<L3m}s`nbfx|w8*#+LF0+sG$_bi=GhW('
        'k|73Lu(*%SP42y@$ZK@uF|&Z=L^;xby0K6J#_~EWxkj^#V@+{?-u|$>E(H?=KSz0lo_MLyy2A4+B=geMs#t#{UNfG^o8_yy+6NN$6M@o~67B}!MaX7LfNMto'
        'Vm2H`a<(8j$yH=2(f^_}O)bB73&a*xFFu({d-p`YMF6>%l!Re2nZ`@{)>6R*0?ItIa4QfjLc8X!S2MxivS}<kZ^K$KoBmIQ@l@C4sGLTzKP+EJXYVg#;s^71'
        'I`~BpMsz(}0)CU`FRmq=lcmPYt^jX7e|H%6GOpicW$V=E?ldeP9mdd>l@H=+%ewcmwfziaA8Xpno%S%O`*_rLlDLc4o$+XQGr+Z4AL4-rNp~+N+{p~@9qKL;'
        'xP1H&S6unlPR6*bu$MPB>TI*e<)a-Oa@G4|ndIG>*nO?&O6em(rRU>%gL<#O{p$O_eEr`00RFwDd5XuC*TPHzaE^QzSFifJRsj}>x;BIBWHO110)m@mQLfQo'
        'P9)!bNB;dEl{9H='
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-jFi0@D2-iwFoR!r^KH|8R0?ZDDL*FfcJLYIARH0EE}wYEw}VhT(I;dno(3$euMnYo)hRibM=js8uQr#nOAX9@){4*Rv#ilaTf7nLYb?J0BlzkDu;NKensu'
        '=k50X^XX~3y4Wu-w)^AP)9cIa>3YA}Uf-XOcaOh6*gxzqmw%$xqDIltqJyH|qE69h(V%FyXi~IVv?w}TbhfDV=xWhL-+E}#1AVJ?F55Bu7Z{3JCo?p&j%KK4'
        'Z`scOxx}(%4gX%X?7-}7S;y>Z*}&|fWs|aFZ`s1EwJcs~<E`A!k6#|XJ$~m?9xf{ItVf6nJn@mD0?&PvsK6#4Q&h0Q5)~|Q5ET;#+Ab;<{f3*Uz&YT`oTq_H'
        'bX0exZpiM6-O$~YyJ6e8f;XJ<uH+5rUC|r%Vkmn<{80FY`l0j(wtOi4f%+kP9`!@%57ZB(KTtoE{=mKur9V(Vl>WfZPo+Qb-k(Z;pnfWS$KFq+@2H<j-*GEQ'
        'Ir33ImA><4r}Q25Q|UWyda3jsd%u*vWAB&J_XBRLN<UD)lzyOoDgD6SFQp%-U-FKR`la-P_j{!us9#Dyu=l6Z5A6M^^aJ&$(odZHQ|Tu@3rwY-s6Ul{;&Z`N'
        '`iYZ&%7qX0r_xV;%2WD@`b+62>My0AsK1ncq5e|(g}uL&exd$S`i1&S=@<6?Qu>9Hf609x@B2&X*T0kh=H>mnUjP6A|NjF3^)~ivRS^IHNBJ~M'
    ),
    'solutions/I010/003_small_small_03.json': (
        'c-q}vOOGSB5xyJne;DXIUbCu57MWXs<Y2%?j3Bp+A@qYi+qOoM^_cA1@FB@129h9vuSSr>hg<>#IU7O#Ozic~NKwz8nH@=^RX-GAA5u4)WU*df70Kr3Z@+bM'
        '(VNba*?ijj(M9iPAO7OK4}Sc9?{aZ{lztqtS$P}e7N}>|qj#WIA6S){l-K1j8T6-F7$%c)G+h){YI!@kzMh2ZWES!}1-!f0LjN`y%y+eOD~~4WAjGFXk5}Z{'
        '3;F)b<@bw=chs|GoACpc?{{t-_yeANL%n&6%da1;F7<A!)WIWtfTwnP$M<{ff7ZXAjOOF%L4*9JZC^G?=vjP!v!Q;YVX0+IPgZIDGFZ>U_3)}2qIZNPJ?s%U'
        's@{8+Z0&hoW6(Zdf01J2WHt+vVfFT+rOSqYZGU`pS?%6rlqP98C}%IFi$bMR&ag8GKpMT*%2tbS9CJ3B4`<P{u5W&E`2_0K<)Ode^0?>j{W_F->)Cp(weyy&'
        'vAC0V>uM%mHA*}wi=YiU17OK1vy*rNJc{~b847i?ULhLA3akOA*rC-s>BkfB9_kSFBh_BmPUJL$LSa7bVSbB(52t56I_15vozb9S!?c_8=b`oovz{zyMIIfp'
        'WAJ-8Z#u(zIEmJ4G+IVL$R{Q-06VGICnx@Jl4_891<G0i=MXg+ZGEe*{zN9=V5KJoWTVSt<v^J|O5d!vtDp6#0G+cU_c8{|9&7h@4M@VF)EjRMSyU{F4;FT#'
        'yk_OTcAO*fPTqS#`AF=@?bdnIBEGLf?42Sp`D__MlwR+q-nFRnH8^_EK;V^=pw250ptqa#`s4_=&FDsHrAdpgM*=O(-vjTps@c^yOuZ%a;_$#2;lA7B>@1xH'
        '>kk)v5^(FCRmy6K>u5LYfzHC&9Uj_gN1jjsuGSLT(r$NWT4a442A`A#31?BGSODIW(V??2_=lT37KtZ~0(8Xc``wv5ZENN{G>h?+xH?bri3vTcd>!c==xT5y'
        'K|O-;g6l;BteAdNLtG2Bv;Ju6V-_#|$B5SM@pe>mCa-DYBh3mNd$x-9ah^L0bB<MdqqJqP9Fd+?mTT~J(AB6`#i#~Z@Vx<Y+TmGp{%DM6t@A9RugE#@+%Cq0'
        'hV8vWg-qI`V>0_v8m^<0c1OxRps^_N4U&<80Hpd^4;`Af5@_dGD3{32S=<}lw5axV;CmK(7u{W)t`?}*ZbGMVS8q^=R>q07R~B8v2EP`mI2_+Qk$3@m*2K9x'
        '_x~_md$`F1a2^HSd(aZ$@NRn#(4xtMdQ2W#5QnePA%Hfun>^?a%mYOVtrO+9N{jCArd^%I0-eKQo*^MwGm;b82i^Ge1+<#Vqqr_fY45E!sQ2(*cNF8o(NmUQ'
        'K%TLhom0j-)1fKLW3wMmSeNG|qBlY}3FL8x>R6WtU7fs%hK`wlHF|5}{B38~Y1FbfOBv$@?8LQMgo1fn&1Ie@(+5vkrD7~=A9GrW26U_5zF~|HT5B&JkDT*@'
        'do<TEX$xJ&xpDf29Y}cNtTu}G%we3zy2K~AdoWA_^DJ70V)DDRDii9rdfpLx;D~t0IMfYO-)b6PB0TSvg!jaR0(ndw5gv3kr6(|l#nxFwEn=Wy&qDmOn6rM0'
        'yVu4@h)06=JUO-v16^o!>QXda!W>O;NjCBxt+yRrjtoa<HrP8sc}80YG7`Q+$=v!=dddNC1pC&KW<fr+$2eVDr-KsTiQ>ncrdM(M(OFJgA0OS5Fde)hg&@}7'
        'wi?|-)5&ababG%W&~Y{cZL50U^z0=G!wsSWW6_}_>MY7vHSD;Q;6@Oh7pSjTV%_@J=QXe!=Lxeo<P}GBPu>{spy6qpc9&_zjYs5^)lMUL?OVk<(D1~yI68^$'
        'MdSfR1pJ;EJl)aQ9*(woo)=h0Ib-&0y*mB6)OJ^CffrW?hGRwtjdFCBN`ExU^%B!NORQry6Zb4nJdaHN6HqQV!T7>?u;T2k;j_efN6+FoiD={eowCXR>{+kU'
        'ChzN+w-<a9lX}c?BZ8xb<2z{8-^DffEHKXiTM>NVGl_0b1oT)-REt8lCGYlaK{}6@OFZeVDufa0iuH?$eAn4UdiBg*JF$C;#p-Em_U*E7a|W-DR}3g8(Jh0}'
        '59p%*Ynb|$u^x~khobq8qx0jloV|sk=dK+%1I}6?@?g(|_|phJurW?T9Cq3=axDvXpsOp@MA73;1Tt(ri^Xqz16sT969QQ5K8ic=;$~}oo(}KmWVS%OIERNa'
        '02ch2yj$Zm&R*E<7q3rq5cgu$kMp{;`3{uUq}dv)Y40+%^Vo~=1kQU;64x;>T8>j#t<GCFAKJTU?3m+9J+xkTb_%DCbS5b8Ra~Vc79YLXzE(kQ(?~~o1noJ#'
        'S;lA&=3HKy2`5526c?nExOpoBP|Lfd;Id)B{{*CC(6d4!Ctlx^J4>5?yxt=U{}F}%M5ap_y(YXpTco%$nT%InnTE5u(CWrhh-|lBM!;B!b366=K&U^sjVsl>'
        '7M~w;dfst|GWkv9vIXa&_C8V`-#F2#-ZwpMubco}iyU7irrq8*sdaQ^^6~SRaj6;!&=tzr8Gj}Y?__$f1>7SWl=!~+Onx0U@F|&mPX<}*xJ*mA&RYDMW-rmA'
        'C05o(Z?8MF>$m}!tBm)?I%^kU&cWXP-mwXTvY3^_>;7auh$r*(etH`wFE7^5U#w46xR``2l(%7eF?${^)~Ci?EDrR!7!?=gY<f}VVK^%@d1^J7&w8<u<#_i#'
        'ohPf_uTS=wjw(UOx<A=yIGs)Ux8-O_=lXgo1@niO%i(N$vC^7!tjv>HIT}_P94FIh$mPOpG7sAZZ^nZ#3;kj==}*HTWbquMS$J{3-1CrqvUr;Orum!XMQnbs'
        'ZV8?-TY+DWyp}l3C==d+H45#8$z(KHoJ_G9{)Z<k^|uXePFSiI9F)UPq|iwCv@9f_2Zd7kck;6TSwA1$B<1i<`AVhtrOF%43XtODSTv}cdN(IHi5SRu&1b8s'
        'R>wH4%gsiEFiD2l;*6*8jxrUFWTRZh^+x_3^pE6DrHXsSgkAmc>AaMRgEZe4!fqFJ70F<_DHUFf7u?-8dhg7s>bq)0Gln6VMA@`kG!?}-pGeoUIAGh$*I_7>'
        '5AI%^E{?%k8MH4R3Q~)mSjxpx*5ZBI*pHP4CQ-9yFUMi2qSM2=yR7z3efNmC*N+DhQ&H@29VY!p3*1+|icu(%av*}TAZ}w}?%bVE!d*R_52y3-cr;l`$M*V7'
        'm^~lGOTDe+_qQW7?I&WDR!Ua2b{kEU>$BMXel)bpE>&gzKn1LndyMF47aqG;ef&n$Y+<RY=5k?OcO1-ios26rRz+l`pwgtckg7VDLm908^m&5D#_>zCLZyi|'
        'sqqB|K#zG+r1Dp@%TsN$+>p&OQ#hxMEz-cw=ZLK0B5b2Vud3_YYHfz#RR%6C9BZa5gq*Zhx=2!!3N`{?WNE^g^PG5_r385b5-3sXNvGRt#T$u<tkj&6cSV+4'
        'OPLEcEFhLmgM`)`I8nx!#Mz+GX-;jS67j*Q$srVZZqkBqQ}ZO;mf=^GniWW(;?u-x;>@OLu970?A|#fi7K5oOI45y4Ayb(JpHQ0Tu0Y^C$!+d?TUE`&w%)CN'
        'e*drE{P6d0{`>7Wum1AutE(UW^QRyF`ukUZ{O5On`|Z`$cmMwCyD$In>dW7K|Mfqvu0B)}HeOwglW~|_T`ALF4#TtY%To@)8+556YFn?d>Ru*e#->ogWvU3N'
        'MWn)~AqUhfrY2ELdC<zS@IO&OB|0-9xHuugB7b~>?ri|W(y=Y{d)2!j!Umk>B9khUj&bS&=Q>TKAMxeK!KosXn9XNMaia~IkWt_wp88^RYJ2xgWs)c3*&PWj'
        'GFNZ}z#vRPm2u{svC1VGKoCXBgx*}|-V2L7#bhXCM#a4yX(8>WTL~2tS>A*d^r$v*sv+(z>K~LhrPu_qq{Dpab+%Y!_IwhO#np|~8;aJ9#`0wO*@EqT!2pRE'
        ')tBP=`r$>$<||WIg#yKVFo^JN33-z1h*_fkMQW;Ce)o<MTNZux@l@)2jU!yTlGh@XFi6JJc=F|jDlwB1j9`pR<Ea+3&BXPt=VFP=s<1qIP}v&h^nN1nXL3^x'
        '%V{M0gYtzm_TI`nzQ6FS{htScM>q48>8}O?%TqrW$f+{2YlF8KzXuq6<>DVgv`wh=a2Qs%4ufl}!Uuu2RoT};w>@BF7lPV}qjsRF*I}yrQRQPGugl$i91d<6'
        'yAKo|M&4@y;-fI}wS9dI5w33U1CDF;dK5mc3hV@tl`{9C<m%QVfO6gXQ(@)9kvQbw-ZlS+VxpdpW?K{Z>f5ir|MS=Hz9%;7-Ib_{`js~VSmoJ;8GLsAS?{r='
        '!P2~LB;qC+k7Eu&jA&Vu8`H4Bmv6r%fBpygOfi-'
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-jHz0vG)siwFpo!r^KH|8R0?ZDDL*FfcJLYIARH0EC#)N*qBDMc)JY2ia#6rn<VTy8RWAuptrzV}ij&BK~{KQ>^83=51YW&ET9<wbS)-I2|AFj$iL@e;=-{'
        'Uk-N<-)^4|R~Osm#o^)j<M!?2;rV*IIlTRSI^IA1`{L8~d3(M5pS6;;lC>IbCED<^Ub2qaUa}ptqhtqWqhy2rwJg!Z%g&OWblFv+i$PRsR<WIj&#)O^x{@<S'
        'XO*2XJgfAK@mb|(gPxwf2Y5R3_&l2>iyqr7*@oFwvX1?+l`KDrW+jXdqP3Dmlbe@pVz!qos@&d_`}5`d<IksGJENtADB%f{q5}D}DJt05wnRy%oA@RwkeHjO'
        'KyKbd1=4dD70A%Ls90E`s2g^oOX`T-751Ge<qEuEf4Ty1NWLrbJhi$)Z^*tY_J;7gf^SH_EBc1`yTacPe^>Y$;_tHSvF*E}-;jP+^c&J2ihe`-L(y+Ye<=D5'
        '=?_J}A^oA~H>5uledn1!6n;niL*aMCKjhTsu|E`lNB*Js`_4<J62MV_Py#p#5J~_?0YVAjC_pFyItvg=fQ|x$5}>01p#<pI{~>?&k$)=w9s55O{?2C)g}?I|'
        'Bo+UT{8RDo$UhbTf#W|F{(<;Y;U9=U75>5fpNjuL{!_m9A^)lPkKhBP5@2BePsM*A|Ec&7<UbYvK>kzl4?dnwB|xA6Qwb2*|5Nb~<i8aEK>ka<_%r{d_y_V|'
        'ihoSLjS?VGfTaXT{sCCZfW!%~lmLkWEG0mq080swD1dFsfaI;krWDBF8hQFlu2Bx;<QnBbF0N4$Oy0(9N`lE-nN3+RcXm~q@?bjONQp361XChReibxRCd}9='
        'QYy^cDU!PYcEOYjb7x6uN`|$wVm4*N+Syr}(qZwk&Xf&{Z7^lS+F4^ZrNiR6(3A~p$A+eCSi**z*N-3m0ssL2{{sN=4NyxE7ytm-277n'
    ),
}

def _define_chance_cover_check():
    global np, math, check_canonical, sparse_inputs
    """Original service covering and chance constraints from sparse binary row indices."""
    import math
    import numpy as np


    def sparse_inputs(d):
        def rows(name,width,count):
            source=d[name]
            if len(source)!=count:raise ValueError('Row count disagreement at '+name)
            out=[]
            for row in source:
                if any(type(i)!=int or not 0<=i<width for i in row) or len(set(row))!=len(row):raise ValueError('Invalid incidence at '+name)
                out.append(tuple(sorted(row)))
            return out
        action_rows=rows('action_indices_by_component',d['n'],d['m'])
        xi=rows('required_components_by_scenario',d['m'],d['s']);p=d['p']
        if len(p)!=len(xi) or len(d['c'])!=d['n'] or any(not math.isfinite(u) or u<0 for u in p) or abs(math.fsum(p)-1)>1e-7:
            raise ValueError('Invalid probability or action cost dimensions')
        weights={};group_id={};lift=np.empty(len(xi),dtype=np.int32)
        for i,(pattern,weight) in enumerate(zip(xi,p)):
            if pattern not in group_id:
                group_id[pattern]=len(group_id);weights[pattern]=[]
            weights[pattern].append(weight);lift[i]=group_id[pattern]
        grouped=list(group_id)
        return action_rows,xi,grouped,np.asarray([math.fsum(weights[k]) for k in grouped]),lift


    def check_canonical(data,candidate,tolerance=1e-5):
        try:
            a,xi,groups,p,lift=sparse_inputs(data);v=candidate['variables'];x=np.asarray(v['x'],dtype=float);covered=np.asarray(v['v'],dtype=float)
            if 'z' in v:
                z=np.asarray(v['z'],dtype=float);rows=xi;probs=data['p']
            elif v.get('group_order')=='first_appearance_in_input':
                z=np.asarray(v['z_groups'],dtype=float);rows=groups;probs=p
            else:
                supplied=v['scenario_groups'];z0=np.asarray(v['z_groups'],dtype=float)
                if len(z0)!=len(supplied):raise ValueError('Invalid group decision dimension')
                by_key={}
                for group,val in zip(supplied,z0):
                    if 'required_components' in group:k=tuple(sorted(group['required_components']))
                    else:k=tuple(i for i,w in enumerate(group['pattern']) if w)
                    if k in by_key:raise ValueError('Duplicate scenario group')
                    by_key[k]=val
                if set(by_key)!=set(groups):raise ValueError('Missing or additional scenario group')
                z=np.asarray([by_key[k] for k in groups]);rows=groups;probs=p
            if x.shape!=(data['n'],) or covered.shape!=(data['m'],) or z.shape!=(len(rows),):raise ValueError('Decision dimensions differ')
            worst=0.
            for vec in [x,covered,z]:
                if not np.isfinite(vec).all():raise ValueError('Nonfinite decision')
                worst=max(worst,np.max(-vec),np.max(vec-1),np.max(abs(vec-np.rint(vec))))
            for required,cov in zip(a,covered):
                worst=max(worst,cov-sum(x[j] for j in required))
            for ids,y in zip(rows,z):
                if not ids:worst=max(worst,abs(y-1))
                else:worst=max(worst,y-min(covered[i] for i in ids))
            mass=math.fsum(float(v)*float(q) for v,q in zip(z,probs));worst=max(worst,1-data['epsilon']-mass)
            obj=float(x@np.asarray(data['c'],dtype=float));given=candidate.get('objective_value')
            if given is not None:
                if not math.isfinite(given):raise ValueError('Nonfinite objective')
                worst=max(worst,abs(obj-given))
            return dict(passed=bool(worst<=tolerance),max_violation=float(worst),objective_recomputed=obj,probability_mass=mass,
                        original_scenarios=len(xi),distinct_patterns=len(groups),native_binary_variables=len(x)+len(covered)+len(groups),
                        native_rows=len(covered)+sum(map(len,groups))+1)
        except (ValueError,IndexError,KeyError,TypeError) as exc:
            return dict(passed=False,error=str(exc))


def _define_chance_cover_start():
    global heapq,math,cover_actions,lower_cost
    """Construct a low-cost feasible service design from the original action/scenario incidence."""
    import heapq
    import math


    def cover_actions(data):
        n,m=data['n'],data['m'];cost=data['c']
        incidence=data['action_indices_by_component'];scenarios=data['required_components_by_scenario']
        probs=data['p']
        if not scenarios or probs[0]<=0 or any(p!=probs[0] for p in probs) or any(not row for row in incidence):
            return None
        served=[[] for _ in range(n)]
        for i,options in enumerate(incidence):
            for j in options:served[j].append(i)
        if any(c<=0 for c in cost):return None
        queue=[(-len(nodes)/cost[j],cost[j],j) for j,nodes in enumerate(served) if nodes]
        heapq.heapify(queue);hits=[0]*m;chosen=[]
        while queue:
            stale,price,j=heapq.heappop(queue)
            fresh=sum(hits[i]==0 for i in served[j])
            if not fresh:continue
            ratio=-fresh/price
            if ratio>stale:
                heapq.heappush(queue,(ratio,price,j));continue
            chosen.append(j)
            for i in served[j]:hits[i]+=1
        if not all(hits):return None
        contacts=[[] for _ in range(m)]
        for t,needs in enumerate(scenarios):
            for i in needs:contacts[i].append(t)
        # Choosing one extra scenario at a floating-point boundary is safe for a start.
        import fractions
        target=fractions.Fraction.from_float(float(1-data['epsilon']))
        required=math.ceil(target/fractions.Fraction.from_float(float(probs[0])))
        slack=len(scenarios)-required
        def loss(j):
            return {s for i in served[j] if hits[i]==1 for s in contacts[i] if satisfied[s]}
        satisfied=bytearray([1])*len(scenarios)
        priorities=[]
        for j in chosen:
            lost=len(loss(j));priorities.append((-cost[j]/max(lost,1e-4),-cost[j],j))
        selected=bytearray(n)
        for j in chosen:selected[j]=1
        for _,_,j in sorted(priorities):
            affected=loss(j)
            if len(affected)>slack:continue
            for s in affected:satisfied[s]=0
            slack-=len(affected)
            for i in served[j]:hits[i]-=1
            selected[j]=0
        return dict(x=list(selected),v=[int(c>0) for c in hits],z=list(satisfied))


    def lower_cost(data):
        """Charge original action capacity to scenario incidences using exact rational costs."""
        costs=data['c'];incidence=data['action_indices_by_component'];requirements=data['required_components_by_scenario']
        if not requirements or data['p'][0]<=0 or any(p!=data['p'][0] for p in data['p']) or any(type(c)!=int or c<=0 for c in costs):
            return None
        # Integer micro-units round each charge down, so every inequality stays valid.
        scale=1000000
        occurrences=[0]*len(costs)
        for row in incidence:
            for j in row:occurrences[j]+=1
        charges=[min((costs[j]*scale//occurrences[j] for j in row),default=0) for row in incidence]
        remaining=[c*scale for c in costs]
        for options,charge in zip(incidence,charges):
            for j in options:remaining[j]-=charge
        frequencies=[0]*len(incidence)
        for req in requirements:
            for i in req:frequencies[i]+=1
        for i in sorted(range(len(incidence)),key=frequencies.__getitem__,reverse=True):
            row=incidence[i]
            if row and frequencies[i]:
                add=min(remaining[j] for j in row)
                charges[i]+=add
                for j in row:remaining[j]-=add
        assert min(remaining)>=0
        per_incidence=[v//max(1,n) for v,n in zip(charges,frequencies)]
        payments=sorted(sum(per_incidence[i] for i in row) for row in requirements)
        # Subtract only a roundoff guard for equal probabilities aggregated by the native model.
        # Using the actual input weight also covers normalized-within-tolerance submissions.
        import fractions
        target=fractions.Fraction.from_float(float(1-data['epsilon']))-fractions.Fraction(1,10**12)
        required=max(0,min(len(requirements),math.ceil(target/fractions.Fraction.from_float(float(data['p'][0])))))
        # Any satisfied scenario requires all its components. The sum charged to
        # each component is at most its price, and each action covers at most its cost in prices.
        return (sum(payments[:required])+scale-1)//scale


def _define_service_market():
    global market_data,certified_plan,math
    """Paired service districts, with competing offers that can cover different districts."""
    import math


    def market_data(rng, m):
        if m < 10 or m % 2:
            raise ValueError("The paired service district construction requires an even component count of at least ten")
        pairs = m // 2
        target = 4 * pairs // 5
        sites = list(range(m))
        rng.shuffle(sites)
        incidence = [[] for _ in sites]
        requirements = []
        for j in range(pairs):
            a, b = sites[2*j:2*j+2]
            incidence[a].append(j)
            incidence[b].append(j)
            requirements.extend(([a], [b], sorted((a, b))))
        costs = [2] * pairs
        for offset in (2, 3, 4):
            for i, a in enumerate(sites):
                j = len(costs)
                b = sites[(i+offset) % m]
                incidence[a].append(j)
                incidence[b].append(j)
                costs.append(rng.randint(2, 8))
        rng.shuffle(requirements)
        count = len(requirements)
        eps = 1 - (3 * target) / count
        x = [int(i < target) for i in range(len(costs))]
        v = [int(row[0] < target) for row in incidence]
        z = [int(all(v[i] for i in row)) for row in requirements]
        data = dict(n=len(costs), m=m, s=count, c=costs, epsilon=eps, p=[1/count]*count,
                    action_indices_by_component=incidence, required_components_by_scenario=requirements,
                    district_service_catalogue=dict(encoding='paired_sites_v1'))
        witness = dict(x=x, v=v, z=z)
        audit = dict(witness_feasible=sum(z)==3*target and min(min(row) for row in incidence)>=0,
                     perturbation_rejected=(sum(z)-1)/count<1-eps-1e-8,
                     test='Removing one covered incident violates the service probability target.')
        return data, witness, audit


    def certified_plan(data):
        # Reconstruct every property used in the objective proof from the original
        # physical incidence and probability arrays, even for third-party inputs.
        m, n = data['m'],data['n']
        offers, req = data['action_indices_by_component'],data['required_components_by_scenario']
        pairs = m//2
        if m%2 or n<pairs or len(offers)!=m or len(req)!=3*pairs or len(data['p'])!=len(req):
            raise ValueError('Invalid service district or scenario counts')
        counts=bytearray(n)
        by_pair=[[] for _ in range(pairs)]
        for i,row in enumerate(offers):
            if not row or row[0]>=pairs or any(j<pairs for j in row[1:]) or len(set(row))!=len(row):
                raise ValueError('Missing or ambiguous matched service offer')
            by_pair[row[0]].append(i)
            for j in row:
                counts[j]+=1
        if any(c!=2 for c in counts) or any(len(pair)!=2 for pair in by_pair):
            raise ValueError('An action does not cover exactly two physical sites')
        if len(data['c'])!=n or min(data['c'])<2 or any(v!=2 for v in data['c'][:pairs]):
            raise ValueError('Service cost certificate unavailable')
        if any(q!=1/len(req) for q in data['p']):
            raise ValueError('Incident events must be equiprobable for this certificate')
        singles=bytearray(m); duals=bytearray(pairs)
        for row in req:
            if len(row)==1:singles[row[0]]+=1
            elif len(row)==2 and row[0]!=row[1] and offers[row[0]][0]==offers[row[1]][0]:
                duals[offers[row[0]][0]]+=1
            else:raise ValueError('Unknown incident condition')
        if not all(v==1 for v in singles) or not all(v==1 for v in duals):
            raise ValueError('Incident coverage structure differs')
        required=math.ceil((1-data['epsilon']-1e-12)*len(req))
        if not 0<required<=len(req) or required%3:
            raise ValueError('The target cannot be covered by full districts exactly')
        target=required//3
        x=[int(i<target) for i in range(n)]
        v=[int(row[0]<target) for row in offers]
        # Covered nodes contribute one singleton and at most half a paired event.
        # An action reaches two nodes, hence buys at most three satisfied incidents.
        return dict(x=x,v=v),2*target


_COMPONENTS = {
    'solver_code/service_market.py':_define_service_market,
    'solver_code/chance_cover_start.py': _define_chance_cover_start,
    'solver_code/chance_cover_check.py': _define_chance_cover_check,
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
