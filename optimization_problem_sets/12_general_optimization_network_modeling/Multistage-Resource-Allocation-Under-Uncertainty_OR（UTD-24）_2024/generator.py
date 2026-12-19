#!/usr/bin/env python3
"""P0082: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0082'
_SOURCE_MANIFEST = {'id': 'P0082', 'solver': 'solver_code/solver.py'}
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
        _template_json=embedded_data_json, _template_files=_template_files,
        _reference_tune=_reference_tune, _reference_search=_reference_search)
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

    """Multistage scenario-tree allocations with state balance and shared resource caps."""
    def tree_arrays(data):
        import numpy as np
        spec=data['scenario_tree']
        if spec['encoding']!='full_binary_pcg64_shared_resources' or data['model_variant']!='baseline':
            raise ValueError('Unexpected tree encoding')
        stages=data['stages'];seed=spec['seed'];rng=np.random.Generator(np.random.PCG64(seed));arrays=[];previous=None
        for t,stage in enumerate(stages):
            nn=1<<t;dim=t+3
            if stage['id']!=f'T{t}' or [x['name'] for x in stage['variables']]!=[f'x{i}' for i in range(dim)] or any((v['lb'],v['ub'],v['vtype'])!=(0,7,'INTEGER') for v in stage['variables']):
                raise ValueError('Invalid indexed tree variables')
            policy=rng.integers(1,6,(nn,dim),dtype=np.int16)
            coeff=rng.integers(1,4,(nn,dim),dtype=np.int16)
            objective=rng.integers(1,10,(nn,dim),dtype=np.int16)
            rhs=np.sum(policy*coeff,axis=1,dtype=np.int32)
            if previous is not None:rhs-=np.repeat(previous.sum(axis=1,dtype=np.int32),2)
            # Every overlap pair is a physical shared local resource. Random positive
            # weights retain the calibration method of measuring its use at the witness.
            left=rng.integers(1,4,(nn,dim-2),dtype=np.int16)
            right=rng.integers(1,4,(nn,dim-2),dtype=np.int16)
            pair_rhs=left*policy[:,:dim-2]+right*policy[:,1:dim-1]
            parity=(np.arange(nn)[:,None]+np.arange(dim))%2==0
            parity_cap=(policy*parity).sum(axis=1,dtype=np.int32)
            arrays.append((policy,coeff,objective,rhs,left,right,pair_rhs,parity,parity_cap));previous=policy
        return arrays

    def make_tree(rng,size):
        if not 10<=size<=19:raise ValueError('Use between ten and nineteen large scenario-tree stages')
        stages=[dict(id=f'T{t}',variables=[dict(name=f'x{j}',lb=0,ub=7,vtype='INTEGER') for j in range(t+3)]) for t in range(size)]
        data=dict(model_variant='baseline',stages=stages,scenario_tree=dict(encoding='full_binary_pcg64_shared_resources',seed=rng.getrandbits(63)))
        return data,dict(policy_rule='Integer draws per history, replayed before original state balances and local limits are calibrated'),dict(tree_nodes=2**size-1,branching_factor=2,histories_at_final_stage=2**(size-1))

    def tree_blocks(data):
        import numpy as np
        arrays=tree_arrays(data);offset=0;blocks=[]
        for t,row in enumerate(arrays):
            nn,dim=row[0].shape;count=nn*dim
            indices=np.arange(offset,offset+count,dtype=np.int32).reshape(nn,dim)
            blocks.append(indices);offset+=count
        return arrays,blocks,offset

    def check_tree(data,candidate,tol=1e-5):
        import numpy as np
        arrays,blocks,n=tree_blocks(data);named=candidate['decision_values']
        if len(named)!=n:raise ValueError('All scenario-tree decisions are required')
        previous=None;res=dict(integrality=0.,lower=0.,upper=0.,state=0.,parity_cap=0.,shared_resource=0.);cost=0.
        for t,row in enumerate(arrays):
            _,coef,obj,rhs,left,right,pair_rhs,parity,parity_cap=row;nn,dim=coef.shape
            values=np.fromiter((named[f'x[N{t}_{j},x{k}]'] for j in range(nn) for k in range(dim)),dtype=float,count=nn*dim).reshape(nn,dim)
            if not np.isfinite(values).all():raise ValueError('Nonfinite allocation')
            state=np.sum(coef*values,axis=1)
            if previous is not None:state-=np.repeat(previous.sum(axis=1),2)
            for key,v in [('integrality',abs(values-np.rint(values))),('lower',-values),('upper',values-7),
                          ('state',abs(state-rhs)),('parity_cap',(values*parity).sum(axis=1)-parity_cap),
                          ('shared_resource',left*values[:,:dim-2]+right*values[:,1:dim-1]-pair_rhs)]:
                res[key]=max(res[key],float(np.max(v,initial=0)))
            cost+=float(np.sum(obj*values))/nn;previous=values
        res['objective']=abs(cost-float(candidate.get('objective_value',cost)))
        return dict(passed=max(res.values())<=tol,variables=n,constraints=n,residuals=res,objective_recomputed=cost,method='all_history_balance_and_capacity_checks')

    def improve_tree_policies(arrays):
        """Integer exchanges preserve every state balance, local limit and child dependency."""
        import numpy as np
        updated=[]
        for t,(seed,A,c,rhs,left,right,b,parity,cap) in enumerate(arrays):
            x=seed.copy();nn,d=x.shape;slack=b-left*x[:,:d-2]-right*x[:,1:d-1];ps=cap-(parity*x).sum(axis=1)
            for _ in range(2):
                for i in range(d):
                    for j in range(d):
                        if i==j:continue
                        if t==len(arrays)-1:
                            gcd=np.gcd(A[:,i],A[:,j]);take=A[:,j]//gcd;give=A[:,i]//gcd
                            possible=(c[:,i]*take>c[:,j]*give)
                        else:
                            take=1;give=1;possible=(c[:,i]>c[:,j])&(A[:,i]==A[:,j])
                        move=np.where(possible,np.minimum(x[:,i]//take,(7-x[:,j])//give),0)
                        delta=give*parity[:,j].astype(np.int16)-take*parity[:,i].astype(np.int16)
                        move=np.minimum(move,np.where(delta>0,ps//np.maximum(1,delta),7))
                        affected={}
                        for k,scale in ((i,-take),(j,give)):
                            if k<d-2:affected[k]=affected.get(k,0)+scale*left[:,k]
                            if 0<k<d-1:affected[k-1]=affected.get(k-1,0)+scale*right[:,k-1]
                        for k,coef in affected.items():move=np.minimum(move,np.where(coef>0,slack[:,k]//np.maximum(1,coef),7))
                        x[:,i]-=move*take;x[:,j]+=move*give;ps-=move*delta
                        for k,coef in affected.items():slack[:,k]-=move*coef
            updated.append(x)
        return updated

    def tree_price_lower_bound(arrays):
        """Dualize every state balance; price local box bounds exactly by backward recursion."""
        import numpy as np
        child=None;lower=0.
        for t in range(len(arrays)-1,-1,-1):
            seed,A,c,rhs,*_=arrays[t];nn,d=c.shape
            eff=c.astype(float) if child is None else c+child.reshape(nn,2).mean(axis=1)[:,None]
            ratio=eff/A;order=np.argsort(ratio,axis=1)
            ref=(seed*A).sum(axis=1);cum=np.cumsum(7*np.take_along_axis(A,order,axis=1),axis=1)
            pos=(cum<ref[:,None]).sum(axis=1).clip(max=d-1)
            price=np.take_along_axis(ratio,order,axis=1)[np.arange(nn),pos]
            intercept=7*np.minimum(0.,eff-price[:,None]*A).sum(axis=1)
            lower+=float((price*rhs+intercept).mean());child=price
        allowance=1.e-10*(1+abs(lower))
        return dict(lower_bound=lower-allowance,method='backward history-balance dual multipliers with exact local integer-box lower envelopes',roundoff_allowance=allowance)


    def solve_tree(data):
        import os,time
        import numpy as np
        from scipy import sparse
        import gurobipy as gp
        started=time.monotonic();deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        arrays,blocks,n=tree_blocks(data);rr=[];cc=[];vv=[];rhs=np.empty(n);sense=np.full(n,b'<');cost=np.empty(n);initial=np.empty(n)
        def term(rows,cols,coef):
            r,c,x=np.broadcast_arrays(rows,cols,coef)
            rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(x.astype(float,copy=False).ravel())
        improved=improve_tree_policies(arrays);certificate=tree_price_lower_bound(arrays)
        for t,(indices,part) in enumerate(zip(blocks,arrays)):
            witness,coef,obj,balance,left,right,pair_rhs,parity,parity_cap=part;nn,dim=witness.shape
            state=indices[:,0];local=indices[:,1];pair=indices[:,2:]
            term(state[:,None],indices,coef)
            if t:term(state[:,None],np.repeat(blocks[t-1],2,axis=0),-1.)
            term(local[:,None],indices,parity)
            term(pair,indices[:,:dim-2],left);term(pair,indices[:,1:dim-1],right)
            rhs[state]=balance;rhs[local]=parity_cap;rhs[pair]=pair_rhs;sense[state]=b'='
            cost[indices]=obj/nn;initial[indices]=improved[t]
        matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(n,n)).tocsc()
        matrix.eliminate_zeros();del rr,cc,vv,arrays,blocks
        mem=memory_settings()
        with gp.Env(empty=True) as env:
            env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
            if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
            env.start()
            with gp.loadModel(env=env,numvars=n,numconstrs=n,obj=cost,ub=np.full(n,7.),vtype=np.full(n,b'I'),sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix;model.setAttr('Start',model.getVars(),initial)
                stages=[]
                if os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1":
                    _reference_tune(model)
                    (objective,x,count),native_bound,stages=_reference_search(model,None,deadline,gp)
                    native=count>0
                else:
                    model.Params.TimeLimit=max(0.,deadline-time.monotonic()-30)
                    model.optimize()
                    native=bool(model.SolCount)
                    x=np.asarray(model.getAttr('X')) if native else initial
                    objective=model.ObjVal if native else float(cost@x)
                    native_bound=model.ObjBound
                meta=dict(raw_status=model.Status,returned_native_incumbent=native,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,
                          host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
                meta['native_search_stages']=stages
                bound=max(certificate['lower_bound'],native_bound) if abs(native_bound)<gp.GRB.INFINITY else certificate['lower_bound']
        named={};offset=0
        for t,st in enumerate(data['stages']):
            for j in range(1<<t):
                for k in range(t+3):
                    v=x[offset];named[f'x[N{t}_{j},x{k}]']=int(v) if v==round(v) else float(v);offset+=1
        result=dict(status='optimal' if meta['raw_status']==2 and (not meta.get('native_search_stages') or objective==bound) else 'feasible_not_proven_optimal',model_variant='original_MSMIP_scenario_tree',decision_values=named,objective_value=objective,best_bound=bound,mip_gap=abs(bound-objective)/max(1.,abs(objective)),independent_bound=certificate,solver_metadata=meta)
        if not native:result['source_of_feasible_policy']='state-preserving integer exchanges of the calibrated shared-resource policy'
        result['validation']=check_tree(data,result)
        return result

    def generate(rng,size):
        if size>=10:return make_tree(rng,size)
        if not 2<=size<=9: raise ValueError("Choose 2..9 scenario-tree stages")
        stages=[];nodes=[];policy={}
        for t in range(size):
            stage=f"T{t}";dim=t+3
            var=[dict(name=f"x{j}",lb=0,ub=7,vtype="INTEGER") for j in range(dim)]
            stages.append(dict(id=stage,variables=var))
            for j in range(2**t):
                key=f"N{t}_{j}"; parent=f"N{t-1}_{j//2}" if t else None
                x=[rng.randint(1,5) for i in var];policy[key]=x
                coeff=[rng.randint(1,3) for i in var]
                prev=([-1]*len(policy[parent]) if parent else [])
                rhs=sum(a*b for a,b in zip(coeff,x))+(sum(a*b for a,b in zip(prev,policy[parent])) if parent else 0)
                local=[1 if (i+j)%2==0 else 0 for i in range(dim)]
                nodes.append(dict(id=key,parent=parent,stage=stage,probability=1/(2**t),A=[coeff],B=[prev],b=[rhs],
                    objective=[rng.randint(1,9) for i in var],local_constraints=[dict(coefficients=local,sense="<=",rhs=sum(a*b for a,b in zip(local,x)))]))
        return dict(model_variant="baseline",stages=stages,scenario_tree={"nodes":nodes}),dict(policy=policy),dict(
            tree_nodes=len(nodes),binding_local_caps=len(nodes),changing_one_positive_coefficient_violates_state_equation=True)

    if __name__=="__main__":
        run("P0082",{"small":2,"medium":4,"large":17},generate,"number of scenario-tree stages")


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
            json.dump(value, fh, ensure_ascii=False, indent=2, allow_nan=False)

    def run(pid, sizes, generate, size_name):
        parser = argparse.ArgumentParser(description=f"Generate and solve {pid} benchmark instances.")
        parser.add_argument("--scale", choices=list(sizes))
        parser.add_argument("--size", type=int, help=size_name)
        parser.add_argument("--seed", type=int, default=20261112)
        parser.add_argument("--out", type=Path, help="Fresh output directory for one case, or a batch parent")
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
            seed = args.seed if args.scale else args.seed + int(pid[1:]) * 100 + i
            size = args.size or sizes[scale]
            folder = destination if args.scale and args.out else destination / (f"{scale}-{seed}" if args.scale else f"I{i+1:03}")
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
            elif pid == "P0429":
                with tempfile.TemporaryDirectory() as invocation:
                    input_path = Path(invocation) / "instance.json"
                    output_path = Path(invocation) / "solution.json"
                    file_json(input_path, data)
                    _inline_subprocess_run([sys.executable, str(entry), "--instance", str(input_path), "--output", str(output_path), "--time-limit", "120"], check=True)
                    result = json.loads(output_path.read_text(encoding="utf-8"))
            elif pid in ("P0414","P0213","P0353","P0363","P0183"):
                result = module.solve(data,120)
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

    """Multistage scenario-tree allocations with state balance and shared resource caps."""
    def tree_arrays(data):
        import numpy as np
        spec=data['scenario_tree']
        if spec['encoding']!='full_binary_pcg64_shared_resources' or data['model_variant']!='baseline':
            raise ValueError('Unexpected tree encoding')
        stages=data['stages'];seed=spec['seed'];rng=np.random.Generator(np.random.PCG64(seed));arrays=[];previous=None
        for t,stage in enumerate(stages):
            nn=1<<t;dim=t+3
            if stage['id']!=f'T{t}' or [x['name'] for x in stage['variables']]!=[f'x{i}' for i in range(dim)] or any((v['lb'],v['ub'],v['vtype'])!=(0,7,'INTEGER') for v in stage['variables']):
                raise ValueError('Invalid indexed tree variables')
            policy=rng.integers(1,6,(nn,dim),dtype=np.int16)
            coeff=rng.integers(1,4,(nn,dim),dtype=np.int16)
            objective=rng.integers(1,10,(nn,dim),dtype=np.int16)
            rhs=np.sum(policy*coeff,axis=1,dtype=np.int32)
            if previous is not None:rhs-=np.repeat(previous.sum(axis=1,dtype=np.int32),2)
            # Every overlap pair is a physical shared local resource. Random positive
            # weights retain the calibration method of measuring its use at the witness.
            left=rng.integers(1,4,(nn,dim-2),dtype=np.int16)
            right=rng.integers(1,4,(nn,dim-2),dtype=np.int16)
            pair_rhs=left*policy[:,:dim-2]+right*policy[:,1:dim-1]
            parity=(np.arange(nn)[:,None]+np.arange(dim))%2==0
            parity_cap=(policy*parity).sum(axis=1,dtype=np.int32)
            arrays.append((policy,coeff,objective,rhs,left,right,pair_rhs,parity,parity_cap));previous=policy
        return arrays

    def make_tree(rng,size):
        if not 10<=size<=19:raise ValueError('Use between ten and nineteen large scenario-tree stages')
        stages=[dict(id=f'T{t}',variables=[dict(name=f'x{j}',lb=0,ub=7,vtype='INTEGER') for j in range(t+3)]) for t in range(size)]
        data=dict(model_variant='baseline',stages=stages,scenario_tree=dict(encoding='full_binary_pcg64_shared_resources',seed=rng.getrandbits(63)))
        return data,dict(policy_rule='Integer draws per history, replayed before original state balances and local limits are calibrated'),dict(tree_nodes=2**size-1,branching_factor=2,histories_at_final_stage=2**(size-1))

    def tree_blocks(data):
        import numpy as np
        arrays=tree_arrays(data);offset=0;blocks=[]
        for t,row in enumerate(arrays):
            nn,dim=row[0].shape;count=nn*dim
            indices=np.arange(offset,offset+count,dtype=np.int32).reshape(nn,dim)
            blocks.append(indices);offset+=count
        return arrays,blocks,offset

    def check_tree(data,candidate,tol=1e-5):
        import numpy as np
        arrays,blocks,n=tree_blocks(data);named=candidate['decision_values']
        if len(named)!=n:raise ValueError('All scenario-tree decisions are required')
        previous=None;res=dict(integrality=0.,lower=0.,upper=0.,state=0.,parity_cap=0.,shared_resource=0.);cost=0.
        for t,row in enumerate(arrays):
            _,coef,obj,rhs,left,right,pair_rhs,parity,parity_cap=row;nn,dim=coef.shape
            values=np.fromiter((named[f'x[N{t}_{j},x{k}]'] for j in range(nn) for k in range(dim)),dtype=float,count=nn*dim).reshape(nn,dim)
            if not np.isfinite(values).all():raise ValueError('Nonfinite allocation')
            state=np.sum(coef*values,axis=1)
            if previous is not None:state-=np.repeat(previous.sum(axis=1),2)
            for key,v in [('integrality',abs(values-np.rint(values))),('lower',-values),('upper',values-7),
                          ('state',abs(state-rhs)),('parity_cap',(values*parity).sum(axis=1)-parity_cap),
                          ('shared_resource',left*values[:,:dim-2]+right*values[:,1:dim-1]-pair_rhs)]:
                res[key]=max(res[key],float(np.max(v,initial=0)))
            cost+=float(np.sum(obj*values))/nn;previous=values
        res['objective']=abs(cost-float(candidate.get('objective_value',cost)))
        return dict(passed=max(res.values())<=tol,variables=n,constraints=n,residuals=res,objective_recomputed=cost,method='all_history_balance_and_capacity_checks')

    def improve_tree_policies(arrays):
        """Integer exchanges preserve every state balance, local limit and child dependency."""
        import numpy as np
        updated=[]
        for t,(seed,A,c,rhs,left,right,b,parity,cap) in enumerate(arrays):
            x=seed.copy();nn,d=x.shape;slack=b-left*x[:,:d-2]-right*x[:,1:d-1];ps=cap-(parity*x).sum(axis=1)
            for _ in range(2):
                for i in range(d):
                    for j in range(d):
                        if i==j:continue
                        if t==len(arrays)-1:
                            gcd=np.gcd(A[:,i],A[:,j]);take=A[:,j]//gcd;give=A[:,i]//gcd
                            possible=(c[:,i]*take>c[:,j]*give)
                        else:
                            take=1;give=1;possible=(c[:,i]>c[:,j])&(A[:,i]==A[:,j])
                        move=np.where(possible,np.minimum(x[:,i]//take,(7-x[:,j])//give),0)
                        delta=give*parity[:,j].astype(np.int16)-take*parity[:,i].astype(np.int16)
                        move=np.minimum(move,np.where(delta>0,ps//np.maximum(1,delta),7))
                        affected={}
                        for k,scale in ((i,-take),(j,give)):
                            if k<d-2:affected[k]=affected.get(k,0)+scale*left[:,k]
                            if 0<k<d-1:affected[k-1]=affected.get(k-1,0)+scale*right[:,k-1]
                        for k,coef in affected.items():move=np.minimum(move,np.where(coef>0,slack[:,k]//np.maximum(1,coef),7))
                        x[:,i]-=move*take;x[:,j]+=move*give;ps-=move*delta
                        for k,coef in affected.items():slack[:,k]-=move*coef
            updated.append(x)
        return updated

    def tree_price_lower_bound(arrays):
        """Dualize every state balance; price local box bounds exactly by backward recursion."""
        import numpy as np
        child=None;lower=0.
        for t in range(len(arrays)-1,-1,-1):
            seed,A,c,rhs,*_=arrays[t];nn,d=c.shape
            eff=c.astype(float) if child is None else c+child.reshape(nn,2).mean(axis=1)[:,None]
            ratio=eff/A;order=np.argsort(ratio,axis=1)
            ref=(seed*A).sum(axis=1);cum=np.cumsum(7*np.take_along_axis(A,order,axis=1),axis=1)
            pos=(cum<ref[:,None]).sum(axis=1).clip(max=d-1)
            price=np.take_along_axis(ratio,order,axis=1)[np.arange(nn),pos]
            intercept=7*np.minimum(0.,eff-price[:,None]*A).sum(axis=1)
            lower+=float((price*rhs+intercept).mean());child=price
        allowance=1.e-10*(1+abs(lower))
        return dict(lower_bound=lower-allowance,method='backward history-balance dual multipliers with exact local integer-box lower envelopes',roundoff_allowance=allowance)


    def solve_tree(data):
        import os,time
        import numpy as np
        from scipy import sparse
        import gurobipy as gp
        started=time.monotonic();deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        arrays,blocks,n=tree_blocks(data);rr=[];cc=[];vv=[];rhs=np.empty(n);sense=np.full(n,b'<');cost=np.empty(n);initial=np.empty(n)
        def term(rows,cols,coef):
            r,c,x=np.broadcast_arrays(rows,cols,coef)
            rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(x.astype(float,copy=False).ravel())
        improved=improve_tree_policies(arrays);certificate=tree_price_lower_bound(arrays)
        for t,(indices,part) in enumerate(zip(blocks,arrays)):
            witness,coef,obj,balance,left,right,pair_rhs,parity,parity_cap=part;nn,dim=witness.shape
            state=indices[:,0];local=indices[:,1];pair=indices[:,2:]
            term(state[:,None],indices,coef)
            if t:term(state[:,None],np.repeat(blocks[t-1],2,axis=0),-1.)
            term(local[:,None],indices,parity)
            term(pair,indices[:,:dim-2],left);term(pair,indices[:,1:dim-1],right)
            rhs[state]=balance;rhs[local]=parity_cap;rhs[pair]=pair_rhs;sense[state]=b'='
            cost[indices]=obj/nn;initial[indices]=improved[t]
        matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(n,n)).tocsc()
        matrix.eliminate_zeros();del rr,cc,vv,arrays,blocks
        mem=memory_settings()
        with gp.Env(empty=True) as env:
            env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
            if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
            env.start()
            with gp.loadModel(env=env,numvars=n,numconstrs=n,obj=cost,ub=np.full(n,7.),vtype=np.full(n,b'I'),sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix;model.setAttr('Start',model.getVars(),initial)
                stages=[]
                if os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1":
                    _reference_tune(model)
                    (objective,x,count),native_bound,stages=_reference_search(model,None,deadline,gp)
                    native=count>0
                else:
                    model.Params.TimeLimit=max(0.,deadline-time.monotonic()-30)
                    model.optimize()
                    native=bool(model.SolCount)
                    x=np.asarray(model.getAttr('X')) if native else initial
                    objective=model.ObjVal if native else float(cost@x)
                    native_bound=model.ObjBound
                meta=dict(raw_status=model.Status,returned_native_incumbent=native,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,
                          host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
                meta['native_search_stages']=stages
                bound=max(certificate['lower_bound'],native_bound) if abs(native_bound)<gp.GRB.INFINITY else certificate['lower_bound']
        named={};offset=0
        for t,st in enumerate(data['stages']):
            for j in range(1<<t):
                for k in range(t+3):
                    v=x[offset];named[f'x[N{t}_{j},x{k}]']=int(v) if v==round(v) else float(v);offset+=1
        result=dict(status='optimal' if meta['raw_status']==2 and (not meta.get('native_search_stages') or objective==bound) else 'feasible_not_proven_optimal',model_variant='original_MSMIP_scenario_tree',decision_values=named,objective_value=objective,best_bound=bound,mip_gap=abs(bound-objective)/max(1.,abs(objective)),independent_bound=certificate,solver_metadata=meta)
        if not native:result['source_of_feasible_policy']='state-preserving integer exchanges of the calibrated shared-resource policy'
        result['validation']=check_tree(data,result)
        return result

    def solve(data):
        if data.get('scenario_tree',{}).get('encoding')=='full_binary_pcg64_shared_resources':
            return solve_tree(data)
        import time as _budget_time
        data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
        if data.get("model_variant","baseline") not in ("baseline","deterministic_equivalent"):
            raise ValueError("This solver returns the core policy, not a LDDR bound")
        stages=data["stages"];order=unique([s["id"] for s in stages],"stages")
        spec={str(s["id"]):s["variables"] for s in stages}
        for stage,variables in spec.items():unique([v["name"] for v in variables],"variable names")
        raw=data["scenario_tree"]["nodes"]
        ids=unique([n["id"] for n in raw],"node ids")
        nodes={str(n["id"]):n for n in raw}
        children={i:[] for i in ids};roots=[]
        for i,n in nodes.items():
            if str(n["stage"]) not in order:raise ValueError("Unknown stage")
            n["probability"]=number(n["probability"],"unconditional probability",0,strict=True)
            parent=n.get("parent")
            if parent is None:roots.append(i)
            else:
                parent=str(parent)
                if parent not in nodes:raise ValueError("Unknown parent")
                if order.index(str(n["stage"]))!=order.index(str(nodes[parent]["stage"]))+1:
                    raise ValueError("Every edge must connect consecutive stages")
                children[parent].append(i)
        if len(roots)!=1 or str(nodes[roots[0]]["stage"])!=order[0] or abs(nodes[roots[0]]["probability"]-1)>1e-9:
            raise ValueError("One deterministic root of probability one is required")
        for i,n in nodes.items():
            if children[i]:
                if abs(sum(nodes[j]["probability"] for j in children[i])-n["probability"])>1e-9:
                    raise ValueError("Children probabilities must sum to parent probability")
            elif str(n["stage"])!=order[-1]:raise ValueError("Leaf before final stage")
        model=gp.Model("P0082_original_MSMIP")
        model.Params.OutputFlag=0
        x={}
        for i,n in nodes.items():
            st=spec[str(n["stage"])];bounds=n.get("bounds",{})
            for k,v in enumerate(st):
                lb=bounds.get("lb",[v2.get("lb") for v2 in st])[k]
                ub=bounds.get("ub",[v2.get("ub") for v2 in st])[k]
                typ=str(n.get("types",[v2.get("vtype","C") for v2 in st])[k]).upper()
                types={"B":GRB.BINARY,"BINARY":GRB.BINARY,"I":GRB.INTEGER,"INTEGER":GRB.INTEGER,"C":GRB.CONTINUOUS,"CONTINUOUS":GRB.CONTINUOUS}
                if typ not in types:raise ValueError("Unknown variable type")
                lo=-GRB.INFINITY if lb is None else number(lb,"lb")
                hi=GRB.INFINITY if ub is None else number(ub,"ub")
                x[i,k]=model.addVar(lb=lo,ub=hi,vtype=types[typ],name=f"x[{i},{v['name']}]")
        def vector(raw,size,label):
            if len(raw)!=size:raise ValueError(label+" has wrong dimension")
            return [number(v,label) for v in raw]
        objective=gp.LinExpr()
        obj_coeff={}
        for i,n in nodes.items():
            size=len(spec[str(n["stage"])])
            c=vector(n.get("objective",n.get("c",[])),size,"c")
            obj_coeff[i]=c
            objective+=n["probability"]*gp.quicksum(c[k]*x[i,k] for k in range(size))
            a=n.get("A",[]);b=n.get("b",[])
            if len(a)!=len(b):raise ValueError("A,b row mismatch")
            for r,(row,rhs) in enumerate(zip(a,b)):
                av=vector(row,size,"A")
                expr=gp.quicksum(av[k]*x[i,k] for k in range(size))
                if n.get("parent") is not None:
                    parent=str(n["parent"]);psize=len(spec[str(nodes[parent]["stage"])])
                    bv=vector(n["B"][r],psize,"B")
                    expr+=gp.quicksum(bv[k]*x[parent,k] for k in range(psize))
                model.addConstr(expr==number(rhs,"b"),name=f"state[{i},{r}]")
            rows=data.get("stage_constraint_sets",{}).get(str(n["stage"]),[])+n.get("local_constraints",n.get("X_constraints",[]))
            for r,row in enumerate(rows):
                cv=vector(row["coefficients"],size,"local coefficients")
                expr=gp.quicksum(cv[k]*x[i,k] for k in range(size))
                rhs=number(row["rhs"],"local rhs");sense=row["sense"]
                if sense=="<=":con=expr<=rhs
                elif sense==">=":con=expr>=rhs
                elif sense=="=":con=expr==rhs
                else:raise ValueError("Unknown constraint sense")
                model.addConstr(con,name=f"local[{i},{r}]")
        model.setObjective(objective,GRB.MINIMIZE)
        checked_optimize(model,data)
        result={"status":{2:"Optimal",3:"Infeasible",5:"Unbounded",9:"TimeLimit"}.get(model.Status,str(model.Status)),
                "objective_value":model.ObjVal if model.SolCount else None,
                "model_variant":"original_MSMIP_scenario_tree",
                "scope":"Exact for the input finite distribution; a sampled tree is only that sampled distribution"}
        if model.SolCount:
            result["policy"]={i:{v["name"]:x[i,k].X for k,v in enumerate(spec[str(n["stage"])])} for i,n in nodes.items()}
            rec=sum(n["probability"]*sum(obj_coeff[i][k]*result["policy"][i][v["name"]]
                for k,v in enumerate(spec[str(n["stage"])])) for i,n in nodes.items())
            result["verification"]={"independent_objective":rec,"objective_error":abs(rec-model.ObjVal),
                "passed":abs(rec-model.ObjVal)<=1e-5,"nonanticipativity":"one decision per history node"}
        result['validation']=getattr(model,'_full_constraint_validation',None)
        result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
        return result

    if __name__=="__main__":cli(solve)


# ========================================================================
# solver_code/solver_support.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_support():
    global CHECKS, Path, _ValidationPath, _validation, _validation_import, _validation_spec, checked_optimize, cli, json, math
    global number, sys, time, unique

    import json
    import math
    import time

    # Every coded constraint is checked; the accompanying review maps the complete TeX.
    from pathlib import Path as _ValidationPath
    import importlib.util as _validation_import
    _validation_spec=_inline_spec(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
    _validation=_validation_import.module_from_spec(_validation_spec)
    _validation_spec.loader.exec_module(_validation)

    import sys
    from pathlib import Path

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
        limit = max(0.001,min(3600,data.get("_constraint_check_deadline",time.monotonic()+3600)-time.monotonic()))
        model.Params.TimeLimit = limit
        model.Params.Threads = 2
        model.Params.OutputFlag = int(bool(data.get("solver_log", False)))
        model.optimize()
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
        if model.SolCount:
            report=_validation.audit_gurobi_model(model)
            model._full_constraint_validation=report
            info['full_constraint_validation']=report
            info['passed']=bool(report['passed']) and bool(info['passed'])
            if not info['passed']:raise ValueError('Complete coded-constraint validation failed: '+str(report.get('failed')))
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
    'instances/I001/large_1.json': (
        'c-rlqU2o$^dWG);<Ua_$?j5kI_?b;E66_)f5aePvcfr6=w>7g0+;+oucSaiQe~)Cl$FdHkmmHENS$+nKotYz%hh(v;IeZ_T_t$^?hsEOJ^X=8@`tsZIZoRyD'
        'xcH~V#mD9S>Uw>%y7=(;`TfK4=hgl0ga6t8>tgZi)8BTVtgrT8e{fG<e3Tw{^YQxd`>(cn{L;<x^J>54F9%ybesKM9CnrB7uhp-6H5{wo9yVVd_wpbA_1}N~'
        '_doyT;^ou7e=wc>XwG3Y=X5mZY&7S5H0NS8=W;aXYBXn;jAuRGD(1#p#@u-8m>X{)bK|XKZoH+;jklJ$@fI^T-fHHDTFt)y<Bw1O@cmHak<S0#N4m{ui{WOp'
        'wQw`qQn(pyCESd*5N<|W2REZFgPYM-!Oduk;AXr>y3Kfxber)W={Dm%(rw0jq}z=5NVgg9k!~~IBi&}aN4m{;k8~S9-fHGYd?p)jHS^=GW<DMH@jd+B$M@}M'
        'x5{?3J7qiCjj|o>PrdDEf9P#T`!jDl+8=q_(f-8Sj`j!McD%>;?Rbyx+wmUXx8ps&Z^wIl-;VeAz8&xJeLLRc`*ys?_w9I(@7wVn-?x6mXR`5Dv+*9^w|>0U'
        '%#XL4`SDgWKi+EQ$6L+(c&k}>tNPOZZ$Ca`M4whSyZ;ouy?nS^?Kgiuw2PbDtJnW+dT`9o|2=#2Y6W}(l8(uvo&M$S_T%#7`g;Aa*?sC>9rwlU$Nyb@dRTv3'
        'z5dVO#r}J#`*5U${8-6EDXSyJg-W(M7K-C-#JWn4zv8{@R*byvSiV!qcf6cbqFYt=5hh;tT)qfD9*)Dm9$)`g|FSq5Hk96!L*d60gY!`)$EyurfA{w5&DH(O'
        'L_S<ej>a^R<3Z^~c{QdrYxmJO1lb2lFUpCzb@(Uo#r{vt`{ObB?a$B;s1sLDEQ8m#pO)8`pKfpNAMTdxn+F-<UtixX7oTodKmD}+v|iPGw|?=ioBZ_}+jide'
        'we;iBS1#^XH}{Xvp8xzW7ssF7{cS&>`RjfB{X>_Vfq@!z+s-#bG4##AK)u<v^IRERhm&T1C$-KugA0A$4UE*N`|Ex;q(^tdiKopke_Pw{Pfq=p{`Y@;xz%c3'
        'wfW0aFWda<mu<_t)zi-fZ_d4iOMY<q(O-?;$|XNkMfh;6_+zEi7h&crxH23o`uZ=G-8L}NH-!3ntu(#mO<t170T+dRd}<YBKS92u?;7<@sN>b%J9tI-;T?`-'
        'oG%7XOxJ%irt2T{`XCJ@HJ*C&KGkR@kGx$^kM@*MIH3ST0fs^jDg~m!3q)_BC1^uv^Q<xSt#MOxb48~`ep7REaZ?YbP3z`*i`j_Bn|XAv*Og=3U5xT9Ji6aq'
        'Rgcx+HZQHr*N@$+%YGu&<)a@%>=h}7*8DC+3a_P<iu3Gv&$)a@e<>ngNpri#n+Llfu7@mpk<-j``Gto#Rbp-bmc(mKTFUcPpu9|Zney`7D`b?HDKArAro4<o'
        'c^PFvc^S2nN_iQLA`O)|ZZ0Z-@8YKB=HjLvOq*wUnd00#DF6;$US^bM>p^*0rol^jIZUCvy#HCR)?r1EpW1pYhB_(4O0iad;T+^UnS3Wr?J}_bQd;ZQPRrDy'
        'q*C_PVsVw(#bQ^Qh3X`i?-X*K%Zw5;C1y&@bFY$7Vy47QiJ1~J3MFQg1tn(GPAVm4Gzv9T<G8t~0=|oznwyK8dN6JJC1whA@3;t9P9>V2QJ$O!C1#lhFD2%5'
        'x+Uh+uKSi!P_B%AbNk==W(|JZt3lCvINt7Ur%Fw!+S|qALd)6m!|c-ArE{0r=T&Oqo(eM+W-82cFOpGVrov2xnF=!s6=swL6=u{<Divll>NFJNxVb0-zKffh'
        'n~R%zFfE?;)YRu9tO1sD>vxUEn|V-SmTB-(Va_H}VXkQ*tfkKeg;)KRuEtbn4T7r+aW5J)VU}`oFw4?ODo0bwSrx}cU#AV0(<bir)p4$-i!~KyD$G=v=UybE'
        '!c2vk3NsaE6e`Rp3o6X0om48!Xw+#a#&L5|1bi1aH8&SG^<dicZ!YR{@3;n7(&HPC!Fqg0Tw%^9Qen;;{9?H(<R{DeBWC$wu{KoJoNWCWambBs&ikJ%2dVp3'
        'c3WfJvlfEQ-qOycc8_ZPDRi3I*Gu<IBW5bhRG8;qB%{Jig_#O76=oDF%qR;g%&47ID$HoqX(+~Vb5R6*7dJIG7dQ1_+B_REQ=fY$HNcWK-*_Zcm|Iqu!=*b>'
        'VGgG%%>MFxjXCkf>%W>6nUf!?qhAT{l&m~ff@EH6T68Y^$+hqsj=$qmQPe#@Rtnil3**{)`6!ip@8x7aa;8DNN;!)>HLgbOxo5hS2(nRO4cGoewF|blFLOcP'
        'XOzy$yRV+V^O`%AdZd=pJE{6d#0J0*puj4iz(pLt_JWH*h0T~yQ3l`H`gVSUoR9JIN(LU^A#dtzDyh^AJifD8sTp{DTl&s(rDovqJ>xsAm3r!E3%;}P?R-=F'
        '5G%-r?`(a$-_>cn0G*!>Ko?3I2UCPi1Z|<=N`q<JV_Ztq3FTHvkc+0PxWZPHmUH4&DCMT7uE3hczi4oam<xhf$ajj$1{bRaTZxd%MwtVjL+Pr3&w<aiSHS1M'
        '=j<f|d@iyn4L*kgK8FH6hl&b5M~MvI9!q^0_#D2m;d43o9KNyPa~b#?zOmtRIrtpDvEg$Wpb@^&fkuPlbBrjyEj_^JWct0}b74aGoKR(jD5+3oHR)vnjAiG0'
        'itYC+Y+5Slo-|lX5;3nbo3Kj@gM+I*^E@+nI_2{A?uDV~1=}lfH7aNCN9jVP0xLZW-4FO2N>>GZ4t%b?0zL;mXD=DxbCFGH@HrIlITY|YR8;UeN@V!<Sn4Bv'
        '4qwvez~}HC*q8J<e53OveGcE~e5ap22Y7>TOOJ`+bBrjyJ@|sp$@F`{=h7*s&y}KNc6wQv8Wh)_Gb`-CwFabKrLlGzeP^b>1)JQ{7`{?CJwXJOfvapM<p|5l'
        'zQW$y7ednga*Y-QoI~lV0L}r<wO0V=0O#x_18^>~DGfM>0yu{PIERV~I7e{|-yVy6<j&zs?i}D8z61M`JBM#{zU0o~8=Y@F+&;(+zR%hWz&S<~-<H0Bb29y2'
        'z`1NX;GCwf)lghQnH7Z@DpyHBTUOdT&a76d`|vfz_QWd{s4Q!6S~cxVbEEm}{&*A`%#7pNUuN~v<0*^_UwalB)#r^oz5Pkhw-u$c0zU^o*It32gP*gP4EVXo'
        'rZoH<3j7=j{2VGO{2Vnhe0zL>Oz<4O1kb_G;XAM|!E^XV=S%P$zR~&4^O+j*2HzoX>f!sgGNSmt_47x}{9HaEeonBmLUFKQcMJ99d7@4moYprKRfbHqD%CtS'
        '7`r_`r;S^csMCh4nGv5?ccRV+gi|h0*}W$1Uu!u*FM)p=pr>43N#9nK&I<S(_*{Dhd=7lhUNXSvBAe3Sb12|*DByFbsNi#y$nfp){W0-#_!2({K8NqXzQoVr'
        '8=WulbNEK*JFS%(@CM%=d?Ui=7*Twmw*{Y*>Gy)q747jkKM+2reNhV~*eatvX?+t>QF6(a%e+mIX#-f-pkZlR{f>Y<xfH?#dco<Od`C|~5x`0SwkkD4<EjSd'
        't=A@N!0r_#^c+f81$qv8uDt?12R&ym8PIc)O=;*k6zDk==s8qW=s7B6`1V*7A$$&B!snpp@EzEf@Hu>=^Cf%^-{^d&wNk^~;M;@mOzAmB6yG!ZgPxP=_d?H='
        ')1l`Ie?B^GA550o44H<YrScu^6I)hx+f!|ps>qm^{I^tM+O%D%?pV{_N_#8abFM6(I}7Tm)BfVvS3OG`uzWVAm*lW>C|woUIoP@O3hW&0oV{eg&P6t*Vdqd_'
        '=TKnhP*Gv$sE^^>W1WxWIebZ;gPp^7U|*8w@Qu!w<T-q!^POk%9MlcIXZAM(c8(Fnx1|T{oJ_wLcCMNZJEuK7s|J*rvS1;z;khEWv(${9thL8yM!oG7O<QXa'
        'u;*-Z-ykY4wJz!YaB@5MPRTe|nQde>c}}50*g2H03hW&0Tzds}4tCC7GGON-o6@jzD6n%Vuyd%WuyfSM@a?hANA4WH<j%p);XAM|xpVkN=S%J!zR~$kKX(r5'
        '2H%z*6JzHXQG9#wg`Jb>_rlJ(WI}CQ8!%fMt>%Tl%7o%71Yj%0D=+P+H`gHiEoe%cCa?*HS18k_33l4;wY2#;Rn)yQqUQEOVH}R`xHgVX2}#`wfDWaz0zd~q'
        '*Iogj1E8~)3;?>wrZfN@3IH7n039kS03Ag#e0wbR5k7}6;d20V_zvt#_#D2``4T>dZ*;!#@cW=Q_&#eh0O%M|d|Ubg(8=^W0O;IA0J=TuC74@M*a%y&`8kb*'
        ')9$XipWuZv(>|@0jf`ckK?0mIZJOmKdrp<`)6TYX358%Q3j0KrmU9il?}BV~)F4+g2lsmp0CXr_6#zN_y7meH9RQuZWB|}bHl+dRPypyq0O(Lr0q7`_;oIXI'
        'WD@A`C4mlr4&Q-&Nua|wI$sj#@Qu!Qp3l^vH~0>DQxD(0l@Z1Ft)D-l2I%~B0J`98`YUmE?3vH(7OyoCYnkokoXzHGBA)I!&um^!y)+R|0kyPh5ENH7XiO{L'
        'NedHQ^r95UgQF*<pkN6<htgGnpM#%kufWg2&)G``{9I&H8h#E1ehvkG4iy!Cjv5)hJ-$FDfDT^*=-}t@9oUxuI((z^C4dg!=zOQOQbXS0+k<aJ{2U{S@AJ0s'
        'b29x7__@%Yp9=$ZaJ8_mS`e;i0NrU&TNXZ8=DJbH?5sQ8Dixki1K+egs)q5^q|IsiU16MPL*7tx^>iqFgDaL=<Y0aBA01p#Ix7Hl0CepY06G9Vd&vNxi)=~*'
        '(4hd(p#adKq5{xSB*VAIx(ESu_!2+|K!@+Zz68+W8=Wr!bofT+JFS%(^akG^d}j*KF{1dM*&hI%OuqwwE}aNKR~KlO<aU45klU$jLT$ODY`J~nTCmx(AY56I'
        '+5K8`*-E;YR^AT3OB=L?&4ayF6E8*c6zD4y-}AOoDY>Xug9JL1&I$k>09|_pfDVApUNQjaBAe0xbSMCHC;)V*r~q^n$?)y5*hc~#z9i5A(BV6<F9~$`M(0Zc'
        '9lp`|&NG1y^akHE`<nqk$B5$F(gT1_rr!ZTmrW;uPP>?9ncaO<bK$gYsL)@fb|3Y2d|L2!16L*1<U7tc*h<6Xv=wWqR9k6><W+(kIyoNKBz`a0S3~3O^q94A'
        'Z%85NP`WA*bP#my6$m;AI(x~0po?ruL(ri>(4j!kp`t?2Q6<B-$7&xDbodfM2SJDLz`jJ#;TxSV5p?)Q=R5rfI@lY0TY5~4pkqYw?ZFp<PNv@hL6=V_f-ciE'
        'xzr};irmb6bAr&hn!G!O*lZfDCIzlETDI;fvIggw+5nxluT_Lifi;bw({8MK5}6+J@oCxDxGwom8}|}GhtgRAp97z3uYk{i&)G``_*`UD8hj1~d=3SC4iy!A'
        'juIKZJ(l_ipu?8{I`BDs2lgd^4&Uf}382F_I^THceZU)hpS2m_bBrjyEq%e~WcnT8bH#)@xCS#yPLa0K+u?FmVTZ7V1|VFjAY3klSlU1-Y&uQ8lIP~(xWt)C'
        'O-7wIa22b<+t(t?Z1Xa+!|!qjKZnv)fuDn)Yp=l1!Oz)C2K-!PQyP8_1%3_%ehw8CevTR$zCFG`CVmcI;^*M!@EzEf_&I!|^Cf-`-{^ej`AiLYgYS?x_3#Z`'
        '8Bu)S`uQVjey*GjKj(uPah4RC04M!X6K`W%rP642DqCpKoK@rAO6lLKY+PX{-Q}S{2UP|9<RoOrUK^;E4U+D}$!weJ)LTcv1J9v!Re<M!=h`d4bHH=<k^wvy'
        '*^~yJLjj&c0iHue1)ifohHsB=j|rc{m+(2@IeZ89C43Iw=zIyE!#6tLX|2>?H~9A88xcImh~oRaE%2O7zXN!#Y7ft)1Hp5ta$N#fRnA7`Dh1er4X|l%RHf$>'
        '5VP8{I&IWi3CZV`2(+{3YLe#c@V6@1-no5cWSb(`1JxkV4sZ^os{%L&IM-eQoCBP*mkhwU$fh*l917qZ3g8?nD&QQ&F?@ThhmbmlFR62YbNCMIOX?iH(fN`('
        'hi`Pg(^{!PZt(5Fcc$PRBZ}{t{Q=I&^m_s4d@>zyuE-mt&Nb+FS~dX41YXmYv3X@?uQ}(<9<6n8Y?^0R*;rXs+TYQHJ87k=?N;^FHFi#0*lLnrRaqpT%Nj)9'
        '1@JkPt_t`Z_*{Dhd=7lhUNXSvBAe3Sb12|*DByFbsNi#y$nfp4)JN_dzU0n<&*3|;FS&F0M(0cJ9KO-{&NFuo@CM&A`<nqi$B5$F(gS=>rr!ZR=O%>DDWau;'
        'Y=VP%g|r0Y5)99|)CR-~W#fXqpGtu>Il^FJZ_3;yxlnjsj!!^17vyL%jeFB`(B`iVV&ep#s|lZzje;ndgP%j`s=&{|&$U<J=iuk;B?EpgvMCKehXOx`0zZd}'
        '3O`4U4BsAWeZ<e<OZ*)C9KHkl5<iD;biTyT;TxUr^yB9sZ}4sDF)@CQ5yiI$U-&theh2)VpAJ74Qab@IcXsHRMy^T!S5@i))+#gWPQ8*+yyU!GP2iiopCqfy'
        '96OD}6F$wQx?^Vs?IoFPRp^Pz;WVK4ib~T00q9V=Dgbl<bnO)YIsiI*$pD~>Y)S*rp#adK0MMbL0?<(;!?(v`9|3gu5<mw)hws3?1km9doi71&_(ta&55Et3'
        'gYUC81AvYZ#kZv|0G&*~1As0}2cXL|@J&PEv^}bXt|gh>W>sOmOmR7hVXJaGs!f!dpt!t27g}%koE7#gDN8$zPxA2eDl1W!=T>i4UzlxkU7nl$c&iM04yCIC'
        'JqJD4UV)y2p0k$>=()(IH1r$_^c)KG94adG92GKrdwhLN{2ac-&q2@OJFqYDbNEK*OZ*(Z(fQ8vnHuf}-yv`6;oG+|qWHe`^GDS5Tsj?kE-g*AO1p@b{&$3+'
        '`O1u%Q}(OwI}IABDif$|nh=0W3D#h6N~dWn+nVS*A=pYq*kmLs6Kr&;Dza5gM_i!<OYk|At_t`Z_*{Dhd=7lhUNXSvBAe3Sb12|*DByFbsNi#y$nfp){W0Nl'
        '_!2$`K8NqXzJ$-=8=WuVbNEK*JFS%(@CM%=d?Ui=7*Twmw*{Y*>34w7W$p2~Y^d<L!pu^uiJGhFV49lzTw2-9QY&H6bU#UI_C|H7Y$c6iT@5Ihn@pQis4YkW'
        'oD25lk+Vn&P0%atJ*PIj=TkdnuSfytP`WArbO3bi6#zN_I(x|gpo?ru1JI!W(4hd(p`rrNQ6$5+$GQmlbNG@!2SA7Kz`o?q;TxSV`E&S2=R2*H8uSL=9(-pC'
        '&@rO;p4lG&olL(2fG(d7Kvz~~GFnY%*2Lzxa`}qJy9vb=OrxYyQct$Z<rEZ+%e@)*=In;F-VTJzG)68ruW(Y@#9dv^U1?sNB-3uLG;c-etN_me&$U;8=YZ$z'
        'B?EXavMCKbhXOo@0z8L`3Oq-F4Bs9LeWcIfOZpt}9KHkll0JuTbiSm|;TxUrJk#gEZty*`zZt-Dj3~Y>J%HzA`W?V?#f0Fw%nU(GDnZ1Y&}nIE6Kpj}cY@`G'
        '23}6!GcWvH&>p72-j8d52?l5HM}y>w8e~nbhMhI1mnU~7$EbONm5xLJphM}Z0MG%@wO0V>0O;%`1As2FDGfk}0ziiXK!=J7Ku3`b-yVy7q|f0?`Wyfqz61M`'
        'K8J5~zNF9L8=dd;)8{~M@NMZaF@TN{#kU7v06Lj|2LN3;8Gx=PVXd&KvXI$SnS`8a3|mdZQVnLyyxA94VL5F$o9St3o72ih2lW7@D{T$IX6O0UAb`0I>IDtn'
        'lRXzr@&z6E97<OOd=7lBy#hW5K4&i(;B%2pY4AA|@HrIlIaE~eIZ9;s_E_p8e-2;r=fLOi9oU!rIeeq@C4Uaz=zQa$_W^J4eb#1x&oQF-w)6#`lj(PW&sEdO'
        'pHpH?_$#HqgfnwlX7>@z8|<fs84Gq>*i_-Y(mcYN{-{dkxd!ob8f+)XpHIBqi#4@d*Sb`@#TE@{!pw#w69VW^Ix7%#5OnPo2s#Kld&z*Hi)>0m(4j!kp+L}~'
        'qC(J7CBwJJSI7j=;Y$D=1RcHu`w~EhZ*;x{(BT`M?>wKWVQ=sq@}?fXgDWG7?^{2A#7xkIWI_a86KJfo`?VGtd}g*atufaeHm`)3Hj6d8$NCynP@EbxhOKE`'
        '>rBN9EvFf9N!5T0RCkR6tYol?)NJ6o8)Eo5l&%W=9Q<5+1%3{G&R#O$=OUZZ@N+2eb13k0sHpIB)X4Dd@dYvoboi1$2S11Jz`i8V;TxSV33T{I=R2*H8uA9;'
        '9(*I>=NM6ZpSOjdlj(QB&$;&eTs}|(*R)A@Rt<que$LyWbXD4*iE92k0JR!=Pb27Z-A`tBoekcG>a-zh76hSd5GLoH*$P(oB1c>~vvaQVnH~)Q9ZFXPfDVAJ'
        'y#hc7KxZ!*0CbT}X#hGD06G)^I#g5uI*MfY_E;AofDT^*=m6;O9oUxuI((z^C4dg!=zOQOQiI;$+k@{+0Xjw$-!uCIpp)r$0MPmA0CY)VBWw!CX-`l|Idf%h'
        'ZzVuo19~o)@pIKNFy{3;N|~j0E7T?|Uw(X&-kVsQ=K0l7dYRq4RlS{!&gBkt4yCICItMz}UICp0owJt=(7DK_H0T@(=o|{@94ad49OW^5do1&jJ%=yZbD(qh'
        '4(v<z9KO-{l0AoSbiVV<o&&nU_ssrgfX*?Z__p)_os;QzfX;;pWzR`Qo44c5q?xOis5Ma(R?{FgjfbnD_UvY*r7&-$_M_E|J56Y-OunurQ%?KFdNZ1?=340C'
        '2w>NMXlxLRw^Lx}P`WCxbFg#m71%l0IeW=~or`Qr!_J|=&Y{50p`yahQ6Iy%$2uRebNCWF2Rn!Fz`n%J;TxSVv2*xF=R5t_Ij9?aTY5~4onu7t?ZFpzPNv@h'
        'JC{y}ol~SO&&_6`g@(2%J(mkYmYUgb`jx_NODd?GPef4+&Q*4dn{sB#@(H@<ox1Dwvh(XoVFC-K1XHtvtxsgnGBiZbq4c1D&w<aiSHS1M=j<f|d@iyn4L*kg'
        'K8FH6hl&b5M~MvI9!q^h&*4k-9QYi*1N#y^hi`PgM9<+Hoo_t!KHv?$&)N*|IYt!UmcHO~GW`zlxokrCoI+Z`ZeN-ybf=wCGaCp?HRsN5PU@4)^zvS|(lgCU'
        'lWHrSeR(Qx;&RH*1!u!?+6lKZH}cNDTs2{WzJi}a>8ilb!Oyi<;OF4y>?H$!F0v^NKZgQ8hXOx`iV8nRjSSx&Umz1dhcEGS@N@VM>`VL{zR~#-KZkF0zVm#h'
        'hP=Ud$eVij)~$>vzHj~f5j8)TPlun&l_AUQkTdO{8tmq+p=i)QRq3?K%u~~-yPA+XRT?x$txJWgEU3-9)I{u@mlG{D6i&15lpG9Z%AbCxrYUU-K!?&<0iXk*'
        'Yp(#%0nph?1^``TQyPE{1%M6(fDRQEfQ}*=zCFG{CV&oK0_Xtf@EzEf06Ki5^Cf@|-{^d&wNiuL;M;?5L;xKlitqEb?;N0e`iIAVf0~X@l-$94%FFxJ;{^Qm'
        '`SXYM=hfx)`ty4K$?j{9<-zdeeX+b=|9ta#H)StBuO60H%ZKGl?eOCE`s(uY?bYh~^4s!my?jFM?*H%d`s(WL`^CMuTYXus@AjYk_4fMPYH@qF{&{_~yk6XY'
        'THWk6yInlotyUivH@6Rq|NPUR{<3&1QT}nU+xgSK?+)pw_0M1LmJjROo5kJg^X<3Q)#9hS+s}*DFRM>qAC@1lSBv${m#+`MnI2$%mp8X}pLeIRecb-A^0_;-'
        '<^7{{@z?b)f4EwGTJOHNxZC@$Z+`yc;`^4X#r^u@^-j89>~{R+_HMtY<@NRE!|rfCeZ9M1e_LH|o(}2j&H7=ti`$2nyX)ff@|Vl+r+s<1x?f*?U0(0+v>%e+'
        '{>qBXxv=`f0g-p{+cqz!vtAt)Z!d1#PI!H%?XgGqh&Q@?_g8WBkw5)WIQ>z2`lIahNBOCb!t)V60+{8|NB;Cj;q*u8>5sD0ALXY%Do%e?p8lvh{gF$~e0Jt~'
        'xHA{Tow*|J%q4MWu8BKyQQVoU;?7(acjmhIGuOqRyHCzs7k}ou_%qkVpSdpn%ysc+u8Ti&UHqBr63$$gaOS#%a}(&ybqQy#OE_~~!r^r}`lIOaZ@d57{qO$)'
        'Z;fsD'
    ),
    'instances/I002/large_2.json': (
        'c-rlqU2o$^dPeU9<UbI;?j5j-WRc7!7YTL|1PF4mo4a6OxVts83fy+Xc6UY|?0=7CPmg6iG+(MMvPjh#1lgHKvW~<r+pOc~{q-OJA<ND_U4L9%o`1c#Szlb;'
        'o&8gG_Wt5_b-BJ;oxOW}{PynR=hf}Q1OK!A&n)}(>3<#`S%2I<{mwl-@iBUQnfI5w&wueXk59U~__W%7<u5y5`S`%)`-eFHA%B^E*`~#Q`t@$}`SDf$<G=p<'
        '&;S1Cznnck`uBGx*+(N6(a2>qautmnqLJ%p<R%)qjYf8PJaoLPn2UEAbMdZYF5ZRA#k-QZc$YF4?^@>KUCdm(tC^2?HS-aFCL8N&_U&JPeEOGfZ$*BP_22u0'
        '>?Ybq+eG^gu!;5!U=!{7zlnDF-$c9mZ=zlNH_@*Bn`oE*O}rmuH}QUu-NgGrb`$Rh*-gA3WH<4Ckln=lL3R`G2iZ-$A7nT2evsY7`$2Z&BmPVl?`r1bUCn&F'
        'tC^2?HS;0zFD=FQ{?c+E?F6}xc7EJPJ3a2BogMelPLBI%-|6q8eWSmR_I>_7+PC@pc)zsV$NQz_KHe`a_wjydxsUft%YD3GTJGch(sCc~mzMi@zqH)P`=#YR'
        '-Y+fpKH|@0@vdg^erdUn_e;xtykA=GeY~rgk9Rfm@vde*-qoy#cQq^GUCoNA))Ke>^W$%#+=tcG!!O|1=XW=&?U(=d*3Pc3Kfe5peCIv?_FMebi!Jq}-0iz{'
        '5BcYt>-QJ$*O%+N&BLSa#rr<He*eF#4|nUYtCzq0XWQqw`rTeqdP%Ci#1-v+lDqw{a?Sp8_MZ{<UpH^OkmUW<`|Mnv<6LXMa=!oma&HDrA+I8zp|xKogy-PL'
        '-97cM`+Mlce`I?*mSoaoH~8_D9r#{OF~9qTFQ0q;<?7?@^W|XodbGFSb9p}`lO-?qd&hT)y?s^4YmiKqymF52{#<aj{T_b1zu$iUj{c7Hgwj_oy_eS?E-ueM'
        'TwmSZ-CV4%?&NUz_2rRu_ThT<(@*OU>s7~dyT4&{T}-+&zIL*&eHs0@_ms2S)z$6ePuKtaFK7FY-TZC4<Lj5N@%MLcIcV4^i}>0%A2iL_2Ms%Pc3->9D~)@@'
        '#^Lqe{CaObXk2;BqlP`Yh}V1jQB&<5HLv{C{P}Nd`~K8xcS*ke>+>PmakJB(zjnLRzr5XfakF~*ljN(u`=I#`F6{j?_`c|iO_l%9Hj=b*lhMm9&Qfk)hW(cb'
        'avyT<?&TI$nD=CJC(kMLLxlb3=v`1nNm8}OP2=rbmiHHoO}c&I%Dju5m%6>`{a3CXH(0q*tCz!M_jW3`XJ0w(|IIk<|DaopC~h?PBtE%Mf5PXXESHpfuavV|'
        'M#8Eat9Pv4k)GtL;1pR-7BgGsg3+-v4t@^8WOo1uKL;TP|2z)<c^!mPoZT>H$9Vf9Z5!h#<Y+i4#+#2qpC3^bIOL|Ed5ib$>Vcnwdazv<*FV4#(LfTl2)wNI'
        '>w3FWA3&Z{RQ6wp6`}|<l?Va)I=cQ}+wV~SB24WFC#*u=bH`TIKh$#eU!UdjesB+P56mkV?m;4Jp123N2e=2g2PDfpoNy14NN^8GGu#7~Us?9WJ>cNyAY}P<'
        '*#|!dAqRi-gMXRs0js5~`tBZt<GTm!sgq~m9?0qP>>d;|sXfSpz1UyL!g($7fiCtp^5_4xF57E=f;J75W-06bBK_8>kVSg0UnN0di5M=|s)ojFLI|>vLu+iV'
        'ZKrMV&J;y*dJk|9>?;`VK_Y9OxCgigxCgigB+ERUa1WA5a1Tf`+yj<hS@y*};Na&VWchX32R{cP2Y>W~fBx<PtEH^^PU{}9r;=pg9?0qP>>iYJ8M#o}f1+RM'
        'ECOc_2(Xvr)pF3qe;rOxSN0-(8|=9eT29bZc6oz37P-E1Yg!K0h>C3>0~VT6hcKWXpdOePFw}!YmON1pP!CWKP!C9!c{rgSB$1#VkY=a{tiH19i+aGp&q2uQ'
        '>#`4i4nhw8=m-BY4?-48S@hjK2*+0s*i$FZKs}Jt<yk$bW}+VWR+qD7;XDkeJt#y72==^y(q8Lt6xG;YrDGYi^+3lvbPQO~dIH^Gen3-0Fl~fNdk^G;R;|v%'
        'Kt4b|FfU=q2Z=0tA|D_hARizfkSz0XLOw_$K|UbOkPldYW!)F~fP<fdkoDJPAN(AI9Q@G_{`nt-ESIwE8-L~kd+OvF$Om$|Jj(}RF7kmaaF+xA*1z3fZ+Cuw'
        'G2Q9fzOK>-O{CR8mg!xtbX}9Tn+8-+P_3bsp$j@D!i!i?Xf1?1rwyj#;k1-O0*`xudthF{a1Rn$^Ta*CJ-|J{Js?@;;e>mTM1p%jn&BR>{K~Q~?g0ls2O-O^'
        '%Rcxy2s!wpAN=#5xxi{EtG@Ge4>%f5ih+9|r^`3@pg4E0xCg~+?twq=w-0h(zx-#IevtprRx%x-l92_4B#oD`28Gd~uzilOg4<6@`Knrypko#)n=bI8+)tc5'
        'r>y#iM{M7XvgK=(<m``G>#osFA^j4%X9QKqbG$RRR@)*vkW7&vRiI)_u+oRXL4*u)Xq5QX0j-1tg@puNX8+D0x(q4G&Kqxx$67Okd-B{j-;fV6{w|sW1nv>I'
        'Z$9{|xlAPB0D*g8HvcO>I|}Yd++|+*IY8hZfjh4&|J;oyxF^MZyMb1oss{=8<hgG@`m59RFa3P{%b=d3s)6F`NtIGAzFs5GQOQq5O4TnzP!rJZmGZ%OKU<rz'
        'G^N8@o>Gf#nX7rKeyBRF;&FO?JI#PZwM}ctR_8_yjqPpL1qvp~6bT9@3g$Qo3MP>ep<wn$D3~aiBq*39D3~aiq!|k45%0;foCtR$?)+T@b`;!^xXZNAI6&YY'
        'Av+xljROSk)CYe+!GxQtf>|M<!A({|8(qO<&%+&wi-IYq>9c}a%t*l$6|f1mKv=c?wU67t*-l@Fa4EK6WwmYU8|<8}S=t7sHcU1uT&hP}n=P68jtfbGw_ir<'
        'H)TKMt!<+!sxdsyM_m^Gl4Obm{}TUloCN=p$cXSS`y>2I{7Vx2OA`D`{7cdd|1!c2dDbxD9>}Ev6K=9xDlp+D%cTMnZn9h|FySW4oqq);Mi$(WxHI!F+4FEG'
        '<l<k-Y5MG6mh<s1b<TAo3S`~d#fy98j9Ue=wEaOXf^5YNtVHd!zeZa!^THl~uAe;Erl&b@yi<YHsqU@qhpH>vF)3WyKwWE>oVJy{z1j)^lVpkn0TTgpoCE=r'
        '$cPXy`y&KQ1WXbHOcDf41WeKl0W-pS6pNT}59CsS2{&0T1(<M?<x+qNH(4$Pm~fNjp3dK$pk%>4kh=f@lRXc2BrXD`oTkqLW;GuHQ|D86OtlUJY8G`2c-dc)'
        '+1bQcwYCFk358pd3_veMC~Qi5*1C#`t~B&iRUWt7qA@>K7|^xZ;k^dK$=sT--X1|-d%M82X)rKJrbsX_F)+tTFffUX2m`Y}!obA9B*DNW!NA18B+W1|zw?$n'
        'tBG(Y<WhkNH(4$fm~fNjQh^CKSuPcraFgXO^JjjXEVxJDE?@*XdmipcTntP(O`i?SFrx}ga~gFc)4ZL^g5qeFDgtV?W@Gk126>rW<jTS>!1RT!E@}a0Q`#n_'
        'ph|HW)pu-5V~)9QWPQu~hxL{%Z#W34RDsnS1IV{qy~MsGnIgfy#J(IS!M-FiBJ9il2>TNIk_7vb1p5;Ek~G7<JmT$mRubWk#HIfdZn9kZFX1N3rT-FcvRwKv'
        ';U>$S*OebH3hsp56S6Pa^KcJjU|-5<`fOj;hufEaB>Pf_TC0~>8xrEyfDFd`@$FZs>8aI`g<Z9&eU3U7ypnfVip^M6wrHBy2lq>EKWSxu_EzW}+gV<xP#aY%'
        'IvZnabWdORw&$7`IG7|;BsiEjnByckm_$Z|gV`V9VB%ns;9!#AVB%nsW;mEfyeZFmBHWR<G+@F_mP-RB++?{lV8Tt7O9Lj{WV!RY@?%HAoshdw2a`Py_Xu1Z'
        'OgT-T9n5Av4rYgTSQ>M;w{oDfl}jyk48?#k+pS&vs1wG0YqLTzVBmRcD~_t0mcb~V)OXmu<^6zWQTq*6&e&ZF@9g089abg|Cdm{D4kixfI0+6WkrClw_D49F'
        'IG7|jm?SuuIGCgv4(1VW%CnvbcO))7m~fNj(t`;%SuQ=8aFgZIg9$fT?lOBYv9jPEfx7?)lRXc2BrXo7oTkqXW;-7Tvv#%{SQN%Y@lF*`6}}*HVBQ$>!u2_w'
        'wU=sus;5~=eWqHOI)c46$Bt`RrOruj4c&74y2XI;@4?=rwIr3ia;+btG(TtFAYhVAksx3qV2+a@U=kS-0%m`NfQf)ff`CbafQf)fnjv6DxFgRZCfozLlwiV5'
        'mP-jH++?|wV8Tt7O9>|2WV!P%!9>Y|I}&$h0w#MN?u1+fOgT-T1x%OE#K7zvwOwn2qglnMMrNr7WMvHF7Si@9>JttaRjyy8B4ufhSMRV&+W`aD3)9Hda?1__'
        'vN9?|b-wu)RU02&CzW@zbhdkifJrh%f`EyDIZlFrNn}I_nEep~CITi20wxIpCITjDhJYDiJ&Hw4xCe4+z=WGDmj+C@$#QAHgqtjv228lga!=>)PEfMo9>`sQ'
        'fXSYRI}#TGQ%=(z0n^Q=0<&%Gq2r}p#i%uqtudBd>o+?^PJK5{d{8H>TAtHXc9CX>;b?oM+7DWKqXM&Y=(m2XLS@Qej~p*6Tgr3;W~=K~_86EXQzRIe7?|TE'
        '7??yxgn`)~VPIlll3-wxU|?ckl4cl~-+4=()kL@xa;d<Cn=F?KOt{H%slbGrESCyQxXE&t`7=LG7ThCn7chgIJr8#zE(WHYraK0vpHBs*%6K|dyBwhTc~SUE'
        '@gf_Yh8=97QL8DP8&Eqb+F|SM2Fb$PvZ6|lT7#+0oob{is~j-?y`%L~SfMf0&Fz-gPdZ@Ke2IlgGD(7kiG?{%f`v(BL|B;p5f&yECJ7cM2^J<6CTWI+dBofD'
        'tSG`AiAxVA++?}*V8Tt7OAjX8WV!TU!cCStuPZ-(6x<29CuCu==iwg6z`~T%bjQLh4!1Cikt|Fd+FdmEEbB_UG9{_ijFf5HO=0_;T0N<rXj9s5VpH2TXGhJY'
        'Y>l7|pTX$-+-|XAK=oubV5GXYw{x)Pus6;uJFOaKk(0zpa4>N&$4PK7iHrybvp>SY#K9!N!6d=K#K9!Za4?T}Q=auixFd0C!i1YFmnKZO$#QAJgqtjvCQP`='
        'a_4pB$Bu$KA$Oq;CVL+45x6**a+>ZqnB{yN%)GEYL~Ur)u0`#=Z1=4`XOA@3)=Opk0p_GR34Qy?8~go)(taIny=?d2v(uKzj*05tb~`)TMNJ*m+2x)c#ipgo'
        's0f%OQzQtO2$<s}2$)1hgn-!}Az&h4k|1D`AYdY3l4b~)N4z7?Vj|p;xRhYRO_oauCfsDXlwiV5mP-jH++?}SEWt#{f_nt+0t8I<Jlv7E2$*u3?g*IGd<0DY'
        'J#)Ub1G6LXVj+67cu{>q9lfo#U|kMKT6^@i7EBH>AZwjfu5VCmMioSLN7$RRLp`+(O&y$G**%{{i+)KmMS^~bemPEpeo16R=$HKw`X%}$3Hl`o`X%}$X@-6o'
        ';eI?zm~ao|(timzSuXvTaFgZIe+f5PF8!BqljY98{}Le!?nvC3>6h$zxD#^GFXc4d(J#Y{W{`V(Hg+vZ)0n-G+WF|z^HU8`ix-16QoB>h3}TVi`c=VJ6Se76'
        'wuV!OwW;Jer9E-nwf4SH&$ZR}qy3w$P1h;uOd%(Um0)3FVUCkvVG<b;7G{5hg^7hpf`v(fg^7hpnqgr^Sd?NV6YharN-*Ij%cTSpZn9iTFySW4r34dhvfR`8'
        ';}g6rxCe3<U}3W7;f}<`!j#i=$HJ^<RDvl6VKtzjQH{o+&5yR5*fn{(v8x}|M64ULcT$F;cMKhO`mqZ0g@gHKT;Xilbcll44p2+m#(s`&c0CNV+_Q8jm?Tpq'
        'D3~ai<0L4UL`H;y*&m@`qF|DsV3MF<qF|C{D45@QPoCvOxD#?I!i1YFmm*BK$#N;egqtjvB22i+a+motKT;OlBXAcmhnzhRcO)(frktib3T87O1v3mNr)+|0'
        'CU%rB+I5jdVOLYi;O~ytY2`Uy=!L4CT7xNuW1}p4^0&&1t+&-q9Vy<?<yqL~Yg3qwq#g39c8hk%ofw!TQzRIe7?|TE7??yxgn`)~VPIlll3-wxU|?ckl4cl~'
        'N4zD^Y9ic`xRhYRO_oauCfsDXlwiV5mP-jH++?})y7J>j!JUwMLIx&#9`1n*3`{vqcMQz-a09a(%fR&ZIBp$9u1cW}C$C#`Xm*EE*f?86)Zye(xT(F99p+})'
        '*bZjtbR4(Ui|GorAni}pvE9o7^`B~=szIxR$P2T|v(ybp2`0%T2?{0(<~RuoCXo@LVD?8Sm?)SeD3~NDm?)T}84BhR@5!^A2zMkdC75uN<x+wPH(4$vm~fNj'
        'Qi2ILS?;{9{K!#oC*&?v!DP?FJpva6Q%=)o1=HvAQ80BNcIoZ9$W|RgZ<RwjC&puA584i;+0N)(YxX|6!Vgd><#RTrc!-TDpDJ88sn;4xyMfa=dCQ?ScZ5^7'
        'Qw>bDJ-a?S3MR=E2?{0(<~RuoCXo@LVD?8Sm?)SeD3~NDm?)T}84BhR@5!^A2zMkdEtqhV<<f!)H(4$%m~fNj(t-&$S?)4hFp;w09)Y_61(Q7wcO)(frktib'
        '3Z|Qnf?3-&l$DMGugqcGDrtIcm@G{1Z^-Cvmk&@x)jF&O$dtJ=St@sS%w*U0%3#}+UHzYp*(~Zrs&&->mg=WEh&<q6l1!4|VB%noli*+y84(U<e}sdHgGqve'
        'NrHokgGrj<U`Dtp&pIaD1G&^-!cCS-4JO=Vxzu37O_oayCfsDX^RL0g%7Qx*cV-SIdmiqDTpUa}O?MnjKOYBkke?@-Uu8Bw`T<>#YFxIJ-Nq;`XNPqtQ^#GY'
        'pURnCkj|B6m!}G;&I`R`-n(sX>ICr)mbQ(0t>u)@Uesm*sq4^l0}dw16bTL{4(2!s4knQi;b8VhIG8w?BsiEPIG8w?q!|uoge57~G2tG_r3VvkvRryF;U>$a'
        '2NQ0xTzW9!Cd)mYKRv<9f_or$0S+d69_~n7985V)cO1-OMh>PnSe9n1q&~-$1Ns=f4*zb=F3P;I70{0NBbK2n<WrQj**vLDn0cdisXZHAC!wntsSTv9JuThI'
        'JC=S=r*qHMKW&0-oB9d|lVpkn2NMT#oCF7x$cS(-`y(7o983}%OcESS98A&-2lG2`%CnvbcS0^bm~fNj(t`;%SuQ=8aFgZIg9$fT?lOPo$I60x1nvT6k+bLF'
        'j>N^ml+$#_!7OJqi@dg{WQ!@O)?p<opjKlBbI5sz-)K+%mbW6$P~))GHp|AII__HgbxJifo!$SbpF1z@N$GyTXZP)Zt*)O`jau|ek|`4OOZ3Ze67)+VBSOFI'
        'kI*mCFG<iZNzgCRFG(}>%Ol>8XDJcxNL(r~;U>$a0uyesTq-c(Cd;J)6K=BHd0qJtqu@@+Jt6&)JrDOl2KuF(raSs&b+~?6jig_Six=tv9h71V7CQS{6wSIY'
        'y+5siblUM)6y}`mj!ED$ojb2evraPCYE4xhW%I};?E2`fEr3c1Wmom6ny{7Wy^1xe)tVi1$;$!-lVpkn1rr5xoCF1v$cRud`y&)g6igBnOcE4K6im_#1@nma'
        '<XKLHI}(=$Ot{H%X~2Y=ESCmMxXE&9z=WGDcV1V1<S4ikau=##vghF*fs2AEr|FJ@8D^tkx?FU@ys{JD*bb(uiJ~v&;XBG0^R~4$&8je6#k^7x(f*vdx}B<E'
        '7WNSGx*YI9E3?ni>D+YLf<ZJ}tvzjYu)8*bVqlU?kzinAV2+buU=kS-24;VRfr)`hf`Lhbfr)`hnqgob@s>QRiEu~aQi2ILSuQ1*aFgXyf(bWSE+v?7ljSb6'
        '1QRC<?h&{PFfiHka7W@|V9IH_V_?>EHZZkgQmsR+UhFV1MFo`B$vhP1eD01(+paa+E48aqM|kU$bVaErSq`vKTQljHDBj_A20KyJRNF^`x7$8jb9A~ZF)&G{'
        'NH8!lFvm$SFo}!^1G7KEz{J2L!N4TJz{J2L%`h+{+>&P%6YharIxyiT%cTPoZn9iDFySW4r2`XgvfTN1VB%!K9f><L1Cu=ucS0@(rktib24*v#G2~5QTYhC_'
        'kGj^$<nk1)eN^etd0XvNH&9w0oqnvKHI(XY3aU1nDmy->ycsQ_Y|Y9^XPcGUh^f|V2m|K2t9}`@2NnO4WQqj;6900X1pkuAi107_Bm7JJOA`D`68ua2OVSMg'
        'GQx5cYnX5k<kEl%H(4$Xm~fNj(trs!SuPEjaFgYp&YzuNWWha<y8!=^Jr8#zF8-yQraS&+J7@n=g-p9qQRi@%@-jM6I}fIGs4{5KLE)7>1iY~;DD!r}2y$nC'
        'PVJ;r+0xsaLdKSN$d&rZrDW9AtzB{2;kfFs^BMt@WQqg<69IFa1Ob!Ch!8OQBLqwYOcDf45(G>HOwtSi^E>azvzQ2XLM{cEaFgXyfC)EQE(MryljTx?2{&2p'
        'GJobr$%1<X?gB=Tv*+QC#6`fA)AU)uEb{pXm_xM4ytOSzZIcwKuU55FW|Ft1-9f4TXJL0_*3y631lx-&ssTwDFnnE$G;5&;+muuzR6a#V&#3M#t-RFTC2$N('
        'l1UN_ObpC%5)4ctBf`M!k1#MXFi9{lNiZ-mFiA5E%p=~CXEhP-NL(r~;U>$a0uyesTq-c(Cd;J)6K=BHd0qK&qu@@+Js|^=JrDOl1_q{_raK0vJKVqw;~1D7'
        'O^anSz|M2F<rhl3nR3A3axG)5T3dotlQUGJJT~@}?~aci>;g$GqO>QBm)@QgUfcUhhQoV#nY?XH71rrHu1X9{k|`1lObpC%5)4ctBf`M!k1#MXFi9{lNiZ-m'
        'FiA5E%p=~CXEhP-NL)HF;U>$a0~2ntTskn}Cd;J*6K=BHd0qK&qu@@+U8sS{o`-t`E(WHYraK0vpO1m*22AkoXn8aTZM#NmG6#s9T3#6%y8}~uGR1-P`GE3D'
        '?@ghx!>%lYunN&2i|-mTKA;g)cZIm7u94TNbPReu;B_1lCdm{D5+)MnI0+Iakr5$b_D4vVNSGu@m?TJ;NSLG<66O)_%Cn#dcO)(~m~fNjQiBOMSuQo0aFgXy'
        'g9$fT?lNmI(X!wkfx7?+lRXc2BrX!BoTfVxW-%WLQ{6k&GCN$!(liKtzW-Ie!*MKZ6H&);YsaOILDvE6wGLR<TFwEwsrFSiQazcA1M21d_yNl0fXV2hW$N1-'
        'P`McfG;E?^l1!7JV4`4-lb~P{84(I*e}saGf=PmcNrHljf=Qa8U`Dtn&oU<51G)5I!cCS-4<_7Xx%6PdO_oa!CfsDX^Y6h#%7Qx*cV-GEdmiqDTog<>O?MQ`'
        'a?U-Nm9xtrMc8X>@2^q0QeIX&9Yw7ad$6_j%MSTdU)eVU=6ox?G2f4Oc1>r;O!f{>Qr>f2nl7bx14f*840qRBObkqtNfHc949sy73``;;!ocj0FfcJNNiZ-;'
        'FfcJNNiz)02n$lIV!}O;O9>|2WVw`J!cCS-2`1cRxs+hSO_qB)e|UnE1@}Pi0t`&{Jlv7E7?^UJ?iiTWd<;yjnAEyPbsQUSR$i)`=nL@$)!YoNSwq>u3R*fT'
        'rJTOD$DWs!=_cw(^A5wZ(QP=OWwK+a_<(`xGC6+0zA4p)ZS3*op~b-@nIgf##K9aV!NDXlA{@;A2nQ1flLQBo1P2oblQhG@{LY*5tS7>qkV^|D++?}5V8Tt7'
        'OA994WVy6p!cCUD%%AzOvfv(pyMRID?0L8&ad9x^G~ID9!+ab}Z#$3L+1OzMs<EeSkm_Kn0jlkb9YfFM{W$p)qE33d`7tzhBWP2YL(sj{dwLz^?wvhMJ=o*k'
        'wOiE79`$Ov>dbQ;)2^)GaWF}yNN_N5Fvm%7Fo}!^2eUuI!NkEN!NDZK!NkEN&2TV}cvGJBM7Sey>A{4XESDZkxXE(q!GxPEmmW;G$#Um)<;RYKJ0bUk98C5+'
        '+yfbjJD5-Z^7!9Rr|pwyxpV*a{C4$tqW=2Z<9F*%tMkkCr}g%cho?O*)fP|evy031&sU!wPVMtgtGkPj7k3xW>$qpvmmkkRU4L9%o`1c#SzkO^o45aWe);j^'
        '&9{wvcC-3?vA)?p^4IIjudD3(X8rT}>f$oH{jj=v__FKl?q;=mmt9@oW&io7Km8?pTrU1&_VD6Q|NZcmep>(h<>umUeSMYPtUg_TU46`cy1D+8t$ta3_;Ppg'
        '{&JPAuRedd`yIMtik@Fx-+X%b8267~zq<<k@YXJFAEUFsu7CN%$JK}R!xOWcEq{IW^B=QsU%AR|*Y7VMqTB4@g+E{4Y+vc(@^bU;;q83*a&x=>y1Lvvy`?W#'
        '>$``SxW0Qny3Rgb{Br*7W1ruwZr2~bTwHFCv>)={|EcQAxnlK){MkP|`~7R4KhAo!w~&5z<sO2UN7~k$b&rOu3lIO)dk^{7A1YpdsC@mQ>h*`hYY!E_y~9U`'
        'x7mBhzy471`a|XG4^^)}6kdO*e*K~5^@rNmA98umV?Eo$^=uH=vqfCbCUHI6#Pw_x*Rxez&t`Ew+r{^67vFcB^lTU3vt4}8cJV#i#rJF%-?LqO&vx-W+okB)'
        'E=A9FDf&*Jp6ycfY?q>EyA-?IW$#<j<NrMTzlZ<(f5T&`p#'
    ),
    'instances/I003/large_3.json': (
        'c-rlqUvJ|`ensB{<U1IC?j5kISp1Vs9un*#2oU69H*dkfP`5R+3fy+Xc6UY^?01i4Pmg6?T0g3rbQQ%jSnNz6NxWo{RW_y5SHJ$_Kb)PNf4sR|UR``y+^!ba'
        '_vim~cK&{Gx4c?iFVEjSK7Mz<_<4Ev@WB6U|9E!x>(jp;9$8&(pMLM2p7@9!H}n2#_xUeg^Z2Ce#mD9LmA~w~^6`PI_Yb)Ep?FC@Z)w=4U+&kR9=Gxz|MlO0'
        '{`Wus<^1{4zrQn+eX`_`EV)dU9Frwi$&%}2$xX84Hd(SO(nY6R#ay~&%%xk$T)KtKrCZ5dx~0seTgzO!#muE!&3wAm%qRSvEZu76)2(KHtkvx6fByLNA76Jx'
        'etq}f`s@2T*`=~hcBQP7T`22hKlRqhe(0@}{mfe@`;oU!_7iWN><8XD-LLQKbicl@)BXCsPWS8kI^D1D>vX@quhaedzE1b+`#RmP@9T8GzOU2$`o8uFe<w?~'
        'nx*^oeeKh&W<K3&=F_caKHX~Oo5Z(j;ahLjHp!NSO|n&ClWbAgBwG_U$(DpovK3*IY(dy0`|W0v?3bHOx?8nPx?8nPx?8nPx?8nPx?8nPx?8nPx?8nPx?8nP'
        'x?8nPx?8nPx?8o4Pxw1oy45V*t=cBtt=cBtt=cBtt=cBtt=h(?Tg`mB)hwi2%|g1>EF`?eOt+eaxBA?8`>!8=Q$as0uNSwgn~VF~<@V*j?b`YE&E?DYA$Iop'
        'xA!itUtAwgQt7@u`oKTk-n?JDUtO*4*AI`n7yEsF^ZtLAAMRIQmM`D(INLt2dbbCB*e6xHPa3~RoNT6U_K9qzuJ^a%_h00kY$lfbq|{f*mV@q2k1e;gko}`@'
        'g%cv%ks*y<21Amb|NP_b$^6&-llbBfXM5)!k{#IvKfZF3-^)x5yDxnC+?&tWmv_&r%I>nZcWo51Kai}*i)*9f2h!g846+SKR^*krzWZy+`Sw?eyZv+f`!5*p'
        'pfjbfEcaJ89~M^^A8xMi?r#^X>wCF$etmfro`1Mm{`Ax8!)n>_-0mMzU5isU<F(nn_9gmp?<wbZ%j>(x8;F1Ym-GF{ZvVEuK<by<`1`x>xwtraC-vIzzPOsP'
        'FD_2rWM4bYmCJp{K(M_x+unCyTrLiIb#bOnYJ1;*bya&;*DJsMfBM_Xe*f>acbLBZ=kul8@qV+vc<mi$|MDH@#qIK`_u%@_ThYZ2uG;&j*IU!Y4{aUgz3JL~'
        'XVuBu%%#3JEoARa+=uW=pA&n$6)n#RUbZZI7~=kOnrfePyj?9INR%X%=2n8dNMGY*)b(Qo-He>8lJ~eF{ogBp#}&~@=KBu$E6c~f8Oz5XbPPdLK)siPISk0G'
        'rnG$cRqk!6;PX)kpR+>vycWvmz;FDPq<e$6=wM0NG(Y-#3&zCZVx7#z%EZZT;&8FTCNpvJx>(<0#*;DGjPJf!eUaj7<&4fU<NL2xH=smv%$ug>+vwjfrTAQ='
        '6n9vU*s2=hLWpG1h#gVM-w2ey#8{~9qOwM44Fjd?FEQ?Kd3zAG{dX42vd3Scbha51diW$!j=hmRtW+2hYo-w5_3vT^ycEbGf|r7qa^Qy}Udp@>UdmjjG+qh>'
        'F9m{^0-YJfOM&s}DW4KDakyAdi!pJySYgweIMeh}_=KEK`t$TsIHP0?cD0_cml87ZQd+SXwAx#ZlF*|YMVq{}hNXk_P*t=(rQO$1ba%ALyN`t;q!HmI7^N`V'
        '4NG<<&uODwK%)wbw@P8QC!$14fgB=eDQGDNem0_|%nPBV%ymkmr9jY9AZRJjnNhS97$2VUAt4ioi}kb^6NifxHm!-1zm~!W<YWxBvJR`Ia7M{Ekb#yW)9P7E'
        'DKpVhnjQruTGF9K9vxqpUfVS*PPC6c-zP8MZr@SYQraymrL!du{Z^ljFFgwOcLCM*K{#oTan706PN~X}ewlrPmjXFN@KW$n4*YP$OPLqKOPTAG#!G?Vr9kjf'
        'pfjU*DKI`g<x@f?4j1cbF(wWdD{NX5XPOr)pOEuOf1X|nXOxV=uGSOwQerN3DLuYCM*B(XV45MWPzyzk3A+$Pi%*(h+ap>U66`PSQ6on>OjI7}_(Gnlw!fk$'
        'Msqu^qZdYYxwc2AtkF^+hX`5<TFQZ+jc6(JLTD*-oziG25VRBsS_*V#6fFhDho^i<$i(4dJuSw>;bMhNYvSa8vGM^q8ADyH<9~|}XOxV=uGSOQQmP!Zl&$q)'
        '_isdZ_^WKTvc|qI;mTl3A7yKQWlv={k2oy|smdPP3HEcu@#s1(6--*&9ueQgOMOb{(Mh9jO{w4FgO&n0NYGNyQV#rVL`#_$LQ9$JltxQ|prt_2QlK-VXels0'
        'Jmo_|CJq<tX)z`a7b|R96DR*~@!<n<GKRWX(`YH2(OG7orO34Us-=Vr_llMhUei+i#bGg}@b$}odKacte*ar&^m}RcjEya+<hyJ3eTYIN6JPGXXiwPa+^`K='
        '+2M}w5Nh|I<Alg&8hMJ2RwJZi2jwtblu;M5_dP?~^!A-uccWkRBb)KEgLPvcR+Mmg5e5t-8-i_vqm#*JvY0&}ETK0;EHwB=5ZopRWC(&s1%)b2>2js|V3J&N'
        'hx&x0O3`V+2_^RpbH96%#9Y3Qh7(HeNV)m{B;kaTn>crxKS?;D<i25UUO!24*VM?JW$yQ@iSblLT5`!9Y?f4~EAaY!1l}k%XHXwjjZg7)oqoTeysD{eSvZIm'
        '8ZEJQn<b@i9pAU8wy;XGlHQhvM!U^Yw^a)0)T1qR<SSd^ZS}b1Ia0o-;Z6oMM&q=1+QGWzCZO>`av^BEXuRnN8ZT%NgvNU`Vxd9fg`n|5AVUx|UMN&48ZWss'
        '&duK|;e?W#ICq+cA}5sGH_Sa9Ly;3o?nt?(<GOP~$sH*-ub(7{bL3{2I{}TCGevIVTr^&p&d(Ze$VlVW!c}LhthLCbT2L!4X(8%p>1~I&st-G<TTt2(uL`kh'
        '5R1rK$$`hlc8a}zL9`*-Za33I^NqEA9)gTcq4mdY4~JLALJp!;g||ZCh2%m|cu{!M5fom~AP9x`Xv9K;!V5v+g+PWND7;XpQWRctXPiqDFS+E7JxOTdB^QO4'
        'CSG!9o=X!ix#Ujjo&;%*+zfLwQ+PR3<Yt(Q!YkAHS>Y}7QFyiaR{LP9%5I~T>e(PYu3m&)FD_}NimZyY(g*9co;LI_Su0z|RW-S7%tQC06zeFL+ArJ~HMd(L'
        'KC`dw9aKSAhq-QSXSeajs~&rSv3Mc55G-CS-gE?u7c>aM;yoI%&|vXGuy`SmAqW;P6si=9m)sfWQp8IxxnoZfig?Mz;-!d}+?nT6#7i!@lfNgyn<F=I?gT7e'
        '&J?+cbFp}3IzL;yF{2`0u{T>)Vx6tcdewMUiEVor!_Cpg>2}Mi*6RLfjcseU{>pLoD7w`V)W+e;9eq^l(W+*=JzHw}_88Mx_1GV6-c^Gci5HR!LE=T?O-GP;'
        'L4zP9-lGu<4H7Q|i5CJHf*|oip-Pc>$(?a7RlMYqJN6`@ikDm@UaEM>op~-*yyTL5lJ_KNbL75ZZe|iMXNuembCGyuIzLOiRX!4LErqMGv`blA+w+a3?eLa8'
        '`d_PPRQhhWECy;@8T+H%x7)$!(L&tFk-E}8cC}{JDUM>_IvKH6o}*2`WjI_G+$k#;GGNXdhu+;?Tw(D-av@l}SiI>77B6TJgvEO_Vxhs}g<$bQAVUx=UMN&4'
        '7B9Io&ZUZ%Tyn>rBvkQ|i^WS7FS#?%rHYqaawm09f;UHQhPfwX@p6TbJ5nwduT1A>i?=@B;`L)$ygj;IMey{M(bBqgNoC8WTD+<ds}?F2Zzzo|Z>?Exx8Zhp'
        '#@f~^M-fD2ZJn{5?HF2p!fF+(_uT312079o+fiG(wX1lW_FE3r*I2xeTnH8~7H>L&#S0n)VeuY~SZJ_#Ay~W+$PfgJ7YbF1#Y^stbLrwGm)x-@30=J8V)4?&'
        'OYY2b>Eb1q+)3S&;LVYnVeUjNUak;w-!K=8SElo`#oOd#@y2Kir(%VMVEd+(Jg1U2+$a`rQ`<6WBfDIPkLzWhqqm!YwOZD--{Ld}A#zx)?2ekX+LNr(wH&4l'
        'j{3Q}T|G5*u<Mq^ANCQ27m^D>;YHz1M^Jb{gCG>%qY(=Y3NHkO7XlfApzuPWN>O;popCNjyyTKQ_9UT*ms}KHig?MLc`ik~<dQq7dlIBMax=`GfWpg}A~$g^'
        '3a?D(XN9-TN8vRpTD6&1_0w(BYp_+)KBc>*O**1f78Ze5t<_r6y;cyb8eD%%QE<>vj<zAIvan|PU>}7FyUu=*FKsV5$nKO5hZm9y!QsW>O-FEeL4zP1-lGu<'
        '4Gu2^hZh1Fg5dB%p-ORh$(?a7HN51KJN6`@hL>C%UTS#Bop~-byyTKQse2NvIdU`1&CKEDOp%*mE)K6u=Vyo46`4r9TT@g-Q7wNBw!K-^wq6>m9+khM-#XcH'
        'DJ0f*53jcFs_Lues%pGN)g!AmwBk+^T1P`i-bK3;Im(u6sp74~%x)^X^jF76ec({x@j`MTc)WPL=?ES#Xb^<Qdo*I9!Q+MC@j@U&5IkNeR4E=WxiikCi<ew-'
        '$DSl~@sf+jOBXM>GtZ@qmt1lue@}urM{eTW33$AmDRL9%;_=FK-tl-{Mjo%~o2s`;Z*9=VS7$4prPji>hRnKsRS$92wYFHS;%tYKtKGKpoG9r*(~X1JmI0Uc'
        'p}QW>(H(5Gz_^F4-8j2=Sc{NrEkdsGcp<qEJYGEBbOetVGzh}uJsPpl;PFE6cp;D>2p%sKsuYix+!^Q6$4f4`V^0$Lc*(`%rH_}~ndj2SOD?%5c~62lNA4Tu'
        'X6Es7rpV1O7mrt_^Nz>s^YM7S6QQ%U9bGNJEz6_HHcLRX-BE4mtzD1KUh!QEZxh*_D5N$e-YVE5>NUED#2Z`Ndak1=#9I8T!`|BGQ&r>`ka!`v5F}nC-gE?s'
        '7c>Y$;yoI%&>-<bka!`GAqWyL6si=7m)sfWQpQUzxnoZf%6Q2|;-!q2+?nT6#!D`_le#BCn<F>F+!K;`xkAVtDHn-Xrt^-(8;+NF!$=Zu5b4utldQK(YpWhw'
        'Z{0&()dpBC^{uoHSDsSY_N~*3+S;~cb(i%(8{Ho<X`AX>8jig>#M(M6&#AmvyRF^0tTn$96;vxO(Rd-b5Hwyi-gE?w7c>Y$<2@R&(4g@`(0Cz`AqW~T6si=B'
        'm)sfW(#1<IxnoZfx_HS&<E4w2+?nUn#Y--^le#BCoFg~G+=*(uTp{GXVJ;f4Oy?bqx6DW5)v8<XY_V63Q&m~_U*rmBH}9%dtfpwCHL=m`!`1d+^>O9EL$I5H'
        'tI}3~qn6)Rwlv#Ap04FZ;^(TY>>IneSWmgWN`-3-UPvwkgBOE09l_uQ4T3Ouk47vs7`zY+UI=6eg24-gD#hR>cgDFC@sdmK*pq}JUUD&bDdHt}=D8H{l1uKS'
        '?n!Xw$jvZ!0tPQ<irmDx7`!r_cMRT`kHKqutt!l_qFUSiuucV8XPB;?Exa0D%B$22*5X-Ln!8hpG23{fVRw6+!S2fK=l~9O{js(S>$r;=?3@fw(PIchZA#I4'
        'VYC5<7m^FX;l<%iM{sySgCHE<qY(=Y4le|U7XlfA;P67BN^y9}opCNLyyTKQ_9UT&ms}iPT6oEwc`hxy<dQq7dlIZUax=`$%;Dusk(*&I4zEn-9f!Bd$Kma8'
        'HJx2O+d8}Dw(??=wsy6v7T;ElZMU}aoL22tm3C{h_%^7(Y>!2=zc<cHcG=p7ZnUe7JJLHW-e~K}-fjifhU7*CYb0JsE(D1ei8mcV;sp(Yka&+qEHp^G5F}m*'
        'WC()93xz60;w5*+xfJn|OYYc{gd$#Yk$5TMC3ohz6!DTv?&R-D(B{ZZoI3%Dmor6f;#?$Nna(>BZ=H|C8-wk0*0!dq-M6ZaI_;V*?e5!J-PUM($Fj@Li?Le>'
        'slDwl>+m$eto?Ob`>T4e7TY#G&W&VCF>qto0DHTKS37@IoOUR@kX#4~FA8rug2D?L1flRAjaX<<cp)gf5XcY&g%=7{io#3ojC1MXC70Z>CkZ{g<f8D>!%ObW'
        'bLrtFm)w)QCqbGc_YHG1Q+PR3<Yt(Q!Yk8xN8xQU>fzP8)gEQEwfd*EsH3ij$Leg0wxfHtF+Jao?pcwH3*Xvp!l8#{tU_~b>&squr#1(*h&rgwvU;7K(WokL'
        'u$|pn&#|1Fx<uoJ<U-JR(RkAlG+xjk2#xn>#6p9{3qj+BK!zY_yill8G+uINoJ$igx#W&LNoe9F7mb%DUUFxiOA{}-<WB0I1aXes40BIN<K+q=ccff2UYX82'
        '8gF~N##@f1@ruyt8@nPls#+_4sR*zt_I7Pq%W%b-Elrix=|M<4Zim5KH|Aj#RoSEUSN1T(9*V9WdTU$GQqJ2k@J@~^1iO2;Rjs%&pW|GG#|z1Y;PK+|rXzT~'
        'pg|BG@6m{b29Fnl#|wcBLGXB?P^Eah<jy#kI$m<g9ea{c$4f3AFLk`+&ODboUUJEu)IAC29Jv|hPSoS&3L*CmbMbg(IzM~7zR1VpRg<<9<+QDA|F-pJX|C$6'
        '9fi0}-J_1T6?s%8R4K$QRh*T>inb-I#kyj*iq~6KW`A%;6L8hx$l49LVlZn7vg*nzCzrCBqK6*b1SDQaE(D1ei8mcV;sp(Yka&+qEHp^G5F}m*WC()93xz60'
        ';w5*+xs>seOYYc{gfd=ok$5TNC3ohzl<|^F?xgNX(B{a^Fn0nHFK3F}#JNbkGM#rMUYC!=D^0RRqy4k?b6ioITCa1_?u2br>-DON+7hp*za8nS2g{aKMK0>n'
        'ZmsQ5h_&>%Hfx7F!o4~0>ef1~9gezXyBoL_jaMXWhs6uYhG6kx@unkKyr4l47VpuBg$9ckg2fAg3_-AXp-`n*yyVU}mnvRz$sK!=P{m6w7B5x2<jy>oDqeEQ'
        'ozy)E-W<6Z=4NK`a;C`5Fc*tgrt^-)>+`XAV>ES6bxAAj!WFwzyIez`mR-?b3sr6HPFPnsTcg$fS#e~wAlEq+SLN76PVQ(SR((3QwlFNaQ$(A@vWJBodQ|Vq'
        'mV*vPgT@QVg`n}G@unkayr4l48t>7Fg$9img2oGh3_;L%p-`o0yyVU}moi>*$sK!=P{vCx8ZTwM<jy>oGG21Yo%}rs;vBh&b0?tja;C^loQuXQ(|JeZ4H=d3'
        'mUi`SUE3O{)ZunGpW5>4&63y-o3!v|*=$EkY$=j#8SO@4Ex%P^*{d=v`=g4kU5BfOUer~O%46A`s<O{$v<Jg^--EPhypUW78ZR1eI)cUv8U&&79*tON(0Cze'
        'yb#C`1dSI8Rf@(-?u>J3<0Y5eu_p;_yyT+s(#A{f%yVhuC70ZjyeC1NBlit+Gt+oEQ{-lti^eO{c}L?d^U-+4I4vsa=WRss)b3rafVI_H6={pM>|u%qyMR_+'
        'R5iA^ssgN!W;Jow4vGL<1sPKbmxF3;u~y~jQj37KOgWgOtBbdXJYD1PLUJKEyg0n+2o5i35QM{fG-9E_;f3JvLLfsB99}3?DGo2WGtQ-omt1nko+MQ9l8eJj'
        '6)(9n&!vi&TyiIMPl7c^Zicxh<nVHZkULT?4zEn-9fvm_@9@Tv9A0U|)skINZ=2fmJ3B02RY|pJ*6yBFCAFjYwruPo-so(#wGFm3TgY?dxLl}>K`t5*c3opu'
        '8N1Nh6~t9*%E3k3+FiZc`746+!;$0gLUJKEyg0n+2o5i35QM{fG-9E_;f3JvLLfsB99}3?DGo2WGtQ-lmt1nko+R|}l8eJj4==eh&!vZ#TyiIMPl7c^ZicxN'
        'b$Gc#$bG|H9A25uI}UG^kHgypTbnKIirCoLEv=<^p^cOP*J8wmU`fW_6n33-3p*{sEh@Y4SEbot>%uOGnp{=3^sHIBWz}d^UzY6@l`6Y(W*YlE#9IAo99~E+'
        '1cw)gHyy#@1r365c#lRbG&sBv99{@y2!g{4g(}72C3nWT^zf2P?%0!r9$s>Bc<JFKcjmeD@RCdJr0z+u=E%)3cLEMCXNug!xj4Ksop&7GIv<C(m3rL9+ZC*('
        'EtA&b+BU6e>}tiY?w~8Z-E*rVvbN(Enl4A74a1>NGq8?^edx6gYHe!Ju5`BPTZSHou7{;tmOYGeDk_i03(19`@uKmjBWS#!K@b}6(TIfxjTeH(3xNzl(0HLx'
        'rD(k5&N!DUUUJDDdy-JaOD-BORlMZRJeMk7a><?4Jqh9*xf$kWrtxy7$jvYpjaR1gj>g+$RK+U}s_WCjszj|_yCSz}MIH^&R##=iPBq@f+?}G)W?OGdyE;6+'
        'w2O(gVz@^aaM6Zu7>o{s+1ZM&>rpbS)x_#XS0x%RBo~6li^iLdpz(qRL1?^3BNiGoUI-d51Tq9c<Ap+%qVbYD<6PQ!$t8E}NkSVhxoEt!@sd09T-tcaC3o`o'
        'B#3k5CeEFJ#><%^H*qc+uT1A1jknE4<LxkDi`FLkD)n8pG`G=L*_$ckMO9_D--?2&rM`t0|JsM3{;QY0k<C=KeNZmiVzer|Y7pz-v{8<;HIKYQm2S;S<{E<+'
        'k_*A$#o$dxFnB?OAPnB45ep3lF9d@Z0vUo}@Is+VF?h+HaV|x?<dQq~B%z3xTnt`{c*&i4E=9cLl6#W(Bsg>AzF}@=1}|rd+zfLucx5_28@!>&$KWl3UBKGW'
        'E2|=_2%fc8#ESFjoY_X}d~M65O)%wKFIj~e#i|tR{sc*nwOKjr>ej9|)*fKhgF|h5(H*2R`+EyH6;Y((D%uCpI6PiRE(DJkk2f8`;{^?Z@OY0#EHrq$5IkN8'
        'WC()C3xz7h<0W^-xis;TOYYc{geG2c@px(CC3ohzH1U#4?xgNXFz3k4F!zK!Uak;wN6N+HmFc|W@w($Z-fA3=w`dx>6IQ)h^-CMkKufhrMIIG(R7_vr*w$>+'
        '_SqgLtNO}?kV^KrtZb)QJzCw458pD%dRV&4!BmI~9Uk4X?=cu!7F<UxUPvwkix-PG9l_!S4T7+Ek47vsSiBG{UI=6eg2fAkD#hX@cgDH2@sdmK*pq}dUUIQ`'
        'Y2zh#=DD=-l1uKS?n&_G$jvZ!q82Y#2)S>Vi^VI`dB@`Q*;u?CeYn~-t1YpmsG>30Zf#wQPFmUyaUJYdU$uYbRo<7jH(NT>o7HM!?Wk>g)E8^bZ{_Sm@2E;H'
        'ZCP3r>!R(UFqgU=JvmBhJYGmH1dkVwHyy#_1r37mc#lRbG<duaJYEQ72!h88g(}74C3nWTwDFQl?%0!rHePb^cxmG$cjmdY@sdmKr0z*D=g7@4cLE+SXNug!'
        'xp=%Xop(ImkdMc!I;ohMWwaIDYTp9&g^09;7^m93Yx}RN+Lrq|u6K>?n|AcimUdQSE4xv4r%)L<+8x8X%N@#YG+k-$YkNDv?(}WsMXlGX0EZWn3&G*V;Y~+y'
        'ctL|89Nwc53k?o01cw&_8G_*OLZM1=c*&h{E?vCjk~{V!p^KMX9A3J3$(?yFUA*LyJE?mTtT}Qs%+1W<<xG*AVJ;4@Oy?bkx6G)EH}<Gtbv=YmCHq_UL9%=g'
        'Jy^3;DsG)A6}zUfHQp%4uKTQ7ab1Zw>+OPE^`N~y7}4%PZt8D2ay=7O56xITZHL7R$%SC?V)3RUSiGP?5Ek#zh=m4=7lOqLfeb;gc%e|GSiI!UIF}|~a>*Tg'
        'lF-CUE*39MyyVV2mnL3v$({T?3EmvJiE}4l@p7ifO`MCxE7N($;*I%OyrC7Jv$YM~=*;3>Cxx^crNy?TL{-k*u(k<{ckF}hr0R3DYc{s_bDGB9LETQ-qnx)@'
        'L01ODH+C;^P+8g8dsz1vpSHx}h2%o8c(HiX5iDNNAP9^1Xv9K;#S6jWg+PWNSiDfEQY>C_XPiqHFS+E7JxS=|B^QgAE?#nHo=X=mx#XVYJqg|%xo?=8nZ?VQ'
        'A~(ZaEMA$;I~H%1kHxDUtm<m2mFmsHT<=P|inrDRSW^b>Be!}rebr6YW?3Pnmi3Bd+-NayYmT4`+QeJi705a|wKtE#YpbrNN4pu=JJ;i^Bk@9VAxOMPyy*xM'
        'FK7^i#CtSip+Vw>An`&VLl7ihC{!sDFS#?$rHYqaa>t$|RPmCF#7h+~xiinDikDn+Cv{JPHb-uTxhEv?a)ppPQtr$p-lzX~{PWZFelm4;-q*gkTRu+cUw?c2'
        'e)VyAakcum+CK8|w8xLl!&CP8;%fEt^~Z-L;Ns)*esQ_DUp#-NetvUxdGYb)a(Q*}WpTS&JZZmo|95e9d3pPFaL;d-pBAgz?IVA^x%#p^ySZKcyt-aoo!xy{'
        'UO&9-=Is7<xqNqaeRF^IpMUz(U(Oysy8q+Z!^WTf{IE+ut$zM|ySQK7T%X-8Ki+&<UY`AQd-L&Z`OEUd=ljL`tL541`qSt8-$Qp)<BRK?+m8>2v3Y#`t`YFC'
        'Ym2)_bpF@XFMqgPepo#`@$7b+zq<bUk7r+BxjegDy}x=ucV`b9{&aJ@-O}RfYW?nEcRqZ+y<2@*Uag;Y>GSpK{$Ue0_s>_?`NzdC7hezi;&yqry8OJj+Foft'
        '6u<uy>*!oq{$Zy(_x$(QJRi<#xhFN8U%LnJ@=DvP*X~iVcGbf__1;7N^@qai50$S!6kmU+dhMa`+a5kj;LYAc{`H5#>kpN$KNMeosCxaO`t^sJ*B@$Mf5;UF'
        '9y>4|?!bV!10&)N42e51ChowXxC5i&4h)MsFfRVUxcEcY$$@e42gb!87#DwFT>OD?@dw7m9~c*ZU|hn1aR~>;B^;VS2gW5F7?*HhT*B_S?ENTu{MW<(J^b(g'
        '0b0Q0hy'
    ),
    'instances/I004/medium_1.json': (
        'c-rlqU2o&o6-D0*^gjrGb_3qa?|wYANKh0g`jGam7#NzdlBlqyfvuTF3i97;+LKz=rhPc^&_}#pK!A+5DQ=3F_nP8a+UKX={$@5ixm=$wF3vvAua@)G=H&OY'
        'lehEh#l>>9I61xj{q<)4{o?xO7ys^loXvi^``^uPmgn8(n{c<`t#rGaw-@`{KX}dUMyvVdqI>0!d#}9x#l_njIr}PmsD9|wc&L8dY~SDR<!}G^*EfIt=G&9|'
        '-~N1RI!8C>+|9Xgb1vPSD>vub&AD-NZrz+i=4b7<iUq%AEcmTs!EYf8ek)n<TgrmpS{BAy%zpXjo4bGfawu|h6MyZ^&DL#M*t)F>Ten4F>$WCr-Ij!{+lsJt'
        'TM)KxH#b|io13lQ&CS;D=4R`6bF=lkx!L;N+-&`BZnl0mH(S4(n{Du0%!1!)7X4PU=y*>Soo{6GUwb3Fb317}x4!^8w?6<oxAlMLw*2qhR{x#b;=glS`*&_j'
        '|IY75cIS5^yYst|-TB?f?)+|KcYZgrJHH#*o!^b@&hJKc=XWE!^ShDVMaO$Gztt@It!B}0HH&_$S*%{@LreF+H=l5WcZ=1{$CLHh=4#Qs{L`VGtk&lbKd<Z^'
        '^QX@^s|T~<4qP}S6mInQSL?U)x66y=W_$D7@Zh*l)^Go_c(+-8Ts-_}H0!o2P7j1SKTtvxp*eg}TOBH;D)pgK9c~j2e=gd?*Bow=>A^IIFAAZs-cweJ(#Sh#'
        '+k4^7{t5o`;fa0l!|Y%@PzEXc!kb4<{M*A5-|oNe;il^ktMlvo$+tiI4~8p~!$C2X2gB8~mL8nrDEmM$l}Dz;{$IV5?l08!;ragm->Xwp2lbI9>0<qEesT70'
        'y}I69&6lf<4BJl+uYi+x>&189E#EB{J=^xLqkWULU*olpzV@N?=3tYP>&5E&_MYsIe>yq*-PI4>K$Q>o@$>0(2ARPd<+aZq<ZA3eX7HZ<+G)<@@Qf4j3itQy'
        'K@QoM9A!pyl>I$_ln-|D^CNd@?|)d@AMYRgu=>kC?=PXAM?CTDv4=eI;X|JJ)#C2!EUTxU{$yXpK~I0Oui8=`r(_SGgWPP>$~L7wm63-qbs_s{4wYJ-uoUu)'
        'NFPuY@}x$rnp~a|*)M9vJL>V}VkHM$ilQg5;6c*FA4r`hKT0V)hk9h1{l%DOztgjU^!d`@2{WPhHPI_xp1|e@d&+ol&I5Q99^|9GvI0SPfzR-0pQTOnS#<V='
        'pX+jAa?!YJiC>spG+daUePJHgMe`Cf507ViJilI3cw9A%o~y_6ubT1;R{1{Xp^N!w?D<v0=u|aqg4E8mA}D3BAoaDnHfnpFmuwTHoR*h1&0Pyyt`$H*-+SJL'
        'Rv&YDRW3(Zoj!dE^=)-0RZ5=~bwlcg)D5W{Qa7Y-NZk;Hx*>H#>W0(}sT-nEH{`<PqM<y)MT17&kO~kLpqHu}GI~enLEZ3)x?%2AH$15KbtNwOhF#tm-?{6m'
        'dr}vZvSBT|k)6mEv9u4SmA6nAr&gp^sBA^^vI;30)^dQcu=f)KMMH{)6b&gFQZ%G!NYN05q9H{?iiQ*oDH@_tG~~kMqM<g!MT17skn#`ZpAm|NjNT+XC>lOd'
        'G%TEohMKS$gHiwM%3!ihD}8OU+H5XUXh~45O0yeI$Xcm<>h}ocJCxe}rqOy|VK%$zsh}46^+WNh=ypThkh&ptL+Xaq4XGQVP&cG*NZpXSA$3DE>V{mHTr`wt'
        'xM<L*8&UzH0`yXKLq_lDJg6H!Q8z3->W01F-K*rQadm4K#<b+tXp2NUqqNlBlx7}k$fF$!s#U_;E@SGul7Q4K=60J$HLv)(A!S3#hLjB{8&Wo;Y=}bHkg_3V'
        'L&}Df4bdnYa$$1OP@UnTL8EL)0f+*SXKzDBZ{i&>lPw$OXW@~uVg6XzFrGbKID8Px`Q$eaODVeLg%QQsy(-v6z!;4NgE#w$jkwD;RcRkj)f(<y7eY~@<eSPS'
        'rR0(pa>%V5PAlyVn_LcAPrQ6@vT1FviV7r^%vVy$Ot{)fMU?7lLe<sD)?lgAqEPQep>B+tfa+O~eu)R=c({5@vw*;WCgt($i?BSFFTXLMll4fa{?33-)?=D0'
        'Ap@F}$21$?h9e?)@I8V?x=pI>m+^fu-{)V2ZMx7)^n+e%;WJ8Ybt_*8&*Urh+WofYYvkfp)C0(m%4ogYksr0)X}1vWB#Kg~dtm@Sz5R`w#^zx10SHjp8aV*B'
        'LFr&GU@zvn1@@9!eH82^6$$Jm!FdSwf&%t}0``LHsDi!VF`~!u*V!0Qu$ReXJ~N=N7keqeUhv3XWBNS<3idMEN=N}7;NUp17e+pLU$7UMF8A0=?wIu=<VSAg'
        'i*$^OP$sb)z`+y)D3j9WPL$MXB<dv>_n>Jjrl1ES=SKM-tFwGZybQ>KsjH{WJF6Vv1>nV8u>f9DtBeA?q#^;lBsdQNUQhsDPyk*~9aVrAJVx{&=LHXU4{~1c'
        'aQ7hR1rK)*a$fLo_c;EX7fSx11}_V|F!Ha`7vM#v%RTT?_yI3P9MG9Z*o#&OlOS0qvPn-LB_UumRi!kJrXy)IXGMsdVn~;w0ZdF|AUYj~(%2C*8uFsOml_M~'
        'xqYKBFEB6Wq6PDkT5%NSB^3$gCBb<J^MV5Nf&%k`>ZroJ;4z{HAuo8idl2%1hr0(MFL=0n5b}bDyGJ?*DpmhiOdB*FpG+9}q<mpsWV+llFQsE|qXFG>lsjn+'
        '&ZBRWys{CFGT2!$nlO_ofujjC>ZOE>b}ecR+NT#*Y2{t0m-cYd4oTIJEFGX1pci}90(wcUItuiXiUjnM;5-C+K>>O}0eV4oRDoXb7}0~E7d+fO2ztT8-GiVP'
        'Jls79dcnipW19Dbl>NaC_AkQmI~y_b$@>Dm$aJ}fUaHTBUgDSPY!vNq6QN+*Xm>v<g*z#Q^Qhv0td+{3UOMiivB{WF4(J`E%#B6r^mb9|dGEnEW4)b=q7iA+'
        'y{!u91?a_GwSZnytBwM_q#^;mBsdR&UQmEuP=H=g9aW$gJVx{&=>-pW50YN+aQ7hT1rK)*l3ws|_c*SVkn%gY!L*?lMt-usKrb>~?xC034|=KU0hCEQKxvF*'
        'm)<5nt(DQz-_0mLRAeu*->4}rc0fxI#w0hWn2v90Y~H4auF>QdL0&RV+{r;+Kwiu>3*;rW+9=3NDiX*`g7XmM1qI{<1>^<QQ3ZLyV?+;fUhr`DAm;@ScMo!2'
        '@NoAa=LHXUkK<YiDZT?6Ob2;k<dgCRd6DUIkGwQa$V-P&1iMdBBOxxihMmYZLC}v{+Y+gJZZsGQUunOi7;UApLuT~&VzeQhT+QVGD{<F+ow~7)N8@WEIWIsj'
        '_NoQ+l3H~X=p_{i=q15<2=syi^nwEPg6gOOz2GsT2RSczxO<TEf`_{YIWKs)dyw;jhr7o#b6zO>gB$E$gyTamjC}IGKrb>~?xB~~G3P}glVU(>if)rXO__87'
        'D3YvF3g^)dFwb)%#6`U%p`|}-rMB{8w2x6PXiurUO|U^8&3Vx-N=p0W0ptbb#ay#MUQ(-#g1n?6fxIL*4?$i~KweNlUQiuXkQY2g^dRR24|fl8Uhr`DAm;@S'
        'cMo!2@NoAy{+t(z{=fz=i@Y%MuhJLfMW)L=@)9yX=0!tXv`bMTtVJ<^^vHwV+o&pxc0%0|);3?GN2nN#_DBi?ni)kq(IzSqq`Xfs-g<A+OB)C9J|w+>z1Zs('
        '*h^~lQLvX(B(RqR=ONe&3fKz@*bAzo3ig7>h#n-p;Nk8;(hDB$9wfcs;qF1w3m)zs=}@Q?{$DY0(0F_@VdRtY1$&X{vWLBd&&OW!FND3cf_~)6YzQ5ql!@>n'
        'wE!BWH2G<wou!iHW_u$AY%0xuX>G(s_Y>q?6rxmmfZ|n0BWR{mbUy>IoV<p5fqF5QEvT2&%A-&(sYp;S3C=^P7Zj)$6sQ+eM-}P?j}bixd%?rqgRmDo+&u_;'
        '!Nc8yuopbsJ*Ih2NZlXaVE-Z<zrPV9pS&;Bi%ge2>Lof-FOoUZR!{c^>JXB`4k6KOl{U9Algu_(Fh(O|YU^;i_bJ&b8hlgKcC1WKL!;VOVzd)tl%7!_sReog'
        'dNEfmpqJFDqd+gINI)+M&O@LV6rdLrpchm}73c+z5j}`{!Nc8ys24okJ&1b2!`*|Z7d+fOj%y{P{0?p~ZRmxOpR6y?i%ge2=p}c8UV0G{4KoR?9S5U<Csk?S'
        'AsuE?*~u>X0L-M8{T#Mn3Ryj%!I3m>%G&|0lLiFM3}}m#*LFOO(neJS^#b)`E?ZD9sg*~eUQ&^uUJ{&#P%kJ@FDOtisE#Vs3mzkS5cPtGy9ZG(c({8I^@4}H'
        '2T?D0xO*JeN=W@3-e5Y^3nQPDFVu@nmp$sG@S|RWw$+JtluAzoijW?K(je7<S4I0(J=BYttr9|MH%c17uhhXl8f9E6JJ&_gA_a-cp5z&z7oZn&)dG4+tvU+y'
        'l8OZMlHfc9dO-ntK>>O}byR^~@EFm9s24okJ&1b2!`*|Z7d+fOh<d@p-D8?jFO>bk4fZd>@u3$+K6ziD7nv@5&`aqDy<`J|RJ3_fE%b%-2GT?np*n)5ugKBF'
        '(hfjTp)dfFuDwxd6D}I-q8T@uzS6dKyCrR1lxZ4FZKuHiy#T!oShav&Qmc*vy`&-my(BmffnHF6UQmEuP#smE7d%GvAn64UcMp<Y@NoAa=>-pW50YN+aQ8U='
        'q!-Hm;07-Xy)g2x(iiAOrpq4mQhh%3Qj7+@#AwHoXyizlOSFnj%H(E1OAqJK4Ct+-l*s{!(orw=;b`nkF@V9TqV!fO#au&W8Z*8|wrC>A3&@MPW`Vq<RvQI*'
        'NksyANpK#5yr6)*pn$xfI;tQqc#P;l&I=yy9^|~>;qF1s3m)zs<h<bF?vW0GO40un!v>AVClf|KDPNEmnJ#<COYMieXiP~_*ffTKAFcKqIwVs<E<4tSLmK^3'
        'w>F4UDlQUj;3f`WXR6YC>ynETg!Tz}utR0?0dKvmpk7cOS$LpcUQ>A#>LnEk>LtN>2=#&j^@0NRg6gP3z2GsT2SG1*xO))vf`_{YK`(f?dl2-3hr7o#?+K~<'
        '!yD{hgyVNNV&s$eg?f?cvPZo%e$<ObnFKRmq^M2KBWo)o?W7|=3fo-hkdOttvyw)wXv?NxACBh5NQg_Oc`@2sNwaA}Zlgtw2@+*x1@i*)VlG-RFR2wrVO~;^'
        'U|tfOhcGWFFfS-DFQ|?x%nKePdXV&jhr0(!FL=0nko1Cwy9Y@xc({8U*GfqB9ok^p%nKtwSznkJnJ#<GOY6tH)C2nWG#Z<t+XPbyd1*IEQZGSKl%5HpwYQ0l'
        '9V?^Fm1=dD{FT=B>Va-5vp-bU<W|m12szXX)Qh=nLA|6_9))^IMS^-sa2`Uvpg_H#K)s+ks!%U@jOanq3m)zsB)#C_?m^NE9_}6_z2M>Qaa=1Q^>=uK=}<3>'
        'd{VwpFEU;3sh61fQ7;;JqHTyYx<u&^B|jvQC1{R|GB=8Tlmpx~N~I|VguN*7BSLFqFpAvdVL;4Hu-`;!hQBl=&<oIuxoQEuq*fgTdPzkBdP#5|0==LBy`TWS'
        'pgO8RFL;dTLDUN#?jA(F;Nk8;)C(T&9z?z1;qEcbs29rq;0F5_;rP%CBcHr4(2Go$J?JHTKJ-$4si>C$eTg(jMZk}!%*!FY5|n4DP0S-mB8qfU3Q;K?IpUxx'
        'Gea<x)+A?o6m6~)2XrcG8*?Oj(sQx`=mqG-T(y8+Qmc*vy`&-my(BmffnHF6UQmEuP#smE7d%GvAn64UcMp<Y@NoAa=>-pW50YN+aQ8U=q!-Hm;07-Xy)g2x'
        '(iiAOrpq4m68)f;N_mXN3^(b?e$k|tLg|#&4mZ)`X><EkZEce}rP*LeIw@%%r@r1w(#xob7O2w`Xw!2_<pe756B?iwpcix10(wcUItuiXiUjnM;5-C+K>>O}'
        '0eV4oRDoXb7}0~I7d+fONP5A;-GihTJls7<dcnipBOL~nvi~c_4H}P6CX9SizCbTBUG|`t+%f4T3}7v4GsZ>H6b*I>xpF7D3C~DNpPulSXa~<I&oTgT5o__$'
        'b0r5?3hGl1XvU<Bj>fzc^frQcv6n1}m()t55HG1n5HAVNLx>j?h!+%y7gR?T;suWpJ&1Y1!`*|J7d+fOh<U-o-Gi7HJls8|c~3~qAJ$<1A{@WB5hI_xFT{&X'
        'mp$U8@FQMIAwQbjW-YW?Ppi=;x!r`Q3?_G??mcu()MiU^JQ^U=XzWaFvNL@RhK3L~;$CQDr`o2EBq}H5E!+#-i@9*Yy`)wkg?mXwf_q7D9>Tq#z`dZry`Va('
        'a4&d_=t0s89_}6_z2M>QLDCBz?j9t);Nk9ZTq_|Jc!+~(b1#hiWPRaYWV-BeFQsGBi%>3_{nA5vG-irRsDvR=u0vWWX;Mno3hANAE}3vIx$L=aO{yf*Z5n&W'
        'ilPL?URpccMe&(DAJAQ?0(${_G1o1ym(=Q`U@xgiU@r;IL$DVVuoo1t7gR?T>;;bzJ&1e3!`*|p7d+fOh<m}q-GjInJls8wYbB%r4{$IY?1hm}%J-FHFL(dA'
        '{rPVC+_5ct&z;V$7q=7Ur%%7%EH4*l7t70K_nVu|Zp$F~o%hN7V)^~*@@9&iT`o5B^Z90eUn4nLU!0#^uFn@2XCLQR%lREBbN%15i}UlVUrz4H)#CkpdDZ>q'
        'pX-Z{i`n{W`TcS=znERWTdZzgww`US7K_u_YQ35L{p+v4o!ypV{xG}Q`Q6VqhxFa@`wv(1&2qh(T`exx9~bAd@2=LDv&D~#cON$Mw-<}qa`pbh=JwIs%_+F~'
        '?|<077<d'
    ),
    'instances/I005/medium_2.json': (
        'c-rlqU2h|~nT78c$bS%g-5H3i?@jh1L4qK_A{W`*1r0;p)=adprH1Y9jWo!Ak7UoRZJjdT>ao-;79U`MX&;yB)Cb9;>wR?i<FEc>HoLglTrICJzbtN7i}n4*'
        'f6gvGEbf-qtM&5Y-NWzi?iW8S@Akj=`{Bpg?8nFd?SHenI&6OL9yffD9(MEL`uX-RKJ&2AdU3NneDa^qKKbyA>koT*{@whg`uU*xWA)4Z_S3^&{`{A}{qawK'
        '{OiTjZ~yhqboSAli)hYeH0LUsa~;jOiRRo!bMB%!yLmk8c%zt$H;lP><Cu##khypxnTt1+xp-rli#M3Lc%zv=*J$?hKi@z8<L5(>DV_hNQ@U-m!EhUGEZjyL'
        '3b)Zl!fmvHa2stL+(sJ)x6wwyZL~pf8*fUtjW?y+#+%Y@<4x(d@uqa!cvHG<yeZu_-jr?|Z%Vg~H>KP9c%zw*I46rYn)!I6nJ*(x--};5ecwfED!XVcWf!fX'
        '?4mvOcF`VsyJ*k6U9?BuF4_}s7wv(!i#L7W#hbqG;!WRo@uu&)c+>Y?yy^Qc-t>JJZ~DHAH+|p5o4)VjP2YDu;+!nrXclk!zVq=$Gaqj>^YKPAA8$1C?Kk>U'
        '?eM?%KLIr#m+So>Wt+?U+vVZoKONe|dUN&iue4{!{L^1{>lb6eBbsx};OzBJx0?@(53B3d{dWIb_u{xOHXr_X`SE`BW%=?C!r5WF`kf)Td3mh(PPS=}cjINp'
        'WhIJu`Q!b#vN--!C0>ObjvSzuZOTs0ypbJ?RV_-Z7sEXX@1Ng?-yL877eCC7ZX3$Ul;^_xS8mP+=^XRtAAGs(=JWdM?x`a`A4!hx>0FKn<s{0Bd)hO0AKeEp'
        '`#?E~@=D)&{v^IQJT>o*@5%o^L*Jo}TzzF2yxx3VTwi|Ntncn`7pwKX+~OZ!ww8;Jo8|Z4uRgApJ=^vV-hG|FU*ofH{_IQX{m~{DcgywN!`$<?|8;TvyW4*p'
        'ZfN~-AOCvymd3!1iu&0%H-_fije#5W%|4sv$l%^^((Lb5?ahtB`BSzA?o`zMy}dOQN3G$N+2*HztnBwEul=R}^FN=OTF<LCfBD+WHvjTv+v0Zl_{F((=q=p*'
        'J3r_x-2A&v-bMMBFWnBCIC&8!uh=SiSyorFA9)QY@5bh?w7p7sTh@qID{sr3oQ1wREDHOrTXSqx7jmL<fKK01%30~rRJ_g0;H}`h4DaML-vz$XU4L(M*I(=P'
        'K{}T-xa*~Ts*~wF@<P2h+7q=BYA)1VsNJAa6FPrQ=v!!Wv~y_Vf0O(zG#d3d8&@-h#zmuM<U&iUQIBin`WC$rk8kGj_7YtcqjhnYlkj+Z>#9#!0REbnR_5!+'
        'w-=OsjDm7+1^1}<c_@%d^|R2r@3C<7q5W<eKVZjN;P&?SLmDSlUfIuF3d*INL?PQ0S~?eZSJ>xOI(t8jl(Rd&AVNu*l5+A@F-ppmlqo4wQbwVqj54F7jQS>('
        'k}?`qKdNu=3RL~FXw-~cH0rZy;~KdrmQnP3QS>`|NtwHxtOq4!=>|_F<swo^xoGT+Kdl$*SCTtX+GapiSAz<R@Rx#nzc*Y;6<qTB=1z;lja~TF61RRsTEG0<'
        '4EUn8e5%#J!<vdR6=f>QsTaklC{t0UqD(~@g^DuDjEXYqn^Y>wXcYY@zJV)H^vj}AGjh?W&!&z4OUl&aGOqbmV+ow+E|1QGin4Trr;2hJsiIujUjg>^*L&UE'
        'S|YAL47xJ%s}K9>OfRS3w3fs1jU9unq1Qci-vM#jTD&feuW%pEN-O6b1!W4#6qHl1iBV9dpiDuTf-(vPWt15OWz;vR6qM1Z`B8g=R-opWMWbfqqEVksOLOF+'
        '9G6MSuS#vvYCOJ~2L)y622Ta$Dpo;RW2SXIUkP#Uq@wI}o7!F@Swp28Z-4o@Coo#}<Fztf+QnfF%Wkx!tTlLVyZg@mrnQ`@^CdN9YRc4<Q!k5AQ>La&O_`c9'
        '3N>Yv88v0pH>uQ=(J1>-egjyb?3YEOX5^w#pG_P8$VEji<Emf9I^B4jZJqAP)|87&_exE<c&(=FFT+*k7hjBhy{tU{t}DCauM?Ldh|+c8^yfqLbYXnmdB05|'
        'UuEt&8u?VGG1ra#)#^e{qL8(nD?JPQTC{$^;WV-zQ7Tbt@oIG0X1UDsRx8@nrcpvl_BHOT>fqGMk%Cetb@vHX=c(YMKmwpZ6riFeM=E@aas(bpc#OY($c@M2'
        'RE>2sv9{d!$$LzP%;3gP-XqPCl^dU>$GAq;vBMDfM)iF=h|<Mqt+bFVec#+#{d~IEl#ho^RYKy_iW3RU)RVL!i4;96N4zu5kCt~h07jK@fCnp~q~_KE?)T%`'
        '0icrZxiOJ3O%(BR1?$>|wseIIP4IBSO*uKhc>y<t5>nu%;HCo4L%6BDB)F+uyENPs3fvS5+!ShND%=zvBk&l1!IT@1$0!S?+!Q<l9@9ZlxbbjPNyjg7<Kd>x'
        'HnKuy;Cs%-dVX$-JB9D5CaqKErizH%l%`7w(bFi2BcG~;3~H@4i+UL?-9|H(>cZx@yzIHF2Cz#SWu<Xf&PaID465G5sh+E0hg<1o)&-n|q$(ZU6iP^en}VAP'
        'JP+Zf@{-`Da_!P^Qz&p#C~#A#nW=D7c#Ob<yeT}A@gQ#sk7PW^o5CX*5Avq)NXBFQc~g)X_?~JSa9VDPJB4pxe{fUMt)954G9EY876v8Nn>VGrQ>!cY4Ol9#'
        'YzG893GdXj#?pNc8B506g1t)swl-|lbhdfXhFPXw_N&!vAtxmlx$yRCh#kxHp#&AMDX^));}C2rF9~ca*Deh<g#tE(0yc%3nF=<A#|S)#o5CX*58|fqNXCP>'
        'DLj(#AZ`keWIU!rPXmMiqQu9hxKsF^s<loTo2uerQ;nib8q_5Gj+alh8u+B_P+>Djbu%DgsW6U55v{$VYXY{NaXh`Gk}f~!^xSJ>KN`n%xbjw(RByVJaAswt'
        '7#H9aN=N~m0-Opw5CNz1k^rZ2?b3i#D1cKafK#ZMsen^>jKG7uDLj(#Aa4qfWIV{5!Xp_E@}}@e#v{!+D`*BN$~f2Q<4)mws@6JXaH{@#aLS(woNB|FOTAo>'
        'MoB4OR0+PLOjKJLF-!+9A)s70fZEdiG<Il~l1p7<E3KUAyfLoW!Am2k21IT3WLwFn<XVt7g%VW2rog5Gk3+Djyd<!xT)Q;b6bjfB3fL5CW-8be9wYD|ZwilO'
        'Jjk2EBN-3!rtnC{gS;s`lJOYV$O@Q&Z$O(6Hbo1Wyf4_4bgL(9s)>h9_2fJ0a&ek2C0tM;N?F<|Rb6;xy57X4t{A{|iFaKOSlZ7SSy#R1smWGlXRn>tI(wPE'
        'PLsa|Tn!Z}uql*~0yYIU6?hziP30wlP3799!KP5arcl79P%~4(rtlbn2WeAyB;!Ha6duWVkT!)!G9IK&;gO8TxJFjM41CWyXN`kR(L%EH1)Gv?^@L5e@vy1Z'
        'UOlcIum+x{JLxKYjWhC|dULD_10CuOw(<flX{wg)XKsOB8g+Fzz}j9XuNkoTV5>-!Gmh}EjT}!Y$5Vq%p@bB$DX^));}C2rF9~ca*Deh<g#tE(0yc%3nF=<A'
        '#|S(~o5CX*57MUaNXCP-DLj(#AZ-edWIWPLn*z)LL>VVG#ht?URFl>zV^du`Y^rA!I)g#d4?QFr$)^O~QAWy$U^;A4*_=>S+e%RxF;?oO@l(Bwly^2Trpo~;'
        '={4XQ>z&bs5G%bFKvO6o1!xLrD)2A_n#xN8n##3H15Kd-O`!lyp=PE6P2n*D53;84NXCP#DLj(#AZrSbWIV{4!Xp`v@n=neW#D_NX~1crDee@$f&BqZNw<1}'
        'rrbOdHKplJy{o>J&c<~rZ)8g;(sMwU8gqrY9;*SIQd8QBF65_aQyP9%m3Fq&0GLU)QS+XQq0v&ZO|6IA0ZyTW6u>FKslWpfa4Ihea4Od>4LF4YIE4Z@g_@ZP'
        'IEBXuJV=|uBN-3UrtnC{gS06;lJOvI3Xfzwro&Hzgn**N2dB7G_@1h@P8ytYUk^?dCyJZW)TMcCLq5Xh=t6!9QWf?Zc$!+JN26d+(Hg7b?UkP82sK5^+w0_2'
        'g?-F*VSMUv-R%oj4p>G|x6zByR&Y}&Aq8#<ZYuCRgqzAsf}6^<OT$f}z)hjRO`&F{!cE~Z0uKVG@JPmkz$rYE@gQ&tk7PUuoWdg+k2L43kQtCD<6NbWJB9D5'
        'TI-~_DIbrUY8Bwo;G@Qlm(ob3va?sKQ!Yupl-g2Qs1aDGDC__%U13idD8-OUZzo{MsduHlOkg3W?)?C4OQA8nJO$(wN=Sj6f}9FG5h17Yk|3vY?b47_D3DVq'
        'kW;9csgP56jKG7$DLj(#AaM$hWIRZm!Xp_E5~uJ;#$#L~D{Kb70c}F$6fI=(zK~PWt)7unMI>^ncWFGOb(H9-?Kmj~jM~D6v~(>xMX5B<snu925gH?3>X4(='
        '*yei3jlF!Hn+r46dK;YTN&2d69!xI0b8u5AAq8#<ZYuCRgqzAsf}6^<OT$f}z)hjRO`&F{!cE~Z0uK_W@JPmk#3?+I@gQ*uk7PVZoWdg+k8zExkQw-%bIuxv'
        'o1%qe=?ga{-Rc=PRmS6{Tx~;9wJNP0e58xf)yfL#N_e%MFI8#ClF&?5DeRJjKDE^VkW0Cwc0k&eoO`2bTZ*F<1FnxKbvNMpbf8lxAq8{_bSm&j1f9xD0-egW'
        'OM_0KfKH)+PN8O|f==Nv0uLgm@JPmk$SFLM@gQ;vk7PWEoWdg+k2E8vfHQzm#)(dGr|>=1q;=BhR22`MQpl$ez^PQksIvj5R)d!+d$B%sSDZ;#tP@zsX;@TO'
        '4OoP*wKK5vYA9MJF;q_DtQ1<C4>;4p=FyZst4qi!l#l{B1vwRXB0^5(B|%Q*+NB|<P#~vJAg53>Qz57D7=Z_&Q+OofLFg17$#@Vtg-0?Tgihg+jK}yxr(iSi'
        'J=HYewB!_b3g5u~Ag82TJtL>;uP3L<Q;}0jMHTjPbhU6mZD(*&y$j3v(vGw0VY}J^u~-s1rSVZpPR->^y#`7NspJPhV|o(05}zNiXK~l$EXC0}$SIVd0yzaa'
        '6?h^-PUR&*PUYIAA*WCvr%)iLP%~2@r|=ko2boiNB;!Hm6duWVkU51%G9F}3;gO8TbO36Y5LlG><P>)b-&3{LNt07eJaVdN>`bLf;T&T%x;~=Exd8!60tV^v'
        '4O^bh&U{h?O1IH7FBOV%qKJD>l9uLX>3NBus{rb)k=?Wn+!RVkft!Mx3Oo<trt*^DrgH7la8oF7Qz&p#sF|s7Q+SNPgTyI3lJOvM3XfzwNSwkW84nVt@JPlZ'
        '%{eP%1|-Tj*XrX=;d`pqI%#gIjmJ&ZN(K$cm#S>)M|q-oTbpE%hFfWVl15O~g&8m96w-3`vUg=`f=bR+CZpw)(en15=k<V-=yaXHQnvw|LJ28=Q-D)}2O{89'
        'UJ~F`u3Z{%3I%Wq1#k*AGZk<Oj}dqfIE6<t9t2L|k&Fj{Q+OofLEsb~$#{%wWChK@H=s=joT7zH-WPC6y45pqs*AW(-+=h09z~EIXM<C&6fnt^Huh5vz@*F-'
        '?VK(Os2N!TD(M1yO)DopByXy<$+OlE2$O2<)ek#4^@6}Dl%N7P1veFV9>PuKCBaSQ+NI&9P~fIe;HFSBQ{krY7=Z_YQ+OofLEsb~$#@Vrg-0?T1Ww_RjK{b}'
        'R>%x|&pBs}!%fjbvh;<Ul5X|HP5F65Zc4GF%7%OzJLbsETLpN;tF}X_ber17hnyf!PIIc12h(lZazMmWVZ&4!U8V6>JxlD_@ms=M^>AAra0(@)08Rl;1s;fi'
        'Q+Y{%Q@M6&z$p~KDHOmd)XY@CDLh8tLEsb~$#@Vrg-0?T1Ww_Rj0b^JcqHSIX5bWP1}Mrn!71((zNebBP8ytYUk^@ICjzJ10jW#19emU^RtS`$O!IOGHf5(S'
        'IbYlCkOD^<`BYgXlar+dHSb9vszLy%qOeggJ<Fb0t!_Zpl>?eW2`NBRKvRK-A<$G_63|qxT^eW#1!xKdXbLqm6=({N5qOX`g-0?Tq)p+Gj0b5`cqHRN+7uqi'
        'c#J=73M>QPQ%wU-3r%sS@D1z_XiB=(Gib`kgQj{Cpq#BJuHzMw^7dkNN-i}D6e*9T`%!pF@TU2I)GAGq>Kc0)JSRt3*yg(4-+aiai+4RhX#uBDLJHs%;8fs&'
        '2so9O1UQvzmj;|d0h~esoI=e^1)RcT1RkVK;gO67X;XM4<3ZXK9?5u+Hibtr9@F8cK|(-L;)7G%DSS`WS|<%o74g8S%9)8ueSnb(2Dzdz`Jx_5swZTrGb5>b'
        's4XXS(|{bS0U(uTKJ}UF5`mq)_+Y2plzgh|>~t$H$e1T_3MHrjP618@9*BTbc}aj%xpry5DHOmd6u>Fe%v8WBJVxL_;uIdqc#t@SM=~BHPT`S^2Z>X7B;%3h'
        'oE0<!6lI*t^l_)~JymO+G&og81gCUCI~(BXNj35UV0rmeeM~c{dk+ZI!(<5+Rdi<NQz=wbCF|Z*jlCdYtE5t4AC9af*yAqTmIi&vZuLqCHdTX7p#&AMDX^))'
        ';}C2rF9~ca*Deh<g#tE(0yc%3nF=<A#|S*go5CX*5Avq)NXCP_DLj(#Aa4qfWIV<-vI1t{8_*_%P0>Oo?+Z31-Rc=ORYk+5dRB+)I&*b6C8Cs?D&<qHy$+ol'
        '00wE4R1d@@ih60TRwGL1ZAR+&XW^Eb#*XWf4;2G)ttz=%l^k7D08OEU6rd@fsldY!XeuuWXe!q(4K#%UG=%~*g_@ZPG=;|qJjj~DBN-2}rtnC{gRCh$lJOvG'
        '3Xfzw#x=5nW#D_xIcpqfiWZWkZ|2a{<3ApLe(YwCWYn|wahG??hmQ5*Prtuk-7GJ!S2wG}Z}yu#l%$GB?~BFt>WB5szAIkdEbkXri~Ge>z3O6feRX-WxmsRd'
        'ep%eE7LS<K-Tz%)UtQh)d~q*sm!B4^+rw}EXLJ2!IosT>epsy+*R#8i%k}<ao7w&Ca`|qy-rUdr`wxHk>+GQ{_M6#$=Z`<{59#~W51(%r_p8l%cDuaUd|6)2'
        'zQ5hv%$EOLe*ApD_;9_Pt=6AD-#@&P++TwIfBy!~lDkv'
    ),
    'instances/I006/medium_3.json': (
        'c-rlqU2o$^dWG);?0*n^?F>}K?|fV&*u^5iA{U$71r0;p*32rfrH1Y9U1_lYJ*MrBB^{bCIU-$R`2iN#>0^<HWEIO4-^b_u^>_a;n_b*)u9r7g-xqhQ#romm'
        'pJo@I7x&AX)p~hx`SkPqhs7_;`^O*rPyNr??APc2d;H1jy8ifsd;Z{)^t7ALH~XJI*yia&>&5M|-tupITR#2Z=JTUG|7m`xeyde~tbTvketp`@fBffv|KX2+'
        '`18f<Pyc>tI{RSGNigR$m~$4)IS=Ms1amHfIak4)-8`IixK+%BTgF_tb<BlZ$XvLU%!OOZT)4H&g<H&AxYf*uTg`mHXR@(YvmgKY>G?l?9Ev>1`rrB>yA5{H'
        'w!wY_Y=iv**alnwx51YGZLrmU8*K6423z~L!Iu7QxChy7xChy7xChy7xChy7xChy7xChy7xChy7xChy7xChy7xChy7xChy-5BN+LZZ-4aRx=-NHS^(CGoJ_k'
        '(vtkvFD<)ZH^?s7{jm#nd+dVU9lKyR$1d1!`dzSJ^t)ic=Xb$=&F{i}Y1xJQ(y|NprDYfHOUo|YmzG_)FD<)pUs`tIzO?MZeQDW+`_i%t_oZd$13r_5Tg}3K'
        'Y1xJQ(y|NprDf;Ct!6&lYUabOW<K0%mdxMj3u^s;pI(r$FU$4gSJBPY!`-sp{N>Ot)|>0Y@1}dl{PKNveXs&P!)M2o*`xmTZu5EZd3CdT*gpQ$9US+?=JWq9'
        'zdWqIFAu*4&+5<R>E)4<l*dX{9VspmC3VMJIoY$%kCozhH!eH=NGThoiG9d<DSOW4ki|=cO3td1!^w}ga+!R_>wbz?;nV(L{oC;%9sFZ<G`1-3s_YA&-Wb5o'
        'a+e)!c=*}PxApb?>x!_yBpr?WT#g6j-IRlIZ}>%VG*({rf%0z38~5n`qrpY}YyAFr-2VTU`Xy>a>KjY%&F0JE=IYC4egAN`SgjvqI{bP#vo5}DmOuZz`m$O!'
        'e75-)M$=-_tg-F8ZF?wvI{L`P{c?T(^nm>@|9Wx!v%A041D_x6<L{TJOd1Ad65F0UX^OEY4Fh_1+fH+(aVK0H_IL9BPM$O_8FJPzqLbL)>9Zz1nl*1cHGlof'
        '%6>of)?1Pv|M@y48{T*NtGC{G`olM#i@W9X-{-E|UWLwo@||9V&VQ=()t>Y6rcqwxW%3z){Z}4t_2^Z~R{H+5k{6%y>QO#YrpHdXKUON!S`SWMxu&@oU7FW('
        'E=pEfuY~7`oKhvH#LHA($~G*0A9l1q%B$EnZu@^XZu@`KD~1$S>U<MNclHtAhf*3zj`lRCGKNBhjY=JrI@BmDfbXHr(L!p|EDjB=G5MK<A9etk{7gb7|9MRQ'
        '^O}V3ad+c!b{?k}WP{8?W<yjSr_aK2KrEooOF#1!@9CI<4}lrf^=#wsnd$<!QU;==$3=Q!4072f$!(rN|GG*EhrEyiys!!S$5dWv3f;3a{<f=TCv?vpuAs6K'
        'g|Y{N8WeJ-RSIhWYhbQeum&Hb#tCZxYXEBiYk)G%=>%)=Arx2x)ETS+<yOkPum((iCL!h4X-|G8A(KD&<ew&MKy{QV??IJ!^jXMAMehM?Ah*jaYmkIu4WyW_'
        'f9$Vu1zBMx4^&!lm#Vx*!e(|ZYTlu6uh4=kOsfXgK$YCgO3)prza=B0QmjCnJfH!ffw^1(8hnrfC!hhK0iXe(0m?L|6QIF|Pyh{3XMhIOTB-2@8Zh~pgw$H6'
        'J^7i0O#a}L|NKD%N~4r`-xoAsq&}nvpn=>jub@F12sF^Xt=dGucW5=+Q2tMhQh8&ifz;vwoPMNCJM@3h%mBM%t<%g0?R%izXy@`7U)qTdn%|(kCK~pf0UH1t'
        'm`fJ0!3QaF0viAu02=@spiFZ*0ULY>1=s*}25dmRl{zo50h6CeNWFF1lb=b*<PSdir#T5Jk5cA6DD#d!3mK{CJ%A15c6o&jvOuswrhhA6nWb_k$p`Z9dETLo'
        'fFunhS%+YO(oQu<I|LMnRgst*Ipr?A(fFWNjKqh>{YvP9^O;;gB@O7G0BK;aSC9rDq{0bl0BHbe0BL|S&FKVb@F5gP1JoI$0mW8|ypRS=ekLKs)@e_ECLxnQ'
        '_~bwTNl0y!8gKai35-<q9*_odyZj&xk}LNHX^^}{8u+Vr*5Kf;|KElU=08<V(gu#uf=A^D3V2j93HUGd@B0(|EBxcFj-Y_rOZJ>)_VE;Q7KK#!<vbI6FM2eo'
        'e5Mqvq7bDNFTL(6WY#HELOM9LmW!pskkN|)<zxl;0YGA$;w=ybKt`8^<%3?M5578pcA$WWpn#g7qDGCdgsLIoJ6Ye8Up!|aYH$oZzGF`6^j!Xgoq@-9GAlI$'
        'k8e-kX|B`^JiaZy=e1IwJ0*kfBz#Yv)P5dfRx_gbw(RfpS?%KG?tD1zE-P&oE-efmO*<3Sz?bIX<Tg{6S^H@w@oaM^Cn|eMtd2)DQ<vG?U8&uIoWO6Qq_Q8~'
        'D%0yOWMEa;N2pgY$wBW>PE|nfK=1l1pm#`y1bWvlf!=}Mp@80@fZm~^g5FVH!*{4MVG4SOZ*1sY26~5YZ0KDIdWUap=v@YShi`1?T?(XxZ*-8-=;$3Iif>O3'
        '&^x*PUeUWGAbKb0R-!R<8U?4gnY7B2I5s8tG+i$dMG3jmb>RLg8@<zW@Fty?J0mBr&ia$%n`d@%UPF#w)d47UHmRs5n&?&z@($%x1@aE^uD=3#hh#{QckL47'
        '9poJf<Q)p+9V#m19o02_hpG}1dWSEecaV4Zj_gb59lp`|5_*SkbiU^wdIz(EZ%>aiBkvedd<XD_yp!ASmAp&Ck#`zImnYhbR8TUFT9ekYbAj<RYOT;Dy40rM'
        'GCNJLEIPDd)eg1B(J18C2-+ojExg@+Hj!&uI76xTEGIhelJ}>8V*+}Ia;gG)2YT0E0lh;qB+$Ed3G@#14h8fM1@sOT74(ks8ooo72?@Q!m(V-VJA6m>CG-y8'
        '=zIyi!#6tLc*uXC9eiK337~h3D84;?LGR@DdqwZEaOj=lU7BAv@6f?iS+`WWt}0fi1emv@-!vYs(gv?W3nn&br%7}g30Nw0DEWF`Q~89mvlI9-gKpG7Km`oz'
        'E0K0+tLx$JP)=3g?%?kFD{yy6h6H!lF2UWw-J!tUp}^gtqQc!#Tf=v#7tciA;Y;Kl+#S9n`x1GFZ*;yy-r*aa?=+vOA$IT`b5f7rY?cwl_r0G#V&?Ah{@k4('
        'h`UQuyEAHGFkv;-W^|UVsXGPeypd+7*j*FDRx04<?NGczA;8i`5WThM<H=PYjT~{-AvaI6^;~LRb&b1gh!9MPyF(dX0lNdc>#u;_AsG_bUAqK!2X==7c83CX'
        'hl&bzM`;b;q24<acZV-=cVKt;j_ga^9lp`|5_gAhbiU`cQUmPZJAiLQ*c~H^@5{DecXIo^Vs}MA>`uGL=0?O@&6<_%Fr3nR^+tu=*;TPSZxeo%9s1^#K1*y6'
        'Puu5u`*1YuF3;`rR4B2?ZN5;BCKK8*$?Y@G3b;FzQx&*7xV!!e+#Ql3!QHh>aCdNbC~$WuaCfMvaCg+!@Exk0Lfjp`#NEN&;XAS~ad-Ge=S$ojzR~%f*Gdhs'
        'gYN*o6Xot0QG8qW2X`m8-z#@l2IB5&JkEEZ?2-=2Ypw&LmK$AV>pgb?`0@^*U2focb+}$)Q+{$ZiQQ&4@8GTNYCDAO>1jIQ?DE85@oFp08B8JXP)=1K?;!8`'
        'E0A|ch6H)nE<xTw-l0I=p+MfDqC(zLUBh>%Dj|t?_>y=Bd57=Fz9in^8=WtSclbu<JI%y9m>qmu_BR3YjuFMTrw8Pn+<vd*T@^0zF7FWYrg)e09r~gQI96z$'
        'UDlz^t&nZ0vxD9=$*;_8W=@I1h7Pca5vNz<Z?fmCyfm+T*&*F8HFjK^i=w1m)&N1m-l3eTz}~^$^;cl;kPHd-u3dt?gS|t6y+eV$Lq&zXqrQgkP<295@9-t{'
        '4)zY;k$p+M!#6r#Qt$AM&iDLN@1S<@?dfr5>>VSD?*P8AcXIo^vUhGC4!)}jqm^t8g$W{;XjfD1d@2Z-0AGb#m39hWTG;fP5__c+`pw&&V&_WHC3aF@E=p-&'
        'e)Wl_9pVN%ST*o@m2v7%Ljik-a;gG*2Yc6FfxSaAB-p!l3HA>54h8lO1@;aV750w$8ooo-3CX>~m)twpJA6m>CHD^B=zPh&!#6tLc+h{S9eiK339xsJD84;?'
        'VejPj+hgxsfA%gJh`m#^O>wh^_N{`g<%P}XY4}?Qb4{L0w8yLMU1_V>+>Y3Dsu+EA8{xO4veN~XAN0!osk`i_NbRAStCEA>p`5CK-htlrS3vKO3<>nET>`xW'
        'y+Z-LLjk=*MFqX1yoT>k@1BXh!<X1Q&^vrb_9gZX-{^day~8&;-)TNm1MT2D=A<6K<t!tL?|VOgM2+70K<Hg#XISkpn<gfJmI;7Xc)Jm+Hkj2EK5b^3YBSr!'
        'KIDexx*gK|w83m{C+um{*DAB~{VKU&4PkleZkuP7(GK|Ox`W=KoT`A{f!_63K<|(Y3G}XA0=)yhLjk=*0lh;-1-+xZhVM}Co=LsKm()AZJA6m>CG`&9=zK}N'
        '!#6tL^IEBacJLj*HzM?o5ykgqThKeX{r1qiBwXrU)g|dIvs3TV%x=w^S;20N0GgtJ+89=w$ELZ#q}BLaZb#2$nSFhf^DE_ev}>=|oIoWSwJC09U-{IT-G3XD'
        '3iuA?R0a4B_^!VKe1~L6z<2Eu@E!0S3h*5Y@Es~D@Erv<e21#3kb8$Oxp%;K_>SyL?j63-`I38wZ*;!rwNiua;5&ftMBzI|6yKKp0pH2(w+G*);d1X39Mg`e'
        '8l0AucFbKNa9Lrczcr$E4G^Dt$$s+0J`1nz&Q=;a-lpd9xOr+LjT#=PU1y8TRy1HRSIAMXhKIgGIaPtagTCvpK;I!567*fW1bqj6hXQ?v0)2;y3Vla~4d0<E'
        'g+$-sOY|M|9lj&`5`BknbiPF2;TxUrG^6j}cJOW4-vsD8Mik$k9?*Ak`|Z(pSwQ+OwIkUICD1hN&4k^Y;$}Xvfw%@durPDwoE(p9Nc2-6&f8F-B66CJCtYy$'
        'cpCEQ^rC8$S>38iOkB~;6Ail4a|gadIaL9^1HS980N)`Q67XHS1bhd4hXQ<u0(^&x3VcU_4d0;(g+$-sOY|M^9lj&`5`BknbiPF2;TxUr`A6S@?cm$f<ILbY'
        'Mik!xe1Y%e_S=K+^8WB$IuLxPw3`xf8e*3yZ&um7nf7^2lrFOmN8!6vlka55rJh7;qiqd}4c|3jhLyUP_C-xK!%o3N`AnrKVr~<bX%2jca;gG+2YlCG0lq^r'
        'B;dPt3HT294h8rQ1^5mX75I(<8@@vo3Q4}hm*hL(JA6m>CHW5D=zK}O!#6tLc-Vii9eiK33BY%ZD84;?f$!w@+k@|laPVDXXT7DqL$;a|<rwdBKD7ZfO_9?M'
        'w;i~;DmRHVJ#$6f$_|vDvTvyk9V)@6v3Hs`sJ(P^Z+4+=h`npz{s8Y#PE`Q!0Pp%MfOklS1bEjj0p0=Lp#a{Y0N$aZ0^U(v!*{4R&!pbrOX?lq9lj&`l6r@4'
        'biSnC;TxUrG@q$KcJLi@QjgzqmJ!AGy`Mj#2Jgyn;9aIvT?gDu@UD5DcF4giYyd6oko;!jXBxQYZHlb{`YUZLQ5nBdutaTctDK$JOX}?S!AdW3ha*fH()2*@'
        'P)=1q??CVRE1-8sh6H-oE`i>G-l2frp@80@qJrL0Uc+~&ch6+r;Y;Qn=pDWz`;vKwZ*;z7-r*aa?|H4%Ks)#j;2RNo$B5$lvMuPH+<trLT@|q5tfr==wvrV#'
        'XeV7)ov-ZPu?=3ACM{ScW{cGZB+c7UpPr|JiB)2z@;U9Ao7kvgLzZ7DTUE~VayrHuKbR7GhjOw4dk1^hUxB?tG9=i$b_w<l_6`O14h8lO6&3c5`Wn7Nl~jnm'
        '!<X1Q*gJej_9gZX-{^day~8&;-}73jp?2^cz;~kT9V3cw%l=^R<o0`I@BBPqzgfGztm}~LW;Z#l1SC^yfz7m!tu}8JZ<kw#H%~isZq3csvTknUa!%vy(#&q5'
        '+n~4(xTCGivj#7)JCsuuusg83{tDO~k|BZJwM$@kV0S2BcPL<YsHk9fl-BSaszgZS9lk`~f!*OdvM-T$_(tbT<Q=}z`A#$P4qyl0mi<ityJJN0?dbt_C%4}o'
        'cIWzIciBMLUFz&MtPMz7X~(=JT_`ng2Ha@|UX`0|Y@H;^Iqyu2ZeC_~+gh7`(-yD|O4fnBt27obF+Zchf=)@hG}ZHhy+b)wfxUyh>#xAxAsG_vUAqK(2YZJC'
        'dxrvhhl&b&M|}<7q3VQ0-r-B+9qb*xBl{A0hi`PgMBd>Wo$vWa-a+l)+tcIB*gHlP-vNAK@8tH|WAA)8_O8?xu({pjRPxtcQktZlbKcCa)Ap(Jyy(z|Re3Wx'
        'LTw#e3R#!iXWGzSwvv!Q>9m{VcBkD;`_}pnaei{))6$0T^ulMbcPOVSuy?R`{T0|dBtwF|YnNc}VDC_1?@(axP*Gv;sITEWRGpCAJABE#gT2FdWM6Xc@Qu!w'
        '+&g@u^Nk1nhuXpSMVkP7$B5$F(--zmZofVDE(w@>XZDs={!63QZ1~I<cGp#f^%C1jKcgvlUgPzg9qw0{$EWdem3<DH{?|YS>LpgTF|}#OR1*sw-DXjSSD@~o'
        '?)ocGcSwc=b=NLI-9g=<K;5B0-JzmF-BDS?cc|CSB;Mgm;vLi-z9ajRc!zIvz9in^8=dbopQ+(>@EvnfkKb*U5ykhtpFg6e?$U77okq@OcBWdQ-CdpCY*v9U'
        'RWymML%N;dXNk8H=LB_gdMz~APf0hW;WX|}z`HUrTj)0Q@AbLurKjcd4$*oE<Q>YX3gjK+U4I4g4#|)p@7g8EJIFf}$U79sJ5*H2JF08=4)yApygPi!yMw&L'
        'cVu7k?(mJym%KZCqw_tll^SLT-vN9hBJUVcd|$SOyp!8+kG#tQ_L|lFv&5#$ybxc~p;lox*WhI~dv)IISla;FIpNQ;4qarG=}VNfb4Ea*9-dEZU{1p8ltFB`'
        '=z58BZMrM5f?1`_asls9PE`Q!0Pp%MfOklS1bEjj0p0=Lp#a{Y0N$aZ0^U(v!*{593XymC5_t!BhwsR~MBd>WoiCAh_(tb@UMn@o4!#5UP87UjMDcCe-v<Zp'
        'p8w<N-_N(>GhMg$p7QE``E&#R`ttLK)$Q`?W_7!&fAaXTr}AL(?0vDgS^cuUeY|C_ZkG>>>&3(3wRU*1xw*c&-CQqkuD&nsR*Pp;@BXh>H`mv9KQ8XY-SX>V'
        'byxr7zcx4Dm$S{?>X+4eaWlLBvRprIwwXQLEti+G_2yyrr{Dkn&$Fiz<v-6JcmDkE$3yyg^~<-r#lvc|p4}~PH{X}nv!Cxax3lHnmS4U-EI!{XXRGzsZx2te'
        'Y9BAb<Ny8-Uq)8('
    ),
    'instances/I007/medium_4.json': (
        'c-rlqU2o$^dWG);<Ua_$b_T5CcRnr>>>>yd<YJS%pkb)nnpp+5)v(>2l?MCYW7#vYtW(xYwn>(xdVm3@`&i;3S>$W7>gn_T`nP{Gn_b+lt`|2~-{<$s`Q78i'
        '-_I^S&mR^y%e%$J<@3)U9_PO-9-e;i-`l^=X1~7t@98JY>+Q!M-OC4`rRU9jzS;f!o9{e-=x%<y*naabJKuc%!OiC<Ir}MltA5+6eqa6mxc>UQm4Ew>|N7&<'
        '{_#&2uRs0krRnUWIp@)wi)hYeH0LUsa~;jOiRRo!b9Pxg>v&bn#VcbjULAAs3Ym*n$y~fr=Hk^d7q6JPc-73ut7bmpGg-W9=Hpc}KUOvS{g0ns{_y**$m6^J'
        '(Z~07v`b|j?MhikyHM8Ae(SBH{nA@U`<=Ir_A754?Kj>!+Aq9yyvO%-yvO%-yvO%-yvO%-yvO%-yvO%-yvO%-yvO%-yvO%-yvO%-yvO&okN8X$ubRbsd|&%`'
        ')y&7MW<Fju^YN;gZz8{{<v;qWwux32HqolWCR$P0M5_s#XeD72ts-oq6@*Q+r<+Z*hnr2jSG7&NSG7&NSG7&NSG7&NSG7&NSG7&NSG7&NSG7&NSG7&NSG7&N'
        'SGA3g_)HeBn#Frn+r)cS+r)cS+r)cS+r)cS+xU3Z%*U%{dAw?t$E#+!pXjxG`@c`WL6Kh;cTX?itE<QR#rEsJ?b^lN>iX>)`OZH7_7;El=1jfdmHQm!lm7L7'
        '^?Ckzd9!?6KmF9b+3$<h=l@xJd0c*9ynXqfZ9i8umwQU(_m!sJQ(Ru|D_Oh$t$P1kSuR_yL@30nwKtRJvdjCQab6F?$u3*_=Ui>>pUd};A<OiXigzVm-oFZ;'
        'cE|Id_s8+gUuJv5k8*U%uJGxdLH;Z^tKa?N+t04P-CaMt7M9)0ws&o0vOg$CrM$T|0>6{?#?#9-P>xD@=U(4^Qn}bZRXpsE?f*YxT%snbzEkdRR$t~fS6^0l'
        '50Cfr<=vxPI={ZX3NOB_7C-;I{IXmGJ{$fe6)H|)jqe`aci&2%_C9j)u(*48euwzSf4bQJ+5Mll7fAhf8-Kn0$i>Croz-_gd~r2nUtA2{$$s}VE0_DgiC}w^'
        'ZSTVumn(+6x)`am+TO>nu5$0{dgtl?>z|kQ{NH;sOuzr}_0kPYIs2>kCY}A;N$2_f;w1#&?$B&>_LJ{48=d{swr{6SpOmJ$Jp7rbgWaEu&Ya8#@6G<|hPSiG'
        'vKe)fX<JttlhIFBrOdHsPIjm4FwL#IEZeCY<IuNr{`Qo=(;4eVtmK5{rLlw0pJ7%TrSt6gC09gHNq0{Co$~Q7M)~+VJ%>oAAayPWDV&g`ZfRNW%J;UEu_B7X'
        '$|?#gw5Y87PCN<eCYY2%i>e*}dQ2>h8|VBk*5+I<R&Jc5yK$(jXeV>y99LzX;*Q7TWIaB<5Fh1gWki$o`1sY@4v3BPnKU)0(Lau%_!t<<mVQv8M9_;;SqH^M'
        '<lio~@~up85&gG;nLr)#k<v2Xk~20w(pEO|QV38|dtpNglde%NrBp?}RVX<lXiu#tS&<h9hJtcP0Yd>pIq<s>3?(fI3?<cD8Vm&m3<U)Y1vN1h3<d2R7E2p2'
        '6mA?=_R+X;sH|wIVkk8W`*@tp!v5$O3L}cgU{~uIV<>r~G!z9vx}<gcQdtK{>uyXu!%XJR8cp4nxNIdcN`v3nQXc}L)Rm3a1VT&-``iSAPDBYL&Qx|<OOe~B'
        'uxg-CP!1_jC{QQ|eicHYq$NS2q<Tw3p`bvapg^IZCZ<B6pq;~7DPbtwI4ta=apO=~(Fj8s;$mez9FH+8t2>%@U5x12dqAPcZS_i_6p_MEH0~pB?9Md4>d^9B'
        'd)4H2u8DFU+GIw<S?bnE5(#lKp+-Wo&xJH@*R&B0dC{PiO8fM*<{5L|+uzFdDD;fgkSHjJ6i5_ElmovGAyLwjAW>4ir6EyJAW={tQBV_8AyLrIVZD?*6mA?A'
        '_tCg<sH|w@p-g$PvL?>j{&A8hj3^$1U9D$KqLh(HlmNAm+sPc2upniJoD$6i@pfk%#b6Y1(at!El$4DfFCqYmbG0ZPP#M>BKyFGwT*NEu(6uOU&Dfcuf<r+$'
        'q`;xTp&a;S2#1oE1c#F9Ee(f)0*8VEhk}}z3WtJr4y&akqHyD|w2#J(LuExH5oN54l@)P3hPqhC@5{r8;xX9OdbS)&e&ycbQ1bUU6n}M?M0pe3aj-SdUIfaM'
        ';@f?tDE5`Ak{A#T2GLLy*|Kb=kloo!TiJd|tdx~8azeISk^Vikm+i{l)Y|nYxBCFeh6`_>3E6JZ!Mn~4lxKTX@~z4nXY~1e!Ly)Dp}@t!&P=c}3SWZ+t23EI'
        'p@I5AfgVDELJE{dC?r(qrUB>PV=dL;d-lE`p3ARdER%A9;5&fthcEu}Sh6a(K=AFU9e?F#pzs~Z_cSX%7YM!s_#Ri~KX!l$-?Q@l@Wt<ajH{oK$9DkVk6-=y'
        '`J$UX9=fR<q_UFA6}GJnYHHs%C*Sh94UU$&Kcdu)9k=D=Te?4uw+TumAKS9S8LP!zK2ytQ+QQ~ml@xVy6isQLRfTvfQOW{-6J-hoeiMFk90h(8X%Gp1v$sT{'
        'f!{=d-$a4m43tLrO;q^J0VniXi^O*%-{S`v7$|&4@;yz2jSB?d0krc$*tkIOo%-Uh;5YG2mESBO*zir3U>lv^WaRN3$rpZ8ZqrwOGmpn_3NqMeRHNX4wUGfC'
        'Y=r7GOH#HgP+`&9k(o+iwnnQ|&8Xa3IU`PVdki)_nU{9>Wl@{Sn@!t+5>;xoGR7fv*7d-P0Llrti86%(xCyv9jsm!eG>8Pa*;}H}0B)iHZlVBg21+B~CMw`&'
        'gqeI6Kk@D9OYkPX$@&t!iEpyL1aIP-tS`Zv_$KRn{K1=`T=<UUdt~4yBaiQdzJQx@o4$gZMLcj*+kz`A*%me+D2!ufA&tS->z0#-er`YGL{WOOwxcIY`Ia7*'
        'hFS)IN;&kRLu2|5h-xLf;|p8KS{ocyvb72%mjZ91OrZd80&k9^0B<4<A^~sqmMAp9n<&7WD8QS6(g?hX3cML%EsF(Ee0%zmx`}VHzNBvAo2)OXoA@T{OX?=R'
        '$@-qpzgYq2!nddI3Ba3-Jia6O0&mJ~`U-EB@!(C3T&y~D^R5MR^oIi~mFC<MgN5C(U4u9)K_k7l;Z5Zyo7xN$t$c@e@wvf?Zg)_dmN$oUHx&~NZbl<gHHp(#'
        '_E}bPw3Z#LJ?tjR6bkGn?B+NM>?YD666|Jgi9!Rri2}Qc0=pR~jj)@ju$w<Pna?^Tz7zTqyoqnJz65XLo2)OvoA@T{OYkPX$@-q=Ge0yJz61E4K*w}O9^a9C'
        'VK?PAePuVR{_Lh7h}~?gAW2Pb-12}z2<ED2Xr(i|cMCDt2*H>O73xJPC4EwxfNRh6#@Tz^C}Sz-%gOmtHnLOTX=4zT+hcF-vr*M%lliK{pl2=cCdw2F@Fwu)'
        'I12D4(jXG>W^ai?1H6d>yomz587Pgwo2bB>1J35N5Q*<dz65XLo2)OvoA@T{OYkPX$@&t!iEpyL$5r{ks_>oA_l)38Mjqdu9>AM&o4&%EbwqfxHri!xk-^r0'
        '8iS~2X(6A%_T2$s(b<q?UfGDJ;*x=5R}eEdf-Lv1rXajo3L@JmI$9dt;DcbTrhK}?nW$j^H9x$SXNned6J-hobQ5%Q90ha}X%Go?v$sT{0o_Ca-9!Q143tLD'
        'O;pg$0q62rhQxOyUvf9`P1cv(O?;E}C3h3wWPQoq#5Y;r<Es2XRrpTmd!pzjBaiO@zMz|Oo4%r(O+0i{!N}GiH-nA2%gWAeRDMyqc~>1WHMJkQglv||ZPu4&'
        ';HZ+EftKVNsaYB!o8h+QMF(=TwHQ%7>(0*Q%%t;rYvZ3T2i!!NLIK<a+#E*%+(a5g0^IB^QD^`+Q2;kl05=1r5pWX~aC5+!d=??`9m$u>O?;E}C36$sWPQop'
        '#5Y-AGB@!}*7r0sH$l1Z9l-Ylz)eOT-;sO)H{~{c1vlG>;HIWb`omq!w=|$PNk3&LtHw_5blM)h>_CkQcvz^S0H|yyvyw4`>7GSpf~2+K6htNMkLWOH9;kx3'
        'wQjh!DN<KKZlX+~KyE^Aj-x<sA`K!zZuXWaG?1Gpkeeuwn}N~@xrqw78DT1))lYnT`VzT`Z?e8bZsMD)FOi%0ChJS&Cceq~9)IK}EEm2b`5qa$$;jh7p)cg7'
        '+@`POrpw}?o7x~;QyR7Pc#$9O$sNpttV=uIQ$sGj4SXuXm={K~^k7qSD}{5*T-J7{an0N;T!$X;#o@CPjQ7-IsOrPq=yu2(<Fs#2pmMDZ>?X<-3hXBA<~R!M'
        'Cek1h>}GF?LIb;r0=tO<yBR2ru$!o`n-P|>SpUSgr!T3S_$KR1>L$L)`jWbdZ?e9mZsMD)@A>?b6=*Jed-|RLyUEDoJCZN#rrf4G?569_ZstR=o7&2|wSy&n'
        'VZ=K=DUHoEX1U#u+~;<JW&mN7Z?(?qJ}v}kR@sN(gr}@?17qEuW5FjIjRjSuutPv~9JEb+Tib!7ZJ^IO@FvO>3h*ZI<~R!QCek1h@Mdp`LIb>s0=$U=ycsBs'
        'z?-PRn?E?4&q5@=6Z#UoiEpyL1aIP-tS`Zv_$KR1@Fu>=`kv-9KR6e@1Nfdm%XCH_-;sQQH{~|nfj50TcvJhKmv)2iqOhsPT$Di0W^N>A21&!B1FBiean-tq'
        'wpDItka~qw_Z6qx@pjCn6EIUlQuEr*J8iWidWWFWK+E<PcoSs`1$Yy9a~uVD6KN0$c(b=ep#k1R0p3Ib-VBsR;7wHE%>ifgS%}1UBwvy@@lDp3<V}2&^(A=|'
        '-(-DB-o!Uq-{Y$MU{&}|=zB)+CL@n;PY>WtxlMQA%{&sk8Hk_k(2~3q&ajkkwF)pcHWZqdcEqRG4&S<mhlLQc8bBpwvz4<^$+9-c&8@jIp}CQl8Dv(Q()^4I'
        'w0W0??QPk?-GOeROrd~of^LqZfNmlUB7tu9mMAo!n<${0D4?5x(g?bV3c5MqTt3T?_>SaD?k2v;`jWeeZ?eARZsMD)FS(oeChL1#l^>`I-wAzB6y0Rx@g2Yy'
        'bW?8A9dxsZhi(RXk}I;P&BF!uYZ~)2f%r+6+dQXtHbSY1lx1OeP1mOA%9mCh&PJn0sw`_|A8Bd#ME4z9(N~S#Nj-1u6Q*IDCHyAJBntc{{N^|c{3g;M68vUw'
        'i9!Rvi2}cg0>2q3jqsbO@S6ip=(84y??}ExZ{nM*FVUO$ChJS|Cceq~61|CUvc9Joy$R8U?*P6hz;810_>SZYzbUur4!>E(<2N<*(baagr4p2dhDYW$Wf?#g'
        'HQrKj#L@;7rE$7*lE2w%u4jiv>DrRL5rk42!n;hG#&;n)l@-+%@p|T4Z?mg9rdfwf(>e#>M43VX-~`|tM*-kO8bku%>@87f060+qI8gvN1Empw6BU3n!i+wP'
        'p!oLmC4dv(WPJ(X#5Y-A0yyza)|UWIe3SJ({s2ypE__GwJu-lkk;ivJUjR<IO?Lp!sz1P43<Pina7_XEYWYl4o87jZz?n|_lM6s;r*G!9O_SD2Flr0&4t?6I'
        '4tboKMXFvM+QzF@QJVpsfp+RjyUI}&cEk6;d9MrDO_V7V*iG2YaTM51q(LOu&E67)26ht#b`u45Gf)~~H&J0XBP?aH{)ul-U&1%>P1cw2O?;E}C43X#WPJ(W'
        '#5Y;r^Z6$$&|LWT^gRJ~laa@FBwyG~xlMQ2%{m^tsT85ooL>8Lw{`%fL|ZD&nPsgF7AjoY+NqvOENWtB)**Ydu&LFi%kJnw<aV#}y!??Zw@T3#9l+HN4e1;3'
        'O_WI#@J;Z|aTM@Pq(LO`&E67)27D6*d=mwHGf*1AH&MYie{epZrAT}y^d))|-(-D>-o!UqU!phhP1cv_O?;E}J<Vr+fG&Io@I8Uv>5M$SBl&`F%5A!XZ#MDp'
        '%}VnoZC10g(=S^I-c$~=s%>CVQz2{Z(q7r_z5@#BE1UT&iw<4dy^VP4XUeiemv%j?l?iJ)g=7OjZf^IZFG}!DlqnSOP4LZe6!1-?K_u|a-V%idd=mwH69s%T'
        'P#VEEQNcF{oX=+|65o-0N#DdbSzppO@lDp3^i6z|^(B21-(-D{tMUU@;X9%48R46ZJia|Wz&GVK-N858c=%?ZKewWox!J?J@n)NJrvZ;0kV?S{L%?DOR8(7v'
        '7j}?kAPQ7iO>NTd?DR`*z+Sc;K4T|jI=_DqP7k8cX6hZ_%_axlM43VX-UQwpM*-eM8bku#>@87ffHzTqH&K8$1Empo6BT%Kz}b8jBJmx`m+Vb^ll3Kg6W?Tg'
        '$=<{_Szod@@lDqExGFzb6}}Vto+!M@$m2VJFYu<^rmyg(&*H(G+OS)@j<*U8YQCdDmQEl>_42+$YjWMP$!a?3|L&B0tc91XEAy~4iPU);9c??Ll`244YWAk<'
        'aF*@pP31xh+bXLn=uMO<6zEOp&2bdyO{762=*`{|g$8;P1$q+&dNWWOp*K;XHwT=~XC)Hfk$j2X#5Y-AqBrqP)|co_e3SJhdK2GdeNQub6P^p-0enw@-elzQ'
        '9myAZQ*P58deil%H_L(OO@$h@%Xc7#Q6e&1Wf(>25O!G!=GZ7vX~ti=LLw;(*P$<YZ7Xeu9h8hw4aCff(xzquUE>?`6pFWQMfXNI(K5i*0&k*Bp#X0JZ;qn?'
        'Zz2sM0dMw}C^W#ED8QR2z?*^62)v03ycuCOp9N5Sd-@W+iEpyLL~r7otS`}<_$KR1^d`Q^`W}DuCO8+qBl#W~yvfMpJE1S|rrf4G@TQLkZx-GrDg&ryYk`^0'
        '31XRdU_g~l4A7Edo+&L^nC;dBt<(b<qjiVl%FRaePTId`g)p+(!d|e@z-g8p^o<>P8t5Y5m_VoVCHN-F6bkqz_~tkY_$JaI68L6si9!Rui2}Zf0=^k2jo_Q8'
        ';F}RvvsePfx2G@JoA@T{OZFzd$@-GLiEpyLWN+e|tnc~!s}+DQe0%zy0KUn{<2#Zs_@>;ZJNRZE58v#N=9o1K4d!;Xr6Qh!FgAA6@qm>t&1g&Kb36XBs%#9@'
        'nc!o<JeMPPZHKPt!m>6U2BNT&Nh^h9h1r$QxJ;8$>70%-i2}U|y*Z8oy@@o41ijf?qR>EZqCjt=KyL<0BlIRJ^yUvv=d%)t?}WaDZ{nM*FX5Z`ChJT1Cceq~'
        '626IVvc9MJ%n#3n?*P6h&^euv$9E)O=uNpzcj(O`V)&*8Gv;={qc%ZrEBjjt4Js(=Iw(Spic_im!*e^sGtk=In+c-Itp?n+E4ub%*AC~E9I4QxE|>EzJ<kIu'
        'tJ(cM)UZAW-b9%~0p0}O97h4(L>fc_-s~+=Xn;3SfHzTqHv^>+coP+PbHLer79#N-$(QI&e3SJhdK2GdeTm-0H(6hzH}Or@_qZxQSQWk#`koQI$;ji|(*t-@'
        'Zqprjvy2CCHVS5zc4VgAJv=~EN~WjFS~K_4d2jbF*B0ZsHxEL1#a8Ia*36@H-kE*MHHuRkvIlZN11;J$A5+JwG4al<aveIdYg_pOcoSs`1$Yy9a~uVD6KN0$'
        'c(b=ep#k1R0p3Ib-VBsR;7wHE%>ifgS%}1UBwvy@@lDp3<V}2&^(A=|-(-DB-o!Uq-{Y$MU{&}|=zF5@CL@pU0KSRCn=gNO{`<>q`$A~$%->!;ES_)FUw`}g'
        '<MMWKb+f!(Zh!LhvFD}Q{KflXezW}L?)K@{zPepJ&adZ>^VfCUi`C8b)$QtfadY*3e!rZ*;GPfvdv$YtegFH(y|`a|oiFdVKl#tq&G*G@b-(;&c{jhAJ$zZ*'
        'J$-F8d%RyPE@yYE$JxLC;SYbBJuesk!|Z9}FMog9rJt9-e7m1NE?0N6`^D|*`{H``^Zn{}w)o59%eTk*=bOcBdH40(<MR~u(<ylR@BaXLQuyr'
    ),
    'instances/I008/small_1.json': (
        'c-rmV-EZQ`8OQPaO8p-Y*Xhb*d;HRui*s~tDpkEWy{f7xB8hkFiogok=)mgy@5QiDz&|JBEJ?=0ex;Q*8O-z8j4@_Dd1k);@eiZX_-=k%O|R}Ji+VC!jsH9v'
        'Ur(0Rw4PPti{0bP)#OvP+&=K1=GW2a>;Av(BlT^w`O54!+%@gOTu%?TKYGq?quJ!HYM%Mq!83OcOs}`i(TC``^-I%g+O7Ai_2*rbpa1^PpML%K`0>HtFPw>E'
        'Ux^c6iBn&Rt*^wHuf(~p#D%ZKrLV*$@|M}#waa+Bco}b3FXQd<WxQR#%o|<69)7&s|M0LU^06L&@5lPu*IQ%l>z%Ro^~PBHdS9%4y)D+hKGxU1KGxU1KGxU1'
        'KGxUXKGxUXKGxUXKGxUXKGxUXKGxUXKGxU9+Xc*cyMh^SmoVe)8Wu->Z{L#dy?xvGx&&@~T>&?~E`S?f*T0Rg%iqS=)o<hL;<xd2?c4ae^liM|zHPkSzHPkS'
        'zHPkSzHPkSzHPkSzHPkSzHPkSzHPkSzHPkSzHMS}*Ra^%{g=0ESnTZ@7N_rXo8J6)`3+QWs@e92e15fBRL!%$?b&!XzdgP~KiK7OclEQQb7N1lZG+vme_qV5'
        'C)f3~Uae)f$Mfs|RX3~pzB>LgFlx55#YL+nmX_SKTZ*#PViJ8;+-@l)PM){pM6yjOk!2H`O5j9xu#~{<<WXuL8!iuD!Jpc%+|e&1IZuB0mcxe2CtlR+_KTVy'
        'KJR$b`Ip)4^6{N>_|9#0MI^iPgSQ-YMaMOcQ~A42<-<>!ar3FLY`>NdpAi={esALwmxJm2W-`6Hna`H1#iX9C<fZ?5+>7IzdG+yQeN$H*+je(+*PE%k?FW4B'
        'anogMlku{eEq6C5fBoCI{n+BaO$VgMF@C=|rSs^N7d`jn&a-dbd35NL&kggPXHIx=&M4l=omaeO=h0Cwig$A7m95S@xVL%u@v%cY1_I)%r-lOJ<Dr1bqT2si'
        '_w2bbg6KnRdkqpqAIj|b`}MY^lrQ(Ge80Ad3@vDjd<Ty*X~`wKgpmP&Si&S(JB&2w0ELb<M3PEJ7795|BZC+TV+}+8qIYp-JrLed#S?FjpB-<HKk2d4blBAU'
        'G#~0g1aX?m$Xe2h6fxMzpeZd3zA~WuP6N8;9lm7J7VsEj^vdIPoN%vmGGw8h44iOW893qIVL&_^@_=~c>D?G;j+0LY6Z<$D==nFvar)Vioa`;JFK^L5dF%lv'
        '*1G?0Qw^jAIZcbiF|p!>`>#e@`_p(!>E;z9$Cao0XPVL?sq`T57Q6*-!CUYayajK;TWG;s@D{v<A@&f5*g4@CV&{b8%7C}Lr?*%}*coAeKX0Mu-z~=wye0AC'
        'EuA$dHg?ygC`?$vi&AtYa~IAiUc}OpxhKxhA{6VclF7^G524A_qh=>HXbakcwxBI&3)+IVpe?kZEockc!T>wfEoch^>}U)0hPL>vZei>@pz-y1DAVrI^ZsXo'
        'dj)Mthg02>raj6@L>&s5Jltf?nZk_D3zoY@M)s!YaSS>uxlWQ^h%@D~gPG1jrUf}U-h#K_EqDvwg16u;cnd9f3*LgaFvL!E3*N#IJKh4m;Voe-Y{Llq07ls3'
        '&{oPJ$J;I5a<aE1Pp;mQJmoFz1z+0Y5@r3(C6yVna%m}aDzMVM7E2~xVUqSXtwm<HEwN-zB(fSytHwpA6l?Zb;-sQNappJ*jnh7{bS0S1S1^?$PfFbeyTO3Y'
        '@-;Zm5nL<@mqM=)E?ST>S`arH&wi2j=pDwmiFamW|8!`u@y^E*=+ME%J0G>ALkAZx%sKwdfGC-~Z#ZXQcCIr>l6L?#lKII>8~aq+O#Co$gQwLslv4KueMaJF'
        '^0ai2Z0CH2CUzF#br`6qZ7$146>8YBJ4Nnr?xs>tc2Jk9QZFxAKMJKqX;E65P+F80rA28`T9g*PL}^i4;)M%obm)((v>8fEJag`a#&qcUDJ_mh-nVnKvzU37'
        'yaTPQK3!=OpGs>)9W(L6T<KJ6X$v>XmYG{73$13&d(_Dm&h_H7+*YAf58cKNxNQ#9QCF->-gQ>ac2w<BON-K?v?wi2C@o5h(xS8|ElLYtqO>S2@u;OGUU*7N'
        'EiLh=r6pc?N^5a6@`j<b^ypdT9fH!PK9x4_Q97HI?&8(FbkvVFdMS~U9theom$GpvsMgLl`=hfW7j8!`_0^C~Qumb1s=aCAPM()AEldm3!n8EOv@k793)8~1'
        'FfFJF)55gGqnMU>!7(kxw8W#BmU!VYEs#dufSHya4L0u(nAX0WY2#O8+C;T5aZK~uFs&{PE7hy9l$7dx#!1$r=2fQ@R@_y%mB_l}t?o}LMX#mokHWUna;n9>'
        '>a^BP!g-3*;<Pv|PD>L`i__w?I4w?#)1sO<Elx{3%4vxgoYPWHOFYVHi5H&JS|p9UZzgHkP!>L>M+cX82u_>%bXr|%wJhD$p>f<}8?7lV9aH~y7SHN3vzoos'
        'X@*O8_Dtl~X70sl^+*#@Vk_mnS&zkO%Ut~#r^RV;TAY?9oEE3WX>nSd7N<ouaax>~c+}GpFF2>Ao|bsj(-JQ{r$y4p`*xBxn6rx>9bDcaIBo9JX*+64b4QJ9'
        '*V3<vmXs#XKdE!R;8LekR=adOsbNwnrqz{SHLiVrlctPVUkJ&R3enmgCAm5SbHU2A5G_Ot(b5FbLbMPqL<`YEwAdv?3(*pfQd;7LN3@jE5|2_^;)O@F7DOX&'
        '6vULr^ypdT9Rkr7K8e<<7RJw`XeUfYTFcsFWmwTnletT43rVG6WQPlPiLBah-eVf)xW^{4e~})hR_rp{F+>Z|LbNnNv=A*s3(-Qf5G{5I(L%Juql%Vz;SnuW'
        'w8W!|mU!V2Er>?mKvt!tN6#wn5Qw&XIngGsMzp1IuP<xVA!QqzI#z-0Tq)LQF4s!2%{HQ-NsqE#UES7}j{WJb^er5#?QUBXcXNr8$u=F{o8h!LEl!Km(uC9E'
        'v^XtJi__w?s3uN}(-MzTTH*!gw3N~kk5XFVh3B*uNh5C<PD_uTRo)>ut%<xst#wasY)Ut<W~qB&Sgl{x$&AY$b1jSa>gu*Cw^nCTmS;&lYvw*EodVfv8FB2K'
        'Y*~*W$7nHHj25G%38TemF<Oikqs3?uO^g<!B_6f3#0$=7sih?zwY0<w&uCFJ@&;_Q^k}eo2Vu0vo6$DtD4>{#+9tY9{$iMH3QGITD171E!8CINu}-DzP|-$Y'
        'HB;`c8P0p;RtS&XGd-szNDI<}v>+`_AT3A>(t@-gEl3M#g0vtl@hGGvUT{cDAuaJJq$OT>NNZs<^1d0PWkXr<m>wNm-a#O3>=kLn1_d3XK5Cn}jkZYKi?eE>'
        's!qUc3pbQ@WOrA|COyh#Q}^W0vU{20bm6YYjaiizqy=d~TADywkQSr`X+c_$7QF;%L0aNbNlU!&kd{hX;!#OUyzr0~MkDXrG1_3xE_!ruc?W^C$;**8eKn-j'
        'd5g7BRhOkrddzlgB~G4QxEIA$zEt$g9Sqtfxh9f5OiT}zm6l9eba~s3Dq?vxqS9T%99y6ks0C_)TAF}bpcbeFYJpmy7S;r6fm-5GO-sDspq6S{;!#aYyzrpb'
        'LTTiUf|&A{9zCnPgMiv}SWs)Md)DE+$2zb&opFn0n~K)lO`K`r-p2OW!@{~JZjO!nxDqYhbseesU^=kdz1A-UwKy$Ki__AC)8e!^El!Km;<NxJPK(nLkAhm_'
        '1?aRC)Dn+^TH=N0v`89x16i7u9zCnPgK%2w(`j`|V{3Y>^C}9OYmuvzkd~#}JXKsZj%L^5U28>3MTyJA`K*pYVPRvLKH11z(xwBy3pWzSF;0uq;<Pv|O*k!1'
        'i__w?I4w?#YT~pwE%B(QC0=k&OFb>|sHY`fcus4PH1dYwwDjm%<sF36W<H(Pt+ZM!Dh(>K!jfg`W=Wl7I9E4y&nTSfoX3f~NLObsRv^{_T+Lqe$gXPw$GW<2'
        'hS6fQ7%fIi6Gn^CVzd}7MvKuRniwrcOFU|6i5HyFQcFubYH5iVp3$Oc<PF$p>Cs^GzK_xFf7t!LKl}C&d+<&3YFX{hx3AwGU)6Wj)wI5=n@6^r?FJi@{UMAe'
        ')B4lwZhMAa-Bqi}?PN819Elvyr?*#k^V@2Abw63ulfCL*PnOlRo>dPAF<w-kC-tIv=wI{ceKndd>QD7-G94{%s@e8=^U-QiRTrb#d^P&VFTeac+KqVrWwedH'
        '|9!hpAL~zF7L!#ypN$sP-Tc0~9erHP??%;c)y<dH<a%0->e=TntKGNl?Q5|8_kWPd;~W'
    ),
    'instances/I009/small_2.json': (
        'c-rlqU2ogS8HMi)^gjr?b{FLEyB`<3*qZ`HFSb`j5g4+~q$*@7kd<JiApgCloFEbponfNTFEx6A0I^?@JS2x4k9Z!Q`S8a-OeWL&)m^=~em`5!XUom>&y(rR'
        '?4e%Fm-X~&|M|ma_NIP#{NO*$uan7#r~e*5ncp>wZ{nu~_oe-2ZWf2jAFZ=rXgRyDn>BwwSabiu;^wg&{S+Nn-!;{^U46gVzTI!-m%sn>=imN4{qo_*E3dG#'
        '5>BjyQ!C-jN;tO?F06!0E8)sYIF8Je&HAp`tn-S^dau~5`-;u_uh^^ui_Lnlc%Uxq^N+8de)zm6GL&)OJCxa4bq8Ck-e7Ch8Emckf~{3ou(j$5wpJa%)@mrT'
        'wHnH7&4w~tv!Tq^Y$&re8_I0WhB8~Tq0H87D6=&i%4}n^E-W_d!<<<k=Iq8_&UVO}eD9ETXLZVUR=xhts?*<D_4zxiE`Mj$<L|6G{GC;Qzq9J@cV<J@o!O9e'
        'XEtQrnGIQYW<%DU*^qT-He}tI4Ow?)L)M+ykacG^WZgNt@t0X2=FIvqXV!-~vp&q_FZ0!;`R~;ySm3r^K7I*VU2oQPv-YPwn=V&($KOg0cKOpcndQ;_@Pr+-'
        '`GUv#+x6;Zb~9hhH(S~5>FVZx_3dW<zCQi}G-;Mgi>p>8$=j9EwJNcz+LcJQ<JxOQRoY&wy+khCb-I69yOQbNRHEHJsyG()LXNzUm8vg=SBK~L=k~ch`eh<l'
        '5|tj6!@{d)PW(;##FvNb9WT0ix4e7!a{nFP|E=bVWOt}|D@V=M(VKEh40cN#{@t54f1@7S=lk<ttSgGc7oX{X7OUIY;`(;AeAujK^W{bw>BDh*Pj6TC>(}$!'
        'dEK#W_a)MGYj)RI_t|xiORrjsOdsmy!+sF<*S}5MpRNDfG*ouHjgMESG%}4h$hs#taz1n;(|9MZd!Bc4e8P#i!0nyf$kmT*WEymk?Va4najVb&crZx&{NtCF'
        '?|2g9uAh4r<Bp%j%+~eOJ0r`lJ*0_#a#^pZG|^90b^OfZv69QP3YSPF^F7aqT8~#6srDj~JST}oTb|L#I++|n5lcmmAWeNr`V^;>y^G7Xl04ChQaM*H=26d?'
        'e?PtozLi3FQuNGi_KW8>`;(pxO5a}UeZ!p5ah>TEFV9Gm)|Mh3ZS#nn3Xj?;2K)Fveu1yp)V`@U{)dP^y2gcRf6?UUcF}NQ($idQ&G5n;S5Na2cODuiYn*PU'
        'Bo<c<t!Jun`c;#jY{EG!6Rs@9G!pYE5eqA+ypVI0i3?X$9urH~YP7^IE7Ss1GfXxk?wA^f>hPuNsmYdI>UZLtQsE9K4kr#L4kr#L4kr#LjtWj3P8?1gP8?1g'
        'rb^hR3Ku4(3Wf(g4c-4GIB^-C3ZBaNoH$x<bQ)uD;t~@lPA#J5tu^u8^aVM!tklsf)C?2rEA|HvMVY9}9(F_~iG3HRekV?hLG{miy#FSNP92pD8x9)|8x9)|'
        '8x9)|8;%M#95x&_95x&_9F9uZjtUnhjtXuEJq_JIFT`P}V5kgk!_j(Yp)m#<F151ZlJA(BL*G$TS1$H@aG8cu7Jhe6_ofnOEa~x@UE+WDO^rki)|5qb8K-ab'
        'rMPgoaJX=|aJX=|aJX<(aN%&_aN%&_aN#gi!ZuX6FfmjxJLqZX{&^V=KLtO<#D$~vMyFx#!X?kn4VOIU!nLQ9Yx{6f-aneMmDt!+l6EDNWpqk5|Eq41Bsiw>'
        'c3GPE_a@Ed6+X>|luD(?Aj>$}axN}khkYn}Sn1Sw^4eis_|Hbid6(^E6{a3f^e)644A?-#WW=xx$gn(HTNCS(3Kl9AtXPWJy9VY08l%$~|MPenG<c1ZFT!*z'
        'rVtH!wi@9u5H#r7YMf_JNP`BYah`$2@rZyJbVm??T!b2%jqZ!-o_-aUCo?3@k|D_i2T7Fd5SF15LL`=D^hIo^TEcPYM5P_{his=*V#W75dFOVNPsx-k@yyz)'
        '$VhW~{MxczIX9WmDg|?-VnlRwT@WOJTa6GTp_Cv<0=y3)NT@)NP=O$!ICv3)1dRbT#&22Cpb#Wy^I9<tdbtEi3PFNKbcq2AG$;hgU_BvTHs1X>2@+a9c-=7&'
        'B#9+Kk}Dyh5hHPr+z(+UDi74rY*+!3+#k-NQ)B0qKb2ntPSPHTMlRS%DYJyfQt=Tto#`*x*H5WLz3eAG03gAK(4Gr`Bygt@fFzU>07-!NApi*#01_$yBoqfP'
        '0+66Fpau~nXqamdL4t<41`#A^m}?M0f`+-q_#;TL(6R1c79gSJFH(0507+^Ikd(1Mh9h^LX=0jy4@upK3J+<~Y&r4fZgfO`B%YL#MqDaRc#P6{X3=T3lX>Q-'
        '=}cD9Ws<B17?XJRQ0D^L&!PiFf)}B^7Z6F{ZX*y$C?z100PjN}5-LC>RDeh*4qgNzL1RD-Qb^D+*C2%i4RZ}rNYF6XAcX`CbB%DAPHglGw(kpzZzi;SP`YD)'
        'NV0E-NZgN0At^n<8x6UTc;Z7k>4rpz3|IK^luF`5;@FdlqJ&6ON&Fl~QS=Bn5so94IdhWo>oFvI)T76t>qI++AD}5JAQHR??Y)3V0(TpMNJ1$Akpy@j0+CPw'
        'BB26ALUHgS5D6LsYLG;NhPehwBxsmxkVJxpxdurjXqao9=a>*19sB<9A{>4y8(Kbi-7!EUxg|tWIRAVuW#XUDr4Pp8bUUR-tKlycoAC20srw%BJo8M*qiZ$l'
        'vOigm?R4NE9-u~JSsHk!gdxF-(9R2nByh74h9r~{3`v0ZAq)u>7!oQlBoqfP!jPabpawxCXqamdM1qF720<ifm}?M3f`+-qxOzg|Y~1_vW=LrHv(+5~LsFOq'
        'kqDxp6Ur2tt09%to5hjEej*}H{3MEh>X^9fF`0~1%GeV*(mB11YGq2(=!86_XF{H)WvU+Jj)Ne<h|sPJf+TRO5rQO?5(G(r_aOuc6$lb45F``_FG7%@F`x!1'
        'BxsmxkV1lnxdtgDXqan|LV||5#<+SyyllMt^C3uR`Ji;iK#-J{1W6ftrn2c~G&0XLH5$AjP)Q@Mv*z@GHk4M0L@KR3Ss~3~`GZ09$dk%n(FByNN7PH^pTnnA'
        'DJHVPiRkFNKu7}j8bL@xDS?m#cprk0Pyr#K0zyJ@@FEBa8Utz&LV||51|cM9m}?M1f`+*UAtY#+Yn*2Y2_`z`{ozG8JVHXt2d_H@grxd*ge3WK2#NEs3{6Ft'
        'jYI-FT<XV6IuH#}FA5KT(aDfFol8ddS%N>ZyoZ(?X<B$9PP!-Y$vr$s1Mid`Fh|eWexIR8Fe9}4f+7jrZiFHUr36J1;C%>1LIsM13KR*&!HZBNXbh-95D6OQ'
        '8U&G`VXi?C2^!`a1d*U&t}*@~5`1+0`<JCiX!(oO9Ro!YN0t~#M;?a&7^(9^8c`3Bqli6#O0z#ckfT|q^kW-(6p3i%i62MlKtwbSM9z=S{*x$XlU{jKVM;mD'
        'DAzfHz({Z-wEqGl3EXc4BMGGhMiStC2u4B$jD!jp3B|#SU?gY^s6iMB8s-{=k)UC&K^O@d<{E^Npkb~N4%LZ~e!&KQVe!p`mJdpI6c|ZtijnAiF`5~Y_@}Q?'
        ')T9suqGJ{p=SMP9QO|l{EoBe1Bi8-#EYeAl<U*QAL1&`T>3($nno6M--JKGM1TR8+FCdb@-9{jiP)a}~0p5o|BvgP%r~r{r9J~lbg2sRvWRaj@u0a+F8s-{g'
        'k)UC&K^6%b<{IZYCd5X^zCXMOho8}gmJeQc6cC9sozf=h0c{APkt?(z1=&oM`zeVu^#_kA*r9<TW$dR)Isg$_L@UMjoQuNG<tSB>$uVRqP7n!JL`UZZLlU^z'
        '2tyJ|35F!V`w)hN3JeJq7!rzu7hy=y7*K;C5;V*;2qHnlT!SDIG|V*!B0<AkV_ZEUZZ_`yc{3!m{MqV`f+0!1ogqnoTo6g>3B+ikNecgLF_|JGg&%=PwBq~`'
        'Cy78BMedIsQI5mEHwtz*ohPUAA9*ezBZcBK8r)KPW(3+3KR_gS5!!nJkp%8G0+EDL0wM|UJ_I760z^Uuh=k(cMIaJ12Gk&k1PyZyf=JLX*C2=l4RZ~GNYF6X'
        '7*|h-osE5eJ`f2lAC&GWAd=J!BI!gloS*$rLL(81BhCGZ9dYST{!m6E_aiMjlTIZJNh!-jRgZadat|QVdFXNmBPDe*KP!_9sZ-`KBv=vJdBKnbZZ^V@gi?Yb'
        '3GhCIA)x|8LIs9|;^0LX5;O+XAczDFa}9z>&@k5^hy)FD4T4C}FxNQGAQD`3-220eaCnA<mJeQc6bwmb$&k1nK_pH{iahtu9uq4jk(d72Z2D+vScwLa2q6+{'
        's7RFfBUfDMpJPU+|0yzmI7zDellwzhQj$ohJYz;ckzA792t^V~35q1Z`w)tR3KR(yC=!Z;7okYd7*K;G5;V*;NFqVQT!SPMG|V+fB0<AkWBf@Z_~`ieFH4co'
        '@)xN)3W_ARq)2oM7fr<QQxmx|8&Ysyp^g|5k<R?Hz?5=GI%kjbYxf8|sT3BG!_I}A$^GdjsgNpV$MiSgBe)RSZ-I{l?lXdqgi-<@3GhAyAE5$1LIr$;;^0N_'
        '5i|zWAcO=Ba}7dB&@k5^gai$94MIrJFxLo&=EOk1VB@~9_+~=O2c`Qm_{h@_``@3g(kDjb;PKA&L%qK)KYaRpGrzB|7xVjh^U334dru*GI)v$LF@LkXf4q{f'
        '@9WL%Znl|yF&w6=#ohJ&>aJc~zn`t=vnSx>X7*4o=F9r?K}^^6+u3~GeDtr?;(a|?t><s%%h_V`a9b}Q*IP|C>$<+0ELWS!KYso7x5?hv_{-#R>rcNw?$hh}'
        'n|JHkX1-cZ*7g1BeSJ51y<Xi<>fh_zcbnPGqMpo`Z{Kb9kGLMs!Q;RG14)Rx!2'
    ),
    'instances/I010/small_3.json': (
        'c-rlqU2ogS8HMi)^gjr?b^{K-*^i4|>`j597u&0%2n^X~QWdfk$cnL2u>ZZHogfy^m_tXjha){efY`4{9#S(Jjd>oP`SQm<OeWLY)lI#)yq~S-v*l*`=gIVH'
        'c2_Uv%X)h8@cP|m_OZU(zwn>t*U99|<A3{C<~Pme8}qo~L+Rl#SBt0HAMEq6(Q<ZMH+%l}WY32e7FYXn^e#HAer~F!UA^CIKRq1f=fD5+r(gd){r=+b7f#{W'
        'mvG`sIQ1o*`4Y~32^YSEOJBm3FJTjTQ}#A?8E=D^@iuxHZ^M`IHhvjz1DNqPf*Ef^nDI7-#jiAmef#nK;}74?M5b@?k51pVzJ|c9uMu$TYXIE(8vnMwhQF<^'
        '(QoT(@Z0(t`?kJ@zOA?E+t%CkZR>6Nw)HlB+j^V6ZM{w3w%(?1TW{01t+(mh*4y-L8+#kWVt?~5Z(~^OZ48T3zti;ON2lpKU)^NqtC#G2b&{R0@420?ueqJC'
        'Z@HbXFS(ts@3@_>uehDJY5LCFG=1l7n!fWkP2YK&rtiE>(|6vc={s-J^qse9`p(-ledleOzKi|Mzr2lM-lplh*xMKudmF=IZ(~^OZ48UcxA}9d`S1N#5azmG'
        '?*H&wU2fKOv-j6Cn=V&3hkuDZIpwc^y)6&MfJdaJ&CcxWpVq6Z+0}e8-)!Zyr>m>~)z_Q(eSP>x-=x{jBp0npTD2-hwlPW8-m8*Ik;*ovUCBi&(uy28mLunK'
        'hLO7xl~RdCOQZ@tjGS`v{rC4z8{(&S104J^k?uxipvu$2`)3;Gs@*u%)BO%NU435O+<pHbKOIO~O&ZDRP#L6h(4>~3n~#>)kJi&K;%W1xdDm`}Z(pGo6vtG2'
        'X2@Htu4jwO>(%mZv!2bD8)?ojhdpC@y{bQam|xFp%eMB;Wc#4oYwUaUzK5mvtxcwP_44jvp840mP1~=n|JyWZc6f~6FOKO9G?dqUkM0clYj*}3>dp2Ib7U|_'
        'Tr|gfwsv%9Fwu~`ftK=myyJUAt4sa<WVZS3$L~GFayKl#eC~c&e0V=>wyqzaNn3W^D2v`5-0^w-PFeJ>DoeRrq!qctmE`WdvZ7tldsT5PmBg){>s`4+t>(Jg'
        'n;6+C(VK*^`yyJm1ou*f>}BE}x8P)(RPVuM+;TgE`wJIm*pjDt$L^Vr>(7pl>!0-fq4Zj%-XFcNFZE<TJaXGRX&ouT(ZCsD286>x5!dF;Z@>(FGlSaEwJ>k|'
        '4_%{EkF#?Xr_j0R)Qnuz!s^uH8oA!$(}>2KX&i5&r9OHWtsI2L@x3cM+M<oUShQB>G8PX~A5>5evJ%%+4<p-{)NP5TnNzA1sn$ahHp^Ds;iAXc6y^uKVB=QO'
        'XC_kIS=?FNS=?DlxU;ykxU;ykxU;ykc$v7fxU<wS&~Rrl&@i%aXR-e2)UWQ&=J;o5M8UeVv~sW-V{m5^Uk}h$VnB+GSvkY#qSCk>(<*fzM-HPFYAz9Sas{zI'
        'PFuJi)Rovf+tahAhZkGA-cfy0Ry<x48QfXiS=?FNSxUIGxU;ykxU;ykxU+bfxU;yk)G*L+XED$)vT$dy{^``O?#>qYXK1{df0m9Vshn0GoyHj4+0@swvwgyh'
        'Esw9J4mZ}kGqEf6*ZNehI+t<b)-n>ete$Nq=ack!sMTVdx}TmkPEXmU9m`dfIJ7vlIJ7vllyGQqXmMz9XmMz9Xz?>~XmMz%VWQ#CVxnPY;m~6L)2UzG=E(8T'
        '&@jO|w6t=t8vY&H<k<yiljj`T_L{YAk2cEtKSP_eJ;ykgxZt#1(REnGg*4)l8aZ%OI1ikZB6Z<jMpvBPNDdQA2C`gbDSm7w70q!j<Wby6q|~mq99iESv5=$O'
        '@knoT6)a>+rT-1n3wp%lq-|xaXG)!=GqJHx$n3@tr-HFg1%sX<#Zj96Z*gZIjUY6}@0QT;Xbja^v$0rvH2leHoDM-l!=JoHm?J9<f0i0yCghtDp;PF-neOpS'
        'M|rC2IiNc_-Q#;}bu@t#dnJ$ryh$8E2u-|$20kcolsKaF8>z(2-Q=ZX0d=cZ(SyxNV)yyvu{#w)(WSh5b%F+W%H5SLbH9U@#S)|?SP+293p^nhBzpx02?hxU'
        '2?hxU$-XNL5|yql2ZKb#Hs6Fnq6mY8H*!82<2N5^cr-?7KGG;?bZDFo)<MI=AO#&cMZ?1&z1qkM<$&&McGlNtkZ37%hnlnwz#t`F86=75DHSjhJVtg>PN_`Y'
        '6j1yFv{R9|7rc=LaO8Zm+(9krWow>M6SySWQQCPn4Q-S<f}Hf-v%a6I6v+ZO2^mOK`ujofNA?Q*5&RMS5&RMSk$qSABPv~84*rOWZN3SAL=pZ7U*vo=$Us6P'
        '7!5Lz&<I9@3?wvy(I5i}jbJp!pMeD7fbLM!fMNL~S_<8c<BfqoN`3N23d5v{J7}j6(51DoSOdezT4);Tll0JX@=(?_-*ovlg{E|wHH(%brO84&>Dp+qTvVo6'
        'Pl@AXnj;JC6zA@@oeU%@FYtt5kn9y0Bp4(ZBp4(ZB>S!~NL0GI91Ic_+k6uSi6RUV-pKiAkb#6oFdAeap%IJ*8AxaZqd^7|8o_9s4vGw20oCE3L87J59jvz='
        '&md(lXOQB-7$jZVOR1#F^q_zw9w-rnMpt;#Mb?VSq26d2H-lu-7cbV<Tzlz8j`YYv{m7MP#=WFkrm;tr146RKCslHOaRG!xrMD>rgk-M(Aps!)Aps!)A=!5Y'
        'LZZ^u<$#c=*yfu+NECsPFh|ZugCHa{g3%xd35{Sh2tq<57!87u&<I8&%sDHV16ap67h<EO&>gI|9uFbqJ|Uzmcc<+{n$e>WlKU`8>}Gx{&0NYH{Ejt+DU*t7'
        '<+*!FHw()omn966$sH%yL_q2LUN``#rc%1`t5o5y90-X@Z&L^e$zB0M0zv{p0zv{pvhNCnM5U|C0U=Sb%{PINC;}m2j+~DMNl0h}qd^i98o_9ggoH*g8YCg1'
        '5sb#TMpiHfbUSJ%1R>EwPF{Bm5K`e2LQ)bZcaSgEh@Kv3PLJ53Ds{&oCC1JC<g!gFC{r$6P+qw)CCily7nBPHl*@Hxl{*?qk*HW#S`$brDwRrtL88*z6M{jq'
        'S74A}kYJEtkYJGPyTTw*>FRPYNK|a|O&BDKFi3bK=c7Ro5*op15QKzAFd76Qp%IJ*K}cu>qcN_L70LnK*POHZVUXw{XQ?{|2C4MQAPF#IGB?(u+b9SW8%IP>'
        'gW|-FIH2Y@l^a7!6L%6)R=8K0)3w)PHyM;_7LlA_E?H7~I(mMIbKN)7gNb4>HYzXhgkX^D6&NHKBp4(ZBp4+7t}sYcy1E<;5*6Eg69$PQ3=-bR`Dl=XghntL'
        '<RGCDj0QPKXau7{4iXx{XoQ)A1mytLF-``FmO^)^N$UU%QuT5MDH)7GDm3;;u$$7IdQ>=qhZNOmFr3m6>(gjwJ>r4#9??jNBhttQ0hM~8BA&Sxoog=L5%?r;'
        'X|svYMf$eK`nJn~a|k3V{T(3)Bzpw{2?7ZM2?7ZM$-XND5|yql2Z2PzHs6Fmq6mS6Gjcu}q#&UYj0P!4Xau7{3KAN@Xpn-0Mlc%VPeFolKzFEVz_0`oEro8!'
        '@y0+PnaC%Cq^pe;3iN2~kibKUrtf49ey3r4QU_pUMUIlxt)AqLZLDjrmGW*>u{(JvPG7thTtgI9j^HSJ=2D+U@1#;xa7a{o`$BL?_6i&l91<K791<LoeOEXn'
        'DqUR;4vC6wz6pm!5e^A|<a{(pLP8@L4U&-12u6b>Bs7B2APEVLU^Gq#M~1L~?C{Sa(NgFR)>{YQkc>|bNdtk(%1z!Vhh&QG{2yyfk8We+bgII=7F=GrLxL*T'
        '3UazWoAp97-KKIULsdOitJC}@3+|=s#mP3MU`V9_L!#2#76L=ESHO_Kkid|@kid}ayMiH6>FRP|NK|a|O)w;iU`W^_=c7R!5*op15Ql_DFdD=mp%IJ*aY$$c'
        'qY>tu70>~&W1I`J(NgFR)>{X_kYaBbQbVx_iX$+LdkwPG%_*5EcH=~vE0nrJge<GUwFw`I8B$Uw(xukqgr(3Us434JO4h~Kbm6yL`J+l{BZ)y`IW{W&{UG=w'
        'dj<Xo{s{gE{s{iazAO9@m98!ae?-ML--JJ+2!Dhxay}ZwAfXYA1~Euz1fxL=5*op15QBt9FdE|;Ss@(I?Wmm)e?$*CdEHU)N6E|iqjWI-$dUz=^uU4yQpyF+'
        'DKf_*WsR2dMY<SV4{*ss-sm<xQkWv4d=f>gWSc^BhYELkQX<!t$TpE=92K#fL((PWvIGu^N^f5X4#{4DLxMwsLxMwsL$dD*heV~T%fTU0vCTK(kSM|-;g6h;'
        '202J*1fxL?5*op1kb{IqFdF0_p%IM6xJFh;2XtR^&gzFlqKBNN?kG5<)EkG?Bm$LgIw$Y3+?abMu_AS^B&LLs<;YUW<j6(oCY6->(c|PjSRuVGWuSDOHzl6j'
        '^q1mJxf?-ZDK;uEu!KO6>=h6s5F`*J5F`*J`>r5JRJytx2oe?Bd=mtTA_x-J$oXgxg@i^h8bl$X5sU^=NN5D3K@<`i!DxgTg#_dP)G<y3iIzfls7dP(2vX)V'
        '3Q2=>H0DSbCDZVq+&I@M(=4Jm?om+ys_c=&)YdX4af4K`URLT(LXvkdZ&ysLAyCGBI(gY+6+8`Hl2!0b4uwRew<`pNWUoLWK_NjQK_NjQ*>{CPqSDpnppdB8'
        '=9^GR6rqrCN6trsAS5(`(I5y3jbJngLP8@L4T6x+2u5T4K}c{8=ngdv7?wh!rO@p--Y6)f+$V*kfjpTmIM#<$(tx1C9ZzIruRQM&e5AaNMh_{5q@hNMJBUe<'
        'CoQxOV}!smCUpZvMzf=GXC{@t%K}cBh%6*3{aqm_Bzpx42?_}c2?_}c$-XNT5|yql2Zcn%Hs6Foq6meAJ90i6WFesuj0RaqXau7{77`l4Xpn`3Mlc$u10%y%'
        'z;*bikZ37%2kWhUD5S?99)5r9&5x+jliOaGclAU6{qpto&HT2$T+DCh%`5xO9^9Se@e-!9#r)&)cHiSKZ|lwMX11Aqw|=Ip#m(jI>ZV>?-p|(a*(0}fHM^@9'
        '^JV?*BBty5(`>$OUi#N+abHhX>-op|a<-V<UDwO~eyho5UDp?r<!Uqe$1lJ9I(e{|{xaDg{qgtxIenOa{JfrR=BwpoUEi+m>zm1k_3Cy~|5jgr-psBR^<=*M'
        '^m+4e>u>)a?En2AdGt}v'
    ),
    'solutions/I001/checked_primal_001.json.gz': (
        'c-n1NXIN8dw^axsKnMwu-p)y4Y^VVN0Ub#r1f>d&peV)2&{VouKuO0j7{nPPjDr*-SVloq5XFf^4GKCG3rP7WB3M8`M5Ns}eD}Ne{<weEv)_GQa`st!?X|J_'
        '6@^-*?1|Bsk57!=7akW%q1dg7Njk89(aG~Ko^t9FJSLG3c!Mc#JH#{Bx8vw1M{N;fwsEA##)l7XzhfdlU^&*X-*n~oyDNPkmCd}99GRbccff7-eZjFGcOJ~l'
        'gob9!iyj=C8ecm<H+~%)YTkbwsht^XIW{vh^<wRVxt_D%f5gs=K6^hu`}xv?nTfaaaq~ZB`aaG-*!c9>__s0JwFlhp&4m7G6Waas<MhPD{d*Z9p>9t<zMq)5'
        'c`svE=!2&pCnqLq?#+dS9{UjU(`)YW3CR)nUA^BEB;(usOk9SqSf-rot9|Zo;yS#_Dy3}C?)txCttKC3-)&C_9WMQ7HK}##ZttPc(WBSW=2q0sO-^h$zu0K<'
        'dJ6r~so1%>?T)2Y*AJyGuU>l?v%LCPT@t-My)%hcpWc(is84@4{*P<d>)M|7?gt~1pXVneYaJ`+uCJZdJI7k2x>Ji=Ja+#8|L@uSZq(wb;q?*J+F1#dmOkG-'
        '@4%&+Q<tH}FtjJe@uCZO#G#Ry^UK)@M+>2gg%gX7#v;jQR7ZmS2nY5u>d(K=xX|C#{8)48$8VXE<0m#W5DWXenpnkxdvzP*M@J|IJ2Hl%c(3NWnvmBXBv;ZF'
        'u{|u9RMp7Obn1?F5~}2)chSGPn#ulOVxmV3xm4G7rFFb0%n;GsMD~ZQ_8IHuC08E0&^s6TN^|MtWQE4&AD@5e++14KchCGxNAzy1&420d(=V+mzDGXOVbQ*$'
        'GJ8^ZJO1;C?b;pb(NX!ohko0e|7!ka({7uu<VCynKkuS1V!OR%9{+mN8w~<PW?Yk#fBb={d`K$1U9QyuJ0mh3Dj8TdV}pP@w?As+1QL9(EBIhD^#{}I?-!rf'
        'T6*x$7sAuA9vie*eslaM&3buGRgcaN&u6musil#J#fze2MzNZc1<|8e#P92W;%B=17-T}{S6kB+r!R@3ZhToG7EPbJh3cg_UBD?BT}ki$7DCR59%yzoH%*E('
        '@lP`y%UvBo^X%H<bmq-l7eC^NJd$6R7t(qrKIrVPd3cQ8>mstCuXAv-r^qlm*>R<1*P!7FDeJ5<)A26Ju%u~ePMG8`obIbZ^Kx~720@cLFlZh$AB~?kGLghf'
        '3lf@ctVUrZ@i$nn#oDpSjz9e|!rC6I5i|DVw`)B;tv=i9>dMalB@_j0*d;NzlzKPM#%GFV;^_9rZ4Ze#^!(tZRmTSY;chOrU}uI=P@1vHJgStn9)$n_yJ{qG'
        '4_4>Zdt_l)`hF}L1WjSuCwOV#f)02WzJ~iRiaN+myTO{o7`-j%{W#xotm*!`M<YwW3CXQ*ri1<V9QcJHakzW%^7s3!!Hg#-x??~6vGKydT<)-yZN^$$MR$Gg'
        '{I$~Ly8=^G`>)g+K6k{3nynGwt3Mc*L)Z4>^b#K_$;Q3=?|a)0?!_~Cj(5GC-@Hn}V_pq8eG^Q(ugj0R!Mc-$j7`puVn^%e$EyydZxO|_hxA2h?4BO1!J&Dp'
        'WR!^P{0Em&yVO4x*~&iPjE_MGZ(d*pIa|aa1W6ZIYc3zMF3q_T^XKur*oWtQ>GjpSMPD6u_}7%^+M!kuFigWKEQ*kIRE)@BZsI@O1&+F7N1S;<RXYj1ptN8@'
        'w<ChbCh+2Ktop=_$9i(Yc2<Q(nlRP5C~(B;6SB|`VJ#8KQfYWj$qORn9#0GI)%Q0v_*@-|4vvqi$W>YT5w5|@S}Uguz*Lg@h31Q4gI1LG=S*|O1+7+;*6PB6'
        'VezXd+Qk(PCDc4R5z~N^P$?b`bcJP;SW8EA6NjEW&rIdgESq$MRr6tk2%bw39y1{Jah4HXZwqV^#0T}8!m<aM>byS4JIIL0p0I3FCC?=Siv@p->7}I_y675o'
        'lI)OY*auA2Je32UOf6zQ_0DKIrl!nkI%+&bm*Oyy^u|uZn@uNlk$5}lZHf-!rjlgXV3_Mi+2R!eekC^u>uDPS$NkI;lipil(iD~#q~t|M;0)wh0!dHpZ$bRJ'
        'E%*bsY>O1O<znPbCBd@6Fh7m5C9W4Fvb4*UWJ}I6|CT4CzcZ&U=`XJ?_A7oen#!D7rMDTu&)b06#*|ozRu(<ZW*GSgJSjX;TG*Gis(04&bwffG0YisY_h6B7'
        'F$0njFoj_!oR!>tB#Z+48h!UCL|r<u$(pN(thO$qEorjuh4;x%rD5GGwcpaa+_WFUBLV3KO<%S$gNa-k8r%fHjlwc2AxkB8HA-}E?sy!{LA9yq<)?)9EasJ_'
        'zDmh|u)fb>OQrcnpPS4p)eGSUby&6#y84teubk_%{T;L+0<t6}Tqv$ZaM?v*%v)+bm)|3e4lngwE+(26hK<)sf+(I2Tm`8KrJc(pT6-DlPXpOWfVLcpXy0(x'
        'aQcy1EN9tL*U_-w2bH|wBD}#QKI@f^Xd2Y@C83NI^Q|h-(D6t}MQ)Vip^y(^^Nnj#n2lCvT>)iVtN>+8FTJ`Jnf+{uKk>;$i!3Lph9V4$91znifhcl-DEQni'
        'LvE0C&qpU6WSgfKsKri4J6B19ybN=XQ#`#s>AhZ;<&-75w_fP!EF+P7q<yt)Agu@-kd`};oN-V5i@bJ%xf17is3Q?-iW#ojhI2gFkr>k%^GO}1bX*pjyYAn{'
        'Y_z<yvWS(vbIq}Rj`1C-Q?XYv`%*pPN~k*?l7Y(efy(26%FDB~l9XiA1{`qT^Geuq__fn5#zy6=s1LUG!imx-?v|hQCey(aCb*)?nBRcl?IU6o(1}5V|AnUb'
        '?aX6hVdTNnD;+EonAa73b{=2NH(Ec-JFIVg%CqS8zeZ)G!;Mzz@Qph3wmQWwdfl*)wLG=CNIN3z;1VL1Y50@c4h-ltQWG!&n;nyo@v!LCPgz?2OkZx#MRD3|'
        'tbT=L(9`+N?7P$PH!K>Ke$%R{v+RjC$UkhTf6((Q$rSuXmhdd;>E{tKGKonv2NNBS^>8RsSo-Ha@tw}SQTDojbf<rpTaBk<>H~$ld$UE%*YDTZ@uf|DcL;Xw'
        '66*&>ItGr1XMRp@{Nu2<^@Eq}gW%ERMI*>n6J{op9v*GV(ZRDkmN%GMm0|ZLm(af%r9;M%lFX2fgU0EQ>3}4YBXdTc4j(Y>ST&ZR?T6^Qm^~H@ne=972FW%e'
        '6T^3&%nFgYkrTr;&Y^^+9D<1)Yx)SY4TawG(IHh79cT4qn38>M{EgK>c?wihN4@RCIVe-T%K3yLwuNId&&63i9j2Vwb*W+t4wPg|dbp$ls}rE2lf7WQLae}+'
        '-<$Ecb3HvA*~S)FhJBTU$mmYoaNRbxa0Msndetfp(X?XvjY`njbC_r{AeDs47?{)H7#FtCr5`fumGZ*wS&j|dANaj6w_T0J?e~#q3vagHC!Z~>YroGrTiCLI'
        'eeJ~n$JH3F`L>vRHXN_U9^%`+aH#)zkAY$MB<2`a$6u8u)v3w+&hzUqvbW~<{uv^nF5j(Ne-KB9k!G1eVj2rFjgaEhWFYRGxOdD{^{5jfV)g7)C?y?juTibq'
        'V3HLgrm_g8(FSHz%GSTx2u3Pg{5UT>siRn)SIARiQv(Dtg*Q8j2l5K*7O<tG7@1$#r$+G9@%72be5pUL@k`cllPPLwiGGea_O^>TAsiX4;+vJgOV;wv5cqU-'
        'GfuaSe=<9;L%YVq!?ppks;2Og`yZm4tG9)$Eit#MmJSU!<@|ai+tD>5966*Ce4;(3QoLYI1x0`+_0?*dfrv+~ZQF;phq^u`F0qF?TkS>`56Pb&GGMPy`R53='
        'sw}rlv%=eI!Wz3TbsY+kze`_3A@@CUs-B9%;j{kHHihwWX_lXiPTmUVOS1ySbmOhzy1`<>XSy*r91{$h#evNRq>t_sMr>eig3YY8UiFP#D*BoRSWiI_#gXbP'
        'D{|0DDwe$xwop`s{<Z<?w!E#AnVd98Ml?4T>SiVfy#HI9pYMv=1ifwb{Ia-7p3OC2JBd~x64j4GlHPc#oEvywvv^Dy4Fgzm0W9@HOMZ|xme30XqM$b|U#$Bd'
        '{wbPNt7Zx^SA)g3kb9z<M=#-Vn!~W?tE1ABXBoY__+euD01rSUWEy?SlSyI1>#!$lz|rKOzzgM^!aPc^b=hlT4|lbijp~fbF<HKVsLe;|Rb_j6@ejSv;|rww'
        'eEd~>PEsD7jK~i-2(L3k!Gs)Cg360Sx3tF>Vnq$imBTgCb8Nwi64-dH;NH$)2I!tX=!FBR4&5w8uVeS^PFT-oP(Jls)>qtka>WVJx5?Pq0!+scO1PqgXeO6t'
        'bHsF4F07l$PpV(Tq1Tpa_T$GIFY0Ed1^l8~rp$L`Zh|{oSB&ZO$g^{NRZjb|kJ2lu17T_0nzw=m#l|;ySq^HQib`sLG|y3ZXg)m^PJ)a;GlSl&0mD97Cw0N0'
        '15`|VFBsoM5qRx41{9DOPB0!6>V@drE4?$aEHNAztP+@UV3SCxAWTd%PK1Af@ftq)YYVUkJ{+IorzKsXLx8Mtogq2qoG)s9%G0Ct+huzO@I{UL?p(=}#_g{*'
        'tLKM-Yfj@(dIS+CmrB^c3G9Irpad&8L?gh^^fTJZ21vUc%d=EIL?>d=>r^!R21s-S44}3GWP$1vrFzfGF^RBlumSgf;559Qb4|OxYJ_gwpZ|n=Rcmx0$D(%)'
        '=-Hxl+TAkzpkA}L6)hCI{{#95H!eW*j|nsX$&w1FZDWyCOCf(zcs&f_i>U-9yh^H*pwi{jEh{w2szP&a0X!wR%3R5WSK;(@Dt;!I^h$qY3!OPjPs5nt`un|I'
        'wuXu-U*o@+YlcA$Oj~d<M=t<0)e8o#7C0d4mNaA0{%n2c08z{K#`WWNg4VQkDbDFHlNT`l|6tq#My=ZiFl-?XTbJ&fo`R%{2ibfe2rz`%U<h5e!n#9j0U|gS'
        'G9Hj-hR7Je;4x-mFocl#fK<`g+qD`A>N7(<p56U176P`K32c=NCKY(R3x{AjNs9IEr!U#6`MkB~>$dU6e<Qkjd++7Z$PaNpE)V@5>{-CJ$aaABkwUcbU*>Ug'
        'H_Fk~1GM8oC_az{4#>hwMl+_vv{yUW>UJ7W=70Q45+tJmuSd3tg=QS0d8D-Qe(!#%griFM(ash!gJX$iK!3N?`lA89wCgDXOA=!VXuLmaqx;5pwj4!(GQ}xf'
        'v1b937LccW7I(PJB`|4OL|v{j#UZ_}SlN<zRo?*b`&JN__D5QKuqs0)lDY|)V){28TMb@n@atHsYB$&lBik~AI`k_vfy_Qp*C?S4ShSrALt>ySct_m3+|USM'
        'nQdTyCSA1>yJt^_(ruMC8*qA~Pkj36Gv)YdscG!8MEKHB%|L$i&7m53e%b$v!Uc?6KvsU)3-fNrwg$2XTr-e21X6a`=H<Zab%ECde^?@y3Io9#JEbS4IX%N{'
        'fikEDaJX}PI2&;23OEFgU{;cJ9ZPZLCb;=@TUBEP$x3>})y^EfBo&p?ptgI_g59^Njh}ii+864^?oV~mX_M|tJ+!=47!}~rvYwgmnpX?AwKjd#SID#F2ULy|'
        'cKsF+-sio$v9Ukme*D?Mb2yO&9F}Y!js)Ii#vvG=-t!skJGyZqaD0>yI6e?tuv%;|5ZfcQ*o;pn*!XnoDZsk#2m4>D7ocK+hFX9^;t+MW)sFu@$YRXf!lzrh'
        '|3mx_VRDknQzeWG_+_D@{93rZwe72Zz5KcS0Ln?U(TKyi3U~u`9oss!>Ay{%4oqLy1(-#@+P`=~9Y%@P%HE68_q+IDX+H;k4uJC?sJq{L_}8oBkm;ni>X1~='
        '1?6G@Oyl2>39R1-GAoke*^kpr5;YW67X8#(@Ivk0M*I9ZxkfYK!wpm#_XDh@Us?=GK#dtt2dGiAO}<GvL#+%Jwv6v;iI2X%3|@9ldoclrvQv37>F7kmb6DOV'
        '%;m!%kJH7m8Ou2aiRN3uP8SQnPB)E|3OO>G`5j%j7&c3kWtg8%=ob7T4C{E&?8~5l<z5e#yLvt3pzYWm6eT1*&>jV<Nb)?H0`_9Px&R-!jmjy-ewJEUmOG?<'
        '+WWkh8#ZoD8_!bgsLoym*<UD_W-?MET*FMv*Wo~TvNY3AW!#T0p+9ea!L;QV*yHrpshHq}c<@3mW*yqTdV5FyBc{Fj(aGu0<<FUG;`Hou^zdMZdqH4_XWAkd'
        '2+&#_il4uia)0I{@+G_GcvOIPiveh%ECXt9ReaT~mt*8MD5n(4EcLJIcZa()%jAt0ZB!1kI)lHgGiW9|8LI67cm@$4DV6vEe*oOLh#$@R!|x&E$tOmC@<L=('
        '@DHE{_y<s@KmK}^UO!}dThj$4ycnbn^kj)(EHQimTFltAS0!Zk2MCipR*#j@U5Cx50=Kz->KQC3qPf3*YnyR`Y~(m?YrHMxN_(K=)enBZl`qC!$}T;2nS1#p'
        'TI@U#K2&g77&{YWR*d^u7%vXkv{&q5YLj`Czt|9^`l;<lAPh}TpI7FhRI`L`Un31e7MlQvi%EpjLN<XAEhbH#I^&Db@g$ORq(}aqD5F!GcYqro&I-k)q2~5Q'
        '8PO`XIZ@xtPSJ{}{Hel!YKi{J3gfMs|9q<ok6F}iz23{4`nFG4hKoAVL2=aBcgjM}y3oja<L2(^&SFWZZ^tbVEoS;3t*v_e6v-tFtrnbtk(b9NFN)O^N|OUY'
        ';e0fyzcytm5GKUPGEbI<BkhZXW*t-|MH5%89agZCM3P7|`6XC;Db}cgNe`spb^H}xOwtRht66*pVhOUud)ZsJZM@4@MXmfwL5R`JiXDNRv{rGYKu^vpSsg-g'
        'B<$<qmf@oHjJ&+rJK2P9D`KjYtj7`dXo(=IG}O4FFe8{P`mq<b4nJz!&(OMwlTNoiy`;NX2j&m~6_S&sp-zB`wvJ6Fb0jBaVNQfZw+K)%JaATWyfhS}QIz4r'
        '7XNq$5sal)B<Aea@s{87q%Xf$Ui^4*;L_@J%>a-XKATr?JNZHDOy$s*BTR{JzRv@77l%8EF{$mzGqV9N<0Uq$_BcFzipAi)HnK%JWNT#|0&g&uU=uzQ2-^&t'
        'MIrh##(+$yoO#1czATi0#f@)45F#?N{xz4-{eTI<zf0XA_%r}$AtKAzBqai$C6<K|a&R~=5+Q<{WnOe!ZXqi*i&>R4Dws7dbUOd*eBkQK709jlR(bAd!DYra'
        'mPe!S&Ll<a_ew`2Fa3q^Q{}C0NcK3&)Iz__PvM~MBo=g%v8ng4{?H}eDJfAls1jK!m>!!xp~$X=Mcg5=SXWLYtdu?fT!#gRxUeE3s3`lm3Q2Yal$im__CkaY'
        'XEVibbiB|^rk1AJ<;I3%Cy+*FHqr~JCTLP=r<Ug8n1c%H@%CL5X#q$nFYVIO?1=`cwDx1XFmiEt=N^LPN?BHNX&AY;kb6!g`W!|El!Z>sa9Nu^A;`uWMZ#dQ'
        '*gO&@#>fOfV8-jQZ4Ygk{TXi8eT@twJSgQ-Y$r%Cjc(@Pwl%O=fp!*V<*OT5%-zBjHg5b<hL$GoL%f2@jafHQP~`5;(ngfl&1x);F}t$X9b15Ttygl%Y5V+&'
        '%_}QjEp8k7u7B7CExeV@iz?lXsVF?`!WMma2U(|T;I*f!+`f>;Xw-(aQ|dOo<B4Uv$7n1sa3spl9<566m^f`fh|me%Bo<FCwP7k})W?i^Dyw0wnF^#dVcY`_'
        'L`>8Vri(9+e=E35+ZMeo_c9tQ_DdO<3%FJG^viL?woAiAnEJAO+IO4Z%XIBr>7PCu`g~EovxQ#@>{)eh*ql0aZdSZ3+&%}h&Wqd&TgbeW3@1t(*1#pRUYPb~'
        'ZmESv5jR@hKN$4y@n;621x%k815BSjm_7&4tCk!bm}7Pz#R|4lBy$i>lw&hb+~!;6H5M(JpVwUUE%kb(kH+Ff{{;b_YY6'
    ),
    'solutions/I001/large_1.json': (
        'c-rlqOOG7MamVil^c@CsUQ!tm`LxeI=&-N=9hZwnR#g_+QcrhpcMruGVGp(pUu+l#e6Rr<f*uCslMUYt=%6p-U9G-_qxv<E&i`mM9CDgk5`wtQtVd?#KO-XR'
        'S6Tg&@BG=x$?0;HSLe&qKR-GBtNChtmM5p5tjlN34@<imzb>QKd2(L#0PCNVk16o(&*s3hSyv`{&|;jYtKmAc#rWlTnkS=AfAHz|zCT*FWvZ34(P~l3_TtNS'
        'HXkl|`j>BVyE^G-i<8x>ax$LI&-Gv9>3CI6y76+g7&qsu@of4RC;4QV&*qcToeY;b881&})5(RNl~?<k>t}3lG@nhz?S<ayC&NFrU`kj2(0{%e{wdGRCs!qW'
        'P$F9L%-krlhehtN$R8Gk!=iXtln#r?RLZDQHng8_7F9Yxl^#%~3*-;XL6tsGr4v-?1@C&XDf;r0-LUZJ=D=JW49vyBz+4Rdx^exB!(Lq+cIx7ATrLj#baB|F'
        'i^CpWRL13^GA<YEak*V42VJU+%SB~eE)K`#qB1TQm2tUPkIOC7Ryx6zPH?3YER`|~hnep)%(pIAxx-rxw0vOWe7o!|2U_08ILqUW^9MD|x6AC|(7VH;w;ko%'
        '<MQ5y*&YtFdHU%r-=f)EbKCOR!|WawoS(hh=={-XKk_j9!(o1QIGv9mILng^^Ph&(mRqUz<-u&eJiNu_;T<jy&2)J<%$J8&x;!+}<-v5mJhaedWt=Z7<9t~e'
        '=gUfPzN`%N<>5eI9_HGY6b_4G<zkgiRGju@Wt=bhU?F!|8Rko_^nokG!2a-Zm2u!oFZf`_U5bI?;zM!WzTT6lOAgd^JmR{27*H2KuDIlJ#dW*vk5LyNs!M9('
        'k_UP&d8g8PW{yQ$x6AJDx#V%RMaQG9dwVW>oMG{J)OEkGc>BzE5f>}2i;hNJRnO%P#dR1J<v?5SU0QNHj*Fip<*G<a4yDEKURmb8e#;+e#&th+(YqHH-%DFh'
        '<hSIwGp_JZalP+s{)imcJ=6Ke7FQ+bx@XEIPZJa4QD*bU^BCg3+Nyc3%36^h)o)d#B}bIZr;pFL-c>SBkL$K>mw}*oPjS5uZLP=X4+q5~c*OPWxSw&|({Vj='
        '#>L0&xrjcPC#W@fJ&n4)_4#~7UR+hz$LI5p5*YbO;Llr#OCGMRXZL;-L2{gF*W*UUw-A?kaMtxS59p67Fxro4*T)C+@9JR$xewWO9r@FUr^&nMh}7jj`mRS='
        'GSZWX>)CNXNTu-6cfB*;CC9R4q^HWe;s^6$gdB~!=mQhiV+Y3Cnz8P?(!C<19H+Y8M`Sd|{J86B9;V(~U2Kk1UB{Dm9d}mGPx9)`ee*7U@S}S9c05ZxqPHX7'
        'BCDq-QWw9|yz3DI<MD8y;}O^W0wcfsxCpjs$cLQNKT%-(Q+Pq*y(}5|UhmQ$!RyY?j(elV@jR+Os-)h1d~xtG)McLJom4q)4#f9+Qcp(^82MPTt|#(bwZM2!'
        'i2YP4eRx=0Jc_qck7&L45iwS@74Ngf>=+=>k#E)DZ`01}d#meSFVr8ya`A`&HXZYmu4BsR#e68f>*E{s4`+<>&bKhupGF9M+{E~<(k^+DXI=CZuigN0@wefX'
        '=l4Juk0$LprU$7a_i|nQ?Nt{YOWO7D$Mo`45J>Dt-}SB_(9<BsW7=va@B1<RpTJXkK9-dJ*q=v;|6ukp9yPz_qki+|y}GX9uZ_e`Uzf$WAGdk^QxaFd9x<MF'
        'WnT3ErmNBZ2Qn%@jX{2=)T^J-D2v5xp~r^jWSr$7E_g%6aCt^<clbOnm!;FAR*UnpSNm+5r>k*0o@;wvk5?D#U)h+JldiPmrMB>7UKS^>#>>@gad9%8b>;MW'
        'SMp@s-R?;BKJ9Gy9gS5P^|QsO)ys6F^^bepI&4+mjLH}1W4&;hwq-P5%wDgr)#u4_e^hxh*N(5tuV(4`S3;Ue8Gdhs*xIYHn2e_-59W~&uS&l-&)q`X-VSoU'
        'Dt=j}WsxU03zxIus<%Bw`>M1*dh%9uv$H&&j@FGC>e<G4W%cQDwb1I-Xmv3!YWVZ%YI)BFZ!UcEinsc4t0}A5L|d)nHe9PbGkfW21Io*?7{LS1@|)4?@ociw'
        '($(}j?eln|YFYPh(}8PNS=XK~)~)~S^IhTjba_6X&lVerT$P`d)vMW1bh;>mAkSCBh4(gEj`Fk{ZMwa@F7w@7*!*10HT#{u`D{v`yrIu;O#f{uS4-vdo9<&<'
        'Z0p6YUhM0|p<W#8#i?FQ29y&hU-y#_ia|#S^prqX$yd!tpsxfvOQ5%0>n)GylZ(oruFDyeulrlMjzu?csKTR)fGQ%YNU(Rf-vnzI)(9{P!QK<>er?1z6|nyV'
        '4X_#a+Au-`Ff;%|1F*oFx&;^rjJE=-ogk<J-ol{@k17IaR758v*gXSl2-d*9*A>Q4VGI?<JB3wi0<3`+s7s7@6021}128lI!_fx{6QD3b3KOI-*($73?$8My'
        'RRqwch)zhbcLvrFtbtu8*!PXXDox%9tX2Vg5A-EaU$WCzt)?z8fdUgKFo6OSC@{MfSf!lN34$u%EgY)wsG_PcyH!}FJi*=>SVOP|cD?SwEc9R&dN2zWW}(6?'
        'RG38`%)%gPcM7YW0u8`$@PWV_@L&!kVGilbA$>WdFNgHyP!{I40;`lK*gFGj2-YyH5nvR;=7qf{*nNWi2Lf|QU=DdO2R)dB0&`Gc4hqa~1y-xz+F*L5Fpm`G'
        'k-|Jum<JxrqZsM83agv|1m>Z@JQSEm0`pK{9)(B`_2r?yJk*zmA<`p(c_=Us1?Hi^JP?>@{(o8VVC!;5CkU#5w{WP!ql$nkDlTkYo?!P3tRYwf`%bX)gbnO~'
        'g=_1`O+`Qz5#9tEfS~~x8h|U0Og0s;|5#uQho3#V4IF=l7T^SoCUpbwR{FIHMiqi8EUIv*!lR0SDq^jJyw!fKd${AU=LEY>u<ryrUza}bq+dNHpi^Q^EDWX3'
        'Q2Gp|&pYW??$5CQ4ExV;^cfm};rIjX^G^E}+lZ<4Mu68Bq<q;bzjA^_Cpc8$QAI!%5mi)`FHrdcl`l~F0+laN`La`fwZ@|%38*5XiiB>$&;Se#uu(o$Dq#N^'
        '_Mc(@8IC_g0WefR-RleV`W8svBI#S?^exi9McTJW`xa^6BJEqCeG9d3q4q7*zJ=PiQ2Q2neT$@Tchaw33-%v~-$L<QD1M9FzTJtRDiyH*42PfL_%pNsLkrZk'
        'Z;{t`Tj`s_at6l>IKJL>hlKBt@EsDqL&A4k;nzB6&>2AZ4hr8v;X5dN2c5p#DW5A90rdv<9|+$;;X5dNhlKBT!mm|W&=-c?XE^)}$Dg4AI00D#pYKto?~&8@'
        '$mx5eeUG&7k@h{(zDL^kK>L2DeX3Nzo)hdk!M+ph{6_j*sqm-*_MTw(f%H9;zK7EHNctX0-$S48q4qu0zK7cPQ2QQb`X2fGfTSOg^aJqv0VzKq<p-qvfRrD='
        '8aDvp2k7(zRDOWU4^a65DnCG{AK)T4Ag>>w^aGTBfYJ|8`T^zoVJH3C8PEXiKxY{CpW*m3Gyo$B)RiAWq92j)BUs}`B>aekACd4Q5`F{^HY0kl8KLqcRDOiY'
        'k5Ks$DnCNyN2vS=y?#W`cj8X@l?sLyU}%B5&yPs>aVPxR8L;~dyU(!uK==^}Kf-h;0p%y8{DiWdgruL4^b?YPLeft_`Uy!tLFp$b{RE|-p!5@zenLy!gqFAo'
        '3P0_HPn8O20EPx&XaI%=sHZy#Nk2j9r=9d`6|nz6`3WgMLFJP{>CRBYRdi$^&@zx{8HltDWLgG7Ed#Qip(5da-eCf414OnAMq386Ed$|}fiYlRg)LE!0_z%V'
        '3&ytKJM_S)>6-~rYeaoUtZT3$7+Zp|B@pQ{5Oo<mF$hi!OnNcu#jF>@UQBy2?j<xcF!0?I-)arE0bwH$wgO=@fQdn9MNEX}#U14L4)l8m`@IAH5}X)>A_d)n'
        'fA8SGglEPb2>1>Lj3Mxz0v}i%Qec7@m>>rx2!aWcV1g)^APXi0g9*`K!Z?^P4<-zR2@_$$NSGiKCWh}r?4fXV@FKoZ!UKy<!FR}kQ7gc_z-*W>9Hu=Tu3ir-'
        'g0U$Wn*v1)#E1z(ViGtnASWgWiV2cpf~c4T%?p761Jh!{xS005xLSj)K-dhMc~PzLs859LK+q6`Ey36lj4e@rm_(QylfX<0qhrGCm@qshOpgiTW5WEHEDRVH'
        'EioWMCdiNpLS%vznIJ|ci{^!e^8%A(!YG+AOC}7H3DabPIGG?%CJdAb6J^3knJ`l(43!B|WrA3lFjpoFmI;$(!f2T=TP6sX3DRY9C}21kFdUp1kTDa4%mgVj'
        'LCj1JO$-MohJz~%OqvO!X2PtQFl;7Fo5|s|x5G07BWJ?QnJ{!FOq~g0XM)_B_TZUnHP{r4O~Kd{j7<S1hJzCW;%D+GVnF^(5I_?o&;$`QK?Y48O$-kwhQ|>D'
        'gJ{AenlOqc%%aJ|h~e?X*z;(r)kJ&}wgqEb@Ev+!)O5zCU~CG8reJIe#-d<s3otPto2Gyw287cT;KYD@njoMiNT>-SYC?>f0-P8DMhuLp33F<~pqenLCXA{H'
        'vuX-BVg$Izz_^+)uO<wvDZq&lV8Fo4n)c9|YBksrj4grY1q9a=@EQZLYl85aBAghIUlRn_1PL}lgiR5>wnP!UzCjUA3{0^JV{F14n=r^GOtNW@vZ+>s4FTpw'
        '#Pb5<Y{ER7Akd}==S9Tx0z+-WRGTo?Cd{=d;-^v(MvMegsRUkPB?z|((rtoxn;_pN2)HT1iILF6z>J$P<R(nH31e=;oSPDSDwQC{z^I!NPNgvICXBlY^KMFT'
        'W+ce>An_)QyeZ*{fvGoP>`e(zjD#izL-5T8ObmwLn<4mS2)-GDZ-(HT5%^{Zz8QmW#^9SV_+|{g8G~;&Xksu1-;BXG8#pr<lW)f4n=$!jNWK}8Z#L+yZ^q=C'
        'G5Kapz8RBmhUA+KoEQ*%GX&pE;7ve=+?yfyX2`u6a&Jc5n+a|9#2cL%b8p7nn=$uh%)OalD#e5+2Hf$?7<@AZ-;BXGWAM!od^6tn%$R&Lp+yE`@XZ)}GX~!b'
        '!8a3}7!1}JjJH4I{m*y<^p1PiDm*+Tz?uka60E7OG5C&s(06QvzGEl!9b2LCUg$eEL*w1h7<}^`8=~*n5q-y&XuKzyVZ30JN%5Y0SI@zQU@Qs7mSAiN^i=@F'
        'y%}<EhTNMW_h!hw8FFui+?(MZX%?`=V9dQ4b8p7`q#1*6#^9SF_+|*c8G~;Y^g1nL@XZ)}GX~!*@ReE?wD@KSz8QmW#^9SV_+|{g8G>)d;G5CTX|`yEVZl}+'
        'hS-}S_GXB^8DejS+ou_FZ^qo4G52Q7y%}?F#@w4N&ZHptW(>X=gKx&*n=$xi489qHZ-(HTEu0vbdo$+VjJY>s?#&j53<$m%fp3Q3n;lwVK<>?udo$$T47oQu'
        'u<L>$_h!7qnlboh489qIZ^q!8G5BT&C&r$8SI>#~a@ZD(ZNb<U^;e}BVsCbMfq}U<WA4qEdo$+V47oQ$?#+;U^NxE{r9$8-7S=de<6%vJH4)a-zp~@u3Ik(r'
        '#@L%N_GXN|8Dekta9ZG9*o?6^W9-csdo#w~>~SWAxi@<lF+5y(W9-csdo#w~46!#u?9B*!b3lm{q}~jvH$&>pka{zu-W*W8fYh5I^=3@H8B=e@)SEH&W=y>q'
        'Q*RD1Uf@02jHx$c>dlyXGo;=OsW%7oniK~dE->|GOuZRXZ-&&H;eKt7;PW&Lp*KV5%@BGsgx(CHH$&*n5k09z%$xDfZN|`>G4y5(y%|Gq#?YJb{%wwED+a?2'
        '+>D_&W9ZEodNYLH9C5V3)SEH&W=y>qQ*Xx9o8fkDhR~bQer`_S^+ATrn<4XN$h;XcZ-&g9A@gRqubVOSW(>U<LvO~=n=$lexVxJZdK-ijd{T><H)H0_n0Yg1'
        '-VB*HCp<AA^kxjb8AETz(3>&zW(>U<LT@o3Vu*p?v4qfDAoLapy#+#VfzVqJ^cD!c1w(Ja&|5I{77V=wLvMk*y#+&W!O&aaZg0WNTQKt$%)A9MZ!sv75`#Z)'
        'Y0!JMf|<8q<}H|ci$R}!61>}6AoLapy@kNTT7l48AoLapy#+#VLC{+Wq*8*Rw_xZk7<vna-h!dGVCXFvdJCZ?h7kPXD`wt;nYUo(Ed*EI0(W~0p(Tb8oEI2*'
        '3r608k+(qPE%=Myf|$2J<}HwU3uN8`_j(J2-U6YwpuOG#nYZB0-h!dGVCXFvdJBf$!ien&hTZ~qdkg#qxM1cjn0X6k-U6Ao;17Wdgx-QTdkd!Cf~mJ)>MaZ>'
        '28P}uFktMcH&-eIo?>B*gEb!31Xxp_7;v+<-0^AfJH8Em$H&3%_&WF<p9kMVZ>rUJSQAip!4gC6_(u309|^zXE8!S=3xwVRp|=PO7<YUq{Ejb$-|?w%fh!Eb'
        '&|47n7WlnzfxEp0VsC-iTOjrph`j~v_7+IJ1ygUq)LSt17EHYbQ*W^_VnFCE7<vna-h!dGVCXFvdJBZ!V$o|-f_Hlhrrv_7w_xfmn0gD`?JX94H%Ack76`os'
        'L2rT3TOjn79rUhM1b9kBrzCg^niiOO3ufMenYUo(Etq)={I<B@z24$rCWV=|VCF5Dc?;a?Ee>Z=7<vna-h!dGVCXFvdJBZ!0-?7+=q>PL;{vI-K<X`!dJCl9'
        '0;#v4-QI#eIWBm!w_xfmn0gDQ-h!#Oco;As^%f6T7#MmBhTejqw_xZkaId#u<}G-yx8QG(3#Q(JskdP2Es%PPzZNjA{XYHGPuP!!pS7Qq)$n8Wi}UHVU#cHZ'
        '=jW@@@>OQ%wfNMO)=G@NloGRPVi$$Tx2<<==VH%fD5uQcmO?g0TcqbU^lcPwS%gk^EnAg0*DhNq#J07?atf4vwt<|Bj!J3*_g(glh^H*h#HjTg$v36tw$t)r'
        'quXD0Ih(vLi)&YQIV8(IyS_webFgmR4(_=a>7COXcD`xE8|qRDZBNv&ZMueBE*#tal^5mpxcvCqmAwmn;u2fWo}|-mhpcAEx$h~vj)<E+mcDOEP1SPhO&chY'
        'o+5426xm<7opt5vx?9U@`PcvRH{bmFSO52$U;XaqfBoXcH^2R-Z+`I)zx&7k{_2-MeevR}|M>Mczy8~=|MM4{gI>JI^Z86i@~li(%h96b$@BTe+Ol1AV!b12'
        'oJb7hyDm4Lf^jx+Q}q9v)KP3RQ|^NfgASY6<a@QOn0+h%==Pj<W7XAUJRP^&rnG%=jY-C_O)+$R(>Ur==Yq+d=veo;b)Ak$X-zIo>&0_tnl^WyOe4&1*_7G&'
        'Ez>m8H`aUSY-~dloNtS7$e7#^g^ogQl5{?*@R(9mne|4cqNB}@o3`oRu01+Xi;MM`Ew}BV-W!{oYFi}qR)txzH?DWtxYT4{qD>{bzA-_%zVBn|V#!T2C`(89'
        'E!#8AtMThH%9HWS>7b%*qq;6MZObl&J~V2g#L=myqz%4N#YWFM*|nKXHp#Z?1t^elhE4Rj=|cN<jhZjYvMgTb!82_eWCCZe1CyIRwb_KA%J!}iwUy0mxrCx('
        'Nn$u==e=|d6UAhs{#Vm=_Mr{hNO{!dRo;zP6H;fb?_6=}P5Q>CrtO8KPd!D>U85t^xRA5&)$4R2k%__SUrv=B9;|0|)@OTjs3xr|eJCupQ3vdrUZr4@6(89Y'
        'o#WO;^_S8)+c(k`m5{MPCm^@dd;b=VnCEtN-5%;gbEke^sBtFCrl+pxy}j*=wXM%lk}2xLeNRq<0;_*l@symMlLy<QD-%`j;$o-RR?V&U){tXL=#1^GX}woZ'
        '=es7WH?b7ER;Rg|rS&bTY;?wFipF^L2=vfqlu2n<i*Y+%U0nAveXkMCIgJ+Db!kjyF{O!Z->RF7#;KiL?E0j4FD<DBo6Z;!4OdBx^Kh$_X<59y7>%c|bu!Nu'
        '7o+9ue9@Mjvk4|OO%~3n^lcM0l(s4QpcZl_bjjIPolIwAi5xr!l~ZU~T5V}j>(PU))aSGDWV~;Nvsn`cR@?L`8KJ%l>gUw!X<9);T2WkYl8V-nO2?`j(pjY;'
        'BDAf>jA-7r8Kd$>Q=r|1W^P@t5s+=PUW}(k{i~)5sf~SWsTHzb=bJVsNUyFYCw19_Q?#Wi-GgIgUsmm_o3WA{OVQhEurW4wp|sMv#*(T?_1Y)jiPvTnW_2w_'
        'Z{MkzxQ~*#Xb$q=ro1e(my0}qrJk<UP|z%{yWX~MdPhDKbtAn*6YcOfX)>XIG=VCe^L@{mT#TKXNAnBIt_`-)Ar^UzMy*Y?i{D*#8jZ*s@0;Xw@(2ZK^j5*P'
        'I=^~th}XYj<1?8q#g3e9G}F`!ud_{hgyw95=C(cTT*`@xI1SFGW6d9(#vMyd4x0Wt4c0-8(sfD4QlqK2;@U_Zr9@uSvPWpoHNO)}Xw?6=(zK)rFm*+fbB*QH'
        'w?1Uev3iwk@S1jMGDFE_ZgTHJDVq1F+RCG}rWsGWop>}_C%vE1u-R&2pkt%?pV!1H_DR!GO}#Wh>`JQ*>TK4L(lpHEVY0CX(dJRwGoLMXiA^HS%e{>{N}6f~'
        '?j-g>GvK~SEps!tA*SLrf@&J3gP9tgWKn&OI-#av^9b#EtusvH=T1L?qUAPgIMU@#pQ8)js%$lU8C7m?ORIKLNlEZJ+jaFZEQXw}nOe@$#Rq3LFBjvkGTXb{'
        's;?Om8`Y+<tuFo4>8d|gb7{0@9V+TIjn_srrPn0A*MMQzQWsoS*Zt7ujHk=FM$%DpKA!Bv<FZBv6=;Z}VIbPx`XNXq%`jRw*gzML!MDC>sMR>u>C6v$cpMTf'
        'jV$3U+Oo=%iRPiRW>U_UWv3p>>PbxQi!M@PNja;jO6rFsL)XO4r&KiYXpC1^WYqm==u|(RoTi4hcxxZtpj|k>KGma!W*dwSQVG2#5Hc*gvr!F+PUjE{8E$p9'
        'Ym+$i8tg+z`j^*b){vP#v@x@J*(heYmrv<Nn<e-zz^hSIuT}=9=NsGfowiTYh~zX0>W8UihNX94tMROBC7aS|^E9Yh9t`{#ZF^PPAMM(st0oOmnvROo)t=_5'
        'O>Z<hc{N|B%epLva%N4R)j!81jk+maT_i)Ayao-*kI<fLBNy82eHPbg1nY;#8>A};)vTr;#T509+#4Mt_PTD5ri;|-a?eTMI{l~j?IX12=5XoyoP(%kG_{GY'
        '^(5@{=0%e+^?AwrXw_*q#`b+F&auujKV-DJSXWDC^C%6vo~K&Yj8AW_Eea`V66%KBOQWeSbUL+#S9P_W=E<z-n$?V;F{F#XXmnkw>Bxh%t&5u<<(Fl2YjIK3'
        '{YG734Npi~3c7>}+8$!B+98*%Qy~pwr`cgN)aNdCE+s9>o~elsmd~QB@_175(yC9*lvOpla?uo2C%8#bSC=}WOdAS?VYy|8M^ifS)r|&S5$f9A>M|&+7k{v4'
        'T%1owle~CY_Ny*7X2>v9v)r}A<3TA6Mg7wSP1Q9?)_km}Zq*%Y;@EewQ7_&XwN2;y_|SGN&&SsTsAH?qM=z@eZ%rFpQG;mWtScF3)&2EkhZz=o9Ym{<&9*w%'
        't)Z53d2qy1eT@5y(ZPyqQPfJi^v48^Q=JX~H7Pdg7ERN2IvSd6c(s^17<E2kbeXIfBc<MDYOJT!Hk#z$d%gAb&;R$U-~LqF_SMh+{>6*m|I2^<{+Ivy`+xhp'
        '7cahVOyn0YjN4B5ePDf@$D?oCEWZ)cws9jinz8B>-nKF~UOi>hb!ur$l+J0oF|2fSVdm9N)Rs1AJW;3R+Qw=|;K_Bi*M*06s<G*jT6yh(`8IXCwl=aVWnHV5'
        'sF`(XbV#Mwl(8cfB&&}fp4k;^Vo*P(F-{ZP*6AdXpo=F?_nwD;sEJqNyK3xm-$c@hsCi@5#jEBZ!D&#YuC<NnG;``$-M(f{nrDe`qdI$2h9#87Mzwb;-6J(|'
        '_lW*{ek~hUL1}i7)F!UW!%Z~^YbKD@dpMn?8XA4h!-D{7)WPT?rRzxjhvqbzE^D6kR*xAs-t26qzJ8>s>}*kP3(&JB-Yng)cIrjjXBs2Jqoc&?U%W2)g!{I0'
        'HXB{27b>iVY=RDYj-<KjLz}m5(-O|!CVJL^VNJT*R=sOb6Gk03UEt~JPBUg*cG}nviB1f$<HoDyN^DFHjV?yrBQ>i!qE44_JkW*0>dXA_Y$rNh5f{y^bls^g'
        'Eoknp%X9TV(b~?q6gA<C6uTz6ra9d-?aLh{$z7hWZlIl})d(!=4pg9=8{^iG9yAATSl0lSH4esXRaQ)Dg6K8V3|_;MSJMQ0)%#N&{nhxaY!byAw|J~seY(E>'
        'WPCPWjh02HX15$boi}?@w|b>%;kuM}Mbq-*(QK|~jxX1qW;9!j@-$B_R=Rd9Z%TVUl<FC)#d+DC)Sv5eWq@n#Ovhx%U^d`t=*{&p{_YL>w>k9r50`qqD=c+&'
        'z+jlsJTI5(1#aH2O!9m=Wc~YIndj^@k@cDn7$TQE?T&qUuFI(LcA{;vay|aDod);hOAlQiGqiavG41*I<ygBu`t%2%e((ENvK@%uDzDBp$=4IE8E*#z*CyJq'
        'pW*$z>$O)d{5o}8SJisDt=f{(GEz6OzG*kwwe|4eVI0aA=VQH9nYLwEM!sHOx6hO1tz*lZVb!~?z0sI;OBds;>(9YjsyzG2t@_D$TJmBLREW3hzBtd_kTABx'
        '$lR`cIixIkQmb0d)?<0S^vhe8SkIOZr@h_mOvQYqJGL?29^1X*R~PfLMTQUP;O17fd)(^%9nD?MCfZk3&2W$M%($D?+Q{-!ebpa0>@2?-y&lgdJDp#>HLyLP'
        '*JXujcr(Ly^Q3aj`C{GM&py9dbw1sC{k0Ho*PfNttJzR-x+ufMIUk-6TuV&Uopqy)v6iP-XI{6&>8$yo&I?_G>1C{cuIu0wc=zYVY@ezpdNo^JdAi^I=AXa*'
        '*}s4Hd+LY2yH%@B!SR{;5iMGKyXP-2_c#7>^B<pIe?{S%B+l}DKAyfDt+V~{-aV{esQAvG>Hq#8TNY|Z'
    ),
    'solutions/I002/checked_primal_001.json.gz': (
        'c-n1Mdpy(a{|>|ExKYky8>y$zi1ExJJD8P2<a{dRxDY*C>m)IUsc1_FlH~9(R-{Ez5067dQOPDma;O*`B#I7x_v-t6f8X!x_xtB^-Pil$wflZw@9Vw|PC%i)'
        '9b+`<mBf9q@nLbhuvl|5+8=upR-G*Bd9ZdmN$#`UC~J!G-23&{+8_k+<eUlQqe-06J&h)2al$6oXSxyH?n>(xdM+N%^IY=w=^t(R_O^26+x+&G#q-50GY{Xd'
        'eE7U6<;SbhlphNZ-=};&@_pp|uA|GRinpxHKdeppvbOn$PRh5BOVKG`r#Gd1UsQeG;;`~%dBxz=%*0ar{fYah-Ym>5w%=cQwKO;XcKOJrEu*!MPko%9SpIh9'
        '#~x7g`7v5MGk^Qrw`PZw2ak)thT2CG{vOL|8h2>pGVUgG${Zdf8NBA5`eRrgFE&JeF3An>8+NumYB#*Jp;477yl?wXMt=cu>MJKYxpUrOGT=wK`q91x#N%g('
        '$6M|`TdApgAh$N)#~uccck6-FS}XtGOUjKmYMv3syvjW7^W&KTk2gkBJtL&oUzQ1&7kzm7%(<nv_k6?CsV^-$4<F)ka$D%<D66P@W68(p=P6L~)jSHEdSaT~'
        '%I~`4KSNHX7r3t$CRglM<e{e^g#M7r>axGRL68aktLdevhx6G-37q%$mTGJ~JX4}4Qco{$)RkJhV2xATHaW>BZ2ivHMs5=u^k{ip=Qo%edkb^^Fu`*cwnx2e'
        't<`;VxqVa4A5Z5}tR8(nXogIQy_mO(bMN=;Re-=HL<*4g9D!h~7WK`=bi&B*>u{+T(wtUP-vp<p(jPf#-NC<^*%FPAWlRKXLf($p?Aju>x=d`o4qN*%$8<e+'
        'QygjQcR_&sHu0{WqnFF=CWfWfSTq}-5w_%yOgZ+q<mbq@BwQ?1X|a6dc3;ABC2SRSVwil)@(~G2ov?$X0<u~deKBkOfrTC>jKHyi$RBo8Zbd`O_v)8AF26=A'
        'h?@^W)BHy7d@NQ>ODH>JCuJ4ct+}0;o$k1urIVd{NySPHVlP88QaEHRJo9$*CE2xV^7gtkBlsZ|q-VC2jQKSqj?FbJmYv>|O@YH|%?^p+uyZiElF+(PxZ+c1'
        'L$;iYJS&lB8w(jjRbJ+%vn>0laf;`Z)m5Il8)nN-S8^fb5f2IDF~e;py)EB$BvQX<1Ae3AMZwsU%tKk3BwcZlj!Ha_Nwc|9@}lIII5FZ;dzx_H>!_nLnq%N$'
        'sC1<mCrzlWg~OhD*m6Ua>(v$dJ#6bFL>Z7V6d<aA%mHP05L_QGAreJiio0KwbBq`LwXv)t7P*kCR_XRRDLUILNQ^XgkFR20w5k8|#ldmmxkGQV`vS$tb-%;~'
        'y@f~Wm7j&#TAh1i)S&%d>$s>lygcePet(|FwM+PH*}wL?Vg0ukrLz`<PIlDoAsr<9_xCY+SN=4cRZMIDNyb|P#Tb1FAq0wTBjQqy*RJdy9ZA($62CB?_<X_l'
        'h2`8M?UwVMpBGhhTAp=2TXdKFshujaJX*^&=(UagwsZH*R97DN(sHiO%6rbX?IWG3$F9L3GgVpCYx6>qiNBXUgd}9WKx^%^Ur-jKwMsQ+(OOr^^h*iv6)}3V'
        'mJ4u|elOL<jO7<aSuvb*7gT#urd9@}W1=0S)@vQeqz9&Us$(3N<Ls>A9b~)7s+PpI5_^Vn?~_S~nyi?ZeJ%dMHs#an4KLsO;ZDr)&{U>Dnx;GqnK^fl>4cdX'
        '3!(e!E=Tzlne8TR?FrJum+p%W$H=u2)a1jg*Q-Ip%Um&pxHDVV---M5qdCumv-z8AIN{NU%`mw+PvbF^!viDKtgndTSU$4#cuvWpr=k9JkySctnuk!?msy;1'
        '0Bc}1-g-pHmY)ZuoeqZ#UqI#OJlE-TI~T<qSep92>DeZo3u2x%k838h6;jp3GGKoWC6xRbMH=K*a|wk#BTw7k)q3DEdFU||U%oxN)ln&(MbOL7l}io9>yXo?'
        'W8ey<WrX!Wr~?9oH65d-;(4=pt4)56@mwhG!hj}C*R72ZXPGT0=rz*mrsO4JfzTRf36mG}V)P>Lf$1c5J&mzYKv+{TAvSbTua1XdNQ@hgYkWgP2xTz84EQ+z'
        '2P_Y`{d>6y8ImGz4p+e?h2n=GZ7$A!%Bi8aAu>@o)@`iTP08|r9&9`Afz?K)wMLbZEc0_z#zJxU0S%fivb6Pj6Uio`b_L$+F<O$B6$96<{{@NE!;`s*2fC)d'
        'bB0Kk?34ch)%V%EPf2&;g)i1BZkv4^$Kz(Tzn@LYKRJZ7SIP6dU3Ndrg2w!0<4Sp(tDhBumvAHg9_B|IGwr|7%H@s+6vzM8pI4G5M3rff)9j}U($nn41s!Sj'
        'GX)Tq{cHi5^@X=~49<|*HjaK<wM&{v7pm!!s>;rReCX91=|$MkauPXXJgYWfD^y~uUbk~jA}_0~ADV@)-jfr9MOu}%(&<^J=C77nk1`i+K%0KTr~elsaWt^I'
        '_<s=j8~g=6Nn)hLSy;t?I}29^f?ekUp`28hgAO@;DJC>}y+J%J?^x$Y{YqT6{CuyGzSvfK$VkuC8TgC@KGT8Ey})>~b6#l7!V`;ZSwSz-!Av*z-E2}-&bz6k'
        'zv4d`kE!UNe=zlb;Sq)Tp;0J-Pn66CgiNeMp(7R<k7=df$d>KvHP#Y87Y`Y0(Ge=W!1Q#|nLYMH#(J)l!UMqY@zx0XHFIHmFB-HBPiA#Z!Ig1(NHBVIC>TAo'
        '9+-{;a9w0uNrPt!TTVN78MvIgjNFm{XpuugpJz+^{rGmz7Qy{^2Ql+gV~_LqNBTFHc%y?8N54*O_}v3j*a!|#2>!=DLFB30;do3@nm`w_sBq*0YBkx}o}CdW'
        '0iN|f**X+XOt2gXZ!ppWg>3ne9*P}1_fYum^$cNNA}_k^5}9>1+NHF0QLuK5BlvOCP_Khx50kI++?!5{FMGk3tMfF}>Zas`Vs%HxCb(mgZFuUA{DfW!bp4z4'
        'PSj2FMgc{R{0owhj7dlK49F`_U7@1P-6TI3--^PEA?+^C@B0J<tkBxx69L;%vj-}d*Nf6|rLbbK+RC$v#CDVpJzzZuNaqvz)=-=dnWf~Mtfo>?w$&~_*H{XT'
        'ztF)N?s~Fr?uoc0Qli@)`F4@>Fq!e)-JoTSD4M`r{&KbAPEqyf^u$e_SfXUv*&vi#17k8*EnTHH-Zt#q>(n+<L^!(fG=-kU8C8u>#@xu4mkLM2jVm&!`2`xp'
        'Fxn8+DfxWJC^du3Og7Xgt<3QsxN(E4xLHWSx_at%VV&a>))4PeEV_5-cER0{kh12n8UskX9RseUE+SZTd&_rG(Gw_b3tJ?F6v5yq3f9<NK%RTmnm5>VJ?!tY'
        '!La$hW6lD`o^}bww;ziZF!uh$Bngt<F||I#G$bTweTZwQP0&)6L4R#CAQS0U(gn~Uol_p{8VYL7!g?#|DtJhaqe-djA!n3EDIWpNoT5QaqnmV6Bfuw#g7w?u'
        'oiSPqvX$IUr=hP9j$%PI1*28U=Sn^_l6;sQA<Pp|AtVaW?z#9anGwyz&gbqScT%?XTfh5YK`(1>?0fj+tjdJ@CK3~W()KT<5Ha@MHw!wyy-}w7Nj)fF4SRf<'
        'Y1&l{O@`ecL@H&Q;ZO7M7{n{(fHFfhV}7n{{uMkCZ9Scn>z#iUAMV+b7Dw-BixVM~1U}9d-M%ti*dXNujryx{r_lnD7BzF4hSCmjh_#nX3v1AUW)6a76dxSv'
        's$81qW8d8v&3$1s*GXa~KPjuQH=<F8*{Iz#7dAW=HT57Xsj{%d)<CYju<28nV^dX-fm}yn(_)xobL`=t^h=oIor8OiHXhHH58I1I;DSuaZS;B$tWQK-AJGs9'
        '%^0Mi*X*0<@MmXC(+ssL_&E{zHMr8SrlDaIT1dPRDU+WQD%|>VpfjV#SGN@#6c1^Ss|QCBfr0jwzZLUpo-={ch~l&S^RJ>_-q9f5d2E7uA<TfwjJu6M%>g|N'
        'mwD<o0+Y}`;p#wDFh{?b-T#V4yi;`oZQM~9QpsP!BG5ja>CN`=68Nqj`KoJvPzSctTmBMCW5ME?Hap`l3YMdIm>Y`HTHMg;XfYd^Ch<Hf@n+{Tk_)9gII)(i'
        's9h6<(j4b&Lo>h7j8CJRFJwosYojpQ3mg6_fM!OdZbqD3F5ne(Iu*&fLv6A~qRr7S@9d`pr^I;WSQ@jf8L=Jd2fS`lTsy59@g3<$ygvV=Nr3j@oL$-0S<kD@'
        ';Y2bC)9tHVfDN)r2d;9DAG-BomYUH#uTh5$VN8}D-A3C#DJlHR?xMp^@%-FSs)mhin&)=EKTw*$+|c~1|Kaum-Aew~>LjRZU6qqjd-U7+8e_=CrXAtLzpHH5'
        '8c!BBd543B1^uMH;l$>u!xHMnkX?Fh8A7=8dx&3NDtyrx6V?>inLbTJudd){cn|0fX@+}_);nm1OY{skKgHH3n)QY{ulX4<`L!C%6HTVTWMF$Jy9T!p*xvci'
        '9E5^7NJF=aC}u-mnrPr~jz3k)20b2(4<U3^xvVoLUvx>9g;l;Q%7-V4$FpIu%7jb#oJ6r0&^M>|_^C^~kJy72e|n`p6NVvH!(nrxLmUaf6(sC9UMX00hvy8<'
        'o|-X512;JUNl@*n0AxX016zAag(3w=S-(hOa{N#J=T?OdBE4Sv7ChvtBbMy95w6rLDPOAbMQJV+X>3F&_KLPiK0%EQSMX(FZ|cvC=g5M7oe3v2R|Wm10q8ji'
        'J^Y&n<l^(VdeqC|aK7wPMNNf2XYX>tagi1jU5Z9T@iSfXuj&xP8ferES3f>lW8wI55nQp)hh*mJhwK7AliTScgmRzHn<&qncz<LU&)VloZm6(NBnAzvHq@*D'
        'mgm>t)54l`Bxgctmhw~m^K0aQ4QcFoUJYv8?&HZ1X~(>7`kF|_?QR+vH(wK|4I}9;P_6wWlp&!^2~9qD_kwFW${Yck7m?R@`>9u9ce!<dSv%k+IWPRgaur{K'
        'Pep<3j4m2l)0m$ToPR~*rovb_TGJxfw1fEWhQDGRuNbjYu@0mdOz6)PQ!F|_tT`@zdknP}ay0fBg6Xs!>vlE^xoZ2;H7KU;-I2`(XGO@p6$v-|nN0;vz2PI%'
        'QDVvoMrC1@u4#W!!haPU%=qn&R4+U`y-SQ*ZOmtRv#%_&{Ds$tRKwBCz*+fQoH5!KXr_|iSAs<c0Ly=1EWxwk#CMQ|#Cih=iC!<$%9*CgpXR=b?N<4<hKIa$'
        '#L@tmiCz3`;UMn&C9i;T?HX0x8r&WKU}j+4fw}{oZJ(6iuX%P>L-)nTnvJHoJAT1_pitXbb7SB`cv4Vo-Pm8_O;5wy58qAx^RBxbkxexME!4%Jn}(E2upw6E'
        'rOo^5b$5g{(ZHQpjRsa`f;&;CR3c<fS0@R03=r;Hn-iHvWhydEXRLUd#)N<jjUbfze4MdhLRxw6Zww%BffFz%+m491Czc%+lh<90wKZKtCPqD=*S|lqxi8{Z'
        '3m1`+77j2QB`qBN+1upG!UA0ITiX%Wkl4ES^vz(Om%3S(t+`Nvh-}>L3)~L^zSji5%?{45F$P0+LGp@VbSn7SarreG*Fn~YO~w1`;L6~hw<P;1b{&`&FS|g&'
        'M`)1k3^1A+X=qS06IZ5xrkHg5>eli0?jB{f74*b0<S$ljG+iv(TLC)8Y%T!3BHaNB4x|Urza<oM(Jfh4s`A~90eB+rvnUJ$X=b_R*QyZ1n(@?(B{53FA_Un{'
        '+Po>z06cvRj$|?qaum6ugK(vPpfTV~$h2LjQ}QdZ9Xo@Z`i5X49+c2dv0djs07>(FD2D6<4<&4p7{`#l#WDHd*ftm`)0cWo@Gy~q8Wo<^kRNvoiA_R{Na)l5'
        'rQ<zjo-b4BUe<wnRO{rjyIWrq23(AY5e&5gct8<(J=u31S3$eR9iw3pT$CBiu5l+}BO39_z1Uq=5$#7r9OZeRi3HD^Co*G%=Rwh;+fTWRrzv+SGc>;zM7voG'
        '&0MNB)EejK1`9vSUdjal$4dg9?!^Q@X_K|2@X>7q?B<2ANU}!>9hFdUF#<X!p=yuzRNno1MOxZ@G&V_222EBnYCB@Z0Wo*{8FOA1e=}F1Pee9x^;5rv4RM3C'
        ')2+b8BO+V6`sEcmjhKR$F5qPWHFJrE*0$JXYSezDo})A`B7)s2c6ByIn?OiFIk9~2ZvnW$))-v`PX?^gtlkD()jLkeNJ%LCC;bl<_U6Wtg7l-R`8AM>&BF0G'
        'V<KmOoeq3ef6Zrk0Hb%HfzeJ#xl1hX{2CQ-XgnA$F-p6F&jMjlu|BcGZ_bXI`9<snn)eu%QVmzWW&Ob`Gm(AWA(EYCGvk$cgnh#y5=ym?Os<A=0)vV-K*|^U'
        'D;1;=Nq1$EDr;_j@s{<O9^F<=v+{v6#c3zD`&4cqA*8p5B+XS_@Qy?gU&p$bIXD#_PbYTTB|mhs>x$6Q$&N{{<91T~E4P&!DxD(RwSA#ZPQ0qSt*``@F+y;b'
        'uY+HJA@Y(RaJZHf9gEZVs1u85i#=>=a{P=}MtV8oDF=QwfJF3;Qbu?dSdqz*{TxJI0Ez4xg@naYsLn)T6g)HG)^8JDLLPO+yK=*fA15>6rgnMB^LV+Wsr`in'
        'RMSWlhrQDUTeDL(o0rfE&Y{11j}NOC3zu&z!Ru19#BnJ7YC-A|A!)Euvatvh3M|vp7pk*Q@*W!#OC1WK*~@YJ<PpVg5gkWx2=4N|w(V=wO7Vqkwm1%hsTO3j'
        'd5<(OJJua9-e6R&jaGzt7MmKC!_b_w`XcR!KkqZ-!lsjo2!V%!qdDjFpJ{hUq=OPEwA#hO!Dp*ae>KX&zNIy~a1aZ(ep=%2oSn5CXJ{Z6<Q&U?jFa9`d2&t<'
        'GWn<Awt^H)dsJ1r)WVj^elUwdZxFP9Ck2WKj;>MiOHamTQ3f;t>zMEq+Sv}u?lRFg>WI)##hkwX0FDp@*s<AzCi>)#3PB@DxERx~#bgiZF9ZyuX?<&SimORJ'
        'X}gEDX?<$}zg!&)wk0=#EX9qK%~grLeTx0=7M0+3mCyaQ8>f`(XyY1<pk_^*NY7!5oG=EZ0_vn;dC=OAVSNEc(%}Hq!iguy6xSGTCmUvZT9^7jGn>tRg5ko|'
        '11*h=GB}y(19T1GYYFf*qaTh~6G$Q(#h=VfzrhRgB{_OWGfxh+G4|i*nFdQ}jjZmon@L$b)8Qy)=1^Pw{$G^+FKQBZ(v}q86gA;h|3NFLQhYMAu9vG^Kj>&9'
        'jFOr2C{&(okHc|P6?J!`P@9TIQk0}T3zf;_cpL`-KB5StSYNXSfSLOZsjg&l+r4}$J15#4fe;On$==cG+MY#j5#*YpyJRxm4){JDhe2;D3Q3u9_biMb{jyqi'
        'O+ZW2X5oI*myIWM)&vNe)P?8F1h&NZX^Y#2|DshEw|}XG_$A$lh61HM-nxSx1@Y;m$OeS!*+GiKEQK=wW%oqsO7#xL8KP-|oRj2RMpIrHCwbi}7Qpl2E#xS9'
        '5CtT;BVs?u#vlP?<Cj2=+z;ojCaYjDWdROUwo}d$3XLm#g)GB8e>C?S&D*<K?v<CYiZ|FYdbv8mC$Bow$F%x_Z+#UlKvc3}42yOYtwk1B|GoR0zjj#|O0F#o'
        '|IpFSHCnq9m@Fg39RyGZ0A^kkiNfsLwc8jIE(kET2**DJE=Ly(JJO0GF__bqQ5bZ%z!gGHyXOk&h&Y#hEWg_V0nZD-8Fi%Hivw+q8sxx5l2k{-OLsoE{kTEL'
        'yF7)q<Ltslw#V(SN@~J)4lGFh?Z+s>+jpCPN*IX*tzVHVW<<49XQ^4sR}A&Vg4`p#$9U;*hZ$(+!{}#^BYy?=4t@WMxe=Lxg9Gy%fq5)lHrfKtJydxg+&1RL'
        '$`COBdQ`STJO;Dj28iwxV+)MuZg(;{8HYd|oHAJlqRoOcc#lw|zZwn?gFEd?5Frge9L2f3Q_<mF>1B)zLQObk!Gbad45MK%apHMUKFWHi!3xWvp>@R9GZJ|Z'
        'HJ+B3ffPIC+(N*Sk8o-`S|GFFPV*P$>uQ6UNhilQAk^vyU;jY24^k*`HqY5?JI5k<81T{vc=^*@vcz0-Aas=8V;!4{+Yg7I)lTPml~Fo97@wUj0WRII+`y|2'
        '^4TG}R!#BgtH%47@^!p@X08y@@oz8PlY>>)u39={t{oQHnK^hxwk-^|CzYPx6Nu7}5@>X00ZIDf^?;o|P&S~La8Tt)sz#s+94)LTQ)V9oxJ3NCdJt8bW=E?z'
        'a6y2JQAb?A8p0gZ$sJLqT)1veAO>9_I7fxr?OVK`@@;<0_f4x-ty)=;S#|u=0{qfysa5|2EIEwS'
    ),
    'solutions/I002/large_2.json': (
        'c-rlqO^+kXb*A?Q{2v;%zPgHYPJGU+z0g9i058=SL}X@UHzgKHk*ro%33oB$!E8Jj81TXdW?)G60P@O%*$v=@{*3kYFMN_;RYk^2)vc<&&AQzUL47-dnT$B`'
        'o;W8m9!CD+&;RVztBd6-udbFC|LN7mU(Q$K%RIUGVqHFKep1@i_+1&j%ag03AF%05<6QK#{ll9NUe3BQ(GM-gdAb_zGh2+`jHh`r`r%*w@CQE{E!#5H%GqeO'
        'C}n%|WjmV>x4ig^_qkoY>Sv2rtGDIVcsjq*e~qW(Re9Bom#f9Nxmt~9)BpS`zgp(Y`J{BOhTFUvFJH~3lWV;yul6-}uh@Rkd^Q=k*ZNJr82+gRQ@Z_!{`39t'
        'Px;b(aa+P#Lib8UOTK6B71`q=cU<I;ZXS+56pxG2aS@qH8CA--Qda2zReC^`E|9O34ZYy|MU`Gqr5jx723N*l*NaWj*I(>Lk4N{%@A}vT*L--p>*M}kA9w%y'
        'xcAq`oxcu8cR%j>^>NRyD+7348Nlnx0A8;LknR^%I#3zE>&p0DQ>c_xda)kB`+cp9-}UkMU2~-qTp0zf^nxqB;H@Ve%Yl#OAV+FAxZ88f;h-oU4c3Q{gM1u0'
        '91hI4qz8GR9OPII^li)Gqs$I+HnW2qi{WrYKY$vlvBEwmR?sJ*205Eh@v+q49x^waLE`YtS~x8GZj0f;iG%+fDL#Qn@jyAq!Ls7!xGguwO}UZ7b<oXmJ8q7f'
        'adT|Tn`2Yn99#0{SPwT9J=|3Ea8uF4O=W(#sR-hRj;7h0wI1&Gox<^_Dt)M=kvEm;;f8Bta5P2VROE0|k;Bbe4s^e$G7elB2(I*kk2HNF=D4WR2SICFIathm'
        '0}&n+J+}(^NQClnG|0yqJp5Rt3*VLs<zXT`EPJX7`Ozxmnh51gMJNxN3Hil|kiQEWtjvUm3i(DNv@cqO@^}$GP=oX^4W3UlmSYXd^Gc8&FTr{=cE=i&Gmu~<'
        'C9Fha`tbAMVcAnBLi&zQgilHd{jmt?Q<w)omI$9R71FT^`Ha^k@=y(iM^1$F2``NwszLg$u1cPJB8+D+5xz7L%GoT9`SBv;^U+{>F&W_*iI5(&ERpAx;9=P}'
        'SeAUGr7=BJgzK^V(`#cnQsG&M@LNa;&u4A?1QkB>;`mT;U@CmL2<auSOU@`K{G^^#KX5AK2R<YuKF@gkydtCzzc}Wz-n8TMUYL-)<f-tySH~Y`D*QM}Aw5Zi'
        'l?@aAyfpdd{K6-{bzBR`^3Z_n9<(&!^V~8ybAW-)W#8_M_Kxc)mw(9{ci)BzYk47k;t{zr74nlJa(K}Q!}&ZcJRcR(%iA@f_#hS1rz^tRT=<dpP543kCh`JR'
        'm>&7a`qNpR(1TR?;nTv}BkKn)PUNGcg%73}*gPaH{H(!qeNgj+Eo6CC6+S5~<VXL|gg$SaoPi2I&h{NYGhWU7xVi9?A-c{9D}1~P&*q_Z^*Ig8XPoAPt&q=#'
        'E0nW&SO@~LeaQBmd|n{G?6mOAH<8)Bm=!X8P75E;GJN>oJUs>UXaD(`^-F$cT~p!NJhXne3d2iTBA?Or-RGa1Jaa&f=eanc&(CSjcoUhP8D-$lzc_iGfJ`6!'
        '7bnj<70UCX{!d#Xi#gM@@T^xS^3veKGylnnJbLFuK1bvib12C9{Q9mg!pHvP<WtECpBbm&?}7&Tnb#)rpp6syoD{y80~tQf4?v%o6@LE7$%p&N34eI1i_bY8'
        'KlovxxQD3lvA;O^bawAPL)K523H?j?9WtG_2+!wt$RA|~`I|o~9RAuU@#0-sjQeq$*DpW1ec#b|+Ld|H|C_Ex`&T+uUgl){PSCe6ekzN_Y_V32Wirv(K#mO?'
        'W6Sr*?mj=y%Vp{GW2?ng*?Yxony0IAJDzKU-i=q+>lZ^!%d4)m<E1w7)x0cTy&W%Cv&HqR>8vXkcl(kj<L<C0)$eI%!>gZGWz^3WqgHRzjn?m@I{4VCydRaH'
        'U5)j|W!jd}d@*~szE__o%l)Uy`?>afU4HA$>la%!lQO&_i$v}W#$-G#d9aU!cw73jtK2QL?d_nV+u}E6S{8Y7zi>Gl?s_<*v~NrM(~sVYZg!c+)6u#yLp^(M'
        'Zmm9Dt`=Io8m+G9MGb#7T`eEj;LVNi-|?Uy2TfVcCfaHpx8Yvpd&YgS7x${XDT@*Oz-4|vdN-a;c3Qf1ri(t0C#sfp|27@CW0iI7)neWHAAhwgyqYer=JVNN'
        'Baz$k%d&bq8;UL#Wf0`mYPj*<M$1v2cB4(Vmv?2p^M%bD*6!Hv;{A`O^u>Gn>fSuDE#<H7P2}5B`Re{;u`RasVplKr)h`V75660Osuz<1<pjzZl!J~E=qZ7&'
        'k_YAM-tti~=q-WnGUzUYF|GBMNA$%tp$a~}(YjpF1r}8}RN+xY0N)+a1qpV~z#7<d!p4$g-`G^Z&J*lC!R}LlHP8YZp;T<f&;m8BY$~7u7>+(e3ox_*`&t8d'
        'E6PfFy<Ln%$w-upM9D~$ycK1wBGyE~NR$jk$xxIGMaer+)~pCSPq6m{yHBwHK$N@_Wvzyx2^bDOv;f25XJ~?rDr;X;6{T!NNyp{&W(g9dAW;eur65rXm?;I#'
        'l!8PlP?Q2iDNvMxL@7{|0!1lMlmbO5P?UmZO4(_$Rsjvb&;SfapP>cnnv|U;53jH&dfTli>9}0b1r}8}RN+xYRg)HJ(jrY-s7VVoX`v=9(xlyKvQ_~*Pq6nu'
        'k`_wRB1u{}O<Jf)3pHt>CN0#YMVhoolMc+24kVNgNzx%nIwVPlB<X-89g?KmO0w2DgRTIIbWo9Qr^srJ1uZ7nd4jzMl5|j#4oT8MNjfM=2PNsCBpsBbg9)WW'
        'vD*VpdK9}o5~W9?^hlH*iP8g6dL&AZ=1C7#>7gn;RHaArq=&KFLsfdHN)J`(p(;I6rAM*bLs5DtN)JWpp(s5RrLT)pbop~rYuUPjQH2~oJ6M-nbb&(^9#sTX'
        '5m7}#6;)MkYGBt1_Psh+Zfaon$syBwU`Yz-3fO;w24H9a#$(T*0Sx=ku>TuTQl$cpKSKd9v;Zg2W-+J&_Fw7(VB{{0+=aL9Qme42!l4R}DgvsAHHGokU8K@I'
        '13M0TPS{wm?*u!)@s>)H3HF{~_kq7K^cRNy!q8tB`3vv-rB(qAz;O5(T7aPi7+PTCFBL=A{e_{w@XlWj?<L4x1i6bKcM;?+g4{)ry9ja@*}97ymnU?=#$Re3'
        'hdn3Qb%K2-*!jA<2y_>L?jq1#WaloGuL0g7&|3s~iy&_i=q&=hMWD9`^cI2MA}G4Z&ReQVh6bp+i$(5Yk-J#rE*80qMebseyIABd7PyN=?qYZDQn`X)&k1&Y'
        '<1V!d*mtU?A{Kg!MY))T&SGI~vCvyA^cIV}#ll?7?%btzi9;2z{|rZ;p#e6|QZci@{tN6s$i>{&TjaPLULdH#q6&v9JgNw&BBF`}y0LK<s#FlP2(}gMJHgHq'
        '>^;Hm6YM`h15g4T1@7XYyEx=74h0tngNuW~#X)~@&|e(%7l(q2L#dd9?&6@k_^rFpaXGv|P=!Sm4pn$m5l}@nws;g<Jc=zIx{HVI;-R~E=q?_*i-+#wp}TnK'
        'E*^##5B<eMfAKqismY@HoX10d@o1&*p}TnKE*`pzNABX0yZD{E)GF!<2q3rw<Sk+AEp%LN(FG1wcvKNkMMM<|cF({Xf;HG!0&8IR>yO0(^p*g<CG5PVVts-Z'
        'U}yn`7N`f8fPzba&Jtj73D8>t^p*g<B_MAJ$XfyoE&;kr1i>XDcZn#tMC30K`AbCp61V<RDUaxa1iNQo4Z#|0EZBL1y|24V+__7wBEWk=0}!+TLklppK;2y;'
        'iY*bkON8zcckWWV88iSx1Ju1GB5#S%TO#z91cFOK-ja~FB;+j#c}qgxl2CL>$Xyb0mjvA<L3c^eT@rMc1l=VecS$>Up-M$SS430+`_Hid4ExWp{|x(IU+5?3'
        'EeQsf1l=V;cS*=y5?tx0oxfBD0JsYoxJhZY9wU{C>cgR-!oqtwSmR+$fHe`;B-~Gfx<l9mbi!_etFRsFPs!Fb*brdP(%?-?gLf?r-nKM&-_k%QT32CP)ZJ)Z'
        '<6sRo1!GY#wgqEb2$V(LnbtMH5(IKJ!dw1?;t%0nf4uFF_x<t4KY`}~gm?Z=Z2h0u`#-Vye`5Fl#P&bl|0nEDdjz0b6Y)jZ7L0Ad*cN~TAhh726CeP=s6;1N'
        'fD<sl2^s+700cu5?TG-c)l|1^h(Rt#kO&}%1Q28b2tok_sQ`jl05S3=hTeqH0K#kl?co5b)nF?SHUnWh5H>{Z_fFfIh%dsnU~CJ<wgBG5I5uHWfcB(7tyhdq'
        '!B`ZGZ2`Oq(gK8W0b(4S1O+EZ3=l*H2r>f%p#g%_06}bk5H~;&9H2cpP^}?+(Fwa@D-bpVh)tLuAPf)?CJ0EdJ7I``FhxKRBOu5Tkibk2g9L<00>UT(VU~a('
        'Oh9{@peBF8hCtr50}8lOfiDqQV_}VhH6GRkSQBAQ!W}iZig48l%V9eZHU#h|3t>---3c=WgdqdMlmTJPfFNf;7P^zg!O3EO!mt5h+JG=_Ko+5Fgn<LHXitbN'
        '%=H|64zXhnYL^JS#KIZ}Ydow8uqMKq`ZVOQH(~gIFnvH6KOoE>kV9}AVE}<Jfj|!J5|P8+gdqgN6aqmEfgH~D9E?twL?DbJ5M~hw!w3Xv1ajD$FpxldBH`$M'
        '9xa_9l0cA2AP6N8q!I{X2?V(W^3a_;awm`73Bw75=>)=f0%1OZFrYvlJryTRC=f;z2r~+VAqB#e0(t099!4h*-N|Ej!l(jaR)H|AKpqCCJ+4r#!G=J|UVzaF'
        'LJJh2KS6GRAh<w~Tp)-pP(W)Z$Sx3u7YNe}gz*K!`~qQsfgr&^0lE`L7${(O!W08xjDax6KoDdgNHWkKWvF$Eu_72tg0U$Wn*u~9$TJWI8VC~&6rnrqpa!Z`'
        '2)x9?8V74UtO>BD?oAMFAj~!ph8qae4TSLq!h8co9GxKIK$vkL3^@>{90+3$ggFP=gAQD)5m;kUrx;s;u_hRsg0U%pJ3-)qF!4Ybd7uQ{DWN@FNIek59td&|'
        '1i=S_<O4zUfgt-p7=9p3KM=+r2=fnw0SHQP7dJt7N^sXH!KD+XAP8d+ggFSpAOs~CoDzN#k>DOKW+4c}5QJ$6f;a?W9)c2l5P^vZHel(*2#8<<e}@W*2!=!i'
        'Ln4A95y6m%U`Rx;!9PgFNCaaff-w@o7>QtrL@-7o*x=u#VkUwy6Tz5?V9Z3Yfj>?)C^)gfKTkFI_o;g(qWVqP6pT$#cPBPz>BI*ANEIUy3{OE|$V4y!;F}>5'
        '!4QdHh(s_%A{ZeN43P-NNCaaff-w@o7>QtvL@-1m7$Xr(*qtyF!I+6)%tSC|A{a6ej1Na(LdhNzicXA?2*yYRV<dtJ{^A=W5sVK>V8}!;Vj`GPbYkR8_>=^E'
        'OaeY90UwmWFgQUZf=`^5aN@Xx6XzwII56SFi3ymA;1h=?oH#Y%#IXq{&P_ORaKed`6Y$Xq7>Zzq?zCqjs@GssFg68aQ-J8iXcw1H9HGGIF*ytJCWu5ZL?Rd>'
        '5e$(ChDZcMB!UI{6J#P-us>laf-w}q7>ZyFMKFXSSkQAl#!LhYS~@XCA{ZkPjFAY2NCZP9g7Mi3EHE}<B!V##!5E2Ph(s_xV1Y3c!I+6)3kV~&C^$hRf*}&Y'
        '5Q$)jL@-1m7@f4hkcePRL@*{I7!whUi3r9-1X~=O@SzKgnFz*A1Y;(GF%!X<iD1Y?u!Tz}%tWw7z#d~Hf-w@o7>QsD{mH`Peef9!j1OU8$V9M1{sfr_hD-!Q'
        'CW0Xo!H|hy$VBjtiJ)3P4K@L`0i7@$HUnWhfZ&9g2*ykV<6{{ZLlKOj2*ywZLnwkV6v6m-26iw$VJLzz6u}sZV26%0VR%LZJM>_W@gWWDp*uk+f*};a5Q<<3'
        'MKFXS7(x+@PHSLzTmxe$f-w}q7>ZyFMKFdU*h7DUOax;lf-w`pn2BJ_L@;I|7%~y;u{(LRi^~{_U<^eth9Ve45e$!TV0eZD!$TYxGZ74#2!>1qqmvvMA`uLc'
        '2!==mLnML`62So-+lYw>#zX{TB7!jy!I+5PfRnvF5>c(eh5$<^OhhmyA{Y}942cMaL<Hl*9T+1KjFAY&NCaaff*}&Y5Q$)nL@-7oIHD&J@R$dNNCZP9f*}&Y'
        '5Q$)jMDPxYph`u;{WQ3WaMcOJVKWf61Bgu#=Xw~4V2ngCMj{v^5sZ-thG#!;g#HAP2*yYRV<dtx62TaW;0RN_h#y5@CW0e;u!oL;V0aD$LnMMB62TCOV2DI8'
        'L?Rd>5e$(C#z+KXB!V##!5E2Pj6^Uz6oTQY5WGhssx=Yb4O@b-B^X<Rp@e`lVIqR@=@6XY7A__t7!whk;IG;lBN3diH(@41;3*Me;Az8<iV#Re2&5teQV{~F'
        '2!T|D81N`UFccveiVzG%2!<jALlI(-JBdMrkzgi5FcTq|i4e?02xcM#G7)0n8N`^05O_?4;A0{LGZBKB2*Jlh2s|c2;4u+`nFxVQgg_=jc1(m+DlELj!5R;1'
        '0<5VfdjgpV!Ayi;CPFY1A()8}%tQ!eA_OxL0^bxN7>N*!L<mMA1S1gwkqE&^gg_)h@G%jBnFzs5gkUB@;4u+`nFt~1PJ1Nc=o*AX2s|c27#v|Fkckk;L<nRe'
        '1TqoA$eAD#AsC4ej6?`VA_OB5f{_TpNQ5wqO_+!fOhgF7qwz5iAsC1d2t)`5A_M{vf?p>gn1~QeL<lA#1in&2;3*M;i3q``L<mA6M8Hoo1ix1TzgPmlSpvUW'
        '0>4`V5)p!5FM){&Iq`;x6R(&!@s5cTFPVTugq(QI#EJJzKqNvi5+NsEHF4ry6ZmBl_-zyLln8-Dgq(QY#EJJ!oOt1c;6(4lJ10)ObOIw0f{uw0cua&qCPE++'
        'A&`j>$V3QaA_N{2ArOiX3`GcrA_PMbf}se(P=vr^A_N{2AsC5}JrYs92%CbjDHxlAu_@|EguwSv2tFl3FcKjci4crL2t*<TpAsSPlnB8{ggE3*=#&V7M1(*h'
        'LUu$%t-`}g0<5XO`N%<E!a#&zAVM$@AsC1d3`7WiONC$}LLB;~lVBi1Fc2Xah!6}!2m~SozO6zW+Q1cjNQ7V>LNE^@n1>K}NQ6KhLhu<8f`JG@heQbEAq4Ue'
        '0(l65JcK|VLLd(zh=&l5p6Ov6LNE>?7>5vyLkPwp1fLNh_$?OV(fN9Uc?iKggkT;*Fb^S+hY-v|$exF&);QED#+G2L3C5-X-sEv;!iPkNzq92uRD8XzzG!FD'
        '<!X_~)77Y*UCt+EHJ(jJi>s-A@)z41jHmOf)oA%Pv-4Vfkt~&tVr~lOz-=2S#lA=r8p=gNAugpb#m2;7n<h)lA#|m;eQ5gJHy68>t;+j5w=EQ6+uC9|1<F3#'
        'K+Z)+B{hNjF8fBrQx<1p)OwEOo6>UIX?d~H?QgrBP2QEoojbc6l4YM=U!t@*Sl6-$anHp_@0@;N=bJ{np)RG+_CyWarfbOM!m-`oc~Rbt%g^uJ*}KpuF0u9O'
        'NxGbJ$lkR%_dR9T5pmPU()TTum|IT08LUNmiL^~qWPj&&)|K1)ZY{6nzx#jx^$)-P=YRjVfByY1|I6#wfB4Pc{^3{u<M;pb|Ni!${`&Rn-~OLp|KZpF?RWq3'
        'tIdaAzs~ddOh@vvOjpa%qU6b!^Xs)`yXeGvN76Wv7|3^BZaf9!Y~rTq|2IiTw9QPp4>}AsMzP8FYFRP+R(|95Ty<mB)nq&!x7(()eQ}LR#<5K?bbZq}>Qm=}'
        '$(`s}_qlbQj!9`vE=}vjb7z`1cb-fm%uj5}?CQWYjr5K6-Z>lF&;;k(;u|t1H$<VMkeei(k19M?m8;Bpqf*h)X2(t2bWdxK4%Fg$J!Z>od#LxuCa2mK3B6Te'
        'mh6q|T{bQ?*_UWjiLP%<kgo6hn7UYU(+tYe5q@HOrg=4fS4Md<els0Zv~5(^g{E!UrJx?HCQ2NgYD(JR8&z!d%-(7<n{1M8U8{B@;|!bVbJK<PX^omM%Caop'
        '<zZ&pHpm3dUI!*OeQL7_L6z-YBWf#~*>VX*#gfEu%+7o18YYU#M*Xj*>+EA2w2|_t%d5N_uO_6<THm?ibT;W5pPIH8l0NkmId_eYP~$?*zSmi&3yE}Abo!T5'
        'Wrs)WStskuy*X5q)|EaK7Td(0UDK-+Y_j4bo1#8$UDWwfI%oSvx}p*?HmCz~E4}wmXv93XtGo8lIW%{rkWk}HmQ7Dx(eL)QFV?m`M@gpW9PWE^eH&TlcNI^`'
        '**ST%J-RYc<u0ywifz^0YVRo8|IiuRS<`y2GoA06th0%w*tP2BYL?cwq_R<u&lHXEIwR0yn^7jET`k7#cy)bumg#$qXwGT0(5_2kGK(oqZ2MNHxoDi)$;GZu'
        '`t7A9wP4d3BckCdsc{}}l`<`hH`k-_^qo5MY;iqW&aM`1*-bXVq#-<WPNi>~sG+n?(Fe7VGoee)wmQjlHkQc2b5J>jhNab(7PTHd+Dd)C98bpkW;mNECsy0^'
        'DH)-@3p&r~tS3a&wq9MUH%UcnNu^_T8d9&)5E0r|V@5PjZN{j)*A!^y(9EstH3G7Y){F7f==`dwLTY2*T55%?SAWyy1nG6E$w{Z|VN$fEDcz%EWnWh9+xxMS'
        '981x!)nH?6?m}s$b&Vxek?OTiz7wy_D9k#w82$QA&BT3_%tdpMM>pk7nY~%$`CFaoS`7uw;_lSj_D%1|hoaL+FVRFh{7srn=pRj>O6Ppvb0!yKr{>Z8!m?{M'
        '5!4|Td5%V{O|^^PU3MCc$Q$pQ<kWeDf;9S7!M5sOy*9+_U$OC-OqXIu&NiB9YKGU@COt!QHbHaS9(FF}L`9qiXVbCfk51!`r6vbaWofVuYLu=^I+hwuy%pC+'
        '>L?}hnwC97d+y9Tv4lqF|5looGy$eg({iJ+och*>tT|S%k_}$dE=^`Axy()OT_{EK9#va;mew@mX}1%PM(d>CXEbcKni%NVX#VFlv5I}tbW~F>O%S`%YJ)nP'
        'b)+;6GkI_})*#wEOMB+C#V)Z)q<OiwQAbHrt-zhcK4=EqH>qWAhG~eYc#WW%hUs9YMx89`+@q6F)3AAl_PkRM)A+g5PoQYI%^Hq$xzp$9g10JL4PQo;+uPEr'
        'om5g1yn4H?K8D4R(=}7eS-SY>%;wEv+*Q22%dO5eLt>-aG`2OR)k#<9V>OpXYu2HnUekDOL{oZA(t8aUhAnl$Wu3Yo+nn)qIoC)!YOcnUop@Z<=%4}(Q8Wxh'
        '+gm>bsiYZ3>joR>;xYKv7Y(%<$2#@=pdXJzqNR}~JfSVCJeg=7I%_87a#?ojp{z5B$-4B_#b`-6tEo!rha@BFip!@|H1TMR*Qv<p^rN9u=keq;HMGTB`}hX!'
        '!uefSj~be7Fgi#j^qN5E%1x(XqZ$%*=MW1SZq?hhNgR3&_8}zw%j+_0$V?yGnAyB+6tmpRr*xyu5_}in)hMc0E5oGc8{71qwolWD<TMHD2iG#g(mSx#c-FO&'
        'P3g3G8dNP027ZpVy)EreckR(tlZGfwN5$!CPxI8KHyWM1ny=GkT^2(*v!>5FKgT4EPE)$NNQN|d4H}f6p*?p-F0|SEEUwcC)(?+2NLLW5SxrBRDLOlHZ*+**'
        '>$*LfE>f$@JtuwZ^q=0h&(NCt!=>wU4x*OP)F!&tld#h-FPe<$oR_?hRwwPo*uF2tIaWXOLq@BMb+u$R&(ff~d8%d2`1H%QMIj|kLfw#iX*AV^PN%l;s;;)v'
        'Jef6Jvzie!hIH{4jjl^I9eK32b#e34{HBZ!78gaQ->56B;R#7gL6=ZL+e7SCJLIx;Dx_iTG&_uj`rO6NrKCmKGd1zi@>!Hs9#1N>wCYncWmS!?Tr>q$2RA9|'
        '>QWubw4qQKmRojsG^LKO(`e8Yp|0JnE`zep;*Xvg7gy8KBro2S{i=(N88QsjEO%`wF-vJE>YpxXs;)`0=3_;5tJAS2j(ry!oyGg2w&{EyAKQ-Q)%b1zb!;{I'
        '=xx>Dt!ZN`Y7kAFbtU7hPJcbw!NX#&gJ?Cf*;aks8fqz*M@KBx$GE>99j&+)MXj_;e@xIg)#(6GlVYROqG`HLM?;ehuNKn@MkgOJx=hxLky7t6HP%yV8%^>b'
        'yx#iVFaQ5<fAiPcw%`8a-@JbP$G`vAKmOA{{PBPN_t&p~WK87OuZ`O}{64Tg&*RajHp_3sv~Apojb^Os!rNBn#_LQOb)8xo6Qy&SZVW3OU6^^b6Sbuc8c%f6'
        'a&2QZBk<%p+v~zZJJs0qOs%~0z<is!-B}x1m9nl?OVrG|G&-cxYs%P>3X*k>AD-D2YhuuOOk<oTwyjeqk)VqwP7n6OKh?xr@!d9dxo;w=BWm6lb@8e>NN^gI'
        'scUUxI?bFq)@ffeC(X0Ow^1j1Q-&p!#zwVwD%~?RarcP+YJMjhS3zlZkklrw%fpvy5Y|i}>+IpwOEon5oQDSi)aV4Gi<GV-oj)|E(R5k!tS3EY+{|W|Go9;4'
        'n##@=<xqg0HSuQYhP6{K+CI}586F)a*7?Qjl25pAJ7=@eg?gdFYRD$&pyx=Mt3I}Q>ozT+_cqb94h(D3-L^Wr1~p;Sanl8!uI@Br)@7%S{gCLy5Ib(XTCT*#'
        '<k0A1)IC$Psw3)j8OOu!LSdcD{P1iiI$aSL&8>9ZsZ(0e++COFI{!p#JL6K+gfCL;n&_J5V$-y*ce^CH%k$N}t(~UT2rN1ss6aV4#;qScXb#-4t^q7-9E{nj'
        'teDgU(QBp|yoM#OrU~}8_ZK?)tMO&oB#QUG;<>!~VtxO~_;S1&EsMHlw;Z<PyxH&6t=?){xGv>g(X{-0G@I*{<D2zNGny?%d73BJD_uL5_oclWO7)7>;;QT}'
        '>aTRUGHkB3GaZv5gV}6c4ZXQL#^1lU`?vY%mp@tR{cg9VZa**>W;D;srOpEPzpqU4d^u$O`(BwZIaoCe8T}KTXb!pi@S7`LM~%0hwn@wNf*<chxZnEHkFGy6'
        'G<vNu?fUr5So=Qu;a~mm2S2*i?Xcyy%Bw5Q^7Vo{*4ym{u5Gm0{5h<>ox|^LyREBgUENk~w@S-M=ZW=~cB5Tek3T#NMETj(Sih=F+cK;p->vW4=gIQmv*rD;'
        '>|NL1Ys|W(i*eQk=wL0<B;kvL`pI}&@?ua_h=+AQyUN{=F}B0d99F&=a+W-)RV`=h!Mt1g^?@bU?(%Zl+s!Uj&9}N!2R4UeyO;dxdS14BhL7mr=BsMoanSn{'
        '&0WnV+E-Q0@EzrQ#@(;hMwT}^S^bHRUFP?rcjMV)r}JAlVEchy*A=Sajf?O6r1F`o#k#jY{_1|!)pR@UuZ3_}ds$X*XG6usq7066H9R1=lbPsz){QpCT3*~<'
        'dDjvbv*su27rF@3+t~D_aV`!^p7o#m-agf-=<RHEJJtRE-~R4*|M<VZ{{vl_e1EG}b;0qa&LhUqdb<1a&CULczux@ES9ckOJCeA}^Z9uCX0%TC$NTAFO;r5('
        'pXvYp1E3^k82'
    ),
    'solutions/I003/checked_primal_001.json.gz': (
        'c-m!ldpy(a|9?5oc_V5>+bsG>!g40t4C~}pDCE8!Z;OOYLPTbmj5Zx^${~kabZ|)BO`<OrQ!|x?%Hd`rrwL_B^1J5#{JzJ3UXR!Nd0l(&wd;Afwj&z?A#p~-'
        'rPiY<VP^s({7p^GOu}QLA~!LLx?fmyk>$j4BWVR+2hN7})kZo)%sPA_A$uZ>LzIS^J~Wv1YI^cSLLoXcdAFNOfA7${l-1F_j%%GeQoi>)u8lgTtaL}MFSqYl'
        '{}Gk4GNbnF+wIBDl<%WGj%%wshEsli?jQMSll<fK4^gIg{pVtD$<LYfpO~K?zpY+gUth4^U;Jz(er-{hkn}WpVId_s`P(<!{UbFcQJs^kUzgTaez231x0jUk'
        '_w)#tX1;%mO-lB6eAe^!e2whp8J)+P*)i$DCmeDOd2p)@-z#_3yt9!{_Wxvk!d7%hcha}>LcP#$j=eXoa7I@wdpYL$Qp;FEP5f^s>_@GN#I@Fc*v}s-p3IxP'
        '(6!Vs{%v(-;n{rW>r%XG2sUeb7fs#fs_f3Vq!_2JqLK5rLWa*L$a>!UP{LL>5^Xy1+IARb;<w7~e>L5C;am3g_1>o~DVu$hr+#yuS)cMBsV)7wzOSw)+|oB?'
        'Dj)~K)a#?C{<3v-`w@M)iX4lezk9hYI|nw2Ap7vx8$JLlvIs)VAGrmSNtl-^+Qqe#-6(6f5Pv#|sh3vAzR2zDFCoplll=?!-y-l)hF7^yjCZkqf9Fo|zqWww'
        'YIeMQEB)!ZrM$_{W=AzJM^9ScdT)v2uhGy=B|m=zhC(+{&fCy8*|ct_UEKExr%X&MmPsuPbt}W#enBgWZr{*I{108~0VpxEn2>t*(}8WEp|#$2N?Dg7;C}1r'
        'HNYX(5_F+gzf5YnlZU?Dr(K$<jnVWR{Ns0vU5&Lbrrjy)XKFU@6qiiga7Sf7xHbN>-S1}K!q4_W_Of{SY1r349in{KSErT?HjRHt(AfN@#0m-Cs38p+$*VPF'
        '#TuWEY)N{*WOY4(PE|gTU8hj71t$NdRESisaPD;4m301#Rb3K9)+ReQ)0^4*DIOv>)w{5L-@Y)xLc}hX#U=UhkSx?Km*czC!_jxLsoFlbPPxZCIz`CLi|xV7'
        'U!6_ts`z@9X$h73c3&<KvBxgYy6&l^f=qVA6=I#hQbATJ@``uetYwy5cGQ*lm4~9e=MG?r^KN6U=i`D-LiH}i*A4&5N&6~7=`G%%I>S`^nzEw-L<11Uakj6i'
        '=SSV?`Ta}nHO;Ha(57V(1~>b@sYj+BfEt{ib3-GJ9|{oX?B3;qg}$d?A#o{^nEJz8haAw|1cUTF)nR=O8y+csn<djc=CX?ui`ib}Ue`CIAa{DG=u};HR8c(B'
        '8*RG)b_e@I^)?y}wZ5nFn~{dYY4Pk#eKWfJ%upJb^FnC0@IzD24OI(qwvfcOei&CWI`(S#LPoYzq8M(XIyVHsdvPW2##WX^du>S%t?$K_ydJam6_ZW57qO-a'
        'QZs{BOzZd#S<-fM#WK`Kq66rGFfnS&y|}$p-24s1c2U*=<FQs>F$y7KoimP5Y->m9-HX{f)@mz8>7n~_o$bfJF2+Q(fh`8x@5QFXbbi0^W5sdt?wZ_X$Ns^S'
        'Vyn0xjfCr;Zrc6y)8GB2TQ{YKCHs9M*Rh{F|5XA8&oq=y{PFV2$cM{%yWUY=9(#4^{RKBVjtC<ohU|8ra8Kg))2L_Xlj!NI_fg-VN+lB)jMeKA&2~Gexbtyx'
        'qo1dSTvbK`9yiO5B5n`C2ed?wAIiOE#?~UY?Z3a;<bpFMPVy1k&}Ll-?TT0uROQVROjgFz8}?UD?J7lPWvFZCo!Zs3Row#Fjm*l-n_$XA!-iiLy2nh~ZM{0M'
        '5K+Zyua*y&nOCfWJ=tCA@^=mO#>^w?J-MB65AOC-72l<Afyg;;%U`~PHJ#IB1-w5^qel2XfGLR+(G4)AiDnnme6jW@BEiE_s*TeRfoS-*w?s!N=ftnj=Xck;'
        'Scf!?bROB4zhe73U~Gn#mQ|~vYS7|lP5%cVNB|XsmfYg1nSx&pxAPK(f0qgp^>20P$q}nq=d2XNXXCX6kl}KtoL3HV0?1%6zT4v7%lcd6Zp#A?%kawtWm?*S'
        '?fEMPsR3g*3Dm48b;SoGH)(BawujvCtxv78WS54~+PuUo@uu^8##)~~uG<Sy%Z{%zEY?~;Oq`^(cP9C_o3yoZ9@FJDMo@Z(ld|KX3wzp1YaSmSHvk{JdCGMD'
        'jDYs4E=x{hqyYO@?Mh4ciZbHnoS6TkzIyq8l!E1Huo70w-}Im>xt70D@5A>YeIF1cenrSG?i+O4J|K)%V<Cp`X1doIj_C#A^s*A^vW-M9oGE?9h%N{7mt8=N'
        '-9;b>Nt!Y=daaaB`y-4eRBfzTaST^;%nPda;3HV&BwdrC<=5t2gf4lhL*qbE+p+ZVaYl3%J4Nj^cmd%kMD+kT<7ozB^+Zx9?948fw5<j=a^fx~bvCr+KilvY'
        '3{_In00<uamoC5^mO4dayDPBY{b2G2EiQ=s6>V0)7+@V;^cHATvn8BE&8medgEecgwmER@v<xk)HZYi-U8|u6sI>=NF92#e5^A9Uzye@15&-QNUY;n52D(^n'
        '_ymZLx@9Pni32a;Lnz(?ACins$jcKXDVvtDRlcH)G`Dov?!StLr08=4C67oPsc1nMJ%5CT-IY&BO^8yLpJ+aS&KDb$1`OZiQ0G<*S|ws|8YFwu(h{Oz(1~Ve'
        'Y`$3Quk=KJZ%+GK-*sPFT38fJwX)gSI)7PfG~oS7380~t;J9~~mgYBh_lPx7;BzzDbm7bw+Lz2D;5YE0l!IVOIh)wdxKO4?ToP!zljeAc+Xb~n@bP_1k1({t'
        '(3W!<Ob=c^_(_+(y@zAnEc_FhR3>T+%j?&Z!hwPUh3d|BE!qQ-h50K5;p8vElr1+KL*&i;m89A-F3N63PMl87LC&X;$3`Ptv}kGFn-8_M%BAiEdOdx>p8m~O'
        'T`f#wl%BaoFE5@wzv8Q|D%SNsREFd9t2-d)kXiCDe>)6!=TQ<ku;0f{lVlo0I{W!Dlxp#RD-cOhrW8mX-&wSrlViSo-p`bpipjAyU9ga91zwib@YmNOB;|Mm'
        '%2xD(TA%hq<d%NZ2PVw{W{L%7>aPc8DvGb$oL>~r9{KRbcJ%)cPyWUBq@f-sF)bQ8uTlmK>8^oqM*v@evAQMY+3>3E>|w;?Iq~}fY~<JB|0-~tq{Brn{reFc'
        'DIO*$iae4H0|VaQl%a-2sVh`AAJ|1-2E?y6I~xOvTLXqqZg8#!IJXDDa{6jAcoLJ~?@`;&iZG+mI}!ze@xBkVG@mF9)zIc6*7UEIuMs%X2SS=m(HRYuiRPSQ'
        '=5k$@{F0u1`dZR+v8-BgTk^QNe`aUh4iEp#$+{ge8}-UYZP=*2l3G%`&M(6`_ZvTJj~TeEUFXPiB5JB5)n`)=(`6G8TgqDXh|h=89GHr*Ks633;*$dfX*8P}'
        'KvzmcXrtQo=otfb@>bc2kBMlfzfv7ojMd;d2bl6Z$TGov_IF5D$iNI#z3bIh6apT%XPICsYHBU!rpMPCQjkHj&$VHuimgzKWlT9kQY#q2buW+hR&}UWd$4q0'
        '-$LQmc>i+BZ2E$!RxT2~>8Ucu|CO<J*vM&e1KRQVjm{FH&<foq7+@-R1Uv0IoTE|=wXm!J08|M8CWmu$yG$+45!wX<FcpvB$x!l%U{`Yq3bi;V15lQ-$G-tn'
        '3stm}z#6K2REPzilWqh+AN`^kRM|sV5S+nJo+2^fmOuV1!G(VM@<*~kL8;LHJN)+ye##W-I^1?sWl31*Cz<@@j)Fk_fbRvN8QmABNH^g7Wh#G}z+KFT(5lHO'
        '^~#Q{!};1<@knvja=PcBYwMSEPw*TR814tjs3s$|D?8Fp0YI#X3r1>-w>{d6cA^McSd2vGdn;;S_#hGN(uY@e<b=?*t*FTGL2fz#wpMm@Yq74^!@%$tZ+UdK'
        'D?@A#39J#5f^VkM6gOQc2DA!hk`^Xu;bziQeqQx0=^%daLEeIc&WYp0N4D|OHo+jY<`Pq=!cie41TV0bDrL`WyCSxTUFAVtu57~^iF(`_SmU<ee6j*6njfmS'
        'Ld|l=-N;dzS$^DNG8(YDJ<D$}vx7k}Au#k|$}k~O#))IC-o?%)qp8S0;I7DRzt3ZwO*xEmZxr4I2@iGQ+T6SWqwo#l-YL^<F2l@6{-j>@aOEl!ZDKQc7q5C`'
        'aseKDiFYx-w}Yz;v5C#)U1apicQHEbAyAdnS5{(_dT2+6dp=y}SYXuWGxX;da^HWVr&rhOZ+#H99Z+ip6fg)B5EDH48#xXT&I5$AM<}+o;0R|WM~K)~*^wHM'
        'uPskS_MBvZPDh?fE-}H#Q3AuaN5D1*gAFcpn=@^afn0f#**Z36+h|`%+D@KiOg`^oVXs^_K%1Vx@NOj*7z1gfN;FD+q9grqzRp&BV5A?>dGO@lc%zVhHdE0<'
        'h&Mi*qtt3@VS;WKu$e$@V?d=s7gNzM$lM&iff_(BrJ5We1OCyolw*W0V0fJ_<{7Z#aE?wZ+wq#2B?TE?sCKfVLJ`Q?4GbaIP0NqT*D>T2whvk(Cj_{C8bNMF'
        '1Po}8?$e;S6**&&pB@GRlpm~pB<Zx&AIto2%5r!*1Pxf1W<f3ZSOY>126`#+maViz1SAjz9dKfL71==YWm!OeBow@?qhN4%jd-@3U>eeIt<eg#;uB0cIT)5Q'
        'S$G)SX4V?70fgTtiY!bIq3e*4aPb+Tu}t~mZya@r^-V4C{4kGjgYiP!%1}JNI%cD-lC)Pg+B>26SJe&S1~NsK_d@YJn=}2^$d6wVEE>$9Z#L<m0>dM?wCZ}~'
        'mdcJ?PrA0<F=Sj7Ki8Y{G({6wY8F_kUSgKqkbG@BtL!FiJL*5^KXe0BJ`d1KmjK#j02qvFFOY79VpPZ5&gG=-K?Nv-jDXlonp@y`jpGJ|3jdlshQYt6E{`y%'
        'D71YU3flGv15TlBHyAEV7-2vwwCxGScT7p2nF!LWSl@$g<FT0v7$JTakD*iz#h6q80GfRnei_A)bjo1KoX61VGQ~uSG{vFyFh*jrtraCOXpsASZCTLBQd$~w'
        'G2vzFw3_aXlo9S1oQ)jE|HYWWnT(qheno5z>iAmceDDra*-S{i+G{Xm46%8fPsVjrH$-ZM6xz;)g0^>~6@}us)k~3D6@?%4R{WuqY3@x~_@vE}L5njlEn1IA'
        '%O}g4BSZaC-RbZX2+cT54c3Um*bU2Wf}cQX1$A8GrstD)Qo#;DKKulw7HSS$?buka-pU@KHK;c-_XrQlI0@L2M6bb{6LRh{8LQXHnpE<Lc@5r#$4K|fhiC6W'
        '>6U|^t^d^jNB!;`rQyAi4bfUpfAb@a8pk)Y`E5R*lgUNt4S%nV*(#A*SD(jf@u}i$#|L44pU*G2c0+2nihZo_nnCddClrY70+8-B5ce#_qrt950H|N7T1Y(j'
        '1_t8a)%4%-4~#X?cme{K?gC2g$C`?IR%=uJBxVQfZ^!{Ikpoxd&S?aE4CKI|P+-AS@(_k(6Fc+4h6RQVCZadKvJk#F-eK#+S5BY=7r{x>=)&00!s;v0eFfx7'
        'w>BRVx4>3`RD>kG2MaF$EJRoS(&m#*W-dR5LNtVU^kIflsi~Ps1-^LDTdCd@V=|79Z1a)$KN8$hY?g|L(8cm_&dr<8*X+;hYX^a(Cl)`k%==&2FHQ>?lzzL0'
        '*rr}3l5b_-B|CC~Hy!V>@{GVO#_lP^cz~LZ>5XiAN8%OODw0afNP6YbEiV%*C4(&&P{73RNG~K4m;8%V`LTNSunp!&?y9m)FKKi(0D->)RbUBKL-6Bl=~AeT'
        'h+r&g>L{Y8v&n{(1+sAK2axbNc9I*%P4bNzAbLdOp)Bz;J1U4TxAC#!+akQNNX-IN0;3741QVK!w{g6=>9g=S<krv*yb0QU2xvlkLlYqQ^nu|ONlyH*@@PxW'
        'M$4=IpY6XlBrw{tqPoj&Tv$(w^79#eicymyxFUEAU6v{4Tu2*l0H$ab><TQWTh07cDB8FQfZ=n&%_?68C?DJ{>JCDH^hyoj){xa?Ku|$JvSLknInu4BR;nOs'
        't)ak(PYgl&7fP;&2hJ709|kgl;7AR>>Vq_rjPXvuV8%=v7pmCY=C{53r^QKH=-Kz6HQPWb-;E2K^W{gAkg!V04FE2GaM??O6sZZQ^v>6|qQLs6QWN#Jg#u>t'
        ';Z}Kpp@U$;&_PIsePjK`tq;kNxs#|5q#3VAa2j8^j?@Y2e5^dh9?4odj?|5FXz?Out}N_vvL`U3;2$dPDJ#I7TYfi0S#Fu!^WHN=UXFD;_j$ry>Ydp-#1}!U'
        'b(Gi9YpH7Ww{trZ?%I0&8pn!yeXHz@zXdsG$L`>L%BxuGwok+gp+2ucaSGC|54+rCHe$pP?w9}jKHk1<g*dK%Z?A#6dIk}N3ZtV@c^O2?x+y^s))-|pVnjfz'
        'u<(R8zC@(HQ4gNzS)9(SvR6VLNUMP6U3OTi!n+*Y;z8$LFu~gAXa?to(dkb#)L)m1XoR!GFW<E+jNY_Qd;aNaQT2kI>3)`Ni`3Gsaf7&I-qE1EMk>sn+`?|_'
        ')3QqoJX5c)9nQ~<roDd6QuQLag26s<UAG~0Hy=$nhbDZqVZyFWVh?&2OaJR=f@&n<4NeZ9C)b4~?q9UO%Y?;FVqFA9((t2ksv(3S8y4(Cyc>aIS*)SZ_{+`2'
        'yHMy*oZC4D%$x;{H4LfjH96Vhb>+^npL*GsLV`D!PMwXzhuaPnL2tUn8Oq%59a8A3R_Ra3*49*5WZvZakMf@fY=bLxxyPA=I1M#2RbwYz>;*+S-`JN!FWhCS'
        'c}==tJ&SZ;M`I&tgtv__b+5^ZW#sfAmwv|13KjH$9}k6jknHL7YK&e8M*vqd51MAk!y8BBSC1o6W&C(1^ksw)hvyY7)CIkG!Gy(-u*@eBBXDN9Nq2-a#Z$L='
        '>A0rXRG`Hj^F^fV+bO%Kx3`RhdQ{Jw&z7|I7`<Qi(&_is4n~&;4j8t<`d<!5X|@F}G6=SZi&^x{kiS5gv(sm(T_K^RD9>JfJB~z7@QDP@AUvI(Z&%Jv85{x~'
        '-L9O;Ty=O5r72Z5ZHy+o^&!&lG%%rFBqZwkfD01!JAEI4@bMiKc8wI=>8%q6$$FttCb+NDb8%Pf%QHBjJ5=Bfs$fn;L&P@OA&EmGH{!9!O&VpMMX#2Q@AQH%'
        'Ln}o7$R7TwZ92N|>h6=yRyfVQW2rqNxng<6x|><Mi_M@=z%xE#5-trpnh4081I#~~{QD>Qmzp31O6z?GmT-2)2Flt(kVBPyFXYmvV^I2cda@YAQ#u;3`l3k!'
        '-V@M%Gy(99G=~Az!2j$kx9h<iyx$pDOuFiOdEUNf*CV~h5?r`!UoJR5SWLR^d-=nXvd0XofA2Hrv`gqnn>4}s<aE2OR{{llC7i<~oZAA<7fj<KIZkoKfc&1u'
        'L_j{k@c;+Xiv-eZY)paZe?#bt!{VYeQK*wWNlfU6^Al;{n3r$_UJ+QD;3qL*WYT^*osHRn<_s37sRxO80ne{qL!u`5V4w#J`=gE?eSKl1fW-7Io#tVPdvq6;'
        'j;q`;|J;Lkbe7w5@=?``I>#%52WE~eQm(J<<m7!tzp>62`O4+{St>CkgExU99>JbhRKU&rb&*HFh6oF?E)H~HG!)DdLXr9gJ;pT7ctJWd-@bvJI%rkw!=-cn'
        '@}bk`>>4EGB2mEWF2L)IDtjICpv4F}y{iF<H0sHq0pL)_d!iFq1!q~k2*!P*fQ@=vX5>(F#Os_l0H-8}dQft{$DcTWqdqp5AXk0u+%xxLv+$3#OcKeQ@jW-9'
        '%HFQ6ba9rL`633Pw<AICc8c^uT@Fcg-07puh6V`0>qy{r8ZbW?vNmA?>tg(<JC#x8U}#R+k@EStB$Begh=%56i$DlnF({NlPZk)_P#plX+nhpBD5GEK#}0i|'
        'I1t`wk36vF4?}eI$3+_YkzX;h;`&P<UP=P~y6^dJ4D#TfM}{)hUw6+o!gJV_IgKopYm+Y4p2a#-?g@bKV;=_Tovy{16sxgP(I7YTNsK;Xnx6w`osrP`HF}*L'
        'W&cl$04$z|!WzeX)KEd9d-8CzxV|)oWTOj5vO30B1g!g{((>(gdz)ntCHtwyZ$lx?&PA8L{D+*^6#2-VH|@TjZ|{eDfMoZ%ldFCn#JxzThl=*fRA}}}KmEgR'
        'r*~J#wy#+c;3Y8C7}8Ea`8|R?r|23z^9)GD%d0bohK<JC2Yu4P_uPfTVo6B-Y5v&HK*knuT*e`UkAU<Du#@#ve)X+n-3cV93K-TB<ia~96aYZiAk=C5(1am{'
        '1Jh<FKW&ns3L-DZYmHa!_pL&>etnIXwYhUy%ZPjQ!b5i)bGkfTF;7r4P22v~RY{Xm^(^S2d#piw)jT)jNen`Fnx7h9WhcKFc*6cP0zrA+ASV^1)1ytK0|@{s'
        'Q^Cz5k1t!?K8RJ$%VKhO_T1od*E9owkAlD_P^c#hfaMp!?h@Mb?F~^ui-nR8qkuA>=ha(20NMov+xk@@h;K(Fqp59`jK+4y<xaP!D^fgnn0PYFzekr+5wWL2'
        'Pcq9@o8JC~a9PvrO%KPwUDjMI|C8^JjVv`F0PNYxMiz5*xBIXW8ZDYUF((P>Ih@P?FQY$Mlv5Jld`P1Yv@|$KjPl<K5M_fb9<>;e%HaC7Xh|?xFm*(0o|%gj'
        '9GUP_G{3&0wyv~k)B3vfrnmfuHlGbPZ~A|%c$c~'
    ),
    'solutions/I003/large_3.json': (
        'c-rlqO>Z1amY(+m%zqHHzV~*Xb0Q)m?X?%ZXt;q{wk`_!5h+zSRmCnAH6k0mu*dLb48wpIHeh2g9|qbh8{Qe1#rzrf*T3+oB8#M0`P8r}>XMWsG+I{~m6Z`E'
        '-Z$bz=2MZs`tv_~@#5vlx?P{1y!;n0UjFOj_55vn^zxhS@n!e((y!<5%IsZxbXxoaQNOdMsj^-E2^SxHyBx}qe`qyt7wgUUELZc_^F@0!`^jJY<i|gqo%Chl'
        'h0ED`Rm$a;pY+S)%~!tsSMS??{bF3MUaa4g7xTsOssC%fn6Jx=VSch+&AZd}e7X3SFWMI;?c3v{GQ8M)&5QZTi{;|z%+G4qS0y*kxV+Hu@@U?l`IUaP`KKRP'
        '$n`(`pYJ#Sl<%r<u8*i6u@8=zANjWW;855<6!#CM{X_Nsp}c>n**_%J#4*{ctL#@_Ch9K}4UmZz$V3xlq75?92$^VwPP9VzTcJAfv598rt{E4He*Mj^mv#1G'
        'KcDSg<81#DXZu$;+mF-PewfboqjXl^7S>tbtHOSO&L+C~Y}?JZk4;p6+tD9hVWOYUw*7qTV`;Cp6TN&k(aUGsUcMFCi8gFI`PQL{CQNklnNGApCptkVdO;^z'
        'p&3P^_Y{pioMvtvnuz$PP>t-X#`Z;X`^<?Z{7JI8-7%ya`}Df8ec8xeRbzKijqQm>p1Wx7IMh6}Y9<C7+t<vu4?Nh&LytA#nM_dju%fwr?1xf~Jc?@Up;Z%~'
        'fNJb6gUt^h8@Zcm?9)$BKfqvPAETPIubSH@Pfk&vRyA@L(LBSU#-2=8Blj1L-C9AN???W8Pc-NI6+Yju@A-ap&-Y_~zF*t(O=b0iBl|8rpBQV-Cv<Z@p_}sw'
        '-JDP8=6rt*b-tC&hn1U9&H03C&bO+$721hL=u{W%_kr5}p|DrC3C)~O%unYNqB+-zHfXaihKV-VL>p|PBW$80ETC5PX=>H>v}%td)!WDR28TaQtKUAXSan~l'
        '_Uy!ZXRX?uw0ipzpI)r;RKz+luG-^h_4cueR*+itlZ(}Uh=Dcii&dWDxcY>0fZHE?#DR56tGAE+KtrqUtJNM_tZ`qg_5=pjeYNV-$pZANSno8n>O+e)-7{sC'
        'FE?Yo>&R-KT&wmtQq{*=U)6U>1D?XjYG2cUC!^NedibG6)_l)2K)&3ZwR(2ztIs40Xzrp_c|Pl_FKS%XyN#>%ncQUEcKR)`>f_%GxOM0e*H_Q)W`I7Gf%Oxp'
        'Rqmoz{d()_t6HCeTE9NQdNxn6rn1&2lM4JWYPILW20S}7z@E%~R{dPk)^I1W?k}?J3rPf~hE{vhiNL3S-a2*fYD%sT{tQc=%|oomlB+)DhgkMxo?%U?^}%mn'
        'NqV9%%f4LYONUwXNk4ME<KSu^rPgQj80(4O6R<B`t@cA?0{JU@^$=ox(ush5CV+t4=|R?0cs4MlR{4^|ddJ&W_W9my)#|z2Y<=QGt2~ZcALqv{cf?s9JP%O0'
        'A0zN3-@f_^U+E*=zfyg;`&asdCjw7sY}Kct)~9o`^%G<QPxL{Sd<9z{aBS5_Nd!KDTEk~X3qB#W>KFd|mQSG8C;B8yKDk^!i{H6Ep&t$Cr++k{=}F$dlF#Ai'
        'SdRn=e7-*&)cQ_Y>pt811+#+s^@hMBr2+X%09xcTO<L_y9t=F<4T0uK!h%ox_SN$PT0RpF+p4EIw(2wcMb_7+u0MoW<?G$6=fYv@Qzlz~7`5tiNn0OjktLtS'
        '&R3twHf?54Q>_zut38#C1mtVh`bc68&-sqP7f)Y(#L#NbP^|ImHUiHjYkfMb;G?NEJr@jHpZ0SseagSgew^)EA4sj6zb+*E@?BZY$9dmwU)Xp3j=uR~D96SB'
        'Z?T?Ty@qh&1%$Q}{`I>G%WAb;`A6&Tq>4dni*>4`s<eD7arg1#_T;1t{;Boqv|O2Ixo8*bc|Sk)>b#q;&$h2JT$C3>>E|b2!57D6_2SL^WW8LSy;v-V^73X&'
        '+N1e!yB(9)>6e?A6|T!{T&`xlf6Xx4zCrQU$JXWjto-tH?q6IMeVHAvmhZOTHMU15SDz~HkG<jB<JYF&zKXFsDw~%&N|1Ej7f16&X*c1qI$t0C<!L*tyzc!b'
        'xw$_4x-817J^JwA$#V0pw+Ej7P3eE}=(QM@Z`=7|wyn&jT(jwQ)E6h~l^3sP>$BtHfj?cWPwrUZi!c808*jDaR#n!^Bd@jh+vdB<x7C&OyaMHQS<UbRZ`=2?'
        'ck|`ZPD|HbdO5c9BUj6|eHRV55tVJ}>1td1pMAeOc)B<_Jw9HpE+le&{B2pkS#A!!T$PO=PuH6-zKYSwtX&MVi)NqPl=;pJ7w-hU5x<x3f3}cs-pltNq@|Zf'
        '_4^OTn9HN~{fA@4<>4@WI8Gl<(}(Nn!+H8}GksVpI4+azk?Cd%v{Rs=0xcD2sz6%>8Y|FRh1TkHYgOUn&|IBruFm9}vx)ED9#=ZSr~oe!sUT57y)WeL@eGx1'
        'uyqxd2$o>eFT^x)ec|v%Iwe6HClz&3lCh+rUc~la2y3bUo3GgQEHA~*SL}Vo2<UVK6lAO<W4)B|#0h~;h*XfMpr!(BMT5<&utcx~+kT;AnJ5Sl6~WdEHeay)'
        '!rh1wP>g_L-(vtk$%;x=RI=`rJXL`j;tV=A(6L?Wc;fhEPa4VCNXAAoHj=TCjE!V$C}Tqz8_L*dI5r%P4Rvg&V?!Mq>ey&Nww;Wp3NQeQ0RR~r%Gh=?o=}Wp'
        '02BiNIu4-YK;v<sv?7p_11UL>k^`g_0n&<aspE;`Ame~C4k+WWlksE;wq3CCf~^M~2h?%c>3AY!(>e~Q<A6F2sN;Y-4m%xBRR9B^7y!_51RY1xaU>l_(s3jm'
        'N78Y;)bT{6uoVrQ078x^<cLC!DCD>kvP=|U<0Vm@YdnQ}v7r*h2q;ECF#?JaQ0)Hc0Xb4y5mCnxb(}7BJXJ86SR~SMA{{5vaUvZj&~dudvFsmj;PV$Uo@zBV'
        '8&sT7#R-SwgfdPz94FLqLLDbcD-y~$QFfeA#R*lMP{j$e<Fu3UL~kkvU{c2B3&3-sf(aRKj~ks3s31~7qJo+Vw$0G};|(^i!V+xxq>?X6u<?SepSoXhQIMc9'
        'g3TB1#%ABJ7u|>fQ0{u_do?Nu&=$qcSL}Vo_Opz&A-Q7v4cl)h07C)Tv;dSGrr<CohbcKs$ze(kQ*xMII&7j+4IBr9DH=@CV2TD)G??xTHd!(;P+k;Z^TA=d'
        'bJ%1*VhEJ`o;v@+VmeU}=nQPXV)rWsKrsMH5-@DPVfzgwaAC2jf@uX9Im|8{HdSC$fY*prkf@-hf;^>41B)42%+O+n7BjS%p~Z~mFxxq7ssLLL4l{I^p~DOv'
        'W;=&XmS6;?J!U(P=|ll`zhVRwBcLP!tEd3mZ!CUnKUgeWT1@tjPYz>&3>L^>feaSNV1W!4U=9nEB?fd@K!*i%SU`sbbXXvVg`LADPr>$s#R6I^pv3}OEYKtt'
        '&|zWcu*nh>fMN&~L!cOfX^(}S$8@4V=nRyAVF18l@zP?pe_ZJVqXN7{q=G~RH5Fv2Z8H_bh!%@zv4|FnXt9VEi<l=yT8TxpSVW6Ov{*!oMYLEXi$%0pM2khV'
        'SVW6Ov{*!oMY33=X)Nw6Hqisd>c;?p#S$fo38t}hX))P9j#r3Okf@-hf(&(P;5axep~Dh7ETO{^IxL~X63$`?EtYl`n`&r--H0Jj?t1F`>6;x14VKVg2@RIe'
        'U<nPDb_UZ4y<z|i17N5DLk)n%YDg4on#F3G#cJ|cO&+VsV>NlK29MR?u^K&AqsMCWSdAX5(PK3wiZxoSMvK)ri`D3{8a-B{$7=FeO&+V!V>NoLMvv9#u^K&A'
        '?>siC*a|8=J&V<7u^KH_qs1~LikU2yVHV5euuKli<giQ*%iyp~Yq5+L%V@ET7RzX{j26pevAna`)EU@(a9Bo%Wpr3Zhh@Cmkug!sbhjg;#WGqfqs1~>EK{DC'
        '$zhosmeFAu9hT8y4LGd1beQZPH~J#HLZpI31vM39sBD9+tFT0-1m2**8Z=mg25ZP*4bEW=I;=s5HR!Mg9oC@38k)lzx?|tq9M<d%HuYT?0L1_(24LD>4W@|='
        'ril$YtU-r0=rE}+Ev6F%)6X6&eDGZ1ljjN_Jy-bbxx$Cf)uq!WOB!koJ%6tF0d&Prpeud^UGX#M3LipOXt`|>M?yFh;JR(saxj#Gp{NMuSil46il0bV{7Aau'
        'XVMivl&<ipbVW1VwuB>LEDPgMkO_rMxPw2Y3JkxCuM)8&VM&c8lhd6r19AWYIY5CNz(5XgAO}DYCP9QvcmM`DK!XUI@Bk2UfCynEMA(E(g&e>_4sam{z>ouE'
        '2%{l_COp7~9DqX(&>@V62=XC9fQTR=B8Z3xG9rSIh#(~*goy}oBEq1EFexI8iU_kJ!mx-iEh31E2=gMsz=$w0B8-d(Gb5t7$P>gyL@^5$r8HES91%uGgxL{6'
        'ctjLU$n=OXJ|fB{WP(HxArT`JB10kwkqA;Gf*6S)M<PZv<c=hnY-Ys~;1G}rnI;j&Nd$QkF@z$SC=sJ41;R*)FjFE7m5AXy$W)0KTM)q#VX{OREfHo*1mO}f'
        'W+a&}5e7_z2@_$&L;`v+z<n3lVJ0?Fz*mV_lCY%4l1vq7xS16faR|tR%$o=UClYuf3`BJaGbh5(i7<5{jGYK`CxYOKFnJ<@Zg)yR6Eb=t%$^9tClc_ff&_LU'
        '5-7q5iZFvB450{7D1sP@AcrCdq6m^Gf+&h0iy{Q0NJJMhk0K1D2oov7NQy9%B3Dp~PL(7q;XsfHnM)A{Q-sMBK{Q1o{!D<`6k#|;m`)MKQ-t{xK|n<!n-Ccl'
        'VMs-oQW3^f1UVH+=)#09L|8?TRuRNi1bG!9U`2MsicGb$;t+5Qgo7X)1vwDzNHvF<khv8}Y(hp?gxM8gctx)06`d;KP$-8&SrW>cP!5K2Fu;Y3u}H$H@QP!Z'
        'Ea6a)35jG8L|Ft`7D1RrkY*9YSp<0&A)rNSoC%p}5r$fXsTN_ZMVM<51Y3m37P&%OCQr(I630S07Rs>z6V_}(CR~IO7h%Rl7;+J&T%<-5BIY7BdXPaEVbVny'
        'b&*Ua%ye5OqX!Xp5#(J2ffqsIMF@EjWL|`!7h&o}7<&=sUWCCHLGnd1d+-W=nJmeC630S07Rs?u6a-|WnJt*{)+i$|!VHWs1S6SXPRTqCX1*`OD2y-*BMid`'
        '(J<1G2a$&n1Y!h<7(paPkcp87AJrokBUfCEOqB?qq+G;dkOR?<6jk9sfCm|m5$0or0U2RJMjC!Tfsl+ecw467X^=S?VNgbxlo3Q_q`_&BSs7tiMwpfn#$~j^'
        'ACVI;qsYrB@-m9Nj3O_i$jfL&za_88gUY;&GB2ad%P8|Q%DjvsFQd%M=oK#`Qze;C;#erhLJ#PHV=+AwD&jKAxQsF`qm0Wa<1$*|%~3^OMk`82m2nwmTt*p}'
        'QGtn21)fi+!1D=3T1JtUQKV%QX&EJ2Mv<0Lre&0A8D&~VnU+zeWmI@u2gYTTaT#S?Mj4k;#$}Xo8AV)1aSIg{%tn=Q8D(5X8JAJUWmG5~Ro+TP1x?7fj502x'
        '2X<3YGNICK8RZRCcDRgA6hu5FVM&c88A}>&XT?RrMH~g;Fvx*$M~b&_BraSy6<6U<2**M>7Rs>z6DpdJcUe(-NT>(4Svj!J%7Kkml;^<%d#xPUY~{diD~!u1'
        '<1&i4j1n%Rh|4JAGK#p2A}*td%P8%;qO|dfGA^Tx%P8YA%D9X&E~ALcsIdo`mr>q=MH!e;24<9j8AV`54Nb_rj3O_i%*!bAGRnM+8oLm;V^QX1lzACtUPhUh'
        '(LggH;WCQ5vMBO0ioA>>FQdrIDDg6iyo@q0qs+@F^D@f3j505yxI>Hb7A?xWj9&3FI#t54P>zLiEWm?|%P8;EqP$g$GBBeI%qRmhircklKobTwA@efIyo@q0'
        'qr}T7@-m9Nj3O_i$jd15GK##6Mw$tcmr>?rlzACtUPiBYnaPp^(T)`E=_mEdxQsF`qm0Wa<1)&)j7GjMgS?C~FQd%MDDyJPyo@q0qmie=NV_I!#5G~0C-us>'
        'j502xi9AT#x+uajim;3#ETag^D8e$D$bz)Ji!v;u49h6PGRm-wGAyIK$&2zXFUq)#GA^Tx%P8YA%D9Z;W-rRPj9%d~lO-Gr<ya`kLOB+S!hne|5wfPd>5DQg'
        'qfE<ajVr<$eoLr3T4w4DzDmTBge5hWOedqX{fjayqs+=Evogx8j4~^uHG8loY*cw07-d*S8J1CoWt3qV#l2t@H-k}TWt3SNWmZO+l~HD8w8mSb$jWHVxhTUj'
        '%CL+wETgnBjN;BPinNR(Eu%=wDAF>Dw2Trhqe#mr(=y7mj9$?)GF8G+kOR?<RCD1t2nPZdgbd3l!!pXSj3O+f2+Jt$7Nfjfj4~{v49h6PGMYIPWm-m=mQki<'
        'lxZ1dT1Fe32x<2iZRjZ>(lUy)j3O<gNXsbFGK#c}@-8yUxQsF`qm0Wa<1&i4j5fF;<jrK1aT#S?Mj4k;#$~i2Y*ZUgMtM^i#a(5TaT#S?Mj4k;#AOt58D(5X'
        '8JAJUWt4Flt6(Oy3U`D@T*eTWF~nsIaT!Bg#wz$ZuhH%@#<YwvEn`f}7}GMww2UDwV@%6fMaY^lEn`f}7}GMww2Uz=V-+E5R^c}BOv@P4GRCxwF)d@bxr`w!'
        'W4yVHF)d?E%NWx#Mzo9(En~R3j3F*#h|3t_GKRQ}5iVnh%NXM_#<+|zE@O<#7~?X=xQq$Dq=9J}V_L?TmNBMfjA<DYng|VP8Dm<;n3gf7WsGSVV_L>=a~Z?U'
        'WsEnMF{WjVX&GZ$#)y_Nq-6|g8N<zG3~?DlT*eTWG1^?lXmc53SjHHZF@|M~VHsms#;#x)nJVEp2nT{p$h3?xEn`f}7}7GP{Js?4T*i=>G3I5Ac^P9~#&B~P'
        '!_8%kX&GZ$#+a6|1Ft7CG9ka8h+j~|Zz$qd6!ANX_$5U~YeK{K6dia`k<regcHm7#2VPZl;9W)hvLd4mp6tNuiVnQ5=)en$4!p7Gz$=RkC&B~oEMi*5j8=qp'
        ';Jrl$UR-qG%|-m`B7S$#ftME@cze--*B3D?V+6}sKo24<V@S&w(lUm$j3F&!M9Ub`GImAFOqK|r#6b{_f*go;q?!xIVfyzI#(T>c!!pLOj4>=@fmeh~%NWx#'
        'hP%ty6)ZC;O4fvOEWm@v${4dU#;lAnD`U*cScL6HEy5#0LsZ5Pl`%wR3{e?FRK{p)8ADXY7?m+bWsFf7<E>?kSsCN^9T~zh#;}YrEMpAI7{fBgu#7P*V+hMw'
        'q#rREvogl4j4>-?%*q(<Eo1ohBa3W8-dn~PmNAB9j9?ifSjG^RF@$9dVHrbM#t@dVgt=&<Tcb?N7}GMww2Uz=V@%5!(=x`ij3xU0gyBn(j9D3DR>qi>F=S<o'
        'SsCN4WsG4NV_3!*mNAB93}G2d#H$&<A<3AQF{Wkg16pQN^6PE+%YL~yS+CmpVm<4ZZ;y}4dcIuDR;LU9=&vrnVZJy%UC&P5v>KBierc&mRbRT%EcVv*V^cNF'
        '*jP7K&5)~6{XlN(vD7KH!AedtY8aw5wbfxLFLza2m-jcmwn&}(K9rzMEp2K;EivXOrRi!Nhc<O)Nm`3l&R(urQdfHI2R~jyj#poMvOIcMRyV#mwsjLUwQ(%j'
        '`nC?SS2NL3OJ!q>e!(Gioux{Krm6c;q|?w1oy4|i?ytUiRo>0ZU*7oU6zj3klKZ4dY-pRdZd2^rb{wURgNSxxF5}os$!)LASoO6u;-^^Ob;Yi}xnB<D`g<=U'
        '@5g`lfBx+se)A9i?;ro+_ka6uUcLImKmDga{M~=}{eS%5zy15adiCnJ|Km4*_|3oj-T(Z%ix0he)gB)&y(iz6#rkBnD(%sC$7kEf4mny#QLKw*xt25xZI`63'
        'VraB0{{LMwNbXyecC5V{Le3VN<UL%hx~k=$T%Xfn?z%dfFXsJaRr;~Su4<~Np~>|yc3qUQ8Dd?vgLz+%Z662klhRjh>H1_zhpOw_AxYJl>PJ>(d3q}}osC^c'
        'DaMfdx~pUAOX{Sm+D@b%q;9*$hLl}+Dou8ojg?Eqdt0M+eK&kueY~SqXWKqIxvY<jsR~VWZJX6&aAB4<RdI}M6`QV2C5NWuICfQS!#IxF9aq|}+bGL>_#^AH'
        'XxH<1W!4_eUoSQ)x~$YN)Lq|eZ0fP@JVcG==$f*=PMs?@C)E_Znq6Bpp^v@CO{!RFl~dadb^mddI$o8NvU=BUMyAUORkgOsJErZ%rf;jdc4ep7na3)$8no2K'
        '#nM=%xs55=(5XmnLiYdah9TUyLKjk=4eh$!^;cInLkMYzCHiPGcB%0J(Zt4Pl&tO0c@K55Zre2as58`!RJo4+S9E39_tvuy)^D%E;hGGwjCD~9T^==dqe~$)'
        '!BW<$xW_}xK3>`o!`RtSTtZc--GJKLn9@g7;<)YCH{;=BXgic5CS9yryJ%@Fe(e;-5<;KaY)w^s3{RuPvCrz`yNjo^ZH#vBcnsypmAg9IDYo};d%UxG`|F_!'
        'L#X<ce56Z5*ZOD@BoDpY+{4nRUR*Zr_*QaNB_9#wzSSs4rC+b+{d|3PbCelJpV4CU*}|J{UDc{prOW-;`!JWQ=y8g9@M*J3r5BH2H&m6GPgjix=l)SCi?Vus'
        'Hk&WrxtW)%v)Re=bk&#LU{hC3*R`f?Q^vl_K9%-OPPIoUR`t-t(EA`Wgj}-LNo$u=-Kq6n)8f&Sdq-((-_DQbSJjB2m9|lj&Db=R$vD(L&iSZkBGUKCt>u}8'
        'i#CW$C-^YruJS3O?t7mza`my*n3eaQ0__Z~+Q-pnKn*!0tCDm+zIv+A^m*)q^d=#>-@H1tjXu=0jStzIK{1rB4ELTZ$FlC<d^lH1R4aa2pKPko4t43Rk6jQ~'
        'k?VDA(qPG}QB-|ssr>SThe^k5trpKg?p>AFW%+v59>4LCuJ@^+TiqOb`>`9Nq`LSpGFq;3*!(S?O!yy9pvn-_IBF{~=fT6{`9;v!*P-(+HhYLlZ9}!2zlS#Z'
        'Y$T~lscWK}$E3E-FI9)${WW?;lK+*v)Jiopd5{=7&on*58$#DSKy@xA&CB{|j7{4}vFMX?HK^y0(dV5YU0a(g%O~sFgE9<__odIKDR>T@Wss(k<Z0Oh)aS;y'
        'lS|$C_`gZg#S>r|ib~~kxr}|PThFmZmu#Ip?eb(sn%HXBj<GJq^Bz}Qd63$4^Tn_ekI&YPU$63Mv-iZn`^NLX<cU=t8&5|)_3{L9D7{x`2(9;&r(spQF`N1%'
        '+C4~pj+d)lV$+D{<tb$EB~P_#9W0NvXTW3E^s3!v7*Z+8XHZYWyfd55O_qJ^@j<BTw0eO0ymN>7{JGOlEjei4`gG*Wow3caPQhjC(^uun9Yg6oPA(~{le^tl'
        'ADhKc^fgnjtqu9!na%6fe3)?i(DpvoY!VySW)=FX^gihNc<kZw*;>7;Wb`!NE76tFll0Lij7ozHb!>g;zHfEri<4uYNoU>Z{Aeeh*!t|?0<E+8G?2p>(q@us'
        'Jj3YYCI-HEtW%$gPqjXe4etEfKb|*<md`BpN7QBA9vyiey6le1+mo_WkF-9LRP9)Nk&;W(wjQd|jGH7Q`-&?yP4UE|tC9~zl@C8Yb^18oL{AMvNg>?7Lc8hw'
        'rq#1g&7rQmlS(~$0^ut+ABHQ}khz`fT%^+8-R@P=di2S@t{eX=`7&#hnclZD%j0sPn3F5{lwo$U1m8{Y9u(JWu+5;Cy3mb-*U!_4CVCPyZmd;pmfp1npU;Ng'
        '+Num*J)cyAZUX!eb$e6#U+n7Rt0teKJRP;@t3A(CyRq`wDS7w?U)Hr&N!zNY&ptlq#yTISe09-O;>m06lkx-9=SI)feVbBiaqt;z+}z#}UqQHLJ^d(E@zGJo'
        '%DYIDuiJAqWa)jm7j5jL|1+ij0c!JMclr8UYxBr>YLjE1#5DTFizj0~<~1qh;DdHog>ft;Ms=U1O-AdBb&q6QJxGOa=BYtF<MWGqjq0ZHBs6YvFP}|)p)+_a'
        'lB=s9JWp0n*MesRT_wKw%ayN7Jsr8XwtaE)i}rPy-CA4}AAYm1ur_x{dZ~R0ReOCzlWRv}8=?zo(|4X7=1RtP$U|%zKh!3bF5g=|tFmtAM-!v8>(eu3SB<Y+'
        'JOy=wS55ZSr5md1>mv1LxfM3Irrh{GjMly)^tF5NWl-y*_`OHQ)#+k()UIBat5ug))h5Gm&FavXl3OdCWdAeNo~nD2?D<%6-TH9siQ_or&PVaFcx;9==KI#;'
        '<aB;>0*xAc_VKUvfcI6Od-H&J;_NG#7<~8}C2Sm)NAJYoGh680>!Fff+H&t1%k?oI&t`iou2u0U?b4sB_IYaX4v?<NoezsuHw@kzo@^wKm=7>M_*mu3WX~9-'
        '8DlG5NYeD3C;4|?Z~g9X|L<@A>94$Qzx|uPe)Z~)|K)%E@$diZAOG9GfA#98Rh9MCt14a^{%T@<nA@WtTdi~<rpwCBwDOGAEqqzawo5)zW?!e4uF5t<Pd7Fz'
        '9bcFwkCXJJuYEr8K`ZuM@Qffy9Kz@e4{uZ#ng^=ojT`2dsoRaUQE(~yTD4@)tV`!zYNMx&gSa5o$N0@XyArBg`#9!voF}$@bdy-^izjXF?8ASqir3=1uI$NG'
        '6~&F{d1Lm)tLGqf^hsHUK6KUKnbV*??0e?qd6uO<`(R&{%@WGzMvr$>h6k$R?iT&&@r`WU1?Aa6<1vXtySb=O!k!7VK6*rVsZWimZ8tXpr1JsB7b(LaK7M#k'
        '<LR>JSs!(q@nST4yY#Vs=Bey*Rc;F~sVClQ!)EO?n%A%DD%;#TYShP<<V!x&u^(b+D_^J=De8gjYVY(mi|4BMt=_gyC+OZTC-sg|PrCcwN7vdzn7!Y8f#<6`'
        '&zODL8S=PEbaI^s?UF~X<gRM#&KINcfvPpxqtTafx_P=#)W@>4xwn&}uZWB1R=)1^A+7e@-IwP+{^SsbDmK{@zASm@a_qX77ghW9?kPz-w8!fY9_@6!&%oxx'
        'feTdIu8P}R51s>e>T7_YJ`d(LxU5t>1UY%8Stp;Cl82@a*R6l)y}zEnEf<O62bXv#SHIkT|Iz&Id_6lUZq4Cj^H4BVSC8t}Z#*sB9@X8UMfuCw^4QOupKnK+'
        '*>W{&7wys6+SiWded$j(NBxZT>a^@m8c%(>vU#}HFTGDT8O+6lt4(We_VJHCc=~to(eHkK;@@}uSnB!%o50MD+mjO?1wOo9IckqjHd+5wtE%tRmp@_iV6gEt'
        'tO@n*v#(Em88yE&+C^6Gpa0oTgI7<!{G;2?Z0fv~n74fXdhSi1{p2rx^5dUg%Xag`Z{4m>J<0bIZUk@lFmM~9i)TL@pzCJo^$>pZsoS<_s->4jmrqK|%!i5X'
        'MTgn0uKOR}^h5dO>D(_>7Jb<)Bj0VmcWjSNZhf}A->iDKr5{vgThrCN_4Vf_S`s9EbF2Jlz9{W#Bd9vxF8k$aJ8Tlhe$z9z3tw+imiB0>=w!L=%bQ1keJc`M'
        'w>+Qv4$HSL=4;(;9uVB_+bhMd&yLIGBg1<%@ZwTa*SOXC1JzwGkG!p}n$0!Jw^jVG*eh9H`&jkQeC%!ee)ev@Jlg5}8V<Pp!05{g*YJhIcRrc;%;{>|+Mj*@'
        'VbSU0a@5}n;dbfUvVODN6uexOjd4yl_XlnyCO(`Evx{Jzyu3d1W+YxNyPvx+d=2Jb6ZJc58qWYP|AY_RzVMOg&2oJ`(*6D)|MTzu=D+{w$5mxNx>T!MaQ@cE'
        'k*bpIX!qUg^Q#O0`r<#nzlkW^ki^^e_;|i}J=<pc^Q+-u3sn61pZWj(Ke=dNtN'
    ),
    'solutions/I004/checked_primal_001.json.gz': (
        'c-m!EX;f3!8l^HM5QYFUhy;>=h^P>RfD9tJ2~$gAfS^1k0WCuqtWbiAia@}C1);Vj1Q3$akN^RK1VtRmBxngr2~#XmWl+G_I$%{4-bwq`dTYJ+XRmX<bCbRA'
        '_wBQ<<pntWcHd+Arj4)ClTu?-4&!i+_VkQnX)4T``}Y<m^kIMH-XOA9t)IPl|HmQ6JAo_{jll~{)9rWuu(*FzzuEpeBcA#?YDFe|_#xoT>M!SOy*|yY9mx6g'
        'xI5?UyXBR`UZ*$aW^b*%?>m%p%4>b8?_%xx`pmJ7_m7{p=A>BWq|Kgwr<gta;Z5IduZ<%g7v8VVZRj0a`t#k)<D9c+b57UKWuH8KVDRFrcjcwE3oo5ew;MNR'
        'zSo_-?Q!GN`kytr`xhGAmfl5J<h+jC_az~JK{V;=@YRKObn91571tK<X{*?)H|~j|7k`-S5?#kSWIoLFiB=qR$jTOFoqp)G-W^?vFlwK(uw62ejMnj@%i*@d'
        '3TyZ8WXT4qpD+6qX>Mz99}w5^9u<m{P%Aa2*WQX+xZ}rGUuA`_PnMpp$)&6~M6?^Kw36T3V^qS0vlNw~&gZ0aDZ>=)j)=3)acH`RyCYI0uR^I)t#AgLFq|zq'
        'cDxUfR&~6$>(8jz*%zvx)1}{NZj;2{$@@0ya;uIJK5ouCKva1=36<P$({e^s8PMdwsq9#n#M_8&C&nA7yqeixr1Ji4E%O{J-ark@3D_*-Rg!wXaBh`$!Sif&'
        '+8(IjRd+f*7;tJL`YcuA0o5>v8hoVF_&eEmBAspcqbuG4OO=^io=wVrYH)VEYxtntY3t;zx5NB#llv**8*-<riNl^(G|yEeJeoYE<~=i#vdMeb70u7Y!x#<v'
        'FXnOH@=BsMN%}KERi<6t|1<J_wWiTe2_t#Ma;F4hK*_Wl_}j%uTj9P8OWPg$GPcrW-^`pd2yk#09g$8ANLsgacYJtK`NhiN?8RR{-1dBJ&t0uxEE=d7$9po*'
        'Eo{*XiYdQCH1F8yLxN_;I?nqGsyJ`!V31cN6niW4lGnpRgEc1@-P$eNUgpo3un?5LX~qlm=fl0FEm!X7ZfmgLLdAAS0uXjRNklEqW_?)P<q0@5e4j`k{sT{='
        'Jcd9=YB_wmag~VFimyeR4to*y%4#Tx-pAW&X+&rLrm;;TwDXOO-u2YAcb02J6Z*1j9c6fShxoT!gc96eBbv8m@bo|G{`{h3>S@j9vqJqRj{+W7aKiU1Yj=0M'
        '_IcQToXsmf;~tDQ{kr$(=T307?tCYf+RY-O?Tt6Dy=L>N0*7`vdUN<EvNOEk;1wK8edV;qD0=c=sYspp+T38InawD2HEYz`6pCT15vR!ec$j`|r^iS;nH!gX'
        '<7`R>p(y3YF76%5Z@Fe3$4uzY8P8PlSlM_T{}E|tUH$rcbd52s^8uu#mhWTArkdo&KvAST%}jkQtjx!jMRn!YxegW;R0PdtCmL$U%gB4#L9UNud}k61uHToF'
        '^5L0=+74WPh~F;u0oR@wuYE;@>u;CVa-KQc3Nue_`uwP2jV`|Z{Kz>ox6}lvq(-8SZ!Z`r<b*do^)5=O%Sa-8sTx&Z7y8%6!)@Au4He$FnrLj#*QYeqN0+v3'
        'CN)%0%hul*XfckT*3=kV+Ga*-c!|{Ejh%R)^%G?dW5)Z%5^EMG%VEVJYwr-9SqJ6<_G-UO^4$9Qb77k*p7F$9Hk2Q$$Tf32CL)wncN$Zz?iWgQ@vD8Ysor-*'
        'wfw4%y7qjtV6=xoABL4Bs^!7)X5|l_Zy`WjW4am_o#laL703np{m_{KO9GBXwSvP8=}280nfGoPq{HiBnt>)r47F`!6lXRyV}9=}bmrJ}^<Ih*onrnpLa<~W'
        'Xj@MH&TvrZB`u$$)h_lQZ#<Ck``%eE>BTo*)R5>u{U}=-5SeK8_I!=wF%U`(bRVf@BO~l$QDI_gmcWsv-u3%M0?z+}*`-9>kCZ1p-?$gSoR&!rGT#~|5$L*<'
        'h~!f8dYJA-8iw>z^NLJ?+wsVBKfCnbuXPZlxpTo>z$ygduF;eyb~5w5Emx_thojumA{hggZmE&>vVzS+8sYu9nwf^0HZrm;o9Ze?Lo@w(V894a!1<rQUZnAQ'
        '$;N!Rq3SDKZJG>H6et_6*Mq)V{{#u%pQwEQXV=IAw~XIxWae&ZMnKC|Eqp?0L;=TXPy~VZKgeAiI-Y!<V>l@C1;Qx4XR6k)>Mr`e=4`4%c?@)unWwpGfWXSW'
        '*fkV6Mcg$NGeyKr9i0M9L2JalQ(sLHJ;5qJn)P8`UpHMkYuU?911J9+lS+uXsEd)W{;GDf=$`+>EyFYY?rg^Vi9o@=gwjE#JmcAamw#8c|GoVE#JAMhr|xB&'
        'ro9Q~Q{SW_;aHgkGp}^o03o4fBY_&UaiD;JV^i}Jaa@hZF_5A^UsLj<37yMO(r0fs>u;!u!PPQ&1b5lxkinfO`hD))_f;PO*CePo4K_j2%DGVP;)9os)QrUw'
        'p#rz`8|eocpZ@$3nBmch)o*X>)qA@<K<fqy^8ImKT}U}hb^T>)<9R-<R*iTjr15}qz?v|_WowH-!KD*8F69lhTNbc4>^!JCE@RDj{8)V*8(Fpc`oxvupp4~r'
        'UA~OqQq+EvyTV_(=AL4w1Kdu2jI<7yj)INH$@9geX17xxBWYFm?H6m4kM3NUfBDO=KbUNsanftAa50EYpJ6elGp!8ylO<HvVOI!)TJg1Q{&L2@V8>gu$>LOg'
        '%(G+t=q>TneJuifHc~q&QZF5Ic^|7l(gN$kjW2q(<3mzMtRh0j7ron;kfHaBj*jhUyli!se}uL#;al=k!71HsRl32e=AXM%)i1kUN+E|<Io+M0Nh(g3>139('
        ';&0zz`m^YR`GHEH${JC65a#Cd6J^EMD^YsE7_d)QLY@-7RYEs**>VcP(Z@>*BZtm3kCt7yE=1{cA;(LrX`TOIS;W7rwtr7<X!0$!t13NIQXT42(`x3{oZ=pX'
        'PY<8|x|crR(O$67YSr-l?s?2adEdRokb_oi*fcel#HOoO;>I<g*hZath_=<=XJ)*#l;(fP!#yr&|4y8HTr6J!FRbjeGL4syGzy|d%Mp&Le!GS{P~x%{#@F+`'
        'G(?7cW-$yloRpQE46tFk>8gDUB_g3!Lz}+x=lHpR)S6pnxJJ?3Ayr>V>N@@BdPc=y1WcR0rZT}E&R22NhleOg*g%OP5JF)>G!K2PAO*=b{JrYz5$xtTc@d4B'
        'v^_nRA2n1^$q?Jp$L#yD^pIWky@B0jT22ZGh$%~!lP1oEh4{5=^mE)V;n5Q^Zu4hd@tk|795#c>_sWX6`7<G3`lZg0^Z5aoDwb?1HLE&VhLV)SofN*-!yQ{I'
        'abp%tC@{NB%TYnFYZijJFTh|uiL2uy1YDp5)`J_jIOrpi=STX7fIAeT@Yxk8G3jEx%IXEQV}S@Ee}t~%k8j`@2a{2gX2|5_8%kBMPNga_9z9;YCl-ep>nIm#'
        '7V+<=NY9@vJM55C24DO13RaFB8-Z1}Svuw*i{%}!3AWF(hAr!P6#CPAnvASSVHG$_u3${#<kQG++G-^Up>R{39zm$b*7Ts+%~d*L@bf~T%L6mnfoahc^U24_'
        '{`d+e%n%}@<~T_DviT&F76R+CVRGE>;xS{9#xe@aIg_0X@s`FSoq!vHly30Y6WgfpFA#QG8S~_&VSxELtAGu5abU+z@&I#CfH`zt*+CE0?uRbF;;4$@*(LC}'
        '*hbV)fzUWkni`;BhGj%Vcwi=E`mI38$O-ZgK65A;Y7>S;8>W*{uQ|x%v;ZVf@=zYma=zNl*n?a+eXknM6f&^-e0h;So4$Pyrm<#-d8-D-ZTsu>u6pQbHxhBu'
        '=RRaVEJ1YPChc7c&WVxQOLUX;*p{dvpHClqB9;8<(j!s3=Q(~FMmGH%KOY33KdYpFmkhNC#||6Dkx?6*GWznzNhb9*I|=ivXPUgvbEwqapDBEcHss6mscgFP'
        'BJT6|`84+FHQFd%o*%|a(u<2tRVZCx0$dP%&}U{MdY*S{r;7u)AU9bBnZO5v?J3*mIftskhw!cHa4>x86f-QOq1Skx<8IuEo|1L7sdw>p3wN{dse4ig0^yIb'
        'h&|F|z44awClg;aAmNURQ%Fq!WdP`KpH%rcve<opm<|^?)>23tB8$h%5JBLiP{6=j6KUOMP1xlSRt%UCeW*adP)`qXmFz4-B+(C1T>5+m4(hth>5sKkCl^wR'
        'MgNcH|E%eEj*u1ixbdE^sET{#@t$&7%ZTSt;WFq)CkRS;Dd>j>=m#)`pwr4Ilh*AX9Lq<sz+FUxOvsI4C&8L{i~(<Z>!v8xF2NtgqTDe5kZz6i*hZ;1eo8QP'
        'PZ<B~e^C54b}2E>WJQUtE6yiXVtbl0IrA_?v}mq%Cj1h(ocMAO4v=-A1OdXq9)v?T5`+U}OOhbCpwQn73fkZaFqjLWK}`%R6TZA8GVD-yIbw<K3M3S`zL-*y'
        'ykIsOKe}f4O074~^@Wn~(0}nia{iIVjh|Y(cCggB&u?HN*5ari%DR`9jnoWL5NtsN2$AC!ASbiSfeIfx;07^pgIXUgTOX+SGE~-h6PWNV*5udm=>Fd8@(YnH'
        'dX}zBU-YOXqh*Wxj!u9derT!5kUj_!*W~{nW=PurhDaY|Wh%_+zE_(Wu8Z79LERXAo_q$W8Kg)XVhR|pOx{678XP3i3{vYZJ&S19FX_gZJONwn;|g7CVq|xI'
        'RM2$>EH5ZQ;!y@Vk%czNJk+fUK4DOM(v`TadE^?Shsc!W=BdJ%kc0sjwW<#qtvYx4x))O6E@N$BjZ3tUDr1P8T{KzfKjt^UNH9OTKU1wY@F57xR6h`ws+Gtw'
        '-J?*TN13LR!rN~7s`N!}7&{S`7t2Gz3yT<SJLsdj^AO1cdErCNm29lhuVXKYzyp|xjv%p)aPhnCH(i*Vq~Kj=Is@?SKcQtZ0x0u!i&NqFOlk^|?<T!cmPk<~'
        'VjjE+5Z^R~O&>ty;zsRBy(C}(Lj`0<>OcsQqxK*o_1;2u%|Ffz6%;Y7Ol{;PG3-RwDxR^z*Phg|Roqs}uriJZt|&{o{eJag&N~Mc6_t$*Rh7?*6%<UJipswM'
        'laZLA'
    ),
    'solutions/I004/medium_1.json': (
        'c-rlqOK)Vyb;tJs{2d6cWx39&ce2jH3n2!)^azc5T~6E0Zo0cU9@6k4aga@dAV3xgkihUGfU`=FT>vlqWg=Pr7CE<HY<Ay2MUxy2N1`BTG*x}?J$33=r%v5}'
        'SJzL!^=Bt1r;BA;UM^1m{N(hnE|%l-G&%ifRX)o<Y-Krq(?)O7<g&>JwENiTXn9?KKC5jab@OqWF8j-8^YPhunkJ)9zW>R0zc*TxHkHcRXgP0fbI(PYUG#T4'
        '{mZwhEKj=G{ABsMos6d!m-4sqbi8aQb-Y;4$N6$Oo=yMaB%LhM`NgEwlm0d*<HgBrI=Pao(sEa`f5qlO7qiK@T*;Gu+W%DwrgZZc`Rm*Mul%w4=%$3F<lE|2'
        'kv=Xm$3^zI$Q|9?O9|a73CEYk<04W6Wyi)79~TW+PXp%Dfc@kK%KSjtwh`;1pMA9THji%m`|8N#t7Cs(=|d-79ou_#Z0^;uwO7Z+UWFqQj{SW#;P0!IzYog>'
        '%wKu@_7esiezkJ=L6JMYa-ani2Fl{GX9wEAbmUuR*m-=P&ZDEgJ9y@!I**U~?%+f3vGcw?(0hkvkL*4=?mfP5@9CG`yQ}x;eGI+BGTeLSrT4bI$M1gV9rnv('
        '$DTdzJ-W}d_inq7pL67-CmnqJ@Uf>4l9ub^i?5IJtn1_6yFPCH^>O2`k9+U>xb4?R-FF=ieRe(2d)EWKcRkR1*8^$d^+5Msue$HHA;+Qfn*4FmaSH}U-t|D_'
        'yyl?}7-$0@5qQl5P2hn}U<YB~d%-~O9|nHTFdSYPj_G|Y4SX*c=rJtlV;1;1qHySK#KLol3x_v*2PhnV%p8C0Ph-K{hlPXNeZwb-!;gJ6v&2^cgFS|U?gInA'
        'Qx*=2KFCSpD+mqz#4xz~M24?Cd!z@?63+()ejhA6E`9XR5{7}uFhm1=!z05Z<_R8xA$%y)#1IVpGEF?`G!egMi;3rxKt7+y!1sk=<<$>jIq@=2y!+5V^g_dj'
        '8yoJKL*73&@Q0E^(#wM4oi8Xz-|L0+KyaX!7t%L0(EEUao*agE`xcVEj!EPr(gu1ip@9Zru+KAVpl2Kz-p?!PdkUA2%OM~58j_yFyM}L)iha-3<s&Bw|In=A'
        'x$4;TUSh*NlSqCqUuwAjiXuGAcTdk+ucGI&qIg6SIrvhV;)n8er<Yex?>;oJdU@IK@+FrY4fL|4_*&8MxY)oCq=8<(=JGX+4f;i-c*z@fG(3mzLw@kzng4ox'
        'O`7e)mY3h)Z#M7;CSHCC4E-N#B2M45`M4XGwAz+^vlDwft?i=8f2PaPZjbrl?($pv&)a-Ho8O}3^dc=5txDN)e%W>a&ZcR)9GCHhJoC+Xd9~V=K5ZwpmGMHX'
        'IJs!^lh@<LayGv@na*lE-8VN)#`VzH!RM4&zwdn6M%`>aDsr1TT5X0u_}H?&9km}{j^)N}TH5GhK6|seSC=M>-KW~y3u)%6{AS>+cGc%e>$l~5A8!0T8Bbg4'
        'eZih?N`HKr>Re1Oy_0T=&)T%j)8uyHV%FdEaO{@Xt^DYH8&PNHX*?aRZ0YOCT6g2~>0&vT>g8y8b<xD_m(%6qe)g{Kd;5k5%{Z`RIh%;l(rNug?c2(Jw1aoq'
        '&f0tgKX9Jjj^2!ClPySl%ywx!5mZ*qTid_qlvVBJd}aI(KHU~xP8XLK7qj`AkDK!IwtPM7i%#dQr}1*x-+1Su#VAedXx;3^KI7Ygu>MJhJ@=iy{lSzzdP|?)'
        '3Iv-{{`B^^-xTZNVl!N9hl}0d6aA;Rrio2y7`{auE+z%ahZ{*eTnt)CpqT{PNe+~IP(IXH9??fv1Lm*F8C{@{ow+JE=mLu>9IEiBA^>9}Y@LEN1Z!Z^*S$CJ'
        'e1eT%ci>QkL-&HMzoQc)>P6UoCeV*O+<XS8@CFq+F4yQr231&8;ZTJKHU)G+gsoGshF}f$l?H|pY&^l%6Kp<!g&{1AVBsw+10Bh*=ZD*`0V^7?q7f?^v7!+x'
        '8nL1QD;lw)5i1(9q9H39vZ4_y8nU9dtPJ>ZIIL($iiV_UM2d!CMQ>3VtQl^<0jwCnib1Rx#EL<z7{rPJtQf?KL97_aih-;c$cjO%m@O+q6|nIHTMu9{5EiqA'
        'WvFI2t{4<o3}nS_SfS%`c!5S0231&8;ZVgOEEc3I7O`R>D;Bb1AuATKVqsjd5Ei?IWx(@*6$@FhD6rTqDnk{p{e!G%$z-kxRSe|jt8$GlFsQ<!3Wq8@stCZS'
        'c<lFe>lAD^Y&c<G!L}1@{2G=4lZPgub%jS2sP%(UW!;Ie{fs*vwx2aHfMN3)c0LdHJ|iS~gCrf7YjlA@6&6)Mqdck@>=fQ0IZzIeWQZg~BpD*f5J^TzGD4EK'
        'NDkgBfIb0CGGvk=le}eez_MW^d5h$LVGR2o5UDpr@^SefkQxE05s(@IsS%JG0jU9ydIRKO>lCb^<AwRUg5f2w?F1V?45UUtY7`^&mdC+|!1gn2KLAoAAoUi='
        '!AlIf1a>|k(f}gOhRC4{G^#MD!lDXjlt&c-SUWgv8%U&qG15RJ4MfsFBn?8+Y>^zi#G^}4^8u0uB55F!1|ex6k_I7ZAd&_mX*WpHaXF(421B<+L|R0oMMPRe'
        'q}>oXR1twu07(mxv=B)Pk+cv=i;%P^N?JH=TNoxSWYR(=Eo9OnCM}w`Eke>lBrQbJfhg&~+Qy+E=@60*A?Xm34k76_NYZh6gsoGshF}fD8rXP(tsh3xAtW6{'
        '(xE8nAdwCd=^&8~5$O<-4lZsSMAAVdJwVa}Bt1gXBP2aS(jz22Leirs=@FBD%Onj{5WIw84QxEY)(<1;5t1Gv>0y-gkVy}j^pHu9nDlVw_9#qx$fVygd3Z?x'
        '6L&xpcK{Q2Ku89JWI#v;gk(TS283kTB01D<f|tOi10(}PG9V-aLNY)k14J@FBm+b;KqLb~GN3RS5Rm~A8DNx*AWBBC;EpItMucQUNJfNYL`X)kx`~L$2q*3c'
        'k&F<@2$75s$%v4QaCsBa@+LwgBSbPnBqKyJA|xY>k`XZ(w@eOIfOpagFxgiyyhOtq18Xd-!KQgw6Ohpnw{vg`U)2!42s?qW7YMrnyf;_y#kqoEb5#{^6?O%B'
        'eXj8PbA>=%)o55_U=0QW!Ab~Lg0Ny?2P->R+QHfm7I&b!Ll9Piu-+l?+@bK?A@SUy@nDgMU_2$P^ALvh4yor3t>+H0hajw2?YTqlArx2%>pjE>Rz?~mRD1|Z'
        'J_I!%f}#&W)rT16p~Ogw#L5q0>4&iPLs<MFto{&`e+cS7gasgCs7hi9h_D7kSOg-d0uhvfh%u{J2_h^7k%oe~hM{$<2hl)<ftOfVgH7|WX1I?uc-=`@6e5jb'
        '#kvq-VTiCYL{J(cs14Ch92#;rK|df?u{=arA0j9a(M};6GLNwz81sNwMJf?NnTViHL{KQAtx`k-71%NlYXY)4;$|vbMYsw(fv^_{y8*CjAgcxkR)e#Eop3bd'
        'amKD-><R#@fq~UvSh0FUJNf9ya*J4n`Vm>kDwL22YDfe{B!VguS@6!Dkc>oFM<OgF5mu52OG$*aB!XfRS)8$2n6X+ISh1c&SWqIYD3QfqPlBQnK~;&ctVCE>'
        'A|xykQkKY}6aY#~1hplC;u1l1i5yH=p}<5~VInLs5!RRpi%f)7CW0~(L7j;lWEBccgq0@3QWIgViJ;g-4!*M@tTz!BoCqsU<YC6@VQ7W26G7dHpzuUcc_Ju1'
        'kw<xeN1@eYT6gLb4b@;D5OxA#F929Qj;vUNA`fxhiBLl|j6K13(12Y5BCE%=diXBDV^{-<tO30GrvOofdK5uHil8DzP?933Nl`$o2Fxm!r3mX%goP=>$`nCq'
        'igw!6kiQ8#0<enJDZ=s;VSS3AKt%zruL5Qji&PYlZb}gb)`-#oC{z(tst8I|1hp!HVih5^ilAIY5x!)_dKF>8im+luSh6ChSy6;pK*X$K*^01kMOe5ZtXvV4'
        't|-F58ZoR;y&^1MF_N!X0ah8RR}9rFhUyhV^@^c-#R>&hR^TNoEBy6(EMGB}uNcc$jO8na@)bk*iWN#(8LL-})hov86=U^^p?bv%=By0mE5`B_WBH1ae8o_{'
        'VkloRl&=`dR}AGVhVm5?cp1Qiwu0d8NsQ$y#_|<o`HHc8#ZbOtxJikjdc|11Vys><R<9VVR}9rFCJZZ<uNcZ#e8+YrBwsN@SQ)$xV7y}qZ&|{7mhh$}C|@z$'
        'w{*wGr8{;m-LZA)j=f8FY+k~<m+<x_hOjb*^^P4(cWhz0V-FMF#Kag@hLQD-jZ9d+VziZsp?bw|HxonoilKbPP`+X)Uon!e8189ejdE7T@)cwGim`mfSiWK?'
        'Uon)gSmVuhcy|+H0gJJK#aO^%C}6RMd+xA+#TrIdtY0zGuNdlA4D~C9`W3^SP7DPs-U?Vl6#>~ioU&s1im`mfSiWK`Uon=i7|K@+<txVW6&tuS6mNTCEMGB}'
        'uNcZ#4CN~}aDOOPuNZHBVkBR&MVpql>ebM#419=%HP|o@YXUMk;#MkLMYxJ_mBv-r4**rT7mA^H#dtFmWA%!$dc|11Vz?oSp?Jj>M^&s|@h$ag@5ku&e$sFA'
        'i;Dd()6Fk$|5)V3<#M!mo!It2G<lj@Go9;Vtkl)wwYNS|Q`zLs8Jm2hT#8n)Gqx)wSF3F6R5Z;8PL#~){*N=>+_sSqrI=<odP*)CPu2!YEoRSMO)hKgC~2!g'
        'ka`Z}aw}Y_ls6OX?zW5B<V~CJ-MP2PuuHaUL6_u>Evz+h$4%+ZT6th~Icuk=#^_5&l-cB($)?7k?Cv~oZ^rE>dv|u$cad8tjveWmV)Dt^l2X@EvXzK)7h2a9'
        'Y9SSlohqIp$tAkv-1O<qPb=1TbKjfaQ~dmY{^pC{{^tLF_nSZb@~>aL`r`Nh^u@3K;Sc}#-=F>Z=dWIU_8-6f;<tbM`G5Xu{h?Q{(#6G0dh)#Wzdkr`Y4Y*K'
        '>gP9G4OSaxNoT8d@Z@Su*^yV)M9xkAo24^DNldBp(hVjAZKCVMvs&$}{FCjutYhJ7GM<jh#+1@En^jbnO$@$vIa}&twO*yFrLVhGY?VG~MWvRD(~hgkB~?c%'
        'YvxCqviiZweb;2&W#gQ+CKR8&b)~sXN~KKXEBTb8t}Y08Ofd*%of1@}x7l(QwjXDYbkzK6)n|*1J=8g6q7}Ba_MH(hTXM>FHYpo(axIwHg6*>Mx^`U`Vht_j'
        '+><3e{78GIY4uyLX)->W_7rW5s@2PgW*dFyv$!a7u)>rs-en;+IA&+W%$#JD7hA+{q^x2UT*}p##~F1oZ;Lj6v-&a5jX}zDa?&v=cd;bpy^!r}*5WIZ*l_br'
        'V2N6BNY*)BGZTeqg8W~u)jZUoHOix!mTB8x*~e;(tF~E*CS7(hmrj%JVn-70YL*_#5+IZ7B<fTNjw(pNjAVsu|6raaSfB6QAxs(xvA(f3Idp6#5Zh{^(JruR'
        'GRBP!5-)YNrpvlEK}Z=d1CWdEoO^^37pW}w{UI?l)z(N;wkqj$OKp>9JJU5|ic3L9)g*?yj%0oaEb(37X(?H&AMB6XCPMD~YD;VpcZ<J+miGIqOf{-FCy~z8'
        'oFtkU3bn{E7q=8wNU)I+pC~BhBqGp5&1jQWmh*8LFR%8aOxMYbX06N?(sZ3wVy#*ZMW#nFL0R#W4YiB%^j1hbn5$A+%XAgRIS=<r|FgemSEKRtjSS}5{A#qA'
        'UCv9}1{<$p&Pj8Mtt&amR9a$iUOZ%#uhANr+-0<c7T7!Xf|Jjzi&)ykd-Py0b?JOO8Sl)nMzVs);v2~+l$NBzOPrIar-`T(Cqqlp2Z7d*pkpKq$*7Vk!j~d*'
        'Mo^D6W7OVC3bY;2%*A#x1F{LmY2_$Oe3euome3VLMU!zd-ozZQI|(%@O33bmqG`F+2hWvVTb9?i=Ss4yn><z~8)Z`Ut>|L2A)!ck?V_vNi5ZPqLW`2eS8)?}'
        'K__mKgFM)jvo<@Mr;FDT>55DRdA=WdOP4!K&Nm4ooenCP{!fx*LjI8is#WW{PVzh(LKXK&eqq=aZ?bf;)=y#7%2nI>yCy5M5jo{tj#dVbCa<$R%9|qNs}n<<'
        '{1LKCq-qS6tjUsTN`_ZWj!$6DdeYq3!`8+Wsc9>dv#Kolqm_BbP)=S8Su$CBaZ0UG`ch_7XS6MWD#b`n(y}M8XD{xA=Cj2AqH`fhfT=bnC387-#rY&TRwu}M'
        'Cux@?GZby&oI2}Ule|Z0YfoZL9#88Q9+|D9JWt8AStK!#zLEUTNn#bcDCwxAUXmczR>YuclJu0MVJh{5jb#$ePhwC1Q{EeUB1vBEOpsoZRLgVKq4SafcR3d3'
        '+=n5i=41wyG)y`(W*KBbVvhu&oLN1AJ)2*=-}2)r7%oYsBU$crDOm4}U@Oy?5^_7!iug&8(%#8vm(@qV7_zcvDx7o;56*1P=Hogr+G{EjYx=}S*i@#dRwU?3'
        'JQjD!Y|YYD)JYmIM&#B>lHSRLq1aIMHc9Ays5#^5qW?wyQNA2cw(!^_vx5NYgO+I^n9jI<l8TaH6x;hi7LVQ)*JP@dd92FF_ww=3Ct5PI_(#~XOp{4}bU>c8'
        '^F`azBTHFXDx|K-A|<q#lDMkHu1_+8thii^O%ji+oP;7J;YX%UiQ~~qYG|4>=HUiyr}O=x9%O1ZUP&i4-$?=?D>n(lN*K~IoPB7dxX5T1lh}7M*?S-54=2m4'
        'J~Mr&F|&)dCT6k2r`6GV3BH}+#VNw8(S6W!{cD0M_DLEMtt3HRKeSZ8^!99IKC4A1)vA~$ld9p~!B1h^>O6yOIu@c#QId{oE2}-pQ*)<ec5>prD$Ba06{W<I'
        'K1+NKQD+HLvbu<hBzg5RDL;Wddp+k%axQ6GWd`f|*Bc}&2w_&zkEWVLNA8q#5j$D82UP<VS?*cg6)S&rt~`M?x4TQ$=j^q3MpBz#izCfe9^NDwlb9Es3r2!='
        'R;KG(vzBF?xjv(n#kzPhsV6aLKTkC*8J|2{Eb=i*5^DS0OJ-A9=v48A6S_*3Jeeh3Gm;TxMY8w{O4g;4jy#xcS={_6owd=y;-X3T4YI=O-;fmYvV`(t53v(='
        '$R=Y2q`vPYI}D1tR715fN>Or5IXoDjd0VFOWFSflpOPsHHL`M%6jTPdia}PFGN4rPjeNh{GX1M58Tb-Ly{rgj?QUcllq8BjI5N&Jr=v-lpS9hpi<Rm#3}KdQ'
        'X)Pq(G6ngkdP&tKNtS%93AYlCC2{O($P&f7Ccdez3lFtpaXH?fKrI`YedM;{@S;j6S{x#Yv#eySk?_}%=|@=Tq!W$IY^KOqH;M|S_TU+7b<ob$=xD_?Z{nqG'
        '`lGzeQ&l>Eatv9*qRO>OZ%DG?#A6a*B=~40%VfzIDRwqdHjZM+lH}iez4iGo|M#=s|6FYQ>=%Fk>eV0r<-h*;>wo>@zx~~-SKm`A@T*tKZU+2rVtty|qmMPq'
        'tzp_2H)16js|?|dl_@)kltI?1Evulbm2{(D>Bz#&iJz#n;$=ROpk+%ok`Xwv)pWA(kVa(_pUBF+7v?vI6>a<12+FcnZ9y{YmZeK|Cn;kk0g@%g_wVeQQNc?b'
        'lQ~Wj+hS#qXfKN=j`tpiUuNPBe0!(S>`WvXh>|x3S-eUP;;l@|REx=~O6F8q!oFlql4ogGf&_cj`X!XijpFav>Jyo`eMP@MSZ5nPvhXj1LDu^<^$(RvSTcbm'
        '(Zk9pm8sFC)V~OzECEIqDYcTs56NjHU6wrSQLh=-(QI{u)JRg<*}NSB=vWeO*0o<dbz1CGS?T`OQDliPPL_O{yHc%5N*3yk8jB;dmrhTCBv*Z?c`KV1aP;Qj'
        'SUQF!=`Ka0s}~mr={H&6$?8rrW?6Qc(DjK<@S$>c;<*;GN<PbC)IO0}gFR|x8OOc4&{$%b>)-7JD=XqAxs|LtC8T-D-DP<$@h2Elm5o6XzCfYoU~@h_I1(z='
        'bg{f8?c^deu$FKjfO5*pu3kMz4xCxm0ET5A49N&qOyYvzB-8XxrX?q?@#d!Wr_%e&@p)S(inku|RHOQIb^poue7qbjnhedlSe>}0c2eE)wWNis(%k`U)Ap0m'
        '>_V;_U#}v~Xf_|EX_{OuW$oDBwsN^S<7)rVv+h!sE4{c@X3{5p2D28f`qu3C@po>if9sEa{KJLZZ{WnQ^^sYFXR)<Ox>)pC|E^W)V@bfQHz7vp0g`lecR1JC'
        'rL3dIn~}CVX6y%B2zSy~f5O)0K)2HsW772T*;v{>`sDkceD`}d-1d^+GA%C`t8?J?yth>YS3cUE_I0av=)k#6)lgG6Rrfo5Zu8-L9YMGG?9f4UUvjeAUFX5w'
        'c`Do;XTuGh5V!v4X9tcrKC<pPn|sIMcDtVavLo*9*S_K7?%<(!gVv(+?Kah4b`0Kj5W&OnHXpe2NW8tz93G6fsRGC2ZJ++99+G$LiPJj{s9g8^RKm~e+43g5'
        '{o!~2{P{2b{X5@P%6w;os0_RDxx@~oXcgi<KD*vM?`P}(`E>t#340)%r;Cg6^lY>~OLG?zR^Oud)}P70{|{OmD#Q'
    ),
    'solutions/I005/checked_primal_001.json.gz': (
        'c-mD}dpK0<+tzlDW)>>SX;6|artM7B3`)+)mP2K<OBqsTh-efBBhgS_IfQ7E2_Z#8*q9yd#wjz7Go+ZwQsWa+gZ$pvhwu7+|J>_+pZ8tYy07QC?|W%y$jQCy'
        'n8g3IevuG*J~%uGjoxdFCtiq<AQyH&)*MngC`f$i(B~)L9Japl>y5n|=YM|}ONBl#zwv(Co&4^JQ&k>xLZdJ+tU6HSF*Flozq&Z1J#keui=0?n=r|U%{$+AS'
        'd;Ke~SGz?turTkbov^yNJeRQYA+5OeM=fcUL0Xt>XkD2ZK(32c?_N##@nuyszdqCuMY=t7sIlel&~nt8LACab$p7U2fu-4)q0TvzpqVcxPP7b6KWbd1y}9uH'
        'W-G(rlegzw^`fQa3#TQm0O7@oKrZ2CAaCkU6Bo8<;0o&D>s;9PYvXiC!_ihpVN8YkIHB`_F!rU5)<pfy^$5-iMP>`3T+$`(yRN1oT-JFlr*U>~2`wVt$YA%1'
        'mbxMQsxvWXBId`5NP1@UtZjXZy|6HU0v5)=2|tfb(ANkbZI{-gKaEw8MJ9q46^ZIw#dx_5)~khTv6}14o|&lF!u4aXQ8J|=xcd@#8JWG%^JQ5K^kvo#16?R='
        '{#oCrtH9sO`^!EHpDtT#FYnp#;|BE5BINDcHU*mu|D>Oh@nN@ihCH$uv?&-CZJ$2ety<^~CsfrP{(N=j(+TY7yE-A>>rQ7gB%s1Q*aK1Za!Gf4PF^}Gg{i7@'
        'Ql#{3-FQC)rzBZg=LAuDd`s`QM&EHUzI|Ked&2$Fsmqq-<rA+F2K2~rO&5Ir^0ge%Rh)_;{`PWG&gj|rquOD`=Rc8ntM1*Z#hUo5pX(gfu73X%or_!wx^hWQ'
        'Vtz#DC+68SHK<rK>AqGk0^_yv36gwYm;6)twinE6-##fzy{{`UP~+E)l{k)fU&~ScXj_6E|1&8kU(i%Sd-Yw*V0X$T6QA1){_$D{+4m<y*@s>4)~qR`?WC?*'
        'RoRiRO}inFc!hyg+ncZ%fxCtucM+1;t^W!s-mx)nFYyfwBRhPqAEcz#yikfpnVFSh76-TYqY}dQOrqT{R-G@Wo3bz6rw#2?b(!K#UA&n8As|ck(cvf4S1w+k'
        '4nW8W0*N!f%G{>#30SKW#6(C=8nZc<pJY{jwqdJOk~CcCT;tZPvXRg5Fv=C!^y7+VnGS0~ZwJ$5=a28wDCL-clqxAv*;K~xu*&6+*9NcGlU8p^{K(qW%4X-s'
        'KS~X9iM!l2Q8IZ~Io?tdPyQSe{_Wwxz63#P5T5)ghVboSnU-MuH8`H<+S;rJIfOmgg+*<4EB)QfGF`HOub+)8Dj+A_Al~viSMfw=GmCJ`@0_{fEnJPK(yo4#'
        '_Ktcdt6{4KuZ_>QZ0(1ZOq!k0xzk(QAl+0aGcxIpn-%$8ja(WvDDLNZ=mPOkF)u~gx^^Wof0WyVNsl@w%XUt_l(v1QSIbN9^N0!_?r2oK-Q~|K*d9<2uO~(D'
        'u?)uX?U{*rE0BDM(7}MhK$f8R_T(f`P>5TW?Z?6P<Yf8^ge(&#2b6P2^0G&kcWyt$HkV4yTT$K=B6PLNWtdFj_$~5j5&RZ)7n*~t%hbzp1#?1O&%%LBZq<TW'
        'dG=Uz(Y5?N=9>6F!*z-_>^yUNYcDNfloud}xux5FfTf8{MDerIoFU>Nz0LUl117hhBE2^TjGU#J8C%n|ynP;AOAVli(hga%`B?|e0HD;ETqVckT-&6J;B^Rb'
        'N=PAh)I8g93Y*D0!?<5|?6NO2Re7c_Q8}zHW&4ch)%yoW2h`d3L<a}1<@_RbW1L=0@U{gbi7Ne_#gmsbjoAgUxP@L2F$Rla*~v+pE~B=>&vwYP;ofVJlhflN'
        'guXD*yZjG3ii~{9Z_uVwLJT^W0XoGmA}8m?D<eXL8v8uVV|p|nDe|(9c7{5{OtB;3zQUuObhxMFgHN=eFY<9Ck#98t_bk8P?{(CZXMOSB*1JsX#y^{`|E44z'
        'B6QNoWvC|N_$M8ct`w<ectO!7*fw@EMOwYlvJEF3Cnq!FRgipPW<Ys!O}gy1M$1VQJnrZKas-_7#~lF?l}%zI#)n;XJG0&}3mrNiz6W3Tjs#z)zaa8o_;9TW'
        '#|?$|tc+b<3F9wVW7g-7+Y^Jx2N3X1MHct&0W>j4w~a-Tm(F9Dl%U?Xkdx9^loj-au4e4zf<Ja@w14Hv$<AN8+PCrHR*{1ldt8WYLlt{{O~X<1n)ZW{H0>w<'
        '3xao%8I1TW&E+xfTz9L6O~h-LxE_s$^d<o-vfxF0)?Z7ec!|(xaOc_yG6PvW;^+$ww^>K3zQ9H8Bf$`8M2ImMPQXJ7zYv#EYT-`il+-xeX3%=u#~7<F7BBf4'
        'I!1Owun@6`{Vep@M`^O1^y=j{1NRC&%$SdZC^$4RrnHS!nB4grzo+&?c3zX9Z@#N)r`_4CL*0d@oe%gu*&mJ&1zq#y4C4FP9eknng?*R84);cWh$JG#twDj-'
        'B!ku<v2857^prTh@RlDs(le>8<v31khr|1F8M`(F^NXa&dGV#H_`PoLfr{j1_b%&hXK^!tMoj>LW{Qky3_`0q&$csb2#m?*q^m3F$6O$9<_zMtU%WB9E4VxH'
        '!>>fa%Xyep_~BI;xUOFPmu0=gmK~Q$0uu(7bvL3gENg*>rIK%O({O#&DLUKTxM{KINbUD+Op=$v^B2fT)O&l!WXcMps4sLd^9vxP%a|_j)L?O~W5aLKZ3S7y'
        'VX)Tp@H{b7W8|J~g7Nn0$|7QCulZY=c=uFa)9|VO2}7Hu7$ZBMquL|c#7>h;676~<)g&qolB@j|3(5C?i>1oX1K23<`6}6u-L@PHWduxrz!)*7ALyv*F7#6s'
        'Yrmg!PEFvbR+L8laZc{wp2dD@#^}cfI$KK@`yqu$(YdY^XOfweL!~{zU?ks<H0Acxyy?tE@OZf8%_6oCKP4e>emavg-IaHGV9%Ru)7NETcl6HYRE^;53Hl>Z'
        '0|an&=JE7LR<g!;mSgUqt!{9@oLow1v)-1aEA}?tI=*wxDSluVvXteQ%dsT{`)bRj`jcu5@fFA^-9M+I6`9yprc!PB1?O#&wP;Xmue660>uiid#=cBn`y-s!'
        'qEVBlX;FzBW(`WSHWZ9BCR*c61COC)!$W2f{A-->z;=zA{HnlQN#DBYO++_71~KQT%YqfM(G@1A+bdh3jkO}I0TWgziS@TzTYxs!iLgfCoB__IIx1WIwmj!p'
        '5_IZB2aQhqPB^D@!|H&@1wf=lNwF>tVH(&_z&r#VcfVbkGOC-2;CBUw%s!noCEOW_vL;TU>t-&AO9M-+><-pov~REYSRg)bbXh|q+B+~>Zm?`Rny&5GPD@bQ'
        'm@RTLIO*+KP4?<42isdBCqp+_m4T)QNp;W?{5L;mn-GG78WOTIM&SjF5qyMXPjMPP_CI>6x=Y_tYPw7EBYf%+685R}4&P#G7=kDw`w@p}_Bw;?=5G1gGUEsj'
        'XY*(x5nCQwQJ|vR9ehhfb{uH1Jo}s0)Y!DTa`1%71XaFP6fT$IN3x)m){DZOoz5?9`x`(_hM?nHoQR`v&Z5*#Ep4m3KDs6GIQxMJ%!;PvoN@y;g%s-I4jHpx'
        '%{Fv}!!!EIJ(Zm9-48_M<3}xRc1`6szO~jFVi)$vGs=vkJt*eU6-4Y~Yxh}d=xBg|>}Wa{-O^;HCOa97Lh3IiI_9!vb%VXNyU5NYlnP<&jfR*QYIDd^I?&9n'
        'q+s7-XP}v<yYUsCVy$K?q;mw0#;1LYyHfl~x~kwFE|;S-dK@3^Y;k^!h<!qzEm9%4^Oo;X!{By-n3er5W`5%rYaPz<kmxS6yNFpRR5U8!Dmt#UHe?>i9kc|('
        'o#-NmlJqv0E@gVLYeif!2|Yj})9=}r;54G%R{f=9zg#vlqtxOLjFBTOO9vCBwTFnS93)WoexPj4r|x5th1Bper@lqjvov5JhbQ!=`+&^}nL@zE;v?Db=n!TX'
        'Eq{!L$m9Fc9cYX_zQuPVsU7i3a@nFdNFD%H4AAuecot)Tr&r6C)Eru~b9P!Y517Rmo%RVrf&m2~lY)C!<A*mt<Q#J_{#1K)6Qf)umjfx(itt^4y1A6zr)^ZZ'
        'R6i1?{&Ki)5OjX@&c`I&LhhidRKX$Pu^_;v^kWj}jgu<qjbS5-^Xx>wbY7WphB3vA6c{DF&<9`D{(|#G?r5*nqLBTY^){bc%JQOcY_Ugf!WDX(ze)}L>*_f$'
        'ism{4{L!eX(w6GTXrL5(Dv<U8BR5zQNE->HjTkAbx@qieQOz5Aff{CSdMn+=f9_AhJfXYN6u`K2Pe5Vt_L(G~g?x_Az)O5I#jLs;4*Lc9RV@Tiuve0=6FKU$'
        'V3iW6!jp{s*V(|zz^^7^zk=Wpo%)sS8`K3{tiY&Aivs1BEzk|o&l?60qTOcIU!$u!I-<j$N45QnS|gZ%|Gijv=po|fP(SCbbnjn?9R3?Ge`<Lp-tfem*G&)U'
        '6!D}WxjGSM2Md-hL04$gu$2i^zyxD>()YrgF0H*XK`BGzx@E}8=pS2ebvl1N14zf@RIqm|CFSs%uBr*WHSkKd0`NZC5w<;BP;yhqwH{TBza;2s3mNXPjp;FW'
        'uyp+gv;H4?n0FMtV-U->HTpFYX<}6WfZAs^g`u^mE9-bqY|4Y^bE#fzuqr8k*rJZrsTD<tO>H@a4O!wriv1$Q4u@wg$?iugbU|YV-fD`~A`28Xk%$8(M*xep'
        'NCICA!cD{Lq6DW++i69_Zn<q7F@t57|3Z(y5Mizt?lWOMpm@TFXZ`j@%@I<}D@;$sAruRi1SyOpgW-ugbij}aOVUAsS^A?U3dw8-8UZahfOdn$bWZ82{!%fQ'
        'ew@t^6@e}RXXk(|?(Ycb9SIrM+aKd$@gVR?3$bP!?-?M~_b5SlFDy0U&OfN}_Zok&!Qbv|em@7ceye!(o8TnN;XA6dSv)nY_|K3B;$5sCCBW$*(2qL3#-F68'
        'TDFvl14)nslA!W>z^r;3Ra`ywU;bW0seu5oIR8A#;VJ#5Bo7K7T{vI~5-*?;Bp&DOCPvwlI}sr9z=g`tiihf0_jsd^sm=qIuFGdMraqmN0`kZPM4W(-Re_L$'
        '$RK|&i<Nwt`WGmOLGfSk+j3-GPU*%dEWjA=NVG;0j+p2a$}*se;#82&o(^axEZg3_+jl>(_X8|as-V$74tT5ktz=tS#2u|J^XR(81C{iGhqB)8V@7t=P>%u*'
        '(lP(&^Ms_!)DCrL^0_ssUvvWYCwfr^JyBassv2UHymbPQw9+5X7Nxw!#&%i@otf!MIozzLs=w4zR{m?hl0tUeA@I-Aq*MLZqL}TK<Jsc>0lEvGSQT~dUsaWm'
        'SYMZv7>^;x{HT<W_zx~Ve}w'
    ),
    'solutions/I005/medium_2.json': (
        'c-rlqOK&8}amVil^c@JEcUBpZZ~N?n4hsv=QL|{|t7cm2>884yqag(yY#F}TFbw!$12zOb49F)Nz8TO#U&gyyeG5nRi%oX@dnuB`;f^?1><lxzsxu>g85voB'
        'X5~-5^=Bt1r;BA;o-a=S{N(hn&X(ghX>$6>s(hAz(8_ZBwvFDV$$66x==iDAii6txq4fvf%xas+hvwrnUH12x&Bw3C(=-`<_Px)(^WD*+w5e3iM$36?o0~7n'
        '?5w}#>0iD}WqH!g<|oV7?PNSXJC~ov)A6#M)bV0DALsMscsBiulXS93Z_XyIp7ggl881#|)5(Qgm6p4j{VO(KbT*re%Y}T?Px>FFU`kg%$dB*(A77|X)hAa)'
        'd|0Fpi_Bq>JuGrk#MesvK}k3$iHA2LHBdItc;bV*(Ln2Ip!qb=esTk4hh3mB@Uekj@U|E0qMv@U^$L%!`{jaee#gb3TQ2m$hYq`SaoDSi!%kfs^y%WTOBa2Q'
        'u9pnB<zm1s7c|g%I&A)cTP{{^q3cBh9awqgX4ya=R&KdrS#?-6&<7sq1M7h@1D(u=PF5e>$$a4B7w_N6eCXqwSKimj^nskL51stt(98V6NAe?hnclybKh#h*'
        'xAOAGH<oXf0XOr<;br?2$MOdm%0sjAhl$wyuuj%DQm@NHLtP#?`BLBX!{wooE)Q*Vd1#``LknFV4CTv1FJIDueJ%%_d^zCc%Yl)6IpF2X!=Zdh?yzW}2Xxql'
        'frR*y)j-*h0}egF`mkuA3q0Ti9`FJWbb<q9h7XzH17vR8?wOfeFmto)aiHPHU`F4DnZq#i;{7tC4w&IXWNv!pnVCmo#@uRd8VEFW01dy-I78nwX5RnYbn|16'
        '#*DpVKJ%Uf&5K(_nt{pbftk5k_Du{l{Lsv}=eg<e<|h6)a$tWOX6P0()8j{($6#hC&fF~Xhs}HP2@T(enQ*r_^Awg%A1KZYA@hw(g73vlyjz?Zn49Qhj5GXk'
        'hMD`#O)Kj^OhWTf2AW$Y!GB`V&>f%Z@nfenPx`Umhk-`jE)9P0l@s0dQSgiBXTf{W{AoSbBYmr9G`C7>_`OCNdMeC3nUv<1&-ETY(3mIrjOIx%o}Tky`*4Bg'
        '{ZccqdZOpW(}ziE+|yJL?jCCR3FpBd$!|o^tsVzIr@_xs<vujw;Udj*p!whn?#E#!J}<bxvCzCwcb}i`B_i-09|%8*M|)33;ieBEaNma+x)(FgzZv{d{l?zo'
        '1R8!0G|zeP9}A6slFHNF^Wf*-4Sob@%pIYjM}~%;f1&)zJlkXYtRftxhMsOB{J78d`oGrXoW5=IaW^h$^=65ymr0DLwVgHj-*h?Jy)R?$O&MG4uHL25=JVNn'
        'Wj@2Cf;FBjD^|+17i6}dKTC^6tMaks{JibholVnpIWFTfX~x^}@?!O_jcGfnt&A7au#>YkKY2Y~ENAnJlj*Fs)BPT#$++HZ|KRtOS^qYTWgB&~`KZWk>S*<f'
        'j~gFbws)iUqw}%cxJ^qNoy})&SNH1DWU>2Hdv_*1UzJ~txz)Qu@}%`|9SLU71(Wf#rQSU3>8kWc=c&%6>7}1muZmx_X`83X^}@xhzv<0kUtYKJ!w=nvI(w7G'
        ')6uFeeLcCLu53PCEay_a94#--nwb53x?J3@z3cm4zu}E;+-S*iHjze))B20r3uQmq@w{xW+I$2*@Fu+*y&cacTac~>&}o;(6G3Iwy><KdjIyddpRXGK{m-|B'
        '=hMac+1YHq=HsgTO<TU6^+l)i*3)>t>~Fj?(PEUQb+qpGVxRHtKv=)AX3u=5@4i2!Pu|hz*9ZNkn1_q?aIqOKw!_8l^J`&iQ|bpx!(eF~zA-6K4mwFZcy|K5'
        'B+yL){Uis<hr3Dvd>r(ahkDB+`s9KR@4qT%bb$sJ7<7R}6%JK+@D%}Fu<G?t=Ww?P*1(<<>N>%`uiZ@p6|nPbj}O+s{;%CW<VA%lVE-BRpEax*HUMw%8YpLU'
        '!Jv&9;l&6qMtCv6i#K=;lt<V(1#1Y_z@8K8`WmmH3fOmood<X^#EZ9h(SR2fXc@!)GweUWiy>ZmgV#_64>e2!yfnf~BfK=iO9Q+#ie4J=r6FG$@}(hP8u6vK'
        'e9=G!>^#BV1HLrmOQZ0m5nmeer6FG$@}(hP2JvN3{4xMAg8(xKFoOUy05AjMmqC0P$d`e98OWE}@-<j92$<OdHqc~(od<jw$d^HU8N`=?d>P1>fqWUrmqmP8'
        '5Wg(I%Oboi!pkDOEWpcd@EZ7hgq>5c2KF1^Wl{LDF#EDFep$$ug?w4amqqiVMSR&UUqcnJ{{Sxw@Y0f(T@tDoz-v{m4}H8Uhu>gPg+mn{RRqwc2z#f%6$JY|'
        'h}XJC!y0T}iyGii1?)Yc?i1|);G%9_gB_1N&l*+0?lW{gL+>**0EfXE-cZbk<%}*Eq?i%Kj3{PAF(Zl@P|S#8Mieuom?6asDP~A9BZ?VO%#dQ<Qao4#4FE7^'
        'h%qCK8DY#@jE5?q^BH=dp#cEJ8c?i3DApT@hi+t0g+&z(Rd`ephDMOyP(09BQn1?uYZ%tRz7y>HFvS{CtRcl3Qmi4x8d9tw#Trqp5ycu&tRcl3Qmi4x8d7Xf'
        'MqyAeHXDxVuzav522pGf#RgGqKrA*JiU*nmC^nE{11UC;Vgo5Qh+=~%HjrY2G71ABHV|S1AvOqNvxRu@66AY^&S&U-h6Vr>TST!1!Puf;Y*8?_2xE&dwg_Xp'
        '!FZ@5g4PbF6n2a8kU<!l3U-}f-wAep7-I`DwlEl5$gzbSTgb6R99tBOEyCDtF&?Ub&S%(vK(PZEg#!>f1hGR9I|Q*q5IY310~v(_3_BQ$9gM{eQtTkb4pQt;'
        'EOrQD2O)M4Vz-5O$cxYb3=P1@^}`H1xVm#N7CT6>gA_YRu?H0U4aIa=u0gp$Utm#%LlquXz)nQa2|%%j6njXqhZK8Av4^qPZ!sRM@u)l4ixJf@Gyy{s40G%e'
        '#~#IE4>9&zjE63P{s$BXKyd)EIDkhK0Z|+f#Q{+q5XAwc#Q{B{2$13cDGre004WZT;(%gtfDi{5j02=NK#BvTI6#U6qBtOm1EM%UiUXoJK#BvTI0A|zh{X|Q'
        '6mf&`zy%gv;82A}6|fT#bOKNuA;l3=93jOKQXCP*5mFpcD2@=~2qBIT;s_y*2;zt!jtJriA&xMkh>+q4DJBIl?kgBoXm~F(sE8=2d?+Y=D5!lXBz`EUekjQE'
        's)}$G<0@<gq=6`yV63Vf>eVpTtC}Nj#kOE<3&yr!$OBMA6ry`ogAKtL3C2ty!U+*h=rJ5^rM;m`47|j`8V74UtiipBxStBO8X<l}<U6AB9g+F4&WD9Qf`k($'
        '{D{_fMC?1F_F=hir}qtBgAKvZ5R8dnj07SaiGBoCKVlffq3}mg`6DR(5!C(&iGKvuKZ5cfVf~M=07zH?BrE|E)Bp*JfV5Kq2k&;ot=JNXa4ZB8R00V~fdsWc'
        '!eSs{HIT3zNLUXf4SzX9gLIpqCP*5nDFj79f~p`vS&%f0;TmWvq#@u~8YHX@5*7yutAhmPLE7nqgV%U?%@MCg>{f-Vj=;dE6^t#xkOzi_U<?FfA`svPg>Zw?'
        'a0B@^FoHw9kf2~lP%$JV8Ipk!9IJ+eWkbTcAz|T=uyROHIwS)LH;{0H3CHpwVf~P>fJjh5Bm+Y@ln@DPh=fH%!YU$R8IholNEU@~s3a1U5(#RF1jR&xY9d*L'
        'IFb`-rzZ~ehOh+?;8;^6EGm+PfLr+Zge)W+>xzVhMZ(G=VQG<|wn$K1B#YB<s4o&07zrzkge69DkZ`0j5|kMU>Wl=1MuJKsL8*}(BHY0sj^#$$>5W6TLx^L+'
        'k+9-OP;w-wIg*2fW6_azs^g$ru_5>f43Gu@IF=p>YmbD*N5bkOVfm4e{zzK^a_9;T?`2?(g*6V=cvurqn<MU~Lf4=ej-^P#S|njHk~{?5L%==$ooNq$X&UR1'
        'gat{$iX=fvk~~hsp(;sOmL!h}$I2vOX_5kr;YgjN01*%9c{mg(2`ZEXB}zgXB|(vruu4e*hHxxX64ogR3zY<wN(zwh07E#IDhX?qgvCn2Y9&Frk^+2I2n9>R'
        'iX{aMI2J7ltCoahON#JWAyh6Y!Wa(4OM>bpLHUv*B0NIEBaGo#!6YnU64o#Yi<kseOp1_jC}R@VF$oKqgq2LfQYJwylOm4c5vM6w(4>fDdBTb&VM&vbq{&Fq'
        'WCipdR&W;#lr$MinhYgPR_IwFLrs%+n&w~);fokoX<UWv0CvPcMU!`mCJogb@oI!_Rq!IlmS9K&V?!`D1Y;uBfDiSTF%k%HxK)wSUPVTm6&Wg;3>8g=iY7xv'
        'lhKYvhJq$TL6fnd$ym^2ENC(oG#Lt-3<XWbTNfECnv4}q#)>9mMU$bT$#4fFV?~qk9!4e<!Wk=?d}J3R+{VZVa7G~<Z)C(f8Sz#|yqA$-2*=wQ8HVs98yb)7'
        'Xgso|@yMP=yr~iIYCN*7k<mhvkL+tava#{V&PKeok#P*iyBm*eZ#=TU@yG^8tY|XY;>a5A)YS-axXY2DqRCLvWT<GeMloDN!trKD)@XwbV?~p(qRCj%WT<E|'
        '-0{eG%Ohh+ld+`9Skh!HX)=^F8E$-JsAw|Y`p8()WGrbimNXejnhdu;GTQ&hP|{>5X)=^F8A_UrBuz%!AQ>x~j1^7BiY8-4ld+=7P|;+#8<O#MNXC*TV@Z>-'
        'q{&#)WGHDelr-7kEX5$fhq0u|Skh!HX|hFxqpgt)6-|bUCPPJ&p`yu9(PX4(vV}3+V#Kkg$yn25tZ6dVG<m0K(ol^<odPROENQZZD^09uGFCJhDw+%xO~#5Q'
        'TO7l&q{&#)<ZF`V-uq4W-V(ccNpJtM)A{-JR}!C{FGq{liEaPd<5SxxP-k?DR>hjVkIuH}I#Y>S^_D}9u4QgDrq(=@$&{#cRBIqx%IW_5ey?uZ$cIu)GaNl7'
        'm-_b@+hD21?76GSWvv}0ZB+<T&w*TSg-ez4W`f<_b}^g0ZS(yGCm#*FWV;r0N#5APS`&BNl<usRFRU(S?G)7*y|k1vn_M&5)Hqx<c;4QQ+mH9|?5yu1w@@5A'
        '(ly28ld~nIuA^kd9-O<-x~@<Qsc`I6@f1le(Iw}mPp{tATiexruU^sn<^TN6SHJo7|NZvYzyHNwzkK=C@BZnlU;e}I|M9=S_|?x|zWm}pe)H9D{`SlN{N?&X'
        'FJGp!vzd7EP3vE1J8x<7>DlUy&aDQkjkBb))jD``wWjRID{CU>CjZZ|QYeWjbza<HLeNHBDwfr1*UCS-J?C{STusK)aoIGbbj@ZJm1PryuU*cTx>&7OscP|c'
        'mx`_8lU7t}xj5~(s$5caq_SqdXH!=1K;Ab^)?GHvS!+V^*;`kd%cNAwM81+wIqK?yfX5VrVAd%?MZC?HbIJ97?GZ=KFIGNVY}!MeQzlwrTWjAL0kb8iY-f|Q'
        'F(=o8i7nVJE3a$Ubs^T!QqDbD;^BL?XPQ=T6i<`!t7%Wsrct%}TngLhJD<fwk%JYcbnz|=vB5DrBhAc7MN@1MyOFYrRd6X+U+&kavw2&z`P<d|p*Iauo|6;D'
        'q};`ll=nimvssI+Ok%^$H-RPg?@LeCIbAaog=m8OE7xl7+MqScqneg!>#yu%HO5ujtVEM8yO>L-Nq4cMz^P{OP_{lL*Gbf=K9UOF%3oH<_IKu4g7ur7IfO}L'
        'Tjv{VlS9WgcY=b6M!UeO$rv{_NW9e5nl9_w1R-U-3_vcrbM79EI7?-@Zx4x~skTO%vQ<g1dup3}w=-QcrnnSzR83;I>&SK`u*7$Pr=?`AzOy}Qn+Un{i!HH5'
        '%q{i~TKey+GS#T!oJ2ZTbCPIcDAXduT+C8jA;Bi~lT=X3NkpK#Hls~iS<c60yu8?tGF>M#nzb@pNY`~%iM47ul&(ma3(AU}Y^Yt7Z*PUfg1IWCwM<u0jB|IZ'
        '^ly@Xbuk)G-^yT~%`Zla+4;P*ZLskw=A1OA*t(K~Or<3T=fy%+`5LV$5@f0gEwFd&1t*_b7inn|>(QO9)TKA$$#~ZcYZ9f%Vw)~TrKzi4;+#Z1O+=+ga$!3a'
        '1zJObj*&1Vqe`X-Uy95bLEX0*qxMcxpzVNWF1C{ykWDa7D@R%4tE39CgsvDWnv9e2Ce87>lTeeQgzP>jnwDF=^IX}rWqEylt|ZHnW620{tW2uD6<usLBoqm+'
        'U367DX+~p~(4yq)tC)$qpc6OALGIj?S8eucp3YuNq$@HN<oSN+EnV&`Io~9VbULVD`oBq%3Hc)lRIAo?9VfCOR56d_7lv)|CX0);euze`OtqcAYm$6Z8l;@d'
        '(aPY_<aL&>@}|i6>ZBn~{tDS8QZ<H3R?<-)B*UvF#|LQ6deYpqhpmk%Qqxu@XH{A9M=SG=p`5%HvShOMVw75=_)=z5XS6MWD#b`n(y|9=&tBXK&1Z@KMdw12'
        '08?#DO6GFvit|ZwtWJ>iPSP$(W+>XkId#@c(w-!>*6l%BlgHD#g-2%VDBq`K+ANY7h;JnSbCOtvE=oEosh1>(wH0YlHAy@rX_!j=U}Kp?^MkafKOJJzo+t~J'
        ';7kxNNvh?!>d<+~fV&(EbMC_sQ*$zdN*X54j9CU*kk}(ZC}&m=(4Ng9DqDU$1;ZuDbR^52E(PnI5o~4pQbKNLS`j-5QrbHi?Xvpl7eiLoOofxK;m(=OtNFMN'
        'jP{y}#F{>_5jK@6suc;k5|71PGF!8_iaJT-r4hMxlB9PsVJJ2v%fKX|`>xFyPZ#|mFQa@uo^0W<NoEHD)CVooKro$g{UjA7!zi}5fh-=qE3U~@EAv>Dk?-Z>'
        'p-;4AX7TrE%Q8(S{b@9L(%vlEmL5tHNmS~ZEK)*?DT%3C?D`}l$coFw*d+1D%1J0v5`JXrlsF!(q=u$BWA5Id?R36B)PqdT#w&4B^PMCRvT~C!tb`#g!`X*M'
        'ii?bPX%hQRCVN@8%U@2GS$$@D*T&4w+M1Zf4xd&>>m~Shf)}F*uSWMl&t;RlD(#arB3em;x_)S>e(CMm$b43dPO4RDo=mF!iAJe=h_<bc$l0c2A<7gb>8Q4{'
        '+LJsrcS>d_C+4fNtV>!^N-XKK#ODxomM|r&i>OGFS1*(D1GHz)bG{_!lD1W5u&#f+L9&7nW+nY-s!4R@PKk@y`TjJX8mP!}&+4vN`O&%Z0Ij+1E?J+m*J2q-'
        'ZGtV1G+X)dCdrt@yy#po611~2UDukmEaS}e8LceV#ga)qNQ3tCRKt?-$(Kuue2kKW+CKM^*;E!fRczseu2LmWW=YqKWCU4}EdGL$b*ZEycV=4_H$P0T+UUmO'
        'qDlA-vcl@0kQDN=g!0lJVkhj7O~wjHz3(JD42rr`L$xtVQF2T<+!>#FTc+`3AW93Lk|_%{vT~6WR0g<;K~|SCpj7dVe81c>{i7)v_!36FtO#Z8Ze$shB#PfT'
        'GS1JZqe+^-YP(ezE7fNh!YtR)T1dKO3i79VN!2AumVB%Uw-SyeaqMcy62-eFwyCZQcWuYwe7rw_S~fEK$Zf^oMU_yr7(^0hS;<%<;jbgpkFd~*6OGJlrpQ<~'
        'iVCH6=NW5toZH3dV8u0WVx?{RqrA*hRUAM$hAd%G<yyrXl59A!m;@LJK3d5#Su#e7olTUDqgb*e`L|wgeff+3{o;2&leT^F^S^)j@(=&=Uw`=3zy9Ih{_f?='
        '?<y7e<x6EZ1AaHLKFs6M`!>t1VcIlq#7Z(&8N!=ZrtBnA23e=Jtb(pq(v5zlBMUPpcB0aXm-$43mMz&xM&QU+)5*d^I+aa)pjPfZFuywgZtGtoD9c*41<9;i'
        '7MJQyQpQRGBuk9%pV>8|f|ocZbDSi$#mXSjUKURrZ#@pbu8CLh?HzEoYa+=&l)N#>;#G1GZ)H-ZT1-||GN;NC_9b(YJWIP0B-pFgFQH^^6nn>3AE=4jNA&Bn'
        '+P2{%3;!}0WW8Tg|D`esOD2#cdRQ5yGBvuC`Ue4&CBVocrB;&oAvukt%aUi^>oMaxnypSH97!rWo41<)I+nznb?w(qotE~gtaShAD6+&CCrdufU8&Y2B@6XN'
        'jm41Ji_=pe$yM*#yj7bPaP;QjSRBKWbeAI0)r$#(_)QjgvbvLuS(cq9bbX=|e5jnASgwVvlFzajwGY&+L62Hl#&NGMG?rNA`e!@A%8Iy2ZYAqZ329z(cUhiG'
        '{0YWXWn++pFHopC*ql#qoHCedI$K_oc5;y!SW7q%KsjY)SC1Yf2hJ>O0K+m5hGYaQCNV*9l4*J;(~=X@cyrbJQ}O<C{HCoF#cN;jP^0>Eb^pou&3HLlG#Q$;'
        'KTc4h>Q1U#zLvCbRm!^)I@^y&vopDJe7TA=quG3vrfG7ql(l1f*UI_k*u?#FG`n+IuJqzsnTb#O3}!7{^}X5m@wcz3f9sEa`h$hsZ{QHg^(l;l$9uL(I$QKv'
        '|E^c+Q;M$7k75*$T2gLz5b3LPSx1dGBW-tb<@dJ`?xe5&(8kRfp{Faxr0e5XW9j?ov+sTOo$p?8+e?1Sv^-y|juzds-c}7<*=TowB<<G@ongAE8tUq%>UQUu'
        'Za#dgQ%yIY9Xi|eYYyu?cEsq>gGP@WH#&6a==#r3Zy4h66x65O+#~0u?mYW-r>5Snf5RuJ!gEvyTZ@iN-Bf?w$*S8y1kYF9eBkIQt9zfhdDiNt3Y@sQ{q{fh'
        '+|@%%oDLm>tTunH4d%sE;?V2a@+!{#{<r`9<<I~9+uu>jetW~JjKA?42_kasD%O4a>T>tRKVARh^Zj2?*dyXiIy)OrUyasBH}7J@>eng0^=I<m{{vp)P~!'
    ),
    'solutions/I006/checked_primal_001.json.gz': (
        'c-m!_X;@R&*2fhh1QWsuVF>d{7{sbEpa#NV5)vTFAgBeZ2m~mVK`Oxk6~T-o4scL!i40dkF9e4&s3>5eU<y$|L9imAt%w2R&@w8N;oW$j`|17iJ1c9SWdEPN'
        '*81<*okF8W?!QjbS=`T0+{a6arczxfN$EePE)$n@{_N<F*Za)9r&~C6qM>%-h$*I&mBD+EvAoq4ZuV@tuT#I_d=2~eEsslfbX)9+K743#q$e+WVc}&#bLQel'
        '#^(94qQ%VFPdUw5|MXNa7Cz0)HEv^M&J5gXo_n&5aeRXP&)g2M61^~x7u~ct(w;pxKan#s@?>!_GvH!g^zqGE^J84Qzuqn$-*(aN?TG*E+*$^sXC!=Tq-t_('
        '&+*KPyo=*i^mh|?=H@z2P4!+|@#vrTQ~Rof_nK}*{`ph*-Dd%V<Cb@h=I@Sr8@4|E(fh%$J^2L<9~;P3hprVgzMV>)65hEt6k3%rY?>ElTe_d)KW|#)n8&#D'
        'WbtbAWws>q!HKh$*A*e#&zWMjCf$l<Z|MxPc3y3@B~t1BOfX=lRKC`p`Msv?+ME984@Ym!-iTTVezcghw(5`TJ>$(Dj~c~4Mehozm@3dbHCUFoz63(_HlT&!'
        'r;f~{L@;6tVkL>#r;~)%V?hTAL=H>61;vAIdJO7?LT~F;Tu9Zpuc>+1$9Mi*r~cN5_Y-JJWp<TC2zg|W%~q`_0q4BBQBxceYUh&9+VYY%QhxAyo<g1+ZRc_>'
        'EV^G)_O@z3Q#MsVsP$dO{UefdVzSd04FZ$^1SY-5)A1{wx|xTDTr63avV0S&2uAAa<vNK)Ma~(wJ3s5mVekki49W!ysYUOMibA%3ik%j&ocWD*UTt*f(v{6g'
        '(~`5Zm*__4&mW)Is6<MVnOk1EZL5%EK4f5@H$}~{Pp#iK(KX)OufaTGKU#`s0|vZMCvJ5Hptu9~R7(NWyKll6RaG}L`=9kJ_=h5MPo`muBl^m|s4`~1#&M;#'
        '?udbKHsz+bfsl9nrng~|_RENYbN;f?cOmxpt__#`d@lXqb4JB{A}rjqh_c!myoY~@Q+8?Osc`GUb3~`*5?=4A&u)82Yuj%rh~dT98?QA=5et2VXCkV1R^tuL'
        'u(Y9;+7>^iYDdLw6}vZoe@r-JE!>Z!_6swRLjcNu5;3hT%cRFED`>seX2Hoy`r6`J(U0_X#r@mTqug&_)cm?XiP0%|eJiVQqBXJN^12bp#LJLBB1Z1*Kg#%s'
        '7KC)kb>3H$xOWAt;RvJlkW6-2WZz~vM=)$ut=BG=TMAqH-@%qzLJtkC|Dx*-%UxZcXw_$e%3-;Kcf_Kpo-OWNMu}K7*>m`0-{Ror#l~ljpaBle2IHH5Qa_n~'
        'jBozEud41+8)bW{GCyv##3AcO{*JSU&wjaGey_0i6>I3ZG2QOSD*58>5W3K8JM7;@#$7L^kXtOZWD^j?mOcY1v&q6uEitQ<r}plh%KDywJCxNR*MF}p%Baq5'
        's9E28hDX4KUfjE{jO4e6O%)%I25l5~Rm-K-MMRmj`X3@XM>&5~CS5o`&M=T>tRXM%vq?%ad3@q*p?E_nr@!^P5PP`Ta8qjwJ;a_^jM;RX{7KjGkY~W<761Ba'
        'f4)x3pT>ISvH(~?rj*8<ysHvA4;f=_Y<|$75?TxyWBHG5j9$YhWjPsLp2af#P>xrhnf92uU2AC=$BV<hA<IDPfh0%dOtx)hnc%;^?B{;ZBtHpg>OEZLNSxh`'
        '|G4LA=@q9^L+AX)?tZalz0HkvN<7prwS0ZaMv2GvOA5ztxeN);?k?E4Yuh`t0OI<iTQ9x1k%tlz$wDr~=0Gcr)BPb#?I{^d+;u!V7Q#+Bkv+P*9wHQv*D=CT'
        'vB;n-E?ha_v&ypU`65}!a=kE$5?PcHunDqYs)FRv9U~=**}uqTEcXK~JO^tjD#*p-e4pVX-6ZWfiAyObgosHJi)%{#m_+>~u_&$7kE$^0?G575c6H5q@yMvB'
        '1Sek1Nrg(VI@Z{rT(-qoL3XMM`HLKDjER+PS=;9ni^tZ<Bg7(lEZ#^Xlk6isJlF5*t_FF-T6qMDZ8OkLHtT>+#ZcL6%UZBCa=jPq6k!WCpWU7)Rp-Ci$sSgx'
        'X(?p?+#RO*_U)A?)$%txeTRQdyGrK2a^Gj3-_r)(<Gl%#a@ihe!2vOws376eVx;aUP%FsbV24Q#7h+kHS*SD_ilA~d3xo>xQdyC$EvU4bHN8c$fQ@P=P}KFT'
        'E0(b>(@+6W5($)~8R)xkve7w5jk@j1SlI4#&0Q7by(;$+2#4;zl5*3t30tL^okB~CV~>u!ab-<fyHN<7Cy8&2S(C+^DDn$Ob1e(n0)HW)T<7}Gx<y$jDgm*~'
        'jSPOvsx-zPITN8Y?Y623SySc~%QEQ}?S*_NVcRk<-YCmmMmic3?raE>$g%9Bkm1=4Q?R89?=90y;~2HFth+@SRR04*ATY?8-O71V`G)2@+>v&T%-7uAM_AJO'
        '3{U3|YGuXlsRubY>pLFgku$r04*Oh8OHJqCtnPTm!YiJd=%rmEjH86~Sja#lV>$OW$~L1{gsNbZl)x+qqmgadsIYe$g9l`r<@)DTs-}>DSYsS%TOe#1mCMbx'
        'Y5|q!h(P6Wpz`htvKi>}h^4O2$@Qm%eYU3C)<?WdAIj*3=xJU_K#T1rPOx>JC0Re$-!OloEv`{kOtWpgSUGZQ>@JzM9bU&H=$Ffa928_4n7ckOcd-OanJj26'
        'NPx}U#iG?ikWsme?WG{&rX>w7)?mESWO|`05-|{;vzO{?-P&T3hSuMqa<t~)3&4>M_l@;afS}JeWOu&hYcjsY)6?%=l@-&YzUAavSA9cXl^brFuiL)nB$1wa'
        'uUwY@rY+h0TDu5R>;7ch%EY?Z>aYOFOYmU{%f}!LpV5<nmKNB*+P3Q`S{jzR+TY$%1zpDDrtjVG^Xk*RV_7Fr+UfbZ_ezOp_ExV--BiXhak1=%PlAt-?`c1G'
        '8QBjqx($E>cx;nR3T<0@GEQFc9R73cva*ddl54j~$X-gJa*92(Obl@J!*kBY*8ERjLU%Tj+rjeNPK<qfZghBErq{#K(<1L&qa)Nk2T-k<-FO3npTCpV`?pcG'
        '*y6Ii$yEIKC|crOng*MVpKcRGDmLi}dHuve=Z8hbZA=QsTDOLpj#ZU4bths~L;uO04B|>E<6tvQt~^5K<rGVrK2eig)M!gR{Box)^~jCO&vpH(4o)Ba^}}sk'
        'v=OoC_jm7?_dNH=@{XBnxZoYL(C{E=o35s+=;hQ#vo~;1ED1`;lW-K?W@O%Ugj(DeM<N__*ktBP8jnzOyqPXEAD(CKnFxg!jn5nJ8+6tNwfn98KyS9Hp&m<7'
        'wbE>@>Z?oI{iq#wRu8Dz)*SX+8iF134_;G*`#!HYtS&?_e79Dz(qZIZ>w*%Rt$ujCrYJZeuQ;4$(`ieuO7ST2=109~oy&jo(2W1fG4Srpf$6&)qGf4#G(qi4'
        '4us9~se(wc4~mapIgk~3rL4&<De{U>o!tbB!XZttT>ppHVWHo|Z$|t5vZyfPhvt3Pp<k0>;4ohVVaD1szXAbBQTw9J4eOOFT+<aV8d8`Ek6m}WWp`L7)KL!i'
        'Jho1tmGu9c-jU)_=MB~mq#n~yZ@&9;x`UVSp7xU)NTnQFO3nN|jn%OFIWV4#Sjfcacs-x)4~_<0-*t!u*Y_9Q3xb{MZ^tZTzQ3%vU{gcQK7hJE*Nw+c_>Y8z'
        'YQk^Yo7aMTJ+e;yLG5c3)0rEoV0j36dhgIui+I>#3Kx$<u~9np8e~A}bfwUv+ne;vx^DReBuN|cSsb#XqG6S|(BpS+Qg3hlCxZ(b#6~UVq$`+kmo)`>;KjYD'
        ';EE06$;M8IJW#=O@*(M5Kugf^WRsw%I#EcUUOdUn36aDom}Wwr&Ub^~Xbsgqlt36$ul(!hLQD;UPNodEqG};5LG9xj2wOdX1Sv~`UTAKilYMT{-v$pFJSY#&'
        '+=iwd96sjrbLECV2(dvnv;PJHdx5~7wx(5_LfU6<Qg<;0x$lLB^aWIbHK!HDM+^vRmNN&|FNFlw;?_g3ekD~DIoyin=VLdheO)`?g5BWM>d{h8gn2!JeoqEc'
        'Pem%26d)C3(ed7BzjeqIY<`<*=1@e#HNnp#hw@g`Xk4?`$~GM&XR@wW+P}uc29+2@FP+yHVMzLS;@faf<e|n-LT>tt`G#vQMnO$0<<)Lpw0Iv>t)&mI>PQOL'
        'cRoq>3^`e+C4(N5HCb*CT@|qgS=rsbQq}tEGf^!WjazZ}WW%?p*wFWJE4JgO$G2VanXA#MfwHeNDJr`)5U8)etIE!%W%TX3BFx#KBGYIjSzG-@7@7Xa5m`}L'
        '9(-y&degzkOqQ~8VhH0JWJ8RG5>sDfuSIXXqt(?3va^g99YHp`An1v9rbCCFZYebzd!_8viR*%$qeVhI=2-aOU@Mr=LKOu%+{d~uo!M|ys8u|f7>me37di2H'
        'dKZ?uh)hgC<S`1C*;$g_cWCJcCfpx*dH7w``<?b5b%dSv_VCgXIYmRsTK5^@&K)BU%t1?qG{HT$<l`&kn*0D5qth8@4<~OheCkLWk6GwLi)Z5OjWu~^0{c#B'
        '+<d_CB-@*Sk30JYG)8=$4xKA);@ftELZ_PEX5!A0bm(Zml9(H!NCgAO=PkISr893}q9*TDjEq6ylZ-Y-A}RfsW`vOwSDEnhz?+)NgzaZGVn7x9GFewEdo&oI'
        'ARD)6B(eYAjFhuO|FN4x;d5-QU0dmca1s=Y%)|I45SCy9hK7Nbd|*zCcJ`Wge+INdUM`J&s#@|T&JD$$tFbzKQn~n@S`x|r!>}IA3|Jw?gB5J8l@R}ZUA>i%'
        'r1L@$-wO}}zFl&;Gec$Psb4gvc0@|jJ2O5Qs~^`VjACaW*L-E=SC)R|g@ispd4iWVuXu0UW&H1-Iz*H5T#kb2;mXr_hn5&zu{WJ^L|*2fJgQ&oxt+8y$_2WB'
        'kLLl;XXt_RAr7wAhPgl(Q2Vu@_P{o<!>w~J5cY-OgCHKvaT%CnuHSs>^OAF&)$~aqY45o5T1i~zUgMaL#YxiO(!Z>~vN-W;{FTLf{cZ+~dg>Q;JGAuEpJ20%'
        'zC@h{(j-g;19<*I1X?l^M=~|$eUwD>;o?c=Q|GFteJD|SN3whTDB8m_AI|`zpn>UoF}ONOkTP6`tDg1)0<CJ4Im~IlZvySCDyhf8RWO-`V7l8`6o+5?|4!Xs'
        '!v5oL{{Ca0U!-?L1Mgeh?%58OcL7FL0NQ;e{FNlHpwi~#KTTiH=KgK?7uu*%H#xeTwg0Y6^zIEAD$hH`RcxmC@MiCFB_Lr|yS!c|iCj)M5|TWT3D|-RU<t6l'
        '!g=>^N08II;1L#8y9SUFznEq_3@(oU0vH(IQb<Z4tsoH(3J>yYEoeDe{GTm6zH%wP`ZZQsB;vfErCi06`DGR!(k#Gfow0Kh9ivVN;NLEjgwvv1awe>TS0QK@'
        'wL!cOmakK)tU6K5{6@R%J!*UCkBng0RFem6odIlpVH7m}<@5@O>H!+;o!WPv_G=FwL*V)Y&$Vfx3Jy5jN4X-WkLvUFgrtQN@jb8BWWmpST_$zw%X3TZz&v2*'
        'nO7_0M)kowuo+0AmN+Zm_Ox{wp$gfCIs#2~z~~RIMo(8c8S`{5$d;_10IWYmwq*UD$cCks<2!BV>4Dz2h$jJOki-LL_`KAK5Vl^AZzd$|MkK&K%!Hu~`RBF&'
        'Gk-rS2ezt*1kBo{&4rz-3z)d!LU1PkRaf)>)LF3^P-1XBiVt^Bx=f}k^p_98kP{-}DwsGh26S)>4Z|k2x*!--9m8!0mJW^s{+tf(#&%!uAELlhav}{6w)O>E'
        'o7aPzA9cSDHh%!_2nRNnZ|88Craq2fsp^Ya3m<=6z${y~xTw3#|H-Sd&iZA`{txZLVE6'
    ),
    'solutions/I006/medium_3.json': (
        'c-rk<OK)7sb>0W?e;~M?k?Wj#C+jS{7{q{=)}T>Ux31K7tDEj_$|4Of5(n8N2m)l000|5~0ywJ#*#+>ze<m{?|BIa4FH*eqap)E$wX7iqL$T^UPM!MBtG;`0'
        '{p4GJc6N5YTBr5p>io~o&j0FSJ$;d8=bvoa7x@RZtfw#Q<Yk&&Ryn}%6QeBqxcdp)179q<I+KHz(==ZX*I6v5&!+P<n|$`Y&%X2B$*R=3bS@_AWv#o5ugc<L'
        'xa9d?zDi|%)-RT4>*w`sI={G-zozr)x}J5@)p|M2m+R?b{ugKIY?WSI%xZTwT;^=LI$O+VS8`TbA9`+|vAfa5Vm2*Ta;KjRe@ergZvK!zUk!hLs-CD%Zkkw{'
        '__Y>2KFExl?6}E|F6BopVSHK~H<4<z4Z_pwO=IDyAw4z3r-uCG8g0JO)))jeM!}6yFpWfJ-W|4W`spY8$>YiE(|0vG_lie%xEd?qYCQg{@$j$4qrV!>-&MFf'
        '30LERUp1!him1`n5Pvg)uitYse|MT1@;9dMsxf_6jp@7EOy3>VHU`0sL2zRb+?WJz%mUkyI(cVBV=(X-4D=8%@Y}?~orB&H815eS9?`&$3kDv8fm&eDV=&yk'
        '+~{g=-!nWA4SYNp=w!e^Z{IWU13iN|NigtR_YCg|40m-qhBP;v^Sc6rJrWG>I!w^xV&QHZ0s}n^3#XkjJPZr^PX2g3idWYoC|r-lxE@P!J;uWISd-Udqq-jD'
        'kJn?1x^95sx&emk1{kgzV7P98;hIKzyl#Nuy5ShEDU45TjG}>t>joOGc{~ZM$4zG3)R+ZsjDZ_t;LvD`V>GC(EsUYXV`$yIToYUT@j{CqhOE17e=^WgV`w$K'
        'mL5Zk-oMx45w!UIAnR@$@>={Lr$vtnEE)sr?wRk%X?@!CTIL}E@y;FIzSp|bG@h1m)%5P5#ScQ(V>>N%tkdGR?z7s+vPUB8oqMeYvQ8!(@_UJf4W~sX<g?t7'
        '$fA!o96m0zjz`wr!`@>&Y-U>iG@TZm3bsD9B>se;6+Vz8{+s&ngM(Ilh}WXigchGpeMn<y(fdHwDFwvM9DV(=);q5d$KYyUi%w?2^nqTB-*$c2f>xtId>6o?'
        'Z|cK04~Oq%9sbmlc;aJyRs&n~Cs-l!(d(rrvlRcx(E9YDOYx*na`B<DVEVyTi2T+UOdsmF_&xb8^N<qp6hh)jW9$96troUUDJI$@>FHBQw?3}r2X(?vKD4pr'
        'PV%XmMofH93lKEM7M(~ge>%$#)P$D*K)9Z79@zQ-*R~o<@+Y~p#qVWl>w!GtNA<+kgE?x7M>?)kSd*tyUV`}W*0&znZLvDZbnA3tA{|>MepE}R?T47@I4Y4p'
        'lGUv@pc2*Fe$<ptWpS$=5&7{RkblHAdG(=@)cg@;TMu59=eN2l|FJw<LvJ5ipFV7Hi%zFVWb>i$)E`_X|DIOmALzK=1-2fxC{N!IK98~j!H?^=-T+%~&2bIC'
        'wg@|aS(np(TGHloI5%Iwna;a<QRRR0_2lr8pPSG7ggrcOJ^)mg%f)g7L&KzkHJ&UhR?5^*$?T86NUK%t<goSfvK}zLn5X%ATBa8w#>?sYYV(1hc|GfDnXW{z'
        'vx~Ysdp=#Q7t5=&`J$`mw?~j>)9$YP&HI$a@Cl%Go%D<4q{wBu$>zI6cMe<ESCjgq%c)$r&P$zKEEg{~*Xq-3bvUZNx{#4?+HY)g^MRv0tHY;~qT-twm`&$3'
        '4eDV}H?2RqOx;pMFM}hwX?|Acb(v<bH?9`LMen+Y^1PNGzHcGA#fvnZPd2g){S=hB(fNF}UP||Rvc9^gqV~)Adi5}Qx7U6Bf_H{-N0RkoCPK@k4JXx4mHp&^'
        '=XHHnmlJrvi}Y&pa=Mu9fplY1=Y5*a1S*^1ZRNkEluhsDawGirKi@ZA&R3Tg7mMW<A2;nU>iYR&XgXik0gadI;lc+MttM&SO}4{c-NyLd5VoJ$x~0DJSKpu0'
        'C$H%9*WJLbnLmHc6YN@b`(V><w(VxuytHq&hV~_5yO|Vd-wcvQ&Fw)F7$t#W5*Q~r(C$Gy7%YL&G8ipWb6Cuc!+AoVTs4m0w8IlL>M*Foq7H{TJP<03r*hLC'
        ';pi0XA=ra;rGZ>qbhJ9)*a;5436X72fISgSBUAuG1z@l+oP36}&lXG?yOzwngCvdH+hXw!l8p-)bb>`44t02Ni-1mur~^QfAtV_>k`W|%56R{!aP$O+4=~9P'
        'lZ-IQ5R<&eWa|{D002pbkmNliTeop7=;<9KN0-t&O!By0qZ173u&BeK4iD}f&<PQBY%$rm6v2T5Na{T#TS|muCpdV5qX&@G5Rw`}Qtu(zkeTt!Lj^FLe1;lm'
        'LsBCzX%Hk0fTTf?GzgLgLDC>d8URVNgJh#Uq6+~pX&@vGgrq@`G!T*oLefA;8VE@PA!+uIY|f(sN@D_}VW<Fxlh05CZAcmfNsAz90VFL5+!i6yB1Bq*NDB~Y'
        'k(0DLNK#{P3Y|f4+yIewkH}^Z96VVh8XWx=k*y9m{<e>_Fl<}sBrQawg^08ekrpA+wh^f%$Gj%c&Y-;|)TYCr4vRV*>hP$eQQd6XBRZi8$!!n89)>+|@B~Ls'
        '7AYPMpWyf@po>8bFw_7;4KSK~)~Lgv4mkS^$Io#59AHmGcvWNj){@Cyw@1$a`Mg7ZqurnjS=8ZBhesVv;4=a~L*O$6K11L$1U^IHGXg&Ef#2$Y!>0gypavLf'
        'fbrC$xo0%_ZQwHmK11L$1U^IH^B(w(4y{^}=^gNC+|J<m_S|a(e2svw5%4tvzTN@9Ayh<zQ|L+n_Zs3}L)>eKd%eefvj+~JJQ@xfKSeZ)Pyq}Tz-a1Oqr1T2'
        'GaNp{;WM0mfP0M`zTV@0bcz9~j@bdfb%F*b7<7U~9S(JP)DciebK=b&`3-3S@C^jMfxtHq_yz*sAdhbl?hSPK20DBLk#8XK%^vx!4m9^|hi~@4Z*{=QXE^%|'
        '$KUq%2IAfV+*^cui#)zXz_$qa76IQP;9KDFEx^6q<GwX)f(n5nCpdJ1V{a!q7Qx;k*josD3t?{|>@9@7MGoI0hi~_=Z*{<_XE^r^C!e7L+Wy``+&h4Khj8z9'
        'xTkTuK_^($;ZTQ19RUa%K|A4L6YPN_2e@|-_YV4dhk)-8@ErucgTQxt;I}%U0@}EDd)zlqf#YX5eumS}aQ+!;fDr`R8NLU=_XzkNIed?h?-BAnLcT}H_n@}*'
        '0Qnvw-$Uekh<p!`?;-L%^7tMB-^0?@L*#pid=Fi|htT&3`W|IEevkatrQqZ<oPCB0V5k5_2xtR8fYLUA(l#L62ZZ~8a32uv1Hyd(9zUQpodAI!An*eOet^Ia'
        '5cmNBKOo=-2>bwnA0Y4p1b%?P4+!`H0Y4z%2MGKCfgd370|b6Rzz+!c5qSK#13r!0+jAcg@FN0#M8J;-_z?g<BH%|<+D3@`2yq`F?jyu~gsD!1YdUd{{D$r+'
        'pbn@2fcpq>9}(^&!hM9PPK3aZ5cm-SKSJO~1pJ7APYNyL4?PTfG`g69r&!qIV2_7A0SVA7?l;3!P3lWwB1>T=OJOQYVJ=HSGD~4LOYIGz*%R<d5#0$9S_(5-'
        '3N7?(dLSAYD}tdSwg%BW2jhXUA{Z(H*aYNs37Q0^buq7tiCxU>VrrL=O%Pc4AwnxZbPu_E54(F0y?YP8iwRyrNf8k=3C!@`L-F3j@!mu7VwRU+HB5wU;vTB^'
        '9<KKuviBag7t_52tpXCh#Lz4ln#G>=rACK^r#RT-VNXD#iEx+-UW~8`2<w2b5|CLy`j;4o3P$Tggc)GM6fj{9m@o-UkOd}40~6$d=|BWG?}HV=7!iy$!B`W('
        'EHnxh8d`-0>!bu3VS<z}K~9(;DNGuXV}y8N!o)CPW|%NFOqd%cOb(NVW}#uU(D->E$PbgoR)HyE!W=Pam_cbAE-+6_8m3T~C??Dl6Q+s@a>b;fSs1XCM35~e'
        '1A_%5j0rNv1Sw;JoG}>`EetXXgUtf-#)OGu!pt#Y>X-~P3&<T4B##NR$Asx)!u&B|0+|d976zMzK`TsTa1w=iWWq!;VJ4XjGz$aG!onoVq6bDHn@o^SCdelf'
        'B$Np<%7iFoLYy*LY!;YSCd?}nCYA{^%LJ)qg4{A$94#=tOqgFLOfVB>n90I$VPO(wVG@N|X2LWxVV;>V(M*tOCJW61QO)F#RXAuBkZmSNHxuNW2@=laU=rov'
        '<J1nV#1dwm3DeGmd1u1JGaZ;`YV|nS(=NFk%%L#%Ob#0brk@G&&*Y#{U;>&j15KEMCd@$-CZP$k&~%`oM><D5G(jSoJSr_96HSncCdfq-B%{frSmB{jU_zQO'
        'BTbl+Cd^3_CZ!3o(&TZ)jfrXU&@M1DO_-V{%uN#{rwOvt<gr~~f|@WxO_-u4%uy30sR^>ww5O?6qXR%9Aj$$V)dZ<(f?PF0vYHTEO#zh_0a6y2t|rV^6DF()'
        'Gu9L!bw`l2Cd^tBrmYF{)`W>`!pt>6>Y5;TO#$Xmn7t-UUlZo92@}`^8EgvhaXmsLHbrO_dmg*hVc;ni_Bhz%VNXCZM?B27U0^z!FrQ7B&?d}iQ-sk1Q`!_^'
        '$sJ*^z^pc5TAMJhO_128h%0W)Z4)N93A5XDptqYn0iP6+=<Q&^3Rndz^q!hRr3FKNn<2l=kl$v=Z!_YzS;6<!6n<e1Gu(_BZpI8ZV}_d*DlJ&S*VYuW3RcJ}'
        'SmF29Fu~23;ARD1T~p917&F|g@cU~Dzrcn$ZpIupLynsje0vjd+)Ut+Cnog%CS<r7GTaOqZiWmu6DqiwKn}(D{bj}+H)D>QF~`lA<7R?M6yw*Jna~qZd|<ho'
        '=R|Z4V^uI#1uzTvE;D0}n+cH?j45u$6gOjvn<2%`1XC!+FEzurn&E5Bh~Z}ZUNe5N8Nb=QXSiD(5sy+KnF%WZ8O1%XH{bJqGh?H`6gNYPo9}ta`JT6&?|IGn'
        'p7)&bi_Z8>XZ))3J?}c-^Rn|jZ#&=fx-;gu8FJi=IBtd<HzSUlA;-;oj=R<2;3*#V1SE2Vr=VbgDQ?CTH)D#MF~!Z0;$}#3vxcEUW2?XvH)D#MF~!XXio4yV'
        'A%qMP9hn8DxEWL2j45u06gNYPo6-Bw3@L7g6gNYPn<2%`km6=YaWkU0*+9E6sNiNyaWkg48B^ShDQ<=oHya!+Aji#^<7UipGv>G%bKDF$ZpIup!xyC)bKGpu'
        ')3b~zZpIWhLyDUr#m$i7W{XM-NO3cyxEWI13@L7g6gMM^n=L9WFvZQ7;$}>7Gp4v1Q``(GZiW;$V~U$G#myEyQqGv+X3TK2#nHlIvw$2oV~(3K$IY1IX3TLj'
        '<hc1Z$9?M~*|$D5zWdVq@Wt%q<?G+IzqnjaR?idL;S2lcK~YJzgi=)~E~rZ08e^SjHa_XTFQHe4IH+QKN`^Wr+*y}=XOr{({PsuVZ!RmB38k27IC@Gh4Ijg|'
        '!BUOcbKfPGwRV)WRUt?}2XeU<E}gVj6YSx#tHtbPUEaE~O+FfS$@VqqlDx5nwI=SlD&1QvH|$)_+9~Q{^ra`tY;u>$rploluDq--r}f9TuI#MuBUe!aJJMZ>'
        '$tPz^O1%u+c0`=}P(>qDLn<75RXjzKQ*_C>>hqgVzIXNJx;Ni>|MGwS=BwZQ`u~3W>)-$4ub)2s>UaP2)i3|y_y73cU;OH4PoIAAAHVtPH-G!(fBtfN(9@^s'
        ';$k5)`JxVAMPJr5dvdYa7NB;)YU3>FY_$%aT-T-S$SZ3i=PLitv7=BDQ|i4;g9$;K=z7ttRtG8nXn8KXso-iholnb7l+st5RaBNu48H4gw$#VYdX+jYbKR$6'
        'JDHPORI0f+?YL99q|TAbn)wYy*?dU<wraBOvvJN^6N=B?x>8*xrBWvH9r=`_?pzSyF~uM->y<!7W}7YNlDjvPM<!}{wVAWkP9Ex=GSLdQwf4OcVAkZ6?QK#v'
        '=HzNHu?E{`<#pHheTZGCDdz!MGQ)2u&pd6mrAV{sv-yCcolsrpb17`2?|l{(MGjUlrHgl25E~q`Ga_bADw<-8=#7+Btb$9q^X1Kix>(j#UB29GGO!a!c}`9y'
        'Cgnbsq`VhoJDauW$|N>ieHE}otvDp>obECcg=m8OD|ekaR-i4ECtX^n{d{E~J7ZjDs}*n3XBTtnHR(R~6gYKRW++>qlIz9mbUu;_-pVg4$o5C$S)BEYgE|D0'
        '#@60f)+UFZZSDmMCK~Mmt132bY!H8`J8Sx^yDAV;#)|=R(Y<qTAjCx~>)ZMeADX&aNmI5e>Fr2um3uqWS7VAxK}RK#Be<TdgbEh_F5sytS*wrMM^|Tp+~w6C'
        'u|?D^`VLyg?>l8Wql$Cl>0FnScoRdRD`MuNmf{KtY{cRd1*M#L1UgoXI;&;9oR;bO>b95Zdx>b)O0<xn>#P!MRdXnP5jPi<6+PL|^-=C#3yB7Er<B$buA(UC'
        'c&!ZEkvzMaOy@7fm>0{d$!c-AEOqZ}yoxy|%_-Kt<RGE6#NfPW$SU7OYl=9T&V(A+JN5!6pIH}?w2JoVXf5^W#dJ13h+$2l6j^lB$EY;*ofkhRUQZKIDNanQ'
        'S5ZJ~NT6fH4T)7ri14LI%n0gD#hBDrk^=1wnpv_IiGXZ^aauXb;$J0Ih?3P5Lq(HuVs9dj*S)x!6vbr^PSMm{yQ5=eU)SaN>#>q7>ngXEV53axd@Z`zY)DWf'
        'c<rO>v=cEZv$z%|x9>zv+y|YwN)B?gD9`HR*)m-`7f)9t6y)V?*IWABTXMdN8|igW!3@7ik_q{d1gc7+*Y}*rhR}(6B)>3hi#J)OSnJ0SYNM)s{O*#KXhcpq'
        'm!lQq(d2cOTX|E&zIqYF$*+)IBGtvvku_N|P08>&lj9?ZvkjU%dDz;RB2{fAIIE5&f3y;J4CUmtAWMR^7o~Jvl)02>>Wr35S~BDq$w^xF2=d(WJE8h4{=ev4'
        'ND^S`DwC2}PJMAcNsiSEWWAHLOOhFiHgQh9^|eagBWSCSB2AvoyFGX$T1UB`lCW7MF_5{D{Le{Z75XUYsH9$!Aa=EgK%Gf4Q<8?MG#DF85Y3Mw&#=YNPM%1T'
        'mpc<=mL%2k-09GJ$$<MD3v(Xa5L0y$K_v~7$&6WyEQs$BCzLa*N04W?6W1O;o`T_$BpgY()2Cp)GXh%)UrLbMn_5Iq0x9jCSi4joLosBfW-6R?7mm(so-L<c'
        '!`i!4#McaojbKxmqG}PREB;v2CDEE?s;HMVUWCZCmn6NHfT37QK5vt_?qkK7&R4@uVUv70o$bM6lSBsrs1I7gKrp>=Ly(G+VH7*)K#E82imMW8C60As`CbkW'
        'L!u>-#lL|p>ol7UTbkureX**0^hjwdr9$ef6e*#`ltfiE_Ct~pq~dZhR!Kava^i}VxE~3f;>V+v)X-FC%<%&4!})Df4-%S<S29V}_mV(J<tA=e35K+ovk#RN'
        '7qNB`iG44@-uo!OoRnEZW_qkJi;KEN%<2H2+D*14_&&gkQUtF?4^GczllxBOlQbe)NrL*pwA4^~do~i!x}uY+orotvb=Vd!^^YOjW}mfvIu@dYC`m`Pm1<A&'
        ')Z8nHPEOR<Nm-Y)qLf(DXYtP=>MU+bs*9*dl2<Q5`4Qx~HFLfs=aROaM6iBX-XN(U1hbNUR8_@0a<62H*h$?UR2Qg7xo34>to-R*c?4-*pDwA-*=x~^q&C48'
        'N1CnNyh<`AJ}){Kj5zJAOyAdPEsLGGA)}RIT{M~0qX=|6Pc<wVpWIv|@-a#hYKPoQqNx-*o#?^|x=JT`GE2H<BqPX*r1%R;>QYHZj>fhWH$P0z>f}ywQN{fR'
        'sj!9>l0sfeC@=C5JHZawWUK&bm^;Z1gQ7llp|decQ*ul>91WjkU8m`+;iUzik|_&nq;ioIR193jAl0Q9lq$ZGAIdE=EKP~wiyQS)5lZcDqzp>p#gF!k%ggy>'
        'mX^=zq3U9#h73b6%U!88BwaHF`RTl*>XIZ&K2`;{;*KS8?7NV~i}zJ@)44tzE63_`dOLtxHWGd0vZC;!N+?<sB8jt9GS-Ou>&Xlj7J8XPBazJ%v2~-UP^w2q'
        'tj(UFSCdi2wXCA0efp!k#HmgufN~63+@i`|C$k~Rh7*m6gAwPWm6XYnF;eVpqHG++k|oK1aJ}{AFaGz7-~CKv`{L(+|Mck}{^h^^@T-6Q!@vFA)2H86D)7^%'
        '%I*yQ5Lh2)dGt-ia$7L%gqyIEj8#l{CuPb`JY|qNwPqD`XC>VjDjg}zoal*4Eneb@I4xVUk&M8R?MyF)hYTv4_()RTS}?!aM0G#EMxZRUY7LTE*DO=2dr28P'
        '5<s%}_+ibi8Wp_wF^O@K*cK~BqP-MP93O0lUnk-X_-^fzc@UAr5G8L6QoKqI;;jT_>Way#lgz1Oar=@vNuH%$3F7Qk9ZD#PjiT>ZyGIgnzeK;?@N@4zvfy8g'
        'LF)Z34L6k_ESW$O?_tGCB{aH}hJ^si;$Wmm={gesAvukt%aUik(K6%Kn{BqXok%LXSk}7$bS#NC>u#u>dM)y)tn{#S6j}U>lafz!Upi}&l0v;wWl?1IGU+Lh'
        '<f_Mtw~=WDtv3h9GBGSkcPZjsy{ItAyh(v4)tzL_Qg)iq4~b6jq2ugCb2Vg@e3oL=K9X3?8MRWz@xU%r7GLIuwVhz4BCe8KN!=+f%}ees<+=EuU`(fM43h8#'
        '3SAC1=kq&T)ut|8tY4#ca*+tE#T^JhIb~%xOAnF*XO<eku*AWTjKGRXR1lnGn%+rRa-te<ZbpADv%j9csM|#GwOc%vRiAIJKbyXot|zN1rr8a9(u!9-Fm>za'
        'k```S`LNA%{qbaRA!kmnH=bs)SWePB&92r`JJwgVT<-SXy}cQ8e<|h4K(3XA%*l|!Y>BI3G`HvY+pn>I+e4rHU?taU>_oiX%D1^kbe*M()sXccMx~xGiOQXd'
        '@}s3fGkSmUvrDO?raMbJY=8XyJqQof*Rb>NZlme*4aQ{X(`Qo|`{c9lefFL2-r#ni{MKoGx!UYceM@_LHgKb(!!E>hySKFw_O7cn)LqxZHpSi@{GhF|cgMCi'
        '$o`rgpYPkJ`rh5D@7c4uwR83M=cjiRG2Tl1l*PSg)9u5|e%;pF4;x>58*aE6cT-xl@Aj_y>$d0K8xh>3dw0OSTXo+$=I(~wyDqS8_x|pG?B?BLO`I?C55y>>'
        '0+Y)aeqxkmA9p|DHB+C9A9}u6-}t%T|Ms81{Q19s`#VaxZ||@w_BVYYPDCl%__`<0t`9f<>GmI=-+n;h79w7xi;L;}*<_RJPY=Ff^Ekz~{!IS+fBq0^8~'
    ),
    'solutions/I007/checked_primal_001.json.gz': (
        'c-l=?d0bL?`>iCw1;gBTKr^$E2zRp*RHDgs+!Gbe${|;fv^@a@b4kr9mux}D4fk?EEh9Cx)G}c*(=nHH!gjM7m;8O{_s+cUKhNjfbH9A<xzBmdb1_JR!InBF'
        'sT<Z}X}?B=MuuRqJ26yxO!PW-(SSU;N16CFson9(LAhrB+N$XT&E&+;*me>(E^OspeXjF|YR96YonGlBd%TWH3a=G}>{<Ez+F;_`()^~0)rC&KkhM>f%LZ#-'
        '#vdEpT^e5a=x%U!<@49~XO|yu+Iw#G(DFC>@@!|!+WRv1y({wzYv~>K9cNe8Is;E8uDqK(clPYsH`2xTucl9(Trn}&`*ix~-{11}J0AAbe*PA;y71=nhlMsy'
        '^Tghj63)aYcltu;?!$Q2boFCvgV?kN<n>to#g<p*(Tk|&(+{in%wB#h5JSg5?Qae$3VL*O+-+6$@0P$bf0`L2ilF*`-z&ENaNh5Bd&xrTzB5zV?)DOui_cPf'
        'n%_=$%y;y#FXW8*dkpanFT&M6Y1n%Fa!W_!XKLcI%$CE&61XY#^eKn^12OO8(=CO17w?KK<G)ouXc_+4aq!u)LB?RnNx!Y@g2(4qEg<J_*Ww}V+WwU&*%A(%'
        '`BK~+e69$OAnE8p@FIlbn{}2D7BZ1>D?tvAd>e^?coMKMW;rTPde?=CbX(kkRgw7^J@`7nE?2bA9GWY-map=&<Wj!E&ogE-DVuHcfTVNRG)&!m>h;S_Lh|@S'
        'wtIeCuc3eD%$Kym;DQBSXKf)US7zJ)`W!OwcMzd$$H0l9j|b?%kn<LEt}xNS2^E>ASFQ2LffI*h%26Ybq;~O`Q&Rk#tEy=Hgv!R+cPkhati(2kiKN2Zm^U5;'
        '&JEw-?I}?4_~m;4YY*JR*NG0!<AsmeIZNFq)N@5WG^^a)fxmUj%O`eSKQQOtf!lHI%<9AT_@$@UcIcfO2W5@FyW_xLD~CUHfd0%KfRIkzWlI4<^!D$~klHUR'
        'O5ys<8%pa(S!PJ1K(u_x-e!(Xmh8Ab8uhb#Gl!IA{p2l5wPb%Y$3F`*eht!DXFc>*;GuGuB-S^1&Dbz<BV4p){g#|3jY^g@`zVKjnzaa(pJyURncDj$qooT~'
        'Ar){f1WX%`Ty5PLO0kVXz|_UEH$CR`%wQWI9b@@t)r>PE>PD<!oYt6Tq;5$ZbQ1ZVA4qXW=-N$EirQ3^{t)b%ME(OlNX9BsBI+I#(L1-juMHf8m)#LY+ge}!'
        'qSW^4W$eN4L$p|%M#kLBSnB+saPsyaMXb(kF}I}Wj=#IA<CcaWb%4$MZU>W@A7j~+Pf(ljy8hGGAk4G<L?i#XYiuUt-F~bTbn@wC+V}BxUyXFD=<aXinVmnt'
        'l+f-gT3_N_Vs>AOba~P6w1~RFRVB4$Fwf^CQq++vy3Xk^@7}RxaelFA+u3dP)3zRlwSOd(e*2y1HV2rB>}Qf)-YdTtau&dGk?4K>pZQa3gI*Y?NVY?8Wg#|V'
        'ai%d<=G3D*sgU`xLXWz^JE<Gz$2gR_!82UhJEnM>k*HKh2U6a+()!Rl%ao9EolX?8ieaz;E%|i?vFWK`6X@OYW~IxQ$@hf^zit6KH(iPNi_p16`{eeJ*H<Wi'
        'p+6NyaGTSgE<~EtmjQYG;|i9vfmbJP5Z?*x;nd3_h$yn+wTIWB@<&Az0i&-(=8Qy}eWNdggU#BB)}L~SRNa(>w7Nhv60P^JK;y$zGdv>N&Y}r7e@n0^R#xEg'
        'BAi&`<Hy*naue<2$xE|=hT3m7hk&9Vf`FqkP%vn=Cu9<dyMWYpA}T|i%!*-CH=m88U>uAMWb(;d;?b#_9fxy|VMM(PpP|%;&rMFUHYe3UMKJmu#|-2%0OHON'
        'T+NE_-f&uSpNQvK#^`M`nYiS%Ro;cj!eX`H8-(E&T!>ai7(%|feN36<k=17+TaUctsmK$?Tfm^hLr8s>eKIcywx&Hs`n-1vmtwIxuJ?tJ7IM&ALq_`j#7l{Q'
        'n8Hhm`XM9j*0H{=nl8lcL)dWK1@R3h%o;S8q;OD=O8m`u-=Hq1(u9-g=#%T!bJO%;{d8R(hW5rL68o@X`bi$fih#UxR7KXf*cF+VZk0{Jjdn3zh=u+Lji@jo'
        '`L>)aeaKk5-?=amtD!d~B*)j8iOx(Sl%{x&7I|q(Lmy~EZIAVMLhpDO)N2T(>*CCbMX2fV@ZRxqvO4J)AqDeLFr9lb9o>^TOwM)eslYtEIV}>H9L@APEWN~m'
        'OK+`LPvRbuMf6#lD2&9Ge$}-2J91<7_fBQmFTdU9I3P3@Ii$Ln-*>Z_io{ivdN7XqUOVij+v_FApSWo!4Yj+R?<fOFf5M<~o-rfpyziODlOAp5);v5}q%(x1'
        'd&W4iddscv<HJQd9}!=oe5O!r4pN`0vxwB~BJPH9f;0Pe&t)EvExvZB=P)Yhas4z-XYr~X=9cH<n^LIzU-*Mn(!1h9+<i3j(P2^c24S@d^hmKAGB3j}n_?wl'
        'Gf(etRgqr|7eQ|VQw_QZtNES=5LRCVLdm!oZ<CiU+mw8e$cjK{!I@wbU@1#W1aMyvu^B$g+Yj1mJW0V6uvsntA$r3_^fxVU4W;7Diaj4!OkZ|SKdGeG+zPrF'
        '7zDaljR9u*YP=G~6{gW7EessEbi<u&79=BXn<~FeLp}-8V<%NaD8ov5u0|u2+j1M@hKyB#t^Rd=5h`%tK9FVg5x761CTXfmg=P;K>$(tums-HwaA58wskwkC'
        '_i8=Ml@%O#wrPlhvvXo85^WRgbDl2h?$Xywr@cw+ceahUm+-FI>N7x>F1DJKW$p_CqjyN^d%e{6o;h9`0v2@zi_ps8*hmXWT0A0N9feGzRO3&n)_au2PovZ&'
        'f(UyEt31M<%`(e634^{sE>iqVd@QtwJoph7OyO~oB@<6*9pcKy4MjLPj^K9Q$CE9zKO$K}5nYbEH8Y4d+%%%0Za7xkHlZC|obA<f45w|&kV5kxklt=wobC7n'
        '#{UO?)gUVA)w&W5IhlS83%f86`jb?dTb^4H{lp><tPUd#A1O*rK8e#V@<(Vf!i2}Qjx&XTk_|davdGH-){X*evkJ!#A>gIOcni^2jR#2Wej*EG7(N9u%;kU|'
        'vtqOQB3$m@ynDdf81(U>a5^T&uM4ztg?z}}qMX$7NH{%*p2R>eUQct{Z+l{eZ1nQgn~(JD^H+v@9y`C{TF{oh2})-%Wfw!-n$Bw6*5rIL@2by&4nHLz`wu9j'
        'Vt1N35eRMdS#pKB>V%<(&W49js-<Na{(0A}n4!#3Qi>Lp&M#MM%vQ|Lvtla0`hKrITR|t^iWYi#v^V)zs-fm=1&hKhSE8W~4dZ``jJD$@3*_%|qn5Q~Pj7mm'
        'ZlU;1|G1Zr@M|4oU+4K9Ve>gD>nFPYFoVn7O|3qrEqhvJ*V|tcJ4#-rjWm^o-qWZ*<JsAg&bpDH47((DHgfUR$j1f*v3Y&CST^suU2F+q&!K`%VW@_JO-yOw'
        '{ae0XXb9+s_LU#DG=LOe7N5>i$QGYQD85jcKq!u@UZilVjyPhe0Rt)IUVlp+n&)GmTPSrjKcDqTTIr8U6?Bg%VFE{Aejsj}yX<Oh(|<M4Drgc*r#+A7boLJ&'
        '9^Rs4&bczsWYe!3+*EfvX7+Q#YcxkI-I0Hexc&sfZ@>ZB<ztSJixa=;Wh?sLGE`;!Wxb0KS|cGP3n~pYW-Bu(d3?JZK#Z9}GBP8$RdzX^wVDMoLTmsW(iv`<'
        'rFco~fOGMc=|lWKfl$mAJ76U9%H}-<)rEXo)$>+GU-Pnp>K7DCde!rIVJF+)%i7+h*OJlQ$tHUxNMTf;lx?<m;aax2`O<Nlp5_>D4sANv%YIHpsUG1cdy6iK'
        '$t361-%ABq@|VPfpIm$ufCMw6&hSR5gsEUp>$D6Cmv2QwUH2ZyAm>$qVQ2uu&_^}YGUjK5a{=MmbDnOfu~}v?gUqc$zR*2hf11!_8{fc;^zw6X;aYJd@;R>K'
        '8+M{bMV1Ja2G?<!ov0VOrQ5kyQOaHHaQcYa!ijw7`YANRn4jj9SA{``HnjG#dnITUTtHCx{cwgd5a$fUX$TPk)lkrrYEGcDXm2%#(%X1p5vjQt-l#vryBl{`'
        'e}+JA)Q33!Tc%%Ce!U3a)0?d5%SUM}QW~|xP}^QIBk2WI>fwb=s4#p(#dfs1QDLiL7{0FJzz?`Z${s_jI~6u<1u$RTxnx2Rnb^P##%|i+ghYH%$WJ11t9+3v'
        'U(EB9JVXr#|0!42e37bCm11RuII#rw;E_)SOn~)aM5{8&{^C0C_N&hH?j<+c{eq&4CEWj+1z9Gl`ROwUtVBqKLyG^jzAH-$tzkyc_sh2+pNm$N6_~C;$a>_6'
        '2)<bgQT2e;+pNHI4MNu=M{k>LR>*M;Gz168R({oeHlzauFm?qMtz24}O3JG=#-S<;dfBU$3j`Ah|NJqO>TG4Q|LvvS{RB*8)j?Q_fErg;9@Lnnpu<-O@dbm>'
        '@1r2V`bEv$CpRi9(#1rqL@_oB(m7k1K>;t2tw2{ZDttlSC@hV-;-7Ua+DEOcpp_Daud2{7RtGRl3U^6iQ+OD@vLet}y`<p9TxF*{$=!~`?vo%@jQK1N;Po%4'
        'hE_0vsp3{rGW+~IS{=*)WrV`WR=g#4#`XJNIpsY56NZTb1AqbAm+?P2`7Yxz(t`bOp$5E#3d-jySCQ&>+AlU5lz=fnJ-5HSKAL1T{5{oLE$f*6C2<Pb%i1H7'
        'YsuKyo#OA6;1LPZBG;WlUKr6hXFXHU#0hh(I`PKzWpqDl-4KH7d%Q%C#4e{o(WuJNB$r;FdwMYEqV?|_OuBq_WnDNfDI=IV0i@t5R)RQsH?np)!-@N_ymrg>'
        'T{INx<-6YhO*>N>|CE+WLrt9j+e}LD+Y95$>A|e^L#0t=BZ$agy4p;EU(iOuk%J!D-(y)+_8uVAQ7Y8W8)&ZW_tE*qb=<QaCH}lc?G#Rl@TU_pyk=A-8ynyX'
        'GGdv1;Uu`K$U?-rck#a8qq=tyW-E6qgA_Y~MWWCLVjZnUctF5)Ni!a31}VN9RIdTj4E*n-qClFHL7LT>D3+Lr0S^<@^_d<m41Kiyc&62KwrcDg#XLTtdr)}9'
        '-k7g@ETyJq#P*qDP*6R+POG&w4BU-mbPo!S*qidN9(yp|U?*MO2(Y^GV0A;m>eef{4=nc=ZF{+go9yZf6<`B{j5;G3%5Y$`#Xm;pc$S@CMr$ta^Ib-3SOo;l'
        'NYfAA!5R2GhsS~mn8RbJ0Y%XIa<6*}NVTa-nZ26PkG3nVgeBg3p$0vRYww%tkm=B@`N6edYHdEGO}4gA-P@5e|LKCvUadc!e4%G|j$QWC{ni~D5*(*J{iH-b'
        '3E@|i;>6{<IU0BQl%Z4?mF^8A<h82Yq)$-cCbvi+OjM0sQUo}H)CSbp_MiQV9B?ydyXB0)H%1QP7|z%L7E@6sXrkLb&~d%K@~!+~U~zD-ot~h)*6(Vje_j=>'
        'Nvo-SY9_**Aj`kR8i3J#GA$hw{H}tIzN@hT9UTvfqk)dLP0diu3F>A=x{<^@KCMP;vPRp5Wl@r350=H|&>HPtwt$LO#rYMbdgoOchlMs2^d|RF(ZI&kNI*0I'
        'Vr;wQ$WG;qlXZ3~ebVPAgE3SGWB4QRC{3^fD7|+UZy^-(t3c`-4sw%!IR0Y0Tc%ZKli$^=kwoi&S7h_n74%Ayw^xFnE||!K?j*7l_FA?H<Y}%zF7nyuakZo7'
        '@TXZ;pC}FgO}Dq`x_=SNJCCmv7FuHmvLHcf%~rA^0Ko&qn5iT<E?ZHj3X=m?0GL6ERD4=E*a<mc|C3S_rR&}=Xoj$-!A?WkKr;B0v`7dI6>ZxwU`w}65gKf}'
        'd^KpUK|yh-5s_F;gZTqKzx@LS0{Be#xXK5s(wi%^i6}0sTw*nY_h#s9KvlNFv$F&et8fCDp+oSTsA+-UMEH!S_;V|x9kEV6)>(?4V)#2%CK0K<NM^|Nm7Cww'
        'fu)p7z@n~fO`?EfNG)Ea4k@J{oK3fbwCf4M`gxJ9kk1F&hQVf>_4WfF6d)B+=v4!>TQV5k$z(4-KQhcp3d8B6jf)C>vlapPy4P*n-%<2Sw!)3>$6F%ghQ$uX'
        'E`Bl<V1U4$SvuaWM@sIcBGrJmV1$f8W(%a5rSZ!r_PT>Fo~5#aKrV6XzeAu24uU?a=YYR92`Eik%qj-rD9dj{D2~W~8>l_E(s^$Ex^-)7GVAs&x4mq7ux{P|'
        '0aYk8js'
    ),
    'solutions/I007/medium_4.json': (
        'c-rk<%Z?+-b=@1#KNM;`(~5iJZLhu1VqgJUss}_wWMnlZ7Fk2GT3sb*VaxEwhGD=98?YhhVL)El@Xml1`Weq?^cTL#M-_{VQ=+P?yE!u&2%6~#W@f~VbM7PJ'
        'bmou0^=D^i=Zj@pUN6r7{OtU%u9oA=G&%oh)jrEVsAV~RT}Q9e<hsfajD2AP5v%P#ZvD&4Syw0WtNA!hm&1)_^YO)ankJ)9zW2#@zB^i!I+f1ZXgRNSbN5A='
        'T@Cj<|I0V2EYJGc{A~HEo{gth*Yc<FbiAx*-FUH_kMs3%Je&T-Svp&!%d1K4&W78ZjTdLL>EuSPO3S;R-77W^x|&VK<wl<L<Kd6eFs1uH$RFPff8-bHqx%+?'
        'mXFngCVkjs4x8*@lRIqk2M-L=LJwNv;bo*6ZHI#=K5S}?o*Kia#`vi*0rCgqrO^0UV-nn$1UFWou>{<h1#f4uZu-eb+coCV!&SaHc*f0voo@90v~CWKbaQB<'
        'n?n=b9IWxpp@D7=?Q_#u<eSwZ@3(QIO&>h8vC22ARo?qqV+N~5-fwG6VztV9mTgRe8<S|P^37_M_nI1$;KNC9V-nn$1c&t#4k5#bklDZXu;~z$&y5;B01Y2v'
        'hTb`3)Ja3;<ELYWkAqCx&FEv?%yE#RCn9FAsSTO;;Ai*{GatWu(C{H<_<13tp6+Jam@!BB89KlWA3%oRcWC0LBWAzt!-Xb(_ipA$%p46F`+RQZokpe>X5M{h'
        'dTuwPJ_u%xOlSBw%;>!g`1SxZw+9*U?Saj24+ndDXz|;_vEClq`}WY>w+9TpZA7Nq24-&Qz(?LT+{|qQGq(-Q+%_<C+rZ3i12eacLg%)T(A+jqbIXT|&;ZRX'
        'o5P>k!=}b08nNk?8<XI}rO=HzXgV;vW(Yw(gdiP2aQ_L1P0tNNJ_dt)90d2<{um7MaS-G~1kwiq;C@?U5#9v^`4EBon86U#hY;L<Y#W38o*}ru@&JSMybx@;'
        'LH;makPbn}r;I^97J}v&FUZF@!IKTd&+G;HWa99V2&B_?g7#^t;Cm0lEg#r|AisMjNJqut(?Q^K`@ns0{Sg?X76jc_I2Al?FG!~XK|UD-w!NS~Di!3D%mnEW'
        'f$D3U37!lDkF1A}c7oxUID7)N$OrO)bi(!US1$~=onSmk2sWyb50neiQC^TwW>fIPR3j}fcyv9yTFR$j@I<!--@}$n%MG4PAf~V0t{~A#R>X9|)yN4Qj+_hz'
        '-_8y46Wt)4=Farjw;tJV0~q8}#$dA^A^kPm7<><YkiKd)@#)0kHU`a8Pv}k|9i(sg`N)USDbRC=V*A9c!S@b9I_2Hzx2TH0t{XE)OJ&G?g^OZ3nTq5{FGwH4'
        '37&jG;{TKleyy^>li8R#eqSaW6^QA5WAHe&%#o5o{vbs$zjFlA$<!mq9@23WgGU{a90fuChIqjvPwC#rz6_npLGfGdPqTWqQ2e#T;E{^0(+S1zAswXW4aH1<'
        '5-U7|SmCtyW!^(9rnjg_m{0NVFrCaP-HHDlrVmq*9Jw)bJO=f1Vep+o@Wivh6LNzmEmvq(By65<Z}6L|m*H>HL2=6qzEvc)&j&&NhWst2Z~9*$c^38b@UJxx'
        '&tKR1xF46adb`*C3%$nEu3lC7zv*&x_tLVR*OhHieE&kTI-k$x@(cfhlr`+N^-hseTt6ne{rOc|ENUmeTF$TQ9TR5LG+mC%_)13cdc3?@z3yyU&$?R13mMnh'
        'Rh^%`8ZVZ!`OVpM*46Xf38cxm+aG@OIb}Ay&}>;p{cJuea+_|nddu40&zAMgsD5@mmK)b;siUj;?DgtieVQ!pepTOG$;4Of_Y7XWt}RdM@aDJZ%>4pP#?zVx'
        '>#(Q$*3Yg}H<zK8A%xsFU({)xr^&;{#ca6gz7r|0YWd-Z9z-|0OylWjHI|{DB8PjMPZ!I%bT3ECo2x2jzn(4^$BlP=--kEco5tQqma~ZrS{7}%sD7;Oa3{~N'
        '7j-^@Ke$Y9Mz6=S$recW^f~X-cp^|)O>aH^9iyyzuji}5fB(~M<MniLeRVaPukmr;ep#2VW<%5Yybfr*UJf_DGtpv{rrl^g?Zqy}w?tUKHE_p#=Wo70rH|gw'
        'rw=^Crj<W^=m<8=y4`Hr&9>d_+ReT>knrgP$GvHd?OTun?d?etx0}H%2~3l~JPAycd~;3|z|X;C8BCVJih?C&Fk5cTmPho_P2>Knb_VVGaJs8@_yCJK9P04k'
        '(E(i$;p7zTA=tyPM}vV8wys5&z}c?>)$D-=Sfi@7iqHTI4ZzR<Yjm|bpaB>efS~~x8h}IV`Md$~$Bhm~9U65Q)L~JFLmf>V^9IL__6XY7D5gdSoHxOVw?WJh'
        '#JmM@s{>9QfS4hO8G)D~h#7*IA&7Yk;${!DKpVxpMRBVG8i3md(7+XI1Y(UqtT!O0!*+`<aHzwhjsON5;p`ObA=m?_-iEQ>!noA|Cr@zp1gB4U6(d?kg*xEE'
        '!|5|zdH`a*1#znb&Y$7@0g4Us#byIzI&5#Qq}hPD(QeTL9P04kPH+wpPELVa5u7%_u-Rg`*<)ajMFW7d2Ou^O#0G)bAP^hqiVZ}ufhaZ*#Rj3+KopxTid!A+'
        '`CH(MEpo*cxnhg*35#HC5sWQ>u?4Q!A{1McP*{j!3sG#5C$<p87P?{!QEVZKEkv>1qPWq~MzMt`wh+Y@qS!(dTa-{(h+?}%aqE)S{I%rEw+$4p+8MNK&~DHJ'
        'Eb4Hm!=ny3i3kSO%qP}81bZ4WXx*XVC2;ZtXHRhY1m{n96(j0lXaa^NV6^xQO~3|SVo?V)07C;{7&C%^hV$117Fu)j65f!74%^`c8g&@dVNr)e9UgUrmPr_}'
        'g|}>Jbr3WNHWi#Y!MT$~1Avn!k1h#dtpHURQiUN^7*T~GRd`F4W)EC^h6Z4`{D3Ts$iiE)v^t;x09o{gEUgZBMKiW&L>7(6q7hj%B8vuO(HpWfr>DRb)btV>'
        'l0`$ZXh;?fLyO+Br8P1*dk|SPq>F}h(U2~BOP7Xi7_B`+128lI!{uja0frW6vqdAe=q+1X9c=^{5LpaJ!wd>6X2X?6yG0i`)ZtM_Kphbb7NlVYMiv9fVjx)z'
        'B#S|j#UQR2$Q1**Vjx!x<cfh@F(|Yc#1#X%Vzyjq;R`N5Ljy2003!snsbXMYF_0@3lq?o-#Uid)6jv-Fi$!Fyh%6Sw6^r7Eg=Dc?vNY~R*i>-t1Sd~$_G_|G'
        'qr;<-1$ZxL0EPwtT(O8N7IDQwu2>jXEF_DCWU-Jec1xC4Pn#_kvc+!MvcEJA1Qv&qFo)RU5L+B#i$iR2h%FAV#evA;AXyxYEDo~8LAE%^7Kb8>Ly^V7$l_4V'
        ';viWZB#VP&afmDqk;Or>I8@#{$Q1{<;viQX<cdRFagZwxMi!4s77s#;2NjD)T=9r29&yDZu6V!|k0OiTl7$)_)JhsXq>6`B@sKJW1{ROF;vrW&j4U3K#Y3`q'
        'NEVOC;t^RqB#TF6@sKPYlEp)^c$9^CxEJOjSv(3X0c2qT1(pD~5)fAc;z~eV35Y8Ja3z4a5@1{jFs=khmH^2TAX&neEG@gk*|)Q>fZ|GkR0)tO0a7I(ssu!p'
        '0I3pS5*8p=0^~}7TnR9+1Qb{T<Vt{nB?7WUM3xB15)oM<B1=SMiHIx_)%OuamI&z*QOyz|TOwpjglvh3EfGbQh{zIQV2O||5wayhwnW612zQPnq)SBgeS~a@'
        'kS!6iC8Ed@VPuJDFDyc`kV0pY3ejcg(XhwB9t(RM?D4QCpg~8}(cVE`^|X(s6r|0n3)_IO5eQp>uo=j=GR9R;z!yc>g-$6IKBiRgoKm5Pv+6O(w2Upm*b<Bp'
        '!PpcGL7^ciG&Tg{5<K6B2mA!7gwOc#AwNFl$H)BJbAD=cL^Nh}(ErFuKVdRGa@haKX+NRO0D9!O|B>_lM-KcSIq`qw$p4Wue|+dqkW2*0M3_vE9Q;3W^8d)u'
        'KR)|^<nW(RTq1n@PmIU}1pu^F08pdDz)LLbaj?h3o`A+2@iY~>roB@@SP4K_3P4y3K#T(uqoj@)bBQsRuq1%6CV;RgfbLWQ?Jf;5WMB_A1!G7swgqEb05UNq'
        '6GJjF+CCtSxTH~F(l9VVfdD~;06~cWL5%<*kpMxJ0BIbVG>%MIDnM8(Kv*n58b&6K4s{621qkZ}2nz-XD+UNl21vue1VsacRRe@&1B7)0goOiyl>-E&0|d1L'
        'q;Z<3A(;%?xF!Q56O<5;fpmf@0)jFEf;s{+h)zgIKn87L6IK!smJ$%w5)c*>5L6QoloJrv6A%^@5LOfrmJ|@y6c7{@kiptc10$1x>P{>yAgnAPEG?irZ9!}4'
        'HMRr@Ojuq(7Lo}m3<ydL2x<%niVO&<3<$~$2<Z%HD>R_iG!?c0HUT|iH*5vMW&mWekW5f-Kv-}<SaCpil7nW?BVd4N0C5Sc4hYK*2<r|A3l9h@4+u*S2x<?='
        'LcO%bTyiMOgZcx40tA8z1cDL-f*J&ZA_PJz1VS<daxgAo9Rgt?0%0WrVJQMZEdn{b{ovqMp2J+a6C||ei^39CBoLG&ki%ig!LZ~om#{8@urPtJGJzb-@f?mz'
        '4#p)cP9TrCgwzS-A(fy&fuKTxphSV7MuCt>fuKr(JdR5qlL<=|2x}DxixtR2GI>}rVYvcfy#isu0%64hVaWnP%>qHu0(rQV=P{YEZh^3Hfv|Fcpmc#ej7xXg'
        'h1T5=mjcZ3w)zEXbZB^qfjt)XIN0N1Pk=pbvjw=7hlLDur(|eegpEMh3WUu7a=d`Kbf;%%UKH`VD%|x58lWjyBcL$01Y=7uMg(J1FvbK!P-tuljZLB3ra<Zj'
        'iik@Qa%n4YXx+=gOC0R+uqU9$M0g2`OA&Jk>l_FR9SAEOD8jfDagqns4us_ng!K-D1rLN34;1mXc!X@iq6dm__W{cu2<sjQ3m*t7A1K1W6fu{u_<@o5ffdN|'
        '7-}C_0WvX^J}{I%FqA$pl0L9PWMT!$#0vjyQ>=bqtbSmueqgMAV1=?gRxmO#RzEOSKQLB5FjhY>R6j6OKd?e26JzxQWAy`L^#fz|11q$Z$58#i3T1hW#Se_c'
        '4@~ecY@_!ZFcd#96hAN&KQI(OFd;G_@dIP=17q<6WAOuH@dIP=0~6BVF%~~C7C$f+KQI<QFcv>B7C$f)KQMmf0mFA5FjhY>RzEOSKQLB5FjPPAo%*4*AQ}<_'
        'kqL<(m{DM2#3lUp1N`~}{Qd*{0t5y^B8IO(V9cdQ-h%MRYY-lJ55glaLcrn&e&k&USpC3Q{lJgB5aE$GB0Ta+1pH0}D1Kl@+YkK6OA#J<E5akMMR?@B2n_ed'
        '8NV6<iXRxi8-bDffsy)w(aRB7gTL|3Q2W48`@m59z#4H0Y9APD9~f&N7;7IGYabYE9~f#MSYs|>@dIP=17q<6WAOuH@dHEg18W?ZG$a!iKQI<QFcv>B7C$f)'
        'KQI(OFcv?sM%xc;5SO6#fuZ(+(fbn^N*@?X9~ep>7)c)(Ngvq2xAPdJ7H6z{V61##tbAaD<C4K#GVmomSo*+N`oLKFz*zdg2JSvEe4_$G=>r=~C9Hj5tbJgt'
        'ePDy*l7UGc)IKoQJ}`Q>0$a!>sC{6IwjZGMfuZz)q4a?*+7@Sv$b_{IjI|GpwGWK74~(@B47CpoU$wwc`@mTHz*zgh_;m}6#SaX{4-CZ*jKvR(#Se_d4~)eR'
        'jKvRZVO+9sU!3uq7kKy83p?Ln*!hyh=0hUG2N~wq55Jmnb-f%dUM04}cV5o3bDb|7VszSh=VO<3;G|Sez9{CTy-m5Yj?Q$xnh<i)g^TZM&Yk7+-EWfI-?owu'
        'rI>0sdP*)CPu2!YHD=F!mt5A`QPNh0ApIQ3<tn$8r)znLy}RvVHhEp=J9oCpN5d}Jz6M>AH@2|W#64G~du!!^oy%D}MO}=(^hB9W?lRd_Ih4CQ&+F@P{n5^y'
        'o%Ma>8j52_x=S(n<ZMZ)?<v`ih;tum-xsPO6^^|so+8O5y5wB-`TZ9~x_W=#`_G7c@jrj_<*$GBf4}+F?|%N*FJFH7+kg7<7yt0PfBf&yfBDmwFF*f}Uw`@Q'
        'zy0Drf3g12%a`fuY9=drS%;5q%xjvwxLSR6rgp(<<1FcHwGN(K*QM;pD{CU>D*vBjN1-I9)O%S5Su<^->&3EK-Hq~(9?x|*7F<on({b4hrS#Qi6_sTZgYWvB'
        'E%mXpUZqaUTKB2gPS&Irm1-^mFz!??sdJ>VW`4_|tiIE-YnrV4Y@D;!gyOTeu2h#vsg#L)M?U4KI~N3aOfd+|dL>Yi)n?1N<nHapBMUXZS*_V(Gal-lGSLdQ'
        'wf4OcVAkZ6?QK#v=HzNHu?E{`<#pHheTZGCDdz!MvchjUo@rWr^e9cn7t;Ynn?ZG*&!w=9zV}&76ggPIlrG+7L2Pi$&d4xxQqdG!#BQXlVijD<;ws*5P*?N1'
        'sPosWZ`f=Gq&z1l3zKpmOH$qovYpLZY-JJ~uD%LbqE;M|bxwDgi9$3%{wsH#dFp`HP#$$@nYQbd#r+xMI$N!HlRmqcORq`yu_tkgU6vKf)~Dop@j9K4q=L8d'
        'FDuCQPsX!2>&rWH2qulKy%(2ja_HISUZ7y2(Jrv6!f|7R_)Fbc(`VgPfsis@2*^eE&b`GTu2Na<+CzM3>S`rT*{UHB3^TP=p6yIujVUe#9aR+{?s~F)2`v6y'
        'z*AGQRzKMuU7ZMW=Qmr#7BRQjJ7}4|@096`D$a?gb6rm2O$>#u2+hST#T63R2;&n4rJQ&Kdg?Ihq?YA;T*k|rT`$x3649)cXdzSAStZu0=1}?~ZZ0S*cCw-C'
        'qddJ95)0-|DXk@3MKR9PtulP=>f&ZJp1u|`&*nFy#q4@s>ektK6?0CSQ>=Z-K|*PX!FjQeRlbYX6mc@02{o{H>;+Cfvo12yD%PVXTd7Z%<H`7L7}g|8k;OKB'
        'j7n4AdGT}N^)wNc;)GhgiUL|g0v#i6NLVEy!j~d3BdE6>#;CrL6lhCm=3;w^fNX+sS~<$%UnNzDCG^Em(PW(PO@`xjFRms<aoK}YG&R@m$+5Dp%kt`BtR&02'
        '%3~$iD3c_Uk}S$*LxLi~Yad;woeZNgi)&Hx_)g5keb9-k<RDKT%0-=B%+u8?@pMH(L7wlr-qPpZlJiyENUwtmX81QrG9mv+0#!Tf`koWn5IQlB<QIl*@g~a>'
        'YyBL9TA6Aazq@258j(}Z<!FUGn!L{PC~u1JtCxW|`B%s;k?LaT$eJvfret`X$?+M6vksb@@vyZqMXK6La8?~l{%9rc7?Rvr3$i3wdofDaMOjOUrp{<v0(BH4'
        'Nm|`K!+3W5PN+VM|1UZhk_4E#%A_QgQ(v4<l4JD(S??t6l4ORWO`KD2eXWxB2-@nij3$q#-4;9&t)o0oN!Tos7|7a4{^umI3VoDxR8lWV5W8ArK%GglQj&(L'
        'G?0xYh~{S*&+rAi&3Gb7UhYhgRgzT8bEiY^B?InrEX;XuLrm341eG*Q7BglcSrFeNPAF$q&oG|NhaR{1@e~Y~B;iQPojwKYoe|hd_)>!0-qa#?5=d$9gzZv&'
        '48@R@nyE<H)rBW#HW%}8*I;{>iujr#u@P)4Q&cVDbj2Twxg=V%EEV;V#>*gb?IlU?C15Bv)JX{_uKTIO8BZ6(hbTw+dOX>J$0msm0#F~cgn?js<Axv=CBrCo'
        'uz?hh-W69R)Jh!dg!x{69)?6qB8z{Eu`JVMGJG*JPwM5OZqY+YJc&wul_Dk7n39;P#(qdLf>c~C#wv+NR!&@z689saQ~Y?ek{X)ojCuNiw&8r2>On%Y@k$n{'
        '`d$(Usoca3E5VQ!I{Q#baS^u5kl6PU?7ffjFDGTzkeNPpFte+=M$F<4KD8UIOYm)g7o!MXjUJqy%O>}oj8D>tXe9~i2WqLI^!98do^?ehRXZ7;1XaU>fuCb+'
        'tIv3D)3FdGL`gcTtyFuGr{-QsbaG<8PRhEZ6{W<IK8t@2QD<>eQe8wvlDv8e%Fi&Kot5(?IhVBUB!czB_6A7>A()l)qpB+2k$WXe#7^q=pt?Xs$~~+5V&#v{'
        'm1h{u!{w6toV^yyNNN*oairPG!>c4?;`5?&!HCn&%JhA$*0S)-4H>Nz>te~Io@GG0d8%Q__~hX-A|In9p?1i<B$`U0(}^vdpsRF}C$pq$Mlyn|NQ%Fpq%M_o'
        '<jL5U;^v3xqK@{8iz@CnNQE`*kQDM#LU|bvu@mf&O~wk4hP9LIFevI%7djiGG$qHB!;|4Nugf%^G`zInQ!-^ijZ`j@f(pS^3{qVRp;Yme{7`P0VQWf=FK*OJ'
        'MJTnqkuoTW7k{#6oL^5zlQh4mcU2cFHDnlqS?)@$A?cba$UmKzR9%u}$;YbTR@|{9j(r!hc=5i9Z93P7r;cNBJ>CtVmW@Ooxvdzys1k}6gGk~mm5epw{(3S4'
        '!$L2MXe6?kB3w6$3Z?qwh_(9S^v&p?;+j{n(l-53UgA_I3qU!BEN)Tdu9MY}WW$NY#KDO3(Mrl>$rvg2Hc>W?V#$)^A6;*K@$>)v{I@@qv3>rtzkm7i_y6)='
        'zyIaG{{G+o?&ZtxDi!$UOJz5NzYDC-vpxE@!*XjdZ3Z`DB^j$wcr(hBop{P1b!yEj=*~*IF;qHIm^rZ%m0G;S6LDI$WFr}YBior?3J;l7Hu0H8xwBz@|BdeL'
        '`Wk_<)T%W|W?i!^sqQ6Z>_`B~;^T)syJ}SM;>RS$Nn%^9kVJbao;V)O!#^~{d+_aig!yiWBt(?FF-Y+$If%Csl&LEwt4=bfj>YXu<|KKRb|r|jS9K_%BsPk@'
        'W9^=4h}$jt_4lN=?jsBSg$z>fcWHR21YyYpl6Vg*ES1pcQW`b_D2s!UBBkp{{D<T;k}gZ0^;X-AYj3vta{5S8+1b4A1JJP~-mJT!cIvf^Pi3Wtt)s}|U!0VD'
        'n)}jOlav(dl`4xNvzJ9rfh1Rb>hM-$T0r*Z;8+%hCFw3jysH-z23a>L@T9tvj9JP~6Z#?12|je3omj4htdh@CjM`@!R&zzIlyN+qE>sp@=7znUV5K6il3PjL'
        'DK5=R?k?rI_@7`*r)&(8@C6E84mRiWy)U7sE?q4j9PQ*H5m<{m5P)*Z%C5E^BnQqcHGpA>gCQA#6_c1CILS1<ld$B(G~V3L{#;gnIlipxMDf8Ro{QDztNTyJ'
        'm*eGVQH7e_@X2%Ws&^-K%U6;Xu3CB9G_5}x&93Ci@$JgfjArvunx@IkQfkNgrk3l?r`?zH>w5R~_G>9uhQqZolQkJKnDxQcFq_>q{`P~@zx7XF{9qyXYkcT_'
        '{iXP;v{<Y@|GxXYI!RZHA?v@Jm3qM>rL%-rrHG6~m+fyauBD6`Z-}<e%7>51Z!vgx@-=){e)!EW<`u+b=HrX8Onvmp_dfZ~ckf|4ocJx%@>-I7xnRe5+rz+>'
        'iSE8}|DgBYh3}rat-4w>-E?hEO6y46#Ok5lXgk)!9}nwLKf4~wqw2KOp^SXJx^JH*i@o30H$&CC>U}Vn)kx>#B=zTDEvYj<+UuT-r!~!o>3Q1k`|LV(L%vvs'
        'h1u`C7&4YLX>~1TtEJp+{mGsoR%H3g47ZzI3Y70rN0Gz+%HH99d2>}a2Zn$A{MJuuJz{V2kBoLXo5)lJGQ(}^$I3qJmNC`~aa4ccXP4>C==FFu*@FCD7_j+4'
        'FExb#cunsuNgBVop06hR{ZAiuT~9YIe+7g6-pjgtH5)q4=XGGs^{_dxla+`s>qcv1Eza+++_l8{EdM}AAqAM+#@H7&5J{P_`Nuur`c(YTtJ(72&;9N<|NO<z'
        '{{7qEQObXN16Cp6_)@%xIHr}advS4l_vD|f|KrnLfx-?XF4NW3czQ8f<@)10=dhAfeCyBTfBz4gG>nD'
    ),
    'solutions/I008/checked_primal_001.json.gz': (
        'c-l3Sdpy$%AIIgoxy&}hRvm0^OT&;jWo_n?B9=ULibyCt4CyGNo!DG96wi51)1hp-tvb{xr%hySOr7JBo=6$C$mI|YxlGKS-#X9p&-?eiy}sYy_xJh!tV=+k'
        'Imw4)ZFTyYq}14y7(Cw1B{?&Vs>Q4pU-~8h9<UPh*_7X}pWq*V_|(F7P?^tW*Yf8jD3gVY%5%nBK3eWwnZ@0&jS*ckyR$G<KPexkXRB+h<?87>rs@l8vui+L'
        'T{&l3Gu*O9YhL>@GrCqo%-xuf-I*h{H-*i&$|lrnW2!Lq+GpaZY<{gt<a#+P`(DT6<Iz(K$(&cNF6vXc*{YO&*KAdCKXFQyJuntYUmdC^PIc5|t^O3Vv3%I%'
        'D6}VPXlQs?`AGEOLC==0w?ub_M|%!j8XoIOy)-;gUUrESIzb#AQZI!i`xR_0@TMGGD9YiTyvN>3;r(zJMOk=hxsU(uKiYccXLg(+OMfyiImVx`{dEQ{_gPXU'
        '1P*jiCj8j=yGyQ_3sa#}st#`R70TSwO@t@0!J=fqdatUo<cl@@B1S7*hhlPZM`p|xr<<5*QbCJRG`~EPXb^!r3ZtN3&>bRP{#pYJ`82^ae81GlXFQ!YYjSx('
        '50`bl3rlXcTHAN6KTgD7qJ6Sl+7tiT(o<fls$CY9Ubv6eS{!u6C=zC4f;Vd=w9`}hJu@)|`{P&o3k<(qd3Dk7g6IeB{qb`(Ov7)LVZH@h*G~g`$op!o{&+%s'
        'x7<T?Np4217wvjrpys`u7R!5c2+As&+Fd#0Ve-8^WaIY6^p*_=twlu|hGe=y)eZ4b=J*v*)q5xyK$3`;Vxo@IM-#Pf#LGq^*!;{aFk%Db!y{*@aLK%u57sG7'
        'R_lIc{nmx1p3$#Vyzc2nQ7?_K!l9*&Z-lRO4aQ7~8b@O^z3p`u6>>}Msn11>m@$Ri#Qc$Jg;W6Xn=OF<SXjEr)4>$A$#WMB1-6$phxm5AcJ<(WocdS5v#n3{'
        '*R029pxWcZ)(mV9yx14XY~JJ#)jy^KW9IE^&-X5_`)9GvXdVcIuHS~S=q%a*<)aVa*}Ho3VxWe14}!?(F%$G7UU?w3Vw3%sp?ET@+x0QGt(gP1Z>KhL$K5<l'
        'dy&t^3OCmYd?>X`S2$0T%3b`QE9*eo69SBJ%6OQK@SO;x7bnCZN<XkE_`>aE^bVr{+~kj;2r>8aE;m-e4qON#f2YI_Q7U(+D4(??l`+rcR~hZ^lx1_<E)u+Y'
        'h37K4?O19w-;EuqlUzD-m{itIv;TLcY}qN9-%dm8{+u6x@NRV;d5)sOKwlV9IBhWqux2?`y7{m{KO3Z&;Ge%+Okhe%J{&XQDU4URum-plS&W=T!#lyVNp>NQ'
        '!U-~q?v+Dg(LHu^+mxw}y-3ka{^n5uf!D4~b>+W~m^0XK+?#WV*oC6n>W**It$hxjg&KsW7X_v775ZV3t>0)GLJb{$Vf*2b(r@y`)gK_@6W!@W-=!Ds=IhQd'
        'gK@~#<C>zK@GBmJ&RDlZIoNZ22#0lxTJg>}DqSLJ5Trp!21=T68NoRewH%buXd4A#+MG2xsIU^En0and5N$Ei#h`*~!eIpU6n6O9O?pH@Fuq1E3`$RahYcbG'
        '#PJ1YC2--3W_({<Vrv4_a3KBtA?XXGOAcRIDR+y1g|N02eySK5)#VVvbEEZEzPJO=YWbtn?8~1cmnriZ^l9Emoa(Kg^v-HspN)3mpLQU!$2I@F>{>in=Z*ja'
        'DII2$@U-pP;>kLY?hOG3-nq9IM;5Qv73)n1$mm21_IG&t_LE{|-3zvCwXTRQyQX*q@K*YJKWVB-zlU_@(pS^G|Ipu1-4jM<as%ap9KLV{Mn&swW&|LSt<I9?'
        '*Ax~R3WNZdBMh)XN}aXESU};xj1m&wQ5ax133ai?h{3bIwuuNpR}i3Use*Rze6@mh`#kV92;n}nTK#6yxTUvWVXJ|M27c1f&~(BfpJiR(ed7FtgP^?IC(QI_'
        'ZKoU{oiM5ys5`AH2v3*!=g-T4rgBIH*Ba3U$SnfozNUci%4xeNxzGj}q~gSSR<Z7=;QF@c3Bh$N04oiyJ4R3c4Z!^${-6Eo=HxcLyx5o&Qw#hy`Wal+VFn3L'
        'zwc{T`Ah&n3LsI`X9Hhct<&d0&sf&#^AuTf{a;T&(mi`XcLl~^J!hdI+1IFEaZnm-eB>|w2%f$De0YZN6<;sR339qI-_gA2O_cZsyEVIBaa8)j|HxktNAS1r'
        'U&n16z2UVxr$KonuE^!&W@9<a$NRlKJT`?B#H4=`z*+dG!FCeoFBn+hd6qwN)EpE0<bu)F^zQ9U$-W2Q!3W?4A;=kX_llocR-T12D*yV9Kw(Nftrr;!IoEfi'
        '{o!s%-{ba&!H~W;?V#yrR$hfenf&Wsg^_19lzrv#@A<#)K(;w9D4M-s#n@*9m;Hrt!(_Wsr3EIoO#lVkwiE;*=bhsv>$_?#!g<!%y9E*6^UhD07IHEcs3ONg'
        'atZmyf>jD3ue4!g8Ww-kEatL}ZJm;)kIGW>Xoje)O|>)#Dodx921il#zS2O$B&p!4K0_I3Rju5q9ZM%3+)|M~E_=yzlLtDKuI_Y??G#ji<66onmA3Lgr^N@`'
        'rfkeZbBmmL(sNKl+ZIL$a(*e%eK61;;2-P<r++*cnoFoEeS&x$JwYj(j}CKer3OU2a%`;+hzP^B&S-d}dWA+tWx3V5w4MNoiW#4W1FSj?hDu1@GspcUiE|kE'
        'v7Ahszj5mK?;%V{wQ`(<TV$m{+9btkkSG3A9I{gb5Ch<la-``13oPrS{^O)1>o?g?l@E`na_k-Aue|X|@<KmukipH!!A&l1=!Uava5MLgC-~RVr{f~KYUT|K'
        '#Zaqa##&@Fi&Uv25Al~&ra8Fty1dMI`0-$-q|y~;ctKIcikJkFZIbw0515f-OMGzR0YrFg+YwL!%vzU2%{xg>X{=V-{1$bp>j!dT(h;l!^Ga6HNpf-$2kUV2'
        'N>&L_@aJ2N*-@<oavg-zK90cVHN^}%BrWu#c-_2}1?+ynPLh}g+*ytp3qMd5#C#2$z+iS78qu9&bT@rC5(hpYB|DX_ScJzm8#LaEykA*<Y)^L%^w?7=8+`TF'
        '&@YwcNB6u1{DCnxn0ITa9>_mk0?e_|W`nC^qhYzGZ@B8S(+qE+j+{Y4&J%)|X7WJb%yw$d3<jK88E|H)@e)>=Eg<riyXhmc6mT7@ECPt$)NWg8ol`5POtrMM'
        ')M_2An7wb?`LSAB{{`i!&V2'
    ),
    'solutions/I008/small_1.json': (
        'c-rk<OOIR0b>18Be`xet($uMUCF?A_Fk&Ff(SWFDi#D62Nw%zRV-|^nY#amuvPgggh93bYs|48v@WOv4^ZFP0E?>>&y+_kSQ6tGtV=%3*y1aGjeBXIqviS4w'
        'fA8Yra=D7Do8{%7U0nX<d^Ns~lglUT@mczD&8zXtI(iu=Hx(Bs@l1IqjoAH|&6U@)QYW}-F^<z!cca;2d^MiN$>@iF^}`?hXtd0Aipkk%wWxJ__hp{VyL(>#'
        '#jBWC7j3q<SiPth<LUece~qW(RlO+V<!UibH>>e%`sWw%Vi~XJlUgpi+gyy77qjW)7O#q{{mkJjwhPT?lX1SqN<Z)Z#K4s9|G=NGx<Bcecyd1?dn2khqA~JR'
        'JQy<lA=`VM>tE!17lr;sBnHO%qEjdP(N${Tl>_3_fc&)Gz-HvrCp#6&(L*KP_9VIODe+bvi*~DfBYhceZSNx2yLC^6x1l#OpuyX<29Jj1z-6j`H{BmH{UO^Q'
        'as&7GeKGnQkh=}^(U6ZpL-f#~N1*XX28MVX7*8LE#-M4a$AIzlG&Ig;8=?;f_0f3xw&8dx&S@NjaOk%P$9HTTLvXwcG)}h;brd-6dT`wJHg(qzV0Zoab=NnK'
        'yPo&G>+k5Uhsa%TJ9mBixElcEZooe7`iR_7k4$%cMDF^r<BnW^$PX;p&mZoj7#JH+zU&Y6Hy|~Ku6zu-)I+xqE<Fa@qoFqe_gIDB2HoSa0dl?>zSM`8`sh+0'
        '++)BWkM2;Op^ie^qv1W-cuxiRSo@6m(&_lp+l6<?dc`^M9kgD38ocx#pgUy0^e)Wz_?7R-eh2Y2kHPn;crO8__XOXQ-SgA8Z@>1m-0D&A(pyFMk<phPm0G=R'
        'a37mmof%zsqV>Mz=zBEu_~e-$h3|V}y>B00|0fxI-?sURlYR4f(G4Fiy63HX-?r_(8{fQE)Q3<ReNcUkcac~P*1bd@NalQAc*XmXTfP0lh~%FnzJD^g6{)k~'
        '`(b<Mr|+We{2kcu+w5GOuksatlzr##BE2%_dam%DyXXJ!Y&-&9`(ac^k9=<Q{uW2yCBEIS4ak=->tfu-Ij-N9b^lJR@wC)=#s8+O(f-|L_wO^)VfW*AT)BTw'
        'T3sw=3ta1-kuX|1Wt<fxgse}=>@J_j<+2uBwOZWNJ>O>2I9-kNcn*19j#szqcdSk8MX7nbgoGFKy0~~TUan?~+l%R})XT%I#L2iEZ)9+tJnP<*wyL8xTZ}Sp'
        'Q%37I${k&{s;@@%r#EBVxK48&%@?zm>wC30S?;f@ujbhJdi>r_*6+AWliIy`Px}KXCgW+1op#9D`_Z4?#Ik_sxufX)@Kv4GMVvewT+X_i9-C@@QS(pUwGd@?'
        '9mmtrT9$5}v=;X|pDtGmOs__(+j)iBZ>Fo|<K*4k_u&nXws9oMYBqt;0Ii#?PsN^hSifG?#fZJ&I=&jc9M2{@BHf$YWsBnpsIuPPM*ah(tY>c)YvDisWH)#-'
        'UEa*+v&DuV_v6=f^<vfyT`p?J#+y}l<GqTOqc|<2&9;|^9N!tj=8c~R>brdP@systqE8;!{&rLjj;g^?{mDZovmG|W!*=i<Zunw9cySoMm;^IEyhU2?v46E<'
        '?!s)7n0?Z~M&*c}+!8Y`nQ_$@b3Lw^@gaHE6P9^_V;1(zc;GfBxRo~u3{6P(C5l@`a}$P}V3Ba_>Yfvr+q@j!ykzi}Tf7IZSIqUAx!y42mKk@<{XH`tm~rBF'
        'Ow7^@+>(P^a&SuyZn=YdXbs1%?%5e`_Zz&AClmv>+QQviLNRzN25-gLw_*TS4B(0ZTx|g#xDT;gCQc+`cTL>3hXGd{;A#i>;3AHl@!Tc@hu`4tH3PWj0M`uQ'
        'ngLuh2Cf;rHG{Wi@YalhYu3Ou3%K3^J~YAYdKhob;jLM`HH)`qEnIVe>tVoA-9EV^W_)1l>+zw4Vm+a`3ByfTW@*R0z%wrh+}_wt6Su^mjc;ZYcQehXY6$bq'
        '1h;c?+=OSv3f#<K5Z}zOpi6Fo+q~366O!ST-12H*Tn#BvZfP}e{V=QKmQ_O&j+^kz5`o*A;O@lmO0v9?J6;XWXm-YMqFHXjaTDC`iQE3LE0H@|4aqAx)Q5Q`'
        'cf9J|OEJV!46zjFuoUO86h|$^QA=^uQVg}!mRf_m6U-}!+c(23#WG9nm^E}W!%bLj!f_Ma-ih7(hFL=s#J+@seVAE_^H`c8mS%{hx5OG4ALf<jc%?aBX^vN#'
        ';g#lirCFb)Ibvy+Sehl4W?h!%n58*p=^e8M@5OC@*k@_ZXK9vMnq!vcn58*p8HQPA%dFnohM|_>sAV{68ID?pqn2T)WjJaX&Se>nS%zhnVVPxEW*LrIhGUlD'
        'e3s#eWjJCPHpwz9vkb>9!!gTn%(4u#ER(%khFF#(mfaF-;02a@f#W7TbEm+)fCRG%Cd;xrVh!nu+c>d1CvNM*w6YwnEJrKLhC<8o%Cfw&9Iq_LE6ef9F}!k|'
        '$8ubj<v3<J&Sg1{T8^WZ+fr+2B5>Oi+yuArVP-kjV>y;uj-!_2sO30nIgVP6^H`2cvK&h+#}UhM#Bv<5JVPwcBw3zuSe~Pm=V;|QT6vCEp7B_o^H`ouvOLEt'
        '&xS(Jxh&7}%5%K(9IrgbE5GB_&>De5klnl_=3bIRU2=OL=2c*L6&PLxhF5{(Rp59PI9>&gSApSG;CK}{cNN%37+78fj#q)@Rp59PI9>&gSAp|aVaKb1#Ti}&'
        ')?o#XSb-x};D|+nYmf?tTHOTGA{A_pRIp7_!SSn`aqNueL<{UL1v^9RGF-D%u-#I@wo3)uFBNRVRInXW!7*(;!)k$RnF^L{>nWBAlGTD7)&kp*CocCQVw@TA'
        'J$b$<Pb}Z~zC7EQXFKzJYyLI8`PVe(_ucuy8D0qt;rI?c-=Zg$aIfjn6W5p^;t9vM>G?iA+o&h5Q%{m5oa6{6S;DdXdSV;)#CGh7YuOXmvnR<Cj&Ir%-?b;c'
        'ZBKmPp4i4cv7LKjTld8F?ul*QljPEW;@kJc_V0;p;FDwt$93>Yv4m3`;dV{@p;s98UY4D4?2PBu59}rdJ45U;#A|?96>xN8+xf)y^NDTflj0vj@;!Z0tcT;f'
        '`oy;NiS6qX+t??rvrk-WpSa#WvCVzbOs9<4?mn^Yed7B2v}^DWy@IJdN%Mr`d;G*V`HAoH6Wit|w$D$RWgOe+C$`g1n$O|*W<Rmreq!7G#P<7%YxtAl2xpkb'
        '-^8~3iS79l+w>>4>rY(UpA6^W4A-9}!xPSMeKazxgX3HO#P<G)ZT=J6{U^5lPloqz{1X7;9{~{i41m~&0K`58Anq{$S&nbqg8*Wm1dwI<#y$)n_Gtidj|0eZ'
        'e6zfV+dmN)oRR#CSRD|r1cq?zV*z5H3lRHYfcPf^#6KD!{@DPr4+n^SIzWey2M*qWfABem?Z-&Ex8pBv9)5aeezO`aUqorT&jej2(M0h%mMDaho^sMg3QInS'
        'pk0YkyXK{+u~{pEQnH1ts!CM_rM0HZ!%w8#-?ozTIqRxra1<@>LdJMQH6$lni8d)^DJmnp$2=Ccsb-lA#;f*bf7|73^0F=t?rfq9TH0t@^(sfFO_oZLY_bZ~'
        'jKPA%rlhQ(5`xQ(C`p}4A``3hd4K0ceL1c_JGiqot_4|rw$hR+F+>-w$uYJ@(G((?ny;;8sy=2Jn#hg<;Uy|3DCF|~^CYF--}nAQBwzgZ-+cAi@Ba7qzx(pn'
        'fBpRVSAY1&uYU9QU;e{?eg4~DJb(WAzkl}CXMg*}fBa^1(evkVKA!=}>)L(fVo~Gd*?j$(qguRC+8R>HDCHg5Qev{?gwa8!ivOoj2#`vO%>f4Oz0$!pXjX~6'
        'l;2vOn=%HkCgbTiZ$-(ink0fSQU~u!OUY0R#W)d*0@f{NQ-Dd$BG#0xva*N-u2~XEN%@ANtUsl5sG6i&($*TIeRjzio2yMEL`+1kkc%m(Vm*i_DR|Hf)VB#}'
        'OCwWG<;~;)P>b6&X3MQS)U43KfZIyBra{aatuW0*VM2<wdL61aEeWSeYt4t^YfPzQ77%_zd8Tpwk+(P*Urjp}ZG|eurJSV+uDJvi1?deqrLwaLjP+JZt088J'
        'Z~)n4=#7LCQg|Cvarw=JnlI|IE?%xb!L$`fI2kQ~i3zSH3g^IVYm$Plbd*|FS3#Dbg!Iu^t4fjt_oO}kl}gd43bdi}sKiy=;gwt{TH9i(fj4Q%hLoEk)j}gL'
        'V@W_L85g5%@H)i>65bj7GGMklna^<6*L!t<liJkgs#H4pCQWLff(}~Q&JV-Jwej$msu<mpDistG+Q9&2R&dg9AjCZ8)uBG%Lu09x6eS~~+U(R+tZj9xT4x)*'
        '3ZlY?+eW5kFX7)oo*JVu>STSCIstPRw>!pWs2lqB3j23O=%Pio7M{+Q6yZ%Y`I2GgP)oL%KpR+mBrk-8N1#*1sFRvki*X*WZV$aoYlvvZAX;GSDv2nSsLAJ+'
        ';pV(B(3A0{1*~2(L4&Cvv?_$F0Og#nmF}~SSGS|_^d*dWwzwTFXE%#nch1I%kWy4KhT3xS2&FlA>!2YcTnR>JIGLh-_0n1CKqr@^%8;}|dvvmvTD%@l#(Oc0'
        'jueB0ZdwRJQ7aC94qi_YQO*{o)kFYkHGw)BZU|O|5aDu0%<$q(#TeCBNP%_+EoC+h5m0KctwLIp;9rp{gzQ_^loe?UdxJPmHMp7>;IccXsB5a_<XGA2D!+Ib'
        'E6GSzu`Gg((6P9hRW?ZzSOmVdV2iR4qe=<aBCvdcnq>1T%8DH1WKpi_>}nC`FW~7iLP1&_y58JUGh|(b8)?c5ue;xbWCA}(plUI;H5tixU!Wf37h0O^bOOXm'
        'okOU#s&?_aM1yEVR#=;Yf$=DEDq$(7GwiED5Q|?v*+`-UU&!c$OcNPi(J7okoK4W&$|H>lF;G<o!C4fE{LvupXiCv3Fbl!jK`EsKV2NmIwKCaLp%BO-Ejxoe'
        '2Y$y_m*D@iN|}%VQ>l^!VmY;JT||!6Kv`#zb|IOeV4_U18CNUv9<Z&RMVd68mK}KztpnB*2%8y+0kA>-XOUR>7Lbl2^+JMJYKA~XM<9hXOvKLEB!Xx<i#*-u'
        'm$&i+LSAmQ2TDk_oGi*WhYYx-kfltW8<JElA}G=@fEf~u%)|G<38f^(8RXf1%zwupM_$Vu5spyqwCIhq8ni|D5@2rAHA7FJlyVl<j_RW;h74+^ETby^<jm%3'
        'F)jnvUSfu?=@J`oQ|K&ehSP;VhPn`~C7_~)G#)~v+K{9-1PmcH6=xz`_o?EHr_1gbf>F8|Pj=)n5zzqzbzUJ1c-^$^f>c0;kxi!q6pzkkTM=pz#|kXp;d0+4'
        'T8J#}4P;rx$)r0kAx-M_vhLVJ5uQZER#Bw*8e)X1YG_@O;Zbqf5GoRnBrIH!fcrt{gdYzEsiCe`>(d3=h4VvG_Xy3}34l~xLjr-y4Q^O~Lki~Xd?g_>tQ{iB'
        'u0GGs1^luov%1XmRAFZGx?#+6PoG*wn-Y8%;Gq=oRjbbF*`!k|kPm4@Fi3)0XIi2wy`9vEXC<pBYJqqNs#<mmK8I}ULmYPLm=6e1NJo`HwTC=4HG$}4p}vB$'
        'E-FDWN~F*5&pxOGH-+jV2txAe5R}g#&jE5SM{A=p1re-u?F~W&0nQ@*sG`C<$|eAjw5Z#?C|$n=kxsR2@Tax;4AMM=3-!5l3YtM`<4v}tq`~49$ryZIu-0oh'
        '?Id(-wHhN~XST~|QLICgQJh7f!#q_>WPDg061fnNgqkk*LNrC8Q=khAcIARRx$8n{WCTeNia#$<mm(cGncFCCeiE<h=%~1;aK9cER@WiP<WNF6$V1YCJ7l6Z'
        'AX0}NvO_PZ#o~(z0YlMBO8#W}Eb1zbCj(v@{6wY<)}V4h3JL=k!K1o_L5b`txvt#OU26)44>#&i5u$e2D1#!r_{pAeaWfrF;^M0At1c--mtlajvgBHQR5g*u'
        'PjN`qkt8D@tKco%F%rjCe1aEm6}l<5`BUXs-i!|esF51c2e*a7v&cRxC<KW!DjB2U{u=4d!h8dW8j($B*t!;!Db|xC*81e3+flFLT2yFhm;MNcI8^`urQj3X'
        'qDZ9x4I~>D8iRv@^HBn2GBQRA%|uGtQpgEO{-f)yFMj<$pa0<(knQtd{qp(qumAZ!zy9sNeEqL~_x$;fgz)nDb78gyzYnbEX^+0CSaw6Et#BhLkg>vqw^GJr'
        ';VC`p)S84>#US12DjgJN7J8ywvqL<A(=s_}WCWH>(G7(MHkEWZlavPy^ZOH;cKB*g8MSKl$gFDuq^cohECfPI`1r18SGDjCehe`ViETD866H`l$?#}9{3a3a'
        '$#-xB&t61=AtG<|C|;3+ID?=}CF>*#GN&Tp_K`Uu&r&vfID1jM5(=>q`VO_6NyJ@?esh}8&V3~CAI5-szr=1)1Yu+X5#GbVN)Z}uj9nvu5*!SQlu`)(133-S'
        'W#n0J)Mngxv&|PwB9)yj>M;SWMB*(~>1wB@AfHG=b*-Zy;a@CDJ|$Z&Mn{1{y;7A>WO4vKdP1&xs(5RemaO$AZzX_{NV;=|cXd#q2W}|vP~9P8M%k%->k=LB'
        'e38jQbJZsiT|zNx&Lq|#q6TH0?4B-E314Qr-i|k@h%0g{)SYl?4!JwZbNC;xbrB|bBz&HHN#3M%d2|j|EOEYi@MtGxL|_GX0D{Vxgju&9kOL=)8bC|LK_4|}'
        'B?&6<7MZ5A2ul{Kar%Dumq33tzOI`@@xc=3vg*tA{U_t=@oKcJFwN2(cm=Pze^R%4fwXWvD)(o|)t`-K-M6KV@7A7XG+T_~G)`_;s2%I8ns2rTdmWzi)^1R)'
        'bPw0^448Bo%;v#Wx0^$ZKYH-=Z*%FhA1`;`XnOQ`aD7hL-~n`X66eb<>)-E6JfnczC#=7`RS{{WcNbsXppF`EEp30c+Q&N*?jL>azV5XXdd;!X!!LWi=k5Nh'
        'W!Hz_9cXX&G;pn>{SjyCaCYdFz3tS{R<~1+J8^G&@uSY&+g>|#`rbDjC-=HT@Lqcq-fIrT8#)$m^YiJEBKqg_z0cyl=0v|evfp&B-{bZ-e8wMp(%+!8+@XHk'
        '>2EswZ)Zg834q%RUV9GU!8OOH0dA+5GXZz2f7_D*`<l2MII;8io1u3Mn8Fdgn62&|-Iu@rr!Ri>Zy)^t4&<XPSz&<Pmrsv`ptZAmc6GO3`P0omJ~@1c!T}|&'
        '<9t4zUX3=#jP9Mo`u!B&{~rGPKT}n*eg'
    ),
    'solutions/I009/checked_primal_001.json.gz': (
        'c-mc(c~p}58po|%z!h;T+yD{D%&4nQ=2U{(2&uh;R-~r6-4eB{mR4vu!iy<RE~Ac$b&{ll%#6mRMdWChrDLPGWo3>wUY9g#A{WfOFU>h~@45ec&iDDg&pFTY'
        'd%mxIJ`6^9G|pJRmYf=&6qOiBByM+Qoch;EE%0*BP1|A9eN)*jocl43bLx>SmPO2uWH;hY6i!aq&RU!fH(@`p{L}+ZD?FPM=F`q(jSi~k=Z6c|J}<u+V=b%d'
        'o0VBh^Yc@`Wv!_u=U0@EFDPH{$@<)RqdqHh<<CdQSKfE9GFQ}RWUSAVWA(BIS;5%e&uhtBE@Yg!SN^ER>)WpJ<(~1ZO=EUfCYMI+_I7`$UD;J@(<<}){Gnc%'
        'x)d+#+1xqy?&Yf&;=V5{y3+Zou!jjr8FdT8SJ#3XJBAjYGfL`|cLzOQ&Z3St_BFk{^04WJI^t!`$d{7yO9#e&G_Y8Wwg&o|9~n{Atb0CB=Ys0>LK=)dfV?J$'
        'J%Wh_3j^nqD|H^9k{j&VNzDtvB4uIR(i{btsyn<j?Tf_xisQgJi6w{muevl2f2_W<`rY0`e|*gUex=SL8Ca9fX8~)Y>fjs$nI76e%T@K0uEm6p4K?)1j%w_~'
        'rdYCHLir`2?}ejPNJHji4sXcyT=m4ljYXPCSPQ;MI@m32-K+Z3MbNsKUO8~~Lq3c4)}DEeW%#MJxm)<}y>qnIO^uPC+plPQE6XWbD%KJ0ADRua#@m&Lzc_1y'
        'z1{kv6KA$<5nLUU-hw;M*WYQZzB<_b0_dBKvlX5Abk{YcfjP3lnJG=Iv0FHduwHqsjthR1AxoTXxmWOfK+RgYD_)dFdbrCLyRW}9fPC5eZp?b7%m!P%*p1PG'
        'MEJ5aG6;j_Mm__1L)(s%{7gnh0L6}U<B$fHr<HT4?A1Dpy2#rkzrx`(!pxhzYP*63r?#eM=KX;)DQTz0A6LIj(xy5fC^KZ?43^T$dVq!5XzlBrl^x4LOdG{;'
        '(9;$%9Ky71%!YDVe#!ga(XA2m)x(+3a(>!_wAQ2g5<FZ7a_MuG@1(=I$L2P@mkzsp{|0bK&bXebbl;uyTZK|8yf9z+akcL^I}aaSUuP-;HdSG&>ulpb;XPRs'
        'gjT)Y?t}o(Uh+nGip^l@Y81BZ_D;B*ouBy%u3P-9q6X<35JWtya+kB4ADS4D+cM1Az<WC`fpBj}ymqPT_*NuUU1DiQm8<h~+{r?TU|+7A@c^v&F_+I;{^JLv'
        'gsBi+iT;Em_XZdFX4B%4demza+>@|CkPXBm^~u*L1XvkffDYM}r*lm~Ari`h*d+1kt7gp20c?`!G}3^4tpq?gUxxZ;TnHd-rUg)3X>_l~sWYzXI!3R$TtEpF'
        '7Jx&@10(~a4uhza{`9RP)9&L*j1#ggM`5G`ZCHKzygG0rq2%OxQsrqgc)PI5AAukBWj{D~00%2MiPgCJUBW6lfFBisb~!#oSczRUsX~R&Zx>zw5cu6X+)RGM'
        'x24+!zLy$x94CZH1k<-uHX>8}ZYu^zQT~96QX~NV+pfF?6p^E2)#<#BQ^o5(Trwh6F9^$t0A8xi-ZA5d1S#8!d#eWY{tE#*V3u=i`jnr&oQ)8hxUtX9@#xcj'
        'vm8JJ|F3xeWxST}5+rf_gmMYO(CY6`gm{XF!&CMIhVH=&VtIv?z%RZ%Z2ne;$AGH##$(>c&5A!am%s3o`>>vPn`E15lZEfVY=qb=<=E_fKdit?>{X2Ro%Mw#'
        'n!zWG?|4b717>|W&r6sHqt&e_lMu2JL~jHs96ADTL?%_Z!MLpbv+kkcT|)OG8qmX|q55$6f#RRPOVuld6%U1{P>P4>e?gp(Q7@iAhSBOPClvU=*y;;t`1&{n'
        '&ajkH;tk-TD2X#TbCBW$J$@HlN8$)M$Qj(mQh%p5=w4=Jy<SmB!**c_H2$cj84EQh+`U&uNw}lIZ4GYS8|;t{(^K}B4gD`_cgF`>G*c<k99~%MX$S39w+_6%'
        'x?<p)sOo?RaP2rn;9rSX{QV#72FYu`7TJ?Yc~IO`q29&bUy^fmFbW?6tk@1q%2grYu0o)sqb4AfqroW+VmcfGAq9c+xBB`aSfhM8YTkXb?58WIqe$o}1#Cl<'
        'Vxu;j7;lIbd;@`Gc*6)w3eX^Yv=eQ4>moB6VGvDDLKv(zo;NgSFMiAc+4-9^NyTr>?#*}m(Hnui$ajgrC`4@&7LeSck&=mnU!|kQ{afDu+Ta|Kl49>3+>-ho'
        's=%-TYvcqg^}kF6uxaZ_c>{Uc7@89j^yl~^u+S2DZn-)sY4#*HScz^MIskP7jDV9|phEEbdM?@=q;i1d?eCA;huKoExrb&Bs+?}`%dbaCav4oa&dB4pbMou4'
        '<Nc^@tvnD&Xo0MKb;}dAqQi`fR*~+~;DiTDub-zA2>AZqH$+ptxWPPcLR}D!+~O65HEpjo%R@w8_6I8vygYwZ`O5ZU_y<dF9*}GBh3?N~mbFLkSMec*m?IP9'
        '5os9n_B#dw;Nc+Olh0@IAfmD~6dNV<*!0NfMIu4X)8!i?am~|pA`Rgpk))<_N8&}>z#ebEK-(TwQ`$caqqir?NuKErh%SkBF_1CL0boz<K(hY=+B|xNiO?T^'
        '&Iu8%z9qSq#+sxGa2a$nsgrRu2A5H!j~U5_nj=8+TucHgp5f}uK*h%qZ?>Qb;(fP7sPFifF7i<Re47Fu-=BY}fQO>+Z3=mO3ZGxtrO`zi)|R^Kz3G+x9FI0x'
        'HLA6Nfys%+IPy*pJ#3%X|HG&fQ4r`u0Au=#puOCNd<(f4ODR<GUQ6O(e#+-=;MFsU?ct563hKt%LuSG7;6coS1Y+txouh7r8V5T5dazq82HO~(9%V$jEmcB1'
        'Y#Z%RMLcAi>QME}tzli_t_k#lWD^WbO++KRB-sJ5PTd_C8|x>~UTCv+Nj9K5LeixP%&q;ow8T4(%s?CsV_pU00*P2NSKne7H`zs4&M0-pw1oT;0w0OHc|MVx'
        'zPVG3Z13K2;9%?MHPkpAwr$e;Ao;8qe-n9izdNlA5q|wuM^FyQ<$B&uLT8XR*)tt$+9fe7Mig9z2G5c4V2l;C#Y0UT+z{2`gH((KRg&-67Z!~%Crb<}5xk?h'
        'APs8twW}(Myt%m+T%uh(;wUT+o{zz_T%t*eBDyFVvmg{QQ-?I`Jvs#Mn+z%7{!S|ln~XxKBk${_00q0Dr_Ygar7<SZz>Fd|ls|L>yIAtK2a5E>h@W=na$h`&'
        'kdu!r+{H5wgv-hF1*}E;T`K|NNShx)zQ<Cr-#x1g5%Kf7Tg=BM7I~-6i191K=S^;!u1&#X%Tx6eH0QX3homti#kvwau6%z|?9?%oy7`)koU}9D_zw+mWU2dT'
        '5&XmJ(>{24RliZ?w5=C}MM-}Vytp&S#~F;dfw63t^wZ5=uhDa%^yB>@%)q`vXXira*xKhCYwNVM*48#?&E;s#01Pdy{{Z;!70C'
    ),
    'solutions/I009/small_2.json': (
        'c-rlqO>ZR0afa^#^dAVGcUKwto%Y!W9Rv&TQL|`dW@XK^)YDCMH%CJXI@mINv0)hS!3Jyy`Y<4$Z1`qC2mKlEYV|MtR)3I9R=u-a4rg~(*ui3Fm|2w-8S!L9'
        'WJP!Kr{Dh8+1dGKo41#n^FKQ~|I3T*{AFI8f3Ry`l^?dcoxf_cS9x*SaDg!&S(BXCZhytgRo52iUC;A!I}ET|&!5kic`^ImUw!Yp-=A%2TcUF{+pb$XjJm0-'
        'i(#zuzj&SN_N-s6&$chx*?f6%iJ#`n`L>;P^UZcWFPGc-YWe49`D~M4UMyO7HVkt%-<++Mi!0ofw>LefcN`vcv0BXQ6`u6d;YTzq<@N{s_<HzJK2jgtw&+od'
        '8MRone5md;xp9*p-51bu_nJ7qEsbsyHNHy5lFL|hF%x%ANG}uOiyuiVVf=*S4E9Yw`{1Z(J-e&wtC7H0BYCgJ;$DrVy>j;jyBdjlHInoyj#|>_uAQduUbIv6'
        'y{q(CCNbkX?YPNJ-08=cjiuk|`QD9btkJRjTE>smni@?%#Ax@18&BPigndezefVgjJ<MkJ$9Ln)h|TWb87JBvZZ&zR(ae*rH2G4EcE9c6R=a;ES!(aK)$Ds`'
        'wR=O4=e)C;dP@KJv}^5M8_nDcYS*KCuSZ6^9vkg?JoD>uWVrU@rt!qDNAtcOP5XN6BCp2@#Px*Tt|wO8^@QQB$A-He8}51>*sdjxo5ud)TC0gRnP?m9Uz>50'
        '9XE|9pbrxmQ=lJ5fxJ@)WCX!|8%^l&8w}n81M@fx-mNeAP(6r)hj|0}hJw$fz>X<U@1Zl0KS^I8Up@qrd4YSfyg=S11Yfg&aDT8b;tS*}a0ULU@`86859FJ)'
        ';9XJ>{<N|~_1>lh@_s-ty;F=|Ukc<w5WF`L;bCckd=(I+uLlJ3XixB7rv*<*!Ts^SNI=*r^!<Bl^dJtNHZPFJQgDB;uVX|Ic@NXWM>~TL)i>$k<GjIx-X5y2'
        '-Wz=L+UT8PV7|!>{&cqq_Xpz`Jo5G7!@PmKOAO@e6%^#le|tDZ0m%*AH{Re&+9}BU926e(2Ju7n01o8KeuXGstDx}y<p#rFdlt@Lwe`H8*Sz~E<L##x=gY2L'
        'H2iP5o!xvgbNrdiJD=NZ>-B1V#}wxmd9!I9+P3S<b_3sPnU~vnonPRoujbpU-Df$M?W}8czJVNP7j1p^V!qj~)>miCRoBi>1<s3kcVFDe=hW5kY0Yh$^{e%)'
        'Vwi5W`v~d1%eL+Hto`_Mj)B{<w%Nsc^=da(pBI~(tJ>=eOmo+MyJ&WwMJ<aqe4N#3eXH=reA)7#3yCMKKfcV}8lu-hNw>|<+p?|m;%?(+H4J)x-PRYa{^+X~'
        'qFcSp^W|(O%g`^*`&*qaH`_J3x3lflMT6Qem)p(5<lT>ZcffnoxF^YWwSdqt+R)oRR5wuK`R#dI&*%j&^Xu8G`D$?l>4e!n&lf;tH@&_5Cra7%Uaoh-|KQ_e'
        '<K=R5d2z8?@A<fGf7!M#RzuVIx(zg5Zij(yRJ57pWjEVTdvnV8aUtwK3Vou!^VdIE$_KCI<2x(-(5fd}&19?n_^!h_G`s0$KRHJD_^#sit#NvYG&zK*>8oXW'
        'hB7@xF=P}nOCi$~KRF`_(@&k6sh-IPR};eT+BIo6Y#_@z+*r_EyC>~|JUNo~M8?_MYvP8z!KUueR7-}9Wm$)#V|jK9oB7^)Q$r<YJvMhOOe{S;c})<}2SlcB'
        'Fysb1H4RM&(S#692+@QPeIR6VW{TV~jfg%XGS$H*EtWprv0FUr2z0DSdlEAro4lq5pSHLmh#2BU4D%x9fXKuRlZY6Ch#`m=f{0;=m?I*SJwl#6&4@WNGC3BT'
        '_cSAhF=8kqhB9IpBZe_z7$b%<VhJObFk%@amM~%oBbG2?2_yEv$kc-qxna-9)RcvFa4i}35KC`y>=w^D0v#(diP_|*5wQ#rOAx^(|AXs^J9h1wv>P^%WgU)n'
        'c-9eE$AqSK?TH9G6>Rn$Y}&#VMQ1K_>Qk8PJ3Q+MtRu3H#GbAd?Gf6;?5+*#u&jekUQbS56BadLQ6E^GXrH!+W+-ZgqGl-S1Bw&RPV5Fzw1>@`z^EyVn!>0V'
        'jGDoy8H}32s40w^!l)^Xn!%_UjGDoy8H}32Xb6mkz-SIIs&V_YJq&}<Fc=Mk(Hvl$>PW0(+A|skqdCGj)nVvE=-j7SG>k>VSTu}9Ls>MGMMGIMj77s(G>k>V'
        'STu}9dtgzG+cmk~koIYNSjM7dELz5*C63XO7;ULvv<yW{{i3BTTFRnjELz5*Wh`38qNOa_Ba0Ka5ELy#(J~Y*L(wu6?GeTM4|l{ZI)b8O`Jy|pIB|nxH+a?&'
        'SVts}NNjG3jU;T^1Vu+tbQDF$P;?AM$53=f6ek~&SdXUj*VOFH?$azf#-d{^I_4HVVbK#7J#mZvfT9|=PowA=ik_k9S%mh)EqcnLXDoWkqNgl+%A#j1dd8w>'
        'EPCb^Jw?$|6g~Bep0Vf|i=MIQ8H=8=7zm4juowu7fraS6U<?e#z+eo-F9wz^1`1<1!Z_8zCQeukl*PbU42;FVSPYECaAa}Hf^_l(#lTPu48_1u3=G9^L~-=='
        'NLY-7#Yk9;jK#=UjEu#|Sd4_l$XJYQ=Mou;k^03*S&Wp$$XJYw#mHEUG)BiGj1wK2&0bTZGplQ6_GuI&Lorem6G1T%6ca%)F%%O+F)<VqLopE)6A96Ydd0+0'
        'OccdLQA`xY#86BO#l%od6vaeibYd(f#$sYDCdOhqvN-v4Hu>ogEsDMCR_tZBqHntueci3-`));Fcq{tGTM;OSjznjvCf|}P`qo?V*WQZ1_f|(TC&zQNhg*j$'
        'L8umls)4=zR{Zt1qVK;IeF3iM8*oKmfh+1Ug;r!}Nk)j%6d@ZM;WZgvl;KqwVT{tcj8NApH>H{BF3r0P@3OqhQ2{;e3ABgmfz@c<P^5W7m4=sTc%6n9YIvoF'
        'mTH96YUEg~Q4<}+LbP5Zv|uB&Vk5L<Bdlg4v}hxmRuE~`Ml{>{2rt_RuiFSM+z74Q2rb<Rt=$MO-UzSW2ru6Vt=|YO;0UeY2rc0Vt>FkO;s~qah+)2z)^UUu'
        'a)efLgqCu|Fh~t^riMFH!xB+3+?Vo#j_`_((2|bOnvT$-j?k)(7#i_;Sx0zXM`&S3Xk|xeX-95qJJS!ERs$>V2&?airM{Gwc;r~)nHtQ~TLSHgY_LQpsc4VT'
        '$1qBHsYiINM`*D}XthUZxkqTdM=Yh37JP(Pe1w*Kgw}k77JbBWNG;DxS>;Dq=|>#%rH(>Mt3N`^KSJw2!U{m*7^S=fB#!!0UIY?e1rlBc5?TimS_l$a2@+lk'
        '5=SxRwIFevQ(6uZS`QLh5E5Du5?T@xRuhtAQD`hQD+`GyB}$=%A)%Eap`{_AwIN}}A@S6idP*rT4+*ai2`>-{tq=(<5ecmk2`v%{uM!C_6A7;q2`v-}trQ6@'
        '6$z~s$!W3Z<hwg3-+(%N0d4pq&-(K2x9cu0x3kTQtljX%yz{<Os_NcXEv*Z_>y-6bN*7bksw+m77=snBl5w_W)oPZgeKvh|+Dkk?{Vv<>uuVd&)i$eBknFP!'
        ';#_pnQVF{6vM<JX$;PP|(XXTU(yFd_qG>j|n_)Mr#jCbH8QJBKECg_Ui>BsaUDd{j?sZe9cMcEid@05&=~4={7b)77u87M`$9gmJy1kmWpPY>BUFef;v3g9*'
        'bUEday{kF*y=2#k=+ej5_f=ZVRi|FnAW3kGsiib?e)~<duHBA%`}MO=|L1Q$`|WT3?{~lX!!Q5(*|X1n|4*O&>L32_kN^G2uYdmR*(d+;+s}Ucx1av!ul5%`'
        'dzLRQR<PvDHhfuY-SXn2i`};sTNj<N-iayBm>2{$%f(Aj&L&+N{$Eljv1To~4={s`(b(jBXx6A3DZj8hm)#s(E#}L4J&02K=88(nX`5o``cj<qsdGW)&cN1v'
        'uC9YkT2;A~>W$Z(Dm8arR54n=r6{}a_noSyn7&x=owKoq5}dEi7f~t~k<dxVC7I4gfTtxzVAd<30&8ohOD)~o$pb^JuXZ-u9ORMSE1MkHHYW5IV7Ba)>s?kZ'
        'mF!!zsYTZp6-?LneN0_!xs-t{SokgFS?1kWWAkGEd^u2b5UT4!sa3la`cR;vq@x2<rUqX?Z1h@t3o%Pp$yQgPH&IS$6@4yUsBb6K#ky_U`ql2cj|YKN(AmQ<'
        'x%8=K6#~fit{CXbW^Hu~4X`Ambj;3s(-kcela2US={oyZf%YiRy1dOtdzFwnYklXMgE#4mPo?%oOrLr<z1$U8sJM``@8Na2kVM7c@RtMG;n6(9S--qd2bi?3'
        '^`U8FOYF5PJy5X88XvW4SmV}3_)F6{+ZWR{Af#--0@T&?-oJ$q7rAav^#LE6yVk@=aVnerOkKmXz3rQ|)#qrEYVhH{7uVOQ;okvI%h@^eXnk~T0dm(@M`A0~'
        '4Sh$0`3D53&Z_D?Je}`KhBvViyNYEFwNzgP*kHvYOey8z5#+IAv_-4i^}NovSEpX4?-9|QL$tuuO;K4J)k>^=g`11YK~FAreZtdQ6=<*^#2SNem7tu*Yi0PB'
        '^z*CPeEABCd9}WpZC01-+K$d9s8mWeI;Ymx5)n#kiatO?PK7QxTj69n8(Y-D>j0cW(WXMu2JOkCwbbXA^Tqr|3}>_Cq@kNWC1s>XQqdy3o)M8+J(gCl5}>sL'
        'bS&HuRuw`-s1-3Is<#zm)?On8Ixc9ftLqT~wT;#r<)y&CB2`E=_SH%?Vm;Oy#0jQ{tH}v2dvJ=jmDW8vR`zXMU)+tA;<RaaEP{=)xeKkD>WURm1YY~(JL4fn'
        '(;BWt;qe{Rr2A;HZpc9%Ez0w@dcMvVFW~7aLP1%dy58EC-iZ$lZlpI+MLYa0NG9+H2~_Kx?|Yra#n?eT$S<sRHP`|Z8}k%G?NoJ)-yL#FB#B;mUy{S(F%nF{'
        'qk^qiUp)lz_$wBqsH#h`6K4xDO=NhTE$Iow*$2&oJleUGlQiQHoK>fhKRU!6D<ua5vJk8Tl+twxwnQ}b*0>s_la$0GEqelaPW(=6p}_xFQ>q{Vmab`0h~?5('
        'A2M>Rz6=>W(k>)3l3dm$_b#-Cya%+kCy}Pim)#K_MC*j-DTK|6!~nKI{^yZc#Xcb&Me2nFv1=6qbvDCNNW)Yf7Mn&8El(oPaPq-Ho+QZ2y^XLEQmvpn6Z?P+'
        'xG$+{T?RLVJ&s2NMH&WUrh-Kl;d|hOO3~^G<T)G=a^xpSw7O=5BW!p299{4h*dlx>klWi<p(h|^u<z;>b|1rL$YIY^bv9jmbY}B>J?|z~dzUMG&5+paws{qM'
        'IXGSTW2g(!TEkS*BaMd;rS(YCdjt%nt#rX<xbDY_Ghc3o159S+a=tji<1(TH01eR~3`E;oKLn|S45PY12iQCYUwuQUMI7s}@&hi9L!yPq65c|VZC)&flUB;2'
        'z1*}TJ(A%`RPGx#DY0Sm3stq$4@pMEj?1Uika!g3;ffU84?-vWcydS$ZS&SXUZ7(*KV9k(q1grnBel>YfxylUZdidKgXJ7z6QwIwJ4Di<N3ahe^~1Kjl_4{I'
        'tT3yKwkKwDgHP*b`z`n}z(XnE)tbTS`C?1oK|Z7r$sq~qhoz;4t#{BC@vN&RtJXn01XZgC1wVysyW?Mu=~zq%QAkIP!)_0GYUvfClZW~`Z0oX7lCwto4F4RH'
        'DZ>dbt|TQ$UIT*i6UcL7xlptB*|-i7tRG%)2zC%)7U@S*4c<}r3MSGX`}U~1C>7g1XZq^!qxba*q`7M@?9X*D&<s+W=&Bc^9Uk70jKSw6@1up&F3R?OYtCt`'
        'Ge2as*sMd7Sv`qBr+KQ?$oTMZNEA{+66%KB3(*uCoesM2psRMslQq&ci;SQs!R9Y2>`Rf3JeqB6Zhn-Xx7oeTMT7f|*kKKCNU8*Ep#tO)?ZJ+?Y#l%vY=`VH'
        'D(Q0<JC_ogve#1Lqw!g{ZJsYCyfpYkrVMJZb3qD<1+G%W?h*@1)zBmi+bui1n!>_|8x7bIV()IT4a)H1kM@k~%jIm5*U#I{u1hO5WEfypceS;cO)C=drwd5c'
        'kt8D@Yv2~{7>Q%w#R4zhH|VDGeSEAOo6GrW0Cn0T`e0Znys8?jfkKctV<+P*++QztSYfe;5iKH{tyt?;NtN6l9kF&NlU>b5JFazumX7I<3W!r33?L=N0=KA2'
        '*TEV{Has*22LtD06t>C87$x;COR-*3ElBboyx;otm;d|8?|%;2KKaGpKYRAafBCOJ{`z14_-}vr?AiB~iu&0z<qiw}Ca^xu>(RFr%kN=22shIT87r3XLCRb_'
        'JY~c_wG|aj=a6m;I~{DyJoF^B)qr>cr{!v~$Oyc+&i2@NU{b}VCzA5yh57B-Zb$oCpp3n0i^!~7fk{n|l(7>4so~>?cXrLH7~sbc<B-@^hecunHcvV|cpZM8'
        'h_~>a9Nu*!qF^B+Z;aTyA_oZ$L0P(Li|UX$bsBCTnG^CX<7<SoS8dorAvQwasdY~z;_(&z{v5KS`zYWaivj!nE)Ney5Jo1D;XNEyDMF*qd3X^Z1r7$Al&%x_'
        '59BmRmyu_^)oaGRH{1WxW~8#Kb-NFs*GRmz>4v>iZy=v4$_%fLl7@fr*zy_O*Us6juu*T)G!$6^jGm()SADE_JDE0g^_J*045N{B*9z|%puz~dVS|U=9WrKY'
        'J8kTTL??#W>EfZe7K_TEU^D8TNUTYVI&9<gP+e#mzRVBrcA~?MxFNT~z7sAjAa}?19R4R-+bNeK622(0E76s5e(wam+~teyozhOJh`<K!0D$UTl-s>}Kn`3q'
        '_5fBR4#sSOl@_QVdSsfxBP@BSCfM8ApTqjw`OCIX6z@FZsaEy*Zv4gk<$OEaG%U?-I4Tcb^`=s{eSx%a*Q#$$pKL#wt%lz`KEK|1n%QbS%gemD+G6k6UblLA'
        'I1=#mjL7~H+m)fXR#&jekiqN=SHo;hZTy`()xZ6vAN_E1{4L@4%7eQT1}BfMY>Rxc8M6MHS*eepoCq+KQiCJba=iBWCALxX!$P|`l<@~g25%}~$KRkn$h<>r'
        'cK7$E-(q|7TiSQ0W}YbTSPa~$=;mxhbJ{y~Jm;ZnYNm&-haJ^<xcET_b{?*sI=1t3&Y^tM>6vdlL-P$MX-=J|x&QOCdx{tz@cBNA`-Y=HZ!G(H2ZBCqe$$78'
        '(j!7ArDdmq9=bp8(9q)|qDO}wE_mYsq9@nfKSuP>MGg}^KK+XxDLU4~`5O=P-CKSM|MOzCz4dQ@_}xE$`ip=6&Uckc-#I{vg*Sf*?*WIj^Kl<NzrK0m&-VZL'
        '`1FGbCn&tk7Z>y8^V$CN;Txy0`xwQyzlHz)A7%g+Gy'
    ),
    'solutions/I010/checked_primal_001.json.gz': (
        'c-lpidpr~R8^`6k;l~WKa+|e~Tt<}Juo+glR;OIY%w^;<Dwk$tn~=Gs6Ec^fR4T1?a1x>#C-?L_?sSN$hU6BB-*o=?{quf(zR&Z#zTfZb`8<zi761_Y>Ys4Y'
        'U2<$#Bq72di8MA0zZe}Q!YFmg@*7fc;HPd&4H6HHpQ-tr^t}$Ms8pHSwhYs9%v?^%_1-Vu>@7ekPDkMz!Y9@q#J65t8yl<B++7~*Xx-WVR31IG`*m#0t#x~0'
        'kl(P>O0h}WSnuj+P1*X^(a>kRZDNz8VcSC8Z1T6=*{<7YRZB@u-u=4U<<w;Tes;jHe9CvHhClWtw8>_6ZRD}h+U(h;r2Adxo04j~;+wYbb-6Wdzg=2eKY=nq'
        '2Gn0^q&}Y+TW)E=lrQy*X;9nka}!qg=f2CdnbYE1Z&jqTR_CiUoKjq<qxQL!)x`9&_!r$)J0>>UK62KQ2uv%^F6gaFabEw?Tn6qixC+Jz3PfXEQO6J;4K$>{'
        '=d}%czIx<m5;Z?l%1z^`wQje6<k8DbzZW+BG{ev}-+e03w*5G-lf5&W6TReYx?NbZV}=>jjNLBa32|aZK5<NEa{ZTD*s9)4PqdE~VZ?Ys5Fbz9kOANLIG&dW'
        '<EJuAJ@GjG&D`JQvDNM2b{M^fqTsF4TJ0Y9)_CP!>b$HA-sd4{bu`d{I|Mm$przh(U^QK1w{lrE+d%ZCz%UEcui?YEx;_jSebxb)+yY;95P6XxFvEzvAPLOg'
        'i4^eyzhE%l5w>}Gh^2kNM>Fc6`~zc(;BONNI*3(yZwcV$xfd!3L>pxgaHvhS=COKx*y1Q5U9wI+j`U3^wD-g+kC1*XS}l&WEfgaCa#q-@al=}o&tAz*eg|JY'
        'B~s)k0Pph-Y*5H^42;KMP71UU)!ET#Op2xq_&K^!6@EH!!%i5+<2rwfu$IR@&XGMZU3JtvVN+~2fwX$p`U>g0chC%b`9eXq@P0j2d4&MqV;Z!Voe|crQ!f-q'
        '=2u)kCdsa#3ITeR6mu`N-w3M@t;t3sN%ymd9!Do{vR7^IDo=onr+QO6-}?`zWk~+`<Li$D#uM`wW;e`;jmZn!Eg`ah*FBmVV*WjL;md|uWpVPOpF780dM?5C'
        'UHb%+bSwgSe31SIlk;`5$rP_@Jb@^xOacRqu3hj~%}1I_7q}ynOJ38K#}E+Kl=haL3;`_7p8BGl5Ap_{fH5SsfDEK74z9&iy5SC3!53zyk$Jte3=Ma~j3OVi'
        '<3Z!mT)7}7cLl@iuF>c$T7G|(+2U~o7JElN{GIh0)w}cRwF-b}jQ}p&?dr`)JsPJV#T#}|YxIu<OU*TuWSJv*cyZbfWj<Vq`Ba7d;byZtU=)z$j(m$}&^*@R'
        'V9c!uq5_b8Vi-$1x~{Fn;=~gPmc%8X0;;?eWXzkC*#A@P6&_^VKB;OFVkrfWGFLI#I);+RuHr9Cx(p_*euRnMPPLacCuml_To_JAl6f}bG~;zG5R)UHAHbw$'
        'h@Xf12DT;ZrI8Xm;<`Yx&mrn6X%*SzObMdklrEI$4{y^SDa2*m*`3H>^do%XZ2+q>N6Z02$5B|Nt;~0E?5b0G88H8SJ_A?0)C%J|hoD1By00;J#0M_I;3|Ry'
        'Lzk5SO>ukC)pN>pD6%~Vtpp`>z~q=uh#;W%uyKaCfdGo7LE>cL=(=HJfP~-m*D%O9A3zU49*Gl|MyqONNEiqJ7_^KP4F@=w22*l20HgI8`knBMw0`~7a1M(@'
        ';du5AH=olF6-?^g8hKJxcs)3K;?$d`yu~|#Uc`;ldnGlVA#ZXfb#IxiV@11NEHn3o3J}sPPJua@=L&CwT4jn81qd*cQ-Bk`i{J#D6W}V_EUbW1d;#_lNk?fQ'
        'faNDnkBL)|x$;*I9CFD3?4Un?$m+T$`BYpTr0`5!G-Rmu>5ne8PUoK^n=%ThQv4CaFM|JLQqPbt!2iNw;V}(Bl7tuwJ>Q!U2dH^)v}l_yMG@dQQeuaEJ1I`{'
        'dU`zn1G71EuOr%!ONYU#)Cy`dP-5nb3j*q|DcbgZ3j~OIV}qrA;>>`gg$?i-7s6{i>aWG-={Vu9lp7S|qLmwz|Ao;WmXw6CI;DnMhbvW$kDeHT1L_}~k~Js#'
        'SH9f;11!}$T!=&RTClWZ>q!~nk%CPSaCCS@ONq(h+artADK=R82!~I11pG8mkR2Ua(SkhV^6hnt@If}OY51pn7-aPZN{SP36GdrCU_K39g5-Lv3woxF-<CCd'
        'T04$#H?DUarmW+a&4c?Uk7(2gMksHH!s6P5?i>`QCP7fA5egHXGyD(jr8z~C5Wqsw?U21?Xx*ZV9JDSpREizIQfJU&)`c6()fxD}LS;(w1(_%NU5kX?2%}7{'
        '4tp;uF(Wvk4-It-Y_n+E$QrU}YS=^k9?oYCQCp(d!<W6oHhv*w4}r^;VH@7dEhn2=yYD1^4uvY2RA}kaURpE(#P|X@h{esqk^4+wV5U$Ydkx`jH%GV`5;_ZT'
        '=&IB9930Bxs_3Du2nw>ikt|PSuW*AG9q0aC?0^UPe`ZJseMcsHEoVQYw0<ueQ2e|$O>uO)H<Y!s|6;>>@-hlxn`ZGVm8<dT=QM?fqEzcv_e}hFv%#Ef5GF1^'
        '*ovB9(*E>2-u^*A1xeK`(e0S;<)hIsW~)4yAf5~Y62H=MMSuK&DbD4aO0mh54YVHXwfqr`)ihkmaYm&WsnOcW@M$r^5Y8qmNb|pCoi#7sSd3}3&*z@ceN}p$'
        ')tsod==o95GXr&<8>#IWaCNNj(EZO_{S^$F9f>KxIHg=ZQG5Y^kNkKp=Cmw5S#pqW3N7K&t@nT}inNx3voDv4757{Ar8<*J`F7gfj%8x^kw+5cUbkBZN5CLF'
        'zQr(jYuQ(f({Iz4dX`ik3RAjb+-IlztoJBLx@twXx_#dIAGJTMjEl*6qw2-Z<~a3`<8J0ok$ukEtg8BSZN*-Xu`>lg{=EgxUkv*D#qpqa^k?K)qL5E6C%E24'
        '&ma|~ep=_UI_ZO(SU9U!2Tr(TqX4X0!6LfPpiJ_C&1Io*r7NgDtRAyRkxf44c8gJug)8&sGTosiIwpkr6=z2K{0oqD%?d`B)k`5-jK{ncq|K7~hq)WSztXtZ'
        'jrYt6qfV-J5&F)C)aiGa2A^8z#SWkOeMGhEpPb)9qV?0Q&KEa7Q5%fnXA$~M^{d+=`7()QOMd`ka1#S(_Nsshms&tTZmAKreK_f$VwA-cE-lO__8?^L@XL}z'
        'Yy(cduo>Cz(9-Cj_D@L%l^pr1Y_jDP&Y@GvL))}y@nJ9~<&&I`_WQ!HNV&B;R?)@%_))P!;6kuvv3+8go3HlG!o|*D%;jR&Id|Vt`@+Ox32vHSb=$}`T)uZs'
        'C6#=vHG{#~bU-kBj7$g-$@xIyN|t-k#5P>nac&I;39+b4Kcr>gA%B`3iI>Oh!Gv9V>q=fG+0DU8m)Y|Lt=AokcPBij7fDFmwaWBz_rEomh^Bf)Ss2|jT8QbU'
        'ZM`e&&?gx!q;}K3y({h1pEsPy@21VYEBotVn<+_6aylRhpK1p!KMzyj@s%?ei4{~Bcyv##CrZGLyHhS)buL<XA$p&Tk$>F|M0qNXDk^f2m~vcNa$dL#qa8pM'
        '`e;>`=|1lU{~If`irs!G-Bd=pJMJX6xtGoSGm+hLiEk=1+7+Cv=-ux(O1~{JaR+tZtKaW=)oqFY&c?O^4M>IyVLd0Wp$GGDbZ+8ab29DBOH|;52z)1llc=T0'
        'n@e+^-wnGjEgTi2>h_TrAeqpWz*D3Wl|W$)F3qb?1w)8v0Z9{A(u4zK#Gpm&%q*pBze?FBBC@+HCbHHT>mrC15&0i#VUc4'
    ),
    'solutions/I010/small_3.json': (
        'c-rlpOOG7MamVil^c@CsUam6oo%Y!W9Tpa#qqt~fW@QaqYIcvhdnnEbI@mINv0)hS!3JyydKi#THheRngT9P+wfYwRS3l-e_2<qGhgz<734+7Ptjdav_+><7'
        'MR)$>TYq+Pa=O{(?ZxKw&reSO>U=wYnHQ%Y?All52d!@BuiETYUR*R>VEl*9gk*x-U-5F)wFP?D^Ss;+1FY8bv-vVFW*>d;qwjoowyAB2&ed$YZtXDYrmoJ1'
        'u}=T;b*|f!eziW?zGx@&<@p7En=j|vcGAr^+x5I$Z0D=xU!3HVO@4X4Xx+&$%*lLnvRW=KaaZ16_uRhY@SyY6VqP!tq@N7GqG2gFzu?!`!>{t8`rxKTk6H{`'
        'o~b)ccHHDf_xVvv7`4PvOBxR?YNBl{xeTJ;yJ|vqnGjywMB7+?8Bajs#GMm!(8oFKn|}Ji(I9$u*CdytiCyZ^aF=Fu(Rfyu?!G=Q{itO$qsx&=F4L%GXOVkN'
        'G8%hqkV_d0zO%=@CO2*xi@vkQy(#a^aj$7Cz8;IOC)7R`UypgZ)RtOSKg6=~0K>`y?E36+hP|&qHPI#$ZBK36XAd;)vv+LW3FA)M);yJMpKQ^pM=sj0i)EiZ'
        ')U@_-rd1=;jxGD_Ps$&^d&}Op*;w;m#I)vKti2kU_G<KitC4B1MhdzboAzp~pR2KYu13ba8tLY0Y}~7fb$caxqRmXS*@-qceuN)4g^?;`Jb|%wug2EBny~KG'
        '*t%ERjGM;l*JJVZg#Pt}0dyqM+uV!Z4`$`r7?yiYPfUw?5H0dBSmY^Lkq5DI-y(kuSkxF6c^g*Dld<w3ROHG0%6;R00aTvWuS~FVe=r7%8p9&**0D_Z6?rHs'
        '_Hn4lA2$T4_c#Q}V?)q0^^V=jGxe|_G~ridiWT=%tf;SRy7Cro<(<<a4+=sLb}arOu-u!#dz;+K`|DWVj}Y{Bxo!9+2z_a+d?``rZ5&JdO2G2K<n|j{-Z3rd'
        'sc3n(yXI%=D;0+xnzYD!k+VEJ5bgB-u5cOC^4?~+Uz5$y+p+RwZ*M19k#9W9pO|OSUyVTY_?L3;oR(+r?aThB_buj+{I>s_-SeA6k-Q(YOv7TI3>Nv)S^4H2'
        '?mK?hBJL|vNc`IPmdEp=-uYWxdC+TI^*G=1wM}yWlwSD{Kla3&zG~}vKd*WBk>8t7`OcSJJ8$@Bxt(2qf_ePe<vX8mZtL}GeMeKL=XtYf9on|*i*}9ZYMGbY'
        'd7Yo*sjueS%iU+5m+ho$b-sZdC+BT_@?yT(uGW_)%T?D-Zws6k^X|U5lh3KE;Zx1qHtSdGS;a8jZ1+*?dzWq7>skBJ#T)~-Wo@(b_3G7btUfO`*H^XI=a}ZM'
        '{bp(HKC@jGZTQ%?^Y%vLi}|wUK^GGBP3w;?a<_))bx_hx^I2QAbza<U+^mK{@2~FqqSYUM*+O)ymwCRN?PMAH#V38E^W|o{M)!8My*zJF`^9p*d6>NWaqkXz'
        'ZyNU`*{&848b%v>+cR|yC7$2T+ImJWc$r_%Ud>mFBS^QH?elyARCd$b%YRELyWWfSPWbPCd~Cc}ZZ6KxSL;0=H|;Om_Qh&wI$gJc#*6JR@U@CIv%KtP`)O}('
        'Gk#nM`>zb#Qs3$8?=R(p*Yfe5C4Oktldb0CyB_G!Y^R&u<QRUkHB7d~$<{ReI8mg1dWN!_;`nMZM<J6GN7|?7Dbo{`NJb%Z)l+lTGx^|hVzRq-&2BK{2Fq@6'
        'W4-O#J!uc*0g<#P(!RIvRELl!Pnme%!6v=8@>GXo9c<crOHZ08vRl~HHJiGo=4MmZhKZ%8Ev^Yu`oPpgyCLnCv`-SH4@6A~6v#l4v?n?<MSFzyXd<q#c?+BP'
        'G*$XY)#TFy?TNG}F#{^rK~2skzvpVI!%lS=LX{y@8A6p|j>-_M3~^M3P-PBOO<bSI_0x{ZP^JuH$}px3W6Ch53}wntrVM4uFs2M+$}px3W6DrpWf)YJKxGM3'
        '_5jtyIBa}3DUl^mSpt<MuF4XqEQ89j=w}&ImN8`+Q<gDhDN~j*WhqmZF=ZK3_Q=%KSejX!KxL<)GKh><6Hx8iHEB0w980dBf@;^{Sw~<Ukvt-i_9?9P9l{<V'
        'n)VplV`-0L0(jODn3>q*h0R{G*=ss`&5W)M>tJTrZ0efYT~ovBIN75Ky_(Rg5A;qAWLbw}9iDXr))9$NY0BoB@vD#gPIYLiD8p`{GoPkcGkW!r-l+~Y^~pWp'
        '-hyoM1YgbY)eK+F@YP3rr=G#)uBq7xy@t?h2)%~UYYy~Iv^#c#Cr=3MhDdHmq<wPpvF~BCCh!{Sdkv-6FnSH6*D!j`k>1INB-XRXcdCOLomqXFUc=}$%=wxl'
        'y;D-Lxf6ITf!7jv?E&72c1zkFd$4C6fptXkh)Kt5nd7xIaj+C#OX0N?Ud!OM3|`CNwaoQemN?iWx>I6lI(^Nou9?|2v%98-*VOVl5KHRG**ik7BlJ2#uOpt<'
        'F?t=N*D-n>q1O@D>lnR`((5R_j?(KWy^hiA7`=|s>!|B>)b%>bucQ1r#;;@iI>xVK&eyTj!7=CSsPpv%Uw^=N>W0Z}n<w7aGk!he*E4=S;nx#>J>%E2%)wK9'
        'J;m2kd_BY0GkiV6*E8qqDZQR04xS|rp0Vp0yPmP@8M~gkUQhF0Pw5SW-awphAkH@scmsnsFn9xlHxPIONgV=%H&EvrD7}Hw8z{Yj(Hj`OfzcZny@ApjsP7Hb'
        '_XfsqVEhKgZ=ktDV9qx%=Nl-#k>DE%zLDS?3BHlx8yUWl;Ts9Qk@((7w{4N~8!5k$@*63?k?|WDzmf498NZS88!5k$@*5eyk?|WDzmf7A8NZS78!5ku@S6y~'
        'iSV1)JF~<9P7L7008RwpbO3mAa*Es`Y}$n1MEOmW-^BP$jNiogO*HvU6yU^On<dI`V*Dn?Z({r=mOmthZ=&f#qWp?tH4DXx7K$J|bXfY3$v1#Qhi4sujuqMC'
        '6YC(g3&o2UidQcbFJGu5%ac8h3gKx_pgmLzLe)V0@ve*OK~oMi1%XsD6m`nGE~*C2VPIg>VjQi;(Q=$nu#XkFsj)o0CD5M821|UBirpi0{*3H56z1Mgnd7B7'
        'UYiq&wop$kLS41+3f&t@bi78#i*&q7$IEm=(SAdnju+~LRqBM5>O?c2O>1>Ri*-V)bwbN^!s>ORnb+1deHL1?lk1}0<UNKD$CW_PriDAXuG~!zN7W!y4}@%9'
        'y%So#6I#C$TEG*{y*91k2`}Oaui^<S;|Z(d2`%J_p={Gyo*0&p&}yEra-Ohyo*3%2X+ckTMNfE1Pk2pFXi-mSRZnPHPYflS*Y(8kjD(i<gx2<i7Waf!_r!3t'
        '4Mp2<w6AM?qaIe{6ISFCOUY(+KB0v^u?%cl=@VA!6U)G+#XjNHKH=p);q^Y@1wWw`KcOW*p*26DML(fcKjCFR;dMWug+HN{KcS^Ru{0gwwLh_(Y|EWCD*y_s'
        '0E(k%JL<G)8Bk~)P-r1gSS3(cDNtxFP#pEzycj6F8YsLRD6}3Zv>+(7A}Efs%}av9Yl6ayf<mi;Ld$}3T^F1jjjBOYHE5~^hBhk>%CR~)b%&v2SvHnq9iEOA'
        'XisE=B|b^T?h!hFMm8@L3a=CjEfor_6$&jD%5}AH@;O`&jBL-zrZq#MMMI%gL!o6u@sw;&$-YxJy!B1LTi=&Fd|h?;+TZ%(?ssv|FSfJIi>%%7ZQs+PwRBQ#'
        '5Zf!AZRt}Nq%*zlY7Whm(1{Wse2~`b794t8%Br`q6e;EO_BUT|hHVmJt+rX6f@GgDzH`yx))I8zWnYZ(l8sX_qF+bxrBz)!v^N{w^{|`O;#FJU8rkKLtoGUU'
        'EgFbuUDd{jhH%RC&f$TbFU5EzT}q+$B1PNM6>+)gSg%K3w^#G_<69$p7y6`ItX_LDT~0Y<?`qC{FWGe>y7aO2eU%n-)u~rCND|y)YAMZ}-h6MhYd7QGd|CC='
        '|M{EGe)H@9`|YoP|BJtV{`|Aw{nKZ^{D<HF<9~nhtDil8{>gv*=Cj}Y?Wh0w%l$>qpXc-Q6)gF(4PWhCx4ii9eD~ev)<tKmcVdb&CI<0cmy4I6oK3nk{995d'
        'v1To~4={s`(b(jBXx6A}DZj8h7u_6OE#}L4J&02K=88(nX`5o``cj+#9~V^a3~b%!>OhifRpnNyH(qzD)ZBSd#c2JOqU^p6d|Nfe^u>DboQ*Y<;CyYqh*G(T'
        '0OOELGM$eAPfLoxtXDt<*49p!TDrHB2ZmZ-?rgR>$RoX1HaW0uOz17ZY}qT<yR2L)*|%s@i>@y!n6B^pn7Y_<DFa!s@LS5W%)2kr=f(VNIZ$*Es_R0jRl5}W'
        'P@tluqXSc>246sI^jdohF-um-R#%}nQBG+UeJ)+7Zzt6Gx^3F})$W_p2Z2=3*~2gyuBT=d0?78R80gAoZQ*koU`a;ln4R~gD_SHb8}Yx=b@s6W?NOd}d7F>+'
        'Dj{{&`pz{6Z_*c^O6`r9KJ^lH?g}haT*%q?@H$;cqGE9P;XrnHG|zC>FR#@BCar6IXxi8kd+kaO6l}7_N39yxxOEZ!(sa)D#dHk_DI2f=bv3>BZz05auG`!C'
        'fDg@GYht80mCb&puHo6<_RZSrb2Ldc_;BBg>uc2T?|`S}?3{VDKDxF5x$Da#u@&luzN5kXL#J$KRrMa8&UYoln^=im#WIIls;>fUu;Q~sr93=>JXVahXmz`u'
        '*ZKDHwwLL9L^S6REiiRcRMtkd5^G=K=Av@YlZ#!S@bp#%8Z4bs#voiJDChB78O~HVyPVCJudtX`>&w|@b+NAP=xl;YrDUUXYJDvcp|qyx12p7R=#sM)PNuW5'
        'MIF2jz$p}MDkN>to;+GheSSG#%&*08HcL(#y6IC=M*1$m&%x^%5vkQ<Y4s`rS}Q=u!VO_nAw+~)5i_ECTQO$sHBzACg4Vja9uZL6XuVNh3j8Zlg;Zl-tyCk{'
        'W4%F~V0yTkoZzwtr)XPg-J@e=-?sI|-B>A3n})|C*eIL3(5k7fSOG=gwNJh?9%3}D;aU_P-$6~fk0$Ge9OTiWoVC^2I-kFQr>h7BWqsTA*1q%($z6jR=}lD8'
        '4nGCS1pXj_YMt|aud}!qJE#Zwh1ISGTVP^io<gXds*dry%MQ^<yz;&zhs9$gn1V+ITd}@+2;%W07N13RDR$y)L8gfeud^jRfjIl1d5}jtmvWM39D=jzH1bD>'
        'xMQW{U_cgvb%0X3F2R<FrrsJ?Bhu-V#3L<x0(oxvo!CNw|F5Q0K>{pY)1nZ|rLR6@<XAnB4Sq<|(U@G;CHF40hP(%~wI`9L%$MB}9z^Se=P88Eio^i6LH_5F'
        'Sj9de9YyMe1hH!s0(CaSQb@y89u}KM5G_w4&u~u4L7pVY%e{@T5>l<8I}`hW47e|;YF!35q@{U8P^4inW-3@@5xxgbs1&W9K%T>KLPvgrM5}8?IKp<P&(Q^M'
        'fi1$90=d0y6?y_vCU~rN>^_Fgki(v->TJ6B=*;G9J?|z~dzUMG&5+oDO=YWU6;2oa80tc_)-aXyNaG<yX+4tk9sxsXD_w9IuKTg#%$J+txT9IQm@kg-xQyrk'
        'KtnVL1JU-@4?!v+!>Df10XC1pSKkn75yv{L{D8~jkZ2*Ygtw4on-`1WT&A*UFE{N-k6`NyI{SuAO2h^?Lsc#HLy{4(<MJsrBpyY1xFQAjgU|^-o*Ys`+q|`p'
        '7w8zyZ!h(T&}@T(ky_}HKw#$vH>|*r!Ez3<iP9CT9U|$_BiM(K@WW%9HDsob6=rqb_QY(i@oC*`zXd-Acqj$DS~EC3Uu@|+$cHo{IV3^-u(Z^$^$yx1o^{n^'
        ')jEiWplbD?;HQvncUaUh9g7Je3hAhE*zF-tExkf?@=#xgZCy4>a@I(n;h$qN1#Swvi=+g}Yd}zb0(ov(F4XLOHm*Yi>xb7Hf*k~yMf%ZH8_uHY6-=Z(_U%!1'
        'Q7X23&h*vcSMTc+NORX**q`fQpc$k#(N!--yWw39k}>$a<bAYo+C|yEZ_PQ4b>@eR7MpcwGOH&M=yslJH8MUt91?|;kc7G+_d+zqMyG==Jm{(&@??#4%_1Wx'
        'O0fBh3j0!|Badbqo0}izvo^c8xoB{|5j(8m4M~-NEmVL!qCMCVm#qUxgYA$VMkRgjV&_sqQ}$X)d^A4mw$1a!gqH@N$do}1b}mRkvA|V|*j-{lsT!JuVY_9A'
        'S5sK{aH9b`LhRiwwm}(Q{L!9qeX*P^^7^b@@4B>7Lxurnbyr)9*|Z`Nf4YEF9Z53su?BA8j*&R_T`ch8eS>Z~-^a(wvALMv4xmn3L>~+bg;!N$HBbl=XY6F0'
        'h5PHp4l6A7Frr0dvlVOIDyfp&qa)Vt9K*}mXvei~(9$veQ2}wPg8`(ZSl|{_={i^g$%co<;9%f<jKVe<8Kb1$WhvH6ss%~@gZEpX{^EZ>`Q6VT+b2K&`{&R9'
        '@Gt-MhhP2cAO7v{o<IMtQc*vDuH0e4UkBEwc|H2JV);Ex2jON~A!Ef7K1i91ho_9#r?#S^=^WCHVW)$QnTMXFwi*ym;Iv#V78!vT*V!H$4@|1q^h8qLdSQNZ'
        '66Ddo7ARw{+9ERRR$x-oBW3IaKx+8-;hkNxDhBv5#5g3j)nSpCfX$Om4_=3#C*lo!w~qR|7E!PekvB$cUXg<YhoCH7wMBKvoH`A+kIV^qmhm;h*{e2ep%5FP'
        '@6@^{67l$oet&A=(R~!~kHvufewT-bA_yZB$nYKxs}!Np=RCX!kOBvTO-k1Z{0DLxq|3;&-s&~u-ka^t=bRyxU9H=F0KG=ytxY%Voq7ZLR8eMlb(A#xi^rDF'
        '=)QK&W`&J<lcu4_5@7Tk1-a^D#oNiWp{ut<uVEOCq`Ovl*8mkp*bN&z?Cy{;W7}zCKO{Oa#7-9v&9zum4h5T0_e5e%TGU}1r-$l7)9__}c()TBcEk<2751HQ'
        'X#u%Aw&(Ca(b`VA6p`>niCu}Vl+%0XZRReYZ|{_LN<{=Va0dWX=c3&1)dO<iqOk|C8gVdY3#_z21<@nZ3?5<0Lp8zP%>ESC-_BpQeWG~h5l^+MPj}-l<}c^l'
        '*`{G>cAMRSw(7c6w|#-MaMyZ$p6Rmvc(yvno%5@mr<twRv%JiU%Psbf?RBdchXX`!pD5d3V7oFD*Xjy388VoC;cA%8Z5x04PW5kp>4!hqV7!UrRQKnRP9AjI'
        '7WsTLWc}B(QXlH!eW7zoDHwS;u=jZJ*#-7d^TSHJKEw6<M+mP=U&HaGhtqOTcZ^}`^RqeTKKtl<AARS$H{1>-zir-LY<7q2-qPN&8o1NZ^--$kcJI__zK5=<'
        'sUEr>cCzo`;s>4Yd$@M$l;6)ew)Rbj?Y{BI-8US(J9Yf-{?AYEDPnvc@cS(88%_?sw(RGfAN;WSO`j!9PZXY%mK`2^=>EJjhL4Mgo-};8;Em@E-@4}hsl$gZ'
        'a`y1?>0k5&;;|-9-+2D_-ttR0pckv{jf4CBZ~ytzpa1)}zoSHb`v55x-uxxJ2Rzcw$$fZsb^XMj?*H@g?N27$Lg8gTKc6qpX8Xg+ubsl~a}?kDGyMI3dRc!9'
    ),
    'solutions/large_scale/I011/realistic_xl_20261022_1.json': (
        'c-ri}U9TiZa;AB|!2XAWzS_aC6aF0@(&}oV0dz6g)oLyV7zji)dAhq+Y!;VQ)JQYf|GxHkM3QWG^X!vH>13741V|zoCp_Z~GxIPrx7X}{{;&Vb)6;L>e*4`I'
        'AHIC^{{0Vs`tHNqci+DM&0jtJPp-(d_g}sH?pgl*H~;02Z{I&X|I3@NK0JN@{D-&iKRkc`{PolC-+ue{!}HVIZ~yuE+Yj%)|JSFs)?Yt;`|iWjo2TD>^XA)s'
        'dj9bA)i-b6{^{w>@813J;pyFnKR$o|^q>FXKmXnTb^P)B%Wu9of9%aS-+XyIjNI}5{m&oi%lB_SynX-sx6fb8!+iMuhv(}(U%mU&ck)nQzW?y%56@rz*Y4`~'
        '&)>*>|NQ(VfA-DuhvzT9fBx#-58uCk?*8!kU%q?(>cjKb@`vv~eEIdW02_Yl$G<s#>+82~{v<1Y|K;%#l;>(c_}#m2-hTD3UkdndzaEzSPHunyPd|M5hi~5f'
        '?#(w}KL6?Y`#(H?D}VmOcXCPo_`e;0`1It{7eD>u@lXFaSw-aY!#8ifAJ^D^Tw?21=n%C#k4KjKL%P(w7nirXM<2W^*W21(eEHq?@810$9r=e3Z$ug75#D_J'
        ')$`LI<h{Rt`uqR*w}10@zx_M;qvwBq`|gML|MBam|NU>C{^9!n{`BTw{<p9H!(TuB{TF}x^yb^IpMLtor#Ig}iynRZ?eia+2rp0n<&W|op8xyP-#)e9J^n(p'
        'Q2zPNw;!H<|L*%IQLZP^#J6(c-S=<*@b=p`-#q>P`OW*czx(F->5#<J`{xf|i0Xay%@1F{{q_&-mfyeq7g1)!`1Z{=zkUDV-B<tgB%nV0q?%W?`3dZQlAn9?'
        '?Z3(cy!q;nZ&?5Bw;!JWAj<tCg0|2XPhb7<-MjbCPk;Y6?u)0t{hNmPx7WY<!u^LYp8l@=$LoLk?bq@jK`RFL{quWt?!6%X@JBJf?*zfy4?n(vFOHx1>EHhN'
        '2CMw)jhMvS5C7WU=v5rNp69pC`o4bt6IZa~KRy4o{QvKs--x|_czXWlXR%@VVQl&G^moS#x#Bo)<A1ME-+lk}^Y`zc{`BUbp3j?qdL753oqze$n>-En+h;NG'
        'A7AGGEzsY~lmFKz0sYlC@A&8TTi?j9zx|h|uinWoi8MbvzkfO{>92ma>-;zO#XtPx7f+|+U!O|;tGo&M??0N=&#qim?;kHu|LNGo{wNyrKi+-Ye)rthzLq!f'
        '{oCLDz!voMRt)-I4?N#DfLC+*`5kN@KVg0Te}8!U&u_kwpML)G$DQ>5ICqAh6jQWZ6j&ttUDNbKQQrzw7Jm1;|3@^S+0qZ+%B%hM56@r!wY;Wxva|8VzWl&D'
        '<2k?jAkX*V?H~U5;aN7Xr{DeSPYUy+mHbxJ;J3g3;hS%Mds@Ty@BaJGcHpbgT({xl=ekYn!}GuV?8@)oeDnU9EB{}+&Q|i_2R<Rc`9Edr{?nUpj>UiTBaScS'
        'jr_oy2sy-ZaWQYcY$1f>?|%0z8}N@?kNPKnc=MfHa~F61;=6B}gnstfI>7yW@B8r|{_G#Se|dUxU;O#M`|jUk_wVWF|N4(#+_7?4wsKsya$2@>Ubb>sw(_=Y'
        '<@&Id{a;vlkm$qox&Qb4Fnxa9%4ylkdD+Tk*~;6pmFvS+_RB0K{9=|8|H3z>JWQV-w{l*#a#^<Wwru74u$BEXO9{&?CH`WT(yuf~_+k3|xRuMYmA7Rp*N3g_'
        'msv_!W+`!*rKDw+;+I*9UuG$OnWgw;mg1LLN?2woahav0WtNhcSxQ)DDPftVgk_czmRU+zW+`!*rKDw+l9yRZS!OA5nWe;KmJ*j)N?c|sahav0WtNhcSxQ-E'
        'DcdqjNy{uHEwhxg%u>=aOG(QtB`>p-vdmJpWtLKxSxR1JDS4Tt<YktUmsv_)W+`QvrEJSArT%J`5^q|{Pyh1sAGzl|@-JpjU!4Q8l|S{B{j!zAvX$d6_MV3m'
        'Ia~Q7U)e8PIV@W_E?YVMViJ7Z`Hii7PtN{vwHNEos@I+EJ#OXvi|NMWDt<o2m8~}Jrj~uywQ+7)Ez!D_{j!y<Htwe9@>$o$xn)&Ke%Z=l*~(TMcQYFPtZL)_'
        'l0HAK{wXY5IWAk-YU9>q(m%!8IKRwN{4z`N%Phre<8H0|dDq5;WtI|_SxQ)DDOMYIYvq6cwQ)Z?kG%flPrqi2Ny`d7cx7WuT2{!iLa)(hV@z6B$g)B&(Pv{!'
        'T2{!iLNC#0V@z6B$g)B&(Pv{!T2|=u$qE@`(ioGESlJkpYb?bWlebnf#^f4HF~;Prm5edD#!`$id5=CDW70T+wz4rMAM>7#*Z8TeY>df!A_HSge(Wn7WAdID'
        '+8C1``^r`ucT>xZG5L^K&KQ&T=(E+vty$R^lef?tV{*;P#+badk})RNtZcP$YclD^n7k)?FvjGXm5njE#!`$ic~6GbYU3WWvN0wtEA;7Pg^V$2Ss}{`y+)sn'
        'F=<&L%L=_jpN%nTSs}{`y+oglF=<&L%L=_jpN%nTS)tD-D`bpGV@y6`Wn)aPu@qxW-df2RlWQ!+7?ZbFGREW@OEJdeJ^E~nN#h9G%Ep*{%zHLo<EOT=F(&Vc'
        '42&`Pv9D~5$$MgGV@!VRD_d>cO)WFV<U?XPV@%$o&sH0^W@Tec-a>DT$u%n*WAfHY#+Y2Qvem||$)p=&@}B6y7?W#OHpb){OEJdeJsDQ3jeE?>#+bCM(5I6X'
        'GRCB3g)A%d8htj#q-BLHEA$e5HpZl7g)A%d5`8wtq-BLHEA$e5HpZl7g+8CGkTE8WG5Ls<jWM~#Qj9TqYb9e$uCWwjOx{|_7?W!(#Tb+K=(8~<jU#9)8)Nb@'
        '@7Z{bpW4dCn7k)4FvjG^zOpeU?}?#}G5N8tY_)MWwagfk4~gZBF?o+ZTW#E$m5niZ3%xNW*Q{)e$y+NKV{*;PRvWh_lWvU3d!h$pOs-kk7?W!(#Tb+KWLT{>'
        '?lCJHW74uhpH5cD7?YM2vaHZ+^w}7bmKCzB&`b2$7?YM2vaHZc^w}7bmKCzB&`b2$7?YM2`h2oN#+Wq5<Rex##^f4HF~;Prm5edD#!`$id21zOOs=sMV@%$o'
        '&&HTEj-ah<jLFBmXX7<~YAYLK@}9`R7?U6S%Ep+yCx$l0<j20U)yCb_GGk0WB$hMA<URUqwQ*}!Hpb*F^v0N6v$8QJZ>?mE$u%omZQPnnx-lm2i5`qGxn^Z!'
        'Os=sMV@%$YVYS-0$E<9ONy`d-I$0rOOj=gRvO=%XXJbrSR>-nKFVSaXOj=gRvO+J>XJbrSR>-nKFVSaXOj=gx^T`SsW6~Itk676llWQ!+7?ZbFGREW@OEJde'
        't(A;1xyDkAF?o+Z8)MQqg0`|TCLi;jjo0|8t!#|Rdm;m4On&Su8)NdG7}^+<AN$Hy8+TL7j4}C;Sk4%e_vo|L#;sY|7?Zcq8)I_K%Ep+ywURL=*Q{){aceT^'
        '#+bY(dN9W1nw5<)xyDkAF?mmh)oSA&v$8QJEi3ftWQB||X;~r53cW_3jWKCiA<GKAM4yc@X;~r53cW<1jWKCiA<GKAM4yc@X<4DqCo5!(Nn=btVr64YuCWwj'
        'Ox{|_7?W!(#Tb*fRx-xq8cQ+8<URUqj7j4N+RDb5e9U_`UgM{>vN0y_i42S}`LVBTjLCaqXk$!%>?>Ps+)XVr#^gg{Ib%%Tqt8|ww`OHyOx{9ojL9`C8)Nd;'
        'O2(L6v$EC3t;wVtWAdKp!5EWkRyM}u8cQ+8<UJWytBrfi%Ep+qtk9>E6*9)8WrZv&^csCO#-wG1EGzU9eKy9VWrZv&^b&nG#-wG1EGzU9eKy9VWraSUtdKD#'
        'jWPL%m5njE#!`$id21zOOs=sMV@%#!$rzJsEX5d;_vo`RCXFL#D;s0-G4I)Uji1`e#+bY(GBC#E$G);LChv)%jWPMLuWYq(H?_<dlMjjIj4^qSK3i?vnw5<)'
        'c?-QUCfBTNjLBOo8DnzI%2pe<CX;TA$$O#)V@$4D*%*^+EX5d;_heYDHtsPi8)MS4LZ41n$QYBB6|$_*YxLO|la>{-tk6sJ*%*_S6|$_*OZ3?ola>{-tk6sJ'
        '*%*_S75aR#LdKXh#^fVbHpb){OEJdet(A;1xyDkAF?nkxV@$5G6k|-@qtC{eG>)LHY>dgryl3MzerhWlWAdKJz!;Ms`^v_cyeEb>#^lGovem}j)G}jCJ|vbi'
        '#^gQvY_)M~RyM}uE%e5iT(hz<CU31|jL9`CTW#E$Ou8{9?};9aF}Y@CV@$5G6k|-@lVP>mxW}w)j7iH1eL7hoV@z6B$g)DO(Pv{!T2{!iLNC#0V@z6B$g)B&'
        '(Pv{!T2{!iLNC#0V@z6B=<~@68Dr8IlaE;07?W!(#Tb*fRx-xq8cQ+8<gJyAF}cQ4j4^qSJ{x1wID)paF(x1Lo{iV|sjX~`$$KILV@!VRD;s0-o*3E~lOOxa'
        'RvULy%ZxGkkXX(bllSPe)yAz^*%*_z&>LfN&C14@ytR@sCfBTNwQ*}Q>BgA6Cwef(<eHU@F}cQ4j4^pnhSh509<#DBCM_%U>12hBF=<&L%L=_lpN%nTSs}{`'
        'y+oglF=<&L%L=_jpN%nTSs}{`y+oglF=<($&nGKnj7eimK4N8KOs=sMV@%#!$rzJsEX5d;w^lO7<Qhvc#^gQvY>Y|c2-?cVn0(B8HeTbWwz4rM?}-eIG5N8t'
        'Y>df!VrXMbe(Wn-ZQM;QGsfgYVmV_>-lNY}8@Fa<V@%#cZ;Z(`D;s0-)=I{hT(h#(#;wVu8)NdG=)oA1YgRVK<Qhvc#^gO2R;!JB%*w`?w5-sllNB<?q-BLH'
        'EA$$DHpZl7g)A%d5`8wtq-BLHEA$e5HpZl7g)A%d5`8wtq-BLZpRABECXF%qh?R{oxyDkAF?nkxV@$5G6k|-@TFDrbYb?bWllSPeF(!>8Xe%3I@-gq(c#WUh'
        '%Ep+yCo(X`<j20UF(&Vcp^Y*5v9D~kaW}Qh7?Tf)<%}_Tk3L&%+?th*F?kEUF(%inY>dfUD;Z;Q&B|6Aw<eQrjLCbV2V+dGS=ktqYb?bWllNp;tv2p4D;s0d'
        'vO=FuR>&BWmKCzB&};PB7?YM2vaHZc^w}7bmKCzB&`b2$7?YM2vaHZc^w}7bmKFMZvO>m~G{)p3RyM}u8cQ+8<gJyAF}cQ4j4^p@C1Xsku@qxW-lNaPm^6-{'
        't!#|R$Gm6bHGXO<8)NdG$iNtrAN$J2n7k*3Hpb+~zOvQE-PAH;Og<!*GsfgS`fRmvYgRVK<Sq2Zm|U~6F(z-VWQ@r*D_d>cnoPPeChv(Jj4`=pWn)aPu@qxW'
        '-jiXq+PKH8Y>Y|E3Vk|RA!AHhR>-nKuhC~?Oj=gRvO+J>XJbrSR>-nKFVSaXOj=gRvO+J>XJbrSR_OD|3K?V47?Y1!*%*^+EX5d;w^lO7<Qhvc#^kM)j4`>!'
        'Qj9Tqk3Jh?(l~;)vN0wf^PY{@_^GXIjLCZ<17l2n>?<2%@}3yl7?U6S%2pe9Q_GAo`H)!77?bztv(?6}S=ktqx6m77a?Q%dn7p-;F(%inY_)M~GU>*cyeE1v'
        '#^jonjWM~#Qj9TqPlnZM;~ulJF(xf5^yy@Uj4^3hA<GKAMxTu_X;~r53cW<1jWKCiA<GKAM4yc@X;~r53cW<1jWKCiq0c8PWQ<8;Og>^|V@$5G6k|-@TFDrb'
        'Yb?bWlebnf#^f4HF~;OQ`fQ9z;|SWy#+ZD}dp2I<r?#>&Chv(1j4}DKuWXFTdtzu~On&SuTW#D;Ei=aCLt;5&Ox~l<RvWiwWn)a<LT`-8H7grq^43bmm|U~6'
        ')yA#Kq#I-Mp6J0ClWSHs#^f4HF~;OQ8CI)}d(6tln6#|Wr;`;j#-wG1EGzUHeKy9VWrZv&^b&nG#-wG1EGzU9eKy9VWrZv&^b&nG#-wG1KA)_RF(!>M`G}Q`'
        'F}cQ4j4^p@C1Xsku@qxW-df2RlWQ!+7?bztvoR)(BWNodWAZWY*?5hg+RDb5yeBd+#^lGovN0y_iJ^@#`LVBTwQ)DK%ovjoiRFwjd5=C@ZQPobjWKx(y)h=&'
        'tZa<QTPqo3a?Q$C8@DEtZj8x$q6cG4u36a_lWQ!+7?by8SgkhhF)JHm(y~IIPFBbmla>{-tk7%p*%*_S6|$_*OZ3?ola>{-tk6sJ*%*_S6|$_*OZ3?ola>|w'
        'e6m8um^8-ZBUU!X<Qhvc#^kM)j4`>!Qj9TqYb9e$uCWwjOx~l<#+WpYpsj3-$;Z5B<28P2D;s0-p2)x$lOOxa#+bY(hBn6J$G)=F#@*C1V@y6ImNUlWJ^F05'
        'acfpK#^f#Z#+Y2QvN0xatz?YJH7i?f+?q_fF(&Vc9*i-$W@TecuCWwjOx}}Wwc5DHtZa-)%L;uuSs`OgT2{!iLa)(hV@z6B$g)B&(Pv{!T2{!iLNC#0V@z6B'
        '$g)B&(Pv{!T2|=u$qE@`(ioGESlJkpYb?bWlebnf#^f4HF~;Prm5edD#!`$id5=CDW70T+wz4rMAM>7#*Z8TeY>df!A_HSge(Wn7WAdID+8C1``^r`ucT>xZ'
        'G5L^K&KQ&T=(E+vty$R^lef?tV{*;P#+badk})RNtZcP$YclD^n7k)?FvjGXm5njE#!`$ic~6GbYU3WWvN0wtEA;7Pg^V$2Ss}{`y+)snF=<&L%L=_jpN%nT'
        'Ss}{`y+oglF=<&L%L=_jpN%nTS)tD-D`bpGV@y6`Wn)aPu@qxW-df2RlWQ!+7?ZbFGREW@OEJdeJ^E~nN#h9G%Ep*{%zHLo<EOT=F(&Vc42&`Pv9D~5$$MgG'
        'V@!VRD_d>cO)WFV<U?XPV@%$o&sH0^W@Tec-a>DT$u%n*WAfHY#+Y2Qvem||$)p=&@}B6y7?W#OHpb){OEJdeJsDQ3jeE?>#+bCM(5I6XGRCB3g)A%d8htj#'
        'q-BLHEA$e5HpZl7g)A%d5`8wtq-BLHEA$e5HpZl7g+8CGkTE8WG5Ls<jWM~#Qj9TqYb9e$uCWwjOx{|_7?W!(#Tb+K=(8~<jU#9)8)Nb@@7Z{bpW4dCn7k)4'
        'FvjG^zOpeU?}?#}G5N8tY_)MWwagfk4~gZBF?o+ZTW#E$m5niZ3%xNW*Q{)e$y+NKV{*;PRvWh_lWvU3d!h$pOs-kk7?W!(#Tb+KWLT{>?lCJHW74uhpH5cD'
        '7?YM2vaHZ+^w}7bmKCzB&`b2$7?YM2vaHZc^w}7bmKCzB&`b2$7?YM2`h2oN#+Wq5<Rex##^f4HF~;Prm5edD#!`$id21zOOs=sMV@%$o&&HTEj-ah<jLFBm'
        'XX7<~YAYLK@}9`R7?U6S%Ep+yCx$l0<j20U)yCb_GGk0WB$hMA<URUqwQ*}!Hpb*F^v0N6v$8QJZ>?mE$u%omZQPnnx-lm2i5`qGxn^Z!Os=sMV@%$YVYS-0'
        '$E<9ONy`d-I$0rOOj=gRvO=%XXJbrSR>-nKFVSaXOj=gRvO+J>XJbrSR>-nKFVSaXOj=gx^T`SsW6~Itk676llWQ!+7?ZbFGREW@OEJdezhz}(Og?61V@&=!'
        'mJ*g(N-)Nxt!#|RSD%F#W71ZBX(rMblWQbsjL9`C8)NdG7}^+<AN$Hy8+TL7j4}C;Sk4%e_vo|L#;sY|7?Zcq8)I_K%Ep+ywURL=*Q{){aceT^#+bY(dN9W1'
        'nw5<)xyDkAF?mmh)oSA&v$8QJEi3f#W`+LJSM70Cz2#x2BY){ca^0z_WraTWtdL)3DPftV#ATL}elbh2tk9aQkY8pgVVR}GWtNhDHA~44vy{&}E9941N?2wo'
        'ahav0U(Hg|GD}IXwiL?>-J{QsV;`1f?89HqQsOd8iOVb{zS>eOD|C-OKaPF)%UMcTW+`ErrG#ac5?*a7#+bb4J+HGAzsyqnGE4ExEX6Og6#r^VF~;P-W#zJL'
        '<-Ba=v~1<LY~`?QW&c?*CiBDe`QDZDvX#@amE*FN!?KnAvXz}NCT(S7OuqOm#2Ayd@=G(3#+Y0qL1Rp=S=ktq_r%b~nEcpRw%WLxT4s#Nhh+baF?o+ZTW#E9'
        'R`$P|r5Iy!&B|6Ax5iS!FJ>vmm|T-dx7xUS^!a0~jWfpNJ#n_x#y!STKE>KNV@%$YH?rEe$5_h8S{rAK$wy~}{IdLMSa#BI@5+AJ%I;y``1I<P@6Eosf7e+d'
        'zsyp?uVyJ}nWdy<mXelPN?c|s;bAMsWqFXeED!R_SxQ`HDRG&l#ATKemsv_!W-0z*&m5QKL4G+)3Ck=cEVGob%u>QKO9{&?#V@lI_v)3yuVyKJnWgw;mg1LL'
        'ieF|aewn5CWtQR|w(>7$DQ=mixMh~&mRX8hW+`r&rMP95@;I$a%T|7zrNldPzIoZoY1ztg*~($r%6{3(uh)&ZY~{3U<;Ph{y7Sy6En7J*TRALS*)Lo9^%4xr'
        'R*uV7PRmw)oTdE5l^({obIbU4ZW-UsEql*?*~($r%5mAsY1zugn6#CRF=>oRTlw)Tf8LBq|EpPwF(%in{CP7b{jXN>v(8eCF}Y@CtBw10EF~|q6k|-TS=nmi'
        '?pgU`sEsqm<URUqwQ)E9{oi$MoG~Wv(PyiTyLtWJb#0t6ChvLARvULy4xd$RoG~WvS=nmi)>z7~RU5a0G3g%Wv);RMShn)IjG<eWeRIpQZ*E!k?e#1Fay+od'
        't?VA=v);RMShn)IjG<eW*IUPVb<6U4kF%8U2{0zz!+h3zR}RZoUY9X+%QA*;S;lZ3oAz;*;y*&hq+3>B>6X=3x@Gm1ZdrY$TUKA`mep6fW%ZSAS$*X?#-v|n'
        'DSnxy_+^&jmsyHmW+{G|rTAr*^6!B$>6Ya|+_F4~TgDM|%ignJwsQE@*tDM)W6~{SAG&4iL${25=$5@_|EqCcjWPMUmD4gyNy{uHEwhxg%u<Xod23~3Os=sM'
        'V@%$a2Q|jzi&r+rq^<nxt?ZU@G2JpQrZe`Ttvvh2EnC?wV|lt|EKg^=#!r0ZbyGsuv1#2h{-|5VA9co<{6$u_+PF2A@+s8DeTs}p_b@(()yDl>R{p$d<JK`I'
        '-NX1C_pY3*Hg1WfeBQNj?qPh6dsoiOR!&wMx5QFDui7}j%u@U^OYzGr#cJdJEi3=~u8j-JEF~<nl(5WFtTyi7vht^28>cZQkAJxS=x_e{%{M<hfBE|#zWwUM'
        '+jrmo=C6KwfElAQ<eKUwq*T+EQ}*@G&vZiG!X}qvN@epY`OsZ1u3S=*Kk{2CdGD^KS}rcsZQFJyi^T47Eaehi-F(?X@cY(X4r#m8>Z|-p*=m2YkM81P-uG1Z'
        'y4CKg^YJ2&6jP92mM8f0%W}(h+4tyT3^B%%dQ>G`yes<&y1SZ_zeMl019R<vIt6#Bdk81!{*6WF<;esup!<sg_OhiMb;zzHS$R(?Wd5tXkiDLeOAk4QOU)(g'
        'kkjU?{PLdnoaNC%?m=xuo;sa!?%!vQIbXJ%w+ZGD3$ogD%znERS9LL`ecvxz38$C`&~n>l7coviZ)Lk|!CmFtFD`H6Qbdt-&<R01w^#HyZoQJoFUrmPRn9%C'
        '4K3JpF}oZtVl-DV_p;byx|C2(Id6mV$_o=ITm{`f_2$AQ*O(`mMPcQ)%T>_*Z_74tsauRH<`mIDUqqBne!SOwF`3Keo!2m@U4A!+66#{E^14#o;zZ1w2ny|*'
        'h*_SLUFa(2{<7%bB_`))kiENXvFKu!U)(Qc6D80fC%=m|2f^%O6+P=^v4?bVyKI{}Xn9}qf5QZHsrx0?S|*_L7B8|t?-MzTpf7<9@&Mgmjwy@Pxl_)u|Lq_u'
        'm}SSFpbq&W8%;h@_pi(aHb_x|Er(L}UY03bT;9FDi-{Fp{J!TC^q{?NzqnHC3A#58(VvTxEqfyAP({m1oJiW2{gPyH9kVN9&>}J&bKJ9RkX0U8!z{nJU1X1p'
        '@}q9^c|cWUqwy|HzE<)-Vw3we10D8@?4I!iJ&4kamTi3ARY}Xw%4MfZI*KI3r2SRWvBxFq@5F9()Y~2|!HcjC)S<uZ#4P0pWD^zZO#OxtMObBbWr8{sQQ#<F'
        '27T|ApSw7|cdDpe66c|c8tb6Nwa8n(in{cm(SEm`qVB){ybM`8TxH!|745r(65R>9yDHm+Z0$c@eL)FYkOx43vPEt3G%j>cTQ<?#ZGM@p^TyrcX5G3w$~W-F'
        '-2piB%U<@N<hSUPtFl#g$|X0Xi%+sq$o=A)bRQe}>Wk{h2I96j_-LYwq8+jkoxhxWSerO_^ULB6-?}@pN6jw>@$hck?L@C-BdR)T*{@}X^P%Xd#g;C+mp$S@'
        '-TNfsp2_D(UP}<m^!*FXPBhcSZ3e5#M|OT$p8VF`UVOY8cRSBJOIKO<9#P$+Y;k2G>rKS9ZTTwe{*{TA%I8R2--f#10A<_t&4rYWO3b0R_7cVOmF?v!uKu!o'
        'r!IAVSxo%K-6Bn1+E!<<gLvI>p9p&sd5MXI3G6J<m4t1&uyYdI!-+gm4<0+gmHgi#p1*vNQ;%A{DO+?`X>L7gJeTR^%$6i!-Bs8<tRh~wixXLkyCZrOuCnfL'
        'mdzd?bDw|~(-XJi6m=iC1)?kY%Ac4AmtCCOBo334khJ>YjqOAOdkQnmo;Q}Rk{&|JUEJ<cCXyBn7cDA5-OMB|7t`9(M9}hW6yGAI31-<5a&>8f*@<^caCKrX'
        'gVXLsOJtEK`>^vpX7MR5SuAgcIm!oK;@t^mFW!N?O&xO-&q5rFiJT=470;qf<jl8UwwkM)`;>+g-`2AqOfY+*7}U369^z;xexStYs8h~8WRbIMbE2OrWWFm7'
        '7gLAaQZ2PkAhUU67Aj;%bcL^@iaE&+a}ocsP9Rr#VG_@l19I<(ZBcwcx%Whz29KQ=BI+++08z$4J>{!XMI;k@mi?D#VADZ+*$irw;85Sh@DQAQ%x9>bJh<$T'
        '6V#i$GclX2qn39p5m4P#Ij2m*gNWe(9R`m*T%vehvi-|C+pC(L$peZLBU^$X7bDt+u%K+>_*D{Ab$5OYl_X}CS0E1JF4~-iphAq(5wOU9w(moDD1KiQ?^Wzi'
        '+_xc+;-k3BS0Kyxuec%hbh4dE(17zvI5YUy;z@{ulX)(AKmBD1EH7d~yF_t*8$x}Dfu(%{Iw8|6uU-c&U+T+FyrO~*q(WnMC+Ka6dWo|nj5|R0GIw6Q5RuXe'
        'dK*F|K_$E43A(?$ZOuYc11+z;4;u<Ghs2<=BT6XPM?0eXvL9|&S@$n3Ix!<678SO<#S2-k32d^CMV|SD-ODoJgoH3dE$?jKOP-<j;wZ$j&rr)=E5_|l)P1ys'
        'u>D^5&69P_WyoQO`y`vj1hsq^ciFp6)B`U0Fy`#8!tTSkDj!C9C0AkhcW>m$<mpe?{pFIxS8(ns?EbA}*>H=5RWsNkY*D|Y!;VqDt1gKR;HLQ8tBT7+bn-$}'
        'X-n*z#S@XpOqDjNNAZ)&47SKi-uOO|b{4l#oC4Lb#UFLDUHPl5`%FX3A}(>lPSCwPWMdHfkQ-IdvYW9j5V3pwr5@GRQu0wZ>`3xazRh`};zj%~ar^2Fw0s_;'
        'IO!8vi#+7XQklRGySS`%PZQW4HQd5g*1e`UQiNWdOAWSs@9Tw}yo3<q0M;Hh=|_2QX#$%NTApq@VGl~$@?m+Kz>eZf`yvK5fi1335s&1A-R}!tT(lzUG=uHL'
        '%|f?z*e>Gc`xAC|Rs1Viy2{ofX66U;5JyYCO|oO@pDw&s+3w0@KNFjlO<rO$-LSp*LZl}r!WK_OEM&h5JNCH5=aB!M2)mMZ+H28KOAIPOm+Ykn>i*^;QLOl2'
        '5~c|5I>=IlC10031MN}a7EEfOTLdCsY8|vZ^2T9X&_#`2%5Rs6s5jAn@$@I6#(#<=2oKQxFXx(Nx2jGBjcZCG`g-*xnYt{2l3)>g6u(RM*-Z)e>-;ji=Z(7)'
        '`RV!P7`Iz@ON4jpZYSH2ggm^nAhPIPgq;nv%8PEk)8Ii=k|0&2pMAw!RU-bf$yPAIErGS4Uyfw@=9dGRzWHTOrf+^(u*zGLt!{$b75UT(`UCeEV2GD2Z~nkN'
        '1Q>-dRK5$M*R|}!F|x$gj)Q~a$;u#4cgge1En1vkcBJ~Im*tUoY5P^&L%5jSMFO8NgDnE9f=q{<#okH&oUn(mWUJz2J5rhC*6R>1=1X$nlvf#~DckS#s{G#k'
        '-c}OeQrIS#Wm|2j>=SbyPLgqw-9*$Pt&8~oho}d{VtS>Dm!Tp~flw=OuJ4^}QbPh~<HR6m9h7LFL|U_}>_?))S1}I<$=<a*_5^Yk{~)J05pxpfVv|2nA&ciO'
        'w{EA9`vby2?y=%BX^6#fm%v;+8^24$ll-vR5ERHqUWdH31D5@i@^JVlktaFq6Y&uAha?KLO@y4puaI}C3t7Iu7vdNlF`380Zytz;$WokJ@vZBLcnDQOz3h>|'
        '(@E$&9G!C-A>Zgz$aRpSYx(QR)-C4B>ELARPO`U&@0)cg2eCK#vQMPUcV7(lD&^kUA@e9+WSn5G;wq86P%(?Uy%CCwW00y`?;(3?S@_ziQs#pq?|Rdv97wu|'
        '=X@Y`gL1NKlkU<n6I_uJQ{^nqBU_Msi*?K!l?a}Lbq#Z=fj~T-nDcP5Slh8ubsqB@<k)JK$^^4)1k^iCFw3X?!uvQkupy$vIfx}pK$Cl{xp>{2Bgw}^5<&+p'
        'Dpqm~s-VSL5A9G%#Vo4J{*~qXjo%u}>ymVla)#(P*{+;yn8S%~X|)hLL8g2@hR`!RKI8Ik>ehVN;Th%4N0Jn>LK-e}Bq#bxBHYQJ4bdT$7P2AcRvy*ISR_vg'
        '0x1QlLyRPTk4S|tu|(#BU(LZj$>z-e^m$h@Wa17=P@!W^SixT6i8&4V3;E#fIZrTqF;98+a$p`n5n*{!C<^4z&Q|w`Hi+N853yeYmiY4r>OLUgVBdR*CJxl0'
        '4=3b1E<Z1bD0u5@A!Pr)1i>@`Ek7$(uwMl|M22FYVq8~2_o__lQ5+Oq(1EknJ(qH#-i9El!73Bf@~g6!=BupxFo>O2d;}GANX>Y+#1}L6XBJVmn#&eKo?v$3'
        '>N(NR6Z1BNyW{}&tE30eq4|-12D&9{%T?5USef^7sbW|<=)_hlZo&b&_t-)cwTMzh&D!z}z%gp4nA?!Mpv=f+UDAPiN7=K2E@{$^MWW>iXbJvttlR;*U%DNW'
        'i(#FZ`&W`E(-cSH1l_M4UB1Z2PZxFIyg)X=q=OFf#k`c=ySnW)x;|?kDvpGFAts>ZjU`SbbfeCMIy(o68t7C=XvVAyI&v;1d&&fJpo&Q1qzPtmV_nWyLHB#8'
        '1R|F#zk6ctF8keQVl4T>iLcXt*#bF74yI<9J(X;nB&ypto@(Tf>Hytad}!xlzD!WdSDLcytEBsP=EO6jxKD>IyEipI)lFcNDv)nRRbfjUAE>6Fvd<UShvOW1'
        'U8p11MI9sgOwpkUYO0NLJC@dr+7k@zA*!;LXjY<~8m_X=Ju1qis=vy*zr58}tfb3Y0%_TcHdl1e9MQ=)P4>|!PoMIjqarQYD#MAoR|UEK!l(E|-Rl{VhXh1n'
        'f|?>x(f$K<>_N9GseF}m?Lnje5-?9dQ|5sZ9-w<Q5toVc$4v+AlYFz%&n~|tJ0}r7YM*$rR7%t${5rqP?s?<xL~d_>Igs0%U-qr`bb8r|W>X2z$)9+PLwv~g'
        '$^I_Rl&JR*RmkTb52D3syAtGYjq1>Tc_^Kha5~H{%YJ?9ZqcAycROlNr<WzJkaw0j7gte>GbE8%aTC;}K6bIV1NCtB;ah!)c#57C24Q;f^n94X5{D|!FSihJ'
        'e%ZC+)7j-Heg#K5S6TPovAm57=W9CZBI2sDxGHN-p*S|FDrga9mTlkd66UepjItERB&MsdhC}2^j$(FMqJezlZrPW3W%VlRG*sM*KPEbSfOg|4vWEmxbkq{J'
        'Q4(+!^$?9vJ}aL}9kzT$`63ZHz=hh!O89ue^*C`2mg(>mr<d80_7uVdcFCM?ms8emJVlnhTY~NhZ1FF|Xs*H@&mEx$Y*%UbYkLW^D%yF#9-^>Zq4aQG?3MZs'
        'i3)u2+YB{F5%Rky>H(I-o;f);K`lB26=Wi8iMKhRjx*F^d$Pb)*kw3&M3MHYqo&4yyEhdzr{xlid-0wiQ^lboK;D?_Lo?74dXhcT%{sZl+0I1LfpaYJTTaYj'
        'ICPYFI;MSsxp@G4yh?gFOqDQ8-fEa&7N==<6e=m0sQ|jbobiIHj`5$o2-)c*qR<7+x5bNxG65ah=Xje4+C#!4_o;%$Brh-$CZH=PHwni@11%D~Z1Tt_=)rZT'
        'B1VF&6ZLqmh;fj)%(ATw+Y#TEU93|_?PW)hUoI2W;$e~q*iO`g{^BQiYVK6jq#t*=Q%6nuF%x0xsB_`?Bqv?g@On5D$~tOx;R{E^5|W5k<kw~DLgQ2A)Xte>'
        '*@yGqLLGRNuzshKY6zMVU-eC%PreqlF9<?1t=@rmyY>D=;5aUO$03XCTyBU3DYXy}ZWEVUyw={$ZYAd8D^sr5D~$YRE2<IqTpqC(n&)6&yh|8;1av)Q2?TjB'
        '6UY%W;MC%P+)G7NnbXgpL-wr%lAR04eu#b{YO&d?h$%0ZeM?8YRWRWuXoy=?<c^02;@%k$6?3g@CBi5ja(MD#yAYsF5c|Dl7bild>XGD+idX{QDq&on$hfxR'
        '@-UI{Myhsq6B)OX$ed3ZyCE22o6RMth&?i<Kvw>TougN4Pf}<r6B&yHWe0bsjE8qk;!$4oRmlBMbELY<)~;hN8B}p1<%~xt%g!)E4j03jV5W+#aCE6*_Tnmv'
        'lTgLS5%URy9Lack(QZ}B)H`O%22?4Nb=*kAs)%zds%@2fAnxPob}~+or<t;E%-k9$QVvwahwUomKHBEoTsFp{BX%)fJjGggKz)u^-cl<V^g7~l?3!_cIJ)*#'
        'I1%@cCEtll5gAW}3^P|gwi6+HiG<{n7AKH7D4_QHfZVIDeEmeq71aiFpAB*xKg!1F+%A68pqn+q+YLHqLgrlg&S-j#gPQS}CXmH-&JbvH$Px#6>X{D6{mq;b'
        '$Yy^^xnEl%I}Q+Io<No`<|5l>)*!pWVXg$VUUmuDEP7ND2VLUc>J$~s;!jazlP5d2Z=XN;7^s*Xb)gao>6jg-1XQX_Fhi%4N4|==zr3OORJE#@W8zf4oS3^^'
        '#AOK9L3UPoxKw*zOhkqID(0bDv#2KpIO)Lb2UL4wWfonx9mUCVubY5|O^2hR+OsPh6pP}kn4z~2J5DeYOD75Mbj&Wf3QzCH%P&dGiOOXBh&?uUrD(x@onL0t'
        'ym5CVsW-nINb1cmBc=J>R9jxCIVPOgloKl1ID_m1A|pjg5=KanA+hi#@m?CLCJFB4zI6Wd5CuyN9p;w<S-tsXPgZY!*^$+oUKZy{URo{TgdK(gTZiJ;6ZTMQ'
        'x=|jM>Iu7lX_>AD1sy}b{SXsUo$K})Y;mK?{BjElr<cRNZ8z=~Z<S^a`!<2SMNYNdRoYoOJg$4aN_#kQ6oZ$2GODn#5$rv;lxa*u+Cn_3RMIK0L7MVO*=JV?'
        'H0SqH{4JhAyo!1_Ip$0|)(K?!P+d5IRTZ2p>IELbiFk0-U8^~EI%Hf=ai^VxjJsEo7W8J3hu1+>aarQ@D%;V%m2Cpqr3)FL6Y>D6QX-aho2FI-vgJg`p;gJc'
        'Q^<p#9ysHdZ>$Q~L4*q}UrYqvLy{1{?|vfV(#{^-RmMYLPvtml_6cHYF6A?&BNj<OwbZSd0O10!RYy#YQGWFlabLkAZn`*9)Eqa+aR^Q1eG!sLsF#Kg574&7'
        'Er_$7J4uL{;IivGcZ4sJ!$ium4atLriIl~M!&ADN@_=fmR@CWY#*{A9noclF@Cns2s+c`h*sz$rxUB=@f;J(SM!wd?%m>96NHRbkbjXuh5raB0kEe{Zs;OxP'
        'T4E}yawd|l&8?-ki;B9m&H^r+sQX|K=Czl<Qelg;F5<}Ie7cHIlq2JvnzadPI;*(kPt^S{@AU{_Pt?PiacOl<+XOWwjua-SCJnn;^hDyi324zW`QfaC7X7;f'
        'S_d`Iea$DIp$oPA)GS5kUP*5ClrRvS(U-vu;TdUA4vjFTI9{gD4{crewn2U9ACVl81X^;1!jK_OB4q|UlvW<G-&vsdU<nclaj@O{xMWE)w3W#By3d(O$Vb9t'
        '$1hF$(Avv!m``H_@&3kQM^4Kn#=`GxsQZ|KMn4%3<Ul><EyM^tB$<Y~M@7~ww`@0{hk$o$jjXB;n!{9*o+s!$#7X6X1<pW=M<_vSQ9(PplE}Wp5pEe$ql8Ej'
        '{iQU)EMF~Xvt@!gK$%HbL5~qHZLIP{&|9O_J2%1H_~9a>6LTNyPy@+9v5pyjc!I2~VRlsGI!dX;i<YO3L+V1ld=#l`m>o5a^5xtonBi`~ZaXoD9yH%Y*|AR0'
        'gCsd=Dtn!PmR<V7DT59=(&R!yZXGm&-g)UNXtY|Ka|wpUTao>CFgtQ*wedeS)DkRTM0+<~(nUUuJDCYx(wUQ{3N^HW9%LDceEYVmr27Ylj_Yx9RMegv*5<FG'
        '?#0oL%}b3Z>OX%ns*Yf2z+O%py<U3MIPaUlQ&E#{++?GfpiWzJz{>=6Y-OR<>7u4}C&!f&(DXNiy?uc0F^dY;=<5u#d>JzN*8_9xF5?Y2`GU#UArEv0N5WCe'
        'CQLT()Q+Ax{ZjX_=C0PdpP2j0zE$AU#6<(`=q@LVo}dR<9GUO=D(Te2%8f<5Pf%}(_5d+xs6Bm9=nk+`mKV~n+oVP-NHfrp`bqk*XoB{w0AJKw#|*jI$@@|S'
        '4RK#q&b3Y;Qx!+)#|b&~penrq$|>kB`GRXt|F_mYY`{!)BAsbuLy~>k4SA~82#{kh6|(FH5)w<u(;(*_6>Wk%%Ai@afR=A~gn%>w9iUqHtDJi+DW0ZxF3dpt'
        'a@l1cn}80qOW1-2+QS08l%KA?BsT}8hz@>oQ{lj@C=q_0U#6ny#@#f^y>YiEvp2ttl;(E}Ty!r}UmnE`9wI5iFh>ia%=csnDJ0^czl7sJcqmsU$``c^=T8qO'
        '#jX3v^fJA2Z`|$4>`gCYR5$LHprTTJn@`wT2`V_-pTL$6os%f+fIY+%*t#rDoypkD8SVvXzikFfys0w3OoTYUo67PVcgyA^?~I~g9W|v3@|m6pn*(Dpte~S7'
        '7Z0k7(@{g+p|PiI++yux3XF!iwCFjXdkB1KZalwS$?MH8Z?RJ2a+UQEBFbJ->A|X^=FnI$O=K;*4@9*?*5g?tIrS7y%)?n@Y>gqXKym5@$iB6uyGn962;Wm{'
        '?=!hvwn)QfH-Ri+I-JyrpgA)Z-Jb|rK4bEQ-JJ^AANlmFn1_S6jV`IR9FVsm^nw9bV188D;YT@!z4i8)VQz;I;VR}Kq^z_7^b;|Q+sDE0Ddr*bB0e$gMRYm)'
        'mQD9z2Abf?2R{KVt~x2ne1aYwcJX&AoqNdE4mR0NAj)j_PJu3f`6}n(_#eUuM}9hJQ8F6KUQN0V2aYY9ewB3@4jkK&c2U*a)etT;7@VP&cLobtMeQ2lTJ%U_'
        'r~*T2I6CIQTXaN~G@q3t&834T-;&C%N!rl_nEp4qq#c!wxg`fwNt1S@`St{Jq4Fhfae|o$UIL(od2rXoCPn>Ird4(s&QQfUainimd#0I6;MiCN96hz;`2^fQ'
        'R6UZkX#%*&CdHm`0`48^+-hf8SOZKO4_YsrLe7J;o(So76|&>Jl437vF-m!5ot&e7A&H;sWu4kH&>SgIYW#M}U-lt^Kw}?L=D83~4RIl7gA#EjT8IwEHq?S%'
        '<jqjiMrLJjty^J5q!Uf-53a>fDKT^;L@DozWeAZtSR^wiPrv)#v5rS4!6Y`g*C9mOX#*nL(Sf-Kh5naPb;zD`!B!#OAon+uY^1^G0eL`7NoL|J3gX)P`<$gR'
        '(&2<WL<?kUp+KsTsdwDN9yG`jEMz|Mp5p=vlX}RW?wszFa)0to-?NKr<>3luK}C%=iBuIcxkd^gPR#w~gAiWp3^Q{qWT%>7cGTmCQ_Q)4pHRYgN*@%^ZPEjo'
        '2MN)WhpRQ@Ei&)(D(L?1R?|p_J{5H1ZHUvPt9EIO(r}e?zcig5;n(Y!#WR!;y_|9$;?*cS>?TijV2=GOf!9I%vJ-S4&Nhpcm%?W;jG}}cLBYpi&x1+Aju2OH'
        'B59J1-f?oQN;;9ymc8Ue-M^G5zF@}eRrQ92TOii!s682zSmOkBGg>OZHPp4$#EW`w)PlNw&`|m5O!G|LrWrc2(?WKFTC|M5L?`P0GHz-+Fwun#50~KxC+z;R'
        '<0P0o)&aZ6MIjb_GgQ=+#8E_iqVB{&<tv>Y9TPM5xDVUShC3+RtG;=YZFGg$LDTR+!%%ots;J@4^G0Tv$(hhY;=tTLcQaer;&jjy#gPh~fadJ6FwEir-3hDa'
        'BPJFnTtJ7x^5CH3edv<*@Ro987HV6WY`?OLQk<l0WtEVFvR+-#6eHsxO)xV^Xy31bjy-14esMtE3^VkH%Ewy4Op6(qEVRrNZ5uuu^!?k4Y=Eku#bc2TSiaIK'
        'WcmV8eXT>@THgo>XH>|AF+wF?#oS-cRD((^b3*QaIZ>KRcRCevJSHpU6LNoZq#xnWF25u%C)!GdybrY%^=?TC?)Uj+%872=O_$socQYI2#@&aIW|t)_q-=u*'
        'K80eJIK&dNy`|jJo4Xq;G8r-CV?+t6(*k_jLC;`IARXqH>5_ZnZpOpR@1_&gjk_gK$Zd?;1a^xkBp}dXGYE)AN+;~$d@3I$C7FIO-Vf4b5=OnsBMxyPlQ3qN'
        'TVy!Do6&B!?%p`mAUk%T4#Tmrc<fu42%Aov5@B71J-F<Yf3s_AsA;KvkuP+FCrAJ}1c&$z{wl5E+_<p|rk5G(bmMOEwc04P6ZKGGD?YpU)jDX-jpe0YMLk4^'
        't*AI%Mcuzp29wCgsGg|PaM&2}GChU$&<uu}ck+7qD$M@THn#5hWxB+30<5D>^iMdCEk@KF9B*x)nTk3{gw+bYR8f;}tZkcZpoh~OQSe5YJ3xoQYe&@bp{8qV'
        '-Uq|nsFbZ&Q4hk*oN4>3sQVXA3-(gNMAjS}=e=HKJ)Ab~zV+4DQIm2k0$WARX=9}J=ql>oZI5l<R8m1hN23r{KIG&nh8#p{ClG0yV2(5$Zc|k>%$yr1&dny6'
        'L!(wsB+XEg41MOn+`9*49BU0%N%y{md|xljmpefZ$Bi&(io6vCv^ec38HwB@q14C2e8lMhrGw_nB2I5OK@Y)nfmtaksDS3Uu~n#riJ+--6fZREf+pXXTOUvr'
        'Gou2-wig{UOlu|+9GJs!oXD&p+2JGey?W-D?4Gi>i=U~QwEX=Jtr*gWhFR>bRa~h1n4ronPnsqsO~O%p>TROkxsB{&K%EL&oCNvO?y8{i*<mAiccSjy*Nrp&'
        '#OyH7JegPJ=TJ5p9>IkTWjy3{914-Ft#Rm{<~fQN$6tiAZ+qX1Pacrt!6aJ}8J^TXK8J8L#bRH{UAu6&ew0=uxc3r2_HU+=Gu>&wBYu1JN~Bb<5N2kC!SCl#'
        '@j_L6>*+b@I5|=A=-ml<NZVin5&EJEnO;aVCe$EPB+`0fosh#2^HQZKJLQ3Sh?MBJwQcUiJVZ)lYne@=WA=>o;dTWx1=*KEQPD=Sx(=u$+9sIRF*{BMw|I)V'
        '&p^~x;YhQ&322&D5Q^xaIZef|CZL&cCz3h^orVCAv^)izDr%ZoCr;=N)ZNw4QX?@_x+(8A59y1D2Xacf4*3hlrO<9p)o!wm%!xTb_g4#qQkSlR?l05iksag2'
        'JfLDqvcv{DW*S)2p;5<7XCT;EC+6O)#Id4p1Ql*n+VpqBq-G+7j+v~ZI01DcXtIuxx@TR`sWFrYtW`mCG7h)x1l`{aVZJ%qDr(oN{an^jZ&X%`&E^wz_u$Ck'
        'auC><1DFT1WQwiC+Y{LMH=gof9X7!;jh=O*##L=(dsWn}U*{GkqIQg*p%KjiI`*JxlOCO$fo^qiDd?a@_ZZ{C(qjFiI1-ia5vr{Y+R-|JldUG}9<|>a;n3-*'
        'q0KWRR7EY`M}nbw6?N%hi4yL_O9$%yGIeoc_*YSP8qR2$3%{zPhM0VzQzK(U#og^?c@Xr{3^Z9_s2VzGntt!}C~Kex4d!6S9|BQiO=&W{CMKwl(l~#Wb&rbU'
        'D$%kNbpK9ZOwwsl1--SVxn-xtsu=j72+RudZ8nAiTE3GwX7q9a^wx{I!UzZ=Ox>z!f*>KqJ_Ai@Tu4_@52)LTRk@0~2Tku*U-k)T`hMeDsG!lS%l@;=FG<lk'
        'zJrO@dGrw&CKb0pf1h8DB>3i+>5+TmZbyP|cA1c(&hI9qX!F`5!>r`3)*+^V*TJECl5N8c?sd(rxg=-b<M^Q#>dQ`-CQnXnQJh~U)qmq|M_1$7Wdg)FzncJ&'
        'YHD9k+?x_s&?Rt&TfTQ9b${R<iZA!p!LLOud%w#OAwsXpSBVTKkBmZ|T|PoYKfg?O)f;yg&c0)g6WHt~o?@Q^cF>NIODz-Fv9<6kC+s0u@u@W~q{$h@U4u9s'
        'Qwy*18shzpfr-=0ZKVACa*2>4>s8uisI+zPPEKiS$H>gRQ9*~&I{2Nk9z1u-6!1X~%)=Q6v0vc0im@p}#Lic~a&j~QMQ7Lf<xEzzggC*R_?X7c>6kf2mK7$L'
        'U2EWX74&deMWI64PeBjosSxGmi+Exl4y(3HJLHbU2g6BjVKScFcS6oXK>)`Q`4sagNah|nUCQkUS-vJZVkVC5DO@djJaw$CW#I%d9C?Xkbj0v=>5q3J9uKQH'
        'ZrbH1Je16#8i0d{Jx%~at{{3ltT`#i$GNpIYn%5V#;tYkD>~*%(h<C;Y7ZF#39+2tu3{bzkU6KNUy+WQu`(O2@HEuowBxI7ZB~JjwaLDbD^xMJ<6~OfsbY4N'
        'pm|1>sgNr*3iR|-#k~E<L)XMi#!+04Fau007;!izfXS~Vx1E5aa;li=+9LZ{^+S<CJ3MBHsfJk=Ji5BiFcXHut~tcq`^ESNC6d<GK$CJ5x7+L1T*)~~FdTHy'
        't(ym9oHZ%e5O?~uq!V)*{B`kL66|JjspWOFR-TXyc4-4EO3zy75ev;2IVGjIv<%P47Q4s9Id&Zb#Acq2x58lW-pAedav_B-o~Yx~G{n8)Tfsl4r_vZoZKM)t'
        'ZNP}*IJn3qkqXNU6Wwa+t#{*G-!cCPa&8#Hd5D2~DJSe9R@&HSL!H2OxqbBN3^rb$sNDg3h!B0a6tWu!>i%Y$P*PbkK`q-XL*TX(^$<5OhNjTvPC-qxB-uLX'
        'oX>Gu9W;*YJ5_QA>M~?8+Gp=7>^>Z7<&N2JI%-mnIqh+VnktMoLAZ`}m;_6VNDN_uI&xYkF~5$QexrVG9R)$%U-nz;yddFWV^Q~@L;Ld88E6KK($iZ7P3lpu'
        'Ttz*oD5->6{RA|_xjFthLHCzq<H4ngr~}8FjEJ9r=CE2q9~HE0!!V%blUxYu-4N|FU^LLwvw@C7;7faNrb0H<{VQt|X2csfQHLR*hgaKr(rKa&oCt^!oT&S|'
        'Vdd_0i8)~Rm+2HFmrq&u=|_3q(2g5)+#=0J{SGCGChTr7%{Cw}m5GYu=rCkzB5fk*y`^|`-1KgsF=oR(<WL~fiv?cA-Q(iC8iutFTQ-b#<Z#07URvS!im5Co'
        '?C!xOQp>QBGYrDgk0hi*DbT#3PWH3F+;Z7$PT0M&cqUqqVo{Zx3fH{T-A0pkp;u6mC)Sl*BI|bOFhNa;i`#vepw4@v#5)~zfq1@g%$Yb(9Bh}fa){0o)NUh7'
        'NJBIQb=esv;98Sz4Yl}|7ls;6ge?MTrw$EvkD0-3w97p(=N@xtjQFdh`&R<*yvVE6F&9R&wU%qGmF2J*wvj<{ua22vh>)>#{bsHuiF;kpkV569I1Mq?Emhos'
        '1F`QB<wk}-h1~xtHK3Uk%7M3EI&i!r#&hBwE=!=7e|Gr=NjjqZ2-ksX$0XkzEzF-@4J7!cS4s8H?{%d2W>+hd<fr$_mlG}|?fas9?1nQPPPtmmsc(JdhoFL5'
        'vCIi!O+yZg7@ty_31CO<=Im<A^3Sd^8*_fI#0u`ly_;*fv#bL?Y8Z+?0S^ZovKMm{e*zxjq||!o%lA<}-eZ0H!DaNPB-{`WH`jA^xdn&wyDN=VZ`@rt_0C};'
        '=S&|DhOA9syVgAYD(C+0P+JrIti!Ipw0Ifcff1v_L2L6p^Gul3S4^)m%xQja-dgHxBI-ncD~P-Y<{>(y`*|%%)ot0{%TamUAP?uLd#m#bC*t9_hSq=?N|gBY'
        '*(;^*%%;~dm3VYInjmJ(^tPW;9%5SAx|zdp74vX(>}4n3b!)CZ`=jt!M;xgE_g5JYM>!OywT49s;tiUv1o5qZ3H+!*j7OUz9Ws76GzVSC^jVkK!%q;q)?R5M'
        'W5+>z>q(*@#_NFy5GIIQTR?f66U2~oMe%jS9L8P5lVI4X1QJ918{5f4nb<OY*7F``dv<HyEOG1vGw1A(&~(g9n>&J2Fb`2=ZF3$cQf>pRC9pm*4?$$>0RtgQ'
        '!%Xik3FT-?%m}NYrrz(cMr9{Z<;>TFvP%^+X=u@c)&NYw%rRqOYt-c|u2Sogr(-6~NI~2LbDIoE<0dfoKOFH0#NZm@T{%Rg4_##5ML&%GI4|Z%LkC<rU}s8#'
        '3YdPsiK58^@DM-dqe0#Tuxw9+-4n%5t^W&?&NaaDm1*_Bs)*%9vmwLN*C2~m&V2M#_SOr253fteQD{xyon0P=yyozTvAKn%;QkNtq@~a9nB79dtuj1f;R7FO'
        'eINHa#56ng0})mgr^k5+Z<+K#)jt#K27gxYQ@JTG2Zmc1f&+Sx$cu%{J+ykEd5nZ&iH>QB8sc8r7~35A*y*S}be9rO)JaQMBxt9g?om-bAj))N?(ZeZC|a~n'
        'K+}XWXNjo}&}oQ>m{66<1aun=E=qoY9wLCfwZDm+UhH+qB04cZ{^kT7wOoaFP6thKV<}fbM<uqca0(C5Lu^aR80NGN8b<g|7hM%}Y_q}rJ_8+zid;QG_iKCj'
        '*z`>EZr_Iezhx@u`F`s6Ak0KUdCxQ0%yG|YpTYL*4)H4M{%*!_%eHrwb#Ggt%?Hm{VfTxB`uEFYow)nU4pKH8UKMwyYrKTFq<!fCF{EH<<C|zkr{ZST4FyRP'
        '-1s*X$DFvgA#Ufp7_u&I+|)KCcmi8?T;`<dIxf2?Q%3fyxVxXuwNVOVJYn~DZxUfcSg(a*$$c<R;=iqI6Vr~3jLz7N273TjFoKv)*nMgMXLWC*HC5a$;(+@&'
        '!wof?I;sh7W}*3V6?cDmBYDe_)q%Sccc$mFM2@n{7FoLIZWj`bd^#r99q3KOxzmBW*Cp55q_|DTO)?I?M3~^N^loNSj;`kLuL^^VRW;{$j<VH>yx|Q{TbFd)'
        'na)TwO@s?7J5Ucyg3~tZURQH^0OlxfN8QzO8-mCYmb$A+Aclu0u8S^i2v{PHiFIeT<BfPthb>{Rd>q{=?*1yBk&1jkb<~V)q*R?nn2I`xv(X#H6+B=M;!K%B'
        'VW)3ud28wPnr5)s>*becut`?%T68UEc0&m%O<;S**r%(o`^yZwpt<-2wrA+?&n~|tH&^*Aaxy{F#^{D>f)?%1FNc=dn_hM;wKuyg`c-b+z15c7n_k{RV?~Nb'
        'KsCc~h(&iI2~r(|^*p#KY1>7}3<DGOkGX0gKU~)1r^gE8dWrMP^vj*!Ek@yQ+`Vn>e0h4gaP;jNN2|dm&Y+vl47R86kBMNw?r#q8>={-mrd5ah3)MxGfXq-)'
        '$1}fNTaIsfd22bo>1Et>*%KzRPMf1L?<(sdeoD0R4Q>J&qP=VuD(H6ND8^2FE!+GM15?ODC#m+-qaa(qvdPsp(rJ1X7hPmLk#cgfgGop@0n8X=Di?IX9-6%?'
        'S1AvtIH}EKDk|bai@-fOcowq359yoMtjyO5rgpA8yUMU>@w+A>X6m@OYgZ8u=f=LZ$ef7SF>^`w+Y|8+lWgR+lP+Ugy2uAOW)(4wO<TdgY*xD)5}MiL_~(g?'
        'am{55oXD8w>-6oNAeN7Xd_TiP#%<OZrD+qyz71rW$e6Svq|*a&pE0LbY^(NHA=4z8EL*F+%)=*)31-AP6DfyQ2DV?NJfNz4Jj-O$E^XM@Uan%+P8gl@6ETx{'
        'qyy9mdWfhAiaEtoK_?Qm#3~2q;mB=kGx%gLDQ%$7a9T_um}svqY1hi;C34mzO}-NUFij-AkrE|?tb#73RgtHOq;t#FGCx@b9cjQSj;ktZm<MnH$_ct(n~vT5'
        '_tf%jL&}FX5NWGAW{IL<?Zp{p2^DzF6U>Y!YUydso@qMkC2rLrlX`R;OtS`g$P&nhhIYidoM{e?f3_Wv{XRJB^hc+iHfaL?N?NNZ8|S-8Ok5)K+IvkLX^Ph*'
        '8?B?Xt`6}86-~4d$gT~&?w?T%RJ<R$P>G+~tEzmT8T_2&gDbW$lpW?{Vj8TI7>9Hjl#xqh_n||l@6Ql36LM&tu+vhf|4tM9i22IRu?^W7U=gbjC+Vo++tfB8'
        'xuG7?81#<W@(H^4%1J=Rwi`CkW7xaVU(21K`^BlqXr#0Qbx^{jJ?;C6y1zTpMbo*U!xl9tFf}MAl(1%aX*<QfuIxJOD!W$36VPQ%3bOT}*I^U&MiQ8+tmS#c'
        'HHueRdnHPuwse9z(8q;c^+4SVMErBy!8$=r2l?8%UT#cL9J3gyotR8uABB#oPE@?j!NG!6*i>dfTc4<SOs%qe*Hv6Ll#6E!-UKx%EiN9Ydqr|IK$3k$N1e{W'
        '4<a>4+;u?BXIu8m8EO)@^58mZ{G6@P7gf|@YsKC5K;75DWZYHi?j|ZuQ7f(DblA{p@!zk)u03qXpt-fWRbbOVmc|Z|$*!{B55~#pwaTmw6?SAJmKT1&9)fw_'
        '>bo~x*pAO5R5}%PqNtS(Nmp@7<?-QX!rrLhY$n=JcTbi|mL1Etxkn0W+Tw_D3M~0d_D#YC7FBssb{2g<Yp3O|9sOyjC3+=kd!inM8CvmCI8pa6rM7fdnizI!'
        '!&SH4Pf+KbJi5Eex?eoudv4V7gSzi<zy^OQ%rFrfk*{QLARL)9;rrC_UJY9(&k&Pt+Np{_=omQB@vY^v#Ce_Ij*M9g6VoPlc#-F?Gu$nOxarbPkuGJlDLP>H'
        'KOG{ylvAb?-R?rKraSEPNb^Zm$v37oic2wp4Luij<;1jGbwuW9qrvX)rvI)y@WiwQDd*-s>98dR5heE%X;aS1iM~5w_g5*t{^{yVvUFSPmy!a`lcGOcn<X~C'
        'Om~ADchiP*es>EN=XW#a;MU#D!KFfzvt#kRiV|X=2julBv{#BVb7Q<`S)woPJi>lg-1*zv5ciV|n_Z?6;ElUmym;eoc+@xUE}V!5SP2bx9^wr84RP$&a0jJG'
        'lVc7YH%(|Su-7Hjl^+^|f6`%lp23DWG`~#5c;jx`uHLwt(+q|J&0zaBLT8)6rdKC5+b8Vdn3Yoj*;G{6oWWn(97$2aZJ^K=x^XfN?tJhv1dX&HonB_j(~Y}v'
        '(`B={N_&VKbDN@bm9`&FmwhYRo=DqsDgf=F!Or{O#luX<S;x)!X{+3X6||+%KAD=p<nIY?=IqQb<EVSyt&W?K<U19R2kzl;xfS3}j9b2@nGrvywEJvNJB*Z%'
        '_Ep?N^up+GdGZ6cAI`2AAJhiDic38lveIgl_R}ZoJQNEA`lifmo9^tDiIBRIv;WsN>_k)Y%rG)~n5jzMjv^T_d!X(^G8&(_=qH#1H1Jwa%tJ^9t3Nh<5$7|F'
        'b>Ukp$(rorv}dQ4*aUNP?BJ&zn1=&9@r4~jD0B_qXpdRT#Ihm6w(8AO!~46*NQ$?5m31AQ_|S+{C+@+EmoJd)n4SY0`JfEI#A}qjyy&=dbL@6eC0*8xBO@L>'
        'W$lNPNJm0*pW)`rME24NZjzD=Gn?QRhw?(7=n3v1Um%I-%89#wG&*}%+G`a0MyJ6zTZ;%rpQ`fS+W5}ubsd-gMoP1uu!lrYYO|1&zM<vTo>si96ZSqFvBp-U'
        'aKi4x7vDH!F6-jXboQos$_aZL{CFHK?^>;oe4k&J!jos@(8<9pqzhkBo^fkA#3(VvaG9b`4glNCn1NkRc`5@5C0?bGUhkY%@z^=GfC!KVQVJs!E-qoCsSN4S'
        'gwG>^I+JkrzS2%~ga!kfZ|8eMtvrn3i@bJm#$o>qX&2wdJ(oJeET-UK;2fC8>;_FfnO~}5CM^jY^2A(+a9HffQ`Olp58<%9F>cdAhd|v}IYIX?j9$q*9`*rx'
        'h!iMzOUw@@mpjC}lvlx1nSpLyKI>J`eel)tk}Z3oqGn1Cl*toye|LhN<jNuHv=8AhN*2;p*!`2!ExDcRAGrJ1LK2!!#RNA^A248=(4}E8K-wTURX-7S%S)zk'
        '3fm9Ca2ts1b^Rs^E1T0r4L6&fXcNdxVV6j9*Y%sx&73b?Mcw^!q~`-AraEN#Dnnus53}r)=nj!^YenUC$gKbbmZL6ca*||Lbj)F+w{D(chTT9%V-+(=qD!LB'
        'pekmDT3-?$!2@$=@^Nb<7Qv%oj<Dx)ETSZZ3ZyYz(`Hlex}3>K2Krky%tK1#I6&Xi1U3CVTjzxd>L_lQ`0O*(G+JSB(FAoPvTRpLhaNUYEiT{*yEAH0k#uP%'
        '6)97&(Zd!m%sV_sMbsoDnP#r<WRYHhp03yGP8KT_8t!;x1vJziUi(D7OQW**tEhdCN=#ZJ?NipBs7Ws|d16;F({AiS96$;?_~Cnp-%1B*{i79W7P!+ZWrCV='
        '2%7QhM$K3YS{|RMw;onwvn1W9sqo}9AnFQE@hP(>u9EIwS(~*4Yw3X9>xr+e5h0W-dJgqZR&(o_;7-`RFzE(JU%CnE&>CCkiGpViZ^i0Q)B|kqISr^21*e0e'
        '#C#KBGj54qf(PpUop>xSq&NZ1q_gd3mtT^%E3{HcE>s%hQsq1Z{;u&NCYOD)=Go=Ew^HEgWkSUpche5x#@($Cpr|Gj^7`q0M{JQ>TSeJFhoLGNXRa`sw|zE-'
        'V{`(4h!N*ckAXk-JiAQe!5eqCVDZM?%$vV)w}io$%uG2QcHp>`Mwbot5G#uIwS)Hq_Ta-ZoT}xU+sv5ZG`3mveig_VE5=5wm|P}Sym2?(SZ~~&XeZbrQ4Mw^'
        '9nxA|s?wJA$Ys_U?7)y5M(?PwoeQ#ul1ZloY>*~SKpPOK!(!U~{4ztJZrq({CMf?`M=c-ei*KziRn&AL4-hF;9nUUr^k=#XdpMSa#_ik*dWgc<1la?(J=L-e'
        'O3LA2E;G}GwG`)<Bb_fOpVd)Ej$8LSQE}!bJF-`*tR)b@<MUTp54ec5Xq&FX-ZFjBTsdKv;UJ61wPyNIh_wud>)tmHWn$TZbBgLG!lq?=EpcYqvftCgInH1Q'
        '>e2JWvJ<(;OlRH$wjU0%b||ra0y}d|QGz>R4<TmGtqhB1SflX;PAQ1ibkxl83uR*1jO`?mIoZbLSt&=ayRPCSBU5W=smi)#BinEbO~obXE!0X~WxXlKt;`Zu'
        'L5m|v>!jM|b1>X?IAx~PkM{jKYQjsV>glpRW|hh62kQQEY1;zu8|)z#gSaPq`9#(vBiU|eup!{khfas>9X+_p348S5X)(%-HiC~boSx&VL`V@0_7GLezECBY'
        '(}i6KO9)SO)NKqleVPx{LmGq`^sp9m)GZa6A*z77FRM$GPcpe#mo{zN#qNp5G}z6B7uRl!iDYegUB-@c{|jf$3|rjBGj@3cZ1<6ggA7pUAF*|4VgME7U_U$}'
        'QCksX<(xX_Ata<xSfqrkWhjP7xNNPac59~wy-SS0v-9$zJXY%WJqez2tGGz=8KHG#?`{XryQSg7aQMSO2R8e9f-XZ!gMg9;RzXwaDVs|<LHEzy5|NINbOSxc'
        '!7VMHPtg5k+#RMUPEbeExRH@44Rs$0(0!iPeH!YBs1unzS_bsJxg%v(gjFZ#Fyu7o-V|n%CKFjpb`#KKA|t)f572#lgSW%paDpBpVTNWiSw|N&y`MJkR8dDn'
        '9k#6=ptsIK#U^P9M>a86=DYT&3EBkh1a-?qQuCwhH<?JrgX;Q?vqSaT33?D^qEFto%|KIruti<cPWC)8ZC%pzgt<^ot78tWwMXM5wEj>7W?F>BJ<Tvfr6dSF'
        'F!z^Ro5(HhC+I#mz%jarq@1989d$J7q7|G1I?#LGxm0z~HP+TS^8{Ub(5<_NOFHP#dJHp2*@=&rs~=J|@&$^RzN+5jBHLJr2D-NmPoFM)7}cZ$T>Ky#hKjj0'
        'G^am-ikZ^`+Gb7!eRTJTS3&nboO7F-wx5{0tN3=}<4`)aGu68XB@UPv^mfX55F`vEdEF=G!7AajOEj%xCIX?2q>kAgr$iIX#3!z0msHFW{V+A{D(6mAbb6o#'
        'b~-?J7on)ttqr=Tzd`@Yq(l-$$*Mie=cIDCJ0K5>i&jyL<j-xaM@{S2T-u;n6*V4G%Py(fEnX>e({^3E1Fl^mBYlXve<`rkHU_rpxM?`J*TQEL>gj;H75|E_'
        'tBJa>TR5($n>Wp(A_tlW>i+IjL{XSQuA`2kqT&)JUB9WLBSg{ln>H>qO1uiYU%T}iOmv`Wp!;`1#dG}G<(DMv#DnxqOrts+lNoXuR6)!yJNmCpFQ?XFcYe9H'
        '3XJJx+9lk$JJUoZ$qV0U-#3&yQvD=x{YKxfFqW?dX1a=Mx1RVzVF?F0Z2<G}(`kqk_luujrp4}!ySG+=F}+M*)*E*x4(uhO(qS_dm;%@X_Hf{lsVAehLqjc}'
        '_IzpM5t!1Y#EEoZV?y%;H7(fYmkVPR=9ek5zHxV=!C=`>Vf#UxB)Y}0b=aPQG0JTY*naTa2_s`ZVUI_VP_wA>&U~N7I58hXoF__5{(gR$D(f3}M;fWbFcCIv'
        '7sl&NP(#xZuVx}_c8fi1Zi2cJWHDpzKs}s!$b->JorWFz&~_CnBfSu2rkk4MGrdgzC&Z<rhV8<bxQS)Afy$JMsIXxe^JG_H4^bEgT;g!eU^Dh%+v^E?Ji$r~'
        'oTb2_r9zb&YtoSu9S^Pbz&;T+J=}Mw-<q&v8>lSbd0oZnSwWMAnXt)2)|jut9wKU{l;U8h!fq#6JobrtaNVI-@4RpqH>Gr(#shI8YsfAe!?1MFaQEclPSAra'
        '-Oicc%&y5o%04@>>qr)IbEQr|C$dMh)j2@-YSy~wiU+Nuj?9)6{ivMR%eFcwX_YXHaaafJ;h2@<q>b#XiW_=Fqzdi8Jp|Q+TAmI`I&N~et%aY88)sF1(w(@6'
        'NUR0)oUEw0nJ>wl@(J!%0UK$m54U-cccm9^&FREF3e-~p8}-i@<XO5<xC!pWp$-o7fqRInX(3kQKEv%Gy5Z3@+{0Na$A>g4I&cp`W_1S%_rRSLFJ2-xk$WsO'
        '{eNA~j=@5lRZzmD3`&t_WCrb?3+$27Zy|xoPPr86^~<o9{u#5}Eq;ef)V%kSWlS+gfi&flxOIpb8DkICP~Jq&gJYWrueQtpqC8eOhSrLnDT9^1qrJukTARoY'
        'C*HW{gm!>U)fjo;19lkF8aPz+307fK*jaYil?`?rf?+1PX0O907a179c)%XQMoy+$PNc!^V~N-jxtl*>_jl9Ml+aR#O>g}+-ePw+IAdaiVaKF54%kCBrxDZq'
        'HiONSSy5LVHpxgb$S3SEf`a1`uF@WGF}aZm>bkV)YDyo$6ZQ}z(e(h5<N>=|oJmErc%q*m=fC}L(~5>ROA{q0ADId5bl5F}Tl@^RW2k#c6D6lYrFF~HVY`;%'
        'DidilWv)%QIAM2-`*sxKXxXU2Cb4nZT3IzdbpK>fK_c77fqIDZGfmPcEmmPOT_<g_Jv7+EuH&J(HwD#U`_^4!V%zk<h6)mOCHHNN?dGo1?k~f)%RAnb0-G*q'
        'aQRA`a^d0->C0|f#JDG08YxNn#V~>GS}9B3PuRH^XDY3c;0$(5d<g3dcHnZFNxN;vvKvicbLO^Jufz5vYGEf*5Sxej7c?HFk)S_e_pm5ZY^^|5)RlHR8E;iH'
        'ZAS83nsV!?3*EH$ZDQKcL1e>o6Je($!BX*8VfU9CkKHjHLqm;;h~Gj>_BOvN_ORvKC_lWNum@=}r=>L0Qeiu4i&|e44K_Tk>S~_AZhJ8uPgL0Sagkq~30oeA'
        '$(C1PcgE@cA+Iul?ONRuh3-!F%yH9UObcaox{jCDy*lK{j>fF}f}QB5&0Y)#WCGjsZLDPm+eao_&ZJEj+(_}$0lR<jMphJ0<AmM4G<hks{Q2qfOOkjgFoGyi'
        '?OIBR<AE_V7U!2GY`k$dGnH=K-D1ZZchgAW#@(41jiD4r>(QaA6B0TFmVqzaP@)L;eivs0;*4yD12CwYj{0?ed#p<?;wj9ow((!ntHh4;duil4zn8rPw!sN`'
        'sOW@$?qEkY$V22Pu9d{g+X;C%0uh^IYNexD^FD+rlqK)7W9UytU*0sm%4ya7UdBbu?`0!lF4zQf$duovG{NlY(kj9546~;NZ1p<kz)Tu(bR(^C<y$<8GKe)N'
        'H&ak~v^u{`y}*sT*-4l&IZ<!f`l0{s6ZK}^GBm{lcklb`IZ(8J6?GVnCc_23_z8Om$UJ*O<8{fC55Y1=R*i>u;HpZ&fS+HcFO(A}U?OftoQs0b#Lc+n)QXxk'
        'tCr0ix>vr6yAN#0Oj0{K!7Twa9XGZU_i#KJiChw+Oc+46DK!HQLaVCfp88~>c^x)g-*?#1Dr`y-s419OcBn9`Acg8$zPZ-K^(yY(p(HceW}F|ehqF4mDDMoy'
        'Yp{pdgi>%iKTr>`4~6@l0_Ck7;;za`bA?)>>UiMmf+pxXzEOEngP-Vlp#Y>EC91L}F&X2&%|JWO6#P}zg9l&Rz)^pK9s*5{!D%J2wLrcqhs}jCr@F9P=XXZC'
        's<0(AriZ_q$T~9$F*H`RvZJ*_bg1hS*rX=uJUEdxJ$J={ce<<tCHk8zal#&5cw&2eKI#^RL*I=CLM6HhY&w&QKX<|&beOW4nEV7bnaLeqwz{JQ=6vmRVpJ_V'
        'keLi^`mqX|CZXc-ZMw8Q2c6F0^EKFt2ftIu2Vp(Eb|Qs5qJ+vJ!7hu#w<I_QN0VOI9K%}oA+te;F$ueN_#FMaWd<zc0E(!EeA4=3kroP9`pWKf66mioosF5*'
        'J55&I=xisLfD8f=cW%gRkSnJseQU#H_MW8zafO8Q-j1a9!5QCMTWvVwz#d{JI0V!}9;kcJFw+F>2|6i(@D|IigHC&GL#q$a11S73nyBiS8IQ@vb7BsC2qD{E'
        ';}sp4dm|%FzEv1nt+{*|(i*U-OVL4>LU({VlQeN~p&w}jJqE&TYi0Kn)Pz3t8$3`CffLLJ22$v#NkBV1-vjmDM@E%Kj-rVwYF9Uo<|r1VhhMKnFtvBt6(*<&'
        'gHwqUQInD6u;tY6L6|sVbW&}odtu?cR+>)f>dkCSD${iJrdpfBnyaX{9<<|R&N&sdYYo7%n2wWOXLzvG42yAqD&|&967vKz=}1Q-RTVP>-3$3)RnU%RryFjs'
        'j+rJAaf@|=xzX)twQyh_K-2w;#@`xfM|+ocpvkz2A!+W9@<={^4fT-G;Mk5<syb>03Nn93M_qSDc-J~XO;xkRbrYj@^!&(hu~kXSHbgHsUD7U<gW__6?w5|x'
        'dke?Yoci_MU3`n8OAPu}#?)5a*8M~sd(;$e(C<y%${Ys?3`Cj8n(B!prZqwBQX4m~qh{JP3>RJ0j<G%jDktjHUuM1rK{}bWfr2YLoIH1}Rkv!lvA?%A2r6pM'
        '5h}g$bky_+3yCuMhPr>H5PT&@nh2ZEDHN9(Y#L?5(mr7Ky5M6gQHUq(?rNiiQd*jz?)Ud@?6DiID^$?*8$^L8plL+xm<y|$HT+)jqpA*??<uLkiH1XVl4sv_'
        '4W}y}otv++{&U0KkHdHj1khbLx*wf<e!BXSe4RL$jlpmf`@1k4gLBk6y)1!Zy>WM_t);{CG9@fG?xvsXjk^;kVB%kkwCG2Zhu9)t2#ncH+@J#CB-~fZLHh4I'
        '13)-Ei{~$EMagb{nd#Rz?xuw0#@)FcjZZH}Dn=#xJyEA2v~ZWio_(OM!;$3P+TLrZ+kxaxNrET#7~*#EmS8|!#W5VT?u{ukyG%>S8+YTF-?*ES2Z<!g47JPj'
        ';F!r;9Ie*)zM-!BuAE4UWA0Aez2Bblai9X*Zs;G!*rE%S(KFbtomb8-<D1{O8}=36<V3}(JPy?0Okh(-F2TPh>~<bmn0~E--l{u}Qx4FB-;VRVQGQQro}pME'
        'aab8<c8h23=9hgN4ee%T&FQj(&T?Sx-6EziGks6T9JyF0f|k$4ah9TD&MkH8wiELZSTc9a9fys38B55S{Y6`AUCzEuhfXu2#+%z2gRUAi)3n?0y@`5r7)gH-'
        '9koO$@HHorCI`8Z|5POnon9i|<FHXs`@wN%Goq<3c9O@FWd==c6G?kozgO`vbnW(hTc`?ACA~Q==82?pC3PAmk|qI}Nq*{>BT;Ge6G@YxBv{!_%!Ah+C{TzT'
        '+515~i7H$7HvkVA0@$lNMycQ}iHmuk;0-Nh67?+%n&ySi><PFxDUy%8suOS@ol!L@aZ1sJ%nQ88vsVpqbJz<L#Y)-Y&^?(>sBPZf0eMg_${r*-syb-ggTlDj'
        '19TWtJxAUA2|5j_o<LL4Z3bE#1g4#+Qg$%$Wq;gM%t)EW>L=#GbKM9?C4dswMMRcgm!NA8NRclI>$LS7j-!V;gJLonh~fDwqc-9O%PoOoh<aOR(JFx!1gAb+'
        ';fv_#j^4)O_BZ3+&^dZ%aLX`DP{d5hrvwGuJE*D)$A}OyvVE&V#|o0QFjE7O?LO3N$wvovlR!RD4^gpW4|n;5J>aUXwP-wHmm%(L9budf8~;Z9!tI2ehe%2G'
        'h05&62D?Yy<~c)}Z>W1%$Xf2&PSmA~3fiGZJIAm4Fsht(iL?ZAGtj>E7QM=PfVGoE&l6eW-L#`f9W+Pg;>A}TwCq|J>bOqO{p)t5UL?RcLDvp6XJ;EXHqd{5'
        'k)a`#f`-<ay+@ogy^3?3Xm>geQzl}@w}E9p(QdMiqJ~#7_X^l1W!AK*kSQ3V5_?mXn~VzOf>$wjfg>M}Qt56mLS`R>`zf2~-i`%^oD8kvWKTN~4<?x*P>}al'
        'g-p&->@Lh8Q(}N;q(dg>l5?0q=A4o0OHH$PJ|3-@LxbEVzhrry19Eq3qD89QAL!oIr;eR(1s64+fTI$@x7PL=U?|``bJp=zvMr@}9q&d*f7z8Mc*TcIl&q?F'
        'nfW50yAyBh@G{LYMt9)t3Yc~p4RESNx1RARj4U}b{G4XR;#X#Rjwf~J+G%&r2T$L)%GTQ5_!DmT%oMgrq^*mWSuYZ#Csm{Ocq9%~@$NJja1>K%Xm>9G8O$#R'
        'ALQD_E_AwJG+<P}PCH%BYlX3+qGjw3oZka&FF!{hST+@{JSIF(-G29QBn+I27CIV}{Z6#qt#mD6il>g&(ep>PED(pjui#F<1cuV+XeG+JY~(%F-6}!yY4wpB'
        'TG8{Iw>m+4Bnq;w%J9%c>GA|FW2=uIx4`{#K(!6j7SBwDTVXZjpIv=P?yVJwQ&TTWTxoeZ#P1cydve*gu|f08Ou)QxcWGUfrk82PdgJcKq)HsRLs}a0^noMC'
        '8aTreKRXR)7c?)D-H7zZKCq!Y4Ob%xfaABz5cn~kXL@;a<<{M~^;Mc)X6LwZHw6n4o4FJB5H;}mPbHnW>u{>LLEK3?ZbuV3Y8d4i=w~$mD~yKRuOi7x6{??K'
        'W*p{?yV*l-+)c%TXTGtH8(&Rc%T?aPX;ehd%T?Y(FycA1tow<32sd`oHHI3AK@8){n1#mdh%|ZdlxgZTy&PMtGQAw=^}*(;t2zFfKS~i4*p3m)RXoNM_7G)>'
        '1#*NigB>VDq+K$w`}6H~9F<GkZ3xloaOl4=J7Q+PL4uV!zw8r1+CCFE(-PfLji8vfW5zPE?L^HtiK8g~IB^dVN1+h0oZ{}wTWA^#OF166%ix_m@;-r_DvaSC'
        'R|{9%Ox$#DrzA*+?OONtqaHyMH&d3$7|dWxBt<v3iMTVZ&32b2u#>zr&H#1Tu~6z%w-fddXp!}AL}{lGKp4@)XxGVR?r7k?9R&#*?Dm~;Zl7qm1PmAGRWsO-'
        '@p9CSTVlM@jsQ<3?`?qmV(U1lN?Sgk;$&=F&|y1DS~;<07Eu}_lS+T>qb32^`*6a@G#&XE>9BK!e--Nqdprh55mVJ+Q{%YPPeK(o8Akb8KM}TUT8-f`L*1rB'
        'h;OB#-YE>&+d(wlpz5&cq)4l|?F2p8W`KUhOf>BS=90rlYF?58I@E)osDt+H9Fj?8DroW8WxLzm3Azs><*_NinqZc%Q-w9EVcrGnrO|X55WKlp7R<>5#x{R@'
        '+v&E|yV6u>idbnq4z;+?S3vR*XE@W?v>&~^bMD5Z5ZqP?{(46npF#qMDt29bXS_Ru*r=?@Vq2y9-qUVW4#s@6Mt5B}gBsG;P$UzXmC<|JiE`KgJ27ot9&d+5'
        'OqNu~OJ%0Wc|Y-XE0bPikj4ZrzC=cu8s5@JN@BEPx+mTq5y?e9UkBdqsr=U1=KjRnsR@-So*|tF-Y#^=G`3+d7eh>j^b1ii)2CIqxiDT}zlygPAU*_7tHXuO'
        'wYfZjD;^=^`zCN5bphon-r6Cemmc)-18(Sop(;TbZq<Re3zhi(Q&&(+ZXLxsM6K6-n20yxJ8WCf)j5d6B`?zH>Wq_0_EuMC#|cUs)ve+URJ4XoRcDgy7uRMW'
        'sd)K_(Y`^$OW&wV<W!%!-o8cVPCk)@-vqA<jp3-vw@qwMwW{)!@ER^`+gKI65|`7dJE-cswa#enD&8KDD7%BUaKP<e1_OiyO*-Lr_qHkkn*MDZ0C(ADYV;)X'
        'XX<!^+r6qbsy$PCtHSkgVEwM{R_w|g`FUNur8Py1y7^WP6G>L+c#l#dcNK4U?{WMuf;#YaR|CxiMEXfw=FqoStZhuYsMU$L&qu(Yiqvc<yHzFWA4M}Jctc^H'
        '>Ndg4AqrFlRh=0!NZ&+NoohS#XOh{0w{&>vBETqC6)(9P$M6J>^!jExl~f`F0(AM(c)lHStJ@XbyHd*rYx>MNVw(=5;$^y^_?Wu+)^_aA!HlNQVz8VT<*R(V'
        '_skcCgEAHGwzo0}afjp&T>sHvT$^lW^1;!}mou9{pC@&<l1-hHs9jg*Ks`4(Jr%C#1bd2ZzBIEYtFDW8<BP%p*#s^X5K-R#0r$^$tBux|>1S78l6>=Rd!(L('
        'c8KE{=uSvAzf4n#8+ViIy>T~8=o@z@)OCJ2Hh#EVDQzUi5Faq)gJWwLAbE&l1)8|Z0nWbINgAU)x=!VM{`MH{N%%d#%tXr@cT@6w<L<=FmigrXL7aT{fqMvi'
        '7~>>S$%%Ui5mFM*u=o>q=N#;<SGx#impC%_G$)Z~^Wd%$DN3|g=a(62dE;)eh+B6DnsvzTG=a@<Ao1gi3VYwTy)_=!QP<3{FXjt1)cv6$ymm(mF*?EwdX||j'
        'L3@)4Djd1_W%|V5xZAhEZ~H#cad~Gn+4HK7lVWUb$5j>IY5xlz9W=%5ky&>K=-PYZG|kK{O(P2o)eDifgk@&9G>Omi%Z_HtHR^WFEJ`MFU*$ZU99H^bmkDI-'
        'E_$bG_f9G?#Bh~!A7bpySI8&i!6A3hY-oH?%9t>qKYW60rb`*0O?-UaqIY_)OWdp*bUQrU_ytw7Y5m)hPAX!Oh@|r-h)E(+1#%$Hy-N-`LS%Iy?vD@YVJd=#'
        'eHz?89{%Q*)zSpaS8Rt9rNd<|<rXIbrt2?rcXgd^#ff?Mx=y#`A@f>PxT5Toot*;i&(r8zP~<&oXgS)aOJKnv>xVV$v|EQpf1=&S(?gPHC)z&9kLj2+b)fAJ'
        'e<j}9Hs>a2De~b|QAO)(t2hg~aNWu4I^l*s%CD_K;EA`7i4(F9>`Gf7^R{XP&O}wTiHfjI-jk}zIG_mrM7#G%8hIDu#ZAx#`pUQRx>2?y3O9+=G}%_p9_b3G'
        '%2u3lM%|Uzu=+muU`hw2K`HolAoZ$@nmnGPKVNiv8^T%o3<Lx{=1R!Mwf6xIQz~Q4WFfaL#y<Q>FrEv~*Ai!a_`@WR+(r<PtL(!c8X<_WZcTeT=NZ=u3MgH@'
        'I%aNdRV9Tehog~>u|>=Gi)e>$N7JtNtSihs^!-2^`|!2UUp=2_`+$7gB&cpL5wty?LX(cVpJ=<^jbxw5JsxPg_b7oJW%X5uO9Nk;s2^~BA1nAaSf{9XHzpkC'
        'HXv2ZtS{gdojknf6K@~viG;|k>v$u>QfOwY;^kPIsx?)*zBS{{x^x|_J4jAy(%oq5OX~t1ZDp7b)!!OgLAbX*m6Ws8-u_!cg;s*PE>lXexxDMT95}FQg>D*J'
        '*GlPC;YutgpJs7UuEOo`)YKXt>1a0+)>M6~XbYnicL>D_TGFos#lE==W9(X(yC|-mDqFIHa;rbkb_Ldz>|kui2f*zj>W${FnR+oDuV-Rdok({Ree@`zj@Qvx'
        'vHA(#)`cLJ6YrmkXk#Xq>~YNGa&#&lqjBiws_kyn8v5#rDqecNlC{_2k{y(N-RW>CJ7JKi4p+Wz)O=3FOIy?p`lcpc`NrY6r>er;$i(DOnX(6AymWBeWJ@Ni'
        'YvQHXtKZw~8O3;M;h$)(ci`;-w|bLAw|xz8+VC0jRlc3mw=tZFA?;Vh-Q~ccFs*%6$Yf)fd8|XG<(ZREJJQavZ*aF!Y6v$+7qPq|dS=%Xa<_7(X}s)%C*mGc'
        '^0*Gg=`v<SJXQ6&jM<W$xE&L~u*j)N(gDM6^Lsb}|M^vzP)sn{MCC~%b-zn(cdIT}b^7SPOt)`M#AIva+I|&rhbXaqXQ$)!Oo+;PB47?ZIo4G1Qjg160bRfa'
        '2k9U?D|n0S4%E*6c=aU-HP`0#$`?nxb6VJ^v6MGYuhJ)CelNk?{9Xo4&hI55J-;{X%>5)IDN)eYpJ8qcQm6jaLD3sd{K#duYAtanyUz)!SNUi&!mj;n>Em(c'
        'ZqBX}%+2pjuwJHD2?yr)1`4qlfu+J_OwS(b0e9;U{K#at8ZFTF?l#@QL?0{NA$m5pXg&-Ce-%L<gSj}pn&_%Jy-Ll%{9aG}Rrb1Y9eqo4i8|UqB0K1^t;`BZ'
        '%z@I-G7tI!wL8&1Yu|cxB#Xnziu%M6KGgIooTT}^vOhu9Q)OFs`BKOxq06=w>b3H&qh&-$pdj`@+n+SF3=XpZ8rnX%5cfrNqlg<);^qeFIl53xOw(gu)2ohR'
        'EBP|(Xyr2zYt&`CwcZzd(lwdUAPj%j(dNeN&R5yy-q~j4Lh&csKC}?qV<Hvlj?Imw)?#1I>$0tTtL62&Y-x8+#G<2(RA+^W-4;(klXSa<h)ODSQ#F~Bbkglb'
        'M~kyf!!;FcCA&*Uu@;+e-OSdyw+h~@%a$(ZRFtY{i~K6@Sl48-eq;u8*)m_6MrISVo^O2gswT^ak{+({D%&`^+O;tX6ts|(U}-Z(b{l+8#x67#ln$5SBwHJw'
        'slZLJuf(g+g-g~?p497bLu&`m%nJ=JX+M~`x^P=kcPsvc+k4s(e)guK-I$e?f@?DsVn1!P($k!2ZztT;r(WpTw$}+<kx(U_sP0p^%C4R7Yj7zPEN$FngWJoG'
        '{@9E~JK(w@df!Qq7acIsyEyRM3Al3(=^s=$J=)=*{@K|3muJehz10~<vaGes0MLQt;#<EnrfAgu=^O)U3jIiE1KT|vO;p5F-&$Lz{y<{GO~Es!bElX`_tNO|'
        '18F(7Dc=24h2v1&?My-L?S&zq)Q`|pEcAVmHs%Xc-RxQ`^*&aUH+pe!v{ksWZ-`6KSTY)1W*o}iKY{D%RmSm5KRITjyAQ`*C)V0WX{{q&KCpIq)~(HP70I7q'
        'J12f`eFVk8HL#_Mt5G8z=Q7=LQlBf4?K{MYY!f`EQh$_fAD42hvxTd0d!3hU^dcW&H$fa|aFTTCy0*_&UAkq5B$Z>F0CtdyBuvr(7n;pf3X|Fhl-OqvpgPgU'
        'Qk5>A3al<gx}LEbIZdQXkPw@1rAW8zE%@^j=~mJmv^!M6vU6m@Y!xg$W(v*mG_Z14ZD$~j)Yb3M#MlhH11pTdPPU9K&m2Q&mRrdDdG<UNZ#}1NT=8~*#cRGa'
        'S40I&>hJ$=?%R57OOmtRk@yc=_2i*Xm-C*v+{^=@vD5-f9@<Ej=uv51&)M!eRYhHT`q=UV81Vu^yn%#-d_gi#Al{I8@SkDqnSa6e<yvd+U9mE2_EZ;)k4AG&'
        '?_9Z7Mn-02L}bJlj+vlEf>|O7c5<1!fpsAwY?u<kfr<={R>=Nj8wsVB1xmilDDgMsxWL2=ydu4XcK5{KF7cPJ$2sn=Os-<RR#V|GOSH3oScP1bJut3Jt|qJo'
        '3v?C84XjzuszSVP^3tWqy0uIQGz+;KiahgXom=P?ev&|_5$4C23HJ2BP-GMdW(`HdOx>AaNfRMa8OUEEm@XDZPnQWMk}0IKEfdTeKc*KnhUm{CtSk^4*GE?8'
        'Eb-S<sUQYQk=%SIn@g#c$hEmbA#2T-$YrquI$(?BGV6h!&N8`*HC!P^7jlJ1F%bAl<+SAjy*Ti>_Z#NGE9z2$UX#nGH7mX1)%jZ1u;^2fV8TK~Xu31OS`bX^'
        'a%Qj;2`031qbvMXEZz!nRpc+^vSPkNnZG`H#+5;DpXq&0kf$ZmoV1?dB+GU<mw3*{l`bWS$4Fp;N^8t9FSXW?%g@wW9UUdrR%&DQzJ})z(Sx9%LQk>Vi#!%l'
        'W^PX-L71@$>1DPmyBgibmLm)w)Q{!6Ng8tuc&W8gT-5tIx=O08)X3_6H4QRW04vhVuuKNCEc8mvh&3G>f-02=jtmrsbY%Ty1Nyu)=Nx^qzCsecCDm3-Z%MV4'
        'NQ?Ep*mJzWC^I-;=CO8ik--cQV9-OE!I1|-E*V;)7l$ef^k@nUqE|_Jb0IdPDvOf-l4>hK7Ek)h%UB2T$)aCndMPkiOKD-Sv``xc7F77lyC9a_D$`4>^gvNj'
        'qL)ciP|BcxLKZ5S6O)+N&a1Twy+jDDwMG`^rYpZpFGKwUbLorxjj)M)t{+mQmz4<d*$TZ-L!d~O`5QB80qa67^lt99EKz+G)FhmS@}8au<JvZ521f#n^TuT%'
        'SQ>#1O9fe1COG7h+p5A~#{V@e&9)Hiw>Ol~6e}ENvN7F23&oOPM$Ri%yDAV2wL39K+7XNzda~5Y6XR})^jBnYv>aBbusCQ!kGl$s8UDutoMjgCf>JYnsYtL1'
        'xzwa8F6o$W+=-z*6D;0LlzUBw=t8j2yNO!l^R+9?GU+zq!Qq$#Qrf{p6<35+E|Y6ntK0etxte~<Y?6^&>9$}<62(f9+<f8AP?{3CfnLCdNr**qSt}<H_#l%j'
        'oJb)91MrRy(u3s=1VzkGA?o2wuUwO?w!!Hr(o5BuAn9fH=IB35FKv-tW&kGQ5*6uX%@+fOu1qh{%S@wJdZi(e!Nhf12;L~(P0o#I0xN-HN4?5zMjUc_gP2?e'
        'g*8Z1)#rMAig#kNUI!xwS)Y{G#*N>A{4ze12tmv|W+0u^lTALIRCEM^6L-G!Kr^TkN+&mtNWh>|n<>rEGNHT5;>pku4HRXjlaXOkPo@hyFiDYkdD2o<xeQ;K'
        'T2Fii%C(u=Mw;G{ki|`zSZbbzVF*QHO)k02to}@_Fc}C^U}0sJiB$wkBItD{Hi#v}Ee@3zn<JAeJy@Q({MKQ&aQ#V0L?RYat%((i8DZwr%3jeodjnxZEfjBz'
        'H)yra`7*`CC(u!s*-IOgciBbu`Yb^jRbnp_-!5|vmJ+d^Fieg(a1FSxt+W^!1IX;-GJoj_q>WVOZ%$RG<R~s?!V)O!U4>dAFcJrT;jbVUc8B-Q70IQI%UZQ%'
        'a(U1~cUZ_3_99D8GC0xF`yn$_0@Y5OAg;{YoTE<Eo)Wd5Ui#!%<R?>W1U(cPkcLIxMn~kYSmZ5%L8%m!iDkSM(MVU`K5un2v0%z9#6I8ltR2rV>jp+ER9<l='
        'c|u^a{8X7(0%!-%_@$XxX<26rjGo*QZ<(QCOiGztC8CR2TNyKzD%_<sYMM~tE|VEBRb}p?p&<l;n+X=PL5zOOba+<f-uMwTQ*@Fp^Ok-<XK;d+c$;r%DYOf`'
        '^~`C-Cl^x1BvK5qL|2)&JV%IhRpu?dfR1Iuio9hWF5x1Jv??a<5W>(A=~Vh#vI~&0PDReL*Z|G)60wYA#i{65Vg<FtD&RR)W^BIBqzoxCmM%b|3>O)j0r?5&'
        'SRfV$E%hTt0TqbFnWrwnb7(ol&J_s(o|(ZRXkQ}M(qe;#Q06T2f*lJe6=}_PnE^KHLaXS^V%uPEg|!U&Z}8zVwfSP#t*m{%q8xG3i6L5~mRF3qXw}+!hO-Qo'
        'c!nx**sd(Lu(>O?m#NyyDpB>mo<%RJt%Ufj_qB{^skRbO526_Jn20habz;_kSJ0uNVS<s=iHUp0BD1W?B;k&EN6VTOO@&^TGpM#YR)DUyvZheIui>p|wKZpD'
        'I|73h=~aY2Fm9n&-X<hs0kFVEfnI{Z@V*tMxaAd!_60Kz(zrsfVUUljve3TJSMz4H+DiXl_B)gahLue41K(5#HuPyYUm=*;uf)BW36|F*Tv!S_&okKHNW+vF'
        'EkqYCvyg!k)mEMFp(?E*=Vgbc%wXOS6DX|0;OObnNEHT$oc3xC43;{!%f%=bdgXNxfng0zPfWFh(}{$Erdy-JK^V2B)=H?VjD=dER}=ieRQSvLAmUV&>7{1E'
        'yrMFHGh`|4=!M>mnjKhS)h+}}LkZ?ez8!O{IcnviB#wk}D}y)p%)w<i)H219N+3Z9iXw}V;KBL>hoz;<gjZs66iKEBkb&35B^?;tu6at9SR69yykX_mOtHMi'
        '3arLt(JQbvk=$r3Fi3;9NH9+hqJEWGoUtNU)U?QAm(yKsg~jy$(GgQ#(mA$WrwWG&#{)i=ISg$(mtoRHdObmSnbJa%t#q{z;2WzwmHA7o2wuo7<jQ8k@fhoL'
        'c?%oniJ)7Vzt|?k!!u=iGrV`srYh2Fa|I?<q1P&&qi&{G5KOCs`6=MM$<?6*!IpbP*)o4Keu?A#W$8=`O#Y=ERwh`@kv_V(pgqAq1IJV(IGgXeT4*MCa}}AR'
        'Et4&A*b`8Z7<voA(xT<vA4owvk;z|&Z-yy{^fLK$VtMNzr`!<R!zp@noR=nQuCbhm1m=k`D(x6TO-14f1;~489}z(ZTCQfbV(?UuZldGjW?UwNiNusMK0JpO'
        'vqp(T5{4Oqi3x;AAU?T>>2w*}(-OY0p}8UikY~s{SllcW8)@g5OG9&TrdZmjj481M6v_lkvzs`s5wc|=SlR}PX{5HPP@I#WiEE!JmNXF^(=yH}Q!Li6%dnme'
        'WA-x1!q{QTh@qjRQw+)!>~4nXmnqKo&r0hu#U?|zHVccz;$bu(Nh#CIloTlAzCtf=ML|oM!x_$#(H#qig*`(gMCKID<cg^x1{QsbO7p75No$nX&nzEWB$ok!'
        '4ii{j(Kxd%v)7|UFHClb2}WiV=_Tr(BS6l=UumJ~?1m__mvQj~;3=}#G1P@|7z@2(HxQwW%``L^xGCKU(260Me38G52V_iNg<jqhWElP;y(|Jm3#Cji`WmJe'
        '6!}ZPOC)Yak-rReanYCg>xdtLR<n@%oWG8RXBsXX&*2+sV|!MI$puL>7QD2vO$NO$(@Q^~VjM@2UZ%AxGN;I2x?YG(veGL#NZ+MR2L=n0c+lHa=C7j=CYF1d'
        'U`=#ci<2Dlf?-RNh!w#6<s!i$TOW|Z#SP5Nc6`v538wqSMIFivW|ch_ttc~?!Q_TRE;5)RIAl!NOt07~nwBZV`$Df^k|HWQLC#n}+R763jz}$xNGx;MYX*!)'
        'vl1+Ms2OW+e1&3Y@+xZqB@PqpQw6_rSZGa-QkeLtWfrTzDjsoVvG}rW61N&AYNlDXs*EYdazl_^S^&fHvWqTTU1l=gmZ3GvBtynhX)$Fc6YrCSsme@dU^X$f'
        'RwgGg>V|<Y>cC|unt6y5?5s#~#umeowvzn3l?9^oN$VM&G??jj#!-$8LJ$Sy_$h{qR$3Y3QSa-Od7&>uYwLXtGsUZ|yj><588!<u{G>9iGl)pU6zAhkUJlV6'
        '0<9TmPIS`ZNjWMZEuW3jz|*+^Yq{0g_(I<t9#CziYp~uI$^>JD-9oN3co^S7B(Ng6DVzU|oypxAJj@Sc*#X|9db=_4AVia@a*%L<wN^vascI{IgY~`)4J2qr'
        'ncze;Xb7A#!Pz%xOp(7n<g{p=7JA)Q_hto12J`bGPmoJgZ)a;9B;-`JRS}T0)|w+tnW0c2*ARlesqi;@2B8d;`Ag4W13h)+?^g2;fg$LbUL!T{m|;;>%C~Vc'
        'u$EyAvCKb4MqKJ@D;<NLs8L07=@@i0M2h5Q$DnJ<++`&rR{t(@mzQ2l)LN;Pw?wQMm2Ydd<a*6$)Ih2;eyj`_Abdbn74Fh6h%><zg%z=?d014qn{O;}@)pS@'
        '01wOzTP8POzBeWm7qh3^*SfSaSCUJ7dz_jJxxyqPc$W@D9f%NXL0+NfLhGu+-3$+*n+kWcPY@^Hx|k)4Shg$p3V(^fLlDREYNp@UXj5jdBGx&_TVk&xco)^)'
        'BE61*;L!P@<0=Bo7hEVzI$Y?D^5T-o$gpin>}66g>oS!0Zm#<mGD1&@S{5gPg0WDm{MMQW|5TY?MmHta3Y+N_T6e>Opg1ySa;4VYU|A7U%rcQko2^4e=cuoe'
        'tYXPO>SE=y$P*D4Q`M9SW=J59vEq8B`iaArs$P*^y7d|LInygAivWqbA@X#A!7f;=D@EYq0>zHmRFRHk-ungpx-3l>ap1wkA@U^zqo`#8OGo9bXA7;~(f|-c'
        'V69Wa4my_h+}NXBfsBM>ZE+*#jrJ&p?-?PSL~ezn2+74Fcmt%wmU7zCIEOw3ju{C;Oh?frYdc~Y=nNw-bYQv+m1V7FN@QuR!gg=Kj+tOd5FvM{?i9(*PH9S|'
        'nOw8AMzQSGLawBU2!Gf!WqMU0Ot`W|dRf1gfRv#^FC*nc;B*z}C4xVJtz6FBkw9H6gGOBRmA}$-<IO=#szNa9^Qq`71k=1?EuS*M%*Te*TL})*He>#iJ8)P`'
        '2xH~JyaR`Y5k#-B@_ciFWXt3LIywje8<|fbs3I~B?agIP7YtIYj|!K0xd2uixNNp7(_rzH*$nZ5If(~0i#cJyyrrwVOf;3#hO4tkG&2N<-m(%cmJq}#D>gv5'
        '(NK`(9tcRn`}C%?lNn`u>Ea9&37VCpDpH#xYROEqmqw?}7=jDY;@ymyH|Vp{EQamr;$e3ELbGhfIYu?2Ml_L`neDa^Ek<VDTwjR6%@#VcT%sBSPpK)cZ%eg}'
        ';rwMz#|*yKxC+slE|KJFL=!}xK`~{bnJGXkekEEA+h$;9?JGnZmV))ctwf7v&BLAUUZwbYCpVrWC@A*!LbY6?th*j*w#^G%G&ArbK|?6ZF;<kJ7F=H6c830R'
        '6{<}}X7($qCDFX|*G*F+nt3}KD$`7~XjLr!;aN2m=cKm6k!(HjLUX8AiPfwJOGLYsWXUXQTEwz0)2zvi#;!C=stC<&k}uP&dF>CKXQ5fJf>%^|+bw*4{$=cm'
        '$Wr2Qq1nr3h5)jVJ(J8gm>7hNC48VR^Eo43Cl>xI(LATzDznfmcAaMF){MY2FK*FU@#3E)NftgQF>I#q*k<Lk5Q4CwiH92wjDFsl{DQQ*&@7sB;OS}e8O}A>'
        'e%WWsavH2IWu@)sav_d#tEbne+Uk}f9_3a`eC28@lTqq@6$^B-E*vYO$ool0=s0Q{ipsV`|8qn%;koQ``Bg6iRtcli1Y4n3@j|ZFn#-Y7TMhA*tF2hyFZ5NK'
        'I1ITu0O{2mYl!&hJ}d+a+kj}sP<0o2H<~$NB?93Tu!ZEky`$I1H#H7oRJz)#=LD1*2Wb)1T6xy8gjR*W5GX_`uJ9Ln5ss#?@;Au4O~s1v$`uL5NM=2jfe6s;'
        '!uBecCToRYLo2)1np25ut&aXe#Tw=dg9S;<2+PGm3j8J3xXL+DCH@j!kOcrM<l0$>Es~q>R1ASh<My*Tz5wE_#z0y})mG*a^8%>M-pD*+6LgVUpIFJtHf3rZ'
        's~->yx=5`Jv+`P|me(l^Zds_6h6W=d0yQESqK&xpb~%lh^%9HZGL1M9i=@b0S_+Bfkcz9BH3{ipDM~BHI6^Fo3U{rV71xDcc`2${&KGJ_iM>uW*%R3;^vcr}'
        '8yD(05gKD^c<m>BEYNCMz`V#{nh6ooqsU;#<TJ)>6&cJpLIN9>31%E2SyX1QW}(DjR|ZQTiek7niv}(fOY@k;Awl;_u~4E|ZZn%xDK|?82TjS~RGG&NBm^r{'
        'na2zyghFZ;lC8A(XN7g;v9$OZZR1jj#jJmHnRS%XlD4d^qG@=S>5WvB6RXCR7644D>_(%Lyf7Vhu22yx1hZ(IWAI~%$2pT2+G?4{iiN$Ck41ucOwuj4a#)hY'
        'g5-hqAPQrKU`UK$^)-T7vMMm+v(%XZ7oO323c4M{>g#ek>9l0>gU*?7EKVuLz&d`cPRD$~B%pd>rxM20&V^T<NZDZi^ku`E7qF3)tZK}7V%|wHh#wlamllL!'
        'oV;Ns9B*_*h#q4Rb1qf+)w~JybS#0_(a5UB(1$&a3N_0i?WEn~dHIK#C{pZL2_e!hDp72iLYXmSO2Z=hKhd%(6l><CB}mvJ#RO+%QPkqA4f7<>)2tL*q2mWa'
        '#yVG|IIH-qPFS7~;_krMsqoma5(fh;iWKV^Z|%TiX@N3Wg&vp^#fHEz5RGLXGuiEumrg6i!jg-OuVV1jLX#KGIw#rM@`Mm7jL_$6>t<<sf^t>3tTW`AIdFNi'
        'HaTH><+9yapo9cc2R2Kpc?adAsZnhSh@xGEYMf*A&y*Q$h!=*X5GtK{Dc&%mo>4XonUm|2SNT>iWQzsZVD+*Dd70BGhcoK(B4ThCf%o)EvoKIYV9{N7;I!yX'
        'uz8q-2TqHD5jBigFO}YmTZ8a5E778v37^C^U~xNEdXw7@-^PyBE3f4uOgXJxuVjnfG?OFs=nCD6K7F5Rgz>~{s?BaLWELvT3|}KU`$D%Mn`xgBdR&F<1)2)`'
        'qu3lXJd#yqZU-)5oT@9;V$KM7s&XazGFhI;EyrfDKWwgK*6145Du<&SxGj1!1vD@bW+D4|t9Epa(tB8HRkItLIi9&yyc(w!E5@glYC%=ZWqLz--$Dmru5+!G'
        'CuQPIU8$8pY*12Sg<__G;+#rlidAAYs}w5~XCF4SxrJg;7_K2;ZnfEDygptsmx;m&j#XG`HH;W+D(Ab&X)=upE6HM8F&Wgt8my44d9i6sd1>orc3~g5EXvuX'
        'n4{RL%}PD*eTJ(I1{05VoP-SeO!EFCFy5is%IL^?U(CV_eTim$(pQGC67{FrN&q^rAm2$dz0VgeDA2JXE)YSJrB0m~$;N;}icWz)$*4;DYTP<(8S<I4qN~kZ'
        'SugZvI?D^a8H!%-ovkC~XV*6Ab~4Bjy&0A?(=AO2i&^pc-iBm1QctJf8`e#!l@VCX7pSlUyMPJxHCEd2LSLnAy)PsaOCQIT(N<pYqA%pc%4cc*Fb5Y~txT}b'
        'K!i<GZq4U_CRl4}Iy9{^9OmVf&5UGs(kcU0DP8K#$r=K*9C$2g)&%UfzDBcxwvv2>$&NuNEHYkfwb_4?Lb;Xba7m@0^}K5&A615lukn%b$ko<JkAQQB?JQ{`'
        'sFjNcHj8zgA<Xk-P?2Pc3Sv`~Nu~pZweHF!^S&_}y^<{LEz9!u2KH%5j#%Dd1eV=e_`JCZ<#j<i@L5vD%r;gvUWgWwfG2vyBB_uyM^CMM-drVlhB5gHqe1Lt'
        '&cxHDR;GcbKsBY%%7AgkKEkLY+MB!)%!dh4V#;Eh#c!E#Q4!lNSEviNwmg}SZJP?obo>*ayxdtaw4CL17Djt{JqC5vGzUh@>#^+Laj{6WVG<V(ZrEiGnvRV8'
        'vUDvP-rg2vHbHnni>WaZA{{DlWfjo(pLnHL?#x&s0tXlQYzXE=sa@uC%HbS@ubN4g78f(QJkhvHG@H42jZ>8=F^q6;lCH6m5knAsYqQ@jQ2L_Ez4HpCn`33Q'
        'v?Pfp!EI@aD<S5P4#rT=bW6gRNrqon!i0{_U|77N(y9sa0&O$Rt*`RNG2w$wF<L=!b9gYGgpnH>Qk<j*Y5ZVr=wEWVtMoQwN*K&*s8{8;3#B<wsMK1CpiKOr'
        'wN*@ehEap<QfXE!_s7_yrCDmtJOLCj_42^AoLJuKu}I-ew6qg!_Ao6p3&V+0g_or3hXv1wP=wWxYE)?kNLHH(rv@X})TkmD6pqzOGwVa;qJAZ!88(>{rtI8T'
        'oG!fb%RZ(G)s_hgO_f;~cVnu}L@V;@*qj7ek?2d|z-lANO8Hho*P3|<V3$^?hVspz)s<>d?H=Y<E-6!PHY_`k15Sz)&PelI%d5t&M37TcSt>eXt5I7hPMS_c'
        'hcfZNY)Ke#`5IGUc7XoP#Hk9|yq-)iH1i(6+MLaB8um51XzwH&YjhEFARL>;q(#qjMAtSpGh~hTE4RfuWm4uPU4rFBuJbizz1ija{Ax3S%U<YBk2ou?R_JEQ'
        'RUch#^U^iPg2$Cr&P-XYn+m%<^-i3?>&U#Mi&37{X3Jas7n)i3xZX_Uq8ED8EsnFx*XUxxM>sZ%Nn<goCYj3ShNVOlG*=sVlO1H$W?t{tn;HB1LT}=iztCG}'
        'jL>Q`O!CVJ+q$wCTu#=cNSs%BBMHlZXoo3xlCbP1t2LW^&tGjOIOYqzb$0Mnn-#@UwV9dor=8_G&8bk%S2j1V!a^<(Qc`6!agcSrIVT>y&}{Tey$NSj?@e6c'
        'dS?pydS6)X&-<R?qO-*2joEV}uNn#4SZbhbEA}8>PO%5?q>4RMP7m5Pm?jsfq{oQ&-b(uT6ElGutofx`I`QdXF<a<HO9aN*YcuzgvB@c;fYh4jWl?SB73mAT'
        '8PZnoZJJ!9k}jj%tmTa%s}`~3g}e=<UxgTCzBm)C8U^i{@JB_0P0p{|G6ovQ;_5NmThUSv7;L)O!=w!RYh8_3Hg6`irHt+q&p&0#n7iB1!Yr<kT(vkGppr7X'
        'hWD0Un{PmEwHfwJc%e5DF&2l=+`PFBj5OxAT%^B{S)Fph8ajkok!Yn--U+cFRXjG!t1wn=OE5dj&8(qpvY)3+tI>-as7z}{I#sSlE3Gb<RAmR#TZrAi*`kKt'
        ';H0CfP)saMW2?<vx5_iYq})u5Rh)@(RTxIB&Hf*`3R#0PyMBthmi|Fzv(%_Gux6l%ZK>q>l$75L#4wmssT#vI@tL)cm1e?G5TmBttQ*EKIr=B$`b(PPr6z9a'
        '5X8o>iCfz4L^j$`iRmGT=w=fd<_$KX(7^bun9B+oX#p7q52TecX}U4TQ87HQ+{`rNCLUyo++~auO8&rPNe1zM46_`Hv!iL8dAFTal`9LE8d#I9QF<M%P)3P1'
        ';gq+PW;*dTft$*-Mh2nNyIUMBq!UkX=4F&#ZWspSSbMT8bqNswQ+K<8l%Z<xQ*Gth1|;bX!=WM)Oeky_PQSe(=)P>A7m8Vi<q={l=D5UAUaOjEKKiuzRjx42'
        'N}nnxe$9WR@yKF-bdN571PO#4)TY`DdCvPGw>E33bwfo|$L?Bc-Ov$VXeRJ%y_v}zQM$)<uD~OZmbGJnKd*h|O}R{8qopl`(K%T^B5Tx52n9vjZGNTxym^*t'
        '^X5^WZ;B;riUVYUd*Z>=hR?El@)8{4nO8c}kTEO+Cf7iQkC(p^+H><Luax;@c_j35q<SlB_Bc~nD|9I<e;{$Q7BEDXpQ)@vX5ho16qA}uCdnV^jBFS+S*9T6'
        'F10a+7y1%PquzH;=I|8`Gtk_zs#ux-bid|YtYT}flvHa?bVF8K^VM;^73;3vmslG0zG!%%uc!Sd9UopXp1!FpknCwPN|u;niktkASyS>yYDb$Vp+{_=<S_W;'
        'VJU8MqH~{GGh?6RD=m{mPWw1nm6(|95|-Jrl#8s^VDgidS!GP*NvqmKqCD#?b0n$I$Pd!<PyJcmTwSKkk35d!$=fCPtz+4|$g2mvxp4AxxxQK}-4xYU;&h$%'
        'mHEZ#S>H|QEGtJI-@FNQyW}-pxiftQ>7-S_k!T(|_2z(OrkUALx@3YzML^ebBY|5^dP-k3;}^mU&6*Q((kvBdx_ghU8;35FT8_=qhsPPIep=@W%%{E2aQncz'
        'rr#hYX$TO;Vf!;78VXMv;)QR2Cd@?PX`0sCr*)Ilgz<CvjDkkV>$yX-R1-BlNXKS*>&UdMpzX%|VyNZjXR0BErwJpmeVR2T=cmgfOF0#I(<>))t79*D-NNGU'
        'rutHkqm;RG6>^Pd`CE6G4QZ(uuET0G(IZZKOHSlVi)wSsX}~UR)OCHCGvDRC5#2@Aml5sJ=9uiVhRhpZnzNEo%q316Mqv@C?awLSMr?kLMCVYOpNYHe%;smW'
        '=@8odO#idVvG5h;lJ>#z)G+cQgeaQTW}*W&URSpSuN&&kA>#q)4MVte8eL@w5pwmWm-U3zZHy$qGr<d{W_bvjVec<AQzF!xL%vq<)h&W%W<OM#i4CCrvDwO%'
        '6>^E_$~2fnhmI_1tg{OM*6oH6#-eO~X12`s=_b1Q;qsR~Yi~8F##J|`LT&g%6UuIW#>Qe2bZvX(8o^P5E@)yhgw4;)gvk$=^=N{tR$CLxf>v9xx&lp~SlcF^'
        ';D1d;80tBLwTT-lAPsD+Y%XFj_<Ad4L$x)r_G-12kSz7SI1--qm6lo#F;g3k@Ln>>pIHHTuJBp5Y|N#rwi0lm-Z#ePg}#x+h^np3TdMc<ynsDzeO(bqMmlUT'
        ')-x8T%oL?YqZ(gPtkIPF)S7iJL+)!ff#%^RzsO)@^TI0~g9z)dq}ygg1ihs)K{halT_y%@o-;%U+WeN06I8_tGZBJ!lQ6^R#*;3a8xaCh)!&#)`^rl?rlrdV'
        'S><J$<FS2`5#eF`BmLr=9|=GceANxdi_v;B4E5NA&Al^G`Zmcom+~<z1z}x_N0fK~(p_k4mokC*QX+|6iil6x!!ju8l9~L{If=C^eq?^o=E3b_HbeW1L8u^$'
        '$`OWC*s-ktD?Z7<){Uo~F}%_Z8HlkZO5OVHgLeCvCjg-^AejRpUUtbks?Vh))}8o?7#!~C(%tygp_9oPBAS<bn_@_D`=Bp8#^`Wy{IIZ>sf~atu>8K_g|s~T'
        '3A`cgJYE|$G6E`#KvAr@**+MzkMV9<zD`j%200d11+P)WI3^{#(EJy_<>H7|2BtCbGK#9~o5vbHq^biTj&GD>QUX?wVqauZ<g4o!-s@SW`3x&w6N)Wq8Pk*X'
        '<3@(G=<Sn~fSV^-!2wTJ#+Dk*F11$1($-tC36gKbZ<+<kYBK>n9CE<aob)gOFGIbVd5!hnO?GkBS`#mds;$wx7y5?u(szkxjxAMfg_sV<R=GV{@7&3~Lu6U;'
        'V<Kw0_$?AET^2ZIOsxD(Z{NrGxee;Di^T4dbuw9htR{tAK^M#AR^^X@8Qq&7{}$_aToO{DV!p6cygb8FH^n%A?TQ@Z2&p%f`NpD78&!*la~oCbZ;SfoOe0h%'
        '3wzMZI5P3f|0i9InfqJq2@7MRWo3uMRuTHOC~gGL+UQWMWVz9`%nW>*eog9I$#$Iou^y!tcemI3{?k?a-S}|vTgOxN;-};I&BfuB7q{KRc>nD<T-}fF_aDcT'
        'mb?4$+x_j+!_}AS@BPMCpXncbcKk)3Ja;qx6py^if9ZF4&C_*zfAwQ^{HMMUV;jc)b{Ow5u8aN6x8u#@?foYVpuN7lN6XE_<NZ_rc=c_2{WN~D8$XWs@5h_|'
        '(+~NH!}FgXMsxV-vtj($-VC3wAHKckNBGS@&R@RxcD&zD`@VhL-`?Qkf3!|j`|vOh_yOM?*D>PV*ZILbeTSj<w;%7W$H(z%y1l=89KX8)E&B&Nb~O*Y-QPSu'
        'h*v#4w&>9I`E6JIhq3=Af6ght?yHL%eCyls>cjpaPsR=A2an!j#Q9NcSv>v_)O~S#zkk2KX|J#5clYgG+wUJSiMKyJ?S_Lhu*%~q2`|R)?yxNOk5`9Tz3OhC'
        'ZU)(rm8;XSy46K{eSNhI@p^wVVshn|LX6QIGc7NsCv-Us^V{}*-*(sI)o}X}Q*_$X@U9>nPgyL<KN$P`DXxZ(cTbP=bIh7#EnCRM$S|@(hw=XYmdnasveFBy'
        'X-3sBu73RdU^|i>@5h-9&$h-N9e36I49Pm#d>1w5JbUQw{<dqo{WZDq5etj$&%`H|(8D8sCDJBM>9ysL-@P;tbIw4_s|J#9!+kn)AoiSrxK|CN@fm$m#pUWV'
        'o;M<Q&WO^hMuh!i7%diIhcJQl%n|vsR!w;2kXYcF8O9d6GW3q-yfKAy#$?TF$HW4H%sL3Ugqb;SO!1sC1^3D^Sq9)j&x4rdjcqt@OzAA%nb)o-DtZj&B>1P+'
        'XO5{kYxDcpE~vSnvPznFz{#DtptL$?R9>I4q@MpV<w0iGdt)(mu1Vp{nbYS9@aL%b-)EE!5jP;al#1T#Gv$RoPr56Y-f)!6PPY`b=1j@2&lCO6Jyzdil%6#W'
        'H6dp;ru6Jlo_8GR#=O}mqqC9gGPuU3Ge>#m5%D}~>H7>*vv#1;EZ6KC?amzLnWsh!zw*j-<zW&o%dn0UK|`B!XY;&+#C!WzOVccvq&l!7pgnV#=bbH9t7zVC'
        'oRQTi1JjB0xsv_7^M<9t-J6Y*VA~->FPy81n)41I<4k(H)tLd#p>(Nuu5dSJ9zl6Qz1cWpA|erMREIP7x;gU@f}r!}&Bn=cr`oVG4^GW92YTK)L^wF*-e{nf'
        'Rmz<wx-sEB&m8D^M-liG)LX4k;;ynP7&d3{@!TbP=4q5o{9k#E#*(Q=bTMT?cZ!kK$qxe+uA=?T{&C-4)4MY47r)KLcWSqP*iHNI#zB3tyT84C+;uxV@krOg'
        '{QGX{xC1TyH<!DA(msy&yRN-%Z~F0J_w+FC+Wzqg58Q#e5x+g$-tT6o+0y6Y;G4O<X>T6){r-*~5Rl3-{0P(XX}8Q3hci31hFypMdVJWej<wzFSlc~}|Ke%H'
        'w|DK$fN$>cwS(j8i{0(bh!<dpA2IF+d}}wmi*|Py_41K-yPMnH^z`_2KkmAF(D4CpxO;j$4s>>|fN_uH>cyAq`}5rFZ=P<S9?)esJ92g(G2H7f@WbQye!PD^'
        'VefXcFD;LDed5Qz`J>(b<K6YA!!P$^+kc>6XPxGMaDAO0!<5~O@8|C<4}Wo_S6yCy^~G-d4m9o_KD1!Kk5>;Cf1X`bB>nTR{_#IMIskW1cbtx|KKs~y_Z##0'
        'esIF2**%q~<O*+vJ;X_{y&k5ZMh0$ne(Ym|gUdA2K-9~iob5WR%%p~CNG^45gqq-nP8(Q6Z5#TFQy18@AFqe2ZjZHi^Zw{TTwIzTv6SdZJo)+rc{wR-y58zx'
        '9D6->v9rFzF*l~cWpMg-@OUDzHrU9t$WDi$8M?mHU3cPVefEX!(_{AQ#u&7N^gPkcFY>-U@fpqye|+3goFMGgr;m55fAdJkLw|dh7tilu)h#UI3VwK`6u{oX'
        'DjAQQoLAr%;P>OM-F4Vq-;9sD{<__N+_l~9)8p>;@dJ4FJ74|Im%lqd{BU_f6eo2a5c)hkoDS>i0StY>j0?}~;)KP(u4Yf(?{C`g$Lo199K5ykBtG3gjGITX'
        '+Q$A7GfKg9HH;vz@WI1V^B0GG`;nXVYMzeb`0{5LCwz9X7G8_heD(0n)7ATHNYU#PpKM;}r@qPEbGzoKzyGBAw$%$>c-N^!j)gY~D)Sp=BJ!!mJMN%-OpVn>'
        'pIjYY%)VqC3bzy2&{uR$uR?eC9vpet{rIyV{qW1rzr0%A_n!^BzyCw*>E*AywSVx%?#J(blx5HH!5!qpsa(0-{oV)sF#dG+qh0>)`~+4h{tbD(n;>Gb_;y&S'
        'do--R=-o874|~e2Roah_@31uc>nHB&+~wI3@_CkR`ItFfy6ciUlKb2EV0-iFL@KUw@<78PT>B5Vw>W`*{6qC__oE+Xnh*CG@6-?8?Y_)Eu0MS~;78JnEeQd@'
        'wfF#<A3q$0<vIuN=1&~|D~s3NDqi!Pt_<M>jr+Vm7imAARX9?|yRpTNe%y_x$K2)a%U^m(<V%-_-N*Kuap^1$iS^0Txm-5%4TRfqI{zt%hpgNEK2O*F`j-FB'
        'U&9&mu>TH+8omXNLK5zl9rjx%lIfqTcVGSF-EP?i>$vbM<^sPTPnBcKy8M1}x%=%|(0#zF`9mDT{O%(A2F%6%zI)2Y^T}~|pGjOd&1nycmQ!k>3GBaZuc-}O'
        '9pvplT4cs?c|KP=mgTw!v3&L6&I7s(G=cW!{W#!+ec+`P=j`f{v&ND3j~L<O{{4r?@n%*}4vXfnS3bv5_?$O3pD%lYw>zgpK3wE1!g~JTMxgOR?ASK7*AL@z'
        '`kdUtK{(&#Q<8Um1CO7KTtrt&4jEd@#$7yOEnZ#kKkgq-o`udh+kF?9=MT3-*2VHMHP80v`9^H_56A0ktWA*EW0R6q<RVtiK`)!vH0JY*-72qF%?Q&rwjX!P'
        'IlnHt<;^pHvdRm_4^LT7TjuKGuz0^*wnIS~{Uth8e&&m1@7&!!%!^?}pSkyV^Ms{KE`RY%%{naT&!Iy?W~>YUq5T#_JY?~^9O&=w$8q>{A{4H#Z|7UlFTl|D'
        '<{@j^&sX{Ykw6*CnG~w+?alS4bpnpJpzGnwyV3in)BD!{XDS+(-|@Ahj;Zh6=nPEOHna|gt505!O&85Hw4t*$=$3$$3GMWfbYpM&0l$y1#t*N>ruvp=>*399'
        '7h>P0zDr}Lk{$ds1lyX?G=1=`);(zOW7oBf?>pCf9kd_Z6kV4rerOJFrhFfNdh%x2Y*S;#)bo144sFxMHu%16r%AVdpmsQ=ahjk=rnbi%sXppPqYGZ#jrQVr'
        'Pd$vs_a61Tzy6>9>gRv?7ysvf|Ha?@>A(E?>!1JCfB5;I{ky;U_y6N(fBq+5fBm!n`j<cd%YXgX|LxD_hra&0y}P>wCqF`>KFs&?ciHwChvY4-Hrsh(3PE8V'
        'Fef@H?;6vM`2VgMbn089+bMz#F0po0m@u<e*%QI?tBnUIG&MzRr+yhqKaIXqjq=7dDGpQDc|A3QkE$Ikcs;efAMAuxrP{IUgAHa-UEdBttIitpJ%@s0=lRrh'
        'cIsT<0!@AFq7VHTI;~XOX&nb0+pe)gNLYA;a=|jgvJPEfKpc#OZuoxV0i*6eWu84O<I&hytR=65wQ+Jy9L5&9+vHp2o30IGa?P0h)TwBPX_`_qq_OQft}Jl)'
        'dyZ$Z$=d7v`x~yJWl+NqyS_KRiBs$_MU6=wYs&U9bXc(|SBk<gyH+*WK0W4*r-M-`wA~Q<?>8vgP>^3)-Yo-C(X;`KX}hWETNNW#cJQ6WT)EabGsdxF7=<#a'
        '^&!}yGfatc*!x{K4DPi9nwRp`&_1>+zq;5A&V|8`-i&JMLeuq=)plwoolHA);85oy<lf|aGsH%#6n$hJEBx21*E59m$HR1BO*%hLaWobpYcjr@uoPV5Y)CLt'
        '9V@aVrhX3IO`RP^EFpr0q-c6Oh44KFk?p#Z`M`1C!f@7BcV4x2rqqwTt8^1ij6Sr<Hfm(F%B20&Cj<G8#WS`oli*%ElwrKy^8{X3Y>(;2d?yR~<DlH&R38E)'
        'T^PC+(!}XB^w{Q@mOk_v%LY5XWl@O$iJ)IQjPV*;-u-@#?Kw)BX~K!-ePE%-(RQjeR*hZirygQ1DUW&bX_%OAH1--Z*bPcqJB_Kq<h*`Xph4ch|8$JFx_W>K'
        ')Q_vMiK@Y&XHDCT6AnilrG1k^#0){T8yfF=2${j9F_{>Ma~)!5Y>$zSm_7aKS(@69(8mtL@UGQuV=y;U(<rN_AwtfD3^=5F9MPknRD(t9G?tEo7{ac?5fS@-'
        'VBzKOJB+LGJE%bGhBl`66HY+mh#9Sd?jT>y1YIFbz0*BQDr3K4IMGfJHEjctO`+(<ZX8~HR!-w%|Ka&rNle!fpEbmKYKJ)Xw)Y(iVK!K=QxgUoFpSX{h!%y<'
        '511x1C8{>iL0&zS_v0<Bqq`4~bUluO?*3Ht_ER@OL5d^9$YhgBj(@Y}HU0#p$H9kbGA)642TTw23uk-}U8>~;_FD`pPt|&U53R>(q=O2fgZicwi)wWZ3vu_@'
        'UlRrr@K@?WtJTn?L3`IRH@q{0>zX$h&U|Pt<1yYhZKFr)aX72Nv?Gp9UO{wiv{+d<tRp667#i>rr)hB3_el?$m9C+dy}@`+<W3r62l?OIu4iF3J&Z;xoaK7z'
        'Lu{dAO<1xqK<$DuqZ{9vuAO`wN9a9RZR4AahGyBicyL-b_@2VC*+Ve^Z=nALC{}4|ppHWIf`Ul*{siu{;1tv_)pE1J(um!gjOXt5epPH54ZS?L1TI0<ie|8B'
        'iqL?kuIY{GD29w415Qw=VPIy{VUs1u9tfeXGwKb-^DTB5&d+uIM4g=JTO3C)cczwij1J2d$Ctv&o!r<r1paPp4A||kK4=Vi*i5}?EzGS~kLZ3s6n6X2_K-DH'
        'Y_K+!>($sp=t3Sl-v1c`R_O_9JO<H?u&VTg149|7hv-{~?$-`yf0MmtSKZV8dR;ueWqC~OqhxUmBsaOhL#ly>0h0}L0OK)+K8!eOagGfw;SM@XAx(&>iQi)^'
        'kMw)<?(BN}_%N=kN4Jn9s+~p{DQRrl7E?7g6P1iK5QDrKp?Gu*TkjRb4~|aA@y0_ngiY++>j(5K27B4+2}iSw3QQW~1O)<?8^o}}8nW2VF^yW89=jbwGI7FT'
        'A7g{R0?aIGrmr2$?cF%9n1{pip|2>L;Oha8NwKW+M4=Zt*G&V)2Q{LB(VZr4ErpW<+OWfUHuSbt<ACAeP<4hA{1#)&;lrysmKq#UP)DtYwFf=5n^emZ&QT38'
        '>sqUH+Zw3Pkk6^H9mEu@i$-ZEuMvmx8;s|KbFptjXssV`f=zU9Xjl+fvrs=qH8MJLQecr`^h#1g(ml*QZ>OHPTOsssFq-G=f_-kH#mqppNxmndjK{}EC}WU$'
        'O$f<BXm`p@(>QuhSdl=D7REYevQ=*~pi@278EAa?I7Y-mD6m1Pd*L*Np)+7E0#;W)Ku<PM*Bms0PH7l_Nx?3KI`ZnZ4ddpUe6#Z0xELXR6D%xxNO~P%LdB7g'
        'S^;ZE`<A8hB6$bxFeyE?LmGV3;HNei-KAGApZoE#-Cq}^v}XMxt{PY_P(iW5S)F*mfd;E5jylrZa&%2$<3o%_ScI_M9n7E>QvB7D@&4)N>bkvuKOU?uqZBm^'
        'tXVVk<Ct1Ib~@qD5TU9=NrpZ)V%<U<Lvfsj)Io|*Bj#oZQ+n+<9-j862PkX0c-Y$`CcIaD>MbS&iZd)3?;!pr?YP6z1SUG1Y_7*%cS`rV9bbK7<y@6dR~w7#'
        'e#9)T>W_*zrv@-UcTMUb7F9P4;0Bb9fEj~;f$$-0Y!8i5H<NF5=YnqfZX|^8nPdCwKmA`n`>Q{}*nak3{_WRa|KdOX_h0<^fBMCL{x@HL{kuvf^Yz!tFB|@F'
        'u*L@3Ve4Vm*}jbq#{sKUPdN82%xD9HD|DTujK(_dC#*H&x`B&*g#G+h!wU0aS_XGz6f{<B;boL><;4A-qdak#FRI&#ZRD_&VXKY_n)TQbdwqh+IA{VEL&no*'
        'H#(If<QUF4D7L-FCSjGZXqvP4;V&EFaq*qxI30$lu@Rv+CK#_QL+5cQ>!Ej@8lX8124WwY6Z9+_`UGLGMw(DK8!_L_IK0siR~P-$-HA4i1qJP(!JPP^<wtP{'
        'LlbBrJv??Pj>gcobOh)Q0tQCPFlfjR=rmB5p=W(BH{&eLa*WLtRN346Q7*t>B6FGs+D?<j_*ADXT}O?9d<i2Vo~C~Au2nG9M?D%$WEa8oHfiXpuN__<(?fOl'
        'b}1MzhE?hN9?~^p3RA<fzAdaf)^RhvOA{5H6w_e3fSDUpr`p)T81-*7tRhD}%s9i_h0#Ek1^RZ9hebR>w}RaXkrtu5!#r<T3Cs=3^Ij3tm4+_)uDcMiFzwLZ'
        'JwChI(Zk?iWNR#57$K9xmN$dP(TgPw#i{FIS$kL|1`BAkqc^E*=_sEtGs;<Y3>SL(ZhyUR??1_iq(3@*9SbC1an2cmr=xhQjsHuoQ2D?IXpZ^ULw+37EN}17'
        'bN`1~7+u}oU$r;w^`}Rem*aP1|Fp#6o#r^^biaK4%XmR5IrH5XsX1K+zxnKfaDMdi4<7Ko<IUCa0Zz<SF+H<ziJUH3E+DdGAFC0rLChELpI~V1m#uhA`}@i1'
        't>MW>Kel&w`<wSybF%2+!}$XH@BSV9@Bac+nApb'
    ),
    'solutions/large_scale/I011/supplementary_files/native_P0082_R01.json': (
        'c-qBU%Z}v8b=?clKLl!JK~;1_FrL%ug<-egHXwUOEdv6S10qO9R&kn1rbuR2*9h8K^1_gJh71U@AwjmZ8hB}V;jht*G=Jd}WRl6MuI?e>PP@^MYBC=8p1Aki'
        '8=2=vU;i2*7e&=}uF8B;<QE^1iw`L^JozqV7nl9(z3Xnm^C;SE#y?;D(|>&Nv(G;N>|cKW-~X`LeEyr?{_(ee_r>piwb?wUjBPfJcV*FbMV7oS6Hd8el=Fl|'
        'pR{!qU4MF9xV>>)s<3pNv3#qj7sBvV`b=A{IJeuJDk&5dahk@IZ)v{GjWDV3N=lKZjB`buQ`vFB^se(Q))Pz%L5<ME<J@QUZr}K}^?7pIbjzvT(wL`N%yRED'
        '=2M-<GF374CKomqMz~yJgn{|gOU8K0RBrP$OIey;JhJ*|f!2zN*iaS^gPOYTl9&E2y!%0Tf@ixr_hs_RHHE9XVX**8=dQ8Dz5gazjU#GYQFTe{yVKjQ*!iR^'
        'c13uOLHX$w4&b`ldCb`P&gHIir!_NQVb?n88t*T{!;c3mE7ujTd{Q^Xby2x8X|o%@b1=DU4t^No$}-s&zRcUizuuQcR&;N?ui#jl+%`qm`6_W$p1kr+fmtEE'
        ';uuFKVm1ul9>(<&IOyH(I5dMLbrnwO&jD`fJ5NTd$n~eio}5s}ICA6K8!~S4gw$1eN4gtN+8yj6H{RvGA&t*G+{;OKTjM|Zp~?X~c}5QVeRy5pwj}(}L;i$h'
        '<Ho@qlGgd%u+5>$Zd`R8_5r#@g8}~bp;6cceiPuAz4UoRKCA)N9d@nvIJ4r@-aS&Z#F5tTUE{FN-dA~1U6UF{^zWl%giSl1P6kt2-y|(eubXfJ7muKF*Pqh~'
        'xW9VwH-Alfu;F8K$ht!VKd0Aya+bBr|1_Km*}1MMUXvm8F!*S2Rd*yS9Rd$P)>y6s(s&*=K6JhrjXuWG*~sG*r1hc6P8)ss^UuEg^*?|4i=S>bJ&|oTBfYgt'
        'mxenXmd^st{kbLXkR!!XzpWdeOrevc^&zC(2joY`%$m+OoK=+!@sZ?MuPM^QF{GztIi}0xNr=FCsxV5Gin)!)(S5cI*4>S!)#)cb3s7SMmpoPxjiqKvbI$2B'
        'Grz0c4sP$8`nqwu9pdbrGat}T2;&)bk<sDPm|*VZ?4g@kI`F~VvH3`tl)AJii|#Jjxi)OWB03*285($Sj-=EyGO?2L!I|5;EUc9leL5wx_1|0?9EPQFT7Ku7'
        'YhMA-)OGMTm_Z{t4*l`vyFBNMJ?HPqb8T!Sr1^jMJYMX%cu$^NsUs#W)kY{LW24Rl0gJfhG1Y4PTP;IGEJnn<CqzIKJVHg)k{XIM)@MTmT^BdjqP5~iP;QnX'
        'BA4@mdT)?$8Q4s*n6a2^YtM#>w!$i5nZyrV$#@wiYB4790?N4mi!X)9L<#@_B>~pA{A>^zrHoWcSxITE7DkO;jF1xVEo$O8LJm<TsN^gb=i?U3fCp7vU@xx3'
        '!l*IJGl`qEVI!7eq$9<QMaZCiVk;qfN2GogVp8$gAk7RHCXN@fv0Yx7r8-xl2^j$^YFLbPGvfaUG9FQ817Ii&8W(E53^7I*LnhhTxJl^9Qfgy_nXpEki@t#o'
        '&O~#|sI}Bsxe%ijtuE!_T$v~=ctoQIqEw?Y|8K%dtbt6R`iJsC84s0XA!aL@WGc*AF|+9D;?O{@!Hh=s{x7o%Gc8bKEjPx*LM()AMR!fDIu~S;Mw~LEjA4j2'
        '9<Rj=#ngfWnPBWb$9@%Nl4*^u0dZy|Uy9j^{+n5TM$EK`b>J^Fhhi;c3O<84Vyd)Wm6}poD`Sb!#@}oqWNR99)UUH)hE7o{kc!e)TDCej4F^~nNv(9e1~Vn3'
        '<_wHrG&M`ZY)u2N)!FDw@`xEuftTRS(Di&qHQFf!HWXT~0!>K(XSl*e&@Lvl6-~XAu{tAa!bq)<oGAKMu0{<P8HwwR0&uGuGNo}vw2Eq^CtcX|vlU%`%y6FP'
        'L=F6J(D;MQ*N2)8)=A58%Tnt=GuV-$PcuTArR~Ow&R=mR#2HaTpKKIpEv81Y)vN}}WgL}PbGi;TBWWyR89v5Z*w^wEy+216xSH1V3ec=ER0o1$dUdEVw8NT7'
        'i{@Ug!Yq7_gQ^=#Ajg-Yw&pg_^UfJz)3_TOgX*c3SlxD5IF0*+6-=z_)HIbsat?BnpogWnt+^4Pk&>&K%`V5yAfC|!7;L0g!-hr=45HBBYQ7FO5CR9<R#~;Q'
        'i1HP;0)`W%;#`+>8Aq0DA+6LxtovLe;AXU@T7%o9p=)uoh&YaVAaJEx2-}K_0Wt`U!B@cc@IGi3R|FX;Tn>~(-BHMwb+Bov!bdttH6`wUF7lPAvCy?KW^^bj'
        '3sGBhH_)h2>`b4c;Yt)S8sk_HHUfRuD%9Y$6(BY)ECXtC9c&ETgI*Cm4?X4R@WaRB7p2oGUER6z(Y1t(a1}J6S;rYj`<AIi^~zU0#HXpTju@^+p%h3HBj4m3'
        'lSkKYz3;!O<pMn}ntDVU`VM3DG^2F;AXUN4y6Jj(M*qEX<6WM*?B%2+K@)Bx5gUns30ucnhb4Y|5_(_>OvhSfQF+(&UtpgiLCT}{<^K2O*l6#HX7;W5yY)x?'
        'fc>FM9t;a&foVit=E++`K5`qQ``TvCZ5hoN+Rts8J1@7mVdR<4w<34&JIzhF&|owbIu}mmnUgM?cBuUA<2$?`?b6YQw@8(&Ra=$XoUxQ{vtXIf3VyLXi?`@3'
        'w^CSd-Bz<Kb6%-*>r!+wP8)~l_3WM(XO%-e=Er?e6z+BLTg`ckerhgS3QC-r*=P$K&9xP|_L-n5x<*5t&wZNOEZ;g798sQ|I8-W}MP^eDi0~4~NO|%22KNl%'
        'fY&}gZqnvF5OxF!QZfjSl3_$J_ItNA8D&#JYjoA~>>xdQM!)rxiC#AJj152LdC(61Sy>X`^Qx#1?WkoMBv}36pl}*(y6R<0z3nHRQZ%_3()+NVq%wc;!DjQf'
        't#8`RCilB~v-!h+{reZc{MSGJ>fb*9$?tyupa1yf-~a3npZ$E)$>_~yQmSl=GRSF;0-JDtF6$~B;W*g5AC=FHu1>5ZMHJ(5(BBS1&#GpuG?!N;0C-zBJ4`OB'
        'B#4xffk-9-+Pbnm>ekx2>`M(^W_5$@vU)!pSr9k%Lajm3bk(mximLP14eCpO2L6YK;*~2w_@4Ayp(i9eG!1y1+!K7^xVuBY+^~($aae;=ZB&7cEQb;8q3j~^'
        'my;TaOx2NKvjfgJ^<{mFkz0gBSN98rO!7^Tx$O}U4QUROj%<$#+-tIq!8A&UU`r7A%osVO@bnUU6}byF=C<f=Y5+L*=@CKG{T3ms(ImVn{lnN^`k0nOp+%~r'
        'r<vp&7w;-5K|EQ&mr&_PD?jPW-~($aSH11k)H48z(jAZf(UD`q&Wn0q$lf}07LY^40r<miABN7=V)tXrzeWz>EU$rH01P=^6@5S)`vKCg^`uweIg*yHdg+f^'
        'JmO#xVhsV%kng<s&hrn4!EJOgKbXN7%s`^fOiEgK(H`5ldl(IgoeV0l?>~6k_|hF)wLvM_=gy&N{hI&|JxW%$9rzxOJqGeHX4oq)+zu-?$pFG5cJ&(`PrpBo'
        'H<sK7f#l0Wa$TYsoVR4X-gB;In|*1(#Dm7}!74bPLy5S2V~x`tT|Zdifk*w!!Q`P$GvO0Ksf~?s7n(lfxfo&$oou}gG4i4d>;Myba<~TWE&1r1&z?TNdOjue'
        'H*@l>r{u->&(6L6ll&V`$VZpYdX_p3BreES>#FkC{SijwdpCoQ^%)sNjs1v|NESTWv&&KOI%!6?-n9i%m<%TY8tX0*dRcksrL1Afws?(T4#!xy5(Tf$UXmb('
        'K85BOHYaDljqO|&^s){`EUe%2ErNUUpkL^cWH)u)dh*dzdP$x=?LEF4$6V5HT$1Pg!|~Boj)%e9o`TyDb6`>A&8aMp2wV<Zoc?#?LROBv(IYw@M}Wr{efFV}'
        'hBqOPcm4_f-Ft_8?T7~r-jO3WM&$Vb$mqv$TKF@%8tOySlAU|$kCRVu45l4No{*eZ;t9;}!u23X{(h)CSy_+b<i2s}6~5RBrx}`tV<vqtW1Sz+%NHMCl4IbH'
        'R^cg-!1F1sW^cyO`#2)s9!Ts45%VbuVA%J_YjagBDUi^2$D-OhIHt>dMxc+Aud|was@9WQd<slNIRY3byYC}?2-Lz4z0*`s+qtZ}XalbY#F8#x7VONrASo}d'
        'Z#rKMReK7UDNC*p23O%Ob#=^!P`pkCPu<gzh9B)4JO6t2rf*RCYV!53;rIUly}NEe'
    ),
    'solutions/large_scale/I011/supplementary_files/realistic_xl_20261022_1_policy.json': (
        'c-ri}+v+VzlIC|W&^r`;JuLium{$=(h(UsZVMZ4kfzZp#ejX83=^hrDYsdD?-cw}_-CdQD;s5o8nY-KRGyDJk=l|(%fBU!p>%aY%|NNi+-+%j$fBRqfuYbG#'
        '-*5iI^dJBBH}@ZY```TZ-{SP&(m(#o|N0-kS}kl{EpA;cZCx#IU9D_gt!`bd{p4!?cUD_u@{{^D|F`^;`u4M{rLC*wt*e!-tJSTmwVzzgZ`I!LCu(o}os+oy'
        'q`v*^YI*BwW$S8n>uT*MSMyu7H*D43_$O-b{Qe@LpVYUXU9D_gt!`bd{p4zXtM-Pi+8eiOZ`!K8eyjHSt=j9iYOmj_y?(3qhOOEgw`y<Ns=axu_J*z68@6h1'
        '*s8r@tM-Pi+8eiOZ`!K8d8_u8t=b#6YH!@Cy>YAd#;w{Lw`y<Ns=axu_Li;MTeoU&+N!;2tM;a?+MBj&Z`!K8d8_u8t=e0+YH!=By?Lwl=B?VBw`y<Rs=axu'
        '_Li;MTeoU&`^&U9K5FmvAOErJclnFojWhkQZ*Hso3ak08tA(wr#Xs@8Eiryu?Jru*Z(S{HT`g{1E&Yj7_}O^!zs_p@Pt1Yt%}MRe5&Z0G`A?MT&t}Pg<<+dl'
        '<K1e%a*c=EnseW~n%}yb)p)#H?N_exa9cC@e(P#s>uOfx@ou$WtH$H^^zCQs0m9bR;?~uy#^c>;zgCTh->SWStM>Y>+G{l)`}OVLyT&7I)!wjGd&5@kwHlB8'
        '`u11Vc>Fzoar}pCbz@`v%X{j^#xPI)Z^p*hqP@n(Fi-uxz8M?CJauDZywzS~W0<G@Uf+z3VV=6NG2Uvgu`zb6W^9aawb$4fJ61C`#<$vQY>XXJFgC`ws~H<Z'
        'iRc>}!&dvloRqOKY&BzJ>{-p&7{9`5#>RNJnz1q7t!6bI?^ZK5#=F&wjqz?ZV`F^l{~8-($7)vNu|waCjbSw&#>UvQnz1q7t!8YDcfZZp81GiI8jn?bjg4WR'
        '`Ztz^u`$e3H#Wvw?KL)rdFt==&Da>`sT&*Pt@aul!#wr(`etkl^VE%v@m70{jj>}jV`F@)y~f7av6`_lzSUl1W9*QEu`#|~&Da=9MBmsLw%Q-&q>PPWs~H<('
        '&uYfT_!U+&HpaWvjE(VbHLLM>x0<mr-mPYAjCZRU8{=F5*Vq_4R<jz99r|W$46E@lHpZUSjE(VbHDhDE`)$U?c(<C>c&yrMYz*_%zp*TgjbWa;u`%9iudy-A'
        'Q-7~-#>OyD-Pjm!wb$4f=BdBeH)CU%r*3SFx7urLj2){P8{=E;H8#eM)r^htt@aulV}}%sjq&Yj#>P-0`o_kv)&4LiWo!&v&Da=wRx>unudtf2G2X3aY>aoS'
        'S&hfL)r^htZZ%_Lyj#uK7~lH8#>UvOn$>vh&^KdaSdE9VG4`xxY>aoS85`r>Z!<Q=yVb15W7S?`W0<G@jb&kM4D-~Djqz4{jg4WR`g?sdHimiX#>RN7y~f5c'
        'PyM~V85_eqbz@_^)m~#`>{!j%7~g8Iu`zb6W^9aawb$4fJEUN2jBi&nHii<>H#UZ?_J=tsV`JEA#>UvQnz1o{h1HCW@oqI^W4v3<YCPVpW^9ais~H>P-D<|h'
        '_}2e5HpY(Ctj1%9z8M?CYCMdMv1c`7W4v3<*ck7Ao3Sz8t!6bItM(cj!#wqGEDK{}n5S-RjJMirYz*_%-|L&PG0ampHpW}+H8zHM>hJZ<*cj%i8yn-T_8J>w'
        '$7;sL_*Q$3jj>}jV`F@)y~f7aAq8V&e7l;lF_ehDu`z75Kg>xP8^cyJHpZUSjE(UttY&PCcdHp2<K1dj<MD1aV`IEq&Da?4Rx>unxBjoOF?OtGH6A<k&Da=L'
        '<6&%!J*ycT<K1e;#(4MJjE(VbHLLMhwb$4f=Ba;USr{9`JauDZywzS~W0<G@Uf+z3VV=6NG2Uvgu`$e3f3I)G#xPIa*cflM*Vq_4Rx>unx7urLj2){P8{=E;'
        'H8#c$DHt2$+trMXp+xkJjbW?(VNS}}7`B?RG4`xxY>Z!FHDhDETg})Q?^d%Kk9VsX8{^$-#>RNJnz1py^?!|xv12u>@z|kn#>TK34`XBOS<ToO?^ZK5#=GBU'
        'Y>aoSS&hf4y~f5cPyHLq!q^z*sT&*Pt@aul!#wr(`etkl^VE%v@m70{jbWbpdwnxDhI#77#(1l}#>UvOnz1py)m~#`>{!j%7~g8Iu`zZ?!Ppqzu4ZfuC8BR^'
        '3|s9Fb5h2}u+@x>v1c`7WBdxM85`r>YR1NRx0=;>yj#uK81GgyHpaWvjE(WF|7&cF9jjT5#}0inHip%B7#m~HYR1NRx0<mr-u*UXW4v3<YCKl$H8zHM>fcxv'
        '#>OyD-Pjm!wb$4f=BdBeH)CU%r*3SFx7urL4D;0A>zlDL%u_cu##`+*HpY(CjE(WF_8J>w$7;sL_*Q$3jj=-t#>V(|HDhBa5q)E0*lK^6lQK4jt!8YDJ*ycT'
        '<5yVC*ck6tGd9M%)vU(j-D<|hc(<CdG2X3aY>aRHUt?qJSj}oYcIcb2F|5YJ*cf|OGd9M%)r^ht?zb5m<K1dj<FRV5u`$e3|HiT~HimiX#>RN7y~f5cPyM~V'
        '85_eqbz@_^)m~#`n5X_;-;9l6p1QFy-fFM0F?OtGY>aQU*Vq_4Rx>unx7urLj2%)iHpaKB85={1=o=fuR{O)8l(8{vHDhD!S<ToOzrt$9#(1}yu`%AQW;Gt~'
        'Rx>unyVZ=1@oqI^V|?rX8XIHBYF6X1L*I;zVKpAc#@Mr(u`%AQW^9aizs=Yf?^d%Kk5zk(jbWbpH<pF5G0ampHpW}+H8zHM>hJZ<*cj%i8yn-T_8J?*JoWeb'
        'W^4@e)QyetR(p+&v12u3V|=T<#>UvOnz1py)m~#`?2v-7F}_{R*ceJg-`E(o+8^emjE!Nd85?8IYR1O+6;?Ag#=F&wjqz?ZtMPcZnz1q7t!8YDcdHp2<6HmN'
        '*cdxjvl@>b`etkltMM>4#-7!Tjqz?ZV`IGgZN|oUx0=;>tlDdA4D-~#u`G;@VV=6NG2Uvgu`$e3f3I)G#xPIa*cflM*Vq{5slV4ZV`G@7ZfuOV+G}i#9jh4|'
        '<6G@DHpY(CjE(WF_8J>whZKyB@$G8H#!w>q#>TMK{xBzHYz$k?*cf|OGd9Mru$r+k-mPYAjCZS9jmNvyjE(VbHDhDETg})Q-}=AC#@Ml%)p+dCH)CU1jfb%@'
        '_N-=XjCZRU8{^$?Gd9M%)vU&2)m~#`n5X`YWnpX#^VE%v@m70{jbWbpdwnxDhI#77#(1l}#>OyD{k^^!8^b(xV`IG4USnhISk2fN-)gV1F?OtGY>aQU*Vq_4'
        'q+o1}Z&x!mh7!>?HioVChdC)@W7ulO#@Mr(u`zyy)r^htZZ%_Lyj#s`Jl?HlY>aoS85`r>YR1O+*8ep&#*Wpj#$$)R85_fDJdBO8XEkGEyj#uK81H_Yu`%AQ'
        'W;GtG_8J?*JoRrZ3u9xLr*3SFx7urL4D;0A>zlDL%u_cu##`+*HimiX@Ab{t80M)P8{@6^8XIHBYR1O+R(p+&v12u3V|=T<#>Uto1!H4;yPB~vl!(5uF>JLz'
        '%t;v=!&Wmk#-7!Tjqxk2W^9ais~H>P-D+0j@oqI^W4v3<*ck6tGd9Mz{;#nycC2PK9y|2S*cevhVQh>&s~H>P-D<|hc=y|kjqz?ZtMOR1*Vq{5sefZx7#qVp'
        'bz@_^)m~#`n5X_;-;9l6p1QFy-fFM0G0ancuW!c2Fi+js7;m-L*cdxjGd9Mz+G}i#9jh4|<6G@DHpUJq7#ri;)r^gyMD&e~VXOUNPRiIAwwkdq_N-=Xj9+0j'
        'V`IEq&Da?4R<jz9cdHp2<K1e;#(1}yu`#~&e~pc?V>PSs*r9L6#;_U>V`J=D&Da?4Rx>unyWeJPjCZS9jmN6J#>OyD{Ts`|*cj%i8yn-T_8J?*JoWebW^4@e'
        ')QyetR(p+&VV?SXeKR(OdFsZ-c&oj}#@Ml%u`#~YUSnhISk2fN-)gV1F?LA7*cjigW^4>4qHk;rTkQ{XQpU!x)r^g?XEkGE{0gfX8{^$-#>RNJn$>u`Tg})Q'
        '?^ZK5#=F&wjq$DjYix`it67c54t+B=hShi&8)MIE#>RNJnz1q7{WfD`yj#s`JXY;BHimiX-&hvL#xPIa*cflM*Vq{5slV4ZV`G@7ZfuOV+G}hK^VHw#o3Sy>'
        'Q#UroTkSPA#*WpDjq$Da8XIHBYR1O+R(p+&u|o>R#`tzMV`C^0ePd(TYJZrMGB$>-W^9Z-s~H>PS6I#181GgyHpaWvtj6QrYR1NRx0<mr-mPYAjBov4V`J=C'
        '&1yV$=$o-Itj5FG7<*PTHpaWvjE(W`w;3Db-D+0jv1+feG0ao{#<DOrhI#77#(1l}#>OyD{k^^!8^b(xV`IG4USngJr~Y2wjE!NQy0J0dYOk>|cC2P>jBmBq'
        '*cdxjGd9Mz+G}i#9a1nh#<!~(8$*fc8ymw``@@`+u`z5lV`J=D&Da>f!fM9Gc(<CdG2X3aH6HI)Gd9M%)r^htZZ%_LeCz)j8)L_6R^zcl-;9l6H6F&s*t43k'
        'G2X3aY>aom&Da?4R<jz9ReOz%VV?RomW8n~%u_cu##`+*HimiX@Ab{t80M)P8{@6^8XLnr_4oQ_Yz*_%jg9eEdyS2;V>M%Ae5<|2#@Ml%u`#~YUSnhIkb<!>'
        'zFp1O7)nIn*ci6jALgWtjbW=98)MIE#>V&+Rx>unyVZ=1@oqJ%@p!kIu`%AQW^9ais~H>PTmRSC7&}(88jl_NW^4?r@h~>Vp4E(v@oqI^W4!xq#>RNJn$>u$'
        '+G}hK^VGkwER2m|p1QFy-fFM0G0ancuW!c2Fi+js7;m-L*cj%izt=ZoW0<FIY>c<sYix`is~H>PTkSPA#*WpDjq$Da8XIGW6pW4W?P|uxP$K%q#<11?Fehbf'
        '3|r0E7<*PTHpZ{8nz1q7t!8YDcdJ>A$Gg>xjqz?ZV`IEq&Da><`oG4;*s+?`c<j(OV`Es2hp{pCtY&PCcdHp2<K1sFHpaWvtj1&2USngJr~Zv)VQdWZ)Qyet'
        'R(p+&VV?SXeKR(OdFsZ-c&oj}#xPI)y}lV6!#s6kW4zT~V`J=C&Da><YOk>|cC2P>jBmBq*cdycU~G(US2H$-645s{hOPF8IVodf*lNbc*t43kF@A;BjE(Vb'
        'HDhDETg_@b-mPYAjCZRU8{^$-#>V*8|1~zoj@7KjV~4&O8^dZmjE%8pHDhDETg})Q?|z%HG2X3aH6E+>8XLnr^=~W-V`G@7ZfuOV+G}hK^VHw#o3Sy>Q#Uro'
        'TkSPAhI#7m_08BA=BXPS<E{1@8)L_6#>V(odyS2;V>M%Ae5<{`G8?15s%JMghOsgBYj4=9y}{TRw%QNoq>PPWs~H<(&uYfT_!U+&HpaWvjE(VbHLLM>x0<mr'
        '-mPYAjCZRU8{=F5*Vq_4R<jz99r|W$46E@lHpZUSjE(VbHDhDE`)$U?c(<C>c&yrMYz*_%zd7lDw(_g|WCZv3@)vtEE#|5JRi3)vs=Z;W_QtK+oBl-YHBbGW'
        'KT)<a9?Dk6L)lvS^=E2t{z>iqXZF<nR_zU2wKs0n-t?DgZ`!K8>4&xVU&m7qTeUZC)!y`%X>Z)By>YAd#vj(+e;rRfZq?rOmuYX<s=Z;W_J*z68-7@O|8>|H'
        '=`Yh>zg2tvR_*m$wbyUeUjM_|`>)Ez_`TK2*46UX)za40;?~u|*46w!6&oY}q`rN>THd-^+PYfYx?0$}n%}ybGd6~;_J=tsV`JEA#>UvQnz1o{h1HCW@oqI^'
        'W4v3<YCPVpW^9ais~H>P-D>~LH6F&s*s+?`czmn9;ZM|FV`IEq&1yWp)!z6gR)-oJ<K1dj<FO-C^Rv~V#>RNJn$>vh(B9`74`XBe%t`;V9EG2al77FM-@2On'
        '$vZ9m@M_;jINbl>p1R+vz2Ps@-n3PF(^l<GTeUZC)!y)vtHrJUYuxI;{+Zevw`y<Ps=aZm_QtK+8@6h%|H<DLxB9PtruK%d+8efNZ`i86VXO9rt=j9iYOnj@'
        ')xuw<y?(3q`mNgQw`#B7s=a=z_WG^b>wa>zKT~_%R_%3LwbyOcUbj_y-B#^&TebIRH6(3a?Ps+&ejNkLTUSe4SBqO$3tLz7TUYyWnZ~WFrLC*|toEj_<H2d`'
        'YH{moVe4vs>uNtPg|KzCxOKI(b+w<>-rs%yCwTyFD-XbJ<pH>@-_37bEo@yaZe1;HUCr1SwwkdqzWZ**pD;GYZZ?Mh%e2?n7{<o<eSO=TCEu&P#>TK3k6*jS'
        '!`K)*R<jz99on0=YOk>|tj6QluJQQSVPja0hw|)y@EVVQ9X5v5cqrfWpQ^^=Ux$rhH6A;(_phq)*u%zfKWRgKzgpP3+TQ4k+Zy3;TO%B9YlP#+SNk*T*?)F5'
        '_mei%_p61itL=@xxUKP$y_^`gHD2<w+8cf;Hir928|wSj!q(OHMqk|4=!@GLec8*f`C0At|ITa-x3#XvZLRBZTkCq<*18_IwXVl)t?O}H>w4VQx}Lpk48K)-'
        '{Z{SuTea73)n30<d;M1J^;@;~e;hW3+v>l%t^TXq%29AzznkB>TKLNtHve2~47Zi>;I=Xz+*Zbe+xp%7U&e_sHpbV#<|p|RZYzJnZRJn6zl_CVYz$*#7#rj5'
        'YR1O+dzQ)=5C7z=xvks|x0T!BjPdYKx7uEYjoZo;aa)-p&iE6*z-oIZl<Z~LxUIYsx0QF|jE!M69{)l$9=|dh!~JBPtkrlZKH@)BjmKU#hWp7n+3#0NR^wqc'
        '9>4FcZe1;JT`gIS$G>Eahu^BbeyjHSt=elf9y>JT*Q)UdTeUZA)!wjGd#%P}hlc$7)Of6H4F2EoC;sjK`QQJ`fB!%JxBv6M|JVQYfB)zI_Fw<)KVE-MV`_xl'
        'Qu~CITB<o^-+mim4!MRZ4`WKD`jmW_9u`+VDapU$Ybm);&r&NN7h0{gJ6Rx34`V5x=vwuqhTwah9)?sut@$SFm)hnReRLlebMLA3R@?N<`S_6^5>t@BD1Z64'
        '59MF4pWdU3F~k^4nsJoy@vig}<n$~j|B2q!17n;2WD4%ndI%@T`RhdI<@X3aK+cZ@+^41-HHfYxS+gevBL7U__jW=oGsGA^Etjl8Ow~8}i#_+8<p+g4!>C1m'
        'X*%UNf4LlU{?weSiZR53JgSD#*H3Xx6JzSVe`*P*7#EQ8%BPE<RFJjQPYv#p<Gie3{}fRX4P-))&h>_7#yTs2{3Us@UvivrRAk&WF}fT+qW+f{=P%x4`jk*k'
        'Io3rT<>Sb=z63e{((1w|x0qFoqJr`_%O%M9Z^{<_v>Ky=F-7#s7ZH||KRWBNDF3H==kFL(m%kT8wKOp{`7|lksEV<QFwh!RjPmO^IW95I4@Ij!F*&D0^zKt*'
        '(Znc!seeip5#J#u-(@!j!RTTW{h7ab59#B&9B&#(`8M)@g9@^={)w#>6=bgQBPVEA<tT#u1dg%;<oqzEEPKbDa*Xre45C<BPE-|T$R9Z#@`-Z(JT7pQiHK_s'
        'rSw@^DSTY+UORPUCw+YH`2@M>qw616T023`YA%}badM=pk_=6>r$kkfzVuI$Wi^bh$c7ZLXc%M9a+EdsnRkrxm+D7OvnYSeRi76eMUDsWl6rf{|H!`TRR<aR'
        'M^3qTf?R~<MSCh&t0GDHbMnw>l8o}bWlQ=?l5s{N%Isw4X(($CpWsCx2g)!%bh5Q%X*uj<hoyO|M-fQruBa$O5tWQ`W@~4w{F#sA?omYPl3dwM6jK8!*Lkk_'
        '5@ne|qRXzHqMUDDpv$V^lI8SFbm|jIbSKE^nQU-5c>n(FcZ)!R{80oXM@p4n;KKC#N)<h<PY*fZ9^Vu*=K0MichTdUfuH~M(95Zje2qT2CP&(&GV(8{k596}'
        '<y|oZrsH33TTv(3_O8ao{t@jGxy#XU{>3~4sbV-iJrtAj`OV0g^7Jr><@ETb6D^gaqiHDRG?mlHhoYgB9r5X2_V$5twgANRk?TP|LXf@X=TDcN=$eaF2h!x4'
        'dwM9p_W4aOw$tOA&hvfJCCl0FXg$htR8(135lOB2lI8q)MDyf&5Cd|coR2Cw82vEH<X{oyo_A`AVn51}aEWAoD7VI^Jw24|`S_;Diw{(r4l{_&8oMgYDl(C+'
        '5>%L3d=GJFG-2i>I|#GvM7h|yxE}I<i`dI@Bc>UpobxrhOI~$GiIwp1FmsHEvvUb^22#Xkby1b2m=&TS;gaS2q8!86Y+VH@8%QqlQ<Sqq6YxFcemyZR#;zEN'
        'NsJOF&RO%z*XdZ$Jp~=3=j)_Pl8b}Y#b_->m858_=tl|4;UoU2Y>}E&LCOs!w|Pt|M%m4|xujxrVkP2woEXbu?t0MxSs=<;>HLgQZt+i+{i9=ya<z)jr(*PS'
        'C(C!!Fh;q{<tkU@C?1*I<wcbvcdi@|mmFue-HDCp*~=<MkF}3N4vdQz>BPDc-xNg==XZu7R+$&8MT5v`?=aakh$D#5nhKG_6%|(?I(!do3Pp@b&V`RyWKD(G'
        '<l~4}R}P4?nNy=!R`TA7FfFz&@I{&BbQTp`R8G$NCLdnik8(z0L01i=myO(_xJ%lh!_DmED%DXs`LS}AsVJ*_AK3s|Ln+@<yoA;jIi`$DkBxnR42!KBK2dBN'
        'IhtjS`U6cr<OhkdARAdQ%0{S*5nZYnQ;h&i>&~xkgm{YrR!pugnwb{!Teg<NsF#zc_r+BbTPlhLDEmjuqQ%AFV(M}>XSs!nTRbo)2ag!o7;+f=i)AV|x0n%`'
        'UnAdPekcysM|MFMzsA?av2|<_ar!lo33+AtxEe^gBR?IRUI7^h(Z%dekah9-@IS<{IY7?R6rWypi5Lq9$hx=@f<w-%6Xg7`*0I0R04bk$Hn9t~xp-o7Zi!<w'
        'djq1wa%$B}mh%USPPPJ8y#iCd*M|s=3X`~4k>7d3oTZhx@I%m1%J=ELWF4iKt2vggqm;8ywxvH&&YlFq^u6`!i38@c_~>Gu$VOLD%H`DMoH<c0NaS+L*<He%'
        '9h)YXlYD?nnDd*J_>TPI6XyJ|B)Of%S3Y6R-yq9@Sj6SfVTv$CsgedWM!DBq5{<?n@Of4Pm+^80z9LQW{IcBo;;|^wBseCPNYP=6OytXURhn50ExCx5jVYF$'
        'lLN+IvYh>C@xVWFQeLv0zq)K{(RF!A0V$^sTN)qLW0A}_>IeWwZDU5lV{$KMRb|D|7W>UN9i&`Q;`TOGmh#o*_oSl23|&mW){_d;qg*vyvYfTR5z6vns@-AA'
        'E!#dsfW_bzqpHm?36RM*N-9j;NBK?lgt;i*h~(s|!i-{y`XU=eg(>Dnk=y@-IqzvN#!nGN(P26<V$f9$rZ~xB8v7IG^h~T5S+vQKAlt<+sxD@X+!k`iXjci='
        'pBzp_J%40R$`LHSincMm*c*h;RAGuuAllw9Va6GW-0<?hsxTX|lirGkQhYISN94>qP|h!kmn<iY+~Y{IEz%N!$eEvYkRGKRj@2FHu+`<J)IiG5tfXdwCQ5Wo'
        '{$^1{Sw)-0I#xxAl@bYL9U$kwm|K?fr8xy8MjnCC>)G!|ma;ez^4n!ciCrUSVZAxG?dc(B+~b>x*yz*480+(!;_*Dc>Ez%Lmw>Mm<a^H-bLW_A@;QfnvfSDY'
        '2fvAAvu{{_H~+R&*~BVNaVY)M!$?%>>0ux$_4Lpam3n$8*yIbzv83V@7vF*Qz`2^@Vrj}3K5#Ckc)=Ny^IEjDmA<49#iw+HrjOrK7Kyn}etI}Or>BRGu++mt'
        '`5}Cueu;B&os#>AV-R$hB9tarG?-cTDuIj>=3>IvCPu0w&_*n`Ev{4kBo|JZlto^0Kt4Q^zw`9oNcg%Gs)|vLz7a+}G3F(Uh@t6JQHn%9Vl^M4ToB3zDoyTn'
        '1z`#}B7w}UINTvG0f|aXI%f@r=#=;&`ZLZDQOZk<OA^t$5kplWX1SGfimDisT<2B(1qGtmyz*K-g*YdW0@1OCS#n1xCa*Z7Vng^YenIlf5rH8s*Q*Axj&OZH'
        'rMRS}#0w*SdLmq0Tyd)9-c*H{<R+J|rU_B*zYq4lhLG4;;cp!X7e7mkM6pfViEuIML;LiI6XwKqT+*b(y5)vEh1eE3xe+^6k5<`mWRKLNRXk?d8sbT57-iSU'
        'ovKQa`&PExCB@mOAT}m;SyVALF-LIG6^vr6R-90|j#HDTGel4A0XL5#MUHv-rd5+-Ae<n!=Yh~I3dgBRs7Awx>p?I_k)xPn92;^QY8Wf|WlswAj<K|W3mQ+1'
        'dC5Apk(OxAvxyc-jT(}oVw6ox?TLy}uGJ6d&jV-iueg+B2`WgUV=Wi2ZO2G>Ea7fzAVqabjzJNmn7LsjB@~RJjGQ-FZci-0Sbij^6iH1-U*%|Va;Po&yfSjy'
        '9cN1p^u+<oj_XstL94?KTz->$+lU)3Z>QxUi5t;ALa$E#rNvVsS1!j^9wjQX??EsRmxvU8Tl@#HE##|n3yL?oSfnIv33O)uXO009*%1Rv%x?{2LYsSuC&sk+'
        '=W^}zoK=ioHkbU~a$sCw;CXmL12>3a<k)&d%3|yG#S=;Z5exW0Ih)TUZM_$}`#>3H!&~l8`Llw7vZ6VsEhp<o-1DY_ls_lh+%G{cUXtuC*&df5XSF0aCZ>QU'
        '$Uu&*=Tc6Tb#WjDkfNfLzb2<$zGOK&37mv-D=Q#F8XK=B?yNXR!o@jHpBh3|F*-4yoao$%u`bRY{%*e{xquAAD)TzX5jrfFC};O7_ws47K{Swwqfjp91LSN8'
        'g&|52mV%O1<z&Y67<sL__~w*-xU5MsP%|dyOVA`qV62FrsDczn7qi73Am>F#LR2=$iE;h_iSjnNnop4Ps^Wit<O<S68Hh>Cft56nLGG+i>E4MW+@hN!#G!F<'
        '%c-q`l&_PBcWaw6;|z3COm~o}5NwNC6J#WdB4>e$F;LebUWAHKj6s+4CCK@#6NCMe<?o#sr-#1#jQ1fojaU@(4HJlpk<QRDdMbv<F)7C@7GET_ae$onYZzG+'
        'UsRNGKT?c(Npk)^PHY}ZrZkvxx>AkNoC*`SSkCgMz!c9lkQ1j~$`>~~p(IK^RLp9kjFDKIXorfD`j0$Pk@rpMaTa=riY&#S6MvwEOO|=YL9t5nmn`RpwT;pd'
        'O_t(9%K1@U(Lj>SksC(NJMqOSqnm+<MC4ElC(2pS^6H1n@I*Q54>r0u3_(RnQJv`Wfilh@N3BY}B-v(=XtOwrDo9fFsMY~;Rsk_g$W2uZq)&2(q~ARJ{b-W-'
        'v#4<5*Q8S7-Jfkw4>{u=-%P}zo*o9`P)`s2sL^|P=tNJc@+CJUR@mYzamaD@in$`ny4c@x?Q&}m-=*JN+B(X#$6s8EM#YT`PY>lZeST9k<M~ZTjo!mUvB2f~'
        'WU`<NN-;UaKPgT{iCZs@@QHGXr~6S6Al8@X?L}N(EGQpzAY!uQr-#E`dV1(ak)HlA%1usU;F9HRVG8ySxfl&)5s@@mR*@z73&QYC0V%@Dav-}dZVyMqDlIVs'
        'V!8yfBoG^3xc*Qq==}JmoFjamc8M}Am55^Ph*lmT-I_u4l&cpFrT8->d@oThmOI6Ta$#vO<tF2Xz}AL?(bp>9_~EKQku1B*VSPP3<P_;C1Qlk<WHieuOSfha'
        '<zy9CQ-vuvx~Tsp%rzrLp>w^YIj`!)32A8D0dw(Ca)Vw#w$R`5^I}Q+;;W95K)3w86XgO#{IHyyQ&Ea`P_(WJQ+!R*l2Jz~J4jx>gjtq^6e`l2hLYSdZ&n2*'
        'nNe{=y;vv^IO3A;m9HabhYnKQFrpyZwiLgg9DypyK=wmygcD;}(oy0~#?)1e<L2%0lH`(D6DLHzUr;fMVbUF?BR7mxXMCvV_kyFXK9Rtdb4e_4O^}@UUhDxC'
        'WEdA>RR!sx^bnO(K(ehq)Kse=8##c4k#GkoGWt~cnJ37_=%so=T#ysxnsY+YiK}HfhL$6Q6Tiz2(@=WZ&GHwEic%~#T;F=4Tr`sV*;CP^pd>)n<t+^*0kVw0'
        'rJ>A)fP7AxEa4cCSjZYmPRb7nLNVV(=J`h=OJT4#avHhCSo)IdD^$Ejabr8REQ>>txJ|449y!6=T&BU7ADL^uU!CvoK+-0AN4Q>28Mk;wB+JDzs$!0c?Kc~!'
        'ql{K8O$woAHITnG${xh1l^-^X#FMlYTMbqaF3t>5+#<e$3NfP2#KI4V^H&$OBo`Jmh<+51amoPEFTNjy5DsAlAtkhO#%Ks@0|giJ9pR`e>)1^ooG)Ne8aGM|'
        'B3!d2;v^T$2d70v==+F(sY0Z3j6jBhP~5&Ij!jl&*hT?uP-R#N9CoM5a1@p0e9F)*t^&tkE<r))ks+mn@;~hMSxr6RjapP0ij3rJb*BuMZ%SxPKIkRH`A?Es'
        '6W3RjV#(l$suVLemMo}ag!U<0K*dP4P$8Lh$LPiMl54q%B_SIjERrG?=S5o;DN-|*Ne3%ZBraA73@QloC^#GyQ6QZC$dLoZ?YVD7KiGLKs!|M8`i6Q*arQCE'
        'kIE5NG=wh3kEcuqD`So}$`=_0SYAU|j?*ow2%{S(^@(u)F>-Q$ipWqEBJ4c5>Qo_m@f750i7G^b(Nwt}5NBnS8%U(sP*pI_aScaON{%q+y4WR)zO@K*FK8HX'
        '7jxt6zw0T6UdAF(A&TLdDe2cBil5-AD>)#}FA|BCgZPx<ysG#*q?Te<A&RO0k>f4jA-X~`Puw~$`&+j8j6?i{Pwb=K>xNOR70Mv8dZPMq5y>&FV06^ciKn1p'
        'bVQ=5D^M{)&XJ#aiE(~d(PJwA6pS&EcP%HzY4^JfjWWpjCqF5**~$@dU<8V)E4xutjsl5vVDt-)KG<7D(^W@_ro87=kZ^M_3zYrn3MoQSV+A8+_xMpNM!d)*'
        '4v&V>iO&n)=kE`HKa3=*kh!^g9Hv3JyRz-+AxGQen~?z2)5Aaj>ggeJczTm6wGWk-7~b`k*^uKc$PN}M+~gnzw;1E%2UhWZ(o%7TD=Y7$^G_}wp!kmA>0uxO'
        '_4LpafqHuAh(J9&6yrrcP%Ght8J5CBhZ46F=2DVZDac9fggJkp4F9;GIcTe2{39wBUDsiXp;De64hQMsVd%9!zA1JeH0xefm^G5ebeA;qEpga-yQI0~qGYqm'
        'c@`Cz=sSBgk3e2bi(4+XN-F7;$s#W~=DYq3ckAgr3SH$sj+ZExtRY#<*i?veZG6bYDGEzu??W~8iEuG--Ke~D8bk~^F-M&^Pu<^~a=ISK57uBbF%ROyGmem6'
        'OI0Dd^dXjULR?@pigL2HC&}_d%2I_GMh&4mg}7L_fgG;fatc5Pu_la|C0^$YLd<60y(+^pBHQkg;o`<pAqzKEMM$-pTpAie`QA{nwB3kF{ekDEAtVYWf9(|E'
        'TyY=<u9zy+UJi(HG2-Rh;H-%IlNRPRv`o2-qkgiA122AI(ofb%ReKJq6y@lUpA%FmigkoFa&5&0N2jvRX<}qce5lG(F^U@oB`YczJ+-H>7QGmNON}_h{Ldg*'
        'YGUM=_l44ZATHYB2^z@8I5DpICt5zVq=OWXgSrV-l5LoWbWBiCmca&g;Y2w*K(H&l{5uLvF>~dkXEEhm<I~^Lg`L_U6(xNOT=FN%`7ic%IC3Y-C0|%Z%}G^J'
        'QYJ>SS=o|s8AS)g+fhM^_Q)U18c5NqPoUAp06AC5aWQ<TO{Rt<I`>0lH%~emhXuy8TU-_bb0i$t5OIA-R}9)DaK})xJ^v)48RCG*KPR2P_z(noV2(kckMmgo'
        '#Q=>KKY=9XY$X!4%aqecZpt~*BMuOOfR2Ti`qIY6k*I~bEEd&TDn?FJd=G56fpWI5X^WA$?GKczUoM--Q?x%&&Nztm<Pl#5<l^qt(Z;1|AW5nbj5|T*#fK;#'
        'c90HIY%FoxiUQKX{+Dxt6kb^ZcDN7X3#FuDl=}k$T~RRxiultd$kpGYiAz=mSqCN7IThpJe2N@SjI%F56&Wc)4I`Y-1U>PN(NUl1C}j~FRDNk(Tywd9D8apB'
        'bkvE--PKi$RGGt<IWdMABzKdXE+@!ER%9qjZz@PRK|jQ=HINaaxj32{NCesWxC%(LRE%121jR0p^KjWbM10y{huu+%oA?oZtePZ?TuvR|Ta#oaL(!m(4Umhp'
        'f;iG5>l5VsW1-}EObG?0CjwLbCCd4ukMwA1@kIIC-$M-u)#R`hQ>A;tj1rSqd~gjV0kJB_gNicMVY(I-WgKO6&1s^fMH~q%6(oJPU}qj6XN;m)E&8TolruXM'
        '4?Hl&=^;0;le<LD?YtCXJ3?Zz0fKtCrjc$WSE8Id!|ZFVpBU$depD3G7~u}m(H}{cJ3%f$NR9S<Nixkq@?Z~k6=hA(dSkew^z<2k)!Qj}3TZhb(kP5hI><=%'
        '8T}3Jg7l-HSkzU+2$j*vx48)t+O4daTT>xYcSO?ugcxQR4Nh-41v!NjFo)@5G}`1W7^(82zk?hia+10w&NA9nkt$Ij%3c<SP@IARG0!+?so@dzeMbsNxj`f3'
        '2Nh(XG~8cuoHd|$nl-tggY-q*-qcl)0a9}fcaR<y(Wm_5+3&}apfk{EO8)gidZpa_+4l613XjJ(X{z}6rY8#Z^bk2by(!?(r%V-X6f<)1F>p>Ctu``e{9=5I'
        'We(rlkq%r6Ht}gi(ZcyBmn`AvF!1n@zKV};dZJJd57`=zZ;JWds7cHx%zQJy$=a$g<;rp5n;b9~>zjQli&7V`HuI!foB&nTfr!0Qo*v>YJ-tc&?Bknqn8^2`'
        'KvF|V8d@$%RhT3TWqSk-rI=0>;X4f_Gy<B($+0Rsbq(IoT#?om=WkuyKAK%VJ#56Fo*vfNs71JBxwuQR#~Z!;6qF<k1%)b0IWM5U9I{-qP(*Q4I593+s5r>l'
        '>?1Lk7KnZ{Rk~!gq&<5YEiu%GrAAtIIu)Wgrts8ML6R>NO;!adSBl(m-6;_L5y8F0xTI(*J@;BUAlAh#fl*VaQEzhku96CU^uy3Gju3aa#JD(Ejb>F|6{8qa'
        'B>qk@F3|+BD<Si1a`Yp9>w^vw*TV;|f)pc{kXb%KuBNWo6^(uu#15BzHR9VvKV4IxS5>~`xFmNeYbPnBffVJTCE>Lt+mebJ@!Lz5Wl2SiBxX_6)wK{lG{DkP'
        '%J+eJsGxL%R4E!FK1P8bv7`-2aEkmDNpjd9AsP)Nk%UzGU6PI#k#vyIB<ZLQ%flH~BuQY52CFK@LX|?UQN@VgDo(<{xEQ*!uSA(srYUM!@@ZlWI6{faexy}F'
        'AZ4fkjGijld;*+*N;^V^Nd;KsSYbb(0B3_VkGevZyaR+l4>kG}VqVPLgrn0Hh>koKWj5r~OZlNXBu6efiKQssvRpB3`9UyS=&a<#|5zMl+F%f%%>_qe@sY?I'
        'iQkoIPPc^qsha!97oc*8c)?<nj?{Rhn?sz_l(NYv)N+LAD5{BNaUV!H5lNC?-2H5l#-qzsl0DSh;y!d}_i}g~7-tyhaVbrM=*bz4I@kemevxn(4df1p3qp$6'
        '61Nx#+iV|`Q=^Uc330Kki5NndQXo<>)<X|>h+<f0E>=%4nj(=IqNf9#JEb^hIqB!~aia+KhEZ@(kxFn+!ALZWMD~eset3{PThlSpD_l+$6{DlNIGke4^Ou9>'
        '*-2sFK#tzpc-P{Tibq`L{%GQtXTIDe$ob7t7e+TJ1>~qO7o$W|)iRi7;gaLLDE-D@$7&eG(h{e%oN`<|wkRiHmEUq;jPnPe{+!l4C&<~I8+%SZ0asI4g+)a-'
        'iTYzdF58NVZZWP@NfHk8j*Ouq$wVks&VUo;{0X91SD8(#s4Gmo0y$Pg>4^ly7FCpE+fnIyN7+WDuc&LKcFy%h>*P;nnzd<rlIHE5)`Kca(H?qtoG9mqn0q4x'
        'uL%<_9?hvwnDawN7LX{+0dqz|5e%$#1tmpClvAE4r;ko$ApOQ1{m6Ul%OO!Qu;dWb4p-t~u3%~3H8#+Y4i<+ZN*J)<*D(?cfYE(moPX=scyb_VASpW{M5lrz'
        'BUNY^et?_=((>UEiuo!a!?J&1m2%T-lJxK;@?a(1j~+Q9<+P(z<aYEljB^SdH9=C6i3y@&WS~OtmmuSeQFK{MIj3W!XuEM)-Z0XtfeL$Cw22li2RhxU#CwmL'
        'AjLkALsD)@1tL8(s5#Xj*1_c#lV5>Y7^hI;CC2$-rg~27{S)H+7ZU}GbXHOz#$%pDJ|WI8MtWua=Hc(hkwp8b{Pm%YBFCC;u55pLNO{NOn{-rse3LHvk8d7g'
        '&>xD6M9Q6p7lopPxLDnC6s0`EZr!bQY>Zj(F(TmR?(Qs2Ky{enK!&G>bX0tNlScYaZ_<h7@l7$R^BDZ1!W_1@n9mwaMk3H&<b=88HS$pekm<1C{UR?qjkoKo'
        '$HhmY)42X{cu7xhGJ@v$%}S`8sLp{hEGa{=b!$+CNyj(wJT74_#xA9<oT+z|G*11<{TSgG;Yuxz68E*gB(mfTM}_pmLq=FUzA3iM82)miTq+O6+7-K014+(M'
        'KHnwE#Zwx^mFW`Y{OM@#E|)_)QKlsg6|vep<-(LoFZH~{pz<ZI`3F@F)~AQ`^(6zSp-eEG&v5vPlB8iBqgWJ_LHv(VUZaSTh*%p(;Q+bh1Vmv6{pJ7}7JC;_'
        '$~8&nzucG2RjDIvmnau;WwMz566O41X`)-iX;)EtVjk_1<&uZ$esn$7P!bd?0#iXr9x74^a*1*_c;lF;kra?nT__ZkOB7Fh@w3y2Z>OqajI^R0{pjx)$r&cH'
        'EGot@C|If_Y3-gV=|3>emohQ2*1{#p`8Jmu?!)|>6XcSJqN=~hH@JZma~I_ysCa}$W{;2yl#VDGNX~mP9m5H7aU}~3EK#f*ND@(_7AUBKq*hF9x~vJ3h*%z-'
        '<`j$!D+;w24I^wy`a~ZX!;)%Z;)0yNkx3;pH$_f4IeEoyQ?{i1yB#ti<>_~fvTH`(Tse0HM;_6;q;5$<Vq%k4Ra^5I9>nk*1*BZga@%!9kXXA^RC{-#oDIQB'
        '4mUCX#M62I2jWSn56wVe#D%gZ_#7z(f`%<F9f3TlRxy<2<M-O<o>B6HNF60PK!{hQ`Nxu~p&1M(L7p1G!WAMpp5V=jCpCY8MhvghvO;X#=5Jm^LC@($9u_;9'
        'WYdRQ-_bK}(N>~#VgtJq;u3~Hl_P{F1tMKSXqR<|NMe8Vf;l0E#p9#eOHQ)`<KjioVWw7hVqClkqK5Q#*D!hp9PsK5BL%3RLXk%$NZJ-0;$z}OY8V|^qZ&^!'
        '&R%vKRbn(tQb9r;$6(h$l2v1Cs34iSBhokpnHG15@GoU=3Q8K5CbBpO%IR4cPJhf4yvbM0i+diq?N3Rz#XqOjJnfPcZ6z*7H~j<T{H#DUbLkS~{E${-?D7-i'
        'f`eIzVoPfnX;w<FFbyMJG+=$480YOFW(zEC>WHX>nBRmiNe6BXBXKdgc$+Fn;$o4CPfd_%a3gRi6+w~%g)MV}oZp1@I*e2Wr5hDgE^8<&)ugiP@`-Z#v3%{%'
        'L5g7#QC_wdGwsC7RAFL8c#0)8m^hBK_|!HfCf}gTDxw^H;c8Gt>1fhVJBI^goI%p+Hae$+9F<2YXdp$SXnfD2vUk^yo~YrC5biXP4tg`WkRi(%rSF5N<TR9!'
        'UzskZpp=_F!Q#3^S!N)jS{-lVKsi68@<_JrCCW)-X~F;DuW2ZuB7W!@#`rNY8E0u7M4zOCBpOLsxdxJEuAL4%1LUHUBnbTR*>AF>Kojn_it;Ev@|P@U93(nK'
        'drpw^7l2<y-!BDZ9nBR>r(K_H&_&ElP4J`h_zk4oSC~9>M*w7<McJrs4k9jXS3*`6^SkRHDLxA666Jz&<T}bF${8db0Db8yNcy>Qohu;GmrwuA!`}}nIqsuG'
        't0$Ph%T&VQ*7m1|kzmx*L;5K`zUc@?=?^i!+tZsE-(!wyWKf5Ey|!52)S#1AO|sqHVwj3&Ke|u#LGZp;!^)|Y)L%=jM|^rnK>6`aN0&?eA<j~KdJ|`fDpKE0'
        'ob_ga)5%K5DL0Qu)gL&QqP0GHO%1EQ&nFVz5>$?SefK3N#lS=T;o&a%r-$_EdwjEy>x?<7FgXJ}MHmOna8DtYR#cdAG@B|X%*CwtX|&X$eGf%7i@+R{k}jDn'
        '-fd+#)5F6t;PvTYiBPE8CC#!_AUZ1JPifv$h|B~~K!!4UO`Wn_Y+h2&-1!H_C322G6v~*lES6umRrWSA4=N0L13o>>MC(e3D#pZx7OT@Rl0uZXRg7-5nz{tJ'
        'BsoYvr+x}@$*n<nm7D3rxFk91XQVYFHuaLtD@^N=cTR|TN%s=$&ZihxQ8DqsX;K{NLpk9!giK87DO@{p%}2G-OiM)w*HtWj4Izv@dODp5*CYq2iY|+Lh+9jp'
        'moRsaDnJUt@oJ9Um~N@VJlgY&!*vl<9X+OshOrSA1K+8ti$^RDi1YOl<B~iiTSr$94JGaOD-E3PD8<~x4yvPP^eqaJ{U``m#5huiv}RJo=qUH`j9F12HuBE&'
        'o>IhE|IRGEi;<X^T=hW*NOJ|b;8lRcgv13u0mfU#Dbo!>&Yk9$<nc%xGW6_@QI<M7^6D6IK&kgX#5miQ+{+~rP`!gBC?-a$*LGtgDkkn=&_E6zJtG?LQWPh-'
        '(+44)7}H|uij}~iZb}g40{D?&5^gKA8%IO%GV@RQNrjeRWXveRE6Z=<2<+lc(`a~gmd559_4EwmoUO#(#bJhN>S6BX)$0?>1vV+2Mph?-p}g1<bPE@+sV;s5'
        'L7dDGvf9$T^C~%8$J7T1dSP*2p%wK~PMC`yQ8@=gQ(?M1uAZjD#F7$4I$$o|k`JGP?|z`1U!?UJwE!wgIR+V0Q%{tOjZK^WLU*PcN}7nscBiv3iI=wM5OH4W'
        'kPeh(@zTfTa|v^H7DmZf_Ekeka7<k7sG}r{KIR6twSo;tf^keCs3;>D9r18AlytH4eRRA6<^0gs!HO1FX|N?{kYU_EO$W(XGJ3TtAPJ7iKfgq|s2whIYhDG('
        'P)*VYC&>9>9K4#OiZYPyVqmKZlJulF2MS0zBw;(sbvS0PyT!L<EE#jA50G(j`)J(C#HoRD{yd`-zudql%CI=F@aslLrMoBtac5EK6XpCS%)Cy|g#+gNkggi?'
        '@Ra2oAd}x1MmSr;De@Y$PDWTeLhv(`F|a2URb??J7^0y{6YsH)fQ5z=PBpFA2F@im03}xT(Iw6q2^mUwlp0Lg>La9m!kj)(A>~0Y`xEB$W5s{TFc35BqcV>|'
        'qFRJ`wyvq?Phh&J91$nXSrI&4!wDQHN=p@B?(~PaOS8~dqsXt+lvaGo5!6;uQjXxd4=T#s2f5X0C<|oLO4=)tX<Bw4Sy5<>DoR(0X1T1OES=WQZnR*%qZCW+'
        '!yqM9nDW_2RC~ajF*0C=wu%SFJYx)l+j>cI{s3@Ei+nT<V_}HQXd*OPs4WNA7@i>SX&4#41o1=DS0-f<B-R88X-qzWyCb9$LHz1dihjnB2d(uK;{4aBn#%+S'
        '4t(>Xfi!_^gA?EKP+Xt<n}@#}RKll?)M-;MmO}D(r}p7lAQ<)VjDYgfdyY_){;V<A_2E6ay<kq!W-7|Hvt$OyjEvemKe_-f<~P+jnG8}(O9TdwmSP7LprhVR'
        'e>P&t`ZK0%J-sJ(wR?Q8x)Jfo8o(nTUHl1f375-RNvib(xcCrhbU2n<N-oZ|diP*I`SW|b#TOigoc?e)N>6V#TJ$}>S;%tcpvp1BpJynH3e%0|x0f8}H$xjO'
        'j<W`{`7%63?rR2<Eh)EQ$z@$!WXK<$F}ULCy<A7YM-^qFw+lqR1LNW;(ZRNrr0A*~yyd9B91xeBS|8Ol;Y7HE{b^s7A!3Lvoc*n=ml?4diV}}rASyzJM%I2x'
        'aq;QoSf&5<CB`Lf=;fsB+HPz<`=k6)Ll~)d^_L8ngaBngqpimcVTGtCPV49s04rk=)X@k;gNO}FiMA$0I^{AdTt(<c;}KPcj)dx9|KAW|TTs#*RD`2-6_ax{'
        'gwXW*7`1*wNYdsbcQ=F4#PD7`z%duz6?HGtDL411pQ)pHr+9NJM)IjpTr`Z#!a1BYFfKk-8?&TTDUMN;;#8g(7nf>uRe*+Z$4Ivtad2o<$#{;XQrLI+WU`AD'
        'IdaBRu%=)n2r4oj?QU)uNkA12F-?wQjEv4s8b$(PlpLuT$7~{+nSgQrgOQt9w#`7;ZwV&4C`I~-&qHC4Tp^)y4PYaYN{?y<Al)DnC1(e~#hc1UQzsRm94I)P'
        's-mXRQGt1+cYt#8kLpN8gz`Z-GGW=?A&NcA1k+Ud=;7PLj|7k?Eu~jQmp@OmZTU%Y7+IxYEHAR60Y-Q9xu?ZUS$<OCT8%U(7H@yC`8zq`2!n&1VP2d&dZtso'
        '%oLr)B4qL|tWbFk2XHZ@;rh$RgQU4MPM`^cxF?A&K#5AqS$!DB7`bvZl%5j&5>J%r?v5wOXrP>NkP;RJIWf-f5e5^@=qgBBpXDsR#sM-d-U72XQc*#UF`lBX'
        '2gt=<?xS@?BqHA166tcXf%rF0kn!$|d*?Ke6o{2_2{PV1y9OKS0J(T}ge_r6Y9L{Gc6u!;Amf<i>AMax;xV{(f}B_NFfQo><Xx}JsXRP!`t+Xqx`-<g((GA>'
        '$z;`>x(?H`r{g8d`Ax=W%JFo`a^53hO!Lf_Fz01GU6tj>oH*x)4%#IgJ_To{%P#|;>1OKJWnoVeJ5zBo1AyWX6(?2%1q>(7y7;NwO(ARI#M~RB0aci8%pPx='
        '&dNDQxAuOCbNZ9H4Kh-UC(QXx=8Ho>Z463Yh%<$hnr!x}Zp}F8rL;32Fc&BVm5%9zIXl4^eSHk*QgFJ6>FT476Y?c>EGkZ>xA=02bADI}B$DPha8BaPbo&%9'
        'O3uO}i_YB4LMV(QUEQ65{vG5i4xF==xY2|_e0>Ec!6RzCgNn1!xsw?Jn%ctkVCb`^wqs5?j66-A)IL+Wlr)@~t|7GXf+;5F#tcPVv@vT|Q(HP!<tX1mIfe2V'
        'x<u+jIfcYQ!EO>GK@%rr4+cN0FgY?SUW^7)+&;Oc+$qla8C^q)Tx1$bMnh4K%L2?#TLd;JQDR;lFc*O(rvE0V9YVQ|0B%b<Oip6?i#kjkaz28lwRFrbAte>2'
        'XPj)hggHN?ojC1cRhXV}f4_P7`>~|P^+e2@=3&t-8RFsFK0OR03ia^NjWCq{P_(8zzFFG{L_IvLVQ{GACMGkzq(121A&#1Zewr7fAc=b~VwZbgR5|8$cW`01'
        '9e;AIv}~XF^pM_)Pj8BP`^PtH9ht?4hlNz9XF%N@CKfqeD0G;fVk+jE0CRpZz?5bDm28l<#1yFZAa$?fpu*zmVH@$Nhlh2<qaGe&;zp*wD<H))rsnCA<>Ff;'
        'nmq=mf`lq7n_K}oa#5LK^`0cr;sH`(K|hu8OIJ~iZanI<F}~vA8Ro6XP?chG%+YOG1<1HVa?u(<4^h^YONvV_AdMLmML}3-W7U(RHe3$hB^)tY@%W~q7#T(V'
        '8KWb`u2DtEgitYsE)gy{LqD3bsUmbtnUE9lM7Y@Rbqti(WJsd~W&vjfA+7R8@v<B*-7Uek>@k<KDnra#Ij&S0(mt2Yjw(Vq!sQMNstm`h6pDaUgnkU5P-RG9'
        'tc+plAe^JL^cftL%L+u=WfB=0Rcm><PU@HnFAkH6ag^TlONtAQ#syZ?L$!=yDZN}`yyu>r^Qst$jnNV11iAQ=xP@eT6p)FqAy)kXa!JnAF%L-2fHDRgESW-z'
        'Z$uw8NxD%EES}?Cl0?(6xsoc$N~n$~rUJ5*Q7@ZRN#+qbWJaO_GSbRVOh84F)J{{?TuzYls&r)KpQaHbT7nqRvr}yvM)4ux|3n?57}tDG6(a*0MsW1LA8A+U'
        '#edTv5*%|CCd+`hc*RU$r+iS6BW*#ked+<x_r=Vm&n-<;-Iyl+BY`DRA98z1Hm7)_ZMI5CafwwT2ce^IsV$Z_l_gMqvm0Y8=iemTODqifu!yxcD_&;cF<xk*'
        '_I)Yd%Ex>cD&k{Y!aS6;e<G&^UEutjUCPW2fZW_^MKRxyxCXNI3WK&8JFo!3p2vsKP*VHf#stKHa&gn?!cg-Ga<*j&k;QRl4UntTSLrF^PLT7m<kJV)<v<y3'
        'E<{hgpD5=yBmLT(3mQxja-pi6;w&-zmk-n_d~~I2Fq@n(ncG*BB|);$FIa<#&ld@=DYBGbA;w3%Wa)1n1QmEH%0O=f&b<TW{Mp5>#lUJRN;>|w(PgbNuW9wt'
        '(}=&TFppxf)Krxn^8wg>3QY3q5KvW>75|(n)~>0n904ECU>+4E0T~`0C}$OMGzV!+6~3cPXRB?I3?$9Apya}oGfhWH7*T$#h7xO{4$6~)GSpGX+76U+wL-@1'
        'qozq!SqlGXc%;FEUWe6t3A4>Gp^D|v81V*^#)HtUBXi&699}jUV`3Uz%oUiC!%{x%0dsL){itQFnlK$#6to-#WuowpLqt<q3V^YEbzxTO-o`c?D5u|(7&c5N'
        'Gz}$9C1isM5V@-6)~^DDdZ#ESf_DClyr>(gp*u?P;0Pg}C>L>sQ3?`Hl=CNOBN&s^jhV&>w%Wall3~MvjO>AOUN&LJRqB#KIkS;Dem{ji@S^W>U(L!+a+JxO'
        'r_RpGH9E$Hn6#~#ntXP;TB$l)M>Ix^Kow_XC`?edCK0ZW{N|?P9D%N?Ni#+I@X*TRfI0uk5b3CyGM$vV3$yBV_@<H8XNuBRW<tqDuEK<(2NO%(nj_Dh37QX>'
        '^P6;Plpm>XO+iM6)F%z5SnHy+UX>;#e`IXk33Gl%(dj>){eD!bj$Q=fhT|TsdQrzDl&6RAkRRV1(}Eu!4#(-~O<GMqzsWp2>e|R0ie*!7#yB!2eoXoBt)wjv'
        '?rN6T=VG|S$rWe({F`<0atY(;4{28Q_~!7P9^Zs5`S@lb0~)BS9ys%2k<*of6wSaHZl!Gm&o!JhFZ{qo6<1IG#Omr2$mv;!33K7;A>PyDn>6rye3K|S;}LY2'
        'evB5VDolF9QKfpqTvBdCp5-V|V3KS7j0shuT6H1Q75ct0wC4P=WpSWrZujtzi58D<V&cjHaY=LWq4Jn6a7oiInMFU!R8?tuBF~g;516?x_Aj;7Icqq{rj3d>'
        '*a<bQdyKBt%<EKfGJW9bAx5s}D{43yAKIxRJ8&+E#Zj85Zce$;m`U4DY0j~Wk*1O>^AhJ`=QFTVe(eF%FF6m!D2y?1Vw5fkH`>_Ibo4}-msD_|Gl9N0>95<E'
        'H>D{pCvzL^;_phE8Ky#q9z|(Kl8Ui&2g=!9p}l~MUd71tXfZZVjElPhCpQjV5MwT_HL!IQ#Hi;i4R&dmqhcH;6YQ4*<C54Bi_+2VThrJ|OSV?joe3>&RK1-V'
        'JHJWHOf0`kmTfVA!ys>*I2Zd@ZUs5p7(h$!qy>stVsh3N4QC!EQx_%CWXU)ce56yBe#uce!fjp0NgQ6zJQXKlGX}A!IK@Q!&?8jEDIWPpJe_jloPQ9VTN@Pj'
        'LeJ2&Y_LJyW>A_U&pO6{je)l}ot1w=z^$Dym(WHUQxB7N0OirxQ0$l!W?#~6aipG4n6shp2T#RiO`Ms|t+XdNVb;Y0cE?<MYBA)7{E?88{3g;B4ptH!qsr|!'
        ')e+^2J-Fo|WpE^jMsNLvFG>j?gOJ2$qw&*h<c-P5*>jgOShz3lAp8Y(SSm}%E@4@SbIOc>K36h{<RJuCKQcf|4KO^xk9^p~sPER6V1ge*981$Nib^}!00+j^'
        'd#8;Y6VL7#37o;6Ix)7z8I--?se>CB7iUnu4zFk+#Z_in*a>p}ICRbI*rx}`#jd8XC^0dR$l~JfQQ$%qy$*8pk!zPAXQyOD&W3-kpk#Ug1gjI}{APj|;mRS('
        ')E8$E<q7E$=KO2vn>q5f2hRB;5C-M=R&hebX7kZTDJ{*K#e4S*#Z!ejB4;U_!t{$PI7T0OO<(a(N_Cnj;a}42M}^3IRPm|0rmqZUBsX!1a{7xACN>3m8brAf'
        'DX<rNO?>#)7mxO6$Ko}JBY6)mN)seeGa?2WM)8vKsKC@PQkhMMO9dn0jt}GEH8C=v@{_oV4vf==jdc{*3xYew2p1>EA_`Eb2w4LVW7cHX<Vegc(A{NVT-^O5'
        'Roat^l0I^S7p<a<V&aIctD~fe0b?6fl%vSLUXlzmOg5#MRVU18Q;PVRE-zPC%B0+9m}230hb49sB_T6rj%p`Qq@$Im!>Mxe#72(Y9Y6C15|RO*S5?<C%Iy6m'
        'N<ZUZ*lmfYEGJPCB%#Z9S1{62=Y!=;05$mK?!o?}bEtNSL|R&PdJ(87No~_CS=*E}52pd<iL%Z>Mx}kyHYIg&M4h9iuoUXi=lhc6{CUQV2^bRx%vlF~8;!D{'
        'c+j0={yi-ZZnHaK&f=nL6@8Udlwq_n&8os?5_qy_Pm~Kx?}<7$RblDsC0>v!OvX&m@9ID~e*q?C!=+Y1GNGmZ=Hc(hnF?(Rk_(MSiqv^7Zmt_O-ReU>_M-kU'
        '_fZ=8@DR7@@l9yUk8h4{RibQ6?3rf>9aeZAZNB7`TiVfQ%%s9-zHyi@=~CQWin`A~xw^URM*Sgeu^!(Xj??3tOn-fRQ=Gt0X5x(olhM<oz1o1e_)VfwBgJ~a'
        'T&zLHZ;W{7=&!%z<;H&O*Joe-rZ@`1)ra^^k8je~@A1t<%d6p!-C;&t{n21ek*2Ifq^;>N0|NvYNT9%UF33qo?3U7-MP6LKV?dDxgqgEX4;gsz_-3NvmHb}~'
        'rCgC8KN_qlDCsI2pj|0Cn_aH-EV+caB&;B6I(LFxJQR*APOI8eD|Jyk(nq=In-A7Re0msRpi^F`p^T*7dQ(-F`G}6_iy})gp0T9-CCdc~eh3Y4HJFv*+rgC+'
        'W?2#-cyKMl3m45_5~+-Dr#4R8naq>#&8xzs>251g-<fg})5kOFFauS$S>2h5Xj!I%;{nqz36Ks&&Z{spLGZ%J-vM)RxN;t4FtmeNw-EE>8-9$2l9@uGs2h{f'
        'UxeAzV^)42MYpYMDoeO5jaF)kEJwU-v=G0mtT=v!ij_;2^_F^LhM)pcOfy=Gw9)yTVRuW0krFD}D{ClmwwUyz$?}-BBI_O~=Z9r%Y2Xf+i=P4wNX}YSmW0bV'
        '6m^)80_dcq!Ss&qGv$Q2+P<`~W2OwIdRcO%m<Ex8?g4Z0DP>PLadI?a7EE{?H4Wt$Xi2xu1LflAGZU7&YYpWHmSsxmK{*#LB?{1(%&19|#=Ej>@l@_Ghw&>$'
        'Q;mt>Vfm2=6FJ=v8Ab*>)iskUSUH9x(~f9iJ^!T9wS*BH&;tGPlkjAUY&9~I^9*ybRB4G5Dcc!d_~HkaI;suph)T~UC00e}6GizkX+EFCvB)E9p5$Psb=hpF'
        '2G93{h`po_Xr#>{+)j{XaoKUL_>l@os^a80C@0AIw~kPm<ANL@S1)h`fb$7*euz=Q%qA6OB%By&CqGcmmNVUgX*6|584+b74h7M7?!6i*biv^`L59U=r=LmC'
        'B}uHTmF!fI#LAe_eS(}l0Bj0&^a*nD0~veCya7#=bV8}#DWZ&sGKlAWfUML0k{v~JBVt~;F#&Eyi6bNERForDMm2_}uf)n2E~e=#CIyv3C&)!uO!$?vM+Zq#'
        'xkgQrPR=ITnwli(vhbnYP{SAorG8XZk6tMYMw;Qoo^*^5uW-c<jPt|MtgOa<f}H(e5~lLu%L#JUJ4b68ni}0e26_cMalAE<Ew<6E?F3n7kb_mvOyN7oFnUii'
        'Fwu$Sl$&3I4{{$wHm;(sM9W4S?*Vewb5Ca)Yz1XY1{k$Lwz`6Gw5NqrtY9QUO{+FlkO!+iUV@zeV9sOKOFuDA&#;)plAwI0Gm~?MQ5X#^KHnk7MO1Jc<g=a_'
        'mz@PmRXj-zBepuN%ruPd$TX-JvE$u{kti6&KVZ_!CC5n|@UUrjnhucDBj_)!j$yO#k>|gN!=EV6RQ6+Fk~zIY4v5RLqAiq%`19DAQPKo3mob1&L5U4AVkC;T'
        'ihakdm#%4Rz+fswL=REUp8y6-WvH8mla^S$6|OHxX$#I#5GnTJU6hQTm&3=Yhbyg9A}Ou|<@{zUq6AD0)lf!JJ2A47rms{gVajXzN_zy_cU{7qR~;R(65SjI'
        '$oUIU^%;Nj@b?2uVvRA`wonU;>My=J`Ru2Mj-Emf57X$z`1G)i9QwmUXw8prW*QYF`K+B*Q%lJhRVd=eR=V7Twa70p^-UCYbS_?s0Z0gp5sSy4OpDLdKmO?<'
        '?HC{5tRsc~@Q@CFk8dUtvf^uKFqsEPiQoZq38QB!c*x7&QOc#7Kchu8b4PAI6J3Rvz^I}eLwp||7TQ`rJ*2$!@y$dNtkO?m`bA&_SY=ykFg-;&6hs^_{bKRr'
        'P{n-0T$5DLK&WiZ+!w3Ql#daOs#+2$etJlK>EoM`W(6^*!lV|Tkv}R*hy!9jsKR8I_fVaRvf+X-2j@V!MAGHw&<+>6d|z7lL4bm_tZ%+F42*||^g}@;8cJ&M'
        '8E2#J%rQ8TG`|89ZXv(t66WHekQNbxMu$nWZE^Nbm}}-EF^G<o^$614s!Iu&sX7}5VYsWpqzi9{+Ibgd9D@_(hSgLS200{ZU6@45TFjR)7k`r3W?botFh}Nt'
        'pL(KPj9!S8oe%3`y_LyA7mlhdDaEf0`p`ha1d^Y0f?TBKI(Z>|UlJ#i(@@=)kvLg(rKunjQ4kta93W@)89f)p2GvkTrdNsV8(CR7{uae+;-WC><AAxO+(<}N'
        'qJ;`hO1mR9KL^gmrNj~ObP>^T5=k5_rxctRe)6Z>iF5H%h8s()Uct!(E9Q!-I7gLWr1>#?#zmfuu8l3H6Xz;2PnBTQt`n$qFvFdSGm##^=sa*PUL`GaTI@Pb'
        '2Z;vzVc=XcYb2Ox>~Y{+T(0I0I^KaZ-RxiSWkjyA(31H_VoZ!zAO=o3$*sve^SPPKD1JA8W#0CIS~z(S=>|!I`}sFzc~fqAm#FBSrN&S~Qbn|o65nm{pBN_#'
        'QAse1ub&s+f<dd9Aq;t~5euVrFf)!CJ?&=w3t<fDrZCo%r(0lBsY5LCfEgCI9fO4~k_t>p;Yx>#HDJcY6=d35_8Ls0Wr1N&2h7EVBBL?<{Q+~fyW<EbR)4~r'
        '-=t9<PL>9f?#H8zcy|~QtK-gCL)`ZR<`SJ4q!(Xxn9QFO<<npiE+dY4!d$%z>hHrP%>@Y)qL^{2Nz;!>-Qkkv;z7VqhE{dJoR(!)15Hopdqw_l{+qOQpaF@h'
        'v_#A@&W;9i#1o6xVLFDbmZT~z6$PU|n+DU308LS)$sC-~N&JL4E$c^c-O)nq4im@yQ%5-|Ht76&C|Zwf`~&6U*Jc_3QDUjUWa>bwvb6`y<*e`!SBKJRF#X`S'
        't9z4<rxdM6O=<lYZCBkT&G{kho!qfjZZPTb11G4AZsIO3o~@jEMK-5;1Q9fozZ6uMZj>H~<9oo&v%pdr4X<>VF>xI=9cJKR(xo{LOgTYRm}F;q^BPP~;1FID'
        'MT2?iGEQqd8eaJm<_v^_uhDc)LD^_Wk+J*kTa#f0pP{T8%0l1NUe&Eh;kq18P8FuO&azGXCCvHZ;HEk{kl#_F?qVU(R(H(jh%-#NrQ{FR6Xqf>I^37BMHHBh'
        'ijUEK;0_bcNOLW#FvodGX8{E!9TMa(>B5vB!Njafn9~OH{*XygVY*RALNTwC(``K}XmC&AlBTm|bSw>7J%N}z%kX7&YjR#vt**lK+)}ORFnwfVmM%@YCq@cU'
        '4w&<g9YiO&-A|a)2a-=fql|w%{QaPlxV<9$L`7gJA+D)HCOSPm6c_68O{PgazB&A;$2TE7KfamqTxbD)w6<Gn;h>gMo))-mmSQg$v|X-uiuvW(TA)Dja@6SZ'
        'H`n^iBKNcYYz#Abc!nSK^d2n%pWfpHplbSrxYWVHDs}Lw2E@gS65~aD#d<<q0_(DGn1<zO+u0Xmp7Km4UTeRH9**hZ8F`MU_ZW@w^d8%v87C^nkSR<|NyX^t'
        '_$RKQj?vRduz3w*pm)C*jFEPVau=?`3bGfI)0HkW2KwP4+2F@F+5b$iQq@%sWe9*>RafRJLU1~8&NfERfkNa<lwnC)g%51d6XxQqc=q$)kI1iG97U2HgVS>$'
        'X}5H+e|kut6epLjDo)0cio)vRWUOKu1t#}h8JIy&kAoBE>;MouquNfzDXt@|_j=-75?2u$KhYGPF)H<z5q8kr6s=_lJywJYlfJzj_M-xm6f^l^b!UbKp99*M'
        'rnS|Lc7T^SXA_Os*_cOqz+AFAbk*z(=@~E=JD$>4SlQ&a`%;YTDb=jy5NEq(85<?=ip~bkeB`X@Y^7qL1+VICA%Q<qO^PfDoyFLz4$={~_LnRd+qaEjW&Q-Y'
        'xLqVZA$ix~z_weWu`n7<6XxjM%lJ11rZ|W6S$3){GeeldU_stappi0#j;g|pW4gKE(_~49MlpSzCd)wSah2Ckn5*%NM~f{*HhM|?Rhn*;=v0_=z7tF7gt=%X'
        'B@PU&)nF1k>+mm?6DTmZq|+Tt*_naZSs2p}6__-m%ZzYWr0Ge3IfpGZVBT!sPKgvW)bwK=z~v{2n-~)8mAIVlfr0e!G9jPhPcEK2y>!GK>C~Rj-;XJAG-@s)'
        'Zn<3MK>Kh68(j%I{NMQ*vt*b+*=gD5Rx>rhCZe^vm`RK0PIQ*S+d3NW_qm3iqI$xeeIzsbV#M~*J{2w~Fc-gqT4-v?4wN%USTBO^1etDbV2!0~AX9H+1myv8'
        'fq{)fQ$7tN1GhLRPK;qTx8-;m%!UKwyiEwq)&?77v;;1T+YWQG6b)o4uzH&=NxZ;9ue$+qbpttoO7|*CTm!md9Vi#4f~svAfNLlTfjX?m17)B6hDKvC(Juw1'
        'Yn2oZ1z2>Qn)L%dW|zIJqQnVIC90w%W=7!t)YnB^7&&z28z^UiU<5YWuW0JZv@Pm@G<Bsum7xD6$~uD_L+71SK)TWJCd(#pa!M>eCyfolSRw`EC;^CB#Yn)+'
        '(U?!c$f(sqoKg{_qlI3@bks0H-HtUj72_c9K!!drE+FZ4Lu1!FNJra*k>sMm_Y$i0M~NAi&_KC(>?C(+&8MMcs1ef%G?c9~gp*mz3QB4_#n(|cC1Z9e(Nraw'
        'nYK*ji2^c}qx}8^IWHQa_!W|p<b~$034VBx;&W?953}7c|N4nC&L~N})4xbLdK|%O+RCf4EMw-p%PLBj#`sqaB~v7+zSl(Q7<Yg{f1*tDLpqq_ni3CM$ar!d'
        '$!~3~X}i)@PTxUVR!|bFZuE81P|_18B+7sX%K76#@)I9I6(*M&<@Y*F+M>e6JYdd}W|T8``U!J-Hb`TX;w9*}^Lv$(utFwRK++Wpl~h5}qS7%pPTQ7n{KQUa'
        '8c1$6f>x@=LbH(H+ck})qZ9o*FIoO}>-8h$in0T8a?ASB0plOfem}k>rrM~%K8lxJSW=#(-5wr_)6^c{3~dmuA0AS0@c1U30UzH?WKF~}6?xFvAum>V{@@gH'
        '2DnAM;iSzr68ZDZN>g>RE%E$|_u@?V^pHuGk8e_N@c3pPsnCaqkqSHU{Z5o=F~Z#^aiSh5+mfv6qebx@<w#X^lFS|(eeqPqBB6f!`shp2t&bXh{UNQ%9^b^M'
        'eSDMjwOHOoM=5^3+=99+#gG|IiU-Qp`z==`My)$>&K7UVM}Qvg&e92q;SC=uLv@&L<gxUJ*tL&u!u7yDQ&pB4Oa`m#FsYdpSNAT=k*O+7vQ$9U=8o|E0dlc;'
        'F+VG1#Wc29Qo)HNR?v4IR;_z_=*Qqkr*BI#i;i;p1LJIbFl~{UKpMu#qoxW{4)G&4uVBn0km%}(adESlpW=>0R4;3}EVE2#W~#~2kJ*n&-;~%%oq?swru1Vf'
        'J+ypHT}e~H>DN$-JrA!-l_XKJN@PxvB*a+p`i?}Dp!AE$%K<_YMsz-}Sw%)_R8^9m=DkhsbWK}5Cq6lSMUs^n!!4_l%#DCvP$fx-EEAT~FfuiqgHDqq0kkoB'
        '{=~T0yMeTGBr)q3m21Z|?E~QA5yNTgY^)o;!f@f9yNWN2fI!ra9OzshuDTQ8yfp}q@mWrQv)@A9nOO8i6C$7L!}#wz!eQzbW}}o+<I+u&4trw?&;fB#8`9X~'
        'KQs*_*K%Q;+yOEy!Hc6R_yn1j;6<QuUDZL##Z1?DMT!nSt(;_4!H5)Tl6zuYY`}_ZCJu%e3L=*LBLSuHgD83=P@3v|Ksb8R(pEp?WiP+B(Z)PhxHF00y!d>h'
        'Z(S1y1Y*T((sL_0`rM9DdGm`H5%di0w7XxX8HoTXkrNY|_ZG!-;b^%o+oadFu*V4+!dMG<c73UpaZIDHY`O#G;t@JdSC>zi3z9Y(*ToZNS-if{Wx;7Mu_DCM'
        'swd36coDLj8`G%<%o*jF)(G`=pqzmqOL?Q7D9dC+k1+bk(zd<~7Nvm~Ei{}C(vQw{mn;_`osex-Wr+<j5>y&UlA~h#HVvelFdr&tPLT6wb%Ybd7(YR_2_$)z'
        '%1Z;}Zy(W!y@fICm&w<&q%s{Wb5yl89f5gOj93uxWL0e?E+)!#iE&n|F?*|}sz9WOgX+_&C@XOS3a~CQPA(M3d1>&FSBRWAu){jzar07|B^D`7kL2_@5H8y)'
        'Q}#`~RS_alG1)yqhe+ZW+e3p$93khRLL~o0<=S0SJIDD*#or;0e))OKwFlz#TB7Biyc_6OGlwsoA4zj@o)3WW=CO`8#CL!YJo%kj!^d#kP>R>^F?*gQn~F~?'
        'vP5a0f{#x5a_OA-;)IX6Q8Bs$-&9J{p$C(Xpv%RYI3Y62JRx`Ag`LUgfojG3Nz-Xw%eA8&G^LJ~5&ncX{Z5Jy0(0Q+@aT{)j%iXfw8z6mR>aq#1v`pa?&vy0'
        'w&9o1fI7FyzK3tlfTF0}7M-58t-&5p&@qw#&fkG<mXO0ODpf%zKMf|Bw*PuKTw|x8gX+SJp%dNo8r=by2Bx8NbjffGy=|j<dp-&hHMdPeC*H@W5|2|(mju~h'
        ')R*1SiPq*^n~LsmiL<7fa9l){vI>tult*Vo;Qbat8-p>$;!)r=*cACU&wf8vG)iHq6c&|iG+JA{)rPsMKJ;UR!qY=$YCXPLMz@iNhqU#3d~@(N5=m9a5=%Td'
        'kcw)7yocDQX^Du_-a}3g9Q(fTFFeirBChW7H_PG#F|^>}VRhyC%{=;zJUnE-KfX!wS-cf@;#}-&F5OhpiL)*FrV4=|X*eBil&A!gzfC`v1xjJ~RKGrazSZja'
        'r-uyKdVG_e|M(`^XGUVHII)7{BV6)avKSG)EtfnOvz<w{v_3d+E~a@G9b&A5sP{5(g*h&C>rU#AO_?Sq4-ez8=^q{jIQATIn%ZIs`6Io2gXtKh*u(}qVJ;qs'
        '>>~oyI?O;x7tJ$)Ip;G+8Y7o+Lg2czC8b;G)~)ZrAVz(Adgv3*OV`E8d?t5fm~Y$DF-sB8PF33~UIvN#6X#-`7fQOyDbBeJftHdm6XSuiEOxCUf)R-F!4{m6'
        '471+p;-vpBWf~exH~Q}$Ip(`KnWl(mtiu#PgWg1{I5UlVx=Sj|#Qf#fn+7u$3Qk%*VJ=PxvE@OEbhlD<#!@i;O+9QKEqLpZWWK{3r@wPu)mkyIKM*=}m{5Ci'
        ')HbL1J!PbbPNkhSnh4nFiKR$Wt}(gRYYiGqN7)})JEk(E)rN0$Qa$p_!0b!ziCF`3L1-{@gYOaB33E+)qF$+KFsT#ku)Gyv5(ASz=T%|KF*B;sb(Etcw^%QC'
        'l%1q+AL&Q>qqOCyNRf6)^#r->uK?YHc`o-0#U+O&GHj6>NGAEhZPGyck)dMNiUN{>;SqY^0djV#<fl>sqhgf%qQNV>W9)+MGpKru2dwUg3X<dp#W6p#c6!Xr'
        'W+*jnA~KrELMNR4aZ1s}n9MZGn};iQvNLpD$M_RhXf{!~!^OyMvLlP1HeP3J43!UAc1LM`woymXIc?KNlcvewN3H0#C0{<$jeNFI6NQ2SPE)E=%&Eg1Bx<MO'
        'qn1r1*iU@ZngqaTRIcLV?#?L4z*lB3LN=UiyA$7xf$$d>$$@YBExr!+s6X*d!l#PBGwkcYH<{U)<`4`Tp$+^JP{0FZnxq0xobZqMRhRf?5piep3pIE!Myksy'
        'Jh8DDBc#G}<a^5{zBXZ?{}Y7J174V1g(j{EM$3V3awE8N$rZPfN8g+Y!{|vIRPjab>RN-Qo<WQm`D9L0PmDd{h?;sjV)0|lrh+d}^B1b3o`iHiZcKkr@Nt<y'
        'tG?r-f66D4v8BdwZphY&coCRV@wqS<QJVb5EY;MSB0q5|;l+)E?}kr2Q97{(MLp~2_~S0|%@9O&9R=41ya_sE6y*1(6W;XR$nMgds*?JfVx3eziI>Za&;f7y'
        'EMtgjrXo>+=i$TouADBMnxuogCcZM7{X}j1HBwAC;~KuBu)|&Ao8CLpx+07N-}H>J%mf{i7@T2l_tnM#RZ*7{-|TV2)`;ZWZ>LKmupC9|D!x#dyjE3wgybo*'
        'R@9RbM|AR1)U%D0E;CpTd}YE1^Ou2b3O*tcj^@=QeC9S3jbIlon>G2-D0rkZmE(nOHEBd7@A^r0Y4p-p@G;v+tTk=>wUN#xz<<}z#z^MQ+|C2v^gTJ{NvkOM'
        'Y9GmLF*nAn<2>UNvq=ourffeV|ADS2%IP8pE*Xrjsb`>imFSZKPvp%>plv@ImlDI(#8)}xNvEjr$YV$O#s|FLo-PdG71jO6v)>OE`EiJm{ii|Knh)zZ8cz?Q'
        'hd;hayz%i(_>PZnCe-igVH})K`R8Rc9A7MHnx>PWq(VI}KAeCNBQwCZ6@5>u=R@C>oX@|xdOqTCK0Rbc*5jKLdp^F&IQhpn1Ef!)s0Yr)DPU-Y*zG6I#h6Y>'
        'Y^~x?oYRHeN0(js{9U}MWoEWWY*<FucP}^3r#(GnNY>+<qTA1J21xR9ny4@tlOWb_QDFAYXmDzX6qL-Aue9_zP|oQj_^FOIIdoW9^e5BDn-&5p4h*EHhjjLR'
        'eAABsHNC4kE8mBvP+rklLSUnbtfI1==8z!JKvK5L#Oo7eo9$RywB-?Wke8QSbfjfg(YGFLee=^pN6XC?wSCEiE9Plla$IssjSi?qg~;xS-YMGJ33iD$eaUe)'
        '$NRXS^9gY=WgSKTkdsSU-Qshkye>toA+d|K9mx=Sx<P3ha-@|iYb%;cW5^LSQ4kX5BJiXlB+Nzj{y>;#W0rz$k;j2>PAt(GPXq}cEx5iW{_=>&+y%&u(qUm}'
        '@R)d2qbfjpLNa?#)6r4jmAlt;bcDC)aj(E*Zo88YaKM{0FEEUYe6c$^(zf)mDi}L+i|kIrT!^qIy1M3-2=|=mW~Vl$W0uB&ZchA(CsM0(DmscU$TlhHnAhI9'
        'HWcBxlRI+43$s_-MhmMG-|P`4BpWzK>g@B4>@xW=1zn>4rph-_R1;$kv7YGq9Ci@oVjZdI0-b<I+0rUILRsQJr@QPLIVt*9DY6qYmH|8^4s3ol)9HLpxkd_p'
        'Br<*=0wh0YjNBc=jK#z*vxg1Ahu+<C#Pr$xXYN&Onb=sZG0v_*g40;|JtNdJy9RVc&!ZJI@w3@AfTk=Ptqx6`%udV}s9|)knHYI(Q~(rw0D|ljBZMZsjDz<h'
        '4e4f!w888_Zx3{FcHRoTar238c0g+tM{;~F(9H-6wD{IfbkpC9#7>Bd9q6VnCT<NS!cBumb4Oa>9`O8ZRr@h$peXn%Qw;MMq$b;BE@Tu9J1ox=-|YB^6o}ty'
        '_!tpSRh@>91SWMsiuC+wvzj&OIjHi4&F<2xG<<|ytf6ZRHK4xrj!qEu(HD)9gEsHl5h9??m8P2{!mG<&)6GD7W0Voy(Ya9;tO!p$8@Uq25V(XlA!uo|0nyM^'
        '!lcx-D(DIWoH_);8#)4kID>v%(5vTGnC&FSk|I0eSMr)a&`rgpjrdg@L22MkUL?cH#ZscUMZxEpchXepRnakqD69A!Exwvp@eQVMEGNF-ilH)FM9w2-i#WPg'
        'uHGlqQDyH{>a~1xMG+sp0*MT3@Q7c@Y3nq2ln5~NOoJyk4ApU}_-L+IA$HxxC-)4dZfXj=N?aj_#<U*@pk;zLrerbk^e#Sn1o}R@^WQcfO_dXEpbmU9z)>5J'
        '=z@F)m?}4PzT`I<QI#PSj7_}|P7ec#Kw3U35Q!}?*-(Q>6CWq;Wu&3l+>)tMt_3?l6QO(#dZM-y;<RR_#jl)LC&C#;@?6x#X)<J3EA_#e3^_!cT<|JDIHA;r'
        'XaHf#h?9H*{OvP17xaIxqQC?~roTrG>!_YpboA)GNe9=v2#Gz&lYWVC!jL#zv(xZ-reNf(3Xs$n=`95x)rmBC)&y8ELJmUX4PTLcO+De?pZ$IS$c;IDas!Ax'
        'OOxTWmNe#vXE3&(-ovqZdXLdnPwx>1eR?l+=7kX{6aS#j`K-!_Q>p?T^qwUbMD%pj$B2109q@zz<+@~`&iHd>_CA^0r9Z>5d3rBVfB*0d!};kw2E2EMdMNN1'
        'SkOZ|;MF-5MC^1_#ei-$ROx*q8rI-x&m2qUwiA@RK6G9koA~f7(U<Sx8TsF*_dGQ(*=xdc^uWs{YUl!?)1b+&(Q!R7>Ee!#>5d<$nu%61z0N8|G=liN@+%{('
        'i-%`0AfDcn(*%-_BD>b*^p>ry$*vXZV{+Hf(P%wTBzT~k<JTh+L09I1ZZ^ZkOc1#jx$;Y_Zjq0J2d-`|&n|g*<|uHf&1vZ5=#DLFva5r2-jk-8G+1YxqlPXI'
        'u4cYumuEATCfCKE=w>5a_79UbaN?_5%SvUJIIqdBjq&ZwLA#@)VJ%j@hAvVK6V!dj<aP%QK+()JIGU|0nn|XVux`=NVW!eHNI}<#FVZPzc%yZi<<|PBWz3rF'
        '=u=D0oq~>u?R-m3Gl@&#18cHlQY4LeRCJ!3HF`xe<*K6hU%X@&S0lBJTId@(ND(kE87fy7D~>kTgKwe1qp^D(<F{_`68sLi!!_X%my%!SHF#k(@1>Xc9Ug%x'
        '_;{M|Mp&^Hf5Mw>RK`!2s-R<JH(bTh#X8QD$r@d0nMHHLOLH)Rjzhhv@I(rYP?vJ9U}(CLwY|f0=XCZH-Yg-ypEAPbfaex(wG)gj8bG{NF?#C>a5A>&uTjW4'
        'bhv20894jLk)7H{ePtxl*Csy~X8*^J-aT|AZ}YElH0>|&{An9F{Tdn)h-F(xTa!7wT`>l*Dd`6%N<MuW`d~mwjAP>F{9D42E_I#xhO^Ey7>qnWopQq5Bcw7z'
        'kZMjh+TYHei+r_@gK??AlbtSC@Tk<k!()<?oX09WPwyQ<`*TnIO7{zrA}6*s`z)h_Qa-RvvA#NHyNN_kaFfZ~M^`J^n0IjEzRR^2>5-J_ERkmKUyjufRoNxj'
        '6s7%LcC%MTI-rJ2c(d-xG53+{&#4FlO#_l9JvUClrb$n{W;y9{j4D6}i9wu)JHSGlhDKq?Xc!-7{}@6At<n_fVGqC+xk=B{q&z28dYIF3SS>f{l|GyxuS&1s'
        '#M5?50moj?xRnYxx-%47INia?8*N0=2UTP~JMk$QyaP7)MU(6pD4Gds-*;XiHs!}i_dC9Jb}qm0O#sE-{ERDK0Z4Ev!3$FWG73U`Lrr>x&f8UN{5!ycu^`u)'
        'oX0KpxgF3r21Zo;F26Ers~X%L1s^SVGhJ2h@}uSDsGic`IcB&8RelUhW#)+r&y8q8(%^Y0?2H$=!7I#)Ws(Bfi9Cn9m|O>eD4g&X3>n5;N+-U_^DmJ2;k9Z2'
        'GtmULx&n|HO#yD+0dPh^J3We!?*IuHP${Ybq#vGRQoRC@ED#0JJ<#WKD%>e_P0W><UU&IrE^vAZDDXxuZVY?5!;51U5_4Yf@MthiAW(rvbvCg#4W47F8x!ge'
        'cvG~i(B#DpTH+0#T(s=l4tv#Mr%d?581T|BeAA*M9TymBp#X%OE#CDB&`$vAJ4-FS0+4o^-K+9*jB}IYMUkJJn~u6{O@6s$DtE-vJ@EY&LdII}zj^k%L7m}s'
        'qOOC1HwQ%I5UY@e)n|27Bk0e{XvwcXOSt|I&#-fz-eau#Xmukdo>&BNP4O@o5k5hmTW*S85!;Mzguv3`*U%tJuKM%uwb`+u6hVK+CVzS_;ru^5!`69vkAdoR'
        '>D2I1zDA+JiEp+&m=e`#EOG}}DS?$UjCqPd5arpmNyG)S3IhNC;aSB0e|ScZuc!BzrA`f`0&t{xn1`qckW?=TYfXTaV|ol1yW^8fjR6IoZBD0_8Q&Na6P&7O'
        'L;xP1(cbGf@6Cz0#CYgXRD5i6=0%(Woc*&-l30}=IRr+AX!z)DTiD=td=N6k+!0Go&MY@q<~JCrBwti~beq$kRfcF1DAw>%rd(jZD)Ou1G33#CUBSn^Bl&YG'
        'KDqK4A+O;Zd}5|uocNY3NTkQ36GKGqq&fdek61=nD*~*vh$Uu!0-Rl<&VYoNG=OCc$aJazsiEqOjX444HCq)K7OWu*ovtpI1ZRL$06V63+yIKf+TcDWnvIH`'
        'Ia{-h3Pie3DI#QMIz!J?gr3&1NfjX_R1EFXL`bsAQ#+yn3}p<ga*B%9kxiv9>H%<ClfJ{A0Nn|2vRLWkkw?-^oRv8cz;T|aO~3Cz`ocO|X=?Byb2VdD;W0|y'
        '4Mzodvs+GC2#0|JZzNMGa=61Q#Hl(&B?TTc0}6!X0dER|ltJGm_anQW_R<pus^#gsb>N%zjGpCySMXtY(%4oL->9I9#0nLBaE2PaIuv~L!w+I6Y53^H6S}|f'
        '%|`cV2kYAja4}i?sNwE~$zifHejv<4|5zd#&^E;6E3>1P#|$7x-em4|PR$kb%SaLSytI0xf{nfzunH+knk~#Q?g>{DEsLfcA2Cmg&%|^?`KRJ=0;mub#a<KZ'
        'Zytpx_Er!R6JiSDm@P~KrUe=kot$Pr&5hAN8oCTin)ByC*JoFgfzeF&yMx1m3#5`2aA6Ejgn2u_O{O)};V6EV2F}qigf^xFT$$8@ttlp>sQ7?4M_w{~+n7Y-'
        '(Wki?7ag-O9jc0u3ZC39@lEfIc$Ih-C&I;*VFGQ+8bVmZzIsi3_+aEK74hY<=exU$58BLU^rydr%QPWLbS~;5TZYxouI8}7RrwLC!gtW*HwdQebwxQL3%i(;'
        'ijJONbm=|iH^CF@Jm-`YczAcrsng(b$;nN9!kfG%hE`G574hlkTKR(cCMSB*WH*?lbhWsn%S3`(Vz9wL7bXO3bvdyV+0{fho2tl;_Htap8aV1(=w)}w?zhhp'
        'j)$1~C%E5kS!T9UNZQ3|6O(be9Wt%e7^9(qqaA9=)Q%kBW?yo6B}5bNvZHo9gw_T;H&s+JDN(*kQ>DlG(R)#)N71!>7EOBck2}QRbO4;N(<M1VVP$gW;wgKm'
        '0nKZ&BT|)u++TOujm#WJ>P>bTKAZfh6Wa8-I5-$9qREc4oqjHw?1)n(2An9egLg+`G6fq$$U9B65*_m9=)nk5QDdS=jt0-Tp?7dp_sQLqFK`n&IK<o<n&3uK'
        'i=D3sjvy5sCKbVrmdG>^yMY^{#~Yog?%?F^apGiqu_NfEI2AEx_<uz_={vZH2P3z#COO!Di2)G`wvo{);-j6|rWYBDDdJN_N2zj`Kd7M_$-H!l?zftf=xIwQ'
        'It3j`r!jWpdiJ})9q~H{?LWz8qnY)R7ZjiS;Tbb8p5Du}4u5z?v$&`CBJ~Cj&uH}I8NDqgjGMbFRl=B%6haLU8D?ve&OMBmW7fpn-jeJb-M_nvkJix-&l2++'
        'AD%Hk;px3VX6)hF;8!LZ-6;4RROFCOd~=Mt!PTWb`3)b96UeqP+?YVT&o`Gw&Po+vpxh!o2q`|k=gE#eJR?Fiyy`nZ@eCm&=dJ<_`06RE0AansGCu&$VRjV8'
        '$==D7DTmoDqq3gflA4f6ct1SzBX6NTD}!NKx+Xw!g0#I+1z0n#dQ$~h2Hh?EU4XN7nnr8y6W^Rhpm|`x^^#9Ix16Xn`ovvVWhCxg(4WzeWpvO}@p;I|L6skQ'
        '1iG<k_^<(BF=+A|?e6d#Pkf7kT9~#LPk^%%AtwFEp(N&!#aYo{aEEjWaLFn%@Ro`h1tBAC2RT?dVyJN~G5=kHv!4gi4c@x~kr)-lrHYCc3Uxg<)m?;T^Z^dc'
        'ZyN~blt*F4M3grQ6By?0!Vn|eJp~}=IbCct5e}X<gU%EYra^OystAct5meArbkynkrb>`@6(T83f?}tR;SyfK_y0F{F1eN@w;7%r@Fr?xTf#xSAKHP2h8Iw1'
        'cV8H7x2lBdhpd73Zhp+na}OgK1=PTjYalg}8TaI$jEo=|<j)ErBdPU3%r<ZUMXSu+;pvY$ZH{YBcvc8qMam_5pI{<)U50r2i}WYw9Mi$41g%=D;o!^KS0cFh'
        'a$qkj2R;K3>zrJ9(QDF97X~1`e~HgH`cpoD!b#SBk7$(m;hlH@!;yIroe5f@k!w7O15n*n?IorFmxC$IOdI*G!3vER+)gJz>(Oy4Bo8lA_+-C@pGRIQU2k=t'
        'pb=%WFEvp$FMcvbuGKnd+9h$oYg1vUvsON&Djjx>CabXZ8(^3ibgYKLV3<X=re2t)<gSs>VO}a(ubNH?kGtiN6hmEJK%-b0K3S9VR+J$wL!31+=go3aN!=CY'
        '%@bj=K0taT+@b@a_0Tx^&(LcqK<j40_Sa=CI00HKI#5cMr;AXF8DSV!gcb#SYncoaMQG+?QF6FR_LD+1jsOYlw0WO#^cK?1&m_gzL#QW>Aw~~jQlh_ks?bae'
        'GOBoZ4<E_#V!~DzALnB7^qvNl6ppj_Q-j9Zhkc9cg#(^>EpWUL_X_kew?(B@4;pDL=D;JVs>rMIW~l5P5B25m_{2SxPn)xJ2OmsO1qz8%f7WA(>STNBBfA%J'
        '3P*i~Gz8AhPkd%(!?J@AgPa66>oAK=DXU0z^hZt=xlt}YqR&c#?BJu_0am<+PsSzEp&k7ZMd(zgJNhFHq4etMuTZruvUI|G)n9>pe=;R1kDRPmS>egoHf74u'
        'YrV>(<ij35B2|HtcLyKEr~w5y`Xi7)o&SZ;>WGM19!~`t5Nxh_c={_Wlkn_%03*DES@utP3-YKI1Xa9LCOQC{+UT-QIv*hQsPaSE14uBT^w>NF($fd>Z%=_F'
        '$R-}sQ6P(CQ^r8WXC{5bH<P9J#Ag%{;LU}khqjN|wt_9N9FWcBX|P5T>Uz2WS}jGgXH#_%itQV8-@R)P(zwv-r9oqp6xK=D^gI=Y2KRZtRA_!N&%p;HFXg~!'
        'WkK0-XsbXQT|*nl!3crF=qXYDj*_)`5M>?2KuDev;f<rMhNnc*PvMWblsL?jPSO&>Q;Wq2*+A>;9z^BI>GX9zAim0Ia}i%;Uyb~TQ<@L9%+67=X<x$+kWA;w'
        'IFa9tt08U2kz}|Vm#FmI$T&xYQ%5E}^+47Ljaru9<wfeYV-FQ@^2OeiJ)jrs4GcY59_P<>>+D2r!RE<I?%Q#C)Vq-pyxNTmUGpT%3C}tMoW{dz<G>s0=FWV;'
        'Tb%)FO(1#ZEUo6n-I0ZEgpH1%rSfG7c9o5c=+$l<=~a}cdjRPs-ermK0BZCqB}ad?X`y2rC%&>;t@Mu~6`4aG0}npdl6@UPt+J5?$lZLI=HQW0?ZQhC<W5(A'
        '8oQDW*wY`et10&0rN7l?ZH=^A#h0wj+LcHzjM~?uIf`vV_cT<s<@82I=&Hhy;=m(xRWR5ccpADA&)U%*eH!S<>1mJS5sE)9boO+Cz84zpU*XkAo?Zi`vJ2V+'
        'U`l&?aJ5I|N>=LPEH1E*vVgnV)6*;2_Z)Z-RER;IJ$QPsI#Y8dXC?5M%ea(h;lVO2`_>81I4aQ5(3n~_BUyx+JtEa6r@_^pmS)om+k;2cO7@>?a#}UeVx(19'
        'e=t-)80O7RB9AF1PkjMiTAuN)z5*Q$hNFY8kmM>>ve=0My5Cz+fWo8`U$=)?lp2cle^(!+fAC#<-=6jsYRX@6M+b$wZ09GsP*?9&G!#61WS0#3nH>0xy*g<X'
        'CJXri&)Ta~rVHFSnbL)r)(}I~?3(-9LR%rM9B*%^FeJ)rnI1sWs@PJT`H3MXn;+(rgO9*5nQ;d``(mKwiW5H3n*vMAGG78@l{bWiYK=}1lQW?fzolxcblG&o'
        '{D(_T7B9mDPTOOxW6WX$XN+a@qjWrj@~Y7IYw^dJQDhd;<ulp0gFhw@Tgi<aCiA=S(JSdTCkMfN6eVU{QL$A-AIZ{A66$!+8H)DkO6zOvM?zZSYICM7tEKhT'
        '#80K?@d406fQ|x#!hxq@P*#uwURu2|nZDtKXEDGtCG+0H7aG*AAv^f!QU}plbMcYy+ZwOth7aCks9TEG3s~|Q+Ooi1d+E<QGQ^|%2rfW+0EJ#%fVdoVE${$R'
        'S1D`L1+ZCPh5Cx})S!V+#;>U7sX^l&5S0v-zj=e0NomG`haiyF@J5N8z)w7`bB^8|GSR)OMFQ6H!k=19>ugIhr93stav*P@Kh<d70BOIO;Hn1_6K^u(9FXKS'
        '!+daoG?PP?J9w~V5yGgp1lkn%b6Ps@Un04N;>RCEWP&kR932Y@4uAt=wQg5dCaV*q`Kx69Cb|E@Xdbl^s-O<`#At=GpRj5BAmQGmTIK|4o+p>1e*&qTSu9LD'
        '?IPX6$8_dv#uy?M+0$fK%Ai?XkaVAxb;<_`i7^Qa9!T<=@mMdA=25d!Z^r6^OtgTjtz00DFtVi*atwh#T<qslAeEDE^F(Q<9o<elj?6J(jgTYrA$zj7?!c^%'
        '73s~_e2~W#7iCiJ&3dWQg5(@G&gp}sVjzl1a)30l09ksacbe>1;y{~6t#Hn1YRp}g^nrtM>4In#f)xWZsfRK0%4fbXS{#sXrcphNk)vE1&mI`f3+GrvKb}*M'
        'ufHhsyVKOOpBSqZYOml(>sDgw%dFFq+88}ODr@PWwa^{oQDzs?iP3yJk;ZMxP;pFFGca(N3vv6Y$6+3o!ht+5J(>ked`H+3+f$LRvQbaQ#S^0uYFgf_@T<X~'
        'N-yw9d1qiFFnRyfUMPLJC!-ViZd^HO&pla&Lvte|F@85L3~ixaSf;u?uPRU+vAYM1RLes}TjK}2V$t?%)h6;mG%;It@zDZ&BU7sQjV!^Txsl0S-Hr=Uo2Snc'
        'UtBx|IBaV>0UA3R?n*HjPkf6_OG$U5xOvi)*y@NQo9XLFo+WN%@kojHb%YJ=%h>B^`r+!2-rsy%p8mx4pu6#<zh=+50{vG*aRAEiANC*z%3?FM^%xJA%>|h7'
        'EPa_44EnM{L@Uro^i-e$L4}DDso(SmH*C-<i@W~dxT3j`3ojqGpaV~1^9fSBzW$t^7t2EAs|fF5Bcoc7!vjx!H2jtgBRc5npa(~u9=Za*G*q7sy4(&U&_hR9'
        'p5%iQoi)li)oxfF^xrjyn?;KS>AU2>qgZfI;qNF9%X-k}!I_<OIU;1>tS*IIEK#|uy&Mh$@Wf{i$0CjT#7w!XuY{>lvU%dOyPJG?V#vY>*2m;X$VLssHl&HD'
        'qd?5+E?>Q)z(OetIWmp{$;E<J%L7O*7HaSm7-_iF@})o<7YL-K(vs*zXq`ivN(s&jp)pcu$fd5vP@#3;ajRMho(@UI5@iifha_W(X_rrk*?PE#;dklKdbngl'
        'lyO%feH|WZ4cw<_hI2mRaC-PUhUTDa&0W3XZfM|#pzIBNK6t*n3y`KYg`}~&4z*s8F6NF71MN0P?G8XTD?&(@1}z9$gEsiJZ_g>8^dPsd`T%LS(Ww8r59GMK'
        'lKT|IVv@!0TWY)rq>-c@wUUNrR_0gf6GTTGYKw*;YZN~X^1FPrT(d3LsfT<__`=0E47M*JnUtJikc2FDYPFVjBI7qvNy9mwNp>QOODi?JKgxMnB{V`0<zzb#'
        'iY-}X@eaqT5sUQ+Du+UX+d)|1n(lZEcZ8YZD&<|cKMah^u)(+pBlRsqRzL?KB!09;bN*-|pIb(y3t=`Eaf48>6bGRi#PmDz(8Eh1j)1Gf1a~<{;|{`jFa<qz'
        'Xnime3WzA&5hf@VWcl)RNV&{|V~Pu*@oPF+EhMd+D5?=gEv?HQe5h}rsJ&#%bgR(KxLS-#7L=Y^T;>}uCth02iw_1-MtG{xqU6+~_T;0aU9yaDQObTow82wk'
        'g8xPo-Q0m3d`>ch$$lUe$<8^BXmdPanrTHhW!ivxnjD%67QN{~Dh-5C@xo{vwAN^;SDu<QBO(74_voof^Ej~J5WaUuk{8rzO?`qiLJGjBH>RNu-Dd2^Bflx%'
        'T)cE?r`FJt)Of)(BXJNrHmHj;5IL^Hhr+%yH^OqXS81-0^dPu%Pn-rOWnf*bBNygL!y<Ft5q6~s$-&bmo#*SILHU8wydP-tg7$j#fK<2--i2naXYH>tqmMFZ'
        ';=ogzW+WwHjg<To=Bq3g!ga*A?y_)%PpSG+nfar#d(fG6Tqq5Wt}XbQ_vOicPbH%-W5*ht<lJQ>35hw-U4)c{$-Xf>gkjKyV{{jx#!l({d&o><nwhm@vMWr='
        'BE_+y2SfHxnOm+bk$E-Uy)|jN{tWGcXg&{$!?O5BF2u+oS4!Sgjq?bdKDB6C=!~veLK|TScH~z>L*h!XsmhK-a@?@-^v0R>Mn+EAZk!<Aj!W9n`YE%?eehvy'
        'WDq6EYu58eih}Ab>@9;Pd>IgAT5EKWDMV5h3!LFNBM*(pL%AN+rp9T#<3`AQ*^W%w&w3*y$#yqVJ%><_a4I;9O%IciB!?V0t<g=h*{ZRBU`}h{5^1Gn{7pvQ'
        '3)#-@OPBdf5v;E)?PcxDLd?5yvXaoguwRPI_IQtG!{Mn%>l{#fC!dQ4uqquEz2fgOU7sV=es}N@Pery-Z>9$AV*M_&NqnpbJK@L)qJyUnEyf7tYOX%UAeO<X'
        't`ZCB0<`;dWLcvEqj@s;j7AtO#$*0lO$DXz^)*E<=0?`>eM@<Mjur*<Eu}xzXy&O>&gxNu1CfuMx^NF7VF5bqcn~>->M33jtuK;kADhHayMO<g$ates$f?KW'
        'RE%)+c<RyOphAZJgeOSz6|<LinE)=3BXi}_<8la5NhPVSA_d$-t9asFMq$`!m;^T&39;mjiK_!gkv%QaB_5UqZ&{_u9jW2&vRbq|PRst3qslT*7b3xBcxAnT'
        'VQPEtry{F8N)f{^&8H&mQHsVYN_RjeibUwp9cAwq51`uPBHlQscg~s$DWg1n@>L}Zu9%Uoj)^Z1j(og<WOqOw>F6;*XTqxL>2c^$JcKO=MC*-EDN<paxnoQR'
        'g?|a|3rJ+{&JlfOk;Ng4)FrIzq$8r@jnr9(BY&yV`c>3)^J!&A&s~q>$s0XzS}0Vg$h8ZKv2IBdq^-Osi%=zq?KTeCH$;y}MkknqkI<LpoYQ|!+@q|ofNa(^'
        'kas|gr06gk=M?B9H72YU{kz8CY%Bx548BZwH7=QXu}TCa*1anXG!!BW<P=(qlXW@3_M{IR?aSlLht@|2NNZDPjgp)gjZ48gz+u_-gGM88c8HdTk0X*+wh=-I'
        'Braa^aX^D2+nOt+&xJM)x`QOuOv^IzG0v>^90zHf#6_7&tDYN$$g|G05yIb5!@F=8ARPvh_EcpuK!(P;qc3D>mT$~ODP}7PeHTj8OSaKMc_U0vJ!^7+^J2-O'
        ')xIOXN(KaZ$(;sK*@4)fofi}byeO$Zm1&{C88wru%qEsA<rywa4y?vj$QkWMsIDh&td9hbVC3#2p(?n&3(X7am6bjEA0{<&sn$!IX6{k2MMLxAP1>jjS36<R'
        'v)YXi8lLS);;{5xb8*smt@h%7euR=}UFgnQYUN^_t~x6=oa}$s^Hht3thkLZb7H#{(!p>igwJC;l3=XtBGpGiN_u-2nioV<j5(6~anc=mQuOIQ?9{-{MwsG$'
        'B$<KRk?_uLM@HqG+X%%GeRT0ET~!w?<YM_cX6>|4l-lR{YKw)U;T>O?^bB_+gnn&1GHSqLBMdAh8zFVCuLJGe)542V-H(&wlcvP#cf%pVe;Ic|EqK@pQ{0b)'
        '<YPAyZpqz1mf_tv@mB4)uZEN|OpRS55%v%Yy0H6Y)*<I^*d?61Im>YF4qBM7UQScnS`qi)d^6ZM@}Tl>();@m+E6h;gR~NcWw^hN7{oEgW@Zkpw)cgHx;H|O'
        '%eEs)8rqFaQ(IdR_)uZAr%Ci?fI8fs6%i|dRi`?*>3|{DCuATFz@!yA>&ut@{R~>9^@Qwxw>U7-xjPLdfXv0$M%K?EtVjq6RQ`ELsMwo$S&r_t|Dd{H7D>L+'
        '9PfWnPs8#?C>}uDj-(F#3~L<1<)o<NxUO0vqD8Hjoq&muBz+eyRQ5c9rW*ZSXpc?kAv47B@`Ut2Od7B7uxT&mjj$_EUMM~`ypb}3`~4BmlJ9o;#1iqy5qoeE'
        '!qS%VM#wx2mDG1n2s5ATN><~EoS-9$VP_Vdt2BV&d~-yw$glTNC9(I#!dX$VPmEBPpHC#dh2X0*!o?}Rw=1L=9Bv0s7-!SozH|AtIwA{#zZ?>>l26uO4)Imt'
        '`dCoOtALDd`HT{EMzh^6lP}Y?eL}L{LE<=gTu7`dGqsOz@r9HVihq55|Mp8Eb7Rz}3hjf#kCDjAcHRX2uyZZz+Y8z$@P3&NF_YH6$Dc9=9kt#i)a(ig6Gx~^'
        'JZzoxTH=e&6Uth`o=NWb{m&*6GYVa+yj77>UUBo*&mbfW;X3@;l&64*i#o;Ff@Y(w>LfB8pgy*jiJ?%H<UN&qN}AQxytx;ThUYKBZwTE)`hNv2COQ6D=ZR)Q'
        'gz3(I=7FKUifJR1HI_4latWigQN_#(??a=tQN_;M3ZW(32}v{WHV7NF=YV0<jD-e5HCFd;Xe*!@t#=?#R4fy>+Mlzvo7q{GYgn7heHfX`ZR{=qx_;-8Xd4TQ'
        'g8#U*_OZvCvSe}$U`_i(n-Z&ArSrAdpod#-<KU3HykEy-A3GVn2}*MHPxvy_C!j^c@>o#syR(WqS#hJXZL9l;%Oyf%lMFNOnTOu)KUdq1qg;JA?np4NuJ%Zq'
        'Ep$8aG)wSLt2-Q-_I>bWgP_<(rU!&O84ZXxGV0ZL<K*&oT*dRT4txz{15a1=8W~B!w#J}1#$KWt!(PJPSni?|{c;yS&0Wu_wbVH3{l1V)6Z^+9>FTfd7u!`3'
        'rd&(8nW40|+}BC(a^D=eV=uC>WC)mnwq^=5!Tu0&WGqd4rtuidB{shP@>eYdVxcV$?dy*qw&f6@Esrn5+1|+DoOvB*>jsAzw<HhJW9t2HE-6C~4s5)Ec)#OC'
        'X3F{_3;#~oWa>onuI~pCVx2(s=ZPRYco}8mot!zhtuO-rMQBY;f{X96C4fjm{kzacmB7FG$*BDjUq^m5Od;MQesCYwM5cgxy-0cV?al<V>w1x*?%SO>j_aLq'
        'YVltm$=fBw4&$KaDYOPwB-ZgRv?orKceI!n=Yu4)<sw`B?M{le*E{Jub=>Ja&CmkBWrP-ChW8ORG*4UAwE1&YHZZDeTyTjd%c(q(TdO@Wt2RPvwO>ctx2?hM'
        'jj(HRUm1%r8y{MoYEKmiY;67vJYre1Og(Fo6Fr<Zs|soZ$D#^RZ&)u5jbbksI~DI?xd=~cNz26=30*7~iEAd!;C0P1?B@6NJK3-~ENmMgtW>kc&BP{5y%RRA'
        '&W+0}XF|-ldFAjU#$`mV5Gu}OAGuN-B2Ja}!;xg&t&p#HCu|yyuA7N2LNc;lA$7X3z6-ORElpcDx}eh_{9qdpMs;Y#e_I}%oPgybx%umzvzOyW@AoP_LFVvv'
        'R*u4oMFY4IdATSb21Shi=b_#Gx-E02&G4fw7s<QV8$F8?(!Gsr&=hPVlNr-+1G+!iE0j~yU9RF$r#AcY-0}tI?tUKBJlCC!?|CB|bXeQSpfA{sqZ{z+IP0ls'
        'nod~WI%iPBUZi*5(c#Op^V6ejWE42>#`Qk8<2p?hHZtlUcH=6CYp=3zX%fXb^ul$k>}|Fp3_Bsr>KdRT(EEL1)K;I>x0WLti~S`MEYtRn6%wp=e~b{r^4P@X'
        'Y}s3*w$zphE%zjNF_tS@r5s!jB#Bp?mvnq>_xpbP5;KQfW%swV8J|6vp<LA71f%_$RleRu7HeBC5m{X>LB`PPCK$wV*G?#oXP<33GlUUpN$7vrTSUFaV>IGm'
        'gtEpOTjycR4Ih^6=3z42#LKfO9uF#LZ5T}Ep1DMQ!E)1jOIDI(^RuDZ_B2q^8UKv#eCB6J*<0eWWFy*OSAz}4Hlbf{%Ihr^GArX8k#TMQ$b+6}uWOae8*_nr'
        '_3|DZTq3Yy$5_tv$g$1Rs-dqp)!QxPt(t|NCL+oIRSZM>n}K6PyOUC&ZoL=|3Z~5((WS^VNSy0UeZ56Hg*W@_vOqQa>vY%jpPt;0U~k7^HCMDrQntxD6jGU%'
        'zHzxlTc3x`kHW*)?NbCp)x<JuGPLzjar^fwEfK%!bw-GPMzq-wY9~&c91z#LSc8_kV6z@^y3aCZ<aS?19^g(UlXq0x5I54^#78VvsC=i%58sMQ^JqIEbxOOD'
        'Qv)l$Y;YW~k@Z@(<J#E&9*nW_DQsl2NVa#G{h;U$TI{@sDbQRR@X?wp9Tr;KR*-x?dnK-ahs>dc9a3EBI_wn=wwk{}l$*t(&C%?oMjhpH>HnGagPN`BLG_+B'
        'Pbw*OOIxkKi<v`~6c&c35gJJ>1_|s%i$U`DG;T_o#@L|wcePnGM*e?j$x!>c+8Ltc#THQqcr_gUW@Zh9EsM25H>$-VNe7AD_!}BGtFOcV9UIh#KY#w|$M668'
        '@w@+i`}xBkuD$BRU*6vS>%;kHK79W7pWnXx_V&Za|NQ*pr(Zt)@b;(gKK=0V%iDka_@}q$O@IFK_S=u2fBpI6kDq>f`}E7_FMkdH@=yQvyZFz)yG!D8)Tg(<'
        '{4xBV|Bb(wKltlU-+lSl@cgg%;pIVpc>DhI4{u-OAwN9-kUYe9KRv#P<kQc;eEIeJUq1f!-A}*1$*}+V$A9==<IPlz'
    ),
    'solutions/large_scale/I012/realistic_xl_20261022_2.json': (
        'c-ri}UGF8waprlyz<!5@u68ieLB40zczw0-0KORP&U!8e7#Kv0Y)QSQ*jlpbv1hQ~edCu^)s!+bj{m29lI(VeUnH`#D^ER@k(u%KMEuYH^?!Nw>Q`^S`_qr_'
        'zk2<{4?q6#Pw(Hp`|gKd{fAfolMxyF;p=yQdL#e-tN-$cw?Djk^G~n8e*fzGH@|=T!}~Yizxn3X@7{j*_WhezZ@>G;H{ZQ~_x(S=YIFV7tMA^ufA#v+Z@+#0'
        '-9Nl}|LW^+U%&n1tJlAM_v8Cl@8196&G)bV)8GB4zx}_Czx>1PSHC`g?De<bes#QzJn_R1fBs5e{qXwz+aG@S_RTl)GVj0t@y+$j*YE!LCwZx_et7@-_iw)X'
        'uifbPZ@!i1{_)LM{Izf2ynpl6_iw&__v80Jyy^bpn}7P#o3G!$`9}WY5AVPF=8XUwe(J;DIezP#x3B*wGk*Wo@ewBP)qe0#@4kKe^*?_l;J^E3nDS5Z_z(Z^'
        '<5$1`_T6t^fBV&&Kfd|?_iw(Fzy9N&WJvz<e>?u-t5-h#`lo+9{^{?PS!8{F{Py+t;~e$F6t$b7L)4x;URj<G>9*y)xLmhA`ruu;9&3N&t3Q4J?%nT@k-vNY'
        'T7*Gf;q`Z4zj^h0`R+fw`p^IVZ~ppkfAhEUm)`v2+jl?y@bABQ^}ql1tG~Pc>yNMh>3{p?-~H9A|NQH}dG-3cZ(jZM7hk>p{*B1dci+AFeOtoYtN-!``GYtA'
        '{ng*RYQKB@4Ut0m=hxr8fAza}-@g*!dL@$hRtDaE|MvH9zkB`dtKYqO{lnYee*5Otu@bL-c=P_(B6?qc`{Ornzx#cA<aclXNrahYeEa&_-~90Y-Pix{N<h8;'
        'Ni;99`3dZQl%IS3-9O6<y#D$RubKbtckkc)UWEGtf;Q2wUw!?Dckh09^XfnUwfps}zxnHi_&3+z`L+9Zzkc<%?GLX%`pq};hoF@W_x+n6khvcO@%ul>_WP3{'
        'c>Dgt7x?w@6F>diA6~O7zkV%S;_dr?ZeR3T4nEJDw{7=*^X89?u#f-v=C9<x|Mcdy?AQ0N-u&Ym*~9X~?B(05zdb(4h2wmT|G%KV`~I6Z-~aIHkFWpX&H3<8'
        'pW}G7^Kbt2CC?4}-5c59A3o;)Ezp0EH~+7%1oYS6zT=<UZ+$Dj{`Q|<ef>^;Nmldyn;%}CJLy0C*{Sp2+^_%c?|=R36#VP0<WJ>G$e(}MR)02fiQeDeUj4`8'
        '5c`8j%>Q`zUHjehT>D18#P@H1`y)rttGBYD|M|f4eFJ!Hmp^}k<Kri+Z~osO-~Qw4Z{?@oeD&cZ{Xfo=;U~cqDHj2jmHktb^g~eJ3REV3_uKzRB%tl3AHS1N'
        '``z!~eDhcGncm6C#uxkQJ>QJ?{QAAT-}|?}|HJz?a(KP^?LYq{FdufwZ$u1!^Sd9v{q{HKZutJ)fB&-+_}VnrF?{@7cWAwT^G|;^^1IjH{_uv8|F4a6l)V3u'
        'E96)IrySjXeEsb)`L90U_)5OWk9>&`!xnBaW*1{jAs;8)uYUVRPT&t`&;0NF{`H?^(B0hmoA17DYxHLq*8%U(PrncU@E8Bs{mZLY?$>|$@4ox@*!_F@^MC#O'
        'Uq3K&ST=K9Hgj4wb6z%cSvGTBHuLthnf<>o^RS{%ljr{5^V8({c{8VFGv{S9mt`~8WixM2o7pehDdA_^De+&pW6IOy`FS(vWiyv$GuLG^Z%>=qFWV_$*-nW+'
        '+fM0c8dmse^8CD+%d(m4vYEH1&Fq)$l(1~4#AQ1rE!!!6*-r7xc8XuNQ~a`>;+O4|uxzKqWjiG;+bMb3P6^9)N?5j2!m^zbmhF_VY^TI!J0&gKDS6pWDa&?B'
        'T((o<vYir_?UcA|r^IDDB`w=2dD%`W%XUg#wo}rwosyRAl(cN8q-8rLE!!!1*-k0Tc1m5gQ?_M0B`@14dD%|M%XUg$wo~%5ol=(Vl)7xEY`@q}iFbF(Pyh1g'
        'Kk`UC@?Z3xezXtBX8zn~_RD4t%Vv&0+jkx!ayIiPKC@pob67TWTsCw1*;ep*@f(}@5ug3@axd1!s@KK#o;P#;*<|B+89$%n%$6H>SIWNV+&H%^muTJ0e%Z{H'
        '8+TW8`J!{<+_Eeszij5PY-Y=iyK4=9QMqydk~}{z|0yh+IWC*oa^u!`(m%)CIKOPC_+>lAFWV`W8+UK!FFQ9bEZZqz*-i<|c8cZ3-JAK}es0{K#UrnO{OQ+>'
        'F=<|*C(mq*N%IPsSLkEp*%*`N6*8~TOXS%YljapNuh2{6*%*`N6*8~TOXS%Yljarra=b#um^8-ZGiEl%<eHsgjLCa58DnzIPBF&hy_t+Lxn`#rWAYJsHpZlJ'
        '1Z`$xOg`s38?W(mo7otXk5~rAnEcddHpb*5HncG&KlPa{H}0;K8DsJ(wwy60ACYIvjaxIbF(&V!H^$_enT;`dZzf|*u9?|#<JNf6jWPL%^<a$2H8UGya?MUL'
        '#^fU&R?Cfh&dkP`G_TO-;}tT-q<MwREA%n)Y>Y|s3Yk~vCGu>HN%IPsSLh}3Y>Y|s3Yk~vCGu>HN%IPQIbI=SOd4bI88aJWa?MUL#^k-3j4`=prx;`M-b}`r'
        'T(eV*G5Lr*8)MQqf;O`;CZF@2jo0|O&1{UxM=S$lOn&M!8)Nbj8`>C?pZd&}8+TXAj4}BXTh17hkI1v-#;uvz7?bzV8)I_K%*L3!H<K|Y*UW6Wacey3#+ZD>'
        'dN9W1nwgC;xn`#rWAYIXtL4T$XJ%tenpf!a@d_DZ(!4_E75W%?HpZlRh0H7T5_vYpq<MwREA$e1HpZlRh0H7T5_vYpq<MwD9IucuCXF%qjG2uwxn`#rWAffi'
        '#+Y2QQ;acrZzf|*uGuNZn0!Q@jWKB)L7Ukalh66i#%uiCW;Vv;BbI?NCO`F=jWPL%4Q-6cPkm;~jk_yl#+ZDHEoY3$N95UZ<JQb<jLCcGjWM}qW@Aj=o5>iH'
        'Yi73GxHX=1V@y6`Js4wh&CJG_T(eV*G5Lsx)pFyWGqW)!%`5czc!i8HX<i}o3Vn<`8)MSELgp2Ei98!)(!4_E6?%z08)MSELgp2Ei98!)(!4@nj#tPSlg5~Q'
        '#>~c;T(eV*F?nw$V@$5uDaM$*H<K|Y*X$HyOg<vd#+WpYpv`QI$>)4$<28P6GaF;_5zD|Blb`y`#+ZD>hBn6Jr#`dg#@&@NV@y89mNUlWBl2vyacgEa#^gQp'
        '#+Y0)voR*`&18(pH8Wdo+!{~1F(x0e9*i-$W@ckduGuNZn0&;;YPoUGnb{bV<`w#Uyh6s9G_R0(g+4}}jWKCnA@d5oM4pW?X<i}o3cW<0jWKCnA@d5oM4pW?'
        'X<nf($17xvNn=btV`gJauGuNZn7lWWF(%jS6k|-@o5>iHYj%n;CLfV!V@w)H&}KHq<a55W@ftt3nT;{|h-F}m$xnS|V@y6`LmOlAQ=i##<L*kCF(#j4%Nb+x'
        '5qY-UxHU5yWAYw)V@$4@*%*`eW-`X)nwc#(ZjC417?Y1!55|~WGqW)!*X$HyOg`dawcNPp%xsKF^9p@FULj*lnpeoYLLVc~#+Wp(ka>k(BG1N{G_R0(g<c}h'
        '#+Wp(ka>k(BG1N{G_TN?;}tT-q%kI+F|#oy*X$HyOx~Nx7?W#uiZLed&18(pH9N%^laI)=F(!>8XfqpQ@;Tqxc#WUi%*L2}#4<3(<flHfF(x0ep^Y*5sn2Y='
        'ad)N67?V%2<%}`;h&)?v+?tt<F?kQYF(%i{Y>df!GZ|xY&CHe?x5krhjLAo=2V+dGnb{bVYj%n;CLi&zT5jBPW;Vv8d4)b7uaGe&%`0SHp^uSgV@#S?$h<-?'
        'k!NE}npeoYLNAeLV@#S?$h<-?k!NE}npfz{@d_DZ(ioG^nAsSUYj%n;ChyH;jL9`S#Tb+KW-`X)nw?^d$w%bb7?Z{kw3&@D`JC@;yvEOMW@Ah~Vi_1?@>8GL'
        '7?Y3K(8iej)MvKbxVutjjLE0ia>kf^M4l}-Zq3Zbn7oJH7?W#eHpb+=nT#>HW@gKcTjNPL#^fW`gE1!8%xsLwH9N%^laF{<EjR8tGaF;lyh5LkSI8KX<`pup'
        '(8tKLF(%C`WL}|{$g?pf%`0SHp_j<BF(%C`WL}|{$g?pf%`5cfc!i8HX^hEd%xsLwH9N%^llNva#^jovVvNaqGZ|xY%}z1K<RkKIj7j4N+RVn7e9m_^UgPIB'
        'voR(gu?&nc`KixrjLAoAXk$!%>N8tz++8U%#^h6MIb%#dBF~l^w`OKzOx{CpjL9`K8)Nd`Ovad8GqdH!t?{HAWAYK}!5EWkW;Vv;nw?^d$wxe_mK*n+nT;`N'
        'UZKy&D`bpG^9q?)=wsyB7?b7|GOy4}<k=XL<`pup&`adm7?b7|GOy4}<k=XL<`w#Kyh6s9G{)pJW;Vv;nw?^d$$K*yV{*+-F~;P*nT#>HW~Ufq@)3D9#-wos'
        'ZDwOkKIc0dukmx6*%*_LSO&(J{M2VQ#^fV5v@s?>^_eX<?yi&>WAZ7soG~UJk!Q<|TQjpUChws)#^jorjWKy|CSy#lnb~sV)_Bs5G5Lt~V2sH%GaF-a%}z1K'
        '<Rczd%Z+=^%*L2Buh8e?6*9)8d4<d?^fB^mj7jqfnOEo~@@$Mr^9q?)=q2)Oj7jqfnOEo~@@$Mr^9p@AULj*l8e{SqGaF-a%}z1K<h_}UF}Y@^7-RC@Ovad8'
        'vr~*Q`G`ClW70T+HnTA%pYxrK*Z8^3Y>dfAECXXqe(EzDWAYIj+8C3c`plLacUQ`cG5Hi*&KQ%A$g}0ft(n;vllRaYV{*;R#+bY}lQAaO%xt-FYdq=3n0&-~'
        'FvjGXnT;{IW~Ufq@(~ZK<;Fc{W@Aj6SLpNc3K?V4yh7#``WSgO#-w?L%q#Q~c{awRd4<d?^b&bC#-w?L%q#Q~c{awRd4;|luaGe&jWPL*nT;{IW~Ufq^4?6w'
        'm|U|{j4^p{CSy#l*(t`Dd_<m&F=-q@o7otX&-u>AYy8}1Hpb*5mVq%QKlPc7G5LrMZH&oJeP+vzyDMeJn0$&YXN<{5<k@oL*34{-$$RLHF}Y@DV@%$g$rzJs'
        'X13h8HJ)^1Og>^g7-MqH%*L2pvr~*Q`G|+ra^s#evoR*kEA;tzg^V$2ULo@eeT+OCW751r<`sI0JR4)uyh7#`dWk$6W751r<`sI0JR4)uyh2}&SI8KX#+ZD@'
        '%*L2pvr~*Qd2c3TOs?4}#+bY}lQAaO>=a{6J|fS?m^6-{&1{Ux=X_`5HGXb08)Nbj%fJ|upZd(kn0&;BHpb+qKC|V<-IX$9Og_byGsfg2@@%<rYi2ga<URDp'
        'm|QcnF(&WLWQ@r*Gh1%l8c(`0CLggLj4`=pW@AjQ*(t`De8j_QxpB{#*%*`N75aR<LdKXhuaJ3#K1QC6F=<{Q^9sF0o{ceSULo@ey+odkF=<{Q^9sF0o{ceS'
        'UZF3?D`bpGV@y6{W@AjQ*(t`Dyf>3ECfDo~V@%$g$rzJsc8W13ACYHcOd3bfW;Vv;bH20j8b7z0jWPL%WnhfSPkm-%Og>^m8)NcQpV@Nb?n;?4CZA%<8DsJh'
        'dA8iRH8UGy@*a9)Os<*P7?byAGREYZnJqVNjVIk0laE*r#+Y0)voR*u>=a{6KH_1u+_>k=Y>Y|s3Vl9aA!AIMSIE3VA0yAkm^81Dd4*mg&&HTEuaJ3#ULw!N'
        'm^81Dd4*mg&&HTEuh5s{6*9)8F(#ievoR*u>=a{6-kZr7lWTU0F(&WLWQ@r*JH;52kI1tzCXFL#GaF;_Ip5iMji1}h#+ZD>GBC#Er#`bWCLgh(jWPMD&uqDI'
        'ccsi2lTWebj4}C$JX>zunwgC;c@MoYCfCetjLCa58DnzI%$6Is#*=Q0$w#aQV@$4@*%*^+c8W13AMvnSZrpQbHpZlRg+3pzkTE9BD`Z}wkCA6%Oqy57yh1OL'
        'XJbs7SIE3VFOg?sOqy57yh1OLXJbs7SLn;}3K?V47?aPK*%*^+c8W13@6BY4$u&F07?byAGREYZonnm1N95TUlg1IWnT;{|obPPB#?NhLV@y6`85m>oQ=i!w'
        'laJWY#+dxnXSUq9yHaM1$*0(I#+ZCWo-H?S&CJG_yocTxlWS%+#^k-3j4`=pX3LFR<4HHh<RjLDF(%i{Y>de@JH;52k9b%uH|{wz8)MSELZ6RU$QYC66*8~T'
        '$H=oWCe15kUZI!BvoR*kD`Z}wm&mg*Ce15kUZI!BvoR*kEA-`fg^V$2jLB!rY>de@JH;52_hvH2<eHsgjLCa58DnzIPBF&hBl2vFN#h9G%*L2}&UZFm<L5TB'
        'F(x0e42&`Psn2YT$wzExV@!VPGh1%lT`4oh<Wp=pV@y6G&z2jvW@ckd-a~JU$u%<@WAffi#+Y0)v*pIE@uVAL@)7I77?W#eHpb+donnm1M?9>S8~2=<jWKCn'
        'q0h%FWQ<Ak3Yk~vW8~QwljapNuh2{6*%*`N6*8~TOXS%YljapNuh2{6*%*`N75Z|#LdKXh#^f_*Hpb+donnm1dovkha?MUL#^k-3j4`=prx;`M5qUPoq;Ujo'
        'W@Ah~=Q|s(@pGHm7?Y1!2F95D)Mqxv<Rdn;F(yCtnJqW&u9O*L@+r2QF(x08XUmOSGqW)!@1Zxw<eHg{F?nw$V@$4@*>dC7c+!nA`H1ykjL9`K8)I_KPBF&h'
        'BOX@EjeE|_#+Wp((C6b7GRCBNh0H7TG4gDTN%IPsSLh}3Y>Y|s3Yk~vCGu>HN%IPsSLh}3Y>Y|s3Vk_VA!AG$WAYg@8)I_KPBF&hy_t+Lxn`#rWAffi#+Y2Q'
        'Q;aeBh&&r((l~-PvoR*0^PP>?__@t&jLAnV17l2n>N6W-@(~-_7?Yp+%$6H>SIUer`4n5u7?Y34v*pIEnb{bV_s|<-a?Q-fn7lWWF(%i{Y`Jl3Jn6=me8hS%'
        '#^jorjWM}qrx;`M5f7{7#yw|dV@#S?==1Rk8DrACLgp3v7<o3vq<MwREA$e1HpZlRh0H7T5_vYpq<MwREA$e1HpZlRg}xlGkTE8WG5L&{jWM}qrx;`M-b}`r'
        'T(eV*F?nw$V@$5uDaM$5M4pW?X&gbD*%*`0`Od~`{M=?X#^fWGfiWgO^_h(^`G^f|jLA=ZX3LGcD`m!*e2Oh+jLApj*>dC7%xsLwd+3cZxn^c#Ox~Nx7?W#e'
        'w%oWio^)eOK4Lu>V{*;R#+Y2QQ;aeBh=<j3<DN6KF(%C`^!a#&j4^3mA@d4-j654-(!4_E6?%z08)MSELgp2Ei98!)(!4_E6?%z08)MSELSK$o$QYBxn0&^}'
        '#+Y2QQ;acrZzf|*uGuNZn7lWWF(%jS6k|+2BG1N{G>)LnY>dh0d}re|er_`xWAYKpz!;OC`pm|de8h$}#^k3yv*pI!l`>;YKE;+Z#^fXNY`Jl3W;Vv;J@m$y'
        'Tr;yVChyH;jL9`KTW;JMPr5NCAF&>cF}Y@DV@$5uDaM$5#KUU2anG6A7?b7|`h2`X#+Wp(ka>kZMxKo^X<i}o3cW<0jWKCnA@d5oM4pW?X<i}o3cW<0jWKCn'
        'p)bcPWQ<8;Og>{~V@$5uDaM$*H<K|Y*X$HyO#W+THpb+0W;Vv;FSAp^vYir)F=;a!WAdY8A;y@rnP2LOG{)qb6*R`=nwgC;`G^f|jLA=ZX3LGcD`m!*e2Oh+'
        'jLApj*>dC7%xsLwd+3cZxn^c#Ox~Nx7?W#ew%oWio^)eOK4Lu>V{*;R#+Y2QQ;aeBh=<j3<DN6KF(%C`^yzwq{-s;(d0D;XY0;5?DI&Qps%l=LPu(lzm+h3W'
        'Y^TI!J0<;WJH@<0YrH~!*-i<|c1m2fQ_?TCQ}WYx%9rgG^2>HgShiE*vYnECv7M5Z?UeM<JH@<0kI3`$*oS2q`|#)6DRJ3OiOY6M{OFxxUZF?i`FZTapKqsx'
        'WjiG-+bLn$P6;2qQ;aeB$ah}1Q~a`>;+O3dzig-YWjn=x^iDCx<iBR-vTWwOZ059V=D2L;uxw`kMKLDx)8zTlne(!l)3TZ4vYErOnf<bvoiQeDW@AjgI2K}z'
        'Nt^klo=9U%u3152Os<*P7?Y3K(8iej)MvKbxVutjjLD~X|BW&Eh&)?v+;e93zt~PO#^jorEjMn>P6<ETPBF&h8c(|A#yuj>pJHyDF(x0evn@C7IXmTZ%#Aa~'
        '<Rg9~%Z+=^PWe=G<BT!+Y_E`C=06R~A`Oqu?3c~#o_5ElkDmEa@0<HK?G^INc1rlgc1l{dQ_`}Xl9uh1xNN6{r_CIf`9b0`KgiFwQ{u9n5|{0ixNN7yWjiG-'
        '+bRBO?;Mx;L4LlS5|-_huxzJ<WjiG-+bLn$PVvijiu>r9!!Nc|{IZ?mm+ch4Y^V5TJH;>CDSp{baZj81=i4c6*-mlGc8XiJQ{1wh;+E|cw``|8PwLXLnV+{)'
        ';)6clylm#QZ05LZ=CEvLzij4@myNh==Co|)=k1jAVB94wn>j9<IV_vmFPr(}S1>G_IWC(yEt~myJLO-T>1ljBw~TM+mhtV}vhVDd%^a4^9GA_Umd$L8Nt@Xi'
        'lg5~|nV&!Nm(7^;zt~PO#^jorzih^&|HU$X*6kEyOs<*Pa^rrPosyUB6k|-Tnb~sV9+~-5$c;0`<RkKIxp8;@{oizMoG~UJk!Q<|yF31GIycT3laG97%Z<Cc'
        '4qsGmoG~UJnb~sV*6fsDDmQKgW70iMXMJ?$ux#da9z(ax`{tH;-`q0q+sDuR^YOr*H?w=1&id%gVcE><Jce$WUvC}f)h+YuJ#VLk&ww%Mo~E-tI&)Yy^E!{A'
        'Tjnuz%RGkb*tE~vDgF~=OuA+Hm2O#nrCXL?>6YbJx@Gy5Zdrb%Tb5txmgQHjV@&#GJH;>CDSp{b@ym9KU$#^HvYq0W?Ua8Dj7hi558{^jLEJKqpj-Bx{j!<E'
        'FUF?*vKW(Y8T-&JV;{O@>_fNgJNsXZ^J<LAkDECy+bL<;PD#slN?Nv4j4^p{W@AjQ*(t`De8>-KjL8?zY>Y{p`Inp7E#qRkWn4^W>_eMbyW^J4?3S@S-7=P^'
        'GhX9oKJ&URq3hVRZW({nE#r?mV@&=mGh1%lnw|1F<i>rDj7j%2K8NMT{cC3avU20rF(%#9_#BVUoGdqP$xivQbK~68_#BVUoR`g<EH`e+PWiHO<NUIn;+O3d'
        'zig*iZrs0S=6~C{abej`3Cng$ShiCvH|}3E^XH!%H)Bj5|8V{2um17%w?Dr5>UTeW_x1a?@4oxhfB5MIG)85JTdlWRLQXDke*4Q;3bCf`R)Q<V)f7|Sy5ZvY'
        'Td6tjdvQLO+zqGQ-@HpTXBV<7{p7L4TgcwU7*oixpIoND)#{5pU7gFd8}{DaYTm<M;+|yozZ?$xmTxj=EP=^WH@X#nEAo2Y<&s?NQM>KtOE^(?Gsj%_Tk!P)'
        '-4DyV$kgQmoqEtA-0B`r(EX_2%PsnNV(zDwKf6WeFUVUDIpv$%oCZ0_VhG|Ba<>?v?AtAF{8!3(#2hz1_Jz4$sw8XSx9!5*FXR?(F=h>N&bKY+YncbkVZUuD'
        'o|t_P*(H(Bpg^vhh)9eV<k&;b^|ps}LGFjM$X`y|mO@Ik#zA;@ncH2E`{9uMO}3VX+2>o_t0LMWySuDK)<k<NNyIa0pp(0Wn&+Y&im$g+%7wXqIEnnZ-OVw}'
        '#wa(Rx82nc<gNSd9$dIN`66@7GH}ab^BU%~-?EpzHC^W|q?`PeZ4SBYA|t+PqMhZ4b8fpZ_rvmsw<1D%V(y1Ua&Pj&7wG<*1TSZWd=lq^t6Lq!SDr3;n{Q|l'
        '-<`AKTIf8;Z@O_Zo~TFp-EVuU<%FGQ@+;D#h<6eh^m4w>mpbhE7E-uS_g~y|Yeavc?uQ)`8p_7a;Bp@1SGG<qRXN6LO7h<MTI=DU3hpMqsmM11Tx3vLYq`*F'
        'a;0dXvy5)(0^MVdRW??<F!!ijh__O<6LacN$;m4xd-6ecwOkHi*tHyFTT%9OmV+#a1fQ6PU7L%@zn`DoBEU&b&>9uYKHZ}1AVs|0&eT~EZ~4q}g?l$&XfGe>'
        'wr%mk+>KVbM+?VX`{0A{i$)^1#;&cie9k?EYn}5TzUj8ts;sk!{Vj=5pO||gksrLtEw2c-m!FlpFld-%!^;X@m}3t*?s8nX3v~ZYN(r|;e;AH0NJ0xqrn_-M'
        'CMS3E)?d!@79yDb8t$YzWx1&Kq(02e9;)`RoKUyo)Q5eNMT*+PPOc&mc)6eDKZpBu+qPSZyPN{K_(3-mT|`D@=3OrEJ@trVlzS>&uQfn+{wC+1@>*Q%o7YC='
        '#cmAFN4+bzRFzS=@T;7-+XZ+)oJ1WF9b7>y_sq`J2jc$WyvuH3p|Z%%aPG;U_?rtwgDg5$%-X2mD@T*IibXUAUo^<*@FK@2<X$J(Tos)lDv*mvS7z!1a{q7^'
        'jX|!G3v#cLin=R@N0ghnxU>)JDB`ur;h{hl%~0+sO|C`blN(BTIBs%e$}OeHwcL9*hej}mEaK&uc_!DQLW|UUuON<_h_xtRC*nanlgmvsJO0~w-)|YYJ>*Vy'
        '+A@kUC6~Ph7!BSfO|EN@D_IWGIpU0TG4))oQxUPx@q#>P;c`jrGJawnEDz5?@8+1J6B&qk<A&ThdVA2Khm;gF(5UdKXp$`(M$QTC_{t(*J_Sv(MLKV?fZ94c'
        'CzfqhBs<C#BcCLkm}5WeIA!E!J3$X>xR|H87SSr@9Q6IeRW43Bm@m-1L0`lGm8Ue&9@Xr_2{w2GWHnr@3g}SK`gTpYy`1<tCT*eRm`N#Im<N4S>{IWzIc71X'
        '<iwX@`Ty)vf8WO<m+#gr&>3c#lgng3G3P;iaWu$RonsDYefxG|?&o$p3TN8Rg&w>Ca?prwQ%}(Su&73&;BUJEn!8zy{u6YsQsx~sI${`<;)kV_J5+Rvtcka5'
        'JTd0BYo!O{Sd?Aa*Vj@Hi<#rCawN=_TI5#@6WQ>JcyD5&#=2iiJy=wjHCu}FwGN_b-sC?n*n=7#MKP4SSL`zR?j?OxjWdkGCNmlJFbukWl~*hkpPF3fgWo~^'
        'Y`dZAV-1Vt+T+h6QZiI!lP3ALy``|r*9p6*DDw65V50~yxp3ud2z;M?(5gkX-Libz>bXyPrP_0viUPCY(Wt%FEb2=YQ$TEWhXK@s#`N;#0zKIO2vjW>=w8&5'
        '7#bq28t9Ct#$TWZOG57Y<hBd+VCn9nI>}a>f)>pw;T+IF=R;>ZLHD+m$Pija-epb2(im()+243<571?h#T`-AFnduI<cpk`2TONLSRohY!90>HIc^u^-on}C'
        'D6Y|;nEP`_Hus^mouK<~Qnrewae?lwt1Kc|s~DW}JG&qJQ@aSiXxVenVq*)ctVy@Lv0S=AlWr&aw^&-rLT_>wi<Bx0UCW`j&81s3+=8NUVeaKXWD=k7g}MLU'
        'NiLuykg#^kHh_+z_{)W?t@PnP-A~YAkYBOy<i$_WX%OIe<Dfp5Iu8PT=x&O97dhu-p%nS{GAVxH3wA#&%7)lO;e_3*XY#uEIpx2_JoUSuIjE{A3@7e9$gl`f'
        '^4enirfg^uE{h<aTr`;j_Dq7gBIW`vv*H<^3%D0OSS+G6Uuz#6e$I4Z?nY4;WDzzoPh^Yk;|VMVQ4QBpkItH=Y+Oq{Y}-UkB%MngClb8L$ccFyBv>?7x$YGK'
        '7ga@UqH?WtFGixc-?G@ZC+hxbm&0wB$4=PY_jbfg#LlciR29L#4epwzY+Oq{im;siDP2oF028xm-|Ds2bt1y9?D@c*1_>4^+c!<X1+PfirY*J?HC~R%6LslP'
        '<1rF(IZ^k+oY8Uyi~5&}+(6qP!g8F|tR3N^(xFZ}4K=QO=dRVxgAmIX7nOW2;%>uN@8+nToChK)K@o9B+(fj53w1wS#ncq_<wD&{N<lgDABM|ITyt@YvYll^'
        '$R~A!CR;@rl|3~d%-mM{IT#1!pZi_D<owy_(B9Q&eMKylXC0T3SVSA{m%%6wJMp7kbSW_c<8bzciq~#;qJ=x6zr96+dsDuof;eK=DuZ0@qI=E<WifAlR|ZAI'
        'ZlX3SXypzf#(1I~%mpGx1biFX!AMG2tl<K?4WTwvLkvTL6>c!{_ZG)c;EIkVTBib6w!X-rf@sfjsLTh&CPaM-C)@!o0VA<5&b1xj;;gIbggXY=&<gW~b_}wK'
        'IE$7q`fiMJA@q1ftVH8fR&bL=+MFiNPOP%xor1V2Pe~K!x^q_Tnm88(%NIqQ$ytztuwIzQ7zG0DFU-AW#<k|W*py=8m%)Y>1F-oO=8G)GlzhZF<gF=A<$^qH'
        'QNo?YD>7Yh*5yr;=_K3G$yPfN=OMg?Oh*kdH(H7p;z0rDXvrMY#Dsbg5gk=DkUc4wo7%J~f?d5_cP?szoslo+6u}ll{FaN?1RLLZ@mUe<z;z~<)`huOLu=uX'
        'zaS5hCNWKAE6dgrg)xNDnIU>pa++)xVx1{#vYkc1YWi?`)j@bM#G)qKL6lt2{Xbo4`C4LD)C=`sOL5S|a={)VrT&Jm<v=|I(8NGQI^_Hl>)H>|VS=5qBekW*'
        'TZeySy40d;-9ih}&M~9piaK{<9{e9<_T<gYH?$}_va<@F|LIz9)f0np=UNYns9ejasVD6I=@R0N&@<M#D9po2M36=dwR5e90CBxV(hv^VWe{Pk*G*Y!(c^Fl'
        'UrRkKW-gfInuKqWP+Za0T5jhZ)8hc$tDzePO}#J=_G9rkG7RK2a`HX%$9dz#6vXKzdYl{FxAIMhZZ&VlCYM3~`puiTi(KGN$b(UYG?9L{kyJHU^#Ko!+^V9-'
        'ZDXAHh;Pdw&Z6eQBHA!Jh~}`kz0u<27_K;_WzFMO2HU`sRU){<j(>IZWyoP!-GzDZWgtszp#$?^{W>wMH>ZG(8y=c;fgTLOjP)B&(8D(o84yKpzhL(-F7huL'
        'bG%@0y>U=Q%0<o&*uC;!5#zi!hlwaq{oI)>iCQkyqbP3j(?LU>oaoHuLOmEn9`iTPmzofk6FE3Ar+z8r7?#a-LGD2b+M5emgG|DTSXw9K{(EKgOj&5rG|8tK'
        '#J9>XCk?R^H6d=Aa1+7Gxbdcllh`&Q1askb#IKU8nsCcyD3^IvgxeJoR#H4M#~w2BC#yV#EW4^%mx8?FQy!MFxSJ=<X1>Y<u;e3$IcCwktKgllGU2N%yF!CZ'
        '{L1ahDi=B4$ibNlwj8VpTmFLFe~~E1P~@!+%>C1W=vU$7l+$iJq47v<d7G}YBYd^hbglCsy9wKQJJ)$I<^3i~f=lNzkFqPLCyw{&GN<P1a>_Ex_7)K-7vz3w'
        'l9rPz7vydf6+x~%v9U!Fal_Z%<pdL@`dsHY98r$c;cZt=Fw!MtUnmPLDySSI^3wC|oJ9WQ?KRL|&Q3C65751c$t^Ee#&&`3_A{;?d9iq*{>wKLy+}5lERxvE'
        'O-~-YGC|gAzc%!+W5oo^Vh$;w$#InZp-8u!_HtQ;a)M5S_{vYqYb(-C;<6a=%2GS>s)!;Upi2*0PKzQ&+5tND!&|c~Bd)s|{qWOSj<FKGvec<!^KNx6-Ux7#'
        'hc(b52*|It)ShEMXrRfg602Y;--1f^o&4todh3R3GcNN5x|b8dLyYjl@Jk$UqMRYQvV>Xe(!mrK?X&u8a4_u(*HluTZFhQApN%9wIptYdz+3a2&YvYyx;Blw'
        'R?<L*{6iexRrZ@JD04$}qLQ|rNJ-e^XdvxkUF9-=v7GlCsY!Fha;NY98XT=7(w>s?tS{~A)Se|vTCA1}@eopU_`3HCaT;P1m8A6x@n9Pz*-NrxM2AYXw|%l`'
        'yP`O1FD6%uJi95&C<j2@)MtHYcjxq3IRL~?C9n5DJXjV5KexXS4^fFi#`*<#(7_$oh(7?keT+)rq>(*}H+{_UPXv*iCYyn@r|9M%L^MinPUTs-B}7}0TS}2@'
        '`5ZTarpa}|RfiUIfF8^#(p^%VuCm8lP73S+d5A=Ey~!_bF>IT6L;e8i!i2`=m{Yqr6(JxXb=zePPRzqfZY0uVO|lCTCIYNTc9tC}faaLvzPBXU6Y~%tmCH?R'
        '{uA>MRO5`<i13oEJh-h;M3jS3?j5;bvezV=?0zw8FT_IvG_Jb5X`-FBf@4V&ZQSM}Cv(yEAqKR8Yncbk#G^yHF!%SStRZPR6;hcW!f`U`O)hoq1gk`~_Fa?h'
        'jD$I-$##pVm0ek9bX~dP6xkLDgr}s)wqV8^T;>Zcx4gqCHOK5WEW~}oe<Nq`AiHw&isH5_3oTYM%GG{CE<;Qh>(j+4WYW%K+4lJ|dlGuYL_84>egHXU>Mpi}'
        'vdnVnC)w?D$d%BU7#1hwUehfZZ!baonD;Wo*i(zm_;Z<uICw0DOpf_7lX#v)g3e_g>_;!^=I-a)*^$318r`+ZVF-*mIUeh^%>5_fx^e8b**Xgze7*6&+<z|^'
        'prIMRVv~z$@^MZ$Ldo*}PAmoarP{kU9h?ifh!YnRUgiG%NvO*lW}*d*CN9F{$ZBhM&tMH^yfdOk%W|^0du>`Sd51^&$eB%pWdvP7bXRgFhKpQ2ikup9@0AjI'
        '(hnNKerst|a)<cQVyk<*i7(KDVN}?hNdq0lx=z~#dhlg<95nk0da!Z1=0$){%z3bj;0weHb3ZJf?1n4&z}zVbp7apd1}Ey++W-hMc7$w$FeGyn+1g?!Dwt&z'
        '<%_rzbH9!S&DU#)<&yW+Ux?#i6hRlr7vkRR+4pcGJ!-nj0`=Bnc5}Qb-|(!Tc>9l4MEb}(kz2EHRt~az@NX2+CUhm|$|c$ZXl{8qMitQ}b_I!VD%t{?*p(br'
        'bI@ezRyP-Ib_+!2aG~x$3XcDcYv(}Sf9`b9W1W~_@@Yn=)JA3`XYh1G6S|U<WK))!&=tH9ZK*xCt=KCw)P$}gk&5Y3mqIFDnu<26^O3!EV(!0~z!7t^T$uZ('
        'Be!YcP9i%o&D>HuRQEISe~@2MGv%|LnEMwea<!HH+R&p2lYAfJxz>3i!lEl^5}w_WzBQF_^7JBE>=*9-&B<7Xqj%!&pB4pLKC0*_jbk+Ur66hK{aWhLMFZQ}'
        'IprKXvL&J>;-cc-0(`FNYKs}&(zg@|k1!BLQ8`ifa@JCoQ@v34Pd8Peq!V@O-%Qj{5v5J!0B6uPET<f1Wd2VjoP3FjCwwa5nGD-d6$zJx5Q9XNpoX~&5=;$&'
        'pb2=(Sl;%zfD0xOQJB!vh2GFEf|xQV;%<}!+KC+EDvxeFf#o8NA1>)Sh;KTWVh7|jh;JaBd7EPnA_YWcPs}|i5|(rH7v}zHN9HdXcyr7g7@`uMm_rXbz|E|4'
        '&|8(WJ-H8~FLA{2i=y0O>Ez+}h$=d{Oteu^He?C3QSS8=w9!b)Q`SaBZ$)8OM#+vAab@-8|Hf=XF`X!lB0`(XpmlEPpuJ_n@@}x*YoL}#yncDG2sb>uQG?9I'
        'Uet%98~~!9X{g{01@&Q4qebE_(7mldJRCFpL_OGq?%=(hs0R(LLim)kqljKI35kogT=Vs218T81v&-62lJ*qUhsEH$;ZK=A40(U6+XZ?sFm}0{cXxpvLZ#*4'
        'y`7-T5Tk(dxt*X#UEDQCjU!D-)YHK^C3+SveFaw_^Ql&Ct;IN#n`l1j_Lf266#3p@J3+jg%XdY{VpQZC1_xPr^ObgZ&&yse%!6hMIn9enM;svzl><ns+U0On'
        '*0REE+ZFkC(D&uo*5sSyelc<{)I*RBhh5E@eCJGsl%Syw%~f-u?jMfMlVotA9;^()0u<BPn#J3rCYGU{k#3jkQ|=;7zRB*7zG(7YkTL(^D65kw8w#8v-}umF'
        'Ybo+A#;YgK;6mMlCNdxw`U!dnEn=v8D%KDy8%!A4bFz1eBH;2di9c&cncT=SylVnZl&xhnPnQ}uI+;l)=po7`r$1K4T)>Gb-bme?Ej5W`VyotGg6`FV4U=)F'
        'JWzALrb!yRXi8q$)fundj)gH@>O{H#6p>@82P@jO6wa(HHOx-zjQLWN$1B=)JVE!`<4&R_d04Zh7T97ldQrDe*u6GXh(QxulzjsEriYCc5}bB|$DL4bRo0sH'
        'bFoRUweCTuRs`)@>cNaApjxZ4)Z0ceil{6#_m0?v`-yolt*AjIHpq#2FhN8H$tuN?mmm7L1Uan3NGjSUQc?XrSV@KAGdMe=PkmCBAc#07OASRnaoKwSB2H2E'
        '0eKeVw}IA~MHj6EmirG&-d-zBQz>2&M*B>FbEc8HTX>INxt0TygitXKP|$m$0AgI?owGcg25F;QRowlBy8rS8agqaPj#^Bs8*cFvb^qeTvb@+5C+xu@_N_Y2'
        '1v?Ff628#=g53|xABrBHPuP2pI=1|j3w7;{24aIG9Tbtc(HJL~<+z;>)PtoTihPu;EH?ZPk+2K(U@CFv@99K67)s>i_zQDCwF_K8^;+ry)lOiso}f!_3K6*}'
        '@xt6cOhAChq39zu$KlW-oW=H2FlSL0<djwf9BL=2-->{HN2nqy0=~6ymb{fB;Bsyda#sW#hqrvve8TSS!y-CVz@y$!_fseA4>G9aIP_&71$cu~=T6jv_hQF;'
        'QNwhlTQQoN{E4}LYr<KAJItk<a2825C*=OM3+Ej9XjADXCUX<xN5hQuK?2o*xnB%w%u%k2>@GP-)5K3D=H|81qX5HSNY_gDphc?`OIF#^wRv$V#W3B{$Zy(q'
        'O}yo@l(pIv@!k?=5eZZW>JHXMjk%2f@Ic*-da81iQYe-+IAW3CLQzRS-_$q^#R%}qQrG6i4a%NId<*WXsc;k0Y9$b-3mrL#WbB08BhD=Vcp>hmMpbC3@(1K@'
        'RCLN)F4QC=qdku<8#%_PV{jlI_GEM7#x#d4T7ujfPT9{1`Gemuhs-(TlP25bFBgn}`6@fok=z_I5p&U<!Uee-<z(gv&E&fKIEXIp+o-IuXo9zmSm+$E2(Hgw'
        'lk314l+u18?&l_7#HXwvcDTAk=b6hjl}+SyOd8}2{nDL~`>aAaLF8+e55x5(o;kNeHK3p!j=eINjujQueHb3>3DS$B`t*6LYfqCvEReOQMOC;_GEsS&r0Fds'
        'lH(KgD28mrL~eupPZcp3e8yBKECkEZ&hwzRi%NZ?K*0IigH23@oLaS4J8yRF=}0P6{4hLN6!^l6`ZS5t7*PlAAqIszTTYP^_87N-`yDUXWr$mpR*y@JnIVmZ'
        '{9(~ZcI~}Vi&pL$D$=ZEQ)o|f;I|y;`O}TaA2tniXb0E@dI-HCXZXnv&~=Dglva<cfewQa1J9E>cw#WaRO(R^t=zpP34wg5;589%XMR?nhR82U$6Um*4@J|G'
        '!$cABikOlAaKIj8Z@E?EI$;mm>5k(jPGQT(fUp)f(F&Z~+!#G3A&RoP%GTxF-{V{s$O)Gl#|LGxN&eqr(j>ehXPlCA2^SmxMxmsMgf|sPY?!QJj*eU7#N2-`'
        '5rvzmN-jcties{e9Q@l)C*|PZkZUyOq(N?ltBNMy)c6#GQ<HBZZ<VUI$3hPga}Q6WDxkyeh>~6lJt*XI+@w@4)MFTGhp#DLEp0tr6Aj<X-YJ@RS2%or)5N<V'
        'V=-#tP4Eq}g(BWK))T~-Ichon@uE$|TTsh+vm*)z>OniD646%YsJE>mC>7!X2g86m;I)(wJ6~%N&Kr@p6ZJMpe-QI&SJpbVs^&QI8tMTy4pmtTWwG7Xa+>pe'
        'vA3PlP@Y8YDQt|!w4bmCo!on}iin%Zfi;9mGZvH>aEgQ{D&w?V{>i2$HNC)$X_$u(>Z`joGXHc}I}%pqG&v#nprA|Q-8&%<q0*iA5<xzedN3;G5cSlvIzSIv'
        'DkV;#pzOKGVtu5Cj^Gv?9jc3l6bJtX!4x3K(KOikC8Nf0uz1vt{`FxyZDi_*uF`)wWb-EWJ!ETAnftj3epBBwMJgo^mXe66CnZvLzmJ28&0*;>6xb>U?x174'
        'O6{l?6_IZ{7>8K3IVg~kq_kg<`)7%3p_$Ji6W0oj7SbU1?-lXLZkqyGPGOhh1$n^4QJLxmdF$<lLUvodAorF51rp?old)a%=-Z$c1*NtR%!3$;*_vxOG53c8'
        '*UGJmpdX-zWrh<J-5fJ9t&C(g%)NuaWp~SRmY$G%OmdP?H|m1if02#jUtV_#nGMOk1gRKpqetuyPTG8xiD<<}a-9k`R8N^wK}`IdoV&ST6VMXjRs@@fsBAc|'
        '2zIS4=Q>=FLywufAvtJI%)RNE1N~UUA{J|~4898@TJpX2`6>sxi#SRhO)yiFhT>Y&RVIUwddW#yW%4M{CKbUJ7-C>1ZIxZCXn7&-e>#zWBijEIac!w1(Nofr'
        '9OltM<y!#!fIM6bqO+47e=T&sRC21zaL{DC<x%8VPt;)|y$-ta6t$=Zl(d}7HpC4S_X~7C+>%FXyioU_O#bNB@=<pZP~5O(ee3dZF7<FqQRg$mF>0vOAifm('
        'Nt$#QvT&)ZHwWD+CPYoRljG=h%2K!F5o+-qp!;8z|D{y@3A!63VMcD&z0oD(;FF=sXUXwe=m9eh5}&Gah!KRQR@of090ib`%87YcN|A%qYNAXr6V=c4!rXr_'
        'u2^~dYoYsLN5ph<7wQgHfy(U394NJ~;)e91gMPT4(;&XF74uOr%N<&%{L(P@S#cu1m{HN6m<RDCsK4);bUW(M;@p`^cOhYhd+-F^Ndi^+ZX^U8p!*Ynwj?wy'
        '_%Qqe?;KgEj=ng!5n80TH=z7>qc-6=JVY8Pr&`sg+r{qGr^zZ7i&c9%kP2Ep43CDPSm`?+P5OuQ@`XZ8A<PXUWoW`d*n$e3J3gIU;}9jPur{`O{`O!FQ!U3='
        '?ajE|MU_$>CZ{-7_2H0l(rXWsN==;m1f2%EknOx(pwkewz+dAp&|}msxAa<)R?5B)8RQhR%e(SsNsLZ<Hz}}4x!S$<aG)kr+BHdVat_H-U8sj-(=3u8JN-mG'
        '1TJvb#0&Hgf@+<J$_2Vt)KGg<`zWa|RZOfrp-pM>O;T~o%$=jcF08xyGz@<TQFHkg$(L(ZuEG;^KU|TrEi3X()fOmC7wSPjm0M$Dk2Kgr%sN40Ba)QJV92w?'
        'Vuul<Y+O{67!^@~<B#Q~NO)rd>`9aGikO9}NqC_f5fPcGgv0qDiFm%+qH2*07B197)P`JN*}gHzl^pj$gvHdZ+F`csP~@D~B)rwJibav|+T`rRS+-4rZ>_Y~'
        'RKjtp??h4Om_4~*>B8K<SIhN{>B2ndsFXZy<fknR_poR*VvD4x33%Nxb2d%Dsr3mnN)d1ZaH98U0*+IipFIV9Sj$RAc)4H?syWW0TINel0>I6cFh^avctnAP'
        '*@4wDNqwhqjdE*=QgLf#kmoB+>I21u=PQl9QD|p1UFm=$73rMrY0)iWbM>E)hp^%%`q)mbvKeNoWNgu0nEQt-DQuBa^)%WTqNRCjG4E@oC#esOL408Dg$#2;'
        '6#r|X2UyhC&-GmB!CEG^66?9n+hAiQ>TX44p}BWtTj%LQ%l+?o?F;i@D^o6v8bM@n`j7O?5mrSKGhXsKWMfr|S?v_g%dPEZ|AzbFw83`vVYHTzrpB+9iMMSq'
        'mtcSv3Q|Q1Q1*_7Bo}^$QHe<(`b-+JmoSZ^DB5t5%U~}N>YyYnExLUFX<a;WW1G8dG!eJPebPW9O)*}e`}ZQE<+DFQ_jX5Pin#5>Jed1(bCIupLf!^*3A;F7'
        'ko#Zu@Hxa#n?i<p)GA?}kYjHd(2$NsF0i>=&)BL2v^+t=19U$OmyE>JbESu+ge;PshB|Vwr3-Z)>?I82dZF$=ij!@yyZuDnJIWvhwrW_@l_r_@<|qnzpzeo3'
        '?YI}Ibu~JxaLbE+rHD5ntwiYR5bt3zcdoW_p{|4cVjAz7coWk~*=uX<k7`(R(3LAd_T~w?6C;BDL_sdly$RW(AhLfTJ#E9rBBBKqf4<UkDTx4!pw726<!UHr'
        'HODLxOtvjWqT5QRL4uEBSPJO&+M6QZg*cvXFV;Z!b7v|Hq<n$yHxJ3#qG8E9%UQm~(P8BvtDQ?d2rzpG-o}A?F!(dAW5Olhb&%lPo<32BL4xJQv%6pqxG2rx'
        '<6OW=pS+QuH(lx?NAHbnz!P-;aDYG~+P9}%eHikph-p<0*#mVQB>3pLte~dy08h`?8VQycb{gnR!dJdP52&HB;1!*t_E<&bLfy+~fIuTE#)-QB=~fzDwj4HH'
        'E(2;RfQq86>}twpli_@VP7@K9yI7O(EZ1plx%drr8AMn<3SP#!gojFx)=iP{;$hH;E<IoD0<R*=S$D$j)+-aUEmVTr$YkkNtU?)3F{+$`y9J|DaLRF(Al_1)'
        '_`sb9DTYWI!hE$UMThOA!G=RaNKJuF-PCPUR$KPoMlb6Nc0asPzAt<jeo40nSOFMga<8Nq2koBrp4)Z}j+|Qg&aLj!>{)L3oRmSbGv)F5Ans6-jHZJvms+et'
        '*~}Zwa0cs;oh-L!tJYD600wTG<{F}U#gIS_6^Q<g2i(Crgv^$s0ynXA>a%2L%Bs(w4fK3Z>a!FFN-!K6<UCl0go}!Tcx!2Q@j^TX-ze!udn`FRhb&nNt-=6T'
        '-b>7v8*cphBFZk>bJj#B(D8j!o`vmCEx0LQF$<~PuxWr>%3ZzykD)i}xup~EphOWV&tf}yO3?QC9CDh#$E_MBl8WU}(BxL`r=Sdq4NRJ}BGh6u5hijPVnnOd'
        '3vrr+-Jk)VhzFZ06T#0X;vsmOV6eqjphmuXoFo;K4?9OJdPpq0COuA+cnVu7i|i<?9TdowR6Dn8Qcch;(PDZg)e!3`)qEiyf-!Un*!+dKk57@_OFswV7h}SM'
        'r{l45B9dB7nzVwLf>vqQPOjQA?LM4bbrLh)QH1AW4e!&-Do(|kIy*N^mgyQ-@_IMY><_?Uh(1wF!eMW1eV0QdmycOA!QKKjo3yj5v_!k833jI7NDP`_<3}$f'
        '-OL5MHS{c50Zm?S+{1j8t0Uo(Oy>i0e~Y(nf(Z?YhB{-uJ4LliRxqP#q9o7PIkzP1kd<|gje`qAVYbeJ@~@&gDUcI2u4u8*AP?#{C0c2UePABqganDUILBNn'
        'Q3*1i8nvsRx}a#1gMDC*(}ahp?B>`QxZzsnL3p>;Na=(;V5XZ@j`L+M^gb`NsGf;-X$e^<uye%3Bb=WjF7#ld7Asw##f1DgPh2H}<>(|$7T~CX6TxyE!#R_>'
        '+`oR{F57dJogIhNMWWC*Z1a|+GUSSu+&Y4b0nviJ{fA45vXeCCEA%ECH0V~3ncf@Fkb9%P_?;HQ8;Y)@R79^M7u-@}lkFbnS{Up=&sD0RuE>)27wZ1ah+xrQ'
        '=|tTR=hhW`(@;AKPwp4$GBJp<9MmW3er_=*AOonVNx7iR;(^-tmH`0(95jxKQhSfOS=RAFJ-9N+J*VdIfqJlqXbVoWpaXRn>>=D~{(_wbgD4%H^%U6bggsoa'
        'V~>m4dDKriVD|<OAplqBsB<OthVH$Q&og9u5W$l3>O!3c8Kyu)P}Z6dR-);`T*6xjt2j-<31MLb&euBA-%(COMZz;XH`0uJj+!Hl_Pqz{{)4s#G#Nj4l(iXF'
        'D;=G|w>fGeSn^<1B;2<y*A#l6E;S)6vK&s-VG!YVDrgeU&fRvepl(h2XyALG&OPcBTY=~~YS}jB)@V3X1kZUC;l0&GKVkP@g(wyYohR&JHEFF%IC3uGRLv$K'
        'WiH|DT<Xv%sHrYb2j8iLXX?=9*59<D?mtSTFQwZq)cuQv<`Zk6MaA!fokh0YjVda05zi=oxHpx>-deS%tcf^6oY5twu(RBIq&O-fP9Zwd50%9h5#u;h7CXZM'
        'qD=V-yC3$U`2ai@OdR|(v{ubU+t(BVm5H4q;mELDyUJQ;Y``SnRRJAfA`}%gw8B=jVhS3k3c>FabU!&AOy#i?bZ_@2Bs?dFf+q%d8AMpjtz48NoZz!)!skl&'
        'F%Rx=E=^6sMe&i<DD^}=h%l_em^2A*eigAj<`SM=OFyp{YTu(yv`h|j)bPux-+PVv7y07E!lyb2&8f@Y*SVpKTx%_M4R1rl8~3{UG`D=N>eHlU9+9W%(~&?-'
        'RG+3c&|aH4U-&D7kx1DGdRK_p4^bMrrL>*{v=tm;!gTl)xz}E-l5@9x7#<8Jx#g)IcMR{7yv&r;hokK0TD6C%43vGmFpowe-1ekkCgrYm9cY-#B;bbQgzCO-'
        'h=i0@?anK&MSTNQIt3G2Dm{$n4~IgFUiD!wioN4rX^{89M07OUI1mrED-C+(5)K#UG>Nw*vHwoY{e44}yrNrRW0uiRwL`>>ntYOGm1ER|2s2TXN$qJz9C5FT'
        'bW@WTooc?)IOTKeJ1~>(BVddHI$P<|XrHNGpa*RY>Y7-$5nibuy#aVv<g;pvN#A3a6-kg!jmt=p?gAA+G%5u%>2|Fp%T&6Fwq<e?=9p94&==-@?&PUrw4Ipy'
        'KpyG6RHI9x1dJs@MSg25*QI<Bv6dUVek$H%z@koF;yuKR$+iodCf+SxEDEY3-i`Mey&~T72ecV-*GdntGbvo|f*psbQzf7Rn_cYwG|KPR*!7BdZ|$N}4l+uD'
        'wxs2`coQxzSvklG{&cQ8MZD?p*`luVrG|Uia-^o1MgEAXT$l${O@5j(Vva)ngT_xYd0LfBA<HOj9;ybJTx&9b=a8wrFVdkv4ts5&&UNlZ5KaefthsoT62teb'
        '8fJ7YALf{|Xdh%xkwjQi-)Y{XBaz0ci8sOGoxGj7ct<$6Vzi#HhhTB84cC07VRh`}+8wBSpAN)Hia*SyJ9F)bv7ArTgI!4iuI$?rcK>uCgE3=kh*9nR$9d{t'
        'DB_9`eRSW%J{Y_=IPyx<&o`E!N02EFDhE%kEz71yKrT9^t>qt59IZflT#03}lXIQ=phQlU4NO6WEI51Tk623-@F7VQcFFMdg5PP#3|p8El)VPMx1PyzSx_k;'
        'jW!}_T$>7;y7ZhobJ)bS(B3uJ<UYi3!QKXYX@@kU!gdt#i5KkNaHup@P8w<=YMcO5)QK*7RNI4amU<V9DCnMO?ghHHNnk@#U;YF=cz38~$0E-`6WSsl?*yF('
        'bBQuO`2yYlwvVDDg`%PMEv@K6oqKy|Cnn<NsOk788dQwbwB+XRQIm@<r`L%(4<ek<J2eR>ytT<npQ!sU9&m(jRg-YHx4u1d)T#A>Y$Y}u>K+#{0#OMx)UE$g'
        'zEJmOHM|0%l`!=ED8RAtfs(e=VoL7KOE{Hp50iuJ?FPEfe-_bbjeDE|ny#^O*C+x`JX+3S1vIr>DHMEy?zUEHMZHkeW}u0k()C^ra}rBNmz7vAlwnX-+8<$I'
        'Wm7lhj~bOz%v96fV)n{H6Og8^u7a6JObcPn#2dkf1Epd1C^A98oFa9l<!9wQl=EtE^2s4aEr&RlZc><Tl^b*pn%J7CZ^}X=zlpkrbI`3ehS#JUgKeYH?G!Xw'
        'p|EOC(7lv!Qo$8ELH94_TOr7Tk6#YUex(y7K{uEXbI?Sm_Tm-L$Zw$!Zv)+DrjhYUp5dmU&eV^H8fyBs<HVaUb!as)g0j@fQwtI=+JU+srer8e#+D(U^fqpy'
        'OBl{x<@`p3E3J5^Yn>^lw}or1{UE{=go<U3nv#lg!fL1q#lsd-P}9-}%Wb~ak&>b47zgUTAI0jbA4Xr|q-#t7k!?W=A7RYCZ6!=U3=j5FCBmpa&HYaBQh7S#'
        'VTm7xhpb}slA=CMGPP@TVmS}`I@xD#VwF>W$ICs~2Rn&(8x+AvL}EycFPUES+N)JE?|jr=jT>I%{~8`bt9V$d`gCMNJ9StTf03a5!aYReHflwA6}Q-Pa-Ckd'
        '>m(Wng$chKjg^Nux?HrPi=MAmhB!J#Y}Ujf;brma(*fNisZWbAiW2KD-2IBd2#`DB!aamuNy4i^S??B)D|F&&xQAE<HwRvKnz;-~Lxs8rI0Cix#M6?ihO1eN'
        'oBFhzkfO#$Ma**}1-Ps&_g3jEm{iz_Dw|1zEh-yTf=}4}u;?Dpakv{>Q@|cJjuue}H8J*Nr>esawj6fURLV1~07~&_u*t@gn_iJ}Ibi91p}?jUD2y}>Hd(~z'
        'bO-Fg)`EZNc5cNy7Dp(asE2-H3Z@&Cl{MIYYvp(pA*WDi**6V#p(1bGl+B${++<NN+&ye6!K2pAVarW@E9j&L?0pDMQ4V0E@VKZMLy9|24^ekDAs2h5mE<{L'
        '=Rt}oaOX53mlN~WS{_eV8$u|}Ip%vCd!Kv|MaX3t{SD^+e6=%5Od#9kfZgi~v?bhI6$dvsNiz-TF>g=MV^Ddg*l;>Qmm#W5^ulc?=m9mR933p@G9GDb9C2yR'
        '7u#Xh$NfM(L>eo7FR7{CK<_>1+$jH3(20#pv>LL*Uh5cC=Ct#gfD=`wtA--r34*SC%(;LE3U$b_q^vX)kA&xJF5q+}%(PimR@&pqhfgY?$6+=uft(X|udRYQ'
        'G=9h~O2<bg*kw=Kf{mjKf=e1LM$Sx1GBiHp;PN0%fqr>D2038{1i9s;U{Q$9=mt9@WIClKxq*ux$WpXNqe6A{tvPVN!R3BRO<LuMLZus2?nGY_Q57jD9CEL('
        'dy>sIS_V;MXfUtn<$|4{;U@d9dKI^CSt%Fp{%Jy9j^4BiZo*PnSqJVkSWuDD@E7i0E<($@Od4)t26C<`xFbc1Bm8|wi|D};!GX?JI&lv&SzB7lg?n&(q$GMr'
        'zHkqQV+&1H4R=7zq`l99yFWohJ-<<i^~Bvz?nu$7{=%Jm+@V!lym0p>7B%bWekH~s#iIwyF}BPUP0k5?aUm(|9b0T_*W{eQ7j-BVIY$+YcmfpM^xxs|J8;(?'
        'Sj&|Q8g2^LWrS^tTddtoaRWJ=T&`}|M3g+019aDLN8FASu%EBDr~7FQ3T|}46h(ud%6SuH>eniAPN`zLcF*NJ5^wP2YaF=yr;BUdb1vNd)9ApW6FEMR%rW>l'
        'c07+xTW?P~M=P;4-QO;WwpaFRy$3lynV54ir(7}Gi?ZBwW5P~VVCT}>=P1i9mxtgYFZqDoNn)hJZR?o<d3@+>k|-KayiZ$hC)-=D5@or!t@+2b?OjVN-0n5p'
        'Bo7mDn2R|D7<ZamDY!*Xm02&`{p9$5sL62R?)@|JC*<ggircs?!-BRvTBj^GO~vS(eZn5LZ-7=%ujP(|7`NuF^@JS<F~$R#H7Sp@*OGOaOL?TH2A9-)x#ia1'
        'XaRh|?!T!M&7tK)Q&7&8QI6$Qs~>LfIFaMMF<%?*Fvu~=X1ta=4RRc5AeuDXsKHxMar>h(gN9q=Sd2v#H@Px=^aFP{ELUJ@lb^#cX(Vy52?`aUD#yl<e@Li<'
        '%F@d4My1254pS)^yIdL0IAEeWoEk$(9d6}>aubq3=j0*Sfr3ogDTngV8zjveOz$%eoxQgjh<3;+eEsy`4WLS1P=~qkNg7p#QC&q@(uUbO6kbz?<rpLv>w-Om'
        'X7TlrP&I{}nmd?-V+K1BXqU5uVn(=W#y~qko}j&1-W@r%Dr_7uK^<o2P<l-nme(R3OIvM6<O^NufSre2RV<Z!!5%{%p5W|-d(hxW-pI6UAPAesNIR*aNfl!}'
        'Fhv~>G<Vz8VL~~Dl3)t%&@yJV<=(K8L|Ep_O{|>?1t;uY$AU#l8rTVYh}zLiWy>DhS`N*AIdQ<aqDnFC-J&||W$qB7BIKzR#tOTNS|m*#)=<+Af(kZMAy2J%'
        'E5AEOo#>_#>WR8H>J!Bgs$3tU72}K>G7Jcg{B&N{i65kvtin#Tuko6YQ&zNY%8@442epoh2AgY-c6ul5!TgH6*?z$u0(X>}+_nq$5RcqiWUj!24P({@o)9dB'
        'xs0O?(^Bt(J%*lJ!7vRr*MQqJ8PBbFfYVl6X1xivxr|dv9Q8|CY%E<Oa~J9{9*OA&A&tz9F!;4vk<6G+)PolxZq2!Lq8@W6AQrb;ld}^IN~vt%q`{^HRD#Ae'
        '74jfEXfG|n72HF>(y^T0pSZ_}q<nIE8ccCVXyE)NF48fXMeuUqC1tfU$y~HAm<u^owDaaQA&>MbuR&RD-`LpxTJ2tvP^6e)F5{67*173u4fSAhl1AF7Co|NM'
        '!gkbUmcxmN??;xdYi^L>Tbmt`?7o{vI@`WDw>z3`4_33t6i1ZoMYQA|0s%1!tXC?`xxvyQB1SvBAm_Gd0e&!}NV0WgD>jPtU`C~z!!Up+?Ro}IL>JshQrfUF'
        'hhZ*J-k-X)w2A0}9gSa3-2KXkNI8+W6ZK#`(h5p+G7UAgQK^<TM~yR}h$JegBOVrt(<rDZY37}ZntTXqi5#eVYk|T_k^Yq_#@_KQ@<_(NS5eamijH*$>R#Ae'
        'aa7929;hd-fR?*|fUbiHMR=uNp!>N|1os>+(ETu1sAvuv=zMf`nSu^mODW6pZWJkxgW*VlL|3(?ZpBf<et`}XM*!_&l%)=MS42dWrS>f$Eon>bC^AhB@>Ia('
        'oTO8>KVkP?hS2)mP|WDS-Ax_}0mzVKe-}AH2N9+=Ufy>_!kaZC@}j|}yG5aA(;RloNs~io3cJa$tc0@IvQW1Ib6~pIv{~cJoS;(=8rD@QbI>8T_QOQWJdHid'
        '#0#+FZ#qEtn=4SPgviHS!W}tjvh5q_L4Y&GQ;UKaHyP)_95F3Y<zvmoJG3S_Vs_3ECt44SfXxx3FyCl6fCrKU#C{!1WBF*y?8sk{i(gx23f6FvO+mvIi_I*Z'
        '3O8NW0&g%E?p9470h^;vH2jDc>e{1*HnoQfb$3dJmRT#GmF})oBp;+#t~|7)1GOK-7XtovF7>!+p^G7))3q)Ujy%rXhPnscQv8AfTJFQ!E{2S<)S>y-lLne}'
        'HPX>e(A|c|X>x1VIQfVDanMd+iYlF$w}}K3KAvNytX-n+%z=4W%a-8BK?~^NY05ZY5o@SnPSv6aIDLg~p>ZVUs3E4%CjCI&y&4TX2@zexFLB&u3L}a-NXzaV'
        'Y8t}FrMacG;VsJh7IheXQ$D9QESr&T_u8-=P?X!yhDpt)QXGxB!;mVFAQw3DjcL*{v}U1!Iek5e(N;Madb5dG9Y3o9gNW-s43BYh*Baw0!#QlNF|IO<wMb)J'
        'WmsOgm5V!Z59VTX>^T)TTwID~OmW8+Y_C-1*-IX6GD@JwM!=cl_IqoLs|=&2(im66ol9$stKkl{RgF7w4>7Ce*$Wr$F~$KSH($87A;>}2O1y9nK@LxmBI<c;'
        'm4f7hy|}mDxSAlR+Ir(^f-J`<y>XRcydG87Q;~CuXq{hWvfgoTl-#PWH^KItHQWT-cT%&axM>tcy6GOF*48oD4x<b!bq*|0H#m50z43d5>{Z<O_UJ4>$GtUH'
        '?yljkRNJ97<5bRLIa2a3+=F34qhxvX#62jhv}U6H0ld!Q2e(IR-ElS8E>osU+1_!-x0g3f%&9cG=MTr)U|iEOf_UE?cHYB{<ZuOcqDL2sk^-9~s2u08BP|Z`'
        'S7y0F-N*+JlSVdwR#qDqE@V-4wW&C|M{Rc(?t;y0QV!KLQwVb|<q66>9Z9BAE*b=vTvlL{c1is8guP8-kO@{wDioj@azggz4N52MF?E8gfZAsb_K-S(BL-DU'
        'S#81<o|T!dHg#=wDqS70`{ksSJsgWUYRn!C%>#8FB9L;dKuejTChO<cYCzVF)@gBwIEx9KlP2Stwh?kmDyS(-yupSzP!Fq_T940NK}~Kyg;J)d8&9+Diin53'
        ')zFY#f1vI)UYf<xapFYXTNqTXbRtNRO2Go)<9v6tm%I@@!#^S--%AuFwWz2i#)??mV`vz*rzlnQh6}^8wUTjUtK$Ld?a|P}UpvQQDPhQGqZZ?hssxFW{&5%<'
        'O&wh^?);UZG8J_T$xzx89Z7~pQpCt_t#_NqgD778Z6HP!<)jtVM885Q3TmQXR6N&Er$}bTg}M$V6xrtSLOoc9*dlZgJW%()4N*_T=0aTtYl7yiUO^qGg(t#B'
        '!RtB*tIQ}G?xumJa|AT<1N7kPY4QB5fhPDxK8XgpWpq{*bl6+>Ol_%27ssi2fG)j_L>sB#4$!&xkkh&dJ&<l9JASYp7`-FpepD8l=oe|OiikIZrc_PDW6S8='
        'H4#UKn_e)--Re0~=HbA-^|)yzRl<e4AKpk+m3wfGo6;>e`Ql0RX9638_k(6NNp7QtI}AcxTQ^i?xharVDC#?3ZW1sW8Fen>2r<2n=Q8f0kwJ)?$v8!>Z>_`d'
        '0lJrk($b>J1-iGkGfrT<cS-E-eX!M|=;d@nRTi82Xd9s#1+{!|+P%*gyGgNtt%{ICB6FmZ&xO2|5)-XK!%em)-lXYblM-_fnx?o3|A;!odC9Rlc!fO70~+zn'
        'h1@kWtt1V%+|HEz)o{}Si0(&oA+MB1lv_#>^1O-eOs(QM?t~whg!%(_|J4YxG!^;4-9IhI-7Uyb>PSd(le3t%GDSJbMT`qA0jnbA2r>@rsg%<UO5l_eb^k0j'
        'oSfvElymPkLeqS;AsrP`q7~F)q-|llQ1?&MF>|Lcr5LC~Mbz^w-nGR>it%A9LQdkpsDWOCE!TvI>3+iQVZly@&ooC(lqK+fQyG^Zqpr16*4jImxOApGQ1`Ii'
        '5%<1^<4fFlw1y(wUFC=`!wXTA?`X$59o=AO1#Ps3*4RQB&3o%?p^P?z(QBjBC6Y^&$4P&vLwKX5Y8~CEhaNd3dXVI}(Z*+_@x?~=p&4uY=}BNxl<lGpmsV_4'
        '9nQHmxX^~vQQT4+4q_&V{eR&uLy)7TYN@#6#-34d2cqj@UF_ryqUR6Mb@b$Xz1m<XCsD$qIxJ=ng$%Uec+|JlhDANPQ6TZeJ!GwhmaKK*PD7YuW7k}`2Yr=J'
        '^0*fc+(Vdy03jVScernZ0Z@>&S~W2i8=i*LiWndDEtOHxxNi7U6(MiswM4<6FLt0okE2$u0$TRwhI8QnJ;XW4y%rPW1l>QKX&Kf|XTk;jn~|#J(yj?{Y?Oa>'
        '*b^nmn<nD~G6?u<u*nH*9O9{r*Ot!iG}y3Bw^CKu5ieFcVfO|5LTc@r_RZnb891Ghk{SDl!*Y;u`EEDrk7~H73!OfkX<-oJ3W-O>-SXLkvbO_ej3J|*xcjFQ'
        '9D!0U+=ISaTTO%u_dW?+Q7T^!O%a)WkmH>Mm7s{ZoOl^lhqkw=O<ML{6Z6{g*^{>3jd6+|J6~@xYj6$B#XQghku13Ra)*H8#ljr0_aO`kQC)t#xK<sthYk4<'
        '|Jz*5E1e<vS_kZ5J?YR}X(Ta+jk}c!#|mtZdPLB9D&}-Sr1PqR+ha{~e;&98tBWp8m;zJWzBMmRuq!hf{~*V7rIaK0#69Fpgsqh*Rm7ZH#&|UqF^`of|E?@I'
        'wL5^TNI8tno%41o<-tL+!+X$Rr(Rzr8&b^N6Lmk_vi)5VjS-?zDj(;-3$oI;;Ak0(01YvD`p8hjuh2Khm%$A{$hD9bg?n{aII65V(ub(zS4Nea675H2LbmBX'
        '7*Om}vJ2&>hmbx=v^U3x$rR_=1_LU!in_a}f<x$?*}j#?+vqh%Va9F1-DE0UxCg_L1b6Q*+=KfAAO7Yq-2HEp{E;~!58T_tgxX0wIdJz2FPdVj!mi<Vt){Mq'
        'n>cplxdZoLEwp@tLVhp>xQ7KL<eH;~o2rdCo=)8To0I-QV`mLFHdJ&PZds%o?|0zt-;4kPwa!o2y{NS+c}+W+!}cV-Y!~eA&D`EPI2Y<|;~E;aB5`VpM$E;W'
        'Fjx_NPZ9G()0P@EF^|+9N>zi+Ps^Gru!&+PGC!tLPPbjUvS_eLdY0?vg55t&Cl98e++H23fl(hv&c-b$tDRc)Te(jT*kusomieC)DMySeaf`W>6U7#jO<8V7'
        'sWDQY=29-V;7<9q3wQ2uyOtEG;C2~fFTxy3FcgRNB-JQJZMg$w*YRgfmz&ZD1a!3J_FF4{f5PtHY@>{A3;s=)yK*$hi8_~Z9%`A?C+z;KWJtcXUa<S8Qwtut'
        'B7!`m9{N^7E$-@KlV?uweY)69iUYZ-b0Oa{VGBBt&rx$Sq@<z_M<%s~8cR=9mJ@ZiAcBdc$#A0Xlj+dC(YY!vAUDu(<;PuPmua{mqeI1?3%Se-T~!luC<}B&'
        'R5mx=JjkV1gq%Z*a`tl}7unu$@T<5pt&-z~yZ>tRe9vf$^j9BjV9LgkQKzjp%p2G*%6b<{Rk(bucNoN2>@{jK&e!`qwN%_VC}WvQxr1g)V&#dtf0jaTj+S@_'
        '>K>NtAObQUKFUk{c#+;e6k^#k#a!GNsPuHdREA|E!cSC(E7{+hI$S~{{%XV6kI<x)Vd@phNlP24Z76m?z7|S*#tH1kv`0r(4o4M#9I`{=E=g(d4;9o@VcFH;'
        '${8Cz3=i&rtx#S{8%{|6rVdB3@TmBApdRfBQu(mprmzXNqtBnPhjdQZrn?g(k^t8bU~0wHNpqaPS*f)ZBhg?J4|M9V7;iL!x`qd{c%%7GQWl$<TbTSOYCps}'
        '<a{sbf*pI6b(hOLh7)!_N`+W{7y$Cw2h<{Glp;}NA-hb!F;#}Cnp@T3Ky8`5XsAi!i`#syDXk!Pbx}mzH?Aq&H;%O)B6cw}J>f(>*e8zYZKBUlN~8A$!)vGX'
        'vVxi<Z?6sqdg8@R6LEQ)8}1VYHW|y15Ea<6H*sOiMVu~#a_uAyb}qzkivrspU1{hXlETngh-?r!o~yP2pc>TeI?e|Fh>NW-qlVhGLS)*;Zd6mzIyKbU-&%K%'
        '1NES$w~AKVg}My!SBEirp&lY~<X-HBBCn!rj3+To@j{r3I4&3JGAbLpg`LUvRu)?}771mVjKej>!8qU9(6M3mX^VYyrg0bS{?)jDB1K;g*n^SnsWwYFUopPY'
        'U@tblmpnRO?X9)Fi(Y|^-Ui?DggqFWjs4pS0swmy;@s5m6ZYUd5FG@y?tne$>12CRYWalSAExYG6oM1>U~L{OAu)$5l0K$SP;4h^QZBma4eqZZ<+-tccTLLa'
        'peU%W<sKujA}qU~?`=M+tk<pxIodA8O2P?yP}Ak^<JlATU`>*fN!=+iSLHuG&W%UD+pU$*Zp})2>a=gA<C18#IW(?)|B8D{8-v7>h8#v5s}PV$maALt{j1Fl'
        'u#?n9OW?sfOBo>aC5SHaf%|M8mv&46%1GBp=)6~`TX{ALI>@_^7H!CMFe}8pwm8t6vHdu_RM@#Cj%l!|y-LEu0edhrNKA22gPn1$RIkE@=U3eYyGPxMvu!GB'
        'VoC%?rl>g*xl9P+(_5ts^4QYG6x6NsYAzb;0%b1c3-#dpz_9{<@<83MCWR|2d2LhFw5=y5bfO;YBO*$2Q=X{%r(G+@ndYeX9V%*sIY&Hiu==RHN|z@^#A$~}'
        '-6mzN6MmJW-t%m&Q3E-aPSgWzVhChN&KKJgQ4(WWTWnAJwsOJ#%U9dCor+dz4ja3WZiuaX+0a(m<<^v0Oicwen`fg$U;{l!uw4A2yeca#cQfH21+tv7v<{j>'
        'Cc}>Mz8B)!A%@W3dR;ff-Lo~4?3t#BcT#+|L;)0-tb=SP{3*U@vQ4eW?6bDYO?v4`d_W$SG2`l?{!)XSdg-OegHvRCgUz2e1#<KA&{TT{nX;acv`)y~qa-TO'
        '9z#qN`iqW&OJkbil%t#eQ270{MHU$dba|g`XL6;el)BHwn#MG63Fcyrroc9yBNn5J5~(NRZj>wq?1K|=w+vCVbhnY!-sl;F)cRI%X^MA;OeuQJHkauQB3$Fy'
        '%oe!vyTruj3)~zMPJt`dR;pnx(>v5a_!KAHZek?55Yay1c3(LVXM)g)H5ocPZl@6;or{#!l?yCwexJjo$vvId=Ww}LDJXWp?SHog1tGaj1v=)V>8*lS<k=&U'
        'Q@l7OWr<I`-DehM;YMeZ^JBb-E8959a>(IM^kcxC6QLGmR6gC_s(sH#>(-*S%BXB7dfF?anO1n4HX89*i%yp)Nf?KiPas2&1j|;XIgU{{()*k&Jx<9XA;mS;'
        'MNod4;^`%7qcydFtp?eXN~VocH4>tU0vT(KS5_dComb-pd5A={0D8C}_ov`dw3&hA$E;FHrwcL-vLlb|8Xb%^%KvXs9j0U?jSrRKNLu#pF4TjC%f-=Z3eHit'
        '@OipW4=QMArO+<agXT?Rv07@PA=Z#B;tQ@}QHd1!jbxH(qlvJh(?$b1*_6XnK$Du6t0vu!LQSHI&86EBJFlC+K=;=r`5atJbI?><hv`qnqPh<bBuu~7tyvM_'
        'LLC5YG?0^BlP2Jv)I8c$O;I}-q_U$m0ha;lpv?u`$<5RP&?o3Y1%(0Uw+nRtG~By=57Zmv)Q*EQ!;4X`on$Zvs#i}kM`B*`ihw)p33{JvsGS^iB`c`Q=3Dq#'
        'Lrtf`R+D&+I@0+jU8si;l-pX^Wh1m6hCFsp*UG$UBJL<uutjaLu_rL^6cL9&nq1XHoMxrOpA`|O{s*<S=ORuX(M^8g!aW$pPz}YXZMb{&x^);9h0)W~a%e~8'
        '_N{R-{E2#4P3i*E*5^Pycme`>E3JUXY_Ua8BK&-Uj)M$0!?c{B$3Utml@#kcKo2T-Xmz>6x!C<DgS-YCXbPJ$!&LMkv5nGe!&=j|Qa*+v;-dB6iu}hMwQTAZ'
        'd_GZ+*#Mc&-q%tOVRIZDu__ze`BtCIDIzZF385;AC^gi*`Irbz*9&!TFh?p<z`~@m&;F4uDr7-WVGATXk($Aifg`ly`r2u4-hVp+T9K?l!QMT)lZn(QaCBAd'
        'ndv)i%wQEJd|Q1(6C!9NZ;6Ig@N;%*bttXeI5}RTmGqXNYoTk`I>qH)od>O4s&YEC)+IwYpSnH-d}nZXxM!_f<^(NaERlT;ZKRUcrlF<eFl{^=THo6VTT6Sq'
        ';C9bKzN)Tja77KE^3(~pduMnD5nVRXY_m6uC@@P#_6)43^mMX0!Ped=qF|J}!1`|W=qX0~&N<kG!ta%}rLvtY&IPtNid^IpRlveG*m9bJ-DFARs-bNtc3ka6'
        'RSq9YB2Aa}=xZ31rKR9ap>gL-kn!}3<*I;%YE^fyfF(*7VG7Lzd2cKOk*hh_h_bOy!EUVvuA}rybVG?;eCN=`(+RfUdK=8?eVZ?Bq`zN?WiH3mu|q#P(e{EW'
        'KMUtzzOvK=j@uk8-Wj4PC)mFfMgl-Ly1ATa|MDwtg>*;iOH&vmxqkKFBqTRqTCyW}Rb^>KQXMUwrb~;3E($=NqTTk^CebNq<=kvc<Jr;@g{&;_9ITwGux?MV'
        '-G_p$FNaXx2x)c7)J{%B!5ujTi=@I&ou5$T3Q<;OD#rwhMcZ+C4%XASD$l_dsMk2pW^%ld`U2N&y0Tki>1Tg|?LI|py|$7FE3wP&O5a-;xz+iYqNO}Q$;#5o'
        '^2tHt&!z1g)gr5oTBc<VH&f9dC~Hf~i)a`cTr!lzN|>$fMn~CJSGsla`OC3DI1NWKxv#<XYsU$-f4FK>hc!|9$<J4|6<OGdva()wB|7vRDrc%3i*qrKjdzmg'
        'P)Tv5E!Y&QBRef#P`f7^fv@~DnqT5nBX5S@4>$nB(3Xv8E3F^qqm%>U%u`0U)&ox)r5s7#wNY}R>FzNfP2r%w6u4-8k(ibwO5jR9{RSCgNS18pX`%H8$pb@h'
        'dcU<U+U=M7<a0+Ab2<35VcHKvw^oKl_rFm(OBv3s!LT|^LVwOtgPmJjAQkp;vd&@e6tN8WH1^gjW^l#u%|f_dY)lExG=0#9DMxbF@|q1NLe@SgYaLtCeAYk{'
        '$_d*AdWdlzC+r2fw`?-@+<t-XqePJyriiJ-${mt{)2-D|m`iV=$)Yye{1I6jjV)QeDtKueMTu)=k==2`YIr?u#JqyH?m=v!ZH9M82ieI0t3)|_v~(aUMU~oC'
        'a9tfHf1f-@1#fJH|5UukIjaaYbWXWf=0d$wOR+$K1F!3E&=Oi%h8be|b5jdRK2_NVvXT=uLKbk-q&>9!c<t<JsR%jE<$0&!SuH_>OOBP?vI<<^XnPmjt&eMR'
        'ouw(<R9X?F3vRDtCfD>iDthl*7;M>=7O$OIEeBy&&a9nAXHb>r(o7!E9;zbEva)3UPNg}ET|yDCDcI18A6;O(C*g{r&rQL~_QG996H>az)jG*MD4~@O2W&Sr'
        '-OY&o&evAn^@amxzP5#4D56cAYg>D9Ev+i(0k@Z_#uAH^zyfd|9)u-E#QFr>o9<*tZ}|e;n}4mk2*NBH)}H#jgG9xQd@Zi;rL|J%=~~<#5l0HuR;IE{)r*ar'
        'c(T0QCN!g(ZC%1$RLj>^m$j#?$pN-Eh$t!&>KyFG{aNU)UMmIUKF&)<b+kr*71_;wAl~CrA`_l?Nf<Q#T-v>mNx1Fv^){kQ<gCQl`os6{PDC8DifVm5?`6X^'
        'PXlRD<>YMd+!9;P_>|<1Epj6EOg=f9TRTt6#?ua?n^{(YQn+F-5+d%sV1$;UiyB^3&)_b+gM~viEqCGVz6Sj;Wj9`UyJrgw-92k~J#MA_!n^f)e{17;;q43{'
        'IUgx~HpjbRzXsBDSf<`@vF$j;Ia}s<6NR*bh8KD)jb0ACorQ!qUeu8bZ|!YVh$CLZOM`papC{hV3JR_DO}_AMy)lDBYg6zN_~rmlh4^1r5>zCX0$NFt=YnH{'
        'nnP20#t$#*$c1+zu@r@!%QIvqD&x)NnOtDniO%s-lqiy+Gs9a+h7sN1!uywBvf}lXS8XlY>)>6Y0wQJF6uf~H0vyLPd2SM$$vK&=FS+bF#59-ZmIN#Yu7WpF'
        '1~goFyKPqYqw3Lof$5HQbOS#CccW-Ju+ijeiha-pD(R(tBcpk~z_C%Z(zU>~7g_Qaqax6BJ1b<#9DuuR=4hQR@;qPQ?I?Jp;H|BedYmtCr9Go)*%#jKOG46+'
        'qaWvQlB;JB*^NpsZZ6P>ER^E;0z1@e3PsKiEYZ#=!c4iuV}U!oN1-D{prM#%5y=a02MKj2i+m}7L$e9yfH@Ul8j$!cH+&gImYQP<UicHy2L-R__0%d<@Va)@'
        'xj9}^4qG*e>H5-;k$Q%6xT#(I;e^`>4$58H>WQ{j8Y&!|quRXe&%T&74SH{`e7Jy1FR`95?X|xB!<FKVaudx3nv6pVke+~J2ROATmIk=p{7G5g<}L{PbbTw?'
        '??;vS8D458$>s22^d;^yNAso~UjdEpLL39iWOFFP6hNn(qB4qxOfvp_lv*IsYooA{OVUOY-n9z(R;-j7hxk^aFK=<JVNXXK*`ZXnwz?$tj+_-@$y;?AU}`@('
        'Z4^y2#}A`@K(B@yH9qE}(2)JEjV9mPwkd!K$6~&mfO}0d6MEk-z`dqPu^dz`Say5oEpO@M969s1s-;!()bLUR-)W<nEQ$DGw2yM(Qp@SWoBAl1Xne9cPrQBX'
        'fWk#2nH_jjZ|AfE)hFIQ7D9;~>VrG<x<0suqFH>>Bvx#?J!zwf${JN0h5nISX6<x&9Tu)v<k?l(WjW5}nL7W3vJ|*<os@(Bgxl*~)IkrfW$f;KbH<&T_k_6='
        'xSqmt+Gyi_#7%+g>4Pq>GnZzFlS%Y=1uow0kmu4&t!kp98eS?^moUe>QT2`1WVB99eSA7nNaLq-u=Z)j#9=<1R+FeK?zAb~4aOv9_jL1at-@)k8eI6Rv=Bew'
        '_VFM3TcitZAI#cIyWeJLH!5U>Mq?o{toK2X<sX8wa~+p%u5(eA!zQ-2c=NS|CW)dq6=gaB;*Fc`TxhzoH;b~g6nGOo@B-ThyF}nbC!3<(sLt35*Y6>c#@9z>'
        '#YP~&I!D{MQ7)Wldr_5}H8md*E8ClZg$<PJT#(^pk(sBUg{m6K$ek>0AS^)7(ivD;QtX2ZY&YttzfU5ejO@OT?a>5pLnWQcF}d8ebtP<Qw?3wh3$`e0n|5OA'
        '^;+9BhMCD;pQFv>DaHBHo|PDjf|f{r$aA!ns^PTJqA-QnwdteWWu$V;B?!-><goXlRBDT)*1m?C*u61MZWq<<aGG@LxZG5z@>!Jq;ya<Nt@otp#&orILw}gs'
        'I-kiANg-7n5WS)gBdRrzp<P@zO5&q~f$al)<4)~u<*mum6TE#{ObSwoY;7ml-UcL1C$yr0GqiZ&+;*a^owi*Y8P$D&+Z(2oFH0I)+6?5Vp%wAL0yxq35^~gy'
        '@pHVD&Wz!x@JpMJ+FRnSJn$SZqzS_J7v6pWp`lVsat=6BxU6V^Q9>I-eFivkQ;DuJUEa_tT1N%0FPLKKg4-EA4yqJcGl6Q8172z($-bXTGvZoZy3qD!8UaI`'
        'B~!FSbz5KEIa;W2F)3(c%W%}t(zNra=sQCTQ<9S7Gqh!=|8T-lDmr`L0;b99Mj^84;*yd;>01SE>%>=g1uh>_KCvRr*i?z@XbRZ1o}JqqaKSYwZ>s>_Xg$o;'
        'KLZS>`BunPEU0{WBCoXYnggapJ2l<rfFXuZ7x@I-EieUYc&ig{7fTU|1CrAKhaF`^15C3{vf<`{Nf{+y@dVrrmsSCcoL<z>UOZwZ#Iq?&Oj|M0>GD*f>ET={'
        'mpEVGR)JD9`YB#qgR-|3ytL~sl(m@REhLQ+l$tGYL9I(^pTnhuBIR#=K8jF}GMi{jFyFznZx+qs!vc3JSX$8xWqn&YDXNst@zSA_CX92uoMyggcsW;qJI71n'
        '56;E|?_Unagf9%Wva(N82e)yJKHR>8z)~wC#OZBRC?iE)uL746;wjY=ZZ~tQ{@*CF4es6nf(#U+0vFeQX%!V`a2*A}-37OMG?4SZeHcwIaFp$^O>(3$@lJ{P'
        'K6)u1kWkY(n#R;xzbm6nHO@gB#fYOO)O?hhHx!?pkEV@hGX-4gm;uNYhM`AOPTW$Reo2{N+D}k`weQJ8gL-^B%I~%`kEo4qtthNEiXkUQvocEBdkxxXYNh<@'
        'g?9)QkV)w;ynXP4tWnw6Ctg1qH}cq?OQD2S?{x_2c7)E`TXmzgRfE+=Y4u7D%6v4#n=ENAbz3Xd6!#175Zwy2-o5a4a1-qkxB2oO){V@3!tJeqjaJt<G&bl!'
        'wYQwaTE;X{URqWjuBR%pB)@B;6lsE<qyWa@ShFI~uo^c2&k)Pmhd!R?3oHm*ft3qzZ$wb{Ku#<AfykEWeGj7j$oEu57I&mJN_8ejfO0C(5E@(hz!a~j@$ir}'
        'yyRL@yzE@zK0et>t9)4CKH5W}t#aY*qdn+znSxCeSLvM|v~=BmItqKEmMgntWqmzuHnVnML1dIM1uu;->1;4xUy1@cl7yz~TUx8<ZN9#cR^(FNFT8!Yj;ys1'
        'Dm^LSV)hbCY0|3U^{_^j1B>>OkdHOIqM_1GdA`0#Y)+eomm7U|3SRjTH*CN;Ub;Xaktg0EeiaY*AMGnsPYDpk73J1X*H<icEG~*dPVqv;mUDQHx77hWNE;J*'
        '=2F@D**RX+IfC>vd9Jj7K((E&Zxzi_&e8qC+s)i61vvW1^V37h1U#%#=NA(Bf?R}(JW~Ns^fG1tQaMeGYHfXG^<^{7_b((%tOR9!@zW%FPtDf1wi*H1&+!(R'
        'as+MA195A7l+UcmpPXLB=ba3=em#&O3fz(w-G_!M`494rnKngzMV_+5fa0)iEl|r~rqT+>lUD_8Aoe<c>sCWbpOfjknak15y?M4_k#s7uC))?c7p>PjLzF+e'
        'K?tY>=DXa-+Tun6c8(SkC-0kr76ueY?SZy8QAtjV8rY*njRH0wE!-8b_*}%EQou%%@$xnWTLK17ZC93@6n)Gc1Ba4;bFd_1an2rKduxH_c$M6PDco{&rqSRY'
        'o!c+CrMK8bQKDbp94@(d&RuZ3(a<cMa^dZMm!qWxB*;vzz9T)0xZ;9{^W~*49^KItyn%8`QNw$5Y*&_-OnN!c6ujgQ7MR$x<%RSjpGt!ZZwuA$fcuxDxwUem'
        '9+R9&IPOMyO%X5P3@-JuAdS!AQWQM|(g&w-TdhJ@FSvshN)5)OtS@vI`BoZWx$Y<=ajkC$m=bZx&jIJA+=)R`Q)?67pEn6xH7V;$HS{RP>Rg^-@k4Gs0e1(y'
        'Cl}8XqMNKQ5sQ$*94;BSWG*S|yHOu*iwa!&D^uie3YS*g1mP0-W3o?s9|L8Tws5U)=~oc7arafhODbOTiq7zIB~%Dv2j1KPj*#f0vcA+Tp#7QxI1-uPHNcU^'
        'YGDo-R?lq<aJ8Kqa-s?bRtq{z_pkR9z%0u8{{PK=TaRo>cGf!*{~>jrJWO{v?iV-n0BDd}V97%p$r5dq_Vt|f)Tt`!($j6r4`9R#2=N9I67mJfJb`#a;=zB0'
        'vB&>{?~9$8m9-**Nmn1Rr$>EG@5sy@U#t}?)>^SHrF4<)(3fE*G?CkIBU??CGp@iDvtn;i*2nGOh4KVt*7fkx+rXNKExfEP&TH1d`XY+qs{#|9lj?N%%HPh^'
        '39L;W$gIg_U5BM3Yk@(5IY1VpG)O$_MYIuncSW=RfLO8?BT*Qp-G*#SGv#=K{Cd=s(zP$67dXz6DaoQ5gn$|%Th>9~dX|3cj4EbN<<2PBg3Q_*WumY4y-_+^'
        'UFwZ`T@on_NDl>DBtw*-M8g6tik%c(W#a@!{<0b&R@2F-a2C$6JwTaVQF^0nvs$j#w^3<pu+M79-C@sQNb@o*FS}Tc()Iv5b{>mIz?G2`82Z};99h{@vn?@{'
        'W1KBnUPT+a=zD-oDJj#VAd?_$Z<HNYu}?aqj%&q0+cw<dv(6p*mMBZ6c{kz0Sd6SMx4}))k?yFbFmf&OW>^rg1a`+BT*sS`*k#yAM?z=Rrji_cgey%tw!4JR'
        ')`4r;5<4E@N|TN~B%mc6@k%{2xzY>s09YK5v6RSXjTt6r$V(-*RE2ihqaY(sU2l}P9lYLc)0Y{Hj#Y7*fZ2&MLRV?gH?aL3EB?3Xo0!Rulc-7G5KC$Nc!VqT'
        'u2Aj>AXK1K7+=K<(|+j+LRJ7{t%M_7dDF%Ima!+V6pjn9KnE{dx!c&o%XEHn*8#7*%t{P+&29QJ{^V+_GFt#k(+C?0+AsA6Xi&mp1Iw1g*baS})rSqy5myR_'
        'Iwsy`Xe=(ne{%;gIhHY5ZGMJ!%)rwQfql6o$UVFuAuC2V@iH8M5%iS7P@ttRh>3lqdXv5(vvjVdN!*|>(-;)1!MEY^F4_g#=I5Z;Nrkm$T5uWG?-;bv;%BB6'
        'm;QPOxY9l??V_M_AMi@Wn#U1jEawztBp{AJ$Do}9eMMk#U>*bbqeEY&RvDfwP5Sy0m}*Y+mG`eq2xY(a17Zo;l$(tng*DYw-di>(jCI0^#6r_VEYv+ZrXqu%'
        'Vxns#y~%F|8fPkv0a`1jqNH<$flvxIve7W3rSprm_OPyCPiI-&SE|W|Q7N#56jiFq(oqz~N$bFc7eDP8vCA%!j6-H4ETIQed1Uee#3Qt2E%jjLjb#&Zofzg_'
        'sS3>sAcmQCwVlJh5goXSHn2Lu6?nixEPi=FE46+q-wc6kqh%^O3$|@&#gyrJfxJ4R6<{^f4fPSM_+eLyLfa!+Ewy?&Ac57Ez6k=ZVm2~w|J!g`a7w2hTqY#r'
        'xb47IyjO`G;(7=W1ExB_mDUwqg@(;yTGX|rD75e4Wm9zJj(A@WvVmIQbsc|I(jMH(i!s&VWomG&%-@E~K6Jb~?Z9QXH_WWf%PhH(tnZMQ1>K<V_TXyzAVZtH'
        'Uem^9<idvc^-f^i0dqc$H*7%N;#YQP>fqIxS8l0;mo+HZcA|-wo<f%TZ{s!0fX%ss7uxC-W3QUzRgvX@O`E(fmmrVahU@5O%525$OM<jyS6-^94s}bFa%S$f'
        '(R%ukLWjD%wBSuoOH_FVp5W9tf|a{O(PP6>LT$K)-9z;euJ|(V2U*<Wh*u7i`V`!>I<#C4Rybl~(GFluM^cE*&C6>GDt-sN6(qLAgH&p=vn!_|iwHFVQ@f*d'
        'Z__sxM^b9i*D)I=Gp%7mE4~`&`Shh?zcZqkmZzJLy(bT7B_L+T(|gpUZ}DtrtvhH-J|GmO4Xpr+V;N&dumUSxNYJm^SlJUg_$FnYkK_t}geqplGMkAV%vC9x'
        'Ah#wnsLbiql~{TIW^|9T#i<>8lvS+0=3|Gl43mO}bU<4XkG4kakk+#mhmB3rvW*k=Kxo5twz!~PMlW!ev1JWNs$3{af|Xa4EDGv+qlziZu`{~GovPEQyyapV'
        'h3$>90=o~rQHV^+FPx5<{etA30n5fPbtBM0Ap-;rwxnkFh^Qh<UdljQi0fq9?`1N;mDZinE$-BvM(fyNb_wndvyday?#@~==_J60Y$K)<l~D`_#PXstP>pK?'
        '4$KDgELyKZ^0I44$SlwU-L(Ulr8HA-loe^L?v3)Eixy0K)Ug#C1Xl+xn^&dWBd`k8<2ra*HiD_T2fRk!+`%ewypmU}(UWRh4sxPHqQDSd-y1F0Tq*SMYW4{;'
        'N4(NHEqz~f2QNL^iB+r*c%?PunCh9@1ZJP1tHcv%1DxeWNMhVwP{r9J?*!Q}fC23t0>cDg<VAbbMwVW59RinzRcxQ!;%CeR$93${7v>#XO1A0CWR=o)uti_b'
        '9SXa)4cD`fO`w60O5gVCW|rQTp1`sU*Hte9OA?rENpw$Q!48HT?MN(NV#8Ubs!3m#ILlF=080ZxvuK;^Ay%bbS{pHalF*C5dCalXmDFL@yXy%ooVo0C(I&8h'
        'sqFkoU`h9bVZNv95IAPo9xVFa<Y%@RR&<FR;L6LnQ2M0x@G^3eS*ROcF^YFlzhUwn7_8>m%*q6+jh9*cNvAe_@hw)A@g2NiS=PsIGjwS#Y@=?Imz8W%X`9-F'
        't9YBt3WhDX2HI(9>e7Pi87NA3ora>w>TZ%_U0LQfeG_w8l0VV6!Lc#A&JJdLKh^vLU}?e^zqCEl*UGENur*ZdAok_vK^+h~X~i4X3_2nfqfjGRLz_vTka_-X'
        '>6xCf5bW^>?Gk#p^wt3J6*~c_#3CbdR8#QbOOe&uM0_4}{t`qJOWo@zl2+OB^NMXb*k+5@yh0B)EP}}nFZf}brPj~B!fc?OOtv!D+>u&3G7yigCgo^pIKz@g'
        'nb8z-TksOev&PE?H%c3aa*s7l3SJR#>KV<#J^=^7TH2xPw#ev@4Y3uNSScjfBVzGgx(HdquY=f^w5B8CBoKQVX7Pwve3xCK4ptpA@}jg-Sv<-&3Cu`wEVS<s'
        '7=rkU`=L!>=7Yc{KEaiEc^cykI^Y#A_NAh+>fvRmq0K$Kyf?}Dgjc-S6yq&0Q<;^wqhwmYwU#_kSRgLhWxj`)l|o$Xur%F-EL-0uFmsME)?sPt>5%jtz;t@E'
        'yJ(ZZ&=6@6r4C+}ozCoS&QxAgEmkb)Wo)F_;%KIXq*5583D_|rE%^@MQfS<|4qyfxQgv+uwybw)dw_Wb$wtx}V8J`AI_;P#cL4mFhL*wGOv1Lh6bOzL*Rpy;'
        '>g-`(u10f*#HFQSupOReg($-W`VFxd<-te?$pNv%#Hb`T5<ZaF2u$p=$(y1B<Rpe!2ie3EWU(Ub;mKs&z<xQkuw_&!lYpDs7_xzW*A9_^hlScYMCQrJGK*~@'
        'D_^4jPLPAZ<mn$xC&&U4D<Ow`Lj0PoEqm2iit!d=TSD};b=hfGe;Lw;RhwLABb!nl$@QqryO9(+e685^$WUY0AWP0=vrSfsJ3tmIl2{E{>l0?dBkWj{D9aC+'
        'y#Vc@(L(__f);DSRGP@<?d&<AY6)amuuZo?)6va_NKMdeC&b#7ZRy3*V=VCEkC-JPSrXaX6J|+BR=oB-GQ+eAIi3)U<z#9Cn}{|MTlUaq<k@lb0)JYdZ#~mJ'
        'XxUmk$(ue?ng<+5WdwstrF+0>Sb8T)_khl5iINY!QPy9l8=yVv8STs%CT8k{>N1Ef1QIoaZG+T1sgNsbwQNQwJSL0;Vb*%{t%1QyEK1lxt4rg6&M1TAlkSZM'
        'U)l!r&@$AS`cNA!EBoL~+|WwZk%c7;HvR#w^f$BpE8YFPRS`RccV1V_ZSIgSmW}~ExUMt|=)u*cUqENHbfO~jG~qJE(X$X)i?}Q-5mRas*O#tam{<!e^Rsyx'
        'MV596A{56bOI^mb_Xr)zY!%SiBP_{N8~`1#Y*3<f53FI>p=yIIh5DGp&?GI(p3&EKKwDjmFsw8m;YxiICKRM{xz}VJ4jEOzLgt~zthO`@=)r}m!dRO&T&6b$'
        'TC+{KtU?t{o3^Za#!fnI+ESI!x=C9{pCNUD16HATC6)wXS`$w;86v>~8C~JWD|T{X2dQPmVMj!51^U_|$}t9(z4{JFt2;@M9cNF6u*G9oDu}hfGPYg&CRkSZ'
        'ykZ0d%n6*CHJ>t<wkM&O*bseBLT&Z=LI*8lRGjH>F*D^O1w|Vy1#-@9E~ev?=IIfwyr$zdDa6zPuF$oZqooZr{#0`Xvl>!j{$HW2+?6aJl^9dl*t3om&q~j_'
        '78ghQ7Ywt28eB|IAsZDn2@844BC(+Z)tB(r)P~CZEFP#0sLqtyiRI`?)gT3`;Thc`Yboh~wP*vS7DM0X22^r5orFxmZ9`>|UY*)J%!@X~>fRet`NO3q1`~~%'
        'SWDr=(8j8HeX3ccgGsXKZK;_cL|~^`T}t1II3mY8B$e5s%xc+%7L#M6#L_&*SA&YT_Sm6;WiYZdSa^z;&hSdJG`f`*ODs9X>~xuQ5I5*HGJ~h&(CSnt1~SEh'
        '8Q5%p7hxUCANO9dZdKp~lCB^zr-f$6hF9>cW|%P(X`6s~b<g&l8(<|37Dj~Ve1dGG!9vwCbs@8Y5FHZ-$l}MD8qVO!17rc1nZv;}0b5?FF^7^dmYN0V1!BYc'
        'Z@z<={KpEX2gH(!P!u$DfdgV`tT0hpo$yK;vIIQapdIi^8qx=yRU5AhnU$;BczL77W(XTzF=$vVT~kG*dr<N$JH*G_X6TYOq-+N(3*oWp%K@t-9wdu$?ub<&'
        '1pzcB)<$aBq%m}mlHnk|+elqv&Tbp2W;qXXB*S)W&8pB75{qvgI9XVO#hDFJazHEK6kj$y>`gxAWtpMNxrLVJpJQ#+7Fu4U8Mdr$qGfb39a#mf7nxbGmwD}^'
        'j(A@WGE_@N2A8XPN+tfn*dAq>?LwK_q-?n;qwl?mm38bj!(Lig$!xqVJ?vQthtd<QaYQQtv6x5k1=eUy-rPM+w1%Y*a160Ra6Kuex;SotCe{)X;5u|wr2}n;'
        'u4J}cnnaMUa)sHOP$$>L$_N-{#~wJ@2|$~lr;WChxHGwl7TS=#Vhjs@wz2aVMGt%OcmRnxvt$+T)|z<fzh(jYCLcrK@dDf)cCFZ$hMrHH5nZ&KkLQ3^vW;Pd'
        'I}RN1%5Sqk8fkPuEQh%hN{tZRSP)|<SC2=o7eUgtxUgw|H!<^4(D|mMGNscV4~rHrL*Kn(IfM@0QsGY94t<$K!I-uVT2tDlH_@8XX26~XFYtzW7OF0p@LD^k'
        'R26BON`_K<lr;c@?~J<4dzjQ4O`gU6Poq^RY3V)D9rkqb)1!#Py#8(GF1oV!p!iDlo{fpM@k$QScT<v+$}6SC7Rr4?J>)WTJWO+lY4wb+XbiE(6ogf4$kRi`'
        'CaQ!cuX5NkCv3RtMWH$$+2*0b29=eLyi!KXxY|HtbKK5Km-?bnw`R&3Nz}wz_?Wj~n?s%jvY9u~B%Lj_gi?!iO!1=Ut_6?TeVBWJS7V^BgcSv$Cs()Qfx-Q@'
        '!=y}{&#pJhMp7pBMjhQz%w}%mWHwt?O`L|617j1XBKMjG87;jef%<ZV5z31NF<6ZPbH(aNT4i10Ihwr4qW#SwRx@Vae}heVs=|^vvZ=IW5(@?97Cd&^h{>JE'
        'Xysj#Wwg@<u^wiwrD0CW0j8}lUV>H`icjHld5OxZ(7r2hES*rHCvbSK>ev)GEUSmZz6qD5Ghp!d;PR5He6gk|&WL2p396|tTzGqRgeoi?Pkx9jfn`(uUdJks'
        'Ry73>Xv&rcJprUyI3*thkX$6283-O)G6<R|?_^yIY7FKIcJ&5T-j(4P&F%zKs=$sXOx|Eh1sDnz&ThshRg#j4q&(MK%&XXX%Gg*_lh@5`o8w#XEbm`gr>x1i'
        '(Xbi~aBS4n@_vl8_O76m<~3Bo(lu-&q(sSTPbxQ1TFagcF|ep{&6TVr?o10J4j7HI?#Qsx*yP<gl-eUqX;@S1A&{Dqo>!9)HXTa3Qu0}~C}~3pe>V+`h9Qg~'
        'XN}R87Or>~tLs`iOyA_cV)Wz{JASbzQmVHh=f+4`<}M^@1k(kH_s1L>-(;zuO!rpK_(YawmMV3i$Sh9y8BHl}&+beqi+7sRV$Oq~SeLZoLK9h8k{vx6H(C!f'
        'AVV{zn;wt`Rwf4X+YPKGpEGP&rB%V|A-3R@KuYZ=-@;f5+Or{3jj^<qW9Q{4OH#9vIZTv%!Y3>kW@|ys+3>v{Vw@Wjgds0Ny)wmTf!Q|kQTWq`)xcM3J;f$I'
        'RwB`+iO=$AjZJ)|%e&t2NwYv*l^cZywsILBHf*nlN-UITS1w=Sf}m&FrUovC=Ebetyu`)O-;Dj=z*XACvB6%Ai)Bg}ve3W<(~FgSnz&ffDy1eahCC^~;i`m<'
        'DIL{d5V4XX_ntKEN(WFjw65_ni<BOL20mXxlXVLpuTKnvU2A;4q+p-+oT~|>tZHFoLIV3XA2Eu}Y_w)pW5FoCshQ$u@sF>DB5MHC2hhN$ODuAeei-6%weV?X'
        'm9d##gGfwVGEHoBoq!BAUmDH6kx933vFr@%TQ+ckEWF)<z^#U$12N*bMK>0cSEWc?Q(n@p#^!19rYS}5=xVHoG~;_>6B~>_s2(T2lpuHqz*O)GA2Zf@rB(3p'
        'o1$Mm%utp#a=xC9E0?yuMLUMmGkc_kuT;6SE!yc=8b6o@zO62hKjDj#NIafY6Ccgu92)cko0KX>4Qx8H3WjP88OF{h|8mwfb`KkB5?^DcBvj^wXaghb21C)Q'
        '`BN7kKPx-??VVZxVcZdn;}%9$N*8TFs)LOgw^yb1YI_)JK1qBUz9c2lF{r`7PEDHCq$_KPcb&dBs!I#3-YCgz^l4P8m^}Kudl~libw`RX!_r_djwONsx%q8R'
        '&s!vArE&w^fLX>SZ{M>rN|wpz^ywIB59#8nl>_BMr?h&O1F3}aHwJjM!QP@BWQ=*H&%T4qg^~l%K;}x}-ykchz<OtjPo}J*#K<z1kU9@kx(*$fSZZ?U&6bJ)'
        'Zv~ITR$gt;WbO{rt^-q_uu5aWl<5B&D|a<-5-Y51G|$>DN32rYj=r=9b-J|_HnBdvO}*JN00nw;7ptMkoN9v8wli#X9Gl;>sRaEuQ2Jad6xJwd^Rl1r0cCYx'
        ';Yv?X*@=y2Qn`$f<+s^oml|_p>a39J8UtiQMk@H&U_%!0VmHhNSi_diF`o9HwB}R^B{veXVXH*;{j4yhT%4K}Cc}^u7N!bbVxpTjbp?-O-%S4^S*m*`#a?DL'
        'wRDNA?MW8K!7)a!fy~>|;<H9pij~*~GR76*z?R6Mnlf5X!FV?{i)Gc7DP*){8!|<ga20*RB!-nKG2snN+Lk_^H6|7$@ob~p+MleXUy47~$ml@B@@3Qfp5IEb'
        'SH1Gsf%&QwJ(9?n!jsr8w3<4j<`{P+2N?Df*x|6rHikNgVLu4lVr;|yz-(4kA)~(}Wk@tZGs7A<Y+xlZ8OuGXxc4O{8ZE|z8WU@mky;fd#-Ks-spwQR4IOIU'
        '3p^lU9R=Tn={Zb=xkAJA6Lt@;(3HYju0jJGmZePD2;)sI9fse~$ILu`@k-`X#?lVG!PSNhmuYVr;lDH`k(M1YlWSpzlq_ACa`8h+9@R|mr(@ZO=|E{`CB0N?'
        'u{FMzXrQwqxOktY4d-og(b>jf#z--yzd6}=1n+mn)~xXvCgj@_KA|hq$Ibd!S-9Y!wCCbVX4&}MFiKdV8~W1`pH$vi=L=^{R4r;~HVIQnoluI^@g+cvy|3D|'
        'RJPcj6;{QgKKTw-JZ435Q)5k;nW^c7RVwhMR1AY-C9#UW8fq#sZijt|kNCvm`4SJ7i0}0P@1$&~2aIw|yJwM0NhWC2Y$<x=&x%YeVW(>TjHM=wJJC;kFHm1)'
        'y0t`BqI3c;&*T6jzS#Dt!eqJS8v~Y^*Qqg(p-U(F!%~MFiS2M>jj7aq2|b<+MK4tiOw1`&p~l2;v5-t->hw7J)_`Vt`Nn{O28FW>1I_g=eo>YZF&pO!>ylT1'
        '8tQz-fuU%j4LMTsMqN*iu)8i(09r(WNY9M{!}cYiHBed!HU?NZ*{a3>bEpi?4Hufi!Lz!OD#g;}?qI_&)x%^<Ifc+73hYMP7+`XSRgD3<j8$w5sKgFzJ;}su'
        '8m2hZ-}9{ZRw}Agy92hAf#M>0kAV=7=chMmNe)xG{&t3SW=oHTgkeA%`ykfHcpI1MfxNYGsGid+1%7Vr4TgSDlr@)#m(RQ_YY>A402%{Kv&gYAz;LzbS_3>F'
        'bUl!9*g?&&p5w^Cl<Vire`Go*o?qZ~fsw)bHQ7}0hb&xEJ!TOx)_JJxJYD)&RsnWYG^)pu(XOnRsZ{H9=M8M8b=w~HY$;|~LZ~@Rqe($y)6%eD8DL%EVUSqR'
        'rV%#CtMbk}5=$(a?r>ziJ74`MEeFS(D|z3*8|)zJ>9P$b6Tbxx=%RrIXLJ=w$KqGE!r|GuuX@Z&J1kK(!Nl0<>aj0f%TzUQ#@W-YB(-Q3%Tm?68DU0mkyP}k'
        'j4OE`Qd;FiUoj5v=v4JMumYW}9{bXL%vAGcV|wN_ig~lTF(jTo&{S%q<yO|o`E%VtX)%9I9|0Cjewr6;7S@!UzhY!_Jh79L45G^okeo1cYqN2kZ{gRNVtv9R'
        'cvL%P+Xa36wvnnE>t(qLmoM=^oo_L9gUROXMc>dDj3@6_!UK%NJBaRnx6JjivZt$|Jsp`G+y=lljI8%7>7`f}E9CYJ8S_vKwc}KzznoPstUlqB_Jd`n6uYUk'
        'z759XT|~A24O4Vuwf`YEnKCT*k)kb{<o;(K2DX3<<7b=#qkZJ3aWpV7@q{Bv#Vua3c|@Ban#mdLmZ6%fV2Y$wL2hZy$_+~9kHM64Te*k!l4d4O2U%=fGxjAh'
        'k4WHR2`T0;wtp<JWd`q8+T6?jd~Ay$h|cb|j$sv@ok9mNR0A!|Hph@qx$?k&MLn=H1qQoh=KhJtEEVP0n5>OUvt&jVX&RcT7VLT<@wn2*rh`Y9giG}@{I)DC'
        '?O8mX;nD4l#z{cM)$-+F5(|shwD%udS%JM$=SS%y1TST&-?Gk0l8;FscEb}-S*V`%%YtaU3?5*41Jj%r+v5dl7h<}s+`$S7Qq7I5!JgzaGvl63HGB54t^8#S'
        '5XR<^4Rr&vs*b*RxjwA3YlD*5A{$ZoBx_1&malg8W6c~8=-hIeTdfc|O~!$T>M2`JTKSY2V>p&`)pCSAk8_(NV2&}<SwbqFnyBizW21l*di=u@9XL|tY;8%u'
        'tCqTy@UQxVGWDr?s@W`3J`KDAN%ARO6<|$?h`FaWnGOT8%m&U1ImKL(=&EI=V>@+tgm;}#Q9Gj{vM61urVL&*)l*HkwtVVJj9jUY+d6tmom(6&CjsDPlVhgI'
        'Rg2DGPSs-(C|9uGI-_ALRx9UDH7ClaE;4hYdJ2ugR6@rxeMIrL|A158-9VnOJ8{)8h$pM-%$4dByHdzn@kN|h1-pwBH?k5H15ccsD|pMvr-tPtSeHfKZ!lv='
        'SEqX@j#Yt&21RMj5t?`)RHNyQdRx@n&M1SJOn4bpRd6g8rT1l~G(e)O&X;M^Q;UtA6Ec@{?c}9<m`8V(1#&{UzOdR#4r88I^|+KO^!4LXRMl#$+uX!9Q>@Ky'
        'Iu<i;5mY=4S4szO8NGO?F6B6(n<sfpvD2u#$hly6%sZQv>ZtbY03BY2r4COqE{zCwG?eY2btz5ZrF)W0kSZT>X$B!cd2a0&CA4xpMpycUcjn2MVD|XPO_^q>'
        'mIU`QT$v>F6iG{iK6R;PP&@?t@<S4uEsY-}G#gl$$hRk_nQ_6^;8G9MEN2+nZ=&aq+$&8G&l;>!QK#$C<j%q}ElrEMPb@T5tSm86_5@`4`Zjnvx1nfsNW?bM'
        'tXCL1^C+22(wUiI?I}_CQ1dQd*3)G%cNP{r@v)Y!`celb_P7hGQ{}qROqd{F_W%{oP7>5)%2E&pre=vQcQSga*+shBOzaIaMB8|I*QHCf7YPLVlaJC?qa&LQ'
        '8pQnR;Ymu)pQ%VjN*v}(iABpLWmvL0qpd4TBbHh%((Mk73EE(9!_!f1WIb2SI721N(dm+3^!gdyhvLhb<=;djdM5M6+}qBscoVAo0!y<cbtle^%ec}uF?p}*'
        'Wg|0PQiinYZ~&8vnQGo1rJzc_H_EC&IHh}|jBm-+PAvrstE++1T{m}dv49%$aoej>a)c^+(CH*R>R4Nwg*Tlg>4R)%rrGLD_J+Qy?nzh#QJpT&YJ0=6wPci*'
        '9aZ2U7P&;Rb~vR}w6RtDNIGF;x%n#>rCs4!*Gv||Wz~qcRV!w%+NusRt6x@mm#_n>%%iI+Q;T8QQ6_(|>T+F*0fIT#=~~=FrlWvZ&wjwN1`uc#UZiD}5XfQ?'
        '()&*ROS)%Ee=g}8hs<+Tbi`Fvilh`^tD{ArcuJQET_R`rs=z1~kc(Ab1P;5((Z>E-@<Q=SRtC~~^Igc}lMPgZykZ3xIoCT^nE7L*&Iy4apW!&T3NjRd-LXU)'
        '&nr;_A8&vCr7PxBz5Z!dRuZIS?xbK<Xs|-p_gDT5SRH|7*|DfnYgk&1SNTms@syGkFg42?2$lJ&>Pf>u1(#KiVSR~$dMyZ8fkpH<p|kR3Zqjwlnj!M0rxcR&'
        'k`9?twOUi@z;!HJC8Wd^BMHPjqii6|o6Xc+c!pS{&_}^Ouv+pGD|6|d4MKOV5nu7Fnl2n8SFCm^rfOv;?^5OIHFa3JMC$&m*yM8`1zWbuQ<LU!<xpc2(OfO5'
        'bjcJqjhK{Da*MMvm)zl+(HK&%yDD82yOS@a-=+Gjm@U>*pA)MNhH52~c$7=oCpl@RUdu@*EzL(Nz*-tcj7;+v7`erSiqcHB3?H_Y@T3Q}Qg7K%TTnnTeo}NQ'
        'hK#d5^>is-waahNH6`B{OV{a2SO=CUm+o}-#qQ~+nc-)yazFdf`$A;Uh-enW9FrceFrmC^^vHV<+2nvNg?yAoPgV?e5}Ir(0-!y=Qn5_-V$GhtorK$p=}SiT'
        'p}We$CGG+?o0rd64W!aIAh$ww<G>mzz0;G`#)7YU4PD7dyT3kljE-dKB@CKD|2;$0^KwVlYx|p^jKQS6QdM2X$ovdh9=y^f|N8VV$9o!?RidxXycBg}02t`6'
        'Q~9D(S4CL{oZY=$ta2EjE=2n`SM73aDkOa&w#YB{!p~I{&(+z*Y|AhG|3?dJnSR?}j;G+e`@5U{^xgIF?eh5U*Io|9cRyQ}pT0Z&<h#4^ae4S=nXey~_xq2_'
        '*~tCF^3DG4`SJQo^>=>ds~_qg{P5+8KKtD5@-uwov+{@j3_tUHGdx`XM7{h~zY}wtm+5X^9x$(W``d4p+o!vS?=XSk=IQ|>w~tQ`&(qWOH^a^I^2KiXxIDaH'
        'Zl~{l#8;d?|M_V)r$;}Wmyg5k{Q2?4cMp6C-}(FH&F{Wh9`@^g8lLudw|M#Q9hYi&d|YNcz<ZbD9P!&X<%4DUPE()mKHlFfPs{as_i+8Re0vQn`$v52dYkyL'
        'zkPZXKlS)D;0wc4e(ietuuMNKuVV$z<7aO1u5Xs>5BtZm7`Ip-eDn@8E+4flIN?tIsdsk|`}h0X;pTe#?P<6lru`EZ@$P5mUt?eOU`;-<{=4Pdd$7g+>H4&)'
        '*W=yu?JU0-BIUuU3-G()=H~h^#hd-@g2k0@3NgYMIC*2=t<U(%X`0^*5Bp)fS+3{1k65DfZyE(-hpkIb*v8*krt&Is!^ivQr|omr@E(yVa@IO?IyBEdzdStL'
        'k*i*$8`u8*vaR{6eeioPTWI?XF`VtRcRfnH`q2Hu-8hW<8!r7va1qB}NmlU7;}f2G?s$FLx4-|{|7{-Tl6jan&7)-RDU)NkY%2DWskk>yB}IDg9sBET8sB9z'
        'a+k~~y=g|7k*Pi<&$~x=*>wCxJQLnFAI9KBR=$T(ZCtu+M&XhfS@XsjvBIvmP?LFi8!wzvyktt@ZERG$-x;c2Y1Mb(gwjP+Grx?Dn0)d2f6WP&f}(~+@L_zV'
        '3;8@>Bm{i;BvTAquoBZTqRSU9qE?qo(QETponmTEF|dr0(d=KZgS$|E>C0sLYftV)lZ?$tMi!S~YoY|j?Lu*{FO&DmrBAbv^jt8mII>IIr3Zn&>?C*{DE>Vb'
        'GO<AbOe9urw=b3Ef5{{-I~-p7+`iXJ!oFalaZ>CLci|*2JThLFFMInec_+#)k{&7~6Xq_Q<%P${>pR|yW*IuOWZkUH3`}hAO9_72$-??)pK6v&_e~7sW|^W3'
        'XL;FiWA*Du)bBUV%tTR}7{zHXoaSXm4pZbm8E1NyLDZftY4wE%qq*$ZG3=oGsa7*+b_mYOsC=nZHy55fZ1efam@{Taj{*Lj?S)h~7oI-se`-Dz*^|W<=S+k1'
        '7f$oC^GBDuy`SU=;#B}!v#?pJH|ElLUUmf8B)rVugY25s;;d0Nvv|d&^StmBDpvg`;ZN2hPF5xBb;7nk+wQ_Uw7=ay?S~sWRObD`RrBs!wc9`L*8R83tiISi'
        '+}%Cx#vMNKL~p|Oe0TWb4p^q2UhV$z@U%Sa#^GkTotDSl^W(A`rl)6o;2!7}JbS!**lm8Y!*|}D+%b2z!|l_4+TYXZ0jQkAkFhM@?G9_j>1=+ic{k#}o*s8c'
        'U)pZ-rR^S<fBwAS-Mis-#yj_T+sRk;#qREQ!4F`HA2IJoylc04h<5jw_2DI-?QZXO>+{p|!?GJ6fa3#x;r{vQWuluu1%!JdRo{Ji{Qa^v``hQc=SO^HxA|^%'
        'A2HpVFYw@LdA~foUa-%0oBOQH_V|gP{OXT)`;YfG-<_U3EW`AHuAJjC|Gk@=@-Zyg?eczm&*8&gyx>(=S6_XxTfPOx-Q$M=1o+9(X~oBzSBlU-|LPz8(-)uL'
        '?)jd}@zoDM4&VODHoqU7QEBr?l_j~xufiPSB8(KOgIm(7)3g};F=#snA4WH_=Ay}?b_2_<WhOcsKQ1YzH7#TIX&UEu=U%UMzue5%;~u<t`~Jmgc<^F=1S`>b'
        'c>Z>?tTS7(E~|1&u&WI#YeY{*jfNeF=Dcb>yJ=BguhGnQ&ZEZ$9#|~cnlsnxt2d0_Jr!4OOd86jGeMpCV7YJ4+=Sb}@4xIQE)e$W^T+$6OY;TC<8*glnCCaa'
        'bq5lWgCCzL1+cfkCCdvXHxB#)^nTh6yAiwVr_0lBx*7H#cf)x1{It7!`T&~!`d7dH<!@{se!MyZ#YNpFgzr2)o=@xg5d?k2iVJ7#!S9NRU2p!p->SwRmYa<k'
        'P7Yc+51$_%m+GV7wq<(4ic&CL&kF!HUU>S{_QrWXeB@@m-j<^|zw+9H-@SNM8$SzfzJC1a^Y!~1NYR@!H*8__a}VY2wK=0*9poi{?dbS!{MPvq7aPAMP?lfV'
        'K$Js`8R$Xzm|%Rf5$($tH}^3Pg}aqJ^cDTlN1?lW4~jhQe)7W~|LDulzq~$r?0-1#{_c;krw@OWt^I>9c0c*-$3^zMd~gRjaV}S`cE9-n50;<pe!MI1-97;>'
        '#or;XcPm6Jm~RJ8-DBYBe%`Ii@VKYUI!gQH=`*nAbo0zzUB2?_2>HCowsOpzv+j|lUf}*iyl}Yv?o28k<>U#&LAXvI?(T2`{p3gLv)zw>R4|{eFg{a1_-yxO'
        'd3b#E`HY9ei!BKOKwf+V=BE!Y!t%HVpKY&r`L7~gcSrGB*7QgaF3_?s`|}{}x3daI>T<sf*wIhB<@}ht+I{&;4~cTm^0@mr{B${dSsW6_PoA&kVME_SxV<dr'
        'KLL2iy4`Q_be(SQ`1kTQoH394Z*i#MU7#o=;qI`*e(g*${WJC1SHJz)?ywDx^TJcC1)jg0Dla2P_WSLt-9Ov}-3M^Z@8THddk?a2##%h=$LDf9pB;w}1>$kj'
        'oPUF&<s2<Ef&Dkb4Yh&mlf3;02buB0p0Cx81H0}4mOp*E=YTE)O<=fvzsxvcA9+v3HM@S|s&S^%6K43dfB)fWx!u&06Vsgb%I9E(&v{An`C(7+Lg#$Sr@Nbj'
        'u-;x+2{hh;y^O8H&Es-7ea<f4Ae`^ZDaq@-na58FqGc1G5<zinn*Qzyym)=H|G0lT`>YLWJL}$Ioj=^oMHef_)VA86mrJnS-(PNSz?*<LVUv<nq#`)yq?c_x'
        'jrIIuca+yh%?Qi33?FxgbN<M5hhN_4Q&e6Mets@`+F`BUotXE_!**yWqrXI_Dxdk{uy^k79yexK@SW}3%k48*msI}Zm6~;8=+B`;LS`Hp|8e*RARdeOJsjxo'
        'AC_hQ?o24$+}v#!p<jTY!|h|yv|n@j43R(?%as(W?cMFocgF>Ix%fODzPt{7cs{>k{ePySk^NqNcF{3SlUp1M0S#erk+~gSFL{h+orf^ORMLa>%yS<~p@ean'
        '%rxWqf*GBD7MtoDo~@@}9>x%-0k6gsV8hIQor4|BV)7LHp!Kv&(J$jTWIv5=g3YM??A8c477z02mnq+upPl`3@Nvy%NmDQZYcS*?4#7{uuwqgCthE_|dtE2J'
        'q+v37RTGRSjj!N`$Hl&TxtgArm*0KS@BaLM{L5eb>7V@X|Me$-@rVE7>#u+DXaD{efAnwv;@|!Epa1b6eEs#$|I45L;!pq8pa0iC+CKF4*Ten&9Vqz`67_Mr'
        'lD{vu&oU=o`*>|fHeHB1%rn-6jagha<AQ&Wc?K~DqlYzu3@*|66jrRPRrXA<{MF`z6PlVLw$pT&%Cs(iWRFnea*Fdhj?km??4ufH7?;aBOn$bjUnVsy;}mQ#'
        'vl^#i4qA=YnD03i96PU<X0+?*0vr3LDUQ*HX$hlNY8bVSvyQ`<!P<!}J#<cBvsKMuWPM0)#xq`i+k8N%hwlo_9uM=;D?7M*@V2#abve!pc9LKHpnM*Ouq2n4'
        '<kwL}JFn}S@|>1o9LZUr@b{e0!6qAS_U~`WMTbeva~!A1_#D>=YiG(PdGM5-Vi>`(DHs#D;m1K`Y@Z41rj=Jlr7(<hoW9?rXhT7M6?u1<kcwsqAj~kXc^VXp'
        'uaCix7Hj1Om{&_&Mn+C3lLjAxokzngG>5%Ej`Qr^I-!k~ujk=uIMQp3nFizR7jG7|jv<fJYPDTqC?+$^BPcZbI1FL+lbK_wd*|_o2WQ7O^D~6?$J26vC!Jr`'
        'xEKqOwL;*oU<H>Q8@Q;2b!>cMP1f1Fb+q#W7E&w_7|mqY5WdGGid}cM9ysoYd0Dj8qgR97koqOD^2NG1H-#bDtQH2StlF<rGLY|Jo@E$#MfldK%*)N5C-9MD'
        'CoDJCJ6Yh5vvRXjQwWfBVIBua69-d%!ZydUOkvVs8|?T&C#7KYkNU0CSZ<)@J?yt|o);;zt~k+3?>j)ZqZ*7=%b2Ehf|yInW1W1O*NnF>lg0{;vr^WsOUhWB'
        'x33B`$cOjey#!fZKf(l>mZPwVD&x?zX2{Em!x2a6lv9XUA+O?`y_+CpW|tQBnl=&a6h~tx%yhx(={K*^I(&pacAAEFgC4TM+N?P%tJgU~&Oz!~jk6g?^x{{Q'
        '!L&{@2MJ;by9!4{oTiyE+uwH@*UPt1fsPy6n8~j=0a+?BSQYdL`D#|^3Td63o=Obi>@b~ZSBRP+Lu6AZx@BDEH=mX3@-%&TeO9tW;DXoUuu*Q9<1*RFk4~3@'
        '_rsdQYy+mT7z5Fw@cJ3cWY$F020F-_r}BQegLQQO0g`UQQ7}H7i{5D+S13qvff!kBQpxd8XiSm)$&_AZAJ)|jED$(jd7xi7<0t4+AhETdVp3(Pj_3D0c*926'
        'Dg>yP6Z2W49r3E@ChV^j6AAbujbYGg&S}=(jnFjpXl6I&PcWVB&^*k?c%O%?7wd62tJw?-j!kfq9*1bbSvagC7G<6@Xo=G_IP0gRXPw!;cb-4Ne9q)fTH*-#'
        'KiP584jSsb7_D%Y>valofR43-Wn+Na1!YEOKbUb?eOwmkJ>a(Glgx%@*^zm0T4%gZ;n<v@7=Sj={{j@Nv}UNIP`#ia(!IZeIs+&LHB1fMYzBwu_(|q-fA?@y'
        'Y_f)49$W&IplZ>bo7M;ocpdX(%t$e0^b&A_LJb2k^N3BBAbTK$#?h!xFrRO*!*G5c`G=L9%{1URg1NH}ykB%+TO3~soV&VZ!a5lirVQBaus&!EdDu*o8SI?i'
        'tl7MO*w2mKJ`WRQ4HX;krgD>7CJ0@~W5*tK#(-3Mg&L1Zj0>zPz2d-7#_2iw0iye@)7jq^ui5qZyuUdzj~{S4fI(xjI0lkiUEm>=p<%#e!y3SNjA053j#`{!'
        '^T0|sBbJaR#G2#xn9CFW-n=`zSw224NAA%BB#9c<1x89*@-Sejmb_BQNU*p<&I=TeQ3Z%11@VKU6LLIzsD^F{&b@s?ufnbmTRq`uc2R*yOI)Eqz;c5aR^TCv'
        '?Htphm6@>HF(ngM9QHA0{1ISgQ8Rt(WbW>ljbk29>_cBsF~N@qJQl^WQv`(`odoNQ`9Y1yFuK#qt)*~sKpS>A&*sSvYMCdNlEW#?1^yIsD?!9Zbu48ZQBX&%'
        'hqVVibzBurCpIshVb%>+>0vNXpCO-9wj;z8tP3_)7@)fw`w8ZAM!7f*Aq>{fIKfuBH#95=@GR7iMJ=pswJMOvgvk0TbJ7#cJ#W{E-G4%uKEZ5WlMD8_i54pZ'
        ')h78VFrO7KU!aUZ=CMZ%uhmE8)^%CDH`r%^8ZC@<tmL3R$%M}JRA->^;pLc7WP8QYQ}@DY3PWecTCly|G_z3()HMf<U}U`>mDnT!>d2dU8^+B~%gxGb<6?pM'
        'O)Dd5GfamF6DlsH`Ym`z`@yjW1ZfBDFe$wbbDDk5cr*l~$Mk0Qd03u?{Y^tkgFm4ugKJ>9Kn2AHS2@AD#D-E+Ty&(l<>;Ei#)lYX#W&dQ4rb5*DgI{3`0#vt'
        'eKS0~Urtt+QHmM{dxgx?vZTQ-qh`?69HFX1NrpbQfNxiN2IqB7Bc%AcU~T5Grnk=H@p*rKfO_L_`rv1=;FFrtWU(MnoMFkZ2jIMF#~qed5Ygdea})NuQ+m?F'
        '^5zq(q^Ep$U0GZY3s&i<{-}s^Y6b!Hn9~TcsK$8)H70iRz$t}YHCU@)CMUKoTK%9$7j&M+g)Pi3oZFxO;s5;kpZx*m_VfSzZ@&KeFaN`T`^!K6kAL}}{`J>i'
        '|Atb@eEqfZhYf!^SYw8EICz+Kb{e9?abUsEE6#npvh`V<!#G;XXz=m0g4c{2XEOT&`}tE%D{RbknB28tq$^v`Y_t4SPTcP~%QJ`hL3KN`jT~4Rw(63gSuZ0<'
        'YFDU?vu2YQ$awnf7B)nH9K#t0#dh-8BsRi$GWp_t_{*mF!hC0GO{XbpY((gd3C1g%Hh3J$dY;^<W@t{cf!K%U1U<`!DM8q)g(eivMyz*U=1(-mql^Ce{!AMO'
        'LqR*pSQ9@Fd?^lLXaWPIhsQ3((HMq-jsQJEz`#hEXASuQod)VM^sMjYX56G%iLtqcDtq^^NCsqqQXKv>ZKu^@eri;fuA^)qUjj@%Yu0J@Zcs4P7rhuP<QPHp'
        'flXiDEM?1_9=p4DOu>LK21@rdLApjPVFKM?;K90s#tgI5rIm_KifJ}uz{)LYR6`tLjQUSBttLf1%s9i_g~dRY1^RZ9hef<Vw}Rbin6nQvcv>NUl5?~2IYHq|'
        'I?ZG9<M>X*!VL3p|Mco=N6)i^k*&eJFhW*`EpKLzqZcd<#c7;iS$kL|1`M>=#hWw^bd;}H8Re{c2^V_)c7L-U9=?+iNxye`I~b%~ac)U~=d<`!8~>MFq4EPC'
        'pgESOr}RE%R^Hv?oBQ7_!sz<$;d;0oZoYehdAWSMOwWfnyz{iilHpgbe;F@GC1<<aBARnH_|;bzgxg22e&-Rt_i}Uf@&PW)bu%NgafuwS0y~k}l0AHiM1S}G'
        '8FtqGuoGW$|9<=Y((vq^ABX$<{q6hfEj{$~-g1BaxBnLY|9=208G?i'
    ),
    'solutions/large_scale/I012/supplementary_files/native_P0082_R02.json': (
        'c-qBUO^@V88NNr#e<;m~h#6DgAG_HDf{j?DK#~nor1Z+FwyS5Hb=!^Y-r3nGH$Dz1+)$7ZpdcVQtvDhM{F-Ew{TIAd{%H5i?5+(xqLt0e*yXBvpZDvj_Ve-U'
        'uOW1l6?J2a#Kl>9bPFB5gR!RZdzc;_hua(5ocZffv{>~2p8f70&pv(n_0vCn_3z&-7GMAMi*LX9#j`IzUo7rnLKln5**vS8EQufIF~w98OleG`kLt3BPM>rW'
        '*JqXr>8D;|u7%}JuZT_@g&&r%R0_G|OHG-eW=Xh}m@=a@$5bqxR(hq~(g>X_({94$MdNCik4bC{Hr%wAQ<s$MP37v^rSWJ{>Q*V|Qn?l8PO=q~D^3+pC|*(}'
        'iB8Rmkd!A53$ju)WvN*T$*5&oVAjL4H+#PWr3ojLQ;FL_RarLiLwDitedw>iwRM@gJbq-W%oa^MnFpn@r!d9dpK(%xiz=HHO<cQXcelybF3z)c=C8w`bax9J'
        'a9XS#Jh66-O>JX$b0)5URm-@koICOtAGEtHY?D25aam=jSz+_IPR`ug!j_wA>)IhU&*N3*^0bcK<4v9=S##xn0fyD_d6hMdD`H!u@grAd@RScP#)ROUk#_iM'
        '+s_w+fzGbGp$Y7yEWDR~0O01Xaj4%FI(?FD&<=GNht6z$hWbTrqq4{^P;=%`y@vguGiOs*p~@u=%u7*oUcw*gwnzbZbQf(m8-KezuaW;HKz<t~{leZHv@Fw$'
        'cA0IFoY~^kuLJ026%26amp28gfZYi2OCGv3LhqCS)dj3tZop^RlVBdoYGhIEHny^`&c+pKR-B>|HWBVeU4#uQ?mPpJ)UJwa*m_xc4;)>C%0=+g4!9rR|LIRq'
        '02^$qwn?+Cz|P@zNY1>p>G!->(AqXt_87IH2ZOr}7iEKz+(O_1kR?pl0Mc;XFT8DB)o;3sr5h_AyC5yMRkB;?`Dag`|K<13|M08DA{4U4qAzdt)TzOo2BuFu'
        '&cSc7-KLOYOSdX37Z0HmFUze@xm)PtF0%&zdS4ZB8y|5B^Hte$+lBOyEM2+`miP!9rwYMXLb)-lA04u#-Q7jMwQ~89OFY!@0A*Cu2r>*a#yAzce=xl$>>8}z'
        'ROM-9*J}u~X%BYg$A|H#bfMnh-59^!<IzPs+G$%4#)geY!k(6PndMn?5wC6Smmv`zj~I69>);qkp-dzR9gj`y#wLEMWfrn29!-CBW+-7WGdRnwU3KaTz;kIE'
        'FxT$_N4OvQ$??k!r;`n*2Qpj{87WMSlK*ep*<{=Kfo#`GL|8xv5rP>1xgiKhM5jT(CqtkQ1c9LxAkbPELNL2Y2!x!5fta5A@=zdf5)s9)5Skjw^^IX5H5a4}'
        'HUH7m5RsD+Vf0{#$cRY6fYLHbmAW}d6c-X}Hh?k>5;YkTd8lGx1dKEq2)ia4-yk3cb0(SO6Qe^<&lmcts(~YO=`#@;5oyCHm(&Pp47o9IG=)&1l(Ja~WTtmj'
        'aj=>qc|;5~1kQhoo12RlZLs99keHP~1W(395PCylBV{B6qeK$Jh~#q^$dx7a49E;tf@{UOQB-40CPFrYm14?o3Nr=UXHr2S!oaWD|ALvCgBhVlGEJo*%qTpu'
        'nUfiW7W0FV8mS|HB9mBADaFj(+y9tZ7)e2;)&Ng9{Y=DY2Jyv49uOm@7#9lMshC!C14&{C32F?3fM9b#qJRw{ko63z*3>wf!Hl8m9uOmgu`(1oJ_l>(Vx%Bl'
        'IfI@ksiLzm;uMG%p<EcQ#l+JCnM0kKJ{U1laKwXPP=diZ3Tr(VC2csvQVS@^`|bBtC;{UD&TgbfOY*5G&7spu>I0(0F!)nI&w*w)JKqc!*oTtPijr9<ap0_q'
        'LB}A%OfE_@7&i29c|er7h7Z$_I@IvlC@I1zhESq#c$tTiVc;1cuNZU8CZaThd^3U-JtRzUbmvgGnJ0g<VbV~wwKQ51GB4#I$u-bf3At|6M3iRmZ%GM1WMLBE'
        'R7wPffAh<?!O-RyQwm7Do`;f#HYcd3OPov$COU(XL&ejFtW1(9AWH^Q3}t41Ws*d507>eZIR}Sa25eRn|2l3WN^@8^^iFli(xgHW=J0>R=I5Lgm;g0o0@8LC'
        'OiDp-)f6j$nNDO(bPn@|swrk4^4Mh9G&q`g;N*W1T#_)rjWK-b>x);Srm+T+iJ8KJO+4b!8C0Bj)-s_~?S1x(?Mpx-K+d%W{^ySrY<A_s1`7_X$hWe2De1XM'
        '_>vMTC!ZQ?GuS!PT4FsDwtbvm4jYpUP8dMhfdb5fP5H0(06P{OMd!f=M<M8oK!c6O6Z;~a!`Gn(&{uxpeK|+>3CD}ygJ=dhiZvYNG`OA2<EC80IY$@*Sq|q('
        'H4`@=rCJCuO+m{XaBF{g(7!tzrfJH?=GRWfX$0Pbv!8;n<z`@Jm!HjwN3IAU@1A8cQjld(1}QKFZN!yld)v>Q3vVwekGO<tMis|!+~-5I9J$<XynF*5EvqI-'
        '7Q(yM%Gq>jlZS)40*JGUq%;`nRB#pz)clj3_yMMX$6>BKE1a#uOWj>82+`?5_TM4HLK~Y^qc_Pf*W`o&n{5+c8s=Z14<pJvjjt8H$RyELtX5RxM7Wh_0#ehJ'
        'lafFzNxHNvLd7x#k0?i1G@(E<7+yNTt%htFRw&&0^(!1k&(qoP0{M>A#I0ca4(47enhNI>u~e=gGDX4#vz9YuoN^4JBf%C39<Xn+GEUeurF&M~s6^;GJNAV_'
        'L=Io=Ufs?MG(}?}k5{LRww)@rS|-@x)Jnk&*Em%;HI@;JQ@&dAROzK;&@!BMQaEEQ#T+ssg~OCyv7_r3*xLvpYWVK=(zrpda!KsqWjS#x#);bzezWhNm#CK#'
        'dHu~vsI;vd=PrKp4&gycbC<Ngrm5G{d_T_-;PWUew{@@YX=O=auvh)`dpZfyov`<vb|)H4^y$6b4Dyj5-dZevR=cWREK;{F7mIKH_4j9g{PVY;|LyBve)-iu'
        'fBXE`pMLZ7vtB!*7K=f>vC48UG3i7n-hVb}3UFaRSRY3DGAdWQsw8j()CRZ>g*M2bv5l(ISaK8tz^k%a!^2q-d*M#p7LuU=t!!R*TCTdxL$iUKNm;>iNx5lV'
        '<^?}Nyws|EPQn~0D;jrNL5B%Ga6jK>k8BPV-=UzNxs8%-RY4s`dm<=sce4%Cwad5^oYktgdSz5!<zPg;&6^1QXi(^&p+6#6YzsbKy1YDxkt+y^rVJDLOmdZ%'
        'er+HiDpYL;ZPf;PaL_4r!PLuYU@u<uGOEZvg@>E4R+d`dWX`kZtONkZHeDm~*(V7}2{hrV91g|?Ip8u6c}9Uj!&y`hY4);~;su2n*y4MAzsrw8AH1}i!WJ*O'
        'HLwPNBDbCEuN~PZ?6|9kM)txdM*-PJ900#vZ~V})f@(j;++)Zg@Z~9>=K+HpFR~C29UnkpuG>MCX3;XY#Y5NW(~yN7L99UlROs#dZ{K^T9b898W5=|cfhQnQ'
        'M_Y<(u%hmW+#W`4V#lpA>Vr#nE0^1jthMUFkUQI|c2@yxNlH@I4b*!u>^hL!G3{DuX4f!d6}KQ<v#+pV=l$T0D^qT~Xz<}SKFxs+jyYM-K#mn&qc86Xzr^e='
        '%>w?}<`9=x=GakEb!mo67KJC<Ew?;P3nQ@rcFCYQ;voUr7y~X_u6&H#Z+vxtErjB53b@zk-S6JLbMNHdkkH>v(VKVB{r<<=KK@Sn#%=WO@!e3Rb_0?1QqHm{'
        '+-Y!Ogx)`EwViiSEA$H^cEVApqoKNVD$qekxpKD7Acaxu2`FRDF@#={Z-czkKeEamLoj<cW;Tb0S0)dUmk94dvk#k{v2Ve0w(uHK3r)<=AL=ax_h3Po=olqu'
        'Wm!A)?j3xL?%oL&pY&sn@f*kJUbxs_I!WQ8w>FgE+Q%GJQOKKJTka7!ZkO2ob!L55_H`p5+PlNU<Fb%_&`JFrpT}!=8-8w_g?w$0gEDx5y4o0_do3Wn9o=L8'
        'UvH}K4^@rU_Mz(@-oepstsA*Ra@>grFy8~yy-4>1-*=L{>;=1lI0V%ztOVZlq@l~CTcfJ;AwItU;23p*-|q^p0upe2NUPDEKJ*?$=&iPhok7Grfd=T;?dsZC'
        'DT*>k=!>qY1_S$a89(96$IjMK&)s$FK|wtPCPX;|FnD$oBE1dN%(dKUXsGpA>YUZSu6xAd#$)F9nKWKzot>UFu4udV5HLfQoIn_y__NeWmkqvo?KV8Hr>+cN'
        '%NrZ_cyuQal+aCHe+~Zo4?FEZEC'
    ),
    'solutions/large_scale/I012/supplementary_files/realistic_xl_20261022_2_policy.json': (
        'c-ri}+pcUmuBLZy!0%Al*NuSAhkg~qFpP!`G|=ewh1-DPmp4C+p;;*f=gL@PsdBHbVjrq@=GdVbfAAj?De@=(zyJAv`rF_B?f?33|K&gbr~mig{^Q^N7yj{Y'
        '^S}P^KP>;_-~Q(Q!yo_2FaH#me@cJ<hyV3Ie6(6Px>`KCS~|K~KDt^tx>`NDTKmP-{0~;!Z1RhITmLElBHw;>wRCi~d~~&PbhUbPwf2jv`J?O&|3LP}AMC{C'
        '7y0(9tL3Asm7}ZGqpP)FT+JV4Z#c@{_zz_7`uWX5zsR>=U9B8ltsY&i{o-o=D0{<E_Qs>^O-I@5kFwVvWv@TVUVoIm{wRCHQTE28>`h16n~$<L9A$4f%HD94'
        'z2PW(!%_CeqwGyb*_)5Dw;W|}Jj&j9l)dpNd*e~|#-r>_N7<W?vbP*%Z#~N1bd<g6D0|aU_NJrkO-I?AkFvKMWp6#o-gcC|`6zqyQTFDe?9E5nn~$=$9A$4k'
        '%HH;uu{VCp-uXZNec8|Q7eBmb`svu*R{I@R^G8<;M^}sgz~61V<G0oRqSgG-)xy!$;?dR8KhO%ldY}BSvzq@0=0MNpq|W9Des#6{547p8X32l&)vU(j*=oOY'
        'jfXp$b3eP9Kf0RLcsyI}cdqepM>F{T=xX8UYF6X%Y_;F3#^XnP`_+1YaCEhJbTzB-c(&T_Rpa50vezGFuRqFOtMNF`w}0;%k8qT|;V65<QTAGm$9cZ}RW%-8'
        '`HSm+n5&x_<6k~fH#LSu>VGpe#u4_K8p9&>=X^6YhDGY8#(2tJQ)5`9{+w^7#;{1;)EH0MYif)WtC<?(Q}&t~<HTyF#`u)Irp7p71yf^ux|*pmlpB3hW7ukc'
        'nv*g$hOK65j5Dj58sm3Z&D0prRx>rmv(>D|<JoGa#(1`xsWG0dW@?O2<6l!_oLJ3jJWlY<)EHLdVQP#stC<?(*=nZ7c=p{)jqz+XtMS;`YibOO)IaeoOpRfY'
        'x~Vaqve(oY7O6kyo2fA@Qa3fmQ}&t~!y@(Pd^0tMMe3%;c*<T=W1Lvc)EJ+#*VGs%Rx>rmr|dN~#tAE!8spQ|OpT%3=$jhDR{PVOl&LXnHB)1pS<TcKzr$*#'
        '#(1`xsWG0dW;GtqRx>rmv(-$E@oY6yV|*I_ni}K8YF6WMf^VkAuo@3jW1Lyd)ELiJGd0Gu?`CR@XRBF_$If0;V_2mAiDzMI42#rFjq#MdrpB;H{W;%EjbV|x'
        'sWG0i*VGsmsXynNsWB{4H#Npn_L>^w#A>F-_>{e-#yGK>sWCofuc<LkSi#g7pRQ(V4CO}O)EKtfpXQ`YjbW>q8sp4rrpEXkRx>rmv(-$E@oY7#@p!hHsWG0d'
        'W@?OQtC<?()A-la7$;V<8jllvGc|_Qc$gaF%xb2_c($6UF`j)lQ)4_^&1yV$_L>^QBK1!^3sYlQq;6`Ar|dN~hDGYn`DSVii_}ex@sz!$#;{2JIp0i;VUfD2'
        'F`ly5)EFmLGd0Gi>@_vUiPcPv@hN*vjd8*XrpEYmHB)0KH~OZ=u+{!FCuM33Tg}uMXI3*c#_zD2sWG0dW@?OQt67c5v(-$E@oY6yV?0~U)EJ+}zoy1Gv6|I*'
        'oZy?OF|5YJ)EH-0Gd0Gu)l7}??7Nv7<JoFf<FT{X)EE}2f8tq~8p9%WQ)4`3uc<LCQh&}jQ)5`9ZfcCD>@_upMe5J_W@-$J)J=`?l)a|LII)_kF+OFlsWDEh'
        'W@?O2*=uTy6IL)a#;2>98bi6!H#LT>_NO^1Q)Ad_rp7q4nyE2<ht*7t@oY6yV?0~UYCN8;W@?OQtC<?(*=nZ7_%!}CHO7h6tj6O6-%O2RH6EtMIJ26mF`lhv'
        'YK&*!&D0prR<jz9oxP^Uut@zA&%)Fg7O9&W<0*ShjbV}cbH14x!y<K4V?1TAsWB{4f6g~kV_2kaYK*7sH8sYG)l7}?DSJ(gabh)7V|>b9Q)8U4f~he+UCq=O'
        '%8kCMF>JLz%}JRW!&Wmj#+lVjjqy9IW@?OQtC<?(*=knf@oY6yV?0~U)ELiJGd0Gi@vo^dPON4%9w+!_Y7DFKFg3=R)l7}?Y&BD3Jo|2@#(1`x)p+deH8qAs'
        '>YsQPrpB;H-P9OQ*=uSHi`1X<&D0ncshb+(DSJ(gVUhZCzL^@sB6U+^JY}z`F;1*zYK%|WYif)WtC<?(Q}&t~<AfDVjq&Mfrp8ci^i7RntNm$C%G4OPnyE3)'
        'tY&JA-(fXVV?0~U)ELiJvl@?QtC<?(*=nZ7c($6UF+PodO^tD4HLLMB!8cQ5SdE9NG0v=JYK&*AnHuBScQZA{v(>D|V`s0aF)UL5#IrCphDGY8#(2tJQ)5`9'
        '{+w^7#;{1;)EH0MYibOO)SvUs)EE}2n;PROdrggTVl`7^e9B%^W1Lvc)EJ+#*VGs%tYB)4PggTFhH|5CY7ATLPjgbH#<0~)jd5l*Q)B!NtC<?(*=nZ7c($6='
        'csyIp)ELiJGd0Gu)l7}?Y5Z$yj1#L_jmHVTnHs}tJWP#oW;Ih|JX_7w7|*_&sWG0dW;Gr=drggDk@_c|g{d(tQa3fmQ}&t~!y@(Pd^0tMMe3%;c*<T=V_2mA'
        'oNuPaut?q17*E-2YK#-BnHu9$_L>^w#A>F-_>{e-#yDXGQ)7I(nyE3A8+}t_*lK^8lQK1it!8SBGpm^z<9Ari)ELiJGd0Gu)vU(j*=nZ7c($6UF`lhvYK%|g'
        'UsGe8Sj}oYPVmjt7*^w9YK$|hnHuBSYNp0`_T5a4@oY7#@z~jGY7C3iKk+O~jbV|xsWG0i*VGsmsXynNsWB{4H#Npn_L>^QBK7BdGc|@q>ZZnc%3f1roLJ4&'
        '7@xA&)EFmLGd0Gi>@_vU2`iWy<I~kljiKD=n;OGb`_r71sWEIdQ)8T2&D0pb!)m6+c($6UF`lhvH6G7aGd0Gu)l7}?Y&BD3d>a3n8so%jR^xGkZ>Gku8V^%r'
        'oLSA(7|&KSHO8~=W@?OQt67c5&R$bvSfu`mXJKj#i_}ex@sz!$#;{2JIp0i;VUfD2F`ly5)EE}2Kj)jNF)UIyHO5o+ni}K8YNp2cl)a|LII)_kF+OFlsWDDi'
        '!PFR^u4ZZs<woDs7`ED<=A=xGVXK)M<IHNN#`qmpGd0Gu)l7}?Y&EO#c($6UF`lhvYK&*AnHuBM_}A1JCswl>j}v?|HHOuAm>T2EYNp0`wwkFio_#k{V?0~U'
        'YCLxKni|6*^-nwtQ)5`9ZfcCD>@_upMe5J_W@-$J)J=`?l)a|Lut@zm-%O2Rk-Didp0d}}7$;UUHO8mxH8sYG)l7}?DSJ(gal#6w#`ttKQ)4JM`liOP)&4Xm'
        'Woist&D0oYRx>rm@35MwF`lhvYK&*AS&hfD)l7}?Y&BD3JX_7w7@x+!rp7q2n$>um;G3y2tj5FC7-v>9HO8~mOpWpEyO|o}*=knfv9s6I7#692;#rs)!y<K4'
        'V?1TAsWB{4f6g~kV_2kaYK*7sH8qAs>d*ORY7C3iO^xxCy{5)Ev6`tdK4q_|F;1*zYK%|WYif)WRxmZjr>mJ7L%Gp6HHNMBr#UH8W7uk@#yGQ@sWE<s)l7}?'
        'Y&BD3JX_6bJf5v)YK&*AnHuBSYNp2cH2yU;#);Le#^VIvOpReR9;U`Pvzn<fo~>qTjA!4?)ELiJvl@?`y{5*nNc|Jf!qgZRshb+(DSJ(gVUhZCzL^@sB6U+^'
        'JY}z`F)UJl&NowISfp-hjHm21HO7h6OpWm=drggTVl`7^e9B%^W1O&psWCoX&D0pmjlQWdY_&hlNtqhMRx>rmnbk~<@jI+$YK&*AnHuBSYF6X%Y&BD3JX_7w'
        '7|&KSHO8m$uc<LktY$SHC-`P+46E@lHO86MOpWnuHB)0e`);Pjc($6=c<k&oHHJm%pLiCg#;{1;)EH0MYibOO)SvUs)EE}2n;PROdrggDk@|DKnHs|)byH(J'
        'Wv{6*PON5Xj8EBXYK#-BnHu9$_L>^wgcVGU@#$)&#!znbO^soz{b^3h)EKs!sWHy1W@?PzVKq}@JX_7w7|&L-8jokInHuBSYNp0`wwkFiK8=4(jd5Z%tMNF&'
        'H&bI+jfbf*&a7r?jAyHv8sph_Gd0Gu)vU&2XRoO-EK>i(voJM=Me3%;c*<T=V_2mAoNuPaut?q17*E-2Y7C3ipYzSs7#69U8sjN@O^tD4HB)1J%3f1roLJ4&'
        '7@xA&)EFnMU}}s{S2Hz+a-(l*3|s9_b5f?pu+>bBab`7BWBd-QnHuBSYNp0`wwl#=JX_7w7|&KSHO8~mOpWnr{A+5A6RTN`#|gff8pCQlOpS47HB)0eTg}uM'
        '&%T?fF`lhvH6A;AO^soZ`X`=+sWB{4H#Npn_L>^QBK7BdGc|@q>ZZnc%3f1rSfu`(Z>GkuNZr&JPuXi~j1#Mw8sk&;ni}K8YNp2cl)a|LIAH}-V|==rsWFrr'
        'eN$uDYJZxOGBt*+W@?NxtC<?(cUaBT7|&KSHO8~mtj6QnYNp0`wwkFio~>qTj8EfVQ)8T1&1yVO@Xgd1R^wr6j5Dj58sph&rp9>o-As+~Y&EO#*x74p42#r1'
        '@hnV@VUfD2F`ly5)EE}2Kj)jNF)UIyHO5o+ni|6*_2+yuHHJm%rp9>6UQ=V7Sk2TJpR(7~7$;UUHO8mxH8sWwE0`MN)74Ckq1@=38pBrm)0~v4F>EzcW1Lyd'
        ')EK|RYNp0`wwkFio~>pz9?w=YHO8~mOpWnuHB)1J8vmLa<HTxK<8gv-rpB-u4^v~DS<TcK&sH-v#<TBcYK&*AS&hfeUQ=UOr2dI#VQLJE)J=`?l)a|Lut@zm'
        '-%O2Rk-Didp0d}}7#68N=bNc9EK)Z$##8p18so%jrpEY`y{5)Ev6`tdK4q_|F-};))EJ+xW@-%OM&HyJw%VWOq)d%rtC<?(%xb2__#IX=HO8~mOpWnuHLLM>'
        'wwkFio~>qTjAyHv8spRW*VGs%R<jz96MQo@hShkO8sp4rrp9=-nyE3KeK%8MJX_6bJa+b)8p9&>Pdp1#V_2kaYK*7sH8qAs>d*ORY7C3iO^xxCy{5*nNc}nA'
        'OpRfYx~Vaqve(oYCss2x#;5ExHO7h6OpWm=drggT!V0Fw_;fW>V<<QJrpB<<{xm0LY7AS=)EH-0Gd0HVu$rkco~>qTjAyG^jmNXqOpWnuHB)0eTg}uMpT@tY'
        '#yGK>)p(rXo2fCZ#>3PYXI3*c#<SH-jq&WenHuBSYF6X1v)9xZ7O8*YS(qBbB6U+^JY}z`F)UJl&NowISfp-hjHm21HHJm%&-rF*42#rFjq#Mdrp7q2nyE29'
        'Wv{6*PON5Xj8ED7JF7A3qk48zW0)G_JbS}Y_6Ad9*lItSlQK1it!8SBGpm^z<9Ari)ELiJGd0Gu)vU(j*=nZ7c($6UF`lhvYK%|gUsGe8Sj}oYPVmjt7*^w9'
        'YK$|hnHuBSYNp0`_T5a4@oY7#@z~jGY7C3iKiTPjweqX{;tlSP@)u__Ef%T&Rgt<s%HD94z40h}(?5{C7O6jrC(2R9LpiE=C`T*5{*mm>zsTNy=1AQiWp6mj'
        '-guO~=`Uk%I?CSk)9n4%iPXbU_Qs>^O@A4C<5Bj;qwI}8&E9{VNIf29Z~DvF8;-I!9A$4f%HHtP?ETkKW2C=~z5XbB{ZaP%qwMuZ+3SCrz5l9ej32F5j;@xE'
        'u9l9j7LTqLj;`kasni(x7y0)2YWe7D>F8?l=xX8UYX0bI&eRyT+Mnj6OpRfynHuBFYNp2c9ab|n#<SH-jqz+XtMPcYnyE3Kt!8SBXRG})*Lav3<HTxK<MAnb'
        '!#|L{rp9=-n$>uG%HH@7tPV9b#<SI|#^Xe$=2xpjO^xwvHLLMB!QSs{JWP%8D?9zKY7~C;mh|)0{L$6iFP>@Xr&s&@hQs|29;y4I><xbzd(%<&rlaglN7);X'
        'vN!zVYVm0N8jr@W|48=6qwI}G*&C0tHy&kgILcoCi{C9CjbHzf><vfR8;-I!9A$4f%HD94z5XbB-A}I;{xbIZqwMuZ+3Sz8*B@oCKgwQzl)dg3SNlh@*BxcA'
        'JIY>nl)dgKd)-m?x})s<RfeRatNki_<HvVk`RHot=xXukYT@W={^)8yZ_{{mwRCi~UuAFl_&zutT`eA6EgW6VA6@O|tq_i`7LTr$j;{8r?ET^Ae^CeEj_Ls1'
        'Q5}Fg`n&m~tA(Sh#iOgGqpO)3!&Wmj#%I5q=_gE$aaxVx|1$QP8pG5WKjz!nEcsdXni|7uJbv#Q4^v~DSj}oYPOvu}Wv{6*tj6Q_uJQQSQDaz*hw|)y@EVVQ'
        '9W{p4cqqT=KUIy#zm6KiYCKM`_phq)IHSgJzvx4KzFIiC+S%I|cl3tC9lhajM{hWOezkvOJ^Qb&=6=zK`h2x;bhWd$FYf4l$yrT|J9=O8tLzQGl^VnSq7U`?'
        'YT@W=XK!EJ(c2ey^!DYf!sb`m>;IkA8186Yk2_k|<Brz#xTAGF?r2?)J6hM{j@I?Kqjf!J)foOLd;L-N`lIaiN7?I-vezGFuRqG(|8dk9?r8k#j>fO<s7ApZ'
        '{oVZ0)xuw<u=(dwW4NP=2X|EQ;EpOD+|l37|7DsOQ)7JmZGKTd;g0Gj+)@36`^!`;rp7QehN&^0u4ZbCuPl`*9{$N!b4Rru?x?oInd0G}Znd)t8+TMG;*Kgs'
        'oarZigVoMXC^@UJaYuD0?x^m>nHs}tJpP4hJbq_2hWo`jS*!6-V#I%{8jrJT4EKw5vY)S(tj5D?JboOl9$hUTT`gIS$G>Eahd;_*f0VucD0{8O;{-!~uNseV'
        'l)d37d&5!oT8+mEhWz`~c<gEn{_FY^|Mvg<@Bih${~!O`|M}nl>wo&c|MP$QumAQR=bzJ*8X>k?U$umsTyDPo@y~}?Q+t)*N^v#Cl-u&K`2H$2$KH$cx#Z<x'
        '>i*?jsyVxmU0IinCB8!TF2<Nbj_b0r@T*o|<dfC8T$hL5yI0LU^b&iLb^rJ<^p;<;S}cKO)AFnp|0?pOyvrrIxT19J<x99xE^EeI`z!c5L9P$w8_1$%f=nyO'
        '5MH&%8|3=T_wtH9-Wb<K<=?!b^AloQA*TFt&FK(>{N#f0hPeFXq4f5OjsHqH?-*m_N1Yf~b0qo2eQOirYN{4qF=icN&aam9G~<Rb^jAyq#^_gwE(zy?3b8gZ'
        'e~c4iTp{NA>LE>t>%%Op%Bi&!QmQp>bnLRKn-JHBA^DfQB05H&U$Iw}s=~%Dzj)TE+Da12B^_jPuTZl_)lhtWrBWuw^@B-R<+{@_3dzgM=hj^fLB8qwvIZAk'
        'PVj3O<zK&YXkN#d`YU^RM-)4@kY4h?&@_mpi~W7oshVX&a;{B`>qGfhuOh^|F|H4Vi!b?-6Xf~}1TSy7`~c1cS6kf(DW5F4X)mM@vh$WtL*|W<>BSy)qud$U'
        'Up>`w!_4oD6ke!wO~NcMyRT--(DN&#Fj20*tY<fmexh6-I#?G<W6yRuZ;X_epq8p`J2fTwu6f#W+ggHq$=_1>3MGp?Qf(>6%S$$T9b}egElrRs##rSAi4)_B'
        '!-e=NrQI0Qf<tyk*>{r<@>a^W9k%z5ji(j$oy@ZF1mWb3aeMD_5jJ~mZxu==+39LjG5Yk1@-C=!b)7}CN>}+g<pA|gGo+Uv<kec77?)>NPP4+MG=A8P%HjdY'
        'Zr*h}$`995n0Cw?A=9hZs@hRV{7OR78{<j<`9m)`VO6qv`EznA1s$Wju41E!F|HtEmlxelkn1l{N_h4B^)UXh3?w93=EY8yoSckpJsRaN3)TF5xNtOOIW~Iw'
        '=7XH6q3R!$9pzQrHy`v#%n<btIyoAIymC6qe{LsSYweX{m-japzxi8o^2;+>v&-Sx(~2-gIW^M!G8;taU$R4~Uxp*KdHtDuofnU^XWo@ps_HX2XshgrZ35g7'
        'COQ1Ye^n96&fi(|Lb!e~cVRuo$ij(jhmwExFBggqQGA$~^=H0Uwi4Y=MNVm7bcp!A!pa-sdJ;ER<s^<O#3HQ8EP6p)KbYl|mhF8)T-`fy8s(LbaxNB^`erGi'
        'O_Nt%g(%*ZoEkb$#gCHnLj7QDva!jTq4HGDpO@nt)*uRP9BaPwR9sNuu=gs$*o3Cy+S~{?&qt0K@tF8;=lx24+0o@hbh@D=)R03~2Z-nElFri_<Uo|oPD7Ys'
        '4U1|#O+`qY<Ak_*u(EY`d3s~qymZeN>@<wgiG^csoKv06aRn)-en~+GiR+t+&Qzhkyy5zGlZ7`v1)ZtFxR;nnx1)0s-Bp#TQ8s<~0m6+jt`8l1gPbup$jyb7'
        'FfG?2UYhJ#e*IvT!%Mc#333f$i-cnG2_2-z?fKeqw&+)Wa~G=$G8BBNu9MZvZk%J%4Jn&LN?~H$d^?HLyl)yt2{dFkmWT5HvrFqa8;cx&ZNy^l7-coK_<m!|'
        '8zBj)<@eJt27IaBZj9@yuH(L?b{lewer0<QAEMqM*N5VMh+Evc3X-!?!rU9=>Z0Y28yaz?OYxhr<Rp`GJnM9o*GEE}HZ8dYhvG8IdpS+HnJdRv<#m2Hr7%)l'
        'czIn_x;6>bV(rtETfBkuFLAYI%OHN+Oa5cR++5fw&X$~h60ykdThdST`XE3WOvpG}Ve^fve5F#k2a;oSi>>9~v=^>1k)XtGE7B}9kq1>?u_V9W>Q#676+#zh'
        'Kz`r6`SAimjyrjy1HVJx{84cZTb7@%dUp8L9rf&Y;wUuY^}2eT;wDsaoFzJSga<1~0uo;)$Su}|B(+SCD`}HB<ib52Waj3<Pmr6>EhlV}Q2z$G#d#85M|oKk'
        'km8vn!eAX_zI>q@<Qj7bFF4b47psX!zQsrKW^#LYfh-%hI>gg4dO4g0|BZ2r^CY$wUwvZSLI*hxW1A4y2%yVGDM9d!aos26wY<Ec8|3;6lvX*{C&)GG$U>}I'
        'CG3*F(EWD5(uK<6p=ux{vJ@OyXRCZmIr4(eRwtgT#2~66o9vXrJk^l3T>g;8R`C)G$NI#$T3L9;&E&+m{;o-mgCrn`^-9}7MsbzpFw`x1-RbokWY`!f5s!S?'
        '8)Vuj8DDIow<+^R$;&5F`C4RG5@V=*^|BndlN09pP>yzq7s3s5b$sM2aswy-EkT;^{{4cb$`O6z%o{6(BFXE<^y6sP87n`v{IudRTrl4`$+oQ#R@UQwQX{Mv'
        'Pf{X=q}kF-H2xAlbYfhdaX`yY-NcQT*R1cmqy!8#OjGWc594T`rrch<#65euO&Q-f+2r5f7~954@%-eFRS7Fjfy4}DT5=_bxVx_`5#Eh*{iMs`)#W2M%;k4='
        '+`>!5Rf9MMg0*ee594T`rrb#>J9A3Ylp7QYDtfEami3L4uJnB2OdBVKJ-z9K6@0>;rW@0X^D7(Ljk2sLx%&_*+$h(F?4q(yic6J>oC<9trEEVn>szciN;soV'
        'N6DqJbJLo6qow?^;>>E4b&Y#rr=fK6E(;5SN?FHEyqwMx<@&Hn&?U~oM7gq{;Dq?EhvmmtNwGzF8HL*N)49zXtm4$ko1s0*oE`ms6gOv?lU05(?Q_xL@qY6;'
        'Um=?MImh83@j~NDVG9UDC;QOFTal0`Zo5>d+%a`0-m4?~xBC2CyU8!6B8<d!>LU(S@#M5eVyc(#>La1eOB^v3otz0|pKf%UYfavPgx^571rUjtElhB2OUmGG'
        '5hQU5?zWJ&kK1t-p7=20!>RD(r4?qW7<!hCKzk(d5e`bY;ce(hH;6ZW+iru$)lyA2ygeO*r<EtVJsl(T6yI39Mv0R17U&9H#D7z5)Wi_Y>GX6GsTA*2gu^{a'
        'Iz4M=XX!dU3xx4Sr6)OP*|6%wxZiz4P(LxQUJnP1^AcN0KwGxhQ9_~-J!?jkP(yw$4PqOvNtqD0myGmR@hV3PS4+9+9F;ix<>ZCA5#}us14pBdkh3MliEwjX'
        '*$^_DC^?1I{NnA&dEb+YaX2PTC2I9@?6{~CHNzX{RH8}%`pU)YMCG=&_^c8&aInY$GBK_$T`g?D6XKSmkPuB?MR`TU1q)#h)x|SOPUmVN_m#5F)hxuR>1(&C'
        '8yyKzqR!PIuA=AERV*pLj5y(SqTC`4wue|I%q?r?U)&#DD7R#b1WZ_7_9}@i{gxRd`6X|aZc6T!i2fB*iYN05BT=Ve#8nhG>BhLl_f%cv=Cl`5Tnc$Z3ir#3'
        'EhW_EKHuH8+?+Z&7IFA)nCmA?h%XY3M5W?#Zo3E9{Sv_3w%n3~^%Y4iUogu?N@BRCno|5DE+(fbH*@7eD5^8IMUpl}x22qp9XI^~xw>=>x4%w|TQpVti@dSy'
        'AWnX{{4=*l5*Be?Bi@nQE)fMg*^m*dH`$`sFFWqKy4ahbId1_2456^8QPQ%-uz?!~In~5FYI}C@%4Ev+iox<0Ei{~S@&Oobb?cpMl9kI)v1V*#^P@dg0D?1g'
        '?)vsfT{g7pCdMsNhabEK7sf5}a}rKAr-F=)8;3MOZb4Bd@{2df?H3T+iu2Sb%=OC(kHz1N6J}c-=_-5`=3FpWSGht-iTnAb#6ekC&1AZ3nJ9N^HTjc4N12>>'
        'oMocif(1|Lmo-z8^l)P33u9W1C7YzY9uwjUL(sik$T~zy3nc!yA+Eno#%B{liq}TH!$!y|e=+F@ogB=u>0~A6k-2hG5GL{d#l#v}9T|`0s!mopkmL}pDp_5j'
        'v>?SBV_YG^DzTyhQQnRbV+qpAt>$K^;$EI22+fM5Jmkj=8b<M1tKieDNWvov!*z&cJX}|;SY$JzK0+g^Y<!8xbwXV6N7*_e-{r!%eln0NDeQ2vH|@J8H!3YR'
        '#g2}IN2_Vtabsg5YHYV1x4_jmIhI|z&A78sb~&zj6*H!BN#j&A%F8L{FB9UrC}o?;l?icq#-S_+kHnU8=)3J#?Xu&DLwegWZkvjuh_ZEc$06x099In~&YZmd'
        '@<p}RF$t^W8|xsw>~YiyULaTM$k{4ed7B`Y_mN8r`8si;{Nwi#&qH1vF@(g5!_VAq8G_iO&lhrg=Oi@A5-zA9sS*>et8A5>SPqX+Zjfmsr2I+wsw!J4-ITCZ'
        'HKn7jh3wJ=vaBHGJuecvTp;86u#Ffia?Mnu-~MElZKp)9nle>lzE(B5Ldhf_)Io}wVWe(K&z2l?kW{va7p?GBaLC&u|2aXn<zXFRR-PbN4hRBrNM8?sd|@Px'
        '4@?vjWr@wUFi^a>>gS^^)F~VqN&Vb7P3t$Gixi(Y^>bpN*SN{kK1YRU9iD2fB=5H>E-qQCyfd!gCT+Lgm7?54g1N^%c<2&!<f46@ocoI+5e=c7rV`!HZ@O1b'
        'inEo}&-pTrFa2{=hl*c65pKyQ$Ng%b2-9}wT`9?(2)DQ)$r~Ze7cV8%H8RNJGm0ywe;wKE<#SCnl)SpNee*dV#`&duPF`J!)Tna25N>{W;cnGWgxhU*p&oYv'
        '-27L^*6uHWuJ5<qTsp`*#@+2+t(-_eIGt~S(v#>k_~M~)da0k2y<1LbIWttA3iy|R(Ro_9Si;x1KyJYXMF}Y?R`lG@QXqIi-11W#H1d~P46S*$<%KDmB$1+F'
        'OylrUO-vf&)#aDIF>bbM6gp&`sRiZ;B~_+od8-71hB5X&N(66=Te3`!8HsOij9dDJouQH8qgZphbm7=nw=g*eWXI25XDW5d6536KTj?hkOS$P(m6({z5uK`B'
        ')CvbQs`?NEXYe%RhLId(NE73Fc8QfJo2W=u{Fbzl<z8}}>N`#)57N8N)eLi-)44iwFQuz?#AB4>M&+vT3WbEqRl&%eWYG*Mr>o;qMZ@SC5mRs6M#w(7u~E)G'
        'af!NWNQn_~UiuBOZ23UqFc%ewl-9=5x@JaCv4w<8H^MFMmCd1c@wHVm%5j_IUDY5~5-s9}-w;=Sv1D!?Nzz6MfwxR*8n^uZHshA_jHQr=*UU(9Z4z$WX56AF'
        'FV0){+Uw}3XcSLrS}|-%GAA2Zon~Br0FD61JM(TwLBO43yfCi64GOU^!as>c#fkr!OCyqp@@<`X)v|hBuiPBf;c^Hj4he2F*KbR)QfAwclXnmBAc&)KXq*IF'
        'WR$sW5C>FD#cR3xp>ni3ZZoe+!n8#V6g-RnN7j2gKn1+K>2ms%5?0XxXL5gyA{N=z{T{>AK2E_2atj&?uU67QMu{m?n;^GH-E-m4Z;)Gr$KfhuyfNl2W}xCZ'
        'PK@hA`FUPkMP3+}W7(6?r&jt#8CQ=PQsQw7ox_%dFY;1K#H3;rI|+VwV_Yp&@EyI5P>xn#{X`hIfPsSNJQ1!zLGR&3d5U61f%Y0%9SvW~FYa(}eCrQWgj3WA'
        '$hlS6&o(w*N&uCrBs*j$m{i?Ba<<Awr&5({2O=PassfU1hioevNNN_V)2IsX5iN#^a{URoSZ*8w7s~Z#O_xm0NoXQJ#D1yLs4HWKR9;Au9kK&7)s!SVsB70v'
        '={f7ftA9sHvLkZ)t(dYDN}Q5HRUFT&X6DAY{yG9c!mctguAhvYW`*;C8n5(zt<sUK-sQ_1BgJKtpXkQ8epzxIt@Qaq?xduYIL6zS`HhrvI_r#;Sa}r9D2%20'
        'DN>(1ajxH%noU$bH_r8w;(p4{C*Hu&H*EJRl#}N^O}Sq=plfta-FL2>cho5>ZsIGT8Bwe$0puu}Q5hRiEs0BTqg?qjiZ)Z7DA!Mp!?~mzWm><FICMgiCRXNJ'
        'qiqJ0&4>DBg|TG4EBCJoV>6Y9p{k6PpIaPvaWn?TvT+jCZ_o)lYBpQf2rDRrb|@YdLpDzIAnyK+aCycS>V#cf&qlZJl5(8IuS2qKgiMzX<${<tLI%n?n}#un'
        'jmgX17*`mSZ06`E#`TkqI!G#;G>p9J;$+<z!wNE>->MqOR%Pc+?(5l)FOK*-;vNzS<n6DJZ*sE1>(AtHm!DaG#)+DO{wz{<lJ#fe`{CrO&!`F&`e9l5e|ycA'
        '1Qj$M5EACH`EV^=BAQIn)ornA4e00N{EJ(3)VODiIz*1t^34aMyt?B1=s3_Ugl|4bNvN=Bf?WM-a-W2rH_9zOa+iwcM!9)E6)~8+@kP9VxAdp@n>Ekxv!Rrz'
        'E4!>4i_(+$%?BmydT~pjeGt)Yt8IeZ-0?0aV|NqemNqMwislAcw!3fSVC@FE`>}3ZJU9wQ#MRp_SHzFu;#frzs6MGxx1|Iuax!SoTpu}br}DL-u0Xz{@wGyp'
        '7*)PfYfiP3W=Y3=ZRurV+`K#lFJ1y2ZmHv@^rfVw%Lb@gtD=<YDqkJ4TiH}~zEY+vA>Kr}rDM2Ws#)i2&h#G$I?6Dv9wy55gVA|X#}nn|lXLY<8;Ulfz7-{R'
        '<oa$VF}ob$F6n%wPC5Fb^R>Vo|F!khw|oq)k;+$YZRHhF`6?ltCwn|mt{}O6mZS6rxh0(l*gRby$gFIxzPvf|78I4R^0Se3)VCfv59MLk2}?d^RCFq)<l>eZ'
        'ksIWekCB}jpIjp>*`^oeZttd~Y)4|Y9Bz>7VcZCzI;}Lubzpic(G_pRt8ZoIj;Z61E2c~&f+=IaOu5C7Zj`-c)s*PI@X9q)QrRfJYP><N{#d6(jXIcjQwmIp'
        'p}aV&H_X-NC}bYVItk~I0<19c*n`t|*w{(+Rn?Z1*h+LZZMlL>qrJ~G<rYMeTB}txWorn-qiRad0*R9Pjd2S+=))rZ`i*gO*M(Ws-x0scpZJ*qBqF6q(N7a='
        'SKqe?qR_s93%KahS`H)MH*#fGYAEtEmcD*np-2=ylPBMQ14Lh0e7Z_9asBbAh8nFMD(wNn9<vBUb{`5E3x9ugOJ!4|bWU7p+}hQJMr4!to>@MaHvZ76C3Zhi'
        'uD@-8BC<hfC?({0aSeN;T)!;Y4=-N#4RebI{pjv6VWusJ;Et|OnCnCNSK`6u8)jco#!*W!QP$PLCT~O%xd?~$0F?BH<7B*0ZgFiW@)Km$nAE5Xb0*3yjNqj0'
        '=|;H)5!6fgiE&-j1&)I{O}XLdB%JCEvaEpuxBn$hjOz!va3-fDXMfFc+h9n5@cO72vmDT}gQ|o@_(h4UN?7l>0FNqR+em=OcTou|?>cE!m9Sj2%8!?Cm}{(5'
        '#77C-;SQARq6tr(3KrS4eCazS8`>OqquiqNPIO*_V#(3ap(cN0T)!y^5WyKVwvqs$=;4OAe$~RRMCFgdR&MrR5+3Ln@zW__xiGFjIUSN{)j~~;Y<TJIo<#z$'
        'X~~_ER9>fP$rYsdXcEn-uVfuJib$lDR}w}_tgO>jjw`W8Q|a0g`v(Oq7s>@lqeD{Wmg_>fJo9MbODQyn*)9fQWTBy%*Ir7lwZv`qswwNZQ4H!k2_XyDEecsl'
        'f{dnIiXkJLhdj9<t_br;4^4#Yq8!en{P%*mJQEM?l?(lLsMXE;6@+X%D2^|L+j})G6l2mL%DF7Nxl`ZA1goga)*!NX_@r}{3eJMttXa`f9O5*HWJbj|2@~S-'
        'jJ=bsE>p?t<3>iV5~FHE@vUBsyqE@1sOYoTc^cR^QtCItbyc$bK4lf5<Dy2q3yr6A4v>8;=@2s_Eq6m)E41Xzm*1^?J*+>zNphWHX__!`1y!~ns^ZGIuZNrG'
        'O_62%=9Bk%s(+F~N&%>UQjX^r?Yq=ZQY_k1qUblF4Bu+H5?N~bKUGY;-CEK!tB?}Kr_GzME6(T(N$>qPw|J1w61D1I=sr{RPe#g7;@88?_vZe!eDg^PMhP!2'
        'oLlySYgBpnZ<zaiIEv0VVV3Payo~NM;_hz+2h>r@`QP<#lSU4!>o_QK5qj&NWGf!^pV}vf05>!pWEk7c1i2+?;14&m7s$HZhnLZPW`GQvvyTdl-c1rJqK{Zn'
        'lEdm=w{xH-C3u~(V>iy<d=de!9P%1viIv2Yku5-_Y=u5#voDx?mL`w>GdIl5)9YMBL<OcmM+6g_oW;&Hw`UG1N}>6p`tq?O_o!K#>Q^}fd{B)^8M8#aI%6yR'
        'VK>tlD-rFBCL(W)9gc?h`dP;q9eeqWas6$?&@XXETtsdW_f)-X$?flZ+7`XbQI>PkA&#akMdvGB<Rtjg`AUwa(joCO<dz-vRFzj1Way5Z*)-(l%*rN_Qkf|C'
        '1V%^ECBIN=tDp<N*vnf`bh=hlK)&g8EpR7Bovx&5C=XZZ%2jTnTwg;eTQhe*3S9-I>=GSAUnn<EkA5AkYA9Q)kf2gJ%}c$Z4BV;7PpH{a2=^jKbE9l;$!rNP'
        'x@yZf`qOglG*E6Zx#W{yTs5X^qpCA&#%!H7DW1|*1tvjM>Nm{IpY@(v4>B#X#cYYQOoSnUjmp?WUx`th{Pt2(ep{&59~ifv&R6#uLR{sobd>eUE^tF!VIZ&K'
        'ChCT`CC)nEMyPq2atpC!v-9+Gxj=3nA5HTpk?*;PL4N8+iF62B0eaSj6u0P|i+R4VY$RJ$TQcqfTY=}0U%xE+ibfTMcm?b41Jhm-%_60wkaJy?G$-BTQlwYr'
        '7DWi@JmqBa*7~?Pr)+30BZsT9A#UEOtMpG9x9sx!ZGjR|T@ETl*pd2#xPFdI2>z@FkxWP!rRxLY`fVb2gRQ9$Wsh_@PKX-{wzE_x#J2j_g&LwdA+CNj0%rMT'
        'sZXtWkKECO(?<2exY0@iH;LYFjO(k+Hvg(Z*$d=mMl=c0X&A|ZWY{(^uA#8Y?v-V?yCJS9<lU!t%7nP$Z*0o)6%~lQPMi@)2|3$Wg#J>xXjUW#5{KkXAu2*J'
        'SxiMpo|Jkfji{tRgsdu2$&Sfu<5i;8I;u>=gcw$gRC35hcw<}xupH=MFVUbxM`er6$$`jk(={swdbB&*fV^R(uLI3w6f07XMbFHnT9IrxzL`o?`Qj34CEbc{'
        'bWxiK*FTx4ju3xYL0Ct^KYH4zQNg)iu=tVeydZ9ywRpPJ{7yrz=8)Z19tNGOBO5N^^^G#T@zEhqR8Y!cOdB<gtCX1I?oN>F!;$i@aiUy*9{CrqQMcDA8F1T6'
        '=SR=<+mzeBLMOS5!eO9H8zE_nk#x2esuSq~rGXr(=BSf3IkrcqnsTK4>0fbyT>ql{Us?*^AeTp!HOT4Khp;Mcw+!@=D>+U>ZWsyveX8oFL*kJxJQ_xMjS*Uu'
        '8{=jyv2q$62NaCtY;&C$*B^&tPQLLp<oeK&J8N#DT!0jWi=K>dscSbP_=q?6bv&kxka0A>P%+9$R_LQJFs^k+LP$c4=x>Z0AxYWxuCvwAy^zZag{_6M22P|K'
        '<YH&KNxew*ULe=Ena1w4j{bW1!`mck^&Haz2$x5eZw)Pcd(koLez@hJXv<f>`Q$iK-8Y}4x>8~`{gZ*hx$^aJ50WG<?cBA|g?(iWt|)ES8jk$d)|~5by1;dA'
        'C~}QkmZ4H(-s=4~w@{ES6Ta%-hjUe&74?JER>u0x2SesMSpOg;q~tYkkZFsNcp2LSnYP<-?jQUFx#wr{C_ALUp!B{~%F=`>clG-u3B8z7p#q`crF;E@fgUBP'
        '>vndsbBH-6%B?6bi=E{yy-{u#;#@z(335wbj5!Qtf?S;-oX0eNg0!}-BrlrqS9HEoTsf*0H5|l9wSV(Tl(`5nG`<Rt<)D)z=?1wztgxqLm9O+dKuj@FZoZ!E'
        '<qf_Mm|LDQA&empk;qBs_X10Yv#-8-I07-MhDMu9RH8C=)HO?>tTMJjpHOwi7G^PUx34gk>U0V!HEW71Ljg{hD7V{xsvqSAj6sgX*f&y2fLZm;r*#B3&g+aF'
        'JzQc@8CwT`zV@E>mZlj^Y!t?FjoZnnX&62AH)&#Azs;zAjA>%r{5=}z4bepl+c_w{gZS+!>V&PGV4&%QrJEdj43)5?YQ(?L3ClGuf9@viX01y7Ynd=Nx0Xu}'
        'iO>~OlHPr}5;T;R!$4d?s?hP#-^zMv|Dc{Ca*V%5Lrl$*B(iBSsaX>5yfCIiv1H(K55_6)q@3n)Tq)lWx0F*8Z>Q6Z=N%(T^%mX4xPGuwDimoeOat>Rcb418'
        'aZXFVC9;Qd@WQx~2j^Ve<!Q(b2>p+9y$!iVi`>=6dfTyW5lEujOjHfYSs<@vRtza8uj8vuj9aWoV;nkaQ2XY8>L!Ww8qCVv%GRwCrqalz)8r|S!CmV&>enR%'
        'QKJugBmqN)eo~ffZ3`vPhZP#KMB1LM;dGK?Hlw{Fgbi!0gTxYqg;88ol!s-DCAd7NnINM^{QC2`cvTIKYo0w^YC~<IgM=Y5PLS)jAqV2Kzd^44`KV@h?Z&tT'
        'w{nJ1jeA3ETPQ(Hm?y;bFM2A^C3sOFqInn{U~Y(U^`jY*L(6*<BW~4&R8k<G1kwd^eTYtl(!JY~o3SWp&rU}fIbhO6nYUPips-Gq>rdc>&fWDJ<$A$`q-b=3'
        'Q7lPm<IB;I>_WLd1f}C_qRY#E*~0a&crPklNrEKO9T#0Ub9IiGGEvrzk%Wa^rz=^Il)Y|Ce|3S;Kvp(pdB1Lu3qeTea;rW;uEEr}RhKsbsYTmf5ON^MXf;d9'
        '0U?wW@@cOmEgxv*qG1$HQin)u&|%56aq?;cqk<e?wW)k9WP1GgIs@doYDN#7@&viQ1{9-;|03U0cG(v93m1n3<~HR<N!|i#%rBH%c$;alA0}Vx#>qTBd7}&)'
        'C*{j#H(_o_ki`3_5tib!7nM(nDJA?SYDg30`oTa+zxb`5rov&XYat6#*$OX|b>rkUQBg&SR+vv}wuF=NC7lj3Q)ZJV$PFb0_T1KKC_Pa_nJ8D@1xotmK)+G0'
        'e{!_9l^2INCzlN+J?6woRo_Zlqf+B}gG_Ivl+#dWY?ebUj@sgZvTUT3pMaY%jj^FJ!L6x`EuNZw@kBLa7AnEB>`XVz#U`1oU7?>*qwZjJU<!@qB;ar=&XIsj'
        '!KvF%LVicL$_r=Sc!|U;1kIW>QX;a@VN%sk3Py!V7rxe1Yswqcm`OQdt`8fHroz|5A9vTLzL^k3_WBg#<_|L(thM=QSJug|IeL-2e~z;?C-o6EZSqm=5tnon'
        'eJGDc4XH#*@+vll1Z<HK@1dMvLnmLii*c?Y#w7<j@~u!7F#_|UE_hp{gg_=o6<)$L-+YdmHnFJoxxft8^v&mJqmii29uV^uC6R6@D#A8On&L#br)g+T#K;fX'
        ';I;}v8up>=RKJZl_%E)DH8aV(&~w&F5tzW*)X$;PrK6DoP(mbB)lCOD%9-*6xF>1oOq6bbo0~#bG)q+BX<WEw;$;UwlUH>V6j#d2tTRzgi=aMY{4npiMp6kX'
        'NHaJcA(Sa~B1~@y8YF->!Y$&+<Y@Daa7*ANR55WhdXV2Yz7<zeFQ_4uQ$Loj^TLVqOH&ush>q5&L4{Z;V{%<*De0NSz{q!&B95h1=R~+&>(jHj`H67NYf$h='
        '2W@V~_w==AuA#bjQBX>OsEUwgE~)D~O&wKCUpq~G%NKT>NsXqc!o1i?p(!0IUbyy(4J(z7jnd%@VA%2&h`SxJNL%MB!9{+yq7$_-lQ!ymO&LW@Q739f+#iEZ'
        'RBmnyg%KK2$1t#xRghFV#vU{)R!6BCm7W*I_52)@j1pc5V+QtGUK*#CtYXA*!_Cy}m`8DG$f_OV(BV;G{cguV`#^C{REUWlFSITn5I5JAMt_X8yfAKAB+?8m'
        'Y8WM$9`oMo=tQt3=L&8cm8TcRsHCr>`ZmU)!VA-k8y(vi9&tn5FfykjN6n0d>7<2WlkZe5qaX%HP(v8UxOWX<VOk75{g~`10oBjk99422j+u~DRPBB%IS<Ds'
        'nKOl(>z56jDV?#rDQ=}-WF22bqobf;tEnq_Oz#v|d!+i-pC=`noiQ4yFi&OkJx4E2dYL0STtnF6`xw29qv()sul{A>T1DcN?oq>pEhh3DWh%-FKfIqP*Y88l'
        'gJ}{s%JpF$6Fi%a($Vg$Pn6{?Sje)8-YC~q#qFk~`5Tm^%xU*^q4cX4%>^?T4vwxWeMLFq$v9DNfjYIdbfLUZZm|L*JQ<g8p$uEBz!i|6Fw+(+q-(y93KK^6'
        'Fk!|O3EiIPO>n_n!vU_CUDZ%Zyey1mZXd&ZH+2@*%5>0~DAUGD1lvKiB}tD&vulm9Bk56`&RCKj1VoxGGqa;)&r%tidG{g%Lp79aJ`C==P_94SXwRRyUyWjc'
        '%_8ZV;@LEm<UHg<Rb{LnQz~iBtC*6c2N~-dW!OkL-e{e%ynC&C73CNd#OS^YWnNLHINE}0DCGqxuOSJb&uh**Df{Scd&69R1M(ge!QC)7dog^C6qUwUI-^oR'
        'pfQ$rk1k3oN;&~EyH8<kri)S@lh6jr^(TnTxpHlyT)$2jcR2&3xW#MgtH{gqqC<g3*^D#A#hYr(HhQ0AowCp}b9O5*vz$SciK&#OjS_`isxgH+Y(J_oGdcuX'
        '&fYNBhdzvm*R$=%?Y_Z{iQW2pNvk<o(y5Gvm2&i{wq(+~>?2(V8K|Q!-+)AtGz8=dNG=OVblxD>Wtny+AGtxUabJS5IXT=W2{g+_N(OTmb&Dn8D8A%v$@M0k'
        '6LgG8RvF8P?Mj!=3*|;i6iG4Zj2-s{;-zbh&2ALg)``-uC=){wgN72#C_NtMGyf-dM-tDX$7jf7>1&q==G%;+DDz?4a+_S{e)CDr*Id8(B*ko3&O-TQ<Vrt&'
        '^GUjB^g6=V!vDe+Fd@dKKR6TGS8s?e^P~GS<BYb9Ak)Ew!}`~$)HAiOhg&cq=PMnMu7~}tnk}VoJ{aX~tX2OYJv6e96XPB*p;ApMM#`B+|L1|RyrpKi5TN^`'
        '+wRuO=+flXFM|#lXGukY$H$~X?Sr8(p6{CvdU1#yd;Ngew{XeP#QZ|IMQ;q}d%4m7d0<R$nVBTf(2a3D0mz6}PIF?dvfs0G#CTEX97QfUMx7pnOyZvDpJWs<'
        'Ju@}7(zg+>MYAN=zj<_kerM~IEF=tjw`3Wjuv90=%@aZnBhg(%Z|3*NmpcRb0d;dR-Oy##&hnFT^`Wx0P}D3wi;B@*BXd=@l9$Qkn>CDSypR*)x@ux(aA`Nj'
        'HQ7VKBfXT89KL%4I$>lT&1qEpOd>`htI(ASK^&Gz*DY5_B~xfRT}Q4^oIRDULlqXiN>}+u1}(U0$qi<vbjD4Xam!a!F6hywO01i9Mz*1lRq5Ksk)v)rbqp(a'
        'I$cQ>N^q>2k{eu(9+j@l2OHTp&6Fs#MwN<!QCP(t{lvJrL50E5_|ZuDwwns#Gd!$!h=qCfj+$i+A~mK|L~0P}jVzW|A%<QDjN6VYv8X@i5=Nsd#S8p$RmX@g'
        '<Aa7V%Xv=?3nf`KtrK58eh8(0I$cQ=cIqlLx<+((61?3ow?tvC1BqryD$qN1Oc%=ap2A(Dm{qoBjsgi5^Nn(gvM5ZHH}8hIezIIM+0!T^^!{gVmQXbjZi`<h'
        '0ekV=Z3Nd&Wq7rXA9?-0nZ|RnQPeuBAlC0ott~A~D}!zKn25<8;=gyQOw)SVom1uIL++df(|VD?P;I6{$~H^w`}P}2M9iQ?6oO2(TD{LcCL+oPj<z@L@e<`T'
        '?HibM5N4myV3G;J<JDo3!;WFXY+EeRDdPVIrlaXaoG@1>yD~5_=_tv)@a8Hg6Z3rN4uzB@trrL4*m|;g6Xfc-qn)A~@C|aitDp}PM$|x(458BL2AQ`|g0>fV'
        'f?WTmkK%@eqNDVq%wwX=YqZe0V|N-#<_(F55+hyIIB!>!)Y{5UbEC`~DHA@N&R7y6O)Pn%Tz}cX1#GK2V_hFJ3^bH!%$ORj+y=@O33t$P4C^Szw23@XuHht='
        '(PXgD*7}{2acB~fZc4}CU~aP%zItlTsZ|{y*UC>Z`xs*2RFKS)lf7RhEICNoB~_600;GZD4RU!!(r93V3-k_>EE+RsWt*iKV83z^A0L6VYDs^k1l5;vI8<~;'
        'Q!vsowZ-gJLz0A~`=W}Gd;O92c&95gMt7lO^f(Mb#h4<!MCH%P-X%NCb|EF34hrk2v6WJiSLF=TK$3+Kw@5W4j7;>~(m)Pvy4TrC7}FSer+}o24t3oPa%BK}'
        '3u=WM<ob2|Xhv4JO=h5V+8EjB;iOxV%tkL>1qmaWJb!^)Yk;Vcqh_n=C^MSwsH0?_DpyXLDZ@~v2i26x(~pe1p9|&skd|~D>@8Cozeah9IVW5@s{1RXtc>DQ'
        'Y?)~Q)xxx;-$+Swlvp&BwD^*JP)A9+6}^Irk`V{QGny?UE$KMdFO+?KMm$o#p8fbzY1A|eQw0|l)q73iXp8staEm1>*{5$l$;nDeOZ{Z#-XMNG+^Q?_0?Id^'
        'q=?iF5uv=vYcJHh!mG-D+__!dyy;F+Q$t`Bx$WLceoJO1tp0^6RZTwXUx>3+xI7<jX*TW+>NlT^ypHahhYVE~XL91)@-~g0DgGOr65+^^HgVRsybZz$?ur<k'
        'xaCacs1wib{z7HTnG(ij-Pnn{1OLq@1D-(o=95A(aR>dxxmtzVX2vz&IJYDm1x_`n_8gg;!eo(wbGsvFKj)5@=J#76M?s&=m6dKW?hkU+k&MWxee+4C6_*j`'
        'zSB03@@AKHbGFJvqx22TL`S!z!xVRj4w5&_^`V^g$OAZ|#$ciqCf5hzX6eNARPlZDkb%XB?KIYA>YHg|p~IxoNzPc6wXzA)U0j997%`MCI!r1m@s=)_TO@*R'
        '$#qVryi1rRqAy%t>!xOEF&#E_n7)lh7Ak3JMOS*$VHWx}#-_fU8K;Q3!#B<qCOv#{m^7GjPQD5r-UYL7X$^$Djb^fPux|ytg!JMz>ZBFFe>AhWVdjmOv}STT'
        'X=QJFjp2rhHIa+a^jv#4iE&?JO0Ys&F_eFyyw$9kaTo&C2^Y-ugk~gC9~x`7UEXCz!4l-%Aoqk~rwL`cL6$9}$j!KGH^>boAr6zVG|omw7)CDKG-En~+1M|X'
        'TNbJ^ON-9917u%8<{{TrKqg*2a+DNm_geRaB72k92}?$ij^!$06C%CrRl){j@+Ih&q#QkQ<D(IliAb4YY^o(ax5ntr1mymZSC5py4RiJUKp93IdzXX$rwW)P'
        'o~OQ#ZHBV@v`0_uYsjUC25JlFNjo#W$HyRh!uEahs3E}n7B9?g9(l-2c1d#nG08k`p+%=3Y4u|u;QDIHS&;_!m<TMc(&nrtI=hSWMWe}(S1;F7+|wAGKr@al'
        '@SyWOUbT*snyTu*!Rbd8!Nj?Kk|c>^TAhlMbO!Oqg)?o@MSP7hxfjmW-eJ_MB^@Vs(y{}oI3sN<Bg$LH(8tYV=falP;l{aftd25*iE|6<Q<76YPn=s2HBuT?'
        '#~E<i7<F*rT;F<eY+tnVyK%0|I#TS_Pn>zh8AkW7iE|A;=(sedELTQ`Y(GMYqmn@9EvXWY2i2Z&<TSd@TT&(TKT~;&dliX$Rh&#DV3WFV))mUAM+!Pl+AfV*'
        '%L-13_A(-5*-9j$cH8Sf3q9H7x{fn)HAbsp&7PiFX*H-g@vl-8&sX8?pe7v;Ro>FPl4+Y7ZzDI_W8U(GbNys-W3s@+xqcEqQv43b&mo`RV))MOnA7d)Nym@I'
        'GRphulK4=iPkV06ycJs-ZE0YMpP-tP=@Vn<vIaAkF<L-1r)=sBz%CQ!!mmh2#L<%+S?JasKGEuzjF4_lC$Fb$@v1pn8~3vM>siZayX$qF6jO4it<jc-V4blY'
        'Do*kEm}Pt8T$kl01J(46bG>trf2Mj-9K}(0znN^*89LRRj74Go<qdOt0RzR+b(%A7#2n+@>J2k)#N?JN>#U7q61G!W8|hfiv7woh+2V}<n=sd3&&i2BszPat'
        '<jT%W=5~Lbp7D*DeJJ4u&ag2P*DX$Srj41A@ncEHIi_KUZ*clcJFVjsW=in%4Nj^W_;D|s%R@Pi%2@V(_~XXiS6y_WA4=tQ-)gzILZ_Rk`moV~tA6v4j+sQG'
        '>ch;nLj2}o8tRB|9*)Kvd6+*iA91@x$HAoeisQ&$9rtl7$<!7$ioW{T+@i}qIsfDq`_kPheDjdAmLfa#A#R|!B>F>M0h$S^51GwO=b9VlmZalmilP<;W*XO$'
        'yzuWZ6G>Is0ciKZ)x(}tC0P*k?~}Wu{_q=^Tq}fc9`XjzPDp(?#vOAJtXb2MFTr2AVCJo+53fE?nEO?_CrvkTZr%~e_e`^F5^{OZs!~puz9A;}3gw%Jfk8C='
        'n}^rPWB(1#Flq{Qb2cIgA%bR3@~S9`Z<wnWgT{>Vn;Yhq-=P(K%M5D|vbn7W<66O$Z+OWln)uDbYwU4UNt;Gfn9#pLDGZVi>L}^KO)m(Av}rT}<nL)H6TRp|'
        'y-}`VY(m6bWm6a5k_)6Qd(5T#-*>k97UkEHzk!)(^6z!h(zvcRbqf+-osJ+yhsgoNh@Ttg7Mw)BPoFTi6c5eLTAMJpTvZ!coPshg?74U1e7tLov-p&Z`I#{H'
        'wBu-vqr+s2c1`DO9<pDjTT|A1Mds4KbCxEtxHqaXiTB9jOq6@Bil7F`3;Fl3-OG&DY%$*`x2QR`aY=Hc+%w^0IJ#4JAOvUf3ML&UZBY`k5rwot-i2O9As{%n'
        'R2BoE#g)Br?%68&Y3VSn;Ec#T`CDAx?F9&ekL@X`*36XC&`w$-Ege&H^EzoGvqfuAt?7sA(obuy9Kl`T(;8<Z6DjlXfCkDf0Hg436v)4$WSH)Y{+zO*koWtk'
        ')=MME4}J_E5SFg}(bL@|-?{D>mbpcY!V@+Wd6)1q*Dp*8g(kU`K1pti1<0W=qDR7Y&R)NT7?dA6s=kJhatkri%i&0)h;*wWAmU#&ibfjI*7lHNjPFdhLt1mM'
        'P_8!lH_r8!7n(R>(2a5nq!@Z3{*I24UVHQb(ohomGRIm)8M!&2&4Y@PmOb8mgOc1f>irAl>RZ!tBr+8%#kgL#3csjd_TQjn<^{8KE|e>6N3%Ve4qhnV0^d=M'
        'e1WW6c)?|Togmj$ajtp}6Xg1kLrl(U9b~>b;VU3R8)ZD%m(g@KZb1}{yIj>xIhyT-K0$`Ju$RXAswo4v20}a4lztQdCEb*c=AzVMDuk82jA@tthPg)5VN3&{'
        '<;R6{SvC|>Qz6OwS!9>nNJ&?x+`G!y;qwa@beMDzFU+XWV2&Cf*(wy6gO&1otHu;#yb3kYiZK}s!|!l|Oe;uq9;Ij?Lmop1$*y=BrkA&vw{vT9fm~mbKw|*z'
        ')HTLBYJlXW9UwPKW?JzT6(JWqyvrIw2CB&qqtP{tAp#PBX$TVo2ZcBqLLAN)4WPLtqo8ZGR2hl`-HeWkgI2yVBds6Uc@&T+QsM~D6tXfGCh(UvvW}j|5Jy9q'
        'Xrmq{%DSRNtkJ_nx$I|QR36F?$ox0D%x-*?;|D+FLg_a`BBX7%Dfib7Q3|9}Y*`|TSFRQZ$`#}&o(d{RIhkHv+<n!QVch2?9VEp;l>giym)DgGf!8=hspnc>'
        '<*`fBa^%L?-Z)9>P{T-5rbHKq3*%<3Q98wT2*~Y|2(5_-b(H8eYEcQxjD=Si)!iCOO6M78dZApt5QD%-G|Y!TzGz~wG)XZAZf1s5Z`rGHDXKqgQNCgM<{_S&'
        '{A~I|d7YR#t3Q+t1<AYqkdjn-9x+%mY)RlmnY5$!lIHeXOM8ZmG8>F+-54sq;tb<f^cyHh^4!<MJwxiom^}4i4sDFdQy&sJF(yxa$mr(LC;!5^g-+ud%6)?q'
        'RUYDX1!o+I)k;5$Uh*EP(9AXtS%8Mq_c10<eTd7)m^>Y4E@Modjx*HJ|LDfKWjn?_RG2vTyK}U8dE#u_<vCRbapK%A&ppjNP}8?ci`gx9>SI!#PR&%uq&%IP'
        've_{yPkl&CU&Uf7Z)qTN{|0aNjD3jn>NoZzv6{1vlf-JLG)BS6Pz=iRdPHbf_rxli6(ThaN}#V~@VY&T>O=P5;N&KXS+5$-HuQO2$64uD!4N2gx3OHM#uMk}'
        '#4{98K6c~W96tt9(1sfQSMgg=pT?{_9j41Pr%_+e*tv<yO{Xor?0Wv%hPKd>Hr-@}G?=-E7saqD%*5Og+z}Nf<tRC7FeBrYxKES#Jh{ETSzLdn>8jS`LJ>LH'
        'H`b)5U61<PS=gtW*IA1YEz^QcV{JkJOLupLwQ_26<YW~lWozW(ZkX*YKb5GRPlc8aTTZ`^n~ikC+!Nt!)AaTkFt<cFR}8o-sx`R`_x%2fHR%!2>G*QNTn)xp'
        'S*pV|lmrKaT^Gu{Wv662pm<(ENma&c^dn=yuHXJ-WvW$9I%hMjy5+o5QPQxoQO$j!-0YRcw6LzCq+*$d1PaQb>#AL)Z0JMHF7NDxa`hY;YeR?c8|CVe(>cvC'
        'fu3%X@}+;~u8HAQFLEu!{zBfBCA5>Fn~b>h5@qgbK{R3Fv@pRYY(^RFkEqDy_GXRB!bq5OHm_2`Ry#yzuopVwM7!m<Jrw^I?<;ox7q$*9^wgqaq$fJNZv!*P'
        'hQ7v}8L_jtHR~QN;RbC)Rg~mQLMbXr@+EYy)lsHMZhfMxTX;cLZJa2#I0>Jf8Acb%^=~5j5i(4aW%Ill;^tM93^0~co@Q3^S2vKEy7i`mq+2)g&<o^taWOKs'
        'SqDkFgem|X<fw(K-+&B#Oykl`Nog!sZWqY1Mi7k42<`%z*E?B;H{e^*pS^R3vqGU?x13R`G0B%u4yaOgxc#N-l#QbnuIrSAmE$bdaE|_BNU$%QZN<sRj1nf!'
        '^<kr|PfjBZCv6d4^2;XiKe;a7Vtd;9CpjAi&alz4j`?Y-Icfh>X#J>}lQjAes%e~smdrZTIO`FsAhUVrENx9+W47Q0a<z0B<tb%?T%*j)btJb<N#f1E#ivm`'
        'TIQ#z#-#gC<H}z}DL*V@ST$n~UJAIXk`}3oqi|Lu?P!}L=d_NKDmiXN6k}4paLFkYoTL%N<zQ!H``d0fJoVEIDbPskM)*>aj#ExX+Cu6$8H>OK2#vIrwq0^='
        'sHDwJd{25<YB&=&l9UQxIM-i@Yy073UO3lJ%I5S6vgJ97MBLkcNgMv6?zBS8!f2wZvKDG`eX6jQ@fQN1+$h)25!uL2tFxA~Z^$V$Ya)Col!dA&C3tC}O_b{='
        'nZnhXdL@C{)@$$HFS~9`c*zZ_N?MAU#kKM}OxeJNdi{pE0zsFEnnFX#y?x+YDV&u*LN8ON+R{5zdCa}KP_8iDmFJuf<BzYM7=%G`v&!~cwl6^&scUeX@~oi+'
        '3Hq}dMhkKES?;5UxcY1aPhNjU2M;;O_$aCDx?P)(LYZsA<TgWqBt4~Kjo}8nASe#m0b|?7pL|PMiJMx!d00j}yKf%mJX(qC57X6HO@BB>JI63_mhJL<6v}*q'
        'Gd8%d;tXU`#Sib)VufuIcdVl!NuFP53lfvKu<@IR5*8pm)*r^Jx0?QtiODqYx^ZsRePNW!Oq^-EK5wvp;@o^c=DQL`UpTkx^D&54VuX&SW^<bh9I90(rbMj_'
        'nN*2+^;T1#iAVF|mQN+^Xe}d-v1ZJ`-~vZ~MHQsHUyUI80=eCvk6E;Nf?PkD8GkZ%Pp+ib??a)COI@dB9FpB{9x^tWJhRGKuE<I0>M*Ia8X7`{vvrj0Ivplj'
        'H0F-$FeA4x>4v#BnF?tPsp!pdN3m(YVi<#rz0O(rjb8M)({a)pG=1$sVWVY5R`3nZQL`J=cQer75~13SbNytZ;<=QGbMyV`&@fM&{VnA|Yvamb_0~6LcFGEZ'
        'N?X~V7(DFtca!dSrFWgSb=2%8-JU~_hDWH`GcoL#-~FAof%!{R8)@bY0mp`)|AN`K6cqwg`J=^+zI!W71Weo+X|%1(pyHRgU~U#;QeUNgw+53dKssNlFg;EP'
        '2}gytOkiS4n~KvDU2%?GIJcOD`4l+N3Qj*ppCvR|8Bcj*CUdW3W4v*08Sv0X6Fil+bh+ftO{HyQ%)0nRnmN(W15afw3a`$tsIWFTq&q~*17=!%KWfS(*t=1#'
        '4@U*FE8>MAcu3`EE}SH|m#xMzQVv>dc~`pb({ZXWMZuRX=q349C{N+KZ!-&B`y53b^qnfZvr3!Yt8*4FS>J*S-ZCn+<WFuXTM7(cjvpY?*rIL0MH(F#yGLOi'
        ')=N}B8ay?o;m|0oZ8!%{!o;}+Q55icKXGosJ$J>;Pn_%DBypeF$1a@hExhOy3tTu?lQOKB)?7MHH+nGYILTc`K6ByReCv@#E>ug>Xmv9g$+sMJob(Xm`sBvB'
        'ep^!ajBV6$5?@58<78Yh-|E7-ejhHV>0NunTq!hqJPl7kgXt+yXcOl0eOw<C8VkKux#rkjC9;!<xi#97I4R;qskBYBysts0E%S;?sya;mq*zUbN#-(<wO3fn'
        '<UP9D>o6($l<j}QTt7*lbUsd_sJivPq05BqU@fTDOrvL_?C=-NvJrFCF(;L^5VLY0uCbQPrGzr7IUQ|vC_>R#D`!!svCzbsSDbE?mZ>;hCIE^k7!vBH&0>^)'
        '#HgE-k;P2y)y#=lnY4gzPTxkW;v44reHslAM|wyxXXUk)olj#e9~hOSH_Y`n$VmNaoiNu=rjc55MX0%za{199DE4oRNj)t|R>hcumw~!IjkGOuDbD0j4JB`N'
        'O5dOiS0$;AlITaAgB#`YvkM9e&%%vzEm*>D#iOZQXt+(1Cx6rp1&fXonJJ=LjkK~NLN=YW6kRiqNqsr#l};_GN?NuVS`cfb6|OcelfS{48I2ex&h-~!CTqt3'
        'ViM{W1=0kGswLf?r~#<VSM6C4kh?tX88%`{97Crt&7Su@^9@d}&|*<o>k!>hns%dHKS%o_$GDyg<qAaJ1upo%eu5w0J4GfU(B`0L+9bF=h2@#5r9PBb32oCi'
        '4=eSq?VE=s4C$Z#kXQ<FhWe1s9<m!UHluCgWU6Iwb(y@~++IB9P{up@EOSA)6*N)=gnCIuNvDJU&BMw*7``5E!EY-xThSjTSlqsO$S7!fR9z@{-<vWiq8bGz'
        'iB&w|8|GF9hZe1m;qAR{_1j^z$)#XS`#wdYW*PwKFv%IYZyriO!|;pwa0?0>BN38nO#00b;@&9zc84x|Z%GqoT;0De2Wbp9%=H<a2Kj@0Y593Kl)@k6|Ei_4'
        '%gj#shL!YMtlvBgbZqEFM@flPY?>{RK+8#4RLc6HM5Dv`Wy>wM6T>*2Z<L!a@5tgM<{zZA-zgB5bXsw$C@F09-#lc%GMRprvhp2XTnwl%soX@uq{5W<iy&R2'
        'EYpzWAV@mQT*%`U6{f$s_|uU+g>BLT*?iePt4?Q%rfZwq&ldZ;INF8jDBWneqraF#h$dc~jxzh#=$(F{++5tz-K9;GWy{4m0<(#7%ifSh@66GaK;o^`mZ3c%'
        'Xq4q5fo@^yi#bw`)VQj~lox~|9-Xr&(YOZF-b{p-=!A4*UY-2igt>kp&V)!qg$w2uVvecTw0>k(^cF!4b%}gTvt}EEd7@Wg;uE3Hx?ygi*H8csK`$_OTIS)z'
        '-Y~adS<ZYMrVHlg<5F!y^UWLPy6N%uaTMP$x7h1aEJ#Sm*lo8b!)aI%b=Hb!_d@@tvNjI|VAom8^d`YE&ADgegb3Yh?<PN=*rcnZ#cQNNK)7LUF0PzIeC~$1'
        'MORd`(TPO@H~EjBxptzm=rtOqj!|c;NYal+NJ%`y9EM_c{Yrfl>ri5!wn{KA`j8z`l2qF^{(A(yoq`%h0&X{jw9ddIp$K1o#I@GKrH<=N6VVz;lCI9^Xgh@5'
        'TE6cd(}m0wmO`$i#ZAsgEW}3h4a_{sb#$2Y@*@R(!Q32jN(o%lVP>ujs{aNidZFqj%oXKmI@G>FNk)RJb_FFH7u!3DT6)u$jbEc!M@2bW`Q@UcEXZ(Do+!7-'
        'o(lsMR~O3FUbIcC)DS5s86!(p;YPVd59A}{w7OBQpLC=BThdVWj!ca?<&Lb+76sACkI5D)Wf{aoKNHoKiTi@9>*u>Iajn=yZj>8L?x?9V(~RlKM@XQk8`Cp#'
        'rc9WB{6f8T`nn_yCUFvTm`0PHZH%JCy9{8IkV^&0YtU$DH9&5hWK?u^swL%IB%z=}lwFWf3K~Rem}mnz5!MAEqTDgTav)qjS0hDoNkP~tzi5d@11Q`!t|smY'
        'e9^f|@3HK&ZpFbz<`G^HH$!DEF6d4&Af}a%2(X>X)rKNBHx=TzwO~Z%J4D*ZAqu%6E*~TLOe1n}<(W{nQ;|mg#i?5>^Dwxh(v2t<X3DPeI#RJh55BI^lt%v4'
        'L~AtVZ00r85K1^g^SvA4@{G(g{`8G-`LSbUxH`4Fqo91_p&#u?6nq`=6%%$fjy41~qxS#ZfR(>T22?ZP2)msMPvVeNgT~R0z=$gF8{V=c3@zj^FL=wZ8OT#0'
        '{UWjoOKj5_hQt&H)p~NAq~^N@kFm4NNY&tRxY0i6g17#?kvKv=qYyOaYZRV}FEax-tN6Gy6BFL}mY-9O=oek$Z|Hxbof}F-*^apI@_SO1H<^Lk$}{<i`sn7W'
        'J*#cx?$l@UN-$$qeU=&0)AVPNyHfF$5>2z>mNy7gKgBV_cZfQ+YjMh^oS2nMv#o%@jau=b{z=;4mZ(3gX{7CRh@Rpd{TaQ>D2G=e62I^@RftqR)i@z;IgF7k'
        '4HM$JTV3rt`Pa$s6?inkWxTx#(NVcGpKaj_t(jZ=<{^#C7`dcAj1;4GH&Jf!9h>>+eWjrssnRr2Zth$djeaJ|&1+>yN-Z@p@?*>KOQcTmPSF_|sol|^B~ngK'
        'e-@}jr45@3lCq~<b+$U%mx!CAvDJ|$t<6u6>ybq+o<l+dNzYt#x^(xbeY*xB7#dR<RZ=nwH|fs;m8do8g!Pm?F^)q)>Cl(S8>tgk{xw~GG{QPLCr0A&2D!O&'
        'sA_zhAlFZ#<LOL&=HTDPgHdkAkYN=iHPF?6v-3ELo|0Dy>+rsrRH~zNvMrUYqAbmiw4;uaX-T7BrG_#xAs|hZTk^uSaf#nZqK2(f*E1I@H=VK$adC^fG4Z|$'
        'c~r_GFH5fKlx5Hvc}JD9DDUZ{s!^8uj+d-Gac)5&VkHUe2F}$v9rFdn1!MU7K6u0RHtNUyjdHUWy(1ZTaG~5H-$13okk7vxQ+yH9jyK4-v2p}x<p#MY)x=4o'
        'z0?JAb6>;gz#492u0Idb7<35=Oqx*A3xfh8+6ry9WG<FKS1Bu=@~g;yXei~S97)F;<(})!Oy``Y+)|{3@Uf~drt_l{k5eft?f^*++Kdd8YcQ2aNY;sR4HqLS'
        'aa3FM#OOcO5?p?8+`xilN4T)X>0HfKE^Ru)NY`J86iB23OHeMK>(qq|Sq+n%R;6iY5DS{5#J$Yg7M@%SWi#Tx6z<*@hcuMYM3&kb@c`DS$c;p$8xw8v>HvdI'
        '4mEkFM+^8ZRZA}n(tYpnI=YrIf$I$&i4WnhjxN$ers?QtM#(_1fzGc!bsME)6W;PUgdWvZ9iAM$bYQvRE#H&M>4-;|7~Zvp3^XUC2K61BxWRP$zroctV4!)5'
        'o8bInA7-O42uuT)aFM-gJNhz-0VcRLU~rK`Oa({9bjwKr*W_oHji13|#5Hv#pKKL03{gyXO;if1>1Z0ksAGkg+$2lnrh-G(QM*^ck;jRs72b*2N1e3rMFST('
        '*t-I*jh=~)wg%B{4HdboMF^U1aO>;S&`6F6_HU+(%o+-@XuPBg6aL4IZl#|5Iclag%h541HVqti4cyA#;QmN3k_Ruk;NR%}_<OZN!5Do-k>V$}+J}nj<TTTf'
        '<L2wBrW5WtMp!7OBO-MSN`6Pz`WVjSRCKbt4SnIe>Bvh}45)#Voe%BZ4Q}~SP}|D3ksAq+#Zl>GwhLEf3OKljW=-2ssNJANgThPFgW^xPtby|k=Exejg1nOJ'
        'o_Ah03KY=KD3)tOWt;s3w*Zf0en{#J0uSpk+DGbeXzLYp$a*DY*Gwk{lFh;2rduvZg?)}5c}0VlQ6C4@b`&PaS+2vQRzy7NciT0l&5drNW46H`p9B&wTw_uh'
        '7~E<dc9i~g)TISmq7jPMEH`A(t*Dms%*hQ!g~q-o+m}YmIBMdv28|Li#+xY6992MZLR&sHL_p>5&+?Bifv9Sr-!@lNVH+Vsu8nrv+A|twus5mC+L+6uKSTJ>'
        'lwR!_HK6oM*Pe|j&QuDZa9P_ejAA+x9rE)wO1QTov$5k9TB(x^-qMi$HD+Oszql6HI{MMd2Bkk_<REfN^`Usl3;@?3<}p_An}?Jp=NxsId5lQ-2IjT*X)rsj'
        '(*n_YAAR+=iv@n45a!p}OCvLlw)KYy|L?vv?++6RN*`2P#!(2Ib&#Y2LYpABeAl%HPLQkDpNVby1i9uHA{i~Ao+G~7iXzi%Xq+`ZGO0Z1&qlPJ^=EMu09O?s'
        '12Sl6sv6N<o1l)*GYrM6_-YRlDYSQdo%6m^Z&S&5t>~D-P|7zv9PM(yc}OKPRbnc>INDQvgYVi2Rgxn1lAT^7X{WbWK~4icx1M1o48im}LZ)ldDMWsj(l?QW'
        '#MiQwe{EkIcf+Xp)%Ti_Sk6h~XJ=GPEkTDzZHt_8Dm*`AKNDVCb6jHpy8<tj(IRBRTm7}<hL=RY*51Mv%Z*ZBeUBL#<*x2Aoe?bv6E${HmC-|0*(sKz22x>X'
        '7Vn)_Hww5gT7yh*%coGH;3X;G<R#%+iP2?DxT*Cmk6glN2n)DnQRcFc^V4is8NZt)JW*^{=p-+v_iekn60nS}a~HgoD?@`4Y5xMiHEo0jh3w=Fa1B+d3vGD<'
        'T!W#Z<A<D;5%FsldCZ~D(|CU6U#0EIG~SAVjesr&3O7-nH%`Jg^RdG-ZsYycBRN7xW8HdKmc{`WxHVirz8|Uvu5pGH=AYI|1Ein1)uG?d5Woo!^O|7wT!>KF'
        '%dLCZyyINPPMs+}Tq~a%`3R~CVjS~Y*KbP3lTd?xQfm!<<LZ}zkm4T6j=O~1EoW{-<a{f#Ypp6E*)+#EFq-_*W_(#weq~xFO4LM3aJ{!784+F7@!`S+H}P%W'
        'Kiy;8#J6B)wwAn06W{W=f;z8f9iQh?q)&Wp^^wOIu!(O84P*zSosWjE5xWHnCoshtkvC@5vsJ735{+Ymjt_|(4e>90OXR?9uN?amUtJ?KO4_}Sj}f!-Zr%8n'
        '_#ljd0D0nTtE<m7OjGfZ++<@-g{;uhYEC#v!<eM<vk<V;kwf7p_q=lKPke72q?Mq?PlOY6a?<!oEhIz8G<-Ddh}2BH<Es=Z$XPt`{qZ-e+&Xp!LnlJD_4lMB'
        '7wv{re1U{8mzMAR930G42E5yk>f9V+()c-wASJX@@g>^Jg^6!@S!%z!foKL~+Q&7$^8&a$!<RtYBEOsX(o4#UIhZeMI5h*tApuF#fORDyHD6IBDDzng^$Qok'
        '<z;b<H5Gnp25eU&5EWk?op7UOz{&_H@lGec<u{{@TsCDcACnvd8wndd6P!j+NQi(?GoZsQrAgWQ1|vQX4LE7tbs2EMcQpV}35wuMBK|LY3kV#FEWA+xhT%VJ'
        '0C}IOkEXa)PSvuLkZw9EKI*)q4=O(KgXy28;&bEBaT-2KwuY`-u^&U9=&+^1OXI)|H@t-sxJ#+k8{K+PS5yF3Uts1ehxI+8z`J}MfMw;NCp|aqw|=nFK1@yq'
        'ji6L)(bVn+7#DzP<UDkM<HSv>{YFq6x?;adJ@3^I_#GczL}b(cdiLY%9><W1PCU#Io)GucA=!8JA?<5v>ZLxzx1^+4dxq*hdi@!i!;<u8iMybR=uW)&8n;YH'
        'Vj^F0V|2k%%-#`PjiGuJH}3WGWDO<w)&bJ}#OcrQ+H(AQwx)V&c%i4)p5-yUT7Q=O7%QU!Bo&8qe*;{-woF2`Pk^h}Mso?=88kY5xtAS<vTPFCcd2D`iPQ1X'
        'pV;ZoGWqTJ^=!?DZ~>Il#Fy55NMxA$#JAo_)6Ro3o(o@EV}Q|$^v1W|s?&~wUat;sX-&W2v=yIp4oZB}lm0BBX0Q4)O4IYGGE~gxi0!<}Pgmt#$x-7cJ(o#)'
        'sPLF#B^&Y$Z}n;DVH@12TkPxTr%pd&5+W)*PeUaA*{Dg6O@-%~QYv3UV<)nzB)+c-kNeb+HFnaIlnj}UkItkeX!sgEix{ZFc&4;wA|vAUzwcOeEwJP!|7&-7'
        '%gAy0qrhwEsR%Qbm#>XZd8O*`(6BM=^Mbc#4(J@7Cb~88(aShz-qAI>!HfaCh%VL)CROOn($L;K$B~z-Morlu;uz7R*$xpE&XYn-rVw#&q`Y}Z^W^O+s_AG?'
        'B%aj-x28peM&j)#=o;O@MswjFA_Y-vMov6x5^Nf}p}=tAMz@kr&bBmeIk4Os5EWj8Ts2~%_@K&3MTcB1Qk(c@y1<n)v(4VYiOKM$C%EOAqbo9nSn}_?U$Z_8'
        '<Y~Be3NNWwtz!<-K-bocDOZ6-wO#6DOzX5=+LMY@<Z9?Ll_F6y-Q5YSsOZSghOD8hbbw_b2*PlQ>(WnL?@*}vV*Y%ldu3nKXsGtnXy{M3(>3&@hK3$YTmvi)'
        'tehA)zF8dO;unh5F~>^0N+wdet#^JM6Ix^wqX{43_39L(xEO8q8DX<LqfE@9r}P0m;o>rm)}>TB3BI-M8ZB6aE$s%k#zGWLgwe$69Ub>YuHESB;-S_dNONEC'
        '*079bJV{4Ko97&LbV3Py<s02<_p9TA*YH(lK835}BQ4hJ8h4IXks3Y<yGh7Se5;9&qS3cZ0~o`Y$gBdyl^fd9cYu)-Lp%b-d|`AejVe4}2u;$2w}b-@AqKS!'
        'fxc!NKDvX*+p4e=0#=tMx;1DafkgPPpd*tvChBSE5Yoh?qKl&{Oh?D4udBo3J32H}w2Xa6S2|M$6W4a)<*x1V2Ll_8brj=~Sf(+e3UAB-s$GT0PbNR5%1$DU'
        '#KE8dbYs$2(*PE(uH+l402>1aIc(nnqE~z|x0^DG-0~X(89$-{q@6C^h%|r{tJ4wl2DliIrVf0U8{cvpFFXQ-(*cIgp|1mE#1|Dt8bAu_sPno3E)UD-Y(rHe'
        '&fIGHm`M#Z)r1T}5icn#3}q%`rD2z5z|rkYJYWSMS6A|8s`wbMSrC#d_zER;Brx6$Sa6h5>KZ&+c+nb>(cg5~+*!!v>7u=XjAN8j{L6rgjmi+HtM(gBROoi6'
        ';bX2B1D-T|>^;8d_}C4)*YQz=!8O>0?~jjS;`Rmyt@5U&1>Vp#e4Tz91<|F4sGJUk<|$M*s_<w7n<VnS;4N#89?U};H{kUJ0`h|xRd`$-m(kDb9iF3+tDEqa'
        'j|D1~+t;)7!;76x-FuD<9_%y#Uh`P;Ly?@gpQXLT(0BFOa4K`qpApc|2}OHGcL-V(YR^*RbD8!Bb+4h~Fd^h&louB&i?2q*NSb=nwr`zEz-U-*DAd0<Qu0xM'
        ')<y$C{TV@xY@F&d3V3VKpQX`Ws!n{{6*N_6e&SoN(W$7Dm-5EvcgJ5o(sL;^YguFJkX~0(bbOcPSsk4N^=Axzqe?(~#-QI&lE$Sr+LXjT@ojmKz_`7MZ-JK>'
        '#nd$OU7o+JdBa=1=EjIh0`-RYpsw+RM2I->>K7HeqWk)Wgp~2>&uCDB1VRPKRang`LD4)l0KOxXJqkZIYX%fVqfx;GxH{Y@k!5e8o4SyHjjYAPkYDZ_5^_zZ'
        'Kch2=BUz;o6uHw#1}pf)^+ji><D<5PCOo$V*Id<TQSfEJHBUernKJRMc>=toOsf)_6s(~<1K!%-H?1|O<FG7QwV!7=SJpQeWKQx##m5jWdP!^cqe+#cR70^}'
        '8ABVJW<Sd3<v{Ec-<ryy9w>xLr*G6*D+g(AS9N?I?U=g3Fr*4`p^lI7@Wre4gM&FW9UmuYcPc)C{URdL@X=!%mfiTaTt~bvs2G2h)>3A1|8Nk!Vn2yZi9~2Y'
        'rr<+ZDLbWxZ}g?Q3d-O3$wuG#a~eLJB$BW1{H!$B#ywQ*SH(+{-L6l3%bG*W>zLxopWG7OC_GBl4hZV4IFM9+(veC$9`*gB?~eqNy8Xnq@=|E;AF?ZaYSn(+'
        'J0vD)yxXr16>s($zJkt%OMg5og7%-d;~9LCeWv)_sVG{1Z+JoDL&`tbbV4O}E#E0KkYVjsQ9Akxw!$$St!zQsnB`6-3#HC+^^Zs2eu|=;EWE5)u6e5C7L}Uz'
        '#kus<U7#Of1nLrq@o$)Xj1ySaW^Hw38U&n%4);IzrlLb%!A5wYTLZK)!(9h=HS1Tw<!gwl3XU5Di7`}gj2O<jDd0-L`LE;Xkhgoyq~iS3no0vl=?lBy1#b1K'
        '8Ou}2A1m<6)uUgBcg;?n@X8v$h#SIuAPpXMP0met%d;@N|1$9{e~+zTTyIl}S^Xkn6ao@pN6map<Y9J;iZ9SiB<lFCnW?Jzs0EgdN5x0|RY6brZaxa{<!901'
        'p#;H|y5RlsSsue>=tLs>2Nz5`15@Ol>Kz{4V32!i@MvHg0_9f<ywNSo)d_El!sz>zRQpkKFTaZpP>vkr+tYpvK-w84uK~=%T@r`CrZJ#(-6ImQT2k#t=h`U2'
        'n#NC5w#eFUfXlY)scZ5iZ{F<39e7AVgGVJIRU@kX8oi8KRN*l#k(N^mJjP{`ph;Bd$eXst(6kk4VcM^(Ho^t#zN+{rYZ|w7@A%lND{_+yUtR!4#5Ym39~xqY'
        '!l(cv`PQxjj0}7U8bFi;40o^etK2G43Sq~%%2wV#?`f@8RQru49#OSl8)MUx)8JJ`W{lHjz+1ixv&ZO{sNxgHMBKro<8xzlw}y|Nu%y@uihV~>--3cmGxv4)'
        't*drUV&))g5a~7(lS<J_cN=jPZive>oc4@XTSJ)BivagVxKf5{0ZLIdh;fWYtX~lS_$-WuhJSzd!;794hG5Lgk1a?3Ixt5z#7vta^_fGL(bZ>SaLA`WL(b>3'
        '{)`L1)bwZBk23EdW)-(|Dc2swT!GdGj&9Xy^ZyHVk95P5UoEZmt_akl4x!UGUVp~WwUIWxo~`~kQ`buW=3%CIEd2f9niiqgS=0e0W~0;za0>tmg^vorN{2WG'
        'j7u~^;aOkPj)6;H9bgy@7<3y^tR3}d%v%$_tIra@3k8Q7ym3p~Rr`&4G^CmeJPDa9eUL7AZN0EfI0V!LRkDGLiALFK)!`-X)ay4Ctc1$yv)G0tZo*r`8-`?w'
        'FQmeYjIXQ{-WuM}m0Ql`iEs7US{n1SZh*@nRY#*@x-w8cz9u3VuqIxfZX;^)lKzaFbJBX6{m?fhdPgV#nPOGND|okGVe}52mNok|)V7Q$f45($qd{?<@D`t@'
        'jQeNV3gi$Ed8?Mh$Ny%_qMr@A<q2=ii7*wb>idh6EnEz&;$x6%tU5j<x3K2Mw<bOsC4gPCA9Vt+s{`QxxCRc)#Fa?K(dVr$QH+pq$l+A`p#c(dtJ{l{!&JVk'
        'Mo{??DSzxLKsZPRjK)v#E-A@V4VcFTbl35Tk?01h;3L6H9WcA3xS#8N1~MRQs@ShEAsu;<Vn0f*9i4hLc;p>Zi5fqPqt86u8Q$ShlAK7jzw;B>;F#%i!&_st'
        'G5A8f)f?aHlyW@CKFBvIYc-V|MTtU++kQ()WufL;Y_Hl6;YMJ$SL~NZ!Cv^X-<o|x7{;{J8{rBujGJ=Zf*yB|9M+o!<u{QNf(D`>TwEwFRw|_@OwO&Y{lq<w'
        'Sg+%LN%+nmck5*V1t?A;!yqBCTQ6+r{3O4fkS#@8JFX69pl(271c$q_MFEbDvN6lHBK%)`NE&sC^GW3;<2x1~5=V?OYuUoY&-AMgi2|jE(sz+bPNUl=+WHXJ'
        '0lp&!paZuGk74NI=}&kI0-*)%)NXXEhm6BYVUdOo0VxfJE_BP+<Q_qGmWgfw=aD4&32s?3jb@*5qVuZ{%+;7+i=!{~0&mPfCzq?iqp^y_=PEpeh9T(i95?e-'
        'HC~oiJ_uQEcx%MLRaT&B{=4<!X!e<Pd<-UaY2y3iBSyLu5;?55T2}Z+^2Dj!#4DmFvIdU{IHb;0cubs;@1t=OQG1J7H6QJV#9`Fod2YvwX1?r+?#Mo0`2NUh'
        '^2eyZBq(NF<U0eIH=*M5orFwN@uB*rfwzK>n=INZYxn}nx87BJ%$26rMKPbNw1Nzp`BEQA`L4lB+>&(0Wac4yTnWgvyi=_=I?AHb)6iw^L5gZUuEEI=yl*X;'
        '@&MVzC%BdGj=Kk1YiRHSbH)6Gw|tO{5km5bZ+(bu*;et*{R*Bw9}FB*0eUV%N>yGyF2Zr7ZhRXEhVaNfqR=yq^N6Mz3PAiNc3#bXbzFor#eRu;d<Lf9=$4Na'
        '?&9+3l$^rSCMI)@#l)%`-3kFME4Lqt{l;Bt_g+Oeltbc%T<8{X%(4~t?FP4C;|fGP7Y!S;97|R#mvY78c|u#h2Tj}B7-Bml%<IdAIwO3YdMh?EG!ikZ*v2(#'
        ')h*}h7^1COj`9@oKW=oJdGN@qYPw7V^H>$rF^)p`Tr_wojti8(Kl|bJ4h{RoU@nz$EXOrnMN_$?KXXVCtNQG!$8%rL)_e#>-cf%>cidd`XR@ua*T@OgnToL9'
        'Mbl=1g7QM}y%tynd8IskxT~wQQCkZR88jZWzef@C%X{_NRgagxp6ykWO#b`kAq~UCRaJjA%HNB`Q5r(7^T<Nq2-l=l!8y_Z7L+BK=E1JCymnVFoyHa70jdCL'
        '%+~a0^lpe=e?~?G|6Y5R7zo3>U=1E)H(J*X=nCGEiVwjyvb-B#ShG6fyC;&Zj@}h*k89-ZR?Sc-V$Axpkq~J`$LE=35+=SiHX9xAy^4=J)J8Yb8{Zl$Bt&0L'
        'Gaz#mUXAnM0@&9p^+pv_apTHj%@om|netrKfZ{TfE!UpKN~5o&8gPu-VEo}bKjrVsL0NVCNw~uxD$RZr&W~9}@AhLFH8o5cyiC)Ff;-*DwA3vt$K8Rx!9<D{'
        '-QPEu)qu2a_xcXQeDdzp9VU;eS30pM_M<^hul@_*>TG+O3?&_*8{=Cvgxr;h=OKJTnd7&e0;OuwHyAnb=o79Pkh$b3e{C>pa2-&7CDnkni;qqlUWK2G40MF~'
        'H@r1<Q^wpD9UqlusL(Ea%QN{Kco7J8gg843JBnea;X`ZNeADbFpP&mvR`KOA$kuBF9m4`+^_uzU`q0McGzFd`dr0@JcX&a(ywT$R9bTr8j%%g=zqxbSku15*'
        '@ZNx5qF1&hB;tPY8+d8>0UGU@f-&}}Tj;sSTKL_~k0&#$$Y71p3y%!}k`U3SGX4`h5ex?T|5+R_xQMI`HhrDZ{4KKTSAWjmVS{tF@Czh28OQhz&>mSe8d@Lo'
        'SM9~rxTKjvgk9s=>5j13Q)_`o<AKohiBkp>D&=3YKJ{-Y*XrD3qaP$*n)t3Z?jYC@aPMhRv~T+|%ac5SqIES{P92qJu7{Pqbedu{q`+>Fm?H<m#h&pY3#4i='
        '-OHb>+j__-1R`y@%C5FXv@sWXlF)=WmF-iyeP}&4x8T;expwF<BV6#N_5WF&;0929CJnEXYXB$n9bmTSF!Y+ZslO0bgM#||Q6C7+bA+&<k_r)aEu45DTn6E#'
        'Q2Rh=o<rs0e!`)OXWBCwL@7O(K=NPZh4yd)5q8F^qX{HOT~2~ecorY~pzH^CeC7wc@>ix9Usi$Y7$33sy`T8Z4;DSj45|>}O`X;Z`z1zopFx9At5kZ7kox;J'
        'LlY&81$l5Zfz%XAPiUg}wzB?)012|9HWo~v_*<M7R)`NG(T%bwWqZZFn5ktdh%ucON}Br80`vf2Bj0EB5TMe+))oRJT?_Xw0$5>Ct1&>XqY!+&02-@+N3>C6'
        'a|if#mMW>KlvLKN)R5EJA=T3>{06&Tj_q&?RUT>7&_>}yDHOb32u&Yb6NmmgLW_c|5M%-GQ&<cNbhx-(xI<i~6UNIjpAZdx)V(Oa8|VZ01(BRPiv5DmP`+v+'
        'fZ-$x0;q+;Nn~$=*ejaE)HR3d32_({op{}PLNp-Yyd3+9@U59vnEES=?1`{yf^n{Gx7_@LvSPqi(!vk1C_zYzXOTGj8ljygbQ}sh^aat{B4S+d8Qmco{0rVo'
        'MCb1q&HTgHzgTJS7`p+9?yYR~50K^!kjg)iN`>7y`BkGpF_a^agjNxF2tXp3054j!+CZQKH9~)2v{ME7Wv@?+cB<em?eR3qkz?%nL}*?diPXr71qdtpmSpxk'
        '`hGM1Gl=1C!dDfE&t>m`ic&Q{`s^KaTFTY@?6hZZ<!TQ5G~ai`eQ@J)+>QD=*_~vNP$4kfH3G+ErfiED4(r3=#3sB#<ZnzAfLnX2O@m(>q>ey|6{5>Z(;W7Z'
        '?z?i_H@cEE$LL7y#OH|6!FM4$(}m8uVw7|j`DE|#Y@8FpH-gE;=8dIuJ949DF`S^O{LC@Dru57)ysYfZVV`PfU={&9RcMAz=bSuBy60NK<aN~tk>Q-+sI+8n'
        'K+;&8s%6jI_zW$wc7mA@Gl$j=S%n^SLvRqdryPSTByFV#oDxToave+^q&-B2?&w^Ious?{fM<O-IbO(`sW)6yyW2Zr2xmuZepRWNV|c2^Ttj#iKMhWD0X*1N'
        'W{Ktw&K|S_qPb)1R?Txica4}9`|ll_@o5(2_LNVs!`LfsiqYR$rno@Gx<X`?e64Uvxd@}8C8d!Shz`&lnY*EqNtK--oH&hWDHqNOj!fO$18}g!-MGUR*IRZi'
        'Z+X<u#VZO)*t5qg%EcEoLUd#jv=Uk+wXKs6JOampxp!ohgyJ}&J<!=p9Inb_S-HbAehk$gxrmRv{EU-<y%x1XI&=2Bf-q%~lXZM^4Za>#$vLfZa*8h09voIl'
        'Bnt_KVB%y&ghFtH(7LAltq2;GA8cs{v{sa_OSgjMx>)oI`{OxnT2?K{BVhOnMB^@C)?Nu>QF0eSgQzjD$R@drNiefs$n2lg`g6(}0&GgwH6m=83$#obJf(5#'
        'TS~R$MGw^EvXUU0T#i;RfnafYYqmObG8m+mlsvz?F4Sz3d|iWr^KIREc1~4ZO&RjqYW?}C^@6Bj$r0P!jn+xkfL6@q<x7Z2|GugG^OWxD{%r3FZkEB7Lv|p@'
        'tH&|F@EQBdq*hWk7Xaik7E!MYV6yH!clUWeAr|Y-<D#v1Ai}4i3dk2k^JgjSB+cv&(Ey|_aFhUG<;sQ1Dss^>RKNydfvc#82(c#^@$LxiJju44W$(Qsw5~j5'
        'kLiie&Jv`&2(sMq*;yj$xl@F%jSV|XgpV5+sHQJ`rmMhan{l@YUs)?egLUr6K($06)esvLO%UJTvDxX7l_0hDz-ExiYtAy92w6eiX@tlyBUx1=WNlHO7a>E5'
        'xM5`^QB-eyvMVnrW$u<~&O{nMMc4X5X8>sQlt^x1mt3b5LY*f%cAy3a--(WkmV%gMfR2nx!Y_)hn`#d^A#zEP9{ApNkrtCC>9WZWL~qSYjc1OGd)B>R=JYCs'
        '2ycK5F5yf<!ifzN;<D`i%~=4faWd@>bQS`I@*1o1=*qrA76H0K8M15$FhlyGkZ#{F<^Y>s@V0Q?lIqNb^M(m+rQ2rS?3+aAD6jSoHnJ0_iMv~7GZ3y=MTAc2'
        'm&y*%iLX&_<QT{wJiZ?CfaOf}*bvM(A!gy`CBR3-6e8fjE@f%rg0tSgI`e52B5|^Ezk}|IQ{2&6gD9{s(R{~epM=_ndAK9AomjP2-sb~;DXe{uEw7t|(5gXG'
        '&YJ;7u8CR?R+ge#J}lv<ZHl*u*mI0e*_Uz+=Z_?Ba)m;4MMX*jbVcc$>$B@Oqc<JOQLS7>=s6{qfw!~@BI<*QYV@$LZQ}SV?pqyl<!7HuvQzf%cRJBaro6bz'
        'ChGqxl}$~*9&sA2D~zyUE<M=}A`n^tp+99$FGC~PzN2lj&P&ii0W5doM~4a{ub`t7S3x`tDE1Nnjev3C@Gk(@cS4x$u!!47s7dKzO7n*mMDN1)smydUpQD2x'
        '1P|xLLxyz?IuJk3WI6{^Q<YU?ol`@(2(hIT4s}2>T7~0B&B-4=tJIUb`y3=C*U;!FaosKMLjpri{$XDuh(e8Ggo{d;odR41?y4E!O4wpKrm1q~A9$J$lQ;-+'
        'B(79{%lPC?*xA@wZ{7pzf+RWUfVq;I+{5hH(ZtVxn4R_W7gSaIgab4AT<tkc)!s`Www^9XzLUzULT>yWR`o&qfg1U)YP0qN4X)4r&H_;hos4*aU{A|4SRkNz'
        'lI=BsM|rv&X=8X?X6QqH#$?T2r97b(AFSt&;{nZh|DCy>kh|37f3LwaR#UKG$eckY9WNLe>VbV<FzgGdC?Lye@ifMz0=w;mCMWfqoFp%3_9jKPu-%@ptoztl'
        '@An1EI*;PG$bLy)h+EAlBV#8$jWHpYQRJ}eW{XQjL<0H=r*i8C$4+2~v%uRRBfn-V+uIXnvNuI#kCWn7sg}t#Q5F^KCTSn2YK7r?4(Kbrox%Lt$_Yu9`z-s-'
        '!vO7Ji#t(q2_LZRK@y*Wq5GNYTu;gJ5YALnBF}Wr6cW{BXdRdeDPJ;O9#d7hHu(+s6)R!8Z-}>$Uv@)<1Z{`qKOx3Kt{}P9%O3g&hsiI_J&vcKz1Rd}_Llx_'
        'j~q$)PB4IGqFzObh0&H++x%8hF`F(H0*jrqsWM?JL)nW=I^W6Fc_vSl^ZbF0f<K--uxU-#xUgBDn>zfexa`oC<D{RMluQ^o36DtyY|uxXmR1y=S#jO>6OZxh'
        'sr#5YU3lJhkTpcvpM2lLzXd&o%LoHJEXG7!4m`?fG6Ou+^XC%ascdO8z@z%9`NCt}=5*7@^npb$ILC$MZHMNapq1{Ps8CcwP;%fPwP{{-zZM6nj$6Li1BVLJ'
        'Alu_{Q0UJ!^MOMSAaGg)I3Q|SE5Jc|Ny--vw=5J@a*+c9TwQ!S_GqIzV2De4JXDWy);;iaO~1@19)j+LWIvCmYYFA^n`wRuQcWi&5~fjAd|)!4Aqv8s43O=f'
        '%9H?A`A>Hp6UIkQw+EiA`If=_NCz+G#FME<L7?ZD1_~ldfQ93~ylQV}C8I30@`(dl1~}3V9P;A1^^nETb%<v{R^>S_Q28dMFACN(PLJ{doVHe!fQhh|@5p3U'
        '%m52Y)ule|%nqA~GUb~N50#}{btoR5GODj~^n%c%bw7xvS9ATG8xnxYUO(|D<5E56CQqf!E(e~A8KXb(Ogjy15-GsL0dS9Felq&<nUW$mfIO)#PiF_h>5T08'
        '-5g&4;#%N2M#ofaF2D{<utSOi;q5JJ#2Ajwe*KmaET-5+9Dx8+Qo@dF=x%GFp6;f6d{L)3!c5?^^S4WsT2m2U^u1vNbtePvwtC!`Rh%R4V+u=t_F4CgZML`9'
        '&h7){Yrb|`XSy^9G6Z1oWG5mtnK$b=$SzF9VA<C*)#e9MBuXrz*t0>_;Gk{R(7#GB+UBK6$44_kaTLWuBxG|E0S=M0p_$4DlBV>I!?F*^$&><u&8osTzHQDG'
        '-h?<u;k%}gtn3kwkWH6+p+{%6L2(X-?{spi5d(c<vyODp9A%G<?~!{XhYiVA*bg4qtZzEIN`uLH_W)iOoWOO(BP1O_Jk58o6%K~WPbVjvf+XP#o~cVylMhsV'
        'D-)JS#pw=3ygMov>u#zCW>sG}FlZ>-(xjr2hmUy-7Vf-uG-FuYD))I97UVN1V;#^6LW^@gzaM*+Nty~<EWm=S5}IEQ!`d2Da~KNO|In<AZZQy2T<<Is4gIYC'
        'x)QiMh=h)cpN*_}gz-v14iQ;R2a;Y@-peD=BL8|IA%jD<NQ*?=I<lLR97~Hg8iaYnH2~9D^;iS4CJp2#2GfaNbRPS_kgIBVc?=ZtcVzI+Zwszsr8MzK2<^yg'
        '+9i0VUsSkGdk0;_n-Y9jBoqiNB*NTa$u%OE#Ws^<F;GJajG?g07Z|kbX`%%^KZG<K5>EST%erIcq`(J(w1&k{D&JG$d$kyF<VzVI1N=J7hQmM(k9ZVr9&|6y'
        '!`sqeYm$?~=mDrsCl00?J?ZW!bh^<iB}{XpmvL7J?w|?(h7be^4@57ivo$|L{nS)>(Zeze0*IWhiiw&PEsH}PYqb-jtX`@Wu{BC!Z7ow?OUSaAL5NcebJJ30'
        'pyQdv!4sBN^E;W-ORuZVR*!9jJR3@5nq^&=Uu}A_@^}hGvGs|^c$LIV;da?393)Qd)*vM$z58&|;Z7BA<blUJx3JR4DnHZt#xvq1X{9GB^CnaTo?Gh`%~h&;'
        '(sI}m8!Ecq0XAub8@70CYg2Kyp4hB|tJDc30ov(MA8+_sB1Zzvzy}`ln!4uHEbzQ-=7ypU-&|6o^c7MxI}ze}A|CdzH#ZRwCnaxhQ#lgabAHS-10Ro~NQ*=>'
        'A_mtdwwbIML>e51%13%MqcKjMwQJtub1vdED}3P#3A^brC=bGjZEUD7mktb6jHTf*kZdznIR;C-tDnso65pe_h&Lj;h%^W9R3mW|-j~Y?%~^^|pDfO<v#6n-'
        '+wt9NRalF^dzA1<NIqY?EU^1%E)celvsp!lj%Ii-YdV^#xhS%Fw-J2K9lnsHB(>JUkr_!bhN{KN<9zLMPO3*U$>22|&4eS<Jet!&+a+E>$j>Le+CS4_98#tM'
        'XW?>|DB=!STjFwBR@mn+Wc$L4D)WV%c|&V{tOlh2ppfK|a0jz|^S;QgT`MsYvCPxHxqN5230?-*huo7KubYC~qnWhsJ&$IRduBVES*o*d-m=k%`|Da|>6StI'
        'Rw|t+)soiVj1q{$4R6CPE)xsF2G<C+4HeVwRFhS^$|WDMiMvL0x;uPoDV=*Lw`rS`Th!T+Eh*4r1f3ihl6XAXI@yppW;cG4YDO+c3KbWd;on}+bCq{GC#*`{'
        '{W<*TMpcH5O>^rw3_l{0SCnCzaf|0RAX>;S#|WC1>c-vC_i>F}(a5WCLt12ey2h?*D9MeJoL>SS*2jd<CAo2uheIU8I!USoZe!(2@;|#X1@2>#YaH+#RoB>6'
        ')ugy_BH2pak{Ksll(G`#`&?Q7O>ftl9WU=y=Ff~bt8nnLLTh@hQso3;$D7E-oKNFucFMEf1lS=`3%5%PpOC*p!Q*rM#@2G9#%AQllf}9{D&XyKbj_{^pCBci'
        'LQgbWkDa)5Y|wq?Vj9G$-}yc()dAJ2uoX^+lk&Z2$cQk(*J$S>sZ#fjM#a6e9!?$uu(4KZ#A|-yvEFp0iUNlC^GPu!;??eZMfaC#0BhZ{Qj=Vm?NO#GGoyX='
        'szhv4h`BE&cf$TlS)3_5dX9Tqr)S<E(T-kuCh;4V@Dv~}y85MIKg3MsbFx(=Xpvu~($S0CsyS?FT{D>li+Tft1F91$lcGN}APOhq9$6yFJ<x%h=|p?3ajhL%'
        'I{`)6cC$UEG!owI+ZC)gyr=MoNhR1+_?Sj0O&U@s5spk*`8Mg_nKW+LzU}y%a_@)Z&ssc{UOT^~DkFCYX-VIVJ`sLaoWN{<PNu!eDXv7{4Wb!hEGztTM5M$v'
        'w)Ft1^Ix`+mycSGX@lYy&Kx8AEeFF!fp7`Nf_Tng&o%?3mYw=y>jqBvY?mF_CNs0R(V{KqqBSHmifLPEyFrb`BWi2k1N?|}B#Q)v<=L05yv~q^Hs6@ZBo{x_'
        '4(zI!w*w<5b+|Ufq^fPBT0}O#?I_ey7u?Y-%fW+MLkmEo2s8PyiiykY#`ZwDx-95+d{s+q+{;vgW2fvzA%tr~KRDaAK`?yTHjdR|Vs`x0h}Bg>Q=;S?5n(f^'
        't%Wk~MG^{K;jD98C2m~UHzwpp%MG$2c5mBI#oo59X^xOG8lFqOvJ)c3{FugWg#;;uaj%u+v=mRfxF@;Bed8h;w4=pgn6|B{*sW`mUAnksp^|i-xOKgwvQhi2'
        '3dGaN7O;P{aCA5zaBo|NU0qTgA*!yV#j>Jsq2KK2#8#SZD->44I$-16<nm{?Zw?LAnbG4?E7kZ2MlXxpEOB42>Hvm)Bz%<d+Lv5HpTLhFBtcqM))YR-X%tUy'
        'hI`T0vdGnKfRT-HTZ)IFq3oKgwHPWpT%(d$b>FD;cs17?*#`m^u-caJ>_>b#&1a|E#JMZ#=C`uau8F_8?Dl{vSo<Fi!-XwW&h#mTZZ0Z{<F(Uzv@EFBkw&-3'
        '3MytT)9yC##ndhrUsTd-13-1BUmZ0U)RMzKGzsCz$XA4`d<QE|VUr*2wbMD|#4N0*P2|;X+<eNTzWxadr7FR-g@PV*dp&$i8#HPvn`wO*w1_F`363jVH;ENm'
        '2fV|eXWdr9T4jf?kCKyY*hio_(G!Ik8u~v_`$j+sh05j~P66_Za9EA-*R_tphRC*@XOf}8%2V}qP16{#!1Sj*W*f*=MuQpKi?|;yppZ$n#y(>J8f{o+rYKk#'
        '=HQeef@x1j-;HRhfbNVtNf9mG-eqLvEwBR@AEZxvA|dPv4Ye6BQHPc6cqv3Ec2%H4!n~TTWqQ_J$@X-f_EgpZ8<Z8VL;R=s10}3kEc;$2hbmd}qO8>gZ(9gY'
        'na4JyK}Kwq61utL&#&p(*F}#j?)rLXpnPg%!$p(CEm*e_Cs_*yatUXZ0zOJMqdpdr)#E-GD@J*zkNkk`zAmM$a-m|?uiGIGD0rxYi{5}%2)H*+=)-C=%Obc<'
        'v=x%xVMR_d@+VeH@#Z4r5MZU}b%^)38-h^No?UPdht)s7y)ioL!@|B$o#+#R0ZYG&`nILpff>hA6H+t%E$onJ!8xu;*vwodlz76f#^C0vFGvBMHZ2@JOJ9nN'
        'T)Qv8!0t=9k=Kr<o@Jwuc^I$jmMh$$K-xxR@mOqVPt`kY+*DSe=I)$tuB2Xxdi;I6IA!(_&oTWC7MC0Xwa|3g)3TwsP!8%F_WI{$xhc@tb(!gC7H&)akjeAU'
        't;MT2dH%(EWAeG$7FmLC!(Q^DonfT3Ziew!e(~);zfmFa_7B3}VWx))CSz*i(-|MP-})N}KI^2SdEnduh<CUy4JLrSz;c&m3VV&~cyqk>T>ZA4VuS0N0rK`E'
        'g(<+WtP|{d9gPiXQt@tM_)00%?K|GAY3{ArP+x=m#C*dy?q|)orj^>`#%aCtTDhWL<GnGXtCp=*z~+);Z=1kgG5@^79BU5gHyFyy;Hp)uROXPk@0~Jx>+Qk='
        '()W8~MtIcjL>%E<um-WN?OvJ<322bO3?n7`8N%XXzd~f^t;;C8Vy)%9p(@d>bsiJd9kKJc;F22dT`kkFl|aM}k^)6L$d&E!2L~`)cb{yV{+ov~JrYcNoU5cK'
        'R=0c+r*rNdl9A@!Ci1$BZlA0+wXfLM;2P8ZYl0v4SEgz#x<zt8&1!?GC_lzt+9sK%xo~73@jsqisvGKgvdQClr?}EdEfL?ggv>|}^l9Droo-g~UhDi{!-6(I'
        '3c-WbG20!T2P<Dp+PKw^xor~^Z9_hdZd<5UcRRJLBf~|Nsn?HpB$#JLcUlBDn;-Q1Ix7SgZG>rL5`g1FQzt-g`FZ}YTopNX-IC+Znq*>IDpcoL{l4BwBi3%S'
        '#q;gW3E8Ixiz)oRt_eZDG%e97nv`w2oMqW+XZ`==lpvZs?a909YSLb9(Pb^%-dus5QOW;JAH^S4_@8TU`S9m2KmPFDUq62O&zGM*{NrPr`S6#Qm;d;1|1%%H'
        '{OeCIUw?i1{^P%Y`Qh`=AHRS3)2GkhfBgFLZ$JF$<@t~P{PpG6AHMwZ)5jk^|N8Rz=PzIXn*QPM{^bw(@BeW2<mXeLU;gq>>5u$({-gZCUw-`b^`F!8|K$&F'
        '2KxQWcVE7L`6`3_@cctEh)+M>zDm#MpML)O%XdG2{Pok1zr4s}|Mj<j^WVGo_oV'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/constraint_validation.py': _define_solver_code_constraint_validation,
    'solver_code/solver.py': _define_solver_code_solver,
    'solver_code/solver_support.py': _define_solver_code_solver_support,
}

def _reference_tune(model):
    model.Params.MIPGap = 0
    model.Params.MIPGapAbs = 0
    model.Params.NodefileStart = .25
    model.Params.Method = 1
    model.Params.Cuts = 1


def _reference_search(model, callback, deadline, gp):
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
            if abs(bound) < gp.GRB.INFINITY:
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


def _run_frozen_reference():
    import argparse
    import json
    import os
    from pathlib import Path
    import time

    parser = argparse.ArgumentParser(description="Solve the complete published instance.")
    parser.add_argument("--published-instance", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--time-limit", type=float, default=3600.0)
    args = parser.parse_args()
    if not 0 < args.time_limit <= 3600:
        parser.error("--time-limit must be in (0, 3600]")
    if args.output.exists():
        parser.error("--output already exists")
    cap = min(time.monotonic() + args.time_limit,
              float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC", "inf")))
    os.environ["BENCHMARK_INSTANCE_DEADLINE_MONOTONIC"] = str(cap)
    os.environ["BENCHMARK_STRICT_REFERENCE_RUN"] = "1"
    data = json.loads(args.published_instance.read_bytes())
    solver = _load_component('solver_code/solver.py')
    result = solver.solve(data)
    result["solver_metadata"]["complete_native_model"] = True
    if result["validation"].get("passed") is not True:
        raise ValueError("The result failed independent source-model feasibility checks")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    pending = args.output.with_suffix(".pending")
    pending.write_text(json.dumps(result, ensure_ascii=False, allow_nan=False, separators=(",", ":"))+"\n",
                       encoding="utf8")
    pending.replace(args.output)


if __name__ == '__main__':
    if '--published-instance' in _sys.argv[1:]:
        _run_frozen_reference()
        raise SystemExit(0)
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
