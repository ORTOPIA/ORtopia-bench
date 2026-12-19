#!/usr/bin/env python3
"""P0360: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0360'
_SOURCE_MANIFEST = {'id': 'P0360', 'solver': 'solver_code/solver_repaired.py'}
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
        _begin_case_budget=_begin_case_budget,_case_seconds_left=_case_seconds_left,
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
        if not 1<=size<=50 and size<100:raise ValueError("Choose 1..50 disturbed events in the six-train case or at least 100 successive trains on the same metro line")
        S,J=10,6 if size<=50 else size
        disruptions=size if J==6 else min(40,J//8)
        run=[[rng.randint(75,115)]*J for _ in range(S-1)];run[4]=[300]*J
        dwell=[[rng.randint(22,32)]*J for _ in range(S)];dwell[0]=[20]*J
        initial=[20]
        for j in range(1,J):initial.append(initial[-1]+(270 if j==2 else rng.randint(282,310)))
        dep=[];arrival=initial[:]
        for s in range(S):
            dep.append([a+b for a,b in zip(arrival,dwell[s])])
            if s<S-1:arrival=[a+b for a,b in zip(dep[-1],run[s])]
        rates=[[rng.uniform(.03,.22) for j in range(J)] for s in range(S)]
        alight=[[0 if s in (0,5) else 1 if s in (4,9) else .18 for j in range(J)] for s in range(S)]
        wr=[[0]*J for _ in run];wg=[[0]*J for _ in dwell]
        for index in rng.sample(range((2*S-1)*J),disruptions):
            s,j=divmod(index,J)
            if s<S-1:wr[s][j]=rng.randint(2,10)
            else:wg[s-S+1][j]=rng.randint(1,8)
        levels=[]
        for s in range(S-1):
            levels.append(dict(lower_time=[0,run[s][0]-5,run[s][0]+8],traction_kwh_per_tonne=[.12,.08,.055],
                braking_kwh_per_tonne=[.09,.055,.04],acceleration_seconds=[15,12,10],deceleration_seconds=[12,10,8]))
        d=dict(run_plan=run,dwell_plan=dwell,departure_plan=dep,initial_arrivals=initial,previous_departures=[a[0]-300 for a in dep],
            run_disturbance=wr,dwell_disturbance=wg,arrival_rates=rates,alighting_rates=alight,capacity=1200,min_headway=270,
            planned_headway=300,min_dwell=20,door_seconds=3,boarding_seconds_per_passenger=.03,running_levels=levels,empty_mass_tonnes=200,
            passenger_mass_tonnes=.075,rho1=.7,rho2_kwh_per_second=500/3600,charge_efficiency=.9,discharge_efficiency=.9,
            storage_capacity_kwh=500,initial_storage_kwh=250,auxiliary_kw=50,passenger_auxiliary_kw=.11,weights=[.8,1,1,1.5,10,.5])
        if J>6:d["operating_trains"]=J
        return d,dict(run_adjustment=[[-x for x in row] for row in wr],dwell_adjustment=[[-x for x in row] for row in wg]),dict(
            binding_minimum_headway=270,binding_minimum_dwell=20,perturbed_events=disruptions,
            scale_scope="One operating timetable with shared station queues, regenerative power exchanges and storage across successive trains at the ten original service locations.")

    if __name__=="__main__":
        run("P0360",{"small":3,"medium":14,"large":317},generate,"1..50 perturbed events on six trains, or at least 100 successive trains on the same line")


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
        parser.add_argument("--time-limit",type=float,default=3600)
        parser.add_argument('--continuous-service',action='store_true',help='Operate the same corridor continuously and solve controls using an ordered transfer-interval sweep')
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
            if folder.exists():
                raise FileExistsError(f"Choose a fresh output location: {folder}")
            args_for_generator = (random.Random(seed), size, module) if pid=="P0364" else (random.Random(seed), size)
            data, witness, audit = generate(*args_for_generator)
            if args.continuous_service:
                data['metro_service_encoding']='continuous_station_operations_v1'
                data['model_variant']='coupled_extension'
                data['original_dimensions']={'trains':6,'directional_service_locations':10}
                data['operating_policy']='One sequence of successive services on the original line; a common set of ten storage units and platform queues carries over after every train.'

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
                result = module.solve(data,_case_seconds_left() if "operating_trains" in data else min(1.5,_case_seconds_left()))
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
# solver_code/selected_model_check.py: complete in-file implementation
# ========================================================================
def _define_solver_code_selected_model_check():
    global __doc__, check_solution, _validate_train_service, math, np
    __doc__ = """Independent full replay of exported metro timetable/passenger/energy state."""
    import math
    import numpy as np

    def check_solution(data,result,tolerance=1e-6):
        if data.get('metro_service_encoding')=='continuous_station_operations_v1':
            import continuous_metro
            return continuous_metro.check(data,result)
        try:return _validate_train_service(data,result,tolerance)
        except (ValueError,KeyError,IndexError,TypeError,ArithmeticError) as exc:
            return {'passed':False,'violation':str(exc)}

    def _validate_train_service(data, result, tolerance=1e-6):
        def array(value,shape,label):
            x=np.asarray(value,dtype=float)
            if x.shape!=shape or not np.all(np.isfinite(x)):raise ValueError(label+': missing/nonfinite/shape')
            return x
        def eq(a,b,label):
            aa,bb=np.asarray(a,dtype=float),np.asarray(b,dtype=float)
            if not np.all(np.isfinite(aa)) or not np.all(np.isfinite(bb)) or not np.all(np.abs(aa-bb)<=tolerance*np.maximum(1,np.maximum(np.abs(aa),np.abs(bb)))):raise ValueError(label)
        def ge(a,b,label):
            if not np.all(np.asarray(a)>=np.asarray(b)-tolerance):raise ValueError(label)
        S,J=10,int(data.get('operating_trains',6));shape=(S,J)
        if J<=0 or ('operating_trains' in data and J!=len(data['initial_arrivals'])):raise ValueError('Inconsistent operating timetable length')
        required=['arrival','departure','dwell','headway','onboard','boarding','alighting','waiting_before','left_behind','traction','braking','immediate_out','immediate_in','storage_saved','storage_taken','storage_before','storage_after_charge','storage_after_discharge','auxiliary','dwell_adjustment']
        v={key:array(result[key],shape,key) for key in required}
        for key in ['run','run_adjustment','levels']:v[key]=array(result[key],(S-1,J),key)
        fixed={'capacity':1200,'storage_capacity_kwh':500,'initial_storage_kwh':250,'min_headway':270,'min_dwell':20,'empty_mass_tonnes':200,'passenger_mass_tonnes':.075,'rho1':.7,'rho2_kwh_per_second':500/3600,'charge_efficiency':.9,'discharge_efficiency':.9,'auxiliary_kw':50,'passenger_auxiliary_kw':.11,'door_seconds':3,'boarding_seconds_per_passenger':.03,'planned_headway':300}
        for key,value in fixed.items():eq(data[key],value,'Selected-model parameter '+key)
        eq(data['weights'],[.8,1,1,1.5,10,.5],'Selected-model objective weights')
        rp=array(data['run_plan'],(S-1,J),'run_plan');lp=array(data['dwell_plan'],shape,'dwell_plan');wr=array(data['run_disturbance'],(S-1,J),'run_disturbance');wg=array(data['dwell_disturbance'],shape,'dwell_disturbance');plan=array(data['departure_plan'],shape,'departure_plan');rate=array(data['arrival_rates'],shape,'arrival_rates');beta=array(data['alighting_rates'],shape,'alighting_rates')
        a,d,r,l,h=[v[k] for k in ['arrival','departure','run','dwell','headway']];x,g=v['run_adjustment'],v['dwell_adjustment']
        ge(x,-30,'Running control lower');ge(30,x,'Running control upper');ge(g,-15,'Dwell control lower');ge(15,g,'Dwell control upper')
        eq(r,rp+x+wr,'Running definition');eq(l,lp+g+wg,'Dwell definition');eq(d,a+l,'Departure definition')
        eq(a[0],array(data['initial_arrivals'],(J,),'initial_arrivals'),'Initial arrival');eq(a[1:],d[:-1]+r,'Train movement')
        eq(h[:,0],d[:,0]-array(data['previous_departures'],(S,),'previous_departures'),'Initial headway');eq(h[:,1:],d[:,1:]-d[:,:-1],'Headway')
        ge(h[:,0],0,'Initial headway nonnegative');ge(h[:,1:],270,'Safety headway');ge(l,20,'Minimum dwell');ge(r[4],300,'Turnaround lower');ge(600,r[4],'Turnaround upper')
        n,b,q,p,m=[v[k] for k in ['onboard','boarding','alighting','waiting_before','left_behind']]
        for key in ['onboard','boarding','alighting','waiting_before','left_behind']:ge(v[key],0,'Passenger domain '+key)
        ge(1200,n,'Passenger capacity');previous_n=np.vstack((np.zeros((1,J)),n[:-1]));previous_m=np.column_stack((np.zeros(S),m[:,:-1]))
        eq(q,beta*previous_n,'Alighting');eq(p,rate*h+previous_m,'Queue propagation');eq(b,np.minimum(p,1200-previous_n+q),'Boarding minimum');eq(n,previous_n+b-q,'Onboard recurrence');eq(m,p-b,'Left-behind recurrence');ge(l,3+.03*(b+q),'Passenger service dwell')
        tra=np.zeros(shape);brk=np.zeros(shape);acc=np.zeros(shape);dec=np.zeros(shape)
        for s in range(S-1):
            table=data['running_levels'][s];lower=np.asarray(table['lower_time'],dtype=float)
            if not np.all(np.isfinite(lower)) or not np.all(np.diff(lower)>0):raise ValueError('Running-level breakpoint domain')
            for j in range(J):
                eligible=np.flatnonzero(r[s,j]>=lower)
                if not len(eligible):raise ValueError('Running time below covered level')
                level=int(eligible[-1]);eq(v['levels'][s,j],level,'Running level selection')
                mass=200+.075*n[s,j];tra[s,j]=mass*table['traction_kwh_per_tonne'][level];brk[s+1,j]=mass*table['braking_kwh_per_tonne'][level];acc[s,j]=table['acceleration_seconds'][level];dec[s+1,j]=table['deceleration_seconds'][level]
        eq(v['traction'],tra,'Traction table and terminal zero');eq(v['braking'],brk,'Braking table and initial zero')
        z=np.zeros((S,J,J));seen=set()
        for row in result['brake_traction_overlaps']:
            if len(row)!=6 or not all(isinstance(e,(int,float)) and math.isfinite(e) for e in row):raise ValueError('Immediate-flow record')
            s,j,t,k,overlap,value=row
            if any(e!=int(e) for e in [s,j,t,k]) or not (0<=s<S and 0<=j<J and t==S-1-s and 0<=k<J):raise ValueError('Immediate-flow indices')
            s,j,t,k=map(int,[s,j,t,k]);key=(s,j,k)
            if key in seen:raise ValueError('Duplicate immediate-flow variable')
            seen.add(key);actual=max(0,min(a[s,j],d[t,k]+acc[t,k])-max(a[s,j]-dec[s,j],d[t,k]))
            eq(overlap,actual,'Physical braking/traction overlap');ge(value,0,'Immediate flow nonnegative');ge(500/3600*actual,value,'Overlap transfer capacity');z[s,j,k]=value
        # Every coordinate (including omitted zeros) is evaluated against the
        # physical train-pair overlap, independent of the dispatch algorithm.
        if 'operating_trains' in data:
            for s in range(S):
                t=S-1-s
                overlap=np.maximum(0,np.minimum(a[s,:,None],(d[t]+acc[t])[None,:])
                                   -np.maximum((a[s]-dec[s])[:,None],d[t,None,:]))
                ge(500/3600*overlap,z[s],'All train pairs meet overlap capacity')
        # Sparse omission is the explicit value zero for every remaining z[s,j,k].
        outgoing=z.sum(axis=2);incoming=z[::-1].sum(axis=1)
        eq(v['immediate_out'],outgoing,'Immediate exported flow sum');eq(v['immediate_in'],incoming,'Immediate imported flow sum');ge(.7*brk,outgoing,'Braking availability');ge(tra,incoming,'Traction demand');eq(outgoing.sum(),incoming.sum(),'Immediate conservation')
        for key in ['traction','braking','immediate_out','immediate_in','storage_saved','storage_taken','storage_before','storage_after_charge','storage_after_discharge','auxiliary']:ge(v[key],0,'Energy domain '+key)
        before,charged,after,saved,taken=[v[k] for k in ['storage_before','storage_after_charge','storage_after_discharge','storage_saved','storage_taken']]
        eq(before[:,0],250,'Initial storage');eq(before[:,1:],after[:,:-1],'Storage continuity');eq(saved,np.minimum(.9*np.maximum(0,brk-outgoing/.7),500-before),'Saved energy minimum');eq(charged,before+saved,'Storage charging');eq(taken,np.minimum(.9*charged,np.maximum(0,tra-incoming)),'Discharge minimum');eq(after,charged-taken/.9,'Discharge efficiency')
        for state in [before,charged,after]:ge(500,state,'Storage capacity')
        aux=np.zeros(shape);aux[1:]=(50+.11*n[:-1])*(a[1:]-a[:-1])/3600;eq(v['auxiliary'],aux,'Auxiliary energy')
        comp={'F1_timetable':.8*np.sum((d-plan)**2)+np.sum((h[:,1:]-300)**2),'F2_waiting':np.sum(.5*rate*h*h+1.5*previous_m*h),'F3_energy':10*np.sum(tra+aux-incoming-taken),'F4_control':.5*(np.sum(x*x)+np.sum(g*g))}
        if set(result['objective_components'])!=set(comp):raise ValueError('Missing objective components')
        for key,value in comp.items():eq(result['objective_components'][key],value,key)
        objective=float(sum(comp.values()));eq(result['objective_value'],objective,'Full objective')
        return {'passed':True,'complete_for_selected_tex':True,'train_count':J,'service_stations':S,'immediate_flow_variables_checked':S*J*J,'recomputed_objective':objective}


# ========================================================================
# solver_code/solver_repaired.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver_repaired():
    global a, argparse, check_solution, evaluate, json, math, np, p, pathlib, r
    global solve, time
    import argparse,json,pathlib,math,time
    import numpy as np
    from selected_model_check import check_solution

    def evaluate(data,xx,gg,keep=False):
        if not np.all(np.isfinite(xx)) or not np.all(np.isfinite(gg)) or np.max(np.abs(xx))>30 or np.max(np.abs(gg))>15: return math.inf,None
        rp=np.array(data['run_plan']);lp=np.array(data['dwell_plan']);wr=np.array(data['run_disturbance']);wg=np.array(data['dwell_disturbance']);plan=np.array(data['departure_plan']);rate=np.array(data['arrival_rates']);beta=np.array(data['alighting_rates']);S,J=lp.shape
        r=rp+xx+wr;l=lp+gg+wg;a=np.zeros((S,J));d=np.zeros((S,J));a[0]=data['initial_arrivals'];d[0]=a[0]+l[0]
        for s in range(1,S):a[s]=d[s-1]+r[s-1];d[s]=a[s]+l[s]
        previous=np.array(data['previous_departures']);h=np.column_stack((d[:,0]-previous,np.diff(d,axis=1)))
        if np.min(h[:,1:])<data['min_headway']-1e-8 or np.min(h)<0 or np.min(l)<data['min_dwell']-1e-8 or np.min(r[4])<300 or np.max(r[4])>600:return math.inf,None
        n=np.zeros((S,J));b=np.zeros((S,J));q=np.zeros((S,J));m=np.zeros((S,J));p=np.zeros((S,J));cap=data['capacity']
        for j in range(J):
            for s in range(S):
                prev=n[s-1,j] if s else 0.;q[s,j]=beta[s,j]*prev;p[s,j]=rate[s,j]*h[s,j]+(m[s,j-1] if j else 0.)
                b[s,j]=min(p[s,j],cap-prev+q[s,j]);n[s,j]=prev+b[s,j]-q[s,j];m[s,j]=p[s,j]-b[s,j]
        if np.min(l-data['door_seconds']-data['boarding_seconds_per_passenger']*(b+q))<-1e-8:return math.inf,None
        tra=np.zeros((S,J));brk=np.zeros((S,J));acc=np.zeros((S,J));dec=np.zeros((S,J));levels=np.zeros((S-1,J),int)
        for s in range(S-1):
            for j in range(J):
                e=data['running_levels'][s];level=max(i for i,v in enumerate(e['lower_time']) if r[s,j]>=v);levels[s,j]=level
                mass=data['empty_mass_tonnes']+data['passenger_mass_tonnes']*n[s,j]
                tra[s,j]=mass*e['traction_kwh_per_tonne'][level];brk[s+1,j]=mass*e['braking_kwh_per_tonne'][level];acc[s,j]=e['acceleration_seconds'][level];dec[s+1,j]=e['deceleration_seconds'][level]
        out=np.zeros((S,J));direct=np.zeros((S,J));overlaps=[]
        for s in range(S):
            other=S-1-s
            # Broadcasting preserves the row-major (braking train, traction train)
            # priority of the original greedy rule and skips zero-overlap transfers.
            overlap=np.maximum(0.,np.minimum(a[s,:,None],(d[other]+acc[other])[None,:])
                                -np.maximum((a[s]-dec[s])[:,None],d[other,None,:]))
            for j,k in zip(*np.nonzero(overlap>1e-8)):
                duration=float(overlap[j,k])
                value=max(0.,min(data['rho1']*brk[s,j]-out[s,j],
                           data['rho2_kwh_per_second']*duration,tra[other,k]-direct[other,k]))
                out[s,j]+=value;direct[other,k]+=value
                overlaps.append([s,int(j),other,int(k),duration,value])
        sav=np.zeros((S,J));take=np.zeros((S,J));st1=np.zeros((S,J));st2=np.zeros((S,J));after=np.zeros((S,J));rho3=data['charge_efficiency'];rho4=data['discharge_efficiency']
        for s in range(S):
            state=data['initial_storage_kwh']
            for j in range(J):
                st1[s,j]=state;sav[s,j]=min(rho3*max(0,brk[s,j]-out[s,j]/data['rho1']),data['storage_capacity_kwh']-state);state+=sav[s,j];st2[s,j]=state
                take[s,j]=min(rho4*state,max(0,tra[s,j]-direct[s,j]));state-=take[s,j]/rho4;after[s,j]=state
        aux=np.zeros((S,J))
        for s in range(1,S):aux[s]=(data['auxiliary_kw']+data['passenger_auxiliary_kw']*n[s-1])*(a[s]-a[s-1])/3600
        w=data['weights'];F1=w[0]*np.sum((d-plan)**2)+w[1]*np.sum((h[:,1:]-data['planned_headway'])**2)
        prior_m=np.column_stack((np.zeros(S),m[:,:-1]));F2=np.sum(w[2]*.5*rate*h*h+w[3]*prior_m*h);F3=w[4]*np.sum(tra+aux-direct-take);F4=w[5]*(np.sum(xx*xx)+np.sum(gg*gg));value=float(F1+F2+F3+F4)
        if not keep:return value,None
        arrays={'arrival':a,'departure':d,'run':r,'dwell':l,'run_adjustment':xx,'dwell_adjustment':gg,'headway':h,'onboard':n,'boarding':b,'alighting':q,'waiting_before':p,'left_behind':m,'traction':tra,'braking':brk,'immediate_out':out,'immediate_in':direct,'storage_saved':sav,'storage_taken':take,'storage_before':st1,'storage_after_charge':st2,'storage_after_discharge':after,'auxiliary':aux,'levels':levels}
        # Independently check exported state recurrences and domains.
        errors=[];max_error=0.
        def eq(left,right,label):
            nonlocal max_error
            error=abs(float(left)-float(right));max_error=max(max_error,error)
            if error>1e-6*(1+abs(float(left))+abs(float(right))):errors.append(label)
        for s in range(S):
            for j in range(J):
                prev=n[s-1,j] if s else 0.;pm=m[s,j-1] if j else 0.
                eq(d[s,j],a[s,j]+l[s,j],'departure');eq(q[s,j],beta[s,j]*prev,'alighting');eq(p[s,j],rate[s,j]*h[s,j]+pm,'waiting');eq(b[s,j],min(p[s,j],cap-prev+q[s,j]),'boarding');eq(n[s,j],prev+b[s,j]-q[s,j],'onboard');eq(m[s,j],p[s,j]-b[s,j],'left_behind')
                if s:eq(a[s,j],d[s-1,j]+r[s-1,j],'movement')
                eq(st1[s,j],after[s,j-1] if j else data['initial_storage_kwh'],'storage continuity');eq(st2[s,j],st1[s,j]+sav[s,j],'storage charge');eq(after[s,j],st2[s,j]-take[s,j]/rho4,'storage discharge')
                if not -1e-7<=after[s,j]<=data['storage_capacity_kwh']+1e-7 or not -1e-7<=n[s,j]<=cap+1e-7 or tra[s,j]-direct[s,j]-take[s,j]<-1e-7:errors.append('capacity/energy domain')
        eq(np.sum(out),np.sum(direct),'immediate energy balance')
        if np.max(np.abs(xx))>30+1e-8 or np.max(np.abs(gg))>15+1e-8:errors.append('control bounds')
        details={key:v.tolist() for key,v in arrays.items()};details.update(objective_components={'F1_timetable':float(F1),'F2_waiting':float(F2),'F3_energy':float(F3),'F4_control':float(F4)},brake_traction_overlaps=overlaps,validation={'passed':not errors,'maximum_equation_residual':max_error,'issues':errors,'train_count':J,'service_stations':S,'minimum_headway_seconds':float(np.min(h[:,1:])),'maximum_load':float(n.max()),'minimum_storage_kwh':float(after.min()),'grid_energy_kwh':float(np.sum(tra+aux-direct-take))})
        return value,details

    def solve(d,limit=3600):
        if d.get('metro_service_encoding')=='continuous_station_operations_v1':
            import continuous_metro
            return continuous_metro.solve(d,limit)
        started=time.time();x=-np.array(d['run_disturbance']);g=-np.array(d['dwell_disturbance']);best,_=evaluate(d,x,g);calls=1
        if not math.isfinite(best):raise ValueError('Compensated nominal timetable is infeasible')
        for sweep in range(2):
            for step in [10.,5.,2.,1.]:
                for which in [0,1]:
                    source=x if which==0 else g;bound=30 if which==0 else 15
                    candidates=np.ndindex(source.shape)
                    if 'operating_trains' in d:
                        # Heuristic coordinate sweeps visit disturbed controls plus a
                        # rotating sample across the entire timetable, including controls
                        # with no disturbance. All feasible controls retain their domains.
                        disturbance=d['run_disturbance'] if which==0 else d['dwell_disturbance']
                        changed=np.flatnonzero(np.asarray(disturbance))
                        offset=(7*sweep+int(step))%source.size
                        dispersed=(np.linspace(0,source.size-1,8,dtype=int)+offset)%source.size
                        sample=sorted(set(changed[(int(step)+sweep)%3::3]).union(dispersed))
                        candidates=(np.unravel_index(index,source.shape) for index in sample)
                    for idx in candidates:
                        for sign in [-1,1]:
                            old=source[idx];new=old+sign*step
                            if abs(new)>bound:continue
                            source[idx]=new;v,_=evaluate(d,x,g);calls+=1
                            if v<best-1e-9:best=v
                            else:source[idx]=old
                        if time.time()-started>limit:break
                    if time.time()-started>limit:break
                if time.time()-started>limit:break
            if time.time()-started>limit:break
        value,details=evaluate(d,x,g,True)
        result = dict(details,status='feasible_heuristic',objective_value=value,best_bound=None,mip_gap=None,method='bounded coordinate search with source nonlinear passenger/energy evaluation',evaluations=calls,runtime_seconds=time.time()-started)
        result['legacy_validation']=result['validation']
        result['validation']=check_solution(d,result)
        if 'operating_trains' in d:
            count=result['validation']['immediate_flow_variables_checked']
            result['solver_metadata']={'actual_counts':{'variables':count,'constraints':count},
                'count_scope':'Conservative exact count of regenerating train-by-train transfer decisions z and their separately evaluated physical overlap capacity inequalities only.'}
        return result
    if __name__=='__main__':
        p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args();r=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),'utf-8')



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/metro_six_trains.json': (
        'c-rk8%Z}W*@g5-mAoL|R&>oAFsE2QhU=Mo>;2@V^A!sB{w>)a8S5nV-cHwL8`IJ2c2!edV?k}ZCJ(@+4J?-upJDwRE_H>cOV!c_-$NcigKRC{!Zi-b=rDal7'
        '+g-PK=lmj?p<~<BmnGjMSzUGfqtYV=ZM$Mq{G4`0T_yG92cC7s4Q~PG?;{Riz0cM>-<90S`As2lomY8rb;TQAW!$;s-7V*pvn|uA;<=Mn@Gt9jY3TrU-lZ`8'
        '>%~$b_?NV8d9~t=bDI`jQLQ8*LixVp&FanprrX_S+s|24S-Hyvda>E?99ZGbt}Dtx0H?lk8ouH%G8JMtT+&!N**a}NH><aK(T<-5a^LT?UEQRsUb>98uNNa5'
        'KTZrSa-J2fP|{7>6ha_fN8jZic5S!eRVOHSO<Gh=v#Y96xJgTGCz)-XSHd7gwX1h6){co(e#^^Vole>vLE~>Do1l>r^prbYZBmYtmSvp{Hr*4GHoOFPYCwJb'
        'Vs)`}iYhMvv2L6z_;=Z)*C5&(;4bTRf5V$H-EK#Djat0scft)@DO0Db@UK$R4N#J@=XX`QDKZc;ZJOdHEtg=SZQ69ZhA)wBm#TWCyh1taVyh|TeR{>a-lql*'
        '-Z`71DmJ@~v*u}jn}W1sgF;eqyzS(<mv!2RrnhNXtk%MbUoRct4RluTKzltiDd1XMf0XZ?Gs!nZ!_q)}IXFU=Zquv)DM|?3&J;3xy4$9JtN^&+MoPrA+!`sy'
        'h|uP2Edj-^u8ORHjBtmz`ZG9HQ<u&dI3OFS2dui=Zb1ve(aQQ3KJ~<<ccoJVw35}q)&h5L7Bx`&51)p47n`(ObNCM&woEp4&Px=x`}`+$nv5=|`D326A0W|<'
        'J~z0vDqAWs2J;#E8`-bAD()})877f%@5k9_MKKt4r4d4ihCrO$IJpAlYjRhTShd?+f>l8MV~(B%X<>D#;g8O19q^MjU~+Qnh^;oFuH+<E{Edb$;=Rf_9$?T*'
        'pYp6p{`Y?X-QWHt5`vlx_1x#Qd^NYx@Bf6sAO55dwq??3!H_;`W>=Xwkt-->w;m>(=Vq0!-~K(I?OGY1hq2cK@{li&;j&LER;BXfvbmP_8dNc4Av`ZnU<Qdb'
        'DawpiR79dp39q~pDK9rAy!lw#$DCoIY{i-ci|CLW^`UKgBZn#(l;<-M(rXn7K+xP(Q*W$PJE9IK`3)~&C7u%WB?lMcQ$C&#rw50pR~^KMDVyt*(p{g8;3w2u'
        '5F?{nlmgA3kJ}BD8A%J-m?v4<a+HH}-eyf9DM0(;I|oX}riSI9;?8Z+tsUlU*LSVR<x1g`f-O2|f#4=C7^jgd)zmK{Yqy24=jo<jH|pDJ0P~{Z(u3O97ke=m'
        '{W<~3J_QCKL8wfMU>d9A<d%zcrS*$I`Y(Yt_aa(q%@mr6-sqVcebIQq^kycSUA;Asv$1{aCuFle>Ogjx8mxi|QolN{4iz>~2b2)%5D(y>Vouk?ysQ(b{iT15'
        '-vNg7AkaNm=lnlOnt=tgjF&RVAeKkkgv^o4Osv8NWTxR}32$N1MnR~SF?HL)e`B4}2@<}p?C*b=h8LAs9F@98&WX`~*rV6G&VaAWQzkjM=BvCG>&BLgrTuMI'
        '*6lvqg2r^QMCzMoKBGWH*Y-M*<&{v2R_h9M8oCz$$@;o2>8DKks%_>vt37pN^)b|Ta<rK54bc?%aZkWf>C8xYnuM!FmXdZJ`bu*mFlS*JZ(~8D;HgR*KYlWm'
        'S2>iSRj#Fyp<qmeAJ0`f<gkPQTX?Ayf7}Za#!J18y1~4S9*1UVBLO=OFZK-6hVwR`s!cyGjRI4fz+N<;nUSNoHsYDusDB)ui5JtnVSI$do<(9eHt70DrpYl)'
        'ZsZ+>X5zy%sTUm~t#6Z-&GqL7@li}0@l0(#IS$Xni)r3CI6`7(lbFnP=+fvou1$ERw&So&oS0^1>?nCfnf0uamTwpN38yWa%uh3MQM<fPHgyrZ%-?+SvQ)g&'
        '_ni|9Gk5ua-*QeBW(cUGg4htS2A_OD>Sq*Q#E=qAnbVLsm&efZACmkTB^Na;m2*a@Vc|8blLlJ;Ly|wE(3-Qx=5A$JFWKC!=A``i0jZx=T|JG=bD)%ZTDiw6'
        '<`c_4_PXh*<sW;s^o?eq!~0v)wGO$xT=DL<ZmzXWu2D5D|7j<#iRj8%yq9$p*5`X_X!8thzM+j7+oWM;qfM=zv6UKI2ZQe$RmWHqRVVfn2My!}d;$$5*Bf04'
        '<N}*Z-}@)pVFJ}stDb80etrC$KDCH2Y~&}yj%a^|(DJPAcY%=<u{No;=S{Q?TcYjT6M9d-cbI<c-XnwD6+S3|HiL(?<l|l+_XY=h{ezVCd2N#P_Y}r^7-A2b'
        'qJ92Ff7G4SS4n>m3n*%KTeQVy*WZij^{}p+;%6D1qdvR<Q`}!==|{+`EO!05noewz3}+B#n^4z~Y=(oZ_O9*tMoThdUw_auDJZ$VUCZ+!7e{5$6=|7hgXF2`'
        'FoGi2Ta2fniE_6^oPVilccGk`9>klDPLr)X@eoH2y<M+w^~0=%dIFsc=i)l`Q1g)fpr$9ToC?V!MQTv&s1Kq2LY{|e+8q(5D=^Ytt<4E^U!J*y7PYf1FiQij'
        'HNW<Z?Qe4=!;O%`Je>^P!^dz#M&aj?_;>*RCr230=*5rTDHf3H#X+u8$4oNB>PmAe(0?8^IMIfDt{|QT*=Fz%<~fjU28J-tfh;pXJSmuGL0?UVFJOm9_oau7'
        '1o5MvV9~FKmgw`a2~PuTe#KP069EftU*+Lcz(!l;;Z(pvJ5YHz75EB#Kc>DP(@!4NzaNmc8n07LWQkei4<7ao1jPs<6oc%5E0GBK1%g5Z5f_6V27~B;ZIBTI'
        '1jPs<6oU+d(E$fwDE&rSGRB~f!4QGeJ&?LXiblE^^e`A;Fh(Gy^nh9104p1V0S03PQi?$q*p)^o!}`Wxgg{C#=wmQs2j=myDzF+URwKn~q*#qKKBPB>T|Yt~'
        'B^dNE7~*(y4~0z-Vbey~v>0R<j1cIN$e10*F9yR+FXiiil3G0FbD(^VmCq1U3c$u(G)%K?_)Sso+Wj{)Wu`Y&N$qb4+1p!*OR7YVYUWUJ!&q?@La54|qIAe9'
        'm^txnLTr8Qn#&aJ|4oKaHF?5ki+QmRJqlU(t5GHN8)Ek1s8atMwU?RdtnUBXaq{?7<0lY&FI0o46ngqK?0ML!R|VY*>UlBxqxJ>lSj+=`Bw$wI)hm4Xk{`ax'
        'H|xU?_3i3aF3q6>Z+v%7?@|Fb^6cc9%A|UO4c}9n^<l^-U)bwjoZ#6xftn;{mjb`k>Wo!y)x4@RWQEvH8955_C}jL_X&YnrAFATf2t|hqsI>7I8*QSN!Jq&6'
        'OJ|K2>pg<?l)y9{hKtkXWO&`yKW-boCl40^_FbMjLe}8&_<5+w>$*`-#{1UsUF6s!4{)awKlNSYV!SjVkCv63v48a1KYE+L*$(iHjtGOqRc_KLFRZ7--|O3T'
        'f394EyqL1^ypS;J`y>vc$c@$GW07D9^Ib|{6`_nqF2lWE97e9^1`!KlKXe1r+xg*?`XCQ(O#L{ZKJ|PTCX5N5#%GkW$PZXZJi?gPOM{TcF%A8gxgiNc0~6|_'
        'Qu8@AWk{t4(ERIP?jwt@-WWj3<LLW+!sG-hOwVx&H})7f1@T?+H}XBKau!1`3uqXJ9+-q^ZsF4ioPxMf1nv`g{>g3uE)_5@VqoGRa?!mux!i{Vcmwz^fj&Rd'
        '+#-ZN7|No61z}A6XW|z|M^It^EXRmE${^Z>jfv;Rx?g}v+%N`nK~m6z7+irxG=^*wx+Ff?DFT;3qVR$!@M1z}sHdbL^n)M_smK>0dhsLQix3Ll!hGn0PWD`~'
        'h0zOCI5^8IU<n~!5JJ2|5|0B->7Z>76d(BnEapYCbm4nGEHNws@A3SIp6nTZ6h{Pjp#gK@8;ibJ`JtdMdMKofNb80~0oek$7kN+k_cQSf2u4gS#;`}u@QkJ9'
        '^NA+@4089I>T{^wZ=w6Cy@c#b$i6J`FH8K(7lM~B1YgoGUN#S&&E|o!5ym&$?k?G+ZQE<De@HRzd`-WJ2qTCHW5Z_Ex+cnd0s+&>4n4cF8;S$<PdseHiKh?T'
        '{P1CV8e!|d=iSD1jb_Bdk2I7Q73vELMP?0Q+I(H?e}&s%h5c`BBl^$j$<*}hXm~6Kw)pfvL#Ry1'
    ),
    'solutions/I001/metro_six_trains.json': (
        'c-rk<&2A$}a=tIH?;z+rQ=1w2?+2K(?{0%A7K;*RBvK}+{_$WAwl7}z2L|?P7`FG|i($iO!}iPU?95~Mi=s$HP)s&Qtya4|A{sMYOjc%OWW*O=L}pcg`^#UP'
        'ot?MK<?MBPb^Zruf5g{k+y9-NIn$Ugb{Fa@s;i=|Ea}U@mz%3U{$g(k8%X@r2P>|UFR~lsle~1^$;;?Mbr34@&Y-Sx@v<9Rq&(JVHD=1LI*5<*rzu7ydsL&i'
        's78rFO|*nu9VMzeOSDSwx}Ok~@Ht2s$g-|$t71qA=tzwdt(MoyafqxMCs?YFL+VzDq_mcGPu5DI$Qw0mGDob;>2-`*jZ?B3hjLI8$a3<OQ#@kLPU$T>b*oi='
        'L7wykNDk`^`T96fxeY8vbxg`}DCo<qE*)%qHxB=AGuZj0ziF52+hu<M7ox%ibrscBi5eH!u%&$-nW0)RuhuK6<+3JgTTN<^nCdR;TvCvh6r_0#X=;!_$^$a5'
        'WMz<`tTtQaN!F--v`O1!lwBHA*H_XGYqY~U?XXdMUD0kv#~ju~4Z<4cqK3Jmz>4(pQwZ(|Flg)wA-)gFgkO2>SN;gld9Amk^hQSMjkFp`tC5O5GEUHlpQ8o_'
        '1>EGdqLP}tGa(!ShHNylX<*QoL0@Kd>1;NKfMIz%KL80TY!<5mth`X6Hz>!bPs*w}?R!xDN;{W579TWDsrz)>(W_$ypefNKuY4V6oKdUyAy-d52hHP-%;Bf#'
        '+8?<JC)?5y%QCrsW$VyYOwIUJi}I1;_AU;@<2U`)`#Jh)7o^~&9#otnB#*hM6Im|>I`u;33U#@CP&vgTF6tCdvz^CW*r%0STK<tpccO}2ss7A<u$_2C8~1)z'
        'g|(^`YZ`m(qLvrts=L_JE~pYANA2Y6+tvEIpRW)2tfB(q?_a75i3wjyJ$_lLGy2k~?qsypO{O}mIkofC`Zjv5Cv|<|g(B8px~J{jJVqzx5&Hgcxk<UHtaLo0'
        'Yb6`iF5HJ2iPfDQ=y*T&9e1fmt%I6g{CM{Bs3k777SgNzv4pmtP1nlEK3pUA<B4snkp3uyu@#51rwL7`IA`te2P5BQ-%j4N?+((`$K@kb6jv?r2vJbQhEk67'
        '@}N&~6;2#sU(R%7ga>U;K8JK-4)-)8e4IHvZXJ$~kdBPtpJ0UJ*6N>R4)1Auwt9eY^u>I<XqS@%jvi7|?klyXu|<AF4YzS8{4ACxITCf?Ci`06?V6Osp-!xc'
        'O`#yNcXShyYBxzpAe&O-gHH!~<$@J?UoDj8CRt-eQOPtB0-Ei|$|`CT(U#SZvn?qckcjhj6T|(FVP)R>lHK;lH3j9ydI~A1*#%ny$r62&V<u-wl|E85p0;Yp'
        'st)2yDlR;j6xZlOa5+^MOq$sv{$4A$=Z12W22|qxWlBv-xn^Ftr0Au!#dN=5##BwuH`Y0SXlY?uuq=}fSS75`74lNi0n6dCR|{mE3x~|lG?0x#)&77CCb*(('
        '3MLYLh=&Z&8yg+vO%tiRLW({ode{Vy3whg}Y=SRlp9og@UXygu!?eOf#ihpCoV?GD_L^X$F+s3Q8=;&s)fjAcA%>`|)MZm>E9m_V*)<_k&dwbd^l5BW0O$ap'
        'v-!pUB?R>rdX2Kogay36ER9XF>?DBzm$5`y+zGi}bSZ_zu>xHb!fMF!N>W!b$+Bf~RrCd*TCt7OL}&Nzl&v9>y!6Ehr<Vrbxc~Q9_7jZ&ZhpiFfHfyt0X4bE'
        'J7rMPCZcQtYv~O=jTNX?Z4_8}3eScO?bYn!a(x&aK9Zp|Nko>$lM_&qMN72zm;+NFVVq4-ID=SIU3}he2H!a}goWAq=nrx+L^R8|f50<AiX925MTfCLq$PW('
        'L)$p-yxj#bTQk-Kt4~2tNXKLo!#s@m4l&#zsAUaY1cD$<8srfH*9WmTi^x?%iS{nq$DcQi<3JG20ZPTJDHMCqJOe(07{khfRVJz+kx4-cbsJ?<v&u3}fxUQX'
        'cEwWyHxefZn&J|cIzQkVe6}eBbI?d(i3UxfZh!=4=##cU3ub9j%nvLO9)xucI+Q{;P)G27@8<>*gBIRL25FOloO3pQZv0K4>6>=OSUMW_)5XElOfP)vg>Sv^'
        't)DU9y6UHEz{BNiK6y6A_0sE0uRp(Dh10E<ZMU8+4xJ^0_k-SoK}E1&Bnl$uKvM*t7-&om(I(XrLC+G>01qOYPrQdpE*2yOJkAQRXBnIWkK&W4IcKVZ9)c7V'
        'fTA-Q>@H;`tjpPeh!;veI8xnvZ$WB&=0^^q*HJG+nuKI0c;lj)i7SSC!mZFxQcYk}ekc}3ACHP_Qv^p1Aji(gf+U)fVR_IN(A&PaDIxuf#m3;HzRP+CEk*+-'
        '7IYJIk|`!mY+Tp_cu>@W@m$HF9#c3+!?J?MQvpwPPLbxE3a^_n#ah|mvEs;ctiixo8g&oY23bQ9rUDJ9yDV}~@KxfC1l>eDy_5~Oy^qi8c^KSgC=p5rF=k~d'
        'xtvQ-zvVO_2d|o9$e3&_2Dz&=ZN7^#xVA?E8)DHdCg+kksllxzo2(yH1|=X>sps~*vREo4lMWg)PMa@!56Qy(igiJ?z|$cx%+H0Sjnc3?8yG&pHmz#HI<gUi'
        '|9kCt7y{-9lf~VXk2pg~4*rd-E_kb54QN5hL_Vt>NINL9?S!NU><fmH_WYz6WZ75~0~u5cY!c$w5R=hUrvk2+$YM?6F~z1x#ybnP3`8NNBv>X)Goi)jqNV}x'
        'GO1uahbl<aH-Yv==qWLFDVZ{c2`*ttV)9u-W`Pv~g+SQg*Ys=^^JV+ZbJoPT5XHy#!(h!u?4+OtAi+5&kk(2RE^Lu0K(FvuXM;QG9{6HpfGk}3A}?Fur0Axw'
        'mFHS6giHgd1tX4b;|j7~hs8%S?Fm0XbQCQKfMU7UWG#G=)IIQAz=p?6bn!1k#-Y$uLeRq?RC5&owgQv#RY56a3<@{Epi%WOgi!bnAUioLM;!`uh!iCl5BJdb'
        '_@Tbw5M3$Bd$3%T0)jexu*ep&At#SK4si!yR(qO;vwH&}P00Ls%)LCRVSWKW<_aAL8QH=`4WJ1E7Q9)t5MvuwDInS<F$pvwa+aZb0gx_oAVfUJPiL9rF_L}O'
        'ppzPg2FD-(07Q_EQZOtu+#j9+Yqeg^23IA6GzAN0Lni3EKxPPkuwJBFT!uY>^TC9@90~D*0R4bF&&8y=U0LoMam#ylJ-Ob1ZV)h^@F#j@2^mz8217|j-2w#V'
        't<w-OwAGzq>9O{X*V0H+1XTkkE37j>MO{#M6%<GC0`MXydr17i9|$311dv>|WS$$8ik0vJz=wN)><PCKTdHh<^Mc%1s5S=W_fUf2s0Lx7lvD*jj*5t3plyJ('
        'AVCRVVl8sPYH{F_EdvpRKO#!0@8N6c331&+cTu(wlT8lnG00j5#-|(+y+L%DsJMsmV0L}oPiF19A1!XzFM0b*uP?nm2MxP-yV?B3>t1?&>Ge6hZna)4+lzj*'
        'YG3!ySESBdD+1|8kd8$q>}UyKxm*VTOHd3OseR0#I9$WZuAFoW$ktGgab#ryjY%3f9m2n5&g65IttQTG4T}ld60D$*;P2=b375CIDB76=C?J?hA<!Yx_h1GI'
        '<UU5OxX2dt#A!|dyDG?jMH5&$m*v2gB3A{fqIyRm8H?Nnlr4!4{7|<uz935vS<>Ku6u|Ra9gucmTy+ocF(Kh#hLxl^K0&Ksc+3!eka>kG9us%Q6fm_=%PM2T'
        '^)t&nnEAR$)*|F#P6kPk4@SYA(Slha|1rUOu9~QOz&Hsiib$zNfd?%h@1Vt;0c9(8BOw7;HYc<c6LgZF)rBM1E)!=HNMj-;Ie+k3E=VOR;K)h11)7+#CJ@)a'
        'T(_v3h)ckhqOne?1}U*eN>TVV5=qoCAwuM|hf^Sr^uBKXj;n2K<y?^x4g@ox#MxDJ@Z!A|Bryfr#R4PC(Y8b0Y!Wy=#A#JaW?_(!V<sx|b8rdx7cyTYf6i4!'
        '%}4_avXuZ}A?>ML0)uTLuY^fU`{xoakO-Mhh%$*A?nxGa!<7K3RJ266A<`6N@l>2l#(@>kE9b8zU>&R2$GIdH3?0GKz09tV$WttEbV@NwAmch=;R;|<m1^9<'
        '9+aUVAfJ&brROXs05jR|DeF@%T%XI_Ws3EXux`KUUv^Pmc2Qn-QC@aYUUpGlc2Q1CB&w(3NWV&qU(*2CWt&1Ul!TSYHb@FGEC<oR2x|imX%G#d#(<bcf+kpg'
        'Fa)s<3@NgyN-RsI$>1b>XbO;4BM^Jy@ewGS*+Jkc2-o5~t>g2WSVzy{2iO=zlY<ceis38xSr%LyX$F`~F>oH{B3L!iL``A)2D=5dK%#Q8h#bZv&&?r3iNjPb'
        'H#Tyd0FHu)$-x{uU*^NQTqlkq2?6s0C?RR#3=6Zi@(i)zx~b)T8{X!i(?w*O3#OC66|&V@jDUpzuY*S_{qj*TKI9D>Mx&ET9CogZ=UR6`IFLrePp>&-K0NK5'
        'VmeL2u$PXAmvCWKK=L;GQs6pHG?jsnB|b;&*i6MMwb-mPZ`feoz!Gs+1~7rT!{YhSxT_uz-ggwFY2a9ftJw@%a=}6as6m%tF(80qtbwB;gMcoOr4|uliJ!ZK'
        'qd<<x>6Qf5oM7}c?2X_*=2TY!@?pLJDkhbYq(6ja;9Q7t5Qj=o{xFa}KGDvcN!eNfKqETXfN(Blx30ll5f?EQmfxN#p<`#}Cn13i9Kw`#p*c_(Oqt2Iv_r#)'
        'j;O;<#@ji{*s$)rn*)pm>laPKIc>+F7C8LGe7cA}Fjt3D*ev0YMNC{O!3S=em4t9duuzaF7DNfiq?z>#IjxgA%vgU;GXV=Zx>NmRFKrRd5Rpa!HGs2_(Mw+l'
        '$XY=UksyMDIuYFP1#Swwp*if$iRX?v<|73(T+_h{*8@#EUH8jTciAp4KFe^kR|6BOCVt`t%n9HK#w(QL0R^C7Fyz4beo;PXnNu-&8?p~I^TaR6<OC9{7i278'
        'Ldnz}6ar+N>cZ|7!sJU>p(20`l42xc(h>MoR|qMfB0vV1v^?>Rr2%OJtY)4kkph3i`_?dBs8F6CV8k%IC0Y1X1D7_ANULgLQR$Yq|FCeJG5DmFiwKO~F%KAm'
        'mGWAC=mil8*n`=~himu=YmTsG*j$wlY_N8jzIsmP8BwV!?<b5w@+FNJt1zcQDuc!Re4~@Du*oGZ$kn`qM@Qa+mg|TmM*0eS&HT`Sv<t^f5a}BNn~AI$F+;9S'
        'ftq7|k;2)c2@`SwxEn~*P;5M6tg6Tsm2V+30w<BKL0aQ9J%tGuE<hlIN_*Uo4VY~|1|94y+!(nL7yX#RMzvV*2tJe&5Kqi8aaEzsDRBdPJm)Hyh(xE*fYnAm'
        '-2>fwIj-Zk8AQMn5+Fo38x>RK3L>Tmi)8Fl(gGd4X9~y~q9Z8#Ny3(T%>@9{58lR+J-siYO=hclQ2S(IOukbby%jFC@Z*TFnqhw06iN{?K8(gw!J3x3Cw|g='
        'O33TEf)4LuNKLUG=00U|rRZb^%7AEQLS(K#C-iwmxlb6^gbxCgi8o4sU2I)dX+LEOCgzA0=7VZrO1$q-PklaVJ|<uL-|+Lk9**jHw=*7-_tPY2N?6{*1Cqi0'
        'qII8j#A|Qg&aP(d^4+tYIN&s8fQ#)%I3R2tE@{H<Bbyu+BG93`I6sN<x0&CL@0gYhAK4U<BMk>I?>@EF<8zDfs=_Bo`6J$n2m4FR+U|OgEuKx&JF_o7v7LeD'
        '?Ix|75)FHp@+%rn2$Z{DSN(xsdNstHXorvJqHwrpViM#_Dibv00hXJOlmZbRz=vo%d<6Z&U7n9mz-=E)7{2T+hqq0CwfB^P(ee%&z!;0DUeMqg=QH!*bf--('
        'nh<>v$q)*Q{5=8;f(BF*`J=i5PXh6ZT&9<DI*?vYtpPfqGLX|%UrC_etol>`j&%S2Q>w}^ydz+efAF>n$0w+XbKg5<s3yd-$N;dn2ySz@y6kLPE*yXuBW=A&'
        'ph<(4VK08`B2^3H_nBpT@2_(85xN17{%+u?tPfF%-{NrBzif)b$?H(|{FqHJz!jqWaZa#GSlIid1Y{zgbo>eh*1ht{<hb|&)Z~wpABM!6=g144eys%e7aZ%3'
        'cW$)efGWd&k5?WH<L3I!1}&;m8a`PL_q%(Ug7hThsAhQS8<Ib8Gub=rA5-8e6p>T17(U^RG@3XTc}aj88^HLP?r;2A_GdUgXJ#61Sb{^3OTX@~R)<a;eDRb2'
        'Rtp0!J-zhw0X@k#RgS;zyY=jKKk63OH;Z{cU$gCgyZPn$S9Y|XUH9vDe8rhO(kb51efTzt^RH-h_a+hijEj@S^XqiNuHB9LdB411t^_t7ILmj4lt^RDj<cVC'
        '<srs=y<G4=<$&C;89?j1`zPG`(e}aU(c*Q#ylQU-PrIAU>-K6kY40AJ-cI4BU9E;gq3h*sza5Atd)2S|(R8sKt@<nIpr4G^{oB3YVYJyCGTjbu)!xF#`Kn*O'
        'o^}0bwH`)e8SFNii6h|CtHqnq>vlO~^{qzTW#4@>h=PP+`|D-TvfT3UyR~2y0zgwjxZ@3VXle77l<&5smUey1gPu?Ob~Quiqs#twIa{q~-TD5yLMgY0d%RO?'
        'zgmyRm>~-`zrDKJe0@E;8C|qD`n!I8x!|9j55MmxXWe4K@9D#2&sKfA>@LsV%+{A@tHtfI>(Azk`PFQW@6U!sm|yhEUu~@5tY@({OSS3y{)<7I;E20_Er2Z$'
        'iv-J<3~gNg<aZna*!hgyT@C=?y=c34qtlJxx_vvlzP%pxf3g{PwCq>2$?foO{oV8N^Vw>3+Y2*$q*+|g=EG=rFM$>lBJpqR?S#5ov@Gxb%TIURY|Cxmyt(9`'
        'J*a1Ge}A!@P3~N8``fUoCGFf#nigbQ4YOO1?tElW%&k=BYz})Jtu9*%k&R&jW;`w(bsciPK6ULlwLbK1kMK{E*ah28W1-G;?G#HF#*@i7c9U4_WXRjkcWUk5'
        '%5Eq9xEq($^>&=oxTR^Ey$RFSajY*e=P6RamLJEozV8vJ%eW`oO(w1D@y)K=)#3_RA$oSx+)k6}(lqDk)Uq^&cX;x|^G*`^GVY8Y=ho#hpHkx!eVw1QdEAB6'
        'PwD*Ld0)@^H=<`Gn3LXfQMtp^OK5F32FbG+pq-k8rEe$H=59CwJoc09iXBh#bUX>cc9hQV0cz6U_xtS@!OwsHAAkPizx?)h|M}Y={_)RVz54Ng{_e+r`s*M5'
        '_TRt%=f8OM>ihrt&G*0ln;(Atm%sn}e|`1p54ot0FaPZye)r#hwYlxpD-%X{+F15C?QGdknwxh|sge&Dafim&P{Gv(H1C9recPI8m$Qp74RRAd1v_(Gd2IdE'
        '*>N|Wx-suxxxVH9O#5!qf}&0)(RGQ=H!^;=RWerNX00q^+Vx0JCmoiJO2~Z|T%Ubg%rsAnX?t+bsp%(O$|kpbQh&myC{66hLmU3yl((?8!F)MH=cj!N=p}b%'
        '+K>5p&nXOd0v#ucu{FuTgbZ7JYE5rim{Q+!Nh2jH!bFDtuV&Y?wZIZ6bO$Bt%OwnMK$z`Ub6D%*26xW>bOU(^f9<@zdWXm{>fiR=?HzDRoSY&6aBKu3z;YOL'
        'Hg?amk&FE+1s<E9Heau{5Wj~mteDY3T<$rn!vG}YBX`?8mB}SLw|kG$`Ni#WF`h|V*+c3<?A@r>?ad9p?F_=rrnBA10|5T=7x?qPy6m;X'
    ),
}

def _define_continuous_metro():
    global arrays, check, controllable, math, np, score, solve, stored_traction, time
    """Continuous metro service, with one operating timetable and persistent platform storage."""
    import math
    import time
    import numpy as np


    def stored_traction(braking,used,traction,incoming,initial,capacity,charge,discharge,rho):
        total=0.
        for s in range(braking.shape[0]):
            state=initial
            for j in range(braking.shape[1]):
                gain=min(charge*max(0.,braking[s,j]-used[s,j]/rho),capacity-state);state+=gain
                take=min(discharge*state,max(0.,traction[s,j]-incoming[s,j]));state-=take/discharge
                total+=take
        return total


    def arrays(data):
        names=('run_plan','dwell_plan','departure_plan','run_disturbance','dwell_disturbance','initial_arrivals','previous_departures','arrival_rates','alighting_rates')
        a={k:np.asarray(data[k],dtype=float) for k in names};s,j=a['dwell_plan'].shape
        if s!=10 or j!=data['operating_trains']:raise ValueError('Invalid metro timetable dimensions')
        for k in names:
            shape=(s-1,j) if k.startswith('run_') else (s,) if k=='previous_departures' else (j,) if k=='initial_arrivals' else (s,j)
            if a[k].shape!=shape or not np.isfinite(a[k]).all():raise ValueError('Incorrect/nonfinite field '+k)
        try:
            from numba import njit
            compiled=njit(stored_traction)
        except ImportError:compiled=stored_traction
        a['storage_evaluator']=compiled
        return a


    def score(data,a,xx,gg,custom=None,keep=False):
        if xx.shape!=a['run_plan'].shape or gg.shape!=a['dwell_plan'].shape or not np.isfinite(xx).all() or not np.isfinite(gg).all():raise ValueError('Invalid train-control dimensions')
        if np.max(abs(xx))>30 or np.max(abs(gg))>15:raise ValueError('Train control exceeds source bounds')
        r=a['run_plan']+a['run_disturbance']+xx;l=a['dwell_plan']+a['dwell_disturbance']+gg;S,J=l.shape
        arr=np.empty_like(l);dep=np.empty_like(l);arr[0]=a['initial_arrivals'];dep[0]=arr[0]+l[0]
        for s in range(1,S):arr[s]=dep[s-1]+r[s-1];dep[s]=arr[s]+l[s]
        h=np.column_stack((dep[:,0]-a['previous_departures'],np.diff(dep,axis=1)))
        if h[:,1:].min()<data['min_headway']-1e-8 or h.min()<0 or l.min()<data['min_dwell']-1e-8 or r[4].min()<300 or r[4].max()>600:raise ValueError('Headway, dwell or turnaround violation')
        cap=data['capacity'];n=np.zeros_like(dep);awaiting=0.;dwell_slack=math.inf;passenger_bound=0.
        for s in range(S):
            prev=n[s-1] if s else np.zeros(J);off=a['alighting_rates'][s]*prev;arrivals=a['arrival_rates'][s]*h[s];room=cap-prev+off
            if np.all(arrivals<=room):
                board=arrivals;backlog=np.zeros(J)
            else:
                cum=np.cumsum(arrivals-room);backlog=cum-np.minimum(0,np.minimum.accumulate(cum))
                board=arrivals+np.r_[0.,backlog[:-1]]-backlog
            n[s]=prev+board-off
            awaiting+=np.sum(np.r_[0.,backlog[:-1]]*h[s])
            dwell_slack=min(dwell_slack,float(np.min(l[s]-data['door_seconds']-data['boarding_seconds_per_passenger']*(board+off))))
            passenger_bound=max(passenger_bound,float(n[s].max()))
        if dwell_slack< -1e-8:raise ValueError('Boarding and alighting exceed available dwell time')
        tra=np.zeros_like(l);brk=np.zeros_like(l);acc=np.zeros_like(l);dec=np.zeros_like(l)
        for s,levels in enumerate(data['running_levels']):
            ix=np.searchsorted(levels['lower_time'],r[s],side='right')-1
            if ix.min()<0:raise ValueError('A run time falls below every energy level')
            mass=data['empty_mass_tonnes']+data['passenger_mass_tonnes']*n[s]
            tra[s]=mass*np.asarray(levels['traction_kwh_per_tonne'])[ix];brk[s+1]=mass*np.asarray(levels['braking_kwh_per_tonne'])[ix]
            acc[s]=np.asarray(levels['acceleration_seconds'])[ix];dec[s+1]=np.asarray(levels['deceleration_seconds'])[ix]
        out=np.zeros_like(l);received=np.zeros_like(l);saved=[];sparse_seen=set();pair_count=0
        for s in range(S):
            opposite=S-1-s
            if np.any(np.diff(dep[opposite])<=acc[opposite].max()+dec[s].max()) or np.any(np.diff(arr[s])<=acc[opposite].max()+dec[s].max()):
                raise ValueError('Source service spacing does not separate current braking and acceleration intervals')
            if custom is None:
                k=np.searchsorted(dep[opposite],arr[s],side='left')-1;good=k>=0;j=np.flatnonzero(good);indices=k[good]
                overlap=np.maximum(0.,np.minimum(arr[s,j],dep[opposite,indices]+acc[opposite,indices])-np.maximum(arr[s,j]-dec[s,j],dep[opposite,indices]))
                valid=overlap>1e-8;j=j[valid];indices=indices[valid];overlap=overlap[valid];pair_count+=len(j)
                z=np.minimum.reduce((data['rho1']*brk[s,j],data['rho2_kwh_per_second']*overlap,tra[opposite,indices]))
                out[s,j]=z;received[opposite,indices]=z
                if keep:saved.extend([s,int(a0),int(b0),float(val)] for a0,b0,val in zip(j,indices,z) if val)
        if custom is not None:
            for row in custom:
                if len(row)!=4:raise ValueError('Invalid energy transfer coordinate')
                s,j,k,z=row
                if any(type(v) not in (int,float) or not math.isfinite(v) or int(v)!=v for v in (s,j,k)):raise ValueError('Nonintegral energy transfer coordinate')
                s,j,k=map(int,(s,j,k));key=s,j,k
                if not 0<=s<S or not 0<=j<J or not 0<=k<J or key in sparse_seen:raise ValueError('Repeated/out-of-range energy transfer coordinate')
                sparse_seen.add(key);z=float(z);op=S-1-s;duration=max(0.,min(arr[s,j],dep[op,k]+acc[op,k])-max(arr[s,j]-dec[s,j],dep[op,k]))
                if not math.isfinite(z) or z<0 or z>data['rho2_kwh_per_second']*duration+1e-8:raise ValueError('Transfer exceeds physical overlap')
                out[s,j]+=z;received[op,k]+=z
            if np.max(out-data['rho1']*brk)>1e-8 or np.max(received-tra)>1e-8:raise ValueError('Transfer exceeds available braking energy or traction demand')
            pair_count=len(sparse_seen)
        use=a['storage_evaluator'](brk,out,tra,received,data['initial_storage_kwh'],data['storage_capacity_kwh'],data['charge_efficiency'],data['discharge_efficiency'],data['rho1'])
        aux=np.sum((data['auxiliary_kw']+data['passenger_auxiliary_kw']*n[:-1])*(arr[1:]-arr[:-1])/3600.)
        w=data['weights'];F1=w[0]*np.sum((dep-a['departure_plan'])**2)+w[1]*np.sum((h[:,1:]-data['planned_headway'])**2)
        F2=w[2]*.5*np.sum(a['arrival_rates']*h*h)+w[3]*awaiting;F3=w[4]*(np.sum(tra)+aux-np.sum(received)-use);F4=w[5]*(np.sum(xx*xx)+np.sum(gg*gg))
        return float(F1+F2+F3+F4),saved,{'minimum_passenger_dwell_slack':dwell_slack,'largest_onboard':passenger_bound,'positive_overlap_entries':pair_count,
                                        'components':[float(x) for x in (F1,F2,F3,F4)]}


    def controllable(data,a=None):
        a=arrays(data) if a is None else a;J=a['dwell_plan'].shape[1];epsilon=.01
        headways=np.diff(a['departure_plan'],axis=1)
        free=np.r_[np.all(headways>=data['min_headway']+epsilon,axis=0),True]
        # At the compensated schedule, changing any one train/station control by
        # epsilon delays only that train at that station and downstream. Upper-bound
        # boardings plus alightings using all stations since the previous terminus.
        h=np.column_stack((a['departure_plan'][:,0]-a['previous_departures'],headways));load=np.zeros(J);peak=0.
        for st in range(10):
            off=a['alighting_rates'][st]*load;board=a['arrival_rates'][st]*(h[st]+epsilon)
            load=load-off+board
            if np.max(load)>data['capacity'] or np.any(a['dwell_plan'][st]<data['door_seconds']+data['boarding_seconds_per_passenger']*(off+board)):raise ValueError('Independent perturbation needs a tighter passenger bound')
        if a['run_plan'][4].max()+epsilon>600 or np.max(abs(a['run_disturbance']))+epsilon>=30 or np.max(abs(a['dwell_disturbance']))+epsilon>=15:raise ValueError('No feasible one-sided control perturbation')
        return int(free.sum())*19


    def check(data,result,a=None):
        try:
            a=arrays(data) if a is None else a;p=result['decision_values']
            if p['encoding']!='continuous_metro_controls_v1':raise ValueError('Unrecognized train-control encoding')
            val,_,stats=score(data,a,np.asarray(p['run_adjustment'],dtype=float),np.asarray(p['dwell_adjustment'],dtype=float),custom=p['immediate_transfers'])
            if 'objective_value' in result:
                obj=float(result['objective_value'])
                if not math.isfinite(obj) or abs(obj-val)>1e-5+1e-10*abs(val):raise ValueError('Wrong metro objective')
            return dict(passed=True,objective_recomputed=val,source_pair_rows_checked=10*data['operating_trains']**2,**stats)
        except (TypeError,ValueError,KeyError,IndexError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


    def solve(data,budget):
        """Continue optimizing original train controls until the absolute shared deadline."""
        import os

        started=time.monotonic()
        deadline=min(started+min(budget,3600.),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
        a=arrays(data)
        x=-a['run_disturbance'].copy()
        g=-a['dwell_disturbance'].copy()
        best=score(data,a,x,g)[0]
        calls=1
        feasible=1
        accepted=0
        step_sizes=(10.,5.,2.,1.,.5,.25,.125)
        rng=np.random.default_rng(3602024)
        search_started=time.monotonic()
        last_finished=search_started

        def trial(changes):
            nonlocal best,calls,feasible,accepted,last_finished
            if time.monotonic()>=deadline:
                return
            previous=[source[idx] for source,idx,_,_ in changes]
            replacements=[value+delta for value,(_,_,delta,_) in zip(previous,changes)]
            if any(abs(value)>bound for value,(_,_,_,bound) in zip(replacements,changes)):
                return
            for value,(source,idx,_,_) in zip(replacements,changes):
                source[idx]=value
            try:
                value=score(data,a,x,g)[0]
                feasible+=1
            except ValueError:
                value=math.inf
            calls+=1
            last_finished=time.monotonic()
            if value<best-1.e-9:
                best=value
                accepted+=1
            else:
                for value,(source,idx,_,_) in zip(previous,changes):
                    source[idx]=value

        # Retain the original deterministic coordinate sweeps as the incumbent seed.
        for sweep in range(2):
            for step in step_sizes[:4]:
                if time.monotonic()>=deadline:
                    break
                for source,dist,bound in ((x,a['run_disturbance'],30),(g,a['dwell_disturbance'],15)):
                    if time.monotonic()>=deadline:
                        break
                    changed=np.flatnonzero(dist)
                    offset=(7*sweep+int(step))%source.size
                    dispersed=(np.linspace(0,source.size-1,8,dtype=int)+offset)%source.size
                    sample=sorted(set(changed[(int(step)+sweep)%3::3]).union(dispersed))
                    for coordinate in sample:
                        if time.monotonic()>=deadline:
                            break
                        idx=np.unravel_index(coordinate,source.shape)
                        for sign in (-1.,1.):
                            trial(((source,idx,sign*step,bound),))

        # Once the bounded seed sweeps finish, cover the remaining coordinates and
        # paired running/dwell moves that preserve the next departure. All trials
        # still run the complete passenger, headway, braking and storage equations.
        mode=0
        while time.monotonic()<deadline:
            mode+=1
            step=step_sizes[int(rng.integers(len(step_sizes)))]
            if rng.random()<.5:
                step=-step
            train=int(rng.integers(x.shape[1]))
            if mode%4==0:
                station=int(rng.integers(x.shape[0]))
                trial(((x,(station,train),step,30),(g,(station+1,train),-step,15)))
            else:
                source,bound=(x,30) if mode%2 else (g,15)
                station=int(rng.integers(source.shape[0]))
                trial(((source,(station,train),step,bound),))

        returned=time.monotonic()
        value,flow,_=score(data,a,x,g,keep=True)
        controls=dict(encoding='continuous_metro_controls_v1',run_adjustment=x.tolist(),dwell_adjustment=g.tolist(),
                      immediate_transfers=flow)
        replay=check(data,dict(decision_values=controls,objective_value=value),a)
        if not replay['passed']:
            raise ValueError(replay)
        return dict(status='feasible_heuristic',objective_value=value,decision_values=controls,validation=replay,
                    evaluations=calls,runtime_seconds=returned-started,independent_controls=controllable(data,a),
                    solver_metadata=dict(full_model_optimality_proven=False,termination_reason='instance_time_limit',
                                         search_started_monotonic=search_started,search_returned_monotonic=returned,
                                         last_completed_candidate_monotonic=last_finished,active_search_seconds=returned-search_started,
                                         tested_candidates=calls,feasible_candidates=feasible,accepted_improvements=accepted,
                                         continuation_neighborhood_trials=mode),
                    method='Original coordinate sweeps followed by continued single and paired train-control search with full source dynamics.')


_COMPONENTS = {
    'solver_code/continuous_metro.py':_define_continuous_metro,
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/selected_model_check.py': _define_solver_code_selected_model_check,
    'solver_code/solver_repaired.py': _define_solver_code_solver_repaired,
}

if __name__ == '__main__':
    if '--published-instance' in _sys.argv[1:]:
        import argparse as _argparse
        import json as _json
        import math as _math
        import os as _os
        import time as _time
        from pathlib import Path as _Path
        _start = _time.monotonic()
        _parser = _argparse.ArgumentParser()
        _parser.add_argument('--published-instance', required=True, type=_Path)
        _parser.add_argument('--output', required=True, type=_Path)
        _parser.add_argument('--time-limit', default=3600., type=float)
        _args = _parser.parse_args()
        if not _math.isfinite(_args.time_limit) or not 0 < _args.time_limit <= 3600:
            _parser.error('--time-limit must be positive and at most 3600 seconds')
        _deadline_key = 'BENCHMARK_INSTANCE_DEADLINE_MONOTONIC'
        _os.environ[_deadline_key] = str(min(_start + _args.time_limit, float(_os.environ.get(_deadline_key, 'inf'))))
        _solver = _load_component('solver_code/continuous_metro.py')
        _data = _json.loads(_args.published_instance.read_bytes())
        _solution = _solver.solve(_data, _args.time_limit)
        _args.output.parent.mkdir(parents=True, exist_ok=True)
        _target = _args.output.with_name(_args.output.name + '.tmp')
        with _target.open('w', encoding='utf-8') as _file:
            _json.dump(_solution, _file, ensure_ascii=False, allow_nan=False, separators=(',', ':'))
            _file.write('\n')
        _target.replace(_args.output)
        print(_solution['status'], _time.monotonic() - _start, flush=True)
        raise SystemExit(0)
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
