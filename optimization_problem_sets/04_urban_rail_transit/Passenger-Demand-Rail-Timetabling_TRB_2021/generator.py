#!/usr/bin/env python3
"""P0412: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0412'
_SOURCE_MANIFEST = {'id': 'P0412', 'solver': 'solver_code/solver.py'}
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
        _enhance_metro_generated=_enhance_metro_generated,
        _budget_clock=_budget_clock,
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
        if size<2:raise ValueError("Choose at least two physical stations per line")
        T=16+2*size
        lines=[];arrivals=[];alighting=[];plans=[]
        for l in range(2):
            v=2*size;cap=rng.randint(6,11);offset=[2*j for j in range(v)]
            counts=[[(rng.randint(1,4) if j<v-1 else 0) for t in range(T)] for j in range(v)]
            # At least one train will see requests beyond capacity at its first stop.
            counts[0][:3]=[cap,1,1]
            lines.append(dict(physical_stations=size,offset=offset,dwell=[1]*v,capacity=cap,min_services=3,max_services=5,
                              min_headway=3,max_headway=6,service_cost=rng.randint(8,18)))
            plans.append([3,7,11,15,19] if T>=19 else [3,7,11,15])
            arrivals.append(counts);alighting.append([.35]*(v-1)+[1])
        sc=[dict(id=1,probability=.5,arrivals=arrivals,alighting=alighting),dict(id=2,probability=.5,
            arrivals=[[[int(v*1.5) for v in row] for row in table] for table in arrivals],alighting=alighting)]
        return dict(tau=1,intervals=T,lines=lines,transfers=[dict(from_line=0,to_line=1,from_station=1,to_station=1,walk=1,ratio=.2)],
                    scenarios=sc,mu=.1,epsilon=8,seed=rng.randint(1,99999)),dict(departure_indices=plans),dict(
                        planted_first_headway=3,min_headway=3,first_train_first_station_saturates=True)

    if __name__=="__main__":
        run("P0412",{"small":2,"medium":4,"large":250},generate,"number of physical stations per line")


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
        parser.add_argument("--time-limit", type=float, default=3600, help="Shared seconds per generated instance, up to 3600")
        parser.add_argument('--frequent-services',type=int,help='Maximum number of trains on each of the two transfer lines in one operating day')
        parser.add_argument('--demand-samples',type=int,default=2)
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
            started = _budget_clock()
            _begin_case_budget(args.time_limit)
            seed = args.seed if args.scale else args.seed + int(pid[1:]) * 100 + i
            size = args.size or sizes[scale]
            folder = destination if args.scale and args.out else destination / (f"{scale}-{seed}" if args.scale else f"I{i+1:03}")
            if folder.exists():
                raise FileExistsError(f"Choose a fresh output location: {folder}")
            args_for_generator = (random.Random(seed), size, module) if pid=="P0364" else (random.Random(seed), size)
            data, witness, audit = generate(*args_for_generator)
            if args.frequent_services:
                import metro_boarding
                metro_boarding.demand_day(data,random.Random(seed),args.frequent_services,args.demand_samples)
                witness=dict(reference_timetable=[list(range(2,2*args.frequent_services+1,2)) for _ in data['lines']])
                audit=dict(shared_operating_day=True,generated_samples=args.demand_samples)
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
            elif data.get('boarding_grid')=='two_line_frequent_service_v1':
                result=module.solve(data,_case_seconds_left())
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
            if data.get("boarding_grid") == "two_line_frequent_service_v1":
                result = _enhance_metro_generated(data, result, folder, started, args.time_limit)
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
# solver_code/complete_transit_check.py: complete in-file implementation
# ========================================================================
def _define_solver_code_complete_transit_check():
    global Fraction, __doc__, check_solution, exact_ceil_product, exact_floor_product, heapq, math, validate_data
    __doc__ = """Independent complete-event replay of candidate passenger decisions and timetable."""
    import math,heapq
    from fractions import Fraction

    def exact_ceil_product(n,ratio):
        q=Fraction(str(ratio))*int(n)
        return -(-q.numerator//q.denominator)
    def exact_floor_product(n,ratio):
        q=Fraction(str(ratio))*int(n)
        return q.numerator//q.denominator

    def validate_data(d):
        def integer(v):return isinstance(v,(int,float)) and math.isfinite(v) and v==int(v)
        lines=d['lines'];T=d['intervals']
        if not integer(T) or T<1:raise ValueError('Positive integer horizon required')
        if not all(math.isfinite(float(d[k])) and float(d[k])>=0 for k in ['tau','epsilon','mu']) or d['tau']<=0:raise ValueError('Invalid objective/time parameters')
        if not d['scenarios'] or abs(sum(s['probability'] for s in d['scenarios'])-1)>1e-10:raise ValueError('Scenario probabilities must sum to one')
        for l,line in enumerate(lines):
            n=len(line['offset'])
            if n!=len(line['dwell']) or n<1:raise ValueError('Invalid visits')
            if not all(math.isfinite(float(v)) for v in line['offset']+line['dwell']):raise ValueError('Nonfinite visit times')
            if any(v<0 for v in line['dwell']) or any(line['offset'][i]-line['dwell'][i]<line['offset'][i-1] for i in range(1,n)):raise ValueError('Visits must preserve train event chronology')
            if not all(integer(line[k]) for k in ['capacity','min_services','max_services','min_headway','max_headway']):raise ValueError('Integer timetable/capacity data required')
            if not 0<line['min_services']<=line['max_services'] or not 0<line['min_headway']<=line['max_headway'] or line['capacity']<0:raise ValueError('Invalid timetable bounds')
            if not math.isfinite(float(line['service_cost'])) or line['service_cost']<0:raise ValueError('Invalid service cost')
            for s in d['scenarios']:
                if not math.isfinite(s['probability']) or s['probability']<0:raise ValueError('Invalid scenario probability')
                if len(s['arrivals'][l])!=n or len(s['alighting'][l])!=n:raise ValueError('Missing visit demand')
                for series in s['arrivals'][l]:
                    if len(series)!=T or any(not integer(p) or p<0 for p in series):raise ValueError('Invalid arrival counts')
                if any(not math.isfinite(a) or not 0<=a<=1 for a in s['alighting'][l]):raise ValueError('Invalid alighting ratio')
                if s['alighting'][l][-1]!=1 or any(s['arrivals'][l][-1]):raise ValueError('Terminal alighting/arrivals violate model data domain')
        fractions={}
        for tr in d['transfers']:
            l,i,j,h=tr['from_line'],tr['from_station'],tr['to_line'],tr['to_station']
            if not (0<=l<len(lines) and 0<=j<len(lines) and 0<=i<len(lines[l]['offset']) and 0<=h<len(lines[j]['offset'])):raise ValueError('Invalid transfer endpoints')
            if not math.isfinite(tr['ratio']) or not 0<=tr['ratio']<=1 or not math.isfinite(tr['walk']) or tr['walk']<0:raise ValueError('Invalid transfer ratio/walk')
            fractions[l,i]=fractions.get((l,i),Fraction(0))+Fraction(str(tr['ratio']))
        if any(r>1 for r in fractions.values()):raise ValueError('Outgoing transfer fractions exceed one')

    def check_solution(d,r,tol=1e-5):
        issues=[];event_checks=0;scenario_reports=[]
        def require(ok,label):
            if not ok:raise ValueError(label)
        def equal(actual,expected,label):
            require(isinstance(actual,(int,float)) and math.isfinite(actual) and abs(actual-expected)<=tol,label)
        def count(value,label):
            require(isinstance(value,(int,float)) and math.isfinite(value) and value>=0 and value==int(value),label)
            return int(value)
        try:
            validate_data(d);plans=r['departure_indices'];lines=d['lines'];T=d['intervals'];require(len(plans)==len(lines),'all line timetables')
            for l,(line,plan) in enumerate(zip(lines,plans)):
                require(line['min_services']<=len(plan)<=line['max_services'],'service count bounds')
                for t in plan:require(count(t,'integer departure domain')>=1 and t<=T,'departure horizon')
                gaps=[plan[0]]+[b-a for a,b in zip(plan,plan[1:])]
                require(all(line['min_headway']<=g<=line['max_headway'] for g in gaps),'first departure/interdeparture headway')
            supplied=r['scenarios'];require(len(supplied)==len(d['scenarios']),'all demand scenarios')
            expected_wait=0.
            for s,rec in zip(d['scenarios'],supplied):
                require(rec['scenario']==s['id'],'scenario identity');equal(rec['probability'],s['probability'],'scenario probability')
                records={};expected_keys=set();events=[];serial=0
                for row in rec['events']:
                    key=(row['event'],row['line'],row['train'],row['station']);require(key not in records,'duplicate passenger decision');records[key]=row
                q=[[0]*len(line['offset']) for line in lines];on={};external=exited=in_transit=boardings=peak=0;waiting=0.;final_sample=0
                def push(t,priority,kind,args):
                    nonlocal serial
                    serial+=1;heapq.heappush(events,(t,priority,serial,kind,args))
                for l,line in enumerate(lines):
                    for i,off in enumerate(line['offset']):
                        for tt,p in enumerate(s['arrivals'][l][i],1):
                            if p:push(tt+off,1,'external',(l,i,p))
                            push(tt+off,4,'sample',(l,i,tt))
                    for k,t in enumerate(plans[l]):
                        on[l,k]=0
                        for i,off in enumerate(line['offset']):
                            push(t+off-line['dwell'][i],0,'alight',(l,k,i));push(t+off,3,'board',(l,k,i))
                            expected_keys.update([('alight',l,k,i),('board',l,k,i)])
                require(set(records)==expected_keys,'complete active passenger variables, no inactive extras')
                while events:
                    t,_,_,kind,args=heapq.heappop(events);event_checks+=1
                    if kind=='external':
                        l,i,n=args;q[l][i]+=n;external+=n
                    elif kind=='transfer':
                        l,i,n=args;q[l][i]+=n;in_transit-=n
                    elif kind in ['alight','board']:
                        l,k,i=args;row=records[kind,l,k,i];equal(row['time'],t,'event time and transfer convention');cap=lines[l]['capacity']
                        if kind=='alight':
                            equal(row['before'],on[l,k],'prealighting load');al=count(row['alight'],'integer alighting')
                            require(al==exact_ceil_product(on[l,k],s['alighting'][l][i]) and al<=on[l,k],'exact rounded alighting equation')
                            on[l,k]-=al;transfers=0
                            for tr in d['transfers']:
                                if tr['from_line']==l and tr['from_station']==i:
                                    n=exact_floor_product(al,tr['ratio']);transfers+=n;in_transit+=n
                                    push(t+tr['walk'],2,'transfer',(tr['to_line'],tr['to_station'],n))
                            equal(row['transfer'],transfers,'exact rounded transfer equations');exited+=al-transfers;equal(row['after'],on[l,k],'postalighting load')
                        else:
                            equal(row['queue_before'],q[l][i],'preboarding queue');b=count(row['board'],'integer boarding')
                            require(b<=q[l][i] and b<=cap-on[l,k],'available passengers and train capacity')
                            q[l][i]-=b;on[l,k]+=b;boardings+=b;peak=max(peak,on[l,k])
                            equal(row['queue_after'],q[l][i],'queue update');equal(row['onboard'],on[l,k],'onboard load update')
                        require(0<=on[l,k]<=cap,'load capacity domain')
                    else:
                        l,i,tt=args
                        if tt<T:waiting+=d['tau']*q[l][i]
                        else:final_sample+=q[l][i]
                    require(all(v>=0 for qs in q for v in qs) and in_transit>=0,'queue and transfer domains')
                    require(external==exited+sum(map(sum,q))+sum(on.values())+in_transit,'conservation at every event')
                eventual=sum(map(sum,q));late=eventual-final_sample;require(late>=0,'late-transfer boundary completion');require(sum(on.values())==0 and in_transit==0,'all terminal alighting and transfer arrivals processed')
                pwt=.5*d['tau']*external+waiting+d['epsilon']*(final_sample+late)
                for key,value in [('external_passengers',external),('exited_passengers',exited),('remaining_waiting',eventual),('late_transfer_waiting',late),('onboard_at_end',0),('boardings_including_transfers',boardings),('penalized_waiting_minutes',pwt),('peak_train_load',peak)]:equal(rec[key],value,key)
                require(rec['final_queues']==q,'every final queue value');expected_wait+=s['probability']*pwt
                scenario_reports.append({'scenario':s['id'],'passed':True,'passenger_decisions':len(records),'external_passengers':external})
            cost=sum(len(plan)*line['service_cost'] for plan,line in zip(plans,lines));obj=cost+d['mu']*expected_wait
            equal(r['service_cost'],cost,'service objective');equal(r['expected_penalized_waiting_minutes'],expected_wait,'expected waiting objective');equal(r['objective_value'],obj,'total objective')
            return {'passed':True,'all_tex_groups_checked':True,'event_checks':event_checks,'scenarios':scenario_reports,'objective_recomputed':obj,'integer_rounding':'exact rational arithmetic from decimal input fractions','tolerance':tol}
        except (KeyError,ValueError,TypeError,IndexError,OverflowError) as exc:
            return {'passed':False,'all_tex_groups_checked':False,'event_checks':event_checks,'issues':[str(exc)]}


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global _active_deadline, _check_deadline, _solve_core, _wallclock, argparse, check_solution, copy, evaluate, exact_ceil_product, exact_floor_product
    global heapq, json, math, np, pathlib, solve, time, validate_data
    from complete_transit_check import validate_data, check_solution, exact_ceil_product, exact_floor_product
    import time as _wallclock
    _active_deadline = float("inf")
    def _check_deadline():
        if _wallclock.monotonic() >= _active_deadline:
            raise TimeoutError("Instance solve budget exhausted")

    import argparse, json, pathlib, math, heapq, time, copy
    import numpy as np

    def evaluate(d, plans, keep=False):
        _check_deadline()
        tau = d['tau']
        lines = d['lines']
        T = d['intervals']
        all_results = []
        objective = 0.0
        valid = True
        for scenario in d['scenarios']:
            _check_deadline()
            q = [np.zeros(len(l['offset']), dtype=np.int64) for l in lines]
            on = {}
            events = []
            serial = 0
            waitcost = 0.0
            exit_count = 0
            in_transfer = 0
            external = 0
            trace = []
            issues = []
            board_total = 0
            final_wait = 0
            peak = 0

            def push(t, priority, kind, payload):
                _check_deadline()
                nonlocal serial
                serial += 1
                heapq.heappush(events, (t, priority, serial, kind, payload))
            cutoff = [[max(plans[l], default=0)] * len(line['offset']) for l, line in enumerate(lines)]
            for transfer in d['transfers']:
                src, dst = transfer['from_line'], transfer['to_line']
                i, j = transfer['from_station'], transfer['to_station']
                if plans[src]:
                    arrival = max(plans[src]) + lines[src]['offset'][i] - lines[src]['dwell'][i] + transfer['walk']
                    cutoff[dst][j] = max(cutoff[dst][j], arrival - lines[dst]['offset'][j])
            tails = []
            for l, line in enumerate(lines):
                _check_deadline()
                for i, offset in enumerate(line['offset']):
                    _check_deadline()
                    row = scenario['arrivals'][l][i]
                    stop = min(T, max(0, cutoff[l][i])) if T >= 100 else T
                    if stop < T:
                        # After the last boarding/transfer only exogenous arrivals can change this queue.
                        suffix = np.asarray(row[stop:], dtype=np.int64)
                        extra = int(suffix.sum())
                        weighted = int(suffix @ np.arange(len(suffix) - 1, -1, -1, dtype=np.int64))
                        tails.append((l, i, stop, extra, weighted))
                    for tt, p in enumerate(row[:stop], 1):
                        _check_deadline()
                        if p:
                            push(tt + offset, 1, 'external', (l, i, p))
                        push(tt + offset, 4, 'sample', (l, i, tt))
                for k, t in enumerate(plans[l]):
                    _check_deadline()
                    on[l, k] = 0
                    for i, off in enumerate(line['offset']):
                        _check_deadline()
                        push(t + off - line['dwell'][i], 0, 'alight', (l, k, i, t))
                        push(t + off, 3, 'board', (l, k, i, t))
            for k, tr in enumerate(d['transfers']):
                _check_deadline()
                pass
            while events:
                _check_deadline()
                t, _, _, kind, args = heapq.heappop(events)
                if kind == 'external':
                    l, i, p = args
                    q[l][i] += p
                    external += p
                elif kind == 'transfer':
                    l, i, p = args
                    q[l][i] += p
                    in_transfer -= p
                elif kind == 'alight':
                    l, k, i, departure = args
                    line = lines[l]
                    before = on[l, k]
                    al = min(before, exact_ceil_product(before, scenario['alighting'][l][i]))
                    on[l, k] -= al
                    trcount = 0
                    for tr in d['transfers']:
                        _check_deadline()
                        if tr['from_line'] == l and tr['from_station'] == i:
                            n = exact_floor_product(al, tr['ratio'])
                            trcount += n
                            in_transfer += n
                            push(t + tr['walk'], 2, 'transfer', (tr['to_line'], tr['to_station'], n))
                    exit_count += al - trcount
                    if keep:
                        trace.append({'event': 'alight', 'time': t, 'line': l, 'train': k, 'station': i, 'before': before, 'alight': al, 'transfer': trcount, 'after': on[l, k]})
                elif kind == 'board':
                    l, k, i, departure = args
                    line = lines[l]
                    cap = line['capacity']
                    before = int(q[l][i])
                    b = min(before, cap - on[l, k])
                    q[l][i] -= b
                    on[l, k] += b
                    board_total += b
                    peak = max(peak, on[l, k])
                    if not 0 <= on[l, k] <= cap:
                        issues.append('capacity')
                    if keep:
                        trace.append({'event': 'board', 'time': t, 'line': l, 'train': k, 'station': i, 'queue_before': before, 'board': b, 'queue_after': int(q[l][i]), 'onboard': on[l, k]})
                elif kind == 'sample':
                    l, i, tt = args
                    if tt < T:
                        waitcost += tau * int(q[l][i])
                    else:
                        final_wait += int(q[l][i])
                if external != exit_count + sum((int(a.sum()) for a in q)) + sum(on.values()) + in_transfer:
                    issues.append('passenger conservation')
            for l, i, stop, extra, weighted in tails:
                waitcost += tau * (int(q[l][i]) * (T - stop - 1) + weighted)
                q[l][i] += extra
                external += extra
                final_wait += int(q[l][i])
            eventual_wait = sum((int(a.sum()) for a in q))
            late = max(0, eventual_wait - final_wait)
            PWT = 0.5 * tau * external + waitcost + d['epsilon'] * (final_wait + late)
            for l, plan in enumerate(plans):
                _check_deadline()
                line = lines[l]
                gaps = [plan[0]] + [b - a for a, b in zip(plan, plan[1:])]
                if not line['min_services'] <= len(plan) <= line['max_services'] or plan[-1] > T or any((h < line['min_headway'] or h > line['max_headway'] for h in gaps)):
                    issues.append('schedule bounds/headway')
            rec = {'scenario': scenario['id'], 'probability': scenario['probability'], 'external_passengers': external, 'exited_passengers': exit_count, 'remaining_waiting': eventual_wait, 'late_transfer_waiting': late, 'onboard_at_end': sum(on.values()), 'boardings_including_transfers': board_total, 'penalized_waiting_minutes': PWT, 'peak_train_load': peak, 'passed': not issues, 'issues': sorted(set(issues))}
            if keep:
                rec['events'] = trace
                rec['final_queues'] = [a.tolist() for a in q]
            all_results.append(rec)
            objective += scenario['probability'] * PWT
            valid = valid and (not issues)
        service_cost = sum((len(p) * l['service_cost'] for p, l in zip(plans, lines)))
        return (service_cost + d['mu'] * objective, {'service_cost': service_cost, 'expected_penalized_waiting_minutes': objective, 'scenarios': all_results, 'validation': {'passed': valid, 'all_scenarios_checked': len(all_results), 'conservation_at_every_event': True}})

    def solve(d, time_limit=3600):
        _check_deadline()
        limit = time_limit
        started = time.time()
        lines = d['lines']
        T = d['intervals']
        calls = 0

        def uniform(l, n):
            _check_deadline()
            gap = min(l['max_headway'], max(l['min_headway'], T // n))
            return [gap * (k + 1) for k in range(n)]
        plans = [uniform(l, l['max_services']) for l in lines]
        best, _ = evaluate(d, plans)
        calls += 1
        for l, line in enumerate(lines):
            _check_deadline()
            for n in range(line['min_services'], line['max_services'] + 1):
                _check_deadline()
                candidate = copy.deepcopy(plans)
                candidate[l] = uniform(line, n)
                if candidate[l][-1] > T:
                    continue
                value, _ = evaluate(d, candidate)
                calls += 1
                if value < best:
                    best = value
                    plans = candidate
                if time.time() - started > limit * 0.7:
                    break
        for step in [4, 2, 1]:
            _check_deadline()
            for l, line in enumerate(lines):
                _check_deadline()
                for k in range(len(plans[l])):
                    _check_deadline()
                    for shift in [-step, step]:
                        _check_deadline()
                        candidate = copy.deepcopy(plans)
                        candidate[l][k] += shift
                        p = candidate[l]
                        gaps = [p[0]] + [b - a for a, b in zip(p, p[1:])]
                        if p[-1] > T or any((h < line['min_headway'] or h > line['max_headway'] for h in gaps)):
                            continue
                        value, _ = evaluate(d, candidate)
                        calls += 1
                        if value < best:
                            best = value
                            plans = candidate
                    if time.time() - started > limit:
                        break
                if time.time() - started > limit:
                    break
            if time.time() - started > limit:
                break
        value, details = evaluate(d, plans, True)
        return dict(details, status='feasible_heuristic', objective_value=value, best_bound=None, mip_gap=None, method='capacity/transfer event simulation with deterministic count and timetable search', departure_indices=plans, departure_minutes=[[t * d['tau'] for t in p] for p in plans], candidate_plans_evaluated=calls, runtime_seconds=time.time() - started)

    _solve_core = solve
    def solve(data, time_limit=3600):
        """Run this instance with a real, per-instance wall-clock deadline."""
        global _active_deadline
        started = _wallclock.monotonic()
        validate_data(data)
        time_limit=min(time_limit,_case_seconds_left())
        if data.get('boarding_grid')=='two_line_frequent_service_v1':
            import metro_boarding
            result=metro_boarding.solve(data,started+time_limit)
            result['configured_time_limit_seconds']=time_limit
            result['runtime_seconds']=_wallclock.monotonic()-started
            return result
        _active_deadline = started + float(time_limit)
        try:
            answer = _solve_core(data, time_limit=time_limit)
        except TimeoutError:
            answer = {"status": "time_limit_without_completed_certificate",
                      "objective": None, "reported_optimal": False,
                      "validation": {"passed": False, "reason": "No complete certificate returned"}}
        finally:
            _active_deadline = float("inf")
        answer["configured_time_limit_seconds"] = time_limit
        answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
        if answer.get('objective_value') is not None:
            full=check_solution(data,answer)
            answer['validation']['independent_full_replay']=full
            answer['validation']['passed']=answer['validation']['passed'] and full['passed']
            if not answer['validation']['passed']:raise ValueError('Full passenger/timetable constraint replay failed: '+str(full))
        return answer



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/large_44_physical_stations.json': (
        'c-rlqTaP8lQODnr_ztap0%;gkX4Z8djUSA$(Hd6bva(udXU<F?Z%_BoecHRT)=D<QU?gJ;5SAq@EFKVVmRTf_>_vP7`#XSV*M9O>AgZrbr=q*_T&gOo>Sx4G'
        '|1;~<B_lI3{*jT9U;EA9*xTDbIbA$o9M6sp7RN8om-}z*eXT5(il_6lC#Q>-%f-pDl<t4>(YJo}{r`CVgCGCuAHMPFfB)U5KmEb4KmL|^{oVii^e6xG`tQGO'
        'FaP@W$A9zdkH7u;hd=qnPrmc%4}SRiNB{i#JAd{1yB~e>k3at8Z-4ZEU;m5!M_0E$o-f}!Iequw<?M9!V!oW8p4~pXtd_#^v43<pKYleke!lm``SSE+?+-42'
        'b$u7PaCx$nmp@t@&(99NAiuD;RcFgt`S!INOL2MafvFeX-01o@2fuez-t6{nm)D%mj?bRWPj4^#e0iCvUv*V^P<})C@VBeAd*wGR&SuAlvy-nZ=KGIUD*x>8'
        '<oNk>`G2WAyZZQd=8F#wXUC0ezqGizuu&tAcxQIBczQ?mXXcAni)XW=bFF56dRNVv{+nwVsqgp)(qf1D@7|g%UY*a5wHK6M-SL8#_nV*IS*29`@%ho>u=$WL'
        'EM6?6t>qP-Kap2|-nig*XY#Z67sr3zyya)5Wu+rEfAjgp?D&Jj^QW`-&zn#D-1+hG>{#yjM4IgR9n~L{JwUE`I#WeATf8+>TUuoP?4*?VezoGu_xE5K_D|>U'
        'ODD}AxNdboHeX@?R9;`2<Y2jYF+X@mM(TWid^=L4t(#-Pu6%@hbbmc~1>Ym;r|->=jxL2UTRtF%=yCF>zY_B}dKA+8bX-!C;Vt;^(dwjSdz`f1JYR}tQ<UqQ'
        '=U<Tub(;CYg??A(3z^b%6<KPr+3{y}^(oJJR}@^Stjo92?;sOZshP{EQGNWMF21t3Yu3DfzFlW-zWk26Cg)euGV^<8o-fH8o*k;~eb1zH$2|9zJnVW>(OzbG'
        'es*~NT$hxz)n{k&CfYo-oE^@U7yOgOO(SVj^m3*c0w?b;N<-kXF*cdLjPsno?rOeW%wFIr&R!FrDSc+I`ZOg1jN@i?W1gz9x$2mHIa{1I=BTf&D3xcYCoe8|'
        'VPmeluDss_UcKsJ1Nh=gt{-WYs?`S;_gr)RxOL{7n+AGscJ%IzF1s8uu6pf<k9ON~Ch=;zd#0}S8qPS6mb>q1_cT;ZDSdbgZu<6B*>xN4U;OqCH^xQX;mPUZ'
        'gOiKN<aBxPR#a=&`X%$@rw4D9^)_0$VsR`t|7z*#5azf%Jox!vUcIkb^@Y?fKU=-o%lYhGdEEKw<?EC^L#>rJDSK$N`mv|8g?x$Jd-3GXuYPfR$=Sh6Y32*-'
        '_4hA6yz;OYv-h>jR$i&R+2MTl^u5`ugToSB_2>G1Zm$q<)iBj2ym;*=vzN0ci{-0>C*|YLE>(<))5?V>QgPXho}8R5FW&0%w=WL<@Qa_h=<3mGn>?Mr5L@)%'
        '?8*FicDgvJX{M^<Y4LPrK&|@NzIbw4njm{`iWK%fCsNq^t?Z2``kg}l^V|DPjd}Uti%%{8SH0lUttVHUEf>d^AM|3jJYBqh(a5FuYyX%3_Kjcu%fG(<<~Kk2'
        '-e3RXr~kQk^%>R64$A)U_{rH<_x<l}{qAk`d*6)A+Ap+Qu3o9$ZgzUQC<l$mRC?>_$+N}Lg>LxF;>F3++0ov6i{;^7`OCAt*>dk@(Co$0p4@XUi}qJW{k4^{'
        'f7w0s{{P;5@%(Uk@a&{iFpK4lg8A9Mm$G_X8*j(6Bk7RkrAPB;OEEkT7v;yy&dy|<%Z(3y_R&SJtNyBT|C<Xh`|Hm>mW!juQL@rSXGhOPYRkhHcfIn<lb7d5'
        'm$E!td?2s-eW^|=&wM^Vz8V?wO8<0Gd1vkae*L4%PI=b_(aO!AoSvMWoqV;N+D}j3nY|+fP8#LSi*L!b%PxoM$;$NyKmYp0Pm+pmIKP?|?)t^|E*mVh*G*Rb'
        'bJ=eD%h`G5e*0COYU9h-zaZw75npN1!&hgECv~%@Le2M2o;^F8FY8uJbqH6dR8yT4O;!OlvTv(3u3F=&woP1}J>zOkQmsj<HEFdbt=44KnygxrS8MWWO;N2W'
        'sx>BZHB_rJ^)`uWs8;7{b*@$y*XrV0T~ez{YISL?F0IvNwYscUm)Gj@w2BH-L)AJPnHs9qnOdF6Ydzw|)VrlrmvpM$*=mp8(ckt_yZ4{+->tN*(p9dlq=s!&'
        'HS6v%<?goMq$X9(wo)}#esXPImQ$K)a<!yo>w~{G`l_H>Q&TiGJyTONH7!$9GBq7jQ!#0E#Aj8hW!0LzT2s?5HRV#%EvBYhOij0#8o4qx-C}I5&erN&t*$oX'
        'nA((MYIBZB;u<PyTDDe~*6OlaT~@2hYjt_8uBg=&MNQ6e4b|#Qt<DtvX<4-Oz`kW*TDJV>%U34w70Xgh+^VCfO14j$-lLjBNNTd$<+tS(Yrpi()W79|KwMbl'
        'Hoj{@*y5dBddEvu^!g6o%4lyD-T7Ae9WRyj_)gUZskc<xqx>ogy8c!b`gHwPvG!IbZ{e+MaaUWJUB1<t609~!y{+ON-^!Ug-m2P&UT;-VVTxbw_GMRma{CqU'
        'z^bq2%9pgV@K9TWc>DfnmZ9SqJSd!WjMFV~wkFQk#KoG}MC%ur^$YC!1#bO<cn1Z^m<!@g3S1xswv&RMKCY*}p6;L^+d)CzPeHMRf}UP|7p=a5uv<||t&IJL'
        'XR-C?%5|sXb*KAmOPuZ)cWsVg4o@4qvE#eLN8hF=KxD(gY0EeZj7YaboO`0h-4KD{nEAu8$g?&G+Agg6;S{8SaNJJlsEyVyFgqx)lPcIni>)uHo%kMtbpq^y'
        '^G}iDXB``A$;2>3W?~ph4j!co0LtDDWw)KI?hTmvWH95Mo6BP=NQS#`-On2HCM>@jKR`dscqiPs=*Q(33cH4G_d>6szhLk#=s2P3;3?62Le)nesvZ-nzHI@a'
        '>f;SnPo^EJo)0E6JrBgWN2of)8lntt2NSA(<9sDY^r*3$7#_MKq3?D6Z5;{QIu?o^9221y6oKP><aiu?*Ys0hDd?fq1JFA8z`5zzxTgcJg<%lj8usSW4Q&kG'
        'DW+%Qdzg|hpzm$|V0PP0x&LMZ!+rZphSpv~*9TK)lGt0*!tkNMFw7XH42Bs`ZZ|y`W(+fi8N-ZW#xP?r%ow~GGo~klVY1;e*{S7u8=K`lbW6N%OFgB(jw;3+'
        'JZyavIuoCIG&A-g7<><&Y>F^2DcM41lA-Sm?rZPksMA3On;y#svW<0G1;O^@;bi1X2U9Sd+=1O_sZO?Ak3F*&nY*yU!2x6V_dqoXDY{9~9UxyOMfZfxoSK%)'
        'p(iKJ#8Y%n>)iR_r0DKOOOc{G5F$^CZZM9M5QsQE0}Sz=I`IycXODVWjRUtvQ^3hrA)JOis)At2dn+oZr(>xN)EsIK2DgV<6CWt1Cqvc4qv|G*rN)?oAQ>@7'
        'Bf;+5ru)NLR`2F(2fX0T3OF<y%!)B9;@AIUQ$0z*a9i}}7U(<aQ|L*U#&ifZM_sqk<A#<dtfOu*t&^xn?Mn*ecxz6xCeu22a}3qt^y)A%k_L~-i9xKuurpJ0'
        '<`-vdh14I%p2>e`m@~Y{Bo5O8j|FpjH5d%WvqN|UIAlwa_G8!4kT7d#So&ZvICN&b8g0`zMv`FgbeT3748}769w!rp$%4Vt!J+ZXh&5v{7^aG)4F*pLvqsCB'
        'GfW<44hDmXrUrwj!CWntI~Yrx{<<TafJq}fpz+U|I2a6u8H2$vWtcG-CQSc@DZ`AXJ^o?FU@#bF3<krbr^}>6XFjwa7$y#e*}`<OkHBCuaDk_Q8Cl>dc@DtS'
        'vILPQ7!30Rhk>!b!L4GLF&GR6gTY`h7z_r3Va8s}nCLZdn|SQ|=+Z55wkFQE#KoG}L^~)jJ1DRetXW|CDTu~g&`lGz(jD9m3gR{j5(?UH<PC(~jmp`<s9bkW'
        'TX)XPw#3`o2vghpjtvbSG=_Z#s#(DOW?2cHEqB3=yWs;E_X9D^<2HC&H`aczG_{+)zKbrEu3wPtpdhDU&4LXYc>~#Yqm+80{t)}ViGG6lOR5Ek_ymbKjsS>x'
        'n==>0yi0x)_frrGLmm#xo>suYn3#GR2vg4>)zI#(XtxQDcIVJ;FtisM-k{;+5(eYe=*}%L_UQFu%u&LIfbU)QjiKQo_vHac4us;Jb0dly=|>BNPIE&KBZt<3'
        '!JFfqligrwHW&<z50|#5JGM-AP4oM96YLu21H;+G@Ywt7#J11l)EX^^9UG^G!+^m(Vvd~#w}KgIEZukM699*e*?}_b)Dz%g;i-*xm?4L=fx$b&Fk>*x9H!0Q'
        '|Bjgw+qb|l_u(>oJXJ7Tm?#(wGX}%Vz*AwOtZ9L##1zKXe~D9P-@%y1KTI7A#<LL~Go~lP{KkygQ9SHKVT0XaIljDE`NT1K#MUU_4ETX=mY({?W|DJ}><J9M'
        '!5m!$9wl|1TF&bs9DNl{$`*GR_#sk&A!nEhHla0#x{vqh_-?XwlZ$(gm4Dm=;7MWVH+YbAdFUrgkC9&YL?{M)AdU;Q0Nx*_8z_{H+X{P3J1NKlDd^^Fdt&v&'
        '<?K*&(tbek!QoMGf~CQ@47#KIQx6X3u$-Z+22cHr=rDRVZiNXI1ncbzKPH{SwP2*+a4<3ElW7Ss9ugRRFbsd{iI6z(nFFW$^l(im{lR2?RiWt&*emP^3?4pP'
        'CM_Iz9n450q`yte1q=qa$23S&9(I~-B7sTUJ!XtO4ek|tGvies=e8J0fWdesrs~<CeZfQaw1J6`glU1n;343(`D$;>7>wrt46_D<!7zK6Cm3c6hN*#rz%XN&'
        'DH!Gp27|$qVXiQ5m@^m*h6!)SjOj^W@N}3adDF?j0;Ye0$BFR-!0f?b@EsUt3<krzVcy_LTe`>x<_<H3$--R0U@*)W42CJgq`^dQ(qE^;)M+2|0ZbSS25-lV'
        'i9-kXi5a<IFc^#{4rT@hvriQaZVkhX!C){L3<iV2U@#aAGrnQQx1dUr-@b=0vwLXTI0+o5JI2|XINuT%4`36mUtk_Aun!iv^$X$$3zGE<()A0nehTvS3$j28'
        '(l!bb3WDtG8}!p+`vM!SUtl^Zu>BOY@-6E(@+Pv~g<@+(p*%bTJv@s&JT;p23m%-ai#74KW=FOq-nH443>-rnz*}MO1#DUlJZ6VL*91OmnZOrq@b?V}eK!n0'
        'hSF_Y5Vuj_DA;+|j)&_5*o9M|6SqOQ1$jUIzn*w=D@5A1K%_fo)_pT+m@gRI2NNg#1~?=<bWgz8ng1@9_IKec=*GR!O@RruAfjLxeckrsO6$fW(M>@zm^a;p'
        'TzXPl(dgEcLtjHCaXlE^A@*k8q#pr?jHl)q7+X+(*P8&Qjx%sjxNUhCJ!3p8JEo3ZQ_ZP`Geb2w2?7kh!JLr=Rxu+5s@^Ac4~_bVjuY^xaOnLFS4X>e?D}Nt'
        'OceWxO#9$~@no4XngTo|=F7%)Fw7mMIuxc#&_>un958E`G#HGhVOwTQPk{N239~UeEK8Vh&&>;p!0^;q&Pe<2#M20jI(tC?T4(6--K?rl8^a*LHB6E)a1dOR'
        '^xnaz^Ns>BrH7M9dDJPer$s(``nXWKb|~kB1$%1Va1OZZDYt(s8fFyv$EJ3M)z~vHLnXj#Vb07NDM=)>k~6NtJ)=6<V|s^k08idYL9j<-kEx)i)2CWFfx4&T'
        'q}`+nx;ZO*zz1Is=bY>D<s{G8RKz*l;LS0d96U)MMan{VD9hLbKFc?hf&m|OJ*Km-dpf_Vo31@(r<jMcp^bteA9X#ZldXeTUni+LToMcyf0&CCSwN6F+`d2V'
        'KGL9dOVIi-m?@`uk0xk+TE4G|hoq+?3P~qMy$ucxXC_7++#@FG8d$~n95{ozO`iZs*t)U_Nx4P}woo&!O*{qLU=pm6ac$(p6k>$=58eWE;x$;sj1<lR3(0Z7'
        'Ibv){n=<BHF;2K1lRn|ZYjB$wdmg+Mh8cswcoHTbV&Jgc!1Pb>L@;Z9FgGw53^N9UVcsxrFqSR-6($c8WxT^=!C)}V7!1?H(hkvbC3=<vH-?Of)&}>96QZN>'
        '4B%-1gJH&Cm?unkqD%nGn0?AH)Alg?fZ3M}vxZ57VfHX%m@&*43^N`AGlnU{jA6zwW0*0_7-kHH8G~WQV3;|~nP_S7bTR#JT%H=3D$&+3UocD*JS=9sdj8!*'
        'n3e{E@l4>E!14mqU%}`Tm=+ie4iPu_Y-`LIJZ;R#15eo#LHmI5gn?m(VDJu@3K-lah8cswU@#aA27|$1Fc@a+#f*tI;=IR@@X+?{t-Eh6UlSK=ViT=jVAe0N'
        '>le5k6vPy)S>XC9u#+lqq4xD;{epA{1z9Hr`EUzbX^#yAwL$-AMF(v#<~EqL9-Il+oov^g%tPDs&JlndwhnF)L&L$i9Rj5BZPWIF(0DUu0ySWkYC<iD0_ms0'
        '_Vr-BTuCPdX&?pNd~Ht-Iy(~jJajreb-Ikv4IT&mX6F$(Zg2-c_uHcX`Hn56q6hcF4ho8a;T+s+H}0sLj>-QpEr(SAIw@yOIA{_}`aCdr3p|=5tB@>s%ua-{'
        '9Vx|;Im12zXXr=laKuwsPBZYh^bJQ~!TiABq3}lza|TZX!^}w%5VB{0eP-Y>_1CF;DyDWgI?NO10tSy3!;HZ&(+M(LEPL>jE%gMZ$(r~U80HSshH1mx!Bc0('
        'j8yQHndI1_okO=|iLRV>bm!3V*!DgLvSokb1)*mc2+jXMOgH`jFnDK}4BFsPU{Y{}opHMrd)rX3^8&a-XdgbU?A#nm*T<1_q2|0M3HHeM?qJ7)CxwGy-0WHd'
        'cgb)$DtZ^Dem7S6a8AS-PQjSYpB_^|D1E)BgP>bEfVmh<K`7@>hjO}fE53sv9wwa!w$*?nAK)or4vz-o_!t9G&n8LKO{fcOERId+r0d}n!0kIA`(r9dL#5C?'
        'ok1PKYCETML9%-#bzqK=RxvFP9<!5SYOC@2AfkPVC7)#I_(aYhpLk&Ua9nKz_KF#z%=d^ghi8JpTd-mBqJc+=$(uIrylLcBBahjb@!0aHO*^kz*R316Hc2PW'
        'Q^{`z1`h~xvKAPOpMXsX;7PAwko^KYWXyPm`C-q2!8^h*V=x%z4wDCCdD36;L`;+^GTyN_z+mvY%y>0g=pjr?gTXLsFc=I|2g77xx?nIkMBL!BtQmvBFi|XT'
        'FnGY2=zQ=x7$y%>2ZO<PV3;u&W(rfqGT-q&O)PP6pZ#y_IPDm-FL_!_oi%kZ7-kGJ2E%M&x>){Tm?r(Ve<lh>KZHC#lFJ!;6$~?`rNA(AnD%s-IGBt>FnKVZ'
        'Dwr$G6byzL>&$rF3|wUF0)t`tU@#a@7#L;<a|DCIUEr<xX)w$f3=RpSX~1AG7z_rF&hiI?!7yVm7z_r3!C){L3<iTenDH&R`SX@7@6V1F&kvW2<LCQtRB3aK'
        'LD%meJ&uZ~C`@jm%w>^tY1*hS^0<iN$k{9_a+5TFpC!4oMUuw0C^EZJZ=xi&&Lk#FBB{;NMtv3+HYp#H%D+kD_eLsGYojQSGnYn<-#Zr<Nfza4Vr?Ghjrt@q'
        'QJmS>+SEp|bF1~KyjmvDPot!~eWN~0TrTaB$XiA>kK)z(JkO#yk=D!O)a6CKT3_TYF_CpiWYfeozRy}0CpM1D4@l*TY_(pVou_#&vXSSf*=qaS#3WhaL<&)A'
        'QfJ~ueH>@GleaK&Wa8%U)6B^IW07;BG_RBIla^2O%*Cm3tG|w;RNgH~ok-VZ(nVJ46T8wO%;S{~*yv93CYiiT5+~9ak!g09EH6xKW9fE@YgS7ailsM;yi8M8'
        'a_cC|6X{aMWb#o;UyO3;hazifw4~9OOd(ayNQ=psDH?5QTog%zNpmD=R+vUtmRGVyWF;+KzG9=RCDN6wiQ_`XTOm!}=!&uYUm8WJd|`8>%1gyAj-_?7{9??k'
        'O4`UUOpCIg6t)}+jru}buY9(V4~dh!(G%rIq5yK~vC^xfM!l6mEWKR1N|f5hK(uixGK*cFi864~607z3g^o$2pQoj&aE+drrKz#8w7$tjc&pV}CgU)6QX7?j'
        'H#(vf>DpKZawO_twNF;`>LYK(DdQ#<NoM88xU8udW!OczjM>OVGKTX;y)>kar9;WERP~~<sYp2z4VJsS*;h*`xl(63(Y=knWTY!4c_B}bacdfPmxh+Ep4h?`'
        '@(o3!tBD|!MEZ&;m9xv5TGPrWC7FoC$=^}q_o7wGx>&liG?Q!el}Lt3VWK>f3q*A_`;sVgnQvSk+uX)^voDL%j*Sc>n<r7G^z}TKk9UQYu^{tPQ>#ipl1JMj'
        '6Qvn7pP$%Bbf%2qC=n65hE~mtvm!hhiFuS1tJN}6@+3*6@kA$<(@vwa%J+$Sv#H#{x?;7n#*xfdGBaKN*R82R)xPNDPI9YKZAzOqdW*|#^*@cymb$W)Y&jbh'
        'X+zpk6v^ZzzfIz_aA`yDinv{BGig!zB9Tb5H|8>s^6P&aYPHk~rQXlV$*3{KNfSv|bETL??bzlNoF$^Hi&*B+vR|e}Lvd!J5Jh#QGL&6YG09}&3Yp@h4dv#x'
        '*;ixvK53e?v;vx)p|pNv3YRHIOcl}04ZY}WIUkft(?|<9CvaDeWSJ34eUdZ{gsfD`GV$axrW*rMrXy3@6`3@VXm8i3&*E~%6t$m5wmD^q!BS2IB0lM*W<@e}'
        'y{XuvCr=Mv%$BE%C-bv=EYg()o)y@%i1+ry7;Kc8!Zgd0Sh>zN%W|d6DZfoqr7ZD#u2tU8G`}NnJ|b^kl@yJlSSeDPuJ9^yN*gJkUN8CbqqQZeykORpg;*=i'
        'vbfpCR(VOQe4Z&Z*=EW&D>BO!c{}B|Mw55*xk}edns-Z^0!f-};+l_C-pndRQ45k(WM&oln8-^$>UGLs5i3~vJf+MiV?NX5sFZ2?Cu;T!rTe7KFN+hOB1N`Z'
        'Yv!E@QWLH56s`07ts*j$Mqc8UsZ>$Pinwi47=<$SQlGJxG`~xkL0saaYi-(-6qR<1J<Bph-Nni@qV!{J=%~|g)RdtzTcpaUi+m*E6fMz|y;VeL`qHSIl@v|I'
        'k^9YHx%2sD(R^fTeTrhG$Ze_$l}@GT3Z<L5fJLW_Jf)8s&013?ysUXyQTSY?7)zQ0RK}R~vOgm)*(nmXgOZ&#pJ{fsMr|^$c~23iW|cIrQYcKEZ7Si^N5VE9'
        'xa^ckMw=`$ZNiWIh>O-ctRLA_h(_v1G%_Eq>C(|jPm`xs*6iKRX~b5Wqm+?dBwmgJtt@NGC2c-6NtL;H0@71tmnr&7p=eH-eVkFou~TFmY0N_#$B~z9rOe`H'
        'lEPEOsc5fQGcT0+&gPn*G4>;unlC{cvXSE4%MspP;#8W;Dx=eS^L=I1x!lh!t56yww}yX6YiGq0Qhf%Bg`;T3EcUW%QI=cr6J=~D28-e|%Th0np?PYM*lyiF'
        '3dMImJ~M5J$tXq0tL;(fG%cyjc#-oNhp9ti-OI2@{T3IMm5?GsU?CVaN#wVNm@tKfDnVs2JV}w(P~;aE$Z9AhE0Xfw^6w!-lNNrCRLyXTwFNZi<-JkMlofp?'
        'IIYONR$Mi5Rrt7c{T5EOwN%CFmHDiBn>HLG)+jApWPX7l3Sm*54(dFv^qyFY6V!TH>O;DW;$F<X)?XB7iWV{y`N&oaUg(AoSf!ba;>A&8ft2NDwOeT7Nwqar'
        'jZtM@E9;6&URh&R#F*qhF(_IHU*fgK+Sj6v8e6A$3RFR8%br@$kVbd4@u@@!DB3vl3t35hhN3dZXp7?3D-<l8g*nxw9_N0;#uZ+~)<k~cVTE7Rtl3mt#w-3L'
        '_n9b7$lOnzf)bwyAk~fJ6Q{0)4jCW6qNd?;uh5~?E9@&CdNh$HOvM|a`Fe9NBU6da%YC9=wI$fx%cArXlNovppSI3Y_)Vc&%$E|RS@^_?_^}8r_$S_>3LPJ#'
        'x3R`oGSB@*T1W7UOHe|-G_{@kC}b_tPq9L$;OKNlGrzTsHrmcAPX~l%Few^R3kOo>Z{xM=WSYxBF4rQ76wzrGd!pGEnU_aEEsJuW9f8_>%@V`4*F#ZWS|FF^'
        '9@I8-I=h9-(0N(O$nMUmQ)w=%S`DdRsGj1m^;4MYE(ql2FG+3Fq~^s_11GJQ+2VYhIF2QwZA$!N%(blr*2^2CunUX8c3PtB&r?G260fbw8ude7ZI@_1I=}rr'
        '84<BT_;);)A+<~u5#f44h%nKX5jBq`11wOJ)M#axhr>~#5U|0N+!y`jk$!Q5EMZRDK9+c81k*B3sVPph%wby8kv3OozC&&8T-zk9xIh$}P}?P?EaJspYdpqh'
        '<y;FMYeS)Gsh_OkZL^VIjFIa3%VWQQ2Q43tma{<(jEH?aO`5&$m6k}00?aqfsM1YN8>7U)si~i|XdkWFwV(`bd~1GtEgnT%sMh@Uet9;G&v?{gz+$h#r^TrB'
        'G->*J_OviQCE`u<->V_Ig_m9|yjIPW<?z%i+RON5jT%^z8*Tbi{JaX;Rh;h1xX--OMrqsr6E8s-zr-|tabANDDbfOn)KpT+N~n^VrtlhNie^{Tq`F+~WsnqJ'
        'fkuf}(XfcTn&ve3%s8XP?`VN^T22KmPoMJ%P1E)q$3E&+3q{Go$&R_RwQXe>*jNiBR(ic=xoW1CN;jNeBz)qdu9d!^tlVi+?f5c;#Y*r=tXMH|q@{$_b_QrW'
        'JQ6?7qQx8;KUS%%ye7(u(iEb@G$m#=EvB(&KkaNaTB6Y*h0<tl0>1<v({y7yrTt@t?pckaX^GUeMC0l#T6kr`(bC>1p%El2x;7D&sZsOnWs%=zGHtJumgmd('
        'Y){ejD62<z8n~&agHB5@9eHi!({d#yKA{o>L99hQb3Z?V*Ty|9VQKESX91aQQKD{f_6k8!OeW2jt*k)ANNlGiHu6lGpzOxek{oFECn9TIhzbeRyqHPhNeoep'
        'JxDQkekUPmL?LFB1tCK%okga_DiC!Ps01~qcTU{VaOT1YSq-J6%?x3M7SN)&;xrahcpkf>ZD-Q**=Te(PW%?!6x&YmQ09Kwma|O{4D>p)M-6&tBN$AJ4$`7X'
        'v~8Q(YOtD^JoAg{(?SEZ1(?Xs51)Chj$1D|78@o|(NZmSW3Q;0*))ctyrMRcm32(5pG1DAp%rGs+<aQlmsgfIO@w|yUr9H|w|WH)MLt4M#HS=SDg45S3Limf'
        'd!tgX7?adXXId{oX(<MqpB;=%qoyM83fhXjLV^4a-}DM<_B$kS^E5<}S7xG+%~35lNLgxDNUahooqKuamHy)yWa($97_W3-sh2bdb}*zC&Y|TTNjzhr)gxI8'
        'AH}UHTjMi|mDhECc4pj7dfIN!&`G=!n5$GrqakV}g7u<0S{^C8sj2FfTFQ-&$Ggn=9T}-CU#iCmYT+hYVw5EI((_s(xyWlIYsbS*A@)mKRMtjq;dgeRN^BF)'
        '97S4ygIBgsZT)<jM<S^1d(H4r)6aV*_|vkwd2LzoqcAbq0<Hy@dgXL8S>d;J&-xv%6#I}GZ8HOl40oEg*3%SCy$GdOK#KF)KIB+!SVN53);#Akf)cOoT?*k>'
        'rHIJ365^)0*%H6K$uUu1?Yj!BmlIqYoPN}vxvX^=YI||jj04)Dm3G1|BJ06M^~@BWsd)*ISO_vyCPXbYi7Aj*sH!w4=4;UA47=S1Q{tHy?E25EKRzt~xfJXE'
        'i}U?A_M*pE0X6&cmuHKklVd5n3VPT-o6nyL6vdpH$P{szgyX~i2ZV_1rT'
    ),
    'instances/I002/small_all_five_scenarios.json': (
        'c-rlqO^@V88OQID@*P@z3Z%2R%H^`n5ph8T2|+kTk>%}i&scQZgWJ6?S*^50xn)Hp#PWK`5yXMzMG;c8TE4;LI{=woPJ9Jych9t4b`NEb+pqsU?9BgXx2tSF'
        'Ra5==>3=_Z^Nq=5>Id$r>)A`o_0Bip^qZ4MF^)EzIO}=fo`<gQMRfZ5H^067<g-^_{NwfCpa1v8(^tRv!@s}y*{eVO>hf>T{`1GDub=<)tDisp>eG)dpZ)pr'
        '*{7Eue|Gug_m`i4^7{F+e?9qVI@=x7bHe+6@MG)T4(yc^I>CD1V6=JZdQMEp>>8~@JMO{SI(Gsq-X3k%_M1aLjJkfcldvtYz4an`S!%PAJF?|PJ&8BHf3+pr'
        '_CqqAr6tWuH7i+GYSSzALB6%M^OKF^&7Gq+7;HSx^-itOT{+g>=(;<OcYP(SmFs1Dpr($<W(RmdGbi_*<#OAI9o}$!<&HM1sIFVx{_^-Ln36^hL{hTtEQ;+9'
        '{p75J(0WhFMpkAQ$2+m!i?(w`*unLpW8aHnZ0UHX;hFX2$GdYQVi0C_Unj>BI~>?<909>ScYd(vtNkwfptrsocYc2_rYrkF(Oz+@v&^B+9Q)+H{m?p##jfW{'
        '_Bi`pBC*|tDw$yvy>xD$+jBR3XwBp1*4xo!rZ1Nt@okLH{dJghYWvca^@HzyD`{5|ugHnBvZE`%o;#i$xPE3BK1zkSdy={0@hjbR7`S&gSJTsvJa^#-tIWXI'
        '-j{6~@#`5=l=SxP)EDir4x<?`>H5l!j`|=Qx|6J!OwtEQ#)zVbh_W0aMjp|tD<Y07iB@w>=6gZ3JW^_GQldTch|P(bH`rFTrM*ZuI<<qqjpvSNTsX;qxSAf~'
        'A;zu`@pyJH=IKo_{~d20IQBZ4<q`G>`+kJ|^xfzWl^smnZR|ReMc}XEAen@I98nYho)bi;G}-?pl^7=KO~d5d4u%PaNk50liIW~C@%V^_NjzFA4HI_D71T5t'
        'B$KaC-XfE?Cl@cjmf6|!!}x8@^y1~jT~F-EV!4@zn`Gon7WO>!gDJ)r##cASR}>=YIF=YZT8)F}9Sj}}o&gM=cd~<L`^(jFrrSI~ahl`4<DQ;{Ry1g=`?eci'
        'XR0p#60gPXr1A>qj%P2!hsmx>XAxR=oio=vi4MG8JKkw@VC&+qNqQmus?_nXcibi>E?&fWz&i?OLNdZ$o<_qeJX@vuoE#ubM%ihm|L6YsX1Po0xgSRT{<V-<'
        'Id!~UJ|ybj?~<I#!L9#%5}$x}aC@Bmp{dN~Jn+}+cm-gc2mW3AuDgsgGv80nt8lk%ZpIh(x4wKLzGSu8<tY!n;+M%x_KmlUcT@A%G`>Oy?sO6d&SK%tUB`>A'
        '{^!@1)FR?!MKX~}Gm2%Dkx_(aq?&yt&%Tt<?2D<!4~&6b3|+j~cbSS^jsi(&Jt9H}l3)`^)QbbHre=O?JM&u?FZVrQ`5qAA*kbFdpvAsuf)>w57qlU0Gj%4y'
        'T#)?Oj<9KHZ&KklO{Yr9F5!6n1YmcDsquF9aP7_y=KB4`V(o-N$~o1|^eJTS7foNB%zabMbm}{O&RY6{W$vs_4yDMmT}$7wqyJverK@bNn8QscpARRT4`!K#'
        '%yBBY9KZQUKYQ8bz~c!yn;DLOe6Wj`-Se9y9(JrCQ@oE6Axk_>O<hUg?eFf@pEu#T&rK^QUHmf&00000001x?ApJgEHD&++0AmC?006)!fb@!h<{xYT00000'
        '000aHNUsRA88kFBG&D5y(RFiGbkNYy(9qD(C9BSF%%Zay006)NpaK8@0Q4QmSK8%2wg>>wFrX#?0002Mk$`-TfX_w^Gynhq004j?1L+k35$pB=0001*1RMYW'
        ';HUr<e$dd+(9qCb(uaIy3k(SDWo)gvHB~)iz^8~dmYPl&HLm{`Z7Z4ZPjt0Zbj@U@%5}vsxFR@+-Vs_8?K(APa#JUU79EBWMYPzY2IU6T2-Q`UF`nz1W>Sq2'
        'rgFwv)V$dC%@@l**_u1gof3Y9g3RBpLi6WB`{zOf=)48AxEzz}LqP|MdR1W0oHvB7sRNR&n+-LdC%m<m#df9F;u1Y#s+MCq&oj<x{$4Qc2v@``j5)(7h!3@?'
        'K-BXWB=(hWDISPv7+nm-qWLuI_AR)^(j&RXYGTz}6~M{^tp>o$1HC*jY5-<wz?B*RDGz9Qpw<9bd7#w*czK|g2SyFREDdTgn<V7{tpTXz0V@x*8UQa3^csLs'
        '9+;(pq0|6Kc|dCbYI(rQ1FZ(Y%LBavkgr@5BS!)>QhnD}nKfwy&_;mT4q%M{tr5W60nJ!RHseiewgQ;a2q29B+73_~0jv?AwF7t~K>z<hzH&{QH35cH1TdtU'
        'A!9(m91a+iVI>(5paTL!`Z)KHEH+xMWzVgpprK1>xI#jYS#xOUG8#4I(9qD((9m7d@>z6bNs$9ZLKEpqq#Bz7{jtl^djpK#fbM(54SEj5{DrBe4--j8yd}G9'
        'GfX-HXh(oLs-oJil-+i=Fjt~dS3XC8x6yc$jQ7M?LgEcB-p}^M6}?B_n9-G`ERkOki1T?KsG|aGR6rXy7?*S8xU6W6aRYNqU{Ie`InLWyRQN$dLqkJDcS*xF'
        '7Ot^yjjg+JxW)=+57$@$!Zr5RuCeNoTw`;=QpJ+4g7IA)etQ*c{?r;k1rNgt)`>MZHdZi-tYSxL)Zl_y!F;n0&(8{0qiPMHf{$ti`_>v<V=I`|R<Xp@YXB7t'
        'fa~xbu3&du!Bm;n04i8W*Wg@T!7#guEw^3+s9-`~hxd5}%k>Jz?o{3pM#6Be9Vfh&Z2p?@Fl@$;u_d#~W}Gw|aRqJ3^0Xm8*JiwFTPo*mrg*uTQtg&1)tjly'
        'Z>DssoyxU_O8X?L66HVL)=UZPkX-$S<hD2@7tA5KlMbk?W>6(lL#k~XQkmkA3QUhvv@5+LfU6($Z8Tg&p~tM@A`M+iqoy1h8X6iJx=UI<i{6z_{rATwp+8=V'
        '{ju-pu?Z+1|BU(J4j#<lIZQ8}p-8U?x?3sJQt3=rifcMse$!GtPFE^+x?0oInW~@uEdH@@#~Qm2E9hF5vhphef{Aq~GcEEiNV8yqN6rK(k{+c<n#yL#KQ$P4'
        'Ver^%iN{rKJn{nNag{K)Rpi_oFfM=Wae1HTz2H&d2MrAk4GrBT4cAz>#=<qW?#AI7E1W%CV+9D;*ju~CvLm_1nqtlw00000003Y(K;AW0d@u<B0000mbYK9C'
        '2*_8i@fiRB00000z)*qoiXiu`U(nFdz0q(nhKBBuMol?1G&D3cbeHr19AN+e`T!IF004k)1Njv}OJ6`eq_4RK000000O%}`UlDZ0jT`^~0HE)H0swRn$k*QY'
        '=WCq+006oM2mk;;=K(7GprN6mp`p8^2kjcG5u%uesS-+<q87QvYK%~w8AK<-m)a(-v8tj|uB*gQiLUUD*v1z5Vn%0JVCAZ^A`eS`6x&!{<ko3w1yF6uHny<!'
        '=tj0=nW-B?^o`Xx&pWr8EXNE^3M`E2G5ky8dt6}CN?4JBs@cdrp$aSTtu=JoQbbVAV1sau)sEyG3-=@d00000fB^&fXVsnkwrK!-r8fWo006+Pf%J-CWZ!%X'
        '0000005C2f|Lrm}XlUrZY84t9x<49q<<QX3(9qCb((+k!@lh)Pz<2=%0000O9FVWH!^h_V004@C0ssIo03e?u5I;N#0002cEr47W0Kjd4{E9%df&>5n0O&X%'
        '0002;02O}F(9qD(&|T7lc8+D78r;yispyRI0_Rv=)u>`<s>T$m<(*@Rrm<+N8TH&$yI~wlNs&b>Hwqx-d1$a>*q0Jk)G4LFxm9n<Hnym7uD0df%IFYXV^t+@'
        '#;U1#Ct1ex`*D5@*Ho?+gj|tlt)i1=;*cn`pmoJ)DIADuk}gK#4VJO-k8LNXt4-nwtL)-w>YT6LrSC<MY}=cz9Va%Fr3&RlAtu}9Zl;UnW*%<r(Dgm*ftwsf'
        'ee;dS{{u#fJOB'
    ),
    'solutions/I001/large_44_physical_stations.json': (
        'c-rN?%Z_D9vK=-jz<(&zxYcwwfAcFe@484tMxN{rvMRHbnbo(Oga(o(BJ_X&O$9*|2hu=*ps_&kXLui<p%eLvsJ&|)ZnLv2EhBZo$F0goh1qs@TV}Rw*}wj$'
        '|Kz*xzJGgq^XI$U)3e*xZ{L0Y&%Y}rrS!Y^zjFG^&!^jWrx(wDKE1m6@$O%p|F^%rxqEl_>W|NUx_kA@yVKkA?{A~FI)C3j{E@e}=imC~?)Ckz{NeuJeD~eI'
        '{_y`j`o;6F<==h&w?Dsm{ru+n-H&(g{(AolzfTXpbo$G?)0^{u`q|GnZ{MC?{qgkX{_o8xefkkU{;s?CKjh=zv-+Hm{u^&jKi%BDy8ppH8gOrD&g<cK{CM;3'
        '^z7Z6n^$jNp58qAU61}duU|cXee>qUvzvF%POo14`q$q7%K1;ceRlWi_QzlD|JTod+xwqqmB;_J!w&uUyKnyG{oi)?>e-L4Z|?ugx%Nl@@%NVB|Lb>eemOn-'
        '>$|sae|i5m{^4&PIqT1-SMMHuonL*Shu?Aj4d0)C!ax4$-S@xy)vvz0`{{K51FT>F>mTo4oqpw!55M{TXWswox9@J=-M#*eUwD3c`TEUo{5>CklHdCK-+TBs'
        '{>007AO7{jzx^+N=V5Vv+7`b*x4&($B#%%0U;J|V<@D^c*?nyM@&4!8|N9Sr?6Zx({>6_M^Zg%lwmws>pXs-)pUGtX<ehe@l#idmY2SX{&&Pdek9&8wIg@Oj'
        '=!#FR%|mFXym@?P-&3AzayCDI)#f+hop?@66L8|sKPou#xoOXQF0`k;BoC{%fen21Zv5(N(7t-fluHl4dPNUiuIjHYo%Yqm!)o8VE~)drIw!gn^wk#%>7s_P'
        'dGPLf^RRmJ)hqbw)%evj@ve8usYhS^d_d7%U+S+ud0%~aSnZp-NUOZBuFB5yH;|nd4w9+poM-sD>0{a|L1yQtUzDiH<79tTX}R9|D^K~xdI8ppHJX(e^Q|9$'
        'f{#CKAAiy=d*$GE_{O!0-Z*ttMuZm2t9V%LjNm#C!PQE6@xHpMl)+~0JJ(<|FX*I;KAPtsv-O{P0;|<feJtATZXTz5bGw)P_U&F`tHt!{Z2px8eH+k0q9Vpb'
        'CC?c1^H)-TUAzm=$<E<B2iq*7zVcFdUwwF3?Tlg@5yx?I)efT@dgrC<qniYoo%PLzg-TI+vnwrUY02YbJHyu^G3Mv5qSqpcSD<N}oDJUfhVFVv`kZYBnXSL;'
        '9i^&y=<hl$Rc+$&v7G~3oiXMc@A_;2&9yJ`)LlIEoUC=AyIzEM*He_)S>IwRyvE|>#r5X#v7G~3ml*T&*U?uMVqE8BZt$*G7}s&XX@a|+YmnLcyAGc?ePK>A'
        't?kl=ht<y1k;OBAdYpCVyH4z;H&r)XzJYFf<5VantV=;8gX>ZYWi2Jh?5u9ENg<L5R*>29^hpFgd0gntgO;~6%g+Vml5K_OlARrJ<^A>zXeE^x^Rtmgu|S@_'
        'jNo;~m~TD)4K&?$zYxHC@0{`!eCQW?^Ga63SYo@WbLvx5O&}@yc2jP&<1QW_dvn|yc<h?>v7>d^d-3?_&V`E6c!$1Hf;}Qt?4tQYDO%4Z$;;bpZHQmM>;kKD'
        'O<#;`CCKco?x@S8L3l|u$ZY)~$Aet@%!NlJ=*{D5?|{riKxP^rx8dx7D=)b-jxQy~{A?qVunSYQ#+YwC{-vNawiu5;k1*Le<>&^3+|pO!(QD6yG#mmIitXng'
        '6_{PSo>agCvcuzJZ;pEbkA1Pd^@TV5(5J^o-{SZVaC|p5A&7^bQ<Ki9Oj!y<wE9y&Mv&cE%^<3k#}Um@pIfvHqH`4D4ZH9{`baK^+&5b<JZXlJJPx~Wtwwr_'
        'F<)#9s+>?`BH0=frSh)*;8bSOYggdpPYHeGb!Ho0J2(h1^{*YTNHsVGX&BSb_yfgsJ)eZf2_NEd$hSxqO#PH$M6xx;eCsP$0a0}K3r8KWcn&Bo$KJVaLnK-Z'
        'lG0j+SRTE1T@Pye46-|`S%bat>J=pinJrq@V5vN_OQw-5MsqpjzU9f1W{myW$dCpsi@uEJrx^3aMj9R9>ks4CpTtYgsm%_E<Wb$CVrZ8kl$Rj8^^e`Ev<#*Y'
        'hgt`xCXGWnBu{odr-nBNp)=cf%js0YI%!q;F<rj9bHz#|#(razt02l%W0Vu(Gp{1Ymv4X^KS+%TfnCR`PhPfv+XIYWL5627eXu0-v1`>w^wxvy7A;$}Ow@{~'
        '>d01V)HyFte=J}okEd))3*VAtA5AQMkx3`L1Fn79yp>s2jQ!b0mCXt9$&!&{(1Q+u7^%_#%r;~9Y2_I6tq;ILa$L)($3>KepPW7v3U%kagVv9!g=jXZ4+SBe'
        'ApUIE7iNh``{XpDAfgk9Z1iP#-qMpP9*2C}eF03WX=73~p>-c;aXIYHwAnRd>^DaF4p3gNMv4tDotc#abF*GX*wBPZ-e#-8E!3`n`g5&Cj)qK5&k+s+K`E}T'
        '&g4p%*`lU~FBsbNX15$<w*GQ2B9W-`61V2@q-_Z`2{CGt4Y)TRZ*n$|OTL9PV4{19vDw&T%op2eKm&-b*$`b#L0{i^`~~%3#Mp#s!YfTrPSX{=_6;^4o0=_N'
        'JMY+c7f9n=uM=XBCpDcRrdzNTGa?C9lQRkhF<t4rQ5fF#n>jo#`Sz6uiJP%H--KuWbUEzKvNb)({`_?eI}_IvPfq(455P@y>$^IEWikvVr~QgXLTW-OO`ZBo'
        'ZUvcLv?C!+h^2VqB+Mf9Ah8Hvr3shhLF>G&<Z`*4*|I#1(Um+dxo=Ir))r%aF^<Hb&SN%q9{b=y`NioxcKF;STA8vEgSyUa{VNX#VVb%aUwPu`!0KxsdEdk}'
        'FXCw@HJo9T>q*a+&R;-lc5yn+7{p@3_1&jMtJEy<c-@>+SKh>@&U|Bd6SNvcjJrWbr}dmyak=l?4h1OC7cuTe$uag@;q3&>vT0<NG1D5-YEL*G10`q2@}7a@'
        '*)7^BunI>%^@aIDT-CfdZCF&7?xWJ`(mfGRIcek-^<gp`eyfHZf4tYdxm<4NAs}95b~TSnzRg|{oX<u)-%`*4DAp-JL>xDY(+#3-&*C&-(L3MZwC|;vs16d@'
        'FuT<c{phFxIn-r~&ZAJS?()t%=kG)zk40)cL!D`;D&Cg9N-aTl8(=IHsv4qa6Y|Ql!{e6kCc_Gv46`ZiuExvXrptNXMmRL)Zd{l{ELcvLbH7#d00oR;RIK7r'
        'FLd@B5#9jpnPDB7Af~aZDfjvfOt~)-+d$NX+IgWuUD0sR3Nl=@Gf@pr_m2xx?gP!h)gZfzcJyz+O3l<G+1`T8{uXX_P9%y&huhiF5wArJUWEqYklj~4;=3*c'
        'n(v>+`TkkGJ#g)#zHLK*LRB#qs`3nSfEXwI2U?jiY(T#AMg^1}D7N9(1x~<P#ztJ!6)-*m1$N?$t+?}_BfkF}&IyY2tHF(ENiAqITjG8C>=O5!t5(EfWlkj8'
        '35@&`&B@fE-xJoO3^!ym6SiM_<P@yZaD6rd6(00$=URn#)y3n9+s1jcEhih-<(yxr&T~O=x$DlaU5j#n73?-pvunnh9Z$_l=>RL(&8RJ#jcwV+ggTXy^1*TV'
        '3AHYIq^=LLTb<}Z72*sBBlS7}EkzkF+R4ZchlQ3p-f8&<M7xW20D3@`kD>nFefB83)far1uU)apy`)UEo5Zw2go_NzwR(M%oQO5N=JB9!)AtGrIJ;jsT)@fR'
        '9=P&_+i{K1sE~1eP_He>1I0E6PM7H%s|I<%cnf5rQSfOi<F&;M^c><9WSXXorlEJh_CNgsu0%|0y35P&oYyhiINb%?I;)-x=GiB)&tULxUB6oe1^-;53^$}T'
        'P{VKPmyC=VWw<)6X$`^LCEnAq7q9y8c;t7H9&HLt&05AI!oBHo*PWmHQiB{|eeT(7)R;Z%>2deHR}8hq%yv1PEI2jXVYa*T{(-s<QJ7q5dC|%u3^-7=)Ks03'
        '!oGM_>mtB$$!7T8#DaAuakEgv?hM3f%VuVcvODVq5e85HLoyHH<mB?Q?V2>Gn2~M8jNV$13yMt}f!?c~eFS-+8s!lLjhBe6s5u&unUXo2q>jrukd&0w)Rehu'
        'l;!G3*HfnL&1{wU@MV`k=bYE18svcdb!Z?l7c%5bVxvK<Q!0&z&dg>qiHug&&G~_aJh%DrXRuRCl;!$7t}RSGHRzoYBfNNow_PEtqC%E!^kDHO#+4p0Vw{rE'
        '=s~u%tR|6;m5a-B=N$2frOaGh-o0J(9`){xjhhkV0CTceP^wdGsZJMW2;dO3pn^beu#{KSQNM{qSzfdfDYFll;i!@RAg)hV8eY{JDe#Mrrst+H@hyp?wO~?<'
        '@NH3(5qpcWI~&AN5>3=L4<0ikH<zbvD{=_Bl}3?E=4@eZ9xvP$;Gh66#foxMkO!(!2n-3uWTQ~bEX)AUA!ea4x8O>iUAq71_U~xCpDKC1Mp>?oa}$zN^c?Il'
        'iLk!Agt^^NHJYim9eD||KU>AnQ1!kT#mpD+;FI`h5a__-y<YZ{3Uo+xGzfIC8k)XoNtAh28g5A9;J&?G!}7?S4Y5}_Jf3)O36Y#S(FN1xvip{?W|aN;>(IUw'
        '89@%Pra3#J$|EYdEzv0{$OXnkCs$O*tLE`?W_3d)iPydb;jB!eA&PpsG#6aTl8UynNtEeDt0S=>A1~JnSzSfMv>s)7)vD#pf}qY)AN4`))vE0NChoUz$d`g_'
        'o@mOV>KAN|D6_L(6==a#lR0o}1G4+d2)0voo=DZ%M!nSPL>N49Z9v;@odl(eZYy21(t;dNY!WF2wxo>}>ofjLK`y99sU)^a%xopd1IBltBv8QI{ld`^BW6KI'
        'I3&~xJCz-F<+GlP*LcNS$u1#(^YOvqH_n!gAnUVHBdj1b4P)tg61kYd;h<v3*JzNhrYN)ZkWXaL=BsjFQHC2*c*srI)vfrIYog`q4F0~jge=!@l%GtHD;}|J'
        '3vecyu$t3|@rc6~Qe0j+&nOpWef~<6Fy{(#fHloSazSRbpc>==W11%!?H|ro9f?7#=SihhJD?P1L%bZ(FWx4uH9>Z(YaED{(+W;)^fM=tqbx64(U|)x1hQN&'
        '8?%Vpca@e`tvJ|hsAfOav!tW<D7)2nyukjHtWbF*;V`WQuO&o8>k-+mAn~lB4A_KADD@hkyj}9h?kgkNZj>yeQ8J?-4p9M9n#aq&#WNl0KlWu60USXts77fp'
        '_Ri@!dyof=*FZXIU-fCc2F!TJVO&EI&|GmfN59G}W#aMgE)mZ&qfbG`XQL(_yKGHdVx@C{7&Y-qLLDnxMW-=y8xG|hB0hNWYbZg5L^#KYkI2+0Gs<v75)XCo'
        '3{%6khaGf%5}yX7+Uv)P<|1O;;St++yadFt%|?!GE<|F&ba~{SNRXc{Z=Lu4su|<}Ymjf?0yN{&btcB09#7wnpN9tPjKj29OHsW1{BwBMP%-H~Cr33sy=+8I'
        ')a;JKyha>_b1u#kiyBj+3~y@j+uCXR33U<eE+ir{<S4)`R!yJH=Nx6Ys1@NVT*<3nTULndyOLa9x83M83i8Fe&4j2LQj*6jx1*<^@%d?EpRT@wJkX5tw@4gM'
        'jN*8G5kp<!@NeM+Mut;Hxfr5+k|@&+!49?Oo1TG5REjCtCD!fGEdsa3y&gTt0b<p^MYp~hx!24~Pa@$$xC1FUhH4&j+Mtj~xCrjF4CiPCTfSRm{t57`uy1b2'
        '=g!$D%IA`vlvDjpSGTO>>zXLN_{NDxSog1C61NxWTwn!v3nBbvL->O@U{{LEGw;2yaRfQQ8tE%wt5h3Vr4s2nrMNu$JE{f(d)<ikged+Dd~ogSza2FOx1cAZ'
        'I3_XtRZcTUo{*qI;V_V)PS|}R2B96ppjpZ@%J!<(!R!lS+^XN?)uIe<S{cl~&?oPD)nj31H6%JNY}J=eOXp^bvRl+Dhy~v9sb`%NcY2iO@}PfJ5zS!#wU7I5'
        'aT^jl?$-V+QTw(uk4Jt7>;wTjF}fg)AQv>F<aHIKg=cfYU=EcR4h?x=`CF)YePI$~7cM>(b^44lT^;NP95EaEofe7Mvg$6e-g|pp3vz%MRZuJFT2`ZE4s))w'
        'khr)D=QarLiGH0+l-+u`SMe_HtTwzbHyacV7573m3w6##KVZ3-j3i*Xx_SeXI=G!#zoV4*#to0y=B*F7h>MBKba~@^!yJ)=UZ%@i=WBl<O5>I3^5pHB^sq~B'
        '6i5{5K|V0%c)MBaM`~wQ8uIdX!L`r7Z>i(#0b&4LoMO*c7XXP?_isT1x{wI>f>l!>$m^Jeyv=wX_EOI%+pAh4E@OTB3(M%YkB<*Ig+sYVjHCg(HB-$z?=#Hq'
        'Z{mhm&XfU^{LBe5PSt8L%u%9B8Ztm6<DHuI!x>jIZG{M4YH|tPTkrx%Sl!6Mk`&~CZq&D~NH3?_0POkCd3)g6puQvGAq~)M)BsIHzI9C=!F_uQkO*WkszByK'
        'RQs>VBgk)0K|+~a%0@2Y2=ajSDOl(bEZZR{%w?68GjCEMF9%{=J^y+V_x9E70(-XO<Y1cIxalLvdNFDMH_)YSVqEb+oH4DOX%h&0SEI3$YK=16fO;Emf0y(U'
        'Ww@b`Ap*IVwT5=9Drf8h*D)&OUJm^>6Xr-+CC%7WY&v9}>gl$;LGmgdL48L>LqpVkSn)m41;yok-=?`B%eBS#6lA?Mz6&@2V*CEGq8wmOaR*{!4l5h8wIClD'
        'Q(UP?FsK&mn9cHb!L<Qk%gX|tx@zpyRc7!f&Dp>ZC{Po&giclK4DV|3_lo*fMNi90%iV5uaj(F7J{-IdQDgj>dz9%_Ee=`WZVSo7pqMnHOmAB0=P^+kXX@87'
        'e}P+`S+^YS>ea70D4qGNbEd1H;4e($_0nJ|%4$&y{+5Iu^{IZ;sW7Iw1aW7=5s`VRb3nI=``3hK=98^ZKZwE+wRyz0oy55yjdQU=*%ai0W|TlqsB4*QUCWtU'
        'kOz#{pfn_O-;C-ZnHl&v6IKnQTY>Wy>dO5RV$;66MEs|reqFmu;P>rU$%y*;#j1V{-ag~(#T?Ae6=%Q<Bi=;Y?v<jf)+64XBGkh~>C_`$i89<!#>fpO^KI!j'
        'J@hEk^<@mni>HaFUgKmjU0tt*;l0A>t}oyS5!ek6RI`J&4MAJ$Mqc7vQJpUD`xC)8)8(1>UEw7}O}IK;o_p`)E~iw3d|*uRWukuFH1_LCa=!=HzW=_P+_XL0'
        '%Mp+?SqCE^CS>Xr;_7lYTwCD6Qot2<Dy8U6&s2sMXWR;|cF73pF7-U+$YI~SYsKzIMrd!SbGpuK$~V&N5u)VD$h3{@dDbYyi(2Y@4oJvbqMt0}(a~CRdDge}'
        '8z3CeY`OuGinjx<ecpH4a7aAD+Qh0=f_%`7`sZv~CUZ%5OCAsY?hqjTjBdLJD-o+ZjWciqciSY$L(h7Ix6+KV+z{=NEa1>T{grs;vrDkwHm^ZuTWyK05UJQY'
        '2Na{=eFJlb%{XSrluB!)sT+v*ph(<Mm$Gy3QHJaB-hKTACUtnsepdzll-w|7P#b6L1}C&7!Gu-}YVSkbZCBTEV3dQ+8$%tRxtU#Oc>Wf)`ZVzXH2%GdT!LI+'
        'gtY}}q7|zqS|V<>X~iYPZGC|FX-0b5nn4b*q8y|pV3ZP=J<0**41Xbk&}D4ll##rBaBbXk7Q${b$N|~71!90RFs4ybga`mg^HvD?NGcHU>Px#R%JBS6EOcs|'
        'fg>z|T_ImZ^!4nVTbS)lyX9d{T*gw%DGX|E!x=e3#I%)o`+X*po7G6eH;9)eka=xrS}`|xHPU7uI9!Lfk?Sj$t@B97t+~W9-|1-~PMqi*U_~=%pOJB$Q5SFf'
        'uZ?dzv2V1ocXq2vUJvp?Gw!r1D61(}Vp>i?F6hRcR<oj0P_5iNqFz|z%pJj{Rw=_EP%ufSfI{{hBg%9&;JGhDA$pQtII9q=dff%^Y_C43>WQ(a*L#oyigDk^'
        '1W(_zy?mWXN^GR@8#s%xP|td1eR?;d4A*1c*(a3J(C@8{`{ah4zKp~hJjyv|ciYwFOBm%E+}zmpDV{_bp4IzI2E68a^%UOoK0M<3Zsr839~YwpwhUr|GhN>I'
        'UC#owER3AQ9^?RPh$pA`eXbw}SW{dXsAV&ZJ)1&Y+pP0}F~!YjB}BIFgh;h`yWrZ$=iIpK66AnvT?+z+&#cSKsU$tp<P{vX$MZ+(G&eKn&2@(B!A}?3GPf|R'
        '$G5QRsgXwP1PdfWX~>0pI6JMm&y>WnqKt2974(#$5NgG??-V6JuevBvrg!a*kNZL^T=FsXQW{~Fe-oFyb7l+iKDXX!8y=Wi|D7~ih=?~GZ#n2yzsQa!ozRmD'
        'Zt;b#l6#N?tk87=2TW@M7v+FqTw{e=l*QPhEM<Co;96v}O<~cDQEt|))WnqsJ$V3}?I}RBm8F|^laC-5bmQKWf=)p(^YCks3#@O!>S(21H?Fi}A_2~vDc*Q6'
        'pomy$`UXxRp8xEE{d}Ro>OuAw<Jy~yRFbn%CAm#v=eBcZO)>tj2>%Z?O_Mop*-4|O5dTlS<xF45$|cHjOIc^4{9cB>bV=Rv(mBJ2xT;ejEla<?d@@(nchZP0'
        'G#!?0^;=%3z4}fXv8}j@$=hf|BqMk6fHm9LE=V3wtSy>ObU|^6ZNB)1*sSiwCB|))G|<*!<Jw~4jA<_}p>7NC76N$7IA<&?>JS+7d=aFfB*r{HXZLsD+Sup3'
        '){iJB*NaOG^wku~oj7OPNprSPQYXV!rk<*}Qk3Bq_yY$o^~DXzQHBros<(nTnng{;F4Po<G-Ql7AuLQt*6;5wVWv0zCImQnB1xa*XysIhrg#0GBY{e(Nk4TX'
        'DavyFJzt%-(y=iMSe*H4xZnobtrvk#QC1iAf|~|6m+o362io?`UR84eFy3wZ6yyLah9yhIWM(4QJOIruiRmbd>Ben-#oGf{#`hifUJ&>GYsluCN1WdlG%C`B'
        'uEW@}?jy(r#(PjuGFyz<EOm`_=Zsi4oYPszsW_`6J^|eY^*oKWPrbW<pIyHi5mu6ou+n4(xu6;sKcU$p^XO4x_HQ{u<`DS9#<gBhDn(gs0RC{od?(j>0Qlz~'
        'Wx1iCBMUBgTzXl7#M}YUIg1WqMJMAajA<xq_<wbE&jOl0g*RT-W|ZOCu+eN1i3-HXHasxhj*Pkx8PzykUK+7YHC-ax69ISACBSWw4fy`u_W7xUDbpp+ZEpZ#'
        'tYj-=C6^rJ18aq&0eHLng~KkG?vKE=fp2>cz$?(Lh0Yn|fNb3TMrSK9ApmK#9!keT)OTSKN<*U95@omn`(UK62l~VRi)$;pc=^qR9LKQ8Hq9Jmd)IGx!z+A6'
        'P0?6YqAVZk4R2}i_PH{73WGFzjL1k$U@b#$d0{4ZgEV+~L0bUsJJ6?hWAX~uBe}#hUv*ICM%R&CVw*FrBMu#p<Pzg{($Eb_LmM|=72@puNFK3nM@B{+TrqZV'
        'bFV=z7`EkKf|RqwD4n$uv6eqL6SolYlm;hmo1TqJ70=R{u7^BO7TmJbmRHvp*#+@zx1E7|Zydv@Ed@EC8rQv%qu;E=w&frV+#=9hC*1Mb)M-vBDavvK=-nwv'
        'JQ_Z@u+?@TEwLVDyCJc^(8tn?iLFuHP1hDOOM+D_IDw#VWHHNkgEVmq<NG9b@Oqfx@-1xh9pVAy{JWN=1-ZZo=nEnymto%c!(*k6;u70^dzWQJIlv0<az?$&'
        'Y|QFLlncz|4Z1SA)avbnYa^etEcl#34iMu8yex>HF2lMcf`|e*qsAEb;S#rg9}E@nl17c;E@L=yD{4}@F!$i-41Y4X&tkK>nvM4!U6`oX7x7XHv%RaA`|W00'
        'AB|t=uXxHW%JiY%W}JxIjEVKj>XOTEhYx{>%CKpuNGJB{2WjvYadK*dOzf_%<H!uNyy|z`Va>QT^+kJPV%uDRjPpL{T!S27h4U5k?5nY7Pb6gP9AJj?Xy!O4'
        '>%3L>cEPnc$9>xsQ!#%u54^LjaAnZFE7{n!FGTr;(L8XE_fG4zn9z?ibUd(*CT!ph4F0O1wmozElg@TE?7c6>BDIy`J%)Di*moDyw~c_{*jL-BFJTTi4F0yn'
        '1yI~yMy&yA-<~vhyP&`lUX-Ig`%-$8<$B=12IQpcRTf5(D9a7S9jU0oA%>j@DJ^%~)iwN~?q2IRndcs6xTyC!X2Ej^dQu)S%^e=GeYXw?tw1SOfKRRNaE9&*'
        'y6^(k;VYgtAE<Os>{m^f;I>uB2JNb5>sHAsK@PCu8*+_j5Ldd7=@RO;En6ffC021{X(Px7#{6DTl}D^qp3>cq!L?C;H+hW)uZ`-0HOK*nqyLV<k`RN%Snd^O'
        'g@ZG9jH6&isJG}fS7wSbT#tDL4rGYFw<9&ma0BK|P#s;}yr+(#sO+BK!lL6r8Zn1!uP&?r7<jsV8~+~$ty`4sUA^|I;MDFy{c^V%?qSDajk0}c*E_BStJcY|'
        '@oPpI{#5SxMGUiCve+#R8GyKM1938m#oEbH7J%Cvi@<oMU+0+Xin6?__c;#C(wJ%t(;BaQHIoZyb)KuQDaZj|N$Mtb1v$W+y0Q0IGdFqbTyQkj?J5|McyGJ~'
        '$^8~w3vd0E;g<yYpxaj6)rKaq<YFD`43eP}YL7YyNAd3NF+g>klC0xsGsp$j*8p{N#MsfH_O2&KX96#^?|7-bVaGF3A%12T2<$wA)mM-M4kKajS;Wqq#GV|n'
        '377}TDm<}?T*53j<Us>o{H4wS+h|diTMB#)uK#O>^?%HTFq1Qej|+Skw!1e2dBfjyb>|M+zA8^Bf21hGMZMWoq(Lb~b<>6@Bsj$b+UzvsP=L2a_)?j#JZGbI'
        'L2sQ*6yNkOofP7?FD`L?H;RBJ5#qsJaS89f)xJ(tTbacr%5Tvv8pX`Ry3c;*ARid(9J}2=5A-wRHK@dGDYLjledp1<oP!*2IQnlKFhP<xi?P?mEOC%@Hed{_'
        'sKr_JeC0Kx4A&!Gsf#8oCwWB~Zb7^_!P6sNi86d@cbp4UT`-I!Fjpf?lE?_AXDyi57WE~cJw=(`)tm1sT=BY-**UV}RV2#vq26wrpm1hR`e{q1x{A(n{XH+8'
        'm(de-7G`zHX17xqpkHHLdL@$?**NMdaHs2T)yktG%gC*+lccSJh{qjob)EXHu9G)cJev!6b!P3f8RP(K0!MDsNm)S-uqJSHsl*~tE;t(QcB5Bl6-Kosu~n+K'
        '2d+eU+j3?{m7H>M_-wZk(~GgvJn-I*xr7vUs##<x2f4s{6VgDh;V|9=X0FGPSb?a&R0svCzJ*C`XmuCx_cYcX&+dW%z1b>_C?2kJ!Qm>0FBV+FOanL?Gfyx5'
        'At}tj^yh-4mb#Q%dyBH%P}$qj;2y~bSACIZM44`=?7={{>u4Mbbkp5*b=M9rcFr_~@H}gj;i6vbEE84sie5vj5uwfS0CoQBVVGNvCrMkUz;BO&o1Tg)g_zq;'
        'm!SScVC{5?>|4QbFp6T_3Djx{a)1@o()C1gVos$^k4V2$7DHKmyQrJHEjf4<ccx3o_a0BJK@K<^`hA;Qg{i1GNwPXH05$}8_1iKe&Ts?VEs&^#n_CSTKB5fQ'
        '!`&i_CZr@xjqJ%0TEXj1FVHqDRm>b_`%rK7PCY~YP_^lcI&8^NT0um_Dw#$^EX0j}bGalo&ig@_8_yO=bObRm8`j3w>%!O6qbzUgoz_d>JD1dleh_ENS8@R}'
        '+d~g9y-{UBS`Tu770}ZiP=g#`1@sFvtd^}`Ri^tDxEAE>hOiKKr(TrY>0c(VUC9IOxKANw|CiuO*t4zhpv*QKQ`=UEn0IkxHaaFP2vKJs&k<$10raA=>#9aR'
        'g*bb+vJ2$ftwck0O{3IQBd$c#x!^GN+adr^+cpZOkIqEDB#{k>`?1*IP!~7~b4kb|iEKb&p@e6!E_APV{`!RcsV^Q!WW!Y4X~UhOX0csc#>Y#|D^D6-a*8rs'
        ')Jx4vTD;Ev=uw83r?S-iVqg;wH0RG&Anv=<xxk3&MJh^bZ0ZU<F)=+!TLn%T5A@XOA9=~VZuKfIpk_;10EL}lq@dRx<NzzK&8Z=1Z<7+9L<QAVTp-T2w9}xN'
        '^2JlIU5Dva+9@s}-&b3t_`d|#hW_1P7K#GKy{}r<#^oqLQWt?ypmiQ=FXbr14M@L1q~G=7Z$=qzK>Bd;r=g<7+zz8N{K+7Fi_PjDMmFT~%TT%PEz0(xUgVzP'
        ')0XQr=%mgl)2DWidxP^fP2aAcL|9i{QX21J`w`@T!$EDUmIfR!jSg7M2alw*fw+hbZ@Qam7G`12Tj?xs>NW18W6RYct`RjxR&#-{&it&JgB)PJ^%d0fs;!(S'
        'eFQncn#m5(p&$K=s0#2LV9sRO!U|e4w!sD0B3*yI?Ad~Ra1`<G2un~l+9;S?@(OanQRKU;Z6dWH<3(spk+sE97#VmADqfC=^PU~U=X1`-6pYu|u1<V<YP4!r'
        'Ys6A+cR{_|;Vba=HQUoym<XV|fZuK60}#NpA%H%J<JXI%v4IkwT02i-P<oBBT%Y(%ES{?$$mxAVS<bEQjc(v&`hRtG_X>r%l81ii5FPi~q6{xb*PtGtD2bk_'
        '!_0ApM`-uneL5PmxJ8oKfbuE@o%x2@X&C`K=ECpA8Lux;GI}NbZ1n_(o>|(NE>V3eD*%RYx^W1Hs4cOkOK|rs?u``X0Bc=im(xAWkzT~MEqxiP%JfKSw{L$&'
        'KFCJt)Y7ZB3$DdGzS9VWxD!q1fWx?FcL)$$C)?OMl{$w-k{E#ipk`WQH_sVmxFP=cK_jh*)F{LCY0d@Fg{~J}2s`SAG$+9U9KCuZb^JzU_&T`N{p)5ak>q6H'
        'O5-vcT=j)Z)~z9~&KOa~5B*N#jKwu@C1Y3Zd)Q$gX8Sz2<MyFo4J9M>+PF<xl-*C|j$cG?%cXSTOwA&y-|HN37{T~*6qp31T?Nh9q!M)M3&e0c=N|~^eMVW{'
        'j&3u4sNW3X>7TbmBV;1O(^r1$XOIJ|x1L<TlR1JM@RgJ;s+1rHn9CLoZGURU?N2oYx!@?;@s<)f|2c0DT$|wRwz;G2FT-{Sva~249L;mK6qN;-S*2Wb!ERZG'
        'Pa#|Bgrf<M@9c5+2Lze>6l5elkd4v<#O>aaID%3r=N%1Ye|naFAH<WNUC{roe2=R4whup7kOK}U0lP3LC=816_E+NB=LkyS6cDN^?Ly#z6tIO^u1^66EN5G$'
        'b7VwWZYb_v8bQ^U^7BYhwi{}@9dfmjVfwZ$chlAVYGnHk&^<J+vR)fsq6{xb7al+4x^Vc`Fkioj&`vyX%}!Mcg|}i0Z!<AJJxNlj!=5EP^ZJ4F)}jp0N7uX`'
        'AmcW@m<Dg3F|s>xK`oh`mRAjOfECn|*B&)yeY3cro88#qLSu(kF}<~dd|<5X?AHH1RI80HsC9a~;99h^E$jep+Nj0>tRCcm!>DH){yPf)-4^~EHOC`qY2om1'
        'SOB(L75h2<uPDp)@n0s4|9Y@bT#2MKT%YAsDKx{&kSN0qSx!wfs9RQ;;jn@YNA41`JF9CME4iDk?qI=1<^t>1()DZ4W{Wa?=ogve`c=`Vbs`dF`aHPT`Vp>2'
        'yp^tg-CE62cIz)WretQla2yfER+sw4u1$@))HWPHB*+1Wag1*|TZDP?Ir?b=k3OX28uZgrl-=#<BJ)Sz998PGo{LN+=QJ1SzCH4Qpw*3YWvK=^z?!;~Yj`zF'
        'kOQo#J6#65mmcJTqw#(l_XHI$#8$iz|3h#k$lcL2fd_U#cf-!AUx=O6JmBtDL<qp2X=G=~46@&P4cH77<{l(T904(?B?L2`sa}dQa^rpZ?oztk#sH)rX+-|B'
        'dpqD-+`DlA00A}(kb;aq41T>YeybAXg2VN#Z374Nu!gaPl{&M1!BLRIso#Pr(5jKCA4xxMz$sKn&C_qfswK>FLs7RZxb-g=L#3-n*>0%n)@fMqiI-eXchl9)'
        '>IDZekyK<IdWrlMWq3Kd(*EJ5!<|2d8qXre_u&C*w|NbS?$Z|B$6|7jNy2$h6B!QRR<&4UroQkb-Mj(`_nFqg5oRVoU9ij(f%DS^&}>V(Kx&{H*CDJP<Nzy}'
        '&uHp68^?~blp5p%Ye5f9+DW_k>gTOggI7Usx*(m67tqY<GVXfKJ;(uv5zlVmGNXaZY#cgcwlqoFaWDqL)?QQ7H>CC`!}U17X3@(9FM#vgj51u0^Ls%FPFIg3'
        'H0rz=M@uXx16Qf)2hJq7DBI`3t@aP!Tu?qg^jcz6)-gv*3{r11{Nj495_6n-xukTy(n6W3r?Fg8J73;HNyOJKlhmbPRzEv!(lXcLZn(N%gIMRSVm&eSV^^3;'
        'YMCUYQz88tPgEE6N1uf^YM7G?igl(YrXJ(~Yc7WdjEwU|RZ@@x%()y|a+Qr+u10e|1J~l)?J@+UqqW1ho2teZB05zya`HgB-jnuyMxBGBnAcZEOFA*N&m0jc'
        's3x;e%X+E%86&kQyA8<>UiGF%e8dKx&TMP4Lv3eh0k6UQYw@mg8Mn6}2ONgIz9jv*h^_lf($9i}whOMeZ0fm`Qbv^JhLlGNOnEMh<TSAMZPgZKJGY*x=VoQC'
        'UcAM2ZSSfiSiSGGwgt6%pGg8*u#%fHZ!5$Xxan#RvOJl!5XuW~Ol8>2B%*wf&VFMelQT-?vKY%c#2NEU5>105iBMR;FkPR+4969{3j5N?@UGurTzFGPxwt^N'
        'EtqWp%r+aECyHR_;)3XQ<A$h^C&qP_Y2+XuSSxw8q5fUFnAGJ}zDy;rxIi7>r9eHGAO{?VJiECwBnv)l{3IDfeo`ihXW=-&W2;C_QHC2b9DxBa>ARR=hU+t&'
        '(a;y4MZW`}L>c~MG8~J|>Yi1$=${)zz<Z0beIDG~{it9G&$$}fw>6{ehG`w#T?+@SWayDSkCT<FODgBg$tn`$fWx8OdEZ@|K@K<^(!G1rl_`~&8>d+Z3mO$^'
        'f|jnIsU7ZytJ`#tZ{8b^mL@AlS&lP$C>sLjs70?B*eCJ6H<#SSmxL-a1v$X_;7w4>n#N*QZ9xvOmN0TfqLJ0sou3kQ2Fyi_f{GZ$Sj1qmQ=3bYv)k@A(Rw%I'
        '#ATT!$OlK0ogF>1A$n#rcC(^9a5U}NuJ{DxOyi<k>h7n^Q4d4;?!Zbi2}8dv;r9Ut<S5J48E=8QX`-L89K0#(++DE#_Q-=1Z(L?7-sWG6_;*w00RGwHUMW!y'
        'I1K!E4g884_%(j(StjXc!L$$FeS>tewvkP=T%Y#ccU)niPhHcV%%S?sk<T(!wTHgUk!N+cUEQ^XW$j#O#EsT+l;Jqhfpu+s+zp*dVvajJz|Bq`Ga-3Q<M7>J'
        'o_Ugj7Szit=#ek#md0vPcH;sUdg7%`JqvgDK72a!)ah!Dc23EVaSs>O<5zBrcRs7-5x1b^>4Il`Cv9a#Ilu~P8(<|h8!KtH5##`CHLDDyhJTruwVhP);-*cH'
        'TE?!fyHH)%CW$<Yy9chtdE2ow@DME9L(ppua=>A{x7!SY3fsm6zcO`#Gf6!R0)R<mY3CVbxFP;m)Xg1+)s{8NaD93=AuUnA0c(^TWw;@|E15Q3Eop__ahTnt'
        'r$kF6NyQ0F=q9A8B%Io`28k*y%J_M3WBH>#O@aFzam8}`V0`Y=^c7_}EM*|Bxh$B*i?<#$(e5X6#V?|_<x;Y7W@8eU8s+6uyV<630KI+<tc>MS!trKfHs+9t'
        'kVFDu;WG1Hyy<VZwlyp0!7H#}o2P!iNs}ncarvsNceqI^`mqBZ{a%tws=9sf8ycy!y>~>NAW1GM>#k9QYF23(>lINh_)2P4Q*w|4%r&ctw%N{VoIr>=1BbEh'
        'mXi$5z%-tL<Zb`8sqK!5iTbrh4`gXA$OlI=+-(b|ftPUi3x{1m+-57uBh_{0rllNYzxf#eblh2t{Tm_><cLMWx%z>0)AS4e3UTv~WS5M`Iqy%&+X2_6KF$sp'
        '66Aox8PG28FDUP~-ThIRSs+I+66U|MCKQa+>q=289wfm?nE$o`hY{5ctj^@)3P~<fEK&>lqDLNKUtQhOm<3s$rG-jD3rQ{#S>7w^S`NL)L@!Z><4hOfn~K+;'
        's12_~{WuX1ShuC;fqBzz6oY1R?}ek7SfMIzZZt0Lm{E4)`es-26PkL?B##kgIIe37-1mbXcfEiRbGBTH3x?a(@=z(y2ITt;a)1@c4^Yt`#))F0KA;pAM7KQw'
        '@CaDXKv_|Tz*x%5h>X1Zg`<U>F}yu+EyUY#k&z3kQ7AgKAQv14d%K!8O6iT|ye>@KLlVk_@gE8+UDySHW^po;ge)YbOo31zSw7VOpfH8>grt-S(^^50Z|S+X'
        'B2k7LlDk!CShtoHcFAFOlOcNpopk;8cDGvHvMg}POKWhnRy|w0=87^M!W+oX61ccolD=k_WJZ||D;W)nrl7~IWW8ugin7~q#|!O_6A@f>soMB<rI=|<b*bJs'
        'cjeXya=>8_x20wQV$!nlk{UI(bCgkW;Sz2<(Q|Q`TdRd5j4DtpW#E0?5;$WdBw19bhlV-GdidT7v24{`^0l2T)I_pSwz5^rJ;(*tn#};O-LSoOV?{Z@TCox2'
        '0kOIuM_q%%IB&~91GivW>-Wjq0axZWyCp|JNuyq#zuBHFCmjiC9!bvD2jCV|+a)Nu2H9`E1Y9<DZcK&-M;o+3eL$4vR&^<>5LINPyP#d)gomgNue0Bp@F5bS'
        'k%K6Cc{|`**zdWuJp~zm82fv3P<!t|E;wA&-9li%R2sub#O}<-6-OHuXTBY>aQlqRd`Zf%F!O~Hp?RrmyN%koA_>F7PDX*m>ynGUo<CcZ?dn#>98mtf>N&W@'
        '|D&r38p!gIQ1?oI+Iy~1hT|k3VcQP-(|VDt)`-!4ctHAXQddx3YvkZEA9#))Zbg9&KXOBV;G@jOm>$KoyatVPp6iM-99MKvSZig$)gGcJWDv91>4M;%ND?z$'
        'VBEH42Y83eMmy}x;?;CPbKcv%vJiKC$n-#U+cE|kI4Rwl$1#;<rVGB?9s_g{vhgO&)Pr1b80l?YAm}ED?HF|G912Mi76!qLCeD_A;*6<<D<nx+nBS}pqd%@;'
        'Z@avo0UvXvnUF+bo4S&r-|5<^WEGA^XikP<VtqQFCATQsVS0y%_9a(Zb|YWlfm8SD-~c&f;b#3#BjVzASuWY^4(1`0XJaa~Ao~xewa(nc9(4c?M|R(#>XwL='
        'yu#55g$11n3p(mB*TT%!7j$-#AP;jU>H=nFaxx1^B^1g=^bS>0^b<Brebhpd$E%Qqi%r)b_DRg-OLECyw&fg9wqC_Z%FICyFz4}-Q4(uY#hXM<Vo5If%r4ZU'
        'iSlG)CC)m$U2tt?v(rUK>#gcVU4bnaaH1ua<dNd|0-jQ9ko|{K9p5c?c@Y!*!jXsUkd}zj``Y!i#2RI{A<2bx4MUR4Jn`8D;rk|eBg%ejlABQh+t|jK&D#Oj'
        'LjE24L1hjxj^K?R<buQ4fBWhK@Y8MBXEBKzg`|!N^FCPH%&UhsF$zf?6Xtya$MIxd*!Y!!$Uv=8wi}B1X+i$RQnM0Q>h7j%d$%P)K@Hfu%6f7hb9Z+k31lLK'
        '*C8KMKXuzvnBkbSBTr}9SrHE~?@LH5L~#L~{nm7jJY^=reBw!}sOZoS)Vizsb+ut;V^lw3HirUR)wAuTM;VTbxd_g*1c6*Kh@$a&b)~o<*liUX)Nofe_UfV>'
        'U`=AObd<++BO`C5ARkz3xHW+q?(P>33!|p#?SpIa-8SZdg2prw@|FZS;4seHR<!Cuh5Th)`Nyo{lB6+V7|0oh0ky`=`PxKTZb<C#jA3s2#BN4eu21Y{MTwn0'
        'mmk#9edP>ed}WE9#b$N4GFz6q=y{mAw<z0TR*T3vrB<GDMhg4pIGcq-#IRZ?dP&ehM7Gr>hxHt`A}+2g)g_g6W?|MI<bcCiW=qTf>mG`2-9rsK0f!;YZi6)<'
        '=QLx3su9;ZmBwk)!h+6hG+shx4qOzHS|l2>X#+Dd^#vW~RJG1>T+l!>HVaZw#L%Ld#CX?SlDDlw4k%(6H=9%@C!@LKaNAN=2T%U)7ml(KdkJ!ZwTeS`!OBtB'
        'z+A`42>E1V`z9xE7hId=?c~A`Gr45rpgB=7wlt4y&sQJ3tQuth;jC|0(?%ujFCrLt83=HcGGV?C)m0j<Yi()V4^7M(Ww<`!--+)(LO|+?(?kq@-39DBr@U=>'
        'JK$Q-?@L3kl7k#@82j&};t?s;ID9)3Gvyr|W;Ud5z;W}XXW~bhZAf?%u5wO&eK$v0u1|RHTkXj7p|0>wYH6FJ5sBLwCBc1Hb?EgmyZ>ibH|!C<=?f8%^&h=6'
        'MNxHz;{*@Fn+k8bx{)J7oVXY+u+Ev4IGLf1q!U?S3y&r%kfN-{uy)~|EsczssmyDVOeEZO0KfMIg)9LpYD?)+mg7n$6hv*1jnXcd4kWV1B0h4{1--g9ZKJHW'
        'CU66E?1rsjSC~Ef>4If94rri!-HZkN7IgxwrCXVZg*cayib~YO*7?9#x*dR!Ji4)p;cox6$bMVJNZ=LR{ld}dYLOrp9LD(DYXEC`#$sNrO!z|*2!-%xRD(_?'
        's%S7*8W)a2D1<+=L-?cDOdQlX9FjmNO6nI>5YzAYoD%lQ4M}}YJd)z_H(cGTg#sc1<#2bw{_!BWpad_CDC1$IpRh%TUbqWcPW~bZ9!VRus+9uuHLT1`@0Lpi'
        '=V>fJD9fdgvty<pVv3QJ(Ssat7}0Dgxk&uqs1r6ykOK|_n;j*$AxdsD4qG;2#H%EgR9Me!i^s{$#ocgidtT6tS%v$pb_*Ady!v65<FXE%F-rxayP{VQ;XU~^'
        'x#VzL78WSzRa-$%E0n}@fceGCFzDH$-Xbo2s>vm%^DgHsiMj^nat_+vzWas4<(%&Af@|}<ozB8UIt#Y9;2Z#3kPnWgds`PYwD_nQM-=7^^1$J|Z+8*UJuoT@'
        'G0`7MFcoIL6G4HZF7!y_LI0XvP_HvNwYWRrTJ*b3{=oZJY|o#R9OQt*AlQ3}`zXvrKsfDv$lyWan56|Wcq&IG6()XVU~a1W2tLtrL*fT_KuMnZjb|guazkCe'
        'G}zJT`fNW<iLzZ?)~|vr@A|%F>+W`|8~4cYA&8PY^^2^T<oim}NJXHo)<)A-sfifU#Rbf6%R3;gt+uRIn0p^8M=`TPEokA9Q)i2^8yEKAR>x6jS6yb0G8`B5'
        'U|dTuuH~s;c-4s&oZ^CApGNPp78eNnb&V7A9AM4f2B_Q&TjgeC337nBfLV}GY%vPO3bUJ0Jb>+X0ta|tT8r53XW&|ZyQ|=$GhnRakClU5a2V=(E3CB6!~i6j'
        'Sh(#gqp8a^^n*E)qb%2>pH&82_oW6uW0WY%^||eWNxfn7$xJKCa!YaxQyl$7{Tl9ut6P>(I5fj@tr)VqRijLYfgVwmDqLValfIrYqwK~7jRvJ-V9`>)0E4*k'
        'rB;_RhI4l=wIBx^4(YxQD5(cI;BaK$;ySbdAsaU!oX-F=$aCaUaW$_L+Ws5n5Ju&wr3xB2+O3Lw^z7xx#w1BA6^$DW_`S1!-l!3^k!y3o@w@p#G-fNtG24_R'
        '$OqPBeu6}H8fUFn)FH5@^7M@_oykgU9yoVb(?itMVvGB&%peaOM!e32Z7NfNBo_%WKim&d)IndE{haOscAPOkQ6^aD04wINKrFEuHFA6NcEGi;?}>Eux(oL6'
        'rX%(~f?RO8z~wugvnrFR#Zk?~i4UGb&MPwUA!%m9#3u_(eAEeFqjoSzl9{lmE3kPZL!aa`1yyvW>x;S-3TEnQiG8};t?t?)!^gr~9mRVi3ej?$;UQ?-I%?f?'
        'HQ&53d5OaX(r;%i0J1AaWXDtnt{l<KnlVicRWkMJxGl<VjOpRlgM?1}P@j11a1GILT+u7|gX3D})KgK3S<H07a8D$QnJz%icYk|l((<MYp7Y(?ol}YOfVGCn'
        '9<Q%`dVAnnfVUG_C`e?%mddXrK`uCq^t?BJ^vsO?B-un90u#<^^@|{~M47HnaVAuf%lQH&F(YE$h%#ND<8(+*>*`6AMx8C?hzDjwR%ivXQ1v9OI-?B7*<FWh'
        'g#i^K_4~buBN)pir}J&t%ob$-;oNR(KWbOoy4BKCkOK|}xLwNv1$kp(V=+rwjia823mZ@<w;F1BQFa>&8yyvN^izj2v%BHyJ{=<7_da-=ylayv%W-Opi1!N?'
        '>?P@Cz==9pEx7>s9Tyb|Wlft<)*^DVT5<vOTNj|w`fQx7Us8fxU`}Z#QjD9n{`4R==v#7u_`6{{RNFDGH0@~yx!^F^cb1rF#Ii;sDaJvmg_LNbQ9@)Vwd{iQ'
        'oYS2dWWPDxVUMI_ZwFk9{C1L|2nL7^2DDLwTyPiyZX4Mk<t?_9cMRerVk0T2LHK`xsic-muenEAu805kO(-~iigVps&=$lLWxKw%Svwp+RdcioQ&*{RB-9Er'
        'eBl;`H2r}6h_W2R{SGfWDsXi5J#TeI8IJi2NK*l!yX4D1y%^TS1=9NRv#7dpjiehVP#Bc91EhqRjWI2X=F$`Gl4qu%LL<q>!CKzL61e(zeG(CDalvoC1f`Zn'
        'kOQm`et{%ri7}0pAP1O>SP2c<q!PaNpcNNvvn8p4RDK$(c(Q^Va2Vrk13v2A7Gv|a2s8GPw6kCcfE*pkq7MNQWw{}#5xmb<J#92rnC1GUX29m<Z2E3>nBh+*'
        'sj=9s?$#h`LQfOs?&_*VrB*FSvRR0nAaKorVT7KzroB~{EY5TEpsXP44<~cp(h)Vt0f!^{RudWIHX|Dec`e8RhXebzMTMp>#5{h{nW=r_^y%Oh@058XXVTpb'
        'SNG=->AVdLXbls^Davx3(<9FLfR^vLNe7D6ix}{lOAfPRpdwC=ag7;smuG7($;^(HgqT@I8T2(~kPEEkj9igcWVJo}lUdMcF8R$i@(pkicE4~G{rI1PYtx;L'
        '3pzLi-F60AlOP8i&U&^E09~wZ>|!yO;WUzT+E7cUT~HZVXqhST_IDS^=S$5JqHbdAF3@k|fCkFB%~s8=c?CJ(Faq4Be&7TQV@1C+D|~}P&x9T9N$X(OFtZIw'
        'Pa3?T4639|BPnM!_`x9^P4uHzJ<M`_VHdAMSb8?vYVL-s`<5uacR}&Js|}}a_|X}T;XT~b3=P*etYk6A3`x3C&~RvXq#R-+sYWe0QC?{}X}PZ`!*M;QsrOUo'
        'b%A2s(W73XOviN`tdQ1W5pUo~UVvuCoJ2~}bb)T3Z7bpuzcyVE+!nfny2Y^7Ey{@c{MOv1fVNdJYK9Sa7`Ewx=eCqQZ~~U?1k@FE1+0~;1{itGM#wAK-2vAE'
        '+wBPerMqPm%OXmN=p1ku;O;uNsD5o6u5Q%oB}p%=saHCRUKe=e8D+U1`>X+(N=;q8nIch^>oeL36Fa?V)}T&aEKb7;C3Z5f?72FlZQ0#$b(;#+DO(c*D{ouT'
        'dMH({DARG6htoE*>$Q?H`skHN%vvs0jHe+9+?Go*!&xySw;%@`j_cb551`v&L${;!AO{={?>lhU5xDEd-A>Gf-JK+u25Wjy7j&p2eIDK2aBXi^;Oso!X`>JI'
        'nK^CINrGu`guKI0uh)XDi}&L7<dVra&lnO{x%K3d&}?740+xA7X+|P)8$mv>)-)#IWXxsc<jo)lSZf*ukyA^t)-;y43$9Iewr2p;wWh7E)p7}Pz~Pi<H*Ack'
        'smWO0Z@lVu&o01cdksMLV_az~#8vh^y8xiA1Hcg|wi6&ka&pfuIB1&yfk-gc7m-c7j0A<#;Y8IgsGO@8iB3^g>ydvMgSXB;j~QjT0r}$<e?zYx#aw#QNlIy`'
        'yjd4I>iVr;WyM`_b#b#mVZb`PWl=4Lt9zGN5FNFxrn<1vW{NT#<9j5a(O@~dsgHUS=Ih2$&8i7*DTdN``e(iND8tLq4egI=xE((0`ZdMWOI|o7T!CvYMuE*~'
        'bwpc4&GTMdpxe{v-Spyu;G88D@(gl-HFc?=j#q7Eyw;;mfVG0tLGIR#lU2P$-G5^R2dz9XZagT`yd7{YzS~V#H#A*sy96W51&5K|ZlNb)r)A^n4=VN{$;Bb;'
        'GvT7E-R6_W)cgjh`Am{lC+Wor-enC78G7BcIl@fWCwEgIGcV~0YSbi$q!@>@J2-1r_1Rr>H(cGbLAA=3p*mtxr*}2gD9drEM-+|HP}Q#KOE|>kUcI{H^S<)u'
        'd8Qx-9FA?iX--cq$N`5V+)h9O?J`Zv%FtpW9FA}rE^DRE6N9hG-Eeh-64CEPFheVH%(jzc(}r3w&M<aRnN^ME0%*6_y&*zovl22T$_Li8maKt3Q<MX&No|3|'
        'jFQ6jLVI%oe7<L(5cj$D?h^904*@`aVnlvD$^lm7hnVR`V)|gd0^KF{KauuEcL4yt#H6}LkOL0q`n$p=s%sjx7ns!!j(!%#z8TIT<{627N$Ob;`$E=6Zb^@Q'
        '!z|a=w`#}rExk;1TTzx9>RW<%8%=GvjO=c>x`l-dAJA~UU|KH{Wq3cjv;M(wICN&%_tKePoTH#sp_<Z!i~ZEEdd?DMcsaVI`%$ABDri-;<+Y6{%W+YoV2V<Q'
        'Wh^y2YcbQ<>4IUN2!@|7K*m=)h)PhIE_i0!yZ||TwdL?NMLFPWsp2pvtfmXR*)nvHfLLDf`w#kb0Xkb3G;j!Zzi@cwn2C8vDoQv2%H%D;S-D1;t_S!Nue!Uy'
        'PR>C3e<X=AT@UfGWa?Doz0rre;p*aj#^Ys`rUqRy@ws0vxsC6(hg>Ac0f%#(E#w15dt>vGI#s@0Qk`A2%P87qWB)c0=^BG0sDo2{sF&Q;L$#Ut;t!I#3QF+@'
        '4t53^{My_tSNCfs94>`C+^#NKmolO($4Op=1LUxRsjpcVUaT9*1=H?g9TL(>Mj@R{-0d@x3%K1aIYjB5Q9)vsC>L1MJ3;B47}L9)^6>V-)p*x;zgro+I_JnP'
        '5r3zug+#S%XF#GHU<JNpC7CwG+X2@CfGuGIM1#?cd)}fPa2N;p=6;2#pFBv?DpTLS*EhHdQ(9$^q*WjWOvv(uo4MP*$-}C*8D+Vp)B`7T^tqnQ<!-sQv|o~1'
        'A3o=%-w9BoEbm8`IzO5>MW1{Q{orAk;p6BkXVl02Y<3D{qYaXx44kknNIXfetHPwI43ePC)X!QLeL-WED9dqTUtzN<b>7g?B(A#}#Rb4@tJgprx!J^#OOJAZ'
        '6~k8GfNFF=OF<4WXYy>uLSNn<xHh=&WO0$Eh_S54WGv`ha5&6wb9q7P&@zq6GE7`g64t;$0PhCSFL<3y@xZ|m*1*8NU|_%W_%_UPJ+Qwox<b>{+1yGk%Jgpp'
        '+LJ^z;I{HIQ0q!Bg)58rz*m=?X4kesT^plhRFM6LbDM3g7PKpdk(WwbfHA5|isOs&R+s}0$GB~=x+9r^Ze!{!YMgJJmJQ7CC)@#4)t&oVrn}|pUd@7gpP=Q2'
        'akCa?`8vAL`ardM7QGZWZ<c&C7dXG8rBy^rGwKPXQiFV8ee*JU^Rn^Ho3jVGz?|H(#}TrYq{s7tHM^IALf<g1y&Uex;A-ISJD5}|kET1iOYGm4c!0b_G0ICY'
        'OWoZC0_-G)kiwAd4y+vHfWt_@m#|Z)C6B@3Y{AYRB(Ca3^_W@<gQTwkwHEr|>1#+HQI=cKFWd*S^yoK78E&a`^+j9ptF3fdELXR4hMJ|KPk5-J=sLs4(G{P#'
        'ee>DylJ#GldC5uo8U+fApp#xBYuO}m4Or5^I`GoH$1sSN*P|PqA9guI%jE(OZC3~Re8(lq^mcTY^MmP7O6JnIm4Mme$(%TtF4)bNY&=$w{nqrQf)0JPHR!dw'
        '{df+rrZ40JATtL!z+A%^V9<7C<IGL+_Q18!Zd=R~z}CuQqiaoOS$n#GyzMQRXa;e%FEV#?IS7)pMH(b+lnUvZYCiT%Bg%Ar{GV{mXRcYF-Lxpn^=aLG#hph|'
        'T2y-S;?(a^ej`{*PET5C$=z^$)gBe>N=20Pf$#Z_#{Ri}L+n>9mz4HtsOXL5lG$##Dj>v7>tJQn*FPNKc8p}yyH2)t)vQr2I2`D9bRDz}pj+GblUV4OBykm3'
        ';u)~SQ}iXC>TkKWStoG)(aNx6q1VhUCCc)3bjj~S$b*`>L%;WpxB_P;7f`=@^N?s_GEx-N2y%h>&C4ja%eKh3h#Q_~azXjqQ;-p3DI1qTB_dZ_=L2hsU*HNv'
        ';||0&tG5fT2L8TF5KH3WpP5}k|8_7FlzW?T9*cPkvI_!m7M5%!$N`6efbV3g3}X5}h12qZeO<_4h+G6YIhryU`gXiDLCxIA%=Jf;q$z`-@9s)Hd~m(6N?K8d'
        'Tk2dR(I^bEy1V7-jt*Su-mzA;UQ(u)D9eXorMuAfdsA1sPmat8+-zJkY+)4rL<+NxKS?qpP(=tXK*~#9&gslTzRvP?bjR<bv>ra~d8vciB$BRYaltT8qmVy~'
        '3zTuz$gDHS0agsp=ByBfMP~6qHrqTFa8``k@TCrK4_u3IwiT@j25)x1aCr1uf?RMI>g?*8X#UJt)Em@>21#88#r~BrXB87S8VdeYj89URLBW6F?XLR$hhs^U'
        '<@)UAzU&OKu3lY+xe#ZP)Mapb!`p|`#Q&n}OV@A=18NC&bw(?dh;*w<UbkhZ0<1HvYS1Of0f(P>-=0NZDaZkbANn2CnF#7kWAkn>Yk3@v6<FRV_{rCEQ)P&|'
        '<?4<N+=0}ferzj|1$&ah%7FAtUhy_BVvDl5;JRIQ57T>NexHa-FlKW>cste#5>`uA9}uT9W^;jh-r}LN63ZOj<<WPpa!3hsfED{Jkl`<5g1^Mu0oMk<CsOC_'
        'E)md~s!(Q-1CA$s&V^p4;Kbx;j9~OvCvO!_in7~){-E51Ve==o!oyM+frXBWN}6NpwN;k8<?53Dg8Bn+5>3?Ke3let`B3lo9u<m7Hhlw|S;OXtZNUA$1?RQ~'
        '(gIT<eUijB(EHXGv3lP`qAYJm*S$W<>L3A8QqgaPA!hc|C6+%CFgslW`fj}|+U{yg=$Wa^^a<?V<oo6AfolW&?g%V&29|aBFv<sqL;be0RS|EY+I%pXdXbZ)'
        'wtyo56pYNP#UeeD+`_`aFBxd)JAZxZUB}t3N4c{?1wlPup%Xi}%LU~6zWc(QK3pzXce~UaIH0F5BCW%7z~KjP_vmNz=x1Z#V`|1O&eT25^`!99dr3LUa(%8h'
        '7A$P&wNpED0%wt??h#W<%A`%*=bobszX0|t95+KH9lg-PIW49=bt}1GyB%2tZGAM#%$%RP7UTnKo|6aaUXNm3juCYZta*+gVNI!4(h@P>UD+k#Ictm7C<j=9'
        'ADg=8?|^ILpELANImiLW<DmDb4skqjk;bnfTOFc5Lno7&?=RN)b%m5|s5DUYGJ~bNo35>N!p*<;B}v|DkX2Tc=|jExcS519sUF51In40+O)UOhq@i<xSx#b#'
        'YJ^!{sXIT_30_q$KO|b-^b6hbZtqJocTgsp*S}rGC6YV0Fk1_9fEmrPm%a7n?SX5fo4bT8k&~=*!QnW!Tm6Y#u#6J2i}?nUW^XUNfepTaLqB{wqf9qI+uiWR'
        'BWSBec&m;m)Ai8yzW4;S^7WA~?yEl;aC`Bct1j5qSt+qbIp8qF-Ri}IrscHtEE}_qUtN&ycJvy|Uku|`oH2tOaQLm?!o3RSk9NOs^b*J<vXvHT<2}msI;5@S'
        'u73XNT<(^utJjFEBnb*fHhps6qYS^0=QKEdf-sJL<T?{)PFHimwL78;>ReV^hPQ}%8>_kC+iloK%h1HQ3@vA7mfKu_?k>eca`DS77hi*XU`}&8A~JMixrewK'
        'a&?!;=i9w(M47$ST>_wY3ebZba6Aw?dtfmO{ewf|fGrLT|MdI6bDmL_>)~H+sK(XR0xT;>*=<389nK!lSfVOv4iynqCxpFvp6aM6%J8XP1-UC)KN?8U<9%jw'
        'OB%q1hF4+(H$~Z9)hpmy#@is&tei4Rl;usm<#!G!D6w$oVy8*)iH*+O`?omrhj7bp-f1>H>e}E3ZpUH&bkWn`ji9XQ0%M$k98pVVO&2t?Q%go-$;PZc>I8f('
        'SY9N1d*E7lv)glz#;}ZsVD=~%Oyd%~Jdg{9RXLtn-6f45qX@X5+KME7@19EC;!Gdo0GMHBllAOO>azDm8a^IaGaN$vtj_Az2s`hF<OXj(Q-AZ!9KKjCxy{p%'
        'TUpB`!PzQDg6j1$E_?4Y$N`66`K<#6aKNxhXO1Wb9DeL~&HId+_eRKDGw<0ii8Oi*^L)W`7+Ig^Pj}0;y$iVSGQ+KC`Zb?K{Y0hR7t$Qa(u2xsdSZUAwERwa'
        ')U6L5ebf6aHOK|lCr=P%O^lqiEIrBx<|G$wyU*D=fX~|wsPus~%asI69Y(D+9{4ROy9B<i<_=(RbQ^)A*6QtmYvbRJ!-6O*#!^p^{m0|r_7WhmJ)_p%$V4b0'
        'oSHXGe4+Zx?pMBKb4zKr0s3V)ah~+jvQc&$pr1&lEq~6vx?8TUY~y|3a1U@&b2UaAQI=2jLc9XgoT4_oWaeS#3?Sou-+0A)U3$w`l;usm^K;-1_EhKeZH*|)'
        'yMEty&4{2QhUAvWMMb8k|34ISmBw4KEV*+#B*=a{mL;<nX7%>KwE^CH2jr?P$OY554=tm8XxX?AtyU(oC(WHhah-yBiWu(fAkwF@Zk*|c*e4y?zJvV-VqdBy'
        '%62`xzc0S=Na(AFeRd1JM-3c(3STm@gjrqS{dV>kRBwi@dQ;X6a=_uI&RILMj35Ube(-i`L#Ub2%>CO=y#AcwYn<iQO5|xLakpGuzs|6vLzB@<QC43-`jDqJ'
        'P^7E+5}ptNesh60Tee05e3jiV9A;>@6yyVQl9L2=u#KbFsY{R#%vla1Ze=5Lt0iLRs=K`TzUx8?^9*#CEN?5k1D=9uq^`;EcEGi<?}-%qx=#pnZrnCzzRQ_B'
        'hS+DI{^gKJ?8BNnhS+B!u&dXM&ZW9ruC8vv&A$~g)b*vEDPfjR^-i=3=Wh-4)X8k(aRzYlHmF5xUut(^5G`-|&A(+pN^;ZdiAj{@UBCCSW|Y)Q*JpQ`NynQm'
        '5$%Z}n&}hRoZEM;dVAp70Jp2<p>0Ubx(#VckPoJDBNXaj8XK5(FzFkl@k`7{Y$)1`UOHK=rbe_~5Ap7cFtCNS^owt$MA@zfc`c!^*VOq;WxjgL1>-qyznUw^'
        '0nNDojJ^1lIg_+p5Z{irf-1VxSkWzoNJGz@8AP1wTzL7^s8^&#S*}lYhQL%uucX%6a<^Px#DkQLR(Q1>-ri5;C%4{ssTJ-0tkxSpgM45``x%WPX6qPYPBq8}'
        'R<xgybbK~S$M?ibdvkVq_ctzRzyqxt;ZF{7fEE6*^@G>)cEHt9z`5|j%zZLzCJP5bVpAhkcgwXkpG!MHg;(NUr9_!N)r*qq7__cNB`%Io8os`T9iSzX2GO8E'
        '_JviqEwpW!NrPx`2WS=Ed~r=-mUsRByHcQro?$mkYCLvQE<ORxJEm7}4_y1YZ>w4$yXm&%rp^)MfMr|_LY5X|&Y@<~EY5}NkGl6V4UG(@$Ux@I;#}H)S(*DU'
        'XO!uBSl1K6H(hObqXzoQ>E1t`?U%^pYf;_PY1!xM0`9i$YT$sGj8QJi0o}L@4y}2%Zh6iv>JAL!D!78S;T7XHyexy6(vnsJ!X#(G^iD51QCoJmTwlF|oCUZJ'
        'r>f)KAi~?`g6?+hi-Fn~!&<gnK|ZiveSz`M8US;jK|ZkNd2}VoUZakIHPa)nz-D%Ey36D5+rg>J-2qp}0ACzT&GiSTi;2s-P<p~JkxR|`So1hI{#RNXV-$D8'
        ')dfC8+o=<^Z}feuT4t2tOT8&$LAsJU)1S;MPMXCj>K5(pSH5iLiZqF{;5mnO8^j}9nB`r)0_i>thfH*w)$LS9KOOcZQMM1m7Qg|gkg^!I020OF^K=R3PpGOl'
        'ePX&Zo-5uCxHh(Lb)`U6Z`i7Ojkg9->40V24KP7cJB`~B2J-<VjUhE$)>^Q6FM2h(5oP+YEWn%01$bd!T@UIz6w(`dQTVZ<4A+Btn7>Zv9PZ*Pw_G6o)0j8T'
        '%LUhOpLh`CrY*)*;vS^DT;Tn#a$8X4*4Vg8sRj99Sl8bbFmGInapbx(MFfR3fCV#LtQ%XCKEuuKma7Z5a0v>m<+P%%VexLhBo}PA6UnYfB)i6M|B~ba@^)L`'
        'P>wgP6iuRpoFo^tw@vfF-0iT9-S!rB2&`!yeH&sXVnE3*kH7Eqc_nISOZJHYo+!8y8(1QoYTr|<>kDb-499-n>@{;ufRM(nAXN+ReKY8cq$tCedPzWrf{|I@'
        'qHaWi1>sB}VR>}C52WZ-^j4VVUA+nAJ{Ltr%u@91Jc%-W7`A{Vfm^`z(-)aId?m#tqCJhWmK2|`w#Bpn(S8XyV=({P=;mG2YP|%xU>U{XJ0RwE8!uOc`Sy_}'
        '&$@mSl3c*F9kF!Eh_ZcHHed;L16Gc*T@P)0L!W&tefKKtz+0egfg9iS(3bexR~KZved<8<zE9&4h!W(0Zd?L^6l0Bov9qKg2Mp`}tBUp@)MahpFw-2)^c7C<'
        'GI8;r%;avlzId0RG(I9B*SN7;X)ZB-w+5=AHBd%=QmH-22Ueg@)|cp|1UbM8^U3-W!ff7jmsf8a`@jh>E<V(1#_}9s4gML?RI`<*+J?6au73Z&o?6f4@JAXx'
        '`uf73#cXwv2N70UFSON9+Brj_;Y+O%F9LIWeMxr_^#z18gmXb18z#7=>(#MGl;vHmjy(&U!Aa`F-epEvJ`9V1aPy`&!y+Iez@I+v`V(nkOqb_<i)$L%2hfbf'
        'q*{Vpu#Cdk6(o4omfs1rmP;DKz-w?S9KbUuhNcx}yB^>4f}-8TP3x`B(ZfcB6lJ*q;J^yLbnhh?7w`LW!8guJaQX;xKsTzu4^YS+wnFwG?z5KVf_8R#N+_AP'
        '@{x-WuYci8B4C&g1%tEU{xeJXg+$3mFn_fHyS7O`g2ub}CAq};T>~eh22QrFf{`E}m;tXK(u&wfE1gI~FUckF`;H>WBHn}S^7J_)exi=1&H+{gP(eSV+WHw|'
        '5}Ejg!_0=F(Y-?0ucxoHFvFKxGJ5yOUxWH{i!%H|o#!d70x2XqI@F5mP(Z7yIoaBk2t>=fS|xYD6|dPqP-9lH3yF=6cL4}2V~=8BB@zRBae3T!WDUgCFqZOK'
        'kOPiCa$9T%pv|yBo56hMNu1mZn=oMCZdSwTpHa3OKn<j(uBPYYh8b=EHBehXKY1j*Mj8HeK+VNBuDW0vXURO`+)b%2&}KJDkLHe&k&q`d$OYqTS%pz^kO!t!'
        '4?h)j4T>?;Gm$Q7F9O8)ST1&{Lw#GsC$PDIoLvJ0?Q)*ox)7oU`M`PscBK1<qI5R)u~v`^tmzJUBBh7~Il!FmkQG%r@ge9gFW~kBfFRJy7a{Lljsb&H%ZC*%'
        'sGDt=$H{rQTdpp43|Ps9l)a|sZ=@*0FWh>>R~n5aAj*`=EhJtp=4e8+6Usm@BvvkDXbDsZ)|WFYQ%t6iSh;v90B+V?*lY@y0?aVmr&<_#K$6BKddiNo|LL9+'
        'M~%vKiD=IC4dSY|GF<|jH$g82IpBDJ^M$pU+QcGJk}pW&SJ=eLdP)2eWxC<zOK`tuF8ZoQkFs2kXbT*<Dtbga!%n*a(RR4UTm8X_6`bV)XrIR5O<69eb|;>N'
        '25+($#j{3`3x-)5dm<{PQ4l`m66AwvmBvmG?IokE3~>aflK9w5&Be=8pWqR3UQI3_$6p(MjvyacFF-~TdfBL<H;BSgHMzi^Eo%wLDwSm{<M$v3nDZSpk7FLk'
        ';X$FAU7o-#Z3`TMVLJk?5Ubf$I8_fkgSvRa$;sVrb+KbYhAx8sMf6qt8D;o|OJDKYPx!?RiUUN;In-n*A=fY|d#XztW%ek`he0eh7pM{5^cvwa%Jiw$ik*1e'
        'QZEtSCy$a`i_63QG_w3!TweEWe;$C_W)zO||N2+I^4nrQU?^1M-a95st&$k&_|cni-uS}mGpvwZqiol|dgFqYRMjggttiX&xNaxM_aGOS^tJ3BWw-^`;T0&&'
        'n~-zysjDuqZp%pqFWs`ebag~IU|0pRxxsFh7UY0w)C$gMt~yt%3yAXgmBY!#$qmlq^@5Rw*v+WTCDiRW*@%xkZG7aJQ;-X+XqP;GS#l3@fEn$Q$1n3D7Baib'
        '_1`jAKq0f+3YoR^AO~23V9uzinWs@Gni&H~%w*KiJ13~9rm5ckC(Hrd%3>x%+7f0hs=3LTTE6FybfKD99Wd-qeZI58EFT8ZU`WGH`V^Piw<l3_3$z?A`D{ba'
        '#3$nX>GHn$M)@Ko$N|USIbVuy9?WY`Vrjy|pA&DDb8kJ$a(#3^19DW^!U^60Fa4-dhFhZhf}CV^jLU-v>X%D!cb+pPu0E;DCB|<bd{EaJMv79JK@ON!#oUA{'
        'TgfUJNX%*)ho*=jZh?wo`V|Q>a+Kx6Aeaj!mGnC=2XXILOD;ivSI|XbvBvi0SS!c{R;=5B(nPljO%&pOkd}O+zV9#=Q)#1Rmxs^S0nFuZItPreMJ|`fQfwTS'
        'B2<>!EmD8L{D#msqYS@r`yqP+7PbtSzY!DMMq()<>PEq(%%yJRoe@%$<-;HyJ9)Lt#^mHS5=pT_K`mI(>xKnr#2{aMuDSEjJ+q+INK`HO?H6v`=g{SMjYHMK'
        '!L6cFUY+{Zg+v){2yPdK><uemc;$>%U1FQ_Z70%lTXhL>{t}`q$OY4=q1ZrT+q!WLOb>FvvI;1o(c^3!JuXyuPZH9^3Zk%!v-DaU#If7fT%!Gsrh-0xwtf6j'
        'W{?Z4=N}Co8|RKoTR{#mgI>1KQY9XN?sEOT<ujRuox!Q?iGB;9VOL0-?w0FQzM-z{7`R%U+0G$xwcw~Vr04B^<%^D5Hxg3|3rQ}fkYtate5%#d&af1cRd8Kr'
        '*YEsX(yCFWFSVLl8K{`oFYI>)3YsMoQ@rW&vTw=wKwqkek&2$Y9dPvn@15l{UwRTr4c+@uCa<2`Mvt=GaP1p<>-E&sk|fG-1FVrcp>U>NP=wf|T`s8RY3K~J'
        '<pOQ|)dXjd3#L&_ZGm)t4P!ww>H;jQl3GG%Alc49%|xw*PGYKIDM47zo1%yKywl&4OQiQ5N$4#HIly}QCvd<t&SVfPx;^;>eqXpN#Fc10yIg)>mUb&d=1Lb%'
        '&Ic<y3%4^O*IaiNOKZZC7F?7ep)9S=;VNCwlABB|xe;agRLd%zp&4%-P90&EFSV%B8Ib|YhuZK`d2IY%Twb@Qk>T~?^TauiTrwxEJBgtNZ+y$dDt3)CU4P{Z'
        'l#uJ{URB9qh8rTg;1yWv(Id&c)t0@w1omw?10?fH!qvojb&2o3{fm~O9I%XnQUf?(SgSeAbcVyux}YTn8`UG}wZwS6yWU)$duJ&@=Ihsdo_*(HMj?8jyPSP*'
        'A*~wZ0PFkTf#^V=Ut~Sf<>!yZP+G8@vuO1EJcujsI)|zA1l6QEiK&CSw+%1<6Mb^eT=?2aM4bYw8YtKgeTq|vb^Gaa%f08znb(~}*1(@0jUA4q|MX#o8(w&U'
        '5^5Kg*EckPMQqh9mj~W=_@=ZL<bY|F6aeU^P9wZ4K@M0(X_W>B&{{V3Yl#H(!Qm=g&=Z0>`Mv5z6;hPt29SdnAQg4fiYX2}l1rd-F6pEe<N!0+sUWSbwzO6n'
        'ua7gb%dOv{J@D@J94@A#bAUDSp{2jZoximcM-m2!tpEiFq#!k&QuJf@%!i-ER=}Dvu%NrLe&(u1Sw7W+#ua|@-Kgz>97jr&<x8zAa>iu9asxpn5zBXj)U!o~'
        'pW`wzTt9-4XO!WV_pQO5rg~YC%qv-s>hipK4;)1~U>fJC+2AJ30m~?>Ab^4@Moobd<$&XN-*=U_Ftri~Nm>Jj`VRAY{Q|sFd4z@0Tms&<q*FmjryAvCB*+2g'
        '!(V|1YBgrJyfKu~UCzGq1~8_K-WZ(x{^<#73{uk;%Sym^Z`Q!!gF$N9!hIOn?$krYaR;eo+u&J8mJb~0w&E(EEoY8h3{uk;&X)@m4y!o1LzWZUHe<RxZ`%hR'
        'ApDYzDGu|~lbY4=&=1tI)lZnpN>PSe&U{0aoSOA%J&&O=mP=rJ8gnOOxkNW-mAu-59I%X&)oiLlj&i{9d%x{kf;WE{t2&8Ty`Q9pHH3JWkC>+S>Yq#BekPY-'
        'w+;88U0ZDJ+Co$bp2;WZIkWQyFZ#{wa`t_hO4J#&DICm;6I;wiUV(}2<n$~n*2QnUo~1B#6eg)>+2M*y$VJvS=&M8-e&M-;<*S5Jdi_>YCM{<cmplITVEoIU'
        'oz$v^=N&4ej$tU|NR;J<11|${5vzW_Sa_BCSzR7?-)4=>736?roG)Wf7<LJA!11H+yw@)?-#t#N79*UD^E!zvY0c*I>}|h2m@w|P31eBr%(lCHdf&`eS`Tu7'
        '_5CX#uPf7d0+_d-)3~d+hl6jwI`-!oX8BSNU`R(j4E^LuUNg$@3-4ZmFFxwqH9g#GL@Dse>fRvBWg%ih>)y%y#dmJG+;U$X8K#oZTrQV=3v@yGUb4{vE64%I'
        'kG}JsqeZ;^i_^fsp{}6?AZvu`V=hty14cTih}sQm_&lD*N<PoMbKhd|-u;zbj{NrB2YuVpje3bu4luv_Y&~e==+PoIFko#D>PqCS#<@(GyGZ>DD4GcC8hWgk'
        'd)ODh@a$DJ%I$iNQX!^vi&e<RmN)&PD`+_n-mdC$$(@I;@(gmo`Z_rGd6ggs96$Qbk*+asKWX#^tK_2b;-2)CEaIncKChm0YDb(oTHWQ#JD>f;jQN8D^aZLU'
        'HeM5FF%2ixuOTlf!`%=14Yn!D?xkj9?pCv3!BNR&MHznKwQK6Z`U_hPb3uiB;yXWG?zlI|V_tSv{T_aMICr8C@yzn|S}w2L)0n<k%jK!tVtc^SDK?glRtlKs'
        'faAyBxlLVowfmY#C2Xh>nqauo@2Tev-YD%hfBLUi1HPv0^5wS<0If?guJ9&Gpw}dvxQ`(&mdz@05Vs~y0T&X}c3J_~6mav1GW^1&?@${r^T0iC%mx{rz8RQv'
        '`LnaC*Ig}yec`k3+B=`W`{aH1>T=V!Z#-yIim^?}+v=xu!0}J-oZBttqsOV<;@2MPAsgPjO#JlS#ct;>U!ojfKKljGu#1s~otfDUr<ezsNxAZhc|;izrQH`k'
        '{eV?WICx}8>lW|KFP9JQeCbn^1CD=rXAgAZ;m@3s2EO!A4Y{dV8dIX|HeCAi(@dK-%)D8%nzPFX_rCN|4lrN(3?h9l#!7A@9)40y1NLd*YBT-l1(BPfwEM!R'
        'pAg<7!>e8qQabO<SC<dI9We$I#<u;9Ey()gpWXS*tDSiAS?nBm@&}@3R70me^S*ueG2Hpv6X(rp9-N4eUwfhDb#)T$CgroJV*xjuv=-Q}$gFG@a&l^?X+!2j'
        'eC4OhG2g;E(4fz@20atlFPG!~B-j~B<By+u=VxAspk7!RExh<G^T2K5^=%~k81DV;iJ?w}^Y)=oheZS=Fw_Ytox|N4fuL4R#GAZGC&lG!KaH1Os?SIFE?_ZV'
        'dQviX;oS4&zbB8FA>GGr?@v$cPYVg%<9dDKJ$aq@<Sie&eLwvqUiw0UcNf0=pk4aTD_xfCW4H5{C)Vx?3+A8#&V*N9%|I-?=4`1xW_!XM;)qc#gLLrWXNPqh'
        'b^WRm%aw%{;-D}X>d_QuiSLW2efoTD&(mIcW%{ywKKc_O-BuxeeRSq)rp0#NnXkpi>M!-tKmD(N^Z7S_|MKqD&5zIC|6Om-zxxjlzxxl5|HA(37k0DSV)Kui'
        '-@L)$a`7KGQ>6Xk-#jn==IwuXT>9^3%@29`A20pW)}DIlS2x`#l^-{GSH1jWY#gWgew%*f=J(RP`0x*Z^E+@x{}YEYX`I;=-rHyds{Xqhs4U6rA2-b=%^AJy'
        'xT*LdF8gsaSG2thUGe=k6B~K*{MZhj($8=0hyUgM+xy|@e*folFnjSS7JLjt-~W8`_U-BZ!G8DVm($0;^&ItneD?PC^y=o#-Rrl{ZvS+;{g>~5&!-sp{q5^l'
        'Z%=Rj{QfU{cJuDpIgGve>$6Y6?D1c9_v*#z=hONBdG+qu%U{la@0-)lKi>TH;U@q;!^fZE-RUpS{`ltgFF!y2F@F8q-v3uW{Oa2erJqORliz<f<JVE<*HQS>'
        'Z`vcN-~Q1ae(BX8Pj8;RINjd8J$vHq2MK{qx^Vi-IaJ<9yU%~%{qIZn|8qG=zJC5MPPgyw{(L$+?e_IgKmYRX^kHfIkn#J+)y=b)-<|G%lC!5?y|{bz$9qI^'
        '`peDjyYJq-|3)`Ies{L--JgCsy}P^p?&X`;KYe%qL;rOC_jj+(fA9HUoqzLt6CVE3cdvguol(y1dw_ZR&puUV-~Xf^5Y2mR@yoqA-@iQFyuEw=<LTL-PQSdl'
        'dwc%ReE6Fl8F4;;znpeI{~3F|efRA7{SSWrwO8jO^5I|qbocYKKi>TO>wkB8_ovtQzwP_mo1brP@813OpMAn%-@QKu-@U#2>6ahhoBZA1p6xwbd3OF!cdy?6'
        'MBm+>|10mlyLt8EyL)K$?&kdSe)slt^XB$XAAi{MS-pAl?w2>GXXkT!cl#Kdd_FvnZsw!c;L)@3=q1jNCW7;$KbRl=$^7V#=0|^49{pL7k4NRx>G(>1nn$n8'
        'gX_-jKA+Uza$QcpfBZK-`iJuPAL`?OXpjG)KmLdD_#fuue^`(I;cWHef4ct}fG@wYAMcTKZ_j7;{_Q?JJ3pSU-kx9D^If|6@Em-kNq_(5e74W0`q|s_Tk-0}'
        'hd1W;Qu9iyrE-3jMxP)5w%4y--u?0Xsa`yL|0jOD`|0l8qd!;r$B+H}>BpO&&+p%-Uwd}@%bPd%ukHE&zWM8?|3Xbo+PeRr{IS3KK0dt9N6ruP`QiHU^gd9W'
        'f5JzR=l#R;?Cqa!r1ke1(0bYH?TZ&LZ{;*@<fS}+e!Ir4%yBxk`tqEnq)}d`ep~8nd8C!g&3JxVFZ0Oq{I-93xxT-T84rK$sh)0bZ<pMZ-sCpF=r=D{JO3pw'
        'UgX>7^(NJpQkK<oFZp&zA7$OP^UsiPZ(E(G^!cxS`})Uolza3yzw9^jCZ{p-&G|=|<E7lbIR6Lc&DrN8=eACAdOmN?zt~SNUiSI?=EaLtUaq`ad+{>geEyr?'
        'oc?@w`rF5@DDyPR`G-!Y7v=oJzkEJlv?X1ZtW<M4wYky@xfy3m&e864TSW3$<NTd(UOvBl`TawjesOyEdmke1-~T`V^*{a}|L#BjzyIzZ{<r_?hadj&Km1Ss'
        '_;3IFfA}B&@4x%s|C=9v_`84qKmXmo`5*q_-~6|K|G)fSKm72YpZ|OE!w-M|fBxIQ`(OXN4}a{3A5wev!5hE-`L9e*T>q1OJZ-0E@8iPVM_lmn#~kyv^wnjg'
        '+vn1&ygZ-VvkU9GKk&D=GtGKCy43Sgxw(~ebGG97i+cXi<z+sf%=G=o0Qeauy}0@L-LH<skR;E~f8UGS)9vX-UW}J7ZrAhm;^oUxPN(xXI-l6{Z^=b&@~OS7'
        '?Zw$cQ>66MO}Ul&a3nrn<`1Cf@qgmBzC4ZgGM(madU<-@&wu#kdVYG5rJhf3zd2u$7pI!$cz!c((kb24+jct5GV&Pb^D`c<$;GRG{~P}F=5+J^-+qF%-@iH^'
        ')7L+r|K#1j`hfjjzj=0ZMi+lQN7rYkznpG=`3Nr`L%{d2@BUKWzCItBn?K&enfn8OZ_VS+{m*{&YJB*uzyB9+&wt-z*!k%<+&kvkZ=%=DqxIpL8g16q>-mwo'
        'KLMXI-0#n?;Opmi&we`JlOG>2<RAX#@muofzxvb7&p)5x)wA;tclYw{^MCn0BKoKQ<otjBKZSfjoB'
    ),
    'solutions/I002/small_all_five_scenarios.json': (
        'c-rlqOK&U5b;tJx{2c_XCvv?X`4riY21K*jyqC5_DI|4gu8k~`Y+~er0NENr953R9fgtN3$d}1HK1Pb9B(}O(6uWq;*u{Gc+cRP}n_YdXtIqk?sq_2I&wqAx'
        'b-ipBpJsJ4svnlC>p#CzgpjW`2b%95n|jquMvu+Bx|{vl{oA+IY&DyI7~Rk2Ppf9>PUnUiO>eX$&;L=|FE4BNrN!)Fea_eGPp+<hv;9ZwpgTstdj0fq@i4B&'
        'v%A^qvpYa;*zQpC-Ktr*n;1P-%VjhF&@9&1WtuV5K54eO+c&2W#r5u#MRQ-x=Ia(bw`AR5X<IjOSFM`SYEjLX(`L~+i|kH$n2#T-#bi{iM$LTk_Soi#`^IuK'
        'o7Z<w>wkT{+MfG4_+*t;QryV)+10PsSDVd8cMsM2m#u33_NL+MPgjelX7}-IxqRAO@au0{&+1b%U$t!W#y-0<+zHq220wgUU4QlF=xTP~tgUC?etb8ZH*X%u'
        '_T=>~`yVe?)oS*z=fJp`J}mZJ=lM?dU4Qd{_k3fz+J3zI^sl~px5XPH?r$(7DH{BjPt8*^dTllpr29lRcl6fYt#7_GQ;5#t=dQZ_X0K;($m&diJOmoBy4T28'
        'yK}+&T3%5NW_z8Y*&W+!6)?Tm_KxYP&S82kL7oBYZF<pt`tO@wat>vBu2M9+WBTA*?;Ut+`tUp7^8p+*e6Nw7mOs)9lA^)gk=}^7k=~drBfVfC{ho(jcg_QL'
        'm#X*c&XoeQJx|f>uI)pwJB@tZMb8It(C`YR_m?)s3!S3bUBgqYqvm+SMUIzVQjp#+0=9SEG&IL|k7OL~B}>uhj^zU{eBA2}XmAPA>q~R$q)O53lAJneKsvn~'
        'mQ#1I#l75ER=yi6Z3+{2JGlvUaueyw7_bMRND7O09spw|&X1>@WpU&c0~zZ|bL16I(d?2Od8I(Q{~#UtgYAY9>r}{zHKBHE*|*t(NU;8{Q&_v(-=!5%@e5_$'
        '&?0`YJM<7t3e$HUf(pI#Qp$rmt;{jpYYH;%l@-EimZH&Rgm7Ab^m*NTm}lLme#9_u3|zY<$beT`=&EH3b9cJBq;h{}_iX;QyR+^rkYtqCDuv}sir%#W8Se^;'
        '-gU2FmX{yBYn#Hv1x4?Mq_B85de<y6diPfA)3|enfsA#7jNT8n8)hBO^q<`Y?LE6w3)bm*3Ud!lwK((uL<+li9sn1?Oq;j|V5EiX`3hv*D^9jCFblAS$u|93'
        '%_C(SYiXQpqlC%e&>NG&^j+De+tedv8)I_J^A;w%)CPLL=`IGn_I~e3POsilkm;^0vC7gErXG%1b*Skqg}uwr>8t=5<cibjtOS|iO4I4AOkwVB%6Mo_dq<}e'
        'I>%~^RVgfAl1^t0$aq(fPG@_`R-$~J&e{|v?sjq&NE`JI938QPCC+-H0gTDJAv;xZLLFlyi%>@i0~zg#Q|c&z$+Rg=s_WTqetB9QB_f68OA_lSQ6Pg~acUhU'
        'F!@G7xvo2??c}=N?dDd%b$Ok_-rZFx-W8pW)aw|5OENn66if=^cLh5YcnDIdgQ8`3CQdZrQ<!ang-LdlQjlq{EX}TGtLY_)c9gOd7B54!qf~$lb;ZecluD49'
        't~A}QXS-RPaA!4*67E!2Zb&n~Q<cK@B`J558jwM+AnA_wE9oQ4*Y0|@n8%8Dp?<DnLwL9+(66eIj1=!wWK|=k@{~2AjDZYz<%xF;CgH3&@vdLH#RZCYOr)@U'
        'QQ}>{YG(3s#5)F)bru%yg1L6RV;bHwra9Q<bqafXDdk4SiFZP<9L_y6DU9D0@4AWWuj1X|0LN3+5>5CVrZzxn;vJ_T(_UfX9j7UbU50qaSqh66BHnQUGSrnP'
        '-t{ZiDKAF6<1&T8y((^974As&&N7{2g6ArQ@rzRLxB(gUWI0k6w<%gYG%4$#(fgGwm6s#p2$)Qy;zXQ&?UolP;s}w#@?8;!g|bnYi4$=Ipq3$EGIC1OGK5Ld'
        '>~0iqNn{kCWz!s$Ff{^#QM?Exp?OELM)Cd1^vVl~;w4RC>@uQw$x>LnkSJaXkfCmnQT#!p%M|VQh%-z_1+&z<zf^;~0qOe%#d6Z7XmL@ooPt@OEiR-{B1OAB'
        'hd#6_%OY20IpC_Sf?1_2&7oH&MYBDJ-o!cd-KFwGW4(siOBi(Md2m^d+w+b0nx<%VA>LiT`la$>ygMyZw7cuwDH&JElXAneyzvG`!z*s0HzGy5i<;;yOzvr6'
        'gT19GTAgdKfBDxIP<A?7<9RpN>R@HRZeP&L<@NHNNaSB#=foSkI$z%X@y%;<w*T^C+P%DDmYP@G_DuKlign9LOwTKRb3X@p#Z+4+ZwT^=2c#n8;T3xuqK~bg'
        'E3!aqkyi}Z>~4{G%Odk!Z4T2TuNbh|el?ze>8Xlb5r*?Ckyo6ASIk3OR^KDjQ<~#-Ps}SeA{0zW+Ivlu!@cfVc*P+~KrAGH!e#m)tr)P`-A(Ew4)!HgmNz~%'
        'teA$<{k$UxD@IsxI*%?3teDG?QYa&pLW8j46IzV0;smf_u0x$%$8~b|y`o^nR7)P^#A};nH7GHw*qC4jKkuKxFUn#Sn}9QCM4S`P0nLu2;!_5_P^ODFs_nYF'
        '>D}8YD~nXjw2ca0ELR!!=w$&F3&lbiek|&p*IIz}{nVUd9(3mU8KI8IDL%E!hw^-M_xig$AKH7hUrGtrZsZihnY-)I+ra9hci`Af$P#Rt%R(vUA+L@{x^))N'
        'y+KMbQi`KY?3Eg@p;7}jE_NYsz}763VkYC(-YBzKr1;d7Vj9|qDI+2oNLFiNN^w{1Z#l81fAT6A1))$%v4nf;b5M#|D12kl;Ts^I8!5%7OnAY~NhFkJ(A^kz'
        'j6hi!rC8HA>IvmK2lXTirC8DsrI_-_f~kNg&$N(YtwVJOyd#$cDGrv36!LuA6cADjY;S}VZwI50NEb7$!-;eVDF!rmH+<*8l^A(&B}QBfqd1f<Eh5vUEnvDd'
        'GK!H=9A)BeCl>+l-8*n>ye{B2TW4VuGovCmLs^n#H&k*)aX3j{_s_4<46xzIC<Zima-~i)xF?W<QOrVh61@Y*M(qR{#lvS5i%>M9N&nFfaI(w7C}zRh67Q&W'
        'MrWylo`q2?LmIt|)ab1!h)^69tGy!^MJU$6Rk{8Zg^*AT(sm>ipFGe73uuX80j>VkfE8c{DH4i74c?vEbf|EcIjC7Nb3ugS(55)A19YB2p3-TEC`Lqaq>;NF'
        '-GsC|6RF)nQX3IboC8s;!kdNqr=Dm;6c>Uh4lPa5$fYS^;k3Ivh+^<sMqC1Renb?XH17qqI}_CIdIvRv0(N;s6lX&e(?C+aJiK73@_6^D3B}#|c&+NV@`4G)'
        'HYncNGm3XeD2BE;5{i*f{KXQAO(=`}ovQy*&>Yiy7C^BKRVIE%yfb;ic_b7kArwm%h~~TlM~?OGd*u*{2dm*Ap%~KOUagx@{#7L9L)g*?#UfM(Ld4a9Frawu'
        'w1i@BWZOk@y<I#Z1f1n_5Q;Sm?w32fOqnU;HZ`F*i0U=!j9ccC6N+t+P;8M<e3mF43B{)mbx0`QzeGji2*sX|iGX4#yXOEDOBD*`RAeXz>C_>h7_!}7q2>@;'
        'NXMmB8%v7;6w9zr*SqMC(1ihty;4uRjG}{<7n#QT)PUk{-G!a)Ej{0OkAULS`#l1R_d0h%#4S}&uTvtRxI93yAT(6kk;d(xVt}Sk3@ElNWP0xi0*Z$KC^oT#'
        ';;wh%4PG#WVxF2%tXeC#`w7KuC}?^@@tgZOL?{+aC{B@3JSZ6<5209D8Hc>d6Hy?c7_iwMz%Z_$q*Pf<kAz~tW_vrDL{#>V%(5(qh~gB8V#X<ptG~o0%VGA!'
        'jN-GV|D2mqeD)+5q!jzj&Os@rf<_jiAu7vYpPExV$Xp2I6rbGfkyBh;RyTr*5mX#y;-RHJoEuck42>in8JT5SC^4ycsIGh#Qt{bq5+JL1PrK8yiU*qXl804n'
        'L>#M_N^&u<VjYU&-bwsn-C6-@#{1N`;z4dpM_lpAoxZq@*@!C!G<Ub+NN7Fkom?lLg-M?USnO$1N5=2UW*Oy?Sd7Ht7!wa|7y7x0#hlu>r8vfTmZiAV#Nwgu'
        '#7|8u9%wdep~PZ1;U){Qc+lCrNGv{S!Yi!$Ko(*#V@yOcP)v?OOIe7;CR986oeB)zR=zY7ePU+u8FTp0$t(_%nuR`J&H*xuf$fdV;vp+_$Sejlx0gB2qLezt'
        'Nrrhn542eFIQWUmGOZ)E7^%fECN7D5l7(8#g^b%E#e~gMb0Iagc(7G7ky;FC@PgF3Jk;W0SJ^>o@oDp3Y2=eU)MCk19QlM=o})B+7HY9IJc@jhtH@GnZt?kw'
        'ES;BIJVenBxy9fXM{e=3(I?0)hBUahc|eM|YOy8@+AIsWnCp<2qvP_AEU|$7AGyWIEsisCSG^M<^-e^pcLKS^g>j3C4XJmscO1_pa*NC07Kh6F7!mp21HwzQ'
        'P>Tmmyg_R5X|rBXyAwg}j`Uxt0G#TOTAYhoY;EAhm+urvr+Kuy)Y#&I0*_K-i$!>{KPS==vBkg^M{F@-i@#WGG36=}20-lPfQxyk{0WaNe_{lnc!%8LB-~;_'
        'Y-sD0jf-d@72CwzVz2(mPQ#(SojTrg)I)CZ$?cBh7Mp-~V<PjfDBN_Hhgu9i&~sS~wO9moTh%}5Qb;(<=b#o_7Ff4XR36+jM|qYYJ~g$t>rL*0`0kO5q84|p'
        'w;Sy#Kc9bt)M99hBefW*#Z+<<7t1nf@(l8bElz<g<~mf4UdO%h?t6$WE&^N3Z0MD@ai%wrL40CtvDdv@+o*aw^nm*cvS5p~4lGTo!-+`V%4wn4;$Sf69YJg{'
        'VvCb{cX_bIDzs_#J@1a2JRv+{iy_<Ho#<7lJcNqdIjIfc&dJ2sVr@d(r@SMGEgk~4IF?%6bxypo3x--OPM{WZ$y>!x_EU?U^P>+_iz!#e=ED}hy`e+cVkM2z'
        '=0+m6ctA2j9&E8;ae4hlWl8HtY%yT7z3tg?Ktsjzz-tj(4A*S0a5#x7x@EHj6^JcPf-P1iZm6f4Wf|)cTMXE2k6s(9LL}mX3P}-LTm-h*-Eds(Xx3Hsio_Os'
        'nSH0^{2{g&!r+K4hHG}0{6yo5sZx`rnksUOky{*P;%+w&g)iQLBS$yI;3$?kxW!zG$Z`xa51|~n#emH&$(KiN@k!%eDC<Rq`5*nA8V2UnWZ@PwCL{4Tmgd;5'
        'mxo)dL!KSinV6nu<Q5MzibHPk$(<g##brdVdAP+YE|r}dlVO<8!Y$S$j$6z$f{PJc4ARYWfQyG5z-Iv$3lUjQk&8U_6cJo}(nN>g;votbX9pLD9)O5^09L|n'
        '+(B^hNfTaS%1s_{u?M<1wv?hr2q_m_Oo>%d(v6Z?eEQVnVj0@A<sG>oa`7+)D<l^K+Z)NnNG=|nR+oibOi74|@QzrgwaPHFXF(ThYoo+Ek9&yhVxSfyyEp;6'
        'ScPgvs>qs=iU2ZPbFhmgQ*mmY;3N<I1lh%>O?JpG-aE;MWO^DY(+gV|yLixw9kPp0ocDs79SLg|{a<=f7Q2{BYNA9t?$tyom|aW-4LSGXVAWi!^Aui53@;w2'
        'Y?mBfY=iJ(i}2!e2zLlCMtCv8i-F<Af~&Z)VqSsEg6YM^vMBjZs62=><QF5qIMT?Tf)`4+Ba!KL1Q2JKgI}y@WSt{P)n)LD2dm&AzZlZsB`J7W2*$%!@Q`49'
        '+PoK5@Pb))y+=Dq0K0q+g0b*0ipMH=+FlO9m}(x{GAYG7m2a{n-lb+34^_fT%`hIOgog}cXp1Am7#YT2F2mR`5hvkEnPra8!Z5Z*MoD-w6Z;A&#z`o~XV<gN'
        'NiiO-l7kduNQ0N8<YeI(i_nbc9XM9W5s(P)v>fB13L05B#*A<q7s^YMXRR(V$=C`Wv_3y$D4&{SJj_rYNyg9?N0Kp;j2R8(W4ss9+B|#$BpIh684o*}Ly|FM'
        'yFHga$f1c`oaN<^jECydXCWCgE@Yfb@6{A3lVxmqaCMF&%lJJ09kPre+ueQRWn_6z#!Mcy9$Cha?JjDnPs}nN=wSb)vW&f?UN7;fyFl23X595pyx|K5XDm;^'
        '8N2S@itP5{jHx!_J)ALXZOuweGw$5aA(}DeMksru5obIkEg=ie*hV5Q8N!TDO!hrD%s2={dY2J`FynN&P+4HcEcDWQ2aa?y424@4MwW33mN6xf<<rF_kc<uG'
        '!DZ3@89;D>WEPTf=w*+5*SUp@B9UVZ*z9htMHYuK=H?P8#@vSV1Mdh@jFDoT&Y{afF&?x-hYVw67)P17TV^dButs_^qAZ3nC6Of=)Flv%hw8&;As7$Xhev+#'
        'Nn>6p*ToyucAHjuH=7x-&?O7M*pfJWu~ZjBF9u)y)da5VCuSE9Gj>CE@yT62l;)$mWqNmMK7{m7>;vrR$S#I6ch{W{B{y*u8M7*|SuP8?c+f#Ra*L5$9A)By'
        'g7z%jVoF3@&~7e)T71@^{fyLNqcofgD->Abau#awnZ=58GmBa1g=Zo*bc3rggv{cTCcDDank>v>N=zKHSo4cP77tpkNz5zOUA)X|-}jDO5U+TcA{FwAf$fdF'
        ';vwsE$SVdkcR~7G7FhA1^*KZpBdR#c#ND@?1-M4ufn%d}1_&(8fhwjX5>-qugH$|Ni7qv%c&Hj(9#XLimJo`2?KL2&IR~eB&?+5ricg&Mf;t@w)kl=Q3ra98'
        '%i<JMCgV88mR=5~7+k4SR>F1v#EjyBN_D9j#asuqI(^1sBFHF)wm341o9&1c=<eR${UaP(i;Utj7{%~{orH^Nvhaxqt=J)*80o~ZM)pLz(3>9V!@BR4MJIN#'
        'LZoQNE&@(GT+uEuoY+Vc6zxQR(N2^FCmyh9mjz9nK(rHpT_4fJCrx@`(Jq)=NBWC)fHPeVG%*#CXktn(2u&<VfOO#<I99dOtQah@?k<S5R6B7-?>;e>c%Z5s'
        'Vu_(Gj#%RD&UzM9?Rrmh!axphh$RLzcsG`pp;%r<YF3=VJ%JoZ;$f?H2qaDdBtE-@bxt7haMhc{Kw`r~a~wClLs%gS0}>Bdy~%<jW<0P@%sX&w5N9CY`LsCV'
        'p^6w;aKs{1d|Jc;3w1dtVr4>>_l{f=ig=*mJEDl8EsiMSZTL<g!*@WV=RgsImw7P^F~p}BJqLz(*fCsU46zCNb6odNvJ-HsRTc~}3z?q9W>G6Z%_cF1c&M&?'
        '77X#QUHQZaVx>aDjduhQ#Fv2}9;{!N1wlM)zb-L;c(7A^7X0wAr})J9;eihHUn+jMo3-oZHj(sy9iR@c|FLb<^(WU+CNIzV*}{8ixvodujb7-)%TfKYseiRO'
        '=f!H*^}~GGEIw^6wjlt2Y8IbIFa4x_so8weJT~tC=Bv^4$z6BRJl<8GcXtpb_O9<@)qFSluy}ZSY~RM)(>A}lJ-XcPU}|}LuaM<~klz-GxzmgH-`eibny@^Y'
        'H1%xhp2Tur68C;+Gt-P6wS%Q~Yizi;#)o@rBG0XH$*t;nYckKRZ2;ki$GV5{FPnNb`_#DCvwpaLd|GX8gcHH-jkb(D|EERap3PUy`i9)gIiGCl;O_UUdUdtf'
        '3=7rWm22ke<9)N5)mPKS!~NCz-tXP#v$^{L_mMk!(~{jqR}XiMo3rZ8jMDrWk*!f|`$#ua#nZZ3*VCq2&c=7m=wtJ=m@VDUY_HU6jT`cwns7thq`F*<#_JZi'
        'ljd%C+J1aLdmMeJ9^Zb}tUf-hPrI(G$Eu#KKL6rndcE2VL08M!{nOp1?N{HrhP&oEYuwM~n_Ii8-LI^!s`=z<J!7sacjH&frdre=pYPg@lhtDNv}i_d%$(Kj'
        'N#}LoY8kxc<hB-RTdOwh8Zh+5wf&|wAMAc`hg<LdASE}utFZPTy#0r0{~_CdDEEi|)3tjJ>$#{IxyfL@bTfxDRJCeNGS>_DxZHypEnSD4PuBNFZm2d?SfN~C'
        'r5KgZ1)|rp(RB8~HDof{eC2L-KU=lF$kp?sxNh#MNB54s92?b7i^Y2OaQ|C;e)$P)DYe!bDVVgopIB~u7dO+m_v5bF%zW-1TT|(#TaT6>D<;*tpNL64W{r`}'
        'bYcyYMiC}OC5RF(K;mp->DXvaE8e)Hye5iH8%6k(Q!%c1_3CI{uP4FXWgF2{b!}P2m1H%YsA_7Zs`+F>>#?Yakc3cX6;+(pnkmg~EvGf3buEQy$m?a74|i_b'
        'Ze4k*DpOISHLYCSZuFGZ6ZZqA64Yu+rEOR<HkCW5n#oj|aW$E^`?b_cIhoSx^~#Ip)2#Wnb>%TPjppvANi*T@=BHybanDvU%PbL;G}2fyVU>0*F<dq^XN+pA'
        'CE?X{Tu-lej>n|gU3cd~{P16Y^V5I);s5^o4?q6fU*F#T^uPc7)9?S`$A9|I@BjU8Z*RZ<pMUxOxBvL#Z~yLx-~H+K_AlJ;vD@1p{`mXv|Ml;;U%R~}a<qLK'
        'H;<nopTy~R_T1Z=(PprjJv%zjx2a9dl~qg=*VB|>Q^}-zgu<?Sd|ex2M6DGQuB%ivBb95#cp}`bvndtzgj_!ludjaJq<UPv=@Oa|Hg?yW)J@$~Y@(-=+K%mH'
        'I@P>soQ*0ycBfFzD%!}YkQ4WW3}ak16|b4tb&2QKdF#csf1(!CM$0K_OiiZESh+7x?YNmxCS31T714as2x9cO(iLe)C2H9;hHI*|>pyz;njC!h*C%{jG}Y$Q'
        '7gy?f?z-v2qx<IU*IQ@yVKJ)Q-1XTF*`wyWrha<%m)kz=#*baUl=Xw_GS!Fmthw&+>(;c*{fjrF#`e^kUoPGC+J5xQ3F`+l+Ut&YMy<^_C7ID$I#-uaCFHBT'
        'dhLe6hw*H5@7|NUom2evH|?>c^{e;Q<D;9rNABik)7k4UZ|2*d|IGdO{{iVqfl>'
    ),
}

def _define_metro_boarding():
    global Fraction,math,time,np,demand_day,Timetable,solve,check
    """Station-by-station integer replay of two jointly scheduled transfer lines."""
    from fractions import Fraction
    import math
    import time
    import numpy as np


    def demand_day(d,rng,services,samples):
        if services<4 or samples<2:raise ValueError('Expected several trains and multiple demand observations')
        gen=np.random.default_rng(rng.randrange(2**32))
        d['intervals']=2*services;d['boarding_grid']='two_line_frequent_service_v1'
        base=d['scenarios'];sc=[]
        for line in d['lines']:
            line.update(min_services=services-2,max_services=services,min_headway=2,max_headway=2)
        for j in range(samples):
            arrivals=[]
            for line in d['lines']:
                counts=gen.integers(1,5,size=(len(line['offset']),d['intervals']),dtype=np.int8)
                counts[-1]=0;counts[0,0]=line['capacity']
                arrivals.append(counts.tolist())
            sc.append(dict(id=j+1,probability=1/samples,arrivals=arrivals,alighting=base[j%len(base)]['alighting']))
        d['scenarios']=sc


    class Timetable:
        def __init__(self,d):
            self.d=d
            self.S=len(d['scenarios']);self.T=d['intervals']
            self.prob=np.asarray([s['probability'] for s in d['scenarios']]);self.cumulative=[];self.ratios=[]
            self.external=np.zeros(self.S,dtype=np.int64)
            self.wait=np.zeros(self.S,dtype=np.int64)
            for l,line in enumerate(d['lines']):
                a=np.asarray([s['arrivals'][l] for s in d['scenarios']],dtype=np.int64)
                if a.shape!=(self.S,len(line['offset']),self.T) or np.any(a<0):raise ValueError('Invalid sample arrivals')
                self.external+=a.sum(axis=(1,2));self.wait+=np.sum(a@np.arange(self.T-1,-1,-1,dtype=np.int64),axis=1)
                self.cumulative.append(a.cumsum(axis=2))
                fractions=[[Fraction(str(x)) for x in s['alighting'][l]] for s in d['scenarios']]
                self.ratios.append((np.asarray([[x.numerator for x in row] for row in fractions]),np.asarray([[x.denominator for x in row] for row in fractions])))
            self.transfer=d['transfers']
            if len(d['lines'])!=2 or any(t['from_line']!=0 or t['to_line']!=1 for t in self.transfer):
                raise ValueError('Station batching requires the original one-way transfer between these two lines')

        def replay(self,plans,submitted=None,keep=False,caps=None,deadline=None,raw=False):
            d=self.d;S=self.S;T=self.T;exits=np.zeros(S,dtype=np.int64)
            wait=self.wait.copy();remaining=self.external.copy();transfers={};dense=[]
            if len(plans)!=2:raise ValueError('Supply both line schedules')
            if submitted is not None and len(submitted)!=S:raise ValueError('Supply every sample')
            for l,line in enumerate(d['lines']):
                times=np.asarray(plans[l]);k=len(times)
                if times.dtype.kind not in 'iu' or not line['min_services']<=k<=line['max_services'] or times[-1]>T:
                    raise ValueError('Invalid train count or departure')
                gaps=np.diff(times,prepend=0)
                if np.any(gaps<line['min_headway']) or np.any(gaps>line['max_headway']):raise ValueError('Headway outside bounds')
                cap=line['capacity'];vertices=len(line['offset']);on=np.zeros((S,k),dtype=np.int64)
                material=np.empty((S,vertices,k),dtype=np.int16) if keep else None
                if submitted is not None:
                    if any(len(s)!=2 for s in submitted):raise ValueError('Missing line decisions')
                    values=np.asarray([s[l] for s in submitted])
                    if values.shape!=(S,vertices,k) or values.dtype.kind not in 'iuf' or not np.isfinite(values).all() or np.any(values!=np.rint(values)):
                        raise ValueError('Missing or noninteger boarding quantities')
                    values=values.astype(np.int64)
                num,den=self.ratios[l]
                for i in range(vertices):
                    if deadline is not None and (i & 7) == 0 and time.monotonic()>=deadline:
                        raise TimeoutError('Full boarding replay deadline')
                    alight=(on*num[:,i,None]+den[:,i,None]-1)//den[:,i,None];on-=alight;exits+=alight.sum(axis=1)
                    for tr in self.transfer:
                        if l==0 and i==tr['from_station']:
                            ratio=Fraction(str(tr['ratio']));flow=alight*ratio.numerator//ratio.denominator
                            exits-=flow.sum(axis=1)
                            dst=tr['to_station'];u=times+line['offset'][i]-line['dwell'][i]+tr['walk']-d['lines'][1]['offset'][dst]
                            transfers.setdefault(dst,[]).append((u,flow));remaining+=flow.sum(axis=1)
                            wait+=flow@np.maximum(0,T-np.maximum(1,np.ceil(u))).astype(np.int64)
                    available=self.cumulative[l][:,i,:][:,times-1].copy()
                    if l==1:
                        for u,flow in transfers.get(i,[]):
                            p=np.searchsorted(u,times,side='right')
                            available+=np.column_stack((np.zeros(S,dtype=np.int64),flow.cumsum(axis=1)))[:,p]
                    headroom=cap-on
                    if submitted is None:
                        restricted = caps.get((l,i)) if caps else None
                        if restricted:
                            indices, bounds = zip(*restricted)
                            headroom[:,indices] = np.minimum(headroom[:,indices],bounds)
                        supply=headroom.cumsum(axis=1)
                        boarded=supply+np.minimum.accumulate(np.minimum(0,available-supply),axis=1)
                        b=np.diff(boarded,prepend=np.zeros((S,1),dtype=np.int64),axis=1)
                    else:
                        b=values[:,i,:]
                        if np.any(b<0) or np.any(b>headroom) or np.any(np.cumsum(b,axis=1)>available):
                            raise ValueError('Boarding exceeds its queue or available seat capacity')
                    if material is not None:material[:,i,:]=b
                    wait-=b@np.maximum(0,T-times);remaining-=b.sum(axis=1);on+=b
                if np.any(on):raise ValueError('Terminal passenger alighting or terminal arrivals inconsistent')
                if material is not None:dense.append(material)
            if np.any(remaining<0) or np.any(wait<0) or not np.array_equal(self.external,remaining+exits):
                raise ValueError('Whole-network passenger conservation failed')
            pwt=.5*d['tau']*self.external+d['tau']*wait+d['epsilon']*remaining
            service=sum(len(pl)*line['service_cost'] for pl,line in zip(plans,d['lines']))
            value=service+d['mu']*float(self.prob@pwt)
            saved = (dense if raw else [[dense[l][j].tolist() for l in (0,1)] for j in range(S)]) if keep else None
            return value,saved


    def solve(d,deadline):
        model=Timetable(d)
        # Fixed published headway leaves one departure vector for each service count.
        # These are the same uniform-count moves as the original local search. Every
        # nonzero single-train time-shift is infeasible under the fixed headway.
        def plan(n):return list(range(2,2*n+1,2))
        plans=[plan(l['max_services']) for l in d['lines']]
        best,_=model.replay(plans);calls=1
        for l,line in enumerate(d['lines']):
            for n in range(line['min_services'],line['max_services']+1):
                if time.monotonic()>=deadline:raise TimeoutError('Joint timetable budget exhausted')
                p=list(plans);p[l]=plan(n);v,_=model.replay(p);calls+=1
                if v<best:best,plans=v,p
        value,boarding=model.replay(plans,keep=True)
        z=dict(encoding='scenario_train_boardings_v1',departure_indices=plans,boarding=boarding)
        result=dict(status='feasible_heuristic',objective_value=value,best_bound=None,mip_gap=None,
                    decision_values=z,candidate_plans_evaluated=calls,method='Shared service-count and timetable search with greedy capacity-feasible boarding in each demand sample.')
        result['validation']=check(d,result,model)
        if not result['validation']['passed']:raise ValueError(result['validation'])
        return result


    def check(d,s,model=None):
        try:
            if model is None:model=Timetable(d)
            z=s['decision_values']
            if z['encoding']!='scenario_train_boardings_v1':raise ValueError('Unknown boarding encoding')
            v,_=model.replay(z['departure_indices'],z['boarding'])
            if not math.isfinite(s['objective_value']) or abs(s['objective_value']-v)>1e-5:raise ValueError('Wrong waiting-time and operating-cost objective')
            return dict(passed=True,objective_recomputed=v,demand_samples_checked=model.S,conservation_at_every_event=True)
        except (ValueError,TypeError,KeyError,IndexError,OverflowError) as e:return dict(passed=False,violation=str(e))


_COMPONENTS = {
    'solver_code/metro_boarding.py':_define_metro_boarding,
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/complete_transit_check.py': _define_solver_code_complete_transit_check,
    'solver_code/solver.py': _define_solver_code_solver,
}

"""Budget and incumbent bookkeeping for the standalone generators."""
import argparse as _budget_argparse
import hashlib as _budget_hashlib
import json as _budget_json
import math as _budget_math
import os as _budget_os
from pathlib import Path as _BudgetPath
import tempfile as _budget_tempfile
from time import monotonic as _budget_clock


class _ConstructiveBudget:
    clock = staticmethod(_budget_clock)

    def __init__(self, limit, input_sha, output, started=None):
        self.started = self.clock() if started is None else started
        absolute = float(_budget_os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC", "inf"))
        if not 0 < limit <= 3600 or _budget_math.isnan(absolute):
            raise ValueError("Expected a positive per-instance budget no larger than 3600 seconds")
        self.deadline = min(self.started + limit, absolute)
        self.supervised = _budget_os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1"
        self.limit = limit
        self.seed = int(input_sha[:16], 16)
        self.input_sha = input_sha
        self.output = output
        self.trials = 0
        self.improvements = 0
        self.last_duration = 0.
        self.last_completed = None
        self.incumbent = None
        self.optimal = False
        self.last_checkpoint = self.started
        self.checkpoint_seconds = 0.
        self.finalization_seconds = 0.
        self.work = {}
        self.interrupted_candidate = None
        self.search_returned = None

    def remaining(self):
        return max(0., self.deadline - self.clock())

    def admit(self, anticipated=0.):
        return self.remaining() > anticipated + max(.025, self.checkpoint_seconds * 1.2)

    def active(self, anticipated=0.):
        return self.remaining() > (0 if self.supervised else anticipated + max(.025, self.checkpoint_seconds * 1.2))

    def evaluated(self, began, family=None):
        now = self.clock()
        self.trials += 1
        self.last_duration = now - began
        self.last_completed = now - self.started
        if family:
            self.work[family] = self.work.get(family, 0) + 1

    def cutoff(self, began, family):
        now = self.clock()
        self.interrupted_candidate = dict(family=family, started_elapsed_seconds=began - self.started,
                                          interrupted_elapsed_seconds=now - self.started,
                                          elapsed_seconds=now - began)

    def finish_search(self):
        self.search_returned = self.clock() - self.started

    def accept(self, incumbent, optimal=False, *, force=False):
        if not incumbent["validation"]["passed"]:
            raise ValueError("Rejected incumbent from original feasibility checker")
        self.incumbent = incumbent
        self.optimal = optimal
        self.improvements += 1
        if force or self.clock() - self.last_checkpoint >= 30:
            self.save("global_optimality_proven" if optimal else "search_in_progress")

    def save(self, reason, original_checker=None):
        began = self.clock()
        incumbent = self.incumbent
        if original_checker is not None:
            result = original_checker()
            if not result["passed"]:
                raise ValueError(("Original feasibility checker rejected the incumbent", result))
            incumbent["validation"] = result
        status = "optimal" if self.optimal else "feasible_not_proven_optimal"
        bound = incumbent.get("best_bound", incumbent.get("bound"))
        stats = dict(
            solved_status=status, scope="full_model", end_reason=reason,
            elapsed_seconds=began - self.started, nominal_limit_seconds=self.limit,
            effective_limit_seconds=max(0., self.deadline - self.started),
            search_returned_elapsed_seconds=self.search_returned,
            remaining_budget_seconds=max(0., self.deadline - began),
            last_distinct_candidate_completed_elapsed_seconds=self.last_completed,
            last_distinct_candidate_duration_seconds=self.last_duration if self.trials else None,
            distinct_candidates=self.trials, accepted_feasible_updates=self.improvements,
            candidate_families=self.work.copy(), best_bound=bound,
            interrupted_candidate=self.interrupted_candidate,
            last_search_abort_elapsed_seconds=(None if self.interrupted_candidate is None
                                               else self.interrupted_candidate["interrupted_elapsed_seconds"]),
        )
        incumbent.update(status=status, solved_status=status, scope="full_model", best_bound=bound,
                         input_sha256=self.input_sha, configured_time_limit_seconds=self.limit,
                         elapsed_seconds_current_entry=began - self.started, optimization_search=stats)
        incumbent.setdefault("solver_metadata", {})["budget_search"] = stats
        if self.output is not None:
            self.output.parent.mkdir(parents=True, exist_ok=True)
            tmp = None
            try:
                with _budget_tempfile.NamedTemporaryFile(
                    dir=self.output.parent, delete=False, mode="w", encoding="utf-8"
                ) as fp:
                    tmp = _BudgetPath(fp.name)
                    fp.write(_budget_json.dumps(incumbent, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
                    fp.flush()
                    _budget_os.fsync(fp.fileno())
                _budget_os.replace(tmp, self.output)
            finally:
                if tmp is not None:
                    tmp.unlink(missing_ok=True)
        self.last_checkpoint = self.clock()
        self.checkpoint_seconds = max(self.checkpoint_seconds, self.last_checkpoint - began)
        print(_budget_json.dumps({"event": "incumbent", "objective": incumbent.get("objective", incumbent.get("objective_value")),
                                  **stats}, separators=(",", ":")), flush=True)


def _budget_api(problem):
    if problem != "P0412":
        raise ValueError(problem)
    return _load_component("solver_code/metro_boarding.py", "_full_budget_original_metro")


def _budget_check(problem, api, data, candidate):
    return api.check(data, candidate)


def _budget_enhance(problem, data, incumbent, budget, api):
    began = budget.clock()
    check = _budget_check(problem, api, data, incumbent)
    if not check["passed"]:
        raise ValueError(("The incumbent does not pass the original feasibility checker", check))
    incumbent["validation"] = check
    incumbent.setdefault("objective_value", incumbent.get("objective"))
    budget.incumbent = incumbent
    budget.save("search_in_progress")
    budget.finalization_seconds = budget.clock() - began
    _FULL_BUDGET_SEARCH[problem](data, incumbent, budget, api)
    if budget.search_returned is None:
        budget.finish_search()
    budget.save("global_optimality_proven" if budget.optimal else "time_limit")
    return budget.incumbent


def _budget_published(problem, argv, started):
    parser = _budget_argparse.ArgumentParser(description="Continue optimization on a frozen benchmark input.")
    parser.add_argument("--published-instance", type=_BudgetPath, required=True)
    parser.add_argument("--output", type=_BudgetPath, required=True)
    parser.add_argument("--incumbent", type=_BudgetPath)
    parser.add_argument("--time-limit", type=float, default=3600.)
    args = parser.parse_args(argv)
    incumbent_path = args.incumbent or args.published_instance.with_name("solution.json")
    if args.output.resolve() in (args.published_instance.resolve(), incumbent_path.resolve()):
        parser.error("--output must be separate from the frozen input and starting solution")
    raw = args.published_instance.read_bytes()
    input_sha = _budget_hashlib.sha256(raw).hexdigest()
    data = _budget_json.loads(raw)
    del raw
    incumbent = _budget_json.loads(incumbent_path.read_bytes())
    if incumbent.get("input_sha256", input_sha) != input_sha:
        raise ValueError("The starting solution belongs to a different frozen instance")
    budget = _ConstructiveBudget(args.time_limit, input_sha, args.output, started)
    _budget_enhance(problem, data, incumbent, budget, _budget_api(problem))
    return 0

from dataclasses import dataclass as _MetroDataclass


@_MetroDataclass
class _MetroCandidate:
    departures: list
    objectives: list
    preferences: list
    boards: list
    score: float


def _metro_boarding_key(board):
    import hashlib

    digest = hashlib.blake2b(digest_size=20)
    for row in board:
        digest.update(memoryview(row).cast("B"))
    return digest.digest()


def _metro_move(data, current, limits, rng, attempt):
    proposed = limits.copy()
    width = int(rng.choice((1, 1, 2, 3, 4, 8, 15)))
    active = tuple(proposed)
    for _ in range(width):
        if active and rng.random() < .22:
            if len(active) == 1:
                clear = active[0]
            else:
                clear = active[int(rng.integers(len(active)))]
            proposed.pop(clear, None)
            continue
        line = int(rng.integers(len(current)))
        rows, trains = current[line].shape
        station = int(rng.integers(rows-1))
        if attempt % 3 == 0 and line == 0:
            # Boarding ahead of a genuine transfer can alter the integer
            # flow and the corresponding queue on the connecting line.
            transfer_station = data["transfers"][0]["from_station"] if data["transfers"] else station
            station = int(rng.integers(max(1, min(station, transfer_station))))
        train = int(rng.integers(trains))
        if attempt % 4 == 0:
            train = int(rng.integers(min(20,trains))) if rng.random() < .5 else int(rng.integers(max(0,trains-20),trains))
        board = int(current[line][station,train])
        if not board:
            continue
        proposed[line, station, train] = int(rng.integers(board))
    return proposed


def _metro_caps(reservations):
    rows = {}
    for (line, station, train), cap in reservations.items():
        rows.setdefault((line, station), []).append((train, cap))
    return rows


def search_metro(data, incumbent, budget, api):
    import hashlib
    from itertools import product
    import numpy as np

    exact_replay = api.Timetable(data)
    template = incumbent["decision_values"]
    starting_counts = tuple(map(len, template["departure_indices"]))
    capacities = [(l["min_services"], l["max_services"], l["min_headway"], l["max_headway"]) for l in data["lines"]]
    if any(low != high or low <= 0 for _,_,low,high in capacities):
        raise ValueError("Expected the original fixed-headway frequent-service grid")
    rng = np.random.default_rng(budget.seed)
    choices = sorted(product(*(range(a,b+1) for a,b,_,_ in capacities)),
                     key=lambda n:(n != starting_counts, -sum(n), n))
    cases = []
    for sample in data["scenarios"]:
        cases.append(api.Timetable(dict(data, scenarios=[dict(sample, probability=1.)])))
    probs = np.asarray([s["probability"] for s in data["scenarios"]], dtype=float)
    if abs(probs.sum() - 1.) > 1.e-10:
        raise ValueError("A normalized set of original demand scenarios is required")
    value = float(incumbent["objective_value"])
    portfolio = {}
    best_candidate = None
    verified_value = value
    seen = set()
    requests = set()

    def checkpoint():
        nonlocal verified_value
        chosen = best_candidate
        if chosen is None or chosen.score >= verified_value - 1.e-8:
            return
        boarding = [[board[l].tolist() for l in range(len(board))] for board in chosen.boards]
        decision = dict(template, departure_indices=chosen.departures, boarding=boarding)
        result = dict(incumbent, objective_value=chosen.score, objective=chosen.score, decision_values=decision,
                      candidate_plans_evaluated=budget.trials,
                      method="All common service-count combinations and adaptive integer boarding choices "
                             "with complete passenger conservation and transfer replay.",
                      timetable_combinations_initialized=len(portfolio),
                      timetable_combinations_in_complete_model=len(choices))
        result["validation"] = api.check(data, result, exact_replay)
        budget.accept(result, force=True)
        verified_value = chosen.score

    for counts in choices:
        if not budget.active(.005):
            break
        began = budget.clock()
        family = "joint_common_timetable_full_demand_replay"
        plans = [list(range(step,step*(n+1),step)) for n,(_,_,step,_) in zip(counts,capacities)]
        try:
            total, board_by_line = exact_replay.replay(plans, keep=True, deadline=budget.deadline, raw=True)
        except TimeoutError:
            budget.cutoff(began, family)
            break
        board = [[v[j] for v in board_by_line] for j in range(len(cases))]
        # The fixed plan's integer scenario recourses are independent. Its
        # cost is the probability-weighted sum of single-scenario costs.
        costs = [case.replay(plans,[row],deadline=None)[0] for case,row in zip(cases,board)]
        if abs(probs @ costs - total) > 1.e-6:
            raise ValueError("Original full-network replay disagrees with independent demand scenarios")
        portfolio[counts] = _MetroCandidate(plans,costs,[{} for _ in cases],board,total)
        if counts != starting_counts:
            budget.evaluated(began, family)
        if total < value - 1.e-8:
            best_candidate, value = portfolio[counts], total
        for j, row in enumerate(board):
            seen.add((counts,j,_metro_boarding_key(row)))

    attempt = 0
    best_counts = min(portfolio,key=lambda counts:portfolio[counts].score) if portfolio else None
    while portfolio and budget.active(.002):
        if best_candidate and budget.clock()-budget.last_checkpoint>=30 and budget.admit(3*budget.finalization_seconds):
            checkpoint()
        attempt += 1
        began = budget.clock()
        family = "scenario_integer_boarding_and_transfer_recourses"
        active_counts = tuple(portfolio)
        counts = active_counts[int(rng.integers(len(active_counts)))] if attempt % 4 == 0 else best_counts
        active = portfolio[counts]
        s = int(rng.integers(len(cases)))
        limits = _metro_move(data,active.boards[s],active.preferences[s],rng,attempt)
        if limits == active.preferences[s]:
            continue
        key = (counts,s,hashlib.blake2b(repr(sorted(limits.items())).encode(),digest_size=16).digest())
        if key in requests:
            continue
        requests.add(key)
        try:
            score, board_by_line = cases[s].replay(active.departures,keep=True,caps=_metro_caps(limits),
                                                   deadline=budget.deadline,raw=True)
        except TimeoutError:
            budget.cutoff(began, family)
            break
        new_board = [row[0] for row in board_by_line]
        actual = (counts,s,_metro_boarding_key(new_board))
        if actual in seen:
            continue
        seen.add(actual)
        if budget.clock() >= budget.deadline:
            budget.cutoff(began, family)
            break
        budget.evaluated(began, family)
        if score < active.objectives[s] - 1.e-8:
            active.objectives[s], active.boards[s], active.preferences[s] = score, new_board, limits
            active.score = float(probs @ active.objectives)
            if active.score < portfolio[best_counts].score:
                best_counts = counts
            if active.score < value - 1.e-8:
                best_candidate, value = active, active.score
    budget.finish_search()
    checkpoint()

_FULL_BUDGET_SEARCH = {"P0412": search_metro}


def _enhance_metro_generated(data, result, folder, started, limit):
    raw = (folder / "instance.json").read_bytes()
    budget = _ConstructiveBudget(limit, _budget_hashlib.sha256(raw).hexdigest(), folder / "solution.json", started)
    return _budget_enhance("P0412", data, result, budget, _budget_api("P0412"))


if __name__ == '__main__' and '--published-instance' in _sys.argv:
    raise SystemExit(_budget_published("P0412", _sys.argv[1:], _budget_clock()))

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
