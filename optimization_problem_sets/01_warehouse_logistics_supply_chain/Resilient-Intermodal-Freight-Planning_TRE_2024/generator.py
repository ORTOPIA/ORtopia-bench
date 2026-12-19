#!/usr/bin/env python3
"""P0199: generate instances, solve them, and check feasibility.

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
_PROBLEM_ID = 'P0199'
_SOURCE_MANIFEST = {'id': 'P0199', 'solver': 'solver_code/solver.py'}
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
        _budget_clock=_budget_clock, _ConstructiveBudget=_ConstructiveBudget,
        _budget_api=_budget_api, _budget_enhance=_budget_enhance,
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
        if size<3:
            raise ValueError("Supply at least three intermodal nodes")
        nodes=[f"N{i}" for i in range(size)]
        orders=[dict(origin=nodes[i],destination=nodes[-1],quantity=rng.randint(3,8),due=2*(size-i)) for i in range(size-1)]
        loads=[sum(o["quantity"] for o in orders[:i+1]) for i in range(size-1)]
        arcs=[]
        def arc(i,j,capacity,mode):
            distance=rng.randint(10,30)
            return dict(origin=nodes[i],destination=nodes[j],mode=mode,distance=distance,time=distance/16,capacity=capacity,
                vehicle_capacity=rng.randint(4,8),fixed_cost=45,variable_cost=rng.randint(2,6),emission=.08,social_per_unit=.02,
                consolidation_cost=1,consolidation_emission=.1,road_vehicle_externality=.015 if mode=="Road" else 0)
        for i,q in enumerate(loads):
            arcs.append(arc(i,i+1,q,"Road" if i%2==0 else "Rail"))
        for i in range(size-2):
            arcs.append(arc(i,i+2,rng.randint(2,5),"Road"))
        affected=rng.sample(range(size-1),min(2,size-1))
        scenarios=[dict(probability=.5,affected=[],reduction={},delay={}),dict(probability=.5,affected=affected,
            reduction={str(k):.4 for k in affected},delay={str(k):.35 for k in affected})]
        model=dict(nodes=nodes,arcs=arcs,orders=orders,scenarios=scenarios,budget=5000*len(affected),lost_cost=400,delay_cost=9,
            transfer_cost=2,transfer_time=.04,transfer_emission=.3,carbon_price=.08)
        return ({"completed_model":model},{"order_paths":[list(range(i,size-1)) for i in range(size-1)],
                "preparedness":[],"recover_disrupted_arcs":affected,"first_stage_fleet":[(v+a["vehicle_capacity"]-1)//a["vehicle_capacity"] for v,a in zip(loads+[0]*(len(arcs)-len(loads)),arcs)]},
                {"normal_scenario_chain_capacity_equals_flow":True,"recovery_budget_headroom":0})

    if __name__ == "__main__":
        run("P0199", {"small":4,"medium":8,"large":709}, generate, "number of intermodal terminals")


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
        parser.add_argument("--freight-tables", action="store_true", help="Use the verified packed shipment tables")
        parser.add_argument("--time-limit", type=float, default=3600.)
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
            seed = args.seed if args.scale else args.seed + int(pid[1:]) * 100 + i
            size = args.size or sizes[scale]
            folder = destination if args.scale and args.out else destination / (f"{scale}-{seed}" if args.scale else f"I{i+1:03}")
            if folder.exists():
                raise FileExistsError(f"Choose a fresh output location: {folder}")
            args_for_generator = (random.Random(seed), size, module) if pid=="P0364" else (random.Random(seed), size)
            data, witness, audit = generate(*args_for_generator)
            if args.freight_tables or (scale=="large" and size>=709):
                data["freight_corridor_layout"]="source-order-arc-v1"
                witness["order_paths"]={"encoding":"all_consecutive_chain_arcs","source":"order origin terminal index","stop_exclusive":size-1}
                audit["shared_network"]="Original alternating road/rail chain, road shortcuts and shared two-scenario vehicle fleet"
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
            elif data.get("freight_corridor_layout") == "source-order-arc-v1":
                _budget = _ConstructiveBudget(args.time_limit, "0"*64, None, started)
                result = module.solve(data, _budget.remaining())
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
            if data.get("freight_corridor_layout") == "source-order-arc-v1":
                with (folder/"instance.json").open("rb") as fp:
                    digest = hashlib.file_digest(fp, "sha256").hexdigest()
                budget = _ConstructiveBudget(args.time_limit, digest, folder/"solution.json", started)
                result = _budget_enhance("P0199", data, result, budget, module)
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
    global __doc__, check_solution, defaultdict, math
    __doc__ = """Full selected two-stage model certificate, with explicit sparse-zero lifting."""
    import math
    from collections import defaultdict

    def check_solution(data, result, checkpoint=lambda:None, tolerance=1e-6):
        d=data['completed_model'];E,K,S,N=d['arcs'],d['orders'],d['scenarios'],d['nodes']
        def num(x):
            if isinstance(x,bool) or not isinstance(x,(int,float)) or not math.isfinite(x):raise ValueError('Missing/nonfinite numeric certificate')
            return float(x)
        def ge(a,b,label):
            if num(a)<num(b)-tolerance:raise ValueError(label)
        def eq(a,b,label):
            if abs(num(a)-num(b))>tolerance*max(1,abs(a),abs(b)):raise ValueError(label)
        def integer(x,label):
            ge(x,0,label)
            if abs(num(x)-round(x))>tolerance:raise ValueError(label)
        def vector(value,n,label):
            if not isinstance(value,list) or len(value)!=n:raise ValueError(label+' dimension')
            return [num(x) for x in value]
        def selected(options,label):
            answer=set()
            for key,option in options.items():
                e=int(key)
                if e in answer or not 0<=e<len(E) or str(e)!=str(key):raise ValueError(label+' index')
                # Existing files encode selected option index0, rather than binary0.
                eq(option,0,label+' sole option index');answer.add(e)
            return answer
        fleet=vector(result['fleet'],len(E),'fleet')
        for x in fleet:integer(x,'First-stage integer fleet')
        beta=selected(result['preparedness'],'Preparation')
        first=20000*len(beta)+sum((a['fixed_cost']+a['road_vehicle_externality']*a['distance'])*fleet[e] for e,a in enumerate(E))
        eq(result['first_stage_cost'],first,'First-stage cost')
        plans=result['scenario_solutions']
        if len(plans)!=len(S) or sorted(p['scenario'] for p in plans)!=list(range(len(S))):raise ValueError('Scenario coverage')
        complete=[];total=first
        modes=set(a['mode'] for a in E)
        for plan in plans:
            checkpoint();s=plan['scenario'];sc=S[s];gamma=selected(plan['recovery'],'Recovery')
            if s==0 and gamma:raise ValueError('No normal-scenario recovery')
            lost=vector(plan['lost'],len(K),'Lost');arr=vector(plan['arrival_times'],len(K),'Arrival');delay=vector(plan['delays'],len(K),'Delay');yp=vector(plan['vehicles'],len(E),'Scenario vehicles');con=vector(plan['consolidation'],len(E),'Consolidation')
            x={};transfer={}
            for row in plan['flows']:
                k,e=row['order'],row['arc'];v=num(row['quantity'])
                if not isinstance(k,int) or not isinstance(e,int) or not 0<=k<len(K) or not 0<=e<len(E) or (k,e) in x:raise ValueError('Flow index/duplicate')
                ge(v,0,'Flow domain');x[k,e]=v
            for row in plan['transfers']:
                k,node=row['order'],row['node'];v=num(row['quantity'])
                if not isinstance(k,int) or not 0<=k<len(K) or node not in N or node==K[k]['destination'] or (k,node) in transfer:raise ValueError('Transfer index/duplicate')
                integer(v,'Transfer nonnegative integer');transfer[k,node]=v
            yk={};z={};recourse=0.
            for e,a in enumerate(E):
                checkpoint();integer(yp[e],'Scenario vehicle domain');integer(con[e],'Consolidation domain');ge(fleet[e],yp[e],'Nonanticipative fleet cover')
                flow=sum(x.get((k,e),0) for k in range(len(K)))
                cap=(1-sc['reduction'].get(str(e),0))*a['capacity']+.2*a['capacity']*(e in beta)+.5*a['capacity']*(e in gamma)
                ge(cap,flow,'Scenario physical capacity');ge(a['vehicle_capacity']*yp[e],flow,'Aggregate vehicle capacity')
                for k,q in enumerate(K):
                    flow_k=x.get((k,e),0);z[k,e]=int(flow_k>0);yk[k,e]=int(math.ceil(flow_k/a['vehicle_capacity']))
                    integer(yk[k,e],'Order-vehicle domain');ge(a['vehicle_capacity']*yk[k,e],flow_k,'Order vehicle capacity');ge(flow_k,z[k,e],'Z lower linkage');ge(q['quantity']*z[k,e],flow_k,'Z upper linkage')
                    recourse+=(a['variable_cost']+a['distance']*(d['carbon_price']*a['emission']+a['social_per_unit']))*flow_k
                eq(con[e],sum(yk[k,e] for k in range(len(K)))-yp[e],'Consolidation equality')
                recourse+=(a['consolidation_cost']+d['carbon_price']*a['consolidation_emission'])*con[e]
            for k,q in enumerate(K):
                checkpoint();ge(lost[k],0,'Lost lower');ge(q['quantity'],lost[k],'Lost upper');ge(arr[k],0,'Arrival domain');ge(delay[k],0,'Delay domain')
                incoming=defaultdict(float);outgoing=defaultdict(float)
                travel=2*len(gamma)
                for e,a in enumerate(E):
                    value=x.get((k,e),0);incoming[a['destination'],a['mode']]+=value;outgoing[a['origin'],a['mode']]+=value
                    nominal=a['time']*(1+sc['delay'].get(str(e),0));recovered=a['time']*(1+.3*sc['delay'].get(str(e),0))
                    travel+=z[k,e]*(nominal+(recovered-nominal)*(e in gamma))
                for node in N:
                    balance=sum(outgoing[node,mode]-incoming[node,mode] for mode in modes)
                    expected=q['quantity']-lost[k] if node==q['origin'] else -q['quantity']+lost[k] if node==q['destination'] else 0
                    eq(balance,expected,'Every-node flow conservation')
                    if node!=q['destination']:
                        nt=transfer.get((k,node),0);integer(nt,'Transfer domain')
                        for mode in modes:ge(nt,incoming[node,mode]-outgoing[node,mode],'Every-mode transfer bound')
                        travel+=d['transfer_time']*nt;recourse+=(d['transfer_cost']+d['carbon_price']*d['transfer_emission'])*nt
                ge(arr[k],travel,'Arrival certificate including all recovery implementation times');ge(delay[k],arr[k]-q['due'],'Physical lateness')
                recourse+=d['lost_cost']*lost[k]+d['delay_cost']*delay[k]
            budget=20000*len(beta)+5000*len(gamma)-1000*len(beta&gamma)
            ge(d['budget'],budget,'Scenario action budget');eq(plan['budget_used'],budget,'Reported budget');recourse+=5000*len(gamma)
            eq(plan['probability'],sc['probability'],'Scenario probability');eq(plan['objective_recourse'],recourse,'Full scenario cost');total+=sc['probability']*recourse
            complete.append({'scenario':s,'binary_recovery':[int(e in gamma) for e in range(len(E))],'order_vehicle_counts':[[yk[k,e] for e in range(len(E))] for k in range(len(K))],'binary_used_arcs':[[z[k,e] for e in range(len(E))] for k in range(len(K))]})
        eq(result['objective'],total,'Full expected objective')
        return {'passed':True,'complete_for_selected_tex':True,'all_scenarios_checked':len(S),'arcs_checked':len(E),'orders_checked':len(K),'nodes_checked':len(N),'recomputed_objective':total,'certificate_lifting':{'zero_omitted_flows_and_transfers':True,'binary_preparation':[int(e in beta) for e in range(len(E))],'scenario_auxiliary_variables':complete}}


# ========================================================================
# solver_code/solver.py: complete in-file implementation
# ========================================================================
def _define_solver_code_solver():
    global __doc__, _active_deadline, _check_deadline, _solve_core, _wallclock, check_solution, defaultdict, heapq, math, solve, freight_encode, freight_array, freight_axes, freight_actions, freight_matrices, freight_measures, freight_check, freight_policy, freight_cost_bound, freight_select_orders, freight_improve
    """Validate and store the original order, vehicle, mode and incident equations."""

    def freight_encode(values):
        import base64, zlib
        import numpy as np
        values = np.ascontiguousarray(values, dtype="<f8")
        return {"encoding": "zlib-f64le", "shape": list(values.shape),
                "data": base64.b64encode(zlib.compress(values.tobytes(), 6)).decode("ascii")}


    def freight_array(values, shape):
        import base64, math, zlib
        import numpy as np
        if isinstance(values,dict):
            if (set(values) != {"encoding","shape","data"} or values["encoding"] != "zlib-f64le"
                    or values["shape"] != list(shape) or not isinstance(values["data"],str)):
                raise ValueError("Invalid packed freight field or axis")
            size=8*math.prod(shape)
            stream=zlib.decompressobj()
            raw=stream.decompress(base64.b64decode(values["data"],validate=True),size+1)
            if len(raw)!=size or not stream.eof or stream.unused_data:
                raise ValueError("Incomplete or oversized packed freight matrix")
            arr=np.frombuffer(raw,dtype="<f8").reshape(shape)
        else:
            arr=np.asarray(values)
            if arr.dtype.kind not in "iuf" or arr.shape!=shape:raise ValueError("Incorrect freight array or shape")
            arr=arr.astype(float,copy=False)
        if not np.isfinite(arr).all():raise ValueError("Nonfinite freight quantity")
        return arr


    def freight_axes(data):
        import numpy as np
        from scipy.sparse import csr_matrix
        d=data["completed_model"];nodes=d["nodes"];arcs=d["arcs"];orders=d["orders"]
        n,e,k=len(nodes),len(arcs),len(orders)
        ids={name:i for i,name in enumerate(nodes)}
        if len(ids)!=n:raise ValueError("Duplicate terminal")
        arr=lambda records,field:np.array([record[field] for record in records],float)
        term=lambda records,field:np.array([ids[record[field]] for record in records],int)
        a,b=term(arcs,"origin"),term(arcs,"destination")
        modes=sorted({edge["mode"] for edge in arcs});mode=np.array([modes.index(edge["mode"]) for edge in arcs])
        def incidence(selected):
            edges=np.flatnonzero(selected)
            return csr_matrix((np.r_[np.ones(len(edges)),-np.ones(len(edges))],(np.r_[edges,edges],np.r_[a[edges],b[edges]])),shape=(e,n))
        index=dict(k=k,e=e,n=n,a=a,b=b,from_node=term(orders,"origin"),to_node=term(orders,"destination"),
                   q=arr(orders,"quantity"),due=arr(orders,"due"),cap=arr(arcs,"capacity"),v=arr(arcs,"vehicle_capacity"),
                   duration=arr(arcs,"time"),fixed=arr(arcs,"fixed_cost")+arr(arcs,"road_vehicle_externality")*arr(arcs,"distance"),
                   price=arr(arcs,"variable_cost")+arr(arcs,"distance")*(d["carbon_price"]*arr(arcs,"emission")+arr(arcs,"social_per_unit")),
                   batch_price=arr(arcs,"consolidation_cost")+d["carbon_price"]*arr(arcs,"consolidation_emission"),
                   mode_incidence=[incidence(mode==m) for m in range(len(modes))],incidence=incidence(np.ones(e,bool)))
        if np.any(index["q"]<=0) or np.any(index["v"]<=0):raise ValueError("Nonpositive shipment or vehicle size")
        return index


    def freight_actions(actions,e):
        import numpy as np
        if not isinstance(actions,dict):raise ValueError("Missing action set")
        out=np.zeros(e,bool)
        for key,val in actions.items():
            j=int(key)
            if (str(j)!=str(key) or isinstance(key,bool) or not 0<=j<e or out[j]
                    or isinstance(val,bool) or not isinstance(val,(int,float)) or val!=0):
                raise ValueError("Invalid arc or option identifier")
            out[j]=True
        return out


    def freight_matrices(plan,ax,data):
        import numpy as np
        k,e,n=ax["k"],ax["e"],ax["n"]
        def matrix(raw,shape,kind):
            if isinstance(raw,dict) or not isinstance(raw,list) or (raw and not isinstance(raw[0],dict)):
                return freight_array(raw,shape)
            values=np.zeros(shape);seen=set()
            for rec in raw:
                a=rec["order"];b=rec["arc"] if kind=="flows" else nodes[rec["node"]]
                if type(a) is not int or type(b) is not int or not 0<=a<shape[0] or not 0<=b<shape[1] or (a,b) in seen:
                    raise ValueError("Freight sparse coordinate or duplicate")
                amt=rec["quantity"]
                if isinstance(amt,bool) or not isinstance(amt,(float,int)) or not np.isfinite(amt):raise ValueError("Invalid freight entry")
                seen.add((a,b));values[a,b]=amt
            return values
        nodes={name:i for i,name in enumerate(data["completed_model"]["nodes"])}
        return matrix(plan["flows"],(k,e),"flows"),matrix(plan["transfers"],(k,n),"transfers")


    def freight_measures(data,ax,s,gamma,x,transfers,vehicles,lost,arr,delay):
        import numpy as np
        d=data["completed_model"];case=d["scenarios"][s];e=ax["e"]
        reduction=np.zeros(e);disruption_delay=np.zeros(e)
        for key,v in case["reduction"].items():reduction[int(key)]=v
        for key,v in case["delay"].items():disruption_delay[int(key)]=v
        travel=ax["duration"]*(1+disruption_delay*(1-.7*gamma))
        used=x>0;yk=np.ceil(x/ax["v"])
        transfer_charge=d["transfer_cost"]+d["carbon_price"]*d["transfer_emission"]
        individual=yk.sum(0);consolidation=individual-vehicles
        minimum_arrival=used@travel+2*gamma.sum()+d["transfer_time"]*transfers.sum(1)
        cost=(x.sum(0)@ax["price"]+consolidation@ax["batch_price"]+transfer_charge*transfers.sum()+
              d["lost_cost"]*np.sum(lost)+d["delay_cost"]*np.sum(delay)+5000*gamma.sum())
        return reduction,yk,used,consolidation,minimum_arrival,float(cost)


    def freight_check(data,candidate):
        import math,zlib,binascii
        import numpy as np
        try:
            ax=freight_axes(data);k,e,n=ax["k"],ax["e"],ax["n"]
            d=data["completed_model"];sc=d["scenarios"];S=len(sc)
            form=candidate.get("freight_plan",candidate)
            prep=freight_actions(form["preparedness"],e)
            fleet=freight_array(form["fleet"],(e,));first=20000*prep.sum()+ax["fixed"]@fleet
            peak={};rows={};cols={"shared_first_stage_fleet":e,"preparation":e}
            def check(name,res,count=None):
                vals=np.asarray(res);v=float(np.max(vals,initial=0.))
                peak[name]=max(peak.get(name,0.),v)
                rows[name]=rows.get(name,0)+(vals.size if count is None else count)
            def integer(name,a):check(name,np.maximum(-a,np.abs(a-np.rint(a))),0)
            def close(name,actual,expected):
                value=float(actual)
                if not math.isfinite(value):raise ValueError("Nonfinite reported cost")
                check(name,abs(value-expected)/max(1,abs(expected)),0)
            integer("fleet domain",fleet)
            close("first stage reported",form["first_stage_cost"],first)
            total=float(first)
            plans=form.get("scenarios",form.get("scenario_solutions"))
            if not isinstance(plans,list) or len(plans)!=S or {p["scenario"] for p in plans}!=set(range(S)):
                raise ValueError("Incomplete scenarios")
            for p in plans:
                s=p["scenario"]
                if type(s) is not int:raise ValueError("Invalid scenario identifier")
                gamma=freight_actions(p["recovery"],e)
                if s==0:check("normal scenario recovery",gamma)
                x,tr=freight_matrices(p,ax,data);v,con=(freight_array(p[name],(e,)) for name in ("vehicles","consolidation"))
                loss,arr,dl=(freight_array(p[name],(k,)) for name in ("lost","arrival_times","delays"))
                red,yk,z,con_min,min_arr,cost=freight_measures(data,ax,s,gamma,x,tr,v,loss,arr,dl)
                if "order_vehicle_counts" in p:
                    explicit=freight_array(p["order_vehicle_counts"],(k,e))
                    con_actual=explicit.sum(0)-v
                    cost+=(con_actual-con_min)@ax["batch_price"]
                    yk=explicit
                else:con_actual=con_min
                for name,length in (("flow",x.size),("used arc",z.size),("order vehicles",yk.size),
                         ("transfers",k*(n-1)),("incident recovery",e),("incident fleets",v.size),
                         ("consolidation",con.size),("lost",loss.size),("arrival",arr.size),("delay",dl.size)):
                    cols[name]=cols.get(name,0)+length
                integer("scenario fleet domain",v);integer("consolidation domain",con);integer("transfer domain",tr);integer("order vehicle domain",yk)
                check("flow nonnegative",-x,0)
                check("lost demand domain",np.maximum(-loss,loss-ax["q"]),0)
                check("time domains",np.maximum(-arr,-dl),0)
                check("fleet shared across incidents",v-fleet)
                check("physical arc capacity",x.sum(0)-(1-red+.2*prep+.5*gamma)*ax["cap"])
                check("vehicle arc capacity",x.sum(0)-ax["v"]*v)
                check("per-order vehicle capacity",x-ax["v"]*yk)
                check("used arc lower",z-x)
                check("used arc upper",x-ax["q"][:,None]*z)
                check("consolidation equality",abs(con-con_actual))
                reach=x@ax["incidence"]
                source=ax["from_node"];destination=ax["to_node"];order=np.arange(k)
                reach[order,source]-=ax["q"]-loss;reach[order,destination]+=ax["q"]-loss
                check("terminal flow balance",abs(reach))
                check("destination transfer omission",abs(tr[order,destination]),0)
                for modal_incidence in ax["mode_incidence"]:
                    mode_balance=-(x@modal_incidence)-tr
                    mode_balance[order,destination]=0
                    check("mode change",mode_balance,k*(n-1))
                check("arrival including all recovery times",min_arr-arr);check("lateness",arr-ax["due"]-dl)
                budget=20000*prep.sum()+5000*gamma.sum()-1000*(prep&gamma).sum()
                check("shared action budget",budget-d["budget"])
                close("budget reported",p["budget_used"],budget)
                close("incident probability",p["probability"],sc[s]["probability"])
                close("incident recourse reported",p["objective_recourse"],cost)
                total+=sc[s]["probability"]*cost
            close("reported overall objective",candidate.get("objective",candidate.get("objective_value")),total)
            highest=max(peak.values(),default=0.)
            return dict(passed=bool(highest<=1e-6),method="all_original_multimodal_order_flows_transfers_fleets_and_incident_budgets",
                        max_violation=highest,violated={k:v for k,v in peak.items() if v>1e-6},recomputed_objective=total,
                        actual_counts=dict(variables=sum(cols.values()),constraints=sum(rows.values()),columns=cols,rows=rows))
        except (TypeError,KeyError,IndexError,ValueError,OverflowError,zlib.error,binascii.Error) as error:
            return dict(passed=False,method="all_original_multimodal_order_flows_transfers_fleets_and_incident_budgets",error=str(error))


    def freight_policy(data,ax,flow_by_scenario,recovery,preparation):
        """Lift a freight routing policy to the same minimal auxiliaries as the source solver."""
        import numpy as np
        d=data["completed_model"];k,e,n=ax["k"],ax["e"],ax["n"]
        fleet=np.zeros(e,dtype=int);scenarios=[];order=np.arange(k)
        for s,x in enumerate(flow_by_scenario):
            gamma=freight_actions(recovery[s],e)
            v=np.ceil(x.sum(0)/ax["v"]).astype(int);fleet=np.maximum(fleet,v)
            loss=ax["q"]-(x@ax["incidence"])[order,ax["from_node"]]
            tr=np.zeros((k,n))
            for mode in ax["mode_incidence"]:np.maximum(tr,-(x@mode),out=tr)
            tr[order,ax["to_node"]]=0
            blank=np.zeros(k)
            _,_,_,con,arr,cost=freight_measures(data,ax,s,gamma,x,tr,v,loss,blank,blank)
            delay=np.maximum(0,arr-ax["due"]);cost+=d["delay_cost"]*delay.sum()
            beta=freight_actions(preparation,e)
            budget=20000*beta.sum()+5000*gamma.sum()-1000*(beta&gamma).sum()
            extra=dict(scenario=s,probability=d["scenarios"][s]["probability"],objective_recourse=float(cost),budget_used=int(budget),
                       recovery={str(key):val for key,val in recovery[s].items()},flows=freight_encode(x),transfers=freight_encode(tr),
                       vehicles=v.tolist(),consolidation=con.tolist(),lost=loss.tolist(),arrival_times=arr.tolist(),delays=delay.tolist())
            scenarios.append(extra)
        first=float(fleet@ax["fixed"]+20000*len(preparation))
        form=dict(preparedness={str(key):v for key,v in preparation.items()},fleet=fleet.tolist(),first_stage_cost=first,scenarios=scenarios)
        return dict(freight_plan=form,objective=first+sum(p["probability"]*p["objective_recourse"] for p in scenarios))


    def freight_cost_bound(data,ax):
        """Nonnegative shared-fleet, transfer, consolidation, response and delay costs can be relaxed."""
        import numpy as np
        d=data["completed_model"];n=ax["n"];dest=ax["to_node"]
        if not np.all(dest==n-1) or not np.all(ax["a"]<ax["b"]):
            raise ValueError("Expected the original acyclic corridor ending at its last terminal")
        edges=[[] for j in range(n)]
        for u,v,c in zip(ax["a"],ax["b"],ax["price"]):edges[u].append((v,c))
        travel=np.full(n,np.inf);travel[-1]=0
        for j in range(n-2,-1,-1):travel[j]=min((travel[v]+c for v,c in edges[j]),default=np.inf)
        unit=travel[ax["from_node"]]
        return float(ax["q"]@np.minimum(unit,d["lost_cost"])),unit>d["lost_cost"]


    def freight_select_orders(data,ax,flows,recover,preparation):
        """Admit the source's complete order routes only when their shared marginal cost is covered."""
        import numpy as np
        d=data["completed_model"];K,E=ax["k"],ax["e"];S=len(flows)
        probs=np.array([s["probability"] for s in d["scenarios"]])
        pre=freight_actions(preparation,E)
        quantities=np.stack(flows);unit_vehicles=np.ceil(quantities/ax["v"])
        cap=np.zeros((S,E));increment=np.zeros((S,K))
        for s,x in enumerate(flows):
            gamma=freight_actions(recover[s],E);sc=d["scenarios"][s]
            red=np.array([sc["reduction"].get(str(j),0.) for j in range(E)])
            cap[s]=(1-red+.2*pre+.5*gamma)*ax["cap"]
            tr=np.zeros((K,ax["n"]))
            for mode in ax["mode_incidence"]:np.maximum(tr,-(x@mode),out=tr)
            tr[np.arange(K),ax["to_node"]]=0
            served=(x@ax["incidence"])[np.arange(K),ax["from_node"]]
            delay_incident=np.array([sc["delay"].get(str(j),0.) for j in range(E)])
            times=(1+delay_incident*(1-.7*gamma))*ax["duration"]
            arr=(x>0)@times+2*gamma.sum()+d["transfer_time"]*tr.sum(1)
            idle_delay=np.maximum(0.,2*gamma.sum()-ax["due"])
            increment[s]=(x@ax["price"]+(d["transfer_cost"]+d["carbon_price"]*d["transfer_emission"])*tr.sum(1)
                         -d["lost_cost"]*served+d["delay_cost"]*(np.maximum(0.,arr-ax["due"])-idle_delay))
        totals=np.zeros((S,E));vehicles=np.zeros_like(totals);fleet=np.zeros(E)
        accepted=np.zeros(K,bool)
        for k in np.argsort(probs@increment,kind="stable"):
            next_load=totals+quantities[:,k,:]
            if np.any(next_load>cap+1.e-8):continue
            next_vehicle=np.ceil(next_load/ax["v"])
            next_fleet=next_vehicle.max(0)
            con_change=unit_vehicles[:,k,:]-(next_vehicle-vehicles)
            cost=(next_fleet-fleet)@ax["fixed"]+probs@(increment[:,k]+con_change@ax["batch_price"])
            if cost < -1.e-7:
                accepted[k]=True
                totals,vehicles,fleet=next_load,next_vehicle,next_fleet
        return freight_policy(data,ax,[x*accepted[:,None] for x in flows],recover,preparation)


    def freight_improve(data,raw,started):
        import time
        import numpy as np
        ax=freight_axes(data);sc=raw["scenario_solutions"];out=[];recovery=[]
        for plan in sc:
            out.append(freight_matrices(plan,ax,data)[0]);recovery.append(plan["recovery"])
        baseline=freight_policy(data,ax,out,recovery,raw["preparedness"])
        if abs(baseline["objective"]-raw["objective"])>1e-7*max(1.,abs(raw["objective"])):
            raise ValueError("Sparse policy disagrees with the source routing objective")
        bound,drop=freight_cost_bound(data,ax)
        # If every route's freight charge already exceeds the lost-sales penalty,
        # remove that order from the constructed routes. This releases capacity.
        # Save the complete original heuristic's cost for reproducibility.
        for matrix in out:matrix[drop]=0
        pruned=freight_policy(data,ax,out,recovery,raw["preparedness"])
        choices=[("source residual-capacity routing",baseline),("remove dominated long hauls",pruned)]
        choices.append(("admit economical source routes on the shared fleet",freight_select_orders(data,ax,out,recovery,raw["preparedness"])))
        if any(recovery):
            stand_down=freight_policy(data,ax,out,[{} for _ in sc],raw["preparedness"])
            if freight_check(data,stand_down)["passed"]:choices.append(("release unnecessary incident recoveries",stand_down))
            choices.append(("admit economical source routes without incident recovery",freight_select_orders(data,ax,out,[{} for _ in sc],raw["preparedness"])))
        for matrix in out:matrix.fill(0.)
        choices.append(("full lost-sales alternative",freight_policy(data,ax,out,[{} for _ in sc],{})))
        name,answer=min(choices,key=lambda x:x[1]["objective"])
        checked=freight_check(data,answer)
        if not checked["passed"] or bound>answer["objective"]+1e-5:raise ValueError(("Invalid freight policy or bound",checked,bound))
        upper=answer["objective"];gap=(upper-bound)/max(1e-12,abs(upper))
        answer.update(status="feasible_not_proven_optimal",objective_value=upper,best_bound=bound,mip_gap=gap,
                     validation=checked,solver_metadata=dict(raw_status="source_constructive_incumbent",runtime_seconds=time.monotonic()-started,
                     actual_counts=checked["actual_counts"],method="Original residual-capacity shortest-path heuristic and complete source feasibility replay",
                     source_heuristic_objective=float(raw["objective"]),retained_policy=name,
                     policies={key:float(value["objective"]) for key,value in choices},dominated_orders=int(drop.sum()),
                     lower_bound="Each shipped unit pays at least its cheapest physical path, or the lost-sales charge if unserved. Other objective terms are nonnegative."))
        return answer


    import time as _wallclock
    _active_deadline = float("inf")
    def _check_deadline():
        if _wallclock.monotonic() >= _active_deadline:
            raise TimeoutError("Instance solve budget exhausted")

    __doc__ = """Full-size stochastic intermodal feasible routing, fleet and resilience certificates."""
    import math, heapq
    from selected_model_check import check_solution
    from collections import defaultdict

    def solve(data, time_limit=3600):
        _check_deadline()
        d = data['completed_model']
        E = d['arcs']
        K = d['orders']
        S = d['scenarios']
        N = d['nodes']
        modes_present = set(a['mode'] for a in E)
        adj = defaultdict(list)
        for e, a in enumerate(E):
            _check_deadline()
            adj[a['origin']].append(e)
        scores = [(sum((q['quantity'] for q in K if q['origin'] == a['origin'] or q['destination'] == a['destination'])) / max(a['capacity'], 1), e) for e, a in enumerate(E)]
        beta = {}
        spent = 0
        for _, e in sorted(scores, reverse=True):
            _check_deadline()
            if len(beta) >= 2 or spent + 20000 > min(0.4 * d['budget'], d['budget']):
                break
            beta[e] = 0
            spent += 20000
        plans = []
        fleet = [0] * len(E)
        allpass = True
        for s, sc in enumerate(S):
            _check_deadline()
            gamma = {}
            budget = spent
            if s:
                for e in sorted(sc['affected'], key=lambda e: sc['reduction'][str(e)] * E[e]['capacity'], reverse=True):
                    _check_deadline()
                    if len(gamma) >= 4:
                        break
                    cost = 5000 * (0.8 if e in beta else 1)
                    if budget + cost <= d['budget']:
                        gamma[e] = 0
                        budget += cost
            caps = [max(0, a['capacity'] * (1 - sc['reduction'].get(str(e), 0)) + 0.2 * a['capacity'] * (e in beta) + 0.5 * a['capacity'] * (e in gamma)) for e, a in enumerate(E)]
            residual = caps[:]
            flow = {}
            lost = []
            paths = []

            def find_path(origin, destination):
                _check_deadline()
                todo = [(0, origin, ())]
                dist = {origin: 0}
                while todo:
                    _check_deadline()
                    cost, u, path = heapq.heappop(todo)
                    if cost > dist[u] + 1e-09:
                        continue
                    if u == destination:
                        return list(path)
                    for e in adj[u]:
                        _check_deadline()
                        if residual[e] < 1 - 1e-08:
                            continue
                        a = E[e]
                        new = cost + a['variable_cost'] + a['distance'] * a['emission'] * d['carbon_price'] + a['fixed_cost'] / a['vehicle_capacity']
                        if new < dist.get(a['destination'], float('inf')) - 1e-09:
                            dist[a['destination']] = new
                            heapq.heappush(todo, (new, a['destination'], path + (e,)))
                return None
            for k, q in enumerate(K):
                _check_deadline()
                remaining = q['quantity']
                pp = []
                while remaining >= 1:
                    _check_deadline()
                    path = find_path(q['origin'], q['destination'])
                    if not path:
                        break
                    amount = min(remaining, min((math.floor(residual[e] + 1e-08) for e in path)))
                    if amount < 1:
                        break
                    for e in path:
                        _check_deadline()
                        flow[k, e] = flow.get((k, e), 0) + amount
                        residual[e] -= amount
                    remaining -= amount
                    pp.append(dict(arcs=path, quantity=amount))
                lost.append(remaining)
                paths.append(pp)
            vehicles = []
            consolidations = []
            transfers = {}
            arrivals = []
            delays = []
            cost = 0
            for e, a in enumerate(E):
                _check_deadline()
                total = sum((flow.get((k, e), 0) for k in range(len(K))))
                v = math.ceil(total / a['vehicle_capacity'] - 1e-10)
                before = sum((math.ceil(flow.get((k, e), 0) / a['vehicle_capacity'] - 1e-10) for k in range(len(K))))
                con = before - v
                vehicles.append(v)
                consolidations.append(con)
                fleet[e] = max(fleet[e], v)
                cost += (a['consolidation_cost'] + d['carbon_price'] * a['consolidation_emission']) * con
            for k, q in enumerate(K):
                _check_deadline()
                arrivals_by_mode = defaultdict(int)
                departures_by_mode = defaultdict(int)
                ar = 0
                for e, a in enumerate(E):
                    _check_deadline()
                    x = flow.get((k, e), 0)
                    if not x:
                        continue
                    arrivals_by_mode[a['destination'], a['mode']] += x
                    departures_by_mode[a['origin'], a['mode']] += x
                    travel = a['time'] * (1 + sc['delay'].get(str(e), 0))
                    if e in gamma:
                        travel = a['time'] * (1 + 0.3 * sc['delay'].get(str(e), 0))
                    ar += travel
                    cost += x * (a['variable_cost'] + a['distance'] * (d['carbon_price'] * a['emission'] + a['social_per_unit']))
                for node in N:
                    _check_deadline()
                    if node == q['destination']:
                        continue
                    num = max([0] + [arrivals_by_mode[node, mo] - departures_by_mode[node, mo] for mo in modes_present])
                    transfers[k, node] = num
                    cost += num * (d['transfer_cost'] + d['carbon_price'] * d['transfer_emission'])
                    ar += num * d['transfer_time']
                ar += sum((2 for e in gamma))
                delay = max(0, ar - q['due'])
                arrivals.append(ar)
                delays.append(delay)
                cost += d['lost_cost'] * lost[k] + d['delay_cost'] * delay
            cost += sum((5000 for _ in gamma))
            errors = []
            maxflow = 0
            node_balances = defaultdict(float)
            for (order_id, arc_id), amount in flow.items():
                arc = E[arc_id]
                node_balances[order_id, arc['origin']] += amount
                node_balances[order_id, arc['destination']] -= amount
            for k, q in enumerate(K):
                _check_deadline()
                for node in N:
                    _check_deadline()
                    bal = node_balances[k, node]
                    expected = q['quantity'] - lost[k] if node == q['origin'] else -q['quantity'] + lost[k] if node == q['destination'] else 0
                    maxflow = max(maxflow, abs(bal - expected))
                if arrivals[k] - q['due'] - delays[k] > 1e-05:
                    errors.append('physical_delay')
            for e, a in enumerate(E):
                _check_deadline()
                total = sum((flow.get((k, e), 0) for k in range(len(K))))
                if total > caps[e] + 1e-05 or total > vehicles[e] * a['vehicle_capacity'] + 1e-05:
                    errors.append('capacity')
                if consolidations[e] < 0:
                    errors.append('consolidation')
            for (k, e), x in flow.items():
                _check_deadline()
                if not 1 <= x <= K[k]['quantity']:
                    errors.append('Z_link')
            if maxflow > 1e-05 or budget > d['budget'] + 1e-05:
                errors.append('flow_or_budget')
            allpass &= not errors
            plans.append(dict(scenario=s, probability=sc['probability'], objective_recourse=cost, served=sum((q['quantity'] - lost[k] for k, q in enumerate(K))), total_demand=sum((q['quantity'] for q in K)), lost=lost, order_paths=paths, flows=[dict(order=k, arc=e, quantity=x) for (k, e), x in flow.items()], vehicles=vehicles, consolidation=consolidations, transfers=[dict(order=k, node=node, quantity=x) for (k, node), x in transfers.items() if x], arrival_times=arrivals, delays=delays, recovery=gamma, budget_used=budget, validation={'passed': not errors, 'errors': errors, 'max_flow_residual': maxflow}))
        first = spent + sum((v * (a['fixed_cost'] + a['road_vehicle_externality'] * a['distance']) for v, a in zip(fleet, E)))
        obj = first + sum((p['probability'] * p['objective_recourse'] for p in plans))
        return {'status': 'feasible_not_proven_optimal', 'objective': obj, 'bound': None, 'gap': None, 'first_stage_cost': first, 'fleet': fleet, 'preparedness': beta, 'scenario_solutions': plans, 'validation': {'passed': allpass, 'scope': 'all-node flow balances, all-order demand/lost sales, every modal-link scenario capacity, integer vehicle and consolidation counts, corrected physical lateness inequality, binary path linkage, finite resilience budget, nonanticipative fleet maximum'}, 'algorithm': 'full-network residual-capacity routing with consolidation, finite preparedness/recovery portfolio; heuristic upper bound, no global optimality claim'}

    _solve_core = solve
    def solve(data, time_limit=3600):
        """Run this instance with a real, per-instance wall-clock deadline."""
        global _active_deadline
        started = _wallclock.monotonic()
        _active_deadline = started + float(time_limit)
        try:
            answer = _solve_core(data, time_limit=time_limit)
            if data.get("freight_corridor_layout")=="source-order-arc-v1":
                answer=freight_improve(data,answer,started)
                _check_deadline()
            else:
                answer["legacy_validation"] = answer["validation"]
                answer["validation"] = check_solution(data,answer,_check_deadline)
        except TimeoutError:
            answer = {"status": "time_limit_without_completed_certificate",
                      "objective": None, "reported_optimal": False,
                      "validation": {"passed": False, "reason": "No complete certificate returned"}}
        finally:
            _active_deadline = float("inf")
        answer["configured_time_limit_seconds"] = time_limit
        answer["elapsed_seconds_current_entry"] = _wallclock.monotonic() - started
        return answer



# Embedded data: zlib-compressed original JSON/GZip bytes, encoded with Base85.
_EMBEDDED_DATA = {
    'instances/I001/001_large_3.json': (
        'c-rlKTaP5ib>{m5`yUzu7?1#}9On{oA`I+<Auo1~y?7yMpA2oI*;7NdInzDr?xDn$1&}gjQ?k6IElai~+JX$PC2MU;hAo@A`eA>{vYW#v|AqZdR#kUbW@OD&'
        '%~U75rU;3gsmh9oJeTiWBI2CS|J#4FvvceI@zL{l$M<$`k5BfG5AL5H939^Jm7UM~cUQhWedYcbAK!ZK-M{+aPygxsogaPh%{R~A{>k}2|MS^fZ=8SqAJ4!3'
        '!-wB}{p^iD+WE+*K6~`BlheHy#yg)pJ=%Y9@8tAgf9Jpa`hWg!AHDTlYt+NNd(Eh4Kl}0dtKU8Qt8bqD?9GR-{qe(pdF%b3|Ka;Tef!}%zj*l0cRu)&cRu*b'
        'KfU<z5!QI`;D7G<N_UT*|E=-<>A}m*Fz0W-diKLN&%XMN^H+a*{`R-e-~QJ58*iPz{kQ-6v#*|g^-Jf!k3W3#BlOXo_y6{9-+TAf$$Q|Vvv2?8{qMYrxz4}w'
        '^Ru7+#Q!k;*&7eP^2PVR_~Wy8e*D4jy?OqXuRr|J>;L+*FQ5I<SI>U--N}dZ&wuM9JQ@8bU!9Hq#u=#eXFquF7k~cnN8iAYeZIF|pMLo6@4x@e*YUOwfAO`+'
        '5dZJh*UsPm{`pV8^YEYk;e)qdJ^%YJ;(_zu`J4BD{>|9~Up#yJd!W>N?|%QicmMAE8-F($3KQKvI5~dM@Neg2e|)%id~kGv2{FmpJAd*1|N7yCq#u0yyC5}&'
        'xuECm@&3Vy)AD8fWDk5f0WE)X@+H20Wq0pacJRJ?=YRTxv$y_w^1_%de2hTXc~X9PHYk4gVE5oxb|&;Yz)M`E;rS2$@$AR{fH5Y5vv8O@|Knu$^Lx*|^aU)U'
        'dD9brp|Ah$+1Fls$ti(_z4z`{oJv1>4HG!e{^c*;|LNaN2fbv()j>atL0_s2=)=sD{}Dq@M*Q@QlrN26*`1Mdo{GNIuYLc$pL`1oZU%IofAH!zKX~nH4UfJu'
        'q0EH36IxwaumAe3*C)iBJ_ud;;U9J%eCzeAQZW^<fBf$IU;dki|NMjZ|M>6EzwzVq@4PYpi;HK^zVzC|cix>0J$Zdl<KbWap9w+QFMDtA;Ba>zFM4{6Kb_9M'
        '?}Qs?@4RvT+8@3DlfORy^KV1&&wubH#CGx;6ONsI>3@IB|MPo4`FHRA;#=?k^v`~IGVj#|&Q$Gkm}czv-u;7z|MaDY|MGi1G`p(07e58X@r%n904L@Ln^Lz!'
        'S1jU9(C>TDor}TF-u(Xg+h3kc?-KsA@1B485AfJzlF7hxOms3|{2Ei9z4g@=w?6ot@14EzyBO)0r^|oy2M>Se=l*Cj`<2l?_{-Pdf9FpwX@WOtmVWUjlLsJK'
        'AN<){ZPwj67~j3UdvEXl{e#07F3}#}930+%aJqYY?{shX#DR4p#~0t@iNo>fXOE6w+P%Mb4D>!7ANvEhCg5`Z`(Hc%@*keP`9)~;<y!Hh{iBo9)-NV_R(baJ'
        '_}<>(?bg#%g=vJN_L~dr+r7ZPiMhHY@7X)weDB9!p8MIoqub-V?R9<cJ7<3ZRruc7-@iJYY4(dRT$2CtH@l}tyA3_tg!=9O`rA7nnd<D<fA~=!yGy&#;RBdK'
        'EaPNuVZZ&W_^k`n;veoE@3(&UpYXfi__ebiTuj-arvLEy@$v4_9VqWTP~hP7pgsF1efEZEvtjOz4?j{P@<-=>`22(0FN{z9`8H)ozgnZ>M9xl+AMBq#I39N-'
        '&B^kcpYD7A$+!5)!R_aE+&_74XMgYh-u}VqE4walUzl5(ld5;D$(I=F&hgPb40d!m)N?z}KRAH0_=x!Cc<=D!{?YMiWrhi*r;~Kae(^P?IXXUg;o$JO9lXKm'
        '!C~XcJh$_i2YZL7m~np83rbJNt?=N22<}$xJ%4bwSvH<@V}5&g@^V)`m{RTwHI7{PQ!X6$j}FHG_Ff5hRJ`K<EF|vel8kfjch#sZ9A>)e(HxKGhq~fOEndq!'
        '8+ZQipX{{J+D+KJCou8Cs<M3_jJS&x-G^E|I6RmPc=2ltdqL>QADaJ6h+c=&&tJG^SAFtZpM2%;^u@8e(|7ld;a|h*j*qdLy}LVij>iWtym-1Z9qz)pyHxhO'
        '2Zt~D*c`%z=hvv;(Szgt@!arxckjNk^TPOWe7tu$zP;m=-`PJpI==0)dWjVi1)Vb=m($I@({L$V{#g@A%=rrV;x`(7n4|u$U8=_1=bv)coxFH({~knh=Tmrp'
        'Jau>Ok&nY@9o;>+-TZjx<721N1q(iXxty!7)J2|MnqTD3PUKO^$)3CV*~fS!`SOELKi3|GJEQ1`D9HRMgptd_aip>uODWHfBcq%}7LB8oamX~b*OODAMdQTU'
        'dSXiL^`xM2(Kx9y4rpO9wyCU^c+oi487Gbch1NJ>WJYDtIJv^FQiM8mj<oQ-O69$ha)<BH@<M)5=nND_IV5cps3cqXV$_vq8F49{H!Ec^rHL!7*A%!*qQwi6'
        '3W+T6yhw*p;Ieo<HIY^kX;a9GriBB=nheFZj)f7aEnZPgsLiyqqF`nV2eQgQnp1m0F)juV$~A2@qRv2~x^SRUQ4cnbZQg63#jqGEZ$>$2dqwFHIK)(0QI4@A'
        'jg)mEt+|HORze41L$-xt#5Jhq5UH*DB)kwpSSvJQjU5cJ5Eg10*T6bi>ToTlu$XJ90!CJhI)a^eF|n-zMuE6vhKzJE`*RH*IdoMm+Cs_ZQc-@%)|SUiyb!M?'
        ')C??T=?rAD5JaTrf2ftxCXvcw5((E-O;YIs|H5IUq8~wtJDv>3#T3$-5UHdV?rT|W86{R^D0SWomQiIffl^HvIdouF@*{X}6_(|aQdfv{G4E?q9mP79NJ?7l'
        'HI~Y&Nwki7=p!IRYhoRvc2*Qpx~gZD5c47m*xfrhIe6jF9r>33J&gxiGtS)d=ei$q?L(=3sI?Dc?ZZ_2&}tv%TRo(^8pKpzrqqUm%UAof`r=f5bE>{NRo|Ve'
        'FAo={=bd^2usW}*<bpR+`?N|6uF`_*LQtgzS82gjT5y#XT$Kc_z8m+-LNzL_QjM#WkSZmlN(rg!LzNOzrG!)|AyrC9l@e0rvQ*y<=u*RsX|`mRZkS~-F4GNn'
        '4^B?6<~DBqhl`}e^Lr=wHz?g?FYX^7eeU4i!RafbD=BpU)$YA%p5kgc;uA-Ex92hnpV&K?PceLQyjRO8_@uk1$9pf2@9v%++#Bz{c=X`7om^-}pQQ3m_YU{R'
        'yD#0_`Q@Dyx-)hj%AvE0&NGnV3g~`j_ulToZ`D^4L#Ry6t&b;@QNTZa47ymzy}i@pgU|WeKE8K%|H0jcBM(jv4qw>$k08!5{xsgXb98(UUyW{E$%b|J31+FV'
        '{j2J;J9*ACP4}JO6MTh}H(SZ^_~hX3!PwWb=jqHzj{B<U+&>;;p7HI&@kyIO<Ig;ppxdrLbaZmy<F__SE_O908MQf5`4D&RjQ5*F_^%)CACDmxCp#`~7is04'
        '=U>6^e(8$Xe_<}`d%Ab$&Tg}@wqRn43nu==`1XT+OnW@uKLW{L*>QpNX=Q%eim=Rn(xS`p`1t6->4NnvTF$>eY_^tn_U?kQZW3RHR_>j?*hc}^%iWXD9-QvK'
        'xM0S-V8%~2KgN`&M>~5jL#TZLJ3emp^;@!h@&G)5Wt*haF9q)O=<v`rZBCdV@paV-BdVwtyrkGwEzfjRnDO!5!`=HY9`ubr7wKG?fU6Twb%Onc6U6!iRGlEi'
        '>I{1eXUI#<z<n&+?_k^&He9~Nl^HH4z8qg#qkih+yFO;T1eXW9FHMB~>PPpF9q(UiAaWG0Kw51(a|UWh$G08B8gI9;U!TCENB8c&vU4)N3o!<2`i|7j#2?<7'
        '+b5j<_{tX2q7klmqSaw$n@<z@Zbtg=hX)SP7|L<|_~7{mja?m|es(-Q#9QuQCbtKby@snBi>{;>wA_8^!X!>oXfq<!_isPn8TsnB`9fExAMRdmfE~=e!{r-X'
        '*-n7#aeQy@?!}P12Zy)EZnVM`dp29u{)^xr$a#F=$C>6$$zB6F<J*^RNQ((O@naNzY3JxpV*^fhfFl=2bguX#7du<W4&Ad&pT%s57<bBtU%E2X?FSR9ctPz)'
        'ag&=-bmqNY-Jz;%l7If<2nf8Y2Yz<!?%pdGa}i%q@a1`6oarN7LG773%GJ*%+UPDwOB?U>>Uf;9!WUjlnE!Y(aPw?u>|ee3X3itIcmM9#x!cg;s!+B)$4-3O'
        'iA_6kX(uM_#G{>9v=fKUV$jwHrTxLxu(BIccEibTDA^4oyCLL7_}KoWvtsHjnL2Cc&YHPP-_Dx3vu5tBnLBId&YHQiX6~$+J8PECnx(U5=?X<>&C*%3bk;1L'
        'HA`pB(pj@~)_f6wT^tc=j+R^z?yHvjXqKL-WMppLp38aEqP_-E8klUyS+fA5QN)o1fjUN^qG>MedCOhd##(2|QYcxB!m4G?k(j}0H^O;&{Nlm>-SO^~CushO'
        'I|rW|PY)|hVxGC5PtQrtzPC}-7y(vRtZ>lzRdnK($;*ZQhsO5~PEID|3!|&K!&`IT%(+J=NBak`WwR3q6~F2j#NM5~`S^2<7k+p0^8RSoZCk+c7C&n&r!B{y'
        'F^<otj2@5WHYy?JY?3MP+@AI&$4iQ#__j+RqcC^=;`%tAM=4{WLcu6XNt@5`xE563GW-TJoR(*JkrA-E6v`5{@Z1rI8OLc96LCsWLM#+@KI3q0948%xNK&#H'
        'Y>VV18_#oE3#xB<e#3b_zmfJ>JU8{TL*njRi7Im^LN0mE${;e_x6IKv>o7cT4jNGm97%;@+<a_rG4v^6`<CZ7oaelJkVbxDl|vJH8D*ua2S<f-vS3;)Cxsg~'
        '4AVy@F$YPeIhZBV&1X8T1KhVvzv)cR%SUR_kD79hu_Whfo#%yvMRjKn0Uc2uC{*(WLi(hrN(h^e?Rg#0zUBDM=J@iko(sI946tM?xs=Qmj?0LmkS1dip_F78'
        'Sm!(v%fdkml?)TZn-A-2K=m!lZ#c{6&u~5-&+)R^Qp^$wlmu?q-8aj`mc)sjQcOIM`<4P^FI!~GR?0H~?Jbr*C2Zd^{l+uhmgl;LQAF^S7;I05e=1z(k*IHL'
        'Siqyit*wn~LwE9vbR`u5)3Mm}48&=+7I@$C{D$*<c|A9TYQZ?>%qdYQTF<;j(FnGSS%UvGRN|F01-P6nrO-3Laj|tE`<CN3n&Y&5sD|(-rVz4-Ap{F^6)`Ry'
        'I5j*&k_&_)hBA!*rr@~x?d_1XXw1*RCTd;>tZ!L<!&#n|X1OG<l~4lQvrvj@{m^3y6f{c-?liFulaGlbh24=DNx}2Po6qtVKc5n?Z&`k`S*~GemZv=8Vo4Q%'
        'X~ja_djqC((cpO-@vV(v+_x}d1-Id4=A255oA1B182XfuearKk&hzE<JeQF$r%Z{8sKzSGHD@D|6!55qmgjVBESHfKcyL$(Oc5n}2B1Bx1KPJNzu7G3<uk6V'
        'qnN2^R?;X5;9if@LP@0%2(HXl$}lG%#rJ`@Kt!1`oXN8JTxVGawr{z9^SQqKp(s_asLP0b*nr<$Ps#XM!>C1!KyeGh9EwUK6IMSEr3f8E>(s_Z!aJ=4-nT5j'
        '*(}%PPd@5MJ<$;hytK@zj_f6vXbGhNPVpQMbn=l9r77hSli4#6r>z6jxBR}r{HC<Ztz(YhHvF*&&#Z^tQCWq(C^L)BRcpRZcE_A4=R#O4QP_NjQ(6b0ZyA1*'
        '8NR%RtBi;=6T%(OUs{jPMmgrd-eZ7ciDe+4%}-Xdi(XWbH1A(-B+Jt}Kz+;d8_x3OVLjO>g4P9iDJ4j>`j!euN|{OyDTX*u0){|+PLaeQcR5Dce3p~00ob=J'
        'zu_$B<?Dx-pCE)gl#*!*rCvS+0zpv|;xZM@nTKL|Dk6nqASxu~892}!*MaO?mfvia$5m<ys45fXR7y0azM=xbB;}-9yu3gjtf+wBgCxsAi$pk`8_)E(4rJdl'
        '{iZX0h23%<ITL*^vIwbZ{U)MhCRINs5hH8N18tkC6bX_wNP&26{*7Z<1GH~BezQ4F%U?HEZ*CegSs{0hxaUlB(Le%7Eji<VG*B{z;Y0e7Eh{19XW(Q6@fu)#'
        '%ki7daayJJn~o$VR<%rmAgq4av4mK}lq7I-WpNni&Af<-N-{F9ZSV}_VrU(}zUBE1=eaD;b1pIhVw(lZ!PKfe_d`-SCC)&1jh2VmSyAs=YbC*h^dlOy`QF=F'
        'kbTSXo6Yg%PcxT1A}uKguW%of>#&|AX3l=u7)-TbL)GXu_R53=H!g<s44iVLunt_`^8AMLoR{A}H5(<$szB~g63rL>xvU#fqzUF!6n{!X)eT9?mQ1*iDnAQX'
        '7ScMPearHj&2nC$q`-)*<Q#J<ASUIW#yTN#DLE9&Y}vP02H|>B!KA>(<e(9Yv9kGG&+EYUE!S^8*H<_M7e|inrkso4LCRHl4_<=bO3(}k$_A?ISw?0+cXA`c'
        'j3sS8%XJ;_zGeB%W_elVh7uSKT$e0xjzax#vtKiIRQFP0nsulfO3ejG)o5Bu>xAY;a=feq*0&tL(Hy7ctNrEd*8(y{nsn6YDIH>v3W+&3WrR2lRXT(%kg*pZ'
        'ZLUmhemch10P9<p-*A@m^6405-&#qjL?K477VA-(g(&Pd2O^Uf1{~<5gs7DmluIg{ZS(tDb65woZ+U*hc`nNbX$9+04#hjuCrMPt_GV9o631Kwu2UHb+kH=k'
        'U}Yp|M4-0$yQp~`*uLfY4d=NmAE;$Q6c!2@afxPH?|LgKQl<i6_ilPJkPpY+CohS`R8-){Jp(+~bzu9J=Qo_^v_fAUuhX4#@w&X;V=_y%ua1}g)FL?tqm;ui'
        'r9C-}ltfe&;i4jLd<Kp<%R0b)%k-Ph^c8}&C?i2A7MY2?^KFIYHi|Kk#cY8os10)}D&<kYIx}aXT$DF|3)R+v>|2K4XofF;AyM<F7yw%(2RLwAJrWg0O$~2~'
        '2HXdv4s(aWMt-)M70U>!!p}fGu(%FP-*Ws$bDYac{Wcg3jY-{mqukSP!@LfEQ3}y_TL<g6;m0F1V+jyE-uxX@F6#jHEzfT{&zC>+sNN(m=8!!Rqt$!Iag@Dn'
        'RUq|rjSN&ND0(Kw>l=7JhLXzWpM|1z0Q;8XH@aSP9o0WM-s{c5WE$mMqNruRrNCB=&)5(ckrWa#?Q`9nV~^rE#|12xM|a4JDdiNJl4K!2diRu;U^(})Jn$oV'
        '9@677{VCT7%FA+GB#q#ydn!w;6swkh6HwZsh?zwyxwr4>+F1@u9*TgCB0}Ec*fyT$dBw9(3wR!tN8Z@dj~AIqwFW=a$h^O-|I2{yHW<qj;HG5re?@tWOUE~z'
        ';bql}X^+5lf~tEqErwKYZwy>lAip9k4^0cD0fAjKG#BL9xAoG-^ZYR`p!Sp&SOo1k;gtaDAYq0ES9eZ9YbBzRpkUE**1`0gM($@yu?VxC^)WV2Z#>smZK$(='
        '>FoU%5*#xQeq$w7?K#L%f<^?yL|}Sv|An<P-9|<Ro&%Y3%JK}jaJ-f}k7YzfLPGduDpIt5=23HskwS@yB?A@)>RvB~2&2GnPhe)DZPmZta;|#^cY9f$5OxQc'
        'YAq>&lvT$)j6}dqhJsn}%IJOQ&X4A~Jjr(Xh*SebuX7`upKgz1?bq`7NT$yp8+>}m&g&@QD|y736L`)RVwRrvcu8_l&C!Sqe;%rRy(xQJJW?#xu$*nJ?v<**'
        'ZJGYz2KPr7l@MDR-6f845s|<!k@b^M06y4r{KMuQ>_POwz&(TCDJdDlYf2jr?(*n^60$-?i82aaDuNLDi01h_UzchgDdF4Hv=TR_fz%ueFcP!GzK*;t>bgp;'
        'ZjB?+6cd5pD)8Iu7nNcJodY8HVD7dLbWth8*MwyHWr|2~TaCZhlrKPauiNasjf-DK38~Z>9vN7U{|S8h+)B<~AF2yNhh`mx{4Q)%+jyTnt>M-&blkC;%&YSj'
        '60RSHGLPT_=M2}$k46rq<O)B+d-ZuG-%_@<1y*W~xMlf=*^)ncKTX5($nIUOg&8h;<YI;DL0ZH=5RF0z=a_XUWcO7>L-3Hfsd%#K$gYpEyOLKq=c;hsKtzj0'
        'ORV=(${}UAcw$9Z3zdP+xpIQ*78#*MVcnj8TkT|Xq!Fl?Ba{a5nNhvBPL7<_VrqKYP_cnHp0EVY!MspVFx%c<=so|o2-nl7Sn^w?u{jG-@3a!LaX?s96eOqK'
        '%cpC{b&Hwccd%k9*4h!+NRR!|EVosPf%zc`xNQh^Q;4~z8d$IrbGGDHeN_f321Z6rI2mAD9_IkujfZtx!?ETq$2YRX;{sR*QN-^76rCi{>)YkYPrybvc<}1|'
        'O7bwUuFV-9I2_S@Lx9T0qq?l4EL4O?RANC)?uUy)kGEbD#o{4(B0qqZ22%1ARs0k-T*>q-_-?e8yT)6Vf0*}8ALAU<3cxNSa5Dy><k+55J@=Npy|EudN(6B4'
        'ZGXCUWar41Af6IqtMAiBrePk*@#T}PF^|A(FX2ai50PT(QF8OX*8%i~nhjJ2ERQT`^3J>F_YiIKYlfs1&$n(leq-HrS(W9BP(6-PrjWr*&#_qU>356xO=3uq'
        'n^gQzpsvvm=BSdzm=bSMotJmrlAm;8zo(LN)EundNGU)lEP49fVh%J^+Xe6Mf?!-CXJ*>`1I^4U-a~vuqmAUH0tB8A5sB3~UL>Xv68puVI9Q{NtQ-(gz;{c@'
        '!sZ``d5j9K%O8hHUX}r2Pf>unU*3*A2cX!?FBO3e@H+!T;d&-SiP6IgNS|$d8b%(YQuFe;*5nQH*rIxsOax!`s=d_oi-#F6F()Z9RMimjyO2W8aZeC$eo+1x'
        'J*~r*=g(Z*th79~^9bH}jK<kdHD{|sduHD?O?Z^y?UiAmJ&ydYF>B1M<|TqQJ`?jeoiKHkicnO*Z4QEvm!zj4RC9zqnFRRDWP=riVn4$!A)4n3H{XMMjJw9m'
        'hiS$mYuuq!M1b6NpWPeSxL=Rph@}iy1FTRHFD#%Tc$M(&z0<y$0t<mXjWQ$X&SDDn)%qEB7<mDSgC;X08w}V5K1U!xdO=uOHvVSPV;ql=vWk{_eV~ved(~~$'
        'J}oZ+?DjSnmQ4rKa<~+5CH$r&g=gUcVp+#2s4dSw)W*E5B_ESV%G%W5H`P+C=Xk3()(T2qh>JB11?_O&idU!NQX>8kx7fZ)KE@)<Iaw@Gy(wbu(Q`QLPGyFC'
        '#4?ng(+EbKJvTsDvsm2bV^+iVEzfUsRnO&*#iTMaj;1Mkp=Rm1Tb_-g;cJ*uzqmFSvPa7S5{GCpYD#hAk-e<plmv9V_`Thdh(b(RdUV|TV?w`jTu|b1{VHCt'
        'f?Sk*IlN7?FQ^%^h~;TSpr9#PVk4m*mS^{r{jh}kaf+dMj#X+-#L0t<XCWE0y8E^m*t6H<4Mv4ZDLuF@3jNAbG9Jl!FkCNzgI5yw+)$BinV8<2#*4Mw@1aeu'
        'A!^P&TAn%kl~iR3nTBeINFy)hsgrw%aN{<=9pYo$G+qtaw><ywCS$@nHc$-=ZHQQy!1dhIM5zP|eqJh4;lU2F$B~5)1FMO#P}uw{N{_+v<xjv_9)%Q3cE2bw'
        '*Bk0c0DTdTTPogKhlkQ~;88AS>?byK^Oc<Qs#V#y9KWHkzWN!7MX=7`xca$eN>XCbo~y>ei~CCC;H_>4L-iDiLrzf;ScZ*v*dOC0)C%RGpyOIHLxD?D3DTqE'
        'S-|R;*=xS#;dC4@qna51_iGHBujIOhx{ijR-0PdO`5pZ}j*El3xqeYH8q8bws|!{%WD}s#wy<MICLRmbW#sLM;QabEV(9^OO3Ip|G6%3+heCDWIgwe0&+a8f'
        'H{MsLHK=&@s|%upnA@qCVvmj+`wa*417{TSFggy81FB6PAi7IYY^&qF2j8|V-{2E5%cs{(N8Seu&KsaRlJ#6Q<{a3(1{fS=wV`mmc$W`2k3@(sls4X5e>ARB'
        'Sw+jUIjzCa;>G^zTCSGC&HyhNk^5juPTukdtDr0v6K`AG_WEv%IL;&WJxK3WAN+Dco#Tc_432utQgo<m3p^5U_EUmtQ<6Jv1GL_PZ;N2v>j@-}cU+Mz)z7dO'
        'O~DIqHSJ|J4pdJd0b;$<TkxgAns2Y2?yjWcF<5HSmj*k|JvtuAJKA%$LM7^8I*u4JdS{5@w<h!U#M>&DPPZ(-;Z@jII1OVq3YL=r(cKg7X^B_7fez3#G@gBm'
        'L*Y85<b@3=Sm38zdH+KR?6i&|>{-B1r=WU85Un3&mQqAv?E}=E2h;HgzY!6l%cfD<R)Sikok~_e2@@kiZb6(&b$%-)Ki-~mh*Sd0P#ian2p4i;Mc}~OZYsT%'
        'pcY|z9)%FWO+lFJrC{oqZqbiG7H?;-+FJ-}?U>FQJZeyzv|Zi!+`6vAS&ySok^w9!XR<^+I-c1|pj0v<cZq}Pcv3G{)s+59y7kppO2KS7{vkfN9@cOnDTk53'
        '=?&V{JC>f!lmM44CkdJ<T8V>s>dJ`D7?7UftryzfM_MHwH$MjBrQWC@@S%EQUEwcL%q%HUkTj6zCL?0a%5WsGV0i}GC9R|NAvm6Wzm$TKSl<;iP2$%=2p*H4'
        'cGkf-ZUA-QOyZ`1?ABS|O{<`K67`)F78c?jQ1@17h=U{I@iG{sH_1U3*q^LV_xjm~(oyHN_-%;IGUw<mj1y^zJsJ+R_5dz=7yD>KX*dJa*%8T<d3&^RK?~z8'
        '%Wo*lZ5^(<m-$H&)%zMsh&`@4`B`;^5l=xf<-u^hn4hK2O>Cx{U+^oeqmUz%+)EuZBiMnmbB~f|ZzdW<5u*7f`A|wO@FqMRECwx?vMt!!5sNL)pMfOI3SFx+'
        '!y6}xL8Q4y+S6nKpiL@PyjirB!Ll%3_aCyyMt(7N^Y572TGB9OWTaLC0<{Q^)>#g}&TlGEh?e4DwYUXQnla^ABITUpHrKjZ>%%S2Kh);@F-k_{RiHh2V?(p3'
        '2*9kKZUylB(G#PB{}>OpZJLM+n->npdU*4%B;|GVOe%hj6b4$^6<MvGZ}pn%TuM+5=I0ZJQu9<|Oa%^HhUC%qG|Wn;pSCQ&*%kLWE)VQFBDO-FlL;D1o#ny%'
        '6nT^IfG~~7h5~kzz`~xBQE9c=-pF*!T5cXf%e?@qa4z10DqD}1d$lDdZTeaa)C&(<4utVCbAAGspM{gmvW{#FSZ*;1LS03)n`7=_IlLx@lMFpCHr#Hxd0-Kf'
        'Uxmw-)7EA0Z&$t;+1cA>_&w5)OYTXudpA5PDI%InEHoUlXWs|1q`|=Uxb@jrNyii(fs8SF$8zr%+XL;I;k@}#V%PZI4v1^l^CF%C^s3B$!y<0eF{?T4Tb|$S'
        'LISda*B(d3Ei`4#_;2cIZfjaBNXbOZArE%rG#i!>q9V-5B%6PVUDg8aZqA`RAx09I^m^7c`fV1;9>9B9k%5lCA*K{9**hTm>FO+7XzzF7wmje5gv=_?o<}MB'
        '0dY;q`^MI<q<LE^Y1$-mN?Hbjb{hq+YEW2=3xsgvy>?koLMDw;2o}I^HpFUmmM8MfbxYarmgkU$QgbZ<#@yQj5GUSVJYB5@d$EziE2GTb*iw4(uE`_#<X2Qn'
        'ky3_Yc_M<(ZdgmvShl@2R=Rnb%ShRhUrIv+6s@OiIT>syF#y$ot$8S5hy6jwkVyecIc<KK7+KktFH-V6V)D~%F$MPf33Vlxl%<ezvQWZsz-~ejE@W0eaT}h2'
        '(=m@W<|133KXX;smxuO(cgo}&q~_<0>S3B=y7#C;lq4my4u$MY8oe$MM36M+jo(9+byQ(@Ef*<~1>SJ3Hp+4(H}<P(B}?+qcsM1Gh|#h)!^@g=Ti0<VTV6&&'
        'Uen7@Lc}ONERPX^k^A(;VlH_omgkbp`zcHDDu1@M<*U?nEC6lub1^~PSohpGCMijyS4<6_j4y-XdJ#Vt14C{kY8#L1Yf|!*y`p}T)oL;GQpuAyMYHC{FT{g~'
        'Qu5;McSZaR974skRr0n}Y+3#c9E~Zf;CkZRR1YzDZ(6Sp1UK1F#3aBeTf0*3HR8HR5GsE59x`aMtroM&`L{AccuQKEBxbLUi#Hw2mJ9QM?s_poNDhZ1NJu$u'
        '6YMKBwgsUP>Xt+tlK0N&>4ujqc)#*wDfwyGVR#-#SVU3Ep#<hswvBC9%)|HvRLy=QCXnR1niH6rniDZzB`6KHbt)-9$HDVV_=mR{_FX9}X}JgmXJl+wU%sN`'
        '3^R`aE#}M?2UBt_UWZKm$gSElkYF$CNU(2NezU6ttpw{VK{W=6(QlXb;5vJSW-o&7tuY7NITg!Zw<d5_Gu!+lG3%%V<~pt^!vCdGJga6sO0LResgwfWey9s8'
        '(DGEQ#KNBW)fBhw7T~?v3QVU_iQ-jUU59(Z^5jIO=DLW6ln3KE7YR8gFF@+aq0NudY~{-fi=bUbKy+_d;rnE*ZseEH4yGs0l43GE6^DX$&1Q+oclEtj+O}lO'
        'D%HR!AW9=8zlfN;JV;&7%?sYg<|1NN&S@w;m%v1mLzgkfv@Hj=Qq7nx({K8Y`3l>oFp_ZEf!*Hgkh#Zg_k-hpF&UEK9d(Anc6gdGA-sq%M3!~iK53U$&~m@8'
        'pQE2}LfjjAGH}Lz@=g6(zxP7qp|l*aBD)ufWwc$78>i)yKYV)nQ*itC`1k}5{pM4t*510*@R<jDho@7en_KPe2ThM1UP=`038tU7BP&h+ByT_O_pda4euC-e'
        't7@)mdhMHj{wlz_crSg^&u@RPG(A7T^iP5KaoMAZS4A&8@$`>j0%EV;({;Q(_fB61)%#MegZN>MinnYxy{mes*TDMT+4(x&y<hP3Iv}_A<*8f;<n@bvz7D1D'
        '_cgA?-1V|Pm+N@@UVB6FIxwf#-jr*xw!PEOH(Xv9;P>)AUCZ>L-`GF7wbv)`^t4>Z^u5gIVcl%g>o7TKjkrTkfIClN`X@o%IBblgc~ID!FV46w-s>9OY<&XW'
        'KLy20PeA;5Eheu&#7fsd{9acx59;W$4a#}G4qvO^%fFV`x?kz9#n<T-`*bad4O*k87oWh>yB@&jHAdG@lGu0(sf8zraUu`u=*2RqoBI^>-kyN>mal{O{ke1*'
        'boz8H2~Az2r=`QD@}CHF<8=^U)(AUK^7hFFefxYJyGZ@XY#DX~F%P<pQsQ+$elO~zIA~Ta(y*xo8FClrTDGqHXXinaO66Kyo&M=%(7oHIVC)CpMS7B?(o=xk'
        'Cy6haujB3G8olf%*~EGZ+1w}DNGR8GVkNF|1M^9uYrdB7HVnIg*{}C9sI}+C&PMC}-pT&>aPRowsP_op{o|wO_ntqvI0{JfDa*Y(cgFjt<J<o8PtTnv9N&Jh'
        'KV9<YzcBwgclTatK3z<cC1$?-cxUIT&Dq(pxxdXFYuMSDD=NIRBlAC%`QPgNZ|5%D;ji-#XPWzKng1=#9lgZgskKa=UkSD5CYv9gGF|?)p9@!ia!VVUHfQ98'
        'G{xk1%jW5E%O=lQQZi1OOQO`G*)1x~L*9$o0;!RgCzRGhoSKIU2J%~1fs0q4mHCHcx}>7!wap|^_RF=chbC((A?0FNb_iBV;Q5DivZm}+FHM7Ah$U&!{FcSZ'
        '0osr)OVpf0@mlDuhbGgRC^Ze78Bfh$$iYLIrX#U8A}1BK`C2b{rc9QE)sVL|^d8`;wAg+Naxodn5>}i^vJ~Z((B6WyOr9c%MmdBGTEr4tPw|ADk$fs|#R95_'
        ')~aYmsZ6RMfr<!(tHl_6G8qcg%*5UWv0#ZUdeW2(rD^=-?ODOW%Y(yLwfrgwRD_c8I##Ud#>T2GWtd83Q`i(7W{cA5Gjl1G5+#(J@cNLu)L!vaDt(3+Ay8S3'
        'xy_TQRBC1tKS?erfhTP(n2Kd{p~M@)dS6&@FIVNVxlAgUu0)m0r7D+RbzdPUu9?I=Qi)-TNs5q4jaHRP4&=qXOD3qVH&v|4rFhF?yjJ%5C0VsDmm)#EBz)Ec'
        'nG>$drBH;T<3X^{qH<j>%^+!55_D4nl~fnZRG^+-1RjKy`I3@X1v9YgLNPz^pOe)E(|k$ZU@{au73GR#uEh}XJoj7Vit}ur+l<<oPgv~iwD7)dY~~-%E#uN+'
        'Ikn)cV|-e6k92-`N-blQrS<og@hYM9_vMWhPvoz7Nm-YK)O4U~>mW~I7^)5hV@F4Andw_`s)E`3zon>tMNC@e`Bn-OR3r`z;|N1TX4IN4P4v|3>I3dW(?%n7'
        'uxg5l(VHE@!~od697|Q53nd>Ui{DX&Ah*;xPDvnmx0q816go(qCv?ieZ#flFm|M!$#>PNXyY3D7IQlJUH#hC4Cg_+!ADAI4-c2jTT-SLhC`^N~6AHt%4agK8'
        'VWfbx8Au#q;!|6jb@qx1vsY3uI2Ebw06_evByF4x7%ef-wWISgT|L2SIUsrc=?<>tsmq}OCZfPcfD>cwhss165_|oe1iE^g!w$L16l4<oA2>`BoFGz`GJjJs'
        'hk&?HDF_8BWvPle2xwkY3LXWUw%v_5vwumGxM}wyenG2Z9*dV34g%v}N*1Y#IVhMFq6xW!97|QoCxVn3&jvK=aisv$?q$F^AisWJm2wz1e<*N-#WJF*lqWBV'
        'EWu!O;d2G6OS!SZ^P$EZ!EH%(Dffzt-v21DH@IV~OF8%s6%F3-z3Ed?mvYH2x9~im5HR3YmvXNFiD5KjfzZ^bbuoAO#R~?nC<i})>S7K`VJLr+v8+_;Vr~V%'
        '0Cz|r7SW_n%p-gN@)pfNA)&gMHyye0C`2{D+2gcsW7=AX%)@#s-iY%SC&op#wQW7;iC4H~JX^*vw2WcPF(l3HNN#E4C)4o4Z4e9y0v2d$3w~r8%s>F#YI*F?'
        'u|<-mzyXgC&Ta&pdByM+aD?eYPy+Hh$<mY*Z#^`fEs9^XZdAuz^}2n`jg5gcAu{Z>Y7TT5NfA{*G~1vsv)NE{ggOK>3-`0NrZR;^w?A+zA)s)2xntC(D~B^2'
        'v)9}NF-phVorSao3ZF3wG&Q$ZPP3R6RuKx80Bc^My{+t1gNzpg^AH@e7vST%vkQoV?!m9gh{<7!ma-ieQsO?1H2w<W53Y&{yr1Cq6On&F=#Z*%5~J6X^136r'
        'fC^TXlL#3Baoi@ruB%n$#6Ug2j-N6XXRXx8Ois+BBE?Wxw#FVgaR&qz&#UM*p<Pu@1fEuj2_dvK@mf_*V9h*q@|ui@`Z{s(R8BlN!OM$ByDp%yE-B(sTy}jz'
        's41GHE-G-2yeKGi#v3hVOLbxK<$#>Qv}uaoBP<FFf#BCW`~<{x>knsSVd_j4<;wCr9=8I54#etWh;8LVNLqhyg;JE-$ue0Uf~Srt0KwZv$0iE4YBs@P$Lq|%'
        'p)~k!ZRbs<@ai6?`v;!nYP(!BIDktAOlcAT#w{_(Q=Cp7^pbaDgqF1un73vo-J%<HgigtGeOd=jxV9OXpWu-|sXKnsEMMp_?e2}|le$k$(@8)&iw<PwT}s;O'
        'Fip-BpihK-@rw8GOWID0OrL`P3O5mY5b;sRADQ~F#WH4d2R^dqj?a~*VOa1qC&MX&H{0>^r@j<47;Gs(2hMQ0;&LcFMMa=@6t6zuVW!pvh1^gB^@2B0XnV_3'
        'LGePtma|uyQ=li+^GU^>Za}$stGo_$PKBU|xAO!0k|$^Cl7hI)+!a>vn7s&IRa9WbFpSrTh8>0*QR=ed;U)ge?4BfbP4N^vOL6ND+=q9nq10ssLZXN~%yX+='
        'pxWxf0<-2bB2sbW?1<-7SUfGvAOU!UD5H})oC-_yNChs7xGxbpLOhigS9j>CIv+s|S~m)}Vj-I6P%A!YfkrFFSe#>OxemnbEKv((TOKL3d~j+x5Y!?lwIVZW'
        'C2OfA*3`;(Q(4}zrVB=!qdIimfHG}HPvc*F9~|<$VP0tk3AcEPFXr(!G&aJKleWY&Pg4@mKaarFN9+Xd)2uyvM%NQB(0fkx)Kkn}c$8siyl74CNj<?!2)<Ji'
        '9cJ6UUY@QA{vy0QpVOynBO_14U%)~HwPMp>s*`e&i_ihk&+u{JI(70zGRx$NS%B>l^R!Hd=CcGGEJS9wkH8}8Sco{=2_UFC>>nP1Gv9tHO^r9gb66uR3$`NU'
        'j?zz^UiX?qh`vu%+93wMo2C5VJ{Rw=m4({L`B{hzyXR&kzy-xiv|VG!?=%VLt}JlN>kx)cd_PUk!<!}F#sGrBF<dUGG?j7*=3woOlR<!XU@(<(P2N`-J_o{k'
        'ET(Ogredy;CJ+*D?m3#$jx%}YVJA<70g>U>TRS?O%6Uo%z?%JpLNWA&21?!{QoXpkr&&u?&Rqz+JSVIPB-nCY(7n7X+#r}QE#AsH)+HU$WsdIR<i^?2x}-BK'
        'pgTd{WDP<nbx{Ygv-|4KIGEO07j?L22%n%1-v1+|SQm9zWNx-hqQ^j`v;3*7djQd-mn<T55s7tS*928}ca=T)*C*|8x{7C;eRotn&D4_-VmMyW_cz7)X+81|'
        'k~KLy#HY<xV~@OhP6<>sJmG=rx~=N`Vq2!Jy^k|b&6ZEr-p84zRx8_5+B-G;h+_h+NJrZ?lb5rp*50|{rERFqwzUmmH@O{waJDpoXAePQf#e92J<Z+@pQeVP'
        'coYp?0SqC?h}HZBTv>n<d&d-yFj}e}r<o8StM82Cp@R4**K^;nJ<ZOrDZryGj%l`4>FH>8Ef83S_CBl3Vhi8i5%|LbC%o-B=Zh>lLUkx!H$RRSn!3$ck!9e0'
        '@IE1_z7=bjCnO8%y}U_#LagLF%#NN=I_(}e(5cabw@mPdgU7Yh4Y7E(6<Zu7pt*qc4kk`9#r%APHx2UM2r7LR6utq5i9r}~Mkn`e(?~4A7$F>E-_O&|rqYG)'
        ';@Atf-+>OqSjsrgGWLi9QYyeha}!t<Ul#z5?oHvJ(%DOz$}d13VK^*$YQnL4n$}N%fWOg?FnC?xs{F?0_ZZJpY_V;yr}E1lWnv@-sjXvzrt&-4vGT(L-iV^D'
        'Q&ag>^_)b3lICVNp(?+42>z(=1IAd{SDXn7c^60`7y-Ds+;f(|(_k@rx}hMtlO72+IHc<3`=H0hoiis>31&|X!z1&f0-AdS*r2}B^ghAbJ6_9$0E41fTJ*i5'
        '+(~NB1Q^p8Ot<<z30&D!7hn${-7RTSjMCYAnhG$)0Akx@@d%%-eJiDvq;3Ub#*21GI?1_qJlY8hb+O5@c9>_&hjFt_@8DbGgvg_Gpl<3IK}Y=L07M1K-g(Go'
        '{J>k{F-15C@r%_=bV>&8gkwvlkUFWSK#DZYe%${9BD5uL7Jnw+4lQu}5GrVpy0htR#NZ00;1OEs##K5?UU}9Kek1~`u350zt~lJ*0B;WFh;k<ZVpAFSy<UUg'
        'YT384+n(AqCN#G|P`d29k7Ub*CbNm$Xd3KGw2<2ylWCS{@!fDgSqE~rbHX#$B`1zsX#}XiRq5G8D6oid##xGI7JGOH6a@c0V`>>1-to0*=J%3s*aUCjnYA0r'
        'PT41b0Y?^Zn+YGjhkXzPgo?!8QpAsu^%+L*5ekXQnqi27*7*k-xJJN{0)$fcSc6R=-5n0!>jk=Uwi^1h&I~{Q;PwmSNuAPgS^V_Y-J_G!Sp`$M`bES1%i5-w'
        'Uz{HA9iH47A76Yo>V7pX=6a=E>E(A<>YWmeF5LE8`+LXFA06)AKR(zWU#VY;_xQs92gc|*tp'
    ),
    'instances/I002/002_sample_medium_1_instance.json': (
        'c-rlKTaRo<mFD|M^B+<rA=%O)iTef3JRrI?)9Rk-8E`)#Pbp7T9y{B0Ib>xSJjRj@rm?|2HqhLR8wBcU(+t=~&BZt1VSdWE>YVe`e__70FIl-GVrSh>R+4*%'
        'L3U;4&e*YIt@W*MT_W<?fB)|WgRQ&M!`pk~{q5cH(av;ocQ!dZ*!tw)S^8|@)7dk3$9Q||qj&%5!S{cA`qpnAy#DIx8}Fa~?sq4zy>$AWU!Q*Go%?UTc=FP>'
        '29G@Ug~N{@%|=g*2cMlC?mRg<noV{F|K%_K>c2g@bt@S4V6<P1dh+3Wr_aB6@=vdyeE9197yjY?A78uo`)}U+;Enrl{o(#wKY8%Iw;ufT`|~d!VvhTh|2d+W'
        'ZXe$M+wsn9@^mrG=^M|Vyz}bGE8jhR{)5vueti1I4^Llu?evXb{M(1GoV@bY({JF9*B{}J4(|Qp7azU*eEA%B>*UAp-}}k)xYy}-e}D49`}9ZkwU_RH{mb{h'
        '{NBl1?>+e1tEXT8&i&uK_-`M+eDbYVPCk6Ie6xA|4<8Zb=<mN$kN(mLR_O<CfAoicy#Jf;;>&cu*IumNeD@poUVjl!d;bsLE{FJk&%bc`#?Mbb_{sg>{_BG`'
        'o<IH7mvO=ASN`SR?_aMk`0~jcKf_9W^zP3;diR&7-~DAd6mGOTIhr09@*5oOj1NZB$>9-hh?|_e^`m?L>z#5*AN=@DEH#FiujlS~XL3Yq`82*Vf?STUmY*v>'
        '#K+HUk3KoT^Nvox|Mtmi|6D#WZpS{(v98Ufe7PPJ-#gx(d~#5(-vke_xQ3_i{QBg*f5jN3;w&BJ&i^>tes*;0spl|>;z^I_fxh#1C*OYIDOw3k?4x(TPOJ2r'
        '7jOfT*&ly&?}J}fgPsXuanLVd(5Dgu(lE{CKWE5t#K-HUd}{p6cD<a<RivqY`{y6M|3gf;7?5QC;Q7}dyzuQpMqe*ird-`}trq4>-+t}Iaxtq5VJq)^GrsV('
        '7Z<gnQm|jYdGF<ax&OPj@BPECPQUx!=}%s2eq(;^$yZ;v|JJ+Z(B<P}HSYiP|C9?7KJ5Nza<ILF2c1pv*R1)xr8G|7dg=6qZ{2(UpHKhs$58y!w_k<YmXA?N'
        '?BuKe`{VSVuf6{tKl;ND?|txtPn7pvoM3HgXTua@fAsF(-~a7b@Bi^@Eo-)Dy7RAM#qo`^82~4mgH@{=tt%$+D%S63u$}o}C$Ike^o^Ix+mnWW_~z-$e~-(`'
        'o0J1Lgh<Og|2A%U^4cqbv>trrXD2WH9Y*>@HT_rLzW<fq)1}4T7e;&V(--f(^}Vw-!IKnIpFc@?0W|Bu4_*sJcV{x*+uhzD-Mu?Gc;XE0@yX=i?(uAUcQhMq'
        '9}%#YdOZIeR~(FIUpSmTwS9Lq1$xiMQ@UWQ1eeoqeEam}Z=SsRWmxsuT=Auy!=qX7jS|li*Y1w@M+dvX)s?{%%8~lc9Q(HC*jKu%v*kT`>-CS`d%5wo{lney'
        'UO2Cx{p93FFomC;{ObAYPW3mQJ6ry<?`+Qww~O@*7wSv@^-F_CDx3YzJCD-X@!Aa!j^PF|jibiIzVs=4mlSIG7e~{b;Cp|G@BQ_koxDB2Wwe^~#oOcQ_Te2E'
        '?><&wGMj{V|190TShRYWz45^#sYQOY@x|N6yHAW~bbYw8!%wAFvDCBK^mu1>JRL`xM$7WK$J?I2{1jiA?A{s>Ke;v78QmT2OlHq)lfFIIm>Mlr>saN780yaS'
        'a36ymo(*+taQk=yW1$i8$#isZboX#NOWdJc>FOr&vd=%pZ4RfCCng8C26%$m<e*?Ow+5d-9v#eZ$L6T>m9EB3$Y8z*M5{)(Cws-TaV0tP-R<(>7T%~<?zxmi'
        '=6s5j<L=?X7{K1D;e?6{{AcOn4$qdc@qCL;ZRs%8tcML5H-}mvQp@Mk6yxCkes2(>HMy`R6DV0&Qn&9y5PO)>U6|GJ!K55;{%s69U+D6W;y>l0r{VP3IW=44'
        '<XeAnfX{LF(cYON7RocYGaXN!cyczVMjK2H2D2x}gTML9Im<h<`n}1)Q*;yI#hd~bc6fL^-6?qVe?K0KXM@q+aPWv=T%Gau5~vpa#o4g+XPTX96TMf24h?dE'
        '5B|C^fW~tF*_kag-hYgq^ytaS-F@id;4v%!uG(u{@@aUf!@bFFxfY)u(=yH1{PDBt>>M6Wcj+EUsM+StNe%{@4>hyu*5Z2~XG1QmJA3Q#Tj4k&8b=P5W3D-l'
        '7z!oKvT<ZIj=(rZG{@mX=b2hIj*7<7L$9T5jw6TMIk{{c9gU-g-Z~l1$MEIrV-oA*Shzk|d*%7Eacp9JyjIaTT)U;?xP;u5RyvfIcGfQ&$4BF^p=aKP^HEGK'
        'l^18J2{~>ef!XB?#Cb{+nN#7DdC!+>B2THb*Pe%u#vIp62TJL*7eYsCWYzK+sl*yt9odG^)-D}KCnm%cGojI2?UxJ9Bqrp%_2EEDyX8-2(=Zeb#N6^HOR2Ty'
        'T1VqpA(js0lN0hT!bQFu7FlvaLPisU(JUP(4b&o@kQPhrLx|)+GPTr8*ILNrKq_8qXO`NBP|1OGyheg8A4sRQNF<!uQgsyOg6hbHTE0eUy>^LlmaCCVkHZrK'
        'EmxzoUc1B+EnRBK(&Na)I7`)0ruEt-2#8*4u`;dKPA3Lh>hWb-uboK@v=kj>TCbf=477Z)(|YX^YNVHwtF&IbgkI~VdM(p>of>DUUdyyz`-EQWrFtz}@H(N_'
        'OIJvx_1Y)&+AP&;mDX#Y&}*|)uT@&FeL}CzQoUAbz4i&cHp{7XTCaUVua^VA(ie5I!Yr3sTCaUVAI(y|R!O~1Xro!G)+$XySZbi9YOQ>Fpp-{j8pWh(2urB7'
        'T~zBtvSc3KZjX+RCQlqtgc<~vRiGQ(v5q%y#czt#n=<vLO1-I5Z<^GbHua`Uz3EeLB1maj<;6fg{oKh1=gBAM$w%kOXXnX>=gFt%$;ao(=jX`<5UmT)lCemx'
        'g-9zwaxFx1EktrHL~<=eaxFx1EktrHL~<=afl}`#pG~GUJo#)g`E1|-Ei0c)1SQv9CRaixS3)LNLMB&2C09ZvS3)IMLZyv8xe_WVWtDt3m3%gpd^VMQHr>$p'
        'FsE7P2<!CXS&ndTax_~^JZ}A`@xgdHnvHh{w?{|#H)KUOp#1e0C;OAxGlS8=?qKKe;GoDw(;JVBhffTP9QJH<urnU~hXL1Y@YMd`&f#=0Jsj=c!dsG^y)~Nb'
        '(OdfLt)ubi(c$2+!`Wz$a-V}@I>UvM8ojZ-U!^e@vz4F0_>F|)XE1u>jn9rpse~gv-u7%ddV0LKJ)7*0x1T&bo`$){V)Qb#Up(73=KG0(VeuWKiyVt)5nUs6'
        'D$oD<?fvb^-==568B5$+H{UJqB^YCEiZGwX{%AIxe354M>CxWK@m?W$s<f0+U&zW1j*lh>PYnJu7Ho>Y#w53Wd|^0v<j=o2+P}Lu{^Xeo+#b)qFdmnxv&{>Y'
        'DIsbwIU0=amdb=t_nsMmR}MAw;L+jMLh3y(O4fPzokbkkF0Z33_gzxk(yxhOy&PN9@zG>&GNwlzmHIjfvgCKCW87!FdoVr<r9b}sap@?w>7v7<35_3AW#=W-'
        'YQ<U8ILCMHz)s2n!OnCHojWR&dtSpD+{O~Hk1bg5bBz+yY;@<&c2UJ&a%0$A`;9*{-aX#IZKva%L&)x#0cktkRyJ>&(8T&H!MaSx)5GK0lKCu~&YvF?eJq2~'
        '9t2BN<Y|D*X!c~=3XsunAAMmm+j(-y9o>>Uezy2BZaF&~jGl(Y&;$lFZu0R1Q#m?@3}6Cf?e0wBW(0vS<AyT9pwe~=%9^lSHe@<BT*@FNgz@R^gYCOdPTIzA'
        'kmQ9Mh~y1;@&-FgZ=lmR;K>`DrNA0@7%jbnyVM;-o5*$|09_En*;6ds;q1m|<I7;w$3DGHW9l<-Io^J%RQAQU?oP>>JXK)zkS#!3s&}FWHJ~hESP_sEZum2}'
        '^l%^Wcr@OF8rPs)hAe|dQ$qFSg?ja}5f&nV<S=!myVUPuq`x_s5Y}TT!uRRq_HjWEDv0N-fOj~iL_Kq{i(%1uZ9TUA)ZF1(vA9a<ZjooBp%*{p^Kt8Ux6kVB'
        'lg3k=Jp--4BT$IJc(n86VjXq5KiZoQzdbqF9g~A(3%;|S;m(r~Cf0U3p+?H4Ul|qnGu}O;R)ItY`s18^Y;bs|WIF?Z%Dg#nf%(j9>Qln;y4<{6CK}^bLiyO>'
        '5$YD$gT@VZ_70DZr{jgbkgeV0(reCzah|kAF)*lUTrN*^>^wW~M}xmVrbgDi(KGXVaWP-ir<=f8+pA!awHg-Ms;+s?+*I$h0)TF~=z7e;ai_**EE@Y$r6N}!'
        '%;`$G#JdGY-CI=Hkh4blg($ZW<rSiwLX=O4atTo$A<7{{`Ga}xAbcm9D~~42quKIkx;&aMk0#8c8S`k$JesqJ<}Bj%jpi((Ig4n{BAT;^<}9K)i)hXwnzM}N'
        'ETcKgSSg}8%V^FrnzM}NETcKgXwEX4vx?@dqB*N*&MMaAXwE8{vx?@dqB*N*&MKPoJTRU&SQd?W3kJDJMGotfU?K~+wcALZrE)n11Qt*qMx}LRRB{l}AZ5hI'
        'Yf8gp<DW*KX5|RtDDdg=larmj@%F+MqH)2U$rr~}e^&`!jc-@2<@M)8xLotjQOH%G<B+vqG~S;a9hD2khKs5Dt;Qz}W_NVBGlA!=JGBy&kdg`8_0x{OSOgGz'
        '<pa~DG2>h!+dy(D;qolo&dRo#EWMy`g?7wHEHW3~G2V=b7DTNieaMY*PU2#>CQ(agnO8<L?v-U+cVF&)HGrMvzVUKzmO(O@Z;o&S$vreM&%)gd;mS<IHdVMh'
        '!*Z{ME3$AmRJbC;a<7Fevv4<5xH7|XuZ63!a5q%AD#LQGg_}!Bn<`wLVY%1BHCebDDqNFcx!1zAS-2Z2T$^FJ*TQvKxEm^5mtncr!p+6{O%<-su-s?is$8t!'
        'P~j?;VY$!3Rk>Kdslw$MmU}JST&&+z;ff5)y%ugR)^DnCWrpQm3pW?*H&wVQ!*Z{Mn~U|EDqNjmx!1zY#rjPZuF0_6YvJZ%{iX`nW?1gEaC5PKQ-$j?EcaTt'
        'xmdrc!u1)J`z&0Yi}f2ST+K2p_gT2&DzGdy*OFOH=LSk`c#EX9)6OYf92=;;RC-OK*1`&JxS(?bwN$+OCkMLKAa<7f#>-vg0BTc(YgYs2S-2Y_+?=%BRN<No'
        '%Y7Cuze)gQ1UH%)W|U!G2$PmHXVNgIq*9!Ln_0UiNqZ@j)t-6dxpa-+v+t(ZxnB)nXR&X**e@ShiJ|0l$iDSjdI`a{9K|o4){I;4g%sQ&5L=Jfr7~V~!)dDC'
        '2-|&(XRE;YEcMNo`c-I~aol*tg>#14<~lAQJeP)R;~WRd>vg42I1@rE4w(zjnP=Vq(G6}_0q|Mq8!z;$G}tR6xlvXbgLurh#A?=ZQVgY}blyp|CMpN*w8}#2'
        '5IA!^_;nq*8g$Px-)NbOt8Ibv-U`l?Vp>YgTGKMz7y&A$7<10^bwzE^J+B=c4Pr=4st0lxtHJjy_l=i3cUOqp7|`7-sg2;)I^PzzfkSa^1ss79-ZgVMHyF1u'
        '%b4O?Dk+R{s{3rttpeq<)Hh%1m)~lqhT3}O6gSd%4yx87bqm(#z^9~F&X^z(dSgO24*wHID6OUSwg&*ORsrx?=$kHdarq-?I3IFuf$+w0VU#v1DRl0%@Je}Q'
        'oV7~WwUk!*&=_kpQ(AC`39B9?WBDrJJqvx)h0ZTuWYvDCEJw&DK<1QbDZ6;jxktQar5A|r)&lNs=moQ!S!cB5-k9#QII{|D&l2BgiSx^Ew3mEn0omLMup;ju'
        ')TGF@a85`gt#+P#z&b>(hE`KD*h(jvx4io;Q(UhC*0abrT;!LhZ`uw8qwWZ0jpd+6Y5L~1R1h~UxHFuK^#HpD#e{BJu2~O)G_F<w>sjENEO2>+_)H9q6Og4A'
        'k|~~QhvY+N9ik#{wRDOJvzCl2H$%^a;?i1&I8t;!;VM^w=vm+!E%3`*xN+22XqE9&2n1<9DR3?kn;|H3&QfT!mVOD&hC&O*1p~X3G>`6Mx?BOKXNhmN#4q0z'
        'CCrdooxH^=a$t9wv?*y7Ge%0LsV{mhO%ihGr7_wYZ<Tf28qs-)+f|@?miR_XTwH;-$)PlgTP8SXPAHKkZq9?SIcb~*aguH=sBVXhDMMKzYRi(Q2YVD(0P0!d'
        'n=NsE`7(;(L&-dY7_Bs1HMbSdB@TT6jtb|sVM4mKlu`VUdm}YwV3-nI^<ZNnUjeFTfp4_HFJD99!cq~1aquy&nQ{q%iy`e|;>J0xg=XtPbjVwKsX6gBp>6j`'
        'n^^^*XK`<^xGxXqN)C%$hBD45Frs8oX1Oy~B6_n{u4iMC8DfG=d%=V^41nH);)z%Rm}hZsu(&T@8|6w-$+6s}&+u0o%~f$&2iFd3O>nvnkqbUF&I$plW);I<'
        '-50rD1)yh<Z??#<P#?9RLQEkbW7GzmjL5{$JI!c^5_80t*0bMGn4vS;a;CL)kh$-EfmE#m)w94iS>XKgXN4GM=oBzzy_A}EAf=Kncx=w3w%$1}tZ-{-aq`qN'
        'Erp=2X-V6Ux=-BL3NSqje4_<^`Td2oDBf@*1y<9$^lk(vm6srO$~*6^T1!^d4mBvIpq)>id23boNt;^*q-TL|vcUZn@~R442yiX55D+R)vo_{99hOgRj6xW<'
        '7S_gHkpb3%x-=A1y!*Qf{R$vGOMJ5>eudhJ)I&g}*PON*DWTK37oja=ttI11TjtkNJ`rq4XObylEti~2*L{ieRiJv7cn6a&pB;}{1@7IDw%QxVl-J7gREv`x'
        'dfKjFETSUEoohR^Q?PRdu35Xp<v9}9L$9>)bmot8MqOY_A-{ygMXSV{XPzZR&dfz+{*cqF?y>^c($Jaann@TAZ30gjI0pz&<0=^zH{PyE;2cwR!Z8hqk<!}k'
        '3;e1~eVK(zSh%5>hmQE*Mx<z)9%^9_m{~)W3#0s+B(8>-CvZp#t+i1X!1PU*xW8&JzD(rK4lPH3&A9+wx5gzwUBkr#`Y96TytOrb<)CgP*Io!o>3`RK6Td*Z'
        't)<OriNuBTL#qrk_=j1aERu3Q)XqBvLpKW4sr87T6-(R=jTh2!@4XY!YSn#_^DCy*mq;A^d#ISS0-n)1#gY=&L;7(*<++p^j$ev3`El?Ga7PXY#NdjA=)TA='
        '@-v0`H)l6>=Yh{ZQ#i=KK^X~mG}&7sTuvx^_D`Frxnk|twF7cO*5+EWreDBWoX11`X<5|{+4@}3bG;JCRxbYr{GiXj0iPjzQ}d$dL$>l6vO5Ub=MyoNe|2_K'
        't=eSB?yhjpCtJ#7$nGFy>kQewCSp1ZcSD7%GGzA?vM)fyRJQ63wQ89mySu`@0NIimvO5UbB13ksiI~X3-B9834B7pJ><bVvo~?RAt(s-X?yhhzK(<(h?CwFf'
        '^ck}IOvGgF;M`E*N|zzKpDg=)A|`WF!KPZZ&5+$);hs;nq|K1sL6&VYWcQhfNt1=Up~BS}vik|y7a(G}sbEvBT4l)Yu5d3vwp51f4nnrfklkw{CbMuiRJbBT'
        'c0VEe0z@n~6>O?i^9<SD748Md7SE8~LC9tqvU^R$@&Pj4J@YF=b|)d5=ac-pYt=48c6a?T%P0Bu60$FHgky&6?h-MP50KeZ;hGHD{e<iboR^)O3c7nNR6bdE'
        'Q-ynxlXY{GUr&#P$}D?RA=_X1u(vGSE*uM$S$02v;vgUP*5zZNa$=;rA(YBZemy-FDig6ywQ6(a!``xRyKpR&&XC>DpE$@(ejPraGoP&6;See}`StTys7%B*'
        ')~e-|4|~hP?ZB~6ZDcD$cE^9>ARqSD<?}i7$-3PQp=2&U_VZY%OvE<Us@atfd&|P@!m&{K7uNgv69@UQw=N$Gl~2~~ZU`lF`LU<RLS-Vhsa9>TeArtSZWoS)'
        '%D=GQ)1NrV<;M;m3zeJhI~+pg@?$@bg~~*1W35_U`LMSv+zuQICG#(=_w*+Ya`~~t=X2(!`|gHNB9|Zgc`Q^WVjFAK{K|*DW#RtG`(t}$vXvpb<3Dkb&*$v&'
        '`JB1wzPllm$mPd=p5&L$=j`(NoVkOu!zcOW#7Gw*+vk(~dVLH<PK<1-a9uvhFQ4R>&*$vl`JB0fv%@F(<-|x&f8roF6?FI{zZ^n!I5Cn>^6TkIez`BZ!-<hx'
        'sOa!Xez`BZpNWxtl3$lk^2;GqcM~J|B)`6%<d^%hJA6K8E>v{)BtMn=viq4B$tU@B`51~ELUlJWl27vM>q&mO53IxIbLK)thfnge8M1qs7|AF3b@?Q}971(B'
        'F_KU6>+4B=xeu(viIH5W=<rE?c`Hp%6C=3~tivby<q)d7iIIGgUtdr1%Y9%SKA$reDmr|UU*1a7&%{VR$*;pF`Q;F*!-<i6l3ypA{B%Cauh%E}<w8Y=x3=cQ'
        'NKa4l%Y9&*YSl8I<k#zy{PKqNE<(1*C;9dIB)?p!=<u0eIWf}Hll*cY*rr-_PK@;XB)`02y^H0?oEYhKx-)NB@A8>nIWf}Hll*eJb5pH4Cr0{xl3(7i-bI$3'
        '6C?dT$uDnM@9x&toEYirNq#xqxv5s26C?dT$uDnM?;^|2iIIMv<d-+BclgY&oEYipNq#xqxv5s26C?dT$uDnM?;>R9#7MtS^2=LWJACF>PK@;PBtMbUottXa'
        'IWf}jll<~;KX&mXznmE9_ep+vYiozk{K|=uo}T2F)1BSjN|Vq0>hhUiIWf}Dtu!hpMm80){gpS!W#M*UD~-yDkuE~E%Nyi+eR5DvjCA<Subdd^=T;h(6C;~y'
        ')#l0@<g#!(u$89m%&!dDf2xpO{_%MAJ&1gFJUzk{pSyrUobSSU6AwOrJUW<_Gms4x-#sQFTX89UJfHh>*>-!Yu6_ISvqhY@-CpUNc>31G*X-K2zd+HFwLblg'
        '$lkT8p1=0(`S~P<tJc-OzV2Pe^1QtX)o*=z$*;fq=igqp-M;CkuXKBV4a1k$m%X~i?YX*%r*B<+?r-Aut%mQ-O)P$^;fd=Tp1BU}xwWFM=WF#jPOp`3aJg35'
        'yY<T6+=$0(y}eR5vG{U@i+=%!>sM%a7r4DxFVnWIWXs%y>a}`2?bd7eH{$Wc3N@c!!|)Wp5u)D?d-^7HPppvaU59Hv1l9M~fIXwu3VX)i0NrVSdUqpyqgD3C'
        'Zo1FW*T5ZfBYdOX?!{UIe10RE-|Fy{T<g<YeiN$aSLpKOb@;}5!yIuV$(>fi6E~AsY*&4@*6hwhczk;e)tBN1ZoeeKU~hu!w#r_Jo4_5u!sL>@#?w206Zwr+'
        '&=)sicxr`V)^%dsptim$r(;$~wbeCN|7Pkbeuc#}c@5Zm2s!oZr1YIwYnb&A7T;V0_N-hh>gpSjeS1Ac--PVj>!^OM$*qSV`|HHG+TO(Cx7Sn5O+5W7D+>BL'
        'c7GFD<#x<}2#e4E<crv?m@oKxi&=852?lc`9<LR2ow|__Tdc64BG#MIzYf!W2)cJ2w)GGa4CWfQ*J7=z&)Hh(&O>O}yolwQ74n_y_&g(TBFNM$EaJQCB)8UE'
        '$hB&%vR5|(`t1dk8_DUns-87#EhXMaW^oDEy@@EV{q_%`TlPAduiaY9N&H5*u3jPRTqmXPmplAm=f=^__+T`h9JX%WxH~<(J-R)a@BV3M*67Zi@y=|#OJ9Dx'
        'v5927d%ROk_}S;053@IVrg(Sxid^`<XKxRhW;YmE)_f@&FF8}q*DCnDvE2f%4GUho=4%&x?!(u-@meqwyl##sq;0--`s`)<YA=3e3$&CL&nxFO#^+2jZ*}uN'
        'Tb5N9DdU(iTx+3tuvlAG78g0@oKehrVXR`Vx!zk?(&{QHgyl{+EJ}0B6<wvuvAi{$OKWk3#85K4N*7mYiG|}1FQu^F+u$lwPTpZQ+F8xK#Dy}vqjBX1Ib#_9'
        'W*ARMWrB-bIh1xvaqW!2)kZ`^`RXbwFccQmN{u_J@G4$DqQj(_(n2f8xe3OC29(qC+Dfae)?Q;Re0WtkdCe8pTzQ3u)SU6)Drt+Wtn~)VuDB3*Mi<NrI#gce'
        'm}kr?ZJg)Kh_j2*#+p(pDIq=l%R<&ldy!NsOc>gtHRBMSup+5ccy7U@6`Bd@l}+oEvJ#Wk8k4q8Tb0%+!DuQRYo@#uCaqFN$wD_3!$nNEv`S%dG{$gFV2OnG'
        'X_bQ72`{CFK6zzWXg0M{DT&WKhVlyE^ggXrv@KOL4dHPthT$TuRoXJr7XuxHty-PdD(Ep|T5GJlmz=d|m9dbZ<qDbsE95O&Ww=yW1DJ)xde}Ct60{h`X%EA;'
        '+AL_*3cy}8ms$odo3dBUDF@K5o1faI3fkt<g)pz0A9F2&*KWDn2!;pL1#Y7`IT2{J(9H)ICVU-SA3PmE_0n!d$V%Q0XyhfJL=XxzwL;1Ya|MvnGwrQZLInyY'
        'P3<t4(}n@TxfdY>s1gA@voLH84`iLUp+Z--?U-e-ZH=i}qXI&(rK^#Q<WN-HPDpNoDcMrxHL%|sI58lp^frJJTVf!bp_5kP;S?vEY+h8^KCBdOLQ4Z^2IBA#'
        'l&YaHjwA03Y*vwpL943A^Ue#W;5uo7A=>EDs38o?CCrsGXQXa%hSoY<<v9d{MGc3tHFdB+Em|xHl0}nuyhag*X&d-pW`&91ty*@i$<cdw9rD4!l0vbog@D3n'
        'OkXSDT(G3j_VOZNpY+;01?UZ-&CK})!)oGrjZ-Fc2C$3DMME!XGr1OpGY_t+v;n#zp}rbJLh~X3tknU!2cO7{ryFv9DYse~l_3|1r^AE6IWe0yDp&y20J>@6'
        'n*t(P8<io>1n&+yRPeE+QGr##H#n>S(AzkhG%7`pWd)opuJ!>>u8m5N^x<znBjF8=Nm>;g32p`|pe&EQWwne-ljpJmD`+rQxY};+EESO$nh|a((`E(t=16YD'
        'G=&eBvo<UEE29j!sAq~v-ey+LY0x+*0sNvjEhJOH%>#HimYle9i(TQVKx2&e#0!j3I&D}4Pav4YAfd31rwvP65267<JIGLkth_cXYpt;wS86OQS82n7${0^8'
        '1w@BF=(K4SBn-Sl!I+g4JZ)MQhKF&b#De*V*wv;b05DD}pb?DOC~woYg@-Gi5=cq}im#Sj1k_9Dz-KmI8oeye3^+Istd$2k$pfI`0l(um3_An9;e#+T;B+E<'
        'G!?!M_(KpUiGc429WGU{Ryz28uv#MELn4UUVJMdmdn>CZ^<$iZCL>g6JVIAq0`68=V{i>jG19)$z`z6m{S@&bG7PDQslp1d1+EK3BHL(*b(AB&t6&h&<dESz'
        'RflH;ffiN|pb3qT*I{E3>u6XOqhKM5#jB}PctTVL?#)RZhD0?s2w)5X7{b5U?4g4dCxSH-3R)1l#8s|x^Y9e7DWVGa@+kUu6_cTGPykF3APOFl6ki3sKpKQ!'
        'cw~S)(_sM3d9_{$<q+*+DS#3#x~ftKP%PXXGh*-wQJAg7oDWFEhVTV4<kGmP!aqD39uaN_f{Z{?Rm=iNigl-ygF;9bYF5qr;C4JI7T6Q>(G6?fhoFjRFXC+p'
        'zZa=;MSc;|$|637D>gE^s+t#WWhrJQ|EZ!BL8Z;4S{mL8G!kA<hqJGo9X@j4&{zXlh7aRfQDp%@FDOox%+usT!VL>A7ZuDOB#VJ<!Vz4KJXIo=s)*{r3=yX~'
        '6{dJ9lQ-6QQUs7Ra8aGKcp)j3M0`g$V<KWyEfN^Ga~{@b!3vd&NKfr8aX*C4V9C-)K|=NL&=FWXA_-W75VFPO;cc<jaD-qiA#%@6-bjZFAzHXzBeY7JJc1Gq'
        'b0%xhIx?Et<Uy}t#E2(=T8I@)+T`Jp!N&#oC{`>E5^6X$lFY>u&iaV3RThs43+)6Y27yT~ZSYC}MPXiGiDY83#o&Qx;G+&^Tx2ZM25&7z8UQWK%SDr~Egs|w'
        'dI{vFctXmw#Y2Ria;yrE?1?|6O`ak%MJYOp&b%~fled)10>UstNfzcIYm+CJLrEZbIk>PWe5p(x$_4i1DgRj{n9?Q>uf!22k){HVqE)R-USsJ!_@f391J`wF'
        'lZSr70*StBW4N<vlPB&cymr3GY;v($QWs=-ZY|3uHJ3Ypzn~HjFpD7X@AY#27w|LAgX=|*Z;}E3ljr1*LjD;L6CuLa0Y6iEIUfx3Pl0xcfDR)(xip`vstOKB'
        'MW_s809y&G7*+CsTmXm|yrdVQHPpc~xEIGdFiOvdkR~hZLlnn=jueu>cZYeTnif)+>OtdxdNBIHN3fa(7<e`iL+(w;zp5~gNPyuCe%mX=(E$ck*<pe^LpdAE'
        'gk#Y~wcCbQ2e43RCT&!`V09?SiHL#^LOfoE8Sn~aVYm_u0AVNi9FL-6UJ+<P(}JNpPPiT3QB<n{1E-luLYOFp0Hv<HAdpH>m`yamL|0WgDG(rn6-gwAnRMg~'
        'U#mgUAV=s*oZhP4E)jbYACY?=W}BcR)guzSq|^@FoR0X55EWMibOMLr<f!-(UQ|<P4+zF$!RzoS_bBS37d)jQKMCju$ojOq0pt_iqrx7XxYFr}p12vD5<nKx'
        '(JG4jYyQERGNcn!eF#arsF(~mzobNj!IDx`AJzeUrKsFcdC<V0f=A0sF}XUK1pmn4h+xnb<X@+Z-7;t%<!Es+EM6q7o${BkD3TqRtO|<0wYeMev54?6UFcOv'
        '6)JO=9I6B=&!EK`mSK|iE(wA(#6e*V3-!R&B^=@tn42xaH<vVc3GPXGY)w~yqv)i?8}L|M<rx)bB3-F19$dJ{HBlU)O=L8c#nT$8qAUo=lg6bjUITy-Sc8dz'
        'OPa`NDvJj*fi2_TfLX?(0I#xmgx(h5Cj^C_P`?(Fx3DY*24Z2!O2$<-UYG2Ypa-Qu6)K_IjNTTBTB233MwK>t0d)YXBM^Xkxv*PcZuP{+H6{09uOLP(W{+6`'
        'w87*Id=3?s({^vM@I<3Iu{srnyOrHz+6uG66|^D|8LjLdNQ)Q-E{B99<4{Odwu)dEv9$%l!(qA>yO*T%h#BEmK$TUC-5Y!elQfjQ0DP~O&4mR&wXF9eDB1-f'
        'yFVvI7jOg~MAmU<NHAV786MQZ!)A-n4@I3LJWR<2TsCkkSLqz73Js1tj05X{HCY|noviE$%8F<dumXg&A;qZ!0w^}QH3?W(HcS~;Iek)A(rE%uEyBEi#W%d9'
        'S`^R|UM93kUsFY(1!v4_#F<RDMAIHI8a0(@x-{~6kb0F|0<BSwoTKs)aLTID1CGVQ!%6}HVOm-WOyRE#q8?MY?eMA^p5X9+uaq(e{S4u?UQZy7a*VLfi?~h2'
        'in^Kv__B^tOG4@>V^<e)Az`?ENrH}wigiI0p`E03zvn;!>C?Rln7pJ481P(Bvp^V`n;K7~p;i~-jxNTzIlcB2wSw)E0HRt%#hroC<ZTfhDCtbPH9-T24XFZn'
        'j@8m%ijvetH^C_NM(l`Okx$wJ+$#cKC<<ki9Z$Dfk-IY*ED21}Mb5Zx8Nns+*F^=$>ZtR{)s6)$NEpS)%NiaQ;VXMk6oX3&9W3`gDkIfV0dru1-eMg&vmsNg'
        '?Lko8oJwlArSvXs57b~os%OgFg-F{2xTGdl0^x!2>nKxI8HCo3AOmh6!Gnv_&Q(VibsAx2l)%-IZB_OFZw^)^q3Pggaqw3g1Xu|rp#)_&Ew#_2O@fv|QoLfQ'
        '7#W2tl}QNdZqT3{R6P(;BTfx7nrI$^Ek(hIX)y_cP{Vvd=D-PM+9W991#1N^C;|HD+xm4h6-Gh3Fe%)1weH$2>&FR}E+}yY8H~WjBj+7BTc(#g?|?W&`IUe<'
        'Mg2YJIe!z@@Ax_SnjoJOFnYnmexTrU#m?ym3ceq#uJG*AWTC1Bc&cB304g}$FppZd8!&{v+7O)wYp`L)q$V8%oy<_dM}=*$TXmI53JI5H5R1TSZ91zCfF+vj'
        'LF5e~Zg5dWr#+|I7a~Xk+^|klm)K$7oSZkP4!miIRIKJN2n7@st$=4vL|0X18iWf#E5xlp7Z%=dPAN2b(jr=bPDJIs%HIHjwL=6&k4K?fI?BRQQV<OE0CK<!'
        'guN1VTmi@CXhtN;2pi|U5>)YlASGO!V>%7()O|%o0Y+=jA^@$B9nmNNTTo7q_(^nCo#R&U@lGNF!IMU7Z+YDkWS~{h2<jBIEe#bOT1SlwkPbYrh_0%`O+=*{'
        '4@osSX`%?RD%}wYh5zN+fs?wZ3Q<W2>qRv!>W=gg7lrxO9aNrj9gb7OX4LkiY61zCNz?+NA12q<_(WwbsF$O*ZyD84YOhK~8;515z*<N7sybGtUKWb}$jOC?'
        'LQy3usJJ4mBJvOQv6muORZ)Q{4mU*U5NeT4Vh44?P+`Rp6OStO)w2svp|ht36~=wo>{x?`megoXEytV!1)VO*Nvcg#J29D77}>kJ$qIafQPH2G`*buy(KmJ0'
        '!w5Zyl}Td<mJh%}3gt9HcbUcx1Jc4NwX5-jvW0yiHegg91G}`;?w*DYL2VHdL{Cy1AhRtQ8fkGiMpZyZ`9{|Q9>6k2phiZ>;sjF#9-zn6g9IuL2#C<CriGY2'
        'gMxc9P#*KDN`Vz;)FlYpaMTYk)8HWprl6lnal|Gp4wUMOA_XiI1sZ~7-;z{z4)mG!NPyEtS)3X@1eG}vSyKBYd{opZR>23jqqa~$Dj-lcCk-E<(1!Z_$Uj*g'
        'HL+Ci0X>BXVHT1Vxz{v&h|-uTA~uwnYw7Mnj3>!O0sH6+B8?xUH`HANyn<_tCg$q4ed>Fc6gxR8%cKEBK@AaF!BJx+TmwN?(K+6nYXFb|O9<#)5RO}OPUa{e'
        'i$R%@2gP3=%!LP&;lb_C&m`&Pdz1oej+(`SrHY%y?DA%?FcTFpJ`vPP#bRIIMVrxU_wNz?Q?3R`?89V^sz@U^5KtD5MpGsufHGZ`m*5j*Q5{1psl&u|g;BJz'
        'g7#p*hkyfxS$AVA3TNnJPVuIWsFJOK(`rM-I73?}5?iWFT{of(jRI3rT1DKf?s%Zk7ee5`b{BP6^Qt65;3X802Rs9AB7`SdXUC{TjefMsQd%f<HLBi~q=_9U'
        '>WVfx3iRtG)x_K2D2a-TD1Bcom!rfyrA`$2Z_U#oJe(F)T!A}Sc4v7yf`@bTg0en}wyU)@v|#{&r7%juY4IqTQSS)zMUV`AU`3}wcvaon3^MP$Dzf}>=WJb5'
        ')kSxpAom=XJ4B_-)ZI@c03t9lQk;3Knx=hvxROzIS;=(D0I`Fm+GdeVli_Zsy4%EncoeN6hDzQ>r4tJte#+2B4om!5L{-AN0g&pzj#wcgtEj=u*AW6uo>9-T'
        'HBov?_<FrOC8V6Du50ctm$<7|Q^GyL0a5kSQ^Qjd8gP-PTY>OGMMM5l=`kJ&UcF%ac*K?hV9^Lq`w1*Hheb{9m9iV!l;sp9#EJW-u>rQlH0e7SpN>{?-W4V='
        'h@ib}s%X?oV*@-nwKPxwWO%r1X^ssNI;ACiF#_Uf|6GL(&~IBbFc}(%t28nQR@CCaUZ|?5qrs{rRTOy(+Fjs?k4Gu$`EqH@2Ubm;UqYHRHdt3QcRGqClo2iI'
        'ZbZUN7cHfN`uliG=NrfmhH!ups=!7Na<;S2Ap9muPJ3;lnN{c@9AOnvcSYOnTF^m|dcg|mI@o`hAF1Jis_I1`;0y(NX>>4fCq<X1qttjrFYAP&q&7*!5+o?V'
        'PD}r(qJjkIs-x|YCX#uL51^i9x!yZSGj6S{Tl}z^LKXF6ACb_y_)V1r0cr`NYNA?D4G+*BN#z?#Za^JZ-9V<6_5BCoc(@IKFRMTXZa?f93wSdRGC1e<goS$!'
        'P1rLQj33-z1UXd^c%+CX%8)h&ImW=ZhjnKWknXD#FzbXPr+m7gy?_V<Ll0kf?!&E9TdhMp<D%-F@$(jW*oWcN3hQ*b)t53ahLjqHX~Po*>gEqmy}lAUOD@-i'
        'nbNw<NpUj#9)@!=<U)0t3WB0I8H5fTl&AYcXb{@tt%wk*XnQrUw`o$k6)QlISlq?M>lz^WHL4FGR@9=Ui^~9_F?R&Yw2v?H4|Nw8^{N}{BO+H5T~&3Pdg|S!'
        'sGFK|MASD{$woU%^;ri(C8)3#Vz8{Y33zZNP!hn3j5ky1x)%><iS?w!N4#r<)h+E<PEG|ZA*1ZGsFF3FQxZeMcY`lQy}1>bYfV`{QTD0HsL{Sk>EI(Op3}A~'
        'YK4g~f1XdJ{5$pH6T^=>!m3b-ilERbS+v1NNxgcv8>kuBi?xNzio8rkc5JaLQd8j@&N=dH^PS=NoOVMX)&cCh%XNfR`36caIZCfnD@{nyDoe(cDb^}N0~HmP'
        '=h`Bu4M%uOBrR>ncyL){^@uWtiD_4t*+k(FDMbtp;L`<KYEmG@gdW@Yn2XAiB^4W~x<J8{4+|A_rxzu+DNV=$SGL8F!2oHy1;Q1oii?OdR+fxev7*dEj3bVs'
        'YD+FQTN4EZp%O74tR_#jO~pK&lMrtxsV$k>3uspjte6=UG3?ru@quMz&CDB~*kn}MGUX!`RXG90Ohl})UNOKi?d+t`K}Vdowq<CqW-tmy4HqW1cwMtbXm4RO'
        'Ot&#JureyggN@VC3sHDi8M7+3e|cPil^1cXS5=!?a5qO8YM4*dxL6xA3>l!u6xf!e{SIkk1}1=i3QDMgG4U2#ru4J4h<|_}-n3MWCGDox08w5zJG1Iz9)bi}'
        'Kt!57V9lowEHWsJ2C1wdlNK_tAS29Wcvui$UL_6_h2bvFu*w^D(TBSxt-XArtlscVfJ8e6mEckHV}-R;hoa`k;(UWBom{6yC`4hx3pz(2EPqK|H|={W(Hg1@'
        'h3VhAxs!GWYghv41(-|#3{~zL6Go^)!8wRSm^a;0b$NmIdLleA)Po$dg(^s-&2flk6eVC-$YJKBi79Hf*VM=>qdH5Kb;t87`agndPW$mgc&yJVa0HNy8eCP>'
        '{{hXZddv-VDuXY1Dh#yNPbj-YRc%Ynt5K^~-ChOv=L>wN!(@DV)0PG)_OvH~(}7P$r>hi{g79?yOOcYYEp4Q9R)O|KvoH0c`}77Q53<3i(nraoc;i#uRl}(<'
        'g`5PZc58LHlur$v(ko5}lQ{Sskydh2OwXyIl}d^}spN)o5_F6PIl*YNV5Q`s^R%^%Q#%u#K4Ow;uBb<!L(AcosZ&-Z^_<uu;uVS!=nR3ho*QZ)Lx4eqk(NEF'
        '=ZG$7(>xTN6V*{^PC?r{iVe7QvPIO@C*~FklLCz)>6)mox^9r8wq#J<f>XpzQ>t!<5(29&3i*V2uUgOPNDfasY*n$IrbW?pdFm1)VH47%6`eYlY2PW8SDkCA'
        '#zAACx14rz!nERU!@6IZiuv%4ns%&-h||{{3lwot#+9-{p2@VLBMz}1qUO|-FB`15?YzF*$GcCAXXVeQuz6IzwRd<l+up&y=<vtI4+<lxKhX;x%%-D*qdVj2'
        '{Ig;F(QL9mE+#tfraSv=ygxZQD!mNn!#RuI+8Ir6A0BMqolbV@@6soDj_3YALs#F&'
    ),
    'instances/I003/003_small_3.json': (
        'c-rk;>u(&@75`qT|HH@<QjnbCz8^^afI`()eNYkl3DMDbcN|Z>FJ@;0ZiwWBP!dRMLz)1=fPz{QC^$joktclUpHlDI{?vb==g#cT&dlE3;1IL2aUvzF`#9&^'
        '^E>C<bMDOC6F>cl<IJ?8=3FhPd)1&_iNaPKHXAdKJ10zEt~Xw41<*XRaq}PBZ-3QW|8o2CN^k9U@9VF-t7m%`zvx}Ov32!K_w1X_p=Vxb9&X3}vA{VRH!BN%'
        'I}R((Z-4ch-#<DtTcX<V>j~BF-CMootKENG?%rM5I`#LhZ&x?(y|H;`ZEO9Tt@SJ0Z>?{C_;xnA2{P8hKl?^fuQ~Uppc0426EeNE<?fA@?)gi-<vYE#4|;3w'
        '_Rg;M);|5;-Sge^uk>DrAD0i|N1e@2Ki#;woUQ|!x*y!$ys`|udYA5X@7y*&`qR#Cy>@!@^sVmtt?gG=daqsF`tr>G?w;$udA@u1YT8&F|L!4@QontEK>chN'
        'wDivPjc?xD`tlM?HvCr4^c!!!zIpi!taj_03n_{JE}!bHebT#gW$UYdZ?7%)K0gfudM|&xdGGRI!0GPVHPF<?%}+LNe%8D6SxO2RRl|1FN$_*pm7w8AVY3Yk'
        'fk}7${msAKNL9N1!BtQ-kjeB}4Ju*V=<+yB@d1}M=<?aL6S|i?|8WP_>-XNi-d+7DT`;gihcW22sLFE#qA;)Hg^xR_{z6zpUWdIKUvzK%8)&44Gm*^vAKTsu'
        'e|GUC2$8I`Z5DL#FWn2L7L6uAu#KCq87+Nz3K$s7zI}i5&S!n1Lm=`*UjU+u7J`OMQT_KJnNoaipvuKy$s4G%s6`{{g-<qazY78<1P$if%a^xLT}Uu`E!9k_'
        '-BedOdClzAGpREB1Ho5ryfHd(^-SI>`UdvJ)y;DsZ+(4z^Y5ScF5T)~Ia{2OjqSd2YHR&wN;+LWXk+Wcf29g3FShQ74X*+VjU)IK7uTDj(Oo~=JN4$~?T>oz'
        'eE^2vyS@Tun=T_otozD851ap9z5TO|Z{FR!^Uh-_-@JeWR~wQ^Xm8y7>(*DVY<>Ic7@g%^H=7C?hZ#c&AWjsC^|d>qR}f+a^mh$>CnMHf`J}gYE@f{l{O;A>'
        'xxd1&lu1gs0HRTIHXB%WSI?Kw+J5<3_v~MQ(qnz`SFUfpe9sI`xaX*Ce|Tnd{jH%+U?qv@*-Fv@U|HMmtd^mh4})6OtNX21*f=(f_RteHTAkRd`myh|O<+y!'
        'IO~TIjUaxZ87+D(KZ58T2ay>tlLnXG>lb?G-srBJ2Cp8<3X>|$c3hf~#xu*<YEbtZ)zav`!z9LGo0G*pFN=NYb~RLQcm49lt#gHG^=37wmF2p2rTad(!nN+_'
        '%Y9CR87GJ8AI|aOrkCimtf-fM_mXp{@3R+gJZfl<>dtL+U>gK6+6BR0dIIJegPJ_ik1C~kzlM2FJ=wjUu^iE+nK&0jUUMFtw+<Qz<FL&AsNtR{Z9t|LG!EI6'
        '{Agj~T&H?0h|T!2X5A-jT1@RMjyjdN69prdX4LZRbK};Z_QI5~I_sGHWY($pEx!`ROP;Z}lLgU?s>aevJAu@E)T{%s=8)8^GuH{hSqw$!iTp;p)r?{bhg8#j'
        'CZlT4x`9nI3Xg@2SqD}Shm9nYnRTA;_>CAi7O7^M?$fnkkSW2WRsLL9OT>neW;3sP>Edz?ea)S;A(G`&#yDEdMgW0*tc9DXn9F}AD%TyVv9P}UrZ$mGUuw62'
        'agkImk(w+^5k}`fZ#m^?ZMLvtCXi-fR@-g?5H*mf1#Z=8gek#nHjvE}o&HGvOO<X9rzf)1ET5Cl99?R}3xP?e+jYNIb70pEB9O+fIrC8v9$Sc=KDjKp8#;R}'
        'Y%Chu6lIBD;(g6dR0#^yf%KAdENBFg9|u*(DBh_wn^D!6>M&HK{#n>PhTH~y7!7U9v?YZ^Ayt5mrxJH4DF4Z!XB66>G03$S!d4wD(|HD#52I>@AxB`(YSzMP'
        'GTAv27$s#0JU0|4zogN?<Kd!^j>Cy7nV8Kt9mXyb!-nT(%S6Zs5$YmEahVDwT2G=wEy4&@rlJMLlc+EY6^;li(;-U8Np!eP8Y#<Ulu%?68DSyA7#UTuCKHz>'
        'ElQ@mtYqYB!X}YXHZn}=5iN7XC(+TCWl=^()PprqljvY%A%rv@5lHa74O)VF=6IgpZimMj#&=34-*>?h!+|Hvjy95+F|y}9*Gi7s$gy$c#yGr{GPh9{wnjOQ'
        'oi%t^nJF7xZEFM|ZTR%}f<ZJL#OGl&t%Z;@=OXvaFS3|C=eOZskT40(u<ySZ)?rU{a|ME#<<<LPI3I1FZu-?iz<k;dixKo_;M)SGVd}xwc^r1XIIIWW0_+{-'
        '*qKmI6P4I+R040Y?mXrQG|F*gkU}F;jEo`NmbE<Z)xGdfc1bWo7S_Djn(`tDp>gnJV$}UO3STsm9r0_GPA$Qs(}qII`6Z|(f?t6%-;C<e<<8`G`q3I_u+3NU'
        'M(3sD%r@FGXs3Pzo<EQT5@ks70warWQnfUH&l^rF3V=^gZ3OKyJi+sw)RjClsM!t;{ZbK_Rcw8gprTC&^Yf4*8U_5SQHcUDine2nElZi5xh0tQNY3a_7Bbq{'
        'pP%=VLxTy7F`vNr>7d%F0NW_2G(qJ{jxk5WmKNDsOl2^oq?ag&nw@xpJd?!vc_TSCb07%}A`|+KgHQVL!Z-~Wuk_k4gmGnI0!KB0<I!X?u#B6Ie;iEO2;dmH'
        '*5#LMx!nN_AdIG^!qDL2W}{*JtYA!F@pi{TF19!pauFZ(ENCSbFphW)ueA`4qmQVa0kJZ`RtA-c47i;EwlWxQ`vngEL=I|49LPAxDkBjt2g7g`ISxa{L;AEt'
        '^_e4{p~;8ArQ<E8#-49#MJC!WCc)H2xsYZ%su=_|NUlu`OY(|j_j($JHtSGYw1XO$F+@#MZ98e^;S|n5`jd0z@gxeljKfN1P*|t-olyEiBQzlzNSU}Eg>#)`'
        'SB2s!2pX_T2RNCX!%|1(4^2#b%yj83W*ed;c_rD;rcR7d&iB&HSNo0Lu(%HkYZ$H|S1Uo{5kZNVk@UhwH87hN%I#+ZsVWPAAE+}5&7+#)R^lfiC#VjSkP-+E'
        'Ka9~MPIErl1KJM6k?iq9E*r_J_Q-_pK|wni1`c%lI6RUgRqdp^Vy5l;p-B=dOwEi|-<AWw6WQ@L<WwE=T&(6VWxVhZ@Z-h6IPgb;M!Zp=vM=&MqLI1c{8$I)'
        'g)MkMGufDJbP*b%{Y07u^*ge3q~59p2HHdkd5bJ3jU#2ipadv2&~gJSH}G<UC^yJ*gDN-ZazmD1XXo3=xoB<y`Ow@PR63U8W~N#wUMy8bVljyul(XnTf@qwV'
        'xr%72sZvtmLcum;GL<A4bA_1F@E22rwJPjs18*5kUylb1VWk#$xe=r=U_N{?=pVDCpciKMpYRR(xl0IRNSh-GiKXJjGy8H@ni!ai#t#bWVY{8`4!QX{ex}e<'
        '*!<efN(hl^aCT<dH6u{9H&}S^Vv=Lk(zTnRqnq*sxcPnI#s_f!nBb;6hFiLVV?iX*iVDd&v*L}3<V0eE1=WmeLZ<;Zb}^IEK+Zr=Oexv-h|^t&=Ld-IZN$Zn'
        '5eJ=^BYA+D6N(rv7K$0<3PL_590DqYQ_Ar)5SK1znrR9lT`?}O*!O^oT?pz2fbVI**^U9n%2k*UOckY&32|w~n_|kTP+AhACD(i!coWDjF<2dv90{o?-~WKK'
        'T?pw1fbVI*^^O52)I}KbHjX*eI}{a9lZS|df|WpuYl$JavuPksUD$Srgv^afCN#jl?-AF#5YrD3-`j{|wDY_TyA<jjNidd}F)Hk78y7@lg0SX<A+D#Bwn-!e'
        'K?+MQ!A9x62fPI5!-?t#fbVI*$<FgODqTz{RYW4CaPj1{4>)m&;uNwrj1{JW%BiGn$mK$DBpDJEV*CEbo9sqJKfrqr<1Kd#H`9P6(x6DGG=*RG!&Rt=DAP;|'
        'in)Ma(+TKQ6AXEq5{e<%efB-zau?$H0pNQYaJ6H=6@_>Xg^os;QmDFYctcVL9oRfz;hbYOrH3cPWkNx&ra0DG5Vh~|R=W_<5Afd0c<=o62W`Hrpppu%g$5{z'
        '6>p9?)m$L08AN_Gl|vUyT>*9{%$pdTN-)p;Uy|)YKtBL{PoJdQ-+wUg4~{!>(XPRg2u%rM_SYYXONGFIvy{XXZFpQsM$ml$FMXR)K%Cz9{Rb(Tz)~Tp1vWC>'
        '7je7;$jMm9i!Y^HF)yC+P6GWQzvHBKia7X{s})m7nIaq9*Y>cCxrk~o3kq8}gaL~9bRegod(9am9D{}O?@)*Db;Q*Jo~uqmTyR%vA~mFLNI+p`0bD>Z#S&w|'
        'AXk!HlIh^hTrH_oumMRz%mdPWkM{#VIhhpHg{wHh1c7@~!Gy3Mvq^>^4p7XX3|4|pEvO^T1r>yvgo0|h?;-yVN9k;*kW1uJ*ugcT1S5^@+qlA%C@L^f3=%vs'
        '9l(hT0-7L$w4h*vWZ&a0cH;#I<r0RuIVxuiG9vraa3+y3r(6Wa0xnEUBT;8A0q-W7C}iGDN9^Ef_yfG+bO89CuEfW@m|p%mKmX+khFpko!eI-i9BXWU-vvUc'
        '!W=+HjB2IE<>~ysfQ#?*QXA(`l7R?BBar5yR^n`YMCbQK9P{1T!FS;WC(2#G5+kUzIaWfBd3M6JhC&D<0x26SrFK8uw?<%g5R9NcBoK;<Uq$^$PhRi=;Clt|'
        '(g&r<hveV&lTxz7?-K^!r<-Rdh03Pd39^sLA7b1Y%e{D5woBaEIPQ#nZ|>hi^O#JNJIB-HPN!;hN=?)1r1$|eKi=l2y7uDZkRN*O(~Wf;O_Td{HD9>X?uWNJ'
        'K27c#PZM{|rpcX=eZR{*XrwLWd-<z)tSMjas@=54F8wK7J>0)T$IvQVHkiK)=fuh4(rSKkMcK*8`gu?>3b#rYE*T@^?lUb2Tey~tC#*Flgi0Zlc~C4%*ImvK'
        'krpZ($`g(yCm16}<(Lc7vgKR&FiJQgL<>d{VOZGtC@4V~Rf;ji2xb%SgnQTuE#1&L_Lk4_8pS$&2NFx9%(uRTDWyl2s?tFUDbPCA=6(XE>5f#|XCyUZLQ{bh'
        'l~^)uWkk3Z1ZyZU36q@Z@fXcyZj{{zj`Oz_&D6|=bGb(W!%L}>yOu_8+?z=*Y@Ua*E-N-iyRvFHtN4a}xsnlMH#1Hsj-xrKHCs_w334SMtmEYW0Y!qwSO'
    ),
    'instances/I004/004_large_1.json': (
        'c-rlKZI5J0b>{b#_CJ(bvINqQj`I=`CoJs;3$J#qeenv|PZnFMsm`7$Pj^*QRSnEyqyd9HV7xOn2HP+;!txr-+5?u2J-qtE{*;}n>G|Zpu+O=fS(SNj-0ZIG'
        '&bm}q0&2Q5Z$`vDFVA_2h;u&kZ~x8C&Yg$HM=#zVKiIuHKG{D$czAknba>}ic0S|Z&3$|N>ccTUzVq%ofA#*K{?qx}KYafiZ=ApN<MV(1=d(9oKmXc4o`3BJ'
        'kH7PUv)BJ<=K~-6)X|4dPWN6K?|k(1X#eHClhcF!o&WOd|M|at@XiaZQ4jYXG^3vV^hf8fedp}2zH#=`Hy(fPk01ZboA3SX58wOATaVxV`Qx|0{r;c4{r+G6'
        '>BWzau*L@m|8vh*x_k8EZ;kg)4?fupbN<$AXFqu3>?>bCf9)sdZ++|ht#6*c{^t2xfBUaL{mR)_zIguo_{%pwKp)(B?{EM1-FIG_yazry`__-&`}S*?>-_6K'
        'JNwCx{V&s>z5e*ipMUT3KRSE+NALgM8|PpC+T$O7;a`9HrL#Z!%Gpo9Gx>1w`EP!JC!_!PE3?sGKLeHi?ECNj{Ldf%@ay=o&-dmRrXRlZ`|o|@3wYbdKmY1v'
        'i2wK6=g!~y-uX|y{rI2$;r+K>JOBI7<AL+v`J4BC_Kn#CpFex+yP(v&?|kpwcmD4D>wh;H3KQKuI5~dQ@Neg2e|)%id~kGv2{Fmp+kf%i|N6m%r0;+0J0LZN'
        'xuECW@&3Vy)AEz}$sYJ}0$Tp&<V$@0>h9jJ?BIR(&j0lLXK()X<b^R^_z;1vi=_P0Y*75}(eA;o>`dr)fR~u3;rS2#@$5(cfH5Y5vviny|Knu$GkY(*@>wjR'
        'dD9brp|Ab!*;haJic<m$d-t6$JC%O;IZWU@`<K6X?<apZ9rThB^Mig0gT7K3(1%$h{}YCsjQH^xDPI}Cx;rE1A{Bk9U;W;@KmH~b+zjYEfB&^_y#KkcHaz<B'
        'gfbKAPG~i^UjOx*UziYc`XF@W2Y=Xo@XasGOT|>c{_#8Sed%u=|MU0X`{Tbq|N4*4zy12+FD{-v`{L&wzx~c+=*jDY8jt_-|4azde%S|m2Zy`+c+t~i{Oxq{'
        'eJ9*Fd;9hC&;8MRKmP0UKmQg4|NQ%JKx`+kG2z(R7ytK%{QrLM$N%o#pMUecpZwV`Pv)Ip;7rvnhiS%s_nkj@{7+we{4c-PL$i6+z4$38j$d4^064KY*p#{*'
        'x?&M;fPUYF?pzFZ_Qv<l-}=&IdYAB@e&_s4e}Km(lS~F)V4{=x;@6n+?9H#Vxb^<;eE012-^ED3JYD`9-+%l&Kl4YM+2=-k|1ZDr-rIk2NfW$Dv-FEMnLGf='
        'djHSfY_sm(!TA2&-3NOQA08aObcy!(=HT$*qto5Hd#8K5Cl0I=IllNFPaKX<KXr8c%I?FxW1#ox_}Cw~GXa<L-~a0Qm;UhVjn6}?FV~76?H`?-wtg|ev&yq~'
        '#}D=n@3x+vDoi6BwclJ|-|hwWP0ZCLdC%Vd#=AfI(!$Rk9Nit?Z?EgS-#+^bsKR&8{{FS;OtW8n_LBUUzu7%K+HL6BCe&~L*Wcdxz*J|y_Ja@l*j?I<4j;h`'
        'Vi_k33;XR~#cy4pmj7_?c)#_#|AgQD#;=`y|6<AxHT{P#j*oYb?m>AUfC2}n2kqHE>a#aQn+<b+eE5MHkw3Wb!xtajeQA8^&$lT%`qdg0CvtXr{AmC5(ebz='
        'X-<~k{CMB{Prk)Z4(`6N<NnDDJNtVN_x2A?U)^<i`|QHfoK(GIO}@lX_l}PqV6dahp<dW|@zDX4#Ye<9$9sn-508#dD>F<eJ)NXW_KUAE&C&6}O9zK9?BESf'
        '4-Oko=7pV4JlZ=v#f*!iUQl{EZiNRIL~yri@5O`r&9d>N8}qxnlb4(OU`n~q);MzEPq}bBJUSc$*n1`1QE|@ySxVf|B^ejqZ{Daa9cH@f(E^VbhnjPwmak=z'
        'jXVGMPj=d9?Ivu|6PS2mRoQ+BM%>4W9zv}i9Ue>uy!bVSy&&}DFU|i=h+c=&&s?}>^FH~VkG^_%`tsP_>HB-f@ULNY$H!RB-u<0>$K!*SUOwHK4tL?)T`K$i'
        'gTq&RY!2bV^J~=a=+W{1cwzXx`}bend1-t&KHfVW-`#P_@9ZBP9p80Xy~K)%f-abk%jss{X}A<F|E!557JLPK@f(dkEKvW~E>&aU^N%^}PF_BE_yD50^D(?X'
        'p1QyA$cJIHj_x1aZGOD-;jvTcf(0MHT+aL}b&+S678kj*6Lq8}^1}RQACgg)#Frm^{Dt;7Tp33K@!~jPM3imWIMNv>j7m(pFiseSL`#>Wwb$Yj7nj2$N~J6t'
        'Cw9i+kz`(6&WC6ea?xeuq{=ukXljq69OJTaa%UVFMJXL_Wy;Hju?l&}qPDqZL`%6<I^#reIF$A{*?8$V6e{nPvvmeaCQHZZiZf^`Ik)MYm1yZeHF+*MQcDgg'
        'Sz0<yO`c<04k6DmER|={3W1VQSD<rP{$jC0A<|qbin>%YC{+f^skA9A!pj$wD-^PvIx40mE|(#z=$NKJZ4xDZ0<BBs%|t?OYnf?SDvcZ}LS(5UjGS~SshMg*'
        '#3mhDm*r~4Rg@Nv?KcZ0FNHIfn&N9pZ7JeVmanKL*Hk37^h`A`#YL`(bu4Y>gJ+zUFQ|sp5-GI@S`LhyD+FR`+e3k^U9KKnlWGV|>gsD;ibPy0LX=@g+bfD?'
        'IiyJqt3y$3>zO<O^ra@&DWnb*72~DMmzr4TkUL_XBQG_JB2{o~n|p9AE>#cF3ezmBb=?MCK2S}pjiqC#IrCCXlT`DotR>cs9a>JITv<@!ju2^HZau_m`Wm|C'
        'L(3CbR;q?NcN8tc$Sw64YhoQ^%i@2idE0rORl>`Q2w->b<mBL`LwDj^zV|d1Xw5it$zSMx$h8lp_Mz53jI|F_?ZaIA(C+k*Za#pizD%hN2Y0XbY4yda`sP%9'
        'b*jEQRbL+dOV2y?1YdPtRmlZcr1oi*7F?wT*M*=;3$D_FtF+)MEx0NPTzxn0m4#|VTBRCSDIrx#NR<*&*M}-4q)G{?QbMYfkSZml%4Mm(8_=bO8PiP3EY&c}'
        'UR<Uc?jM|-&gV7m{D+H##fy6<_!E?FG8Yezk3N0y;NbMt(Oml6f3^EynxmLcMSSFF@9si2;Ujwoi|K`rj`wQW1fO*G^my-+<NLd(2M@-(FCRTRZYLI+(I;uV'
        ')4jv}@$M@Rc7Ay$h3<@<hb(kf(Rl_kTmjur>^|5%_^tX%VhEL~x%Kg6G79)lAA>Fy@?h`u_~6sNwh!;!-+y$!;mD(tgTt40{v(KUjK7U{?j0RJz*nO?bD6O2'
        '9>FXPwm+{vyOZZU%k<FsJ;7HVU1YV6$0rB(55~ThJx^s$^4s&G^YD0#dB%4S$0uzDjX&{df^NJ1(9y|(kKfuPx!BQ|WYZQ%<wM-NH{NfO;J<#je>{d*ob0%`'
        'U8IzEUVIh5`=vRt|Lj7>_jK>xz1?P0ZOOzGmrVST@!d!JnD%(Qe*}`hy5j=r)5_ws6=9kEq(ztG@$u24(<SR!ww!-|*la8B?A-@r-6VbzTDf=navud;FLzHq'
        'b#S`>@{$>C$&4RuevBzkk9PJx38D4{?D)9V*Kf)4$s_OpmTi(szZAIBqr*ejv;|>;#Me~|fk#EP+>z|67Cz+)Gd{d~xcl(sgTC>D)F<HT1XP`1f9V9VJ^@uH'
        '2(dcD-qIQDN;7aD%l11MH^+v{x0svZa^lPJr8VluKD_H=#!GN{wEN0L*ylfbc<gxpN&}IjFb8S1t;`vy9Ub3w3~RjI#(sSSj~+d^|LV@k_&&rKsOh^=I}?9+'
        'XJL<U`s2Cnqh%w^d7{-}W*biv`EEw~?}rBt(HP2c{rKR;M~z(_pMGjQKEzw@U?#T*m3@Z!O+{DI3tH~Ja$yoP&l9P>cl(*n$n)RYg|1FN+`ZiVI#_sz%Qu+Y'
        'N`UKe{9y0?#gMxPhj+(rw8ES{o2_d9W$+K=JU;NFOpB&uuYsKL-Agy5#e|*sAqu~=b9Aq<0Vg}ak&ELwbN<N1uGX<b_iV#wIU6Fzo$}$A=7zfaXkryFsQn~v'
        'ax;p~yw~~NsmccVXD*I^z^i)X=f>{uy?QYh@dX7xxd@CieWW?mo~fhEe>TxZcR^a(c&}H-<AN2w@M6N^$CH7ZXFFs6>cuw;9?64;_s7oNh7R*W+4dYe@o6VE'
        '?Zl;>n6wj*c4E;^96F0ZTOXA62lHWNH>B)_lig6V8%B0R$cyl?{YhuV)LAlh*36wXbC<rIHFIap+*vbs*36wXb7#%mSu=OmES)t=XU)<Tiq4v)vu5e6SvqT$'
        '&YGpOX6dZ?A^^KM9@HEwnG^1L%Y8IU&r~upckV9aJZkZ1gD4G5w&Sc>0MWp~NR^2s7r40;ZGK<ij{CBWxsD-AvY3Plr6LP1!wgTmA<ieqFCXmRAMegRL5ok^'
        'JNWc?dQxE$^ep^*dPs8iy^dnS3UWx6IkMQ|v8Q(6(yV6``X3rUI5;_(&@YVUbC7oyzFBzLlcW6u7_-^&gNkEy3~KMr-hBM&#tpwed3k@d>$fdod5fVnp3|1)'
        'w~ghC$(^U-xe`3?5`B9ni^RlLmM4=^$YRkLW05=v%M*f#SQzV!cvMt2pXFs8$i8Ly&1U&x;``~49dN0|l$7DqlP>Ir&LMk_CLxs|IR@5YkUfsbSaV_$EQ2Y<'
        'jc0m`qt6N2w@kn3Oy{eEJ8=X@wd5$2!1!Vnrt>HihV#ZTa+bWX&3=76CmWe0*2E=i64ku<Jm+<w`<CZ7oacIFmS;t%R#G7rvXD!vaGXZ0!Pv+$m6S`-VOUNh'
        'N?9XfM$MV1wTw+<xvm4*w=BQmEDu*^dErq^Qou?}g-xp*j|w~|usR#lK>U`GnMTVc3PMXxn-A(?4WPbd_YG$E)#EcK3MT|!R`8z?7Gs`^_{<OyWgt4Gln}-Z'
        '6Q5<j4itjGWh=!ZZ9K=zI`DkU@te(Yxq7bEPx>P=Q&X16q0Vr)O7PkWsiSFFxSw{Nxz-#IMJDEim0Gw3k(sOk)wdkK*&L@8w#xHJO8~CNP&DL4z`op2VTc4G'
        'IPwcJk;*`M*2I!RP)<q|(&n?AcpbRDW%&(f`PG9n9g!*(GYL6q?1|3c+$H!+Arj}sn|aq5pJAy?iHor&(qx<Oyzx44earHj&2qbXfR;y0oFYIQ;GUD!w@gbE'
        'Ji>S;=UmhVVY!VWVnn|roA4;b%|9DqYk>7F$8R>rX@x9I8igVTuS^I`O}U5VqE73QsW2QT9*E_N7||qW%|f@pbqni2^)171GQ;)iDsD8AATc2PN-CVC>bXgb'
        'A^Q0!3K>RV7={y%sKm%Ib1Dh3;^uFahIOF&mgP5`<yYS?)jX1<md#R#IY=GWvlZ|=X@+-4d7$_#k0>~x8<${Swq^6rH<GRc*|$8u;XId>pk0j>kg3$1VC;c*'
        '3rexDq{w-oEfqjJGfP$xV#EJ!z6U33!S*fBZ#vJf9;caskj<e%PR*5{D$g|sW#6qN#Aw_~f?VSfC>F60IcW$KZowHSvbA9QmghH{=ZnSJp3aA}QKB#*B#ET@'
        'At(xDAy|e`#59lt*Ibwg@FwwR&~OVbC8c!$`<CH1nc=d+jikUMGSg79A1zACRai&-MjAlz%uzKA1nY4mZ0x(H8reC&`R-d@2dr<Ie&d-Qugr8Vqf~@T(G(?+'
        'SRLH8sF?|SeUW6v2C5mNQLxfNC6~xy^J|8*82X&hearJ3&U0F!m_QtXcqAcfO2v8(JVr|vm~ug!mRiBwH6D0mBc_tbeYo~b=Zy^0$~vHZ%krDea*<U^14RQF'
        'Bf_*oIrNkUDiVZqbWl$;RAnHR%&;)vxaAmcf&V7!!1XQ1Z#2jG>Ksq-%o4)05?EB?Vw082FfD|f5uX`oF3$ZycwR;!!EXx^VOgT&%|G$TYr*v`&u=)-X@wk|'
        '(I_KCE1rwNpS1%~G71Reh+?#yjd>tw=RAUJa!{-$1Sz+mUI^uNVEdNmH=XCS%H~Q?jbecS-&}fjSAgxx5&|N%sAZ@VQ5+J&#T+P6EGoBPe}&e8?OUGTaGuKw'
        ')w$ECaEb|0P+_ywbLH4?IB*V0m~^q<?RBPOAezO%YXpqK<rai$v<_(BvixSVoUR_JSs3|oVU0;cR7>?c$0Fu608>aA!Cc5goqG%_iIZsxa3squ$hyipkbTSZ'
        'o6hsAJ8)%G;E@IOB0#C+zCvKE2#ySorS=)<Yjoh$??Z;nDmm(HI4Q9XVBd25Msr-QejZBT5~&38E!5y;?dx}yLbMWMkie8Ow>_up;&~YPQ4WoqsYEO%-GWvd'
        'X$`=>W%`Y0I<0UDE{(kYe#${iV$}LBs%ixItJAq~%mbZ=3dEYg?U<toZ9c~-t^?e+9KYEdk1JK@j)gL!ucRzJr<)-ODRPM=XWvDQ!xiWj%PC1Nekkh}cyMtY'
        'xW4824d*#u{jyS`5ht(MiC8SR8cSZDlwb;8``(L)0NjT<DM3~^i}(Hs7F(I$joewWbs+ne<2Rb)ah2i%tVTJeXda|-PjLYyPj!akA)3X(Y6V&L3f*cMAzIx0'
        ';sR?y^)1V9Hp^E?zsV?PI710RScpVczrK*TNJ$|pWP?f?X!A6r<l8?f<%pPa^BJDjfa+U@-)M%5u2Q@g-cS(D*`%n{&qw&>21ijuMWuv+ZYbF(dB)dU+h#<R'
        'y7{M|MArc7TaMpsj`P)(oP<W2g1{FdhxH)U?zU9G5MXL>ST`A{y=@s~0@J-20B}9sf)d@V>p=D`({DP{X@xx%<&g!lqKLkXtCy5?6q?(}3@1->y9U>Fv0Tzf'
        'Ik2hs?qXrN1(z4nI>3F)@|(?axq2o>{O&@7>PnhRtcPhyyvAOREO6rr4|S+HhZF$nnV6~EhQgk<4q)H1{D!mq>SvmnN2Q3PdM>P)Iahh^TP_W*djSFtI?NFX'
        '8L5`wz)l8_({2H@(>kDi%k-Ph^t?jWH6Z+n%?U!0RNYvKBZP2;EkzT!dIQz()iO%K_f89Y7m!;}3M{V!*|!Y8(G0(ODu!)DexomN2Bb?*CdLmzTFPDlKg2jx'
        'A_gv7k)|hriI!V%)Nu`nzGe6?awnw~H%>n~-s=T)mXWC#$5d3k?_BL{1bYw69L0qqTd}_I%z5@Co^xEnba~<#C|Dms90{LIl=aEy9O(*7=U%2SmPV^`J*1~)'
        '`*S`WVOQljXYszLViBBVO4WK$VFVMdC90H|EF~R^<-nto#GQ_ka?)ZO&+;e7<mIX?Co!lnJ7{~8npo<7o8K*_qJFtSdpA_p&T$=4vIt(Mkl4F#Z#>7#s!b7>'
        'X?cLHQuoqR<dCY_b;BFQM2On`Lbnd5<OvH=#xw<JL#BD-S^gBgPkZ9CW!60DNVzEc9RLJjRb#FrPjJG5Mh!6enTBGz+ZbUp&Lu=asCEmu{$!tBugY`<P2iQ8'
        'MrAlfRAo9eT?np|QT8S*y+Qf<nJ%Nq%?c7*3@l~ynI6}1*Eo0-rj-1EL~#G8e&R83<JuEw4I@wnx`hY}B*f|mB>XDkwx&Sug|xkc`~80V$Pbu!Zz6CWj(NTE'
        'o2b`#^{f}332^0lc+O8|x;#sbN5mMO>JRwCZ^=I2e&*V*=kbYbU(}W7r{`rI4L7umfb9s>ERs-PwLkIQRWt83E1dFBr9)uLMG9vx;wxp_R%f-c>|2g+U_q!Q'
        'z^-uwE>Z!vEgFaV&S~^^(!~n6&YaUQs4g%;rf?*iVr4O<jR*C$ln073qNrjDGffD3bG=fGSu7zTOk+RcI?$<@JSvd9n3EW%q_?2z+tbvEkuA?}*=8E^)q%ZC'
        'uA_Llr&M69>nu;KG5HmAgyy-wjndko9Wu$jsjrC9O3;nR_7+E<&z5=g6kJLv<cQ#0Tic_T*OZ!m)`2*BYn>bix~4>aOR5lYR-;>RNa86Ha4Vc~jmZzN#$Y*_'
        'BfIqQ95H(^^(GBKb}Iw%TnmEn1bAn<708}eJ_)r1+9LrjStJ%R81y>BVL5@L1gAY)=REPX0lUKQDB?SRqA93uyvv@~QK&iQ5hLD7-ZUlV7<yDZs-KYvUPyx5'
        'r_QcV#iJQSPlOW|avSokYw5JHW%)*4F<*x2h|#hY%9I5jT&bgaQhclUZw{f@V5rWBCYy-C%#!e?!}?QnL|h@go)iiUhfPXuI^@NA0WgHYzLA#LD2Fsq{VzY1'
        '6C@y{^!|9;uJtSSL)>!wCWHFb_e~RzVk%TP8F^l#o`lK9L``Kq>SSuJ57nce$cnzP@0Gdv`8Le@MMU+ujtUaV5c0$fw@g`Krm3ppgy4-W0}Mjeq3)?r81W>G'
        'OeF45Y`*8laV@ZJBaH+FXAaS*ehkV_L|SA&eUuXbl?LNE=6A<Uf@R9vZq^;CcuHV54d5tz@!p%|+5G+&d5M-%v^UYZeq47r2ivpPs!5xlgn6=#uh72S@BEMy'
        'FSkv~u}8<<Rq{YM5v)BArQ&|p5+WzCFC?3vS(mbg&6F*}e}T>TlXuVL>RYBMjUpNBvw0nm5V-gBlOJUUxeFL0LxH+?-8A;g&;^0o=BHqI<z4b6N}d^>TlNSo'
        'nwr*ioJ00d9O@M;<bnE@L&+@}yvJN5XHL5LyJwtN*79X6*AWG_l+~a%WTnn?i9vHNq#~)<K+Zbsi=W#G#9V^#EvOapG-{r&j_d{>*c%!9rBdi{{gk5tOB23S'
        '<&xu2hu7msy?MHom|O-EZ;v^y(n2T45wp1l7r=WC^}_q?*OIsx+_%Vs74pP7V0*~@4!`Rjx2>{PJLb6M`7bojdBw}+OOf4=IdX^~qSp*aJqKH}Mvee>@_XH3'
        'utZFRTqe!FTc1no_Ui^B`%{GFEBJ2-4!IYA@w0<ca=mR5=RlrV_iGI)$zcAQZ<B|Rfi{TGQ`#PKT<J7S_7V~jioq)iB)PtCD%2cAF|WxJhiYOCo*Vqfq+TS('
        's~_9~V9)C~<>;X~SSg}JzIobnlsN?|<keXa#oJ&mI}|)Jr|eBvId8tp{^SZ0R|j^JQBlk6Ni|3AdSEWads+zoQv%?i4Am+t77x<!TqOK?3sSDD)`{7&e1lJ~'
        'Uwz{=XZL~`UKw1pR0{WW(kU?bF$WQoEM*v6cTY1Tj5IhMDaPkp=I>^nh*{x=ig^tVkG~Z0b|9)dZyFG!aVUYk9uE)J0x@N{>Sn}jf%4XQTdg9uA=VX!&P30$'
        'Xip}_ucIpdC|(w>wcmD~JU1>@44x(czSZ*Q)|TGCdXgPMT4eIGj9_MAmO8S-muD{`fM6~~w!x6y2zcWM^*BqmZGo6wzWSjU%OkJvCqan;>^*Tgd^ad~49Swk'
        'fjVE3KuLn{^Cm=-S<>boXy&qx3Nc%j{~`nXljCv?R|a;&+mfZk;JKGY?P*jGS6PH}j3l1j9tzl13+#AF&3-`H_#C@FndK5z(Q@<tp{dy=%iQC?B}v4I)cv<8'
        'gQ+=XhR{X!ThY;E8<>OVSKl$WGGZ>OF$p0MvsCA~c|C093`8&qWhkDD`EDNmNJg4(!5P=pWAkOuPNPCil%_Fg?76w%rBW4wVIfIKN<%@rmz(oVJxT$<v+*Tj'
        'o+8P9^)nI$FUw4t)DN)s`EN1g;8l?k5_?NL8cNH7MZ#2IVoJFcKKoN#Rta04-?p<*a`imB>BviJ#gZfJV@UO_6}a;h;V~yGo@q}*Av@xQY?dt$<<u%^b4$yA'
        't#C)FxLafq2HoHX$D(yTk4bZ6NCqc`K^;cV6#=8Mhm1K&wz9pXw9*BJEz58AiN~woQZjD{o;7)&;AByIfZc+q@4z5X3&{q{#uQR=>*8*OZT`(uTeUFIG8H#3'
        '%u4Xh%!1!qsWLpN*W(Vcz=pC8RMZhFZo+QC#Y<YW8u4zVjz2|(Kijf=vx2m+Vq?5zuwHy?l+}CScyTS&p1L8K{RC17Lb(id_cV_<!`1LpTMR3cH{M&fwFKp5'
        '<dq@VVpeKxR9vcfQ!dp)iK!GDPQz35(>a!!do$Yv`$~2kbRLDm>W&cQoJ-wvOUc_Xu-EzHlF~ptk5DG@0~(yXqIB6B@|E)Ig<!~yB$eQuN~EtckflHw*0YpQ'
        'C=CVc;<ajkHS7&uENwilKgFI(TuIF(X5j#)M-r*;ou=$X{`@$kx6v7@0vOah3LHpxH8V`i=Bs&J$JXhV=Qq41o?QKYQsJg)g;()RnL<yUzr>ni@M}S4ISuBp'
        'tCXA*SySC6*v7Zlc#5LjvVxY=2yB3P^i4FxK0RT%`PIJw*UgLbs1Bv&gy}s_D-vV-pvFcz?Yd%v+b8i{q2(&k+h+u-AAU=P5Dxn>Bqd5i9eDKe2f+focE4QH'
        'zC^K!JbyCFNw1FVO}8vBzg)yC1aS|vtHRJDCI+!Hm%*SNc$6i;Wk*!0TV!9UDINtLdCX&m@I2%g>ghLtzIfI(vv;~34B3T=%{O-lA!Cf&rg$rLRoU|V7dpwF'
        'R&Kel9NLZil2;1st*YxMp(uNqW;2e$Zb*lMc8Fy0vV;b2GTwqN8@lrCg(s-FZ<u>6HDhX3?3`2cOzalaoxFj18oQb&IFQ++3!!)mt|C6o^#$GX{I>NwT>;tE'
        'i@~UQiN^?@*W)y@BtU<L>keekG#IiMZ?PL=l9XcJ_;WE&QOR``|IN?71*mzk1U2URej5C?5Fip@yCRw!Y(LG9SF4}XD3YjbOFXXXwCjjDg{Hn%k)G<kSv(^f'
        '%=g#5T=!5sPhPU7WR9!>>)rN3>@VfI4BA0R^P6cIU>W+ls}#Q!<R>NI;HNYgvZts?A{HSG3DoWN(_LFZ$-Vn!hW}Q?D*;(gWNtYz^vg=oc2E23)A9r*@msQn'
        'l|(Ih^S9G%Jz?6G=Qq2ufLuM(?z<}{-mN|>^&fQQ%zlO(PID3+>XMR;{2mp|j}*38p6~UA8=8(;p|Su`7!?WL0Y0f%tnZtfn%`$hMg6|94W{NvN@O<Q#LqeD'
        '_Llid)xd~+<J=@^X!gV{*O~66L%{J+3S}W4jOisYytrTp(xYvwfvt4^wAo!T%?ziV$oe8RzYZ4Mih2d#R?UfP#rCY(OP8?~&9wQc_OOlv&cq{cbZBgW1Ls(G'
        ';k<4LgUBKYl#Y2QH8;}2tQ@?Sm2A&9uV&4+EWgR8V{8Rnmywrp&E&1I{7hjT*GuqzqwtlzDK5)UxXvkvckpU__p-gIw8{}U=(uL#A~7Kfqq-sY7AsNVGG#B?'
        'PiZg}_db{!1a78ei`zTqD_u@=o@esXZ(gHYTNOFxnC?CF5@m;Xjy4q2OUUZyu!9!3n!LS%+TU5{3D6ENnAq#EAOz!{c9=z)N<!HWLZ=u9gZAuAZ(+{8Nyx?*'
        '@MT+z#|~qT&`iAEUkTikbTvab9;0|~olJuzV~Rx+EJ018a@u<AZK2q*{Kf;jttZVMN8W>s2~k??D-t9mzLk*~?prB57_Mtb;+NtPrfH6}O|!42<~q_u-dzVF'
        'FD0#qX>goU(_P0rde?!x_B^8GfuazQi8XJVDXmi3(^>8<5o64VzPaykbD>BG)4cGXw>!3>Sk98Xy-!3~iQpk^OM9+T49t<;yOu!3RlQy}_dvU)s3idZO*Qgh'
        '&@M#^NmD^OY<x22DJ~?gQ1OraYG)1sE*$xR!jgK_+*@U;nKxlD9t_zh4FNn*bZfNvJE%`l*^_k3^bJeGJq5PY3gDhbQHt}DJ*|~{+9L{O6$D6rOa?*SP~h%m'
        'V^W9;Y)^?d|4cirqlG>B*|JC_aW)Gn_k`y~yk?kWFa1X{oD-)ZXDB%NB^$a0$Kd$M=VLgn#PnE#WMQasNj+X%QD{1wr4qf2?qEDOFJ4n%Uf6r>Y;U4=#Nz3|'
        'J&z_^RIJ{$TyhV%XK$rPFr*<-9t_*PpadH*C*-oN3$|K~0oNS{xRYCKZ*Nf7^5}kEWN(2G+R2b>RCDj~mXp_qO3J*gF|b-;ur1GTb{a0M0PHr(#3YEtvZPqw'
        'M3rbIP=ftTIixh$`IuBv$sxvs^)Sb6Po>>eGBP%T3mmf-mdJtna_x`?Wy@q5hg9<Hu|+flX~8@3Zhmkc){>E7EF?2rxTLY<l52X-qY%6>SWFJ9!UJ{7v(e--'
        'tXD%Q?doK=v=khzfb0}TewjQ;%6|E*uI7@n<p?hsF1_aAPCgoN#;f^CDTvi%<B@$m=bNGBgh*F2bSJ=C=N>JWpkBm7MQNyGaL{tj;?_L*c{sA|rNq^;F<YMB'
        '?ERIz60&QFF>6c+(t`A4+Ks4aQ=dQOR_CQ_g?1_Kbfn0|i<xaYwCA;Kqe9EQdvy$!QZh^0qvZ(5z49xpIt^9J7g`>n+c}9he&G_g6}wkT#(?F;+Z6eIb8j-*'
        '1MEO^AgVVz$;>nq%Sk0<IFk`#SIYM0ac{-$rMONbfO*UwsDYY2mzBhF@oS%cHCagq%d(pZ!TumX*JyF`yX8HF`?gwOUJ@d-$kDi`la_0FBJ!(%P<2FUc{nwX'
        '-t^YbTc=33pswrcq4}2So4jpaRzi2@w^#kj0M4Gv$6it*i$r2S=S+j0kMWDJ$*Y)o2i#kbkSQx~n=e&#8u?`qQ7h#2GfQ33S+f`KAa8m+nAgtCQ38vA;kV(0'
        '^Aj0fR^oSrcgEnipIf)s!*BQJ1Ne<VuH-Zr$0Zd<b>)nhar0ST)^VmCu$~b8L~nI!-f*V})+6QOyI2$?$21(Q7gBStBPHGZf{(PGTZvHfTrw92N{`ff{5LKo'
        'ssZ`~%sI!w)I62wg{nLoNH<!^Cx7|)^rv9<-SP1W9{SDaQpdYh?DZ3m_6|=ci&(7mboY_-H}iAO5w*_W&P~6VG+k->c-1TT^V2{3+uIe5?cD5(M@QE*dn<^W'
        'o1U)Y<@;&BSTl5`>G`UyV&|r3y$->rzUfnV=IQAf-hT0D%u3Viv+(}eB|klb<VU*>$?qlpVx#soNq#Tth+T)^_ZpnV^EvC1JYA!`vu9EJXBYhZ4AX184&wLn'
        'zQ}c0`(ECcYvH}F@$J(yxLWC2AisBdio+VbYf-%3w~zTcB)@n1#RHG)^0j*Pe(`YYx~A_ZzFr6MdqJ14!{YUtd!j)DJd;6LZ`Xo4{RS^z2k~`K$?JdnSOztC'
        'avk1Auij}Gl=Z~d!TMfv+sf-*yScYKXl_GnNXVCR9klO#dCJ!@y{s{<m7c-cKZlfJ9@gSKlfly=6ROVxb)F@iY}dm3Ud&I|BKiH8%Y&w~pM#hGEY6O}peap~'
        'VTo_U?&E~(Ab!8IWrGsGTuXf0J3S8zy4Pdxb&aS;&yrlwLA{;lklA?_Z^z1@n|N%468|~a`)5g~$7|WU?{zmKUkC5|O^)95l<Kp*{q<xOX^r{pXGra2x(?Rs'
        '8eP3-lDsnLK9Yt(?QM*M=2j#QYHy<qdTfNRC9$O|>V4}7-^u>?aPRowsP`1#!{ehD_g*}>I1NaP=P38?-5c+pj_>-<KfZ9JaD4aC{&dNo`RwBB+~0e(`E)r='
        't}yfE$2&XonzyqP7yh-->}O|Z;ZF9>jxGMw79U=yt%-ly!ao<b&3C*4Z|mQSQ_;eaLi}47hoji~J}%Bq3r95Y@7(&mwSHeh>)-M6pZ$EB|H+-ua3OLiNsP1i'
        '2?z`K6!1)(oJ%Ds(eOVjMHUN);~C+}K&7Nih42h7)~CcXTAF9FMQ=1f-c&bedol~thx{5Q$LyV@LXy@)li5nn-p?X2VH{~O?~dtYq#}Wti<TI2&ZYH`O&$t?'
        'y>K$#FM4tO#fOSaD3H7+M38LR{3g-jLy(TiP#Hs+DvNirC2Bu4B?1>Jcq*Him)>eUB{Ut&A`z!pESGF8DnP!Pr;Pma6DZ)9ic)N^D^A8L(fg_si0ZdtIk%sh'
        'P%DzKnzFxVvC!f&By>vC2-bk8{;nL`@0cg+iUMi!^0eOjF>{OZkml)ADJK`Z;LRU8GnR=wBo3gGM1NFsn-FC}dh>Tn>bJrCPC&kVsE$<?O-N1q6EE*0ki0f6'
        'C)0qfSuu<FbjnoK1cd}JQNV&zj+Uybpx$p5FJ%&<<hmxXmwF|o<P}0Km8vHAO^E;!foWh}3)N<t5D8k~1x=vFl-ui`X#(_sVhEsM!QXRL6Vy-XM+Tw&B4tM|'
        'r<#x;*-e8;paL&;lbP29E8b>VyctBRi`SecxTZi-ig@v=5>l$Gf+S~5R*NNpV!5sgq5uqtaDuEr47sif0#P$|r70n1N<FGT5&U7(K!BiRbyaW;_6if^wZMu|'
        'k1ANq5)%~A`(%gMqY47rTgID`mlfl>F2uqiXmoaJOfshmYcbF*G;CYSMX8mR0bgWOT%=)IB$h1>RTf{LLd#@w``;~--LhlUnvHVnMOyX)x^iWcOFC0DNEld?'
        'v$wu!i^SBJz;?j|c(*+-P|%j=GBtxCWKEI1_Iqe4qf7>ZB@)9Qj42@&Ezy#REXR~x3%vrhH-Ku*7N?>dyix)SW;Dmj#fQ?=*qGby$O4@Wp{<8DS+~Um^#kAn'
        '-9lTA%haKOUKOW;LV2nEa$xrqwMml~<iWxLfNdq@DYU_UCm@C26lUr^HN_*SVABCHXCPqdfWu^6(7x<V%e|v4V5`l&DH)PNncZIirU2mE?8{S}1dGk@kO7b|'
        'WcwX+nR*`q)*YZ0O9sw&z=39tjN?ZMu<)4nN)~V`nC|F#mlz`V13CtIDwqkZXN70wa@_GbCQF8&7uEgBrZjxfs${}9fVqhw!nSA0b;;Dmdjr6N0`Sl{RYg<a'
        'B)Nm?FAsFLs%XX(;Mah+k(w42RnZh9h3$eE1Qm+yRh5~IhcZBe;WL3+A?CVtdS&knLl%;HeW_HJPOl8=HPs^=U%W#1v8i}^gElWD3AYQpE`8!zyaWOi$6Kfc'
        't&3;IYr==~G6d1@)78aO61)!3-#a@{7OsmY*yFB;2M{og9Z{c(XM&TLyx;+>KBOb9+bk_LG_CNeWtGb!16pWE)HW=wSWMghZpVJ|gjkT4$ATqX+3-v?7tR}8'
        'X?Pm22T@8@-=IKV3J0-J39u?HO`171?nfauBaiu{?bO&Tgc0?!@g{;mEViV&q=~uk@^#*yTi`aw(0(XSZAx%KwKC~o*p@?@f;=1`#Ilf6C{gLCB+q;(7z1YS'
        'b_mza+LEu+AXL0_UPK@u61v7mCvRv%IRM3Asj!HSZx<&nGaP1VZj5?u?M}orbvY4zLMea%(ZjFYV^xX=OYngM!GX=HJuW8*mEmrBgJ$Z+doyRUsf$s(fwSMH'
        'mMa;Isi%qPCIgIIq1_@>1xm!d9n3{u__(weJzcXlE;Q_kS4nOo%~YVgT1tV1^Z$lUgf<l@MdXY~z%96!iO6+{!erpRfZXKeI3)Lo6xbq7wF#$CCyt$p6abLG'
        'WLQJUU1}S<nMkFkLk?7sycSglOs67+0H#2Ip?cm&r&wL2pu7(A_ydr-ShH$QrgHXBLJhtc)Fz}JQviWduZ_}_HY}+wQ-A_NoDNsUtJ!xG5>ugq%@=ZCliWdo'
        'O0OH{7YWpY;uhw#I78g}x3qv+(i4C^El={bLe)-^&#s=do2FOTZD{rz=;}GLMPAH+E;h*{KplIG(Ds`q+Jb-?Zk6j4d6J>U)iTQ-WC)4-Ul4BTNG?wi44#^|'
        'gLf?Cj^2T|Q?H(lVTdxMH)iWRHMI)XlvRbCrCg{7qY)}oQ@hQfT&$x|)1jcg9%K|~mKRH{=LI5&86%V~dS<SZ7f4fT!5#7@SD*pZN%~S`SP#@hBZtKb>rK2r'
        'OR2)jlG{G7WTWXy;5$Wm|8aCv?nUm}j@}HK+?+!~uw+%%SQUZ@GI~TK?g?54F?FihaPoXGfGdXT<SnOC0Gk<sO2vz@m=|=Yiva?a5PVSpMIcKz_mieDoxKo<'
        'r&BX^a(`1fa6<^E(qkx(-mESM@W8=7&kT8R+LI~uuz=t>XP8-!B<f<o(F^%|Bq^SDEp;*Q<R&N;+$WCQvFKAlfH#l$KudvWdAerpesK$f775Yv30sDx1*a`Y'
        'X*vEa(^blH?BzDrw!YVP_NIl!EiQC7P`I7FY5kk8jK#CeNdm?O@BQFTSI78I)zEiEV&mQbl-r*7G|YD`wBlhbx19)`LJJHu;(UU40~bQ->YTlRB%B}E;;3!6'
        'dn&^IfSIT1fgGLvlRS010d>$mM$~|~vke|)x&`6EAAAW<hs1WQbEnMmJ;tsIz<j`_lsa}~4-vhCAS@Oo>4d?vh{3Z8@I;Dvq0CM?c;@>QZ*5JUt&(=`4o}T8'
        'E9^CX5qi7-)0r`bsbxzcdBl*s9B?}%g6K`1VT9n>chj6n+LI23sZ#i{o*2h7)Y%!C2JzXq4hsGUBeGbXcrK(az9_tB2x7781(w-X851lGqya83>(vrN(;N(W'
        '|9H<%#865H`lkj0&`C|6MiWG)oi(2dIdfuAvlLeaqc$u~<s4ST>+~YF@@|N+F6WFW6h;=9k9W6DoHGM!-;jh$4UYtWv{P(TNryE@0K&e{0I!0jD(NmN3L;9g'
        'm)7=5rjia6Foc(ITN0=)J%X-Yz?<FpAzV?Z3%Z+Q3-BbwV?L_Oxo;A}zYp;CKm?__oU?c4gdHkaoWEvW&VAzmUxPz{Gd8Wuxdcy(!Scbe3Yt1rc@{84H+rC@'
        '<0C@ERF`zPc+ftGu(zYhBy~yG#<^54td<?JVqMe~PM7aGfzMD`=IhNdwJg{oD_Ts}<r^Pi={`uyG*bJlLR!8NqOyD=q@`|M)7mnf?e(;B{#0zmd=>CLyGshi'
        '^N_iv-qRo_dq?EtKCnqg-==Ar0u_Q#IG*GVPUtjC16NuA5$>xgOC6WoMT7U~X9c8fQ>K|{AY_DI6owB8Q`UMYO)UzX-U!DJK?lrETeoM)9@uYKdIUMJ*4j=!'
        'T%2)$-a{=yaU0yRCnQtA0o<C`Mg&2vlVGNqi)>yB-_Lpg>N`p{%~q$>YyiVYp$6>Rh%=4zfRhfYzz75msh+Eb7wsFruwnsIcH*fRXIm+VBmkHxa_VlSOkpW|'
        'c7=lPTWFS!Q=X?OByX5em<+T{oh=8lSu)O>1BhWfZ{*XKDw{fEZcUpVV!WVr;?J3XRJ3?HQk+j%-zsS~)8Liw{E!MfAFe4vWZ#vFo{VKbc2QLX_bHm)#Na+='
        'I~6(Q9KtDrLlI!lJ%7|=p#9i_dKXxPaY5?)h434Fdq+Iu41sSS<(cY&ClI}@t)Dx9=15f+;LO7Gdc2IsOIwAfY-5iWHN@DIc<!VPXcl?~hC*3XAF(6lQ(eG3'
        'kWTR&aDc){&%UC&XC4khw_t0ft_!J2E<{hS5tJ+TY~1+vWAL<rpJV8xoTtjblwAtojzv!}^!TFeRphZKKevV8SnJ9F4#NE?a2ucy);*=8vvs-24TL{2AlH=v'
        '4D$0su+P4y+3`clET0OByI<tHW?28a4Rl&|G$Agx!EtG@+qS_io7aNHRczoy4$aeefHn)hS+1q`tN<KlhOPzg@7L1C35Vdod(TPV{0S+yPp3^)wy2lXhGR|$'
        'WnxDe<17yk2N&9CO)^ERes}SfbAi1EGu+a)3!f*lWd@*u-{-o4xUQ3hpRU~J!ioV&Fu&SKyG_UP17JX8c6lvrB3#0;c-{$kjkpTF;+5cdy2D_;|C+7I?!?ZC'
        '3Yr}igTeqlXi}3nS9uZ}uNM%?zAvEly=`^SQ{RzNccxRFDcR@oZd9oWLaRK<&2h+31XTCKO;w&WaFE1Pf!^oH>O6rkg5I7bgF1)qHuE$l^t~MT3EA6aaR)`G'
        'Jb{M;ql8!jB!DTf8Y;BTIluVm?n~oIdDU=PvGvaVqm$EF;Z>RcqT%OdN!H6RPLKBvPwtJ6FTNXfznWH{ovX5X`Q2QZR-(~`VY;)wcl_ef;qJrZgZ=Sb*;Ty9'
        'Xa7GsKUGo'
    ),
    'instances/I005/005_large_2.json': (
        'c-rlKTaP5ib>{m5`yUDe7?1!e9p@4^1N&gei(O+cUP#&}L)+--t|80p=^pik5|<`G%9KsY@{+bJ*`{a<GQ5_owJ904Y>K-0VSmc9dxlT`3;Ug{s_v@H$eQVz'
        'sZLdOksvv&%8H0Qm+xF6;+$9h?Y|ie?mRd?x_dCZzq3C)**hLRI2|1w-uacmEB4*Yx2G>Z7~<nQAARswAOGn;UA+IJkKcX!;=K<q{`sHJ-+A-m8~=FmjUPVx'
        '?i=TC{?XtQpZns`r%q0HpC1lBdwR6@!tTlGXm9Xee*HiHw@==At}*K2?)`ey^Pm3s;<fLd|JA$aKYjbr>wo;{U*386vp;<JllLCI|MN%hf9K;rdH>_T{L{-H'
        'A7PF6NB?uzR=RU^_qT?7r=yqZVJ_Z#?fi#tpMUL}7q9)~;=ONQy!Wk(H{ZE<?{EM0r(Zk&+E*@qAAflF6ZFZ!!@vF8k3M*9{2ut|{M#Qs{LX8b>*AX~JO9at'
        '_J_&O-hA}cFF*Y9kI&!#@yEaS_QhAf@#sfy{OeEOI{%}uo&WT^;}7Sb|JEmXJo<-Un~whGIjHn!Klte9fBxu4-^7n?zIWc3eE7ldKYaHMyzQf(e|<c}|9kEA'
        'i}${N@ssa7`lo;R_`TOI{{G8&;No}w=HbuYoj&m8^Y^|7N`3Uf_dojJ?=HUicjKWj(f;V<_^jsN;AC%jxO+T0I>CgP<ox}=c=*45I40@G-~KL0jbSe7xj)<+'
        'ofs`&!cTU=mlM$PH^*P%>z8+Se`SF8-M#qJADqAQ*W(w)bna6Gy3UjGt?8in-Pz9QR|aGHjqnn)G`#rXKc4^iA27yPa25`8?|+=^yt4b;i?3o4^_!m93w`5v'
        '&%gfqi$)17?4u99YE=5s>zKfJ_Ah_&@F#ya8T5(~vx9ySgT7c8(1w{O|6_(6kNEj1DPJ7EyfY=|JQZ!JU;q9`AASo9t_L)pfBf3JAHV+fnnzz9Q)W!vF|B6S'
        'YrlTyjWIDN4?<Ud_=oKW-+5zJDkcK<kKcXx*55q(=N~-$<G;W7=8rGF^XB|7E}uRB%IlBb|6n}y`1L`JM}PT$#sq1;?ET%*;m#gj^z;~iI-P&tF*nZNfAiw?'
        'KYIA#Utj$Bw;}i!KX@BrJAREZ$Iid<zdvRF`MnSS-A6zF*2ACt*)Nahon7Em)vkuA$NuPpKX~*{UwQN|zt=&tS=GJ#DJYI#T&(~&F+bRZx-Gh55pRQj--GU4'
        '4tD<b_b=XiYdpP4_)ouk@zx*UvGFA1f#;ZLWWM}0raXV=YYlFF{5#(}fAe=S(l1Yz|Mm|a{m#$q(R%io(LVmmHy*zKCs#DVo779ce3S75kgSjY?42g-?u~{A'
        '`#bk{A3PWxK7WPw_-1tY;Oul~fA@5E=fr?@EXSAM<B7xJ=@*ZVU)*`HdkpkG9Uj{QcgEmy@%vxDc<T?(-~KYR`f9EC(caO?Y2z1TJS#lAKfJ$txZiksqA;~^'
        'lzwxGeLI)fH#S#S<UN1?-H(3!*4)qTAMFnhn(O-Bch3I;s_?z@zkh8q)ASdwUXlOmH#?_CJ2gF<g!=9O`rCs~Omy}eKm4SP-KJf2cm^|wWt_|{?6-dvzcqnc'
        '{KMVjy~gkU6Mpv_zjpqE%PCvbv>)Cb9`798gYw=71xBZ%=Io!f*=wRrhdCG?exgL=PtN`D?%DqH!&7^{N!jXGOH>@o+3E4w-s#!#uqA0mmf!q**ZYsZ#ZN~2'
        '&kf8!d2X<``(Sr(bo%m+$=j=QOEXe+jy3)gL)|+*x{tw*u7-MUaQAEkWw8<Q&GGKx$%CWg)4~j6N>3(fll}5*OmlQRdVX~H+yHNIIy$U9ndb&yINLou#f<Z#'
        'UQ&88Zh;4vL@>8%_wMMRUN)XIW4^yLez}<sCX{=%#F0yX%7o*=(cuul-YMaRiZlMtLgH3eWSo1yS);aan8~WEIUdgsHRDJvUduci2mkj^22Hd!6E^P&jJ>d;'
        'Y(D@a4zQvJP^+`U(RjeiUt`!yLXZDY|7T3}GMv70>6*>@<aa*%^5N+VLvyDOc8}p-!|D!?v6|h3!M)?*==m2;2b1A0ox3Y#KNuapXk)W;m!4m(en)4=d&9Zm'
        'cMlF;9y~uh93JnU4)+H}`N7`N(eb{?>J?Uu6?D#gTunFqPTiGo*=KbmG3P7bi{GgAVUGI0cBL9~pMTC+ck;sM!F`D4;B$C?JasVl$fsenjt)lq^^XUi9vYP{'
        'S@8L*<;=cP8+mqUevyNLmx`Rm=Vm|q6x(Nd_0i{_YmURMai|Kdaimfbzi1q3jl)%@oaV=&iV}xK<7nZ%g7aa199JcZvS=J%SWk$p*NRCNE+>@8!%>^dQBMoW'
        '6HCi+UYq1m9~Q1B708nkH<#nHE~HK_yp|A$=5n&*MZ=IQEGGt$xp7>@F2sf7P+>i}DTS_bo@wDYZE4mjs&ezag5<PtASt|<WZ~wEkz2eVE$}@$mzruCa?A?{'
        '@`X3k6mnCby)NcFg~C8CON;d`$HhD=i8REw#d{8mNnH|YuYsFyCQcR$V=gSnCvC1L>q3@sTc%x=xs5>LA2U!1qFH@QS(Rv^&U0I;J#f82X;3IIEfgXyfpie>'
        'o4ijP7xIitVx5Cf^VOKsLRe&9Aa-&Mrs35nEml}AiFJu-ZZU;ofz%8JwbU$y#bz}X))OR#=0Mpm9w(Rd-Z#fF>eE7L6jyjN*D@V2(3%#inNWfEDNsuqIm<$p'
        'NeQg8XKB6~b6)IvNQr5bTE;%b$Gloetb?c28VCk$;XuA%&r+1sz#?(FctN4Cp!RZNUW|-Vf@+CvFD5x%%(7H89!<9jFSghll9K=7lC;cpjtgH*U5R1TFw+nr'
        'muLA^h%7Ii|DD~FlhN~s=D#=G?nxNXm~iTiKiB?{OCL(<LoI#iOCN^Phq3fwy3;|q+1RD{GPyJyT)on##TTdIn^W=Csrc?xe0lgT9q-f;ca?cnBp2L}(x*jQ'
        'aFG^V7J?!zxJU~w(t?Y$;G!gO@!hyn7K*`Wk!oC|gcK<uMM_9nABvQaA|<3q2`N%Sij<Hdm!<e_0GASGOp+wiEW<Q$ag}8_7@eHXrZn#Shs#{W-Q5%X8<eh-'
        '77vb(zBIZ&I(@mC$(-A-cJ5Eo6SG-}&m8UU&m|H*vpbs4EPQsjTS_F@q&ug_yDtq7c1}n4hdVDEogFuG3iasY4BqMP;oflP#ruO_9t78(vGq`LtyQ$1feaTw'
        '_X|7scSgTeUWs?EFf}(m9#2LNe|0hFav}G3Pmf1mvbBAB_h9erpytTg$>{L;!G8pCj`64A;NH>keSB5jnMs1Rw+E&fu)SIJ*%?1)38n|e?=il@_DolDJUkg4'
        'jE1(BUCUyQQ`@tm^Wb=hd4~Ik!;>b1hF>@vquY)>baXPZ@f-Uimzx>mMA{swY>0dJhI@7X`_~Wmj)xG7lYxobWj1+m_htO<muAHN)wyKv>F&LIJN16rf{Dp5'
        'nD{fp{j)txdpz7b0?A(<m_XXJGCyrWSf)Q|(B*h|d~|lYU_FbL^Y0Jq9p%C90T^p0@g->G?&%9%6fnKqIr-w~bnk@)Go}SIezyKGraV0w?7jq{wgn7q+~Vsu'
        'WclO_Jb+~zXVI?&?)2#J&@^pMm>}_G)p8XTRLim}ZPmi3TwunhcMf+RyfEq--${7_E>1wj3HBCF;L8(GaRTRyGwd#$Azf<*?qb<q3*%<kaP<~5Gh9u4HNG@P'
        '{oJQ_Y)pRzE@wM0j)i^pqX)-^_b=8ES-BZVEA3)VLG9>x-!QE9c5D0f89aJ)|KR1p$?yPT4AiuZsKMAD9?WeIPJTSIbF^rL8Ber0%yiFbEZ_A=|NU@e5RIV>'
        '*N;bc&uY6mJpJNuc!;+gU?#H%g)N5J{X|pJOIq%{cxe*H;l`9m<!#$nS|iVXn=W;A^5M?azSn5(9j@MBW)}gj$MOB$gUcazMu+=DGg@xOo=sP^_X79_avqQD'
        '6w|yZ*{vaGxPRq_G?*~(pCb25gQI)34LBJ9M=nq1%=jah8(PN(-P66E#cc2xcfyBXni*>UY-|-Tsr@)^ay^Ppz1P`|slwj)E0-rf;8mU3k+Fl_moMiczNFww'
        '^T0UON18$HsXEH+XJc(N7o?$$_d0dl&spJ1FUHM(JRZ1ywl(&zUVby@k=%c9Ff{JgbeI*&rsvp-Pg}8RD=uxtq^)?g6^pjw&}j_X_#ihwm<=o2A!R$9Y=@HV'
        'FtQy&UWSj&Pg*Oc){?2UW^S#S+w^U%nOke-)|$DsW^S#STWjXlnz^-RX{}jWYnHZ9wAL)GHA`#F(ps~$)-0_xOKZ)S0odiqp!!6~jBw9d?xSgXrjU`jvp<*f'
        'xE#Le+to1HjI*Wz1ilQR3NcF%^+L?^K7zTj1|t;_33Ft%9Hb+iJ8Cq6({_aO((r}R-obEZ<_VgA;@;>>!^s(iam+LK^U3kZtMB2JP<HAm=8$AAg<S|->IGG<'
        '`=R0e(aFh}ey*BLKi`@AW^S63qrDM~+4ST=!Ld39wRfhkKKxSch98XI-X3lHZ3|f5U}%Zwv}O5iWBGil?TL8KTybUrM?>_9slakqNhB{RMIsIYYWrSzE|sVx'
        '%}E_e6!II-@&-Sj5wdStzTPa4*XFpmDk+Qe>Vp%V+X%g4xhHiXHh?_<-D58d*DA2tpG07}XXcG(cw7alZyCPM48K0VHQ6BmiW-Ol`y7h=P7c0ZU=`2N<=l_w'
        '7AqEbkAX6lE2*)HO=S2g5Pi$=wPrY9KRAn_iU7&18jOmWioqEp8p?^49K5CAxu4*SU|J$4rI3S9n!@J0ZL|VZ-?DtoSw4Tr<;j4ZDi<kv&!D3h)grKmq+VQR'
        '3iuaG?uF-}!t^mFhJYq<w;?#wRUrG8<?GGz`Ga#$nrY2JH71{;1WH|*RuJ2;pP0kk^`e_iw8H*GiYbv(PMaT~HTe0AfPKsI^=3I;KS-lgQD#-o9*o!6k!f|p'
        ';5obOVkYW`=Ul;gOCcD`BeC0j_l@EzfPKsIHD~!!fw}FZq?ko0&0j2?jnWKL6%HP}xcNPon+(!a)RD!MImU(!+Dw+yDu8{<^7Ur<{N;)#+cdQVN7ewa1j~aj'
        '`fqko7T-lY1D=!X$$=9{XUq&EL*RM71w3ys^cf-hmgj5E^KgA+rz*lbbCgr|L2?<{DSPj{1Ni$aIZIz*TJ+h&)yxSP?{C4zN>~N5Z&|+HEa&T=fXcq|fsK@2'
        'JSE3Pmix?zivs?`aNt}|EZ0gzl?1M);}{#u*vOQtTLG|dS-$2hmnD)h6so|i6p~1E?8{8giZ4Uf$ebkhwSgKd1-}Cp2|ME@-U0_MuL9e*Oka1VUtiJ1S0OP#'
        '(?`H}^uBx?3jR_AnPcDtAF3xG&LduA@y-IukV!Tl-1921earIoW;tI!P$SMDWK51C{#Gvqj&nuc=KxGaz-CvJ`Z?81xl$*=%un=KZN3FAoL>R3Z&|+PEa&U9'
        '+~xYLld6K6UXm~RZ;6uwoz(?mAGD`PEmZ0`BnrWM5*Kg5smGNd`<CbH&2zbaLMCa&A%mlYKr988BFojOrsN!=G>x%wM&ZU-&Q$=mXLjs-;Cu@lI0-9&_ASfT'
        'oaM5_u}7_(ie^zFCeP(N3@${;aN|Pqwwv0|7AkCz3-BNv5kgD81-Teq1+Z^9zSbPSzW1h;k5RK1m6&qo@?~Q<N(_dl?1EiWl76BzyGIf1Mx-N%o~B!Hw%M-&'
        '*0(%gcb+eCPbpSnyOKF+UHDXrJcl?q77-URLZnDN-8m*l>~e+xS`oWjaOap-f$Uq3uQkW%`oL}tX;?kHGl`T$$}CR^jA9^$&lDu3e!RC-IZU5Co`W&k{Huth'
        't3dTF!`GSN^Q|17a8E_6#FSiAkNAsIaZkn7wL{d$`bd=YbUq?g(Tax<nPkrQHrr5^r&WOZmgVcsa$aWVG*p3zqp?)8WMAGoh1Znez)5xqWDkAuJi~R&RG0Hq'
        'cN?}&^J<`d%k(v8`Vv7}s7USLL&!nB^W{`b3}AMYm^dm$FFlnH$xJZ?t?LW;TX5Ww{3^hG%knj6`Sqb)Qbj?S#p?f1cHB`VNP_bS<g#cA-f2(g9V1(PAcfpP'
        '{QTzUVmPe=*|$7jbDs0{&q#z+1%PF;6OGZiSl&G)Rdu9RR}&=f>-K^*n9hMXWeY3G#m(nAuL9e*JYRR7FI5{#tq8v-mMHA9c2o*V?7UB2?Bb&4zA6PpN#1ct'
        '-seQO0Ndj#uzkz(HRri3)nCQxWrC986I`UwQ9~pG`;$wOh1kWuYKSO>sCJvm*0TA~F0u+}-?DtYSuRT;yGZ5g9Sh61;J=}mcx4K<eQIS!ob+|FIak?JjNSzo'
        'qA`B+dCsdq_ASrXoac0XJ@;BUJ7i>8jzB^kwYsx&@Y^!nyx^EJ^>kW-99Ec_h?R1@1v{y{3T)r<eBF7zMDtU)XBqCBI5=m<)bbq$7rgVyjueN!8gJwZE2vus'
        'NRBy$Tj0UDRUrG8<7>@v4omoNb}>M##ifrx_sHeL5;3`;o-&(Mq~07jSQVe_)>Htx`&)47IIIHLw@hDqrl)1<_-X_r6^xglspGtaKq7K7dP`PP?yZh5<rLY<'
        'h$v#UTLABA74W`g`nofHi9<4>iqQv4sFIcIj^*<b#F_0lbjXTe$@g?#!c%~|nL}cDlbe6|F|7jGw+vrrhA-6}v95k?1$+_turKpFTNyAb;0p&YMc>oGM;5CB'
        '7Nb+FB!$h-x#|iaearFn<~S`;KqOl-)%GQ$kD?v*_yd>;JP&Neex<k5P;e|=V1xGHC~tncHLL*Dw+vrvhSM@dy6xZrC*|a_4=Lty!N2U7)G1u1KpM2KBHfNC'
        'bAW|WIB;|e8s)iF;QE&7YtQuSpOOGo*uf)WjVT0|bGf{LgqS@{fY{x{5PB*h0zQ+K;iqxpX!BVvs{r>c%h#LbvczfjU<V*LTPYwrVnpQ%1Hn4Y1|biQ16}*!'
        'Icr7Y74}7Z#>2NE*&0^??OUd=J=3qxbM=*I6v}q1IA<yIToIxHRmG`K!rV{YKZY-9C%0mba62`-TTn4*CE&j0`FiKz$~TWcJKXKuR&i9ZuMa^)P2@`qC$5~g'
        '%Zkh)BT(wh$Qa8W$8z=ycrK4W5G8hhK^ZQmLQo&ea=Hf3xs&JfJp_wPpFi)ti0jX|yl1*L%OzDF9y$DR#JgHP|0b1JhO2C)T$O^xzF1DsI3JxPRy$PB;y0e>'
        'Y036F3wRFN+0KasavUWWs|Asj8i^r8vB+iL+1+~eEU)VpA*@VxKN7Y`H=gBr+30)`&&gL5p}tHZI$u2hW*rnQ)t;?xveiZJlj-m&*ldhP^bl$D_54ZFaCBX+'
        'bF@BMOdcBSxlx^C%5|!&4wqe4l0>8w`r>-3BsmZBl4A172i|<9(~{e2i+CPl#leYPK+UmO^O0=l+`-uA6n$zOdcRqYJM%WP^>)g13!t4>awU;HT;ZGu4ELa7'
        '$6*Nt{)=Pt>#Zyo^>pMBE<421-1ZoQY;PVfs41~KI#_VoJX?`B80iRin9FTY8DE;khYN?uJav_V<Hz${o@P_6f@R70TU<tDp6FTfT)Va0KbGn9e#Ntc^{|Q)'
        'QFTj9yW|J1at>uBH&LKW9;O_8cd4iC6@(b@F(oNjt{S(89+%lT-*S92x6K#8x`ql+EfgKYWp~<v>pljuBgLFTPRaFz>rw?XK3)P#0Pl6<asBZ*S6yn~Jc|`c'
        'mEc@<v7-}%!cn*Wrw(sN%sr_&JV$mUPVukcHvb%)x|MWW*|L1C8|-v-PFsZRvGRnd94z%N+P-)h*|Vewu9J#2M(zvPlXHo&NMVQI!ONy2yR4?i4k6lQVW@Co'
        'm#BOdF$F}!DZ*`v(6FBBb;l~go3KlhSTG#Pv_<ye&h_`qy`6jE<Wjaa!qU+nF~wx(T&b?g#I7%nTV-h`Q4LP>Ex4H$m-gNk;d-hh0I9t-zP0VL@<k=5*7KH?'
        'Vnl@Gd&70>)dy!?qj>za@wom3#~zuMDGkK}ltc)oYzN^wDnm(1UV;B&2jTiE3?;Uomt3wD{T7sMrj;CL-*SANi-)9Z!#Z3yCoto%)QEaGcHBRenBcy#9h!2Y'
        'J>_8(6l0BK<^|CtZ#t;2q;81!l~wKKm_uEYqpaWzQ!g=R2^pfHJ!!aD&0h01gmZGY;EK}YF?|V!2L#&;zszxD+XXLk95i+=dOW9y*|{f<Yf5$~)2qWDWb-*5'
        'mOTvf7);Mz#B(Cbt`YHEVY+6m`_mDK9y#}g>Er|3DJ;#N<Fl>M{fh|dOe?ry?o(AKR)UpyvS7Qc<B$i~PIb18(IoZF>39-{b(;ARJe;-%*p~{;wjAHcqP>e?'
        '-B;kG!1?t=B7r+f#aNXX=PAL|N5_4^y2Adj&(;RUg}m|k7q^P?UxDDd1-nA*qGU<s${~(Ja0rC0?G6j|RJ4}`U<4hvGg$5xw84CW0)I=~E#Go{tuLI$>w|i%'
        'oW)(y*>#`9<zfPnfY+e5ASO><Vqc(cTlB&C-~$9SY<yNduHw3B;0pRe1a{kfK8YPVE}FzstgU&Jo^)IYYY5)%qJ`k&wj9)QcAP7QU#51%#d_0o7t15!U<ibB'
        '2+U(&xGq{Bfl2rmB68VU^6o>ei-8@AV|mMDsaDYrU{@akvz3v-!@YUyK3X5<q^9RNrHxO*JVBM1>ub5MyyFbWggqChWgX9U%g-}K>l-h=Cmm1hRdTRSxA_*-'
        '-G74J@h!h^*P-?6Z<PjvYb)|&6$G-&<@`(ZDW!-IE@tbZqkSQI^7Y=hi<;syw&Lr#SGr6z9x6oQL7=x_D0wMYZnb`B*2_4<W6FIsP0Exbd<ldNfo_4*_5_al'
        '5}V^-xYU<M>lQjW#tw!DRp;s!I>K4|;<$%n>1<Ee#e55jaX-QNmnHmkEApnA;G%<>iOaj=F;F66tHlB^4ZXSP$u1QmHq1es4;$~MOIWh@(?T7Om0JEZCMdX_'
        'V=L=8;_w)tSBT4kM(wK{H@uCUiR@aWOT76Bn8%lXlCWj@Ei3BB*S}zDSytPBRF`4Koy+A5rZIX>4B@bIh1?&oBQS#%_Z+Rdh1=#|mZ{wdEjRy{Jp%5sAvYZl'
        '&UxkJb95AZZ#r&CRsc~%Y_ToNJeG+i8f(;*lvJFET`!f6_)Kz$R`e;^mP*Qf@f?C_5rbxLrFu92ektoJDhB}Aqcst<`s<>er32WL+Kx+LlMm|af~hwn<OG;b'
        'SrJ6!ZRLPvGOdvfxCuTP`0dI~ZK-0%1flQ|ah!(U8t5cSnHl~Y7SSjzyP0Y(tEe2XW%*ir>~#IY0anhBtmS(QD%o*Ytq4aEQW4?Br5JNxxQ<Yfs4gVwpY<*B'
        'HO2MoJM2-wac@_Vd<>GMyn_Y<%Jp3&&XW7{-m(>nRmye=Iy>5)idg2JLX1^ru|Ad@owctnbKF`*dvH{}v+mXXu$(G8Vae9R$04N5d3#Zz^X$_CSdUbB3F1Ax'
        '^$;2d(yw4WD?3$%j^nQw`-1hzoL$0FV{D$V-^e_SuHYO@On~+JW(o+&A(XSN2-<@Ol>@ZP7~hwYN8xN&Q{Z)^Cf3~2qcFN<`DVH6acQ0}2KHpfV62QeoObH)'
        '*Wouw3P}^3_MqGwu-C_6d=h87JhTP&rc^wsnn&-Fx2q}ei=;!%)q~r1OF*fwZ8T`P+J;Vj1j^R3J@dBIi5Re4L$;IaWEHlHJ@Aa>G1UjxnI)vqAJ3yT+)Qe9'
        '94T%~!YnxUwg}m|?l@%`7P2#|+EE0^YP%&$p5WN${*XOb_XR5>nQe<_<B>hBqO(HGm0cMQL<+YkbR1@ePI)0m8JxE!lYOaqf)^R>V6~FwTTmC~Nm?tUEzfV8'
        '(=L7)Xpcz=e>p^9AxH<bXDbJ0C3vhpZf{BU#B7Z}>Wj{|pf;~xiO-%ZP7M33-jn6f%UaH4mk%8xqyV$uTgo+M>v)KGkz;B!V!f>mZI|J=IJ;0T#!&XLi{mj6'
        's2m-!%f3I3TMINRcR((s?NzkSjkLw6o}6dNK0tSJxrTtX1&3~Dg?>wv)E}s;Ql{YRew*w!9@bY;L;yOTl1mcEJA_{ybwWfCv`4mD$QfQ<Z((^(3<IvrzEuVM'
        'mKF+;Eyp)15Ay`2TJ!Z`-B)D0rsQGAVW~TcF^hS1V7YVIjuZET>jC&#H&SK_fo1bgI&xk`Or9*zwTAO#>2o;lWi1buiVfb%M%V%9ezcq`Mnvw^dM_qb=FRuk'
        '{n9Ni7x7#x1ZSM>T0)AxqaKhIWl6~{H)za#T{;ENt*b&-0WiVT+=g4HkFVuOOXOi9OmzkwMd6QAM-}c6qJr0CC6Oa>U&u~&7us7JuORYli!!fiEywGhkVw9A'
        'PT6Nr(c7`IvXWDP2@e6jQ;y9$A~&ey(K|$vc2PwD@v=SnwoLViEz8$C53@v*q?oGcGAHLaz@T@)dXf|ZI3m{8H1y`MGXzsv?Ft19`NqTg6ZAooWpq4BNMnb{'
        '$MWe2_;p$B7?ek3E`2F@3eJnddn7Nnpj!^Dq<CjSoQnw8>OX}#%~EDKyd;F>b_6BGM5!;9XR8+Ofj0H+*sx8!b?=}p2K5|WNNl}I5pDYpRF7mmH-c5@bqzSZ'
        'K~#s(1+R7oo}AtSXMF|DEltT4(KcIa6jtd{a)nSh@I2WK5$;dP&3P2ZcJ@xgw!7sLH_^5n|AmJ2C-B_(`mmlW>s;&Mi{~7ayPWly$w#}Cq~4462J2kc{Lk<_'
        '>LXAaziYaD3zf&{dCC#|200~n+*5&`C(b!bBxsuJ&wV4&P$vnq&l<NU*q7>*lq`Xn0^rg`Z<lvFcpfxHvcoXJ+Sd2RbB5@_XSXV|A*F2_+vQHMXRGFxla=x0'
        '$lBE%D_cWwuSpRfdF~I}bEfQ~%gL$+Z~V?_T*=O9uuKd^VJLFY4rI3qxwgv|6<Y55>99Zo($<OLWVSp+-JXwVNyV1sn-A>QFD8(HXm<La>$av^PPaN|m(>_1'
        'KXUG@xW95#w<7VFL^!6<Y@vKRn^iC2yTvMq1?3sBm-n%JMMW*MjiB7R8*^aamx_~WLQoEW-978#5$jsiQI}!472%CeLrAXcj<E(t6zA<&oV8Dr-dG+yWowUx'
        '=mN3gcB6cml8!)iAK|I1=a6#hYKZ0#o{1H6Ox8}Rw*<Rd{U^&H5LoYcd(N>l`L;;Qt&#u*3U;l}36;+|Y9uSTMQT-;Joo0ivAPK74K9WE8aBTW)DtA%x{fn%'
        'dA_d3T$k;&un5`N;vSbms2f&9-_g$2Th=YXXHV>MZ#i}Zipf&!;_5@0n~v;$6?I!vuB2{JZfQ*Lz9ZXeJ+kVp3=c0)V_!-xIh!*PRmssU@Ys1Jm(jAN&%tkN'
        'Js*7JGO*kIM1y}{U;LBaqBO`H`0Z^^CHchLLorMB*GN*?#*|m@>l5l7shIlsdKR*VCYpN7#enA;l5O$Wnzz-zmQ!=C>SDc#h>VowFwI*bPndg8DJyYr(4MT$'
        'g#nHgnkC(;`BH@)w>)2SpIxqB*fD99vv3qE)#)5}G`0=q<yqPLXh+$5L-w3CP<F6D$!-3vQ_)p8?WX04vQK8IeU#jx<>G9sEg>Y%KJ@0mA#~s@$yx<KKJzxs'
        '-no;unB_s4?R*hj^7837W4Stuj<TIQbA6Q)0Lya_0jOtXxdphMR+44+aK{nty4oLii8^3i$O@(c+%@&*uqP)e)spEwhmEfhLr+lDk(SZ%Ox`MZT0yOb;>_rH'
        'vK<uwyERqmZ}&8dwbljS9gD_W&|u>UPQIlr&o|4IKLO9LUneF7xNmjm&}bW@+OdBMaZu}p3PUd9QeV)XIfCIH_B`2v+l`0z$M2ug640)d8F4GUte(rwvY_UX'
        'vPHzO=tl3JF05!p8g0*ya)>bOx1bbzUP=B94jhH7;+=2ZKf2<1T_P+(jg#8WTVFh9m=z`bD|&0Zz0JQZ2ko(9wi`+?)OMJ#tmk&S*Z6MD4nkk$dV%aQ*?~*%'
        'V_g7Y<B^?Kq~%ttS0r1n`i|nQKBtK2-S$<y&zkyDas+91NDs~joH)NtvM*`Ow=7?8TfW4>m{h5^{u$mXWJX^;7(>nnc<NRP(2HtMN%mMdi_xOm^=SN~+d}M}'
        'rhJi>hYB%n5{fCPF}29@;Jh`{%81MzX<u7u3h89)vm2o1#7VZDbe1{Go}*nu<R~Eq<*p7Jfl_3$T~<Y8u6=Rbhop!UEu@s}{Prk&XS=LLxSlJr)9Emd>QhV|'
        'xK38@Q=)^ii>AI{oy0orW;+-Y9mj1U_N6r3n%uF~+XmlV`506%2(VVyi6a!Ow>(VHz#ekvRYkX#RhB9Ewq^J)vakLGwR*3Q>DgIvAg+&#;_uvn>Fm81wmN_K'
        'yFXu@Eh=--qO{PsO0|(mm?!9fc>U{1IYIO!gXa_x@OB)53h?KJU44X{q_0beT1Cj7b;&}M2I<>;HGhKRtxH()TuHLsGbRV*&K=<y0&?3<aRiSk^p;%DR>>d-'
        'As~)y>oYIcz&caKw*Q<0WwsusWn4#47J&U65s)Y857)D`(&m)C*ge>dch;XExqkg_#^k`zoTWC6xof8!meYDyD+2PYJzYTb6~&xga?o+T6_ubQtl|vRmg8&P'
        'T4RZ>Nm;6p?c89<R?Rb(w@j(NW=xjd4DjixFIZRW*%$1TBT>rRu1QOE(1FKRxj<x1Oas)s<J23xHkj~`>XbI+zSLY?rjXbL5BF`ot2&PV@cGG4!R-Cv@d+OK'
        '&1X|eWd4yaob4W-ju#Q<D6)SxZi0C|Nxbe(?#%S_^?{d~UY=(9^wiVSbrU5s(`R=RZ_k~)m#3aSJO%N++=S?LzWsb5v8ASuPr>{7N}8*h-gQmSPp^3T6mS0w'
        '6wg0}=!F|WJ?SKVxQVy#<o&!yvMSi=G&$^U0(3ix-|#tBMSb5Xd+8=nx0CuoZi4!qnm1peWJS~GPK$RViq~m!{EgWAPSB;;tGDA*uX@K%Z*bEuytmVh`8Of?'
        'd4-T4o&xgaMjYLqT|Hf)!Fd`_Q?y@4_a<DuPQfR=2{*gj(bSv3yiVHZ)T`bR_v+_91Hpe9b30#qVpV!aE9CvtNWQuoc>BCU$>XO%{Mf7BJ%gNLdWyGy2A)=0'
        'p7qbb*N9Ky<@y^@J6fUS$?~-Kd=n8yr{Luq@pL*NFKVxOm2e}`rCVWa9iAezSMD{mkJ787m*P!K-%b2{6U6VtT)Gj=b-hNnx!0^tx3%@XdYOrO_4A%Vgz+?K'
        '74Li9y!GKGKu1<M{nKn;a_m#<pMkx38rDbdHMV^QsbqQzwNLH_K(CwibQ7S{ozKgCMi_J>8LduFLvLggp*y7%dNp^kUvn34BDP&%Z(_f`M(Fjh&@)iHrwMRm'
        'G4UIx_fGbPhr7q4qs{|-4~~!S?%o|;9t5QM!hyT@?hW@&hx_*P&(EDE9PXd(O_u!1tMjjOu={fT>0+8(W9F-m2lE>VgL&s;FrRE44CdMb4CdX$!C<aA2>y3|'
        '<S;*SoPT)kSnps!H2*Zs-8{kn$N9l2HJ;D;>VLZlJ^Pb8tTo-D_d%V@<cMYd=D9r-$8C}AC~_i)Cz2JLnSV&#<RR9qE~&&I&NUwLG@cHxMlRSOoI`_zcf6mB'
        'l%r3Hz0cODb)FV?0#6nmtTKUjF({?E(;)WH`0cWl*ANP1$9!3H<Dv1}g<xf6iLwuP2j6%oPNpL)gjnr@er&MoPR`Tr(cVblqk5UIfR2a2<oc;()m>u1%cm4G'
        'H|PZVjK>PrpTa5!kVfAeDo&V}*nu@{Pl^u>=0Qs8r$9!sn}GIoN{!c}$=ZGJ6xpj2EYDpX=$+NSS@kT*k|Z$9DoI*JaBVJnB1;^s8UkqKL7|k(vcwt83KSid'
        'A~fF)=t`J4gGvr`3elz5<nBb6IB{~CDL7FjF3J)I@JpgfV7xj>C<+q?>l)9bEOv$37ljE@9ldobBk)+fhN3iiyVWtS+m}L6DT))c#2UXl$((X%AlIchS=n=z'
        'oK4IVNM9Bw&oOee^#tpn8O!n%*qfF(48+PUshh}Cv~ueNnR2G>6v_g{Af@$q0j+|^uwh1`Rs!wh8W=eb!1FHyJedD~X&`dL6p&91gysf9H-4WQ^CjOv?B@T+'
        'Ya=*~b;YL~!G8~cQa^u5sAk%jXOK#c$@*z3IMR^aC=>RFy5d-hP!-Qjq;O-c%T})_3Zyf6@zfL&8M8kMmZLGd$+V59CVFnokh3H*xQ|U;0nNvN35$Vc0}DK6'
        'Y^pF#bT|Q(LG`SffzYA3_&C)myRQpiNo@TgnzWJ$v4He0n^HMoYjeWnCr=sORa0=ut2S{wkDm&XBgkO4G+`Emnomt28XB0q^&|p%I+AOl?^F(4hLVE<-Vtm<'
        'D9Zux6hHy13UlB(<iHxQh8VGK>!wS-EC&XeV2CYO;(U+3899&uYv2NCp4qi!Y9a?9c(%5^bzkfjhbMAS*D_{9d}oc~v@8b!lX%!Mg4v6%jdYV`;oTJr@^-;4'
        'BwrQ;2ss1}HXlNz#_zHu1P2c!W-HMZn7Km|nBb^jq=4z1S%|VIm<|Gjy;)F~B*s<aCeLedgGCJ-Z0J>*m*)l@^ZdxU0ig{SvE>9)15%{{xeW_UD%W>{C%|Xu'
        '0~-as2@S(=hbMSO-U=r}JmI(H4z~pu91Zf+3P5m!ICsLtOLW%D6ed)CHpgxLp)^r04*>NM&XQ-t+r~o^KiNtTcmqCI;nYOpJb5>(;sq@>AchP#A4-#j=U}fd'
        '08hwqQvuy%J_HExqydZ|gt}CANHP`$+zbhm+ReM>QxkuaYbW1Il*0rx;|}n84C(+NmSANV;Fq<KNc;qeFhHidkh$|sCDjS21Ii7iW0V9%<m)-O<1qk;0D)kY'
        '_^e4vQ`0$LqK2B&Dj7IS4bS7!#TBy$=2JR@ti(lOu}WO<$TETet1Oa=!h-c!qaMIE9QeRo6c(<lkHP;JNR<oC_-rCAfE>s0+JLlpjizrml@`wl=n8iq2-*Vv'
        'iLl`J;4#2Y99;bl=QZNJjhtD`K(xGsiLAtAMT{|}`L0p9EGr<UMFL{g8DJ);EGrxXhz<A$)nP`YEG)2C5OFg7gSAv%H3rX<XPz|;&$JONG-%e4{)W0YaunGu'
        '_K6#ofg0jRzL~XXWGNcPf@0I><!b}BPD5x!MKO6`g7ZxqKLG`ZCPK9Y+yK8Df;@FnAq?<>5McuOs2Q+NWFcp(-DfVIgX%Yo*d0FsDhy!-e}bAH({%IvrI!~>'
        '-w}yrd%mIZ<LRuImO_>x=g`$$&TAlghV*KVmL{O4Uy>)*D4Wwv&@L=KwEU%s8;4i7*N=fLi_%;aO^`3*TW^(K$$Y++f#5Vn4_GVHQ=i~^wfy;MHVKM{Hvn2e'
        'Ut50AG<D;FKjsp`PDnGH!c%#&`d|%att_quKh4$0sVp!|2oM*MJGU)F=854-1g#gdUoc76G7yst0YVSNSJ~P{!<se;FkTFBUu+iGED$}$qGT#t*1}q$z_#aB'
        '4s0TtaJ&)FzyY_$%0`KzY?{$iEBI!xt*I&Iej3#S%|l%n0}N^<N+!4n!|Aak1SxQIW748@0z1{L8`LhC6H}B<OEak@)GVtKId?>x%mE@ymW{xJ+LD8beBvpq'
        'tqF=H_AR1L<uh6}CwvR(gSa;{eN*{_YQcYlowSD4p(X266-*i798A4AC|N>TK5ap8m=Gmdh2JK<rt*mZQABEw0O*j*;t3xO{6^RkJ&d#Fo3%*|kZm|@jX*NZ'
        '8<vLjHk02Cu_f1x0~+6R(@ZtYP9v#L>X$S#8FFC22sh5WfTpHS(z!kXR{&!IWJyhw)hRFnrQpTDEoLjtR?Ji)asce(b*yovZ$6aV1c<YGD-0rL*_!@K3X{}?'
        'VjPTNco%#zy9j+ks9D3bq}0mdxk=tIsnxE9yQ|v5b2p`cp`N$c7A~A?>K=s&Qe#Xw;bJ-YR>~7h9g`f95yQqnNrSYL3X?=Lpb;Fgh9&_Znp)aE(c@rS5ej^S'
        'BPy|JXLMp45V=F=G6T2q7cT+(9yT`E9trRt{<9Y41WvpcYkdOX0i<zRPEsAFkp-DBj#`!zwyGr{k2U1eW>7Sd6FA@GfUBv__cmj-iJU;vjD&`-gy2cad1%0V'
        'wCxX|XGEl;Wl2GJVwJ&@`5NXp$Fi_k(g^k+JYqQYu_>HWX@Mh^EH{YJ$<oMWX|eQ^w_N~hKAKx8xQVndq5)PT0_0Pf%hD38Y$HNL&>pT;YcFLYEec1&kp-i$'
        '@^STn0WS&+=25o6y+(GVp}Z+Q26Nrw+>A6Zw-J<4L%%7=V>U4L`nj7i6xg;62|NSy5x5u%BtTPwD`md2H4JU&=LA>{y5O(?>5?`#cVyz5)7ZTb%agazX%b=P'
        'y5$-ifM{Ek&8@;XL1^fTRUCp70by%w_ufepG*DZT<%<+*CtB7htXP6&lOl{vD`Y3S!~+Zh`vbQJ4o>XYoAgi>;FN99hIZ~oCfkni-LoZ~I9c+dIipTPB9KZH'
        '{z?d`y{>6=Wj*M?Kg*8Vc5c&+nmz?0a1v{I0qpl38=YV-ViTCo3}34Cj(K9$lkN5a94!%mx4d2=Xp91g2hHDfmThPP$|TR=EHh`=YkRNiwJ3BJ<7L}Mle*+r'
        'QRu|l8k<Nun2^{soD-n~7vMS|1VYRQo1Ke7$G~W76Xvzva%l?rMCxoPGa7)wWINeqse@?4l|g*Q7_w!7CqgI21+vP+n(z{>4W8*1CUnW$hN4AYzHO-|VkdQ7'
        'ddp-w2vjR&I1xL%r1zNE?1FD^!cW8w(F^Q;1dPLAh4u@CY0?n3%nI{6{2f|ZtTZ(pVv(%58Q@fx+<~UX91O{J*dVRibTru8h)^24T8;E$!(&g^^vHd9%;qRv'
        '8|^1@p3Fr9x=OU87`d6&nYx;meTIxA#HrDj_xvHf7Jn<77;y7gM4F@o)BxD_r0P_?7QHCIC0x~D(KSck1iC3UnTur;S`tWeD7!s&S_L5^1b2MArNc?qELIv&'
        '?TAQhIb?ns1aPo*dpp|UTY>X*Llhns5F?27cW#<_NciN~4!}Y@pbCCD0NY;+GbgMwUlp`Qm}DI$T2oDU2bV8qJOaNC810%+KVcrUTLCEm73+?rMczfk`T}w%'
        'giLS_bD4KuGO!Rz3+p4z4dDsz5E;P!!j-loDXOl+X9aGO4P)u*EX@foeO3oN1K+I5FlfnT=CPetv8^P*@@>DU%ssZ&+zK&=sGD(@4))oxo&@^a84->}ueEXX'
        '@9x?D^TTnmL3dTa@Xo=}$?3EVq0D|!v;L|;;nf$X$Ge9o_lC!p-&O6eCiNI+Y7Sm~H&e8bsJe9U?(FRz-#t3qd2l@18_pCV#CyE@{{c(#fK>'
    ),
    'instances/I006/006_medium_1.json': (
        'c-rk<>yI4OmH)od{tvB@B7tNo_ndpreMH(15n1g<`^XB|PZ8T{&(zo*&vXynJ%E=W83KtRWbK4N5^#cuvVpLPAxcQhGavR(S<iU<DgVNrQ`N7kzSYoU_Y~7^'
        'B*3n&I``i5JJ0(#_o=`An?_?}uh%`hlkPUR(*9<zy*FrgI~!kVJSD$P{W`d~m-6F{n>T)S`=@_8y#D^}*RC91`|$A3e?GW+`S6uL9=`J4(Ob_QT>eqxzDJ(u'
        'KF}Yu&ZUiq2i?u{t^T0B+4z^Q|MS1yzj3BSwbR<os2+U$!QrL14u198!N*sQp84_7U#{Nz<cGIDx^{H^)1&Ke-u}t;+rRwj_~S13aku@SE$L~qd-hxD=Aiv}'
        'M&|I^rGxjb9K7`E;iZobuf1`2?e)XUR}ZiK_OBnmbnw#ihu`NvymlYl-?;VL-`>1&DIW(vI(Xy5TW?<CwhmwY<lv(Z<qyNpE+4)4?5$@%IJo}7?eASVeDRf|'
        '_n-Ug$1fcG=%s^?-^w2r-+%o+%&C9)(un%y1Lo4t-o5$h&yU`Jl|PpDu0A(>c;oxGUVDy5d-UncIf?(f^vvP4cMd;#^XN~1xP9%?;qRa27Y@Jkn_Hi}HhSUN'
        'gKKXyr*7VO=jM&y9lrXzoD?^-)$aH9GyEF;&9u|%wYz<8kQ+I;{)=1x^<K`>+i$$ZtY$J}er~0k?Y{8xasH&mxb&Hq-^_pHpD#9BUup1oTZcb=_u%TU^8s^n'
        '>H%QB7Fqeih$w%z-)w)Sk@K(3gP7*w;d_5P_}~vrBNv>xWVZjK-+Zcd=EBq5iEN~O8PF@=J$U(<3&IKR*v%U+3YXr0h8qyf{_=}kAN_7fbOOXQ(I=Sbg$O|*'
        'Q)K^VkjyDQI%4I8^kQ?w&LS73t1rKE^TXG<!x=%r{Pv~SZa?#KhS7^TXL9c5yqfB-e0}w~oSDNHSy$fs;p~f7pPQD7p@9AIty?er=IGDw-um(H4`2P@@XgD`'
        'FUId4Jpatm^&2_qeE7_bqhJ0{&XDq8cU$dFbCU-;=<%Nh#qs8799+MA_{@)PefaCcpTEI^fB5bd7TbInIbsLT|Mvs(zwdqccQ-$M{nkf6`*PmybO%SOHX)PI'
        'zIo#ZM}K<$=r7-^;Muh5jz49N^B0pIu$?Fp8*+DsuiS|%%)hr;cgDmHuDo-2?S;H~k?@b-I(*>={94{fPPhP~uzCD7H+gXNr4m}Vzw`FN<?k}3FAuwa<=vz2'
        'd?K%Atxr+A{mbWWUH{31Cp?m@>*JB+FR*0Y{@K+sbldH8XREo}+S_Y)&P}X6|I+U4?GKt;twF2V7sHy%@%VRsqmvGv==Lr&_gX!+-h;F!FKpz-<?#D2AHMLz'
        'gDcOnR!{oMA8mH~gVGndJ&U}%mF~7WTcx*$3X=&(?3=OeYmRMS?ye^6J-Ghb%@1BEe74)&N_Wcrdi%|TU$82?eenBB!<I&0JUwCm<eTQ8+syb`X4JR;_1lg6'
        'hC2Jod-n_NS>7d`eRhM~jeenH-~K9pD*`qD!&Yyz^xZ%4ci;Hh!Mo!oXSgXJo=tnr?lvp$E_0wgXqQ`mSX$4RHX^f=cJ7NY`ToL(XZN?xr2~1t%-Q6tF)rqE'
        'Ht6kd4)%NLjHC%$zWHd?`14=+llIn`hQudl8k?=X)@FNfu_^NQbfIg)s!Ce<k4$R2*WG1e-3h5PjkEi0Ru-Yizw}z2{$95?h_sM%df3P;+s8k1Gu>YMT)T6o'
        '!6O*7J6R-irt#Q*t25vhi&V#)9@33qFlK^;Rjsq_ovhpZra1GhW<I#72Sd(19YbUsPl<5sbvr2=_DTsCt2h<^%w=veVPj!@(@t$JnPIP!0>(vBQ-Rd{z7%0>'
        '{O?a1Wos=itQZO8QCL*A_ZWyB?$I8r)qba)6C8idWXFuo|B(GJXL{V6J~a-_repGrhc9*p=Tix%chjx*{%(WaZrbDSw00WXy|jJq{Gc(UH;(Qm+P>57ToB@*'
        ')Hw9Z^sl?$+e{1eTRS@!8|Tta+G`Ect%k6^vDxkRwnSJb#v<3yg8!H_H~I}}B3<$<OC<`y0{`%hOd$&F|Jp=13eO)A?E2^1d%G-~jYoL={MJt4l?T~tb$8lZ'
        '*~g6sQ{mDWgGVRbnI6)t>1jf-lZ^)H#CfmJOh0=76ORTaj~+c!rh^eW)+%45qY?uU=F!nJbRf|Xs7wa~(mXmQHZD@ONC$YV^Qh1a73AJ1SEix}=Z?xo=oqE3'
        'Ob5Mo^XRz9r~ut8T4w&Ze1s0UFoTwNW-gb*3>}joIy*y$2<OoO73mNL!ZINi&AAK$h{%s6Ys#E9VZJ;AMur9&XNHET=0XoKiB{ImNVK+gE@luDX=e7UM63BD'
        'qezDgX<AfO!A1!A8QZ~9jbP>yauGsk%ROR4pw(P)1Rv8^hh_CpUd<QB5a|$kpcy?2+Rn9#Dk4RSY$%TmoSjc7Cf5qe8Y^s@4;n@dwJ(bivn}|!JVG7QeVSDe'
        '<Mez&CIXsgi%}+|^jz>UCfCktm;ucfj9Mf>9J}yltKV;*>xdUFInSXpFSR)Gsb^*%V(g)gJv6b0v{5nk=@25?8yh3%Vh?@nVTe6sdtK3;ipV9-rzoQ!$|;Dl'
        '3ZlGX3m1DDWduYy!G@$_e9^EgKDsF9*doN9#ziK|35;?AqnyBk*pwsmQG`1RnkNzNPP;#t4yQN%VH_u)ZT0!TJoYSL=4|ZA_AX~C$<(xseAV0?hQ`wo@I&3!'
        'Rw0OesMRh;wGXGQSP(0XHaVeroO6;vdpB*K=Xkyx&t}x~^l{MYY^Kc%yNxe5teS0c<|VIYdNK3P6fdVt#beFgX8T+5p6GEBGTk&#@p0amRZ3OiGw#Q3YtU;y'
        'DP4Q8wX?aulL4~dZ+Ff${*igp<3FX1?QU<Ee@Zr{60q5+sZsW|IW5o4{5{ES_5|+Srm(*p^`w{fIrC1XFD=QS^J$f7$=U0r+)ldHN&97d(#Q65v(S{6y8X7$'
        'FU`%3C(@){W{D~ab-KOHnY%FH>z&PB%2Ls9h_sDoG8$(u@^@dFlKQ6$6Agpb_I5Ly%bnA(AXM4#L+RH3CO6wlH@nR8iw%)SX;v4TjmXOAlM-KgX|KCKnA4wm'
        '-TC`Ywwlr4+&t}x8+e?RvNbqg#Q{;vX8(!yVDtQ(7X6$SAI?7JCI{U{>v5K8=|Ds1Mu%UL<^Dcnz%C)5!I=o$pxfz)q7{URB|ffMDuIY*afm>(n#E5s0>*>Q'
        'PIK>kyNbTj@dhy307M(uoZA4!8-Qp7leo9gLThddexVky3bM@^6E_9J)WpZ6g-OE``np8*kq4VXlP1Pxzj+}S_UT7^Ju&wevMHTJO_{XV4Eo5Zb$eT4!?F-9'
        'b6*eftKHq5i;aG|!(z-<Qzk(hc@WnqOid3zo|?6sM`0@Zijo=4cjoe)QTq2zTTC>Q61(1OpWV;gYC3o#O*=fw2Dc>hSCQGR>A7s-)R>pe3uBMyaGFW+C4;AC'
        'C{O=NV_h9SY)<A}+l4VqMldyj#gRvEx3x1S*=%>VQgK>p%AbvTwRxWLV|Mo1vVvZ8C9TZlq+63Hqy$2P9su>FMt3{&0sRKsk@2eVR5&u8Ozny39?dh(hk=;x'
        '5Qi^Kk=okNz2cbLpM@r7RLm%xoSqbotjjz#UUlT4YG1Z1?6fY9+X5VO@bRKy9O<J~GujAVm6cK4TS*zWD^;8dPIyE$bImh^vv+4`e>IPUhChr0lHI+XRKU&H'
        'FfEhixN#<@n#reTa;cd-YLr8j9@z2&SAO8j4?_6?sF^1-eTA9M!c1>rrn@lHUzq7I%=8#$x(qXY#+g3jEPrSEj5B@4nLdw$<nc0WwtP1Q=d`Qpj*{p|-n_9@'
        'NNi&nQKmwfT`1=jqlj5V&&h-f1!aTNWNg8KOYD}pCkxK1;Ef4H0gBFlWItvj`p47r?aiIEIrWAuys+JVG99i5Wor_}uZLSvM!!=+<c;@M8LKpeVkc(e^i1Ir'
        'RsB-B+wS*s?(qPp-z)r52nYJz%{JTa(IQVIj_5J3o1=lJPi9f)PCj;dbv8_y19%C}7~-%7{N4iGEDSiw9HRxJtaYFZOFR?2y#cgA0srH@(Y4_15^`V=<UJcG'
        'tUTOi83ug~_bG;3EeyBSvVKR#BmZkOKm>1DP*cI6aVoH25coRq4vF;8BWnKF8f#bIoU0|6^EKe78t|}qz-HK>XSt&Rql1eYbaIBg*4il4p|Bm~1j99OfYMQm'
        'K!FUcJl<g$7JZHPX~tVGj(4^P0A$-ka85g;<A^KgJ+V~}!6Jq_5H~D#Dp>Mlg0-rcI<BTc*UK>IYrs!4;IMd3hLm_^o%W2D_sSIeKStbW&d5+JQegOPW9z_N'
        'C*FYq#SR8EDhn%*Ip8wP`Wo}oj``xL86_^rY^l@Mhkz!Ynz1P*aOi{a!t8odGjD^pL{^bD>}FQqurI@|uK_>JfcwQGH=lUmjEj(hF`6JgyK0T~+94T@Mv=Gm'
        'WM`hUGVZDO0W1|ZFs~-yehC(R4fv@B9F8&j5)wp)P-}yVz{ICtENN$r_CaX_p*RP7f`EJNUEs)3E9X`}Hv_c{lfK6L6yptxub+681SgqUu%H529gW$v3050p'
        'tpbm>o|p|Vk(`hdvtWRw&zRMR+$_VUuOUC(kh{eZcZp}5NsJ{xX@kQUabpcSwB$Lk3yNx4MFE|F^M-UljxHUneq!d9V%67xpJu=pkJ|vH$N^~;EGloJQ!kh('
        'WdgD}cM6O$wZQEYWef((=_8=ktG@{X{1OcM8tzjJw_SW<)k+b9z$uyYjvU6#IfqFcv~fyi4I6%4(<Y|?2nIBO2Tk|D#Hw9}IbQ>QngOT9S4UBn9Gx{D4SJ5o'
        'OmyBwdw^h-ET0-j8tYjcHCk~`StuoZbgREnnU-MD*MOgDz+rL3$tNK&<j$Z4K+^HGli)Rai$NJpsA}2f<P&cKIcq@&u->nJ%(e`ZzQ+4B;|*|}#nGT-KY^A*'
        'JQNBw+ol&sz0n2{74RQQ>yjt8cA_aL7lH>%KCFJw2Cxj9zJ~miL%#UT3sIu1F{Jsw!6C&LNQ2mY<-IXr*{V}LW*u1~tqT<7bi_T7nSon|U0)-9su9Oycyc{F'
        'i;Lhrr(YBg-G~BlP9!@C!K!*<H<CJ+4m5c5+LU%xujWR^rI__K<fk0+#ZM$Sn^@&Yg+N9H<0(4FijM6maFRyWqjB}DkxBt-&LP?VXka15dmu&A%P{O~$WJ%q'
        '`Z%YDeQ@4dWxy#!h?{k`=2|Lm*g%TSdp%|ywPC^Igc6A}%GEz~q?cjU*MOgDz>l$XrsU8OImby)@cf5(1utf`<>UyhWlmE)`I$}tLeSiWzyYMubPsHYpd}df'
        'HRPupa$I~zBLtf`XW62YWz<V+p+n3y$8MawDeWxVcdTbeBZh>)8l|--V*`eJpwN$5hGkzve!3yYV>ojUiQ;U>NtrB8)MERdOkzE=+6AX{AYae6CxZ!))f{7L'
        'w&`WDTS>r|V%FDypJu>e@oGQFXd0&pl(UEoW;}K?{JRg}rPQrgR=awFH}*TAIDiCMza_W&C3hh##jLMEKjok=KG%vNBnAywYdtWY7&q-9D5KEHHH1zpT}$|8'
        'xEr9Y6z@Zzdjj#LnD#Z|r@7j4+^ox89hG~SDUsqD&KR`DgqTqevRKIi5u8)RiCR_cX4PlHUA_se0J#1Pz_Uz}<4e?>E^6aGJ3)g55XVZyi#I?;Auk@So`?Be'
        '-o)$|1snn-5R{dbau<w=E|NQO^%gC9l07kA*MvAFPL|2pmm8zK)|OTta(~R~oO2)#E<y6LBFg$}Rn(;GL<)h(Mc0b6I8(VRV%dmez6r~-Qvt9XK>C$OJRG+^'
        '#5^rG;#`79w$|u9n3$GR!ZA7p4c=)WET8*2InYgl9IFSzB4|8&A+z$Bf1Wxpu&^&DlW3VhRg#3c;>FD4tq~l-NWB2`Qj7ysW#OM?gU&t%1#%1Q&vj`_=4yft'
        '$GkgX4(6=5i7`^JoKSQ*ddL*>yN_7MR503A9zk0+<eXZFbSensSU^KqeaLYM#kL8O;6YYY$Qg$e-yY$u)l%Y1F|)lRsOLT$$FZB&p3OQc@7Cq?t822B@5P=1'
        '+%O;6sI!OU@XaV4KW8dOSEN#-XAL7|s+7E}!7(NGcT{(oZH;zBR!YO7yQ}4%Otp^FXM$d=OLO;hd?{OEh>f<E0=(oy{6-vBamRt1C3fRPtYxMi755>#($0G='
        'MS<5_BaXG@Z4LM8oj{vo(MgUWsNl3#M8=mkHcbv4a&G1wuqTJ0sd5+dl1;ji`ac}6WvQ9=clU7d7t*4uCDdIepMXa~BdJ#q;Nxe|Y;YVY83b*K>IvIChZ{~a'
        '-Yy{e5Z0B|k5!{{jrdB|i<oEDO#&9Q(Fn?Oa#nE>v2zNT(+XsA+qt@|y4D!veiX|&1Kr)Lh`)$d{d3%8c#J!7EO4eRdxBZbCC!aj`BE~oj*`3uPT3vQQ{_u`'
        'SrSX9<wz3m1*@)?ay{)D@fEzDcAi!DiIFPxobfo0eqH=nvD3<U6I|e^-c}b6Sh`iWj%4G8OuGRnSX=dD+@N5C+;D_4XYOSYJbnoh5U_spJHX;m&pC2XiI%Jk'
        'i~<bi9ynp@mtxY_c%R}p-7aj=EeF5MKyMYw+DOIhi<bi_a@Jh4VK+h7W6>!A##^D6-StX2yXqF*E~CnqQ*uPXIL>YrYmm2b4YzW4EwOeht31@C;UwFpr6RZ@'
        '?r>ONmr)tC%>!IQaAg=PIkid7#Q~SKNyQ3mEyyv`nh>|dS-2r3SB~p@U{c*2`@W2MMx7E=UJBG3456YJuLp^aITa#S^ng^CO-I>b4JvRb5dz_=+jO&pAl=!7'
        '4YiyPw{o|Tt*8SdK2uJhGU}$DH8ZILLr&Qc*w$cx0P86II2L`4_bQfpnq$#9Xw&F94Du8VdvRT{EFL&KCMS4109Thum;Lf2*QQEIi@STa^b5I2ip$8vS;-xO'
        '2@IrX|7diDmU|n(LN*VpTun+&*;aY7js>uE1K+(mxq6HX$JdCT>dXum-_GbTVRJ4;tepo1#qLiP;|0$ly5p3cEvv3AQkRn3+*dMayz*}4=hJZ+cNw~D>$eWf'
        'K=#x|`}lRGDEAS2<Giz|LtR?V5gRMI)ylI$x(A9q;WF06J&U)ND>D#4%7RqfPpb%p&7RY7^roi!X;l`rNjYFvc3Q8CSMP6|XVo>EN>AuWvtdW7u<D4+XAb8P'
        '9hA>(pP*F_`9VjemCW|8zExjFtnN9_Ww_au%kAxKxZ^rbj?I9Vovg;1dMfy_j%WAVu?x4sN^z2Puzs99tZT$i`N4$6cd9!|*oo_)A-gxj#HZDRQPw)cX`B=m'
        'aG@TvZWD!y{fZ%SUQt;6IT*K$qeraejI}YA^KJIlSP{Efi;6>es}QVqp)M^C<gE>8AQ-3bfyGj_j1qnx6OW+eMhX=OOod_hN)xB$o`5|0nh-ar!78@ua+4*('
        'x=LsD;e>g1osFfI9ju&_v)wio;W{Z!(VVtgj+{YlX5GuBNE}sIsZ`<Db1=uaZr<y}l6PdCH=Yc|@6FI5yX2k2JFkKYP?L_6@p2P2IETJ0cdMx5?%4CJYs6Qz'
        'dY?ItO_$9ihU7kZ(7xifTFbGW7<CuKo?=}_T{c_+TXjSyQO9}<3>-(p<r*{2bhVUxsG4OBPU>k%Vn(WR%5CWi?iB~<+*M+Ww4PNzR^=BjHF#xrf#sCk+33YM'
        'kd@%&<jkt<7Cc?otU5>N+`cxlnbzC`H{*n5Oscy?DkZUJMkm~?n0?{A%{a`qumUQo%c9GsMnoe=nc0!A{L!P&a|QV^;&hpCvm{H9q<uUQHz<X?kP~&zg|)8B'
        'q&v@nWsowV%H#T;+G8C|Si}8Ah1)NoK!EcJY4W5<!XQxb9gVUQ&Hu{nuu}h}w%K&_=q-nB+RDMWmEWZPIo417arB#v3mgP-D$c=MMaYKaf?WG;jT|_uD+%`;'
        'p9jZSOT}1c*V~ql=fPQXkVr16<!r}5e5X2RYbt;Xtm-N#bTvU9wDuf1BC)9fG;1$jUA}FeT@MM6^9BR+k&LaV^y6iXN@+%1>H*a@ovt-Iaap<phuYz(uF#nO'
        ';nCrDjP_RA>+>7myelbsQCJ?^Z*>MkwJh{>Yd_!DdY5MaD_bvCc3x8Jp{jKYcig&ObV+Nf`Qi-Lv6`pj4<7Uh4Bl3?9@HJTZjRr&yYtrZ_^oR=f!3=P{v@Ps'
        'sX~7TtcP#{gZGuJ4<}&ls)gRxYV8P4VDNs4z~70R!xIp@%GQe|1D2$6%k(pM;N^<j{FdZr{1T1b9eBBbC(wGe!h2Pxn=^C*)~>R3aCOGDplS{6+zBXrW$T{m'
        'R5>__*25BA>>U_-TWfSf;RIy9+RgYnrH-ghjf0a2?5f?2b+zU*=<5tDeZ4`oQgz0)Co+9g?PyG$aqV45CGTVo;UpYQwb-3RTw5)5w$2F*cM_bhwszXpIe4S$'
        'R5`Ef6nbClbnR!P(WSME{$|=~_1fLa<%_*u_iXEId%W~jQ0Uh7cDgx8x8&nT3(F|!*8b+OzfV0~9LrAYV)k@CLq2!AlgEulp>SoRLAvnQf<p3NsqoiO`m3M('
        't$JwFUu<9)?u>JeoR*u>JZN3)(gx|_vYa9Sxer+ZzmLV29E|p4xBy@cAcasUU?DG2UIRQ>t-ympPgvM^$?t^x9qWTpCRn4LlZE!uOMY1V#5lRxPe}m<MUz+J'
        '_{D}!=$))cBAOs&siH%7mdJup(j8U2t8FrLBywOiXp|aTGcV=C!eFeN=(lo#mFyyj4&IRzv1MK>)B%Hu4&DYA<PuYd+<Te^e;IPB3Vnbg9#9+x7CT&$CtH*p'
        'SNzr$MaI*@GOcpaV7VbBCmw^r;+AiI2Xe>+FsU!86`25KNd%Wu3PuNhFBs#kDh+i5&8T1l7%$t9JPT_{fpjivUbFBRYY2msRW6B|#UUXU3$Ly0HIVDaOH!0~'
        '$+Ma%?iVX9lcTaK4wXY{cWM?}05Ynqik^ne`Rx2Ec{$mFZXp%QIc<1Qig?tP2gXW7QC4f^v<j^ChE>RhD5tH|!?4UrYov-ZMLEr83Y8}nbdbaIHp*&rtYp@+'
        'xe91iv0B!I*Fwr=xBGg{`1>fY<$`z3z*~!^Sn_<rY9og|NedC2F=#_h^O%Bc7YcHZbRb-=x|S5Q<Yh`-G{upZgwCnC3R<KbU}1e7=^}t49W)z8Hh;c^*w9)#'
        'mNZ~Z^>X|P%c7>ukP_R)z+h$7Ez8<rhSt-tVtB@Z^_IOy+2svYAEo3l<vYf8iKiQGXlWD+hay&dw6kX459{f&uhXK|I(S=_B0qFRERBxM7HbK}wG<_*KV*~1'
        'PA*At39S??=JQ6ZHZ~}SQVr6v(7GtA$w|#I=b4ixIE8UmOKo^yQh|*qSsP`w)|tcS(1J%_Ji;_#HHqdsYaM%X2Rh1W*(m1N(}`hsK5q5cY)J7eV4I{#Vfn2g'
        't22+OoG?&ZRTj1(t1(Df47Ls=^|rWkOIBH$>r+b#U1YT>hmDJC;m{uhRvT>y<TRv)3OlW36CCTRI8Jh9`58un%r=lhh0JJ<&C2?0hhCaVD3)l3RJ=n;eujak'
        '#5qzb7T9;7_0j0dGunnNh($T$v6vqlj@?LkEmqFJ6iiv*heJn^J;hGiTMh?jocM6;9Jw0Hsv+!Q6Xc^~cS`Pc=U2(0b!9CajvWKX<s4P8*)wv#WpwO3Xq40G'
        ')_S=tEh?v_B<k$`*12?a8TojkZDXg~A533UKK>zN++?5I<cC48)#-1iy-Cfe*`LNc`^NhfC%;YYeFLdqIeKBU)jQkmH1~S#&2(x5Bah?h{|9E65YP'
    ),
    'instances/I007/007_medium_2.json': (
        'c-rk<TaP5gm407o|3j%IOCSyDI45o=EbW7ZSG(3;yaM*gVoNpMIWy(yu4<~Pfmw_+V6X>_cgDtG8^%UhUV~YC!18Ul`eA>{PWSXY`7i7_nRUyo$bv4WI$bpd'
        'i0;mejLZ4rd~r@(PCWIuf757e?f1H8chkM*PTJq@wf6_@ZfEODji=<@)Z4+O{gfYX-MaaUJ3s#8(TzXcdF|@a^$(8z^rypXSB_r!{n0D$9l!P5;gugW?tA2k'
        '?gRZn>wMaHc+lOx(CQD`+l_zu>OcS6{aa^BxprE6S+0j4y?=E1t;1iucKFfN<7a+&{O4=8KmPvh53e8J_~iJ;n|FS6<Ic~2JpQ=Lb=+(JXG?0@?4JEbx;<z='
        'o@H}%{qo^^R}Wu$_2}}4N7vsty8imnm1{@WfBlz_UOIf~`J?ahFR$GP_cw0;`q#H^Ue4RWj}G7X;P#uBxvZmCKR*2M1Nmk6*_GoLpS}I;`-eB)zw@1|M=!o|'
        '{D<fM^3e;2KX~czqqp*h#q_V=hk5QFyfn)F${|bXC-2_+<fq4fc$Ghv@~%BMe0cM_w_kgXTYLP;%Xt?6clnv4>+c+W_~!8+e|P8l<)hy|%L$IY^{d+-zcxzn'
        '?BVsdSyH!dzH{s5Z;oF5O`a7OwA1eQ4l?{2{q3~V>b1LlE|3d3yz#T!|Mgxj(mQXw#iHhH#`4@rx7&S@<>UNGi*f0*EWe(=<ky#)tuHmWy{)4kzk7J?mwAJ^'
        'IQ0OqT#KT7VU#I<chGEqsgcXC&5f9r;n91)KYagpoJZbq=4Ny5Kl;t5T4ydk&6UVn+Ls2s^6kTypSdWK;ELV4`Jzba56^G`g4v&ccKgHM3^SboF`elXoax0#'
        'hLTND{GXC#p5vn<QC>_hHAmtsN>Qr%@;kRac%3VpWhj{6x%}FlXI{=QdNG$wF5O&KQ}vavuRWIwbC{5I<-PCECcO6Cbgvk8u;0IR`-NW}|LNV^Km6^{tM4DZ'
        'd8PQpIPKx{&m7;lnP;6hpQUm9^Z&^OQf};CtKDgCb3+F`{%uffZ;r;{jVnjb{NVNnzdZWs8{F}a-o47*Hg86b*x~d4{eb-V&If;Y>yy`SfB2Ix=H*UTaHMLJ'
        'Y_hy>-TdD1AD=(|^LHv_Hm$njPg&yp#iRzz6UEGi(w&hjSK=zm?`_tdab|~C-#NPeLSDS|@Q>a)df|JVEH5O_xB#MvdHgjOd3f!m5?Xh@_4eVFZ*xvx99IA8'
        'yT{-9SdwO?Pvv&!=g-}~@uP`MxFuQD$1TYdaL>B)lWS$@&b8Cso#tL^f4|*1KVf@*)9&ma44ONwL95vpV$J*U_&ulSq=P5Ay^GELR*%_xkoF|OR!%NQ-+lS$'
        'h3_9;eU`O)Qdj<HyW1a>zR3A3l6EKEYjt)?sfP-ab&l9KWA1B?xi25CCgMH3@!GBTUnqRG*WF2X%k_Hu&BLFuD!hI8+sng}MqfNV5&z_y=Ahfm<XINfH~;mU'
        'jr)c=`^tOwOWw1xOF9QU401L4g^GRi%lxf$sQDkZdfTP%{)xZ)+E)(W9TzzxP5JO_+G}>tvGVS*1logkx%7vn^h{`@Y<APmeK8^5U-<Cs!Or<~AnD7JO}-qH'
        'V&2aNy@Tz+K`))@X(E=dKU&rP{4Iad-Z|3{`{YbxyS3liZVxUsrN2F0sG5kXGOzq4XLYXE-Q&!<ldR4(&K|T`StLh((`$A5``z9kQbI22VIi|(AHU{ey1n-K'
        'cIQlkTQF#MGE3%6<FSKQXTT*Ea~(^1m~RAwu@J<pYMpKGX4U4DGMMi)^Ttg*7)tKx7$RePN;=1Wx05olSN3pW#VPw|u5goy7z^#29@OS$Gpuz|z_^&zlp!_0'
        'E=3p{|NEmxnXP3AD_R1%6&CH=`wYY`*Jz*B>Y&rkGaP@-*^ULB|C0U4g&wEVr^cq)v`xPC@TJb+LMrC;Ub@ph*lX~xoA$Umt=-1CUfMo?VbB=nH@5C3+P>TF'
        'T$Ic~sj=yo>0kGtx1AR9Z|&}0YMf6yX|FX%cN!x4#&);c+mX&XA&Xo?3**P6xY0YblinrIGFPHtEbxo3WeQOc|5qluQF#7{VAsFU-rwWC*?5H8&#86`Ngm`;'
        'tGnCY$v$p8n2MCf7(6<u&UBMzsiz6WN;Vo66GE-eOh0=760aRj9zA-doDa_A!{7LFKA1Qa=4GQJ)p0?Ga&-W~&&$Wm<f9Yt<$P2^p5`{oM(Sg+oDYl4+PU>{'
        'G4W8qa($dOW?nu%QXk_rmF1(={Cp@PAMLy;*T-Y9^YRIic3DR=^>GUHynH}KDuiToxk3=^+zJ6iY7|J%WQ2j-+>9_%qu|v{S2XD6*GNY)QfMPh({uYGm{?~t'
        '%9T4KXqc;HU?Vm1LD7t|hWSblE|QT2Ys)fH&cfV`V*OgXFw-A_aDGOyjtv@Tc*yEc=|>@^X|~+6xklR0Cq@<NkQn?76<KcX+>ByW9he7aI7IomT!gbd+a!p_'
        'lx5@%&CMr9)+U%44Y789f5ceF_Go6<(U6_1vuI<o20KI7#)jz{MQp_JDBf)K`|a}`8Hh{c=WskPl{gw!&&)o=*h3wAXkriTRz=&Vt%zuCTr4{udq}Z|A@-0N'
        'yP`T3#!FmIQ9(geQV<mtL}kSk7ke5N1VkmlOj6OlsO1%JT~u<+2(hQ}E)$gmMkRq!NnoMdl#TR}kvp=RCr0jWyFZw=sJH%MY$~5^_4)tY_RMBxhwRDr9y=?^'
        ')Xa^1)!Z9e$J0jeL*3R+!H#{X)h-&g52vk|9V>-4*{6A&-I76jFKu36lfG=yX1V7c<e=5rPMa6^8eeQUHCy6LB2qK8m`O7w%PFdOthv{0e<NNKJ@!MUiw0YK'
        'oEPSlQdRhj>#^4w^x98K)gEl^ZXfJsfE@JOo%4-<WZCrix3qDt+uP$;$<~w)Haj~ta=^By`*Sl-C+^L@z@2jnCS!N1m-gBDPNgm_aia5?mFb?d-%Giibf=T{'
        '%lM>^9ptpoltkTrTk<bW&yDBOq+Aw>Dt7Ah+&OmMMF3yzZ1+;`75#?vw((>}<Lo8=?h8}B{^`P8!=QEUTr-=_ol~$NR9Wyt>CVA67u!p>yDaic4e5_ktS%NC'
        '=_{j8N^<F?z3#zaPJQN8=kGh&f<}Yg^Ry?!z~iixt-*yV35Z%Y`%kn7+ZX1PNOMYjIQy839CRD4$GJ~S1salXwE3mJ+&^Fpcu2@6aV8yZ(Cu_Y(F&c3dwg88'
        '*z$^KmP(YJ)hvFB5ilNXcAEPa+Ew{09WMZ*1wgcb?YRZmcmWVCK-p*st+^%8iAumK$hK!FZVHB}xsOQ+lY%Gt>r$?dJlK>x?SxzoniuoVKK*FFCv<-?o7G9w'
        '6s5%`(MP1#?d=GMWhPoSd_BZTyL-Er8vS&ayD_t-%!4*^Bd$@HogRKXHE}sFhbikTn$2j+Gw<J7PXFF%3q^BQ!t1^E*@J9YO$Se;X@^_c;F4qtD>A_~J)JF*'
        '8q2bIaXcdC4#`MJ@l}JTW^$f>Ysb1eeAt{!yS58$n6zMO4vQ_1-d<~WoMp4!*-2&4Qd8sEs8-t-7(W(guPuw{#i68?QBJxuu|i59H0%SQzR>8N%f^6ygL!1U'
        'Fg#_BjOSB(LfxaO#`!Q<&Uc8z7pAh>Imk!Fv9v!8P0VsJBXe?kUNo{a^VE3Zk&UVY*|D(Ox->2ea4f;ci^Mq6N2g}A5lEGlQHHmYGM=kcaa$OKN4aK0^GwEB'
        '+L^q+oLfS}7h{8DZ+|xxa5FJX_sO!|IO9{z_){~!)QlfB@}Wu(T={`7KcMo1P<{Yv=E+Q5VWzS$Q(Ks+F3i*yW-1IbHHMig!%UrVrp`Dk-<dk&Or3G2&SN8a'
        'yb_zO;7!3fJydl^PISa?-r6ZRwlUu)Q=yC(%6`SjV&<2|C(0>p6)LUBSTj9iwk5_}Ha>YWS_kkv(t=T;Fh-6DWY(mAJiXA~-c6fRDO@4Jx%QLka7`#%mneQc'
        '+>SDO&o#9{S+rUihmNqgz+5)eGmT4Bb)s~y-S6k(Q%RxOg*Sz^_Pg6{ChyTgPsEVuv9Oz?hNn+vX6J6+c1b#Gr_4dTgl7zL*dTt7A?{C%IC5hRd(fc3p|+ml'
        'h-+g65O6_zbh;MAb)td`TnURtTkX7Cd&vDVXnh0uYD0c<#I;V0Q4~Tzrc6`h$}!;9dTmH+WGgp-_H_WxJ}o%VCQ#6pu(1BLo_H^V)HisqGTwM{yUk*P&RFlQ'
        'N3?9YMFA%d$~z25o|6<dEu5m+Mmjihj^Wl^8E4nuZi6LI`UdgUM!dM__}T0>O4w>+PG`4Fdx(>|@y?M(CUoV1g<cD*n}o+5FhnHVj+_r>{UJBY;PnmUs||T^'
        'Bg1E#f^mtmN;7Yh(?J^_pMi1SDhob%uS;8yP7QLG1m(G7I<AHdYW*i*N@(6CTHgS^%7DYky)(eXkpUGPSpHX$jUtW!MggG<5TGvO4H$BC;EX}^=-7H&f6)Ch'
        'Xnh0v%7eauTdvtjbJiN8Jpx%5pJ^rX?8h;;BDvsQP0J~PLLd!XT|!UmZ@vL6gWNZeuQufF<ddzGSOg4ClhsP2i8H%1s1TgupWw0B#?zZ^^`8ARBlAYV8uDw8'
        'xLXFTZxCN;#Ea($J`>{3CFFHbPHSZ`1RVh!61Lr}W82PJMWnG7QkSisTFlE}g7w8iMQb_@qn1GG8^Bi@@RR#z!6fW+p(P*4`6$|!nUuUUjvXVbO4A>wg|<mh'
        'X_rm2l2W#~BYiF54$C0)4csdXw>>f3<P(MLjG;qoQAa0VAYqt|cZxkX?iX6svW@~eQP#)_{-BAgd=Kn+D&cu|_<V!-Y9o#(M%=r^S+BHqXq+i6PmB>q?;U$%'
        '=#}?|>e=)J-0=cgwi=Cg!E3wzyPj|vtiC~fr4c_l;Gi_SWyWjc<OqU^?p&6bOMu48j0d}LP|sQ^*u)YbC{*B`MO=TsY#F4!L436lhm-Gzup#jtZ2)IoV7|oo'
        '>}m)O6+3S#7&6M*Iv}ScILpo%k1JMNcMr_HfLQ{qZxCN?#DPxkp1Fj;GD`-}tnFNgyJyA)^wtE+(0hWq+%rUNd@xQsXVv<fZY4bL60dI{UvbD!PV7M?=-BO1'
        's4Z$=;h?coWW1aWK&ykTX`)q2L`WpAf<<xE?t#sXb{WLJfqb<g$CLYLR*WJ!rl1TcHsRt&kpiKdQvk0ms9@?b-pH7sfDJdWfy_N{5DAw->l?sV8t?^XVL+ne'
        'GG8O9phIbs!I;%$f<`NAoCHEgQ_oDROKec=p9PfABmwV%U5&U5R^MR0;+Vq%yPhaPW0duz7*AKRF#@zVO#Tvb-va>FwCf4kHB;m~DCFv_|HcS#%b@lR<f{!i'
        'EfO3=n9^BPViv{cTCGDv-dk<Z1++DV263n<aL*)zrAgtngqxPZ=^MCL7w&~(L=XjFuM30Knr!^|ks&bTv_r6*ytL!!)FK9G{wG`bVGB}uT6@6F64-nL_(}r~'
        'C*QhkePXiBOkVC51648mV%bph!660hsHWK$$L^Q|=VXT^*n8j<v04J9Z}47aykUW8jh6i_n}zQ3L|#<{;k9HfTT2!&5JO*+(Z)Sfv+KyHlV&e+{UO)O;PegT'
        'D-QVr@jwDYt^!C%9SG6g5SV~PkfT4w63e?5ydlVif=+vKfSzs4dw|xL!Ri~pSJ_UFFOtgL9hE`0O`?KjnpP}C_I6?utCWD#q|q1vaHVZV(_nro-sPLo3W)1Z'
        'jq3%7<c-#fWXr~<Z+C(dAdZ!Y7x#TcAun9gIv4Z1ym6UM47lc|n#=-s7<7mN9uic6y>$!5^7vhObHefwXBIM=h-`MYbo~*h1<x4HL!2OCQ_Lf<?G{YTF9S%>'
        'DTxkXtkJ%5-euW%Q(}zO#B5`fXTn)~xWl4W`dqwyLe7RP&;qLBt>06KvvNDu|3FBDzBa@icS^2=VXwlWT7Sqti!%-<#T<f7EDw%suUQ_aNyXMrxLZi{UH0FI'
        't-OF(6XsUBrz0068i;43V*N3P1t;9*K~65wK45<3h(R4i+*m93AF-H$t>yX<w{mlXw_Yo!(1rC!d@1)QXqU)*hS8bFL*y$WdS%wUCTn;YpnA4J*u=;VCubx?'
        'C_4|ZiKbuekC*SrF0P9+Sz6h{DiI=zWI0(kL**4Cu0W2a*(!Uzti&-rr^PYHL{{b5(qs>f>l^Osc@$Hv<@QrSFHTY1H7!S2!a|Bs31b;R6bDIDi0il~)^3zZ'
        '7*ftqJ%P5fQ2yR(PYgWi%?!*UtiAz!r7tr)Ij1w=K{+0o9gmT0kjDYH?5}H&Udg7Xa=^S(<8+-cpIb{-1J_lvS+VY<u9tF0tx2p6S|Ta4-NvSP+;Z~<WwZx5'
        'KrTzv^(eU`t|&Q0L=3&ztdB3U<B1XXpaL7>jHG5@D*(5$DGIa#*;iN-;LI^jTf?4WunzQQOJn8Y_&ipJL>Z^NVf7)$|CtI}*UB>$Xu0q(kgko^nT4|X7cVz5'
        'g>`53&*G4qMJ}S&hDS%Oo!tFuE0mmq3R+pG&>BU)o+$dDfV8*DAd>TbbMMtc>*E{5S2_j^E?}*jL?Z}}+R0tC6?>leJy_?hu`W0db<sMP@0HSsfjcLyJ*|HR'
        '|7?L6FoxLcAz2S~fb64H%(D`Y_lC_kBeoM;Q1xgzvfbvL#sG4()NM|iEi~yy2@|Enr#HZwtaKc3rUB+uvFfdJ9_s;Ib1lFjS4MMUvzc_OJa0Ci)tRgFaOIjU'
        'ab3ac!62K+mK`LrSlb+oCB+T{86L`+mk8J1T3<@UMwOu4@a#PxP^bvsM-tr{0Lf}+sII%Ht!#u5gMws6cw@RPw0U_0_&VM;KabSqt~g}_)1?u@tT5HZpz{*h'
        '%gQRHt&7wdXCs$l8@ASEbXj{_-7E_EJRQeG?*G&ZgJ&!&Cf!)AmG<DlK?vnFj8oHbVjn>p(R3fQS$|7?DN}A6z}NDw(s`^-Nnk(6XmNCzx6xJYdO~Y0Tgb?x'
        'y{c_uJpd|gB^Eq#|1=v@T`zJwExX|gof8Kauwu28#1EH_!H_y4UC(J^1t{S`16P>I#%x%<2^+xgu}jCR#_@Tq9ukS=B`1Yl(7s|EcPwhMjxBbO%V}$~)#a$8'
        'A>#?yX#mh0TYaHh$4$bTL%}%;AomT&V?-!}nhiGz1*5!zdbAw0M0m37MtbA)<}h*7FLGf9%B{30ch`Zdu-gJj9DNcCS)s29ZQ}9`cS<9>?be^t{i0*|971R1'
        ')`15^B?rf|yUr^1v4$Wa*JU>x8_G2;lyY4yIIf6tYP0)g!H7R0(TuXyUOQl;tV+E}d^QRAW4*2|z;+-fTPk^I0cY)I&1{jqFB`yDdJiiu#OcnX0d0(v@DLT0'
        'PCRroor=N4gSoGb(!FLYLdoR5F8d1i=INtF;`W8avW@OpeKmlxp+d_8T4$V**bLyEtLc_Ai3I}0&bX8N&Ni!Ni|kZ)68$0AY=?of5I<E4i9!G?$CETDa`lAJ'
        '4+)5O$UZo0y7z>et?CQWx|0|%GS3D<Hn3G}VpUoNnUXW?!J#vC(YkEFV_N6#X?Yyl*y;=ExK5ZMy(ME*U_CZ*6?g0l$(aCd8<g*-I5icQ*#M_`Okpq5-vbB7'
        'X&JWq2JqEhCJiShbtmDojgyEA!SFy`F{AEnc3qC#LnFJyZC$J`yPOzoZ-aHth4o)24U5M8nXBeDA=#)7Vi(Cy^thS_am^fCcZw8hsz=Qw%#=g$WMzeZvrxLo'
        'oSUOWWebla(YqYlihFPj3G=%E*$hZs_uznLyHR1b4`LIabD=Gb4igJ<OR0D4_c*K|b&~K(!FXjg*0uG;CY*r1agwDw#a8>;Q@UBgq8V#=kdR(p;$>;ZGp^x='
        'ybcoZO`Ks0HEFokJf>);oMTIZHp^y<981^$zS3uiPrmcT$>Dp&FoKe6>Rfz+)$`b`G_xt2Zd8`_X>vM`IjD?;Ty{aP{l*uwj6KVu;##3xngD^}FjXqfLJs1<'
        'u{&&P)9@gtSxG`|dvy=&Sq{sH>E*RJ+F(g3ak`>94vC!7W~EYc@YMKvuDb%61(NuoS(s3!_01~Eg7Yt40{&PJD6=ry#iM%hJ5B8Ua!SJBpe|Y$6_-!}OiEgX'
        'm0l~&e|dEH9fQ4-_WGRS>vtu>ez7AwcF^h!@(L7B3ho?aYL9n$hQL*oUffK#Q0Zpzwio$kq0(XT(veP~?Uj<(?i6sZY<n>%{*v16|2lhJ`24*N7stK0uVqPn'
        'zOwY<#@Hpby%KjYwc`HyC2vo<Rc0D^eG0%=iawkM@YRhss!p~8I)&1!d%df3gue^p44!Z&!F1b|It8Vx9%w?HbVuP7G`>>wXzB!>+$prZns3}`@C_|-r1>0{'
        'CDE#nbDyK}P^(d2^njNn`s&h8!>q3C^q%S*;^{O>ukQ5T)=GDVPJ!#Iok?9Q;Xti3D1>#E?oY$Kq9uBhpM!9;s&fv5e4VohWNNi<!YN3;TH)^k-{`+~+j0)q'
        '>smc|qFS*xxZ>00pJVb4=TlB;0i(a2c3Qo5w{i_*zt=t6I@=yEe-$L#I(IJJ9;7?+@uP*clyv7{dsyG6o-Vd!w{<CdI$t24x!lR)Mq|3yH5#A_e-<J@G#a+_'
        'r!V|j*wEZ)_~Kh%EQs9XuWB(&f3ZdRz6%Uqj=TgTyEDiZa^2$oJq$|%+DbAxD_5AQ;Y0|-ID?9;(-LM-SzU-0%!w=vPs?UkMR<#x))lS-l0-hQ6Ugn2$||`h'
        'gbMenaUy4i6}MI@Y`qB{%60O?oHPYPK3D*W4sS|{h9bzKt{7#lLt6~MA!2g*LMC}sltohH)ILno#QRo6)LI$vXpA>X?s+y9q9zPryw=Vc6PGl~DPQe<7SY#x'
        'rK6&D9)gpz2El058l$4d>?(9i$jC9i=%TWgqjFqjt(-+DUdA;oYikKC<DxjJ)=^n&g$}jlq+Fs>+C+uzFgQ8LA?RtN^^~xept2<;1wT(`b@8n!e(Q>VQt8hk'
        '22{){s1vL3u+I?di1Ca!8Y+fFmo$D9OUefB!CvBdd$e&C_L4}>k&D8IV*R#so|Dzed(wgRK%!oh5*am&B<%x(%+$h3O^K|w+%OT>Sgz<rxh}OBidOo<uyIzg'
        'a-u=ceQSn$2#2BR71Ng??wzv5q*NRYMc^C|tCw80J=;OUQ2z`vMFo}<GM5paNY96OXwXb=-e`%sN-7SBv0h^C^ZSrR{)r=^H3XKi*O=X{K~Y3dHonWoHAa?s'
        'L&qU;z&!*=La#a>TpSXQ8X*LbGd0E-8-+v;v49OiWVRR_YJvz;DRE(_gO$((I*N!_7`Pa@S48%EQXCO0yZae7OA4HY<&r_M6Bfs(Qd6Orw!~#66m0QZSEK^x'
        'Pptc97>htIsSC2d(rNJJK0S>1>_IMRQidhSfR(zV9$m%em6E=pv+E8^iOf*-<??cV?*y<?`?vIXU^Wu;CXn2F9qq7eMtG|OkA|K|&6o;$sEN`n<nHghDamWg'
        ';b_;WRy@iP$mzebdbnX}TB%GyNMh-oaOfVj35g9LvaA?{WfLJ6vyoFM-Z8l%lZf#yDrY1nSc$|VLh@zy9LiZ6rZOYfRBI^RkU5dF7;Frx+|a;;WhpLdC($f;'
        '(B-kg&sso3Q8S=y+5m&EtSJT>oX8p-u?^)=X_Wf`O4jN~*lbY9K^-0=Bz6k=<!WomUcq9WN`z9fxIz)d5=8}jVvR&MipA?4voWy@czi1f6Nh6FcU$gF7MNq%'
        '-YX^2G*mY>+jzj@AwVmOCG5;lCnemw5|J}QsuCyxhCC~FB9BI_-(0D3qA>$-c^V9ll3JI%kF8*bMx_j(9)W!U&mHhYx-=A!7zJK}VsZB%AD0ggQI5M1a}9SR'
        'Gs85weB{1wU^9bT&&tHcX;eU3bB`9Q8x`_k>?=gXqbHLQ8&JxJvIYz##IiBOFEc%{2IC?!fFOevvH2~VOk)~Qa)Hkt?3_<WH_MM#qPKRt{lWB|^WztpcqdyG'
        'CocxQR;Pb1?M>}xpLsRjn>pTbI(av>eGwoTtJBtYt9Q2BY3}#h+v(I6RBp%9{|~r#U;+'
    ),
    'instances/I008/008_medium_3.json': (
        'c-rk<TaO#pk$zub{{t~V02`1yr>f31z&-@dVmH`J7Pj{(@DkKakHlz(9FrW|TE~Fw*oo{oD<zJd#8zTB$i|L0ksahFU-Pg(Wi_MGQ~ttMb@SHUhqO2n)fo=+'
        '5Nn#<=TcwQcdE{%&NF}eH;u-|Uaxz0C*5ssrTxubdvDP0b~e7$ct(Dk`gL$|FXhJ@H*fsn_K*K~c>NEz-?(yk?W4m#{psN9<-^y0fB4!5NAJ9FaQO#~2OfK>'
        '`%r(-I+r#c9dtL(xB7$jX5(MJ`p^IN;KrF!sh!qtR_ehgA0A$M=inD_9DH)+=(!&r{rT#xPrrZb<7-FPKRdeq_U#{Czy0$ck3a5m8+Y6P*^-tvyJx?VZVuW{'
        'X2l#{yL9lum4jDaKfLtu;kCC8uf2JA`Rd`dU;pKkR}Nlz@$kF+k2fBG2OGD3{p*`IF6I5;M+a|xbnER)T-V|2pB{Ytk^E!$+2x~`pTG6|hX>a`y#1XkhcCZ&'
        '^oJMz^2tjFKX~QflXvom#rNNQ0Q1s6dSz7l<pY+|Pu{=z*-wxD@H&4i^<8~o`0&PeZ@uvX_x9+sSMwtN@6vOJ*WNq)`0b-V{_gg*ONYOGo?kfp)~{}T`o`#m'
        '=MS#E%aXcz<Gq_VeslQxZ}OtJqOEqnx1ZtH=x?T-R<GUdbA?>V!S$cr`mYaik=}mm9TqhgGnVI8y4miFET800T8vAdW%>2|NB;R@v-PD0_qTQU<M$7){xa_{'
        'SEn8VmTOUzFO3T2@AjMRFEw)cwYd}1GCcg?_Xi*Tj?2guXKpdu|Iu$g(>inES#Ctu)4p`*wQnE1`rHMP1UKyFjh97Ae|U~75X}Dkvs)kkW?1M1i0ML~;zBP('
        '3Y21s;{Ti?^AaB)iSj~vu{jcFQHs*kSKqt&(VN`htU$s1_N6y&Klf^e(aX7Ha_Q!>nrg3nef5Q0n8O#@RzCQC^~I|%Ol!qZ!G8bFt(Sgv^r!c4{qVPkuYY*>'
        '_T}Oi<982UeD3J_jlAf*`z(#4pZ`xTkaA~tTkTGBlRG--@xKPe{^n>LT)%wy+z)Pj^vlDazQu}v`2H1E+q@e&Vh1n&_e1iZ?|k%kH$Qvx*2h2jVqWib14pJd'
        'DJCoX=8f+i{qe=4KYwS2%%)9u{3%PEznHXud7@a@P`VYlawD#={N82T85eeN<-NmeFXh#XhJW(T;Y;7+*YZm8f(syun8#mpl?PW}DWP@yTkjrR{x+BN#bNWW'
        'ynpnqPvzCD_Nmft|NMnp*MBsT3HKyx`nV_g3#?hUe{!`9-F7?O*=p{#_V(JHa}&1bU)r6${Xui9HE1>aLaezSkALSkI_co4Ztp^KuhnDr9;7{aVIwD(!|%R&'
        '_|o?et~}3HJ!va{wAt+sN?+uB7I}9o-EDQYN^cJhCR2{sH)HN=j=3)%t|sC=xc<h?4__*Lw%grGcgpR0_w9q9u_?TJ@Y_qnnnqtdI}!ino93X~%;Z@X)Hnb2'
        'n~evCHv8HK4@%ip*(IHQ9tOD?{X)aO`DOlA6l(s5t=?woyMN;EzV?-a_s3OMq$wYsO?%DmHXH9QOQ1bymur7iYR`l=DrP6`JP;G|gM|;z?r)t-2l9SdvdNcY'
        'Qq1*i(A(b}?Dx`&rioa-{`jo^=fCnN?X5En@lVb)Hd}kG&Gz78Q}pfGLeoT4Gt0_<<f68F-CZuMJ1Oc+<LrK$jYUf2UwW-hf3MpcL~6(-J*=cE_VLeLO}E!R'
        '*Y2EYa1RFUPUgv+X*{vt>I}HXVyR<E56g{UFcyNiRjsq_ovhjXrVQp=&Af9{4~CL^HipR9pAzNR>vmEm_L&+ktT^TW%oT1j5o4i$(}UXFVur0w3K$oQnsTJ('
        'x1|VU<9~nDD6_Q;VMR|M_rjvOy~jZ8aEtcXtoA$Yyuk6-T<loT`9HG%<U)_r=`&;3Y}zN^c=Tdta6T1xdN<u_@9#Ev*iC!foYqcbyO*}logXxY<&C|&iM8*v'
        'I~SyIP-^V@W%k$I?`@`q@>@GQ7aQl&PTFe?(yfMwzOmWu_O?V>CuEUZXkq-AR5$t!%|yH8Sr$qZoCW^jYnee5#Q&9vZ4{nACfN1QxA%5gHye*}|M{(*!YdE+'
        'sMXzRZ)G1h9!^C{V+<ajG-tX?RqAO%v5}32!Nh6h&P+dh2$F!42algAmx7g2C^6`;T#7Zp&nt%_tufyEVmZjI!MW|xk#fLcr9H-xo>z{EwZ{cpZjU2N^UAT2'
        'aulJjNZD(cSB|TcqZ8mx6w6VG*K@_}W5sBL6)~&1tqGN4AaS8A9Z1L<JFgs2k%EvLRBjIegt-O9v^kidD;*2Y%q<8b1(8FjN@#x1DAF^pv5Xf1&F@%Dp~(=H'
        '+XKPQRcJ6V=zZ|z7HNX{60)(Lg^Gna@bk-Yk#cNM6%jdQ=Zo4$xg)r8LDq-)1%(Ki*$O3MVin9M#h6-aXDim~K8J-6BA_YlD>S5yohxj_SV4-ah8AEhfnbcN'
        'AyCEimG^Ur5p_gH2B9+kXzS(|6s2mccFid_jatM#91q~lR=?jq*O4)}G;|J!@=}eX5%o;<A;un3?4gc5G#fMeKJ7q6TVrFzx!6M=dl+I5nXhLwXNKPrms3<w'
        '5S0`}MFmk=F~!B6Mg;*;Nidbn=wH<7iuW!mIi`fz)40k+C4o^%U{n%VP@A%UKJsrzF7w2{-D&p+)6Vq9Ka9QPv#mb=KleRzmpK-Dy1mPBN-{NRBVRRlhmP^I'
        '|NBU{wN-FoA8ECVKJBAvE9SyVrA-cJp5%yR(B4g(=h>Std$U>TdGI)BbvD!Hh26#%8&*|oti0q^r4^NTrerxq6;CvGo9%DJTSDUyWV&iF#m9MNRw*?LpK&{O'
        'TZ3NvX=&QSt)0#NoeYrue!Fw7@sBK<9{($CY<GLR{8O?q6@FDGrbe;X=CnRH^Y<jO*%P>PPGLuN)RJD>=eRqSwzMRE&L>r-HD|Avay{u*C+(N<NuSuyX`v}E'
        'b^C28zce#9o<@^;StP2c)amv%$L%73uXZ+jDQiW)A=);c$7r0r$lrZoO6#93Ofw8x+uO}-CU;K7g3!#0A4#|NH@Vtgy4husUu=jzO0`t1Hliz|PfBv>rM>R{'
        'U`~7HHRta;*;+<}BlEN;!@!ell&!(}SrQPlZ1$gO4>r%wsnO4=@zLyKu5!?Aw4P+0mIgGW+-Ubpy4>Gq40uS$=WiwoH|TacVrT_rVvUbmmP#OESt?PcYFYdg'
        'BVat->@@ezw`Y~FC|&_ZD}ZPPn{z8L@d_YXfilq=T61gg3)O(LAls}^+!PE`(;kx=CKXT0r&6hpJ=~Ns&4gU`n-_9rpMJF06S}{UP3R<Qiqc~9=Oa?<_O^t>'
        'G8Ziyz8>LMySqCV8~t>L)tFgRra&9H6W1tAOb<VvnzNi&!j$(FEoL;^nd^5}(!Y1wLeX55@OrO(c0U_d)4@||+TmU{xF(ssip*_I&t!|F#<FZ)7>|g#Z#xoF'
        'e8J$EO3Bl|nz5}8A2ug5uI)k}COw#%zGBa#x7*qo7ujrgwo)0i)YN!3YSrd>#*f9>Ys>n1aVTkJl#^~vypR$I4f7DFFEqN_*%;7oFprGags0q*@l<M0sCzWa'
        'I3EVX<qmQ9!c<XP`}wFimiFhNiCHOn<W5dciAGjso*Az>vQxD$n-z9i7squ0jwSeHkr+qzXjR1;!K<<{%J5b)#_gFVZVH3&sMKs|t`wZTTPgd?xhFLIVeF9X'
        '?(L)kZYG9loh<u}m6)m$PgP>6N*pzcp-K;I`GG4x@Z|@g`~XztNu{k&X)IJ)3zg<VrM*yTFjQI$l_o=_%~)wOR^?l1GgjJ+l{Sx^<nbbGws<!M=k!q39R<;m'
        'xOro%5ZK1zz08C%UMR;EBac~>(k1Af(#`-`6$&%18{)fV!&5NYc@1a~tw$&f{v-aVdh}1G=i8e*X>;lgTX<o+{d7894a!y|ieC>mqKtm`i3y~P1LWoc6=u>R'
        'etKqbiJJXVy4&vebLpvMdR}Iu@JqoR=yx~U%-y3Uo`@gOV_7#x9Z#Rmyw07x@A7KZO_>L{{(QvOfS)eF?ZSX-n*=mLBPj5JQH=ubJgN{B8AV{JFqeDZ0C(&L'
        'dmn(npx4%!l?U7|gVNW4pJ>1rw{Q#@r5j_xTaCt;DB{|C0LPqawO0I^tpjqMkdV43jV@U7wECoOmq6-k$WJ)rVPVKgCB_?vOxX??ONb(FRB)E#PZJE1GguGc'
        '#yfAkGSXCXcI5#N%b@i&;3pYyT-<RZpAb834ni;hU~Lp|W>D+3A!3d27V5y;Bu;y<%7uW|^1oLeZ`8|R^flfm81Ld%g*%&j@v<>9h%2ORKpzJ@aAc;lnGY@g'
        'TRl@Rp1jsPo`6&Ay{$gpY8iyS#`^^0UEKO~r%{<PUI)*T6w+2RqB3St4OS~l09rvkE}JHDPCIL?SGf8fTM5p4#OQ0pPc-7iZIgHEw0Q^Kkzq#&QODO$tY&r4'
        '#sqC-@j}<*wRuv`1ILd54E-sXccEpl`Wo>QjW{lD<6b4i5F)cSGF?K<Z-ay=C?wAjoVLo>GPMerC<6$ZeBcH%yRW|IM$2IJHR2~4@nbBKvQuWrdP}I3WAcuZ'
        'x)46|sUgxb{ZR+vHc{-a84TJhb{-w9Jm7j6oW2J9Bm)k9VZZ|>h5}i3*uX=u5T$gZkr18oiWH&swQxEm-m9QEhUBJTSba(_!Fg{eeGT}D1{@a#9CS#W^<cn+'
        'z<e14923o&K*sYc0p-;?07q_yHOOESw}N%_6wI(LgVWcDpKQbzUn6xcA*(1jj(M21Lp(4;A2>E+jZg^Su^v)~#40WOFjzr@vicOTdRPLhuMt1th%XMgfg}VD'
        'bd&<GO)*{1BsTNb8t08-$IY?Kbv-+lWe<e1Mj?+wJjkp*t1pGt*NC5J#BuR+M?PUedk%X*W>~C?uc81Earj0gizv>8dU!oS)=MH8TS$|F)n6+`SO%}JF+bs$'
        'FCL*0^Cc)B7)wO<;zE3y6}{nD4m~-gnB?nOEVag3#@ZMncH&l_*!?nieGT|Y1{@X#94sWtDDNb1q&KFR^JP2<W4#6@b+pE-0JR)1#4PuxB?uIF{6TXH_CqX#'
        ')7OZfY{VB|EM=jv{4}$r@;ZPw@tw<Fd#9Xp;FX8qY(4Rr94WLMO<Hv1-0HJBErZq9h@WW0&ElkP5;7WfFyug!jb{l!V}jCPyqqo!wM@WZLW+Q#&T@emz50Qf'
        'SpuW4;Xc7|<KpJ+lHfvcN>)-N&CiSk0qm{?IejQWnPO>EJ##M*n9fD_*uezyZuRG0%n~SljrmE(92TErMazU~RTi1~;LyY;Sv7f0nov8-V?aHaQxY`e?Ikqx'
        '+IYYE`F;SGLGEkJPdMhFjxh<N6K5Q|Z$VBY8MM(!7{}6Pov>CLj^tcjvoH>bBS{;)1dCzyAy><w_BG@u8}h}E8fvh@m$G@8BQS(mlqPR5p|bBrXvo%cL;(|{'
        'fnk;tQ=V}3k0`ihaQYhV6Abs_ZW~cTR$F5=nBX+dNa$rOGpJ=I<v6W)_0)Y_Dpg7|m1~P6o2lUxcx`40e7;8fWFx-#ItmiUU7)NLAQ4LL*bs6`yjIMo9-MHx'
        'w)KQ&Ix!ZkTyJO4qhEbihh?z(8u1f-vNR63+}JTIDnm?UFQe7kIt1fmlP@|6a&lK2$qMA{Ois7zbMY=;h*m(HK6m=XdiESmAXY!C?;tZLEC4yqguJ*#B#ODR'
        'cMAGFUQO|fB93Gd?RZqQ9yMtlT^kQf0s$n8IR;10Q%#7wL|IMV8>Jm7BDeC0`(vi&oP#(y+4hgxNIH-ZGjK48r0fimD*zzi%$#1!#v3Fp3AdM+YCPS+QR0&h'
        'cQ|e&K9|$kQCG%jg<5+R-QdQQPRK#JRe@DQDPJF@hXB^1a?C{~DX%2rcQU&Q3zNEK#x|OX(vc0N5qf0ga`m)_U^E8p{LBML%ZA*u+mpqS>~AO^)ao1g9qek<'
        '3mdsJi6t^NJ3CGUF-M(;Pj=8XS_)pV!MmCuHwh~!OP9IE8(An{dB|}o+nz$=6nc)&oVFM!#MAx|dh$xrY&!>XNT8mbPk~1uWH*x?3TF0T)*BmVu8x;)#-7Gp'
        '=u+4k6d(_ki1EE{$Rjz&;})&VdChd-%4Qt1bbmJ+VYC(%B}qF)0q^ax6g}I}&F8{ioCCaf+>T2ybPNd_u1L}u&9*-4J{;L>1P;)+0Ls^N9S%EgPO*LxvZcGV'
        'l^<*0(;Dy<yz*)et)or6XTTkLiOg+0WdM;??6_GTLyd8YTs^Fgteh%<2Twr38l~5)evBQhB%>pbi*iGuL3BPolpAEzk^~KqZI*HMSUJ~@z)g`!Uk#_=GQ*|p'
        'XI(?Snych<n4RQ&c<?+{199{{<DxV2=pBKw8rW6#p)O+AMiGY>tfCr~R&LdaeHnKWQ%IDYK|uD*99bQ=ammANjko-s4_Z-8DfO)mLCz98tMn;I<7bzUnstr$'
        'iFVfY;*@Tg(&aiS<%3*)6+cZZ(`~_ecI&}<<&o;*^nf8qsv-y48Ha05Kh}MvAz`pNJo9YGZblv$t9>xy-+4=5T|Fiq<f10oZ0DRk1qV{@AfemhNkOzu<Z{|9'
        '-3GgEI_|W|byKKh6`hn!u-B7MpLNnOyIA2Hw6M<mGc%dn97@-aFv(KTjtBDKjgHT_8KF?kq#uF~?5Ed5>6Bp5n!tDpRyIbgJf(wP#z{l%6VM!TIl0w}teG**'
        '>J{=R52#VLpwyF%*CmLcf&=iz@DQWd2Z}3Nv4;HAW_y~)>{jk~X3n-&A&YUwjGNbFEI8#1$zjC0h}}`}E=VpxROId2RX;}dWr=tU!@$7~%Mx*hiL->+P1h#K'
        '-Xn7Ln0O#B38#Q8dlP>3<MFVB`Ij}|f6bhJ+(Qa;IX!UH15PW=ysf>`Gt#nx%*jatc4d_^b#Xce;!Nutp;;%x%&K$xQv5cf6WKZDIU<)8@EI4}1rEmLJW4RY'
        'AsS#kx6QNL2po#DKY>u33_h(>tavQI*$YxZE*}Y!S6R<MoLQYUgN;iLf4Q0vcjQ4El!;bz3Z~qSKf^kQ)I}<2*!?!jdUUgvQIOvVaziZ1PUf0+!01FNR2mH`'
        'qb-Eh-v9$k*Z^Y;2ijV0`ZZckBE%Ct1vXyKY|7r9Bvq@)#F>Je1_aL@1)hRkZe}TYc-MfR=*zEQaZ-oGGlT(x@f>>T_)@9W-f6i@P`g0jsV-6n!#XL4XxLS^'
        't3RuL2X~|#=k_a`7-H*@lVuhyhIlw0G$MMkCV=A6ye3~=&O;i5Axo-%8m_q0%b0+130keZ0ok#LA#UWX4qAZ*?>q-awjR7Cl^nOy2Dx)h(>g`O%wT*TsbeCm'
        'C(2pl9N~;?`urngX)zt6Z5-4^>g=LhWG5Xhc&p5MtNO9#Uwq=p%VLx@sDqoaJ|4W1Y^)p*A-iw^>M?SUhSkopOTli1U32=ewyLiY|0|w=QOBNgn@8(9kwf83'
        '>sGP*He+d=J!Ae!1rE==bIR65>x8V5mTBD^3xq3A>uwoKrJjRrkn|7a9L_p*7B~d<UQVT<cUGC2Oq_yck^yCnI2G%a(y~gd0YBlSPRF(I`J4{QD5C=tc4b5G'
        'G^rC1hh|zkM5vF`y;hn+u$Eh~@~-+F%(&6<Ox(yu2j`4j2Rh5dIb^56T!0j?E)&;^oE)5C?K1@H(?`b{!$X3MH7Y=6Y<9<I0q*!`A|sbik*dp2_lCm+1)i)w'
        '1#{|Q37G<nWLyYZrm8i``J)+xE*Y6w$dYr#T3;KZ8^tQeTy6}2Uj2RQcaZaE@l5&_Wf8?AyJFUXiO#P=qO@nj*0Lz>O$fCdFboOT9~=ecjpF~%Iux%c#TxMw'
        'KHcVz?Y7OMb;pRKV?HKCr?iSssymbwGh)w95qVXcr_K(WMt%#8XXkC@_cY!?YzB*;GPIN^3r<TeAJ4Gb8D?%kVNijCBaYxK)MVx+$O?+=Y79QC52GCK$QeWK'
        'j3j#UpaMX20)`Q{9Gq!jH{Dm)tnM4)#!BuPaNJ7kPQwJu@%KE<BX*y#18gt=InQ8*xWn!UtW0NXl$}o&Ya@1XIwXIrBIW&wcG&ZOJU;x6(cVgXeSYKXccKdm'
        '9x8ugzttJ!4Jamh*xJt$@8Z2)wO6yMhr6$y77SabYA<Tck~%-L_Tss{`(FFq_Z^R4dvOl$ShX*j{_5UJ{x14nJR7?t+-LTk^nK|2Y=bY3@k=uJIec^Xy@v&-'
        'MW^-7)``5wI&H3)e&T*h-eIj;AMS_fXO8iK?nCE&t-#MDTkGzF<mb?xt5@&BePCO^M5DVKuD=H(9UY(Vtgh4O?ty1Z_43_ah#u{Iu=%jWVHWSgwe|PG#h5+J'
        'Qmu4X+_rtc)sCRfs6zYuQ2R{agR0ZFBwMG8fx1rTj;PL<LaSP55&Q{vtM5kVeXUeWSgT*Hq0S*5Yjtn#0rE9Zq1?rkt+BQ09oRa(dRyxZj-5YeTUx;AZ>F7A'
        'uic%whOyV{o^73NkJrBneQRxRr<;RxOFn+Qu$Gc;?Qag-`^>Y&zU;IvW>4n}<c{l|JZ?0mslL&$g}+?kuR<n}Msb>*zl6e{1-FU+)WtvT<geL6nEqme^5r?X'
        'bJ%N(a=Uo&#U^anJcpo?v?OwL2CY(|*uf1qJn0UomE<ropn@s(Y(wKPsf~33jklh-QdgAChRI9vfh0MO31poy6iO|E{3RrVk_ySoF)b{LY9pw;-2t_vRzj4M'
        'nx%q*9=6-sV4c=JSZ<mwy_5?e<a-&c0??ktFnK4gRuMU~0BvxFWHW@L;_l_Kpt*)1k_mFj9YTl+S`IHLWkHU28xeX`(%fUkl|cv^B=taC)D8fZoO^;`iWeqN'
        'B+VG0q*zzppfo)yX>H{)mEdeJidX||T-Jzk1-tC3;ty0@)(8re<EBd@9F5vd3400F3dIhUWR69dVDVR5G)Y@D9#>S#lH>v`Y_LE>)yLq1R-OeNTuF!!hUuIQ'
        'o1t8HVzkk^^b-2~CDui@e4|;LbkHUEF)xX2)frYL(hM3<Sx0jCy|Hrbs%G8Rviqa-k{e~TVnstqQ7b7+ODf`WZR3`Z%@S6#7L^IY(Xid#k=Nvc(jLm~4nwug'
        'b{>(GMv``AA(I_S+9<{BfGluhL-9`biKtmVXua{0|4`|&<_|?J$57<jO5(Pl4{=djZAAAq!^VbGu5Ku5!)R!fJC@i!ux$NyM8=jJapT!`QI#b$6g9s9*&$bS'
        '+B)arvgTiGP=V>s2V-qi*2XHvG-N4-nMV9_Ew<QDDE^6Np8ZnMV0CH0EsfmfZb#T03?^xYf#GK(Q^kBBqD4c*<P;NYtM^(Cf0kZCGaQDPLD{su3p_3oMOBTN'
        'fyWS5d4@u}QlB<xXs}xG7$O?NV{K(b*TaS@wo}V0%Of`HNO>S0DoDuAX7HHL)K0o=`gy}W4}Q*iRFX)}g%Blvr?T6)6j-_5JGg}`cGzMIGQ!GzQ`|2dl{B)i'
        'W8`j0$4)^pmEuIwgmRw^dl%9ttc-d?QL_*k2e~PQ8?7KJY2%6H-gkpWHWAynq_Z0iEK^=aq%JOLEu$uQVlRPBO-Cio93q#FvnaWLpiErS7}$+-UbsPSxLmHi'
        '(i{)CBz`Q~Cly6X#op-R%dYsRH^+2{S(i~xpMa7i=_=~%8U%52wIRo}=u1)t96DE$=$ij0$CI2d4-9JT5%U1!hzY`}GF~(s6d5g$8`jvvCJ5!1%&<B(cjU2N'
        'u0_W3IHZTwu{I))iD-it+b?x)sIr!_5k_(k@Tga+&YQ6|0&AIOn`U7g$0bJYG>`FY8r(UKFEAQcu#+ppyk%SE9ztByBnjnN$c}g{E8EXd)Z*kbac07HDqvL9'
        'TF!~eSZ2YJFT1EiQL|SnH&C;Pg4W{DL}ksxCO94%jhCBl%OT28)*J~j*Rd{n)+29xT-I{BjrGVf6LTkG=30uV&+c!XOGg*hk9S6H>~#Bs>8tF=KV&dXc0Nvi'
        '81!15{&w1%+`?1+X}r~Qyn}V}+thAIfMlH2a$~dAJKOCv_j>KkbZSd0_v6|B2akqp9{'
    ),
    'instances/I009/009_small_1.json': (
        'c-rk;TW=iKk$zub|3ia-0U4mi=YBD;4~DYX4fc}2@;(LLMsubqb~rcp^vLGQ0w`IIC0kk2RwUapV?#zZQoJ@LBfjWn`(b~|a)#tn{zB?>&-C=^IWsa9Q3KM{'
        'gE%;ssyg*m)u}q&ea`&--+A6#J8mu1!-iiAJJmR9CsC_8_q=z;^c8xOm39ctb6a=+u=~L`{mrj;udnqt?)Sg_wzqz<fAy>W)jK;kFZ3?H=N)_L)z<M&5}XRX'
        'lS!+(6m*iP>iyf#|Mi#8&dryoHiJe=wfFE|fAwbX57&DS*LKeRZs&*f?eE^*ez38#`Tfr3jotS*cR&3gpWFf&8_|CSMpD1E@awReM5j|S{f*V$oweTOYyH&+'
        '{f$rh8z1#AuJ<=S|I5S6y~}U*-+>?3kKt#%?ax2oy1SaK1DblD+~2;j3cUK)zUw`>Z+;A>UEF#5{Py{Kz0G^OZ>{y;zPj`Eg}*$!)O+u8@8Qj?(H{TNF_KZg'
        'e|bp#Vh^<R;q9&Of4}qfHJEJptzQ^4-hF5L`UP0+&i7X`692z?uD|hF|G|x&Z~nZyvD*LgJPhc+@u%(Yt`7&C?`_-yO>N!%Z0qh9{cB%jq<~Q^>crg?Kd(~_'
        'n?W44I=~Q^^fo`<{_i`PN_RiG391G%xjt)QHR>2$o`xv_;L-tI{wnK)?iD|H-h=f9{SR*U*8i9-7}%lX81!nZ^3sqf%<KBm^IoRE2o_P)VgJroy?cKK8kylt'
        'CA0XS9sf))zkC*iNLSi13%dH7-j#F9MiU^|*4?*_mcBj*3=C#Je7ybOiviIQ5JjS|0?}m$K|{t?|076d6ki^yayeY_hw8MoXhgm8+1CA!K;V?1!F+f1`tG?a'
        'DMoK+n#r`A>8c>FnZ14?Q|4eG_{yDk#|N%oC|bq9z`nY<ed$j--`?K--Ix7q_xd+3+B5R8y*JP8Y~IaCXUhj|?0ovanL^5oZ3I!%ufjr;7=9)8dNVY7n-}}%'
        '-rK(a$Nuj>0mJX#UIVkumXRUWd-H#en?G;e|A(#bKiYoq;d2?^qJTqJ8<9zAZ{7Xv&NpxF{P5NUofTa-p9&g>86ycGPT0f-+8xs?2(bqGy9K_J6YH&g*5A04'
        'u{Rd}@MizgZ(&%*BqMBrXw;m~29~|`%O$jS-?-Jg_#2?~+(7)b+dFT3XNIQS3)FT$y|BIc{zxaVl2r73CD{P5tlbaS%g`-GVZG)zf_6J<o*G4a=!u%`ZsOO1'
        'B=9>Xux56g_rr*0n7rDGm;H7SL-bC<*bJD<f=mCMEB#CF_SVjWSC3?cN!3;-Db2{@nPY4%Yy{0(Y4pHhQsZ#V$zz|N$G&X48mYIpd422NC2LxvRSWB7xo+L)'
        'eGIN}tM}#VfYWfs*^&B3bNr;`r}``_>h*tr-8(k$*{gS+HMGZdS7~-(8w4>rmSC^H0CSB&O`jOV)zZ9wfqB39S?_kva!i|M;zAhvtwnI&252BkqB8fBhI^{C'
        'A(?vEJmymJv)06gZtYZ<nDJ%JR$g#vF|)HI?pBj-9FAF<QOmDhp0xg~7p6qDdC%l0^IkP*2h}K9@r}KmwL~+jnn)|_1X7D}s{zDXBU1C;LN@|uF%+RE4w{{I'
        'D^467GEEPdjH^BG1~#oYIu$kNJy<~!HPcLH-g~7RG!x)xQ_VF!pzFXOSAt2af`zD_iVY*pW?u8N#T6O`nmg-4B+sXeakN{_5CZ!|3pY`*kpE0oZe^rKYkkE{'
        'Z7P|8)D;V3n^Yl@nl6hCqxXOBd*x_twlF&r$g(h}ZMOl4I!M$8x9T>dj9@++$mWX9ex!dgrMtuFnLITs=HzoHSDMLEXwvCUBdFIs*mc7gqzUTYVjM=NmJ)A3'
        'E>G@8&R&n2%Z4^ZdE%FPU#lBeLyJ0)Uhz(a%`gs<u;v-Xd(~Det{GDug^J8St=(h9ZP<s=$hJ&dT1Z%_0(AT$bq7oNKO1?5)&7z}uCo-i8(^8<OR#(xRkwzm'
        'fIX{Kk80^;??h;nlq2x+NSxx5#siO!Z6Q66(+bvnzSwjeS2QMg)b#RvnGA7}VTjpuP(>oHr_rHfbVvnLq04jx6LcCK=8{J$RbCgJDh+o?!v&UQDu@U^jgD~8'
        '5eTy~9n7$rMn^j6Xgn^DCezoYT-rfgl(np>oT_E*phFd<V|0iV)97I2T9~4;Oh{=~6vz?TbMNzmPA59mG!9g<`+*;pI1b%me!P*)O%T55zD{z~MUG7(H^J+j'
        'l(~zta5c(F?3@wA$xONEYF8s5>B48QAq+$6Fi4L=YCVF?xe&hR{wWX43qc3|2MN;%4V(XKQ3E!{N})<Hv;4*&78gVAi>;t$Ma>t3$PS|?!@w0a4O1WX&(p94'
        'CQ&2wmtX@a2hfyymaQZ~vl{x#4evQmpmC04gA^K*Vr&fIuGHlfzu`x}c1wa0a<JxhYsQNpgeJk0i_r*@IC{-Ub|R=(yY&>0ZU?F<@1H?6G5iX>#a7&auF70t'
        'yB{xvhI@UrXmoxy&g`XagLdXeq>}I5kS#-=7aCatldok-e9>^)aR_|ES~KjF;R#>qX0GI$L9I??=$9(Nylfk&1lcwnE-pfzXcX}CW;G7MC_0`owmfh47FJ;1'
        'GX<kRYo)bGu(;@_CkIm)V?KrPi(#!>1-5ZmZGp;HJY$ZAEw$M?Ol3Hwq?b61Tis-eJk!Ma$7XtV=0PSH#wPTg2A>R)rAZnvUg>vUjgsop6pm^N$CK$~V41YM'
        ';53-D5x_Haoy#xTa;FOzKp4&Hg^|G}t!C5snPp61@ovXL73^><R6%^)v!InYz&PPI{q|Bci9Vuk2E@q#I~i1`GT?3o*vSBKCx>7v2el^-WD;c6u?SayVYG?@'
        'hY{lueOjXW(h1+t<fGuy^_MeaFE+Jf6YZDNU|K<ikmfqC83r}TuuTk0^NMu$dJ%@U8c<(!!aA5SL`_q2ds*h;SqCA5$%Ptu8ihi};UqJxt~2{iDg8$?G9emB'
        'nYbQD3*B^Ag$gPRo3Kg`IGLTpQA`z2PE35vb?GnX8=@pdCAkl%&Wuqm_R`!}2aW!y!jG&qj8;%6m>}_pp-#+6`cbnMnoSE8_Oqc>)g{0W)EP(Sd5yi51Zl_#'
        'YojEj1cJwpWAu#IT1@wVjt6lhe+E&=M)J}<Hlcf1)lP?j1Kj}*&lE`2y4kLnYx_}Xl9UQlbK@nr;}q~re#Q+sRo6Tms|PDNFFXSLv>h0S{z%Z6HwsktMLtY4'
        'a#viO=-}Mif`>HIjoC#Pp)uMoWNFZ#BTq*f?RsdSO_flz$a2y+Rt5}9fKmf3H?VR8FE@yCgDf|wa)T~6<oR`e$ekXJ78Xzp&8=aj<0x+CYF6<wCegrRQa31P'
        '(ZdAMIIpTOMm6Z05yT}gR_b#mRY{|<U`SFdgrq_WD3+~5^MSjJ=dY*3rKnmD{lW-h4Oom`3kQd78S2*T!E?T0Kd(q3xB{~g6e&TqeR5w;OH&K0pvi;6M%3wK'
        '%7X<K$5}nr?$>EmBM4Q)6Ew%R8H29<;ljh$(j=>%t=$YA-<7A}Egy+DKEnGag*V$X-dvcoHjW786#if*+?p|r6qSSv_%jo<!7R1Vl7pCtNp7939Zs~_K1A~)'
        'v=1)Y>TzN@=2&S=l)y}C>5k=;E5Q_JQfN$xo>43(L@FvY(S%?v4n5v#A7c3t-Uk_PjP?vT78Q*cgCL27<WdppM4Tur8B&VEP%W&dE>8_{Qh{I&38Us1VaOV-'
        'he(GL@)Dp=CZ-=je!w9odxo5d3V~dV2!S<#$=!%EDv_oVg1V+e@|mP<w4y0hP(DIfry6#kLk~FFkFb6O_(29-?>%pm70w_HLRv5^2zQrd&><1!SRetg+k>87'
        '-X<uf6br@#0Rt>q-C+b=??XgC0{lP&F7}?aAwV2aq@>c6N#u&?xFR){SYe7eBz9EMSpW|CB_^B!>WU$PI6M4Fo7jhtegyb|2An?z;1x|60yLSzkh2MQ(uNg5'
        'LTGdHA_SywGdX?15Y&}GL=yO?nfeJp&i5s#A3=VgA*XwWTtGe~C81bDU?<oa)RBf%32{i8D4NaF6J1dpa|Pv?!jj^{pR&<?2<S&pA5f_G{>}rIvH}=lK$1g+'
        'Be5%xlZxh?Ly|-Y6lR)}nH;H#3fJ1a_JF9MAnoBlQQe0qeuVcyeh%&q<>sBi32<vwfyk(YW<+9)mFtxzbC5{{RBBQp#hBz`0^9^W67SOY7#864k<Uyt(@YAa'
        '2-Jl?25`Iw#K}a&?f1}~kR$P9F@M5on%XPiic}D6%&;p;%FL56C*aTldneWA5FHaCX9YMDm?{NzH$fmWKlFgB$2@MC0yu;62BI}oHx#0^l<sUz2$RSmrHMwy'
        '%Vz^Pt`LqCM05-_A%t~|4?W`gaUYURfn1m`USMkkA0`kenRagB3=yg!4ltx3OV@H%kSl~CLsyVc2!_y4z{!8agK)N2$T>C7JUK;#P(`tFB937M!UVjWQ-}w%'
        '0$hM&L)M6d#7uK`=<z1|@v4iiFoLK=gkc0*r2AELN~n-TQAs%xthCuby;of{rU=}d3e36s3B2i|_TjPU5#WdN)u!?%`NcO~SOrP06^A4oHb!K>2s(lsdYD$`'
        '06mTF6A<T*L|ptWC+M08B$YyvN!UN+6RpMB<e1JMiMf63H}gdO5pO;~(reN(B_SQ3fH%}`=JiH!Z>Wv1n9++5oFLf7AyGG{K<wzfhsXH>;Rx<oz+L);H2rk^'
        '$$dm>C+@>9($iN7tf}2F|9pJkj(dyT(JZ-Z{1muP)V%!#=3{Xue*<^%6u3{;Jeei#lFU-`PsQdZa#wPe+%=!6)uCD9ZXb6&?X^obOYZioD^Hud5VN#-Hq$t-'
        '*-UMIrjb_2nXY|$v?=9##mje`DPQ4+-K@SY{j+Wy9^9H^Xj#__7H_{fbJkv3JxDJlJ3C!Jk1Iy;A~9lJD~2asVrmI%T|`E*Z{8I}6f4aM#*!2JhRZpO(?Ogu'
        '$_U|<n(x^NpKv8wzI+ECF1chF3v<6IV-xt8;{~daHveI**wkC#p0q--eTOQMd)6pcDRU(#H6Jfgf*7pXz6^Da$V?v?Ypyt#NDG2B+mlKMj0oa@443H(5?s0&'
        'Q6XUvRG^A$EcE1?<#I2|Zvn@}>xt&-=7zb#bAZt;RO#hP<5%p>rPnksLRFX7n&Vx0Eu0s8qrO7Lh;fC;{2sL+UVu`w9Y@u$Pyxa^&i)lyU&Dg'
    ),
    'instances/I010/010_small_2.json': (
        'c-rk;>u(&#k^dgx{)Yhp12RC3`~5I*9}Fc(g5)j-%l9ep4Tifzal(Chc2_n}7C^~zEZNGDwj$Y<85=Tkk>c2tjQF9K?GO1=j=Lm3<zKk!ncdmx+1^#Ch+dGU'
        '1W1dX?yBngRaIB@^z@m3`H|<%wUXvSEvg6As9j0oRwr&Y=AQM=m}iBjot0Ju&2w9K|G4|!SN+W|cdxJYH}3bp{<^n*v48c8{?$7>H!t)qzT+Kx;pOJ>b|*X)'
        'c_%x~%2L?w#1-$~e*Vk<czSNWM70stQ>wj(_xh_hdw;y%d$_i9?)N+2t#5zx_V$B~oy~7|HgD{{ySe-Ed->od$XJj6J2a98&4u4Yl}>y*CDY$n?cG`HUB1>|'
        'ebC?dsK4<+|KfUo<I}%CyxhC|djBo>as3#6+S~s0)2+L!**u`B_tE|B8>_&pf9;#zgZt*kVA#c-H_vaMzt`KmxBJFg|IMpAUtak8!%Mw)F83bZ%o^?f9~>hY'
        '_4}8H)GzixOYh&_`t}byUtWX3hTr;yLF3)Gwy$4++3tLMB_r{FtLOR~pY$Kx*!k+OyBn+h&(A}L{%e2U{^t6y!};FEEzs1~-A}gee%8PCSw;#NRpWNjP4V;E'
        'm8cOWakC8!fk|)k!|ngMlc{v~qnn^=Ad~B}8dc)9(dB6v5&|x5(B-eQhwykM2%q&}zG45p+r9NaWfKN==r{(w+N!)XBnsoYLHw+j=`V&!6m{6Y^F{C8Ux7wu'
        'I8(_i{#QFV6V5N61tHRzw#|gD{<e4J+_KRG2)1?iO{1kR&jAC2*>@jqKlp4wbOc0^=*vKK*+I~dvDN<wk{QJphpJqTR)V2AZ7mv6uY9s~{{s*>C1^0;UA?}0'
        '?n;W$o0(=Z?Pj_v$ZJNgU&xd>=m@@Y=k4*1>lcbvF)*+%Zf;-t^Ul||w}1b6|JuF&jf?h(yl?OIb32=NGt$}gK^r?C|0PpMd9w8|ZUhyWXeWVR9echR8okYn'
        '{d4bZ-~Utp4<CWy_iwL(*=Ezo5bM4EzsJpgZ`}Xat#3cre(?S?8Q-FSLsuJ-NojB0{oT%2ukU>K#sr-eT{j;J8ix@h2_R0`#0J_O(<=zE2Ku`NzLOK{t$otp'
        'xRkLs7XI*N|I+WETgD_KY=LOhoR0>Uz4gl_w02*+)w}pxp!Cc@{I%OVuYF^>rrZnEc0azbz4`7)Coq##^n4~+2e7Q&_t(qNEyhu;8q~v9D{h<`MSFM>H(K3J'
        'Pz^g_&^CcJv*Y|Z^k_t#mz&9Q&<YcX-km5h9p<v&(tqnp|I*vNwe#TBBUxckrP=P3Mr85K(YG4a!$!5#d*Cpsak$3hu`kGDU$$J0)Z5#<zIE@CHLTvOMzykB'
        'w{G-41XsA#`+Rl4X*lBSNd2QRL8lp{`YbEz)qj80J2vpyt9PC@w8wSlH@dJ4f*5T}uvedhvBsdL4-At^Y1}Vh+^>GzyPdNf)211?5G6r#5uCRU8i+e_nfpn@'
        'JyqI}Of700b1C_0Yv4k+dMfIe{$<Vj&$+ai*;yy)Ryy4z8nZN`mS4X(Y5v($7!p_KJ(HizdzG*iR^rY|VC?OzC7MyyL|WNHAhnn@>p-kIA~o+VbYpN9LlK@N'
        'VWZt@CLITdOw$7<<7&?z1Dj?NpNbpv9?YN<H_}XI-g~JVHafu3rkZPdK-Ymmt^|`-g$r>l6&re*#k?A1lPfd~G<Vj8NS;p_<7hP-5d`*$7H*<qA^(}GTz{lS'
        'YktK=Z7P|8)V_tWO{$PcO_#-n(fixGUO8HuCCttQvMkJL+bsa11`@Tvt-6gkBbbi{vbmzOAL)OY(%s?oOrDw*bMm>9D~--lWYXz&J*?F{SaqWWqzP-@ViLut'
        'mO9>mT%O#GoV^w|mJMx+^29IozGgS6L>6@*z2cpU8c`B<qN-;U?^T-3q-soc6e=?Rv{sK1x8XC4Mz&?z(n7*Y72v_IQg^VF|KpKoSnV$u<l0Mds}7dwy#UjP'
        'UNx)B30Sk5wYZuN_D)1bNjU;9j>IWWX*}=**cQ_BIPs;zY`)lb9Q#x#JZgGzzD$QW=ukRNM<K?i(V;GR2-jsgNFY6p4s+1a6ib^9f;K&MUfe-PaEi<FXd<V|'
        'Bb@qCq%4oZl1!r`UGh*Y%JN`NrqWSkbf}Lo6JzoSrl!%+4tWTpYRrBRlGEs5<N{3UvOHYNqCAe+p8H=Aw%hTkhH;^i<qtfu#Bk^k^W%+VZi4JZ2X>O9E^=%V'
        'xe0#nq|9BEg{x6cV&{w@PG-tQSGyVkNEbeXC1Ds;hhcgYRBJKh&V>Lz_tQKyFNAIQ7bHw$G%WwG#C2F2{X(5!Mg{djG%g0+=bK^Gikr`eu^mWHMxiTi8m0lP'
        'pr>IG?8NmbSb`;_970p-S-#Q<8<i+nu6xgT0*!MV>!i?_6k~k|cO@?`1@$2Qjaw3okb^b1TQgn+Av6h|T#S0yN#a+GWGBK}rCUq!=(eGr@_q)YN#IxHEjE)n'
        'Jo4uX3;uX1G+gZ~MWYL{er7do8MHG$B7VMlL%s}|USwnmO~#g`@kPUFB@yt6s*R{!h9`Qdo4Hb8IyKv|p<k*6^TKVQ5@g$Sw73YFqEW!l8<iviqiB1^*z(NT'
        'TUdc{PZf;*td-by!o|fP-8-1V81pHNpO32D3b0M0N)uGR;u&)^Y^lxGVJgERCA}n3((HDo$TLlxpET0lGY@jXC^4b$H27rLS(>B)<CQ`C<+xK>n!-^{;dn9~'
        '3@kfMFFXw<Z3OTPUFY;mw%qOl1`tNGieY4Moo1t9{LC^Yuz0s)As;&&3;BqTdls}32N)-UM$lS{C(%dL&44%=U?+phR0iD506Q5V?&J_o<)HS&flPv|G8W+q'
        'FpOqV;4or5qEAayUpNsMntT*oy1{a0?8T;5Vxs+W8ccmu2x+bzn_*Cc9NWaOG_Ockujip_vknzTJF0;hL)0`yx0huep0yP+7+k25r%@<m98NOB`Z}}kl+u4T'
        'ViTf)l!@y}ywFWoRj8q&r~$L|fRkA{9OYDT@5IE%T$jOez941^>rhGVEvhqPl#5Sk?yG~wU{vGB)*MDND3nZ)cqC9M<|Ko-QH{)^g$nE0P^!uj;0NkVV)Mqv'
        'UP{6=<V4j`5>f)e<Hs?2%4;sBYe3tBIFi4GC}bmf@t&B_J*;b|!@z;=0Eedvq^jL)Rm`>hC^Sh*g{ismBHXbLcqZTFhMcNvUXRtnm7EtI0e;#Jj6;7UXv`Z0'
        'D*GZICK|abE>3iCZY{w>n(4yqqKnWN?dP&IXz(CUN9wIwWS~uzP_)Q$(l}NI3`>Ag11&eOasw|nh;oB0H>h%hE;r=)b-vA=ZjTlwPz=q@VWs0JZsw|1@#3gg'
        'Qj1C5pqxby6GVfJ@F^jJ3yihoSgK;pKWB24G#o=sC^6EMQ=+jJR;QuAj3=<Cqoue~i-JNAVs%)IUx^0$Z5iy==)tSL;dAP1rl?j7OD%{LQrNrq<-|0#F&|Ct'
        '6xHK)J5wL>En?OaYyE3CD=`GC;VznE;Y>i=!Eol$D`}cl%O-ESj<3s85T}ns93LV614CTy8F9>fMXA7wVgVY*$_Y4O63jwNtSS5vbS8)spAe21kxVk^O5~vj'
        'T<$|qKLY$f1J3pgIAcCV5-F@1M}%|Y1YA<ZIHrP2qj5eHyoE2AK!U)cA~{t=9eTXkK1B2*ybm(oYVQG^_);3I8AVt^J>|~X2qs!1#Sj>U5<<=daqMd>4BCQm'
        '!WFVNt_~&SY9B)S5#$FPa*Xy~nh_|?6cGqQCe&v_xZ^sN1XHMn7-f*ZG0JCCn^C3-)kqlgBTUmnk9i5vCllI_FhA&+i#=nmlrNRZ$h4*cDJ~t5W1mSaspQJ+'
        ')+nUKOd>l#j-`OajcLR%EHQ^3aj_qf{Rr^`jkw->g+_dgiIhx0p{CfRT~>*(lA2420eU88RH9Lny$L8L1vZi#{_IWfLr_0L{9q$a_KrC9nIMF64tnGSPXL@S'
        'DiPO|Fh&rW5#ZeH@^VTw)>09C=<z1|5z~+GKEQbM$Ju37m~#%*RvNM=?6NYU3D<zQ)S4(c8@wghC8d~C1;F#ezst(^Bc31OeSq=a`$-6<eXOX^f-%k%MZ$?U'
        'C|D9jBtsfg#po>XmOhmd43i0=2w^_}yzzd-^CP?u@LMxC-sUXf1h}>Kk$F7=F`X!(xeIRUYqK4LH4zv?%|<5es}l4`yi4C{Sb)<<9)r*l392-hrUHo`eGCHc'
        '0dX=Bar=C_6LQ;4reXes1G?HP;20zGH63FLfii{l+2Igy<}<<xmztPOcR|H$@HU%l05*jZ0b{MD5QiRc^_UgeG{DWv6H19-kd$F6i5qcc4mcsMw1T*=@vIOR'
        'LIcv85m;3){sFkSe%zh(sgO$_LN(=*LJm%dy>&H!ockD=HJ*Tn38azcv%*{vMH!L=Nr*_+_rix0@_*oU8QUx56#GJAEQJE_1uDhL{N)KmbHya+nqzZjVn%@-'
        '`I;jzPYN;s_{0uLhZFOCIN(Nv`Fxx}vd$#I9AI@HQfFFlsv)Qo1R0!~MXt_##Dr3itrMio<{&>h!uoihB^)7skdHx3IO10RVBdxu)^BQxT#XSY)P3@WD8_Jl'
        'o}EG|H)%heKN4~A&zw@n2<%Nl(t$yoe<XR^1LACQQ0I??9P@n%>TF-mw<%u`SRA!f0$`VdyL}vzC1Q#*FbZ=9ayC9rG$n{?AvGr@E&o8jJlgvqR-%0Y0h<Vu'
        '1Vdhi-7d~F!vYc}jWA?yLeB<p22~`;z%j-|aB`plFMVX1eq8?KJ~OoqVff9u*|)UfVznFPADBPEY?4mmZae8?aVL*IcS>hD_wR-KWZcOtx!Xt7zHiMdHOsjZ'
        'K1=RmrnqB0OMe%$wL0`Y%zYwvIaAGZJxi-&c$S(cdX`ql<t%Y$GhN@Gz$)`k;LfM7@1=aNcs-9Z<tyC6n-$rmKh~|pgL`!hE$afp;{7;h&e~I}h3U0rXQ%7u'
        'am6TJHAbzA$MB?kDlK8HtIFu$TrOqlc^aaj65;k$qjOkhdAxadh!i4RNJ^ESaA{gTeFq=TxB&8qVrE_mP$wUWI5qFHI3vOwMVfj~+>=(QeUsb7i%2Ic6lMG1'
        'pd#~G6XQxjWoO@&I!8#R4N#~#!NdqjXS^qcW_+Yl93itqqzNV1&4)@3e=*dV7&9RzUp$w)P<~A~F5X@=S2GvT72XAmE~!fIUK+oFZ!W#Zc@avw;WK~yQC<n>'
        ')!yh?p<Kk+&o4-T!Z=xgI<u9;m8eku!933XKm5?jSO'
    ),
    'solutions/I001/001_large_3.json': (
        'c-ri}?T#Bc&Nlr20iJVM`1hb7iK0H9Q&|iePTI56i%vVQyOZ6;jr-hRRy#c@RhMPaBK?u=?9Qa7Y+sZ}ilQiy`k(*%fByEj)$_~x<=gY>|NU+C$7cQf@ab`L'
        '_q2Vv`?}kH-#p!IzrH+tSwF6Rd;RYA(?2(#Umm`1=<D7A#60*MtxqW#<M-eBwEgyUPoF=1dwkr#`N#Te@!x+u?4Doli0(f&cb~V<FZ7|s7|;zaT4$q$1n}dl'
        'kDJZ-`QOL?`rF^kZ|C{j&HgqQ{@ece8)xsa@%xrZ$1s0)Yk$M+?_;0Cj32Fk_qOktoS~7PYm~cXj*r&%8{zMtI)09Q&z~qi+xY&Fyxf__n>+D)j)`~3j=&MV'
        'OSS*q_s73}-%lxDcbl*4-RAyj^E}Ra|Fi$b3L^c-+wWF(|DWT3{qO!~&!0C>>)pfl?s@z8?d4(n^!#&L`hhX|)&%R7<o470)5GJ#%YViX2J7(Whkwnfce~B!'
        '?YG_YIJr6>9rz(-bSC9wraySz?7nZt8P<dGKVQFWU)GOz_nR;4r}rN|?x)$mzrFa|q<J6DAI~4pH}U-T`1{0s?Cv+ayRYk)KcCA1K6#v2s2{&t?>^7IzW)R1'
        'xA`lZ-TQYomal%FeP#9keOo`h?Cl+->1Y4@^FO9PI;pieziU}s=zur!or+egQyL<$UaPg~eajNOf92cT>hO$hwfMfVrM}i1i&?9&5!zc3f>tYR^6z=JAYhvp'
        'wAL<skJBwZO|XFP#s1!y0B499HBDHsavbxkW~nkmmXL4BUS_q{E)5h|Xsuf?qHqm%iTL=wWw_J<hW*l;p6vU^I)(*OW1|o4t?-I7BE!JtvraM*8N*f0!}Pw>'
        '_dTmK<KGWWYu?+N^xhxlnDUg*I$9U}kA-dqhSO&8!qy!a?r_%g?VyF*nK2HdQ){b<(rO&^8jG%L^0r3Jmt5eP1%`yZo*TzmBHqw)Hu?*DVjRY%v--W=3q-}4'
        '=wh=g-ctC(r`wsFQdDcJH`lNb?o>QIL&XWB;Kf5(z2O$U4se##=_=NYE?$F9IlO!{hvEHM#i%DkkKH)~cHT;l!(bH6y?n$`Z#B}ksOGFs6lc=5@zgofxm%C!'
        '>cvYH0vPCSXaR)zc2<^p7CJ7h%gn+%3|(p*lcHuY%mG|QGlJp{*;Rxq7K~nZC|7UiTVdM7a|Rr{S&KL1k%V|ttWEjymYcy`xT&K~=^BnZWW4y9H->=mT6aRw'
        '-cm3WZt2X0=8-@~E8MRa!O!l(WB)9R=nPkS-c8Yiz20*wox;?cG*yCS&YgFE{2cL0y~XgEPSxmbT(XYK=(*PZ8jgLPDZ=R7<$amHGc<VHF=`7p<oUXTZu&yP'
        '(jSl8f6W?JG<~1ZR3uQo_2)I2sC;`M&**=DI|+S0GfBhGbpLdCy97UT4-cg)oroTjCi>h@kcO`aRsy~vSRTA%D*bdBcOrU?Hxlp_-tgdI2|gWe{B+;{RCG{9'
        '_d@8N$(iXk*NN!!IYSt}qVha+T(o6}+dkb<IF23`StBOb1Mr{<pOY%Q)op#0f{%;vv&G<{48RlNA*-TCA@sC3rVh6qY(IJwLeGny(_y6nmbI~5r!@<}*Cucg'
        '{K^c@#J60Fg97;ARN?1KRcZVr2G91-g73#qs0v@>J`;c0N3)0LlPm!5q~I6bC?5{Od)91dk=c67YdzbM%1Hn}q7?q(gzFDCAFv<38cyKhC#G~$?uVam$BE;c'
        'q>7)6DtyH!VZvvoU9%_v?^NOEyA|U2Aqn9-!*zLb=*O?PJR<O33Vzw6I;{HB6ysCjE4nEGpHT{a+2Ju2e@y_tV%8+!D`t%e56fYxis3P)pFqVM=i+-N`+e?*'
        'uLUre_{g*jju%S~+@UK054!MP3ZCr`@?3^x{K`sB0=}X;O!&l|az*eh=;B8)e6Gia*biUx_C@e3-o6BW#V$+0SEfZCJQ${Med>p=Z3ao;R|2R^c&@)W&2>B#'
        'zP64QfUo$QOnArLndb$^0hj}eHz_W|XQ?S2JabP4St}txZUhWO@Ie*7wkae5AEn>}H@2L3RylHmzr2x~n7YY4ypXvLm9_o&l^BKud`-AKd~dibEnuy5y=Bgc'
        '!Sut=k2p)?S1f}Fe3XJ`Pl~)ShG(D262Z4pK_t)JHRJgt9#lOl&yDdg;XV6=P434BrwU(j*d*X94jU65xy<M77cb*im@fe@x81#rpTywVhs)6Q<JXRQNWgn3'
        'cy<7fd8U#Zz>|Qlafb)b-HvAZQ;DhhBJf@cJ~L0W#?%i#FCrk0k3khbNi`qYC*-C{*$w#Y{DQzc4$Vz4-~~w#*ppTez^|MJ5W%mU24LcQuD6T=@J<(ADoBFJ'
        '-O=Sux(Dzp$|Hgwq+A{hOyvnt0N&}sgA{z^Di3ed>;Qg>y7)nA(-IRm5eE9<Yi@%Ge#LEI;%9E+UFwIgX5LBQ*HZ6T_`xuj>Y10y!_8+60`QfDRtflOh>(Zx'
        '*z=<8$FHRw@Zh;2JP-Zw)g5U8{MwE*58mr0%`W3tA^{Tc)x8xSK0EJ#<x&N%&yxk<Ye!*3@GD1QB=9Q%U<vrztipqj%vmKvKYV3Yk$|rr92dZ^9UK>cuc?jz'
        'd`)$D@Z1zvUYI0sb6lD5SvQ;N0KQl@RWwZ9u>$ZF-C@GB-9hIB@GENx5&T++lZVeuJK#lVm*H!tF+}hy$0a22Yo<p6K1#uJj|1>dw?<Gsx*XZzWfA-!b#ys;'
        'ZnhRHh7^|%;Ynq=Mt(gK*N+cQ6~49<lE6=5@a!#VULs`VZb?hPR~MoZ%@>1b=d4)h$FCi+6o9XJYy$8#kBtY<O^9)}AHEi$lEAM-s0#Rn5{=(Ce?EME+{~&p'
        'PK9}G&+fO|XlKteGT%?1?Sb#xj`mpQ`;X`LXJGOZ8lJ7tvvz-b#<f+p8&W)RLj1XPJ8922My{<r_7{?cyO6$F<`{u17&`^dg7@`#`}Dkhe7Ik~JZztC#|8Uu'
        'c=jDb$1z>DkLTNZZZU!Okl$XESt<%0x(4-=dQLa!Wt@|il_D0ec)8Id0DA>O<+=p+M&_7nezqNRp;Q=z`<#!sVK2M&)AJvj-6?mKJZ<kc^!D}dJL^|Ew|+EJ'
        '>AK;fpyIL=6?bA^c*n<lg-TfITwqWT$x=i@g$US{PEGxi3a)fY>$l6EmAP+E9h7}F%?mPqrBoVRN6D&GYFgG;h`g0$ef7di`CBnEHEo8KQibMLmi1L4E~wyH'
        'sN|JW+2d9!edUA8+0v|(st7j^%)WBG1(~!`Dx2FXnZD||%|=F!3a*rD-8SoTUq#y1&iJnCpE{<jN~LD~`)YMI56r%joy|@Lic!I{P{}K$I+(4le_y%E*1q&r'
        't!y>RebptKr)3@$I8Dcx#Tv0T`d3Ot37eNoOfn}9{=O=C&6bQ=EYF@MnZBZM&1=8D;&AO`cqL!_X$sI+j;nQK3R0;CGP;U?=`1m;RPtG<fY?ITpBiH7D}ALC'
        'FY%|ke@rqb`Z9erjmpkMDKdECDx<H&PV<VHNd`|O!>q{?PbAY<y`xzJ`l?{GM`lw`!Gz{5hQ7K9%?pjL@&?Td4G^P}S4zbQnmtV~Mx|z(nPkFgo$1SAZ}pl4'
        'spOSX!hEZ5-j}-FEEhQ{cor%(OD0GL#3U2VX*}!8k8Yl1`qGSBmANmSwmF>9l~t<~GK;5rX4sYH*}R%{VpQ^3s8m<8UAdXf^D>H2$!DQbo&CEKDw|mbVpQ-f'
        'RH~u5t~AJ2Pqr^xv3Xz~Nm^X*b`Rgzk9RK*U*?&MVXz3^BnTK%j78MW*}>YBy+>n%GsS+M9~>O|o%aJ|mxIYJ`H*8_2>=EcGt%3f!TO>!M;s7?jhLcw*7#yL'
        'STlr_4HB?7F4*D-0}L39jbNR_5R)r*>%x#dwK6z}Cb(48hBE^?L+>F%h(Nt5NZP>^ot)0jjyf4Vk#asja;ex<bB@?E;$<5>#8kNTfP)R*fJvTyouP1Gsh8A0'
        '3ju6SiT-a(flwEG9{&|hE&@3tTdfE5ks52k7uWXqfw+Uld*UsSWTwqQHy{8h0gzmB$sTV8mq-xkGTKyxCrBO<90|~m>@!7#4B}v^gY-}I-nybtnN1`|u#f@?'
        'nVMRZNU(uAn2Do~m_DjOLD7*qI%9(Ih!8_@y2K0_y`w%@aOl7n#iFYU>B0bniqyw!Qq0A5?xPAAV#}zH5lH>!dL9pO4(x#TfSN-duwc)$Id)Vl6Jm&#WR-o<'
        'OA7<NCRs$%f^1zXSrAD^$v9$ca`dgKHL*CLiGf;6`u_Uc;+KhF>DOQb4f9-F313sXDoH;?8mlo8Yk`!=lxj{yNM3=2=E%B~T0kmdV<H`~WDi^+twh3dU?Q=`'
        '85+}5VR<)rlYtZ+z=18SDQOnzZ^B4JDvm>}Fm%M6=~yl{;^N@!0X-+y;6c@?D_tJkI23{Gi%%n;N^y{!kbdezjIr!U^+Ph)4sA$eJ4`?_mIYfqjmk8d@<anD'
        'QJ)%lM?5EW^`rPl3tO<R%5&0XGyNfytwHKHG0lTdJ{3lSK07!o)lIe=NKvEl#Mqo8!tBGC4p|o%b$L2qUD?>f_PjPgkjye3FcI{b&&H3F6HT+OD85&lv#OS!'
        '^a`d1V)_})JH^;3I+17!9a|Ct7;12F@1qZ7vwuzlF1H$9QdS!*jf+T%Ks?3LB2nKbgRY!EX>yD%S(+qitftZi(){?>NQQ!Mj%J=bmEwXobia9A|L6H5d+_7='
        '<N2na7smE(^LhJyvl|yh|MPRbwfgk!{vVr{yKm2%``1ee>CdF3%X*SgJXx5nzOJA5KX}=F+e`?rHoM(+pZxOs^!1nZzwiEd-2Ursw|RcJ|F(V{vtQmm|FJH6'
        'Yt&zKR?nX|PwU;own#5oecf$8tv@|H?iYAwoY#MTxc&6c&F7bg@0+`^zu$Jxo7Yo)juuD**=I}6zL_}dtLM$``@ZMoz)aG3wlB0Oyx)9TKfV9(ar^x8VIx1D'
        'Kc0Uz8~GY-y8F6*`E%w3{e2o=Dk4<-%2~6o|L{i30NksGHmkR~Ukk+Y)$g;f97_G0M6}8uoz&V{h3nV#-9iUu1!+Y(HO&E(?UaTHru)gVtxfM+HY*kQ`pUPr'
        'b(&$P-qv|-y1f9}8#_HjCEM5t?X8#|7?N$pyp;C-9V}?*g4WuF?{T`NrwQ{S$@@6o`&XPHX4Euc!OC&WubQRG3|T_HC3~6GTDvq*V4<~c!HB{&*rj=$+}D=j'
        'QU@6JOK*Cz?;GnF7D$baKD4*OE6#`v1DDS_$wXufS2YjQ`%d5Ytj>&oKQ!l8<h=g$y+6z`<td+av@ZA`3*8J1r_JJptvfK>VJwE||NbV{EW5y1%P>ly)ULM4'
        'Ff+`9)pH|T^p(@p=+xS3qO>6hdW}Wb<^B}u;KDX)A(#LR346V1v~!ra8wwIce|i75i`nU{D~#@?xZ<3DF+T=xDbVE8?Mz}Rs<qXdYX~`XDxRM4;smVl;z7gS'
        'z*bP4Ng3LH6{~X>uR*6AUOsNd@Dddl1`Klv?wp}fZ>7g!FpB10KDMj3YH15!aMm%3Gilp+>YVA^t;f;zBGYGzeW1JXg%al5S(WNp^0=^mGYju9bg6qxirT_3'
        '8*mlP2#R}_R}t!17@FO|b-l9)3ezi|Gl1F6TD&38CB&OzZOWIo+zjTzO&vZ<*KhzO<Hb)QG6am*y0e1zmV%~mOQ&Eo4{0)5;eNeHe|8rh`)65fXSmW6h}eHp'
        'V4(#IJdOSuock+2&eW-4dNa97q|dqY9s)Qu*xISddW-fmoyXGKi0utN>74`S2pI6jqp0p0gOIHAM0neAcnde=wY!5$jD_^KF+=y1i|eRAuc>K57uGGJ&nGZx'
        '`1yrQQrGS6;b*R`*fo25^q4f!=kA0wd_}Ml@D;&!-930z>3MZ$9hWx}@D<+h;9&_qIiZ{XmeD~K-3y_6CTF@Xk^CW61Wovg%Ja~1(UyTwDfh6*8Zo&ZfCp9h'
        'oK)ehZtElH+ywdqetxgc$yb0b!b4U?k3#5aaZDX<JJ^2oD1@FDJ*UG;1H79ZxlU^qfUiy9BKVaVyzfHV;}!=6@WH9V&zGvw_z9HmwmmN0zFTd7G#^#rYusnz'
        'FZ*a#=-MaCc3*k$i*D5X;-mvP$_?<yY`x{Rp6y8GB!C}L3V(6J^<L_V<;V^vbY0<mRJwh)D!(oHqb|Nls`$yM!dHBfzT2jc+O@uGrjJ_&0r>e2hB$smO4nl_'
        'cX^oiVjHf@0|M|~=#H`j@K)&3r~}MT%J>zR#P-8y6hdG2W<lvH^`mw{0=~kVzAM__rj)33Is4HmMFPGurSx6;{uUB+V%NQMqp_XW$sc7u^B#H64IVM^k!yFH'
        '@5iqUE+%~7ng$7Y(1rI>@N8e7=MFC8S61l~@HN$xz|UgMPh59R1mA)#eiXy!di%T!*p}gID@76f%1TiJzcQ~#z*nYq9y}PPaDD2BuWcks;8%k0On9!pJk13@'
        '6}}dO5rD7RO&+}Cp6cLjtN<_v7H`sBhR;$i19;|s9I|2nfZXUQh~R@Ner-ch0zOK?2e!w<v&xaXaljk7iK&~+gD;uuP+8lLUx|N7z*i$YEPQXcD@9<f)V*cS'
        'iNW;4&ri`y<5w($2z-=+XHSZ}FpOuP=M%xVQb91!-ErmlBpy^fD$k8kG2uP?bXM-i2d4^Oao8l_D-IhI9=Xitoi$j-uP|Q%Uhb&GGJX<+XCF-D?K&;v*Y?Z='
        ';H$@k1n?_MIVL<i0LeV>%MCzEz{?%d^4tI<6P|k%gXs?@=ExO+_fqhgd73+>e)xIu4{>}9s`yE&`N%#U>R7w!$j+?^yi@>gat$xYgTS72g8+WzB#a1t<s=Lf'
        '-*dfv6o7ZS@KQk@MDC6{Z&E*iUr`<r{2=ABVPGmxhyw6V7apYGBUgENn|=rIQ`E%|Qk$-rxJh8p4_|W|MDQza0~0@UlTK4Vd^PJ-0>74a%EAwZ8EVM9G&XK7'
        'cMyQDBy&r^S3{gUe8-*_Z9jf3<%S2(4MFnGp9Wy>s0-lNcGP+BUN>QU8NU)~kbtl54e{{VIX5hqDsX+CEC63S$|HhbIm#n}UkPAKz}IFK9(-iZDjE9WE3=9O'
        'd^Kr80KXCdmVmFRjsSd3b$IaH^lo05ByjV)u^+v*Z<7TY@1@|gZW`nPe6cjhXqbv`1>h@+&xB|Dvd#(MR~AAd__g>f51*T}!V51i!`F_&h~QVwsz~71?4|&G'
        '#j=UC-b=xAk9zP<E=N#3mLA!mcM<#`bu2xyS1P=^9?STZJy9k+GIf)e{T}&skX%1LI92#+GME5<5`$+SH{c~;NA7V03HWLdK%)6#@a%ji3;p=D<GBLxHHT9G'
        'zUFZ9;JL|E&i2FCqJt9nmFQprzfc<X`{vJw&ySl~b=aveukG3Wb{p;FK2QBJ-|(Fl9Ay61FzMP~R2Jua2BvPi1HXj>a_M>2?yotZt1W%E%63DFCr*ez=0Z3c'
        '_N}Kc_6FNye<4{o<$1Yft^sBJcN)IRg7@`#`}Dkhe7Ik~JZztC#|8Uuct#<y;|D)))(!75f%cFx6&1#c0;{fJ1t9gDgsi6fMOS{-T^o?O0>98H_%u#vu)+=c'
        'VgAMqq*a!$)a03u_+c-*_0#hoo82jwBt32KH}v-P?>p;PI@b*~Q|Y=|r=a4p6cu-3UwCKte1%F_>D-)B5Xn+RLWKy}mCj`zB^8vS5>J&qtL%e4bx`(QrcjXa'
        'E2TRLbd;=0rKV+lHz2gKtnZ?NQvOzqOii0%rBoWem1TV;&<iSf7AkqARByeNN?+aba<()prSj#i;<sW%@;QjqOboLgd(D!il~VQVR*v-*!EQE}a#V1oRI<8R'
        '$NCCOw|1tl{&Q<*TvsJx9n)W>lFve=HYfL$-)%NBeN}jyT|X3~f@h(US4yRATNh+~6=+-g(pQMKb&BaL7~4E9c~syu9b?vCt=Y@UsO+mV+PsKmk~wkk_Z7Zu'
        'wq(rum-aNt^woK6UXl0Jdu%7etAgZDQ-Hn-d#xi=kV-YY)K$+<XW{Qpbjt*(fLM6JhZB7aCq^Zog-SKN)Kxi8CnD$LIU;iYREL>K=0xwWuP|EKnJ7gDPh4a6'
        ')#+-E{4mMjiDa0Co#KgP`bq#bYd~Kqo%S6DULNnMTV;L4SDGzNSB;eBr5T7($t$IbCe6ON7o$?M%}g>UdH{WeFk1agK`MErRCS|uHPcuBp;<0+RPZcRYL-lp'
        '42Vf4n$vjJSErzPlIctLZ&l{Lyz}M&P*?i7PLMI4>Y4Rrb2r<v+>`d(9A$7~RPtG<RHF=Csm#r@KZ;SwXQ5K{F}m`Pn^^{8RPZcRsv*;^tl?IFxi7i5d0-yN'
        '@m=qB58v01cP|fL=83-64-On=ix`8muDDvy<-vu3(R<@#jG+kWST}$@^h=}<v&+F`mwd>vFb3WZE@q^+IfL~@Egp*lVz3cYG|m#)seEl3LdpgS*&7#Zap=d|'
        'AzG7-N1L6;qAEV25;1F1q|P8cO`DSjbOs{*A3}sw+`?t^V2e&p&l^)8qfgE`A0WA+JOCJCPQWm>2%?4JGCB`Kj)~||YpnCe7L5tiHwyu5PAM1FPDmWl1fR!$'
        'MU#tYksWzzJ)n<7)<O~EB~h6iLW&`fB!VwCO@bMMap)aTbBS+LRG;aGe(a+)W|Y>nHGaSxfOr?Px5U39djSXQ4GGtf@>o|?Rdj)*2o_SH-;6x+B`S4|IO<G-'
        'Q3(o?W|W38frN|@!%X~$BnoG3&Ll?bo7K?`Hb+O|rw_a<s#K8tUpqePB7JU(8mNTo{Q=HF9!L+Db==1R3+7B)lSid8A(HA~f?RBGxKYJ1qotvkvn_UU(~tsD'
        'vLS^0D$kOsKuQ&3dL@~Q+Aj1%0*#hLLceoGOKTceBS;DtX^fJRlbn*F{uDo?@#jgz#5redu}pAr@Mwsi0MyS|lx47CpiX!i#zfT{lczsK(tige_Usd})Xy|E'
        'Q8Q@VCmI5y>6i)%2Aq!K8Q)0m)+g`~Nu0$9_d`CUHC1(kI5?6lHI@cx8rd}C4QUdY$3W)Irrh`$nJI@hQ1_DwSg_lXdiz9trnVp^R}PE{+lb$!HQ-0llcjeB'
        '+p0e#9X8V+LfIUoPLmDx;FC{<X&}7`2WO+2ou-jtfPO|Z1{ncT5?`8)n5H&mN)i%{sp&wS@$Rr0uMLi12XF^WLl`Yp8f|7E;~$EOO_ubZ7)m3D%r5vGnoT@u'
        '6--P+X~kf0#mMocKGNiXgh~^u358lA4t{F?T}iPtxUMt~Hdqo!BuyZu7WN-T(1Y`4cJw<tDo}*NP>nLSlVLpl8BI5NBE+Bm@Wczc-#o7W^Zb!y`|<qoeACYh'
        'V|%yxy#2n}jf<hl(rT6LEM04r^ZX613f{f4aeVdm=I6p~_37LFKQ=FS-<~)3uP0UL&!m*ndXmXMZN}I2^Zo}fyKkE*q0Mf$-RGSBK7IXV{qMU!9=HFx+ijj7'
        '?!T=ci`MKP-Wv56oz?T_&C`1Kur2bfR$q79PwP()kNcIP8U2KxA8tSWbMyJ-;rr%pWZ<{m^SIn}A-PCi5gBeWwJ@23SI?W>_t%biFn*Ffw|$}2<^AT%`sw|L'
        'kK5;$52O3>{PFy&8Qs^g)!o<i%bzo^>hIG)RT1jiSFD?T{ml{oZT@Orrg`rL$MV(hv#%V=xSfQ?${(H7+F4cq@lRanz^sn7NT;T$x3Znm5W#f&Teh|7eamJg'
        'I$vM;_O?zFTh-e-uL-#qKzn1SXTD?`8=<`w)ALQTt(aHf-@k(e4PDS$yYM|uxAZh&UR!-1EPVfpGsKLVCM;Mvj`>xyRGA@5$hTxKvs!DH1_~^+)-4!OxCXm4'
        'uTTBjGF<8a!+z;aPxgId9m4{tvC)V2R(Qo3kzwHSStpr@3~ev<=eLs@vDAjt*DkN7*WP#f<Y#rV{Ckrzzpm`{r|<oA&J>gKS*^%|U$oH8z;GrlUU=34hMS)C'
        'd`@WLc4myj=+xS3qO=+Zy~d*Jaw>|70Ky||VTleLORMKza+a<)w9JnF!X6@rvFWV-c=y6paVEOh?25M(mhtI!CZ`nD+Um_UEYLd@PtQ<s!aJzv?ldku7VLdz'
        'WM~$$`t9<qUoggzGym!di4)F9SFv7q@fyaB!^=m~7$d?eMw}V8*qt+2>g^eZW-yAgoO}RSZxPlOOW-Wa6dj1RA=Wv;yURQGXu2ez7r$PVfL)kgEyI;@H?;D@'
        'd^<~OJ+mDbbk;2Cap=<Hm=raGVG!Udnh_MYEUzL?v#`h59mCc;il8uY;yEL&-K@nM@<~FxDb}WZdCSdUF5J}FvvdvTPcmNo5F$gsc&%GNXm2SB47YR$M)Qm&'
        'qZRJg+q%f^3J)M7BOa9DjAsiw13ilVs=^7KoUU}&LvPkpiI+Kd-je|riel<5kk53)NN*RHb#_S4-S*dT2JT#ON9Qi@;Pjm+!n0aA&YWxEhCE$&&@Erc7#ovX'
        'Pq|`|`tzF2C3LmoBKmwHl7^pO9VT@#<Q{(J4vJj}xkryl6Ma5lq~R-qm4L4Zw(FM6qe{=KEbF+uk$|u8h6fKz@W~0?QMrr`s_0$_-7`7Ub=~O?u_9=~S5%&d'
        'j*GSogo?F?Mb?PP^#DAm!snz4Z*^NALFdleAMo?LhEBe$b`c)3DtZ(`Pm5#faNEK5qemh1yy!U{RvO^lLCSSnvjBW;0vExr%;0@jCm**sD1Z-66@I=7mBvq?'
        'bPMxw>Gs{f{G<7(3SZ+s6Mxx9vqD#4S+@JigI{!`<`*y>Nb7BYM`r6Suk~z43cUb+Jgl2J3E&@Yz87hJlEPo~7rd9c%RI89AzgQ+A63r2>&xGS8+GwbQpHb3'
        '6~5w9^<C?J)GYVi=YHI<3Bb=cQpE8?Qo4u!xW~r4w%ss2HW7HQbm{!tB2nqK`J=ii0iRLn7W+4|7M1R=KWf$_;45a02@lIrwTj^}rk_A%F~P<6O!oWS4_}MF'
        'F!7OT85}PZ9=JnS0v>eXy%ap#ALO|V%lMUrs04gPb(rvpJLQVtThPUiV)$H-jd#n}GJMV37s0Q1`x5vSyDR};nHG8QV3@-7sUN<!mnDH;iT^U;x&G!fIrCKb'
        '+B#YQzT$5(;T`v20WY=>z#Le-NpTrIOHJwEnOj20S_uI%17IKlUkQMT;8z?f3H;iYnFPGle%~^DZJ$`8^<D}-aQ6)oZ_0|?z&_8cCFa0o9!$wxZ`0a-{7QgF'
        '0=_0(9=<o+Whk)10NyekhG6>P=cm=B@hf&s0zT_<r($@R@N9>K7eeyv<9s6cRw{t!xf`xLf6#-fH|x3aH72}gAI{4C_~2CGE6%b6e8pL2!XuaYyrTvO@Ga=#'
        'qfy0AV$EkCOhng@4^|c4CNX?=_>_4dmm5BnfUks4neg1h08EE1F;!m#-b=w}=5gql`r+plC&ckFsNyH7<|F%frDNStkL=`>z&lIN%}(Kks1Vo({DJ^}<t&B>'
        'e&s9%6W??FWfXvSy6{p_7)0)VI&acFfL~D_5&R(K^I%{qPly8WP8S}e;3HRgcw3eS@Ke;q4^mskn7CO~&<|g88$|FcZUYlPbF(&6KYTT9Qv$!1x5>f}hPhbJ'
        'ygV>&GIS7tuk1WYz*mEWJbcHV7i~X&EoX%X&kf>v=!dVK2N1xood@8-d)<udW&BDcKmxwHdBekJC#|qts=)PmvH*PTAd(1v<sgy-ekBAf0biR{c<_-qt7Pbh'
        'ugoeE@U>Y*1RqffpPORLi!?05=cEcBrH;>r%sgwu%Vj$NU(-zye5qW#Xqa}#3cy$F4ild34>~7+Us+6u;MZcDJbZ4}2QNgs3|~9%A%b5ykRgFzGn@kOHNz><'
        'dM^dfJ#fG~yBtCFV0vVSuSM{K)WP)Vxw&|(7**t+BIM;5M}Dy!CxBn8mLq|WMioDaHJ`ob&C7F*+&ymz`07emqWNO*iR+YD5Wuf2Cz$x$lp$yP;cHPO3H(YF'
        'seoUo!TEjj=fmg6&8!UPRGQcJ><&De8-KP9{qjs4Jn+7!ZAJ+5<9YuF4m`KW;?Qrc(6jdVHO#RL9qn`-I&T&F+tNpKM!M&;Z`|K{1^u)g-)Yf9cg1$nUTFL}'
        'p}EE?k0Yls1{b`q&)cWx?c>A!`sHE!bUQBCe}fC)I{NDlxL_YH&+W?HFin0spaVr6Dtl-#<CS|El@}_Pl8l)1C)F{$;?+jaZ|xNfH`}ptx&~SJ8=SIj$5eQ!'
        'u@jGYVK2M&)AJvj-6?m`JZ<kc^!D}dJL^|Ex4JY_>AJzBpyIL=6?bA^cqhDkg-TfITu@OE$x=i@g$US{&YcM*6_lb9PnA6@z22TWDEn&G7i9cOsr0*!l2xhH'
        'w5+etd@IZP>cN-tw_;>!+6*hD64tFO>nqh<P{FfM$t$J0(5+PZ>MNJCrCBMJS#BPfef5e9GHIn$SGZL&edUFljf@->TqzX;Zr0_#lD(~+@m=Lnbxc{6O3nKB'
        '6*Fxfn0+-(o1F|4qk?Cll2=NFLR($`zIvXmed#Of*=m;i%5OGL%RDM@nvOB6Sz>MUuawFvHZPZ$WKJCXeU<W>Eg7?5o;^)6eU;mq*M5B!+}g?Ts<Qag6ritW'
        'R_n+Vq*4uJbXDkTHD-NvuFB4s^N<l+$@)`cOnv34bOI*+RR51j=0s<vukKLUnJ7gDPh4j7mBDFVGBe5GiDZ~{Q{sta`YLQRYd~M6iuTZK>M3f_yvNX2+n{-+'
        '(N%(=d8GkjRPsuxU_i60>BXqjY%`NgIIS~%dFHKdlOUD6Qc7xX9+$lA?PyM8Szo4Xvn}gOIBi|f^kqIaFPpm(Aaz1B@l*!@yE5`xJJXlf*1QCeBx6@fX>`r@'
        'AH}HTvrwtdGT4)R)jIw6rFb<f^N~!i^=|j@ef@a%^6+Jz?q&Vpl1a&$6flD+d_$K9=YzM=Ifo9hxNpL`0m9^$Q{6@SEV~>`cFBhv3&r+!a4{pj%^9pOiVj#D'
        '5QB}FqH)&vA}7$9!P+$bFD47IaF(ncFc=%bQd2`r#r6}SCIIKM1si>c#o{Cl=nO>qKZFRW>|-A6w2y^@4lo!DnSPfIwW;{X4uHvIYb;U2B1z8!VR{25d17mZ'
        'V$x4T$lh28U~@{jNb4qPL=$`-{}oLx*1jZ0PdyLBQsOxMZYC+~>37lQv4^fmc?@Pi00a*tl$?r^U_On?;Ul_?HWgeW&Uoux@R+O*p$PbRBzlHKYoe!C6$O}F'
        '7(xOIDUg5zNox8-=c$L8RL+?MqYA)W`p%eO{HTeA+n<Jv-cc7UkfMTb)<wX<Q!|5uoV>xJ8`MQ(h$o{WjxsJ-Gor==Y=b<YJ)qz|4p{JJ+L}z5-h>#U#RRzs'
        'JUTnjTarU0709;OUrF>)B7Jkj)8sIRlHuS;qoSihH7aWHyF{4uTOchbU387wR-<Qu6oVQ{3Y?P-kjfus(tQ#zNz096V@fcR*5qgdA$#I$p>1Ip6*!r3j9Z(F'
        'YZuTA-q0{aLt~r<cwxcFo&ZULG>*7H0};ysoLxwP{!b#o;=W5V86@81JrQ(dj|$fe%n+tp1Fl)$;^0WM4gkDQ(Pdw9C%ExLGPMazvGGv*jEs~+;v1O^6R<GE'
        'ZXEiFI8AM#AG)GGP>pfKaUiDnQTU@xHLmrCq{L?WLnxa=oXjy>l5p~=Fb!m;LOL*^)QmJ42GY`KNM#`BSd<v1&tjTdltTWa9#6+<!8tf=!fRtA(Cmf>3<KFW'
        'nwlaR2O5mddz?*uG~JQLjK3r8DAmypG;C-DAd=xou{8dqR4_3Og_6^Fbj8qdr8=4%5UCfKO-NHgq94Wam+_w&oWu5(jEW65lU*S_Af{r;RO;c+5m#70nly7D'
        'zLBIO4LG7b?S`RWIx;L|GA(IH5s@P+PS)n9Ab<LH6DR0?^SJ)c^KE8YeLR0We?0$qUKrcE&FAg+&2C%^O;%Q`gtJroD{JGsR|)2?q8;D7z4*CqTYdU=|Bubf'
        '-M8n>{p&U|{h8F$SWnV9r_K1fe%}A!W%q3}rL)=Xw)@nB->0v?tp9!Y$K&>2ce~B=!~M7QW6_%Z!&{^NqO*Gbym?yh9=78y|IbE!-EBXuKRrC|7m8-|6n=iV'
        '{q)bx=a+}?o4b*L-*(TN*LxKsS@a=gvct3jG1DJBZ+72bd*WeYomVg07g}B3Z@#Rb-hcSGeSZ0{x*yLU&%c`0eGOaPeO<r&IdiN2J`GeAp{{-1qS@Eqyz$@W'
        'ujU0Q_nvSpU;RG&%Aw4wNocJ6(MheH)c_v<#Dxybierg%YMO#2+bInZOn38STbtguY*y>+^_6dL>ombhy{+@gV0!_yH+Fi2MYgdK+FLO_t|8kBJG<{}{|**3'
        'bU|zF!uL4c($j=_71@2j@ck>!5Ho6;uwdml=2y*9Wri#v-;%w|YOP%wD6r64w_rr!8tl@%(C2H*aH#_f`=vKM+4qfg3=5>jMjzT+;T2~@hJnjxon#_1hO3%~'
        '>3yf~dsb)0zaN_OOGI9O`raSrnDUg*I$9U}kA-dqhSO&8!qy!a?r_%g?VyF*nK2HdQ){b<(rO&^8jG%L@-A{og-6)JQWzK#_Ihp{XNh=2%h~8J?1^z0o6hR@'
        'b}tYWXQGSEu6Rq~51(#la!OIHt=?S2Lby}$^b8dzjDi;rW%Y(z^g6&<Qm3m}GrD*UI_2>4(Hw^NXBDHK3_W(|4A^-qJr09WH23lmN4?cZ+oGDYK2e-W+s0Gp'
        'Oy_Prx~ms2RS009yP*XT=G$3W>RITxur4zT?=W<!aZHMu!7vAK70n2WJ7iZ8u2?X7-Jx8)oo|I{6VDlN>}D<AkVg{YO|drR%Uf;+bK$0rI;Cqk?vU}~XWkeB'
        '#%tXPL3>NVP`ITt7n(-`8Le=?UIah83y=M?ETS`9>3KIr5B7S`sdNfcZ_-o=mN|Fc{qb|eEA<w`XF64*w{gijE~DpK`)fG%b*2cTbC>sJ`p(ecZO5oB+>qz%'
        '4!Y?J2}@&A<taBk9ldIucf->n`g~@RhM(VHB6UC29)9K?irq`KM~_JpeeNen!&d|=0bdbp*JWKtm7Z6p(Q$br0bk(_4<44_lM}isYZ)C>(Y+A5XL6?N*0mpE'
        'MbLz=s5}oH7i}2`l|BxOtPzvz0eDb_&q)>D>b5?D&eeH8;O7@noP1~AB0OYO^eBX$7RS`#wu9|Qk3#5q(Q`ViG{CzGjq9{#0r=VkE`nc~!TWA-JZ^DN03Vzx'
        '{Cue@jh{g2GRWi7?Yjo@NApn?zQ%nf{<4o|h3-kQZ1<H1zvxEIFB&<JRoVcL%+_08>)DP}P6GH5rSKOgT<@jsB#rEFLf4(AN2S|$4e8sGKkDL}q>7)6DtyH!'
        '>ARlws9o#3m-V=15P+ZWR*2(=q;#L`ahHdAk*s05JR<O3=^EU(RhH8Iw?}nT0zRYCy}EB^Eh^opd(^B+z*o##-%Y)5VJRneM=v)b*m(!=QT8)0|MlDe1`{8d'
        'mcj92$$>j`CE!69-b=x={lUH~osX{MB;YHm(|1$!@hMjX--0fF1f?skk8c-XKYY#G7s0Q1`x5vSyDR};nHKwQ<31|fzH7LTZw5)=R|2Sg_j@1pH~TL3KE93?'
        'fUo$QOnArLndb$^0hj}ec@sG>2No0FGxt=m>xT2=5ik(J2UYyqrjP`Dl!6c3*mB}o<;V^G@<wiA>L&B>LgqSDyqoHm@hdS53HX|DdHCLNS6aZk#@jOI#9;d2'
        '=SQ5S@hg@=1U^c^vnNGf7{jyAWQpKgsUVW)?wav@5)Y~#mFLEInDCx`!Y23QgHwgCIBXK|6^D%pk6h;S_KTPCE6kUGm)q`M#!q7K?89Z~`tfT=JtW}06g)eC'
        '$2?QX4d6+@*SN!j=Wa(c{i(#%d=Ypr1)rHGT6q_f`vcK6Wqb^(_(`hy$UY%AP0DV-XXh6L-f?Jdf&ni`g20}%f&hNyG=K<x<um{j-*dfX6o7ZS@KQk%MDC6*'
        'Z_+)0Ur`<r{2=A>U|=dwhyw6V7apYGBUgENn`Q^_Q`E%|Qk#~TxQQ^(4_|W|MDQza0~0@U6Yo+#d^Ph<0>74e$HEVWxm3@*R32_VYY>31B(zGvS3`t6e8-*_'
        'Z9jf3?SKc*4dHp{hp+BP3*gswq<QdOH)(bmzY+<MfUoYY@bKAr2P~H=aDARE0AD)_BZ6N!3L}AE2>?sL*Jc$Sd}Pil8T#QXvx)?K_29Swe(m760DMh#1mJ6`'
        '!-MChxbngzft%yXgwML!R0r_IvZ<nB>W&qFujmdFp6w1gCxBmBONijtLYzE&ZrTAaLc0uKJB=ZNUpX!zfnPH{67W$9o_idCce*u#>e1!M4lj$~2dSgW(Q~u4'
        'STUryd<ah}%Qf=rk+^<*aH{aNrH}-E5`$-NN%ImRBX>($0=~Ksm1w>gJUeH_LO*`(h@}90&0`aQuX$`dcy2<Bv;FY32$ckWB|=reFO+EfzWMXv^W$b#rEx0E'
        'YkPLT-9|fmo{{-}`fLw;-*&XeGT(nZw?6}upV07Zg`Tzh+cU1MvfYs4i4)?_t=ma^#xZhj?Xka*EZl|k%`(RbT*25Wa2C9;&)cWx?c>A!`sHE!bUQBCf5Wry'
        '7&?yWvVA<?)^m#qw1@omqRdiJ=+HH&pVV`@K`-N+w5$}dc*V<&9s$@Z5GvOtus1TtT=TQ-m<y%CAl&DC#0`7dt)HI%*z8WZtK?~WzoECUf8SZZ(z*4cnM&6U'
        '7X=lUrKq?Q`@%au<||afO6LNDf=HGk5-LQ%u5@bZmsD`2Q(C`W_N>f(d+MO<t7%@4@hhd$;5tfHrBc(fzCz@!EbFTmUdrE!k*R4jtduG=x3a9S5^+HV&q5`y'
        'l*%5rQt2xnT+WterBp?@d0_UH<1NUfl~UQ<R>|~L&uum`a#V1oRO_}`m-{NxwsyvMRsYm6WmPIQ>)%(avw2|lmF#SGGEj^Po`p(YDb>Mjb^ZIwRkrq}uWDth'
        'S?;SY**q=tsK9AD#w^x|wb8#)DoWVATw;<raq#z5$!oS`%wl==G|BW8g==2>^%aL}C&MfG;!jh6zH(fxBU6w{HIUI&{7YwvS*4QCLIuPYvi{T%Q(x&Top^~q'
        ')%|0VInkHtt7%krCQ6aP6IU61C3c!u%uF(PA{k~)mUtqWzUm##8qik-qdhX4dI}~qZ!z@MO=w<dbd@(~UTA<AmAq0aM$qhOdNC?B+sq^rPU}ox4tuNDBuFK%'
        'loIA!ee=H5?Pj^iQNgoNsaY~XG9V_IXino<Uw(A+B-58>+^Wod>9oz^jIOL&osd~P)icAcG|%SMtP`V>&qAfTn(fNXY@U}<j7mNWmFn!@l~CEtG7zJJXQ5IJ'
        '&2^<gwtBLC*^12r^GMR-dbfM{zJ9!WdH6EVT(o|$2;L+J7*dQy*v{p_+LXOVV}morhMskUgF`<=H$ZkdnCy}dITp6S+rh<*^fqU(z9`ONaX<_<Vv5FD;|uZH'
        'G=!8560$cg*y0p}wF3rYBUtA!#8m90QZKWob_NI01ec2XaA`ni=siRT5mIqAjLm~7dO1BoNu7*7Ip=(U<cfS}u!F&50`bfv#$t)$VX(m)Fv-(zGZYRib&)z}'
        'A%M*(<)XX-iGy12^Z2i5auLU|BU7yh^pRR>p@=1ttcWvcyeGy2$z>V<2xdS4(g7f;<dQW$4K9%s&}Fo#2v3kOA~+JCA6aL7u?+V(Sn47D6TP>tpyvWf5iF!Y'
        'BBr($JawMBn2Di|SUxHN6eqz+9i1Vr5>Fw9QivJ7qdr)0=%5JLRkaabn@VaENHI(->P?K&H^h`t6(f-5&2>B;;2Y!t?Ew|{alnE%)7IosrA&w+T9Q;QN249+'
        'EeRr$4rE*G6_PMWKFK)ZX>ypSm<|S{j!{!d&0l|6{4fzH{di;mX`^e@w;DlGw@5=YCPQK(^)aP_XVQL>Fp0~NS&1{%urZNtSh51HkdqAqI0q&YTbvn3@>CXP'
        '@FoMPIDi9N*ilj`(%giR##0;zS0O0k&2$X=(iS;8(eOfR%m9b9rmk*raN`&RvMN4}Y$}C8QX*y&u^3}<7^wCcnQ4bMBr+K$V8L$ZNWIf&z7q`^vWmWuZ6m))'
        'P5mhP(WVw`tNxI5*i3&2Wpj`^9W$9KpL{AT1L+MOoQrB!nhXOeX*8a=nsY2_anolpO)bilB8+N09jCK#bI^v@hDIP$j0X$@ede?A<77lLt1AlbRVS&seJ7=Y'
        'iDf7%hgh0!4h|d$G;5BH2>}eXxk!fhWT<}{|CzlxY;H+YZLpcF3h4py6ic2`=MT=A)Cy0t)HwR-r&t<4niYSJ;+X}{6CwU|h9@r2{pNA~pXZO1!H?&U=bL_B'
        '7~8we=k52+Zd?gX)>W&7v+R=<d0X#ZnfKrFd3^Qu=I63)_37LFKQ=FS-<~)3uje7?&!jTUdXkttZO7O3^Zo}fyKkE*q0Mf$-RIE!K7IXV{qMU!9=HFx+ijj7'
        '?!T=ci`MKP-Wv56oz?T_&C`1Kuq~1<R$q79PwP()kNb6^8U2KxA8tSWbMyJ-;rr%p<lwj6^XBz>_DJ@8NSUTvT7Q`751u!>@2@@a<PJ^JfwnKSxV+zdSwFr1'
        '@NxV6@?myAo<E*{HM9E~wYvMde))6eSN(k&rz#>{`wCpMufMtCzs+CG>$dLw;8?!;efE_@DTI^ASox!qT05(hJ^qOc9heoi73tJ8mr%A-8X}nPOUt%4y>Hp9'
        '<lyTo-`>_~rk;9R=QZy30%&jS^e~oeV<WV;VtVjMwiWY|-1~R1prH#|YZt!9>6V@*%!@7WqlNEZafX;t(}V>p$1%TZmMSx33Hg@nWmaqL(m;WQ*182F3fEwl'
        '=Jj@8TZT&=VAwCc>B+uttYcUpH8%Rt-U_ccBQgwJKI<eCkuhA=JWTI9ec!V>GyeV1oL{x``qTIRFvpaqeAdyr;D0Q1GccSsix;-;z;K7No^J;&+|G<~7@b;M'
        'O_WySpx0P*U6Xf_6fHc$7M8-mkg(Tt<2Xyi8(Pjre_>CI!`O6IzqfmVs5lc{Y<9(43V--?JCjq2YHjuA8WzHxil=9&IAIjLcqpqk+@jY3&XPJ^#hTH@YtSi&'
        'myhN!yg#cL^<?O=J7>VoTj_BajH0=hk2vbBM%otDob`#~OxiY{I%hg}>(O1kc&S1F1KkZRfH2?A%2Lll$Axv7S$Kz`OO0bv)C`6>fU9UmP~0KAig3k((d!Q7'
        '>g{|hOq+PlfMYjn@rFE-5O0dLDPP`lGnflEb<`<c!*Pd<7eDjH5HMcrP6*mt3WmZhow?9F63A$U`}HFD*<E<-pJfr9;Y!cDDSEKidrqZOn0k|@O0dki^X`wI'
        'BVMVu7(Uaf8oiB6)^Qm<*V<phv9B{l7@fPkFVlC125&n?ZQ+JIUw6<=Ur1OQlPXWSvW)uknoJ~gRoNo?d}fk{pI^lzb<x@$e&!yEU9h%Ck4Y1K?k7mYR|G2o'
        'UlDBAt#e0}o>y_yad{&FU*Qc89+u#f6T0(l868y7y%4%*a;EG0z#n2o(1fq3JP#cgZ5ap^@eYfu5tHiycu<AUNfqAewmyQ+9gsiZ=QpaHeEH)dJY-e$D1@FC'
        '$JF7rgY8F;Lg;zXb2_Xvz`N6r>$GM8_}T<6f?t`z`>rBAZgEfmADk-ue5opppFrtW)8o?ZyU+AT^HCMP#(gIKvX5qkF8r}<_mu~~=tj-2%sG%%+5nHt)>~fd'
        '*^X3B0{9W7@E0ds@1-u+jqGqj*X6xOrQ3I(?%R?->f)QEil2-se8nf}yJz^QUF*AG__$>dfS>PHh~tN(bTRUAmxp;HvSGSBBJf`6KIgYpmeNJeM|D#IKBLkF'
        '(QjrgDqRhI)T~LsSIk=9mD6uwDJOQ>G&dsHd71T5_A_s>_S^sl6CatD!SQ0rfje|1;6WGOOTn}K!M?l6kFMk-;47-rcjfu<DOUvFf-ZgprMudXZx>)ce9hYz'
        '!LNAx68IInECFAc7W=N1KPue5`{a*r21(#o0;qi#)gSdY`);T|zK#}vulSoxc*otD=LN?Bm;;M9DK5ijsVN;ib58|XD<ME`1Pny*K^4EYDI@_OrQicMww!oY'
        'IdX%)ypfxjy2(7ekhu<(wf*>&7={FVO}IRKZ@4Qh;9W>>nR8+={qXZ6&eHf5%OC<DrQq3<A}@^L*=Mpu@U2u3$#Zwjcs_{-RgcPZV?0cF&pu(3`|-i4!dDzN'
        '3HXY`#)L;M^LhKl%lH-MOTf!*cQ4~7F?jajGIag;wWA&q@Lmd@9l&FrspJOmB;ae@;lXpaqnZ9xVrsq!yqAK{%oDA=o80|@=$bM<237nd)qG^1kaMgnu92Nz'
        '5O~L-xd{fmAPE9{(h36jmD2zs_?6QDOnlGvmQeuS>B36|Nf5a^y1YsE0DeVzMDT-@%Y%WbJRu6eJ6(8?f{$F~;cc27z)w*ZKS*s_V&W#kKtFuVZ4kk)xD8DF'
        '%uT#Y{qWVyI|=++>KzL|80Jzv^HO=Z`K&<zzLL-?0bdOf^6(vdUbOxAwX_2sJU4{rp&!1wBQ1bm+mYtMd)=hjW&BDcKmxwHx5C3`=N+(Is=)PmvH*PTD2xbx'
        '<tU5<ekA}b0biR{c<_-qt7PbhugoeE@YRFk0{FFq;{xzC)e(TNsSXdGo8rm~lLT&#D-%BJW>X!&7t5xKhN(MN0KTF-OnA0C=$rt4Wi26sUkh>a@VRLRya??w'
        'eC;%b2!7?bgam%g^hm%*DR}O20N&}=2&zYyBRjk-f*+)gE=SMJ)?&qw;_@LpsVvvXuSeqg@xiIW*Oo#O_(=?&y(P^{gpAxRX$ko1LR6ypV({#o6$}0NwIh}S'
        '@HLN30KVq2@!+`$G0yhG*CJFB_>~A%0l!e9@%!e_htH3jS(V1AFt6>|{dODe?0H7!`{}bi@O|6S9?N|H@!b9lOnyScvlV*Q?r+byw#s%xiYHEpKeuit?HR|&'
        'wYA6oLb7ld(l^T-BX9*{r@&e8zCLfCp0|$=_v@F3?bGeJVE+xzzGLV(rpxy6d|S^gCeR-8+lw+wMWI92png)%=?1-wbJDU>#Nrh%H+lqMuRy3=m%!f09COXj'
        'wqq`o3WIQ;^AR`fWw(BM{$sN{<*t&a?fr({zW#k@{YvN7k7g=eH(V4{T$ZBZPV5Ws_?WLy2`ilo3<@Gyib$vs0lU(vsb5mTl}>5>cG<Hs_wA{JvahCjLB_9?'
        'N`vbtS(Qpn%lZnDx3a9SUU(^gD@LZK&9G9c(A>(hzDmRe6+8=-yizKA+)Aadd~i8inw3%&;pTzaSB|$JlU7P)b6X|TS3S4c$jDK_l~S$SW?k;9NZZ;O-&Orn'
        '$COp6)U1DBt<L6w*;lf&*~vgLDtHzud8Jebv(@$QD_7atm%gf%t!BBex@7aT%%cLQ=@_$EBi2U$N~tJe^Kywv=ET9@S0%66k}-?r+0!J`R}`*!?blZvuAL08'
        '<cmK|0s6{uwT?_dD%C(nSMe{MC1#aMJ_{8PTgduTLri_8uXN%i{#5smN#;afrmv<^*_kLs22WgN^p)6YUNJMt;E80IHCf_`WcsRiG;2U#6^!=CZ0aeP(7eUa'
        'S2v+~q0v>|pn0JIVpQ@<sTe`Cr|HG0)NC`8OgODGeL3u{UXvh|yi!V-Z}rXlQn#DsB1Z+!LZxQO1j&GyWTH8ZXMOq6&67-DnsKW#_odS|hcmjeYIQ<p@l?+Y'
        'yV5+HSF=uxN<Isf>T0$tH?w(OMlmY+EL5tqe^)|fGs{4X3Z8{ZH8j_i2HEP#_GK$J56mM;i|gI);rsgW?&aajJaf_d!6JB*AYe!_7GXP=2WwOI9*qso6dQWh'
        '4Gs?d5ZwUT<zTW)KIB-~0&fQwGt%3f!TO>&hs6Og*oY|_XN@n!YtxXu37B(o4nx@-J76$2f*n7Ksn|%RPG(Qd3=X0RE*0hB(tys;dx#Jsq~c~6n+H>La(aN0'
        '`WQX6#Q6Zp73t1kh&dxzw$VdOg<J1ou)!NJ$<vQB6b@_}0`<{C0Gm_FMR^4h2Q}a4@n6y8B93E6rdki^BQ@1R5lbXl5o^$RPmBeU%QOHG=tJT&aW8sIwn**u'
        'X>f@?MVHa0B0NFDh~P+ke&n6;#WLLEV5x`nPxRipf}Tr*&Cv(rZAd=lLN}bJE@tAWBc6{+FeT~i5L^I9isP&^xi~CAx`Ez#Y7#hfP(<vi>Ii-SXADvwvq>@A'
        'nfwi@>8OhlvMCe?VMuApxB@i~Xb&j4j{_Fmnf@@3T4h2E(UPokIUa%3%D4z<EsjJ>21F83qK}PB4s$4f7%@8t#*AMvGtMQVMLz}`XpCpqsB$%eq;b*F*Awv-'
        'NP|qN<Cz8k37G`u$g&hV9tIlz$wIPZ2wWj48%R>bfJl6CW*p5^X_&#A45Z}%4s2mc2^2!2cf>hBYVTAZ0S26oV_%vh(zKsS9!l0=p*Ps9adB|tI0P~+K8<`T'
        'r7<>=e(FPvaW1KYpOL9{NF$2O2ARl$-_Fr!Orr@;9+6C=Z{*v^a8gu1%6>Gg#<l*CwAf642xW7SI!zq&;K>3M)`1iU56(w5Q|-(^S{jWfuI3zzdffC`OjD~;'
        '$bZ!1=}4Wi?yw=R4GyxZG=zT|hbaRBkX7-?1{f8i2wzoas=AG*Zs5c=6yl&6=itDh{?i9EG)S7krXn(keh3r$UmQ=U8C+6S8!QcpNNPYV#nKkhcse+5(xez&'
        'vNSn*Q=A|f)y7Q*@$_dj-Q<Y~f4ajHC+L3jxc<-cN7CTO^T+c|KQD~!-RAT5`(`(;g(fSjRWh^ulU08AhD`IjSK;+rZ*P9C+g6{x-T!0ra`)|dbN_lEg8ocO'
        '!>lKn$<t<hT|e)C@Ur{1nG)LUcH4at&F|CKU)KM=`{Qx@ue;sm`QiTC`mt!u{^6}rf6-Yzf8IQ;cMsb!==8HuUw7M2>rW4l`-P$zorIqsZa@8V^ZDiB`{r(B'
        ';J4lL=JkH|NY;EvndVwrfSBnIo;SPiuRZbP3{CQZwlB20yx)9TKfV9(ar^x8VRb*AKc0UztNR+Zy8F6*`E%x0{e2p!DnecR5?r&dzxkoR&0oz6x9*+bSibsw'
        '_LW09gp<%%`J<CsJ1dnv{)r16m{qnF>C`ltP_|PVBA9MW%eFSXZ`rKo;Oi^j-qvZVo_bs7Meg<jXm9NFG?r{*Beb_-dh$rN74w?h`**OQp$l4T7rw{omYyce'
        't1a(?h3{W+hL};)gas?dF~4e-Dl=pW`IhWuR%`9jK!JtUx&<Q&*I<|C1$SRthD#k_*e|{5$-Zx_V^|<HHu})s3a>aLG7MZk>m(DAF<jL=Oz%5=-?KV1{{7IL'
        '-?j7l)A#-`$CRgh*3r7)e=Kw}Fq}4v7q;%eaEG&=ZwD>h&Wv#womyK>lvd-Q*I0C2lXsC7Ej+>&mcqc0u-9|rI7`GETFyp)VNZ<1*mPFEw|jx8I1^oLcEwu?'
        'fB1AelT(UnZT03F7Q&s1r)Q`*VHCW0D62QzqSpb=k~&?*n$g8;&?$$PkLEDEKdTt^WazOwXTZ)|>2Vm0qPdrkIO?rN+7{KE^@-w4+BTj#XF7N5(OtcGsX_n)'
        '-3={(FyGF~QqMxig>{)(c!!}&jbl>O42C&?t7t}0+#$P)aK(br>kj4W?R+atn|RKEV>fH@hCGrGZ;G`kU*2*vm<u;`)G1xVafgf-Kl8>AFkb6U2-;f;hQckK'
        'xzIck$Y_Q8^&<G$U3l!DWf7g>O3%9~da&1fPNh?rdXuI~u*|vh?vI}%Ua7YjKGUfhy^TxOaTz_=+F!%5uQNp$ox8j*(|3jjZ#zb9;f6e4chF5=NLU(^Do?qy'
        'jQaDMOeAzy*&_OUW|D@V-^C+!)7l<><{paOu(n5!NfUkUCrHCr1S<hw5p37Bb4Qh)S8~*Gc_RT|;SCQSmf({Uy7X-s9aPc15V~h_rtAK|A7Vw&gs-SP4;>e6'
        '83<MJ4vVZ2lj{L^P=(J)72fK$K7!6AkU!w(SE`(R`{N=!WL5Migq{}1)Zw;+?MIJ7=y}m|I;=FnyVQ^Cv}OVL+5|3wUzx%C?jk*IaZmssoGSc$sVa@1K<Qf3'
        '<I?TB(DX<1Q5C+%eJ1|0k7k8#{IP8Jl?T7*M$PZcIgnM_0FTVpTVCtgj#N$p_z|V>7bjfrrEb@a>~KQY?Y&2(+jpVv+mb)(;+v$3pNuMe#V6^zX!xjI>$_q2'
        'xMdK4pYK+P<A<blGxBklhj}HkVY)mb@LuUc=eJds(oN1sbyEU9qtXr0Z)Pnj-3@)ztVzIE%v#@_({EuZCwAL3HzL@1oApulGq17s+yDj>ADNcH@nXq=J9H)B'
        'K^NXj!L$9rzRSsvuH+=(E2`6X=lSs|R|MaJE`9{1%i51`7hpep&D$5juXy_s_!YY>0biLG`|g!LD%`#c<&SR$N#IuksC_rpAN4o;uBbo0juwEg_?t|4$K9Fd'
        '1;+uH1B*8)F2iT3DIGj>PX$>kAwX^f3`Foj6~DGABmp0#-~%_doOo6_a)ZCTk(-#h$vnJ}xek@J{rHs_h6H>~xIBDsxGOE--AHelb7C<4@be?i()bn2AOaty'
        ';MtQRFO1>YXR<`_tyB=nb9c>nK8XiakIHjnJWP1cK4Fvl@xiIWR~$A8_=>~Eghwv(dHco7_!Z_$z{_oSFXJaMc=q8kbp80XqaG6QUJ9Naz+;}N<Oc90;A`CB'
        '!E?8xnf_E_YQ6}(mx9mC6Ro_f-2H**nle5HRs1B?d}N=HbF4eAk)2-<c*mi+2?o3%2?Bf43Ih0*(*Pp)mD2!Be9!fkQ2^fQ!b=575V<?Lyh--}enoji@Pm}g'
        'gMq0$Aqv1dU3id!k6h*9ZJHgxPf-^?NNrkT;wHjCKYYz?5W%mw4NUyZO}tC}@YT#a3H(~>9Sc7g=2AWLQhB)ftU&<2lF%vvUkwrR@Ev<zwEg(Cv;!VIH-zV*'
        'AHKRHEr4I!k><gB-K5!N{7NK10=~Mp!oz3h9k5)g!1Z~u0DSEzj0k?^D2xPtB>*e|Uz=5U@R2#IWax*l%qkM_)q~>#__c%M0`N7}5rD6$4iBE2;>rt?1a6Ki'
        '6F%!^Qyst;%chEksXJBxzM?x!c(yy}oB)1hEg^zm3vu%BxoHQy2<<X_?KFl6e&x7?1b)r*NWe!ac<ylk-s#o|sz;Y2JG?A{AEb^hN6*dHV#Sc+@*zB_EZ4}d'
        'N8<YN!KuR6mO>KvNerI7CCy8OjNC103Ha(lRHFG}@a&uw3;p=DBbEa2HIGdIzUHy<;JFDg&i2FCB2*Iil?YV<zfhv_`{vJw&ySl~mBy(sukG3Wb{p;Nc}C{@'
        '>9alXecRC<%Y6Uw-2MzqenP{u6?)e0Z_l{4%63DFCr*ezw{9ox8OO-Awa5NKvTzsDH_IF&a0O$hz*+FVK5w6%w~r6^>z9Y^)9tum{|(Q+W9T@h%l7enThA>f'
        '&>r&Ji!w_^p+nc8ep1ir2EB}P(y~&-;uSA9dIVsvK&V`oz~0ClbIs4TV=j~mgK(eo5jX5*w|;v5W3xNuu9Bzi{f6GY{(WctO6S&(W-47bTohDXmZIWL><jPs'
        'n6FR?E1e4r3L;sGNT?72yV9wtUsA!9PHFvi*|ReD?Wu#ZucmoH#;=r0gX<_+l}b&^`U;V^vaGLOcqxA?My96Cuu`hf+{&`PO2h>fJPVb)QYw4gN~N!Sa5-C='
        'l~NVq=7HH)j<+C_R!U`aTP4$1J-6A&$Wg(SQmxx&UGA$$+u9l5RsB=PlvSzJtbbpv&gOyHSF*F&$v`nGcor&orBnyA)%EWySJ~Q^zN(e2X1TArWb?GlqXMVt'
        '7_(R-)<*wIsVHIda*0Xi#KGTJC9m0%F^lEd(<IYZ6s~#g*H;{_oeZz!i$6^P`pR*&j!Z!+)j&p9@h_bvW|c}l3l$Js$of-5Ons%VbmArcRQHcb=0snnuclGi'
        'nJ7gDPh4g6mDp)sF*C{FiDZ~HS>lOg`l@#{Yd~KWjP}TE>M5Aeyv5L0H=%i<(N*4{d7%MfRPsux7(uhA>BXqjY%`NgIIS~%Iqa=olOUD6Qc9R__09WIx0~f6'
        'M+MJ9rDn+l$$*$-qB)IcefiPNlT2TlajP=-rPDTtGrF>BbwXzGRL=~%(mb12vrddkJ`0uVYPKskvw2=dF)H~iRI0OoS3+eo%Rr0@o`p&^G}n~|+3LymWh*uh'
        '%p*yQ>)r0*`}*<j<>AXbbJ6<2B6yP^U`R0*VLO)xYg6_fjSbEe8+z6a4i5bgVMrN*hitM5HWgQ7dpE>nTrx3c`ZQ1Ngv9|d*oY|_XN@n!Yts-?Hke)Z#syoP'
        'Vz73=U~B~I9EO;RomA>&_SDYcAe!J(Q6DZ1=nTDw2q8i$u7<IBFhwt?Cn((j(I@Ae50G4u?+k{xGlFFsJ;YS__1+I5_-N@zj@s#qwgl>%g#b3El#A*LU<YTS'
        'O~!ZxV~cXg)O#1L2lSB|YM}@vlBkF=XuK!Bg3CqWus|Pzcf>f8keFMPjr4h-SAkfNLd?FXRYB5-K&{Vy<Q=tXDk>j_;7!hv0I9u2RUAj3C9oqTNs(kVZL9M`'
        'G?_T+i07jgKyehD^wAj;h#Eo+r4%!I=cz^D&_NNgtEwaT0SFV(kv687?M(b;)Kb#LNWaFplE(?>3dY&NxQUJzAs6DRDVQ_;Fpo-QLJZN8uyQ#b?Lcoc+8BJ!'
        'w%9EsY1o7`u8670VKJ&43}|8iq>jStFN+^00;L~=4K&1yS~)e9s}UrPi!?}Sn3J3mbvBfevVlYuNM4Q%OPuM3jfs@Qk|w&shp>SJ<-kN@i!<X`o(jVfDoHV!'
        'aaci-piVlKs2Lb(NX2n{6<s9WOh>UVt&y`66%VCt#6oSbS>fW~#&HN_SbQ4!R7!)yMBF55F~;INQ0+6a)DCS(WHwB|g5QoTb)?=|AT^9dRIbJ~Vz(zNMI9q?'
        'kkQDkzsmy&clmeJ6r>K*haP<Lsjx((G<a|-su^iA3pAFZ@x)OYRYfUo`YfiYJt+nvS!s7*CK|bR(1O>-1sPOo!m?QicJSHwaW0~X)fM&js&iD`zLP@1#4Hqr'
        'LoASH92zwcXwn=T69O30ts)nmhTGKkH`-cKQX4EupZZTdEv`Z)J4AgyIAbPHdYY_Bo`z^D?cS(pe+}TW2hmJLxZwWWZywkGdHzTj{CNI&zUk+MvAx@T-hSWg'
        '##PW{O|?pHmU*%w`|<8o#&@s6>$l$C{9LlFK7G6Y$L8hk+w<oB^(+ManN)>YPm+?S?fANW-v8ib_iZyJwAt;p`}~>Tr?0=P|9$tz<Mv;7yUp{%{kQdF(VG3k'
        'TciG>vwHr#d0Outwndi0>g#U%Y5nQpalb}1ql57C!|kVkZa%*}eBa!S9Q?L>-n?GT9?6=M>q2uaEk4Zj2hW?`_t&0ya)c(SK-(8uSl(~Gte@V0__%$3`7pa5'
        '&mYgfn%RAgSlxYHzx+A#tNuQXQ58|Hef6!`*MB&1We{(_ig54W*;u~%efE_@>4TG~Sox!qT05(fJ^qOc9heoh73tJ8k5IN#8X}nPNz1l2y>Hp9+~Dgg-`>_~'
        'mY#ZB=k@LO0%&jS^dOdOV<WV;VtVLEwiWYo-1~R1prH#|YZt!9>6V@*%nL2Qiv7JY0nQLJYMQWM<v8Y7%~EBCEFs^Lz07K@T^cB`&|0@(MBy6j(!AF0Ys+w{'
        '0}T76H$B<+jdctQq{c=c+FRijXGDg9%V(WrA~J@nnuqCqr|)}KXU4xDn)7RRUVr-DALf|yl+QX^7yOTfZU%<aX7R$-9T@I#*7NP4h1;1i4x>|RtBKNT9P}EC'
        'u50ox5~77i*uqj67!vk+ZX9QcctgwC=r8PvaTuG<>i2dp5EW;li_NZhOW_ZnZf9~zQLU}sT*E@RQ}Of+6(@{>7Y}9ihFkPHz*$nKt5`F-cnvz`@bb|dhWBR`'
        'qn->scIOP(c`H2*gHbg1@)1Y9)kxc-nzKGpoJrfpQ|C<QZauoI7cW%^V4%C91rX-jSy}2?=(w;hGYju9bg6MnikiVN2XGb52#PyoR}rpQFnZmgT)mxdg=rJd'
        '8F1`oE#8nv65>s<Hs#A(ZU%GVrj9zLYdG$Z@#1IR7y`y?-3dW^OTkdMr85_rM*<nGaKByzKf4Q${j)5hGhFF;H$@Njde5nJ3R7>=R0)<jci#Q+bHpq47Q<&c'
        'Rin3Y$vQ5h=UV$~IQDg>2%~eC_htId(BN&ys4d)(=j#r-=?e)<V^ZZQ*OgI!UXzK0t|?nYpU+Iv@bhbUq%K+8!_VA9vCGx==rL)c&;0~x_=;d9;46adx^eEP'
        '((|f~IxcS{;48f0!NU@KazgjLEu(`fx)(zCOwM#&9r#162%7K}mFJ=3qAdfV0^VVfHDYo-01vA0IjO>1-PT9Yx&QG8{QNeRlP`W;gomt(9)-};;+Q(zcCh{E'
        'Q3yRRdQOLx26*@Rah=vI0AHKHMer*#c;7Xo$1M&D;Db|zpD$IV@e?TBXnI__eRrAuXg;dK*SOEbU-r?g&}BcC?Y{Eh7u~4&bvXyJN*myj*?P-sJ=>AWNdP~h'
        '6#n9b>%G*)x{)1D=(@P~sC4`8(tTU<M_qiARPmEhg|GM|eRm8WwQGHs3m>-(0`T+Q3UU09lrBX+?(#5iLpDs8M+Dw0-R1nY%2K+-`KWG6z-Lst9Qw_yMWt(@'
        'kD4_J_=;KUyKed|Eak*5n&w6XJ1??6%6{ez)}9-{VB#awGB{o=IdF%r1U%@%dntIfKiGFK`O%e}1bjtx`mQ@aKIMwwThPUipmb0B@$CZahp&12BKQ?=Ujn~k'
        'mnGmU(_-J1@<)Z+cbEL}%^(T<N&vO*lKP|mX5a1f$JfyU@D+cP3GcW&^St0V0CQmRCdFm=EH$NrXYQ#WYb6B8jevm&KB(f?HiabMqZEAL#+DP$Do1Ycmp5_~'
        'Q#YB17c$qOvbG<;62p*yuL+lj?+tgQ1-#4XEptu`rXPNO#911@Vi`o>qZB-QQsjj(Jo`+R2)>mHB6;qv8P6y2pz2Y1Zj6Ts@7X78az8#eRrrd-CIMe@*qHFh'
        'Wj=4ecp1OKd<l5D?e1m#BnHnuT!yY6zjo9^0^Uo(vjcd{GnL!`o&<c2J3M&qb~MwUN=(fcf%j7InR%j>cZ<6}5M5Ko$DoRzq?(WH6LOAqy*0A)3j*&rG&jM3'
        '7bHPoPg+3$zj7Kt1ix|`fQj$9-ZBcnJ6(9GAPFLON0&G09>A|Cj|hH{a(OT?l_x|2c&7^wQt*+hJiJY_1NbTG;s>csOHABE80d$uxeX%t6}N$jpSg*5sUN<Y'
        'c_)EiOTA;^2g6*dXI?4~H=i{Kz*iDlCE%+eLLR<j&x^Jnzm|5ugXf0uJoLj?cccaIYdg|Bc(0o@yNq9n1W3SF_f~lL?7Rb(OBJ|2PZof$9fc9WuN;Muz^?>='
        'CE#nb3J*RqXO#^7@ReCb0={~1TmZjza9jYsraA)fHPzw4b5mS-VUobjab?11-E67@_+r^q(J*z#3cy!%hY8Pi2b~kZudF3R@M|GX9zHkifES@%hOeE*5W%k;'
        'myp1(nH~xFC<V_w4!}Fz8bS5wa%6{>Meu{v(dFp5*;=d^Qd~ZSCza(I`SnO#KR!5B_}WrP0zZktv$v#qiI9=IB`pD8U5H9FUksj|vtpqizjnk@0KVq23BcDp'
        'HXb}TA;#H$_*#TY0>2WWD&QANG=AUw`SAI1Gpo`#73Q@)yWei3ojuRUd_R4*2flAR+GCmTKc3s4fyqy3c(y{%+WqYr*H+nXNb$r8@#og<q&?#pxwiJ$Uq}}2'
        'Li%QzV+5{X>=ZZ)-q+{t)ARQ6;eP${uzk867wo^`*>?;b$8^~~o^R{9#RS?zetS`7sVH>l8q`nfIo+U_aZXxRidekj<wlPH>=g)=>k`--nPaZ`*>=o@QehD8'
        'b3WpRz3kRc&wp%or`%QYw7uWZ+t<JEtY7Ke`q50K>xPShipx?|+=+eR9Ut=*Dq*E_fk8neOA!ebB4AfKHT6p>xY8-D-!6Mr=Dt03Q1;a{FUa_nQfY7<C96`Y'
        'X<1((@>Z7h)eA4>Z^g*ev>8@P6`EUF)>nzRpn_+il2=M)k6Wqql@BgwOS4j{BHTPM`^xbaWYS8hY;LP$`l{zP8yPt&xKgTh+pNod6=_>L<GZSV>X@=Bm74YM'
        'tJT>&F#Ae&Hai(8Mg`A8C9jm~V79vcedQ`!`_fmnvehj2RhMj@mU&d*G#z6WYsA{<UnvzOY+f!g$(%U&`>NzMTQX*`JbRjC`ijCeul@Rp!?ly)m3;B1DL`L2'
        'uGWz$NTnLc=qmoDv&5`Y$!DPgVhdS+YKW<?^p#G$#GmT^G0B|h%k<SWDmxRU$l!^qjJ^^(%`0Xm89b2;vnESCkxXCpj%E$$tAf!UnN2+f6PmXe`syY$FEqN!'
        '8#FI8K#WRWDHS7V_B6d1m6~m4k_o4ErZ0!R)oT)@l2=Lz^R2#lU+Q+VT;!<WS*X-3nIIVulT0+H@vJXDx_Of6OEYd&=Du{==5R(=R;^CRES~C_VON@G^J><K'
        'QOReaQeDk<<z_a|%P2-ApM^?w_U}rlY-SmVQNgoNsfOmd(jZ$s*}iPW=7D)6X>q;VJ$zq3-n~40nP)CqKUf5B5(Eq>#v*Lz@?dSs-lMU>nPNlFy1~JrA0iA8'
        'tjQ_Igc*w(2i^`YX3R0>4AvL5IV=u{!A4BcIBR?%U7LsOO^%RUL<A@<rm=RwU~B~I9EO;Rja2Gn_SDSaAe!J(Q64T0=nTDw2!XJRn_-BgDLOelKuLY{E(b&Z'
        'ph;=k8ZgA15iHy2A*RBu_b}Mt4VdJea~TQ;HVuI~X(52kDdnQP0*Ql~@ALStXmSz9u_ITl2lSDeYN3cFlB|d|XuK!R!r0!)hrtYiI2|MX#v>Ld5PTYZNI<BL'
        '`h%t@mtfNn!I1?0$UWnWg}BGTQXlD`=)H9XMHdDFwU7cynOa-0)!`7REyNp4KKWQk*%?wuXACu%G$4jjj+vV2sYT$>K@qa6=_B|72olldY*Ng&r00-cd+LNE'
        '^(p2wbOUj0nQ@Q@v<H;j#{mo0OhNMi(VGxMv?Qur4o5rC+l)4n5@cI!7LqJ%!ekt=G*O!iuEBsN20-d3y#BKIVIolaF<4S%mtCX6)d-TlMMqyx#8pU!`cuk@'
        ')Zfu~B&8y|5@(uWV<OeCWCu!i+dy)1U?Q=_nQ<&nWnqbL5iJcW(pDP&MgRSfs2vz-M8$D<xl;UC4C7GRBWEWn9!ln5p*Ps7aA|NZcp9W>{8zE-N75iM5jTkz'
        'X;z_Awa>^<JG3E@(J<7FqMdFamQcsNC1XUE*SGSGIF2M+0?ah_ZK;g)U*^H5=`W#d5R!Tj$2`yoPlatD)xm@FQO#7-P$fN$#uGy`QT4NdgHxN5N^!(usLq&o'
        '*pSzTM<DjNsd2#aLr+F!oResNbw$~|>ReT~@{!s)F%JbvOOwvQ(E}vtFg7LxFr;HeN<0mo=@j5Xqs=9CwZYP`h+wF%#hu7BB7K++x?*Cr^h-knkt`tbf$UN#'
        'N}3&ij^*j^Xv)bGLH=}#C$7-_=5hU>=a1CEkLQo)n|@vx+q=!@?f1=YToFyySE~fGER+>Zl<!^{_x{!Ex8C0TT)wS7eY^k1=H>3&^XC5bTm=1@RESwm5|pRy'
        '__}`H|KMf!Z8Igb+3mLbT$<mfufMGSefP)X_Fs3q&GW<kxAkMun*GCDqyD0^dj7n5TJIjVMJ~bW>u&pL{psOxzg{$>xA61B?WcckKEFJC-`tHH{I+}Eyk65z'
        'W}lV@<kq|B^VGpxJ#Tj3Uwh)oCz_-MZC_}SdB6FxetQ4m<M#RG!|Z-Me?0$cX7@FEb@z4s^5@L2`uj9qRYbh@mAGbKe{;uwo4=aZZ{2&sv3&LW>??;-2`3S<'
        '@<%7Nc2+Ta{1X>CFe`8?(y3`qp=_r#L@?c-mThf%-?CZh!Pi&5y{*%XJ@vNEYu)Vy(B9bTp)A?PMrd!v^Z=4<E9RxS_wQgqLl?BxE_{#EEj>+`7hT>54d1`w'
        '3^Ajo2@6(^V}8{vRc6Q%@-5lRtk&A4fdUJybqhumuE8$N>+Zg`43|2<uwQ!9lYQS<$FM+ZZ1kbM6<%>hWEi-7)=4HJW4Nk$nBI5#zGro2{QIFfzjEjGr|<n?'
        'jww(1tfO_o|5)f|U^s0SFKpd`;SOg#-ws;1of+dWI<>Z%D6Pgpud(R5ChsCST6lylEQNs~VXx=Lah8ZTw49Cp!k!q1vFWUSZ}$Rmrj5Uy*&*+qh`jmryaT+Y'
        '@QqKmGr6Xy*49!FFSU^GR6IRH%LxPF#Y1tu;Uc{ba6$s<D%QL%UV~0KynHl@;k{bLs4YW}-8ln}-b#<dU=+>0e8g05HPsdr;H<9{XVSLu)H&0+TaQlb#d{S3'
        'Fz9Y*0jC%DmtPs{S?IX1Rx=ClFm$PLOp2PpFb8lI%?OG+d{+@}(TD)(?c6I&n|RKEX*X-}hCGrGZ;G`kU*2*vm<u;`R4ZM>agB@@KeNXWFkb6U4%%A^hQckK'
        '8PPn_$Y_Q8^&<G$U3l!DWf7g>O3&*lda&1f&ZbkCdXuI~u*|vh?(d%?Ua7YjKGUfny^TxOaUVU`+F!%5wKGK+ox8j*({~04Z#zb9;f6e4chF5=NVpo4LQlDR'
        'jr#MN3?+2s+9LXVW|D@VUnwMYVcZ^m<{pY&6t_o@NfUkUCrHCr1S<hw5p37(c}JC=S2@*jc_RT|;SCQSmf({Uy1Q-}9aPc15V~h_rt2ESA7Vw&gs-SP4;>e6'
        '83+|44~wi3lj{L^P=(J)72fK$K7!6&mOtR<H^ZEKiRB_ZWL5Migq{}1)Zw;+?MIJ7=y}m|I;=FnyPJ^fv}OVL+5|3wUzx%Cu2em4aZmssoGSc$sVa@1K<ReY'
        '<I?TBm-R>UQ5C+%eJ1|0k7k7~F0yR*l?T7*M$NDOIgl0G0FTVpTVCtgj#N$p_z|V>7bjfrr7j7M>~KQYCB#Ri+jlSU+mb)(;+v$3pNuMe#V6^zFZrll>$@oV'
        'xMdK4pYK+P<A<bl!SivKhk3KJVY)mb@LuU&>bF&v(uLGVbyEU9qtZp!Z)PnjU2%QXtVzIE%v#^o*>7PfCw6HzHzL@1DfdzKGjHSe+yDj>ADNcH@nXq=J9H)B'
        'K^NXj!L$9rzB|^BuH+=(E2`6Xb^GxtR|LN@Yk3L$sEc258N3l_er265f?x3nMer*gArqhLF!OHVT86JJwnXqNi!BNK%Csl}U-3$K@L-t2^{F4ewihRXUx{Bc'
        ';koYqG}ZJ}_*xi40KVexGvOWgU<7Y(0)RQNcs|K8e3tU4z%#eBkhKs6<OU!?1RqrKYkP7M@KFjra9xJPv&xYhd*_YZ#MDjZ*^$ikXRYnWulR!!@HOG`@V((K'
        'bb%FU@Rm6z2Gb8eKVdG7U$G1#@KFk$Jt^{{NS=KpP6Xdd#qd0L(~{?tcu@7IJU7I~g!k+NPPrc+oGN_9VUvKbIBZOK<T9VPUB8T9VZH>s+-ZYl{3Hg?KHG<`'
        'AHR0eMgrbT!L#G1%p<Mb_^AYZjXOMe?r8v~Kb4r8F9PqS;4||;aZLU2^BNA~_!w02lT`DOeL&H%Zc0aXdPm@$M(5^t@PZ@=>`5yK;8#NLBKVciI}_h?y=4@D'
        'ce?OWK@vpnhB|N3J%C?P9ufQ?<?>))Do=<4@J<&Vq~If0d3bxS2k=wW#Sc<@#+bNyNYD>oa~nkPD{cc5KXdaQQ$Kt)@lgW5mifrS4~Dr^&%8`3ZaQ%gfUo2e'
        'OTbq{ggku5o)>LDel6>R2hR=RdFY3)?nn#Z*LI|N@Lo4(c^SVF36OxV?yd0f*=Zjvmnv|5o-6=gI|?I$UpWdRfnNy#OTgD=6&`$K&MF!D;VZL>1bp?}z5ssh'
        '+`a&OO?3p|YpTP8=Vlo5!X$y4V$6iky2)$@@WqnZqG9Te6@ahk4ild34mu}*Us+3t;MYQ&JbZ4}2QNaq3|~8qA%b5yE+K(mGd&XUQ3{@W9DsMaHG=BV<;V^%'
        'i{J;Tqs!5AljT@3q_}(tPb$ec^2@=vetdAM@U^9o1bz~OXKzXK@=zmpOIiZHx)7CUz8E|^WynH5e(i{*0DR436M(OIY&>{wLX5Nh@U;k)1b!t#RlqM)$o#(f'
        '^WpR3W>zF~D$HwpcE8<5JA0my`F{Fr4}9Ntw8t{ve>}H81CyW7@N9*iwfoyMuC21&u*zeH%b#1fllF{b<l5R}f1x?lUP#|8bBy>a7&`^dg7@`#`}Dkhe7Ik~'
        'JZztC#|1P0#V(j-iXA`r`O7`KhWGZ6G8I*>iaL`{$a=LrryKM#+!<$k>#mH^+U_@30QSm+3ODG6`3t$PQf`=4mao*@nUA<(FT3^A^B<etDObfjZSObq_Vw>O'
        '>sLCLt~68Wx?rTB;<6MKcVb_7$H#nyN?7UKA5jp=Qba<92-ua*l?EjhT<P3w&@Ovc=Dt03Q1+FSFUa_nQe}1>C96`YX<1(#_*Rznm1{5MZ^g*ev>8@P1+rUN'
        ')>jC+pn_+il2=Mqr(3D?Rc|h5OS4ic;@mti`>G)qWYS8hYH_P%`id7f8yPt&xKb)L+^oxe1%X>T<GYHl>X@=Bm74YME5+K{nZAmkt@0P7QnO`(WI#?b`9!}A'
        '#i-y}sN|JW>Co2IQeTD7W?k+o^w~O-^%dl7_GEZe;4~d$*0;o(!CWcTaco{;GRd4c`1=YAHd``geL;JgWcuppH7}R@>glzU;Z@1;rzt>R1+&(XDM+On`{}Be'
        'rn4%qQpsnb0%B`_e`-{&uUeQ+h{>PoF*C`W=*#q#fhs!_rO4ok3$wneM9q#llMJ3nhFQiYo=B#z;7PLv^c4<i4`!#H8WaCNdw0LvxUt>=_*NGB`#|83`rKPN'
        '2n1PX&Z>2+fU@1Vi@o=bHs>UyoMoj@6e!J8pl$f<hsEK{JMV9_mQQ|HrrSqNoE$VdeImrkL8G|XS6PmF`uv8IJI%?(zDiqdKJ&}W{@%@W`?mj6yQT|%mF1|X'
        '&lothH}Ce{?k7K&%YBvURlZ7FCA;94DK7S8=GosHvu@u~e)1;M?K`tioy^_71Nr3Rj85N(+|QBO{O@*V(@x(Rdvco1FZNZISNSTfX|~h1v!1*!PcQaWmRI>I'
        't-F7x??F9z$cl@7mFZQ!O6$>Fr|%p+wUh1k4W1`2%>U>6Jl9pVeOo`RUbep+f3s(pjKj2;WQ$@poh|0`#<5+#9EY%2PA1bV%<`=99%#tNdGVt^IL*h!GGETJ'
        'Wxklqmh(m}n1pdYUrwVgmqnN~KF=gf$J6O7%%_WamWOQ8c)Vdbp3kSVBAYH|^L*C$X<i|Wr?V`~i;(Bj*?iG>?>XM&auQ$WEHCESEMGJ}QExGx=2`S&Ud-mj'
        'qVdCY;#bTXH(CETr|}-=lSQ8AlUcFI8{Z*bgmE@ohWPj9%XlY^Uz-%;Fq>pWwwS~}yDS?0>tZ}xPO?zUim+TPmW>ajh)*NF`pNR}f9Bb;af}lVV;UyKbTW^x'
        'G!%`a#Q3P<$V{`zB#vu*MUBr|n`Pr^QN$@w#D}tM4$WjS&KL0^O!MV5EE=a1VKJT;d3<`4!_Z}uMhc%y$06Qf{NMRx67t5^%V*=+q6kHNgjxKRSz}D|Nxa2n'
        '9MC+D*<lV8jek2IXJejav-s7f#eCL$h|B3DkM|IYe3}=H^Sai_Sj3k)4fAD~hY;t%V$t};xHuNeWj<Rh=F>21e4^OlZ=L^O+=}IR8h$XtC-d>NF*fxtxI9d$'
        'Y&M_GLwr)p=3)%vsPRF};~a={YuUK{d3-*LERSQl$fwKt-<cQVX*Qq5ml~(z_dnVAgNyi=#y?zySzO=C{KWaz_66f~o9FSjFS7WU;`GUy6MPwGe|*C6apke9'
        '%#Wr<m@neo2(bv{jpr0*<08+CY#xUt&kifO{w%WbBwH47iWfy*ghm;SQ!38f#dIFm)BLcw8V@RtO??ednx!ZYwHe-+7}>aJ%$k#@+kBiK)?g8<%4BgErsl(l'
        'Pbm&&{9^O@yz$Sc+I}ro={!!)MJyTFY}y#^JdZ1Jaj4#lxM*TkoSZmphw+ZnbaHs~hnm_Lw$?uw=Wtg4gGKY@Oyf<*ftwVQ#bnW_3~}B}f4CL3Rq0q5;v}7C'
        'lQ^o&<-GCf<?+|%i+V+=f5qZ3jqB_5Xx;p<hPN$^SuDlV9~6f8Ym;R*Ic!F8W6c`{rFD~PukUeE6}8IH_^g!>x0@d>oMIMt&BKeC#a%VN=ElbdOk$z_v-ls?'
        'n;)0kI8(zcEMrxP^B|7tv^l2n=6|?n#?2tko5O;NdrM<bWATf-;-9PdsDdwR5An}lxYhwZmQU;Vy>GJg-~Rii|NAf2c2#b6Z)J4|LbX^mT1=0=UuP6zgg&Nh'
        '@_~x%K>v|HQ`_j__3>Zj%j$JsK7Rk_5b=L%pQW>|eJgkUb^N;C|NaMFs@Jmqh03bh{r+7?Kh^n{^>3@6pLYMVs>=QL@pb*wcs0NO$M^sD`=9#DFZ`EZbhO$1'
        '^6OLiQm%g9RjYmZRBm3%$JI;u+tKe^KRvDXoAP;GZFl?C=1aNx@9%%t;*Z}@ZR(!?F%G{c*~Xvw<ChL0w*D)Bd`{-~2l&gcuZI`2d-$*Ts<v<C_kTfB6!T@='
        'Fyh7+tNtIG<!Dn@FWaBDn{~XEr|r)#+vk7P$9(j^Wwl%Fe%Zbp{>H;l?pN#Qc%!v%^lChd(Ze?0>-*~0s{D0b`F8xf`fs07<iGv5|5mU3xBnh?C;y+ObG3f`'
        'ZTqx6^ki@Gdj0U>Gb)?!pZw>~ef$Rfe|L7Zi15$)uYWrF{jOcRcJ11=YuBz_yLNrS>-yzS|M>XNz*hhMQ2y0s_xk*@|Cm^gE<b(=LWU~AXb?h(YD@?rs%RH!'
        '!cYH@76~E5PC<;kG4yl@A=at1NUSVE2qCI5A%v)+(jp;**m2GlV@L=ggd{4`B5@8wh;=~-A*vrCL|P<-5ZwqNgb+fAv`7dcgb=46gb;P(<kuWLL1~dBS)Ft~'
        'gb+e>;DiuzhDeKq5aRTM5JCtcL|P<-5RyQeCWH_|h_pzEev%MERAWL2QAMRiVzv`PtV%-6XF>?MQWcdJ2_b~&z{y?AA9IxuLM|-QA|Zq%)1~XB2_b|KA}tc)'
        '-5Ej%A%qY@q(wpqAx<p_A%qYjEfPWqA%qY@oLf3sl@<w6_Xr_Gg(QR!A}ta^2<fjU57LJ$Mu^!<2$2>EAw(ypHzR})VlObN(jvK|b)<q3LI@#*5Hg5fU0Re`'
        '2q7w)J0*k=LWs0T2qE&3J9Y1b5JHHwNC+WB`XGd;Y=jVLkq|<3M@EAXtD6u)q(x#+B!mz`2qA<>i-ZtDdN_^oQ#J@8gb*SvlH2WOjSnGKB{6>pA%sYagb+dq'
        'k@5&3>INCa6O<MSAtaeSI_O69W`vl%gpkukS|s)$LaYly2vPkAA=09%LI}|>xl=+2A%sYagb+dqA;h@~Aw*gvgb-byJ0*k=LWs0Ti0+XPLI@#*5NVMRLY#g$'
        'At8hiLVDhF?Xc1!A%qY@(mZJ)gb*Sv5<&>kOA|r}Aw*gvL=Q{|A%qY@h_py#Izk8`#4bY!A-z{oX^{{@2q8oYCWH`ak=R=a@tLTE5TdpaLZn4P2qA<>AH>rk'
        '#5$E02_b~E?k|3-6d{BVLZn6FY=jW&%bgNJ2qC1?4l6AZJsu%erO_bfGa-biqS7Mq*&T!sLI@#*5NVM(8772SmBjoZgb?EU76~DQoY}Yg+#5m&A%sYagb;H5'
        'Eao*6<4lN^ONg{c2qA<JqTeQj5NVMRLI@#5S|o%JY0+2_{Rtt25JCtc(xS9T2qA<J=Y)h<Da5Esi-Zv36Htv9A%qY@q(wpqA%qZ;+F6<LF+N6BS|o%J(!O(f'
        'Z;=o}2qDrUA%qY@2ys?sG>nf?l@<vh#7;rX4MK>OONg{chzd^#A*wMUgs7s@A|ZqjB7G1-2qDrUA%qb5$jB37h7&@hMM4N6dPPDAQP~KQ774La5Mo^rLWt@|'
        'h_pxuAw-u&NHA9kAw*gvgb<={Cxj3}h_pxuA>;;=V32v801#sK5<;X!VqYLc5>!c4EkXz(q|2@+EfPYAY)A+pgb*Sv5<&<egb+dod?M-<N{fULLhNqtln_D)'
        'kroLdgb?B!!)SOqgpeCsr_v%JgxtmVE$aFR(JRW2gb-<w5JE^MQ4&H3aVB6?rA1<`5kd$dgb+fcMM4O1`auXGgb*Sv5}h+4#Hu93d?tjDVOCLTkq|=c3p#M('
        '6Iuu%gh-3TsV^bcmpdhd5JHIe7KzzzGzhUS2qCJU(IDg^?=99Zo6&Lfuzg-v@2l5+`M6qFoBinXahQ}XiCu&cLWpWi2q9@!QSU?&LWrG$7<psp=@=hEtW#-`'
        'SXqP+LR4cy2vJ3)MM4N6tvgQ8+Y>?vAw*gv&S40#E{p~tMD;U1gh-2o5TY9)gb+dqkroLdgb?ENgAk%_bbigj6O<N7lGRD)LkJ;62TlkfXNa^&2q8{C2qA<J'
        'LZn4P2q6iiX+j7ggh-2o=qCvwL^URa5LHxKBxXAy#Hu93d?tjDD^*cxkq|<N4xHS@{4rMvA>_g$EfPXVGF`e}nh-(=A<`lt-kl+Y5JCtcL|P<-5aQH=5JCtc'
        '(jp;*5JCtc#JQ!DRcVnBb&n82R7gSyA<`ltgpmGv@*sW4VuYBzgb-<w5JGffdNV=@A@%~JDlL*bT1P4vA%qY@2qA;$)ulz5g%F~$xl=+2A%sYagb*Shxl{K}'
        '2qA<>i-ZtDqz^)f%0>v076~ClcVsjOvAPK%L|P>FL_!E5gb+fAv`7dcq=(ZOKV^duLI@$!BDvje*7y)&RTA@u5JHHwNC+W>5GjukqHd5uJV9xZ5JHmKql0cl'
        'Z$^mOO9(k#q(x#6BE-5Ngb>w_5F#zADufXIk~<}Y5JHHwNC+W>5JH@*5JIFyLI~0Ixl=+2A%sYagy<d#A%qY@2$2>EA;js26B0rQA*AO$*A6Q!5<&<eB+Zi+'
        'LI@$!A|Zqjy)+?&5JIFyLiE6d5JCtcgh-1-rXz$9LhLex5Yl@Ul@<vhgb+fcU_uCy7Ky!;5TA)k2q9_<Aw*gvgb+fA^g%owLabA1kq|;i>;B@WN)bW`Aw*gv'
        '&PE8azT7Dxgb+eH?Xc1!(c=+fRT>RqJ`+NSDk?1!pWQ(SA%qY@2$2?vlVL)LRY}YrLI@$gZ;=o}$eDe+&%Ggp5JHHwNC+X<&thIPG0ucoxr9iIgb+dqA^L4X'
        '2$2>EA%qY@q(wpqkrs^=(Vq}P2qA<JA}vabgb+dqaZX5xl|qcFv`7dcJ^|H;5kd$dL|P<-5JCtcshyP>ALC<GrA0yrA?-Vt_ZA5ugb*Sv5<&<egb-(CM#K0R'
        'RcVnBLhKa8+#rNlxr9iIgsAX@5TY6rLWn9VEfPWqA<_pSgb*Sv5<&=(kBmGaW;h{4S|o%JqE{q@5S5J(X^{{+1tHc2A%v)Ygh-2o5JGfWgamVy5JIFyLI@%H'
        'c0vdtgh-2o5JGM+2?m+h2>>BxFCj!)B=!YDBtex#)gputLb~jF(jp;*$cBUvLI@$!A|ZqjLI@#bz$c<!p|nT{A;j+HP6;7|5NVMRLI@$wF^q<%LkPLCbt)|q'
        'Ldacw-=eOM5WS-ONC=S@2_b}J5+xyo5N85LRazw08X<%bLI@#5S|o%Jryqn6LI@$!BGEY$Laa(c%x6Lf8D<rg76~E5zMumqKB0vWLWs0Toca=CeYsOY2qA=c'
        'Z;_boMuQORf)Jwm84W@%^4?<ovUc&U_6NV#f6r*YDWBKXb~pNbv<^oP+xQFbtE$}W-pcAd{)VIMdHiZzyLRn5)$3q9ZfbnI9@nm2yS|a@M!0E)m0k5%R;#!2'
        '%Xafrt~R^Z=a>D*#Ny2};+TvOLWpWi2q9@!QUBDE5JKz}#K;>%PsjKWVx3Bh#L6Os5TY6rLWn9VEfPWqY29&x-kuOb2qDrUaSlU>bzw9JA*!G8Aw*gvgb>{b'
        'A%qY@h_pxuA%qa8AA}Hfqw{MHo}jcylB`ZTA3_KrI&eY=IYXpHLI`pCK?os)5F#xSLI_D9O%p;0Aw*gvL_bLgA*wMUgs7s@A~D+uAyy?J<})FLT&apmi-ZtD'
        'bl~JJ=8w5b2q701X^{{@lIha*(u5E~2$2>E@$L*Egb+dqA<`ltgb=3|gb+dqkroLdgb+dqA<iwGtV)Z7sC$GEqCyfv2$2>EA%yhTlLzTT79+&$C4@+egb<<='
        ')0+`O2(cF!RcVpjQKzbc5kl<R#B(Qvs0o7@F=^54B7~@H?vxNh2qDrUA%w_B?$o^#LI@$!A|Zqj>4OlWvJpb0MM4PC9T^QmtZqUGkroLdgb>{|@!Sa^L|P<-'
        '5Yj_0?Wb%ILI@#5S|o%JlFs`zGH;sC!gD8t5NVMRLI@#}7a>I5AiY09X^{{@lG&q!ZbWZJh}laBIbEbhVh<w3x*&uQ)sGM&EvhPn5dD%nC4>+{h_pxuA%qY@'
        'oU0H*q(wpq(e=4gLI@#*NQ;E%9tk0Y5JCu%76~E5>4y^%LI@$G=RMaBD=iX22q7fRlNLe<A<`ltgb=+nA%qY@q(wsXz=RM&2qA<>i$ta)gb+gPGK3J)dli)y'
        '2_b|KLZo0q2$2?vy_FE3iAo3|Y6~GmS|o%JLWuN1JRL%;Q)!V9LP+cW;-^XxLI@#5S|rX!2(iB0DItUqLOSiR(jw905n@#u4PrhMLWn9VEfV`UAw;zyo;x9g'
        '5NVMRLP(MwxYUs5v+&#rA>_g$EfPYA&%M!a6G8|fL|P<-5btZqhQ^r?V&xJdEfPWqAw<7T2q8pTB!mz`h_pxuAw*gvM1MjEA%qY@h_pxuA%qa(oRAPJ#i&Y)'
        'gb+e{*tvWHDj|drLZn4P2qA<J;;hVQ7$2i5EfPWq@!ldKgb+fcMM4N6gb+ebKPxjn#>c2ii-Ztjry%AAA;iihL|P<7g(rj%)tC@MR8eV>5JCu%J_sR%5NVMR'
        'LWq21<Owmu2_e!VA%qaUA|ZsRY=lUQgxDzvu`UQ9MD-&?S|o%JqRS%YkGV<+A<`ltgb;l@A%qY@q(wpqA-9zTgUss$fDp5n5F#xS`vM`7ph}`@5kd$dU3NWb'
        'kq|-#mNjHUCt8FMLdYOQS|o%JLI@#*IG1yBC@m5~i2c`{5<&<eL|P<-5JHG_Pdpt$tW#-`5JHlv@Ilw7b0%h{RX_-l76~DQNR)&SLYxU0RcVnBLI|;I6VIIx'
        'LZn4P2+_L|LI@#*NQ*@0Y%~b5DhV;42_fWGs;IO`2qE?b9XRm`Erbw4q($P?mk{gAof1L_A;f!&#B4Vjgjg4Z5Y^9U5OR_C7VDSI=s0@VKCi3y)$6`|T&=6k'
        'e)Rb`Ov;wTE<y+)L^URakTk2PcOnTP#7;qsyfO52j1M8!skBI}EJ6q&sxcvisG`y$A%u|D9Vh7R2_b|KA}tc<FoakaMuQNd`WYWWq(wpq(Txy72qA<>i-ZtD'
        '2yyyB2vIjWzvkcxN{b}P>ZJ1_gb<<wCxnnQL|P<-5T_r65JCtc(jp;*kOa~+A%qY@q(wsXlY|hW8WTc@Dk?1!vz-uPRT5%86GF(9s;IO`2q8oVPVQp<n5%>k'
        'a$%7c2_YnzE?qB82qA<JX^{}`&JaQfA%qYjEfPWqacV&bA%qZVkq|-%A%qa(+|tRav`C1$M+hM*Bq4+lX^{{@NPj(fkUnHFLd;%5h_pxuAv!U=86kuadx24v'
        '7ReoTswx;E#I8*|cS4AoFo+S87R@d~h|1<p2_b|KA}ta^h<xNu-8&(K5F#xSLI{yQ2q7vPAw*gvgb>}4(ICX?CWH`akq|-%(OnbIoe)B#MM4N6J@nFk$_62X'
        '5JIFyLI@%0yk8^prui&9cR~n}76~DQ5F&XILeve?`xBHF2_YnzJv!({^k#&Zy@Zg{MOq~GAVRDQLI_d)2qDs<szM0SFS%1f2qA<>i-ZtD2qDC|3L!*VB!m!M'
        'pF1Ul5JHHwNQmx{5JCtcgb-<w5JH@OI3Xc~5JGz1bM3IwA|ZqjLee~GA%qYjEfPWq(MuCT2q8pTBt#EP2qA<JLWs0TWI93!A;d022qC>!QE8D7LI@#53MPaQ'
        'X_44l3Gtbzgb<>(5JIFyLI@#*NFT)0A;dbB76~DQwC*o{suUrF5JIFy;%tNv>&u-ILI@$G(+(>w5<MOvR;AG(<})FLsG`y$v5yl%R2$;C6G8})76~DQB-w#W'
        '4QW0L&z%rLE-ca_A%ytc8~rvRgb+fcMM4PizJ_dQoCzUTE+Nt)A%qY@^xK3GLZn4P2qA<>i-ZtDq(wsXCxj3}2qA<>i-ZtD2qDf139(X)s<cQ5A*6?$%O{``'
        'LI@#5S|o%JLI@$w%8Z8bF{;ucA%qa`EfPWqAw*gvgb+dqA>{P4GUH=>jH<Lq2qAU~Vr~#ZtXx8*MM6|~LI_cf2_Zxkl@<vhgb?Y25JCu%76~DQ$VWz=5Hp+*'
        'A}ta^2+=DNLWs&nh_pzEoq`bSf)GMfKSHEMLI@$cEMoqctAr3DEfPWq(YF&q2q8pTB!m!hTS+j;yiNcJF?$Ii(ju`h5F!bxB&rr6gb>nY*OL|rA!J}#LpF4x'
        'MF=5;3__$uLI@#*5JHG^IVXqGA|Zs>f88k|gb+fcMM4N6gh=<q(;>t<l@<vhB$)~ybbUH!VrE(egb-<w5JHGVNeCgtnSfE176~DQ5W6<<+zBB>S|o%Jy(=Mv'
        '5JHHwNOaCdgAl8d5c8Q3LT;ssN{fULVqegK6Q9sR2q8pTBu;$^vA*0XA%qY@ythcqcB4UvbwLPG{fq`77kO{7ep$QtR{Mir>%V8T-;~emYP%bK{**WV_R+&O'
        '{=)mJDmS~gvU-od;V63^zZ%!BUAyk<I=DaAp1*6?uGNS1#-kB#nqg&EJ(kt#t^BgxJe8}>?)CX)|1q(6^NctqBZLs58WTcDnpM<4wIqZPI|VWF#?aF-K7?4O'
        '(ju|42qA>1#)J@}ib{)w5JFmaoS?TSgb+fAv`C!85Mo^z4MK?OXM6~e76~ClH$n&@gb*Sv5<&<e#OVhiMBV88nu8}OEs`Xwlg@__LWmBW5JJunX^{{@oPH2O'
        '2qA<>i-ZtD5=hg85JCu%775W$5<-Y-Ob8*WsI*ATc0!0%Nr?GO2q9OhqS7KEgb*D#xr_N@t`b7Xg+*E<gpg#qbiFhogb+fcMMAtgLkJ;+5JHHwNC+XssRbc~'
        '5JIFyT^1pP5JCtc>2%b-16o=n#7P1ngs6~&5JIFyLI@$(@5zJoA&U`W_7Xy*MM4PCiRsM<A%xfqjH<Lq?r0sUV1y7t2qA<FqF0v|Wfnq+%H~c9A%qYjEfPYA'
        'eB@5uJ0XM+A}ta^2$4PrAu1aoL|P<-5Z#f{AjIk>gb-<w*b@mMgb+dqA<`ltgpeLiWBim2LI@#*NQ>llyIJEyh*e3<A3_Kr(jp;*5JIFpLWsIS2Jr-?MM4Nk'
        'W{(cK5xp59W-lS+bdeT`J%|wNf)GMfKSGGKsHzY`^h@rP5JCtc(jp;*5JCuXu0jZr76~Cl*XK?NA%qYjEfS)8B!mz`2q8pTlt&05$<&RYBB}F)5JIj}pH+To'
        'kq|-%A^J%|2qDrUA%qaUG$Di#LZn4P^uUA=LI@#*NQ*?KBZLq_>@tK9a-}LNEfPWqA%sZ5gb*Sv5_>BlKEsU|RYI%+LWs0T2qA<J>4SJWgjlE2A|Zs3*8L^u'
        '6$v4P5F#xSXCs7IU+$C;LI@#Uc35eV5JKz=MuV6e#LOhb`jQrjdQJ!-gb+gXqC{FG)-@r-swCzQA%qa$w@3&f<jlU^=iU%P2q8pTB!rObXECpt7-vGPTtcKp'
        'LI@#*5dAhGgh-2o5JCtc(jp;*NQ=gb=uZeCgb+dqkrt&zLI@#*I42~;N+Cv7S|o%JpMYw_2qA<JA}ta^2qA=!)XvI`kMS|8(jp;*koKL+dy9k+LI{x-2_b|K'
        'LWr|6qhWlEs<cQ5A$AI4ZV*DOTtcKpLR5G{2vLm*Aw(6G76~DQ5b1*uLI{x-2_b~YM@F6yGn^12EfPWq(JK-{h{{HYv`C1Zf)MM15JFTxLZn4P2qC&GLV~$U'
        '2qDrUA%qZpJ0XM+LZn4P2q8C^1cS`$1b`5;mk=T?5<-ZciWqr9%y6SYh_pxuA&K=Kx*DTO2qA<>i@FFx2qA<JLQ?Li_2JSYA%qYoTJDq(LI{x-2_b|KBHa^D'
        'hY&L8bt)|qLdacw-=eNh=S<8@tAG$9EfPWqkthivgg6s0s?s8{){GA!gb+dqA<`ltggE^mgb+dqkroLdgvhhR+#tlvBxIoLOIjp^5c`7OjQE5WLI@$!A|Zqj'
        'LI{zsjRqmoB2n{=1|il3Aw=~v8iZUVE!Hoa(Q)*!eO_1ZtJi(`xLQ}6{pj;?n3OGvU4#%qh-yp-A!$}o??e(ph@FBMd1L757#~8cQ)!V{S%eTmRAWL2QAMRi'
        'LI@$PJ5JEs6G8|fL|P=yVF<A<j0Pb@^)o(%NQ;CJq8lNE5JCu%76~DQ5aRTM5Tb5$e$BxXlom;n)k)_=2q8oVP6#1qh_pxuAx=LCA%qY@q(wpqAqk{uLI@#*'
        'NQ;E%CkY`$H70}*Ra9CeW;-FoswBjGCWMeHRZ(e?5JHF!oZQ9yF;@v8<ia8?5<*BaUAkVH5JCtc(jp<=ogst}LI@#5S|o%J;?#l=LI@$!qArUNLI@#*kaRj~'
        '-vKQx65=F*5JFT)LI@$!A|Zs3>-XeA`jEv4F?$Ii(jp;*=*0A9gb+gP1x8g`BzLrqR4_saA%qY@2GOfai!uu#L}hcQgb+dqkroLdL_Tt-?wt@q2$2>EA%sXD'
        'gb<aD5F#xSLWu6jXb@s`6GDizNbHG(5JCtcgb-<w5JE@~r!juY1|ftHLZn4<yWOnuA;hXA<_{r+5NVMRLI@#J9w9{CAcJ^<(jp;*B(p~c-H6_d5VMyMa=J*1'
        '#2!S5bwLOrsvjXlT2xgCA^IhEN(do@5NVMRLI@#*I9DNrNQ;CJqU&>~gb+dqkroNjJrY6)A%qYjEy^Q=kYwscP?6MmLI@#Osn06Ev`7dcgb@8CA%qZVkq|<N'
        'UYZa>2qDrUA$nj!2qA<JLZn3^(-A@lA$A!;2)R-fl@<vhgb+fcU_uCy7Ky!;5TD^jj4B~k0U<<MB!mz`i1a}`9YU;AX^{{@NbCL*^ooQKLI{x-iL((xtS@&;'
        '2qA=!E<3EWNC+YJ1*1XC4Ps^zVtq-AL_H^j5JCtcdQl=R66=}}VpS6JhY&)D?^`5<5OQYU?sIPlA%qYjEfPY=^|P4QOpG%jRxTmZA|ZqjLWq8w5JIFyLI@#*'
        '5NVMRLZn4wMf4|x5JCtcgh-3hA|ZqjLYxy4Vx<tHDlHO1h)+N@VuTPv2$2>EA%qY@NNQ(g#>e;=RcVnBLP-10<-J8h2qA<>i-ZtD2qDB-nb9ylMparQgb+Ig'
        'F*gVyRxTmZA|Wa~A%v*Lgb<>NN{fULLWuN12qA<>i-ZtD<Rc?bh#5`@kroLdgy<CsAw*>(L|P=oPC<xuK?otLA0g5rA%qZJ79qi0C4>-Zkq|<NzMT+42qDrU'
        'A%u_{OoBn?bpk+$*-HqK76~ClPeqJ8A!fMIAVgXugpkB~4_%E>C4>+{q(xl>A%qY@2q7tV)cSB~kq|<N6D@a22qA<>i-ZtD2$AlIr$Y!C^g5Lm2_fVzzHd?2'
        'r*kG|rd2=)kroLdgh-Tx5JH>@7*%PJSZl_I5JCtcgb-<w5JH@O5JCtcgh-2o5JKcxVr~#(W)d>c^(8G5LWq4qZ$^AV3n7FMX^{{@2qA>X*G7X7X_2V;MuQOR'
        'f)Jwm84W@%k{0WiwTo}HKlru&dq(?B`Mj>SyV2)QMdNQDJ#6DIysxTqvwJJ6_xKx*vgh%uaqZf*YuA78Iv5Y*XFQF!@o??><8>q4G{efSdMvBeTlr<Xc`8?%'
        '-Rtwq{$pbC<{5EJMhGE9H710RG^?n8YDowob_!zTjiIMwd<d~lrA1<85kd%2jR_${6_pkVA%wK<I6-eu2qA<JX^}XGA;h{c8iWwl&-f4`EfPYAZiEm*2q8pT'
        'B!mz`h|>>3h`Q1FH3v^nS|mwUC!G%=gb*D#A%vVE(jp;*IQ<}m5JCu%76~DQB#@>FA%qYjEfS)iB!m#vm=Ho#QE8Ew?Sv4kk`VKm5JIk0MWsbT2q8Lfau@T*'
        'TqT5%3yZW!2qDRI>3V5G2qA<>i-dT0h7dvsA%qZVkq|<NQwu@}A%sYagb+dqA%qa;mQGfsMMBg)LI_bI2_b|?i-ZtD`s>Mq^dXB8V)hb3q(wpq(TVBJ2qA>n'
        '3yi9?NbYDIsbGW<LI@#*45C+;7G)Mfh|1<p2_b|KA}ta^h<xNu-8&(K5F#xSLI{yQ2q7vPAw*gvgb>}4(ICX?CWH`ak=PRnA%qY@2qDrUA%u_~PGkI(4MGSZ'
        'gh-3zcDq^QLx@#L%pXDsA<`ltgb+fcJVJ=NK?d;zrA0yrNoJ1@x)Hq@A!aWj<aCi1i9LuA>w*wMR6jz9w5X~OLi9`Sln_D)A<`ltgb+dqajrrLkroLdMAzp|'
        '2_b|KA}tc4dnAMqLI@#5S|o%Jryov82qA=!p7&fkth7i7A%u`LPg)2egh-2o5JL3Qgb+dqkroNj0~10BA%qYjEfSfI5JCvC%Me0H?^RS<B!mz`2$6ybAw*gv'
        '_EtiCCMqF>s4avLX^{{@2qDr3@pK5WPNhXc2qCTei=Qe*2qA<JX^}V^A;kJ}r-Tqf2<f!LN{d8~M~GEvG>G|32qCJdv`Bn*2O)$ILI@#5S|m<}2_aS`F@Fdl'
        'g!sNiLI@#e_U%6Rh7dvsA<`ltgj_$1dCkN)6Jq5OA}ta^2qA>%w+SIcS|o%JLI{x-2_ZyUG*(1^LI@#*5JHHwC@m5~2qDBdAt6=@F{;ucA%yq@R3k<RA%qZV'
        'kq|-%A%vuMR%U#Rk5QEt2_b~E?_AznB!mz`h_pxuA%qY@oRt|3<6~5%MM4O%QxJ255Mt#LA}tc4!V^M>YD@?rs;IO`2qA<>AA}G>h_pxuAw)hh@`RY-gb-<w'
        '5JHGvkq|;uHbSIDLhKZTSQms4qWTdcEfPWq(Pa@5%vC}NkroLdgy`D|A%qYjEfPWqxxpkDWL_r#gqXdA5NVOv7YLCART5Q;5JCv)vg=8Ugb*Sd5<&<egh-2o'
        '5JCtcgpdKBh<b(6A|ZqjyPG>Dgb+fcMM4N6ggD1A8lDaz<i^&iv`7dcckz9Tx;{emit-~NL|P<-5Ryrhgb+fU2^dvrkyvYl5JCtcgb-<w5JH@O5JCtcgh-1-'
        '=S&E(DhV;42_a;dRa9Cegb@3J4xIRe7D5Oi(jsx{ONjO5P6;7|5aPW>VzwI%LaYlyi0WrF2)W36i}lN9bR0cwpV!s<>UCc}uGZCNKl*$eCS^-v7a@cYq8bxI'
        'NSamDJCTGCVy7TR-WYm1#)lB=R9Ylf79oTX)tC@MR8eV>5JE`njuZ6ugb+dqkrs(_7(%QIqd^E!{frMG(jp;*=tc-3gb+fcMM4N6ggE^mgs2;xUvuyTrA3lt'
        'b<+6|LI}};6GF%tA}ta^h|>>32qA<JX^{{@NCIh^5JCtc(jp=HNkRxwjR_${6_pl=*-i+tDhV;42_fW4Ra9Cegb<<wCwDP_%vC}Nxv)r!gb<QUm#&v4gb+fA'
        'v`C0|X9yvL5JCu%76~DQIJF>z5JHHwNC+W>5JCuXZs}xIS|mi>BZLqYk`O|Ov`7dcq`#g#NFTBoA!aWjL|P<-5S^Ibj1WSIy}+nSi{y^hkqSl#A%qY@$RK)k'
        'X;Ee&gs5!pln_D)A<`ltgvdwk)V&iz2qDrUA%qa=gAk&!5kjOzLI}|v84W_LZbAr=7KuHP5JCtcgb*Sv5<&>+;WWli*&u`vLWs0TZnv8?K7?46#QY(I5F#xS'
        'LI@#5$|HoR8)OhqP+BB}kYx7gpc~Pf5n}cdLQWTHk=TO>u`UQ9MD-(tNQ<fpAw<9AP6;7|5F#xSLI@#*5a%j{5NVMRLUeuZln_D)A<`ltx<^6?A%qY@q(wpq'
        'ar)tegb+dq>3Pq!!%B;U5JCt^^Q46kLWs0T2q8o-O$Z@`5NVMRJuo4J5JCtc(jt-R2qA<Jy9^<O^j<}!MM4N6gb*p15JIFyVs9nHXQC29h}uF3kroLdgb*Tq'
        '5Ko5?>r`4Kgb>oYzxb(Agb+dqkrs)w5kjmlcS;B$gpf`<th7k<c!XG$MuV8ogb<>NN{hs2cMw7dA%qY@q($Onm=I!B67z=;LWu8MB!m!hX5a2}ZwMiT5F#xS'
        'Ldf;AnAc2<Ga*(kA<`ltgb+fAewz?Nq(wpqA%qZVkq|<pMPo(uCxj3}2qA<>i_#(?gb+fU6B1&j5ThzB5<-YiKs9275JCu%76~DQ5JE_5XJy96_!w1bkq|;i'
        '`_ARPMM4N6gh-2o5JCtc#95iqFg`|AS|o%JI|VT}2q9K3A<`ltDm)>CsK$g4qKZn3gb+fA^g#$Agh-2o5JKc5BTtAKP6&|}2_b~&6$v3kWg|pdB*acZh;=~-'
        'A*vrC(jp;*5M34_!CWPT5NVMRLWsVd5JCtc(jp;*kQ+>bLFRP=K#18(2$2?veSr{3P$f~d2qA=!F1wzzNC+XaAt8hiLWs0T2qA<JLI@e~iKtg7EfPWqvAelb'
        'LI@#5S|o%JLWpw=qv7cgLT+rGN{fULau?sXsOuv{uP8qfLZn4P2qBq7NeCgtnSfE17Kyb+2qA<JLI{x-2_eMk2O)$ILWs0Tbk2kjtCA4&nGiyTSw*EqLI|-h'
        '=)j3jXd#3UA}tc9zJyp`?vxNh2qE5EBxbwOAjG;Lgs6T-gOH27w^+ZdU3{zk!LRk-Gum&;=XJH+jXr;xH2(I{!#4iH`>HB8ySK7>kH6t4dmg_U*REZ=PUSjy'
        'eXd=*R{xBL@$Ub+5pJ4cWmi3x)#|PMvfVtDtIh89`DOnxv3T>0I3^>65TY6rLP(lb)IYT(gb+IgG4jUH(=k4TSf|n=v9bsugs8@Z5Tc4oi-ZtDT6dhFw<m-U'
        'LWs0ToWl@eT^J2Qi0Ws22$2>EAw)Mq2qA<JA}ta^2qDDj2O&h===_?4CnznFB&(CohY&)D4xA7|&Jbyl5JH@O5JCtcgh-2o5JD12(}WO02$2>E(N7XWh-yp-'
        'A*!gfNX&LZh*e35`Ai5QSE{1YA|Zqj9XPp*`D3mULdb<hS|o&!WV&>{G$Di#LZn4PygNe(A%qY@h_pxuA;hT#A%qY@q(wpqA%qY@h;vIPtI{GN>K-A4sE~vZ'
        'LZn4P2qFFT<U#t7#RxHb2_e!VA%y6}^k#$*LhJ=bRazu>w2o9TLI@#*5JCpgt4oVA3n4^hbEkw5LI{x-2_Zy2a;NT{5JCu%76~DQNFRg{m5mT0EfPYA?#O5m'
        'Vs#Tjh_p!TiG&bB2qA<JX^{{@NDrqme#!<Rgb+fcMRL2{tnnelswCzQA%qZVkq|-%AyOV8MBN~Rc!JU*A%rBeM+e=A-i#2lmk@HgNQ=ZCM2K}k2qCH;Aw*hK'
        'RR|&aC3i{)A%qZVkq|-%A%r+rA%sYagb<?ZbEkw5LI{x-3DG?gLI@#*5F#xSLWt83CnSUrLP*bht{qldB!mz`NSY@tgb+fcMM4N6dTBxkA%sYagy?|@A%qY@'
        '2$2?vOh*VIgxF;WA*A;zDlHO12qA<>!GsVZEfRYxAwCn85JJ=zLWs0T2qA<J>4SJWgjlE2A|Zs3*8Rm#l_G=?LWs0ToQ)7-eYsOY2qA=Y+F_+dqQ@h|sx%tJ'
        'd?thtRa9CeKD&buLI@#*5F#xSC&PpgtCE;Mgb+e}-y$J|kTd&spL;_HA%qZVkq|<zpT)dpVw?%FatV<Z2_b|KLiF2&5F#xSLI@#*NQ;CJA}ty#qCX*o5JCtc'
        'L|T*<2_b|K;+&8WD}@+UX^{{@d;+QwBZLq_h_pxuA%qY@QadX%KE}tWN{fULLfUsO?=2ES2q8pTB!mz`2qDhOjE3<ss?s7MgxD#Fxj_iAatV<Z2~pt*Aw)GM'
        'gb-C!S|o%JLZlBu2q8pTB!mzm9~pT<%y2@8v`7dcM6XB)Au1ao(jp;t3PP+4LI_d)2$2>EA%y6%2npsYA%sYagb+gX?Sv3Q2$2>EA%xsu5)3l0697WYUP6ep'
        'NbC!QNP;SfsznGPgml^Uq(wpqkqrqUgb+fcMM4N6gb+f=fKNodLTQl@LWteXof1L_A<`ltgb+fUV;BujhY)gO>r`4Kgpj-VzC~RhA$mpmkq{y+5<&>cBuYXE'
        'A<hJhs<cR~H9`m>gb+fAv`7dcPCp1Cgb+fcMWS;igjkh?n9qa|GR!I}EfPYAeL)9Kd_oH$gb-<wIQ1pO`f{g)5JCv?-XbyEjRqms1tCQBGa7_k<h{lEWivXC'
        '9=6Zx>V5UPFCSOyYO^1GJ`R(zC9#VTLI_cf2_YoSD(am`LI|-_5F>94Jssmih;=G05-W=kLWpWi2qCJdv`7dcq;<y$dV4|$A%sYa#5oKh)`ig^gs6VThY)Fz'
        '5JGe#gb+dqA<`ltgb+fUeh@;`jn1z*c!JU*NwPZWd<Y?g=)egf<P4D(2_eMk2O)$ILWs0T2q7eaG))L0gb-<w5d9<}gs8@Z5Tc4oi^Oavgjkh?n9qa|a-}LN'
        'EfPWq(Seh@m_Oz!A%t95q(wpqNv2EJOA|r}Aw*gv#Je+u5JCtcgh-2o5JH?<5JCtcL|P<-5JCtcggCc!vMMbSqV5qwhzdyvAw*gvgb>nSPadQXS&R^~mk=T?'
        '5<-YhOm9XAA;ex_RHa37N9#xhBZLq_2q9z;y}Gn0vk*d5Hg`%0A%qZVkq|=UBX{cF2_b|KX^{{@i1a}SQP~I~(jp;*=#GpAAyzjbgh-3To=6BGgb+dqkroLd'
        'g!FJ4<ELy8LI@#5S|qpI%^Dv<tV&}35JCu%76~DQ5F+IfLevd1h$kp55<*Badvwr^=*<W*dkG<@i?m4WL4;Trgb<?o5kjOzRfQ0uUvj5}5JCu%76~DQ5JHG^'
        '6+(!#NC+XiK6gq8A%qZVkr3S@A%qY@2qDrUA%r;na6&=|A%yh2=h|VVMM4N6grs@WLI@#5S|o%JqL(Iw5JHHwNQfSo5JCtcgb-<w$aI7dLWo_45JGydqS7KE'
        'gb+fA6if&q(ju|965=ya2_ZynA%sYagb+dqkv@p0Lx^=MEfPWqY29D^R4GCTA%sYa#MuZT)|Wdagb+eVryW*WBzinTtV*Ln%x6LfQAMRi;<GylA%qY@2qDrU'
        'aWYH@u_}rALkJ<n_bn1a2syKF_qjKO5JCu%76~Eb`dQ3tCdQc%E0+*ykq|-%Aw<7T2qDrUA%qY@h_pxuA=09;BKi|T2qA<JLZn4$kq|-%A<hX2u~LXpl@<vh'
        '#3!H{F+vC-gh-2o5JCtcB(<|L<70e`s<cQ5A*6lh^4=mLgb+fcMM4N6gb?Da%xD-Nqbe;DLWrG$m>Yx;E0+*ykq{N05JFUALI_bsrA0yrAw>Ehgb+fcMM4N6'
        '@{y4z#0)2dNQ;CJLiCD+5TddXA}tbPry#_-AcPRrj}U2*5JHG9i;!Th5<-ZyNC+WB-%bc2gb-<w5JJceCcz-{IsqWW>?MRqi^RS_h$N_zs9J;&LP(cgPg*2|'
        '5ZRCrLI@#5S|o%JLI@#*4ERLUE0h)qA%xi7+$kZ15F#xSLI@$mIfl{jbO<3gwoau*LI}Bw?_1RM5u#U=9|<ASA|Zs3Orj)&5aLY0s7i~(S|fxILI@#*NQ;CJ'
        ';`D<MLI@#5S|mDWLWosKi1|ziA;YYq(jp;**cWu*#3!^6LI{x-iBn%ftS@&;2qA<J?=2Fu-DnVET@XT4Kchj&Mc!MiU)C<Z)&Ahu`tKR-H|6uX+U`c5KTR8d'
        '`{-dCf8l*qm7CpLS-r>KaFjidUyW<mu3fwS>%PYLxOQ#*x%PZLufOs4HNs6Ztn8}CvRb{BU$&d4a<$pLKELcgCKhj=5yxbN5JFUALI_E-iu$LPgb-q<AV%I8'
        'dOF635bIQ0Bvuw7gb>x35JFT@X^{{@Nb8Oh^!9`hLI{x-iE|i2tP7(-2vPlv4<XVbA%y5g2qA<JLZn4P2qA<x{UC&>8=YTs@C2nrl4Nz#`4B<~(SZ{}$QdFn'
        '5<-a64?+kbgb-<w5JE@-X_^p12qDrUA^J%|2vLm*Aw(6G7KzzT2(c;&F`o$`<VsakS|o%Jq5~&)F@MZeLI}CANQ;CJl1!JbmnMV|LWs0Th<9fQA%qY@2$2>E'
        'A%r-!AcPP?h_pxuA%qY@2yt%dWK~)uMBO8V5EYUTLWs0T2qC1uo;*k&vKS#|FCj!)B!m#1nBI&KLWsS<s7j0Ej@FS1MhGE<5JJcxdUa`0W+8;AZ0?j0LI@$!'
        'A|ZsxNAA?U6G8|f(jp;*5b1*uqOuV}q(wpq(H$8LLac5=2$2?vJ&_PX2qA<JA}ta^2<hQ8#!uNGgb+fAv`B8Zn>9X!Se3;5A%qYjEfPWqAw<d}gs2;25KmBA'
        'B!rM;_UND+(VG!s_7Xx)7ip2$g9x!M2q8rEBZNqcstO@QzvNB{A%qYjEfPWqA%qa;DufVekq|<3eeRSHLI@$!A|bj*LI@#*5JIFyLI`pC;e><`LI~-3&$Yu!'
        'i-ZtD2ubs#g%CoBv`7dcL@!MUA%qZVkq|vFA%qY@2qDrUk?9B_gb=$7A%yf^MWsbT2qA<JDVPvKq(x$HCB$c<5<-aDLI{x-2_b|KB7G1~hY;&jS|o%J(z?I+'
        'sZxXxLI{x-iL((xtS@&;2qA=!PCKl$Nc4DwSd~VDn9qa|qKZn3#AkO9LI@#*5JIFy;$)Z*VpS6JhY&)D?^`5<5OQYU?sIPlA%qYjEfPY=^|P4QOpG%jRxTmZ'
        'A|ZqjLWq8w5JIFyLI@#*5NVMRLZn4wMf4|x5JCtcgh-3hA|ZqjLYxy4Vx<tHDlHO1h)+N@VuTPv2$2>EA%qY@NNQ(g#>e;=RcVnBLP-10<-J8h2qA<>i-ZtD'
        '2qDB-nb9ylMparQgb+IgF*gVyRxTmZA|Wa~A%v*Lgb<>NN{fULLWuN12qA<>i-ZtD<Rc?bh#5`@kroLdgy<CsAw*>(L|P=oPC<xuK?otLA0g5rA%qZJ79qi0'
        'C4>-Zkq|<NzMT+42qDrUA%u_{OoBn?bpk+$*-HqK7Kwd<5J^xaQMCvmgpe+~p0r2^A+jMMgb+fAv`7dcgb+dq8SsgyS12tKLI|<Dxl=+2Aw*gvgb+fAa}1;5'
        '=@3G0Y@JGrgb;EU-?ymiBSfz#KN3QuMM4N6nM6qlA;g)0QI!^nwMGabgb+dqkroLd#OVhigb+fAv`BQ$gb=He5c8Q3LWWsIrA0yru`lSriBD)Dgb*Sv5~sd|'
        'SYPgx5JCtc-diMQyU`%Tx*&w8enx|ki@dj3zidXw(Zlw6UA?bf_vPbiU2XQG&&Od>wj_2DLI@$MF(HJcSw+1QNeCf!3S#7qp{HYf2(eD3MPg+ULI_cf2_Zxk'
        'l@<vhgtYEBL2pk8A%qZVkvNAT#JVsVgb>xw_z)s35<-Y>gb+dqAw*gvgb+fA(+@(3y3zSH2TxF1BuQ2$oev>|5FI!ngq$JLA|Zr0{UC%8LI{x-2_b|ekfsSC'
        'gb*Sv5~80Zgb>x35JFT@X_1)igb=He5c8Q3LatOrrA0yrAv$n!7xTwlC4`U*i?m1xA<1;<dTBxkA%sYagm`y`5JCtcgb-<w5JHGk3qlAXgh-2o5JCtcgb?SJ'
        'PFAHwLexD%2vH#kA%sYagb+gd>&b)kA&U`W_7Xy*MM4PCiRsM<A%xfqjH<Lq?r0sUV1y7t2qA<FqF0v|Wfnq+%H~c9A%qYjEfPYAeB@5uJ0XM+A}ta^2$4Pr'
        'Au1aoL|P<-5Z#f{AjIk>gb-<w*b@mMgb+dqA<`ltgpeLiWBim2LI@#*NQ>llyIJEyh*e3<A3_Kr(jp;*5JIFpLWsIS2Jr-?MM4NkW{(cK5xp59W-lS+bdeT`'
        'J%|wNf)GMfKSGGKsHzY`^h@rP5JCtc(jp;*5JCuXu0jZr76~Cl*XK?NA%qYjEfS)8B!mz`2q8pTB!m#BA5KUJA%u{g_gp)yv`7dcgpf2(S_mP8NQ;CJLiEyv'
        '5JCu%775V<6G8|fgb*Sv5}A$=LI|<T5JE`rRa9Cegb+dqk%9>!L|P>FRziFxDj|fZErbwhkq|-%A<_r&bO^CdrA0yrA+7t1pDINNA%qZVkvJP6#QJilgb+dq'
        '>9oU2i$sq{h*fDci1|ziA*!gfNPKn&A%qY@2q8pTBu<72Ayy?Ze+VIj_`XF#2q9<o?LPO05JCtc(jp;*TtAC>&BQnpV&xJdEfPWqA%y6+2_ZyUB!mz`2$2>E'
        'Aw*g<Rz!b72qA<JLWr~|EfPWqA;dW$Ayx`8s?s7Mg!lwhBSr`zgb-<w5JCtcgrs&>W_*l~QI!@6A%wK=T;5wGgb+fAv`7dcgb+fUl^G4=V^pO@LI|-_5OaeN'
        'V&xJdEfS)_6GDh;Ob8*WsI*83A%sXDgb+fAv`7dcL_RX|gqY!k5NVMRLWo|G5JFToLZn4P>=cAp7laU^`Vk^65<&>kWf2n0RYC}n76~DQ=-UY)gb*Sv5<&>M'
        '!6X=DUMB#An7xD$X_43$2$2L;5><;3LI~-y>q(1*5F#5ALI@#*NQ;CJLI@#*kO7~FdWF&=A%qaSn>!_h5JIFyLI@#*IL9y=o(>`8#@4B{NC+W!@qLTBK0@@0'
        '@*^QcS|o%Jl1Y?=5JH>@7*%PJSZjn3LI@#*5NVMRLY#gOLI@#*NQ*@0ObD?m2{E4uA!L|UR9Ym25c`4-ocM$mLI@$!B5~?Vi1p=82_b|K;=M&;wi^vXtP4Vj'
        '>Sr_vxyXBq^~>7Dx7r{4TK_$x{ib|gSKHm_^QT$kZy!Bu<1f6gs&cb?E35bT8;-K)@vCv|+O=!fe|;T{$Dqc`^Kk82eQ<pv*Nt$~3@f|pv8+~a<(KW|sa$P#'
        'ug@?0kBP;bXT&iXA%qasm=HqJtfKy@B_V{^DTt9bhMtb`A;dbB7KxQb2q8o@CWH`GR9Ym25YoEi1id{Wgb+fcMdBQW5bMHd5JFTx<3otFNC+Xi5kd$dgb-<w'
        '5JCtcPCp1C>PF|+96Uj3ktA82bUuU-LUiDS5ORh{i-Zv3^n(yW2q8pTB!m!>K$<3m5JHHwNQi!t5JFUALI_bsrA1=46GE&?Ld<7E2)R-fl@<vhgy_J@UCbYI'
        'l@LNMEYcz&ge23Y>!k@Hgb*Sv65`z%LI@#*5JIFyLI@#FEeIim5F#xSLI@#*5JH?=I$4z#2~qb5Aw-2Fgb*Sv5<&>+uO|=Ehb%^j*-HqK76~ClC#E+egb-pc'
        'FsjlbxubQYf)PRpA%qYzh+bV<lvxNNDw{hcgb+fAv`7dc@{v1r?}QLSh_pxuAw>Ehgs5zU5NVMRLUcz)gAl8m5JIFyVoxN55JCtcgh-2o5JGx5jqy`92qA<J'
        'A}x~J?PiS+Ayy?Ze+VIjNQ;CJLI{!a2qEeQ8N?Hm76~CFnLRq_M)YQcn7xFM(?wb&_8>y63qlA{{Rkn_qN+j&(J#4ELI@#*NQ;CJLI@$mxe6gfS|o%JU7tH8'
        'gb+fAv`C2Vkq|-%A%qZVkq|<hemEf^gb+e{-gE7+(jp;*5JJ*CX(5CVA}ta^2+>OuLI@#5S|mgdOb8)_5JHHwNMt%f2qDBSLkJ<gS5aw^5JCtcL<%N^5NVOv'
        'TM6-*sDu!rwh%(3MM4N6gh(I6(;>t<l@<vhgtYE2eyS89gb+fcMdECP5bMjG5<&<eq|**7EfPH*Ay%c)Am%e6gs7s@BJtTBgb+dqA%qZVkvJJ9gjkit{2_!8'
        ';`<f}A%vXSxBJ{1LI@#*NQ;CJa{VmkH521Zh?Pr-v`7dcgb<?NCWH`akq|-%Aw*gvgb-=bSP}gRA%qY@2qDs<v`7dcgb?S1gjgxWs7i~35aJV1jTj+>5JIFy'
        'LI@#*5R%$inej0`MparQgb>ocb9rx(5JCtc(jp;*5JCuXR%SGek5QEt2_eKzLCg(8h?Pr-v`B~wPY5BZF(HJgqS7KEgb*Tq5JCtc(jp;*5c$Z+6JmxFLZn4P'
        '2qAh!LI_dW2$2>Eu~QIYT@XTu>PLvQNC+WBmqkc0R|z3RS|o%JqHiaJ5JHHwNC+Y129scrd7S_dV)hb3q(x$1AVd;WNmMOD2qC1)t|u)LLWpcg2qA<JA}ta^'
        '2qA?0Uwik{+elKz0r-x@cd&e(-R*YUZhQC=+zGPE-PK96j&1xWvthLd-~!^0khmhmvIjUIA<hW#WtiRl7?hLAj5DBUha^K1KM17tvl-i6UG>)cD-#bP<N=?E'
        'dWX^?A%qaSn=2)R5JIFyLI@#*IL9y=?hYa3k*!l{kq|<j#P2QY`Uuf0%8!H)X^{{@NG4GdLI`mtU{s|=VyzKE2qA<JLZn4P2yyyB2qA<JA}tb~Ga<yPB*c6s'
        'gph|>MWsbT2(d5dz=>~YA%qYjEfS}`gjip$ln_D)AwF9qX1mcK#JV7asD4I+kURNoasT1<=-8dM^RPOfY}c`#gjKcfK7Tt*%9g|~LI@#5H710R!>pn{i6n#&'
        'I|VWF#?aj{K7?4O(ju|42qA>1#)J@}ib{)w5JGO;adN#qA%qY@q($N!h7jw*Xb?hFKjTA)v`7dcx)DMMA%qZVkq|-%Ax=LCA?n7h-*fH`N{i$mtCP-$5JHF!'
        'oDf3ZL8L`O2yyyB2qA<JA}ta^2swZ>O$Z@`5NVMR{UjlTsK$g4qKZn3#B3*oSe1mB&x8>2o~o#{NC+WB2Tq>E{4rMvA>@ulS|o&!gXz-s(u5E~2$2>E@#zd9'
        'gb+dqA<`ltgb=3|gb+dqkroLdgb+dqA<iwGtV)Z7sC$GEqCyfv2$2>EA%xstPo7I3vKS#|FCj!)B!m#1nBI&KLWsS<s7j0E39Ta)j1WQyA%u_z(W^^~G7BL@'
        'Wpky35JCu%76~ClK60h5oe)9@kroLdgh(HR5S5J(A}ta^i0;T}5Mp%`LWs0T?1_XBLI@#*5NVMRLdZRw#`s${2qA<JA}x}~+szsuLaa(+{t!Y4kroLdgb*U-'
        '5kk}r@*wV@v`7dc2eU`#x)Hq@A!aWj<eQ7MNbEs`SQms4qWTd+q(xPQ5TajlrGyYd2$2>EA%qY@h;tP}h_pxuA-X<SN(do@5NVMR-6J7{5JCtc(jp;*IQ?)!'
        'LI@#*-1DAmhm{ryA%qZem?tfS5JIFyLI@#xX+j7ggh-2o=z$3#gb+dqkrs(eM+hN=*kuSI<ld{Ov`7dcgb*SH6GDizNbIeI_)b(p2vJ)IA<`ltgb+fc5900+'
        'Vx3Bhgb+e*++X~yQiKpf2$2?vvk^k9FIP$kA%u`y?Xc1!(c=+fRT>RqJ`+NSDk?1!-`zn7A%qY@2$2?vlVL)LRY}YrLI@##Z;=o}$UFA!zW0U@LI@$!A|Zsl'
        '|19P`6XQ&Xl}m`UNC+W>5Tf5Egb-<w5JCtcL|P<-5NXj^5&a1vgb+dqA=09>NC+W>5a)!1SSiG)N{fUL;u}zn7$JlZLZn4P2qA<Ja%g8|#>e;=RcVnBLdeZK'
        'm(LanA%qYjEfPWqA%qZTWk$pJ7*%PJ5JKz}#M~f+Sh<8qi-f4~gb<<{6GDh8DlHO12qDr3A%qYjEfPWqk&lc#A!axsL|P<-5TaKkgb<aD5NVMRI|U)u1tEl}'
        'euPMigb+e>S%l=~Dj|eOi-ZtD^zDQYLI{x-2_b|$!X%i>yiNcJF?$Ii(ju`h5F!bxB&rr6gb;F@T~Ashgb>+~5JCtcL|P<-5JCtcggoFAQSVS%B!m!RcXOqL'
        '5JHHwNC+W>5a$?1!`&f-JhF8vEfPY=llZ+wT^}KOMfs5sA}ta^2+1T$LI@$w1dOV*NUSwN2qA<JLWs0T2q8{C2qA<JLZn5ab0&mXm4ukjgb?yDtEjX{2qE?b'
        '9XRm~Erbw4q($P?mk{gAl@dY-A;f2k#B4Vjgjg4Z5Y^9U5OOD<E$%<ud+^!bAN+LxXS(Yu&cmu*bf0(1YtP=Dw&`D-Pgb#7oW<37`hmBy=iBebV~;)d*yI20'
        'ac(>w^mw^H#>-=mJ^nvEz7}q-hn2;uj;qO8JZY<0oK%bLe6#+~#Nxv<;+TvOLWpWi2qA}AMg3nb2_eKzL5#dHba#voA=at1NUSVE2qCI5A%v)+(jp;*kQ;ZL'
        'TyIYZA%qZVkvNAT#JVsVgb>xw_z)s35<-Y>gb+dqAw*gvgb+fA(+@(3x^e6GoV$b4B00$Fr1K$!5TXMogphX-X^{{@oPH2O2qA<>i-ZtD4j@evLI@#5S|mh2'
        'NeCgTF(HJgqS7KU+X*37B_ZZBA%wiADk?1!LI}};lP58M%vC}Nxnq$Q2_fWQx^%rXA%qY@q(wq}IztE{gb+fAv`7dc#Hj@#gb+fcMM4N6gb+fAb4w?y(jp=1'
        '9wCINkc1FIq(wpqA@|pl=hBBPMu^!<2$2>EAw(ypHzR})VlObN(js|6>qrG7gb+dqA>={y>e8ajLI_dWTqz-h5JIFyLI{zMT&Zg(gb+fcMM4N6(gz_#Wg~=0'
        'i-ZuOJ2D!CSlxsWA}tboA|ZqjLI@#5S|o%Jau265{+10w2qA<>i{$Zkv&M%ItCE;Mgb+fcMWSaQgb<=)+hquOj4Q==RzJb3kQNCc<Y4xx+>We2A;jz@gnV<6'
        '7KuHG5bJ^vLR3FOh_tAx5JL1zu9Of$2qDrUA%qY@2yw1L2$2>EAw<{bN(mu^5F#xSqI)ES5JCtcL|P<-5T_qbNC+W>kbB;9?Xc1!A%qY@4)dgi5JHHwNC+WB'
        'FHHy`gb-<w5Iry<gb+dqA<`m|=?Ec&5W5T^gxq@-l@<vhgb+fcU_uCy7Ky!;5Z{SP2q9_<Aw*gvgb+fA^g-MmLabA1kq|=2jr)tgRf-To2qDrUaW+DT_2o(l'
        'A%qZes~uKaBzinTtV*Ln%x6LfQAMRi;=4NtA%qY@2qDrUaWYH@u_}rALkJ<n?=2ES2zkf8-S^%QLI@#5S|o&!_n*bQXJVWQv2qEK76~DQ5JL3Zgb*Sv5<&<e'
        'gh-2o5F#xaE22Lkgb+dqAw*h~76~DQ5aOJW5G#ckRcVnBLVN?N5hH{ULWs0T2qA<JLJsY$%=j1|qbe;DLI}Be=knPiA%qY@q(wpqA%qa(tjuT_AEPQQ5<-Zb'
        'f|whG5G$7uX^{{Wo)AJ*V?qc~MWsbT2q8rJAcPP?q(wpqA@Y%tC&UaVgh-2o5JL2dgb<>#5h5)TVy7U)x*&uQ)sGNqkq|<NE{l-dTqT4MX^{{@h`yZ=LI@$!'
        'A|Zs3N0<b2nb!#bA!aWjL|P>F1wtf2l|<Ddgb+e*v+GHVgb*Sd5<&<egh-2o5JCtcgpdb(BI+GVi-ZtD>~5}<5JCu%76~DQ5aJxeXt+CskVm#orA0yrc@n?3'
        'sOuv{uP8qfLZn4P2qBq7NeCgtnSfE17Kyb+2qA<JLI{x-2_eMk2O)$ILWs0Tbk2kjtCA4&nGixAW)+nd2_eM3paUnqp@k4ah_pzY`VwM&xl%$1A%ysBk(lj9'
        'gAnV25Tg1S4MOhZv&H>~*P~;1+Rnr3e6n4~dJ<OEy8Ha?FezISy9gnK5Y?CvLJqTv`XrJNLhKa8$Qwg<$M_Ipol1+u$|8giq8bxIh$<>A5<&>MamUH^_Jj~Z'
        '2$2?va~MLb3!^~@QT>b$A<`ltgy=>HA%qY@q(wpqA%r;nAcUwJw|>vLJ18xZgRD+EA3_KrI&eY=c?Xde2_eMk2O)$ILWs0T2qEME(ljB25JIFyLiCe_5TY6r'
        'LWn9VEfTYx5MoslVm=c>$a|`y(jp;*5FI#q67$DgC4`VW7HN?XLJp=&*Gm&Z2q8pTB*dpPgb+dqA%sYagb+fUS`b1AAw*gvgb+dqA%r-$bh0Wf5~A)ALWl}U'
        '2q8pTB!m!he?56FeaK>jn7xD$X^{{@bYgllLI@%D0;4J|k|(r|R4_saA%qY@9z?G$Ey^r}5S7i95<&<eL|P<-5c$ZJx^_YcAw*gvgb*Tq5JFToLWs0T2qC&7'
        'qd|z(O$Z^<BC#hDLI@#*5JIFyLI@%Ea2n%p*&u`vLWs0T9&a~md<d~BiTOhaAw*gvdImxWAu6_AhLFd&QhaCi6TAv(kq|--W}nLK$odmP%w9ssHy3G<*n<eM'
        'E(jq+^&^Bxi>eACM8D)p2_b|KA}ta^2qA<J=PHB{X^{{@bbYRr5JCtc(jp<cM?wf8gb+fcMM4O1`r(9x5JCvK=RMaBD=iX22qEM!Pg)2egh-2o5JL3Qgb+dq'
        'kroNj0~10BA%qYjEfSfI5JCvC%Me1yy;o6bkq|-%Aw&u$gb-<w*jowlov4HmqP7r1q(wpqA%sXD#N8ppI+Yd)A%xtxzxZ3F2qA<JA}tbUBZOFAu9Of$2qCxH'
        'VWmZ)$0Nk5G#bQwCWH`GR9YmyyMquy2qA<JA}tap!-Np4l9)e)5JLRkA|Zs3ckJ7J?+qb@5JIFyLI`>PS<HJT#+eW+mk?=@5JCtcM88c4A<`ltgb+fAv`7dc'
        '(xR~<`V&G3A%qY@q(y0w5JCtc&It*zQixHN76~E5H=r6ZLI@#*NQ;CJLI@$`(9X(?kMS|8(jp;*kehcdpDhwX2q8pTB!mz`2qDhOjE3<ss?s7MgxD#Fxj_iA'
        'atV<Z2~pt*Aw)GMgb-C!S|o%JLZlBu2q8pTB!mzm9~pT<%y2@8v`7dcM6XB)Au1ao(jp;t3PP+4LI_d)2$2>EA%y6%2+7S=LI{x-2_b~&+X*3r5F#xSLI`<;'
        'Nidgrod6JG_7Xy*MPgqdL=sd<R4qaXA>=l@p0r2^A+jMMgb+fAv`7dcgb+dqdB7*4-l4Qe2qDDo=1K`6gb-<w5JCtc&M}OJyF&<hWb0H~B!rMB@q3H9K0@@0'
        '@*^QcS|o%Jl1Y?=5JH>@7*%PJSZjn3LI@#*5NVMRLY#gOLI@#*NQ*@0ObD?m2{E4uA>?6JQE8D7LhK7VaN-+U2qA<>i^QofA=Z~GC4>+{h|d;@*={rlu`UQ9'
        's-Mvy<W4?Y+<&<D;IpfLd}SApKf8FgZkQb}R_*5GwEMi%ZML)72lKdju~>cFS;ci*Z^P_^Dl9|QZq7Ta#dg!qk2^2Y&v&ZDe7%^pb=b6v`Lj;b&f87wELU+E'
        'R<WMP_4=b#tQKc+b>3MnR+}dM@Zvk2lek^A>rGpAw##K)b*78$ynfc1FFMDw#Wc)1i{++04YS?rRkP5Zb}!%OEFOpId~z19UNXJkPcJX0yA11ftP^Zj+xTjb'
        'y6bAOjJt~pyK7q1vD3^JFFNTZ!n}&>XPuodR&{z0bvzC8`lH!mz3HsOZ1*qY#rr;8)am+X?fm1;x{C9#Y8RcW(RkKr=bLz({`gruX{%Z6r02LkD(TU7zDdtk'
        'EmmnPHnHw3PtMnEl`eA@HgPvd=~?0rw-?v@tTS!XYoy@{X?%CD8jj=Zk=@;nSsT-P?@YJ#aop?%Z64-nDBJW0+OypS#<=O6hELkl?P+)KCZ~7Rw8z_YUnXgA'
        '<7C#JwwuX1-JW^9PGeLIv&+fVjkB;!V|n%OCe=2*^Z90y{<k_$Kbe2nD+hTm&(eSLqR9Kb*RQbNtU?-+Nwqj#&f@O+C#&uLZEEMsZF<#{&>IYQHzw=lG4w*+'
        '6xFyW>i#I!{cJoO*Q2s5ia|E6#)DXm$K!rpj<WtBhGA2T!Z;uGdqqF*b+2yqCVsN_w1awF<Yiv<vrvyhD9e0MO?&0I$U<I>Mn!K}Hq(5Xg=sNp>Y}V;J}&AV'
        'j7Rmf7hXSYx{+xX>^*bL`e9V|`*k@U#@Nq#Ss6pq@2B?{il!V6ve;C^B9?<*)5{0FELI_8Mcxc!lV0`BGq2)V8(-`_^SJ3({iYmUJWn~wW79NQ-5XTHycy@^'
        'u*`?!L9ZBxek`*hYevIiUd6#UjYX`>VfOl&t2EKyJnyGh3%~p2-+uD-pT79l-@o|k4?jLS`ud;0`TFx;e)a3WzWn1)kB(mc<F_w={;RKk{<ANC_m`ui?`HXU'
        'e022XpFe;3`(IrCv7@7GFu5F!50~e6ITE*jXX`k-SXq;_R^x0^oy6+nS8p;jWj-2@<8&BC*{Dd<HY>)xG=YjRNYiYbH`9Ka$Z5QX{c+W#=~nb(KQ?u*2%~&h'
        'bzfD>tFaArSZ=OOh_a}PA{&)WUiXWlYKFsl9Gfuek3$veGG<jV>^I}|HkxV_M#Dj!Cgv#3;UcT6QC7a05UEb=7Usp<zxEPoTBK2IvN)=;CS6LeS2W{ktn*&K'
        '><xz@D~meafKfROWyoR{`qd!DQBme)*&FxXyu{55fA<3?s~9e{cSZ9wNiXVg`=g73Hd(ADVIF4Zspw4NC$ZYTs>J(+ceja5c1!Z2_@@#!xt#91tJ%NVA6=^%'
        'mp}U957z1V-c05<Kd>8^$$u^MZ<VZzB2^5FBHi=LD%C4qUr?%ni)p(*S9U-Dz3=Z=lD$_w4a;TP@FwZawN3l_l`ksmx4)JC`){4%=d1'
    ),
    'solutions/I002/002_sample_medium_1_instance.json': (
        'c-rjU;d0|fmM+@=H{!g5L%$siWCEE0`c)<-6mnTTUFVidKB_9;>Dw{yeki+b6QT$MWF|#Q%M;U;T%tC~Ob`UONPPeLU;oc{-`#xqdiV9)mz%$Rck}oAyDuMq'
        '_;i2!`QhvB&yNqk+<(4(`1$L{pYA^0eE;ipAAb1X_aDA~{N;Xo_0Y9Bv~5nC(8UzDgWs<6!^5}FKW=~i`P-*YzsY~y{XDt+_m7WXzTR$c_rLCMKRkT-y8U77'
        '`aXtD$U~Du6S{w2@zeeN(@+27>C$)K{dNQ2eHXuf`EujmSN-?U`n0cfxqIe+bvZw~eCogX+59}ez0&g?R{m?d_3vB!H+o(0?|b_9>7W1n?U3o`$NQh}9`Aqr'
        'eE;R?nC@S{UE`+D+Y7&6|7Q60($j_i`R%v9e7OI7_xSPQ_RGVkZ(lz?eE#z1QP;mq>|AT7)UUVr@Wb5?A3uHk`p>5yY{H*E`r~l%_VND1!?(vTza2M**v4iU'
        'Hp7sbJ`eHFU-)wW_{;s%!DBykf9ltVuXmqrf4u+c?$-m$)Qvkg|LL~_$p82qzT3HP%f@+U+>SdJQnzzq><|3<&@Q-*uv>TBy~Vg&w;gt`7ItqX?N-~p$zk_*'
        '^6p*kx<gk>lM9o_oDW@X$Oj%<w|hVH<bHOCrhNAYd0aA^eRt^h56*M9TdNO;?(*a&<DuK{b}z);n`z^2vEAj2@z6H2`}?suv`nFC4$aeKbL{e=t!s#fuGY7Q'
        'Rz2=6;W!@ro!xs7@}cdn9}Zn@GNIwny5-5k*{vLgLz~*9z+|mboJ{ZTDjuAi+#Y;V4u>|-$yA5k-|6#`O}7n)o`#d>{^T~t=J)Y`?(Bjef4qOZ{rT?eKfX-&'
        'k~_nlef+<F>+bQxv#bC6_IB^%zp3A+v`_6mg{l1KvuoV^pKo`czy9{B(&pWt{m-8lc7N%pM--a){l2v?Shr`x{?&%C|2W6xk280Z$N7D!M>Gz5)a=O%6Y;|D'
        'rTwd={i&JkP+r)I|NYF`zY}@CeBLjg_si$~^8J4Ke!qObU%t=Fmn<~3HqCzjLH7F(a@c>6LtK9MyL8TH*1Omamrs7Gw(Sfr?bXr?*1TZh`%75M72EKlX<T^W'
        'sAp<g@lqC6-`V4yeJ{R-t+=0Ey&c2x8{NqdD|7|7m2+J<Zkt?o5VpSq+dsz3`^R{BzkJ>=pZCkB{qkwQd|LC2YA^5=_~_m5u;Oqrq*vbYo%#TVRN{EI`0ix?'
        'F}*-5juG1nT&A<_antb1kA7IOFUkFBclN0Jx8~hOJpapA!NZTzPpmkeWjc<Vfipe7+TjY1Xs+fkY8<cW81%RewfNIAzu`@?_AAh{quK9|dqvq_zTp**0M4^D'
        'ywLsr`=^Kh@7WAZ=J2=n_~h@IzfbJbA0emD{X-4u-8EWMy{}q5RjuAutsV+h4=+`JzKQRa@4Eu!56?|5QNF8LeyDoqhfuTn%+s|%^=EC%Lw^D|vU*dqc&u4G'
        ')SZ}A_0FfRYV};TdewQ)Rkz4obyaiKRn1jbHCJ8LzUr#>RadpIx~hGtRgEjF@BRVy*y=;g>O)htdMs4EU3;vTnv=`Vyz~{Q-qb8!bzVZ<iAh!O{LC>yiR!s('
        '^{Vrpt8S6G>Z<0dtD38>YA&^^-P%3y>D8bA*|T{0rf&IAw|v#PpV<o+s9tsA>u!^ECni<B^D{3`>#7fH+lFD)L3XpYIo5V1>UX8;hqb$#P^5mSTt8N>-&U^Q'
        '6{;WGwVQuipnO}me5hJJk9EuUb<5XX+FW;ObKRv)b(c2PUD{M^X}h(pp;Vy!P__I_`=&_wShf7z+lMmsD^Jf@s{F9_?hnK1^=Iz>P~`5<?AA(@k9Etpb<1}('
        '%MW#{=Q7pXxOTHoLy7vKa{XAjep|VISE_z~aqBs})8GAo?t=2;%8hgP^R)}!py#!-zx#pJ<Lh@->kpO7=R)Pv>gR4dl&Bvo*KaG=?+VrLU;dleSm+&k-`4Fg'
        '9I9Wc!_cpORnNoe^@qykbD{EMyK=|B?w#C$@-u&?DNuc=S$+1Hq(u2xw|rZ-e7C6l3m*~w<^CTZKYY4>_9@|X;3OSs<++87jhBp<Y;U_y(Dq7va$292o(^2+'
        '(CwxJ-Yuw^4vY_;tml>X3F*LnC^hzcG&VLaHIC-N*x0zn_=R_KA09q`dHD44$GfMK*iPTlg$0Llrq;OBIJ{9WH78-^b=Ka`LvKUd6V~pW+sUD~r@Nn}nVc@#'
        'KF!$J_?7lo#>U3RrQgzheZ2ep<?r{8i_YWo>~Ex>AAWp_9QpO%+wrE(7sw|!62eWLvye<~CFXNHmRM}Y+T)fb6}yqS2`hLj#U4v{+=O+-Ze(sdE_W+)%Tn-G'
        'ip^M@yP0%T>7(R}7v{8&lrMcSL%Ca-dob-OA2nQjE9*XT*dMtgJMEKW%U@tl`Uuw2_5X_x)Z9Hje*ER`)9u%fKRy3cO}81_JmfC5IrKTjcJk-=c9TO&AvQxE'
        '(=bgG+H^zTx8wF_ZJW~M(*|J^wm%$G2yq<ym?zmmn|6yak3$S?+wHbUnoYCtQrHar&~$0+Q#*7`oP62;*;U6)GY+|pZ3t~2`^mRsQo9+)oN_m|VHlct+`T#X'
        'rEb$VeUtj83r{J(aq<zpHf~Z3A?Fxl*T>06)Ry1GcA4VX_T9Eh)A!@#bO+0;l$qYR331qNe8Z4ZOwIDU(uX1UZS1=3cG`B87bSL^?PeIZlir2ghgg2q^QOte'
        'xZQxa+w-{H>btAhSYP*2jGL~{&31Rxg%pOa#1nkGM|s-wwQ>8r=-Z|l-`YZ?u-WdkLmInryBF{Kp~?e%;dScA`%icO{Bl}!q_MHF@oV?Up5k?Xxqo~*I{(+7'
        '2mUudeEadg?!VrC`|@k1Zr3zB-<!PI9;5&HIf<Qj2sc09efjMdzCM1t-?`zN`^U$J-`a4yC*HpK>F&R8pH8%W`*{E5<B#9&KK&jpyz>s>_dE4sm~c2HOt=~I'
        '_6Wb(9*2%?lXp%KuoEUco-a&z63;pL`eE0<)imKr>HLP$gquT|vXiwGCj17%gk=f8mn`8h76{lV8u@l9iJMoJo*EWqbzOfbbYCrrQ^N3De~w5Po>|M%5u<gY'
        'xEAhDmc5v+*z26-5lc>9ch@8*pK#$VMgU)Z0`PEw4?s5Vi=Qrd6WO@6U!}r$aW9;)d-dnoviD9kc94CEgz@u)8J{QHS(vdf<EuC<ypS;CUYPOGhYZ4uuOZAh'
        'tojV>+A!l1)l=2#ZPn_bX7#zVyZ5J8k2R~$p4+`d`KE69P`7;5xt|N|J-vF>iLbj&)}5GC_0G?w85gLYt5&Z%@44z0nX9g9uDYtZ>Z;~atGYVPs_zPvZ|j!t'
        'YL*|W-uWTatUhzBx~{q~W?{_2n1wM5V_sWb81totF|P|iSe>R;q<mAie5hN#>fF!lg$q=#I`MV4$+{Dhs^0mTm#1~rR|h@yCs&_)gK&EBP_g*j+k?}K_ce>B'
        'GR0+g&(@dSeN_Fc$?jeo(_1&Cw{A#p-HhJK5xtcYdg})CUU@!mk(^ICt8!K^AZNAirvkdTvV2_ia`iS-V&``IeTni-&GN%owffA|7YG=hOVC|aUV`p%^(E+D'
        'Xo7BEH$k_ro1oiE(3PMoLD$&0PJ-^Cc%4i3Q=*#E%H-a)>9|YA5_FA?jg5~ROVBkoHkP1kENSrFZ*Q?ef^J+{CtlcL%b~}W7bNKR2NHB!&p~5jV+p#(#>Vd@'
        'LAN<F;qa6%i!TqjEOsli3A*KOrPz!en>oDh`_giH&y&-8(pQg`C#V*?mAPdpcq_$b?ASEe{*(`tACsS2FAMlQQNY6~pJrToD}AvWnN0$Yr+oJ9!jgdd3r_;>'
        '(<Zll>e{C1x+YArjk<P|x@O3s=|kJ)$(O}LoJj&64<`ZlanlStNx+jRs%ePlun9TlxV;B$Oko-)HM!>aJQsMbX5Xb8htzf5Q%LM25onXUHsug<Hx5mIxXR^T'
        'YKP5uC<b_Wm6$ed-^acmh9(W$$vSQ-%1mfz4hI3xS2-92ynK6Ee$BZ{Y1}@Ka@uZq!!R~On0#5e%)+O%eYo4Zx!tU{Pq|@|S9UEM@7bR$PZ85?6SljzE{9<('
        '@q}-i&321x<JiP;Xq%LVH#TWGZ1)XqNNM{&!*(B@YTVw!kl^;&OIO>ieUCnUE$Z{w>0THc8(&b4@J_;SXu4;OuAA-Q*&en1bJ`w0O~QZ=MHA;sjV6w#L=(6D'
        '*mm0k$?d_>(?QY;$;5f*yIyOPi6`%w`a`cEsX3G+I{D7-<k;{{g%eL6*<_l|6Ha_EbT>68WfM=Pc@k1PIper+;x`aZ+zKatFX6;NIPseZUOi7>=ve}MpT&nA'
        'wM{O4rtHu8{u43pKN0hO`Mh5~@0U;e<<oxov|m2G5F<10|K<zV`u-fLOmTfy>e&)CMZSI~^7X<}Uax%jv|>x`Yb~kt*mFNUm!-!Z6%<(VU~WaiY<HI3{k0tp'
        'm(Hmd6ny@dwQGybeKtpzoSPf^i#^trn=3c>?8nv@lAAlUZ+DZFo4fvC^$q6ch7-Og@YlJy1*)g2)!VAoL(S?lCtPn&FCHrvpUv>88k$?8dZ=2x=Dg3v)Km=2'
        'J-v3-jj`&iq?&hqF1n{?R&IgfHRn9n+!S-o1<f@VG}m0vTxdbprk%zDS*k<L>NBs>C921&Gcyw(5Kgb&R;?atR?lPA>V4JfRaZ4vUDaH5Ra4bfO;uMlRbACo'
        'byc5#>Y#A>y7#?i@v-U#IUC<nqI_4Vyr{t0`l14ls(&?6f$iGOzb{a}ty?}+EkAR3R-}Aiw|w2D&2^VH*In9FcWG1IrA@__R#xLN^<_1lDXXzv*?-R6>E)ZM'
        ')nnD_q4M0MVs}5S{c}-!dimKu7!|4CRIVQ?*RMPObAKW!P`>WuSKc%$&rK?J_pduX_uU21mYJWXYW<nx!6N0mLT8>_ok6><ybRjo>dT<L&<xt4J-z-=xqL2E'
        'UIy)VGH9<OgEoHu*Y4Cn#-*}F4+ZtKSLmnY*DjfpCEhH!Z`YVX8)eWM8yjD6(41o=V`JkB$e@j4vW+h+em%T1Kjpc0&J5b{O4~_T@RsyY9_?VCW^8PH0k3Pu'
        '#>U3il0kdQH?fz8YMvv3w%m=Bnyz@<lC1nH+*x8M+hYT0Px~zK;&nOgGsSfxXlHMwTn6pz&6EqFoxhoKxxGi`ou2mbze-`+7an+e+UJ(e5O^9kW5`1qLl^p?'
        '4TrNByJnNyu6c?NiYX1De3ajc;L?86j6-f?8^ZSP^pmeD<n2QmbIRS=hGA&pcoj*4A#VDnZ&KfMA*R^I67yRsx^!knW3x#ib$#EbAq~TDc($LiZqs(T^0q<@'
        ')8(xYYg%KGQok9-F?D0NeFijrF28A|Zqwvp+-}j^4Sd`_3%aY=dS5xZwAplh-tL-)E~GGYC6*<Qo91bgiv76VzM5uyYYUOaO&@beV>b@{xZOomd4LPEOT9(C'
        'g7I|sopPVDsWH}3T9Q?|eH}TFLORJR&3T{N>&_}|Ps%FIU7teObh&Mtapw*4pJAo_&KK_1hLx^e@OKzgI(ct3Ia9}Zf=VZMb9%(xo|IJDEDF3_7*skrVUVQK'
        'OG_%9Y>=W#-*QxGo9kuXEzTd<k2u)B+OVH+(630s$pzvs-)&&({><-}@Au31`{nyJi9k)QP4g^)t6e(hGfQyqw8dX-+j#>a%qzCxMbju|R?MuJ**6$7J6_-m'
        '@Og3*(<|@yPL9+~B@TCs?@dal)3q14Ocxd$d?8tQZzD~%_909d&vFQ}<}SVdp71>Jv*(Fk6+bI}_Prl-i+A1KMTvL)^-ffacinApmydTXQ9V_y-d3$13RPbn'
        'fYNsb%D06+y}vsCq(J$h>YX1#&FV8x*8<gNPDj1_Cxs)cH#LjLn#DuiiAh!O{7lemiR!s(^{Vrpt8S6G>Z<0dtD38>YOcDfebrU%tFCHabyfRPtGYI5w@as2'
        'A8J;g3EC}DJr=6I{+!3n$>nEW`U+HUY8J0LFQM+lq^fs*=9r*F^<1@j)p^fVx5!*|Rddx<%~e-5ms-_s?H>5_>T^jfManmI%ZIw<tIqw*UbsN@suN##o2)xA'
        'sp_4dd3jn_UHJ2Cec{hX)qk_$&trk=ZPn_bX7!om=MvTXs@1EmYOcDfx$3H>s;io+u4*c^s@>XtP%2P<s9JueXH%qntXh6Hy|GCB%F{EJDt~cd<VEg&D0JGn'
        'VRd?AiSljT@?FjHL*44ROm!jl$JM`@5c}&+OkVqWo3Jj>IIb+eYL~n|?l}x4>UUM^50%U3LgnQdA6H+V@mcbWCH8(NvG+O>dz)8E=QMsl<0aeMHKzBT^1JCk'
        's&72-yXk;;D{C%E<-UZ(-cVue`DkoxEZ)i3*!T@4_O4AAH8wtF{8m$UYoyaQC%jDwE7#)E5_=EbR<|;xcd$=0Ha32x{gtt?vGJ=W_J$+FAy4^I_u_2Glg<pX'
        'ID)j?V~NFP?8wZ{RP09PCamDC6niY)aTC@RyOFu=xZJJGEla^$DK=xVJ2FW(6}y$$B;AufGQBwEy4<Z43phVMeE6gfb=3(UK7T53Xg9eVo3`n@F!oJ9`BZKS'
        'n;ddG^j$Y}Y5Tuv8e`iHecz6;8QM0bX}ZoPbYt$DZu?7Po_w3M?>24Q3{7miHn(wdf;tJp%Myg!P1pXqSY6C1H6c#Zn^O!S=NMzx$H|Asmfu95He(D;NNs9{'
        '5ROX>Ei=0n5`&j-J<G2-8(Z6Mn$WgmNPXzH^Dqh15-0qo;)LJcrK`>lj?-70JoMgi&yL&aj=%9i4rAl`-L6Av!rgvOaEg1>?PU(fzPau+;qH_);n<Jc!?u1i'
        'rtQ0yw39u$lP27@Mbd=R!H;ks+{GTu6P_l74rdP(o}7^2<UrwR>F(@-!jr@7l7YgLd7k9TPR@_AFj2S>D15<z!mT`EdBSfhPdF3^|BxsA$IPE2Pq^Bac|mc)'
        ';%!&O+ve4CdiuulN;~Ehs%`%1=-sA_-c`?>Ysm|<<N2;Yu<msxsGXc#``W3dSCHv?RQzDcjeo_CbUgn{?EA~5y@aRzvUg%t(z;`b_hRRXne8w31z60inAx)*'
        'HXgU37Jpg}?c3cX#o(?#3KN4X2KOpraMzu&bbS&;TcCVbv;0u?&d<c)7N|b+bS+SQCOYTzZL+CYJ65b6s?JKPdDmy+gbEbTHH+7r^IUUN%rzG@*IdwCb3t>>'
        '1?_7tXkT+d`<e^d7g|uMx380WyE@S^pIm)5(XmANrf&IAw|v#Pp9?NLy?WJ&ue(jwotRYh&d((}uBzUzd^?cB>DBwH)l=2#ZPn_bQ1!Jroh#qu$>}_*zMRhU'
        '<aCC9<q^(!diA*@oFe6$y5&RN@>S=4=7qdK^{NwJcblv`F{$dEpE<%APdRVJ>*paB$yJkU_eOH<+Le2>c09d&Q?+`mT0K;rn^f%XUw2~R>d?P9mZ;xVuAeH;'
        'PgAx2TuN|>@-s)^eSz}1P<fe%$JLjKc$Q4WesxUq(4Jm@s9Zi5DlakeJBg7JBaMycwyW+9#g3#Cygk9!-qz#<BN8Kxjg5_u8avUTv9a+5Bt}NNDB}xw>3h$I'
        '+iTx;ghKOt$%&D1!CSpUZ%GfON7|<u8ykB|XKZXNF>*f9>y)oUE)OSbOWn#`&|a~J5=+h3vFV4!Ze%w7u-L84rXQBOm0~mY`~%lZ*JUhrBXjFg?pEg3rQofU'
        'nz5sE98dbd@!}af?ZdT;r>s5cW1fqHJY%t2nceaCr+hB0PAX-8Y>?+^AM-jx_+{LTZ60!$+8p|vCh@CXzsYILO*^D9JcS4@%)We<qnJ0b8^@T(A%?bHoG>?g'
        '*RCe~GIyJ<*?IJR@mnZ!DW*-^Z>Oi<PD2{vkdBLaoSV>)Hz}m9@B1{QVHg%~2<6i+t7HWBn_(PNH+CrvO`pqeO9C!0B;YcRo91bgiv76VzM5uyYYTDJd6(Vv'
        '^=9%xW32;YW8({ow+yj)9$Xp5y?D#e4*Q9h`MTpR(<$+mU24LxeUH!%+k@)9i!a1m=A9Fxof2=kWSkd;TaJgKm(P=JIr+lS$=Q~ZBivWWww&Be*_N^`kIA;2'
        'oFnu)!!0Mzcj=bWEpsQ`^2*XJLvz*fmTiG8Zt3%Vf6exHCwYH&lK0E!{qlLgeA+Lc_RFXJ^67==|G58~FI?;Uv&6!LbM6h_#lB-jMoG2j`}>N3T{Mj~^I+FR'
        '?S$2LR(fi|{oQ%eQ(r&+>DpgNmoI6o7OyBf_1sU-^xBX9!cxpcn^t`}6m2Tnbnn1Nw5e#*lQz`iPs`ZZB;|1)QC%MA5qX?_SD^gixydEUcQwloRqy;v9%q5-'
        'Gf&q7)o0G2z1zDl9>`gsc&u4G)SZ}A_0G@aC6uV1t5&Z%@44z0nX9g9uDYtZ>Z<0dtJ+sx)xPSg_ElH4FSV*`13K5GaIFpKEKq$WptD5vSaoJ*k_*D=)!VAo'
        'L(S@WtXjRVTD|J3=BlfjtFCIQx~i$_s-~)|nyRkq^N)2DE?@V)*DO9(-5_VvElQN{3YA}<A<&#$e&&5yf$B}o;#KD*)SZ}A_0G?{VJ%TTSFK)k-gDJ0GFM&I'
        'Ty<4*)m6=<R<&FC_Mkhx`dqSEk@8L5@}X||s&hXVB!7DKsuN##o2)xAsp_4dd3jn_eQg$dyXtUE7W;AaWwD<pi#@h0H~$z5lyB>n4^_+0^s|bT@9UPYyR^CP'
        '(&oBLo9ZrYs=KtQ*wV^mKc>D+_A_O&uT3vrncSUMW{8$3KezRisUIuXZ!6dD1hWff7tH>hVD?q-rUkRV<zV($p#D&~d|p=ms08dK3A)acW?UoLI30+dX|Ke?'
        'fi&+Wo)*-P3+Ad@Fm4x|2JTQY`D-O$M+w-*#>N*Mb15#(*x2|260n0rV&hkO8Eh&Xs=wB_Il*J0Ijo)F8ZKZvIrLUFA4t6(?bD2njbCYhWo&G0e2od%C!KL%'
        'ad_xSr>$9>QCse@#9}iRk6e~hzLmN3Mo#+D)Z$escq_#o%dyeq#cpIan!MPp%tn)!yOm-ycBTyMBU7XENuRZnO<gaW`ma9ea%^mLdddLqbKi|k%3V86(`q(t'
        '+l;vxo)UTc$)+2}P3VSxOd-T=fk~!w-)-7>M2PhC($%C!*SNG@v%cw@)Hhv-DYkJaQ1lG3(JQLNO-g;+#T?qWy;EWNosksnQkA6W?S3omCPka;C6_8CL&xch'
        '$iXm5V`F3ES5AiB9>?ruK8L)Q4Bhv8*Ba7wCqw6xlA+t}`-?Dcwg>n_Zgx)1wv!CKb5_ez$<Q&2hJLYhy=ds>+{w_*!C>e{F!b9Bh90gz7`l-Q{l|ZDq2)r$'
        'g`V7tGvq>NvCvl+3*Cx^77IN!vCyk`T4JHaLcg&9$Jfp`K5Do3((%jHWWO%E_oqfozR9Qc>&Hp2cnNqLS<kg!D8qP`7s^$4>D3e4&k_zD$Fsaf3WpXBeHBM`'
        '7ZMKrhL2opzv8xSfupni_xi)|ibp)>*&4)b?^YMHEoOUtc`@5!w!agzEoNKHwwUeJ)x~VDkJ-+r7auAXp9$G6P(0S0mYH+Vw^bvy3ses^tItJj7pUG>tzLCi'
        'bJbPNRaZ4tUDZ@|Ra4bfO;uNQHe&nq@^$Zf&EjL#4RSW8phWquP<avCBDO_ri`W*ieYm=a?bYQ)Y>U`lSzg4ph;0$umFgFZ*uL^K-LSHYxNde1l#f-*my5G('
        '*FSj+)Groid7%7EB3^;&xlna6&qvk2@|fpzB{{%rKg1K(#q_TJ3yBcpp>p|LsJxWk<LXQ4z0j22x*@%FGkRB5AKR5LS#4XO{7gr%K=q+!_1UAT66Isv@@?Jn'
        '-J<f6qm3_eymotQuf$LJ-LxQ$bjkG(B}8`%5~$k+@i~&Cjg5_s=l9j-$Jp3da<sAJ=&SWosm)>K9G;R=9TvQ$lN@bqY;1fv`$l79<M;iRPIC1At-P1y=u^II'
        'C^=ekwB+dTmVV;6PNs8v?7s3$(b4NZZg}C*(I<TXYw7x@YVp)Lq!eN^<S`9l8qc;FQriuw%iS<GDJ+er9yT%N+>JwMQrG9>;&w~LQ*R&r7}L<FW_*gB?cY&$'
        'Y|NXsZ`)=&i$gb#i=&*oe!GBOj7`(GUDHhi<ciE^Xf`1Z+s$nlQi`b=7H<?GcOmt$?PAwWH|6CU%<^l_CM0*8IBcH;aeIe`kV5$_OK|n&1XuUlecTxPz8U(i'
        '$!~1V^7iT2Z=YG)o&6A>wzw;bvChw4Y=RtXV`JkB&9UC@ruIUsn`S@9dN1ud4C8g@Sof#oScf*Z+yCF>?R$>xdzqJVtoxmFJ(tR{Zk8nKUTltaUpB|OIZKXp'
        'h!+!NJvn=#AnP{}WS!(#%dwVYEsXY8l4JenK7U2hQh_i>LDnyQuIGi9&)MC}ioKy6>sQOMu9p@3zH+P=y`amnmScUk9Ba?nB1bx}vJTgN1oAq$ymHe|eipBJ'
        'wBpF?ET}m0!pA$87)Rc`@>aIACsbp{@$A8WU-SN-7~CA>smoKBr+(swTKs7_gtxm%3RGWz%qCD>pt?YHf$9R)1*)$sFHl{e`s(Te)di}rt^Qhp>Rmj&`cSj_'
        'Oc+v$>aps~%p3*R%v7%$sa`cvy=tI()jaj8aq3mm)T@T6SIttd8l_$}Nxg26dd(d5nlb8CQ`GB*sMpO<uN$GhE>d%CgnEJMP0iv}=Oxsgm{j%7r><)CT(x@D'
        'dCyh1$Xs<*bJbPNRaZ5aTGiDN>iOjAvk~eg$~Se(hq~pf&i!0c`03TFPJG>MvhKvBs&{@aLVZ<r5$dz`MW`QD|5_r{L%%j8yg9x6Y)E*K`c38fp>qAY^Iz_-'
        'W_{JaC-znUpx9Ubi(+5*Pl|ojzbVGHW(xL!>TT8Pp=R}&u6Bv)ebwq!S2b5%)m(K|Q`J>XRaZ5YTGe6gOYFK6%f4KH7%QE(_Amdg7z<R7HLK4ZJryZmcW%Z)'
        ')#KVbpN10kL*@Fha{ab){jOB~yfW~8_xnx@%8x4p-&dYsdhO?8!>SWYcWXazu<qcm%WJotb?3!CRKKfSzxMnzRqM~}Ig6C<N^P8Z?Ne)2`Lue++zut`$IA8F'
        '%JsWK_4{_^pWauV&AzSMP&-t=t8_O0zpg)o)9VkF%jZJn$9CnbdfOH#pBJSQ99w;;S$+0^vqbq=w|rZ-e0OZ_#4q>%`1s+|^T>&GAh#~bvoo$RUc0@uSK?to'
        'u5MiL*xLiwZx>wu(AiTDc{-4p+bp=BueF_&8hbt(8ylC(`Hkkp*x2|?ktH7<K7V=Gi3|CUzupzuMH$x^FWKJ0f|t-s_O;KccIDfSC2v#OmA@NLSi9QWNjUJ<'
        'bN6lEB-(B_31h*W7#kZK*LYnsHa0dc{g&?Q<K5>kf4_fRbOyyRlTAO~)H!v}<VHfcsdN6f$*shEj>i&<%~(8cSx!0M!Q$KKO5MoZq7=N9VvnUeZo*Fb%I4zd'
        'O1WE^Tb6>iQf$Vaf1jt)KCC}-VG7<%!M#|2p553mb2I6t(iat$-byTXBXjE?Px%Ds(uZ=|$5@wd%i}2@7+n0sJn3VDiyzEspTAqWGJo-Ds=LR>kH6e~y8Zg`'
        'r{^E33UM>GdB|OAbLex5lh0qoO$_7EH*rWg#>uA`+i{b+e&~nT$8k)P(`m)DX`8W4Pm$VjY}-i&Z{Eai9Ah4b7`8u}<SlQSg_p+7_LiG2jeTl|u8H~JHDkYN'
        '#v!+{4WaF0Kl$=c4x4ezDR*NVhM|ea-I=*dx!XL=&mRvr7r%w=3JzV!O?aB{F}IU%$R1ntX$AZ3Z1vk&NyF3fFZ{(eZ?+p#?)uO*shgbCxy)pTW)tEtgggu>'
        '#ndc+w0#(I-^Q-%`{^dRd}CUE&ACgd-wfNQOgDBZ4NafRZ*{5LG<g`e8~b+KAGi0kD}EDi?^4@rx_<jS>b6g(6o#(EvczFChVAAS`*FMNHO*uP{}v`KjobZO'
        '4r%PRuM^{Te^F&id*L<h$NNur|9tjhwzjd+O<#&89~Ia9F*Y`Sjppj({fCEN?jN6y?04QL+-&!<&raWRv)%RX(YQ}3KGE;;=lhVGAHMzgU-w^czkRv?@z*ma'
        'HalOEyxG2G`13P6yLaU0yDz`}!q>-d_q#WA|M>XuTT6I1e&^<=yZ^p@ircw;y#Mm?$8UF^CimvI!S8qKkK4KV^5OpT-Q&lH$w|O&etvxT;qHfzpMHDevppF6'
        '^G6Rq{O|h@UqAkGfBQ6n-yXl*|N1^}dx#asuHS@lySHz4PPcyZ<^J)PUmr)>IoHF@*N3m$_ewwB|8)2H*Pm^F>CYd2die5n{fkcA?SxF;15Cc?JUKng<P^e_'
        '*TW^BBM7^7$9(9%w3E*&>>jO8zVsC)hb_b8{mt$p>keIQQhJg!FnMP&IWg#P=wtrf<Xy#*5Bg8;<@9)a^1gNVz2PKNU{W9)`eSQ1`Qk%3beE^MIk~WV*Ct<5'
        'pZsL<<^G{R^av&!&F=5V=FmD#za%}Gsqx@8JlVV^@2@9Un{;X>%N}>vaPn2v>F?~`gOCqxc#~dDIJ6PPaA@HsXGxtN&+h&tbcYH|)@t&7-!OfveCUBr&dD=<'
        'Rt|@@(8*L!PD?iln3z1_Cp(Er?{V@(oILv{H#)xb>h)_g>-Oinum5;<cz#?o>wd^$zn@#ZG<ADL)?R_6)3O22mlD&yPy3OAX}?z9zY}@CeBLjg_si#DMbL7+'
        'tn0;ji2Iwt{?&&4)$La#^A?DPe776Z{>1N>@Au31`{nx;NvM6OwPp7E53=8XkT33?mf!s@o%4xhr#Ah2UwcV0!E55v+x7Xs1w+PH+|RDw=6(EY`vvDqUvkLu'
        '2|L8257&kjFWw~=rPL<5=Kja7#L-9br$y=P@_gbt)q4+d;sXnBb7z-^SAJft3U_~V+3sC@<>_B@ToT5!9G9%QOR>4w*XrYT1!vms+Tq%daV~io$I(&gHD7q4'
        'WBc^CxkX>(c=@!sGqH}VJ~8@o^}cHLRJD3rwR)&oedZMG`SjwkV)3~X374qeRIMJWR<AklGtn%k7q2<#RX4_}vyy7w^_j4m0>yL9;x*?y*W46y%>~Uh7c|#g'
        '&|GLiSEtSOU4in2f~i+W&7EF-sCn0iP_cMFRxCcVPw&IY)tj2dW6k2B?!=_3cYfyOu0-`*wR+Wg&sDd`Ty<4*)m6<^S2b5%)xPSg_ElH4uez#zsa1_Dt9R-2'
        '>O;-yGfjaK)nlRRtFshhdvf`im%akko0`R|&P%8}F{$dEpE)KdQ9W0!UUlAc)h#ktUDaH5Rddx<&81d#SlbR?_qy7wek<ISsNa>UzdC!fOm2LrTt8N>-&U?)'
        'Dh4ceYY)u|R3B<qpF1=wP(9YHKKB=!BIWDO%~+`Vr6oDXB6mL&I`iJ4`mu8TwsQThYW<;d`CO>{>KyP;qI|4dzN=e4mntu-`>6VFHmkcWP<`f5Di$a|R4qTZ'
        'ZI-DYE7xx;*Y66|zqBOwxayNr!mf|2FYLNR*!5Alxy>tOWE#JpaeAZP9SGc5;)n8U<AOZh?m!sPTF(o@n&K;MCvtO*jg5sY85<ir52)N+<BNakyLLZiyd=MN'
        'ZQkvYI%^+SxPa}XTacT3XzVSWv9YnYbjHTU?<P05IWF4nl<!+FkIgN0BXfC^<!+?ZbR8LGeA2hl7OzQL>PF_)q})S^#U|{?49Hk4%6M+V3f@Yw#}d2af+o9S'
        'H!>SDe2)0nSngKJ#f!H`MzgN_&{dJl)O9(decXiH4k7eS*M}iK3x*u}7(+YeF~?z?WOjtO>4v^<$Jh*Q`z&WPZgL*_F@+Gvv5zIfHLoUF^bCQB<0cO=j_sI+'
        '*fo;?nB`Uaw25K6gxe}Pbwgg7fEe0MpN2j(G3D+5Hf>vcdULypY5RY}(8k<1Ay?jF%EX6OiE$Jddc^aiLSU#%3ok8=1bz0h)B4O~*>OAFyT{Q48ynZ}BpnI~'
        '&BOEf&oHJv8rr>(&>>xSNa%P<Na$0feCoQ*_N8Ln9!_>IgoO5OQ#B+sbniSQG#$()EE*Czndc)?LYqY)p$F%A5*67W5fa+S2)*Ep(CJ2el^LOph|oX&o6VVc'
        'C()9*NV=13$$!uMIkF`~Q)|<dEqR^WVd>qPY{}<)V%d_{nBsHXHo5FjV*hElf25N4k5ux0`Mh5~@0U;e<<oxowB{MrUf}D<St2=8D!4JfMkeR8*U-0`$=S6R'
        'xK0u-Uwj|Yze0TKnuF$e{@1U9#~-DiS#dnebcm7^C3zJGp~r2g<)4;sc$2K2vHbQzmeYB*hO?%Io*o!Bml|52da7Ezty(=4s(xu%YPm%Du4eh6>YX1#&FV8x'
        '*8<gNGD1Rga`mQW@mRBXs5>#K>YbknPbpD7SFK)k-gDJ0GFM&ITy<4*)m6<^SGBLYs(sZ}?W?Y8Uusnas$EH-+PXu@wSj5{sy8)@SDlwocVbf2J3n(wP@;OS'
        'TD|JL=c-#|uDYtZ>Z<0dtC~x#sz9~b`U2ICs(&?sYVF$1zb#O{ty?}+EuY7_<@>tj>n?4syR^CP(x$pgo9ZrYDz>z1Qx;PyP=2Ude&!upk@B%>`MIRUGW9D@'
        '&seJbrG+haMehDgY*kyLeym)-tz5sWT7RfqJ{Kx4@b9?#Z#M96_mg=G%8zT~DAz^8t&X&dV~P4*)%ru_^0`oXk#@(`7im`_((bS8uYO^V!|C;h%H?yR@?*O;'
        '>9s9Te&+pLf$Bre>a)irCCbOT<=eXDyG7*}=TNo_^5>lL#kknHsaED4UW=cS0l6fHGA$T)D?Kg9p$xB-P20+$G&VNAlCgb@v9a+5<WQP6W8=#?90)6~6ILE#'
        '9C{ntUddrgd*H3=<b001r!TaP85<jWOJ{6s{2p^Cj|@FL>6@dK0@jXAJuLTFVzC)JGR5trFHJ3;u!6Tz?6Dl1dU)C=mltozr+tEXaa3TrTba#pY)|=6+v1y9'
        '_u;l8!H26q<g@(2ob+Lz#ar{yA&wz##x@VROKlE)PLnM?#ZA+WedzMo<S=%_(h$eA>BlAx-Pp&r$!%I15Gcj*P;z42^iAKSzUe|tv7J1JySy1=2sy_XyFN}n'
        '|Fk01vD?J4?YnK2rtinemuOeyFBX~J&}_m}d`}*RlwxX@-<LiNxo>0FZ8y!fcH&_hH!<h1o%Jr{K13OgmvE^@hGXnD`Du%a+b2ffHqBehg-qk7k2$2V8;5@E'
        '`=QE)wlv_;o4lgq_-w}>d^pqCxPC|GP@ZEK_QD&t?}(q#e!^qSR}km;^v`d<_2Lb`c%wHT9)9}y)BV@`+rK|N-hR3NbpPS&{g1a_@BjPR_3l1>y8S&K^2_aq'
        'f82lge}Ap@$Ei+!J;m?N590XyLD_Hbv8KQD$8SBozuNs#`r{{0OZd~z-=6NyA2E}^zI)uhU25B$Hlceu9{=Oi2{#|^AHRP5`^OJ=+eh>1<KMr2{QO_L(|+^+'
        '-#<RwKK%6Y>r=^J&$oMf_j&tRcba#T<+%Cb<M!eH^Y-V*`=9R~eO$xX*q{CUxzX6z*x1<E*!b$21HZqIy}kSP-yc7He0q=f%l7i!4}0ISp8l=y_utz;<MF@W'
        'DeiO~o+aHpPqlN|WtUxc*=3hqcG+c@U3S@JmtA)GonPL)I87}6?c)@;|2`?;?T3eNpTEA4t-Ket+<Z?6A@5P*6<&uBLI@#*5JCvK8kxd>e*YI;%CMkjFvEnr'
        'ssz`0bJy9I?u^&*+&R5Y@LEX-A>`e>4iZ8LA?N8*nms}YDJ$)TU55}t2qA<JLI}D1E~R(Dgy?#`hwBi}om1-gED9ln5TB(agb+e%cPX7Mjga?q21W8dw+-{N'
        '_8nZQZ*zNZNC+WBmy!@dh%V*wE~VKcgb+dqA%qY@2qA>%QW8Q4A%qY@2qA<JLUbt!A%qY@2qA<JLI@#5my!@doEef3LI@#*5JCvir6hz9LI@#*5JCtcgb-ay'
        'LI@$`8dFo{s1ia5A%qY@h%O}|gb-4%-xzc$2_b|KLI@#5my!@d2qA<JLI@#*5TZ*-2qA<JLI@#*5JCtcx|D<vLI@#*5JCtcgb-ayLI@#*5JCtcgb+dq(WNAW'
        '5JCtcgb+dqA%y5s5<&<egb+dqA%qY@h%O}|gb+dqA%qY@2q8q5k`O`&A%qY@2qA<JLUbt!A%qY@2qA<JLI@$cl!OpM2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvi'
        'r6h!0q(s-bnClQi2qA<JLI@$cl)99J5OPil7j~W3eWY(=z25Wu5JCtcgb+fAE+rv^5JCtcgb+dqAw-vw5JCtcgb+dqA%qY@bSViTgb+dqA%qY@2qC(Zgb+fm'
        'SL&VLGQH9HDJ8Z;LI@#*5JHG9r7k5Qgb+dqA%qY@2q8q5k`O`&A%qY@2qA<JqD!euNeCf?5JCtcgb+dq(WNAW5JE0loR^XiLI@#*5JGe*2_b|KLI@#*5JCtc'
        'x|C**5JCtcgb+dqA%qa3OGyYJgb+dqA%qY@2+^e^gb?z6q%#|Y5JCtcgb+e>DG4Ej5JCtcgb+dqA-a_2iV#8wA%qY@2qA<JqDx5#A>?8tm<>V*A%qY@2qC(Z'
        'gb+dqA%qY@2qA<JT}na-A%qY@2qA<JLI}~NB!mz`2qA<JLI@#*=u#3w2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcM3<5fLI@#*5JCtcgb+e>DG4Ej6p~ozI%N01'
        'ut3ZhA%qY@2q8q5QkRktLI@#*5JCtcgb<=jNeCf?5JCtcgb+dq(WTU-B!mz`2qA<JLI@#*=u#3w2qA<JLI@#*5JGe*btwrUgb+dqA%qY@2qC(Zgb+f=wMZx='
        'W|a^^2qA<JqD!euNeCf?5JCtcgb+dq(WNAW5JCtcgb+dqA%y5s>QWLy2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcx|F(<gb+dqA%qY@2qA<JT}na-A%qY@2qA<J'
        'LWnM<E+rv^5JCtcgb+dqAw-vw5JCtcgb+dqA%qa3OQ}mq2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgy>S5D?$h%gb+dqA%qY@h%O}|gb+dqA%qY@2q8q5(p(Wj'
        '2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcx|C**5JCtcgb+dqA%qa3OGyYJgb+dqA%qY@2+^e^gb+dqA%qY@2qA<JT}na-A%qY@2qA<JLWnLUA%qY@2qA<JLI@#*'
        '=u#3w2qA<JLI@#*5JGe*2_b}#w<@7ponW2`A%qY@2q8q5k`O`&A%qY@2qA<JqDx5#A%qY@2qA<JLI@$cl!OpM2qA<JLI@#*5M4?_2qA<JLI@#*5JCvir6hz9'
        'vh!b8=sILxq~{Pq2qA<JLWnLUA%qY@2qA<JLI@#5my!@d2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcx|D<vLI@#*5JCtcgb<=jNeCf?5JCtcgb+dq(WNAW5JCtc'
        'gb+dqA%y5s>QWLy2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcx|F(<gb+dqA%qY@2qA<JT}na-A%qY@2qA<JLWnM<E+rv^5JCtcgb+dqAw-vw5JCtcgb+dqA%qa3'
        'OQ}mq2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgy>T0QW8Q4iF*<j{8o53^Aie*t&R{v2qA<JqD!euNeCf?5JCtcgb+dq(WNAW5JCtcgb+dqA%y5s>QWLy2qA<J'
        'LI@#*5JGe*2_b|KLI@#*5JCtcx|F(<gb+dqA%qY@2qA<JT}na-A%qY@2qA<JLdg5=Qtn=ywk&Uc`1twm@t?QfzTE$Kd-wR^%gx`OH!<}z2_fXy|H2hshY&&t'
        'A%qY@2)Wjt=3jmC(tBq@^wV7D68eq0ov-!WIj&AH^MnvW-p%VEA%qa(`{9HTqO0uP2O)$ILI@#*5TB*=E|?HqFW;3WZ~M99vnYfRLc9(VLI@$cl!TB*r;d2{'
        'abeG$aK>-(6G8|fjuQwWgy>S5D?$h%gb+dqA%qY@h%O}|gb+dqA%qY@2q8q5((DmJ2qA<JLI@#*5JGe*2_fWq#TlOnA%qY@2qA<JT}na-A%qY@2qA<JLWnLU'
        'A%qa}-X!=`Eg^&uLI@#*=u#3w2q9<eHwIlwLI@#*5JCvir6hz9LI@#*5JCtcgy>QdLI@#*5JCtcgb+fAE+rv^5JCtcgb+dqAw-vw5JCtcgb+dqA%qY@bSViT'
        'gb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JqDx5#A%qY@2qA<JLI}~NB!mz`2qA<JLI@#*5M4?_2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcgy>QdLI@#*5JCtcgb+e>'
        'DG4DLDZzCv<~oEBLI@#*5JHG9r7k5QguLhe@asO(x3OODd432Xgb+dqAw-vw5JCtcgb+dqA%qa3OGyYJgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JT}na-A=fMQ'
        '&Tsiv&r4ZKY=?vpLI@#*5M4@LN<s)Bgb+dqA%qY@h%O}|gb+dqA%qY@2q8q5QkRktLI@#*5JCtcgb<=jNeCf?T(USXB_V_mLI@#*=u#3w2qA<JLI@#*5JGe*'
        '%^o3y5JCtcgb+dqAw-vw5JCtcgb+dqA%qa3OGyYJ<UOB>(fklX2qA<JLI}~NB!mz`2qA<JLI@#*=u#3w2qA<JLI@#*5JHG9B_V{6*Am|WCxj3}2qA<JqDx5#'
        'A%qY@2qA<JLI}~NB!mz`2qA<JLI@#*5M4?_2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcgy>QdLI@#*5JCtcgb+e>DG4Ej5JCtcgb+dqAw-vw5JE^P35Bjh=4Z?t'
        '5<&<egb+fAE+rv^5JCtcgb+dqAw-vw5JCtcgb+dqA%qY@bSViTgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JqDx5#A%qY@2qA<JLI}~NB!mz`u2(`KF{^|SLI@#*'
        '5M4@LN<s)Bgb+dqA%qY@h%O}|gb+dqA%qY@2q8q5QkRktLI@#*5JCtcgb<=jNeCf?5JCtcgb+dq(WTU-B!mz`2qA<JLI@#*=u#3w2qA<JLI@#*5JGe*btwrU'
        'gb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JT}oX_LI@#*5JCtcgb+fAE+rv^5JCtcgb+dqAw-wbToFPDA%qY@2qA<JLUbt!A%qY@2qA<JLI@$cl;(;MLI@#*5JCtc'
        'gb<=jNeCf?5JCtcgb+dq(WNwdgb+dqA%qY@2qA<JT}na-A%qY@2qA<JLWnLUA%qY@2qA<JLI@#*=u#3w2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcM3<5fLI@#*'
        '5JCtcgb<=jNeCf?yj2O+>ICyl2qA<JLI@$cl!OpM2qA<JLI@#*5M4?_2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgy>QdLI@#*5JCtcgb+fAE+rv^ke&ZRq3aNH'
        'NC+W>5JCtcx|D<vLI@#*5JCtcgb-ayLI@#*5JCtcgb+dq(WNAW5JCtcgb+dqA%y5s5<&<egb+dqA%qY@h%O}|gb+dqA%qY@2q8q5k`O`&A%qY@2qA<JLUbt!'
        'A%qY@2qA<JLI@$cl!OpM2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgb-ayLI@#*5JCtcgb+fAE+rv^5JCtcgb+dqA%y5s5<&<egb+dqA%qY@'
        'bSViTgb+dqA%qY@2q8q5k`O}3yo3eP9Ce-dGe6-S&krGl5JCtcgy>QdLI@#*5JCtcgb+e>DG4Ej5JCtcgb+dqAw-vw5JCtcgb+dqA%qa3OGyYJgb+dqA%qY@'
        '2qC(Zgb+dqA%qY@2qA<JT}na-A%qY@2qA<JLJ0ZmF6HjUoeTf7^Nau5z0S>-5BHz%9zQ<Z{O!9isebdr$L$aPdHZ<(;o+D2$A50G@T}+g{NA|ivdb>J?D9D-'
        '2lL^w%bx${!)2FUwm)&%<;&gvC(Ws8v+3dS$NR_IU+(|$@x!P4+Yb-lK7akP-*MXe&|O&2A`2RZguJQ**Qv0Ny8K6B|NL6dop8o&j1WQydEM7RLI@$mSAz*5'
        'gzWy;o$)&4^mlo|J3&GSA%qY@2+^e^gpdoC_QI}12qA<JLI@#*Tz;3*yI?|ez23uhi095Jb$m{e5JHG=d=o+lA+@`daY4;!h6#C9@jNBgz25vdFC`&_5M4?_'
        '2qEMWx|C**5JCtcgb+dqA%qa3OGyYJ*DG%$@tmAzOCW?0LI@#*5M4@LN<s)Bgb+dqA%qY@h%O}|guFd*W=KK^A%qY@2q8q5k`O`&A%qY@2qA<JqDx5#A%wg)'
        'DU}0G2qA<JLI@$cl;(;MLI?@f#5@y12qA<JLUbv0DG4Ej5JCtcgb+dqA-a@=5JCtcgb+dqA%qZJN?l4q2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcM3+*Rk`O`&'
        'A%qY@2qA<JqDx5#A%qY@2qA<JLI}~N)TJbZ5JCtcgb+dqA%y5s5<&<egb+dqA%qY@bSZTy2_b|KLI@#*5JCtcx|D<vLI@#*5JCtcgb-ayb43Utgb+dqA%qY@'
        '2+^e^gb+dqA%qY@2qA>%QkpA52&p0A!mjhWkMwP<*L$8HLI@#*5JCvir6hz9LI@#*5JCtcgy>QdLI@#*5JCtcgb+fAE+rv^5JCtcgb+dqAw-vw5JCvqm*l*Z'
        'gb+dqA%qY@bSViTgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JqDx5#A%qY@2qA<JLI}~NB!mz`u2w=dG0%h$LI@#*5M4@LN<s)Bgb+dqA%qY@h%O}|gb+dqA%qY@'
        '2q8q5QkRktLI@#*5JCtcgb<=jNeCh2(xfvRgb+dqA%qY@bSViTgb+dqA%qY@2qC(Z=86zP2qA<JLI@#*5TZ*-2qENRB$y3C2qA<JLI@$cl!OqXzeflmgb+dq'
        'A%y5s5<&<egb+dqA%qY@h%O}|gj}ISvq1<Ugb+dqA%y5s5<&<egb+dqA%qY@bSViTgb+dqA%qY@2q8q5k`O`&A%qY@2qA<JqDx5#A><+@7P`(`%{LE)ek;7u'
        '`5}Z5LI@#*5M4?_2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcgy>QdLI@#*5JCtcgb+e>DG4Ej5JCtcgb+dqAw-vw5JCtcgb+dqA%qa3OGyYJguDj{g~Y59LI@#*'
        '5JGe*btwrUgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JT}oX_LI@#*5JCtcgb+fAE+rv^5JCtcgb+dqAw-u_my!@d2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvirPQS)'
        'gb+dqA%qY@2qA>%QW8Q4A%qY@2qA<JLUbv0DG4Ej5JCtcgb+dqA-a@=5JCtcgb+dqA%qZJN^?aBA%qY@2qA<JLI}~NB!mz`2qA<JLI@#*=u(<1LI@#*5JCtc'
        'gb+fAE+rv^5JCtcgb+dqAw-wb>=8l;A%qY@2qA<JLUbt!A%qY@2qA<JLI@$cl!OpM2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgb-ayLI@#*'
        '5JCtcgb+fAE+rv^5b{<fRI3xrGa-Z!LI@#*=u#3w2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcM3<5fLI@#*5JCtcgb<=jNeCf?5JCtcgb+dqA-a@=5JGnT>k3_m'
        '%!~9KLI@#*5JCvir6hz9LI@#*5JCtcgy>QdLI@#*5JCtcgb+fAE+rv^5JCtcgb+dqAw-vw5JCtcgb+dqA%qY@bSViTgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<J'
        'T}oX_LI@#*5JCtcgb+fAE+rv^5JCtcgb+dqAw-u_my!@d2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvirPQS)gb+dqA%qY@2qA>%QW8Q4A%qY@2qA<JLUbv0DG4Ej'
        '5JCtcgb+dqA-a@=5JCtcgb+dqA%qZJN?l4q2qAG#!h+ul?`D2NA+gmFLI@#*5JGe*btwrUgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JT}oX_LI@#*5JCtcgb+fA'
        'E+rv^5JCtcgb+dqAw-u_my!@d2qA<JLI@#*5TZ*-2qA<JLI@#*5JCufzg^1Ri_@0n%?}?x-#z~G_S={HA8+p-KYY3Q+w&&oUQaVDxCg;{5b~-LT&Kc5>hd3j'
        '{qt)*cfuLBF+vC-<aJ*M2_b|KpS&c55OO&^Tk=|+OhO1Dgb+dq(WNw3gb;G={YITJLI@#*5JCtcZ=*};T`(cKUhm;L#B=8o>JUN*A-?fV2q8q5QkRktT}tBJ'
        'hxu_{N<s)BUIz&wgpkYZQkp$N2qA<JLI@#*5JHG9B_V`dulW8uG4q5FLI@#*5TZ*-2qA<JLI@#*5JCvir6hz9pP(}vgb+dqA%qY@h%O}|gb+dqA%qY@2q8q5'
        'k`O`&dC#Ar^{HAy2qA<JLI}~NB!mz`>h&9gE+rv^5JCtcgy>QdLI@#*5JCtcgb+e>DG4Ej5JCtcgb+dqAw-vw5JCtcgb+dqA%qa3OGyYJgb+dqA%qY@2qC(Z'
        'gb+dqA%qY@2qA<JT}na-A%qY@2qA<JLI}~NB!mz`2qA<JLI@#*=u#3w2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcM3<5fLI@#*5JCtcgb+e>DG4Ej5JCtcgb+dq'
        'A-a@=5JCtcgb+dqA%qa3OGyYJ7bD@quJgK&^lhxyd!8Rc2qA<JLI}~NB!mz`2qA<JLI@#*=u#3w2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcM3<5fLI`nQN<s)B'
        'gb+dqA-a@=5JCtcgb+dqA%qZJN<s)Bgb+dqA%qY@2+^e^gb+dqA%qY@2qA>%QW8Q4A#X`SH8IbG5JCtcgb-ayT}na-A%qY@2qA<JLWnLUA%qY@2qA<JLI@#5'
        'mr|FK5JCtcgb+dqA%qa3OGyYJ<nqtNXnqJGgb+dqA%y5s5<&<egb+dqA%qY@bSViTgb+dqA%qY@2q8q5k`O}3Yl-iG6G8|fgb+dq(WNAW5dA$u2qA<JLI@#5'
        'my!@d2qA<JLI@#*5JGe*2_eL1DG4Ej5JCtcgb-ayLI@#*5JCtcgb+dq(WNAW5JCtcgb+dqA%y5s5<&<egb+dqA%qY@h%O}|gphNdIWttN{8rB_8jccMCLx3n'
        'LI@#5mr|FK5JCtcgb+dqA%qa3OGyYJgb+dqA%qY@2+^g~r6hz9LI@#*5JCtcgy>QdLI@#*5JCtcgb+e>Da{ojgb+dqA%qY@2q8q5k`O`&xl9R##H<oR2qA<J'
        'LUbv0DG4Ej5JCtcgb+dqA-a@=5JCtcgb+dqA%qZJN?l4q2qA<JLI@#*5JHG9B_V_mLI@#*5JCtcM3+*Rk`O`&A%qY@2qA<JqDx5#A%qY@2qA<JLI}~N)TJbZ'
        '5JCtcgb+dqA%y5s5<&<egb+dqA%qY@bSZTy2_b|KLI@#*5JCtcx|D<vLI@#*5JCtcgb-ayb43Utgb+dqA%qY@2+^e^gb+dqA%qY@2qA>%QkpA52qA<JLI@#*'
        '5JHG9B_V_mLI@#*5JCtcM3>U+5kd$dgb+dqA%qY@bSViTgb+dqA%qY@2qC(Zgb+dqA%qY@2qA<JqDx5#A%qY@2qA<JLI}~NB!mz`2qA<JLI@#*5M4?_2qA<J'
        'LI@#*5JHG9B_V_m@>V5Os}syKA%qY@2qA>%QW8Q4A%qY@2qA<JLUbt!A%qY@2qA<JLI@#5my!@d2qA<JLI@#*5TZ*-2qA<JLI@#*5JCtcx|D<vLU#TOg|0))'
        'At8hiLI@#*=u#3w2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcM3<5fLI@#*5JCtcgb<=jNeCf?5JCtcgb+dqA-a@=5JCtcgb+dqA%qZJN<s)Bgb+dqA%qY@2+^e^'
        'gb+dqA%qY@2qA>%QW8Q4A%qY@2qA<JLWnLUA%qY@2qA<JLI@#5my!@d2qA<JLI@#*5JGe*2_b|KLI@#*5JCtcx|D<vLI@#*5JCtcgb<=jNeCf?5JCtcgb+dq'
        '(WNAW5JCtcgb+dqA%qZJN<s)B^AZ+FbJTU-&-{dUJU@gGLI@#*5TZ*-2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgb-ayLI@#*5JCtcgb+fAE+rv^5JCtcgb+dq'
        'A%y5s5<&<egb+dqA%qY@bSViTgb+dqA%qY@2qEOJyOg^ZcP{+T&M*FJ_c}LUKHPu4d;Iut^SAHfr25SdAGbgF=k4SDhlgM8AOE?%!n2;|^Lyj6%Pza@vdb>J'
        '?6S)>F9-ACvdb>JY=8d_ULUUh@l2Xi(`M7d<B#``x4+!~<Ku@<_qQJ&zJ31sWxwOJ_o2J6phXrm3<-Hv39eINA9eYU!v6WSo;%@;+ZZ8)5c0aOgM<)5h_40{'
        'LI@#*5JCtcgb+e>DGybM-<P=#A*7x}*SX;9T-rS(HD)aMyb2+NkT?1oM+hN=_$(zMgb+dqA%qY@2q8q5k`O`&A%qY@2qA<JLUbt!A%qY@2qA<JLI@$cl!OpM'
        '2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvir6hz9B2SYLLI@#*5JCvir6hz9LI@#*5JCtcgy>QdLI@#bU%~=0V}uYw2qA<JT}oX_LI@$GRKGFkQW8Q4A%qY@h%O}|'
        'gb+dqA%qY@2q8q5k`O`&A%qY@2qA<JLUbt!A%qY@2qA<JLI@$cl!OpM2qA<JLI@#*5TZ*-2qA<JLI@#*5JCvir6hz9LI@#*5JCtcgb-ayLI@#*5JCtcgb+fA'
        'E+rv^5JCtcgb+dqA%y5s5<&<egb+dqA%qY@bSViTgb+dqA%qY@2q8q5k`O`&A%qY@2qA<JqDx5#xk!nwb1~N;gb+dqA%qY@bSZTy2_b|KLI@#*5JCtcx|D<v'
        'LI@#*5JCtcgb-ayT}na-A%qY@2qA<JLWnLUA%qY@2qA<JLI@#5mr|FK5JE^PNpIp&1ZzqNA%qY@2qC(Zgb+dqA%qY@2qA<JT}rb@2qA<JLI@#*5JCvir6hz9'
        'LI@#*5JCtcgy>QdLI@%6QbIK`&x8;{2qA<JUCQNM%5Fi;&I}Xss^U3Fi02L=gb=b;qS+vX5aP3xgb+dqA%qY@2qA<JUCPB>%II%!g!nr+v2DEL`KkA9Zr=eX'
        'gb;FRXEiZDgb+e}mXZ)c$mNLdK@&m<A%qY@2+^e^gb+dqA%qY@2qA>%QkpA52qA<JLI@#*5JHG9B_V{6%Ms_TB82>3_U>*caV-qM@U2XG1%9aez?*5XHW`u$'
        'Bt=b#nS0;HqXHQ%u==|m&ek)F?(qW#d3OOq2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJB!mz`2qA<JLI@#*5S5Y;LI@#*'
        '5JCtcgb<=q5<&<egb+dqA%qY@h)PKaAtaSVqCKguHOKjMxmGN6K7<fL2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@'
        '2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCvaK_ZcuDj|drLI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dq'
        'Aw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5Qz<LI@#*'
        '5JCtcgb+fAN=XPIgb+dqA%qY@2vI4`iV#8wA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+(<6isLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ'
        '2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJB!mz`mMYQPal)JlA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{dLI@#*5JCtcgb<=q5<&<egb+dq'
        'A%qY@R7ye!A%qY@2qA<JLI_bQ2_b~EE{}=!knhE}=MX{&A%qY@h)PKaA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<J'
        'qEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoMKQW8Q4A%qY@'
        '2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI_!%Np!eYWHX;gB<^*D5JCtcgb<Zdr6hz9LI@#*5JCtcgs7B+5JCtc'
        'gb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*kbEm;dwHBJi|5UD-5kodef?6dn`&P?okq;FrWqan'
        '2I2M~WK;=zdiXbL`agw#pT~Oa#DMoPLI@#b+~+|;2qDComxK^P2qA<JLI@#*5S8*@M{xEIA<nL}=axOwKabR7r;p>fEeIimICGK^LI_D)DG4Ej5JCtcgb+dq'
        'Aw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA!N$p`!oq5gb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qC#i'
        'IIETrLI@#*5JFT+LI@#bz}^@tB_V_mLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dq'
        'Aw;Dlgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+kV#6|GnqYv'
        '5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoMKQW8Q48S)#N{1k)`LI@#*5Ta75l!OpM2qA<J'
        'LI@#*5S5Y;LI@#*5JCtcgb<=qs+5EfLI@#*5JCtcgb<aI5JCu<rbKUI&V&#`2qA<Jm9l%KjH_P3nK>c8-GdO19YP2p#Pc8_gb<RdQkotigb+dqA%qY@2q9$L'
        'O6gomLi~Sl;=YmdeENGgw_Ar0LWtiJ2qA>1l-(<(=@CMR*DU5k2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q48B4qeoDf0?A%qY@h)PKa'
        'A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_grt&4v?tZI<~W}&'
        '*NTPChY&&tA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLI@!_NF)+dC4>+{'
        '2qA>1lqw}5gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFW%tA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7A%B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%v)uDkUL='
        '5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1lqw}5gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFY?!2qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAu6R=5kd$dgb+dqA%qY@'
        'R7ye!A%qY@2qA<JLWoLfdV~-{2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz5JCtcgb+dq'
        'A%v)ugb+f=QYCsjPM9+xgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%u|DB@*o+W=IGjgb+dq'
        'Au1&ygb+dqA%qY@2q8qJB!mz`2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz5JCtcgb+dq'
        'A%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dq'
        'A%qY@R7ye!A>T`Mkh`n)<TIbhcs_&>LI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dq'
        'A%qZ>k`O`&A%qY@2qA<JLVm84?PY86w{^vj_MT#2)!TKm*%eQ}?vIXMJa0b#;7~SowR^9d!{>&R=6U+Jv9`9hwzjsmwzjsmwzjsud>s?pZ~oRdt&if=actT('
        'FLhJC*S|N_pSrAeZ`;@Xd2w>m9U+8#T~;&PLkJ;+5JCtcgv>@Rd~0xYIA)kIA)`vzv$#Fy@-W~YkDc3(6P_yxA%tY}JV*#3g!lkMLI|0o+)r!|A%qY@2qA<J'
        'GW|;FRWKo{R}OoK$IdOsaV`oWgb?Ra5<&<eeOF4KmPSZEpP)$cyl<G#rLW*py_?%>LqZ54DkUL=5S6lfr8GT42qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_'
        'gb+dqA%qY@2q8qJB!m#33`qzfgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qAO))>Pl4N(do@5JCtcDkUL=5Yk_743&})LI@#*5JFT+LI@#*5JCtcgb+fAN=XPI'
        'gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dl'
        'gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<zpaCG45Z9zqBqgb+dqAw;EADG4DY=RQ2{Pr8iTE9dzTLI@#*5JHGbNeCf?5JCtcgb+dq'
        'Q7H)_gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{dLgp*|eZJ-6Lg$l8+z$yMgb+dqAu6RxNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q7w^N=XPIgb+dqA%qY@'
        '2vI2sA%u`Ai_fJbgb+dqA%qZ>k`O`&A%qY@2qA<JqEeb3A%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JK{i2h$*g5JCtcgb<=q5<&<egb+dqA%qY@R7$fV'
        'gb+dqA%qY@2qA>1l!OpMCL>`Qgb+dqA%qY@R7ye!(f0@;gb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2yreYA%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtc'
        'gb+dqQ7H)_gb+dqA%qY@2q8qJB!mz$;3sGLbj{nRYKDXmLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtc'
        'gs7B+5JCtcgb+dqA%qZ>k`O`&nXg15F;zkcA%qY@h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoMKQW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`'
        '2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoLfR)i2j2qA<JLI@#*'
        '5S5Y;LI@#*5JCtcgb<=qniV005JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l%_`rA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+dqA%qY@'
        '2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIge+B}x8sC46G8|fgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+'
        '5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@'
        'h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoMKQW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN@-Sv5JCtc'
        'gb+dqA%qZ>k`O`&A%qY@2qA<JqEea_A%qY@2qA<JLI@#5r6hz9GPtbHBsyFxvYAgL68Abn2qA<JLWoMKQW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`'
        '2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@NWPV_y*y5q#q(ynZVu(!zJ4j!O|>tcP9vtKNeCfdmzd!mLI@#*5JCtc'
        'WUfu~r!z0Tb|yqmvu6suQSBV-v2)#V!sH1dgk<wPNC+W>cz-w{gs941eGozjA%qY@2yrf@SHXm+UfwHBmi^dqE(#%p5YK~z5JHGbNeH=9>WEh#6MO8$fbZfb'
        'gb+gfo<Im8M5Qz<LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI3bj}Sr#A%qY@2qA<JqEZq<$b7{oJ`q9)A%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LUNOERxKff'
        '5JCtcgs7B+5JJd+y)jfuLI@#*5JCu1DG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKa'
        'A%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_la#P$GJ6Oigb+dq'
        'A%qZ>Ql%t>kevJQxIgJKZm*o@LkJ;+5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLI|0!^!NFeOZ{BRRN{U}2qA<JLI_bQ'
        'RZ2n#A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DOE~B2qA<JLI@#*5JHGbNeCf?Oj&#`B_V_mLI@#*sFZ{dLI@#*5JCtcgb<a|^avq@5JCtcgb+dqAu1&ygb+dq'
        'A%qY@2q8qJB!m!>^CvNy4<UpQLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA!ID^9&kbkA%qY@2q7vZA%y6Agb+dqA%qY@h)PKaA%qY@2qA<J'
        'LI@!$B_V`3my!@d2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2pRH|Gkv<|?Nc>FLI@#*5JCu1DG4Ej5JCtcgb+dq'
        'Au1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%x6VB9WLXA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@'
        '2qA<JLI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJ'
        'R4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r8Fx-2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7O%e5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3oABZLq_2qA<J'
        'LI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+fOD$(0<!kh^qgb+dqAw;Dl'
        'gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_b|KLI@#*5JCtc'
        'DkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*'
        '5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;D#D?$h%gb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ&59602qA<JLI@#*5Ta5NLI@dLqJ!LBwI`qXM8@+W'
        'gb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{dLI@#*5JCtcgb?y`rED)-'
        'i@&Waezf-#`>Niqo6W9x`t@*h^x}E*`3HxxsjJ<4-5fqQoHWnVzm2uEwY9aib^q%y5A(6M_V}{4_V}{4p7Q!AP94XlUGq{m<$L{mQ~jySYWKE%-JcgHC*2W3'
        '$k$~x!##u$LI@#*5JJdo<ifWGM~7pE2@^7^gguMfGqwME&X1kzjuR$N2q7e!=RraUA;bq55<<uv<$hv&2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=qeqSk_t3yaW'
        '=jM?-?;Gax{ht2b&Fy`5gb+f!<C_pdh)UVLQkotigb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{dlAGMma1SAb5JCtcgb<=q5<&>^iBE(OLI@#*5JHGbNeCf?'
        '5JCtcgb+dqQ7H)_gb)(WswIRFLI@#*5S5Y;LI@eKH-<_{2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*'
        '5JHGbNeCf?5JCtcgb+dqSzM*;@|~o<x0H~neFw3}DRH~^_t;7G{oQUILI@##PauR4qEdFRl%_`rA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dq'
        'A%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JCtcgb+dq'
        'A%qa3QW8Q4A^(!cMf?=uHYJ1*LI@#*5S5Y;LI@#*5JCtcgb<=qnjRs95JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpMNR|@4i8&KO2qA<JLR8A`m2%bLm@5+|'
        'WK{7OB*bHf5JCvKRQw+_LI@$wr6hz9LI@#*5JCtcgs7A%B_V_mLI@#*5JCtcM5QEz5Hd}9FbzToA%qY@2q7vZA%qY@2qA<JLI@#5r8Fx-2qA<JLI@#*5JHGb'
        'NeCfiGU7Wx2_b|KLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@'
        '2qA<Jm68xbNGgd$ds1C%j`Qhqtyt)M2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1DG4Ej5JCtc'
        'gb+dqAu1&ygb<R0L?SU&LI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@'
        'R7ye!A%qY@2qA<JLWoMKQW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN@-Sv5JCtcgb+dqA%qZ>k`O`&A%qY@'
        '2qA<JqEea_A%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7CJM+hN=5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtc'
        'gb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<lRid}!ggFyJ2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*'
        '5Ta5NLI`PH9uw^$--~b0A%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+'
        '5JCtcgb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S3D;B!mz`2qA<JLI@#*sFZ{dLI@#*5JCtc'
        'gb<Zdr6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>Ql%t>5VAUx=y0vbW<HTf-0KJ-gb+dqAu6RxNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q7w^N=XPIgb+dq'
        'A%qY@2vI2sA%qY@2qA<JLI@!$rAkQ%A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtc`BuvI@;F%*&ztSKIh1ev`lVbq)xLN-jhLDyA%uKgVupJNA%qY@2qA=!xi-z8'
        '&b;*6nGikAo+<Q3wR5b;&UMELlP81_lFjoVA%qa({o#ZVqAGj!K?os)5JCtcM5QEz5JCtcgb+dqA%u{=E2VRF2+8N%Jd)>q!+b8?69c}BpAbR_@p}Rxgb<a|'
        'tOy~55JCtcgb+dqAu1&ygb+dqA%qY@2q8qJG(AE{p0bQ@1}B6NLI@#*5JFT+LI@%1A|ZqjLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)BBsU3X)e=GoA%qY@h)PKa'
        'A%qOr8$+cegb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*EUr>^`A$;bTS~~('
        'zJu7~l(^mdd+en8{%*GpA%qaWClEpiQ7OAuO4B2R5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@'
        '2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DG4Ejkbg<|DF`8i5JCtcgs7B+5JCtc'
        'gb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?%vPc|F=s*uA%qY@h)UVLQpQ!U;LMy5-|j((#||Nc5aM}|5JCt^RVhu65JCtcgb+dqA%qa3'
        'QW8Q4A%qY@2qA<JLR3mZ2qE78MF=5;5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2qD9Z_ka^Z2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtc'
        'gb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%u`r5{dSty4D=$)8$&R(D@KT2qA<JLWoL92qA<J'
        'LI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)BBnOE^Vyc7?LI@#*5S3D;B!mz`2qA<JLI@#*'
        'sFZ{dLI@#*5JCtcgb<Zdr6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<J'
        'LI@#*5S3D;B!mz`2qA<JLI@#*sFZ{dLI@#*5JCtcgb<a|tOy~55JCtcgb+dqAu1&ygb+dqA%qY@2q8qJG%G>~A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DNT<M'
        'LI@#*5JCtcgb<=q5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2wAE`Z^sF9CWH_|'
        '2qA<Jm68xb2qA<JLI@#*5Ta5NLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9(z-;VJ;V$NA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{d'
        'LI@#*5JCtcgb<=q5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+'
        'LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLWoL92qENqi4Jmi)t-Fj'
        '6B*Bk5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JJe$'
        'm9o8TE&jHy_|e`|?5ldaZZ^B(>DS}Y(TnHJ=N}x(rmlAHb#wUKaMC<a|2Edv*4Eb6*4Eb6IjzGytli(Nt=*r^|9pKEr;cOOu6e1O^1c4Oss7YuwR_vX?$3*p'
        'lkNy1<m<AU;T}Q=A%qY@2q9!Pa^YKpqr)-7gb5i{!k)$LIhTh4_jv5wew^@JNeCe%o99772q9#w4=~g%3DGU>xn++tFm+3FCWH{8NfJT`A(vLl`wqvvH(^3X'
        'm3w>q8%271?0DTr2q8qbB!mz`rcf!Jt3yaWpP)$cyl<G#rLW*pohRwFAt8him68xbh)UVLQkotigb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{dLI@#*5JCtc'
        'gb<=q5<-Yih9ra#LI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gpfIYYpU;2C4>+{2qA<Jm68xb2<fjkhDu2YA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtc'
        'gb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI@#*5JCtc'
        'gb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_U*zva)9~dk7(f5JCtcgb<Zdr6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)u'
        'gb+dqA%qY@2qA<Jl~Sc7gb<QS9vAUbgxi!5LI@#*5JFT+LI@#*5JCtcgb+fAN@;q85JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2q9TY^d{y^2qA<JLI_bQ'
        'RZ2n#A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DOE~B2qA<JLI@#*5JHGbNeCfi`tp!yk58&}k0OK+LI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKa'
        'A>>l=Ze>CUA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dq'
        'Aw;Dlgb<QSBGH~y*P7#ex?C$3Iv+v^A%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2qA<JLI@#*'
        '5JHGbNeCf?<RFnqOqCEq2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta75l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=qs+5EfLI@#*5JCtcgb<aI'
        '5JCtcgb+dqA%qa3QmT}M5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta6=6(NKWLI@#*5JCtcM5QEz5JCtcgb+dq'
        'A%v)uW<>}ggb+dqA%qY@2vI2sA%qY@2qA<JLI@!$rRfnu2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*'
        '5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4Axo9$?Kol1gb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2qA>1'
        'l!OpMT9;L#J>+}w?Ky-HLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&'
        'A%qY@2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta75l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=qs+5EfLI@#*5JCtcgb<aI5JCtcgb+dqA%qa3'
        'QmT}M5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta6=6(NKWLI@#*5JCtcM5QEz5JCtcgb+dqA%v)uW<>}ggb+dq'
        'A%qY@2vI2sA%qY@2qA<JLI@!$rRfnu2qA<JLI@#*5JLK`l<nnlvMioA+jVm&-}d!Oxo)a`@pKw7HBCYY`MSgm_Ygt|A%qY@2qANAnm?U+>9sQ<dYU~`=#6UU'
        'SdX3SjuR$N2q7e!=RraUA!MxghkF%Fh;C`mEqk1Ssau*eA%qZ3k`O`&aV{kxnxsAMKcw#_Y0iWYLUc<)2q8qJB*br+9;d|ZemCIRu;JDrgb?EQ1VRWQq~}U$'
        'dV~-{2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaAwKbm5JCtcgb+dqQ7H)_gb+dqA%qY@2q8qJB!mz`=6DXRvuX(;gb+dqAw;Dlgb+gd'
        '>y4pO5<&<egb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1'
        'DG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKanWTh0li5QEA%qY@2qA>1lqw}5gb+dq'
        'A%qY@2q8qJB!mz`2qA<JLI@#*sFW%tA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7A%B_V{6A-|!?PeBMFgb+dqAu6RxNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@'
        '2q7w^N=XPIgb+dqA%qY@2vI2sA%u`=O7te?Ob8)_5JCu1DOE~B2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7KhQLI@#*5JCtcgb+fAN=XPIWR9QBc-<bKROuc?'
        '2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O}3rQ+Sngb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dl'
        'gb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLI@#*5JCtcgb+fAN=XPIB$Y&>J*loW$N6-*RxETrgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1'
        'DG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI}x0B9WLXA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5rBo>iA%qY@'
        '2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZ'
        'A%qY@2qA<JLI@#5r8Fx-2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7O%e5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3oABZLq_2qA<JLI@#*sFZ{dLI@#*5JCtc'
        'gb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+fOD$(0<!kh^qgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM'
        '2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%wIpk!TMwLqZ54gb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@2qA<JLI@#*sFZ{dLI@#*5JCtc'
        'gb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLI@#*5JCtc'
        'gb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<J'
        'LI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@#;la>Woz-bb;XbNo?>6s+jX<q6;HqZJ34yty!rft'
        'L)p~T?!9gfpBqk^=jq?Z+S=OM+Pcd+CVo6?Yis}Bn2)u!wY9bN4eO&gbsU>^%}d>s@AdCZ^`|bY-P`tce_ouNbVmpwUzgPk_Ygt|A%qY@2qCkP3*Q<X9gZ0$'
        'OvtDb_AGACxjYQG$7ARA<Amo*LI@$*JP#5=2q9yAfT3<lh;C`mEqkV4L_Kzf>6Ru>2q8q1B!rOv*}KEtw2>|V!?#lT3VML*+s(}&LM#=j0?9OyP}O_iD8CHo'
        'OAL(dvFG96JUc<n0g~{pZHP+Qy;3ea+~?AS2^m$E_V^h^dVB47-$w``M7Jb_5JGaOl&+RWNI6$fBxOD~%;(m3aH)=y^xlvVLWoL92q8qJ>|QBNj}Sr#A%qY@'
        '2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_#FZflA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#bil3V5b5sc-gb+dqAw;Dlgb+gd>y4pO5<&<e'
        'gb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1DG4Ej5JCtc'
        'gb+dqAu1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JCtc'
        'gb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCfi5cx5S?;<>=gb+dqA%qa3QW8Q4A%qY@2qA<JLR3oABZLq_2qA<JLI@#*sFZ{dLhd>fdB{C;'
        'Jy$xMOHK$Ogb+dqAu1&ygb<QhrA#H}Ob8)_5JCu1DOE~B2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7KhQLI@#*5JCtcgb+fAN=XPIBsW=^1|ftHLI@#*5S5Y;'
        'LI@#*5JCtcgb<=qniV005JCtcgb+dqAw;Dlgb<RAglP~$2qA<JLI_bQ2_Zz^BZLq_2qA<JLR3mZ2qA<JLI@#*5JCu1DG4FOv6O@mLI@#*5JHGbNeCf?5JCtc'
        'gb+dqAu1&ygb+dqA%qY@2q8qJB!mz`2qA<JLI@#*5S5Y;LP#Q6B-%sTw{V40LI@#*5JCu1DG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*'
        '5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%x6GB9WLXA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5rBo>iA%qY@2qA<JLI@!$B_V_m'
        'LI@#*5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5'
        'r8Fx-2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7O%e5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3oABZLq_2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dq'
        'A%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+gJD$(2hggFyJ2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dl'
        'gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI`QyBGDdVhJ+A82qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@2qA<J'
        'LI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA<Jm68xb2qA<J'
        'LI@#*5Ta5NLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9^0_RoBszRm6f>VlB%XDI5JCtcgb<Zdr6hz9LI@#*5JCtcgs7B+5JCtc'
        'gb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*ka8<!dwHHLtLNQ*)120?$NFWxX|~7e=`vz!nuHMY'
        'af=D=A%qY@2qA<JLZ;d@zdG{LduKxQG<$OBjcVsuubunuCrq9YLP#;c2MHmBkg?7W_b!+a-O`>%_BaAlw=`!$2qBszA%qa(SV}@PNqanhNZ(D;oCzU>=$3>K'
        'LWoL9h`%tsPKn3;`+!HohDV1GLWsW;2qA=!o-3v45kd$dgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=xZ)Ebgb+dqA%qa3QW8Q4A%qY@'
        '2qA<JLWoL92qA<_@fcc1)e=GoA%qY@h)PKaA%yhT8$+cegb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@'
        '2q8qJB!mz`2qA<JLI@#*sFZ{dLI@#*5JCtcgb<=q5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+dqA%qY@'
        '2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JJcx621#U2qA<JLI@!$B_V_m'
        'LI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O`)KA(EXJ<j+pb3TL+LI@#*5Ta5NLI@$lSISgk&V&#`2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S3D;'
        'B!mz`2qA<JLI@#*sFZ{dLdyBP7(xgkgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI}B4oC8h>A%qY@2q8qJB!m!sj}Sr#A%qY@2vI2sA%qY@'
        '2qA<JLI@#5r6hz9$5IkP2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2q8mWIn&iOAD^lj5<&<egb+fAN=XPIgb+dq'
        'A%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2q9#;5{blA2_b|KLI@!$rAkQ%A%qY@2qA<JLI_bQ'
        '2_b|KLI@#*5JCtcDy2$E2qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAu6RxNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q7w^N=XPIgb+dqA%qY@2vI2sA%qY@2qA<J'
        'LI@!$rAkQ%A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDy3NwLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)QWzgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta6=9wCGf'
        'LI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qYzSBc*4C(M};LI@#*'
        '5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JE`n7K!!{GbDr%LI@#*5S5Y;LI@#*5JCtcgb<=q5<&<e'
        'gb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_'
        'gb+dqA%qY@2q7vZA%qY@2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=kk2JL$oISUlrx_w'
        'cs_&>LI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLcXq)'
        '?PY86xAld8+Iy<ww%%`=-JyE=_P?`xuby}B|KYT5>h0mJZcgtTE}G}%zsB0y+S=OM+S+<v>o5;%Yinyi&;5R}zV-1vi&N*Z>Cn8?&HAnWx!eA#*W1JE{`c{^'
        'I63H!5JEm~iwW)_gb+dqA%qY@CL=eV8XO(&GfbF}Q6=n|-JWY%4Y<c^=kfaqzbgqLgcS38kPt!$8S4Uux+NjHr9F@AS$6oUA@`86x~0hzLI}|$2_b~2l-(<('
        '^AHJfZgL5Gh}VwyeS{D~bW8Iggb<Q*rF5(gA^D5fDe<`XH=q8_=Jwu@5JHGbNeCfCrR-iQO^*;l2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@'
        '2vI2sA*AHbXCZ_TLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gpjF7s?Px@gb+dqA%qZ>(yRy}gplY>%$X2E2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*'
        '5Ta75l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=qs+5EfLI@#*5JCtcgpiyoWtYz+^|_^l<n|fFUZ=$4-rs8{)#rD6bO<4Y_&b3RLWoM)y;7PUA%qY@2qA<J'
        'LI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1DG4FDeKNQ`kMALb5JCtcgb+ehN|lljLI@#*5JCtcgb<=q'
        '5<&<egb+dqA%qY@R7#bS5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3nXk`O{jD)~{&=S&eo2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb-4i'
        'MD}MZhcmtlm=7U@5JCtcgs7B+5JJfCl`@r>Ga-Z!LI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=klbWt8iWu+2qA<J'
        'LR3mZ2qA<JLI@#*5JHGbX;y>~LI@#*5JCtcgb<aI5JE^c5~e{2A%qY@2q8qJB!m!sj}Sr#A%qY@2vI2sA%qY@2qA<JLI@#5r6hz9$5IkP2qA<JLI@!$B_V_m'
        'LI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2q6PrIWu~@=eb^4H0~15OhO1Dgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta'
        '5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoLfR)i2j2qA<JLI@#*5S5Y;LI}xIB9WLXA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5rBo>iA%qY@'
        '2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZ'
        'A%qY@2qA<JLI@#5r8Fx-2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7O%e5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3oABZLq_2qA<JLI@#*sFZ{dLI@#*5JCtc'
        'gb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+gJD$(2hggFyJ2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej'
        '5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI`Qyek9sMJ{O;!LkJ;+5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA<Jm68xb2qA<J'
        'LI@#*5Ta5NLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$rAkQ%A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDy2$E2qA<JLI@#*5JCu1DG4Ej'
        '5JCtcgb+dqAu6RxNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q7w^N=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$rAkQ%A!KnS(c!D2nE6B^@vI|+5JCtcgs7A%'
        'B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%v)uDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1lqw}5gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*lv^p=%kyMeJ@59L'
        '=Cpo2)-UT#vprT%ml0FbB!rNUTTE~dA%qY@2qA<JGS#N})sdIpI}@U(*^@(WR6ECd?c8@iVe*6!LW=o4NC+W>jCFpvcfo|{mi9cd#}Syir8yHq2+<@7A%qae'
        'QWBy`+T-~{`fifuOb8)Fw<LrRLR3mZ{DtXtN<8l02Rs@!JUWCBLj0XT2qA>@Tq#YD5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1DG4FO'
        '6`u$pgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2q9#O$Iv>emJmV+A%qY@R7ye!A*8?F7%C+pgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*'
        '5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZA%qY@2qA<JLI@#bc9pWrXOjBdQbKb33}UZS;&JcqwUg@eyFEID5JLQ&KnNj3rR-iQO^*;l2qA<JLI@#*5Ta5NLI@#*'
        '5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+kla2Q+@8nx5JCtcgb+dqAu6RxNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@'
        '2q7w^N=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$rAkQ%A!Nu;X!2bULI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LdaatL=NXlXZ&3_'
        'mz)qn2qA<JqEf1qgb+f=eJwGSm@^@S5JCtcM5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygphJRFNP382qA<JLI_bQ2_b|K'
        'LI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+e*73Y8xLI@#*5JCu1DG4D&-y?(&LI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_#Iclw5JCtcgb+fAN=XPIgb+dqA%qY@'
        '2q7vZA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JJe1SI&&y?s=|P7LB{aGm{WP2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta75l!OpM2qA<J'
        'LI@#*5S5Y;LI@#*5JCtcgb<=qniV005JCtcgb+dqAw;Dlgb+gVlt?6|N(do@5JCu1DOE~B2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7KhQLI@#*5JCtcgb+fA'
        'N=XPIgb+dqA%qY@2vI3jN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI_bQRZ2n#A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DOE~B2qA<JLI@#*5JHGbNeCf?5JCtc'
        'gb+dqQ7O%e5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3n#B7_h^2qA<JLI@#*sFZ{dLI@#*5JCtcgb<a|^avq@5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJB!mz`'
        '2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b}#xk~hQKVi;<5JCtcgb<=q5<&<egb+dqA%qY@R7ye!A%qY@2qA<J'
        'LI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+enw@9>ym?0sA5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?'
        '5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJB!mz`2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz'
        '5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gnTa1LB8L$r=0mj!Sf-65JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4'
        'A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5b|}UY%g1jzpXF))811ZxAlJ0><-n_w|~y=y?Wlg'
        '|A*7Mskeu>x;edXxM-f2{~Bv+Yinz3Yin!kKG)&<_3yW~wzjs;|L5~roH~z9hvubj)^GLC-S$_#-X31}zmM0&>FS`n=#a=lFeGGD3440@8MVlMkDt$Dy>=qe'
        'oIN^(5JK|*JxB;4gyeH-@T$Xou1uJaQDtS%?Dpi=Y)gLad>^%B5<&<e{mH^K2qA>HfFU7-6fDck_7Fk{A%qY@2qF1b%7y<2N60MxKe#=fEu_EahT|j&A%r;N'
        'n-D?>>AO;z9wCGfLI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@$ZiqGyLgb+dqA%qY@R7ye!A%qY@2qA<JLWoL9'
        '2qA=&CecAmj1WQyA%qa3QmT}M5JE_*-WVz+A%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI@!$B_V_m'
        'LI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{d'
        'LI@#*5JCtcgb<=q5<*Be5}EB8_dA`(<5lu}2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qDvzRiZuDvY6?0DN~8('
        'At8hiLI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5R<I2_a;<5}EBGgb+dqA%qY@R7ye!A!L{u?7EbM5JCtcgb<=q5<&<egb+dqA%qY@R7ye!A%qY@'
        '2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=kaDiXxa{y%%Yx_Qx|D<vLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V{6F4r(L'
        'A3_Krgb+dqAw;Dlgb+dqA%qY@2qA>1l!OrCSV}?&A%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5rBo>iA%qY@2qA<JLI@!$B_V_mLI@#*5JCtc'
        'M5R<I2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqAw;EADG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2q8qJR4EA|gb+dqA%qY@2q7vZA%qZ;vqT~>RYC|Mgb+fAN~uy3'
        'LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoMKQW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<JLI@#*'
        '5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)QWzgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta6=6(NKWLI@#*5JCtcM5QEz5JCtc'
        'gb+dqA%v)urbh@Ngb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?'
        '%vGYd`w4R<gb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFZ{dLI@#*5JCtc'
        'gb<Zdr6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S3D;B!mz`'
        '2qA<JLI@#*sFZ{dLI@#*5JCtcgb<Zdr6hz9LI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>(yRy}gb+dqA%qY@2q7vZA%qY@2qA<JLI@#5r8Fx-2qA<JLI@#*5JHGb'
        'NeCf?5JCtcgb+dqQ7KK25JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAu1&ygb+dqA%qY@2qA>1l!OpM2qA<JLI@#*'
        'keOA=_VPSgR?oZrra7%&kM+xX(`=8`(`CfGYMRmEUl1M-LPnLar-z?W`F|IFK9BX<i2<Kugb+f=xW5MpA%u{8j=c0Pm=KlHp3<tR*Usbj6DCgxAw;Dlgb+fK'
        'R!Y+&gphexWkLucgb+dqAte7w>0K}(s#ghnh}TXI_d^IFggBOx5JHGb`Tr`V=@CK*A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqAu1&ygb+dq'
        'A%qY@2q8qJB!m!htGF&bA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@$GGzmx55<&<egb+fAN=XPIgbdglL!~5y5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@'
        '2qA<JLWoL92qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5Ta5NLI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@2vI2sA%qY@'
        '2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2+2kwvpwT}r}KEcN}dlPgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<J'
        'LI@#*5JFT+LI@#*5JCtcgb+fAN=XPIWV+Jd^)2UmUCLDAc}NH$gb+dqQ7KhQLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI3jN<s*ku0&>g2qA<JLI@#*5S5Y;'
        'LI@eA2D>gLA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA*AFhF_!!ZJFZJf2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz'
        '5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2)XYXhUP;EA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LL5s;2qA<JLI@#*sFW%tA%qY@2qA<JLI@#5r6hz9LI@#*'
        '5JCtcgs7A%B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%v)uDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA>1lqw}5gb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFW%t'
        'A%qY@2qA<JLI@#5r6hz9LUNW!B&JFTA%qY@2vI3jN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI_bQRZ2n#A%qY@2qA<JLWoL92qA<JLI@#*5JCu1DOE~B2qA<J'
        'LI@#*5JHGbNeCf?5JCtcgb+dqQ7KhQLI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2vI3jN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ&59602qA<JLI@#*5Ta5N'
        'LI@#*5JCtcgb+ehO0yz_5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JmD2PGA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<J'
        'qEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqQ7H)_gpj#P^madC&V&#`2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@'
        '2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QmT}M5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta75'
        'l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=qs+5EfLI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QmT}M5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEea_A%qY@2qA<J'
        'LI@#5r6hz9LI@#*5JCtcgs7BeMF=5;5JCtcgb+dqQ7H)_gb+dqA%qY@2q7w^=@CK*A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqAu1&ygb+dq'
        'A%qY@2q8qJB!mz`2qA<JLI@#*5S5Y;LI@#*5JCtcgb*^bO4(kv7Jpk`_@}+6I&SOzrr8~;r*HqB-Fx-Cd;brobyIH-Z*_Be-*C}9FaI^x*4Eb6^IV5{SkL(R'
        ';rVTCZEbCB?f18J;`LdaI*(0<=A~}dZ}rdJ_E){$9$xpqkJrV?L3e}@@^M>Ca1SAb5JCtcgb*?rx$)HC=y0E5!i0<}VbARLT+3>}JzhJH-%t2mNeCgNnBRkh'
        '5JHFx7!pFr6lIy&9zqBqgb+dqAte7w={!V2oSR(29^$q0$o)7Lg%CoBV<`zCgpj@~rRfnu2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZ'
        'A%qY@2qA<JLI@#5r6hz9a;y049zqBqgb+dqAw;Dlgb+dqA%qY@2qA>1l!OpMNNExs#KZ_8gb+dqAu6RxNeCf?r0R{KQW8Q4A%qY@h)PKaA%qY@2qA<JLI_bQ'
        '2_b|KLI@#*5JCtcM5QEz5JCtcgb+dqA%v)ugb+dqA%qY@2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@2qA<JLI@#*'
        'sFZ{dLI@#*5JCtcgb<aI5JCtcgb+dqA%qY@R7ye!A%qY@2qA<JLWoL92+2|w_GGh%5JCtcgb+dqQ7KhQLI@dBmYMAt_dCsBVuJTf2qA<JLI@!$B_V_mLI@#*'
        '5JCtcgs7B+5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2q8mWC$pUEQl=8mLqZ54gb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dq'
        'A%qY@R7ye!AtYyUT}na-A%qY@2vI2sA%qY@2qA<JLI@!$rRfnu2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN=XPIq#Rk91|ftHLI@#*5S5Y;LI@#*5JCtcgb<=q'
        'niV005JCtcgb+dqAw;Dlgb<RAglP~$2qA<JLI_bQ2_b|KLI@#*5JCtcDkUL=5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5JFT+LI@#*5JCtc'
        'gb+fAN=XPIgb+dqA%qY@2q7vZA%u`bvPiUtv~STtOpFjh2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta75l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtc'
        'gb<=qs+5EfLI@#*5JCtcgb<aI5JCu<ibNtYRYC|Mgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)Sta5<&<egb+dqA%qY@R7ye!A%qY@2qA<JLWoMK'
        'QW8Q4A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbsZtU`2qA<JLI@#*5JFT+LI@#*5JCtcgb+fAN~uy3LI@#*5JCtcgb+ehN<s)Bgb+dqA%qY@h)QWzgb+dqA%qY@'
        '2qA<Jm68xb2qA<JLI@#*5Ta6=6(NKWLI@#*5JCtcM5QEz5JCtcgb+dqA%v)urbh@Ngb+dqA%qY@2vI2sA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcgs7B+5JCtc'
        'gb+dqA%qZ>k`O`&A%qY@2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?%vGYd`w4R<gb+dqA%qZ>k`O`&A%qY@2qA<JqEZq<2qA<JLI@#*5JHGbNeCf?5JCtcgb+dq'
        'Q7H)_gb+dqA%qY@2q8qJB!m#sx-AmzA)kv+&mn{mLI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcM5QEz'
        '5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb+dqA%qY@2qA>1l!OpM2qA<JLI@#*5S3D;B!mz`2qA<JLI@#*sFZ{dLI@#*5JCtcgb<Zdr6hz9LI@#*5JCtc'
        'gs7B+5JCtcgb+dqA%qZ>Ql%t>5JCtcgb+dqA%v)ugb+dqA%qY@2qA<Jl~Sc7gb=d0lIZYNQOtZIk$Bb-LI@#*5JFT+m68xb2qA<JLI@#*5Ta5NLI@#*5JCtc'
        'gb+ehN|lljLI@#*5JCtcgb<=q5<&<egb+dqA%qY@R7#bS5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLdva_?d5s0te$uKO><hm9_yF&rr92=r^|?`X%a%n$1Ntf'
        'hY&&tA%qY@2$^cr{OZU{@0|(J)9lHiH>#auy>{-qpD=ks2qDG%9wdYiLYyB?2qCJncOQfhLI@#*5JDVF>0K}(s+V)6$-G}XjzuAa5aRbBA%qZ;L!~r5LI@#*'
        '5JCtcgb+fAN=XPIgb+dqA%qY@2vI2sA%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgs7B+5JGMh*QF<f5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%v7B;iy_d2qA<J'
        'LI_bQ2_b}#0efSpl!OpM2qA<JqEZq<2qA<JLI@#*5JFT+LI@#*5JCtcgb+dqQ7H)_gb+dqA%qY@2q7vZA%qY@2qA<JLI@#*sFZ{dLI@#*5JCtcgb<aI5JCtc'
        'gb+dqA%qY@R7ye!A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqAw;Dlgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta5NLb8;wC!0Nl5JCtcgb+fA'
        'N~uy3LP*Jdc--%F9*<Ya^C5%~LI@#*5S5Y;LI@#*5JCtcgb<=q5<&<egb+dqA%qY@h)PKaA%qY@2qA<JLI_bQ2_b|`SNglY<y@~znMynl2_b|KLI@!$rAkQ%'
        'A%qY@2qA<JLI_bQ2_b|KLI@#*5JCtcDy2$E2qA<JLI@#*5JCu1DG4EjketPJDG4Ej5JCtcM5QEz5JCtcgb+dqA%v)urbh@Ngb+dqA%qY@2vI2sA%qY@2qA<J'
        'LI@!$B_V{6lCQ*QK7<fL2qA<JLR3mZ2qA<JLI@#*5JHGbNeCf?5JCtcgb+dqAu1&ygpjesIpBm4LI@#*5JFT+LI@#*5JCtcgb+fAN=XPIgb+dqA%qY@2q7vZ'
        'A%qY@2qA<JLI@#5r6hz9LI@#*5JCtcgb<aI5JCtcgb+dqA%qa3QW8Q4A%qY@2qA<JLWoL92q7euM4~<9^NE=uA%qY@2qA>1l!OpM2qA<JLI@#*5S5Y;LI@#*'
        '5JCtcgb+ehN<s)Bgb+dqA%qY@h)PKaA%qY@2qA<JLI@!$B_V_mLI@#*5JCtcM5QEz5JILakw{FH5JCtcgb<=qs+5EfLI@#*5JCtcgb<aI5JCtcgb+dqA%qa3'
        'QmT}M5JCtcgb+dqA%qZ>k`O`&A%qY@2qA<JqEf1qgb+dqA%qY@2qA<Jm68xb2qA<JLI@#*5Ta75l!OpM2qA<JLI@#*5S5Y;LI@#*5JCtcgb<=qs+5EfLI@#*'
        '5JCtcgb<aI5JCtcgb+dqA%qa3QkoSZgb+dqA%qY@2q8qJB!mz`2qA<JLI@#*sFY?!2qA<JLI@#*5JCu1DG4Ej5JCtcgb+dqAu6Tm5kd$dgb+dqA%qY@R7ye!'
        'A%qY@2qA<JLWoL92qA<JLI@#*5JCtcDkUL=5JCtcgb+dqA>_Yy>}5xCqzb_B9*K9ba$VCM;ak|lORy)A6^=MjW!h;Q+gaVkXcoYR5f>q`MTlV*us}kr(P&;~'
        '`tlfrvns2y5gHH-8|F_{N$D>m<8mV6q;#lKA_#&Y2!bF8f*=TjAP9m`r9=<}K@bE%5ClOG1VIplDkXv-2!i~-ivFMVqlq(uAP9mW2!bF8RZ0Xw5ClOG1VIo4'
        'K@bE%s8S*bf*=TjAP9mW2!bF8f>5PI5ClOG1VIo4K@bE%5QHivf*=TjAP9mW2!bF8f*=T0N(4a=<l?2jrZxyML=Xf)5ClOG1ffcaAP9mW2!bF8f*=TjAP7}T'
        '1VIo4K@bE%5ClOG1VIq0ln8<#2!bF8f*=TjAP9m`r9=<}K@bE%5ClOG1VIo4p-PD$2!bF8f*=TjAP9mW2vtf1K@bE%5ClOG1VIo4K@h5x2!bF8f*=TjAP9mW'
        '2!c?hL=Xf)5ClOG1VIo4K@bF?N{Ju{f*=TjAP9mW2!bF8RZ0Xw5ClOG1VIo4K@bE%5UP|2f*=TjAP9mW2!bF8f>5PI5ClOG1VIo4K@bE%5Cox0i697qAP9mW'
        '2!bF8f*=T0N(4a=1VIo4K@bE%5ClOGs+0(VAjnsX{x?MZM{T}2@zLMl_#g;^AP9mW2!c?hL=Xf)5ClOG1VIo4K@fy0C4wLbf*=TjAP9mW2!bF8RZ0Xw5ClOG'
        '1VIo4K@bE%s8S*bf*=TjAP9mW2!bF8f>5PI5ClOG1VIo4K@bE%5QHivf*=TjAP9mW2!bF8f*{Dhu2Nn;UOaq!e*0jj=Z{al?QDNN&fR)**nODn!m;l^7-W4p'
        '&M%T#md+n-|ADiUb=`WG%;RzGhU?^IY@fJsSjN8dcJ0RDDhb`tt&&W$Om-GO$g(`2#f`Tz-zC#HuOT)bzmwd^aqgD2bIEa<WKP=gIQXk%7?bOMY;B*6)7l+u'
        'zm4a5+Z}fI^X%o?y1VAqo`;O{{pfx<yU8w#_z3HKl!qYg7B^0^Ey`|d8oeZ;A73VM2s=1gu9D5i*~d9}IoQEJ@5g0L7Ta$h%4yz*(Z}`o-S8q=oD6pE#^fB0'
        'tE3xNxsG4Im7C7>lEgmVk4k(x4r}bqjdP5}Dn6NR?v~EQW%hQJEl9B!`Qh=j-m9eT;utYpHpX`w)n3bEWVh|;JBf2o+M~agbqm^HhZxE(exbYF7AUeN2m7i!'
        '91pvTO^&k)-Ssi<OA~`DP2U~5wOQi!41S3*%1U*AxOURpDaP{rS>ujz=EK^=|M@PqOrK?Wny0Ez@s*cl{y4z0&NfD*apPg?Wm|qTA1`;Q8>V9%^v0$|c{*&F'
        'uZ*%zr>!o1DPEg8Yh9?akXMzd#I;VB&g-(MZ0YJc55`s6>axmoZT;@N)2qC?=(g~6rj2&Fvc9s`7+ttFja@6Nv#QF{(u7vG%C=b%d}h4pI`bRUm2Xq~*lpa$'
        'cnB_f7M0t|<heI>DUz#H8L=VHb8T!EOj#%iuFS*~X-IXEDsk4TOoviJ9QCQ^S#CRddC_wnau-)uo%%7AmJovSY2iv8YHdoR%eqLj+U8<Zrb1Pg+DTE@x)N_n'
        '_1LqE=lrSPkIwgg_vWuZdH2W9zWm!~Z-4*e{r=q-zkc`WFW&y@FR%ab)BXPS=f8RV$uHl2^0PO;{quhRU8U=Kzkl<mPhbD;=l5UR?^V&<N8{Oa_jN|%zn|G6'
        '{pn&g@v2JSxEpaV9wupn(N$ebTiQxhS)o&v)oEqx%ocSSV;9<7D;48i=Cup8tFv5k2|mqi6%XF-Az7YdYrUP;_YQ=~T$ZWI1nu)IbD=DKEx}fKZJqT-l*`II'
        ')NvZYRkkXNc*J#;RW?)JRmwaah?pj}dwH7vdqc!y5u+HCR8EDslr+sk-Nw6;<|Zvmt4!wO22`fC#wt-ZcZEom8Es5jr%ywC^}XL3+{|K6nx1KhhxC+=yC0qM'
        'Su@U!9c+IWb50|##2p_J@nzoKenXn=N}h6m%wWy^ao<*Rx!KR(%Nh4gpZ#Eo{XHG#rv_VKntz(-{~=?Ya#WrgqvEksamV9zD$i|W3LM++@~mv_zxVyiOmZ>m'
        '!A?{By=&s+y3jq2d`hg}{#N|^JK*_P!v'
    ),
    'solutions/I003/003_small_3.json': (
        'c-rk<%Z~H7mEH%)I|yD^+`Nip@)Fs1H3V9ss+5*3N0RIR|1`45%w~eQV1U^Uf?O8KBEVqQK`<{feR+&fcDYJ+*)CtCvdjNh=x$q|q(k!X;~_<VI{nR$e-s3R'
        's<!p48vHaEq|R2^D0k7MsH16FJh(|zOzUiH^TEyh+G6wz7uVT?^Ow_5C{3sss!&l$4GS07jEdPL@#iPAJYOJpcDiz$W@S}JzT7((#YI*7lSb2!4v7|oh|tJT'
        'JzkkR*PQ;cISK-Dv-&A-_QUCx>&Pqj%RS3mFXy$-b$j93Cuu&uTDV|Zx~VN)GI3SYN#8847%=S*mUafzG)K+BuNQY!v76X3E265%XLVLgs%I}gnrL0sGBq!;'
        '7}-&lXZ5G%#E`H3Jzx1mhp2RMF)OPDFSz22&>^RsQzcdSd_(2R2iK58YW<AXMQ!saabr6t4yElf@&!S@TmnI>s{4JXv~|E$>!4MM{Y)v*I*{!%tt$J=%pSH('
        '+m>M4>PVJfziRotOk5dFZGB&@x~BED)z6Q2*)m?c{Lw${sxSVScnOi0&?@lN+69AO&g`UKut=-+xnDmYv~N19_Dr2pFUnWyb<<T1=u3#bgu)k)+`sBV_vTW4'
        'KrKXHwb+lA>J%4J_MR($I&<mED$%fi=5n)-+qWO|&1n_(MvJ2zzKKs45i5=key6pF^K0uP%1;{=@3$-EwUN`%&$KJI$C(YQ*fcLbtkr&{eT!x8%CpI`(evT5'
        'if&nKwkO5|tglVhU0Wx;TJOj>-Dq5GwI0&bt#38nj*iC~r(3PJd3&sN)~offPwTQH<7{Kq^>*vx5bONFFwkDzA8CC@80f&d>eIOF$hbJv>n9uE<@A${s~&Cd'
        '7)IoDmv8q<`+4eE>tUbPcf`gntanv+bzt~vKPSF!T_4!1hlO5!V6S#yy|Wo_vvuC9^{)JG4qPO0e!6wqt990^b>6FW(UEmZ4jins3-e*G<{9hPJnz?hXTBGQ'
        'j#$}&dD^de)~|WquX)jxd3j*h8rp$*+OK)muX*0DdC`^mL+9B8pNdVt8wRG|9Rt(r0*abbR!|!@{vO<Y7U!<o?`M5^bNn^*=6Kn_Hv95~dTy)Rq2KqZTlk8I'
        'ATB0Vk!Oi*<RSZY1-&``ny$Kn^;}k))@qAu^(pn-&=qxQCspdoV|K$QMbfBl=AV%q^s}+NQV1o3es-AmZOTa-%`1hNK}Ru??<hnJ`q}5(yHifu@Y}m7U6r8+'
        '{cINP+wt8Mva?T4*uvP?T_^2i>^m4wd$8WODW^T-?cJ7>9yj(a<+PRWzNNgj2(x9GJ=i>|v+?>$jM1T_j7ue(|7fY&bD2NMn9^JcVyKeZtW1VOX^i2L5+-#h'
        'MA%-0=pj{<2&O6X_o)@}rMGHA!iXXME~5osS-lL&j-wqVQZ-be)PhOLl?<g>nUwWV8BHZOMu(b)qTQWT`1-W(q<hzgtd?QqwlWwW3f?{$9#@7Lnw55l4ZWSX'
        '+<vM~)6u@m?;Cv4Xq6va*$k3zp2y!{G)wMW9nGq_Kv@v~*Lq~Jt(9_Xpbn<CTHH{VGuJA3;L5UCEa=*TiNV-@j2huXRJtllW;S06w_D?MS*eXeZQ7+!TQfra'
        'cqV@IP)X0A({2w)*_}?CGw8Hi5Omt7iK3v>KC{%BoLf(K8S3E^b(ZH8jGw40l+Z6<dLKy%{c-^Pasd7EE1Rj%FGIf!{WA2+uPSLtuli-ur+%6Asb40SF6!K&'
        'm$@9};=y`U*{dE^_Nqsfz3NdV6r=rFzf#4hl)WlOyD-0_V>>a=`!(O0@1Yny*gO=YP>ez`3dQI#E7vzsjPlP|G0NYEVwAi?#b~(2wF-(+C`NZ}dh9K;ByXY^'
        'C2t{5lwB3Ft10|yG?1q~wLk-Tm<Cer(m=|gpe9t>Xr(kWZ6}CzLE=g#%At`)Yig+Bj7Z5>ZX|mjZ7+iPOPh)_7D}lITiNMkY=`90pX979c@#%g&YRgGc~m<j'
        'j|Y^&A$dGn^4Jn1%C&iWz`_+d;x=)lyi{={>r@;mxX?p6A7>#E$YQ(cJJgZADLtT$Jk6!ZVv8)cJu>&wv)FQV&Y*Cjq|RKMIuaRpk%9MeyAldkC|D2J+=YS_'
        '3RWmsp<qP@US!}s*f=uqA_H$%Vr{NYx2}4vJMGmv>(x5%)p}Q>33-)~R~agK<W)vq<)h3auQF8fP{~6jzh~D%C6BzypI=_(ZL)6URX(b#^%mEf1M5kkl7~vZ'
        '^W9tIRX)Cu_mx*!9VwAFZ}D~nk~bgN7QDDHpC4a&abbJ%W-$y!7>0}xA_>v7Jvu1cmAqN*NZ$OKj-Lrlo7WkrW+D`;DWSI~Z{GPPLz8uR<xafFaOE#DFundJ'
        '12ucS$sn|6`|xb<GBh8HyEYcQu~7ejF`nkGc2QcCQRQ+M*Di@__i^nyo9EH;-H0lR?_K=$+!lYjpo~}Wr5hIEt9|N8E;El@?K4kv!n|w7(^*rOr#C9*yRSlN'
        'LWLj9ib`spek&ZruB@{(i>+@;o~3m*xoi7;@GDmqQ8CWy#^hY86xoSyXlqfw(iekK=G*!ynwD;A%L5+2uIW2HS6Led>ymttoqf#mtm&Hve{4rD_9#|o&(;e)'
        'Yb%b&9&SZ}HR0X*>m4|L=f~~CRo&y``$LbLUQt}kCiMm><_l%!%Qt{tBJ$>#yDkkmZ!749+1Y^XmeqdwcD3bK!MC^MQdg|lpte2}bAVhQ!Y`OP^t`e6tYy8+'
        'R$L5o*u^u4b<~PW8*A*HGY7~!L%<v$U=EPp5CP_N`+RZMy#@M)Pwt30*S(+96>}(<^O@}%Am#wU3K<BP1786FbFf0j3K`7lgE{!E90+DBAYcv<Fb4=$$j{8#'
        'p<I5Hu{ZCaM4J=HehCHD`!4-+P%Tr$qmv`ln_9-)2IRPL4b?K{+;_g7eviLfUp}{ctTSdSAYcv<Fb4=$$k**XC<wtE>^NgT2QddR2MAWkK)@V$4+xlp6*5-H'
        'U=ElA1hW+oFbBQ@0_I?y^A@V*eg0P$tz_Nw%*nbbl4qaSpGekyJc4B1Z$HH$S@*f7I3()^f@Iy@Mk>hOuY0xvf=78U2MCx01k3^Q_6U-7pR%?@vTiU3KUs9}'
        'L<Z(`x>t#q1Lgn$bAW(3K)@UzSRn(sKIY)Jav+$kfPgtbz#Jf0AwM$*$-0rO`@KXcB<ns`ghH}zAV@{nZOnmc`MPH-Ab1i3bAW(3K)@UzSRr5EQ!o<ef;rf6'
        '26K?C8!-n6R>(lW93Ws0n1dBER>)uum;(f}6%a572oNv_>zwl^>t<(8){W%ZXRZ&Dbsvu)S@+vdaY)vEt|<=5x`7~BcejxWviIwrtw?Vv8qUic)>Wd33ma<;'
        'kMcmU2?PYp0df`FhYZZ=_W1&dbHN<MoI~#dbFOIL05Jy$R>(lW9QX<dn1dBER>)vZAI!mT<v=i70ReM>fH^?0LVjirl650l_j`#@NY;I>2!&+bK#+>C+n58@'
        '@^#NvpU>~sm(T4U>x|h72$%x|%mH#?yFW<Q{kg5gpdbVSO$K5PVh#|jkii@vU=9#42MAWkK)@XICJ-<O2$%x|%mMOV*E!pgbuYg@V)Nrg2JeB*?}{?3@5h6m'
        '27`2#=RcXa`a@BE9h9!hl9|na65FYbv-(p|7PC5=+yx)}^+8-rsv^%4TW7`OCP=eMR=Z$Yx~VN)GI3S)#WK@(FfGbD^%oaE3+~;l%&IzzgV}WI%3xH?Cdo}O'
        'DT2Ga7}-21rgb*9c~f4T+iW~o)H8Q?HvSYn*kzHvzK@B=2UA;BF7ZHJ&fKGu231^4UDGJrw5dp3kmkjQz!zaBv8!%^2A^l44iY!EljMuMsOq4yd2`au>pd<K'
        '-~K$Cd>t&)ng>g7+yvRAc6a{v$0XK)x3TJ#V3F4P#($RH7qv@*>HViFi+wY5Tf4?d-irI>Y~J3RU?D9Jrq=tnDb?P&C(kzBk!Q}=Js8cBJ6AVOo7jnWW#(_l'
        '9-0O^R|jMJF&odugH|W|TBX_D%=b&=o$I1J8)tP?`R<t{jeebnWI?Wh%k8ugwm+VW;+e1cq>lW*^Nj6eNT}9^Q9=k~p&&#*6;ait^*)K>Vm!@V<AA7~wfiZX'
        'OlQ8>d&^|l^o$}h9EDVK6~-~6nvT5fgpXn|G9*n69~nbbDj7-R5ecbrbR<O>N;(pTB;jD$*R}iDGAk3qsiLtUHqq89MP)o<%5Y*S*P63Xr6W2bcEn|xaFsY}'
        'c+vnyCnIK`%=(`6G-z3NL|CnaNR$bk6NC}vY$}AH%JNi&lDISuxl@v*jQV=J*jmDA8oJb%`fRy$51ISWvTRZji&W{k9i^#D)08Ak#vx4&RiUDxk&GKFoFbg0'
        'It*#-q%l;xM1|zZa_pJ@Z1*WO|KPj-{ih%P{HOo_+n>Jw{cmn>fB3)u{NWG(_WghS&$oa4=iA$F|NdX!{`TL$|Lwng_uqfLz5O|%#@yb1_m@9>`@4T#+;)3Q'
        'WVG<caQdlBPn=$}%H{K+75TyH@+iJ{@z;-)w5g)n7&i*7CYnpi2scby!>u%-_gy*?p2*(cp)hf3V#9?KE=?G>nuhV<F<dTvYZE)IR|uha%sJ62rHSA?PQx%U'
        'F11=18{0%V67x``##bYawbh|aJTW!bmXjpbL_HJ22a0B7&a1ytgr|k~VoIEjN$Q)z7*EZ}C6o!p!q5`M6W;+^jjXc75i4TpoF7wEDQ4Jn5xYlzbHRP->>ORb'
        '89bPHlFkEi_N#eBi;6O`6PthXQ73XAT|9dX#qG%3%py@UB<IoJ$FOKY_og-N&i-O0W-Klp{-W~sp2_@tLF1TcW29e;S&JxTwB$_tDCI{yCHkpFJ_;72tWB2r'
        '3p`)7LrJUHv7Ju+lo$EhWoh<Q^gOoy_(%Sqe*klg)Jp'
    ),
    'solutions/I004/004_large_1.json': (
        'c-rj!ZEqYo&ae%Czk&NdoaoO%L)5$Ozp@w@ow#Sm3y(Wb+sU4b3)g>t*!Ik(R9(f0C9+bTcotZ9%I<>_MN!mCQUB-v{eS-Fe|FC=hnFwUyZ`ThcE2AF&kr9T'
        'k9SX}m%GpB)7RtE-Rbko!=H!8-G|q|J$?Mw@zcx0*CYOU$TpR<cOm=iP0Z!(Pd=W$Jl*53pT0akzCHQp;dAxx-yhD;FLx;RpU1mTr{@>^CBzhh-<N1|_943D'
        '|N7I%<MHzQe_a0cKmTJs^!*H@f7`!)!sxkM$hR}k;e$;1xAqen_1vpRE2K}`SYH2~`nLZ39&hfan<=;bPCb59yZi67lN<dzcD5fV_cP11XRF+wTJ2;`?^5Lq'
        'LiK`1f9a+C%H_vzZ$rxG^YQcHe7t`;K3@jC|MT`2JFtNN`uhtz0DJl8<zN5z?R(Fkj!%d4!|Cq%^!VlF;q>(UZCv^bGWe?j>s99I<Kg4O<HO5;F2C4=4c~tG'
        '-!b*>eEf9!a(=!HuGSVG${tcqwisu8{`Q6E<N53HGQ@g_@a^%->E-ZvcYplz@O1sl$G36zAAdjipF#27Kfix||9lgl|Ni*fz<r$WkLSD3hnGK|>kdBnIPg$^'
        'ed}=kH2U+m|BCxCew44Dn5#$NufGVzUVk;!PktNy#qR(2<?!_K<|lI;{_g*N`^WH0i)tBMdnp`fl_JBndagAF5EzA3Q(3m{rASGy6xS+av?at93&v`=<h4o$'
        'P_A|6uO1afVXazWbGlZen^3L2u2YHa6^KTw0*n2ph4$k6tY$0|C5w3rJwJvI%ls$DKZLxh<C5-|DQFennh!k#g45G0Bc4c3t=srbgf*>3#&DEs{W&o-=GE+a'
        'rAW586=O(<@k5t^7BvIyFPdT(p3tPtO{Tz^PQ<)HTjo>%!fnS+iXQE%WGPJaPAlFdA?fuBc>}WL2Tyf6T7~2Et-alPvaC;U>T02DnrHP!i>c`dBOnIY!qQfD'
        'zlMe8?G0HPL1x<Is?2qrLSGE1*Q-}*s8DV_h;?q&HE~9CXMT-70Cvqjz=^NH-1gdPPFvj~&|5_7jb>c=p-tYqXbtIB!-KGiy|1ZJhZCmjZCc7s$+r=VZ7SsS'
        'Ti9+^9C8%4==GNWp-i-T;%tj*x(J4b>_(3d=&f|D)L%!-4j+Vy8m~(lLA>zE-t^uwxUE`szNG_BX5A=8e&&`pY6gm9xp-f)w>03d9e9hItloG$5zAu0a{VmF'
        'u2T$p=hb?rK6-mZKW^%i%Z;B7w0W!Mq8FfRoFfUKxG~5mhTWh&!qka6g>cEg@3sHzZLGJKyq3Q$8{JJxdJb&jTqZ#0%)<R5eZ8!>3bTA^qvJ@_7S?4Z%+qbb'
        'C#^JP2;ru;v~s^abtu|8@j=d}pKqcxI@bO{sPq8WEm9`_EX1Yuw4oP{Y+2XQNCXcPFY*5Vc>4FK6jeFj-tw)I3jAI8*HiKJ)0y3-p@lK%Sru+H>Ek^VY5d3m'
        'Nb4pE(P4@n=2bI%<@x(`J6U#^r^kM})uiLVB!qX&!Vh1H`aaz==@9$rPKX}3n(^Iqs#$sXIE^o}c-xO3&9{W<B?!?I(~%9|#9l}rFG)z_ZPCP!_G^~YGcz(6'
        'zC^x|o>k#SlRkd6WI4V};*F4xpQgtwgonw%BhGt+ko)mOY#@TSx_Bpr2ksac1n^E5?^W@{FvY}A27Y$F*Sg$~r=nIK-Z4knVdjGdyq}&+iA_hi!Cy=Qc&Cf^'
        'QuxXEEY0iQ^9(;R$J*lh@zgY2gip-FCHO?oV&XG%JS?#vKi<a|=M#>B$uI2kI|06zYF<0D2sPinF$?f**5wnuOM*`<L^1Ke^lcFO@sw{9;S<`I;0LkdTkZrj'
        '_2aWH-KgTpIVg|sm_b93zz0?Qc*jkgUv&9I$713=*Y6BB#TN4k^+@o8Sn&gUHP-g?spVJ!Jkhr#@KoOt;TK&#5s)+S?4|tR`}u_NNZ={QEPy8+vjo5B@+rs6'
        '!zb>jZe2g0*f3z?XJ(7@)&tPbr}ig#_`+=5%+iiCT+fh0KcDan5_rNhNZ={YAi^)Ye9Cxucwo+jO6tdFUAj@llS_mWd}@hMLOn?eZ@B@F>&H`D=puY#4_$&U'
        'HYUz!Kj>=5i?yy}cHL0=@l@9p;ZyOT0H5evOuXkV|2ikYCzgLj_=Nf;_|!Q>9zHNPSG*CxTPb{G+9ue3JmvRA_=Mk=;1hmd0#EpT5$$-f*5&T%Rw<K~@~N3F'
        'R{;0)T2B4=tV=hlcuM(9eo;NFGL0wCShM)vaF;P$>E~1G;o-ScMM(YltV$;iKZ@X^Sn;`Amdq3M%q>e1x>3cGyWJA}VpaJ;toV){>kIISc!!Di%nf7SBE}3p'
        'sN$*BM-hI}<%=yL`M_O$^!@m(OE;=`a`jPyPnnK{dXf}Aa`$X_alTK?IXdrT@eJOo;;B%U$)Aq&%e?VN34V%F{K6d+Gi#a~*zbFI0ld_9ap3N&@HQ+1|9Bz@'
        '@To01f$~%DKnvg_@j8qZz=IUtGT+kz*N-RMvIySl;++)UslH`4gO_^CEO_qg`9=V5Rq^EF5sx3ZBNpU-KDBHufTxzNvxIh%6rUSy@`BkJyi}+kxUsA?0(h&7'
        'cT#xnn@-I15m`0&#WbFBJ50WIpj?=4M*>f{9SJ=7{wa$exk;3m2{sIOmL<Z^x_r6(BfzzN-jVKUK6OHfhqug?(_94bK^0G)+mzrJU49nRKKFo-&HZ@t@SOyo'
        'I(#R<r@9so&ptoJTb`Qc7pc{+$UT1)pdU}Y94*2pMqMU9a*r_to@3^|y6=2Hp6a_Ie4_8l@Qo^;T4#{JD{G%xXW;R(?n{c(e6g1lr}1JhDb8p|>?Oq+e$nNN'
        'y`&fm_h=~e<H@6;5`5}ts0iPv@~Nc^3B0oQLFz5P#7$kxd%JrYPln7Ad@5uX;8P(p4-ZV+Odx=_QuyiFqS(&O3?Fpy)bcow@7O^@>E}~Hg8-fi8U*lU&>+Dt'
        'x_mju>A4wgOh2C3P8Y$0DxPXv3BFj$ljKzc!Wr#=)Jc-WJ)amtKb~5D7vX1JK9w_shmTC{I{`fLs!czfc;7&R9(4;(?F%IVe%9q%r;4ZcyCt+k%!8Qx#7)8G'
        '1n@y9E$lR&3Z_K(MVFtGZt)=sd4}mkKS`4gL8|bX>64kUPUbpgCciL;L*^8>aGid|pSUXO>+z3=PmjmZZBavYYkUqf&xaitKCD+B5c-?<&w92Y_1Q9?!^ZUB'
        'nYP;VnJc&Dvuh}`{fYWri#~y=H&AGo9zVQh8(AU0VK+9uNR=6weNCgj?ncIFSaS@Th`v6Zo}N#S5BG<chtt!#A(-Dlw|M`&&Cl^hhR`3?N19xbo%=_X!F)LJ'
        'EG?cp3DvDM)UCWvH=4sRyMaC#H{c_<;b^)+n@K`G%l)8G+1!X+h%3cmFXzM4^Y6#=l1tN{PWMNA`ug+E?{u#4u7rd&gjl<V6em^}OGqg@p+rYvnUJpgperF@'
        'b~+a~*HS=AN?z7ix~}AH?JIIZsJ_y5{ckOWX#2i<dRsNtcOz}HiS=E+T8YU!sY_DRGL`jR7}@MA`!0@b?UsG_JGM4V-z|^Lb?Lf`v2K{1(v607kBO^@p{%U$'
        '0>xIH_1#0*+A#&CI5{zP;dq(Eq=Z$ZkRxW-b$P8;76heaF)@BwW%{nrYc}S-tMu9fSt}<7RuMy4K;IQ|&F1XIq)<&GDF#*%Lw3%t3)-4T=e~>7TEiyZscE+`'
        'py|69tJ%&Z#lR|JC_C%B?yEVXO=42QDpIH*Kv0a6tIfjjtnXT<_5rQycBke=fFdTv$%$DQIQ3mQ)I0(RilKDI6cd+ObKhk(&DPv^XHD}ou<vG>=EeUcCMB#Q'
        'g<Sscx)7#$Wxng)mgZH!uIp8r*Jt}~Drs(+z6(p57iglG6u*j;u!<D2VdTU(x!U-J@oe7(63y|f7n2fJkwV6^a$=lZZPGH=%-fj_3uhXA8QI&nnY*%sH~Sf$'
        '6u)rH>`GVN?3uHe6fywhiOI`U)|YCxIsUU^Qpoj;uFSPsCk;q3eibp4Yi5eEOBaE7xkDHB&Au#+tx+>m%EGx>U(&s1pV^gqPia$w76Yq@k=xXWW#OO+Vp58f'
        'l(cj@<HV$p6V0xiQ0>-S<ix-#Vn}Q5%9o?FNlQwhHtCI+6cFp0Y3Yh4vo=e2ocmJhGzT<-VyJ+oFN05O4A7S_rPVnLN+JE3pcuc37-|s6a#9F0b6rVKY8L=I'
        'o$MsdLjW^_OJ3MAec42so9262KMv>f!`H*(-OIzD<J2EM?2`{6Tkm`_W>`_P&(8XS4~@?eVs#|OntgOJc_`M{P^Tmbdjx`k;*&4QS6f2h_940i!GjB_l<KWH'
        'ED9DR`fOr$rurqyOVL<oa*V~e>UVB$GGr8Ia!I*V*O1zTP<)62or^YC1<m_XB9v$ff+Lu!f@L2|fM9$yAx2Z>6?FkcVlfR?(NyVP3f3K>kB~E@P@N+)d*@Lv'
        's7Hi)XMB~T2ln_iETer@bxKtdS)2E8sU0dO#moQI+6HWe97A?k`6^GKgT3_za>SClWNej2A8Y6=YTRLA1K3i{4#4a$YP-||p;+4Ln^@ROIb3l_H&~szrM!<h'
        'l<a&4Tjx2#<_Koc9F@qtzZBzQh8I1QP_<NW4$v%2GWfyOFIetlF!5p+32W(0rGc~ueCADZ&Lxx^D#O7VVq;m<tivKz^J6p|G?!G+;;_KcHFpi4_9hHP4u4nn'
        'Hh$}FRgbq}UqbRGq84llu8ME*muPN-mK=4QsyV86QR5zq7)o+Ep^{9=wd$Y@MOHn)?y-qHb^^%8SyydST=Y6@$m*MApX0D2S8u)U(a>hpn)cp8D6js+#aQi&'
        'p#lI48KR8_d~M0FPbCKv3YbgJ$yFaf1)y!%<j|6_yrxPU=JVc}Y4=BYv5U#gc|W(u3IuCk)q-tNT^xcP2V28H!n%}V3N-pgXZHqz3s~<Iut}<RihEOesx~C{'
        'QwTG4u-G%uEQ&Liui^JyBh&AFu@($A0ai3rDP5uLO{KJ<VjNl`3?+sdYq4>$^%J(_#nmwyA6sCi@u_ixq+-v2q35jqIO3AGreGx<w%Dkt&@bXhgSHm13*^}9'
        '$53Q}xo?scq56MBbBy>D)$VZ+$#qek8<eIVjj&6gA5Q2sz4d-H<is*;D_gt&j9nbON4p7F+cfH^V12SNIdmUT%_76aSZ9Xnytg>Y#e(0A`19LF!XN~?KRzD*'
        'vvS(A_s{R2-#-g~p6J`><EPWt<M}cZ`aj=hS-X#4?*Dmwx%={bynkI<!v6+|5D$YqJcH@j?(^aK?F%pGFUNu4-SK=ry}dF1+wk$9hyT6%{qgkgyYun+;r`3v'
        '@$w4v-@pHBGWK_&{wrtq{OR~~I6s^&OKaZ>_4$1Ic=-76_%^G<@p&+K>`ov5b^P@5@b!3isqdHb^YQg8{3Qs(0LS5ErIZZceCF=?c>elUbr|G6-@Tk(a4L9z'
        '{PXa1{maMG^UJ%FeE<CZ`Db&IuZv7~pARp8jG~}_3|Ez^g{ilUv!g%%YZh1Uy}U+Y*H6sVBk<Q>94B&q{c5V8{5JZFx#LNL^{@I%i)uN{vi-eMIM6D^=t7>?'
        'N7ovI;j5?LEv%Z#hDTDqSBjMMN^z|+Mq5H$v0$u*8>SYKE!p^Hpx4s+t4D=VSgTgpQEv9PRf!4J+Uq)%*j|BXv?{RJe_CiS{xBDbu(3>(Eaolr{LvAocK^xo'
        '4<WDWxTO1K3R=at=0neb;Pmv$h$oU$>o$H9VNI)%F&w2@e@+aIc{RIUDUvO2#TasY`8V4@i<*J<7frDXPiWHSCR5-{Ct}{9EpsXW;kIKZMUQq>vJ@tIrxkCK'
        'ko0<mya5f*&is(6PDiV7oW8ZUTThnt=}lcNbWQWD-e@s39bp8-09#nv%I?>&P*)FGAH-%r3+Hreb<FLpa%jZXX_Jdl*L4bgp|74ZTdAQ!x%JrHxmC9U7(uQ1'
        'HTnS9HTwW(T2bYnxxr~sPFvj>@%>}>R1sX?Lbvl<4J}>yp@!JIg8=DPgO;#~jmW97kTYk}+d-CHAK6BTxT!$cZ(;9WaUg6wFVX4Q^|oiAOc+AqY+Gx34Tgs7'
        'Mvr&stwgQVg-6RmAB2h;uS*(1yzt51^xi+Xty*=yZHMa2y0MP@tTS)aG89LA@$O}BJS<o{Vi&h!y-|B22!=GV(Vt`2SrolfhrM$qy`8=vH)qP_#?N@#yj642'
        '3*$9T0|ijr-enZSZqOcKYFBWbpvtd$)N}of&TX8uxJld4J6y1q>n<DJXG?m%aH2y2bk1AcyN_7IrX&|!Iu6opVYO(&hTRq%*Gf~A5N>+!E%)0~hoS){YLq+2'
        'LYscRshJlz&X%US>UEoxi9ZW*sYPw*MKxR2bu|((#>C6tmjo4~QcR~H93@r9!oR*vA#^pwBt5IbjV67(w<C=oIRI(hBq2IX(ZjrI94ncyoh&=d(_=r~YSICM'
        '5Z*BhpLiGfFzL+Oh$iVy>f#QrW_&lDYE~XTPUDNzl@^n_@tX7!gy@Os$fD_{k5?|F@wRB<M>|Bz>6sZB_}op;s&J!8AHR~c9A75!M##rc(_<FG!(`wQ=e<G5'
        '{dgia5W!nrypzHMcMJ>yc&Cf^s(50UV&W$QKWl_;KLvKw%ELS6D4STf(14$wONmWKxWQjc0(hs3_fq)D_$(!%n-U-~$J*lh@zgY2gip-FCHO?oV&XG%JS?#v'
        'KR!7i&L<oLlV8~7cLIDb)x36Q5o*4DV;11stji~Qmjs_!h+^V_>DwUm<0;=J!Y8yZ!4G1^x7-P6>c?kYx>3cGb5I`NF@uI6fe)(q@s67~zv%Lbj>W`#uHWI^'
        'YBj?r)FZ(UV#N>a)mYolr<P*{@I>E|z*BuogkN;|L_p5OvzPLN@8=W7BY~$JvjCoS%o6;f%cmSO51+WBx^?}0V#9!mpP4NNp-X0``PBX-4_}y#n_1d%hU*!4'
        '_is+~3D1xP@PucOz*C+<gkN;|l<^4QiRI;B1Z>CZ;++&8m=nd4`tezpZdCE)`l$q;T0fOgPm;o0ZZzon@znVO5k7IiK!Pt8FwAH_=xWD{wXS1!-B9}RRM!>Z'
        'Q^B$TpXggmyyvcsJ14*=*2YEng!(1;)FDkCJ}`Hlyb-`#DSTwwCfI&F<@ZJSgx{Co6MkO;PxyTi?Rc@)<!*Ubsjrsusbv7J0PfMgoci%umu^(?l=7MUqI!~N'
        '8c&^6_5yffP?5kBrxSU6Z@4Q|uJrS%#^vF;6J1FC_^e7N&b5l*qge5|yV1;-Bbd9<B6OpQCl4}6@QYRD2eINi_Dn^9Pef}>yl0*T;4Q(-;DaijT38n07hS&C'
        '0+<inwNu}Z&$@J@iYM1jCHR!-NT?@C;UjlDjyFs3iMhhSJ2XCnx2kw>y7(ydZndAD29^1~6(#s7O7RPK%+0JdfWY1{^8$FOg9d@S>BQUW4*Y|yAi$?Ka|Oyz'
        'y*)30kHm{qRsauDc*}gl4_rT<@cJTntBZG1c&GY);tXEu{lwt8i5-jp-m2oMr7sCQwe-c~2kw9fxt~vM83^F1ErTqfog~HQ#>%`<d<HKyQ3>2g+!_JA)x|q0'
        'JognmW?qx5nv`W44^9^!r4}}Wc9>t7UQGf|cr^(;`Q9~)AGyiHn2BW!caA8+&$@iMygR_Pecr1K(|qdi7Y}cl%gVV3;DaijJg+RlFS`6JrhV?&FPr=E<he=-'
        'K6S2AfKPQT9-e(Pj<>ir%`Z}GcaeLvEI>b=N(vytCq`W+KXOl~1fFB&rmWzd!HDdfYa)E2@5=CvDxX><k-#f!-|6DT4hY4}e9wj%^Kd6~B6z2Z_o{fY7nft!'
        'eQ|k)Uz8hH>c!<)xF@2aA5Wf$mf%w-qDA;dl~1iAN#K>W?{x9hDiVvIxY@FK2_>fS<ZMNPPt8^Y_|$BLhX<zVClJ6}Dg5+AU2My5h7Y=UYU6{)cie!g^y9PD'
        '#XDWRSH)8Sl>nX$s3iDBxpBq3zUO8DGyQnt5QzvLRPj{XO7O)}L?y2pEYE01ES^f-L%$*P<Eecc5q{R?Q#qD+_{h}06TlPaLi^#wOFR;EYIR3IHROh365wZL'
        'K4j(cJ1KtRW|edT_#l+&IwfwrBf>Ab{G4=)4^hZBOy@33nsf+Kh0jd4$qYx>r)-$~!W^-fQ|Q8V%N2j(_PejgKOR0k9!D484b`pjIm|pCc3_zK8>dhn`(eGh'
        'zkgn48`^C>_Z&8+2jB2r5c<rO+w$2pl-X`T|5Bf!!`HRw#4Gm^=&0kG{Womb=fjHQ6g2cT?Yg@kq(cy5s*FJs(buQb)AQ-^;r{UQaC%xd1oIuH@g9Qx+@Ir('
        '452@&k2JX=JNJ(&HF~u@Sz5xRBviT5P`UC87&{2XMs@?8GH$?0aO2T*gEo_d>?;4DSXsNjNXdn`QXuwnK0H1DemsxX!KPQ?MvIY8r~4y5ef@docS31JC?R1D'
        'A=a)T#fjC$5>m=eD8pA+CZy|*`$`Cyoz7+SwG@z&l9%<Bu4~3y`-+?ps;_iiX<kbq+P?4Z@m7uX-Ll<mVtp4%S7P!`>f-0LOl5tS;5PfpzRPf1yJg><wXF@)'
        'cXMrXUApd<ts7>ibW3a9W8x}eC@br`6t-1oeRr$2c1%GjPEL$nI9?_(DPa{U<cQgI1!$|41wkoUOpISvnZ9d5n~k~edeHVj*2;;2Rm4yh(046nvpIV)DOA%)'
        'ih)(cke##Z(#hu0x$knw*070pve_*RX!>sBYpqM)t$EGX?Bps#S+k(dC~IblfrW8%5|a{EkwS$Uf?}LpZ59TBeRsaK51U<Azcnv46fr4IPRzpatnWUu=5a<)'
        '45c%sn7GWE`);yow&uPIt(qsBeb-JkZ!sh>DPa{U<R(McZBfnZ|5;25wLaT-`%?3gX4fT2&6Vl9Z>ZS-`mP;nUTunEQv51X!YWe8hLIEF<Z9y=hRuD~z%+-='
        'UQ9|@MG6@<%ZYJvwMolHfWGTQnw=(3OjtN?>bqZ|eQUle*MGA+<4N%gBLE{Ng^U2YlF&DgGg(Xu88!37<Yg_>mqEKdoasuW-5i@+F)8F)Q&(PUt+OVi7{7`b'
        'YCL0#u}c@|c$tA0x`4hMtj#O5JShw3&3!p9n@0dSDROhbxNsYwFIS?{<{2qQZu2abg@Fc$NhzyHA&0ZBtZdDJh7*%QR;DY5T63Q%Vp7OHBPYhm)n=6=2c#70'
        '$cYh?0%8szEnPWh)@JGXiM}LG&B2+V7%DjH%NbRR*(v4!X^)!)#rRdkkZT%pQmoW2eIk$0!cHd*PP21nrV3g*r|nBy)7&)QOD}UcpC7&+9`9Zr{v79+31JV>'
        'IcIV)(V0|b$<6!htS`o7<8!PtM>(?x<4iFLLe3DXFM{7ga0wtJFe#gA_sLrPWpOqb{EKMtNBv6+K9pcnbYM%hJ?ikACV8JjNHL^pK?`7SGGr(otCDi5ZhLkK'
        'YZ;;|_@6B{R~Ldn+?NueL{qFY5hV=2nfDg!7*Pive5@j9ANKf-kP;Tjx$2xf<UROgL&yLL|G%n6-aC)Ki1=%R-!wy)T(F=Qntj!Gsv<TlOTh+;#YSunR8Un5'
        'w+{f9x}h|zezij8&E8$K66{56u4bF48)uWxE<z5d@l;pCqb{+1FB-+74wY)LtSMUWu#pU4JNo*UXcE|vs80M}B@p#(2aS=cw{rKFGWcZ7MF}O;?G#YWCT0ZU'
        'hwA8r!?wT*W|Wv?F;xmUkF~&GgzT-yZ&huGW`p&M9<_pP387k8Mu}+uE@!l2myE401g1Jix->@e*nS2|GL=q4-p4%Xan<c<&h1M`-bB=bO`+Q8c79*{pb;x|'
        'n|-R<qI%UiVArq~wT8;`)x`PIqsl<uP&E!NZD9&R&7}`i=T$v6#%v>E@5ip_(D2d1E7M1V3UR2>stX6y43-A4pr{^O^>3_wa0bod;xm$sb*D)s2XisDOP8rM'
        'iiL?0JBvdT&iDsadb*JI$$o2#-0H%xKb43b0xMpyp4Iyz*by(jBsgnP3qFp!HyVop<l0i|!jOK^!^JU_0L2xw|KdWen>gpBNGdkJF@t(kHihk<(KL#~)(8oI'
        '>zc6+4K8JijTMtEF!CCyQe9O`q{2|-sFv8D(0Gb-7e#PPz}PtxAjb`gdKm!c{ASrB4f{V1j~0Da7<uu8x`c}tyZFyidnz<;^i)`0<8Ad)4Jy@!;rC)|Er|Yq'
        'v2rv~98;X}ID8B(Czw6<>;D$U)?>!SYodcL!JCn{y^P?)W*U|RM=&37C@v9QrU|tVLn{W0qh?GlW(#RFyg?Wa(xZ_9?FqXZwi5;o-;Tx&Vxaru<KaImC)j)c'
        '{8#&oMnmV{74!aCF_FOe`04cZc)rYy22-tFwxjppciCS(G2<st!sXH5Prl9Lb|1go|MU2A_vQI`|GMvm{|$0_9tJ6;hNbv?cz*lB%lXT3DCl@TpWbpG{5E|2'
        '=iz_vet$gu`|f;vez^Z~c&tkE_TleB{a4QJ`P1>~aDF&d@8s`3pHCkTA0Hmy=8cyT?3*9moj(5S`03^0>+$ZQzc1(K<LjmzdhAQ2pK&C|37`KqMC_iA=dZ6d'
        '@i54=zk4~o;AHdu_~+s2`j?NV=a+Xc{Qmj<^UvmVUzf4&J|ABG7=>B?7_M7YOJ8rvlShC4R|sA2yS&c0ub-H!N8qo&IL=A_`qflF`EB$UbBD$TD{S?b7S(c?'
        'F#da`aG+I+(cM+AkFGTa!<VSPTUa%f4Ug7*uM{cimEu}ujJAZhV!>DqH%yWvTQV5sh<Ginzj{;{g|%vh9bGf<HU*tft-Y>OiR~4LMympg{ilWY;t#Xx2ph{p'
        '$zt9@&mSGtYWJTU{}A%3j!U{<rl3`PYd-W02u@G0jCdkBwQl1#5!SRC8N*Sk_2<OUm{+swl_J^VR*WGb#t&TvTGR}*zi5hGctVplH<<!wIuY{*ZJAR62)7+O'
        'DSEW4lBF=wJFR$=grwIi<PB(eI_HN>bvjyw<Mge)-FmXDPjBjKp=+9F^+t=S=?Ehr2H3*VR(8LJh34%ISsFoR+T^Otb)7<A45-(uS8AwGZas)~Zq+q$Ms#O>'
        'jXnT&%|5`1ud8G~H#k4YX{%cVdW&ei(TpoUw8?uHts&iNcn~(R_cb-@aKd!GO-tD+`8I;FO@*9(3){_#Lyp20z25Ral!;bPoNZA}7s1ew-RSWFy_JrY`s--f'
        ';e$|7<8?_Rh!;NDo8DUnw^ggow{*bCtQ*D1&)o7x%|LN17w=2<mInN_18;GY)f<l|Vp&KNTf{kbonp{Cuhu*D(c2^XaZ{gMZv1qh&094Wy#QU~97zDhjX_2+'
        '>;~--rcTr;giHQ?ul;9lW4*oPwft?_=x$Qdb6^waG66bg7Va16>t)4NnB_|w9Y><Jur4!Uo^A_1X{9Mc2sgc@mHX|fL($fW4{|pBd=sV7vGxx_r3bifkuvdT'
        'AuhG24ZUz=%esz6B6yg1iT9FdU{s3fWObt?-&pw9Q}IF<FHF+2D%@z&$9pK!_>lvU)=d(k!xTNttH!Ys!rIBQ!#q9q)2${QAPC_dv+#*`8xNDtyi#bA?xZe~'
        ';A+Nq)2U|V;o~&ENL{fosT;3JFF}Z&n2s!(Zu)phLK<(2CVsSEvz(rpk%7<M^sEXun)LCjCCl+;5^scj{4_mgAv{b59&z3qgxrrOVgnJp)x|q0JaEUrAb@we'
        'c&~~lhAAd~GVrrT=%!R)N3A@(V~(<kb&&}8>A95Hbc7rH#Uy}tx_B>zpN!8^63VF$i8<C5*N>;B;Uauu9xlNrdKMF(nd4!J{rK@dzBr$73`~Aum){BSy;Sqs'
        'nMJ7i_KjJ9Z?i6+=v@+gVj+r&2c~a>(2u8ln+TuKz63vr72k3vps639b?HVGPtHMke8&tLf&@OO;>SB~;{2k^Cps1r@40@5cmL50pHPnkKZq4SuvcSkKc8BT'
        '6~GgHO9D^zEfIdv<r4up6VG1C55AvI7>@*=a?ApF(lJZ$i!PsX%shPJj_TI+^N9@uCVpnN7=$hgo#s>flRSK3Hg0BV#~H3?$f2K4cm@eP;Ta_GlxGm(7hOJO'
        'JUl!w=Rzg*<FhW^sN%^bLJ2;#L@1%2B!#!!fXDUYsV#I7KCy=`!5147XS5%5wd2KF*D<?pDE)Y<>x%HHcu;^(^eradbC-Xe6W|lezao4>{StiY93l@Nn42rS'
        '3+Wwq*OG~kOxpz8kEi^;2%qr#5`4n%OW+B=FQOeU*1FtX-700$Qa&})<qF`QUdyQ;pLOX*6;COj$uFvhRi^Re8EY2b8}2fOEB$;*Jv=;jstBncpH=C^;YSgC'
        '6e~V=%aVD5p1EZyLN}^-a<^N8U#u!Wh!x+lV|@WW5$`bZp1EPnTf~^b2UR?^`Y6ILx_q%EBp<k|kG>zDb?HVGPp&>n@F~-gP*0M=NA8{tFV6RgIY;N6ES|wz'
        'RXi2SGWpYyewjD^D8WxrieI>cVrETq1N(gsFMyZYE)Lv%72bwr;2%!}0Y0@QCs2Os9cTf3BwmNH0(g+ZTjqOO;QH}|TNc4vUA&XRJJq+$X7EyPnFY^%J>Ll6'
        'tty^eJmT>Kcf^9+&!?8H1@P3eb(YXhlHzltO<piNgO>{R12>knMgVVh@lFcQebb4VJ|e5;zL>^SZimU&4wMVi?MUDWw<Cck-#=yXBR7c>Gr@-8&ay=KS(h)D'
        'e+0O;&pXmR&8JQX@$i<pa+-?(KB(f!bDI+UqRY=>+UFh+vbi5m9=?;{Q-|*a_*B>8;o0Y>c*|4M{35mb6}jh+0`%jlm!n1a#Hh>UNA59(z;n#pSNEOo$5VY*'
        'girKc8NN~FQ|k;8cxCNV>kK@8)_qBFnlJW};xu0DCB+%-h`ppZ!!Npgv6mEM;T{czemr?JRDw?(4He-VRX(+pA%R!cK1jXgm$<2Gd2e@5<H?X&f=`9a0(>fD'
        '=HY>9n+XK)Rti5oTNK;5nc;&jo?0H~@f|y8DE)jYXb`|tL4yFE3>qZ(MVBw<I6XI`jp@e|+vy^BP{mViE5R2_d6K+pKscivkUB|{xaSi?=*Ls*?;`xH%cpXN'
        '@bHnTeJ6k?UbX3m6Ym>H(4%hQsePd&z|XpT>s0a7ez$~nh<Ol`pSUU5oB%!urG=fwQ^Ax7zv%LF(k(tjA<r<K=qG8?AxITIGkr2M*2!F_%;Xp5aLAnE7OvB;'
        '_!Cz}eLep1@age5x-Dv`ZjH}j=J~J#!-w_C144iE{#nm9q&{2bbJ&<3JkwTtK6B-^e0B|Gwm(t7Ytbh#^#%&<(&LBMY$Ge=H|)m77pXD>v#)8?*WJh%4Qq};'
        '6VcbF)6?_m@!|gP@^E@uHw5z==oasvxA{5V$PoIY`bd*2vUC5aGMEo1o~6ZeC!xBPhPsva=|*!HW;f6$;|6>LHylkjXfsL3XSp8~Dw`XT3vs15?B#rTdj9=*'
        'UUF&r)9L<*PhWrD`JK)c-j$HBh7fDlkmAJZVhJf_CzR+YEECdoA9N)I%ueUx=2{9!Ny*FlO4pUVt$jsK2-R1*uK%s25N+RgPj9Qn`fj9cHnG0TS1U1jCv{0`'
        'TBfqT3nQC-W#7e-t=+Qke#h2^>AU5zxh`FIG1d*UQ@YWx?lEx{F_e|{U7*;iv%Y%>TRWzp6elOfE*vkDn3S-J6mrDux-PHP%7UPjEGEV;t4!Y&dd<e%ca>gy'
        'AZz8sz$#)W3+TH-uGyTum=vmMB*nlgV#v<fbwOM6=-hXaT5H(EJ2mYV1~h#aV>R2Eq!?I53}t71*L^idv`I`#SVamI1PF?8a<y3)p7mYp)IOkf-R{)92vEeN'
        'I5{y31E;<#hnhzKK{1rhm}25GYwo+OrrDbN?yPB^2KL=7)4cef#H55(q>#)1T^GVMugrJd+tR!W*mb>1^ZIPxO(o4O(|2J>^8!s2lj2vA5>}ByHjJDYCs!N4'
        'FrMwZK%zOG^<q-ODpJUJR!)qQt4&(wnt403Vc|@pFC%;VHgi{Y@Mb^5lj0YSnO*6sn>}+DlR^f7JTZBh%KB36HphQfObWT4(UrMY>!blG#;+oVa?MOJcIhGz'
        'FL&s|zS)<hu{CODN?ABJ>r1-V>@&Mk?<s9+&|+W}F>;$4u`C=kK}<@Kl9HBAXPlT6a-!Ll6RO>si<}r(MGR@pUHNi!Hfc#I)F!<VlLBI0Gc8@wWY%Wsj&om1'
        'o#uc>Pz)8&^kwjAjRE=+rnEX|K`Ep^6BOfD5kn0ESxyRJX09vgN$mn)r<0wec?e);aLEf>rZ1aFbJKh;>&M}Ie)xKLynA{0bDa7kxP9^=Wb2(z#tbW(_t{xr'
        '@S*WJ*6Dm~-bWXchhmKlbw(0!djx`k;*&4QS6f0B_940i!GjB_3~Ou+76l6ueKs*yd%P$vMPr@GF&5*huL0~GSa8{vgvF`y<hg*zlnaV;F4|m|Gww@?P@*YF'
        'j$nqy<kCKt0KxcZLX4GSyxW_Mg)~?}Qzd(WgjI*=BjgMzRL98j-g#6@v;m>snW4Kcd;Ag>(Z1?ARpFqEd+;U~R7{GO{~M_qu+lk(>~itdLXs<c>kZ_H1$D_('
        '$7Zm4&Z4#*mNbB^vIRljUvze<0V1)aRr{5Ff>eA#p;*CCo%+RQ@;>HJvhx|+q<WzT+aj1jTU1|+`%5V<7I@J@33W3C=KxK@B!eHS{c>mbF_?I<iiDM{jK+sO'
        ';3IF6b1tFWP+JXF5nIZlW*wHP(g2zbRxcH_H!N{<t=%Goy$M5+!{4R7jo*4&)!Cij1In|(qXKfSGW<HXM^hU#W2n26tD2+wrQc%-LrE?t)R8H<)||Hkk;5-K'
        'v&R<lX#bFnv##2pxTtm5j#b=(9U#YVeYh5hzbtW1t*CQvA(U5d;$n5(2C4wS+7N9t;B9po1lnWC!Gr?lQk^_f0GftHvq)G&FjdB|5ck*#Cp{nO!7e6OxxSHE'
        'VGV+{uc`^AIz)!O9NWV{!pf9Vmxl0*-dv0W9H5mK<IBi!%$%E|Ty5S%m~r0@dq(nTYv%Gb{Jv{rUJR;O3nmAL^{g_4*|ay6&W5e)Ew=7ZV5q4U+ZG!?VM|^d'
        'U3=SOUzurpYRsUZ*fC(vZI(TH>Ex{`SViZmoday9d~q}-<cw~kayFC;!?r+Ge*0eS{E14CT_4cfpuM0(XFLucxh|=5gVNLk5jG$C^^4OesdC^r)}V0?nyGgD'
        '8M`)MwMz-H+PS&(P_RDPm>l{IsAi7X4be&m1N3NEusFQMg5Qn!^V{~pAn>_AJ|6zFa<a4c&+nh#KMQ}J=-cPxr_<Nt`7-|*Os96}l}9fj?{G*OKZ<bmN3UP|'
        '`@y%#+V10*`+pu^?!G)9?_al_@V`Mm#ls+-&#)Mu56^F3csYML4&@xr=hNGZ=f4df|9SY|yWbyA|GqmPpC9hO93HFEynXn)Q2&*)d;WBMI-DO)m+ASpLVZ4;'
        'J{~?kJibj1FGJQh$GJOw{MYf*%fr{>-9>?4&d<l!Ju#d+V0e;pvN*rOfbiQFo{#6RuQl;7NTI%aIlbVF^8Wbe;pzI9kEiFCcdz^Y`Tg_H=5=4!s_s4?Uj7(`'
        'RsR?+PF3q$Z;5M1fBsj@TyNpLPOq<@n5#$NufI6X2mSihR6qG`^cQodoCeEi^_Ldaa+s|9d!=xoRf^HQKCh3iH3q{sSif6XHI)rdwtTM?De0BsT4jv3gt%hC'
        'SPeJKP$FBh@dZP#rS(^j3Zt-At+1mM?{9O?3Dw%`I+fU7foQZUu-JcEXfOUSrHQbyOq49<E%f}+NvU@K$?*>%uj;s@`(+AR#kb}|&w$|c^vZ}Ql2hw8eiLC$'
        'tC2ArrCNVZ42^j;yIv`hEpEjaa(st4+dzw&f%X?ou?tUV(&i>p;7liC-k>dWDgfcOV<$zAc2%+zCVHn8Z<3JodWF0J4Ugdbkf}~bt8kpYwYOVOmi6gPT`hD?'
        '^Q_)zF*O}w1jGPaSlY_&*RasMy&+2@$V{7DmAS4{=!*gMdi6>T70Rs#vCgf!CeDcN%&*Z0z^>T`IPrCr&*cW^2RUtZi$HG?tv8x+<%c$T@1ixNTMZAwCicFj'
        'MjcL=uD59^J0;&nFt(|X({EwBS#iiw*rL~4{)aNr>WQ;0s_7ya8nPQbKA^YKu~L5>EjxS=Dr&qgX$0}YCwtR-%iy+Z)%lhVIGJ^$82Oo7-l!QUj^*Ng$==d{'
        'zjoj)ZnApg@kA^OX<~~w$F5Thdgs-8r#^anL_coolgo{t4zziz=Asv%Yn&qqptv!}D2CmjJ;Kz9I)!k_zwfpG>}{;Km%Nt0EgRiUN_q}#;#?*`=gh+WB7MEA'
        'xC*m;X`|yv)E3rdCd|`q!6&UWWeDM>x3qG<J#{GBI`Kiyrk`)3G&<J)L8$a~lBd5KbK=iJTxw4ndf~{HbsddF@G$Wb?<LW|s1!|ixntp9PsQup6#qugs&J!8'
        'AMc?^<3|oaS~p3E4pa0nuNue7Eo&#s4)gTbPq&(MfFOi-%);|-k@rkG^KzO=x|6!cfvXwcO{bcbhmX_vB6Y*Tq;9+>y#yh8Vmh*Dy6NL332D47n)uOv&2oBX'
        'Mg~52)3YkvXwt{8mMq7YNxTvA@zeB}h43&Lc*J>c5OP1Bhz&&WRu}K2@W34dg8<&?;=L-K7^ax`$-vJVq02CV9kufCjycLE)}<uir{_{)(-Cg)7n1<q>EgW<'
        'elk8wNhonXB<5IKTtA+ghKultdAJ0h=vhpBW{!s?_T$I<_~LxRF);asU4AFP_fpMkXBMI6+c#zbzRkLPqIXH~iG?U89+<ujLO-7JZ6bU^`x5*hR(#8yfTn(Y'
        ')}<R&JUIvD@f|a02om_9iXZQ|iSvstpXgXjyyyBI-X%vfd_p}E{2*5Rz+R2D{d{UURsc`*EeSl;w?z0wmrn%bOgwujKlpw=VLTFe$}tPzNyjX~FS>lnG4t?='
        'JE~jP&nGqvnE095Vi3A>bed1?PxA1E*|?dd9cQ?nA%}iG;Ta_GglCYzQ=UPDUv&AD@$m4#oC}rIkI%Yvqlzb&2qpN`5}|~8k`&%@10L6pr?${V_{1K%1Yc}S'
        'oY8*J)s7cyUB~RYq4eXat}DW);z0pE(YKg*&t3j?PJmA=|BCPl^-J)nbBH{AU~aDP?zVT_T}viDGHnxVKc4dYB7DN{OYjN5FM%igzKC|bSnG0kb*q#~OZn7H'
        'mn(pKdM&4ZeAcBKRXnA9Ccmg2R++|=XRKL#Z@9}CuJrRM_3-fAsUoC)d{(6shaW}oQLOmfElcJJdghj;2;HdS$=z-VezB_jAXa?Gj`aojM7+bqd*+5QZxLe#'
        'A5`(w>Z1t1=<>yukbK~-KKg!q)}<R&Jh}QP!KX||LOn?eAGv!ryg1({<{X`OvUmn>Rq<3P%j8c-`eokuqXa)iDSqJ&ikUUd4ea+lyZ~NmyEt(7Rd^egfqy&^'
        '1o+gJoIv@hcc2CEk$4@(3gAHsZ<+6Df$PT;Zdn9xb@5IL?^NG1o54%HWfna5^?W0Mx2kw@@rcI{+z|_MKc8B*7Qj=>)>%S3Ns7;nHhID93|=bK58PPR8Uei3'
        '#XBiH_f02e`iQKW`(heTxg927J5Vl6w<Cck+>QjEeE*cikK80m%mf>TJIfN`XI;Kr{t@8XKJQ5PG@m*l#KT+W%4seF_@Ig>&uvQZi!MKlX`g#Q$mV`LdH7C('
        'PaVD!;8R_Thi9Lk;w?{2^NZB#SLB{Q3eb<IUXB*w6QeGZAGyaE0?#pXU)^`UA5ZmN5kAp(W%x#wPpvaZ;FYyctuyfWS@$KyX};J?iqm+pmlS8TBleQw48Q2|'
        '#a>d3g?ls<`tjt^PzgSDG*pCdRQc3Wh6G+&`ylm}U*e{&<-OfKjVD892|g7v3-GCsnTH3aZ6*-FTPghXY*B3IW`+;Ccxri^$9L?Yq4e{qpg{mn1q}jtGH8(C'
        '7hS%b<MiB&Hl`m>Y^RIhK^0H6tpr~z<w^3Y0pW~xK<Xq(;+{_op&w7Jzl-p*E}zO7!ox?V_MHHpc-5vKPP}g*L65qHr}l-C06**Uty9HQ``r@SA?86$e&VKJ'
        'a{~AvlooaxPX$vV{G!XxNw@eAg*?M_qMxKmhagq>%=F33SSNFxGLv7J!y$8uTewcY;!j)^_4WA2!>7mN=(eb#x-~wBndid}3?J4j4+#Cu`)57dkos(y&tYSF'
        '@Jw6n`OKBu^4T?%+5SZRu0@}~)Eg+YOOGF3vyH5f->@4SU!=+m%)X{kUw0#8G^{xWO+;UxPEXIL$A|mF%fsnu-4M)gpj*6u-sb0cBSYwq>LX3A$j<$v%3wa6'
        'c$OB=orLOE8tPWwryI>-nB731j2rL~+;BAApv@#9pXGi~sBCUTF2t4Mu$S}U>G}8LdC8^ePpA7MK7IXp=XW|+cvnKg8bYjHLy8ltizTF#olv5quuMqTebAK<'
        'Fgu-#n`<c`B_%KGD_vLew)Pb{Ayi-Ky8gG8LbQF~J-w|O>${P**~I!TU#-OCozx|%X_?CUE{tsUm3<dSwsy<D`yE>wrtg-==DKv<#aK7YPU%L&y2r#-#86h&'
        'cY$K7&id{lZ0(qWQk<L^yKuZrVp75?Qpgdr>$<#FD+_{BvX~gZtTKI9=rtR2-&K0;fvlAi1FMLkETHcSxn^_rVp6E4krV@~h#@;?*9C3OqjTRyYOP@t@6@zg'
        '7|`@xjMZ#sl44*LF_fM4UH8=-(Izn|VHGJ<5FjYV$<=0Ic-D8VQ~Q9{b-PpZB0v$7;^f3E44nF|9BLi`1jSG~V~UB(thw*9nr3V6yR)Ww8rXNUO!MM@5|a{E'
        'kwPy2cU=h6yfWW)Z%gwkVAu63&Fiy$H<dKEOy7ki%?mV9Op0GcN?1h-*)VcqoLp`E!g#jt0*U5$){99At4JZ^SvfIIt~P0zYv%3DhJ`bYzKrbc+ss|r!JGXI'
        'Pl{hSW_G2kZuZPsObQtQ^2Fq2D(g$N+Z_K{F)8GFMpx!qt&;|%7{7`b$~7~^*rkg=yxgG+`(|I3#@48rDP`f@tS{+av(M~Gy{ELPL5qP^#K>)G#IkVE1TiT^'
        'N=jNfopEAP$cbiGPN;TkE^=aE6)~hWcje2`*`y_<P@D8dObUo~&9rnylUbXkJI;M6b(#YjK`~T7)0e@gH3sNQn9}N;1*MSwOi+wpMGQ3vWH~8>nYpf{C$$TJ'
        'olbU=<{^NY!6h$jnZ9fy%}w*YtRIK-`Qhu~@$Ti}&vELH;P%Ofkgaz<88fVC-e+fh!H34@Sf}%GW}lKXHu;Rdi?*7MgWDq!3>2SyNxs?>vak=)B?ul|NM%@M'
        'i%^dxi9VZ{t4&^;_bD3d3<@j8RbK<x1Io$4+ZeJ5)qa`_$V|DQJm;d#mH9*5mlB~wQxF}&49&?EtUqAkjSYa<VGX_88?3l7SVL2#dx3;?hv*~Z3@KCx$@1QL'
        ')C+1W81J1KI{dQ7FJTewtEN*G5W2VrZ*oD+q<Hzik*)y>el28|i?5cFunN{2$Po+blBo{P;O{)PLo9%`#CELolJ^&#U21?xENRt%_(kU(018arS5Ryw?_&-n'
        'JD<VUIgYR?f*CZ$P@y(rHS9&3=AwiW>Q)NQ0h)wK20v6A=FaY8F!5p)3F}xHjSqXkN8TjoTtc~_wwi)<hfBlf3$<!Rv>LRPRM6hA#L>0(ixBoE3`Guqm-c9&'
        '|Ltm3Z+9NQhu^fp7PQeS#jkUFw6sAhhPpeM+17~rXi?9oPC(^_;%mj(GAGgOv4K2(4GrH}S8Y&Sv^s3YDsDmZ&+%IqHYL};EOAb&sB&*16zps%x>#Meff@j?'
        'Hbff@U>z%4HP|^yawVh`!B$B`t>2?%ShR|ivB0Lv7#89lyWphfBOMqvRpt7s!q`2!p@Mx5wTAt*$^?!5=G9OgIvVWf)qS^wSM+9YAh>|lPROo|7(IiX^HBs6'
        '+t-#k?|m^08yt$urr`e?oj0l_UMdwmU_)HF446}yx9Epv#9fLK%BAH~yjXH&`QK@H>?bn~PmUK9^-`QUmw9R2oV>*vpz>U`Z{V=wTl9)Jeq}(-_(uPQW*_|E'
        'd#<$-WXA`OHH_wBh{og4k?TfuZcv)q)KDJ!-*mA!>-}gjiDlSOwcF3wv%z~bm=LRt8*Hb7E;uJNU393i_R!et!*FyS4GI>=wpbEc4*vYMdoYN5?vIa$|E!$r'
        '?EUlm=l9RTpC|hE`S|Jd^?1Hae+ILuU53#s$h#89PjEE7dgNcf_xF=;bG6;aFZcgEzTACzKHk6XI^lnVbc%;THlJZJJ|CXnzVLGXavTaep3kSZ_s)MCKK}FY'
        'zjwbsp8kDzK0ZI(e>pr>rFr}CccK0(XZQT+_;ffwoGugEZ-x4NK7BlVe0Y4D8{&92c$Z;!`uMNor<aGX$GeLHznq_sulvX@<Is-b9EOk>P7Ywt$Me_Mig*|#'
        'P~W|rUT{8nfBf_Cbp6Z6)AP%_(|!N^{`qHfy00r$cb^Y0e~hB4e+-wVs@1Kxw6&u@|0`y$H*j9(*4IzW)gzqnTt6FSgMR&Ls-OHe`ir?UPJ>0X`b&#yIZW04'
        'y;3;PD#hqlpVvp%8iV2ctKTiGn#zXfTE16`l=Mn*tujViLR_(6tcDxrCy_1L_<Et&()z1Mg;7|mR@hO3_qQqMglg?|ol0!4Kr~tvSnNM7v=@Jv&_vi+CQ26b'
        '7JB~ZoK(C2<oJh>S9M&{{W1lu;#>2fXFzazdS%2D$*FZ4zlpG>)yNo*QmsEHhQ_>_U9S|$7Pn#yIle)hZJ<TXK)Z`J8n{2`^%BUOuv^iyOf;~~O%}?T<;1+f'
        'F2<<<gxe136dmnV$x@hb8dkhXLelFM@&+_K7xY7BU>&W(8H=pF-FmXDPj5zTp=<VO^+t=SSrQ{o2iU@jTXw&Oh34%ISqic5s2_e1s?YewwYQipZphJkx5-tq'
        '>pF$Lm|V}Dt!1I*)}wdlR^6ju^a1m0^Z~GI_5sesqROtLKFV}>WzIrpPFvl_(Oc>4jqP07pdDBzz6A>DHtc<+AX9J4b82woOoR0Hs%4ivSPQ*Bzwxou;kR%c'
        'L2(FFIKrW~Jp{!}*$`uqSksp<G-Nk=yhLxwX{{4i?xwfz!EMzr@-3YqGwVhS@{_T=Q8Q2+4#oSDy`?d8?I2g&Wc7x$uDEdvM*@4N8G8F&KW>`gZ2y}2MCt2y'
        '!~atC#Gi$@g-zg<&WhT+Rm;{3$6JS!zEd*+6nAJD#jqQ+P?$P#sSxY^=ws&^F30}D4XU?;zm~f#8{NuEdfsZvkwWJj$o-5RyWIF8#Zd)5tiBX9(M)a&&Sj-p'
        'N(jHk9+(R&&UsX34Q{J%IN6oAQ5n+#r*qIMU;FzBE9hPUnN#b;E6<m#45Q*V-FuI<etj83=vIYEdRB!SP5O8kk;ackBx&6wAv#Ra!@O!7D-W-oEIZ88V?W($'
        '(gA`H-Z2ZGcz571>CB6KCh1P<&I_()d^eqHRvtc1<BQa75R<y`n)DKc=!xmbqUolO=j_sWTQu>bt(WEW%!~|t?xtr|xY4AK-*{P$FOzs9<m0F5F$>{gGVqA='
        '-XP?DJP{j+;H@s+N#TJz1_lAV)5UvLJTXi$@soj{H9{AM0y}Eu;T?07O{@!Cz)#Pm#HJ(M;4dZtywk;dDg0!7mXgpV1CW?wZE^j0Y8o!WC+6W2e4=MD@tHXu'
        'me`LUr>GF;6OMt&FWmC;LgX2~PpW*%?K=UyQ^i9LLVP>3L^p5!F$?f**5wnvM}ki*(=qYD^!yO|@s#Hm;S<`I;0LkdTkiBc_2aWH-KgTp89I;em?2e=zz0?Q'
        '_zb2vzv%Lbj>W`#uHWHZmo>vD)FZ(UV#N>awQAeXrxvRP@I>E|z*BuogkN;|#B_y;XK!=_-_IwEM*>edW&u3um?ii{mrprn9zJnLb?f^1#C8f3KQosOLbumW'
        '^Qqli9=<ReH?y?k4A(Q{(9b74g9M)N3=(+CGl=kuE}t?U9v+x;p_2OXS;(z9?lf8gPldB0d};wzLitG*KR%Z_m$Pg!KkM=dzb1hv{F;b%2*1YUTW&ZjfTxa+'
        'i13N?BNBYEh-XIoL03CotaTmNF_(Tk>6j(>RJ1R^C;Ao>@41Wnyv>6dKC!qj!Y@{pAEfqfTwrc2dLw|hQuxTUO|boV%I}Nt3BNDFC;Ywyp78r3+VNto%RSLh'
        'CC^&Qr`9pJ0=OqPbLz)aA+rcS>+-3k00BI4(2R*Mswcsw@#G5(EWS6~RWMij`ILHic<xFAq<%crwM6(?mv42|LoIPiXos+UCZD@y&wRhevW-WApLO|!UzWfV'
        'OBo{CiB^|ibooKdI30UBC%`8{S|;8zPkiuJA!qPG6;Iiw2*2p^#nym*;BFuIemv!uMfh2lPxxgCJZ1Y5+M#S;f?ss`l<o8IksDI+=Au3^*O7Q{e$3#lDxQi6'
        'nf&RgZkb<eh!T9l^)UH`JE~{aQcPgKkLLyOQd^^eyR*wXG7;E2yCQt*P=ElR%2C0?TjranAb=+vn+V?O;++)UslG=$gO_@bHh69V5+i`Os(5k*kH-&OpAWg8'
        'Pi;;J;Hk}tETNqw#plLryl`*^FEtek+-T4m0ld}4J1IQ(T~20#oUEGNXBtl~p7QwGp=M#a9SJ<)b|moR8}=-I<fe&ZrVujRd5Q=>>+<C?ECJW{d9P(m^Qm)S'
        'JiKKtp5`KeC*mD}(o+jaBK)GuC#G2<#fK>LI^HzDBvm{FvEp-2$=TeGCr_YC@Tn810({Ez@bK(IguL~yX?~GfUW?pAcmV|PRu}J7@l<vRCO>kIX$79+<YtC('
        'z8_C{1`$5t8D#iIl}|15NZ^&VPc8EB_*wTY@0eBJ@}4VxROOeXTl^qa{K7pR4gGlXc(eqcIvy>;H>!MUp+^F*tbLGrk2!Hum-F&hOykLjS%ObR%mREWV&>t2'
        'X`2ZI@Ky>xb3{>UUu%XBx_D~yfX8?2QN8r@sZqU16hEr+OVTZV5G%gtCe<?ic<Q);2)|fWzF1zQ<W*y;8SQ|R;&abHhR~0v7WhT@S(i^G7UJO}Q~OQ;PibF-'
        'pLO|GS3T5RT|zt5T%E^H+-!udA5Sju3-F6_@q<|LGxNFz=CG2v_cbv2h3R>i0eN8`Ky?EAOr(wK$5T6({dDR~fPiXzTj3|Jl>2)8<KffeadfNP(9ktLyP4-h'
        '?+hQ-D-Q_$&HLy6&tYTbfsN_GGt1obnJZVS@6Ua{MSE`1r)BC58uZ!o*>2c3S|Pt-Z_tNWrY!q|+AFN6L+H?twy&!`PefmzPEXIL$A|mF%fsnu-4G0ZB3JtU'
        'S@v^$Z+FrSw78k!M6J5$t;$GUEh$v%zH_oc$~Tn;WtX2Q4r?*?o;b{Ipi{;TI0<e%nm+vabqAwR<}Jj{;RiWsDLaI<0<o9#;pzGJ<9W0WHoXWpS_XbP-5>Gk'
        '>(4vC6Urh$2?=Wmv33n9POL7LkWzL+DTBf?Azc^8S3<z-bZ&UBrGS)_ysWQu-QC^VSLB3HeWmN3@LCGd_I($6w`#2K>gr|_>$|175|ejQw<)J(D(kyhw%J$q'
        '-7wqQE&DElZEcvo>tI{!(syZVvs3Q7{j_fXozfkmb!FlzVkl$oyRx)ZXMHz+w)THPDNas|T{tW!F)3jcDdfQ1bwOpTl?6d5Sxk&yR++v_E1QkE@AAs_c-hK{'
        'fmOs%7SMNTW3xGXF)38jNQ!|~#E_k{>q^At(Yf#H!q(`FcLdoj3~2hUqHDG@NindB7|PE2F4$`g0{X6!Yo2P#Nudm&?`pGV1CSKsR}n)+PJOrWHHQI$CP4L?'
        'zT4+odySQoLIxXMx1lw6&LSqo$%$DQ)b?G`)jT>2ilKDI6cd+ObKm7o&DPv^$5ZnZz3(Qb_FyB)iGg**_*KM^TTNXTDK+l`b=`N=yyDz-Em3oTp2Vb-RisdT'
        'MpBGlMGR%keOC)LFKk9JDP+?Kih*^+_*KM^79b~vifN(iBAjM1eOIzHTUy`c8qJm_DaNlNhMc6yi6KpZCnhZ$ZFomP!ooF&zN-$}&$V=A^>2=9c~bnsz^N<E'
        'eDic8i%B7e8lITEFmmcjk==aS%!)}NCmUTEr?rkYnT4)dPz>donPSKw0Cq}AbDKv1W@_Q3K>#z+=fbsszKo5{Ub8E2qtXUv%&Tm0l46{kn6hx#1TiT^N=jO|'
        '=G>R4toiI=U%s+-Yc6tPU==Y=PRuF?Hb^PdfgK|z1;n~$TDpSHtj*%_EXaxRtB9dOn!eOn%?qe<Qpze)$djRhV*Dy%C<EwAZ`B^tcI9zu9@6^qEj7>4#Dt_Z'
        'gpl(<F)5UhRe7W)UgJ8P&ktV@k9RK*e~wcc1-}m|#pq&Asf1A7@{sr0SznCF#^+dH17q_Zzmz-_Yiy{qT!Gt%kikIl$(Q7-jZO>u5M6@c!G%<+cWKQ&`D}gk'
        '*~DC(TtIOt8tY7su^3l<4Pb9FWRzxdNx4+_{JOZmNJ%!8=tHXN2XS9Ygc40bas)H%elG1}2@s5rCd6olea1VKh=nv*K~p6VgS<B-C9HiZB{*N*qn7vhAfp}w'
        'QoS?7QKjr5;xlJo6`iW66YBt%x}j!Ly!_ut*MN<XW5^EcUaeTUvbWwqj#yHcOm$KZ>zB=?dcN4?T(z_A!v0dq<Wmf>)am;ymh@5zR~(`Z0_tY+KITxe^BHWN'
        'IS;Gh+^{LCZ(=)vz39_iv`|9bPQf`qn=r}Xhw2!Jv-=oKyqHD8N>*0mu^#xyn@a^#focg1%_f%|eYB`qhxS;hHSCkUbO|&#G^to^)KdK-guMwvk;Ctyp<?aP'
        's8Ym=R98_sw=bx06HyEJC)K7s{tj(z(2QZ!X{z?9da2)I2}4OPC)ANCxz-$%fynB2X73P+9RRX%*7;E#ZFUA*Bp|ZRsSIdV@mn9RCE_njoYN{=fX~4cW6=bH'
        '3w2qsUqyqxpjaC&?yBlKso)nw0dwg%RZ=-r0Gb9GIHa8M52_TqG3`BS4cnq5u)bQkCVkk&<|^kmva5nU+**ek#Bx;!SF!V8gBVDF#$M{;5T5bkjD{V#vJQ_f'
        'XU0)c&NlBM%s6m|T>}lHICJ?Le&00~)1pGH1(SordRB=iZQ7ekXT#p_(G+1QFw|6wjf)MB1C_may4J?Ow6FEa#)RXWg=$txjv5s8;#9FyM0AVxqIg>u2XV>U'
        'iy5QOs&*-`q0p!=!;C?)$)moQu!0EA)?#@p--w;D!0?N)wH{>u2am=W@iD61V=vBiS-lyQ$Bi7hxpZ*!xY4KT<vdhQEW@^{-B=uS@KI2JqQGWA!^tL8XXCId'
        'qNNUo=}-^F0S7P~%98Quslr73bANn1{AcA{j_;qZKbQI8?_EXjpCvL@oR6PQUytX@tY|RF+JTFsj0-y)@UI^E>%a2m^62j;-zIUpk6-Tpd3?G1@_f91-Soo$'
        '2Ki$TgY;#?f_y$azkT85{N*?lbUdF=Z+SL;8$SN?@V|GzKc4=5cRoHp+<!SdR;79S@OPp9D`)ro>G*UwKb)%647<<g)5pWdhsU=`quCEfuHEV5zmA_?9=;y$'
        'E-L(Tem=e~VWVS>ZjT{%0F3v(x$NEZ@%;6*A|3`WwC!F_FF4V>KmK`mdi&*|m+u}=&oA#@`2F+y=Ue{l(uCiAUBkNje0cd|6leWoxM)?ad%fl99{u@WfkM4~'
        '^g4IGeqyd3jc;gqeKxvP<@Kwne)8MsFXqlz4VKsHFD<I&aMAXArEs8CiqU;nuaB-Z2E#Y$zgt)}l?~6;e6JKK>6PMIWsJ6jxMIOr4L3~4BwMoa#apkX^;eGy'
        'qp()3u%nxd-sYeas<qd3DzUu+!&ED>6<F*)EwmSZn88WdSSCsq^A>vk=$KZ!|K#|GkXLnF()}_8t>Rnrp=UsFdU|EV6UnJ{8^4LLrq#$8j#8~ZCx*tnnq99H'
        '$riU_3<;w<<=F;W)C{!0Xo_8ULX$Q(nF41z5%UIZnNtA>w;ekvdbF#Or7+Put$34EBk}+Ju*m$2(Vh5n>Jx%qFPAUv@MzW#nYwjY8D|i)_IB&ZvOc}3xP`81'
        'tJNF*rlwbn03TorOLf`(8Wx(jHw0@0&1sXXOxJY^eKD<GuU@I4Lb>&z+__cP_!-fv`8E0g*fskAXTDJ7V!FZkPEK3h^3Yop?2Tqz`JqkTy9f{IR>Om^iM_n3'
        'QHK+z>utiS&(b-={%9pdY}sLaZ~N=B95*x*4r>kx+gC^NTR3!}I8ZAb)X1y)2(%%_3bm$VWoXE5^bm>O`p`;_+x7eHiIT?af<}-(6J~DufC0Fz8g;&<Q*LJ6'
        '&`*B4n>T6(ibJ`0U$VC}-mg7d5jR=A;kYa2-NK>8-ua^9#@bCzuX4HZ<E1ul)ztK2dyRug0Tg#)8O5+0v`3galBp1C`S-&OKYJVNZQiftZ_7rv?~<Man>g4D'
        '&^aq{zery%D=y$HUl!>&gSLe=oeA@FTkuIMO*cZ=U<Is`4-mrp<Yg`&;I`h)vSnS1ln62>-gmy_WEhoVI;r0%89EmJ^#uZ<D;*~3Sru+H>En$CY5b^LN$VyF'
        '(P4@n=2hcZDS+){*<qd@`{`DbUMDE*!8>N*6Yr)UCY^a*(InkTUAV#3jPIsX&C0{aX?&5oiegeXUXxye5Ir#+Sv1}B@#I??Z;K{=w5ze4o|%z>&)xK_3OAbc'
        '@mnj)@nsTkgnaxoJ!T<1Oa>lt-W!D6k0)XS5xmvKJ1IPH$G{+fce;45iYJCCCVn#TvqtFZT3|=5JiKF$vWb<?AN=%ON^Cm94gO*hz&l;Mm%>lRXK7ydo@e-p'
        'Io1}}kEf>LB79;VF2N^y789SD<6(*Y`0<XlIG=C~OnzaP-wE)&RP)-IMX34qjah(ivo4?LT@rj^A&Q9yrf-ALkEeW_2%pft1V4xs-*P9QsUM$p=|&Y#&Ov#6'
        '#|#>*06l2Z$Gce4c%oMY0o4<|N&-LLMO=PI+%!My(sc_@d1NNvbNRd*&1U$7ZA$QiSn&gU9o+WwsfBO>JmuB|@T6ap;1^v!F%@Fs*_$ZA_wxzkk-!tiBY~%k'
        'M}%K=`P8V$!zXS$WnDj?*s5XTXXfca=u+NkKD9H<!xv`bW|nrG;d+J~`uT)skiZk3K>|;C1`&SI<x|GP!vk{`T2eng>(Y%Xo?M)j;8TmU66#4(c*_lVTtA*V'
        'ydc6SPA^FC#m2-L?FU`$c(K-H&vZ*ao}B4Q@TquEfKT)-Cf;)w-klTR6ASMmd_w&aeCh-!4<DG@THXlYtrR{oZ4+!ip7Q%5e8TTb@Cm;!fhYXFh<3bK>vH$g'
        'tBg)d`P598D}Z}$FsFWe)}<R&Jf(alzo;G)n#Pl-+gW^XxXT!>^z$k8@bKKJBBXwNR;3fiPDSuhtoYo`V&=OG%*|pEx>3cG=L{tH#j5gySn(Y@))(Lt@eUL3'
        'xf{B?Rg7uA)H#V6x>3bbrZ2)5TcMg!Pg2E?Umu=J>bjVpb@|kuoB*EMlatU6wI|2p2kz3f@5fWdBf`(Re8PAn@PzS*XooN!5q{C-Q=W~7kK7$g-YnNA<_Z<>'
        'jfNS#RmD>iIVL}IW0EMrCtMGcU$`M*W-amr_IqYt055e|B5-#VdE51Yy{jmJr}m=-_*Ciz0emEu*Ngxjr0|ycdMLPlJmHl^@KzV^r0`Dl<<=Rz)XS~GbF+dN'
        '0lZbklPjk@e&7yRko)=6o{a#W+Ox?L+DTG;Zm`LVWoPhG^SHnbWvvmwTV1@9!gF7+WM-|&swsD-@s!(P^0njS!gM<lc*5;S;K|qCS^UV&-Nwx8W4Mzn5q{R?'
        '%cVU6uI=;QXPD+w$K!Z-%blX<BEToCM}(hs`P89q0X%i6TS7b3p>7F&(dAQ<Xda$>deG*6Jb5x#f=`{y72s2@hlgh$uH>!WP4kP?;$Y++P7KhGr*c+^@QJ8|'
        '$&cJKPJuUYaWkqo-;byIt_Yv#yE1&E%BR+0B=E}Gr`BP3{H*&1^E6-V4d!XQ*c;3<+7Ww$d4^wf`C@M{$HF}~4*huY+_(gvIyWxDH>!MUsYe2@tbLGr1vqgt'
        'it|!GOykLrS%Oc6%mREWWai<4X`2ZI@Ky>xGgp_|*_z>lE}q&x;PD+hXej-BDrgYEQ$d3Oo(vi!_(hj5=Q!C1XiYz!IBp<<2UR@Pwi0}?d`QWw281)(0Vl=h'
        'o<HR!(@N~~ry~5U%cl-6^YD?WeJ6mYv@gQXx_qmv9%>y!LOawt29KZESpuB^pX$33{H)8T`mO+;dhtL)JJgE@68xger;<PL@R|84By&{H+*cu){K9qoz8_CI'
        '{vm(juDY+sKOR0k9!J;J4b`pjIm|pC8Yz5OuRI|1H}9YIY(wg^Wj=?E>49sjJ)eh6FH|qrP-goR*|U^B-3-$!_mQpnMl0kuZqddpvn|{YYOnBv#%OMv`ZdR('
        'iRkOo>FN3O_;7!Cc{n|-8-n@wFz5aA%;$I`L+GYMuxh*>I;JX-f1dlwtm{rfl`9REEAR7-<~Yo5pi{;TI0>#k(+%28{z37I)F8jLJ~gK+h${tRFXzM4^Y6#='
        'XdP^N6>hW``E<HJ;?vikcYY_7#(@$N)(~Rt8d98CT`VD`?1U12g=IpzZlte-fZ6F>9bZcUDJgkbU+KCOytS{$38DH**9GLY6r%0>ZVGSJSl^x4%_i1&{c|NI'
        '@1(A2PRmr*cV%s}uk5?JwzXUK-7wqQFn#yTHrJ)=HrTphc1m}u);%V!B8IZEzAIc?b=G$iYHP<7l;Y&X*oEU|5|a{EkwT7`U6*RMT3L{jLNrX@9hlAIvYZsR'
        'k{H7O^R6EB%bLIM^37(I^<Bc*9{O83F|djl(g3<HpKNvjUQ7zrG?HRq6){xP^j+=P9MAM!!PpvT@{Uxyg&|<ym3qx~CMgD15kuKo-$jAVbATi!C9EQa3Y!GQ'
        'IJw#^3~2i<gliwry6%N*4$q316elNUVc^tvSy}T4ASi~?8B<JLX3c%qTs2#B-)&dT6X(7=shYP-l9-gRiWG9gr0XiF=Dm!r8=sojO}j2;YF^RqyW^<2W%{l<'
        'YF^TcVp9AnQo<@y$cB*<<K$}N*I1t;rG!<akTY5%CkECL<5v;m)@d7Ze%^IUO|uE~-8a%~0+M3<Dq_e9nw%KQ1ejvdvRH$6I3p~aI``er(0<aS>#l(2fs-f2'
        'FAM^^lGitf8d*#VIiul;$;(vMmw3B*LSx0GkPCEOd91Y#8<~Z!Sx^k+nwetk(ly#5CkECL<5v+wE(P<%EOcmniCkOf&P*u_S7`e3ayAb%UD-L6wl--ou!<PD'
        't<6{#Mj9X{rASFhOBXeqm=toksVi+<yEPX%F|djl(we(cYUv!+NJ|$_jF=P<>zZltas#h6OV<JVvTn7n(a4FRqQJf+U(M_1a#G4FQYZtE6ysMBLm5C{qOSH{'
        '<K)D^I%51PV#t-vt~^rBaX??br*=#GPF|+N`TX$p@Oby~@aH%=Q*iqN8H$VezvQY@c6pzj^~IQMe2#TiF`M`JjpU(NV?&)Z3fw+~3<io%z9e65L0i}dlmx+p'
        '3#kmNY|TFTY<=|E#9W;zL2)S>>r9TZ7*~A_U~lrJ4&LOFa;a{Nb^)3A5al@+ZLSL%_oYNA(G)~SFhg^4X&*~~V0<(oMl-Yl?@%O`(qIium5>V()*YgckTaxE'
        '9b3(N=TR@w284QNhPp0${1O(?zA8FZk*AA$xYP|blj7z7>MA(nyh#OOzG$ebLfLz;sU!<vyiHYBL9Cy%sBecw4PZ+}&HIbeE>%E%Vo|FWELe}6v6?Q#Y)crK'
        '#iiN7IBZ29s;MouMKFW57-}?N9fPqEg3HO}IBKS3LITux#t+rPoU{9Eu^wn{mu9R+YadWI1>3N=V6ai3HX5uSwv$D@IxJCDeKZ<0l~mB&u)ML_si%5H2zzS>'
        '5{JJ^d+!DvZ5WF=?1UkC6R{m^3UwRe@6xah>kd<fEm7U3ZT%k07Yb@K8MNOrQX7<k#OilukFDde7N~J&U9}sEI)z~yRtiVs&+%Iau0`T6OPo_GYTR20<<*tA'
        '7)RQ%*xAt8prt~nUIZ)qR5Gf%fVp&<>c+q1_W@1Op`-B#t|q1tJ2&biq0(|Hu{66cR9x-%LTywiC|LWd8Z_rr_i(I)fdtsuim7ra5>C;ZJzR>2eWKXvEePlL'
        'X3jxTUN&P-oAKNZdj(oWapv+h{Jv{rqE=AF7EBHfYgyfMYSZ3S8XLB)M>~X}z)({ywyd=w#c0tphQ^i;1=|6w+MuoZOKC&va6wVAU%;HhL`RFh$y=0YgL7fj'
        'P61sFb{m6WlUv;v%EO^~@V(et3$p8jM?;MG7?th;YPWzzHFL$m!O~s^DIA9~Hgc&4nplP{Rd?TrDn-Q@<3rV%JPtEv&`xpG4be^qgL9~VX(PHXbc^xw^V`9j'
        'LD+MDd_4ST<z$rapKt54t;dL*{JUbd|9PUbpO2qTUytX@bZ9WU+JTLuq!BwDh^`(5Gk#Rc<;mX<zD?eCAHUrH^Z0W2<@tF3x=D!t4Km;!1_{`P<@kJfe*419'
        '`O9%A=XgG!-ZF*!Hhlc&;eYRbe?0yB?tFZHxc_o^tV;9t;qOBISI+MF)A8wWemGSb8Frt~r;mq^507t?#mgx6&6Vy>AOCgy^z!iacz4m@m-F-Sb-@q(Yn*_('
        '!pPJNM&8}?@%;6*CVm)E?_N$XIK#X@{&{%1{^jH8`Q_aYzkh!J{Ij{;*R`v=&xe;kMuFBphKp6zde>X3@zJ0E6-L*4N3YZE>nG;w5%}vbj<eLiel^ukejEM8'
        '+?lk&vReJ6MYS9*K7Owh4zx-!x^wLH(Y3~4m~!B|g;i78@Ep?jN|BOYDXvw<XiJDI7L3(!!<168B^zIU_F7th^{6lkYt;%nx_IJkqB)^jdtIjz+ba-_Rs|OO'
        'PYdnEALgJEHkOH!#k_@{KRTk-?ms#HA>>sZmvp~OL96)IeCQbvoSt48@kDZJ-NtVstZ6kehND#L&xxTiuV&XPMY6@M7(+sgAG!>*s2ON~(G<JzgeGlnG6l|b'
        'BIXU+GN%F%Zaa2T^k`QlOJSmSTJa_cNv~JP8<4I0@P|dw;B~Pg$oJJBJSXcgAI|7x?d{f+)lKx~*cQ6xqgHQNo0>N<B6ol-tifgXYglOB+}OI@(Q-Tx*#045'
        'qK4y}G+&?PxFOf8*Wg_%Y1efMeQ~><gPV>A7l-nk#v3N+y3NUmbF1!cFrswxYxE1S>-Gyq$;@r9k>|A4tscF_(B5Frl^@#Vy_*k^RxJLHi7mn=Han+=C(d+7'
        'Z<ktj4TiPE`|}$gE3ow{5q;}8u}b`xw^hYt*I6yv!U+?_=tSXEj^2(R6f@-<7)zX*g9JlEcB3bT^wtcw)vNVZ*j72X0dA}IlW*ztpjkI!l%G!LjhaF6Kh_L5'
        'Wwp07w5~nL5jR=Ak*{msu!X~*z0*v+ea(q!Ccw2C%fz1rMg?-Y@pHB|Z`C&R;$DptSpgJxt{KI!8?;B5I-9Bx8~x}5`Wg<#{=yBacd}tE=UO(pd6)FO)x>dT'
        'fX+FC`x!fSx!q+8)>*>RzXl6FEnQ4+Y`S2!;FeaJ4}@^jn}{yl_@u!K?7U1AwS*tG;ZU~vwwo>M_Em`?c;XH6OO}gKDW=mSj?(dC;a^|L5V}-klAcxJMw321'
        'J1>nNbt`GzBq2IX(ZjrI94n);oh&=d(_=r~YSICM5Z*BhpLkbVG3m^U*(T{u>dF_cW_&lDYE~XTPUDNzWhj%n@tX7!gy@Os$fD_{k0<uhcw02_qy3EK^vsM5'
        'eD0=aRk+clk0;E_@nsTkgnaxoJ!T<1Oa>lt-W!D6k0)XS5xmvKJ1IPH$G{+fce;45iYJCCCVn#TvqtD5XkbUJJiKF$vWb=HAN=%ON^Cm94gO*hz&l;Mm%>lR'
        'XK7ydo@e-pIo1}}kEf>LB79;VF2N^y789SD<6(*Y`0>`aIG=C~OnzaP-wE)&RP)-IMX34qjah(ivo4?LT@rj^A&Q9yrf-ALkEeW_2%pft1V4xs-*P9QsUM$p'
        '=|&Y#&Ov#6#|#>R1U{(Z$NN~~{G!VzIu;Y}xqinw0Y0G~-i=<<d_p}E_(%*Y0(20f2lh&`?dMZV$pU!7FG%1izaYXdx_n|X!Njw-A%gGc6UHNfrv?=PJUOUH'
        '@QW^=8dP}r#EnRpg9>-EgNdJ+=?0-&f~Wb^-YO4Yn2noR+Hr>K8FJ|76P`f=Pk06iJmncg_(hjb84nK+%z0c%{rLHL99RLmQN<InrU)KX@#NyEMAIf!{P_H='
        'wBe7>;!5-7ye8;+O;GllmK!X)emr$_M1)VA9g*OR#Zxod54zg%Vy)|#Za<WMJQXa<@Ut$TnyU!#iN4Fkd+xT1a{_!q{UUrq{StiYd@m0ln46Z~2;i+0J~C~S'
        '8B;~>xFW(Q#uW)ZF|J79iE%|lJ6^1Hxu+$nq*zP&)WE_Oz&#b3Q$IfI(v2#fQa+PkR1bko<H>gySbT4|OKh(6^C|W4@Z4n#Nd5S%N+%8#i{PVJ@wrC<m~W<7'
        '?m~bFKkM>|g#ZaWu@E4looIFWMVBAMjMK3vD*}8XU}NGv^CSsx4Q~b?RPmH;itvjrUu*@{2kz3o@5hr1v=aQR%cmA-1@P1Yt%P=>)GNxKeOf}odMMkMz!MWK'
        '0lHDe)AK|LJ~5LMuzX_eokfq_y?Wjp+9&4v7qed_X7MHP)HIRFpPogRdDD*)d}2^x@(VX!%Pi{*>~|Es0AA{tP~h&T^A4&^<H;o$0Y2e)M2a7k`9+scr5)kn'
        'E%W7K5Wo|DSp;u&@lFcwR9}sr!Ardw9XvOuj1j<FRXn*e%i{;`kOjG)Pwfc_;Hf>KETNqw#pi~bym`tDUTTgWxWTM70(h&7cT#xn>$%LFM_Dyt(=?uPJ50WI'
        'q+FP8M*>f{9SJ;{G=asB+{}N>tWbtK%@W~fUA|n>Ea2Kc?_Hj0K6Sj0hqugC{apI-<IJkk{Gwd^AXa?t@i?3N@#N7~2|jhSRe(>~J`c}6J;+-?n&ua&^{L1`'
        'eHWk~Po>-t;S<9mlONefb9tVVn-IqNemvE8MfgPDmEjvzKD7`afmhZ(wGhDLXWiGwr}<*9kIxl9s`5+HEq)Lye&L>6hJHMGa#?~;om>{-8&y8F7$AXH);>tR'
        'Af31w%XvvXrtxG<E5WB?S^+*4)AI1Zw9Nzpcq@gUIbSKY_c6l<T|BkG%;P)us9yT{)Tmx0iXT<^CFvGFh!x*6chn{DWL^&eezLm7kIMX_%NNUamDrhinWMUA'
        'pL`eKQzzdgiVwQQFS^<fQUPt^p8gG?A5ZNdi14#6pGtSd!$+p}od7<o(uwzxMDS6p_=%ey)Ai%Yh{yNysfb4aPewcv#Sc<rV$zLBl5#|nlp~U)J5kR}&me*)'
        'JOh(om|mGV(=FUFvEol$6!`V{$HS+`<LIuyp}I9b`<drMBZUv^m1j*^zw+l6J%=Au23XNHY=<5^vyMHVxpG@Ry9S+Drmk-BvuD=P&9qTewollY|FlfI>gj`9'
        '8($n#mis~N6@HKoL5S%!^fM8CeL6iopB^9X4=)d=r|pGc?_tZY`8mFaVBPMs+8(U#@2jr&7*0H^YxrhmJ0S&>hRT(W@%0wtFxL@>d1WJw8|b(#vbdc!uUKX&'
        '8_q(pi2FgYvbmA?57r9AUe1T7=iiU#(K^`lD%@x>^67Mc#HX)6@BB_E4+145tRckOHKaJPx>!O=*$Jhy3d@8f-Z5N42$-GJD@c?Skdl&@^_8w0*<1UHoDiz7'
        'blv`5OCj36@0#{jjrCnf-fUuhcW+l>@=ofG?6gc}efI@7`^vt1gIl|0-}Sz&4bykYZ*yI`uHvm5W~X$aZQWzyDq<)r>$^X<RcC$I(6)9=K`Bm7j9oZhCNU{t'
        '6)EJ1*>ziLtCa;oDOpU6UsjpED^8n@nJFeL4P>pH7+6INWdVJ+a5kH>7n4FYjieY@MGV<FyY9Gb9-aH{qHGPDc&B&W!hojlZoy_dlN1B1h@tGP?`pKxAfWH|'
        'zUH_|PKuxbz&Zv%it($6p(3Zg3lQ65S~(LC>@^ER=f0cg+JlX*3+S2`Xo{E=CnsiMP}_HFS@Y;DD2CD*Q%qcC3|JbU^<8__Jk<1EPSw0Ilf<NiRiuzxGhKH|'
        'HSd~qUH#O&LfdsiQ}fz+-(^S5Ez@`BQS;(i6q7=QXOd!I9Wj0tF{A~^iJ{^q=(?e&SxnzuG0g*-5t9;DkwQ*tyqp+VM~q)Z3^}Qh6GNUhkdu<7&NTS6Y<T8L'
        '2@6*O`Ys1(S6Npc{ALfplj0Y~O<jrEn|)>$lR^&8JTZBh%KDN@H_rjAm=w}8cjai-ItgSJ4gi8;r~!Z}h76miw&5k=UD!AK(w(->oS0G;&d>X@S2p|1t{j$1'
        'n~t;?SVfGJ6H^urnjj{nNJ&Wx*Ma+zwzV%dbmeYqx8@=z238T{<ixCUh=P<7R*^z3(14s6SVatZhJvTGrStQ?3{TB*lb{$XZt6=Y)$GxnpcuPTO3~ErYP_5n'
        'IfKp%+omsjO>^6PFU!o~e17<Pc)WXg_;Z|UCis1h(U;=EdQ++xA@8%Zz8I5@&#}&tWb;0{m^>6~Y^YP<fZK<V!9elJm*lH$E(`k*U4r1jg;a*}tl1}@t&cvN'
        'n5%tjXZ8kCcF}qpa`e?UAi&;a$SBU_l5(kTkaYo}_z(p;{CciS8uz6{DA5$_OawEuCztlI1PI1Q6Jj(&Bk+FjJSr?YYf}pUfA;QmxosoQ8}O~T^f{$M<BZ&j'
        'Yf2@{%tZS-Qi`&@<DHs&e_PH>LeLb35E>LnJo{nCd}24jMj!q^fQQ~i+|b0AAL_CWZ5x`Z|9R8+&tliqc@>*2i)?po>8|5HiU*m0@9U;l;>2Sqx;A!Z8~;Mq'
        '^grDiyF0}5(AHI3#8=<DI8tWUMIAzxcWsk3UGEE{pBv3%kH^2zRw3_w16gRVpL^~36~rdvk=FgQk;ikJby=0yW!3wKc^A)b(=>G(@+uEmR`yRumF=92-7d}R'
        '>*s@r&1TP?(ECEMI5Nt%%0ldztcXX{`xV)uxbCtxZ}R;4m2|yLuB>Cfm2pIbc(8TvE8OC!iLWo7ro4?OKORx<<;PJI$4V0$uH*66z59Vf^P-AR82);~-j#~B'
        'j)OQ(wmJ@*qH22=ex6@M)x-f6`yg+s-Ywgrz7FO06I>Ks(G<NCoIk&em(E2QyRD8^#FHOKaM$a${Q9}G{(Q!^e}bQ<S{(hM&5FF}-3uwJ>#%zgdmCgN{B8Z$'
        '9PU45{EuDzQm@7?FZ0-8-&d2O?)?r+(ZybEns~0d*mm3dX6){|>EhU^x;V(=r0M+vSnPnhj&tdG%)|rEdSAm9Pe&7%j6BPlIuCVm^b!_(uD|wG{b3bfLY3#='
        '`=-iz?^=vgJf4ual7%?ZyZ+$}ER6BxKQCON?qZuo(|d_Ud7ZtqN)4^G?RBVLSig%nq~gHnitPEH#eZKMd6@Zi+2wK0w^f`2ZSNZg^X5A1^;vJ0#-SK?pKxzx'
        '#MQLPn=US;S?{}d|I4Y5GwgY!)m=P+U2m2S?ifR@#)%PLS~9!q*jiKOaVq9joZxx?ELCx_iSs7Qo)4<+|F`&>yDTo6aURE(_nxo|yZ^90_GJuC{y5p<?i7!<'
        'iCbJ1myM#o-jreYfOgln=6Ri}vN#T77c{-iE$%g4b@)uh?IfPuoync=t^BbBiF;Qa$3+`goc>IV19fMMuKN3T{=5r!O&;5f|Fu0({e0Yfy8U+IZ`kwaAO9T6'
        'm$$!#A9rt`sA?y4nSVYo`L~<9$FH01b4uC?T~}?n_rdt9(6v8M6ZWZWp5;IASERf8@a5y*H=l35JZ(OHzt<A~Z|7S+Z+E_AYWFaHzkT}SAAH_^+3Y^gX1jg-'
        '<J%Daw#&cW{^RDCPmlk5v)w%1fBbU$sdqGg{NX<b_2=_kJ>6{{ZnyW3&q?vGgZh2@_~G`${ii=7<nzAv*Mz)!{O~`UyU+JuH#g56_+|UF`JT;VxQHc86W9GN'
        'E3%y`{OW15{rdftlwoJTxcdC~Ip)rfo8N99e*BN09-ls2mi^hEFKyNRenso%_uJ3E?$urIcQ0Y}u7dsXb;^5x{ojRk|Gvfd?DnH%KTs%t{D=GB#QpuBHhuZq'
        '-rsoXtvx#z+xq|LRj+dQOX~mIQ50dWquBe=sqge-kA>ZjRsYw6ovq7u-_G&hj-qMiJBlB>Y{a<?^$8Db)QQ{u+MKjUw*Tu_-;cKZfw~a~o6mNzdta{qM<_ke'
        'wfT>)sjH8F0d+Rl3wZVVnTO*KfA@QK5)YOGM^?8>nE88e4?2GR9J4-D?MWA|)bp~b<~sa5`)SICP|Vk_BkGB!m~GmWizsW39b_XG%Gu^~Gor`J*~ayWD%q|$'
        'VGX(e3-qH0XgAvcoqlLDPT>PRnYTv`g)woWZWlO~$Gm`0op<dt<BImfku}wU*_kIlB~>%utVlnAcHgM;CQ)a?SsAnF=lS`*&QYUpzUZ2VNii><Z?`xUM@AIH'
        'AuQq2R$HuNgtp7uvgRl<n?+ug`SCSX(`vx^X7!0qRMnk(5nB`|y(T`Qy35uv2SR?zIWVTa?tPKX8RmnwS?Vo<`7WYOt!9euO;7pMi`Jnz*YcoR#J#UWyUv(0'
        'eZHHPX(RbEim^qNoaGX3H_y1`%y5f-zRUliJ8;&UF}FqMTp~vFP`=Q&56pL^<3#gy@3O;Bi4L{?@kr~C{NS7XtnV#{VyUCLJ*PJ~Wv8uT(kHiep~GOty*&9`'
        '%Fk)TKXu`qe8|qXA0Mb?Lv!F3aa&J%7sGt-SDPAr=DSDqcG0Kp&ivhhdAro%GGBo{$NNaCFyoEE5r>g4a6E=X@2H!hTq@mbzw~oF-@W8ht+(Am?<O_#Eno-U'
        'ml?vuWKpbSu6HNA3iJ9)8x!6VwS?<32Zm>{gf;0zk)f*2`j%EZeLPL*=)6e2$>q)E1*N^Wwf~gp=tKDNjC2S7T2;SxJT2%0M|pSJg(gMuaNt9{&tEjKcNB-e'
        'w{Gu?rQ^YWe^-2>ug5>wdOK_5*_^HK-$O~={N4hPx^J39t%pOcS1)%>G3uL6^Ml78UT(df-g-V~>mgK$nlDBkd^7HMW=6I?^2c%xwqB(A@q)2EQ%-Ju=(LV&'
        'zCPT1m+EW%5B5ztXX{;+>RVz*E@X8!x%K@^5~-WdyE&WRyI=GA*4vSlLD^1jy`8o3Y|hsAKU(to=DUN<XNlJM!>!kCqUOWF!lQn9HK^L@%@5QDNt(~+ZN5m='
        'd>Fe2RtcIf=54;5wfTW<YGm^V3%@)|^edoYbk#bp`C{ZQ+l=}pj!+)XQpw`T*y68l5;R}T+kBa-`GfUY^K##p;|6{+a<A=*>CF$t@FeXI<nR>j56rBQ&9@`>'
        '!>*p*{QiCX<n0eE3?tj`MjwBXp#3t{>CIob2=(&$t=k0c=k2`h56rF<?GIdt8rggpxweIBdh<hTTaxw%dOt<`RkFj+#|F@5dh_kPt!J|~KbS$swO@=Z8mbh{'
        'SF<+1f5$C(``x_l4@|6)&6i`>opC>f^g{as-IJpID%s&zqp!y1)7u}q9Gjr|fw`5U`JuU$r2TH*_6G{`k<E|3lwXz8+aDM_DViTzm=iQVxG<+^zni!Hp@n%|'
        '^Uc^@JujxWKXAifWb-ei#VXM+U><IN=>Fum=DU$6w;k0xMK*S2XshY%53CF+njcshQZzrbG9+ogo45U;!85M;Fft2u&GhEmd0WqBZGP|)VT$&LE)k~ao+efE'
        '`PhP|nBM%*E%YSq58Ojf(SEW$@rB;6=Ixy_+1V{dPTi`T-u%$iP162QJ(!^Vfw?uZ`Eu;#-=av+{=ntmB<&A$e~R{p-iJ7@`D*0Nl`>1ve4eWLdgRy)`Sj+8'
        '*8L>y53Kts+8<c=Q#3!Y?kDM;GTGT3dsnyjl}WE{e<<mWeS)#?UTd4_&A0Qmp3U0)Q0I?qznk^VDu<gNe2?|0_RDPSWsIVm-u_VcjB9>uR1D4Z=G$3YA9(X)'
        'lIH7Vhd=g~<;Zu?kGy4>r1fmp<_GU~r)a;+XKlYqcKF5UT0cSi1NF|x=F5>cjK^KXc%k`f*5-$<J|=0uo45UBmypV8?A6C|dh_kPt!J|~KX~;qMf*cTCq?%('
        'shY3H-m@83=a<dMj6Uw2#V<6U&)WP@DLb<L!<Byb^5CyiwBOXJ+V940itVVFTaEs_N134cRJV((vG-NR-LS02zdbP|Xn*LIT!P~t`V4e}=Ieov!{iB?52>2Z'
        'M}AH#6w{j@SeBDCpU>NTk*fJ()=!ze(0r;-nN{W3kLPCzn$Kr#e(>Vaxb~~DJ633?w?A~*IzjV8m#y0rz0;&>e{8imu9$tH`BbHTHMW+`vjolO^EO|kYJTh|'
        'oko6rL_6zuUmR|JXxSOr{@jIfH*(oY(fq)&lcM>-&!3KJzaIM~N+Z8uBO9BtlC<B>+kU$59|>c}{<ybvA8vo>9YW)p&qrQ4ZMy``SF<)h_`b~)?RWFG-zMw*'
        'v2PH{+v&{@zWFXi`$KQOOVIw%)Ed|P==V>JyF7Kc{VvtjuX^nJkE$@e`JoR-Cux6R*B#k@J@#!3)wqRu>__*Da(eSab2mx*19LY```N7R4_#+S(frK4KXjd8'
        'T>I_3A5uKrezFfK9&SF_hZJAvon#+Ue4+hr-u9DyNU`q5zBM#VZ+`Htp()xQdTVHs_On^rAG(y0qWPJ7KcxDUUo-ZrYsY=M`*8DvC3A}Qhf3xI?GKgA<C+g6'
        '$7T}}G@qwx{%~4McIW1W_QSl*4_zJ~*M2d&Xy~T5KU6d%Xnv?@NYMOX(U7A3Zr=9OEu7`pZ?ws#H$QMYJxTLn*5-%KZHo4jedS40&RP(@&^sa3J4u?c?@z3%'
        '>CF#ae^1hWJ8%0#-x)Hl`FdpU7YUjl_^8eF#s@xckfQZ^-h&^yFVrMxzn!=JyqLB5q5It_dS@U9jcmUe`xR_Og66A4UkiJ<`JrMeN&DTr?YGUmhac)hE5qS0'
        '`f28DJyfX<z8$$HkF0gtv5WG^_PdeW;mC;Fja~G6?H~B5sIQw}@9#cs_I@pDx4Y-~bM=DnPT=s<>5eBP`aAwS-`Gg?=X|7xh4n)@a;#4I^VsJ-=Fi0u$DCi#'
        'ygQ~p!^nOMGn|(x>+mVhQJ!es$QQQ1q&ns>a<0wsdW$pJqr)lppaa#{-Q&a4<EQ(Nx1aAHA5L3>l?#{_{=CdT*JrYYzSSH#YAMQJdeHj@^WEUt9kX&biC$ZG'
        '#B1xsjibx3d;xQ^UceeLwj6EFaLhD`)~w=<O6BZKo;TDds>42SZy%n1*=%3)qv;QiA2(6I|L;wCHP26Y_nxFW#gpXuDW0WB_FD3RXX&mIebG_%x+j_Rd(gcn'
        '3E9;=Kiu4ZmXPXM+SkpMNk7SZ>|9CrBtvs$($D|)pJm|OPy3zTV|#4cFVY@8#HRiDYVT><t5iRd+PtpIru|^#(QD<jAC5eBT2A|Y$74^-v|o8V`n62@Eyn(d'
        'xti%04f`{uKFQMzjk0M!pm=PbP5T|fV<%?9XDQM>P5#RLvPt$V)k&UZaL1hVb9u*(vMS-Tw8@^PeBFzg_7i$X59Vn<rFVQGo2Pr4aFVAP8UfROLhk6{Tqb*#'
        'p;MFcX~IdKW^i&&`hm8icjsw8q;_oCH11u~#VZS%X+Mm0^f*iTG~pyqGc?Yo{oL2l6>XF3S*nvf%TN)J@M(&4ujZBI*|eW^I(|c&^y^MXUj*oqJxh`9X<k`4'
        'P5a5Aqj!LWPczhKBcG;z-DsZnV>L&Q=4roKb94-x_RBIyU;J;9Jxg_xXBoWwKj{Zyj=nNK>33U>z6v<$=T(lrK0ED~N{&7=(|)kz=nFJ;vS%qz@+{R!o@MaF'
        'q<fko-K!~IS<g=U0g0pQ*)rL)R3~|s!Fo2`(-i4mP4l{?dEA}Z>Xk`j+BdQvf17#Iw}T(O&WwAO@|An$q_3+!dSz~tJ<DJLIPPiM*LB&nui8Dj{>zg+%i#5l'
        'N#9&M*E<acpQb#?(+n-mBcCRJ?M0w*-yQnOxjF4y8jr1-M?T9dv)QyS-8*{Cob=UuGu_k}ewuKSr%88HqwZe0X@+Fa(xrNq=CyIANcJp)L37e~LLEPvyL3+z'
        'PVzK^qj}Qz<;-)FcJNt-ZqjGTo+Tukn$2skXpVd}uf5|u?JISTE@%=y%}_xz?HhcKtpTQeVal<KbHZmCT+b3dO?i^18QKKebk8y{%!)~0deUD4!qq(APIB}X'
        'F!CE*+E<>LY2PMt^r`u8-}-U8-QIt_{dDvB{<r<F{-}!UrmU(qFN?CtvfUTjUbjVFb`i6(t@~f+legD(Q8#7i@+`0V-$)XQ>)2q(LRU6r*Oa|mLV38Z>Y@o%'
        '8H%duc3*Lx#Y2e)QkQL3x4nD3@#&g6%Zse7>n<yL|15;-tPO2^wyf=%w(I>0X;H;CBgW?|iaKxm2U=fuT^+hQ>tfS&$aY6l(O!ol{>v_J>auBiTUuGfr;JCL'
        '#aEd1zU?J6@wJD#tV7#|rs}<qti3ME*e`WnRasdU+3tGZUB`bE4>AAV(M_)&Eb8m<{MusAH1+fU+w1EPPeNN)Z4qC4?@Ch9UFT&M+BzO+(PX{%%@oabk;m>X'
        ';*nM%?|ofRXs@69?D-YMCgYLzPGCIL=ffzvBDS5ym(o8^Wm&gX*A`_P^8R-m#dA?*JLh6|tmXCf^HDqx!RKD+s{U!JiXy}@ku_QTL+^%pkzdzURzDAmCcent'
        's41)GQy34kDT<<r&s+6}O?-**Oy#j>i+D`E9*Dyx4wj~i11=tMT^u_vs_HtccAs+hzctr+{nu3M&Gw?W?y9ED>evf;Q}u3d#{U+F+RkaL_9jj5bo4)ZdL56j'
        '>YAc$VjpE)+wZy1?L1}gzh&3)43%9RTWwb4Meh#9bGPoE$6nzQCqP^OHHrIA8UJHfztpX<&&xbi-S_3BsC&P+5xXG7qpa$@&O({@ehs3#Zo0P0sxD;D6Q}n>'
        'Qn3T#(8%MkXxezdS??>us`@%k!h=iS;1c#c<a%r0-mr?Vpvv>_T@z17)1T$>d}N`CFQ)7IM>DW6mf3X{s-lXoyQ$(y*?qpEjFaPqWol@xjjLPr!unmrnGwfD'
        'S7gusEdKlAxHe<IlwF>OtgVXpI(uIcmN(Z~ug`kRX&i}R_X(?ht9d-P@#Hu0Og=Ak$DjK+S6(>xgPX=st8r$8m)6bhI=0r7dDg|(SQNc`2hZmzE;n)FWU=9_'
        'ZI4{T;`4Q3_utjWzKX%gAIdls>&UUw%eaBG{X;E^ox|yGMR7jFMYxGeW|^1$y|%lqyWKO@U;EoQyF*#VF;msOyEo61G~{KI*G&<Zj?f#!aVExry0b^`?F@O`'
        ';p#5_+dBU5U$+o;il2|0Pq*Jr{Do)!?9cw3_|FIC_I7jk_;s^=&Oken>ME{hdmlu;3ZdDjy55)S`#<{+{1w=)K79H3_s!><FHf6~-)}v||J(Ua#oL{)^w~X('
        '-*2D(_y?c2UpBkXv)OJR|M>9v-*)-8+kf2r^6Bw^Z?>DK`;T94KlP60k3W3>pFjT9!6!cWq*r&3zy1Dc^Lcag%j5RuY4d4w_j&X2=JVzsdw=it)2ExKyUoMx'
        '_Wtqd=I+<c-T(XER{Q5)*xv1W{%1e@5n_A)=Fk81oL_hU%b#!F`hNa?`~A!F!90HWpLkUFUpL=x?&eJw14<P`R$SKG?$6h;*?zwN<^JwAzLZb*zkI%b`1@|3'
        'U;W=^`*`#C+x_R~7N5KF>E`w!zR;b|`}fYp)rb4|TEE@=zTNzOyM2SNW%6f#_Gf>-)IWz6d~KLN`?Eh!E9C!Ebl%*4`N#dI`{$bMYkYkB;fL=k@83H4&%gWe'
        'dx!pA+3h5R_q+f7-QM5#*kg}9_Sj>OJ@(jRk3CNKc=zGoe){npU^oB%ai*KQ$1e|`pMFd%dk=qnino^V)6$QS5JJ|l9tJBvAyykg$mPwrKK$*cGfRtv5IZ{|'
        'gb+dqkroLdgiN_g;JN{EC5jM2h_pxuAw+FY2qA<JX^{{@h`Wu15JCu%76~DQxVK1*C_)G!(jp;*5cR(lW7H8s2$2>EA%v**<q>kJW8OF<gh-2ae?kbc9(tw3'
        'c_)MrY0>^d2qA<JLWtU!NQ-)p5MsYO-~REPsDuzg2$2>EA%v_sKT5%b5JHHw=#B{?gjib$A%qYjEfPWqkwXa~gb*Sv5<&<egb-Jm2qDrUA%u|A*Ji%=h7dvs'
        'A<`ltgt*>L2qA<JA}ta^h>R)W5<<*(Ld-a6kq|<NijELsjUsxLNQ;CJLI@#5t|5ArNQ;CJdj}zeSVg^3Laaa1A|b@?Pn=~!h}DJ=A}w042qDCJ=#>)Zoe)A6'
        'D()>3qRJu*I~UFuA%xf+^bc9Y*pL<pvCa@e2qE?qLd-a6kq|;uSu-4=>XAqvgqQ_HT6FFRvCa@_kr1Pf5VL?ti_#(?gb=$eaRvz?WThf45<-Z2n-D^XRh<xN'
        'kr2Cy{vm`ALI@$!A|XUtbS{h*V$>0077$}&m1)t;B7~47tcStMPl(lq5F#x)cZ3jPpK{NXm>0&OSxLwmL|P<-5OtTTj}T(M6Jo|mi-cHb^ba9~SVip@gqW4m'
        'A|Zs>U(|tw5JCu%76~DQywO!npIap6g>k4i2$2@`9wCINy9hDD2_ZyU^a~n<5Tcg$N{RDM2qDtqJNFg|Aw<1Rh!I5yAw*gvgb=koA%qaCIw2RD7K3?22qCH?'
        'LI@#NQ6eoG?Sz;qWc6p+cqYUgB*cu976~DQ5cMq~W(pxhS|o%JmDu@KYbs1a2(gNi3mhBXiAo3|c9XMub}K(2sxLy!IBAg(LWmlV5JCtc(jp;*kh!y=v`Ack'
        'AcPPiEfPWqA%qY@TzB%?rA0yrA%qa3ZYP9Di-ZtDyf>8)LI@$!A|Yg**RG|QIeOLo2ttVYPKX&NEfPYkpCq`qNC+W>5NVMRLWp;w5<&<eL|P<-5F#6rMUFB3'
        'LkJ<#A|ZqjiNLEM#C$g^36U1{6(NMU+eio@gb-;_S|o%J-*Q6;A%qYjEfPYAJBfsNCm|t(5NVMRLdZH3fm}m~&n*%{q(wpqA(vghsW1s4#J=O0rA0yrA;iv3'
        'h?znNkroLdL?z}bD<Oo~9rOlS(Aba`2_b~6pw3Z=ktK{M<B$+?W+E*TLI_dY6GF@sLWs0T2qCIILI|-&=~Y6cMM4N6gs6cDA%sYagb+dotLvbWCuefrgU>Az'
        'LWs0T2qCI#H83$R^ae2t^afex*pL<pA;i5!bq;ZF(RCF<2$2>EA%v*yok1ck5<-ZyNC+XSS(Pdwgb+fcMOXF+A%qY@)MJDghteV;gxHl9bA)zVqFN)wEFc#+'
        'Hl#&DtTT%|9{c8bon`0Ch$4g#A}u<1gb-p^a)g8sLe{*h2k%5ZleFj#g$jxgvbI&iTIXC4LN00MN{iAWA%u|2zQ*O4iC!hfv$;bqaBQp~Et-9V5JCtcgs6>)'
        'v`7dcM4dwjA;hXq(x=7UhyCby_2K^EcKhw-%hTrL&F%K?>FVeGF!|nCB!m!qvv+q9Ld-!zRypI`i6q22LkJ;+5JHHwNC+V-zDnS_0dXaY5JHHwNC+WBZBGax'
        'gb-<w5JHH%jf4<F2$2>EA%wWMNQ@{#2qDrUA%qb1zZ7HC5kd%&76~DQsP^R%a;an9I3$Efi*|oP2(cb|rNntBgb-=b{z3>Lgb+fA+L%a-dXErdzdPUl@tvrI'
        '5JCu%76~DQtT{hQ!GsV(h_vXA2_b}7TL>Y95F#xSLI{yV2_b|KA}ta^2qA<JSD6SQ(jp;*kki*@zW0U@LI@$!A|Zsh-cAT1gb*Sv5<-ZKDd7@A%y&Y}IBAg('
        'LWqiv5MqrYdX-3vgb+dqAw;erdX-3vgb;fNA%s{(y;4G~Khh#0#O_a=WkQJ6h7ckxTCWHp#CqtJ66c)|LKZ6SEfS*2A`3eg&KDts*d6o_S;W|o774M=5JCtc'
        '_7p<QIBAg(LR48Z9HHuwNFRil1w>kO?g+8Y5NVMRqmB@>fJlqdA|ZqjyDf1B2_a;qA}ta^h<ck4LWotJ5NVMRyNUiGgb+dqA<`ltL|Sw%j22?l5n>h)V`G(R'
        '(aa)*kR_~#!OBmF)rJrvEjo9E5MrNl&y<)K#-UkB$QndiB!m!km#U8tV!jh%#z~8WSZDMPA%s{(?H7cYmC_<1gxFuyfrJo32$2>EA%wiqRZX8;B<6*2s5c0a'
        '7WEz>gs8g+F~SKUL|XI<8iWv{mi9`C^G*mM(&9V!76~Cly-kP_MF=58S|o%JwLKw(5UV;N7n&A>c|-^ysv|-OAy!c$EgJ2Fm?>oSXW4ir#2h5VjFT1#A%qb1'
        'Eg@zKAw*gvgb<b3`BrNxOhO2;ijoT)8{UaZ2qAWpvwC(bKOw3wLd-a6kq|<N8jlb{2qDrUA%u{*v!S#|Tz?>h5F#xSLI@#*5JFsc^4g_ELI@#*5Tb4;gh-2o'
        '5JJ2+l@LM*A<`ltWS!TprI<N-)%^%Ui1|*487D0gLad)8xVK0MA%qZVkq|<NccKzP2q8pTB!mzm8<ItiG5tdbA<`ltgb<0qt02UDH!BH|7WEY&gt*&C2qA<J'
        'X;E4vgb?3yLkJ;+5F#xSLWnzwgm@<*A%qZVkq|=2Iun6hLx|5U5<;X!LI@$3UB9U?2_eM3<CvvILI@$m&Q6G#LI{x-2_Zx!<|->8gxDSQ23gS9kQNCcgsh;>'
        'QHhZyj40!f5OQWBEfPWqQQH$j%oIY1v`7dcsy;#pu}0}tLZn4P2qA>1fe9gmNQ;CJLI$hrppqwNa^8c_EfPYAv`7dcs%tecF)#E6F$?qtS?1V~76~E5y+w5n'
        'ac|Le6+#G+76~DQsO_CWA}ta^h_pxuA*xxGDj|drLZn4k_6Q+_5JJ>rgcyg?A|Zs>l@@b^c3YxaBg8Bq7dSSgMMA7Ii##6t=6RiE=gWv9gb*SvI(LK+Vpnp6'
        'gb+g3ys8K9L_L$V=njPniV(84Rl-{5To6JoY353c(jp;*kjuWt<(P?HCC0P4LoRS^tRO9#eS{D~2qA>1jfu2K2q8qBLkJ<ns!r0U#odQH5B|0D5C6IQcdnl9'
        'HV?Pk`^T%F_s;ayhx_;+zTIp$caL8;+i&qN>}AjWqw&~dk3C+?<1q7o_t;~PJ@(k+HSCxF^>HuU^ux;I_Ty%I^L6v<{oSX{&E4adhtE$xCYJZYHX($#_~_#+'
        'gb;I(kX6n&Z?z=EIztE{gb+fAv`7dcE51tLx&d(|iV#AGv`7dcL~Tz9A%qZVkq|<NyN!epLI{x-2_b~Iw@8dALI@$!A|Zqj^}iHj)Dc1mkroLdgsArA5pt<x'
        '-Z&(LNQ-uVLI|-QdZom9Cxj4b(f&dRA%qY@h}xJ)i+Ya`V!u1z{_&ltgb+dqkroLdgseF~O2LE>LWs2JjtL=zSX&4ogb*Sv5<&=(LkS^-5F#xSLI@#*5LcN9'
        'A<`ltgpkwMX1@1^5JCtc(jp;*xZX|(A%qYjEfPYAj49y~Ld<tU%s6S05JHHGju2vvB6^ibi-ZtD2q8qSA$pZai-Zt+2O)%5MZHo&tUuBsA;j)aoMl3Y)rJrv'
        'En2S#A;fy<l@jNj5JDCz?ky6c$|4Ip7tR+UgxDSQ4_U<6kQNEC&JaQfA@&qP%s6S05JFU0GaRAnkw_nem<2>ybnXbT&Jbyl5TlL|vw%p8(jp;*5W6jL1_>c#'
        'r6Mg7LWp{s5JHGmoe*h}5W9)~A%qY@2qDs<+MW<2%DEVP_F%LSYZM`70Wmf%G%cE0gb=dK9BSn!#A-tbkroLdgxIHi*DEnEj6=Oa$OVeDNC+Y7E>#~P#C#{j'
        'jFT1#vCilpLI|;n+Ajz(E2Tw32(iDY0|_C75F#xSLI`=ItC~KyNX!f4P;U?-E$Tf&2vK(tVuTYyh_vVzGzcL?E$x*O=baEjq{VmcE!vd`Ayzg*j3`3PTtcKp'
        'LI_bI5JCvCsuOadX)%~bgb<=SB7_iP6(!Q5(N2h&LRNp4jb}p4K|;(pX^{{@2vOe>Vx|y6q(wpqQHh;zwWh)(gb=GJxxlgEov4HmVmCRfXSebbqWU7ljFT1#'
        'A%v*$2qA<JA}y+^2q9$db<D~}2qDB?K%_-N2qA<JLWuP0wM&bH5JCtcMBPpZkroLdgm`Z%A%qY@q(wr=I<H+zF>~~)`w@f?^PLbgPFf^{SU*W{Z;=o}2qDrU'
        'A%qa`L?wg}LWs2ZMm3d@LkN)#2_b~2a*4DkEfPWqxum*6bwtS0W{O!!h_pxuA!NyQplXc}LI@$!A|ZsxhSDM-gb+fc#W|`hBZm-jd1+CP5kiRFLH`hGkq|<N'
        '&n-Hqge+&Kn3aS`i-ZtD)QT!hLI@$3w5kVbQCcK~5TY6(#7rTCxVI=R5<<vgDlu1C2_eMppnu3B#)h;=2q9zzb&g7mEMY_$hlG$b6KRnULWtU)5MrhfLZn4P'
        '2vPMBLWng=uM#3H5<&<eL=8*`Aw*iVD-lA-;5rtpnZz#abBo0M(i=otG>Zu#X7{V|qZ*hHLezf5*pL>@SwhI#)-m@MiCx&eMM8{2A}ta^2vK{ej)=5K2qDrU'
        'A%u{(y|+jRA%qZV(KT>F2qA<Jq8=m0p|t4UqH#+Ixun_cTW$y;#O^?h4QY`OvgAD|*f&>@L!BKXiV#AGv`7dc#IEEB2_b~6XH^g0iFzh!(H#mx2vJw)A7_vd'
        'a=vr$9N!xwEuKqSB!rO5+oN4&b<C<zLe@5(%^kAPv9W@*X!a382qA<JqBbVdA|Zqjbq*nf5UV;#pB8r?_M_v~hx>=y?YEmRPn(Z7x7)j?tDpD7<a=Y05JK$D'
        '-rYqAF$W1*<&1MDk`U_*A%qY@2qDrUA%v{>DuL?;#FZ#Q2qDrUA%qaMJt2e;LZn4P2qEq^5<&<eL|P<-5aQk<F`@_|gh-2o5JJ@dQjAeY2q8pTB!m#6+LuSj'
        'rH*;ykPsp*+WiS3#CqtJ66c)|LZn6e3n7FMLI@#hV<Ii;Jwk~6?tJ^lccKzP2q8pTB!m#M=KLrH6G8|f(xN*igb-qFA%qY@h_pxuAw&)(gb+fAv`7dcgb+ep'
        'Wg>(~i-ZtDPG6h(-Wx&)A%sYagb?C-J0XM+LWs0T2q7}2gi8o9-w83}q(wpqAu2jTh&77nRU$1CLI@#*5V?lvRU$1CLhK!c5MmYeN(r(4NQ;CJyFYQ32_aS+'
        'LWs0zy&{AV>!DXloOeP9S*W<TNQf$nEbLr3UxW~1chEm%5o1GIB*Z#H2qA>nQwTBRq(wpqQDx0=gsMj(eGp<65NXl5Bg8sGq(wrEIzr3>A}vabgb+gPw!|4E'
        'gpierv`7dc>TN;@Ay#!lq(wsPCi;gELI@#*NQ-KFLX0TqV({66(L$_IgqQ`y*tpQNXl4;Y$TD-Nm7fr+4IxBYB!m!RpYmO=#Jn&L^#&mqDAFP!gs8hzeS{G6'
        'oe(olS|r3eqkjk?#42jPAjGVc76~E5{-O>fgb+fAv`7dc<c+Rs`rINhFN{OIL5Q@d_Xr_G-9?BIP6#2=qF>M;gb=l~S4y0BLI{x--?_JFS0aR1*$6SB2r+XB'
        'kroLdM1?>IA;hXq$c3iGU>*@di0X(CLWotANQ*{0A!Z6${aH4i2{8u=G2^5~LI@#5eM^X$LI{x-2_Zx!cD~h`3X>2*tfJ%s$A)*J5<-aG<gA|E%1?;uix4wT'
        'S|o%JqQ)bH5JHHwsHP%>kh#|}D;pt%5PJcU76~DQ5JCtc(yP}lEfPWqA%qZhJ0V0`B!m#+y{Uu{LI{x-2_fseb}hxs(W~x95JJp%Ld-a6kq~12B*DE!LI@#*'
        'NQ;CJLc9}|5JCtc(&8J{R7MUVL^dRZ5TeQ@(xS9T2qEN>>I&5nAxoPnW+frgA|Zs3CD(zfH9`m>gh-2o5F#5&i-ZtD2$2@&sIrV4LdfN%MLk9cA$AA-L!?DQ'
        '2q8YV=$sO=oS9-)5+W@ULI_bSsxS#5gj~|99;8KSkq|<NYJ?Cog%IN2qO?c|A&aTRTxBJM5W9o^A&VFr(jp;*kQLN9DlxKz5oH__Le5O2MM4N6YI{P6nL-GW'
        '76~Cl)kg>+)+oJ7h_pxuA%qY$Fd>8xY0<7k2qA;(Sg>XiyRgqK67x%M5NXjYCWM&XugZ^VU_uB{`w?S9S~O<~A!}R5+*>4eVfPjZF%F5eNC+WB?V&m%(jp;*'
        'NQ;CJLf-b?A|ZqjLZn64zzHFQ5JHH0j2MT~qI-+REg|HRX18y-A%qaS12HzFMMB7u_n=_kTtN<Xc8n-O2qDrUA%qaSk|QL95VD?CJ$NVTnWRN`C<q}$U7>%R'
        'K|;v+&cSnhZ;Z5fE@_bvLN0HQc9qpJt3nA`+jus2$U?`)3euw4M+hN=5JHIBm`IC+5JJ>Bgb+fk>Lh(y+<mz7;9ooc@SnSX=j!Qh^KiSpf4utnUEXW`>cf5f'
        '58rOKo4d!ao9(yw7xuE}{?T|m{5a?jkBv`{JvQF;r^g<9?D6rBd*P-ZRvxz>H`|-9n_utmK5cI99=|+%e)=)7ycf0!A;iT;A73Gan1h6@a>jY9B_Y-sLI@#*'
        '5JIFyLI_#$RRY%yh$~Tq5JIFyLI@#hdqM~ygh-2o5JKE-B!mz`h_pxuA;i5!Vnh)_2$2>EA%v*^r5K}*5JHHwNC+WBwJ(p5OC9sZAt6LswEGi6i1pAbCC)n`'
        'gh-3_7eWXjgb+g1#zb1wdxQ}C-TC&9??fep5JHHwNC+Wh&G}IZCWH_|q(yg32qDDULI@#*5NVMRLWmqn2qA<JX^{{@2qA>H%0vi}76~DQoW3^my*GpqLI{x-'
        '2_eMwc0vdtgb-<w5JF^336~IJz7t}`NsELKLR55w5Nj0Ct3+BPgb+dqA#x4Tt3+BPgxEU>A;c=`l@en8kroLdc7Nh56GE&ugb-=bdPN8!)<dt9IPZiIvQTkv'
        'kq}iDS=hO7z6c@2?x26jBF2WaNQiZY5JCvCrx0SsNsELKqRN`#2vv_n`XIzCAkw09M~HQXNQ;CRb%dA&L|T*<2_b~oZHY5T2q7yKX^{{@)Z2s*Lage9NQ;En'
        'P4o{Tgb+dqkroLd(xP)=v=F0?5VL?78>>u<W)>lYEMYwiR(?XPHiQsq(YYgp5c`ySro_B34$VqJ)*#X%A%v*ARDFaH^PLbgPFf_yI-`FGA;c<bzaYe{lokmg'
        '#QvfVB!mz`h_pxuA>@s&YWmzFF)xfmy+MeysP_mVMBPP*5l#pp(xP9`AcPRLv{y=;cR~n}7T>wINC+Y7Z9<GFLI@$!A|ZsR?Fk`-Sk(!+(6kuLBSHvK9T7qZ'
        'v5FFD(P$^cOd+d3%f>Sy<{%+voU}*?A%v)J2{BU$A<`ltgs8;Mw^~zS5<-Yolw9E0@J>`h2(g=-)w5gq2~m9!V#Y~}gb+g1c!Ur_2$2>EA%x7G4W&im`U4?^'
        '5NVMRLI@#*5aPO%*Dfs*LI@#*5Oq5tL|P<-5aPY5gb+dqkroLd>%4X?#mv#G?ne+p%y&Y}IBAg(V*Mn+y+uL@A%sYagb+f!6O|A`2qDrUA%qawkSubH=^sJ}'
        'kroLdgh&Kl1tI3USxJbrsILei#N9?h2qA<>i_#(?g!q;lLI@#*5NVMRLflCt#5)NIA%sYagb+g3nF!<>LVRwK5F#xSLI}C+`b~vN2qE?z$1E)pLI@#tc0$Y)'
        'LWs0T2q7vlS6K-m#O|Os$b!a(v`7dcWCeAON{lRFL>Y&KkTVl$kq|<N+MW<%rVv7;MM4Ns^$|jdHA=4%A}ta^2q8obOb8)FS|o%JGFV*)l{`6<^B#O|kq|<p'
        'MM4NsU8{kKd7(FmS)ez_GRKCrNC+YBEvj>fdyB5C5JHHwNC+WBZSM>cX^{{@q(wpqQO&AU2_b|KA}zYIM+hN=5TYI<#5j}|2_eL;w3s8b+Y;3pA!Y%&z_B4M'
        '5@MZM<nh=y&+9BZUq%!mgb-=bxg&%SyOJX$gb=dkRXuno>Y1cPcPLa)gpjqZ64pBBf)H{^Ggn%a76~DQT=q3C$4vApF`msGa)D!G1!>XjBZLq_2q8pmOr%9Z'
        '2qEemLI@#Nb&@_U?mp~C$Ey$b54YQIH(#DMA8&5AcTZP8?}y3v#v&nv*qgn(ix6TC60*t}=T0Oc))_(wA%qY@q(wpqS@Bf@*A0j(QG^geq(wpqA!>U<2qA<>'
        'i-ZtD+-)R;5JHHwNC+Xsy+vX~5kd%&76~DQsQ;xHqmB?lh_pxuAw;z=kC00p^Tr_|L|U}_6GDjf&?_a*J0XNfi}n{n2qA<JLe$1YTGV@l5c}Qv_K)vGC4>+{'
        'h_pxuA!N<@Q3@u65JIFycT5N&#M(j#A%qZVkq|<N97+fwgb-<w5JCtcgt*E?2$2>EA%vX1HuJqVgb+dqkroLd#PxPU2qA<JX^{{@WK0Q{5MsU)V#Y~}gb+eh'
        'bc7IV6w#|hS|o%JLI@#p4biJaS|o(nI|w1fD(aOIV*Qa82_bfW;w%$FtTu!YY0-K`2qD%(uar3Ngb=b&ac_|jRTf#;xp2M+A;j*Wf5;-nhO|hCb%qc^2(hOS'
        'V#Y~}gb<?2n&Ajlk3{+)#4I4vqH{-xb%scbgcx;%m<2>ylokmggxGC~Ge`&_D-~&x5JJ@3gb+fk>V!y(gxF2=4<UpQLI{x-2_e#=b78a)qmB@>fEXLAOp9g~'
        'A%rYpJq%WULaa7~5NXl5BZLt9lzXPcyf6;UN<!8k(jp;*sJm2sgb?$c5Hn6%B*Z$Se+VJODr&zV#H^GS2_eM(q7Ed45JHHwNC+Y1jjn3?+#)eAj6=Oah_tBp'
        '2q8q>MTikj2qDs<U(g_g5Vf>dN}P8>2$2@wxwl9NA?j^Hj3`0~A<`ltgsANaA%s}f3Axa;7|bI=2vHpoLI|;n5^2$BC&Wx4t3S)eGa=?6A!eMkNC+W>sBZ}|'
        'QwSl_A|ZsR#Ll-`Q(+Q9h*gwa;Mnj^R6+=`o1E3NTloo5eGy{DNsELKLezMK5JCu%76~DQ%$*ITMdJDcA%qZVkq|-%A%qa(x|7!~EfPWqA%qZhJ0V0`B!m#+'
        'y{Uu{LI{x-2_fseb}hxs(W~x95JJp%Ld-a6kq~12B*DE!LI@#*NQ;CJLc9}|5JCtc(jp;*5ZRC{a*XL8LI{x-2_b|?1YQLp=DS%*h_tA$2qDDXMnVW7gh-3h'
        'A|ZtMmK#C{A%qZVkq|=MNhHKO2?-&DNQ;CJLe`lG<QhVJZjlfoEfPWqx$OE)g-Hk@_8rG8EfPWqA$E2`%oIY1v`7dcDlu1C2_eMppf|{Z#)h;=2q9zzb&g7m'
        'EMY_$hlG$b6KRnULWtU)5MrhfLZn4P2vPMBLWng=uM#3H5<&<eL=8*`Aw*gvgb*@VT?dssIg|4qd~T5tLZn4P2vJ?Dfr)vcH;7rFH^?%_hO|fsA?_`zbBKG3'
        'uB#A2h_pxuAw+HO3=(OP5JIFyLI_dKs#FOfgb*Svy0S+IA%qa39wWp!lokmg#ICfMBedHR)fypY0lC1jAuSSOomu4Z*f-DXEIVID6d{BVY0<eOgb=%uBP4_n'
        'vgTDicqi(aq(yfqR8WMFwXG7?I_H8Aa!E5+T9g(EA%tA^H7>_Y^eQo)%^h-qV`Bwr(d;9H5JCtcL~Tr@MM4N6>KsA{Ay##gJ}vG(+<EY?oqzbx-M@47bhml9'
        '-QGW5{rs-zwSM*CKK_SqH`~qK<JZmhTl@=q*>nGBJoeaQkJtJ*c)cEbY&<)Dk3CNRxEF5vVdZiAakIVoy7~3~?$hSx?(xgR=cgYN%X?v)5JFsh^zju!h&f2e'
        'DrcOxS`uQNA%qY@2q8pTB!rL^UnOwefVdJx2q8pTB!m#6wkL!TLWs0T2qDDXMnVW7gh-2o5JKErBt{e=gb-<w5JHIhUy3p62qA<>i-ZtDRQvJ>xzsUl91=pL'
        'MY}&Cgjf%~QsTT5LWs0ze<6erLI@#5ZA_#^y+;VK-<@y&_)b(p2qA<>i-ZtD)|?-uU_uBXL|Symgb+fkErbw42$2>EA%w`Ggb+dqkroLdgb+fAt4xFtX^{{@'
        '$mwe{-+My{A%qZVkq|;$ZzqHhLI{x-2_ZzrlyC_l<~t!~oU}*?Aw)$-2(d;Hy-K7-LI@#*5F*zQy-K7-LWsSC5JIe?UMV5gA8C;gV)rM`G9kojLkN);tyhE)'
        'Vm<UqiStefAqy4v770;hk%gTL=Zg?R><;>eEMja(i-cHb2qA<JdkP_DoU}*?A*!qyj!^YTqz^*O0wOIscZ67Hh_pzEQAdbbK%_-!kq|<N-Ih3mgb=b)kroLd'
        'M7>Q2A;hXqh_pzE-9-NoLI@#*5NVMRA}u->Mhh|O2r&zYv9ZduXl4;Y$P(7WVC5&oYC{N-7M(jn2(eGOXG+Wq<It=mWDO!M5<-Z&OVvjRG2aO><D^AGtTXzD'
        '5JIe?_6tJHN@<Z0LhLW<Ktc#1gh-2o5JKMQs;18^67#}1)Ek6Ii+Ya`LeyP^7~zBvA}#s_4MGS}OM9inc_)MrY4M$Vi-ZuO-X_F|B7_hkEfPYA+MW<Xh*h1C'
        '3r&l`JR*b;)e#|t5UVJW7L9g7%oMWvvur#QVh$2w#z~8W5JHIhmJl<A5F#xSLWoN2e5*ATCLx4aMacz@4evxHgb=&QSv|XzpAgj-A!eMkNC+WBjYkL}gb-<w'
        '5JJe@*-%;}u0Ie$2$2>EA%qY@2qCUJdF|37A%qY@2vN5aLZn4P2qE5^N(do@5NVMRvd(MQQp_B^>V5<v#C#{jjFT1#A=Xb4+*>4s5JHHwNC+XsJ5dQCgb*Sv'
        '5<&=(4ap+MnEoMz5NVMRLWo4*RS;sno0Wt}i~5QXLfma6gb+fAv?whSLWpm<A%qY@2$2>EA;g_TLcEiZ5JHHwNC+WhoryrMA;jkv2_e!VA%u|2uHRIcgb-ri'
        'am>;pA%qZOXD7r=A%sYagb<<<bCs14LhKHDgDhxlNQ;CJLRL`csKm$;MwD?#2sty676~DQsO<?MW(pxhS|o%JRUaXQSflhRA<`ltgb+g1z=RM&q(wpqA%oR*'
        'P|1@sIq$*e76~ClS|o%J)wLR!m=}73m<4)+EOTr~i-Zv3-l95(xVPxK3L%6@i-ZtD)b`FGkroLdL|P<-5Y?<ol@LM*A=08NdxQ`|2qEe*LX1Ockq|=cN{cx{'
        'yDd?z5n>jQ3mhBLA|ck9MIMiR^SsWo^JPR4LI{x-ojXDZu`4-3LI@#iUe$wlqMk`wbcaF(MF?5jDq*d2E(jr)G;^gzX^{{@$Yo#Sa?C`p664w2As09{R*)9W'
        'K0*i~gb+g1#za~qgb<?6A%qZORVV4w;_kzKbiDd-|8TqgcJt+F^YP|(d-rtp^M06oZ!8i*h`rgny9goXAR()qaqdJCVx1v`5JCtcL|P<-kQHAgaNU5o5=96h'
        'L|P<-5Tdpxgb+fAv`7dc#N9?h2qA<>i-ZtD+*>3@6d{BVX^{{@i27fOG3p2*gh-2o5JFV@@(8)qF>f3aLZn5zKOuxz54}?2yc0r*v}k`Jgb+dqAw+FVq(!|)'
        '2(jOtZ~ypCR6+<Lgh-2o5JJ|RAEjVI2q8pTbjO4cLaZ%>5JCu%76~DQ$f1M~LI{x-2_b|KLWrwOgb-<w5JJf5Yct<_LkJ;+5NVMRLR@brgb+dqkroLdM8=eG'
        '2_fb?A!eMkNC+WBMMns+MiISAq(wpqA%qYj*ATr*q(wrAy@L=!tfF2iA=V#hkq~0{C(be<#A-tbkru62gb-pq^h$~IP6#0j755eiQDu>ZoeSrS5JKz@`iCrH'
        'Y)FfQSZ4?!gb;fQA!eMkNC+XStQn3_^+==-Ld*gpEjo9ESZ9c|NQhBKh*?0SMQM=`LWtd#ID>=`vQm*22_ZziO$Z^xs!oWsNQm7;{}4h5A%qZVkq{y+Iu}L@'
        'G3p303y86?%Cu-^5kklk*27@sC&X$)2$2?@J3<JtPq}AG%nRettR!R&A}ta^h`LMFM+h<B2{GfOMMA7I`iBrgtfKY{Ld;5Okq|=cFX})-2qA<>i-ZtD-sq~P'
        '&n*)3!Z_3$gh-2ej}SuCU4$6ngb*Sv`UMR_2vJLWrNntBgb-=*oqLOf5Tf2D#E2q<5F#xSLWtU)5JHGmosbJni@`i1gb>vcA%qaCD3KP8c0$Y)vih@ZJQHFL'
        '5@N<li-ZtDi29ZgGldW$EfPYAO6+{AH5Dcygjhw%1&$5xL?wg}yUAHSyOp01)fXXVoU}*?Aw-Qw2qA<JX^{{@$lTdbS|qMN5JCu%76~DQ5JCtct~+_{(jp;*'
        '5JCu1w-Z97MM4N6-kVAYA%qZVkr1-ZYu8fD9KGs(1R=zHC&Y}C76~ENPZHc)B!mz`h_pxuA;ddT2_b|KA}ta^2$2oRBFC8iA%qZVkq|<NMBr5rV!oS|gh-3}'
        'iV#BFZ6t&cLWr~|EfPYAZ@D3a5JCu%76~E5okT*slaLTXh_pxuA!MD2K&~Og=N1Ve(jp;*kjt*$RG5SiV&8Gh(jp;*5MpO1#7rTCNQ;CJq7rkJl@LPg4tj$u'
        'XlzJ}gb+ejQ0J(`$Pz}BaYzU`Gm#bvA%v*y2_a?*Aw*gvgb-C9A%s|?^eQ3JA|ZqjLe#*75JIFyLI@#))pbzGlQTK*!RHnUAw*gvgb>xW8km?DdV`n+dV?%;'
        'Y)FfQ5aQmVI)}Ko=(-9agh-2o5JJ@U&LEK%2_ZyUB!m#vtV)#-LI@$!qAPoZ5JCtc>M=r$Luru^LhMS5IYPTFQLPbT7LW@Z8`2^n)|o{fkA3sJ&a(4mL=i#='
        'krtghLI|-dIYL4RA!}aMgLk5yNm_J=LIp(#S=%aMt#d92A(u3BrA29x5JJdhU*mGjM6VL#+1w!)I5t+07R^3F2qA<JLe$1YS|o%JqRt_N5Mos)>C@uw!<`5J'
        '+WCk7-2FROPj{P#+wJ}1)z9zBUh7vM?&E*>cC+2wJ$~J6zs0|>mp%87#$%5?_Sj>OJzoCfu=3*%`qyKR&*yP3-1NiB<M!ibd-HYk>;2uQ&CT88mxs?!KPHy<'
        '!Zsm<xcKPfD})epkdRf*IB&Hi#5zL=A%qY@h_pxuAuGO0;JN{EC5jM2h_pxuAw+FY2qA<JX^{{@h`Wu15JCu%76~DQxVK1*C_)G!(jp;*5cR(lW7H8s2$2>E'
        'A%v**<q>kJW8OF<gh-2ae?kbc9(tw3c_)MrY0>^d2qA<JLWtU!NQ-)p5MsYO-~REPsDuzg2$2>EA%v_sKT5%b5JHHw=#B{?gjib$A%qYjEfPWqkwXa~gb*Sv'
        '5<&<egb-Jm2qDrUA%u|A*Ji%=h7dvsA<`ltgt*>L2qA<JA}ta^h>R)W5<<*(Ld-a6kq|<NijELsjUsxLNQ;CJLgxG2q8=lJ$TfPE=v8Tv5UU&^gb=H!{elp)'
        'Qd%U$I-@t7WkLwC+7M#KttTy7uLvPzZR??x-w4+mgb*Sv5<*m2>pU0E7a@e$9rO=b#MqD)39-%)LI@%D6hh26X^{{@R9Q0|q3V%HAB30%L|Sz22(iu(X^{}4'
        'ju5keNQ=@UA%qaSEpY}3A!MZ@EfPYAdYceJh*g~sX^{}SiT)vk5JCtc(jp;5T68Xq7Gl&9Vipi%W0h&q%p!zX^V7Dx{O?4y@)M%^(yLzkdX8CIB!m!h?t7wp'
        'ro_B34)q2h7bwyqA%v*ARDFaH^PLbgPFf_yI-`FGA;c<bzaYe{lokmg#QvfVB!mz`h_pxuA>@s&YWmzFF)xfmy+MeysP_mVMBPP*5l#pp(xS9T2q9{6_c{q7'
        'gt!*8(p^ScB!mz<G9gA3A%qZVkq|=E_IiU5Lage9NQ+hsLI}CIRl-{5To6L6B#v2HB!pPgoC`;2JQG6f4qp43kJ;}n5<&<esu4oW6her5i-ZuO5_6T65JHGm'
        'l(@G@2qEOW>Ve=rIfM{mcktTndeR~xgxHY@A%qY@q(wpqS$#H?7K!T*gb+fcMM4N6gb+fA>rP&~v`7dcgb+g1?Sv3%kq|<N_ofm;2q8pTB!m#M{5t|tCm~iF'
        'LdXTqIBAg(V*On4okV>|2qA<JX^{{@h_pxuA%qZVkq|<NY)DQ&#`F&%gh-2o5JDsZuYwTs-K-=;TGUsB5aMnlA%qY@q(y0w5JG&*4IzXOLWs0T2qEqy65^eN'
        'gb+fcMM4N6>r4c44Iw_aNC=S@2_b}BcKxQpB!m$Aj$@V<2_b|KJ3Ap}3L!*VB!m!^n5(RgS=JzAo#WZuAqyQF(jp;*kQLN9DlxKz5oH__Le5O2MM4N6YI{P6'
        'nL-GW76~E5FKDO?2_b|KS5c%zLI@#*sMZJ}gh-2o5JCp4>!6Y+XL8<y&n*%{h_pxuA;cXVuXOdj>Rb@31R>HQA%qb37KvKgy+z}P5F#xSLI{x>93e60jYC3+'
        'v`7dcWX<;$2_b|KA}zWGP6#1{5JJ>r#5j}|-CHDt5c{TAO6KlW=Ym)z2$2>EA@)0Rsb|?3GopyGK?u3P87D0gLI^plI#8ub2qE?z$1E)p<CYL&m9W-17laTi'
        'iDQ-)2_b~2!1c3UCB%3pL|Qb{2_b|KLI_bC6KRnULdf~<<Bo?AVlERSVWqEhFD>pq>_^9|5BCqZ+iy2to;DwEZnt+&S3mEE$@k6>A%xhmmi6pbenM1VgqU$}'
        'lP%qeB*Z#H2qA<JLWs0T2q9~_O5nNyaV3fnLWs0T2q8pmPY5A|5NVMRLWsMKgb+dqkroLdgt)gzj3`0~A<`ltgb?+=6l2s8LI{x-2_b~2_T>?Bsbk(aB!ozd'
        'c7H+$u^xJ*#Ca!#5NXl=LI@#*5JHIBm`ICyj}T(NJKz5Cov4HmLI{x-2_b~6IX_Clgb+fAwCIirA%s|42qA<JA}ta^2$4exA%qYjEfPWqA%qZDnFt}$A|Zs3'
        ')7NIc_l6Kc2qDrUA%wWzP6#1{5F#xSLWqnh;Sxg3cS6iKX^{{@h>DI7VvQntl}L+(5JKkr+@c;Mgvd2|mFQJzkr1mKA%qaCsQrQvvr<|l#5$uloMl1?vDy$~'
        '#;qqUTCWHpWNquAmEQ>08-x%dEfPXhS?fF(&KDts*d6o_S;W|o774M=5JCtc_7p<QIBAg(LR48Z9HHuwNFRil1w>kO?g+8Y5NVMRqmB@>fJlqdA|ZqjyDf1B'
        '2_a;qA}ta^h<ck4LWotJ5NVMRyNUiGgb+dqA<`ltL|Sw%j22?l5n>h)V`G(R(aa)*So71iy!`J(wel09`qHaj`+AO9S|o%Ja_)Pgd#1#^Fb?$wAr~mpA|ZsR'
        'yHtII5c8c7GfrA0#5$vY2qDBOYQG@FtdtfBA;kWo4kUySLWs0T2qEN+u4?++A~7$FL%l(Ww5az8Aw=Cph!IW*A=09>NC+Wna`!q3A%wUVw9;KhS|o%JJ2D|g'
        '6d{BVX^{{@)b@IV5JIf#gh-243_=LGxK+Yh=Ufm%tR#+ES|o&6)0_)OXgm`_><(W0nvdD<EfPWqA*vBV%oIY1dy9k+q7rkJl@LORRg}25NC+Y1yy}7AJvoFB'
        'Vt4S`?RwH8A%xhG2_b|KLZn4P2w8nLlopBW4}=gxq(wpqA%qY@i0e*XyR=9MA%qY@)a`^2X^{{@i1(%vLI@#5S|o%Jviv&&QYRr+8$!qh&Nyk25MupY@ts6{'
        'NC+W>5NVMRLWs0T2qA<JX^{{@h-^qsKgRSAA%sYagb+d`0<VG)^WCf@L|W8Wgb?CxBO!zkLZn4$kq|<B%MBrf5JHHwNC+YBBogACgoF@6q(wpqA?r*8at$Fq'
        'w@3()76~DQTz37Y!X$(c`;KFl76~DQ5IZ{|W(pxhS|o%Jm6)rnj#<_qWS!&L+#w4c8`2^ngpd`~IVv%-gb`&N5<<>Qq(wpqA!>U<h?znNkroLd#4l*53<)8G'
        '5LZ#8MM4N6gs9dCA%sYagb+dotLvbWCuefrgU>AzLWs0T2qDBB9Itfsz3N;Ls{|p^A|Zqj_ZEp-+Py{NhY%ty5<&=(8XO@p=8Z!_h_pxuA!N<>76~DQ5F#zQ'
        '22Kbegb+g1W5hU=7TsGUgb@3tS4!sYRp)|OB?yrg2_g17a;az87&D@Xu|WvAz!@hk5<&<$t2$7nN(dqL9mgy!662N-VwJGgITwTwD~V&476~DQsKE8JUM0kM'
        'CPZ2^(+MGj5JCu18xv`f5JJfL?&FS!5MnM9BVnblbT2LLKHPcmubqGR&)vUs^>nv+xZU1AUj6*8>a~9L;XeL{Z#Ub`-Q(BI_FMc5d)agUXgv1VV~;)d_|W5^'
        'Kb$X*^}ol)=W8DK!c9M{JZ?X3wl`llzuw<{+T7edetG!(^kZUqFM<+6h)Z(IdUh*6A*wGz%(xSYw^|Znogst}LI@#5S|o&!6<;NA-GI0fMF=58S|o%JqP8c5'
        '5JHHwNC+Xs-9|zPA%sYagb+g9TO>vlA%qZVkq|<N`d^AM>Ifl(NQ;CJLR9<m2)WcTZyXXrq(!?wA%s{Dy;9=56GDizXn!Gu5JCtcL~Tr@MZHG|vEQ9<|M*T+'
        'LI@#*NQ;CJLe`ugrC>q`Aw*hq$Al0<tSy8PLI{x-2_b~Yp@a}Z2$2>EA%qY@h^tJ55NVMRLdfZBGv9kd2qA<JX^{{@TyH0Y5JCu%76~Cl#*}agA?7<FW}LK0'
        '2q8p8M+mV-5xq*JMM4N6gb*Uv5WPyIMM8+ZgAhWjqFyN>)*oq+5MuWy&N3myYC{N-7Ohu=5Mn*_N{RDM2q6m<X^{|B7FpQ22+lGg#Gay8iSxdMvEiMlgjkCR'
        'A%qZn3L$2kv`7dcs;n7~Q1wWp4?@fWA}u<1gji>Yv`C0iM~GQKq(y0w5JHIEmN<ii5VBH{76~Cly-f%q#Hvn+v`C2EME?*%2qA<JX^{{jEjkxQ3o+^lF$;*X'
        ';rAAeE<%XiWChP|<tIe-MTi+EEfPWqIhTFPJyT*{7>9a;kP8%Pkq|=EU8+7pi1|*487D0gVx7@Hgb-pCwO<foR!WP65MqB(2NFUEAw*gvgb?yZS2cZZk(d|8'
        'q23@wTGV@l5TfoP#0V#Z5NXjbXb?h(TG}fm&O0H5NQ>{>TO@=K^)?|!6d{BVX^{{@)b@lBLage9TxePh<`E%;sE!CBgjhw1v}m*wVy2MQpJn5j5Oa_aGfrA0'
        'gb+g1w}hA}gb-=bnnnmwi7laJzamEnG2iv7*S?%R*S$qT2(c%g`w<3xNC+WTHfizl`bSzMgb+J2A%qY@h_pxuAuG;?(jsyFfe=E7v`7dcgb+dqaox#lmlg>j'
        'gb+fAx}6XrEfPWq@!nKI2qA<>i-eGMUb~iJ=IB-TBM2epJ0WJAv`7fCev;tcA|ZqjLZn4P2qE5yN(do@5NVMRLWpcg7CFZB4<Up|i-ZtDBm%F35cA!vBt%-&'
        'SA-DaZX+Rt5JIFyX^{{@e9H|Xgb+fAv`7dc?j#c8orHuCLZn4P2qEiC1ab`_KDS5+kroLdgj{z0rotqI5c`f}mKF&igb+JBA!Z68L|P<-5S7^Z9-#`85JKd1'
        '_ZH`9CrFEg5JK$rsu8k+F>f3aLe5O2MM4N6YI{P6nL-GW76~Cl)kg>+)+oJ7h_pxuA%qY$Fd>8xX^{{@$Y6CHRPy9Z&b#k}B7_iWkq|;u*J@xwj2}YG0<zGt'
        'AuSR@h<l6b9OB-h>nem0A}ta^2vOTRgG5>+gb-<w5JFV5Dpf)VA%sYauIv#)2qA>1#|SYFrA0yru`4a+2<^5+wMK|pKrV1>NQ;D6XBK%p_RaG;%g&b(MF=58'
        'T6FFRA;hla2nivCta()r-iazL8n=WHtAtlUoC`vTl|)*U76~E5{xabRr3OL>kv^owIok0~R3nfOLI@#*5VbLJZ;=o}2vO${LI|;{pI=(seb|qVS0C;lZnxiV'
        'zC3L{-rR2Qp00l050meWMM4O%H!thit^9<jz6den-X>eR6G@15h7dvsA%qZVkq|=Gbd|t$1L8^)A%qZVkq|<N+MW<X2qDrUA%qZj8wnwV5F#xSLI`nhkr+{g'
        '5JIFyLI@%1e<{YOBZLqlEfPWqQSHkk<Wk4HaYzV}7VZ9o5Mn*_N{RDM2qDs<{e}Gh_U>i3k?g($@IFA^f#AA5Q^h+wFOhvKAP%bzTjilhrbuc=8O*}YCPrc-'
        'fVV*q#|wL5!0<W<@-msrW2C5VbyMwNHg2hlbv_^l!f(`6)w%wEbts7tLI@#*sEvuVsPzaT_Pfh%AHNfo5JCtc(jp;*kd*VI6if&qgh-1{Ob8*w+Cm5+gb-<w'
        '5JHF?N(do@5NVMRLI@#*c*;ZwkroLdggk$3=J(zZLI@#5S|o%J&)W$hgb+fcMM4OXF(q6=i1|*487D0gLI_dO5kjm{M5_{Mkq|-%A%w^^M5_{Mkq~0<AcPRB'
        's5>RZ`Xen8LhSxTFB3wnHiQsq(RxJ)A=X28O7uG+gtSzoMM6|rq-A}P>t#ZSJw>Y${oaPL;ghI@Sc?cDgb;fQA!eMkNC+XStS7ia)gzHU2r&zYw5ab0vCa@_'
        'kr1Pf5VL?ti_#(?gb=$e(Sw8#lBh_Fgb<?MCWH`TRVPGRB*bo_eF!0h5JHHwNC=S@^@Y(wj5<Qh0%C0Vdy7UFA;fNyz<0Ou6QcSe#Eg>`2_b}B%0A`Hl$aOB'
        'q1GUzgCZ>wLWsIc)kg?1-w83}q(wrkGunp`Lad_p3qs6FX^{{@>@Vs-LI@#*NQ;CJLO#(`O+U9t%nRdCYY-wWYCS>-QFjqygcCxDwCFEr5JHGr+MN>pP6#2='
        'V$azkA%v*62{EDwA%sYagb<>(Cxj4URVSpQX)!mC2q8puL<k|oDoUh9qn!{lg(Tn0#xo)2AR%U)v`7dcgs5)`F;fU3(xNqu5TX)m!#n#ca)c1`U8}nH_UyUN'
        '76~E5o_Oh3m}^5q2(hwBi`{D<X^{{@?8t-=LI@$!A|Zq%oDHQ#;`sw1gb-<w5JCtcgb?DnlY5sI2_b|KLWsJZ5F#xSLJ0BMR6+<Lgh-2okTjoNOEFK;s?H+_'
        'A?7<FW}LK02(f;W+}R=_gb+fcMM4N6K8Z>QA%qZVkq|<NY)D!;#<UM1gh-2o5JDsZcR`5xZdMW^Eov)52yxm-2qA<JX;E4vgb=^wh7dvsAw*gvgb*i*g!m*O'
        'A%qZVkq|;inu$QJA;ixu5<;X!LI@$<uHRIcgb-riam~^qA%qZOXD7r=A%sYagb<<<yWA^OVG=@!obGJ#Dc&cS76~DQ*y~jzB!Mw+91=n<Or%9Z2q9{FLWr3{'
        '2$2>EAw<<j2qD%etxAZrNC+W>5H&C%gb-<w5JJe0R@b>oo?J-3`+ZP^5F#xSLWt^G4NQpfLx@>GS~@nQMM4O1wy4e_&K5maA%qZVkq|<N+FlP5X^{{@q(wpq'
        'QO&AU2_b|KA}xBdM+hN=5TYI<#5j}|2_eL;)S4@_+Y;3pA!Y&T;MkBB39-(!@_Ou>m(|Pq%ZMU`5F#z=J3<JtE4e~K2q7u2>bXy%N{hxVA;c=-E{MJ$gjh+W'
        'MQM=`LhLVp!4*mkgb*TqNQ+PLK0b+R1QJ3BA%qa3HYUy%2_b|Kbq*nf5Ucv-rN#4?XD_}v`-fkje@%a1#7(HHZU1F&^61_B%c}VgcZ)g}+uK;*HDB;S_WbZ_'
        'y!N`wuXF9;wejS&*Is*Vz4iKe`|DA-c^p=@bs6i$ZM?3EbzBtN<L0pc^ThH>*d~M!4<Fn0-L3qDsJ;j><DN-;)RGYE3?YONLI@$!A|Zq%{FK0R1L8>(A%qZV'
        'kq|<N+MW<X2qDrUA%qa8jf4<F2$2>EA%r+vBt{e=gb-<w5JHIhUy3p62qA<>i-ZtDRQvJ>>FSs_4hbRBqTQbmLac}Gl<0Rt2$2@;FN6?62qA>1jfu3V^#~#M'
        'yUT4KzY~=ZLI@$!A|Zs3l=Gt$Ob8)_NQ+KP2qDDULI@#*5NVMRLWmqn2qA<JX^{{@2qA=c%0vi}76~DQJb!KG_uddf2q8pTB!m#p+X*3r5JIFyLI{yDC0s&?'
        '`A&!#CoK{}2vN}yLab3ls}gCE5JCtcgvd2Ss}gCE5Mu8jgb=H!J0-;WBP|j_?EXYA6GE&ugb-=bdPN8!)<btn^gAJhv{ale5~9i?E$a*YMF=5w2kk>zF*c+{'
        'LaZ|q6Cs2UxrPukPFf^{5LMO_T%qcbNFRil1w>lZcZ67Hh_pzEQAdbbK%_-!kq|<N-InM<LI_Dzq(wpqQEwAM2(hXYA}tbPH_<+X5JCtcL|P<-NQ?TyXdy-&'
        'A!Y$FHj+$>W)>m-=AbqI<GyqIe<!MypAceqaPR3{v$RMEAw;@YjgS;-MdMIw5OQH6EfPYAx=YnZjBq2I5MuR{774M=Xdgldv5ML+2r(<AMM4O%zo-KVA%qYj'
        'EfPWq`9x1O{oEokFN{O2L5Q@d^#~zE-9?BIP6#2=qQ9U)2q9`|cS`g-A%sYaJ!gxA5Tf2D#E2q<5F#xSLWtU)5JHGmosf>E#oRn1gb>vcA%qaCD3KNkA@&7*'
        ';R=l?LWteLy(e?c{@x-Xgb<<{A;e4}gg9Fygb<aOr>uk!Lad_1*`k?62(fxU&#IMo^uDb8qz(OU)DdIMy(hZsIa?%z5IZs<gb+fAv`7dc31>rTk$C<<2q8pT'
        'B!mz`2qA=c?&RL3MM4N6gb<=`Cxl3ggb+e}HkA-U2qDrUA%u7W?>9ygVvG?ZoERI@A|Zs>Tc7hJQ5zCM2q8pTB!mzmEfPWqAw*gvgb*SdlII^|+J_KAq(wpq'
        'ArgVRAjEt(D+!SnwG|<RIBg_^5JHHwC@m5~h~IKU2qA<JA}ta^h?7J@e3Fn5LWs0T2q7fRL?G7?;^!6#A<`ltgph96Zz@be2(j<DW@(WSLI|<56Jn+iLZn4P'
        '2qCI9?W|P^F`fyL76~DQsHt2bNo~v<hlCJmkq|-%kroLtQwSl_A|ZqjRUaXQSfjKmkruTcA%qY@)WC!gA}vabgb>oD>N;1+lMCth+|Ml%LWs0T2qDA?jyp}h'
        'RrLk2N)RF~5<&=Zwn)^{&K8XyLWs0T2q8pjaD~K}Hx3CQ(jp;*kd)6B2_b|KA}x9bP6#1{5JJ>r#5j}|oh=eVh<($YlBaG}eL<`egh-2o5S5s|X#e#{i=>^c'
        's=tgDtwGZ4uUuLrgb<=)QBx5@h<(R3J6nAAo>Es3LWsJ85JHGml%$px2_d9=yRE0Jo+X+Wgrqi}%^lLxv5`PpH2Vl4gb+dqQ5zF!kq|<NI)@NKh*h0@{Iq!f'
        '@^N(RFRM+c?-s{>EEl0J_WhS1hRIjPA|Zs>n|->A5MmAzlH`nY5=n@4h7dvsA%qZVkq|->eoElE0r4b?5JHHwNC+WBZBGaxgb-<w5JHI4MnVW7gh-2o5JH?S'
        '5+jNbLWs0T2q8rMFU1&jgb+fcMM4N6s(pEcbal)dhlCJm(e6(OA=X28O7uG+gh-3_7eWXjgb+g1#zb1wdV~=B-Q~8A--${HA%qZVkq|;i%K1?WCWH_|q(vtt'
        'gb-qFA%qY@h_pxuAw&)(gb+fAv`7dcgb+eJWg>(~i-ZtDp1(Hpdv6FKgb*Sv5<-aQ?Sv3Q2qDrUA%w`75-uUcd?&<=lNJdfgsA8UA=W6ORf)7n2qA<JLgX5v'
        'Rf)7n2(fn%LWot=of2aGkroLdc7LLm2_aS+LWs0zy&{AV>!CX(`kfF$S}M*K2~lN{mi2}HB7_jTgZ3e<7#q?eA=Vj*i4a1FTtkQ%CoK{}h$`y|u2A(zqz^*O'
        '0wOKyJ3_28L|P=os3XKIAkw0=NC+XsZcFqaA%r9<(jp;*sJ96rgjm%HkroNDn`j?G2qA<JA}ta^q(yyUv=F0?5VL?78%d@`Gm8*^bI_Xqao@T9zZ2EUPYAI)'
        'xc79fSz0875F*{HMo0>^qH(A-2)Qtk76~Cl-KFXyMz|492(kJ}i-cHbv=1SKSVip@gqW4mA|Zs>U(|tw5JCu%76~DQe4?kCer}PN7sjF1AVgZ!dV~<7?jpnp'
        'Cxj4b(O=LYgb=l~J0<#^5JIHIp0h<l2vKhnVnh)_2$2>EAw+FY2qDC(PDn@7Vs0K0LWt^!5JHGmlt_z&5c`6@aD_$`A;j+B-jlgze{YcxLI_cf5MrhfLYyrU'
        'LWoMtQ&vI<Ay!f1Y|+djgjl_wXVuC(dS6z4(uRIF>WDGs-V@#RoGlVUh#i>_LI@#5S|o&!gtMWvNIZWagb*Sv5<&<egb+eJcXIF2A|ZqjLI_c}6GEg#LI@!~'
        'n@R{Fgb-<w5JEhG_ZuS#F~*1yPK*s{kq|=ct<QOqs0|4rgb*Sv5<&=(76~DQ5F#xSLI{x!$@7mf?L!D5(jp;*5Q)HD5MsWYm4rx(+KLcDoHi0d2q8pTlokmg'
        '#BaGFgb+dqkroLd#7QC{K1oOjAw*gvgb<QuB9Lnc@pFrW5NVMRLP)pkHx(u!gxGgnv$RMEA%xi32{BU$A<`ltgb>x5cGjwd7|(=Ai-ZtD)KspJq&DV_LqdqO'
        'NC+W>NQ;D+DTEMdkq|<Ns*eyttWjE(NQ+vJ5JCtcYG6VLkrt&zLI~+nb)Bo^$%XWL?&lT>Aw*gvgb?Bc$DJnMs``RhB?yrg2_b|yTO?{}XN$%UAw*gvgb*S%'
        'xI$vg8;67tX^{{@NXlo6gb+dqkrq7zCxj3}2qEe*VjN0~&K3zF#J=fH$y2wgz93c!LZn4Ph)PUfwEudfMbgez)n7)7)*xy2S1v6QLI_c@sHq4c#J=O2oh?3l'
        'PpK;iAw*q42qDBON>WRUgb>ob-PTi9&l1fGLQ)&g<_>A;*hnBPntg;2LI@#*sEvuVNC+WBokIvA#Hvm{ep)<#dG_L)vw!&Y`PcOKMcjnC+V)@erjOpezpR@7'
        'aJQ&qvAvD;UGoJWWX}(;#%r&=ZqMsH@$c`o*XFC&UVH6z2iC(!;pTBz+16#O7q{`cD%NpPY>%76{?8N3D`A@uLOgu*<12&^bC8fEXPl2(5@MYpgb+dqAw*gv'
        'gph=v5_oPvJc%NN5F#xSLI_dY6G8|fL|P<-5aP6v5JCtc(jp;*5NC_Th$4g#A}ta^2vPq_F-9FBgb-<w5JHG*UmhV{9rMN^Aw*iV`x8Ql_0XLX{Z0rW(xUx^'
        '5JCtcgb=kckruTcA;f-nx$Wb3q7p&~Aw*gvgb<Q)ew2a<A%qZV(TNEmgjib$A%qYjEfPWqkwXa~gb*Sv5<&<egb+`e2qDrUA%u|Uug(148$t*ngh-2o5aM||'
        'A%qY@h_pxuAu^_fO9(OF2{GfOMM4N6Dmp@lHHv6eA}ta^2qA<JxrS&}A}ta^>>Y#<Vik3#gjj#1MM8+(pXg;mh}DJ=A}w042qDCJ=uU}#CxnoeinB#RR9U2D'
        'eWAYyA;j*WeMl?DhO|hCb%qc^2(hOSV#Y~}gb<?2dV(udJre1I5VL?ti~5cb>kN?=2{GyjF$;*aC@m5~2(jA|JxB;4iHfvH2qEfiLI@#NbwZ>?LhL5mhY&&t'
        'A%sYagb-;_Ul=XKs3XKIAjU?LY0=Cggpf9@hq;xX5UUL#L|W8$gb-q%a%M`*3**qNBqRlq76~Cl-KFXygqZJym~qk~A=Vk~LkJ;OQTqiUW~H=92qE?tbs!;x'
        '5JIFyLI@$B=&7ckTO{U%ai}#2kruTcA%v*A2r<G5Aw*jA7c>YVL@n)3iGC-95NWaJY>^N`)Z2s@QG^geq(wpqQQH$j2(hXY($Tb-n@5BYqB<gk5MmW2(xTB$'
        'h?zo??`7ke5Oa_aGfrA0gb+g1w}hA}gb-<w5JFU9ms_o=FbN^VDoQ#yHhdD55JK!G7xmq({Di2!2r=WNMM4N6YCJ*+A%sYagb+fWIvYxh#PbJ22qDrUA%qY@'
        '2qDCCC-*Kb5<&<egb;N*Aw*gvgb?Dhse}+h2$2>EA!$ClmSUcwRh>r=Ld<tU%s6S05Muo#xwAz=2qA<>i-ZtDd=ixqLI@$!A|Zqj*^snyjA<W22$2>EA%sW-'
        '?t&2W-K-=;TGUpA5aP6v5JCtc(xS9T2qAvU4IzXOLWs0T2q8`q3GqonLI@$!A|Zs3G!ubbLx`VSB!ozdgb+fyUB9U?2_eM3<C>*KLI@$m&Q6G#LI{x-2_Zx!'
        '<|!*7gxDRl25HgQkQNCcgd|YssKiJcMwD?#2)Qtk76~DQsO<?MW(pxhS|o%JRUaXQSfjKmA<`ltgb+g1z=RM&q(wpqAwODO=PG$}A^o2FxkW+<kroLdM0KqO'
        'Cgz3KAZCHqAnhC*(jp;*I9pWb5NC^?s}Mqnv`7dcL~XAJiL^)vA<`ltgs5g!s)P_i2$2>&*&~DyLI_ch5n>!li-ZtjS8B}_+HHwyjS#bdbZ~4)i-cHbT6sP8'
        '&CBX#{bfWELI{x-^&KIE*p*x%A%u{WSM}T{Q7<GdI-yWO5kgX1C9HM&f)LWBnJX<yi-ZtDy8VpHH508$jAwI)bZ~4WkQU88LI@#*5JJ?(L|P<-5Tec@gb-p?'
        'Cm%m8p1*t?9sA2_6Y9IgaUaV?sEd97<%ePNm9a<&A@*jU?jnSkgM=hG<D5hiVx1v`5JCtcL|P<-kc6KScy2&Ei6Vp$A}ta^2vOS;LI@#5S|o%J;<S+vLI@$!'
        'A|ZqjXN$y$B7_hkEfPWqQU6OZMjau95NVMRLWpW#9wA*F^Tr_|L|U}_6GDjf(47+fP6#2=qWy&sLI@#*5VbLp7PTHB#C~_V?c;Z%5<&<eL|P<-5R!6!l!6H%'
        'gb-=bi3uTuSX&4ogb*Sv5<&=(LkS^-5F#xSLI@#*5Koy1A<`ltgplX2&HUaQLI@#*NQ;CJ;(0qEgb+fAv`7dcGNyz}2r=IYG2^5~LI@!$IzoswifC0LEfPWq'
        'A%qaQhG<nHEfPZP9fS~K6?LbCSbwBNLWtd;=w(8P)rJrvEn2S#A;fy<PKkaegpihsvqeHwS)^rsp}z<r#O|PdNGryMv`C0`h7dvsv8NDX#z~8W5TeR@f-6)#'
        '66u2wvw%p8`i>Cm43QQIG3p303y8EREfPWqvD*?oNC+W`inK@wA?j^H2q9K=LZn4P>?YcW5JCtcgh-2o5NT0g7%jx8Bg8Bq#zvB9(aa)*kT$G`xs{&~s|_JU'
        'TGV%h5MrNlW=hNp<It=mBn6Qc2_Zz?rRpPunD2y`and3o)*0<X2q9Kc`voCprL;&0A@&z_AR&YhLZn4P2qB;7sivP>B<6*2s5J<Y7PTHBgs8g+F~SKUL|XJ0'
        'GzcL?E$vQ;ekX(wX|d;Qkq|=E+k_ZVgb+fcMM4Ns+Y>?vv8of&(X^PGM}!cfIwFJ+VihIQqR~!>nL?89W#gF;bC3`-PFf^{5JJ?qgqSIW5NVMRLR4axTdk=u'
        '2_eKPN;)_;d=ixqLhL3N_1&%fgs8p<G2^5~LI@#hJVFQ|gh-2o5JH|h8%m4B^9Mo*A<`ltgb+dqA;fbh_bx3GLI@#*5Oq5tL|P<-5aP3`gb+dqkroLdX+FD_'
        'VxFQ^oktKt%y&Y}IBAg(V*Mn!vqeG(A%sYagb+e}5|t1_2qDrUA%qawkhF4)X&*uekroLdgh&MLf)MlFtRzHQ)K-KL;<S+vLI@$!qO?c|A%4pZA%qY@h_pxu'
        'Ax;tr@kv5L2qDrUA%u`L6M<Yqh@V>|gh-2o5JI|Lzo{?@A;iApnx#cT2qDDIPKcR82$2>EAw(tSDJvm_*d4S6Y0=n_76~DQBv9w5#7G-PlyOK1xiFCy2_b~2'
        '?Fk`f3L!*VB!m!EA0dQTqqHg^(jp;*5JJ?zgb+fcMM4N6KU!VqDtU4t{hs@|MM4OX76~Clb*%;_=7rWEW`Wiq?Hn7@A|Zr0TU6%|XN#Vz5JHHwNC+WBZLbH3'
        'v`7dc(jp;*sAg5Fgb+dqkrqAKBZLq_2vLs_VjN0~gb-p^YRwheZHa1)5VL@EaBN76gji=<c|G>c%j#wQWkeA|2$2@`9U+9+m0Teqgpib1_1q^>FC;BGp-@2)'
        'LQ-2LtabW=5YnZYD=kWkgb+fy{fx^s6Rk>&XLE;iaBL)y7R^3F2qA<JLe$1YS|o%JqRt_N5Mos)A3rUgzdU>K&BOou*6v?_bN_DruztO*tHbq8|7EYgI<D70'
        '*~G(_+xm-M9rsmv4C|j1VHb+(aM!E1$3wMw-TSin`d+c!?6>Qx42NpFdC^-{o9YmIyE^Vd9m`GJ??10&vAvD;U2nIo53A;jw|~>Sj>o#%AF85v-0foBTW*h='
        '@<ng6?Y&-amto!8?he&WSf9RMu@2Qu|IKx-<Lgk|EpEfZw`{KW>o>R4--Z1?mJJ;0V|?34{e7|B#nVlN(>-m=*juf)U-p`B5jI8Kzv!KOTbIo>l<_8P%Fox^'
        '{h_xH>(hUX_t$;1Et~saSDP<-`yy^aU2S_0t?{B)Z4U8u^UrVNbycimuX&Hht<t<YZVt`672CRLi$g4XyX(7sRW!G`4u^PZq~=}X-yiSq_eF16HQ%FYuF$ma'
        '>AQy4@m<TFx?^3%=GuG9WBEEBPK~w+o2DtN<{wnIryGp%(7Op=RX4|*{#hqCSGB5MADezzG>sb<>*}UDEcQ+JY|4GpM#D+=W^nc6I_#RZeE4sR;@DjI=CEk~'
        'SKl>XnSVAM=acbtkY(9m(EPK>yYH|+)S+pTMX|lvt>fwb7xnSHo2t$3*nHRPFc?qnM_U+%Y&?jA<*dl!bX;cTU|x(?^U-R&94|vGW+9)K<1iS`irKiBmy<jW'
        '=94Uphx6fR*njBiL;ULOZO7$&m{0R!l!bB@!gQLCi{)TCA7&vR&St~GWV%}B%PcI1<5fAFmNB0X%M;9J<#G_-y=~Kx%_ul~=a`McY&sg1)A=OEQ8vh?F|0<T'
        'Q9cdB)pRn>;;NVon_C&I2Kji9#Ug}kn6D;r)qL0Y?_9^*Dt>wP&hyo%x$)`j{(YviJg!!&rZvXJBwx+*>13Ku=HtO|9!7DR4YSp3GRccLp3n1HET@y~-8&b}'
        'K!5+fUq4Lz{&#=+`47MQ?f?GQZ@>SKpIu%3@IU|h!*BlO`(OR>+yDH>tE+GS``6$8;+Nn5;-9|zw?AB6{cV=d=T}$X{r)%K{`)__`Da&G*?94$H9p(jeax2l'
        '%dc!7*Y`7P(ahDjUKH1{_~PwFhSfBm&F67B3A1e0jN3sroDXJUJ`Cgeq-nd=a+GIT)83QOyjabPW>CdZT$O`inB|kA|8})}XxmVR-Qm%Im=25KFq=(Rc{v&m'
        'i`8UO&f_Y~M)OdFavHN@IBCXna~Z2<EYBw6vKg4O;VcZZvY2Jl_XDC?Cr%Ud{_-Dvi)L6ft+>i!Ge=g<tqcak)qEMtd@!00CX<j&hh@_Nv*|KSLl(0zD#kI+'
        'hSPjH9n1&szr~MF{L>d)*D>7d;DI*HAiZCYtADs(&=%Wz5jJ6c*DN}V_*E>9Z&%{;h4-|HEKXDMe(`UXu*I9<e!83U&i?$-n(^jKKl|yvdB69A`TZB18fNkT'
        'F7zKPS@(<7XfPWMnt73Bc{ZI4=MP`otbyBQbv{;3U;paw&R3GN?|Kt<yJo{%G#6K`s(0V{er5gZziR&P{{Sd2?Ar'
    ),
    'solutions/I005/005_large_2.json': (
        'c-ri}Yi}dD5jOh$0Ovmh`n+hcc<1|9f`y?OYqJi#)*RV0N$_I-`zcv=rrBzhSYlOM+ITX^^tPm@$YQZ>ywv~wfB&Dq{cZL9vVQsgy!t<XTm80KKR<kV+}u5F'
        'U+%u`wm&vcciV3-4}Yv5SHHY|cl+g^o3AeqKQ{Pv7XsKc#1L$B9+E$N<;(W_(>;Ft^!@Si@a7-uZ`FVQ_ON??xkIx5*xY^HKEL3H5Ue)^v0O$li->PuecWvJ'
        'pZ|UTUw`|X`Gxndo&2}|<uaW2f1&gDm(qa~?YC!sKgDrp=-4yg|EPa~`8}sZpZo7AywE7Gt$aB3{!%_zX1n}_{kgRLwo%?Mowx8o@+|fK6o2f6a$y_w)1`Q)'
        'K6gxcJ1IB&e||lflyAGuxAksw|Fn7D8@>N~_{J(1{EzqVuOPnu=l;L`JpAnW>*i^_d)VGRZy&$EJZztyf10H?jM2A7Sg$0vU)En99v@!*v;SZK8-9NHUz2*b'
        '+kD-A-#zbbD`a1yA7Y9QZEUvL{rti6X7^*Wx3I1R`1$%}`?7w#yWjk=emef}@nB~E{{G@`qvm}+e?EUc-^BC#<F6z2vAf^w?!K*Get)hf_~>z@q27MA-hG{X'
        '{qQG`$sPWnDy(1qI{C`#|NFjvdO7H}WX7NU`SU-<Kf0)84vt!8%h9Wmp8W4C-`;!&TFuYLd<~_qty!zB@D_d5QgGaZd^{wXAuB~qR-nv?@r<+p9QOc<V~D#`'
        '>w>ZE%?N7EaCU}ijgrvE+IlKT_Gw1A+vTOb1Kuvzfm!X+-c$>Es-%;PdRlHqW&uK%N{;6G<{_lS5QMlax7%A*e^*pQ{Y=wpMx0@qxk5wC8g?*xf;*#{(y>nP'
        '{`eJR2x3;W!^iBN(Gs10b5yh7Gt7p}n0P*2qnpWaj?$7kt=H=b*WeQ~6i2%87$oG|R(w{?$?Wxo6l0RcOaMcS7gZ7VDqM>;y9SYADxCZ1)?RPSR*uzKvDe_>'
        'hzFC--%i}SY_^i2kkoj{n$XrOS{Fv5FyFdf0eiL4tKM{7$c1x7PdYkdCq=>KOk-~rwQ5TQb$SzOF4I=hv6F5X#yj1*{?c34n-h)BT#8=g!I4lsXSi+Bc`F@j'
        '>cz@1mo{;ox%jl;Qf{<e+AQd~2b_sh{GygLxS2tp(Y}_mAnR{E7ay-NrN(mCgSk#~*O!^qOAV-GW)*iPaAYCtY2nUHyDtleWD8hmSlUA0P;M}mJ`<g<G)3&f'
        'Rm7MXZYUsA%y}rJ)kC<QO^HEmC57cg={4iyHpJO<+Zt5QBas*5WUn@-sJP<GNgHRqj8LbT!AI-%URTMM+sRx&zCv!tnZ!bvi+xj<x9zWT*EPcniZ|r4rJHiu'
        'lAf)0(3c?#>6RSzcopX>6tx^Dnc_|k-ORbL-yXOBnvkp-bvQUyol|{p>8p9K-=0_t`tz5I&|zZZFNcRY_{kJGb-?RFbXzphCkNQ1(Y+A5okc$lp1Z-PF1;{3'
        '#Tgd5n{E6g{dejZ+@<g_Yr<zxMK40=ewH<b&}6P3p3nvo@Bpgt#R<WOS@?-(b!w6RJbav0^QY0rvHpeVQ-@m^o|sb-=tY$^gxK)l(;WP1RXJXRyAYhx2NLjv'
        'K9GPX^Z^e(^Ehvz8$4@*Q{Dj&zHo<?=N=U9u=3!+FqKU-{qWPHBGUMTZ^ncNrX3k)L@$M>42c9jF}NblPe}^jGMhh+jW30#WRr<M?|OTJ{YC(vh#Z*so{L`{'
        '3%-~D5u1n*pae*y1H=U25}0+9-Dw8J+z&rJbtsMRy)Jx|f{)x7CAxn69CYE0Dm;~_W8%;HvxI1l&z)Zi4+Qs__?fFbQxw1_bf*M9p*lt2trUD=wmujE_@W9='
        '1<^cwYq)_fBmsOPBoe_VVj?C!aOZBw0{Fz-mB6Q@Ujn{J!CR)!V{Jb?<?~436F!d!e3XKB+?a@$mz~Ea;&mpxXD;tS?1!iHngBepz{i9S+-!gmfVWccY;WAT'
        'etg0olz@jQhM&0X;iZ4)@hNv%0A4ORZk4m+cGjOQQlaPxcq;{8c*%X|`_Z#1I=T4I!gq$b@L~GVvno2d^ufdD?xq3X4^Np}9=zqMWXr>6`%;Csal~^~KG=SI'
        'Lgh=qlTo4sJ{2YM@B=r!&s02t8-+6QBOAX6;1f}<1U});ioh2s_!ItGkx~xq{3a7WbCsv(nU=zIsF;(tFdZrhcyeV+06&8+ycBo5VXmsj)DJ)1SuTz5jTAg^'
        '%{p%f^gKSH7$o4yZI2T8)V@a^{;XF><z`(!Jh3V#0Z*;UG4UN!Gw`w)-ZQm6FSUFE-m1cTWq7X(FUI?Mcb0Idm}+w#-vw2CYNr_wKJpR)!S<t1&vHuRXEFH1'
        ')oO(m3i-@+#*+koaJu+}M<s%9#oAxEp(t~5vE6YAd}<S|MDvrBLmLcxz1s-jQ$CddzSwS$z}~~m#0TA_n*gdyHvx2)ZUX2o-JHNDcH1!Vt?n_i6Zm51%ue8o'
        '9W)E<G<oJ}H_uGu`O*(hiVqK;oo0qCfKTo67QiQhA`y763opi;$PJ2k@$?CNC$;M!uy-Bsg2uqzbszyBi*D=1n8V$o>w*Bhm4Ywa1%%8xmKV86X5Q*qWG9&='
        '@QEZd6Q1pJhR}~sO<VzZN_d#~%<C#b>_?}zWk}#tn=E<ojvJ0L@jds@W$K3~4_yl2Q`;;h;EOJI2zQo=&%XG97fsCLQ>$A7@UiH&UW_@+By+O;=#*NMz$eri'
        '6P~>z!%E;2qRGT(pE%2`G*v8I(T9F`O7vOq$#C_KE&ce^;0nM~fuab$6Kg;4G!HL~PQYE>lEBYm@RpqbcK!HN0$2c^l1&Nx=yaPOqAq?+s`y^4`HmY$$9{Oq'
        '8<)VRk|YxFMGBr93h~xmljkNeB=CtO1{0niOQe2$DwYs{r;-><{1eGvVqH`MpV$?^#80}KC$Tel0{B!0j|ZRGr$2a3N#QQbjc*(NbLN8KADiDFzCLaycMOmD'
        '(erFiy!XGz)4G*sXn60HX*uTiEfeRjG%noVx+`eE)N>2n(4hx3#zI>@txzAm0^hhibRBKr$_!k=JpCxWvE+AJ#>+0KuRwVmt+KB6QaWeG`}(?ldfq-h+^=6A'
        'wojif*iz3eD%^jN_=B?9`Fvhp#;R)>%Zb4re+NLp(E(+}dXg?IXjPH|<Fvi7-0+?BLDtgzkExv?G^Q=)BQEIGx-0X_osd_{ZqJMt_Oe?)J^!}ZT~cW4X?wrH'
        'x3B-+g_TZ0tcplk=~REJh=5t?)M=`ySdgOPE*q7u!bcU6EJef<MEpvpj!-@HQHn~uY*4yt+q4c!SB0C_LFp>y(mYdml~KT4#<0E;AkE69uM|kDi1n4!Xk}Sn'
        'VU1QQ%=#DpGLCf?VQB6Qlgx!Grten$T9`qMOuo>y=(>fyb!7T(GjG+HeRqPla;)!a?PiYgsJII?X5VGZt*#~WR^xct@b_Kc+dMD(Zt>Nz{v;KuGktgB)}5gY'
        'bJyjy?QVb9J+SRQ6VLI#&?)b`8?#vgm}D-rnSD1kwkk~~m2#msW5uX|UxW-bHJKOv!G#f~5u-v0bKk{qt)1z+z^&QO=(=aEdHnnC{Av%)y6(<u_L{6170LiG'
        '$xv3)rIpf^OU>a-5~Gq=O7|Bv&lw{|MJ$>Lu!IK~U=a_HCKFdmH|*#nGDEo3G<RJZ(QIbqsN_YcP-4a-6EB=IeRmGDcc$y=f%f1$ijg6$S=U+q=B#NFqmoxj'
        'N7r@K3`r#~LWT61yAGT;3v=Je@Md9VlDW{E={u?1DrS8LewziL@7!;5az2Yup~k=OoNlvk=ESIwzL^{u8y6wt%ra!`O6f3cb3!YMQOROdE;VOKj0$OJy3Qij'
        '(oFe)XAZ5cce{rl>&Ls7hd-t#*PsmGa`8S}55Bl+?aukZ`e0Ik<V?tw>A)WbYqRq{m1Kj@)ep@Oorx~t-&|s@Zr*`7gkW;?#TuXYz~lW!1HShV3mEV@rz$b-'
        'U_dbETr$Cj<f>n$!IhF?F)_HDOtm`bhZL;K-Z|_kRAsYah$g3GBL33ZT%BllVepU<wG@ZEsft5d7;N#T7>jLjv5Y^1Fl6rwKs4B1$W^8iur0=V{EHtWX0^cR'
        '?BElCjn*L_O6A~&!9vU#M+%#Q-^ukzm4Myw$pUh%Iv(o>gI_NxL>x?4s@}VV0~He3f(^;0vO(4i2LIsbnFz?(DtF|EP$D41kX|UI>VyqLfbr;u#$N0t1ES3a'
        '#|ee53RaNcII0CZmy5-2R>!h!8F2VKSW{4<Qmj_G0Q+c@LC`%(Uo9M>6vvpOF(F12f=Y<vfO6|&HrW6Yt*S<ZA(gQ}nNaa2rqPGBY`CFhZ*Ull4LHOVML>op'
        'oNL|z&Nl0O{UQDYiYp<Y+(A|F0sN4wZrE0VvwMLXkJXr@Md3i{NZz0<mRMcRL$(zs4*mpX#|E6>zB=Z+XMnRfYfx+8|5r-I`T=MCs2{FwDoza-QD8laGZ<fs'
        '4*0#0BF9Y$rD`g+H8_;WY)T2<RH%@LfKAP)PjJkzJ7d<_h`e*y9OO*!*3=9@{e)93U{kQUxw_vU#mep(fNwpjhe}b|G(b5q$B_YHKg`y9g9BD7LB<cU^C-p<'
        'RU8UJ)yXoLG@g*TQFL(p_nH)NFtDAr!pz9ivY&7XP&!;?((Ql>8k>OX203Rct>W=R6c~?!fh>Z`uF+GK6e>z^U_bmn=Xj-7_A+k9rfMR`5oIHxf$)2a6Y3wL'
        'qWWoXDg_v@AEQ2|dZ2JvM+8&jq%uekS&2fkr-=G|GF7qP0DFN0kE~0zlEcPi)SY?X9aD)aa>v0~jNN3eMx3c8;8$F>69%BDMT3e1?Jly_wohc7!6(KeqK(fe'
        'a!}9%D5-UfN!Q>=#An=~`_1F}KT0R}Kc7FJKc5$Ro|)Ub&DZUZ&2AqJ{okLF*6Pdm`+sa+?!G^7?qBaM!9SzBJl3P5q@$2*^=<up_`%EW`({LVwb|{qhhq=F'
        'j$i+={`cK)kK2FU?KaO3_uto#`*RQPpT7lU?~VE|oz?T#&C`1Ku&vH7tiJ8GU)En99uJY78DON4SKBZD+<bj`__4X$_xJnmdGoqAC!je%CGJtbqviOi+*i+='
        '-H+Ffpk5r&c-g*SG<d)HWBqje;p6uC<x@v~K7T&{)pX=*p6Tw}`sMeD6ZH3SVyVha9qvq;eElsrsFUx9Agt7{ew}>f)W)Sz+N%E1MJ=0L4t9t-j$UPV{K~gC'
        'e|&aKw)y#(uc7p{HEXqXdNc1q3XXe_kB1~PWTmLd%Cv;hp;O1~o|Xza{MIqV-KllK*!E@wwPsB2v^y}ZQ4;!CTTcbaKFtVsyS%h_z}w|IFsohKn`%K%m2`4Z'
        'Ps`27?DP&nu1b#P`sN{wm#fYSLR^;H?JcXnD=MOXrfD@J&M?hfp&@1sdv)MYSa4@lQ##fOlWpIxuNXrRv!We7X7`Mi==7VTngyR>He|-c^XVGhOonrmmegsz'
        'UQf6NpO~RI(v8O;A>X#*vuaLeuP>w+lQd=m7-GDrim+GVTC~|UhzwKV+()<edSkY7tj>zP1_wtxm~{Sj;@)Mml?;WX#zWSGwqDV?FcO9N*7XY5tBqdurt3m3'
        'oGW_L(HT1_3NB|Fd$XujTOz2_n^1F^wn^ocS0~+EoWuM@s9Da>L>L_HUT$5j>a8};No;3|M=v1aOdLHQy-gQ*D;)ysh43(!&2gPe1Zlw)=4iW=Y|!&sI1{J%'
        'MGbs#GlM>36f9?**x&jRLA=IHA1jIo<~q$?U&2@~W1*5TR@^Ybk%g?Mg*z7jd|5bBT);xZ(iZxLQkJpwndp3_nQIrWBJ|C$V4T<+kSV5O6tevx+|FLfptiun'
        'a-#H_@p1d~Y`Sd?s^^i&i*d47o9a|th~{LovtCB1Q_SF_b$hR?q?ay~&s;#hLT<;I#6p;heN&gW?XPk(IKvByH{`OVn{wHbo~?G!mmv%3mK^nX6~{glwHzmz'
        ';!Y0T%yG5-iP}p_jA2V(&AZT**|X>{y+%)}blCxZGDR-0SvHGqizfQyT%9z!*Qw_AhOSe@?M-Gv(S)Zs(^DJnt?|?1AyQT0-se-+gwLRgUUX{Ny|Jbkoho+k'
        '16x$#0aW3Ole!su7JlMcU0$pp&Z>E<Q`GOB^;r|1m{StyMU^##*mPAoJitexJK+;oA4tFx`alAn&<9=RAJ1`~SM@RTyaNGn$~)k}7w)j~+=Id$RvtVUrn2cP'
        'wE5orpo&lUW_<-b&)Si`%AMy8i3C0|xFXF@NvY)M+2%8Ajasg3GV$kKZx2Fc-+&!C*sda}=kYtMu%3@iL<mp<B+>z50&oe;y2&mJl|h_`pB{#k#`j(qK1#ty'
        'Zj91bxA#ptgD$*Lg{KmAO#E4YmJm&!`r(1#J`+E4l_#@Ka^~tz34B6ziojc?D$-|L&nvig0=}riQ$ciJ_3QJ2F0<~n;f6#a_(V+9SGW88-0iE_eSYpr;8W5s'
        '0biuxEz{?*wjZAIc_i=&pGO2fO2IpBOvJ43?wIj<U-|g6%X`ea@t(Q9Cjn0^@G;>7HydCC;H?xq+Z%VTAD{3CCEy{7;U_M8c<JAHe9B!GfR{^-TjlJyo%Lsn'
        'R494^-b%q2UUJ|0e)O!0PA>kl@SR~Ue3*Xptcp%9eem$PyJ^7p!&By#2XDD5+4At&zEt6D9PwP054InlQ27$@WRxg@PeqA5{J>4`GZjzZMxjjn$i^=M_(YT|'
        'fls)zBJf2D{)E3)q?7|YzsbbUT;=I`rll|)D(2)ZOovJWo?O`yz|WuyFU1{in5*hB^}|oE3c7sD#5}$?s_@PWRo6bjofM?-f$Np<HgM156M9Vop4_!5flqDQ'
        '<l)acwNz@^^}`d3iW2bDq9PODF%=sx3FAG}Xz?=RC*Z9ryjO<zy6|GWpZCTIe~@Xk=J8!n#iusP@!%sbj}dG?`t&HOG=3I?Ph725SdpC1+*l$>;0LFRPdJ1k'
        '_*Sg_g&RpTCl@=Kkie(*082EV*d@oq4~D&5Zv^lupGp8<Y_m#WZ^35bgYL>x0M(VJ0J<wr0d!ZMPT&)pg_!tO_mtcTe6eG4C-BA2$pv<nKl8MkXXYV&>4zu9'
        'hlkJ3l0z22r#7hz;1fZS2)x&Y7h_K321UGh`UJj{+B6Z^n<jWcW8iL@kbsXxxAkJo;qEYYK>*%L!58lOM`oQWjNBYKZ}Bg3lgtwERFavA&-OV(=*Ooft^hnG'
        'JWPD%Z5tu>qf@&|B=D&{qC9xV4M&;yo_l6A^}~~AMg{PxU7`~3MVC8-JIlmp-&?_pCg$;})hz+|Sae%2#vEpnIoW=6O07xY6KahK&)!gCCGZK+Wa6_A%w<-Z'
        'Di*HjLq9wv`YiZlxO#`TYCn&kgDN}~D2m`avGxN`^YFsx1l;8<3H&SuZ`lc8*N;ynfCb<w*_6PKPPh3X>f*<witojm@3?Vv?1!hkaS41XNg@GXq~N)s5O3Y}'
        '1iV*;r;-><e10sE`thk)LI9phVleSfB!7u@Q3-rvR{#?~>1v+D&EN^ZlNmf7er6wD;W;IRyDT@pEcwrw`;mWaet-D-xS3p$Ja#;Lp6!YE{ug;#xAF`P?>&>B'
        'J+xZhpQ7vj2gZf_TXzNRmwIlY8#?rW##m^}rxog>SKu3$hpwXyT$zC@n5Q45H<tWP%XnFZIbwxujTBueUG1ghVaEIVx_x@yK0e&9UmmtkpDx%^&n+t4e~>8y'
        'WwZ17yu6H6w@Q{1gFXHZfP$j~%8K<QU0BfSCI!Z6dttfZJL!Y0rTHIIJ3(knTg+=*&>M1B=9N1kua^Bh<AuHK)=$sBZFZN`347Y!Z}9EwzjtA!Q_rg+QdT;}'
        't12R3Ryt*-Dk>JFsJP2UrK@gJMI=iR@dOdS(kX*f4}FxP5-%H+uF^cMgVI%?r*%-eYSA>$6kcH$Fqbi`uYyUla_OsN(kfzo6+v2A)>jv#l?t<bhrf(toi!wy'
        'JHsS%p^E7%3Q!9(h>^(`x)xoR$hVG6-(~Er8nf?8^Hz@a-3;E$F&-6np~mdHOS;vyWM0Y~FB|^8+lQOyW#1*lI@X`0LUpF^O5eIOlwt0=d$--~@4Cje-Dl!C'
        '{uesseOG%nO8}G1g*LPAqRCdJ$)r*)^k%FW74VCYp{6GDo<g`V!Zc!3C}Hlq7_PN5eHXYj`x#yLtTm5+-<@CWp;_16S<POP6{A8K045pAYPz&ix^k&GoJnF-'
        '@=EFcqUJec#HffxGXa+H00S)I0n%jRO6i6jokV5`mzw6TOCy@ij2xA`2o*}qcx2**bEfakf%eXHT|LkqoJTP-q&4e0%io+eO=48?O6lmjj+!B<<VC2EK6BTB'
        '^JZc0I~m?A%uF&DdNX||m0QKE@4#=f0Q8;vZBEW-F)Gyf_np&i_RX9a71B48BV*$tWSm)sj9n=mhHXx0MKLN_jLN0vEQwJe4Nccs#9EpuAMnhfwe@cI@MHaW'
        '_ww+^^yHdN1Grqg&(?!4u3EeEcCbE}6d*Yha%DR3hr!zHyiX<B;Pd#0E)UU}=o0?TCFbh#d+Ub~Opd--<MSSPyti+__a0&a13u?!O1Ls0mUAwd;6rlNt(6c4'
        'S4xV-#Ncu=)#@PFAqDHQcMiJ>RoU+{M3Yl85r67zuFSA^gNKZ;r8s0xRov2+!4_|dvDg|HOZAx>viAib8f-CSR})OZSdV}4W5lcuvYEjr02{4CK9tJA1vglT'
        'Ipa`aQ}9c<9;y<s8$MY;wpHh2vG)eQUs8xToUT;e_W_40B(Mcrl1*iWY#t2$!SOQ@khN9z2vI|cfGk6bp_Gc@&J6*^0?^uzy>LLZ+2BZ_+*R=kavTS?VE1yd'
        '*wN}}wo3yJpa*LT3RQ~LVwc5E+GG%PPtsRwhbYJ~=4eca5yhaAWAH=9k&oGA14y;19D)5v<%Ccnb7DI684M+RgX3Uqz)`NwVi)9i!s+H6;DocT{tSNs#g!0H'
        '@apTVtQ~UI3)?7hZZC1CrYaZ|4wR1M4N7B))%847Q*q+pFHm%Bz!~nVbH00~zRq79l9H_%^Tyc$r~S`vq`IXzHC#k-^(f3>d@VQN_achiHYJpbAht9(6vu2z'
        '3Eot<ZrC^kY-z>@;do(ZDvjfja}HaBj0xVF>Yk=Dpn}4w7O*YY+-evBh05+3kbUx~9;%BtTo|C7nB>TSupedXy}|LS#uz`t&Z7)RRB<Q<WkS)UQ`3=>9310U'
        'WePS}Y^W{OT#d-qvY&7XP(CU>hCf6dT?*>AjLb8YkO%w_CB~y<Ad{dnZRAv?q-w9okRn(d31jx(sI>!1z|T2esg=Eyo3XW;2y#U6NN6Jb-spt-hp4E2+MIDy'
        'gTsD|`Zy6}9N3=(OY5x4NDo<wVzZ~1)1(&x`3!rB1CN|bwT{EKWK^Ab-y0OYnmG=}g6t-fHR4n?0l(t1o%A1tEgDoDXnK*WwskySrS*i)MHLW{s{xG?Isqlc'
        'R#3`4I1=(1Pw0O0xc-mQ;r-9&&*#tQg`Q{T_HOfa`(v})2SlUzYE{bQ6v7JKv7=YXAH9lk|LXnC&+u*a<@^0VHZOPIpEvifJ8<#O=z@^-=zQw99pBc^habG`'
        'zHi2aHoM*SaF*iN@#{a<|GxX}ar>{k-RAk>{`>l|YR%!{y;1+AvwHrzd0Outw$(|3)wkXD%lga1;~`u$1B`V1YWwA%o3AeqKQ?!J4u0P~Z(cY2gzRCk5v`xW'
        ';9%rXt)4f#AFn+@RSTnIA=?*>G4D5jte=iQeB3_2e5&2g=g;TAn%aHMUfq3Lzx+P&tNuPtS5+CW!%a++ufI8XbxQvbgOvK!uamEw+72~JhSfj1sAZEY#|~cg'
        '(W~r^U-|atk58n@Ha{QpHI%-#X05hP@B2MS!Eq1r@sMPOtQ0j_nHEMmbn2Mh(*i_?-#Ui4JGCwt+un?z){Mzbc?YI7N<trN>!~2wry1dHmzVYqc)MH&X0=Ou'
        'Q!VJJl1?t_X}KAho!(5yRmss@-#mozBG_3$h|6-jy=C=xMMc!lG_7XD8K#*lG{mf7uZ}Sa3+{|+O2;~3vYGt#6=MiuR<y&%?4HpQoqlsvv*0t#hRm3FK3$`m'
        '$#9O+k~*!|>j~H36EhS?y73q!<l9z!R?W%m^@S8;lEzE`LyQ+y5%wxvi#EFkkzp#F`{>qQZ_HMX)mgFE;NXY{lg{5x+`DYHlA(~)c*vU2)+<^UMxrp^x?TZ$'
        'wb85IbX~}Wb45=&I%B7a*8WAT5y8!HmccS}73#&CMXl`;!KU6spUVK2bR0YwhIpo1*Q<KVjdP;Wnd8xmh&U3e=cKnyI&Y<8V7(X~=F&N?bB!P^xWpW7mo^J}'
        'ZVPAP6u+p2pEIs=+ShUxiv6vx5yWdu^|8W;V6M~L^<|9pQWh#1W5pd499hVETDWrsz?X$X#RV)hEN!80C}$Z<pNY;_n!0x3Dq_qGHx!U5=3*4m{UO}WX33zo'
        '!ozZ+^qTQ;8})3uZ4IjDk;sd2vL7A^UB}`yC&Qifl0==72Oq8Od%Y)HZYP-m`3kumXJ%NK3x`ve1MaVKgE+%6iZ|rNrJM5NlAif?(3dm|>6U!=coj!M6tx^D'
        'zv4~~-OLfT{W051ikV?cU(LJF<=nIAFukx(sz}-aelkTauZ}j0Zi^=R<gA@Ey4R^2_lB-hF78ccLeYe$IMY*w?yd3DG9^;==icX2)`ZWXie7Z8=Do3|7@c}~'
        '?*m&@;Q>_Pi<7#8dlr7;SzTThA<n9Kt5ZJko%LB0o|sb-=tY$^gxGY|R6M{(q1)#ZS06~g6Z${`p3nzfg(lB&o>yNo^SlEAaLPO2!58kZ^4x>M9abJZ7^br6'
        'E9v>({Gf_Y_-1{jLeJWfz8azD4T%IkF}NblPf4k`>DlHptD0J_Y%=lZU2hLU1?GSqIoPgptmpAN>%E?jO+*M#0wmG_Vghgp%(}@g3l&_Pho2shl*ad77d}eC'
        'M{bPLS0VUKI)g5}QH7@xbxizOf0htUpZei};64*SbCoBvB6H^IP6>QMb&9}SrFzw8ThA-)b^^Yr!c#$XU!CpqfiAPcw&8|EBKSm1)K?+={M_xU4Ss&^O5jt{'
        'F9Bbq;4RbVv9=$c@_8ii37<y<K1#tmZcN0iB=4B<dS9XXv&(zT3iY13z9#`sEbuYm12-FB1mLX{Jlh+0t{<Q92PNPkis2_NdwA*Jd3?%U7J!#aj$7sIxSjQ9'
        'i&Q9j0^Ul&7hZDT`F`}QicT*6v+$i^E_|4N^sI_bE`9Luxw~n=_rp`>mIrUSD%tYz*}hcaZ5;7jl@GQbpHTS{@MM%Ifloz=Jp8~-?=uxo;6|ZL{K&>H0{BFf'
        'D}hhAvm)?C3jTz@R-}{zJHHtv@B^_M(Fov2DfrCQ{ho(knEoJB_Y|f-C;?9{%n9IU(1n-cjyKFr0WtN%PdCO(<9j0o4_vQ=w}E>epU`U(@Z_#d34ChXCJ%qs'
        'sijiOt{<LQRFr_H78RNJj;R@VNf_^$TA!C0KLKx5;k`1v*M%43{k%6$_=8NfIgjsxDn7MQjt3ukd5mED(WggIrSY>EeBx@g!iwa4=Ef390-x~pMeqraN(A4E'
        'wZCv9Y3Af&yW<l0)E;1o<|iqKHW>DDy%E5td@2EavCS%hy#<?z54tN)0aRC>0_d(h1<+l2I)P7Y7GmOC-BWTW@WqbFoxm46Cl}aR{>;;Eo|%XAr5~OYA09qC'
        'OAc88pW37@fKLQPBJf@pUW_@B8x-;4=@a-)YSTnuZ<^o*je)yqLIOS(-PVgShr7er1p#;~1z)%e2$^-NFmjX3yv4uBPBKg26G>(!Jlp3Cp&y@`xB~E$@G$Y2'
        'w{3*jk526>k-(?+i1OeaHymZ+d+wRh)DKUd85O{%c8N;B7hUcU?kp3ZeQyOXnwZC@R<{J;W6^EB7;~6O=4AWPDYYhnPpCB}JbOclmB1&Gz#{lk2OA>$JYHsH'
        '!D8XgEa-=)W)=%R8LnEhr5~SAYZCBO94dnE#M%!$#m0-$6L440B=EBsyk+N?T|YjRUlxF;WK#k^I^E`nsEZ$yD!vzMzT<}Ju^*mt_9gJC9E=2fk%H$&TD)c5'
        '<heN#349_)!i49CDybiz3RMK)sT>It|3q$?Say}bCpH~0@sqCRN$don06vu<<iTh5*%+QvQn;&r<GYyuoVkAa$L9BkuaBF_4a{SH^gP=W@BJ_Gw8qb%jIYr)'
        'P~gugT8{aB%fz|GXAt_WyMp#hJ-5&e9eO}}{%VYc73!l`;2W2RuA>cHnSsBkZig%TPRn@N1@#pukE2!A)m}>H%y?g4w@=U8$A|m%%ft5R(*;}VxkZKh4-$V+'
        'Hanls%gb1`oK#K>_V_yh3XTpaE7p^AVL|nh6d0%Nh2@6tqz|%|=0?<xRC|KZn6{XYxS+XoS7xT2kXOqdqZu#kWw(BM{%y0nqzu{9_I`tJU;n)eE1hy-6_K*i'
        'sf|?;0khJnVpUPGAVtMpHY#0Zp(-L-iijtO_?1qTrF!V26qR_{pmbIKX&scV`ai9M(pBoFd8Y8{#(=quVSNQsnw3jmp_En;>nk|Y%Cf$)Bdt`J)j|Aa9P2Dm'
        '(cBp(nG01+U(JD9m_dw8zR<Pkx}&~zWcu!UZ`GK6H>S68tncFSW{&ZwxC=FA-&NJEt|jx%=Xlxh_g!w>JTLq1IM%WLBo(SNeK!WzouLeK*VVr5ZhzM;x$Qm^'
        '&+)&|Det>Ev{?d}WG=LsefL<lD$Ty@ENhmfmC~({6&WW-rd;ToSurZ$7a>C_8s@EtaACY`#HdhHv+owY*3R_ZcGv7RbzMr=JpO$bq_qc{T^Eft`+!!A3T4ii'
        'Wb%dTtnYrR=HM)eQOPT%%buF&j1i+E7MlfF!k-PWh(Ak{i7Tb+h;-7jAzW&jyKdNMHZyWm@*-3yG2@Ym7tWc!3mV!x({)cnd#WLdks+;F*To0TIp8ElC9jmu'
        '`Rk||l1g5L3h6U<oz8C-=DuU}&BEMwoW41rwQ^*f9GMG!v%XX0t&^tjFm|&z_npaZUO35OR48fgJ44;<X*w|~q^BuI#>Pd+II|2HyHYx++?;HTVpOsil}n9t'
        '5~D(z&8~BzwKP*6?U@6G>)r0*$NKT^<>8O%sY06uaJhJ&tp{IRwXW*zV0|ztKyoJJ%5>llgSFXtpGva9=kX6+9-=eRCH$L9%vIe3>xU3bj=osq^B#D-?{dKR'
        '9%2ClKIdvmxH2G?b1s?SLvq!Hr4R;JN{YqA;Bqq6$}QL-1?#eR4!a6f#rHBqlT$Jgf9h<moC@y-4;f)gambviuBk19E#4Gku{AE1>N7WF?+ZXQ*kZ`8CYXY;'
        '9{=LUh*=#nG=on7Hd=>#D3!YoZonoQ?~rT3L9VXVz@aJuyWx|?Pf~Su8GB!H!eK^U@0n9I)dw7^kiZsfNj8-gvUxE02glDuK-N~dFhmU{0<sJ#hEghqJ2wOv'
        '3qWf>_QC<tW`iSza#uxP$Z;Ilg5Ar-Vn?e}^DgaCJy=svs8XyJA}w~(CWD|BN6}a7x+uso=4g;N5yhaAWAH=9k&oGA14y+h8iM^u<%Ccnb7DI68Q^eu<50wH'
        'z)`Nw$rt2!!s+H6;DocT{tSNs#g!0H@amh)tQ~UI3)?7hZZC1CrYhic411P?Hz7>t&FPlnyfGffINE?h=hI{^dK|hCZ3)IymtHwL;H3ZAiBz`}Cx(kCtR6}N'
        '<7=q_zZX#CwJD)g^su2QW+=s`l;BNuABv4bz=md2CpcQzmrCFGq2MGe7D7y>GH7K$<%H8LU`w#E)er&-l->6}d+ern)deXo3{Xx?aO{5AkFfRL;8<1Ti=ScF'
        'QGO%NU=)Eep=i>nsYpo;;Nb5SDcE4Kp|(`>G$K>WezKwNNVN{bAEJIPC>S{->r5pX0Y5~xc@zs|5>#f5oTijW5n_XS0Z0Gm?5@_+_wsGVcB<wLiUXL0#=-B+'
        'O{jmE{m9yk8yfa1Y}CV4j}#8;Pl9ElPjGkv6<crt2c%S{548fI2KRf4IZb*Ikjt=_H}J@}RBJbEOGc%c_q{>x)XWKHB*bPqPb1D!6Tlgl?WF(M$Y@YypwUIH'
        '+U7}&vv*$CV*exZ6g3Gp$dnY@AStKdNW5qKpZm?@`aeq7DSSSEK7T$h^gJ`Scbl)<ADi7i3>rmMEA$~J2SZlqh9A8u;pmlt{j2vkKclwQm+$xg*u30*f8N}`'
        'Zi>b~qdQyHqa(xPhJ0H;AAaz%`@R_y+U$1Q!||41$FKib|NHK@$L+uFcAMvi`|s<=sx^m)_eTAf&g%K==4riq*j6VZR^N8pFY7N4kB2DH3@}pgtL>M6Zoa-e'
        '{Mg*>S@?bTym{S&wYTQz6vSXtNTVw~SI?W>kJpZ%s)f-(o$U)omiL=K)=$SDK5n01KGp8$^XKzlP3^wstnR+8Uw)tXRev8Rsj58J;cl$S*WVnxI+1^fK1%)S'
        '*U48-ZRr}N!0I1e)UwGXa0ie2=v8*duY7y+$7cj(o1c&Q8cJVVvsPQDH!vTh;J63*ct|osR*IUeOe<j>I(5wMX~n6-ZyiJ2omv-+ZEr?UYsTd6!UNM9C83YC'
        '^;D4T(~NMp%S(F)yj`vXv)ZM-sTTB9NhcTewA_r$PVb83s^n;{Zyv&U>FcZ@#AUhN-m?0;q9W>NnpQL74AaaN8e-P4R|iXl1$Ra@rDL5i*%1HwiZKK+E85{>'
        'cF$;uPQN*-S@0QVLuO1opRUo(WH?7@NuAc~^@MBii5ZF`-FOTV@@*?VtL9|(`a+5^Nn<8}A;ycU2zwQ-MVnoN$S@VoeRONDH)box>a5snaB#$fN#}1T?p-!p'
        '$xujYJY-F1>lLjFBT<-dU9W(>+UQkpx-R6xxuPc>ow1Xm;Buz1H;Y=eC4xG=2{o5#n^f3&b<z#Pc&A&}UwX@WbE46iOVNuwI1;Mo47W`>Z>3{Ry;vFM(k8Am'
        '7oQef%8j;5n*}}hfHQH5U(}KYH#6un+ShUxWc{t@;^Q@@)L8C%FxP4B`ZBY6sR5PDtm4iDjx1z7E!>%D_hsRbYyk@mOIzq0$_>WSWukq}+Fvx)*9@;qU+ckK'
        'X@c8@tB8;@+)y~Fn6Xh<6bRvVwp0eSbs&}tsMm~-+s<b{JO?7LRrP!<dC^YxYO|z@YuKDbcs5HqPrafCS2&$m4xuf#lb?Znh1`xa>60)Q;is;c!e8aya)!4Q'
        'Z^*SvH|5$TJ)7>JFAo^fEjje@Do&9oYB^5I$ekRznbU9k1G<+~ro)!LntY+V$!F1Fdc&Vo#k&LiWQtr~>TVX@7EScYF+FK?uTuo@4PB@9-<!;Yq6trNrl+Lf'
        'TjQrSXQYY=zR#zu37<g~z37xcd}B>9I>is)2ezof1E|6mCv^q+Ed0c?y1XhxoK^EyrxxTp>$4_2F{dQZiz;gfvFR$1d4P{Xm+vR8K9GPX^nnCCp%1#MhMwa*'
        'uUKg2c?SaEly|^`FWh0}xd(+itUP!yOl8wopY^@@K^33y&HC!Tp0y)=1z*n_5(#`_a7CJ*l2WDGv(0CgsI^?#Wa7`e-X4Ui1p+&AuwAuv&*OI%?>!%zh!CIz'
        'NTdVA1mF^wb(38ds-8IyKRsJ1jqklKe3XKZ+!&>=-1D1s23>fg3Qr~KnE12)EFqdc^}_?feI|b9Do<v4?abAk68MDb6oI!&#mCRKo>$rK1bk72r-JCdqUq-Y'
        'U1qs-!wrc<@QIkHuiX3jx!YIh{rudOz^9~N0=`JWTc*#$s}(g5Px(9&_=L|R0w1N|9XBT8<z?sbiFlm}@0rVc5c}aNy(R!pEbuYm12-FB1mLX{Jlh+0t{<Q9'
        '2PNPkis2_NdwA*Jd3?%U7J!#aj$7sIxSjQ9i&Q9j0^Ul&7hZDT`F`}QicT*6v+$i^E_|4N^sI_bE`9Luxw~n=_rp`>mIrUSD%tYz*}hcaZ5;7jl@GQbpHTS{'
        '@MM%Ifloz=Jp8~-?=uxo;6|ZL{K&>H0{BFfD}hhAvm)?C3jTz@R-}{zJHN@q&s^o{d8VZ>9V+JJElh_>0-jvi62Q-(3opeTZ<wp<G4;bwca}@zdm{x8T(i#G'
        '0X>gTC<Y05a@(T>KDF<Whd=8TQn^{z4^OPhNx)O9a!h>3)C{~VhWAXZ&r2<zfVZmfUK!r&!i({K-kl{JDyG_;$9F*$pW120gO9vKK(PJj)3cn?_*o1-akW}u'
        'g+e}ao$(}rADk{e;Zcd;Te0>RZYau}Tx@q-0-xGME7ANU<<JJhUhg&n_>@m2fG@V&Be3@{Gx0%p=_Y{c(oF!}rJDe{OE)L*iQP6#e5-rR>;%5pIkOY^Vh7Cv'
        'J58Q>+RZZ)dA{_+lj6g}XQ!DV3*b|`yan)yphyJX>%xmMCvt-#UOasQ-%0H{2<%-4yr3~~cO6K;6JdpyXuU3TDB%Iqk6*;#xjT$q5P-K*@P)hnky)n-BR5CR'
        'Tl|ac9JvHOkt1iqvt8y8`td2fBLGhc4-=nx+eV1}=+v$f34CggC=cFoqiH6-=bjl&{qW?OQ2~5vm#74M(d7=|jWhAt_g3(Np?Q32aZUi9av3D>i!OW?V?Hwn'
        'pKL!mr8Xt-3AM?DXKz@s68MDZGx6C6@-oYvjfFk6pdY{J!c$X=1)mI8Z`#t2PYI6zJT<r?_)e_-z|(BJEJgzE>Y@aG7K69!{JZPNr}FOt@RV#y;76z1{1A2V'
        'V^YQUV$FBlJV5M+r=kf7d@9K!0biuxxuG0y**ke|5=H`_NWw7T`LR&y$ERW;0eC72!^A(4dncBqCGd$&8BF}7t9cST11W${WgvO*nSJ<%=adxgs_6K#=Rare'
        'cmA>Y{o(85W^%>zm>)gQ_QZSti#)Acd4`7fUYV9-e%~^2{z~J*{ViNU`=y>+=!OnG&@&b--_ejyE7V7?z&8#4SRt8*E10Jrr8k!RPRn@N1$8(mkE8AQz7v|K'
        'O>=6-`}(?ldfq-h+^=6Awojif*iz3eD%^jN_=B?9`Fvhp#;RK}%Zb4re+NKH>2xSuEA$<J1+7X_V4SuWmK(m4KFC^{|1q@_gvPYRe8dI4T6bk$c@Xky+3lI}'
        '!d`akr{~``yG!bvJ#Ftd`1bYRyRg!!M^+IjE1lw76%jBioibS!6$?^S+-0NERd=c)lBI}vf{0(~lyRzuK1xxEmkml+X`$9Z=_)YPIw)PWbed-huP_am%NW*I'
        'fu&iw^i^VM6|ugGCao;%t83Cqg;{>YU&gV{8W_!;VUoE}#q<?5sD&BC$m9!Mi>^!XTSunvGWk}G*>@#-E64h7HgDz_kBYlcWA@#J-RfF0FO`m$4S(P5$<6b!'
        '?-FGl>rYalI@5P0aoripFn8S@-0t>wUBlb%Gw~e%3!U=5t4W(BfJx>;o7s0!W~<U<QYjaDGggcW_(jN2Q<HhmB3u|@8Zj!AF!$Zd*V>uB`}3OpjIL|$n#aHI'
        '%C+{;tn2EsX0OSLQK1X~lMH1wU0NyKc-0)vBrz&^rF4B%^PDkaRK%j0084m)0T%H9X)<x8bit8MA~S?bO>@_!8qH=#jtU{nUXBVSX1vbC3+GJVoeAxo>AE_h'
        'JvfhIWJqh)br(T%)-;Jx$t$I!_d05Zq>>k*Li)^I2ilv3x$oq8voJHsT<Fd8om6fWv%Ukr%>vMO?zcHPpT($9<KK5qx7jyyVpK@qOpc6=i;!_<88UXIbQrcd'
        'p%ulbWHBn2nzJNEg)}r>XAx^@rhLFNht}4+-NTRd<K4@{AJda-HVxo%@jhD*zPM`b&bz^QNX6w4lQ-2x3i!idZFb(Ll5Fs~`XLO~7oUTPw&YyjKVtn5g2~Yr'
        'YkYR5x??U6_})V-V8G{GO$l#@kP~D8{1FnY_C$rjm6BpHF}R#ewKxcNNWr@7ox`3&Rkgef(d3j&#Gg8wD=X~dU|h;Rc<jOcpYewdh61*@6tOinR|`cp4nDdR'
        '5YngQz*PiOFxKN=h)A&tFZT@3*bNsW;E$`C3g89{F=rg9;w(V5GJ!u#J~`}pcGyy=L<zfZ@CPM@Xnk;{>c7tej$Xi~V5=&2J2OPc1)_6cW46`sBW5TOkYg5k'
        'Q%c2e7YF3b&*3kv-Pnr;M4Jr`RKh2iG$-OfVLxrLxm3;ZW^l-^Py&?wht&zs{b)cy5yq|~BTQ8Z!{)(<1koc|kND%E0zV)fAG65@63!A=cO;b)LWSIk>GWqQ'
        'n-o&YI2<unLRAK15+vsx1pK(_V;T0XFRp}8ys2;FvTlf{dO-=Cdlk47BZUli4%_LCFQvrl?jNe5KI}&-2NyH;KblGJvE{)+Fev57*h=E;fb(g-7dZS0Cw`0$'
        'XJbiVd@VQNaq@d)wke@hlOLNJ92g{4O7Nz-a|1;K)mP3o;E)(w#@%op8Rv{aInTjcQ(Xd82GmYDxqwXx$eL<y<iP-PuD~AJ`>HuE4f}@7PH`9Z^9Bi`ZUdYL'
        'wjL=Ta5|z~B~wskjR~f~q*IfT5*r+16n+=L2J3NDs*8{SXEC-N<vsyw!KxM-{?MX=Lk)n;!P!=gf3SlCe`rjyx#Al+Q7NG!1;-W?obe0~wdA1ik1W+hjw1?3'
        'Li^zN1}98d9#7bt5QeayHfVJ4=b_q-uovSvBG^2s@{n<aP{H}MCs>`1M{|QR3Sdw-#$;TT`#@uiGaHIQS#&rs)%ky94qBj*9J|_ZWRC)aV&Go|q3%Cg1e9On'
        '0Eeu~P}1{wFRSC>sC8;YtB>-H<8R8;P@M*)JcA<{pK*fjH;?Q8D4pB?eExj?d|v2zW^V5`U$;LtyL~J)3awT-Ob#HdGECo~b9VH~y#DU}&CkGX_2v8hKQ=FS'
        '-=8=4uX}It&**B9_2^{kxEbHp&xaqp?7nZtgf_d~_Hc^g*YWE=*8jfy?Q#3ByWQsb;r{#jv1-lX;k{A+rL%hex_Mgf9=6qX_0_lC_RIRq!{Z@PH0WRav|_96'
        'mw#@)zC8Tc-0d0oefPY1-RgsGhS~e!5k1%7M%!#w&zs$k*PfuJh0%eK?F&Yi_nSY~PsblVZl7O1weIKh=ks4p>%Qi#?!K*GexJBie;+5Rs$AFM4yMW1-~78e'
        'nSY2tO8x5B$yZKogc_y6>K|RyvdLv*2cP=rRd&a(e0%f9XVGMvpO5((N?%*ER$Hex2_K~3xCi-oNHRlKikhrUD^eXgb<FN*<)_1M9YfrmS{ICMZ$?mS#^jE?'
        '1JfEMp^vroRFLe`jBvNhOM3^rU9JPO+NHgz7W7m}Cl~d!+>Fdl?<C}^<Y=yM9>RF}>#QKeWx3tnviiHCBI;+FRx{!Z)65kbV%D%%2N;C~cSbd(W1TSBMt)fL'
        'V@$lPXorv4J)<Q${pP4<!DpBanKAKvx<)sX;T)wUby~026RyE0W+;wy<1t9cx2^cBnv>b<3n|7VjhO(37%!?K>{YlHZFUVJ!&Er;(XGASn5`VEvtqBo!4VH8'
        'oxh#9ciC(uLm{d0kTs#LSF|pSL}9*ly#n@XqgTD@x{wR!ik@_I#!iZY%bCXBENa!32<r4E)Lf=*Qpx4jNjD7Roo-!!=`HKciAHBGMKAK;NT{AO+&1aFm5w#_'
        'Vr7_1o4C$gd|GfRH`*?37WCW$*2Jk=@ykWpGtFc@7^W&OYs`b2k-HfKU^#2T{??ZR;x%UVSP?@o*J*M4lEZr036<oq;^qjBEMz@H(3$M_W#OoB0Ve^Lb`owV'
        'JsC@%myoYCOYOo{gt-}RC?-@)yC`J#L%5xNkwI-Shvh`+HRI#<<k@uF8dT3Ckr(4+uQsizxaiEuTxY$cRHvB1N9*=pSIL&!NuEHyLT<;I#6p;heN&gW?XPm<'
        'H^U2xH{`OVn{wHbo~?G!mmv%3mK^nX6-PW2wHzmz;!Y0T%+a*{@!3ntlVM9=&AZTb+q38}y@F4w?AZZ+GDR-0cQ%V|izfQy44pK(*Qo^ehOScp?oDPw(S)Zs'
        '(^FUOt?|>sBT^OR-se-+gwLRgUUcf<y|JbkoeFsG16x$#0aW3Ole$%V7JlMcU0&!Q&Z>E<QxNc-^;r|1m{StyMU^##*mPA%Jitex`{WZ>A4tFx`alAn&<9<m'
        'BhPW3S1~g4yaNGn$~)k}7w)j~+=Id$RvtVUrn2cP()r%}po&lUW_`s!&)Si`s-Nc#i3C0|xFXF@NvT}v+2%9rlv=KAGV$kKZx2Ex<A5DG*scPr=kYr$xSo$q'
        'L<mp<B+>z50&oe;y2&mJl~A0ApB{Xa#`j(qK1#tyZj91b^Y=|UgD$*Lg{KmAO#E4YmJm&!`r(1#J`+E4l_#^ta^~tz34B6ziojc?3e;y?&nwn;0=}riQ$ciJ'
        '<?Qo;F0*E~;f6#a_(V+9SM&S)-0iFOeSYpr;8W5s0biuxEz{?*wjZAIc_i=&pGO2fO2IpBOvJ1W@0js=U+MX?%X`e4^PaiBCjn0^@G;>7HydCC;H?xq+Z%VT'
        'AD{3CCEy{7;U_M8c<JAHe9B!GfR{^-TjlJyo%LsnR494^-b%q2UUJ|0e)O!0PA>kl@SR~Ue3*Xptcp%9eem$PyJ^7p!&By#2XDD5+4At&zEt6D9PwP054Inl'
        'Q27$@WRxg@PeqA5{J>4`GZjzZMxjjn$i^=M_(YT|fls)zBJf2D{)E3)q?7|YzsbbUT;=I`rll|)D(2)ZOovJWo?O`yz|WuyFU1{in5*hB^}|nhmP_M%BLxp!'
        'v(DQAJ&#W)1_^j_+oJ?NweOLKKkF4zxmni_PpryGz*DPoOnk@G47@Cc_e`zNOD&&(x2o`78Q$x{i}8Nmoh2M9rrMmxcR>}O+G)mvkGw=cu>I)Mvz*fSSqwh0'
        'wOT*CJMAyzBGCF2r0_F0lt^9xKR8`{!XFgDw_@!t+(4SC8rZ>v1U|I|Sfcq!${i1ey;^Ss@F|Z_0AFmcN?`B6X5xeH!czd%g{J_z3r_)b7oJYw6MKc2_*VCj'
        '+zEWKQ*tNp#g54Zc9K8yw3}z9A${qGC&h<{&rXs<7Qm<Ws0-i|A)N@k*M%2jPUMDkyllV;d?&SMBCz*N@Iv0e-7_HpAB%45#hAn0VC;ebyp@74+~tqVI#d|B'
        'DRSQ0Uu37qCGd$9ITN1kbB555Pfc6_cuIJf_{_^TLhMJUHkC-=Q(HuN@QxdfGVwk4$Y|<^Cy$H@;8UAKCE$xLcL;ZuiO;^af)`E9<5O#M0`RfuwqA@m%oKUD'
        '{pgfhlfWm`8WWzqpTtVw6Qaq)XP=kLtTa_DT+xSqcuMqH@X2uXjxGK8)ZhxhQ-Pugz7uOd@H7uEj84E^oRh%MV(^xo0CxTOR03E4o{~)o{OEL>AEGXPOse=^'
        'toe=`N5_76${Ux!r;;QR@I?xq8w&B(U6bb~F(mMbBnA_nA4{Zud@7a@fTxleO#BncUt(QU0-x9wz{F3wnkTU{cmnuT29F1y*=JXHPD$Y|%Z=|!{&VJf<R6>g'
        'AHF_rCO0IH`O))iPrUcP$kV!&XJ~luh44?&a?G|_CeB}JT)4k=SI~Z`=N7u5Ll0<-g|>WJp+0&AzHxczI@-XM8MuOZ`cZmg$?vp`mlcvRu3gg@N2{!>y_C+G'
        '@xH!ppPsjm5BKYrhwam+3%1mAiwgHwHZ81ziTHe8M#id3CCiDy9)AZw!O;O_#d?x1ENFF;0^_v3u-x#S^g-6r{Ew-fAT*{e<|8i1Pj_WrxfAkg+3lI}!d`ak'
        'r{~``yGzQ1J#Ftd`1bYRyRgzJ=T#9YE1lX^6%jBiohnlm6$?^S+-0NERko=jlBI}vf{0(~R6(kTK1xxEmkml+WuDeS>8j7uIw)PGXqsmVudWN2%NW*Iz@%BZ'
        '^c6B`6|ug8AgwIxD+|&}g;~ABU&gV{5)#dwVUoE}#q`w#sD&BC$m9!Mi>^E5TSunvF7{T9*>|IPE64gS25;sVkBYlcWA<Go-RfF0?_`db4S(O|!_D)u?+#)e'
        '>rYalI@5QfZ`~QnFn3+O+wS&v-D2DBGw~e%3!U=5n?0K)fJx>;o7s2IWUJC-QYjaDGggcW_(jN2Q<Hg3AzT<?8Zj!AF!x<+*V>uB>*t#NjILYan#aHI#<KR%'
        'tn22lX0OSLQK1X~lMH1wU0Nw!xzrraBrz&^rF4H$^PDkaRK%j0084m)0T%H9X)<x8bi<BLA~S?bO>@_!5zS^sj!IsH3MFPdGV#JW(|6}UduO_?9%v8FqZk>|'
        'nsuG!Z_b(~F)DebbaY)u&5%^`B2-A9x$D4rvoQCa3~v@@CYcMpnZA?Ctzy=9;I~--`p*3}C+D*m6>9wZ&gnM$W=@O>>6^)sv2hVH&MZU5u9ObLHYc>A7?mtW'
        '<x+E&#Hf&lrt2(XEzOh<c;?XBdbfM{v3|UJdH7>`a?Pe8dz(v!48`YAg(2P!)(4XUBxgddOb7ljSeu>qsU#bG9yi|QAvzOX!oRu1TwUF7{Sbo5(HCoc-UE;K'
        '_6_*nLo8sx=Uhz*R|dp#&LtCkNUplI62jn0NwJt1Tu!E19Rxe1U|sgk74M;{`dx--a!MxRPo2$`8TM}QkP)^N=ZmXqTiP<%;!QCYTjOG>K6A)bUjU-P7DIM5'
        '!4!=3_!mD$%<3SU8GHh;(K_TqsT^EzgN2y0&la14U&?h$W3<U;laOKzRn`i-Z}0~tg^1(nO4WZKaI8WCTd*nk^Xl9~9t{4$0W=Yiw^jNGQA3G<JhPBPDHX?^'
        '8v=|aptU1=>41p+z@b9Hs{$5eIgV^WvB<^xWUHguE)6(>9;`t*M!MB%m&H!nWDs;u(pQUzD9I67W=x0?<)9K|@I%I-kJ)4cNVO__f&ED3gj6AOVmkF13?+Mm'
        '<6vySVXh8i7vy-t`Q{zqjI*x(41WQ|l@L(!>iev$9dgwR+bD8wFLI~mDi{<Fl#b*Lierh@{XA4tQ6BLZC^|Oa6!+CZ-`D;-i}MB*2mXJhSDYPi;{WW&m~jqp'
        'ItGV=jKW-EwE%>21AZ@}$Zb<XsR&|A@n<N<rj+1Kb?t_YL%^11)F?P!*qKV@c;uYJ#vo&Yx2C$NX+Hr_HKvTi=$y&9qKQ(KaW0|+8=P>}Nn{rWC?{q)_CM@L'
        '*?Mnqys9zA&ms<ovk`S1ib17wkf2GYrXwXeIL5Eq6mT%S3$|2qH6mNfe!?X{`KS~b{t%UP+1rkc%rljc2mBBv#-n5)W1zBa<W!}kij*AG4k!UX=Xj-7_EK)f'
        '=4v9y5yc~+jqrP`6Y3wLqWWoc#!U^VbjN*6^;qG+{v=phXH`ae$V!j@Ly9>~dV$>r2>Th}k#nimaoCoOsx$9<V@$4@<6tbvV+rtnZy!(z?6or5kV*w0O_a81'
        'P;;R1MYdYTRK__xuXItd?z@2V7)L+3i9}MUl!tI6<}=RF{pNA~AEopApU<DqpU(?D&&=)J=Ii#yX19-tMj_S;ik+N9Sb=rZSH(=<_}A~ezxWxzt-gG}|HtO#'
        '?)&rR{&f#7{ux~nvL2mK9XI3K`uXsKm)-Zxn9gRm+a69+{5pR9$NJxQzddgMb+_9*Kiq#`KUS?dJiIsRzjRj5UpG(d-NSYt7yfM2x83&3`pd)PAz(BEjAEJ9'
        '_RBvvUtb=6Z0`09{JwkMyl(mNC3^H?(U{nTX62`bUOjJiKVEx+nifU}L$)s%W!`W8SU(+q__%$3`P90f&!5kKHLd%azq<Rje))akR{edPu&Q!ihr5_2Uw`xO'
        '>ZJZ52r2ceUngHVwIOPh4y%83QOhQmjvd_UqgUA-zw+(PAD>B+ZGJxHYbbqf&01}p-uQcvg5w_K;~~imSt)9=GA)gC=+rU0rzMCEzjX|8cWPZQw!Ilatr?TM'
        '@(xUEl!QLk)>A>UPcy>ZE-&pJ@OHTl%xahRrdrTbC7oQ<({eL1JH4BbtCFL+zIh1aWw5h?5SQh4d&}zYii)V8X<E&QGfXpAXoy+EUL9l<7Tg)tl#X@6WIOrm'
        'E5;DStZ0Xi**&8rI{oITX2EBe4Vf|Ve7Z(Ali?htC3RY_*AuS6CuS&)bmK8d$hWQdteTVA>kBEyB#oH>h8QoZBJ5ST7HxJ7BEwWT_tCAr-k7Z%tFvOS!NCy^'
        'CY`^XxOdrXB|{;p@sKs4tyi=zj6`9+b-e=iYNJ=Z>AH{$=Zc<mbjD7Kg3Fo4-Yja>mI&(fCe&P}ZBo(Y)k!xD<DG6@f9Wmj&51^5E=4c$;7F*RGu$@myp@hM'
        '^<rh1OPjdPTzpz^DL2|KZ5H(01J1-Leo;#r+{~cQXkW`&koC8oi;vfsQe(O6!Ca@g>&wjQr3O?ovx++tII@uSv~Xvp-Is+!vIQ(OEN!80C^r~OpNY;_nj&`L'
        'Dq_qGHx!U5<~$VA>LJ|Dro^DOlEQML^qTQ;8{%xbZ4IjDk;sd2vR9i^R9x}pq>Zy)MyONF;G=bWud8Is?PM+>Um>^SOkyF-#lES_+xAzv>zd&O#T#<j(oMN+'
        'NzYb0=*y6WbW4tUyo&P`idv47OmQcNZsuIr{_N@{HNvo^ujXCo&g)rpnBIdYReS6JKbazz7af~Lw?z|ua)3=5-RqQNdqdZ$!uBRJp=iQWoarg<_SX1m^$)4C'
        'ZtwFcYr<zxMK3zV=-yaUj7}N4_kk^{@Bpgt#YtUlJqthatS+xM5NFlA)v3z&&ibqgPs}L^^rFfdLTtK96&~QD(53E)s}CgL34I^|Pw0cL`i<u}&nw%QdES8l'
        'IOQGi;0t$HdG0~s4l55H3{%<kRmyyCeo)0He6zj^oM-JwU+K;BhC~9N7+jI&r=(Of^lbB)#X>DtHktVIuD1uFx^2LY9BfyW)ARV9WmM0{CL#nV0TSr|F#)&)'
        'X5D0$h3Xj2!%t5gO5=O43m>K6BR59rE4=$Aok17gsKQf;Iwt<CKTC+FPyO&faG!~vxyqAS=s0tArvyHsIz`~EQW@y8t>;xtI{{x*;i(|HuYC3SK$ls#+HgZ6'
        '5qu&h>MOi`e(v^_+&({dCGaWfmw+!)@RsTGSlbUz`8*Q%gwG=aAEn?OHzr~hXm`wby|4cJ+2uWE;djqm-;;nR7WkO(ftw950`OJ}p6!i0*N;#5gA(u%#qblC'
        'J-qbqJU-<v3&6`I$E|X9+|K&5MJg0M0dJ+?3op6vd_Q_tMJE^kS@_N{7d}isdR9dzmp*v-+}$+b`{5~b%Y(OEm27$VY+tJIHja3%$_LwzPpEtecrr?qz^9@_'
        '9)94a_nC?(aHCKreq`ep0em9LmB1(5SrPam1%JX{D^kjVo!?~QXRh+}JkwH`4i$6q7N$cb0Z*=M3E*eYg_q)vH_TP_nEK(TJIkf<y^(?ku36{pfS$)E6oUjj'
        'x$RK`pW64x!=LpEsobpVhbLC$B;cu4IVQeiY6e~w!+WOI=cSfUz*|*#uMF>X;l+4A@6Hkq6;o}_<GY}WPwh10!AD*qAlQEN=~+%`{455axLU2SLLr~I&Uli*'
        '4^9`K@Tf%atyudDHxy+~F19-^flqCsm1usFa%h8LuXh^(e9EU1z!%%?5!ic}nfRc)bQ3^z=_Y{g(oF!}rJED@#BLiVzSTWub^>4QoY@I{v4duTohHvb?dF+@'
        'JYV|ZN%7&~v(wCw1@Ng|-U9eUP$UBHb>YRB6S+YVFP=Vu@1%Ae1oo~2UeFl0yACAaW6^EB7<0H=bX^dDw^HzhyMT~c$MPaK$;?|li|iz`1U`{uX2P?5&Jg<X'
        'sfjB9PYDkbpLtzHi2dl)whRe;YLg`o-f_cGCcft$x=j7><e^Ied}^De1boru4&lx+@!1zY@S=%%d}?(|06rGo){8NRnPg73ADvQb68MB#W5Tm{WLOD&LNuB9'
        '>=S31m8Ob?EBeq6Pl-MYJ{hjwv85lM8e9Q*Do_-`cVg`ap620&(FwTATN3zL4BoO6z^)&kN&pMMQ?e<6ADwRVL)68ONfqCVHQ#aL=-3ZWdE*lJRFXsjzDU7y'
        'Lm}R}Yx3MAh6Fy5#9+enV~Ny{PsI`f@Kh3miGL#bORS4Z;1jz7nD|Lo^CWf#PXM3F;PK!y`}7CTDJk4#x$$kof6iPm{A2U`!`H{n<c{GnKYE_+iTC~&d0Myf'
        '3=QwSGA+mazGdS4mBxkpTXzNRmwIlY8#?rW##m^}rxog>SKu3$hpwXyT$zC@n5Q45H<tWP%XrxZ^%W?OqgB?`UP|Z8cwb+)PtV)Ohx_%*!}jUZ1zYO5MTPqh'
        '5`R!OJD<<X%UE?SV>vO{<L>|{I69!LSWnW01+7X_V4SuWmK(m4KFC^{|1q@_gvPYRe8dI4T6bk$xfAkg+3lI}!d`akr{~``yGsgfJ#Ftd`1bYRyRgzJh*c3O'
        'E1l|36%jBiojOew6$?^S+-0NERrshPlBI}vf{0(~)DfzOK1xxEmkml+ZJX9X>8fzkIw)PmT$*PJuQCdl%NW*I0;E~F^pyf>6|ugO8m%nrE3DB<g<1c?U&gV{'
        'A`H!)VUoE}#q`~(Ukfvck;xaj7G1Znw~kETZRV{Sv+qvuR*v;ut=-Hq9u;??#_YR{xz)8~-fA2#8~(oQdz<HF-z~m6)}N$8b*Ar5+`2QAVeY!Tw%zUTx(Bx1'
        'XW}{j7dqvAcVjk70F%sxHnZ=h##W`tq*5;QW~>+$@QaY4rY7^EKe#Z$G-6aJVeY#auC+6L7q~V18D00RHIIMaonP&tS=ZfJ&0dogqe2+~CK<|Vy0lWda;Z6-'
        'Nn%v;O6mTh<~d`;sE9=~0haIp11#bJ(q!UF>4qJhL}mz=n&z%cBbv>O9F@EX6-vx_Wa5Q$rti*y_Re%&J<uMUM=>&_HS0Rd-<&l~VpQ@<>FBzSnjxv=MW~QI'
        'bJv0MW?}9-8Qv_+OfnaGGkqtOTg9yJz;Ckv^qu={PR?gBD%AM*ozrdh&72q&(l?VMW8)%ZoLPp9T`3)gZBA%KF)CS%%BAKkiBTa9P1jk(TAC>z@XVpL^=|j@'
        'WBqvd^6<y><eDvmFVQ*3U|qDO@^-x)tPdsyNX~>@nGTzVU~P8Zr;=>&dE9uHhv-an3IFC2b9MQ>^+O0IM_;V*c@I3^+c)5Q53zs&pK~=OTp19{IhRcEA-U?-'
        'N(h51CB<T5a5<T3br9^3f_2$DSG<R+Zgv@>$tjtLKXo=&X4t#ILq^zAoG-4b4vCzz#hYR*w#LO$eddPjeF2CDTMXIN1XD29<6rz3F{^`YX7CBXMjQ-ZO6A~!'
        '8!W_}eYV&X{L;9G9=i__|Cf+)#uQ)o-r)C33K56Xm8$#r!{|Z+Td*bBR9495!QdYpKZC%rRM{g$4J87y%t8*OR19}+2rw3a)_&}T1ES3aM+)VxidT^1IIsn!'
        'A{XnEtxjgUG~fVwu-JFxcdQn>EOyc+gP?nozFIp(L5?v;V?vB529+FxA2N=7%qAN^s#WC(>_;jmgbJAx)2Yv3DA^kv2V(<{a&;EFAjcC<H}3!^oOShQ_zNhm'
        'gn)uqUuR|QkgHzUMu~HKi90n_!Ju%UbR=(38cVFM=b@U469<2RqGJQja9^GCeeJ)qIBigG;Qv=@#n}Pp{m*`+TBuMKQ*h2>PfV&3z$iH2_cDs?HYJpbA~rQR'
        'l*epJ3EouKZrC^kY-&c0f&+%VsZ@?f);Vkqawd3ds*9RXb!HSs7fJ$bZZ(d8Qf2oX$Ub@057kW^E(}mk%yMKv*blSy-r#^$gN&a=91mwB>Nu2xGNEYFsrg8W'
        '4i56GHU%6FY^W{OWR1wyvY&AYP(Uh0hCf6lT?#6=jLb8Yln49}MaH9OAd{f7ZRA{~#EKLhR1YWtKPP#mSN39V#^!1w$q~gPp^fl+s}t%UqNe(3bjD2$4*N0c'
        'W2(mr2lgky(mJg&(nD6F*z76hH0cF)8(=SS;E{8wR&v;ujJh-LdxN4^GsnSLklkdqMx3iA;8$F>lm4TyMT43HZ7*`wGNv-l;d!NtiZvov16n2Y0!oUlpp<`b'
        'B;+%$(Ea9d{U4>%`=8IB&!5i=J<rVT-RA4|$7Z*Wh(-a{Dx1kMgjFfiH(+7<%I{yi|M$<}ZT02*{XaG@ci*2k_pkeJ@z3abkoD+v>bMc#*3X9@yzIVj#$-0T'
        '-S%*j;@9!(Ki2=g`|WZ2ue;sm`QiTi`mt)w;o-ee|E05f{<?Wu?;f_*KJV4H-S*4+%fsU#STqBS6#Q!Y<)53cFAqO9cYF4I-#u?$xBFmFh$<SLLa+%<%1_<B'
        'dfx1Qy!Hh3EQ}6?Y+o?Kyx;t>emef}ar^x8sdGP{KcD|<I`=hqb@y%k^83W8`ujLpRpq-5_b^Sq{^s4)3H?I=QtDT~PQG$#Gt?**R{!XtmQ5}kJGj(Gud+LS'
        '<=dM-K945b{Cv#UQ2N@Mwc0wp?e`!B$34i$Ly{S?Qq*K+S{CWhsbh9e%MTrX>loth)Vg47dozMsGbZ=s9hlZA34N@sr-EdkW`w(4UfMh0?Q$KM)h_K#wV<a;'
        'I=QH)<z{4ddM_bYB}a38^AN^MU}ps(F3auqmet=C6;VIaw3-oTm}aif5VMB8I>aa}xHGCL9qWY2R`S<Zj3J0w(GDN8dqzui`pr?zg3mA;GGpTTbd7E%!#PSz'
        '>a<?3CtQP1%upQZ#$%9>Z(H$MH7B#z7gCH#8Z!Y5F<w+f*sE|Y+Uy!chN*Dwqg#8uF<UuSXT@HFgCibHI)6KH@3PrShC))~A!|ZguV`HuiNbvAdIjv&Mz4C)'
        'bs-nd6+P+bjGYt(motsMS=6d65!C5TsJTqrq?*gClWrKsJKehe(p%P>6OGPXieBWwkx)HnxNXvTD;;a<#mX?3HgTP~__W|sZnRz6Ea<rhoQYHXqLwtcnL(e?'
        'zLv8f>u)_5AFnZ`#&Xw#xlVJ}mzmW|4X9*h6?Z0ZWFhNm;m%CEFAIlc3s`7a+Ctw@ZZMWU6P>R#MeM>=#F!awC?HeJc_^gSL%5wyi9u~8h2=!)HRIzp#MyM)'
        '8dT3Ckr(4+uQsQsxZ=x68)v<YP^Xx|N9*=pSIL&!$y`9bLT<;I#6p;heN&gW?XPmzHNy*vH{`OVn{wHbo~?G!mmv%3mK^nX73V7ywHzmz;!Y0T%(<}r+0{$x'
        'gJDZw&AZTj*R$v_y#r6G?$`l-GDR*gI5vxJizfQy0Gl+r*D1yJhOSeA?M-Gv(S)Zs(^J^(t?|>!A5taV-se-+gwLRgUUUl4y|Jbkof35K16x$#0aW3Ole*S='
        '7JlMcU0!J*&Z>E<Q<3kT^;r|1m{StyMU^##*mRXCJitex3*8e}A4tFx`alAn&<9<$8_#i`SF$nlyaNGn$~)k}7w)j~+=Id$RvtVUrn2d)lKI~Jpo&lUW_{H+'
        '&)Si`vYY1(i3C0|xFXF@NvU4w+2%6~g<7s`GV$kKZx2E>+khQ8*scnv=kYsBsGg5aL<mp<B+>z50&oe;y2&mJ)i9igpPo9D#`j(qK1#tyZj91bboWg<gD$*L'
        'g{KmAO#E4YmJm&!`r(1#J`+E4l_#^vapvky34B6ziojc?63}N`&#RVp0=}riQ$ciJ>FV==F0*L0;f6#a_(V+9S9JUQ-0ds3eSYpr;8W5s0biuxEz{?*wjZAI'
        'c_i=&pGO2fO2IpBOvEhC?wIj<U+wp^%X`eC@1D87Cjn0^@G;>7HydCC;H?xq+Z%VTAD{3CCEy{7;U_M8c<JAHe9B!GfR{^-TjlJyo%LsnR494^-b%q2UUJ|0'
        'e)O!0PA>kl@SR~Ue3*Xptcp%9eem$PyJ^7p!&By#2XDD5+4At&zEt6D9PwP054InlQ27$@WRxg@PeqA5{J>4`GZjzZMxjjn$i^=M_(YT|fls)zBJf2D{)E3)'
        'q?7|YzsbbUT;=I`rll|)D(2)ZOovJWo?O`yz|WuyFU1{in5*hB^}|nhmP_M%BLxp!v(DQAJ&#W)1_^j_+oJ?NweOLKKkF4zxmni_PpryGz*DPoOnk@G47@Cc'
        '_e`zNOD&&(x2o`78Q$x{i}8Nmoh2M9rrMmxcR>}O+G)mvkGw=cu>I)Mvz*fSSqwgLwOV0?LOyey@g#vCoGw1$QHkJNvGx~kD9W5%Y<FA&pV~w#(flOk&<4X^'
        '?=}MXluspqFSgqwu=g-C@j-X#CV=YFO#t1cn*h2?Hz)9k-8M{ot9#7s1isigvlIAY2h9RIO`dt$%`+2uzVySB;={vdr<oxO;8VN21@MWWNCe*N!izB{a)TmX'
        'JbeP+N$ola>|F=EpfPZF9Z0~(qT6~g=5V*@x*z~=rQi#90U@)F<wb6inYVft*-2&zd?LxrglGGlA@t)@6ITG95*{W#^SX)<`_ZXw84~!^CQBZ?<A$S5e9t{}'
        'nfl?$Lze>h)HX{A_@c`l!kuN}voC(&MHBP*)asT1d@Q=H7h?`H$((FII;GYm@CmiXglF%_uoC!$XfpBHC(be}O%)4Q^r0V~5`7kYGF-i5OFup}xB~E0peTax'
        '#M%!$&BF_$6L6QeB=EBsyk#eVT|YjR02Y9!WK#k^I^E`nsEZ$yD!vzMzT?Kxu^*oD#wGBnB#8ukk%H%jLcDd?<he-<349`n!G!0>5~&}biX{Z#sU!vy|3vba'
        'SQnMRCw2ue@sqCRN$d=s06vw$<H2Y4=?|V$Qn<@<<J*S+oVj55$L9BkuaBF_9m8XO^gP=W@BJ_Gv~J}Y8s2+lT8{aB%f$IBjSKg;?h4v3_1r=?bm#$%vCx)J'
        'E7V7?z&9=rT}K<ZG6PpIPd`d;Ecu<5@v;l*D^MOstE{WNl+Ky)zP@gsp0|$=_v@F3?bD|Vw$yWr3ilr*{-A7jKA)GDvFcjJa$>N@-vLl?bU<0Lo}>#4T9u^0'
        'IBhR1H+(03khL`bV`?V|jcJSdhzokP?#jG!C*;+#+cV>Zz3kRc&%bSUmlWE1+TL&Q?d!jHVWm?Lt0GcXI@O;lB4AcJb($(F7Nn@S%SNTE@KHr1OA+w|5x>%@'
        'BUBH4l%f(Z8<eivHm!rwRpF*}P`Zk_G|v=XWfU-%F|4lyNV9V3D+SUjVtpkwT3OatSfiB+v;Kv@jANZe7@9l7By*vP>AO|G7G@A5lP`2Fx^7`_9htt{%v&{P'
        '-<{yC9P7JUyP0D=D(*s!*>@Rpt82-;)i_=@{C(H=HqXnxTYPn_KS_n^Oy8Zjb!RBU+;w?vyW8J&4{W>7#B=;Fbjthg#%z`VCYcLuX5USXtxA(grCjLESTQQ#'
        '7a>DUP3A>^aAAaL#Hdih+;=ftYiIf{aBKE6y6#zP9{;{OzuH5yuDi3Ey(TM0g)#t4GL+SHX{B`KQgb+y#Hi$z()~rvbH<2K5sPL5Ea3qLSi}RQ$;6e?4LdrC'
        '%n&X$&0Uv9G@BVYDtQqql$i0z#0%$4-<<>Po$0!IpglN`Vq{2b)^(P@Icu84sN|K>(RCd)LsH3$P$7Nht^?=I!rXT<yjhr;WG?h(`c5jhido-*-(~^mJNMh1'
        'oX=uZsPXSRr`znCIWa1vZze~^#zn|DvkV!#QaTLVoY0D5RI(VAOU+plqe2>*uCs`>G*dp{nL}&q-R|MX`tk1N;g9LbHJb)-xp<$g2VY#ZcIWM2eK09Nawg=;'
        'bl?wzwb^-}O0vP{@ef@dqBGGY{F_V6)#dlr4<VQweX+*pJ@9yM-+=Eu!~zC<&efD~Wk4+FTr$Cj<f>aMAq=jR6pM+$<z%YWL9jy#)@AP;b``3+*=2|(r(`1j'
        ')Y)8_VebYH8DUFt$egM=q%DIj-V|f8H7=IwGdE=K3qUm3V#uy0n1Zn$|Ki7pSsi3EgHHf9T8Dfnm4gdzun=>`p~9x%mvTK+C15vvvVd%>&c|Z!4Sv6*5OFwN'
        'sk-k24pm5C3$`Si$_m*$82p3dXCfeLtLzb?h7ti;h7?076~mny0*nQqwI6%ofM~P9kwUqv;uYjL4s5~h<zlg;)yZs^1{^>S))W+~6syH9i=DK|An2Z?uhtGx'
        'kYmizm=Gh1K_$oFhm0d1v&jaKYE?M``;p2Cp+e@wbm}u0O7;fF!PtPKT%E-($nk{J%{#yeXI=dn{sM|CA)w&Z*I8LR<f<38QR3WQ;!aIfFen@-9myM%#uBUR'
        'd8nr1#KB*n=-7ZW+*jv(U;FPYP8-x4`2Uq!adyCY|Fa*dZYs_V7g1h4N;4Q=3l8|bj3T>D38kWlO$`p^F`H6?H`TQpHVy%sno*<RfMIVcmE)0h4qJnq3ErCO'
        'qNXyShQhfPur1i!Y8(Nj%I-Okee$Rus+%}m7@(Y(<;Z}rA7<;l!2zoV89&3$qYy{baVQ66LeZpC^N|uA9OPGR3OE|rP+O|W8j-DKKjRXhfK-YMe~3!D6jX2-'
        'nP(~~5BMR9j7QNxCP8J}$hk_16)8HX9#8^)PV!2x?8V%S&DBJbBZ@~t8{zj>C)7VgP4(00jGG!9_G8q?RF4%7>`#KFby{Vlhpa@g*;CAE(hKZ1z+U3OBj-}B'
        '<ghInb!Xo921T!Cj)SovyUA>gI9E-;uefX{{YPPo1~muTUgWA}Ol6$I^GX*LYecRFv`Xj&loVS*DgWR|$Y)%k`_1F}KT4<fKc7FJKc5$Ro|)Ub&DZUZ&2AqN'
        'jRLF{dS8=s2rDT5=#_Uzuj1>g_cuQSxYd{M_y5?u+<kxE+`sO@#XqAfLe`@bs^f-yTR$Iu@Ur{9857#<cH6^gieJaC|5*R~?zhM7zwUOM=ZE|6>&L1!hllq@'
        '{g=+_`RnFsy?fYJ+pt&PcH1xOFAtB0fYA&vQu3?qmw#@)zC8Tc-0fNTefPY1-SXp0L^X|$A=rdw<){8$J#ThDUVDPN7Dfj{wl5fE-f#X`KOKMgxP5;4)VrV0'
        'pU;0az5ANKy8E_%`F-M8{e7IUs&Zb3yO<_lfAjF_r2ZiYDfO#gCto?WA!?KktABJ+%O;nO9o*`pSJ@rE^6kwZpGlK#em>@FD1B|sT5X-)_<N9o;~wPWA;}C`'
        'DQdDZEsb>O)G@oKC5R5cbqsNLYF#k4y%|BR8I!y64oqv5gg(~RQ$ey%Gs4|2FYO)hcDWABYM1t=TF_G^om|w@ax*eJy_=A$lB2o4c?jcWu(N^?m*sYQ%j)ln'
        'im0DyTFr<vOfy$#h*`s49b^<1+!@uBj&;IhJNfG?#t_7;Xorv4J)<Q${pP4<!DpBanKAKvx<)sX;T)wUby~026RyE0W+;wy<1t9cx2^cBnv>b<3n|7VjhO(3'
        '7%!?K>{YlHZFUVJ!&Er;(XGASn5`VEvtqBo!4VH8oxh#9ciC(uLm{d0kTs#LSF|pSL}9*ly#n@XqgTD@x{wR!ik@_I#!iZY%bCXBENa!32<r4E)Lf=*Qqkqr'
        'NjD7Roo-!!=`HKciAHBGMKAK;NT{AO+&1aFm5w#_Vr7_1o4C$gd|GfRH`*?37WCW$&crExQA--!%%IO`U&~pL^|zjjkJp$|W4Y_WT&KC~%gpMf22?V$iaQfH'
        'vXJ$(aA&67mxV*J1uQfyZJ}={HyBHwiOyG=B6i^_V$2LT6p$(AJQULEA>7WU#Gtm4!g8YYn(=WP;%vHY4XWpn$cu5ZSDRB*T=C_kjk8`xs8h_~qjh_)t7OaV'
        'WG*0IA-Cg9Vj;}MzNyRG_E)*<n&Ab-8*<swO}T7I&sIC=%aDb1OOATHit`nUT8@)UaVLjv=3LnR?CK>o!my>U=3VH{>sfS|-h(Gqd+Y!|nIe}L9h*hBMH78;'
        'fK3|R>y%@AL)WRo_9io-Xu?yR=_&5^*7#}l52><l@AD~Z!e>xLFFM8O-dIzNP8quQfi0@=0IKlCNnLF{3qSF!F0VEaXVtvbsmk}x`m700%qa=<qRJXVY`RJn'
        '9^j+UrS6HV4<z6TeINl(=!35MjpsPeE8CcP-hlu(<sI<g3wKy~?m^)WD-RwFQ`z)Y%6xBrP{k*Fv%U(PXYEK|>CN+oL;{}}T#@Fdq*OEXZ1b7LLM>M|nfUXr'
        'w+ErRZNQEkY*&@j^Z1=*RL{pIA_OP_66pXj0k{Na-DH=A>KM+$Pfs06<9n|QAEn?UH%93zy!$4dK^NYr!c&PlCjP8HONgdV{qR6=pNXHj%9B~>ICFKU1U{iU'
        'Mc}Pc8R)aE=T%HQ0bf+%sUW(qeD(Q2msz;la6=*yd?F_5E4+Pv?)H`3K0kLQ@G0q+fG<+;mg)0Y+Ye9qJQDbX&m#gKrQjVmCSn$7cg%Rbum1bl<vnKMch6kk'
        'lYl1{_?Ym4n+-4m@Ky?*?TtIvk5Bl667Uek@DrCky!7upKIJY8z{@4at#WqU&ib=ODil2dZ>8W1FS+l0KYCV0Cl~)&_|7mFK1@G)Rz)Y5K6v=t-8A6);VE;='
        'gST9jY<c)>U#jpnj(D!h2iuQNsC)@{GD?)dr=mn2e&D9}nTjWHqfjP(WaAeBd?Lz~z$e^U5%?knf5KlYQp$my-(=!vuJZIe(^8lY6?5_yrb8tGPp)hU;AhZ<'
        'm*S2$%vJT6`r)TL%cb$Xk%9-VS?BG5p2sH?g9JRe?NI`s+V{xApY;l<+^p+|CsySo;HgzPCca~823{7!d#2XsrIt^?TUB_k4DWT}#dtsO&JqsQ|IgkXFDH&{'
        'cL08sE&jgcqJ;!#UL|#l!dROn@tQ5Lo$GAvyQe*S?_T7YA;?HJ>i$xxWcYRln?v{M^FuatY@6S||5-KY{h#_tvu<}k@Ag7KRa}1WZ-1Aw@B3f&cK3^}U9IjE'
        'h00~uVSLfY{a3SL@BhR^)yw@Cy?y_6*C^U?b9Ela`?&v8KSbNdx4-CXpsl8zuXj&-xc^f#RS);y+fRE`oqvY8<Nb$WFWppO&`UQ}81~Xl6^6ZZ^Mm_8@zXXP'
        '@4p!K*UWx!|GoX5*$?i&w_h}?I=@W5?AG1NjxXeu_2qYea`|+-|IRNnhh-1<f9j{ad$|7-p{SR;FNeMR-ikBt8j8B*=^xzxtgoLss5<}DLATIYb^WP>KJI>A'
        '5BuHsR-CRsqC2a4xcj27yRW-mKv;JAwY+)P7n!?VJ)3uak-3liKk*`S$Gh)5b5_;m_kU{R_Hg&77Ej0f@A!5V)%@~%KlNi7ecb=4AF}Lr_p`2XwB!AkU4Q9v'
        'arxb!{H4nt?*G(}S@v=F^{~}BG0t|p|ITmx&@D}T|Nc*1-Rj})=k>7PeQ(9-_#*S7xcuHvwY5I(|3q8sc=w%uBBSWz{!c8;j`!dBH_n!wUZ$GYU6+2i{O(UJ'
        '{Z4nkn0D<uMSc1GpL%k8xcgH<v6uUw_4fUTZk?xFj9!GUm$&-3|7CA?Uvz!}cy{^ypLzkfhr2(uHv72$`E1y4znTww|MSJ5_h0t*?a#XA==tS$e`*@<<Ni;*'
        'NYcmM*L~f6*C^EOy6d9s`XWXj_kZF=jE;BTJxeSuzyDKNqKCUb^&&>c`~Sg<zbCGX_Hq9wek!2j{V#^?Jd4h+;Pr6-r(VJ9cK6H9zx~l|D5<+%mOFm8;Xl6f'
        '2E)(IFWb$1^X5H<kLz*CpNk)O`M3VR)>!@=&hT>JuQluV_lu7AlhX6j_215};QR0E&*yyI>ViHn#B(w9`Yd{SjO74z>srIv1>Zy0H50C2pMF-~_{hI=&hu4#'
        'V803jKaa)0y}InH=X_`S+Uy<<yZi0k`f<B^FoJ#5pU-LG<tHuwFz~VC&mX_WT5ro(|KQ0!{yQNIFzAGV8|x3hZur1cWideEhMvNfXZ)STC!Lnl%-T-X({p;x'
        '@iG6vsdjc{Q~9i?skZa?^PMT|ald{z{M_u{^Fdn=ySpap*Z;q&Cc}InR_lw@lVLvnsr5y|bTZ86G_}4;5&HTnv-dqK7k%(i>x(S=`Xc3tFH%m1`5dA4Q$O$P'
        'tIXf`q+ImbHs?Mm7k$FbxlhVPALerQPU-f^C}H}(f?f6zAZIt1%RUO^+$DC|M{1l~vdcbL<J_;(@$)ar_f_n|4`Dd_!F2pG?`$!by{mqEF^As1%<`S1#YOMJ'
        'e(p1K*}Iva+c7VDPw;aqcG+8NpIxzTUuE{rj(OReF`qkHc6?Xk`TL&!%ig~C?0tFJyZ8=s`k(wNryk5@?}^)fFsBaYi{8BU{IUO{_klfsX6iQhzjG+R?7cD1'
        'UI87y%sbD_%igK++@{&_tJLqDW{TdvN+>_%%bePp9pC6Lyfa}=d;2P<7V~9q40rB>x$F(x&Ym+adY`qkpa09=^XvR*cF}uhojo-by?vEa2SCR!bL!NbEhYoK'
        '<<i-4X3^VMSxyFe|Dv<^%(S<!(p#FT!bePiRrrtz@bs6NPX>C2onc<ctg81O%@@6C#M#G8e_v(!Az$UxGVAtb=I`7ym%Zn}`48rzw;nh@oX>mvGAB>7i+-2?'
        '>{m?}y?vGCWT0PNAEwQm{3^>2`6?%8=8Jye{OrYi*>8rQy_h?GnRiYzm;I*lxy$UbU-&(H0bKTbzh}QVzwGU+oO=E*`#s&WXR}#vU*+U%*58*Y<{$E9X48-P'
        'GR0(|Uxq#V1+95+UuD_bS9$Mow&?AvoIGeQ`d!5KYCbgs{y)F8w%+fz&+Gfu<M!9LzqwW{Zo+I?m*ui3Ls`#S*Y3*VrYNiFq6&-Iv|6@~j`$C&qFBz#a#1ge'
        's$3rb!`bp?KAX;Gi}=6GdcJJE`F&B|RMm7jFY97jE?@8X_-FfWqL*P_hiNF6%hr~d)i?3JX0zF1T9wse)_T{<P~FVxdNHr3^J=zSOj}n6LvgdHirKQ9&Ei81'
        't<TM_Z|2kGVlkb^e>y9ctz)>H-IQS&@3yXIu{f<yhb-!wqAsWPw20r$Y+kqi+w5jpmURg8Y5b1Ea@PKWi)vbw@qgogj`!L6MYicpxd@?{7qeK0x;5a2*-f=5'
        '7xAAJ^>Q9sA6^rmsk(}fBL3$PtJeDU*!bY5MF{nxn#X5zR<|B~86QOz=C9S9E{pl{_)d%E%{2Z`eEO#I5G&hy@hIMFRmbn5SjMkd)pe`hv-qus<LCd(hw-{J'
        '!n{~c<MR|(T`R4`ddH`=j*o6x7xCY>elNQWH?Qlhnpa=f)S|uMs+)PSn8rIT;&WKGt{lc?JfAP;(`hxI$3@Uu#i6`e#^-&$oGzy!e%03JM#P7)sDH4eVr}M&'
        'AN{v*Q!mSDd>W=j6`$kQZ(`T6;ETA~%2|lpt(dj{Tl^QHp4C+qmtFhKtcv1h*?JVknd@!#y54@YQNuLu;#n0})ikcfdfs|-o>SjyIgdpx>nbjt`0Y+xTjT5F'
        'pA~V_#I6zlZ>y=yikrCW|NS@??Qb>ijM+Rs%Vk{5VOqAI#`qBCvt``Bi?V3_f^Uf5YBh_?aXGE)s+_jobfcKxRAoI~#(ol?u=r?-b{m_;npE-Giftfv$kxxL'
        '-^BhDw^|jym-y|rp2rYZRT1wt-tVG}-J$h99JA^s)IZqcu>jTU(_ED0G(KUiCprGN_~7Frp2rRs*FpW}D^3?b+K#7|PJEKT_R<iajrffgb!)HA<MUC!?zlyW'
        '3#8S?;y;Wnx~^k;TgKu|TdTZ^yCbfP*c|J!Di*D;cyh0vT2?2QPHYdMJlf=~3%9S!e0qFXy;;fgxI7l|geYInoT~i~m*vrsbNsDVi<{Yx9%Fp2;uHJtFIb<u'
        't(NiY#Zty)^ZFH+tzVFzmGP{ePva)8=kY12%XW{8u#By9`TAhu%6s$O6i4g0Y9Dc-n8rgP)@}Ow{k9){Tx#=a>>F_>$C?%$HgepE-*36Gt<Gajt9T^E37}rg'
        '&%M)Av%xn@{5xaNU30&F8R$3n{n?-W`GfxaoxQzpHoNC$|C)x5!qsG1y!jP`Nj$6H(sJ?5Un;^Y{Y(BG-6pqBcmLTuuAUCf-PfPKjsJ7><{;~%-%UOKHhx<l'
        '{`?1z`={pk3pM-w?$6(&`1>*cy8g%N=lk9NtoF@ed-t@yZ+$m^{^9HY`}1FY_X~gbi%vGXUw^xA9-GzAyZ!3W+&7!Y=5F=a{Nv5vTi@TW4x8p-z2EK*tIaRX'
        '=D)w**YdBwu-_be@mC%GjI*tO^VffRO|r-T<*zrA`TG3*`rFg%H?zC_ulQYUpPR35#~lZgI80SlF`t#;ua-aAH2cTx&)dy9K9u|I&yU-O|2(ew<bRv}ZngV$'
        '`}lf~ucbV!)(`Q49{uV{>$#ZRZsTKpS^c(eep~Mc{QY8o_Gf=i`_Dlg{Mn!FUw`gA$p35TT&<t}vAy5E&ScN=_WJglH{EMrMETdh`}S9k|2f$mC4~Pt{_j7%'
        '`TK6W?Y7%)yY05yZoBQa+dbYszWMjRefzUutAD=B_-eCzdU!m1n^@l5{Ps%_LI}AI393N|A;bwn`js~P{cqAD>8-2iJcNvKFWb3<5JCt^BQ2V02q8pYC4>-N'
        'ln`l=5JJd!Cl(VFu~P`K=83dO2qA<Jv!WUjLdX!EBuI;d5JHF?K?os)xVA`4P=t^ScAO4CtOP;`8Ce&-;<V^AA%qY@oUm$02+>JCO-7y;^=d*0A%qZO{wE~2'
        'v`7dcgb>rL8WKW?v`7dc<Qk?~Gcd7Q2qA<>i^N<(h#g0Wl}QNEC5W_02q8{e^&!?6A%qZVkq|-%Aw=d?4MK>tNC+Xs)JKS&LP#2G-ma7u2}!BX__P;72qA<J'
        'iBeirJwgb{?c8)Cs~90f*CNuQv`7dcPIf{FA%r+{rA0yr$?bHLF$pmT5@O90X^{{@Nbvm-LI@$wcWIFjLI@#}yBZQgbP{Qi5JHG+i-cI2gjn-LS|r3LXb?gO'
        'A%qZ<m9$6*A;kGhtQJBDA<`mAdO|Qo5MtUVgb+fAv`7dc#3yJFLI@#5S|o%J;`$>|F+zxLL!?EuB7_jrh-#!%G0&+Q5<-ZyNC+XsOm4O(gb+f~ON-t|g%Cmr'
        'A%x`l8W$nbqO?c|A%qY@q(wrcMUq=5)GY}igb+dqkroLdgb+dqA+BQ*X^{{@2qDCzN(dp+qFNC`h(w?oDOJpKs)mFRA}ta^2qA>XeX2nSkroLdgk1B~X9^{D'
        '3L(}!kroLdgb-p5B!m!sRazv35JCtcgh(+&T2wtk2pR7b5i*{I%v6LBq8}1zk?2mkB_V_mLI@!}Ov2J4A%qaGt7KL&&#4*`LWpaNgb<R?jAwQwgb?BcA<`lt'
        'gb?!pA%qY@q(wrmf4UB)bV9t#4IzXOA}y*OA%sY0gb=%u5R$`Q9(h{SKM5g3&m@Ep{h1JHkq|-%A%qYjs}gCE5JCtcroNOOyO~_&36T~FA%vKY2(eQLvF7bc'
        'X^{{@h|`u>V;%(|);y6GRgVxt%oXb6b$g<Qgpe%ykF-b#A%vJTh#C??bP{Qi5JCtc5)&bW5NVMRLWpER2qA<xPo+gdK50J&b21@>n7dSi5R#rqi-ZtD2q6+2'
        'A;eym76~CF<4G*2j}=7-A%sYagb*ULNHK&ELI{x-2_b|KLI}zJRYCP3(jw8*^jJa&A%qY@2A_nbMM4N6URO~uLWpidNOEb>9wCGfeU%VGbWuX2MM4N6gb+fA'
        '#7(3{V($||QrdAk0I?DXA!KA-R9Ym2=(--M`dCqf5JHIGTO@=KqOTG{h%QQqYm0;sLWoI~5JHH)DlHO12qA=+0|_BSS|o%Jv!X{z2qA<JX^{{@h>WRX#EMcM'
        'LhNN}QU4@_5IvI+LiA@sq(wrU0z}0;7b->wv6npxD@s}<_K0c_lI4!m0f?1A2qDrUA!b)X2qA<JLPkHCON)dMLcFe`VuTRgh7f6y5JCtcCTEj8A%sYa#JTAl'
        'Cxj3}2qDBzq7p&~Azq0hgb+epTO@=KLWo>U2qEOd(&F*Wc66NFZXeeBm(|muxm&IGo5SSG+b}6x5<-Y6pAbTb6NJc?u0)bvyNb?3$Qbvsol6KIgpf4SqN#=u'
        'LiANa2+>6ekroLdgp7A$F+mYKg%E3=NQ;CJLI^P{sv#kS4ADt~v`7dcgvb$u5JHG+i^K#)2+3f_=>Wt^AcT;Sb<rzMi%t_l2qDA?tA>OSo#fMG<Y`f_CWH_|'
        '2qETwLUK!sgb+dqG0mzWA%sYagb+fmVVX4q6RU*~LWs0T%oT*#afDczgb-bVNQ;CJ;<QyCVvP|(2$2>EA%qY@WM0)Egh-2o5JF6SgxD#Bq_O7hN@<ahl=_TM'
        'dm)4nLI{y4rA5^vgpl0MO((L75khn=A}vabgb?CnCxj3}h%;AOB!rOMPB$5o5OW|Q);y6G2_b|8-wz>#5aN8776~DQ5F)v&At6L3kroLdgt)dyh?Pl*HBY2P'
        'LVSV-A%qY@2r*eni-ZtDoWI0sA%qYjEs~@s1XBbdrhP&PA%sYagb+e}f(9Xk5JIFyLI@$QKN1xqgy=RzT2w1S2r-SQMoJa)oT?!qgh-2o5JJr4W_v;iAtb%D'
        '=zUZOA%qY@NS?285h5*0i-ZtD2q8pTBt%*yxphL_k`O`&A%qZVkq|-%A%qa(Iwp}82_b|KLQJZJ5F#zA6(NL31geoz#XP5KNC+X)A|ZqjLWta_8iWvOkq|=2'
        'HBWt}P-3SLV$Bn2kq|-%A?83r2+>!iMM4N6gb+fA6hov%)gy$E@lFvT<5|c|MF=7KA(0k|?xb51LI@#*5YodWEG-g32=Tf~W)<_Csv#kSxVA_LA^FUBW>-Q8'
        'Ax;n?EfPWqF%J+z2q8pTB;@+1>tISJ#Jk)OLI@$!qUsSsh;&8>u`3B7Iqc<;r$zmf5JL1!LI}~H36T~FA%qY@2qCg6kroLdgb-rtOX;zj$yJ^ZX^{{@i0OzB'
        'JB1Ky-ma7u2_b|yZHYDJQ4nIy6KPTP2qDB=p*~)>Cu&Ft$)f*Ai-ZtDh)IK}At6L3kroLdgb*Sz5kd%&76~DQNEU<;LWuKJS|sF?_G2(76GDi&OEm}~>4~&R'
        '2qA<JBEb<t>}6?@5JEDZ#De-*QG^geh_pxuAu@{;LkJ;+5NVMRLI@#*knCR-R39QO5<N|iC4>+{2q9$fNmyDWgb?C&6%`|d=r)8Tmlo|2LI}}U2_ZxmB}7^z'
        'gb+dqA%sZWL|P>FJ|QHf9j5~jD}fL~M%G28MM8+K>yfID6-5Xkg!sKhLI@%HDj|gEqJ+4%NC+W>m{bWNgy^f%A|ZqjLWnt#5JIFyLI^P{dZdI9LI{x-2_b~Y'
        'm?}oBDD@%4UX~X1PeKUMGYKI?e<nm)B*ZB|RLpasVuTQT*`u(cq(x$ns0JZf?l>KQSP6s>A}tbPb|r)mLI@#b^pm-?NC+Xs>nbWn2+?f_kroLdgb-qKHpvr0'
        'h_pzYo6d1U2qA<JLi{8uA%qa(l_)|8A;h&sLI@#*$i;*ZLOv`l9^X8=@yF3W{QdavOb(moVZGn(CSTs18I#*>{0}dyeY4p;H~W|P7v5ygx8IH1ZoBQa+irjF'
        'c2E!Xaog>Y><9bt%5Jy9O*^dY_IJ&G_1yfj-P|{;&F<;p@$hY8aq)~0LR`imgb?BcA$f`)wIqXe6`hBWG45qMmk>e-A!(#VQw<@6=&OVfqKgtDEfPWq8Slhm'
        'f+BVbA=W&R76~DQ5MowTLqZ4{qLTz^kq|-%ks}Bpgb>#ji3y4jlEIGC0f?1A2q7cuqF0<2ohF13LWmPq4GAGS$*0N4)1qEY2qA<JLd^e!<dzl*A%qZOnpHzW'
        '2$2>EA%tARG;0PXRtq775NVN^D+saU2(dB=A-V*S76~E5X{$cO8Y6@dA}ta^2qA>XysAM6kroLdgqZpWu~P_1W6j%@(jp-#^%<Y`LI@#*5F$}Zi>gNmA-SEK'
        'PGl7$gy>pCT9g(EA;if}2qA<JXRfqJ2qC$hZZakz=0HNMc_J+mLI?@IA3_Kr#Q82Q5<&<eL~>U{LWoWxEfPWqacz+hE0Yjwo=A&?_yi3?2qA<JVzQDJ2_b|y'
        'e~HyX2q8pTBuP&QrU*hz`-Bie2$2>EA%yq@4MGSZgh-2o5JFskBq~M-(QSyds8)m!Vj5A6lq%*qRYO7ukroLdgqX?A_Jj~ZNP20}`=}5?2qA=!JYVA?L|T*<'
        '2_b|KLWs0Th_py@>x8-`A%qY@2qDrUA%qY@2qDCEOd>53LI@#*m{bWNL|RlULI{xvR3oK|c}~@k5JIFyLI@#*5V=n^2qDrUA%u`?p88Co#7-f^nkUjCA%qY@'
        '%z=auqOVGegb+dqA%qYqhDeL5M+hO~ogzZUvyhpJ5JL1rA}x}!cc-9R5<&<egvhGo8lDSjkq|<NlRdMFc}~@k5JFsAB!rNBW<0YiA%qYo2$2>EA%vI*2qA<J'
        'A}tb<#_w91(h2b{H-r#Eh_pxuAw)VOgxHmYkkRkuk*7udlMq7mOhO3Jp9zr`2_b|KLI@$UDv=fmA%qZO>PzXdo5@w45NVMRLWt>z5IcnsYu>Ju76~DQIBkhF'
        '=1~x0%@b)+^#~!vT%kT*w<l^y2+5-VNQ;CJLWoI&s39RlCy^EjA%qYjF%d!tkroLdgh&>I5JHIaR9YnDllEgUClf-5xl1(&A?b;<NC+W>5F)`5LhNN}kq|;M'
        'p2ULsSW$!!LWs0T2q7|y6hjChgb-<w5JCtcgpllC6;vN0Et0f*n!ZN}A%qYj;Sy<)5JHHPUBw6?M7JT*qCG+gA!ZLk2+>6ekroLdgb+dqAw=Sq774NU39;jJ'
        '0AeK&LP%0wR9Ym2=(--M`dCqf5JHIGTO@=KqOTG{h%QQqYm0;sLWoI~5JHH)DlHO12qA=+0|_BSS|o%Jv!X{z2qA<JX^{{@h>WRX#EMcMLhNN}QU4@_5IvI+'
        'LiA@sq(wrU0z}0;7b->wv6npxD@s}<_K0c_lI4!m0f?1A2qDrUA(u=DrU*g^A%qaG7ZGWZ5JHHPUBw6?M7JT*A|ZqjLWrNfCWH`akq|$LN(do@5JF6P(jp;*'
        '5JJpCgb+fcMM4N6gb=xy5JK`wi^n(H(Q$ISeOT{bR!@iKZnfTT4wEl$!=!9U2qC6?LI@#F5F%T;5=naPDmo7#W8BMjE+K>vLefZ!rW!&B(N_r}L>DDQS|o%J'
        'GTw>B1V!u=LaccrEfPWqA;hexhJ+9@L?;Q-A|ZqjB1aHH2qCU55)%|5B!eBN0}v~L5JE=QMXxw5I!y>6gb*jJ8WKWul24P7r$xP*5JCtcgqZ&c$t^7sLI@$m'
        'G^>V$5F#xSLI}BrY1Rx(tQJBDA<`l-R}f;y5n^Q$LUaitEfPYA(^h?mHAV;_L|P<-5JCu%c~yfDA}ta^2r=~$Vy6(2#+tV)rA0zg>N7s=g%CmrAw;5-7FCZB'
        'LUKDdoyaOi2+_5Ov?whSLWq-{5JCtc&Rl7c5JGZ0-DFHc%z=bh^F&%Cgb)&ZKZFoMi1S@qB!mz`h~%z@gb<xXS|o%J;@To1Rwg0VJdqX&@d+A)5JCtc#AGEc'
        '5<&=Z{t~N&5JHHwNRplqOc8{b_6Z?`5F#xSLJ08*8iWu+2$2>EA%wX8NK}jvqT3K@QLP9e#5AHBDOJpKs)mFRA}ta^2r-kJ?Fk`-ko3}`_fa8)5JCtcdA`O)'
        'h_omz5<&<egb-<w5NVO*)(Le>LI@#*5JIFyLI@#*5JHISm_%A6gb+dqF{u(lh_t9ygb*STs76W^^PH+7A%sYagb+dqA#$H;5JIFyLI@$(JoTAEiJd}-HBY2P'
        'LI@#*m;(tRL|>H_2_b|KLI@#J43QR9j}St}J4J+yXCX5cA%y6ML|P<c?@mFtB!mz`2$5CEH9Qy6A|ZqjCwpcU^PH+7A%wWLNC+YM%y?#3LI@#F5F#xSLI^Pr'
        '5JCtcL|P;yjo-C2r4!;^ZU`ZS5NVMRLWp!m2(c>(A*0{RBTtL^Cn1FBnS>CcKNBJ?5<&<egb+exRU$1CLI@$m)R)p@H<PP8A<`ltgb>paA$AHO*1TOQEfPWq'
        'aoQ4V%%dR0nkUkt>JdVSxk7!sZco&Z5RygzkroLdgb<SkQA0wAP9iN5LI@#5Vj_ePA}ta^2$3uZA%qa;skBJQC+){zP9}s9bC+rmLedjykq|-%Aw+^BgxJf{'
        'A|ZriJc$MMv7!hegb-<w5JF@YDTWY22qDrUA%qY@2qD?ODyTk0S|n-rG<}Z{LI@#5!X?roA%qYoyNVG)h;BoqMSFx0Ld+h75Tc6`A}ta^2qA<JLWsmIEfQky'
        '6Jp2d0K`flgpj1VsI*83(RDpi^|7J|A%qaWw@3&fL|-L@5M7iI*A@vOgb<S|A%qZpRazv35JCts2NFVvv`7dcW<`&b5JCtc(jp;*5E)a&h!v$igxJf{qW(z;'
        'A$leugy_$NNQ;Cx1&E4yE>w&VVlR6XR+O|z>=D%<B+DJA0}v~L5JIFyLN1vQOc8_-LI@#VFCx++A%qYoyNVG)h;BoqMM4N6gb+V{O$Z^<A|ZYfl@LM*A%vLp'
        'q(wpqA%vKP2qA<>i-ZtD2qAJYA%x_W7LRWp-T33^AO3#)cP58T^RV7;catwa6|H-p+-~E4cv<b6&F;C`zr?@rCVRg9Zrpa;ZMWTa`#raVdbsVj{p@y<^}P7|'
        'Z-tw7SlR9Gn*Hjz`DMGgZ&sV#)5GK8+r;AH86kwYj6nz?#0f(36hCT7ydeuA_OhKz2qA=!<kF(4h7dyZRYC~SMG27>2_b}xcVaO?5j%wtYo17pgb+dqF)OMe'
        'A%qOkNrJRU2qA>X5rhyzh--_)1VsqRV8`hI#7ZE9kdbxKD^80}6G8|f#0jg0gb<zN(`4jnQLiS15JCtc=6^zRON)dMLI^R<sv#kSNQ;CJLat$&H3Ji?g%CoB'
        'v`EYqgxGO}Seb+nU4lr9gb?DiRUcxF5kd%&76~DQ5JF^L)gXjOi-ZtDOnrpdDTJi4=Iu&pk&u-7j8A(Zgb+dqktn4_)gy$E+|ErWvWgKxbS)w+N{fUL;$$a;'
        '5JHGES6U>5klao;8IurmAR*Q~kroLdgaqFYA%qa(e3uppA%qYjxvL=|L?@9J2_b~Iwn&JTNr*L1q(wq}f(9Xk5JCtsSxJk85JH^4#A+dg5F#y-q$dPZ1R<t<'
        'LI@#*NQ;CJLVSV-A%qY@q(wpqA+A3X6(fY`Hbh!fD?$h{ji^RS74w{`At8iFi-ZtD%;aW!LI@!wy|n0kR0tu25JE_vuW=C~ElP`o5JCtcL|P<7S|qu3Lfw)O'
        'LI@#*5NVMRLI@#*5aK!}kroLdgb+eZs)P_CEvgkEgh&Lcky6Dxr)o$DA<`ltgb+fA+@~6Z5NVMRLdZ2weWp-irx0Sz6KT=zQw>50Ax<Jf><eQ3NQ;CJLI@#*'
        '5GjU8i>gNmA>*AQLdLU@nTilX^g|*o65UC+B!mz`2qC10NmyDWgb?C&mCP#UIaNbK2ytzZ5JK{q@yxD-5JH?FL|P<-5Mmx6gb+fAv`EPHPuIbePKbB8A%qY@'
        'q(#*ugb?YB5MoynLUP#4BTtL^Cn1FBnS>CcKNBJ?5<&<egb+exRU$1CLI@$m)R)p@H<PP8A<`ltgb>paA$AHO*1TOQEfPWqaoQ4V%%dR0nkUkt>JdVSxk7!s'
        'Zco&Z5RygzkroLdgb<SkQA0wAP9iN5LI@#5Vj_ePA}ta^2$3uZA%qa;skBJQC+){zP9}s9bC+rmLedjykq|-%Aw+^BgxJf{A|ZriJc$MMv7!hegb-<w5JF@Y'
        'DTWY22qDrUA%qY@2qD?ODyTk0S|oa!9!m%zgb+f=;FGYlNC+Xs>nbWn2+?f_NiHqgBZLs5uM$FtE=q{BNC+W>5JCu%xQVn#?0rH=N;^&mAXWk)gp90<N{fUL'
        'UDqR3A1jIwLJ0ADi-ZtD^i@I#(M1VyZBc(9gb?B+BE-H>4ML<vLI@#*5IKSnLZn4P2r(;qq=XPc2$2>EA%w`7Dn_g*^&!MwmKOC-LI}|_2_Zy(CPZ2!#3?{j'
        '%yXe)gb;h#qp+f+MPiSr1|eDQI30jk34{<LEfQjOC4>+{2q9$jlex4=2qDDlDk??@(QOEk76~DQ5MpvR$rD0|v`Czr&T&ErA%qY@{3I$Ngb?DDC_)G!#I;32'
        '2qA>X#e@(-J}fOB-)u+6$?f)Gy?<Ff9h$q<dcQeLzPt^SvLzvenDPlBgg8NnZ0SlQ>9woqJcNvKFWb3<5JCt^BQ2V02q8pYC4>-Nln`l=5JJd!Cl(VFu~P`K'
        '=83dO2qA<Jv!WUjLdX!EBuI;d5JHF?K?os)xVA`4P=t^ScAO4CtOP;`8Ce&-;<V^AA%qY@oUm$02+>JCO-7y;^=d*0A%qZO{wE~2v`7dcgb>rL8WKW?v`7dc'
        '<Qk?~Gcd7Q2qA<>i^N<(h#g0Wl}QNEC5W_02q8{e^&!?6A%qZVkq|-%Aw=d?4MK>tNC+Xs)JKS&LP#2G-ma7u2}!BX__P;72qA<JiBeirJwgb{?c8)Cs~90f'
        '*CNuQv`7dcPIf{FA%r+{rA0yr$?bHLF$pmT5@O90X^{{@Nbvm-LI@$wcWIFjLI@#}yBZQgbP{Qi5JHG+i-cI2gjn-LS|r3LXb?gOA%qZ<m9$6*A;kGhtQJBD'
        'A<`mAdO|Qo5MtUVgb+fAv`7dc#3yJFLI@#5S|o%J;`$>|F+zxLL!?EuB7_jrh-#!%G0&+Q5<-ZyNC+XsOm4O(gb+f~ON-t|g%CmrA%x`l8W$nbqO?c|A%qY@'
        'q(wrcMUq=5)GY}igb+dqkroLdgb+dqA+BQ*X^{{@2qDCzN(dp+qFNC`h(w?oDOJpKs)mFRA}ta^2qA>XeX2nSkroLdgk1B~X9^{D3L(}!krwSf)gXir;v^!('
        'z980*v`7dcgb+dqkz$CnsCtADGTtd7WIPL*sR$uNKP1v3(VcWlLI@#*5JGyGgr!A72q9iq$*f|YQ#B-n5Z4w7Atav}&+JMFA;bwnq(wpqA?5)>2qA<>i-cVN'
        'bRA6Tgm{-5LI@#5T2wtk2$9YRA$BDpB!|5`^0cUb5<-ZcNeChOGa=F<A%qY@2q8pPCDI}xgb+eZeJMS5Gr7tWA}ta^2r(TIVy6&d&D)jIA|Zqjr!BF@JPJar'
        'c_J;U9wCI7E7Zs9_CyT{AzAbvX^{{@2r+38H6(=SB+?=wgb+d`CPD}y(jp;*5XpiNLI`o5N{fVi(tZr)WI_lrcc}&;Bt4N92_b|KLL@jsh`lT=5<*DElUPt6'
        'D~b?82$2>EAw*`8VhACG5F#xSLI@#*5R(0?g6c!0MWUzav4jvp2qA<FJ_$>Ugb+f!uA*Xu5Z#85<kF%&LI@%HDj|gEqJ&6`gb+dqA%qZ#n@Eeq-Y0~lwBvLD'
        'VkHnl$jG{=v`7fibv;t`v7!hegb=^CNC+WBUnPVPU6c^l7WD^02q8`)LhK9GAVgXugb+dqks}BpL|P<-5VN93N(do@5NVMRLWqp1V#JD4A42S9X;J?qgb+QG'
        '5JL24LZn4PoB~9}JQpfP2(gzv3M)!lB=(4E5R&DN(*cN;KnNkyA|Ym1LI@#*5JE;jnM;d=5JJ4JqGE&)-G&fpkq|-%Atq;&JRyWgi^RF<94CYjLI@$mPofe+'
        '2q9jHB7_h^Tw5fB5JHGtOb8+5!_wmM&7&KC9R0)JkN?i(uxTFF`|WP><)>Ne-Y2))_#a+Y`)0FyZuT$nFTBZ~Z@(M2-FDmUTyKX@{`czd`*+)Ix7|+ib}QVp'
        '!^&=d*X&o%%`e-{eY4u^o*o_#-zF9p&j=yJWeh?HAx;pIr}$AzGFVs9c?cQfUbb@yA%qZ;Mp`u05JHH)N(dpkC?V1!A%u|ePAn!UVy6&d%@b*n5JCtcW<@n5'
        'gpeURNstx^A%qY)f)GLoacz;9pa>xu>^L2OSP6s>GO{ju#c9!LLI@#*IAPV05TcWOnv6Ux>eYl0LI@$m{7*=3X^{{@2qC6fH6(-(X^{{@$Tdu}W?*8q5JCu%'
        '7Kyon5Ic?#E0YkSOAu+15JH@`>O-tCLI@$!A|ZqjLWs<(8iWvOkq|<NsgDplg^)DXyj>|R5|UD%@o6uF5JCtc5~Z}LdV~;?+qvmPRxv_|u0^CpX^{{@oa}@U'
        'LI`o@N{fULlH2JfV-jKxB*dC0(jp;*kl_0vgb+fU@6sY6gb+d`cQqu0=p@o2A%qau774L339;shv`C0g&>(~mLI@!yD`}AsLWuL1SS^GQLZn5K^n_rFAjGs!'
        '2qA<JX^{{@h)>WUgb+fAv`7dc#Pvs_VuTRghDeKQMF=6L5!FbkVxChqB!m!Ykq|<NncQqo2qA=|mlnN`3L%6LLI}z8H7-J=MQM=`LI@#*NQ;C>izK&Bs9O?3'
        '2qA<JA}ta^2qA<JLR`lr(jp;*5JHGal@LOtMYSS?5Q#uFQmUBeR1FCsL|P<-5JCu%`&5GvA}ta^2)X8|&lF1R6hf?dA}ta^2qDBANC+YNs<cQ5A%qY@2$5ol'
        'w5WQ75Hj8=B4j)ZnW+dNL_Z|bBGH|6OF{@Cgb+e{n1rQ8LI@#VSIMkmo>Mg>gb>#j2_Yn(8PDuW2qDA?LZn4P2qESHLI@#*NQ;DA|8yNp>4bQf8$t*nL|Rlm'
        'LI{!02qAVQAtZ;rJo2=te-c87o=FHH`ZFQYA|ZqjLI@#5RwdFRA%qY@OnoUmb~Cxk6Cy1VLI^P(5n`thV$Iu?(jp;*5T`A%#yko_ta&0WsvaSPm@CxB>-Izq'
        '2_aeZA8C;gLI^Qw5H%!(=p@o2A%qY@Bql-#A<`ltgb>Ms5JCuXo=S^^eA0dl=43($F?Xp3AtXJK76~DQ5JDt4LWsRAEfPXV#*<i39~C2n5Mtht76~E5sU*b^'
        'LI@#5S|o%JLI@!w`&R|khe(S=Pt#)wA%qY@2pN15mKF&igm_&=#Rws~4I#;;MSFx0LiANa2+>6ekroLdgb+dqArd!{7Ky!22uW$j=>Wt^AcT;Sbx~=N5JH?U'
        'W_uMQgb?DjGQYP-2q8pYC4>-Nln~bz2_b|KlPV#E5PelzB!mz`2r&l|LWs0T2qDB&tYU-^LYyhmA|Zqjr<;lqD@uI`v6rPq{gV(v^h`ns(Vq#C771|*5Eb)W'
        's2Cx{UiK)gC~1+{BdS42mOD-dAXWk)gh-2om|Y1Wgb+dq8U17~EfPWq@w$qN5khnuLZn4P2qA=+oK5nC5F#xS=caR<5JCtcgb+W8N(do@cqNJuLI`nfkq|-%'
        'A#yPxgpdzQi^n(H(Q$ISeOT{bR!@iKZnfTT4wEl$!=!9U2qC6?LI@#F5F%T;5=naPDmo7#W8BMjE+K>vLefZ!rW!&B(N_r}L>DDQS|o%JGTw>B1V!u=Laccr'
        'EfPWqA;hexhJ+9@L?;Q-A|ZqjB1aHH2qCU55)%|5B!eBN0}v~L5JE=QMXxw5I!y>6gb*jJ8WKWul24P7r$xP*5JCtcgqZ&c$t^7sLI@$mG^>V$5F#xSLI}Br'
        'Y1Rx(tQJBDA<`l-R}f;y5n^Q$LUaitEfPYA(^h?mHAV;_L|P<-5JCu%c~yfDA}ta^2r=~$Vy6(2#+tV)rA0zg>N7s=g%CmrAw;5-7FCZBLUKDdoyaOi2+_5O'
        'v?whSLWq-{5JCtc&Rl7c5JGZ0-DFHc%z=bh^F&%Cgb)&ZKZFoMi1S@qB!mz`h~%z@gb<xXS|o%J;@To1Rwg0VJdqX&@d+A)5JCtc#AGEc5<&=Z{t~N&5JHHw'
        'NRplqOc8{b_6Z?`5F#xSLJ08*8iWu+2$2>EA%wX8NK}jvqT3K@QLP9e#5AHBDOJpKs)mFRA}ta^2r-kJ?Fk`-ko3}`_fa8)5JCtcdA`O)h_omz5<&<egb-<w'
        '5NVO*)(Le>LI@#*5JIFyLI@#*5JHISm_%A6gb+dqF{u(lh_t9ygb*STs76W^^PH+7A%sYagb+dqA#$H;5JIFyLI@$(JoTAEiJd}-HBY2PLI@#*m;(tRL|>H_'
        '2_b|KLI@#J43QR9j}St}J4J+yXCX5cA%y6ML|P=elWs`}A%qY@NDq^+v`7dc#Oo@VRm^j$hJ+B}+9Dx@<TK-$T?rwCI6;WCNC+XsJU|E`gb-<wkn5kWgDIU5'
        '?{Y&3A%sYasz(SR(itJdt|Wxyu$M=k7WGd;2+=bMAw+*BL|P<-5JCtcgvhEyS|o%JLWrp^rN?e2S9wCDMM4N6rXxb^6hf?dyHZ*tgb?DiCDxcnL5MX^q(#*u'
        'gb;Iu`gq-*s39RFi~b`m5<&<eCJmy7gb<xXS|o%JLWsmf2q8pTB!mzmSr9@9A<k22k&sW?kHMTw2qES!)gXkVC(<Gzgb+fA1V;$5m!(BQ2+4R73+kg{gb+f^'
        '8`2^nggBL?7(xgkgh-2o5JCtcgk=A!p!yJLk?3i9EFpvtLI@#)Pr}k7A%qaGtEd<uM7JR%xwL4H5JHH)N(dpkC?V1!A%qY@2q8q`Cek9Y_X!~>?KmBPSP6s>'
        'GO{izEfPYA^TlkhVuTPvyjJG-76~DQ=&OVfqKgvZ+9Dx@5Moj#gb<>yN{fULLI@$|Ktc$S76~DQn2J@55JHGEMOq|;5aM)GF=9oj4<Yulw5Wd)LWrJ82qF42'
        'A<`ltP647~o(mNtgxJd-g%u?&5_?272+4BC=>Wt^AcPQUkr1;hA%qY@2qB}N%%w#_2q9iqQ87Y@ZbOK)NC+W>5R<b>o)AK$MdI9ajuS!%A%qa(Cs7F@gb=Sp'
        '5kd$dt}PNm2q8o+CWH|3VQKOB=FyEmj{f2A$A4#X*fbC8{dPC`@>AKm_sQ)x{)d;<zS-=aoBd1t3vaUL+waD0x3BqjP!G4Qcekwv^>Ev5x5w2_TH&T0R(AWl'
        'X1{uFe%WsBo7HCb^zeB2HnF&PMhGD;V-P|Jae|OM#gAH&!McjhL&zBSvYkr^A%u`L(xRz`5JL1-LI}}C36T~FA%u)~VlhDxJB1Kyo=A&?5JCtsE2<$OgbdM1'
        'g0x5oA%w^ggb+fAYm3ALMF`1Y$LRpXN+5)gk#*54PK!<xLI@$m39E*L5S`@HWaMd4uO@^LLI@$|e?oFgi-ZtD2r<p7At8iFi-ZtDu3?%r0~4!-5JHHwNX!+4'
        '*l~ndnS>Bsf=G*m5aP5|A7YIWLI{x-2_b|KLS$amAcRPZgb+eZeT3L4gru?N?Mi8pkd*q2PkSMR5JCu%D5XW!BZQFL&P^w>iV;F|Eg~&Si-Zv3WG93WLWnb0'
        'S|o&!+)g(clMr(tA=W&R76~DQ1m6!Kgb?C<mlg>jgb*URt05soCy^EjA%wWLNQjk5h&4~7MM8Xn1|ftHLI^QgNsELKLY%+EY9WLWA}x}nCj?UjA*Ovo2qA<>'
        'i-ZtDe1Zlcgb+fcMM4N6u0IkLBZTNSL|RlULI^R9s76W^^PH+7A%sYagb+f^<Ys$92q7fBwCH_Q2qA<JLP(ykaS<XdN{fULLI@#5S|mhTB)N4$-I5SO2qA<J'
        'X^{{@2qA<J;yNag76~DQ5JF6<gb*SvsudxGNCc{pQpG%{YDfqn(jp;*5JHIDry7J1X^{{@$Td%Wrch$15Ms>}X^{{@2qES`LI}}UrA0yrA%qY@h!jJlMb#sO'
        'knv6tA>&!dOhpJG`XP}PiSDFZ5<&<egb>ohBrGiwLJ0A?N@f-FoT?!qgt)dy2qF2*cxG2Z2q8`oA}ta^2r&;3LI@#5S|sH9r|V!!C&atl5JCtc(xU1SLWp!m'
        '2(c>(Avx^jk*7udlMq7mOhO3Jp9zr`3DIK-A%qY@#ydxu*`!562qA=c^~_`U?5I2;(jp;*5YrJMb_yZZyj>|RsvaSPm<I?+X^q(_#LiV8A}ta^2r*ZvnCDat'
        '2_gEAv`7dcgb+zb4GAGSiL^)vA%qZf4k3gPX^{{@h-5(sA%r+jrA0!ne?JCuG9iSRyHtY^lAcJ5gb+dqArc%R#9o#b2_YooNi3+36-5Xkgh-2o5F)ckF@z98'
        '2$2>EA%qY@2+96cLG>ZhBGJ?ISV9OPgb+dopM<4FLI@#VS5YxSh;Bnja%s^XA%qZpl@LO7Q9`6eLI@#*5JHH=O{7I)?-N2&+HpDnu@VR&WMo}bS|o(%x*n<e'
        'SW$!!LWtj6B!m#6uM$FtE=q`Ni-ZtDh)I<YLWsU9EfPWqA%vI%2_ZyUB!m#NqDM*yA%qZVkq|<NjHzP8ic%j!>}6?D|0IMEJ(CbZ^k+h(MM9hcM8!N8Dn<yg'
        'mpuwAN?IiLh-wg$<&M(<h?PJHA<`ltW>-Q8A%qY@Mn9QLi-ZtDysn~Rgb>|^5NVMRLI@!yXOlc3gh-3Tx#=7ygb+dqA;eFj5<&<eUWp=v5JFsAB!mz`h+Iqv'
        'A>_l-;_=OPbe!C7AJ+Sq)zhK5Tdnt-!{p1`FezISLWn7!5JHF(gvgezM3P>+iq1pG827TBO9&x^kTlYwsfG|j^i@I#(M1W776~DQjCW!&K@mHJ5Nn=Di-ZtD'
        '2r(<FAt8he(Mf`|NC+W>$Pt7PLWpaN!~{hM$zaFn0K`flgpiSS(JM}iP7^{1A;bx*hJ+BE<kMv2X;H5xgb+dqA?ANVa!ZSZ5JCts&8i_Ggh-2o5JIkDnl%Fx'
        'tA!9kh_pz|6@=Jvgjkt`5M6>ui-Zv3v{fHsjS)f!kroLdgb+exUezFkNQ;CJLQH*x*eQghvF7bcX_1hW`ixI|A%qY@2$3kIMb#sOklfBqC$fqWLUb)6ElP`o'
        '5aMJfgb+fAGgn$9gpk}$HyM)<b08tsJdqX&A%q0q4<UpQ;(V7D2_b|KBDt#}Aw(yU76~DQxVA`$l}U&-Pozace1Zlcgb+dqF<D8Agb+fUzr<=Ggb*SvlB6dD'
        'Qv@NVeL@H!gh-2o5JG%{1|ftHLZn4P2qCUN5)~ta=r%-JR4YOVF^#B3N)_{*sv#kSNQ;CJLd@i5dqM~yB)zogeN+e`gb+eVp09BcA}vabgb+dqAw*gvL|P=d'
        'bwb^e5JCtcgb-<w5JCtcgb?C7CXp5iA%qY@Osa$sA}y*FA%sW-s*zH~Jf~_%2qDrUA%qY@h}@?dgb-<w5JJc`Pkp9PVy6&d%@b*n5JCtc=0HLS(O0EKLI@#*'
        '5JHF)L!?F3BZQFgP7xvFS;$O92qF3*krs*Wq+1d~2qA<J(!(SyEfPWq@w!T874w{`At8jgwnzve`OJ7`S3(FOP7oq35<&<u4-i5KAw*gv<oc)UU`i*%yW9{$'
        '2qDs<>JdVSbVdlVD+wVv?B$WCMg5ZyLi9{R2+^MjkroNjV+kRI5JJW~N155AMM4N6gn0GLWB2T+JR#B|A%qaq5g~R8A=bQIDJ`lVA%vI*2uW#;*(t=%RUaZP'
        '5<&<uSE!ihR1FCs`j50o2qA<JNk<I{Av%e)NC+W>5OWS8gb-<w5JHG#K?os)I8UWTLau*526HkYgqXWjgAkIQNQ;CJLI@!e93jMBmKF&iB;!desE-vz2qA<>'
        'i-Zs&vq&+75JCu%76~DQ5JCva{#8NsA<`nz)AU$E2qA<JLI$6NrA0yrAzoKeF+zxLLr8LI(H<d$5Pg*pLUd6=q(wpqA%qY@h{R2#MPlz0LQ>jsIsmZ}2q9!-'
        'T~t~mgy^~+srpz^gb+fA-&-Vv5TdUVLWnL(h--_45JHGal@LORzA7yeLI@#*m;(tRL|P<-5VN93N(do@5NVMRLWqp1V#JD4A42S9X;J?qgb+QG5JL24LZn4P'
        'oB~9}JQpfP2(gzv3M)!lB=(4E5R&DN(*cN;KnNkyA|Ym1LI@#*5JE;jnM;d=5JJ4JqGE&)-G&fpkq|-%Atq;&JRyWgi^RF<94CYjLI@$mPofe+2q9jHB7_h^'
        'Tw5fB5JHGtOb8+5!_wmM&7&KC9R0)JkN?i(uxTFF`|WP><)^B3?~~hY{0}dyeY4p;H~W|P7v5ygx8F_I+u?8h-k;lUyY2Qz-PXU<OMTsT+ikZ$;C3tAw8P47'
        'f7k3+&&@B}&3&`l?4BMT58oyh7taVG#AOUZ2q8`olBf7lOEOqj(Rm0N<6gFN2_b|Kl15rI)eu66zDfuox+o#iA|Zs3@lGrzC}O7&V$Bn2kq|-%A!bE2B!rM5'
        'I!TZg2_b|KIf4*E2ytzZn4kzD8SFS6fLIBH5HhkZdc|qcX+j7ggg9Z<kPxDie430rE$Y>T5JCtc#QaZ4ZfTJaLI@$ISv4et5NVMRLdZ2tvu0powGcuGkrs)$'
        'f)G275G#`qqDv5Ikq|<hw(3KyF+vC-(jp;*5JHH|s~Ut5X^{{@h^dbdJB5%m*1TOQEfSJapYdrggb+dqArhsusCtADlH0lIL{>3Eh^|GXMQM=`LY(Y`5JCuX'
        '=1Pl%5R%*JCSwv}4kW~yC(<GzgplC-A%qY@obS>iA%qY@BzH9=gy<yFA|Zqj*A@w}G6}KfiL^+FPtYKQ5JCtcCM#)?5JHIamsl-?5JIFylJtaNiXg<aPY5A|'
        '5NVMRLWob$AcPP?h_pxuA;k4ZqGE&)-G)euYDEYkrV-UhsbZc}H6(-(X^{{@h?(4MPY5A|q?Z=Gj|w4#5JCva^EEC)q(y0w5JCtcgh-2oNQ)%5PN-WFLI@#*'
        '5F#xSLI@#*5JFtXB+?=wgb+fANtF;nq(!wNgb;~9HBzdW=Tr>|Aw*gvgb+dqk^5AG5F#xSLI}C$sm~Nj>=Z(*c_J+mLI@$m97qTu`l_@@2qA<JLI{y!h_tAB'
        'gb*^`DI#P%3z?}1Aw)kU(jw8FbW1`AA%qY@dYFWzMM4N6URTMiVxChqB!m#x76~CFpBc~WN(dpu2|}brLI@$|0YV5Ngh-2oT>o?(OzDJpmm5L|Aw*hKJwgbP'
        '&IloPB_Sk-y*%=?sDBbdh@MFZA^I~R(jp;*5JCtcL{=rzA|ZqjLQH)rJ$5s>$`c|j5<&<u9T8%u5Ms^SmC_<1gb=4KvBo?KLaccrEvg<NgqSPT$Lsb)4GAGx'
        '^dD)F5JCtsX%ICegy<yFA|ZqjLL??a2qDrUA%qagf)GLoah^(xgnZI|4CZ7)2r+l51|cLpkroLdgb+d`I6{cMEG-g3NXC;`P#-Ib5JCu%76~ClW|3kDA%qYj'
        'EfPWqA%qZ;{i}lNL!?Ebr|GeT5JCtcgbY3jON)dMLcFe`VuTRghLGgaqCG+gA^IvIgy^D#NQ;CJLI@#*5Q&>ei^Se1grv0NbO2%{5JJevx~Q~B2+?&tQuVQ-'
        '2qA<Jzqd#TAw*v#gb-bn5Z4w7A%qZ<Dj|dreN|c{gb+dqF$WSth_pxuA!bF7ln_D)A<`ltgb*21#fTN9K7`oI(xU!J2qAhVA%y79gh-2oI0cA`c`j6p5MnQT'
        '6jqe9NbC{SASBBjrvnfxfe=EZMMBK3gb+dqA%u*6GM5$!A%u8cMa2jqx(y-HA|ZqjLQKvkc|r)07KwAyIZg;6gb+fApF|~u5JJ2XMF=5;xVA_LA%qaQm=Hq9'
        'ho!~io9*a0x!pdj_b;obLvy!U?>C3Zm$zY3wj_iQQ$8Vt5GM$cEnSHuy>=CyhmbMuWjmJ;LI@#gq(xH=A%y6wgb<>O5+W@ULI@e}#A1RXb_yZZJdqX&A%qZO'
        'R#Zbm2pOW21Zj~FLI{x~2qA<J*A|HhiV%{)j?)2%l|Tp~BkQ79oEDuXgb+fA6IKlgAv(#Y$;i{9UQGxggb+f^|Age076~DQ5Mr8DLqZ6V76~DQT*EYL1}0Vu'
        'A%qZVk(et8vEvA_G6^BN1d$dAA;f8`KExU$gb*Sv5<&<egvh+AK?so+2_b}-`UtU82uWkj+m+HHAu074pY}osA%qYjQA&%dM+hOgotsW%6(fY`T0~lu76~E5'
        '$xa9%gb-)0v`7dcxt(q@CL!iPLaccrEfPWq3BDgf2qDDzE-ey52q8prS3^RGP9iN5LI`nfkq|4B5Nn=Di-h<D4MGSZgb-q~k`@UeggAeR)j|j%L|P<CPY9+6'
        'LQMOF5JCu%76~DQ_yi3?2qA<>i-ZtDTz@1gMhMYuh_t9ygb-pHQH_);<~dbELI{x-2_b}-$<6kJ5JE_LY0>+r5JCtcgpfR6<03>_lokmggb+fAv`C1wNOJ3h'
        'x+Nim5JCtc(jp;*5JCtc#C1#}EfPWqA%vJz2_ZyUR4YOVkqA^HrHXk@)sPTEq(wpqA%qaQPc;Z3(jp;*kZYd$OrgY1A;g*|(jp;*5JJp>gb<>yN{fULLI@#*'
        '5GjU8i>gNmA>*AQLdLU@nTilX^g|*o65UC+B!mz`2qC10NmyDWgb?C&mCP#UIaNbK2ytzZ5JK{q@yxD-5JH?FL|P<-5Mmx6gb+fAv`EPHPuIbePKbB8A%qY@'
        'q(#*ugb?YB5MoynLUP#4BTtL^Cn1FBnS>CcKNBJ?5<&<egb+exRU$1CLI@$m)R)p@H<PP8A<`ltgb>paA$AHO*1TOQEfPWqaoQ4V%%dR0nkUkt>JdVSxk7!s'
        'Zco&Z5RygzkroLdgb<SkQA0wAP9iN5LI@#5Vj_ePA}ta^2$3uZA%qa;skBJQC+){zP9}s9bC+rmLedjykq|-%Aw+^BgxJf{A|ZriJc$MMv7!hegb-<w5JF@Y'
        'DTWY22qDrUA%qY@2qD?ODyTk0S|oa!9!m%zgb+f=;FGYlNC+Xs>nbWn2+?f_NiHqgBZLs5uM$FtE=q{BNC+W>5JCu%xQVn#?0rH=N;^&mAXWk)gp90<N{fUL'
        'UDqR3A1jIwLJ0ADi-ZtD^i@I#(M1VyZIKW{2r;P=LI}}UrA0yrA%qZfAR&ZEi-ZtjR`f^-A%qYjEfPWqkug<_SW)Ujh`lT=>Ys!VqGu99i2h87v`C0kfT)<~'
        'Ld6In_OeG|MM;aq9#IWKvfObx0I?DXAw*gv#Oz84A%qY@$ml0?X^{{@h}TtAj1Z#R5F#xSLI@$m<ZO~Bgb-<wI5(Z+gb+dqA%yrzR6+<L#4AyR5JHG+i-ZtD'
        '2$72kA%uKbT0FjabmNbsfB5_H-<cdX&BJ=X-A%syG;iJe<aQhX!^>*lY<ADh{w4l}H`(*;cjLC(ZoBQa+irKi9n{0~qke9CzQ2FF6>i#LWw*a;_N(XSm+j`h'
        'S#5St508g$6N`&ygb?B~1|ftHCkV+?{HP@vtgGlegp6@7+qr}gLI_DCEt+ZwAw*v#gb-bn5NVMRLdbY0784Y)QwXu<iL^)vA%qaKq8buH$Pk?*NQ;CJLWmqe'
        '2qA>Hwn$7+gpdq&oDM*&1VRWISr@(HwCFS;gb+fUuxdyM(Mdi{MxGY+YC;Ghgb-r>CnUGDNC+W>5Ywz05<-ZyNC+Y18m3t@FtJ()A%sYa#9Tp$9Y=_jNeIy;'
        'h_pxuAx>NMA=Vfngb-<w5JCtcMCMfuLWs0T2qDDOM~Iz5NE&P2u9OxDNvY5Hv=>4MA%qZ#Qd(3!LI}z2+;k$V7$HR0BGRI?NC+WLc0vdtggA4hMM4P4?R1kd'
        '2{8u}V$Bn2kq|;i@cj@%2qDgQX^{{@2qBWY8WKWu5^0eTLWpaNgjkt`So1_$B*Z6Z5JCtcgb<UJv`7dc#Q96C7D5Oi(jrNELNG-TV%jH!5JHHwNC+XsCuk5t'
        '2q8pTB!m#+`Xf;>LWpidq(!wNgb>q+YNS*#&#4*`LWs0T2qDBwZnh_c5JJ*Ri{3|t5JCtcgyi`e7a`K3v`7dcgb+fcMM9)Sl3OR#EeRon5JCu%76~DQ5JCtc'
        'u458ukq|-%A;hFg2qDs<TK!*pceCTjRsI2ZkHkG#UQd!Lm+f*5H^H7p)^XLT?jmm6_+utblm)OM;zLMm5h7#(3nauEA#R3Aav79+rf1wk#D@83S3S}n>F*~!'
        'ZrAH`-t+!kGu?y`A`z%Ymn!BxRYO7ukroLdgb+gHKGh(ENQ;CJLLTzeX9^{D3L(}!kroLdgb-p5B!m!sRazv35JCtcgh(+&T2wtk2sz&=BJJ@kWTqm75dDxy'
        'i$r(QEeRon5JCuf1Cy|{NC+Xs=PEs`nD<l-2_eM2MM4Pa&x~hwC4>;-1R>HQA%qa~03n1BLZn4P9{zNln$ijJQ*H<$gb-;_^#~zEIwOSGm4uK!?Bz30i~1)a'
        'gy@-s5TZX5A}ta^2qA<JLS$7UEfPWqA;i?zrE52nt2`mnA|Zqj(-9$d3L)0KT`4URLI`o%5^Ky=5Ms>}X;JkEA;esvK0dc6YDfs_MgNf&2_b|KlLk>kLWoWx'
        'EfPWqAw*&#gb*Sv5<&=(EC?Zl5a+41NXUEIkEuDC5JJpdszC_po=A&?5JCtc5*#7KUX~UKA*9EXSgJl&6d{BVA}ta^h|D6z5JCtcL|P<-5JCtcr1zf+st=JC'
        'iJqp%5<&<egb?!9Ct+!k5JHI0RaA@+qT3MCxwL4H5JHH)N(dpkC?V1!A%qY@2q8q`Cek9Y_X#0g+HpDnu@VR&<jlILv`7fibzQ0YSW$!!LWqC2NC+WBUnPVP'
        'U6c^_76~DQ5R)n)gb;mIS|o%JLI^Pj5<-ZyNC+WjMOR7)A%qZVkq|<NjHzP8ic%j!>}6?D|0IMEJ(CbZ^k+h(MM9hcM8&)pDn<ygmtBPwB`p$rL^TNM<&M(<'
        'h?PJHA<`ltW>-Q8A%qY@&VDkN76~DQ_*_NB2qC%+A<`ltgb+eZ&L(+62$2?vbJICa2qA<JLWsYKN(do@_#}!DLI`nhkq|-%A#yPxgphZZ7Ed4EkB-AdvkKdr'
        '`C%8UdDxb_;p5lCq-;qDA*Osn2q8`oB3rr>N#1Bz(Rm0t$GvRl5<&<eq#J3`R6__M`YIuW=%R#3i-ZtD&Ua!lK@mHJ5Nn=Di-ZtD2r(<FAt8jkjZTtEi-ZtD'
        'h#Wx(A%wWMNK8<KkRI$f9e`K~gb;FOUGxE`MW+cNgb?C{RYO9EPV(O5%+sP?O$Z@`5JJrVg!C;f5<&<e#5Ajhgb*Sv5<&=h2-B<?m{=`@5JIFyVy+;>jw8g%'
        'B!uV^L|P<-5T~vB5NnJOLWs0T2qA<JBJ-*SAw*gvgb-rtBg9T2q#JAAu9OxD=~AEZ+g=DEgb+d`N@-E`2qC0z=cW@`#Rws~7LgXEMM4O1vJ*lGA;g(0EfPXV'
        '-%d9flMr(tA=W&R76~DQq+Smpgb?C<mlg>jgb*URt05soCy^EjA%wWMNQjk5h&4~7MMC@r4MGSZgb-q~k`@UeggAeR)j|j%L|P=Bo)AnCgqZdTA%qYjEfPWq'
        '@f$P<A%qYjEfPWqasQF17$HQrA=08+5kiP*L^ZlpG4H7w5<-ZyNC+XsOm4O(gb+fymlpjT6+#Fhgb>ot&$tMY7Ntc(2qA<JA}takEt0-<Lfw)OLI@#*5NVMR'
        'LI@#*5aK>2kroLdgb+eZs)P_CEvgkEgh&Lc(WQ!cPt}kRLZn4P2qA<Jxlc6+A<`ltgph|k^_fD6okEB;Pozac2qA=+0|_BSUzHXKA%qY@2q97okrq{t5JJv('
        'ib#7r3z?}1Aw)kU(jw8FbW1`AA%qY@-oPX*EfPWq@wrORD&{>^LqZ5~Z;=o}`ZMF1T?rwCI6;WCNC+XsJU|E`gb-<wkcU5Ar>1m5{FEC)2q8pTR6Rlnk<JJq'
        'b|oRC4}1B{)1v-K2qAhVA%y79gh-2o5JCtcgb-PkNQ;CJLI^SSb?Ms8<SI{yv`7dc#B@Z6okEB;Z&yl-gb+fUw!|896@*yxL|RlmLI^QesE^O>i5e0@deMKR'
        'MM4N6#H2ygkPxDiNQ;CJLI{zV2qA<>i-ZtDBnv_aA;ftqEfVsc_G4;JCWH`kmue6~x+l^iA%qY@hy+Inv6rPqLI~;cB$ld=6-5Xkgh-2o5F)ckF@z982$2>E'
        'A%qY@2<iQ&g6c!0MWUzav4jvp2qA>L^+{M-B!m#+a}^aMgy=SebS^F0BZLs5uM$FtE=q{BNC+W>5JCu%xQVn#?0rH=mv)>EK&%8p2syJZDlHO1bX`}fK2{VV'
        'gb?E2EfPWq(N_r}L>DE*y+uL@A;hFg2q8pYl@<vhgb+f^frJnuEfPYAS<#geLI@#5S|o%JB4er;v7*$65PMl#)ISL!M9(CI5dE1DX^{}808ugTg^CeE>}6MB'
        'MM;aq9#IWKdb#6t0AeK&LWs0Th}o48LI@#*kh7o6rA0yrAwE}8F+zxLLx{9U2qA<Jle0;l5JIFy;@otO6G8|fgb?Cyq7p&~AwG#Bgb+g9TO@=KLWo>U2qEO1'
        'rNz^SCl5Y5`GcRHe$8-K##Puh>*3=;e(%|bi>Cb#H}h>Q*H7a1ru~A~vghls#$%5?_SoZZpTQs6^LcE&d2GF?hsS5}_+GfVA6C}eDsJab;#E^F<GfrSR{Pz5'
        'Cl)u)2qDC63_=JYP7u;h@mDR$Tk9%14<YBcm+f3a2qA=YBQ2V02q8pYC4>-Nln`l=5JJfLPAn!UVy6&d%@b*n5JCtcW<@n5gpjw<Nm6N%5JCu%BM2dc5cd{|'
        '35pQXgB_;>5G#QYLe8v<KH#+IG$Di#LY%N_NC?qM-kY3xTGXovA%qY@i20w8zNJM%2qA=+X4Q}oLZn4P2q6z)nl%FxtA!9kh_pz|6@=Jvgjkt`5M6>ui-Zv3'
        'v{fHsjS)f!kroLdgb+exUezFkNQ;CJLQH*x*eQf`W6j%@(jp;U>N9@Z3n7FMLWo2uEvg<Ng!Jv)bRw%5Aw<_A(xS9T2q8{(LI@#*ICG^%LI~;G=_X?mVh$w4'
        'nkUjCA%u|B>mh^?LY(i?A|ZqjLL_%JB!uWB(jp;*5cd`du`&s<=83dOh~J<=2qA<JLQGcDA|Zqj=P$8Z2qA<>i=@*Nf+>O!(>@`D5JIFyLI@##g9agl5JIFy'
        'LI@%5KN1xqgy=RzT2w1S2r-SQMwcq)Jyk<O2$2>EA%vL8&Gv*4LP+=0qMxHe2qA<JLi+g`7a`K3v`7dcgb+fcMM9)S(zi~iTM|MDA%qYjEfPWqA%qY@+{Yx+'
        'A|ZqjLWoI~5JIFywIYNNi9j{FR59<V8WKW?v`7dcgb*V4sRkiLS|o%J@{p%KQz)@h2(jjgv`7dcgb;HeA%y6w(jp;*5JCtcM2aEOqUsSs$oWnYX^&?iGZi6('
        '=!ZmFB)XGsNeCf?5JJcsn1rQ8LI@!~SLs>Byr*hN2qEq*5<*CSW<0YiA%qYo2$2>EA%vI*2qA<JA}tc~@Tcq4lun4Bazh9qgh-33M+hO(86m{3B!u)~FQ0i@'
        ')ISL!M9(CI5dE1DX^{{@2qA<JBC8T<kq|-%A*Q}AUAviF<q44%2_b}-jtH?+2(jkvN@<Z0LWt9rSYxh&5Nn=Di>gNmA?6D8@wq)wLqbR|`j50o2qA=+G>94!'
        'LUa;okq|-%ArccIgb-<w5JHG#K?os)I8UWTLf+GUOwGxJ5Mu694MIrwL|P<-5JCu%;0Pi1vb0DDAw8bNQuVQ-2qA<JX^{{@WELrg5JCtc(jp;*5JCtcz5i5D'
        'eTcM3^fWz|5JCtcgpjvB2}_HF5JG&eqGE&)-G-3PrA2#$5JL1-LI}}C36T~FA%qY@2q6+Tkrs))PYCJKj?)2%l|Tp~XVyifMM8+K>q^zfiXwy%Lj1c$LI@%H'
        'Dj|gEqJ+4&NC+W>m{bWNgy^f%A|ZqjLWnt#5JIFyLI^P{x>7<2A%sYagb+exOcf(ml=={2FH4L1Cn1FBnS>CcKNBJ?65<pfD(1aVF+zyF>?*7%X_43?szFFE'
        'cbpDDtOP;`kroLtyAnbOA%qZe_LI4^NC+Xs=PD{j2+?f_kroLdgb-qKHpvr0h_pzYo6d1U2qA<JLi|lsLI@$mCsBkDLWp~dgb+dqk&6i-guJt~c>3^ubQ~_4'
        'RoLFl54%{+!?xTFAHN<ZWlKT`G366N2yucC+0vaz@<zLg&O^vK?qxfd5JCtc-AIe38bS!sR|z3R7bQemB!m!hz7vZHir6WHSo1_$B!mz`h*?n$2_fWdbdpqB'
        'B!mz`<Oo6tA;i5!VuB)s^kB#70K`flgpf1qq7OJNI!y>6gb*jJ8WKWulJ_QOo)-0LLI@#*5Mur(q;F}F5JCtcrdc&4gb-<w5JJd9m}bqu#A+dg5F#xSa|I!G'
        '93fUFAw-uT(jp;*IBnI3SYw0`LZn4P2qA<JnO8LkA<`ltgb-67A$AHO-B|N>rL;&$m->v~_Cg3Dgb*T8N{gyT2qAqtH=W2TMhMZhh_omz5<-ZRoe)9@A<kTB'
        'kq|=qcDl)!gqQ;fvF3@iNC+V$^?C>)gb?Suv`7dcgb>MH4GAGSiL^)vA;i5!Laa<eta&0W65=;#5JCtcgb<UJv`7dc#Q96C7D5Oi(jw{fgkXvw#I#QcA%qZV'
        'kq|<N-=IMVA%qZVkq|<N`;SD$2qC%+krvg85JF5Ns?nv2c~8}l5JIFyLI@#da<e@lgb>obwCLxk5JCtcgphuI#zly<C@m5~2qA<JX^{|Vk@T$->Xw8MLI@#*'
        'NQ;CJLI@#*5ce^Ov`7dcgb-p<C4>-ZQLP9eL?Td)E>+BXs)mFRA}ta^2qA>XeX2nSkroLdggoS_&lF1R6hf?dA}ta^2qDBANC+YNs<cQ5A%qY@2$5olw5WQ7'
        '5OTg#MB3w7$V^2DA^IVa7K!epTM|MDA%qa}1}0%?kq|<N&sBO>G4H7w5<-Z3i-Zu;pBc~WN(dpu2|}brLI@$|0YV5Ngh-2oJpAc8HKh~cr`!-i2qDs<>JdVS'
        'bVdlVD+wWe*vn_07WGd;2+=bMAw+*BL|P<-5JCtcgvhEyS|o%JLWrraOV@5DS9wCDMM4N6rXxb^6hf?dyHZ*tgb?DiCDxd$AjFy{(xU1SLWsFSeSB_D)Q}L;'
        'i~b`m5<&<eCJmy7gb<xXS|o%JLWsmf2q8pTB!mzmSr9@9A<k22k&ySaA5(KOA%vK_RD%%GJ&_g(A%qY@BsfBdy(}#fLP(D%u~dDmC_)G!L|P<-5Sc}aA%qY@'
        'h_pxuA%qY@Nbf%tR39QO5<N|iC4>+{2qEOHPr}k7A%qa0tEd<uM7JTNb7|2YA%qZpl@LO7Q9`6eLI@#*5JHH=O{7I)?-N40wBvLDVkHnl$eDFfX^{}3>$+0)'
        'v7!hegb@F3kq|<NzDfuox+o#;EfPWqAtqHq2qF5av`7dcgb-p5B!m!Ykq|=6imsFpLI@$!A|Zqj8B@iG6{S9e*vrzQ{z(WSdL|)+=+A^mi-b4@h>CeHRE!W}'
        'FS`mWN?IiLh-whh%N?f!5G#QYLZn4P%&vqGLI@#*oc&}jEfPWq@wtkM5khnuLZn4P2qA=+oK5nC5F#xS=caR<5JCtcgb;rdl@LM*@ktaRgb?E1A|ZqjLgZpX'
        '2qEt*EuKC+dGOiY|NFvjAAffHY{Rg;TyLBG)%Ec4U|1iP%MVs@|8%|mc(9GTraFY>2W8lVvf1AZw(G;bSzQjEwqHLe*Q?!n*;HZQtXGc)b+c;raj@COP1we2'
        '6?eOjwy|74iQAjOX1(3l?H8}VH@J$2ZL`}q<>0W{#O+|QKCG%ogVlO)xm+*8a<Ja)o9nPVe!p@Vn(N{7*SU<Bp}d(t33uPJeZ8MPzntMF>~^tgVZS}Z7eyNG'
        '%Jn85FDe|bX<fxZy<9&XwBI7E%D8(pIQn{9wXdOy*I`wCv|R7@gI!o2|6{y;-Ph}?z5Zph`gpJ_<0@>M_28}=j|R<ZA1~WK{v=*C<uVT1=eS>$_R(RrZ=bDP'
        'Z`)ezV>Q@Z-RzpOz076U$77M&XNf;P++Oda!J=uuM_aDY*7x{b!)1I~+2h->Y-0P`2a7{>8TZGct-`7;Wz+tF=E?B_W84p}!za!4;d*%TCbzGuZY~e)`!a8f'
        '8|TaBy4lZn?c1}ec5RKaY4Ut=4dXIw+FIWIw|RMJU-@c3Z~wQwX}>c4FiW$^q?i^(k<UhHHhcLUcKdB;OENFl*PCTLUjKZ1IDMO%)#lKC*Q+p^Opk9&R*pit'
        'nAYR8$j7ruR@AeQPLq(9=`7acJe!V_SdHrGBp<~*o77n`D#9X;i!2}4vpBqatM~Dflc$|jMV97iIZi?~3n9<bNx2y1Mb<uZHk)OmX<jeVMG_Y6Q&w4C#k9z('
        'BNVf0F$yoAwtXYpRdDjmF&T$hJ|0(jF^zGYjFLQtdORMddC2N~I!R((PP3R#M)fG2jFMP}kYs5+jdlB7Up@0SK5639lV>jKaXGH@+3oY>vozLqom8VqIZf*#'
        '&8K-fEheL^2;-P1SyIoY)3l6}qG&5s<<sQlGnef`fAzed-fjHhSAYN6H-G-}-~agX>p%YV;^Lcs{q~zLe)aWl{`TxoKfkzm_Rrrv`~25mfBuWFe*f2ti|;3C'
        'QCwVn^_MT6{o$9-|JcPvGMPWG#)q4mH(81Q|CR0H@^)v<+r1i>^YSW|AHR5!q0ZA;QN+bG%#v9)Nk>V$f@Yz}!tDZ1>%}-tlD6K{aZ%PqS!Cllj&(K4!YrMZ'
        '!x!E1uC}2HoBh27k!NL=C9}Lvt8tc<^>kVlu@19w5z0{IF)7<MTo>)jsLNTHO(#{mFlX5;WJy)dlKj<zX#2!*W8S{}d*7m67Ht*lB+kmDZZBmt%Iabft8_HZ'
        'N7HFY@~mp#fLXo>c}QXs#^of&S(c}HJ}O49zQzCE_{T4}+Qx9JqdQu)i}bc1H$S;;X!G@U9#&y_(>9%X{3Mo#7oGUD@g5J6`Eg6$HvhJT&7Uv#<JFwL*&p5O'
        '8PC7;!yoP1=X<r7Uwy%`F!OJ1^slw7+a@(m@-$1@9#u@HquJe8wjFT2Xiitk@vDFE!_z);@;$G^X44*b^Y*1Rb@TH3-uBh+ey9Dv{{Y+nC0Y'
    ),
    'solutions/I006/006_medium_1.json': (
        'c-rl~&5k3xw%<87;CD!9T-FVKM{K`D&(A&(BBjV(I#(s7C1svn-q?e-CvEfx8t~L;wC#aCFkpCW82vJRKOVzWX4S3;r4$M#Nu`weJGi%Y>L+PMaB*?{Ns2-K'
        '_D}!G&CO`Dt+x-G(N8y{yQbdEZx_vEx!O+d*Q>{7Ia%Fr=U?i@=+o0@SGRv@rrY^r<3BD$RY)twwzRTxWo4@8&)lvamNWnU@?o)fCco78o!58s^=3Qq*ZrlL'
        'Ojn!j&X~5!iLrLV7S32>zI}4hG`qL|w0m`Pqdq<Vw>Z;(P2lJC5q|2v?TPQ36R*|4`wIQussD<=|AyLEC%!L_ysuAu{#ZGR$odv1?5kJ$|5&~KasAzY{`}lz'
        '?$^zIy>4d9X0vP5zde6qB%Ocp{re-ScdvFYet-VfX4)+4^?WtitQHU3`D(fO(dxdLXnm?>>gkHB+xm9Cm~X%C-WbatZ~c)kChKOpdRT9s5=Ws+W5&7?vZzXD'
        'EAitCn`Zsk?6QY6RrLdJSKE3qnKfVP<;yo0&ne_j-@#4m=J=bxBme&X=bu|)y`DAe$$h>3yy*sB>(5rZ`Sz`PJ>C2G^Z!cuX&+hp0=bu;l0}#NdG8aWfALT+'
        'x6jQ|nf80X|9H{<(yMO2cyV84IsCq)&2?YZ%NsKXka&sY@Y}Z{*X`?<_o`opK<S3xt5dn|HPVSfozaP<et|0UvH@1ZZ@((C`Ss=P%a97sc4Na*R^;s~@wT@g'
        'n{m(E++HGe38~>Mks_*mt`4a1>TRVgC^gvY(Jdq1x{GiLkr>&{lG%LdUIt=F=5e`hOy~>kltlKHv_4~ZBP8}S_Ald-T_w-zvDD&R7FXR5(&lY@_e#C=zDZq3'
        ';jVfZD~hWgfptIo`={63sH$GxRhjxmWtq#*L7hJt?=D$JIYOLOD<bdJytRB>LSH$uJ7wQ`a1<8<Cfn`5KJTd1!K2ITX_O{gqm0cK;sSdDQT<Qru4f`EpTNeA'
        'zsqZy!zhXioh-=rYs*=Bf7YC<n|ff(qeNU<t1fgpB;Ty-d446x*kKE(-E1=?k?yhC=Be!gq0y;ZjT8B9KOn~3RXb4^7n*uXbqQ@Z-(9?w)*PSVKCl+&Zn667'
        '-raY~_q<rAvtsRgp?A*f2Jo>JGi|L7u)Zf3iLJY=_b!V>*2N*~$Bnla1ijLDSthbB4_U8{-+Q}%`bz62uXT~tx=dtU9kQ;Ed#3%%(`&8EoYqU1$hr=!Rgu8D'
        'Ok~{z)@plQ)hn&<{nU`y`rdFbv2|M|vTg(OjElD}T_Wo)RJ293^*+&#x8CFT1lD`}9%j7^^}C9;-skst>n`iP_jQ(ntXF~g-6gOtvszb)tc%e8dwa&}wdQ+b'
        'GKKk`WRSvqPc{fNF9O3-g_#fSXFD5j-sCmkr+{JRLp#GpBrq?tn(yfj2b$M`krNpAI&Z5D?#+jpH-RH>8E?IB=pAPMV862JX;m)Xyi}>oAMBk8ooFO=*nF~q'
        'nkWO~vOQt<YV$Ic`6@Kss|4m#b<t#KN1>AO=6l2{(7Xt|`?5%2UgR||^O{$w%*((IvNrMNdpgJ|%)7jI-!p6rG#}bY6E5C-&*WAL^GankZ%kJ6J&}{byi8WL'
        '!9Ca_-n_|dUgR||Q<)E)k+xO5`JPsr!hGMHw2L?2Hz}RKygF{ay|VAs&M8xw51#dw3Cx#?`uB&;_f&15`Ot}PVdBmAIVXYnKIep)F9V$uHX$NIhi*yCr<yI2'
        'Rp78WFk^<!e}|b@MWB?M1m;a%^F7Tfh54Rl6=+@r%84%H&G*Pj67wdjd8@LT@0%`4VP2*(ANuQnG4ba6npFbxea$M&yb9G?5pTXvYs1Wkj;*YVH*YeV7kSOg'
        'yyjIZ^Cr+aVg36f=4D><DwTN~_QOvp;;r}m@Dpg>1y6_+@%Bw_`y!eBGVq77z@?XE;16Sg=BvPdTB+mB_w>_}m_Oc6vnJlW&Fh@LY2GS<`BcAV>mutKlq2S4'
        'D)S=iLdL`9ldWVtY~JO)dzosbq?VyS#s^K->CoRFtc^F{<D5YA2m5KZXHB4pH*a)S^F28yh54R@9BAGI`d$U~k+lspuZwu|Jyn~+d{5P;FyB+Pf#ySdfu%}d'
        'UZyf%24>7a^P!!<umwOmv=f-Zd`~wjiFuLLydCKK1J7SRHlOFyMYHz^rn-{d-BaDC&TuUo_}yclkr~QpGW+w`-y+f9IpSxCeVHhh<QugYJ)mBO)Sb!@KSN?t'
        'pE%iJx>{~li}|eHoq^I#Y2t&WG!<B-q2VJV!dzrXCvPQLorUz>7b+stq;g9t^>c~r<oH`gWZ5AKqchyw(d!<_YTI?a+}t(m*X)zAT+MceHa-1!BJ?QFo)ev`'
        '$RgEMWY1N4iW0S3LANM9S8*{<&v&cEjPg8*-o1)F%T?Sc&vWmctMoW5>H+nk5f=5V_t280yGU<~jCrtpcy>{#uF_kUs7I2AR({;Gy+dn1;Z^!vCZZno9qO{U'
        'M{)-@{ir8%2PgixXIwKySzq%nN2!(uzcQ8spF)$bOfqrL6b)`NanBYFu78*8Dngv+GG{7{InQO>DAO}SgCij7X_&!2i+gNkco);9yNpX#8vDx9#640mxDQ~G'
        'U8T1$CT1D_P^pPqjX$)}m~>Y$XSqsW#l$V5A6l5W_1uFC6SuB=aLt%xSLv;psCC%GTV~XP>A~|QE@p+~a5*bt)}syfS=g#NEnYjK70E7>Zg{R=+dqq2b=18~'
        'Pif-T?+otLro4<zb{YFhr^T&|8SJ!_m$At%^V%$MYTZM<Ue6!v#bi7GvcLGD8dug<rFGUg?f+@dM#*s@L?xv*Wua^-s?JYhcC3XhtgZ@Ys-o<qeNpV*wBDww'
        'gb}8*>{y7gQLggu8S8Z6uh2GY#zIJcIe$UrijL=n@i$~ks|tUwR=UohR+QsPYwc8ND<zB05}Imkb-R%5q%Pc8XkkoYv@VS4taB4~><f6<rt>zPl~$If63&(F'
        ';!EjESgBnpgfzQ9TW^+QYmU068jIaKs#N}FOWhe6^j3!&YgITYbfvBJpKE{7jE!^NaY`DYy(iqz%JAjiean~K%E}pM_TF@^T^p(!9o{KY_^${dRA*W1?vnOc'
        'bx1X?3R!3^bW!TEvk#4Tt5WTd>v%`|H+NiG|F7-(Mi!;irPfxIr52q{orHf^N+&9Rlm0#1b$Q`kr>xXUc_)>fow$6A`;s4Vs}JK!?`pU5&A?l(Y`2U``EL}m'
        'Dtsk(!pcX0?c7es>eyOW7^%F^e1w>?eXmN6byay-RNg_h=v=Zd%KMwS@o|1EBKv|)_%`5+T{!O^Un!#V2xo89RbwA-N5Z4nwPc?dq|r+Hl9aa7B>k0?4*{df'
        'vQkw$ol5UlrHv1O-Dh@*qGPqPl`Bf8rSNVwW-sczOIqI?oXbw!tdC&pgTVP(t_pP^ZO@uT{dF&27oYf>zZ3m^Am-N1boJP*cfE?=e)L#Iw-2*ln(gFa)6AZ_'
        'HU59CWtDYn6;i8fGrF%g&tKTCADY&MN6mV@dj5sKeYVEvOa1F)cSgo!-E8KwhkCL5@%{Vz-#RwmZ|aZhj5gC|S+D1-&Jhcv`}OL!zMU_gdq~CjN5dSgZvWCu'
        'xAVtlvMcSwdec1p4pVx082c0`e6A|nor}??SwB9NLz-4n8Escv->I54U+U${Hy5kTmZr<!=WDu8!-&a!z5TqW85ew_ShkZf<BmX-*^cr$%Msc6&K^8)M7Dkz'
        '0%gbn&-qSQjyz{vozaQu&l#`sokVuvfZUJ@&vs+OQdZ>c=Q{-PJQ?@A%`NJH+<d9wERmA)7}85Pb9CTg<{_!UUXN~>YdR&ly3lS`wxe7l4{vtaP9YWgLOUgq'
        'y`|&lU}orUgv5Tv{$*UUtK?ZdmRg+4;;Q>W+PrP={=iAJ#-uK!a92Hy6~$GLz`BX&(^+FF@>Ju!qs(7*?{9S?vou-m-MtJ3WzJBXZ1NS<F_-Z^m1UG4#94Jb'
        '@?OnbOZz2^V<Nk{_N@o5aWP=B-G0jCbfC|XKE!l+Jx$kSYr3&HMO<KCE@}i}-StdG%JMR2P|9nXg(`{*o$kr^d)WnbBujmvQ%Ct`sL%6@O2!UUK;z0bn-u9D'
        'n{7_t9!Tjrb*phA-|Yv)n7e8x>f%CEPpK}U?dH3S3zDC`{_Cgf82LnY+K>O*eqjC9Zsp@^c0D@1KX=S-N2j;vj<@cz-h1EX+(Fhw;2GsM+IZg)<w4eE=;<;d'
        '+PcYWU1YT`^X#{E^3=|-eYOr;mpQGME|K-%(^wN&Pj%>g=vk~$JC2<^iZy}tzLQwvt@j<o8na8<$vorYt@oXi8ngLY;zKoD)-yFik0DB6y~poSo4B3!yNb5n'
        '=l6K)F6+Jbb(VsxSAqH6C9p2DT33mzi_rdi-0pZMV={&LzB9=ZnD5C3f#yZllbJ+lKRa%(z|#Vlz<i$qM(sg(vfC86_h4vmIEDG1?r_}BiKmYetm4g^%;r;_'
        'rzT9`$Xmu+?;CoDnYV$5AUYRszUL6cK=Us2Kr$6?KG{G`gdQ;;c0i2?Jz_r4d=;ARRRZ&=x@a=AqY$`pYG_9x(7Xt|`?5%2UgR||^O{$w%*((Ia@=0HCp*X~'
        '%)7jI-!p8B+rjr_CoOIl+LM!8Da`jB8=JtqF<H&`L{19xvdFaa?|{Rw<IS7Q=0#rfGShy@CtGdYKFB9qZ3^=}bJ8l_df%M1i#Oksaw?s`yvS?*xN~Hgpk{l9'
        'RwmxO%NjT;mG$7C8)O3WWvWfSLyx45+e7?xvN!SO`<#=&e4lf|%$I@A37d(Mp=0JG=2K16$trNZB2cPAe|U)72>xUr$|Nvv@|y2yRw>N)G^@BB<xijVT*jO4'
        '(W(^YRc7-lt9g_6?t9`siFuLNyv%g?!0Du5;?4IZg#_mNl0wvB2B&)pBHnyoPa*1zgwxCZT)cUc*}TYWUgkBgQkge_&Iud19WgKSnpdgJ+pymYOA&9q=l8-u'
        '^DcNEt%$d8a@!Zl?3aPRrv|RrEdzf~4K!Z`_A<jxcsXpor<a++yvl4|<uxy|nzyN{Ru@^9E*&v1Q<)c8*S{V%pKJl_Ve>BU-OE%9Y_$ws!x1#qs6&6Y3Os))'
        '^k=KM<DI@mj?8r4(zj-%vzqToX(`P2q_jZuCeZgPsE@2|p!v8{p-xt93iCZxo5Flg)drdm?FE)9fq9wAd>NQA1I>qa0>jpg>CjGK3iB$nd6n0^NHpc5Lpy;f'
        '?!ITDR3!*ZQ)D&YGn>{if8den$L8~Vy4XL{PF=|%9;xnAXSkLPv~L2riYTMW?9XF=i$s6FRs6_Au_Ob1Rb-BH5qLi;L;T1AHpPhpe5R}AX4N`M>rZ*zdC4hF'
        'We71H7{V&Bs%1nvc`M24Jb%$Wzflc{VwpM1rcyumMk*SUIb?()g_bL{E=0hwWZQMU+}t(m*KBPw{DAV9ZDNL>Pi`W178!g%ear?U-J<kd#l>uR(XAFU%CmXI'
        ';N!0oUd4^_Y*o>@N{_>$_LLYJVNu&N3@u5zi}be0n7tr|XBU;~D!pZi+C^Y!<;OjaKeYA}UZu}vBI@b<p)QMiihgj@k9wGXaN>`9EIm_{^)>%;lxk7=D`PqE'
        '!BP3jBop@-;NT_`_c-9-`gh5$BE)$vbEeXm^IXP_GCkHeI0B*`VCxn}jq*IvGq`5ro@X20k#*@V<IYkVDMoo7hZ^j&xCe^{_h(G9tMnGe#5{~LR5s(DNg0{|'
        'OuDO>vs|UGV&Wbp8LVe<4+acQnh7r>)0O6x{pPsm1%^jJ)N=#FGeFb=|G{%iE@nmV@Gd|Rvwm`LIL9s199%UCFVoj*0#}8K*Uo8(WS2=dL8D*WLyueY*S$<n'
        'Y2sGT4VHnFm$At%V_)gCxOHj6wKL&mY_iK#ube$q$*$7pvy_+V>u>0Em$7HLOmDYF_b*DS*X#LXy_jt0U-nlf2{*2+txD^xaoYdWjzUq43n3~gwJ8f_J8R>W'
        '9&2F>tE<A9s_1OJBFf!+)>~ASFv4^mg%Q=*C|CLSjCHyYmFij*Wl;&~jM9a2?U`$-{N32ns>0u?m7V3>(vB;wwNs_7lq@>?dH5n)eXNN7i&~aOl$G)KTA9w>'
        'NImuiJYv;&tIkU6zg-FE%1$u~U&cy#pD7{D?$7o&?bzQ#%RBAitaM|sdq<VZ-*2fqW8J>`5Mr!V;iS-&w$^{FQ;}+Hob%38(g^LnF}Om!3wGb~#kaC@#&s67'
        '`Zt|x*GR_)X6&ydymwSlIcKciyJjcs+Bc-cxGH3!wa`AU%Ff<y-m^-z!mhK(Q|*G;7f^Y}7EV-E*FUl-r7pF$qAYc1Qe65srS#uWJ{WxHcDyc2?>uFtH|yP0'
        'b{$)eec6vVRw*Bpy9%y+WAK)%_BV|gJL$v9mW8j*qO7_>U^}<tx<O#AD~wd$Yd%U$J1VspyVCloG=+Aq=u}8=sP{H?<wLy{lWJ(#De24Md}}s^@zvFNAh9><'
        'e3SJ7*9wnzeU!WATq-AxR#F#cuT>gfFdrI5m1U(mA>hNqSA+4@zx#~VU89w)Tv0kLh4*PENBEc%RqK15FZPzB?^aFml(M|jlrlcyRrWyUo;8d5>t4z(KJhny'
        'C;Iz9%&nX0>akhxIu@;d%E+j_bt)rgUJ$WQWVIvT!H+)B==NduOS7FkY?|3_v{d;2wN_Ertwo3Jo4Btx&tKTCADZ@cn)Q11yr8Fj`qk)5{p)0Riq&M@Z056v'
        'deOO?=RdyR)F0OwZKln#Ue8yZB{QS@_3F01oiCpIT*bKc*6Q{z&2&3|Y$iMBJ*+p)(-R@eYAMIQW&3n(TN5y&O|yP{Du!$)lhJmy^}V!N^QB%sy=hwMYqVHx'
        'wj_eL{=4(5K#mKP`i)BVV-V5G1y4hh$$h>3yeC2zeEMm&^RnX(MwZ!*9gR3H`w~th)-Uf>zYKxW1ssu@?fA+_Ckk~&CzdZyO|4AS;gMCoQ&SHdbQx0N*=}rD'
        '%8I=Gd<Qn4C*z*CxxGZ{5>mriB1KgBTzv`WqYsm^pwwWmN4Jc4>n_42L}Fw&E8DU2dmB1EPe}&^Vzv|0g}%^ENn~$H>oayYLSjE-|1vJwRr0JJOD)c2an=1G'
        'ZQizbKkQ8T$U+Kt)x%g(T=fX7``O<=z2-*u)&V`;RhjxmWtq#*L7hJt?=D$JIYOLOD<bdJytRB>LSH$uJ7wQ`a1<8<Cfn`5KJTd1!6W7MG)j}LQO0Hqae+O7'
        'sQ#yQ*E5loPhjK5-{m#UVHCxMP8JONwdJh`==tUW&oghGu?rCpgxRzx(mgiY%&9$)`VI_dMcfEP#rORWb_EZl?K2cdmuKzoMro6BZ+)-lsF319r%g+B32AMw'
        'AMh!a3IvS)2PM`&A6WIWTQT;U&7n?jAs@3T)af1M<E^`__ujXEe2{e!cAAQ`(Z+iYQwg&!Lk~a_(bi2~>msXlnP*$FljjkKZAW(4y3A?4bcw77pEI4nx=ds}'
        '^pxqSjoD5fGM&JB&l%GRtoNNU9kZF-$vorYt@j;79J5DV;&WeI)?;5nPs&PQy~poSd)=M(yNb5n=l6K)F6+I^RD0Z4f%)Afur9M&SBb2P(EfYeCW0qpGKKlR'
        'WAhT2@5u&%=0(=S!$fF5J8nzG(*l^le4heFZPj?P+Z4D(V`y(Uh54TDaNGuyr%$`A;?0}P=0z&=CUE2}<E{4%y~E7gz;imCi#OkMPG_Kb7kXx%iZ`EZpeD-D'
        '6UlV~^D>qB&{K#4`yqL|Xfm{;5V*f=Xh$K?ya>GevPfWF<TWqznpdgJ%fJqD+?K&7JIE=_yS#VbGi;07==fwOEpD^klapI1%=es`m%@C{sdFjJ_e4$#^Rmda'
        'LGpm}+T+ce%;rU2^D@)6(I;DN+}6h@TWt#SeRI+--hAJrbOQ4|hnUJTfpf}K=7VRwWdieMs%@-85ATiJCHr*FG4ba6oRh$OpL4>@mx0a+n-GzqL$@U6Q_U91'
        'Dsb2wm@z}=zvH$#KPlxVfq9eHd{47VVZNtX#qF7XT25rV`Kruo-efgzRaWyoIVXvEnaX_VuLE&A#-DCh3C#C3tEi3WPiw7+H{YkVQTyAUUccqy&6~{TMPBnV'
        'uX&Zqya~-YWdiduuX&Zqybb%|rxfwldw%!{H1C2ZM2dL(CbxZ&%zhd8!&u<b%QEnXu`u(x$hwl?h<TaHyvVv7?XdY|>(LIIcX{t#rdsc&W#~_;LES(dI*S~5'
        'W=QBPa@>(5-y)|+uT;Ewqca^r@@?=YvYPMdWu`FS6PRHKTj|h#S`zarm3b5B9OdH8_vQN(=2a^5HZ*dIc=LUclft~pYd)`YdU8$*^F28y(0phovs4Mp%T(se'
        'z_<?^LFmxM>oVTDb%U%Qcz*G*`8=O4_K*5eSF**rNwuN*fX{^b#0Gv>9^oQU8N~p<<*s*;=<nS3Go+40gb(FgZQLIbV`4xVRfc<0$L{k$Hk+=Nn^o&PkU!-O'
        'pL14G=-(=^N<;5WX0RXAeBVm4It$UeFYFOD5LXy-_KcyMD%52n1<;8?bkKDVWVP+OUT*H1^=tN-7=EN~%$^OyPt-LLkNFQiAUfu0|87xwuHs^zKJQjb&snNb'
        'PjU}Fd^F)z+$hg;<3kUhje5X)XoN*QD?Rua-DDR@cgA)3+U%lIU8T1yQIGTvJ{i7Bb`^7$tMs`{L_I1y)Masxv<`0iQBSrGPW*Ath-QkizUE(!QZ220Wh@6i'
        '#U)>vWa6I58Qf&zp3NCt|1Q~8`VLV~d6_en#+>IeZj|X6o52wf^)$&~pT#})F}#cE(p|<SD~)|+Y2qG97~BUi$*$5{7!$LMeW=vLt!5wEXiU1Rn6q4^uVUgB'
        'p${!g+<NH2g^61iJ-B8}va9sgOw>B&;Vm<2!SUev5*M?=aJZZmG3&X84>d)y%cL7O>(_Ri;uc~J&CPL(cDjY>@mbumufcuVxCK;$8)x8U%<HNqZcWeN04S1O'
        'rLSgEUd9f*%z+8@dcB@M){Dt@{$+pVgK*=@+N!k98mIj~ogZ$BaZy@b3SE@4tg23rOX;x|wy?S?oT-Y=gVv(ly=T2iRS6?ZXT7wj#zwiyzh|t|g{a!OLaDJ3'
        'vQSppQn{kz5~;?8u%%Unzf~(ct3{<9S6XYQN?R#ebe<LSWwiQO8KoHuEsQCQ)`c;hu$6l3%Xh@6@kX7MR+gp`&Xt`~6uyX++7&}cv-`92JK5OZLd!XwOS-Yx'
        'y`xIyZ@1K)fkAJ52r<^Ga8l?>TU&_E&v8PHjdR|4N*bZPHwIUT_rdO4zWi2J&bZF9B>$#!?HW<t0P%j2!hb~wp*kyycbDvhT_>`{xGH3!^{$+{>}=%XJ*!kJ'
        '>N?MMC^^=ZsH~Kwl)mCj*FDmEO_y3*QI@(h=_dV~QaWF9E&W@z<8@hj-zh7#Qr=5t*RSQ+7yXD|eJodcSHYEU3*K^NyA`dJDZNo4{dEi7eb07o$903iT2~mU'
        'yw`k`n08d^!h4|dtf;()Y*7sj_5P-=e5|*EQVk6|@13D><{POGu~tNwjven>pAV$bO8R@>Yly~F%147yWm&1JJzmp35mnO1l90aU%A)L6y6>Yo>)W98G2yyJ'
        'uEyTA*4L?zdsErYv}S)nyjf$6eQFoRhlT4p<UoF&HH-S|UScjj@i%`b`ujl4t()oUv03lB53SzF$d!A)c8`SHC&fM}&5nErKRP<2+lSdN&35vzX=b~=ec}Jt'
        'T8de>RxY*g;lAEHe_^|RXxi6l*6Y>ts(|)66{9cpuan)m6q9wcna>{TMdxmw|M-4We_Us@nKsLMJzsTx5+B{KSGV=;eDU0|D#kxlVzj#bOEcZhADhX}cMt1L'
        '^Yq(|E{)mA&aQvpZ1qE|Mw@2+_*4#`K&saAhSk>h#b(WydinCr#cH!95%Bl<62a5xV{%__Kkq5f1)olq?cB$>1O8;TW5LdH0JP0^=-Yt<p!LfTC_|1f&Ubcj'
        '<SE+fj805{iguOn=&l3DzlKzJwi_FkvLbIk-+_wf$++ijZc#_<<x34`i4;-gbM+;hUpnxp?vT`AuSd7cHJt%mU1&Ee+p(~bM-#jA9`1Pwos!7jlGbPJZiK{s'
        '#{Okova94-J(gOW%i^m0LE5}+?_M1^zSpEKq;OX~j1|RIkHEU0eckE6dpmJH-Bp?TMrF2Rw}U!=GTvRXjB<oHt5!tbt9fhrxP-oPWOvHG_24Kj228fwe|_Fj'
        'se?zC*V8CXwniD7EyM-(1fu$%)?Lp;Rz87^8-JJAG>1_X7dlyx@7I>I^!}_lS2y**m`91Yv{qf{bV$Bg*Yo^Jkg>xSP`lY?NFv>1v&~c6145%yw;Ct%-F`rf'
        'xvO@fE-p0nl<E@NZoa#CE3G*`!+l^a&TbXkYj(Xky)$;qZa1el#*Vk{vfg{&w%9?|Mc^6FHrjaK5zjVabD`6xbBJi`Ca-mo)w;~H-_prb55x9Z3O!Fgf%Tr_'
        '<io57pJtiBda6UaL(j5|+HvaSQI-j;_nl-JZ@upz%a~oVPM<a&Z@urF$(YTz5+7&bvYuuUdW=f~>pgyt+QjR$-&M5rKEKCXcUkYfud@_ny$a0lE`fEK)w)V#'
        'U4-`E<90_o8Ivi@_nqmKz<f_O2sAIUo{1zv``K}O#hn(w1m^n`FlrCFlijAkz2`!E!zs-7bcf@1&O3b+TNQ8KWHv8SnKywWZy9gBOm*O_uz`ojITvrf=McF-'
        '^Dgu#Fcoh;*+5N%9?{*NuzR(6naX?>n(kEs^QpRMGPI)*xN&A^M<LL>2)z5UNMK&%H81m;SE<a)zz%ZUUZ^KK$SKUbym#L-Y>V5$^<*b4ZWq#%lUpgwE0xu}'
        'F<H&`L{19xvdFaa>wv?A<IS7Q=0#rfGShyzCtGdYKDZ}aZ3^>!bJ8x}eBY#W0`sa$binu#=ai|;2hV!T1m??Bdku#k{TR2E@#&mn;?4ItCxQ7s=Y*Lr1Dz8#'
        'AtFPEZb{6ink|x5;IKI`V}{Ou$L&XbQp!yN^CqwPo@SN8d{48A+t~V~oP=#>d)R!BoFp-CvYNLltNFg^q7>#+9WSmze;tV1KKyjEN?^XPSw-ziep+iqy!k$@'
        'joR$|^!hCqZ{B1!FY=m~dCjX-=1rh;!ut0|%*(vyRVwo~?1!JQ!^;m_@A=^;(7X$t5GmsAo80zAGW%uV4`YE#FU!Cm#sbY(f&H{n$D8lzrzJ6eyq{)Gym_0~'
        'IepW-RRZ&=e$CcJ)-@<c%*#~fMb?Fkhs`Hj$#~ej%X{}S)k;Y%Lw}49nyk~Izdr<?*An{sL)>vN-y%n5IyvQAv(j13_vD-u=6e!y+<7l2eIIww%SrQbN3Wc$'
        '+7#w{sy2oBo~jKrAKD8nRRZ%emH9F-V+NWJ?F5D`0MenIz!c_tx=~5Yi>&7DK;IvD{_?T;JfAN1&qz{Nvb%e#`_vh(Wdpx^>@zY$8BJz?9{XD)`a4Jb46!d0'
        '#gcrZ_M!*W%aFQL8RBP1OzIOSJ4{#0&8l_A%AfLv&n2fc6<DRA;Ugo$Tx3WmZzWlsh4kGQDk9UQa!V@pbBXNa_*+I~*&zy}Gu+$J>mJBz+jYI%+%@ah?2|G4'
        'P~Dh4Cx)M?Ya+HO7<}4s%x(qUqV!zF#XLRVt(KnCuA`nrAAFo@!mGGZp6A|&9uFS%fcnq~i+a|3Xi3stB;6_3<!iHxN_CaqvP3<SJouRND%n-cS+3IOG7<Ht'
        '?@*V;J(4@P=|?@8J2>&jJ>!}w%G~Qt1s73Iw+*eBz^BmUE0avzGev`&Ox&|YgX`ZVyGq}A?I|yFrqY=6T*i$uJtH(Y0-~OV8SJyT$5w`SF<rXLxMZcVuPja6'
        'BNc=D04CX0dJAJ>mf;VTnz+^YLmQ1rcNKG%tMpY&+#>p+g^63wJ-9G&>$(Tmj7fHt-kOP8hdsPyMlF~gJYV8sR!9z)vm$0a+F+lBt*X=FwIf=Q>@w+w=lZq%'
        'v$$19-OKcpCT{)C;7)DI%h+U>v9EMm+{&22PD^<io9r^L%>t*^J=E*<{IOn4w(~Fhiywp=SJqagb=ElT|7jOh6yrjON=j|YLfOs|P^HIO*uv_naHc9ckBW<O'
        '_n!3@RV9otofY4r8XM&*|DLf<7ozI?a-_yWNPjJVHRXzq<E8R<V@s<Ff2US<RxL_9uC&%pm9|o{=q#Y|MYQ@@5v3UmEsQCQ)`c;hWo}ZBeff?UHQuPR(#q0Q'
        '!nv|jiozGMQoCXZX?B0MziG$*7Fy2fT+)rj?j2Psf4imb3=R6KLx{0fg_A;8+FJjyPCcrzanAcrNh7p(#^Cz!F4%p`7vIXt8P{31<==F!T_LI)AKooe_^${d'
        'RA*u9?vkCLYu}F&<EoH_)<XNJDmy#Tc*iQ$3cAk2DN6b`cU)TkuT>q#djH6xl)BW~in7$5X*cQLl+yX4Yw6#z9k0vMJ5O1umGW*XyN)f#zU)UF>tngny9%y+'
        'Tkw`E+byM1{u_m?3SZBi*z!SOJGbMyL13*bj8xujK1xjco4Oe5s`9L;yo+p64Gs0)macrLw_;Ka4Lj+ZfiHF8ymx%9h|W`-y<z8@tdF=>fVA(m+%;#P9i-7p'
        '`jYH5OMfZlgTSb=tW?!bsml9RY2)jE_Zh9bMk`ynqI6mc@6=9?@KGnK*7v%e>nq2JTlEoaeF!*T$5o*YB<@+WsK4%I?BWxD^LL`Z55(NMnXVq2^{!vh>ZXj0'
        '+xsPa<jNPM*e9~uk?-I~7ie_*F#Dz1P98SRY}X?%{Qp|(H0#!~ruI$T*PG`rY}XG>`#Q~fy?S0U&_1kV^rilFvO9ERvTio>*+aeP+|BbJ-*4)V>x?$jW?8T2'
        'tIjU-qx<#hw!WP&p1WMd_(zHyt#1F)Ot<sLX0mhM!+O&^{jj5bzVP{2?79xlRzHMnv}x9lPvwxNm7zx4)z<gYX3dv+`SQ)hYO^I1@b~#L!PB^8a$j#h?@7=F'
        'A5oU=sLi-D6=k-w!On8#cD}<551hHJUxq*#a$<D8<C-H6E>~xCV)}#2t9(bB9XN3}q{6e^*szopdHeZJRXk6|J#TZ1I&n8&YB)=z<UH5(5)LsPcshDWYOvR%'
        'TjrXMU9K*)o0aWs*vQkMUAALQg}%^ENn~&7_`#YPx*H*}pRs=#m+UHeR*$6?=d!r!evmeA+q*w-w5>6z3n|=H4`W4f)g!R(XMg{c@0{ew8<k})KL>UGWW2j%'
        '8RZCZR;`G<SM%2LaS46p$nKPV>%mc6447=U|N6Y6QU{MNucuL(Y>hHDTZjwn2}Jcjt-GFytb76+H~ucKX%3?(E_AXW->)ra>HS%Au5RjqF^>{)X|1}@>5zQ0'
        'uIKrcAY+Fupmwv(kVLx2W}BzB2ZTnaZZ%HiyZwL|b64#|U0i7DDb*#k-F$cPR$6m>hWo%;oZTw6*KCP%dh_O(t#D57-5hV-Wxe;lotuNKi@*b{ZM5;e^Q&#d'
        '&O@h<9ud*jO<wCFt96-YGp3VAI)-h+blAGgX}xrbtOp;}nZSCg6Ujpl>Wtcs>f||{39R=W(;08Q@08A%EwoM_r5<m+?-0$How*X9xZtuLxDa|qO#<sZevjJW'
        '>$KlhwDmr}$6I$<@4c_H6lA>$%<nFNb(z(=N@QJx_TS^SPCFTsDa`jBSe3whPc{fNFR~unBSQPxaU02<7Qh7N`xG#0gSwO5rofHqLVLq0%=dJM<F?g1ea>7J'
        'Z{B1!pX#tJVFE|qGTwUM&^ye$4Ll*wxp?zEC*%d1ccG_Msd)3r25KVo{PD2UOGN1T<ALU@&~&d7m`~M3lc61jz+E*%I|_m3Md00+MFR68uX&l*yh>$W26m9+'
        'HcCC&K~7=b<-Pl!VO!kxt|vQbaa)w0oZL!bzVA%Y1m=y&YQ86OQka)Trfp#doRl1I-efi}@|u^KHp@NPYU4J^J=tngnD3jDcJb!>CZ!XY?>Rm&?DX^_&M8xw'
        '51#dw3Cx$NHX;r^HZyLY<I_3E#GCJPP6G3N&IvPL20ABfLPUlR-IAD3HCrUBz+rP>#tfbRj@zvIq?DTk=1pGnJ<TeG`JQGKx9j!k(`d_h^L?k$rZ8`^nzt&e'
        '`M&9*6y{~7EyhnbD-&<NuURE9-`A|7wk$ubwIbeppVmh0gnoMcmWwxUGMg89&C9&zRVwo)&^clK`y=LMUh^uIc^me_PbuQ9_x$h^Xx;@+h!pYmO>X-lnf)^G'
        'hq1t=mu27&V}a(Yz<yfTISz--_w>_}m_Oc6vnJlW&Fh@LY2GS<`BcAV>mutKlq2S4D)S=iLdL`9ldWVtY~JO)dzosbq?VyS#s^K->CoRF0#8{9{rw^C5SMR}'
        'BQu?<@~v6vtmb=iP73oq2|3Wb3G}@R>LY6#Xg==jmy=bS!hBEFrZC@AwSneCdx51&U|yy&Uj}B(K=YxUz_0~CI<ym*!hBCRDv5cK)x51<eT33u^Laj9?4O>b'
        'u4H%jRQIVfT+0T2_t<A-hBBJW{yg@#Nc4A(_!(kfCW<BbM(srpsFxvir!vIPkeJjbPIj2CmYY@UjFms-4WCO+X)3TvL&HZ#gt^F&PToqgIt%H$FH}UPN#&MQ'
        '>gN*K$?><0$g)EeMrXLUqt`u<)wb(;xw&iBuh}PK_))kqdrk~L3D-nyQ!w}_<e1$Gx<%=^ii>%AzFRFlM`1@ji9YzC)r41Zqdd>O4?R0P>H+nk5f=5V_t280'
        'yGXjTsms@97nSNNy=94dBzf=|=vA_-n6q4^&t)R&QQx61i+dz@aMO=^GIwy|k9)>7Q<U{J|8kUSY49s!Iq)eo`N|{{_e{~?CKLB;(ct=b$*$6OV0_BUoT)VC'
        'JeP5!OwR}nj)17AVFvpw?y;5OT}+qmGA>zZ>?=zX_ejOyK7dJfmEOXbm}U4wr6z7Q{?JBa(p|-z<tlv@6Ss(dXkp^ka}O>|+`8_;HDi)prMG6H)?p8CnNbU-'
        '2hW$dm=%)4<*bNVk2ct6VXNx2c<qQ*B)d$y;kkZo|156RQTH-ErHNa=Gq_Wm@-jBrW$Y`R7Pm5Hu+vgr#wNSWYqP+qbr1D=J%6khlkNP={^AGW#+9{IX`MAr'
        '`+wR+6~(v^qLNaZvQW0O1XSs<7PhduDx9f`&ZFX@+`VVLMO6tSOlQTnsK!RQ%D-o<(}k!yzZ|Kt5Yk`EUro89<9Mn3-PqEq!r!TtomGp{jw`LTQ>CqxEIJEl'
        'd=afaRzzvWLJMOGqjh0SXPKMSV_&`_MvXV>thBN;m2j@?l%nuOtkkX;LYm#5?Qhz#zlD}_I+t`~v3p0A%HM9OJ41uM>JVbARpF%2mA2M@tW%F_Y@GAHQ_=|S'
        'oiVsRybE^U^2N8Za>jL*ZTUByYgdTs#)o%{6#gqh2-R8Gy1Qg2=-T(A#JDPCp|#LHs>;qzG~TgFwSunmaEg-t%^jE4|7%spvEDzjD5Wm7wxTR`XWC8rH>GsG'
        '=vw->Y{%=e^v+XOYNfoJ%C2L}u`l}($NE^V^sa&{-xj>(%63bsl>bH{tHRfFC$@YL*v{>^ZV*`O3L}+wn~xIH{-!R*x~e=YD(@m&R6|3(x1}o|>aCbmL&Hw`'
        'X5dR*IPV=_E28rhXK&c~ChH@v6(H?<EqBe?X9sDtlD;H+&C*{=`5-W=EGt#DQ>yZQRoeLa-+e~wuF=X?t|*<B!aKE-BYf0}s`b6D=laTV;#PeGTOR_>*Kt*-'
        '1BrXqEb6a&8N2wz-~65E?*lQnZl<fpX1(iIw7MxHVfKCrA8EBuq<ulej(i6{x<I4bhuJU9cJi=kX1gAF;s4iKr&+g_HMMWzzTP~4VY_~4+Sh5;>(%p;f%ah?'
        'qc8QZlii^klXbJ1&mQVU=Wd?=c>2%tw+>$T;6+E%)tCE4vu!4KtMz2lESl-InN7CMuX~@X7mLYe+AQn!e6^WOKR46AeX?c#_`rJF=Hd@OJa-E_-}&RMU5~K+'
        '&L4vHRC{0UA9gphy8Vm4tNCN|G`9AdYK0f`osO5)ANg%GZPwfQ-F#a6vMlCz+xhaBw$n%dvRSVtt1t8I&g9bpCX;&UOWInd(W#8l?c5jk>*Rjj+}G;^Ytv|Z'
        '@e7&+zT$8GKC3Q%&*GE%;n(?MzRPis{&ju(;(>zh=>GfnUM?j2mML3;yLYVB{@Iwk<~6T*&1+sCeBFN8J+<(8G%@-11l(l0dRT4`9HcnlC}~IzBJc(Ta`A0P'
        ';Gd5``VRp96CQ>@AP~q0R^&jHBnBXmOUpch@d5-TMI|AS3`8dS3<LrZ%(xO25XjYzF7X%yf=WUlImVI@#zA=FL$_{J5`uP+!5|O_DhVMEQ#<$v|KJT&l1PR?'
        'Xgjo1atkU6fk2MrJ=XI;AgCmS-X^t!H}DVsK_wv&2zd_zK_wxVLs;XACPE;@Gb#yz2vi9Iq5p<TLLl!t7op=2w3RbKAP@)yf&wy@gv1bjPlP}qki<C?m1Nc('
        'Laag{5L6NZ;g?DX1cFLJAZQ{40zoAq{Jx1w;vWbEm4rYbfn!O=n-B;p$#?+*fp8`WxdoM^rBhP;j5qKY<w7MP5D4dFL5OEm5(2rL_Q*OV2>pup>J6Ey?5HGU'
        'Ky;BqAm{>w8CO&iLJpxW@G9Pbppp>Cd&=khE(w94lGi)S4S_H+f<RD72w4|GUEo#7JM=s%386iHfH_#|3qpHmjVpwFMO{GfDul5lgd75a5aAG15(0s++c|{('
        '2`UMJK+dn5_z(igp^`ie0f9gukPr0q9Ailc<lT)N@fd^|S5y+hz6THp1d=^xqLPp|?Ij9&5fDZ+kc(;W5|xBNn1h8tAk4VZvxPutJG4`B3o1!;K_Cza1eIh)'
        '9Rh*SbB3Uj5VRihAv3(h8xT|y0)ar#DF`YFfsps8ovXSZVikf)LLfW|0)aqKNq%L6Kp+qZDhXll9cI-a#0DgLB<!hV`(;-$N4N83z5Y6R*fg_Ay`FAHKkbVs'
        'no0|YKxjMfsGX8qa*sUmFa!dDKt7NnGd~M~TzTeUtq%kxMI|ASw`!p%4g~U{=W<a=2;>8dF7X%yf=WUl^nM{k0^Uem3RDt8#-Mf}5C|#>ArDhK_y_;s4OEgy'
        'hCpaLv{P~mDhYu=j^sVo^FSb|B!u23wSzbC5B@<VArJ_84+23YA!J<$wF4oZQAr5ox>_iz1c9*k4k`(OTyHKy$02AdXM#W=5C{YXWGo3GCLs_A<brZ0Dv1U`'
        'h*by#f=WUl{89;lKu}2t1WklMAgCmS`8sL`|3Dz9Bm@Ep97{6Zgg{V9#tRS#gfl_NEvO_dos!~byn)9k7b*#XKsYB0LOi3A5XdF#3mzjj@P_!nr4Xnj1T}#`'
        'h;RsFNeDTFx`5zS2r3DIFw!UILm;Rmy-f&&ScO1PNeEdNLS5ihJda93AhbtTTcKPK*0@5*R}ks~uR@q{g^)ua5F#9cO5!~Tgx$^|5Pp|LB_WV^t(*7|0?DD0'
        'v^59>0)c#>d2Gg#5Xie5IpQ%0N{UKCSb+e6Kp@$3CMpSe(+K3uTnIf($mP^2&r3oe%)vq+5N2HI*+L++9oi|m1(hVaAP@)yf=Z&u_y+=^okCDa2ss4uF>6QQ'
        '4G1a;fj}VW6a<xoK*)R44r56ODhYu=E>d5}`49*yNpBMZfj}UrB;<YfD|osMLLV4%(UGvHlI@qR7r(c@_*?rkqs_Eg*6aCd^wXa8(e2#7@pZCprmM$h{ndY9'
        'PjmP0kJs1zTHp`-|Bn5Gf8Y3ZN1VE1vs%xZ_2jYnJfAL_$#nIw+-_bf4ud|rpb!Xc=N+|Ea!c;1Q9KNRKp+qff@CZSfm}=GVKFKMB}FA6kQ_uN`V0gD5zM#}'
        '6%fePjxO;S1cFLJAUVd85XM1x<3qP@R1$)Akij4j2r3C74^un%2mjy=RFX)BKxjL(Q*sL`34uV4<UQ8&Kp?0jgx)5#gE#OG{y`-n5D0k>0zoAqmqS?NiY7uJ'
        '#4{=hfe2Iy0-^tgN<tv-Iv1hi5VVyuK_Cza1cCxGmW0F*eourzAdtj46P0Av9YU-^AP`g%0^yfR2n2#kLLg`&1Oh=NA^g6HO5z^~1eJt9Ac12^#+wibD#>^O'
        '0)cQQ2)PB7q@`0*{ERp780A7GArJ`XWI>2$R1(4}pwQ2VZ0(VCN)YC0-|JXXr1};r2^pXrj7=b@B!n4PR1!iCp)T+$-hiNz5XgJV=lm`SfuNF?IS)xJK^Pf9'
        'AgCn1f{=Bo3%m;Xpq@u1As6391ex$GGp;BFx&T2XA+&4i0)kf|s3e3O0)Y_W5L6NZA)mAA6+-_6m4rYbX>}7HLLfO*lBXdc5C{bFfu5dYED3?UyOARvgD~TY'
        'N<!H800MzPvgb@x5_0ipf=GH1kaskqVeHS0D+B^z4i*AIB_Z@SArMA|_y?85S40;C0)e2CsO04kenEpk=s81BNeEgGA;Vunw4iqoR1yM#pxO`!DhVO)L9VfO'
        '1m1w4k`M^wEE%4h4}qYP=O_Hi27y2zs3a;0Ni`oO&iI*+Gpi<;b-ePjGt$3qm2AK4O6KTxzO2_@Cl8xuHmTRs&FH6n5k*r!KnsUJXglmd07*6S#KRB>1OoX$'
        'ip=~h1ajq>hqXQsloXYOK;Ei_qBs!9hn~wtB_WUxFuKHJ5C|#>fzbPf5D9oAaVbzq2pNOgfj}UrB!oOn?cg8$gEvq~A{hdq?a)riEvO^}0y&cRSkD82ppp=J'
        'o74{8z(4p0m4rYb<UI%km4uLWA=D0pct#~5kn3ups1gLi-aDuy1aiH(2pxx@t(*x0fj}S-6p*nbgqVatAdm~nnW!Wh1R+)-5C|#>f$&Qu1Oh=NArLeX0)e2C'
        '5a#Qs9sC1<ppp;>BycRrcoPCaB^fV3AP~+3A-ABCv~)^}pYaABqg<#Y1OnllEC}(8N<xVL9G_uzD1>=h#**=+5U3;sHGx2ga0p{b2swnhfZ$aKDhYuw(kJIb'
        'AgCn0O$dZog+NeA2w4|GUEozbk4i!ygWHH86P{(p6{SEIAgCmSc1>MC@G1nAgpflZ5F#9cN<tvyb5^}V=%1jH5C|l#ZsJ1-B!^1U)*uiF1oDCAu^CH3An$JE'
        'h{qr(DJltJ1p)*Dfn?8_s3hbAp9w;JLCzl=#33`T5D0`hSO^4_gwWfBKo}L`A5;=w5nT`n1cFMUk|;6+0->EkP)P_m1R}T}Vikf)LLd-S8v;QkA>=&>V@YBa'
        'f=WUl5S|2qKu}5g-Vg``0zoAq@4AP;-aFUTTN6Y${cXrem2AIkz4*QL#oyYW8EvM`vR=<uqn~bM$NK1Y?%()2SvS+wW3&G1Kd`5{`>|4d@Ync**Sw}ZlRu8U'
        '?ub)YY*y=8vz|OQpXbv>GnuX)mfOus#bMCLG%N%{+j&Rrl-!bgY7`GcAP@+IgCH48LLk?Yd031JK}k_b2qXuQi9Q2?Km;?cL<IzLwWCWs27#cG5J--(B!qDg'
        '-uTe18<m8h9b_;F1cFLJ$ivhQ{=q+Z1C=C_ArRUQ?UdYtN<tuzBYBVYJP-&f38A-1?cfdkgMUy-2n0gjgFsM8$mI~$xT1*=2=R<cLLdTFf<WlMp^^~DyUs=E'
        'I0S9wOb`eJ0)e1_j3ps4gx?b(5C|l3&O{}db%zkE5C{a7gh2SE5(0ssk`M@*2!TLQNeI7hqLTOr0zoAq5J=!ylJO=4f=V)8fIuLe2|{i`C28rD6hGq)JVv=t'
        'NeBeOIav_m8I^=UE~h=RP6<N4;=Ou9rYbus2^kPw<PZqD0Aa=zm4uK(s0+M`Hz24a1oEEpIloInAgJW^&T>N_jEo=<R1!kgg-{oG74i-}k4i#lj~`$TmimIw'
        '-dW=cAzx7!5WEUuED0fpKp;do1eJt9AnbMyp?`u(LLiXy>n1*gKys)gPeVW;5D4T0Jw3-*5(0U5BS$<2Va64egs|@c1OkC%&zYzs1OkCTAgCk+!W=9F0zoC2'
        'tA{{nJG4`B3o1!;K_Cza1eN@dgmpL&2t8*ADoKk#>mlcf)yx0wQqZ~~s3a;0fn1DA;xPyWl|&`+7@kKriB$+H34xH|$@vfnD#@>G5D0{EBHlnHArJ@z0=Yz$'
        'Y`^SE=ID05tk+*B51VE-sn^rZ=%;-VMN{b=LLjuAchpYFExAXYco+hKKp-DTk(r-`K(0LVu+|5HlA@9j$Xm5g6bAzN&~v${Bn0vSMwfUD0zoAq5PH85A^~qC'
        'E(IzHA!ATG5C{a7gph}+9sGlT@CGVLBtsyy9oi|m1(k$AAV=~Z>v<p$R1!jOliI->_y_->k`M@lya$1xk`S^kgxY}+&!{8>a$PMHRf0g+dk2+-K(03zq2my='
        'l`}yg5C{Z<0y36_5R(uH1ad(+6O}}RAjB#J0zoAq5PqqIKp?0j1cD|)AP`g%!h9XIgMT0pR1yM#1db&cZ$cobB;y4L1j3mh<Q7ztmQG3WGv2^slna%FKp>ox'
        '1tFeMNeJYU^#zX+8+b!};8F-w5`vmQAVfHXu_S~XLR~=cDg>2;Kp5$h^C1valHMi+Laag{s3e4}3!yIXDxOCrArRUltF2Hj2y0v+<SPhufmb2SxI)Mw5C{<t'
        'K_&4X1j26T5D33ZqLL8EyVgy72!Z5KN!l6&0)aq2&^$I{NeJZKjU4e91SLf!A*?`vKp>FpITMwHKp+qZ1eJt9n1h8tAgCmBrw|BjhjvPCK_!VU2m}Iwppqyu'
        '{((Sfrw~+<7J<hgA9$YuL99YhNpd~}axp52#~=_?5|zYbcplv(Rw1Y)1VV-<=R+W<B)v@t1VYQj8>l1%0)apvm#C8Mm#r7Sx4!sW`!l1>v{}~c`D*mjjp|q*'
        '-Ol|RUnlEkx_WHZU;PL6G<W}QczxZk1^%G^C=cx+*Xxcrb;V}2o;B;qWAk}FT{M&F>S4Lvyi^<peN10KAhex#)K1AQxu-_)Fa!dDKsX4Ju_Od?Et!YKs1TGC'
        'm4rZY5Si#R5C}vt<4ROOAXhuO#A6T$DhYw)7)wGJ2jPtm-MUdp2--mggFqmtB!oOn?cg8$gEvq~A{hdq?a)riEvO^}0y&cRSkD82ppp=Jo74{8z(4p0m4rYb'
        '<UI%km4sXlVT~)A2!RmKs3Zg;P$dY2{u?R@fxPQngpNbdR?Y;0Kp+qZ3dmRz5<~bs5dwig66Z`*l38~Mu?m4eP)P`cUn(IG2r3DIpotI&1eJvF`z9)he;^Q4'
        '5(0q)jwKmyLLjIl;{^x=!kHlC7F3d!PD$}I-oRs&3zdXGAe@s0A)Zl52;_3wBkPnP^ef)0H)N`^qmqyT(M1k{pbHRYTv15~IfS~vt9S!~N<tv-DWCJZBm{y='
        'Uhgb71j5J&0zoAqWL*e#fmb2#(DSGyg!cFW=3uEW2<@FUt`PDSbpgSv5XO=aatH)MghNnC2n51z=MefQs3ZgeIlpe=LkJ{?O7b)W1OkCTKG4&1j3ptEcQ<mx'
        'V-RLsQAr5<9zY-vNcNnGN<!YWmni5(Kp4?LE~dRpR1yMV4i*A|Fyl(k76PH|&`!xMs3g$^fj}S-RFWBW2n0gU8G=ee(0a&+%<vL#Ku}2t1Oh>)AgCk+Lf)fx'
        'uIhe>RR}5xf$$^<1Oh=N`IQX<fj}UrB!s<pm{o%i8<6agu&0vkmtDym-OiWw`s?Ij)66FIdb%0?v@fD)DlHrWq3yh*c1mu^J@UlE5C{YU`9O-y{44}=<(Y@I'
        'J`j`?m4ravs)eFB5Xgs~%S9z2kPk4r#A6T$DhYwm`-Kn*cq4HsP)P_GgW7>WAgCmSJWTE2AN+$iP)Q;g0-^2DPRT8(Bm@FElJ{881A(BD5PF-`4&J~&_y?7Q'
        'Kp^Bj2n3ackaZ!{4up6{B_WXOYN4nS1j61ss3Zh(y}1Y-hoG&T2?BvYAP^Lgu_T0;gg_vW3(A?OBpL)ERv{1wDhYw`OC<yXK_wv&G!X)Uppp>g>!=<41A(BD'
        '5C|l2EXjBi0zoAiFF+s=&IBR1ppvw7N{XNH1|Fkas3Zge;hZc8@r+7BAeXE!c#PP<8{z|(LZFfm)C2+{!Xb<$A><J10)kf|s3Zi!NS~Y!fuNG~HX#sV6#_ve'
        'A!J<$b%9s$JSqu+&>mTBg>pey;|d{PL8uG73Sq_-LJomIh;RrhiT5B7b~}ea_+1i}gh1Z4ZsJ1-B!^1U)*uiF1oDCAu^CH3An$JEh{qr(DJltJ1p)*Dfn?8_'
        's3hb~Bakz5A@ndIms6)aFA0G#2Md8fm~o|N3xUvfXs6^BRFdd|Kp+qZDv2WF9|(kY3PB|y<PgZmtQ~<jAgCk+0)e1Y5L6NZA@5N;j3ptcBm@GvNPQvaLm;Rm'
        'y-f%N0)e2CkoVoM;ORC9ePGB%N5Y;;wqLeh{NDQFZ|%>FHq&NVuji}LPdB<_eRMnbZ+xAso9XJYS%38(*wfto`+M)N#g*9?pFVbd;SXN(`hs3}#HlMbtM#l|'
        'Pad1k^Xa0QOji%f?dGN8FzBNT3W3me-cdUxx8$B0#lsK?1Onk8NXC*7$hBl17NbH?QdANG$w6eI&p;p$!Hg?W0fAiY=n{`XAgCk+l4C3hVH|`vK6L9wB_U`B'
        '84Ln}ppp>sFtvk!@DJWVC5dDRgtkLFCAXlG5D4T*-eWxv1cFLJ=xtIvcmx07A5;<ofspqg5L6O!IfON?Xd(ncJfo5jh(MJf5c+SZBn0xVa}hcYL0dT!1OkCT'
        'ASfVXNk|Og_e2N;0!f@RQAuXqA;c;K0zoAq5PqqIKp?0j1cD|)AP`g%!ta}?B>sUwP)P^`5;&G*ya|Dzl8hH15C~_2kXukmS~?}g&v*lmQ7%*x0)cQ&7KC_4'
        'B_WW@X^*T^g3zycuilWU%8p7x21FM*1cEL=m~llVA><J10<Yo?2r3DIyr+E5?~)J*DtW!L+z<#OBM1bQgphS1)CFFJyhG2Uk`UVC2bhDUz96)B*0@5*SJVXr'
        'uR<70LdYQy2oVlJB_R+9yPZSmpP-Tu2;}^_i4P%=94g7v5D*9i0{K8s&oP#SK;GTR5syKbaYZE|?0W!#Kp@$3CMpSe(_W&W7Xe{J1G$*?E>TGcggICU1j39f'
        'JzEHbwnIB5x1f?l7X$)<Ku}3$)FBWEJ!c3i2|?>2A2P#Bya7QaArJ@zor0i}5D0mX+PSLxAyy%%Bm}~fAP@)ymE>182m}Iwppp>w-eFb^LTo^?N5Y;;wqJH7'
        'b96gj*6Xj6hfOn^)a&VH^wYkGqN%iS2!yutj@l`?CHKe^4?`dj2;>7PGV`+#$dzXv*7`tDQdANGd8-zR;y@rDdM+20gg`#P=n{`XAgCk+LhlzsB;bw2r9dSi'
        'WDIHt0)e2C5b`j!gMaW3-asXZWC(<|Lpvq6ppp;><VfCQJr4weN<!#uQagA9|KJ}~5(0sc_aG2d5<=F6P&*Lf8I^=UuB(NjN)QNp@1T+p$o1wTbR2@VawZ4_'
        '0)aqKK*o{~ViE#@KrSd}qLOG3gjj_@AgCk+!Y`E&2n3acK+r@81cFLJn6IOD@DBunN<tuzz_BFbO$Y>)WV`@@KsXbG+=5Ed(kUr^#v6Eya-otC2!wO8AjC5&'
        '34vU)zTh!p18;~ATnd3oLQoS3gb0T)mV}T)s0#>Qg`koU2qS%RJ_LeF(%XbUh*by#m4uLWA=Cw4#q+2n1VVdcwH3+*VT~(<d<CH{@G68ER|q)-0wKa7s3hKl'
        'K-ldZ0^xT_R1yMt*Sd)hA&?v@Nn3+JAP~q0n#X1=34y%3ks}_1proiIgcS%72n3QnXQGmjH;q8f%!Saygj`OY^1LJj!W=9F0%69Lo-G7I+o7G3TTn@&3j%>a'
        'AgCmYjDH{y+9?E;gpflZAG3A@-hiNz5C{Z<PC-yf2!y;x?J$;vppp;><RbNjoDYGZlJqtq5C{Z<N<!Xuzk;XRAoPJD7aa+ED%pP7dhz@BKfkf3*S|km8`X<n'
        'R_pop^Ow<2H>10U#p0hWo9$m$>%YBOH=FtFp<ev6X?<T$=i9G0>(#?{zWn9pum1Bl)75gbTFhtlcD`DEy1AP#=iBDye%;*H>t?oWHk-d$H`CQ)v;KN>zglna'
        '{D)Wn{N{7>u%2(W^XbjQ{e82(xm`UhXP<7CtD9dItJ`{Uv%25TztoG}^`?t@{$=!hpNr;~dir(pSbx8yzu(`Ui!-{fH=AbW!FK)7d~?!hGhN*`yF%5wGOcFK'
        '&D~=4*BgI{dO2-2pKf-1wVwHVm^EMO<?L@3tIhUiQ!jRJHc$8cWi|8VU(A<(d$XA~%X&Ru-F)}Pr<?h5+x+6c{@8q;PZ!ONx6$>AfAz53dTZ0w+WTVL%x>;K'
        'f8ETdzL<-8+w7d=tu+7Q;i<fzZf@uP8s1&C_wVki^)JmIp50Z)V&3?Bzqx&w{nBiAPFvPX@5;IV!u)Ypz^2*We5rq(e|h*aYE`notGoFx558U|-nq?WG5<2('
        'PBy-Jma~obk+Q{exQ&`ceeZqw{k_Tb!Qc6EJMsU&{^~zjjE&K@vSn3O#t2(fe_Ua+UDw_vlj-Wq{i4~Gf3kjPSJQlX|KP9sxt7N6Dn>R_YnoEt+QQ6AX&YTw'
        'b8D3<bThj(x32P^bW#_0(%el8Q~7_KxvTGNX>6h8=zCRfn_pXI&8$+wiK#B?Sy|W42{XNwu2MxUR9Px%-QBIYE$Ulk?q<r(8d0g)4pimrR@Q%*^%d!(pk=u!'
        'bX_{FXRfl1zgt<jroPi!3s<W<XHC)EO|5F2k#|xUSv1qSE|j>l&7HsM56kQ3ao+s3Wx2Z3Q+?;kCp)eb&E4HyF_UI$#a$(wb;4Fgs;btFD^zh;S}UfFsVY%6'
        'GiQrGEKhx)|FHYp_l7_E`~UW@{_#Kk$N&Go|Hps$fB)B?fBwh+@BjYCfB%2{!~gYP|L#Bh>z{xAyZ`ZT|L))Xpa1Z0{<pvXcmL(*pZ}LaRMpQv|NVdd_kZ{Q'
        '{O`|S`}ya>OrE_lzW<ui6Y+PpX%<f{YvS8#vzSajH`BlUc9Zp;6FyFxTU(b!sf>_?s$^MLsy3DNzPr2CqA0w-t*)kb)wEK&(aqgVs=5?*I{KC^zx%eH)%V*@'
        'KsYt^(OSAYG1E#-@2s6w&0SsUs-D&}*A!D_^<Cv}<8E5kr8P4jn58OfRm`Sk;eG^!&l9_b`E>i8OZc$xUc4)sa$4N^qDZOks@rBJq;}HUx^QadE1-0@wX2J!'
        'sP)t|O{tu4PFC{ACHfow?gO9KP5ngWceM0D`jn67|MDrJO;+nky{s2sebSjUzc$l{Z<)BAcy}T)*)_?h<nL41<T>1TrD<38-*j@u^GC;j*?4<Dg89b>c8-}G'
        'O!Rvx>nTaOqR^#qPf4l}`nz(Dd=6aQ&fBrF`~08&+|DGetA45P@4etn{LRhp=6_uIDYO35f8zh|e*zS6byf'
    ),
    'solutions/I007/007_medium_2.json': (
        'c-rlq&yM5BmY??n%sV8s?$N~m2)19s`{@gTDKWcruS&|1lzF?R(F@xf5BvuPyfqAuXJIc47+xEOU&eQ49>bx`t}arkWHQ8{Qc`|x&n@wj@-TSfMEoLxL7t!g'
        '{LgM~Mw@N9eb|h?zZu<C<z{}ns3yzRc5=U7Jyy%f>V7-_TrNi6J^gld`}=CToj+Fb=OLKj3N`l539qz%{>AO;VL6N6E*}<)XYylt-#EUTuQ%ICJnN6uWV+gH'
        '<Cjtg?ZsFXBHFP*el>QtsH)xff3-Whxsl&J|0}*beEjuayZ5ii^snv6yB@!0Pi8K6*MH3`T)%SswVZ12__cpi%cJ)GP5pbBc-*x-Z=KJ);+L-RB~#;K_s{R1'
        'o6P;Xx-Zw&Y*}q~ZTjcuUyO{22VZ|bGJ1EkJNV`KuQt<aS+3`+$!4{9*v?nW&9_$ftBKmLYNnpfxVkNG=ZpFF%kGP@`u5dt-Nj^GO;-==&92{Y#urNXv9?+%'
        'R|x&>_nT_{SnYZb<(&J5x2tWrn9Qor<x|(9f)C%mTs(InfAtmI)XK)^OZaSSpMB~d2Qxs4l&c^3ub+Qci|qBRT2JoF?WavM_-Y?(P3PCYD%aD!pa1Fs`P~bo'
        'n&fwTzZm`XL%G~Ow>fX>-~ICKp#Dck70kUTSFkUOYF;4ex|d$Lp-OMXcbPry#874RFUzWm+{IU6sNx%wJ1q2IVNs~>hL04j1}naPS+MJDZN*@%O}Q>*bvk!Y'
        'TR&I>eA!tTpS$>8zHfzumsjLfpVlDF1+|93V&`D!Cj_+~s$fARxJSNsXVJZ^MqISE$-#yZDNWa1@}PIP(aphVO>nCaC+udjcj&6PGKC7od(Su$oIjYFs+SE='
        '9T=RwL@uFQ3+|+YvvZhrc9n~B7^UQ&V(zV*d^hAc?`8bH{FN-uV&r<RqrrD`b-1=GD(ne^XMp0Lb`2w;LkSl>t`FgqL+S*#+A|eq6HYqdNtj;fGgXJ-WUEID'
        '$=yFW+kaefpvAaTXkDje>kLtJ4vUUGdwVU;bBRCrlhom%2u;xNVz_z2IrNkL6tAh;$Mqoo<>aV%S*jFo4W@Sai)!?HFGZZguq(-9={^7N4s49LTde-LSC&R;'
        'pLb3)b`X8Ngk9V>)$6s%dc8rUSXY^>%R|=PtH$g1T#q!qw*sBn`rbN9X6rJSXVk&6i&w4J*UgT#E(f))GFjJ$tozqJQ{M=3r1ibE;>^}t{GP+Q%4FRfvTj~)'
        'P1^OgZU?pA(pJ-~+e6li*Zp4KFLR{zmYyJobvdZ@T%K_U{jM|hzz418k|v*6sfFloT@GqpWwIU)cEGPU)%rH0Bdxc1CWCdS2Q9l9(z?v$_u`;<ye_Ntg^**d'
        '`ys8j_&tO57Qd%imm;w_Nz>naOMA*;KKMb+do`?ca#@$D65=zMm&2M@xy+|daO!Iq$C_{J=+n#}9LR^3s!i(?Ok$s4M1S)wzRzL4#rKKkQwQ@h^f%wqYO|P^'
        '!<x_LoWvowOk1z<X)9SegY}lBtQ_XE&5sY8&o)7pse}5)&dg)&w}pM8{UUYUrs!|JWtfx0e9JH=hk2XHx=J0uh79IgYBq=YmYU6BzNKcfI475NnYxf``kQZC'
        '$<1KCtxHHVe{h7UT72&^nAd}vx5JuuDwlbkxLA>RcSI+yRwSA?i38ZQnbl$Q*`}S!3_9&pHt{A#+P%`l=IyZN+t!M5lwM?7uuyi;wIY=~H_2dL4O@Cy<TCFD'
        'T@N{IKHGYT@`FyAl^=A{to)#p=ELUIu%&Mc%rx^MRZeUM^Kw}8YEbiP*wVLDZKC<qNps;cm{)_ESHqUR&G$*>wMcAMK4dU2bD5WkL)ehPe2a6kn3uzv&*mJJ'
        'wo2-4f9ox)q>1KJXKp5BFz<7jH;Hq8tuvU{xy%ncygzKdWr&$*-X(T9&h|Ioww*JFc{!~4mL0~vzxfua&0)SpYIB%xxwWDCTMyaHr;d-)cAw}Xb?>6cU|wc2'
        'Z$#q$!r=Rxx4En*>UdG~w;r;Y*QtArlcdU+G~Za&-+Id!Cx?0ex^F^%>xCQAy2({`o9G#%`<riZO%C%WTj^cu4W*F5ydKoN&1T-G`o7*|4?G$6SbdsL7u6=;'
        '%bM*gpWo}{#i_q}jhha<%X#Gmz6`p{>zs85UcYwr3YRDJm3rlKF8eYQ?{i&!>RM$gn@zOS>0AeTv*~KNSuN(Xa`(3Ud|jIE5avUF)|r}MY8a|3?b39n=G)j|'
        '-590F*IJJ~v&+oYtEn>%57{HUMWV9h?$x&Ia=E#y)}5Z<-&<2yu4cRR9#8*Hq!<nJNO|)tGS^vj%USGbn5Tt1JFM4py`3G_>-pZsS<GmdhglmZ(YdNV99Q+d'
        'o+NCXB%I<TZSj@yEOIo=!;zh@rPqUoov)?e1BYGXxZk67T?0AeSwgn6s3Y5p?(^7GSC933IIHWm^m|6DYlocpG?G7wgteb0n}*3FyZ)X}%5;{oBHLNQXrM<='
        'x?W4jcNTk+vxLz=k92e%TK0N2qH&gDG|)o^otuB+Y0PnbS-*YnU0v316La^0Ovcm5Y^QOj&}HS1teIZhY`dPN-;U4DXK{Ttz;$ggiTmK}DaL-<9d|AL_V0AQ'
        '7M1NREw%4^?V9K;%D&Hy>drBi?IbGOS&kem_q%)D`C9tj#qKQqq5Xbsxn9p7%f)0n|Ga<GR*A9k!YHq8QCQpP7o-`R;H(cuIW2rWk#GFNFm~D~TLdA6myNAf'
        '%8acsg$&vh#t7ALpR{8cgs|}!-WaPJLZsDLt3t}4j4y&L>RqlL8yUQEYL|4_NZGkKI*g_D(t9g~Eo7rKN{y|Hf8cersh#$XqPnqkQafd}cEMWT@q|*33#W>B'
        '?Is9kL;WhmxCq{w_&<e?uJMgEW<L(rC?kY&LPyK>CZy$9iJEH~k6DXxES)w%Yb9;`mG;fc5RH1Qo0VZ)?3`&tp<<O;u~%1Kiui2|4Ilq$Y)R1Ob?-<OJrJwD'
        'uwr*Lrjgq>y3WUIkj4ik^{!ItUyi-@K3<`=A(&V#4X3-Ya>0ordM?IKV*`fOV=ugLF}8&BqT#!?3emf~_g+Y4cUi1Wqe5cj6za9_#5fooLs?2Cqkn^L)})Tt'
        '5v#&l7u{1IZEH6Ujf!k|d>owKRfds124-XY-0qsOSJ7;QBE<8_#vV4gD{KAw>lb3&*m)Cc!3CwI7mc0NVq90GVi$t3UEA1*V)+W$@sh(>6^*9*>KWqo7fNXp'
        '%OZpHvN2DIZD$vTKGtO@V$3ymQN&ubz9^Kl!iPqn7Go=7vj|$n=Ao=;^c%5Nh1mOP;R>mud%B*lS?qXppx>QUi}K5cl;(UM=<|V?TUXQ7W3}E53x57K;uzgN'
        '%zmu4lZQ<;dm3iO|7!cW%G&ma+R$WlUv8fNV7q>(Y9}65>-FmS)?)oN;-k;yPm|qi!zb%%GoL+_i{1OXzkdJg$mDCGeml=-Gp&~8dcJDhA{^bXSGVQueDOTQ'
        '5o1+L*?#-`YPy|2R+HV;KCCy@(>vF89qLZ8tg%tbYtO}uHr4v^={lkkh1xyR)i#cbX4U6%`SfM*wJ#T|&6cKnsttFIji$Ly(CEy4@?V=FHjg#L#~*0GPm_Vk'
        'eYyR#ryTjRcpaTr@4`~EUQ&ki;W9&Z%?{eD_-eq+7nhT<_awR9v>L4Vy^<AOQfn&)Yi(UqjOPw&J6yKbLz(rmCvbh|obTDQJr9`GHGgXuEOyQ|18ooq?vd}^'
        'StR6s5*Mv)119KAD1^J@LGN&*n}gAs;8r0{*v(|`&{c6|3Kfd?o^d2Ne=s%engsA=ubh&O*`0K7b`G=7u5xh>qm=wp%)ND!?}i-bWltPzKHO;V-CP~6?TWfh'
        'tlvA|vkw<NN**rFY`<K`-kzz<nQ+qK!#QNF?%CIN69H1mzpT-Zok~9cu+Q24L#ciV?zI_i;CcB8?uVN~^eY#6<5MGyyz$+wlQ*8c@#KvsZ#;S9Z^#=@-gxrH'
        'lQ;f`yz%6XCvQA?<BxI<dE?0&|Au+;#;2MmZ#;S9$s14J_^x43-gxrHlQ*8c@#KxKn<sBPdE?0&Pu}>ha})B$lQ*8c@#Kv^W!`v^!Mq&Syc*QJ8n*Opxy#e`'
        'X^^`-)jYY&$z4wF@(-K4oFvXIJGibdiF3BB^d@<;Xb$soQ1dOf9!!7hA)ER0%5a^wRFs_II?=pMD}0VT%PoZ`&oX(I&o9q%YEn}2Ecf@P?D6>{<XIl#y86_0'
        'uDY;8T>JavSyu1V1oZ&n_L1`}%S`@k$+IlTvwSw6)c|GIC+gM6vwYwz<XJv&7V<2UXE`mt$g`Xp$K+W~ZZG6nPVA7$vwTF0A<uH^wUB2yd1y(V<<!26Jj+Ln'
        'WXQ9ec$UN+Qdg7#`9%4A)hY5Uze9FfEylZqmR3693SnJiFO^a)>1lNsn?i(Ogb6~)X6{C9#zsiH%iijAwA;u(s$0_28Wq2^-Y8R;LaWAOGg9v5r}bTnW5QTS'
        '9fb7O+g;wzW|q;{^V2F9|Iin~`5>IOq4OEzMFv?o8C+q7bd7;fXh~43{4O7Ca7KAm6hbzVtQt8M?iJ^Rz5KMMnJxJB^t8KNv4!^`{$*jJf19~tZFJ5qcc~J}'
        '#jB`)XH3&K&1}JH9F!FLIbEspjg1f5wWOz&VlN4+Y5t{DR_R^x!TA4dLt<R?d9a0#ehaP{9c|SSLoQk>lre6X^0<-MHwI2@9JTLU!{wq`b4rVNz0p-R=*A|S'
        'T>{wGDz0eBN89R)-ItAow2g`rV^_Qyf8y06S;P=?vEh0rO|03*MyIw*lx{BrZFuz@+K!zS@rqPzZn4cZVm0h#gw-8g)%Kk#T2j!qo$!UHNI}czoAXLRTT2dW'
        '<=$I4M?UNm>-R};jU2MCWwdqYn$cGE$!P10b-OW8C|oEC8xCf)EesiL&+v0G#GPa^+LF<Bn9`Hc_J)kMWV9utEg5a|6rYT?WVCHx)_=c@wkAV*x&s=VPyqkl'
        'y%i~SNvZq(!z)tiUX?_WQuq0`3@LTrQ!YrUOG@2$AC8hzH`f&v_JqMRK!u!XqE2!ElLL6b@eVnF$pL(B>)GT0Zgy+r0M69ulLPpM9KhrNCI>J%fRC|G4q$Qs'
        'Ct4>5Fgbu*tdj$n9KhrNCI>J%fN#hFOb%dj0DsgRz{d19-(ubOx2|$oCx3B^dGZ%0n<sxU`HS1llfO9KJo$^sUrhdD@)y@jPyS-^7n8r3{KZ|@xyWBk{$lbM'
        'lfU?i@)z3-=H;;F)u86pu%&OyUz}z>b<!*|SXV<@SA&+ltxb_Pn!M5Ejczwj-soiW<c%h8G<l=R8{O@G7<r?~8%^HmBg|h~-snF0Zpj<neqQoMANQHO(f!X$'
        '-sqz~UrOHS)a1D2jqcxkn|Y&MBg+eUqtE6ud85f2P2OnoMt435d7}@Ug}l+^jXt8ikT*K9Lnd$Z5iN$i(W%!$-st3^C3&M$`!e!IA2E_4Z*<~W`t3~Xd@UrW'
        'PE;6@Q$MXTg|YF%D6ef%Slg(x_T1EN?DQ`AbP!T_+1RL})z}(S$e>MOj8LX~Zt7jG>_W<*j4y&Ly62{DDUNYtX}$D*mj=0zrh95?GuEPT+DfN(S&tjL+1k#i'
        '<hXFEh!<~ya5gm4_=<6GPMA=bV2uslG_yfRsEiQG2_0=WQZpB0C0_B)@yV&(xG=jcouW{&&aBw0tYCu<g$*X`KG|kg=cap_$&m{e>%OpJcP-6)z&(;vo3V1i'
        'i6TZ-44}r%ai?~vlMAC%EQ(j5bA=c=R=X_YE?6OzZ)8$8er)V3-)TAa&I`M{Od(}6ue%*<|D2iII;|TIfEhCm^=fQvP#7jxwG87}`L*lsnycFHA}+RM8=Flm'
        'P|@)cQ&Lsyu@fRhC&nv^&52CaeCBiiOx58<7V1Lm6Ze8hf7zL;_3@diohjmfQ4Mz^lc?th6IIs-K_sfa?$4Gq)ugE&qV%Mxz9CIDX{t$6O`7UF#V1WQX{y`r'
        'BD`Ok>O#JEXF--|vP8fC=!PuOSEW#7iGE%KKS7r0=5LQn9Cvg<5A-M2=1z?_Tm_K_n>^U$!6pwjd9d>o|Fo+#B*G>U_A4`05@FvAkqG<5EhKmUG*ph|Q)pd!'
        '(pqwppV>`}6XhoFmj%2ihMOl`eim?>VY2OCPL7I~rAqPEU}~4YsH7`T_895PJ6k7RIqAwtS5CTe(v{zkuAFq`q$?*~`3>pHNmov~a?+I_<s8zLldk*?^Qq~|'
        'i?lw0l;17pN%@^@o|NCD{BAc-%I|dZr2Ho3Hz~hK`CTtPDZh_O`R!DO(wjl6*4kmsi($=Yi+j?or<y0-I_cI)w@$kCVb-EZx1MaCbnB#BzqEAgh09=G4QgHu'
        'TlzNNr)8=k<$9`lQm&J7os{bzHs!h-G%@#K^Vt$}>(t?W7V|B;yM2H2EmE7qe2diPFyC@pN%glLvYAgEAE)j7(M9UMQIWyC%w*n(#J!z~*#%PXZ1l=q@K#tB'
        'MStrdn|YnO&pR!pyGiqnRsF5EjB#?9_pkdV^tWEPA+4KSWw(i*F}lC`7T4r3Z?cu%rQXa78O-ZJ&D(6|eX8$Od+wFT>eGC>s50gRu<w+xStOp<CUVn(+a5`v'
        '&-t@SOzPYv*|T~rFL;N~LnOBzA_=$5#B(L>POWQ|scbe={`j|YO-xtI&8n8`Ayb#82hIzhD<8d1<Xys0U1^u5Gd17F_VdQ=MfqCmac6d!xq3Bq#^E7*gttgk'
        'w%onic3mzvch$Pn+Y{uG2|9Z{&fhsdXWCixk-293JgGfU4rp_d6wpUz&F=Leap(NcuEztGU8}y=Q=FaCzh*m0TYP0aiyRH}U~2d5zcSld<Y=IWJ-fznzsDLo'
        'CuPrfmTb9fr8-5rWND7`SicA3x?W4a=i|C|$caya`IAUk`)RUim^`xU@A;HcXBjK9oh6J0dhDljlIeVBu_rl87!C9|P3NIyukHVx6K1<?XK8Exi4S_1<NC6G'
        '``$Yzm^azZ(mIgIcp91QH0~6-to)HR(`%b;*R%B7@!9z-uFnRzt}P~UADlhK*iXCTuBG4pozB;yvYn-+_I<Bi6P-ob_qkEsImWV`L}fe6k%Q%acdt8NOTW9='
        'ouxmt->)s#>-l53m~7{t_ix&&Fg9Ko<+UveYa9K7QezXG^}#5og|DZHzKQK&?6gs~2ttZoYU%oSYHW=uWYDHCMyQ7Slpf0<gxzJNHpc3P5E(Jns*o}$<BK4R'
        'dY3EZ*vR0OQ@&8b$i~#7tvJSwrS;N#D}^m&qcmEKt&4x)bu_7+_Kl*Nv2;>9Wwmy}+O8*5a$Go7#A`P}I2#%pEyK77-kSJ7g^s@QjfG`94%R3mgmOYh)Acr_'
        'i?I@~_$G{F>9h%2D{148O!F#4qZ%7ux^WR*>5M2;tT8M0s>(|dzm1XM<3EijXpMT^IZ8wa#F{Ux*j<YWbqBcU0bj((aw=Y8tnGRoi?P?<$LrHJ1mhdKdbJrV'
        '7n~@f+hX)IwqH0o_QDGnBTG0h8jfqNju>%1{()36_*L|*Yz9uDUinUkaWFbYvXn|j|AuBY>UbHkBCK`MJB{<1aj4f~W9L*c4o>gt!bl&(vN3vYb<OTe747O+'
        '+z?OLSVNGzqSmj!ev{RVoj0*vxS+K3qG2_R8+Ri7F8*Sxwy_Dt@)aGgSh}$)>g_hXdWv}cg;LtY!pI=K+-o<xAoQ^+LlGmcaU&%LYK-urP|gY;Y-11=%WXyU'
        'NYE-a4`rK;Dz^U+&!?@8y@OC8bUbCV;PL1{zdNfI<(G`RWcbYIx9<C`tLf^oTJMGhwL!+n>b=*PkF?(>?gc4!;Op_X@yqD;VfJISojh!++0zsJ@xR*cu(Gz9'
        'qF#pka`XHL+x0_LKTWk>ubyvI)?Wxe`dt1r*}VXMvaUAs*+aQ#l;-)v*Fybvp3!DnEz9+M)wq8)x?itu%iH<ldB7yb-+GqO>h|~5bUS~nCOh9ftT)xuZ2_S~'
        '6qVTjD<^~b)}f3x)%x-2GL)+g*hbscHV(07)#q~g^kwkhx{}diwb{}ST=M6-p!(E54yMn(tXIFNkDQf1&>1{UEGGBm_S2pU<;%u)bbiDOOCqdJn<cK7r-#e%'
        '*)@-Cui~o#GniaXZt0Wc=+kPj;`d5AbxEzQ7_7B*OM~rn?x42AW!*iLAu)R*UirQil07f^fZ2KTw}!!D=WH_x2a(_&`QDvHLJlu+(b_g(qUD4_xJw@N4mY|v'
        '7_A9iyz8IQuxskQmu)CzEPKkt>e+=y4VG5(Xy*r$`5Hs<-jk(sh^CV?hTu**t~`ecb62H1hXGdp+40_z&v!!(QM2c+HXm*v`);ld*LFpPJz?++Q2f&_za(@h'
        ';i9J`!{uh~mmu8RGZkhNPCDQ@hg9!9)nPc<>d``S_fO9DA6Fb`G42#vm!25?xF|Y@_0pcby%y(rcOv+c)Zw8BP0;XSxOu`k^ppJ*uc_L{^&tM`<fwRAsuXVx'
        'rgr&@s_m&9*iB?oG%~#RDoTRVz4O#4>3%`FwEgbDrj^~6uTF2RNPbOs(!(nv^{ud`$Gb4zdPifg7j3-xipC7q+j2Mcw=Q#eCN*<YVsfI?_Y`Nat}<EIsj1>Z'
        'Z|iND;`&=}OPH0xx*Fz9GH<^N*7de-2eqCprD<xK;ItRgq-KN4VO<VtT@CZ9o;TkMoz?><CLm5To|;Li5dE#oL9MGy)>G31_j-}g+xfTpTW?Fhm7(lrNbAxK'
        '^J=9x6N2=5rP7=EKr&cwOD5RgdRs2RUax_AJKMJDZ$4YH5t*7YIfr?#hILLZ>#5n3(%w`eQ?n;!F`p|ts!W~WB)-H;4Vq_B9vsMrma0wb6HH>C(C^)2Z~8um'
        '`4->zd#Bl(gZadlnI-3T&0$^+Yd)KE5{KNf*9+d>TFKHGthX#><uIRZetg(`wh6LK9n|{_=G)d+bCf<;lJ-~3>p{)iVa+?0%Y15TseUgod~<-A!+gsCGlzLQ'
        '&}$dp&Qz1bydKoN9oBp>gPLy%oGi{6=<Snluh5(R=G&I&GnjAdaeBQp^X*pUGMLwcnzzH6ZxNG3^QmcR6K{K^rln0ZZxUxFiLWL#gRUniGw6DPO3m8V?^UO7'
        'uK{K--?j*tqx52+*Ue^L1XRhB&J5<&u%&OwdMkUq95?eq*J1P77P^!lbTvfzL03bRA9OY3uz59X>DvOc*PD*tmJ^%7yd2iN8q~ZRw)8Dk+wb+#Z~NY5Fs}wR'
        'uZAssoA1+Jx-Al$l@A%r%UtGV;t)1uFyG>wEav5~=Ce5`F%h}9{jIkwe<zwxow=Ei!Mx99-XzZX)6%HFVqWJmKkV@Su=$oDX1_Q4zuD#Vd!_%|`*d@dm&2M@'
        'nQ{aiHs2z(In1|6Z4UEppezl)c9_}BC*KlF+Crd<)J>@(gL#?Byb*~TM}zNg-sZBNsN+S^-+IVqUZ-v%PfJT-(tKl8f9ow{oE+x8879feuQBh2v~J8WsZ-wc'
        'Ouw8dZ@MOj`L>w1{mr*cdNNp-Lt1Yc`=wcTiNkJ}!@M5Uyv=4lb?Mcp4Cdva=G!&_s`kV~kJYF7bWvqYfni_y{9dnuPyJ0F-sL6o@&aG2-{rb=2QGVj9^$&x'
        'E1z@Omzj8<>q;%BdBu**)E;H7Hgcdho356dRV}wkrY=o)2=k#o>r73sPm{f-E=^@>zRg5#b$M<)ETK=RigMs{$wZf)LwF3KF#1Hj+IC$oH+R*#(<?XRktvXS'
        'y#u0i2IRD}=p(av_j$a(v%`8lh~L>^y&lN#nrgMz)8}0i;HFi5IIik@J^I@@!FINjw8dA(v&hjfPcwJVuP(ElMUDn~Lbz)j_j?w$YanMlOSWX;`%ixklaOAT'
        '<2=^yY09qG((j?lt{rmX<AeSr64rj2Y#Jty?D~Dav$Q1g?)Q*b_t99dhs8Qea*^#UVKmUwS6#0q<U31olC!i`f4}FBI**fkJ;2l1WiH!UT3zP)JeAS4WA68G'
        'Mpu{h+iBl@RF?5HGTUj~DFzwJA6YZK_JVgkOTTT&ozLR>?9%MoViGrN+EWZ<wL9)w`fW1nd@U;5Sz2n}_uAUiS(SaC-4vZ;EZa#`wzC{L^6$6BqHBodyA+l0'
        'T8<3lez*TS&->oEk6y0V^T%>A+0H-j-%M9wY`ieaYg-i7Ho7>a#wIxHgHcWk?_Avp+Krty$`(OL;bmiMqgG>UOd*3dg)u@kDoN?F6-GNDL?Nv*u71%*jI}DH'
        '49fT-$fB+uQjSfbjB$mq-g?)VCASsFxUsb=DC<o;XXAdE7+V*A?zP$#N&7}YP5d*zGv~AnzIn%_<#bAp3#W>B<t7McLt|TW7#G1?6aS~s(KB8)60(m~{3gVb'
        'T5F_kJjtqyu@bL%ChQ8TP0(6N8-HY)S0NgeSpU+Pct+!6F@%vSG$zrpo+6gg#jx=4AKTbVV8_Pj__rc{A3e~>Hy<xQeo@3)7P0Qbp5J^dzcfCmc!5$hZoZ1K'
        '*WSm=(>4U-8(ZjgEUF7m6wzxjxEecpoEi%)wO7`uXh1f0Mz&T*j5qIM9Y>FA6+J7PVN<AAzSChGOpJ=?A0?xI8})C;I$lSt2y30zjR)nU!$Z9m8~YTCad6s2'
        '&l%}sST?2st-jfPsiIvSiyPtz8!J0<SJe9T*Kfd?vGXR@f(uGZFB(?ExN(2T@8U1EX)BG5<tsW~v2^jfdaKp1o+4g<p_DeUFfztsqrt`K57H>L>o9}}jlrvo'
        'Azs9GsDpAoSm*a5PRIHSh4)5DX`4;lkK@U_)*?o6EM%iPR6OUdEG~q2*|KP?mo!Trj}COZvuaU($+&rm&wPICcI>*Et{$uPZd6bkV~h&Dmy%$l+zaCONg;RS'
        'EBH2k8Qnh2eyp~WhfOtmdSgcXueNKitZj0s7vjF$JpaLV{ZQ4<Q?1vl=NriN><**P<xi7cHiyZ&+RSGU<)TrV=MPW+Jpa|f6CXV3XuA4*zo@p=<ZiW|Y^p^y'
        '-Bz>7w)$!BcjaO+*-Wctxt^~!lj)~w`iCc5_O~Cbr*$rW^TYF)uJJd&eYG3T)xY^|@#3lWKHop=3bVTXeJs`dv3i=O#&KAoqEyAfiqhYHKdsi=`Q3b4#!Feu'
        '@3!;hk9D7q{-#>5Cacf$?aty;VvI?-j2BwFXWyuc(d|55>zB#>y1FmdnKvr&`8qz!3*TJD=Z`0gUpw(h`S8<xG2iuZkMX#?eX+Z|IWzzIcP|tA{Mu92^mZ>r'
        '(tds<jydL-V~#mKcw9eh=E-}WOiX@#9BMLMJuJ5elJdRC(f2Y%9|Qt<Um`mYJO+UrN!nA+{?&Q4{Y&hxh&Kqa3L#ohNeBdTJ~KxY5CTCZA&e~{s3Z{%K_zKf'
        '5bB*WLm;Rm1Oj2j6#_ZC5#8CSB<&gkfj}T<rx(m6ArR)05C{a7WJb&^o~XO1dM7d=sO0q#g*PBsqeY=X5C|$sn`Oifp$73h-asWG5Xb<15%(n_5L6NZfqb+v'
        'JX#MyB_R+91j4=uR1(679YPIqT@X|f0)d=fJGd_iVI0UFR|o_Gfk2o`Ub=3g^$=neLbRZgkZU5`@uvraKp?ERLLjIl1kdA*%T-BcG|VL-^iFslZ=jM8S_Fi;'
        'z^f2c5^|oiLS~Ni`K)O`AgCk+avjRWj0OThB_R+<A8kcRA*_<2lGk0E%qeKac~z2#f<RD72n2H7dWVifP)P_Qf5>~yB_R+9DtS%ob?g9yppp;>Dv3&>l8_;E'
        '6OTb4s3Zh}CgL9m1eJt9P)T$X!fG2T$r>XB0)e1Y%q1ZZW`%uz1A#zLNeI0z1OkDek`M@Fh|v+(1%X_jN=nxJ6MqBwn3~A$9msX}&+OiTKp+qZgt;UH0%6q!'
        '0zoAq5D0G-fIv{mt6F)6Kp+qZ>nF@5ArJ@z0=Wv6WOfOGKp^Ky6e`JF5&}8T^&bcXf=bf!Ku}2tvB6cG!&NYsgh1#+AjAfBfl7V=!aIB*^wki^$60ZOK+qrv'
        '1cFLJAP@)yf=WUl5C{Zv*(zB-Y)a<ncD^jvUnUQmYBnj?)6MAneGx@dArRhh2Z5leXF2nf+|7bOh*b#Df=WUlkgPLD6c7SIB_WJ0A*dt~4nZYpSrF=-GD9G!'
        'Bm@Fs#T5cMyAj>ls3h$g0)apvWTS*YAj~Bp5LR62!6-B2oNG`LnGgsnNxOzzc(h1j6#_veX|pIhgc`*2cmtJ$Kp+G3MckK!Ku}2t1oF|w@Mt{*m4rYb5D4Q6'
        'R1!kVf>4887X+1rKp>~r4(>}r7zeV)6#{`kAQ0w~m#&*=J%m_=5G|-Ag!qS0gAfQR$%-okf=WX0JZ}|1C5dgkK@CFiJl<f%6+(-kE+BXnf=be^Y5S1Ns&^t2'
        'f=WUl5Joi+2r3DIK;HMQ0(cC<N(d@>O|{9Kf>xYYC5b2q1eJt9AlI#T=r{zGgfQ}lyw_Y30)e2Cs3ZiH#A6T$Dv3%$h##T_0zoAq5D1zGfuNEQ2!s_^2;?l{'
        'nao)b2m}J5H)bvgfp9+>0)e2C^t$xA5C{Z<N<tuzs~-6<qJyB4v=Qcjkp9ua?j6W=_s{I!fj}S-2!y#L1Oj2z1p+}OArJ^}6@WlcNyftv2m}JT^7Rwuk`M?4'
        '0)bqhN;12IKp+ribEqT)LXQD~Ku}3~9tbK4AvU;*3%d&Dk`M@e2!z<6E>KBgfHq5P;0*`_m4rahAP5A4N<ttI2n2#kLLd+b1ac-SSwE~D{8IbFpX<LFZKl<-'
        'T+dgd@Ap=nMz{0$#h1ytnywzJ^_TdAJ<Z)O4aXdF{Q9xHaQoEP$2x!Z<Ayjj#b&jhRqM%P^=Up`RFmoIVY%JBR2(LK5D2eeg+Q3}o#oP~WV;0fLaaiF7E}@f'
        'fn=RIqJR(xDhXk12|*=^a0n_%%Ysnvlo<j+B_R+9E3Od8*^TH(mkfbGAP{tuxg-R_ToM9-ppx9{VHQu+T}8bUnGjU+`iR0CkgU<7&>#o|m88uwVuw(Jcph({'
        'k`M@FfWC<Pk`M?g34uU9+87?KhoF)W2m}IQUj!-%VZ;uh2DvT>DhYu=POlx@mxM45WREKZ0)apv%q1^fH_>_su?ittP)W!&5$^cYgFzq=R$L(vR1$*c@y6w<'
        'Br_W3k`Q_)JdZa}NeC?hLS5ih2r3CV&siZeNBVr$G$0UE5(2pn<zhwyfuNEQ2&9j;qNEU3$xzAbu1)3?wBo!fNkl;)s3Zgexo*8f$04XBgpohwz2=e-2n3b9'
        'ru8~@076hn2n3acKp+qZ1eJt9Anb94Ku}2t1j33d1k#7_B*>Y11_FUVAoRw}B_WWrnH93P83I8iA@sTs2n2#kLLiXy869z55C|#>fj}S-2r3DIKp+qZDhYu='
        'Seb-CP)P^`(nk|fNeJX4s3cEELLd+b<m}c@m`g$+5C{Zvfhx&55(L7ED}>n`Z>WPn=rJG=2y;n#9tZ>iVH}7`QZEn)1cFMUl8{S$Z$Ep9>E-YS1cFLJAZQQ-'
        '0zoAq5C{YUK_wv&2m}Iof0e8sHYIa(J71RTFO!E&HJg;{>1Oo(zKEi!5D3p(LLg}BS<XBqce5Z6ViiKPppp;>B<su(1%yCQNeE+02r5a0Lr_Ut7KD1I%n%4F'
        '34uUZafLw6ZbWxBDoMMBKp+qZ*(f0p2y;mYgcVnMFv<)$=NgnmCIo^?(yk#F9xaksg+NeA+APWrp$73h-asWG5Xb<15%(n_5L6NZfqb+vJX#MyB_R+91j4ui'
        'm4wi;Ak-k&1wkbt5XkAZgZq*Y#)0f{g+L$>2!y%hrRyeI4<S||L<=ejA^suMAOwO+vf>JXppp<g&szmhNn#ssP=gRWk2hFxh0r3X3kY6?ppvv}+CJp6>Yd1h'
        'ppp;>gi#Fyf=WUlkoSG703L&|5`s!zQ*AP*pcUs;Ng@gYK_wv&$aU)-Iu1c4A&mSX?=_c%Kp?0jDhWX)@fZYxN<ttI2n2#kLLd-kjt~ec34uUZafLw6BA&^d'
        '1%W^y5PD<gk`M^HwjdA)DoL+PuM2@dAgCk+0=epu4<kAVDhYu=AP@*D34uT$5C|#>fk0T9gg{V92n2FInutn5ARj>`Y3UFM1Ohoby<jd0fj}S-$OWn-vr7ns'
        '6;}weIo?nQfzV?>AQ0w~^gIv<1j0BFm84!E5C{a7L?t1-#}z^^2Z5lH_zD6+gCG!85|xBNAP@)ym4rYb5D4TLm8>7u4t}Zq;m`Hoj5gD1S+3`+(f2p1VSRKv'
        'k6(P5tgGqjv08tLKiJdU{nC8&V~IaFCSEx{llnTl`fZ3)Q*2i2S+$-#R-fk6MKzhO9+un9OT}T*2Z8WH00@Lh-&rn=O14`-AjB$!Xh9_*5J=XUBMJzCppp>A'
        'mJn2u2#27Ov@8hqPMIMPR1yM#u;L1Vki3JDEd&CAKrTivm`g$+%q1ZZ2r9{pm{~kgcTx3DWI|BM>mv$pK(a=QLW3X>RFXE!h#f)=;(5G*N<tuz0s12DOF|&1'
        'Bm@HaXk&P^9&(8)N!oe{1Oj1Pfl4x$q-8;<L9Pn|K_wxOOV<wWOF|e2vd0wyfj}S-=8~7Ln`k|RScMQRs3hc?2ya552ZKN$thhoTs3Zi><BiKzNoF+6B_Z@q'
        'cph({k`P)1gu1}15L6O!p0h$`j`aDgX+R*TBm{CD%EgQZ0zoAq5J(?wMM)v7lA)5<U7O4)XvKL|l8AypP)P^`a@~4|jzdsM2qS;Ud(9;w5C|%HP3v{+0ED2D'
        '5C|$szsFn>GK6m8F$e^egh0?l`~!iYk`M?giEcu;CxuFKCk_IEK+q}Xk`M^9!al!&Kp?0jgkBc{fk0462m~_3=!olrKu}2t1OkCTP)P^`0)aqKNeBeO$|MAW'
        'N<tuzKAMP1LLeVOC3!j$0)apvXSaUBToM9-Kp>C{R7uv6AP`nuA<X7@LmdP{j{$)|m`l?0Kp+qZ<3LoBdVxS75L6PCgk0i#``JrOFNZfE5L6NZL4zO=2r3DI'
        'Kp+qZDhYu=AP~s=t7QGKDVd|&`LbMpnLKQ&*`!=gH>2<OMHEeiKzQB~0zp&Ha^@+yn+1Uos}Q0Em4rYbS!a$YAOwO+LKs^@P)Q;jf=be|Ak;f$hConB2n524'
        'D+F?OBf7IuN!m380)artMhSsHm`g$+thmyHQD(?F*PtXaArMrOb`81kXpzJ!1cFM^W>IzsHHhc&1}X`GKnCcGxGxETppp;><fDz@(R#=ws-z^gArJ_JaRn;L'
        'T#}Xrp$54w2n3acKrUQ6xGxD|9LOG52m}IwK$uHjx^ANN5MmWVw4jm@;vYf{LLjIlE3Oa-Dha{!yj1{|B)0JeH3-4;c!L#J2rYuTfZ$aKDoMMh?L#iB-ib^I'
        'DhYu=7}Y=^s3ZgedEd7R;4ug*A*kdv)h2TaT5(>LB%&Y?R1yM#T({n#;}BF5!pI-;UUNwZ1cFMUk`Po9k3k@)Bq|9Zeux$b1eJt9AZQ{4f=WUl5LR3vkh6$q'
        'GG{>`5D0|cn7Jeb!u@Cn1cFM^>(c8&AP@*D34uVadgQ~14uVQTAP@)yf=WUl5C{Z<N<ttIRwf}3R1yM#oR21=k`Ty8P)S-k1OkCT&Q33wOF|$J2n2G0D#`2;'
        '0%64!!fcK=)IlKh7!U}Axg<Rg1OkCD4n!rX7YGCbK_yX12=8%)(91y}s3g9EK+qrv1eHW3ArJ@z0zoAq5C{YUIYuSxhqZ%WYJd21{Wqh{v|5(y`D*n2jc!;U'
        '-Ol3|Unc8nx_YeEU*Zq;G<Ux=?|m%4JMZ#wO#OZ2>!*Ew@Z*L!HN|GNo>l9~WA$l1T~w3l>S4Lvyi^<}eGmvQ1b{%8^qu9>sARhZ1VXGrh!#{50)b?mIii3N'
        '2r3C-YzaXniEs!iNy~yz@01w=K_wv&2rI4-2+2Db*+L)?2;^e)g1ICF!dwypfuNGih?&I`br)6dL?#54ygs7v1|(~=C^QHHK_zLkjMyR6AfCq?s3Zge8K5uX'
        'z9a;KN<tuzk2Z!!>mjHl1OkCT*cX9HLKv|_s6nm^f=WUlkke}i_az~W1KHyWfj}S-2y@9x*G;q@LaaiF7E}^)O@urC^k5JOgcVl^1eJu~dAxDCD#?t7xg><%'
        '3D4sVR1!jqfKV5B6@p4a&U04C%<=kqZ+R8Zj}Vy<R1yM#^j9~02!WuI5C|miToMAg?o~2W^15r2IR&jauSyb85C|#>fk3WX@6d4wDhXla4|%V-Bm@FMC9i3{'
        'jvasyR1yL~B~eLK5;BBt;xPyWm4rahMEnDRppp;>Dv54FSZzZkS!0AiAP{tlxg-R_tgz2-AP@*D38B}8Kp+rQ5(0q?F*@S9Adu@*Ny(aj;%^`yQxn;}1G(=0'
        'ncX`O2m}IwFqectAgsDTAgCk+0^zL!5C|%HRV&XB2m}IQ{e-zB1OkCTAXlN1%q}4i2;@A8LM53?LLle4{sVzPP)T|o2r3C7Hn@s&xC-Wy5D0w;gxH`iP{|KK'
        'c!v*!z8V7gI4iCY2pR-|Ku}2t1OkCTP)P^`0)ap-TP5p<P01YH&X?u-%j98G%_ik~x*2`HFQRBF1i~BcAP_Y5EN7mQyIBwju?ittP)P^`l6B^Y0zx3DB!sag'
        '1eGMhA*duR3qrk9W(Wk8gg_vyxI!RjH=;Wmm84xmAP@+IY?KfPgt;UH!ip<B7-fc>a}7!&69PdcY1fboj}}R+LLjIlZ5CyRP=k0LZ=jM82xNf1i2ITd2r3DI'
        'Kt9?S9<7I<k`M?40%2T%N<wH^5NeR?f}oNR2;}tI!F@>x<3RSfLLd+b1j1bM(sdK9hY+g}q6L+N5dRQr5CTCZS#gCxP)P`$=dA*$B(aS*s6hyx#~ZA;LTC}x'
        '1q81`P)XV~ZT}-b337?gj}Vy<R1yM#Fsgw-P)P^`a&B`;2!z#dRPu6blQ{*gIIl_)Q4k0!34uVaTkp_u2r3C-<PUkTxg-PvK_yX12r7xkAP`g%m4pyKL<<Ch'
        'N<ttIG!X(pB_R+9E3Od8S;RA$vmg)%1VV4jToMA|el!FEK_%&R>2)Cx2n3acKp<B=@?k^=K_zJ;%mE?&qlMi&kn8TB*}VgSKp+qZb4dsU!m0}df=WUl5Z)>P'
        'fuNF%hanIM1ajr;C(I=w5C{YUxj>a<b_sz%Ak5}aNeF}<0|J4dlJq<fR1!jLa1|GJ70e|e5c&`Zu|Zv+lEeUQme{}>5C|#>fuKPU2n3acKp+qZ1eJt9AP@-T'
        'OjNRdSUdQo_J=>$e>2)lt7W;KuSVbBn1=Py?L2<*WwNfOtH)~nCH`PfbN5Tb@p&D~H;(Za#~gp${y?0%e`ttPQ*2i2S+$-#R-fk6MKzhO9+un9OT}T*2Z8Vk'
        'RtSVi-&rn=O14`-AjB$!Xh9_*5J=XUBMJzCppp>AmJn2u2#27Ov@8hqPMIMPR1yM#u;L1VoZX0ybjc711Oh=fnM*<-%q1ZZ2r9|F9%k`G-Br{(kqJR1ua79a'
        '0m&LI3JrolP)XV>BX$Tii0APJDhYu=2Iz~pFA0I5k`M^wqmALwdI%~Bfj}S-_C=tQ5Jv0}YLM%Kppp;><n-FXeMt!8K=!yoAP@)y!d&vwbrY?J5UUWP1(k$c'
        'ZX`?Y_*3un!w?87t`G<+3BmJt<BC+08O>>Yh@a`f@CIHbT3B&~(2l4J2wsJtk`U&Skn8C4iA)G834uUTm5Uh-1cFLJAdo)VijqQDB|{~zyEd6q(2Db_BoPIH'
        'ppp;><hu0^9fzQj5Jvux_nJ#WAP`jYn%3*s0SG}QArMp&l|&^WL+B<RgFsM82n0>UKM)8i34x%J=q7~KHdK-|MhFA~L8q8YLLkfv`}_t1fuNEQdR+(v0zoAq'
        '5XcatBd!YqxjvPYtobMY2J$gAk=;9x>+YY~y#s+jAP@+1NeBeOstW{yN<ttI-YNirppsX$@(h7MAQ0A1m`g$+5C{Zv6)MT>5(0rh&XXuqlDQ-Va-Qoy5C{a7'
        'r00R4k`Q8pt2l?NU@i%PTvQ(-dG`)i0YN1pyu$}VUk!n<;tGL4m`kGU5L6NZfj}S-R1yM#Kp>DSR>}HdQ!+=l^JTgIGI`ikvq`z0Zbsklizu23fv{o=fuN~p'
        'IrEg<cY#2NRS407N<tuztTRUx5CTCZA&e~{s3Z{%K_zKf5bB*WLm;Rm1Oj2j6#_ZC5#8CSB<&gkfj}T+ql7>p%q1ZZR$S@9C^O`oYfuuI5C|$syM|nNv`AtV'
        '0zoBdvnV@+8pQK>1C@k8AOrM8+?RwvP)P^`^3lfdXgvg#gg_t=2;&M=5<<&@P=j0-1eJt9Ag9+3?n^=#2eQW%0)apv5ayDXuA68*gjj_TEvO{qawD15IqIE$'
        '7y@C%6#_veA$T5dppua5n^Qn&UwD=4LM0)zBM5bYS0Sh*gt;VyJ|9(rppp;>gi#Fyf=c2&2;}_VDuBlztc0MF*HoL#DQLxcRg#E;Ku}2t1ajSahmJ!~NeCl<'
        '$a~EtArJ^EiAq9HNjwIDppvL0g!my^AP`g%0)e235C|#>fk0Ssg+R_Cp2?gAfj}S-dSm925D539ArJ^ENv}(<3xPl&s3Zgex$2P*BRU8wNgH7f2<aa!?B0P~'
        'cmK@p9S8&hfk2o`LLd-UT_6xt5(0tnRsjeEm1H~&fj}UTD_=ihE(w7^AP~p}swA^Z2m}IQHit?=AoLgz2n3a+=YgP-5MqO?xUj2WE(w8LR39RF_YPM9K_wx)'
        '!v{iN4S}%Y3V}eFOQP%$R1yM#Kp+rQ5(0rhAdo9o$@*dK;Fqr-e`Qa{zdTtRm5U!&>-qN6=h62!qq~R2;xCrf_K&OeA8yvwW<Gl;7k@D=@5||Y`{ic6df3jF'
        'Ki>Q?{{CjVT5eX0`K;W|SIh5i?&iz+wz|1rSNG+*nk}o%<}cUPboE%Rzuerf*4w-I<JCXA`BXiu=bP<(dh>99U#)L$R}ahCcQ?z`&5w)KZMnEv-EZfg%f;?|'
        '(?vP|JbEtYqWZC%ewjR$Ur!m!`}6bVjPA?LrkX{tT|ZR6I%%|-uI{VdMU}g2TFt7PyT$5{H}MqZa$0S^yV>#8dKSwtt3H>@*<UVJo9)e}T<pHAp341sHH+83'
        'm@ofuvzb=Qay?(&eD%h6H}mDT`Z50bWA$l1T~s&GM$;?t=wZ2y)~2g<^u@NC-Q0irvYAigWiHBXwR2LmQvLPA)AfFLb32dci0&$*e|Kjsf2@A<?5;W%^D378'
        '=JsLsW3}BmZCNg(E9dbK=8wAztg7wJ=klld=ZDXuS|!I)-OYb|i1jjw&aEbk`RDm|vWeBRoNc0yv=h(4HL4cnee~tm?<UiSSn}m|68~@gCH_*3jnhg<SrmmS'
        'l-1h)c8bk*T}GcwrmN5Qi)!b9$@-yQPxIydLp<%LQdzgF8Kp`&yVGhW%+#4eTA>S5s#z)SZl$>^>|HUnv)MFwY5lGB!A`xr4NgyQ3+0p;eXZ+l^;6BPofTSo'
        'IW?l3g|hVVucx=l7h053hoF`7(f+L{Z?(OfX+NuEp=Uc#gxRese={3vGKN9TawSX|yfHIhxT-Qj315|W#u({KednDO)!o$T%3F1(q*bDtmZi}0&Q*8utluoJ'
        'tH*iu$C~Bh&P>gn4^MV{kk#GYotP;*b@Hx|-g)T?t8`JC$_p*-f^%|O*`ko4ntAul71J2$-|YVUwdIfg;eY+hfBJ8K|Ns8?-~Z!(`4>O@@K68uKm60*{o8;1'
        '_y6-x|Mg$}@WY?}&wu>W-~PLQ{M&#15C7?Z{P4p+7qN1G_~9S^```WPKmVKOKl|YaVJFYt7~g-%>52X&+f<9ErZtI;wOUN3pQ`B}el28q=Vd60>eiJ(1Z|~?'
        '0j5G(=+YK0`tI)5NFk!XWAsg9uoc==rn;LcT?Xl<qhGtruf8p3<^8r15MEEU7Qx@inbCTB=iIEQ?#f__a$3%OC8pZNK#s+@n}#wtJBxuCbSSlmVJ-Z(fQTK%'
        'u4O(Izj2Bf7SW4$q6$-S7cWIAeOKI8GpUSM&XvOJS*(EIZ%bc_N|a`5t14(Oy;p_$c8d0vzx%<bbyYr5^%X5+kUn+D^S^oO(I%_)q+FJZFR|B|R6kYIhhMwm'
        'de6I4k;$$}KK1^w51TxP`|fJ$mHn5EKI8eP<KJ(hy>G$%?FT!@Ob+(+dwteZFXg-og^QIdOelo^y7)heo#5(rUXPXC@Biv|^`4}5*3aereN?<jEZqEV{@a<K'
        'y4FAcv-to2KkXGVh5'
    ),
    'solutions/I008/008_medium_3.json': (
        'c-rl~&5k3xw&yo*px+^(akXynGZ@=1;rZDYLZlSAOXsRm*&$_~U43u{wkK}*0|q=b47YpW9yDNhY#4qS-;c*|D6?u;gff!~ilj<X{x;4*rGCo%Gssw6i;KY^'
        '|N5{0)y>Uhv#qy}o5?RXle?zgEN@rM?0&tSJ+$km=6<$**e<`+tI4P5-(BDSxtVX5Pfhphrf}LiIdzp4vMej{@+-IN$NNS1_5I^&^+JBD9|oWAmhEOc>x%uY'
        'na$UmZTF>6g%NV9blFK3LYng1udbSA_x+!CpKfmSr<Z@tw}0ige~UB!*Y5pW?A7DFzcYd5n8@oiNB*98=ilO;&!P8CMz)taP`)_wdWuB#Dn?$<yT8Bt=kH&-'
        '%tPBe)NQl4Z#KJ5{nwY@m`L4y`2PD7sdk@sAO808SDSfrU$@KkY_ncHZkOx(&5vI9O``W(J*nps*SGcUa<$xk-F-2YKfe0IU(DKOzJ6>sJIA4&Eo3F8odfCq'
        'S1D_L{K2MapPHTfkew^|fw${zy_zkWFZHu;kyeQxU#?z!$e+H0o8HCo^UwZSnTS7@ZcGU>!)4on==UH0zGvF)qG@Lj_4e~-XnegNdwu8IU)Ak=@7KRoRDaq>'
        'PP{^@7?Qu=`;E!JeXQ@dFa1!e{&#=-@uB}mM_p^FUR{_`<1b8PyRdJghW>w5_4-=PD`fTf%Xek2%MZB<BhTV0vbBYLZDW;vjf&SOz!Ig&W{I!+u90u_npa4l'
        'g$<mf^_|Xj`R=tdeSJUlYtLW<u3qW0Yy1!=Y>Ql%uU=p4*xnEjL$bC0>t-#@xC#YyTzkou@8m^$P2n!tbV_;AZl}s<I{{abZ3LQr7=KE04X{I7{%j|34%d2`'
        'K2x1ERG)({I>{I!-w5uFJhT+~1GCka<JR(J(I>H;jB)Je*p9R(_2=g>+8k@tr^w`8zPY*pf37a0sRL>xuB@9XaS695WEMydjqX#TYnQL1fOV;_-JI}djIB_>'
        ')nE4Pr?O|67)gB&8Lm>7Jj0|%O-^3Pl)-5_i#t(^rjFoRoawk!UR?%|AP`67UU74}hNl@n?}@mvmopbA>{&U&D66;cTKyZ#Rqj^nzwBM=pfWG(Sq2NczSr=1'
        'R5PUS_>I2T2vFZkG!m=t<t)dmi?`JG7Q?)^(B(*VlS*B_sb0RT-k+a4Qhm?SBv#+^S&7xHPNc2^)%!z`!|FOzJ?Prao1Wl(i|j9_IZ}P^=}Bt!BCC3;ma%Wz'
        'yGUd+Z>!6!>MEzYPSu;rKzr{mU^-IWWA7={i>&IYTE@LOCV2m@s(5vgQ(RX$)vZdTUIm(af63U9>K=1Xp<d)vH>p}iygf>NziEVym-mE^B=Rz^yh<hi<|zAp'
        'yXmL4$EuemtGsVukV0Ojl9z#Q-pP1*kyYK}=u^mhJbj?N3UvuCfxOHsud>Q}29<&GI?UsgGG5)|aZ<>83@3@aOeG(hz*Y(5Jwu!%@<mp8ldN$<lh`V3vaAf8'
        'r3~z}W#BYr3VF{wWuUwZb2+w*SC^^Ot3bO+BA@x{RU&y=ggUe;Uf$=>Qpgus<xR525rJ7-SgevFYowJj@an^+65f_KBCov6E1znfMXJDOFE)XEDYDAvRrlmo'
        'DdatQRiL~M9EAivnbLuykQDNsQAnV?33NGO1I)MOeFMxC@-nY{s?oQ!fi6edczKV@Ng<zC-Q#jn$a`E)pnMr<_F*$c@5swk@-EO}8W%6`ahNIOJq|O4yl?(B'
        'g}lltuan){Dsb^l88n}uLRUTY-z+&+-eZ_4<UNL&Lf$t`mqK2pk{5xoP$iJ}#KIKvdDVT-uM^1o9$<&b%fL>nUA(-f(`pqj@9DHD<UO4>MdNsugrty{?<Wr?'
        'UVZO%s^isF=pZMByv-`_Ynue}zCliyeCPu!WfREDyz(lmyl03OC~v|ZJ4hX`E>o$8KCV(>&bSO*`=E<>d68A!Ge}4w?-?Wn%2!z*MC#DhR>~!imwDw?R(YSp'
        '36l?f>Yzmed6`#UrIHU_^CM*fd6`OHhfZLsc==LfmCvj0o4`yU@0-9(An#lKY7!WZ$SW`N%B!sMzNKzq@+RxTW^J-AY}O|0!e(u<E^OAJPkh1_@4hYXdBZP-'
        'yfInjeecPI$%j6Z5h>(lUU`*DK6pWwNgyxt%B!sM9)~=Tf8#Chr{?o=zH0Vf^zQ5R`;`2^$5PmLe(wK{2-Gx*uFYhwyUFmkV#Lp5+BTI<%82@ox$i3Q`bCC%'
        '6&F(0D4jRF*?fJ!S+AChdUqhv(53Yyb%v^6;?Ht~d4{%+N_7fQ?o);${#L)&p6`ATF0gs^8F=oPo+>hX8lA|Cq%swmNaroDwr%VC&0W(Tvm4L-da*k}?fKuC'
        's3v*#%^8#;#U#)EIfGI>Rf*c@W>AQp<k>T3cvnQKQjD(@H_5Zx$gq@Rl4oy?(RGR1Nn%)v=kBX?rI<;c?HR`QmZ+T$M&FjW9S;V@cp5D3-Ttwq#Jwdy+Q#DE'
        'mLFYA+>7U<Z8`1*^wCZx?p^D#77+K=^5|O=_xAEw2T-Le#peM6iz$yB$Hcu@J9;1!R*Wo;yfsy_QoOe&>cz%9okq&zN{M^bZnQhI>57r*iqS`Qnz;ACMt7RH'
        '_rb<mK-`;8qb(rrEuYaA5Lk?FsOj+laj$NSPXQ7ZQ=Oz3pE-vWql)8hP29T?quVTDF}^m7dlh4R=9I1&nXVXloCU<KgdaQBNLY%`&f;E57;R^P#i%3QX4G2q'
        '(QY$vS#^12x)HYwcXZzjD@GT`HkylB=`?!A!6Ylio7N^Q#!ND;%o{(ZQ85dl@=OM4d)z#5+`^*K6Tv2G4b5mfJG5M+ZrkNky_#*8U-s9G*s0Xk7E+d#D+@Dt'
        '0mx3B(W)pbV@hMK?R#}8r^e{gDp^%dy21?}rA)06)*5FkBVDBnHTFw8?TT_n2qDW-4ocKT_nj0~QB^`HH@H$Erm}kH?{?pny0WS(%L-i$3{$wNmQJanP|~Wd'
        'KK%zj#nh>)D7r?lPL;~_OH^iB*itxWO;wme4>c?EUV*CY8ns^wJ^a$jp6EbUs;SZaOYK*(nrcxAr)?>#QkAaXre><&y~Sc$D(jpQ-S@`n!GbE;iCQHJtz7Ax'
        't_E-YNj<f;e>MFtMOUOUh1&^N(u!fT%I?d4vkvZu-Cb;V4^`K0S`8Mh?Y?vUij>2q>kPH0+AmTRQ)S;#?J8nacd6aCuBc=+xFOn2g{W+&TDd}*!5?<k;bh^u'
        '%A3k+YX*^3Rh^X=yBl5U(us1=0-Z&Q{^i(yzgN5Kky4AU7M)2CO`vN!VPtp5WFgA#uIOQrvg%n@HS#w5Oh?G6RDDw(cI0BDOm}H|VD$D~nL|eBy;ohgQ>E<w'
        '$aFVlbXOMT)Kq;}HuiFcSFXj>ihldQ;fNQ_s{Xp?fs0T4%+HB_e#7S4X1;!E+TA$euRq2hliSC|Z_Rf0xM>#8<Mr;p-ulwIw;ZcCSeZQ3o0mV>wvSD(;7QZA'
        '>zAbt{iBQ~U+UjyyCaEaZL?V}9_!U^6~g!LzYSHsU(_GvOg8i8zHXQ6!D52RL%Y7MZ<ni=F;6l5;lw8E+dnt+?eeLa?P~kjZkp%R*cGx8(=HHo|ErY!5ojix'
        'rhR&@ht#F+t=U*_yJ6Cz`BL9Me`$Mj43pJ*v!&~v>(44?&6IRwO31N}dN7K6tNT7D2eXHI`*|;JoXH9AGTVunrHVTOF5gj}r#Nk||I{Vz<p-VlC(q(4vbBYL'
        'ZDZBzqadpy>ilSV*(WgPvw@SezRPy%<|)odR{HE3Kg0>!BG=_#_=&Bro3%9KDs&D9ww}WBoxEtTDcmKSPAM<i?Nk|U=Nt}`Pd|)5rMU*!p)G&56F7%!Jx!mf'
        'P8zDu!55um453bW>U$~j2WG1;$F1edqEBKw8ROW`u^nko>d((%v^mzOPm#&Hd~<aH{#;!~QwP*YTv<0&;u3CA$SjZ^8r`Qv*Dha2fxSI+6I{DF;msIZp@6Hu'
        '?AcFc&oVKR`W!M`r7n4fNspSGypkz{({vVhq83dZ!L>NkajCqz3?M-uj>x^@=5!5DGk)F^abquME>PIBa)eP<Z{M~0H<qjH7JD7D<ITa-Gop67Ie4Z^0(H-k'
        'E>ZjE96SO`#H$;XXIq|w+tWtv$8&IZ+63yJ&1n;;+f-+Ws?eQp!?tM;Rgc;K=-_GBVf!ALz{9Rns25q)Rh}K84(`|+W-~VQ0H6fwDyO>EdG^RUXzyWrW0isS'
        'o<hCIs;=_v8g}q-9u==Ha*F%T?~7NrD$fRI2hBZdXS0Lmo<hCIscuxJ-PjTz(;$kh$25o{>oE<Y$a+kJ5MgJe#qCY^EkiI_<$VK#6!J3Dj(P{(eB4fYhx~jB'
        'b&sP@A@A|@aohhLb_p(lyv!@Fvda4o<%!x8@sP)f+Y9la$4MdYF`OjwGSd!@2S+$n0(s96Cy9KKRo*0PoX{jT?AS+92F_B(?PGaxnlgpFXPz=p-i5gwTgI!)'
        'RO-RU6{V2ReDx}kyevW;S`{zvb7(2#i>&fSW!k3oVAdA6KdZ<ZX{8Lj`oMi(Lr;QDA}{mGt4y2X9(?v<6UckcQcWSBSKX6WrI7dJRdE{x9~_0mZ47*H6p}*T'
        'GYW~@Z}_0g3EXHn^fb~W@-nZy%Crmf;p3Zayu9!D<^=M2)qTe|Cy@6Y-y9|%de&*!Opy#d>oic_1v<>Qt)~w<%oOq-hnYg&H~*SKUS*Zn$!={GxcH_F+p#!w'
        ')l=O5-Ukgcg}lcwQ^@<K=~Bq6Oq-q`jD;$JyeAf>kk6~`dw!ij-uD1IY6JL#oi=Vy_Jf@^ZZGzOoi>HMr_-ir9M6)F6!P-@<iW(N@4ZfSyt)b<<fM?dS>=6g'
        'lR(}#$cZ`=;P6D0O&~Ax%B!sMo*`PGya{{kAa%UDOr;+BxJrdN<1%pVL)_UBhXx5L)IEcQ6!M-yLZEz=^+BW#U2PS3jz;LvJBhr?D(`bRVe+9*9kfUwFZ0T)'
        'RPv!~exytwFH_0u&<RWxFJFqR@_E&L6PO9)eG`}o<bA7OO#;IadF5qZd6iY(x7006-eg_atWDO1&DvyL*sM*~h0QwjiBH@?O9$WZOCfJeR(aoha$)kJ&tyaj'
        'd6`#UrIHU`&}9<H%e?X`tGve{A39L%srkH|ulCOp>+ALVl>ETQQrLHX?*EPm)HI2%&19~-$?&&g#Lr{eHkD1vi29DX?<(;6MTUA67gE+Joj1JMe0{%J_YOSz'
        ')7z3dL)9<wXF0+=L)%BCIt3{ADMJx|tKVzScRvUh*u44-Ja<e_6`4JaPUJ;WnTkxL^OjfJw)Oqyu4#|ijc4?^;8FYLj6N1TYX6+EC#gqmbTjtc;ix@hMjt!u'
        'V)kDdmf|@^J!-d+(PtY+?X5AoE>Sy4j6SMer7Oiu@@&sAwzov>bTIn1#O-*H=g4s(jw>bZE&0(l7WcON=wjktJRfb#aW9~cb~17AT937WxVM%^-<r6$m&ZDQ'
        'DqSf)4-i;PdE_`I?#0^C1DUX5WO3xJsgjlAy){uUHs<LxQXW@I+^cq@-I+~Sj7(RIKC;uqy$3eB)5N_GHr4{--h3Ku0da5njJANlVthkQj|Yf*bz^)Akg%BQ'
        'B*pm5Ijk5}9CvHt-i;XDW(kY&wOQP&7~?aibj8SY#mM6<AZ{i6*s(^!Qhat6_fo=WI}0pE9qBfs)|!uYn}N%!%Olf`xMjGb`({`%x;VDcT+B+R(K8MvSt;JM'
        'HeoSll4)h$_%V%&SqPP9GDzFw=7HlD7LA?=Hc@M6M%&q;<sx<4E}!bvY`grjzh*?}snpgMQkIn~3uF7&(0%EQRz+DEQyOdS;L&3-wS_7QU09=}9<-60S|hAA'
        '&Q?acN{{=hE3Oo#EDGBdCWRSTs&-RTN>LS6C4_Q=H<d&+)vEu8<?u^c>dLCFFe`L5FidHu#yZheurk^y>-w_FO`WQWqH6=|R5^IXK&xq2nsCmVsxXBfYIb7p'
        '6sS$tr2T5>;g?qSL<h1;OuNhbajAnFRZg|2gwwW^RjEqXFH)$f9^B%79jj@%tF;o{_r~eLiYnEqS|tjtT<HdqN={wTZ?^u;muh!63b#|Oq!nfVOI>td_S$qH'
        'EA@2OT*8U2*;M5Q_i^{7>sO;3wp?eWJy|<=jN7$NUv{r5Ms*h}%hDB<9ISOTb}B?=JJre+YG_uSZ8%vttF)=Cwq|f2%g)G)-EFRP*)`Lk1$Op0xSB!p?5;*i'
        'ExJln#tjXiYdT?M*V?iWWp_*Vij-B)uBwsu*lRhmm`c^RWHo4jVysSgae83%_FWyX&Aor4%4tz_rlw@q?y4BPpX%$yvg>gA9Uu1ol?<;~S5qtcE&qlCUNo!v'
        '>z?N=KJha@C;Isfn`@i-`l)Gm<AdICV^Z0@g#Z&%?vtw6CtB{vckp8<Gr4_S{MKw|kDF%k{JgOHueVIK?yc(TU&KSbdHI8F``Gl$Y1(%EvSOltBGTkb{rhZp'
        'veB$<Hp|6hy&7E2%Maf#>W^|Jn|X6zx6Ae5N&e)aUEkKX%hk)!sq=6@zFOb@xtVX5Pt9!Cc#rL-dCst%kXBAR|7W$XT=l~hOg2sX^jr_AOWj-gvEFv0twr;t'
        'zJLDG_NFQ(tMz7!Cpg!iRm{>W>Bf|hV>$L<Wd4>nc+N3q5B2u*UKl!)gW_ejgEvbRcamJb6G2aLXkY)~P1?&3Iyz9E#Z_c$3;Ei{s@Eq<Rz=h?)bg?qa?WQ1'
        'Cux0`?eNZ19JQ?U*)@KM6ShUJ%fIl0Utc$CX~tFP9L{|`h2=YW(Oy%yOE#TSUbNe(GTP2LoJpU47=KE04X{I7{%j|34%d2`K2x1ERG)({I>{J9o$~PbQsfWJ'
        'R$q==%a=u;#C9^qv7ci*(w@|xpTlT#tWlpLlXv;%>H_?^x{Rg{sFAp~ZaSQ?`gGD+(o-at_7Y4mWR^>-_&fH-waeF0Zf~pM1lMj(cr(UUDB$WZdv;gZvrPP?'
        'K8FlmsY{+g)1xL|uVhN(G@Zqrs6|tcP_#JHakrFb_muV&T~j6q*AW?L+|0J&na<B!7hvq=%!mqmR_-#&>g~H$|Hh)7-IBLswhuaZ6iL*!K?e`WNucgIA17)v'
        'qJ!s&iFkFR^6YVRaIfE}&5aIj^_xK5v(s+^b(`uyRu#I9aM+&rq3SW4NgX^oJZuvw6L@lX3iTqZy2`V?*1_$M!)(Teo~D#QUFB5QI?sk<2kkv<qp>p3-czU-'
        'S=CjZE!Ym8bfn_dMNV<wVTkeSR^{0(?x49xZ4-CU+*7C*In|BIw6$I0GcQDu^~?)VWIgjj6j{%_5F+frxwwt~zGVm|tGsVukV0N&+Me*Bn~&R;@Q|NRq3&_?'
        'Ddat#K5j3?!!E%kke7MoRaSZ52}e;IOdj$$aT`k>^f)QxJ%*D+US`@3^WX@lN+9nU;v|tTvdWuejT4&0hMl1)%D`F5xJ^M1PE)3k_smlU%DXU^W6OATnMytQ'
        '?57m+nXg_Yl9xrOL#yKDeGV;!e34b&s7!m_9?aSTH@g*CBdwHyS0A{EZs@VPN#tc-d6j90;e*d!Yyx@D!L%vl^QwFDsuc2`yee+D<%6S;xLuYHjzUt%dqyE~'
        'n>QbHIf1)2haT;kL|*2VSDCi7K71CojhFYGg`Ge?ue$Fn>;&?@v#`VDLl2G(n<<i^2ge4=yFiB-w~zNhhnYg&<1kam`{rL$$g8aKI@ztQ0vF$uVcS24u6l~w'
        'Ed8KirjYj-W(s-VG+hdLm1zh0gRxL0koUzx6E82aUcB%5bpm<c1MCFyo@Hk?f!&y#>Yk@zVd^r_oyBeaf6$%9ZTWxDou!cXxU&?E<5?_|LSDX~R+)J9z1Pu>'
        'S689KzZCK|tGusm63F|8e^EzI9G;@H3FKv7d6iY(Gk6V@H(?KCq>fjYsnkOs<f$-cTn5I$xFbpq4WCk|dxlRb<UPZuK=~@`BU&B04lVGwme8amiM+}x?{hd|'
        '@}bXTv`8Q?^UAAK@}aAtq)Z?$Q_1Vlsa+K>@5!lB$a|8i6!K1Il^0pnb>61;O-v_{_pNF+2@FT%m6v(tRaSZ562>rjlXbzmHdz;}Ym;@sx;9xCtn1Jxd2y$a'
        '9d!38<c-NH?|c6-Og{8kn@Axq^UAAK^1%!BOaghCS6*e6_c-K3r|vy9pO^F1{(*aay}?;qANbG}`_9jU1I7Y1O`>Zvnd@#c{H+-A^O&|xWs@?Zz9LY63>O*d'
        'Rh+O5bF|e!=M8T*U*B)mz2m(8^tPnV(9D<k^WYrKL}sW`opF`>46TU2)$g_EyB~xLybOH?o;#+eip*Y3pP4DjL^|pXueNRL`^{a`9<$5R@Ob8Gl4n1p;qlyJ'
        'l4oC}K`EZ9L~UR+_Hgc~y?{oa&Fy0L)ftxJCV6&|8GQhF)SfA$>k_p?$gmX8-B;;KF_S#oZj9|MQ9D?SzAbS(SqzHtG+5l84P#4*+x=j)jm7PPFuIty4FyKq'
        'a@@uOqn%9LJM?2MAntAS(YGe<t@N=Dph{PY&jSP&Qyw{viF;vs^gt%87+D;7YpP_WcyCSA3#)lLjg-fg688$_Xm@7Q6(iFXqmS$~aqsty?lf`l`Hi)JxHsBH'
        'TR_~~Tca%?uo&M^)8hf+Udb7s0wgS^I!Q4;a}Fy;702D0xOZMgw^_nsd~Fu@ip|*M+$Jl;mz*ao<urBih0S#L#p}(YUK$wNW#V3Z7&|yiSc<P>#=V0wx?=_w'
        'qmGO-QLh$^jx&L)=*uI!X56al(S0+l7+oCOXf9@H*jU#bxA<@LM36~Vig&glVKL$)Z6;20YrF$z6|)R3&s3nc$60gSva-<zV4_w~jW*{)i-qd8T|U*T*>?G5'
        'f5ni{Q>m>jq%12}7RL6kL71sBM#xG@QOeQ{f|M$z#^};2SyfKD!u7v&Q)`5^#@Wh9SLtzIbr)kw<BSkOmZh|VXaBDIPKv6iDj}2`yk#e<sjS}lyWMxCuB_^c'
        'vO-q_yOegSrBkXXl(ed=Ouv3^>Qq$}&S>jYIe0lnt7&0N;hZ&9VG2Eztjv4mX)|@EUkN?@(#oFbKvs#V(funO)UljuQ3<DQDXUVIu3x55Q$4uD{g$hyrLxW`'
        '(S2{69xSI*ovKx$(8`r=AgSck+IN~wcEu@ExSePvtr&c%i|)%_n+{Z^nRa?Ym%6iovMdJ|D)m&mel5yj%N1o`)(#%wcQ>RjYlk&4s=L_EY+O;v!8%uCr$SV='
        'Q>|Q~%wYLsHC0YlMOk*gp^O{Mtmv|{@M3qHD_uHK4x6W%iq1ew(;0f#b=2@LcUL2&7F{Jedmb7<*L1?j?rzCKl-(WKD^gZHyQ)UsVz1%IVk%YNlGUIW7h`q0'
        'i_-(6x9{qBP43+rW!=t)31hoEToh)oX2aKuJA*S---C_1lHnEWYHCHl<==3>i)K}S-SfM}Cw}JVL_fb_b8RzUKQ--cbkG}YOl+~Y2xMZ*eIl!UBGit22R{Zf'
        'liSC|Z_Rf0xM>#8&x*VMdP|h+-ip5dMLg7-mp|CHk4?Xvrft_Rt7ZD9oK3#ezt483mCf2_vs^sZtHIU0{P6vv{wQa%nK$=!yIc>>T$((z>)ZNvxq2Bmbsp}='
        'SL@q9H}mcCshRB>@3Gx9&x;?dD~0XCz3avn#Six}*);9bb1inhr?=>5z3oO?i{?vx|NN!x&ACig>&+HFaIQaV7qcdF%pa>93-Jd-!MA+DbAB;<sJEZ@f>74e'
        '!;d~_G~scPrHVTnGT%wSr#ObQ|JW|=<p&)GD$n97vbBYLZDZBzGh(YE>iBti*$24ivw@SezRPwT?<vl4R{HE3Kg0>!BG=_#_)*TUo3%9KDs&DfIiJGvoxEtT'
        '*<Y)6d8Sj!i*`FzM%xLvifkj$^uzd5nrna^+VW>RfpfUl)AX6@q@ns8e9=k95cx)MZ{(q+$RC)kz8tqU907ewbW!rP-B=eevJn?;&>4g4&oO9ePa0&-VF*0d'
        's82Dy;POo%1_T*(8BHBfBXMQjREbNtMIlpD+MQvI0xtiuGjwIoGUbu_9CBBsE_v=qkD7M8lF5M6bQX7_7EK)nwK&tkoxHkXw2Du*A`+Om*;>PMil6ta+t|yQ'
        '<rDU-9AT8z+jp)0jfE(?MO?>hhIH^)n5a#V4jxvNK;3gzQPkE-2T#2d@#;q9*|F*1&c#t%H67fzIDxun-{J)7Hr27gDs)riu=58()nm5CI(Wc+*o&$r@O=9e'
        '>P1#{m1ncCgPS>r*^CW6*(!m$%Bik(p6$~P+I!fxX=R|jr%*4ls;fL3${jo>M8&I%oZ`MCJLA=TCw9i{eRt5@qc*)eXznT0i=664W!k7O@d+NH$a;c@D6*d5'
        'A&RUgcnA@8_+Q+%h2Js+lU3d~Fi0UUGi|nb(9OqfvUtePr%?Ae`V{gWPan54<YAZK63ENE@+zym@4Tj{?J^H}oVaZ=4|<#w@*cxUA}=#-?s;&8Qzel13~`dk'
        '7g^;^vc?HbV#Cfe6=mQoW!x602d61h$b04~1La+q%dus=x=f`We3DfP`OH_Z63NRV)S*@J@;--_LcYi<Z&aood=F-Afm`>AtdUmAz^f135;*jT<0SGjue{2%'
        'U-H3cFE)XEDYDAvRrlmoDdatQRovdu2S*`sdqy7|h1hs?&mbg$y7WwUi+K6H1(6Z*p@-}S?w=ic$ZisOnO9zA+Fbnbnd&xP-s3J)$mdn}ol2fS-ghc_n0)9F'
        'zG1UmGV}=FKzSGF?BjM+Kj<)1$a@@S3VGk$aSC~rRbD5%wN>E4p)zb=>ChEhaog4(G|Uw89>Yu_@0(&wA+Iv+<$o|1ss!?$SeQaSue$Hqdjfgi!}l<G8Q5v#'
        'cFsT8X;a91I&BJhPp3^G?^(_gD6c|qtxO<qv&#E!Z321Utqqe8eP9)M>OtrOt0eL&tGs8J6DV)O9y>@KuP#%mhd!=SVMDYsaP33fDH(?XZ3=ZypiLp~3ABOo'
        'Rn`ZQI&`&F;E5rj!`CG8DyzKD;e^SDK6TI{fxOHsuTsf}uKAHNfxJv5uR|vRRlIyDvdZUG_e}yOkoQdjCXn~7el-aUN92{4dF54BdEZjEFnN=8VY4<_7dC5?'
        'bz!qMSr<0z(5EJGr!XCS!!L!rF<Iq(@5zP9hd$R3Ddc5dd6h~&ctMv*ATRUEtE}=KhkWR?v8U$qa=zL>XsoX{IA!PqA2?y(`MG$ft;T4IMAv3A*WG0JTQTD2'
        'F>RH~CS^o@$Natuy#7?SAx>zAGErHhbl&i0^Y#5^-8;zWPj5@=3{}6xpJjx37MZ)F%3Svtef?hD-~Aw5U~kZ8;JIbQ?}#(-G^aF0nMmg?ueNRL`^{a`9<v+I'
        '=o8SR_RSf60D9E^Ib+X^kJ{*F?4iU_d&Z1Dli0=VzcMVvb6|YbZX=@)K91U3V{~1jc9Ix<inmHvikaluo?&cniQ4I4^lgdT@gUE6<U$-*O59uWqirniZTZo~'
        '#JzYv+Lq&9Kp*X7;@-6$YXNa@Eswr6ac?h=bpTbmQhXjDu$c15aZKEcwW9|zVa3Se$Xin-E5&<jqF!vw(`lqUu9Ub}?MAyZo30p{t{8n}r?JUO@%0%S^U~1R'
        '`yco2(CGUg_nyq?`yW`0Z=mVv|8Xxrj86bu%u4yOm5Ez0KYnbUt{9oF7<pWq#Vv;(8_nWYMUSpa)cW7i#vHiRwLEeN7`HTXv^9qnql;r3&Bd%f8Jz{1WTkjh'
        'jfBORNv73O<0FlVS)7t5LD%-Uxw*K-9-}AcOw_uD(ROy|5q{ma%cpuZ+b+NCKgSn(YK4-ew5BknFoW#9`_dV$in21MG}hX|<Dg<{j4rK`Rpq2BT>ncqwMJNL'
        'oUM#>l^*w1S6->K5T((=S!V`eM7yaerKpOk5<<Db>m#C?YSaJ2;de@v%9T<Vw(2U=pOd%K?mA3mwH2i*>|mEO<)%(mMbR~Zb)7>0?r1gbep|TR9~Y+RS3;K4'
        'LcCL+HeG}E>!62UTG`Vas46ini~f}ks#s37sD#tDlvSxp*RO_9Q#ZK7z3-~7y{&Uf*g_ho2WwnZCu)@_bXOHOP*ig2WdB+Q)mKxkOyPE_mF#|@-*<G;ec5Z$'
        'fvnWi?(fQ?Yc<m~lBtH3Fh!|Lp@p)$)-%I~>rAw#Y6s8NrdqzE+Ev7;?owr0x}uVUwP(7VcGqsSDU^~@>%paVmf>XKtkTb|U<P-}?rx**nzIuuy9?7pW0db+'
        'jh?DfS6yclh3LcwZPOWXX=Hb^WM^D%c!#@7l~vEGs*!itYc{f&?%*G0Z0(@_#aNy0;`G4e-`DY4+`Bi*?E0JSTCJ;{6>`|8e0^A&sj2!7Y}BO;FIiWe`|LOU'
        '8{T)(tm?0OZnyZv&-|R|=QnJwZRYEzrriw=dSi`AW%r)UPORD|(!C;PN4|p}<Cw|q<KnkwJA2$Ti{}S8-G9AxgLQA2P5&Yu>dng^Y}?1CUry7u>z7B^{Ud57'
        'U+UjyyQ5}iZL?V}9_!WMYF>W$eo=pvGuh0W`?_7O2S-{=9@_P7eY;$}jGH<a_v5Se?Vp?ZcKOuIc8&MgZkp$W)D^N4yTH`_uTnjyJlQnu({nwf?nS`KcD?O}'
        'T8rjOegFKW?Pd0p)q1nV6P)YMDrzl^8&g7#^|6Ct`CH!LIl-7c)Z5Q{VdzZG<d)e^LM&C>(O&tEXgtL!YW=k#X)izMEH`-;SCOqP<ZBzNULWyS6;THR%WTIH'
        'p5$D)d^T{B)_2)XQ#{4lw@RN~<A*q5TjaX@3qOhTb+eXcT!qfzAkI@*zPs%6$c4LP(<$XeyPYbd?VQ6Q;pvC*r!?09JGAA`b^_;ct*7ZT)k#D3IryTJj3Lx1'
        'PxC&-$?#TRj$6x@MW4iWGRCo=V>|M+XTzVvXmhMlpCXfY`R3{Z{JFY}rVgl)xUz1l#3kIKkXax-G`dfTu3f&40(*O-Cb)KU!kaO+LIGEQ*|VR@o@HVr^*Lm?'
        'N?q~{lO8oWc_mW@r|B&2L@k;+f@^W6<5GEb89;(S9Fcp)&FLDRX8gP-;>KRiT%fRL<p`s!-o9(~Z!A~YE%rKQCzFGxB1G+Aa`33U1nQon@}l-dIe0vfh*vi%'
        '&vq*Zw;hezXXW6oqY2bKn~o+>x2evCRG~YXhHbwcsvfhi&B0TQ!}hZYJ(WF$dXZIK<=N@y;7+VzHe*9ifJ>mRa;j^cXYZqf_8zw9Q5k6ODb$Os>MGA}PzMiP'
        'QSs^`r?~HIvv_r@@@!mn(A=YTtU74!Db$Oc>PBVSWh?Ra`=ZFY{k|x&Zoe;ztlRGk5q9=f+@53KG6a)V-ZwBvAuluSly=a~$L)}I$j_%x_c;0#@*Yngx2@Y@'
        'm*5h}%e?X`tGw^9m8iY$4tbooJ?;*AoD}jN!$~49GwsZGaD-DOkoOF6lE@cX<xR52v00Dv6J_8mW!(OR2d61h$b04~1La+q%dus=x=f`Wd<;zr`OH_Z63NRV'
        ')S*@J@;--_LcYi<Z&ar3HxFiQf%|TXtdUmAz^f13&olId&m{6Pue{2%+3CS&FE)X^=Zwr0@_E%gc~uH|PhJ(b@$11+NZ^wx9XJX}A@3Q51j>h=G8wpqZ0ISI'
        'N#tc-d6j8@-NVQ7+IV^2vAhZ7^Q!xf<xL>(JC-+0KJ*OBu$dwmdWL17ybE-gaa$xGbeJjRJq|O4yl?(Bg}lltuan){Dsb^l88n}uLRUQnZg(BJ>?wu3$1qdK'
        '`=;qq$g50SjUSAKDuKKw7N(HTtL}S#oj~6A06S{i^@E)@Zol<|omQ)Oc~7TJA@Aw5DH_MKBqW8rd_Q?G@#=f8Qys6aLI*i1<ZV`YU)v;*_YHEw<U=1=1)e7m'
        '`oJoQyvi!?8KMQso3O_YQpc;yRO+FRt5ldXE(6y-#GOBJXpoRX-7`o?A@3O^1j<)gA4KZV)mDLLafA-NlgO*A@;-+XCLj9LL5l?PGOxT!B_F!xN6G~9GL^gz'
        'oxoJ_@}<ZspI6;Cftf(wH-VWz-naVIBrqJ2S6=3oS6StKOWnfcP1c3Y+GJhWtWDO1&DvyL*sMdJ_{1I7bnp$o6!OMomG`|T7bYM2Oh%-TmwDw?D*50AT_%CN'
        '%qy?5%6lC0p+m`@n$OGmYX3a4zTV(Cq7Qs5g?;De!5K_}nkLb;nap)J8U9v`_<2m*rm{&HQQtB5T?Jmh$WX81LdqJY^M*H@ukSbO-hoGddRtOwsQM-TEJv7U'
        'X#1#CrvT+XWhmlr^?U94?g!xln^&KK=Z@*ABD1H_iM&WEQ;~^u-tubOw!YuoHSICG@eEI|ttNT)%^99vEGBvO&l!7udDKQXW6v&*+B0VK(Zw!i|CM1Wo}<{K'
        'b{iReK62FF8l&qHwUfl?<K9)eQp_aJ_6%ctOVmyWqi;*xjt6;;Ef?arQsUl{A8liCZ_AG^Cho=a(Y74-0{Unt6Zfw5SPO`IYkBmoiF<o_tOKahmE!XNfyI<Z'
        'j$`6ptQ|d&2`fexN8Xw$St;II6ZK+ao=zj>aizq)YB$=Q*>uIobj9c+J5AhsV52)t-1}f-Eg<gAr_mM=_m<CS3kWR6H`MfafVfvT#-{)Yi>XdhjL)3Iic!UJ'
        'w<hl0h|z79uoz#P#l4C#K66S}j7(RIJkA2*R>F@RYa}eiXJ>IQC5*PSz+%*qZZm4F`DnKpxU9N7GTn$<hC8}%h83fWV;jxItaKVZ<6x4N;!SH47GoxvR_2W#'
        ')2Nt*P<bYUv^{PfIBsFl=!swxwT5Q2ogG>(Qn&5$sb0;t%P;$DMueV9ZEYcCS-G+>wto%Xm(FNal$9~1vDOYAJr+}AbZM2WDkojx`d_-KHNslsY-OaY^ti9O'
        '^15=I5kknal!M~5>%NnsDym8d<pysmiE1jVcm8hoU8yUpx}vPm)xa*LooeZnDheg7>MGN(pPM>W6-Czq)~Ryvf`L}k!j{50YpTK&dMH_$_sY|zYtVir^zch7'
        'd!hqbC8kFAuXIqya;ilooVKN`N>#dknL<tV;12g&u9}w0I;TYUy>WW5ph|VBR*6C@SGs|ul2dEnX*Ssvr%d5?qLs8_@TD%gFMDk|P?dUjq1_EsU8`v|Sg^MH'
        '&h;x%4jZmB(VnUuJj0zT`;KZ?52LzE?Y?zIB?s#qjhzZn*-o@_g))P`>ny{`!gW<QmDSb^?qb>5cd@(4l`fqq2lelaQM`9CdUr8WYSC4pGv?vl@7hfm+1)Bx'
        'h_bsKdnL-MXH?b5`|GtDSxlwso3R?yzZk32U7Q|RynR>4Yj3{$)b%%2N?lc^yCGw{uryOs_1)K~D;Zv~uBKM>TmB8-yJ%MR*FC3OeBx(*PW1B|HrF=u^;6UC'
        'h6cTn#zYr;YXBzl6;ZE%*^%$y#~@~M`?&b6+0Gs}&Eok<VfSBefok1b&(*(%hkEn!2ix|s>6g>A?fPY{ME@+L$(Q=~+3rlES=(%ui^qC3xSE$Ap8t9It2YaN'
        'v(U+W{pDfRY@6BLx}9yBRWsi<i`lmMeed_`)oQkxH}`eBTyJLc&&~WFp0&&$ztGP6T>Q}vF9W;5-~92_ZcNwz=8tL9=bQKC;c<5{>)StfSG9a<p8vFSuue{0'
        'Wp{%d=l-Zi({7h{%X!^ZWwpH9F7JQqxB2AXHSKz~{<7Te6rYcWn$`DRMSIIr2KQoeyX@-vb@tFU4|V&-nml^m_+_!Q4?pwsc|^tUPJC8B{=Qr-cRuc^`&{3?'
        'dXZw7o`3(l*9+*rdCFe6-8&(0|A=8e^O?_l<};t){M`RIJQMaMnV5Zh^KUj^Ki+TOIFok7Dff_bCgMuVf<Pej$`cX)@#;iL2n25lp`D46L`et)4}bPiKytqz'
        'r|%a;NeBc&rUrqKOF|$Jq9g=Dl*EV78W0HNs=d}J|B5IHfn56dL>xu9gAfQ&@}m*fHb5W{a>;YcB^jeaAk3mucUqoYlD5LOA=m~4a=Dhtb4dt2i`E!VuqX&5'
        'N0g+mK_HhHC229nc#xkp<I0K=2!s_`L=#$`C`nsEAm`~-m~n+b&L>KeIYJ=JxI)O(h?3-z%+5jZ%n-;mSte^-ArSlwtpS0MOG2({oCbkF=#^I#B_;EI5C{YU'
        'Axe@<LLe8LFR-2m0wGF5$l@W)yg{(c>}3%pA&dv`GY|-bC<!4hFyl&#K_DlOl8ovhkdKo!f8<ru_&TB_xg<Uo9|D0e>jEK4LWus%xMEQd$Z4V^y$=HUIJtnJ'
        '?pP*Kl3Wr3xw>4E7K1>Dk`PAzWEsRw2=|>R34uT$=Sg^CPL!ne=(G3-=3pV@l0?bzQIfj=fv|#wx<iPPwAHoxSb+~Aw$eV-lzI^*@dkKQ?mL9`fe<AjkPqf{'
        '*;N1nIiDy=ZUTWoAP}M?xg-QaCJTW;SmO$T5CN$>gqA0lgg_t=2!tpJfiUu?eIO8`Bm_d7darcWxI!RANeBc2fk23o5D0`^5&|JgLLd<KHitlX69fXu5f`rY'
        'dc>LKlI(U)A0$eWOG1c}%(y}z5TYam0*TLC8682cyk8I{ArNv&2n0ed34uT$5C~Bc0y#O6<dP7`2Z@sXkHe5Txn17Z?bq4krdiDDcD|YXvL8f=saH31#}g(9'
        '1P=fq^MpVkcuU$DLX?C+AgqXmKv)qAfj}TcNeH<l1OkB&B_Tvf2tEV?fk4FB{}oXZ0=e|@3Ga<SAmow|a!CjTg4eplToTU=fiUu+?zB9)ByELlL$D19<Z>;O'
        '=aLY57OgR!U{MfAjwnfAgFr4ZO44GC@gN1yB_R+zDs_j@@@Ez$ArJ^}f<PcdN%|TD!i+0~OpPc>E=li$U>gv~^;srsTp<wr46OlykV`_YYMcgvK<JfM6eR`s'
        '1p<LUAVf)WNeJX(^99!PKp;d(2w6M?+kjx1*~=nILg-nv1_S~jN<xSW%(&8G5Xi}+B)ty;`8eYNLEW)Tq9nN_J{BJWf#3lkL`evJpBYyO1j39f1j2ZL*$KvG'
        '5OPTfgh+}%hd_vu5JvuF8N^Kpy^<&ifj}TcB?wUxLM{m*mxRzOuQW<>7a$N;uuyjhQIfX0Rv#<yA;ebNhni9^q9on`kIH?A&^{2NBn0xoye_*6Kp>pL41qu('
        '5D2*>1Oj3H5CXZTC`k{6K!||Uot7s`(pC@%1Og#S5+xxJM*a{8geVDtu*MYvfe<Aj5C{YUAxc6ZWU}Ov5C~Bc0)Y?{A&^UnlJrN&ImCr)y&iF9xg@)t(+7!?'
        '<dP7gBr~oM2!tpJfk5K(Rz^pVEAJOXNeF~o5(0scOF|$J2n0fugg`#nOdz==1ai74+5g!4@VDL{{<Z%*lg+%juiNE%^2=U7oZK$EFTT#&X1;!E+OOR&?8V&u'
        'tKl=B&*`(EzI?|1&qsd{oQA<>-7cDT_SAe{&R5NBzJ9#lZeB+ml0K4=3rTz+5D2}JsZj_7g14ldAw)?C1ah7p{^v#k$^C+yzF!a}ArJ_e8U#Wv34uU}k`M?{'
        '5+6cqKp>E-_FAX>E21O>a_Qp}UTlOw$R#1HZGb=^j4&@Tmt>3zfiR0s-D!DpN!kkAhF}{I$mLol&m|%BELvkc!J;6L98r?K27z2+l%&NN<3WDbj4LZfAP`n$'
        '5lv`$q9knvft;sTVa62#IiDy=<_Li>;|d{DBTAA>GCK#sGeaQPWSOjSg+TB#v<3u1E(y7+aT){yp;ul}l$6Z-K_CzageXZa34vT}zQB4O2!tpJA&ZAF^9I2('
        'vzJAbgfJe!&p;p$q9la4z>F&`27#PBN;0a4Kt4{^{E=5p<Lii$<dXPUd<X=>tP6xF2_gD3<BCN=Ag76v^gamW<KzN@x?`C{NpeXD<mz%sS_}dqN<tX<lVuP$'
        'A>4POBm@G1oG0OlIZ=|<qtD_Wn1h9oOA;l=M@jAi1i}gy>JA}F(pJ~%V+B5h*h>3QQ|d*O#2esIx$h9#2SSvDKt7n)Wmf?R<b0wexd{XUfk23o<dP5wnJfeX'
        'VT~&ULIkAl5L%vG5(0rhAP}M?1j5Ll_JKf%k`M@S>b=rg;|hTgB_R+91Og#SLLd-wNeF}}34uV^+Z+PnO%MnqM_jnp>k(&`OS0QJeUK<gE(sw@GUEz?K!}nM'
        '2qZplWpo6&@_s>-gh0q8ArJ_;Bm@G1Kp;d(2;}5Ml1oA$A0$flKMq6Y<aT*qw_j(En`SYq+xcel%YG0gre5959Z#4b5Ig{c%o75E;4Nuq2vHIOfv_SL0%1ig'
        '1OkB&B_ZUJ5C{Z9l!Oo^A@~po1OgFf|5rpw2;|boC%iWTfsji=$R!~V2wv+Fb4ffi1j5LNy3_LHlC%}J4Z$`bkju49o=ZaLS+vG@f<-|fIie(e4Fb8uC`pSk'
        '#)A|*mxMs@sMH-o%b!`4gg_v?2?Bu-CFyGr2s5q_GBu(kxg@<0f^9$`*JqimafLweGqeT-LM{ops&N_w0-;x4QIr(i7YGCbfe<ChB_WWD%@<hD1A!1FA!P9o'
        'Yy*O2W-p5<3881v8W0GCC<!4hFyl&#K_DlOlJq_Z<l~G71a-$UiIU`!_*i@h1cC>E5G5h>eP&!C5C}7_5D4P|W+xb%LC7T`5F#o590DOqLKyjzWe_(Z^h%;6'
        '1OkB&l^{e(2)QJLToOXBywWJiU4TGX!9v|3L`mA}T79g*hY(w7A8Jayh>~~%JSz7cLi<37k`TxT^SbOR0D*7{GXw&GKp^Cj5D0|%LkQ%Wq9i>O0wDrYcUqn('
        'Nn1f65D0`QNtA>@82LjW5TYam!Wvfy1VWUAKp+qZgeVDtkjauuLLfv*2n0e*gg`DOO41)8=MWdJ^?Jma<&x}nP9G#nl1oB}lFYb5AP}M?1OkcATNxceuDo9m'
        'B_R-UNeBc&E(w7^AP@*q5(4>PGlAri5XkAGWdCFD!{2&;_}BjLOg8i8zHXQ6$uBo@pgy@>c3*s*wat9})U;o_U)YPe`&V=6pT(!^t{?U1^Uu8B*w+XDJP1z1'
        'V6$!)O*?yPJ}>91W;S0x-fuUrBMwO)$;gEyJ`f0mUdhxb1OmZZ(#{Z~Bm@FEPY?fdqk!aoK~CQ<h>{QpgiH+rA(w<eAVf(BgeZv*p*0{7$W?o-Q~niE5(2sO'
        '@d+<BLLlUl5Y{$8AP`2FmzYa3Muk9_MW^nxJh>!og>6Hy4G83NEtBVx5PBA^F`i&i5J-+FNne9NE-^~dVvO-1KWoO76(bM`E3$|tv^-Igwt_&;)2lG!3W1zY'
        'lq7S6K$vlbkf{+R$t9VcgW#DVkZZC`*0@3-_!(LQ0wI@#T-7)Y0)fyguP91N=KUZL2n0fuB$tFhE;e6aJr4vzl!TDQLzsDkV42y=B1%FS58!7Y5C~BcLR?_R'
        'l@^0QP97y0)k7d3Cu{!5tETaFL`iZ<d@Mc$0%6t#LX?CM{h4vaq9BmdL`ixd1oClm0YTldOrj*YBm{DGxg;$Hfe<AjjQq(mh?@}ZJ5dq>fk4ia@Wh-bN$b&P'
        '@ej<wLdYeFlH;Q!cL4(VICJK#-offVTpuKt{P5N;=vjC<+J~A_FJ@fv26$BNJB0Ru5G5gy59W2*RR97xpD0Og0)apv5TYcxBm_bx3xPmb;|hTg0jWELmM52l'
        'Kp+qZgeVDtF!HB;AP}M?1VWs8uXNV9LLfv*2m}IwK!}nM2!vb`0wGF5AQ1L8hd_7}1Omws7q0bs#0hgrb~}gA^6YjFp%*jbN{c}t%(y}zkkjO?jE*4WlC%{B'
        'LM{n`kV_IJArJ@z0wGF5AZdvtmxMq*NR;e<9EQxv?ee~Ezs?>v&0<!!^UdU!{UAzAy}Fq@o-jcmcmN2QCj<h)Thh)Dq9g<YVMQzi!irc31Og#SLdYc{5D0`Q'
        '2_Z^C@F5Tg1R~D<uZWTm$fb`@cy9y(A(w=ZOF|$Jyw)Y=l6Ynagpm(*r{&2dX)A0Sf^9$`mus0kmxR!>XpQj%i-JIML`nJ@1agT{k``l(2Pt?i34!2IsXK(0'
        'KeH$afk1c@1Og#S($^pmW?Ug;YD7tLNqQdy+kil>&oWu#3W4BfXblL2ToQ6s<1`2aLa)4{C@Huv5C{YUAxe@<LLe8LFR-2m0wGF5$l@W`1_aB@UKUXjLeHW#'
        'AP@*q5<*;H#+4R>Ku#Vd>3tB$#~BX@>W*a+CCMf6vG@=O1P=fqN<!%S%(y}z5N2E<5XJ+{PB1oukV`@!L{j`Y1VWUAF!CqMAZ|kFl|)Gh1Og!{L5PwNa!Cle'
        'B!pghrBRZ*0D*j*aSp3@u(}V|2gxNrytNB@7G93_p{CS}8CSdk9+mqJp?x4kNeJYFd0loDfIv8f83KVoAP{m%2n53XAp~+wQIZ}Cfe-<yJ1tL?q^%$j2n0fu'
        'BuYXcjQk-G2vHIOVT~&U0wGF5AP@)yLX?C+$YjYSArPV@1Og!@LLiqCCFzflbBGJqdOhNVxg@)tLuh$+JBQGVnQ^7XAP{C;ArQ!E@>WJi5OPV{3IZXQgh0q8'
        'iINZq1OkB&B_WV&nh7MAgg{OgCHo(HAO6<+!@u@_XR?_$_jS8mPky;k1NF)6visuetZnA&r>6bd{lZ?%-M<<>|J=_a^Y8N+`=UMge6&3bg3~bAtlLG?&Yqgj'
        '%lWFA&DW3j+s*5UL()ewav_Ni1OlN~GBpZ;K=78dGlVD!fk4jF!~fhUAh}<V)AtLaBm@E>Q-eUrB_R+9Q4#_nO5#Ik4G08s)n4nAe?^ppKrVfJ!i$X%2)QJL'
        'wG9vmgc0T?=8}w2ArNNKsXHxCE=gNq+YoF60=Znv<hdk-o<(bnCs-5&k|Rpe*C3EfjFPk%V?4;unsH^t2n524ETRc5Pn4vsAdvI)D$KY-Am<Y$$s8dNW?Ug;'
        'YD7tLNoMCDcxDLXnk<twt`G=*hSq>U$R#0HHBN&-AoR*BijtCfKL`W@fe<ChB_WWD%@<hD1A!1FA!P9oX5JuJX7;j(k`TrN_!$TULX?CM7npIS#UPNAM@dHY'
        '5Xi^Lnm_WYX?z_~l3em*`dCSR2ccgu>jEK4Lhy3TxYA+}$jPH5y$=HUIJtnJ?pP*Kl3Wr3xw>4E7K1>Dl91y@zj)M-ko9nvX$=Tb5(0rhcw!DAN<z~1S^70|'
        'u=ES;2a+#J()%C~R<KZa2vL%@;<+S**h>3AKHME7N)jb$F?<N^1A!1FA&@Key6h?dft*j2BsYOTAP@*ql3Wr3A(MqbAgpnPK!||U9YV{KOF|$J2n0fugg_Yi'
        '(>@RgQ4#_nPQ6z;Yg{1^q9g<Yfj}TcNeBc&E(w7UB_R+9dz(Wbya@t<<cJH`dOhOIa!GbOrw<Y($t58~NoHIj5C~Bc0)fQmt&EN!SKcp(k`M^FBm@E>mxMqd'
        '5D0`Q34xrPNODOC<by=X{>Nd+oZK$&>-OvHanmejbvxfoe%TMA#MG;sx#I~F1cC>Eka<EN5WFSr3?WKFAP`o>LLjV&g+L$>q9lY|5(0rhh>{SZBm^G<fj}VQ'
        '?Ei`=34vVt_=NXHAP{m%2)QH#0>NutVlIhihCmqkP<L9MT#~lJwjtOC1ai5S$#Y2vJ&V>DPp~KmBuA8_uR$P}7$s>j#(0o|=aLWz9+kR7X!$dXk`M@lH$fl}'
        'q9lC{0%67#LZ(KPB$uT3L9h)7<oYa=HLef{eumb7K*%K_S2a$9Kp^zWD~ghW`vQSLAP}M?xg-Q~vH1e)c_0v?B!ny;f^9&s%<N?mB_Z@IS_1-s5G5hR1!i1n'
        'F$m=3QIg&Vfqb0tfS~SJCQ*`H@`L$Ufe(SuFQ_SmC<&qOGvi8&K_JYyLLiI>m~mxn1|gS(Kp<p}5C~Bcl6mxtNBsy{4|kc?fDk1i5D0|$3n5BE$R#1<lEgB|'
        'r9?^W4FX{W3w4JOC21>iNeHo(_JMr3J4loyO44HZ5ZVU<Axc6ZSL$`yRR99v6lMqn0)artB_R+9^M??~HAP8!C<H<Tr0%plQIfWTKp+qZQIaSLfiUuiKp;d('
        '2!u7R5D0`Q34uT$5C~Bc0wI$nmxMrwk`M@lm<WMfN|dBOLe3#BT<i6SGs`8}?VLVHlq8pg5G9#$g+L%gNeBcIpSLnPf?RpOAWA|Y<dP5wgj^B=fj}S-q9g?J'
        '!Da%<B_WX0Mallh-iN>S{_wB;-<fRY&3)Z2*OOmv^gw-byX?OBI%}Kx`l)HZcE7L}bN8?2&}Z=}?(eVdv!K4TAD{XBQ9ciX(=gbq+eOpPo|@0g`Kp=C*N^wx'
        '&FhFm(nm6KA&CzJ0-;wjH41@1@RqbQgeVDtK+e;{|J*1bxnGde_Y0yV1Og#bgFwh7ArJ^r5&|Jg;zMW+2n2G~Uh9;9MU;d<E`5B$i;WNnxg><O4G;)~5#}Z4'
        'l8jLy5N6S-J1tKxNn2st5Nrbixm?TSxg><1MQe;FSQG@3BTCZOAdpLplC&6OJjl<Qab?8_1j33eq6sZel%%a7kn{8^%(y}z=MyE#93c>9Tp?s?L`iZ<X6GPy'
        'W(ee(ER!{^5D0#T)__3BB_UTePJ=)o^vWxWl9G8p2m}Iw5GBbaA&`sB7g)~&fe<AjWbqJY-XK_J_OghQ5XJ-e83+VIl!Oo$m~o}WAdr(sNk;V$$j8Z=Kk}++'
        'd>v7eToNCP4}n0Kb%78iAw+*>T(Kw!<TO!|-UoqvoLoRqcPx`ANiGS2TwN|ni$NenNeCl<vJB!Tg!@jEgg_vW^CUbmCrZ+K^jZ7^bFdI{NuuQVD9K%bKv=;-'
        '-62Ft+Ui<;tiXp5TWKF^O1+4Zcmq5t_Z>p}K!}nM$OrSf>?#0(oKKV_H-SJP5C~C{ToM8ylZ8MatZ{`vh=9}`Ld%m&LLd+b1VWUAKp6ScJ`e~|5&|Jky;nMG'
        'Tp<vmBm@G1Kp;d(2n0ed34stLArJ_An?oSH2?BxShzr+xJ>txANp?G@4-zHGB_TvfW?Uf<2vHIOfyC#njE*2z-Y<xf5D2*>1Og$Kgg_t=2!tpJft;L3a!Cl}'
        'gG9;x$6?5v+%E6y_Ur6%(=29nJKs!x*$<+`)T^7h;|UW4f(L+*c|sr%yd~`nAxc6Z5LU!OAgqXmKp+sJB!pZN0)aq?k`SUK1Rnx{Kp^7m|B5IHfn56dg!e`u'
        '5OPTfxg-Pv!E0S&E{SJ`Kp6Q@cUqoYlD5LOA=m~4a=Dhtb4dt2i`E!VuqX&5N0g+mK_HhHC229nc#wkUk`M?UmAXS{`7?`>5D0`fK_C#KBz+A6Va63grbd(`'
        'm!$VWunh?0`Ye+*t`G=*hSq>U$R#0HHBN&-AoR*Bijso+0)apv5TYcxBm{D?`2y>CAP}M?ge)F{Z9uTh>}3%pA@nR-0|J2%B_YHGW?X482;}5ZlHLb_e4O!s'
        'pzc^EQIcE|ABzuxK=1$%q9laA&x|Vs0%67#0%1JB>;z*o2)QH#LL|kXLm)&+2qS;84B{q)UP+XMKp+sJ5`-uTA(w=ZOG4<CR~jX`3lIn^Sg1RMC`nsgtB)1<'
        '5MnFsLrtj{Q4()}N9DdlXdehs5(4>PUYA`3AP`PrhCm<?2!vb`0)a4p2!UKvl%$73AVfgwPRkP|X)6c>0)Y@EiINZqBYy}4LX?C+SmO$TK!}nM2m}Iw5G5fH'
        'GFfs-2!tpJfk23f5XhxON%|w?9OA;YUXM7lT$0_+>4QW`a!CkLk{MSB1VWUAKp^pXE2AUGmG=vxBm_b(34uV!B_R+91Og#SLLeV(CXieb0y$lj?0@Wi_}lj%'
        'zp>}fe|uJ&)T`gt?Q;A1%jB1v$=%~>^>6N*?O)dIKiss<X1RE*SN~>SKh*Q(_Ulc%e%vnaf4lih_xm^V_5EhOS}yACa((~l=5Bev+%`84ZSzpK&Eme<Z2qoo'
        '=If`X{d)7TZnt;cFR%ZLo6pT-yWDJ-^P9(qho-%`T|eG0KHc1}Z+=^?Z|l{~`eD2LQm=O9%~$pE%jD%cSIuwr{Ojzg{$6Bvy?=eF&g7xqY??&}w(Vo{t&t|1'
        '`TC*RRjS_AX}xG}?pEu++;m0M_w#1+>1M~*?V`JeMf0V;U;N!_z1iMu>ecSc=J~q6tQTGVSIhf<xY^8``?_7OZ@#z2r<>*dw)w65^QY$Xa=vPAI*nngbe|sY'
        'x1HL2-F9uUZ5B5VpTBOF^RAk!dfV(8sZ(kG?c;NOKi%9eyE3}ws=M~xm0JJS{L!+z+p$_U-L>D`J}!Q1w!22VukX92Ty}r3eA-p8X|^|C>fe`N9=}X_H@Um2'
        'yX9|>-F=yLjoZvt%P-6AY}4JI`^BbfBV~&h<C-+9`k`yf@88YlkKL8uZ)e^A+ppbk7E`TCCkj^-g>tg{@sAQV+qUkSWHw)ac~~{O`p??O{%u;`KRkA&ey*jl'
        'yBj04ly#?5NM&lFTq$Z}ZDHnRDV&vsyK`b;3U#L{SyoN=;m&AxCu}`ewyNvN_glSfe(%YeMWsY3=DMgCuC6;VGr#QwRIw|>DQU~QTX9>|x60ftRJmwGr4~C-'
        'xy7ygA=}-^&I)?UO`&U7YP~2c+cdh6McLGMT5D0(>aMh=Xzu1#HKmbvQW#k@^SUmSxU<b&SLzStws~4Mf9WY#cY3bxO82bOHEMHrcULT=nOkvJiPDzBRz|9-'
        ')=gQc;?7ws=8dT;;hIHhi$9d-ouU8G{p<IRKl!Ks>%ab&|KmUYfB*M?{OAAezxwspfBAp^r+@hm|NTGzkN@XC{_p?IufP7||MNfp<G=qO{`uekxBv9N{O4bP'
        '{VxkqRlolFPygvZ{Nw-n-@W|VufG;%_R<>Dhp#DHBL2!Y&FZ;l&APtYtY-7i&HNv}U1WXN*-=$Bx3+eLQ%1<5vm{qnsy3DF+V1XFi=yb-+v;k5SIsM>8{OP3'
        'q^g~;^T{`F`MquHMg6cH7(}V&N)@iW6AP`>{Lb1%)!fxiSM|JJlugkYs=lkb%eb4n+F7&c4AUuBt70*CMft-ZIzO@Nn9r9#D55iqt`+Z!#?6bnt}0ThyXv-C'
        '2&qeHZC#XV(cJ)7-qvMZG)1lFrfHliMOn(O-~8w#-j2Wfh0kqMKU4V~-FHU%?2niK?%AQu*6pmmuUB6?r!#AQZ|0BRJaOOg?t;i{*Cn5wf9JwxFXq0hP5);9'
        '-N0wO{Oa`2n@;bCG5`35UBk@Ybo6^J>)A;er>(1ss;Zo*I{W+nyPXeQ-!A*Mvito%{e9n)^h*6wKRk2+Z`NJh@^1M@$<LnkU;nG_fB!!Nm5)^'
    ),
    'solutions/I009/009_small_1.json': (
        'c-rk<O^@rwmE9Zge;~N-$o0i4R`Mri?>2}MS?p#^kupj3doP9;lWfMA4-AlP5X9rfWD#I6>%n0D%=qJHq$stzNwuUWwaB*AeH!+Ycu3x=x^;N#Qarl)`qNK5'
        '&#xQPENcJPo}XG%XVct9McG92s=TvBRL+}hW^(^(d2BiTt&N-P&bq@H37O(lO#-Q9$hF|BW2WVzNZkHnk>@Mq#>{)$X;#%u<l4QlQC!xI+o?GX^&}vgs6cYg'
        '<o%Jkwe9ZD+bz!vu2!$)YWwz~ufa3VUms65aJhkh>{WiOz4qmcl?&#Totw%gg{|93`g(PQPqo`vAMdlE-D)?!S)EnKwlGyzMs=Alnyf79M=#!+=p5BCwQRAR'
        'nrW72&4+f!gm3&k9{E6rsIqansOl9j7*~R;2@{SJR5SH>LT#%%+ma&?od%n-F?p2OnOPEtGAbT-<|~4Hz6QKbS5JE{f*m`Q>}=@nQF@mxCAx-rXG6+En&iDx'
        'RQD9Je*Z<s@l|50Xl|O@y6>CL+s;JapJl3e<M5{)S^cp-@WsXf{#OfAG%J2k+1>Ze<3{(SXLXC}BYHv3p%<Et)r*s+NCsndOF!+FIHF(jCHwUhdg|0ZnfLde'
        '_eT27)w9U8WnTFU^gRgA;-b~3dvJ>bhj!L@zB+LB&mjz+wniKj7k6)*hjTeQovti++66W^3)E@u9(E#LWXM{KMf{iP{_zvGB`Zwx^4-Q5dZS#WjlE=lJ@lvG'
        'jufv;`y-6AfsE5_#;M+Iog8DG9cjIr?|s}lKhEpjtnHb`*+9m{Hsib9BIU`(H&UMGTMv%wdN-+irtv*p*X(rbWK8Q+j%s~(-@6Ivb3MZcvM!H}G5TcdyB%|S'
        '&)Jx^$L#nXG9G1I9m&Px)(mwd7l*Je2C^O=nFr95jkAG_Q+nj2a(24;J+mtG0OrNG=7Zh7R|A-5Lz$OH_Fjtt%(HRL^Ks3Kq0FmeeLsM8HmY?#s&#RY^)2^m'
        'clI`mbGvc7w(Idga5ennk6;A*huG;dnC>`+9`Ifs+s`et5SK+==2>FeM`Zn}U^~pP5vGD3;F42pp3-i2ykf^x(*dTUsZ3F)wmRqojE&2#D3kWd<MK74#2@G0'
        'vDZrAk8`KgYef6w+%O&Nuj6iq<(^iAKgylLp>uM|4a1>Ra$N4cnML(l3H_0BwL`~pWV$S$H<r_qlY?8?zY?3O%I-`aHQ8))Ii`~!6rmu5Yt2F-dp%$i9RvXl'
        '1!Iy0I$#Ix+iO%!!axLC=+ONm1JS*SV!?z9?ToQdaw<vKTS>_z6iQOA6jM_75|dz}WgrQsT2rEQs1EH7nUI}Zlun3JL@UYyB{Ub}z!Ucx6%!IruDK*yDy{pj'
        'VclIa+-GykJSR3cAL?<WBxn78i!WNa&Yi8=tK;j(3(ub}k{jDZi+ZWiaiky}m5#ec9uuX`73$ATy*i<(7Pix{Z>y?Yt>@iG7yit=kJ?8SQDy5aS(tpSUFuw+'
        '>rQReD$(JzN>ou55IvD0)6!iWa*I|;XgaD^i5`+Zsa<(z?`rOel|nX>SV>Tbl^|9cX^MC-fUM@J{%0e3SayoO#Itw}?G?0F$7`=HR$TPUjN%PzzL>ZWSrQ8%'
        'OS&vs5``=YvZOuv+2FFI0gMkO)YxuajcI)&BOTg08`U}=)w&qSI;3onvb`NC8>CM=S8Q^mYr@m5?{Uo#*2SpSNA=85Qoo~RVN5_4w%a+usIssl%|jM;IkGT1'
        'sw|9-Dhs2d%EIV#WMO>Qx5h6}7DkVhh0*hpg}vmHTRMX5Y$#b6-{Ep~N}o@ah4JT!gHF1Gg!b$#v}Z4)*&;8XKHJ-f_Qy$-57kngmJ%L16eeDe`iwqXeHKiV'
        'P@04?kdg})b}uBkM_{&ZA0v~HC`q+afeaMkqA%&%qdwDn)MuinztVg3X8j}kTQrym<;EEXM03{;W&NGI^=A95?rkyLtv91&BIz!{*%PA>oE<DU>qx=a#-j$G'
        '(w-P>mozOnS7{m>vW%8M87-92f-((dv>@fWWGNTQXrYYOFlz+LXuYWV31zfUMr+?k0?@0Wj25&<&>lg1gfd#E*+v;Hl+i*NEtJth87-92LK!WT(Lx!mQ?*Sf'
        'qlGeBD5K?}j26mh4J2gJCkUDPHKy1ALZ*E-pRZ%0Vs{m-eX6E?z4?gZ>4im2bfb!vhNx+9QImS2Y6{O^)ztaP!EFt1ZPX=xvw3bC8>M9x)i$?rW0R<{?>CM!'
        'c^<7*QgsyH+W5<*E&gyo75DImUp8Dut?sUe&&rkotGnmnV~gd)%;t->FMEHn@?jXZYO*wojT=dxrA=1cbY1TM&Q@hq&a$SpxO_YmnZk{;lWX;+!k=bts2`%$'
        'Z#VwJ-y-;>-qT;o&Xz0n;pZ^T;(eB9?cChCZ8Lpx>)2m2xBft8cZNG5VB?YJ=5upwU-))+v;PqKUPpNUSws|<i=x@`5d5jO;_Bn_kVB3Ea`DK1jl<{g)k`20'
        '%mMN&BzObN5eL{5U<FpI3yeA7?F+4guZ}rSHLUys*Bv_0S?9wX+*@7zj3ef}?mHL69AuKnkl`yJU=9#4=UI1KZzro6G4nyp0RrX#0ds(WIY7W1`07<;$N`uG'
        '=HT862v#c~Z<aZGl*{)r_Vx=X(e~0^c*+F?5$dAy8!!h5n1j^{$m@<d;Oz@};|(x}Uf@hYwTx>Vs%1oM#9PE1Ac#3Yz#Jf84)UDy$!hRq9SC9$5HJS_m;>ej'
        '0dt@|MTQIn%mISc3f=><ojE<#@*zKP(J9tV2QJo4&#V~rx%CIdx?lANy+E+U;h_qcgJRv6!W{O7iz$s4Pw4sIxT9D%cnjtn9Pv=B8_WTM3>kMWFEdia93Y4}'
        'K)@WVR`_D*>t+s$b&ui=tX4q493Ws05HJS_m;+y-ST~ph**lm61gjO0i)Idrbpt_!f?5mA0rJ+EgVkybRzS6k>ldo!*TfuXGQb=l$dIvqU3|Pn%mD)C00DC@'
        'cC|u=4Cdg;I+z0lF$V~k0|d+g0_K1@$dJJtFbB*5g4GJhYi7<V#k$$R#k$}6_Qe$|N3m`oSmNGRf(+&WL9y=D-ysE!QS=zA6^eCZ9eg{?L9y=hWDf4FE`G)l'
        'b6)qI3t|p3No2_I6%a572$+Ln-6tbp4iLl~AYcv<FbBQ@0_LDtH<$zF;NA)dRx2QHkvS;V4FnMiN)9jw$XjC$Rx2Q{HRgb~FXRmr>pshwf@&GpI8@7s*oe1?'
        'IY1C|fPgtbz#QZ`=abdo$vP0k93Ws05HJVK0RrYgdx{Jh2$%x|s};NlWIJ<q73*HVy~mc@s|wz}$#2RkYi?)$uRT9q<oT}(+q^5QFTKjvS+X$suVOPdan^kB'
        's&dg}#f|sQ9q+|uQI~m^m?kTWD=*E8tg+s_vU5|}q_B1U*}BrVH!rIubqANf@ow#+%IYSIy~TWPD{opZisZ^GO7A8wrzZExd6Ugd-nJL#CY$-Ie&+VZ#2=zN'
        'vu@J$_rCDBKR0!469+Wa!rnW{uj6uV+d-LjOl4xdG%w$It_f4bw!ZROd|8FsOYF=P$!B?4H(qV>cBftTdsZfH{CQS<>8;C}duwl8d0Ele8+ZDB5o^!c=zGOm'
        'm9@Tdua)yfV-s(F`=QQaH_Y5Lwsn%TV!v7}$9v_iq~+e+IRCb-nj8Dz*>*be%(}jN(?xP)o7QQCDV!@acS3g84$#`ho0<37Y%%jYlk9qxW;Y8rFOhSujq+@k'
        'HBs%Rr$}1;I+tWcF5l*6-U{3A_eJr-^}J{z_y4kDJDCtFWI(yrT7{Z0s_8=;byFGVlqfD|^W3%`h^j?*qOxMXaP8h27RYvLLKcc}>Ncnh5~1UeN*QRyl@5|n'
        'v4EM-u&ER(Wuc83VIr1pH&fFoBSeJ$da@h)zGF5>G^dKjf|w*UMkyM^Q>HX0hVn4vOsaHBr^HNokS1IumTI1~fDV%>GY@9nR5~7XEL$Q>sDwzAmevZwh_WUX'
        'LQrLRs$@WH8cS|fz*0s7Mr>>h;WU*tb*(;HuIycA-*qhORKy}x;nI!@sZG<ABrJ#}O*K_gQK<vQwGmbkPSQ|H8rwi?8rnoj@?bf3RDZPlP@CWX@xOon^M8K-'
        '|Nry-Pk;Hx>+7HY@85s^?q7cTxBvR#KmKri{lowM@rQ5!^`~$D>Bm3)?fUv32-W)f`p3V1_rst6d3D<LH3_1XHzxBBLwe%$p4B#AUR#m7T5TT1w>JLrzLO?Z'
        'G}PKor3p#M1Ih^3EHs*%KuhPlbSfwz&fn6pFV(T;!U~%vj2p+r*uRgLYu}p0%$pt|6puM4p-O2YIFC~)6Kzuy3T<MOC`)24MXFsl(l|7sqq!qy$V0<P5{E=R'
        '62e7__R?H-zt@DLh4W%cY#5W&4TUkD>ZwgA6N*V`h~kNxfKW}1GQ<)i;=tOFE2<RJ?6HacmwtP|ZDq|8T^Eh<3rEsrM9zM<3~5nWMW!(M2N!lC``*Tj`&ir!'
        'z3nm*wU^{F{JS6)t?1s4raRf6^<u{A(8+IWXYY~Bj|a4liMEFNji9v*Q*NqV5Fjp0Id4lItV@jgE)15_tV@>VH+a72hLTRRGc%vNH7|0#%hK$j>1A;J^b_~r'
        '-vQuIlI#'
    ),
    'solutions/I010/010_small_2.json': (
        'c-rk<%Z}s7mE9ZgKM-1{)$xv?=O?`HY!D$bm`OK9s!1xVsvBO|-q`R12D~*4x4p0z1_rYp4CZI1AD=NnDIcUtQc5W@AL>)+YLSP*8xc27+z5)NuD<&5kAh%Q'
        'H?~>Ulb;5Y)Y&?l<t{49CR$YGjVq#Z(PVR*PcBwv%h}Ie++;V-7pI1DLkO92!wqAGt&7acWs&&H#WK&=$dz66&eN=_o5)vt<)XN(8-FoWl*y^)T!xfzYHkbW'
        '&b3!RZO?*0U93OJ#;4r)6g$d2^>fqyuIqQ_^pQ{bNPVLH_-yThMdcQ@a!KLpc8I=OmzWTLd{=zJ!uG5^`NjICI(CJvvNEd6eA#4WQ9n5G)<UOL$JDCAa%N{)'
        'o;4rZ3sb)F=b_|17oy6=<+7?*q|j1H9;&I~R2n6je7K=@)s1VZAz7!wrfh5;C2nq4w4s!AZpqj5`1B44I!!(8Sklf(r<I;&taC!c9rv5=2~}NVUCW|ZP1l&z'
        '-D2Gan65R+?~Xs~xV}nU6)kLYUH84yIqVGe?OnEtH;QlR<CZ?$LhNIRe+-E}^4Ug-$rnpoG;4Bc-M#jUhm-D2PwEjlyb)B6)d(twb{OZcz+vMx;-z@V`aQaM'
        'k^?_(L3nrzL^#^Op46@(Ji|Vo21ksI8jWpR+QpBU1qa2h15aK@bW!T)E{)mnkD!yri=Iy8-Xec;cpA2Qij5YO)yo8BZU&rSdrr3OuF|}Gx8aMPx7ORQ-nRM9'
        'g)P(itJtm$PnUy7Sl{sd(AL?g*7>N`#X#2SHtS@k@$LrlapP<&W#mrl-QCs`t?zOB5Z1*&*7<R6KhC%~a;CD=t?!wsLs(~{TIZu$7h_uAO_}a4`>9P22eK}Y'
        'Yx;41kw-Rt2<y8;m^$6M7|6Ifvgur(Y@H8eoRT9~j_!8;spj{@fkDiRq0Aq<tkTo1@AC~Gz`PjMyd2f~xUSiFB-!;G^kmP|am}-#%=06i(|x3Rs`)+68N@sr'
        '*E}EByg1DKmS@fzcb&z#+j#6$hrGz>zDC$_OrG&r?l?ZAeD9sgk;n4Lc8V>d5SK+==2>FfmuCH;U<a6_FXZxF$Lz?q?JC1}9Pb+HWBow43`JAfqE21)lrLh6'
        'GHKsMu0A6<8R&Zfwx^PCGR}kQp*=Zn2T#e<x^mj4tXGSejI>2K)MKYD<%fEVp0cPM+Lg!F7F$)>jm@Jbn{O^Kj7^ma6*W|H#f9kw(W&4@QxbB?Sx7_G<z_h5'
        'Tq^BRLaCI3A9^DVr_3;6LdkTfl~lb~=TpjvN0kW~WrC1i)Sdd48bkagBDoArFU(BIfoGIWx!&FMUi>su#*|S)Qzazjs^1TxmG_%AQZmj%^`zE3a<*kO6PMc$'
        '^*Ex4SAD$27p?H*##QYk`08PPO=ipF$~DolUa3tyjYvmt;%CCc0^ga4lZCC<H#F7Kbt;~?sw&s(Q1{irWNzO_?W=;Qa&?w0ZGNZ1>CD5sMr~Ey&>>YfT7+6p'
        'Ic0wKbQCOSEV|)(*Uk=_8)$Bzxq;>enj2_tpt*tOW}NN`dTyE<8A5Xd%?&g+(A+?C1I-OIH_+Tba|6xI+tAzyHmc@k2=j7O>*Km+kE}${Q8hP%m}f(oKUQ-i'
        '!%;OigP3RIn&;!17l)Z2RCBXSXTzbnf#wF98)$Ccn&w8Z=g{1owv@jr&CO$L%RbGG+O4?}8`7EX`)bPfXm0l1$oL+~jp|EodL}j3T!c!8M)HuE-ZgUI8C84a'
        'Heyq56B5li7g{n&RoD{?OsU)@w>i8ukDNhnbFkc|BZT1_tHFfoo)l)6Fh{;tVGbKkm}C6hVIrIw;-@<6?1dkMIYRRn5$5z(Bx43t=Im7IK$!z&4wN}i<~-5@'
        '`O*rQzQ0CRz#J1J)L1X*A%}q+=Ctl<b8d1N#vq4*90qb2$YCIdfgENKISi9y%3+4EzB>+dm(C|z7XukTRt}@ph;kUMpeZ>|O^FUi)szfjUXE&gT-WT8O=vT!'
        'reqNFY$)@`YDyRzRZ}vEc{Z+jKCXFjnE8V>CE`d;i9{Zk!vz<|X-baPNkCI_(mO+FN`9!ClGC;b2amlu8%@b$Ys)@OiJme>84CrGd?oeh2^*yFm?4T$p*azU'
        'i%NFi*a|Y33=Q}7a(`bpgiNV1ZH^Wyj3&zH0mK<c$Vj-Ha&Cl{p)yp^UZdGm3nQ2&T>EAV0TIb-5s@&qsUjf<iAY4){sh&F$w)ds)wHeRt(E%i$$XK!#zkpa'
        'MYYRa+_)ra-207kHqWCwSxOzn*Dn5iWsBbzsNx=e|C3OwP}IG2pZsMNg}PVn7m?M-%ooeHEsy`sSKAF&HCdX)*7qdO(k3gex-Or5>8dg+=ULNQT)okVY~lOa'
        '*%9=HVlvBoS3gAS-@F=N?}p<e_PJZ8>izGC+2#8z&)TuM@#l8-(F0C@A>8`QV%-t$#DI;reVfVwoWJq&?rHyJ>#c6<_K7))%Vp7QdH;KWxCF@Qh&Z4O9S9k$'
        '7yIAkfBK9q0rIwxBbfv5^+YtUtUa$e<}fe^$dj1E;k_4%U9WAQ!(S-o2r%ar@5T>e`?KtGu*RL?-V8frAYcv<Fb4>jgWV>+&jE9QJUes5nLek}XY9pWe{Y3('
        '_fp?KfH^?0S^)ubz#Jf84iGR02$%!p{F$>yxqK^QZ~qBOv^{GTc=kfyB0;qb1Zx|7MJ`_ZJVML?a(*!f%)vhA*76H62Mm1cD=dAMeGYhXhI=#Ykb!_XK)@Uz'
        'U=H>S_&x{B0rKq3p=bL1^{n5YKzoYy3(Nt6)e6i30_Fe#bAW(3K)@V$56D*L^i<1-{AxufSvMUySvNiNWY=%Le@NE-HV`E127=8IVh)mZ56c`RG6nK9<{(-3'
        'OT{iE>ppx>2;`-9<4D#G1j)LA;MocYm;(gN0dtV78_WT6PBDiMROa<dl{v)Ah&iLp5ikb`Rx2<E2$%x|%mD)C00DF0Js{hegJj)EV)+^(6jaMVu(mx<tiW3?'
        '#2g@C4)!?%v>C~|!BQma27+YWK=5n@1k8c2fPgvpJ_pPJa@H{i$-1AXF2o$HUtkUptXA+95HJS_m;(gN0RrX#`5`jrlw{rP$YkB;o_zZUm;4*ay59zZWZgip'
        'IYP`qvhHD-gG8o4UY0pv;IZBqYM(RM2)@v2g=F2Yc{h%I4iM~+fq*$cz#Jf84w!>v-Cz!obBa0QOrO)~Gxh@FWqhXx<^aKJ1?B(&bAW(3K)@UzU=F+oWIJ<^'
        'tQ$!zUqgg~Y8eRDw&#fzc*}*D1LQR@2Mm0vea_oTxeVr<;R=g=4iGR02$%x|%mD)Cz*qP_2h0KTMwo+S-Op1OVh+|XFb4=$EBFcsm;(gN0RrX#0ds)-5Sg<p'
        'S@+%HEw(yeXYiib{Hm<7=6XK)X)sBbdH$2aHSfym^PqBdmMm@llh`h7oHZYUs$4c%aTUDt<%75^>N3v~+hk>N5u{m>H7;0GZec5z6t1p6xy$q&EXt}$ec|#y'
        'f@`;|vbxFQV7XYhDwvhaBDn~PGPuginazW8(PVR*xAn!j&E}JJJ9Bqs;}6k|y{po<_crnPWMS*tB_3$1rMq>~q>jslYddAzK9z|J(!6{Z_$q7>yZRz%@l_V;'
        'AaQeBB%kDE-2}DG+ly}1?s=K`{^wcod2pB3Jh=15MUWMZyYjc+Cb15@jlNfcbz18S|5<roG%g7i*B|OE_T9{F<60+qEAETss=pV(T3Q|~toLtQtG#mfo^6LC'
        '&zx_2Fk2>9u4$cC*uuLq^EYHSZ3mreg1LR4&6o2@XOMlX((G#K$0hR4by1$pvnHzj@Dxd_U+0Rf$u)7gU9`gX+iOw0^er!%$p2ksY$sDfB{MuEgfK<~C6eFQ'
        'Q8$(KPKn}jzQ|qcfv8$`2P!KTOJDD`Wm2_6W5Q5s$7yPmm0GJ=>}(RMgonynBID2r%Z0Rr3OAE88)_#B=gMh87&WuW-C#HFeaEa!LQXY}1+j^-R%<Hb8Pg#r'
        'mU3e_Q#zf|8L=}i(}e59(U2!C5SnDh?7dk(l%5A2%Z><Zv=E67m2<ukL_3=bA*i-I)k+eV#)>;FS<1Ylh>Lwkd<T_FeXS3cD|eH*cOA=NDq@jpv$CTNb!nQC'
        'gvnUZG^AQ-szS+lXob^+6YnuaV<*Fq8kcBA?k&fj>JN7BbMsHW{jXnr|IdH?-+%w(yTASN^78xt{nPhf|Ngr_{^vJ;|MlhNH~;hJZ+`oS?|%E6Z~yY|%gdh;'
        '8itpb-~Q|CZ~pqb^=+4zL`G|GOcx)9^u*~ct6jdDTallwE|21C7k_@+NSkWvIp$`{8e+JljPQ^d8*(c{<$agVJcEh%w-RBThH=P+6D~~{w}z^CavLx2d}|ZC'
        'XnKUuJm#Djozg^b9;Zqrp-Zh1p^a^#9f`RTY3Q4g#>N^Y6HiRTjpZbX4bcyT@R6dOnycpbs_?Y%UQCHIF-d(_7~^R;a|vZaGo>uiJn;iy^vr5Y9I+yn&Ka($'
        ')+}TXRqUVoZGr2`&%e6!%MFvllXMl4voBX6Eh?+X7B>Ij!%pPhyLfpUi@Tw>T}GmIO0L4c4`R`p?rm?ngZ)V_W~_@&e_nfg4`hBQ&^jjC8tONK)+$U<P9*XF'
        'BZM37<CM88?89I=%erJ){R^JYx}l^~?c6RFe$9(~>#{VvuX+_+fBYl=-~R(kEm5c'
    ),
}

_COMPONENTS = {
    'generator.py': _define_generator,
    '_shared/native_batch_runtime.py': _define__shared_native_batch_runtime,
    '_shared/source_paths.py': _define__shared_source_paths,
    'solver_code/selected_model_check.py': _define_solver_code_selected_model_check,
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
    import base64
    import types
    import zlib

    if problem == "P0092":
        return types.SimpleNamespace(**globals())
    if problem in ("P0123", "P0154"):
        helper = types.ModuleType(LOCAL_TRANSIT_MODULE)
        exec(compile(zlib.decompress(base64.b64decode(LOCAL_TRANSIT_SOURCE)), LOCAL_TRANSIT_MODULE + ".py", "exec"),
             helper.__dict__)
        if problem == "P0123":
            helper.core = _load_component("solver_code/solver.py", "_full_budget_original_feeder")
        return helper
    if problem == "P0199":
        return _load_component("solver_code/solver.py", "_full_budget_original_freight")
    raise ValueError(problem)


def _budget_check(problem, api, data, candidate):
    if problem == "P0092":
        reference = getattr(api, "_budget_reference", None)
        if reference is None:
            api._budget_reference = reference = api.calendar_reference(data)
        return api.calendar_report(data, api.calendar_unpack(data, candidate["rail_primal"]),
                                   float(candidate["objective"]), reference)
    if problem == "P0123":
        return api.core._validation.check_solution(data, candidate)
    if problem == "P0154":
        return api.check(data, candidate)
    return api.freight_check(data, candidate)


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


def _freight_path(ports, downstream, begin, end, allowed, cost):
    import numpy as np

    value = np.full(len(ports), np.inf)
    via = np.full(len(ports), -1, dtype=int)
    value[begin] = 0.
    for node in range(begin, end):
        if not np.isfinite(value[node]):
            continue
        for edge in ports[node]:
            other = downstream[edge]
            if allowed[edge] and other <= end and value[node] + cost[edge] < value[other]:
                value[other] = value[node] + cost[edge]
                via[other] = edge
    if via[end] < 0:
        return None
    path = []
    node = end
    while node > begin:
        e = via[node]
        path.append(e)
        node = ports.origins[e]
    return np.asarray(path[::-1])


class _FreightGraph:
    def __init__(self, ax):
        self.origins = ax["a"]
        self.ports = [[] for _ in range(ax["n"])]
        for edge, node in enumerate(self.origins):
            self.ports[node].append(edge)

    def __len__(self):
        return len(self.ports)

    def __getitem__(self, node):
        return self.ports[node]


def _freight_move(rng, graph, ax, order, old, load, capacity, vehicle, travel):
    import numpy as np

    src, dst = ax["from_node"][order], ax["to_node"][order]
    on = ax["a"] == src
    served = old[on].sum()
    proposal = old.copy()
    remove = served >= 1 and rng.random() < .86
    mode = int(rng.integers(12))
    taste = rng.uniform(.4, 1.8, len(old))
    if remove:
        path = _freight_path(graph, ax["b"], src, dst, old >= 1 - 1.e-8, taste)
        if path is None:
            return None
        if mode > 3 and len(path) > 1:
            start = int(rng.integers(len(path)))
            stop = int(rng.integers(start + 1, len(path) + 1))
            path = path[start:stop]
            src, dst = ax["a"][path[0]], ax["b"][path[-1]]
        maximum = np.min(old[path])
        amount = rng.choice((maximum, maximum, np.floor(maximum / 2), 1.))
        if amount < 1:
            return None
        proposal[path] -= amount
        if mode == 0:
            return proposal
    else:
        maximum = ax["q"][order] - served
        if maximum < 1:
            return None
        amount = rng.choice((maximum, maximum, max(1., np.floor(maximum / 2)), 1.))
    residual = capacity - load - (proposal - old)
    spare = vehicle * ax["v"] - load - (proposal - old)
    toll = ax["fixed"] / ax["v"] * (spare + 1.e-8 < amount)
    penalty = rng.uniform(0., 3.) * travel / max(1., amount)
    weights = (ax["price"] + toll + penalty) * taste
    path = _freight_path(graph, ax["b"], src, dst, residual + 1.e-8 >= amount, weights)
    if path is None:
        return None
    proposal[path] += amount
    return proposal


def _freight_order_cost(model, ax, row, order, trip, action_count):
    import numpy as np

    transfer = np.maximum.reduce([np.asarray(-(row @ mode)) for mode in ax["mode_incidence"]]).clip(min=0)
    transfer[ax["to_node"][order]] = 0
    transfers = transfer.sum()
    arrival = (row > 0) @ trip + 2 * action_count + model["transfer_time"] * transfers
    loss = ax["q"][order] - row[ax["a"] == ax["from_node"][order]].sum()
    return (transfers * (model["transfer_cost"] + model["carbon_price"] * model["transfer_emission"])
            + loss * model["lost_cost"] + max(0., arrival - ax["due"][order]) * model["delay_cost"])


def _freight_local_exchanges(graph, ax):
    # Compare one arc with a parallel alternative or a two-arc path over
    # the same physical endpoints, retaining every terminal balance.
    pairs = []
    for arc, (u, v) in enumerate(zip(ax["a"], ax["b"])):
        for a in graph[u]:
            if arc != a and ax["b"][a] == v:
                pairs.append(((arc,), (a,)))
            if ax["b"][a] < v:
                for b in graph[ax["b"][a]]:
                    if ax["b"][b] == v:
                        pairs.extend((((arc,), (a, b)), ((a, b), (arc,))))
    return pairs


def _freight_exchange(rng, ax, matrices, totals, capacity, pair):
    import numpy as np

    old = np.array(pair[0])
    new = np.array(pair[1])
    scenario_count = len(matrices)
    s_cases = list(range(scenario_count)) if rng.random() < .8 else [int(rng.integers(scenario_count))]
    rides = matrices[:, :, old].min(axis=2)
    order_ids = np.flatnonzero((rides[s_cases] >= 1.).any(axis=0))
    if not len(order_ids):
        return {}
    # An exchange across scenarios can reduce the common fleet while a
    # unilateral change leaves the shared maximum in place.
    order_ids = rng.permutation(order_ids)
    width = int(rng.choice((1, 1, 1, 2, 3, 8, 20)))
    out = {}
    for s in s_cases:
        spare = np.floor((capacity[s, new] - totals[s, new]).min() + 1.e-8)
        updated = 0
        for q in order_ids:
            amount = min(spare, rides[s, q])
            if spare < 1 or updated >= width:
                break
            if amount >= 1:
                row = matrices[s, q].copy()
                row[old] -= amount
                row[new] += amount
                if not np.any((row > 0) & (row < 1. - 1.e-8)):
                    out[s, q] = row
                    spare -= amount
                    updated += 1
    return out


def _freight_parameters(model, axes, recovery):
    import numpy as np

    cap, travel = [], []
    for scenario, actions in zip(model["scenarios"], recovery):
        reduction = np.array([scenario["reduction"].get(str(e), 0.) for e in range(axes["e"])])
        delays = np.array([scenario["delay"].get(str(e), 0.) for e in range(axes["e"])])
        active = np.array([str(e) in actions for e in range(axes["e"])])
        cap.append((1 - reduction + .5 * active) * axes["cap"])
        travel.append((1 + delays * (1 - .7 * active)) * axes["duration"])
    return np.array(cap), np.array(travel)


def search_freight(data, incumbent, budget, api):
    import hashlib
    import numpy as np

    d = data["completed_model"]
    ax = api.freight_axes(data)
    form = incumbent["freight_plan"]
    if form["preparedness"] or d["budget"] >= 20000 or np.any(ax["a"] >= ax["b"]):
        raise ValueError("Expected the published acyclic order-arc model with unaffordable preparedness")
    graph = _FreightGraph(ax)
    exchanges = _freight_local_exchanges(graph, ax)
    plans = sorted(form["scenarios"], key=lambda p: p["scenario"])
    probs = np.array([s["probability"] for s in d["scenarios"]])
    recovery = [p["recovery"] for p in plans]
    matrices = np.stack([api.freight_matrices(p, ax, data)[0] for p in plans])
    totals = matrices.sum(axis=1)
    vehicles = np.ceil(totals / ax["v"])
    capacity, travel = _freight_parameters(d, ax, recovery)
    value = float(incumbent["objective"])
    bound = float(api.freight_cost_bound(data, ax)[0])
    rng = np.random.default_rng(budget.seed)
    seen = set()
    attempts = 0
    dirty = False
    trial_duration = .004
    recovery_duration = max(.35, budget.finalization_seconds)
    checkpoint_duration = 1.5 * budget.finalization_seconds
    scenario_count = len(plans)

    def incumbent_from(policy):
        report = api.freight_check(data, policy)
        score = policy["objective"]
        if not report["passed"] or abs(score - value) > 1.e-5 or score < bound - 1.e-7:
            raise ArithmeticError(("Incremental freight objective disagrees with all original order and arc rows",
                                   score, value, report))
        candidate = dict(incumbent, **policy, objective_value=score, best_bound=bound, validation=report,
                         mip_gap=(score - bound) / max(1.e-12, abs(score)),
                         algorithm="Residual shortest paths, coupled shipment exchanges, and scenario recovery search with original fleet, flow and objective replay.")
        budget.accept(candidate, force=True)

    while budget.active(trial_duration):
        promote = dirty and (budget.clock() - budget.last_checkpoint > 30 or
                             (not budget.supervised and budget.remaining() < 2.5 * checkpoint_duration))
        if promote:
            buffer = 3 * checkpoint_duration if budget.supervised else checkpoint_duration
            if budget.admit(buffer):
                checkpoint_start = budget.clock()
                incumbent_from(api.freight_policy(data, ax, matrices, recovery, {}))
                checkpoint_duration = max(checkpoint_duration, budget.clock() - checkpoint_start)
                dirty = False
            elif not budget.supervised:
                break
        began = budget.clock()
        attempts += 1
        change_recovery = attempts % 31 == 0 and budget.admit(recovery_duration)
        next_recovery = recovery.copy()
        cap, trips = capacity, travel
        if change_recovery:
            affected_case = int(rng.integers(1, scenario_count))
            # The completed source model defines one recovery option per
            # arc. Sample the incident arcs often but retain all options.
            incident = d["scenarios"][affected_case]["affected"]
            options = sorted(incident) if incident and rng.random() < .6 else np.arange(ax["e"])
            num = int(rng.integers(min(len(options), d["budget"] // 5000) + 1))
            selected = sorted(rng.choice(options, num, replace=False))
            next_recovery[affected_case] = {str(e): 0 for e in selected}
            if next_recovery[affected_case] == recovery[affected_case]:
                continue
            cap, trips = _freight_parameters(d, ax, next_recovery)
        count = int(rng.choice((1, 1, 1, 1, 2, 3, 6)))
        ids = rng.choice(scenario_count * ax["k"], size=count, replace=False)
        if change_recovery:
            ids = (affected_case * ax["k"]) + rng.choice(ax["k"], size=count, replace=False)
        edits = {}
        loads = totals.copy()
        incremental = np.zeros_like(loads)
        order_cost = np.zeros(scenario_count)
        known_fleet = vehicles.max(axis=0)
        pair_mode = bool(exchanges) and attempts % 3 != 0 and not change_recovery
        if pair_mode:
            edits = _freight_exchange(rng, ax, matrices, totals, cap, exchanges[int(rng.integers(len(exchanges)))])
        else:
            for position in ids:
                s, q = divmod(int(position), ax["k"])
                old = matrices[s, q]
                row = _freight_move(rng, graph, ax, q, old, loads[s], cap[s], known_fleet, trips[s])
                if row is None or np.array_equal(old, row) or np.any((row > 0) & (row < 1 - 1.e-8)):
                    continue
                edits[s, q] = row
        for (s, q), row in edits.items():
            old = matrices[s, q]
            loads[s] += row - old
            incremental[s] += np.ceil(row / ax["v"]) - np.ceil(old / ax["v"])
            actions = len(recovery[s])
            order_cost[s] += (_freight_order_cost(d, ax, row, q, travel[s], actions)
                              - _freight_order_cost(d, ax, old, q, travel[s], actions))
        if (not edits and not change_recovery) or np.any(loads > cap + 1.e-8):
            continue
        key = hashlib.blake2b(digest_size=20)
        key.update(str((value, tuple(sorted(edits)), next_recovery)).encode("ascii"))
        for entry in sorted(edits):
            key.update(edits[entry].tobytes())
        digest = key.digest()
        if digest in seen:
            continue
        seen.add(digest)
        next_vehicles = np.ceil(loads / ax["v"])
        family = "shared_fleet_arc_exchanges" if pair_mode else "coupled_original_order_routes"
        if change_recovery:
            family = "incident_recovery_and_rerouting"
            trial = matrices.copy()
            for index, row in edits.items():
                trial[index] = row
            candidate = api.freight_policy(data, ax, trial, next_recovery, {})
            score = candidate["objective"]
        else:
            consolidation = incremental - (next_vehicles - vehicles)
            marginal = ((next_vehicles.max(axis=0) - known_fleet) @ ax["fixed"]
                        + probs @ ((loads - totals) @ ax["price"] + consolidation @ ax["batch_price"] + order_cost))
            score = value + marginal
        if budget.supervised and not budget.active():
            budget.cutoff(began, family)
            break
        budget.evaluated(began, family=family)
        if change_recovery:
            recovery_duration = max(recovery_duration, budget.last_duration)
        else:
            trial_duration = .85 * trial_duration + .15 * budget.last_duration
        if score < value - 1.e-7:
            for index, row in edits.items():
                matrices[index] = row
            value, recovery, totals, vehicles, capacity, travel = score, next_recovery, loads, next_vehicles, cap, trips
            dirty = True
    budget.finish_search()
    if dirty and (budget.supervised or budget.admit(checkpoint_duration)):
        incumbent_from(api.freight_policy(data, ax, matrices, recovery, {}))


_FULL_BUDGET_SEARCH = {"P0199": search_freight}
if __name__ == '__main__' and '--published-instance' in _sys.argv:
    raise SystemExit(_budget_published("P0199", _sys.argv[1:], _budget_clock()))

if __name__ == '__main__':
    _key = 'generator.py'
    if len(_sys.argv) > 2 and _sys.argv[1] == '--_component':
        _key = _sys.argv[2]
        _sys.argv = [str(_SCRIPT)] + _sys.argv[3:]
    _load_component(_key, '__main__')
