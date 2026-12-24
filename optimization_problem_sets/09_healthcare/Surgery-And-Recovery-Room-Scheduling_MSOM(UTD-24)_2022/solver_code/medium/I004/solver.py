from __future__ import annotations
import json
import os
import sys
import time as time_module

import gurobipy as gp
from gurobipy import GRB
from constraint_validation import checked_optimize

LEGACY_STAGE_FIELDS = {
    "OR_duration_slots": "OR",
    "PACU_duration_slots": "PACU",
}

def _safe_int(value_in, default=0):
    try:
        return int(value_in)
    except (TypeError, ValueError):
        return default

def _safe_float(value_in, default=0.0):
    try:
        return float(value_in)
    except (TypeError, ValueError):
        return float(default)

def _status_name(status_code):
    status_map = {
        GRB.OPTIMAL: "Optimal",
        GRB.INFEASIBLE: "Infeasible",
        GRB.UNBOUNDED: "Unbounded",
        GRB.TIME_LIMIT: "TimeLimit",
        GRB.INTERRUPTED: "Interrupted",
    }
    return status_map.get(status_code, str(status_code))

def _slot_active(start_slot, duration, slot):
    return start_slot <= slot < start_slot + duration

def _extract_stage_durations(item):
    durations = {}
    raw = item.get("duration_slots", {})
    if isinstance(raw, dict):
        for stage_name, value in raw.items():
            duration = _safe_int(value, -1)
            if duration >= 0:
                durations[str(stage_name)] = duration

    for field_name, stage_name in LEGACY_STAGE_FIELDS.items():
        if field_name in item:
            duration = _safe_int(item.get(field_name), -1)
            if duration >= 0:
                durations[stage_name] = duration
    return durations

def build_patients(data):
    patients = []

    patient_list = data.get("patients", [])
    if isinstance(patient_list, list) and patient_list:
        for idx, item in enumerate(patient_list):
            if not isinstance(item, dict):
                continue

            durations = _extract_stage_durations(item)
            if not durations or "OR" not in durations or "PACU" not in durations:
                continue

            patients.append(
                {
                    "id": str(item.get("id", f"P{idx + 1:03d}")),
                    "durations": {
                        "OR": durations["OR"],
                        "PACU": durations["PACU"],
                    },
                }
            )

    if patients:
        return patients

    groups = data.get("patient_groups", {})
    if not isinstance(groups, dict):
        return patients

    counter = 1
    for group_name, group_data in groups.items():
        if not isinstance(group_data, dict):
            continue

        count = _safe_int(group_data.get("sampled_patient_count", 0), 0)
        durations = _extract_stage_durations(group_data)
        if count <= 0 or "OR" not in durations or "PACU" not in durations:
            continue

        for replica in range(count):
            patients.append(
                {
                    "id": f"P{counter:03d}",
                    "group": str(group_name),
                    "replica": replica + 1,
                    "durations": {
                        "OR": durations["OR"],
                        "PACU": durations["PACU"],
                    },
                }
            )
            counter += 1

    return patients

def _extract_fixed_capacities(data):
    fixed = data.get("fixed_capacities", {})
    if isinstance(fixed, dict):
        r_or = _safe_int(fixed.get("OR", fixed.get("R1", fixed.get("or", 0))), 0)
        r_pacu = _safe_int(fixed.get("PACU", fixed.get("R2", fixed.get("pacu", 0))), 0)
        if r_or > 0 and r_pacu > 0:
            return {"OR": r_or, "PACU": r_pacu}

    for source in (data, data.get("facility_context", {}), data.get("capacity", {}), data.get("capacities", {})):
        if not isinstance(source, dict):
            continue
        r_or = _safe_int(source.get("R1", source.get("OR", source.get("num_or", 0))), 0)
        r_pacu = _safe_int(source.get("R2", source.get("PACU", source.get("num_pacu", 0))), 0)
        if r_or > 0 and r_pacu > 0:
            return {"OR": r_or, "PACU": r_pacu}

    raise ValueError("MILP1 requires fixed capacities for OR and PACU, e.g. fixed_capacities={\"OR\":...,\"PACU\":...}.")

def _extract_costs(data):
    cost_parameters = data.get("cost_parameters", {}) if isinstance(data.get("cost_parameters"), dict) else {}
    overtime = cost_parameters.get("overtime_cost_per_slot", {}) if isinstance(cost_parameters.get("overtime_cost_per_slot"), dict) else {}
    capacity = cost_parameters.get("amortized_capacity_cost_per_unit_per_day", {}) if isinstance(cost_parameters.get("amortized_capacity_cost_per_unit_per_day"), dict) else {}

    for field, values in [("overtime_cost_per_slot", overtime), ("amortized_capacity_cost_per_unit_per_day", capacity)]:
        for stage, alias in [("OR", "1"), ("PACU", "2")]:
            if stage not in values and alias not in values:
                raise ValueError(f"Missing model cost parameter {field}.{stage}")

    return {
        "OR": {
            "overtime": _safe_float(overtime.get("OR", overtime.get("1", 0.0)), 0.0),
            "capacity": _safe_float(capacity.get("OR", capacity.get("1", 0.0)), 0.0),
        },
        "PACU": {
            "overtime": _safe_float(overtime.get("PACU", overtime.get("2", 0.0)), 0.0),
            "capacity": _safe_float(capacity.get("PACU", capacity.get("2", 0.0)), 0.0),
        },
    }

def _extract_regular_hours(data):
    planning_horizon = data.get("planning_horizon", {}) if isinstance(data.get("planning_horizon"), dict) else {}
    facility_context = data.get("facility_context", {}) if isinstance(data.get("facility_context"), dict) else {}
    regular_windows = facility_context.get("regular_time_windows", {}) if isinstance(facility_context.get("regular_time_windows"), dict) else {}

    t_direct = _safe_int(planning_horizon.get("T", data.get("T", 0)), 0)
    if t_direct > 0:
        return t_direct

    candidates = []
    for stage in ["OR", "PACU"]:
        stage_window = regular_windows.get(stage, {}) if isinstance(regular_windows.get(stage), dict) else {}
        end_slot = _safe_int(stage_window.get("end_slot", 0), 0)
        if end_slot > 0:
            candidates.append(end_slot)
    if candidates:
        return min(candidates)

    raise ValueError("Missing regular-hours parameter T")

def _extract_horizon_k(data, patients, capacities):
    planning_horizon = data.get("planning_horizon", {}) if isinstance(data.get("planning_horizon"), dict) else {}
    k_direct = _safe_int(planning_horizon.get("K", data.get("K", 0)), 0)
    if k_direct > 0:
        return k_direct

    raise ValueError("Missing planning-horizon parameter K; do not invent a horizon")

def _build_stage_rooms(stage_name, room_count, facility_context):
    resource_sets = facility_context.get("resource_sets", {}) if isinstance(facility_context.get("resource_sets"), dict) else {}
    provided = resource_sets.get(stage_name, []) if isinstance(resource_sets.get(stage_name), list) else []
    rooms = [str(item) for item in provided[:room_count]]
    while len(rooms) < room_count:
        rooms.append(f"{stage_name}_{len(rooms) + 1}")
    return rooms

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

"""Sparse form of fixed-room, no-wait surgery scheduling MILP1."""
def surgery_layout(data):
    import numpy as np
    patients=data['patients']
    ids=[p['id'] for p in patients]
    if len(set(ids))!=len(ids):raise ValueError('Every patient needs a distinct ID')
    horizon=data['planning_horizon']['K'];regular=data['planning_horizon']['T'];stages=('OR','PACU')
    next_column=0
    def block(*shape):
        nonlocal next_column
        count=int(np.prod(shape))
        values=np.arange(next_column,next_column+count,dtype=np.int32).reshape(shape)
        next_column+=count
        return values
    layout={}
    for stage in stages:
        rooms=data['fixed_capacities'][stage];dur=np.array([p['duration_slots'][stage] for p in patients],dtype=np.int32)
        if rooms<1 or any(not 1<=v<=horizon for v in dur):raise ValueError('Invalid room count or duration')
        names=data.get('facility_context',{}).get('resource_sets',{}).get(stage,[])
        room_names=[str(names[i]) if i<len(names) else f'{stage}_{i+1}' for i in range(rooms)]
        x=[block(rooms,horizon-int(v)+1) for v in dur]
        layout[stage]=dict(room_names=room_names,dur=dur,x=x,y=block(len(ids),rooms,horizon),f=block(len(ids)),
                           z=block(horizon),g=block(rooms),h=block(rooms),omega=block(rooms,horizon))
    return ids,stages,horizon,regular,layout,next_column

def surgery_names(ids,stages,k,layout):
    for st in stages:
        d=layout[st]
        for i,p in enumerate(ids):
            for r,name in enumerate(d['room_names']):
                yield from ((f'x_{p}_{st}_{name}_{j}',c) for j,c in enumerate(d['x'][i][r]))
                yield from ((f'y_{p}_{st}_{name}_{j}',c) for j,c in enumerate(d['y'][i,r]))
            yield f'f_{p}_{st}',d['f'][i]
        for j,c in enumerate(d['z']):yield f'z_{st}_{j}',c
        for r,name in enumerate(d['room_names']):
            yield f'g_{st}_{name}',d['g'][r]
            yield f'h_{st}_{name}',d['h'][r]
            yield from ((f'omega_{st}_{name}_{j}',c) for j,c in enumerate(d['omega'][r]))

def surgery_matrix(data,layout_info):
    import numpy as np
    from scipy import sparse
    ids,stages,k,regular,layout,cols=layout_info
    n=len(ids);row_entries=[];column_entries=[];coefficients=[];rhs=[];sense=[];row_count=0
    types=np.full(cols,b'C');objective=np.zeros(cols)
    def rows(shape,relation,rhs_values=0):
        nonlocal row_count
        shape=shape if isinstance(shape,tuple) else (shape,)
        count=int(np.prod(shape))
        a=np.arange(row_count,row_count+count,dtype=np.int32).reshape(shape);row_count+=count
        sense.append(np.full(count,relation,dtype='S1'));rhs.append(np.broadcast_to(rhs_values,shape).ravel())
        return a
    def term(row,col,coeff=1.):
        row,col,vals=np.broadcast_arrays(row,col,coeff)
        row_entries.append(row.ravel().astype(np.int32,copy=False));column_entries.append(col.ravel().astype(np.int32,copy=False))
        coefficients.append(vals.ravel().astype(float,copy=False))
    assignments=rows((2,n),b'=',1)
    transfer=rows(n,b'>');no_wait=rows(n,b'<',layout['PACU']['dur'])
    for stage_index,st in enumerate(stages):
        d=layout[st];R=len(d['room_names']);ot=data['cost_parameters']['overtime_cost_per_slot'][st]
        edges=rows((R,k),b'<',1);stage_used=rows(k,b'=');term(stage_used,d['z'],-1)
        term(rows(k,b'<',R),d['z']);term(rows(1,b'=',d['dur'].sum()),d['z'])
        room_finish=rows((R,k),b'>',np.arange(1,k+1));term(room_finish,d['g'][:,None]);term(room_finish,d['omega'],k)
        room_used=rows((R,k),b'<',k);term(room_used,d['omega'],k)
        overtime=rows(R,b'<',regular);term(overtime,d['g']);term(overtime,d['h'],-1)
        objective[d['h']]=ot;types[d['y']]=types[d['omega']]=b'B'
        for i,xx in enumerate(d['x']):
            duration=int(d['dur'][i]);m=xx.shape[1];yy=d['y'][i];types[xx]=b'B'
            term(assignments[stage_index,i],xx)
            cover=rows(xx.shape,b'>');term(cover,xx,-duration)
            occupancy=rows((R,k),b'=');term(occupancy,yy)
            for dt in range(duration):
                term(cover,yy[:,dt:dt+m]);term(occupancy[:,dt:dt+m],xx,-1)
                term(edges[:,dt:dt+m],xx)
            term(stage_used,yy);term(room_used,yy)
            finish=rows(1,b'=');term(finish,xx,np.arange(duration,k+1));term(finish,d['f'][i],-1)
            if st=='PACU':
                term(transfer[i],xx,np.arange(m));term(no_wait[i],d['f'][i])
            else:
                term(transfer[i],d['f'][i],-1);term(no_wait[i],d['f'][i],-1)
    matrix=sparse.coo_matrix((np.concatenate(coefficients),(np.concatenate(row_entries),np.concatenate(column_entries))),shape=(row_count,cols)).tocsc()
    matrix.eliminate_zeros()
    return matrix,np.concatenate(sense),np.concatenate(rhs),types,objective

def surgery_start(data,info):
    """Construct a native incumbent by assigning contiguous OR and immediate PACU intervals."""
    import random
    import numpy as np
    ids,stages,k,regular,d,nv=info;n=len(ids);r=[len(d[st]['room_names']) for st in stages]
    dur=np.c_[d['OR']['dur'],d['PACU']['dur']];order=list(range(n));rng=random.Random(7289)
    keys=[lambda i:(-dur[i,1],dur[i,0]),lambda i:(dur[i,0]-dur[i,1],-sum(dur[i])),lambda i:-sum(dur[i]),lambda i:dur[i,0]]
    best=None;best_end=k+1
    for attempt in range(90):
        if attempt<len(keys):order.sort(key=keys[attempt])
        else:rng.shuffle(order)
        occupied=[[0]*k for _ in stages];starts=np.full(n,-1,dtype=int);end=0
        for i in order:
            a,b=map(int,dur[i])
            start=next((t for t in range(k-a-b+1) if max(occupied[0][t:t+a])<r[0] and max(occupied[1][t+a:t+a+b])<r[1]),None)
            if start is None:break
            starts[i]=start;end=max(end,start+a+b)
            for j in range(start,start+a):occupied[0][j]+=1
            for j in range(start+a,start+a+b):occupied[1][j]+=1
        if np.all(starts>=0) and end<best_end:best_end=end;best=starts
        if best_end<=regular:break
    if best is None:return None
    v=np.zeros(nv)
    for g,st in enumerate(stages):
        model=d[st];start=best if g==0 else best+dur[:,0];free=np.zeros(r[g],dtype=int)
        for i in np.argsort(start,kind='stable'):
            room=int(np.argmin(free));s=int(start[i]);e=s+int(dur[i,g]);assert free[room]<=s
            v[model['x'][i][room,s]]=1;v[model['y'][i,room,s:e]]=1;v[model['f'][i]]=e;free[room]=e
        v[model['g']]=free;v[model['h']]=np.maximum(0,free-regular)
        v[model['z']]=v[model['y']].sum(axis=(0,1));v[model['omega']]=(np.arange(1,k+1)>free[:,None])
    return v

def encode_surgery_vector(vector):
    import base64
    import zlib
    import numpy as np
    return base64.b64encode(zlib.compress(np.asarray(vector,dtype='<f8').tobytes(),6)).decode('ascii')


def decode_surgery_vector(text,count):
    import base64
    import zlib
    import numpy as np
    if type(text)!=str:
        raise ValueError('Packed original surgery coordinates must be a string')
    payload=base64.b64decode(text,validate=True)
    decomp=zlib.decompressobj()
    try:raw=decomp.decompress(payload,8*count+1)
    except zlib.error as exc:raise ValueError('Invalid compressed surgery coordinates') from exc
    if len(raw)!=8*count or not decomp.eof or decomp.unused_data or decomp.unconsumed_tail:
        raise ValueError('Incorrect size or trailing packed surgery coordinates')
    out=np.frombuffer(raw,dtype='<f8')
    if not np.isfinite(out).all():raise ValueError('Nonfinite surgery coordinate')
    return out


def check_surgery(data,candidate,tolerance=1e-5):
    """Check the submission's original named decisions against every MILP1 row and domain."""
    import numpy as np
    info=surgery_layout(data);ids,stages,k,regular,d,nv=info
    if data.get('surgery_primal_layout')=='original-operating-recovery-rooms-f64-v1' and 'surgery_primal' in candidate:
        try:v=decode_surgery_vector(candidate['surgery_primal'],nv)
        except (ValueError,TypeError) as exc:return dict(passed=False,error=str(exc),method='fixed_capacity_two_stage_schedule')
    else:
        named=candidate['decision_values']
        if len(named)!=nv:raise ValueError('Expected exactly one value for every MILP1 decision')
        v=np.empty(nv)
        for key,col in surgery_names(ids,stages,k,d):v[col]=named[key]
    if not np.isfinite(v).all():raise ValueError('Nonfinite assignment')
    mat,sense,rhs,types,c=surgery_matrix(data,info)
    diff=mat@v-rhs
    residuals=dict(equality=float(np.max(abs(diff[sense==b'=']),initial=0)),greater=float(np.max(-diff[sense==b'>'],initial=0)),
                   less=float(np.max(diff[sense==b'<'],initial=0)),nonnegative=float(np.max(-v,initial=0)),
                   binary=float(np.max(np.minimum(abs(v[types==b'B']),abs(v[types==b'B']-1)),initial=0)))
    capcost=sum(data['cost_parameters']['amortized_capacity_cost_per_unit_per_day'][s]*len(d[s]['room_names']) for s in stages)
    obj=capcost+float(c@v);residuals['objective']=abs(float(candidate.get('objective',candidate.get('objective_value')))-obj)
    return dict(passed=max(residuals.values())<=tolerance,variables=nv,constraints=len(rhs),residuals=residuals,objective_recomputed=obj,method='fixed_capacity_two_stage_schedule')

def solve_surgery(data):
    import time
    import gurobipy as gp
    import numpy as np
    import os
    started=time.monotonic();deadline=min(started+3600,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    info=surgery_layout(data);ids,stages,k,regular,d,nv=info
    mat,sense,rhs,types,c=surgery_matrix(data,info)
    capcost=sum(data['cost_parameters']['amortized_capacity_cost_per_unit_per_day'][s]*len(d[s]['room_names']) for s in stages)
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,objcon=capcost,vtype=types,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            start=surgery_start(data,info)
            if start is not None:model.setAttr('Start',model.getVars(),start)
            if np.min(c)>=0:model.Params.BestObjStop=capcost+1e-7
            model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise ValueError(f'No feasible surgery schedule, Gurobi {model.Status}')
            v=np.asarray(model.getAttr('X'));obj=model.ObjVal
            meta=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status,nonzeros=model.NumNZs,
                      host_memory=available,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed)
    del mat
    if data.get('surgery_primal_layout')=='original-operating-recovery-rooms-f64-v1':
        result=dict(status='optimal' if (np.min(c)>=0 and abs(obj-capcost)<=1e-7) or meta['raw_status']==2 else 'feasible_not_proven_optimal',
                    objective=obj,best_bound=capcost,solver_metadata=meta,surgery_primal=encode_surgery_vector(v))
        result['validation']=check_surgery(data,result)
        if not result['validation']['passed']:raise ValueError(result['validation'])
        return result
    result=dict(status='optimal' if (np.min(c)>=0 and abs(obj-capcost)<=1e-7) or meta['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=obj,solver_metadata=meta,
                decision_values={name:float(v[col]) for name,col in surgery_names(ids,stages,k,d)},fixed_capacities=data['fixed_capacities'],planning_horizon_K=k,regular_hours_T=regular,
                model_variant='milp1_fixed_capacity',cost_breakdown={'capacity_cost':capcost,'overtime_cost':obj-capcost,'total_cost':obj},schedule=[],room_summary={},occupancy_by_stage_and_slot={})
    for i,p in enumerate(ids):
        patient=dict(patient_id=p,stages=[])
        for st in stages:
            group=d[st];room,s=np.unravel_index(np.argmax(v[group['x'][i]]),group['x'][i].shape);duration=int(group['dur'][i]);end=int(s)+duration
            record=dict(stage=st,room=group['room_names'][room],start_slot=int(s),end_slot=end,duration_slots=duration,completion_time=float(v[group['f'][i]]))
            patient['stages'].append(record)
            for key in ('room','start_slot','end_slot','duration_slots'):patient[st+'_'+key]=record[key]
        result['schedule'].append(patient)
    for st in stages:
        g=d[st];rooms=g['room_names']
        result['room_summary'][st]=dict(capacity=len(rooms),rooms=rooms,room_finish_times=dict(zip(rooms,v[g['g']].tolist())),room_overtime=dict(zip(rooms,v[g['h']].tolist())))
        result['occupancy_by_stage_and_slot'][st]={str(j):float(val) for j,val in enumerate(v[g['z']])}
    result['validation']=check_surgery(data,result)
    result['solve_time_seconds']=time.monotonic()-started
    if result['validation']['passed'] and abs(obj-capcost)<=1e-7 and np.min(c)>=0:
        result['optimality_certificate']='The checked schedule has zero overtime and attains the fixed capacity cost, a global lower bound because overtime rates and durations are nonnegative.'
    return result

def solve_milp1_fixed_capacity(data, time_limit_seconds=3600):
    if data.get("sparse_milp1"):
        return solve_surgery(data)
    start_time = time_module.time()
    if not isinstance(data, dict):
        raise ValueError("Input data must be a dictionary.")

    patients = build_patients(data)
    if len({q["id"] for q in patients}) != len(patients):
        raise ValueError("Patient IDs must be unique")
    if isinstance(data.get("patients"), list) and len(patients) != len(data["patients"]):
        raise ValueError("Missing patient processing durations; no patient may be silently omitted")
    if not patients:
        return {
            "status": "InvalidInput",
            "message": "No valid patients with OR and PACU durations were found.",
            "model_variant": "milp1_fixed_capacity",
            "paper_alignment": "Original MILP1 with fixed OR and PACU capacities.",
            "fixed_capacities": None,
            "solve_time_seconds": round(time_module.time() - start_time, 6),
            "schedule": [],
            "cost_breakdown": {
                "capacity_cost": None,
                "overtime_cost": None,
                "total_cost": None,
            },
        }

    capacities = _extract_fixed_capacities(data)
    costs = _extract_costs(data)
    regular_hours = _extract_regular_hours(data)
    facility_context = data.get("facility_context", {}) if isinstance(data.get("facility_context"), dict) else {}
    k = _extract_horizon_k(data, patients, capacities)

    stages = ["OR", "PACU"]
    stage_rooms = {
        "OR": _build_stage_rooms("OR", capacities["OR"], facility_context),
        "PACU": _build_stage_rooms("PACU", capacities["PACU"], facility_context),
    }

    model = gp.Model("milp1_fixed_capacity")
    model.Params.Threads = 2
    model.Params.OutputFlag = 0
    model.Params.TimeLimit = 3600

    patient_ids = [patient["id"] for patient in patients]
    patient_by_id = {patient["id"]: patient for patient in patients}

    x = {}
    y = {}
    z = {}
    finish = {}
    room_finish = {}
    overtime = {}
    omega = {}

    for patient in patients:
        pid = patient["id"]
        for stage in stages:
            duration = patient["durations"][stage]
            for room in stage_rooms[stage]:
                for start in range(0, k - duration + 1):
                    x[(pid, stage, room, start)] = model.addVar(vtype=GRB.BINARY, name=f"x_{pid}_{stage}_{room}_{start}")
                for slot in range(k):
                    y[(pid, stage, room, slot)] = model.addVar(vtype=GRB.BINARY, name=f"y_{pid}_{stage}_{room}_{slot}")
            finish[(pid, stage)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"f_{pid}_{stage}")

    for stage in stages:
        for slot in range(k):
            z[(stage, slot)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"z_{stage}_{slot}")
        for room in stage_rooms[stage]:
            room_finish[(stage, room)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"g_{stage}_{room}")
            overtime[(stage, room)] = model.addVar(lb=0.0, vtype=GRB.CONTINUOUS, name=f"h_{stage}_{room}")
            for slot in range(k):
                omega[(stage, room, slot)] = model.addVar(vtype=GRB.BINARY, name=f"omega_{stage}_{room}_{slot}")

    for pid in patient_ids:
        patient = patient_by_id[pid]
        for stage in stages:
            duration = patient["durations"][stage]
            model.addConstr(
                gp.quicksum(
                    x[(pid, stage, room, start)]
                    for room in stage_rooms[stage]
                    for start in range(0, k - duration + 1)
                ) == 1,
                name=f"assign_{pid}_{stage}",
            )

    for stage in stages:
        for room in stage_rooms[stage]:
            for slot in range(1, k + 1):
                overlapping = []
                for pid in patient_ids:
                    duration = patient_by_id[pid]["durations"][stage]
                    start_min = max(0, slot - duration)
                    start_max = min(slot, k - duration + 1)
                    for start in range(start_min, start_max):
                        overlapping.append(x[(pid, stage, room, start)])
                model.addConstr(gp.quicksum(overlapping) <= 1, name=f"no_overlap_{stage}_{room}_{slot}")

    for pid in patient_ids:
        patient = patient_by_id[pid]
        for stage in stages:
            duration = patient["durations"][stage]
            for room in stage_rooms[stage]:
                for start in range(0, k - duration + 1):
                    covered_slots = range(start, min(k, start + duration))
                    model.addConstr(
                        gp.quicksum(y[(pid, stage, room, slot)] for slot in covered_slots) >= duration * x[(pid, stage, room, start)],
                        name=f"cover_{pid}_{stage}_{room}_{start}",
                    )
                for slot in range(k):
                    covering_starts = [
                        start for start in range(0, k - duration + 1) if _slot_active(start, duration, slot)
                    ]
                    model.addConstr(
                        y[(pid, stage, room, slot)] == gp.quicksum(x[(pid, stage, room, start)] for start in covering_starts),
                        name=f"occ_{pid}_{stage}_{room}_{slot}",
                    )

    for stage in stages:
        for slot in range(k):
            model.addConstr(
                gp.quicksum(y[(pid, stage, room, slot)] for pid in patient_ids for room in stage_rooms[stage]) == z[(stage, slot)],
                name=f"z_def_{stage}_{slot}",
            )
            model.addConstr(z[(stage, slot)] <= capacities[stage], name=f"capacity_{stage}_{slot}")
        model.addConstr(
            gp.quicksum(z[(stage, slot)] for slot in range(k)) == sum(patient["durations"][stage] for patient in patients),
            name=f"total_occupancy_{stage}",
        )

    for pid in patient_ids:
        patient = patient_by_id[pid]
        for stage in stages:
            duration = patient["durations"][stage]
            model.addConstr(
                gp.quicksum(
                    (start + duration) * x[(pid, stage, room, start)]
                    for room in stage_rooms[stage]
                    for start in range(0, k - duration + 1)
                ) == finish[(pid, stage)],
                name=f"finish_lb_{pid}_{stage}",
            )

        pacu_duration = patient["durations"]["PACU"]
        model.addConstr(
            gp.quicksum(
                start * x[(pid, "PACU", room, start)]
                for room in stage_rooms["PACU"]
                for start in range(0, k - pacu_duration + 1)
            ) >= finish[(pid, "OR")],
            name=f"transfer_lb_{pid}",
        )
        model.addConstr(
            finish[(pid, "PACU")] <= finish[(pid, "OR")] + pacu_duration,
            name=f"no_wait_{pid}",
        )

    for stage in stages:
        for room in stage_rooms[stage]:
            for slot in range(k):
                model.addConstr(
                    slot + 1 - room_finish[(stage, room)] <= k * omega[(stage, room, slot)],
                    name=f"room_finish_if_{stage}_{room}_{slot}",
                )
                model.addConstr(
                    gp.quicksum(y[(pid, stage, room, slot)] for pid in patient_ids) <= k * (1 - omega[(stage, room, slot)]),
                    name=f"room_finish_only_if_used_{stage}_{room}_{slot}",
                )
            model.addConstr(
                room_finish[(stage, room)] - regular_hours <= overtime[(stage, room)],
                name=f"overtime_def_{stage}_{room}",
            )

    objective = gp.quicksum(
        costs[stage]["overtime"] * overtime[(stage, room)] for stage in stages for room in stage_rooms[stage]
    ) + sum(costs[stage]["capacity"] * capacities[stage] for stage in stages)
    model.setObjective(objective, GRB.MINIMIZE)
    checked_optimize(model)

    status_text = _status_name(model.Status)
    capacity_cost_value = sum(costs[stage]["capacity"] * capacities[stage] for stage in stages)

    if model.SolCount == 0:
        return {
            "status": status_text,
            "model_variant": "milp1_fixed_capacity",
            "paper_alignment": "Original MILP1 with fixed OR and PACU capacities.",
            "fixed_capacities": capacities,
            "solve_time_seconds": round(time_module.time() - start_time, 6),
            "schedule": [],
            "cost_breakdown": {
                "capacity_cost": float(capacity_cost_value),
                "overtime_cost": None,
                "total_cost": None,
            },
        }

    schedule = []
    for patient in patients:
        pid = patient["id"]
        patient_schedule = {"patient_id": pid, "stages": []}
        for stage in stages:
            chosen_room = None
            chosen_start = None
            duration = patient["durations"][stage]
            for room in stage_rooms[stage]:
                for start in range(0, k - duration + 1):
                    if x[(pid, stage, room, start)].X > 0.5:
                        chosen_room = room
                        chosen_start = start
                        break
                if chosen_room is not None:
                    break

            stage_record = {
                "stage": stage,
                "duration_slots": duration,
                "room": chosen_room,
                "start_slot": chosen_start,
                "end_slot": None if chosen_start is None else chosen_start + duration,
                "completion_time": round(float(finish[(pid, stage)].X), 6),
            }
            patient_schedule["stages"].append(stage_record)

            if stage == "OR":
                patient_schedule["OR_duration_slots"] = duration
                patient_schedule["OR_room"] = chosen_room
                patient_schedule["OR_start_slot"] = chosen_start
                patient_schedule["OR_end_slot"] = None if chosen_start is None else chosen_start + duration
            if stage == "PACU":
                patient_schedule["PACU_duration_slots"] = duration
                patient_schedule["PACU_room"] = chosen_room
                patient_schedule["PACU_start_slot"] = chosen_start
                patient_schedule["PACU_end_slot"] = None if chosen_start is None else chosen_start + duration

        schedule.append(patient_schedule)

    overtime_cost_value = sum(
        costs[stage]["overtime"] * float(overtime[(stage, room)].X)
        for stage in stages
        for room in stage_rooms[stage]
    )

    room_summary = {
        stage: {
            "capacity": capacities[stage],
            "rooms": stage_rooms[stage],
            "room_finish_times": {
                room: round(float(room_finish[(stage, room)].X), 6) for room in stage_rooms[stage]
            },
            "room_overtime": {
                room: round(float(overtime[(stage, room)].X), 6) for room in stage_rooms[stage]
            },
        }
        for stage in stages
    }

    occupancy = {
        stage: {str(slot): round(float(z[(stage, slot)].X), 6) for slot in range(k)}
        for stage in stages
    }

    return {
        "status": status_text,
        "model_variant": "milp1_fixed_capacity",
        "paper_alignment": "Original MILP1 with fixed OR and PACU capacities.",
        "objective_value": float(model.ObjVal),
        "validation": model._full_constraint_validation,
        "decision_values": {variable.VarName: variable.X for variable in model.getVars()},
        "fixed_capacities": capacities,
        "solve_time_seconds": round(time_module.time() - start_time, 6),
        "regular_hours_T": regular_hours,
        "planning_horizon_K": k,
        "schedule": schedule,
        "room_summary": room_summary,
        "occupancy_by_stage_and_slot": occupancy,
        "cost_breakdown": {
            "capacity_cost": float(capacity_cost_value),
            "overtime_cost": float(overtime_cost_value),
            "total_cost": float(model.ObjVal),
        },
    }

def solve_from_json_file(json_path, time_limit_seconds=3600):
    if not os.path.exists(json_path):
        raise FileNotFoundError(f"JSON file not found: {json_path}")

    with open(json_path, "r", encoding="utf-8") as file_obj:
        data = json.load(file_obj)

    return solve_milp1_fixed_capacity(data, time_limit_seconds=time_limit_seconds)

if __name__ == "__main__":
    input_path = sys.argv[1] if len(sys.argv) > 1 else "input.json"
    if os.path.exists(input_path):
        result = solve_from_json_file(input_path, time_limit_seconds=3600)
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(
            json.dumps(
                {
                    "status": "InvalidInput",
                    "message": f"input file not found: {input_path}",
                },
                ensure_ascii=False,
                indent=2,
            )
        )
