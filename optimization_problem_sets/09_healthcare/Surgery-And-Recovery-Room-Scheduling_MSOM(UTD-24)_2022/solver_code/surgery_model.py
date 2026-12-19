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
