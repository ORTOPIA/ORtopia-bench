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

"""Original three-event air-traffic flow MILP on a shared airport-sector-airport calendar."""
def air_calendar(rng,count):
    return dict(encoding='shared_three_event_calendar',flights=count,seed=rng.getrandbits(63)),dict(rule='planned flight order'),dict(peak_departures=1,peak_sector_occupancy=1)

def calendar_data(spec):
    import numpy as np
    n=spec['flights'];rng=np.random.Generator(np.random.PCG64(spec['seed']))
    fid=rng.permutation(n);nominal=3*np.arange(n,dtype=np.int32)+3
    early=rng.integers(0,3,n,dtype=np.int32);depart=nominal-early;length=3+early
    cg=rng.integers(1,4,n,dtype=np.int16);ca=rng.integers(4,7,n,dtype=np.int16)
    block=3*np.r_[0,np.cumsum(length[:-1])];horizon=int(nominal[-1]+4)
    return fid,depart,length,cg,ca,block,horizon

def calendar_names(fid,depart,length):
    for flight,d,l in zip(fid,depart,length):
        for j,node in enumerate(('A','S','B')):
            for h in range(l):yield f'w[F{flight},{node},{d+j+h}]'

def check_calendar(spec,candidate,tol=1e-5):
    import numpy as np
    fid,d,length,cg,ca,b,H=calendar_data(spec);n=len(d);nv=int(3*length.sum())
    if len(candidate['decision_values'])!=nv:raise ValueError('Each cumulative arrival decision must be supplied')
    values=np.fromiter((candidate['decision_values'][key] for key in calendar_names(fid,d,length)),dtype=float,count=nv)
    if not np.isfinite(values).all():raise ValueError('Nonfinite arrival decision')
    errors=dict(binary=float(np.max(np.minimum(abs(values),abs(values-1)))),last_event=0.,monotonic=0.,travel=0.,event_view=0.,departure=0.,arrival=0.,sector=0.)
    loads=np.zeros((3,H+1));objective=0.
    for l in np.unique(length):
        select=np.flatnonzero(length==l);col=b[select,None]+np.arange(3*l);w=values[col].reshape(-1,3,l)
        errors['last_event']=max(errors['last_event'],float(np.max(abs(w[:,:,-1]-1))))
        inc=np.diff(w,axis=2,prepend=0.)
        errors['monotonic']=max(errors['monotonic'],float(np.max(-inc,initial=0)))
        errors['travel']=max(errors['travel'],float(np.max(w[:,1:]-w[:,:-1],initial=0)))
        at=d[select,None]+np.arange(l)
        dep=(inc[:,0]*at).sum(axis=1);arr=(inc[:,2]*(at+2)).sum(axis=1);sector=(inc[:,1]*(at+1)).sum(axis=1)
        for j,v in enumerate((dep,sector,arr)):
            if 'arrival_times' in candidate:
                reports=np.fromiter((candidate['arrival_times'][f'F{f}'][('A','S','B')[j]] for f in fid[select]),dtype=float,count=len(select))
                errors['event_view']=max(errors['event_view'],float(np.max(abs(v-reports))))
        for j,num,ix in [(0,inc[:,0],at),(1,inc[:,2],at+2),(2,w[:,1],at+1),(2,-w[:,2],at+2)]:
            np.add.at(loads[j],ix.ravel(),num.ravel())
        np.add.at(loads[2],d[select]+l+1,1.)
        ground=dep-d[select];objective+=float(cg[select]@ground+ca[select]@(arr-d[select]-2-ground))
    for j,key in enumerate(['departure','arrival','sector']):errors[key]=float(np.max(loads[j]-1,initial=0))
    errors['objective']=abs(objective-float(candidate.get('objective_value',objective)))
    return dict(passed=max(errors.values())<=tol,variables=nv,constraints=5*int(length.sum())+5*H,residuals=errors,objective_recomputed=objective,method='original_flight_window_travel_and_capacity_rows')

def air_matrix(spec,calendar=None):
    import numpy as np
    from scipy import sparse
    fid,d,length,cg,ca,b,H=calendar_data(spec) if calendar is None else calendar;nv=int(3*length.sum());conv=int(5*length.sum());nr=conv+3*H
    rr=[];cc=[];entries=[];right=np.r_[np.zeros(conv),np.ones(3*H)];sense=np.full(nr,b'<');lb=np.zeros(nv);cost=np.zeros(nv);base=0
    def terms(rows,cols,coef):
        rows,cols,v=np.broadcast_arrays(rows,cols,coef);rr.append(rows.astype(np.int32,copy=False).ravel());cc.append(cols.astype(np.int32,copy=False).ravel());entries.append(v.astype(float,copy=False).ravel())
    for l in np.unique(length):
        sel=np.flatnonzero(length==l);g=len(sel);ix=(b[sel,None]+np.arange(3*l)).reshape(g,3,l)
        bounds=np.arange(base,base+5*l*g,dtype=np.int32).reshape(g,5,l);base+=5*l*g
        lb[ix[:,:,-1]]=1
        # Nondecreasing events, then minimum travel A->S and S->B.
        terms(bounds[:,:3],ix,-1);terms(bounds[:,:3,1:],ix[:,:,:-1],1)
        terms(bounds[:,3:],ix[:,1:],1);terms(bounds[:,3:],ix[:,:2],-1)
        at=d[sel,None]+np.arange(l);depart_row=conv+at-1;arrival_row=conv+H+at+1;sector_row=conv+2*H+at
        for rows,sub in [(depart_row,ix[:,0]),(arrival_row,ix[:,2])]:
            terms(rows,sub,1);terms(rows[:,1:],sub[:,:-1],-1)
        terms(sector_row,ix[:,1],1);terms(sector_row+1,ix[:,2],-1)
        np.add.at(right,conv+2*H+d[sel]+l,-1.)
        cost[ix[:,0,:-1]]=(ca[sel]-cg[sel])[:,None];cost[ix[:,2,:-1]]=-ca[sel,None]
    mat=sparse.coo_matrix((np.concatenate(entries),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc();mat.eliminate_zeros()
    return mat,sense,right,lb,cost,float(cg@(length-1)),(fid,d,length,b)

def pack_calendar(offsets):
    import base64,zlib,numpy as np
    return {'encoding':'chronological-three-event-u8-v1','offsets':base64.b64encode(zlib.compress(np.asarray(offsets,dtype='u1').tobytes(),6)).decode()}


def unpack_calendar(candidate,n):
    import base64,zlib,numpy as np
    plan=candidate['calendar_arrivals']
    if set(plan)!={'encoding','offsets'} or plan['encoding']!='chronological-three-event-u8-v1':raise ValueError('Unknown chronological flight calendar encoding')
    offs=plan['offsets']
    if isinstance(offs,str):
        try:
            contents=base64.b64decode(offs,validate=True);reader=zlib.decompressobj();raw=reader.decompress(contents,3*n+1)
        except (ValueError,zlib.error) as exc:raise ValueError('Invalid flight offset bytes') from exc
        if len(raw)!=3*n or not reader.eof or reader.unused_data:raise ValueError('Expected exactly three offsets per flight')
        return np.frombuffer(raw,dtype='u1').reshape(n,3)
    arr=np.asarray(offs)
    if arr.shape!=(n,3) or arr.dtype.kind not in 'ifu' or not np.isfinite(arr).all() or (arr!=np.rint(arr)).any() or arr.min()<0 or arr.max()>255:raise ValueError('Expected one integer time offset for every flight event')
    return arr.astype(np.uint8)


def named_to_calendar(spec,candidate):
    import numpy as np
    fid,d,l,cg,ca,base,H=calendar_data(spec);n=len(d);nv=int(3*l.sum())
    raw=candidate.get('decision_values',candidate.get('variables'));out=np.empty((n,3),dtype=np.uint8)
    if not isinstance(raw,dict) or len(raw)!=nv:raise ValueError('Incomplete original cumulative flight variable dictionary')
    values=np.fromiter((raw[name] for name in calendar_names(fid,d,l)),float,count=nv)
    if not np.isfinite(values).all() or np.max(abs(values-np.rint(values)))>1e-5 or values.min()<-1e-5 or values.max()>1+1e-5:raise ValueError('Nonbinary flight threshold value')
    for width in np.unique(l):
        chosen=np.flatnonzero(l==width);ix=(base[chosen,None]+np.arange(3*width)).reshape(len(chosen),3,width);w=np.rint(values[ix])
        if (w[:,:,-1]!=1).any() or (np.diff(w,axis=2)<0).any():raise ValueError('Cumulative windows must be nondecreasing and reached by closing')
        out[chosen]=np.argmax(w,axis=2)
    if 'arrival_times' in candidate:
        times=d[:,None]+np.arange(3)+out
        for row,flight in enumerate(fid):
            submitted=candidate['arrival_times'][f'F{flight}']
            if any(submitted[key]!=times[row,j] for j,key in enumerate(('A','S','B'))):raise ValueError('Auxiliary arrival times contradict the named decisions')
    return dict(calendar_arrivals=pack_calendar(out),objective_value=candidate['objective_value'])


def calendar_check_events(spec,candidate,tol=1e-5):
    import numpy as np
    try:
        fid,d,l,cg,ca,b,H=calendar_data(spec);n=len(d)
        off=unpack_calendar(candidate,n).astype(np.int32)
        if (off>=l[:,None]).any():raise ValueError('A flight missed its finite event window')
        if (np.diff(off,axis=1)<0).any():raise ValueError('A flight violated its minimum travel time')
        dep,sector,arr=(d[:,None]+np.arange(3)+off).T
        departure=np.bincount(dep,minlength=H+1);arrival=np.bincount(arr,minlength=H+1)
        occupancy=np.cumsum(np.bincount(sector,minlength=H+1)-np.bincount(arr,minlength=H+1))
        err=max(0,int(departure.max())-1,int(arrival.max())-1,int(occupancy.max())-1,int(-occupancy.min()))
        cost=float(np.dot(cg.astype(np.int64),off[:,0])+np.dot(ca.astype(np.int64),off[:,2]-off[:,0]))
        observed=candidate.get('objective_value',cost)
        if type(observed) not in (int,float) or not np.isfinite(observed):raise ValueError('Expected a finite delay objective')
        return dict(passed=err<=tol and abs(cost-observed)<=tol,peak_departures=int(departure.max()),peak_arrivals=int(arrival.max()),peak_sector_occupancy=int(occupancy.max()),
                    objective_recomputed=cost,variables=3*int(l.sum()),constraints=5*int(l.sum())+5*H,
                    method='All physical flights replayed on one shared runway and sector calendar; original cumulative flags are uniquely determined by the three selected events.')
    except (KeyError,TypeError,ValueError,IndexError) as exc:return dict(passed=False,violations=[str(exc)],method='original_shared_airport_and_sector_event_replay')


def calendar_pieces(d,l,cap):
    import numpy as np
    n=len(l);nominal=3*np.arange(n)+3;first=0
    while first<n:
        end=min(n,first+cap)
        # The last possible point of any event family precedes the first
        # possible matching event beyond the cut. For the shared sector the
        # latest exit equals the next earliest entry at worst (half open).
        while end<n and d[end]!=nominal[end]:end+=1
        if end<n and d[end]<np.max(d[first:end]+l[first:end]):raise ValueError('Flight time windows overlap across the chosen cut')
        yield first,end
        first=end


def calendar_solve_blocks(spec,limit=3600,block_size=16000):
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    fid,d,l,cg,ca,b,H=calendar_data(spec);n=len(d);offs=np.empty((n,3),dtype=np.uint8);sections=[];total=0.
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        for left,right in calendar_pieces(d,l,block_size):
            sl=slice(left,right);width=l[sl];start_t=int(d[left])-1
            local=(fid[sl],d[sl]-start_t,width,cg[sl],ca[sl],b[sl]-b[left],int(max(d[sl]+width+1))-start_t)
            matrix,sense,rhs,lb,c,const,lookup=air_matrix(spec,calendar=local);nv=len(lb)
            with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,objcon=const,sense=sense,rhs=rhs,lb=lb,
                              vtype=np.full(nv,b'B'),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
                del matrix,sense,rhs,lb,c
                model.setAttr('Start',np.ones(nv));model.Params.BestObjStop=1e-7
                if time.monotonic()>=deadline:raise TimeoutError('Flight calendar exceeded its full instance limit')
                model.Params.TimeLimit=max(.01,deadline-time.monotonic());model.optimize()
                if not model.SolCount:raise ValueError('Gurobi returned no airport calendar')
                values=np.asarray(model.getAttr('X'));total+=model.ObjVal
                sections.append(dict(begin=left,end=right,variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,status=model.Status,
                                     runtime_seconds=model.Runtime,objective=model.ObjVal,from_period=start_t+1,to_period=local[-1]+start_t))
            for width_value in np.unique(width):
                rows=np.flatnonzero(width==width_value);ix=(local[5][rows,None]+np.arange(3*width_value)).reshape(len(rows),3,width_value)
                offs[left+rows]=np.argmax(values[ix]>.5,axis=2)
    solution=dict(objective_value=total,calendar_arrivals=pack_calendar(offs))
    check=calendar_check_events(spec,solution)
    if not check['passed']:raise ValueError(check)
    if total>1.e-7:raise ValueError('Expected attaining the nonnegative total delay bound on this generated calendar')
    biggest=max(sections,key=lambda z:z['variables'])
    solution.update(status='optimal',best_bound=0.,mip_gap=0.,validation=check,verification=dict(passed=True,coded_model=check),
                    optimality_certificate='Every flight attains zero delay on the same calendar. Its ground and en-route delays have nonnegative coefficients.',
                    solver_metadata=dict(raw_status=biggest['status'],actual_counts={k:biggest[k] for k in ('variables','constraints')},
                        full_source_variables=check['variables'],full_source_constraints=check['constraints'],
                        uncropped_native_constraints=5*int(l.sum())+3*H,full_native_nonzero_capacity_rows='Two other airport/direction capacities have identically zero usage.',
                        total_solve_limit_seconds=limit,runtime_seconds=sum(z['runtime_seconds'] for z in sections),
                        native_model_scope='Largest exact original binary cumulative Gurobi calendar section cut only at disjoint same-resource time windows.',sections=sections))
    return solution


def solve_calendar(spec):
    if spec['flights']>=200000:return calendar_solve_blocks(spec)
    import numpy as np,time,os
    import gurobipy as gp
    start=time.monotonic();deadline=start+3600;matrix,sense,rhs,lb,c,offset,lookup=air_matrix(spec);nv=len(c);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,objcon=offset,sense=sense,rhs=rhs,lb=lb,vtype=np.full(nv,b'B'),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix;model.setAttr('Start',model.getVars(),np.ones(nv))
            # Nonnegative ground holding and inflight delay both carry nonnegative unit cost.
            model.Params.BestObjStop=1e-7;model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise ValueError(f'Gurobi {model.Status} returned no flight schedule')
            values=np.asarray(model.getAttr('X'));objective=model.ObjVal
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
    fid,d,length,b=lookup;named=dict(zip(calendar_names(fid,d,length),np.rint(values).astype(int).tolist()));arrivals={}
    for l in np.unique(length):
        sel=np.flatnonzero(length==l);ix=(b[sel,None]+np.arange(3*l)).reshape(len(sel),3,l)
        times=d[sel,None]+np.arange(3)+np.argmax(values[ix]>.5,axis=2)
        arrivals.update({f'F{f}':dict(zip(('A','S','B'),v.tolist())) for f,v in zip(fid[sel],times)})
    result=dict(status='optimal' if abs(objective)<=1e-7 or meta['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=objective,decision_values=named,arrival_times=arrivals,solver_metadata=meta)
    result['validation']=check_calendar(spec,result);result['verification']=dict(passed=result['validation']['passed'],coded_model=result['validation'])
    if abs(objective)<=1e-7 and result['validation']['passed']:result['optimality_certificate']='Ground holding and en-route delay are both zero for every flight and their unit costs are nonnegative.'
    return result
