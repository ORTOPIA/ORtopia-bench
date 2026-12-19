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

def path_dimensions(data):
    import numpy as np
    if data.get('admissible_clubs') != {'encoding':'all_path_intervals_start_then_length'}:
        raise ValueError('Unsupported path club encoding')
    raw=data['G']['path_order']
    if not isinstance(raw,list) or len(raw)<5 or any(type(v) is not int for v in raw):
        raise ValueError('A path needs integer vertex labels')
    order=np.asarray(raw,dtype=np.int32)
    n=len(order)
    if int(order.min())!=0 or int(order.max())!=n-1 or np.count_nonzero(np.bincount(order,minlength=n))!=n:
        raise ValueError('Path order must be a permutation of vertex labels 0..n-1')
    s=data['s']
    if type(s) is not int or not 1<=s<n:
        raise ValueError('Invalid path diameter')
    width=s+1
    counts=np.minimum(width,np.arange(n,0,-1,dtype=np.int32))
    first=np.empty(n+1,dtype=np.int32)
    m=int(counts.sum(dtype=np.int64))
    if m>2147483647:raise ValueError('Column index exceeds the 32-bit sparse solver interface')
    first[0]=0
    np.cumsum(counts,out=first[1:])
    return order,counts,first

def check_path(data, candidate, tolerance=1e-6):
    import numpy as np
    order,counts,first=path_dimensions(data)
    n=len(order);m=int(first[-1]);width=int(data['s'])+1
    values=np.asarray(candidate['variables']['lambda'],dtype=float)
    if values.shape!=(m,) or not np.isfinite(values).all():
        raise ValueError('One finite lambda is required for every admissible interval')
    # Difference-array updates apply the actual fractional decision values to each
    # covered row as well, so small binary residuals cannot hide row violations.
    selected=np.flatnonzero(values)
    starts=np.searchsorted(first[1:],selected,side='right')
    ends=starts+1+selected-first[starts]
    change=np.bincount(starts,weights=values[selected],minlength=n+1)
    change-=np.bincount(ends,weights=values[selected],minlength=n+1)
    max_row=float(np.max(abs(np.cumsum(change[:-1])-1)))
    maximum_domain=float(np.max(np.minimum(abs(values),abs(values-1))))
    cost=float(values.sum())
    claimed=candidate.get('objective_value',candidate.get('objective',cost))
    lower=(n+width-1)//width
    return dict(passed=bool(max(max_row,maximum_domain)<=tolerance and abs(cost-claimed)<=tolerance),
                method='path_set_partition',variables=m,constraints=n,binary_violation=maximum_domain,
                row_violation=max_row,objective_recomputed=cost,cardinality_lower_bound=lower)

def solve_path(data,limit,validate_only=False):
    import time
    started=time.monotonic();deadline=started+limit
    import gurobipy as gp
    import numpy as np
    order,counts,first=path_dimensions(data)
    n=len(order);m=int(first[-1]);width=int(data['s'])+1
    starts=np.repeat(np.arange(n,dtype=np.int32),counts)
    length=np.arange(m,dtype=np.int32)-first[starts]+1
    total=int(length.sum(dtype=np.int64))
    if total>2147483647:raise ValueError('Nonzero count exceeds the 32-bit sparse solver interface')
    pointer=np.empty(m+1,dtype=np.int32);pointer[0]=0;np.cumsum(length,out=pointer[1:])
    row=np.empty(total,dtype=np.int32)
    for offset in range(width):
        columns=np.flatnonzero(length>offset)
        row[pointer[columns]+offset]=order[starts[columns]+offset]
    del starts,length,columns
    available=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('TimeLimit',limit)
        # The independent path-cover lower bound certifies the first incumbent
        # whenever it chooses the minimum number of allowed intervals.
        env.setParam('BestObjStop',float((n+width-1)//width)+1e-7);env.setParam('SoftMemLimit',available['soft_mem_limit_gb']);env.start()
        with gp.loadModel(env=env,numvars=m,numconstrs=n,obj=np.ones(m),vtype=np.full(m,b'B'),rhs=np.ones(n),sense=np.full(n,b'='),constr_csc=(np.ones(total),row,pointer)) as model:
            meta=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs)
            if validate_only:return dict(status='VALIDATED',solver_metadata=meta)
            start=np.zeros(m)
            nodes=np.arange(0,n,width)
            start[first[nodes]+counts[nodes]-1]=1
            model.setAttr('Start',model.getVars(),start)
            del start,row,pointer
            model.Params.TimeLimit=max(0.,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount:raise RuntimeError(f'Gurobi returned {model.Status} without an incumbent')
            values=np.asarray(model.getAttr('X'))
            result=dict(status='feasible_not_proven_optimal',variables={'lambda':values.tolist()},objective_value=model.ObjVal,runtime_seconds=model.Runtime,solver_metadata=dict(meta,gurobi_status=model.Status,host_memory=available,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=limit,remaining_gurobi_limit=model.Params.TimeLimit,elapsed_seconds=time.monotonic()-started))
            result['validation']=check_path(data,result)
            check=result['validation']
            if check['passed'] and abs(model.ObjVal-check['cardinality_lower_bound'])<1e-7:
                result.update(status='optimal',optimality_certificate='A club covers at most s+1 vertices. Every exact partition requires at least ceil(|V|/(s+1)) selected clubs, attained by the returned solution.')
            return result
