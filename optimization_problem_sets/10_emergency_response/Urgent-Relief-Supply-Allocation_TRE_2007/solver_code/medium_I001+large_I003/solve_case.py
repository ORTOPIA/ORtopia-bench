from __future__ import annotations
import os as _budget_os

import time as _budget_time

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

def solve_generated(data, solver):
    from native_batch import load_module
    if sum(map(len, data["groups"].values())) < 5000:
        return load_module(solver).solve(data)
    import numpy as np
    import gurobipy as gp
    from gurobipy import GRB
    hubs, items, groups = data['M'],data['L'],data['groups']
    areas = [area for group in groups.values() for area in group]
    H,N,I=len(hubs),len(areas),len(items)
    if len(set(areas))!=N:raise ValueError("Area groups must be disjoint")
    dem=np.array([[data['D'][a][j] for j in items] for a in areas],dtype=float)
    inventory=np.array([[data['Q'][h][j] for j in items] for h in hubs])
    volumes=np.array([data['UNV'][j] for j in items])
    capacity=np.array([sum(data['UNL'][v]*data['NV'][h][v] for v in data['V']) for h in hubs])
    total_urgency=sum(data['Omega'].values())
    costs=np.empty((H,N,I));obj=np.empty_like(costs);constant=0.
    for h,hub in enumerate(hubs):
        for j,item in enumerate(items):
            costs[h,:,j]=np.fromiter((data['CS'][hub][item]*data['u'][a]+data['CT'][hub][a][item] for a in areas),dtype=float,count=N)
    at=0
    for g,group in groups.items():
        stop=at+len(group);want=dem[at:stop].sum()
        if want:
            limits=data['normalization'][g];lo1,hi1,lo2,hi2=[limits[k] for k in ('F1_min','F1_max','F2_min','F2_max')]
            w=data['Omega'][g]/total_urgency;wr=data['omega_r']/(hi1-lo1);wc=data['omega_c']/(hi2-lo2)
            obj[:,at:stop,:]=w*(wr/want-wc*costs[:,at:stop,:]);constant+=w*(-wr*lo1+wc*lo2)
        else:obj[:,at:stop,:]=0.
        at=stop
    # Each column has precisely demand, hub-item inventory and vehicle-volume coefficients.
    n=H*N*I;rows=np.empty((n,3),dtype=np.int32)
    rows[:,0]=np.tile(np.arange(N*I,dtype=np.int32),H)
    rows[:,1]=N*I+np.repeat(np.arange(H,dtype=np.int32)*I,N*I)+np.tile(np.arange(I,dtype=np.int32),H*N)
    rows[:,2]=N*I+H*I+np.repeat(np.arange(H,dtype=np.int32),N*I)
    vals=np.ones((n,3),dtype=float);vals[:,2]=np.tile(volumes,H*N)
    rhs=np.r_[dem.ravel(),inventory.ravel(),capacity]
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('TimeLimit',_case_seconds_left())
        env.setParam('SoftMemLimit',_solver_memory_gb());env.setParam('Method',1);env.start()
        # Positive uniform scaling keeps the small normalized objective differences
        # numerically meaningful under simplex feasibility and optimality tolerances.
        factor=max(1.,1/max(np.max(abs(obj)),1e-12))
        with gp.loadModel(env=env,numvars=n,numconstrs=len(rhs),modelsense=GRB.MAXIMIZE,
                obj=obj.ravel()*factor,rhs=rhs,sense=np.full(len(rhs),b'<',dtype='S1'),
                constr_csc=(vals.ravel(),rows.ravel(),np.arange(0,n*3+1,3,dtype=np.int32))) as model:
            model.optimize()
            if not model.SolCount:raise RuntimeError("No verified allocation; Gurobi status "+str(model.Status))
            point=np.asarray(model.getAttr('X')).reshape((H,N,I))
            shipped=point.sum(axis=1)
            violation=max(0.,float(np.max(-point)),float(np.max(point.sum(axis=0)-dem)),float(np.max(shipped-inventory)),float(np.max(shipped@volumes-capacity)))
            objective=float(np.vdot(obj,point)+constant)
            if violation>1e-5 or abs(objective-(model.ObjVal/factor+constant))>1e-6:raise ValueError("Relief LP fails resource or objective checks")
            names={f'X[{h},{a},{j}]':float(point[hi,ai,ji]) for hi,h in enumerate(hubs) for ai,a in enumerate(areas) for ji,j in enumerate(items)}
            return dict(status='optimal' if model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal',objective_value=objective,variables=names,
                        runtime_seconds=model.Runtime,validation=dict(passed=True,variables_checked=n,linear_rows_checked=len(rhs),max_violation=violation,objective_recomputed=objective),
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status),
                        best_bound=model.ObjBound/factor+constant)
