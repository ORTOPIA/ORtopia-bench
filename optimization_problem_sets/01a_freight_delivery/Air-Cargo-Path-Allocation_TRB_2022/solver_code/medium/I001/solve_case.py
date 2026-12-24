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
    def callback(native, where):
        if where!=GRB.Callback.MIPSOL:return
        objective=native.cbGet(GRB.Callback.MIPSOL_OBJ)
        if objective*sense>=best[0]:return
        values=native.cbGetSolution(indexes)
        with temp.open('wb') as stream:
            np.savez(stream,objective=objective,bound_at_checkpoint=native.cbGet(GRB.Callback.MIPSOL_OBJBND),native_seconds=native.cbGet(GRB.Callback.RUNTIME),values=values)
        temp.replace(target)
        best[0]=objective*sense
    model.optimize(callback)

def solve_generated(data,solver):
    from native_batch import load_module
    d=data['test_cases'][0]['model_data']
    if len(d['B'])<5000:return load_module(solver).solve(data)
    import gurobipy as gp
    import numpy as np
    from gurobipy import GRB
    orders,legs=d['B'],d['L'];n=len(orders);nl=len(legs)
    li={l:i for i,l in enumerate(legs)}
    # Exactly the original retained z[b,p] coordinates and unserved v[b].
    k=3*n;rows=np.empty(5*n,dtype=np.int32);offset=np.empty(k+1,dtype=np.int32)
    obj=np.empty(k);rhs=np.r_[[d['D_b'][b] for b in orders],[d['Cap_i'][l] for l in legs]]
    start=np.zeros(k)
    for i,b in enumerate(orders):
        pos=5*i;dest=3*i;moves=d['c_bp'][b]
        if len(moves)!=2:raise ValueError("Expected two admissible routes per generated large consignment")
        for j,(p,c) in enumerate(moves.items()):
            if c>d['q_b'][b]+d['c_b'][b] or len(d['path_legs'][p])!=1:raise ValueError("Unexpected route incidence or dominated cost")
            rows[pos+2*j:pos+2*j+2]=[i,n+li[d['path_legs'][p][0]]]
            obj[dest+j]=d['q_b'][b]-c
        rows[pos+4]=i;offset[dest:dest+3]=[pos,pos+2,pos+4];obj[dest+2]=-d['c_b'][b]
        start[dest]=d['D_b'][b]
    offset[-1]=len(rows)
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('TimeLimit',_case_seconds_left());env.setParam('MIPGap',0);env.setParam('SoftMemLimit',_solver_memory_gb());env.start()
        with gp.loadModel(env=env,numvars=k,numconstrs=len(rhs),modelsense=GRB.MAXIMIZE,obj=obj,
                vtype=np.full(k,b'I',dtype='S1'),rhs=rhs,sense=np.r_[np.full(n,b'=',dtype='S1'),np.full(nl,b'<',dtype='S1')],
                constr_csc=(np.ones(len(rows)),rows,offset)) as model:
            variables=gp.MVar.fromlist(model.getVars()); variables.Start=start;model.Params.TimeLimit=max(.001,_case_seconds_left()-24);_save_native_incumbents(model,variables)
            if not model.SolCount:raise RuntimeError("No integer cargo allocation; status "+str(model.Status))
            point=variables.X.reshape(n,3);unserved={};alloc={};loads=np.zeros(nl);maxvio=0.
            for i,b in enumerate(orders):
                left,right,uns=point[i];a,p=d['c_bp'][b]
                if left:alloc[f'{b},{a}']=float(left)
                if right:alloc[f'{b},{p}']=float(right)
                unserved[b]=float(uns)
                loads[li[d['path_legs'][a][0]]]+=left;loads[li[d['path_legs'][p][0]]]+=right
                maxvio=max(maxvio,abs(left+right+uns-d['D_b'][b]))
            maxvio=max(maxvio,float(np.max(loads-rhs[n:])),float(np.max(-point)),float(np.max(abs(point-np.rint(point)))))
            objective=float(point.ravel()@obj)
            if maxvio>1e-6 or abs(objective-model.ObjVal)>1e-4:raise ValueError("Cargo allocation fails original balance, capacity or objective")
            result=dict(case_id='cargo',status={GRB.OPTIMAL:'optimal',GRB.TIME_LIMIT:'time_limit',GRB.MEM_LIMIT:'memory_limit'}.get(model.Status,'feasible_status_'+str(model.Status)),objective=model.ObjVal,
                        bound=model.ObjBound if np.isfinite(model.ObjBound) else None,gap=model.MIPGap if np.isfinite(model.MIPGap) else None,
                        allocation=alloc,unserved_by_order=unserved,served_pallets=float(point[:,:2].sum()),unserved_pallets=float(point[:,2].sum()),
                        validation=dict(passed=True,complete_for_selected_equations=True,variables_checked=k,rows_checked=len(rhs),max_violation=maxvio,objective_recomputed=objective))
            return dict(status='case_results' if model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal',cases=[result],
                        objective_value=model.ObjVal,validation=dict(passed=True,complete_for_selected_tex=True,case_count=1),
                        runtime_seconds=model.Runtime,solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status,soft_memory_gb=model.Params.SoftMemLimit,remaining_native_seconds=model.Params.TimeLimit))
