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
    d = data["model_data"]
    buses, arcs = d["K"], d["A"]
    if len(buses) < 100:
        return load_module(solver).solve(data)
    # Same (2)-(8) binary arc model, assembled from the shared network once per bus.
    import numpy as np
    from scipy import sparse
    import gurobipy as gp
    from gurobipy import GRB
    jobs = [v for v in d["V"] if v not in (d["source"], d["sink"])]
    index = {a["id"]: j for j, a in enumerate(arcs)}
    if len(index) != len(arcs):
        raise ValueError("Duplicate arc IDs")
    def indices(names):
        return [index[name] for name in names]
    outgoing = {v: [] for v in d["V"]}
    incoming = {v: [] for v in d["V"]}
    for j, a in enumerate(arcs):
        outgoing[a["from"]].append(j)
        incoming[a["to"]].append(j)
    rows, cols, coeff = [], [], []
    senses, rhs = [], []
    def row(pos, neg, sense, b):
        no = len(rhs)
        for keys, sign in ((pos, 1.), (neg, -1.)):
            rows.extend([no]*len(keys))
            cols.extend(keys)
            coeff.extend([sign]*len(keys))
        senses.append(sense)
        rhs.append(b)
    row(outgoing[d["source"]], [], b'=', 1)
    row(incoming[d["sink"]], [], b'=', 1)
    for v in jobs: row(outgoing[v], incoming[v], b'=', 0)
    for depot in d["D"]: row(indices(d["A_plus"][depot]), indices(d["A_minus"][depot]), b'=', 0)
    nr = len(rhs)
    rows.extend([nr]*len(arcs))
    cols.extend(range(len(arcs)))
    coeff.extend(a["e"] for a in arcs)
    senses.append(b'<'); rhs.append(d["E_max"])
    local = sparse.coo_matrix((coeff,(rows,cols)),shape=(len(rhs),len(arcs))).tocsc()
    shared_r, shared_c = [], []
    for j, group in enumerate(d['C1'] + d['C2']):
        shared_r.extend([j]*len(group)); shared_c.extend(indices(group))
    shared = sparse.csc_matrix((np.ones(len(shared_r)),(shared_r,shared_c)),shape=(len(d['C1'])+len(d['C2']),len(arcs)))
    n = len(buses); nvars = n*len(arcs)
    matrix = sparse.vstack([sparse.kron(sparse.eye(n,format='csc'),local,format='csc'),
                            sparse.hstack([shared]*n,format='csc')],format='csc')
    matrix.eliminate_zeros();matrix.sort_indices()
    all_rhs = np.r_[np.tile(rhs,n),np.ones(shared.shape[0])]
    all_sense = np.concatenate([np.tile(np.array(senses,dtype='S1'),n),
                                np.full(len(d['C1']),b'<',dtype='S1'),np.full(len(d['C2']),b'>',dtype='S1')])
    cost = np.array([a['c'] for a in arcs],dtype=float)
    energy = np.array([a['e'] for a in arcs],dtype=float)
    ub = (energy<=d['E_max']).astype(float) if np.all(energy>=0) else np.ones(len(arcs))
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1); env.setParam('MIPGap',0);env.setParam('SoftMemLimit',_solver_memory_gb())
        env.setParam('TimeLimit',_case_seconds_left()); env.start()
        with gp.loadModel(env=env,numvars=nvars,numconstrs=len(all_rhs),modelsense=GRB.MAXIMIZE,
                          obj=-np.tile(cost,n),ub=np.tile(ub,n),vtype=np.full(nvars,b'B',dtype='S1'),
                          rhs=all_rhs,sense=all_sense,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            start=np.zeros((n,len(arcs)),dtype=float)
            for i in range(n):
                start[i,index[f'in{i}']]=start[i,index[f'out{i}']]=1
            # Verify the generated bus routes against all original equations before offering a start.
            def residual(vector):
                lhs=matrix @ vector
                delta=lhs-all_rhs
                signed=np.where(all_sense==b'<',delta,np.where(all_sense==b'>',-delta,abs(delta)))
                return max(0.,float(np.max(signed)))
            if residual(start.ravel())>1e-8: raise ValueError("Constructed route start fails original rows")
            x=gp.MVar.fromlist(model.getVars())
            x.Start=start.ravel()
            model.optimize()
            if not model.SolCount: raise RuntimeError("No feasible integer bus solution: "+str(model.Status))
            values=x.X.reshape((n,len(arcs))); violation=residual(values.ravel())
            intvio=float(np.max(abs(np.rint(values)-values)))
            boundvio=float(max(0,-values.min(),values.max()-1))
            objective=-float(values.sum(axis=0) @ cost)
            if max(violation,intvio,boundvio,abs(objective-model.ObjVal))>1e-5: raise ValueError("Returned solution fails row, integer, domain or objective check")
            names={f"x[{k},{a['id']}]":int(round(v)) for k,point in zip(buses,values) for a,v in zip(arcs,point)}
            return dict(status="optimal" if model.Status==GRB.OPTIMAL else "feasible_not_proven_optimal",
                        variables=names,objective_value=model.ObjVal,best_bound=model.ObjBound,mip_gap=model.MIPGap,
                        runtime_seconds=model.Runtime,validation=dict(passed=True,linear_rows_checked=model.NumConstrs,
                        variables_checked=model.NumVars,max_violation=max(violation,intvio,boundvio),objective_recomputed=objective),
                        solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                        raw_status=model.Status,nonzeros=model.NumNZs))
