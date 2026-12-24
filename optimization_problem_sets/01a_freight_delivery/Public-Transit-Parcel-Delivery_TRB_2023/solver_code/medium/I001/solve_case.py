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
    if len(data["commodities"]) < 5000:
        return load_module(solver).solve(data)
    import gurobipy as gp
    from gurobipy import GRB
    import numpy as np
    from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack, eye
    stations, lines, fleets, orders = (data[key] for key in ("stations","lines","fleets","commodities"))
    stations_by = {s["id"]:i for i,s in enumerate(stations)}
    lines_by = {line["id"]:i for i,line in enumerate(lines)}
    fleets_by = {fleet["id"]:i for i,fleet in enumerate(fleets)}
    S,L,F,n = map(len,(stations,lines,fleets,orders))
    n_open=S+L+F
    # Group arcs by the input's allowed origin/destination pair. Preserve freight's
    # original (commodity,line,loading station,unloading station) coordinates.
    paths = {}
    for l,line in enumerate(lines):
        identity=line['id']
        for a in line['in_stations']:
            for b in line['out_stations']:
                paths.setdefault((a,b),[]).append((l,stations_by[a],stations_by[b],identity,a,b))
    mapping=data["commodity_station_mapping"]
    def route(k):
        pair=mapping[k]
        if len(pair['in_stations'])!=1 or len(pair['out_stations'])!=1:
            raise ValueError("Expected one loading and unloading option in generated large input")
        choices=paths[pair['in_stations'][0],pair['out_stations'][0]]
        if len(choices)!=1: raise ValueError("Expected one admissible transit path per generated order")
        return choices[0]
    route_info=[route(o['id']) for o in orders]
    dem=np.fromiter((o['demand'] for o in orders),dtype=float,count=n)
    base=[]; bounds=[]
    def add(entries,rhs):
        vec=np.zeros(n_open)
        for index,value in entries:vec[index]+=value
        base.append(vec);bounds.append(rhs)
    add(enumerate([s['cost'] for s in stations+lines+fleets]),data['budget'])
    for first,count,key in [(0,S,'max_stations'),(S,L,'max_lines'),(S+L,F,'max_fleets')]:
        add([(j,1) for j in range(first,first+count)],data[key])
    for l,line in enumerate(lines):
        add([(S+l,1),(S+L+fleets_by[line['required_fleet']],-1)],0)
        for key in ['in_stations','out_stations']:
            add([(S+l,1)]+[(stations_by[s],-1) for s in line[key]],0)
    for s,station in enumerate(stations):add([(s,1)]+[(S+l,-1) for l,line in enumerate(lines) if station['id'] in line['stations']],0)
    for f,fleet in enumerate(fleets):add([(S+L+f,1)]+[(S+l,-1) for l,line in enumerate(lines) if fleet['id']==line['required_fleet']],0)
    core=csc_matrix(np.stack(base))
    head=hstack([core,csc_matrix((len(base),n))],format="csc")
    demand=hstack([csc_matrix((n,n_open)),eye(n,format="csc")],format="csc")
    limit=np.zeros((L+S,n_open))
    for l,line in enumerate(lines):limit[l,S+l]=-line["capacity"]
    for s,station in enumerate(stations):limit[L+s,s]=-station["capacity"]
    columns=np.tile(np.arange(n,dtype=np.int32),3)
    rows=np.concatenate([np.fromiter((q[j]+offset for q in route_info),dtype=np.int32,count=n) for j,offset in ((0,0),(1,L),(2,L))])
    used=coo_matrix((np.ones(n*3),(rows,columns)),shape=(L+S,n)).tocsc()
    capacity=hstack([csc_matrix(limit),used],format="csc")
    A=vstack([head,demand,capacity],format="csc")
    rhs=np.r_[bounds,dem,np.zeros(L+S)]
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("MIPGap",0);env.setParam("TimeLimit",_case_seconds_left())
        env.setParam("SoftMemLimit",_solver_memory_gb());env.start()
        with gp.loadModel(env=env,numvars=n+n_open,numconstrs=len(rhs),modelsense=GRB.MAXIMIZE,
                obj=np.r_[np.zeros(n_open),np.ones(n)],ub=np.r_[np.ones(n_open),dem],
                vtype=np.r_[np.full(n_open,b'B',dtype='S1'),np.full(n,b'I',dtype='S1')],
                rhs=rhs,sense=np.full(len(rhs),b'<',dtype='S1'),constr_csc=(A.data,A.indices,A.indptr)) as model:
            var=gp.MVar.fromlist(model.getVars())
            start=np.r_[np.ones(n_open),dem-1]; assert np.max(A@start-rhs)<=1e-6
            var.Start=start;model.optimize()
            if not model.SolCount:raise RuntimeError("No feasible freight allocation; Gurobi "+str(model.Status))
            values=var.X; maxvio=max(0.,float(np.max(A@values-rhs)),float(np.max(-values)),float(np.max(values[:n_open]-1)),float(np.max(abs(values-np.rint(values)))))
            if maxvio>1e-6 or abs(sum(values[n_open:])-model.ObjVal)>1e-5:raise RuntimeError("Freight row or objective mismatch")
            result={}
            for key,items,offset in [('x',stations,0),('y',lines,S),('z',fleets,S+L)]:
                for i,item in enumerate(items):result[f"{key}[{item['id']}]"]=int(round(values[offset+i]))
            for order,info,x in zip(orders,route_info,values[n_open:]):
                result[f"w[{order['id']},{info[3]},{info[4]},{info[5]}]"]=int(round(x))
            return dict(status='optimal' if model.Status==GRB.OPTIMAL else 'feasible_not_proven_optimal',variables=result,objective_value=model.ObjVal,best_bound=model.ObjBound,
                mip_gap=model.MIPGap,runtime_seconds=model.Runtime,validation=dict(passed=True,rows_checked=model.NumConstrs,variables_checked=model.NumVars,max_violation=maxvio),
                solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),raw_status=model.Status))
