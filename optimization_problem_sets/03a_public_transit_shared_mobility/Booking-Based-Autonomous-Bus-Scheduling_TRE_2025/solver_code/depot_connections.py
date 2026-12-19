"""Exact successor matching for one fixed fleet timetable, restricted to physically legal arcs."""
import heapq
import time
import numpy as np


def legal_ranges(data,trips):
    start=np.asarray([t['departure'] for t in trips],float)
    arrive=np.asarray([t['stops'][-1]['arrival'] for t in trips],float)
    end=np.asarray([t['stops'][-1]['departure'] for t in trips],float)
    op=data['operational_parameters'];n=len(trips)
    if np.any(start[1:]<=start[:-1]):raise ValueError('The fixed timetable must have strictly increasing departures')
    lo=np.maximum(np.arange(1,n+1),np.searchsorted(start,np.maximum(end,arrive+op['minimum_layover_time_min'])-1e-6,'left'))
    hi=np.maximum(lo,np.searchsorted(start,arrive+op['maximum_layover_time_min']+1e-6,'right'))
    return lo,hi


def improve(data,schedule,deadline):
    import scipy.sparse as sp
    import gurobipy as gp
    from gurobipy import GRB
    trips=schedule['trips'];n=len(trips);lo,hi=legal_ranges(data,trips)
    counts=hi-lo;off=np.r_[0,np.cumsum(counts)];k=int(off[-1])
    a=np.repeat(np.arange(n,dtype=np.int32),counts)
    b=(np.arange(k,dtype=np.int32)-np.repeat(off[:-1]-lo,counts)).astype(np.int32)
    matrix=sp.csc_matrix((np.ones(2*k),np.stack((a,b+n),axis=1).ravel(),2*np.arange(k+1,dtype=np.int32)),shape=(2*n,k))
    # Maximum-cardinality matching between intervals and departure points.
    # Giving the current point to the eligible predecessor with the earliest
    # expiry never sacrifices a future match (exchange with any later expiry).
    pending=[];by_time=sorted(range(n),key=lo.__getitem__);cursor=0;w=np.zeros(k);target=0
    for j in range(n):
        while cursor<n and lo[by_time[cursor]]<=j:
            i=by_time[cursor];cursor+=1
            if hi[i]>j:heapq.heappush(pending,(hi[i],i))
        while pending and pending[0][0]<=j:heapq.heappop(pending)
        if pending:
            _,i=heapq.heappop(pending);w[off[i]+j-lo[i]]=1;target+=1
    fleet=data['optimization_model_parameters']['vehicle_parameters']['initial_fleet_size']
    if n-target>fleet:raise ValueError('The common fleet cannot cover this timetable')
    # The fleet row is part of the original successor model.
    matrix=sp.vstack([matrix,sp.csr_matrix(np.ones((1,k)))],format='csc')
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=k,numconstrs=2*n+1,modelsense=GRB.MAXIMIZE,obj=np.ones(k),
                          vtype=np.full(k,b'B'),rhs=np.r_[np.ones(2*n),n-fleet],
                          sense=np.r_[np.full(2*n,b'<'),np.array([b'>'])],constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            x=gp.MVar.fromlist(model.getVars());x.Start=w
            model.Params.BestObjStop=target-1e-7;model.Params.TimeLimit=max(.01,deadline-time.monotonic())
            model.optimize()
            if not model.SolCount or abs(model.ObjVal-target)>1e-6:raise ValueError('Native matching missed its interval certificate')
            picked=np.flatnonzero(x.X>.5);incoming={int(b[j]):int(a[j]) for j in picked}
            info=dict(variables=model.NumVars,constraints=model.NumConstrs,native_status=int(model.Status),
                      objective=float(model.ObjVal),best_bound=target,native_seconds=float(model.Runtime),admissible_links=k,
                      model_scope='The Gurobi successor matching is exact conditional on this timetable. Nonexistent layovers are omitted by time-window search.')
    cars=0
    for j,t in enumerate(trips):
        i=incoming.get(j)
        if i is None:cars+=1;t.update(predecessor=None,vehicle=cars)
        else:t.update(predecessor=i+1,vehicle=trips[i]['vehicle'])
    old=schedule['connections'];schedule['connections']=target
    weight=data['optimization_model_parameters']['objective_weights']['w3']
    schedule['objective_value']-=weight*(target-old)/data['completed_operating_data']['objective_normalization'][2]
    info.update(used_fleet=cars,available_fleet=fleet)
    return info
