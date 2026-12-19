"""Exact CFR master for the documented IID family; preserve the printed nested recursion."""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from math import lcm
from pathlib import Path
from time import perf_counter
import json


def remaining_budget(fallback=3600):
    import os, time
    deadline=os.environ.get('BENCHMARK_SOLVE_DEADLINE')
    if deadline is None:return fallback
    remaining=min(float(fallback),float(deadline)-time.time())
    if remaining<=0:raise TimeoutError('Instance solve budget exhausted')
    return remaining


def admissible_lengths(data):
    n = data["customer_count"]
    unit, capacity = data["normalization_unit"], data["vehicle_capacity"]
    if type(unit) is not int or unit<=0 or type(capacity) is not int or capacity<=0 or capacity%unit:
        raise ValueError("Expected integral normalizing unit and integral scaled capacity")
    demands = data["iid_demand"]
    if data["demand_distribution_scope"]!="independent_identical" or len(demands)!=2:
        raise ValueError("Expected two-point IID demand")
    if any(type(d) is not int or d<capacity or d%unit for d,p in demands) or len({d for d,p in demands})!=2:
        raise ValueError("Demand must be distinct, integral and at least the capacity")
    law = [(d//unit,Fraction(p)) for d,p in demands]
    if min(p for d,p in law)<=0 or sum(p for d,p in law)!=1:
        raise ValueError("Invalid probability masses")
    h, target = capacity//unit, Fraction(data["minimum_collective_fill"])
    if not 0<target<=1:
        raise ValueError("Invalid fill-rate target")
    g = sum(p/d for d,p in law)
    required_scale = 1
    admitted, fills = [], []
    for length in range(1,(min(n,3) if n > 15 else n)+1):
        fill=h*g
        fills.append(str(fill))
        if fill<target:
            break
        if unit%required_scale:
            raise ValueError("Continuous optimum may require nonintegral deliveries along some history")
        admitted.append(length)
        left = [1/(1+d*g) for d,p in law]
        required_scale *= lcm(*(v.denominator for v in left))
        g = sum(p*g*v for (_,p),v in zip(law,left))
    return admitted,fills


def solve_pair_master(data, lengths, fills):
    """Optimize every eligible directed route in the original cover model."""
    import gurobipy as gp
    from gurobipy import GRB

    n, costs = data["customer_count"], data["directed_cost"]
    customers = range(1, n + 1)
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag", 0)
        env.start()
        with gp.Model("collective_fill_route_cover", env=env) as model:
            model.Params.MIPGap = 0
            model.Params.Threads = 1
            routes, coverage = {}, {i: [] for i in customers}
            for length in lengths:
                for route in permutations(customers, length):
                    legs = (0, *route, 0)
                    price = sum(costs[i][j] for i, j in zip(legs, legs[1:]))
                    variable = model.addVar(vtype=GRB.BINARY, obj=price)
                    routes[route] = variable
                    for i in route:
                        coverage[i].append(variable)
            for i in customers:
                model.addConstr(gp.quicksum(coverage[i]) == 1)
            model.Params.TimeLimit=remaining_budget();model.optimize()
            if model.Status != GRB.OPTIMAL:
                raise ValueError("Full route cover was not solved to optimality")
            selected = [route for route, variable in routes.items() if variable.X > 0.5]
            total = sum(costs[i][j] for route in selected
                        for i,j in zip((0,*route), (*route,0)))
            if sorted(i for route in selected for i in route) != list(customers):
                raise ArithmeticError("Native solver returned an invalid cover")
            if abs(model.ObjVal-total) > 1e-5 or abs(model.ObjBound-total) > 1e-5:
                raise ArithmeticError("Native cover objective or bound disagrees")
            return {"instance_id": data["instance_id"], "status": "OPTIMAL",
                    "objective": total, "selected_routes": selected, "lower_bound": total,
                    "admitted_lengths": lengths, "root_collective_fills_until_first_excluded": fills,
                    "ordered_admitted_columns": model.NumVars, "coverage_rows": model.NumConstrs,
                    "source_scope": "all fill-qualified ordered routes of length at most two"}


def solve_ring_cover(data,lengths,fills):
    import gurobipy as gp
    import numpy as np
    from gurobipy import GRB
    n=data['customer_count'];p=data['directed_cost']
    if lengths!=[1,2] or type(n) is not int or n<4 or p['encoding']!='directed_ring_with_depot_detours':
        raise ValueError('Expected the source one- and two-stop family on a cycle')
    for name in ('outbound','inbound','clockwise','counterclockwise'):
        if len(p[name])!=n or any(type(x) is not int or x<0 for x in p[name]):
            raise ValueError('Invalid tariff array')
    if type(p['other_arc_detour_penalty']) is not int or p['other_arc_detour_penalty']<=0:
        raise ValueError('Non-neighbour detours must cost at least a separate visit')
    # A non-neighbour i->j costs inbound[i]+outbound[j]+penalty.
    # Its two-customer trip is strictly dominated by two singleton trips.
    sites=np.arange(n,dtype=np.int32);end=(sites+1)%n
    out,back=np.asarray(p['outbound']),np.asarray(p['inbound'])
    obj=np.r_[out+back,out+p['clockwise']+back[end],out[end]+p['counterclockwise']+back].astype(float)
    starts=np.r_[np.arange(n+1,dtype=np.int32),n+2*np.arange(1,2*n+1,dtype=np.int32)]
    indices=np.empty(5*n,dtype=np.int32);indices[:n]=sites
    for j in (n,3*n):
        pairs=indices[j:j+2*n].reshape(n,2)
        pairs[:,0]=np.minimum(sites,end);pairs[:,1]=np.maximum(sites,end)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=3*n,numconstrs=n,obj=obj,rhs=np.ones(n),
                          sense=np.full(n,b'=',dtype='S1'),vtype=np.full(3*n,b'B',dtype='S1'),
                          constr_csc=(np.ones(5*n),indices,starts)) as model:
            model.Params.MIPGap=0;model.Params.MIPGapAbs=0;model.Params.TimeLimit=remaining_budget();model.optimize()
            if model.Status!=GRB.OPTIMAL or not model.SolCount:raise ValueError('Unproved route cover')
            chosen=np.flatnonzero(np.asarray(model.getAttr('X'))>.5)
            routes=[]
            for c in chosen.tolist():
                i=c%n;j=(i+1)%n
                routes.append([i+1] if c<n else ([i+1,j+1] if c<2*n else [j+1,i+1]))
            value=int(obj[chosen].sum())
            if max(abs(model.ObjVal-value),abs(model.ObjBound-value))>1e-6:raise ArithmeticError('Native cost mismatch')
            return dict(instance_id=data['instance_id'],status='OPTIMAL',objective=value,lower_bound=value,
                        selected_routes=routes,admitted_lengths=lengths,root_collective_fills_until_first_excluded=fills,
                        ordered_admitted_columns=n*n,native_columns=model.NumVars,coverage_rows=model.NumConstrs,
                        native_nonzeros=model.NumNZs,native_objective=model.ObjVal,native_bound=model.ObjBound,
                        native_status=model.Status,native_runtime=model.Runtime,
                        source_scope='Printed CFR recursion and integer route cover. Non-neighbour pairs strictly dominated by the same two singleton routes.')


def solve(data):
    n, costs = data["customer_count"], data["directed_cost"]
    if isinstance(costs,dict):return solve_ring_cover(data,*admissible_lengths(data))
    if type(n) is not int or n<1 or len(costs)!=n+1 or any(
            len(row)!=n+1 or any(type(x) is not int or x<0 for x in row) for row in costs):
        raise ValueError("Unsupported directed cost matrix or instance size")
    lengths, fills = admissible_lengths(data)
    if n > 15:
        if not lengths or max(lengths) > 2:
            raise ValueError("Larger instances require a fill threshold excluding three-customer routes")
        return solve_pair_master(data, lengths, fills)
    cheapest = {}
    columns = 0
    for length in lengths:
        for route in permutations(range(1,n+1),length):
            sequence = (0,*route,0)
            cost = sum(costs[i][j] for i,j in zip(sequence,sequence[1:]))
            mask = sum(1<<(i-1) for i in route)
            if mask not in cheapest or cost<cheapest[mask][0]:
                cheapest[mask] = (cost,route)
            columns += 1
    if not cheapest:
        raise ValueError("No feasible nonempty columns")
    containing = defaultdict(list)
    for mask,(price,route) in cheapest.items():
        for i in route:
            containing[i-1].append((mask,price))
    values=[0]*(1<<n)
    predecessor=[0]*(1<<n)
    for mask in range(1,1<<n):
        low=(mask & -mask).bit_length()-1
        values[mask],predecessor[mask]=min((price+values[mask^block],block)
            for block,price in containing[low] if block&mask==block)
    mask=(1<<n)-1
    selected=[]
    while mask:
        block=predecessor[mask]
        selected.append(cheapest[block][1])
        mask ^= block
    return {"instance_id":data["instance_id"], "status":"EXACT_OPTIMAL_ON_DECLARED_IID_FAMILY",
            "objective":values[-1], "selected_routes":selected, "lower_bound":values[-1],
            "admitted_lengths":lengths, "root_collective_fills_until_first_excluded":fills,
            "ordered_admitted_columns":columns, "subset_potentials":values,
            "source_scope":"printed CFR recursion, full set partitioning, integer- and real-allocation readings agree on admitted routes"}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--instance",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    args=parser.parse_args()
    raw=args.instance.read_bytes()
    start=perf_counter()
    result=solve(json.loads(raw))
    result.update(computation_seconds=perf_counter()-start,input_sha256=sha256(raw).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open("x",encoding="utf8") as file:
        json.dump(result,file,indent=None if 'native_columns' in result else 2)
