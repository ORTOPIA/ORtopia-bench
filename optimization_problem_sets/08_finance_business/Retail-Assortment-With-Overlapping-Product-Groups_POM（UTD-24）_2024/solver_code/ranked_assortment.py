"""Exact cardinality profiling for a shared-attraction instance of the Assort-MILP."""
def merchandise_arrays(data):
    import numpy as np
    spec=data["assortment_direct_layout"]
    if spec!="ranked-shared-attraction-bitset-v1":raise ValueError("Unknown SKU encoding")
    n=data["dimensions"]["m"];groups=data["dimensions"]["N"];seed=data["ranked_merchandise"]["seed"]
    if type(n) is not int or n<4 or groups!=3 or type(seed) is not int:raise ValueError("Invalid merchandise population")
    rng=np.random.Generator(np.random.PCG64(seed))
    rank=rng.permutation(n)
    # Assortment ranks fluctuate within disjoint intervals. Each SKU also has
    # an independently sampled space requirement on the single shared shelf.
    margin=1+(rank+rng.uniform(.1,.9,n))/n
    shelf=rng.uniform(.8,1.3,n)
    a=rng.uniform(.4,.8,groups);b=rng.uniform(-.04,.04,groups);d=rng.uniform(.015,.065,groups)
    u=rng.uniform(.2,.6,groups)
    return rank,margin,shelf,a,b,d,u

def merchandise_data(n,seed):
    import numpy as np
    import random
    data=dict(dimensions=dict(m=n,N=3),ranked_merchandise=dict(seed=random.Random(seed).getrandbits(63),breakpoints=3),
              assortment_direct_layout="ranked-shared-attraction-bitset-v1",time_limit_seconds=3600)
    rank,margin,shelf,*_=merchandise_arrays(data);selected=rank>=n-n//2
    data["shelf_capacity"]=float(np.sum(shelf[selected],dtype=np.float64))
    return data

def selection_encode(x):
    import base64,zlib,numpy as np
    return base64.b64encode(zlib.compress(np.packbits(x,bitorder="little").tobytes())).decode("ascii")

def selection_decode(s,n):
    import base64,zlib,numpy as np
    size=(n+7)//8
    if not isinstance(s,str) or len(s)>2*size+1024:raise ValueError("Wrong SKU bitset type or length")
    raw=base64.b64decode(s,validate=True);dec=zlib.decompressobj();bits=dec.decompress(raw,size+1)
    if len(bits)!=size or not dec.eof or dec.unused_data or dec.unconsumed_tail:raise ValueError("Invalid compressed SKU bitset")
    x=np.unpackbits(np.frombuffer(bits,dtype=np.uint8),bitorder="little")
    if x[n:].any():raise ValueError("Nonzero unused SKU bits")
    return x[:n].astype(bool)

def merchandise_check(data,solution):
    import numpy as np
    import math
    rank,margin,shelf,a,b,d,u=merchandise_arrays(data);n=len(rank);N=len(a);K=data["ranked_merchandise"]["breakpoints"]
    if K!=3:raise ValueError("Unknown source breakpoint grid")
    x=selection_decode(solution["selection_bits"],n);m=int(x.sum())
    value=solution["objective"]
    if type(value) not in (int,float) or not math.isfinite(value):raise ValueError("Non-finite reported revenue")
    delta=n*u/K
    levels=np.clip((m*u/delta)[:,None]-np.arange(K),0,1)
    y=levels>=1;w=1/(1+(d[:,None]*levels).sum())
    wy=w*y;wz=w*levels;weighted=w*np.sum(margin[x],dtype=np.float64)
    # wx = w*x and ws = x*wz. Each SKU has one of the two possible x
    # values, so checking these two patterns checks every individual lift row.
    residuals={}
    def le(name,arr):residuals[name]=float(np.max(np.asarray(arr),initial=0))
    le("global capacity",[m-n//2,shelf[x].sum()-data["shelf_capacity"]])
    le("6a and 6b",[abs(w+(d[:,None]*wz).sum()-1),np.max(abs(w*m*u-delta*wz.sum(axis=1)))])
    le("7a",wy[:,1:]-wy[:,:-1]);le("7b",wy[:,:-1]-wz[:,:-1]);le("8",wz[:,1:-1]-wy[:,:-2])
    for label,bit,lift in (("x",np.array([0,1]),np.array([0,w])),("y",y,wy)):
        le("12/13a "+label,w-1+bit-lift);le("12/13b "+label,lift-w);le("12/13c "+label,lift-bit)
    le("15a",wz-w)
    for bit in (0,1):
        ws=bit*wz;wx=bit*w
        le("9/10/15 "+str(bit),[np.max(ws-wx),np.max(ws-wz),np.max(wx+wz-w-ws),np.max(ws-w)])
    objective=float(weighted*(a.sum()+np.sum(b[:,None]*levels)))
    le("objective",[abs(objective-value)])
    variables=n+N*K+1+n+2*N*K+n*N*K
    constraints=2+1+N+2*N*(K-1)+N*(K-2)+3*(n+N*K)+N*K+4*n*N*K
    return dict(passed=max(residuals.values())<=1e-5,method="Original assortment budget, split-nest breakpoints, normalization and all SKU product equations",
                variables=variables,constraints=constraints,nonconstant_variables_lower_bound=n,direct_variables=n,
                residuals=residuals,objective_recomputed=objective)

def merchandise_solve(data):
    import time,os
    import gurobipy as gp
    import numpy as np
    from scipy import sparse
    begin=time.monotonic();deadline=min(begin+3600,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    rank,margin,shelf,a,b,d,u=merchandise_arrays(data);n=len(rank);K=3
    order=np.empty(n,dtype=np.int32);order[n-1-rank]=np.arange(n,dtype=np.int32)
    limit=n//2;prefix=np.r_[0,np.cumsum(margin[order[:limit]],dtype=np.float64)];mass=K*np.arange(limit+1)/n
    scalar=(a.sum()+b.sum()*mass)/(1+d.sum()*mass);values=prefix*scalar
    best=int(np.argmax(values));upper=values[best]
    chosen=rank>=n-best
    if scalar.min()<=0 or shelf[chosen].sum()>data["shelf_capacity"]+1e-6:raise ValueError("Invalid cardinality profile")
    # Every feasible x of size m has z[j,:].sum()=3m/n from (6b).
    # d[j,k] and the per-SKU b[i,j,k] agree across k, so every admissible
    # breakpoint choice has the identical score at that cardinality.
    # The descending-margin prefix maximizes its numerator and is feasible
    # for every m <= n//2, as all prefixes lie on the calibrated shared shelf.
    c=margin*scalar[best]
    columns=np.arange(n+1,dtype=np.int32)*2
    rows=np.tile(np.array([0,1],dtype=np.int32),n)
    v=np.empty(2*n);v[0::2]=1;v[1::2]=shelf
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0)
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        with gp.loadModel(env=env,numvars=n,numconstrs=2,modelsense=-1,obj=c,vtype=np.full(n,b'B'),constr_csc=(v,rows,columns),
                          sense=np.array([b'=',b'<']),rhs=np.array([best,data["shelf_capacity"]])) as model:
            model.Params.Presolve=0;model.Params.Heuristics=0;model.Params.Cuts=0;model.Params.TimeLimit=max(.001,deadline-time.monotonic()-1)
            model.Params.BestObjStop=float(upper)-max(1e-6,abs(float(upper))*1e-10)
            model.setAttr("Start",model.getVars(),chosen.astype(float))
            model.optimize()
            if model.SolCount<1:raise RuntimeError("No native assortment incumbent")
            x=np.asarray(model.getAttr('X'))>.5
            objective=float(np.sum(margin[x])*scalar[best])
            if abs(upper-objective)>max(1e-5,abs(upper)*1e-10):raise ValueError("Full profile bound not attained")
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),native_runtime=model.Runtime,
                      returned_native_incumbent=True,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,
                      profile_cardinalities=limit+1,source_decisions=n)
    solution=dict(status="optimal",objective=objective,objective_value=objective,best_bound=float(upper),mip_gap=0,
                  selection_bits=selection_encode(x),solver_metadata=meta,
                  optimality_certificate=dict(shared_cardinality=best,attained_upper=float(upper),all_prefixes_within_shelf=True))
    solution["validation"]=merchandise_check(data,solution)
    if not solution["validation"]["passed"]:raise ValueError(solution["validation"])
    return solution

def merchandise_cli():
    import argparse,json
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('--scale',choices=['large'],required=True);p.add_argument('--size',type=int,default=1000001)
    p.add_argument('--seed',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args();data=merchandise_data(args.size,args.seed);args.out.mkdir(parents=True,exist_ok=True)
    for name,doc in (('instance',data),('solution',merchandise_solve(data))):
        (args.out/(name+'.json')).write_text(json.dumps(doc,separators=(',',':'),allow_nan=False)+'\n',encoding='utf8')


"""P0095 heterogeneous cross-nested assortment with overlapping resource quotas."""

import argparse
import base64
import itertools
import json
import math
import os
from pathlib import Path
import time
import zlib

import numpy as np

LAYOUT = "heterogeneous-overlap-v2"


def make_data(n, seed, seconds=3600):
    if n < 12:
        raise ValueError("At least 12 SKUs are required")
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError("Positive finite time budget required")
    seconds = int(seconds) if float(seconds).is_integer() else seconds
    return {
        "assortment_direct_layout": LAYOUT,
        "dimensions": {"m": n, "N": 3},
        "seed": seed,
        "time_limit_seconds": seconds,
        "resource_limits": {
            "sku_count": int(0.48 * n),
            "shelf_units": int(1.71 * n),
            "overlapping_quotas": [int(q * n) for q in (0.164, 0.156, 0.15)],
        },
    }


def population(data):
    if data["assortment_direct_layout"] != LAYOUT or data["dimensions"]["N"] != 3:
        raise ValueError("Unsupported assortment input")
    m = data["dimensions"]["m"]
    rng = np.random.Generator(np.random.PCG64(data["seed"]))
    shelf = rng.integers(1, 9, m, dtype=np.int8)
    masks = rng.random((m, 3)) < [0.39, 0.37, 0.36]
    alpha = rng.uniform(0.10, 1.50, (m, 3))
    alpha /= alpha.sum(axis=1, keepdims=True)
    utility = alpha * rng.uniform(0.5, 2.0, (m, 1))
    price = rng.uniform(0.6, 3.0, m)
    # Sufficient statistics reproduce every SKU coefficient of the Assort-MILP:
    # a_ij = base_i / 3; b_ijk = group_value_ij * segment_return_jk.
    base = price * (0.7 + 0.05 * shelf + 0.13 * masks.sum(axis=1))
    group_value = price[:, None] * utility * rng.uniform(0.55, 1.4, (m, 3))
    returns = rng.uniform(-0.28, 0.38, (3, 3))
    den = rng.uniform(0.08, 0.31, (3, 3))
    delta = utility.sum(axis=0) / 3
    return (
        np.column_stack((base, utility, group_value)),
        np.column_stack((np.ones(m, dtype=np.int8), shelf, masks)),
        delta,
        returns,
        den,
    )


def limits(data):
    r = data["resource_limits"]
    values = [r["sku_count"], r["shelf_units"], *r["overlapping_quotas"]]
    if (
        len(values) != 5
        or any(type(v) is not int or v < 0 for v in values)
        or not (0 < values[0] <= data["dimensions"]["m"])
    ):
        raise ValueError("Invalid cardinality, shelf or overlapping resource limit")
    return np.array(values, dtype=np.int64)


def best_levels(total, delta, returns, den):
    # With the published (7)-(8), z2>0 requires z1=1, while z3 is free.
    # Every fixed-SKU optimum occurs at vertices of these two line segments.
    t = np.clip(total[1:4] / delta, 0, 3)
    options = []
    for mass in t:
        vertices = []
        if mass <= 2:
            for first in (max(0.0, mass - 1), min(1.0, mass)):
                vertices.append((first, 0.0, mass - first))
        if mass >= 1:
            for second in (max(0.0, mass - 2), min(1.0, mass - 1)):
                vertices.append((1.0, second, mass - 1 - second))
        options.append(np.array(vertices))
    num = [(z @ returns[j]) * total[4 + j] for j, z in enumerate(options)]
    div = [z @ den[j] for j, z in enumerate(options)]
    q = 0.0
    # Finite Dinkelbach iteration, with a full vertex fallback for roundoff.
    for _ in range(12):
        idx = [np.argmax(n - q * d) for n, d in zip(num, div)]
        value = (total[0] + sum(n[k] for n, k in zip(num, idx))) / (
            1 + sum(d[k] for d, k in zip(div, idx))
        )
        if abs(value - q) <= 1e-13 * max(1.0, abs(value)):
            break
        q = value
    else:
        value, idx = max(
            (
                (total[0] + sum(n[k] for n, k in zip(num, jj)))
                / (1 + sum(d[k] for d, k in zip(div, jj))),
                jj,
            )
            for jj in itertools.product(*(range(len(z)) for z in options))
        )
    z = np.array([row[k] for row, k in zip(options, idx)])
    y = np.zeros_like(z, dtype=int)
    y[:, 0] = z[:, 1] > 0
    return float(value), z, y


def encode(x):
    return base64.b64encode(zlib.compress(np.packbits(x, bitorder="little").tobytes())).decode("ascii")


def decode(code, n):
    size = (n + 7) // 8
    if not isinstance(code, str) or len(code) > 2 * size + 1024:
        raise ValueError("Invalid selection bitset")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(base64.b64decode(code, validate=True), size + 1)
    if len(raw) != size or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError("Invalid compressed selection")
    bits = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little")
    if bits[n:].any():
        raise ValueError("Nonzero padding bits")
    return bits[:n].astype(bool)


def encoded_plan(selected, z, y):
    return {
        "selection_bits": encode(selected),
        "segment_levels": z.tolist(),
        "segment_flags": y.tolist(),
    }


def check_overlap(data, candidate):
    items, resources, delta, returns, den = population(data)
    n = len(items)
    plan = candidate["retail_plan"]
    x = decode(plan["selection_bits"], n)
    z = np.asarray(plan["segment_levels"])
    y = np.asarray(plan["segment_flags"])
    if any(
        arr.shape != (3, 3) or arr.dtype.kind not in "iuf" or not np.isfinite(arr).all()
        for arr in (z, y)
    ):
        raise ValueError("Expected finite numeric 3 by 3 segment decisions")
    if type(candidate["objective"]) not in (int, float) or not math.isfinite(candidate["objective"]):
        raise ValueError("Invalid objective")
    total = items[x].sum(axis=0)
    used = resources[x].sum(axis=0)
    denominator = 1 + np.sum(den * z)
    if denominator <= 0:
        raise ValueError("Invalid normalization")
    w = 1 / denominator
    objective = float(w * (total[0] + np.sum(total[4:, None] * returns * z)))
    residuals = {
        "resource": float(np.max(used - limits(data), initial=0)),
        "binary_flags": float(np.max(np.minimum(abs(y), abs(1 - y)))),
        "segment_domain": float(max(0.0, -z.min(), z.max() - 1)),
        "mass_balance": float(np.max(np.abs(total[1:4] / delta - z.sum(axis=1)))),
        "order": float(
            max(
                0.0,
                (y[:, 1:] - y[:, :-1]).max(),
                (y[:, :-1] - z[:, :-1]).max(),
                (z[:, 1:-1] - y[:, :-2]).max(),
            )
        ),
        "objective": abs(objective - candidate["objective"]),
    }
    invalid = [
        k
        for k, r in residuals.items()
        if r > (max(1e-7, abs(objective) * 1e-10) if k == "objective" else 1e-8)
    ]
    return {
        "passed": not invalid,
        "feasible": not any(k != "objective" for k in invalid),
        "objective_recomputed": objective,
        "residuals": residuals,
        "resource_use": used.tolist(),
        "resource_limits": limits(data).tolist(),
        "w": float(w),
        "variables": 11 * n + 28,
        "constraints": 39 * n + 60,
        "direct_variables": n,
        "method": "Check F x <= g, unscaled segment bounds, segment ordering, mass balance and normalized score; lifts are uniquely determined by the explicit bits, flags and levels.",
    }


def global_upper(data, items, returns):
    # w<=1 and 0<=z<=1. Every feasible solution chooses at most k SKUs.
    cap = limits(data)[0]
    if cap == 0:
        return 0.0
    coefficients = items[:, 0] + items[:, 4:] @ np.maximum(returns, 0).sum(axis=1)
    top = np.partition(coefficients, len(items) - cap)[-cap:]
    return math.nextafter(math.fsum(top), math.inf) * (1 + 1e-12)


def greedy(resources, merit, caps):
    selected = np.zeros(len(resources), dtype=bool)
    remaining = caps.copy()
    # Once a resource is exhausted all items consuming it can be skipped.
    order = np.argsort(-merit, kind="stable")
    while order.size and remaining[0] > 0 and remaining[1] > 0:
        step = min(len(order), 32768)
        block = order[:step]
        prefix = np.cumsum(resources[block], axis=0)
        valid = (prefix <= remaining).all(axis=1)
        count = int(valid.sum())
        if count:
            selected[block[:count]] = True
            remaining -= prefix[count - 1]
        order = order[count:]
        if count < step and order.size:
            order = order[(resources[order] <= remaining).all(axis=1)]
    return selected


def improve(data, seconds=None):
    start = time.monotonic()
    duration = data["time_limit_seconds"] if seconds is None else seconds
    deadline = os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC")
    if deadline is not None:
        duration = min(duration, float(deadline) - start)
    if not math.isfinite(duration) or duration <= 0:
        raise ValueError("Positive finite time budget required")
    items, resources, delta, returns, den = population(data)
    cap = limits(data)
    upper = global_upper(data, items, returns)
    # This cold construction uses only public coefficients and limits.
    weights = np.array([0.8, 0.15, 0.35, 0.32, 0.31])
    x = greedy(resources, items[:, 0] / (resources @ weights), cap)
    first = time.monotonic() - start
    used = resources[x].sum(axis=0)
    total = items[x].sum(axis=0)
    best, z, y = best_levels(total, delta, returns, den)
    first_value = best
    count = 0
    accepted = 0
    rng = np.random.Generator(np.random.PCG64(data["seed"] ^ 0xED15))
    while time.monotonic() < start + duration:
        ix = rng.integers(len(x), size=512)
        inside = ix[x[ix]]
        outside = ix[~x[ix]]
        if not len(inside) or not len(outside):
            continue

        # The linear score proposes moves; acceptance always recomputes the
        # unapproximated feasible segment objective for the proposed assortment.
        def rank(sub):
            return items[sub, 0] + items[sub, 4:] @ (returns * z).sum(axis=1)

        old = inside[np.argsort(rank(inside))[:8]]
        new = outside[np.argsort(-rank(outside))[:8]]
        add = np.repeat(new, len(old))
        rem = np.tile(old, len(new))
        ok = (used + resources[add].astype(np.int64) - resources[rem] <= cap).all(axis=1)
        if np.any(ok):
            add = add[ok]
            rem = rem[ok]
            order = np.argsort(-(rank(add) - rank(rem)))
            for pos in order[:2]:
                i, j = add[pos], rem[pos]
                updated = total + items[i] - items[j]
                value, zz, yy = best_levels(updated, delta, returns, den)
                if value > best + 1e-9:
                    x[i] = True
                    x[j] = False
                    total, best, z, y = updated, value, zz, yy
                    used += resources[i].astype(np.int64) - resources[j]
                    accepted += 1
                    break
        count += 1
    total = items[x].sum(axis=0)
    best, z, y = best_levels(total, delta, returns, den)
    elapsed = time.monotonic() - start
    return {
        "status": "feasible_not_proven_optimal",
        "retail_plan": encoded_plan(x, z, y),
        "objective": best,
        "objective_value": best,
        "best_bound": upper,
        "mip_gap": (upper - best) / abs(best) if best else None,
        "solve_time_seconds": elapsed,
        "bound_method": "Largest count-limit product contributions using w<=1, 0<=z<=1, positive coefficient parts; resource rows relaxed.",
        "solver_metadata": {
            "algorithm": "cold feasible construction and sampled exchange search",
            "native_solver": False,
            "first_incumbent_seconds": first,
            "first_objective": first_value,
            "wall_seconds": elapsed,
            "budget_seconds": duration,
            "sampled_neighborhoods": count,
            "accepted_moves": accepted,
            "used_reference_decisions": False,
        },
    }


def overlap_cli():
    parser = argparse.ArgumentParser()
    parser.add_argument("--scale", choices=["large"], required=True)
    parser.add_argument("--size", type=int, default=1000001)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--time-limit", type=float, default=3600)
    args = parser.parse_args()
    data = make_data(args.size, args.seed, args.time_limit)
    args.out.mkdir(parents=True, exist_ok=True)

    def save(name, doc):
        target = args.out / (name + ".json")
        scratch = target.with_suffix(".tmp")
        scratch.write_bytes((json.dumps(doc, separators=(",", ":"), allow_nan=False) + "\n").encode())
        scratch.replace(target)

    save("instance", data)
    sol = improve(data)
    sol["validation"] = check_overlap(data, sol)
    if not sol["validation"]["passed"]:
        raise ValueError(sol["validation"])
    save("solution", sol)
