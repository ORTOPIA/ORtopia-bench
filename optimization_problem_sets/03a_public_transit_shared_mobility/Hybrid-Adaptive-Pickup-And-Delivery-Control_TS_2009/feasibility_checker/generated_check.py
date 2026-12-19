"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    # The allocation at the first decision is shared by all origin/destination
    # forecasts. Each forecast chooses one vehicle after its request appears.
    from predictive483 import price, advance
    require(set(s)=={"first","vehicle"} and s["first"].shape==(3,) and
            s["vehicle"].shape==(d["forecast_pairs"],) and all(v.dtype.kind in "iu" for v in s.values()),
            "Expected one vehicle and two insertion positions, plus a vehicle per forecast")
    n = d["vehicles"]
    chosen, first, last = map(int,s["first"])
    vehicle = s["vehicle"]
    require(0<=chosen<n and vehicle.min()>=0 and vehicle.max()<n, "Unknown vehicle")
    gx,gy = (np.r_[0,np.cumsum(a[key],dtype=int)] for key in ("horizontal","vertical"))
    def position(q):
        return np.column_stack((gx[q[:,0]],gy[q[:,1]]))
    first_grid,anchors,root,coords = (position(a[key]) for key in ("first_grid","anchor_grid","root_grid","coords"))
    cap, changes, ptr = a["capacity"].astype(int), a["first_change"],a["first_ptr"]
    cars = []
    for i in range(n):
        stops = [(tuple(map(int,first_grid[j])),int(changes[j]),3 if changes[j]>0 else 2)
                 for j in range(ptr[i],ptr[i+1])]
        cars.append((tuple(map(int,anchors[i])),int(a["initial_load"][i]),stops,0,0))
    baseline = sum(price(car,cap[i],d) for i,car in enumerate(cars))
    route = cars[chosen][2]
    require(0 <= first <= last <= len(route), "Invalid insertion positions")
    route.insert(first,(tuple(map(int,root[0])),1,3))
    route.insert(last+1,(tuple(map(int,root[1])),-1,2))
    moved = [advance(car,d["forecast_clock"],cap[i]) for i,car in enumerate(cars)]
    old = [price(car,cap[i],d) for i,(car,_) in enumerate(moved)]
    fixed = sum(old) + d["excess_passenger_tick_price"]*sum(p for _,p in moved) - baseline
    total = 0.
    for i,(car,_) in enumerate(moved):
        idx = np.flatnonzero(vehicle==i)
        if not idx.size:
            continue
        orig,dest = a["origins"][idx],a["destinations"][idx]
        demand = ((coords[orig],1,a["pickup_dwell"][orig]),(coords[dest],-1,a["delivery_dwell"][dest]))
        scores = price(car,cap[i],d,demand)+fixed-old[i]
        total += float(scores.astype("f8") @ a["frequencies"][idx])
    return result(total/float(a["frequencies"].sum()),"forecast_insertion_cost")
