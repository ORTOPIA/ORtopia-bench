"""Check submitted policies. Without a private oracle, only observable constraints can be certified."""
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys

class Unsupported(Exception):
    pass

def need(ok, message):
    if not ok:
        raise ValueError(message)

def support(ok, why):
    if not ok:
        raise Unsupported(why)

def fraction(x):
    if isinstance(x, dict):
        need(x.keys() <= {"fraction", "decimal"} and "fraction" in x, "Expected a rational decision")
        q = fraction(x["fraction"])
        if "decimal" in x:
            need(close(q, x["decimal"]), "Conflicting fraction and decimal fields")
        return q
    need(type(x) in (int, float, str), "Expected a number")
    return Q(str(x))

def close(x, y):
    return type(y) in (int, float) and math.isfinite(y) and math.isclose(float(x), y, rel_tol=2e-9, abs_tol=2e-9)

def check_fields(v, required, allowed=()):
    if not required <= v.keys():
        raise Unsupported("Unrecognized decision schema. Expected " + ", ".join(sorted(required)))
    support(v.keys() <= (required | set(allowed)), "Extra decision fields require a different policy verifier")

def number(q):
    return {"fraction": str(q), "decimal": float(q)}

def exact(q):
    return {"value": str(q), "value_decimal": float(q)}

def compare(x, y):
    if type(x) is dict:
        need(type(y) is dict and x.keys() == y.keys(), "Wrong evaluation fields")
        for field in x:
            compare(x[field], y[field])
    elif type(x) is list:
        need(type(y) is list and len(x) == len(y), "Wrong evaluation shape")
        for a, b in zip(x, y):
            compare(a, b)
    elif type(x) is float:
        need(close(x, y), "Incorrect reported evaluation")
    else:
        need(type(x) is type(y) and x == y, "Incorrect reported evaluation")

def public_check(instance, solution, row, scratch):
    if not __debug__:
        raise RuntimeError("Enable assertions for this verifier")
    d = json.loads(instance.read_bytes())
    case = d.get("case", d.get("id", d.get("instance_id")))
    if row.get("instance_id") is not None:
        need(row["instance_id"] == case, "Wrong instance identifier")
    if "instance_sha256" in row:
        need(hashlib.sha256(instance.read_bytes()).hexdigest() == row["instance_sha256"], "Input identity mismatch")
    v = row.get("variables")
    need(isinstance(v, dict) and v and any(x is not None for x in v.values()), "Missing decisions")
    support(not (row.keys() & {"actions", "decisions", "decision_values", "policy"}), "Multiple policy representations")
    scope, value, objective = evaluate(d, v, instance, solution, scratch)
    submitted = row.get("reference_evaluation")
    claim = row.get("objective_value")
    if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
        compare(value, submitted["value"])
    if objective is not None and claim is not None:
        need(close(objective, claim), "Incorrect objective value")
    if value is None and submitted is not None or objective is None and claim is not None:
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)


def price_sequence(v, n, extra=()):
    import numpy as np
    need(set(v) in ({"prices"},{"price"}), "Choose one price representation")
    a = np.asarray(v.get("prices", v.get("price")))
    need(a.dtype.kind in "iuf" and np.isfinite(a).all() and
         (a.ndim == 0 if "price" in v else a.shape == (n,) or extra and a.shape == extra),
         "Invalid price schedule")
    return a

def policy_arrays(v, instance, solution):
    import numpy as np
    import zipfile
    name = v["policy_file"]
    need(type(name) is str and Path(name).name == name and name.endswith(".npz"), "Expected a sibling policy archive")
    path = solution.with_name(name)
    if not path.is_file():
        path = instance.with_name(name)
    need(path.resolve().parent == path.parent.resolve() and path.stat().st_size <= 256*1024**2,
         "Policy file outside its directory or oversized")
    need(hashlib.sha256(path.read_bytes()).hexdigest() == v["policy_sha256"], "Policy checksum mismatch")
    with zipfile.ZipFile(path) as z:
        need(len(z.infolist()) <= 256 and len(set(z.namelist())) == len(z.namelist()) and
             sum(x.file_size for x in z.infolist()) <= 512*1024**2, "Malformed or oversized arrays")
    with np.load(path, allow_pickle=False) as z:
        return {key: z[key] for key in z.files}

def evaluate(d, v, instance, solution, scratch):
    import numpy as np
    low, high = d["continuous_price_interval"]
    h, stock = d["horizon"], d["inventory"]
    if "prices" in v or "price" in v:
        prices = price_sequence(v, h)
        need(np.all((prices >= low) & (prices <= high)), "Price outside admissible interval")
        # For deterministic prices and nonnegative demand, cumulative sales
        # equal min(initial stock, cumulative demand). Propagate the shock sum.
        schedule = np.broadcast_to(prices, (h,))
        tail = np.longdouble(d["shock_tail"])
        shock = np.array([tail, 1 - 2 * tail, tail], dtype=np.longdouble)
        mass = np.ones(1, dtype=np.longdouble)
        demand = previous = revenue = np.longdouble(0)
        for t, price in enumerate(schedule, 1):
            mean = d["intercept"] - d["slope"] * price
            need(mean >= 1 - 1e-12, "Negative demand outside the registered model")
            demand += np.longdouble(mean)
            mass = np.convolve(mass, shock)
            sold = mass @ np.minimum(stock, demand + np.arange(-t, t + 1))
            revenue += price * (sold - previous)
            previous = sold
        need(abs(mass.sum() - 1) < 1e-9, "Demand probability mass changed")
        return "Open-loop prices and inventory-censored sales", float(revenue), float(revenue)
    check_fields(v, {"policy_file","policy_sha256"})
    support("demand_menu" in d, "Continuous model expects price or prices")
    z = policy_arrays(v, instance, solution)
    lo = np.maximum(1, stock-5*np.arange(h))
    off = np.r_[0,np.cumsum(stock-lo+1)]
    need(set(z) == {"actions","offsets","inventory_first"} and np.array_equal(z["offsets"],off)
         and np.array_equal(z["inventory_first"],lo), "Incorrect reachable inventory index")
    actions = z["actions"]
    menu = np.asarray(d["demand_menu"])
    price = (d["intercept"]-menu)/d["slope"]
    need(actions.shape == (off[-1],) and actions.dtype.kind in "iu" and
         np.all((actions>=0)&(actions<len(menu))), "Invalid action table")
    mass = np.zeros(stock+1)
    mass[stock] = 1.
    revenue = 0.
    tail = d["shock_tail"]
    for t in range(h):
        idx = np.arange(lo[t],stock+1)
        selected = actions[off[t]:off[t+1]]
        dest = np.zeros_like(mass)
        dest[0] = mass[0]
        for shock, p in ((-1,tail),(0,1-2*tail),(1,tail)):
            sold = np.minimum(idx, menu[selected]+shock)
            np.add.at(dest, idx-sold, mass[idx]*p)
            revenue += np.sum(mass[idx]*p*sold*price[selected])
        mass = dest
    need(abs(mass.sum()-1)<1e-9, "Policy transition loses probability mass")
    return "Inventory feedback prices, stock transitions and forward revenue", float(revenue), float(revenue)
