"""Check submitted policies. Without a private oracle, only observable constraints can be certified."""
from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import sys

class Unsupported(Exception):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details

class Infeasible(ValueError):
    """An identified decision contradicts a mathematical constraint."""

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
    missing = sorted(required - v.keys())
    extra = sorted(v.keys() - (required | set(allowed)))
    if missing or extra:
        def describe(fields):
            return ", ".join(str(k)[:100] for k in fields[:12]) or "none"
        raise Unsupported(
            f"Unrecognized policy representation. Missing ({len(missing)}): {describe(missing)}. "
            f"Unexpected ({len(extra)}): {describe(extra)}.",
            missing=missing[:30], unexpected=extra[:30], missing_count=len(missing),
            unexpected_count=len(extra), required=sorted(required), optional=sorted(allowed))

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
    if submitted is not None and not isinstance(submitted, dict):
        return dict(passed=False, feasible=True, state="incorrect_evaluation",
                    reason="Invalid reference evaluation", objective_verified=False)
    supplied = submitted.get("value") if submitted else None
    try:
        if objective is not None and submitted is not None and "expected_revenue_interval" in submitted:
            interval = submitted["expected_revenue_interval"]
            need(type(interval) is list and len(interval)==2 and
                 all(type(x) in (int,float) and math.isfinite(x) for x in interval) and
                 interval[0]-1e-9 <= objective <= interval[1]+1e-9,
                 "Claimed interval excludes the registered logit revenue")
        if value is not None and supplied is not None:
            compare(value, supplied)
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except ValueError as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective)
    if (value is None and supplied is not None) or (objective is None and claim is not None):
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

def prefix_plan(d, v, beta):
    """One price per observed sales prefix. A stockout appends a deterministic zero."""
    field = "price_by_sales_prefix" if "price_by_sales_prefix" in v else "price_by_prefix"
    check_fields(v, {field}, {"default_price"})
    table = v[field]
    need(type(table) is dict, "Expected a sales-prefix dictionary")
    low, high = d["price_bounds"]
    def check_price(price):
        need(type(price) in (float,int) and math.isfinite(price), "Invalid prefix price")
        if not low <= price <= high:
            raise Infeasible("Price outside admissible interval")
    if "default_price" in v:
        check_price(v["default_price"])
    season, capacity = d["S"], d["C"]
    states = {"": (capacity, 1.)}
    seen, revenue = 0, 0.
    for j in range(season*d["T"]):
        reset = (j+1) % season == 0
        nxt = {}
        for prefix,(stock,weight) in states.items():
            if not stock:
                nxt[prefix+"0"] = (capacity if reset else 0, weight)
                continue
            need(prefix in table, f"Missing price at reachable sales prefix {prefix!r}")
            seen += 1
            price = table[prefix]
            check_price(price)
            if beta is not None:
                p = 1/(1+math.exp(-beta[0]-beta[1]*price))
                revenue += weight*p*price
            else:
                p = 0.5  # Traverse both branches without reporting any revenue.
            for outcome,prob in enumerate((1-p,p)):
                nxt[prefix+str(outcome)] = (capacity if reset else stock-outcome, weight*prob)
        states = nxt
    need(seen == len(table), "Unexpected keys outside reachable positive-stock sales prefixes")
    need(abs(math.fsum(weight for _,weight in states.values())-1) < 1e-9, "Sales mass changed")
    if beta is None:
        return "All reachable sales prefixes, prices and stock resets", None, None
    return "Sales-prefix feedback, stock resets and logit revenue", revenue, revenue


def evaluate(d, v, instance, solution, scratch):
    import numpy as np
    s,c,t = (d[k] for k in ("S","C","T"))
    # Recover the evaluation parameter from the registered generator only
    # when every observable coefficient and the design agree.
    import runpy
    inputs = Path(__file__).resolve().parents[1] / "solver_code" / "methods" / "inputs.py"
    data = runpy.run_path(str(inputs))["generate"](d["id"])
    beta = data.pop("evaluation_only_beta")
    if data != d:
        beta = None
    if v.keys() & {"price_by_sales_prefix", "price_by_prefix"}:
        return prefix_plan(d, v, beta)
    if "prices" in v or "price" in v:
        prices = price_sequence(v, s*t)
        low, high = d["price_bounds"]
        need(np.all((prices>=low)&(prices<=high)), "Price outside admissible interval")
        if beta is None:
            return "Price domain verified without evaluation inputs", None, None
        revenue = 0.0
        for j, price in enumerate(np.broadcast_to(prices, (s*t,))):
            if j % s == 0:
                mass = np.zeros(c + 1)
                mass[c] = 1
            prob = 1 / (1 + math.exp(-beta[0] - beta[1] * price))
            sales = mass[1:] * prob
            revenue += float(price * sales.sum())
            mass[1:] -= sales
            mass[:-1] += sales
        return "Posted prices with stock resets and logit sales", revenue, revenue
    check_fields(v, {"policy_file","policy_sha256","public_prices"}, {"key_encoding"})
    support("prices" in d["design"] and s*t < 32, "For a continuous prior, provide an observable price schedule")
    need(v["public_prices"] == d["design"]["prices"], "Price design mismatch")
    if type(v["policy_file"]) is str and v["policy_file"].endswith(".json"):
        name=v["policy_file"]
        need(Path(name).name==name and v.get("key_encoding")==
             "binary sales prefix in chronological order, empty string at root, forced zeros included",
             "Expected one positive-stock price per chronological prefix")
        path=solution.with_name(name)
        need(path.resolve().parent==solution.resolve().parent and path.stat().st_size<=128*1024**2,
             "Unrecognized price table location or size")
        raw=path.read_bytes()
        need(hashlib.sha256(raw).hexdigest()==v["policy_sha256"], "Price table checksum differs")
        def unique(pairs):
            table=dict(pairs)
            need(len(table)==len(pairs), "Duplicate sales prefix")
            return table
        table=json.loads(raw,object_pairs_hook=unique)
        need(type(table) is dict and all(type(x) in (int,float) and x in v["public_prices"] for x in table.values()),
             "Invalid prefix table or noncatalog price")
        return prefix_plan(d, {"price_by_sales_prefix":table}, beta)
    z = policy_arrays(v, instance, solution)
    need(set(z)=={f"{name}_{j:03}" for j in range(s*t) for name in ("keys","actions")}, "Missing or extra stages")
    # Reachability over all actions validates the entire domain without using beta.
    states = {(c,0)}
    for j in range(s*t):
        keys,acts = z[f"keys_{j:03}"], z[f"actions_{j:03}"]
        expected = sorted(stock*32**4+code for stock,code in states if stock)
        need(keys.dtype.kind in "iu" and np.array_equal(keys,expected) and acts.shape==keys.shape and
             acts.dtype.kind in "iu" and np.all((0<=acts)&(acts<=1)), "Incorrect state coverage or action")
        reset = (j+1)%s==0
        nxt = set()
        for stock,code in states:
            if stock == 0:
                nxt.add((c if reset else 0, code))
            else:
                for a in (0,1):
                    for outcome in (0,1):
                        nxt.add((c if reset else stock-outcome,code+32**(2*a+outcome)))
        states = nxt
    if beta is None:
        return "Policy domain verified without evaluation inputs", None, None
    # Each visited state was checked above, including histories absent from
    # the induced distribution. Stop feedback until the next stock reset.
    mass = {(c, 0): 1.0}
    revenue = 0.0
    for j in range(s*t):
        reset = (j + 1) % s == 0
        keys, acts = z[f"keys_{j:03}"], z[f"actions_{j:03}"]
        nxt = {}
        for (stock, code), weight in mass.items():
            if not stock:
                key = (c if reset else 0, code)
                nxt[key] = nxt.get(key, 0.0) + weight
                continue
            action = int(acts[np.searchsorted(keys, stock*32**4 + code)])
            price = v["public_prices"][action]
            prob = 1 / (1 + math.exp(-beta[0] - beta[1] * price))
            revenue += weight * prob * price
            for sale, chance in enumerate((1 - prob, prob)):
                key = (c if reset else stock - sale, code + 32**(2*action + sale))
                nxt[key] = nxt.get(key, 0.0) + weight * chance
        mass = nxt
    need(abs(sum(mass.values()) - 1) < 1e-9, "Sales probability mass changed")
    return "Prices, reachable histories and seasonal stock resets", revenue, revenue
