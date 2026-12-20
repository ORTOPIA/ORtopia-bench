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
    n, t = d["products"], d["periods"]
    from scipy.special import expit
    schedule = None
    if "prices" in v or "price" in v:
        prices = price_sequence(v, n, (t,n))
        low, high = d["price_interval"]
        need(np.all((low<=prices)&(prices<=high)), "Outside the price interval")
        if "latent_prior" not in d or t != 2:
            return "Price domain checked without registered catalogs", None, None
        schedule = np.broadcast_to(prices, (t, n))
    else:
        check_fields(v, {"policy_file","policy_sha256"})
        support("latent_prior" in d and t==2, "For continuous contexts provide a product price schedule")
        z = policy_arrays(v, instance, solution)
        first, terminal = z["first_price_index"], z["next_price_index"]
        prices = np.asarray(d["prices"])
        k = len(prices)
        need(first.shape==(n,) and terminal.shape==(n,k,2,n) and len(z)==2, "Wrong policy dimensions")
        for a in (first,terminal):
            need(a.dtype.kind in "iu" and np.all((0<=a)&(a<k)), "Invalid price indices")
    rng = np.random.default_rng(d["seed"])
    for _ in range(1000):
        base = rng.permutation(n)%3
        sign = rng.choice([-1,1],size=n)
        groups = np.stack([base,(base+sign)%3,(base-sign)%3])
        classes = [tuple(tuple(np.flatnonzero(row==v)) for v in sorted(set(row),key=lambda v:np.flatnonzero(row==v)[0])) for row in groups]
        if all(len(set(row))==3 for row in groups) and len(set(classes))==3:
            break
    else:
        raise Unsupported("Cannot reconstruct the registered catalog")
    context = rng.uniform(-1,1,size=(2,n))
    q = rng.uniform(.75,1.25,n)
    q /= q.sum()
    values = {}
    for world,group in enumerate(groups):
        coef = np.asarray(d["cluster_parameters"])[group]
        if schedule is not None:
            values[str(world)] = sum(float(q @ (price * expit(
                coef[:,0] + coef[:,1]*context[j] + coef[:,2]*price)))
                for j, price in enumerate(schedule))
            continue
        def likelihood(j,action):
            return expit(coef[:,0]+coef[:,1]*context[j]+coef[:,2]*prices[action])
        initial = likelihood(0,first)
        revenue = float(q @ (initial*prices[first]))
        for i,a in enumerate(first):
            for y,prob in enumerate((1-initial[i],initial[i])):
                action = terminal[i,a,y]
                revenue += q[i]*prob*(q @ (prices[action]*likelihood(1,action)))
        values[str(world)] = float(revenue)
    return "Observable pricing decisions and conditional revenue in every catalog", values, None
