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
    if submitted is not None and not isinstance(submitted, dict):
        return dict(passed=False, feasible=True, state="incorrect_evaluation",
                    reason="Invalid reference evaluation", objective_verified=False)
    supplied = submitted.get("value") if submitted else None
    try:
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

def evaluate(d, v, instance, solution, scratch):
    import numpy as np
    check_fields(v, {"phase_count", "station_group"}, {"rule"})
    support(type(v["phase_count"]) is int and v["phase_count"] == 3 and v["station_group"] == "rank modulo 3 (zero-based)",
            "Supply a rank-modulo-three cyclic dispatch policy")
    n = d["n"]
    need(type(n) is int and 0 < n and type(d["fleet"]) is int and d["fleet"]>0 and d["truck_capacity"] > 0, "Incompatible fleet or station count")
    need(d["supplier_capacity"] > 0 and min(d["supply"]) >= 0, "Invalid supply")
    if "column_data" in d:
        names = ("distance_numerator", "inventory_capacity", "initial_stock", "low_demand", "high_demand", "p_low_eighths")
        raw = d["column_data"]
        need(raw.keys() == set(names), "Incomplete station table")
        for key in names:
            a = np.asarray(raw[key])
            need(a.dtype.kind in "iu" and a.shape == (n,) and a.min() >= 0 and
                 a.max() <= (2147483647 if key == names[0] else 255), "Invalid station data")
        cols = {key: np.asarray(raw[key], dtype=np.int32 if key == names[0] else np.uint8) for key in names}
        filename = d["columns"]
        need(Path(filename).name == filename and filename.endswith(".npz"), "Invalid station file name")
        archive = scratch / filename
        np.savez_compressed(archive, **cols)
        archive_hash = hashlib.sha256(archive.read_bytes()).hexdigest()
        if archive_hash != d["column_sha256"]:
            # The public JSON binds every entry. ZIP compression varies across
            # implementations. Authenticate the JSON, check the reconstructed
            # columns, then bind the local dispatch verifier to its own archive.
            from check_feasibility import CASES
            need(hashlib.sha256(instance.read_bytes()).hexdigest() in
                 {CASES[t][2] for t in ("small", "medium", "large")},
                 "Unregistered station data")
            with np.load(archive, allow_pickle=False) as z:
                need(set(z.files) == set(cols) and all(z[key].dtype == v.dtype and
                     np.array_equal(z[key], v) for key, v in cols.items()), "Station data changed")
            d = dict(d, column_sha256=archive_hash)
        instance = scratch / "instance.json"
    else:
        name = d["columns"]
        need(Path(name).name == name and name.endswith(".npz"), "Invalid station file")
        fp = instance.with_name(name)
        expected = d.get("column_sha256", d.get("array_sha256"))
        if expected:
            need(hashlib.sha256(fp.read_bytes()).hexdigest() == expected, "Station checksum mismatch")
        with np.load(fp, allow_pickle=False) as z:
            cols = {key: z[key] for key in z.files}
    levels, initial = cols["inventory_capacity"], cols["initial_stock"]
    need(levels.shape == initial.shape == (n,) and np.all((0 <= initial) & (initial <= levels)) and
         np.all(levels > 0), "Invalid storage or opening inventory")
    if "demand_weight" in cols:
        dem, weight = cols["demand"], cols["demand_weight"]
        need(dem.shape == weight.shape and dem.shape[0] == n and np.all(dem >= 0)
             and np.all(weight >= 0) and np.all(weight.sum(axis=1) > 0), "Invalid demand support")
        # In each phase, visit the eligible ranks in ascending order until
        # min(fleet,floor(stock/truck_capacity)) stops. Unserved ranks need
        # no truck. Incoming inventory overflow is sold externally.
        # Deliver min(truck_capacity, free_space) per stop and sell the remainder.
        need(0 <= d["initial_supplier"] <= d["supplier_capacity"], "Invalid initial supplier stock")
        return "Cyclic replenishment, pathwise truck, fleet, supply and storage limits", None, None
    from compute import compute
    val, _, _ = compute(instance, d, d["id"], scratch)
    return "Cyclic dispatch and independent station Poisson equations", val, val["value_decimal"]
