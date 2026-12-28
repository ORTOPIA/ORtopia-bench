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
    try:
        if value is not None and isinstance(submitted, dict) and submitted.get("value") is not None:
            compare(value, submitted["value"])
        if objective is not None and claim is not None:
            need(close(objective, claim), "Incorrect objective value")
    except (TypeError, ValueError, ArithmeticError) as exc:
        return dict(passed=False, feasible=True, state="incorrect_evaluation", check_completed=True,
                    reason=str(exc), verification_scope=scope, objective_verified=False,
                    objective_value=objective, recomputed_evaluation=value)
    if value is None and submitted is not None or objective is None and claim is not None:
        return dict(passed=None, feasible=True, state="evaluation_unavailable", check_completed=False,
                    reason="Policy feasibility verified. An objective claim cannot be certified for this input.",
                    verification_scope=scope, objective_verified=False)
    return dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)

def evaluate(d, v, instance, solution, scratch):
    # One observable pair and an idle guard imply row, column and standby
    # capacity for every epoch, including histories outside the training set.
    if "dispatch_if_idle_by_epoch" in v or v.get("policy") == "finite_horizon_feedback":
        support(d["standby_count"] == d["target_buses"] == 1,
                "This feedback representation requires one standby and one target")
        support(v.get("pair") == [1, 1] and all(type(i) is int for i in v["pair"]),
                "Expected the one-based standby and target identifiers")
        if "dispatch_if_idle_by_epoch" in v:
            check_fields(v, {"pair", "default_action", "state_coordinate", "dispatch_if_idle_by_epoch"})
            support(type(v["default_action"]) is int and v["default_action"] == 0 and
                    v["state_coordinate"] == "deviation_grid", "Unknown default action or grid")
            rows = v["dispatch_if_idle_by_epoch"]
            need(isinstance(rows, list) and len(rows) == d["horizon"], "Expected one row per epoch")
            for t, row in enumerate(rows):
                need(isinstance(row, list) and all(type(x) is int and abs(x) <= d["grid_radius"]
                     for x in row) and len(row) == len(set(row)), f"Invalid dispatch grid at epoch {t}")
        else:
            check_fields(v, {"policy", "pair", "rule", "load_step", "deviation_step_metres",
                             "row_ids", "dispatch_rows"})
            support(v["rule"] == "Dispatch iff standby remaining time is zero and round(deviation_metres/deviation_step_metres) lies in an inclusive interval of dispatch_rows[row_ids[epoch][round(load/load_step)]]. Zero-based indices; ties to even; clamp load index to 0..16.",
                    "Unsupported observation or idle guard")
            need(fraction(v["load_step"]) > 0 and fraction(v["deviation_step_metres"]) > 0,
                 "Nonpositive state grid spacing")
            rows, ids = v["dispatch_rows"], v["row_ids"]
            need(isinstance(rows, list) and isinstance(ids, list) and len(ids) == d["horizon"],
                 "Missing dispatch table or epoch")
            for i, intervals in enumerate(rows):
                need(isinstance(intervals, list), f"Expected intervals in row {i}")
                for bounds in intervals:
                    need(isinstance(bounds, list) and len(bounds) == 2 and
                         all(type(x) is int for x in bounds) and bounds[0] <= bounds[1],
                         f"Invalid inclusive interval in row {i}")
            for t, row in enumerate(ids):
                need(isinstance(row, list) and len(row) == 17 and
                     all(type(i) is int and 0 <= i < len(rows) for i in row),
                     f"Missing or invalid dispatch lookup at epoch {t}")
        return "Every epoch and observation: single standby, one target, idle-only substitution", None, None
    import numpy as np
    check_fields(v, {"kind"}, {"fitted_policy", "fitted_policy_sha256", "action_encoding"})
    if v["kind"] == "no_substitution":
        need(v.get("fitted_policy") is None and v.get("fitted_policy_sha256") is None
             and v.get("action_encoding", "0 = no substitution") == "0 = no substitution",
             "A no-substitution policy cannot carry fitted actions or a conflicting encoding")
        need(d["standby_count"] >= 0 and d["target_buses"] > 0, "Invalid fleet")
        if ("diagnostic_epochs" not in d and
                (d["target_buses"],d.get("scheduled_reference_buses"),d["standby_count"]) == (1,1,1)):
            from bus_stats import TEST_PATHS, content_hash, encode, moments
            import physical
            config = physical.configuration(d)
            seed = 308410000 + int(content_hash(encode(config)),16) % 1000000
            noise = physical.make_noise(config,seed,TEST_PATHS)
            noise.setflags(write=False)
            # The physical simulator uses -1 for idle and 0 for the first
            # vehicle. The typed no-substitution decision never dispatches.
            def idle(state):
                return np.full(TEST_PATHS,-1,dtype=int)
            run = physical.simulate(config,noise,idle,trace=False)
            costs = np.asarray(run["costs"])
            actions = np.asarray(run["actions"])
            need(costs.shape == (TEST_PATHS,5) and np.isfinite(costs).all() and np.min(costs)>=0
                 and actions.shape == (60,TEST_PATHS) and np.all(actions == -1), "Invalid idle simulation")
            r = moments(costs.sum(axis=1))
            return ("Held-out four-hour simulation of empty standby matching",
                    {"mean":r["mean"],"ci95":r["ci95"]},r["mean"])
        return "Empty standby matching at every decision epoch", None, None
    support(v["kind"] == "paper_adp" and "diagnostic_epochs" not in d,
            "A multi-vehicle controller needs an observable matching at every decision epoch")
    from bus_stats import TEST_PATHS, content_hash, encode, moments
    import adp, physical
    fitted = v["fitted_policy"]
    if isinstance(fitted, str):
        need(Path(fitted).name == fitted and fitted.endswith(".json"), "Invalid fitted policy file")
        path = solution.with_name(fitted)
        need(hashlib.sha256(path.read_bytes()).hexdigest() == v["fitted_policy_sha256"], "Policy checksum mismatch")
        fitted = json.loads(path.read_bytes())
    need(type(fitted) is dict and all(name in fitted for name in ("early", "late", "availability", "forecasts")),
         "Missing fitted coefficients")
    for name, length in (("early", 2), ("late", 2), ("availability", 1)):
        coeffs = np.asarray(fitted[name])
        need(coeffs.shape == (length,) and coeffs.dtype.kind in "iuf" and np.isfinite(coeffs).all(), "Invalid coefficients")
    config = physical.configuration(d)
    setting = adp.parameters(config)
    training_sha = hashlib.sha256(adp.training_signature(setting).encode()).hexdigest()
    need(fitted.get("physical_training_sha256",training_sha) == training_sha and fitted["forecasts"] == 4 and
         fitted.get("forecast_seed",adp.FORECAST_SEED) == adp.FORECAST_SEED, "Different physical model or forecast seed")
    # The public compact packet omits training provenance. Construct the
    # announced forecast process locally, preserving all submitted coefficients.
    bank = adp.planning_bank(setting)
    fitted = dict(fitted, physical_training_sha256=training_sha,
                  planning_bank_sha256=hashlib.sha256(bank.astype("<f8").tobytes()).hexdigest())
    key = content_hash(encode(config))
    seed = 308410000 + int(key,16) % 1000000
    noise = physical.make_noise(config, seed, TEST_PATHS)
    noise.setflags(write=False)
    run = physical.simulate(config, noise, adp.make_policy(config, fitted), trace=False)
    cost, action = np.asarray(run["costs"]), np.asarray(run["actions"])
    need(cost.shape == (TEST_PATHS, 5) and np.isfinite(cost).all() and np.min(cost) >= 0 and
         action.shape == (60, TEST_PATHS) and np.isin(action, [-1,0,1]).all(), "Invalid simulated decisions")
    r = moments(cost.sum(axis=1))
    return "Held-out four-hour simulation of submitted policy", {"mean": r["mean"], "ci95": r["ci95"]}, r["mean"]
