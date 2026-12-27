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
    result = dict(passed=True, feasible=True, state="verified", check_completed=True,
                verification_scope=scope, objective_verified=value is not None,
                objective_value=objective, evaluation=value)
    receipt = scratch / "base_reference.json"
    if receipt.is_file():
        cert = json.loads(receipt.read_bytes())
        check = cert["independent_verification"]
        need(check["passed"] is True and not check["issues"], "Unverified physical certificate")
        e = cert["primary_proposal"]["evidence"]
        # Select the certificate for the submitted assignment, including the nonpreferred order.
        order = v["server_for_each_class_zero_based"]
        key = "dedicated_" + "".join(map(str, order)) + "_upper"
        upper = e["bound_enclosures"][key][1]
        result["verified_objective_interval"] = [check["lower_bound"], upper]
    else:
        result["scoring_requires_private_input"] = True
    return result

def evaluate(d, v, instance, solution, scratch):
    if v.get("policy") == "PP":
        p = d["base_instance"]["parameters"]
        small_grid = "extreme_allocations" in v
        if small_grid:
            check_fields(v, {"extreme_allocations", "priority_class", "policy", "initial_mode",
                             "switch_workload", "mode_rule", "grid", "finite_queue"})
            layouts = v["extreme_allocations"]
            policy = v["finite_queue"]
            check_fields(policy, {"nonpreemptive", "idle_cutoff", "busy_cutoff", "bonus", "rule"})
            support(v["mode_rule"] == "At completion on the current class-2-only server, use mode 0 if sum(X_i/alpha_i)/sqrt(n) < switch_workload, otherwise 1. Keep ongoing services. Shared server prioritizes class 1, then class 2; dedicated server takes class 2 only. FIFO within class. Dispatch after all simultaneous events in increasing server order.",
                    "Unknown class or mode-switching convention")
            support(policy["rule"] == "Process all simultaneous arrivals and completions, then dispatch idle servers in order 1,2. FIFO within each class. Server 1 takes class 1 if waiting, else class 2. For server 2 let m be remaining waiting class 1 count. If m>0 and expected remaining service on server 1 plus (m-1)*(1/mu11_actual+bonus) is at least busy_cutoff if class 2 waits or idle_cutoff otherwise, take class 1; else take class 2 if waiting, otherwise idle. Compute residual from the service distribution conditional on duration exceeding observed age. Reconsider at each event.",
                    "Unknown finite-system dispatch convention")
            need(v["priority_class"] == 1 and policy["nonpreemptive"] is True and
                 all(fraction(policy[k]) >= 0 for k in ("idle_cutoff", "busy_cutoff","bonus")) and
                 fraction(v["switch_workload"]) >= 0, "Invalid threshold or dispatch parameter")
            grid = v["grid"]
            check_fields(grid, {"steps","spacing","boundaries","centered","upwind"})
            support(grid["boundaries"] == "mirror reflection at both endpoints",
                    "Unknown grid boundary conditions")
            need(grid["steps"] == d["steps"] and fraction(grid["spacing"]) == fraction(d["spacing"]),
                 "Grid does not match the instance")
            tables = [grid["centered"], grid["upwind"]]
        else:
            check_fields(v, {"policy", "priority_class", "nonpreemptive", "modes", "initial_mode",
                             "low_mode", "high_mode", "switching_threshold", "workload_weights",
                             "update", "dispatch", "grid_policy", "finite_policy", "sequence"})
            support(v["update"] == "after current dedicated server completion; high iff scaled workload >= threshold"
                    and v["dispatch"] == "Batch simultaneous events before review. Keep current services. Dispatch idle dedicated server first, class 1 only; flexible takes class 2 before class 1; FIFO within class; otherwise idle."
                    and v["sequence"] == "PP at every scale with workload sum_i X_i/(alpha_i sqrt(n)). The separate finite_policy is the recommended alternative at the registered scale only.",
                    "Unknown event or mode-switching convention")
            policy = v["finite_policy"]
            check_fields(policy, {"n", "nonpreemptive", "class_2_threshold", "server_order", "dispatch"})
            support(policy["dispatch"] == "Batch all simultaneous arrivals and completions. Dispatch idle servers in order, FIFO within class. If both classes wait, server 1 takes class 2 whenever at least one class 2 customer waits, else class 1. Server 2 prefers class 2. Always serve the only waiting class.",
                    "Unknown finite-system dispatch convention")
            need(policy["nonpreemptive"] is True and policy["n"] == p["n"] and
                 policy["class_2_threshold"] == 1 and policy["server_order"] == [1,2] and
                 v["priority_class"] == 2 and v["nonpreemptive"] is True and
                 [v["low_mode"],v["high_mode"]] == [0,1] and fraction(v["switching_threshold"]) >= 0,
                 "Invalid finite dispatch or threshold")
            w = v["workload_weights"]
            need(len(w) == 2 and all(close(1/(a*math.sqrt(p["n"])), x)
                  for a,x in zip(p["derived"]["alpha"], w)), "Wrong workload scale")
            for mode in v["modes"]:
                check_fields(mode, {"allocation","drift","variance","flexible_server","dedicated_server"})
            layouts = [z["allocation"] for z in v["modes"]]
            tables = [v["grid_policy"]]
        need(type(v["initial_mode"]) is int and v["initial_mode"] in (0,1)
             and len(layouts) == 2 and all(len(row)==d["steps"]+1 and
                 all(type(i) is int and i in (0,1) for i in row) for row in tables),
             "Grid actions outside the two supported service modes")
        # A mode is a static load certificate; the actual dispatch retains
        # every busy server and removes one waiting head per start, in order.
        # This gives feasible allocations by induction across event batches.
        first = p["first_order"]
        seen_servers = set()
        for h, mat in enumerate(layouts):
            need(len(mat)==2 and all(len(row)==2 for row in mat), "Expected a 2 by 2 allocation")
            x = [[fraction(z) for z in row] for row in mat]
            need(all(0<=z<=1 for row in x for z in row), "Invalid server allocation")
            for j in range(2):
                need(abs(x[0][j]+x[1][j]-1) <= Q(1,10**10), "Unbalanced server load")
                for i in range(2):
                    law = p["renewal"]["service"][i][j]
                    need(fraction(p["system_rates"]["service"][i][j]) > 0 and
                         len(law["atoms"]) == len(law["probabilities"]) and
                         all(fraction(z)>0 for z in law["atoms"]), "Unavailable service activity")
            for i in range(2):
                load = sum(fraction(first["service"][i][j])*x[i][j] for j in range(2))
                need(abs(load-fraction(first["arrival"][i])) <= Q(1,10**10), "Flow balance mismatch")
            pair = [j for j in range(2) if 0 < x[0][j] < 1]
            need(len(pair)==1 and x[v["priority_class"]-1][1-pair[0]]==0,
                 "Dedicated server/class assignment disagrees with the dispatch")
            need(pair[0] not in seen_servers, "Duplicate service mode")
            seen_servers.add(pair[0])
            # Recompute the ordered workload coefficients from the first-
            # and second-order loads. Swapping modes changes the switching rule.
            second, cv = p["second_order"], p["derived"]["squared_cv"]
            alpha = list(map(fraction, p["derived"]["alpha"]))
            drift = sum((fraction(second["arrival"][i]) -
                         sum(fraction(second["service"][i][j])*x[i][j] for j in range(2))) /
                        alpha[i] for i in range(2))
            variance = sum((fraction(first["arrival"][i])*fraction(cv["arrival"][i]) +
                            sum(fraction(first["service"][i][j])*x[i][j]*fraction(cv["service"][i][j])
                                for j in range(2))) / alpha[i]**2 for i in range(2))
            need(abs(drift-fraction(d["drifts"][h])) <= Q(1,10**10) and
                 abs(variance-fraction(d["variances"][h])) <= Q(1,10**10),
                 "Allocation does not induce the indicated workload mode")
            if not small_grid:
                mode = v["modes"][h]
                need(close(float(drift),mode["drift"]) and close(float(variance),mode["variance"]),
                     "Incorrect workload coefficients")
                need(mode["flexible_server"]==1+pair[0] and mode["dedicated_server"]==2-pair[0],
                     "Disagreement between the mode and its service support")
        return "Both nonpreemptive priority modes and the finite FIFO dispatcher; no diffusion or cost claim", None, None
    if v.get("kind") == "dedicated_servers" and v.get("rule") == "nonpreemptive_fcfs":
        v = dict(v, kind="dedicated_nonpreemptive_FCFS")
    check_fields(v, {"kind", "server_for_each_class_zero_based"}, {"rule"})
    support(v["kind"] == "dedicated_nonpreemptive_FCFS", "Expected a dedicated nonpreemptive FCFS policy")
    if "rule" in v:
        support(v["rule"] in ("nonpreemptive_fcfs",
                "For perm=[0,1] or [1,0], server perm[i] takes the oldest waiting class-i job whenever free. Post tied arrivals and departures together. Complete every started job and continue for all time."),
                "Conflicting dedicated-server rule")
    p = d["base_instance"]["parameters"]
    order = v["server_for_each_class_zero_based"]
    need(type(order) is list and all(type(j) is int for j in order) and sorted(order) == [0,1],
         "Servers must be assigned one-to-one")
    for i, j in enumerate(order):
        need(fraction(p["system_rates"]["service"][i][j]) > 0, "Unavailable service activity")
        law = p["renewal"]["service"][i][j]
        need(len(law["atoms"]) == len(law["probabilities"]) and all(fraction(x)>0 for x in law["atoms"]),
             "Invalid service-time distribution")
    return "Nonpreemptive FCFS, dedicated server eligibility and one-to-one assignment", None, None
