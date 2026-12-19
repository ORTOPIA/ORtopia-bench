"""Public feasibility checks and optional verified private scoring."""

import hashlib
import io
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def incomplete(reason, feasible=True):
    return dict(passed=None, objective=None, category="private_input_required",
                feasibility_passed=True if feasible else None,
                input_valid=True, verification_scope="public_feasibility" if feasible else "public_format",
                reason=reason)


def score(value, kind, **details):
    value = float(value)
    require(np.isfinite(value), "Nonfinite evaluation")
    return dict(passed=True, feasibility_passed=True, objective=value, objective_kind=kind,
                category="verified", verification_scope="generated_instance", **details)


def load_private(d, instance, scratch):
    if not d.get("oracle_sha256"):
        return None
    candidates = (scratch / "design-oracle.npz", instance.with_name("design-oracle.npz"))
    for path in candidates:
        if path.is_file() and not path.is_symlink():
            if path.stat().st_size > 512 * 1024**2:
                continue
            raw = path.read_bytes()
            if hashlib.sha256(raw).hexdigest() == d["oracle_sha256"]:
                with np.load(io.BytesIO(raw), allow_pickle=False) as f:
                    return dict(f)
    return None


def check(d, a, sol, instance, scratch, fresh):
    if "utility_thousandths_private" in d:
        return None
    from fractions import Fraction as F
    from special_b import _json_policy, _fields, _ints, _scalar, _grade
    p = _json_policy(sol, "policy_bytes") if "policy_bytes" in sol else sol
    _fields(p, "samples deviation_tick", "prior")
    n, T, K, B = d["item_count"], d["periods"], d["capacity"], d["contamination_budget"]
    require(0 < K < n and 0 <= B < T and F(d["declared_known_contamination_bound"]) == F(B,T),
            "Invalid menu capacity or contamination bound")
    require(len(d["revenue_thousandths"]) == n and all(0 <= x <= 1000 for x in d["revenue_thousandths"]),
            "Invalid revenue vector")
    m = _ints(p["samples"], (n,), 1, T-1)
    require(sum(map(int,m)) < T, "Exploration must leave periods for exploitation")
    _scalar(p["deviation_tick"], 1, 4095)
    oracle = load_private(d, instance, scratch) if fresh else None
    if oracle is None:
        return incomplete("The exploration policy is feasible. Private utility environments are required for the regret bound.")
    private_v = oracle["private_v"]
    require(private_v.shape == (d["environment_count"], n), "Private environment dimension mismatch")
    result = _grade(d["problem"], dict(d, utility_thousandths_private=private_v.tolist()), a, sol)
    return score(result["objective"], result["objective_kind"], objective_sense="min")
