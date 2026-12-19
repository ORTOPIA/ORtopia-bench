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
    if not fresh:
        if {"passenger_time", "arrival_time", "rider", "patience", "left_patience",
            "poisson_threshold"} <= set(a):
            return None
        from special_a import _array
        _array(sol, "params", (3,), real=True)
        if "action" in sol:
            _array(sol, "action", (d["decision_nodes"],), -1, 1)
        if "lower_by_leaf" in sol:
            _array(sol, "lower_by_leaf", (d["leaf_paths"],))
        return incomplete("The private event paths are needed to verify the shared policy and leaf rewards.", False)

    n, j = d["driver_classes"], d["rider_classes"]
    require(set(sol) in ({"priority"}, {"params"}), "Submit priority or params")
    if "priority" in sol:
        p = sol["priority"]
        require(p.shape in ((j, n), (d["blocks"], j, n)), "Invalid priority shape")

        def policy(time, block, rider, counts, history):
            weights = p[rider] if p.ndim == 2 else p[block, rider]
            best = np.where(np.asarray(counts) > 0, weights, -np.inf)
            return int(best.argmax()) + 1 if best.max() > 0 else 0
    else:
        params = sol["params"]
        require(params.shape == (n+1,), "Expected one hold price per driver class and a congestion exponent")
        require(0 <= params[-1] <= 32 and params[:-1].min() >= 0, "Invalid holding parameters")

        def policy(time, block, rider, counts, history):
            queues = np.asarray(counts, dtype=float)
            value = a["weights"][rider] * np.exp(-a["pickup"][block, rider] / a["patience_mean"][block, rider])
            value -= params[:-1] * max(0., 1. - time / d["horizon"]) / (queues + 1.)**params[-1]
            best = np.where(queues > 0, value, -np.inf)
            return int(best.argmax()) + 1 if best.max() > 0 else 0
    oracle = load_private(d, instance, scratch)
    if oracle is None:
        return incomplete("The causal policy only offers available drivers. Private entropy is needed for path replay.")
    from importlib.util import spec_from_file_location, module_from_spec
    from pathlib import Path
    spec = spec_from_file_location("matching_law", Path(__file__).resolve().parents[1] / "generator.py")
    law = module_from_spec(spec)
    spec.loader.exec_module(law)
    result = law.replay(d, a, oracle["entropy"], 0, policy)
    return score(result["reward"], "realized_path_reward", objective_sense="max", replicate=0)
