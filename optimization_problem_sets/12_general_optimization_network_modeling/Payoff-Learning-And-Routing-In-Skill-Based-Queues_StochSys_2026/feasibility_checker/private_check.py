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
    from fractions import Fraction as F
    if not fresh and {"unknown_line_0", "unknown_line_1"} <= set(a):
        return None
    n, h, denom = d["classes"], d["measurement_time"], d["payoff_denominator"]
    mu, eps = list(map(F, d["server_rate"])), F(d["epsilon"])
    arrivals = a["arrivals"]
    require(arrivals.shape == (n,) and np.min(arrivals) > 0, "Invalid arrival rates")
    if not fresh:
        from special_b import _json_policy, _fields, _scalar
        p = _json_policy(sol, "policy_bytes") if "policy_bytes" in sol else sol
        _fields(p, "seed observations pilot", "bin_bits dual_price")
        g = _scalar(p["seed"], 0, 2**30)
        k = _scalar(p["observations"], 1, h // 8)
        training = _scalar(p["pilot"], 8*k, h-1)
        _scalar(p.get("bin_bits", 12), 1, 12)
        _scalar(p.get("dual_price", 0), 0, denom-1)
        require(n % 6 == 0 and d["servers"] == 2 and d["start"] == "empty" and denom == 2**24,
                "Invalid queue model")
        total = int(arrivals.sum(dtype=np.int64))
        load = F(total, 2)
        require(all(load <= s - eps < s for s in mu) and sum(s-eps for s in mu) > total,
                "The assignment exceeds the workload limit")
        import math
        covered = 0
        for wt in (1, 2, 3):
            count = int(np.count_nonzero(arrivals == wt))
            require(count and count % 2 == 0 and wt * training >= 8*k, "Invalid pairing group")
            stride = (114*g + 206) % count + 1
            while math.gcd(count, stride) != 1:
                stride += 2
            # Coprime odd stride permutes the classes. The cyclic shift permutes
            # the second half separately, so every class has exactly one partner.
            covered += count
        require(covered == n, "Incomplete class coverage")
        return incomplete("Queue stability and pairing are feasible. Private line rewards are needed for the reward bound.")

    require(set(sol) == {"routing_ticks", "scale"}, "Submit integer routing_ticks and scale")
    ticks, scale = sol["routing_ticks"], sol["scale"]
    require(scale.dtype.kind in "iu" and scale.shape in ((), (1,)) and 0 < scale.item() <= 2**30, "Invalid routing scale")
    scale = int(scale.item())
    require(ticks.shape == (n, d["servers"]) and ticks.dtype.kind in "iu", "Invalid routing matrix")
    require(ticks.min() >= 0 and ticks.max() <= scale, "Invalid routing probability")
    ticks = ticks.astype("i8")
    require(np.all(ticks.sum(axis=1) == scale) and np.all(ticks[~a["skill"].astype(bool)] == 0),
            "Each routing row must allocate one unit across eligible servers")
    flows = ticks * arrivals[:, None].astype("i8")
    weights = [F(int(s), scale * d["rate_denominator"]) for s in flows.sum(axis=0)]
    require(all(lam <= m-eps < m for lam, m in zip(weights, mu)), "Unstable routing or workload violation")
    oracle = load_private(d, instance, scratch)
    if oracle is None:
        return incomplete("Routing and all server workloads are feasible. Private line rewards are needed to score.")
    lower = F(0)
    for j, (lam, m) in enumerate(zip(weights, mu)):
        reward = oracle[f"unknown_line_{j}"]
        require(reward.shape == (n,) and np.all((0 < reward) & (reward < denom)), "Invalid reward table")
        numer = sum(int(x)*int(y) for x, y in zip(flows[:,j], reward))
        rate = F(numer, scale * d["rate_denominator"] * denom)
        # For independent stationary marking of an empty M/M/1 queue, the
        # expected backlog is bounded by lam/(m-lam) at every finite time.
        lower += rate * max(F(0), 1 - 1/(h*(m-lam)))
    bound = float(lower)
    if F(bound) > lower:
        bound = np.nextafter(bound, -np.inf)
    return score(bound, "fixed_routing_reward_lower_bound", objective_sense="max")
