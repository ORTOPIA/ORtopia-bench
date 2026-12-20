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
    if fresh:
        require(set(sol) == {"mode"}, "A generated instance expects a mode identifier")
        m = sol["mode"]
        require(m.dtype.kind in "iu" and m.shape in ((), (1,)) and m.item() in (0, 1),
                "Expected mode 0 for fixed features or mode 1 for candidate prices")
        oracle = load_private(d, instance, scratch)
        if oracle is None:
            return incomplete("The selected policy mode is valid. Private contexts and streams are required for path replay.", False)
        from private_path import replay
        try:
            reward = replay(d, a["price_ends"], oracle, int(m.item()))
        except (ArithmeticError, np.linalg.LinAlgError):
            return dict(passed=None, objective=None, category="judge_error",
                        reason="The private raw covariance release or fitted likelihood could not be certified.")
        return score(reward, "realized_path_revenue", objective_sense="max", mode=int(m.item()))
    require(set(sol) == {f"depth_{i}" for i in range(6)}, "Expected exactly six elimination arrays")
    if "unknown_theta_ticks" in d:
        return None
    import private498_math as math
    from special_c import _ints
    n = d["periods"] - d["exploration_periods"]
    proof = []
    for i in range(6):
        depth = _ints(sol, f"depth_{i}", (n,), 0, 255).astype("u1", copy=False)
        require(np.all((depth == 0) | ((depth >= 5) & (depth % 2 == 1))), "Invalid cover depth")
        proof.append(depth)
    raw = [a[k] for k in math.KEYS]
    require(all(x.shape == (d["periods"],) for x in raw), "Invalid public feature table")
    # Re-evaluate every nonzero claimed elimination, including the same grouped
    # tests and fallback projection covers used by the private reward calculation.
    groups, cache = {}, {}
    for j in np.flatnonzero(np.any(proof, axis=0)):
        row = tuple(int(x[j+d["exploration_periods"]]) for x in raw)
        shift, k, b, x, y, z, w = row
        ends, features = math.rules(row)
        require(all(sum(t*t for t in v) <= 4096 for v in features), "Invalid feature radius")
        key = (shift, k, b, w)
        if key not in cache:
            cache[key] = tuple(i for i in range(7) if math.allowed(i, ends, features, d["ridge"]))
        ok = set(cache[key])
        for i, array in enumerate(proof):
            depth = int(array[j])
            if not depth:
                continue
            require(i in ok and abs(x) <= 13 and abs(y) <= 12 and abs(z) <= 11, "Ineligible elimination")
            group = (key, i)
            if group not in groups:
                groups[group] = math.group_dominates(i, ends, features, d["ridge"])
            if not groups[group]:
                math.verify_elimination(i, depth, ends, features, d)
            ok.remove(i)
        require(ok, "Eliminations leave no admissible price")
    return incomplete("All elimination proofs are feasible. The private demand parameter is required for the revenue bound.")
