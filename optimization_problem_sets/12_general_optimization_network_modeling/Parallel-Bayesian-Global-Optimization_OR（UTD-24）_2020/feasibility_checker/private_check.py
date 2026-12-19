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
    require(set(sol) in ({"x"}, {"x","scale"}, {"design","scale"}), "Expected x and optional scale")
    x = sol["x"] if "x" in sol else sol["design"]
    scale = np.asarray(sol.get("scale", 1))
    require(x.shape == (d["pairs"], 2), "Invalid design shape")
    require(scale.shape in ((), (1,)) and scale.item() > 0, "Invalid scale")
    z = x.astype("f8") / float(scale.item())
    require(np.isfinite(z).all() and z.min() >= 0 and np.all(z.sum(axis=1) <= 1 + 1e-12)
            and z.sum() <= d["resource"] + (1e-9 if fresh else 1e-8), "Infeasible design")
    oracle = load_private(d, instance, scratch)
    if oracle is None:
        return incomplete("The design is feasible. Recomputing its objective requires the matching original design-oracle.npz.")
    r = oracle["residual"]
    require(r.shape == ((4 if fresh else 3), d["pairs"]), "Invalid private design field")
    if fresh:
        u, v = z.T
        total = ((a["curvature"] + oracle["curve_residual"]) @ (1 - np.cos(3*u-2*v))
                 + (a["linear"][:,0] + r[0]) @ u + (a["linear"][:,1] + r[1]) @ v
                 + u @ ((a["coupling"] + r[2])*np.roll(v,-1) + (a["cross"] + r[3])*v[a["partner"]]))
        return score(total, "terminal_design_value", objective_sense="min")
    lin = a["linear"].astype("i8") + r[:2].T
    edges = a["coupling"].astype("i8") + r[2]
    total = (lin*z).sum() + (edges*z[:,0]*np.roll(z[:,1],-1)).sum()
    return dict(passed=True, objective=float(total), category="verified", objective_kind="terminal_design_value")
