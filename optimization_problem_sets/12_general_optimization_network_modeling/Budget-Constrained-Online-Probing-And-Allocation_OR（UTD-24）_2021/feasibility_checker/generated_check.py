"""Feasibility checks for freshly generated instances."""

import math, hashlib, io
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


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


def verify(d, a, s, instance, scratch):
    import probing458 as model
    levels, dim = model.layers(d)
    T, n, m = d["horizon"],d["types"],d["subtypes"]+1
    require(set(s) == {"value","online_primal","online_dual"} and s["value"].shape == (dim,) and
            s["online_primal"].shape == (T,n,m) and s["online_dual"].shape == (T,2), "Invalid value or policy shape")
    val = s["value"].astype("f8")
    require(val.min() >= -5e-5, "Negative Bellman certificate")
    for t in range(1,T+1):
        own,h,p,prev,q,r,Q = model.stage(d,a,levels,t)
        for ix,reward,terms in model.alternatives(h,p,prev,q,r,Q):
            left = np.asarray(val[own[ix]]-reward).copy()
            for nxt,weight in terms:
                use = nxt >= 0
                left[use] -= val[nxt[use]]*weight
            require(left.min() >= -5e-5, "Bellman bound violated")
    oracle = load_private(d,instance,scratch)
    if oracle is None:
        return dict(passed=None,objective=None,category="private_input_required",feasibility_passed=None,
                    verification_scope="bellman_only",reason="Private subtype paths are needed to verify the online decisions.")
    try:
        checked = model.verify(d,dict(a,online_public=oracle["online_public"],sub_trace=oracle["online_sub"]),s)
    except ArithmeticError as exc:
        raise ValueError("Invalid online market certificate") from exc
    require(checked["passed"],"Invalid probe or hire decisions")
    return result(checked["objective"],"conditional_offline_bellman_upper")
