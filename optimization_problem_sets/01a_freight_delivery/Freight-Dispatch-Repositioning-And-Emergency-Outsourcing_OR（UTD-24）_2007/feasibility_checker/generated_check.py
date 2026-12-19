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
    # A full ex-ante dispatch plan is evaluated with the successive observed
    # loads, carrying every loaded and empty arrival into the next epoch.
    require(set(s) == {"empty_dispatch","loaded_dispatch"}, "Submit empty_dispatch and loaded_dispatch for every period")
    empty, loaded = s["empty_dispatch"], s["loaded_dispatch"]
    n,T = d["locations"], d["periods"]
    require(empty.shape == (T,2,n,n) and loaded.shape == (T,2)+a["demand"].shape,
            "Expected time, fleet, origin, destination and (for loads) contract dimensions")
    supply = a["supply"].astype("i8")
    total = int(supply.sum())
    for x in (empty,loaded):
        require(x.dtype.kind in "iu" and x.min()>=0 and x.max()<=total, "Invalid fleet dispatch")
    oracle = load_private(d,instance,scratch)
    objective = 0.
    for t in range(T):
        trips = empty[t].astype("i8")+loaded[t].astype("i8").sum(axis=3)
        require(np.array_equal(trips.sum(axis=2),supply), "The dispatch does not conserve each fleet")
        if oracle is not None or t == 0:
            demand = a["demand"] if t==0 else oracle["demand_path"][t]
            require((loaded[t].sum(axis=0)<=demand).all(), "Shared consignment limit violated")
        supply = trips.sum(axis=1)
        objective += float((empty[t]*a["empty"]).sum() + (loaded[t]*a["loaded"]).sum())
        for fleet in range(2):
            left = supply[fleet].copy()
            for h,width in enumerate(a["width"][fleet]):
                use = np.minimum(left,width)
                objective += float(use @ a["slope"][fleet,:,h])
                left -= use
            require((left==0).all(), "Unpriced post-decision inventory")
    if oracle is None and loaded[1:].any():
        return dict(passed=None,objective=None,feasibility_passed=None,category="private_input_required",
                    reason="Fleet balance holds. The private demand path is required to check remaining consignment limits.")
    return result(objective,"realized_dispatch_and_continuation_cost")
