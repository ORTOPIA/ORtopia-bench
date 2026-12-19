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
    require(set(s) in ({"orders"}, {"base_stock"}), "Supply one deterministic order per period or a base stock level")
    if "orders" in s:
        qty = s["orders"]
        require(qty.shape == (d["periods"],) and np.all((qty >= 0) & (qty <= d["maximum_order"])), "Order outside permitted range")
        def policy(public, time, stock, pipeline, receipt, prior_sales):
            return qty[time-1]
    else:
        target = s["base_stock"].item()
        require(target >= 0,"Negative target inventory")
        def policy(public, time, stock, pipeline, receipt, prior_sales):
            return min(public["maximum_order"], max(0., target-stock-receipt-sum(pipeline[1:])))
    oracle = load_private(d,instance,scratch)
    if oracle is None:
        return dict(passed=None,feasibility_passed=True,objective=None,category="private_input_required",
                    reason="The order policy is feasible. A private path is required for realized holding and lost-sales costs.")
    from importlib.util import spec_from_file_location, module_from_spec
    from pathlib import Path
    spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
    generator = module_from_spec(spec)
    spec.loader.exec_module(generator)
    return result(generator.replay(d,a,policy,oracle),"realized_path_cost")
