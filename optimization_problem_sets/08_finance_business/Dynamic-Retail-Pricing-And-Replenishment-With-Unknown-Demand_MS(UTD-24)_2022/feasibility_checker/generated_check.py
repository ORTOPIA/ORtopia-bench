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
    import special_a
    from fractions import Fraction as F
    oracle = load_private(d, instance, scratch)
    if oracle is None:
        require(set(s) == {"length","target","cut","prices"}, "Submit a target cycle policy")
        length = special_a._scalar(s, "length", 1, 8)
        target = special_a._array(s,"target",(2,),-2**31).tolist()
        special_a._array(s,"prices",(2,length),high=1024)
        special_a._scalar(s,"cut",-2**31)
        require(F(min(target),1024) > F(d["initial_stock"]) and
                F(max(target)-min(target),1024) < length*F(d["public_demand_range"][0]),
                "Infeasible stock targets")
        return dict(passed=None,feasibility_passed=True,objective=None,category="private_input_required",
                    reason="The cycle is feasible. Private demand primitives are needed for the profit bound.")
    denominator = int(oracle["denominator"].item())
    private = dict(d)
    private["noise_weights"] = oracle["noise_mass"].tolist()
    private["noise_halfwidth"] = str(F(int(oracle["noise_halfwidth"].item()),denominator))
    for key in ("demand_coefficients","noise_centers"):
        private[key] = [str(F(int(z),denominator)) for z in oracle[key]]
    return result(special_a._cycle(private,s)["objective"], "profit_lower_bound")
