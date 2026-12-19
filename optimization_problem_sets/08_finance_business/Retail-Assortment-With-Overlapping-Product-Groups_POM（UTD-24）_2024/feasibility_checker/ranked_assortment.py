"""P0095 registered large-instance feasibility checks."""

import base64
import math
import zlib
import numpy as np

LAYOUT = "heterogeneous-overlap-v2"

def population(data):
    if data["assortment_direct_layout"] != LAYOUT or data["dimensions"]["N"] != 3:
        raise ValueError("Unsupported assortment input")
    m = data["dimensions"]["m"]
    rng = np.random.Generator(np.random.PCG64(data["seed"]))
    shelf = rng.integers(1, 9, m, dtype=np.int8)
    masks = rng.random((m, 3)) < [0.39, 0.37, 0.36]
    alpha = rng.uniform(0.10, 1.50, (m, 3))
    alpha /= alpha.sum(axis=1, keepdims=True)
    utility = alpha * rng.uniform(0.5, 2.0, (m, 1))
    price = rng.uniform(0.6, 3.0, m)
    # Sufficient statistics reproduce every SKU coefficient of the Assort-MILP:
    # a_ij = base_i / 3; b_ijk = group_value_ij * segment_return_jk.
    base = price * (0.7 + 0.05 * shelf + 0.13 * masks.sum(axis=1))
    group_value = price[:, None] * utility * rng.uniform(0.55, 1.4, (m, 3))
    returns = rng.uniform(-0.28, 0.38, (3, 3))
    den = rng.uniform(0.08, 0.31, (3, 3))
    delta = utility.sum(axis=0) / 3
    return (
        np.column_stack((base, utility, group_value)),
        np.column_stack((np.ones(m, dtype=np.int8), shelf, masks)),
        delta,
        returns,
        den,
    )

def limits(data):
    r = data["resource_limits"]
    values = [r["sku_count"], r["shelf_units"], *r["overlapping_quotas"]]
    if (
        len(values) != 5
        or any(type(v) is not int or v < 0 for v in values)
        or not (0 < values[0] <= data["dimensions"]["m"])
    ):
        raise ValueError("Invalid cardinality, shelf or overlapping resource limit")
    return np.array(values, dtype=np.int64)

def encode(x):
    return base64.b64encode(zlib.compress(np.packbits(x, bitorder="little").tobytes())).decode("ascii")

def decode(code, n):
    size = (n + 7) // 8
    if not isinstance(code, str) or len(code) > 2 * size + 1024:
        raise ValueError("Invalid selection bitset")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(base64.b64decode(code, validate=True), size + 1)
    if len(raw) != size or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError("Invalid compressed selection")
    bits = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little")
    if bits[n:].any():
        raise ValueError("Nonzero padding bits")
    return bits[:n].astype(bool)

def encoded_plan(selected, z, y):
    return {
        "selection_bits": encode(selected),
        "segment_levels": z.tolist(),
        "segment_flags": y.tolist(),
    }

def check_overlap(data, candidate):
    items, resources, delta, returns, den = population(data)
    n = len(items)
    plan = candidate["retail_plan"]
    x = decode(plan["selection_bits"], n)
    z = np.asarray(plan["segment_levels"])
    y = np.asarray(plan["segment_flags"])
    if any(
        arr.shape != (3, 3) or arr.dtype.kind not in "iuf" or not np.isfinite(arr).all()
        for arr in (z, y)
    ):
        raise ValueError("Expected finite numeric 3 by 3 segment decisions")
    if type(candidate["objective"]) not in (int, float) or not math.isfinite(candidate["objective"]):
        raise ValueError("Invalid objective")
    total = items[x].sum(axis=0)
    used = resources[x].sum(axis=0)
    denominator = 1 + np.sum(den * z)
    if denominator <= 0:
        raise ValueError("Invalid normalization")
    w = 1 / denominator
    objective = float(w * (total[0] + np.sum(total[4:, None] * returns * z)))
    residuals = {
        "resource": float(np.max(used - limits(data), initial=0)),
        "binary_flags": float(np.max(np.minimum(abs(y), abs(1 - y)))),
        "segment_domain": float(max(0.0, -z.min(), z.max() - 1)),
        "mass_balance": float(np.max(np.abs(total[1:4] / delta - z.sum(axis=1)))),
        "order": float(
            max(
                0.0,
                (y[:, 1:] - y[:, :-1]).max(),
                (y[:, :-1] - z[:, :-1]).max(),
                (z[:, 1:-1] - y[:, :-2]).max(),
            )
        ),
        "objective": abs(objective - candidate["objective"]),
    }
    invalid = [
        k
        for k, r in residuals.items()
        if r > (max(1e-7, abs(objective) * 1e-10) if k == "objective" else 1e-8)
    ]
    return {
        "passed": not invalid,
        "feasible": not any(k != "objective" for k in invalid),
        "objective_recomputed": objective,
        "residuals": residuals,
        "resource_use": used.tolist(),
        "resource_limits": limits(data).tolist(),
        "w": float(w),
        "variables": 11 * n + 28,
        "constraints": 39 * n + 60,
        "direct_variables": n,
        "method": "Check F x <= g, unscaled segment bounds, segment ordering, mass balance and normalized score; lifts are uniquely determined by the explicit bits, flags and levels.",
    }
