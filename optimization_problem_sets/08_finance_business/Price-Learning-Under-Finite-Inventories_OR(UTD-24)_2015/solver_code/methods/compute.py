import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    import numpy as np
    from model import solve, optimize, tree
    result = solve(data)
    s,c,t = (data[k] for k in ("S","C","T"))
    _, rows, optimum, _ = optimize(s,c,t,data["design"])
    arrays = {}
    for i,(keys, actions) in enumerate(rows):
        arrays[f"keys_{i:03}"] = keys
        arrays[f"actions_{i:03}"] = actions
    p = output / "policy.npz"
    np.savez_compressed(p, **arrays)
    with np.load(p, allow_pickle=False) as stored:
        replay = [(stored[f"keys_{i:03}"],stored[f"actions_{i:03}"]) for i in range(s*t)]
    _,_,mass,value,digest,_ = tree(data, replay)
    if abs(mass-1) > 1e-10 or digest != result["raw_traversal_price_sha256"] or str(optimum) != result["finite_bayes_optimum_fraction"]:
        raise ValueError("Serialized decision table failed the forward replay")
    return result["feasible_policy_expected_revenue_enclosure"], result, {p.name:sha(p)}
