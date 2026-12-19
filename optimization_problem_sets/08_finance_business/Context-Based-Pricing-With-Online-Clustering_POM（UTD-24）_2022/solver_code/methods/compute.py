import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    import numpy as np
    from model import solve
    result, arrays = solve(data)
    p = output / (case+".npz")
    np.savez_compressed(p, **arrays)
    h = sha(p)
    return {str(r["fixed_environment"]):r["lifted_policy_revenue"] for r in result["fixed_laws"]}, {"policy_file":p.name,"policy_sha256":h}, {p.name:h}
