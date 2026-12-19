import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    import numpy as np
    from model import run_grid
    result, arrays = run_grid(data)
    p = output / (case+".npz")
    np.savez_compressed(p, **arrays)
    h = sha(p)
    return result["forward_policy_objective"], {"policy_file":p.name,"policy_sha256":h}, {p.name:h}
