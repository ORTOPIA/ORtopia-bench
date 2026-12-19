import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from dispatch_day import solve
    from dispatch_verify import verify
    old = solve(data, path.parent)
    if not verify(data, old, path.parent):
        raise ValueError("Dispatch certificate failed")
    from model import dispatch
    v, lo, hi, policy, proof = dispatch(data, old)
    if not lo <= v <= hi:
        raise ValueError("Original objective bound")
    return {"value": str(v), "value_decimal": float(v)}, {"feasible_policy": policy}, {}
