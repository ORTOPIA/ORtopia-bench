import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import matching
    v, lo, hi, policy, proof = matching(data)
    if not lo <= v <= hi:
        raise ValueError("Original objective bound")
    return {"value": str(v), "value_decimal": float(v)}, {"feasible_policy": policy}, {}
