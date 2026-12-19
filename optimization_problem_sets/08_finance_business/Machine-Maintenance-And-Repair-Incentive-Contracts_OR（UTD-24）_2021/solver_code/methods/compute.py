import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import maintenance
    result = maintenance(data)
    return {k:r["original_feasible_value"] for k,r in result["initial_states"].items()}, {"result": result}, {}
