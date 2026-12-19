import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import solve
    result = solve(data)
    value = Fraction(int(result["objective_numerator"]), int(result["objective_denominator"]))
    return {"exact": str(value), "decimal": float(value)}, result, {}
