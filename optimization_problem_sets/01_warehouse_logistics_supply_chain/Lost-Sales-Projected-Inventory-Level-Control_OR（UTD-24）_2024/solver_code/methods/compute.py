import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import solve20
    result = solve20(json.loads(path.read_bytes(), parse_float=Fraction))
    p = result["cost_interval"]
    value = {"interval_exact": [p[k]["fraction"] for k in ("lower", "upper")], "interval": [p[k]["decimal"] for k in ("lower","upper")]}
    return value, result, {}
