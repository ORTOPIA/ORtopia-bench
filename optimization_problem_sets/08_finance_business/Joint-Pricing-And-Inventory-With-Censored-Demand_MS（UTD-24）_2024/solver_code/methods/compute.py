import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import solve17
    result = solve17(json.loads(path.read_bytes(), parse_float=Fraction))
    value = {"environments": [{"environment": row["theta"], "value": row["profit"]["fraction"], "value_decimal": row["profit"]["decimal"]} for row in result["environments"]]}
    return value, result, {}
