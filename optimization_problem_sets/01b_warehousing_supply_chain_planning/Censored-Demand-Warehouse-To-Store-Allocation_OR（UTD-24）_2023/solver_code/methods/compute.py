import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import solve15
    result = solve15(json.loads(path.read_bytes(), parse_float=Fraction))
    value = {"environments": [{"environment": row["type_at_store_index"], "value": row["cost"]["fraction"], "value_decimal": row["cost"]["decimal"]} for row in result["environments"]]}
    return value, result, {}
