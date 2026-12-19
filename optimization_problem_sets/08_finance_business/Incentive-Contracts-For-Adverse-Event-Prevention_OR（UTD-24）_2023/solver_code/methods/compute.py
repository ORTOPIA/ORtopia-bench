import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import allocation
    result = allocation(data)
    return result["original_optimal_value"], {"result": result}, {}
