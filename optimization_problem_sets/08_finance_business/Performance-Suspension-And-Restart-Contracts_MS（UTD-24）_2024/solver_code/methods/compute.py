import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    from model import restart
    result = restart(data)
    return result["original_feasible_payoff"], {"result": result}, {}
