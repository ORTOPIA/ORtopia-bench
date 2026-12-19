import json
from fractions import Fraction
from pathlib import Path
from hashlib import sha256


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def compute(path, data, case, output):
    import math
    import independent
    from model import reflection
    base_path = path.parent / "base_instance.json"
    receipt_path = path.parent / "base_reference.json"
    if sha(base_path) != data["base_sha256"] or sha(receipt_path) != data["base_receipt_sha256"]:
        raise ValueError("Base input or independent physical certificate changed")
    base = json.loads(base_path.read_bytes())
    if base != data["base_instance"]:
        raise ValueError("Base physical data mismatch")
    receipt = json.loads(receipt_path.read_bytes())
    proposal = receipt["primary_proposal"]
    verified = independent.verify(base, proposal, [])
    if verified != receipt["independent_verification"] or not verified["passed"] or verified["issues"]:
        raise ValueError("Physical certificate failed independent replay")
    lo, hi = verified["lower_bound"], verified["upper_bound"]
    if 7 == 5 and case == "small_01":
        c = data["holding_multipliers"]
        k = data["physical_clock_multiplier"]
        lo = math.nextafter(min(c) / k * lo, -math.inf)
        hi = math.nextafter(max(c) / k * hi, math.inf)
    record = {"original_optimum_interval":[lo,hi], "certified_reference_value":None, "exact_value_expression":None}
    reflection(record, data, proposal)
    value = {"interval":record["policy_cost_interval"]}
    if record["exact_value_expression"]:
        value.update(expression=record["exact_value_expression"], value_decimal=record["certified_reference_value"])
    return value, record, {}
