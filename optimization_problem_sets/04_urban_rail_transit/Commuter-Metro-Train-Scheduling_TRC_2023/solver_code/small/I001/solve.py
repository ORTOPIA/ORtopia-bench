"""Generate a checked timetable in the instance template format.

Usage: python solve.py instance.json solution.json
"""

import json, sys, hashlib
from pathlib import Path
from fractions import Fraction
from model import solve_algorithm


def solve(raw):
    data = json.loads(raw)
    result = solve_algorithm(data, lambda: float("inf"))
    if result is None or result["instance_sha256"] != hashlib.sha256(raw).hexdigest():
        raise ValueError("Expected the registered timetable instance")
    # A fixed section has peak speed at least its average speed.
    # For consecutive fixed sections, the emergency stop distance
    # therefore implies a necessary lower limit on integral headways.
    d = json.loads(raw, parse_float=Fraction)["completed_model"]
    sec = d["durations"]
    length = d["lengths"]
    delta = d["delta"]
    fixed = set(range(len(sec))) - {j - 1 for j in d["moving_sections"]}
    first = max(d["hmin"], max(sec[i] + delta for i in fixed))
    minimum = next(
        h
        for h in range(first, d["hmax"] + 1)
        if all(
            h - sec[i + 1] >= delta + Fraction(length[i]) / (sec[i] * d["emergency_braking"])
            for i in fixed
            if i + 1 in fixed and sec[i + 1] <= h <= sec[i + 1] + sec[i]
        )
    )
    lower = 0
    for side in d["directions"]:
        n = side["common"] + side["through"]
        lower += n * sum(sec) + n * (n - 1) // 2 * minimum
    # The public template keeps the objective under decisions only.
    if lower != result.pop("objective_value") or lower != result["decisions"]["objective"]:
        raise ArithmeticError("A gap remains in the headway lower bound")
    return result


if __name__ == "__main__":
    answer = solve(Path(sys.argv[1]).read_bytes())
    Path(sys.argv[2]).write_text(json.dumps(answer, allow_nan=False), encoding="utf8")
