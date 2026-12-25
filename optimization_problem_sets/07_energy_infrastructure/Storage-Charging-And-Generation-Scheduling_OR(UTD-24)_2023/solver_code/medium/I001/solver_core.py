"""Solve the medium storage instance using exact state transitions."""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path


def solve(data):
    a, b = data["alpha"], data["beta"]
    start = data["s_0"]
    low, high = data["underline_s"], data["overline_s"]
    if not (low <= start <= high and a > 0 and b > 0
            and data["underline_p"] == data["underline_g"] == 0
            and min(a * data["overline_p"], b * data["overline_g"]) >= high - low
            and "s_T_target" not in data):
        raise ValueError("The three-state reduction does not apply.")
    # For fixed charging directions, each vertex consists of constant
    # blocks touching an energy limit or the given initial energy.
    levels = sorted({low, start, high})
    values = {start: F(0)}
    history = []
    for sell, buy in zip(data["C"], data["D"], strict=True):
        step = {}
        parents = {}
        for dst in levels:
            step[dst], parents[dst] = max(
                (v + (src - dst) * (F(sell) / b if src >= dst else F(buy) / a), src)
                for src, v in values.items()
            )
        values = step
        history.append(parents)
    if len(history) != data["T"]:
        raise ValueError("The price series must cover the horizon.")
    end = max(values, key=values.get)
    optimum = values[end]
    out = {}
    for t in range(len(history), 0, -1):
        src = history[t - 1][end]
        out[f"s_{t}"] = end
        out[f"p_{t}"] = max(F(0), (end - src) / a)
        out[f"g_{t}"] = max(F(0), (src - end) / b)
        out[f"u_{t}"] = int(end > src)
        out[f"v_{t}"] = int(end < src)
        end = src
    if end != start:
        raise ArithmeticError("Broken predecessor chain.")
    return out, optimum


def main():
    raw = Path(sys.argv[1]).read_bytes()
    data = json.loads(raw, parse_float=F)
    variables, objective = solve(data)
    answer = {
        "instance_sha256": hashlib.sha256(raw).hexdigest(),
        "decision_values": {name: float(v) for name, v in variables.items()},
        "objective_value": float(objective),
    }
    Path(sys.argv[2]).write_text(json.dumps(answer, allow_nan=False), encoding="utf-8")


if __name__ == "__main__":
    main()
