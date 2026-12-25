"""Integer-cost dynamic programming for P0057 medium I001.

The branch indicators and fuel prices specialize the dual search to this
instance. Both the primal trajectory and all four lower bounds are rebuilt.
"""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path


def solve(data):
    params = data["parameters"]
    initial = data["initial_conditions"]["initial_generation"]
    ramp = params["V_ramp"]
    quota = params["fuel_supply_Q"]
    T = len(data["sets"]["periods"])
    fields = ("minimum_up_time_L", "minimum_down_time_ell", "C_lower", "C_upper",
              "V_startup_shutdown", "startup_cost", "shutdown_cost")
    if (T != 2600 or data["sets"]["periods"] != list(range(1, T + 1))
            or data["initial_conditions"]["initial_on"] != 1 or data["period_length"] != 1
            or [params[k] for k in fields] != [2, 2, 2, 16, 5, 2, 1] or 8 * ramp <= 14):
        raise ValueError("This pricing scheme requires the medium I001 parameters.")

    # Every block of tight ramps at a vertex of the fuel relaxation
    # touches a breakpoint, an output limit or the initial generation.
    levels = sorted({x + j * ramp for x in (2, 4, 5, 8, 12, 16, initial)
                     for j in range(-8, 9) if 2 <= x + j * ramp <= 16})
    off = len(levels)
    states = levels + [F(0)]
    n = len(states)
    # The second copy of each state has just switched and must stay
    # on the same side for the following period.
    low = [i for i, x in enumerate(levels) if x <= 5]
    pred = []
    for x in levels:
        neighbors = [j for j, y in enumerate(levels) if abs(x - y) <= ramp]
        pred.append(neighbors + [n + j for j in neighbors if j in low])
    pred.append([off, off + n])
    pred.extend([off] if j in low else [] for j in range(off))
    pred.append(low)

    def integer(x):
        if int(x) != x:
            raise ValueError("The input scale exceeds the exact integer grid.")
        return int(x)

    H, W = 10**16, 10**18
    scale = 4 * W * H
    power = [integer(x * H) for x in states] * 2
    costs = []
    for i in range(T):
        t = str(i + 1)
        if params["f_t"]["breakpoints_MW"][t] != [0, 4, 8, 12, 16]:
            raise ValueError("Unexpected cost breakpoints.")
        f = [integer(z * W) for z in params["f_t"]["values"][t]]
        c = integer(params["c_t"][t] * W) * 4 * H
        price = integer(params["xi_t"][t] * W)
        row = []
        for z in power[:off]:
            j = min(3, z // (4 * H))
            row.append(c + 4 * H * f[j] + (z - 4 * H * j) * (f[j + 1] - f[j]) - 4 * price * z)
        costs.append(row + [0])

    def minimize(locks, mu, tie=1):
        fuel = integer(mu * W)
        prev = [None] * (2 * n)
        prev[levels.index(initial)] = (0, 0, levels.index(initial))
        trace = []
        extra = [4 * fuel * z + (scale * (1 + int(j % n != off)) if j >= n else 0)
                 for j, z in enumerate(power)]
        for i, row in enumerate(costs, 1):
            fixed = locks.get(i)
            step = [None] * (2 * n)
            parent = bytearray(2 * n)
            for j, incoming in enumerate(pred):
                if fixed is not None and (j % n != off) != fixed:
                    continue
                best = min((prev[k] for k in incoming if prev[k] is not None), default=None)
                if best is None:
                    continue
                step[j] = (best[0] + row[j % n] + extra[j], best[1] + tie * power[j], j)
                parent[j] = best[2]
            prev = step
            trace.append(parent)
        value, _, j = min(x for x in prev if x is not None)
        path = []
        for parent in reversed(trace):
            path.append(states[j % n])
            j = parent[j]
        return F(value, scale) - mu * quota, path[::-1]

    # These disjoint on/off branches partition every feasible schedule.
    price = F("2.39415981898912165")
    branches = [({516: 0}, price),
                ({516: 1, 2339: 1}, price + F("0.0005")),
                ({516: 1, 2339: 0, 1512: 0}, price - F("0.0008")),
                ({516: 1, 2339: 0, 1512: 1}, price - F("0.0005"))]
    lower, start = minimize(*branches[0])
    other, end = minimize(*branches[0], tie=-1)
    if (other != lower or not sum(start) <= quota <= sum(end)
            or any(bool(a) != bool(b) for a, b in zip(start, end))):
        raise ArithmeticError("Fuel interpolation is unavailable.")
    w = F(0) if sum(start) == sum(end) else (quota - sum(start)) / (sum(end) - sum(start))
    trajectory = [a + w * (b - a) for a, b in zip(start, end)]
    if sum(trajectory) != quota:
        raise ArithmeticError("Fuel sum mismatch.")
    out = {}
    obj = F(0)
    previous, locked = initial, False
    for i, z in enumerate(trajectory, 1):
        t = str(i)
        y = int(z > 0)
        up = int(y and not previous)
        down = int(not y and previous > 0)
        if ((locked and (up or down)) or not 2 * y <= z <= 16 * y
                or abs(z - previous) > (ramp if z and previous else 5)):
            raise ArithmeticError("Invalid schedule.")
        f = params["f_t"]["values"][t]
        j = min(3, int(z // 4))
        cost = f[j] + (z - 4 * j) * (f[j + 1] - f[j]) / 4
        obj += cost + params["c_t"][t] * y - params["xi_t"][t] * z + 2 * up + down
        out.update({f"x_{t}": z, f"y_{t}": y, f"u_{t}": up, f"f_cost_{t}": cost})
        previous, locked = z, bool(up or down)
    if obj != lower or any(minimize(*case)[0] < obj for case in branches[1:]):
        raise ArithmeticError("Unable to prove optimality for all branches.")
    return out, obj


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
