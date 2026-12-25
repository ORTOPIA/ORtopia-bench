"""Exact single-price allocation for the medium marketing instance."""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path


def solve(data):
    people, channels, groups = data["I"], data["J"], data["K"]
    members, p = data["S_k"], data["p_i^j"]
    segment = {i: g for g in groups for i in members[g]}
    counts = {len(members[g]) for g in groups}
    if (len(counts) != 1 or set(segment) != set(people)
            or any(data["M_i"][i] != 1 for i in people)
            or data["λ_j^{k_1k_2}"]["voucher"]["B"]["C"] != 1):
        raise ValueError("The equal-size, single-offer reduction does not apply.")
    size = counts.pop()
    limit = size * data["g_j^{k_1k_2}"]["voucher"]["B"]["C"]
    sign = {"A": 0, "B": 1, "C": -1}
    # Start with the individual optimum. Each switch in B or C removes
    # one unit from the B minus C voucher imbalance at a known cost.
    x = {i: {j: F(0) for j in channels} for i in people}
    swaps = []
    excess = -limit
    for i in people:
        v = "voucher"
        j = max((j for j in channels if j != v), key=p[i].get)
        alt = max(0, p[i][j])
        use = p[i][v] > alt
        if use:
            x[i][v] = F(1)
        elif alt:
            x[i][j] = F(1)
        s = sign[segment[i]]
        excess += s * use
        if (s == 1 and use) or (s == -1 and not use):
            swaps.append((abs(p[i][v] - alt), i, j, s, alt > 0))
    price = F(0)
    for cost, i, j, s, has_alt in sorted(swaps):
        if excess <= 0:
            break
        quantity = min(F(1), excess)
        x[i]["voucher"] -= s * quantity
        if has_alt:
            x[i][j] += s * quantity
        excess -= quantity
        price = cost

    # Verify the remaining constraints and equality with the dual upper bound.
    activity = {(g, j): sum(x[i][j] for i in members[g]) for g in groups for j in channels}
    def cost(g, field):
        return sum(x[i][j] * data[field][i][j] for i in members[g] for j in channels)
    impact = {g: cost(g, "d_i^j") for g in groups}
    for g in groups:
        if not data["L_k"][g] <= cost(g, "c_i^j") <= data["U_k"][g]:
            raise ArithmeticError("Segment budget violated.")
        for j in channels:
            if not data["a_k^j"][g][j] <= activity[g, j] <= data["b_k^j"][g][j]:
                raise ArithmeticError("Channel quota violated.")
        for h in groups:
            if h == g:
                continue
            if impact[g] > data["γ^{k_1k_2}"][g][h] * impact[h] + size * data["h^{k_1k_2}"][g][h]:
                raise ArithmeticError("Impact disparity exceeded.")
            for j in channels:
                cap = (data["λ_j^{k_1k_2}"][j][g][h] * activity[h, j]
                       + size * data["g_j^{k_1k_2}"][j][g][h])
                if activity[g, j] > cap:
                    raise ArithmeticError("Channel disparity exceeded.")
    obj = sum(cost(g, "p_i^j") for g in groups)
    dual = price * limit + sum(
        max(0, max(p[i][j] - price * sign[segment[i]] * (j == "voucher") for j in channels))
        for i in people
    )
    if obj != dual:
        raise ArithmeticError("The single price did not close the duality gap.")
    return {f"x_{i}_{j}": x[i][j] for i in people for j in channels}, obj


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
