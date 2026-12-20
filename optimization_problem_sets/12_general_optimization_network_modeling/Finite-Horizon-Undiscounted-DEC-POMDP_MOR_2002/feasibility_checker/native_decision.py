"""Replay the submitted policy independently of its optimality claim."""

from fractions import Fraction as F


def evaluate(x, p):
    r = x["reward256"]
    P = x["transition64"]
    O = x["observation32"]
    start = x["start"]
    T = x["T"]
    w = p["witness"]
    action0 = w["first_joint_action"]
    # Forward trajectory mass in (last private bits, true state) independently evaluates the distributed policy.
    if (
        type(action0) is not int
        or not 0 <= action0 < 4
        or w.get("later", "each agent takes its own most recent private bit")
        != "each agent takes its own most recent private bit"
    ):
        raise ValueError("Invalid initial action or later policy")
    mass = {(action0, start): F(1)}
    v = F(0)
    for t in range(T):
        factor = F(8 + (t + x["phase"]) % 5, 8)
        new = {}
        for (a, i), pr in mass.items():
            for j in range(5):
                trans = pr * F(P[a][j], 64)
                v += factor * trans * F(r[a][i][j], 256)
                for z in range(4):
                    new[z, j] = new.get((z, j), 0) + trans * F(O[a][j][z], 32)
        mass = new
    # Unnormalized belief masses avoid the producer's normalized-posterior representation.
    weights = [[int(i == start) for i in range(5)]] + [
        [P[a][d] * O[a][d][z] for d in range(5)] for a in range(4) for z in range(4)
    ]
    rewards = [
        [sum(b[i] * P[a][d] * r[a][i][d] for i in range(5) for d in range(5)) for a in range(4)]
        for b in weights
    ]
    upper = [F(0)] * 17
    for t in reversed(range(T)):
        nxt = [
            sum(upper[1 + 4 * a + z] * sum(weights[1 + 4 * a + z]) for z in range(4)) / 2048
            for a in range(4)
        ]
        upper = [
            max(
                F(rewards[k][a] * (8 + (t + x["phase"]) % 5), 8 * 16384 * sum(b)) + nxt[a]
                for a in range(4)
            )
            for k, b in enumerate(weights)
        ]
    nc = sum(2 * 2**t for t in range(T))
    nv = 2 * nc
    valid = (
        all(q > 0 for R in O for row in R for q in row) and sum(mass.values()) == 1 and v <= upper[0]
    )
    consistent = v == F(w["expected_exact"]) and upper[0] == F(w["pooled_information_upper_exact"])
    return decision(
        float(v),
        valid,
        True if v == upper[0] else None,
        consistent,
        nv,
        nc,
        "Policy mass or pooled information bound mismatch",
    )


def decision(value, feasible, optimal, consistent, variables, constraints, violation, optimum=None):
    return dict(
        attained=value,
        feasible=bool(feasible),
        consistent=bool(consistent),
        optimal=None if optimal is None else bool(optimal),
        variables=variables,
        constraints=constraints,
        violation=violation,
        optimum=optimum,
    )
