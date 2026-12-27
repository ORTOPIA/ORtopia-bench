"""Replay the submitted policy independently of its optimality claim."""

import numpy as np


def evaluate(x, p):
    n, g, w = x["order"], x["groups"], x["block"]
    nv, nc = n * (n + 1) // 2, n + g * (w - 1)
    rng = np.random.Generator(np.random.PCG64(x["seed"]))
    m = rng.integers(1, 5 + x["offset"] % 5, (g, w), dtype=np.int64)
    edge = 2 * rng.integers(0, 2, (g, w - 1), dtype=np.int64) - 1
    cost = rng.integers(1, 50 + x["offset"], g, dtype=np.int64)
    cost *= 2 * rng.integers(0, 2, g, dtype=np.int64) - 1
    diag = rng.integers(-4, 6, (g, w), dtype=np.int64)
    code = p["witness"]["negative_group_signs_hex"]
    if not isinstance(code, str) or len(code) != 2 * ((g + 7) // 8):
        # A literal matrix declaration supplies entries independently of
        # the optional sign encoding. Only a direct contradicted measurement
        # is a rejection here. Never right/left pad ambiguous signs.
        import re
        proof = p.get("proof")
        literal = (re.match(r"^The candidate is the (\d+) by (\d+) all-ones matrix\.",proof)
                   if isinstance(proof,str) else None)
        if code in (None,"","0") and literal and tuple(map(int,literal.groups()))==(n,n):
            for i, mag in enumerate(m.flat):
                if mag != 1:
                    return decision(0,False,None,False,nv,nc,
                                    f"All-ones matrix has X[{i},{i}]=1, measured {int(mag)**2}")
        got = len(code) if isinstance(code,str) else "missing"
        raise ValueError(f"Expected {2*((g+7)//8)} hex digits for {g} group signs, got {got}")
    buf = bytes.fromhex(code)
    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8))
    if len(buf) != (g + 7) // 8 or np.any(bits[g:]):
        raise ValueError("Invalid padding in group signs")
    sign = 1 - 2 * bits[:g].astype(np.int64)
    v = m.copy()
    v[:, 0] *= sign
    s = sign.copy()
    for j in range(1, w):
        s *= edge[:, j - 1]
        v[:, j] *= s
    # A rank-one integer decision is reconstructible by X_ij=v_i v_j.
    valid = np.all(v * v == m * m) and np.all(v[:, :-1] * v[:, 1:] == m[:, :-1] * m[:, 1:] * edge)
    value = int((diag * v * v).sum() + np.sum(cost * v[:, -1] * np.roll(v[:, 0], -1)))
    a = np.abs(cost) * m[:, -1] * np.roll(m[:, 0], -1)
    base = int((diag * m * m).sum() - np.sum(a))
    sign_product = (-1 if g % 2 else 1) * int(np.prod(np.sign(cost))) * int(np.prod(edge))
    bound = base + (2 * int(min(a)) if sign_product < 0 else 0)
    return decision(
        value,
        valid,
        value == bound,
        True,
        nv,
        nc,
        "Diagonal or adjacent product constraint failed",
        bound,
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
