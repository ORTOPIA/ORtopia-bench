"""Replay the submitted policy independently of its optimality claim."""

from fractions import Fraction as F
import numpy as np


def evaluate(x, p):
    d = x["d"]
    T = x["T"]
    k = len(x["shocks"])
    pd = x["pd"]
    m = k * 256
    gamma = x["beta256"]
    E = np.asarray(x["shocks"], dtype=np.int64) * pd
    if len(E) != 2 * d or np.any(E[:d] != -E[d:]):
        return {"passed": False}
    h = np.array(x["holding"])
    c = np.array(x["intervention"])
    route = np.array(x["route"], dtype=np.int64)
    sizes = [sum(k**j for j in range(T - t)) for t in range(T + 1)]
    code = p["witness"]["policy_bits"]
    if isinstance(code, list):
        if len(code) != sizes[0] or any(type(c) is not int for c in code):
            raise ValueError("Expected one integer mask per history")
        # In this registered finite model each history selects ONE entire
        # endpoint vector. A coordinate mask is legal only if the vector
        # coincides with one of those endpoints. Do not truncate masks.
        if p["witness"].get("bit_order")=="breadth_first_coordinate_masks" or (
                isinstance(p.get("proof"),str) and
                "bit k sets coordinate k to hi instead of lo." in p["proof"]):
            if any(c<0 or c>=1<<d for c in code):
                raise ValueError("Out of range coordinate mask")
            for i,mask in enumerate(code):
                action=[x["hi" if mask & (1<<j) else "lo"][j] for j in range(d)]
                if action!=x["lo"] and action!=x["hi"]:
                    nr = d * sum(k**j for j in range(1,T+1))
                    return decision(0,False,None,False,nr+sizes[0],nr,
                                    f"Registered finite action {i}: mask {mask} selects neither endpoint vector")
            if p["witness"].get("bit_order")!="breadth_first_coordinate_masks":
                raise ValueError("Specify traversal for coordinate masks")
            def preorder(index,depth):
                yield int(code[index]!=0)
                if depth+1<T:
                    for u in range(1,k+1):
                        yield from preorder(k*index+u,depth+1)
            if any(a>=b for a,b in zip(x["lo"],x["hi"])):
                raise ValueError("Ambiguous endpoint encoding")
            code=list(preorder(0,0))
        elif any(c not in (0, 1) for c in code):
            raise ValueError("Expected one binary action per history")
        elif p["witness"].get("bit_order") != "preorder":
            raise ValueError("Explicit binary actions must identify preorder indexing")
        packed = np.packbits(np.asarray(code, dtype=np.uint8)).tobytes()
    else:
        packed = bytes.fromhex(code)
    if len(packed) != (sizes[0] + 7) // 8:
        return {"passed": False}
    b = np.unpackbits(np.frombuffer(packed, dtype=np.uint8))
    if np.any(b[sizes[0] :]):
        return {"passed": False}
    policy = b[: sizes[0]].reshape(1, -1)

    def evaluate(Z, t, rules=None):
        num = len(Z)
        if t == T:
            return (Z @ h).astype(object), True
        vals = []
        passers = []
        for j, a in enumerate([np.asarray(x["lo"]), np.asarray(x["hi"])]):
            moved = Z[:, None, :] + E - pd * a
            regulator = np.maximum(0, -moved[:, :, 0]) // pd
            if d > 1:
                moved[:, :, 1:] -= regulator[:, :, None] * route
            nxt = np.maximum(moved, 0).reshape(-1, d)
            sub, ok = evaluate(nxt, t + 1, None)
            future = sub.reshape(num, k).sum(axis=1)
            vals.append((Z @ h + pd * int(c @ a)).astype(object) * m ** (T - t) + gamma * future)
        return np.minimum(*vals), True

    # Re-evaluate just the chosen tree independently, traversing every realized physical balance.
    Z = np.array([x["initial"]], dtype=np.int64)
    numerator = 0
    for t in range(T):
        actions = np.where(policy[:, 0, None] != 0, np.asarray(x["hi"]), np.asarray(x["lo"]))
        numerator += gamma**t * (m ** (T - t)) * int(np.sum(Z @ h + pd * (actions @ c)))
        raw = Z[:, None, :] + E - pd * actions[:, None, :]
        regulator = np.maximum(-raw[:, :, 0], 0)
        if np.any(regulator % pd):
            return {"passed": False}
        raw[:, :, 1:] -= (regulator // pd)[:, :, None] * route
        Z = np.maximum(raw, 0).reshape(-1, d)
        policy = policy[:, 1:].reshape(len(Z), sizes[t + 1])
    numerator += gamma**T * int((Z @ h).sum())
    optimum = evaluate(np.array([x["initial"]]), 0)[0][0]
    exact = F(numerator, 64 * pd * 1024 * m**T)
    nr = d * sum(k**j for j in range(1, T + 1))
    nv = nr + sizes[0]
    return decision(
        float(exact),
        True,
        numerator == optimum,
        exact == F(p["witness"]["exact"]),
        nv,
        nr,
        "Invalid physical trajectory",
        float(F(optimum, 64 * pd * 1024 * m**T)),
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
