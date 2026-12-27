"""Replay the submitted policy independently of its optimality claim."""

from fractions import Fraction as F


def evaluate(x, p):
    a, k = x["actions"], x["signals"]
    d = x["states"] - 1
    noise = F(x["sensor_noise_numerator"], x["sensor_noise_denominator"])
    # Work with mass-weighted (unnormalized) costs so no posterior-division arithmetic is shared with the solver.
    rows = []
    for i in range(a + 1):
        if i == a:
            base = list(map(F, x["prior"][:-1]))
            Q = x["Q0"]
        else:
            base = [F(y) for y in x["P"][0][i][:-1]]
            den = sum(base)
            base = [b / den for b in base]
            Q = x["Q"][i]
            if any(
                F(x["P"][s][i][j]) != (1 - F(x["P"][s][i][-1])) * base[j]
                for s in range(d)
                for j in range(d)
            ):
                return {"passed": False}
        for j in range(k):
            b = [v * (noise / k + (1 - noise) * F(r[j])) for v, r in zip(base, Q)]
            cost = [sum(b[s] * F(x["cost"][s][u]) for s in range(d)) for u in range(a)]
            cont = [sum(b[s] * (1 - F(x["P"][s][u][-1])) for s in range(d)) for u in range(a)]
            rows.append((cost, cont))

    def check_policy(rule, g):
        vals = []
        ok = True
        for (cost, cont), b in zip(rows, rule, strict=True):
            if type(b) is not int or not 0 <= b < a:
                raise ValueError("Invalid policy action")
            z = [c + s * v for c, s, v in zip(cost, cont, g)]
            ok = ok and z[b] == min(z)
            vals.append(z[b])
        return ok, [sum(vals[i * k : (i + 1) * k]) for i in range(a)], sum(vals[-k:])

    witness = p["witness"]
    g = [F(0)] * a
    horizon = x["depth"]
    layers = witness["by_remaining_stages"]
    if isinstance(layers, dict):
        if set(layers) != {str(t) for t in range(1,horizon+1)}:
            raise ValueError("Policy must cover each remaining depth exactly once")
        # At full depth only the initial belief is reachable. All shorter
        # layers require one decision for every reset and observation.
        def pair(rule):
            if not isinstance(rule,dict) or set(rule) != {"reset","initial"}:
                raise ValueError("Expected reset and initial rules")
            reset, first = rule["reset"], rule["initial"]
            if not (type(reset) is list and len(reset)==a and type(first) is list and
                    all(type(y) is list and len(y)==k for y in reset+[first])):
                raise ValueError("Expected all observation actions")
            return sum(reset,[]) + first
        for t in range(1,horizon+1):
            rule = layers[str(t)]
            if isinstance(rule,dict):
                full = pair(rule)
                _, g, obj = check_policy(full, g)
            else:
                actions = rule if t==horizon else sum(rule,[])
                subset = rows[-k:] if t==horizon else rows[:-k]
                vals = []
                for (cost, cont), action in zip(subset, actions, strict=True):
                    if type(action) is not int or not 0 <= action < a:
                        raise ValueError("Invalid policy action")
                    vals.append(cost[action]+cont[action]*g[action])
                if t==horizon:
                    obj = sum(vals)
                else:
                    g = [sum(vals[i*k:(i+1)*k]) for i in range(a)]
        fixed = list(map(F, witness["infinite_reset_values"]))
        if len(fixed)!=a:
            raise ValueError("Incorrect reset dimension")
        yes,new,inf = check_policy(pair(witness["infinite_policy"]),fixed)
        nv = k * sum((k*a)**t for t in range(horizon))
        return decision(float(obj), True, None, yes and new==fixed and F(witness["finite_exact"])==obj
                        and F(witness["infinite_exact"])==inf, nv, a*nv, "Invalid reset policy")
    ok = len(witness["by_remaining_stages"]) == x["depth"]
    for rule in witness["by_remaining_stages"]:
        yes, g, obj = check_policy(rule, g)
        ok &= yes
    fixed = [F(z) for z in witness["infinite_reset_values"]]
    if len(fixed) != a:
        raise ValueError("Incorrect reset dimension")
    yes, new, inf = check_policy(witness["infinite_policy"], fixed)
    nv = k * sum((k * a) ** t for t in range(x["depth"]))
    nc = a * nv
    valid = (
        len(witness["by_remaining_stages"]) == x["depth"]
        and all(r[-1] > 0 for obs in x["Q"] for r in obs)
        and all(x["cost"][-1][u] == 0 for u in range(a))
    )
    consistent = (
        yes
        and new == fixed
        and obj == F(witness["finite_exact"])
        and inf == F(witness["infinite_exact"])
    )
    return decision(
        float(obj),
        valid,
        True if ok else None,
        consistent,
        nv,
        nc,
        "Incorrect horizon or transition data",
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
