"""Standalone P0530 Bernstein certificate verifier with Arb ball arithmetic.

No optimization code, numerical derivatives or collocation values are trusted.
All JSON decimal model parameters and witness coefficients denote rationals.
"""

from fractions import Fraction as Q
import json
from flint import arb as R, arb_mat, ctx


def ball(x):
    return R(str(x))


def axis(knots, z):
    # Evaluate each open-clamped cubic B-spline by the Cox-de Boor recurrence.
    x = [Q(str(t)) for t in knots]
    assert x[0] == 0 and all(v > u for u, v in zip(x, x[1:]))
    z = Q(str(z))
    assert 0 <= z < x[-1]
    t = 3 * [x[0]] + x + 3 * [x[-1]]
    n = len(x) + 2

    def values(pos):
        a = [Q(u <= pos < v or (pos == x[-1] and u < v == pos)) for u, v in zip(t, t[1:])]
        for k in range(1, 4):
            q = [a[j] / (t[j + k] - t[j]) if t[j] < t[j + k] else Q(0) for j in range(len(a))]
            a = [(pos - t[j]) * q[j] + (t[j + k + 1] - pos) * q[j + 1] for j in range(len(q) - 1)]
        assert sum(a) == 1
        return a, [3 * (q[j] - q[j + 1]) for j in range(n)]

    data = list(map(values, x))
    matrices = [[], [], []]
    coords = []
    for j, (l, r) in enumerate(zip(x, x[1:])):
        h = r - l
        a, b = data[j]
        c, d = data[j + 1]
        controls = [
            a,
            [a1 + b1 * h / 3 for a1, b1 in zip(a, b)],
            [c1 - d1 * h / 3 for c1, d1 in zip(c, d)],
            c,
        ]
        coords.extend(ball(l + h * k / 3) for k in range(4))
        for k in range(3):
            # Differentiate in Bernstein form, then degree-elevate to three.
            cc = controls
            while len(cc) < 4:
                m = len(cc)
                cc = (
                    [cc[0]]
                    + [
                        [((m - i) * u + i * v) / m for u, v in zip(cc[i], cc[i - 1])]
                        for i in range(1, m)
                    ]
                    + [cc[-1]]
                )
            matrices[k].extend([[ball(q) for q in row] for row in cc])
            controls = [
                [(v - u) * (3 - k) / h for v, u in zip(b, a)]
                for a, b in zip(controls, controls[1:])
            ]
    return [arb_mat(m) for m in matrices], coords, arb_mat([[ball(t) for t in values(z)[0]]])


def outward(v):
    # Compute a decimal upper cover for a nonnegative defect.
    h = 10**16
    return (v.upper() * h).upper().ceil().unique_fmpz()


def check_pair(d, witness):
    p = d["parameters"]
    j = witness["j"]
    up = witness["upper"]
    assert type(up) == bool and 1 <= j < d["d"]
    sign = 1 if up else -1
    a, b = witness["knots"]
    switch = witness["switch"]
    assert 0 < switch < min(len(a), len(b)) - 1
    V = p["derived"]["covariance_matrix"]
    rate = ball(p["discount_rate"])
    w = -ball(p["derived"]["reflection_matrix"][j][0])
    assert rate > 0 and w > 0
    h0, h1 = p["holding_cost_coefficients"][0], p["holding_cost_coefficients"][j]
    c0, c1 = p["action_cost_coefficients"][0], p["action_cost_coefficients"][j]
    h0, h1, c0, c1 = ball(h0) * w, ball(h1), ball(c0) * w, ball(c1)
    assert min(h0, h1, c0, c1) > 0
    u0, u1 = ball(d["hi"][0]), ball(d["hi"][j])
    assert min(u0, u1) > 0
    xx, yy = p["initial_state"][0], p["initial_state"][j]
    (A, Ax, Axx), X, x = axis(a, xx)
    (B, By, Byy), Y, y = axis(b, yy)
    C = arb_mat([[ball(q) for q in row] for row in witness["coeff"]])
    M = A * C * B.transpose()
    Dx = Ax * C * B.transpose()
    Dy = A * C * By.transpose()
    L = (
        (Axx * C * B.transpose()) * (ball(V[0][0]) / 2)
        + (A * C * Byy.transpose()) * (ball(V[j][j]) / 2)
        + (Ax * C * By.transpose()) * ball(V[0][j])
        - M * rate
    )
    # At exit, drops in the cumulative inputs can only reduce the contents
    # compared with reflection without service. Control charges are bounded.
    terminal = (
        (
            h0 * (X[-1] + (ball(V[0][0]) / (2 * rate)).sqrt())
            + h1 * (Y[-1] + (ball(V[j][j]) / (2 * rate)).sqrt())
            + u0 * c0
            + u1 * c1
        )
        / rate
        if up
        else R(0)
    )
    vx = vy = exit_loss = err = R(0)
    for k, s in enumerate(X):
        vy = vy.max(sign * Dy[k, 0])
        for l, t in enumerate(Y):
            if k == 0:
                vx = vx.max(sign * (Dx[0, l] - w * Dy[0, l]))
            if k == len(X) - 1 or l == len(Y) - 1:
                exit_loss = exit_loss.max(sign * (terminal - M[k, l]))
            g = L[k, l] + s * h0 + t * h1
            root = u0 * (c0 - Dx[k, l])
            leaf = u1 * (c1 - Dy[k, l])
            if up:
                val = g + root * (k >= 4 * switch) + leaf * (l >= 4 * switch)
            else:
                val = -(g + root.min(R(0)) + leaf.min(R(0)))
            err = err.max(val)
    # Correct every inequality with the affine function c - sx*x - sy*y.
    # Derivative in direction (1,-w) is -sx+w*sy, and in (0,1) is -sy.
    unit = 10**16
    sy = R(outward(vy) + 1) / unit
    sx = R(outward(vx + w * sy) + 1) / unit
    const = (
        R(outward(sx * X[-1] + sy * Y[-1] + exit_loss.max((err + u0 * sx + u1 * sy) / rate)) + 1)
        / unit
    )
    slack = const - sx * X[-1] - sy * Y[-1]
    assert (
        sy > vy
        and sx - w * sy > vx
        and slack > exit_loss
        and rate * slack > err + u0 * sx + u1 * sy
    )
    value = (x * C * y.transpose())[0, 0] + sign * (const - sx * ball(xx) - sy * ball(yy))
    return value, float(const)


def verify(d, witness):
    ctx.prec = 160
    n = d["d"]
    p = d["parameters"]
    r = p["derived"]["reflection_matrix"]
    assert not any(d["lo"]) and not any(p["boundary_penalty_coefficients"])
    assert r[0][0] == 1 and sum(Q(str(row[0])) for row in r) == 0
    assert all(r[a][b] == int(a == b) for a in range(n) for b in range(1, n))
    sums = []
    loss = []
    for up in (False, True):
        group = [t for t in witness if t["upper"] == up]
        assert sorted(t["j"] for t in group) == list(range(1, n))
        if up:
            assert len({str(t["knots"][0][t["switch"]]) for t in group}) == 1
        values = [check_pair(d, t) for t in group]
        sums.append(sum(v for v, c in values))
        loss.append(sum(c for v, c in values))
    lo, hi = sums
    l = -int(outward(-lo))
    h = int(outward(hi))
    assert 0 < l <= h
    return [str(Q(k, 10**16)) for k in (l, h)], loss


def report(instance, witness):
    from common import sha

    case = json.loads(instance)
    data = case["parameters"]
    assert case["problem"] == "P0530"
    vals, pads = verify(data, json.loads(witness))
    lo, hi = map(Q, vals)
    rules = [row for row in json.loads(witness) if row["upper"]]
    rules.sort(key=lambda t: t["j"])
    levels = [rules[0]["knots"][0][rules[0]["switch"]]] + [
        row["knots"][1][row["switch"]] for row in rules
    ]
    return dict(
        problem="P0530",
        tier=case["tier"],
        kind="bernstein_hjb_certificate",
        score=[float(lo), float(hi)],
        exact=vals,
        gap_pct=float(100 * (hi - lo) / hi),
        instance_sha256=sha(instance),
        proof_sha256=sha(witness),
        correction=pads,
        policy=dict(thresholds=levels, rule="use upper service above threshold, zero below"),
    )
