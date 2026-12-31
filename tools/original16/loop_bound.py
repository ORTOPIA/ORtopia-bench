"""Bounds on (14), retaining both printed m_cw denominators in (8)."""

from math import pi
import numpy as np


def harmonics(p, sign):
    L = p["L"]
    l = p["lambda"]
    r = l["rate"]
    w = 2 * pi / L
    a, b = [l[t + "_cos"] * np.exp(-2j * pi * l[t + "_phase"]) for t in ("origin", "destination")]
    c, d = l["offset_cos"], sign * l["offset_sin"]

    def I(n):
        return L / 2 if n == 0 else ((-1) ** n - 1) / (1j * w * n)

    def J(n):
        return I(n) + (c - 1j * d) / 2 * I(n + 1) + (c + 1j * d) / 2 * I(n - 1)

    F = J(0).real
    PQ = r * ((a + b) * F + a * J(-sign) + b * J(sign))
    C = r * (a * (F - J(-sign)) + b * (J(sign) - F)) / (1j * sign * w)
    mean = r * (L * L / 8 - 2 * c / (w * w) + d * L / (2 * w))
    return 2 * r * F, PQ, mean, C


def solve529(x, i, panels=1024):
    p = x["parameters"]
    L = p["L"]
    K = p["K"]
    tau = p["tau"]
    w = p["walking_speed"]
    v = p["cruise_speed"]
    money = p["value_of_time"]
    ck = p["vehicle_distance_cost"] / money
    ch = p["vehicle_time_cost"] / money
    cs = p["stop_infrastructure_cost"] / money
    ci = p["line_infrastructure_cost"] / money
    q = p["lambda"]
    lam = (
        q["rate"]
        * (1 + abs(q["origin_cos"]) + abs(q["destination_cos"]))
        * (1 + abs(q["offset_cos"]) + abs(q["offset_sin"]))
    )
    H = p["H_min"]
    N = panels
    z = np.exp(2j * pi * (np.arange(N) + 0.5) / N)
    line = []
    flow = []
    cap = []
    mass = []
    length = []
    for sign in (1, -1):
        P, a, C, b = harmonics(p, sign)
        line.append(P + np.real(a * z) - abs(a) * pi / N - 1e-8)
        flow.append(C + np.real(b * z) - abs(b) * pi / N - 1e-8)
        cap.append((K - 1e-8) / (C + abs(b) + 1e-8))
        mass.append(P)
        length.append(C)
    constant = sum(length) / v + 2 * ci
    assert q["offset_cos"] >= 0 and q["offset_sin"] >= 0 and min(line[0]) > 0 and min(line[1]) > 0
    assert min(flow[0]) > 0 and min(flow[1]) > 0 and x["line_count_values"] == [1, 2, 3, 4]

    # For fixed j=1-1/T and s, minimize each A*H+B/H independently.
    # Uniform in s, H and the continuous T domain, incl. T arbitrarily large.
    def relax(j, m, n, penalty, extraB):
        A = sum(line) / (4 * w)
        f = [1 - j * (1 - 1 / u) for u in (m, n)]
        B = cs + sum(flow) * tau * f[0]
        R = ck + ch / v
        coeff = [
            r * (0.25 + j * (u - 1) / 2) - j * extra for u, r, extra in zip((m, n), line, penalty)
        ]
        assert min(t.min() for t in coeff) > 0
        s = np.minimum(np.sqrt(B / A), (B / max(1e-16, 2 * extraB)) ** (1 / 3))
        floors = [H + tau * (u > 1) for u in (m, n)]
        for _ in range(12):
            B2 = [R + ch * tau * u / s for u in f]
            h = [np.maximum(v, np.sqrt(z / c)) for v, z, c in zip(floors, B2, coeff)]
            ratio = sum(ch * tau * u / vv for u, vv in zip(f, h))
            step = (A * s + 2 * extraB * s * s - (B + ratio) / s) / (
                A * s + 4 * extraB * s * s + (B + ratio) / s
            )
            s *= np.exp(-step)
        # Support the partially minimized convex terms in log(s) at the trial value.
        # The A*s+B/s terms have global curvature >=2 sqrt(A*B).
        B2 = [R + ch * tau * u / s for u in f]
        h = [np.maximum(v, np.sqrt(z / c)) for v, z, c in zip(floors, B2, coeff)]
        D = sum(ch * tau * u / vv for u, vv in zip(f, h))
        value = (
            A * s + B / s + extraB * s * s + sum(z / vv + c * vv for vv, z, c in zip(h, B2, coeff))
        )
        grad = A * s + 2 * extraB * s * s - (B + D) / s
        return value - grad**2 / (4 * np.sqrt(A * B))

    lam_min = q["rate"] * (1 - abs(q["origin_cos"]) - abs(q["destination_cos"]))
    certificates = []
    for m in range(1, 5):
        for n in range(1, 5):
            u = 1 - 1 / m
            w2 = 1 - 1 / n
            pen = [0, 0]
            theta = 0.67
            adjust = 0.0
            grid = 1 - np.r_[np.linspace(1, 0.2, 21), np.geomspace(0.19, 0.004, 62), 0]
            best = np.full(N, np.inf)
            for left, right in zip(grid, grid[1:]):
                if u != w2:
                    t = 0 if u > w2 else 1
                    mt, other = (m, n) if t == 0 else (n, m)
                    h0, h1 = H + tau, K / (
                        length[t] + abs(harmonics(p, 1 if t == 0 else -1)[3]) - 1e-8
                    )
                    assert h1 > h0
                    offset = other * (H + tau * (other > 1)) + tau / 3 * (
                        left / (1 - left) * (1 / m + 1 / n) + 2
                    ) * (u + w2) / abs(u - w2)
                    c = lam * 3 * v / (32 * (1 - theta)) * (u - w2) ** 2 / (u + w2)
                    y0 = c * max(0, mt * h0 - offset) ** 2
                    y1 = c * max(0, mt * h1 - offset) ** 2
                    pen[t] = (y1 - y0) / (h1 - h0)
                    adjust = pen[t] * h0 - y0
                G = p["transfer_penalty"] * (u * line[0] + w2 * line[1]) / 2 + adjust
                extraB = lam_min * (u + w2) * theta / (6 * v) * (left / (1 - left)) ** 2
                a = relax(left, m, n, pen, extraB)
                b = relax(right, m, n, pen, extraB)
                slope = (b - a) / (right - left)
                assert min(G) >= 0
                j = np.clip(-slope / np.where(G > 0, 2 * G, 1.0), left, right)
                j = np.where(G > 0, j, np.where(slope < 0, right, left))
                best = np.minimum(best, a + slope * (j - left) + G * j * j)
            certificates.append(float((constant + best.mean()) * L))
    from scipy.optimize import minimize

    def trial(z, m, n):
        s, j = z
        t = s / (1 - j)
        a, b = 1 - 1 / m, 1 - 1 / n
        f = 1 - a * j
        g = 1 - b * j
        om = 2 * pi / L
        triangle = q["rate"] * (
            t * t / 2
            + q["offset_cos"] * (1 - np.cos(om * t)) / om**2
            + q["offset_sin"] * (t / om - np.sin(om * t) / om**2)
        )
        delta = (a - b) * j * j * triangle / t
        cost = constant + sum(mass) / (4 * w) * s + (cs + tau * sum(length) * f) / s
        cost += p["transfer_penalty"] * (a * mass[0] + b * mass[1]) / 2 * j * j
        cost += (
            (a + b)
            * j
            * j
            * triangle
            / t
            * (t / (3 * v) + tau / 6 * (j / (1 - j) * (1 / m + 1 / n) + 2))
        )
        addition = lam * (a + b) * (t * j) ** 2 / 4
        hs = []
        for k, (count, factor) in enumerate(((m, f), (n, g))):
            coeff = (
                mass[k] * (0.25 + (count - 1) * j / 2) + (-1 if k == 0 else 1) * count * delta / 2
            )
            operation = ck + ch * (1 / v + tau * factor / s)
            smallest = H + tau * (count > 1)
            cap = (K - 1e-7) / (K / capacity[k] + addition)
            if cap < smallest:
                return 1e5 + 1e6 * (smallest - cap), []
            h = min(cap, max(smallest, np.sqrt(operation / max(0.0001, coeff))))
            cost += h * coeff + operation / h
            hs.append(h)
        return L * cost, hs

    capacity = cap
    value = float("inf")
    for m, n in ((1, 1), (2, 1), (3, 1), (4, 1), (4, 2)):
        for start in ([0.4, 0.85], [0.4, 0.45]):
            opt = minimize(
                lambda x: trial(x, m, n)[0],
                start,
                bounds=((0.05, 1), (0, 0.985)),
                method="Nelder-Mead",
            )
            val, head = trial(opt.x, m, n)
            if val < value and head:
                value = val
                hs = head
                s, j = opt.x
                pair = [m, n]
    assert min(hs) >= H and s / (1 - j) < L
    assert all(h >= H + tau * (count > 1) for h, count in zip(hs, pair))
    load_add = lam * sum(1 - 1 / u for u in pair) * (s * j / (1 - j)) ** 2 / 4
    loads = [h * (K / max_h + load_add) for h, max_h in zip(hs, capacity)]
    assert max(loads) < K
    low = min(certificates) - 1e-4
    assert 0 < low <= value
    return dict(
        kind="spatial_bounds_numeric",
        score=[low, value + 1e-4],
        policy=dict(lines=pair, gap=hs, spacing_constant=s, T_constant=1 / (1 - j)),
        lower_by_line_pair=certificates,
        caps=cap,
        panels=N,
        load_upper=loads,
    )
