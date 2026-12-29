"""P0183 24-day H001, self-contained. Needs Python 3.10+ and NumPy.
Choose supplier modes by their local discrete costs. Pack the exact-size dispatches
on two matching half-cycles and balance the phase offsets using shared capacities.
The final delivery calendar is subject to independent feasibility verification.
"""

from pathlib import Path
import numpy as np
import sys, json, hashlib, itertools, base64, io
from fractions import Fraction as Q

ins, answer = map(Path, sys.argv[1:3])
cfg = json.loads(ins.read_bytes())
assert cfg["problem"] == "P0183" and cfg["case"] == "H001" and cfg["days"] == 24
datafile = ins.with_name(cfg["data_file"])
assert hashlib.sha256(datafile.read_bytes()).hexdigest() == cfg["array_sha256"]
a = dict(np.load(datafile, allow_pickle=False))
v = a["volume"]
mass = v * a["density"]
e = v * a["packing"]
ec = e * a["empty_density"]
R = np.maximum(v / 13, mass / 15)
S = np.maximum(e / 13, ec / 15)
N = len(v)
T = 24
ks = np.array([1, *range(2, 25, 2)])
space = a["space"] * v
stores = a["warehouse"] - space @ a["safety"]
cost = a["truck_cost"]
hold = np.min(np.where(a["frequency"] <= ks[:, None, None], 24 * a["holding"], np.inf), axis=-1)
holdf = np.argmin(
    np.where(a["frequency"] <= ks[:, None, None], 24 * a["holding"], np.inf), axis=-1
)
base = hold + 1.14 * ks[:, None]


def ftl_plan():
    # m=total vehicles. qmax for m vehicles in one dispatch. Keep the maximum quantity at each (k,m).
    M = 33
    cap = np.zeros((M + 1, N))
    lbest = np.zeros((M + 1, N), np.uint8)
    for m in range(2, M + 1):
        for l in range(1, m):
            u = np.minimum(l / R, (m - l) / S)
            ind = u > cap[m]
            cap[m, ind] = u[ind]
            lbest[m, ind] = l
    dp = np.full((M + 1, N), -2.0)
    dp[0] = 0
    hist = np.zeros((M // 2 + 1, M + 1, N), np.uint8)
    best = np.full((len(ks), N), np.inf)
    for k in range(1, M // 2 + 1):
        nd = np.full_like(dp, -2.0)
        for q in range(2, M - 2 * k + 3):
            z = dp[:-q] + cap[q]
            improve = z > nd[q:] + 1e-14
            np.copyto(nd[q:], z, where=improve)
            hist[k, q:][improve] = q
        if k == 1 or k % 2 == 0:
            best[k // 2] = np.where(
                np.any(nd >= 1 - 1e-12, axis=0), np.argmax(nd >= 1 - 1e-12, 0), np.inf
            )
        dp = nd
    return best, hist, lbest


def ces_plan():
    best = np.full((len(ks), N), np.inf)
    profile = np.zeros((len(ks), N, 4), int)
    for j, k in enumerate(ks):
        for n3 in range(k + 1):
            for n2 in range(k - n3 + 1):
                n1 = k - n2 - n3
                lo = np.maximum(2 * a["density"], 0.0)
                minw = n3 * 16.4 + n2 * 7.1 + n1 * lo
                ok = (mass <= n3 * 29 + n2 * 16.4 + n1 * 7.1 + 1e-12) & (mass >= minw - 1e-12)
                if not np.any(ok):
                    continue
                src = n3 * 14.65 + n2 * 8.25 + n1 * 4.17 + k * 1.14
                for h, m in enumerate(a["frequency"]):
                    if m > k:
                        break
                    c = src + T * a["holding"][:, h]
                    yes = (
                        ok
                        & (c < best[j])
                        & (
                            mass + 1e-12
                            >= minw
                            + min(n2, max(m - n3, 0)) * np.maximum(0, mass / T - 7.1)
                            + max(0, m - n3 - n2) * np.maximum(0, mass / T - lo)
                        )
                    )
                    if m > n3 + n2:
                        yes &= mass / T <= 7.1 + 1e-12
                    best[j, yes] = c[yes]
                    profile[j, yes, :] = [n1, n2, n3, h]
    return best, profile


def ltl_plan(i, k):
    pay = a["ltl_cost"][i]
    br = (a["ltl_lo"][i] / mass[i], a["ltl_lo"][i] / ec[i])
    tau = max(1 / T, 0.75 / mass[i])

    def coef(q):
        return (
            mass[i] * pay[np.searchsorted(br[0], q + 1e-12, side="right") - 1]
            + ec[i] * pay[np.searchsorted(br[1], q + 1e-12, side="right") - 1]
        )

    q0 = np.array(sorted({tau, *[x for v in br for x in v if tau < x <= 1]}))
    cs = np.array([coef(x) for x in q0])
    best = 1e6
    plan = None
    for seq in itertools.combinations_with_replacement(range(len(q0)), k - 1):
        rem = 1 - sum(q0[j] for j in seq)
        if rem + 1e-12 < (tau if not seq else q0[seq[-1]]):
            continue
        val = rem * coef(rem) + sum(q0[j] * cs[j] for j in seq)
        if val < best - 1e-12:
            best = val
            plan = [q0[j] for j in seq] + [rem]
    return best, plan


def price():
    num, hist, lb = ftl_plan()
    cv, cp = ces_plan()
    tv = num * cost + base
    assert not np.isnan(tv).any()
    freight = tv.min(0)
    best = np.minimum(freight, cv.min(0))
    lt = np.full_like(cv, np.inf)
    qlt = {}
    low = (mass + ec) * a["ltl_cost"][:, 2]
    for i in range(N):
        for j, k in enumerate(ks):
            if base[j, i] + low[i] > best[i] + 1e-10:
                continue
            if j and base[j, i] >= base[:j, i].min():
                continue
            v1, plan = ltl_plan(i, k)
            lt[j, i] = v1 + base[j, i]
            qlt[j, i] = plan
            best[i] = min(best[i], lt[j, i])
    allcost = np.array([tv, cv, lt])
    h, j = np.unravel_index(allcost.reshape(-1, N).argmin(0), allcost.shape[:2])
    assert np.allclose(best, allcost[h, j, np.arange(N)])
    cases = []
    for i in range(N):
        m, w = h[i], j[i]
        k = int(ks[w])
        f = int(holdf[w, i])
        row = dict(i=i, mode=int(m), k=k, frequency=f, value=best[i])
        if m == 0:
            total = int(num[w, i])
            seq = []
            for days in range(k, 0, -1):
                curr = int(hist[days, total, i])
                l = int(lb[curr, i])
                seq.append([l, curr - l])
                total -= curr
            assert total == 0
            row.update(tr=seq)
        elif m == 1:
            n1, n2, n3, f = map(int, cp[w, i])
            row.update(ces=[1] * n1 + [2] * n2 + [3] * n3, frequency=f)
        else:
            row.update(q=qlt[w, i])
        cases.append(row)
    return cases


fq = lambda f: Q(float(f))


def fill(lo, hi):
    # Equally distribute a divisible total, subject to individual lower/upper quantities.
    target = Q(1)
    assert sum(lo) <= target <= sum(hi)
    if sum(lo) == 1:
        return lo
    if sum(hi) == 1:
        return hi
    for p, n in zip([Q(0)] + sorted(set(lo + hi)), sorted(set(lo + hi)) + [Q(1)]):
        h = [max(l, min(p, u)) for l, u in zip(lo, hi)]
        if sum(h) == 1:
            return h
        j = [i for i, (l, u) in enumerate(zip(lo, hi)) if l <= p < u]
        if sum(h) < 1 <= sum(h) + len(j) * (n - p):
            d = (1 - sum(h)) / len(j)
            for i in j:
                h[i] += d
            return h
    raise ValueError("Incompatible capacities")


def amounts(row):
    i = row["i"]
    mode = row["mode"]
    k = row["k"]
    f = int(a["frequency"][row["frequency"]])
    V = fq(v[i])
    M = V * fq(a["density"][i])
    E = V * fq(a["packing"][i])
    C = E * fq(a["empty_density"][i])
    tau = Q(1, T)
    if mode == 0:
        r = max(V / 13, M / 15)
        s = max(E / 13, C / 15)
        pairs = row["tr"]
        if k == 2:
            # Keep total price and balance the two sends.
            total = sum(l + e for l, e in pairs)
            win = None
            for l1 in range(1, total - 2):
                for e1 in range(1, total - l1 - 1):
                    lrem = total - l1 - e1
                    if l1 < r / 10 or e1 < s / 10:
                        continue
                    for l2 in range(1, lrem):
                        e2 = lrem - l2
                        c1 = min(l1 / r, e1 / s)
                        c2 = min(l2 / r, e2 / s)
                        if c1 + c2 >= 1 and (win is None or min(c1, c2) > win):
                            pairs = [[l1, e1], [l2, e2]]
                            win = min(c1, c2)
            row["tr"] = pairs
        ur = [min(l / r, e / s) for l, e in pairs]
        return fill([tau] * k, ur)
    if mode == 1:
        lo = [
            max(fq(a["ces_lo"][c]) / M, 2 / V, tau if j >= k - f else Q(0))
            for j, c in enumerate(row["ces"])
        ]
        hi = [fq(a["ces_hi"][c]) / M for c in row["ces"]]
        return fill(lo, hi)
    knots = sorted(
        {tau, *[fq(x) / w for x in a["ltl_lo"][i] for w in (M, C) if tau < fq(x) / w <= 1]}
    )
    q = [min(knots, key=lambda y: abs(float(y) - r)) for r in row["q"][:-1]]
    q.append(1 - sum(q))
    assert min(q) >= tau

    def band(y, w):
        return sum(w * y >= fq(r) for r in a["ltl_lo"][i]) - 1

    def val(q):
        return sum(w * y * fq(a["ltl_cost"][i, band(y, w)]) for y in q for w in (M, C))

    uniform = [Q(1, k)] * k
    if val(uniform) == val(q):
        return uniform
    return q


def cadence(q):
    k = len(q)
    h = k // 2
    if k == 1:
        return [0]
    ix = sorted(range(k), key=q.__getitem__)
    # Put similar shipments 12 days apart. Align the two corresponding days near the desired consumption.
    pairs = [ix[j : j + 2] for j in range(0, k, 2)]
    order = [*pairs[::2], *reversed(pairs[1::2])]
    total = Q(0)
    s0 = Q(0)
    s1 = Q(0)
    days = [None] * k
    prev = -1
    for j, (i, r) in enumerate(order):
        day = min(12 - h + j, max(prev + 1, round(12 * total)))
        if s0 < s1:
            i, r = r, i
        days[i] = day
        days[r] = 12 + day
        prev = day
        total += q[i] + q[r]
        s0 += q[i]
        s1 += q[r]
    return days


def allocate(cases):
    rng = np.arange(T)
    rotations = (rng[:, None] + rng) % T
    scale = space / stores[:, None]
    price = np.zeros((14, T))
    seq = sorted(range(N), key=lambda i: scale[:, i].max() / cases[i]["k"], reverse=True)
    rows = [None] * N
    for i in seq:
        row = cases[i]
        mode = row["mode"]
        q = amounts(row)
        days = np.array(cadence(q))
        qty = np.array(q, dtype=float)
        k = len(q)
        delivery = np.zeros(T)
        delivery[days] = qty
        stock = np.cumsum(delivery) - np.arange(1, T + 1) / T
        stock -= stock.min()
        dv = np.zeros((14, T))
        dv[:12, :] = scale[:, i, None] * stock
        if mode == 0:
            dv[12, days] = np.array(row["tr"])[:, 0] / cfg["entrance"]
        if mode == 1:
            dv[13, days] = 1 / cfg["ces_count"]
        if mode == 2:
            dv[12, days] = R[i] * qty / cfg["entrance"]
        score = np.einsum("jt,jdt->d", price, dv[:, rotations])
        if mode == 2 and k > 1:
            score[delivery[rotations][:, :12].sum(1) > 0.5 + 1e-13] = np.inf
        shift = int(score.argmin())
        days = (days - shift) % T
        price += dv[:, rotations[shift]]
        if mode == 2 and k > 1:
            assert sum(y for y, t in zip(q, days) if t < 12) <= Q(1, 2)
        rows[i] = dict(
            days=days.tolist(), q=[str(r) for r in q], freq=row["frequency"], kind=mode
        )
        if mode == 0:
            rows[i]["tr"] = row["tr"]
        if mode == 1:
            rows[i]["ces"] = row["ces"]
    return rows, price


def build(rows):
    shapes = dict(
        mode=(N, 3),
        p=(N, T, 3),
        q=(N, T, 3),
        single=(N,),
        freq=(N, 6),
        tick=(N, T),
        stock=(N, T + 1),
        trucks=(N, T, 2),
        zone_trucks=(T, cfg["zones"]),
    )
    out = {
        k: np.zeros(sh, dtype="f8" if k in ("q", "stock") else "i8") for k, sh in shapes.items()
    }
    for name in ("loaded", "empty", "ces"):
        n = 4 if name == "ces" else 3
        out[name + "_w"] = np.zeros((N, T, n))
        out[name + "_i"] = np.zeros((N, T, n), dtype="i8")
        out[name + "_i"][:, :, 0] = 1
    for i, row in enumerate(rows):
        days = row["days"]
        k = len(days)
        mode = row["kind"]
        q = list(map(Q, row["q"]))
        assert sum(q) == 1
        out["mode"][i, mode] = 1
        out["single"][i] = int(k == 1)
        out["p"][i, days, mode] = 1
        out["q"][i, days, mode] = q
        f = row["freq"]
        out["freq"][i, f] = 1
        tick = sorted(range(k), key=q.__getitem__, reverse=True)[: a["frequency"][f]]
        assert min(q[j] for j in tick) >= Q(1, T)
        for j in tick:
            out["tick"][i, days[j]] = 1
        if mode == 0:
            out["trucks"][i, days] = row["tr"]
        if mode == 1:
            for t, r, cls in zip(days, q, row["ces"]):
                out["ces_i"][i, t, 0] = 0
                out["ces_i"][i, t, cls] = 1
                out["ces_w"][i, t, cls] = float(r) * mass[i]
        if mode == 2:
            for key, weight in [("loaded", mass[i]), ("empty", ec[i])]:
                for t, r in zip(days, q):
                    w = weight * float(r)
                    cls = np.searchsorted(a["ltl_lo"][i], w + 1e-12, side="right") - 1
                    out[key + "_i"][i, t, 0] = 0
                    out[key + "_i"][i, t, cls] = 1
                    out[key + "_w"][i, t, cls] = w
        daily = out["q"][i].sum(1)
        z = np.cumsum(daily) - np.arange(1, T + 1) / T
        start = max(0, -min(z))
        out["stock"][i, 0] = start
        out["stock"][i, 1:] = start + z + a["safety"][i]
    for z in range(cfg["zones"]):
        mask = a["zone"] == z
        ship = out["q"][mask, :, 2]
        out["zone_trucks"][:, z] = np.ceil(
            np.maximum(v[mask] @ ship / 13, mass[mask] @ ship / 15)
        ).astype(int)
    return out


def packed(out):
    f = io.BytesIO()
    np.savez_compressed(f, **out)
    return {"npz_base64": base64.b64encode(f.getvalue()).decode("ascii")}


choices = price()
plan, checks = allocate(choices)
out = build(plan)
assert np.all(space @ out["stock"][:, 1:] <= a["warehouse"][:, None] + 1e-7)
assert out["p"][:, :, 1].sum(0).max() <= cfg["ces_count"]
assert (out["zone_trucks"].sum(1) + out["trucks"][:, :, 0].sum(0)).max() <= cfg["entrance"]
with answer.open("x", encoding="utf8") as f:
    json.dump(packed(out), f, indent=2)
