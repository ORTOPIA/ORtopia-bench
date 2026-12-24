import os
import sys
import time
import json
import io
import base64
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "2"

import numpy as np
import gurobipy as gp
from gurobipy import GRB


def lin(vs, cs=None):
    if cs is None:
        return gp.LinExpr([1.0] * len(vs), vs)
    return gp.LinExpr(cs, vs)


def main():
    clock = time.monotonic()
    seconds = int(os.environ["ORTOPIA_SECONDS_LEFT"])
    deadline = clock + max(2, seconds - min(17, max(3, seconds * 0.025)))

    def remaining():
        return deadline - time.monotonic()

    path = Path(sys.argv[1])
    output = Path(sys.argv[2])
    s = json.loads(path.read_text())
    with np.load(path.parent / "data.npz", allow_pickle=False) as zz:
        d = {k: zz[k] for k in zz.files}

    n, H, B = s["trips"], s["minutes"], s["sites"]
    N = range(n)
    BP = float(s["bus_power"])
    cap = float(s["battery"])
    lo = cap * float(s.get("soc_min", s.get("min_soc", 0.2)))
    hi = cap * float(s.get("soc_max", s.get("max_soc", 0.9)))
    U = hi - lo
    pvf = float(s["pvf"])
    buscost = float(s["bus_cost"])
    pvcost = float(s["pv_unit_cost"])
    bescost = float(s["bes_unit_cost"])
    ce, de = float(s["charge_eff"]), float(s["discharge_eff"])
    cpw = d["charger_power"].astype(float)
    dcw = np.minimum(cpw, BP)
    K = len(cpw)
    pvmax = np.broadcast_to(np.asarray(s["pv_max"], dtype=float), (B,))
    ebmax = np.broadcast_to(np.asarray(s["bes_max"], dtype=float), (B,))
    site = d["site"].astype(int)
    unused = sorted(set(range(B)) - set(site))
    depot = unused[-1] if unused else B - 1
    trip = d["trip"].astype(float)
    initial = trip + d["outbound"]
    endenergy = d["end_energy"].astype(float)
    arr = d["finish"][:, None] + d["transfer"]
    ai, aj = np.nonzero(arr <= d["start"][None, :])
    A = len(ai)
    ab = site[ai]
    al = np.maximum(0, arr[ai, aj]).astype(int)
    ar = np.minimum(H, d["start"][aj]).astype(int)
    gap = np.maximum(0, ar - al)
    ae = d["dead"][ai, aj].astype(float)
    ao = np.r_[0, np.cumsum(gap)].astype(int)
    ret = np.clip(d["finish"] + d["return_minutes"], 0, H).astype(int)
    jo = np.r_[0, np.cumsum(H - ret)].astype(int)
    allout = [np.flatnonzero(ai == i) for i in N]
    allin = [np.flatnonzero(aj == i) for i in N]

    # Eliminate the common reactive set point analytically. With no active
    # export, its largest value consistent with voltage at zero grid draw
    # permits the most grid draw in all three weather scenarios.
    gcap = np.broadcast_to(d["grid_cap"], (B,)).astype(float)
    load = d["load"].astype(float)
    rr = d["resistance"].astype(float)
    xx = d["reactance"].astype(float)
    qbase = .33 * load
    comp = np.zeros((B, H))
    gridlim = np.zeros((B, H))
    for b in range(B):
        ql = np.maximum(-gcap[b], -qbase[b])
        qu = np.minimum(gcap[b], d["qcap"][b] - qbase[b])
        if xx[b] > 0:
            qu = np.minimum(qu, (.05 + rr[b] * load[b]) / xx[b])
            qflow = np.maximum(ql, qu)
        else:
            qflow = ql
        comp[b] = np.clip(qflow + qbase[b], 0, d["qcap"][b])
        qflow = comp[b] - qbase[b]
        lim = np.minimum(gcap[b], gcap[b] - load[b])
        if rr[b] > 0:
            lim = np.minimum(lim, (.1 + xx[b] * qflow) / rr[b] - load[b])
        gridlim[b] = np.maximum(0, lim - 2e-8)

    best = None
    bestval = np.inf
    bestcoarse = None
    bestcoarseval = np.inf
    beststep = None

    def score(a):
        return (pvf * (buscost * np.sum(a["start"])
                       + np.sum(a["chargers"] * d["charger_cost"][None, :])
                       + pvcost * np.sum(a["pc"]) + bescost * np.sum(a["eb"]))
                + np.sum(a["grid"] * d["price"][None, None, :]) / 180.0)

    def save(a, label, step=None):
        nonlocal best, bestval, bestcoarse, bestcoarseval, beststep
        val = float(score(a))
        if not np.isfinite(val):
            return
        if step is not None and val < bestcoarseval - 1e-7:
            bestcoarse, bestcoarseval, beststep = a, val, step
        print(label, "objective", round(val, 8), "duties",
              int(a["start"].sum()), "time", round(remaining(), 1), flush=True)
        if val >= bestval - 1e-7:
            return
        best, bestval = a, val
        buf = io.BytesIO()
        np.savez_compressed(buf, **a)
        tmp = output.with_name(output.name + ".tmp")
        with tmp.open("w") as fp:
            json.dump({"npz_base64": base64.b64encode(buf.getvalue()).decode("ascii"),
                       "objective": val}, fp, separators=(",", ":"))
        os.replace(tmp, output)

    def candidates(width, seed, extra=None):
        keep = set()
        for i in N:
            for aa in (allout[i], allin[i]):
                if len(aa) == 0:
                    continue
                # Preserve short links and links with low empty-travel energy;
                # the third list supplies links with room for daytime charging.
                a = aa[np.argsort(gap[aa] + 3.8 * ae[aa], kind="stable")]
                keep.update(a[:width])
                a = aa[np.argsort(ae[aa] + .035 * gap[aa], kind="stable")]
                keep.update(a[:max(3, width // 2)])
                a = aa[np.argsort(np.abs(gap[aa] - 29) + 3.0 * ae[aa], kind="stable")]
                keep.update(a[:max(2, width // 3)])
        if seed is not None:
            keep.update(np.flatnonzero(seed["x"]))
        if extra is not None:
            keep.update(extra)
        return sorted(keep)

    # A selected arc carries the battery deficit at the end of its first
    # service. Flow conservation of deficit gives a compact, big-M-free
    # formulation of the vehicle energy propagation.
    def run(step, limit, *, fixed=None, seed=None, seedstep=None, relaxed=False,
            exact=False, width=12, neighbors=None, extra=None, focus=1,
            support=None, fixcounts=False, chargewindow=85, tag="solve"):
        avail = remaining()
        if limit < 1 or avail < 2:
            return None, None
        began = time.monotonic()
        bounds = list(range(0, H, step)) + [H]
        T = len(bounds) - 1
        lengths = np.diff(bounds)
        pv = np.stack([d["pv"][:, l:r].min(axis=1)
                       for l, r in zip(bounds[:-1], bounds[1:])], axis=1)
        gl = np.stack([gridlim[:, l:r].min(axis=1)
                       for l, r in zip(bounds[:-1], bounds[1:])], axis=1)
        pr = np.array([d["price"][l:r].sum() / 180.
                       for l, r in zip(bounds[:-1], bounds[1:])])
        chosen = np.flatnonzero(fixed).tolist() if fixed is not None else candidates(width, seed, extra)
        m = gp.Model()
        m.Params.OutputFlag = 0
        m.Params.Threads = 2
        m.Params.FeasibilityTol = 2e-8
        m.Params.IntFeasTol = 1e-8
        m.Params.NumericFocus = 1
        m.Params.MIPFocus = focus
        m.Params.MIPGap = 0.002
        if exact:
            m.Params.Method = 2
            m.Params.Crossover = 0
        if relaxed or not exact:
            m.Params.Heuristics = 0.20 if focus == 1 else 0.12
        vt = GRB.CONTINUOUS if fixed is not None else GRB.BINARY
        ontype = GRB.CONTINUOUS if relaxed else GRB.BINARY
        sx = m.addVars(N, ub=1, vtype=vt, obj=pvf * buscost)
        fx = m.addVars(N, ub=1, vtype=vt)
        x = m.addVars(chosen, ub=1, vtype=vt)
        ed = m.addVars(chosen, lb=0, ub=U)
        fd = m.addVars(N, lb=0, ub=U)
        c = {}
        for b in range(B):
            for k in range(K):
                obj = pvf * float(d["charger_cost"][k])
                ub = max(0, min(n, int(np.floor((d["installed_cap"][b]+1e-8) / cpw[k]))))
                if fixcounts:
                    value = int(support["chargers"][b, k])
                    c[b, k] = m.addVar(lb=value, ub=value, obj=obj)
                else:
                    c[b, k] = m.addVar(ub=ub, vtype=GRB.INTEGER, obj=obj)
            m.addConstr(gp.quicksum(c[b, k] * cpw[k] for k in range(K))
                        <= d["installed_cap"][b])
        inc, out = [[] for _ in N], [[] for _ in N]
        for a in chosen:
            inc[aj[a]].append(a)
            out[ai[a]].append(a)
        for i in N:
            m.addConstr(sx[i] + lin([x[a] for a in inc[i]]) == 1)
            m.addConstr(fx[i] + lin([x[a] for a in out[i]]) == 1)
            if fixed is not None:
                sx[i].LB = sx[i].UB = int(not inc[i])
                fx[i].LB = fx[i].UB = int(not out[i])
            m.addConstr(fd[i] >= (trip[i] + endenergy[i]) * fx[i])
            m.addConstr(fd[i] <= U * fx[i])
        if fixed is not None:
            for v in x.values():
                v.LB = v.UB = 1

        if neighbors is not None and seed is not None and fixed is None:
            old = [x[a] for a in chosen if seed["x"][a]]
            m.addConstr(lin(old) >= len(old) - neighbors)

        powers = [[[] for _ in range(T)] for _ in range(B)]
        fullpowers = [[[] for _ in range(T)] for _ in range(B)]
        tactive = [[[] for _ in range(T)] for _ in range(B)]
        dactive = [[[] for _ in range(T)] for _ in range(K)]
        terminal = []
        depotvars = []
        ec = {}
        for a in chosen:
            i, j, b = ai[a], aj[a], ab[a]
            if b == depot and fixed is not None and not gap[a]:
                pass
            m.addConstr(ed[a] >= trip[i] * x[a])
            m.addConstr(ed[a] <= U * x[a])
            vs, cs = [], []
            l0, r0 = al[a], ar[a]
            ts = list(range(l0 // step, min(T, (r0 + step - 1) // step))) if r0 > l0 else []
            if support is None and r0 - l0 > chargewindow and len(ts) > 2:
                # Keep a broad window, favoring long intersections, daylight
                # and both ends of the layover.
                rank = sorted(ts, key=lambda t: (
                    -float(pv[:, t].mean()) + 0.002 * min(t-ts[0], ts[-1]-t)
                    + .12 * (min(r0, bounds[t+1])-max(l0, bounds[t]) < lengths[t])))
                nt = max(3, int(np.ceil(chargewindow / step)))
                ts = sorted(set(rank[:nt]) | {ts[0], ts[-1]})
            for t in ts:
                l, r = max(l0, bounds[t]), min(r0, bounds[t + 1])
                if r <= l:
                    continue
                q0 = ao[a] + l - l0
                if support is not None and not support["ell"][q0]:
                    continue
                v = m.addVar(ub=BP)
                on = None
                if support is None:
                    on = m.addVar(ub=1, vtype=ontype)
                    m.addConstr(v <= BP * on)
                    m.addConstr(on <= x[a])
                    tactive[b][t].append(on)
                terminal.append((a, l, r, v, on))
                powers[b][t].append(v)
                if r-l == lengths[t]:
                    fullpowers[b][t].append(v)
                vs.append(v)
                cs.append((r-l) / 60.)
            ec[a] = lin(vs, cs)
            if vs:
                m.addConstr(ec[a] <= ed[a])

        for i in N:
            if fixed is not None and out[i]:
                continue
            vs, cs = [], []
            for t in range(ret[i] // step, T):
                l, r = max(ret[i], bounds[t]), bounds[t+1]
                if r <= l:
                    continue
                ons = []
                for k in range(K):
                    if c[depot, k].ub <= 0 if False else False:
                        continue
                    if d["installed_cap"][depot] + 1e-8 < cpw[k]:
                        continue
                    if support is not None and not support["dep"][jo[i] + l-ret[i], k]:
                        continue
                    p = m.addVar(ub=dcw[k])
                    on = None
                    if support is None:
                        on = m.addVar(ub=1, vtype=ontype)
                        m.addConstr(p <= dcw[k] * on)
                        dactive[k][t].append(on)
                        ons.append(on)
                    depotvars.append((i, k, l, r, p, on))
                    powers[depot][t].append(p)
                    if r-l == lengths[t]:
                        fullpowers[depot][t].append(p)
                    vs.append(p)
                    cs.append((r-l) / 60.)
                if ons:
                    m.addConstr(lin(ons) <= fx[i])
            m.addConstr(lin(vs, cs) == fd[i])
        for i in N:
            m.addConstr(lin([ed[a] for a in out[i]]) + fd[i] - endenergy[i] * fx[i]
                        == initial[i] * sx[i]
                         + gp.quicksum(ed[a] - ec[a] + (ae[a] + trip[i]) * x[a]
                                       for a in inc[i]))
        for b in range(B):
            tc = lin([c[b, k] for k in range(K)])
            tp = lin([c[b, k] for k in range(K)], cpw.tolist())
            for t in range(T):
                if tactive[b][t]:
                    m.addConstr(lin(tactive[b][t]) <= tc)
                if powers[b][t] and (b != depot or tactive[b][t]):
                    m.addConstr(lin(powers[b][t]) <= tp)
        for k in range(K):
            for t in range(T):
                if dactive[k][t]:
                    m.addConstr(lin(dactive[k][t]) <= c[depot, k])

        pc, eb, g, dr, ch, ds, soc = {}, {}, {}, {}, {}, {}, {}
        for b in range(B):
            active = any(powers[b][t] for t in range(T))
            pc[b] = m.addVar(ub=pvmax[b] if active else 0., obj=pvf*pvcost)
            eb[b] = m.addVar(ub=ebmax[b] if active else 0., obj=pvf*bescost)
            if not active:
                continue
            demand = [m.addVar(lb=0) for _ in range(T)]
            for t in range(T):
                m.addConstr(demand[t] == lin(powers[b][t]))
            for w in range(3):
                last = .5 * eb[b]
                for t in range(T):
                    k = (b, w, t)
                    g[k] = m.addVar(ub=gl[b, t], obj=float(pr[t]))
                    dr[k] = m.addVar(ub=max(0.0, pv[w, t] * pvmax[b]))
                    ch[k] = m.addVar(ub=.5 * ebmax[b])
                    ds[k] = m.addVar(ub=.5 * ebmax[b])
                    soc[k] = m.addVar(ub=.9 * ebmax[b])
                    m.addConstr(g[k] + dr[k] + ds[k] == demand[t])
                    m.addConstr(dr[k] + ch[k] <= pv[w, t] * pc[b])
                    m.addConstr(ch[k] <= .5 * eb[b])
                    m.addConstr(ds[k] <= .5 * eb[b])
                    if len(fullpowers[b][t]) != len(powers[b][t]):
                        m.addConstr(ds[k] <= lin(fullpowers[b][t]))
                    m.addConstr(soc[k] == last + lengths[t] / 60. * (ce * ch[k] - ds[k]/de))
                    m.addConstr(soc[k] <= .9 * eb[b])
                    m.addConstr(soc[k] >= .1 * eb[b])
                    last = soc[k]
                m.addConstr(last >= .5 * eb[b])

        if seed is not None and not exact:
            for a, v in x.items():
                v.Start = float(seed["x"][a])
            for i in N:
                sx[i].Start = float(seed["start"][i])
                fx[i].Start = float(seed["end"][i])
            for (b, k), v in c.items():
                v.Start = float(seed["chargers"][b, k])
            if seedstep is not None and seedstep % step == 0:
                for a, l, r, v, on in terminal:
                    h = ao[a] + l-al[a]
                    if on is not None:
                        on.Start = float(np.any(seed["ell"][h:h+r-l]))
                for i, k, l, r, v, on in depotvars:
                    h = jo[i] + l-ret[i]
                    if on is not None:
                        on.Start = float(np.any(seed["dep"][h:h+r-l, k]))
                m.Params.StartNodeLimit = 100
            else:
                m.Params.StartNodeLimit = 400

        m.update()
        left = min(remaining() - 1.0, limit - (time.monotonic() - began))
        if left < .45:
            m.dispose()
            return None, None
        m.Params.TimeLimit = left
        print(tag, "step", step, "arcs", len(chosen), "vars", m.NumVars,
              "seconds", round(left, 1), flush=True)
        m.optimize()
        if not m.SolCount:
            print(tag, "no incumbent", m.Status, flush=True)
            m.dispose()
            return None, None

        sel = np.zeros(A, dtype=bool)
        for a, v in x.items():
            sel[a] = v.X > .5
        if relaxed:
            m.dispose()
            return None, sel

        aout = dict(
            start=np.array([sx[i].X > .5 for i in N], dtype=bool),
            end=np.array([fx[i].X > .5 for i in N], dtype=bool),
            x=sel,
            ell=np.zeros(ao[-1], dtype=bool),
            p=np.zeros(ao[-1]),
            dep=np.zeros((jo[-1], K), dtype=bool),
            dp=np.zeros((jo[-1], K)),
            chargers=np.array([[int(round(c[b, k].X)) for k in range(K)] for b in range(B)],
                              dtype=np.int64),
            pc=np.array([max(0, pc[b].X) for b in range(B)]),
            eb=np.array([max(0, eb[b].X) for b in range(B)]),
            comp=comp.copy(),
        )
        q = np.full(n, hi)
        for i in N:
            q[i] -= fd[i].X - endenergy[i] * aout["end"][i]
        for a in chosen:
            if sel[a]:
                q[ai[a]] -= ed[a].X
        aout["q"] = np.clip(q, lo, hi)
        aout["qd"] = np.where(aout["end"], np.clip(q - endenergy, lo, hi), lo)
        dem = np.zeros((B, H))
        for a, l, r, v, on in terminal:
            if not sel[a] or (on is not None and on.X < .5):
                continue
            p = float(np.clip(v.X, 0, BP))
            if p <= 1e-10:
                continue
            t0 = ao[a] + l - al[a]
            aout["ell"][t0:t0+r-l] = True
            aout["p"][t0:t0+r-l] = p
            dem[ab[a], l:r] += p
        for i, k, l, r, v, on in depotvars:
            if not aout["end"][i] or (on is not None and on.X < .5):
                continue
            p = float(np.clip(v.X, 0, dcw[k]))
            if p <= 1e-10:
                continue
            t0 = jo[i] + l - ret[i]
            aout["dp"][t0:t0+r-l, k] = p
            aout["dep"][t0:t0+r-l, k] = True
            dem[depot, l:r] += p
        for name in ("grid", "direct", "ch", "dis"):
            aout[name] = np.zeros((B, 3, H))
        for k, v in dr.items():
            b, w, t = k
            l, r = bounds[t], bounds[t+1]
            arrd = dem[b, l:r]
            y = np.clip(ds[k].X, 0, arrd)
            u = max(0., ch[k].X)
            direct = np.minimum(max(0., v.X), arrd-y)
            # Remove simultaneous operation without changing the SOC
            # increment, total local supply, or grid draw.
            canceled = np.minimum(u, y / (ce * de))
            z = canceled * ce * de
            aout["ch"][b,w,l:r] = u - canceled
            aout["dis"][b,w,l:r] = np.maximum(0., y-z)
            aout["direct"][b,w,l:r] = direct+z
            aout["grid"][b,w,l:r] = np.maximum(0., arrd-y-direct)
        aout["soc"] = (aout["eb"][:, None, None] * .5
                       + np.cumsum((ce*aout["ch"]-aout["dis"]/de)/60., axis=2))
        aout["mode"] = aout["ch"] > 1e-10
        m.dispose()
        return aout, sel

    def attempt(step, limit, **kw):
        a, route = run(step, limit, **kw)
        if a is not None:
            save(a, kw.get("tag", "solve"), None if kw.get("exact") else step)
        return a, route

    budget = remaining()
    coarse = 12
    # First obtain a route using a small integer model with fractional
    # charger reservations, and repair it with actual integer reservations.
    _, r0 = attempt(coarse, min(85, max(5., .075*budget)), relaxed=True,
                    width=11, focus=1, tag="route screening")
    if r0 is not None:
        attempt(coarse, min(95, max(5., .10*remaining())),
                fixed=r0, tag="first integer schedule")
        if best is None and remaining() > 30:
            attempt(6, min(85, .12*remaining()), fixed=r0,
                    chargewindow=120, tag="fine feasibility repair")

    # Joint optimization. A usable incumbent is written before each
    # subsequent improvement stage.
    attempt(coarse, min(550, max(6., remaining() * (.34 if best is None else .24))),
            seed=bestcoarse, seedstep=beststep,
            extra=None if r0 is None else np.flatnonzero(r0),
            width=11, focus=1 if best is None else 2, tag="integrated coarse")

    if best is None and remaining() > 10:
        _, r1 = attempt(8, min(95, .20*remaining()), relaxed=True,
                        width=15, chargewindow=105, tag="second route screening")
        if r1 is not None:
            attempt(8, min(115, .28*remaining()), fixed=r1,
                    chargewindow=120, tag="second integer schedule")
        if best is None:
            attempt(8, min(280, .63*remaining()), width=15,
                    extra=None if r1 is None else np.flatnonzero(r1),
                    chargewindow=110, tag="joint feasibility")

    if best is not None and remaining() > 15:
        parent = bestcoarse
        h = beststep
        fine = max(2, h // 2)
        attempt(fine, min(150, .15*remaining()), fixed=parent["x"],
                seed=parent, seedstep=h, chargewindow=115,
                focus=1, tag="fixed-route fine schedule")
        if remaining() > 30:
            parent = bestcoarse
            h = beststep
            attempt(h, min(420, .31*remaining()), seed=parent, seedstep=h,
                    width=12, neighbors=max(10, int(parent["x"].sum())//5),
                    chargewindow=105, focus=1, tag="route neighborhood")

        if remaining() > 45:
            parent = bestcoarse
            # A coarser neighborhood can change many duties at once; its
            # route is passed back through a fine-grid scheduling solve.
            h = max(10, beststep)
            a, r2 = attempt(h, min(420, .37*remaining()), seed=parent,
                            seedstep=beststep, width=18,
                            neighbors=max(24, int(parent["x"].sum())//3),
                            chargewindow=110, focus=1, tag="wide route neighborhood")
            if a is not None and remaining() > 30:
                attempt(max(3, h//2), min(125, .24*remaining()), fixed=r2,
                        seed=a, seedstep=h, chargewindow=130, focus=1,
                        tag="reschedule alternative route")

        if remaining() > 18:
            parent = bestcoarse
            h = beststep
            attempt(max(2, h//2), min(135, .45*remaining()), fixed=parent["x"],
                    seed=parent, seedstep=h, chargewindow=130,
                    focus=2, tag="last block refinement")
        if remaining() > 8:
            parent = best
            attempt(1, min(170, remaining()-2), fixed=parent["x"],
                    support=parent, fixcounts=True, exact=True,
                    tag="minute power and investment polish")

    if best is None and remaining() > 2:
        attempt(10, remaining()-1, width=22,
                extra=None if r0 is None else np.flatnonzero(r0),
                chargewindow=145, focus=1, tag="final feasibility search")
    if best is None:
        raise RuntimeError("No feasible integer schedule found within execution budget")


if __name__ == "__main__":
    main()
