#!/usr/bin/env python3
import base64
import sys, os, json, math, time

SCHEMA_VERSION = "benchmark.template.v1"
PROBLEM_ID = "P0163"
INSTANCE_SHA = "6e1e02f5260126192776bc232bb16be5ff636bdd537a395fe90f4b21bf65acf4"

EPS = 1e-7
T_START = time.time()
TIME_BUDGET = float(os.environ.get("SOLVER_TIME_BUDGET", "100"))

try:
    import numpy as np
    from scipy.optimize import linear_sum_assignment
    HAVE_SCIPY = True
except Exception:  # pragma: no cover
    np = None
    HAVE_SCIPY = False


# ----------------------------------------------------------------------------- input
def _arr(x):
    if x is None:
        return []
    if isinstance(x, dict):
        for k in ("items", "data", "values", "all_items", "first_items"):
            if k in x and isinstance(x[k], list):
                return x[k]
        return [v for v in x.values() if isinstance(v, dict)]
    return list(x)


def load_raw():
    cands = []
    if len(sys.argv) > 1 and sys.argv[1] not in ("-",):
        cands.append(sys.argv[1])
    for k in ("INSTANCE_PATH", "INPUT_PATH", "INSTANCE", "INPUT_FILE", "DATA_PATH"):
        if os.environ.get(k):
            cands.append(os.environ[k])
    for f in ("instance.json", "input.json", "data.json", "selected_instance.json",
              "problem.json"):
        cands.append(f)
    for c in cands:
        if c and os.path.isfile(c):
            with open(c) as fh:
                d = json.load(fh)
            return unwrap(d)
    if not sys.stdin.isatty():
        txt = sys.stdin.read()
        if txt.strip():
            return unwrap(json.loads(txt))
    raise SystemExit("no instance found")


def unwrap(d):
    if isinstance(d, dict) and "vehicles" not in d:
        for k in ("instance", "data", "input", "problem"):
            if isinstance(d.get(k), dict) and "vehicles" in d[k]:
                return d[k]
    return d


def _num(d, keys, default=None):
    for k in keys:
        if isinstance(d, dict) and k in d and d[k] is not None:
            return d[k]
    return default


class Inst:
    def __init__(self, raw):
        self.raw = raw
        self.Hg = int(_num(raw, ["time_horizon", "horizon", "planning_horizon"], 540))
        cp = raw.get("cost_parameters", {}) or {}
        chp = raw.get("charging_parameters", {}) or {}
        self.C_lbr = float(_num(cp, ["driver_cost_per_time_unit", "labor_cost_per_time_unit", "labor_cost"], 0.0))
        self.c_energy = float(_num(cp, ["charging_cost_per_energy_unit", "energy_cost"], 1.0))
        q_glob = float(_num(chp, ["charging_rate_per_time_unit", "charging_rate", "charging_power"], 1.0))
        tou_raw = raw.get("time_of_use_factors", {}) or {}
        tou = [1.0] * (self.Hg + 2)
        if isinstance(tou_raw, dict):
            for k, v in tou_raw.items():
                try:
                    p = int(k)
                except Exception:
                    continue
                if 0 <= p < len(tou):
                    tou[p] = float(v)
        elif isinstance(tou_raw, list):
            for p, v in enumerate(tou_raw[:len(tou)]):
                tou[p] = float(v)
        self.tou = tou
        # nodes
        self.nodes = []
        self.cap = {}
        self.q = {}
        self.price = {}
        self.pref = {}
        for nd in _arr(raw.get("nodes")):
            nid = nd["id"]
            self.nodes.append(nid)
            has = nd.get("has_charging_station", True)
            c = int(_num(nd, ["num_chargers", "charger_capacity", "charging_capacity"], 0) or 0)
            self.cap[nid] = c if has else 0
            qn = _num(nd, ["charging_rate_per_time_unit", "charging_rate", "charging_power"], None)
            self.q[nid] = float(qn) if qn else q_glob
            nfac = float(_num(nd, ["price_factor", "charging_price_factor"], 1.0))
            pr = [self.c_energy * self.q[nid] * tou[p] * nfac for p in range(self.Hg + 2)]
            self.price[nid] = pr
            ps = [0.0]
            for x in pr:
                ps.append(ps[-1] + x)
            self.pref[nid] = ps
        # edges
        self.adj = {}
        self.edge = {}
        for e in _arr(raw.get("edges")):
            a, b = e["from"], e["to"]
            T = e.get("travel_time")
            if T is None:
                T = max(e.get("travel_time_loaded", 1), e.get("travel_time_empty", 1))
            T = max(1, int(round(float(T))))
            e1 = float(_num(e, ["energy_consumption_loaded", "energy_loaded"], 0.0))
            e0 = float(_num(e, ["energy_consumption_empty", "energy_empty"], e1))
            self.edge[(a, b)] = (T, e1, e0)
            self.adj.setdefault(a, []).append(b)
            for n in (a, b):
                if n not in self.cap:
                    self.nodes.append(n)
                    self.cap[n] = 0
                    self.q[n] = q_glob
                    self.price[n] = [0.0] * (self.Hg + 2)
                    self.pref[n] = [0.0] * (self.Hg + 3)
        # vehicles
        self.veh = []
        for v in _arr(raw.get("vehicles")):
            d = v.get("designated_depot") or v.get("depot") or v.get("initial_location")
            h = v.get("designated_port") or v.get("port")
            H = self.Hg
            for k in ("planning_horizon", "driver_shift_end", "horizon"):
                if v.get(k) is not None:
                    H = min(H, int(v[k]))
                    break
            self.veh.append(dict(id=v["id"], d=d, h=h, A=int(v.get("available_from", 0) or 0),
                                 B=float(v.get("battery_capacity", 1e9)),
                                 E0=float(v.get("initial_energy", 0.0)), H=H))
        # jobs (units) & products
        self.jobs = {}
        self.prod = {}
        for dm in _arr(raw.get("transport_demands") or raw.get("demands")):
            qty = int(dm.get("quantity", 1) or 0)
            if qty <= 0:
                continue
            gid = dm["id"]
            D = float(_num(dm, ["expected_delivery_time", "due_time", "due"], 1e9))
            pi = float(_num(dm, ["penalty_per_time_unit", "penalty"], 0.0))
            units = []
            for u in range(1, qty + 1):
                jid = "%s_%d" % (gid, u)
                self.jobs[jid] = dict(id=jid, o=dm["origin"], e=dm["destination"], g=gid, D=D, pi=max(0.0, pi))
                units.append(jid)
            self.prod[gid] = dict(D=D, pi=max(0.0, pi), units=units)
        self.avg_price_e = self.c_energy * (sum(tou[:self.Hg]) / max(1, self.Hg))
        self.paths = {}

    def get_paths(self, a, b):
        key = (a, b)
        if key in self.paths:
            return self.paths[key]
        res = []
        stack = [(a, [a])]
        while stack and len(res) < 200:
            n, p = stack.pop()
            if n == b:
                res.append(p)
                continue
            for m in self.adj.get(n, []):
                if m not in p:
                    stack.append((m, p + [m]))
        out = []
        for p in res:
            T = e1 = e0 = 0.0
            for i in range(len(p) - 1):
                t, x1, x0 = self.edge[(p[i], p[i + 1])]
                T += t; e1 += x1; e0 += x0
            out.append(dict(nodes=p, T=int(T), e=(e0, e1)))
        # preference lists for empty / loaded
        prefs = []
        for ld in (0, 1):
            prefs.append(sorted(out, key=lambda r: (self.C_lbr * r["T"] + self.avg_price_e * r["e"][ld], r["T"], r["e"][ld])))
        self.paths[key] = prefs
        return prefs


# ----------------------------------------------------------------------------- scheduler


def schedule(I, v, legs, occ, window=0, detail=False):
    """Earliest-time schedule of vehicle v performing legs (list of job ids / None / '*').
    Returns dict with nok (legs completed), arrs, ccum (cumulative charge cost before each leg departure),
    first_dep, labor periods, chg cost, and details when requested."""
    d, h = v["d"], v["h"]
    H = v["H"]
    B = v["B"]
    nL = len(legs)
    E = v["E0"]
    t = v["A"]
    first_dep = t
    arrs = []
    ccum = []
    kcum = []
    kk = 0
    chg_cost = 0.0
    det_legs = []
    det_chg = []
    ends = []
    for i in range(nL):
        ends.append((d, h) if i % 2 == 0 else (h, d))
    loaded = [0 if legs[i] is None else 1 for i in range(nL)]
    pre_path = None
    res = dict(nok=0, arrs=arrs, ccum=ccum, kcum=kcum, first_dep=first_dep, chg=0.0, det_legs=det_legs, det_chg=det_chg)
    for i in range(nL):
        a_n, b_n = ends[i]
        prefs = I.get_paths(a_n, b_n)[loaded[i]]
        if pre_path is not None:
            path = pre_path
        else:
            path = None
            for p in prefs:
                if p["e"][loaded[i]] <= E + EPS:
                    path = p
                    break
            if path is None:
                return res
        e_use = path["e"][loaded[i]]
        if e_use > E + EPS:
            return res
        ccum.append(chg_cost)
        kcum.append(kk)
        dep = t
        a = t + path["T"] - 1
        if a > H - 1:
            return res
        if detail:
            det_legs.append(dict(path=path["nodes"], dep=dep, arr=a, E_dep=E, E_arr=E - e_use, loaded=loaded[i]))
        E -= e_use
        if E < 0:
            E = 0.0 if E > -EPS else E
        arrs.append(a)
        res["nok"] = i + 1
        if i == nL - 1:
            break
        # charging decision at node b_n before leg i+1
        n = b_n
        nprefs = I.get_paths(*ends[i + 1])[loaded[i + 1]]
        best = None
        qn = I.q[n]
        for p in nprefs:
            need = p["e"][loaded[i + 1]]
            # look ahead over nodes without chargers
            j = i + 1
            nxt_node = ends[j][1]
            while j + 1 < nL and I.cap.get(nxt_node, 0) <= 0:
                j += 1
                need += min(pp["e"][loaded[j]] for pp in I.get_paths(*ends[j])[loaded[j]])
                nxt_node = ends[j][1]
            if need > B + EPS:
                continue
            if E + EPS >= need:
                k = 0
            else:
                if I.cap.get(n, 0) <= 0:
                    continue
                k = int(math.ceil((need - E) / qn - 1e-9))
                if E + k * qn > B + EPS:
                    continue
            best = (p, k)
            break
        if best is None:
            return res
        p, k = best
        pre_path = p
        s0 = a + 1
        if k == 0:
            t = s0
            continue
        cap = I.cap[n]
        on = occ[n]
        pref = I.pref[n]
        latest_s = H - 1 - k - p["T"] + 1  # departure s+k, arrival s+k+T-1 <= H-1
        # later-job tardiness estimate for delay costing
        later = []
        if window > 0:
            tt = s0 + k
            for j in range(i + 1, nL):
                tt += I.get_paths(*ends[j])[loaded[j]][0]["T"]
                jb = legs[j]
                if jb is not None and jb in I.jobs:
                    later.append((tt - 1, I.jobs[jb]["D"], I.jobs[jb]["pi"]))
        bs = None
        bc = None
        s = s0
        Hocc = len(on)
        while s <= latest_s:
            if s + k > Hocc:
                break
            okk = True
            for pp in range(s, s + k):
                if on[pp] >= cap:
                    okk = False
                    s = pp + 1
                    break
            if not okk:
                continue
            dl = s - s0
            c = pref[s + k] - pref[s] + I.C_lbr * dl
            for (ea, D, pi) in later:
                c += pi * (max(0.0, ea + dl - D) - max(0.0, ea - D))
            if bc is None or c < bc - 1e-9:
                bc, bs = c, s
            if dl >= window:
                break
            s += 1
        if bs is None:
            return res
        s = bs
        cc = pref[s + k] - pref[s]
        chg_cost += cc
        if detail:
            det_chg.append(dict(node=n, s=s, f=s + k, E0=E, E1=E + k * qn, after_leg=i))
        E += k * qn
        kk += k
        t = s + k
    res["chg"] = chg_cost
    res["final_arr"] = arrs[-1] if arrs else None
    return res


def reserve(I, occ, sres, sign=1):
    for c in sres["det_chg"]:
        on = occ[c["node"]]
        for p in range(c["s"], c["f"]):
            on[p] += sign


# ----------------------------------------------------------------------------- solution container
class Sol:
    def __init__(self, I):
        self.I = I
        self.legs = {}   # vehicle index -> list of legs
        self.sres = {}   # vehicle index -> schedule result (detail)
        self.occ = {n: [0] * (I.Hg + 2) for n in I.nodes}

    def copy(self):
        s = Sol(self.I)
        s.legs = {k: list(v) for k, v in self.legs.items()}
        s.sres = dict(self.sres)
        s.occ = {n: list(v) for n, v in self.occ.items()}
        return s

    def cost(self):
        I = self.I
        lab = 0.0
        chg = 0.0
        arr = {}
        for vi, r in self.sres.items():
            lg = self.legs[vi]
            if not lg:
                continue
            lab += I.C_lbr * (r["arrs"][-1] - r["first_dep"])
            chg += r["chg"]
            for i, j in enumerate(lg):
                if j is not None:
                    arr[j] = r["arrs"][i]
        tard = 0.0
        missing = 0
        for g, P in I.prod.items():
            u = None
            for j in P["units"]:
                if j in arr:
                    u = arr[j] if u is None else max(u, arr[j])
                else:
                    missing += 1
            if u is not None:
                tard += P["pi"] * max(0.0, u - P["D"])
        return lab + chg + tard, dict(labor=lab, charge=chg, tard=tard, missing=missing)


def group_vehicles(I):
    groups = {}
    for vi, v in enumerate(I.veh):
        groups.setdefault((v["d"], v["h"]), []).append(vi)
    return groups


def job_groups(I):
    out = {}
    for jid, j in I.jobs.items():
        out.setdefault((j["o"], j["e"]), []).append(jid)
    return out


# ----------------------------------------------------------------------------- slot-based assignment
def lsa(cost):
    if HAVE_SCIPY:
        r, c = linear_sum_assignment(cost)
        return list(zip(r.tolist(), c.tolist()))
    # greedy fallback
    nr = len(cost); nc = len(cost[0]) if nr else 0
    pairs = []
    used = set()
    order = sorted(range(nc), key=lambda j: min(cost[i][j] for i in range(nr)))
    for j in order:
        bi = None
        for i in range(nr):
            if i in used:
                continue
            if bi is None or cost[i][j] < cost[bi][j]:
                bi = i
        if bi is not None:
            used.add(bi); pairs.append((bi, j))
    return pairs


BIG = 1e9


def build_assignment(I, occ_est=None, window=0, rcap_mult=4, lam=0.0):
    """Returns legs dict vi -> list of legs, and list of unassigned jobs."""
    vgroups = group_vehicles(I)
    jgroups = job_groups(I)
    legs_out = {}
    unassigned = []
    handled = set()
    for (d, h), vis in vgroups.items():
        outj = jgroups.get((d, h), []) if d != h else []
        inj = jgroups.get((h, d), []) if d != h else []
        handled.add((d, h)); handled.add((h, d))
        cols = outj + inj
        if not cols:
            continue
        nO = len(outj)
        both = bool(outj) and bool(inj)
        per_v = max(1, int(math.ceil(len(cols) / max(1, len(vis)))))
        Rcap = max(2, min(60, rcap_mult * per_v + 1))
        while Rcap > 2 and len(vis) * Rcap * (2 if both else 1) > 14000:
            Rcap -= 1
        rows = []  # (vi, leg index, base cost, arrival)
        for vi in vis:
            v = I.veh[vi]
            minE1 = min(p["e"][1] for p in I.get_paths(d, h)[1]) if outj else 0
            lg = []
            for r in range(Rcap):
                lg.append("*" if outj else None)
                lg.append("*" if inj else None)
            if outj and v["E0"] + EPS < minE1:
                lg[0] = None
            occ = occ_est if occ_est is not None else EMPTY_OCC(I)
            sr = schedule(I, v, lg, occ, window=window)
            nok = sr["nok"]
            arrs = sr["arrs"]
            ccum = sr["ccum"] + [sr["chg"]]
            for r in range(Rcap):
                io, ir = 2 * r, 2 * r + 1
                if ir >= nok:
                    break
                prev = sr["first_dep"] if r == 0 else arrs[ir - 2]
                lab = I.C_lbr * (arrs[ir] - prev)
                ch = (ccum[ir + 1] if ir + 1 < len(ccum) else sr["chg"]) - ccum[io]
                ch = (ccum[ir] - ccum[io])  # charges at the port inside round trip r
                if r > 0:
                    ch += ccum[io] - ccum[io - 1]  # depot charge before r
                kc = sr["kcum"]
                nk = kc[ir] - kc[io] + ((kc[io] - kc[io - 1]) if r > 0 else 0)
                base = lab + ch + lam * nk
                if both:
                    base *= 0.5
                if lg[io] == "*":
                    rows.append((vi, io, base, arrs[io], 0))
                if lg[ir] == "*":
                    rows.append((vi, ir, base, arrs[ir], 1))
        if not rows:
            unassigned += cols
            continue
        # cost matrix
        nr, nc = len(rows), len(cols)
        if HAVE_SCIPY:
            base = np.array([r[2] for r in rows])
            arr = np.array([r[3] for r in rows], dtype=float)
            typ = np.array([r[4] for r in rows])
            D = np.array([I.jobs[j]["D"] for j in cols])
            pi = np.array([I.jobs[j]["pi"] for j in cols])
            ctyp = np.array([0] * nO + [1] * (nc - nO))
            C = base[:, None] + pi[None, :] * np.maximum(0.0, arr[:, None] - D[None, :])
            C[typ[:, None] != ctyp[None, :]] = BIG
            if nr < nc:
                C = np.vstack([C, np.full((nc - nr, nc), BIG * 10)])
        else:
            C = []
            for r in rows:
                rowc = []
                for ci, j in enumerate(cols):
                    jt = 0 if ci < nO else 1
                    if jt != r[4]:
                        rowc.append(BIG)
                    else:
                        rowc.append(r[2] + I.jobs[j]["pi"] * max(0.0, r[3] - I.jobs[j]["D"]))
                C.append(rowc)
            for _ in range(nc - nr):
                C.append([BIG * 10] * nc)
        pairs = lsa(C)
        chosen = {}
        got = set()
        for ri, ci in pairs:
            if ri >= nr or C[ri][ci] >= BIG:
                continue
            vi, li = rows[ri][0], rows[ri][1]
            chosen.setdefault(vi, {})[li] = cols[ci]
            got.add(ci)
        for ci in range(nc):
            if ci not in got:
                unassigned.append(cols[ci])
        for vi, m in chosen.items():
            rts = sorted(set(li // 2 for li in m))
            lg = []
            for r in rts:
                lg.append(m.get(2 * r))
                lg.append(m.get(2 * r + 1))
            legs_out[vi] = lg
    for key, js in jgroups.items():
        if key not in handled:
            unassigned += js
    return legs_out, unassigned


_EMPTY = {}


def EMPTY_OCC(I):
    if "o" not in _EMPTY:
        _EMPTY["o"] = {n: [0] * (I.Hg + 2) for n in I.nodes}
    return _EMPTY["o"]


def realize(I, legs_map, unassigned, window=12, order=None):
    """Schedule vehicles sequentially with charger contention."""
    sol = Sol(I)
    vis = list(legs_map.keys())
    if order is None:
        vis.sort(key=lambda vi: (I.veh[vi]["A"], -len(legs_map[vi])))
    else:
        vis = order
    pool = list(unassigned)
    for vi in vis:
        lg = legs_map[vi]
        if not lg:
            continue
        v = I.veh[vi]
        sr = schedule(I, v, lg, sol.occ, window=window, detail=True)
        nok = sr["nok"]
        if nok < len(lg):
            # truncate to completed full round trips
            keep = (nok // 2) * 2
            for j in lg[keep:]:
                if j is not None:
                    pool.append(j)
            lg = lg[:keep]
            while lg and lg[-1] is None and lg[-2] is None:
                lg = lg[:-2]
            if not lg:
                continue
            sr = schedule(I, v, lg, sol.occ, window=window, detail=True)
            if sr["nok"] < len(lg):
                for j in lg:
                    if j is not None:
                        pool.append(j)
                continue
        sol.legs[vi] = lg
        sol.sres[vi] = sr
        reserve(I, sol.occ, sr, 1)
    for j in pool:
        insert_job(I, sol, j, window)
    return sol


def insert_job(I, sol, jid, window=12):
    """Cheapest insertion of a job into some vehicle (fill empty leg or append round trip)."""
    J = I.jobs[jid]
    best = None
    for vi, v in enumerate(I.veh):
        if (v["d"], v["h"]) == (J["o"], J["e"]):
            li_type = 0
        elif (v["h"], v["d"]) == (J["o"], J["e"]):
            li_type = 1
        else:
            continue
        cur = sol.legs.get(vi, [])
        options = []
        for li in range(li_type, len(cur), 2):
            if cur[li] is None:
                nl = list(cur); nl[li] = jid
                options.append(nl)
        nl = list(cur) + ([jid, None] if li_type == 0 else [None, jid])
        options.append(nl)
        old = sol.sres.get(vi)
        if old is not None:
            reserve(I, sol.occ, old, -1)
        oldc = vehicle_cost(I, cur, old) if old else 0.0
        for nl in options:
            sr = schedule(I, v, nl, sol.occ, window=window, detail=True)
            if sr["nok"] < len(nl):
                continue
            c = vehicle_cost(I, nl, sr) - oldc
            if best is None or c < best[0]:
                best = (c, vi, nl, sr)
        if old is not None:
            reserve(I, sol.occ, old, 1)
    if best is None:
        return False
    _, vi, nl, sr = best
    if vi in sol.sres:
        reserve(I, sol.occ, sol.sres[vi], -1)
    sol.legs[vi] = nl
    sol.sres[vi] = sr
    reserve(I, sol.occ, sr, 1)
    return True


def vehicle_cost(I, lg, sr):
    if not lg:
        return 0.0
    c = I.C_lbr * (sr["arrs"][-1] - sr["first_dep"]) + sr["chg"]
    for i, j in enumerate(lg):
        if j is not None and j in I.jobs:
            J = I.jobs[j]
            c += J["pi"] * max(0.0, sr["arrs"][i] - J["D"])
    return c


def reassign_jobs(I, sol):
    """Optimal re-assignment of jobs among existing loaded legs (same OD), times fixed."""
    groups = {}
    for vi, lg in sol.legs.items():
        sr = sol.sres[vi]
        v = I.veh[vi]
        for li, j in enumerate(lg):
            if j is None:
                continue
            od = (v["d"], v["h"]) if li % 2 == 0 else (v["h"], v["d"])
            groups.setdefault(od, []).append((vi, li, sr["arrs"][li], j))
    for od, items in groups.items():
        if len(items) < 2 or not HAVE_SCIPY:
            continue
        jobs = [it[3] for it in items]
        arr = np.array([it[2] for it in items], dtype=float)
        D = np.array([I.jobs[j]["D"] for j in jobs])
        pi = np.array([I.jobs[j]["pi"] for j in jobs])
        C = pi[None, :] * np.maximum(0.0, arr[:, None] - D[None, :])
        r, c = linear_sum_assignment(C)
        for ri, ci in zip(r.tolist(), c.tolist()):
            vi, li = items[ri][0], items[ri][1]
            sol.legs[vi][li] = jobs[ci]


# ----------------------------------------------------------------------------- output
def build_output(I, sol, obj):
    plans = {}
    for vi, v in enumerate(I.veh):
        lg = sol.legs.get(vi)
        if not lg:
            plans[v["id"]] = dict(vehicle=v["id"], unused=True, trips=[], events=[])
            continue
        sr = sol.sres[vi]
        trips = []
        events = []
        chg_by_leg = {c["after_leg"]: c for c in sr["det_chg"]}
        for i, L in enumerate(lg):
            dl = sr["det_legs"][i]
            k = i
            trips.append(dict(trip=k, path=list(dl["path"]), job=L, departure_period=dl["dep"],
                              arrival_period=dl["arr"], loaded=bool(L is not None),
                              energy_departure=dl["E_dep"], energy_arrival=dl["E_arr"]))
            t = dl["dep"]
            E = dl["E_dep"]
            p = dl["path"]
            for a in range(len(p) - 1):
                T, e1, e0 = I.edge[(p[a], p[a + 1])]
                eu = e1 if L is not None else e0
                events.append(dict(kind="travel", start=t, end=t + T, from_=None, to=p[a + 1], trip=k,
                                   loaded=bool(L is not None), energy_before=E, energy_after=E - eu,
                                   arrival_index=t + T - 1))
                events[-1]["from"] = p[a]
                del events[-1]["from_"]
                t += T
                E -= eu
            node = p[-1]
            if i + 1 < len(lg):
                nxt = sr["det_legs"][i + 1]["dep"]
                cur = dl["arr"] + 1
                c = chg_by_leg.get(i)
                if c is not None:
                    if c["s"] > cur:
                        events.append(dict(kind="wait", start=cur, end=c["s"], node=node))
                    events.append(dict(kind="charge", start=c["s"], end=c["f"], node=node, trip=k,
                                       energy_before=c["E0"], energy_after=c["E1"]))
                    cur = c["f"]
                if nxt > cur:
                    events.append(dict(kind="wait", start=cur, end=nxt, node=node))
        if I.raw.get("charging_grid_encoding"):
            width = (I.Hg + 7) // 8
            grids = [bytearray(len(trip["path"]) * width) for trip in trips]
            for event in events:
                if event["kind"] != "charge":
                    continue
                j = event["trip"]
                # A charging block after this leg is located at its last node.
                path = trips[j]["path"]
                if path[-1] != event["node"] or not 0 <= event["start"] < event["end"] <= I.Hg:
                    raise ValueError("Charging interval is outside the trip or horizon")
                offset = (len(path) - 1) * width
                for period in range(event["start"], event["end"]):
                    grids[j][offset + period // 8] |= 1 << (period % 8)
            for trip, grid in zip(trips, grids):
                trip["charging_period_bits"] = base64.b64encode(grid).decode("ascii")
        plans[v["id"]] = dict(vehicle=v["id"], unused=False, trips=trips, events=events)
    return dict(schema_version=SCHEMA_VERSION, problem_id=PROBLEM_ID, instance_sha256=INSTANCE_SHA,
                decisions=dict(plans=plans, objective=obj))


# ----------------------------------------------------------------------------- main
def solve(I):
    best = None
    best_cost = None

    def consider(sol):
        nonlocal best, best_cost
        c, parts = sol.cost()
        pen = parts["missing"] * 1e7
        if best is None or c + pen < best_cost - 1e-9:
            best, best_cost = sol, c + pen
        return c + pen

    res = {}
    def run(lam):
        legs, un = build_assignment(I, None, window=0, lam=lam)
        s2 = realize(I, legs, un)
        reassign_jobs(I, s2)
        s2 = rescheduled(I, s2)
        res[lam] = consider(s2)
        return res[lam]
    for lam in (0.0, 20.0, 60.0, 150.0):
        run(lam)
        if time.time() - T_START > TIME_BUDGET * 0.4:
            break
    # golden-ish refinement around best lambda
    for _ in range(4):
        if time.time() - T_START > TIME_BUDGET * 0.4:
            break
        ls = sorted(res)
        bl = min(ls, key=lambda x: res[x])
        i = ls.index(bl)
        cands = []
        if i > 0: cands.append((ls[i - 1] + bl) / 2)
        if i + 1 < len(ls): cands.append((ls[i + 1] + bl) / 2)
        else: cands.append(bl * 2 + 10)
        for c in cands:
            if c not in res:
                run(c)
    best = improve(I, best, consider)
    return best


def rescheduled(I, sol):
    """Re-run sequential scheduling with the current leg contents (job penalties may have changed)."""
    s2 = realize(I, sol.legs, [], order=sorted(sol.legs.keys(), key=lambda vi: (sol.sres[vi]["first_dep"], vi)))
    c1 = sol.cost()[0] + sol.cost()[1]["missing"] * 1e7
    c2 = s2.cost()[0] + s2.cost()[1]["missing"] * 1e7
    return s2 if c2 < c1 else sol


def improve(I, sol, consider):
    """Local search: move the last round trip job of a vehicle to another vehicle / swap."""
    sol = sol.copy()
    cur, _ = sol.cost()
    rounds = 0
    while time.time() - T_START < TIME_BUDGET * 0.9 and rounds < 4:
        rounds += 1
        improved = False
        # try to remove each job and reinsert best
        vis = sorted(sol.legs.keys(), key=lambda vi: -vehicle_cost(I, sol.legs[vi], sol.sres[vi]))
        for vi in vis:
            if time.time() - T_START > TIME_BUDGET * 0.9:
                break
            lg = sol.legs.get(vi)
            if not lg:
                continue
            # remove last round trip
            last = lg[-2:]
            jobs = [j for j in last if j is not None]
            if not jobs:
                continue
            snap_legs = list(lg)
            snap_sr = sol.sres[vi]
            reserve(I, sol.occ, snap_sr, -1)
            nl = lg[:-2]
            if nl:
                sr = schedule(I, I.veh[vi], nl, sol.occ, window=12, detail=True)
                if sr["nok"] < len(nl):
                    reserve(I, sol.occ, snap_sr, 1)
                    continue
                sol.legs[vi] = nl; sol.sres[vi] = sr
                reserve(I, sol.occ, sr, 1)
            else:
                del sol.legs[vi]; del sol.sres[vi]
            before_state = (dict((k, list(v)) for k, v in sol.legs.items()), dict(sol.sres),
                            {n: list(v) for n, v in sol.occ.items()})
            ok = True
            for j in jobs:
                if not insert_job(I, sol, j):
                    ok = False
                    break
            newc, parts = sol.cost()
            if ok and parts["missing"] == 0 and newc < cur - 1e-6:
                cur = newc
                improved = True
            else:
                # revert
                sol.legs, sol.sres, sol.occ = before_state
                if vi in sol.sres:
                    reserve(I, sol.occ, sol.sres[vi], -1)
                sol.legs[vi] = snap_legs
                sol.sres[vi] = snap_sr
                reserve(I, sol.occ, snap_sr, 1)
        reassign_jobs(I, sol)
        sol = rescheduled(I, sol)
        cur, _ = sol.cost()
        consider(sol)
        if not improved:
            break
    return sol


def main():
    raw = load_raw()
    I = Inst(raw)
    sol = solve(I)
    obj, parts = sol.cost()
    out = build_output(I, sol, obj)
    txt = json.dumps(out)
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as fh:
            fh.write(txt)
    sys.stdout.write(txt + "\n")


if __name__ == "__main__":
    main()
