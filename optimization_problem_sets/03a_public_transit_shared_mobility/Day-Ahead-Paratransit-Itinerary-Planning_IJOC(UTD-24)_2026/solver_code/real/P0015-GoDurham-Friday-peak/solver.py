import sys, os, json, time
from fractions import Fraction as F
import numpy as np
import scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds

T0 = time.time()
try:
    SECS = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
except Exception:
    SECS = 600
inst_path, out_path = sys.argv[1], sys.argv[2]
d = json.load(open(inst_path))

f = F(str(d["adhoc_fixed_cost"]))
v = {int(k): F(str(x)) for k, x in d["adhoc_cost"].items()}
W = int(d["worker_limit"])
duties = list(d["duty_requests"].keys())
ell = {i: F(str(d["first_stage_cost"][i])) for i in duties}
Rall = [int(r) for r in d["requests"]]
sc = d["scenarios"]

# variables
names = []; cost = []
def addvar(name, c):
    names.append(name); cost.append(c); return len(names) - 1

xv = {i: addvar(("x", i), ell[i]) for i in duties}
rows = []  # (dict coef, lo, hi)
member = {i: set() for i in duties}
for w, s in sc.items():
    for i, dd in s["duties"].items():
        member[i] |= set(int(r) for r in dd["live"])
for i in duties:
    member[i] |= set()  # membership over situations only
for r in Rall:
    rows.append(({xv[i]: 1 for i in duties if r in member[i]}, 1, 1))
rows.append(({xv[i]: 1 for i in duties}, -np.inf, W))

Y = {}; A = {}; B = {}; Z = {}
for w, s in sc.items():
    p = F(str(s["probability"]))
    ns = set(int(r) for r in s["ns"])
    D = s["duties"]
    rel = set()
    pool = set()
    for i, dd in D.items():
        rel |= set(int(r) for r in dd["live"])
        pool |= set(int(r) for r in dd["insert_cost"])
    cap = {}
    yr = {}; ar = {}; br = {}
    for i, dd in D.items():
        beta = {int(r): F(str(c)) for r, c in dd["remove_credit"].items()}
        cap_i = {}
        for r in dd["live"]:
            r = int(r)
            c = f + v[r] - (beta.get(r, 0) if r not in ns else 0)
            k = addvar(("y", w, i, r), p * c); Y[(w, i, r)] = k
            yr.setdefault(r, []).append(k)
            if r not in ns: cap_i[k] = 1
            if r in pool and r not in ns:
                kb = addvar(("b", w, i, r), -p * beta.get(r, 0)); B[(w, i, r)] = kb
                br.setdefault(r, []).append(kb); cap_i[kb] = 1
        for r, al in dd["insert_cost"].items():
            r = int(r)
            k = addvar(("a", w, i, r), p * F(str(al))); A[(w, i, r)] = k
            ar.setdefault(r, []).append(k); cap_i[k] = 1
        if cap_i:
            cap_i[xv[i]] = -1
            rows.append((cap_i, -np.inf, 0))
    for r in ns:
        rows.append(({k: 1 for k in ar.get(r, []) + yr.get(r, [])}, 1, 1))
    for r in pool - ns:
        row = {k: 1 for k in ar.get(r, [])}
        for k in br.get(r, []): row[k] = row.get(k, 0) - 1
        rows.append((row, 0, 0))
    outz = {}; inz = {}
    for e, c in s["adhoc_edges"].items():
        r, t = map(int, e.split(","))
        k = addvar(("z", w, r, t), p * (F(str(c)) - f)); Z[(w, r, t)] = k
        if r in rel and t in rel:
            outz.setdefault(r, []).append(k); inz.setdefault(t, []).append(k)
    for r in rel:
        for lst in (outz.get(r, []), inz.get(r, [])):
            if lst:
                row = {k: 1 for k in lst}
                for k in yr.get(r, []): row[k] = row.get(k, 0) - 1
                rows.append((row, -np.inf, 0))

n = len(names)
ri, ci, vals, lo, hi = [], [], [], [], []
for j, (row, l, h) in enumerate(rows):
    for k, c in row.items():
        ri.append(j); ci.append(k); vals.append(float(c))
    lo.append(l); hi.append(h)
Amat = sp.csr_matrix((vals, (ri, ci)), shape=(len(rows), n))
cvec = np.array([float(c) for c in cost])
print("vars", n, "rows", len(rows), flush=True)

def objective(sel):
    return sum((cost[k] for k in sel), F(0))

def check(sol):
    xx = np.zeros(n); xx[list(sol)] = 1
    act = Amat @ xx
    return bool(np.all(act >= np.array(lo) - 1e-9) and np.all(act <= np.array(hi) + 1e-9))

def write(sel):
    chosen = []
    for k in sorted(sel):
        nm = names[k]
        chosen.append("|".join(str(t) for t in nm))
    obj = objective(sel)
    out = {
        "problem_id": d.get("problem_id"),
        "instance_id": d.get("instance_id"),
        "instance_sha256": "1b06eb89d1ba9b4c4dfb94126edebf467c4825b6c3515451b4890ff998abcc19",
        "decisions": {
            "chosen": chosen,
            "note": "All binaries listed in chosen equal 1; all others are 0. Formats: x|duty, y|scenario|duty|request, a|scenario|duty|request, b|scenario|duty|request, z|scenario|from|to",
        },
        "objective": float(obj),
        "objective_exact": str(obj),
    }
    with open(out_path, "w") as fh:
        json.dump(out, fh, indent=1)

limit = max(30.0, SECS - (time.time() - T0) - 120)
limit = min(limit, SECS * 0.8)
res = milp(cvec, constraints=LinearConstraint(Amat, lo, hi), integrality=np.ones(n),
           bounds=Bounds(0, 1), options={"time_limit": limit, "disp": True, "mip_rel_gap": 1e-9})
print(res.status, res.message, res.fun, flush=True)
if res.x is not None:
    sel = set(int(k) for k in np.nonzero(np.round(res.x) > 0.5)[0])
    print("feasible", check(sel), "obj", float(objective(sel)))
    write(sel)
else:
    print("no solution")
