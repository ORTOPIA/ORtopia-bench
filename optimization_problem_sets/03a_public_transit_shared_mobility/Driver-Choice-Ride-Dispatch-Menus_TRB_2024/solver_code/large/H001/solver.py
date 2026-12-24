import os
import time
START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[name] = '1'
import sys
import json
import math
import traceback
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import min_weight_full_bipartite_matching

END = START + max(0.5, SECONDS - min(65.0, max(3.0, SECONDS * 0.032)))
def left():
    return END - time.monotonic()

with open(sys.argv[1], 'r') as f:
    instance = json.load(f)
with np.load(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), instance['data_file']), allow_pickle=False) as data:
    utility = data['utility'].astype(np.float64)
    decline = data['decline'].astype(np.float64)
n, m = utility.shape
A = int(instance['a'])
assert int(instance['b']) == 2
U = np.zeros((n, m + 1), dtype=np.float64)
U[:, :m] = utility / decline[:, None]
I = np.arange(n)
J = np.arange(m)
rng = np.random.default_rng(3012257057)
best = np.full((n, 2), m, dtype=np.int32)
best2 = best.copy()
bestval = -1.0
bestval2 = -1.0

def evaluate(x):
    w = U[I[:, None], x]
    p = w / (1.0 + w.sum(axis=1, keepdims=True))
    q = np.ones(m + 1)
    np.multiply.at(q, x.ravel(), (1.0 - p).ravel())
    return float(np.sum(1.0 - q[:m])), p, q

def save(x):
    global best, best2, bestval, bestval2
    x = np.sort(np.asarray(x, dtype=np.int32), axis=1)
    if x.shape != (n, 2) or np.any(x < 0) or np.any(x > m):
        return False
    if np.any((x[:, 0] == x[:, 1]) & (x[:, 0] != m)):
        return False
    count = np.bincount(x.ravel(), minlength=m + 1)[:m]
    if count.max() > A:
        return False
    val = evaluate(x)[0]
    if count.max() <= 2 and val > bestval2 + 1e-11:
        best2 = x.copy()
        bestval2 = val
    if val <= bestval + 1e-11:
        return False
    best = x.copy()
    bestval = val
    r, s = np.where(x < m)
    c = x[r, s]
    offers = (r * m + c).astype(np.int32)
    w = utility[r, c]
    den = decline + np.bincount(r, weights=w, minlength=n)
    failure = np.ones(m)
    np.multiply.at(failure, c, 1.0 - w / den[r])
    out = {'decisions': {'offers': {'dtype': 'int32', 'data': offers.tolist()}}, 'objective': float(np.sum(1.0 - failure))}
    tmp = sys.argv[2] + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(out, f, separators=(',', ':'))
    os.replace(tmp, sys.argv[2])
    return True

save(best)

def assignment(gain, current=None, width=80, noise=0.0):
    width = min(width, m)
    if noise:
        gain = gain + noise * rng.gumbel(size=gain.shape)
    ids = np.argpartition(gain, m - width, axis=1)[:, -width:]
    if current is not None:
        ids = np.column_stack((ids, np.minimum(current, m - 1)))
    rows = np.broadcast_to(I[:, None], ids.shape).ravel()
    cols = ids.ravel()
    v = gain[rows, cols]
    valid = np.isfinite(v) & (v > -100.0)
    rows, cols, v = rows[valid], cols[valid], v[valid]
    _, uniq = np.unique(rows * m + cols, return_index=True)
    rows, cols, v = rows[uniq], cols[uniq], v[uniq]
    shift = max(2.0, float(v.max(initial=0)) + 1.0)
    mat = csr_matrix((np.r_[shift - v, np.full(n, shift)], (np.r_[rows, I], np.r_[cols, m + I])), shape=(n, m + n))
    r, c = min_weight_full_bipartite_matching(mat)
    y = np.full(n, m, dtype=np.int32)
    y[r] = np.minimum(c, m)
    return y

initial = np.full((n, 2), m, dtype=np.int32)
initial[:, 0] = assignment(U[:, :m] / (1.0 + U[:, :m]), width=200)
save(initial)

def sweep(x, cap=A, rounds=2, subset=None):
    x = x.copy()
    _, p, q = evaluate(x)
    cnt = np.bincount(x.ravel(), minlength=m + 1)
    for it in range(rounds):
        changed = 0
        for i in rng.permutation(n if subset is None else subset):
            a, b = x[i]
            for k, j in enumerate((a, b)):
                if j < m:
                    q[j] /= max(1e-300, 1.0 - p[i, k])
                    cnt[j] -= 1
            w = U[i, :m]
            rho = (U[i, a] * q[a] + U[i, b] * q[b]) / (1.0 + U[i, a] + U[i, b])
            aa, bb = a, b
            for k in range(20):
                z = w * (q[:m] - rho)
                z[cnt[:m] >= cap] = -1.0
                j = int(np.argmax(z))
                if z[j] <= 0:
                    j, l = m, m
                else:
                    z[j] = -1.0
                    l = int(np.argmax(z))
                    if z[l] <= 0:
                        l = m
                nr = (U[i, j] * q[j] + U[i, l] * q[l]) / (1.0 + U[i, j] + U[i, l])
                if nr >= rho - 1e-13:
                    aa, bb = min(j, l), max(j, l)
                if nr <= rho + 1e-13:
                    break
                rho = nr
            changed += int(aa != a or bb != b)
            x[i] = aa, bb
            den = 1.0 + U[i, aa] + U[i, bb]
            for k, j in enumerate((aa, bb)):
                p[i, k] = U[i, j] / den
                if j < m:
                    q[j] *= 1.0 - p[i, k]
                    cnt[j] += 1
        if not changed:
            break
    return x

def split_slots(x):
    adj = [[] for _ in range(n)]
    first = {}
    for i in range(n):
        for k in range(2):
            j = int(x[i, k])
            if j == m:
                continue
            if j in first:
                ii, kk = first[j]
                if ii < 0:
                    return rng.integers(0, 2, size=n)
                f = 1 ^ k ^ kk
                adj[i].append((ii, f))
                adj[ii].append((i, f))
                first[j] = (-1, -1)
            else:
                first[j] = (i, k)
    side = np.full(n, -1, dtype=np.int8)
    for i in rng.permutation(n):
        if side[i] >= 0:
            continue
        side[i] = rng.integers(2)
        stack = [i]
        while stack:
            t = stack.pop()
            for s, f in adj[t]:
                if side[s] < 0:
                    side[s] = side[t] ^ f
                    stack.append(s)
    return side

def slot_move(x, cap=2, noise=0.0, width=90, variant=0):
    side = split_slots(x)
    fixed = x[I, 1 - side]
    active = x[I, side]
    fw, aw = U[I, fixed], U[I, active]
    pf = fw / (1.0 + fw + aw)
    if variant == 1:
        pf = 0.7 * pf + 0.3 * fw / (1.0 + 2.0 * fw)
    elif variant == 2:
        pf = 0.85 * pf + 0.15 * fw / (1.0 + fw)
    q = np.ones(m + 1)
    qa = np.ones(m + 1)
    np.multiply.at(q, fixed, 1.0 - pf)
    np.multiply.at(qa, active, 1.0 - aw / (1.0 + fw + aw))
    other = q[fixed] / np.maximum(1e-300, 1.0 - pf)
    if variant != 3:
        other *= qa[fixed]
    base = fw / (1.0 + fw) * other
    u = U[:, :m]
    gain = u / (1.0 + fw[:, None] + u) * (q[None, :m] - base[:, None])
    ok = fixed < m
    gain[I[ok], fixed[ok]] = -1e6
    gain[:, np.bincount(fixed, minlength=m + 1)[:m] >= cap] = -1e6
    y = assignment(gain, active, width, noise)
    return np.sort(np.column_stack((fixed, y)), axis=1).astype(np.int32)

seeds = [initial.copy()]
x = initial.copy()
for k in range(18):
    if left() < 3:
        break
    y = sweep(slot_move(x, 2, 0.0, 140, k % 4), 2, 3)
    save(y)
    if k in (0, 1, 3, 7, 12, 17):
        seeds.append(y.copy())
    x = best2.copy()
if left() > 2:
    save(sweep(best2, A, 4))

try:
    import gurobipy as gp
    from gurobipy import GRB
    HAVE_GP = True
except Exception:
    HAVE_GP = False

# Collision loss is sum(p) - 1 + product(1-p). A capped-linear
# supporting function is valid for any number of exposures. For two
# exposures, the antitone coupling produces stronger supporting rows.
class Cut:
    __slots__ = ('knots', 'c', 'logcoef', 'linear', 'key', 'row')
    def __init__(self, knots, constant, logcoef=0.0, linear=0.0):
        self.knots = tuple(sorted((float(t), float(w)) for t, w in knots.items() if t > 1e-15 and w > 1e-15))
        self.c = max(0.0, float(constant))
        self.logcoef = float(logcoef)
        self.linear = float(linear)
        self.key = (tuple((round(t, 10), round(w, 10)) for t, w in self.knots), round(self.c, 11), round(self.logcoef, 10), round(self.linear, 10))
        self.row = None
    def value(self, p):
        z = self.linear * p
        if self.logcoef:
            z += self.logcoef * math.log1p(-min(float(p), 1.0 - 1e-15))
        for t, w in self.knots:
            z += w * min(p, t)
        return z

def simple(t):
    t = min(1.0, max(0.0, float(t)))
    return Cut({t: t}, t * t)

def tangent(logq):
    logq = min(0.0, float(logq))
    q = math.exp(logq)
    return Cut({}, 1.0 - q + q * logq, q, 1.0)

def antitone(items):
    items = sorted(((float(p), float(x)) for p, x in items if x > 1e-10 and p > 0), reverse=True)
    mass = sum(x for p, x in items)
    if mass <= 1.0 + 1e-9:
        return None
    if mass > 2.0:
        items = [(p, x * 2.0 / mass) for p, x in items]
    elif mass < 2.0:
        items.append((0.0, 2.0 - mass))
    l, r = len(items) - 1, 0
    lm, rm = items[l][1], items[r][1]
    used = 0.0
    pairs = []
    while used < 1.0 - 1e-10 and r <= l:
        dx = min(lm, rm, 1.0 - used)
        if dx > 1e-13:
            pairs.append((items[l][0], items[r][0]))
            used += dx
        lm -= dx
        rm -= dx
        if lm <= 1e-13:
            l -= 1
            if l >= 0:
                lm = items[l][1]
        if rm <= 1e-13:
            r += 1
            if r < len(items):
                rm = items[r][1]
    if not pairs:
        return None
    knots = {}
    def add(t, w):
        if w > 1e-14:
            knots[t] = knots.get(t, 0.0) + w
    add(1.0, pairs[0][0])
    for (lo, hi), (ll, hh) in zip(pairs, pairs[1:]):
        add(ll, hi - hh)
        add(hi, ll - lo)
    lo, hi = pairs[-1]
    add(hi, hi - lo)
    c = 2.0 * sum(w * min(hi, t) for t, w in knots.items()) - hi * hi
    return Cut(knots, c)

SCALE = 1000.0
GRID = 4096
G = np.arange(GRID + 1, dtype=np.float64) / GRID
LOGG = np.log1p(-np.minimum(G, 1.0 - 1e-15))
SORTED = np.argsort(-U[:, :m], axis=1).astype(np.int32)
SORTW = np.take_along_axis(U[:, :m], SORTED, axis=1)

class Master:
    def __init__(self, cap):
        self.cap = cap
        md = self.md = gp.Model('configuration')
        md.Params.OutputFlag = 0
        md.Params.Threads = 2
        md.Params.Method = 1
        md.Params.Presolve = 0
        md.Params.FeasibilityTol = 1e-8
        md.Params.OptimalityTol = 1e-8
        md.ModelSense = GRB.MAXIMIZE
        self.dr = [md.addConstr(gp.LinExpr() == 1.0) for i in range(n)]
        self.cr = [md.addConstr(gp.LinExpr() <= cap) for j in range(m)]
        self.loss = [md.addVar(obj=-SCALE) for j in range(m)]
        self.cuts = [[] for _ in range(m)]
        self.keys = [set() for _ in range(m)]
        self.inc = [[] for _ in range(m)]
        self.ids = [[] for _ in range(n)]
        self.lookup = [{} for _ in range(n)]
        self.v = []
        self.menu = []
        self.pp = []
        self.owner = []
        self.x = None
        self.rc = None
        self.obj = math.inf
        self.oldtab = None
        self.iter = 0
        md.update()
    def add(self, i, a, b):
        i, a, b = int(i), int(a), int(b)
        if a > b:
            a, b = b, a
        if a == b and a != m:
            return 0
        key = a * (m + 1) + b
        if key in self.lookup[i]:
            return 0
        den = 1.0 + U[i, a] + U[i, b]
        probs = (float(U[i, a] / den), float(U[i, b] / den))
        rows = [self.dr[i]]
        co = [1.0]
        k = len(self.v)
        for j, p in zip((a, b), probs):
            if j == m:
                continue
            self.inc[j].append((k, p))
            rows.append(self.cr[j])
            co.append(1.0)
            for h in self.cuts[j]:
                rows.append(h.row)
                co.append(h.value(p))
        var = self.md.addVar(obj=SCALE * sum(probs), column=gp.Column(co, rows))
        self.v.append(var)
        self.owner.append(i)
        self.menu.append((a, b))
        self.pp.append(probs)
        self.lookup[i][key] = k
        self.ids[i].append(k)
        return 1
    def add_sol(self, x):
        return sum(self.add(i, *x[i]) for i in range(n))
    def cut(self, j, h):
        if h is None or h.key in self.keys[j]:
            return 0
        self.keys[j].add(h.key)
        lst = self.inc[j]
        e = gp.LinExpr([h.value(p) for k, p in lst], [self.v[k] for k, p in lst])
        e.addTerms(-1.0, self.loss[j])
        h.row = self.md.addConstr(e <= h.c)
        self.cuts[j].append(h)
        return 1
    def init(self, previous=None):
        for x in seeds + [best2, best]:
            self.add_sol(x)
        for i in range(n):
            self.add(i, m, m)
            for j in SORTED[i, :7]:
                self.add(i, j, m)
            for j in best2[i]:
                self.add(i, j, m)
            if previous is not None and previous.x is not None:
                ids = [k for k in previous.ids[i] if k < len(previous.x)]
                ids.sort(key=lambda k: previous.rc[k] + previous.x[k], reverse=True)
                for k in ids[:32]:
                    self.add(i, *previous.menu[k])
        self.md.update()
        _, p, _ = evaluate(best2)
        pos = p[p > 0]
        thresholds = np.quantile(pos, [0.1, 0.5, 0.9]) if len(pos) else [0.1, 0.3, 0.5]
        for j in range(m):
            for t in thresholds:
                self.cut(j, simple(t))
        self.md.update()
    def solve(self, seconds):
        if left() < 1.0:
            return False
        self.md.Params.TimeLimit = max(0.1, min(seconds, left() - 0.5))
        self.md.optimize()
        if self.md.Status != GRB.OPTIMAL:
            return False
        self.x = np.array(self.md.getAttr('X', self.v))
        self.rc = np.array(self.md.getAttr('RC', self.v)) / SCALE
        self.y = np.array(self.md.getAttr('X', self.loss))
        self.dual = np.array(self.md.getAttr('Pi', self.dr)) / SCALE
        self.cd = np.maximum(0.0, np.array(self.md.getAttr('Pi', self.cr)) / SCALE)
        self.obj = self.md.ObjVal / SCALE
        self.iter += 1
        return True
    def separate(self, tol):
        added = 0
        for j, lst in enumerate(self.inc):
            items = [(p, self.x[k]) for k, p in lst if k < len(self.x) and self.x[k] > 1e-9]
            if len(items) < 2:
                continue
            mass = sum(x for p, x in items)
            if mass <= 1.0 + 1e-9:
                continue
            candidates = []
            if self.cap == 2:
                candidates.append(antitone(items))
            else:
                logq = sum(x * math.log1p(-min(p, 1.0 - 1e-15)) for p, x in items)
                candidates.append(tangent(logq))
                # Optimize the capped-linear cut over all breakpoints and
                # stationary points between consecutive probabilities.
                ordered = sorted(items)
                high = mass
                low = 0.0
                prev = 0.0
                bestgap = -1.0
                tstar = 0.0
                for p, x in ordered:
                    ts = [p]
                    if high < 1.0 - 1e-12:
                        t = low / (2.0 * (1.0 - high))
                        if prev < t < p:
                            ts.append(t)
                    for t in ts:
                        gap = t * low + (high - 1.0) * t * t
                        if gap > bestgap:
                            bestgap, tstar = gap, t
                    high -= x
                    low += x * p
                    prev = p
                t = max(prev, min(1.0, low / 2.0))
                if t * low - t * t > bestgap:
                    tstar = t
                candidates.append(simple(tstar))
            for h in candidates:
                if h is None:
                    continue
                gap = sum(x * h.value(p) for p, x in items) - h.c - self.y[j]
                if gap > tol:
                    added += self.cut(j, h)
        return added
    def table(self):
        tab = np.empty((m + 1, GRID + 1), dtype=np.float64)
        tab[:m] = self.cd[:, None]
        tab[m] = 0.0
        for j in range(m):
            for h in self.cuts[j]:
                mu = h.row.Pi / SCALE
                if mu <= 1e-11:
                    continue
                if h.linear:
                    tab[j] += mu * h.linear * G
                if h.logcoef:
                    tab[j] += mu * h.logcoef * LOGG
                for t, w in h.knots:
                    tab[j] += mu * w * np.minimum(G, t)
        return tab
    def round(self, randomize=False):
        x = np.full((n, 2), m, dtype=np.int32)
        cnt = np.zeros(m + 1, dtype=np.int32)
        priority = np.zeros(n)
        for i in range(n):
            priority[i] = max(self.x[k] for k in self.ids[i] if k < len(self.x))
        if randomize:
            priority += rng.random(n) * 0.3
        for i in np.argsort(-priority):
            ids = [k for k in self.ids[i] if k < len(self.x)]
            if randomize:
                ids.sort(key=lambda k: self.x[k] + 0.035 * rng.gumbel() + 20.0 * self.rc[k], reverse=True)
            else:
                ids.sort(key=lambda k: self.x[k] + self.rc[k], reverse=True)
            for k in ids:
                a, b = self.menu[k]
                if (a == m or cnt[a] < self.cap) and (b == m or cnt[b] < self.cap):
                    x[i] = a, b
                    cnt[a] += 1
                    cnt[b] += 1
                    break
        return x
    def price(self, tab, broad=False, mix=False, maxadd=3, near=0.0):
        screen = 0.65 * tab + 0.35 * self.oldtab if mix and self.oldtab is not None else tab
        self.oldtab = tab
        forced = np.full((n, 13), m, dtype=np.int32)
        base = np.zeros(n)
        for i in range(n):
            ids = [k for k in self.ids[i] if k < len(self.x)]
            ids.sort(key=lambda k: (self.x[k], self.rc[k]), reverse=True)
            forced[i, :2] = best2[i]
            forced[i, 2:4] = best[i]
            for r, k in enumerate(ids[:4]):
                a, b = self.menu[k]
                forced[i, 4 + 2*r:6 + 2*r] = a, b
                if r == 0:
                    base[i] = (U[i, a] + U[i, b]) / (1 + int(b != m))
        base = np.maximum(base, 0.12 * SORTW[:, 0])
        choices = [forced, SORTED[:, :5]]
        spec = [(0.0, 0.0, 10), (0.45, 0.0, 10), (1.0, 0.0, 16), (1.0, 0.35, 12), (1.8, 0.15, 10)]
        if broad:
            spec += [(0.2, 0.4, 12), (0.7, 0.7, 12), (1.4, 0.0, 15), (2.5, 0.4, 12), (3.8, 0.0, 12)]
        u = U[:, :m]
        for f, slope, num in spec:
            v = base[:, None] * f
            den = 1.0 + u + v
            p = u / den
            g = np.minimum(GRID - 1, (p * GRID).astype(np.int32))
            h = screen[J[None, :], g]
            cost = h + (p * GRID - g) * (screen[J[None, :], g + 1] - h)
            gain = -(1.0 + slope * v) / den - cost
            choices.append(np.argpartition(gain, m - num, axis=1)[:, -num:].astype(np.int32))
        raw = np.column_stack(choices)
        candidate = [np.unique(row) for row in raw]
        width = max(map(len, candidate))
        ids = np.full((n, width), m, dtype=np.int32)
        for i, row in enumerate(candidate):
            ids[i, :len(row)] = row
        aa, bb = np.triu_indices(width, 1)
        added = 0
        total = 0.0
        for lo in range(0, n, 36):
            if left() < 1.0:
                break
            hi = min(n, lo + 36)
            ii = np.arange(lo, hi)[:, None]
            a, b = ids[lo:hi, aa], ids[lo:hi, bb]
            ua, ub = U[ii, a], U[ii, b]
            den = 1.0 + ua + ub
            pa, pb = ua / den, ub / den
            score = pa + pb
            for jj, pp in ((a, pa), (b, pb)):
                z = pp * GRID
                g = np.minimum(GRID - 1, z.astype(np.int32))
                h = tab[jj, g]
                score -= h + (z - g) * (tab[jj, g + 1] - h)
            score[a == b] = -1e3
            for r in range(hi - lo):
                i = lo + r
                z = score[r]
                total += max(0.0, float(z.max()) - self.dual[i])
                good = np.flatnonzero(z > self.dual[i] + 1e-8 - near)
                if not len(good):
                    continue
                good = good[np.argsort(-z[good])]
                cnt = 0
                for t in good:
                    if self.add(i, a[r, t], b[r, t]):
                        cnt += 1
                        added += 1
                        if cnt >= maxadd:
                            break
        return added, total
    def exhaustive_price(self, tab, near=0.0, maxadd=5, deadline=None):
        # For a candidate order with weight u, the perspective
        # (1+u+v)*cost(u/(1+u+v)) is nondecreasing in partner weight v.
        # Partition the partner weights, then bound each block using its
        # smallest weight. This screens the entire menu universe rather
        # than relying only on a fixed list of attractive orders.
        bounds = np.unique(np.minimum(m, np.array([0, 1, 3, 7, 15, 31, 63, 111, 175, 255, 367, 511, 703, 943, 1199, m])))
        bounds = np.r_[bounds, m + 1]
        starts, ends = bounds[:-1], bounds[1:]
        nb = len(starts)
        groups = np.empty(m + 1, dtype=np.int32)
        for g, (l, r) in enumerate(zip(starts, ends)):
            groups[l:r] = g
        added = 0
        total = 0.0
        complete = True
        for lo in range(0, n, 12):
            if left() < 2 or (deadline is not None and time.monotonic() > deadline):
                complete = False
                break
            hi = min(n, lo + 12)
            batch = hi - lo
            ids = np.column_stack((SORTED[lo:hi], np.full(batch, m, dtype=np.int32)))
            w = np.column_stack((SORTW[lo:hi], np.zeros(batch)))
            y = self.dual[lo:hi] - near - 2e-8
            values = np.empty((batch, nb, m + 1))
            for g, end in enumerate(ends):
                d = 1.0 + w + w[:, end - 1, None]
                z = w * GRID / d
                ix = np.minimum(GRID - 1, z.astype(np.int32))
                h = tab[ids, ix]
                c = h + (z - ix) * (tab[ids, ix + 1] - h)
                values[:, g] = (1.0 - y[:, None]) * w - d * c
            blockmax = np.maximum.reduceat(values, starts, axis=2)
            for rr in range(batch):
                i = lo + rr
                v = values[rr]
                bm = blockmax[rr]
                candidates = []
                for g in range(nb):
                    for h in range(g, nb):
                        if bm[h, g] + bm[g, h] < y[rr]:
                            continue
                        l1, r1 = starts[g], ends[g]
                        l2, r2 = starts[h], ends[h]
                        aa = np.flatnonzero(v[h, l1:r1] + bm[g, h] >= y[rr]) + l1
                        bb = np.flatnonzero(v[g, l2:r2] + bm[h, g] >= y[rr]) + l2
                        if len(aa) == 0 or len(bb) == 0:
                            continue
                        ar = np.repeat(aa, len(bb))
                        br = np.tile(bb, len(aa))
                        valid = (ar < br) & (v[h, ar] + v[g, br] >= y[rr])
                        ar, br = ar[valid], br[valid]
                        if not len(ar):
                            continue
                        a, b = ids[rr, ar], ids[rr, br]
                        wa, wb = w[rr, ar], w[rr, br]
                        den = 1.0 + wa + wb
                        sc = (wa + wb) / den
                        for jj, ww in ((a, wa), (b, wb)):
                            z = GRID * ww / den
                            ix = np.minimum(GRID - 1, z.astype(np.int32))
                            cc = tab[jj, ix]
                            sc -= cc + (z - ix) * (tab[jj, ix + 1] - cc)
                        idx = np.flatnonzero(sc > self.dual[i] - near + 1e-9)
                        if len(idx) > maxadd + 15:
                            idx = idx[np.argpartition(-sc[idx], maxadd + 14)[:maxadd + 15]]
                        candidates.extend((float(sc[t]), int(a[t]), int(b[t])) for t in idx)
                candidates.sort(reverse=True)
                cnt = 0
                for sc, a, b in candidates:
                    if self.add(i, a, b):
                        if cnt == 0:
                            total += max(0.0, sc - self.dual[i])
                        added += 1
                        cnt += 1
                        if cnt >= maxadd:
                            break
        return added, total, complete

# Integer recombination uses complete menu columns. At an integer point
# a capped-linear row is exact for two displays, and a log-product
# tangent is exact for any higher multiplicity.
def integer_search(master, seconds, width, epoch, cap=None, fix=0.0, local_radius=None):
    if seconds < 0.7 or left() < 1.5 or master.x is None:
        return False
    if cap is None:
        cap = master.cap
    starttime = time.monotonic()
    incumbent = best2.copy() if cap == 2 else best.copy()
    before = bestval2 if cap == 2 else bestval
    md = gp.Model('integer_menus')
    md.Params.OutputFlag = 0
    md.Params.Threads = 2
    md.Params.LazyConstraints = 1
    md.Params.MIPGap = 1e-9
    md.Params.MIPGapAbs = 1e-6
    md.Params.FeasibilityTol = 1e-8
    md.Params.IntFeasTol = 1e-8
    md.Params.Seed = 8137 + epoch * 17
    md.Params.MIPFocus = 1 if epoch % 3 != 1 else 2
    md.Params.Heuristics = 0.23
    md.Params.Cuts = 1
    md.ModelSense = GRB.MAXIMIZE
    selected = []
    lists = [[] for _ in range(n)]
    inc = [[] for _ in range(m)]
    starts = []
    current = []
    for i in range(n):
        a, b = map(int, incumbent[i])
        master.add(i, a, b)
        sk = master.lookup[i][a * (m + 1) + b]
        eligible = [k for k in master.ids[i] if k < len(master.x)]
        hot = [k for k in eligible if master.x[k] > 1e-7]
        if fix and rng.random() < fix and sk in hot:
            keep = {sk}
        else:
            if epoch % 4 == 3:
                jitter = 10.0 ** rng.uniform(-5.5, -3.5)
                eligible.sort(key=lambda k: master.rc[k] + jitter * rng.gumbel(), reverse=True)
            else:
                eligible.sort(key=lambda k: master.rc[k], reverse=True)
            keep = set(eligible[:width]) | set(hot) | {sk}
            if cap > 2:
                a2, b2 = map(int, best2[i])
                other = master.lookup[i].get(a2 * (m + 1) + b2)
                if other is not None:
                    keep.add(other)
        for k in sorted(keep):
            z = len(selected)
            selected.append(k)
            lists[i].append(z)
            starts.append(float(k == sk))
            if k == sk:
                current.append(z)
            for j, p in zip(master.menu[k], master.pp[k]):
                if j < m:
                    inc[j].append((z, p))
    variables = [md.addVar(vtype=GRB.BINARY, obj=SCALE * sum(master.pp[k])) for k in selected]
    loss = [md.addVar(obj=-SCALE) for _ in range(m)]
    md.update()
    md.setAttr('Start', variables, starts)
    _, ip, iq = evaluate(incumbent)
    sums = np.bincount(incumbent.ravel(), weights=ip.ravel(), minlength=m + 1)
    for j in range(m):
        loss[j].Start = max(0.0, float(sums[j] - 1.0 + iq[j]))
    for row in lists:
        md.addConstr(gp.quicksum(variables[z] for z in row) == 1)
    if local_radius is not None:
        md.addConstr(gp.quicksum(variables[z] for z in current) >= n - int(local_radius))
    active = []
    for j, lst in enumerate(inc):
        if len(lst) < 2:
            continue
        active.append(j)
        vv = [variables[z] for z, p in lst]
        md.addConstr(gp.quicksum(vv) <= cap)
        seen = set()
        def addrow(h):
            if h.key in seen:
                return
            seen.add(h.key)
            md.addConstr(gp.LinExpr([h.value(p) for z, p in lst], vv) - loss[j] <= h.c)
        if cap == master.cap:
            for h in master.cuts[j]:
                addrow(h)
        pp = sorted(set(p for z, p in lst))
        if len(pp) > 14:
            pp = [pp[t] for t in np.linspace(0, len(pp) - 1, 10).astype(int)]
        for p in pp:
            addrow(simple(p))
        if cap > 2 and iq[j] < 1.0 - 1e-12:
            addrow(tangent(math.log(max(1e-300, iq[j]))))
    if left() < 1.0:
        md.dispose()
        return False
    md.Params.TimeLimit = max(0.2, min(left() - 0.5, seconds - (time.monotonic() - starttime)))
    found = [before, None]
    def callback(model, where):
        if where != GRB.Callback.MIPSOL:
            return
        try:
            xx = model.cbGetSolution(variables)
            yy = model.cbGetSolution(loss)
            sel = [[] for _ in range(m)]
            cand = np.full((n, 2), m, dtype=np.int32)
            value = 0.0
            for z, val in enumerate(xx):
                if val > 0.5:
                    k = selected[z]
                    cand[master.owner[k]] = master.menu[k]
                    value += sum(master.pp[k])
                    for j, p in zip(master.menu[k], master.pp[k]):
                        if j < m:
                            sel[j].append(p)
            for j in active:
                ps = sel[j]
                if len(ps) < 2:
                    continue
                if len(ps) == 2:
                    actual = ps[0] * ps[1]
                    h = simple(max(ps))
                else:
                    logq = sum(math.log1p(-min(p, 1.0 - 1e-15)) for p in ps)
                    actual = sum(ps) - 1.0 + math.exp(logq)
                    h = tangent(logq)
                value -= actual
                if yy[j] < actual - 2e-8:
                    lst = inc[j]
                    e = gp.LinExpr([h.value(p) for z, p in lst], [variables[z] for z, p in lst])
                    model.cbLazy(e - loss[j] <= h.c)
            if value > found[0] + 1e-10:
                found[:] = [value, cand]
            if left() < 0.7:
                model.terminate()
        except Exception:
            model.terminate()
    md.optimize(callback)
    if found[1] is not None:
        save(found[1])
    if md.SolCount:
        xx = md.getAttr('X', variables)
        cand = np.full((n, 2), m, dtype=np.int32)
        for z, val in enumerate(xx):
            if val > 0.5:
                k = selected[z]
                cand[master.owner[k]] = master.menu[k]
        save(cand)
    optimal = md.Status == GRB.OPTIMAL
    md.dispose()
    return optimal

def column_generation(master, budget, maxiter=100, exact=True):
    deadline = min(END - 3.0, time.monotonic() + budget)
    stable = 0
    exact_passes = 0
    for it in range(maxiter):
        if time.monotonic() >= deadline or left() < 5:
            break
        if not master.solve(min(100.0, max(1.0, deadline - time.monotonic()))):
            break
        if it % 5 == 0:
            y = master.round(it % 10 != 0)
            save(sweep(y, master.cap, 3))
        tab = master.table()
        cuts = master.separate(2e-6 if it < 12 else 2e-8)
        broad = it % 6 == 5 or stable > 0 or it > 45
        added, total = master.price(tab, broad, it < 16 and it % 3 != 2, 4 if it < 7 else 3)
        if it % 5 == 0:
            master.add_sol(best2 if master.cap == 2 else best)
        if added + cuts == 0 or (added < 4 and cuts < 3 and total < 2e-6):
            stable += 1
        else:
            stable = 0
        if stable >= 2:
            if exact and exact_passes < 5 and deadline - time.monotonic() > 8:
                extra, violation, complete = master.exhaustive_price(tab, maxadd=5, deadline=deadline)
                exact_passes += 1
                if extra:
                    stable = 0
                    continue
                if complete:
                    break
            else:
                break
        if len(master.v) > 175000:
            break
    if left() > 5:
        master.add_sol(best2 if master.cap == 2 else best)
        for _ in range(6):
            if not master.solve(min(60.0, max(1.0, left() * 0.08))):
                break
            if left() < 5 or master.separate(1e-8) == 0:
                break
    if master.x is not None:
        for r in range(5):
            if left() < 3:
                break
            save(sweep(master.round(r != 0), master.cap, 3))

def local_block(seconds, cap, source):
    until = min(END - 0.6, time.monotonic() + seconds)
    x = sweep(source, cap, 3)
    save(x)
    score = evaluate(x)[0]
    local = x.copy()
    localval = score
    stagnant = 0
    it = 0
    while time.monotonic() < until and left() > 0.8:
        it += 1
        noise = 10.0 ** rng.uniform(-5.3, -2.9) if stagnant > 4 and it % 4 == 0 else 0.0
        y = slot_move(x, cap, noise, int(rng.choice([45, 75, 110, 155])), int(rng.integers(4)))
        y = sweep(y, cap, 3)
        val = evaluate(y)[0]
        if val > localval + 1e-10:
            localval, local = val, y.copy()
            save(y)
            stagnant = 0
        else:
            stagnant += 1
        if val >= score - 1e-10 or (noise and val > localval - max(0.002, 90.0 * noise)):
            x, score = y, val
        if stagnant > 14:
            x = local.copy()
            size = int(rng.integers(4, min(n, 85)))
            idx = rng.choice(n, size=size, replace=False)
            x[idx, rng.integers(0, 2, size=size)] = m
            x.sort(axis=1)
            x = sweep(x, cap, 3)
            score = evaluate(x)[0]
            stagnant = 0
    return local

# Optimize a two-exposure core first. Then rebuild the relaxation with
# the actual exposure limit, retaining useful columns but not the
# two-exposure-only inequalities.
core = None
full = None
if HAVE_GP and left() > 15:
    try:
        core = Master(2)
        core.init()
        column_generation(core, min(950.0, left() * 0.35), 110, True)
        if core.x is None:
            core = None
        else:
            for ep, width in enumerate((3, 7, 15)):
                if left() < 8:
                    break
                integer_search(core, min([75.0, 140.0, 210.0][ep], left() * 0.12), width, ep, 2)
                save(sweep(best2, 2, 4))
                save(sweep(best2, A, 4))
                if core.obj - bestval2 < 2e-7:
                    break
            if left() > 30 and core.obj - bestval2 > 1e-8:
                core.add_sol(best2)
                if core.solve(min(40.0, left() * 0.04)):
                    tab = core.table()
                    gap = max(1e-6, core.obj - bestval2)
                    core.price(tab, True, False, 12, min(0.003, gap))
                    if left() > 20:
                        core.solve(min(55.0, left() * 0.05))
                        integer_search(core, min(180.0, left() * 0.13), 24, 4, 2)
                        save(sweep(best2, A, 4))
    except Exception:
        traceback.print_exc(file=sys.stderr)
        if core is not None and core.x is None:
            core = None

if left() > 4:
    local_block(min(12.0, left() * 0.04), A, best)

if HAVE_GP and left() > 25:
    try:
        full = Master(A)
        full.init(core)
        column_generation(full, min(860.0, left() * 0.40), 100, True)
        if full.x is None:
            full = None
        else:
            for ep, width in enumerate((3, 6, 11, 20, 32)):
                if left() < 6:
                    break
                duration = min([65.0, 120.0, 190.0, 250.0, 325.0][ep], left() * (0.18 if ep < 3 else 0.28))
                integer_search(full, duration, width, 10 + ep, A)
                save(sweep(best, A, 5))
                if full.obj - bestval < 2e-7:
                    break
                if ep in (1, 3) and left() > 20:
                    full.add_sol(best)
                    if full.solve(min(45.0, left() * 0.08)):
                        tab = full.table()
                        full.separate(1e-8)
                        full.price(tab, True, False, 8, min(0.002, max(1e-6, full.obj - bestval)))
                        full.solve(min(55.0, left() * 0.08))
    except Exception:
        traceback.print_exc(file=sys.stderr)
        if full is not None and full.x is None:
            full = None

# Additional neighborhoods combine the best integral policy with the
# support of the unrestricted LP and near-zero reduced-cost columns.
if left() > 10 and (full is not None or core is not None):
    try:
        master = full if full is not None else core
        stagnant = 0
        for ep in range(24):
            if left() < 7:
                break
            before = bestval
            if master.cap == A and master.obj - bestval < 1e-7 and ep >= 2:
                break
            if ep % 3 == 0:
                loc = local_block(min(10.0, left() * 0.035), A, best)
                master.add_sol(loc)
            master.add_sol(best)
            master.add_sol(best2)
            if left() > 15 and ep % 2 == 0:
                if master.solve(min(45.0, left() * 0.08)):
                    tab = master.table()
                    newcuts = master.separate(1e-8)
                    added = 0
                    if ep <= 8 and len(master.v) < 190000:
                        if ep in (2, 6) and left() > 90:
                            added, _, _ = master.exhaustive_price(tab, near=min(0.0005, max(1e-6, master.obj - bestval)), maxadd=6, deadline=time.monotonic() + min(55.0, 0.12 * left()))
                        else:
                            added, _ = master.price(tab, True, False, 5, min(0.001, max(1e-6, master.obj - bestval)))
                    if newcuts + added and left() > 10:
                        master.solve(min(55.0, left() * 0.1))
            width = [8, 15, 25, 40, 12, 22, 32, 50][ep % 8]
            fix = [0.0, 0.35, 0.0, 0.55, 0.15, 0.0][ep % 6]
            radius = [None, None, 60, None, 120, 35][ep % 6]
            duration = min(270.0, max(2.0, left() * (0.19 if ep < 5 else 0.28)))
            integer_search(master, duration, width, 30 + ep, A, fix, radius)
            if left() > 2:
                save(sweep(best, A, 5))
            if bestval <= before + 1e-9:
                stagnant += 1
            else:
                stagnant = 0
            if stagnant >= 7:
                break
    except Exception:
        traceback.print_exc(file=sys.stderr)

# Keep an exported feasible incumbent even if no mathematical solver
# license is available, or if the optimization clock is almost spent.
if left() > 2:
    stale = 0
    loops = 0
    while left() > 2 and stale < 14:
        loops += 1
        before = bestval
        cap = A if loops % 3 else 2
        src = best.copy() if cap == A else best2.copy()
        if loops % 4 == 0:
            idx = rng.choice(n, size=max(1, n // 12), replace=False)
            src[idx] = m
        local_block(min(24.0, left() - 1.0), cap, src)
        if bestval > before + 1e-9:
            stale = 0
        else:
            stale += 1
        if full is not None and loops >= 7:
            break
if left() > 0.5:
    save(sweep(best, A, 4))
