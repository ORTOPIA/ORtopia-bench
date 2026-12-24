import hashlib
import json
import math
import os
import random
import struct
import time


class Stop(Exception):
    pass


def encode(x):
    return json.dumps(x, separators=(",", ":"))


class Oracle:
    def __init__(self, public, history, deadline):
        self.n = len(public["groups"])
        self.d = public["dimension"]
        self.total = public["max_tick"]
        self.ramp = public["ramp"]
        self.cap = public["specialist_cap"]
        self.limit = public["budget"]
        self.batchcap = min(public["batch_cap"], 64)
        self.deadline = deadline
        self.u = self.total // self.d
        self.row = (self.u,) * self.d
        self.base = (self.row,) * self.n
        self.packer = struct.Struct("<" + "H" * (1 + self.d))
        self.basehash = 0
        self.adj = [[] for _ in self.base]
        self.edges = [[], []]
        self.chains = []
        for g, group in enumerate(public["groups"]):
            self.basehash ^= self.rowhash(g, self.row)
            if g == 0 or group[:2] != public["groups"][g - 1][:2]:
                self.chains.append([])
            else:
                self.adj[g].append(g - 1)
                self.adj[g - 1].append(g)
                self.edges[(len(self.chains[-1]) - 1) % 2].append((g - 1, g))
            self.chains[-1].append(g)
        self.coords = [tuple(math.log(float(x)) for x in a) for a in public["groups"]]
        self.states = []
        self.scores = []
        self.hashes = []
        self.seen = {}
        self.totals = {}
        self.obs = [{} for _ in self.base]
        self.anchor_counts = {}
        self.best = None
        self.size = 0

        for batch in history:
            self.size += 3
            for parent, changes, score in batch:
                edits = [(r[0], tuple(r[1:])) for r in changes]
                h, state = self.materialize(parent, edits)
                self.record(parent, edits, h, state, score)
                self.size += len(encode([parent, changes, score])) + 2

    def rowhash(self, g, row):
        return int.from_bytes(
            hashlib.blake2b(self.packer.pack(g, *row), digest_size=16).digest(),
            "little",
        )

    def materialize(self, parent, edits):
        old = self.base if parent < 0 else self.states[parent]
        h = self.basehash if parent < 0 else self.hashes[parent]
        state = list(old)
        for g, row in edits:
            h ^= self.rowhash(g, old[g]) ^ self.rowhash(g, row)
            state[g] = row
        return h, tuple(state)

    def record(self, parent, edits, h, state, score):
        i = len(self.scores)
        self.scores.append(int(score))
        self.states.append(state)
        self.hashes.append(h)
        self.seen[h] = i
        if self.best is None or self.scores[i] < self.scores[self.best]:
            self.best = i
        if parent >= 0 and len(edits) == 1:
            g, b = edits[0]
            a = self.states[parent][g]
            ds = self.scores[i] - self.scores[parent]
            self.obs[g].setdefault(a, {})[b] = ds
            self.obs[g].setdefault(b, {})[a] = -ds
            w = max(abs(s - t) for s, t in zip(a, b))
            if 0 < w <= 10:
                self.anchor_counts[parent] = self.anchor_counts.get(parent, 0) + 1

    def check(self):
        if self.best is not None and time.monotonic() >= self.deadline:
            raise Stop

    def remaining(self):
        return self.limit - len(self.scores)

    def column_totals(self, parent):
        if parent < 0:
            return (self.n * self.u,) * self.d
        if parent not in self.totals:
            self.totals[parent] = tuple(map(sum, zip(*self.states[parent])))
        return self.totals[parent]

    def feasible(self, parent, edits):
        old = self.base if parent < 0 else self.states[parent]
        cols = list(self.column_totals(parent))
        new = dict(edits)
        for g, row in edits:
            if min(row) < 0 or sum(row) != self.total:
                return False
            for h in self.adj[g]:
                if max(abs(a - b) for a, b in zip(row, new.get(h, old[h]))) > self.ramp:
                    return False
            for j, v in enumerate(row):
                cols[j] += v - old[g][j]
        return max(cols) <= self.cap

    def ask(self, requests):
        answer = []
        for start in range(0, len(requests), self.batchcap):
            self.check()
            batch, meta = [], []
            pending = {}
            for parent, edits in requests[start:start + self.batchcap]:
                old = self.base if parent < 0 else self.states[parent]
                ed = []
                for g, row in edits:
                    row = tuple(map(int, row))
                    if row != old[g]:
                        ed.append((int(g), row))
                ed.sort()
                h, state = self.materialize(parent, ed)
                if h in self.seen:
                    answer.append(self.seen[h])
                    continue
                if h in pending:
                    answer.append(pending[h])
                    continue
                if self.remaining() <= len(batch) or not self.feasible(parent, ed):
                    answer.append(None)
                    continue
                req = [parent, [[g, *row] for g, row in ed]]
                length = len(encode(req)) + 36
                if self.size + length > 7_720_000:
                    answer.append(None)
                    continue
                i = len(self.scores) + len(batch)
                batch.append(req)
                meta.append((parent, ed, h, state))
                pending[h] = i
                answer.append(i)
                self.size += length
            if batch:
                print(encode(batch), flush=True)
                scores = json.loads(input())
                for item, score in zip(meta, scores):
                    self.record(*item, score)
        return answer


def sample_groups(o):
    # Include all chains in the initial spatial design.
    rng = random.Random(537281)
    ids = list(range(len(o.chains)))
    rng.shuffle(ids)
    out = []
    for k, i in enumerate(ids):
        ch = o.chains[i]
        out.append(ch[min(len(ch) - 1, int((k + .37) * len(ch) / len(ids)))])
    while len(out) < 28:
        def distance(g):
            x, y, z = o.coords[g]
            return min((x-a)**2 + 2*(y-b)**2 + .55*(z-c)**2
                       for a, b, c in (o.coords[h] for h in out))
        out.append(max(range(o.n), key=distance))
    return sorted(out)


def transfer_candidates(o, parent, order, gradient, diag, rank, trust, rng, noise):
    state = o.states[parent]
    totals = o.column_totals(parent)
    result = []
    for g in order:
        row = state[g]
        low = [0] * o.d
        high = [min(o.total, row[j] + o.cap - totals[j]) for j in range(o.d)]
        for nb in o.adj[g]:
            other = state[nb]
            low = [max(a, b - o.ramp) for a, b in zip(low, other)]
            high = [min(a, b + o.ramp) for a, b in zip(high, other)]
        y = list(row)
        slope = list(gradient[g])
        if noise:
            sd = (sum(v*v for v in slope) / o.d)**.5
            slope = [v + rng.gauss(0, noise * max(sd, .08)) for v in slope]
        lam = diag[g]
        r = rank[g]
        left = trust
        for _ in range(12):
            adds = [j for j in range(o.d) if y[j] < high[j]]
            subs = [j for j in range(o.d) if y[j] > low[j]]
            if not adds or not subs or left <= 0:
                break
            j = min(adds, key=slope.__getitem__)
            k = max(subs, key=slope.__getitem__)
            gap = slope[k] - slope[j]
            if gap <= 1e-10 or j == k:
                break
            dr = r[j] - r[k]
            step = min(left, high[j]-y[j], y[k]-low[k],
                       max(1, round(gap / max(1e-12, 2*lam + dr*dr))))
            y[j] += step
            y[k] -= step
            left -= step
            for p in range(o.d):
                slope[p] += step * dr * r[p]
            slope[j] += lam * step
            slope[k] -= lam * step
        if tuple(y) != row:
            dv = [a-b for a, b in zip(y, row)]
            val = -sum(a*b for a, b in zip(gradient[g], dv))
            val -= .5*(lam*sum(a*a for a in dv) +
                       sum(a*b for a, b in zip(r, dv))**2)
            result.append((val, g, tuple(y)))
    return result


def test_and_merge(o, parent, candidates):
    ids = o.ask([(parent, [(g, row)]) for _, g, row in candidates])
    improvements = sorted(
        (o.scores[i], g, row, i)
        for (_, g, row), i in zip(candidates, ids)
        if i is not None and o.scores[i] < o.scores[parent]
    )
    if not improvements:
        return False
    st = list(o.states[parent])
    cols = list(o.column_totals(parent))
    edits = []
    for _, g, row, _ in improvements:
        if any(max(abs(x-y) for x, y in zip(row, st[h])) > o.ramp for h in o.adj[g]):
            continue
        dc = [x-y for x, y in zip(row, st[g])]
        if any(x+y > o.cap for x, y in zip(cols, dc)):
            continue
        cols = [x+y for x, y in zip(cols, dc)]
        st[g] = row
        edits.append((g, row))
    if len(edits) > 1:
        o.ask([(parent, edits)])
    return True


def fallback(o, baseline):
    rng = random.Random(7537)
    d, n = o.d, o.n
    probes = []
    gs = sample_groups(o)
    if o.remaining() >= 700:
        for g in gs:
            for j in range(d - 1):
                row = list(o.row)
                row[j] += 1
                row[-1] -= 1
                probes.append((baseline, [(g, row)]))
        o.ask(probes[:max(0, o.remaining() - 550)])
    samples = {}
    for g in range(n):
        obs = o.obs[g].get(o.row, {})
        vals = [0.0] * d
        found = 0
        for j in range(d-1):
            r = list(o.row)
            r[j] += 1
            r[-1] -= 1
            score = obs.get(tuple(r))
            if score is not None:
                vals[j] = float(score)
                found += 1
        if found == d-1:
            avg = sum(vals)/d
            vals = [v-avg for v in vals]
            norm = max(1., (sum(v*v for v in vals)/d)**.5)
            samples[g] = [v/norm for v in vals]
    prior = []
    for g, pos in enumerate(o.coords):
        if not samples:
            prior.append([0.0]*d)
        else:
            nearest = sorted(samples, key=lambda h: sum((a-b)**2 for a,b in
                             zip(pos, o.coords[h])))[:4]
            prior.append([sum(samples[h][j] for h in nearest)/len(nearest) for j in range(d)])
    last = [0]*n
    for cycle in range(65):
        o.check()
        if o.remaining() < 2 or o.size >= 7_685_000:
            break
        parent = o.best
        grad = []
        for g in range(n):
            v = [x + rng.gauss(0, .25 + min(1.25,.09*cycle)) for x in prior[g]]
            row = o.states[parent][g]
            dat = o.obs[g].get(row, {})
            for target, ds in dat.items():
                delta = [a-b for a,b in zip(target,row)]
                norm = sum(x*x for x in delta)
                if not norm or not ds:
                    continue
                s = sum(x*y for x,y in zip(delta,v))
                desired = math.copysign(.65*norm**.5, ds)
                v = [x + .45*(desired-s)*y/norm for x,y in zip(v,delta)]
            grad.append(v)
        cand = transfer_candidates(o, parent, range(n), grad, [.003]*n,
                                   [[0.]*d]*n, max(28, 350-10*cycle), rng, 0.)
        cand.sort(key=lambda x: x[0] / (1+last[x[1]])**1.2, reverse=True)
        cand = cand[:min(o.remaining()-1, 120 if cycle else 290)]
        if not cand:
            break
        for _, g, _ in cand:
            last[g] += 1
        test_and_merge(o, parent, cand)


class Model:
    def __init__(self, o, np):
        self.o = o
        self.np = np
        self.u = np.asarray(o.base, dtype=float)
        self.coords = np.asarray(o.coords)
        self.edge_sets = [
            (np.asarray([i for i, j in ed], dtype=int),
             np.asarray([j for i, j in ed], dtype=int))
            for ed in o.edges if ed
        ]
        self.basis = None
        self.C = None
        self.scale = 1.
        self.fit_calls = 0

    def simplex(self, a):
        np = self.np
        q = np.sort(a, axis=1)[:, ::-1]
        t = (np.cumsum(q, axis=1) - self.o.total) / np.arange(1, self.o.d+1)
        return np.maximum(0, a-np.max(t, axis=1)[:, None])

    def to_integer(self, a):
        np, o = self.np, self.o
        a = np.asarray(a, dtype=float)
        a = self.simplex(a)
        uniform = o.n * o.u
        maxdiff = max(float(np.max(np.abs(a[i]-a[j]))) for i,j in self.edge_sets)
        maxsum = float(np.max(a.sum(axis=0)))
        alpha = 1.
        if maxdiff > o.ramp-1.98:
            alpha = min(alpha, (o.ramp-1.98)/maxdiff)
        if maxsum > o.cap-o.n-1:
            alpha = min(alpha, (o.cap-o.n-1-uniform)/(maxsum-uniform))
        a = o.u + alpha * (a-o.u)
        q = np.floor(a).astype(int)
        left = o.total - q.sum(axis=1)
        order = np.argsort(q-a, axis=1, kind="stable")
        q[np.arange(o.n)[:, None], order] += np.arange(o.d)[None, :] < left[:, None]
        return tuple(map(tuple, q.tolist()))

    def local_data(self, g, row, limit=10):
        items = []
        for nxt, value in self.o.obs[g].get(row, {}).items():
            delta = [b-a for a,b in zip(row,nxt)]
            m = max(map(abs, delta))
            if 0 < m <= limit:
                items.append((delta, value))
        return items

    def fit_gradient(self, data, prior, covariance=None):
        np = self.np
        if not data:
            return np.array(prior, copy=True)
        C = self.C if covariance is None else covariance
        D = np.asarray([a for a,b in data], dtype=float)
        lens = np.linalg.norm(D, axis=1)
        y = np.asarray([b for a,b in data], dtype=float) / (lens*self.scale)
        X = D/lens[:, None]
        if len(X) > 78:
            sel = np.argsort(lens)[:78]
            X, y, lens = X[sel], y[sel], lens[sel]
        W = X @ C
        acc = W @ X.T
        ii = np.arange(len(X))
        acc[ii, ii] += 0.00004 + (lens*.0008)**2
        return prior + W.T @ np.linalg.solve(acc, y-X @ prior)

    def train(self):
        o, np = self.o, self.np
        full = {}
        counts = []
        for g in range(o.n):
            data = self.local_data(g, o.row)
            counts.append(len(data))
            if len(data) >= o.d-1:
                D, ys = zip(*data)
                x, _, rank, _ = np.linalg.lstsq(D, np.asarray(ys, float), rcond=1e-8)
                if rank >= o.d-2:
                    full[g] = x-x.mean()
        if full:
            scale = np.median([np.linalg.norm(x)/math.sqrt(o.d) for x in full.values()])
        else:
            rough = [abs(s)/math.sqrt(sum(x*x for x in a)) for g in range(o.n)
                     for a,s in self.local_data(g, o.row) if s]
            scale = np.median(rough) if rough else 1.
        self.scale = max(1., float(scale))
        tensor = np.asarray(list(full.values()), dtype=float).reshape((-1, o.d)) / self.scale
        if len(tensor) >= 3:
            _, singular, vt = np.linalg.svd(tensor, full_matrices=False)
            k = min(12, len(vt), o.d-1)
            self.basis = vt[:k]
            weights = np.minimum(40., singular[:k]**2 / max(1,len(tensor)))
            self.C = (self.basis.T * weights) @ self.basis + .09*np.eye(o.d)
            x = self.coords[:, None, :] - self.coords[np.array(list(full))][None, :, :]
            w = np.exp(-np.minimum(90., np.sum(x*x*np.array([3.5, 8., 2.3]), axis=2)))
            prior = .68*(w @ tensor)/(w.sum(axis=1)[:, None]+.4)
        else:
            rng = np.random.default_rng(537)
            a = rng.normal(size=(o.d, 12))
            a -= a.mean(axis=0)
            self.basis = np.linalg.qr(a)[0].T
            self.C = np.eye(o.d)
            prior = np.zeros_like(self.u)
        ans = np.array([self.fit_gradient(self.local_data(g,o.row),prior[g])
                        for g in range(o.n)])
        return ans, counts

    def direct(self, v, limit):
        np = self.np
        v = np.asarray(v, float)
        v = v-v.mean()
        m = np.max(np.abs(v))
        if m < 1e-12:
            return None
        q = v*(limit/m)
        d = np.floor(q).astype(int)
        d[np.argsort(d-q)[:max(0, -int(d.sum()))]] += 1
        return d

    def probe(self, center, grad, desired, allowance, local=False):
        np, o = self.np, self.o
        if allowance <= 0:
            return
        state = o.states[center]
        all_dirs = []
        for sign in [1, -1]:
            for v in self.basis[:10]:
                q = self.direct(sign*v, 4 if local else 8)
                if q is not None:
                    all_dirs.append(q)
        req = []
        # Probe in sweeps so a partial budget covers the most groups possible.
        pool = []
        for g, row in enumerate(state):
            data = self.local_data(g,row)
            if len(data) >= max(desired+3, 12):
                continue
            mat = np.array([dx for dx, ds in data], dtype=float).reshape((-1,o.d))
            dirs = list(all_dirs)
            if local:
                move = np.asarray(row)-o.u
                for v in (grad[g], move):
                    v = self.direct(v, 4)
                    if v is not None:
                        dirs.extend([v,-v])
            scores = []
            if len(mat):
                _, s, V = np.linalg.svd(mat, full_matrices=False)
                V = V[s > .12]
            else:
                V = np.empty((0,o.d))
            k = min(len(V), desired)
            if k >= desired:
                continue
            cols = o.column_totals(center)
            lo = np.zeros(o.d)
            hi = np.minimum(o.total, np.asarray(row) + o.cap - np.asarray(cols))
            for h in o.adj[g]:
                lo = np.maximum(lo, np.asarray(state[h])-o.ramp)
                hi = np.minimum(hi, np.asarray(state[h])+o.ramp)
            for j,d in enumerate(dirs):
                nxt = np.asarray(row)+d
                if np.all(nxt>=lo) and np.all(nxt<=hi):
                    scores.append((j, d, tuple(nxt.tolist())))
            for s in range(k, desired):
                best = None
                for j,d,nxt in scores:
                    res = d - (V @ d) @ V
                    den = float(d@d)
                    priority = float(res @ self.C @ res)/max(1.,den)
                    if best is None or priority > best[0]:
                        best = (priority, res, nxt)
                if best is None or best[0] < .055:
                    break
                res, nxt = best[1:]
                V = np.vstack((V, res/np.linalg.norm(res)))
                importance = min(3., float(np.linalg.norm(grad[g]))/math.sqrt(o.d))
                pool.append((s, -importance, g, nxt))
        pool.sort()
        for _, _, g, nxt in pool[:allowance]:
            req.append((center, [(g,nxt)]))
        o.ask(req)

    def project_model(self, center, grad, diag, ranks, iters=370):
        np, o = self.np, self.o
        c = np.asarray(center, dtype=float)
        g = np.asarray(grad, dtype=float)
        lam = np.asarray(diag, dtype=float)[:, None]
        h = np.asarray(ranks, dtype=float)
        hs = (h*h).sum(axis=1)[:, None]
        K = 2+len(self.edge_sets)
        rho = float(np.clip(2.8*np.median(lam)+.002, .003, .07))
        z = [c.copy() for _ in range(K)]
        duals = [np.zeros_like(c) for _ in range(K)]
        zsum = K*c
        usum = np.zeros_like(c)
        for it in range(iters):
            if it % 32 == 0:
                o.check()
            den = lam + K*rho
            y = (rho*(zsum-usum-K*c)-g)/den
            y -= h*((h*y).sum(axis=1)[:,None]/(den+hs))
            x = c+y
            oldsum = zsum
            z[0] = self.simplex(x+duals[0])
            a = x+duals[1]
            z[1] = a-np.maximum(0, a.sum(axis=0)-(o.cap-o.n-2))/o.n
            for p,(i,j) in enumerate(self.edge_sets,2):
                a = x+duals[p]
                diff = a[i]-a[j]
                step = (diff-np.clip(diff, -(o.ramp-2.), o.ramp-2.))*.5
                a[i] -= step
                a[j] += step
                z[p] = a
            for k in range(K):
                duals[k] += x-z[k]
            zsum = sum(z)
            usum = sum(duals)
            if it % 36 == 35:
                primal = math.sqrt(sum(float(np.sum((x-a)**2)) for a in z))
                dual = rho*float(np.linalg.norm(zsum-oldsum))
                factor = 1.
                if primal > 4.5*dual and rho < .25:
                    factor = 1.55
                elif dual > 5.5*primal and rho > .0007:
                    factor = 1/1.45
                if factor != 1:
                    rho *= factor
                    for k in range(K):
                        duals[k] /= factor
                    usum /= factor
        return self.to_integer(z[0])

    def search(self, parent, target, fractions):
        np, o = self.np, self.o
        c = np.asarray(o.states[parent], dtype=float)
        dx = np.asarray(target, dtype=float)-c
        if not np.any(dx):
            return parent
        requests = []
        for f in fractions:
            state = target if f == 1. else self.to_integer(c+f*dx)
            requests.append((parent,list(enumerate(state))))
        ids = o.ask(requests)
        data = [(0.,parent)] + [(f,i) for f,i in zip(fractions,ids) if i is not None]
        k = min(range(len(data)), key=lambda j:o.scores[data[j][1]])
        best = data[k][1]
        if 0 < k < len(data)-1 and o.remaining() > 2 and o.size < 7_300_000:
            a,b,c0 = data[k-1:k+2]
            x,y,z = a[0], b[0], c0[0]
            l = (o.scores[b[1]]-o.scores[a[1]])/(y-x)
            r = (o.scores[c0[1]]-o.scores[b[1]])/(z-y)
            q = (r-l)/(z-x)
            if q > 0:
                opt = .5*(x+y-l/q)
                if x+.015 < opt < z-.015 and abs(opt-y)>.045:
                    pt = self.to_integer(c+opt*dx)
                    i = o.ask([(parent,list(enumerate(pt)))])[0]
                    if i is not None and o.scores[i]<o.scores[best]:
                        best = i
        return best

    def estimate_curve(self, baseline, grad):
        np, o = self.np, self.o

        def slopes():
            estimates = [[] for _ in range(o.n)]
            for g in range(o.n):
                obs = o.obs[g].get(o.row,{})
                for row, score in obs.items():
                    v = np.asarray(row, float)-o.u
                    maxabs = int(np.max(np.abs(v)))
                    if maxabs <= 10:
                        continue
                    second = tuple(2*x-o.u for x in row)
                    if second in obs:
                        curv = (obs[second]-2*score)/self.scale
                        den = float(v@v)
                        if curv >= 0 and den > 0:
                            estimates[g].append((v,curv/den))
            return estimates

        history = slopes()
        nvalid = sum(bool(v) for v in history)
        if nvalid < o.n and o.remaining() > 1850:
            sizes = np.linalg.norm(grad, axis=1)
            indices = np.argsort(-sizes)
            req = []
            cap = min(2*(o.n-nvalid), max(0, o.remaining()-1700))
            for g in indices:
                if history[g] or len(req)+2 > cap:
                    continue
                v = -grad[g]
                den = max(1e-12, -float(v.min())/49., float(v.max())/118.)
                d = self.direct(v, max(1,int(float(np.max(np.abs(v)))/den)))
                if d is None or np.min(d)<-o.u//2 or np.max(d)>o.ramp//2:
                    continue
                req.append((baseline, [(g,tuple((o.u+d).tolist()))]))
                req.append((baseline, [(g,tuple((o.u+2*d).tolist()))]))
            o.ask(req)
            history = slopes()

        typical = float(np.median([h for data in history for v,h in data if h>1e-8])) \
            if any(h>1e-8 for data in history for v,h in data) else .0018
        typical = max(.00012, min(.06,typical))
        norms = np.linalg.norm(grad,axis=1)
        diag = .00015 + .00035*norms/math.sqrt(o.d) + .16*typical
        rank = np.zeros_like(grad)
        for g in range(o.n):
            direction = grad[g]/max(1e-12,norms[g])
            if history[g]:
                v, q = max(history[g], key=lambda x: float(x[0]@x[0]))
                q = min(.25,q)
                diag[g] += .14*q
                p = float(direction@v)**2/max(1e-12,float(v@v))
                eig = min(.48,max(0.,q-diag[g])/max(.12,p))
            else:
                eig = .75*typical
            rank[g] = math.sqrt(eig)*direction
        return diag, rank, typical

    def recenter(self, anchor, baseg, diag, ranks, typical):
        np, o = self.np, self.o
        st = o.states[anchor]
        travel = np.asarray(st,dtype=float)-self.u
        prior = baseg + diag[:,None]*travel + ranks*(ranks*travel).sum(axis=1)[:,None]
        local = prior.copy()
        newd = np.array(diag,copy=True)
        newr = np.array(ranks,copy=True)
        for g in range(o.n):
            dat = self.local_data(g,st[g])
            if not dat:
                continue
            local[g] = self.fit_gradient(dat, prior[g])
            x = travel[g]
            y = local[g]-baseg[g]
            x2, xy, y2 = float(x@x), float(x@y), float(y@y)
            if len(dat) >= 2 and x2 > 80 and xy > max(.00012*x2, .035*math.sqrt(x2*y2)):
                lam = .00018+.12*typical + .23*min(.045,xy/x2)
                diff = y-lam*x
                sec = float(diff@x)
                if sec > .25*xy:
                    mag = min(.48, .85*float(diff@diff)/sec)
                    newd[g] = lam
                    newr[g] = math.sqrt(mag)*diff/max(1e-12,float(np.linalg.norm(diff)))
        return local, newd, newr

    def polish(self, center, gradient, diag, rank):
        np, o = self.np, self.o
        rng = random.Random(537669)
        center_st = np.asarray(o.states[center],float)
        tested = [0]*o.n
        stalled = 0
        for cycle in range(30):
            o.check()
            if o.remaining()<2 or o.size>7_670_000:
                break
            parent = o.best
            cur = o.states[parent]
            x = np.asarray(cur,dtype=float)-center_st
            slope = gradient+diag[:,None]*x+rank*(rank*x).sum(axis=1)[:,None]
            for g in range(o.n):
                data = self.local_data(g,cur[g])
                if data:
                    slope[g] = self.fit_gradient(data, slope[g])
                other = o.obs[g].get(cur[g],{})
                for nxt, ds in other.items():
                    v = np.asarray(nxt,dtype=float)-cur[g]
                    if np.max(np.abs(v)) <= 10:
                        continue
                    v2 = float(v@v)
                    model = float(v@slope[g])+.5*(diag[g]*v2+float(rank[g]@v)**2)
                    err = ds/self.scale-model
                    slope[g] += .60*np.clip(err,-1.5*math.sqrt(v2),1.5*math.sqrt(v2))*v/v2
            candidates = transfer_candidates(
                o,parent,range(o.n),slope,diag,rank,
                [345,180,245,115,300,78][cycle%6],rng,
                0.0 if cycle<2 else min(.95,.13+.065*cycle)
            )
            candidates.sort(key=lambda a:a[0]/(1+tested[a[1]])**1.6,reverse=True)
            used = []
            for q,g,row in candidates:
                if row not in o.obs[g].get(cur[g],{}):
                    used.append((q,g,row))
            used = used[:min(o.remaining()-1, 300 if cycle==0 else 136)]
            if not used:
                stalled += 1
            else:
                for _,g,_ in used:
                    tested[g] += 1
                improved = test_and_merge(o,parent,used)
                stalled = 0 if improved else stalled+1
            if stalled >= 5:
                break


def solve(o, baseline, np):
    m = Model(o,np)
    if o.remaining() <= 1:
        return

    # Reuse any baseline experiments already in the transcript.
    groups = sample_groups(o)
    complete = sum(len(m.local_data(g,o.row))>=o.d-1 for g in range(o.n))
    if complete < 23 and o.remaining() >= 1450:
        req = []
        for g in sorted(groups,key=lambda g: -len(m.local_data(g,o.row))):
            for j in range(o.d-1):
                row = list(o.row)
                row[j] += 1
                row[-1] -= 1
                if tuple(row) not in o.obs[g].get(o.row,{}):
                    req.append((baseline, [(g,row)]))
        o.ask(req[:max(0,o.remaining()-850)])

    grad, counts = m.train()
    short = sum(c < 6 for c in counts)
    baseline_target = min(6, len(m.basis))
    budget = min(short*baseline_target, max(0,o.remaining()-1000))
    if short and budget > 100 and (o.remaining()>1800 or complete<10):
        m.probe(baseline,grad,baseline_target,budget)
        grad, counts = m.train()

    diag, rank, typical = m.estimate_curve(baseline,grad)
    local_center, local_grad, local_diag, local_rank = baseline, grad, diag, rank

    previous = [(v,i) for i,v in o.anchor_counts.items()
                if i != baseline and v >= 120 and o.states[i] != o.base]
    if o.remaining() >= 5 and o.size < 7_100_000:
        target = m.project_model(o.base,grad,diag,rank,400)
        m.search(baseline,target,[.32,.57,.81,1.])
        if o.remaining()>550 and o.size<5_900_000:
            target2 = m.project_model(o.base,grad,diag*.46,rank*.78,430)
            m.search(o.best,target2,[.47,.76,1.])

    if previous and o.remaining() >= 4:
        base_score = o.scores[baseline]
        best_gain = max(1,base_score-o.scores[o.best])
        keep = [(v,i) for v,i in previous if o.scores[i] <= base_score-.6*best_gain]
        if keep:
            _,anchor = max(keep,key=lambda x:x[0]*(.2+max(0.,
                           (base_score-o.scores[x[1]])/best_gain)))
            local_grad,local_diag,local_rank = m.recenter(anchor,grad,diag,rank,typical)
            local_center = anchor
            if o.size<7_050_000:
                target = m.project_model(o.states[anchor],local_grad,local_diag,local_rank,450)
                m.search(o.best,target,[.36,.67,1.])

    for round_id in range(2):
        rem = o.remaining()
        if rem < 610 or o.size > 6_350_000:
            break
        if round_id == 1 and rem < 1500:
            break
        best = o.best
        a = .965* np.asarray(o.states[best],float) + .035*m.u
        anchor = o.ask([(best,list(enumerate(m.to_integer(a))))])[0]
        if anchor is None:
            break
        allowance = min(6*o.n,rem-(445 if round_id==0 else 625))
        desired = min(6, max(2, int(math.ceil(allowance/o.n))))
        m.probe(anchor,local_grad,desired,max(0,allowance),True)
        ng,nd,nr = m.recenter(anchor,grad,diag,rank,typical)
        if local_center != baseline:
            old_dx = np.asarray(o.states[anchor],float)-np.asarray(o.states[local_center],float)
            pred = local_grad+local_diag[:,None]*old_dx
            pred += local_rank*(local_rank*old_dx).sum(axis=1)[:,None]
            for g in range(o.n):
                row = o.states[anchor][g]
                data = m.local_data(g,row)
                ng[g] = m.fit_gradient(data, .58*pred[g]+.42*ng[g])
                if not data:
                    nd[g] = local_diag[g]
                    nr[g] = local_rank[g]
        local_center,local_grad,local_diag,local_rank = anchor,ng,nd,nr
        target = m.project_model(o.states[anchor],ng,nd,nr,460)
        best = o.best
        m.search(best,target,[.27,.52,.77,1.])
        if o.remaining()>270 and o.size<6_400_000:
            target = m.project_model(o.states[anchor],ng,nd*2.6,nr*1.08,400)
            m.search(o.best,target,[.48,.82,1.])

    m.polish(local_center,local_grad,local_diag,local_rank)


def main():
    start = time.monotonic()
    public = json.loads(input())
    print(encode({"resume": True}), flush=True)
    history = json.loads(input())
    seconds = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3000"))
    deadline = start + max(1., seconds-min(20.,max(3.,seconds*.055)))
    o = Oracle(public,history,deadline)
    del history
    try:
        baseline = o.seen.get(o.basehash)
        if baseline is None:
            baseline = o.ask([(-1,[])])[0]
        if baseline is not None and o.remaining() > 1 and o.size < 7_700_000:
            for env in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS",
                        "NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
                os.environ[env] = "1"
            try:
                import numpy as np
            except ImportError:
                fallback(o,baseline)
            else:
                try:
                    solve(o,baseline,np)
                except (ArithmeticError, np.linalg.LinAlgError):
                    fallback(o,baseline)
    except Stop:
        pass
    if o.best is not None:
        print(encode({"done": o.best}),flush=True)


if __name__ == "__main__":
    main()
