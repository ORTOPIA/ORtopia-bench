import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ["ORTOPIA_SECONDS_LEFT"])
for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
              "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_name] = "2"

import json
import math
from fractions import Fraction

import numpy as np
from scipy.linalg import solve
from scipy.optimize import minimize


N_TICKS = 1048576
LD = np.longdouble


def flow_cut(unary, couplings, implications=()):
    """Minimize a binary energy with negative pair coefficients."""
    unary = np.array(unary, dtype=float, copy=True)
    n = unary.size
    s, t = n, n + 1
    adj = [[] for _ in range(n + 2)]
    dst, cap = [], []

    def edge(i, j, forward, backward=0.):
        adj[i].append(len(dst))
        adj[j].append(len(dst) + 1)
        dst.extend((j, i))
        cap.extend((forward, backward))

    for i, j, c in couplings:
        if c > 1e-11:
            c *= .5
            unary[i] -= c
            unary[j] -= c
            edge(i, j, c, c)
    inf = 1. + np.abs(unary).sum()
    for i, j in implications:
        edge(i, j, inf)
    for i, v in enumerate(unary):
        if v > 0:
            edge(i, t, v)
        elif v < 0:
            edge(s, i, -v)

    eps = 1e-11
    while True:
        level = [-1] * (n + 2)
        level[s] = 0
        queue = [s]
        for i in queue:
            for e in adj[i]:
                j = dst[e]
                if level[j] == -1 and cap[e] > eps:
                    level[j] = level[i] + 1
                    queue.append(j)
        if level[t] == -1:
            return np.asarray(level[:n]) >= 0
        ptr = [0] * (n + 2)

        def push(i, amount):
            if i == t:
                return amount
            while ptr[i] < len(adj[i]):
                e = adj[i][ptr[i]]
                j = dst[e]
                if cap[e] > eps and level[j] == level[i] + 1:
                    z = push(j, min(amount, cap[e]))
                    if z > eps:
                        cap[e] -= z
                        cap[e ^ 1] += z
                        return z
                ptr[i] += 1
            return 0.

        while push(s, inf) > eps:
            pass


def box_quadratic(H, f, weight, upper):
    """Minimize x'Hx/2 - f'x over the box, scaling for discount weights."""
    d = np.sqrt(weight)
    M = H / d[:, None] / d[None, :]
    v = f / d
    up = upper * d
    n = v.size
    status = np.zeros(n, dtype=np.int8)
    x = np.zeros(n)
    for _ in range(25):
        free = status == 0
        x[status < 0] = 0.
        x[status > 0] = up[status > 0]
        if free.any():
            rhs = v[free] - M[np.ix_(free, ~free)] @ x[~free]
            x[free] = solve(M[np.ix_(free, free)], rhs,
                            assume_a="pos", check_finite=False)
        low = free & (x < 0.)
        high = free & (x > up)
        if low.any() or high.any():
            status[low] = -1
            status[high] = 1
        else:
            g = M @ x - v
            release = ((status < 0) & (g < -1e-9)) | ((status > 0) & (g > 1e-9))
            if not release.any():
                return x / d
            status[release] = 0
    x = np.clip(x, 0., up)
    g = M @ x - v

    def fun(y):
        My = M @ y
        return y @ (.5 * My + g), My + g

    ans = minimize(fun, np.zeros(n), jac=True, method="L-BFGS-B",
                   bounds=list(zip(-x, up - x)),
                   options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 250})
    return np.clip((x + ans.x) / d, 0., upper)


def optimize_ticks(H, f, x, step):
    """Use attractive quadratic interactions to polish the integer prices."""
    z = np.clip(np.rint(x / step).astype(np.int64), 0, N_TICKS)
    n = len(z)
    Hl = H.astype(LD)
    fl = f.astype(LD) / LD(step)
    di = H.diagonal()
    ii, jj = np.triu_indices(n, 1)
    pair = -H[ii, jj]
    mask = pair > 1e-11
    ii, jj, pair = ii[mask], jj[mask], pair[mask]
    for _ in range(12):
        g = Hl @ z.astype(LD) - fl
        best_d, best_q = None, LD(-1e-9)
        for direction in (1, -1):
            inds = np.flatnonzero(z < N_TICKS if direction == 1 else z > 0)
            if inds.size == 0:
                continue
            ids = np.full(n, -1, dtype=int)
            ids[inds] = np.arange(inds.size)
            ok = (ids[ii] >= 0) & (ids[jj] >= 0)
            edges = zip(ids[ii[ok]].tolist(), ids[jj[ok]].tolist(), pair[ok].tolist())
            take = flow_cut(direction * g[inds] + .5 * di[inds], edges)
            chosen = inds[take]
            if not chosen.size:
                continue
            q = direction * np.sum(g[chosen], dtype=LD)
            q += LD(.5) * np.sum(Hl[np.ix_(chosen, chosen)], dtype=LD)
            if q < best_q:
                best_d, best_q = (chosen, direction), q
        if best_d is None:
            break
        z[best_d[0]] += best_d[1]

    # A diagonally dominant attractive quadratic needs only the subset
    # moves above. Otherwise, if small, solve a proximity box by one cut.
    if np.min(H.sum(axis=1) / di) < -1e-10:
        radius = solve(H, .5 * di, assume_a="pos", check_finite=False)
        lo = np.minimum(z, np.maximum(0, np.ceil(x / step - radius - .001))).astype(int)
        hi = np.maximum(z, np.minimum(N_TICKS, np.floor(x / step + radius + .001))).astype(int)
        widths = hi - lo
        count = int(widths.sum())
        if 0 < count <= 900:
            at = np.cumsum(widths) - widths
            g0 = Hl @ lo.astype(LD) - fl
            un = np.concatenate([g0[i] + di[i] * (np.arange(w) + .5)
                                 for i, w in enumerate(widths) if w])
            arcs = [(at[i] + l, at[i] + l - 1)
                    for i, w in enumerate(widths) for l in range(1, w)]

            def pairs():
                for i, j, c in zip(ii, jj, pair):
                    for u in range(at[i], at[i] + widths[i]):
                        for v in range(at[j], at[j] + widths[j]):
                            yield u, v, c

            take = flow_cut(un, pairs(), arcs)
            trial = lo + np.bincount(np.repeat(np.arange(n), widths),
                                     weights=take.astype(float), minlength=n).astype(int)
            delta = (trial - z).astype(LD)
            if delta @ (Hl @ (z.astype(LD) + .5 * delta) - fl) < 0:
                z = trial
    return z


class Problem:
    def __init__(self, path):
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        with np.load(os.path.join(os.path.dirname(os.path.abspath(path)), "data.npz"),
                     allow_pickle=False) as arr:
            self.parameters = arr["parameters"].copy()
            self.audited_prefix = arr["audited_prefix"].copy()
        for attr, key in (("a", "base_slope"), ("b", "demand_intercept"),
                          ("gain", "gain_slope"), ("loss", "loss_slope"),
                          ("alpha", "memory"), ("gamma", "discount"),
                          ("r0", "initial_reference"), ("upper", "upper_price")):
            v = Fraction(data[key])
            setattr(self, attr, float(v))
            setattr(self, attr + "_l", LD(v.numerator) / LD(v.denominator))
        self.beta = 1. - self.alpha
        self.step = self.upper / N_TICKS
        self.period_cache = {}
        self.logg = math.log1p(self.gamma - 1.) if self.gamma > 0 else -math.inf

    def stationary(self, k):
        if k not in self.period_cache:
            j = np.arange(k)
            exponents = (j[:, None] - j[None, :] - 1) % k
            self.period_cache[k] = (self.beta / (1. - self.alpha ** k)
                                    * self.alpha ** exponents)
        return self.period_cache[k]

    def model(self, m, k, average=False):
        S = self.stationary(k)
        if average:
            return S, np.zeros(k), np.full(k, 1. / k)
        T = np.zeros((m + k, m + k))
        c = np.zeros(m + k)
        i, j = np.tril_indices(m, -1)
        T[i, j] = self.beta * self.alpha ** (i - 1 - j)
        c[:m] = self.r0 * self.alpha ** np.arange(m)
        kdisc = -math.expm1(self.logg * k)
        corr = (kdisc / (1. - (self.gamma * self.alpha) ** k)
                * self.alpha ** np.arange(k))
        T[m:, m:] = S - corr[:, None] * S[0]
        T[m:, :m] = corr[:, None] * (self.beta * self.alpha ** np.arange(m-1, -1, -1))
        c[m:] = corr * (self.r0 * self.alpha ** m)
        w = self.gamma ** np.arange(m + k, dtype=float)
        w[m:] /= kdisc
        return T, c, w

    def quad(self, model, word):
        T, c, w = model
        e = np.where(word, self.gain, self.loss)
        A = (w * e)[:, None] * T
        H = -(A + A.T)
        H.flat[::len(e) + 1] += 2. * w * (self.a + e)
        f = w * (self.b + e * c)
        return H, f

    def fit(self, model, word, iterations):
        T, c, w = model
        word = np.asarray(word, dtype=np.int8)
        best_val = -math.inf
        for _ in range(iterations):
            H, f = self.quad(model, word)
            x = box_quadratic(H, f, w, self.upper)
            val = float(x @ (f - .5 * (H @ x)))
            if val > best_val:
                best_val = val
                best = (val, word, x, H, f)
            new_word = (c + T @ x > x + 1e-11).astype(np.int8)
            if np.array_equal(word, new_word):
                break
            word = new_word
        return best

    def score(self, prefix, cycle):
        """Return the phasewise certificate and the actual infinite value."""
        alpha, gam = self.alpha_l, self.gamma_l
        U = self.upper_l / N_TICKS
        pr = np.asarray(prefix, dtype=LD) * U
        cy = np.asarray(cycle, dtype=LD) * U
        r = self.r0_l
        accum, disc = LD(0), LD(1)
        for p in pr:
            d = r - p
            accum += disc * p * (self.b_l - self.a_l * p +
                                 (self.gain_l if d > 0 else self.loss_l) * d)
            r = alpha * r + (1-alpha) * p
            disc *= gam
        q = alpha ** len(cy)
        G = gam ** len(cy)
        one_g = -np.expm1(len(cy) * np.log1p(gam - 1)) if gam > 0 else LD(1)
        one_gq = 1 - G * q
        steady = LD(0)
        for p in cy:
            steady = alpha * steady + (1-alpha) * p
        steady /= 1 - q
        z = r - steady
        cert = actual = accum
        for p in cy:
            d = steady - p
            gap_sum = d / one_g + z / one_gq
            base = (self.b_l - self.a_l * p) / one_g
            term = max(self.gain_l * gap_sum, self.loss_l * gap_sum)
            cert += disc * p * (base + term)
            if d != 0 and (d + z) * d < 0:
                if q == 0:
                    count = 1
                else:
                    count = max(1, int(np.ceil(np.log(abs(d / z)) / np.log(q))))
                if G > 0:
                    head = d * (-np.expm1(-count * -np.log(G))) / one_g
                else:
                    head = d
                if G*q > 0:
                    head += z * (-np.expm1(count * np.log(G*q))) / one_gq
                else:
                    head += z
                e1, e2 = ((self.gain_l, self.loss_l) if z > 0
                          else (self.loss_l, self.gain_l))
                term = e1 * head + e2 * (gap_sum - head)
            actual += disc * p * (base + term)
            disc *= gam
            steady = alpha * steady + (1-alpha) * p
            z *= alpha
        return cert, actual


class Bellman:
    """Convex piecewise-linear continuation and exact one-stage maximization."""
    def __init__(self, problem, n):
        self.p = problem
        self.grid = np.linspace(0., problem.upper, n)
        self.n = n

    def lines(self, val):
        g = self.grid
        slopes = np.diff(val) / np.diff(g)
        if np.any(np.diff(slopes) < 0):
            hull = []
            for i in range(self.n):
                while len(hull) >= 2:
                    j, k = hull[-2:]
                    if ((val[k] - val[j]) * (g[i] - g[k])
                            <= (val[i] - val[k]) * (g[k] - g[j])):
                        break
                    hull.pop()
                hull.append(i)
            g, v = g[hull], val[hull]
            slopes = np.diff(v) / np.diff(g)
            return slopes, v[:-1] - slopes * g[:-1]
        return slopes, val[:-1] - slopes * g[:-1]

    def update(self, lines, discount):
        p = self.p
        slopes, offs = lines
        cs = discount * p.beta * slopes
        rs = discount * p.alpha * slopes
        vs = discount * offs
        res = []
        # Within each branch, the maximizing continuation line index is
        # nondecreasing in the state, by increasing differences.
        for e in (p.loss, p.gain):
            values = np.empty(self.n)
            left = np.array([0])
            right = np.array([self.n - 1])
            first = np.array([0])
            last = np.array([len(slopes) - 1])
            sq = p.a + e
            while left.size:
                mid = (left + right) // 2
                cnt = last - first + 1
                starts = np.cumsum(cnt) - cnt
                rows = np.repeat(np.arange(mid.size), cnt)
                ids = np.arange(rows.size) + np.repeat(first - starts, cnt)
                r = self.grid[mid[rows]]
                lin = p.b + e * r + cs[ids]
                price = np.clip(lin / (2. * sq), 0., p.upper)
                v = price * (lin - sq * price) + rs[ids] * r + vs[ids]
                opt = np.maximum.reduceat(v, starts)
                values[mid] = opt
                chosen = np.minimum.reduceat(np.where(v == opt[rows], ids, len(slopes)), starts)
                a, b = left < mid, mid < right
                left = np.concatenate((left[a], mid[b] + 1))
                right = np.concatenate((mid[a] - 1, right[b]))
                first = np.concatenate((first[a], chosen[b]))
                last = np.concatenate((chosen[a], last[b]))
            res.append(values)
        return np.maximum(*res)

    def action(self, state, lines, discount, force=None):
        p = self.p
        slopes, offs = lines
        out = []
        for e in (p.loss, p.gain):
            lin = p.b + e * state + discount * p.beta * slopes
            sq = p.a + e
            price = np.clip(lin / (2. * sq), 0., p.upper)
            vals = price * (lin - sq * price) + discount * (offs + p.alpha * state * slopes)
            i = np.argmax(vals)
            out.append((vals[i], price[i]))
        bit = int(out[1][0] > out[0][0]) if force is None else int(force)
        return bit, out[bit][1], abs(out[0][0] - out[1][0])

    def average_lines(self, deadline):
        v = np.zeros(self.n)
        upper = math.inf
        for j in range(260):
            if time.monotonic() >= deadline:
                break
            Tv = self.update(self.lines(v), 1.)
            diff = Tv - v
            upper = float(np.max(diff))
            v += .60 * (diff - diff[self.n // 2])
            if j > 15 and np.ptp(diff) < 2e-8:
                break
        return self.lines(v), upper

    def terminal(self, cycle):
        p = self.p
        k = len(cycle)
        i = np.arange(k)
        steady = p.stationary(k) @ cycle
        mid = self.grid[self.n // 2]
        scale = p.alpha ** i / (1. - (p.gamma * p.alpha) ** k)
        d = (steady - cycle) / (-math.expm1(p.logg*k)) + scale*(mid-steady[0])
        dz = scale[:, None] * (self.grid - mid)
        d = d[:, None]
        change = p.loss * dz + (p.gain - p.loss) * np.where(
            d >= 0., np.maximum(dz, -d), np.maximum(d + dz, 0.))
        return (p.gamma ** i * cycle) @ change

    def prefix_words(self, m, cycle, fallback_lines, deadline):
        p = self.p
        v = self.terminal(cycle)
        lines = [None] * m
        for t in range(m-1, -1, -1):
            if time.monotonic() >= deadline:
                break
            ln = self.lines(v)
            lines[t] = ln
            v = self.update(ln, p.gamma)
            v -= v[self.n // 2]

        def rollout(flip_at=-1, forced=None):
            state = p.r0
            word, gap = [], []
            for i in range(m):
                ln = fallback_lines if lines[i] is None else lines[i]
                force = forced if i == flip_at else None
                bit, x, regret = self.action(state, ln, p.gamma, force)
                word.append(bit)
                gap.append(regret)
                state = p.alpha * state + p.beta * x
            return np.array(word, dtype=np.int8), np.array(gap)

        word, gaps = rollout()
        yield word
        if m:
            js = list(np.argsort(gaps)[:4])
            js += [0, m-1]
            for j in sorted(set(js)):
                if time.monotonic() >= deadline:
                    break
                yield rollout(j, 1-word[j])[0]


def necklaces(n):
    bits = [0] * (n+1)

    def rec(t, per):
        if t > n:
            if per == n:
                yield bytes(bits[1:])
        else:
            bits[t] = bits[t-per]
            yield from rec(t+1, per)
            if bits[t-per] == 0:
                bits[t] = 1
                yield from rec(t+1, t)

    yield from rec(1, 1)


def primitive(word):
    k = len(word)
    for d in range(1, k//2+1):
        if k % d == 0 and word[:d] * (k//d) == word:
            return word[:d]
    return word


def canonical(word):
    word = primitive(word)
    return min(word[i:]+word[:i] for i in range(len(word)))


def main():
    sys.setrecursionlimit(10000)
    P = Problem(sys.argv[1])
    path = sys.argv[2]
    deadline = START + max(0., SECONDS - min(20., max(3., SECONDS * .035)))
    best_score = LD(-np.inf)

    def save(prefix, cycle):
        nonlocal best_score
        bound, actual = P.score(prefix, cycle)
        if bound <= best_score:
            return
        best_score = bound
        data = {
            "decisions": {
                "prefix": {"dtype": "int32", "data": [int(x) for x in prefix]},
                "cycle": {"dtype": "int32", "data": [int(x) for x in cycle]},
            },
            "objective": float(actual),
        }
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, separators=(",", ":"))
        os.replace(tmp, path)

    save([], [min(N_TICKS, round(P.b / (2.*P.a*P.step)))])
    if P.gamma == 0:
        prices = [np.clip((P.b+e*P.r0)/(2.*(P.a+e)), 0, P.upper)/P.step
                  for e in (P.loss, P.gain)]
        for px in prices:
            for z in (math.floor(px), math.ceil(px)):
                save([], [min(N_TICKS, z)])
        return

    models = {}
    lib = {}
    visited = set()

    def probe(w, polish=1, known_canon=False):
        w = w if known_canon else canonical(w)
        if w in visited:
            return
        visited.add(w)
        k = len(w)
        if k not in models:
            models[k] = P.model(0, k, average=True)
        val, ww, x, _, _ = P.fit(models[k], np.frombuffer(w, dtype=np.uint8), polish)
        w2 = canonical(bytes(ww))
        if w2 not in lib or val > lib[w2][0] + 1e-10:
            # Rotate the prices to the canonical orientation as well.
            big = bytes(ww)
            j = (big + big).find(w2 * (len(big)//len(w2)))
            if j >= 0:
                lib[w2] = (val, np.roll(x, -j)[:len(w2)].copy())

    for w in (b"\x00", b"\x01", b"\x00\x01", b"\x00\x01\x01", b"\x00\x00\x01"):
        probe(w, 3)
    for _, q in lib.values():
        z = np.rint(q / P.step).astype(int)
        for i in range(len(z)):
            save([], np.roll(z, i))

    if time.monotonic() >= deadline:
        return
    B = Bellman(P, 1601)
    average_lines, upper = B.average_lines(min(deadline, time.monotonic() +
                                               max(2., min(20., SECONDS*.10))))

    # Greedy policy rollouts suggest recurrent words, without restricting
    # the search to periods that happen to be reached from the given start.
    for state in np.linspace(0, P.upper, 17):
        if time.monotonic() >= deadline:
            break
        word = []
        for t in range(275):
            bit, pp, _ = B.action(state, average_lines, 1.)
            word.append(bit)
            state = P.alpha * state + P.beta * pp
        for k in range(1, 81):
            w = bytes(word[-k:])
            if word[-3*k:-k] == list(w * 2):
                probe(w, 6)
                break
        else:
            for k in range(65, 81):
                probe(bytes(word[-k:]), 6)

    # Exhaustive short words, followed by perturbations of the strongest
    # longer repetitions. All fixed words are continuous quadratic models.
    search_end = min(deadline, time.monotonic() + max(2., min(20., SECONDS*.10)))
    for k in range(1, 14):
        if time.monotonic() >= search_end:
            break
        for i, w in enumerate(necklaces(k)):
            if i % 32 == 0 and time.monotonic() >= search_end:
                break
            probe(w, known_canon=True)

    rng = np.random.default_rng(4139780655)
    seeds = sorted(lib, key=lambda s: lib[s][0], reverse=True)[:8]
    gap = upper - lib[seeds[0]][0]
    explore = 350 if gap < .002 else 1700
    for it in range(explore):
        if time.monotonic() >= search_end:
            break
        w = seeds[int(rng.integers(len(seeds))) if it % 4 == 0 else 0]
        k = int(rng.integers(max(2, len(w)), 81))
        if it % 11 == 0:
            test = rng.integers(0, 2, k, dtype=np.uint8)
        else:
            test = np.resize(np.frombuffer(w, dtype=np.uint8), k).copy()
            where = rng.integers(k, size=int(rng.integers(1, 5)))
            test[where] ^= 1
        probe(bytes(test), 5)

    seeds = sorted(lib, key=lambda s: lib[s][0], reverse=True)
    m = 160
    pref_B = Bellman(P, 1001)
    contenders = []
    for w in seeds[:8]:
        if lib[w][0] < lib[seeds[0]][0] - .05:
            break
        k = len(w)
        model = P.model(m, k)
        word = np.frombuffer(w, dtype=np.uint8)
        cycle = lib[w][1]
        phases = list(range(k))
        if k > 12:
            fixed = P.stationary(k) @ cycle
            excess = fixed - cycle
            rev = cycle * (P.b - P.a * cycle + np.maximum(P.gain*excess, P.loss*excess))
            quality = np.array([(P.gamma ** np.arange(k)) @ np.roll(rev, j)
                                for j in phases])
            phases = np.argsort(quality)[-12:][::-1].tolist()
        for shift in phases:
            if time.monotonic() >= deadline:
                break
            bits = np.roll(word, shift)
            cp = np.roll(cycle, shift)
            fitted = []
            for wp in pref_B.prefix_words(m, cp, average_lines, deadline):
                if time.monotonic() >= deadline:
                    break
                val, ww, x, H, f = P.fit(model, np.concatenate((wp, bits)), 10)
                fitted.append((val, ww, x, H, f))
            if fitted:
                val, ww, x, H, f = max(fitted, key=lambda item: item[0])
                z = optimize_ticks(H, f, x, P.step)
                save(z[:m], z[m:])
                contenders.append((P.score(z[:m], z[m:])[0], ww[:m], ww[m:]))

    # Repeating a good short word in a larger decision block allows the
    # tick optimizer to choose different ticks on successive visits.
    contenders.sort(key=lambda row: row[0], reverse=True)
    tried = set()
    for _, wp, wc in contenders[:4]:
        key = (bytes(wp), bytes(wc))
        if key in tried:
            continue
        tried.add(key)
        if len(tried) > 1 and _ < best_score - LD(.05):
            continue
        base = len(wc)
        ks = list(range(2*base, 81, base))
        ks = sorted(ks, key=lambda k: (k not in (2*base, 3*base, (80//base)*base), k))
        for k in ks:
            if time.monotonic() >= deadline:
                return
            model = P.model(m, k)
            word = np.concatenate((wp, np.tile(wc, k//base)))
            val, ww, x, H, f = P.fit(model, word, 5)
            if LD(val) + LD(.05) < best_score:
                continue
            z = optimize_ticks(H, f, x, P.step)
            save(z[:m], z[m:])


if __name__ == "__main__":
    main()
