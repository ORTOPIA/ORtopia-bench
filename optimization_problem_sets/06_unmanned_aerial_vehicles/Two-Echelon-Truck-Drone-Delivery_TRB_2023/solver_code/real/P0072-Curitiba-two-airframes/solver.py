import sys, os, json, math, random, time, itertools
from multiprocessing import Pool

def load(path):
    d = json.load(open(path))
    return d

G = {}

def setup(d):
    n = len(d['stops'])
    G['n'] = n
    G['road'] = d['road']; G['air'] = d['air']; G['dm'] = d['d_m']
    G['q'] = [0] + list(d['grams'])
    G['sv'] = [0] + list(d['service'])
    G['sd'] = d.get('air_service', 0)
    G['t0'] = d.get('launch', 0)
    G['Q'] = d['Q']; G['dev'] = d['device']; G['Gam'] = d['Gamma']
    G['D'] = d['D']; G['K'] = d['K']; G['H'] = d['horizon']
    G['R'] = d['radius']; G['fly'] = d['fly_g']
    elig = [False] + [G['q'][i] <= G['fly'] for i in range(1, n + 1)]
    G['elig'] = elig
    # E[i][j]: stop i can dispatch to j
    E = [[False] * (n + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i != j and elig[j] and G['dm'][i][j] <= G['R'] and G['dm'][j][i] <= G['R']:
                E[i][j] = True
    G['E'] = E
    # trip durations
    G['trip'] = [[G['t0'] + G['air'][i][j] + G['sd'] + G['air'][j][i] for j in range(n + 1)] for i in range(n + 1)]
    G['cnts'] = [c for c in itertools.product(range(G['Gam'] + 1), repeat=G['K']) if sum(c) <= G['D']]

_mk = {}
def makespan(s, custs, c):
    key = (s, custs, c)
    v = _mk.get(key)
    if v is not None:
        return v
    tr = G['trip']
    ds = [tr[s][j] for j in custs]
    if c <= 0:
        v = (1e9, None)
    elif c == 1 or len(ds) <= 1:
        v = (sum(ds), [list(custs)])
    else:
        # partition into up to c chains minimizing max; brute force assignment
        m = len(ds); best = 1e18; ba = None
        cc = min(c, m)
        for a in itertools.product(range(cc), repeat=m - 1):
            a = (0,) + a
            loads = [0] * cc
            for k in range(m):
                loads[a[k]] += ds[k]
            mx = max(loads)
            if mx < best:
                best = mx; ba = a
        chains = [[] for _ in range(cc)]
        for k in range(m):
            chains[ba[k]].append(custs[k])
        chains = [ch for ch in chains if ch]
        v = (best, chains)
    _mk[key] = v
    return v

def evaluate(routes, hosts, cnt, detail=False):
    road = G['road']; q = G['q']; sv = G['sv']
    hosted = {}
    for j, s in hosts.items():
        hosted.setdefault(s, []).append(j)
    obj = 0.0; pen = 0.0
    info = []
    for k, r in enumerate(routes):
        if not r:
            info.append(None)
            continue
        dist = road[0][r[0]] + road[r[-1]][0]
        for a in range(len(r) - 1):
            dist += road[r[a]][r[a + 1]]
        load = cnt[k] * G['dev']
        phit = 0
        for s in r:
            load += q[s]
            ph = sv[s]
            if s in hosted:
                hl = tuple(sorted(hosted[s]))
                for j in hl:
                    load += q[j]
                mk = makespan(s, hl, cnt[k])[0]
                if mk > ph:
                    ph = mk
            phit += ph
        tot = dist + phit
        obj += tot
        if load > G['Q']:
            pen += (load - G['Q']) * 1.0
        if tot > G['H']:
            pen += (tot - G['H']) * 1.0
    return obj, pen

def rand_pos(r):
    return random.randint(0, len(r))

def sa(seed, tlimit, init=None):
    random.seed(seed)
    n = G['n']; K = G['K']
    E = G['E']; elig = G['elig']
    # init: all truck, split by angle-ish greedy
    if init is None:
        custs = list(range(1, n + 1))
        random.shuffle(custs)
        routes = [[] for _ in range(K)]
        for idx, c in enumerate(custs):
            routes[idx % K].append(c)
        hosts = {}
        cnt = list(random.choice(G['cnts']))
    else:
        routes, hosts, cnt = init
        routes = [list(r) for r in routes]; hosts = dict(hosts); cnt = list(cnt)
    W = 10.0
    o, p = evaluate(routes, hosts, cnt)
    cur = o + W * p
    best = None; bestv = 1e18
    if p == 0:
        best = ([list(r) for r in routes], dict(hosts), list(cnt)); bestv = o
    T0 = 300.0; T1 = 1.0
    t_start = time.time()
    it = 0
    T = T0
    while True:
        it += 1
        if (it & 255) == 0:
            el = (time.time() - t_start) / tlimit
            if el >= 1:
                break
            T = T0 * (T1 / T0) ** el
        nr = [list(r) for r in routes]; nh = hosts; nc = cnt
        mv = random.random()
        ok = True
        truckc = [(k, i) for k in range(K) for i in range(len(nr[k]))]
        if mv < 0.25:
            if not truckc: continue
            k, i = random.choice(truckc)
            c = nr[k].pop(i)
            k2 = random.randrange(K)
            nr[k2].insert(rand_pos(nr[k2]), c)
        elif mv < 0.35:
            if len(truckc) < 2: continue
            (k, i), (k2, i2) = random.sample(truckc, 2)
            nr[k][i], nr[k2][i2] = nr[k2][i2], nr[k][i]
        elif mv < 0.5:
            k = random.randrange(K)
            if len(nr[k]) < 3: continue
            i, j = sorted(random.sample(range(len(nr[k])), 2))
            nr[k][i:j + 1] = nr[k][i:j + 1][::-1]
        elif mv < 0.65:
            # truck -> drone
            if not truckc: continue
            k, i = random.choice(truckc)
            c = nr[k][i]
            if not elig[c] or c in hosts.values(): continue
            nr[k].pop(i)
            stops = [s for r in nr for s in r if E[s][c]]
            if not stops: continue
            s = random.choice(stops)
            nh = dict(hosts); nh[c] = s
        elif mv < 0.8:
            # drone -> truck
            if not hosts: continue
            c = random.choice(list(hosts.keys()))
            nh = dict(hosts); del nh[c]
            # best insertion
            road = G['road']; bv = 1e18; bp = None
            for k in range(K):
                r = nr[k]
                for pidx in range(len(r) + 1):
                    a = r[pidx - 1] if pidx > 0 else 0
                    b = r[pidx] if pidx < len(r) else 0
                    dlt = road[a][c] + road[c][b] - road[a][b] + random.random() * 200
                    if dlt < bv: bv = dlt; bp = (k, pidx)
            nr[bp[0]].insert(bp[1], c)
        elif mv < 0.92:
            if not hosts: continue
            c = random.choice(list(hosts.keys()))
            stops = [s for r in nr for s in r if E[s][c] and s != hosts[c]]
            if not stops: continue
            nh = dict(hosts); nh[c] = random.choice(stops)
        else:
            nc = list(random.choice(G['cnts']))
            if nc == cnt: continue
        o, p = evaluate(nr, nh, nc)
        v = o + W * p
        if v <= cur or random.random() < math.exp((cur - v) / T):
            routes, hosts, cnt, cur = nr, nh, nc, v
            if p == 0 and o < bestv - 1e-9:
                bestv = o; best = ([list(r) for r in routes], dict(hosts), list(cnt))
    return bestv, best

def tsp_opt(r):
    road = G['road']
    m = len(r)
    if m <= 1 or m > 13:
        return r
    nodes = r
    INF = 1e18
    dp = [[INF] * m for _ in range(1 << m)]
    par = [[-1] * m for _ in range(1 << m)]
    for i in range(m):
        dp[1 << i][i] = road[0][nodes[i]]
    for S in range(1, 1 << m):
        row = dp[S]
        for i in range(m):
            v = row[i]
            if v >= INF: continue
            for j in range(m):
                if S >> j & 1: continue
                S2 = S | (1 << j)
                nv = v + road[nodes[i]][nodes[j]]
                if nv < dp[S2][j]:
                    dp[S2][j] = nv; par[S2][j] = i
    full = (1 << m) - 1
    bj = min(range(m), key=lambda j: dp[full][j] + road[nodes[j]][0])
    seq = []; S = full; j = bj
    while j != -1:
        seq.append(nodes[j]); pj = par[S][j]; S ^= (1 << j); j = pj
    return seq[::-1]

def worker(args):
    seed, tl, path = args
    setup(load(path))
    return sa(seed, tl)

def build_output(d, routes, hosts, cnt):
    road = G['road']; q = G['q']; sv = G['sv']
    hosted = {}
    for j, s in hosts.items():
        hosted.setdefault(s, []).append(j)
    out_routes = []
    total = 0.0
    for k, r in enumerate(routes):
        t = 0; prev = 0; stops = []; load = cnt[k] * G['dev']; dist = 0
        for s in r:
            t += road[prev][s]; dist += road[prev][s]
            a_s = t
            chains = []
            ph = sv[s]
            if s in hosted:
                hl = tuple(sorted(hosted[s]))
                mk, chains = makespan(s, hl, cnt[k])
                ph = max(ph, mk)
            ch_out = []
            for ch in chains:
                tt = a_s; seq = []
                for j in ch:
                    tt += G['t0'] + G['air'][s][j]
                    seq.append({"customer": j, "stop_id": d['stops'][j - 1], "arrival_s": tt, "grams": q[j]})
                    tt += G['sd'] + G['air'][j][s]
                ch_out.append(seq)
                load += sum(q[j] for j in ch)
            load += q[s]
            stops.append({"root": s, "stop_id": d['stops'][s - 1], "arrival_s": a_s, "stopping_duration_s": ph,
                          "chains": [[e["customer"] for e in ch] for ch in ch_out], "chain_details": ch_out})
            t += ph; total += ph
            prev = s
        if r:
            t += road[prev][0]; dist += road[prev][0]
        total += dist
        out_routes.append({"truck": k + 1, "count": cnt[k], "stops": stops, "road_time_s": dist,
                           "return_time_s": t, "load_g": load})
    return out_routes, total

def main():
    t0 = time.time()
    inst, outp = sys.argv[1], sys.argv[2]
    left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
    budget = max(5.0, min(150.0, (left - 60) * 0.5))
    d = load(inst)
    setup(d)
    n = G['n']
    # quick fallback: all truck customers round-robin feasible check later
    rounds = 2
    per = budget / rounds
    results = []
    try:
        with Pool(2) as pool:
            for rd in range(rounds):
                results += pool.map(worker, [(rd * 2 + s + 1, per * 0.95, inst) for s in range(2)])
    except Exception:
        results.append(sa(1, budget * 0.8))
    results = [r for r in results if r[1] is not None]
    results.sort(key=lambda x: x[0])
    bestv, (routes, hosts, cnt) = results[0]
    routes = [tsp_opt(r) for r in routes]
    o, p = evaluate(routes, hosts, cnt)
    out_routes, total = build_output(d, routes, hosts, cnt)
    sha = None
    try:
        tp = os.path.join(os.path.dirname(os.path.abspath(inst)), 'solution_template.json')
        sha = json.load(open(tp)).get('instance_sha256')
    except Exception:
        pass
    if sha is None:
        import hashlib
        sha = hashlib.sha256(open(inst, 'rb').read()).hexdigest()
    sol = {"problem_id": d.get('topic', 'P0072'), "instance_sha256": sha,
           "decisions": {"routes": out_routes},
           "objective": total, "penalty": p,
           "units": {"time": "s", "weight": "g"},
           "notes": "customers numbered 1..n in order of stops; 0 is depot. chains: each chain is one drone's sequence of round trips from the root stop."}
    json.dump(sol, open(outp, 'w'), indent=1, ensure_ascii=False)
    print("objective", total, "penalty", p, "all", [r[0] for r in results], "time", time.time() - t0)

if __name__ == '__main__':
    main()
