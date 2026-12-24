import sys, os, json, time, hashlib, heapq
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix

T0 = time.time()
inst_path, out_path = sys.argv[1], sys.argv[2]
try:
    LEFT = int(os.environ["ORTOPIA_SECONDS_LEFT"])
except Exception:
    LEFT = 600
raw = open(inst_path, 'rb').read()
sha = hashlib.sha256(raw).hexdigest()
d = json.loads(raw)
S = list(d['S']); I = list(d['I']); N = list(d['N'])
Sset = set(S); Iset = set(I)
arcs = [(int(a), int(b), float(l)) for a, b, l in d['arcs']]
covers = d['covers']
def num(v):
    if isinstance(v, str):
        return float(Fraction(v))
    return float(v)
theta = num(d['theta']); beta1 = num(d['beta1_m']); beta2 = num(d['beta2'])
cl = theta / beta1; co = (1 - theta) / beta2

# keep valid arcs
arcs = [(a, b, l) for a, b, l in arcs if b in Iset and a != b and (a in Sset or a in Iset)]
# dedupe: min length per (a,b)
best = {}
for a, b, l in arcs:
    if (a, b) not in best or l < best[(a, b)]:
        best[(a, b)] = l
arcs = [(a, b, l) for (a, b), l in best.items()]
E = len(arcs)
nI = len(I); idx = {k: i for i, k in enumerate(I)}
# vars: f_e (E), x_k (nI), t_k (nI)
nv = E + 2 * nI
c = np.zeros(nv)
for e, (a, b, l) in enumerate(arcs):
    c[e] = cl * l
c[E:E + nI] = co
lb = np.zeros(nv); ub = np.ones(nv)
U = float(nI)
ub[:E] = U
integ = np.zeros(nv); integ[E:] = 1
rows = []; cols = []; vals = []; rlo = []; rhi = []
r = 0
# flow conservation at station k: in - out - t_k = 0
for e, (a, b, l) in enumerate(arcs):
    rows.append(idx[b]); cols.append(e); vals.append(1.0)
    if a in Iset:
        rows.append(idx[a]); cols.append(e); vals.append(-1.0)
for k in range(nI):
    rows.append(k); cols.append(E + nI + k); vals.append(-1.0)
    rlo.append(0.0); rhi.append(0.0)
r = nI
# f_e - U x_head <= 0
for e, (a, b, l) in enumerate(arcs):
    rows += [r, r]; cols += [e, E + idx[b]]; vals += [1.0, -U]
    rlo.append(-np.inf); rhi.append(0.0); r += 1
# t_k - x_k <= 0
for k in range(nI):
    rows += [r, r]; cols += [E + nI + k, E + k]; vals += [1.0, -1.0]
    rlo.append(-np.inf); rhi.append(0.0); r += 1
# inflow >= t_k  (implied by conservation since out>=0) skip
# cover
for n, cv in enumerate(covers):
    for k in set(cv):
        if k in idx:
            rows.append(r); cols.append(E + nI + idx[k]); vals.append(1.0)
    rlo.append(1.0); rhi.append(np.inf); r += 1
A = coo_matrix((vals, (rows, cols)), shape=(r, nv)).tocsr()
tl = max(30.0, min(LEFT - 120, 3000) - (time.time() - T0))
res = milp(c, constraints=LinearConstraint(A, rlo, rhi), integrality=integ,
           bounds=Bounds(lb, ub), options={'time_limit': tl, 'disp': False, 'mip_rel_gap': 1e-6})
print(res.status, res.message, res.fun, getattr(res, 'mip_gap', None), file=sys.stderr)
xs = res.x
if xs is not None:
    xo = [I[k] for k in range(nI) if xs[E + k] > 0.5]
    term = [I[k] for k in range(nI) if xs[E + nI + k] > 0.5]
else:
    # fallback: all stations open, greedy cover by shortest-path terminals
    xo = list(I); term = list(I)
openset = set(xo)

# reconstruct: shortest paths from hubs through open stations
adj = {}
for a, b, l in arcs:
    if b in openset and (a in Sset or a in openset):
        adj.setdefault(a, []).append((b, l))
dist = {}; par = {}
pq = []
for s in S:
    dist[s] = 0.0; par[s] = None; heapq.heappush(pq, (0.0, s))
while pq:
    dd, u = heapq.heappop(pq)
    if dd > dist[u]: continue
    for v, l in adj.get(u, []):
        nd = dd + l
        if nd < dist.get(v, 1e18) - 1e-9:
            dist[v] = nd; par[v] = u; heapq.heappush(pq, (nd, v))
# prune terminals: greedy removal of redundant ones (largest dist first)
termset = set(t for t in term if t in dist)
covsets = [set(cv) for cv in covers]
def covered_all(ts):
    return all(cs & ts for cs in covsets)
for t in sorted(termset, key=lambda t: -dist[t]):
    ts2 = termset - {t}
    if covered_all(ts2):
        termset = ts2
routes = []
used_open = set()
for t in sorted(termset):
    path = [t]
    while par[path[-1]] is not None:
        path.append(par[path[-1]])
    path.reverse()
    for v in path[1:]: used_open.add(v)
    covn = [N[n] for n, cs in enumerate(covsets) if t in cs]
    L = sum(best[(path[i], path[i + 1])] for i in range(len(path) - 1))
    routes.append({'hub': path[0], 'terminal': t, 'relays': path[1:-1], 'path': path,
                   'length_m': L, 'covers_demand_nodes': covn})
openlist = sorted(used_open)
totlen = sum(rt['length_m'] for rt in routes)
obj = cl * totlen + co * len(openlist)
ok = covered_all(termset)
assign = {}
for n, cs in enumerate(covsets):
    for rt in routes:
        if rt['terminal'] in cs:
            assign[str(N[n])] = rt['terminal']; break
out = {
    'problem_id': 'P0164', 'schema_version': 'benchmark.template.v1', 'instance_sha256': sha,
    'decisions': {
        'open': openlist,
        'routes': routes,
        'demand_coverage': assign,
    },
    'objective': obj,
    'objective_breakdown': {'total_route_length_m': totlen, 'num_open': len(openlist),
                            'length_term': cl * totlen, 'open_term': co * len(openlist)},
    'feasible': ok,
    'solver_status': str(res.message) if xs is not None else 'fallback',
}
json.dump(out, open(out_path, 'w'), indent=1)
print('obj', obj, 'open', len(openlist), 'routes', len(routes), 'feasible', ok, 'time', time.time() - T0, file=sys.stderr)
