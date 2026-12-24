import sys, os, json, time, math
import numpy as np
from fractions import Fraction as F
from statistics import NormalDist

T0 = time.time()
try:
    SECS = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
except Exception:
    SECS = 600
DEADLINE = T0 + max(10.0, 0.6 * SECS)

inst_path, out_path = sys.argv[1], sys.argv[2]
d = json.load(open(inst_path))
fl = lambda x: float(F(str(x)))
N = int(d["N"]); T = fl(d["T"]); m = int(d["na"])
vmin, vmax = [fl(x) for x in d["velocity"]]
umin, umax = [fl(x) for x in d["acceleration"]]
Delta = fl(d["delta"]); pdef = fl(d["p_def"])
R = fl(d["R"]); Q1 = fl(d["Q1"]); Q2 = fl(d["Q2"])
Kg = fl(d["K"])
Acoef = [fl(x) for x in d["A"]]; Bcoef = [fl(x) for x in d["B"]]
c = np.array([a / Acoef[0] for a in Acoef[1:]])
b = np.array([Kg * x / Acoef[0] for x in Bcoef])
start = np.array([fl(x) for x in d["start_mm"]]) / 1000.0
speed = np.array([fl(x) for x in d["speed_mm"]]) / 1000.0
lag = np.array([[fl(x) for x in r] for r in d["lag_mm"]]) / 1000.0  # oldest first
lag = lag[::-1]  # lag[l-1] = (h_{k-l}, vm_{k-l})
rho = np.array([fl(x) for x in d["preview_mm"]]) / 1000.0
train = d["train"]
Xtr = np.array([[fl(r[0]) / 1000.0, fl(r[1]) / 1000.0] for r in train])
gtr = np.array([fl(r[2]) for r in train])
Ls = np.array([fl(x) for x in d["lengths"]])
alpha = fl(d["amplitude_squared"]); tau = fl(d["noise_squared"])
z = NormalDist().inv_cdf(pdef)

p0 = start[:m]; v0 = speed[:m]; M0 = start[m]; h0 = speed[m]

# GP
def kern(Xa, Xb):
    D = Xa[:, None, :] - Xb[None, :, :]
    return alpha * np.exp(-0.5 * np.sum(D * D / Ls, axis=2))
Kmat = kern(Xtr, Xtr) + tau * np.eye(len(gtr))
Ainv = np.linalg.inv(Kmat)
wvec = np.linalg.solve(Kmat, gtr)

def gp(x):
    q = kern(Xtr, x[None, :])[:, 0]
    mu = q @ wvec
    Aq = Ainv @ q
    sig = alpha - q @ Aq
    dq = q[:, None] * (Xtr - x[None, :]) / Ls[None, :]   # n x 2
    dmu = dq.T @ wvec
    dsig = -2.0 * dq.T @ Aq
    return mu, sig, dmu, dsig

# ARX: h[r] for r=0..N-1 affine in vm[1..N] (vector index r-1)
# represent h[r] = hc[r] + Hm[r] @ vmf, vmf length N (vm[1..N])
hc = np.zeros(N); Hm = np.zeros((N, N))
hc[0] = h0
def h_aff(r):
    if r >= 0: return hc[r], Hm[r]
    return lag[-r - 1][0], np.zeros(N)
def vm_aff(r):
    if r >= 1:
        e = np.zeros(N); e[r - 1] = 1.0; return 0.0, e
    if r == 0: return v0[m - 1], np.zeros(N)
    return lag[-r - 1][1], np.zeros(N)
for r in range(1, N):
    cc = 0.0; row = np.zeros(N)
    for l in range(1, 5):
        a1, r1 = vm_aff(r - l); a2, r2 = h_aff(r - l)
        cc += b[l - 1] * a1 - c[l - 1] * a2
        row += b[l - 1] * r1 - c[l - 1] * r2
    hc[r] = cc; Hm[r] = row
# consistency check at r=0
chk = sum(b[l - 1] * lag[l - 1][1] - c[l - 1] * lag[l - 1][0] for l in range(1, 5))
print("ARX check h0", h0, chk, file=sys.stderr)

# x_r = (h[r-1], vm[r-1]) affine
Xc = np.zeros((N, 2)); Xm = np.zeros((N, 2, N))
for r in range(N):
    a, rw = h_aff(r - 1); Xc[r, 0] = a; Xm[r, 0] = rw
    a, rw = vm_aff(r - 1); Xc[r, 1] = a; Xm[r, 1] = rw

def simulate(u):
    """u: (N,m). returns v (N+1,m), p (N+1,m), h, M, V, mus, sigs"""
    v = np.zeros((N + 1, m)); p = np.zeros((N + 1, m))
    v[0] = v0; p[0] = p0
    for r in range(N):
        v[r + 1] = v[r] + T * u[r]
        p[r + 1] = p[r] + T * v[r]
    vmf = v[1:, m - 1]
    h = hc + Hm @ vmf
    M = np.zeros(N + 1); V = np.zeros(N + 1); M[0] = M0
    mus = np.zeros(N); sigs = np.zeros(N); dmus = np.zeros((N, 2)); dsigs = np.zeros((N, 2))
    X = Xc + np.einsum('rkn,n->rk', Xm, vmf)
    for r in range(N):
        mu, sg, dmu, dsg = gp(X[r])
        mus[r] = mu; sigs[r] = sg; dmus[r] = dmu; dsigs[r] = dsg
        M[r + 1] = M[r] + T * (h[r] + mu)
        V[r + 1] = V[r] + T * T * sg
    return dict(v=v, p=p, h=h, M=M, V=V, mus=mus, sigs=sigs, dmus=dmus, dsigs=dsigs, X=X, vmf=vmf)

def objective(u, v):
    J = R * np.sum(u * u)
    J += Q1 * np.sum((v[1:, 0] - rho[:N]) ** 2)
    for j in range(1, m):
        J += Q2 * np.sum((v[1:, j] - v[1:, j - 1]) ** 2)
    return J

def violations(s, u):
    v, p, M, V = s['v'], s['p'], s['M'], s['V']
    viol = 0.0
    viol = max(viol, np.max(vmin - v), np.max(v - vmax), np.max(umin - u), np.max(u - umax))
    for j in range(1, m):
        viol = max(viol, np.max(Delta - (p[:, j - 1] - p[:, j])))
    hv = p[:, m - 1] - M - z * np.sqrt(np.maximum(V, 0)) - Delta
    viol = max(viol, np.max(-hv))
    return viol, hv

from scipy.optimize import minimize
from scipy.sparse import lil_matrix
Pm = np.zeros((N, N))
for r in range(1, N + 1):
    Pm[r - 1, :r - 1] = T
nv = N * m
# variable x = Vv.reshape(-1) (row-major, (N,m)) = v[1..N]
def x2v(x):
    v = np.zeros((N + 1, m)); v[0] = v0; v[1:] = x.reshape(N, m); return v
def x2u(x):
    v = x2v(x); return (v[1:] - v[:-1]) / T
# u = D x + e
D = np.zeros((nv, nv)); e = np.zeros(nv)
for r in range(N):
    for j in range(m):
        D[r * m + j, r * m + j] = 1.0 / T
        if r == 0: e[j] = -v0[j] / T
        else: D[r * m + j, (r - 1) * m + j] = -1.0 / T
# linear ineqs G x >= h
Gl = [np.vstack([D, -D])]; hl = [np.concatenate([umin - e, -(umax - e)])]
for j in range(1, m):
    Gm_ = np.zeros((N, nv))
    for r in range(N):
        Gm_[:, r * m + j - 1] += Pm[:, r]; Gm_[:, r * m + j] -= Pm[:, r]
    Gl.append(Gm_); hl.append(np.full(N, Delta - (p0[j - 1] - p0[j]) - T * (v0[j - 1] - v0[j])))
Glin = np.vstack(Gl); hlin = np.concatenate(hl)
# objective quadratic: J = x'Hx/2 + f'x + c
Wq = np.zeros((nv, nv)); fq = np.zeros(nv); cq = 0.0
Wq += 2 * R * D.T @ D; fq += 2 * R * D.T @ e; cq += R * e @ e
for r in range(N):
    Wq[r * m, r * m] += 2 * Q1; fq[r * m] += -2 * Q1 * rho[r]; cq += Q1 * rho[r] ** 2
    for j in range(1, m):
        a, bb = r * m + j, r * m + j - 1
        Wq[a, a] += 2 * Q2; Wq[bb, bb] += 2 * Q2; Wq[a, bb] -= 2 * Q2; Wq[bb, a] -= 2 * Q2
cumH = np.cumsum(Hm, axis=0)
mcols = np.arange(N) * m + (m - 1)
def fobj(x): return 0.5 * x @ Wq @ x + fq @ x + cq
def gobj(x): return Wq @ x + fq
def hv_fun(x):
    u = x2u(x); s = simulate(u)
    return s['p'][1:, m - 1] - s['M'][1:] - z * np.sqrt(np.maximum(s['V'][1:], 1e-300)) - Delta, s
def hv_jac(x):
    _, s = hv_fun(x)
    Gmu = np.einsum('sk,skn->sn', s['dmus'], Xm)
    Gsg = np.einsum('sk,skn->sn', s['dsigs'], Xm)
    cG = np.cumsum(Gmu, axis=0); cS = np.cumsum(Gsg, axis=0)
    sq = np.sqrt(np.maximum(s['V'][1:], 1e-300))
    J = Pm - T * (cumH + cG) - z * T * T * cS / (2 * sq[:, None])
    Jf = np.zeros((N, nv)); Jf[:, mcols] = J
    return Jf
def ipm_qp(W, f, G, h, x0=None, tol=1e-10, maxit=100):
    n = W.shape[0]; mm = G.shape[0]
    x = np.zeros(n) if x0 is None else x0.copy()
    s = np.maximum(G @ x - h, 1.0); lam = np.ones(mm)
    for it in range(maxit):
        rd = W @ x + f - G.T @ lam
        rp = G @ x - s - h
        mu = s @ lam / mm
        nrm = max(1.0, np.abs(f).max())
        if np.abs(rd).max() < tol * nrm and np.abs(rp).max() < 1e-11 and mu < tol * 1e-2:
            break
        dsc = lam / s
        Hn = W + (G.T * dsc) @ G
        try:
            cf = np.linalg.cholesky(Hn)
            solve = lambda b: np.linalg.solve(cf.T, np.linalg.solve(cf, b))
        except np.linalg.LinAlgError:
            solve = lambda b: np.linalg.solve(Hn + 1e-12 * np.eye(n), b)
        def step(rc):
            dx = solve(-rd - G.T @ ((rc + lam * rp) / s))
            ds = G @ dx + rp
            dl = -(rc + lam * ds) / s
            return dx, ds, dl
        def maxstep(v, dv):
            neg = dv < 0
            return min(1.0, np.min(-v[neg] / dv[neg])) if neg.any() else 1.0
        dx, ds, dl = step(s * lam)
        ap = maxstep(s, ds); ad = maxstep(lam, dl)
        mua = (s + ap * ds) @ (lam + ad * dl) / mm
        sig = (mua / mu) ** 3
        dx, ds, dl = step(s * lam + ds * dl - sig * mu)
        ap = 0.995 * maxstep(s, ds); ad = 0.995 * maxstep(lam, dl)
        x += ap * dx; s += ap * ds; lam += ad * dl
    return x, lam, it

Gb = np.vstack([np.eye(nv), -np.eye(nv)]); hb = np.concatenate([np.full(nv, vmin), np.full(nv, -vmax)])
GL = np.vstack([Glin, Gb]); hL = np.concatenate([hlin, hb])
x = np.tile(v0, N).astype(float)
best = None
margin = np.zeros(N)
prev = None
for it in range(60):
    if time.time() > DEADLINE: break
    g0, _ = hv_fun(x); Jh = hv_jac(x)
    # g(x+d) ~ g0 + Jh d >= margin  ->  Jh x' >= margin - g0 + Jh x
    G = np.vstack([GL, Jh]); hh = np.concatenate([hL, margin - g0 + Jh @ x])
    xn, lam, nit = ipm_qp(Wq, fq, G, hh, x0=x)
    u = x2u(xn); s = simulate(u); viol, hv = violations(s, u); J = objective(u, s['v'])
    dif = np.abs(xn - x).max()
    print(f"it {it} ipm {nit} J={J:.10f} viol={viol:.3e} dx={dif:.3e} t={time.time()-T0:.1f}", file=sys.stderr)
    if viol <= 1e-9 and (best is None or J < best[0]):
        best = (J, u.copy())
    hvr = hv[1:]
    for r in range(N):
        if hvr[r] < 1e-10 and margin[r] < 1e-3 and abs(lam[-N + r]) > 0:
            margin[r] += max(-hvr[r], 0) + (1e-10 if hvr[r] < 0 else 0)
    x = xn
    if dif < 1e-10 and viol <= 1e-9:
        break
u = x2u(x); s = simulate(u)
if best is None:
    J, uu = objective(u, s['v']), u
else:
    J, uu = best
# clean bounds
uu = np.clip(uu, umin, umax)
s = simulate(uu)
viol, hv = violations(s, uu)
J = objective(uu, s['v'])
print("final J", J, "viol", viol, "min hv slack", hv.min(), file=sys.stderr)

out = {
    "problem_id": d.get("topic", "P0479"),
    "instance_sha256": "c2d1356819fc0cbda5d600824af3522028f0cb6305b63b9c60ea4d967dfe3db4",
    "decisions": {
        "u": uu.tolist(),
        "u_units": "m/s^2, rows i=k..k+N-1, columns AV 1..na front-to-rear",
        "v": s['v'].tolist(),
        "v_units": "m/s, rows i=k..k+N (includes start), columns AV 1..na",
        "p": s['p'].tolist(),
        "p_units": "m, rows i=k..k+N (includes start), columns AV 1..na",
        "hv_nominal_speed_h": s['h'].tolist(),
        "hv_position_mean_M": s['M'].tolist(),
        "hv_position_variance_V": s['V'].tolist(),
        "gp_mean": s['mus'].tolist(),
        "gp_variance": s['sigs'].tolist(),
        "hv_gap_slack": hv.tolist(),
    },
    "objective": float(J),
    "max_violation": float(viol),
}
with open(out_path, "w") as f:
    json.dump(out, f)
