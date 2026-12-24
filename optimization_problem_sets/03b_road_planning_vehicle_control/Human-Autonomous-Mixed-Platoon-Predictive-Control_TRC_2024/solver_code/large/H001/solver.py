import os, sys, time
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")
import json, base64, io
import numpy as np
import scipy.linalg.lapack as la

T0 = time.time()
SECS = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3000"))
DEADLINE = T0 + SECS - 60
Z95 = 1.6448536269514722

def log(*a):
    print("[%.1f]" % (time.time() - T0), *a, flush=True)

inst_path, out_path = sys.argv[1], sys.argv[2]
inst = json.load(open(inst_path))
dat = np.load(os.path.join(os.path.dirname(os.path.abspath(inst_path)), "data.npz"), allow_pickle=False)
init = dat["initial"].astype(np.int64)
pos = dat["position"].astype(np.int64)
ref = dat["reference"].astype(np.float64) / 64.0
N = int(inst["horizon"]); m = int(inst["platoon_size"]); n = N
T = 0.25
Rw, Q1, Q2 = [float(w) for w in inst["weights"]]
AMAX = float(inst["max_acceleration"]); AMIN = float(inst["min_acceleration"])
VMAX = float(inst["maximum_speed"]); VMIN = float(inst["minimum_speed"])
DELTA = float(inst["safe_distance"])
EXTRA = inst["human_extra_ticks"] / 256.0
gpd = inst["gp"]
bA = np.array(gpd["b"], float); cA = np.array(gpd["c"], float)
Lk = np.array(gpd["L"], float); Linv = np.linalg.inv(Lk)
alpha = float(gpd["signal"]); tau = float(gpd["noise"])
Xtr = np.array(gpd["training"], float); gtr = np.array(gpd["residual"], float)
dd = Xtr[:, None, :] - Xtr[None, :, :]
Ktr = alpha * np.exp(-0.5 * np.einsum('abi,ij,abj->ab', dd, Linv, dd))
Ainv = np.linalg.inv(Ktr + tau * np.eye(len(gtr)))
wgp = Ainv @ gtr
avh = np.array(inst["av_history"], float) / 64.0
hvh = np.array(inst["hv_history"], float) / 64.0

v0 = init / 64.0
P0 = pos / 256.0
# base positions B[j,t] = P0 + t*T*v0, t = 0..N+1
tt = np.arange(N + 2)
Bpos = P0[:, None] + tt[None, :] * T * v0[:, None]

def gp_eval(xh, xu):
    d = np.stack([xh - Xtr[:, 0, None], xu - Xtr[:, 1, None]], -1)  # (8,K,2)
    Ld = d @ Linv.T
    q = alpha * np.exp(-0.5 * np.sum(d * Ld, -1))  # (8,K)
    mu = wgp @ q
    Aq = Ainv @ q
    var = alpha - np.sum(q * Aq, 0)
    dq = -q[..., None] * Ld  # (8,K,2)
    dmu = np.einsum('s,ski->ki', wgp, dq)
    dvar = -2 * np.einsum('sk,ski->ki', Aq, dq)
    return mu, var, dmu, dvar

class Tail:
    """tail safety for a history convention; u = tail speeds u[0..N]"""
    def __init__(self, chrono):
        if chrono:
            self.uh = avh[::-1].copy(); self.hh = hvh[::-1].copy()  # uh[0]=u[-1]
        else:
            self.uh = avh.copy(); self.hh = hvh.copy()
        # linear map h[0..N-1] = hc + Hm @ uvar, uvar = u[1..N] (n entries)
        self.hc, self.Hm = self._arx_lin()

    def _arx(self, u):
        # u: u[0..N]; returns h[0..N-1]
        U = np.concatenate([self.uh[::-1], u])  # U[4+t] = u[t]
        Hh = np.concatenate([self.hh[::-1], np.zeros(N)])
        for t in range(N):
            s = 0.0
            for j in range(4):
                s += bA[j] * U[4 + t - 1 - j] - cA[j] * Hh[4 + t - 1 - j]
            Hh[4 + t] = s
        return Hh[4:]

    def _arx_lin(self):
        u = np.zeros(N + 1); u[0] = v0[-1]
        hc = self._arx(u)
        Hm = np.zeros((N, n))
        # impulse responses: linear part
        Ub = np.zeros((N + 5, n)); Hb = np.zeros((N + 4, n))
        for k in range(n):
            Ub[4 + 1 + k, k] = 1.0
        for t in range(N):
            s = np.zeros(n)
            for j in range(4):
                s += bA[j] * Ub[4 + t - 1 - j] - cA[j] * Hb[4 + t - 1 - j]
            Hb[4 + t] = s
        Hm = Hb[4:]
        return hc, Hm

    def eval(self, uvar, jac=True):
        """uvar = u[1..N]; returns c (N rows, k=1..N) and Jacobian wrt uvar"""
        u = np.concatenate([[v0[-1]], uvar])
        h = self.hc + self.Hm @ uvar  # h[0..N-1]
        hprev = np.concatenate([[self.hh[0]], h[:-1]])
        uprev = np.concatenate([[self.uh[0]], u[:N - 1]])
        mu, var, dmu, dvar = gp_eval(hprev, uprev)
        inc = (h - u[:N] + mu) / 4.0
        Vc = np.cumsum(var / 16.0)
        c = np.cumsum(inc) + Z95 * np.sqrt(Vc)
        if not jac:
            return c
        # d hprev[t]/duvar = Hm[t-1] for t>=1 ; d uprev[t]/duvar = e_{t-2} for t>=2
        dHp = np.zeros((N, n)); dHp[1:] = self.Hm[:-1]
        dUp = np.zeros((N, n)); dUp[np.arange(2, N), np.arange(0, N - 2)] = 1.0
        dU = np.zeros((N, n)); dU[np.arange(1, N), np.arange(0, N - 1)] = 1.0
        dmu_full = dmu[:, 0:1] * dHp + dmu[:, 1:2] * dUp
        dvar_full = dvar[:, 0:1] * dHp + dvar[:, 1:2] * dUp
        dinc = (self.Hm - dU + dmu_full) / 4.0
        Jc = np.cumsum(dinc, 0) + (Z95 / (2 * np.sqrt(Vc)))[:, None] * np.cumsum(dvar_full / 16.0, 0)
        return c, Jc

def Eop(X):  # speeds deviation: (x_k - x_{k-1})/T
    Y = X.copy(); Y[..., 1:] -= X[..., :-1]; return Y / T
def ETop(Y):
    X = Y.copy(); X[..., :-1] -= Y[..., 1:]; return X / T

def speeds_from_X(X):
    return v0[:, None] + Eop(X)  # v_1..v_N

TAIL_CONV = [True, False]
tails = [Tail(c) for c in TAIL_CONV]

def tail_rows(X, jac=True):
    """returns list of (c_rows, J_rows_wrt_xtail) for rows k=2..N"""
    uvar = v0[-1] + Eop(X[-1])
    out = []
    for tl in tails:
        if jac:
            c, Jc = tl.eval(uvar, True)
            out.append((c[1:], ETop(Jc[1:])))  # J wrt x = Jc @ E (E matrix): row-wise E^T applied
        else:
            out.append((tl.eval(uvar, False)[1:], None))
    return out

# Note Jc @ Emat: (Jc E)[r,q] = sum_k Jc[r,k] E[k,q]; E[k,k]=1/T, E[k,k-1]=-1/T -> (Jc[r,q]-Jc[r,q+1])/T = ETop on rows. ok

def objective_from_speeds(V):  # V: (m, N+1) full speeds incl v0
    acc = np.diff(V, axis=1) / T
    J = Rw * np.sum(acc ** 2)
    J += Q1 * np.sum((V[0, 1:] - ref[:N]) ** 2)
    J += Q2 * np.sum(np.diff(V[:, 1:], axis=0) ** 2)
    return J

# ---------------- IPM ----------------
EPS_SP = 2e-5; EPS_ACC = 1e-5; EPS_T = 2e-5
h_acc = AMAX - EPS_ACC; h_accl = -AMIN - EPS_ACC
h_sp = (Bpos[:-1, 2:N + 1] - Bpos[1:, 2:N + 1]) - DELTA - EPS_SP  # (m-1, n-1), x^j_k - x^{j-1}_k <= h
h_t = EXTRA - EPS_T
dv0 = v0[1:] - v0[:-1]

def grad0():
    F = np.zeros((m, n))
    F[0] += 2 * Q1 * ETop(v0[0] - ref[:N])
    W = np.repeat(dv0[:, None], n, 1)  # (m-1,n)
    G = 2 * Q2 * ETop(W)
    F[1:] += G; F[:-1] -= G
    return F

def Hop(X):
    A2 = Eop(Eop(X))
    Y = 2 * Rw * ETop(ETop(A2))
    Y[0] += 2 * Q1 * ETop(Eop(X[0]))
    Dx = Eop(X[1:] - X[:-1])
    G = 2 * Q2 * ETop(Dx)
    Y[1:] += G; Y[:-1] -= G
    return Y

f0 = grad0()

def Gops(X, tr):
    a = Eop(Eop(X))
    sp = X[1:, :n - 1] - X[:-1, :n - 1]
    return a, sp

def GTops(za_u, za_l, zsp, zt_list, Jt_list):
    Y = ETop(ETop(za_u - za_l))
    Y[1:, :n - 1] += zsp
    Y[:-1, :n - 1] -= zsp
    for zt, Jt in zip(zt_list, Jt_list):
        Y[-1] += Jt.T @ zt
    return Y

iu0 = np.arange(n); 
def flat_idx(k):
    r = np.arange(n - k); return r * n + r + k

FI0, FI1, FI2 = flat_idx(0), flat_idx(1), flat_idx(2)
FI1l = np.arange(n - 1) * n + n + np.arange(n - 1)  # (p+1,p)
FI2l = np.arange(n - 2) * n + 2 * n + np.arange(n - 2)
invT2 = 1 / T ** 2; invT4 = invT2 ** 2
ete_d0 = np.full(n, 2.0) * invT2; ete_d0[-1] = 1 * invT2
ete_d1 = np.full(n - 1, -1.0) * invT2
deg = np.full(m, 2.0); deg[0] = 1; deg[-1] = 1
tri_coef = 2 * Q2 * deg; tri_coef[0] += 2 * Q1

Lstore = None

def factor(wacc, wsp, wt_list, Jt_list):
    """wacc (m,n) total weight on acc rows (incl 2R); wsp (m-1,n-1)"""
    global Lstore
    wp = np.concatenate([wacc, np.zeros((m, 2))], 1)
    d0 = (wp[:, :n] + 4 * wp[:, 1:n + 1] + wp[:, 2:n + 2]) * invT4
    d1 = (-2 * wp[:, 1:n] - 2 * wp[:, 2:n + 1]) * invT4
    d2 = wp[:, 2:n] * invT4
    d0 += tri_coef[:, None] * ete_d0[None, :]
    d1 += tri_coef[:, None] * ete_d1[None, :]
    spd = np.zeros((m, n))
    spd[1:, :n - 1] += wsp; spd[:-1, :n - 1] += wsp
    d0 += spd
    # off-diagonal B_j (j>=1): b0 = -2Q2 ete_d0 - wsp[j-1] pad ; b1 = -2Q2 ete_d1
    b1 = -2 * Q2 * ete_d1
    tailblock = np.zeros((n, n))
    for wt, Jt in zip(wt_list, Jt_list):
        tailblock += (Jt.T * wt) @ Jt
    if Lstore is None:
        Lstore = np.empty((m, n, n))
    Sinv = None
    reg = 0.0
    for j in range(m):
        Dm = np.zeros((n, n))
        Df = Dm.reshape(-1)
        Df[FI0] = d0[j]; Df[FI1] = d1[j]; Df[FI1l] = d1[j]; Df[FI2] = d2[j]; Df[FI2l] = d2[j]
        if j == m - 1:
            Dm += tailblock
        if j > 0:
            b0 = -2 * Q2 * ete_d0.copy(); b0[:n - 1] -= wsp[j - 1]
            X = Sinv
            Y = b0[:, None] * X
            Y[:-1] += b1[:, None] * X[1:]
            Y[1:] += b1[:, None] * X[:-1]
            Zm = Y * b0[None, :]
            Zm[:, :-1] += Y[:, 1:] * b1[None, :]
            Zm[:, 1:] += Y[:, :-1] * b1[None, :]
            Dm -= Zm
        c, info = la.dpotrf(Dm, lower=1, clean=1, overwrite_a=1)
        if info != 0:
            Dm2 = Dm.copy()
            sc = 1e-10 * np.abs(np.diag(Dm2)).max()
            while info != 0:
                c, info = la.dpotrf(Dm2 + sc * np.eye(n), lower=1, clean=1)
                sc *= 10
        Lstore[j] = c
        if j < m - 1:
            ci, info = la.dpotri(c, lower=1)
            Sinv = np.tril(ci); Sinv += np.tril(ci, -1).T
    return wsp

def bmul(j, wsp, x):
    b0 = -2 * Q2 * ete_d0.copy(); b0[:n - 1] -= wsp[j - 1]
    b1 = -2 * Q2 * ete_d1
    y = b0 * x; y[:-1] += b1 * x[1:]; y[1:] += b1 * x[:-1]
    return y

def solve(Rhs, wsp):
    W = np.empty((m, n))
    prev = None
    for j in range(m):
        r = Rhs[j] if j == 0 else Rhs[j] - bmul(j, wsp, prev)
        w, info = la.dpotrs(Lstore[j], r, lower=1)
        W[j] = w; prev = w
    # W[j] = S_j^{-1} y_j ; back: x_j = W_j - S_j^{-1} B_{j+1} x_{j+1}
    X = np.empty((m, n))
    X[-1] = W[-1]
    for j in range(m - 2, -1, -1):
        t, info = la.dpotrs(Lstore[j], bmul(j + 1, wsp, X[j + 1]), lower=1)
        X[j] = W[j] - t
    return X

def ipm(max_time):
    X = np.zeros((m, n))
    a, sp = Gops(X, None)
    tl = tail_rows(X)
    s_au = np.maximum(h_acc - a, 1.0); s_al = np.maximum(h_accl + a, 1.0)
    s_sp = np.maximum(h_sp - sp, 1e-2)
    s_t = [np.maximum(h_t - c, 0.1) for c, _ in tl]
    z_au = np.ones_like(s_au); z_al = np.ones_like(s_al); z_sp = np.ones_like(s_sp)
    z_t = [np.ones_like(s) for s in s_t]
    ncon = s_au.size * 2 + s_sp.size + sum(s.size for s in s_t)
    best = None
    for it in range(200):
        a, sp = Gops(X, None)
        tl = tail_rows(X)
        Jt = [J for _, J in tl]; ct = [c for c, _ in tl]
        rd = Hop(X) + f0 + GTops(z_au, z_al, z_sp, z_t, Jt)
        rp_au = a + s_au - h_acc; rp_al = -a + s_al - h_accl
        rp_sp = sp + s_sp - h_sp
        rp_t = [c + s - h_t for c, s in zip(ct, s_t)]
        mu = (np.sum(s_au * z_au) + np.sum(s_al * z_al) + np.sum(s_sp * z_sp) + sum(np.sum(s * z) for s, z in zip(s_t, z_t))) / ncon
        rpn = max(np.abs(rp_au).max(), np.abs(rp_al).max(), np.abs(rp_sp).max(), max(np.abs(r).max() for r in rp_t))
        rdn = np.abs(rd).max()
        V = np.concatenate([v0[:, None], speeds_from_X(X)], 1)
        obj = objective_from_speeds(V)
        log("it %d obj %.6f mu %.3e rp %.3e rd %.3e" % (it, obj, mu, rpn, rdn))
        if rpn < 1e-9 and rdn < 1e-7 and mu < 1e-10:
            break
        if time.time() > max_time:
            log("time limit in IPM"); break
        wau = z_au / s_au; wal = z_al / s_al; wsp = z_sp / s_sp
        wt = [z / s for z, s in zip(z_t, s_t)]
        factor(2 * Rw + wau + wal, wsp, wt, Jt)

        def direction(rc_au, rc_al, rc_sp, rc_t):
            # rhs = -rd - G^T ((-rc + Z rp)/s)
            q_au = (-rc_au + z_au * rp_au) / s_au
            q_al = (-rc_al + z_al * rp_al) / s_al
            q_sp = (-rc_sp + z_sp * rp_sp) / s_sp
            q_t = [(-rc + z * rp) / s for rc, z, rp, s in zip(rc_t, z_t, rp_t, s_t)]
            rhs = -rd - GTops(q_au, q_al, q_sp, q_t, Jt)
            dX = solve(rhs, wsp)
            da, dsp = Gops(dX, None)
            dct = [J @ dX[-1] for J in Jt]
            ds_au = -rp_au - da; ds_al = -rp_al + da; ds_sp = -rp_sp - dsp
            ds_t = [-rp - dc for rp, dc in zip(rp_t, dct)]
            dz_au = (-rc_au - z_au * ds_au) / s_au
            dz_al = (-rc_al - z_al * ds_al) / s_al
            dz_sp = (-rc_sp - z_sp * ds_sp) / s_sp
            dz_t = [(-rc - z * ds) / s for rc, z, ds, s in zip(rc_t, z_t, ds_t, s_t)]
            return dX, (ds_au, ds_al, ds_sp, ds_t), (dz_au, dz_al, dz_sp, dz_t)

        def maxstep(v, dv):
            neg = dv < 0
            if not neg.any(): return 1.0
            return min(1.0, float(np.min(-v[neg] / dv[neg])))

        def steplen(ds, dz):
            al = 1.0
            for v, d in zip([s_au, s_al, s_sp] + s_t, list(ds[:3]) + ds[3]):
                al = min(al, maxstep(v, d))
            for v, d in zip([z_au, z_al, z_sp] + z_t, list(dz[:3]) + dz[3]):
                al = min(al, maxstep(v, d))
            return al

        dX, ds, dz = direction(s_au * z_au, s_al * z_al, s_sp * z_sp, [s * z for s, z in zip(s_t, z_t)])
        aa = steplen(ds, dz)
        mu_aff = (np.sum((s_au + aa * ds[0]) * (z_au + aa * dz[0])) + np.sum((s_al + aa * ds[1]) * (z_al + aa * dz[1]))
                  + np.sum((s_sp + aa * ds[2]) * (z_sp + aa * dz[2]))
                  + sum(np.sum((s + aa * d1) * (z + aa * d2)) for s, z, d1, d2 in zip(s_t, z_t, ds[3], dz[3]))) / ncon
        sig = min(1.0, (mu_aff / mu) ** 3)
        sm = sig * mu
        dX, ds, dz = direction(s_au * z_au + ds[0] * dz[0] - sm, s_al * z_al + ds[1] * dz[1] - sm,
                               s_sp * z_sp + ds[2] * dz[2] - sm,
                               [s * z + d1 * d2 - sm for s, z, d1, d2 in zip(s_t, z_t, ds[3], dz[3])])
        al = min(1.0, 0.995 * steplen(ds, dz))
        X = X + al * dX
        s_au = s_au + al * ds[0]; s_al = s_al + al * ds[1]; s_sp = s_sp + al * ds[2]
        s_t = [s + al * d for s, d in zip(s_t, ds[3])]
        z_au = z_au + al * dz[0]; z_al = z_al + al * dz[1]; z_sp = z_sp + al * dz[2]
        z_t = [z + al * d for z, d in zip(z_t, dz[3])]
        log("   sigma %.3e step %.4f" % (sig, al))
    return X

# --------------- rounding / verification ---------------
D = 1 << 24
def to_int(X):
    Preal = Bpos[:, 2:] + X  # P_2..P_{N+1}
    P0u = pos * (D // 64)
    sp0 = init * (D // 64)
    P1u = P0u + sp0
    Pu = np.rint(Preal * (4 * D)).astype(np.int64)
    Pall = np.concatenate([P0u[:, None], P1u[:, None], Pu], 1)  # P_0..P_{N+1}
    S = np.diff(Pall, axis=1)  # speeds 0..N
    return S

def verify(S, verbose=True):
    ok = True
    V = S / D
    acc4 = 4 * np.diff(S, axis=1)
    if acc4.max() > AMAX * D or acc4.min() < AMIN * D:
        ok = False; verbose and log("acc viol", acc4.max() / D, acc4.min() / D)
    if S.min() < VMIN * D or S.max() > VMAX * D:
        ok = False; verbose and log("speed viol")
    P0u = pos * (D // 64)
    Pall = np.concatenate([P0u[:, None], P0u[:, None] + np.cumsum(S[:, :N], 1)], 1)  # P_0..P_N
    gaps = Pall[:-1] - Pall[1:]
    if gaps.min() < DELTA * 4 * D:
        ok = False; verbose and log("gap viol", gaps.min() / (4 * D) - DELTA, np.sum(gaps < DELTA * 4 * D))
    tmarg = []
    for tl in tails:
        c = tl.eval(V[-1, 1:], jac=False)
        tmarg.append(EXTRA - c.max())
    if tmarg[0] < 0:
        ok = False
    verbose and log("tail margins (chrono, rev)", tmarg, "min gap slack", gaps.min() / (4 * D) - DELTA)
    return ok, objective_from_speeds(V), tmarg

def write(S, obj):
    buf = io.BytesIO()
    np.savez_compressed(buf, D=np.array(D, dtype=np.int64), speed=S.T.astype(np.int64))
    out = {"npz_base64": base64.b64encode(buf.getvalue()).decode(), "objective": float(obj)}
    with open(out_path, "w") as f:
        json.dump(out, f)

def fallback():
    # simple feasible: all vehicles constant speed? check; else return None
    S = np.repeat((init * (D // 64))[:, None], N + 1, 1)
    return S

if __name__ == "__main__":
    log("start, seconds", SECS)
    # write fallback first
    Sfb = fallback()
    okf, objf, _ = verify(Sfb)
    log("fallback ok", okf, objf)
    write(Sfb, objf)
    X = ipm(DEADLINE - 30)
    S = to_int(X)
    ok, obj, tm = verify(S)
    log("final ok", ok, "obj", obj)
    if ok or not okf:
        write(S, obj)
    log("done")
