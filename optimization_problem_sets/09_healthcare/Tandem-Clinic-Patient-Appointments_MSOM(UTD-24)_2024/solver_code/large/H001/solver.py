import sys, os, json, time, base64, io
import numpy as np

T0 = time.time()
try:
    SECLEFT = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "1800"))
except Exception:
    SECLEFT = 1800
CAP = float(os.environ.get("SOLVER_CAP", "420"))
BUDGET = max(20.0, min(CAP, SECLEFT - 120.0))
DEADLINE = T0 + BUDGET

inst_path, out_path = sys.argv[1], sys.argv[2]
inst = json.load(open(inst_path))
data_path = os.path.join(os.path.dirname(os.path.abspath(inst_path)), inst.get("data_file", "data.npz"))
dat = np.load(data_path, allow_pickle=False)
D = dat["duration"].astype(np.float64)  # (S,K,N)
S, K, N = D.shape
CW = dat["wait"].astype(np.float64); CL = dat["leisure"].astype(np.float64)
CI = dat["idle"].astype(np.float64); CR = dat["recover"].astype(np.float64)
CO = dat["overtime"].astype(np.float64); TH = dat["hours"].astype(np.float64)
UB = np.minimum.accumulate(TH[::-1])[::-1]  # a[k,n] <= min_{m>=n} T[m] implied by monotonicity
DT = np.ascontiguousarray(D.transpose(1, 2, 0))  # (K,N,S)


def full_sim(A):
    """single schedule A (K,N). returns per-patient cumulative cost prefix (mean), completions c (K,N,S), total."""
    pc = np.zeros(K)
    c_all = np.empty((K, N, S))
    cp = None
    for k in range(K):
        tot = np.zeros(S)
        cpat = None
        for n in range(N):
            a = A[k, n]
            r = np.full(S, a) if n == 0 else np.maximum(a, cpat)
            v = np.full(S, a) if k == 0 else np.maximum(a, cp[n])
            s = np.maximum(r, v)
            c = s + DT[k, n]
            tot += CW[k] * (s - r) + CI[n] * (s - v)
            if n >= 1:
                tot += CL[k] * (r - cpat)
            if k >= 1:
                tot += CR[n] * (v - cp[n])
            cpat = c
            c_all[k, n] = c
        cp = c_all[k]
        pc[k] = tot.mean()
    ot = sum(CO[n] * np.maximum(c_all[K - 1, n] - TH[n], 0.0).mean() for n in range(N))
    return pc, c_all, pc.sum() + ot


def batch_suffix(AB, k0, c_all):
    """AB (B,K,N) candidate schedules identical for patients <k0. returns cost of patients>=k0 + overtime (B,)"""
    B = AB.shape[0]
    tot = np.zeros((B, S))
    cp = None if k0 == 0 else [c_all[k0 - 1, n][None, :] for n in range(N)]
    for k in range(k0, K):
        cpat = None
        newcp = []
        for n in range(N):
            a = AB[:, k, n][:, None]
            if n == 0:
                r = a
            else:
                r = np.maximum(a, cpat)
            if k == 0:
                v = a
            else:
                v = np.maximum(a, cp[n])
            s = np.maximum(r, v)
            c = s + DT[k, n]
            tot += CW[k] * (s - r) + CI[n] * (s - v)
            if n >= 1:
                tot += CL[k] * (r - cpat)
            if k >= 1:
                tot += CR[n] * (v - cp[n])
            cpat = c
            newcp.append(c)
        cp = newcp
    for n in range(N):
        tot += CO[n] * np.maximum(cp[n] - TH[n], 0.0)
    return tot.mean(axis=1)


def feasible(A):
    if abs(A[0, 0]) > 1e-9: return False
    if (A < -1e-9).any(): return False
    if (A > TH[None, :] + 1e-9).any(): return False
    if (np.diff(A, axis=0) < -1e-9).any(): return False
    if (np.diff(A, axis=1) < -1e-9).any(): return False
    return True


def repair(A):
    A = np.array(A, dtype=np.float64)
    A = np.minimum(np.maximum(A, 0.0), UB[None, :])
    A[0, 0] = 0.0
    for k in range(K):
        for n in range(N):
            lo = 0.0
            if k > 0: lo = max(lo, A[k - 1, n])
            if n > 0: lo = max(lo, A[k, n - 1])
            A[k, n] = min(max(A[k, n], lo), UB[n])
    return A


def greedy_init(q):
    A = np.zeros((K, N))
    c_all = np.empty((K, N, S))
    for k in range(K):
        for n in range(N):
            lo = 0.0
            if k > 0: lo = max(lo, A[k - 1, n])
            if n > 0: lo = max(lo, A[k, n - 1])
            e = np.zeros(S)
            if n > 0: e = np.maximum(e, c_all[k, n - 1])
            if k > 0: e = np.maximum(e, c_all[k - 1, n])
            a = float(np.round(np.quantile(e, q))) if (k > 0 or n > 0) else 0.0
            a = min(max(a, lo), UB[n])
            if k == 0 and n == 0: a = 0.0
            A[k, n] = a
            r = np.full(S, a) if n == 0 else np.maximum(a, c_all[k, n - 1])
            v = np.full(S, a) if k == 0 else np.maximum(a, c_all[k - 1, n])
            c_all[k, n] = np.maximum(r, v) + DT[k, n]
    return A


def gen_moves(A, k, n):
    """candidate schedules (list) modifying entries with patient index >= k."""
    cands = []
    # single coordinate: all integer values in feasible window
    lo = 0.0
    if k > 0: lo = max(lo, A[k - 1, n])
    if n > 0: lo = max(lo, A[k, n - 1])
    hi = UB[n]
    if k < K - 1: hi = min(hi, A[k + 1, n])
    if n < N - 1: hi = min(hi, A[k, n + 1])
    if k == 0 and n == 0:
        lo = hi = 0.0
    cur = A[k, n]
    vals = np.arange(np.ceil(lo), np.floor(hi) + 1)
    if len(vals) > 40:
        vals = vals[np.abs(vals - cur) <= 20]
    for x in vals:
        if x != cur:
            B = A.copy(); B[k, n] = x; cands.append(B)
    # shift moves (with repair)
    for d in (-3, -2, -1, 1, 2, 3):
        # suffix along station n
        B = A.copy(); B[k:, n] += d; cands.append(B)
        # block patients>=k, stations>=n
        B = A.copy(); B[k:, n:] += d; cands.append(B)
        # patient row from station n
        B = A.copy(); B[k, n:] += d; cands.append(B)
        # all stations for patients >= k
        if n == 0:
            pass
    out = []
    for B in cands:
        B = repair_from(B, k)
        if not np.array_equal(B, A):
            out.append(B)
    return out


def repair_from(A, k0):
    A = np.minimum(np.maximum(A, 0.0), UB[None, :])
    A[0, 0] = 0.0
    for k in range(max(k0, 0), K):
        for n in range(N):
            lo = 0.0
            if k > 0: lo = max(lo, A[k - 1, n])
            if n > 0: lo = max(lo, A[k, n - 1])
            if A[k, n] < lo: A[k, n] = lo
            if A[k, n] > UB[n]: A[k, n] = UB[n]
    # upward violations for earlier patients can't arise since we only change >=k0 and clip to UB; but lowering may violate
    # lower bound from previous patients handled; upper (a[k0-1] <= a[k0]) handled by lo
    return A


def local_search(A, deadline, verbose=True):
    A = A.copy()
    pc, c_all, best = full_sim(A)
    improved = True
    sweep = 0
    while improved and time.time() < deadline:
        improved = False
        sweep += 1
        order = [(k, n) for k in range(K - 1, -1, -1) for n in range(N - 1, -1, -1)]
        for (k, n) in order:
            if time.time() > deadline: break
            cands = gen_moves(A, k, n)
            if not cands: continue
            AB = np.stack(cands)
            k0 = k
            pref = pc[:k0].sum()
            vals = pref + batch_suffix(AB, k0, c_all)
            i = int(np.argmin(vals))
            if vals[i] < best - 1e-9:
                A = AB[i]
                pc, c_all, nb = full_sim(A)
                best = nb
                improved = True
        if verbose:
            print(f"sweep {sweep} obj {best:.4f} t={time.time()-T0:.1f}", flush=True)
    return A, best


def fwd_bwd(A):
    r = np.empty((K,N,S)); v = np.empty((K,N,S)); s=np.empty((K,N,S)); c=np.empty((K,N,S))
    tot = np.zeros(S)
    for k in range(K):
        for n in range(N):
            a = A[k,n]
            r[k,n] = a if n==0 else np.maximum(a, c[k,n-1])
            v[k,n] = a if k==0 else np.maximum(a, c[k-1,n])
            s[k,n] = np.maximum(r[k,n], v[k,n]); c[k,n] = s[k,n]+DT[k,n]
            tot += CW[k]*(s[k,n]-r[k,n]) + CI[n]*(s[k,n]-v[k,n])
            if n>=1: tot += CL[k]*(r[k,n]-c[k,n-1])
            if k>=1: tot += CR[n]*(v[k,n]-c[k-1,n])
    for n in range(N): tot += CO[n]*np.maximum(c[K-1,n]-TH[n],0)
    obj = tot.mean()
    # backward
    gA = np.zeros((K,N))
    gc = np.zeros((K,N,S))
    for n in range(N): gc[K-1,n] += CO[n]*(c[K-1,n]>TH[n])
    for k in range(K-1,-1,-1):
        for n in range(N-1,-1,-1):
            g_c = gc[k,n]
            if n < N-1: g_c = g_c - CL[k]
            if k < K-1: g_c = g_c - CR[n]
            gs = g_c + CW[k] + CI[n]
            pick_r = r[k,n] >= v[k,n]
            gr = np.where(pick_r, gs, 0.0) - CW[k] + (CL[k] if n>=1 else 0.0)
            gv = np.where(pick_r, 0.0, gs) - CI[n] + (CR[n] if k>=1 else 0.0)
            if n==0: gA[k,n] += gr.sum()
            else:
                pa = A[k,n] >= c[k,n-1]
                gA[k,n] += gr[pa].sum(); gc[k,n-1] += np.where(pa,0.0,gr)
            if k==0: gA[k,n] += gv.sum()
            else:
                pa = A[k,n] >= c[k-1,n]
                gA[k,n] += gv[pa].sum(); gc[k-1,n] += np.where(pa,0.0,gv)
    return obj, gA/S


def adam(x, iters, lr=2.0, deadline=None):
    m=np.zeros_like(x); vv=np.zeros_like(x); best=(1e18,x.copy())
    for it in range(1,iters+1):
        if deadline is not None and time.time() > deadline: break
        o,g = fwd_bwd(x)
        if o<best[0]: best=(o,x.copy())
        m=0.9*m+0.1*g; vv=0.999*vv+0.001*g*g
        mh=m/(1-0.9**it); vh=vv/(1-0.999**it)
        lr_t = lr*(0.05+0.95*(1-it/iters))
        x = repair(x - lr_t*mh/(np.sqrt(vh)+1e-8))
    xr=repair(np.round(best[1])); return xr, full_sim(xr)[2]

def main():
    best_A, best_v = None, np.inf
    inits = []
    for q in (0.3, 0.4, 0.5, 0.6, 0.7):
        A = greedy_init(q)
        v = full_sim(A)[2]
        print("init q", q, v, flush=True)
        inits.append((v, q, A))
        if v < best_v:
            best_v, best_A = v, A
    write(best_A)
    inits.sort(key=lambda t: t[0])
    for v0, q, A in inits[:3]:
        if time.time() > DEADLINE - 10: break
        B, v = adam(A, 400, 2.0, DEADLINE - 10)
        print("adam q", q, v, f"t={time.time()-T0:.1f}", flush=True)
        if v < best_v:
            best_v, best_A = v, B
            write(best_A)
    A, v = local_search(best_A, DEADLINE)
    if v < best_v - 1e-9:
        best_A, best_v = A, v
        write(best_A)
    rng = np.random.default_rng(12345)
    it = 0
    while time.time() < DEADLINE - 30:
        it += 1
        B = repair(best_A + rng.uniform(-3, 3, size=best_A.shape))
        B, v = adam(B, 200, 1.0, DEADLINE - 25)
        if v < best_v + 2.0:
            B, v = local_search(B, DEADLINE - 5, verbose=False)
        print(f"ILS {it} v {v:.4f} best {best_v:.4f} t={time.time()-T0:.1f}", flush=True)
        if v < best_v - 1e-9:
            best_A, best_v = B, v
            write(best_A)
    write(best_A)

def write(A):
    A = repair(A)
    assert feasible(A)
    starts = np.empty((S, K, N)); fin = np.empty((S, N))
    cp = None
    total = np.zeros(S)
    for k in range(K):
        cpat = None; newcp = []
        for n in range(N):
            a = A[k, n]
            r = np.full(S, a) if n == 0 else np.maximum(a, cpat)
            v = np.full(S, a) if k == 0 else np.maximum(a, cp[n])
            s = np.maximum(r, v)
            starts[:, k, n] = s
            c = s + D[:, k, n]
            total += CW[k] * (s - r) + CI[n] * (s - v)
            if n >= 1: total += CL[k] * (r - cpat)
            if k >= 1: total += CR[n] * (v - cp[n])
            cpat = c; newcp.append(c)
        cp = newcp
    for n in range(N):
        fin[:, n] = np.maximum(TH[n], cp[n])
        total += CO[n] * (fin[:, n] - TH[n])
    obj = float(total.mean())
    buf = io.BytesIO()
    np.savez_compressed(buf, appointments=A, starts=starts, finish=fin)
    doc = {"npz_base64": base64.b64encode(buf.getvalue()).decode("ascii"), "objective": obj}
    tmp = out_path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(doc, f)
    os.replace(tmp, out_path)
    print(f"wrote obj {obj:.4f} t={time.time()-T0:.1f}", flush=True)


if __name__ == "__main__":
    main()
