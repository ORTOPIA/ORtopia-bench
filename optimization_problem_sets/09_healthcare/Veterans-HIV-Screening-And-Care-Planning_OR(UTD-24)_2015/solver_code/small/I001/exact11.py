import numpy as np
import json
from fractions import Fraction as F

def VEC(seq):
    return np.array([F(x) for x in seq], dtype=object)

def zero():
    return VEC([0] * 14)

def solve(A, b):
    n = len(b)
    aug = [list(a) + [z] for a, z in zip(A, b)]
    for i, row in enumerate(aug):
        assert row[i]
        row[:] = [x / row[i] for x in row]
        for j, z in enumerate(aug):
            if i != j and z[i]:
                z[:] = [x - y * z[i] for x, y in zip(z, row)]
    return VEC([z[-1] for z in aug])

def run(d, r, spend, load):
    H = d['T'] * 12
    assert H == 24 and d['M_part'] == 2
    N = np.array([v[r] for v in d['N']], dtype=object)
    U, W, E, M, D = [VEC([v[r] for v in d['initial'][k]]) for k in 'UWEMD']
    J = np.array(d['theta_untreat'][r], dtype=object)
    T = np.array(d['theta_treat'][r], dtype=object)
    q = VEC(d['q'])
    gamma = d['alpha'] * d['beta']
    z = VEC(d['z'])
    assert all((v >= 0 for v in N.ravel())) and 0 < gamma < 1 and (d['eta_M'][13] == d['eta_D'][13] == 0)
    assert list(z) == [0] * 3 + [1] * 10 + [0] and min(J.ravel()) >= 0 and (min(T.ravel()) >= 0)
    assert not any(J[1:, 0]) and (not any(T[1:, 0])) and (not any(J[13, :13])) and (not any(T[13, :13])) and (M[0] == E[0] == D[0] == 0) and (q[13] == 0)
    pop = sum(U + W + E + M + D)
    primal = F(0)
    cands = []
    A0 = U + W + E + M
    D0 = D.copy()
    M0 = M.copy()
    L = []

    def active(t):
        if t == 0:
            return [3, 4, 5, 6]
        if t <= 7:
            return [4, 5]
        if t <= 21:
            return [5]
        return []
    for t in range(H):
        assert all((min(v) >= 0 and max(v) <= pop for v in (U, W, E, M, D))), (r, t, [(float(min(v)), float(max(v) - pop)) for v in (U, W, E, M, D)])
        A = U + W + E + M
        primal += q @ (A + D)
        S = 1 if t <= 21 else 0
        V = gamma * S * U
        for u, v in zip(U, V):
            j = int(2 * u >= pop)
            for m in range(2):
                lo = pop * m / 2
                hi = lo + pop / 2
                off = d['K'] * (m != j)
                assert lo * (m == j) <= u <= pop + (hi - pop) * (m == j)
                assert max(gamma * lo * S - off, gamma * hi * S + gamma * u - gamma * hi - off) <= v <= min(gamma * hi * S + off, gamma * lo * S + gamma * u - gamma * lo + off)
        R = W.copy()
        R[:7] += V[:7]
        R[7:] += U[7:]
        R[0] = R[13] = 0
        lag = zero()
        lag[1:7] = (1 - gamma) * U[1:7]
        L.append(lag)
        M1 = J.T @ M - T.T @ (z * M)
        care = zero()
        if t <= 21:
            act = active(t)
            care = (E + R) * z
            care[act] = 0
            arr = J.T @ (E + R) - T.T @ care
            care[act] = solve(T.T[np.ix_(act, act)], arr[act])
            assert all((0 <= v <= w + e for v, w, e in zip(care, R, E))), (r, t, 'care')
            assert all(z * care == care)
        U1 = J[:7].T @ (U - V)[:7] + N[:, t]
        W1 = J.T @ (W - R) + J[:7].T @ V[:7] + J[7:].T @ U[7:]
        E1 = J.T @ (E + R) - T.T @ care
        D1 = T.T @ (D + z * M + care)
        assert all((E1[j] == 0 for j in active(t)))
        assert all(U1 + W1 + E1 + M1 == J.T @ A - T.T @ (care + z * M) + N[:, t])
        spend[t // 12] += sum((d['C_S'][i] * (V[i] if i < 7 else U[i]) for i in range(13))) + sum((d['C_X'][i][j] * v[i] for j, v in enumerate((U, W, E, M, D)) for i in range(13)))
        load['P'][t] += sum(V[:7]) + sum(U[7:13])
        load['L'][t] += sum(R[:13])
        load['S'][t] += M @ d['eta_M'] + D @ d['eta_D']
        pop += sum(N[:, t])
        U, W, E, M, D = (U1, W1, E1, M1, D1)
    assert all((min(v) >= 0 and max(v) <= pop for v in (U, W, E, M, D))), (r, 'final')
    a = zero()
    b = zero()
    m = zero()
    const = F(0)
    margins = []
    for t in reversed(range(H)):
        p = zero()
        e = zero()
        gain = T @ (b - a)
        act = active(t)
        if act:
            e[act] = solve(T[np.ix_(act, act)], gain[act])
        p[3:13] = (gain - T @ e)[3:13]
        assert all(p[act] == 0)
        assert min(p) >= 0 and min(e) >= 0, (r, t, 'negative dual', float(min(p)), float(min(e)))
        assert max((J @ (m - e))[1:3]) <= 0, (r, t, 'IM', float(max((J @ (m - e))[1:3])))
        assert p[0] == 0 and e[13] == 0
        if t >= 22:
            assert not any(p) and (not any(e))
        extra = p + J @ e
        extra[0] = 0
        const += a @ N[:, t] - extra @ L[t]
        a, b, m = (q + J @ a + extra, q + T @ b, J @ (m - e) - z * (T @ (m - e)))
    dual = a @ A0 + b @ D0 + m @ M0 + const
    assert dual == primal
    return dual

def solve(instance_json):
    d = json.loads(instance_json, parse_float=F)
    spend = [sum(d['w']) * 36] * 2
    load = {s: [F(0)] * 24 for s in 'PLS'}
    ans = sum((run(d, r, spend, load) for r in [0, 1]))
    assert all((a <= b for a, b in zip(spend, d['B'])))
    for s in 'PLS':
        assert 1 - d['service_alpha'][s] >= F(8, 100)
        for w in d['workers_at'][s]:
            assert max(load[s]) <= d['A'][s][w] / d['y'][s][w] - 3 / d['service_tau'][s]
    return ans
