import numpy as np
import scipy.integrate as si
from decimal import Decimal as D, localcontext

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 55
        cfg = instance
        N = 8192
        Tmax = 5
        a0 = D(str(cfg['gamma_shape']))
        b0 = D(str(cfg['gamma_rate_days']))
        alpha = D(str(cfg['alpha_per_day']))
        r = D(str(cfg['wtp_exponential_mean_USD']))
        aa = [a0 + 2, a0 + 1, a0]
        A = np.array(aa, dtype=float)
        h = D(Tmax) / N
        M = b0 * D(Tmax).exp()

        def ode(t, w):
            return A * (1 + np.log(float(alpha * b0) * np.exp(t) * w / A) + w - np.r_[0.0, w[:-1]])

        def run491(up):
            B = [a / (D(1).exp() * alpha * M + (0 if up else a + 1)) for a in aa]
            W = si.solve_ivp(ode, [Tmax, 0], np.array(B, dtype=float), method='DOP853', rtol=1e-13, atol=1e-14, t_eval=np.linspace(Tmax, 0, N + 1))
            assert W.success
            W = W.y.T[::-1]
            assert np.all(W > 0)
            V = np.vstack([ode(i * float(h), w) for i, w in enumerate(W)]) * float(h)
            diff = W[1:] - W[:-1]
            C = np.stack((W[:-1], V[:-1], 3 * diff - 2 * V[:-1] - V[1:], -2 * diff + V[:-1] + V[1:]), axis=-1)
            bound = D(0)
            jump = D(0)
            errs = []
            for i, row in enumerate(C):
                prev = [D(0)] * 4
                errjump = D(0)
                cell = []
                for j, coefs in enumerate(row):
                    c = [D(str(q)) for q in coefs]
                    a = aa[j]
                    assert D('0.01') < c[0] < D('10') and all((abs(v) < 1 for v in c[1:]))
                    x, y, z = [k / c[0] for k in c[1:]]
                    q = abs(x) + abs(y) + abs(z)
                    assert q < D('0.02')
                    d0 = 1 + (alpha * b0 * c[0] / a).ln() + i * h
                    residual = [c[1] / h - a * (d0 + c[0] - prev[0]), 2 * c[2] / h - a * (h + x + c[1] - prev[1]), 3 * c[3] / h - a * (y - x * x / 2 + c[2] - prev[2]), -a * (z - x * y + x * x * x / 3 + c[3] - prev[3])]
                    tail = (q * q - x * x - 2 * abs(x * y)) / 2 + (q ** 3 - abs(x ** 3)) / 3 + q ** 4 / (4 * (1 - q))
                    err = sum(map(abs, residual)) + a * tail
                    bound = max(bound, err)
                    cell.append(err)
                    errjump = max(errjump, abs(sum(c) - D(str(W[i + 1, j]))))
                    prev = c
                jump += errjump
                errs.append((cell, errjump))
            terminal = max((abs(D(str(W[-1, j])) - B[j]) for j in range(3)))
            errv = [terminal] * 3
            decay = [(-a * h).exp() for a in aa]
            for cell, dj in errs[::-1]:
                mlast = D(0)
                for j in range(3):
                    e = errv[j] + dj
                    c = mlast + cell[j] / aa[j]
                    errv[j] = e * decay[j] + c * (1 - decay[j]) + D('1e-28')
                    mlast = max(e, errv[j])
            total = r * (errv[-1] + D('1e-20'))
            start = r * D(str(W[0, -1]))
            return start + (1 if up else -1) * total
        return {'lower_bound': run491(False), 'upper_bound': run491(True)}
