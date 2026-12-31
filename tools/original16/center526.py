"""Independent upper test with a centered discounted-arrival count."""

from common import np
from fleet526 import stream, path
from comparisons import calls
from reuse_bounds import lower
from numba import njit, prange


@njit(parallel=True)
def many(a, w, H, seed, n):
    out = np.empty((n, 2))
    for i in prange(n):
        np.random.seed(seed + i)
        size = int(np.max(a[2]) * H * 1.25) + 128
        while True:
            raw = np.random.exponential(1.0, size)
            marks = np.random.random((size, 4))
            arrivals = stream(a, raw, marks, H)
            if len(arrivals):
                break
            size *= 2
        count = 2 * (len(arrivals) + len(a[8]) + 2)
        service = np.random.exponential(1.0, count)
        route = np.random.random(count)
        out[i, 0], out[i, 1] = path(a, w, arrivals, service, route, H)
    return out


def upper(d, obs, H):
    m = calls(d)["score"][1]
    cut = dict(d, parameters=dict(d["parameters"], horizon=H))
    mu = calls(cut)["score"][1]
    loss, tot = obs.T
    assert np.min(tot - loss) >= 0.0
    # A unit-bounded Poisson integral has MGF at most that of a
    # Poisson with the same mean. Bound the negative part discarded
    # after centering the count in the nonnegative-mean test.
    K = mu + 9.0 * np.sqrt(mu) + 10.0
    theta = np.log(K / mu)
    excess = np.exp(np.expm1(theta) * mu - theta * K - 1.0) / theta
    slopes = np.array([-0.4, -0.2, 0.0, 0.2, 0.4, 0.6, 0.8])
    ans = []
    for b in slopes:
        test = np.maximum(0.0, (1 - b) * tot - loss + max(b, 0.0) * K)
        l = lower(test, 1.0e-9 / len(slopes)) - max(b, 0.0) * (K + excess)
        l += b * (mu if b <= 0.0 else mu - 3.0e-7)
        ans.append(m - l + 1.0e-5)
    return np.array(ans)
