"""Location-dependent dual prices on returning vehicles, for arbitrary fleet size."""

from common import np
from joint526 import disks, refine_cells


def profiles(a, grid, num, slices, train):
    p, _, rates, cells, cum, B, H, _, X = a[:9]
    deadline, speed, lag = p[1], p[2], p[4]
    rect, mass = refine_cells(a)
    mx, my = cells[:, 2:].max(axis=0)
    mx += 1.0e-8
    my += 1.0e-8
    assert (
        (cells[:, :2] >= 0.0).all()
        and np.all(np.vstack([B, H, X]) >= 0.0)
        and np.all(np.vstack([B, H, X]) <= [mx, my])
    )
    idle = disks(B, rect, speed * (deadline - lag) + 1.0e-7, slices)
    centers = (np.indices((grid, grid)).reshape(2, -1).T + 0.5) * [mx / grid, my / grid]
    free = disks(
        centers,
        rect,
        speed * deadline + (0.0 if train else 0.5 * np.hypot(mx, my) / grid) + 1.0e-7,
        slices,
    )
    u = (np.arange(num) + 0.5) / num
    dist = np.linalg.norm(H[:, None] - B, axis=2)
    pts = (H[:, None, None] * (1.0 - u[:, None]) + B[None, :, None] * u[:, None]).reshape(-1, 2)
    eps = np.repeat(dist.ravel() / (2 * num), num)
    leg = np.zeros((len(pts), len(rect)))
    ix = np.ceil(eps * 60)
    for j in np.unique(ix):
        offset = 0.0 if train else j / 60.0
        leg[ix == j] = disks(pts[ix == j], rect, speed * deadline + offset + 1.0e-7, slices)
    beta = -np.log(p[3])
    duration = dist[:, :, None] / speed
    discount = (
        np.exp(-beta * duration * np.arange(num) / num) * (-np.expm1(-beta * duration / num)) / beta
    )
    return mass, idle, free, leg, discount


def solve(a, prof, distribution, base, depart, steps=850):
    # Maximize the occupation bound using projected subgradients. No
    # derivative or stationarity condition enters the final inequality.
    mass, idle, free, leg, intervals = prof
    R = len(free)
    M = np.vstack([free, leg])
    K = len(mass)
    c = len(a[8])
    W = mass.repeat(c, axis=0)
    rate = a[2].repeat(c)
    weights = distribution[:, :2, 1:].sum(1).ravel()
    count = np.tile(np.arange(1, c + 1), K)
    mx = np.max(W @ idle.T, axis=1)
    v = np.ones((len(W), len(mass[0]) + 1))
    v[:, -1] = 1.0
    b1 = b2 = 0.0
    best = -np.inf
    avg = None
    for it in range(steps):
        q = W * v[:, :-1]
        z = v[:, -1] * mx
        residual = q @ idle.T - z[:, None]
        price = (q @ M.T - z[:, None]) * rate[:, None]
        # The active dual row at each coordinate sets its fee.
        j = np.argmax(price, axis=0)
        gamma = price[j, np.arange(len(j))]
        fee = np.maximum(gamma, 0.0)
        total = (intervals * fee[R:].reshape(intervals.shape)).sum(-1)
        l = total.argmax(1)
        H = np.arange(len(l))
        val = (
            (q.sum(1) - z * count - np.maximum(0.0, residual).sum(1)) @ weights
            - base * fee[:R].max()
            - depart @ total[H, l]
        )
        if val > best:
            best = val
            take = v.copy()
        if it >= steps // 2:
            if avg is None:
                avg = v.copy()
            else:
                avg += (v - avg) / (it - steps // 2 + 1.0)
        grad = np.zeros_like(price)
        active = np.zeros_like(intervals)
        active[H, l] = intervals[H, l] * depart[:, None]
        loss = np.zeros(len(j))
        loss[R:] = active.ravel()
        loss[np.argmax(fee[:R])] = base
        grad[j, np.arange(len(j))] = loss * rate[j] * (gamma > 0.0)
        pos = (residual > 0.0) * weights[:, None]
        dq = weights[:, None] - pos @ idle - grad @ M
        dz = -weights * count + pos.sum(1) + grad.sum(1)
        d = np.column_stack([dq * W, dz * mx])
        b1 = 0.85 * b1 + 0.15 * d
        b2 = 0.99 * b2 + 0.01 * d * d
        v = np.clip(v + 0.038 * (1.0 - it / steps + 0.05) * b1 / (np.sqrt(b2) + 1.0e-10), 0.0, 1.0)
    return np.array([take, avg]), best


def check(a, mats, prof, params, base, depart):
    mass, idle, free, leg, intervals = prof
    K = len(mass)
    c = len(a[8])
    # Every idle car at a *distinct* base contributes at most its
    # threshold plus that base's positive excess. Mobile cars use
    # their own position fee above the threshold. Repeated idle bases
    # cost nothing extra. Discarding mass w-q pays for all overlaps.
    W = mass.repeat(c, axis=0)
    rate = a[2].repeat(c)
    theta = np.clip(params[:, -1], 0.0, 1.0) * np.max(W @ idle.T, axis=1)
    q = W * np.clip(params[:, :-1], 0.0, 1.0)
    count = np.tile(np.arange(1, c + 1), K)
    value = q.sum(1) - theta * count - np.maximum(q @ idle.T - theta[:, None], 0.0).sum(1) - 3.0e-7
    original = mats[:, c + 1 :].reshape(-1, c + 1, c + 1)
    basic = 1.0 - np.minimum(mats[:, 1 : c + 1], np.diagonal(original, axis1=1, axis2=2)[:, 1:])
    # No charge is needed on rows where a preexisting estimate wins.
    win = value > basic.ravel()

    def fee(m):
        return (
            np.maximum(0.0, ((q @ m.T - theta[:, None]) * rate[:, None] * win[:, None]).max(axis=0))
            + 2.0e-7
        )

    cost = (
        base * fee(free).max()
        + depart @ (intervals * fee(leg).reshape(intervals.shape)).sum(2).max(1)
        + 2.0e-6
    )
    benefit = np.maximum(value.reshape(K, c), basic)
    A = np.zeros((K, 4, c + 1))
    A[:, 0, 1:] = np.minimum.accumulate(benefit, axis=1)
    A[:, 2, 1:] = basic[:, :1]
    A[:, 1, 1:] = np.minimum(A[:, 2, 1:], A[:, 0, 1:])
    A[:, 3, 1:] = 1.0
    return np.maximum(0.0, A - 1.0e-7), cost
