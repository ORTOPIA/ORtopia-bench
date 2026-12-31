"""Event-driven policy search with paired arrivals and independent evaluation."""

from math import sqrt
import numpy as np
from numba import njit
from trajectory526 import destination


def inputs(d):
    p = d["parameters"]
    init = p["initial_state"]
    cars = init["ambulances"]
    law = p["laws"]
    dur = law["activity_durations"]
    data = p["arrival"]
    a = data["intensity"]
    starts = np.asarray(a["time_starts"], float)
    rates = np.asarray(a["aggregate_rates"])
    cells = np.array([r["rectangles"][0] for r in data["subregions"]])
    mass = np.array(a["densities"]) * np.prod(cells[:, 2:] - cells[:, :2], axis=1)
    assert np.allclose(mass.sum(axis=1), rates) and a["period"] == 24
    mass /= mass.sum(axis=1, keepdims=True)
    cum = mass.cumsum(1)
    cum /= cum[:, [-1]]
    B = np.asarray(list(p["bases"].values()))
    H = np.asarray(list(p["hospitals"].values()))
    hprob = np.cumsum([law["hospital_selection"]["probabilities"][k] for k in p["hospitals"]])
    hprob /= hprob[-1]
    X = np.asarray([q["origin"] for q in cars])
    assert all(q["status"] in ("serving_at_scene", "idle_at_base") for q in cars)
    busy = np.array([3 if q["status"] == "serving_at_scene" else 0 for q in cars])
    call = init["calls"][0]
    assert call["arrival_time"] == init["tau"] and all(c is None for c in init["calls"][1:])
    pars = np.array(
        [
            init["tau"],
            p["response_threshold"],
            p["travel"]["feature_time"]["speed"],
            p["discount_factor"],
            dur["turnout"]["value"],
            dur["scene"]["mean"],
            dur["hospital"]["mean"],
            law["transport"]["probability"],
            law["call_priority"]["probabilities"]["urgent"],
            len(init["calls"]),
            *call["location"],
            call["priority"] == "urgent",
        ]
    )
    # Expected demand covered from a base, averaged along each return segment,
    # and shared with each other destination. Only the policy uses quadrature.
    s = np.arange(5) / 5 + 0.1
    dx, dy = np.meshgrid(s, s)
    loc = (
        cells[:, None, :2]
        + np.column_stack((dx.ravel(), dy.ravel())) * (cells[:, None, 2:] - cells[:, None, :2])
    ).reshape(-1, 2)
    weights = np.repeat(mass / 25, 25, axis=1)
    dist = np.linalg.norm(B[:, None, :] - loc, axis=2)
    risk = (dist < pars[2] * (pars[1] - pars[4])).astype(float)
    kernels = np.exp(-np.linalg.norm(B[:, None, :] - B, axis=-1) / 1.2)
    home = np.linalg.norm(H[:, None, :] - B, axis=-1)
    marginal = weights @ risk.T
    center = weights @ dist.T
    cross = np.array([(risk * w) @ risk.T for w in weights])
    transit = np.empty((len(weights), len(H), len(B)))
    for j, h in enumerate(H):
        contribution = np.zeros_like(marginal)
        for f in s:
            r = np.linalg.norm((h * (1 - f) + B * f)[:, None, :] - loc, axis=2)
            contribution += weights @ (r < pars[2] * pars[1]).T / len(s)
        transit[:, j] = contribution
    return (
        pars,
        starts,
        rates,
        cells,
        cum,
        B,
        H,
        hprob,
        X,
        busy,
        kernels,
        home,
        marginal,
        center,
        cross,
        transit,
    )


@njit
def block(starts, t):
    h = t % 24
    z = 0
    while z + 2 < len(starts) and h >= starts[z + 1]:
        z += 1
    return z


@njit
def choose(w, k, h, i, state, dest, kernel, home, cover, center, cross, transit, features=None):
    # The price uses only public status, destinations and the clock.
    if len(w) == 15:
        assert features is None and transit.shape[2] > len(kernel)
        return destination(w, k, h, i, state, dest, kernel, home, cover, center, cross, transit)
    val = np.inf
    pick = -1
    mask = (1 << len(kernel)) - 1
    if len(w) > 8:
        for j in range(len(dest)):
            if i != j and (state[j] == 0 or state[j] == 6):
                mask &= ~(1 << dest[j])
    for b in range(len(kernel)):
        cost = (
            w[0] * home[h, b] - w[1] * cover[k, b] - w[2] * transit[k, h, b] + w[3] * center[k, b]
        )
        overlap = largest = repulsion = count = 0.0
        for j in range(len(dest)):
            if i == j or (state[j] != 0 and state[j] != 6):
                continue
            q = dest[j]
            overlap += cross[k, b, q]
            largest = max(largest, cross[k, b, q])
            repulsion += kernel[b, q]
            count += int(q == b)
        cost += w[4] * overlap + w[5] * largest + w[6] * repulsion + w[7] * count
        if len(w) > 8:
            # Incremental coverage of all currently untargeted demand.
            covered = cover[k, len(kernel) + mask] - cover[k, len(kernel) + (mask & ~(1 << b))]
            cost -= w[8] * covered
        if features is not None:
            features[b, 0] = home[h, b]
            features[b, 1] = -cover[k, b]
            features[b, 2] = -transit[k, h, b]
            features[b, 3] = center[k, b]
            features[b, 4] = overlap
            features[b, 5] = largest
            features[b, 6] = repulsion
            features[b, 7] = count
            features[b, 8] = -covered if len(w) > 8 else 0.0
        if cost < val:
            val = cost
            pick = b
    return pick


@njit
def nearest(B, x, y):
    z = 0
    dist = np.inf
    for i in range(len(B)):
        d = (B[i, 0] - x) ** 2 + (B[i, 1] - y) ** 2
        if d < dist:
            dist = d
            z = i
    return z


@njit
def path(a, w, arrivals, service, route, horizon, force=-1, epoch=0, features=None):
    (
        p,
        starts,
        rates,
        cells,
        cum,
        B,
        H,
        hprob,
        X,
        initial,
        kernel,
        home,
        cover,
        center,
        cross,
        transit,
    ) = a
    t, deadline, speed, discount, lag, scene, hospital, transport, urgent = p[:9]
    n = len(X)
    m = int(p[9])
    state = initial.copy()
    origin = X.copy()
    end = X.copy()
    due = np.full(n, np.inf)
    since = np.zeros(n)
    # idle, turnout, trip to scene, on scene, trip to hospital, handoff, return
    dest = np.empty(n, np.int64)
    slot = np.zeros(n, np.int64)
    cursor = step = mark = 0
    for i in range(n):
        dest[i] = nearest(B, X[i, 0], X[i, 1])
        if state[i] == 3:
            due[i] = t + service[step] * scene
            step += 1
    queue = np.zeros(m, np.int64)
    at = np.zeros(m)
    cx = np.zeros(m)
    cy = np.zeros(m)
    priority = np.zeros(m, np.int64)
    queue[0] = 1
    at[0] = t
    cx[0] = p[10]
    cy[0] = p[11]
    priority[0] = int(p[12])
    pending = 1
    total = discount**t * priority[0]
    loss = 0.0
    while True:
        # At most one queue dispatch per event from these initial states.
        if pending > 0:
            job = -1
            for z in range(m):
                if queue[z] == 1 and (
                    job < 0
                    or priority[z] > priority[job]
                    or (priority[z] == priority[job] and at[z] < at[job])
                ):
                    job = z
            car = -1
            dist = np.inf
            for j in range(n):
                if state[j] == 0:
                    x, y = end[j, 0], end[j, 1]
                elif state[j] == 6:
                    f = min(1.0, (t - since[j]) / (due[j] - since[j])) if due[j] > since[j] else 1.0
                    x = (1 - f) * origin[j, 0] + f * end[j, 0]
                    y = (1 - f) * origin[j, 1] + f * end[j, 1]
                else:
                    continue
                de = sqrt((x - cx[job]) ** 2 + (y - cy[job]) ** 2) / speed
                if de < dist:
                    car = j
                    dist = de
                    xx = x
                    yy = y
            if car >= 0:
                pending -= 1
                queue[job] = 2
                slot[car] = job
                if state[car] == 0:
                    state[car] = 1
                    due[car] = t + lag
                else:
                    state[car] = 2
                    due[car] = t + dist
                    end[car, 0] = cx[job]
                    end[car, 1] = cy[job]
        j = np.argmin(due)
        start = t
        if arrivals[cursor, 0] < due[j]:
            t = arrivals[cursor, 0]
            if t > horizon:
                break
            hot = int(arrivals[cursor, 3])
            total += discount**t * hot
            for z in range(m):
                if queue[z] == 0:
                    queue[z] = 1
                    pending += 1
                    at[z] = t
                    priority[z] = hot
                    cx[z] = arrivals[cursor, 1]
                    cy[z] = arrivals[cursor, 2]
                    break
            cursor += 1
            continue
        t = due[j]
        s = state[j]
        x = end[j, 0]
        y = end[j, 1]
        if s == 1:
            z = slot[j]
            end[j, 0] = cx[z]
            end[j, 1] = cy[z]
            state[j] = 2
            due[j] = t + sqrt((x - cx[z]) ** 2 + (y - cy[z]) ** 2) / speed
        elif s == 2:
            z = slot[j]
            queue[z] = 0
            if priority[z] and t - at[z] > deadline:
                loss += discount**start
            state[j] = 3
            due[j] = t + service[step] * scene
            step += 1
        elif s == 4:
            state[j] = 5
            due[j] = t + service[step] * hospital
            step += 1
        elif s == 6:
            state[j] = 0
            due[j] = np.inf
        else:
            return_trip = True
            if s == 3:
                v = route[mark]
                mark += 1
                if v < transport:
                    h = np.searchsorted(hprob, route[mark], side="right")
                    mark += 1
                    return_trip = False
                    state[j] = 4
                    dest[j] = h
                    end[j, 0] = H[h, 0]
                    end[j, 1] = H[h, 1]
                else:
                    q = nearest(B, x, y)
            else:
                if t > horizon:
                    break
                q = choose(
                    w,
                    block(starts, t),
                    dest[j],
                    j,
                    state,
                    dest,
                    kernel,
                    home,
                    cover,
                    center,
                    cross,
                    transit,
                    features if force >= 0 and epoch == 0 else None,
                )
                if force >= 0 and epoch == 0:
                    q = force
                    force = -1
                epoch -= 1
            if return_trip:
                dest[j] = q
                state[j] = 6
                since[j] = t
                origin[j, 0] = x
                origin[j, 1] = y
                end[j, 0] = B[q, 0]
                end[j, 1] = B[q, 1]
            due[j] = t + sqrt((x - end[j, 0]) ** 2 + (y - end[j, 1]) ** 2) / speed
        if t > horizon:
            break
    return loss, total


@njit
def stream(a, dt, marks, horizon):
    p, starts, rates, cells, cum = a[:5]
    t = p[0]
    arrivals = np.empty((len(dt), 4))
    for i in range(len(dt)):
        r = dt[i]
        while True:
            k = block(starts, t)
            end = 24 * (t // 24) + starts[k + 1]
            if r < rates[k] * (end - t):
                t += r / rates[k]
                break
            r -= rates[k] * (end - t)
            t = end
        arrivals[i, 0] = t
        if t > horizon:
            return arrivals[: i + 1]
        j = np.searchsorted(cum[k], marks[i, 0], side="right")
        for l in range(2):
            arrivals[i, l + 1] = cells[j, l] + (cells[j, l + 2] - cells[j, l]) * marks[i, l + 1]
        arrivals[i, 3] = marks[i, 3] < p[8]
    return arrivals[:0]
