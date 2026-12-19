"""Fit explicit state-indexed feasible dispatch tables for the original call-centre process.

Each bucket has one nonnegative allocation per activity and capacities for its
classes and pools. An exact maximum-weight transportation solve selects the
allocation for every bucket. The trained dispatch map uses the table entries as
its first allocations, then serves available residual customers and staff using
its selected priority rule. The original stochastic objective is evaluated by
the continuous-time event simulator.

The maximum-weight LP is a policy construction step. Its dual certificate is
for that step. It is not a certificate for optimality of the full stochastic
control problem.
"""
from collections import deque
import numpy as np
from numba import njit


STAFF_SCALE = 4096
PRICE_SCALE = 65536


def actual_staffing(staffing):
    values = np.asarray(staffing, dtype=float)
    if values.ndim != 1 or not np.all(np.isfinite(values)) or np.any(values < 0):
        raise ValueError("Candidate staffing must be a finite nonnegative vector")
    # The policy family may select dyadic staff levels within the source real
    # domain. All active pools get strictly positive capacity, paid in full.
    return np.maximum(1.0 / 16, np.rint(STAFF_SCALE * values) / STAFF_SCALE)


def _paths(classes, pools, m, r):
    """Prepare every alternating pool-to-class path of the registered tree."""
    neighbors = [[] for _ in range(m + r)]
    for j, (i, k) in enumerate(zip(classes, pools)):
        neighbors[k].append((r + i, j))
        neighbors[r + i].append((k, j))
    if len(classes) != m + r - 1:
        raise ValueError("Registered activity graph must be a tree")
    entries = []
    for k in range(r):
        parent = {k: None}
        via = {}
        queue = deque([k])
        while queue:
            node = queue.popleft()
            for other, edge in neighbors[node]:
                if other not in parent:
                    parent[other] = node
                    via[other] = edge
                    queue.append(other)
        if len(parent) != m + r:
            raise ValueError("Disconnected activity graph")
        for i in range(m):
            node = r + i
            route = []
            while node != k:
                route.append(via[node])
                node = parent[node]
            entries.append((k, i, route[::-1]))
    # Short paths win identical-cost ties to reduce flow rearrangements.
    entries.sort(key=lambda rec: (len(rec[2]), rec[0], rec[1]))
    width = max(len(route) for _, _, route in entries)
    routes = np.full((len(entries), width), -1, dtype=np.int32)
    src = np.empty(len(entries), dtype=np.int32)
    dst = np.empty_like(src)
    lengths = np.empty_like(src)
    for no, (k, i, route) in enumerate(entries):
        src[no], dst[no], lengths[no] = k, i, len(route)
        routes[no, :len(route)] = route
    return routes, lengths, src, dst


def reward_ticks(instance, caps, variant):
    p = instance["parameters"]
    gamma, mu = np.asarray(p["gamma"]), np.asarray(p["mu"])
    cost = np.asarray(p["p"])
    cls = np.asarray(p["activity_class"], dtype=int) - 1
    horizon = float(p["T"])
    # Integration of the exact mean inventory balance expresses expected cost
    # as idle cost plus staffing minus E[integral of w_j(t) X_j(t) dt].
    # This reward is the time average of w_j(t); the fitted policy later acts
    # on the unaveraged, original event law.
    g = gamma[cls]
    average = cost[cls] * (
        mu + (g - mu) * (-np.expm1(-g * horizon)) / (g * horizon)
    )
    if variant == "marginal":
        rewards = np.broadcast_to(average, (len(caps), len(cls)))
    elif variant in ("pressure", "balanced"):
        law = p["arrival_law"]["atoms"]
        mass = sum(a["weight"] for a in law)
        intensity = np.zeros(len(gamma))
        for a in law:
            rates = np.asarray(a["rates"], dtype=float)
            width = np.diff(np.asarray(a["knots"], dtype=float))[:, None]
            intensity += (a["weight"] / mass) * np.sum(width * (rates[:-1] + rates[1:]) / (2 * horizon), axis=0)
        # The registered patience rates give a natural population scale under
        # zero dispatch. Higher observed occupancy favors this class when a
        # cross-trained pool faces competing demands.
        center = intensity / gamma
        amplitude = .82 if variant == "pressure" else .36
        factor = 1 + amplitude * np.tanh((caps - center) / np.maximum(1, np.sqrt(center)))
        rewards = average * factor[:, cls]
    else:
        raise ValueError("Unknown table fitting variant: " + str(variant))
    return np.maximum(1, np.rint(rewards * PRICE_SCALE)).astype(np.int32)


@njit
def _fit_rows(caps, staff, classes, pools, prices, routes, lengths, src, dst):
    """Successive maximum-gain augmentations and independent residual potentials."""
    states, m = caps.shape
    ell, r = len(classes), len(staff)
    output = np.zeros((states, ell), dtype=np.int32)
    class_dual = np.zeros((states, m), dtype=np.int32)
    pool_dual = np.zeros((states, r), dtype=np.int32)
    gains = np.empty(len(routes), dtype=np.int64)
    max_augmentations = 0
    for row in range(states):
        scores = prices[row]
        class_left = caps[row].astype(np.int64) * STAFF_SCALE
        pool_left = staff.copy()
        allocation = output[row]
        for path in range(len(routes)):
            gain = 0
            for e in range(lengths[path]):
                weight = scores[routes[path, e]]
                gain += weight if e % 2 == 0 else -weight
            gains[path] = gain
        num_steps = 0
        while True:
            best_path = -1
            best_gain = 0
            best_amount = 0
            for path in range(len(routes)):
                if gains[path] <= best_gain:
                    continue
                amount = min(pool_left[src[path]], class_left[dst[path]])
                for j in range(1, lengths[path], 2):
                    amount = min(amount, allocation[routes[path, j]])
                if amount > 0:
                    best_path = path
                    best_gain = gains[path]
                    best_amount = amount
            if best_path < 0:
                break
            for pos in range(lengths[best_path]):
                edge = routes[best_path, pos]
                if pos % 2 == 0:
                    allocation[edge] += best_amount
                else:
                    allocation[edge] -= best_amount
            pool_left[src[best_path]] -= best_amount
            class_left[dst[best_path]] -= best_amount
            num_steps += 1
        max_augmentations = max(max_augmentations, num_steps)
        # Longest path labels in the residual graph. For each original link
        # P->C impose h_C >= h_P + price. If its allocation is positive,
        # impose also h_P >= h_C - price. Nonbinding resource prices are zero.
        class_h = np.zeros(m, dtype=np.int64)
        pool_h = np.where(pool_left > 0, 0, -2**45).astype(np.int64)
        for _ in range(m + r + 1):
            changed = False
            for j in range(ell):
                i, k, price = classes[j], pools[j], scores[j]
                fwd = pool_h[k] + price
                if fwd > class_h[i]:
                    class_h[i] = fwd
                    changed = True
                rev = class_h[i] - price
                if allocation[j] > 0 and rev > pool_h[k]:
                    pool_h[k] = rev
                    changed = True
            if not changed:
                break
        for i in range(m):
            if class_h[i] < 0 or (class_left[i] > 0 and class_h[i] != 0):
                raise ArithmeticError("Invalid class shadow price")
            class_dual[row, i] = class_h[i]
        for k in range(r):
            if pool_h[k] > 0 or (pool_left[k] > 0 and pool_h[k] != 0):
                raise ArithmeticError("Invalid pool shadow price")
            pool_dual[row, k] = -pool_h[k]
        for j in range(ell):
            slack = class_h[classes[j]] - pool_h[pools[j]] - scores[j]
            if slack < 0 or (allocation[j] > 0 and slack != 0):
                raise ArithmeticError("Reduced costs failed exact certificate")
    return output, class_dual, pool_dual, max_augmentations


def fit_policy(instance, staffing, variant="marginal", layout=None):
    """Return the full physical allocations and exact integer LP duals for one candidate."""
    b = actual_staffing(staffing)
    if layout is None:
        from policy_matrix import build_layout
        layout = build_layout(instance, b)
    thresholds, radices, class_caps = layout
    caps = np.ascontiguousarray(class_caps, dtype=np.int32)
    p = instance["parameters"]
    cls = np.array(p["activity_class"], dtype=np.int32) - 1
    pools = np.array(p["activity_pool"], dtype=np.int32) - 1
    if caps.shape[1] != len(p["gamma"]) or len(b) != len(p["c"]) or np.min(caps)<1:
        raise ValueError("Class/pool dimension mismatch or nonpositive floor")
    if np.max(caps)*STAFF_SCALE>=2**31 or b.max()*STAFF_SCALE>=2**31:
        raise ValueError("Instance exceeds exact fixed-point representation range")
    routes = _paths(cls, pools, caps.shape[1], len(b))
    prices = reward_ticks(instance, caps, variant)
    ticks, class_dual, pool_dual, max_steps = _fit_rows(
        caps,np.rint(b*STAFF_SCALE).astype(np.int64),cls,pools,prices,*routes)
    return dict(thresholds=np.asarray(thresholds),radices=np.asarray(radices),class_caps=caps,
                staffing=b,allocations=ticks.astype(np.float64)/STAFF_SCALE,variant=variant,
                reward_ticks=prices,dual_class_ticks=class_dual,dual_pool_ticks=pool_dual,
                price_scale=PRICE_SCALE,staff_scale=STAFF_SCALE,max_augmentations=int(max_steps))

