"""Certify an anticipating FIFO policy, restricted to the registered I001 network.

The only submitted decisions are bits for states where all three buffers
are occupied. The table uses lexicographic (a,x,y,shared_label,pair_label,
next_finished) order, X before Y. Bit one serves A, bit zero serves X and
Y together. Everywhere else use the unique non-idling action. At the
first exit permanently switch to the non-idling exclusive-first policy.
Values in this module are recomputed, never supplied by a solver.
"""

import base64
import hashlib
import math
import zlib
from fractions import Fraction

import numpy as np
from numba import njit

INSTANCE = "5384c6b7b04e693210c60fd62b19a8274fb0e34e8354112a214f00407b2c3e98"
H = 1 << 34


def require(condition, message):
    if not condition:
        raise ValueError(message)


def decode(rule):
    # No sidecars or paths. Restrict the network, memory use and work factor
    # before decompressing. The largest legal table contains 156.2M actions.
    limits = {"n": (2, 23), "bound": (2, 29), "mini": (1, 9),
              "ka": (3, 512), "kb": (5, 512), "da": (1, 171), "db": (1, 108)}
    require(type(rule) is dict and rule.keys() == limits.keys() | {"actions", "actions_sha256"},
            "Expected bounded phase parameters and an inline action table")
    for key, (lo, hi) in limits.items():
        require(type(rule[key]) is int and lo <= rule[key] <= hi, "Invalid " + key)
    n, bound, mini, ka, kb, da, db = (rule[k] for k in limits)
    states = np.array([(a, x, y) for a in range(n) for x in range(n) for y in range(n)
                       if a + max(x, y) < bound and min(x, y) < mini], dtype=np.int64)
    table = np.full((n + 1,) * 3, -1, dtype=np.int64)
    table[tuple(states.T)] = np.arange(len(states))
    joint = (states[:, 1] > 0) & (states[:, 2] > 0)
    choice = joint & (states[:, 0] > 0)
    count = int(choice.sum()) * (da + 1) * (db + 1) * 2
    require(count > 0, "Empty choice table")
    length = (count + 7) // 8
    payload = rule["actions"]
    require(type(payload) is str and 0 < len(payload) <= 4 * ((length + length // 100 + 66) // 3),
            "Invalid length for compressed action table")
    compressed = base64.b64decode(payload, validate=True)
    require(base64.b64encode(compressed).decode("ascii") == payload, "Invalid Base64 encoding")
    stream = zlib.decompressobj()
    try:
        data = stream.decompress(compressed, length + 1)
    except zlib.error as exc:
        raise ValueError("Invalid compressed data") from exc
    require(stream.eof and not stream.unused_data and not stream.unconsumed_tail and
            len(data) == length, "Invalid length or trailing data")
    require(not (count % 8 and data[-1] >> (count % 8)), "Invalid padding bits")
    require(hashlib.sha256(data).hexdigest() == rule["actions_sha256"], "Action digest mismatch")
    actions = np.unpackbits(np.frombuffer(data, dtype=np.uint8), count=count, bitorder="little")
    actions = actions.reshape((-1, da + 1, 2 * (db + 1)))
    index = np.full(len(states), -1, dtype=np.int64)
    index[choice] = np.arange(len(actions))
    return states, table, joint, actions, index, ka, kb


@njit
def estimate(states, table, joint, action, index, ka, kb):
    # Fixed-action Gauss-Seidel sweeps only. They propose test values for the
    # integer certificate; neither convergence nor floating precision is trusted.
    m, p, q = len(states), action.shape[1], action.shape[2]
    shared = np.zeros((m, q))
    pair = np.zeros((m, p))
    value = np.zeros((m, p, q))
    for iteration in range(360):
        worst = 0.0
        for t in range(m):
            a, x, y = states[t]
            row = index[t]
            i = table[a + 1, x, y]
            j = table[a, x + 1, y]
            k = table[a, x, y + 1]
            cost = 28 * a + 21 * x + 40 * y
            base = 2.0 * cost
            if i < 0:
                base += 7 * (cost + 28 + 311.5)
            if j < 0:
                base += 7 * (cost + 21 + 311.5)
            if k < 0:
                base += 7 * (cost + 40 + 311.5)
            end = q if joint[t] else 1
            for h in range(p):
                if not joint[t]:
                    v = base
                    if i >= 0:
                        v += 7 * pair[i, h]
                    if j >= 0:
                        v += 7 * pair[j, h]
                    if k >= 0:
                        v += 7 * pair[k, h]
                    if a:
                        post = shared[table[a - 1, x, y], 0] if not h else value[t, h - 1, 0]
                        rate = 2 if h == p - 1 else ka
                        v = (v + 8 * rate * post) / (23 + 8 * rate)
                    elif x + y:
                        dest = table[0, max(0, x - 1), max(0, y - 1)]
                        v = (v + 16 * pair[dest, h]) / 39
                    else:
                        v /= 23
                    worst = max(worst, abs(v - value[t, h, 0]))
                    pair[t, h] = value[t, h, 0] = v
                    continue
                for f in range(q):
                    v = base
                    if i >= 0:
                        v += 7 * value[i, h, f]
                    if j >= 0:
                        v += 7 * value[j, h, f]
                    if k >= 0:
                        v += 7 * value[k, h, f]
                    if a and action[row, h, f]:
                        post = shared[table[a - 1, x, y], f] if not h else value[t, h - 1, f]
                        rate = 2 if h == p - 1 else ka
                    else:
                        rate = 4 if f >= q - 2 else kb
                        if f >= 2:
                            post = value[t, h, f - 2]
                        elif f == 1:
                            post = pair[table[a, x, y - 1], h]
                        else:
                            post = pair[table[a, x - 1, y], h]
                    v = (v + 8 * rate * post) / (23 + 8 * rate)
                    worst = max(worst, abs(v - value[t, h, f]))
                    value[t, h, f] = v
                z = (value[t, h, q - 2] + value[t, h, q - 1]) / 2
                for f in range(q - 4, -1, -2):
                    z = ((kb - 4) * z + 2 * (value[t, h, f] + value[t, h, f + 1])) / kb
                pair[t, h] = z
            for f in range(end):
                z = value[t, p - 1, f]
                for h in range(p - 2, -1, -1):
                    z = ((ka - 2) * z + 2 * value[t, h, f]) / ka
                shared[t, f] = z
        if worst < 1e-6:
            break
    return value


@njit
def redraw(V, active, ka, kb):
    # A truncated geometric label is redrawn after each completion.
    # Both exclusive clocks are reset together; their winner is equiprobable.
    m, Na, Nb = V.shape
    U = np.zeros((m, Nb), np.int64)
    W = np.zeros((m, Na), np.int64)
    for t in range(m):
        for f in range(Nb if active[t] else 1):
            x = V[t, Na - 1, f]
            for b in range(2, Na + 1):
                x += (2 * (V[t, Na - b, f] - x) + ka - 1) // ka
            U[t, f] = x
        for i in range(Na):
            if not active[t]:
                W[t, i] = V[t, i, 0]
                continue
            x = (V[t, i, Nb - 1] + V[t, i, Nb - 2] + 1) // 2
            for b in range(4, Nb + 1, 2):
                x += (2 * (V[t, i, Nb - b] + V[t, i, Nb - b + 1] - 2 * x) + kb - 1) // kb
            W[t, i] = x
    return U, W


@njit
def residual(V, action, index, states, table, U, W, ka, kb):
    # Rates scaled by 8: discount 2, each arrival 7, each unit service 16.
    # The stopping boundary ignores all subsequent departures. Its extra
    # cost is (7/2) * (28+21+40). Every interior inequality is checked.
    m, Na, Nb = V.shape
    minimum = 2**62
    count = 0
    for t in range(m):
        a, x, y = states[t]
        cost = 28 * a + 21 * x + 40 * y
        dests = table[a + 1, x, y], table[a, x + 1, y], table[a, x, y + 1]
        active = x > 0 and y > 0
        for p in range(Na):
            for lab in range(Nb if active else 1):
                v = V[t, p, lab]
                r = 2 * (v - H * cost)
                for i in range(3):
                    dest = dests[i]
                    if dest < 0:
                        new = (2 * cost + 2 * (28, 21, 40)[i] + 623) * (H // 2)
                    elif active:
                        new = V[dest, p, lab]
                    else:
                        new = W[dest, p]
                    r += 7 * (v - new)
                if a and (not active or action[index[t], p, lab]):
                    after = U[table[a - 1, x, y], lab] if p == 0 else V[t, p - 1, lab]
                    r += 8 * (2 if p == Na - 1 else ka) * (v - after)
                elif active:
                    if lab == 0:
                        after = W[table[a, x - 1, y], p]
                    elif lab == 1:
                        after = W[table[a, x, y - 1], p]
                    else:
                        after = V[t, p, lab - 2]
                    r += 8 * (4 if lab >= Nb - 2 else kb) * (v - after)
                elif x > 0:
                    r += 16 * (v - W[table[a, x - 1, 0], p])
                elif y > 0:
                    r += 16 * (v - W[table[a, 0, y - 1], p])
                count += 1
                minimum = min(minimum, r)
    return int(minimum), int(count)


def certify(v, states, table, active, action, index, ka, kb):
    # Reuse the floating allocation one state at a time. All residuals fit
    # in signed int64 because 5 * 4001 * H * (23 + 8 * 512) < 2**62.
    require(v.min() >= 0 and v.max() < 4000, "Invalid trial values")
    V = v.view(np.int64)
    for t in range(len(states)):
        V[t] = np.ceil(v[t] * H).astype(np.int64)
    U, W = redraw(V, active, ka, kb)
    minimum, count = residual(V, action, index, states, table, U, W, ka, kb)
    require(count == int(np.where(active, V.shape[2], 1).sum()) * V.shape[1],
            "Incomplete state enumeration")
    # A uniform integer shift commutes with upward rounding in redraw().
    # Every residual gains at least twice the shift from the discount term.
    shift = max(0, (1 - minimum) // 2)
    require(minimum + 2 * shift >= 0, "Negative certificate residual")
    initial = V[table[1, 0, 0], :, 0]
    mean = Fraction(int(initial[-1]))
    for raw in initial[:-1][::-1]:
        mean = ((ka - 2) * mean + 2 * int(raw)) / ka
    require(mean <= int(U[table[1, 0, 0], 0]) < mean + len(initial),
            "Inconsistent initial expectation")
    # Tighten the initial estimate by following A's forced service through
    # successive labels until the first arrival or service completion.
    # At that stopping time use the independently verified super-solution.
    costs = []
    post = Fraction(int(U[table[0, 0, 0], 0]) + shift)
    for h in range(len(initial)):
        total = 2 * 28 * H
        for dest, weight in ((table[2, 0, 0], 28), (table[1, 1, 0], 21), (table[1, 0, 1], 40)):
            if dest < 0:
                total += 7 * (2 * (28 + weight) + 623) * (H // 2)
            else:
                total += 7 * (int(W[dest, h]) + shift)
        rate = 2 if h == len(initial) - 1 else ka
        post = (total + 8 * rate * post) / (23 + 8 * rate)
        costs.append(post)
    start = costs[-1]
    for c in costs[:-1][::-1]:
        start = ((ka - 2) * start + 2 * c) / ka
    require(start <= mean + shift, "Invalid initial transition")
    upper = start * Fraction(3, 80 * H)
    return str(Fraction(math.ceil(upper * 10**8), 10**8)), count


def check(instance, row):
    require(hashlib.sha256(instance.read_bytes()).hexdigest() == INSTANCE, "Expected small I001")
    require(row.keys() <= {"instance_id", "problem_id", "instance_sha256", "variables",
                           "objective_value", "reference_evaluation"},
            "Unknown fields for the joint policy")
    require(row.get("instance_id") == "small_01" and row.get("problem_id", "P0504") == "P0504",
            "Wrong joint policy case")
    require(row.get("objective_value") is None, "The policy evaluation is not an exact scalar")
    ref = row.get("reference_evaluation")
    require(ref is None or ref == {"value": None, "value_type": None, "value_scope": None},
            "Leave the joint policy evaluation empty for recomputation")
    v = row["variables"]
    require(set(v) == {"kind", "rule"} and v["kind"] == "anticipating_joint_fifo_v1",
            "Expected an inline joint policy")
    args = decode(v["rule"])
    # With a rate ka clock for A and a rate kb clock for the next shared
    # X/Y completion, the chance of a real completion at each mark is 2/ka
    # or 4/kb. Observe truncated mark counts in advance under (4a).
    # The decision only consults the two current FIFO heads or A, and the
    # nonempty components of each action always cover all busy resources.
    values = estimate(*args)
    upper, count = certify(values, *args)
    return dict(passed=True, feasible=True, check_completed=True, state="verified",
                objective_sense="min", objective_verified=True,
                objective_kind="policy_cost_upper_bound", objective_value=None,
                verified_objective_interval=[None, upper], optimality_passed=None,
                verification_scope="Original Eq. (13), anticipating FIFO, upper cost guarantee only",
                states_checked=count)

