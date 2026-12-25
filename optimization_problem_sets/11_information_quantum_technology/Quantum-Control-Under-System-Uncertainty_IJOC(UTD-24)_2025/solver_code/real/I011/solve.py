"""One rectangular interruption with a variable leading pulse.
Run with instance.json and a destination solution JSON. Requires NumPy.
"""

import json, math, sys
from decimal import Decimal as Q, getcontext
from pathlib import Path
import numpy as np

source, target = map(Path, sys.argv[1:])
c = json.loads(source.read_bytes())
n = c["steps"]
theta = c["theta"]
dt = c["dt_us"]
assert c["eta"] == c["alpha"] == 0.5 and c["weights"] == {"blue": 0.5, "red": 0.5}
names = ("blue", "red")

profiles = [
    [
        (math.pi * dt * (d + c["laser_offset_MHz"]), -math.pi * dt * f / 1000.0)
        for d, f in c["scenarios"][name]
    ]
    for name in ("blue", "red")
]


def evolve(a, profile):
    w, i, j, h = 1.0, 0.0, 0.0, 0.0
    history = [(w, i, j, h)]
    for u, (z, b) in zip(a, profile):
        x = u * b
        w, i, j, h = w - x * i - z * h, i + x * w - z * j, j + z * i - x * h, h + z * w + x * j
        history.append((w, i, j, h))

    return i, [[[w, -h], [-j, -i], [j, -i], [w, h]] for w, i, j, h in history]


def matrices(profile):
    def matrix(x, z):
        return [[1.0, -x, 0.0, -z], [x, 1.0, -z, 0.0], [0.0, z, 1.0, -x], [z, 0.0, x, 1.0]]

    return [np.array([matrix(q * b, z) for z, b in profile]) for q in [0.0, 1.0]]


# Prefix products give all start states under the uninterrupted pulse.
# The terminal x projection propagates backward across each candidate interruption.
def compute(profile):
    off, on = matrices(profile)
    prefix = np.empty((n, 4))
    state = np.array([1.0, 0.0, 0.0, 0.0])
    for t in range(n):
        prefix[t] = state
        state = on[t] @ state
    suffix = np.array([0.0, 1.0, 0.0, 0.0])
    zero = np.zeros((n, n + 1))
    full = np.zeros_like(zero)
    adj = np.zeros((n + 1, 4))
    for left in reversed(range(n)):
        adj[left + 1] = suffix
        zero[left, left + 1 :] = adj[left + 1 :] @ (off[left] @ prefix[left])
        full[left, left + 1 :] = adj[left + 1 :] @ (on[left] @ prefix[left])
        adj[left + 1 :] = adj[left + 1 :] @ off[left]
        suffix = suffix @ on[left]
    return zero, full - zero


z0, d0 = compute(profiles[0])
z1, d1 = compute(profiles[1])
dur = np.arange(n + 1)[None, :] - np.arange(n)[:, None] - 1
# Enforce equal losses by matching signed terminal overlaps.
best = np.inf
for sign in (1, -1):
    with np.errstate(divide="ignore", invalid="ignore"):
        u = (sign * z1 - z0) / (d0 - sign * d1)
        eligible = (dur >= 0) & (u >= 0) & (u <= 1)
        score = np.where(
            eligible, 1 - np.abs(z0 + u * d0) + theta * (dur + (1 - u) ** 2), np.inf
        )
    idx = np.unravel_index(np.argmin(score), score.shape)
    if score[idx] < best:
        best = score[idx]
        first, last = idx
        orientation = sign
if not np.isfinite(best):
    raise ValueError("No equal-loss crossing")
wave = np.ones(n)
wave[first:last] = 0.0
getcontext().prec = 50
data = json.loads(source.read_bytes(), parse_float=Q)


def loss(v, name):
    w, i, j, h = map(Q, (1, 0, 0, 0))
    for t, (d, rabi) in enumerate(data["scenarios"][name]):
        delta = Q("3.14159265358979323846264338327950288419717") * data["dt_us"]
        z = delta * (d + data["laser_offset_MHz"])
        x = -delta * rabi * (v if t == first else int(wave[t])) / 1000
        w, i, j, h = w - x * i - z * h, i + x * w - z * j, j + z * i - x * h, h + z * w + x * j
    return i


def dd(v):
    return loss(v, "blue") - orientation * loss(v, "red")


v = dd(0) / (dd(0) - dd(1))
wave[first] = float(v)
ab = [evolve(wave, p) for p in profiles]

L = {key: 1 - abs(q[0]) for key, q in zip(names, ab)}
states = {key: q[1] for key, q in zip(names, ab)}
z = min(L.values())
loss = max(L.values())
r = {k: v - z for k, v in L.items()}
pen = float(np.sum((1 - wave) ** 2))
obj = sum(L.values()) / 4 + max(L.values()) / 2 + theta * pen
a = dict(
    control=wave.tolist(), loss=L, states=states, F_C=loss, F_L=pen, zeta=z, r=r, objective=obj
)
target.write_text(
    json.dumps(
        dict(problem_id=c["problem_id"], instance_id=c["instance_id"], decisions=a),
        allow_nan=False,
        separators=(",", ":"),
    ),
    encoding="utf8",
)
