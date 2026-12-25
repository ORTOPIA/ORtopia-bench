"""Rolling unit commitment with causal recourse. Requires NumPy and SciPy.
Run with instance.json and the destination solution JSON as positional arguments.
"""

import os

for k in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, sys, json
from pathlib import Path
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
from scipy.sparse import coo_matrix

source, target = sys.argv[1:]
info = json.loads(Path(source).read_bytes())
instance = Path(source).with_name(info["data_file"])
z = dict(np.load(instance, allow_pickle=False))
globals().update(z)
T, B = load.shape
M = len(bus)
sub = []
for mask in range(1, 1 << B):
    nodes = [i for i in range(B) if mask >> i & 1]
    if sum(parent[i] not in nodes for i in nodes) != 1:
        continue
    out = [i for i in range(1, B) if (i in nodes) != (int(parent[i]) in nodes)]
    units = [int(j) for j in range(M) if bus[j] in nodes]
    peaks = np.max(np.abs(impact[:, :, nodes].sum(axis=2)), axis=0)
    sub.append((nodes, out, units, peaks))


def block(
    first,
    last,
):
    lo = []
    hi = []
    ii = []
    jj = []
    kk = []
    lb = []
    ub = []
    cost = []
    varint = []

    def row(terms, l=-np.inf, h=np.inf):
        i = len(lo)
        lo.append(l)
        hi.append(h)
        for j, v in terms:
            if v:
                ii.append(i)
                jj.append(j)
                kk.append(v)

    def var(c, l=0, u=np.inf, binary=False):
        cost.append(c)
        lb.append(l)
        ub.append(u)
        varint.append(int(binary))
        return len(cost) - 1

    on = {}
    p = {}
    r = {}
    u = {}
    d = {}
    fm = {}
    ff = {}
    for t in range(first, last):
        for j in range(M):
            w = on[t, j] = var(fixed[j], int(not kind[j]), 1, True)
            x = p[t, j] = var(energy[j], 0, pmax[j])
            y = r[t, j] = var(0, 0, (pmax[j] - pmin[j]) / 2)
            row([(x, 1), (y, 1), (w, -pmax[j])], h=0)
            row([(x, 1), (y, -1), (w, -pmin[j])], l=0)
            if t == first and (first or seeded):
                row([(w, 1)], status[t, j], status[t, j])
                row([(x, 1)], power[t, j], power[t, j])
                row([(y, 1)], room[t, j], room[t, j])
                continue
            if (first or seeded) and t > first:
                for step in range(max(0, t - 5), first + 1):
                    old = initial[j] if not step else status[step - 1, j]
                    if status[step, j] > old and t < step + minup[j]:
                        row([(w, 1)], 1, 1)
                    if status[step, j] < old and t < step + mindown[j]:
                        row([(w, 1)], 0, 0)
            a1 = u[t, j] = var(startup[j], 0, 1)
            a2 = d[t, j] = var(0, 0, 1)
            prev = [(on[t - 1, j], -1)] if t else []
            hist = initial[j] if not t else 0.0
            row([(w, 1), (a1, -1), (a2, 1)] + prev, hist, hist)
            row(
                [(w, -1)]
                + [
                    (u[k, j], 1)
                    for k in range(max(t + 1 - int(minup[j]), first), t + 1)
                    if (k, j) in u
                ],
                h=0,
            )
            row(
                [(w, 1)]
                + [
                    (d[k, j], 1)
                    for k in range(max(t + 1 - int(mindown[j]), first), t + 1)
                    if (k, j) in d
                ],
                h=1,
            )
            initp = p0[j] if not t else 0.0
            upterms = [(p[t - 1, j], -1), (on[t - 1, j], -rampup[j])] if t else []
            downterms = [(p[t - 1, j], 1)] if t else []
            span = [(r[t, j], 1)] + ([(r[t - 1, j], 1)] if t else [])
            row([(x, 1), (a1, -startup_ramp[j])] + span + upterms, h=initp + hist * rampup[j])
            row(
                [(x, -1), (a2, -shutdown_ramp[j]), (w, -rampdown[j])] + span + downterms,
                h=-initp,
            )
            row([(x, 1), (y, 1), (w, -pmax[j]), (a1, pmax[j] - startup_ramp[j])], h=0)
            if t:
                row(
                    [
                        (p[t - 1, j], 1),
                        (r[t - 1, j], 1),
                        (on[t - 1, j], -pmax[j]),
                        (a2, pmax[j] - shutdown_ramp[j]),
                    ],
                    h=0,
                )
        for i in range(1, B):
            f = ff[t, i] = var(0, -line[i - 1], line[i - 1])
            h = fm[t, i] = var(0, 0, line[i - 1])
            for sg in [1, -1]:
                row([(f, sg), (h, 1)], h=line[i - 1])
        for i in range(B):
            terms = (
                [(p[t, j], 1) for j in range(M) if bus[j] == i]
                + [(ff[t, k], 1) for k in range(1, B) if parent[k] == i]
                + ([(ff[t, i], -1)] if i else [])
            )
            row(terms, load[t, i], load[t, i])
        for nodes, edges, units, req in sub:
            row(
                [(r[t, j], 1) for j in units] + [(fm[t, i], 1) for i in edges],
                l=req[t] + 1.0e-8,
            )
            need = load[t, nodes].sum() + req[t] - sum(line[i - 1] for i in edges)
            if len(nodes) == 1:
                for mask in range(0, 7):
                    if (
                        sum(pmax[j] for k, j in enumerate(units) if mask >> k & 1)
                        < need - 1e-7
                    ):
                        row(
                            [(on[t, j], 1) for k, j in enumerate(units) if not mask >> k & 1],
                            l=1,
                        )
            required = 0
            amount = 0.0
            for q in sorted(pmax[units], reverse=True):
                if amount < need - 1e-7:
                    required += 1
                    amount += q
                else:
                    break
            if required > len(nodes):
                row([(on[t, j], 1) for j in units], l=required)
    mat = coo_matrix((kk, (ii, jj)), shape=(len(lo), len(cost))).tocsr()
    # Stop at the earlier incumbent in the middle-day overlap.
    # Later local improvements can force costlier commitments in the next window.
    sol = milp(
        cost,
        integrality=varint,
        constraints=LinearConstraint(mat, lo, hi),
        bounds=Bounds(lb, ub),
        options={
            "threads": 1,
            "mip_rel_gap": 0.002 if first == 48 else 0.00045,
            "presolve": True,
        },
    )

    if sol.x is None:
        raise RuntimeError(sol.message)
    for key, v in p.items():
        power[key] = sol.x[v]
        room[key] = sol.x[r[key]]
        status[key] = round(sol.x[on[key]])


import warnings

warnings.filterwarnings("ignore", category=RuntimeWarning)
power = np.zeros((T, M))
room = power.copy()
status = np.zeros((T, M), int)
seeded = False
# Carry the first state of each overlapping window forward.
stride = 6
for i in range(0, T, stride):
    j = min(T, i + stride + 3)
    block(i, j)
    seeded = True
    if j == T:
        break
on = status
import io, base64

data = z
units = range(M)
buses = range(B)
edges = range(1, B)
local = [np.flatnonzero(bus == node).tolist() for node in buses]
children = [np.flatnonzero(parent == node).tolist() for node in buses]
tree = np.eye(B)
for node in reversed(edges):
    tree[parent[node]] += tree[node]


def changes():
    change = np.diff(on, axis=0, prepend=data["initial"][None, :])
    return change.clip(min=0), (-change).clip(min=0)


def construct():
    answer = np.zeros((T, T * B, M))
    for step in range(T):
        active = slice(max(0, step - 2) * B, (step + 1) * B)
        demand = impact[active, step]
        net = power[step].reshape(B, 3).sum(1) - load[step]
        slack = np.r_[0, line] - np.abs(tree @ net)
        slack[0] = 0
        capacities = np.maximum(0, room[step]).reshape(B, 3).sum(1)
        low = -capacities - demand
        high = capacities - demand
        for node in reversed(edges):
            low[:, node] = np.maximum(low[:, node], -slack[node])
            high[:, node] = np.minimum(high[:, node], slack[node])
            low[:, parent[node]] += low[:, node]
            high[:, parent[node]] += high[:, node]
        actual = np.zeros_like(demand)
        for node in buses:
            needed = actual[:, node] + demand[:, node]
            for child in children[node]:
                actual[:, child] = np.clip(0, low[:, child], high[:, child])
                needed -= actual[:, child]
            for unit in sorted(local[node], key=lambda entry: energy[entry]):
                amount = np.clip(needed, -room[step, unit], room[step, unit])
                needed -= amount
                answer[step, active, unit] = amount
            for child in children[node]:
                amount = np.clip(
                    needed, low[:, child] - actual[:, child], high[:, child] - actual[:, child]
                )
                actual[:, child] += amount
                needed -= amount
            assert abs(needed).max() < 2e-6, (step, node, needed)
    return answer


def bounds():
    up, down = changes()
    previous = np.vstack((data["initial"], on[:-1]))
    delta = np.diff(power, axis=0, prepend=data["p0"][None, :])
    ramps = np.minimum(
        data["rampup"] * previous + data["startup_ramp"] * up - delta,
        data["rampdown"] * on + data["shutdown_ramp"] * down + delta,
    )
    caps = np.minimum(power - on * data["pmin"], on * data["pmax"] - power)
    flows = (power.reshape(T, B, 3).sum(2) - load) @ tree[1:].T
    return caps, ramps, line - abs(flows)


def polish(answer):
    from scipy import sparse as sp
    import warnings

    warnings.filterwarnings("ignore")
    caps, ramps, lines = bounds()
    costs = abs(answer.sum(0) @ energy)
    best = 0
    for ij, direction in enumerate(np.argsort(-costs)):
        if costs[direction] <= best + 1e-6:
            break
        first = int(direction) // B
        last = min(T, first + 15)
        n = last - first
        ub = np.maximum(0, caps[first:last].copy())
        if last < T:
            ub[-1] = np.minimum(ub[-1], np.maximum(0, ramps[last]))
        d0 = impact[direction, first:last, :]
        limit = np.maximum(0, lines[first:last].ravel())
        shift = (d0 @ tree[1:].T).ravel()
        flow = sp.kron(sp.eye(n), sp.csr_matrix(tree[1:, bus]))
        dr = sp.kron(sp.eye(n) - sp.eye(n, k=-1), sp.eye(M))
        ramp = np.maximum(0, ramps[first:last].ravel())
        A = sp.vstack([flow, -flow, dr, -dr])
        rhs = np.r_[limit + shift, limit - shift, ramp, ramp]
        eq = sp.kron(sp.eye(n), np.ones((1, M)))
        obj = np.tile(energy, n) * np.sign(answer[:, direction].sum(0) @ energy)
        sol = linprog(
            obj,
            A,
            rhs,
            eq,
            d0.sum(1),
            bounds=np.c_[-ub.ravel(), ub.ravel()],
            method="highs",
            options={"threads": 1},
        )
        if sol.success:
            f = 1.0 if sol.fun > 0 else costs[direction] / (costs[direction] - sol.fun)
            answer[first:last, direction] *= 1.0 - f
            answer[first:last, direction] += f * sol.x.reshape(n, M)

        best = max(best, abs(answer[:, direction].sum(0) @ energy))


def export(improve=False, answer=None):

    if answer is None:
        answer = construct()
    if improve:
        polish(answer)
    up, down = changes()
    caps, ramps, lines = bounds()
    for step, unit in zip(*np.nonzero(up)):
        assert on[step : step + data["minup"][unit], unit].all()
    for step, unit in zip(*np.nonzero(down)):
        assert not on[step : step + data["mindown"][unit], unit].any()
    change = np.diff(answer, axis=0, prepend=np.zeros_like(answer[:1]))
    injection = answer.reshape(T, T * B, B, 3).sum(3) - impact.transpose(1, 0, 2)
    error = max(
        (abs(answer) - caps[:, None]).max(),
        (abs(change) - ramps[:, None]).max(),
        (abs(injection @ tree[1:].T) - lines[:, None]).max(),
        abs(injection.sum(2)).max(),
        abs(power.sum(1) - load.sum(1)).max(),
    )
    if error > 1e-7:
        raise ArithmeticError(f"Dispatch residual {error}")
    premium = abs(answer.sum(0) @ energy).max()
    value = float((on @ data["fixed"] + up @ data["startup"] + power @ energy).sum() + premium)

    stacked = np.vstack([answer[step, : (step + 1) * B] for step in range(T)])
    buffer = io.BytesIO()
    np.savez_compressed(
        buffer,
        on=on.astype(bool),
        up=up.astype(bool),
        down=down.astype(bool),
        nominal=power,
        response=stacked,
    )
    Path(target).write_text(
        json.dumps(
            dict(objective=value, npz_base64=base64.b64encode(buffer.getvalue()).decode())
        )
    )


export(True)
