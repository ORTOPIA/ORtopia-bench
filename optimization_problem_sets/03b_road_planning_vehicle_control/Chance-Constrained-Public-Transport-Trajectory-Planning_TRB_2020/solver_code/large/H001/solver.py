import os
import sys
import time

START = time.monotonic()
SECONDS_LEFT = int(os.environ["ORTOPIA_SECONDS_LEFT"])
EXPORT_RESERVE = min(30, max(3, SECONDS_LEFT // 30))
COMPUTE_DEADLINE = START + max(0, SECONDS_LEFT - EXPORT_RESERVE)

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

import base64
import io
import json
import math
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np


def solve(instance, data):
    n = int(instance["periods"])
    scenarios = int(instance["scenarios"])
    common = int(instance["common_periods"])
    cap = int(instance["legal_speed"])
    critical = int(instance["critical_speed"])
    destination = instance["destination"]
    epsilon = instance["terminal_epsilon"]

    # State y is half the position at the start of a control period.
    final_lo = max(0, math.floor((destination - epsilon) / 2) + 1)
    Y = min((n - 1) * cap, math.ceil((destination + epsilon) / 2) - 1)
    if final_lo > Y:
        raise ValueError("The terminal interval has no reachable lattice point")
    prefix_max = min(Y, common * cap)
    width = Y + cap + 1

    Q = data["Q"].astype(np.int64)
    R = data["R"].astype(np.int64)
    ref = data["reference"].astype(np.int64)
    speed = np.arange(cap + 1, dtype=np.int64)
    pos_cost = Q[:, None] * (2 * np.arange(Y + 1) - ref[:, None]) ** 2
    u_cost = R[:, None] * speed[None, :] ** 2
    upper_cost = int(np.sum(pos_cost.max(axis=1) + u_cost.max(axis=1)))
    if upper_cost < (1 << 29):
        dtype = np.int32
        inf = 1 << 30
        pos_cost = pos_cost.astype(dtype)
        u_cost = u_cost.astype(dtype)
    else:
        dtype = np.int64
        inf = 1 << 60

    lights = data["light"].astype(np.int64).reshape(1, 1, -1)
    period_data = data["period"].astype(np.int64)
    phase_data = data["phase"].astype(np.int64)
    red_data = data["red"].astype(np.int64)
    count_data = data["count"].astype(np.int64)
    ts = 2 * (np.arange(n, dtype=np.int64) + 1)

    def restrictions(first, last, k0):
        """Return packed jam/discharge counts at each lattice point."""
        m = last - first
        nt = n - k0
        period = period_data[first:last]
        red = red_data[None, first:last]
        s = (phase_data[None, first:last] + ts[k0:, None, None]) % period
        cut = 5 * (s - red)
        A = 20 * count_data[first:last]
        B = 3 * period[..., None] - 2 * count_data[first:last]

        # Interval differences: the low nibble counts jam intervals,
        # the high nibble counts discharge intervals. Neither exceeds 12.
        diff = np.zeros((nt, m, Y + 2), dtype=np.uint8)
        flat = diff.ravel()
        offsets = (Y + 2) * np.arange(nt * m).reshape(nt, m, 1)

        def add_interval(lo_D, hi_D, weight):
            lo = np.maximum(0, (lights - hi_D + 1) // 2)
            hi = np.minimum(Y, (lights - lo_D) // 2)
            valid = lo <= hi
            if valid.any():
                np.add.at(flat, (offsets + lo)[valid], np.uint8(weight))
                np.add.at(flat, (offsets + hi + 1)[valid], np.uint8(256 - weight))

        def add_chance_region(base_lo, base_hi, coef, rhs, weight):
            # Each atom imposes coef*D < rhs on the common base interval.
            if np.all(coef > 0):
                atom_hi = (rhs - 1) // coef
                # At least three atoms: the third largest of four upper bounds.
                hi = np.minimum(base_hi, np.partition(atom_hi, 1, axis=-1)[..., 1])
                add_interval(base_lo, hi, weight)
                return

            denom = np.where(coef == 0, 1, coef)
            atom_lo = np.maximum(
                base_lo[..., None], np.where(coef < 0, rhs // denom + 1, 1)
            )
            atom_hi = np.minimum(
                base_hi[..., None],
                np.where(coef > 0, (rhs - 1) // denom,
                         np.where((coef == 0) & (rhs <= 0), 0, lights[..., None]))
            )
            # Union of intersections of the four possible triples.
            for a, b, c in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
                lo = np.maximum(np.maximum(atom_lo[..., a], atom_lo[..., b]),
                                atom_lo[..., c])
                hi = np.minimum(np.minimum(atom_hi[..., a], atom_hi[..., b]),
                                atom_hi[..., c])
                add_interval(lo, hi, weight)

        add_chance_region(np.maximum(1, cut + 1), lights, B,
                          A * s[..., None], 1)
        F = 5 * B - A
        rhs = 5 * red[..., None] * (A + 10 * B) - 10 * s[..., None] * F
        add_chance_region(np.ones_like(cut), np.minimum(lights, cut - 1),
                          F, rhs, 16)
        np.cumsum(diff, axis=-1, dtype=np.uint8, out=diff)
        return diff

    def suffix(first, last, y_start=None):
        m = last - first
        keep = y_start is not None
        k0 = common if keep else 0
        flags = restrictions(first, last, k0)

        if keep:
            hist = np.empty((n - common + 1, m, width), dtype=dtype)
            nxt = hist[-1]
        else:
            nxt = np.empty((m, width), dtype=dtype)
            spare = np.empty_like(nxt)
        nxt.fill(inf)
        nxt[:, final_lo:Y + 1] = 0
        temp = np.empty((m, Y + 1), dtype=dtype)

        for k in range(n - 1, common - 1, -1):
            if keep:
                dest = hist[k - common]
                lo = max(y_start, final_lo - (n - 1 - k) * cap)
                hi = min(Y, y_start + (k - common) * cap)
            else:
                dest = spare
                lo = max(0, final_lo - (n - 1 - k) * cap)
                hi = min(Y, k * cap)

            dest.fill(inf)
            if lo <= hi:
                stop = hi + 1
                out = dest[:, lo:stop]
                work = temp[:, :stop - lo]
                np.copyto(out, nxt[:, lo:stop])
                max_u = min(cap, Y - lo) if k != n - 1 else 0
                for u in range(1, max_u + 1):
                    np.add(nxt[:, lo + u:stop + u], u_cost[k, u], out=work)
                    np.minimum(out, work, out=out)

                state_flags = flags[k - k0, :, lo:stop]
                if np.any(state_flags):
                    jam = (state_flags & 15) != 0
                    discharge = state_flags >= 16
                    np.copyto(out, nxt[:, lo:stop], where=jam)
                    if 0 <= critical <= max_u:
                        np.add(nxt[:, lo + critical:stop + critical],
                               u_cost[k, critical], out=work)
                        np.copyto(out, work, where=discharge)
                        if critical != 0:
                            np.copyto(out, inf, where=jam & discharge)
                    else:
                        np.copyto(out, inf, where=discharge)
                np.add(out, pos_cost[k, lo:stop], out=out)

            if keep:
                nxt = dest
            else:
                nxt, spare = dest, nxt

        if not keep:
            values = nxt[:, :prefix_max + 1]
            feasible = values < inf
            return (
                np.all(feasible, axis=0),
                np.sum(values, axis=0, where=feasible, dtype=np.int64),
                np.bitwise_or.reduce(flags[:common, :, :prefix_max + 1], axis=1),
            )

        output = np.zeros((m, n - common), dtype=control_dtype)
        rows = np.arange(m)
        y = np.full(m, y_start, dtype=np.int64)
        if np.any(hist[0, rows, y] >= inf):
            raise RuntimeError("Selected prefix has infeasible suffix")
        for k in range(common, n - 1):
            mask = flags[k - common, rows, y]
            cand = hist[k - common + 1, rows[:, None],
                        y[:, None] + speed] + u_cost[k]
            u = np.argmin(cand, axis=1)
            u[(mask & 15) != 0] = 0
            u[mask >= 16] = critical
            output[:, k - common] = u
            y += u
        if np.any(y < final_lo) or np.any(y > Y):
            raise RuntimeError("Suffix traceback missed the terminal interval")
        return first, last, output

    control_dtype = np.uint8 if cap <= 255 else np.int32
    batch_size = 64 if COMPUTE_DEADLINE - time.monotonic() >= 120 else 96
    blocks = [(i, min(i + batch_size, scenarios))
              for i in range(0, scenarios, batch_size)]
    feasible = np.ones(prefix_max + 1, dtype=np.bool_)
    suffix_sum = np.zeros(prefix_max + 1, dtype=np.int64)
    prefix_flags = np.zeros((common, prefix_max + 1), dtype=np.uint8)

    def evaluate(block):
        return suffix(*block)

    with ThreadPoolExecutor(max_workers=min(2, len(blocks))) as pool:
        for ok, costs, bits in pool.map(evaluate, blocks):
            feasible &= ok
            suffix_sum += costs
            prefix_flags |= bits

        # Common prefix DP in total (rather than mean) cost units, so that
        # every comparison through the choice of the branching state is exact.
        dist = {0: 0}
        parents = []
        all_moves = range(cap + 1)
        for k in range(common):
            nxt_dist = {}
            prev = {}
            for y, v in dist.items():
                mask = int(prefix_flags[k, y])
                jam = bool(mask & 15)
                discharge = mask >= 16
                if discharge:
                    if (jam and critical != 0) or not 0 <= critical <= cap:
                        continue
                    moves = (critical,)
                else:
                    moves = (0,) if jam else all_moves
                base = v + scenarios * int(pos_cost[k, y])
                for u in moves:
                    z = y + u
                    if z > prefix_max:
                        continue
                    value = base + scenarios * int(u_cost[k, u])
                    if z not in nxt_dist or value < nxt_dist[z]:
                        nxt_dist[z] = value
                        prev[z] = u
            dist = nxt_dist
            parents.append(prev)

        start_y = min((y for y in dist if feasible[y]),
                      key=lambda y: dist[y] + int(suffix_sum[y]))
        prefix = np.empty(common, dtype=control_dtype)
        y = start_y
        for k in range(common - 1, -1, -1):
            u = parents[k][y]
            prefix[k] = u
            y -= u

        control = np.empty((scenarios, n), dtype=control_dtype)
        control[:, :common] = prefix

        def reconstruct(block):
            return suffix(*block, y_start=start_y)

        for first, last, paths in pool.map(reconstruct, blocks):
            control[first:last, common:] = paths

    # Recompute the specified score from the exported controls.
    doubled_total = 0
    constant = int(np.sum(Q * ref * ref, dtype=np.int64))
    for first, last in blocks:
        u = control[first:last].astype(np.int64)
        x = 2 * (np.cumsum(u, axis=1, dtype=np.int64) - u)
        doubled_total += int(np.sum(Q * (x - ref) ** 2 + R * u ** 2,
                                    dtype=np.int64))
        doubled_total -= (last - first) * constant
    return control, doubled_total / (2 * scenarios)


def main():
    instance_path = Path(sys.argv[1])
    with instance_path.open("r", encoding="utf-8") as f:
        instance = json.load(f)
    with np.load(instance_path.with_name("data.npz"), allow_pickle=False) as archive:
        data = {key: archive[key] for key in archive.files}
    control, objective = solve(instance, data)
    buffer = io.BytesIO()
    np.savez_compressed(buffer, control=control)
    payload = base64.b64encode(buffer.getbuffer()).decode("ascii")
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump({"npz_base64": payload, "objective": objective},
                  f, separators=(",", ":"), allow_nan=False)


if __name__ == "__main__":
    main()
