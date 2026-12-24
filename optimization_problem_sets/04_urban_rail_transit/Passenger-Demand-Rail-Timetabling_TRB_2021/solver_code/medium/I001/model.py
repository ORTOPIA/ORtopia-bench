import heapq
import math
import random
from collections import defaultdict
from fractions import Fraction

import numpy as np


INSTANCE_SHA256 = "1be7f3538eb8ebb30a02181d246ddc937517a67fab86a61f6a87bd0878a10b96"


def exact_ceil_mul(alpha_val, u_int):
    frac = Fraction(str(alpha_val)) * u_int
    val = -(-frac.numerator // frac.denominator)
    return min(u_int, val)


def exact_floor_mul(rho_val, a_int):
    frac = Fraction(str(rho_val)) * a_int
    return frac.numerator // frac.denominator


def precompute_rounding_tables(data):
    lines = data["lines"]
    scenarios = data["scenarios"]
    transfers = data.get("transfers", [])

    ceil_cache = {}
    ceil_tables = []
    for sc in scenarios:
        sc_tables = []
        for l_idx, line in enumerate(lines):
            cap = int(line["capacity"])
            n_st = len(line["offset"])
            line_tables = []
            for i in range(n_st):
                alpha = sc["alighting"][l_idx][i]
                key = (cap, str(alpha))
                if key not in ceil_cache:
                    ceil_cache[key] = [exact_ceil_mul(alpha, u) for u in range(cap + 1)]
                line_tables.append(ceil_cache[key])
            sc_tables.append(line_tables)
        ceil_tables.append(sc_tables)

    floor_cache = {}
    transfer_tables = []
    for r in transfers:
        fl = int(r["from_line"])
        cap = int(lines[fl]["capacity"])
        rho = r["ratio"]
        key = (cap, str(rho))
        if key not in floor_cache:
            floor_cache[key] = [exact_floor_mul(rho, a) for a in range(cap + 1)]
        transfer_tables.append(floor_cache[key])

    return ceil_tables, transfer_tables


def is_transfer_active(data, ceil_tables, transfer_tables):
    transfers = data.get("transfers", [])
    n_sc = len(data["scenarios"])
    lines = data["lines"]
    active_per_sc = []
    any_active = False
    for s_idx in range(n_sc):
        sc_active = []
        for r_idx, r in enumerate(transfers):
            fl = int(r["from_line"])
            fi = int(r["from_station"])
            cap = int(lines[fl]["capacity"])
            a_max = ceil_tables[s_idx][fl][fi][cap]
            v_max = transfer_tables[r_idx][a_max]
            if v_max > 0:
                sc_active.append(r_idx)
                any_active = True
        active_per_sc.append(sc_active)
    return any_active, active_per_sc


def enumerate_line_timetables(line, T, max_enum=64):
    k_min = int(line["min_services"])
    k_max = int(line["max_services"])
    h_min = int(line["min_headway"])
    h_max = int(line["max_headway"])

    dp = [defaultdict(int) for _ in range(k_max + 1)]
    for t in range(h_min, min(h_max, T) + 1):
        dp[1][t] = 1
    total_feasible = 0
    if k_min <= 1 <= k_max:
        total_feasible += sum(dp[1].values())
    for k in range(2, k_max + 1):
        prev = dp[k - 1]
        cur = dp[k]
        for t_prev, cnt in prev.items():
            lo = t_prev + h_min
            hi = min(t_prev + h_max, T)
            for t_cur in range(lo, hi + 1):
                cur[t_cur] = min(max_enum + 1, cur[t_cur] + cnt)
        if k >= k_min:
            total_feasible = min(max_enum + 1, total_feasible + sum(cur.values()))

    if total_feasible <= max_enum:
        results = []

        def dfs(seq):
            k = len(seq)
            if k >= k_min:
                results.append(list(seq))
            if k == k_max:
                return
            t_prev = seq[-1] if seq else 0
            lo = t_prev + h_min
            hi = min(t_prev + h_max, T)
            rem_min = max(0, k_min - (k + 1))
            max_last = T - rem_min * h_min
            hi = min(hi, max_last)
            for t_next in range(lo, hi + 1):
                seq.append(t_next)
                dfs(seq)
                seq.pop()

        if k_min == 0:
            results.append([])
        dfs([])
        results.sort(key=lambda s: (-len(s), s))
        return results, True

    seen = set()
    results = []
    for k in range(k_max, k_min - 1, -1):
        if k == 0:
            results.append([])
            continue
        if k * h_min > T:
            continue
        candidates = []
        candidates.append([h_min * (j + 1) for j in range(k)])
        target_end = min(T, k * h_max)
        seq_even = []
        prev = 0
        for j in range(k):
            rem = k - 1 - j
            lo = max(prev + h_min, target_end - rem * h_max)
            hi = min(prev + h_max, target_end - rem * h_min)
            ideal = round(target_end * (j + 1) / k)
            t_val = max(lo, min(hi, ideal))
            seq_even.append(t_val)
            prev = t_val
        candidates.append(seq_even)
        seq_late = []
        prev = 0
        for j in range(k):
            rem = k - 1 - j
            lo = max(prev + h_min, target_end - rem * h_max)
            hi = min(prev + h_max, target_end - rem * h_min)
            seq_late.append(hi)
            prev = hi
        candidates.append(seq_late)

        for cand in candidates:
            if len(cand) == k and cand[-1] <= T:
                ok = h_min <= cand[0] <= h_max
                for j in range(1, k):
                    diff = cand[j] - cand[j - 1]
                    if diff < h_min or diff > h_max:
                        ok = False
                        break
                if ok:
                    tup = tuple(cand)
                    if tup not in seen:
                        seen.add(tup)
                        results.append(cand)
    return results, False


def verify_timetable(data, departure_indices):
    lines = data["lines"]
    T = int(data["intervals"])
    if len(departure_indices) != len(lines):
        raise ValueError("departure_indices length mismatch")
    for l_idx, line in enumerate(lines):
        deps = departure_indices[l_idx]
        k = len(deps)
        if k < int(line["min_services"]) or k > int(line["max_services"]):
            raise ValueError(f"Line {l_idx} service count {k} out of bounds")
        h_min = int(line["min_headway"])
        h_max = int(line["max_headway"])
        for idx, t in enumerate(deps):
            if not isinstance(t, int) or t < 1 or t > T:
                raise ValueError(f"Line {l_idx} invalid departure time {t}")
            if idx == 0:
                if t < h_min or t > h_max:
                    raise ValueError(f"Line {l_idx} first departure {t} violates headway")
            else:
                diff = t - deps[idx - 1]
                if diff < h_min or diff > h_max:
                    raise ValueError(f"Line {l_idx} headway {diff} out of bounds")


def simulate_scenario_events(
    data,
    departure_indices,
    s_idx,
    ceil_tables_s,
    transfer_tables,
    boarding=None,
    greedy=False,
    check_conservation=False,
):
    """Exact chronological event-by-event simulator matching every business rule."""
    lines = data["lines"]
    n_lines = len(lines)
    T = int(data["intervals"])
    tau = float(data["tau"])
    eps = float(data["epsilon"])
    sc = data["scenarios"][s_idx]
    transfers = data.get("transfers", [])

    out_xfers = defaultdict(list)
    for r_idx, r in enumerate(transfers):
        out_xfers[(int(r["from_line"]), int(r["from_station"]))].append(
            (r_idx, int(r["to_line"]), int(r["to_station"]), int(r["walk"]))
        )

    if greedy:
        b_out = [
            [[0] * len(lines[l]["offset"]) for _ in range(len(departure_indices[l]))]
            for l in range(n_lines)
        ]
    else:
        b_out = boarding

    alighting_ev = defaultdict(list)
    boarding_ev = defaultdict(list)
    ext_ev = defaultdict(list)
    sample_ev = defaultdict(list)
    xfer_ev = defaultdict(list)

    all_times = set()
    total_ext = 0

    for l in range(n_lines):
        offsets = lines[l]["offset"]
        dwells = lines[l]["dwell"]
        n_st = len(offsets)
        deps = departure_indices[l]
        arr_l = sc["arrivals"][l]
        for i in range(n_st):
            e_li = int(offsets[i])
            d_li = int(dwells[i])
            arr_li = arr_l[i]
            for t in range(1, T + 1):
                t_abs = t + e_li
                p_val = int(arr_li[t - 1])
                if p_val > 0:
                    ext_ev[t_abs].append((l, i, p_val))
                    total_ext += p_val
                sample_ev[t_abs].append((l, i, t))
                all_times.add(t_abs)
            for k, t_dep in enumerate(deps):
                t_board = t_dep + e_li
                t_alight = t_board - d_li
                alighting_ev[t_alight].append((l, k, i))
                boarding_ev[t_board].append((l, k, i))
                all_times.add(t_alight)
                all_times.add(t_board)

    for t_abs in alighting_ev:
        alighting_ev[t_abs].sort(key=lambda x: (x[0], x[2], x[1]))
    for t_abs in boarding_ev:
        boarding_ev[t_abs].sort(key=lambda x: (x[0], x[2], x[1]))

    queues = [[0] * len(lines[l]["offset"]) for l in range(n_lines)]
    train_occs = [[0] * len(departure_indices[l]) for l in range(n_lines)]
    caps = [int(lines[l]["capacity"]) for l in range(n_lines)]
    n_sts = [len(lines[l]["offset"]) for l in range(n_lines)]

    time_heap = sorted(all_times)
    heapq.heapify(time_heap)
    known_times = set(all_times)

    sum_w_strict_before_T = 0
    w_end = 0
    cum_ext = 0
    departed = 0
    in_transit = 0

    while time_heap:
        t_abs = heapq.heappop(time_heap)

        if t_abs in alighting_ev:
            for l, k, i in alighting_ev[t_abs]:
                if i == 0:
                    a_val = 0
                else:
                    u_prev = train_occs[l][k]
                    a_val = ceil_tables_s[l][i][u_prev]
                    train_occs[l][k] = u_prev - a_val
                if a_val > 0:
                    xfer_sum = 0
                    for r_idx, to_l, to_j, walk in out_xfers.get((l, i), ()):
                        v_val = transfer_tables[r_idx][a_val]
                        if v_val > 0:
                            xfer_sum += v_val
                            t_arr = t_abs + walk
                            xfer_ev[t_arr].append((to_l, to_j, v_val))
                            if t_arr not in known_times:
                                known_times.add(t_arr)
                                heapq.heappush(time_heap, t_arr)
                    departed += a_val - xfer_sum
                    in_transit += xfer_sum

        if t_abs in ext_ev:
            for l, i, p_val in ext_ev[t_abs]:
                queues[l][i] += p_val
                cum_ext += p_val

        if t_abs in xfer_ev:
            for to_l, to_j, v_val in xfer_ev[t_abs]:
                queues[to_l][to_j] += v_val
                in_transit -= v_val

        if t_abs in boarding_ev:
            for l, k, i in boarding_ev[t_abs]:
                rem_cap = caps[l] - train_occs[l][k]
                if greedy:
                    if i == n_sts[l] - 1:
                        b_val = 0
                    else:
                        b_val = min(queues[l][i], rem_cap)
                    b_out[l][k][i] = b_val
                else:
                    b_val = int(b_out[l][k][i])
                    if b_val < 0:
                        raise ValueError(f"Invalid negative boarding {b_val}")
                    if b_val > queues[l][i]:
                        raise ValueError(
                            f"Boarding {b_val} exceeds queue {queues[l][i]} at s={s_idx},l={l},k={k},i={i}"
                        )
                    if b_val > rem_cap:
                        raise ValueError(
                            f"Boarding {b_val} exceeds remaining cap {rem_cap} at s={s_idx},l={l},k={k},i={i}"
                        )
                    if i == n_sts[l] - 1 and b_val != 0:
                        raise ValueError(f"Nonzero boarding at final visit at s={s_idx},l={l},k={k}")
                queues[l][i] -= b_val
                train_occs[l][k] += b_val
                if i == n_sts[l] - 1 and train_occs[l][k] != 0:
                    raise ValueError(
                        f"Nonzero final train occupancy {train_occs[l][k]} at s={s_idx},l={l},k={k}"
                    )

        if t_abs in sample_ev:
            for l, i, t_norm in sample_ev[t_abs]:
                q_val = queues[l][i]
                if t_norm < T:
                    sum_w_strict_before_T += q_val
                else:
                    w_end += q_val

        if check_conservation:
            q_sum = sum(sum(ql) for ql in queues)
            occ_sum = sum(sum(ol) for ol in train_occs)
            if cum_ext != departed + q_sum + occ_sum + in_transit:
                raise AssertionError(
                    f"Mass conservation violated at t_abs={t_abs}: "
                    f"{cum_ext} != {departed}+{q_sum}+{occ_sum}+{in_transit}"
                )

    if in_transit != 0:
        raise ValueError(f"Nonzero remaining in_transit={in_transit}")
    for l in range(n_lines):
        for k in range(len(departure_indices[l])):
            if train_occs[l][k] != 0:
                raise ValueError(f"Nonzero final train occupancy at l={l}, k={k}")

    final_q_total = sum(sum(ql) for ql in queues)
    w_late = final_q_total - w_end
    if w_late < 0:
        raise ValueError(f"Negative late transfer waiting {w_late}")

    pwt = 0.5 * tau * total_ext + tau * sum_w_strict_before_T + eps * (w_end + w_late)
    return {
        "boarding": b_out,
        "penalized_waiting_minutes": float(pwt),
        "end_waiting": int(w_end),
        "late_transfer_waiting": int(w_late),
    }


def pava_nonincreasing_nonneg_row(y):
    """Exact Euclidean projection of 1D array y onto x_0 >= x_1 >= ... >= x_{K-1} >= 0."""
    sums = []
    counts = []
    for val in y:
        s = float(val)
        c = 1
        while sums and sums[-1] * c < s * counts[-1]:
            s += sums.pop()
            c += counts.pop()
        sums.append(s)
        counts.append(c)
    out = np.empty(len(y), dtype=np.float64)
    pos = 0
    for s, c in zip(sums, counts):
        avg = s / c
        if avg < 0.0:
            avg = 0.0
        out[pos : pos + c] = avg
        pos += c
    return out


def project_pi_isotonic(pi):
    """Row-wise exact projection of pi (N, K) onto non-increasing nonnegative rows."""
    N, K = pi.shape
    out = np.empty_like(pi)
    for i in range(N):
        out[i] = pava_nonincreasing_nonneg_row(pi[i])
    return out


class LineDPHelper:
    """
    Precomputed transition structures for exact 1-train (C+1)-state DP and
    exact 2-train joint DP for a given (line, alighting profile).
    """

    def __init__(self, cap, ceil_tables_sl):
        self.cap = int(cap)
        self.C1 = self.cap + 1
        self.n_st = len(ceil_tables_sl)
        self.N = max(0, self.n_st - 1)
        self.ceil_tables = ceil_tables_sl

        self.R_tbl = np.zeros((self.N, self.C1), dtype=np.int64)
        self.r_max = [0] * self.N
        self.u_groups = [None] * self.N
        self.b_mat_1 = [None] * self.N

        self.allow_2train = self.cap <= 18
        self.r1_flat = [None] * self.N
        self.r2_flat = [None] * self.N
        self.b1_mat_2 = [None] * self.N
        self.b12_mat_2 = [None] * self.N
        self.b_nonneg_2 = [None] * self.N
        self.u_grid = np.arange(self.C1, dtype=np.int64)
        self.u1_flat = np.repeat(self.u_grid, self.C1)
        self.u2_flat = np.tile(self.u_grid, self.C1)
        self.u2_arange = np.arange(self.C1 * self.C1, dtype=np.int64)

        for i in range(1, self.N):
            tbl = ceil_tables_sl[i]
            for u in range(self.C1):
                self.R_tbl[i, u] = u - tbl[u]
            rm = int(self.R_tbl[i, self.cap])
            self.r_max[i] = rm
            R1 = rm + 1
            groups = [[] for _ in range(R1)]
            for u in range(self.C1):
                groups[int(self.R_tbl[i, u])].append(u)
            self.u_groups[i] = [tuple(g) for g in groups]

            r_grid = np.arange(R1, dtype=np.int64)
            self.b_mat_1[i] = self.u_grid[None, :] - r_grid[:, None]

            if self.allow_2train:
                r1f = np.repeat(r_grid, R1)
                r2f = np.tile(r_grid, R1)
                self.r1_flat[i] = r1f
                self.r2_flat[i] = r2f
                b1m = self.u1_flat[None, :] - r1f[:, None]
                b2m = self.u2_flat[None, :] - r2f[:, None]
                self.b1_mat_2[i] = b1m
                self.b12_mat_2[i] = b1m + b2m
                self.b_nonneg_2[i] = (b1m >= 0) & (b2m >= 0)

    def compress_1d_batch(self, dp, i):
        """Compress dp (K, C1) to (dp_r (K, R1), best_u (K, R1)) at station i >= 1."""
        K = dp.shape[0]
        R1 = self.r_max[i] + 1
        dp_r = np.empty((K, R1), dtype=np.float64)
        best_u = np.empty((K, R1), dtype=np.int64)
        groups = self.u_groups[i]
        for r in range(R1):
            g = groups[r]
            if len(g) == 1:
                u0 = g[0]
                dp_r[:, r] = dp[:, u0]
                best_u[:, r] = u0
            elif len(g) == 2:
                u0, u1 = g
                d0 = dp[:, u0]
                d1 = dp[:, u1]
                pick1 = d1 > d0
                dp_r[:, r] = np.where(pick1, d1, d0)
                best_u[:, r] = np.where(pick1, u1, u0)
            else:
                g_arr = np.array(g, dtype=np.int64)
                sub = dp[:, g_arr]
                idx = np.argmax(sub, axis=1)
                dp_r[:, r] = sub[np.arange(K), idx]
                best_u[:, r] = g_arr[idx]
        return dp_r, best_u

    def compress_1d_single(self, dp, i):
        """Compress 1D dp (C1,) to (dp_r (R1,), best_u (R1,)) at station i >= 1."""
        R1 = self.r_max[i] + 1
        dp_r = np.empty(R1, dtype=np.float64)
        best_u = np.empty(R1, dtype=np.int64)
        groups = self.u_groups[i]
        for r in range(R1):
            g = groups[r]
            if len(g) == 1:
                u0 = g[0]
                dp_r[r] = dp[u0]
                best_u[r] = u0
            elif len(g) == 2:
                u0, u1 = g
                if dp[u1] > dp[u0]:
                    dp_r[r] = dp[u1]
                    best_u[r] = u1
                else:
                    dp_r[r] = dp[u0]
                    best_u[r] = u0
            else:
                best_val = -1e30
                best_idx = g[0]
                for u in g:
                    if dp[u] > best_val:
                        best_val = dp[u]
                        best_idx = u
                dp_r[r] = best_val
                best_u[r] = best_idx
        return dp_r, best_u

    def solve_all_trains_exact(self, W, b_cap, xfer_pen=None):
        """
        Solve exact integer DP for all K trains simultaneously.
        W: (K, N) float64 boarding rewards
        b_cap: (K, N) int64 per-train per-station upper bounds (<= cap)
        xfer_pen: optional (K, N+1, C1) float64 extra reward/penalty applied to u[k, i-1]
                  at station i (1 <= i <= N) before alighting at i.
        Returns (total_val, b_sol (K, N) int64).
        """
        K, N = W.shape
        if K == 0 or N == 0:
            return 0.0, np.zeros((K, N), dtype=np.int64)

        u_grid = self.u_grid
        k_arange = np.arange(K, dtype=np.int64)

        dp = W[:, 0:1] * u_grid[None, :]
        dp = np.where(u_grid[None, :] <= b_cap[:, 0:1], dp, -1e18)

        best_r_all = [None] * N
        best_u_all = [None] * N

        for i in range(1, N):
            if xfer_pen is not None:
                dp = dp + xfer_pen[:, i, :]
            dp_r, best_u = self.compress_1d_batch(dp, i)
            best_u_all[i] = best_u
            b_mat = self.b_mat_1[i]
            valid = (b_mat[None, :, :] >= 0) & (b_mat[None, :, :] <= b_cap[:, i, None, None])
            cand = dp_r[:, :, None] + W[:, i, None, None] * b_mat[None, :, :]
            cand = np.where(valid, cand, -1e18)
            best_r = np.argmax(cand, axis=1)
            best_r_all[i] = best_r
            dp = np.take_along_axis(cand, best_r[:, None, :], axis=1)[:, 0, :]

        if xfer_pen is not None:
            dp = dp + xfer_pen[:, N, :]

        u = np.argmax(dp, axis=1)
        total_val = float(np.sum(dp[k_arange, u]))

        b_sol = np.zeros((K, N), dtype=np.int64)
        for i in range(N - 1, 0, -1):
            r = best_r_all[i][k_arange, u]
            b_sol[:, i] = u - r
            u = best_u_all[i][k_arange, r]
        b_sol[:, 0] = u
        return total_val, b_sol

    def solve_single_train_linear(self, w_vec, b_cap_vec, xfer_pen_k=None):
        """
        Exact (C+1)-state DP for a single train with linear rewards w_vec (N,)
        and caps b_cap_vec (N,). Returns b_k (N,) int64.
        """
        N = self.N
        if N == 0:
            return np.zeros(0, dtype=np.int64)
        u_grid = self.u_grid

        dp = w_vec[0] * u_grid
        dp = np.where(u_grid <= b_cap_vec[0], dp, -1e18)

        best_r_all = [None] * N
        best_u_all = [None] * N

        for i in range(1, N):
            if xfer_pen_k is not None:
                dp = dp + xfer_pen_k[i]
            dp_r, best_u = self.compress_1d_single(dp, i)
            best_u_all[i] = best_u
            b_mat = self.b_mat_1[i]
            valid = (b_mat >= 0) & (b_mat <= b_cap_vec[i])
            cand = dp_r[:, None] + w_vec[i] * b_mat
            cand = np.where(valid, cand, -1e18)
            best_r = np.argmax(cand, axis=0)
            best_r_all[i] = best_r
            dp = cand[best_r, u_grid]

        if xfer_pen_k is not None:
            dp = dp + xfer_pen_k[N]

        u = int(np.argmax(dp))
        b_k = np.zeros(N, dtype=np.int64)
        for i in range(N - 1, 0, -1):
            r = int(best_r_all[i][u])
            b_k[i] = u - r
            u = int(best_u_all[i][r])
        b_k[0] = u
        return b_k

    def solve_single_train_general(self, val_tbl, b_cap_vec):
        """
        Exact (C+1)-state DP for a single train with arbitrary per-station
        piecewise/general value table val_tbl (N, C1) where val_tbl[i, b] is
        the reward for boarding b passengers at station i.
        Returns (best_val, b_k (N,) int64).
        """
        N = self.N
        if N == 0:
            return 0.0, np.zeros(0, dtype=np.int64)
        u_grid = self.u_grid

        dp = np.where(u_grid <= b_cap_vec[0], val_tbl[0], -1e18)
        best_r_all = [None] * N
        best_u_all = [None] * N

        for i in range(1, N):
            dp_r, best_u = self.compress_1d_single(dp, i)
            best_u_all[i] = best_u
            b_mat = self.b_mat_1[i]
            valid = (b_mat >= 0) & (b_mat <= b_cap_vec[i])
            b_safe = np.where(valid, b_mat, 0)
            cand = dp_r[:, None] + val_tbl[i][b_safe]
            cand = np.where(valid, cand, -1e18)
            best_r = np.argmax(cand, axis=0)
            best_r_all[i] = best_r
            dp = cand[best_r, u_grid]

        u = int(np.argmax(dp))
        best_val = float(dp[u])
        b_k = np.zeros(N, dtype=np.int64)
        for i in range(N - 1, 0, -1):
            r = int(best_r_all[i][u])
            b_k[i] = u - r
            u = int(best_u_all[i][r])
        b_k[0] = u
        return best_val, b_k

    def solve_two_trains_exact(self, g1, g2, ub1, ub12):
        """
        Exact joint 2-train DP maximizing g1 * sum(b1) + g2 * sum(b2)
        subject to 0 <= b1[i] <= ub1[i], 0 <= b2[i] <= cap, b1[i] + b2[i] <= ub12[i].
        Returns (best_val, b1 (N,), b2 (N,)).
        """
        N = self.N
        C1 = self.C1
        u1f = self.u1_flat
        u2f = self.u2_flat
        u2_ar = self.u2_arange

        valid0 = (u1f <= ub1[0]) & ((u1f + u2f) <= ub12[0])
        dp = np.where(valid0, g1 * u1f + g2 * u2f, -1e18).reshape(C1, C1)

        best_r_all = [None] * N
        best_u1_all = [None] * N
        best_u2_all = [None] * N

        for i in range(1, N):
            R1 = self.r_max[i] + 1
            groups = self.u_groups[i]

            dp_r1 = np.empty((R1, C1), dtype=np.float64)
            bu1 = np.empty((R1, C1), dtype=np.int64)
            for r1 in range(R1):
                g = groups[r1]
                if len(g) == 1:
                    u0 = g[0]
                    dp_r1[r1] = dp[u0]
                    bu1[r1] = u0
                elif len(g) == 2:
                    u0, u1 = g
                    d0 = dp[u0]
                    d1 = dp[u1]
                    p1 = d1 > d0
                    dp_r1[r1] = np.where(p1, d1, d0)
                    bu1[r1] = np.where(p1, u1, u0)
                else:
                    g_arr = np.array(g, dtype=np.int64)
                    sub = dp[g_arr]
                    idx = np.argmax(sub, axis=0)
                    dp_r1[r1] = sub[idx, self.u_grid]
                    bu1[r1] = g_arr[idx]
            best_u1_all[i] = bu1

            dp_r = np.empty((R1, R1), dtype=np.float64)
            bu2 = np.empty((R1, R1), dtype=np.int64)
            for r2 in range(R1):
                g = groups[r2]
                if len(g) == 1:
                    u0 = g[0]
                    dp_r[:, r2] = dp_r1[:, u0]
                    bu2[:, r2] = u0
                elif len(g) == 2:
                    u0, u1 = g
                    d0 = dp_r1[:, u0]
                    d1 = dp_r1[:, u1]
                    p1 = d1 > d0
                    dp_r[:, r2] = np.where(p1, d1, d0)
                    bu2[:, r2] = np.where(p1, u1, u0)
                else:
                    g_arr = np.array(g, dtype=np.int64)
                    sub = dp_r1[:, g_arr]
                    idx = np.argmax(sub, axis=1)
                    dp_r[:, r2] = sub[np.arange(R1), idx]
                    bu2[:, r2] = g_arr[idx]
            best_u2_all[i] = bu2

            r1f = self.r1_flat[i]
            r2f = self.r2_flat[i]
            base = dp_r.ravel() - g1 * r1f - g2 * r2f
            mask = self.b_nonneg_2[i] & (self.b1_mat_2[i] <= ub1[i]) & (self.b12_mat_2[i] <= ub12[i])
            cand = np.where(mask, base[:, None], -1e18)
            br = np.argmax(cand, axis=0)
            best_r_all[i] = br
            bvals = cand[br, u2_ar]
            dp = np.where(bvals > -1e17, bvals + g1 * u1f + g2 * u2f, -1e18).reshape(C1, C1)

        best_flat = int(np.argmax(dp))
        u1, u2 = divmod(best_flat, C1)
        best_val = float(dp[u1, u2])

        b1 = np.zeros(N, dtype=np.int64)
        b2 = np.zeros(N, dtype=np.int64)
        for i in range(N - 1, 0, -1):
            R1 = self.r_max[i] + 1
            r_idx = int(best_r_all[i][u1 * C1 + u2])
            r1, r2 = divmod(r_idx, R1)
            b1[i] = u1 - r1
            b2[i] = u2 - r2
            u2 = int(best_u2_all[i][r1, r2])
            u1 = int(best_u1_all[i][r1, u2])
        b1[0] = u1
        b2[0] = u2
        return best_val, b1, b2


def compute_line_arrivals_and_const(data, l_idx, deps, s_idx, extra_P=None):
    """
    Build P_bins (N, K) int64, const_wait float, gamma (K,) float64 for line l_idx.
    extra_P: optional (N, K) int64 incoming transfer arrivals per (station, train-bin).
    """
    line = data["lines"][l_idx]
    T = int(data["intervals"])
    tau = float(data["tau"])
    eps = float(data["epsilon"])
    n_st = len(line["offset"])
    N = max(0, n_st - 1)
    K = len(deps)
    arr_l = data["scenarios"][s_idx]["arrivals"][l_idx]

    const_wait = 0.0
    P_bins = np.zeros((N, K), dtype=np.int64)
    for i in range(n_st):
        arr_li = arr_l[i]
        for t in range(1, T + 1):
            p_val = int(arr_li[t - 1])
            if p_val:
                const_wait += p_val * (0.5 * tau + (T - t) * tau + eps)
        if i < N and K > 0:
            prev_t = 0
            for k, t_dep in enumerate(deps):
                P_bins[i, k] = sum(int(arr_li[t - 1]) for t in range(prev_t + 1, t_dep + 1))
                prev_t = t_dep

    if extra_P is not None and N > 0 and K > 0:
        P_bins = P_bins + extra_P

    gamma = np.array([(T - t_dep) * tau + eps for t_dep in deps], dtype=np.float64)
    return P_bins, const_wait, gamma


def compute_u_and_q(helper, b, P_bins):
    """Compute exact train occupancies u (K, N) and queues q (N, K) from boarding b (K, N)."""
    K, N = b.shape
    u = np.zeros((K, N), dtype=np.int64)
    if K == 0 or N == 0:
        return u, np.zeros((N, K), dtype=np.int64)
    u[:, 0] = b[:, 0]
    R_tbl = helper.R_tbl
    for i in range(1, N):
        u[:, i] = R_tbl[i, u[:, i - 1]] + b[:, i]
    q = np.cumsum(P_bins - b.T, axis=1)
    return u, q


def check_line_feasibility(helper, b, P_bins):
    """Return True iff b (K, N) is 100% feasible for line."""
    if b.size == 0:
        return True
    if np.any(b < 0):
        return False
    u, q = compute_u_and_q(helper, b, P_bins)
    if np.any(u < 0) or np.any(u > helper.cap):
        return False
    if np.any(q < 0):
        return False
    return True


def greedy_line_boarding(helper, P_bins):
    """Fast greedy boarding b (K, N) int64."""
    N, K = P_bins.shape
    b = np.zeros((K, N), dtype=np.int64)
    if K == 0 or N == 0:
        return b
    cap = helper.cap
    R_tbl = helper.R_tbl
    q = np.zeros(N, dtype=np.int64)
    for k in range(K):
        occ = 0
        for i in range(N):
            if i > 0:
                occ = int(R_tbl[i, occ])
            qa = int(q[i] + P_bins[i, k])
            bv = qa if qa < cap - occ else cap - occ
            b[k, i] = bv
            q[i] = qa - bv
            occ += bv
    return b


def line_score(b, gamma):
    """Total saved waiting Z = sum_k gamma[k] * sum_i b[k, i]."""
    if b.size == 0:
        return 0.0
    return float(np.dot(gamma, np.sum(b, axis=1)))


def line_score_penalized(helper, b, gamma, xfer_pen=None):
    """Total saved waiting plus optional outgoing transfer penalties."""
    val = line_score(b, gamma)
    if xfer_pen is None or b.size == 0:
        return val
    K, N = b.shape
    u = np.zeros((K, N), dtype=np.int64)
    u[:, 0] = b[:, 0]
    R_tbl = helper.R_tbl
    for i in range(1, N):
        u[:, i] = R_tbl[i, u[:, i - 1]] + b[:, i]
    k_ar = np.arange(K, dtype=np.int64)
    for i in range(1, N + 1):
        val += float(np.sum(xfer_pen[k_ar, i, u[:, i - 1]]))
    return val


def construct_primal_from_pi(helper, P_bins, gamma, pi, scale=1.0, noise_std=0.0, rng=None, xfer_pen=None):
    """
    Construct a 100% feasible primal solution b (K, N) via forward sequential
    exact (C+1)-state DP guided by dual multipliers pi (N, K).
    """
    N, K = P_bins.shape
    b = np.zeros((K, N), dtype=np.int64)
    if K == 0 or N == 0:
        return b
    cap = helper.cap
    q = np.zeros(N, dtype=np.int64)
    for k in range(K):
        q_avail = q + P_bins[:, k]
        b_cap = np.minimum(cap, q_avail)
        if k < K - 1:
            w = gamma[k] - scale * pi[:, k + 1]
        else:
            w = np.full(N, gamma[k], dtype=np.float64)
        if noise_std > 0.0 and rng is not None and k < K - 1:
            w = w + np.array([rng.gauss(0.0, noise_std) for _ in range(N)], dtype=np.float64)
        xp_k = xfer_pen[k] if xfer_pen is not None else None
        b_k = helper.solve_single_train_linear(w, b_cap, xfer_pen_k=xp_k)
        b[k] = b_k
        q = q_avail - b_k
    return b


def initialize_pi_from_primal(helper, b, P_bins, gamma):
    """Warm-start Lagrangian multipliers pi (N, K) from a feasible primal solution."""
    N, K = P_bins.shape
    pi = np.zeros((N, K), dtype=np.float64)
    if K == 0 or N == 0:
        return pi
    u, q = compute_u_and_q(helper, b, P_bins)
    cap = helper.cap
    for i in range(N):
        next_val = 0.0
        for k in range(K - 1, -1, -1):
            if q[i, k] == 0:
                next_val = float(gamma[k])
            elif u[k, i] < cap:
                next_val = float(gamma[k])
            pi[i, k] = next_val
    return project_pi_isotonic(pi)


def run_lagrangian_dual(
    helper,
    P_bins,
    gamma,
    int_obj,
    state,
    max_iters,
    extract_every=25,
    xfer_pen=None,
):
    """
    Run deflected subgradient optimization on the exact-train-DP Lagrangian dual.
    Updates `state` in place with best dual bound `L_best`, best multipliers `pi_best`,
    and improved feasible primal solutions `b_best`, `Z_best`.
    """
    N, K = P_bins.shape
    if K == 0 or N == 0:
        state["L_best"] = 0.0
        return

    b_cap_all = state["b_cap_all"]
    pi = state["pi"]
    d_dir = state["d_dir"]
    step_scale = state["step_scale"]
    no_imp = state["no_imp"]
    pi_avg = state["pi_avg"]
    avg_cnt = state["avg_cnt"]
    P_float = state["P_float"]
    use_int_floor = bool(int_obj and xfer_pen is None)
    tol_opt = 0.999 if use_int_floor else 1e-6

    for it in range(max_iters):
        if math.isfinite(state["L_best"]):
            L_bound = math.floor(state["L_best"] + 1e-6) if use_int_floor else state["L_best"]
            if L_bound - state["Z_best"] < tol_opt:
                break

        W = gamma[:, None] - pi.T
        sub_val, b_sub = helper.solve_all_trains_exact(W, b_cap_all, xfer_pen=xfer_pen)
        L_cur = float(np.sum(pi * P_float)) + sub_val

        if L_cur < state["L_best"] - 1e-9:
            state["L_best"] = L_cur
            state["pi_best"] = pi.copy()
            no_imp = 0
        else:
            no_imp += 1
            if no_imp >= 14:
                step_scale *= 0.72
                no_imp = 0
                if step_scale < 0.02:
                    step_scale = 0.35

        pi_avg += pi
        avg_cnt += 1

        g = P_float - b_sub.T
        g_norm2 = float(np.sum(g * g))
        if g_norm2 <= 1e-12:
            if check_line_feasibility(helper, b_sub, P_bins):
                z_sub = line_score_penalized(helper, b_sub, gamma, xfer_pen)
                if z_sub > state["Z_best"] + 1e-9:
                    state["Z_best"] = z_sub
                    state["b_best"] = b_sub.copy()
            break

        dot_gd = float(np.sum(g * d_dir))
        if dot_gd < 0.0:
            d_norm2 = float(np.sum(d_dir * d_dir))
            beta = -1.2 * dot_gd / (d_norm2 + 1e-12)
            if beta > 2.0:
                beta = 2.0
            d_dir = g + beta * d_dir
        else:
            d_dir = g

        d_norm2 = float(np.sum(d_dir * d_dir))
        gap = max(0.5, L_cur - state["Z_best"])
        step = step_scale * gap / (d_norm2 + 1e-12)
        pi = project_pi_isotonic(pi - step * d_dir)

        if extract_every > 0 and (it + 1) % extract_every == 0:
            for cand_pi in (state["pi_best"], pi_avg / avg_cnt):
                b_c = construct_primal_from_pi(helper, P_bins, gamma, cand_pi, scale=1.0, xfer_pen=xfer_pen)
                z_c = line_score_penalized(helper, b_c, gamma, xfer_pen)
                if z_c > state["Z_best"] + 1e-9:
                    state["Z_best"] = z_c
                    state["b_best"] = b_c

    state["pi"] = pi
    state["d_dir"] = d_dir
    state["step_scale"] = step_scale
    state["no_imp"] = no_imp
    state["pi_avg"] = pi_avg
    state["avg_cnt"] = avg_cnt


def can_train_absorb_at_station(helper, u_row, start_i):
    """
    Check if adding +1 passenger to train at start_i (keeping downstream b fixed)
    stays within capacity cap at all j >= start_i.
    """
    cap = helper.cap
    N = helper.N
    R_tbl = helper.R_tbl
    du = 1
    for j in range(start_i, N):
        uj = int(u_row[j])
        if uj + du > cap:
            return False
        if j + 1 < N:
            r_old = int(R_tbl[j + 1, uj])
            r_new = int(R_tbl[j + 1, uj + du])
            du = r_new - r_old
            if du == 0:
                return True
    return True


def apply_absorb_to_u(helper, u_row, start_i):
    """Update u_row in-place when adding +1 passenger at start_i (keeping downstream b fixed)."""
    N = helper.N
    R_tbl = helper.R_tbl
    du = 1
    for j in range(start_i, N):
        uj = int(u_row[j])
        u_row[j] = uj + du
        if j + 1 < N:
            r_old = int(R_tbl[j + 1, uj])
            r_new = int(R_tbl[j + 1, uj + du])
            du = r_new - r_old
            if du == 0:
                return


def improve_single_train_ripple(helper, b, P_bins, gamma, max_passes=2):
    """
    Exact single-train DP with true piecewise-linear downstream ripple costs
    (stealing from queue bottlenecks and donating to absorbing later trains,
    followed by safe downstream refill). Returns (b_best, Z_best, improved).
    """
    N, K = P_bins.shape
    if K <= 1 or N == 0:
        return b, line_score(b, gamma), False

    cap = helper.cap
    C1 = helper.C1
    b_cur = b.copy()
    z_cur = line_score(b_cur, gamma)
    any_improved = False

    for p_idx in range(max_passes):
        pass_improved = False
        order = range(K) if (p_idx % 2 == 0) else range(K - 1, -1, -1)
        u_all, q_all = compute_u_and_q(helper, b_cur, P_bins)

        for k in order:
            gk = float(gamma[k])
            b_k_old = b_cur[k]
            q_avail = (q_all[:, k - 1] if k > 0 else np.zeros(N, dtype=np.int64)) + P_bins[:, k]
            b_cap = np.minimum(cap, q_avail)

            val_tbl = np.zeros((N, C1), dtype=np.float64)
            donors_info = [None] * N

            for i in range(N):
                b0 = int(b_k_old[i])
                bm = int(b_cap[i])
                val_tbl[i, b0] = 0.0

                if b0 < bm:
                    q_slice = q_all[i, k:].copy()
                    cum_gain = 0.0
                    for step in range(1, bm - b0 + 1):
                        zero_pos = np.flatnonzero(q_slice == 0)
                        if zero_pos.size == 0:
                            q_slice -= 1
                            cum_gain += gk
                        else:
                            first_z = int(zero_pos[0])
                            if first_z == 0:
                                cum_gain += -1e9
                            else:
                                m_steal = k + first_z
                                q_slice[:first_z] -= 1
                                cum_gain += gk - float(gamma[m_steal])
                        val_tbl[i, b0 + step] = cum_gain

                if b0 > 0:
                    absorbers = []
                    cum_gain = 0.0
                    u_temp = {}
                    m_scan = k + 1
                    for step in range(1, b0 + 1):
                        found_m = -1
                        while m_scan < K:
                            u_m = u_temp.get(m_scan)
                            if u_m is None:
                                u_m = u_all[m_scan]
                            if can_train_absorb_at_station(helper, u_m, i):
                                if m_scan not in u_temp:
                                    u_m = u_m.copy()
                                    u_temp[m_scan] = u_m
                                apply_absorb_to_u(helper, u_m, i)
                                found_m = m_scan
                                break
                            m_scan += 1
                        if found_m >= 0:
                            absorbers.append(found_m)
                            cum_gain += float(gamma[found_m]) - gk
                        else:
                            absorbers.append(-1)
                            cum_gain += -gk
                        val_tbl[i, b0 - step] = cum_gain
                    donors_info[i] = absorbers

            delta_val, b_k_new = helper.solve_single_train_general(val_tbl, b_cap)
            if delta_val <= 1e-9 or np.array_equal(b_k_new, b_k_old):
                continue

            b_try = b_cur.copy()
            b_try[k] = b_k_new

            for i in range(N):
                diff = int(b_k_new[i] - b_k_old[i])
                if diff > 0:
                    q_run = int(q_avail[i] - b_k_new[i])
                    for m in range(k + 1, K):
                        q_run += int(P_bins[i, m] - b_try[m, i])
                        if q_run < 0:
                            need = -q_run
                            b_try[m, i] -= need
                            q_run = 0

            u_try, q_try = compute_u_and_q(helper, b_try, P_bins)

            for i in range(N):
                diff = int(b_k_old[i] - b_k_new[i])
                if diff > 0 and donors_info[i] is not None:
                    for step_idx in range(diff):
                        m_abs = donors_info[i][step_idx]
                        if m_abs >= 0 and q_try[i, m_abs:].min() >= 1:
                            if can_train_absorb_at_station(helper, u_try[m_abs], i):
                                b_try[m_abs, i] += 1
                                apply_absorb_to_u(helper, u_try[m_abs], i)
                                q_try[i, m_abs:] -= 1

            for m in range(k + 1, K):
                tail_min = np.min(q_try[:, m:], axis=1)
                if np.all(tail_min <= 0):
                    continue
                for i in range(N):
                    while tail_min[i] > 0 and can_train_absorb_at_station(helper, u_try[m], i):
                        b_try[m, i] += 1
                        apply_absorb_to_u(helper, u_try[m], i)
                        q_try[i, m:] -= 1
                        tail_min[i] -= 1

            z_try = line_score(b_try, gamma)
            if z_try > z_cur + 1e-9 and check_line_feasibility(helper, b_try, P_bins):
                b_cur = b_try
                z_cur = z_try
                u_all, q_all = compute_u_and_q(helper, b_cur, P_bins)
                pass_improved = True
                any_improved = True

        if not pass_improved:
            break

    return b_cur, z_cur, any_improved


def improve_two_trains_sweep(helper, b, P_bins, gamma, strides=(1, 2, 3), max_rounds=2, deadline_check=None):
    """
    Exact 2-train joint DP sweeps over pairs (k1, k1 + d) for d in strides.
    Guarantees monotone improvement and 100% feasibility.
    """
    if not helper.allow_2train:
        return b, line_score(b, gamma), False
    N, K = P_bins.shape
    if K <= 1 or N == 0:
        return b, line_score(b, gamma), False

    cap = helper.cap
    b_cur = b.copy()
    z_cur = line_score(b_cur, gamma)
    _, q_all = compute_u_and_q(helper, b_cur, P_bins)
    any_improved = False

    for rd in range(max_rounds):
        rd_improved = False
        for d in strides:
            if d >= K:
                continue
            k_list = range(K - d) if (rd % 2 == 0) else range(K - d - 1, -1, -1)
            for k1 in k_list:
                if deadline_check is not None and deadline_check():
                    return b_cur, z_cur, any_improved
                k2 = k1 + d
                g1 = float(gamma[k1])
                g2 = float(gamma[k2])
                b1_old = b_cur[k1]
                b2_old = b_cur[k2]

                min_q_mid = np.min(q_all[:, k1:k2], axis=1)
                min_q_tail = np.min(q_all[:, k2:], axis=1)
                ub1 = np.minimum(cap, b1_old + min_q_mid)
                ub12 = np.minimum(2 * cap, b1_old + b2_old + min_q_tail)

                old_pair_val = g1 * float(np.sum(b1_old)) + g2 * float(np.sum(b2_old))
                new_pair_val, b1_new, b2_new = helper.solve_two_trains_exact(g1, g2, ub1, ub12)

                if new_pair_val > old_pair_val + 1e-9:
                    d1 = b1_old - b1_new
                    d12 = (b1_old + b2_old) - (b1_new + b2_new)
                    b_cur[k1] = b1_new
                    b_cur[k2] = b2_new
                    q_all[:, k1:k2] += d1[:, None]
                    q_all[:, k2:] += d12[:, None]
                    z_cur += new_pair_val - old_pair_val
                    rd_improved = True
                    any_improved = True
        if not rd_improved:
            break

    return b_cur, z_cur, any_improved


def create_subproblem_state(data, l_idx, deps, s_idx, helper, extra_P=None):
    """Initialize all arrays, greedy primal, and initial Lagrangian state for a single (line, deps, scenario)."""
    P_bins, const_wait, gamma = compute_line_arrivals_and_const(data, l_idx, deps, s_idx, extra_P=extra_P)
    N, K = P_bins.shape
    int_obj = bool(K == 0 or all(abs(float(g) - round(float(g))) < 1e-12 for g in gamma))

    b_greedy = greedy_line_boarding(helper, P_bins)
    z_greedy = line_score(b_greedy, gamma)

    if K > 0 and N > 0:
        cumP = np.cumsum(P_bins, axis=1)
        b_cap_all = np.minimum(helper.cap, cumP).T.copy()
        pi_init = initialize_pi_from_primal(helper, b_greedy, P_bins, gamma)
        P_float = P_bins.astype(np.float64)
    else:
        b_cap_all = np.zeros((K, N), dtype=np.int64)
        pi_init = np.zeros((N, K), dtype=np.float64)
        P_float = np.zeros((N, K), dtype=np.float64)

    return {
        "P_bins": P_bins,
        "P_float": P_float,
        "const_wait": const_wait,
        "gamma": gamma,
        "int_obj": int_obj,
        "b_cap_all": b_cap_all,
        "b_best": b_greedy,
        "Z_best": z_greedy,
        "L_best": float("inf") if (K > 0 and N > 0) else 0.0,
        "pi": pi_init,
        "pi_best": pi_init.copy(),
        "pi_avg": np.zeros_like(pi_init),
        "avg_cnt": 0,
        "d_dir": np.zeros_like(pi_init),
        "step_scale": 1.15,
        "no_imp": 0,
        "lns_rounds": 0,
    }


def subproblem_bounds(st):
    """Return (pwt_ub, pwt_lb, z_gap) for a single-line scenario state."""
    z_ub = st["Z_best"]
    if math.isfinite(st["L_best"]) and st["L_best"] < 1e29:
        z_dual = math.floor(st["L_best"] + 1e-6) if st["int_obj"] else st["L_best"]
        if z_dual < z_ub:
            z_dual = z_ub
    else:
        z_dual = float("inf")
    pwt_ub = st["const_wait"] - z_ub
    pwt_lb = st["const_wait"] - z_dual if math.isfinite(z_dual) else -float("inf")
    z_gap = max(0.0, z_dual - z_ub) if math.isfinite(z_dual) else float("inf")
    return pwt_ub, pwt_lb, z_gap


def boarding_array_to_list(b_arr, n_st):
    """Convert numpy (K, n_st - 1) int64 array to plain Python list[K][n_st] with 0 at final visit."""
    K = b_arr.shape[0]
    out = []
    for k in range(K):
        row = [int(x) for x in b_arr[k]]
        row.append(0)
        out.append(row)
    return out


def solve_decoupled_lines(data, remaining, ceil_tables, line_timetables):
    """
    Exact-DP + Lagrangian Dual + 2-Train Joint DP + Targeted LNS solver when no
    transfer can generate v > 0.
    """
    lines = data["lines"]
    n_lines = len(lines)
    scenarios = data["scenarios"]
    n_sc = len(scenarios)
    mu = float(data["mu"])
    probs = [float(sc["probability"]) for sc in scenarios]

    init_rem = max(1.0, float(remaining()))
    reserve = min(6.0, max(2.0, 0.05 * init_rem))
    rng = random.Random(20260412)

    helper_cache = {}
    helpers = []
    for l_idx, line in enumerate(lines):
        cap = int(line["capacity"])
        line_helpers = []
        for s_idx in range(n_sc):
            key = (l_idx, tuple(tuple(row) for row in ceil_tables[s_idx][l_idx]))
            if key not in helper_cache:
                helper_cache[key] = LineDPHelper(cap, ceil_tables[s_idx][l_idx])
            line_helpers.append(helper_cache[key])
        helpers.append(line_helpers)

    all_cands = []
    best_line_objs = [float("inf")] * n_lines
    best_cand_idx = [0] * n_lines

    def refresh_cand(l_idx, c_idx):
        cand = all_cands[l_idx][c_idx]
        c_cost = int(lines[l_idx]["service_cost"]) * len(cand["deps"])
        exp_ub = 0.0
        exp_lb = 0.0
        all_lb_ok = True
        for s_idx in range(n_sc):
            p_ub, p_lb, _ = subproblem_bounds(cand["states"][s_idx])
            exp_ub += probs[s_idx] * p_ub
            if math.isfinite(p_lb):
                exp_lb += probs[s_idx] * p_lb
            else:
                all_lb_ok = False
        cand["obj"] = c_cost + mu * exp_ub
        cand["lb"] = (c_cost + mu * exp_lb) if all_lb_ok else -float("inf")
        if cand["obj"] < best_line_objs[l_idx] - 1e-9:
            best_line_objs[l_idx] = cand["obj"]
            best_cand_idx[l_idx] = c_idx

    for l_idx in range(n_lines):
        cands_l = []
        for deps in line_timetables[l_idx]:
            states = [
                create_subproblem_state(data, l_idx, deps, s_idx, helpers[l_idx][s_idx])
                for s_idx in range(n_sc)
            ]
            cands_l.append({"deps": deps, "states": states, "obj": float("inf"), "lb": -float("inf")})
        all_cands.append(cands_l)
        for c_idx in range(len(cands_l)):
            refresh_cand(l_idx, c_idx)

    # Fast initial Lagrangian screening (2-stage: 15 iters then 30 more if not pruned)
    for l_idx in range(n_lines):
        order_c = sorted(range(len(all_cands[l_idx])), key=lambda c: all_cands[l_idx][c]["obj"])
        for c_idx in order_c:
            if (remaining() - reserve) <= 1.0:
                break
            cand = all_cands[l_idx][c_idx]
            for iters_stage in (15, 30):
                if c_idx != best_cand_idx[l_idx] and cand["lb"] >= best_line_objs[l_idx] - 1e-7:
                    break
                for s_idx in range(n_sc):
                    if (remaining() - reserve) <= 0.8:
                        break
                    run_lagrangian_dual(
                        helpers[l_idx][s_idx],
                        cand["states"][s_idx]["P_bins"],
                        cand["states"][s_idx]["gamma"],
                        cand["states"][s_idx]["int_obj"],
                        cand["states"][s_idx],
                        max_iters=iters_stage,
                        extract_every=iters_stage,
                    )
                refresh_cand(l_idx, c_idx)

    def get_active_tasks():
        tasks = []
        for l_idx in range(n_lines):
            for c_idx, cand in enumerate(all_cands[l_idx]):
                if c_idx != best_cand_idx[l_idx] and cand["lb"] >= best_line_objs[l_idx] - 1e-7:
                    continue
                for s_idx in range(n_sc):
                    st = cand["states"][s_idx]
                    _, _, z_gap = subproblem_bounds(st)
                    tol = 0.999 if st["int_obj"] else 1e-6
                    if z_gap >= tol:
                        w_gap = (probs[s_idx] * z_gap) if math.isfinite(z_gap) else (1e18 if probs[s_idx] > 0.0 else 0.0)
                        tasks.append((w_gap, l_idx, c_idx, s_idx))
        tasks.sort(reverse=True)
        return tasks

    # Phase 2: Deep Lagrangian dual + multi-scale primal construction on all surviving subproblems
    tasks = get_active_tasks()
    for _, l_idx, c_idx, s_idx in tasks:
        if (remaining() - reserve) <= 2.0:
            break
        cand = all_cands[l_idx][c_idx]
        if c_idx != best_cand_idx[l_idx] and cand["lb"] >= best_line_objs[l_idx] - 1e-7:
            continue
        st = cand["states"][s_idx]
        helper = helpers[l_idx][s_idx]
        run_lagrangian_dual(
            helper,
            st["P_bins"],
            st["gamma"],
            st["int_obj"],
            st,
            max_iters=280,
            extract_every=40,
        )
        pi_candidates = [st["pi_best"]]
        if st["avg_cnt"] > 0:
            pi_candidates.append(st["pi_avg"] / st["avg_cnt"])
        for pi_c in pi_candidates:
            for sc_mult in (0.94, 0.98, 1.0, 1.02, 1.06):
                b_c = construct_primal_from_pi(helper, st["P_bins"], st["gamma"], pi_c, scale=sc_mult)
                z_c = line_score(b_c, st["gamma"])
                if z_c > st["Z_best"] + 1e-9:
                    st["Z_best"] = z_c
                    st["b_best"] = b_c
        refresh_cand(l_idx, c_idx)

    # Phase 3: Exact 1-Train Ripple DP + Exact 2-Train Joint DP polishing across all open subproblems
    def time_up():
        return (remaining() - reserve) <= 0.8

    tasks = get_active_tasks()
    for _, l_idx, c_idx, s_idx in tasks:
        if time_up():
            break
        cand = all_cands[l_idx][c_idx]
        if c_idx != best_cand_idx[l_idx] and cand["lb"] >= best_line_objs[l_idx] - 1e-7:
            continue
        st = cand["states"][s_idx]
        helper = helpers[l_idx][s_idx]
        tol = 0.999 if st["int_obj"] else 1e-6

        for _ in range(3):
            if time_up():
                break
            _, _, z_gap = subproblem_bounds(st)
            if z_gap < tol:
                break
            b_new, z_new, imp1 = improve_single_train_ripple(
                helper, st["b_best"], st["P_bins"], st["gamma"], max_passes=2
            )
            if z_new > st["Z_best"] + 1e-9:
                st["b_best"] = b_new
                st["Z_best"] = z_new

            _, _, z_gap = subproblem_bounds(st)
            if z_gap < tol or time_up():
                break
            b_new, z_new, imp2 = improve_two_trains_sweep(
                helper,
                st["b_best"],
                st["P_bins"],
                st["gamma"],
                strides=(1, 2, 3),
                max_rounds=2,
                deadline_check=time_up,
            )
            if z_new > st["Z_best"] + 1e-9:
                st["b_best"] = b_new
                st["Z_best"] = z_new
            if not imp1 and not imp2:
                break
        refresh_cand(l_idx, c_idx)

    # Phase 4: Gap-prioritized LNS + deeper dual tightening + wide-stride 2-train DP while time remains
    while not time_up():
        tasks = get_active_tasks()
        if not tasks:
            break
        best_task = max(
            tasks,
            key=lambda x: x[0] / (1.0 + 0.35 * all_cands[x[1]][x[2]]["states"][x[3]]["lns_rounds"]),
        )
        _, l_idx, c_idx, s_idx = best_task
        cand = all_cands[l_idx][c_idx]
        st = cand["states"][s_idx]
        helper = helpers[l_idx][s_idx]
        tol = 0.999 if st["int_obj"] else 1e-6
        st["lns_rounds"] += 1
        rd = st["lns_rounds"]

        run_lagrangian_dual(
            helper,
            st["P_bins"],
            st["gamma"],
            st["int_obj"],
            st,
            max_iters=160,
            extract_every=40,
        )
        _, _, z_gap = subproblem_bounds(st)
        if z_gap < tol:
            refresh_cand(l_idx, c_idx)
            continue

        if rd == 1 and not time_up():
            b_new, z_new, _ = improve_two_trains_sweep(
                helper,
                st["b_best"],
                st["P_bins"],
                st["gamma"],
                strides=(4, 5, 7, 10, 15),
                max_rounds=1,
                deadline_check=time_up,
            )
            if z_new > st["Z_best"] + 1e-9:
                st["b_best"] = b_new
                st["Z_best"] = z_new

        if not time_up():
            pi_base = st["pi_best"] if (rd % 2 == 1 or st["avg_cnt"] == 0) else (st["pi_avg"] / st["avg_cnt"])
            if rd % 3 == 0:
                pi_emp = initialize_pi_from_primal(helper, st["b_best"], st["P_bins"], st["gamma"])
                pi_base = 0.5 * pi_base + 0.5 * pi_emp

            best_lns_b = None
            best_lns_z = st["Z_best"]
            for _ in range(4):
                if time_up():
                    break
                scale = rng.uniform(0.92, 1.08)
                noise = rng.uniform(0.2, 2.5)
                b_c = construct_primal_from_pi(
                    helper, st["P_bins"], st["gamma"], pi_base, scale=scale, noise_std=noise, rng=rng
                )
                z_c = line_score(b_c, st["gamma"])
                if z_c >= st["Z_best"] - max(30.0, 0.005 * max(1.0, st["Z_best"])):
                    b_c, z_c, _ = improve_single_train_ripple(
                        helper, b_c, st["P_bins"], st["gamma"], max_passes=2
                    )
                    if not time_up() and z_c >= st["Z_best"] - 15.0:
                        b_c, z_c, _ = improve_two_trains_sweep(
                            helper, b_c, st["P_bins"], st["gamma"], strides=(1, 2), max_rounds=1, deadline_check=time_up
                        )
                    if z_c > best_lns_z + 1e-9:
                        best_lns_z = z_c
                        best_lns_b = b_c
            if best_lns_b is not None:
                st["b_best"] = best_lns_b
                st["Z_best"] = best_lns_z
                if not time_up():
                    b_p, z_p, _ = improve_single_train_ripple(
                        helper, st["b_best"], st["P_bins"], st["gamma"], max_passes=2
                    )
                    if z_p > st["Z_best"] + 1e-9:
                        st["b_best"] = b_p
                        st["Z_best"] = z_p
                if not time_up():
                    b_p, z_p, _ = improve_two_trains_sweep(
                        helper, st["b_best"], st["P_bins"], st["gamma"], strides=(1, 2, 3, 5), max_rounds=2, deadline_check=time_up
                    )
                    if z_p > st["Z_best"] + 1e-9:
                        st["b_best"] = b_p
                        st["Z_best"] = z_p

        refresh_cand(l_idx, c_idx)

    best_deps = [None] * n_lines
    best_boardings = [[None] * n_lines for _ in range(n_sc)]
    for l_idx in range(n_lines):
        chosen = all_cands[l_idx][best_cand_idx[l_idx]]
        best_deps[l_idx] = chosen["deps"]
        n_st = len(lines[l_idx]["offset"])
        for s_idx in range(n_sc):
            best_boardings[s_idx][l_idx] = boarding_array_to_list(chosen["states"][s_idx]["b_best"], n_st)

    return best_deps, best_boardings


def compute_transfers_from_boarding(data, deps_all, s_idx, ceil_tables_s, transfer_tables, active_xfers, b_all):
    """
    Given current boarding list b_all[l] (numpy (K_l, N_l)), compute incoming
    transfer arrival bins extra_P[l] (numpy (N_l, K_l)) for each receiving line.
    """
    lines = data["lines"]
    n_lines = len(lines)
    transfers = data.get("transfers", [])
    extra_P = [
        np.zeros((max(0, len(lines[l]["offset"]) - 1), len(deps_all[l])), dtype=np.int64)
        for l in range(n_lines)
    ]

    u_all = []
    for l in range(n_lines):
        K_l = len(deps_all[l])
        n_st = len(lines[l]["offset"])
        N_l = max(0, n_st - 1)
        u_l = np.zeros((K_l, N_l), dtype=np.int64)
        if K_l > 0 and N_l > 0:
            u_l[:, 0] = b_all[l][:, 0]
            for i in range(1, N_l):
                tbl = ceil_tables_s[l][i]
                for k in range(K_l):
                    prev_u = int(u_l[k, i - 1])
                    u_l[k, i] = prev_u - tbl[prev_u] + int(b_all[l][k, i])
        u_all.append(u_l)

    for r_idx in active_xfers:
        r = transfers[r_idx]
        fl = int(r["from_line"])
        fi = int(r["from_station"])
        tl = int(r["to_line"])
        tj = int(r["to_station"])
        walk = int(r["walk"])
        n_st_to = len(lines[tl]["offset"])
        if tj >= n_st_to - 1:
            continue
        delta = (
            int(lines[fl]["offset"][fi])
            - int(lines[fl]["dwell"][fi])
            + walk
            - int(lines[tl]["offset"][tj])
        )
        to_deps = deps_all[tl]
        tbl_a = ceil_tables_s[fl][fi]
        tbl_v = transfer_tables[r_idx]
        for k, t_dep in enumerate(deps_all[fl]):
            if fi == 0:
                a_val = 0
            else:
                u_prev = int(u_all[fl][k, fi - 1])
                a_val = tbl_a[u_prev]
            v_val = tbl_v[a_val]
            if v_val <= 0:
                continue
            t_prime = t_dep + delta
            for m_idx, t_to in enumerate(to_deps):
                if t_to >= t_prime:
                    extra_P[tl][tj, m_idx] += v_val
                    break

    return extra_P


def build_outgoing_xfer_penalty(data, deps_all, s_idx, l_idx, ceil_tables_s, transfer_tables, active_xfers, pi_all):
    """
    Build xfer_pen (K_l, N_l + 1, C1) float64 representing the net reward (negative cost)
    of outgoing transfers from line l_idx, using receiving lines' shadow prices pi_all.
    """
    lines = data["lines"]
    T = int(data["intervals"])
    tau = float(data["tau"])
    eps = float(data["epsilon"])
    transfers = data.get("transfers", [])

    K_l = len(deps_all[l_idx])
    n_st = len(lines[l_idx]["offset"])
    N_l = max(0, n_st - 1)
    cap = int(lines[l_idx]["capacity"])
    C1 = cap + 1

    has_out = False
    xfer_pen = np.zeros((K_l, N_l + 1, C1), dtype=np.float64)

    for r_idx in active_xfers:
        r = transfers[r_idx]
        if int(r["from_line"]) != l_idx:
            continue
        fi = int(r["from_station"])
        if fi == 0 or fi > N_l:
            continue
        has_out = True
        tl = int(r["to_line"])
        tj = int(r["to_station"])
        walk = int(r["walk"])
        delta = (
            int(lines[l_idx]["offset"][fi])
            - int(lines[l_idx]["dwell"][fi])
            + walk
            - int(lines[tl]["offset"][tj])
        )
        to_deps = deps_all[tl]
        tbl_a = ceil_tables_s[l_idx][fi]
        tbl_v = transfer_tables[r_idx]
        v_by_u = np.array([tbl_v[tbl_a[u]] for u in range(C1)], dtype=np.float64)
        pi_to = pi_all[tl]

        for k, t_dep in enumerate(deps_all[l_idx]):
            t_prime = t_dep + delta
            if t_prime > T:
                net_cost = eps
            else:
                gross_cost = (T - max(1, t_prime)) * tau + eps
                recv_val = 0.0
                if tj < len(lines[tl]["offset"]) - 1:
                    for m_idx, t_to in enumerate(to_deps):
                        if t_to >= t_prime:
                            if pi_to is not None and m_idx < pi_to.shape[1]:
                                recv_val = float(pi_to[tj, m_idx])
                            break
                net_cost = gross_cost - recv_val
            xfer_pen[k, fi, :] -= net_cost * v_by_u

    return xfer_pen if has_out else None


def solve_coupled_lines(data, remaining, ceil_tables, transfer_tables, active_per_sc, line_timetables):
    """
    Alternating exact-DP + Lagrangian + 2-train Joint DP decomposition when one
    or more transfers can generate nonzero passenger volume.
    """
    lines = data["lines"]
    n_lines = len(lines)
    scenarios = data["scenarios"]
    n_sc = len(scenarios)
    mu = float(data["mu"])
    probs = [float(sc["probability"]) for sc in scenarios]

    init_rem = max(1.0, float(remaining()))
    reserve = min(6.0, max(2.0, 0.05 * init_rem))
    rng = random.Random(20260413)

    helper_cache = {}
    helpers = []
    for l_idx, line in enumerate(lines):
        cap = int(line["capacity"])
        line_helpers = []
        for s_idx in range(n_sc):
            key = (l_idx, tuple(tuple(row) for row in ceil_tables[s_idx][l_idx]))
            if key not in helper_cache:
                helper_cache[key] = LineDPHelper(cap, ceil_tables[s_idx][l_idx])
            line_helpers.append(helper_cache[key])
        helpers.append(line_helpers)

    combos = [[]]
    for l_idx in range(n_lines):
        new_combos = []
        for pref in combos:
            for deps in line_timetables[l_idx]:
                new_combos.append(pref + [deps])
                if len(new_combos) >= 64:
                    break
            if len(new_combos) >= 64:
                break
        combos = new_combos

    combo_info = []
    best_obj = float("inf")
    best_idx = 0

    for idx, deps_all in enumerate(combos):
        sc_cost = sum(int(lines[l]["service_cost"]) * len(deps_all[l]) for l in range(n_lines))
        sc_b = []
        sc_pwt = []
        exp_pwt = 0.0
        for s_idx in range(n_sc):
            sim = simulate_scenario_events(
                data,
                deps_all,
                s_idx,
                ceil_tables[s_idx],
                transfer_tables,
                greedy=True,
                check_conservation=False,
            )
            sc_b.append(sim["boarding"])
            sc_pwt.append(sim["penalized_waiting_minutes"])
            exp_pwt += probs[s_idx] * sim["penalized_waiting_minutes"]
        tot_obj = sc_cost + mu * exp_pwt
        combo_info.append(
            {
                "deps": deps_all,
                "service_cost": sc_cost,
                "b": sc_b,
                "pwt": sc_pwt,
                "obj": tot_obj,
            }
        )
        if tot_obj < best_obj:
            best_obj = tot_obj
            best_idx = idx

    def time_up():
        return (remaining() - reserve) <= 1.0

    cand_order = sorted(range(len(combo_info)), key=lambda i: combo_info[i]["obj"])
    top_cands = [cand_order[0]]
    for c_i in cand_order[1:]:
        if combo_info[c_i]["obj"] <= combo_info[cand_order[0]]["obj"] + 30.0:
            top_cands.append(c_i)
        if len(top_cands) >= 3:
            break

    for c_idx in top_cands:
        if time_up():
            break
        info = combo_info[c_idx]
        deps_all = info["deps"]

        for s_idx in range(n_sc):
            if time_up():
                break
            act_xf = active_per_sc[s_idx]
            b_arrs = [
                np.array([row[:-1] for row in info["b"][s_idx][l]], dtype=np.int64)
                if len(deps_all[l]) > 0
                else np.zeros((0, max(0, len(lines[l]["offset"]) - 1)), dtype=np.int64)
                for l in range(n_lines)
            ]

            pi_all = [None] * n_lines
            for alt_pass in range(3):
                if time_up():
                    break
                improved_pass = False
                for l_idx in range(n_lines):
                    if time_up():
                        break
                    extra_P = compute_transfers_from_boarding(
                        data, deps_all, s_idx, ceil_tables[s_idx], transfer_tables, act_xf, b_arrs
                    )
                    helper = helpers[l_idx][s_idx]
                    st = create_subproblem_state(data, l_idx, deps_all[l_idx], s_idx, helper, extra_P=extra_P[l_idx])
                    xp = build_outgoing_xfer_penalty(
                        data, deps_all, s_idx, l_idx, ceil_tables[s_idx], transfer_tables, act_xf, pi_all
                    )
                    if xp is not None:
                        st["Z_best"] = line_score_penalized(helper, st["b_best"], st["gamma"], xp)
                    if check_line_feasibility(helper, b_arrs[l_idx], st["P_bins"]):
                        z_cur = line_score_penalized(helper, b_arrs[l_idx], st["gamma"], xp)
                        if z_cur > st["Z_best"]:
                            st["Z_best"] = z_cur
                            st["b_best"] = b_arrs[l_idx].copy()

                    run_lagrangian_dual(
                        helper,
                        st["P_bins"],
                        st["gamma"],
                        st["int_obj"],
                        st,
                        max_iters=140 if alt_pass == 0 else 80,
                        extract_every=35,
                        xfer_pen=xp,
                    )
                    pi_all[l_idx] = st["pi_best"].copy()

                    b_cand_l = st["b_best"]
                    b_cand_l, _, _ = improve_single_train_ripple(
                        helper, b_cand_l, st["P_bins"], st["gamma"], max_passes=2
                    )
                    if not time_up():
                        b_cand_l, _, _ = improve_two_trains_sweep(
                            helper, b_cand_l, st["P_bins"], st["gamma"], strides=(1, 2), max_rounds=1, deadline_check=time_up
                        )

                    b_try_all = [arr.copy() for arr in b_arrs]
                    b_try_all[l_idx] = b_cand_l
                    extra_after = compute_transfers_from_boarding(
                        data, deps_all, s_idx, ceil_tables[s_idx], transfer_tables, act_xf, b_try_all
                    )
                    for l2 in range(n_lines):
                        if l2 == l_idx:
                            continue
                        h2 = helpers[l2][s_idx]
                        P2, _, g2 = compute_line_arrivals_and_const(data, l2, deps_all[l2], s_idx, extra_P=extra_after[l2])
                        if not check_line_feasibility(h2, b_try_all[l2], P2):
                            if pi_all[l2] is not None:
                                b_try_all[l2] = construct_primal_from_pi(h2, P2, g2, pi_all[l2], scale=1.0)
                            else:
                                b_try_all[l2] = greedy_line_boarding(h2, P2)

                    b_try_lists = [
                        boarding_array_to_list(b_try_all[l], len(lines[l]["offset"]))
                        for l in range(n_lines)
                    ]
                    try:
                        sim_chk = simulate_scenario_events(
                            data,
                            deps_all,
                            s_idx,
                            ceil_tables[s_idx],
                            transfer_tables,
                            boarding=b_try_lists,
                            greedy=False,
                            check_conservation=False,
                        )
                        if sim_chk["penalized_waiting_minutes"] < info["pwt"][s_idx] - 1e-7:
                            info["pwt"][s_idx] = sim_chk["penalized_waiting_minutes"]
                            info["b"][s_idx] = b_try_lists
                            b_arrs = b_try_all
                            improved_pass = True
                    except ValueError:
                        pass

                if not improved_pass:
                    break

        info["obj"] = info["service_cost"] + mu * sum(probs[s] * info["pwt"][s] for s in range(n_sc))
        if info["obj"] < best_obj:
            best_obj = info["obj"]
            best_idx = c_idx

    info = combo_info[best_idx]
    deps_all = info["deps"]
    sc_order = list(range(n_sc))
    while not time_up():
        rng.shuffle(sc_order)
        any_imp = False
        for s_idx in sc_order:
            if time_up():
                break
            act_xf = active_per_sc[s_idx]
            b_arrs = [
                np.array([row[:-1] for row in info["b"][s_idx][l]], dtype=np.int64)
                if len(deps_all[l]) > 0
                else np.zeros((0, max(0, len(lines[l]["offset"]) - 1)), dtype=np.int64)
                for l in range(n_lines)
            ]
            for l_idx in range(n_lines):
                if time_up():
                    break
                extra_P = compute_transfers_from_boarding(
                    data, deps_all, s_idx, ceil_tables[s_idx], transfer_tables, act_xf, b_arrs
                )
                helper = helpers[l_idx][s_idx]
                P_l, _, g_l = compute_line_arrivals_and_const(data, l_idx, deps_all[l_idx], s_idx, extra_P=extra_P[l_idx])
                if not check_line_feasibility(helper, b_arrs[l_idx], P_l):
                    continue
                b_new, _, imp = improve_two_trains_sweep(
                    helper, b_arrs[l_idx], P_l, g_l, strides=(1, 2, 3, 5), max_rounds=1, deadline_check=time_up
                )
                if not imp:
                    continue
                b_try_all = [arr.copy() for arr in b_arrs]
                b_try_all[l_idx] = b_new
                b_try_lists = [
                    boarding_array_to_list(b_try_all[l], len(lines[l]["offset"]))
                    for l in range(n_lines)
                ]
                try:
                    sim_chk = simulate_scenario_events(
                        data,
                        deps_all,
                        s_idx,
                        ceil_tables[s_idx],
                        transfer_tables,
                        boarding=b_try_lists,
                        greedy=False,
                        check_conservation=False,
                    )
                    if sim_chk["penalized_waiting_minutes"] < info["pwt"][s_idx] - 1e-7:
                        info["pwt"][s_idx] = sim_chk["penalized_waiting_minutes"]
                        info["b"][s_idx] = b_try_lists
                        b_arrs = b_try_all
                        any_imp = True
                except ValueError:
                    pass
        if not any_imp:
            break

    return info["deps"], info["b"]


def package_and_verify_solution(data, departure_indices, boardings_per_scenario, ceil_tables, transfer_tables):
    """Independently replay and verify every constraint and mass conservation across all scenarios."""
    dep_clean = [[int(t) for t in deps] for deps in departure_indices]
    verify_timetable(data, dep_clean)
    lines = data["lines"]
    scenarios = data["scenarios"]
    mu = float(data["mu"])

    service_cost = int(sum(int(lines[l]["service_cost"]) * len(dep_clean[l]) for l in range(len(lines))))

    scenario_outputs = []
    expected_pwt = 0.0
    for s_idx, sc in enumerate(scenarios):
        b_clean = [
            [[int(v) for v in row] for row in line_b]
            for line_b in boardings_per_scenario[s_idx]
        ]
        sim = simulate_scenario_events(
            data,
            dep_clean,
            s_idx,
            ceil_tables[s_idx],
            transfer_tables,
            boarding=b_clean,
            greedy=False,
            check_conservation=True,
        )
        pwt_s = float(sim["penalized_waiting_minutes"])
        expected_pwt += float(sc["probability"]) * pwt_s
        scenario_outputs.append(
            {
                "id": sc["id"],
                "boarding": b_clean,
                "penalized_waiting_minutes": pwt_s,
                "end_waiting": int(sim["end_waiting"]),
                "late_transfer_waiting": int(sim["late_transfer_waiting"]),
            }
        )

    objective_value = float(service_cost + mu * expected_pwt)
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0412",
        "instance_sha256": INSTANCE_SHA256,
        "decisions": {
            "departure_indices": dep_clean,
            "service_cost": service_cost,
            "expected_penalized_waiting_minutes": float(expected_pwt),
            "objective_value": objective_value,
            "scenarios": scenario_outputs,
        },
    }


def solution_value(data, answer):
    """Compute exact objective value by replaying the submitted decisions."""
    ceil_tables, transfer_tables = precompute_rounding_tables(data)
    dec = answer["decisions"]
    deps = [[int(t) for t in d] for d in dec["departure_indices"]]
    verify_timetable(data, deps)
    lines = data["lines"]
    scenarios = data["scenarios"]
    mu = float(data["mu"])
    service_cost = sum(int(lines[l]["service_cost"]) * len(deps[l]) for l in range(len(lines)))
    expected_pwt = 0.0
    for s_idx, sc in enumerate(scenarios):
        b_s = dec["scenarios"][s_idx]["boarding"]
        sim = simulate_scenario_events(
            data,
            deps,
            s_idx,
            ceil_tables[s_idx],
            transfer_tables,
            boarding=b_s,
            greedy=False,
            check_conservation=False,
        )
        expected_pwt += float(sc["probability"]) * sim["penalized_waiting_minutes"]
    return float(service_cost + mu * expected_pwt)


def solve_algorithm(data, remaining):
    T = int(data["intervals"])
    lines = data["lines"]

    ceil_tables, transfer_tables = precompute_rounding_tables(data)
    any_active, active_per_sc = is_transfer_active(data, ceil_tables, transfer_tables)

    line_timetables = []
    for line in lines:
        cands, _ = enumerate_line_timetables(line, T, max_enum=64)
        line_timetables.append(cands)

    if not any_active:
        best_deps, best_boardings = solve_decoupled_lines(
            data, remaining, ceil_tables, line_timetables
        )
    else:
        best_deps, best_boardings = solve_coupled_lines(
            data, remaining, ceil_tables, transfer_tables, active_per_sc, line_timetables
        )

    return package_and_verify_solution(
        data, best_deps, best_boardings, ceil_tables, transfer_tables
    )
