#!/usr/bin/env python3
"""
Standalone solver for Parcel Delivery with Shared Trips and Dedicated Vehicles.
Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH

Architecture:
- Precomputed O(k) route metadata (pref_len, pref_max_t0, suf_max_arr) for O(k) zero-alloc insertion
- O(1) distance-filtered intra-route (exact Held-Karp for k<=7; 2-opt + Or-opt(1..3 fwd/rev) + swap for k>=8)
- Dirty-vehicle-tracked VND local search (1-0, 1-1, 2-0, 2-opt*, empty-shared reassign,
  route dissolution, shared-to-dedicated consolidation, exact matroid dedicated-van assignment)
- Multi-regime diverse construction spanning dedicated-heavy to balanced fleet mixes
- Parallel 2-process ALNS (6 destroy x 5 repair operators) + RoutePool harvesting
- Iterative Matheuristic: Parallel ALNS <-> Stabilized Dual-Guided Column Generation <-> Set Partitioning MIP
"""

import os

# Respect the 2-CPU-thread budget across BLAS/OpenMP/HiGHS
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import base64
import heapq
import io
import json
import math
import pickle
import random
import sys
import time
from collections import defaultdict

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix


EPS_TW = 1e-9


class Instance:
    def __init__(self, instance_path: str):
        with open(instance_path, "r", encoding="utf-8") as f:
            meta = json.load(f)

        base_dir = os.path.dirname(os.path.abspath(instance_path))
        data_path = meta["data_file"]
        if not os.path.isabs(data_path):
            data_path = os.path.join(base_dir, data_path)

        d = np.load(data_path, allow_pickle=False)

        self.N = int(meta["orders"])
        self.S = int(meta["shared"])
        self.D = int(meta["dedicated"])
        self.V = self.S + self.D

        self.detour_rate = float(meta["detour_rate"])
        self.per_order = float(meta["per_order"])
        self.handling = float(meta["handling"])

        self.depot = np.asarray(d["depot"], dtype=np.float64)
        self.home = np.asarray(d["home"], dtype=np.float64)
        self.terminal = np.asarray(d["terminal"], dtype=np.float64)
        self.personal = np.asarray(d["personal"], dtype=np.float64)
        self.ready = np.asarray(d["ready"], dtype=np.float64)
        self.due = np.asarray(d["due"], dtype=np.float64)
        self.early = np.asarray(d["early"], dtype=np.float64)
        self.end = np.asarray(d["end"], dtype=np.float64)
        self.cap = np.asarray(d["capacity"], dtype=np.int64)
        self.van_fixed = np.asarray(d["van_fixed"], dtype=np.float64)
        self.van_factor = float(np.asarray(d["van_factor"], dtype=np.float64).ravel()[0])

        # Precompute Euclidean distances
        diff_pp = self.home[:, None, :] - self.home[None, :, :]
        self.dist_pp = np.sqrt(np.sum(diff_pp * diff_pp, axis=2))
        self.dist_op = np.linalg.norm(self.home - self.depot[None, :], axis=1)
        diff_pt = self.home[:, None, :] - self.terminal[None, :, :]
        self.dist_pt = np.sqrt(np.sum(diff_pt * diff_pt, axis=2))

        self.c_so = np.linalg.norm(self.personal - self.depot[None, :], axis=1)
        self.c_s = np.linalg.norm(self.personal - self.terminal[: self.S], axis=1)
        self.c_ot = np.linalg.norm(self.depot[None, :] - self.terminal[: self.S], axis=1)
        self.shared_det_base = self.detour_rate * (self.c_so + self.c_ot - self.c_s)

        # Rank shared cars by base detour per unit capacity (cheapest first)
        if self.S > 0:
            sh_score = self.shared_det_base / np.maximum(1, self.cap[: self.S])
            self.shared_rank = np.argsort(sh_score).tolist()
        else:
            self.shared_rank = []

        # Vehicle cost parameters: cost(v, R) = v_fixed[v] + v_dist_mult[v] * L(R) + v_order_mult[v] * |R|
        self.v_fixed = np.zeros(self.V, dtype=np.float64)
        self.v_dist_mult = np.zeros(self.V, dtype=np.float64)
        self.v_order_mult = np.zeros(self.V, dtype=np.float64)

        self.v_fixed[: self.S] = self.detour_rate * (self.c_so - self.c_s)
        self.v_dist_mult[: self.S] = self.detour_rate
        self.v_order_mult[: self.S] = self.per_order

        self.v_fixed[self.S :] = self.van_fixed
        self.v_dist_mult[self.S :] = self.van_factor
        self.v_order_mult[self.S :] = 0.0

        # Strictest travel time convention (Conv C: handling on every arc)
        h = self.handling
        self.tau_op = self.dist_op + h
        self.tau_pp = self.dist_pp + h
        self.tau_pt = self.dist_pt + h

        # Check if dedicated vehicles are homogeneous in (terminal, early, end)
        ded_term = self.terminal[self.S :]
        ded_early = self.early[self.S :]
        ded_end = self.end[self.S :]
        self.ded_homogeneous = (
            self.D > 0
            and np.allclose(ded_term, ded_term[0], atol=1e-12)
            and np.allclose(ded_early, ded_early[0], atol=1e-12)
            and np.allclose(ded_end, ded_end[0], atol=1e-12)
        )
        self.ded_ref_v = (self.S + int(np.argmax(self.cap[self.S :]))) if self.D > 0 else -1
        self.ded_max_cap = int(self.cap[self.S :].max()) if self.D > 0 else 0
        self.ded_cap_thresholds = sorted(set([1] + [int(c) for c in self.cap[self.S :]]))

        # Fast Python list views for tight inner loops
        self.dist_op_l = self.dist_op.tolist()
        self.dist_pp_l = self.dist_pp.tolist()
        self.dist_pt_l = self.dist_pt.tolist()
        self.ready_l = self.ready.tolist()
        self.due_l = self.due.tolist()
        self.early_l = self.early.tolist()
        self.end_l = self.end.tolist()
        self.cap_l = self.cap.tolist()
        self.v_fixed_l = self.v_fixed.tolist()
        self.v_dist_mult_l = self.v_dist_mult.tolist()
        self.v_order_mult_l = self.v_order_mult.tolist()

        # Spatial neighbor lists for orders
        k_nn = min(40, self.N - 1)
        self.neighbors = []
        self.min_nn_dist = np.zeros(self.N, dtype=np.float64)
        for i in range(self.N):
            row = self.dist_pp[i]
            idx = np.argpartition(row, k_nn + 1)[: k_nn + 1]
            idx = idx[idx != i]
            idx = idx[np.argsort(row[idx])]
            self.neighbors.append(idx.tolist())
            self.min_nn_dist[i] = float(row[idx[0]]) if len(idx) > 0 else 0.0

        # Polar angles around depot for sweep ordering
        rel = self.home - self.depot[None, :]
        self.polar_angle = np.arctan2(rel[:, 1], rel[:, 0])

        # For each shared car, precompute orders sorted by corridor detour d(o,p)+d(p,term)
        self.shared_corridor_orders = []
        for s in range(self.S):
            det = self.dist_op + self.dist_pt[:, s] - self.c_ot[s]
            t0 = np.maximum(self.early[s], self.ready)
            feas = (t0 + self.tau_op <= self.due - EPS_TW) & (
                t0 + self.tau_op + self.tau_pt[:, s] <= self.end[s] - EPS_TW
            )
            valid = np.where(feas)[0]
            order = valid[np.argsort(det[valid])]
            self.shared_corridor_orders.append(order.tolist())

        # For each order, closest shared cars by detour cost
        self.order_shared_cands = []
        self.order_shared_sets = []
        for p in range(self.N):
            scores = []
            for s in range(self.S):
                t0 = self.early_l[s] if self.early_l[s] >= self.ready_l[p] else self.ready_l[p]
                t1 = t0 + self.dist_op_l[p] + h
                if t1 <= self.due_l[p] - EPS_TW and t1 + self.dist_pt_l[p][s] + h <= self.end_l[s] - EPS_TW:
                    sc = self.v_fixed_l[s] + self.detour_rate * (self.dist_op_l[p] + self.dist_pt_l[p][s])
                    scores.append((sc, s))
            scores.sort()
            cands = [s for _, s in scores[:30]]
            self.order_shared_cands.append(cands)
            self.order_shared_sets.append(set(cands))

        # Precompute dedicated vans grouped by capacity for fast optimal assignment
        self.ded_vans_by_cap = defaultdict(list)
        for d_idx in range(self.D):
            v = self.S + d_idx
            self.ded_vans_by_cap[self.cap_l[v]].append((self.v_fixed_l[v], v))
        self.ded_caps_desc = sorted(self.ded_vans_by_cap.keys(), reverse=True)

    def route_feasible_and_length(self, v: int, seq: list) -> tuple:
        """Returns (feasible: bool, euclid_length: float)."""
        k = len(seq)
        if k == 0:
            return True, 0.0
        if k > self.cap_l[v]:
            return False, 0.0

        ready_l = self.ready_l
        due_l = self.due_l
        dist_op_l = self.dist_op_l
        dist_pp_l = self.dist_pp_l
        dist_pt_l = self.dist_pt_l
        h = self.handling

        t0 = self.early_l[v]
        for p in seq:
            rp = ready_l[p]
            if rp > t0:
                t0 = rp

        p0 = seq[0]
        length = dist_op_l[p0]
        t = t0 + length + h
        if t > due_l[p0] - EPS_TW:
            return False, 0.0

        prev = p0
        for i in range(1, k):
            cur = seq[i]
            d = dist_pp_l[prev][cur]
            length += d
            t += d + h
            if t > due_l[cur] - EPS_TW:
                return False, 0.0
            prev = cur

        d_end = dist_pt_l[prev][v]
        length += d_end
        t += d_end + h
        if t > self.end_l[v] - EPS_TW:
            return False, 0.0

        return True, length

    def route_cost_from_length(self, v: int, k: int, length: float) -> float:
        if k == 0:
            return 0.0
        return self.v_fixed_l[v] + self.v_dist_mult_l[v] * length + self.v_order_mult_l[v] * k

    def route_cost(self, v: int, seq: list) -> float:
        k = len(seq)
        if k == 0:
            return 0.0
        dist_pp_l = self.dist_pp_l
        length = self.dist_op_l[seq[0]] + self.dist_pt_l[seq[-1]][v]
        for i in range(1, k):
            length += dist_pp_l[seq[i - 1]][seq[i]]
        return self.v_fixed_l[v] + self.v_dist_mult_l[v] * length + self.v_order_mult_l[v] * k

    def route_length(self, v: int, seq: list) -> float:
        k = len(seq)
        if k == 0:
            return 0.0
        dist_pp_l = self.dist_pp_l
        length = self.dist_op_l[seq[0]] + self.dist_pt_l[seq[-1]][v]
        for i in range(1, k):
            length += dist_pp_l[seq[i - 1]][seq[i]]
        return length

    def optimize_route_exact_small(self, v: int, seq: list) -> tuple:
        """
        Exact Held-Karp DP for small routes (k <= 8).
        Because arrival time = t0 + length + m * handling is a monotone affine function of length,
        minimizing partial length at (mask, last) is provably exact for TSP with deadlines!
        Returns (feasible: bool, best_seq: list, best_length: float).
        """
        k = len(seq)
        if k == 0:
            return True, [], 0.0
        if k > self.cap_l[v]:
            return False, [], 0.0
        if k == 1:
            ok, length = self.route_feasible_and_length(v, seq)
            return ok, list(seq), length

        ready_l = self.ready_l
        due_l = self.due_l
        dist_op_l = self.dist_op_l
        dist_pp_l = self.dist_pp_l
        dist_pt_l = self.dist_pt_l
        h = self.handling

        t0 = self.early_l[v]
        for p in seq:
            rp = ready_l[p]
            if rp > t0:
                t0 = rp

        d_op = [dist_op_l[p] for p in seq]
        d_pt = [dist_pt_l[p][v] for p in seq]
        d_pp = [[dist_pp_l[seq[i]][seq[j]] for j in range(k)] for i in range(k)]
        base_slack = [due_l[p] - t0 - EPS_TW for p in seq]
        end_slack = self.end_l[v] - t0 - EPS_TW - (k + 1) * h

        INF = 1e18
        full_mask = (1 << k) - 1
        dp = [[INF] * k for _ in range(1 << k)]
        parent = [[-1] * k for _ in range(1 << k)]

        for i in range(k):
            if d_op[i] <= base_slack[i] - h:
                dp[1 << i][i] = d_op[i]

        for mask in range(1, full_mask):
            row = dp[mask]
            m = mask.bit_count()
            next_mh = (m + 1) * h
            for last in range(k):
                cur_len = row[last]
                if cur_len >= INF:
                    continue
                d_row = d_pp[last]
                rem = full_mask ^ mask
                while rem:
                    lsb = rem & -rem
                    nxt = lsb.bit_length() - 1
                    rem ^= lsb
                    nlen = cur_len + d_row[nxt]
                    if nlen <= base_slack[nxt] - next_mh:
                        nmask = mask | lsb
                        if nlen < dp[nmask][nxt]:
                            dp[nmask][nxt] = nlen
                            parent[nmask][nxt] = last

        best_total = INF
        best_last = -1
        last_row = dp[full_mask]
        for last in range(k):
            cur_len = last_row[last]
            if cur_len >= INF:
                continue
            tot = cur_len + d_pt[last]
            if tot <= end_slack and tot < best_total:
                best_total = tot
                best_last = last

        if best_last == -1:
            return False, [], 0.0

        order = [0] * k
        mask = full_mask
        cur = best_last
        for idx in range(k - 1, -1, -1):
            order[idx] = seq[cur]
            prev = parent[mask][cur]
            mask ^= 1 << cur
            cur = prev

        return True, order, best_total

    def optimize_route_local(self, v: int, seq: list) -> tuple:
        """
        Fast O(1)-filtered intra-route optimizer.
        Uses exact Held-Karp DP for k <= 7, and O(1)-filtered 2-opt + Or-opt(1,2,3 fwd+rev) + swap for k > 7.
        Returns (feasible: bool, best_seq: list, best_length: float).
        """
        k = len(seq)
        if k <= 7:
            return self.optimize_route_exact_small(v, seq)

        ok, best_len = self.route_feasible_and_length(v, seq)
        if not ok:
            return False, [], 0.0

        dist_op_l = self.dist_op_l
        dist_pp_l = self.dist_pp_l
        dist_pt_l = self.dist_pt_l

        cur = list(seq)
        improved = True
        while improved:
            improved = False

            # 1. 2-opt with O(1) distance filter
            for i in range(k - 1):
                ci = cur[i]
                prev_i = cur[i - 1] if i > 0 else -1
                old_e1 = dist_op_l[ci] if prev_i == -1 else dist_pp_l[prev_i][ci]
                for j in range(i + 1, k):
                    cj = cur[j]
                    next_j = cur[j + 1] if j + 1 < k else -1
                    old_e2 = dist_pt_l[cj][v] if next_j == -1 else dist_pp_l[cj][next_j]
                    new_e1 = dist_op_l[cj] if prev_i == -1 else dist_pp_l[prev_i][cj]
                    new_e2 = dist_pt_l[ci][v] if next_j == -1 else dist_pp_l[ci][next_j]
                    if new_e1 + new_e2 < old_e1 + old_e2 - 1e-10:
                        cand = cur[:i] + cur[i : j + 1][::-1] + cur[j + 1 :]
                        cok, clen = self.route_feasible_and_length(v, cand)
                        if cok and clen < best_len - 1e-10:
                            cur = cand
                            best_len = clen
                            improved = True
                            break
                if improved:
                    break
            if improved:
                continue

            # 2. Or-opt (segment length 1, 2, 3), forward and reversed (for seg_len >= 2), with O(1) filter
            for seg_len in (1, 2, 3):
                if k <= seg_len:
                    continue
                for i in range(k - seg_len + 1):
                    s_first = cur[i]
                    s_last = cur[i + seg_len - 1]
                    prev_i = cur[i - 1] if i > 0 else -1
                    next_s = cur[i + seg_len] if i + seg_len < k else -1

                    # Removal delta
                    rem_old = (dist_op_l[s_first] if prev_i == -1 else dist_pp_l[prev_i][s_first]) + (
                        dist_pt_l[s_last][v] if next_s == -1 else dist_pp_l[s_last][next_s]
                    )
                    if prev_i == -1 and next_s == -1:
                        rem_new = 0.0
                    elif prev_i == -1:
                        rem_new = dist_op_l[next_s]
                    elif next_s == -1:
                        rem_new = dist_pt_l[prev_i][v]
                    else:
                        rem_new = dist_pp_l[prev_i][next_s]
                    base_dlt = rem_new - rem_old

                    rest_len = k - seg_len
                    for j in range(rest_len + 1):
                        if j == i:
                            continue
                        # Neighboring nodes in `rest` around position j
                        r_prev = cur[j - 1 if j - 1 < i else j - 1 + seg_len] if j > 0 else -1
                        r_next = cur[j if j < i else j + seg_len] if j < rest_len else -1
                        ins_old = (
                            dist_op_l[r_next]
                            if r_prev == -1
                            else (dist_pt_l[r_prev][v] if r_next == -1 else dist_pp_l[r_prev][r_next])
                        )

                        # Forward orientation
                        ins_new_f = (
                            dist_op_l[s_first] if r_prev == -1 else dist_pp_l[r_prev][s_first]
                        ) + (dist_pt_l[s_last][v] if r_next == -1 else dist_pp_l[s_last][r_next])
                        if base_dlt + ins_new_f - ins_old < -1e-10:
                            seg = cur[i : i + seg_len]
                            rest = cur[:i] + cur[i + seg_len :]
                            cand = rest[:j] + seg + rest[j:]
                            cok, clen = self.route_feasible_and_length(v, cand)
                            if cok and clen < best_len - 1e-10:
                                cur = cand
                                best_len = clen
                                improved = True
                                break

                        # Reversed orientation (only for seg_len >= 2)
                        if seg_len >= 2:
                            ins_new_r = (
                                dist_op_l[s_last] if r_prev == -1 else dist_pp_l[r_prev][s_last]
                            ) + (dist_pt_l[s_first][v] if r_next == -1 else dist_pp_l[s_first][r_next])
                            if base_dlt + ins_new_r - ins_old < -1e-10:
                                seg = cur[i : i + seg_len][::-1]
                                rest = cur[:i] + cur[i + seg_len :]
                                cand = rest[:j] + seg + rest[j:]
                                cok, clen = self.route_feasible_and_length(v, cand)
                                if cok and clen < best_len - 1e-10:
                                    cur = cand
                                    best_len = clen
                                    improved = True
                                    break
                    if improved:
                        break
                if improved:
                    break
            if improved:
                continue

            # 3. Swap two positions with O(1) distance filter
            for i in range(k - 1):
                ci = cur[i]
                pi = cur[i - 1] if i > 0 else -1
                ni = cur[i + 1]
                for j in range(i + 1, k):
                    cj = cur[j]
                    pj = cur[j - 1]
                    nj = cur[j + 1] if j + 1 < k else -1
                    if j == i + 1:
                        old_d = (
                            (dist_op_l[ci] if pi == -1 else dist_pp_l[pi][ci])
                            + (dist_pt_l[cj][v] if nj == -1 else dist_pp_l[cj][nj])
                        )
                        new_d = (
                            (dist_op_l[cj] if pi == -1 else dist_pp_l[pi][cj])
                            + (dist_pt_l[ci][v] if nj == -1 else dist_pp_l[ci][nj])
                        )
                    else:
                        old_d = (
                            (dist_op_l[ci] if pi == -1 else dist_pp_l[pi][ci])
                            + dist_pp_l[ci][ni]
                            + dist_pp_l[pj][cj]
                            + (dist_pt_l[cj][v] if nj == -1 else dist_pp_l[cj][nj])
                        )
                        new_d = (
                            (dist_op_l[cj] if pi == -1 else dist_pp_l[pi][cj])
                            + dist_pp_l[cj][ni]
                            + dist_pp_l[pj][ci]
                            + (dist_pt_l[ci][v] if nj == -1 else dist_pp_l[ci][nj])
                        )
                    if new_d < old_d - 1e-10:
                        cur[i], cur[j] = cj, ci
                        cok, clen = self.route_feasible_and_length(v, cur)
                        if cok and clen < best_len - 1e-10:
                            best_len = clen
                            improved = True
                            break
                        cur[i], cur[j] = ci, cj
                if improved:
                    break

        return True, cur, best_len


def build_route_meta(inst: Instance, v: int, route: list):
    """
    Precompute O(k) timing & length metadata for a route of vehicle v:
    Returns None if route is empty, else tuple:
      (t0_r, pref_len, pref_max_t0, suf_max_arr, orig_len)
    """
    k = len(route)
    if k == 0:
        return None
    ready_l = inst.ready_l
    due_l = inst.due_l
    dist_op_l = inst.dist_op_l
    dist_pp_l = inst.dist_pp_l
    dist_pt_l = inst.dist_pt_l
    h = inst.handling

    t0_r = inst.early_l[v]
    for q in route:
        rq = ready_l[q]
        if rq > t0_r:
            t0_r = rq

    pref_len = [0.0] * k
    pref_max_t0 = [0.0] * k
    p0 = route[0]
    cur_l = dist_op_l[p0]
    pref_len[0] = cur_l
    m_t0 = due_l[p0] - EPS_TW - cur_l - h
    pref_max_t0[0] = m_t0
    for i in range(1, k):
        pi = route[i]
        cur_l += dist_pp_l[route[i - 1]][pi]
        pref_len[i] = cur_l
        cand_t0 = due_l[pi] - EPS_TW - cur_l - (i + 1) * h
        if cand_t0 < m_t0:
            m_t0 = cand_t0
        pref_max_t0[i] = m_t0

    suf_max_arr = [0.0] * k
    last = route[k - 1]
    lim = due_l[last] - EPS_TW
    lim_end = inst.end_l[v] - EPS_TW - (dist_pt_l[last][v] + h)
    suf_max_arr[k - 1] = lim if lim < lim_end else lim_end
    for i in range(k - 2, -1, -1):
        u = route[i]
        w = route[i + 1]
        lim = due_l[u] - EPS_TW
        lim_next = suf_max_arr[i + 1] - (dist_pp_l[u][w] + h)
        suf_max_arr[i] = lim if lim < lim_next else lim_next

    orig_len = pref_len[k - 1] + dist_pt_l[last][v]
    return (t0_r, pref_len, pref_max_t0, suf_max_arr, orig_len)


def best_insertion_fast(inst: Instance, v: int, route: list, meta, p: int, cur_cost: float,
                        fixed_scale: float = 1.0) -> tuple:
    """
    O(k) zero-allocation best feasible insertion of order p into route of vehicle v
    using precomputed `meta` from build_route_meta.
    Returns (delta_eval_cost, pos, new_true_cost) or (None, -1, None) if infeasible.
    """
    k = len(route)
    if k >= inst.cap_l[v]:
        return None, -1, None

    ready_l = inst.ready_l
    due_l = inst.due_l
    dist_op_l = inst.dist_op_l
    dist_pp_l = inst.dist_pp_l
    dist_pt_l = inst.dist_pt_l
    h = inst.handling

    if k == 0:
        t0 = inst.early_l[v]
        rp = ready_l[p]
        if rp > t0:
            t0 = rp
        d1 = dist_op_l[p]
        t1 = t0 + d1 + h
        if t1 > due_l[p] - EPS_TW:
            return None, -1, None
        d2 = dist_pt_l[p][v]
        if t1 + d2 + h > inst.end_l[v] - EPS_TW:
            return None, -1, None
        length = d1 + d2
        true_cost = inst.route_cost_from_length(v, 1, length)
        if v >= inst.S and fixed_scale < 1.0:
            eval_cost = inst.v_fixed_l[v] * fixed_scale + inst.v_dist_mult_l[v] * length
        else:
            eval_cost = true_cost
        return eval_cost, 0, true_cost

    t0_r, pref_len, pref_max_t0, suf_max_arr, orig_len = meta
    rp = ready_l[p]
    t0 = rp if rp > t0_r else t0_r

    best_delta_len = 1e18
    best_pos = -1

    due_p = due_l[p] - EPS_TW
    end_v = inst.end_l[v] - EPS_TW
    dp_row = dist_pp_l[p]

    # pos == 0
    t_p = t0 + dist_op_l[p] + h
    if t_p <= due_p:
        nxt = route[0]
        if t_p + dp_row[nxt] + h <= suf_max_arr[0]:
            dlen = dist_op_l[p] + dp_row[nxt] - dist_op_l[nxt]
            best_delta_len = dlen
            best_pos = 0

    # pos == 1 .. k - 1
    for pos in range(1, k):
        if t0 > pref_max_t0[pos - 1]:
            break
        prev = route[pos - 1]
        t_p = t0 + pref_len[pos - 1] + (pos + 1) * h + dist_pp_l[prev][p]
        if t_p > due_p:
            continue
        nxt = route[pos]
        if t_p + dp_row[nxt] + h > suf_max_arr[pos]:
            continue
        dlen = dist_pp_l[prev][p] + dp_row[nxt] - dist_pp_l[prev][nxt]
        if dlen < best_delta_len:
            best_delta_len = dlen
            best_pos = pos

    # pos == k
    if t0 <= pref_max_t0[k - 1]:
        prev = route[k - 1]
        t_p = t0 + pref_len[k - 1] + (k + 1) * h + dist_pp_l[prev][p]
        if t_p <= due_p and t_p + dist_pt_l[p][v] + h <= end_v:
            dlen = dist_pp_l[prev][p] + dist_pt_l[p][v] - dist_pt_l[prev][v]
            if dlen < best_delta_len:
                best_delta_len = dlen
                best_pos = k

    if best_pos == -1:
        return None, -1, None

    new_len = orig_len + best_delta_len
    new_true_cost = inst.route_cost_from_length(v, k + 1, new_len)
    delta = new_true_cost - cur_cost
    return delta, best_pos, new_true_cost


def best_insertion_in_route(inst: Instance, v: int, route: list, p: int, cur_cost: float,
                            fixed_scale: float = 1.0) -> tuple:
    meta = build_route_meta(inst, v, route)
    return best_insertion_fast(inst, v, route, meta, p, cur_cost, fixed_scale)


def assign_dedicated_vans_optimal(inst: Instance, routes: list, route_costs: list) -> float:
    """
    Exact matroid greedy reassignment of active dedicated routes to the cheapest
    feasible dedicated vans (when dedicated vans are homogeneous in terminal/early/end).
    """
    if not inst.ded_homogeneous or inst.D == 0:
        return sum(route_costs)

    active_ded = []
    for d in range(inst.D):
        v = inst.S + d
        if routes[v]:
            active_ded.append((len(routes[v]), routes[v], route_costs[v] - inst.v_fixed_l[v]))
            routes[v] = []
            route_costs[v] = 0.0

    if not active_ded:
        return sum(route_costs)

    active_ded.sort(key=lambda x: -x[0])

    vans_by_cap = inst.ded_vans_by_cap
    caps_desc = inst.ded_caps_desc
    heap = []
    cap_idx = 0
    chosen_vans = []

    for sz, seq, var_cost in active_ded:
        while cap_idx < len(caps_desc) and caps_desc[cap_idx] >= sz:
            for fc, v in vans_by_cap[caps_desc[cap_idx]]:
                heapq.heappush(heap, (fc, v))
            cap_idx += 1
        fc, v = heapq.heappop(heap)
        chosen_vans.append((inst.cap_l[v], v))

    chosen_vans.sort(key=lambda x: -x[0])
    for (_, v), (sz, seq, var_cost) in zip(chosen_vans, active_ded):
        routes[v] = seq
        route_costs[v] = inst.v_fixed_l[v] + var_cost

    return sum(route_costs)


class RoutePool:
    """Stores unique feasible routes for shared cars and (aggregated) dedicated vans."""

    def __init__(self, inst: Instance):
        self.inst = inst
        self.shared_pool = [{} for _ in range(inst.S)]
        self.ded_pool = {}
        self.ded_per_v_pool = [{} for _ in range(inst.D)]

    def add_shared(self, s: int, seq: list, cost: float = None) -> bool:
        if not seq:
            return False
        key = frozenset(seq)
        if cost is None:
            cost = self.inst.route_cost(s, seq)
        prev = self.shared_pool[s].get(key)
        if prev is None or cost < prev[0] - 1e-10:
            self.shared_pool[s][key] = (cost, tuple(seq))
            return True
        return False

    def add_ded(self, v: int, seq: list, total_cost: float = None) -> bool:
        if not seq:
            return False
        key = frozenset(seq)
        if self.inst.ded_homogeneous:
            if total_cost is None:
                var_cost = self.inst.route_cost(v, seq) - self.inst.v_fixed_l[v]
            else:
                var_cost = total_cost - self.inst.v_fixed_l[v]
            prev = self.ded_pool.get(key)
            if prev is None or var_cost < prev[0] - 1e-10:
                self.ded_pool[key] = (var_cost, tuple(seq))
                return True
            return False
        else:
            d = v - self.inst.S
            if total_cost is None:
                total_cost = self.inst.route_cost(v, seq)
            prev = self.ded_per_v_pool[d].get(key)
            if prev is None or total_cost < prev[0] - 1e-10:
                self.ded_per_v_pool[d][key] = (total_cost, tuple(seq))
                return True
            return False

    def harvest_solution(self, routes: list, route_costs: list):
        S = self.inst.S
        for s in range(S):
            if routes[s]:
                self.add_shared(s, routes[s], route_costs[s])
        for v in range(S, self.inst.V):
            if routes[v]:
                self.add_ded(v, routes[v], route_costs[v])

    def merge_from(self, other_sh_items: list, other_ded_items: list):
        for s, cost, seq in other_sh_items:
            key = frozenset(seq)
            prev = self.shared_pool[s].get(key)
            if prev is None or cost < prev[0] - 1e-10:
                self.shared_pool[s][key] = (cost, seq)
        if self.inst.ded_homogeneous:
            for var_cost, seq in other_ded_items:
                key = frozenset(seq)
                prev = self.ded_pool.get(key)
                if prev is None or var_cost < prev[0] - 1e-10:
                    self.ded_pool[key] = (var_cost, seq)
        else:
            for d, tot_cost, seq in other_ded_items:
                key = frozenset(seq)
                prev = self.ded_per_v_pool[d].get(key)
                if prev is None or tot_cost < prev[0] - 1e-10:
                    self.ded_per_v_pool[d][key] = (tot_cost, seq)

    def export_items(self) -> tuple:
        sh_items = []
        for s, d in enumerate(self.shared_pool):
            for cost, seq in d.values():
                sh_items.append((s, cost, seq))
        ded_items = []
        if self.inst.ded_homogeneous:
            for var_cost, seq in self.ded_pool.values():
                ded_items.append((var_cost, seq))
        else:
            for d_idx, d in enumerate(self.ded_per_v_pool):
                for tot_cost, seq in d.values():
                    ded_items.append((d_idx, tot_cost, seq))
        return sh_items, ded_items

    def size(self) -> tuple:
        ns = sum(len(d) for d in self.shared_pool)
        nd = len(self.ded_pool) if self.inst.ded_homogeneous else sum(len(d) for d in self.ded_per_v_pool)
        return ns, nd


def repair_regret(inst: Instance, routes: list, route_costs: list, unserved: list,
                  rng: random.Random, regret_k: int = 2, fixed_scale: float = 1.0,
                  noise: float = 0.0, allowed_shared: set = None) -> tuple:
    """
    Fast meta-cached Regret-k (or Greedy if regret_k == 1) repair.
    Modifies routes and route_costs in place.
    Returns (success: bool, touched_vehicles: set).
    """
    rem = list(unserved)
    V = inst.V
    S = inst.S
    touched = set()

    # Precompute RouteMeta for all active vehicles
    metas = [build_route_meta(inst, v, routes[v]) for v in range(V)]

    def pick_rep_empty_ded():
        best_v = -1
        best_sc = 1e18
        for v in range(S, V):
            if not routes[v]:
                sc = inst.v_fixed_l[v] / inst.cap_l[v]
                if sc < best_sc:
                    best_sc = sc
                    best_v = v
        return best_v

    ded_cands = []
    rep_empty_ded = -1
    if inst.ded_homogeneous:
        for v in range(S, V):
            if routes[v]:
                ded_cands.append(v)
        rep_empty_ded = pick_rep_empty_ded()
        if rep_empty_ded != -1:
            ded_cands.append(rep_empty_ded)
    else:
        ded_cands = list(range(S, V))

    order_sh_cands = inst.order_shared_cands
    order_sh_sets = inst.order_shared_sets

    ins_cache = {p: {} for p in rem}
    for p in rem:
        cp = ins_cache[p]
        for v in ded_cands:
            dlt, pos, nc = best_insertion_fast(inst, v, routes[v], metas[v], p, route_costs[v], fixed_scale)
            if dlt is not None:
                cp[v] = (dlt, pos, nc)
        for s in order_sh_cands[p]:
            if allowed_shared is not None and s not in allowed_shared and not routes[s]:
                continue
            dlt, pos, nc = best_insertion_fast(inst, s, routes[s], metas[s], p, route_costs[s], fixed_scale)
            if dlt is not None:
                cp[s] = (dlt, pos, nc)
        if not cp:
            for s in range(S):
                dlt, pos, nc = best_insertion_fast(inst, s, routes[s], metas[s], p, route_costs[s], fixed_scale)
                if dlt is not None:
                    cp[s] = (dlt, pos, nc)

    while rem:
        best_p = -1
        best_v = -1
        best_pos = -1
        best_nc = 0.0
        best_score = -1e18

        for p in rem:
            cp = ins_cache[p]
            if not cp:
                for v in range(V):
                    if v not in cp:
                        dlt, pos, nc = best_insertion_fast(inst, v, routes[v], metas[v], p, route_costs[v], fixed_scale)
                        if dlt is not None:
                            cp[v] = (dlt, pos, nc)
                if not cp:
                    return False, touched

            if regret_k == 1:
                v1 = -1
                d1 = 1e18
                pos1 = -1
                nc1 = 0.0
                for vv, (dd, pp, nn) in cp.items():
                    if dd < d1:
                        d1 = dd
                        v1 = vv
                        pos1 = pp
                        nc1 = nn
                sc = -d1
            elif regret_k == 2:
                v1 = -1
                d1 = 1e18
                d2 = 1e18
                pos1 = -1
                nc1 = 0.0
                for vv, (dd, pp, nn) in cp.items():
                    if dd < d1:
                        d2 = d1
                        d1 = dd
                        v1 = vv
                        pos1 = pp
                        nc1 = nn
                    elif dd < d2:
                        d2 = dd
                if d2 >= 1e17:
                    sc = 1e9 - d1
                else:
                    sc = (d2 - d1) - 0.15 * d1
            else:
                top = sorted(cp.items(), key=lambda kv: kv[1][0])[:regret_k]
                v1, (d1, pos1, nc1) = top[0]
                if len(top) == 1:
                    sc = 1e9 - d1
                else:
                    sc = sum(item[1][0] - d1 for item in top[1:]) - 0.15 * d1

            if noise > 0.0:
                sc += rng.uniform(-noise, noise)

            if sc > best_score:
                best_score = sc
                best_p = p
                best_v = v1
                best_pos = pos1
                best_nc = nc1

        was_empty_rep = best_v == rep_empty_ded
        routes[best_v].insert(best_pos, best_p)
        route_costs[best_v] = best_nc
        metas[best_v] = build_route_meta(inst, best_v, routes[best_v])
        touched.add(best_v)
        rem.remove(best_p)
        del ins_cache[best_p]

        is_sh = best_v < S
        r_bv = routes[best_v]
        m_bv = metas[best_v]
        c_bv = route_costs[best_v]
        for p in rem:
            if is_sh and best_v not in order_sh_sets[p] and best_v not in ins_cache[p]:
                continue
            dlt, pos, nc = best_insertion_fast(inst, best_v, r_bv, m_bv, p, c_bv, fixed_scale)
            if dlt is not None:
                ins_cache[p][best_v] = (dlt, pos, nc)
            else:
                ins_cache[p].pop(best_v, None)

        if was_empty_rep and inst.ded_homogeneous:
            new_rep = pick_rep_empty_ded()
            rep_empty_ded = new_rep
            if new_rep != -1:
                for p in rem:
                    dlt, pos, nc = best_insertion_fast(inst, new_rep, routes[new_rep], None, p, 0.0, fixed_scale)
                    if dlt is not None:
                        ins_cache[p][new_rep] = (dlt, pos, nc)

    return True, touched


def try_consolidate_shared_to_ded(inst: Instance, routes: list, route_costs: list) -> bool:
    """
    Try merging 2..5 spatially close active shared routes into an unused dedicated van.
    Returns True if any improving consolidation was applied.
    """
    S = inst.S
    V = inst.V
    improved_any = False

    while True:
        # Pick best unused dedicated van (cheapest fixed/cap with largest capacity)
        empty_ded = -1
        best_sc = 1e18
        for v in range(S, V):
            if not routes[v]:
                sc = inst.v_fixed_l[v] / inst.cap_l[v]
                if sc < best_sc:
                    best_sc = sc
                    empty_ded = v
        if empty_ded == -1:
            break

        active_sh = [s for s in range(S) if routes[s]]
        if len(active_sh) < 2:
            break

        # Compute centroids & cost/order of active shared routes
        centroids = {}
        cpo = []
        for s in active_sh:
            pts = inst.home[routes[s]]
            centroids[s] = pts.mean(axis=0)
            cpo.append((route_costs[s] / len(routes[s]), s))
        cpo.sort(reverse=True)

        cap_v = inst.cap_l[empty_ded]
        applied = False

        # Try top-12 worst shared routes as seeds
        for _, seed_s in cpo[:12]:
            if not routes[seed_s]:
                continue
            sc = centroids[seed_s]
            # Sort other active shared routes by distance to seed centroid
            others = [s for s in active_sh if s != seed_s and routes[s]]
            others.sort(key=lambda s: float((centroids[s][0] - sc[0]) ** 2 + (centroids[s][1] - sc[1]) ** 2))

            # Greedily accumulate shared routes into empty_ded
            chosen = [seed_s]
            orders = list(routes[seed_s])
            saved_cost = route_costs[seed_s]
            best_cand = None
            best_gain = 1e-9

            # Build initial route in empty_ded
            ded_seq = []
            ded_cost = 0.0
            ded_meta = None
            ok_build = True
            for p in orders:
                dlt, pos, nc = best_insertion_fast(inst, empty_ded, ded_seq, ded_meta, p, ded_cost, 1.0)
                if dlt is None:
                    ok_build = False
                    break
                ded_seq.insert(pos, p)
                ded_cost = nc
                ded_meta = build_route_meta(inst, empty_ded, ded_seq)
            if not ok_build:
                continue

            for s2 in others[:12]:
                r2 = routes[s2]
                if len(ded_seq) + len(r2) > cap_v:
                    continue
                # Try inserting all orders of r2
                tmp_seq = list(ded_seq)
                tmp_cost = ded_cost
                tmp_meta = ded_meta
                ok_s2 = True
                for p in r2:
                    dlt, pos, nc = best_insertion_fast(inst, empty_ded, tmp_seq, tmp_meta, p, tmp_cost, 1.0)
                    if dlt is None:
                        ok_s2 = False
                        break
                    tmp_seq.insert(pos, p)
                    tmp_cost = nc
                    tmp_meta = build_route_meta(inst, empty_ded, tmp_seq)
                if not ok_s2:
                    continue
                # Optimize tmp_seq
                ok_opt, opt_seq, opt_len = inst.optimize_route_local(empty_ded, tmp_seq)
                if ok_opt:
                    tmp_seq = opt_seq
                    tmp_cost = inst.route_cost_from_length(empty_ded, len(tmp_seq), opt_len)
                    tmp_meta = build_route_meta(inst, empty_ded, tmp_seq)

                chosen.append(s2)
                saved_cost += route_costs[s2]
                ded_seq = tmp_seq
                ded_cost = tmp_cost
                ded_meta = tmp_meta

                gain = saved_cost - ded_cost
                if gain > best_gain:
                    best_gain = gain
                    best_cand = (list(chosen), list(ded_seq), ded_cost)

            if best_cand is not None:
                ch_s, final_seq, final_cost = best_cand
                for s in ch_s:
                    routes[s] = []
                    route_costs[s] = 0.0
                routes[empty_ded] = final_seq
                route_costs[empty_ded] = final_cost
                applied = True
                improved_any = True
                break

        if not applied:
            break

    return improved_any


def local_search(inst: Instance, routes: list, route_costs: list,
                 max_rounds: int = 40, deadline: float = 1e18,
                 do_2opt_star: bool = True, do_consolidate: bool = True,
                 dirty_vs: set = None) -> float:
    """
    Fast VND local search with dirty-vehicle tracking and O(1) distance filtering:
    0. Intra-route optimization (dirty routes)
    1. Inter-route Relocate (1-0) using cached RouteMeta
    2. Inter-route Swap (1-1) with O(1) distance filter
    3. Inter-route 2-0 Relocate (pair of consecutive orders)
    4. Inter-route 2-opt* (tail swap) with O(1) distance filter
    5. Fast Route-to-Empty-Shared-Car reassignment (top-8 nearest with lower-bound filter)
    6. Route Dissolution
    7. Shared-to-Dedicated Consolidation
    8. Exact Matroid Dedicated Van Reassignment
    """
    V = inst.V
    S = inst.S
    neighbors = inst.neighbors
    dist_op_l = inst.dist_op_l
    dist_pp_l = inst.dist_pp_l
    dist_pt_l = inst.dist_pt_l

    if dirty_vs is None:
        dirty = set(range(V))
    else:
        dirty = set(dirty_vs)

    # Precompute RouteMeta for all vehicles
    metas = [build_route_meta(inst, v, routes[v]) for v in range(V)]

    def update_v(v: int):
        metas[v] = build_route_meta(inst, v, routes[v])
        dirty.add(v)

    def build_pos_map():
        ov = [-1] * inst.N
        op = [-1] * inst.N
        for v in range(V):
            for idx, p in enumerate(routes[v]):
                ov[p] = v
                op[p] = idx
        return ov, op

    # Step 0: Intra-route optimization on dirty routes
    for v in list(dirty):
        if len(routes[v]) >= 2:
            ok, nseq, nlen = inst.optimize_route_local(v, routes[v])
            if ok:
                nc = inst.route_cost_from_length(v, len(nseq), nlen)
                if nc < route_costs[v] - 1e-10:
                    routes[v] = nseq
                    route_costs[v] = nc
                    metas[v] = build_route_meta(inst, v, nseq)

    for _round in range(max_rounds):
        if time.perf_counter() > deadline:
            break
        improved_round = False
        next_dirty = set()

        # --- 1. Inter-route Relocate (1-0) ---
        ov, _ = build_pos_map()
        empty_ded = -1
        best_esc = 1e18
        for v in range(S, V):
            if not routes[v]:
                sc = inst.v_fixed_l[v] / inst.cap_l[v]
                if sc < best_esc:
                    best_esc = sc
                    empty_ded = v

        # Expand scan set to dirty vehicles (or all if full)
        scan_vs = [v for v in range(V) if routes[v] and v in dirty]
        for v1 in scan_vs:
            i = 0
            while i < len(routes[v1]):
                r1 = routes[v1]
                p = r1[i]
                old_c1 = route_costs[v1]
                # O(1) removal saving
                k1 = len(r1)
                if k1 == 1:
                    new_c1 = 0.0
                else:
                    prev_p = r1[i - 1] if i > 0 else -1
                    next_p = r1[i + 1] if i + 1 < k1 else -1
                    old_seg = (dist_op_l[p] if prev_p == -1 else dist_pp_l[prev_p][p]) + (
                        dist_pt_l[p][v1] if next_p == -1 else dist_pp_l[p][next_p]
                    )
                    new_seg = (
                        dist_op_l[next_p]
                        if prev_p == -1
                        else (dist_pt_l[prev_p][v1] if next_p == -1 else dist_pp_l[prev_p][next_p])
                    )
                    new_c1 = old_c1 + inst.v_dist_mult_l[v1] * (new_seg - old_seg) - inst.v_order_mult_l[v1]
                rem_saving = old_c1 - new_c1

                cand_vs = set()
                for nb in neighbors[p][:20]:
                    v2 = ov[nb]
                    if v2 != v1:
                        cand_vs.add(v2)
                for s in inst.order_shared_cands[p][:10]:
                    if s != v1:
                        cand_vs.add(s)
                if empty_ded != -1 and empty_ded != v1:
                    cand_vs.add(empty_ded)

                best_gain = 1e-9
                best_move = None
                for v2 in cand_vs:
                    dlt, pos2, nc2 = best_insertion_fast(inst, v2, routes[v2], metas[v2], p, route_costs[v2], 1.0)
                    if dlt is not None:
                        gain = rem_saving - dlt
                        if gain > best_gain:
                            best_gain = gain
                            best_move = (v2, pos2, nc2)

                if best_move is not None:
                    v2, pos2, nc2 = best_move
                    r1_without = r1[:i] + r1[i + 1 :]
                    routes[v1] = r1_without
                    route_costs[v1] = inst.route_cost(v1, r1_without)
                    routes[v2].insert(pos2, p)
                    route_costs[v2] = nc2
                    ov[p] = v2
                    if 2 <= len(routes[v1]) <= 7:
                        ok, nseq, nlen = inst.optimize_route_exact_small(v1, routes[v1])
                        if ok:
                            routes[v1] = nseq
                            route_costs[v1] = inst.route_cost_from_length(v1, len(nseq), nlen)
                    if 2 <= len(routes[v2]) <= 7:
                        ok, nseq, nlen = inst.optimize_route_exact_small(v2, routes[v2])
                        if ok:
                            routes[v2] = nseq
                            route_costs[v2] = inst.route_cost_from_length(v2, len(nseq), nlen)
                    metas[v1] = build_route_meta(inst, v1, routes[v1])
                    metas[v2] = build_route_meta(inst, v2, routes[v2])
                    next_dirty.add(v1)
                    next_dirty.add(v2)
                    if v2 == empty_ded:
                        empty_ded = -1
                        best_esc = 1e18
                        for vv in range(S, V):
                            if not routes[vv]:
                                sc = inst.v_fixed_l[vv] / inst.cap_l[vv]
                                if sc < best_esc:
                                    best_esc = sc
                                    empty_ded = vv
                    improved_round = True
                else:
                    i += 1

        if time.perf_counter() > deadline:
            break

        # --- 2. Inter-route Swap (1-1) with O(1) cost-delta filter ---
        ov, op = build_pos_map()
        for p1 in range(inst.N):
            v1 = ov[p1]
            idx1 = op[p1]
            r1 = routes[v1]
            k1 = len(r1)
            if idx1 >= k1 or r1[idx1] != p1:
                continue
            v1_dirty = v1 in dirty
            prev1 = r1[idx1 - 1] if idx1 > 0 else -1
            next1 = r1[idx1 + 1] if idx1 + 1 < k1 else -1
            old_l1 = (dist_op_l[p1] if prev1 == -1 else dist_pp_l[prev1][p1]) + (
                dist_pt_l[p1][v1] if next1 == -1 else dist_pp_l[p1][next1]
            )
            dm1 = inst.v_dist_mult_l[v1]

            for p2 in neighbors[p1][:16]:
                if p2 <= p1:
                    continue
                v2 = ov[p2]
                if v2 == v1 or (not v1_dirty and v2 not in dirty):
                    continue
                idx2 = op[p2]
                r2 = routes[v2]
                k2 = len(r2)
                if idx2 >= k2 or r2[idx2] != p2:
                    continue

                prev2 = r2[idx2 - 1] if idx2 > 0 else -1
                next2 = r2[idx2 + 1] if idx2 + 1 < k2 else -1
                old_l2 = (dist_op_l[p2] if prev2 == -1 else dist_pp_l[prev2][p2]) + (
                    dist_pt_l[p2][v2] if next2 == -1 else dist_pp_l[p2][next2]
                )
                new_l1 = (dist_op_l[p2] if prev1 == -1 else dist_pp_l[prev1][p2]) + (
                    dist_pt_l[p2][v1] if next1 == -1 else dist_pp_l[p2][next1]
                )
                new_l2 = (dist_op_l[p1] if prev2 == -1 else dist_pp_l[prev2][p1]) + (
                    dist_pt_l[p1][v2] if next2 == -1 else dist_pp_l[p1][next2]
                )
                d_cost = dm1 * (new_l1 - old_l1) + inst.v_dist_mult_l[v2] * (new_l2 - old_l2)
                if d_cost >= -1e-9:
                    continue

                r1[idx1], r2[idx2] = p2, p1
                ok1, len1 = inst.route_feasible_and_length(v1, r1)
                if ok1:
                    ok2, len2 = inst.route_feasible_and_length(v2, r2)
                    if ok2:
                        nc1 = inst.route_cost_from_length(v1, k1, len1)
                        nc2 = inst.route_cost_from_length(v2, k2, len2)
                        if nc1 + nc2 < route_costs[v1] + route_costs[v2] - 1e-9:
                            route_costs[v1] = nc1
                            route_costs[v2] = nc2
                            ov[p1], op[p1] = v2, idx2
                            ov[p2], op[p2] = v1, idx1
                            metas[v1] = build_route_meta(inst, v1, r1)
                            metas[v2] = build_route_meta(inst, v2, r2)
                            next_dirty.add(v1)
                            next_dirty.add(v2)
                            improved_round = True
                            break
                r1[idx1], r2[idx2] = p1, p2

        if time.perf_counter() > deadline:
            break

        # --- 3. Inter-route 2-opt* (tail swap) with O(1) cost-delta filter ---
        if do_2opt_star:
            ov, _ = build_pos_map()
            # Precompute suffix Euclidean lengths for active routes
            suf_lens = [None] * V
            for v in range(V):
                r = routes[v]
                k = len(r)
                if k > 0:
                    sl = [0.0] * (k + 1)
                    sl[k] = 0.0
                    acc = dist_pt_l[r[k - 1]][v]
                    sl[k - 1] = acc
                    for ii in range(k - 2, -1, -1):
                        acc += dist_pp_l[r[ii]][r[ii + 1]]
                        sl[ii] = acc
                    suf_lens[v] = sl

            tried_pairs = set()
            for p1 in range(inst.N):
                v1 = ov[p1]
                v1_dirty = v1 in dirty
                for p2 in neighbors[p1][:6]:
                    v2 = ov[p2]
                    if v1 >= v2 or (not v1_dirty and v2 not in dirty):
                        continue
                    pair = (v1, v2)
                    if pair in tried_pairs:
                        continue
                    tried_pairs.add(pair)

                    r1 = routes[v1]
                    r2 = routes[v2]
                    if not r1 or not r2 or metas[v1] is None or metas[v2] is None:
                        continue
                    k1, k2 = len(r1), len(r2)
                    cap1, cap2 = inst.cap_l[v1], inst.cap_l[v2]
                    old_sum = route_costs[v1] + route_costs[v2]

                    pl1 = metas[v1][1]
                    pl2 = metas[v2][1]
                    sl1 = suf_lens[v1]
                    sl2 = suf_lens[v2]
                    # Terminal adjustment when tail of r2 goes to v1 and tail of r1 goes to v2
                    adj_2to1 = dist_pt_l[r2[-1]][v1] - dist_pt_l[r2[-1]][v2]
                    adj_1to2 = dist_pt_l[r1[-1]][v2] - dist_pt_l[r1[-1]][v1]

                    best_sum = old_sum - 1e-9
                    best_split = None
                    for i in range(k1 + 1):
                        for j in range(k2 + 1):
                            if (i == 0 and j == 0) or (i == k1 and j == k2):
                                continue
                            nk1 = i + (k2 - j)
                            nk2 = j + (k1 - i)
                            if nk1 > cap1 or nk2 > cap2:
                                continue

                            # O(1) new length for nr1 = r1[:i] + r2[j:]
                            if nk1 == 0:
                                est_c1 = 0.0
                            else:
                                if i == 0:
                                    l1 = dist_op_l[r2[j]] + (sl2[j] + adj_2to1)
                                elif j == k2:
                                    l1 = pl1[i - 1] + dist_pt_l[r1[i - 1]][v1]
                                else:
                                    l1 = pl1[i - 1] + dist_pp_l[r1[i - 1]][r2[j]] + (sl2[j] + adj_2to1)
                                est_c1 = inst.route_cost_from_length(v1, nk1, l1)

                            # O(1) new length for nr2 = r2[:j] + r1[i:]
                            if nk2 == 0:
                                est_c2 = 0.0
                            else:
                                if j == 0:
                                    l2 = dist_op_l[r1[i]] + (sl1[i] + adj_1to2)
                                elif i == k1:
                                    l2 = pl2[j - 1] + dist_pt_l[r2[j - 1]][v2]
                                else:
                                    l2 = pl2[j - 1] + dist_pp_l[r2[j - 1]][r1[i]] + (sl1[i] + adj_1to2)
                                est_c2 = inst.route_cost_from_length(v2, nk2, l2)

                            if est_c1 + est_c2 >= best_sum:
                                continue

                            nr1 = r1[:i] + r2[j:]
                            nr2 = r2[:j] + r1[i:]
                            ok1, tl1 = inst.route_feasible_and_length(v1, nr1)
                            if not ok1:
                                continue
                            ok2, tl2 = inst.route_feasible_and_length(v2, nr2)
                            if not ok2:
                                continue
                            nc1 = inst.route_cost_from_length(v1, nk1, tl1)
                            nc2 = inst.route_cost_from_length(v2, nk2, tl2)
                            if nc1 + nc2 < best_sum:
                                best_sum = nc1 + nc2
                                best_split = (nr1, nc1, nr2, nc2)

                    if best_split is not None:
                        nr1, nc1, nr2, nc2 = best_split
                        routes[v1] = nr1
                        route_costs[v1] = nc1
                        routes[v2] = nr2
                        route_costs[v2] = nc2
                        for p in nr1:
                            ov[p] = v1
                        for p in nr2:
                            ov[p] = v2
                        metas[v1] = build_route_meta(inst, v1, nr1)
                        metas[v2] = build_route_meta(inst, v2, nr2)
                        # Recompute suf_lens for v1 and v2
                        for vv, nr in ((v1, nr1), (v2, nr2)):
                            kk = len(nr)
                            if kk > 0:
                                sl = [0.0] * (kk + 1)
                                acc = dist_pt_l[nr[kk - 1]][vv]
                                sl[kk - 1] = acc
                                for ii in range(kk - 2, -1, -1):
                                    acc += dist_pp_l[nr[ii]][nr[ii + 1]]
                                    sl[ii] = acc
                                suf_lens[vv] = sl
                            else:
                                suf_lens[vv] = None
                        next_dirty.add(v1)
                        next_dirty.add(v2)
                        improved_round = True

        if time.perf_counter() > deadline:
            break

        # --- 4. Intra-route re-optimization on changed routes ---
        for v in list(next_dirty):
            if len(routes[v]) >= 2:
                ok, nseq, nlen = inst.optimize_route_local(v, routes[v])
                if ok:
                    nc = inst.route_cost_from_length(v, len(nseq), nlen)
                    if nc < route_costs[v] - 1e-9:
                        routes[v] = nseq
                        route_costs[v] = nc
                        metas[v] = build_route_meta(inst, v, nseq)
                        improved_round = True

        # --- 5. Fast Route-to-Empty-Shared-Car Reassignment (with lower-bound filter) ---
        empty_shared = [s for s in range(S) if not routes[s]]
        if empty_shared:
            empty_set = set(empty_shared)
            for v1 in scan_vs:
                r1 = routes[v1]
                k1 = len(r1)
                if k1 == 0 or k1 > 6:
                    continue
                cur_c = route_costs[v1]
                # Precompute min_op among r1 for quick lower bound
                min_op = min(dist_op_l[p] for p in r1)
                # Score empty shared cars by cheap lower bound
                cand_s = []
                for s in empty_set:
                    if inst.cap_l[s] < k1:
                        continue
                    min_pt = min(dist_pt_l[p][s] for p in r1)
                    lb = inst.v_fixed_l[s] + inst.detour_rate * (min_op + min_pt) + inst.per_order * k1
                    if lb < cur_c - 1e-9:
                        cand_s.append((lb, s))
                if not cand_s:
                    continue
                cand_s.sort()
                best_s = -1
                best_seq = None
                best_c = cur_c - 1e-9
                for lb, s in cand_s[:8]:
                    if lb >= best_c:
                        break
                    ok, nseq, nlen = inst.optimize_route_exact_small(s, r1)
                    if ok:
                        nc = inst.route_cost_from_length(s, k1, nlen)
                        if nc < best_c:
                            best_c = nc
                            best_s = s
                            best_seq = nseq
                if best_s != -1:
                    routes[best_s] = best_seq
                    route_costs[best_s] = best_c
                    routes[v1] = []
                    route_costs[v1] = 0.0
                    metas[best_s] = build_route_meta(inst, best_s, best_seq)
                    metas[v1] = None
                    empty_set.remove(best_s)
                    if v1 < S:
                        empty_set.add(v1)
                    next_dirty.add(best_s)
                    next_dirty.add(v1)
                    improved_round = True

        # --- 6. Route Dissolution (dirty small routes) ---
        ov, _ = build_pos_map()
        active_vs = [v for v in scan_vs if 0 < len(routes[v]) <= 10]
        active_vs.sort(key=lambda v: -(route_costs[v] / len(routes[v])))
        for v1 in active_vs:
            r1 = routes[v1]
            if not r1:
                continue
            saved_cost = route_costs[v1]
            temp_routes = {}
            temp_costs = {}
            temp_metas = {}
            total_ins_delta = 0.0
            ok_all = True
            for p in r1:
                cand_vs = set()
                for nb in neighbors[p][:20]:
                    v2 = ov[nb]
                    if v2 != v1 and routes[v2]:
                        cand_vs.add(v2)
                for s in inst.order_shared_cands[p][:8]:
                    if s != v1 and routes[s]:
                        cand_vs.add(s)
                best_dlt = 1e18
                best_v2 = -1
                best_pos = -1
                best_nc = 0.0
                for v2 in cand_vs:
                    cur_r2 = temp_routes.get(v2, routes[v2])
                    cur_c2 = temp_costs.get(v2, route_costs[v2])
                    cur_m2 = temp_metas.get(v2, metas[v2])
                    dlt, pos, nc = best_insertion_fast(inst, v2, cur_r2, cur_m2, p, cur_c2, 1.0)
                    if dlt is not None and dlt < best_dlt:
                        best_dlt = dlt
                        best_v2 = v2
                        best_pos = pos
                        best_nc = nc
                if best_v2 == -1 or total_ins_delta + best_dlt >= saved_cost - 1e-9:
                    ok_all = False
                    break
                total_ins_delta += best_dlt
                nr2 = list(temp_routes.get(best_v2, routes[best_v2]))
                nr2.insert(best_pos, p)
                temp_routes[best_v2] = nr2
                temp_costs[best_v2] = best_nc
                temp_metas[best_v2] = build_route_meta(inst, best_v2, nr2)

            if ok_all:
                routes[v1] = []
                route_costs[v1] = 0.0
                metas[v1] = None
                next_dirty.add(v1)
                for v2, nr2 in temp_routes.items():
                    routes[v2] = nr2
                    route_costs[v2] = temp_costs[v2]
                    metas[v2] = temp_metas[v2]
                    next_dirty.add(v2)
                    for p in nr2:
                        ov[p] = v2
                improved_round = True

        # --- 7. Shared-to-Dedicated Consolidation ---
        if do_consolidate and (_round == 0 or not improved_round):
            if try_consolidate_shared_to_ded(inst, routes, route_costs):
                improved_round = True
                for v in range(V):
                    metas[v] = build_route_meta(inst, v, routes[v])
                    next_dirty.add(v)

        # --- 8. Optimal Dedicated Van Assignment ---
        old_tot = sum(route_costs)
        new_tot = assign_dedicated_vans_optimal(inst, routes, route_costs)
        for v in range(S, V):
            metas[v] = build_route_meta(inst, v, routes[v])
        if new_tot < old_tot - 1e-9:
            improved_round = True

        if not improved_round:
            break
        dirty = next_dirty if next_dirty else set(range(V))

    return assign_dedicated_vans_optimal(inst, routes, route_costs)


def destroy_solution(inst: Instance, routes: list, route_costs: list,
                     op: int, q: int, rng: random.Random) -> tuple:
    """
    Destroy operators:
    0: Shaw (spatial + temporal relatedness) removal
    1: Worst-cost removal
    2: Spatially clustered route removal
    3: Random removal
    4: Shared-focus removal (worst shared routes + nearby orders -> encourages ded consolidation)
    5: Dedicated-split removal (worst dedicated routes + nearby shared -> encourages rebalancing)
    Returns (removed_orders: list, touched_vehicles: set).
    """
    N = inst.N
    V = inst.V
    S = inst.S
    removed = set()

    if op == 0:
        seed = rng.randrange(N)
        removed.add(seed)
        rem_list = [seed]
        while len(removed) < q:
            ref = rng.choice(rem_list)
            cands = []
            for nb in inst.neighbors[ref]:
                if nb not in removed:
                    score = (
                        inst.dist_pp_l[ref][nb]
                        + 0.08 * abs(inst.ready_l[ref] - inst.ready_l[nb])
                        + 0.04 * abs(inst.due_l[ref] - inst.due_l[nb])
                    )
                    cands.append((score, nb))
            if not cands:
                p = rng.randrange(N)
                while p in removed:
                    p = rng.randrange(N)
                removed.add(p)
                rem_list.append(p)
            else:
                cands.sort()
                pick_idx = int((rng.random() ** 3.0) * len(cands))
                p = cands[pick_idx][1]
                removed.add(p)
                rem_list.append(p)

    elif op == 1:
        savings = []
        dist_op_l = inst.dist_op_l
        dist_pp_l = inst.dist_pp_l
        dist_pt_l = inst.dist_pt_l
        for v in range(V):
            r = routes[v]
            k = len(r)
            if k == 0:
                continue
            if k == 1:
                savings.append((route_costs[v], r[0]))
                continue
            dm = inst.v_dist_mult_l[v]
            om = inst.v_order_mult_l[v]
            for i in range(k):
                p = r[i]
                prev_p = r[i - 1] if i > 0 else -1
                next_p = r[i + 1] if i + 1 < k else -1
                old_seg = (dist_op_l[p] if prev_p == -1 else dist_pp_l[prev_p][p]) + (
                    dist_pt_l[p][v] if next_p == -1 else dist_pp_l[p][next_p]
                )
                new_seg = (
                    dist_op_l[next_p]
                    if prev_p == -1
                    else (dist_pt_l[prev_p][v] if next_p == -1 else dist_pp_l[prev_p][next_p])
                )
                sav = dm * (old_seg - new_seg) + om
                savings.append((sav, p))
        savings.sort(reverse=True)
        avail = [p for _, p in savings]
        while len(removed) < q and avail:
            idx = int((rng.random() ** 3.0) * len(avail))
            removed.add(avail.pop(idx))

    elif op == 2:
        active = [v for v in range(V) if routes[v]]
        if active:
            seed_v = rng.choice(active)
            centroids = {v: inst.home[routes[v]].mean(axis=0) for v in active}
            sc = centroids[seed_v]
            active.sort(key=lambda v: float(np.linalg.norm(centroids[v] - sc)))
            for v in active:
                for p in routes[v]:
                    removed.add(p)
                if len(removed) >= q:
                    break

    elif op == 3:
        removed = set(rng.sample(range(N), min(q, N)))

    elif op == 4:
        # Shared-focus removal: remove worst cost-per-order shared routes + nearby orders
        active_sh = [(route_costs[s] / len(routes[s]), s) for s in range(S) if routes[s]]
        active_sh.sort(reverse=True)
        # Randomized biased selection of worst shared routes
        avail = [s for _, s in active_sh]
        while avail and len(removed) < q:
            idx = int((rng.random() ** 2.0) * len(avail))
            s = avail.pop(idx)
            for p in routes[s]:
                removed.add(p)
                for nb in inst.neighbors[p][:2]:
                    if len(removed) < q:
                        removed.add(nb)
        while len(removed) < q:
            removed.add(rng.randrange(N))

    else:
        # Dedicated-split removal: remove 2-3 worst/random dedicated routes
        active_ded = [(route_costs[v] / len(routes[v]), v) for v in range(S, V) if routes[v]]
        active_ded.sort(reverse=True)
        avail = [v for _, v in active_ded]
        while avail and len(removed) < q:
            idx = int((rng.random() ** 2.0) * len(avail))
            v = avail.pop(idx)
            for p in routes[v]:
                removed.add(p)
        while len(removed) < q:
            removed.add(rng.randrange(N))

    touched = set()
    for v in range(V):
        if routes[v]:
            new_r = [p for p in routes[v] if p not in removed]
            if len(new_r) != len(routes[v]):
                routes[v] = new_r
                route_costs[v] = inst.route_cost(v, new_r)
                touched.add(v)

    return list(removed), touched


def enrich_pool_cross_shared(inst: Instance, pool: RoutePool, deadline: float):
    """Assign unique shared order-sets to top-5 nearby shared cars using exact Held-Karp DP."""
    S = inst.S
    seen_sets = {}
    for s in range(S):
        for key, (c, seq) in pool.shared_pool[s].items():
            prev = seen_sets.get(key)
            if prev is None or c < prev[0]:
                seen_sets[key] = (c, seq)

    terms = inst.terminal[:S]
    for key, (best_c, seq) in seen_sets.items():
        if time.perf_counter() > deadline:
            break
        k = len(seq)
        centroid = inst.home[list(seq)].mean(axis=0)
        dists = np.linalg.norm(terms - centroid[None, :], axis=1)
        cand_s = np.argpartition(dists, min(5, S - 1))[: min(5, S)]
        for s in cand_s:
            s = int(s)
            if inst.cap_l[s] < k or key in pool.shared_pool[s]:
                continue
            ok, nseq, nlen = inst.optimize_route_exact_small(s, list(seq))
            if ok:
                nc = inst.route_cost_from_length(s, k, nlen)
                if nc < best_c + 1.5:
                    pool.add_shared(s, nseq, nc)


def solve_sp_lp_and_price(inst: Instance, pool: RoutePool, deadline: float, max_rounds: int = 8):
    """
    Stabilized Dual-Guided Column Generation (Set Covering LP):
    - Solves Set Covering LP with HiGHS (nonnegative, smooth order duals pi >= 0)
    - Exponential dual smoothing to prevent oscillation
    - Shared pricing: multi-seed greedy + reduced-cost extension + exact Held-Karp
    - Dedicated pricing (using max-capacity ded_ref_v):
        (a) Multi-seed greedy extension from top high-pi and high-(pi - nn_dist) orders
        (b) Reduced-cost local search (Drop / Add / 1-1 Swap) on near-zero-RC dedicated routes
    Returns (last_lp_obj, last_pi, last_mu, lp_pos_sh, lp_pos_ded, new_sh_items, new_ded_items).
    """
    N = inst.N
    S = inst.S
    D = inst.D
    last_lp_obj = None
    pi_smooth = None
    mu_smooth = None
    last_pi_raw = None
    last_mu_raw = None
    lp_pos_sh = set()
    lp_pos_ded = set()
    new_sh_items = []
    new_ded_items = []

    for rd in range(max_rounds):
        if time.perf_counter() > deadline:
            break

        sh_cols = []
        for s in range(S):
            for cost, seq in pool.shared_pool[s].values():
                sh_cols.append((s, cost, seq))

        ded_cols = []
        if inst.ded_homogeneous:
            for var_cost, seq in pool.ded_pool.values():
                ded_cols.append((var_cost, seq))
        else:
            for d in range(D):
                for tot_cost, seq in pool.ded_per_v_pool[d].values():
                    ded_cols.append((d, tot_cost, seq))

        n_sh = len(sh_cols)
        n_ded = len(ded_cols)
        n_u = D if inst.ded_homogeneous else 0
        n_vars = n_sh + n_ded + n_u

        c = np.zeros(n_vars, dtype=np.float64)
        ub_rows = []
        ub_cols = []
        ub_vals = []

        # Set Covering order rows: -sum_{r ni p} x_r <= -1  (rows 0..N-1)
        # Vehicle / capacity rows: rows N..N+n_veh_ub-1
        for col_idx, (s, cost, seq) in enumerate(sh_cols):
            c[col_idx] = cost
            for p in seq:
                ub_rows.append(p)
                ub_cols.append(col_idx)
                ub_vals.append(-1.0)
            ub_rows.append(N + s)
            ub_cols.append(col_idx)
            ub_vals.append(1.0)

        if inst.ded_homogeneous:
            thresholds = inst.ded_cap_thresholds
            n_th = len(thresholds)
            for i, (var_cost, seq) in enumerate(ded_cols):
                col_idx = n_sh + i
                c[col_idx] = var_cost
                for p in seq:
                    ub_rows.append(p)
                    ub_cols.append(col_idx)
                    ub_vals.append(-1.0)
                k = len(seq)
                for ti, th in enumerate(thresholds):
                    if k >= th:
                        ub_rows.append(N + S + ti)
                        ub_cols.append(col_idx)
                        ub_vals.append(1.0)
            for d in range(D):
                col_idx = n_sh + n_ded + d
                c[col_idx] = inst.van_fixed[d]
                qd = inst.cap_l[S + d]
                for ti, th in enumerate(thresholds):
                    if qd >= th:
                        ub_rows.append(N + S + ti)
                        ub_cols.append(col_idx)
                        ub_vals.append(-1.0)
            n_ub = N + S + n_th
            b_ub = np.zeros(n_ub, dtype=np.float64)
            b_ub[:N] = -1.0
            b_ub[N : N + S] = 1.0
        else:
            for i, (d, tot_cost, seq) in enumerate(ded_cols):
                col_idx = n_sh + i
                c[col_idx] = tot_cost
                for p in seq:
                    ub_rows.append(p)
                    ub_cols.append(col_idx)
                    ub_vals.append(-1.0)
                ub_rows.append(N + S + d)
                ub_cols.append(col_idx)
                ub_vals.append(1.0)
            n_ub = N + S + D
            b_ub = np.ones(n_ub, dtype=np.float64)
            b_ub[:N] = -1.0

        A_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(n_ub, n_vars))

        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, 1.0), method="highs")
        if not res.success:
            break

        last_lp_obj = float(res.fun)
        all_mu = np.asarray(res.ineqlin.marginals, dtype=np.float64)
        pi_raw = -all_mu[:N]          # >= 0 (nonnegative covering duals)
        mu_raw = all_mu[N:]           # <= 0 (vehicle / capacity duals)
        last_pi_raw = pi_raw
        last_mu_raw = mu_raw
        lp_pos_sh = set()
        lp_pos_ded = set()
        x_lp = res.x
        for col_idx, (s, cost, seq) in enumerate(sh_cols):
            if x_lp[col_idx] > 1e-6:
                lp_pos_sh.add((s, frozenset(seq)))
        if inst.ded_homogeneous:
            for i, (var_cost, seq) in enumerate(ded_cols):
                if x_lp[n_sh + i] > 1e-6:
                    lp_pos_ded.add(frozenset(seq))

        # Dual smoothing (use raw duals on first round, smoothed afterwards; always check raw RC for adding)
        if pi_smooth is None:
            pi = pi_raw
            mu = mu_raw
        else:
            pi = 0.65 * pi_raw + 0.35 * pi_smooth
            mu = 0.65 * mu_raw + 0.35 * mu_smooth
        pi_smooth = pi
        mu_smooth = mu

        added = 0
        rd_rem = max(0.5, deadline - time.perf_counter())
        sh_deadline = time.perf_counter() + min(rd_rem * 0.30, 2.5)

        # 1. Dual-guided pricing for shared cars (capped to top-4 per car per round)
        for s in range(S):
            if time.perf_counter() > sh_deadline:
                break
            mu_s = mu[s]
            mu_s_raw = mu_raw[s]
            cap_s = inst.cap_l[s]
            cands = inst.shared_corridor_orders[s][:80]
            scored = []
            for p in cands:
                marg = pi[p] - inst.per_order - inst.detour_rate * (inst.dist_op_l[p] + inst.dist_pt_l[p][s] - inst.c_ot[s])
                scored.append((marg, p))
            scored.sort(reverse=True)
            top_seeds = [p for _, p in scored[:8]]
            car_best = {}  # frozenset -> (raw_rc, cost, seq)

            for seed in top_seeds:
                seq = [seed]
                ok, cur_len = inst.route_feasible_and_length(s, seq)
                if not ok:
                    continue
                cur_cost = inst.route_cost_from_length(s, 1, cur_len)
                cur_rc = cur_cost - pi[seed] - mu_s
                raw_rc = cur_cost - pi_raw[seed] - mu_s_raw
                if raw_rc < -0.005:
                    kset = frozenset(seq)
                    if kset not in car_best or raw_rc < car_best[kset][0]:
                        car_best[kset] = (raw_rc, cur_cost, tuple(seq))

                in_seq = {seed}
                meta = build_route_meta(inst, s, seq)
                while len(seq) < cap_s:
                    best_p = -1
                    best_new_seq = None
                    best_new_cost = 0.0
                    best_rc = cur_rc - 1e-4

                    ext_cands = set()
                    for u in seq:
                        for nb in inst.neighbors[u][:10]:
                            if nb not in in_seq:
                                ext_cands.add(nb)
                    for _, cp in scored[:12]:
                        if cp not in in_seq:
                            ext_cands.add(cp)

                    for p in ext_cands:
                        dlt, pos, nc = best_insertion_fast(inst, s, seq, meta, p, cur_cost, 1.0)
                        if dlt is not None:
                            nrc = cur_rc + dlt - pi[p]
                            if nrc < best_rc:
                                best_rc = nrc
                                best_p = p
                                best_new_seq = seq[:pos] + [p] + seq[pos:]
                                best_new_cost = nc

                    if best_p == -1:
                        break
                    ok2, opt_seq, opt_len = inst.optimize_route_exact_small(s, best_new_seq)
                    if ok2:
                        seq = opt_seq
                        cur_cost = inst.route_cost_from_length(s, len(seq), opt_len)
                    else:
                        seq = best_new_seq
                        cur_cost = best_new_cost
                    meta = build_route_meta(inst, s, seq)
                    in_seq.add(best_p)
                    cur_rc = cur_cost - sum(pi[x] for x in seq) - mu_s
                    raw_rc = cur_cost - sum(pi_raw[x] for x in seq) - mu_s_raw
                    if raw_rc < -0.005:
                        kset = frozenset(seq)
                        if kset not in car_best or raw_rc < car_best[kset][0]:
                            car_best[kset] = (raw_rc, cur_cost, tuple(seq))

            if car_best:
                top_car = sorted(car_best.values(), key=lambda x: x[0])[:4]
                for _, c_val, s_seq in top_car:
                    if pool.add_shared(s, list(s_seq), c_val):
                        new_sh_items.append((s, c_val, s_seq))
                        added += 1

        # 2. Dual-guided pricing for dedicated vans (homogeneous)
        if inst.ded_homogeneous and time.perf_counter() < deadline:
            v_ref = inst.ded_ref_v
            v_ref_fixed = inst.v_fixed_l[v_ref]
            max_cap = inst.ded_max_cap
            thresholds = inst.ded_cap_thresholds
            lam_cum = [0.0] * (max_cap + 1)
            lam_cum_raw = [0.0] * (max_cap + 1)
            for k in range(1, max_cap + 1):
                lam_cum[k] = sum(mu[S + ti] for ti, th in enumerate(thresholds) if k >= th)
                lam_cum_raw[k] = sum(mu_raw[S + ti] for ti, th in enumerate(thresholds) if k >= th)

            ded_added_rd = 0
            # (a) Multi-seed greedy extension from top high-pi and high-(pi - van_factor*nn) orders
            seed_set = []
            seen_seeds = set()
            for p in np.argsort(-pi)[:90]:
                p = int(p)
                if p not in seen_seeds:
                    seen_seeds.add(p)
                    seed_set.append(p)
            net_score = pi - inst.van_factor * inst.min_nn_dist
            for p in np.argsort(-net_score)[:60]:
                p = int(p)
                if p not in seen_seeds:
                    seen_seeds.add(p)
                    seed_set.append(p)

            seed_dl = time.perf_counter() + max(0.4, (deadline - time.perf_counter()) * 0.45)
            for seed in seed_set:
                if time.perf_counter() > seed_dl or ded_added_rd >= 350:
                    break
                seq = [seed]
                ok, cur_len = inst.route_feasible_and_length(v_ref, seq)
                if not ok:
                    continue
                cur_var_cost = inst.van_factor * cur_len
                cur_tot_cost = v_ref_fixed + cur_var_cost
                cur_pi_raw_sum = pi_raw[seed]
                in_seq = {seed}
                meta = build_route_meta(inst, v_ref, seq)

                while len(seq) < max_cap:
                    best_p = -1
                    best_pos = -1
                    best_nc = 0.0
                    best_gain = -1e18
                    k_next = len(seq) + 1
                    lam_diff = lam_cum[k_next] - lam_cum[len(seq)]

                    ext_cands = set()
                    scan_nodes = seq[-8:] if len(seq) > 8 else seq
                    for u in scan_nodes:
                        for nb in inst.neighbors[u][:14]:
                            if nb not in in_seq:
                                ext_cands.add(nb)
                    if len(seq) > 8:
                        for u in seq[:4]:
                            for nb in inst.neighbors[u][:10]:
                                if nb not in in_seq:
                                    ext_cands.add(nb)
                    if len(ext_cands) < 12:
                        for nb in inst.neighbors[seed][:24]:
                            if nb not in in_seq:
                                ext_cands.add(nb)

                    for p in ext_cands:
                        dlt, pos, nc = best_insertion_fast(inst, v_ref, seq, meta, p, cur_tot_cost, 1.0)
                        if dlt is not None:
                            gain = pi[p] - dlt + lam_diff
                            if gain > best_gain:
                                best_gain = gain
                                best_p = p
                                best_pos = pos
                                best_nc = nc

                    if best_p == -1 or (len(seq) >= 6 and best_gain < -0.40):
                        break
                    seq.insert(best_pos, best_p)
                    in_seq.add(best_p)
                    cur_tot_cost = best_nc
                    cur_var_cost = cur_tot_cost - v_ref_fixed
                    cur_pi_raw_sum += pi_raw[best_p]
                    meta = build_route_meta(inst, v_ref, seq)

                    rc_r = cur_var_cost - cur_pi_raw_sum - lam_cum_raw[len(seq)]
                    if rc_r < -0.005:
                        ok2, opt_seq, opt_len = inst.optimize_route_local(v_ref, seq)
                        if ok2:
                            seq = opt_seq
                            cur_var_cost = inst.van_factor * opt_len
                            cur_tot_cost = v_ref_fixed + cur_var_cost
                            meta = build_route_meta(inst, v_ref, seq)
                        if pool.add_ded(v_ref, seq, cur_tot_cost):
                            new_ded_items.append((cur_var_cost, tuple(seq)))
                            added += 1
                            ded_added_rd += 1

            # (b) Reduced-cost local search (Drop / Add / 1-1 Swap) on best existing dedicated routes
            ded_rcs = []
            for var_cost, seq in ded_cols:
                rc_r = var_cost - sum(pi_raw[p] for p in seq) - lam_cum_raw[len(seq)]
                ded_rcs.append((rc_r, var_cost, seq))
            ded_rcs.sort(key=lambda x: x[0])

            for base_rc, base_vc, base_seq in ded_rcs[:80]:
                if time.perf_counter() > deadline or ded_added_rd >= 700:
                    break
                seq = list(base_seq)
                in_seq = set(seq)
                cur_tot = v_ref_fixed + base_vc
                cur_rc = base_rc

                for _step in range(6):
                    improved_rc = False
                    k = len(seq)
                    meta = build_route_meta(inst, v_ref, seq)

                    # Try dropping one order
                    if k > 1:
                        lam_drop = lam_cum_raw[k - 1] - lam_cum_raw[k]
                        best_di = -1
                        best_new_rc = cur_rc - 1e-4
                        best_new_tot = cur_tot
                        for idx in range(k):
                            p = seq[idx]
                            nr = seq[:idx] + seq[idx + 1 :]
                            ntot = inst.route_cost(v_ref, nr)
                            nrc = cur_rc + (ntot - cur_tot) + pi_raw[p] - lam_drop
                            if nrc < best_new_rc:
                                best_new_rc = nrc
                                best_di = idx
                                best_new_tot = ntot
                        if best_di != -1:
                            in_seq.remove(seq[best_di])
                            seq.pop(best_di)
                            cur_tot = best_new_tot
                            cur_rc = best_new_rc
                            improved_rc = True
                            if cur_rc < -0.005:
                                ok2, oseq, olen = inst.optimize_route_local(v_ref, seq)
                                if ok2:
                                    seq = oseq
                                    cur_tot = inst.route_cost_from_length(v_ref, len(seq), olen)
                                    cur_rc = (cur_tot - v_ref_fixed) - sum(pi_raw[x] for x in seq) - lam_cum_raw[len(seq)]
                                if pool.add_ded(v_ref, seq, cur_tot):
                                    new_ded_items.append((cur_tot - v_ref_fixed, tuple(seq)))
                                    added += 1
                                    ded_added_rd += 1
                            continue

                    # Try adding one nearby order
                    if k < max_cap:
                        lam_add = lam_cum_raw[k + 1] - lam_cum_raw[k]
                        cands = set()
                        for u in seq:
                            for nb in inst.neighbors[u][:8]:
                                if nb not in in_seq:
                                    cands.add(nb)
                        best_ap = -1
                        best_apos = -1
                        best_new_rc = cur_rc - 1e-4
                        best_new_tot = cur_tot
                        for p in cands:
                            dlt, pos, nc = best_insertion_fast(inst, v_ref, seq, meta, p, cur_tot, 1.0)
                            if dlt is not None:
                                nrc = cur_rc + dlt - pi_raw[p] - lam_add
                                if nrc < best_new_rc:
                                    best_new_rc = nrc
                                    best_ap = p
                                    best_apos = pos
                                    best_new_tot = nc
                        if best_ap != -1:
                            seq.insert(best_apos, best_ap)
                            in_seq.add(best_ap)
                            cur_tot = best_new_tot
                            cur_rc = best_new_rc
                            improved_rc = True
                            if cur_rc < -0.005:
                                ok2, oseq, olen = inst.optimize_route_local(v_ref, seq)
                                if ok2:
                                    seq = oseq
                                    cur_tot = inst.route_cost_from_length(v_ref, len(seq), olen)
                                    cur_rc = (cur_tot - v_ref_fixed) - sum(pi_raw[x] for x in seq) - lam_cum_raw[len(seq)]
                                if pool.add_ded(v_ref, seq, cur_tot):
                                    new_ded_items.append((cur_tot - v_ref_fixed, tuple(seq)))
                                    added += 1
                                    ded_added_rd += 1
                            continue

                    # Try 1-1 Swap (drop u in seq, insert nearby p not in seq) - critical for full-cap routes!
                    if k >= 2:
                        best_swap = None
                        best_new_rc = cur_rc - 1e-4
                        for idx in range(k):
                            u = seq[idx]
                            nr = seq[:idx] + seq[idx + 1 :]
                            ntot = inst.route_cost(v_ref, nr)
                            nmeta = build_route_meta(inst, v_ref, nr)
                            base_drop_rc = cur_rc + (ntot - cur_tot) + pi_raw[u]
                            for p in inst.neighbors[u][:10]:
                                if p in in_seq:
                                    continue
                                dlt, pos, nc = best_insertion_fast(inst, v_ref, nr, nmeta, p, ntot, 1.0)
                                if dlt is not None:
                                    nrc = base_drop_rc + dlt - pi_raw[p]
                                    if nrc < best_new_rc:
                                        best_new_rc = nrc
                                        best_swap = (idx, u, p, pos, nc)
                        if best_swap is not None:
                            idx, u, p, pos, nc = best_swap
                            in_seq.remove(u)
                            seq = seq[:idx] + seq[idx + 1 :]
                            seq.insert(pos, p)
                            in_seq.add(p)
                            cur_tot = nc
                            cur_rc = best_new_rc
                            improved_rc = True
                            if cur_rc < -0.005:
                                ok2, oseq, olen = inst.optimize_route_local(v_ref, seq)
                                if ok2:
                                    seq = oseq
                                    cur_tot = inst.route_cost_from_length(v_ref, len(seq), olen)
                                    cur_rc = (cur_tot - v_ref_fixed) - sum(pi_raw[x] for x in seq) - lam_cum_raw[len(seq)]
                                if pool.add_ded(v_ref, seq, cur_tot):
                                    new_ded_items.append((cur_tot - v_ref_fixed, tuple(seq)))
                                    added += 1
                                    ded_added_rd += 1
                            continue

                    if not improved_rc:
                        break

        if added == 0:
            break

    return last_lp_obj, last_pi_raw, last_mu_raw, lp_pos_sh, lp_pos_ded, new_sh_items, new_ded_items


def solve_set_partitioning_mip(inst: Instance, pool: RoutePool, time_limit: float,
                               keep_routes: list = None, pi_hint=None, mu_hint=None,
                               lp_pos_sh: set = None, lp_pos_ded: set = None,
                               max_cols: int = 6000, backend: str = "auto") -> tuple:
    """
    Solve the Set Covering MIP over the RoutePool using HiGHS (scipy.optimize.milp) or Gurobi.
    If pool exceeds max_cols, filters to keep incumbent + LP-positive + lowest-reduced-cost columns.
    Returns (success: bool, routes: list, route_costs: list, obj: float).
    """
    N = inst.N
    S = inst.S
    D = inst.D
    V = inst.V

    # Always preserve incumbent routes (priority 1) and LP-positive basis routes (priority 2)
    lp_sh_keys = set(lp_pos_sh) if lp_pos_sh else set()
    lp_ded_keys = set(lp_pos_ded) if lp_pos_ded else set()
    inc_sh_keys = set()
    inc_ded_keys = set()
    if keep_routes is not None:
        for s in range(S):
            if keep_routes[s]:
                inc_sh_keys.add((s, frozenset(keep_routes[s])))
        for v in range(S, V):
            if keep_routes[v]:
                inc_ded_keys.add(frozenset(keep_routes[v]))

    sh_cols = []
    for s in range(S):
        for key, (cost, seq) in pool.shared_pool[s].items():
            sk = (s, key)
            prio = 2 if sk in inc_sh_keys else (1 if sk in lp_sh_keys else 0)
            sh_cols.append((s, cost, seq, prio))

    ded_cols = []
    if inst.ded_homogeneous:
        for key, (var_cost, seq) in pool.ded_pool.items():
            prio = 2 if key in inc_ded_keys else (1 if key in lp_ded_keys else 0)
            ded_cols.append((var_cost, seq, prio))
    else:
        for d in range(D):
            for key, (tot_cost, seq) in pool.ded_per_v_pool[d].items():
                prio = 2 if key in inc_ded_keys else (1 if key in lp_ded_keys else 0)
                ded_cols.append((d, tot_cost, seq, prio))

    # Column filtering if pool exceeds max_cols (order-balanced: incumbent + LP-positive + best-per-order + lowest RC)
    if len(sh_cols) + len(ded_cols) > max_cols and pi_hint is not None and mu_hint is not None:
        max_sh = int(max_cols * 0.35)
        max_ded = max_cols - max_sh

        # Compute reduced costs for all columns
        sh_rcs = []
        for idx, item in enumerate(sh_cols):
            s, cost, seq, prio = item
            rc = cost - sum(pi_hint[p] for p in seq) - mu_hint[s]
            sh_rcs.append((rc, idx))

        ded_rcs = []
        if inst.ded_homogeneous:
            thresholds = inst.ded_cap_thresholds
            lam_cum = [0.0] * (inst.ded_max_cap + 1)
            for k in range(1, inst.ded_max_cap + 1):
                lam_cum[k] = sum(mu_hint[S + ti] for ti, th in enumerate(thresholds) if k >= th)
            for idx, item in enumerate(ded_cols):
                var_cost, seq, prio = item
                rc = var_cost - sum(pi_hint[p] for p in seq) - lam_cum[len(seq)]
                ded_rcs.append((rc, idx))
        else:
            for idx, item in enumerate(ded_cols):
                d, tot_cost, seq, prio = item
                rc = tot_cost - sum(pi_hint[p] for p in seq) - mu_hint[S + d]
                ded_rcs.append((rc, idx))

        # Promote best non-incumbent covering column for each order so no order is locked
        best_alt_ded = [(-1, 1e18)] * N
        for rc, idx in ded_rcs:
            item = ded_cols[idx]
            if item[-1] < 2:
                seq = item[1]
                for p in seq:
                    if rc < best_alt_ded[p][1]:
                        best_alt_ded[p] = (idx, rc)
        promo_ded = {idx for idx, _ in best_alt_ded if idx != -1}

        if len(sh_cols) > max_sh:
            scored_sh = []
            for rc, idx in sh_rcs:
                item = sh_cols[idx]
                prio = item[3]
                key_rc = -2e9 if prio == 2 else (-1e9 if prio == 1 else rc)
                scored_sh.append((key_rc, item))
            scored_sh.sort(key=lambda x: x[0])
            sh_cols = [item for _, item in scored_sh[:max_sh]]

        if len(ded_cols) > max_ded:
            scored_ded = []
            for rc, idx in ded_rcs:
                item = ded_cols[idx]
                prio = item[-1]
                if prio == 2:
                    key_rc = -2e9
                elif prio == 1:
                    key_rc = -1e9
                elif idx in promo_ded:
                    key_rc = -1e6 + rc
                else:
                    key_rc = rc
                scored_ded.append((key_rc, item))
            scored_ded.sort(key=lambda x: x[0])
            ded_cols = [item for _, item in scored_ded[:max_ded]]
    elif len(sh_cols) + len(ded_cols) > max_cols:
        max_sh = int(max_cols * 0.35)
        max_ded = max_cols - max_sh
        if len(sh_cols) > max_sh:
            sh_cols.sort(key=lambda item: (-item[3], item[1] / len(item[2])))
            sh_cols = sh_cols[:max_sh]
        if len(ded_cols) > max_ded:
            ded_cols.sort(key=lambda item: (-item[-1], item[0] / len(item[1])))
            ded_cols = ded_cols[:max_ded]

    n_sh = len(sh_cols)
    n_ded = len(ded_cols)
    n_u = D if inst.ded_homogeneous else 0
    n_vars = n_sh + n_ded + n_u
    if n_vars == 0:
        return False, None, None, 1e18

    # Gurobi path (with MIPStart) when requested or auto and fits within restricted license (<= 1995 vars & constrs)
    n_rows_est = N + S + (len(inst.ded_cap_thresholds) if inst.ded_homogeneous else D)
    x = None
    use_gurobi = (backend == "gurobi" or backend == "auto") and n_vars <= 1995 and n_rows_est <= 1995
    if use_gurobi:
        try:
            import gurobipy as gp

            m = gp.Model("sp_mip")
            m.setParam("OutputFlag", 0)
            m.setParam("Threads", 2)
            m.setParam("TimeLimit", max(2.0, float(time_limit)))
            m.setParam("MIPGap", 1e-4)
            m.setParam("MIPFocus", 1)

            c_vec = np.zeros(n_vars, dtype=np.float64)
            for col_idx, (s, cost, seq, _) in enumerate(sh_cols):
                c_vec[col_idx] = cost
            if inst.ded_homogeneous:
                for i, (var_cost, seq, _) in enumerate(ded_cols):
                    c_vec[n_sh + i] = var_cost
                for d in range(D):
                    c_vec[n_sh + n_ded + d] = inst.van_fixed[d]
            else:
                for i, (d, tot_cost, seq, _) in enumerate(ded_cols):
                    c_vec[n_sh + i] = tot_cost

            gvars = m.addMVar(n_vars, vtype=gp.GRB.BINARY, obj=c_vec)

            # Build sparse constraints
            order_exprs = [[] for _ in range(N)]
            sh_exprs = [[] for _ in range(S)]
            for col_idx, (s, cost, seq, _) in enumerate(sh_cols):
                for p in seq:
                    order_exprs[p].append(col_idx)
                sh_exprs[s].append(col_idx)

            if inst.ded_homogeneous:
                thresholds = inst.ded_cap_thresholds
                th_pos = [[] for _ in range(len(thresholds))]
                th_neg = [[] for _ in range(len(thresholds))]
                for i, (var_cost, seq, _) in enumerate(ded_cols):
                    col_idx = n_sh + i
                    for p in seq:
                        order_exprs[p].append(col_idx)
                    k = len(seq)
                    for ti, th in enumerate(thresholds):
                        if k >= th:
                            th_pos[ti].append(col_idx)
                for d in range(D):
                    col_idx = n_sh + n_ded + d
                    qd = inst.cap_l[S + d]
                    for ti, th in enumerate(thresholds):
                        if qd >= th:
                            th_neg[ti].append(col_idx)

                for p in range(N):
                    if order_exprs[p]:
                        m.addConstr(gvars[order_exprs[p]].sum() >= 1.0)
                for s in range(S):
                    if sh_exprs[s]:
                        m.addConstr(gvars[sh_exprs[s]].sum() <= 1.0)
                for ti in range(len(thresholds)):
                    if th_pos[ti] or th_neg[ti]:
                        lhs = gvars[th_pos[ti]].sum() if th_pos[ti] else 0.0
                        rhs = gvars[th_neg[ti]].sum() if th_neg[ti] else 0.0
                        m.addConstr(lhs - rhs <= 0.0)
            else:
                ded_exprs = [[] for _ in range(D)]
                for i, (d, tot_cost, seq, _) in enumerate(ded_cols):
                    col_idx = n_sh + i
                    for p in seq:
                        order_exprs[p].append(col_idx)
                    ded_exprs[d].append(col_idx)
                for p in range(N):
                    if order_exprs[p]:
                        m.addConstr(gvars[order_exprs[p]].sum() >= 1.0)
                for s in range(S):
                    if sh_exprs[s]:
                        m.addConstr(gvars[sh_exprs[s]].sum() <= 1.0)
                for d in range(D):
                    if ded_exprs[d]:
                        m.addConstr(gvars[ded_exprs[d]].sum() <= 1.0)

            # Set MIPStart from keep_routes
            if keep_routes is not None:
                start_vec = np.zeros(n_vars, dtype=np.float64)
                inc_sh_only = {(s, frozenset(keep_routes[s])) for s in range(S) if keep_routes[s]}
                inc_ded_only = {frozenset(keep_routes[v]) for v in range(S, V) if keep_routes[v]}
                for col_idx, (s, cost, seq, _) in enumerate(sh_cols):
                    if (s, frozenset(seq)) in inc_sh_only:
                        start_vec[col_idx] = 1.0
                if inst.ded_homogeneous:
                    for i, (var_cost, seq, _) in enumerate(ded_cols):
                        if frozenset(seq) in inc_ded_only:
                            start_vec[n_sh + i] = 1.0
                    for d in range(D):
                        if keep_routes[S + d]:
                            start_vec[n_sh + n_ded + d] = 1.0
                gvars.Start = start_vec

            m.optimize()
            if m.SolCount > 0:
                x = np.asarray(gvars.X, dtype=np.float64)
        except Exception:
            x = None

    if x is None:
        c = np.zeros(n_vars, dtype=np.float64)
        rows = []
        cols = []
        vals = []

        for col_idx, (s, cost, seq, _) in enumerate(sh_cols):
            c[col_idx] = cost
            for p in seq:
                rows.append(p)
                cols.append(col_idx)
                vals.append(1.0)
            rows.append(N + s)
            cols.append(col_idx)
            vals.append(1.0)

        if inst.ded_homogeneous:
            thresholds = inst.ded_cap_thresholds
            n_th = len(thresholds)
            for i, (var_cost, seq, _) in enumerate(ded_cols):
                col_idx = n_sh + i
                c[col_idx] = var_cost
                for p in seq:
                    rows.append(p)
                    cols.append(col_idx)
                    vals.append(1.0)
                k = len(seq)
                for ti, th in enumerate(thresholds):
                    if k >= th:
                        rows.append(N + S + ti)
                        cols.append(col_idx)
                        vals.append(1.0)
            for d in range(D):
                col_idx = n_sh + n_ded + d
                c[col_idx] = inst.van_fixed[d]
                qd = inst.cap_l[S + d]
                for ti, th in enumerate(thresholds):
                    if qd >= th:
                        rows.append(N + S + ti)
                        cols.append(col_idx)
                        vals.append(-1.0)

            n_rows = N + S + n_th
            lb = np.full(n_rows, -np.inf, dtype=np.float64)
            ub = np.zeros(n_rows, dtype=np.float64)
            lb[:N] = 1.0
            ub[:N] = np.inf
            ub[N : N + S] = 1.0
            ub[N + S :] = 0.0
        else:
            for i, (d, tot_cost, seq, _) in enumerate(ded_cols):
                col_idx = n_sh + i
                c[col_idx] = tot_cost
                for p in seq:
                    rows.append(p)
                    cols.append(col_idx)
                    vals.append(1.0)
                rows.append(N + S + d)
                cols.append(col_idx)
                vals.append(1.0)

            n_rows = N + S + D
            lb = np.full(n_rows, -np.inf, dtype=np.float64)
            ub = np.ones(n_rows, dtype=np.float64)
            lb[:N] = 1.0
            ub[:N] = np.inf

        A = csc_matrix((vals, (rows, cols)), shape=(n_rows, n_vars))
        integrality = np.ones(n_vars, dtype=np.int8)
        bounds = Bounds(0.0, 1.0)
        constraint = LinearConstraint(A, lb, ub)

        res = milp(
            c=c,
            integrality=integrality,
            bounds=bounds,
            constraints=constraint,
            options={"time_limit": max(2.0, float(time_limit)), "disp": False, "mip_rel_gap": 1e-5},
        )

        if res.x is None:
            return False, None, None, 1e18
        x = res.x
    routes = [[] for _ in range(V)]
    route_costs = [0.0] * V

    for col_idx, (s, cost, seq, _) in enumerate(sh_cols):
        if x[col_idx] > 0.5:
            routes[s] = list(seq)
            route_costs[s] = inst.route_cost(s, routes[s])

    if inst.ded_homogeneous:
        chosen_ded_routes = []
        for i, (var_cost, seq, _) in enumerate(ded_cols):
            if x[n_sh + i] > 0.5:
                chosen_ded_routes.append(list(seq))
        chosen_vans = []
        for d in range(D):
            if x[n_sh + n_ded + d] > 0.5:
                chosen_vans.append(S + d)
        chosen_ded_routes.sort(key=lambda r: -len(r))
        chosen_vans.sort(key=lambda v: -inst.cap_l[v])
        if len(chosen_ded_routes) > len(chosen_vans):
            return False, None, None, 1e18
        for seq, v in zip(chosen_ded_routes, chosen_vans):
            routes[v] = seq
            route_costs[v] = inst.route_cost(v, seq)
        assign_dedicated_vans_optimal(inst, routes, route_costs)
    else:
        for i, (d, tot_cost, seq, _) in enumerate(ded_cols):
            if x[n_sh + i] > 0.5:
                v = S + d
                routes[v] = list(seq)
                route_costs[v] = inst.route_cost(v, routes[v])

    # Deduplicate any order covered >1 time in Set Covering solution
    # Removing an order from a route always preserves feasibility and reduces cost (triangle inequality)
    order_vs = [[] for _ in range(N)]
    for v in range(V):
        for p in routes[v]:
            order_vs[p].append(v)

    touched_dedup = set()
    for p in range(N):
        vs = order_vs[p]
        while len(vs) > 1:
            best_v = -1
            best_sav = -1e18
            best_nr = None
            best_nc = 0.0
            for v in vs:
                r = routes[v]
                idx = r.index(p)
                nr = r[:idx] + r[idx + 1 :]
                nc = inst.route_cost(v, nr)
                sav = route_costs[v] - nc
                if sav > best_sav:
                    best_sav = sav
                    best_v = v
                    best_nr = nr
                    best_nc = nc
            routes[best_v] = best_nr
            route_costs[best_v] = best_nc
            touched_dedup.add(best_v)
            vs.remove(best_v)

    for v in touched_dedup:
        if len(routes[v]) >= 2:
            ok_o, nseq, nlen = inst.optimize_route_local(v, routes[v])
            if ok_o:
                routes[v] = nseq
                route_costs[v] = inst.route_cost_from_length(v, len(nseq), nlen)

    if inst.ded_homogeneous:
        assign_dedicated_vans_optimal(inst, routes, route_costs)

    obj = sum(route_costs)
    return True, routes, route_costs, obj


def _worker_multistart(args):
    """Worker function for parallel Phase 1 multi-start construction."""
    inst, configs, seed_base, deadline = args
    rng = random.Random(seed_base)
    pool = RoutePool(inst)
    best_routes = None
    best_costs = None
    best_obj = 1e18

    for idx, (k_sh, rk, fs, ns, order_mode) in enumerate(configs):
        if time.perf_counter() > deadline and best_routes is not None:
            break
        routes = [[] for _ in range(inst.V)]
        rcosts = [0.0] * inst.V
        if order_mode == "random":
            orders = list(range(inst.N))
            rng.shuffle(orders)
        elif order_mode == "due":
            orders = sorted(range(inst.N), key=lambda p: inst.due_l[p] + rng.uniform(-2.0, 2.0))
        else:
            offset = rng.uniform(-math.pi, math.pi)
            orders = sorted(range(inst.N), key=lambda p: (inst.polar_angle[p] + offset) % (2.0 * math.pi))

        allowed_sh = set(inst.shared_rank[:k_sh]) if k_sh < inst.S else None
        ok, _ = repair_regret(inst, routes, rcosts, orders, rng, regret_k=rk, fixed_scale=fs, noise=ns,
                              allowed_shared=allowed_sh)
        if not ok:
            continue
        obj = local_search(inst, routes, rcosts, max_rounds=25, deadline=deadline + 2.0,
                           do_2opt_star=True, do_consolidate=True)
        pool.harvest_solution(routes, rcosts)
        if obj < best_obj:
            best_obj = obj
            best_routes = [list(r) for r in routes]
            best_costs = list(rcosts)

    sh_items, ded_items = pool.export_items()
    return best_obj, best_routes, best_costs, sh_items, ded_items


def _worker_alns(args):
    """Worker function for parallel ALNS cycle."""
    inst, init_routes, init_costs, init_obj, seed, duration, top_sh_set = args
    rng = random.Random(seed)
    pool = RoutePool(inst)

    best_routes = [list(r) for r in init_routes]
    best_costs = list(init_costs)
    best_obj = init_obj

    cur_routes = [list(r) for r in init_routes]
    cur_costs = list(init_costs)
    cur_obj = init_obj

    n_destroy = 6
    n_repair = 5
    w_destroy = [1.0] * n_destroy
    w_repair = [1.0] * n_repair

    T_start = max(0.8, best_obj * 0.005)
    T_end = 0.015
    alns_t0 = time.perf_counter()
    deadline = alns_t0 + duration
    alns_iter = 0

    while time.perf_counter() < deadline:
        alns_iter += 1
        frac = min(1.0, (time.perf_counter() - alns_t0) / max(1.0, duration))
        temp = T_start * ((T_end / T_start) ** frac)

        d_op = rng.choices(range(n_destroy), weights=w_destroy, k=1)[0]
        r_op = rng.choices(range(n_repair), weights=w_repair, k=1)[0]
        q = rng.randint(15, 58)

        cand_routes = [list(r) for r in cur_routes]
        cand_costs = list(cur_costs)
        removed, touched_d = destroy_solution(inst, cand_routes, cand_costs, d_op, q, rng)

        if r_op == 0:
            ok, touched_r = repair_regret(inst, cand_routes, cand_costs, removed, rng,
                                          regret_k=2, fixed_scale=1.0, noise=0.04)
        elif r_op == 1:
            ok, touched_r = repair_regret(inst, cand_routes, cand_costs, removed, rng,
                                          regret_k=2, fixed_scale=0.18, noise=0.06)
        elif r_op == 2:
            ok, touched_r = repair_regret(inst, cand_routes, cand_costs, removed, rng,
                                          regret_k=3, fixed_scale=0.35, noise=0.05)
        elif r_op == 3:
            ok, touched_r = repair_regret(inst, cand_routes, cand_costs, removed, rng,
                                          regret_k=1, fixed_scale=0.15, noise=0.08)
        else:
            ok, touched_r = repair_regret(inst, cand_routes, cand_costs, removed, rng,
                                          regret_k=2, fixed_scale=0.15, noise=0.05,
                                          allowed_shared=top_sh_set)

        if not ok:
            continue

        dirty = touched_d | touched_r
        cand_obj = local_search(inst, cand_routes, cand_costs, max_rounds=6, deadline=deadline,
                                do_2opt_star=True, do_consolidate=(alns_iter % 4 == 0),
                                dirty_vs=dirty)
        pool.harvest_solution(cand_routes, cand_costs)

        delta = cand_obj - cur_obj
        if cand_obj < best_obj - 1e-6:
            # Extra polish on new best
            cand_obj = local_search(inst, cand_routes, cand_costs, max_rounds=15, deadline=deadline,
                                    do_2opt_star=True, do_consolidate=True)
            pool.harvest_solution(cand_routes, cand_costs)
            best_obj = cand_obj
            best_routes = [list(r) for r in cand_routes]
            best_costs = list(cand_costs)
            cur_routes = cand_routes
            cur_costs = cand_costs
            cur_obj = cand_obj
            w_destroy[d_op] += 0.6
            w_repair[r_op] += 0.6
        elif delta < 0:
            cur_routes = cand_routes
            cur_costs = cand_costs
            cur_obj = cand_obj
            w_destroy[d_op] += 0.25
            w_repair[r_op] += 0.25
        elif rng.random() < math.exp(-delta / max(temp, 1e-9)):
            cur_routes = cand_routes
            cur_costs = cand_costs
            cur_obj = cand_obj
            w_destroy[d_op] += 0.05
            w_repair[r_op] += 0.05

        if alns_iter % 25 == 0:
            w_destroy = [max(0.5, 0.9 * w + 0.1) for w in w_destroy]
            w_repair = [max(0.5, 0.9 * w + 0.1) for w in w_repair]

    sh_items, ded_items = pool.export_items()
    return best_obj, best_routes, best_costs, sh_items, ded_items, alns_iter


def verify_solution(inst: Instance, routes: list) -> tuple:
    """Independent full verification of all problem constraints and exact objective."""
    seen = [False] * inst.N
    total_obj = 0.0
    used_shared = 0
    used_ded = 0
    orders_shared = 0
    orders_ded = 0

    for v in range(inst.V):
        seq = routes[v]
        k = len(seq)
        if k == 0:
            continue
        if k > inst.cap_l[v]:
            return False, 0.0, f"Vehicle {v} exceeds capacity: {k} > {inst.cap_l[v]}"
        if len(set(seq)) != k:
            return False, 0.0, f"Vehicle {v} has duplicate orders"
        for p in seq:
            if p < 0 or p >= inst.N:
                return False, 0.0, f"Invalid order {p}"
            if seen[p]:
                return False, 0.0, f"Order {p} covered more than once"
            seen[p] = True

        t0 = max(inst.early_l[v], max(inst.ready_l[p] for p in seq))
        t = t0 + inst.dist_op_l[seq[0]] + inst.handling
        if t > inst.due_l[seq[0]] + 1e-9:
            return False, 0.0, f"Vehicle {v} violates due at first order {seq[0]}: {t} > {inst.due_l[seq[0]]}"
        length = inst.dist_op_l[seq[0]]
        for i in range(1, k):
            d = inst.dist_pp_l[seq[i - 1]][seq[i]]
            length += d
            t += d + inst.handling
            if t > inst.due_l[seq[i]] + 1e-9:
                return False, 0.0, f"Vehicle {v} violates due at order {seq[i]}: {t} > {inst.due_l[seq[i]]}"
        d_end = inst.dist_pt_l[seq[-1]][v]
        length += d_end
        t += d_end + inst.handling
        if t > inst.end_l[v] + 1e-9:
            return False, 0.0, f"Vehicle {v} violates end deadline: {t} > {inst.end_l[v]}"

        if v < inst.S:
            used_shared += 1
            orders_shared += k
            c_rv = inst.c_so[v] + length
            cost = inst.detour_rate * (c_rv - inst.c_s[v]) + inst.per_order * k
        else:
            used_ded += 1
            orders_ded += k
            cost = inst.van_fixed[v - inst.S] + inst.van_factor * length
        total_obj += cost

    if not all(seen):
        missing = sum(1 for x in seen if not x)
        return False, 0.0, f"{missing} orders unserved"

    msg = (
        f"OK | obj={total_obj:.6f} | shared={used_shared}/{inst.S} ({orders_shared} orders) "
        f"| ded={used_ded}/{inst.D} ({orders_ded} orders)"
    )
    return True, total_obj, msg


def export_solution(output_path: str, routes: list, obj: float):
    """Export solution in npz_base64 JSON format matching decision contract."""
    from_node = []
    to_node = []
    start_v = []
    start_p = []
    end_v = []
    end_p = []

    for v, seq in enumerate(routes):
        if not seq:
            continue
        start_v.append(v)
        start_p.append(seq[0])
        end_v.append(v)
        end_p.append(seq[-1])
        for i in range(len(seq) - 1):
            from_node.append(seq[i])
            to_node.append(seq[i + 1])

    buf = io.BytesIO()
    np.savez_compressed(
        buf,
        from_node=np.asarray(from_node, dtype=np.int64),
        to_node=np.asarray(to_node, dtype=np.int64),
        start_v=np.asarray(start_v, dtype=np.int64),
        start_p=np.asarray(start_p, dtype=np.int64),
        end_v=np.asarray(end_v, dtype=np.int64),
        end_p=np.asarray(end_p, dtype=np.int64),
        integer_error=np.asarray([0.0], dtype=np.float64),
    )
    payload = {
        "npz_base64": base64.b64encode(buf.getvalue()).decode("ascii"),
        "objective": float(obj),
    }
    os.makedirs(os.path.dirname(os.path.abspath(output_path)), exist_ok=True)
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(payload, f)


def _run_parallel_two(fn, arg0, arg1):
    """Run fn(arg0) and fn(arg1) across 2 processes via os.fork + os.pipe (no /dev/shm SemLock).
    Falls back cleanly to sequential execution if fork/pipe is unavailable.
    """
    if not hasattr(os, "fork"):
        return [fn(arg0), fn(arg1)]
    r_fd = w_fd = None
    try:
        r_fd, w_fd = os.pipe()
        pid = os.fork()
    except OSError:
        if r_fd is not None:
            try:
                os.close(r_fd)
            except OSError:
                pass
        if w_fd is not None:
            try:
                os.close(w_fd)
            except OSError:
                pass
        return [fn(arg0), fn(arg1)]

    if pid == 0:
        try:
            os.close(r_fd)
            res1 = fn(arg1)
            payload = pickle.dumps((True, res1), protocol=pickle.HIGHEST_PROTOCOL)
        except BaseException as exc:
            try:
                payload = pickle.dumps((False, repr(exc)), protocol=pickle.HIGHEST_PROTOCOL)
            except BaseException:
                payload = b""
        try:
            view = memoryview(payload)
            total = len(view)
            sent = 0
            while sent < total:
                n = os.write(w_fd, view[sent:])
                if n <= 0:
                    break
                sent += n
        finally:
            try:
                os.close(w_fd)
            except OSError:
                pass
            os._exit(0)
    else:
        os.close(w_fd)
        res0 = fn(arg0)
        chunks = []
        try:
            while True:
                chunk = os.read(r_fd, 65536)
                if not chunk:
                    break
                chunks.append(chunk)
        finally:
            try:
                os.close(r_fd)
            except OSError:
                pass
            try:
                os.waitpid(pid, 0)
            except OSError:
                pass
        raw = b"".join(chunks)
        if not raw:
            return [res0]
        ok, payload_val = pickle.loads(raw)
        if not ok:
            return [res0]
        return [res0, payload_val]


def _run_in_child(fn, *args, **kwargs):
    """Run fn(*args, **kwargs) in a forked child process via os.pipe so the parent
    process stays strictly single-threaded (no HiGHS/Gurobi thread pools before fork).
    """
    if not hasattr(os, "fork"):
        return fn(*args, **kwargs)
    r_fd = w_fd = None
    try:
        r_fd, w_fd = os.pipe()
        pid = os.fork()
    except OSError:
        for fd in (r_fd, w_fd):
            if fd is not None:
                try:
                    os.close(fd)
                except OSError:
                    pass
        return fn(*args, **kwargs)

    if pid == 0:
        try:
            os.close(r_fd)
            res = fn(*args, **kwargs)
            payload = pickle.dumps((True, res), protocol=pickle.HIGHEST_PROTOCOL)
        except BaseException as exc:
            try:
                payload = pickle.dumps((False, repr(exc)), protocol=pickle.HIGHEST_PROTOCOL)
            except BaseException:
                payload = b""
        try:
            view = memoryview(payload)
            total = len(view)
            sent = 0
            while sent < total:
                n = os.write(w_fd, view[sent:])
                if n <= 0:
                    break
                sent += n
        finally:
            try:
                os.close(w_fd)
            except OSError:
                pass
            os._exit(0)
    else:
        os.close(w_fd)
        chunks = []
        try:
            while True:
                chunk = os.read(r_fd, 65536)
                if not chunk:
                    break
                chunks.append(chunk)
        finally:
            try:
                os.close(r_fd)
            except OSError:
                pass
            try:
                os.waitpid(pid, 0)
            except OSError:
                pass
        raw = b"".join(chunks)
        if not raw:
            raise RuntimeError("Child process returned empty payload")
        ok, payload_val = pickle.loads(raw)
        if not ok:
            raise RuntimeError(f"Child process error: {payload_val}")
        return payload_val


def solve(instance_path: str, output_path: str):
    t_start = time.perf_counter()
    sec_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", 420))
    # Reserve safety margin; cap at 400s so plenty of clock remains if another revision is desired
    budget = min(400.0, max(20.0, float(sec_left) - 35.0))
    t_end = t_start + budget

    inst = Instance(instance_path)
    pool = RoutePool(inst)

    best_routes = None
    best_costs = None
    best_obj = 1e18

    use_mp = budget >= 35.0 and hasattr(os, "fork")

    # =========================================================================
    # Phase 1: Diverse Multi-Regime Construction (parallel across 2 workers)
    # =========================================================================
    t_p1 = t_start + min(26.0, budget * 0.14)
    configs_w0 = [
        (30, 2, 0.12, 0.0, "random"),
        (40, 2, 0.15, 0.04, "polar"),
        (22, 2, 0.10, 0.0, "random"),
        (55, 2, 0.20, 0.05, "due"),
        (35, 3, 0.15, 0.06, "random"),
        (75, 2, 0.25, 0.04, "polar"),
    ]
    configs_w1 = [
        (35, 2, 0.15, 0.0, "polar"),
        (26, 2, 0.12, 0.04, "random"),
        (48, 2, 0.18, 0.03, "random"),
        (18, 2, 0.08, 0.0, "due"),
        (65, 3, 0.22, 0.05, "random"),
        (132, 2, 0.18, 0.05, "random"),
    ]

    if use_mp:
        res_list = _run_parallel_two(
            _worker_multistart,
            (inst, configs_w0, 101, t_p1),
            (inst, configs_w1, 202, t_p1),
        )
    else:
        res_list = [_worker_multistart((inst, configs_w0 + configs_w1, 101, t_p1))]

    for w_obj, w_routes, w_costs, sh_items, ded_items in res_list:
        pool.merge_from(sh_items, ded_items)
        if w_routes is not None and w_obj < best_obj:
            best_obj = w_obj
            best_routes = w_routes
            best_costs = w_costs

    if best_routes is None:
        raise RuntimeError("Failed to construct initial feasible solution")

    ns, nd = pool.size()
    print(f"[P1 done] best={best_obj:.4f}, pool=(sh={ns}, ded={nd}), t={time.perf_counter()-t_start:.1f}s", flush=True)

    # =========================================================================
    # Phase 2: Iterative Matheuristic (Parallel ALNS <-> CG <-> Hybrid MIP)
    # =========================================================================
    if budget >= 240.0:
        n_cycles = 5
    elif budget >= 150.0:
        n_cycles = 4
    elif budget >= 85.0:
        n_cycles = 3
    else:
        n_cycles = 2
    top_sh_set_w0 = set(inst.shared_rank[:45])
    top_sh_set_w1 = set(inst.shared_rank[:60])
    pi_hint = None
    mu_hint = None
    gurobi_max_cols = 1990 - (inst.D if inst.ded_homogeneous else 0)

    for cyc in range(n_cycles):
        is_last_cyc = cyc == n_cycles - 1
        rem_time = t_end - time.perf_counter() - 4.0
        if rem_time < 8.0:
            break
        cyc_budget = rem_time / (n_cycles - cyc)

        # --- 2A. Parallel ALNS ---
        alns_frac = 0.45 if is_last_cyc else 0.56
        alns_dur = cyc_budget * alns_frac
        if alns_dur >= 3.0:
            if use_mp:
                alns_res = _run_parallel_two(
                    _worker_alns,
                    (inst, best_routes, best_costs, best_obj, 1000 + cyc * 17, alns_dur, top_sh_set_w0),
                    (inst, best_routes, best_costs, best_obj, 2000 + cyc * 31, alns_dur, top_sh_set_w1),
                )
            else:
                alns_res = [
                    _worker_alns((inst, best_routes, best_costs, best_obj, 1000 + cyc * 17, alns_dur, top_sh_set_w0))
                ]

            tot_iters = 0
            for w_obj, w_routes, w_costs, sh_items, ded_items, w_iters in alns_res:
                tot_iters += w_iters
                pool.merge_from(sh_items, ded_items)
                if w_obj < best_obj - 1e-6:
                    best_obj = w_obj
                    best_routes = w_routes
                    best_costs = w_costs

            ns, nd = pool.size()
            print(
                f"[Cyc {cyc+1} ALNS] iters={tot_iters}, best={best_obj:.4f}, pool=(sh={ns}, ded={nd}), "
                f"t={time.perf_counter()-t_start:.1f}s",
                flush=True,
            )

        # --- 2B. Cross-Shared Enrichment ---
        t_enr = min(t_end - 12.0, time.perf_counter() + min(3.0, cyc_budget * 0.05))
        if time.perf_counter() < t_enr:
            enrich_pool_cross_shared(inst, pool, t_enr)

        # --- 2C. Stabilized Dual-Guided Column Generation (in child process) ---
        lp_pos_sh = None
        lp_pos_ded = None
        reserve_for_mip = max(10.0, cyc_budget * 0.34) if is_last_cyc else max(7.0, cyc_budget * 0.25)
        cg_dur = min(cyc_budget * 0.22, max(0.0, t_end - time.perf_counter() - reserve_for_mip - 3.0))
        if cg_dur >= 2.0:
            lp_obj, pi_hint, mu_hint, lp_pos_sh, lp_pos_ded, new_sh, new_ded = _run_in_child(
                solve_sp_lp_and_price, inst, pool, time.perf_counter() + cg_dur, 8
            )
            pool.merge_from(new_sh, new_ded)
            ns, nd = pool.size()
            print(
                f"[Cyc {cyc+1} CG] lp_obj={lp_obj}, pool=(sh={ns}, ded={nd}), "
                f"t={time.perf_counter()-t_start:.1f}s",
                flush=True,
            )

        # --- 2D. Hybrid Set Covering MIP (Gurobi MIPStart + Final Large-Pool HiGHS) + Polish ---
        mip_rem = t_end - time.perf_counter() - 3.5
        mip_tl = min(cyc_budget * (0.36 if is_last_cyc else 0.26), mip_rem)
        if mip_tl >= 3.0:
            # First: Gurobi with MIPStart on top 1918 order-balanced lowest-RC + incumbent + LP-positive cols
            g_tl = min(mip_tl * 0.45, 18.0) if (is_last_cyc and mip_tl >= 20.0) else mip_tl
            ok_g, g_routes, g_costs, g_obj = _run_in_child(
                solve_set_partitioning_mip,
                inst, pool, g_tl,
                keep_routes=best_routes, pi_hint=pi_hint, mu_hint=mu_hint,
                lp_pos_sh=lp_pos_sh, lp_pos_ded=lp_pos_ded,
                max_cols=gurobi_max_cols, backend="gurobi",
            )
            if ok_g:
                print(
                    f"[Cyc {cyc+1} Gurobi-MIP] mip_obj={g_obj:.4f} (t={time.perf_counter()-t_start:.1f}s)",
                    flush=True,
                )
                pol_dl = min(t_end - 2.5, time.perf_counter() + 5.0)
                pol_obj = local_search(
                    inst, g_routes, g_costs, max_rounds=30, deadline=pol_dl,
                    do_2opt_star=True, do_consolidate=True
                )
                pool.harvest_solution(g_routes, g_costs)
                if pol_obj < best_obj - 1e-6:
                    best_obj = pol_obj
                    best_routes = g_routes
                    best_costs = g_costs
                    print(
                        f"[Cyc {cyc+1} Gurobi-Polish] NEW BEST obj={best_obj:.4f} (t={time.perf_counter()-t_start:.1f}s)",
                        flush=True,
                    )

            # Second (final cycle with >= 15s left): HiGHS on 5500 order-balanced columns (no 2000-var limit!)
            h_tl = min(35.0, t_end - time.perf_counter() - 6.0)
            if is_last_cyc and h_tl >= 15.0:
                ok_h, h_routes, h_costs, h_obj = _run_in_child(
                    solve_set_partitioning_mip,
                    inst, pool, h_tl,
                    keep_routes=best_routes, pi_hint=pi_hint, mu_hint=mu_hint,
                    lp_pos_sh=lp_pos_sh, lp_pos_ded=lp_pos_ded,
                    max_cols=5500, backend="highs",
                )
                if ok_h:
                    print(
                        f"[Cyc {cyc+1} HiGHS-MIP] mip_obj={h_obj:.4f} (t={time.perf_counter()-t_start:.1f}s)",
                        flush=True,
                    )
                    pol_dl = min(t_end - 2.0, time.perf_counter() + 5.0)
                    pol_obj = local_search(
                        inst, h_routes, h_costs, max_rounds=30, deadline=pol_dl,
                        do_2opt_star=True, do_consolidate=True
                    )
                    pool.harvest_solution(h_routes, h_costs)
                    if pol_obj < best_obj - 1e-6:
                        best_obj = pol_obj
                        best_routes = h_routes
                        best_costs = h_costs
                        print(
                            f"[Cyc {cyc+1} HiGHS-Polish] NEW BEST obj={best_obj:.4f} (t={time.perf_counter()-t_start:.1f}s)",
                            flush=True,
                        )

    # =========================================================================
    # Phase 3: Final Polish, Independent Verification & Export
    # =========================================================================
    if time.perf_counter() < t_end - 1.5:
        best_obj = local_search(
            inst, best_routes, best_costs, max_rounds=40, deadline=t_end - 1.0,
            do_2opt_star=True, do_consolidate=True
        )

    ok_ver, ver_obj, ver_msg = verify_solution(inst, best_routes)
    print(f"[VERIFY] {ver_msg} (total_t={time.perf_counter()-t_start:.1f}s)", flush=True)
    if not ok_ver:
        raise RuntimeError(f"Solution verification failed: {ver_msg}")

    export_solution(output_path, best_routes, ver_obj)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH", file=sys.stderr)
        sys.exit(2)
    solve(sys.argv[1], sys.argv[2])
