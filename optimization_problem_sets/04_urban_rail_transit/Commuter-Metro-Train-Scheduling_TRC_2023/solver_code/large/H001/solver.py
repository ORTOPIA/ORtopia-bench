#!/usr/bin/env python3
"""
Standalone solver for Train Timetables and Speed Profiles (P0154).
Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH
"""

import base64
import io
import json
import math
import multiprocessing as mp
import os
import random
import sys
import time
import numpy as np
from scipy.optimize import linear_sum_assignment

try:
    import gurobipy as gp
    from gurobipy import GRB
    HAS_GUROBI = True
except Exception:
    HAS_GUROBI = False


# =============================================================================
# 1. Per-train speed profile optimization
# =============================================================================

def solve_section_min_vc(L, r, lim, vin, vout, a_max, b_max):
    """
    Find integer (d1, d3) with d1 >= 0, d3 >= 0, d1 + d3 <= r and continuous vc
    satisfying:
      max(vin, vout) <= vc <= lim
      vc - vin <= a_max * d1
      vc - vout <= b_max * d3
      L = (r - 0.5*(d1+d3))*vc + 0.5*d1*vin + 0.5*d3*vout
    minimizing vc. Returns (vc, d1, d3) or None if infeasible.
    """
    eps = 1e-11
    if vin < -eps or vout < -eps or vin > lim + eps or vout > lim + eps:
        return None
    v_min = vin if vin >= vout else vout
    v_avg = L / r

    if abs(vin - v_avg) <= eps and abs(vout - v_avg) <= eps and v_avg <= lim + eps:
        return (v_avg, 0, 0)

    v_ref = v_avg if v_avg >= v_min else v_min
    d1_lo = int(math.ceil(max(0.0, v_ref - vin) / a_max - 1e-12))
    d3_lo = int(math.ceil(max(0.0, v_ref - vout) / b_max - 1e-12))
    if d1_lo < 0:
        d1_lo = 0
    if d3_lo < 0:
        d3_lo = 0

    best = None
    for d1 in range(d1_lo, r + 1):
        if best is not None and d1 > best[1] + 10 and best[0] <= v_ref + 0.4:
            break
        max_d3 = r - d1
        half_d1_vin = 0.5 * d1 * vin
        a_lim = vin + a_max * d1 + eps
        for d3 in range(d3_lo, max_d3 + 1):
            denom = r - 0.5 * (d1 + d3)
            if denom <= 1e-12:
                continue
            vc = (L - half_d1_vin - 0.5 * d3 * vout) / denom
            if vc < v_min - eps:
                continue
            if vc > lim + eps or vc > a_lim:
                break
            if vc - vout > b_max * d3 + eps:
                continue
            vc_clamped = lim if vc > lim else (v_min if vc < v_min else vc)
            dist = denom * vc_clamped + half_d1_vin + 0.5 * d3 * vout
            if abs(dist - L) > 1e-7:
                continue
            if best is None or vc_clamped < best[0]:
                best = (vc_clamped, d1, d3)
            break
    return best


def build_speed_profiles(rt, length, limit, moving, a_max, b_max):
    """
    Build feasible speed profiles for all trains minimizing cruise speeds
    especially on safety-critical fixed-block sections (achieving theoretical LB).
    Returns (phase_seconds, entry_speed, cruise).
    """
    n, S = rt.shape
    phase_seconds = np.zeros((2, n, S), dtype=np.int64)
    entry_speed = np.zeros((n, S + 1), dtype=np.float64)
    cruise = np.zeros((n, S), dtype=np.float64)

    fb_crit = [s for s in range(S - 1) if (not moving[s]) and (not moving[s + 1])]
    fb_crit_set = set(fb_crit)

    for k in range(n):
        r = rt[k]
        v_avg = length / r
        v_ent = np.zeros(S + 1, dtype=np.float64)
        for s in range(1, S):
            v_ent[s] = min(v_avg[s - 1], v_avg[s], limit[s - 1], limit[s])

        # Raise boundary speeds around critical fixed-block sections to v_avg[s_crit]
        for s_crit in fb_crit:
            target = min(float(v_avg[s_crit]), float(limit[s_crit]))

            # Left boundary s_crit (between s_crit-1 and s_crit)
            if s_crit > 0 and target > v_ent[s_crit] + 1e-9:
                s_prev = s_crit - 1
                hi = min(target, float(limit[s_prev]))
                lo = float(v_ent[s_crit])
                if solve_section_min_vc(length[s_prev], int(r[s_prev]), limit[s_prev],
                                        v_ent[s_prev], hi, a_max, b_max) is not None:
                    v_ent[s_crit] = hi
                else:
                    # If s_prev is moving-block and s_prev > 0 and s_prev-1 not fb_crit, try lowering v_ent[s_prev]
                    fixed = False
                    if moving[s_prev] and s_prev > 0 and (s_prev - 1) not in fb_crit_set:
                        for mult in (0.75, 0.5, 0.25, 0.0):
                            v_low = v_ent[s_prev] * mult
                            if (solve_section_min_vc(length[s_prev], int(r[s_prev]), limit[s_prev],
                                                     v_low, hi, a_max, b_max) is not None
                                and solve_section_min_vc(length[s_prev - 1], int(r[s_prev - 1]), limit[s_prev - 1],
                                                         v_ent[s_prev - 1], v_low, a_max, b_max) is not None):
                                v_ent[s_prev] = v_low
                                v_ent[s_crit] = hi
                                fixed = True
                                break
                    if not fixed:
                        for _ in range(10):
                            mid = 0.5 * (lo + hi)
                            if solve_section_min_vc(length[s_prev], int(r[s_prev]), limit[s_prev],
                                                    v_ent[s_prev], mid, a_max, b_max) is not None:
                                lo = mid
                            else:
                                hi = mid
                        v_ent[s_crit] = lo

            # Right boundary s_crit+1 (between s_crit and s_crit+1)
            if s_crit + 1 < S and target > v_ent[s_crit + 1] + 1e-9:
                s_next = s_crit + 1
                hi = min(target, float(limit[s_next]))
                lo = float(v_ent[s_crit + 1])
                if solve_section_min_vc(length[s_next], int(r[s_next]), limit[s_next],
                                        hi, v_ent[s_next + 1], a_max, b_max) is not None:
                    v_ent[s_crit + 1] = hi
                else:
                    fixed = False
                    if s_next + 1 < S and s_next not in fb_crit_set and (s_next + 1) not in fb_crit_set:
                        for mult in (0.75, 0.5, 0.25, 0.0):
                            v_low = v_ent[s_next + 1] * mult
                            if (solve_section_min_vc(length[s_next], int(r[s_next]), limit[s_next],
                                                     hi, v_low, a_max, b_max) is not None
                                and solve_section_min_vc(length[s_next + 1], int(r[s_next + 1]), limit[s_next + 1],
                                                         v_low, v_ent[s_next + 2], a_max, b_max) is not None):
                                v_ent[s_next + 1] = v_low
                                v_ent[s_crit + 1] = hi
                                fixed = True
                                break
                    if not fixed:
                        for _ in range(10):
                            mid = 0.5 * (lo + hi)
                            if solve_section_min_vc(length[s_next], int(r[s_next]), limit[s_next],
                                                    mid, v_ent[s_next + 1], a_max, b_max) is not None:
                                lo = mid
                            else:
                                hi = mid
                        v_ent[s_crit + 1] = lo

        # Solve each section with final v_ent
        for s in range(S):
            res = solve_section_min_vc(length[s], int(r[s]), limit[s],
                                       v_ent[s], v_ent[s + 1], a_max, b_max)
            if res is None:
                v_ent[s] = 0.0 if s == 0 else min(v_avg[s - 1], v_avg[s], limit[s - 1], limit[s])
                v_ent[s + 1] = 0.0 if s + 1 == S else min(v_avg[s], v_avg[s + 1], limit[s], limit[s + 1])
                res = solve_section_min_vc(length[s], int(r[s]), limit[s],
                                           v_ent[s], v_ent[s + 1], a_max, b_max)
                assert res is not None, f"Infeasible speed profile for train {k}, section {s}"
            vc, d1, d3 = res
            cruise[k, s] = vc
            phase_seconds[0, k, s] = d1
            phase_seconds[1, k, s] = d3
        entry_speed[k, :] = v_ent

    return phase_seconds, entry_speed, cruise


# =============================================================================
# 2. Pairwise headway matrix W & O/T validity helpers
# =============================================================================

def compute_headway_matrix(r, moving, sig, hmin, clearance):
    """
    Compute W[i, j] = minimum integer (d_j - d_i) required when train i precedes train j
    on all sections.
    """
    m, S = r.shape
    C = np.zeros((m, S + 1), dtype=np.int64)
    C[:, 1:] = np.cumsum(r, axis=1)

    W = np.full((m, m), hmin, dtype=np.int64)
    for s in range(S):
        if not moving[s]:
            req = C[:, s + 1:s + 2] - C[:, s:s + 1].T + clearance
            W = np.maximum(W, req)
            if s + 1 < S and not moving[s + 1]:
                req2 = np.ceil(C[:, s + 2:s + 3] - C[:, s + 1:s + 2].T + sig[:, s:s + 1].T + 1e-9).astype(np.int64)
                W = np.maximum(W, req2)
        else:
            req = np.ceil(C[:, s + 1:s + 2] - C[:, s + 1:s + 2].T + sig[:, s:s + 1].T + 1e-9).astype(np.int64)
            W = np.maximum(W, req)
    np.fill_diagonal(W, 0)
    return W, C


def check_ot_full(types):
    m = len(types)
    for p in range(m - 2):
        s = types[p + 1] + types[p + 2]
        if types[p] == 0:
            if s != 1:
                return False
        else:
            if s > 1:
                return False
    if m >= 2 and types[m - 2] == 0 and types[m - 1] != 1:
        return False
    return True


def check_ot_local(types, positions):
    m = len(types)
    for p in positions:
        if 0 <= p <= m - 3:
            s = types[p + 1] + types[p + 2]
            if types[p] == 0:
                if s != 1:
                    return False
            else:
                if s > 1:
                    return False
        elif p == m - 2:
            if types[m - 2] == 0 and types[m - 1] != 1:
                return False
    return True


def eval_perm_fast(pi, W):
    m = len(pi)
    weights = np.arange(m - 1, 0, -1, dtype=np.int64)
    return int(np.sum(weights * W[pi[:-1], pi[1:]]))


def compute_exact_departures(pi, W):
    m = len(pi)
    d = np.zeros(m, dtype=np.int64)
    for p in range(1, m):
        d[p] = int(np.max(d[:p] + W[pi[:p], pi[p]]))
    return d


# =============================================================================
# 3. Initial Patterns, LAP, Vectorized VND, Ultra-fast SA, and Gurobi LNS
# =============================================================================

def generate_initial_patterns(n_O, n_T):
    patterns = []
    m = n_O + n_T

    def build_blocks(prefix, suffix, mode):
        rem_O = n_O - sum(1 for x in prefix + suffix if x == 0)
        rem_T = n_T - sum(1 for x in prefix + suffix if x == 1)
        a = rem_O - rem_T
        b = rem_T - a
        if a < 0 or b < 0:
            return None
        pat = list(prefix)
        if mode == "even":
            ca, cb = 0, 0
            tot = a + b
            for step in range(tot):
                if ca * tot <= step * a and ca < a:
                    pat.extend([0, 0, 1])
                    ca += 1
                else:
                    pat.extend([0, 1])
                    cb += 1
        elif mode == "oot_first":
            pat.extend([0, 0, 1] * a + [0, 1] * b)
        elif mode == "ot_first":
            pat.extend([0, 1] * b + [0, 0, 1] * a)
        pat.extend(suffix)
        if len(pat) == m and check_ot_full(pat):
            return pat
        return None

    for prefix in ([], [1], [1, 1]):
        for suffix in ([], [0]):
            for mode in ("even", "oot_first", "ot_first"):
                p = build_blocks(prefix, suffix, mode)
                if p is not None:
                    patterns.append(p)
    return patterns


def lap_optimize_subset(pi, W, positions):
    k = len(positions)
    if k <= 1:
        return pi, False
    m = len(pi)
    pos_arr = np.array(positions, dtype=np.int64)
    trains_sub = pi[pos_arr]
    cost = np.zeros((k, k), dtype=np.int64)
    for j, p in enumerate(positions):
        if p > 0:
            cost[:, j] += (m - p) * W[pi[p - 1], trains_sub]
        if p < m - 1:
            cost[:, j] += (m - 1 - p) * W[trains_sub, pi[p + 1]]
    old_cost = int(np.sum(np.diag(cost)))
    ri, ci = linear_sum_assignment(cost)
    new_cost = int(cost[ri, ci].sum())
    if new_cost < old_cost:
        new_pi = pi.copy()
        for r_idx, c_idx in zip(ri, ci):
            new_pi[positions[c_idx]] = trains_sub[r_idx]
        return new_pi, True
    return pi, False


def apply_lap_pass(pi, W, t_arr, rng):
    m = len(pi)
    changed_any = False

    t_pos = [p for p in range(m) if t_arr[pi[p]] == 1]
    if all(t_pos[i + 1] - t_pos[i] >= 2 for i in range(len(t_pos) - 1)):
        pi, ch = lap_optimize_subset(pi, W, t_pos)
        changed_any |= ch
    else:
        for par in (0, 1):
            sub = [p for p in t_pos if p % 2 == par]
            pi, ch = lap_optimize_subset(pi, W, sub)
            changed_any |= ch

    for par in (0, 1):
        sub = [p for p in range(m) if p % 2 == par and t_arr[pi[p]] == 0]
        pi, ch = lap_optimize_subset(pi, W, sub)
        changed_any |= ch

    o_pos = [p for p in range(m) if t_arr[pi[p]] == 0]
    ind_lr = []
    for p in o_pos:
        if not ind_lr or p - ind_lr[-1] >= 2:
            ind_lr.append(p)
    pi, ch = lap_optimize_subset(pi, W, ind_lr)
    changed_any |= ch

    ind_rl = []
    for p in reversed(o_pos):
        if not ind_rl or ind_rl[-1] - p >= 2:
            ind_rl.append(p)
    ind_rl.reverse()
    pi, ch = lap_optimize_subset(pi, W, ind_rl)
    changed_any |= ch

    ind_rand = []
    i = 0
    while i < len(o_pos):
        if i + 1 < len(o_pos) and o_pos[i + 1] == o_pos[i] + 1:
            pick = i if rng.random() < 0.5 else i + 1
            ind_rand.append(o_pos[pick])
            i += 2
        else:
            ind_rand.append(o_pos[i])
            i += 1
    pi, ch = lap_optimize_subset(pi, W, ind_rand)
    changed_any |= ch

    return pi, changed_any


def fast_swap_vnd(pi, W, types):
    """Vectorized all-pairs swap pass applying non-interfering improving swaps."""
    m = len(pi)
    w_left = np.arange(m, 0, -1, dtype=np.int64)
    w_right = np.arange(m - 1, -1, -1, dtype=np.int64)
    idx_adj = np.arange(m - 1)
    tril_i, tril_j = np.tril_indices(m)
    improved_any = False

    while True:
        W_pi = W[np.ix_(pi, pi)]
        P_cost = np.zeros((m, m), dtype=np.int64)
        P_cost[1:, :] += w_left[1:, None] * W_pi[:-1, :]
        P_cost[:-1, :] += w_right[:-1, None] * W_pi[:, 1:].T
        cur_p = np.diag(P_cost)
        D_p = P_cost - cur_p[:, None]
        delta = D_p + D_p.T

        adj_old = (m - 1 - idx_adj) * W_pi[idx_adj, idx_adj + 1]
        adj_new = (m - 1 - idx_adj) * W_pi[idx_adj + 1, idx_adj]
        adj_old[1:] += (m - idx_adj[1:]) * W_pi[idx_adj[1:] - 1, idx_adj[1:]]
        adj_new[1:] += (m - idx_adj[1:]) * W_pi[idx_adj[1:] - 1, idx_adj[1:] + 1]
        adj_old[:-1] += (m - 2 - idx_adj[:-1]) * W_pi[idx_adj[:-1] + 1, idx_adj[:-1] + 2]
        adj_new[:-1] += (m - 2 - idx_adj[:-1]) * W_pi[idx_adj[:-1], idx_adj[:-1] + 2]
        delta[idx_adj, idx_adj + 1] = adj_new - adj_old
        delta[tril_i, tril_j] = 0

        cand_p, cand_q = np.where(delta < 0)
        if len(cand_p) == 0:
            break
        order = np.argsort(delta[cand_p, cand_q])
        used = np.zeros(m, dtype=bool)
        moved = False
        for k in order:
            p, q = int(cand_p[k]), int(cand_q[k])
            lo1, hi1 = max(0, p - 2), min(m, p + 3)
            lo2, hi2 = max(0, q - 2), min(m, q + 3)
            if used[lo1:hi1].any() or used[lo2:hi2].any():
                continue
            if types[p] != types[q]:
                types[p], types[q] = types[q], types[p]
                chk = set(range(max(0, p - 2), min(m - 1, p + 1)))
                chk.update(range(max(0, q - 2), min(m - 1, q + 1)))
                if not check_ot_local(types, chk):
                    types[p], types[q] = types[q], types[p]
                    continue
            pi[p], pi[q] = pi[q], pi[p]
            used[p] = True
            used[q] = True
            moved = True
            improved_any = True
        if not moved:
            break
    return pi, types, improved_any


def fast_oropt_vnd(pi, W, types, max_L=3):
    """Vectorized Or-opt for block lengths L = 1..max_L."""
    m = len(pi)
    improved_any = False
    while True:
        moved_any = False
        edges = W[pi[:-1], pi[1:]]
        pref = np.zeros(m, dtype=np.int64)
        pref[1:] = np.cumsum(edges)
        W_pi = W[np.ix_(pi, pi)]

        for L in range(1, max_L + 1):
            best_delta = 0
            best_move = None
            n_pos = m - L + 1
            q_arr = np.arange(n_pos, dtype=np.int64)

            for p in range(n_pos):
                blk_edge_sum = pref[p + L - 1] - pref[p]
                rem_p = (m - p) * W_pi[p - 1, p] if p > 0 else 0
                rem_p_right = (m - p - L) * W_pi[p + L - 1, p + L] if p + L < m else 0
                add_bridge_p = (m - p) * W_pi[p - 1, p + L] if (p > 0 and p + L < m) else 0

                # Case 1: q > p
                qs = q_arr[p + 1:]
                if len(qs) > 0:
                    C_idx = qs + L
                    shift_sum = pref[C_idx - 1] - pref[p + L]
                    deltas = L * shift_sum - (qs - p) * blk_edge_sum - rem_p - rem_p_right
                    if p > 0:
                        deltas += add_bridge_p
                    mask_c = C_idx < m
                    if mask_c.any():
                        ci = C_idx[mask_c]
                        deltas[mask_c] -= (m - ci) * edges[ci - 1]
                        deltas[mask_c] += (m - qs[mask_c] - L) * W_pi[p + L - 1, ci]
                    deltas += (m - qs) * W_pi[C_idx - 1, p]

                    imp_idx = np.where(deltas < best_delta)[0]
                    if len(imp_idx) > 0:
                        for ii in imp_idx[np.argsort(deltas[imp_idx])]:
                            d_val = int(deltas[ii])
                            if d_val >= best_delta:
                                break
                            q = int(qs[ii])
                            cand_t = np.concatenate([types[:p], types[p + L:q + L], types[p:p + L], types[q + L:]])
                            chk = set(range(max(0, p - 2), min(m - 1, p + 2)))
                            chk.update(range(max(0, q - 2), min(m - 1, q + L + 2)))
                            if check_ot_local(cand_t, chk):
                                best_delta = d_val
                                best_move = (p, q, L)
                                break

                # Case 2: q < p
                qs = q_arr[:p]
                if len(qs) > 0:
                    shift_sum = pref[p - 1] - pref[qs]
                    deltas = -L * shift_sum + (p - qs) * blk_edge_sum - rem_p - rem_p_right
                    if p > 0 and p + L < m:
                        deltas += (m - p - L) * W_pi[p - 1, p + L]
                    mask_q = qs > 0
                    if mask_q.any():
                        qm = qs[mask_q]
                        deltas[mask_q] -= (m - qm) * edges[qm - 1]
                        deltas[mask_q] += (m - qm) * W_pi[qm - 1, p]
                    deltas += (m - qs - L) * W_pi[p + L - 1, qs]

                    imp_idx = np.where(deltas < best_delta)[0]
                    if len(imp_idx) > 0:
                        for ii in imp_idx[np.argsort(deltas[imp_idx])]:
                            d_val = int(deltas[ii])
                            if d_val >= best_delta:
                                break
                            q = int(qs[ii])
                            cand_t = np.concatenate([types[:q], types[p:p + L], types[q:p], types[p + L:]])
                            chk = set(range(max(0, q - 2), min(m - 1, q + L + 2)))
                            chk.update(range(max(0, p + L - 2), min(m - 1, p + L + 2)))
                            if check_ot_local(cand_t, chk):
                                best_delta = d_val
                                best_move = (p, q, L)
                                break

            if best_move is not None:
                p, q, L = best_move
                blk = pi[p:p + L].copy()
                if q > p:
                    pi = np.concatenate([pi[:p], pi[p + L:q + L], blk, pi[q + L:]])
                    types = np.concatenate([types[:p], types[p + L:q + L], types[p:p + L], types[q + L:]])
                else:
                    pi = np.concatenate([pi[:q], blk, pi[q:p], pi[p + L:]])
                    types = np.concatenate([types[:q], types[p:p + L], types[q:p], types[p + L:]])
                moved_any = True
                improved_any = True
                break
        if not moved_any:
            break
    return pi, types, improved_any


def fast_vnd(pi, W, t_arr, rng, max_rounds=15):
    pi = pi.copy()
    types = t_arr[pi].copy()
    for _ in range(max_rounds):
        imp = False
        pi, ch = apply_lap_pass(pi, W, t_arr, rng)
        if ch:
            types = t_arr[pi].copy()
            imp = True
        pi, types, ch = fast_swap_vnd(pi, W, types)
        if ch:
            imp = True
        pi, types, ch = fast_oropt_vnd(pi, W, types, max_L=3)
        if ch:
            imp = True
        if not imp:
            break
    return pi


def run_sa(pi_init, W_np, t_np, duration=15.0, T_start=2500.0, T_end=1.0, seed=42):
    """
    Ultra-fast pure-Python Simulated Annealing (~180k moves/sec):
      - Pairwise swaps (local/medium & global, same-type & cross-type)
      - Or-opt block relocations (L=1, 2, 3, short & long range)
      - 2-opt segment reversals (len 3..18)
      - OOT <-> OT variable-length block swaps (len 3 <-> len 2)
    """
    rng = random.Random(seed)
    m = len(pi_init)
    W = W_np.tolist()
    t_arr = t_np.tolist()
    pi = pi_init.tolist()
    types = [t_arr[x] for x in pi]

    cur_obj = 0
    for p in range(m - 1):
        cur_obj += (m - 1 - p) * W[pi[p]][pi[p + 1]]
    best_obj = cur_obj
    best_pi = pi[:]

    t0 = time.time()
    log_ratio = math.log(T_end / T_start)
    steps = 0
    inv_T = 1.0 / T_start

    while True:
        if (steps & 2047) == 0:
            frac = (time.time() - t0) / duration
            if frac >= 1.0:
                break
            T = T_start * math.exp(log_ratio * frac)
            inv_T = 1.0 / T

        steps += 1
        r = rng.random()

        if r < 0.46:
            # Move 1: Pairwise swap
            p = rng.randrange(m)
            if rng.random() < 0.65:
                d_off = rng.randint(1, 28)
                q = p + d_off if p + d_off < m else p - d_off
                if q < 0 or q >= m or q == p:
                    continue
            else:
                q = rng.randrange(m)
                if q == p:
                    continue
            if p > q:
                p, q = q, p

            a_tr = pi[p]
            b_tr = pi[q]
            ta = types[p]
            tb = types[q]

            if q == p + 1:
                old_c = (m - 1 - p) * W[a_tr][b_tr]
                new_c = (m - 1 - p) * W[b_tr][a_tr]
                if p > 0:
                    w0 = m - p
                    lm = pi[p - 1]
                    old_c += w0 * W[lm][a_tr]
                    new_c += w0 * W[lm][b_tr]
                if q < m - 1:
                    w2 = m - 1 - q
                    rm = pi[q + 1]
                    old_c += w2 * W[b_tr][rm]
                    new_c += w2 * W[a_tr][rm]
            else:
                old_c = (m - 1 - p) * W[a_tr][pi[p + 1]] + (m - q) * W[pi[q - 1]][b_tr]
                new_c = (m - 1 - p) * W[b_tr][pi[p + 1]] + (m - q) * W[pi[q - 1]][a_tr]
                if p > 0:
                    w0 = m - p
                    lm = pi[p - 1]
                    old_c += w0 * W[lm][a_tr]
                    new_c += w0 * W[lm][b_tr]
                if q < m - 1:
                    w2 = m - 1 - q
                    rm = pi[q + 1]
                    old_c += w2 * W[b_tr][rm]
                    new_c += w2 * W[a_tr][rm]

            delta = new_c - old_c
            if delta <= 0 or rng.random() < math.exp(-delta * inv_T):
                if ta != tb:
                    types[p] = tb
                    types[q] = ta
                    ok = True
                    for pos in (p - 2, p - 1, p, q - 2, q - 1, q):
                        if 0 <= pos <= m - 3:
                            s = types[pos + 1] + types[pos + 2]
                            if types[pos] == 0:
                                if s != 1:
                                    ok = False
                                    break
                            else:
                                if s > 1:
                                    ok = False
                                    break
                        elif pos == m - 2:
                            if types[m - 2] == 0 and types[m - 1] != 1:
                                ok = False
                                break
                    if not ok:
                        types[p] = ta
                        types[q] = tb
                        continue
                pi[p] = b_tr
                pi[q] = a_tr
                cur_obj += delta
                if cur_obj < best_obj:
                    best_obj = cur_obj
                    best_pi = pi[:]

        elif r < 0.80:
            # Move 2: Or-opt block relocate (L in 1, 2, 3)
            L = 1 if r < 0.58 else (2 if r < 0.69 else 3)
            p = rng.randrange(m - L + 1)
            if rng.random() < 0.85:
                dist = rng.randint(1, 35)
                q = p + dist if rng.random() < 0.5 else p - dist
            else:
                q = rng.randrange(m - L + 1)
            if q < 0 or q > m - L or q == p:
                continue

            if q > p:
                lo = p
                hi = q + L - 1
                seg = pi[p + L:q + L] + pi[p:p + L]
                new_t = types[p + L:q + L] + types[p:p + L]
            else:
                lo = q
                hi = p + L - 1
                seg = pi[p:p + L] + pi[q:p]
                new_t = types[p:p + L] + types[q:p]

            old_c = 0
            if lo > 0:
                old_c += (m - lo) * W[pi[lo - 1]][pi[lo]]
            for k in range(lo, hi):
                old_c += (m - 1 - k) * W[pi[k]][pi[k + 1]]
            if hi < m - 1:
                old_c += (m - 1 - hi) * W[pi[hi]][pi[hi + 1]]

            new_c = 0
            if lo > 0:
                new_c += (m - lo) * W[pi[lo - 1]][seg[0]]
            for idx_s in range(len(seg) - 1):
                new_c += (m - 1 - (lo + idx_s)) * W[seg[idx_s]][seg[idx_s + 1]]
            if hi < m - 1:
                new_c += (m - 1 - hi) * W[seg[-1]][pi[hi + 1]]

            delta = new_c - old_c
            if delta <= 0 or rng.random() < math.exp(-delta * inv_T):
                old_t = types[lo:hi + 1]
                types[lo:hi + 1] = new_t
                ok = True
                for pos in range(max(0, lo - 2), min(m - 1, hi + 1)):
                    if pos <= m - 3:
                        s = types[pos + 1] + types[pos + 2]
                        if types[pos] == 0:
                            if s != 1:
                                ok = False
                                break
                        else:
                            if s > 1:
                                ok = False
                                break
                    elif pos == m - 2:
                        if types[m - 2] == 0 and types[m - 1] != 1:
                            ok = False
                            break
                if not ok:
                    types[lo:hi + 1] = old_t
                    continue
                pi[lo:hi + 1] = seg
                cur_obj += delta
                if cur_obj < best_obj:
                    best_obj = cur_obj
                    best_pi = pi[:]

        elif r < 0.90:
            # Move 3: 2-opt segment reversal (len 3..18)
            seg_len = rng.randint(3, 18)
            p = rng.randrange(m - seg_len + 1)
            q = p + seg_len - 1
            old_c = 0
            new_c = 0
            if p > 0:
                old_c += (m - p) * W[pi[p - 1]][pi[p]]
                new_c += (m - p) * W[pi[p - 1]][pi[q]]
            if q < m - 1:
                old_c += (m - 1 - q) * W[pi[q]][pi[q + 1]]
                new_c += (m - 1 - q) * W[pi[p]][pi[q + 1]]
            for k in range(p, q):
                w = m - 1 - k
                old_c += w * W[pi[k]][pi[k + 1]]
                new_c += w * W[pi[p + q - k]][pi[p + q - k - 1]]
            delta = new_c - old_c
            if delta <= 0 or rng.random() < math.exp(-delta * inv_T):
                old_t = types[p:q + 1]
                types[p:q + 1] = old_t[::-1]
                ok = True
                for pos in range(max(0, p - 2), min(m - 1, q + 1)):
                    if pos <= m - 3:
                        s = types[pos + 1] + types[pos + 2]
                        if types[pos] == 0:
                            if s != 1:
                                ok = False
                                break
                        else:
                            if s > 1:
                                ok = False
                                break
                    elif pos == m - 2:
                        if types[m - 2] == 0 and types[m - 1] != 1:
                            ok = False
                            break
                if not ok:
                    types[p:q + 1] = old_t
                    continue
                pi[p:q + 1] = pi[p:q + 1][::-1]
                cur_obj += delta
                if cur_obj < best_obj:
                    best_obj = cur_obj
                    best_pi = pi[:]

        else:
            # Move 4: Variable-length block swap (L1=3 at p, L2=2 at q) - exchanges OOT <-> OT blocks!
            p = rng.randrange(m - 5)
            d_off = rng.randint(3, min(45, m - p - 2))
            q = p + d_off
            if q + 2 > m:
                continue
            # Swap pi[p:p+3] with pi[q:q+2] (or L1=2 with L2=3 randomly)
            if rng.random() < 0.5:
                L1, L2 = 3, 2
            else:
                L1, L2 = 2, 3
                if q + 3 > m:
                    continue
            lo = p
            hi = q + L2 - 1
            seg = pi[q:q + L2] + pi[p + L1:q] + pi[p:p + L1]

            old_c = 0
            if lo > 0:
                old_c += (m - lo) * W[pi[lo - 1]][pi[lo]]
            for k in range(lo, hi):
                old_c += (m - 1 - k) * W[pi[k]][pi[k + 1]]
            if hi < m - 1:
                old_c += (m - 1 - hi) * W[pi[hi]][pi[hi + 1]]

            new_c = 0
            if lo > 0:
                new_c += (m - lo) * W[pi[lo - 1]][seg[0]]
            for idx_s in range(len(seg) - 1):
                new_c += (m - 1 - (lo + idx_s)) * W[seg[idx_s]][seg[idx_s + 1]]
            if hi < m - 1:
                new_c += (m - 1 - hi) * W[seg[-1]][pi[hi + 1]]

            delta = new_c - old_c
            if delta <= 0 or rng.random() < math.exp(-delta * inv_T):
                old_t = types[lo:hi + 1]
                new_t = types[q:q + L2] + types[p + L1:q] + types[p:p + L1]
                types[lo:hi + 1] = new_t
                ok = True
                for pos in range(max(0, lo - 2), min(m - 1, hi + 1)):
                    if pos <= m - 3:
                        s = types[pos + 1] + types[pos + 2]
                        if types[pos] == 0:
                            if s != 1:
                                ok = False
                                break
                        else:
                            if s > 1:
                                ok = False
                                break
                    elif pos == m - 2:
                        if types[m - 2] == 0 and types[m - 1] != 1:
                            ok = False
                            break
                if not ok:
                    types[lo:hi + 1] = old_t
                    continue
                pi[lo:hi + 1] = seg
                cur_obj += delta
                if cur_obj < best_obj:
                    best_obj = cur_obj
                    best_pi = pi[:]

    return np.array(best_pi, dtype=np.int64), best_obj


def gurobi_flow_window(env, pi, W, t_arr, a, K, time_limit=1.0):
    """
    EXACT Flow-based Cumulative ATSP with O/T constraints on contiguous window [a, a+K-1].
    K up to 24 fits comfortably inside the 2000-variable / 2000-constraint license.
    """
    if env is None:
        return pi, False
    m = len(pi)
    if a < 0 or a + K > m or K < 3:
        return pi, False

    trains = pi[a:a + K].copy()
    tr_t = [int(t_arr[tr]) for tr in trains]
    w_end = m - (a + K)

    old_obj = 0
    if a > 0:
        old_obj += (m - a) * int(W[pi[a - 1], trains[0]])
    for j in range(K - 1):
        old_obj += (m - 1 - (a + j)) * int(W[trains[j], trains[j + 1]])
    if a + K < m:
        old_obj += w_end * int(W[trains[K - 1], pi[a + K]])

    model = gp.Model(env=env)
    model.setParam("TimeLimit", time_limit)
    model.setParam("MIPGap", 0.0)

    allow_src = [True] * K
    allow_snk = [True] * K
    if a >= 1 and t_arr[pi[a - 1]] == 1:
        for u in range(K):
            if tr_t[u] == 1:
                allow_src[u] = False
    if a >= 2 and t_arr[pi[a - 2]] == 0 and t_arr[pi[a - 1]] == 0:
        for u in range(K):
            if tr_t[u] == 0:
                allow_src[u] = False
    if a + K < m and t_arr[pi[a + K]] == 1:
        for u in range(K):
            if tr_t[u] == 1:
                allow_snk[u] = False
    if a + K + 1 < m and t_arr[pi[a + K]] == 0 and t_arr[pi[a + K + 1]] == 0:
        for u in range(K):
            if tr_t[u] == 0:
                allow_snk[u] = False

    arcs = []
    for u in range(K):
        for v in range(K):
            if u == v:
                continue
            if a >= 1 and tr_t[u] == 1 and tr_t[v] == 1:
                continue
            arcs.append((u, v))

    x = model.addVars(arcs, vtype=GRB.BINARY)
    f = model.addVars(arcs, lb=0.0, ub=K - 1, vtype=GRB.CONTINUOUS)
    x_src = model.addVars(K, vtype=GRB.BINARY)
    x_snk = model.addVars(K, vtype=GRB.BINARY)

    for u in range(K):
        if not allow_src[u]:
            x_src[u].UB = 0
        if not allow_snk[u]:
            x_snk[u].UB = 0

    out_a = [[] for _ in range(K)]
    in_a = [[] for _ in range(K)]
    for u, v in arcs:
        out_a[u].append(v)
        in_a[v].append(u)

    model.addConstr(gp.quicksum(x_src[u] for u in range(K)) == 1)
    model.addConstr(gp.quicksum(x_snk[u] for u in range(K)) == 1)
    for u in range(K):
        model.addConstr(x_src[u] + gp.quicksum(x[v, u] for v in in_a[u]) == 1)
        model.addConstr(x_snk[u] + gp.quicksum(x[u, v] for v in out_a[u]) == 1)
        model.addConstr(K * x_src[u] + gp.quicksum(f[v, u] for v in in_a[u]) - gp.quicksum(f[u, v] for v in out_a[u]) == 1)

    for u, v in arcs:
        model.addConstr(f[u, v] <= (K - 1) * x[u, v])
        model.addConstr(f[u, v] >= x[u, v])

    if a == 0:
        for u, v in arcs:
            if tr_t[u] == 1 and tr_t[v] == 1:
                model.addConstr(x[u, v] <= x_src[u])
    for u in range(K):
        if tr_t[u] == 0:
            in_o = gp.quicksum(x[v, u] for v in in_a[u] if tr_t[v] == 0)
            out_o = gp.quicksum(x[u, v] for v in out_a[u] if tr_t[v] == 0)
            model.addConstr(in_o + out_o <= 1)
            if a >= 1 and t_arr[pi[a - 1]] == 0:
                model.addConstr(x_src[u] + out_o <= 1)
            if a + K == m or (a + K < m and t_arr[pi[a + K]] == 0):
                model.addConstr(in_o + x_snk[u] <= 1)

    obj = gp.LinExpr()
    if a > 0:
        lt = int(pi[a - 1])
        wl = m - a
        for u in range(K):
            obj += (wl * int(W[lt, trains[u]])) * x_src[u]
    if a + K < m:
        rt_tr = int(pi[a + K])
        for u in range(K):
            obj += (w_end * int(W[trains[u], rt_tr])) * x_snk[u]
    for u, v in arcs:
        wuv = int(W[trains[u], trains[v]])
        obj += wuv * f[u, v] + (w_end * wuv) * x[u, v]
    model.setObjective(obj, GRB.MINIMIZE)

    x_src[0].Start = 1.0
    x_snk[K - 1].Start = 1.0
    for j in range(K - 1):
        x[j, j + 1].Start = 1.0

    model.optimize()
    improved = False
    new_pi = pi
    if model.SolCount > 0 and model.ObjVal < old_obj - 0.5:
        nxt = {}
        start_u = None
        for u in range(K):
            if x_src[u].X > 0.5:
                start_u = u
        for u, v in arcs:
            if x[u, v].X > 0.5:
                nxt[u] = v
        seq = []
        cur = start_u
        while cur is not None and len(seq) < K:
            seq.append(trains[cur])
            cur = nxt.get(cur, None)
        if len(seq) == K:
            cand = pi.copy()
            cand[a:a + K] = seq
            if check_ot_full(t_arr[cand]):
                new_pi = cand
                improved = True
    model.dispose()
    return new_pi, improved


def gurobi_two_window_lns(env, pi, W, t_arr, a, K1, b, K2, time_limit=0.5):
    """
    EXACT simultaneous optimization of two disjoint windows [a, a+K1-1] and [b, b+K2-1].
    Allows trains and O/T counts to migrate between distant regions of the timetable.
    """
    if env is None:
        return pi, False
    m = len(pi)
    if a < 0 or b < a + K1 + 1 or b + K2 > m:
        return pi, False
    positions = list(range(a, a + K1)) + list(range(b, b + K2))
    K = K1 + K2
    pos_to_j = {p: j for j, p in enumerate(positions)}
    trains = pi[positions].copy()
    tr_t = [int(t_arr[tr]) for tr in trains]
    adj_slots = [(j, j + 1) for j in range(K - 1) if positions[j + 1] == positions[j] + 1]

    old_obj = 0
    if a > 0:
        old_obj += (m - a) * int(W[pi[a - 1], pi[a]])
    for j in range(K1 - 1):
        old_obj += (m - 1 - (a + j)) * int(W[pi[a + j], pi[a + j + 1]])
    old_obj += (m - (a + K1)) * int(W[pi[a + K1 - 1], pi[a + K1]])
    old_obj += (m - b) * int(W[pi[b - 1], pi[b]])
    for j in range(K2 - 1):
        old_obj += (m - 1 - (b + j)) * int(W[pi[b + j], pi[b + j + 1]])
    if b + K2 < m:
        old_obj += (m - (b + K2)) * int(W[pi[b + K2 - 1], pi[b + K2]])

    model = gp.Model(env=env)
    model.setParam("TimeLimit", time_limit)
    model.setParam("MIPGap", 0.0)

    y = model.addVars(K, K, vtype=GRB.BINARY)
    for u in range(K):
        model.addConstr(gp.quicksum(y[u, j] for j in range(K)) == 1)
    for j in range(K):
        model.addConstr(gp.quicksum(y[u, j] for u in range(K)) == 1)

    z = {}
    for j, j1 in adj_slots:
        for u in range(K):
            for v in range(K):
                if u != v:
                    z[u, v, j] = model.addVar(vtype=GRB.BINARY)
        for u in range(K):
            model.addConstr(gp.quicksum(z[u, v, j] for v in range(K) if v != u) == y[u, j])
        for v in range(K):
            model.addConstr(gp.quicksum(z[u, v, j] for u in range(K) if u != v) == y[v, j1])

    def get_T(pos):
        if pos in pos_to_j:
            j = pos_to_j[pos]
            return gp.quicksum(tr_t[u] * y[u, j] for u in range(K) if tr_t[u] == 1)
        return int(t_arr[pi[pos]])

    affected = set()
    for p in positions:
        for q in (p - 2, p - 1, p):
            if 0 <= q <= m - 2:
                affected.add(q)
    for q in sorted(affected):
        if q <= m - 3:
            Tq, Tq1, Tq2 = get_T(q), get_T(q + 1), get_T(q + 2)
            model.addConstr(Tq1 + Tq2 <= 1)
            model.addConstr(Tq + Tq1 + Tq2 >= 1)
        elif q == m - 2:
            model.addConstr(get_T(m - 2) + get_T(m - 1) >= 1)

    obj = gp.LinExpr()
    if a > 0:
        lt = int(pi[a - 1]); w = m - a
        for u in range(K): obj += (w * int(W[lt, trains[u]])) * y[u, 0]
    rt1 = int(pi[a + K1]); w = m - (a + K1)
    for u in range(K): obj += (w * int(W[trains[u], rt1])) * y[u, K1 - 1]
    lt2 = int(pi[b - 1]); w = m - b
    for u in range(K): obj += (w * int(W[lt2, trains[u]])) * y[u, K1]
    if b + K2 < m:
        rt2 = int(pi[b + K2]); w = m - (b + K2)
        for u in range(K): obj += (w * int(W[trains[u], rt2])) * y[u, K - 1]
    for j, j1 in adj_slots:
        w = m - 1 - positions[j]
        for u in range(K):
            for v in range(K):
                if u != v:
                    obj += (w * int(W[trains[u], trains[v]])) * z[u, v, j]

    model.setObjective(obj, GRB.MINIMIZE)
    for u in range(K):
        y[u, u].Start = 1.0

    model.optimize()
    improved = False
    new_pi = pi
    if model.SolCount > 0 and model.ObjVal < old_obj - 0.5:
        cand = pi.copy()
        for j in range(K):
            for u in range(K):
                if y[u, j].X > 0.5:
                    cand[positions[j]] = trains[u]
                    break
        if check_ot_full(t_arr[cand]):
            new_pi = cand
            improved = True
    model.dispose()
    return new_pi, improved


def optimize_direction(W, C, t_arr, time_budget, seed=42, gurobi_threads=1):
    """
    Hybrid Memetic Optimizer for a single direction:
      Phase A (0-55%): Multi-start Ultra-fast Simulated Annealing + Vectorized VND/LAP
      Phase B (55-85%): Memetic Gurobi Exact Flow Window (K=22) + Two-Window LNS + Reheat SA
      Phase C (85-100%): Final Intensive Gurobi Flow Window (K=24) + Two-Window + VND/LAP polish
    """
    t_start = time.time()
    rng = np.random.default_rng(seed)
    m = W.shape[0]

    o_trains = np.where(t_arr == 0)[0]
    t_trains = np.where(t_arr == 1)[0]
    o_sorted = o_trains[np.argsort(C[o_trains, -1])]
    t_sorted = t_trains[np.argsort(C[t_trains, -1])]

    patterns = generate_initial_patterns(len(o_trains), len(t_trains))
    best_pi = None
    best_obj = 10**18

    # Reusable Gurobi environment
    env = None
    if HAS_GUROBI:
        env = gp.Env(empty=True)
        env.setParam("OutputFlag", 0)
        env.setParam("Threads", gurobi_threads)
        env.start()

    # Phase A: Multi-start SA across diverse O/T patterns & temperatures
    phase_a_end = t_start + time_budget * 0.55
    n_restarts = min(len(patterns), max(4, int(time_budget * 0.55 / 14.0)))
    sa_dur = max(3.0, (time_budget * 0.50) / n_restarts)
    temps = [2500.0, 1500.0, 3500.0, 2000.0, 1200.0, 3000.0, 1800.0, 2500.0]

    for idx_r in range(n_restarts):
        if time.time() >= phase_a_end:
            break
        pat = patterns[idx_r % len(patterns)]
        pi0 = np.zeros(m, dtype=np.int64)
        oi = ti = 0
        for p, tp in enumerate(pat):
            if tp == 0:
                pi0[p] = o_sorted[oi]; oi += 1
            else:
                pi0[p] = t_sorted[ti]; ti += 1

        rem_a = max(1.0, min(sa_dur, phase_a_end - time.time()))
        T0 = temps[idx_r % len(temps)]
        pi_sa, _ = run_sa(pi0, W, t_arr, duration=rem_a, T_start=T0, T_end=1.0, seed=seed * 31 + idx_r * 17)
        pi_sa = fast_vnd(pi_sa, W, t_arr, rng, max_rounds=12)
        obj_sa = eval_perm_fast(pi_sa, W)
        if obj_sa < best_obj:
            best_obj = obj_sa
            best_pi = pi_sa.copy()

    # Phase B: Memetic Reheat SA + Gurobi Flow Window (K=22) + Two-Window LNS (K1=6, K2=6)
    phase_b_end = t_start + time_budget * 0.85
    cycle = 0
    while time.time() < phase_b_end:
        cycle += 1
        # B1. Gurobi Flow Window sweep (K=22, step 9)
        if env is not None and time.time() < phase_b_end:
            any_imp = False
            K = 22
            offset = (cycle * 3) % 9
            for a in range(offset, m - K + 1, 9):
                if time.time() >= phase_b_end:
                    break
                best_pi, imp = gurobi_flow_window(env, best_pi, W, t_arr, a, K, time_limit=1.0)
                if imp:
                    any_imp = True
            if any_imp:
                best_pi = fast_vnd(best_pi, W, t_arr, rng, max_rounds=10)
                best_obj = eval_perm_fast(best_pi, W)

        # B2. Gurobi Two-Window LNS (20 pairs biased toward early positions)
        if env is not None and time.time() < phase_b_end:
            any_imp = False
            for _ in range(20):
                if time.time() >= phase_b_end:
                    break
                K1, K2 = 6, 6
                a = int(rng.beta(1.0, 1.8) * (m - K1 - K2 - 2))
                b = int(rng.integers(a + K1 + 1, m - K2 + 1))
                best_pi, imp = gurobi_two_window_lns(env, best_pi, W, t_arr, a, K1, b, K2, time_limit=0.4)
                if imp:
                    any_imp = True
            if any_imp:
                best_pi = fast_vnd(best_pi, W, t_arr, rng, max_rounds=10)
                best_obj = eval_perm_fast(best_pi, W)

        # B3. Reheat SA from best_pi to escape local basin
        if time.time() + 4.0 < phase_b_end:
            reheat_dur = min(10.0, phase_b_end - time.time())
            T_reheat = 350.0 if (cycle % 2 == 1) else 700.0
            cand_pi, _ = run_sa(best_pi, W, t_arr, duration=reheat_dur, T_start=T_reheat, T_end=0.8,
                                seed=seed * 97 + cycle * 43)
            cand_pi = fast_vnd(cand_pi, W, t_arr, rng, max_rounds=10)
            cand_obj = eval_perm_fast(cand_pi, W)
            if cand_obj < best_obj:
                best_obj = cand_obj
                best_pi = cand_pi.copy()

    # Phase C: Final Intensive Exact Gurobi Polish (K=24 overlapping sweep + Two-Window + VND)
    phase_c_end = t_start + time_budget * 0.98
    if env is not None and time.time() < phase_c_end:
        for K, step, tlim in ((24, 6, 1.4), (22, 5, 1.0)):
            if time.time() >= phase_c_end:
                break
            any_imp = False
            for a in range(0, m - K + 1, step):
                if time.time() >= phase_c_end:
                    break
                best_pi, imp = gurobi_flow_window(env, best_pi, W, t_arr, a, K, time_limit=tlim)
                if imp:
                    any_imp = True
            if any_imp:
                best_pi = fast_vnd(best_pi, W, t_arr, rng, max_rounds=15)
                best_obj = eval_perm_fast(best_pi, W)

        while time.time() + 1.0 < phase_c_end:
            K1, K2 = 6, 6
            a = int(rng.beta(1.0, 1.8) * (m - K1 - K2 - 2))
            b = int(rng.integers(a + K1 + 1, m - K2 + 1))
            best_pi, imp = gurobi_two_window_lns(env, best_pi, W, t_arr, a, K1, b, K2, time_limit=0.45)
            if imp:
                best_pi = fast_vnd(best_pi, W, t_arr, rng, max_rounds=10)
                best_obj = eval_perm_fast(best_pi, W)

    best_pi = fast_vnd(best_pi, W, t_arr, rng, max_rounds=15)
    best_obj = eval_perm_fast(best_pi, W)

    if env is not None:
        env.dispose()
    return best_pi, best_obj


def _dir_worker(args):
    dir_val, W, C, t_sub, time_budget, seed, gurobi_threads = args
    pi, obj = optimize_direction(W, C, t_sub, time_budget=time_budget, seed=seed, gurobi_threads=gurobi_threads)
    return dir_val, pi, obj


# =============================================================================
# 4. Independent Full Verification
# =============================================================================

def verify_solution(inst, data, departure, phase_seconds, entry_speed, cruise, section_order):
    """Independently verify EVERY constraint in the problem statement."""
    rt = data["runtime"]
    dr = data["direction"]
    th = data["through"]
    length = data["length"]
    moving = data["moving"]
    limit = data["limit"]
    n, S = rt.shape

    hmin = inst["hmin"]
    hmax = inst["hmax"]
    clearance = inst["clearance"]
    a_max = inst["max_accel"]
    b_max = inst["max_brake"]
    emerg = inst["emergency"]

    assert departure.shape == (n,) and departure.dtype == np.int64
    assert phase_seconds.shape == (2, n, S) and phase_seconds.dtype == np.int64
    assert entry_speed.shape == (n, S + 1) and entry_speed.dtype == np.float64
    assert cruise.shape == (n, S) and cruise.dtype == np.float64
    assert np.all(departure >= 0)

    assert np.all(np.abs(entry_speed[:, 0]) <= 1e-12)
    assert np.all(np.abs(entry_speed[:, S]) <= 1e-12)
    assert np.all(entry_speed >= -1e-12)
    assert np.all(cruise >= -1e-12)
    assert np.all(entry_speed[:, :S] <= limit[None, :] + 1e-9)
    assert np.all(cruise <= limit[None, :] + 1e-9)

    d1 = phase_seconds[0]
    d3 = phase_seconds[1]
    assert np.all(d1 >= 0) and np.all(d3 >= 0) and np.all(d1 + d3 <= rt)

    vin = entry_speed[:, :S]
    vout = entry_speed[:, 1:]
    assert np.all(cruise - vin >= -1e-10)
    assert np.all(cruise - vin <= a_max * d1 + 1e-9)
    assert np.all(cruise - vout >= -1e-10)
    assert np.all(cruise - vout <= b_max * d3 + 1e-9)

    dist = (rt - 0.5 * (d1 + d3)) * cruise + 0.5 * d1 * vin + 0.5 * d3 * vout
    max_dist_err = float(np.max(np.abs(dist - length[None, :])))
    assert max_dist_err <= 1e-7, f"Distance error {max_dist_err}"

    t = np.zeros((n, S + 1), dtype=np.int64)
    t[:, 0] = departure
    t[:, 1:] = departure[:, None] + np.cumsum(rt, axis=1)

    pairs_i = []
    pairs_j = []
    for i in range(n):
        for j in range(i + 1, n):
            if dr[i] == dr[j]:
                pairs_i.append(i)
                pairs_j.append(j)
    P = len(pairs_i)
    assert section_order.shape == (P, S) and section_order.dtype == np.int64
    assert np.all((section_order == 0) | (section_order == 1))

    pairs_i = np.array(pairs_i, dtype=np.int64)
    pairs_j = np.array(pairs_j, dtype=np.int64)

    lam0 = section_order[:, 0]
    d_i = departure[pairs_i]
    d_j = departure[pairs_j]
    assert np.all(np.where(lam0 == 1, d_j - d_i, d_i - d_j) >= hmin)

    for dir_val in np.unique(dr):
        idx = np.where(dr == dir_val)[0]
        order = idx[np.argsort(departure[idx])]
        diffs = np.diff(departure[order])
        assert np.all(diffs >= hmin) and np.all(diffs <= hmax)
        assert check_ot_full(th[order]), f"O/T constraint failed for dir {dir_val}"

    vmax = np.maximum(np.maximum(vin, cruise), vout)
    req_safe = vmax / emerg + clearance

    for s in range(S):
        lam = section_order[:, s]
        lead = np.where(lam == 1, pairs_i, pairs_j)
        foll = np.where(lam == 1, pairs_j, pairs_i)

        if not moving[s]:
            assert np.all(t[foll, s] >= t[lead, s + 1] + clearance), f"FB prec failed on s={s}"
            if s + 1 < S and not moving[s + 1]:
                ov = (t[lead, s + 2] >= t[foll, s]) & (t[lead, s + 2] <= t[foll, s + 1])
                if np.any(ov):
                    gap = t[foll[ov], s + 1] - t[lead[ov], s + 2]
                    assert np.all(gap >= req_safe[foll[ov], s] - 1e-9), f"FB safety failed on ({s},{s+1})"
        else:
            ov = (t[lead, s + 1] >= t[foll, s]) & (t[lead, s + 1] <= t[foll, s + 1])
            if np.any(ov):
                gap = t[foll[ov], s + 1] - t[lead[ov], s + 1]
                assert np.all(gap >= req_safe[foll[ov], s] - 1e-9), f"MB safety failed on s={s}"

    obj = int(np.sum(t[:, S]))
    return obj


# =============================================================================
# 5. Main Entrypoint
# =============================================================================

def main():
    if len(sys.argv) < 3:
        print("Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH", file=sys.stderr)
        sys.exit(1)

    instance_path = sys.argv[1]
    output_path = sys.argv[2]

    t_global = time.time()
    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "300"))
    # Disciplined wall-clock budget (up to 240s; runs 2 directions in parallel across 2 CPU threads!)
    total_opt_budget = min(240.0, max(20.0, seconds_left - 90.0))

    with open(instance_path, "r", encoding="utf-8") as f:
        inst = json.load(f)

    data_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)), inst["data_file"])
    data_npz = np.load(data_path, allow_pickle=False)
    data = {k: data_npz[k] for k in data_npz.files}

    rt = data["runtime"]
    dr = data["direction"]
    th = data["through"]
    length = data["length"]
    moving = data["moving"]
    limit = data["limit"]
    n, S = rt.shape

    # Stage 1: Speed profiles
    phase_seconds, entry_speed, cruise = build_speed_profiles(
        rt, length, limit, moving, inst["max_accel"], inst["max_brake"]
    )
    sig_all = cruise / inst["emergency"] + inst["clearance"]

    # Stage 2: Optimize each direction (parallel across up to 2 CPU threads)
    directions = sorted(np.unique(dr).tolist())
    dir_inputs = {}
    tasks = []
    use_parallel = len(directions) >= 2

    for d_idx, dir_val in enumerate(directions):
        idx = np.where(dr == dir_val)[0]
        r_sub = rt[idx]
        t_sub = th[idx]
        sig_sub = sig_all[idx]
        W, C = compute_headway_matrix(r_sub, moving, sig_sub, inst["hmin"], inst["clearance"])
        dir_inputs[dir_val] = (idx, W)
        # If running 2 directions in parallel, each gets full wall budget with 1 Gurobi thread
        per_dir_budget = total_opt_budget if use_parallel else total_opt_budget
        g_threads = 1 if use_parallel else 2
        tasks.append((dir_val, W, C, t_sub, per_dir_budget, 2026 + d_idx * 101, g_threads))

    results = {}
    if use_parallel and len(directions) == 2:
        try:
            ctx = mp.get_context("fork")
            with ctx.Pool(processes=2) as pool:
                for dir_val, pi, obj_d in pool.map(_dir_worker, tasks):
                    results[dir_val] = (pi, obj_d)
        except Exception:
            # Safe fallback to sequential if fork unavailable
            for t_args in tasks:
                dir_val, W, C, t_sub, _, seed, _ = t_args
                pi, obj_d = optimize_direction(W, C, t_sub, time_budget=total_opt_budget / len(directions),
                                               seed=seed, gurobi_threads=2)
                results[dir_val] = (pi, obj_d)
    else:
        for t_args in tasks:
            dir_val, W, C, t_sub, _, seed, _ = t_args
            pi, obj_d = optimize_direction(W, C, t_sub, time_budget=total_opt_budget / max(1, len(directions)),
                                           seed=seed, gurobi_threads=2)
            results[dir_val] = (pi, obj_d)

    departure = np.zeros(n, dtype=np.int64)
    rank_in_dir = np.zeros(n, dtype=np.int64)
    for dir_val in directions:
        idx, W = dir_inputs[dir_val]
        pi, _ = results[dir_val]
        d_sub = compute_exact_departures(pi, W)
        for pos, local_tr in enumerate(pi):
            global_tr = idx[local_tr]
            departure[global_tr] = d_sub[pos]
            rank_in_dir[global_tr] = pos

    # Build section_order (P, S)
    pairs_i = []
    pairs_j = []
    for i in range(n):
        di = dr[i]
        for j in range(i + 1, n):
            if dr[j] == di:
                pairs_i.append(i)
                pairs_j.append(j)
    pairs_i = np.array(pairs_i, dtype=np.int64)
    pairs_j = np.array(pairs_j, dtype=np.int64)
    lam_vec = (rank_in_dir[pairs_i] < rank_in_dir[pairs_j]).astype(np.int64)
    section_order = np.repeat(lam_vec[:, None], S, axis=1)

    # Independent verification
    obj = verify_solution(inst, data, departure, phase_seconds, entry_speed, cruise, section_order)

    # Export via compressed npz_base64
    buf = io.BytesIO()
    np.savez_compressed(
        buf,
        departure=departure,
        phase_seconds=phase_seconds,
        entry_speed=entry_speed,
        cruise=cruise,
        section_order=section_order,
    )
    b64_str = base64.b64encode(buf.getvalue()).decode("ascii")

    out_obj = {
        "npz_base64": b64_str,
        "objective": int(obj),
    }
    os.makedirs(os.path.dirname(os.path.abspath(output_path)), exist_ok=True)
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(out_obj, f)

    elapsed = time.time() - t_global
    dir_summary = " ".join(f"d{dv}={results[dv][1]}" for dv in directions)
    print(f"DONE objective={obj} ({dir_summary}) elapsed={elapsed:.2f}s size={len(b64_str)} bytes")


if __name__ == "__main__":
    main()
