#!/usr/bin/env python3
"""Standalone matheuristic solver for Daily Transport and Processing of Diagnostic Samples and Results.

Combines:
- Exact O(m^2) clinic-separable pipeline evaluation (parameterized by y_lab)
- Exact memoized Held-Karp TSP for small routes (k <= 7)
- Day-Level Set Packing MILP (Gurobi, <= 1920 vars) with multi-lambda clusters,
  spatial k-NN cores, elite route archive, and periodic LP dual column generation
- Damped Lagrangian Strategic Oscillation across all T days (adapting lam_tot, lam_wk)
- Lagrangian Cross-Day Temporal Shifts & Spatially-Filtered 2-Clinic Cross-Day Swaps
  (breaks submodular lock-in even when days are at 100% courier/stop capacity)
- Whole-route + single-visit ratio-optimal budget repair & Exact-Budget Set Packing polish
- Coupled laboratory schedule (y_lab) optimization with Set Packing re-fill
"""

import base64
import io
import json
import math
import os
import random
import sys
import time
import numpy as np

try:
    import gurobipy as gp
    HAS_GUROBI = True
except Exception:
    HAS_GUROBI = False


# ---------------------------------------------------------------------------
# Fast exact TSP for small routes (k <= 7) with memoization
# ---------------------------------------------------------------------------

def make_tsp_solver(dist_list):
    cache = {}

    def solve_tsp(nodes):
        """Return (best_len, best_order_list) for visiting nodes starting/ending at 0."""
        k = len(nodes)
        if k == 0:
            return 0, []
        if k == 1:
            u = nodes[0]
            return dist_list[0][u] + dist_list[u][0], [u]
        if k == 2:
            u, v = nodes[0], nodes[1]
            d = dist_list[0][u] + dist_list[u][v] + dist_list[v][0]
            return d, [u, v]
        key = tuple(sorted(nodes))
        res = cache.get(key)
        if res is not None:
            return res[0], list(res[1])
        if k == 3:
            a, b, c = key
            d0 = dist_list[0]
            da, db, dc = dist_list[a], dist_list[b], dist_list[c]
            c1 = d0[a] + da[b] + db[c] + d0[c]
            c2 = d0[a] + da[c] + dc[b] + d0[b]
            c3 = d0[b] + db[a] + da[c] + d0[c]
            if c1 <= c2 and c1 <= c3:
                best_len, best_ord = c1, (a, b, c)
            elif c2 <= c3:
                best_len, best_ord = c2, (a, c, b)
            else:
                best_len, best_ord = c3, (b, a, c)
            if len(cache) < 700000:
                cache[key] = (best_len, best_ord)
            return best_len, list(best_ord)

        # Held-Karp DP for k >= 4
        n_states = 1 << k
        INF = 10**9
        dp = [INF] * (n_states * k)
        parent = [-1] * (n_states * k)
        d0 = dist_list[0]
        local_d = [[dist_list[key[i]][key[j]] for j in range(k)] for i in range(k)]
        d0_loc = [d0[key[i]] for i in range(k)]

        for i in range(k):
            dp[(1 << i) * k + i] = d0_loc[i]

        for mask in range(1, n_states):
            base = mask * k
            m_tmp = mask
            while m_tmp:
                lsb = m_tmp & -m_tmp
                last = lsb.bit_length() - 1
                m_tmp ^= lsb
                cur = dp[base + last]
                if cur == INF:
                    continue
                row = local_d[last]
                rem = (n_states - 1) ^ mask
                while rem:
                    nlsb = rem & -rem
                    nxt = nlsb.bit_length() - 1
                    rem ^= nlsb
                    nidx = (mask | nlsb) * k + nxt
                    nd = cur + row[nxt]
                    if nd < dp[nidx]:
                        dp[nidx] = nd
                        parent[nidx] = last

        full = (n_states - 1) * k
        best_len = INF
        best_last = 0
        for i in range(k):
            val = dp[full + i] + d0_loc[i]
            if val < best_len:
                best_len = val
                best_last = i

        order = [0] * k
        mask = n_states - 1
        cur = best_last
        for pos in range(k - 1, -1, -1):
            order[pos] = key[cur]
            prev = parent[mask * k + cur]
            mask ^= (1 << cur)
            cur = prev

        best_ord = tuple(order)
        if len(cache) < 700000:
            cache[key] = (best_len, best_ord)
        return best_len, order

    return solve_tsp


def route_len(route, dist_list):
    k = len(route)
    if k == 0:
        return 0
    total = dist_list[0][route[0]]
    for idx in range(k - 1):
        total += dist_list[route[idx]][route[idx + 1]]
    total += dist_list[route[k - 1]][0]
    return total


def best_insert_pos(route, r_len, v, dist_list, max_stops, max_len):
    """Fast O(k) best insertion of v into route. Returns (delta, pos) or (INF, -1)."""
    k = len(route)
    if k >= max_stops:
        return 10**9, -1
    dv = dist_list[v]
    best_delta = 10**9
    best_pos = -1
    prev = 0
    for pos in range(k + 1):
        nxt = route[pos] if pos < k else 0
        delta = dist_list[prev][v] + dv[nxt] - dist_list[prev][nxt]
        if delta < best_delta:
            best_delta = delta
            best_pos = pos
        prev = nxt
    if r_len + best_delta <= max_len:
        return best_delta, best_pos
    return 10**9, -1


def remove_delta(route, idx, dist_list):
    k = len(route)
    if k == 1:
        u = route[0]
        return -(dist_list[0][u] + dist_list[u][0])
    u = route[idx]
    prev = route[idx - 1] if idx > 0 else 0
    nxt = route[idx + 1] if idx + 1 < k else 0
    return dist_list[prev][nxt] - dist_list[prev][u] - dist_list[u][nxt]


# ---------------------------------------------------------------------------
# Exact O(m^2) Linear Pipeline Evaluator (parameterized by y_lab)
# ---------------------------------------------------------------------------

class PipelineModel:
    def __init__(self, T, N, initial, arrivals, comp, hist, penalty):
        self.T = T
        self.N = N
        self.initial = initial.astype(np.float64)
        self.arrivals = arrivals.astype(np.float64)
        self.comp = comp.astype(np.float64)
        self.hist = hist.astype(np.float64)
        self.penalty = penalty.astype(np.float64)
        self.p0 = float(penalty[0])
        self.invT = 1.0 / T
        self.save6 = [(T - t) / T + float(penalty[6]) for t in range(T)]

        cum_arr = np.zeros((N, T + 1), dtype=np.float64)
        cum_arr[:, 0] = self.initial[:, 0]
        for t in range(T):
            cum_arr[:, t + 1] = cum_arr[:, t] + self.arrivals[t]
        self.cum_arr_l = cum_arr.tolist()

        self.y_lab = None
        self.y_lab_key = None
        self._lab_cache = {}
        self.pc_l = None
        self.ca6_l = None
        self.bc_l = None
        self.cba6_l = None

    def set_lab(self, y_lab):
        key = tuple(int(x) for x in y_lab)
        if key == self.y_lab_key:
            return
        cached = self._lab_cache.get(key)
        if cached is not None:
            self.y_lab_key = key
            self.y_lab, self.pc_l, self.ca6_l, self.bc_l, self.cba6_l = cached
            return
        T, N = self.T, self.N
        comp = self.comp
        hist = self.hist
        penalty = self.penalty
        yl = np.asarray(key, dtype=np.float64)
        self.y_lab = yl.copy()
        self.y_lab_key = key

        pipe_cost = np.zeros(T, dtype=np.float64)
        arr6 = np.zeros((T, T), dtype=np.float64)
        for tau in range(T):
            s1 = s2 = s3 = s4 = s5 = s6 = 0.0
            f3_h = np.zeros(T, dtype=np.float64)
            f5_h = np.zeros(T, dtype=np.float64)
            tot = 0.0
            for t in range(tau, T):
                f1 = 1.0 if t == tau else 0.0
                f2 = comp[0, tau, t]
                f3 = yl[t] * s2
                f3_h[t] = f3
                f4 = float(comp[1, tau:t + 1, t] @ f3_h[tau:t + 1])
                f5 = yl[t] * s4
                f5_h[t] = f5
                f6 = float(comp[2, tau:t + 1, t] @ f5_h[tau:t + 1])
                arr6[tau, t] = f6
                s1 += f1 - f2
                s2 += f2 - f3
                s3 += f3 - f4
                s4 += f4 - f5
                s5 += f5 - f6
                s6 += f6
                tot += s1 + s2 + s3 + s4 + s5 + s6
            pipe_cost[tau] = (
                tot / T
                + s1 * penalty[1]
                + s2 * penalty[2]
                + s3 * penalty[3]
                + s4 * penalty[4]
                + s5 * penalty[5]
                + s6 * penalty[6]
            )

        cum_arr6 = np.zeros((T, T), dtype=np.float64)
        for t in range(1, T):
            cum_arr6[:, t] = cum_arr6[:, t - 1] + arr6[:, t - 1]

        s = self.initial.copy()
        f3_h = np.zeros((T, N), dtype=np.float64)
        f5_h = np.zeros((T, N), dtype=np.float64)
        tot = np.zeros(N, dtype=np.float64)
        base_arr6 = np.zeros((N, T), dtype=np.float64)
        for t in range(T):
            f0 = self.arrivals[t]
            f2 = hist[t, :, 0]
            f3 = yl[t] * s[:, 2]
            f3_h[t] = f3
            f4 = hist[t, :, 1] + comp[1, :t + 1, t] @ f3_h[:t + 1]
            f5 = yl[t] * s[:, 4]
            f5_h[t] = f5
            f6 = hist[t, :, 2] + comp[2, :t + 1, t] @ f5_h[:t + 1]
            base_arr6[:, t] = f6
            s[:, 0] += f0
            s[:, 1] -= f2
            s[:, 2] += f2 - f3
            s[:, 3] += f3 - f4
            s[:, 4] += f4 - f5
            s[:, 5] += f5 - f6
            s[:, 6] += f6
            tot += s.sum(axis=1)

        base_cost = tot / T + s @ penalty
        cum_base_arr6 = np.zeros((N, T), dtype=np.float64)
        cum_base_arr6[:, 0] = self.initial[:, 6]
        for t in range(1, T):
            cum_base_arr6[:, t] = cum_base_arr6[:, t - 1] + base_arr6[:, t - 1]

        self.pc_l = pipe_cost.tolist()
        self.ca6_l = cum_arr6.tolist()
        self.bc_l = base_cost.tolist()
        self.cba6_l = cum_base_arr6.tolist()
        if len(self._lab_cache) < 512:
            self._lab_cache[key] = (self.y_lab, self.pc_l, self.ca6_l, self.bc_l, self.cba6_l)

    def eval_clinic(self, i, days):
        m = len(days)
        if m == 0:
            return self.bc_l[i]
        T = self.T
        invT = self.invT
        ca = self.cum_arr_l[i]
        cba6 = self.cba6_l[i]
        pc_l = self.pc_l
        ca6_l = self.ca6_l
        s6_l = self.save6

        cost = self.bc_l[i]
        f1s = [0.0] * m
        prev_ca = 0.0
        for r in range(m):
            tr = days[r]
            c_tr = ca[tr]
            f1 = c_tr - prev_ca
            f1s[r] = f1
            prev_ca = c_tr
            nxt = days[r + 1] if r + 1 < m else T
            cost -= (nxt - tr) * invT * c_tr
            cost += f1 * pc_l[tr]
        cost -= self.p0 * prev_ca

        for s_idx in range(m):
            ts = days[s_idx]
            R = cba6[ts]
            for r in range(s_idx):
                R += f1s[r] * ca6_l[days[r]][ts]
            if s_idx + 1 < m:
                cost -= R * (days[s_idx + 1] - ts) * invT
            else:
                cost -= R * s6_l[ts]
        return cost

    def full_simulate(self, y_fac, y_lab):
        T, N = self.T, self.N
        flow = np.zeros((T, N, 8), dtype=np.float64)
        stock = np.zeros((T, N, 7), dtype=np.float64)
        s = self.initial.copy()
        comp = self.comp
        hist = self.hist
        yl = np.asarray(y_lab, dtype=np.float64)
        yf = np.asarray(y_fac, dtype=np.float64)

        for t in range(T):
            f0 = self.arrivals[t]
            f1 = yf[t] * s[:, 0]
            flow[t, :, 0] = f0
            flow[t, :, 1] = f1
            f2 = hist[t, :, 0] + comp[0, :t + 1, t] @ flow[:t + 1, :, 1]
            flow[t, :, 2] = f2
            f3 = yl[t] * s[:, 2]
            flow[t, :, 3] = f3
            f4 = hist[t, :, 1] + comp[1, :t + 1, t] @ flow[:t + 1, :, 3]
            flow[t, :, 4] = f4
            f5 = yl[t] * s[:, 4]
            flow[t, :, 5] = f5
            f6 = hist[t, :, 2] + comp[2, :t + 1, t] @ flow[:t + 1, :, 5]
            flow[t, :, 6] = f6
            f7 = yf[t] * s[:, 6]
            flow[t, :, 7] = f7

            for k in range(7):
                s[:, k] = s[:, k] + flow[t, :, k] - flow[t, :, k + 1]
            stock[t] = s

        obj = float(stock.sum() / T + np.sum(stock[T - 1] * self.penalty[None, :]))
        return flow, stock, obj


# ---------------------------------------------------------------------------
# Solution State & Operations
# ---------------------------------------------------------------------------

def insert_sorted(days, t):
    res = days[:]
    lo, hi = 0, len(res)
    while lo < hi:
        mid = (lo + hi) >> 1
        if res[mid] < t:
            lo = mid + 1
        else:
            hi = mid
    res.insert(lo, t)
    return res


def remove_sorted(days, t):
    res = days[:]
    res.remove(t)
    return res


def replace_sorted(days, t_old, t_new):
    res = [d for d in days if d != t_old]
    lo, hi = 0, len(res)
    while lo < hi:
        mid = (lo + hi) >> 1
        if res[mid] < t_new:
            lo = mid + 1
        else:
            hi = mid
    res.insert(lo, t_new)
    return res


class SolutionState:
    def __init__(self, T, N, dist_list, radius, couriers, max_stops, budget, week_budget, pipeline, tsp_solver):
        self.T = T
        self.N = N
        self.W1 = min(7, T)
        self.dist = dist_list
        self.radius = radius
        self.couriers = couriers
        self.max_stops = max_stops
        self.budget = budget
        self.week_budget = week_budget
        self.pipe = pipeline
        self.tsp = tsp_solver
        self.lab_dist = dist_list[0][N] + dist_list[N][0]

        self.elig = [[2 * dist_list[0][i] <= radius[t] for i in range(N + 1)] for t in range(T)]

        self.y_lab = [0] * T
        self.routes = [[] for _ in range(T)]
        self.r_lens = [[] for _ in range(T)]
        self.day_dist = [0] * T
        self.week_dist = 0
        self.tot_dist = 0
        self.visit_days = [[] for _ in range(N)]
        self.visited = [[False] * N for _ in range(T)]
        self.clinic_cost = [0.0] * N
        self.tot_obj = 0.0
        self.dirty_vrp = [True] * T

    def clone(self):
        c = SolutionState(
            self.T, self.N, self.dist, self.radius, self.couriers,
            self.max_stops, self.budget, self.week_budget, self.pipe, self.tsp
        )
        c.y_lab = self.y_lab[:]
        c.routes = [[r[:] for r in self.routes[t]] for t in range(self.T)]
        c.r_lens = [self.r_lens[t][:] for t in range(self.T)]
        c.day_dist = self.day_dist[:]
        c.week_dist = self.week_dist
        c.tot_dist = self.tot_dist
        c.visit_days = [d[:] for d in self.visit_days]
        c.visited = [row[:] for row in self.visited]
        c.clinic_cost = self.clinic_cost[:]
        c.tot_obj = self.tot_obj
        c.dirty_vrp = self.dirty_vrp[:]
        return c

    def sync_pipe(self):
        self.pipe.set_lab(self.y_lab)

    def recompute_all(self):
        self.pipe.set_lab(self.y_lab)
        self.visit_days = [[] for _ in range(self.N)]
        self.visited = [[False] * self.N for _ in range(self.T)]
        self.tot_dist = 0
        self.week_dist = 0
        for t in range(self.T):
            d_t = self.lab_dist if self.y_lab[t] else 0
            new_rlens = []
            for r in self.routes[t]:
                rl = route_len(r, self.dist)
                new_rlens.append(rl)
                d_t += rl
                for v in r:
                    self.visited[t][v] = True
                    self.visit_days[v].append(t)
            self.r_lens[t] = new_rlens
            self.day_dist[t] = d_t
            self.tot_dist += d_t
            if t < self.W1:
                self.week_dist += d_t
            if self.y_lab[t] or len(self.routes[t]) > 0:
                self.visited[t][0] = True
                self.visit_days[0].append(t)
            self.dirty_vrp[t] = True

        tot = 0.0
        for i in range(self.N):
            c = self.pipe.eval_clinic(i, self.visit_days[i])
            self.clinic_cost[i] = c
            tot += c
        self.tot_obj = tot

    def can_add_dist(self, t, delta_d):
        if self.tot_dist + delta_d > self.budget:
            return False
        if t < self.W1 and self.week_dist + delta_d > self.week_budget:
            return False
        return True

    def can_change_two_days(self, t1, d1, t2, d2):
        if self.tot_dist + d1 + d2 > self.budget:
            return False
        dw = 0
        if t1 < self.W1:
            dw += d1
        if t2 < self.W1:
            dw += d2
        if self.week_dist + dw > self.week_budget:
            return False
        return True

    def _update_hub_day(self, t):
        should_visit = bool(self.y_lab[t] or len(self.routes[t]) > 0)
        if should_visit != self.visited[t][0]:
            self.visited[t][0] = should_visit
            if should_visit:
                self.visit_days[0] = insert_sorted(self.visit_days[0], t)
            else:
                self.visit_days[0] = remove_sorted(self.visit_days[0], t)
            old_c = self.clinic_cost[0]
            new_c = self.pipe.eval_clinic(0, self.visit_days[0])
            self.clinic_cost[0] = new_c
            self.tot_obj += (new_c - old_c)

    def add_to_route(self, t, r_idx, pos, v, delta_d):
        self.routes[t][r_idx].insert(pos, v)
        self.r_lens[t][r_idx] += delta_d
        self.day_dist[t] += delta_d
        self.tot_dist += delta_d
        if t < self.W1:
            self.week_dist += delta_d
        self.visited[t][v] = True
        self.visit_days[v] = insert_sorted(self.visit_days[v], t)
        old_c = self.clinic_cost[v]
        new_c = self.pipe.eval_clinic(v, self.visit_days[v])
        self.clinic_cost[v] = new_c
        self.tot_obj += (new_c - old_c)
        self.dirty_vrp[t] = True

    def add_new_route(self, t, route, r_len):
        self.routes[t].append(route)
        self.r_lens[t].append(r_len)
        self.day_dist[t] += r_len
        self.tot_dist += r_len
        if t < self.W1:
            self.week_dist += r_len
        for v in route:
            self.visited[t][v] = True
            self.visit_days[v] = insert_sorted(self.visit_days[v], t)
            old_c = self.clinic_cost[v]
            new_c = self.pipe.eval_clinic(v, self.visit_days[v])
            self.clinic_cost[v] = new_c
            self.tot_obj += (new_c - old_c)
        self._update_hub_day(t)
        self.dirty_vrp[t] = True

    def remove_from_route(self, t, r_idx, pos):
        r = self.routes[t][r_idx]
        v = r[pos]
        dd = remove_delta(r, pos, self.dist)
        if len(r) == 1:
            self.routes[t].pop(r_idx)
            self.r_lens[t].pop(r_idx)
        else:
            r.pop(pos)
            self.r_lens[t][r_idx] += dd
        self.day_dist[t] += dd
        self.tot_dist += dd
        if t < self.W1:
            self.week_dist += dd
        self.visited[t][v] = False
        self.visit_days[v] = remove_sorted(self.visit_days[v], t)
        old_c = self.clinic_cost[v]
        new_c = self.pipe.eval_clinic(v, self.visit_days[v])
        self.clinic_cost[v] = new_c
        self.tot_obj += (new_c - old_c)
        self._update_hub_day(t)
        self.dirty_vrp[t] = True
        return dd

    def remove_route(self, t, r_idx):
        r = self.routes[t].pop(r_idx)
        rl = self.r_lens[t].pop(r_idx)
        self.day_dist[t] -= rl
        self.tot_dist -= rl
        if t < self.W1:
            self.week_dist -= rl
        for v in r:
            self.visited[t][v] = False
            self.visit_days[v] = remove_sorted(self.visit_days[v], t)
            old_c = self.clinic_cost[v]
            new_c = self.pipe.eval_clinic(v, self.visit_days[v])
            self.clinic_cost[v] = new_c
            self.tot_obj += (new_c - old_c)
        self._update_hub_day(t)
        self.dirty_vrp[t] = True
        return rl

    def best_insertion_day(self, t, v):
        if self.visited[t][v] or not self.elig[t][v]:
            return 10**9, -2, -1
        best_dd = 10**9
        best_r = -2
        best_p = -1
        ms = self.max_stops[t]
        rad = self.radius[t]
        routes_t = self.routes[t]
        rlens_t = self.r_lens[t]
        dist = self.dist

        for r_idx in range(len(routes_t)):
            dd, pos = best_insert_pos(routes_t[r_idx], rlens_t[r_idx], v, dist, ms, rad)
            if dd < best_dd:
                best_dd = dd
                best_r = r_idx
                best_p = pos

        if len(routes_t) + self.y_lab[t] < self.couriers[t]:
            d_new = dist[0][v] + dist[v][0]
            if d_new <= rad and d_new < best_dd:
                best_dd = d_new
                best_r = -1
                best_p = 0

        return best_dd, best_r, best_p

    def optimize_day_vrp(self, t):
        """Fast intra-day VRP mileage minimization."""
        if not self.dirty_vrp[t]:
            return 0
        self.dirty_vrp[t] = False
        routes = self.routes[t]
        rlens = self.r_lens[t]
        m = len(routes)
        if m == 0:
            return 0
        dist = self.dist
        ms = self.max_stops[t]
        rad = self.radius[t]
        saved = 0

        for idx in range(m):
            nl, nord = self.tsp(routes[idx])
            if nl < rlens[idx]:
                saved += rlens[idx] - nl
                routes[idx] = nord
                rlens[idx] = nl

        for _pass in range(6):
            improved = False
            m = len(routes)

            # Route merge
            merged = False
            for i in range(m):
                for j in range(i + 1, m):
                    if len(routes[i]) + len(routes[j]) <= ms:
                        nl, nord = self.tsp(routes[i] + routes[j])
                        if nl <= rad and nl < rlens[i] + rlens[j]:
                            saved += (rlens[i] + rlens[j]) - nl
                            routes[i] = nord
                            rlens[i] = nl
                            routes.pop(j)
                            rlens.pop(j)
                            improved = True
                            merged = True
                            break
                if merged:
                    break
            if merged:
                continue

            # Relocate 1-0
            for i in range(m):
                ri = routes[i]
                for p in range(len(ri)):
                    v = ri[p]
                    rem_d = remove_delta(ri, p, dist)
                    best_gain = 0
                    best_j = -1
                    best_pos = -1
                    for j in range(m):
                        if i == j or len(routes[j]) >= ms:
                            continue
                        ins_d, pos = best_insert_pos(routes[j], rlens[j], v, dist, ms, rad)
                        if ins_d < 10**8:
                            gain = -(rem_d + ins_d)
                            if gain > best_gain:
                                best_gain = gain
                                best_j = j
                                best_pos = pos
                    if best_j != -1:
                        routes[best_j].insert(best_pos, v)
                        nl_j, nord_j = self.tsp(routes[best_j])
                        routes[best_j] = nord_j
                        gain_actual = rlens[i] + rlens[best_j] - nl_j
                        rlens[best_j] = nl_j
                        if len(ri) == 1:
                            routes.pop(i)
                            rlens.pop(i)
                        else:
                            ri.pop(p)
                            nl_i, nord_i = self.tsp(ri)
                            routes[i] = nord_i
                            rlens[i] = nl_i
                            gain_actual -= nl_i
                        saved += gain_actual
                        improved = True
                        break
                if improved:
                    break
            if improved:
                continue

            # Filtered 1-1 swap
            for i in range(m):
                ri = routes[i]
                ki = len(ri)
                for j in range(i + 1, m):
                    rj = routes[j]
                    kj = len(rj)
                    cur_sum = rlens[i] + rlens[j]
                    found_swap = False
                    for pi in range(ki):
                        vi = ri[pi]
                        pi_prev = ri[pi - 1] if pi > 0 else 0
                        pi_next = ri[pi + 1] if pi + 1 < ki else 0
                        old_i = dist[pi_prev][vi] + dist[vi][pi_next]
                        for pj in range(kj):
                            vj = rj[pj]
                            pj_prev = rj[pj - 1] if pj > 0 else 0
                            pj_next = rj[pj + 1] if pj + 1 < kj else 0
                            old_j = dist[pj_prev][vj] + dist[vj][pj_next]
                            new_i = dist[pi_prev][vj] + dist[vj][pi_next]
                            new_j = dist[pj_prev][vi] + dist[vi][pj_next]
                            if (new_i - old_i) + (new_j - old_j) > 4:
                                continue
                            ni = ri[:pi] + [vj] + ri[pi + 1:]
                            nj = rj[:pj] + [vi] + rj[pj + 1:]
                            li, oi = self.tsp(ni)
                            if li > rad:
                                continue
                            lj, oj = self.tsp(nj)
                            if lj > rad:
                                continue
                            if li + lj < cur_sum:
                                saved += cur_sum - (li + lj)
                                routes[i] = oi
                                rlens[i] = li
                                routes[j] = oj
                                rlens[j] = lj
                                improved = True
                                found_swap = True
                                break
                        if found_swap:
                            break
                    if found_swap:
                        break
                if improved:
                    break

            if not improved:
                break

        if saved > 0:
            self.day_dist[t] -= saved
            self.tot_dist -= saved
            if t < self.W1:
                self.week_dist -= saved
        return saved


# ---------------------------------------------------------------------------
# Fast Lagrangian Greedy Fill & Ratio-Optimal Budget Repair
# ---------------------------------------------------------------------------

def build_candidate_cluster_route(state, t, seed, gains_t, neighbors, lam_t, rng=None):
    ms = state.max_stops[t]
    rad = state.radius[t]
    dist = state.dist
    route = [seed]
    r_len = dist[0][seed] + dist[seed][0]
    if r_len > rad:
        return None, 0, 0.0
    total_gain = gains_t[seed]
    in_route = {seed}

    cands = []
    seen = {seed}
    for u in neighbors[seed][:28]:
        if not state.visited[t][u] and state.elig[t][u] and gains_t[u] > 1e-6:
            cands.append(u)
            seen.add(u)

    while len(route) < ms:
        best_score = 1e-7
        best_u = -1
        best_pos = -1
        best_dd = 0
        for u in cands:
            if u in in_route:
                continue
            dd, pos = best_insert_pos(route, r_len, u, dist, ms, rad)
            if dd < 10**8:
                g = gains_t[u]
                sc = g - lam_t * dd
                if rng is not None:
                    sc *= (0.95 + 0.10 * rng.random())
                if sc > best_score:
                    best_score = sc
                    best_u = u
                    best_pos = pos
                    best_dd = dd
        if best_u == -1:
            break
        route.insert(best_pos, best_u)
        r_len += best_dd
        total_gain += gains_t[best_u]
        in_route.add(best_u)
        for w in neighbors[best_u][:10]:
            if w not in seen and not state.visited[t][w] and state.elig[t][w] and gains_t[w] > 1e-6:
                cands.append(w)
                seen.add(w)

    nl, nord = state.tsp(route)
    if nl <= rad:
        return nord, nl, total_gain
    return route, r_len, total_gain


def greedy_fill(state, neighbors, lam_tot=0.05, lam_wk=0.08, rng=None, max_iters=3000):
    """Lagrangian net-value greedy insertion + cluster route creation."""
    state.sync_pipe()
    T, N = state.T, state.N
    W1 = state.W1

    gains = [[0.0] * N for _ in range(T)]
    day_dirty = [True] * T
    day_best = [None] * T

    def refresh_clinic(i):
        base = state.clinic_cost[i]
        days = state.visit_days[i]
        for td in range(T):
            old_g = gains[td][i]
            if not state.visited[td][i] and state.elig[td][i]:
                new_g = base - state.pipe.eval_clinic(i, insert_sorted(days, td))
            else:
                new_g = 0.0
            gains[td][i] = new_g
            if not day_dirty[td]:
                if new_g > old_g + 1e-9:
                    day_dirty[td] = True
                elif day_best[td] is not None:
                    act = day_best[td][1]
                    if (act[0] == 'ins' and act[4] == i) or (act[0] == 'new' and i in act[2]):
                        day_dirty[td] = True

    for i in range(1, N):
        refresh_clinic(i)

    for _ in range(max_iters):
        rem_tot = state.budget - state.tot_dist
        if rem_tot < 2:
            break
        rem_wk = state.week_budget - state.week_dist

        best_score = 1e-6
        best_action = None

        for t in range(T):
            rem_t = min(rem_tot, rem_wk) if t < W1 else rem_tot
            if rem_t < 2:
                day_best[t] = None
                continue

            need_recomp = day_dirty[t]
            if not need_recomp and day_best[t] is not None:
                act = day_best[t][1]
                cost_d = act[5] if act[0] == 'ins' else act[3]
                if cost_d > rem_t:
                    need_recomp = True

            if need_recomp:
                day_dirty[t] = False
                lam_t = (lam_tot + lam_wk) if t < W1 else lam_tot
                gains_t = gains[t]
                routes_t = state.routes[t]
                rlens_t = state.r_lens[t]
                ms = state.max_stops[t]
                rad = state.radius[t]
                d_best_sc = 1e-6
                d_best_act = None

                has_room = [r_idx for r_idx in range(len(routes_t)) if len(routes_t[r_idx]) < ms]
                if has_room:
                    for i in range(1, N):
                        g = gains_t[i]
                        if g <= 1e-6:
                            continue
                        best_dd = rem_t + 1
                        best_r = -1
                        best_p = -1
                        for r_idx in has_room:
                            dd, pos = best_insert_pos(routes_t[r_idx], rlens_t[r_idx], i, state.dist, ms, rad)
                            if dd < best_dd:
                                best_dd = dd
                                best_r = r_idx
                                best_p = pos
                        if best_r != -1:
                            if t < W1:
                                sc = (g - lam_t * best_dd) / max(best_dd, 1.0) if g > lam_t * best_dd else g / (best_dd * 10.0 + 10.0)
                            else:
                                sc = g - lam_t * best_dd
                                if sc <= 0.0:
                                    sc = g / (best_dd + 20.0) * 0.01
                            if rng is not None:
                                sc *= (0.96 + 0.08 * rng.random())
                            if sc > d_best_sc:
                                d_best_sc = sc
                                d_best_act = ('ins', t, best_r, best_p, i, best_dd)

                if len(routes_t) + state.y_lab[t] < state.couriers[t] and rem_t >= 10:
                    top_seeds = []
                    for i in range(1, N):
                        g = gains_t[i]
                        if g > 1e-6:
                            d0 = state.dist[0][i]
                            if 2 * d0 <= min(rad, rem_t):
                                key_s = g - lam_t * d0 if t >= W1 else g / (d0 + 4.0)
                                top_seeds.append((key_s, i))
                    top_seeds.sort(reverse=True)
                    for _, seed in top_seeds[:6]:
                        route, rl, tg = build_candidate_cluster_route(state, t, seed, gains_t, neighbors, lam_t, rng)
                        if route is not None and rl <= rem_t and tg > 1e-6:
                            if t < W1:
                                sc = (tg - lam_t * rl) / max(rl, 1.0) if tg > lam_t * rl else tg / (rl * 10.0 + 10.0)
                            else:
                                sc = (tg - lam_t * rl) / len(route)
                                if sc <= 0.0:
                                    sc = tg / (rl + 20.0) * 0.01
                            if rng is not None:
                                sc *= (0.96 + 0.08 * rng.random())
                            if sc > d_best_sc:
                                d_best_sc = sc
                                d_best_act = ('new', t, route, rl)

                day_best[t] = (d_best_sc, d_best_act) if d_best_act is not None else None

            if day_best[t] is not None and day_best[t][0] > best_score:
                best_score = day_best[t][0]
                best_action = day_best[t][1]

        if best_action is None:
            break

        if best_action[0] == 'ins':
            _, t, r_idx, pos, v, dd = best_action
            state.add_to_route(t, r_idx, pos, v, dd)
            day_dirty[t] = True
            refresh_clinic(v)
        else:
            _, t, route, rl = best_action
            state.add_new_route(t, route, rl)
            day_dirty[t] = True
            for v in route:
                refresh_clinic(v)


def repair_feasible(state, neighbors):
    """Repair budget/week_budget violations using both single-visit and whole-route drops, then refill."""
    state.sync_pipe()
    for t in range(state.T):
        state.optimize_day_vrp(t)

    while state.tot_dist > state.budget or state.week_dist > state.week_budget:
        need_wk = state.week_dist > state.week_budget
        excess = (state.week_dist - state.week_budget) if need_wk else (state.tot_dist - state.budget)
        day_lim = state.W1 if need_wk else state.T

        best_ratio = 1e18
        best_action = None

        for t in range(day_lim):
            for ri, r in enumerate(state.routes[t]):
                rl = state.r_lens[t][ri]
                r_loss = 0.0
                for p, v in enumerate(r):
                    loss = state.pipe.eval_clinic(v, remove_sorted(state.visit_days[v], t)) - state.clinic_cost[v]
                    r_loss += loss
                    freed = -remove_delta(r, p, state.dist)
                    if freed > 0:
                        eff_f = min(freed, excess)
                        ratio = loss / eff_f
                        if ratio < best_ratio:
                            best_ratio = ratio
                            best_action = ('node', t, ri, p)
                if rl > 0 and len(r) > 1:
                    eff_rl = min(rl, excess)
                    ratio_r = r_loss / eff_rl
                    if ratio_r < best_ratio:
                        best_ratio = ratio_r
                        best_action = ('route', t, ri)

        if best_action is None:
            break
        if best_action[0] == 'node':
            _, t, ri, p = best_action
            state.remove_from_route(t, ri, p)
            state.optimize_day_vrp(t)
        else:
            _, t, ri = best_action
            state.remove_route(t, ri)

    for t in range(state.T):
        state.optimize_day_vrp(t)
    greedy_fill(state, neighbors, lam_tot=0.04, lam_wk=0.06)


# ---------------------------------------------------------------------------
# Day-Level Set Packing MILP (Gurobi) + Elite Archive + Optional LP Pricing
# ---------------------------------------------------------------------------

def solve_day_sp(state, t, neighbors, rng, elite_archive, lam_t=0.06, exact_budget=False,
                 max_pool=1650, do_pricing=False, time_limit=0.45, noise_scale=0.0):
    """Exact day-t Set Packing with elite archive, multi-lambda clusters, k-NN cores & optional LP pricing."""
    if not HAS_GUROBI:
        return False
    state.sync_pipe()
    N = state.N
    ms = state.max_stops[t]
    rad = state.radius[t]
    K = state.couriers[t] - state.y_lab[t]
    if K <= 0:
        return False
    dist = state.dist

    cur_clinic_dist = sum(state.r_lens[t])
    if exact_budget:
        rem_tot = state.budget - (state.tot_dist - cur_clinic_dist)
        if t < state.W1:
            rem_wk = state.week_budget - (state.week_dist - cur_clinic_dist)
            day_dist_cap = min(rem_tot, rem_wk)
        else:
            day_dist_cap = rem_tot
        if day_dist_cap < 0:
            return False

    # 1. Exact marginal gain g[i] for every eligible clinic i on day t
    g = [0.0] * N
    elig_pos = []
    for i in range(1, N):
        if not state.elig[t][i]:
            continue
        days = state.visit_days[i]
        if state.visited[t][i]:
            c_with = state.clinic_cost[i]
            c_without = state.pipe.eval_clinic(i, remove_sorted(days, t))
            gi = c_without - c_with
        else:
            c_without = state.clinic_cost[i]
            c_with = state.pipe.eval_clinic(i, insert_sorted(days, t))
            gi = c_without - c_with
        g[i] = gi
        if gi > 1e-6:
            elig_pos.append(i)

    if not elig_pos:
        if state.routes[t]:
            while state.routes[t]:
                state.remove_route(t, len(state.routes[t]) - 1)
            return True
        return False

    pool = {}  # key (sorted tuple) -> (profit, r_len, route_order)
    cur_keys = set()

    def add_route(nodes):
        k_n = len(nodes)
        if k_n == 0 or k_n > ms:
            return False
        key = tuple(sorted(nodes))
        if key in pool:
            return False
        rl, nord = state.tsp(key)
        if rl <= rad:
            prof = sum(g[u] for u in nord) - lam_t * rl
            if prof > 1e-7 or key in cur_keys:
                pool[key] = (prof, rl, nord)
                return True
        return False

    # 2a. Current routes + 1-drop + 1-swap + 1-add + pairwise merges
    for r in state.routes[t]:
        k = tuple(sorted(r))
        cur_keys.add(k)
        add_route(r)
        if len(r) > 1:
            for idx in range(len(r)):
                add_route(r[:idx] + r[idx + 1:])
        for idx in range(len(r)):
            v = r[idx]
            base_nodes = r[:idx] + r[idx + 1:]
            base_set = set(base_nodes)
            cnt = 0
            for u in neighbors[v][:14]:
                if u not in base_set and g[u] > 1e-6 and state.elig[t][u]:
                    add_route(base_nodes + [u])
                    cnt += 1
                    if cnt >= 4:
                        break
        if len(r) < ms:
            r_set = set(r)
            for v in r:
                for u in neighbors[v][:8]:
                    if u not in r_set and g[u] > 1e-6 and state.elig[t][u]:
                        add_route(r + [u])
                        break

    if len(state.routes[t]) >= 2:
        for i in range(len(state.routes[t])):
            ri = state.routes[t][i]
            for j in range(i + 1, len(state.routes[t])):
                rj = state.routes[t][j]
                if len(ri) + len(rj) <= ms:
                    add_route(ri + rj)

    # 2b. Re-inject elite routes from archive for day t
    arch_t = elite_archive[t]
    for key, (rl, nord) in arch_t.items():
        if key not in pool and len(key) <= ms and rl <= rad:
            prof = sum(g[u] for u in key) - lam_t * rl
            if prof > 1e-7:
                pool[key] = (prof, rl, nord)

    lam_proxy = lam_t if lam_t > 1e-4 else 0.06
    scored_seeds = sorted(
        elig_pos,
        key=lambda u: g[u] - lam_proxy * (dist[0][u] * 0.45),
        reverse=True
    )

    # 2c. Compact spatial k-NN core routes around top seeds
    for seed in scored_seeds[:min(65, len(scored_seeds))]:
        core = [seed]
        for u in neighbors[seed][:14]:
            if g[u] > 1e-6 and state.elig[t][u]:
                core.append(u)
                if len(core) == ms:
                    break
        if len(core) >= 2:
            add_route(core)

    def build_greedy_cluster(seed, g_vec, lam_eff, noise=0.0, nbr_k=26, min_red=1e-7, dual_mu=0.0):
        route = [seed]
        r_len = dist[0][seed] + dist[seed][0]
        if r_len > rad:
            return 0
        in_r = {seed}
        cands = []
        seen = {seed}
        for u in neighbors[seed][:nbr_k]:
            if g_vec[u] > 1e-6 and state.elig[t][u]:
                cands.append(u)
                seen.add(u)
        added = 0
        red_sum = g_vec[seed]
        if red_sum - lam_eff * r_len - dual_mu > min_red:
            if add_route(route):
                added += 1
        while len(route) < ms:
            best_sc = 1e-7
            best_u = -1
            best_pos = -1
            best_dd = 0
            for u in cands:
                if u in in_r:
                    continue
                dd, pos = best_insert_pos(route, r_len, u, dist, ms, rad)
                if dd < 10**8:
                    sc = g_vec[u] - lam_eff * dd
                    if noise > 0.0:
                        sc *= (1.0 + rng.uniform(-noise, noise))
                    if sc > best_sc:
                        best_sc = sc
                        best_u = u
                        best_pos = pos
                        best_dd = dd
            if best_u == -1:
                break
            route.insert(best_pos, best_u)
            r_len += best_dd
            red_sum += g_vec[best_u]
            in_r.add(best_u)
            if red_sum - lam_eff * r_len - dual_mu > min_red:
                if add_route(route):
                    added += 1
            for w in neighbors[best_u][:8]:
                if w not in seen and g_vec[w] > 1e-6 and state.elig[t][w]:
                    cands.append(w)
                    seen.add(w)
        return added

    # 2d. Multi-lambda greedy clusters
    init_cap = max_pool - (350 if do_pricing else 0)
    for seed in scored_seeds[:min(70, len(scored_seeds))]:
        build_greedy_cluster(seed, g, lam_proxy, noise=noise_scale, nbr_k=24)
        if len(pool) >= init_cap - 250:
            break
    for seed in scored_seeds[:min(50, len(scored_seeds))]:
        build_greedy_cluster(seed, g, lam_proxy * 0.45, noise=noise_scale, nbr_k=24)
        if len(pool) >= init_cap - 100:
            break
    for seed in scored_seeds[:min(45, len(scored_seeds))]:
        build_greedy_cluster(seed, g, lam_proxy * 1.45, noise=max(0.20, noise_scale), nbr_k=28)
        if len(pool) >= init_cap:
            break

    # 2e. Optional 1-round LP Dual Column Generation Pricing
    if do_pricing and len(pool) < max_pool - 60 and not exact_budget:
        items_lp = list(pool.items())
        if len(items_lp) <= 1800:
            try:
                lp = gp.Model()
                lp.Params.OutputFlag = 0
                lp.Params.Threads = 2
                n_lp = len(items_lp)
                zl = lp.addVars(n_lp, lb=0.0, ub=1.0, vtype=gp.GRB.CONTINUOUS)
                lp.setObjective(gp.quicksum(items_lp[j][1][0] * zl[j] for j in range(n_lp)), gp.GRB.MAXIMIZE)
                c_k = lp.addConstr(gp.quicksum(zl[j] for j in range(n_lp)) <= K)
                node_constrs = {}
                node_vars = {}
                for j, (key, _) in enumerate(items_lp):
                    for u in key:
                        node_vars.setdefault(u, []).append(j)
                for u, jlist in node_vars.items():
                    node_constrs[u] = lp.addConstr(gp.quicksum(zl[j] for j in jlist) <= 1.0)
                lp.optimize()
                if lp.Status == gp.GRB.OPTIMAL:
                    mu_dual = max(0.0, float(c_k.Pi))
                    g_red = [0.0] * N
                    red_seeds = []
                    for u in elig_pos:
                        pi_u = max(0.0, float(node_constrs[u].Pi)) if u in node_constrs else 0.0
                        gr = g[u] - pi_u
                        g_red[u] = gr
                        if gr > 1e-4:
                            red_seeds.append(u)
                    if red_seeds:
                        red_seeds.sort(key=lambda u: g_red[u] - lam_proxy * (dist[0][u] * 0.4), reverse=True)
                        for seed in red_seeds[:min(55, len(red_seeds))]:
                            build_greedy_cluster(
                                seed, g_red, lam_t, noise=0.0, nbr_k=26, min_red=1e-4, dual_mu=mu_dual
                            )
                            if len(pool) >= max_pool:
                                break
            except Exception:
                pass

    # Trim pool strictly <= 1920 (safe under Gurobi 2000-var restricted limit)
    items = list(pool.items())
    if len(items) > 1920:
        cur_items = [x for x in items if x[0] in cur_keys]
        other_items = [x for x in items if x[0] not in cur_keys]
        other_items.sort(key=lambda x: x[1][0], reverse=True)
        items = cur_items + other_items[:1920 - len(cur_items)]

    # 3. Solve Exact Set Packing MILP with Gurobi
    try:
        m = gp.Model()
        m.Params.OutputFlag = 0
        m.Params.Threads = 2
        m.Params.TimeLimit = time_limit
        m.Params.MIPGap = 1e-4

        n_vars = len(items)
        z = m.addVars(n_vars, vtype=gp.GRB.BINARY)
        m.setObjective(gp.quicksum(items[j][1][0] * z[j] for j in range(n_vars)), gp.GRB.MAXIMIZE)
        m.addConstr(gp.quicksum(z[j] for j in range(n_vars)) <= K)
        if exact_budget:
            m.addConstr(gp.quicksum(items[j][1][1] * z[j] for j in range(n_vars)) <= day_dist_cap)

        node_to_vars = {}
        for j, (key, _) in enumerate(items):
            for u in key:
                node_to_vars.setdefault(u, []).append(j)
        for u, jlist in node_to_vars.items():
            if len(jlist) > 1:
                m.addConstr(gp.quicksum(z[j] for j in jlist) <= 1)

        for j, (key, _) in enumerate(items):
            z[j].Start = 1.0 if key in cur_keys else 0.0

        m.optimize()
        if m.SolCount == 0:
            return False

        new_routes = []
        new_rlens = []
        for j in range(n_vars):
            if z[j].X > 0.5:
                key = items[j][0]
                _, rl, nord = items[j][1]
                new_routes.append(list(nord))
                new_rlens.append(rl)
                if len(arch_t) < 250:
                    arch_t[key] = (rl, tuple(nord))
    except Exception:
        return False

    new_keys = set(tuple(sorted(r)) for r in new_routes)
    if new_keys == cur_keys:
        return False

    while state.routes[t]:
        state.remove_route(t, len(state.routes[t]) - 1)
    for r, rl in zip(new_routes, new_rlens):
        state.add_new_route(t, r, rl)
    return True


# ---------------------------------------------------------------------------
# Lagrangian Cross-Day Moves (breaks submodular & full-capacity lock-in)
# ---------------------------------------------------------------------------

def lagrangian_cross_day_moves(state, neighbors, lam_tot, lam_wk, deadline):
    """Fast cross-day single-clinic shifts and spatially-filtered 2-clinic swaps in Lagrangian objective."""
    state.sync_pipe()
    T, N, W1 = state.T, state.N, state.W1
    dist = state.dist
    moves = 0

    # 1. Spatially-filtered 2-clinic cross-day swap: (v on t1) <-> (u on t2)
    # Works even when BOTH days are at 100% courier & stop capacity!
    # Build fast lookup pos_map[t][v] = (r_idx, pos)
    pos_map = [{} for _ in range(T)]
    for t in range(T):
        for ri, r in enumerate(state.routes[t]):
            for p, v in enumerate(r):
                pos_map[t][v] = (ri, p)

    for v in range(1, N):
        if time.time() >= deadline:
            break
        days_v = state.visit_days[v][:]
        if not days_v:
            continue
        nbrs_v = neighbors[v][:20]
        for t1 in days_v:
            loc1 = pos_map[t1].get(v)
            if loc1 is None:
                continue
            r1_idx, p1 = loc1
            r1 = state.routes[t1][r1_idx]
            k1 = len(r1)
            prev1 = r1[p1 - 1] if p1 > 0 else 0
            nxt1 = r1[p1 + 1] if p1 + 1 < k1 else 0
            old_e1 = dist[prev1][v] + dist[v][nxt1]
            rl1 = state.r_lens[t1][r1_idx]
            rad1 = state.radius[t1]
            lam1 = lam_tot + (lam_wk if t1 < W1 else 0.0)
            old_cv = state.clinic_cost[v]
            cur_dv = state.visit_days[v]

            best_dl = -1e-5
            best_swap = None

            for u in nbrs_v:
                if state.visited[t1][u] or not state.elig[t1][u]:
                    continue
                dd1 = dist[prev1][u] + dist[u][nxt1] - old_e1
                if rl1 + dd1 > rad1:
                    continue
                days_u = state.visit_days[u]
                old_cu = state.clinic_cost[u]
                for t2 in days_u:
                    if t2 == t1 or state.visited[t2][v] or not state.elig[t2][v]:
                        continue
                    loc2 = pos_map[t2].get(u)
                    if loc2 is None:
                        continue
                    r2_idx, p2 = loc2
                    r2 = state.routes[t2][r2_idx]
                    k2 = len(r2)
                    prev2 = r2[p2 - 1] if p2 > 0 else 0
                    nxt2 = r2[p2 + 1] if p2 + 1 < k2 else 0
                    dd2 = dist[prev2][v] + dist[v][nxt2] - (dist[prev2][u] + dist[u][nxt2])
                    if state.r_lens[t2][r2_idx] + dd2 > state.radius[t2]:
                        continue
                    lam2 = lam_tot + (lam_wk if t2 < W1 else 0.0)
                    new_cv = state.pipe.eval_clinic(v, replace_sorted(cur_dv, t1, t2))
                    new_cu = state.pipe.eval_clinic(u, replace_sorted(days_u, t2, t1))
                    dl = (new_cv - old_cv) + (new_cu - old_cu) + lam1 * dd1 + lam2 * dd2
                    if dl < best_dl:
                        best_dl = dl
                        best_swap = (u, t2, r2_idx, p2, dd1, dd2, new_cv, new_cu)

            if best_swap is not None:
                u, t2, r2_idx, p2, dd1, dd2, new_cv, new_cu = best_swap
                # Execute swap
                r1[p1] = u
                state.r_lens[t1][r1_idx] += dd1
                state.day_dist[t1] += dd1
                state.tot_dist += dd1
                if t1 < W1:
                    state.week_dist += dd1
                state.routes[t2][r2_idx][p2] = v
                state.r_lens[t2][r2_idx] += dd2
                state.day_dist[t2] += dd2
                state.tot_dist += dd2
                if t2 < W1:
                    state.week_dist += dd2

                state.visited[t1][v] = False
                state.visited[t1][u] = True
                state.visited[t2][u] = False
                state.visited[t2][v] = True
                state.visit_days[v] = replace_sorted(state.visit_days[v], t1, t2)
                state.visit_days[u] = replace_sorted(state.visit_days[u], t2, t1)
                state.tot_obj += (new_cv - state.clinic_cost[v]) + (new_cu - state.clinic_cost[u])
                state.clinic_cost[v] = new_cv
                state.clinic_cost[u] = new_cu
                state.dirty_vrp[t1] = True
                state.dirty_vrp[t2] = True
                del pos_map[t1][v]
                pos_map[t1][u] = (r1_idx, p1)
                del pos_map[t2][u]
                pos_map[t2][v] = (r2_idx, p2)
                moves += 1

    # 2. Single-clinic temporal shift (v: t1 -> t2) to any day with open capacity
    open_days = [
        t for t in range(T)
        if (len(state.routes[t]) + state.y_lab[t] < state.couriers[t])
        or any(len(r) < state.max_stops[t] for r in state.routes[t])
    ]
    if open_days and time.time() < deadline:
        for v in range(1, N):
            if time.time() >= deadline:
                break
            days_v = state.visit_days[v][:]
            for t1 in days_v:
                if not state.visited[t1][v]:
                    continue
                r1_idx = -1
                p1 = -1
                for ri, r in enumerate(state.routes[t1]):
                    if v in r:
                        r1_idx = ri
                        p1 = r.index(v)
                        break
                if r1_idx == -1:
                    continue
                rem_d = remove_delta(state.routes[t1][r1_idx], p1, dist)
                lam1 = lam_tot + (lam_wk if t1 < W1 else 0.0)
                old_c = state.clinic_cost[v]
                cur_days = state.visit_days[v]

                best_dl = -1e-5
                best_mv = None
                for t2 in open_days:
                    if t2 == t1 or state.visited[t2][v] or not state.elig[t2][v]:
                        continue
                    ins_d, r2_idx, p2 = state.best_insertion_day(t2, v)
                    if r2_idx == -2:
                        continue
                    lam2 = lam_tot + (lam_wk if t2 < W1 else 0.0)
                    new_c = state.pipe.eval_clinic(v, replace_sorted(cur_days, t1, t2))
                    dl = (new_c - old_c) + lam1 * rem_d + lam2 * ins_d
                    if dl < best_dl:
                        best_dl = dl
                        best_mv = (t2, r2_idx, p2, ins_d)

                if best_mv is not None:
                    t2, r2_idx, p2, ins_d = best_mv
                    state.remove_from_route(t1, r1_idx, p1)
                    if r2_idx == -1:
                        state.add_new_route(t2, [v], ins_d)
                    else:
                        state.add_to_route(t2, r2_idx, p2, v, ins_d)
                    moves += 1

    return moves


# ---------------------------------------------------------------------------
# Coupled Lab Schedule Optimization (with Set Packing)
# ---------------------------------------------------------------------------

def optimize_lab_schedule_sp(state, neighbors, rng, elite_archive, deadline):
    """Optimize y_lab using Day-Level Set Packing when adding/dropping/swapping lab days."""
    state.sync_pipe()
    T = state.T
    improved = False

    # 1. Pre-screen active lab days by fixed-clinic drop cost; test cheapest ones first
    drop_cands = []
    for t in range(T):
        if state.y_lab[t] == 1:
            yl2 = state.y_lab[:]
            yl2[t] = 0
            state.pipe.set_lab(yl2)
            obj2 = sum(state.pipe.eval_clinic(i, state.visit_days[i]) for i in range(state.N))
            drop_cands.append((obj2 - state.tot_obj, t))
    state.sync_pipe()
    drop_cands.sort()

    for fixed_diff, t in drop_cands:
        if time.time() >= deadline:
            break
        if fixed_diff > 110.0:
            break
        if state.y_lab[t] == 0:
            continue
        cand = state.clone()
        cand.y_lab[t] = 0
        cand.recompute_all()
        solve_day_sp(cand, t, neighbors, rng, elite_archive, lam_t=0.0, exact_budget=True, max_pool=1500, do_pricing=False)
        greedy_fill(cand, neighbors, lam_tot=0.04, lam_wk=0.06)
        if cand.tot_obj < state.tot_obj - 1e-4:
            state.__dict__.update(cand.__dict__)
            improved = True
        else:
            state.sync_pipe()

    # 2. Try adding each inactive eligible lab day
    for t in range(T):
        if time.time() >= deadline:
            break
        if state.y_lab[t] == 0 and state.elig[t][state.N]:
            cand = state.clone()
            if len(cand.routes[t]) >= cand.couriers[t]:
                best_ri = -1
                best_loss = 1e18
                for ri, r in enumerate(cand.routes[t]):
                    loss = sum(cand.pipe.eval_clinic(v, remove_sorted(cand.visit_days[v], t)) - cand.clinic_cost[v] for v in r)
                    if loss < best_loss:
                        best_loss = loss
                        best_ri = ri
                if best_ri != -1:
                    cand.remove_route(t, best_ri)
            cand.y_lab[t] = 1
            cand.recompute_all()
            repair_feasible(cand, neighbors)
            solve_day_sp(cand, t, neighbors, rng, elite_archive, lam_t=0.0, exact_budget=True, max_pool=1400, do_pricing=False)
            if cand.tot_obj < state.tot_obj - 1e-4:
                state.__dict__.update(cand.__dict__)
                improved = True
            else:
                state.sync_pipe()

    # 3. Try swapping active lab day t1 -> inactive eligible lab day t2
    for t1 in range(T):
        if time.time() >= deadline:
            break
        if state.y_lab[t1] == 0:
            continue
        for t2 in range(T):
            if state.y_lab[t2] == 1 or not state.elig[t2][state.N]:
                continue
            if len(state.routes[t2]) >= state.couriers[t2]:
                continue
            if not state.can_change_two_days(t1, -state.lab_dist, t2, state.lab_dist):
                continue
            yl_test = state.y_lab[:]
            yl_test[t1] = 0
            yl_test[t2] = 1
            state.pipe.set_lab(yl_test)
            new_tot = sum(state.pipe.eval_clinic(i, state.visit_days[i]) for i in range(state.N))
            if new_tot < state.tot_obj - 1e-4:
                state.y_lab = yl_test
                state.recompute_all()
                improved = True
                break
            else:
                state.pipe.set_lab(state.y_lab)

    return improved


# ---------------------------------------------------------------------------
# Exact Feasible Polish (Exact-Budget Set Packing + Local Search)
# ---------------------------------------------------------------------------

def exact_polish(state, neighbors, rng, elite_archive, deadline, do_all_days=True):
    """Exact-budget Day-Level Set Packing + VRP + strict-drop polish."""
    state.sync_pipe()
    T = state.T
    for t in range(T):
        state.optimize_day_vrp(t)
    greedy_fill(state, neighbors, lam_tot=0.04, lam_wk=0.06)

    order = list(range(T - 1, -1, -1)) if do_all_days else ([31, 30, 29, 25, 24, 23, 22, 21, 20] + list(range(6, -1, -1)))
    for t in order:
        if time.time() >= deadline:
            break
        if solve_day_sp(state, t, neighbors, rng, elite_archive, lam_t=0.0, exact_budget=True, max_pool=1650, do_pricing=False, time_limit=0.4):
            state.optimize_day_vrp(t)

    dropped = False
    for t in range(T):
        ri = 0
        while ri < len(state.routes[t]):
            r = state.routes[t][ri]
            p = 0
            while p < len(r):
                v = r[p]
                new_c = state.pipe.eval_clinic(v, remove_sorted(state.visit_days[v], t))
                if new_c < state.clinic_cost[v] - 1e-7:
                    state.remove_from_route(t, ri, p)
                    dropped = True
                    if ri >= len(state.routes[t]) or state.routes[t][ri] is not r:
                        break
                else:
                    p += 1
            else:
                ri += 1
    if dropped:
        greedy_fill(state, neighbors, lam_tot=0.04, lam_wk=0.06)


# ---------------------------------------------------------------------------
# Independent Feasibility Verifier & Export
# ---------------------------------------------------------------------------

def build_arcs_and_verify(state, inst, data):
    T = inst["days"]
    L = inst["locations"]
    N = L - 1
    dist = data["distance"].astype(np.int64)
    radius = data["radius"].astype(np.int64)
    couriers = data["couriers"].astype(np.int64)
    max_stops = data["max_stops"].astype(np.int64)
    B = int(inst["budget"])
    B1 = int(inst["week_budget"])
    W1 = min(7, T)

    arc_days = []
    arc_from = []
    arc_to = []

    y_fac = np.zeros((T, N), dtype=np.float64)
    y_lab = np.zeros(T, dtype=np.float64)

    tot_d = 0
    wk_d = 0

    for t in range(T):
        n_routes = len(state.routes[t]) + (1 if state.y_lab[t] else 0)
        assert n_routes <= couriers[t], f"Day {t}: couriers {n_routes} > {couriers[t]}"
        seen_day = set()
        d_t = 0

        if state.y_lab[t]:
            assert 2 * dist[0, N] <= radius[t], f"Day {t}: lab ineligible"
            arc_days.extend([t, t])
            arc_from.extend([0, N])
            arc_to.extend([N, 0])
            d_t += int(dist[0, N] + dist[N, 0])
            y_lab[t] = 1.0

        for r in state.routes[t]:
            assert 1 <= len(r) <= max_stops[t], f"Day {t}: route stops {len(r)} > {max_stops[t]}"
            r_d = 0
            prev = 0
            for v in r:
                assert 1 <= v < N, f"Invalid clinic {v}"
                assert v not in seen_day, f"Day {t}: duplicate clinic {v}"
                assert 2 * dist[0, v] <= radius[t], f"Day {t}: clinic {v} ineligible"
                seen_day.add(v)
                y_fac[t, v] = 1.0
                arc_days.append(t)
                arc_from.append(prev)
                arc_to.append(v)
                r_d += int(dist[prev, v])
                prev = v
            arc_days.append(t)
            arc_from.append(prev)
            arc_to.append(0)
            r_d += int(dist[prev, 0])
            assert r_d <= radius[t], f"Day {t}: route length {r_d} > {radius[t]}"
            d_t += r_d

        if n_routes > 0:
            y_fac[t, 0] = 1.0

        tot_d += d_t
        if t < W1:
            wk_d += d_t

    assert tot_d <= B, f"Total dist {tot_d} > {B}"
    assert wk_d <= B1, f"Week1 dist {wk_d} > {B1}"

    if len(arc_days) > 0:
        arcs = np.vstack([
            np.array(arc_days, dtype=np.int64),
            np.array(arc_from, dtype=np.int64),
            np.array(arc_to, dtype=np.int64),
        ])
    else:
        arcs = np.zeros((3, 0), dtype=np.int64)

    flow, stock, obj = state.pipe.full_simulate(y_fac, y_lab)

    assert np.all(flow >= -1e-9), f"Negative flow: {flow.min()}"
    assert np.all(stock >= -1e-9), f"Negative stock: {stock.min()}"
    flow = np.maximum(flow, 0.0)
    stock = np.maximum(stock, 0.0)

    return arcs, flow, stock, obj, tot_d, wk_d


def main():
    if len(sys.argv) < 3:
        print("Usage: python solver.py INSTANCE_PATH OUTPUT_PATH", file=sys.stderr)
        sys.exit(1)

    instance_path = sys.argv[1]
    output_path = sys.argv[2]

    t_start = time.time()
    secs_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "300"))
    time_budget = min(320.0, max(10.0, secs_left - 50.0))
    deadline = t_start + time_budget

    with open(instance_path, "r") as f:
        inst = json.load(f)

    data_path = os.path.join(os.path.dirname(os.path.abspath(instance_path)), inst["data_file"])
    data = np.load(data_path, allow_pickle=False)

    T = int(inst["days"])
    L = int(inst["locations"])
    N = L - 1
    B = int(inst["budget"])
    B1 = int(inst["week_budget"])

    dist_arr = data["distance"].astype(np.int64)
    dist_list = dist_arr.tolist()
    radius = data["radius"].astype(np.int64).tolist()
    couriers = data["couriers"].astype(np.int64).tolist()
    max_stops = data["max_stops"].astype(np.int64).tolist()
    initial = data["initial"].astype(np.float64)
    arrivals = data["arrivals"].astype(np.float64)
    comp = data["completion"].astype(np.float64)
    hist = data["history"].astype(np.float64)
    penalty = data["penalty"].astype(np.float64)

    neighbors = [[] for _ in range(N)]
    for i in range(1, N):
        order = sorted(range(1, N), key=lambda j: (dist_list[i][j], j))
        neighbors[i] = [j for j in order if j != i]

    pipeline = PipelineModel(T, N, initial, arrivals, comp, hist, penalty)
    tsp_solver = make_tsp_solver(dist_list)
    rng = random.Random(20261220)
    elite_archive = [{} for _ in range(T)]

    # Phase 1: Fast Lagrangian Greedy Warm Start (~3s)
    st = SolutionState(T, N, dist_list, radius, couriers, max_stops, B, B1, pipeline, tsp_solver)
    st.y_lab = [1 if 2 * dist_list[0][N] <= radius[t] else 0 for t in range(T)]
    st.recompute_all()
    greedy_fill(st, neighbors, lam_tot=0.02, lam_wk=0.16)
    for t in range(T):
        st.optimize_day_vrp(t)
    greedy_fill(st, neighbors, lam_tot=0.04, lam_wk=0.08)
    best_state = st.clone()
    print(
        f"[Init] obj={best_state.tot_obj:.2f} dist={best_state.tot_dist}/{B} "
        f"wk={best_state.week_dist}/{B1} lab={sum(best_state.y_lab)} t={time.time()-t_start:.1f}s",
        file=sys.stderr,
    )

    # Phase 2: Damped Lagrangian Day-Level Set Packing + Cross-Day Moves + Lab Optimization
    lam_tot = 0.055
    lam_wk = 0.045
    sweep = 0
    no_imp = 0

    while time.time() < deadline - 12.0:
        sweep += 1
        if sweep % 3 == 1:
            order = list(range(T - 1, -1, -1))
        elif sweep % 3 == 2:
            order = list(range(T))
        else:
            order = list(range(T))
            rng.shuffle(order)

        do_price = (sweep % 4 == 0)
        noise_sc = 0.0 if sweep <= 5 else (0.12 if no_imp >= 2 else 0.03)
        changed = 0
        for t in order:
            if time.time() >= deadline - 12.0:
                break
            lam_t = lam_tot + (lam_wk if t < st.W1 else 0.0)
            if solve_day_sp(
                st, t, neighbors, rng, elite_archive, lam_t=lam_t, exact_budget=False,
                max_pool=1600, do_pricing=do_price, time_limit=0.40, noise_scale=noise_sc
            ):
                changed += 1
            err_tot = (st.tot_dist - B) / 2800.0
            lam_tot = max(0.015, min(0.25, lam_tot + 0.004 * err_tot))
            if t < st.W1:
                err_wk = (st.week_dist - B1) / 900.0
                lam_wk = max(0.0, min(0.25, lam_wk + 0.007 * err_wk))

        # Cross-day shifts & 2-clinic swaps on every sweep to break submodular & full-capacity lock-in
        x_moves = 0
        if time.time() < deadline - 12.0:
            x_moves = lagrangian_cross_day_moves(st, neighbors, lam_tot, lam_wk, min(deadline - 10.0, time.time() + 2.5))
            if x_moves > 0:
                for td in range(T):
                    st.optimize_day_vrp(td)

        # Extract feasible candidate and polish
        cand = st.clone()
        repair_feasible(cand, neighbors)
        if cand.tot_obj < best_state.tot_obj + 25.0:
            exact_polish(
                cand, neighbors, rng, elite_archive,
                min(deadline - 6.0, time.time() + 6.0),
                do_all_days=(cand.tot_obj < best_state.tot_obj + 6.0)
            )

        if cand.tot_obj < best_state.tot_obj - 1e-5:
            best_state = cand.clone()
            no_imp = 0
        else:
            no_imp += 1

        print(
            f"[Sweep {sweep:2d}] chg={changed:2d} xm={x_moves:3d} raw={st.tot_obj:.2f}({st.tot_dist},{st.week_dist}) "
            f"feas={cand.tot_obj:.2f} best={best_state.tot_obj:.2f} "
            f"lam=({lam_tot:.4f},{lam_wk:.4f}) lab={sum(best_state.y_lab)} t={time.time()-t_start:.1f}s",
            file=sys.stderr,
        )

        # Coupled lab optimization after Sweep 1 and periodically thereafter
        if (sweep == 1 or sweep % 6 == 0) and time.time() < deadline - 15.0:
            lab_cand = best_state.clone()
            if optimize_lab_schedule_sp(lab_cand, neighbors, rng, elite_archive, min(deadline - 10.0, time.time() + 18.0)):
                exact_polish(lab_cand, neighbors, rng, elite_archive, min(deadline - 8.0, time.time() + 6.0), do_all_days=True)
                if lab_cand.tot_obj < best_state.tot_obj - 1e-5:
                    best_state = lab_cand.clone()
                    st = best_state.clone()
                    no_imp = 0
                    print(
                        f"[LabOpt] NEW BEST obj={best_state.tot_obj:.2f} dist={best_state.tot_dist}/{B} "
                        f"wk={best_state.week_dist}/{B1} lab={sum(best_state.y_lab)} t={time.time()-t_start:.1f}s",
                        file=sys.stderr,
                    )

        # Strategic oscillation / perturbation if stagnating
        if no_imp >= 4:
            st = best_state.clone()
            lam_tot = max(0.025, min(0.12, lam_tot * rng.uniform(0.78, 1.25)))
            lam_wk = max(0.0, min(0.12, lam_wk * rng.uniform(0.70, 1.30)))
            if rng.random() < 0.5:
                # Day-window ruin (breaks multi-day lock-in)
                win = rng.randint(2, 4)
                start_d = rng.randint(0, T - win)
                for td in range(start_d, start_d + win):
                    n_r = len(st.routes[td])
                    if n_r > 1:
                        for ri in sorted(rng.sample(range(n_r), max(1, n_r // 2)), reverse=True):
                            st.remove_route(td, ri)
            else:
                # Spatial cluster ruin across all days
                seed = rng.randint(1, N - 1)
                cluster = set([seed] + neighbors[seed][:rng.randint(18, 32)])
                for td in range(T):
                    ri = 0
                    while ri < len(st.routes[td]):
                        r = st.routes[td][ri]
                        p = 0
                        while p < len(r):
                            if r[p] in cluster:
                                st.remove_from_route(td, ri, p)
                                if ri >= len(st.routes[td]) or st.routes[td][ri] is not r:
                                    break
                            else:
                                p += 1
                        else:
                            ri += 1
                    st.optimize_day_vrp(td)
            no_imp = 0

    # Final exact polish on best_state
    if time.time() < deadline - 2.0:
        exact_polish(best_state, neighbors, rng, elite_archive, deadline - 1.0, do_all_days=True)

    best_state.recompute_all()
    arcs, flow, stock, obj, tot_d, wk_d = build_arcs_and_verify(best_state, inst, data)
    integer_error = np.array([0.0], dtype=np.float64)

    print(
        f"[Final] obj={obj:.4f} (inc={best_state.tot_obj:.4f}) "
        f"arcs={arcs.shape[1]} dist={tot_d}/{B} wk={wk_d}/{B1} "
        f"lab={sum(best_state.y_lab)} elapsed={time.time()-t_start:.1f}s",
        file=sys.stderr,
    )

    buf = io.BytesIO()
    np.savez_compressed(
        buf,
        arcs=arcs,
        flow=flow,
        stock=stock,
        integer_error=integer_error,
    )
    npz_b64 = base64.b64encode(buf.getvalue()).decode("ascii")
    out_obj = {
        "npz_base64": npz_b64,
        "objective": float(obj),
    }
    with open(output_path, "w") as f:
        json.dump(out_obj, f)


if __name__ == "__main__":
    main()
