import base64
import io
import json
import os
import sys
import time

# Respect 2-thread limit before importing numpy/scipy
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "2")

import numpy as np

try:
    import gurobipy as gp
    from gurobipy import GRB
    HAS_GUROBI = True
except Exception:
    HAS_GUROBI = False


def pack_bits(arr: np.ndarray) -> np.ndarray:
    return np.packbits(np.asarray(arr, dtype=np.uint8).ravel(order="C"), bitorder="big")


def build_solver_data(instance_path: str):
    with open(instance_path, "r", encoding="utf-8") as f:
        inst = json.load(f)
    base_dir = os.path.dirname(os.path.abspath(instance_path))
    data_file = inst.get("data_file", "data.npz")
    data_path = data_file if os.path.isabs(data_file) else os.path.join(base_dir, data_file)
    data = np.load(data_path, allow_pickle=False)

    service = np.asarray(data["service"], dtype=np.int32)
    req = np.asarray(data["requirements"], dtype=np.int32)
    mass = np.asarray(data["mass"], dtype=np.float64)
    price = np.asarray(data["price"], dtype=np.float64)
    eps = float(inst["epsilon"])

    return inst, service, req, mass, price, eps


class CoverageState:
    def __init__(self, service: np.ndarray, req: np.ndarray, mass: np.ndarray, price: np.ndarray, eps: float):
        self.service = service
        self.req = req
        self.mass = mass
        self.price = price
        self.eps = eps
        self.n_act = len(price)
        self.n_comp = service.shape[0]
        self.n_ev = req.shape[0]
        self.deg_s = service.shape[1]
        self.deg_r = req.shape[1]
        self.target_mass = 1.0 - eps + 1e-12

        # Invert service: action -> components
        flat_s = service.ravel()
        cnt_a = np.bincount(flat_s, minlength=self.n_act)
        self.regular_a2c = bool(np.all(cnt_a == self.deg_s))
        order_s = np.argsort(flat_s, kind="mergesort")
        a2c_flat = (order_s // self.deg_s).astype(np.int32)
        if self.regular_a2c:
            self.act_to_comp = a2c_flat.reshape(self.n_act, self.deg_s)
            self.a2c_uniq = [tuple(dict.fromkeys(row)) for row in self.act_to_comp.tolist()]
        else:
            self.act_to_comp = None
            ptr = np.zeros(self.n_act + 1, dtype=np.int32)
            np.cumsum(cnt_a, out=ptr[1:])
            self.a2c_uniq = [tuple(dict.fromkeys(a2c_flat[ptr[j]:ptr[j + 1]].tolist())) for j in range(self.n_act)]

        # Invert req: component -> events
        flat_r = req.ravel()
        cnt_c = np.bincount(flat_r, minlength=self.n_comp)
        self.regular_c2e = bool(np.all(cnt_c == self.deg_r))
        order_r = np.argsort(flat_r, kind="mergesort")
        c2e_flat = (order_r // self.deg_r).astype(np.int32)
        if self.regular_c2e:
            self.comp_to_ev = c2e_flat.reshape(self.n_comp, self.deg_r)
            self.c2e_uniq = [tuple(dict.fromkeys(row)) for row in self.comp_to_ev.tolist()]
        else:
            self.comp_to_ev = None
            ptr = np.zeros(self.n_comp + 1, dtype=np.int32)
            np.cumsum(cnt_c, out=ptr[1:])
            self.c2e_uniq = [tuple(dict.fromkeys(c2e_flat[ptr[k]:ptr[k + 1]].tolist())) for k in range(self.n_comp)]

        self.s_uniq = [tuple(dict.fromkeys(row)) for row in service.tolist()]
        self.r_uniq = [tuple(dict.fromkeys(row)) for row in req.tolist()]

        self.price_list = price.tolist()
        self.mass_list = mass.tolist()

        # Working state
        self.buy = np.zeros(self.n_act, dtype=np.bool_)
        self.cov_cnt = np.zeros(self.n_comp, dtype=np.int16)
        self.uncov_req = np.array([len(r) for r in self.r_uniq], dtype=np.int16)
        self.cur_cost = 0.0
        self.cur_mass = float(mass[self.uncov_req == 0].sum())

        # Best feasible incumbent
        self.best_buy = None
        self.best_cost = float("inf")
        self.best_mass = 0.0

    def set_state_from_buy(self, buy_arr: np.ndarray):
        self.buy = np.asarray(buy_arr, dtype=np.bool_).copy()
        self.cov_cnt.fill(0)
        # Exact deduplicated coverage count
        bought_idx = np.flatnonzero(self.buy)
        for j in bought_idx.tolist():
            for k in self.a2c_uniq[j]:
                self.cov_cnt[k] += 1
        covered = self.cov_cnt > 0
        self.uncov_req = np.zeros(self.n_ev, dtype=np.int16)
        for k in np.flatnonzero(~covered).tolist():
            for e in self.c2e_uniq[k]:
                self.uncov_req[e] += 1
        self.cur_cost = float(self.price[self.buy].sum())
        self.cur_mass = float(self.mass[self.uncov_req == 0].sum())

    def exact_verify(self, buy_arr: np.ndarray):
        v = buy_arr[self.service].any(axis=1)
        z = v[self.req].all(axis=1)
        cost = float(self.price[buy_arr].sum())
        m = float(self.mass[z].sum())
        return cost, m, v, z

    def record_if_best(self):
        if self.cur_mass >= self.target_mass and self.cur_cost < self.best_cost - 1e-9:
            cost, m, _, _ = self.exact_verify(self.buy)
            self.cur_cost = cost
            self.cur_mass = m
            if m >= self.target_mass and cost < self.best_cost - 1e-9:
                self.best_cost = cost
                self.best_mass = m
                self.best_buy = self.buy.copy()
                return True
        return False

    def flip(self, j: int):
        adding = not self.buy[j]
        self.buy[j] = adding
        dcost = self.price_list[j] if adding else -self.price_list[j]
        dmass = 0.0
        cov = self.cov_cnt
        ureq = self.uncov_req
        mlist = self.mass_list
        c2e = self.c2e_uniq
        if adding:
            for k in self.a2c_uniq[j]:
                c = int(cov[k])
                cov[k] = c + 1
                if c == 0:
                    for e in c2e[k]:
                        u = int(ureq[e]) - 1
                        ureq[e] = u
                        if u == 0:
                            dmass += mlist[e]
        else:
            for k in self.a2c_uniq[j]:
                c = int(cov[k]) - 1
                cov[k] = c
                if c == 0:
                    for e in c2e[k]:
                        u = int(ureq[e])
                        ureq[e] = u + 1
                        if u == 0:
                            dmass -= mlist[e]
        self.cur_cost += dcost
        self.cur_mass += dmass
        return dcost, dmass

    def eval_flip(self, j: int):
        adding = not self.buy[j]
        dcost = self.price_list[j] if adding else -self.price_list[j]
        dmass = 0.0
        cov = self.cov_cnt
        ureq = self.uncov_req
        mlist = self.mass_list
        c2e = self.c2e_uniq
        if adding:
            new_cov = [k for k in self.a2c_uniq[j] if cov[k] == 0]
            if not new_cov:
                return dcost, 0.0
            if len(new_cov) == 1:
                for e in c2e[new_cov[0]]:
                    if ureq[e] == 1:
                        dmass += mlist[e]
            else:
                ev_dec = {}
                for k in new_cov:
                    for e in c2e[k]:
                        ev_dec[e] = ev_dec.get(e, 0) + 1
                for e, dec in ev_dec.items():
                    if ureq[e] == dec:
                        dmass += mlist[e]
        else:
            lost_cov = [k for k in self.a2c_uniq[j] if cov[k] == 1]
            if not lost_cov:
                return dcost, 0.0
            if len(lost_cov) == 1:
                for e in c2e[lost_cov[0]]:
                    if ureq[e] == 0:
                        dmass -= mlist[e]
            else:
                seen = set()
                for k in lost_cov:
                    for e in c2e[k]:
                        if ureq[e] == 0 and e not in seen:
                            seen.add(e)
                            dmass -= mlist[e]
        return dcost, dmass

    def init_greedy_cover(self):
        # Fast vectorized batch greedy set cover
        if self.regular_a2c:
            for _ in range(45):
                uncov = (self.cov_cnt == 0)
                n_uncov = int(uncov.sum())
                if n_uncov == 0:
                    break
                gain = uncov[self.act_to_comp].sum(axis=1)
                cand = np.flatnonzero((~self.buy) & (gain > 0))
                if len(cand) == 0:
                    break
                score = self.price[cand] / gain[cand]
                k_pick = max(1, min(len(cand), n_uncov // 14))
                if k_pick < len(cand):
                    idx = np.argpartition(score, k_pick)[:k_pick]
                    chosen = cand[idx]
                else:
                    chosen = cand
                for j in chosen.tolist():
                    if not self.buy[j]:
                        self.flip(j)
        else:
            # Fallback for non-regular instances
            order = np.argsort(self.price)
            for j in order.tolist():
                if any(self.cov_cnt[k] == 0 for k in self.a2c_uniq[j]):
                    self.flip(j)
        self.record_if_best()

    def op_1flip(self, lam: float) -> int:
        if not (self.regular_a2c and self.regular_c2e):
            return 0
        ev_alive = (self.uncov_req == 0)
        ev_almost = (self.uncov_req == 1)
        comp_loss = np.where(self.cov_cnt == 1, (self.mass[self.comp_to_ev] * ev_alive[self.comp_to_ev]).sum(axis=1), 0.0)
        comp_gain = np.where(self.cov_cnt == 0, (self.mass[self.comp_to_ev] * ev_almost[self.comp_to_ev]).sum(axis=1), 0.0)

        df_drop = -self.price + lam * comp_loss[self.act_to_comp].sum(axis=1)
        df_add = self.price - lam * comp_gain[self.act_to_comp].sum(axis=1)

        cand_drop = np.flatnonzero(self.buy & (df_drop < -1e-9))
        cand_add = np.flatnonzero((~self.buy) & (df_add < -1e-9))

        n_flips = 0
        if len(cand_drop) > 0:
            order = cand_drop[np.argsort(df_drop[cand_drop])]
            for j in order.tolist():
                if not self.buy[j]:
                    continue
                dc, dm = self.eval_flip(j)
                if dc - lam * dm < -1e-9:
                    self.flip(j)
                    n_flips += 1
        if len(cand_add) > 0:
            order = cand_add[np.argsort(df_add[cand_add])]
            for j in order.tolist():
                if self.buy[j]:
                    continue
                dc, dm = self.eval_flip(j)
                if dc - lam * dm < -1e-9:
                    self.flip(j)
                    n_flips += 1
        return n_flips

    def op_1out_kin(self, lam: float, cascade: bool = True) -> int:
        if not (self.regular_a2c and self.regular_c2e):
            return 0
        ev_alive = (self.uncov_req == 0)
        ev_almost = (self.uncov_req == 1)
        comp_loss = np.where(self.cov_cnt == 1, (self.mass[self.comp_to_ev] * ev_alive[self.comp_to_ev]).sum(axis=1), 0.0)
        comp_gain = np.where(self.cov_cnt == 0, (self.mass[self.comp_to_ev] * ev_almost[self.comp_to_ev]).sum(axis=1), 0.0)

        df_add = self.price - lam * comp_gain[self.act_to_comp].sum(axis=1)
        df_add_masked = np.where(self.buy, 1e18, df_add)
        s_df = df_add_masked[self.service]
        best_in_df = s_df.min(axis=1)

        handle_cost = np.where(self.cov_cnt == 1, np.minimum(lam * comp_loss, best_in_df), 0.0)
        swap_df = -self.price + handle_cost[self.act_to_comp].sum(axis=1)
        cand = np.flatnonzero(self.buy & (swap_df < -1e-7))
        if len(cand) == 0:
            return 0

        order = cand[np.argsort(swap_df[cand])]
        n_moves = 0
        for j_out in order.tolist():
            if not self.buy[j_out]:
                continue
            dc_tot, dm_tot = self.flip(j_out)
            added = []
            dropped_extra = []
            for k in self.a2c_uniq[j_out]:
                if self.cov_cnt[k] == 0:
                    best_j = -1
                    best_val = 0.0
                    for j_in in self.s_uniq[k]:
                        if not self.buy[j_in] and j_in != j_out:
                            dc_i, dm_i = self.eval_flip(j_in)
                            val = dc_i - lam * dm_i
                            if val < best_val:
                                best_val = val
                                best_j = j_in
                    if best_j >= 0:
                        dc_i, dm_i = self.flip(best_j)
                        dc_tot += dc_i
                        dm_tot += dm_i
                        added.append(best_j)
            if cascade and added:
                # Check if any bought neighbor of added actions can now be dropped!
                checked = set()
                for j_in in added:
                    for k2 in self.a2c_uniq[j_in]:
                        for j_o2 in self.s_uniq[k2]:
                            if self.buy[j_o2] and j_o2 not in checked and j_o2 not in added:
                                checked.add(j_o2)
                                dc2, dm2 = self.eval_flip(j_o2)
                                if dc2 - lam * dm2 < -1e-9:
                                    dc2, dm2 = self.flip(j_o2)
                                    dc_tot += dc2
                                    dm_tot += dm2
                                    dropped_extra.append(j_o2)
            if dc_tot - lam * dm_tot < -1e-9:
                n_moves += 1
            else:
                for j_o2 in reversed(dropped_extra):
                    self.flip(j_o2)
                for j_in in reversed(added):
                    self.flip(j_in)
                self.flip(j_out)
        return n_moves

    def op_kout_1in(self, lam: float) -> int:
        if not (self.regular_a2c and self.regular_c2e):
            return 0
        ev_alive = (self.uncov_req == 0)
        ev_almost = (self.uncov_req == 1)
        comp_loss = np.where(self.cov_cnt == 1, (self.mass[self.comp_to_ev] * ev_alive[self.comp_to_ev]).sum(axis=1), 0.0)
        comp_gain = np.where(self.cov_cnt == 0, (self.mass[self.comp_to_ev] * ev_almost[self.comp_to_ev]).sum(axis=1), 0.0)

        df_drop = -self.price + lam * comp_loss[self.act_to_comp].sum(axis=1)
        df_add = self.price - lam * comp_gain[self.act_to_comp].sum(axis=1)

        # Unique owner of each cov_cnt == 1 component
        s_buy = self.buy[self.service]
        owner_pos = np.argmax(s_buy, axis=1)
        owner = self.service[np.arange(self.n_comp), owner_pos]
        # Relief if component k is covered by j_in: owner[k]'s df_drop decreases by lam * comp_loss[k]
        owner_new_df = df_drop[owner] - lam * comp_loss
        relief = np.where((self.cov_cnt == 1) & (owner_new_df < 0.0), owner_new_df, 0.0)
        # Also allow partial relief when 2 comps of same owner are covered, or slight margin
        est_df = df_add + relief[self.act_to_comp].sum(axis=1)
        cand = np.flatnonzero((~self.buy) & (est_df < -1e-7))
        if len(cand) == 0:
            return 0

        order = cand[np.argsort(est_df[cand])]
        n_moves = 0
        for j_in in order.tolist():
            if self.buy[j_in]:
                continue
            dc_tot, dm_tot = self.flip(j_in)
            dropped = []
            # Collect bought actions sharing a component with j_in
            neigh = []
            seen = {j_in}
            for k in self.a2c_uniq[j_in]:
                for j_out in self.s_uniq[k]:
                    if self.buy[j_out] and j_out not in seen:
                        seen.add(j_out)
                        neigh.append(j_out)
            # Sort by price descending so expensive ones get dropped first
            neigh.sort(key=lambda x: -self.price_list[x])
            for j_out in neigh:
                dc_o, dm_o = self.eval_flip(j_out)
                if dc_o - lam * dm_o < -1e-9:
                    dc_o, dm_o = self.flip(j_out)
                    dc_tot += dc_o
                    dm_tot += dm_o
                    dropped.append(j_out)
            if dc_tot - lam * dm_tot < -1e-9:
                n_moves += 1
            else:
                for j_out in reversed(dropped):
                    self.flip(j_out)
                self.flip(j_in)
        return n_moves

    def op_event_revive(self, lam: float) -> int:
        # Check events with uncov_req == 2
        cand_ev = np.flatnonzero(self.uncov_req == 2)
        if len(cand_ev) == 0:
            return 0
        # Sort by mass descending
        cand_ev = cand_ev[np.argsort(-self.mass[cand_ev])]
        n_moves = 0
        for e in cand_ev.tolist():
            if self.uncov_req[e] != 2:
                continue
            unc = [k for k in self.r_uniq[e] if self.cov_cnt[k] == 0]
            if len(unc) != 2:
                continue
            k1, k2 = unc[0], unc[1]
            # Find best unbought action for k1
            best_j1 = -1
            best_v1 = 1e18
            for j in self.s_uniq[k1]:
                if not self.buy[j]:
                    dc, dm = self.eval_flip(j)
                    v = dc - lam * dm
                    if v < best_v1:
                        best_v1 = v
                        best_j1 = j
            if best_j1 < 0:
                continue
            dc_tot, dm_tot = self.flip(best_j1)
            added = [best_j1]
            if self.cov_cnt[k2] == 0:
                best_j2 = -1
                best_v2 = 1e18
                for j in self.s_uniq[k2]:
                    if not self.buy[j]:
                        dc, dm = self.eval_flip(j)
                        v = dc - lam * dm
                        if v < best_v2:
                            best_v2 = v
                            best_j2 = j
                if best_j2 >= 0:
                    dc2, dm2 = self.flip(best_j2)
                    dc_tot += dc2
                    dm_tot += dm2
                    added.append(best_j2)
            # Check if any bought neighbor of added actions can now be dropped
            dropped = []
            seen = set(added)
            for j_in in added:
                for k in self.a2c_uniq[j_in]:
                    for j_out in self.s_uniq[k]:
                        if self.buy[j_out] and j_out not in seen:
                            seen.add(j_out)
                            dc_o, dm_o = self.eval_flip(j_out)
                            if dc_o - lam * dm_o < -1e-9:
                                dc_o, dm_o = self.flip(j_out)
                                dc_tot += dc_o
                                dm_tot += dm_o
                                dropped.append(j_out)
            if dc_tot - lam * dm_tot < -1e-9:
                n_moves += 1
            else:
                for j_out in reversed(dropped):
                    self.flip(j_out)
                for j_in in reversed(added):
                    self.flip(j_in)
        return n_moves

    def op_event_drop(self, lam: float) -> int:
        if not (self.regular_a2c and self.regular_c2e):
            return 0
        # Look for certified events where dropping 2 owners simultaneously beats keeping them
        ev_alive = (self.uncov_req == 0)
        comp_loss = np.where(self.cov_cnt == 1, (self.mass[self.comp_to_ev] * ev_alive[self.comp_to_ev]).sum(axis=1), 0.0)
        df_drop = -self.price + lam * comp_loss[self.act_to_comp].sum(axis=1)

        s_buy = self.buy[self.service]
        owner_pos = np.argmax(s_buy, axis=1)
        owner = self.service[np.arange(self.n_comp), owner_pos]
        comp_owner_df = np.where(self.cov_cnt == 1, df_drop[owner], 1e18)

        # For each alive event, find the 2 smallest comp_owner_df among its 5 required components
        r_df = comp_owner_df[self.req]  # (N, 5)
        r_sorted = np.sort(r_df, axis=1)
        # If sum of 2 smallest < lam * mass[i], dropping both saves at least lam * mass[i] in overlap!
        pair_score = r_sorted[:, 0] + r_sorted[:, 1] - lam * self.mass
        cand_ev = np.flatnonzero(ev_alive & (pair_score < -1e-7))
        if len(cand_ev) == 0:
            return 0
        order = cand_ev[np.argsort(pair_score[cand_ev])]
        n_moves = 0
        for e in order.tolist():
            if self.uncov_req[e] != 0:
                continue
            # Find unique owners of cov_cnt == 1 components in r_uniq[e]
            owners = []
            seen = set()
            for k in self.r_uniq[e]:
                if self.cov_cnt[k] == 1:
                    for j in self.s_uniq[k]:
                        if self.buy[j]:
                            if j not in seen:
                                seen.add(j)
                                dc, dm = self.eval_flip(j)
                                owners.append((dc - lam * dm, j))
                            break
            if len(owners) < 2:
                continue
            owners.sort()
            j1, j2 = owners[0][1], owners[1][1]
            dc1, dm1 = self.flip(j1)
            dc2, dm2 = self.flip(j2)
            dc_tot, dm_tot = dc1 + dc2, dm1 + dm2
            if dc_tot - lam * dm_tot < -1e-9:
                n_moves += 1
            else:
                self.flip(j2)
                self.flip(j1)
        return n_moves

    def run_vnd(self, lam: float, max_rounds: int = 8, deadline: float = 1e18):
        for _ in range(max_rounds):
            if time.time() > deadline:
                break
            m1 = self.op_1flip(lam)
            m2 = self.op_1out_kin(lam, cascade=True)
            m3 = self.op_kout_1in(lam)
            m4 = self.op_event_revive(lam)
            m5 = self.op_event_drop(lam)
            if m1 + m2 + m3 + m4 + m5 == 0:
                break

    def repair_to_feasible(self, lam: float):
        # Greedily add best mass/cost actions (or event-revive) until cur_mass >= target_mass
        while self.cur_mass < self.target_mass:
            ev_almost = (self.uncov_req == 1)
            comp_gain = np.where(self.cov_cnt == 0, (self.mass[self.comp_to_ev] * ev_almost[self.comp_to_ev]).sum(axis=1), 0.0)
            act_gain = comp_gain[self.act_to_comp].sum(axis=1)
            cand = np.flatnonzero((~self.buy) & (act_gain > 0))
            if len(cand) > 0:
                ratio = act_gain[cand] / self.price[cand]
                order = cand[np.argsort(-ratio)]
                need = self.target_mass - self.cur_mass
                gained = 0.0
                added_any = False
                for j in order[:min(len(order), 2000)].tolist():
                    dc, dm = self.eval_flip(j)
                    if dm > 0:
                        self.flip(j)
                        gained += dm
                        added_any = True
                        if self.cur_mass >= self.target_mass or gained >= max(need * 0.5, 1e-4):
                            break
                if added_any:
                    continue
            # Fallback: add action covering most uncovered components
            uncov = (self.cov_cnt == 0)
            gain = uncov[self.act_to_comp].sum(axis=1)
            cand = np.flatnonzero((~self.buy) & (gain > 0))
            if len(cand) == 0:
                break
            j = int(cand[np.argmin(self.price[cand] / gain[cand])])
            self.flip(j)

    def feasible_polish(self, deadline: float):
        # Strictly feasibility-preserving polish: keep cur_mass >= target_mass
        if self.cur_mass < self.target_mass:
            return
        for _ in range(10):
            if time.time() > deadline:
                break
            improved = 0
            # 1) Drop any bought action whose mass loss fits in slack = cur_mass - target_mass
            slack = self.cur_mass - self.target_mass
            ev_alive = (self.uncov_req == 0)
            comp_loss = np.where(self.cov_cnt == 1, (self.mass[self.comp_to_ev] * ev_alive[self.comp_to_ev]).sum(axis=1), 0.0)
            act_loss = comp_loss[self.act_to_comp].sum(axis=1)
            cand = np.flatnonzero(self.buy & (act_loss <= slack + 1e-12))
            if len(cand) > 0:
                # Prioritize highest price / max(loss, 1e-18)
                score = self.price[cand] / np.maximum(act_loss[cand], 1e-18)
                for j in cand[np.argsort(-score)].tolist():
                    dc, dm = self.eval_flip(j)
                    if self.cur_mass + dm >= self.target_mass:
                        self.flip(j)
                        improved += 1

            # 2) Feasibility-preserving 1-out-1-in swaps (for cov_cnt==1 components)
            ev_alive = (self.uncov_req == 0)
            ev_almost = (self.uncov_req == 1)
            comp_loss = np.where(self.cov_cnt == 1, (self.mass[self.comp_to_ev] * ev_alive[self.comp_to_ev]).sum(axis=1), 0.0)
            comp_gain = np.where(self.cov_cnt == 0, (self.mass[self.comp_to_ev] * ev_almost[self.comp_to_ev]).sum(axis=1), 0.0)
            s_buy = self.buy[self.service]
            owner_pos = np.argmax(s_buy, axis=1)
            owner = self.service[np.arange(self.n_comp), owner_pos]
            # Cheapest unbought action for each component
            p_unb = np.where(self.buy, 1e18, self.price)
            s_p = p_unb[self.service]
            best_in_p = s_p.min(axis=1)
            # Candidate components where cheapest unbought is cheaper than owner
            cand_k = np.flatnonzero((self.cov_cnt == 1) & (best_in_p < self.price[owner] - 1e-6))
            if len(cand_k) > 0:
                cand_k = cand_k[np.argsort(best_in_p[cand_k] - self.price[owner[cand_k]])]
                for k in cand_k.tolist():
                    if self.cov_cnt[k] != 1:
                        continue
                    j_out = int(owner[k])
                    if not self.buy[j_out]:
                        continue
                    dc_o, dm_o = self.flip(j_out)
                    # Try best unbought in s_uniq[k]
                    best_j = -1
                    best_dc = 0.0
                    for j_in in self.s_uniq[k]:
                        if not self.buy[j_in] and j_in != j_out:
                            dc_i, dm_i = self.eval_flip(j_in)
                            if dc_o + dc_i < best_dc - 1e-9 and self.cur_mass + dm_i >= self.target_mass:
                                best_dc = dc_o + dc_i
                                best_j = j_in
                    if best_j >= 0:
                        self.flip(best_j)
                        improved += 1
                    else:
                        self.flip(j_out)
            if improved == 0:
                break
        self.record_if_best()

    def gurobi_lns_step(self, seed_action: int, lam: float, max_actions: int = 240, exact_mass: bool = False, time_limit: float = 0.4) -> bool:
        if not HAS_GUROBI:
            return False
        # Grow BFS ball of actions around seed_action via shared components
        B_set = {seed_action}
        B_list = [seed_action]
        head = 0
        while head < len(B_list) and len(B_list) < max_actions:
            j = B_list[head]
            head += 1
            for k in self.a2c_uniq[j]:
                for j2 in self.s_uniq[k]:
                    if j2 not in B_set:
                        B_set.add(j2)
                        B_list.append(j2)
                        if len(B_list) >= max_actions:
                            break
                if len(B_list) >= max_actions:
                    break

        # Find components touched by B that are NOT covered by any bought action outside B
        touched_c = set()
        for j in B_list:
            for k in self.a2c_uniq[j]:
                touched_c.add(k)

        V_list = []
        V_idx = {}
        for k in touched_c:
            # Count external bought covers
            ext = 0
            for j in self.s_uniq[k]:
                if self.buy[j] and j not in B_set:
                    ext = 1
                    break
            if ext == 0:
                V_idx[k] = len(V_list)
                V_list.append(k)

        if not V_list:
            return False

        # Find events touched by V_list that have NO uncovered component outside V_list
        touched_e = set()
        for k in V_list:
            for e in self.c2e_uniq[k]:
                touched_e.add(e)

        # Single-dependency events fold directly into v_k weight!
        v_mass_bonus = [0.0] * len(V_list)
        Z_list = []       # (e, [v_local_indices])
        cur_sub_mass = 0.0
        for e in touched_e:
            ext_dead = False
            deps = []
            for k in self.r_uniq[e]:
                vi = V_idx.get(k, -1)
                if vi >= 0:
                    deps.append(vi)
                elif self.cov_cnt[k] == 0:
                    ext_dead = True
                    break
            if ext_dead or not deps:
                continue
            if self.uncov_req[e] == 0:
                cur_sub_mass += self.mass_list[e]
            if len(deps) == 1:
                v_mass_bonus[deps[0]] += self.mass_list[e]
            else:
                Z_list.append((e, deps))

        # Check Gurobi restricted license size limit (<= 2000 vars and <= 2000 constrs)
        n_vars = len(B_list) + len(V_list) + len(Z_list)
        n_constrs = len(V_list) + sum(len(d) for _, d in Z_list) + (1 if exact_mass else 0)
        if n_vars > 1900 or n_constrs > 1900:
            return False

        B_idx = {j: idx for idx, j in enumerate(B_list)}
        try:
            m = gp.Model()
            m.setParam("OutputFlag", 0)
            m.setParam("Threads", 2)
            m.setParam("TimeLimit", time_limit)
            m.setParam("MIPGap", 1e-6)

            x = m.addVars(len(B_list), vtype=GRB.BINARY, name="x")
            v = m.addVars(len(V_list), vtype=GRB.BINARY, name="v")
            z = m.addVars(len(Z_list), vtype=GRB.BINARY, name="z") if Z_list else None

            # Warm start with current solution
            cur_sub_cost = 0.0
            for idx, j in enumerate(B_list):
                val = 1.0 if self.buy[j] else 0.0
                x[idx].Start = val
                if self.buy[j]:
                    cur_sub_cost += self.price_list[j]
            for vi, k in enumerate(V_list):
                v[vi].Start = 1.0 if self.cov_cnt[k] > 0 else 0.0
            if Z_list:
                for zi, (e, _) in enumerate(Z_list):
                    z[zi].Start = 1.0 if self.uncov_req[e] == 0 else 0.0

            # Constraints: v_k <= sum_{j in S_k cap B} x_j
            for vi, k in enumerate(V_list):
                expr = gp.quicksum(x[B_idx[j]] for j in self.s_uniq[k] if j in B_idx)
                m.addConstr(v[vi] <= expr)

            # Constraints: z_e <= v_k for multi-dep events
            for zi, (_, deps) in enumerate(Z_list):
                for vi in deps:
                    m.addConstr(z[zi] <= v[vi])

            sub_mass_expr = gp.quicksum(v_mass_bonus[vi] * v[vi] for vi in range(len(V_list)) if v_mass_bonus[vi] > 0.0)
            if Z_list:
                sub_mass_expr += gp.quicksum(self.mass_list[e] * z[zi] for zi, (e, _) in enumerate(Z_list))

            sub_cost_expr = gp.quicksum(self.price_list[j] * x[idx] for idx, j in enumerate(B_list))

            if exact_mass:
                need_sub = self.target_mass - (self.cur_mass - cur_sub_mass)
                m.addConstr(sub_mass_expr >= need_sub)
                m.setObjective(sub_cost_expr, GRB.MINIMIZE)
            else:
                m.setObjective(sub_cost_expr - lam * sub_mass_expr, GRB.MINIMIZE)

            m.optimize()
            if m.SolCount == 0:
                return False

            cur_obj = cur_sub_cost if exact_mass else (cur_sub_cost - lam * cur_sub_mass)
            if m.ObjVal < cur_obj - 1e-7:
                changed = False
                for idx, j in enumerate(B_list):
                    new_val = (x[idx].X > 0.5)
                    if new_val != bool(self.buy[j]):
                        self.flip(j)
                        changed = True
                return changed
            return False
        except Exception:
            return False


def solve(instance_path: str, output_path: str):
    t_start = time.time()
    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "300"))
    # Draft 1 time budget: cap at 150s while reserving >= 45s safety margin
    budget = min(150.0, max(20.0, seconds_left - 45.0))
    deadline = t_start + budget
    polish_start = deadline - min(20.0, budget * 0.15)

    inst, service, req, mass, price, eps = build_solver_data(instance_path)
    state = CoverageState(service, req, mass, price, eps)
    rng = np.random.default_rng(int(inst.get("seed", 42)) ^ 0x5A5A5A5A)

    # Phase 1: Initial greedy cover + initial Lagrangian convergence
    state.init_greedy_cover()
    print(f"[{time.time()-t_start:5.1f}s] Init cover: cost={state.cur_cost:.2f}, mass={state.cur_mass:.6f}", flush=True)

    lam = 80000.0
    for it in range(18):
        if time.time() > polish_start:
            break
        state.run_vnd(lam, max_rounds=3, deadline=polish_start)
        # Update lambda toward target_mass
        diff = state.target_mass - state.cur_mass
        if abs(diff) < 5e-5 and state.cur_mass >= state.target_mass:
            state.record_if_best()
        step = np.clip(diff * 8.0, -0.25, 0.25)
        lam *= float(np.exp(step))
        if it % 3 == 0 or abs(diff) < 1e-3:
            print(f"[{time.time()-t_start:5.1f}s] Phase1 it={it:2d} lam={lam:8.1f} cost={state.cur_cost:9.2f} mass={state.cur_mass:.6f} best={state.best_cost:9.2f}", flush=True)

    # Ensure we have a valid feasible incumbent right away
    saved_buy = state.buy.copy()
    state.repair_to_feasible(lam)
    state.feasible_polish(min(polish_start, time.time() + 4.0))
    print(f"[{time.time()-t_start:5.1f}s] Post-Phase1 feasible: best={state.best_cost:.2f}, mass={state.best_mass:.6f}", flush=True)
    state.set_state_from_buy(saved_buy)

    # Phase 2: Iterated Local Search (Lambda oscillation + Ruin&Recreate + Gurobi LNS)
    cycle = 0
    while time.time() < polish_start:
        cycle += 1
        # A) Gurobi LNS burst on local neighborhoods
        if HAS_GUROBI and time.time() < polish_start:
            lns_improved = 0
            # Pick seeds: mix of expensive bought actions and uncovered high-mass events
            bought_idx = np.flatnonzero(state.buy)
            if len(bought_idx) > 0:
                probs = state.price[bought_idx]
                probs = probs / probs.sum()
                seeds = rng.choice(bought_idx, size=min(25, len(bought_idx)), replace=False, p=probs)
                for s_act in seeds.tolist():
                    if time.time() > polish_start:
                        break
                    if state.gurobi_lns_step(s_act, lam, max_actions=220, exact_mass=False, time_limit=0.25):
                        lns_improved += 1
            if lns_improved > 0:
                state.run_vnd(lam, max_rounds=3, deadline=polish_start)

        # B) Tune lambda tightly to target_mass and test feasibility
        for _ in range(4):
            if time.time() > polish_start:
                break
            diff = state.target_mass - state.cur_mass
            if abs(diff) < 2e-4:
                break
            lam *= float(np.exp(np.clip(diff * 10.0, -0.15, 0.15)))
            state.run_vnd(lam, max_rounds=2, deadline=polish_start)

        # Snapshot and check feasible polish
        snap_buy = state.buy.copy()
        state.repair_to_feasible(lam)
        state.feasible_polish(min(polish_start, time.time() + 2.5))
        print(f"[{time.time()-t_start:5.1f}s] Cycle {cycle:2d}: lam={lam:8.1f} cur={state.cur_cost:9.2f} ({state.cur_mass:.6f}) best={state.best_cost:9.2f}", flush=True)

        if time.time() >= polish_start:
            break

        # C) Perturbation: alternate between Ruin-and-Recreate and Lambda-Wave
        state.set_state_from_buy(state.best_buy if state.best_buy is not None else snap_buy)
        if cycle % 2 == 1:
            # Ruin 2.5% of bought actions (biased toward expensive ones) and rebuild
            bought_idx = np.flatnonzero(state.buy)
            n_ruin = max(10, int(len(bought_idx) * 0.025))
            weights = state.price[bought_idx] ** 2
            weights /= weights.sum()
            to_drop = rng.choice(bought_idx, size=min(n_ruin, len(bought_idx)), replace=False, p=weights)
            for j in to_drop.tolist():
                state.flip(j)
            state.run_vnd(lam * 1.02, max_rounds=4, deadline=polish_start)
            state.run_vnd(lam, max_rounds=4, deadline=polish_start)
        else:
            # Lambda wave: drop lambda by 12%, optimize, raise by 12%, optimize, return to lam
            state.run_vnd(lam * 0.88, max_rounds=2, deadline=polish_start)
            state.run_vnd(lam * 1.12, max_rounds=2, deadline=polish_start)
            state.run_vnd(lam, max_rounds=4, deadline=polish_start)

    # Phase 3: Final exact feasibility polish on best incumbent
    if state.best_buy is not None:
        state.set_state_from_buy(state.best_buy)
    else:
        state.repair_to_feasible(lam)
    state.feasible_polish(deadline - 5.0)

    # Final Gurobi exact-mass LNS passes on best feasible incumbent
    if HAS_GUROBI and time.time() < deadline - 2.0:
        bought_idx = np.flatnonzero(state.buy)
        if len(bought_idx) > 0:
            order = bought_idx[np.argsort(-state.price[bought_idx])]
            for s_act in order[:100].tolist():
                if time.time() > deadline - 2.0:
                    break
                if state.gurobi_lns_step(int(s_act), lam, max_actions=200, exact_mass=True, time_limit=0.25):
                    state.record_if_best()

    # Final exact verification and export
    final_buy = state.best_buy if state.best_buy is not None else state.buy
    exact_cost, exact_mass, final_v, final_z = state.exact_verify(final_buy)
    if exact_mass < 1.0 - eps:
        state.set_state_from_buy(final_buy)
        state.repair_to_feasible(lam)
        final_buy = state.buy.copy()
        exact_cost, exact_mass, final_v, final_z = state.exact_verify(final_buy)

    assert exact_mass >= 1.0 - eps - 1e-12, f"Infeasible mass: {exact_mass} < {1.0 - eps}"
    print(f"[{time.time()-t_start:5.1f}s] FINAL: cost={exact_cost:.6f}, mass={exact_mass:.8f}, bought={int(final_buy.sum())}, covered={int(final_v.sum())}, events={int(final_z.sum())}", flush=True)

    buf = io.BytesIO()
    np.savez_compressed(
        buf,
        buy=pack_bits(final_buy),
        covered=pack_bits(final_v),
        events=pack_bits(final_z),
    )
    payload = {
        "npz_base64": base64.b64encode(buf.getvalue()).decode("ascii"),
        "objective": float(exact_cost),
    }
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(payload, f)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH", file=sys.stderr)
        sys.exit(2)
    solve(sys.argv[1], sys.argv[2])
