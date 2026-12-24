"""Weighted Douglas--Rachford solver for the stochastic feeder model."""

import base64
import io
import json
import os
import sys
import time
from pathlib import Path

for thread_var in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[thread_var] = '1'

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu


class Tree:
    def __init__(self, spec, data):
        wait, event = data['wait'], data['event']
        periods = spec['horizon']
        histories = [(0, -1, -1, 1.0)]
        offsets = []
        prev, times, weights, outage = [], [], [], []
        for index, (start, observed, prev_node, probability) in enumerate(histories):
            delay = 0 if observed == -1 else spec['delays'][observed]
            offset = len(prev)
            offsets.append(offset)
            for current in range(start, periods):
                times.append(current)
                prev.append(prev_node if current == start else len(prev) - 1)
                first_wait_index = max(0, current - start - delay)
                weights.append(probability * wait[first_wait_index:].sum())
                outage.append(observed if current <= start + delay else -1)
            for interval, wait_prob in enumerate(wait, start=1):
                next_time = start + delay + interval
                if next_time >= periods:
                    break
                entering = offset + next_time - start - 1
                for scenario, ev_prob in enumerate(event):
                    histories.append((next_time, scenario, entering, probability * wait_prob * ev_prob))
        self.count = len(prev)
        self.histories = histories
        self.offsets = offsets
        self.prev = np.asarray(prev)
        self.time = np.asarray(times)
        self.weight = np.asarray(weights)
        self.metric = np.maximum(self.weight, 1e-14)
        self.outage = np.asarray(outage)
        self.rows = np.arange(1, self.count)
        self.pick = sp.csr_matrix((np.ones(len(self.rows)), (self.rows, self.prev[1:])),
                                  shape=(self.count, self.count))
        self.scatter = self.pick.T.tocsr()
        self.gather_weighted = self.scatter.multiply(self.metric[None, :]).tocsr()


def selector(indices, buses):
    return sp.csr_matrix((np.ones(len(indices)), (indices, np.arange(len(indices)))),
                         shape=(buses, len(indices)))


def pack_save(path, decision, cost):
    stream = io.BytesIO()
    np.savez_compressed(stream, **decision)
    serialized = base64.b64encode(stream.getbuffer()).decode('ascii')
    temporary = str(path) + '.tmp'
    with open(temporary, 'w') as file:
        file.write('{"objective":')
        file.write(repr(float(cost)))
        file.write(',"npz_base64":"')
        file.write(serialized)
        file.write('"}\n')
    os.replace(temporary, path)


class Anderson:
    def __init__(self, shadow, tree, ramp_weight, depth=8):
        self.keys = tuple(shadow)
        self.shape = {key: val.shape for key, val in shadow.items()}
        self.depth = depth
        self.weights = {key: np.sqrt(tree.metric[:, None] *
                                      (ramp_weight if key.startswith('ramp_') else 1))
                        for key in self.keys}
        self.residuals = []
        self.images = []
        self.gram = None
        self.saved = None
        self.image_norm = None
        self.accepted = 0
        self.rejected = 0

    def pack_residual(self, residual):
        return np.concatenate([(residual[key] * self.weights[key]).ravel() for key in self.keys],
                              dtype=np.float64)

    def norm(self, residual):
        packed = self.pack_residual(residual)
        return float(packed @ packed)

    def clear(self):
        self.residuals.clear()
        self.images.clear()
        self.gram = None

    def acceleration(self, image, residual):
        packed = self.pack_residual(residual)
        length = float(packed @ packed)
        if not np.isfinite(length) or length < 1e-22:
            return image
        if len(self.residuals) == self.depth:
            self.residuals.pop(0)
            self.images.pop(0)
            self.gram = self.gram[1:, 1:]
        last = np.asarray([previous @ packed for previous in self.residuals])
        self.residuals.append(packed)
        self.images.append(image)
        size = len(self.residuals)
        gram = np.empty((size, size))
        if size > 1:
            gram[:-1, :-1] = self.gram
        gram[-1, :-1] = gram[:-1, -1] = last
        gram[-1, -1] = length
        self.gram = gram
        if size < 3:
            return image
        linear = gram / max(np.diag(gram).max(), 1e-30) + 3e-10 * np.eye(size)
        try:
            coefficients = np.linalg.solve(linear, np.ones(size))
        except np.linalg.LinAlgError:
            self.clear()
            return image
        coefficients /= coefficients.sum()
        total = np.abs(coefficients).sum()
        if not np.isfinite(total):
            self.clear()
            return image
        if total > 60:
            coefficients *= 59 / (total - 1)
            coefficients[-1] += 1 - coefficients.sum()
        if coefficients @ gram @ coefficients > 0.98 * length:
            return image
        result = {key: np.zeros(self.shape[key]) for key in self.keys}
        for mix, previous in zip(coefficients, self.images):
            for key in self.keys:
                result[key] += mix * previous[key]
        self.saved = image
        self.image_norm = length
        return result


class Optimizer:
    def __init__(self, spec, data):
        self.a = data
        self.spec = spec
        self.tree = tree = Tree(spec, data)
        self.cl = spec['imbalance_penalty']
        self.hours = spec['period_hours']
        self.bus_count = buses = spec['buses']
        self.parent, self.child = parent, child = data['parent'], data['child']
        self.line_count = lines = len(parent)
        gen_count, batt_count = len(data['pcap']), len(data['energy'])
        count = tree.count
        self.v_ref = 1.0
        self.v_scale = 0.025
        self.r_coeff = data['res'] * (2 / self.v_scale)
        self.x_coeff = data['react'] * (2 / self.v_scale)
        self.vl = (data['vlow'] - self.v_ref) / self.v_scale
        self.vh = (data['vhigh'] - self.v_ref) / self.v_scale
        self.eta_d = data['discharge']
        self.eta_c = 1.0 / data['charge']
        self.G = selector(data['generator_bus'], buses)
        self.B = selector(data['battery_bus'], buses)
        self.E = selector(parent, buses) - selector(child, buses)
        self.mats_transposed = [item.T.tocsr() for item in (self.G, self.B, self.E)]
        self.dp, self.dq = data['dp'][tree.time], data['dq'][tree.time]
        self.line_failed = np.full(count, -1)
        self.pg_cap = np.broadcast_to(data['pcap'], (count, gen_count)).copy()
        self.qg_cap = np.broadcast_to(data['qcap'], (count, gen_count)).copy()
        self.ramp_up = np.broadcast_to(data['ramp_up'], (count, gen_count)).copy()
        self.ramp_dn = np.broadcast_to(data['ramp_dn'], (count, gen_count)).copy()
        for observed, (kind, index) in enumerate(zip(spec['fault_kind'], spec['fault_index'])):
            affected = tree.outage == observed
            if kind == 'line':
                self.line_failed[affected] = index
            else:
                self.pg_cap[affected, index] = 0
                self.qg_cap[affected, index] = 0
                self.ramp_dn[affected, index] += spec['big_m']
                self.ramp_up[affected, index] += spec['big_m']
        self.ratings = np.broadcast_to(data['rating'], (count, lines)).copy()
        failed_rows = np.flatnonzero(self.line_failed >= 0)
        self.ratings[failed_rows, self.line_failed[failed_rows]] = 0
        self.ramp_weight = 0.75
        ramp_cur = np.ones(count)
        ramp_cur[0] = 0.0
        children_ratio = np.asarray(tree.gather_weighted.sum(axis=1)).ravel() / tree.metric
        pg_multiplicity = 1 + self.ramp_weight * (ramp_cur + children_ratio)
        self.inv_pg_mul = 1 / pg_multiplicity
        self.ramp_prev_average = tree.gather_weighted.multiply(
            (self.ramp_weight / tree.metric)[:, None]).tocsr()
        self.usum = tree.metric.sum()
        self.effective_cl = self.cl * tree.weight[:, None] / tree.metric[:, None]
        self.lin_gen = data['c1'] * (tree.weight / tree.metric)[:, None]
        self.quad_gen = data['c2'] * (tree.weight / tree.metric)[:, None]
        self.ramped_indices = tree.prev[1:]
        self.storage_diff = (sp.eye(count, format='csr') - tree.pick).tocsr()
        inv_metric = 1 / tree.metric
        self.storage_back = self.storage_diff.T.multiply(inv_metric[:, None]).tocsr()
        storage_gram = (self.storage_diff @ self.storage_back +
                        sp.diags(self.hours**2 * inv_metric, format='csr'))
        self.storage_lu = splu(storage_gram.tocsc())
        self.storage_target = np.zeros((count, batt_count))
        self.storage_target[0] = data['initial']
        self.components = []
        self.scaled_limits = self.ratings * np.hypot(self.r_coeff, self.x_coeff)
        self.network_setup(pg_multiplicity)
        self.repair_setup()
        shapes = dict(pg=gen_count, qg=gen_count, p=lines, q=lines, v=buses,
                      mp=buses, mq=buses, w=batt_count, zp=batt_count, zq=batt_count,
                      uc=batt_count, zp_eff=batt_count, y=batt_count,
                      ramp_now=gen_count, ramp_prev=gen_count)
        self.shadow = {name: np.zeros((count, cols)) for name, cols in shapes.items()}
        self.shadow['w'][:] = data['initial']
        self.shadow['mp'][:] = self.dp
        self.shadow['mq'][:] = self.dq
        self.best = np.inf
        self.dual_best = -np.inf

    def network_setup(self, pg_multiplicity):
        tree = self.tree
        groups = {}
        for row in range(tree.count):
            key = (int(self.line_failed[row]), round(float(pg_multiplicity[row]), 12))
            groups.setdefault(key, []).append(row)
        buses, lines = self.bus_count, self.line_count
        eye_bus = sp.eye(buses, format='csr')
        for (failed, metric_pg), group in groups.items():
            group = np.asarray(group)
            active = np.flatnonzero(np.arange(lines) != failed)
            edges = self.E[:, active].tocsr()
            res = sp.diags(self.r_coeff[active], format='csr')
            react = sp.diags(self.x_coeff[active], format='csr')
            operator = sp.bmat([
                [self.G, None, self.B, None, -edges, None, None, eye_bus, None],
                [None, self.G, None, self.B, None, -edges, None, None, eye_bus],
                [None, None, None, None, res, react, -edges.T, None, None],
            ], format='csr')
            inverse = np.concatenate([
                np.full(self.G.shape[1], 1 / metric_pg), np.ones(self.G.shape[1]),
                np.full(self.B.shape[1], 0.5), np.ones(self.B.shape[1]),
                np.ones(2 * len(active) + 3 * buses),
            ])
            back = operator.T.multiply(inverse[:, None]).tocsr()
            gram = (operator @ back).tocsc()
            lu = splu(gram, permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0)
            self.components.append((group, failed, active, lu))

    def project_affine(self, center, rho, record=False):
        out = {}
        tree = self.tree
        gen = center['pg'] + self.ramp_prev_average @ center['ramp_prev']
        gen[1:] += self.ramp_weight * center['ramp_now'][1:]
        gen *= self.inv_pg_mul[:, None]
        gen_q = center['qg']
        bat_p = (center['zp'] + center['zp_eff']) * 0.5
        bat_q = center['zq']
        flow_p = center['p'].copy()
        flow_q = center['q'].copy()
        voltage = center['v']
        failed_rows = np.flatnonzero(self.line_failed >= 0)
        flow_p[failed_rows, self.line_failed[failed_rows]] = 0
        flow_q[failed_rows, self.line_failed[failed_rows]] = 0
        bu_res_p = (self.G @ gen.T + self.B @ bat_p.T - self.E @ flow_p.T).T
        bu_res_q = (self.G @ gen_q.T + self.B @ bat_q.T - self.E @ flow_q.T).T
        bu_res_p += center['mp'] - self.dp
        bu_res_q += center['mq'] - self.dq
        volt_res = voltage[:, self.child] - voltage[:, self.parent]
        volt_res += flow_p * self.r_coeff + flow_q * self.x_coeff
        dual_p = np.empty_like(bu_res_p, order='F')
        dual_q = np.empty_like(bu_res_q, order='F')
        dual_v = np.zeros_like(volt_res, order='F')
        buses = self.bus_count
        for group, failed, active, lu in self.components:
            if failed < 0:
                volt_rhs = volt_res[group]
            else:
                volt_rhs = volt_res[np.ix_(group, active)]
            rhs = np.asfortranarray(np.concatenate((bu_res_p[group], bu_res_q[group], volt_rhs), axis=1).T)
            val = lu.solve(rhs, trans='N')
            dual_p[group] = val[:buses].T
            dual_q[group] = val[buses:2*buses].T
            if failed < 0:
                dual_v[group] = val[2*buses:].T
            else:
                dual_v[np.ix_(group, active)] = val[2*buses:].T
        genbus, batbus = self.a['generator_bus'], self.a['battery_bus']
        out['pg'] = gen - dual_p[:, genbus] * self.inv_pg_mul[:, None]
        out['qg'] = gen_q - dual_q[:, genbus]
        out['zp'] = bat_p - 0.5 * dual_p[:, batbus]
        out['zq'] = bat_q - dual_q[:, batbus]
        out['mp'] = center['mp'] - dual_p
        out['mq'] = center['mq'] - dual_q
        out['p'] = flow_p + dual_p[:, self.parent] - dual_p[:, self.child] - dual_v * self.r_coeff
        out['q'] = flow_q + dual_q[:, self.parent] - dual_q[:, self.child] - dual_v * self.x_coeff
        out['p'][failed_rows, self.line_failed[failed_rows]] = 0
        out['q'][failed_rows, self.line_failed[failed_rows]] = 0
        out['v'] = voltage + (self.E @ dual_v.T).T
        storage_res = (self.storage_diff @ center['w'] + self.hours * center['y'] -
                       self.storage_target)
        sdual = self.storage_lu.solve(np.asfortranarray(storage_res))
        out['w'] = center['w'] - self.storage_back @ sdual
        out['y'] = center['y'] - sdual * (self.hours / tree.metric[:, None])
        out['zp_eff'] = out['zp']
        capacity = (tree.metric @ center['uc'] - self.a['invest'] / rho) / self.usum
        out['uc'] = np.broadcast_to(np.clip(capacity, 0, self.a['ucap']), center['uc'].shape)
        out['ramp_now'] = out['pg'].copy()
        out['ramp_now'][0] = center['ramp_now'][0]
        out['ramp_prev'] = out['pg'][tree.prev].copy()
        out['ramp_prev'][0] = center['ramp_prev'][0]
        if record:
            self.network_duals = (dual_p, dual_q, dual_v)
        return out

    def prox_devices(self, values, rho):
        out = {}
        out['pg'] = np.clip((values['pg'] - self.lin_gen / rho) / (1 + 2 * self.quad_gen / rho),
                            0, self.pg_cap)
        out['qg'] = np.clip(values['qg'], -self.qg_cap, self.qg_cap)
        out['v'] = np.clip(values['v'], self.vl, self.vh)
        out['w'] = np.clip(values['w'], 0, self.a['energy'])
        soft = self.effective_cl / rho
        for key in ('mp', 'mq'):
            val = values[key]
            out[key] = np.maximum(val - soft, 0) + np.minimum(val + soft, 0)
        flow_p, flow_q = values['p'], values['q']
        magnitude = np.sqrt(flow_p * flow_p + flow_q * flow_q)
        factor = self.ratings / np.maximum(magnitude, np.maximum(self.ratings, 1e-30))
        out['p'], out['q'] = flow_p * factor, flow_q * factor
        bat_p, bat_q, cap = values['zp'], values['zq'], values['uc']
        magnitude = np.sqrt(bat_p * bat_p + bat_q * bat_q)
        middle = np.maximum((cap + magnitude) * 0.5, 0)
        factor = np.minimum(1, middle / np.maximum(magnitude, 1e-30))
        out['zp'], out['zq'] = bat_p * factor, bat_q * factor
        out['uc'] = np.maximum(cap, middle)
        av, bv = values['y'], values['zp_eff']
        diff = np.maximum((bv - self.eta_d * av) / (1 + self.eta_d**2), 0)
        new_y = av + self.eta_d * diff
        new_z = bv - diff
        need_charge = new_z > self.eta_c * new_y + 1e-14
        diff = np.maximum((bv - self.eta_c * av) / (1 + self.eta_c**2), 0)
        cy, cz = av + self.eta_c * diff, bv - diff
        vertex = cz > self.eta_d * cy + 1e-14
        new_y[need_charge] = np.where(vertex, 0, cy)[need_charge]
        new_z[need_charge] = np.where(vertex, 0, cz)[need_charge]
        out['y'], out['zp_eff'] = new_y, new_z
        diff = values['ramp_now'] - values['ramp_prev']
        diff = 0.5 * (np.clip(diff, -self.ramp_dn, self.ramp_up) - diff)
        diff[0] = 0
        out['ramp_now'] = values['ramp_now'] + diff
        out['ramp_prev'] = values['ramp_prev'] - diff
        return out

    def lower_bound(self, reflected, proximal, rho):
        data, tree = self.a, self.tree
        metric = rho * tree.metric[:, None]
        lp, lq, lv = [entry * metric for entry in self.network_duals]
        limit = self.cl * tree.weight[:, None]
        lp = np.clip(lp, -limit, limit)
        lq = np.clip(lq, -limit, limit)
        constant = -(lp * self.dp).sum() - (lq * self.dq).sum()
        ramp = self.ramp_weight * metric * (reflected['ramp_now'] - proximal['ramp_now'])
        ramp[0] = 0
        constant -= np.sum(np.maximum(ramp * self.ramp_up, -ramp * self.ramp_dn))
        pg_coeff = lp[:, data['generator_bus']] + ramp - tree.scatter @ ramp
        pg_linear = pg_coeff + tree.weight[:, None] * data['c1']
        pg_quad = tree.weight[:, None] * data['c2']
        pg_star = np.clip(-pg_linear / (2 * np.maximum(pg_quad, 1e-40)), 0, self.pg_cap)
        constant += np.sum(pg_star * (pg_linear + pg_quad * pg_star))
        constant -= np.sum(self.qg_cap * np.abs(lq[:, data['generator_bus']]))
        line_p = lp[:, self.child] - lp[:, self.parent] + lv * self.r_coeff
        line_q = lq[:, self.child] - lq[:, self.parent] + lv * self.x_coeff
        constant -= np.sum(self.ratings * np.hypot(line_p, line_q))
        volt_coeff = (-self.E @ lv.T).T
        constant += np.sum(np.minimum(volt_coeff * self.vl, volt_coeff * self.vh))
        eff_z = metric * np.maximum(reflected['zp_eff'] - proximal['zp_eff'], 0)
        eff_y = metric * (proximal['y'] - reflected['y'])
        eff_y = np.clip(eff_y, self.eta_d * eff_z, self.eta_c * eff_z)
        w_coeff = (eff_y - tree.scatter @ eff_y) / self.hours
        constant -= np.sum(eff_y[0] * data['initial']) / self.hours
        constant += np.sum(np.minimum(w_coeff, 0) * data['energy'])
        z_p_coeff = lp[:, data['battery_bus']] + eff_z
        z_q_coeff = lq[:, data['battery_bus']]
        u_coeff = data['invest'] - np.hypot(z_p_coeff, z_q_coeff).sum(axis=0)
        constant += np.sum(np.minimum(u_coeff, 0) * data['ucap'])
        return float(constant)

    def repair_setup(self):
        tree = self.tree
        self.gen_l = np.zeros_like(self.pg_cap)
        self.gen_h = self.pg_cap.copy()
        for row in range(tree.count - 1, 0, -1):
            pred = tree.prev[row]
            self.gen_l[pred] = np.maximum(self.gen_l[pred], self.gen_l[row] - self.ramp_up[row])
            self.gen_h[pred] = np.minimum(self.gen_h[pred], self.gen_h[row] + self.ramp_dn[row])
        parent, child = self.parent, self.child
        distance = np.zeros(self.bus_count, dtype=int)
        for _ in range(self.bus_count):
            proposed = distance[parent] + 1
            if np.array_equal(distance[child], proposed):
                break
            distance[child] = proposed
        self.layers = [np.flatnonzero(distance[child] == dep) for dep in range(1, distance.max() + 1)]
        self.volt_lo = np.broadcast_to(self.vl, (tree.count, self.bus_count)).T.copy()
        self.volt_hi = np.broadcast_to(self.vh, (tree.count, self.bus_count)).T.copy()
        self.steps = self.scaled_limits.T.copy()
        for row, failed in enumerate(self.line_failed):
            if failed >= 0:
                self.steps[failed, row] = np.inf
        for edges in reversed(self.layers):
            np.maximum.at(self.volt_lo, parent[edges], self.volt_lo[child[edges]] - self.steps[edges])
            np.minimum.at(self.volt_hi, parent[edges], self.volt_hi[child[edges]] + self.steps[edges])
        norm = np.hypot(self.r_coeff, self.x_coeff)
        self.axis_p = self.r_coeff / norm
        self.axis_q = self.x_coeff / norm
        self.inv_norm = 1 / norm

    def repair(self, candidate):
        a, tree = self.a, self.tree
        pg = np.clip(candidate['pg'], self.gen_l, self.gen_h)
        for row in range(1, tree.count):
            preceding = pg[tree.prev[row]]
            pg[row] = np.clip(pg[row], np.maximum(self.gen_l[row], preceding - self.ramp_dn[row]),
                              np.minimum(self.gen_h[row], preceding + self.ramp_up[row]))
        qg = np.clip(candidate['qg'], -self.qg_cap, self.qg_cap)
        u = np.clip(candidate['uc'][0], 0, a['ucap'])
        w = np.clip(candidate['w'], 0, a['energy'])
        y = np.empty_like(w)
        for row in range(tree.count):
            preceding = a['initial'] if row == 0 else w[tree.prev[row]]
            w[row] = np.minimum(w[row], preceding + self.hours * a['charge'] * u)
            y[row] = (preceding - w[row]) / self.hours
        zp = np.clip(candidate['zp'], -u, np.minimum(u, np.minimum(self.eta_d * y, self.eta_c * y)))
        qmax = np.sqrt(np.maximum((u - zp) * (u + zp), 0))
        zq = np.clip(candidate['zq'], -qmax, qmax)
        voltage = np.clip(candidate['v'].T, self.volt_lo, self.volt_hi)
        parent, child = self.parent, self.child
        for edges in self.layers:
            par_volt = voltage[parent[edges]]
            voltage[child[edges]] = np.clip(voltage[child[edges]], par_volt - self.steps[edges],
                                            par_volt + self.steps[edges])
        along = (voltage[parent] - voltage[child]).T * self.inv_norm
        available = self.ratings
        along = np.clip(along, -available, available)
        cross = -candidate['p'] * self.axis_q + candidate['q'] * self.axis_p
        max_cross = np.sqrt(np.maximum((available - along) * (available + along), 0))
        cross = np.clip(cross, -max_cross, max_cross)
        flow_p = along * self.axis_p - cross * self.axis_q
        flow_q = along * self.axis_q + cross * self.axis_p
        return dict(u=u, pg=pg, qg=qg, p=flow_p, q=flow_q, v=voltage.T * self.v_scale + self.v_ref,
                    w=w, y=y, zp=zp, zq=zq)

    def polish(self, dec):
        tree, a = self.tree, self.a
        pg, qg = dec['pg'], dec['qg']
        zp, zq = dec['zp'], dec['zq']
        u, y = dec['u'], dec['y']
        bat_bus = a['battery_bus']
        gen_bus = a['generator_bus']
        child_sets = [np.flatnonzero(tree.prev == row) for row in range(tree.count)]
        max_gen_at_penalty = np.clip((self.cl - a['c1']) / (2 * a['c2']), 0, a['pcap'])
        max_efficiency = np.minimum(y * self.eta_d, y * self.eta_c)
        _, first = np.unique(bat_bus, return_index=True)
        other = np.setdiff1d(np.arange(len(bat_bus)), first)
        layers = (first, other)
        for stage in range(3):
            miss_q = (self.dq.T - self.G @ qg.T - self.B @ zq.T + self.E @ dec['q'].T).T
            replacement = np.clip(qg + miss_q[:, gen_bus], -self.qg_cap, self.qg_cap)
            miss_q[:, gen_bus] += qg - replacement
            qg[:] = replacement
            avail_q = np.sqrt(np.maximum((u - zp) * (u + zp), 0))
            for indices in layers:
                buses = bat_bus[indices]
                original = zq[:, indices]
                bound = avail_q[:, indices]
                replacement = np.clip(original + miss_q[:, buses], -bound, bound)
                zq[:, indices] = replacement
                miss_q[:, buses] += original - replacement
            miss_p = (self.dp.T - self.G @ pg.T - self.B @ zp.T + self.E @ dec['p'].T).T
            avail_p = np.sqrt(np.maximum((u - zq) * (u + zq), 0))
            for indices in layers:
                buses = bat_bus[indices]
                original = zp[:, indices]
                bound = avail_p[:, indices]
                replacement = np.clip(original + miss_p[:, buses], -bound,
                                      np.maximum(-bound, np.minimum(bound, max_efficiency[:, indices])))
                zp[:, indices] = replacement
                miss_p[:, buses] += original - replacement
            order = range(tree.count) if stage % 2 == 0 else range(tree.count - 1, -1, -1)
            for row in order:
                lower, upper = self.gen_l[row].copy(), self.gen_h[row].copy()
                prev = tree.prev[row]
                if prev >= 0:
                    lower = np.maximum(lower, pg[prev] - self.ramp_dn[row])
                    upper = np.minimum(upper, pg[prev] + self.ramp_up[row])
                children = child_sets[row]
                if len(children):
                    lower = np.maximum(lower, (pg[children] - self.ramp_up[children]).max(axis=0))
                    upper = np.minimum(upper, (pg[children] + self.ramp_dn[children]).min(axis=0))
                target = np.minimum(pg[row] + miss_p[row, gen_bus], max_gen_at_penalty)
                pg[row] = np.clip(target, lower, upper)
        zp[:] = np.minimum(zp, max_efficiency)
        avail_q = np.sqrt(np.maximum((u - zp) * (u + zp), 0))
        zq[:] = np.clip(zq, -avail_q, avail_q)
        return dec

    def score(self, dec):
        a = self.a
        mp = self.dp.T - self.G @ dec['pg'].T - self.B @ dec['zp'].T + self.E @ dec['p'].T
        mq = self.dq.T - self.G @ dec['qg'].T - self.B @ dec['zq'].T + self.E @ dec['q'].T
        mismatch = (np.abs(mp).sum(axis=0) + np.abs(mq).sum(axis=0)) * self.cl
        pg = dec['pg']
        generation = (pg * (a['c1'] + a['c2'] * pg)).sum(axis=1)
        return float(a['invest'] @ dec['u'] + self.tree.weight @ (mismatch + generation))

    def validate(self, dec):
        a, tree = self.a, self.tree
        u, pg, qg = dec['u'], dec['pg'], dec['qg']
        w, y, zp, zq = dec['w'], dec['y'], dec['zp'], dec['zq']
        p, q, v = dec['p'], dec['q'], dec['v']
        active = self.ratings > 0
        from_volt = v[:, self.child] - v[:, self.parent] + 2 * (a['res'] * p + a['react'] * q)
        wprev = np.vstack([a['initial'], w[tree.prev[1:]]])
        pg_step = pg[1:] - pg[tree.prev[1:]]
        values = [np.abs(from_volt[active]).max(), np.max(np.abs(from_volt[~active]), initial=0) - self.spec['big_m'],
                  np.max(np.hypot(p, q) - self.ratings), np.max(np.abs(w + self.hours * y - wprev)),
                  np.max(np.hypot(zp, zq) - u), np.max(zp - self.eta_d * y), np.max(zp - self.eta_c * y),
                  np.max(-u), np.max(u - a['ucap']), np.max(-w), np.max(w - a['energy']),
                  np.max(a['vlow'] - v), np.max(v - a['vhigh']), np.max(-pg), np.max(pg - self.pg_cap),
                  np.max(np.abs(qg) - self.qg_cap)]
        if len(pg_step):
            values.extend((np.max(pg_step - self.ramp_up[1:]), np.max(-pg_step - self.ramp_dn[1:])))
        return float(np.max(values))

    def compact(self, output):
        a = self.a
        local = np.minimum(np.minimum(a['pcap'], a['ramp_up']), a['dp'][:, a['generator_bus']].min(axis=0))
        pg = np.minimum(local, self.pg_cap)
        mismatch = self.dp.sum(axis=1) + self.dq.sum(axis=1) - pg.sum(axis=1)
        self.best = float(self.tree.weight @ (self.cl * mismatch + (pg * (a['c1'] + a['c2'] * pg)).sum(axis=1)))
        with open(output, 'w') as file:
            json.dump({'objective': self.best, 'decisions': {'local_dispatch': local.tolist()}}, file)

    def optimize(self, output, stop, start):
        self.compact(output)
        rho = 8.0
        relaxation = 1.8
        iteration = 0
        checkpoint = start
        acceleration = Anderson(self.shadow, self.tree, self.ramp_weight)
        while time.monotonic() < stop:
            now = time.monotonic()
            report = now >= checkpoint
            affine = self.project_affine(self.shadow, rho, record=report)
            reflected = {key: 2 * arr - self.shadow[key] for key, arr in affine.items()}
            proximal = self.prox_devices(reflected, rho)
            iteration += 1
            residual = {key: proximal[key] - affine[key] for key in affine}
            if acceleration.saved is not None:
                squared = acceleration.norm(residual)
                if not np.isfinite(squared) or squared > 1.8 * acceleration.image_norm:
                    self.shadow = acceleration.saved
                    acceleration.saved = None
                    acceleration.clear()
                    acceleration.rejected += 1
                    continue
                acceleration.saved = None
                acceleration.accepted += 1
            image = {key: arr + relaxation * residual[key] for key, arr in self.shadow.items()}
            if iteration > 35 and iteration % 10 == 0:
                self.shadow = acceleration.acceleration(image, residual)
            else:
                self.shadow = image
            if report:
                decision = self.repair(affine)
                result = self.score(decision)
                if iteration > 1:
                    polished = self.polish({name: arr.copy() for name, arr in decision.items()})
                    polished_result = self.score(polished)
                    if polished_result < result and self.validate(polished) < 1e-8:
                        decision, result = polished, polished_result
                violation = self.validate(decision)
                self.dual_best = max(self.dual_best, self.lower_bound(reflected, proximal, rho))
                print(f'{now - start:7.1f}s  iter {iteration:6d}  objective {result:13.6f}  '
                      f'bound {self.dual_best:13.6f}  violation {violation:.2g}  '
                      f'accel {acceleration.accepted}/{acceleration.rejected}', flush=True)
                if violation < 1e-8 and result < self.best:
                    pack_save(output, decision, result)
                    self.best = result
                if self.best - self.dual_best <= self.best * 2e-6:
                    break
                elapsed = time.monotonic() - start
                checkpoint = time.monotonic() + min(55, max(3, 0.12 * elapsed))
                if stop - checkpoint < 7:
                    checkpoint = max(time.monotonic() + 1, stop - 7)
        print(f'Best feasible objective: {self.best:.10f}; lower bound: {self.dual_best:.10f}', flush=True)


def main():
    start = time.monotonic()
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    instance, output = map(Path, sys.argv[1:3])
    spec = json.loads(instance.read_text())
    with np.load(instance.parent / spec['data_file'], allow_pickle=False) as archive:
        data = {field: archive[field] for field in archive.files}
    solver = Optimizer(spec, data)
    reserve = min(25, max(3, seconds_left // 30))
    solver.optimize(output, start + max(0, seconds_left - reserve), start)


if __name__ == '__main__':
    main()
