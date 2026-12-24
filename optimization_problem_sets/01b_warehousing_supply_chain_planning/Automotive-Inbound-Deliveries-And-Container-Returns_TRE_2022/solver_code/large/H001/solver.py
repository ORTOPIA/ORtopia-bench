import os
import sys
import time

START = time.monotonic()
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'
if __name__ == '__main__':
    DEADLINE = START + int(os.environ['ORTOPIA_SECONDS_LEFT'])
else:
    DEADLINE = float('inf')

import base64
import io
import json
from pathlib import Path

import numpy as np


def log(*args):
    print(f'{time.monotonic() - START:.2f}s', *args, flush=True)


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for part in range(minimum, total + 1):
        for tail in partitions(total - part, part):
            yield (part,) + tail


def class_cost(weights, lower, upper, rate, linear, tolerance=1e-9):
    bounds = (weights[..., None] >= lower - tolerance) & (weights[..., None] <= upper + tolerance)
    result = np.min(np.where(bounds, rate, np.inf), axis=-1)
    return result * weights if linear else result


def stabilize_tariffs(ins, modes, quantity):
    """Encode the intended tariff on the correct side of floating-point boundaries."""
    quantity = quantity.copy()
    for mode in (1, 2):
        ids, dates = np.nonzero((modes[:, None] == mode) & (quantity > 0.))
        if not len(ids):
            continue
        original = quantity[ids, dates]
        low = np.zeros_like(original)
        high = np.ones_like(original)
        if mode == 1:
            classes = ((ins.full_weight[ids], ins.ces_lo, ins.ces_hi, ins.ces_cost),)
        else:
            bounds = (ins.ltl_lo[ids], ins.ltl_hi[ids], ins.ltl_cost[ids])
            classes = ((ins.full_weight[ids], *bounds), (ins.empty_weight[ids], *bounds))
        for weight, lower, upper, tariff in classes:
            physical = (original * weight)[:, None]
            feasible = (physical >= lower - 1e-9) & (physical <= upper + 1e-9)
            chosen = np.where(feasible, tariff, np.inf).argmin(axis=1)
            lower = np.broadcast_to(lower, feasible.shape)[np.arange(len(ids)), chosen] / weight
            upper = np.broadcast_to(upper, feasible.shape)[np.arange(len(ids)), chosen] / weight
            low = np.maximum(low, lower)
            high = np.minimum(high, upper)
        margin = 8 * np.finfo(quantity.dtype).eps
        movable = high - low > 2 * margin
        quantity[ids, dates] = np.where(movable, np.clip(original, low + margin, high - margin), original)
    return quantity


def stabilize_truckloads(ins, modes, quantity, trucks):
    """Place loads inside their existing truck capacities and conserve volume."""
    ids = np.flatnonzero(modes == 0)
    if not len(ids):
        return quantity
    original = quantity[ids]
    active = original > 0.
    margin = 32 * np.finfo(np.float64).eps
    lower = np.where(active, ins.cfg['min_load'] / ins.volume[ids, None], 0.)
    lower = np.where(original >= 1. / ins.days - 1e-10,
                     np.maximum(lower, 1. / ins.days), lower)
    capacity = np.minimum(trucks[ids, :, 0] / ins.loaded_unit[ids, None],
                          trucks[ids, :, 1] / ins.empty_unit[ids, None])
    upper = np.where(active, np.minimum(1., capacity - margin), 0.)
    feasible = ((upper >= lower).all(axis=1) & (upper.sum(axis=1) >= 1.)
                & (lower.sum(axis=1) <= 1.))
    adjusted = np.clip(original, lower, upper)
    correction = 1. - adjusted.sum(axis=1)
    slack = np.where(correction[:, None] > 0., upper - adjusted, adjusted - lower)
    dates = slack.argmax(axis=1)
    rows = np.arange(len(ids))
    feasible &= slack[rows, dates] >= np.abs(correction)
    adjusted[rows, dates] += correction
    quantity[ids[feasible]] = adjusted[feasible]
    return quantity


def evaluate(ins, arrays):
    """Check the exported formulation directly and price compatible freight classes."""
    mode, records, qty, single, freq, tick, stock, trucks, zone_trucks = (
        arrays[name] for name in ('mode', 'p', 'q', 'single', 'freq', 'tick', 'stock', 'trucks', 'zone_trucks')
    )
    n, days = ins.n, ins.days
    assert mode.shape == (n, 3) and records.shape == qty.shape == (n, days, 3)
    assert single.shape == (n,) and freq.shape == (n, len(ins.frequency))
    assert tick.shape == (n, days) and stock.shape == (n, days + 1)
    assert trucks.shape == (n, days, 2) and zone_trucks.shape == (days, ins.nz)
    tol = 1e-8
    assert np.isfinite(qty).all() and np.isfinite(stock).all()
    unit = 1. / ins.days
    assert mode.dtype == records.dtype == single.dtype == freq.dtype == tick.dtype == np.dtype('bool')
    assert np.issubdtype(trucks.dtype, np.integer) and np.issubdtype(zone_trucks.dtype, np.integer)
    assert np.all(trucks >= 0) and np.all(zone_trucks >= 0)
    assert np.all(mode.sum(axis=1) == 1) and np.all(records.sum(axis=2) <= 1)
    assert np.all(records <= mode[:, None, :]) and np.all(records.any(axis=1) >= mode)
    assert np.all(qty >= -tol) and np.all(qty <= records + tol)
    shipped = qty.sum(axis=-1)
    assert np.all(np.abs(shipped.sum(axis=1) - 1.) <= tol)
    assert np.all(qty[..., :2] * ins.volume[:, None, None] >= ins.cfg['min_load'] * records[..., :2] - tol)
    assert np.all(qty[..., 2] >= unit * records[..., 2] - tol)
    physical_volume = qty * ins.volume[:, None, None]
    freight = physical_volume * ins.density[:, None, None]
    assert np.all(freight[..., 1] <= ins.cfg['ces_max_weight'] + tol)
    assert np.all(freight[..., 2] >= ins.cfg['ltl_min_weight'] * records[..., 2] - tol)
    first, second = records[:, :ins.half], records[:, ins.half:]
    assert np.all((first != second) <= single[:, None, None])
    assert np.all(records.sum(axis=(1, 2)) <= 1 + ins.days * (~single))
    assert np.all(first.sum(axis=(1, 2)) >= ~single) and np.all(second.sum(axis=(1, 2)) >= ~single)
    assert np.all(qty[:, :ins.half, 2] <= qty[:, ins.half:, 2] + single[:, None] + tol)
    assert np.all(freq.sum(axis=1) == 1) and np.all(tick.sum(axis=1) == freq @ ins.frequency)
    assert np.all(shipped >= unit * tick - tol)
    balance = shipped - unit
    assert np.all(np.cumsum(balance, axis=1) + stock[:, :1] >= -tol)
    assert np.all(stock >= -tol)
    expected_change = balance.copy()
    expected_change[:, 0] += ins.safety
    assert np.all(np.abs(np.diff(stock, axis=1) - expected_change) <= tol)
    assert np.all(stock[:, 1:].T @ ins.load_coeff <= ins.warehouse + tol)
    assert np.all(qty[..., 0] * ins.loaded_unit[:, None] <= trucks[..., 0] + tol)
    assert np.all(qty[..., 0] * ins.empty_unit[:, None] <= trucks[..., 1] + tol)
    assert np.all(trucks[..., 0].sum(axis=0) + zone_trucks.sum(axis=1) <= ins.dock)
    assert np.all(records[..., 1].sum(axis=0) <= ins.ces_dock)
    for weight, capacity in ((ins.volume, ins.cfg['truck_volume']), (ins.full_weight, ins.cfg['truck_weight'])):
        per_zone = np.zeros((ins.nz, ins.days))
        np.add.at(per_zone, ins.zone, qty[..., 2] * weight[:, None])
        assert np.all(per_zone.T <= capacity * zone_trucks + tol)

    truck_charge = trucks.sum(axis=(1, 2)) @ ins.truck_cost
    ces_charge = class_cost(freight[..., 1], ins.ces_lo, ins.ces_hi, ins.ces_cost, False, tolerance=0.).sum()
    lower, upper, rate = (getattr(ins, name)[:, None, :] for name in ('ltl_lo', 'ltl_hi', 'ltl_cost'))
    empty_freight = physical_volume[..., 2] * ins.packing[:, None] * ins.empty_density[:, None]
    ltl_charge = class_cost(freight[..., 2], lower, upper, rate, True, tolerance=0.).sum()
    ltl_charge += class_cost(empty_freight, lower, upper, rate, True, tolerance=0.).sum()
    ordering_charge = ins.cfg['admin'] * records.sum()
    container_charge = ins.days * ins.holding[freq].sum()
    total = truck_charge + ces_charge + ltl_charge + ordering_charge + container_charge
    assert np.isfinite(total)
    return float(total)


class Instance:
    def __init__(self, filename):
        path = Path(filename)
        self.cfg = json.loads(path.read_text())
        with np.load(path.parent / self.cfg['data_file'], allow_pickle=False) as archive:
            self.__dict__.update({name: archive[name] for name in archive.files})
        self.n = self.cfg['suppliers']
        self.days = self.cfg['days']
        self.half = self.days // 2
        self.nz = self.cfg['zones']
        self.ns = self.cfg['storage_resources']
        self.rows = np.arange(self.n)
        self.dock = self.cfg['entrance']
        self.ces_dock = self.cfg['ces_count']
        self.full_weight = self.volume * self.density
        self.empty_volume = self.volume * self.packing
        self.empty_weight = self.empty_volume * self.empty_density
        self.loaded_unit = np.maximum(self.volume / self.cfg['truck_volume'], self.full_weight / self.cfg['truck_weight'])
        self.empty_unit = np.maximum(self.empty_volume / self.cfg['truck_volume'], self.empty_weight / self.cfg['truck_weight'])
        self.load_coeff = self.space.T.copy() * self.volume[:, None]
        self.net_warehouse = self.warehouse - self.safety @ self.load_coeff
        self.rotate = (np.arange(self.days)[None, :] - np.arange(self.days)[:, None]) % self.days
        self.rng = np.random.default_rng(470132)

    def patterns(self, indices, mode, day_units):
        qty = np.asarray(day_units, dtype='float64') / self.days
        present = qty > 1e-10
        count = present.sum(axis=-1)
        valid = (abs(qty.sum(axis=-1) - 1) < 1e-8) & (count >= 1)
        cyc = count != 1
        valid &= (~cyc | (present[:, :self.half] == present[:, self.half:]).all(axis=-1))
        valid &= (~cyc | present[:, :self.half].any(axis=-1))
        if mode == 2:
            valid &= (~cyc | (qty[:, :self.half] <= qty[:, self.half:] + 1e-9).all(axis=-1))
        min_volume = self.cfg['min_load'] if mode != 2 else 0
        valid &= (~present | (qty * self.volume[indices, None] >= min_volume - 1e-8)).all(axis=-1)
        def weight_params(name):
            return getattr(self, name)[indices, None, :]
        loaded = np.zeros(qty.shape, dtype=np.int16)
        empty = np.zeros_like(loaded)
        if mode == 0:
            loaded = np.ceil(qty * self.loaded_unit[indices, None] - 1e-10).astype(np.int16)
            empty = np.ceil(qty * self.empty_unit[indices, None] - 1e-10).astype(np.int16)
            transport = (loaded + empty).sum(axis=-1) * self.truck_cost[indices]
        elif mode == 1:
            weight = qty * self.full_weight[indices, None]
            valid &= (weight <= self.cfg['ces_max_weight'] + 1e-9).all(axis=-1)
            transport = class_cost(weight, self.ces_lo, self.ces_hi, self.ces_cost, False).sum(axis=-1)
        else:
            weight = qty * self.full_weight[indices, None]
            valid &= (~present | ((weight >= self.cfg['ltl_min_weight'] - 1e-9) & (qty >= 1 / self.days - 1e-9))).all(axis=-1)
            transport = (class_cost(weight, weight_params('ltl_lo'), weight_params('ltl_hi'), weight_params('ltl_cost'), True)
                         + class_cost(qty * self.empty_weight[indices, None], weight_params('ltl_lo'), weight_params('ltl_hi'), weight_params('ltl_cost'), True)).sum(axis=-1)
        eligible = (qty >= 1 / self.days - 1e-9).sum(axis=-1)
        rent = np.where(self.frequency <= eligible[:, None], self.holding[indices, :], np.inf)
        freq = rent.argmin(axis=-1)
        cost = transport + count * self.cfg['admin'] + self.days * np.take_along_axis(rent, freq[:, None], axis=-1)[:, 0]
        valid &= np.isfinite(cost)
        inventory = np.cumsum(qty - 1 / self.days, axis=-1)
        inventory -= inventory.min(axis=-1, keepdims=True)
        return dict(ind=indices[valid], mode=np.full(valid.sum(), mode, dtype=np.int8), qty=qty[valid], inv=inventory[valid],
                    cost=cost[valid], freq=freq[valid].astype(np.int8), loaded=loaded[valid], empty=empty[valid], count=count[valid].astype(np.int8))


class Catalogue:
    def __init__(self, ins):
        self.ins = ins
        self.batches = []

    def add(self, *args):
        batch = self.ins.patterns(*args)
        if len(batch['ind']):
            self.batches.append(batch)

    def compact(self, first=0, rich=False):
        if len(self.batches) <= first:
            return
        data = {key: np.concatenate([part[key] for part in self.batches[first:]]) for key in self.batches[first]}
        ind, mode, count = (data[key] for key in ('ind', 'mode', 'count'))
        cost = data['cost']
        storage = data['inv'].mean(axis=1)
        loaded = data['loaded'].sum(axis=1)
        key = ind * (3 * (self.ins.days + 1)) + mode * (self.ins.days + 1) + count
        keep = np.zeros(len(ind), dtype=bool)
        positions = np.arange(len(ind))
        order = np.argsort(key, kind='stable')
        sorted_key = key[order]
        starts = np.r_[0, np.flatnonzero(sorted_key[1:] != sorted_key[:-1]) + 1]
        groups = sorted_key[starts]
        endgroups = int(groups[-1]) + 1
        for dock_penalty in (0., 0.35, 1.2, 5.0) if rich else (0., 1.2):
            for storage_penalty in (0., 2., 6., 12., 24., 48., 96., 240., 1500.):
                score = cost + storage_penalty * storage + dock_penalty * loaded
                minima = np.full(endgroups, np.inf)
                minima[groups] = np.minimum.reduceat(score[order], starts)
                equal = np.abs(score - minima[key]) < 1e-9
                ties = np.full(endgroups, len(ind))
                np.minimum.at(ties, key[equal], positions[equal])
                keep[ties[groups]] = True
        self.batches[first:] = [{key: val[keep] for key, val in data.items()}]

    def finalize(self):
        self.compact(rich=True)
        data = self.batches[0]
        order = np.argsort(data['ind'], kind='stable')
        for key, val in data.items():
            setattr(self, key, val[order])
        self.avg = self.inv.mean(axis=1)
        self.ltot = self.loaded.sum(axis=1)
        self.starts = np.searchsorted(self.ind, np.arange(self.ins.n + 1))
        self.batches = [data]

    def basic(self, quick=False):
        ins = self.ins
        one = np.zeros((ins.n, ins.days))
        one[:, 0] = ins.days
        for mode in range(3):
            self.add(ins.rows, mode, one)
        gap_options = partitions(ins.half)
        if quick:
            gap_options = (tuple((j + 1) * ins.half // count - j * ins.half // count for j in range(count))
                           for count in range(1, ins.half + 1))
        for gaps in gap_options:
            dates = np.r_[0, np.cumsum(gaps)[:-1]]
            one.fill(0.)
            one[:, dates] = gaps
            one[:, dates + ins.half] = gaps
            for mode in range(3):
                self.add(ins.rows, mode, one)
            if len(self.batches) > 36:
                self.compact()
        self.compact()

    def master(self, wh_margin, dock_margin=48, ces_margin=7, maxtime=30):
        from scipy import sparse
        from scipy.optimize import linprog

        ins = self.ins
        size = len(self.ind)
        other = ins.nz * 2
        total = size + ins.nz
        indices = np.arange(size)
        mean_load = self.ltot / ins.days
        mean_ces = np.where(self.mode == 1, self.count / ins.days, 0.)
        is_ltl = self.mode == 2
        suppliers_ltl = self.ind[is_ltl]
        zones_ltl = ins.zone[suppliers_ltl]
        zonerows = np.arange(ins.nz)
        warehouses = (ins.load_coeff[self.ind] * self.avg[:, None]).T
        resource = sparse.vstack([
            sparse.csr_matrix(warehouses),
            sparse.csr_matrix(mean_load[None, :]),
            sparse.csr_matrix(mean_ces[None, :]),
            sparse.coo_matrix((np.r_[ins.volume[suppliers_ltl] / (ins.days * ins.cfg['truck_volume']),
                                        ins.full_weight[suppliers_ltl] / (ins.days * ins.cfg['truck_weight'])],
                               (np.r_[zones_ltl, zones_ltl + ins.nz], np.tile(indices[is_ltl], 2))), shape=(other, size))
        ]).tocsc()
        zonecols = sparse.coo_matrix((np.r_[np.ones(ins.nz), -np.ones(other)],
                                     (np.r_[np.full(ins.nz, ins.ns), ins.ns + 2 + zonerows, ins.ns + 2 + ins.nz + zonerows], np.tile(zonerows, 3))),
                                    shape=(ins.ns + 2 + other, ins.nz)).tocsc()
        upper = sparse.hstack([resource, zonecols], format='csc')
        equal = sparse.coo_matrix((np.ones(size), (self.ind, indices)), shape=(ins.n, total)).tocsc()
        capacity = np.r_[ins.net_warehouse - wh_margin, ins.dock - dock_margin, ins.ces_dock - ces_margin, np.zeros(other)]
        result = linprog(np.r_[self.cost, np.zeros(ins.nz)], A_ub=upper, b_ub=capacity, A_eq=equal,
                         b_eq=np.ones(ins.n), method='highs-ds', options={'time_limit': max(maxtime, 1.)})
        if not result.success:
            log('Master:', result.message)
            return None, None, None
        prob = result.x[:size]
        best = np.maximum.reduceat(prob, self.starts[:-1])
        same = prob == best[self.ind]
        selected = np.minimum.reduceat(np.where(same, indices, size), self.starts[:-1])
        dual = -result.ineqlin.marginals
        fractional = np.flatnonzero(best < 1. - 1e-6)
        log('Master', round(result.fun, 4), 'rounded', round(self.cost[selected].sum(), 4), 'modes', np.bincount(self.mode[selected], minlength=3),
            'fractional', len(fractional), 'duals', np.round(dual[:ins.ns + 2], 5))
        return selected, dual, result.fun


class Balance:
    def __init__(self, catalogue, selected, phase=None):
        self.cat = catalogue
        self.ins = ins = catalogue.ins
        self.selected = selected.copy()
        self.phase = (ins.rng.integers(0, ins.days, size=ins.n) if phase is None else phase.copy())
        asyl = (catalogue.mode[self.selected] == 2) & (catalogue.count[self.selected] > 1)
        self.valid_rotations = np.ones((ins.n, ins.days), dtype=bool)
        asy_qty = catalogue.qty[self.selected[asyl, None, None], ins.rotate[None, :, :]]
        self.valid_rotations[asyl] = (asy_qty[:, :, :ins.half] <= asy_qty[:, :, ins.half:] + 1.e-10).all(axis=-1)
        reset = ~self.valid_rotations[ins.rows, self.phase]
        self.phase[reset] = self.valid_rotations[reset].argmax(axis=1)
        self.inventory = np.zeros((ins.days, ins.ns))
        self.loaded = np.zeros(ins.days)
        self.ces = np.zeros(ins.days)
        self.lt = np.zeros((ins.nz, ins.days, 2))
        self.vehicle = np.array([ins.volume / ins.cfg['truck_volume'], ins.full_weight / ins.cfg['truck_weight']]).T
        self.zonecount = np.zeros((ins.nz, ins.days))
        self.dock = np.zeros(ins.days)
        self.stock_scale = ins.net_warehouse * 0.003
        self.dock_scale = 8.
        self.ces_scale = 4.
        self.refresh()

    def refresh(self):
        cat, ins = self.cat, self.ins
        at = ins.rotate[self.phase]
        self.inventory[:] = cat.inv[self.selected[:, None], at].T @ ins.load_coeff
        self.loaded[:] = cat.loaded[self.selected[:, None], at].sum(axis=0)
        ces_mask = cat.mode[self.selected] == 1
        self.ces[:] = (cat.qty[self.selected[ces_mask, None], at[ces_mask]] > 1e-10).sum(axis=0)
        ltl_mask = cat.mode[self.selected] == 2
        self.lt.fill(0.)
        np.add.at(self.lt, ins.zone[ltl_mask], cat.qty[self.selected[ltl_mask, None], at[ltl_mask]][:, :, None] * self.vehicle[ltl_mask, None, :])
        self.zonecount[:] = np.ceil(self.lt.max(axis=-1) - 1e-10)
        self.dock[:] = self.loaded + self.zonecount.sum(axis=0)

    def violation(self):
        return (max(0., np.max(self.inventory - self.ins.net_warehouse)), max(0., np.max(self.dock - self.ins.dock)),
                max(0., np.max(self.ces - self.ins.ces_dock)))

    def walk(self, passes, deadline, repair=False):
        ins, cat = self.ins, self.cat
        scale2 = self.stock_scale ** -2
        modes = cat.mode[self.selected]
        stock_target = np.minimum(self.inventory.mean(axis=0), ins.net_warehouse - 2.)
        dock_target = min(self.dock.mean(), ins.dock - 2.)
        ces_target = min(self.ces.mean(), ins.ces_dock - 1.)
        for sweep in range(passes):
            if time.monotonic() > deadline:
                break
            for supplier in ins.rng.permutation(ins.n):
                col = self.selected[supplier]
                phase = self.phase[supplier]
                typ = modes[supplier]
                zone = ins.zone[supplier]
                coeff = ins.load_coeff[supplier]
                remaining = self.inventory - cat.inv[col, ins.rotate[phase]][:, None] * coeff
                warehouse = cat.inv[col, ins.rotate]
                if repair:
                    extra = np.maximum(remaining[None, :, :] + warehouse[:, :, None] * coeff - ins.net_warehouse, 0.)
                    score = 1e4 * ((extra * extra).sum(axis=1) @ scale2)
                    delta = (remaining - stock_target) @ (coeff * scale2)
                    score += 0.00005 * (warehouse @ delta)
                else:
                    delta = (remaining - stock_target) @ (coeff * scale2)
                    score = 2. * (warehouse @ delta)
                if typ == 0:
                    truck = cat.loaded[col, ins.rotate]
                    before = self.dock - truck[phase]
                    mix = before + truck
                    score += 0.7 * np.square((mix - dock_target) / self.dock_scale).sum(axis=1) * (0.001 if repair else 1.)
                elif typ == 1:
                    arrivals = cat.qty[col, ins.rotate] > 1e-10
                    before = self.ces - arrivals[phase]
                    mix = before + arrivals
                    score += 0.9 * np.square((mix - ces_target) / self.ces_scale).sum(axis=1) * (0.001 if repair else 1.)
                else:
                    zoneloads = cat.qty[col, ins.rotate, None] * self.vehicle[supplier]
                    without = self.lt[zone] - zoneloads[phase]
                    allt = without + zoneloads
                    newcount = np.ceil(allt.max(axis=-1) - 1e-10)
                    before = self.dock - self.zonecount[zone]
                    mix = before + newcount
                    score += (0.012 * (allt.max(axis=-1) ** 2).sum(axis=1) + 0.7 * np.square((mix - dock_target) / self.dock_scale).sum(axis=1)) * (0.001 if repair else 1.)
                if repair and typ != 1:
                    score += 1e4 * np.square(np.maximum(mix - ins.dock, 0.) / self.dock_scale).sum(axis=1)
                elif repair:
                    score += 1e4 * np.square(np.maximum(mix - ins.ces_dock, 0.) / self.ces_scale).sum(axis=1)
                score[~self.valid_rotations[supplier]] = np.inf
                newphase = np.argmin(score)
                if score[newphase] + 1e-12 < score[phase]:
                    self.phase[supplier] = newphase
                    self.inventory[:] = remaining + warehouse[newphase, :, None] * coeff
                    if typ == 0:
                        self.dock[:] = mix[newphase]
                    elif typ == 1:
                        self.ces[:] = mix[newphase]
                    else:
                        self.lt[zone] = allt[newphase]
                        self.zonecount[zone] = newcount[newphase]
                        self.dock[:] = mix[newphase]
            if max(self.violation()) < 1e-7:
                break
        self.refresh()

    def export(self, output, best=float('inf')):
        cat, ins = self.cat, self.ins
        if max(self.violation()) > 1e-6:
            return best
        at = ins.rotate[self.phase]
        mode_index = cat.mode[self.selected]
        qty = stabilize_tariffs(ins, mode_index, cat.qty[self.selected[:, None], at])
        trucks = np.stack([cat.loaded[self.selected[:, None], at], cat.empty[self.selected[:, None], at]], axis=-1).astype(np.int64)
        qty = stabilize_truckloads(ins, mode_index, qty, trucks)
        active = qty > 1e-10
        mode = np.eye(3, dtype=bool)[mode_index]
        q = mode[:, None, :] * qty[:, :, None]
        p = mode[:, None, :] & active[:, :, None]
        single = active.sum(axis=1) == 1
        frequency = cat.freq[self.selected]
        eligible = qty >= 1 / ins.days - 1e-9
        tick = eligible & (np.cumsum(eligible, axis=-1) <= ins.frequency[frequency, None])
        freq = np.eye(len(ins.frequency), dtype=bool)[frequency]
        cum = np.cumsum(qty - 1 / ins.days, axis=1)
        initial = np.maximum(0., -cum.min(axis=1))
        stock = np.concatenate([initial[:, None], np.maximum(0., (initial + ins.safety)[:, None] + cum)], axis=1)
        catalogue_cost = cat.cost[self.selected].sum()
        if catalogue_cost > best - 1e-7:
            return best
        zone_load = np.zeros_like(self.lt)
        is_ltl = mode[:, 2]
        np.add.at(zone_load, ins.zone[is_ltl], qty[is_ltl, :, None] * self.vehicle[is_ltl, None, :])
        zone_trucks = np.ceil(zone_load.max(axis=-1)).T.astype(np.int64)
        arrays = dict(mode=mode, p=p, q=q, single=single, freq=freq, tick=tick, stock=stock, trucks=trucks, zone_trucks=zone_trucks)
        try:
            cost = evaluate(ins, arrays)
        except AssertionError:
            log('Candidate failed export verification; retaining previous incumbent.')
            return best
        if abs(catalogue_cost - cost) >= 1e-5:
            log('Verified objective differs from catalogue:', cost, catalogue_cost)
        if cost >= best - 1e-7:
            return best
        with io.BytesIO() as buffer:
            np.savez_compressed(buffer, **arrays)
            payload = base64.b64encode(buffer.getvalue()).decode('ascii')
        temporary = str(output) + '.part'
        with open(temporary, 'w') as handle:
            json.dump({'objective': float(cost), 'npz_base64': payload}, handle, separators=(',', ':'))
        os.replace(temporary, output)
        log('Incumbent', round(cost, 6), 'min warehouse slack', (ins.warehouse - stock[:, 1:].T @ ins.load_coeff).min(),
            'min dock slack', ins.dock - (trucks[..., 0].sum(axis=0) + zone_trucks.sum(axis=1)).max(),
            'min CES slack', ins.ces_dock - p[..., 1].sum(axis=0).max())
        return cost


class Independent:
    def __init__(self, ins):
        self.ins = ins
        self.fixed = np.full((ins.days + 1, ins.n), np.inf)
        for count in range(1, ins.days + 1):
            self.fixed[count] = count * ins.cfg['admin'] + ins.days * ins.holding[:, ins.frequency <= count].min(axis=1)
        if not (ins.frequency[0] == 1 and np.all(ins.frequency[1:] % 2 == 0)
                and np.all(np.diff(ins.frequency) > 0) and ins.frequency[-1] <= ins.days
                and np.all(ins.volume / ins.days >= ins.cfg['min_load'])
                and ins.cfg['admin'] >= 0 and np.all(ins.truck_cost > 0)):
            raise ValueError('Input does not support the independent truckload count reduction.')
        self.counts = list(map(int, ins.frequency))
        self.sections = {count: np.array([gaps for gaps in partitions(ins.half) if len(gaps) == count])
                         for count in range(1, ins.half + 1)}

    def full_truckload(self):
        """Merge uncounted loads into counted ones and maximize volume for each truck budget."""
        ins = self.ins
        max_count = max(self.counts)
        num_trucks = int(np.max(np.ceil(ins.loaded_unit) + np.ceil(ins.empty_unit))) + 2 * (max_count - 1)
        truck_options = np.arange(num_trucks + 1)
        loaded = np.floor(truck_options * (ins.loaded_unit / (ins.loaded_unit + ins.empty_unit))[:, None]).astype(int)
        caps = np.maximum(np.minimum(loaded / ins.loaded_unit[:, None], (truck_options - loaded) / ins.empty_unit[:, None]),
                          np.minimum((loaded + 1) / ins.loaded_unit[:, None], (truck_options - loaded - 1) / ins.empty_unit[:, None]))
        if (caps[:, 2] * ins.days < 1).any():
            raise ValueError('Truck capacities do not cover one day of supplier demand.')
        scores = np.full((ins.n, num_trucks + 1), -np.inf)
        scores[:, 0] = 0.
        predecessors = [None]
        best = np.full(ins.n, np.inf)
        best_count = np.empty(ins.n, dtype=np.int16)
        best_trucks = np.empty(ins.n, dtype=np.int16)
        for count in range(1, max_count + 1):
            new = np.full_like(scores, -np.inf)
            step = np.zeros(scores.shape, dtype=np.uint8)
            minimum_before = 2 * (count - 1)
            for option in range(2, num_trucks - minimum_before + 1):
                start = minimum_before + option
                existing = new[:, start:]
                alternative = scores[:, minimum_before:num_trucks + 1 - option] + caps[:, option, None]
                better = alternative > existing + 1e-12
                np.copyto(step[:, start:], option, where=better)
                np.copyto(existing, alternative, where=better)
            scores = new
            predecessors.append(step)
            if count not in self.counts:
                continue
            feasible = scores >= 1. - 1e-12
            first = feasible.argmax(axis=1)
            cost = np.where(feasible.any(axis=1), first * ins.truck_cost + self.fixed[count], np.inf)
            update = cost < best
            best[update] = cost[update]
            best_count[update] = count
            best_trucks[update] = first[update]
        return best, best_count, best_trucks, predecessors, caps

    def ces(self):
        ins = self.ins
        minimum = np.maximum(ins.ces_lo[1:], (ins.cfg['min_load'] * ins.density)[:, None]) / ins.full_weight[:, None] * ins.days
        maximum = np.minimum(ins.ces_hi[1:], ins.cfg['ces_max_weight']) / ins.full_weight[:, None] * ins.days
        eligible = maximum >= 1. - 1e-12
        if not (np.all(eligible[:, 1:]) and np.all(minimum <= maximum)
                and np.all(np.diff(minimum, axis=1) >= 0) and ins.ces_hi[0] == 0
                and ins.ces_cost[0] == 0):
            raise ValueError('Input does not support promoting the largest CES classes first.')
        promotion = np.maximum(1. - minimum, 0.)
        best = np.full(ins.n, np.inf)
        classes = np.zeros((ins.n, 3), dtype=np.int8)
        frequency = np.zeros(ins.n, dtype=np.int8)
        for count in (1, *range(2, ins.days + 1, 2)):
            for num_large in range(count + 1):
                for num_medium in range(count - num_large + 1):
                    num_small = count - num_large - num_medium
                    lower = num_large * minimum[:, 2] + num_medium * minimum[:, 1] + num_small * minimum[:, 0]
                    upper = num_large * maximum[:, 2] + num_medium * maximum[:, 1] + num_small * maximum[:, 0]
                    possible = (lower <= ins.days + 1e-9) & (upper >= ins.days - 1e-9)
                    if not possible.any():
                        continue
                    transport = (num_small * ins.ces_cost[1] + num_medium * ins.ces_cost[2] + num_large * ins.ces_cost[3]
                                 + count * ins.cfg['admin'])
                    if not np.any(possible & (transport + ins.days * ins.holding.min(axis=1) < best)):
                        continue
                    for freq_index, freq in enumerate(ins.frequency):
                        if freq > count:
                            break
                        need_medium = min(num_medium, max(0, freq - num_large))
                        need_small = max(0, freq - num_large - need_medium)
                        total_lower = lower + need_medium * promotion[:, 1] + need_small * promotion[:, 0]
                        valid = possible & (total_lower <= ins.days + 1e-9)
                        if need_small:
                            valid &= eligible[:, 0]
                        cost = transport + ins.days * ins.holding[:, freq_index]
                        update = valid & (cost < best - 1e-10)
                        best[update] = cost[update]
                        classes[update] = (num_small, num_medium, num_large)
                        frequency[update] = freq_index
        return best, classes, frequency, minimum, maximum

    def ltl(self, incumbent):
        """Shift each shipment's excess over its rate breakpoint into the largest one."""
        ins = self.ins
        best = incumbent.copy()
        recipes = {}
        top = (ins.full_weight + ins.empty_weight) * ins.ltl_cost[:, -1]
        if not (np.all(ins.ltl_cost[:, 1:] <= ins.ltl_cost[:, :-1])
                and np.allclose(ins.ltl_hi[:, :-1], ins.ltl_lo[:, 1:], atol=1e-12, rtol=0.)
                and (ins.ltl_lo[:, 0] == 0).all()
                and (ins.ltl_hi[:, -1] >= np.maximum(ins.full_weight, ins.empty_weight)).all()):
            raise ValueError('Less-than-truckload rates do not have the expected nested price structure.')
        combinations = {}
        for count in self.counts:
            for levels in range(1, 6):
                def compositions(total, size):
                    if size == 1:
                        yield (total,)
                    else:
                        for choice in range(total + 1):
                            for tail in compositions(total - choice, size - 1):
                                yield (choice,) + tail
                combinations[count, levels] = np.array(list(compositions(count - 1, levels)), dtype=np.int16)
        for supplier in np.flatnonzero(top + self.fixed[self.counts].min(axis=0) < best - 1e-9):
            full, empty = ins.full_weight[supplier], ins.empty_weight[supplier]
            lo = ins.ltl_lo[supplier]
            rates = ins.ltl_cost[supplier]
            low = max(1. / ins.days, ins.cfg['ltl_min_weight'] / full)
            base = np.r_[low, lo[1:] / full, lo[1:] / empty]
            base = np.unique(base[(base >= low) & (base <= 1.)])
            def unit_slope(qty):
                return (full * rates[((qty[..., None] * full) >= (lo[1:] - 1e-11)).sum(axis=-1)]
                        + empty * rates[((qty[..., None] * empty) >= (lo[1:] - 1e-11)).sum(axis=-1)])
            base_cost = base * unit_slope(base)
            for count in self.counts:
                fixed = self.fixed[count, supplier]
                if fixed + top[supplier] >= best[supplier] - 1e-9:
                    continue
                recipe = combinations[count, len(base)]
                large = 1. - np.einsum('ij,j->i', recipe, base)
                valid = (large[:, None] + 1e-11 >= base) | (recipe == 0)
                valid = valid.all(axis=1) & (large >= low - 1e-11)
                variable = np.einsum('ij,j->i', recipe, base_cost) + large * unit_slope(large)
                total = np.where(valid, fixed + variable, np.inf)
                winner = total.argmin()
                if total[winner] + 1e-9 < best[supplier]:
                    best[supplier] = total[winner]
                    # Spreading freight within a rate segment leaves the cost unchanged.
                    q = np.r_[np.repeat(base, recipe[winner]), large[winner]]
                    same_slope = unit_slope(q) == unit_slope(q[-1])
                    q[same_slope] = q[same_slope].mean()
                    recipes[supplier] = q * ins.days
        return best, recipes

    def arrangement(self, lower, upper, ltl=False, tries=14):
        ins = self.ins
        count = len(upper)
        if count == 1:
            q = np.zeros(ins.days)
            q[0] = ins.days
            return q
        k = count // 2
        floor, ceil = 0., ins.days * 1.
        for _ in range(31):
            level = (floor + ceil) * 0.5
            if np.clip(level, lower, upper).sum() < ins.days:
                floor = level
            else:
                ceil = level
        target = np.clip((floor + ceil) * .5, lower, upper)
        order = np.lexsort((upper, target))
        permutations = np.tile(order, (tries, 1))
        if k > 1:
            permutations[1] = np.ravel(np.stack([order[:k], order[k:]], axis=1))
        for attempt in range(2, tries):
            if attempt % 4 == 3:
                permutations[attempt] = ins.rng.permutation(order)
            else:
                permutations[attempt] = order.reshape(-1, 2)[ins.rng.permutation(k)].ravel()
        pairs = permutations.reshape(tries, k, 2)
        if ltl:
            choices = np.take_along_axis(pairs, np.argsort(target[pairs], axis=-1), axis=-1)
        else:
            flip = ins.rng.integers(0, 2, size=(tries, k))
            flip[0] = np.arange(k) % 2
            choices = np.take_along_axis(pairs, np.stack([flip, 1 - flip], axis=-1), axis=-1)
        rank = np.argsort(np.argsort(target[choices].mean(axis=-1), axis=1, kind='stable'), axis=1, kind='stable')
        choices = choices.transpose(0, 2, 1).reshape(tries, count)
        cuts = self.sections[k][:, rank].transpose(1, 0, 2)
        cuts = np.concatenate([cuts, cuts], axis=-1)
        lows = lower[choices][:, None, :]
        highs = upper[choices][:, None, :]
        costs_right = cuts - highs
        costs_left = lows - cuts
        residual = np.zeros(cuts.shape)
        for _ in range(count):
            nxt = np.maximum(residual, np.roll(residual + costs_right, -1, axis=-1))
            nxt = np.maximum(nxt, np.roll(residual, 1, axis=-1) + costs_left)
            if np.max(nxt - residual) < 1e-11:
                break
            residual = nxt
        inventory = np.sum(cuts * (residual + (cuts - 1.) * .5), axis=-1)
        aidx, gidx = np.unravel_index(np.argmin(inventory), inventory.shape)
        intervals = cuts[aidx, gidx]
        previous = np.roll(residual[aidx, gidx], 1)
        shipment = intervals + residual[aidx, gidx] - previous
        dates = np.r_[0, intervals.cumsum()[:-1]]
        if ltl:
            shipment = lower[choices[aidx]]
        else:
            lo = lower[choices[aidx]]
            hi = upper[choices[aidx]]
            shipment = np.clip(shipment, lo, hi)
            correction = ins.days - shipment.sum()
            if correction > 0:
                idx = (hi - shipment).argmax()
            else:
                idx = (shipment - lo).argmax()
            if abs(correction) < 1e-7:
                shipment[idx] += correction
        q = np.zeros(ins.days)
        q[dates] = shipment
        return q

    def run(self, cat, output, best):
        ins = self.ins
        ftl, dispatches, truck_budget, predecessors, caps = self.full_truckload()
        log('Finished exact full-truckload pricing')
        ces, classes, freq, ces_lower, ces_upper = self.ces()
        log('Finished exact CES pricing')
        lower_bound, recipes = self.ltl(np.minimum(ftl, ces))
        log('Independent-supplier lower bound', lower_bound.sum())
        types = np.where(ftl <= ces, 0, 1)
        types[list(recipes)] = 2
        log('Exact modes', np.bincount(types, minlength=3))
        profiles = np.zeros((ins.n, ins.days))
        for supplier, kind in enumerate(types):
            if time.monotonic() > DEADLINE - 2.:
                return best, lower_bound.sum(), None
            if kind == 0:
                count = int(dispatches[supplier])
                cap = []
                number = truck_budget[supplier]
                for step in range(count, 0, -1):
                    choice = predecessors[step][supplier, number].item()
                    cap.append(caps[supplier, choice] * ins.days)
                    number -= choice
                upper = np.array(cap)
                lower = np.ones(count)
            elif kind == 1:
                labels = np.repeat(np.arange(3), classes[supplier])
                upper = ces_upper[supplier, labels]
                lower = ces_lower[supplier, labels].copy()
                chosen = np.argsort(labels)[-ins.frequency[freq[supplier]]:]
                lower[chosen] = np.maximum(lower[chosen], 1.)
            else:
                upper = lower = recipes[supplier]
            profiles[supplier] = self.arrangement(lower, upper, ltl=kind == 2)
        exactcat = Catalogue(ins)
        for kind in range(3):
            ids = ins.rows[types == kind]
            if len(ids):
                exactcat.add(ids, kind, profiles[ids])
        exactcat.finalize()
        costs = exactcat.cost
        if len(costs) == ins.n:
            log('Exact profile cost', costs.sum(), 'maximum local gap', (costs - lower_bound).max())
            state = Balance(exactcat, exactcat.starts[:-1])
            state.walk(30, DEADLINE - 1.5)
            if max(state.violation()) > 1e-7:
                state.walk(30, DEADLINE - 1., repair=True)
            log('Exact profile balance violation', state.violation(), 'mean warehouse slacks', np.round(ins.net_warehouse - state.inventory.mean(axis=0), 2))
            best = state.export(output, best)
        for batch in exactcat.batches:
            cat.batches.append(batch)
        return best, lower_bound.sum(), exactcat


def main():
    ins = Instance(sys.argv[1])
    cat = Catalogue(ins)
    output = sys.argv[2]
    cat.basic(quick=True)
    cat.finalize()
    log('Quick catalogue', len(cat.ind))
    best = float('inf')
    phase = None
    minimum = np.minimum.reduceat(cat.cost, cat.starts[:-1])
    selected = np.minimum.reduceat(np.where(cat.cost == minimum[cat.ind], np.arange(len(cat.ind)), len(cat.ind)), cat.starts[:-1])
    state = Balance(cat, selected)
    state.walk(8, DEADLINE - 1.)
    best = state.export(output, best)
    if time.monotonic() < DEADLINE - 5.:
        try:
            best, bound, _ = Independent(ins).run(cat, output, best)
        except ValueError as error:
            log('Independent pricing unavailable:', error)
        else:
            if abs(best - bound) <= 1e-6:
                log('Independent lower bound attained; solution is optimal to numerical precision.')
                return
    if time.monotonic() < DEADLINE - 21.:
        cat.basic()
        cat.finalize()
    for margin, dockmargin, cesmargin in ((300, 75, 14), (100, 52, 7), (44, 45, 4), (15, 42, 2), (6, 40, 1)):
        if time.monotonic() > DEADLINE - 10 and np.isfinite(best):
            break
        selected, dual, lp = cat.master(margin, dockmargin, cesmargin, maxtime=min(35, DEADLINE - time.monotonic() - 7))
        if selected is None:
            continue
        state = Balance(cat, selected, phase)
        state.walk(12, DEADLINE - 6)
        if max(state.violation()) > 1e-7:
            state.walk(12, DEADLINE - 5, repair=True)
        log('Balance violation', state.violation())
        if max(state.violation()) < 1e-7:
            phase = state.phase.copy()
            best = state.export(output, best)
    if not np.isfinite(best):
        raise RuntimeError('No feasible incumbent constructed')


if __name__ == '__main__':
    main()
