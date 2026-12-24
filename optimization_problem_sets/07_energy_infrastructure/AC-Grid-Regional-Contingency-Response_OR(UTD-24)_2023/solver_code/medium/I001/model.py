import math
import numpy as np


class _Grid:
    """Array representation, preserving all original equipment and scenario labels."""

    def __init__(self, data):
        raw = data['raw']
        scale = data['system']['sbase']
        self.instance_id = data['metadata']['instance_id']
        self.bus = list(raw['buses'])
        bus_index = {int(key): index for index, key in enumerate(self.bus)}
        self.n = len(self.bus)
        self.ref = bus_index[data['system']['reference_bus']]
        self.angle_indices = np.delete(np.arange(self.n), self.ref)
        buses = list(raw['buses'].values())
        self.volt_lo = np.array([[bus['NVLO'] for bus in buses], [bus['EVLO'] for bus in buses]])
        self.volt_hi = np.array([[bus['NVHI'] for bus in buses], [bus['EVHI'] for bus in buses]])
        self.area = np.array([bus['AREA'] for bus in buses])
        self.load_p, self.load_q, self.fixed_g, self.fixed_b = np.zeros((4, self.n))
        for row in raw['loads']:
            if row['STATUS']:
                index = bus_index[row['I']]
                self.load_p[index] += row['PL'] / scale
                self.load_q[index] += row['QL'] / scale
        for row in raw['fixed_shunts']:
            if row['STATUS']:
                index = bus_index[row['I']]
                self.fixed_g[index] += row['GL'] / scale
                self.fixed_b[index] += row['BL'] / scale
        self.shunt_lo, self.shunt_hi = np.zeros((2, self.n))
        for key, row in raw['switched_shunts'].items():
            if row['STAT']:
                index = bus_index[int(key)]
                for steps, step in zip(row['N'], row['B']):
                    if steps == 0 or step == 0:
                        break
                    self.shunt_lo[index] += min(0, steps * step) / scale
                    self.shunt_hi[index] += max(0, steps * step) / scale
        self.gen = list(raw['generators'])
        self.gen_bus = np.array([bus_index[row['I']] for row in raw['generators'].values()])
        self.on_g = np.array([bool(row['STAT']) for row in raw['generators'].values()])
        bounds = np.array([[row[field] / scale for row in raw['generators'].values()]
                           for field in ('PB', 'PT', 'QB', 'QT')])
        self.p_lo, self.p_hi, self.q_lo, self.q_hi = bounds
        self.alpha = np.zeros(len(self.gen))
        self.curves = {}
        self.hulls = {}
        self.base_lo, self.base_hi = self.p_lo.copy(), self.p_hi.copy()
        costs = raw['cost']
        for index in np.flatnonzero(self.on_g):
            key = self.gen[index]
            self.alpha[index] = raw['inl'][key]['R']
            record = costs['cost_tables'][costs['dispatch_tables'][costs['dispatch'][key]['DSPTBL']]['CTBL']]
            powers = np.array(record['X'][:record['NPAIRS']]) / scale
            values = np.array(record['Y'][:record['NPAIRS']])
            self.curves[index] = powers, values
            ordered = sorted(range(len(powers)), key=lambda h: (powers[h], values[h]))
            hull = []
            for sample in ordered:
                if hull and powers[hull[-1]] == powers[sample]:
                    continue
                while len(hull) >= 2:
                    left, middle = hull[-2:]
                    if ((values[middle] - values[left]) * (powers[sample] - powers[middle])
                            < (values[sample] - values[middle]) * (powers[middle] - powers[left])):
                        break
                    hull.pop()
                hull.append(sample)
            self.hulls[index] = np.array(hull)
            self.base_lo[index] = max(self.p_lo[index], powers.min())
            self.base_hi[index] = min(self.p_hi[index], powers.max())
        self.equipment = []
        origins, destinations, lines, self_g, self_b, cross_g, cross_b, phase, ratings = ([] for _ in range(9))
        for kind in ('line', 'transformer'):
            for key, row in raw[kind + 's'].items():
                is_line = kind == 'line'
                if not row['ST' if is_line else 'STAT']:
                    continue
                self.equipment.append((kind, key))
                origins.append(bus_index[row['I']])
                destinations.append(bus_index[row['J']])
                lines.append(is_line)
                res, react = (row['R'], row['X']) if is_line else (row['R12'], row['X12'])
                conductance, susceptance = res / (res**2 + react**2), -react / (res**2 + react**2)
                if is_line:
                    self_g.append((conductance, conductance))
                    self_b.append((susceptance + row['B']/2,) * 2)
                    tap, phase_shift = 1.0, 0.0
                    ratings.append((row['RATEA'] / scale, row['RATEC'] / scale))
                else:
                    tap, phase_shift = row['WINDV1'] / row['WINDV2'], math.radians(row['ANG1'])
                    self_g.append((conductance / tap**2 + row['MAG1'], conductance))
                    self_b.append((susceptance / tap**2 + row['MAG2'], susceptance))
                    ratings.append((row['RATA1'] / scale, row['RATC1'] / scale))
                cross_g.append(conductance/tap)
                cross_b.append(susceptance/tap)
                phase.append(phase_shift)
        self.orig = np.array(origins)
        self.dest = np.array(destinations)
        self.end = np.column_stack((self.orig, self.dest))
        self.other = self.end[:, ::-1]
        self.line = np.array(lines, dtype=bool)
        self.self_g, self.self_b = np.array(self_g), np.array(self_b)
        self.cross_g, self.cross_b = np.array(cross_g)[:, None], np.array(cross_b)[:, None]
        self.phase = np.array(phase)[:, None] * np.array([1.0, -1.0])
        self.ratings = np.array(ratings).T
        self.count = len(self.equipment)
        tables = data['penalty']['table']
        self.delta = data['penalty']['delta']
        labels = ('P', 'Q', 'S')
        self.width = [np.array([float(x)/scale for x in tables[letter + 'ViolMax']]) for letter in labels]
        self.price = [np.array(tables[letter + 'ViolCost']) * scale for letter in labels]
        self.labels = [None] + list(raw['contingencies'])
        self.scenarios = [_State(self, None, None)]
        for key, record in raw['contingencies'].items():
            self.scenarios.append(_State(self, record['type'], record['equipment']))

    def generation_cost(self, power, weights=False):
        values = np.zeros(len(self.gen))
        mixes = {}
        for index, (xp, yp) in self.curves.items():
            hull = self.hulls[index]
            output = power[index]
            if len(hull) == 1:
                left = right = hull[0]
                ratio = 0.0
            else:
                offset = np.clip(np.searchsorted(xp[hull], output) - 1, 0, len(hull)-2)
                left, right = hull[offset:offset+2]
                ratio = float(np.clip((output-xp[left])/(xp[right]-xp[left]), 0.0, 1.0))
            values[index] = (1-ratio)*yp[left] + ratio*yp[right]
            if weights:
                mix = np.zeros_like(xp)
                mix[left] += 1-ratio
                mix[right] += ratio
                mixes[index] = mix.tolist()
        return (values, mixes) if weights else float(values.sum())


class _State:
    def __init__(self, grid, kind, key):
        self.case = int(kind is not None)
        self.gen_on = grid.on_g.copy()
        self.branch_on = np.ones(grid.count, dtype=bool)
        areas = np.array([], dtype=int)
        if kind == 'generator':
            index = grid.gen.index(key)
            self.gen_on[index] = False
            areas = grid.area[grid.gen_bus[index:index+1]]
        elif kind is not None:
            index = grid.equipment.index((kind, key))
            self.branch_on[index] = False
            areas = grid.area[grid.end[index]]
        self.respond = self.gen_on & np.isin(grid.area[grid.gen_bus], areas)
        self.gens = np.flatnonzero(self.gen_on)
        self.branches = np.flatnonzero(self.branch_on)
        self.inc = np.eye(grid.n)[grid.gen_bus].T * self.gen_on
        self.rating = grid.ratings[self.case, :, None] * self.branch_on[:, None]
        self.qlo = self.inc @ grid.q_lo
        self.qhi = self.inc @ grid.q_hi
        self.voltage_free = np.flatnonzero(self.inc.sum(axis=1) == 0)
        self._grid = grid

    def active_response(self, base_power, scale):
        grid = self._grid
        target = base_power + self.respond * grid.alpha * scale
        power = np.where(self.gen_on, np.clip(target, grid.p_lo, grid.p_hi), 0.0)
        gradient = (target > grid.p_lo) & (target < grid.p_hi) & self.respond
        return power, gradient

    def ac(self, voltage, angle, jacobian=False):
        grid = self._grid
        own, other = grid.end, grid.other
        volt_own, volt_other = voltage[own], voltage[other]
        angle_diff = angle[own] - angle[other] - grid.phase
        cosine, sine = np.cos(angle_diff), np.sin(angle_diff)
        conductance = grid.cross_g * cosine + grid.cross_b * sine
        susceptance = grid.cross_b * cosine - grid.cross_g * sine
        enabled = self.branch_on[:, None]
        active = (grid.self_g * volt_own**2 - volt_own * volt_other * conductance) * enabled
        reactive = (-grid.self_b * volt_own**2 + volt_own * volt_other * susceptance) * enabled
        shape = (grid.count, 2, grid.n)
        indices = np.arange(grid.count)[:, None], np.arange(2)[None, :]
        total_p = grid.load_p + grid.fixed_g * voltage**2
        total_q = grid.load_q - grid.fixed_b * voltage**2
        np.add.at(total_p, own.ravel(), active.ravel())
        np.add.at(total_q, own.ravel(), reactive.ravel())
        if not jacobian:
            return active, reactive, total_p, total_q
        ap, aq, vp, vq = (np.zeros(shape) for _ in range(4))
        ap[*indices, own] = -volt_own * volt_other * susceptance * enabled
        ap[*indices, other] = -ap[*indices, own]
        aq[*indices, own] = -volt_own * volt_other * conductance * enabled
        aq[*indices, other] = -aq[*indices, own]
        vp[*indices, own] = (2*grid.self_g*volt_own - volt_other*conductance) * enabled
        vp[*indices, other] = -volt_own * conductance * enabled
        vq[*indices, own] = (-2*grid.self_b*volt_own + volt_other*susceptance) * enabled
        vq[*indices, other] = volt_own * susceptance * enabled
        jp_a = np.zeros((grid.n, grid.n))
        jq_a = np.zeros_like(jp_a)
        jp_v = np.diag(2*grid.fixed_g*voltage)
        jq_v = np.diag(-2*grid.fixed_b*voltage)
        for total, ends in ((jp_a, ap), (jq_a, aq), (jp_v, vp), (jq_v, vq)):
            np.add.at(total, own.ravel(), ends.reshape(-1, grid.n))
        return active, reactive, total_p, total_q, ap, aq, vp, vq, jp_a, jq_a, jp_v, jq_v

    def realized(self, voltage, angle, power, scale, base_voltage=None):
        grid = self._grid
        active, reactive, total_p, total_q = self.ac(voltage, angle)
        v2 = voltage**2
        qlo = np.where(self.gen_on, grid.q_lo, 0.0)
        qhi = np.where(self.gen_on, grid.q_hi, 0.0)
        if base_voltage is not None:
            eps = base_voltage[grid.gen_bus] - voltage[grid.gen_bus]
            qlo = np.where(eps > 0, qhi, qlo)
            qhi = np.where(eps < 0, qlo, qhi)
        target_q = np.clip(total_q, self.inc @ qlo + grid.shunt_lo*v2,
                           self.inc @ qhi + grid.shunt_hi*v2)
        shunt = np.clip((target_q-self.inc @ qlo)/v2, grid.shunt_lo, grid.shunt_hi)
        reactive_g = qlo.copy()
        rest_q = target_q - shunt*v2 - self.inc @ reactive_g
        for index in self.gens:
            bus = grid.gen_bus[index]
            change = np.clip(rest_q[bus], 0.0, qhi[index]-qlo[index])
            reactive_g[index] += change
            rest_q[bus] -= change
        res_p = self.inc @ power - total_p
        res_q = self.inc @ reactive_g + shunt*v2 - total_q
        rating = self.rating * np.where(grid.line[:, None], voltage[grid.end], 1.0)
        res_s = np.maximum(0.0, np.max(np.hypot(active, reactive) - rating, axis=1))
        seg_p = _segments(np.column_stack((np.maximum(res_p, 0), np.maximum(-res_p, 0))), grid.width[0])
        seg_q = _segments(np.column_stack((np.maximum(res_q, 0), np.maximum(-res_q, 0))), grid.width[1])
        seg_s = _segments(res_s, grid.width[2])
        penalty = float(np.sum(seg_p @ grid.price[0]) + np.sum(seg_q @ grid.price[1])
                        + np.sum(seg_s[self.branch_on] @ grid.price[2]))
        return dict(v=voltage, theta=angle, p=power, q=reactive_g, shunt=shunt,
                    end_p=active, end_q=reactive, seg_p=seg_p, seg_q=seg_q, seg_s=seg_s,
                    delta=float(scale), penalty=penalty)


def _segments(amount, widths):
    return np.minimum(widths, np.maximum(0.0, amount[..., None] - np.r_[0, np.cumsum(widths[:-1])]))


def _base_power(grid, total_p):
    power = np.where(grid.on_g, grid.base_lo, 0.0)
    demand = total_p - grid.scenarios[0].inc @ power
    for index in np.flatnonzero(grid.on_g):
        bus = grid.gen_bus[index]
        change = np.clip(demand[bus], 0.0, grid.base_hi[index]-power[index])
        power[index] += change
        demand[bus] -= change
    return power


def _settle_response(grid, state, base_power, voltage, angle, scale):
    """Piecewise Newton on the active balance residual, with feasible slack fallback."""
    angle = angle.copy()
    indices = grid.angle_indices
    scale = float(scale)
    power, _ = state.active_response(base_power, scale)
    if not np.any(state.respond & (grid.alpha > 0)):
        return angle, scale, power
    for _ in range(16):
        power, responsive = state.active_response(base_power, scale)
        flow = state.ac(voltage, angle, True)
        residual = state.inc @ power - flow[2]
        norm = np.linalg.norm(residual)
        if norm < 1e-12:
            break
        matrix = np.column_stack((-flow[8][:, indices], state.inc @ (responsive*grid.alpha)))
        try:
            direction = np.linalg.solve(matrix, -residual)
        except np.linalg.LinAlgError:
            direction = np.linalg.lstsq(matrix, -residual, rcond=1e-12)[0]
        max_move = np.max(np.abs(direction), initial=0.0)
        if not np.isfinite(max_move) or max_move < 1e-14:
            break
        fraction = min(1.0, 0.35/max_move)
        for _ in range(12):
            new_angle = angle.copy()
            new_angle[indices] += fraction * direction[:-1]
            new_scale = scale + fraction*direction[-1]
            new_power, _ = state.active_response(base_power, new_scale)
            new_residual = state.inc @ new_power - state.ac(voltage, new_angle)[2]
            if np.linalg.norm(new_residual) < norm:
                angle, scale, power = new_angle, new_scale, new_power
                break
            fraction *= 0.5
        else:
            break
    return angle, scale, power


def _scenario_recourse(grid, state, base, seed=None, newton=True):
    voltage = np.clip(base['v'], grid.volt_lo[1], grid.volt_hi[1])
    angle = base['theta'] if seed is None else seed['theta']
    scale = 0.0 if seed is None else seed['delta']
    if newton:
        angle, scale, power = _settle_response(grid, state, base['p'], voltage, angle, scale)
    else:
        power, _ = state.active_response(base['p'], scale)
    return state.realized(voltage, angle, power, scale, base['v'])


def _whole_value(grid, results):
    return (grid.generation_cost(results[0]['p']) + grid.delta * results[0]['penalty']
            + (1-grid.delta) * math.fsum(result['penalty'] for result in results[1:]) / (len(results)-1))


def _linear_rows(grid, results):
    """First derivatives after eliminating each scenario's active-balance equations."""
    num = grid.n
    ind = grid.angle_indices
    na = len(ind)
    size = na + num + len(grid.gen)
    identity_v = np.zeros((num, size))
    identity_v[:, na:na+num] = np.eye(num)
    identity_p = np.zeros((len(grid.gen), size))
    identity_p[:, na+num:] = np.eye(len(grid.gen))
    identity_a = np.zeros((num, size))
    identity_a[ind, :na] = np.eye(na)
    base = results[0]
    for index, (state, current) in enumerate(zip(grid.scenarios, results)):
        voltage = current['v']
        active, reactive, tp, tq, ap, aq, vp, vq, tpa, tqa, tpv, tqv = state.ac(voltage, current['theta'], True)
        v_der = identity_v.copy()
        if index:
            _, responsive = state.active_response(base['p'], current['delta'])
            saturated_or_off = state.respond & ~responsive | ~state.gen_on
            p_der = identity_p * (~saturated_or_off)[:, None]
            matrix = np.column_stack((tpa[:, ind], -state.inc @ (responsive*grid.alpha)))
            right = state.inc @ p_der - tpv @ v_der
            try:
                sensitivity = np.linalg.solve(matrix, right)
            except np.linalg.LinAlgError:
                sensitivity = np.linalg.lstsq(matrix, right, rcond=1e-10)[0]
            a_der = np.zeros_like(identity_a)
            a_der[ind] = sensitivity[:-1]
            p_der += (responsive*grid.alpha)[:, None] * sensitivity[-1]
        else:
            a_der, p_der = identity_a, identity_p
        r_p = state.inc @ current['p'] - tp
        jr_p = state.inc @ p_der - tpa @ a_der - tpv @ v_der
        r_q = tq - (state.qhi + grid.shunt_hi * voltage**2)
        l_q = state.qlo + grid.shunt_lo * voltage**2 - tq
        jq = tqa @ a_der + tqv @ v_der
        jr_q = jq - (2*voltage*grid.shunt_hi)[:, None] * v_der
        jl_q = (2*voltage*grid.shunt_lo)[:, None] * v_der - jq
        target_s = state.rating * np.where(grid.line[:, None], voltage[grid.end], 1.0)
        js_target = (state.rating * grid.line[:, None])[..., None] * v_der[grid.end]
        natural_s = np.hypot(active, reactive)
        r_s = natural_s - target_s
        jp = ap @ a_der + vp @ v_der
        jq = aq @ a_der + vq @ v_der
        inv = 1/np.maximum(natural_s, 1e-12)
        jr_s = ((active*inv)[..., None] * jp + (reactive*inv)[..., None] * jq) - js_target
        cuts = [(j, (active[j], reactive[j], target_s[j], jp[j], jq[j], js_target[j]))
                for j in state.branches] if index == 0 else []
        yield index, cuts, [(0, i, [(r_p[i], jr_p[i])]) for i in range(num)] + [
            (0, num+i, [(-r_p[i], -jr_p[i])]) for i in range(num)] + [
            (1, i, [(r_q[i], jr_q[i])]) for i in range(num)] + [
            (1, num+i, [(l_q[i], jl_q[i])]) for i in range(num)] + [
            (2, j, [(r_s[j, end], jr_s[j, end]) for end in range(2)])
            for j in state.branches]


def _epigraph_search(groups, low, high, movement, remaining):
    """Primal-dual predictor/corrector for grouped affine epigraphs and box bounds."""
    free = high - low > 1e-14
    if not np.any(free) or not groups:
        return np.zeros_like(low), 0.0
    unit = movement[free]
    low, high = low[free] / unit, high[free] / unit
    dim, count = len(unit), len(groups)
    affine = [row for group in groups for row in group]
    owners = np.repeat(np.arange(count), [len(group) for group in groups])
    slopes = np.array([grad[free] * unit for _, grad in affine])
    offset = np.array([value for value, _ in affine])
    lhs = np.vstack((slopes, np.eye(dim), -np.eye(dim)))
    rows = len(owners)
    constants = np.r_[offset, -high, low]
    sizes = np.bincount(owners)

    def grouped(values):
        return np.bincount(owners, weights=values[:rows], minlength=count)

    def envelope(point):
        top = np.full(count, -np.inf)
        np.maximum.at(top, owners, offset + slopes @ point)
        return top

    def step_limit(current, step):
        negative = step < 0
        return min(1.0, float(np.min(-current[negative]/step[negative], initial=1.0)))

    point = (low + high) * 0.5
    epigraph = envelope(point) + 0.1
    slack = np.maximum(1e-4, np.r_[epigraph[owners], np.zeros(2*dim)] - constants - lhs @ point)
    dual = np.r_[1.0/sizes[owners], np.full(2*dim, 0.1)]
    best = np.clip(np.zeros(dim), low, high)
    best_cost = float(envelope(best).sum())
    for iteration in range(45):
        if iteration > 0 and remaining() < 0.4:
            break
        primal_residual = constants + lhs @ point + slack
        primal_residual[:rows] -= epigraph[owners]
        dual_x = lhs.T @ dual
        dual_y = 1.0 - grouped(dual)
        product = slack * dual
        gap = product.mean()
        if not np.isfinite(gap) or min(slack.min(), dual.min()) <= 0:
            break
        if (gap * len(slack) < 2e-9 and np.max(np.abs(primal_residual)) < 1e-8
                and max(np.max(np.abs(dual_x)), np.max(np.abs(dual_y))) < 1e-7):
            break
        diagonal = dual / slack
        mass = grouped(diagonal)
        centers = np.add.reduceat(diagonal[:rows, None]*slopes, np.r_[0, np.cumsum(sizes)[:-1]])
        centers /= mass[:, None]
        centered = lhs.copy()
        centered[:rows] -= centers[owners]
        weighted = centered * np.sqrt(diagonal)[:, None]
        schur = weighted.T @ weighted
        schur.flat[::dim+1] += 1e-12
        try:
            lower_chol = np.linalg.cholesky(schur)
        except np.linalg.LinAlgError:
            break

        def newton(centering):
            provisional = (centering + dual * primal_residual) / slack
            rhs_y = -dual_y + grouped(provisional)
            rhs_x = -dual_x - centered.T @ provisional - centers.T @ dual_y
            step_x = np.linalg.solve(lower_chol.T, np.linalg.solve(lower_chol, rhs_x))
            step_y = rhs_y / mass + centers @ step_x
            lhs_step = lhs @ step_x
            lhs_step[:rows] -= step_y[owners]
            step_slack = -primal_residual - lhs_step
            step_dual = provisional + diagonal * lhs_step
            return step_x, step_y, step_slack, step_dual

        try:
            _, _, affine_slack, affine_dual = newton(-product)
            to_primal = step_limit(slack, affine_slack)
            to_dual = step_limit(dual, affine_dual)
            affine_gap = ((slack + to_primal*affine_slack) @ (dual + to_dual*affine_dual))/len(slack)
            sigma = np.clip(affine_gap / gap, 0.0, 1.0)**3
            step_x, step_y, step_slack, step_dual = newton(-product - affine_slack*affine_dual + sigma*gap)
        except np.linalg.LinAlgError:
            break
        if not np.all(np.isfinite(step_x)) or not np.all(np.isfinite(step_dual)):
            break
        to_primal = 0.995 * step_limit(slack, step_slack)
        to_dual = 0.995 * step_limit(dual, step_dual)
        point += to_primal*step_x
        epigraph += to_primal*step_y
        slack += to_primal*step_slack
        dual += to_dual*step_dual
        bounded = np.clip(point, low, high)
        cost = float(envelope(bounded).sum())
        if cost < best_cost:
            best, best_cost = bounded, cost
    direction = np.zeros_like(movement)
    direction[free] = best * unit
    return direction, best_cost


def _make_master(grid, results, linear, radius, remaining):
    """Build an elastic piecewise-linear model and refine its base branch tangents."""
    base = results[0]
    na = len(grid.angle_indices)
    num = grid.n
    movement = np.r_[np.full(na, radius*0.28), np.full(num, radius),
                     np.full(len(grid.gen), radius*16)]
    physical_low = np.r_[np.full(na, -np.inf), grid.volt_lo[0]-base['v'],
                         np.where(grid.on_g, grid.base_lo, 0)-base['p']]
    physical_high = np.r_[np.full(na, np.inf), grid.volt_hi[0]-base['v'],
                          np.where(grid.on_g, grid.base_hi, 0)-base['p']]
    low, high = np.maximum(-movement, physical_low), np.minimum(movement, physical_high)
    cost_unit = 1000.0
    groups = []
    fixed_cost = 0.0
    for gen, (powers, costs) in grid.curves.items():
        hull = grid.hulls[gen]
        if len(hull) == 1 or high[na+num+gen] == low[na+num+gen]:
            fixed_cost += np.interp(base['p'][gen], powers[hull], costs[hull])/cost_unit
            continue
        pieces = []
        for left, right in zip(hull[:-1], hull[1:]):
            slope = (costs[right]-costs[left])/(cost_unit*(powers[right]-powers[left]))
            grad = np.zeros_like(low)
            grad[na+num+gen] = slope
            value = costs[left]/cost_unit + slope*(base['p'][gen]-powers[left])
            pieces.append((value, grad))
        groups.append(pieces)

    def reachable(value, grad):
        return value + np.maximum(grad*low, grad*high).sum()

    def penalty_pieces(rows, kind, weight):
        prices = grid.price[kind]*weight/cost_unit
        widths = grid.width[kind]
        thresholds = np.r_[0, np.cumsum(widths[:-1])]
        intercepts = np.r_[0, -np.cumsum(thresholds[1:]*np.diff(prices))]
        pieces = []
        for value, grad in rows:
            bound = reachable(value, grad)
            for floor, price, intercept in zip(thresholds, prices, intercepts):
                if bound <= floor:
                    break
                pieces.append((price*value+intercept, price*grad))
        return pieces

    base_cuts = {}
    zero = (0.0, np.zeros_like(low))
    for index, cuts, residuals in linear:
        cuts = dict(cuts)
        weight = grid.delta if index == 0 else (1-grid.delta)/(len(results)-1)
        for kind, identifier, rows in residuals:
            if index != 0 and kind == 0:
                continue
            pieces = penalty_pieces(rows, kind, weight)
            if pieces or (index == 0 and kind == 2):
                group = [zero, *pieces]
                groups.append(group)
                if index == 0 and kind == 2:
                    base_cuts[identifier] = (group, cuts[identifier], weight)
    direction = np.zeros_like(low)
    now = _whole_value(grid, results)
    predicted = 0.0
    for iteration in range(10):
        direction, value = _epigraph_search(groups, low, high, movement, remaining)
        predicted = now - cost_unit*(fixed_cost + value)
        if remaining() < 0.55 or iteration == 9:
            break
        added = False
        for group, (p0, q0, rating, dp, dq, dr), weight in base_cuts.values():
            active = p0 + dp @ direction
            reactive = q0 + dq @ direction
            length = np.hypot(active, reactive)
            excess = length - rating - dr @ direction
            current = max(value + grad @ direction for value, grad in group)
            for end in np.flatnonzero(excess > 1e-9):
                unit_p, unit_q = active[end]/length[end], reactive[end]/length[end]
                value = unit_p*p0[end] + unit_q*q0[end] - rating[end]
                grad = unit_p*dp[end] + unit_q*dq[end] - dr[end]
                pieces = penalty_pieces([(value, grad)], 2, weight)
                if pieces and max(val + jac @ direction for val, jac in pieces) > current + 2e-8:
                    group.extend(pieces)
                    added = True
        if not added:
            break
    return direction, predicted

def _try_direction(grid, plans, direction, fraction):
    base = plans[0]
    na = len(grid.angle_indices)
    num = grid.n
    angle = base['theta'].copy()
    angle[grid.angle_indices] += fraction*direction[:na]
    voltage = np.clip(base['v'] + fraction*direction[na:na+num], grid.volt_lo[0], grid.volt_hi[0])
    power = np.clip(base['p'] + fraction*direction[na+num:], grid.base_lo, grid.base_hi)
    power[~grid.on_g] = 0.0
    original_p = grid.scenarios[0].ac(base['v'], base['theta'], True)
    predicted_demand = (original_p[2] + original_p[8] @ (angle-base['theta'])
                        + original_p[10] @ (voltage-base['v']))
    exact = grid.scenarios[0].ac(voltage, angle)[2]
    correction = exact - predicted_demand
    for g in np.flatnonzero(grid.on_g):
        power[g] = np.clip(power[g] + correction[grid.gen_bus[g]], grid.base_lo[g], grid.base_hi[g])
    first = grid.scenarios[0].realized(voltage, angle, power, 0.0)
    return first


def _serialize(grid, results):
    def make_state(state, result):
        bus = {}
        generation = {}
        branches = {'lines': {}, 'transformers': {}}
        for i, key in enumerate(grid.bus):
            p_segments, q_segments = result['seg_p'][i], result['seg_q'][i]
            bus[key] = dict(v=float(result['v'][i]), theta=float(result['theta'][i]),
                            b_cs=float(result['shunt'][i]),
                            sigma_p_plus=float(p_segments[0].sum()), sigma_p_minus=float(p_segments[1].sum()),
                            sigma_q_plus=float(q_segments[0].sum()), sigma_q_minus=float(q_segments[1].sum()),
                            sigma_p_plus_segments=p_segments[0].tolist(), sigma_p_minus_segments=p_segments[1].tolist(),
                            sigma_q_plus_segments=q_segments[0].tolist(), sigma_q_minus_segments=q_segments[1].tolist())
        for j, key in enumerate(grid.gen):
            generation[key] = dict(p=float(result['p'][j]), q=float(result['q'][j]))
        for j, (kind, key) in enumerate(grid.equipment):
            p, q, seg = result['end_p'][j], result['end_q'][j], result['seg_s'][j]
            branch = dict(sigma_s=float(seg.sum()), sigma_s_segments=seg.tolist())
            if state.branch_on[j]:
                branch.update(p_o=float(p[0]), q_o=float(q[0]), p_d=float(p[1]), q_d=float(q[1]))
            branches[kind + 's'][key] = branch
        bundle = dict(buses=bus, generators=generation, **branches, penalty_cost=result['penalty'])
        if state.case:
            bundle['delta'] = result['delta']
        return bundle

    base = make_state(grid.scenarios[0], results[0])
    costs, weights = grid.generation_cost(results[0]['p'], weights=True)
    for g, mix in weights.items():
        base['generators'][grid.gen[g]].update(cost=float(costs[g]), cost_weights=mix)
    contingencies = {label: make_state(state, result)
                     for label, state, result in zip(grid.labels[1:], grid.scenarios[1:], results[1:])}
    return dict(instance_id=grid.instance_id, objective_value=_whole_value(grid, results),
                variables=dict(base=base, contingencies=contingencies))


def solve_algorithm(data, remaining):
    grid = _Grid(data)
    voltage = np.clip(np.ones(grid.n), grid.volt_lo[0], grid.volt_hi[0])
    angle = np.zeros(grid.n)
    state = grid.scenarios[0]
    power = _base_power(grid, state.ac(voltage, angle)[2])
    base = state.realized(voltage, angle, power, 0.0)
    plans = [base] + [_scenario_recourse(grid, state, base, newton=remaining() > 0.3)
                      for state in grid.scenarios[1:]]
    incumbent = _whole_value(grid, plans)
    if remaining() < 1.0:
        return _serialize(grid, plans)
    radius = 0.012
    for _ in range(400):
        if remaining() < 0.9 or radius < 2e-7:
            break
        linear = list(_linear_rows(grid, plans))
        direction, predicted = _make_master(grid, plans, linear, radius, remaining)
        if direction is None or predicted < 1e-7:
            break
        fraction = 1.0
        accepted = False
        for _ in range(10):
            if remaining() < 0.35:
                break
            new_base = _try_direction(grid, plans, direction, fraction)
            lower = grid.generation_cost(new_base['p']) + grid.delta*new_base['penalty']
            if lower < incumbent - 1e-8:
                trial = [new_base]
                for state, seed in zip(grid.scenarios[1:], plans[1:]):
                    trial.append(_scenario_recourse(grid, state, new_base, seed))
                    lower += (1-grid.delta)*trial[-1]['penalty']/(len(plans)-1)
                    if lower >= incumbent - 1e-8 or remaining() < 0.18:
                        break
                if len(trial) == len(plans) and lower < incumbent - 1e-8:
                    improvement = incumbent - lower
                    plans, incumbent = trial, _whole_value(grid, trial)
                    accepted = True
                    if fraction == 1.0 and improvement > 0.65*predicted:
                        radius = min(0.027, radius*1.3)
                    elif fraction < 1.0 or improvement < 0.22*predicted:
                        radius *= max(0.25, fraction*0.88) if fraction < 1.0 else 0.66
                    break
            fraction *= 0.5
        if not accepted:
            radius *= 0.28
    return _serialize(grid, plans)


def solution_value(data, answer):
    """Recompute the business objective from output weights and priced segments."""
    grid = _Grid(data)
    var = answer['variables']
    base = var['base']
    cost = math.fsum(float(np.dot(grid.curves[g][1], base['generators'][grid.gen[g]]['cost_weights']))
                     for g in grid.curves)

    def penalty(bundle, state):
        total = []
        for bus in bundle['buses'].values():
            for i, name in enumerate(('p', 'q')):
                for sign in ('plus', 'minus'):
                    total.append(float(np.dot(grid.price[i], bus['sigma_' + name + '_' + sign + '_segments'])))
        for j in state.branches:
            kind, key = grid.equipment[j]
            segments = bundle[kind+'s'][key]['sigma_s_segments']
            total.append(float(np.dot(grid.price[2], segments)))
        return math.fsum(total)

    return (cost + grid.delta*penalty(base, grid.scenarios[0]) + (1-grid.delta)*math.fsum(
        penalty(var['contingencies'][key], state) for key, state in zip(grid.labels[1:], grid.scenarios[1:]))
        / (len(grid.labels)-1))
