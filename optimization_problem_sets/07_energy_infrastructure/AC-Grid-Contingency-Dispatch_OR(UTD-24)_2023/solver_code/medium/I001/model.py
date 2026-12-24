import numpy as np


class _Grid:
    def __init__(self, data):
        self.n = int(data['buses'])
        self.ref = int(data['reference_bus'])
        self.nonref = np.flatnonzero(np.arange(self.n) != self.ref)
        self.outages = [None] + list(data['outaged_circuits'])
        self.states = len(self.outages)
        branches = data['circuits']
        self.orig = np.asarray(branches['origin'], dtype=int)
        self.dest = np.asarray(branches['destination'], dtype=int)
        self.g = np.asarray(branches['conductance'])
        self.bs = np.asarray(branches['susceptance'])
        self.self_q = self.bs + 0.5 * np.asarray(branches['charging'])
        self.live = np.ones((self.states, len(self.orig)), dtype=bool)
        self.live[np.arange(1, self.states), self.outages[1:]] = False
        self.prices = np.asarray(data['overload_price'])
        self.rate = np.tile(np.asarray(data['emergency_rating']), (self.states, 1))
        self.rate[0] = np.asarray(data['normal_rating'])
        self.vlo, self.vhi, self.velo, self.vehi = np.asarray(data['voltage_limits']).T
        self.plo, self.phi, self.qlo, self.qhi = np.asarray(data['generator_limits']).T
        self.blo, self.bhi = np.asarray(data['shunt_limits']).T
        self.pl = np.asarray(data['active_load'])
        self.ql = np.asarray(data['reactive_load'])
        self.droop = np.asarray(data['droop'])
        self.ca, self.cc = np.asarray(data['active_cost']).T
        self.hp, self.hq = np.asarray(data['mismatch_cost']).T
        self.inv_hp_total = np.sum(1.0 / self.hp)
        self.w = 1.0 / (self.hp * self.inv_hp_total)
        self.weights = np.full(self.states, 1.0 / (self.states - 1))
        self.weights[0] = 1.0
        self.inc_o = (np.arange(self.n) == self.orig[:, None]).astype(float)
        self.inc_d = (np.arange(self.n) == self.dest[:, None]).astype(float)
        self.inc = self.inc_o - self.inc_d
        self.inc_red = self.inc[:, self.nonref]

    def flows(self, voltage, theta, live):
        vo, vd = voltage[self.orig], voltage[self.dest]
        arg = theta[:, self.orig] - theta[:, self.dest]
        xx = (vo * vd) * np.cos(arg)
        yy = (vo * vd) * np.sin(arg)
        po = (self.g * (vo**2 - xx) - self.bs * yy) * live
        pd = (self.g * (vd**2 - xx) + self.bs * yy) * live
        qo = (-self.self_q * vo**2 + self.bs * xx - self.g * yy) * live
        qd = (-self.self_q * vd**2 + self.bs * xx + self.g * yy) * live
        return po, pd, qo, qd, xx, yy

    def angle_newton(self, voltage, active, angles, live):
        """Solve angle equations with a scalar weighted active deficit per state."""
        angles = angles.copy()
        deficit = np.zeros(len(angles))
        matrix = np.empty((len(angles), self.n, self.n))
        matrix[:, :, -1] = -self.w
        for iteration in range(15):
            po, pd, _, _, xx, yy = self.flows(voltage, angles, live)
            flow_net = po @ self.inc_o + pd @ self.inc_d
            deficit = np.sum(self.pl + flow_net - active, axis=1)
            error = (self.pl + flow_net - active) - deficit[:, None] * self.w
            deriv_o = (self.g * yy - self.bs * xx) * live
            deriv_d = (self.g * yy + self.bs * xx) * live
            left = self.inc_o.T * deriv_o[:, None, :] + self.inc_d.T * deriv_d[:, None, :]
            matrix[:, :, :-1] = left @ self.inc_red
            if np.max(np.abs(error)) <= 2e-13:
                break
            change = np.linalg.solve(matrix, -error[:, :, None])[:, :, 0]
            peak = np.max(np.abs(change[:, :-1]), axis=1, keepdims=True)
            scale = np.maximum(1.0, peak / 0.15)
            angles[:, self.nonref] += change[:, :-1] / scale
        return angles, deficit, matrix

    def economic_at_voltage(self, voltage, p_seed, theta_seed, max_steps=10):
        """Iterate a scalar quadratic dispatch using adjoint loss factors."""
        dispatch = p_seed.copy()
        theta = theta_seed[None, :]
        selector = np.zeros(self.n)
        selector[-1] = 1.0
        for iteration in range(max_steps):
            theta, deficit, matrix = self.angle_newton(voltage, dispatch[None, :], theta, self.live[:1])
            adjoint = np.linalg.solve(matrix[0].T, selector)
            factors = -adjoint
            total = deficit[0] + factors @ dispatch
            low = min(total - factors @ self.phi, total - factors @ self.plo) - 0.01
            high = max(total - factors @ self.phi, total - factors @ self.plo) + 0.01
            for _ in range(42):
                mid = (low + high) * 0.5
                new = np.clip((2 * mid / self.inv_hp_total * factors - self.ca) / (2 * self.cc),
                              self.plo, self.phi)
                if mid + factors @ new > total:
                    high = mid
                else:
                    low = mid
            if np.max(np.abs(new - dispatch)) < 3e-12:
                break
            dispatch = new
        theta, deficit, _ = self.angle_newton(voltage, dispatch[None, :], theta, self.live[:1])
        return dispatch, theta[0], deficit[0]

    def droop_for_total(self, dispatch, target):
        """Invert the sum of clipped droop responses by bisection."""
        low = np.full(len(target), np.min((self.plo - dispatch) / self.droop))
        high = np.full(len(target), np.max((self.phi - dispatch) / self.droop))
        for _ in range(39):
            middle = (low + high) / 2
            response = np.clip(dispatch + middle[:, None] * self.droop, self.plo, self.phi)
            insufficient = response.sum(axis=1) < target
            low = np.where(insufficient, middle, low)
            high = np.where(insufficient, high, middle)
        return (low + high) / 2

    def response(self, voltage, dispatch, base_angle, prior=None):
        if prior is None:
            angles = np.repeat(base_angle[None, :], self.states - 1, axis=0)
        else:
            angles = prior
        delta = np.zeros(self.states - 1)
        active = np.tile(dispatch, (self.states - 1, 1))
        theta = angles
        for iteration in range(10):
            theta, deficit, _ = self.angle_newton(voltage, active, theta, self.live[1:])
            if np.max(np.abs(deficit)) <= 2e-12 or iteration == 9:
                break
            required = active.sum(axis=1) + deficit
            next_delta = self.droop_for_total(dispatch, required)
            if np.max(np.abs(next_delta - delta)) <= 3e-14:
                break
            delta = next_delta
            active = np.clip(dispatch + delta[:, None] * self.droop, self.plo, self.phi)
        return np.vstack((base_angle, theta)), np.vstack((dispatch, active)), np.r_[0.0, delta]

    def replay(self, voltage, theta, active, delta):
        """Recover all physical flows, controls, and the smallest slacks for this policy."""
        po, pd, qo, qd, _, _ = self.flows(voltage, theta, self.live)
        square = voltage**2
        q_needed = self.ql + qo @ self.inc_o + qd @ self.inc_d
        injection = np.clip(q_needed, self.qlo + self.blo * square, self.qhi + self.bhi * square)
        reactive = np.clip(injection - 0.5 * (self.blo + self.bhi) * square, self.qlo, self.qhi)
        shunt = np.clip((injection - reactive) / square, self.blo, self.bhi)
        mismatch_p = active - self.pl - (po @ self.inc_o + pd @ self.inc_d)
        mismatch_q = reactive - self.ql + shunt * square - (qo @ self.inc_o + qd @ self.inc_d)
        overload_o = np.maximum(np.hypot(po, qo) - self.rate * voltage[self.orig], 0) * self.live
        overload_d = np.maximum(np.hypot(pd, qd) - self.rate * voltage[self.dest], 0) * self.live
        stage_penalty = (mismatch_p**2 @ self.hp + mismatch_q**2 @ self.hq
                         + (overload_o + overload_d) @ self.prices)
        objective = self.weights @ stage_penalty + (self.ca + self.cc * active[0]) @ active[0]
        rho = active - (active[0] + delta[:, None] * self.droop)
        return dict(objective=float(objective), v=voltage, theta=theta, p=active, q=reactive,
                    b=shunt, delta=delta, p_o=po, p_d=pd, q_o=qo, q_d=qd,
                    sigma_p=mismatch_p, sigma_q=mismatch_q, sigma_o=overload_o, sigma_d=overload_d,
                    rho_plus=np.maximum(rho, 0.0), rho_minus=np.maximum(-rho, 0.0))

    def construct(self, voltage, incumbent):
        dispatch, base_angle, _ = self.economic_at_voltage(voltage, incumbent['p'][0], incumbent['theta'][0])
        theta, active, delta = self.response(voltage, dispatch, base_angle, incumbent['theta'][1:])
        return self.replay(voltage, theta, active, delta)

    def voltage_gradient(self, plan):
        """Adjoint gradient of the dominant smooth term, the normal state's cost."""
        voltage, angles = plan['v'], plan['theta'][:1]
        _, deficit, matrix = self.angle_newton(voltage, plan['p'][:1], angles, self.live[:1])
        selector = np.zeros(self.n)
        selector[-1] = 1.0
        adj = np.linalg.solve(matrix[0].T, selector)
        phase = angles[0, self.orig] - angles[0, self.dest]
        coeff_o = self.g * np.cos(phase) + self.bs * np.sin(phase)
        coeff_d = self.g * np.cos(phase) - self.bs * np.sin(phase)
        vo, vd = voltage[self.orig], voltage[self.dest]
        adj_o, adj_d = adj[self.orig], adj[self.dest]
        d_orig = adj_o * (2 * self.g * vo - coeff_o * vd) - adj_d * coeff_d * vd
        d_dest = adj_d * (2 * self.g * vd - coeff_d * vo) - adj_o * coeff_o * vo
        return -2 * deficit[0] / self.inv_hp_total * (d_orig @ self.inc_o + d_dest @ self.inc_d)

    def answer(self, data, plan):
        """State-major array encoding. All bus, generator and circuit indices are input indices."""
        variables = {key: value.tolist() for key, value in plan.items() if key not in ('objective', 'v')}
        variables['v'] = np.tile(plan['v'], (self.states, 1)).tolist()
        for key in ('nu_plus', 'nu_minus'):
            variables[key] = np.zeros((self.states, self.n)).tolist()
        variables['state_ids'] = list(range(self.states))
        variables['outaged_circuits'] = self.outages
        return {'instance_id': data['metadata']['instance_id'], 'objective_value': plan['objective'],
                'variables': variables}


def solve_algorithm(data, remaining):
    grid = _Grid(data)
    voltage = (grid.vlo + grid.vhi) * 0.5
    initial_p = np.clip(grid.pl, grid.plo, grid.phi)
    best = grid.replay(voltage, np.zeros((grid.states, grid.n)),
                       np.tile(initial_p, (grid.states, 1)), np.zeros(grid.states))
    if remaining() <= 0.03:
        return grid.answer(data, best)
    candidate = grid.construct(voltage, best)
    if candidate['objective'] < best['objective']:
        best = candidate

    span = grid.vhi - grid.vlo
    eye = np.eye(grid.n)
    for sweep, fraction in enumerate((0.35, 0.18, 0.09, 0.045, 0.022, 0.011, 0.0055,
                                      0.0027, 0.0013, 0.00065, 0.00032, 0.00016)):
        if remaining() <= 0.06:
            break
        grad = grid.voltage_gradient(best)
        max_grad = np.max(np.abs(grad))
        if max_grad == 0:
            break
        step = fraction * span
        descent = -grad / max_grad
        directions = [descent, np.ones(grid.n), -np.ones(grid.n)]
        for idx in np.argsort(-np.abs(grad)):
            directions.append(-np.sign(grad[idx]) * eye[idx])
        for direction in directions:
            if remaining() <= 0.06:
                return grid.answer(data, best)
            voltage = np.clip(best['v'] + step * direction, grid.vlo, grid.vhi)
            if np.max(np.abs(voltage - best['v'])) <= 1e-12:
                continue
            candidate = grid.construct(voltage, best)
            if candidate['objective'] < best['objective'] - 2e-15:
                best = candidate
    return grid.answer(data, best)
