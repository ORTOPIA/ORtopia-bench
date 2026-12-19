import argparse
import itertools
import json
from fractions import Fraction as F
from pathlib import Path


class OutsideFamily(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise OutsideFamily(message)


def verify(ok, message):
    if not ok:
        raise ArithmeticError(message)


def vec(xs, n):
    require(len(xs) == n, 'vector dimension mismatch')
    return [F(x) for x in xs]


def matrix(rows, n, m):
    require(len(rows) == n, 'matrix row count mismatch')
    return [vec(row, m) for row in rows]


def tr(a):
    return [list(row) for row in zip(*a)]


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def mv(a, x):
    return [dot(row, x) for row in a]


def mm(a, b):
    cols = tr(b)
    return [[dot(row, col) for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def eliminate(a, rhs):
    n = len(a)
    work = [list(map(F, row + column)) for row, column in zip(a, rhs)]
    pivots = []
    for j in range(n):
        p = next((i for i in range(j, n) if work[i][j]), None)
        if p is None:
            return None, pivots
        work[j], work[p] = work[p], work[j]
        pivot = work[j][j]
        pivots.append([j, p, pivot])
        work[j] = [x / pivot for x in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                factor = work[i][j]
                work[i] = [x - factor * y for x, y in zip(work[i], work[j])]
    return [row[n:] for row in work], pivots


def matrix_error(a, b):
    return max(abs(x - y) for row, other in zip(a, b) for x, y in zip(row, other))


def norm1(a):
    return max(sum(map(abs, col)) for col in tr(a))


def full_pinv(a, name):
    rows = len(a)
    gram = mm(a, tr(a))
    inv, pivots = eliminate(gram, eye(rows))
    require(inv is not None, name + ' lacks full row rank')
    p = mm(tr(a), inv)
    ap = mm(a, p)
    pa = mm(p, a)
    errors = [matrix_error(mm(ap, a), a), matrix_error(mm(pa, p), p),
              matrix_error(ap, tr(ap)), matrix_error(pa, tr(pa))]
    verify(ap == eye(rows) and not any(errors), name + ' Moore-Penrose check failed')
    return p, {'shape': [rows, len(a[0])], 'rank': rows, 'row_gram': gram,
               'gram_elimination_pivots_zero_based': pivots,
               'gram_condition_1': norm1(gram) * norm1(inv), 'rank_tolerance': 0,
               'penrose_residual_maxima_in_standard_order': errors}


def forms(rows):
    # Canonical positive weight on each unoriented line of linear forms.
    result = {}
    for row in rows:
        first = next((x for x in row if x), None)
        if first is not None:
            direction = tuple(F(x) / first for x in row)
            result[direction] = result.get(direction, 0) + abs(first)
    return result


def expected_norm_rows(d, cols):
    pair = []
    for sign in [-1, 1]:
        row = [0] * cols
        row[0], row[d] = F(1, 2), F(sign, 2)
        pair.append(row)
    units = eye(cols)
    return pair + [units[j] for j in range(cols) if j not in (0, d)]


def lift(x, weights, biases):
    value = x
    for layer, (w, b) in enumerate(zip(weights, biases)):
        value = [v + shift for v, shift in zip(mv(w, value), b)]
        if layer + 1 < len(weights):
            value = [max(0, v) for v in value]
    return x + value


def residual_bounds(actual, predicted):
    return [max(abs(x - y) for x, y in zip(row, other)) for row, other in zip(actual, predicted)]


class Family:
    def __init__(self, case):
        n, N, m, T = (case[key] for key in ('n', 'N', 'n_z', 'T'))
        d = 2 * n
        require(((n == 3 and N in (1, 2, 3)) or (n, N) == (17, 3)) and m == d + 1 and T >= m + 3, 'unsupported dimensions')
        require(case.get('S', N * (d + 1)) == N * (d + 1), 'incorrect declared decision count')
        self.d, self.N, self.m = d, N, m
        enc = case['encoder']
        widths = enc['widths']
        ne = enc['n_e']
        require(ne >= 1 and len(widths) == ne + 1 and widths[0] == d and widths[-1] == 1
                and min(widths) >= 1, 'unsupported encoder dimensions')
        require(len(enc['weights']) == len(enc['biases']) == ne, 'encoder layer count mismatch')
        weights = [matrix(w, widths[j + 1], widths[j]) for j, w in enumerate(enc['weights'])]
        biases = [vec(b, widths[j + 1]) for j, b in enumerate(enc['biases'])]
        self.x0 = vec(case['measurement']['state'], d)
        self.z0 = lift(self.x0, weights, biases)
        self.f0 = max(abs(self.z0[0]), abs(self.z0[-1])) + sum(map(abs, self.z0[1:d]))
        require(F(case['measurement']['disturbance']) == 0, 'the exact family uses zero measured disturbance')
        unc = case['uncertainty']
        self.s = vec(unc['sigma_max'], m)
        h = vec(unc['varrho_max'], d)
        self.e, self.theta = F(unc['epsilon_max']), F(unc['vartheta_max'])
        require(min(self.e, self.theta) > 0 and self.s[:d] == [1] * d and h == [1] * d
                and self.s[-1] >= 2, 'unsupported error or exogenous radii')
        self.gamma = self.s[-1] + d - 1
        self.delta = self.gamma + 1
        limits = case['limits']
        self.M = F(limits['input_magnitude'])
        self.ds, self.dv = F(limits['spacing_deviation']), F(limits['velocity_deviation'])
        require(self.M > 0 and min(self.ds, self.dv) >= 0, 'invalid family limits')
        ref = case['reference']
        self.r = [v for pair in zip(vec(ref['spacings'], n), vec(ref['velocities'], n)) for v in pair]
        require(not any(self.r[1:]), 'the certified singleton optimizer supports only a first-spacing reference')
        self.lower = [v - [self.ds, self.dv][j % 2] for j, v in enumerate(self.r)]
        self.upper = [v + [self.ds, self.dv][j % 2] for j, v in enumerate(self.r)]
        w = case['weights']
        rho_s, rho_v, xi, self.R = [F(w[key]) for key in ('rho_s', 'rho_v', 'xi', 'R')]
        require(min(rho_s, rho_v, self.R) > 0 and 0 < xi <= 1, 'this certificate requires positive weights and admissible xi')
        self.q = [rho * xi ** j for j in range(n) for rho in (rho_s, rho_v)]

        offline = case['offline']
        X = matrix(offline['X'], d, T + 1)
        signals = [matrix(offline[name], 1, T + 1)[0] for name in ('U', 'E', 'F')]
        require(max(map(abs, signals[1])) <= self.e and max(map(abs, signals[2])) <= self.theta,
                'offline disturbance or perturbation exceeds its absolute bound')
        Z = tr([lift(x, weights, biases) for x in tr(X)])
        zm, zp = [row[:-1] for row in Z], [row[1:] for row in Z]
        xm, xp = [row[:-1] for row in X], [row[1:] for row in X]
        sm = [row[:-1] for row in signals]
        D = zm + sm
        self.P, cert_d = full_pinv(D, 'D')
        self.V, cert_z = full_pinv(zp, 'Z_plus')
        L = case['hankel_depth']
        require(1 <= L <= T and T - L + 1 >= 3 * L, 'invalid joint excitation depth')
        hankel = [row[lag:lag + T - L + 1] for lag in range(L) for row in sm]
        _, cert_pe = full_pinv(hankel, 'joint input Hankel')
        K, C = mm(zp, self.P), mm(xp, self.V)
        self.kappa = K[0][m]
        expected = [[0] * (m + 3) for _ in range(m)]
        expected[0][m] = F(2, 3)
        require(K == expected and C == [row + [0] for row in eye(d)], 'model centers outside proved family')
        for p, cols in [(self.P, m + 3), (self.V, m)]:
            require(forms(p) == forms(expected_norm_rows(d, cols)), 'pseudoinverse absolute forms outside proved family')

        witness = [row[:] for row in K]
        witness[0][m + 2] = self.kappa
        witness[1][m + 1] = F(1, 2)
        residual = residual_bounds(zp, mm(witness, D))
        proj_residual = residual_bounds(xp, mm(C, zp))
        omega = vec(unc['omega_max'], d)
        require(all(v <= limit for v, limit in zip(residual, self.s)) and
                all(v <= limit for v, limit in zip(proj_residual, h)) and
                all(v <= limit for v, limit in zip(residual[:d], omega)) and any(residual[:d]),
                'bounded nonzero collection-noise witness unavailable')
        self.offline_report = {'D': cert_d, 'Z_plus': cert_z, 'joint_input_Hankel': cert_pe,
            'Hankel_depth': L, 'Hankel_columns_use_first_T_signal_samples': True,
            'Z': Z, 'transitions': {'X_minus': xm, 'X_plus': xp, 'Z_minus': zm, 'Z_plus': zp,
            'U_minus': [sm[0]], 'E_minus': [sm[1]], 'F_minus': [sm[2]]},
            'model_sets': {'K_center': K, 'C_center': C, 'P': self.P, 'V': self.V,
            's': self.s, 'h': h, 'history_centers': 'zero',
            'lossless_indexing': 'For each zero-based output j and time t in [0,T), index j*T+t. History generator has its sole entry s[j] or h[j] at (j,t). Model generator has row j equal to -s[j]*P[t,:] or -h[j]*V[t,:], respectively. All other entries are zero. Each indexed generator has its own coefficient in [-1,1].',
            'history_generator_shapes_count_rows_cols': [[m*T, m, T], [d*T, d, T]],
            'model_generator_shapes_count_rows_cols': [[m*T, m, m+3], [d*T, d, m]],
            'nonzero_model_generators': [m * sum(any(row) for row in self.P), d * sum(any(row) for row in self.V)]},
            'data_consistency_witness': {'predictor': witness, 'projection': C,
            'lifted_max_abs_residual_by_row': residual, 'physical_projection_max_abs_residual_by_row': proj_residual,
            'physical_process_noise_max_abs_by_row': residual[:d], 'physical_noise_bound': omega,
            'interpretation': 'Existence witness on the measured trace. The physical collection map is the first d rows of this predictor. Its physical residual supplies an admissible nonzero noise history.'}}
        self.sizes = {'vehicles': n, 'physical_dimension': d, 'lifted_dimension': m, 'T': T,
            'horizon': N, 'source_state_decisions': N*d, 'source_control_decisions': N,
            'source_decisions': N*(d+1), 'containment_inequalities': 2*d*N,
            'membership_inequalities': 2*d*N, 'scalar_input_bounds': 2*N,
            'raw_offline_numeric_slots': (d+3)*(T+1), 'lifted_data_slots': m*(T+1),
            'seven_transition_slices_slots': (3+2*d+2*m)*T,
            'encoder_coefficients_including_biases': sum(widths[i+1]*(widths[i]+1) for i in range(ne)),
            'four_model_sets_dense_equivalent_slots': (1+m*T)*m*T+(1+d*T)*d*T+(1+m*T)*m*(m+3)+(1+d*T)*d*m,
            'four_sets_factor_arrays_K_C_P_V_s_h_slots': m*(m+3)+d*m+T*(m+3)+T*m+m+d,
            'stage_set_storage_units': 'numeric entries in centers and diagonal halfwidth vectors, excluding certificates and JSON overhead',
            'each_run_stage_1_through_N_set_slots': N*2*(m+d), 'initial_singleton_center_slots': m+d,
            'primary_propagation_argument_dimension': m+3, 'primary_control_set_generator_count_per_stage': 0,
            'reduced_magnitude_variables': N, 'reduced_linear_inequalities': 5*N, 'squared_hinges': N}

    def evaluate(self, inputs, whole):
        d, m = self.d, self.m
        verify(len(inputs) == self.N, 'input sequence length mismatch')
        center = self.z0[:]
        radius = [F(0)] * m
        previous_max = self.f0
        trace, states = [], []
        objective = F(0)
        distance_bound = F(0)
        feasible = True
        for i, u in enumerate(inputs):
            reaching_input = self.M if whole else u
            corner = [v + r for v, r in zip(center, radius)]
            argument = corner + [reaching_input, self.e, self.theta]
            point_radius_factor = sum(map(abs, mv(self.P, argument)))
            verify(point_radius_factor == previous_max + abs(reaching_input) + self.e + self.theta,
                   'predictor extremal argument mismatch')
            a = 1 + point_radius_factor
            center = [F(0)] * m
            radius = [s * a for s in self.s]
            if whole:
                verify(a >= self.kappa * self.M, 'extreme-input lifted boxes do not overlap')
                radius[0] += self.kappa * self.M
            else:
                center[0] = self.kappa * u
            verify(abs(center[0]) + radius[0] <= radius[-1], 'latent endpoint does not dominate')
            # The checked absolute row forms give max(|x0|, |z|) + sum_j |xj|.
            # Latent domination removes the first sign; the other signs separate.
            endpoints = [(abs(c-r), abs(c+r)) for c, r in zip(center[1:d],radius[1:d])]
            corner_norms = [radius[-1] + sum(min(pair) for pair in endpoints),
                            radius[-1] + sum(max(pair) for pair in endpoints)]
            previous_max = self.gamma * a
            verify(min(corner_norms) == max(corner_norms) == previous_max and previous_max >= max(radius[:d]),
                   'physical corner coverage failed')
            pc = center[:d]
            pr = [v + previous_max + 1 for v in radius[:d]]
            lo, hi = [x-y for x, y in zip(pc, pr)], [x+y for x, y in zip(pc, pr)]
            state = [min(b, max(a0, r)) for a0, b, r in zip(lo, hi, self.r)]
            states.append(state)
            lower_margin = [x-y for x, y in zip(lo, self.lower)]
            upper_margin = [x-y for x, y in zip(self.upper, hi)]
            member_lo = [x-y for x, y in zip(state, lo)]
            member_hi = [x-y for x, y in zip(hi, state)]
            input_margin = [u+self.M, self.M-u]
            feasible = feasible and min(lower_margin + upper_margin + member_lo + member_hi + input_margin) >= 0
            state_cost = sum(q*(x-r)**2 for q, x, r in zip(self.q, state, self.r))
            cost = state_cost + self.R*u*u
            objective += cost
            distances = [max(l-r, r-h, 0) for l, h, r in zip(lo, hi, self.r)]
            distance_bound += sum(q*e*e for q, e in zip(self.q, distances))
            trace.append({'state_stage': i+1, 'control_stage': i, 'u_decision': u,
                'propagation_input_interval': [-self.M, self.M] if whole else [u, u],
                'propagation_input_zonotope': {'center': [0], 'generators': [[self.M]]} if whole else {'center': [u], 'generators': [[]]},
                'epsilon_interval': [-self.e, self.e], 'vartheta_interval': [-self.theta, self.theta],
                'previous_lifted_generator_count': m if i else 0,
                'cartesian_argument_generator_count': (m if i else 0) + (3 if whole else 2),
                'maximizing_predictor_argument': argument, 'norm_P_at_argument': point_radius_factor,
                'lifted_center': center, 'lifted_diagonal_generators': radius, 'lifted_generator_count': m,
                'projection_physical_corners_checked': 2**d,
                'projection_corner_norm_range': [min(corner_norms), max(corner_norms)],
                'physical_center': pc, 'physical_diagonal_generators': pr, 'physical_generator_count': d,
                'H_lower': lo, 'H_upper': hi, 'containment_lower_slack': lower_margin,
                'containment_upper_slack': upper_margin, 'membership_lower_slack': member_lo,
                'membership_upper_slack': member_hi, 'input_lower_upper_slack': input_margin,
                'distance_to_interval_by_coordinate': distances, 'tracking_cost': state_cost, 'stage_cost': cost})
        return {'u': inputs, 'x': states, 'objective': objective, 'feasible': feasible,
                'first_input': inputs[0], 'stage_trace': trace, 'sum_weighted_squared_interval_distances': distance_bound}

    def magnitude_problem(self):
        N = self.N
        rows, hinges = [], []
        unit = eye(N)
        for i, axis in enumerate(unit):
            rows.append((f't[{i}] upper', axis, self.M))
            rows.append((f't[{i}] lower', [-x for x in axis], F(0)))
        a_slope = [F(0)] * N
        f_intercept = self.f0
        target = abs(self.r[0])
        for i in range(N):
            a0 = 1 + self.e + self.theta + f_intercept
            a_slope = [self.gamma * x for x in a_slope]
            a_slope[i] += 1
            f_intercept = self.gamma * a0
            b0 = self.delta * a0 + 1
            b_slope = [self.delta * x for x in a_slope]
            plus, minus = b_slope[:], b_slope[:]
            plus[i] += self.kappa
            minus[i] -= self.kappa
            hinges.append((target-b0, plus))
            rows.append((f'stage {i+1} first spacing face toward reference', plus, self.ds-b0+target))
            rows.append((f'stage {i+1} first spacing opposite face', minus, self.ds-b0-target))
            rows.append((f'stage {i+1} other coordinates', b_slope, min(self.ds, self.dv)-b0))
        return rows, hinges

    def solve_singleton(self):
        N, q, R = self.N, self.q[0], self.R
        rows, hinges = self.magnitude_problem()
        for name, a, b in rows:
            if b < 0 and min(a) >= 0:
                return {'status': 'infeasible', 'certificate': {'row': name, 'coefficients': a,
                        'negative_rhs': b, 'reason': 'Every magnitude is nonnegative.'},
                        'zero_input_diagnostic': self.evaluate([F(0)] * N, False)}
        # Rows strictly slack everywhere on the input cube cannot carry a multiplier.
        eligible = [j for j, (_, a, b) in enumerate(rows) if self.M * sum(max(v, 0) for v in a) >= b]
        search = []
        for mask in itertools.product((0, 1), repeat=N):
            H = [[2*R*int(i == j) for j in range(N)] for i in range(N)]
            g = [F(0)] * N
            for active, (c, v) in zip(mask, hinges):
                if active:
                    for i in range(N):
                        g[i] -= 2*q*c*v[i]
                        for j in range(N):
                            H[i][j] += 2*q*v[i]*v[j]
            log = {'positive_hinge_piece': list(mask), 'systems_by_number_of_active_rows': [0]*(N+1),
                   'singular_systems': 0}
            search.append(log)
            for count in range(N + 1):
                for subset in itertools.combinations(eligible, count):
                    log['systems_by_number_of_active_rows'][count] += 1
                    normals = [rows[j][1] for j in subset]
                    kkt = [row[:] + [a[i] for a in normals] for i, row in enumerate(H)]
                    kkt.extend([a[:] + [0]*count for a in normals])
                    rhs = [-v for v in g] + [rows[j][2] for j in subset]
                    sol, _ = eliminate(kkt, [[v] for v in rhs])
                    if sol is None:
                        log['singular_systems'] += 1
                        continue
                    t = [row[0] for row in sol[:N]]
                    mu = [row[0] for row in sol[N:]]
                    if any(v < 0 for v in mu) or any(dot(a, t) > b for _, a, b in rows):
                        continue
                    hval = [c-dot(v, t) for c, v in hinges]
                    if any((on and h < 0) or (not on and h > 0) for on, h in zip(mask, hval)):
                        continue
                    alpha = [2*q*max(0, h) for h in hval]
                    linear = [sum(lam*a[i] for lam, a in zip(mu, normals)) -
                              sum(lam*v[i] for lam, (_, v) in zip(alpha, hinges)) for i in range(N)]
                    lower = sum(lam*c-lam*lam/(4*q) for lam, (c, _) in zip(alpha, hinges))
                    lower -= sum(lam*rows[j][2] for lam, j in zip(mu, subset))
                    lower -= dot(linear, linear)/(4*R)
                    sign = -1 if self.r[0] < 0 else 1
                    result = self.evaluate([sign*v for v in t], False)
                    verify(result['feasible'] and result['objective'] == lower, 'singleton primal-dual gap')
                    multipliers = dict(zip(subset, mu))
                    result.update({'status': 'optimal', 'control_set_in_50b': 'decision singleton',
                        'certificate': {'magnitude_solution': t, 'common_orientation': sign,
                        'linear_rows_A_t_le_b': [{'name': name, 'A': a, 'b': b, 'mu': multipliers.get(j, 0)}
                                                for j, (name, a, b) in enumerate(rows)],
                        'hinges_max_zero_c_minus_v_t': [{'c': c, 'v': v, 'alpha': lam} for (c, v), lam in zip(hinges, alpha)],
                        'q_first': q, 'R': R, 'dual_linear_coefficient': linear, 'global_lower_bound': lower,
                        'primal_minus_lower_bound': result['objective']-lower,
                        'derivation': 'Orientation toward the first reference minimizes its center offset at fixed magnitudes. Future widths depend only on magnitudes. For each alpha>=0 use q*max(0,h)^2 >= alpha*h-alpha^2/(4q). Add mu*(A*t-b) on feasible t and minimize the resulting quadratic over unrestricted t.'},
                        'active_set_search_trace': search})
                    return result
        raise ArithmeticError('no certifying active set found')


def historical_whole_input(model):
    result = model.evaluate([F(0)] * model.N, True)
    result['variant'] = 'Historical secondary calculation with the entire fixed admissible interval in the propagation product.'
    if result['feasible']:
        lower = result['sum_weighted_squared_interval_distances']
        verify(result['objective'] == lower, 'fixed-input-set distance bound mismatch')
        result['status'] = 'optimal'
        result['certificate'] = {'global_lower_bound': lower, 'primal_minus_lower_bound': result['objective']-lower,
            'reason': 'For this variant the intervals are decision independent. Coordinate distances bound each weighted square and zero bounds every input cost. The reported choices attain each bound.'}
    else:
        result['status'] = 'infeasible'
        result['certificate'] = {'reason': 'A negative containment slack in this variant is decision independent.',
            'violations': [[row['state_stage'], side, j, value] for row in result['stage_trace']
                           for side in ('containment_lower_slack', 'containment_upper_slack')
                           for j, value in enumerate(row[side]) if value < 0]}
        result['diagnostic_candidate'] = {key: result.pop(key) for key in ('u', 'x', 'first_input', 'objective')}
    return result


def solve(case):
    model = Family(case)
    result = model.solve_singleton()
    result['control_set_in_50b'] = 'decision singleton'
    if result['status'] == 'optimal':
        for u, stage in zip(result['u'], result['stage_trace']):
            verify(stage['propagation_input_zonotope'] == {'center': [u], 'generators': [[]]},
                   'primary propagation input differs from the decision singleton')
        sign = -1 if model.r[0] < 0 else 1
        saturated = model.evaluate([sign * model.M] * model.N, False)
        result['singleton_saturated_bound_check'] = {
            'u': saturated['u'], 'x': saturated['x'], 'feasible': saturated['feasible'],
            'stage_margins': [{key: stage[key] for key in ('state_stage', 'containment_lower_slack',
                'containment_upper_slack', 'membership_lower_slack', 'membership_upper_slack',
                'input_lower_upper_slack')} for stage in saturated['stage_trace']]}
    result.update({'instance_id': case['instance_id'], 'online_time_k': case['k'], 'dimensions': model.sizes,
        'initial_physical_set': {'center': model.x0, 'generators': [[] for _ in model.x0]},
        'derived_initial_lifted_set': {'center': model.z0, 'generators': [[] for _ in model.z0]},
        'reference_each_stage': model.r, 'Q_diagonal': model.q, 'input_weight': model.R,
        'admissible_state_lower': model.lower, 'admissible_state_upper': model.upper,
        'offline_construction': model.offline_report, 'historical_whole_U_variant': historical_whole_input(model),
        'scale_status': 'Task-requested historical decision counts. No approved historical computational tiers supplied.',
        'rational_encoding': 'Exact integers or reduced numerator/denominator strings. All comparisons use zero tolerance.'})
    return result


def encode(x):
    if isinstance(x, F):
        return x.numerator if x.denominator == 1 else str(x)
    raise TypeError('unexpected output type')


def reject_constant(value):
    raise ValueError('nonfinite input ' + value)


def platoon_parameters(case):
    from fractions import Fraction as Rat
    n=case['n'];d=2*n;N=case['N'];L=case['hankel_depth'];T=case['T'];m=d+1
    if not (n>=2 and N==2 and L==3 and T>=4*d+1+4*L and case['S']==N*(d+1) and case['n_z']==m):raise ValueError('inconsistent dimensions')
    expected={'encoding':'signed_vehicle_component_pulses','state_times_per_coordinate':[1,3],'coordinate_stride':4,'state_amplitudes':[1,-1],'control_initial_times':[0,2],'control_initial_values':[1,-1],'distinct_channel_end_pulses':[4*d+j*L for j in (1,2,3)]}
    if case['offline']!=expected or case['encoder']['family']!='absolute_first_spacing' or abs(case['encoder']['orientation'])!=1 or case['encoder']['relu_bias']<=0:raise ValueError('offline signal or lifted encoder outside the registered model')
    meas=case['measurement'];ref=case['reference'];unc=case['uncertainty'];lim=case['limits'];w=case['weights']
    if any(meas[k] for k in ('other_deviations','disturbance')) or ref['other_components'] or w['xi']!=1:raise ValueError('unsupported initial state, reference or decay')
    if any(unc[k]!=1 for k in ('physical_predictor_radius','physical_projection_radius','physical_process_radius')):raise ValueError('uncertainty coefficients')
    g=unc['latent_radius']+d-1;delta=g+1;c=1+unc['epsilon_max']+unc['vartheta_max'];a=c+sum(map(abs,meas['first_state_pair']));M=lim['input_magnitude'];q=w['rho_s'];rv=w['rho_v'];R=w['R'];target=abs(ref['first_spacing']);sign=1 if ref['first_spacing']>0 else -1;k=Rat(2,3)
    if min(q,rv,R,M,c,unc['epsilon_max'],unc['vartheta_max'])<=0 or unc['latent_radius']<2:raise ValueError('nonpositive model parameter')
    w0=delta*a+1;loss=target-w0;L0=delta+k;t=q*loss*L0/(R+q*L0**2)
    if not (0<t<M and loss>L0*t and delta*(c+g*a)+1>target and lim['velocity_deviation']>=delta*(c+g*(a+M)+M)+1 and lim['spacing_deviation']>=target+lim['velocity_deviation']+k*M):raise ValueError('declared fleet limits or active tracking regime differ')
    return dict(d=d,g=g,delta=delta,c=c,a=a,M=M,q=q,rv=rv,R=R,target=target,sign=sign,k=k,loss=loss,L0=L0,t=t,ds=lim['spacing_deviation'],dv=lim['velocity_deviation'],T=T)



def solve_platoon(case,limit):
    import time
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_array
    ts=time.monotonic();p=platoon_parameters(case);d=p['d'];delta=p['delta'];sign=p['sign'];k=float(p['k']);M=p['M']
    # State columns store (x-reference)/delta, one per physical spacing and
    # velocity. The four original containment/membership rows remain for each.
    # Width columns represent each exact reachable box halfwidth divided by delta.
    nv=2*d+4;nr=8*d+2;idx=np.arange(d,dtype=np.int32);rr=[];cc=[];vv=[]
    def emit(r,c,v):
        r,c=np.broadcast_arrays(r,c);rr.append(r.ravel());cc.append(c.ravel());vv.append(np.broadcast_to(v,r.shape).ravel())
    rhs=np.zeros(nr);sense=np.full(nr,b'<',dtype='S1');bounds=np.where(idx%2,p['dv'],p['ds']).astype(float)/delta;ref=np.zeros(d);ref[0]=sign*p['target']/delta
    for i in range(2):
        off=i*4*d;u=2*d+i;b=2*d+2+i;states=i*d+idx
        for j in range(4):
            rows=off+j*d+idx
            # containment: center +- width inside reference +- physical bound;
            # membership: state inside center +- width.
            if j<2:
                sg=1 if j==0 else -1
                emit(rows,b,1.);emit(rows[0],u,sg*sign*k/delta);rhs[rows]=bounds+sg*ref
            else:
                sg=1 if j==2 else -1
                emit(rows,states,sg);emit(rows,b,-1.);emit(rows[0],u,-sg*sign*k/delta);rhs[rows]=-sg*ref
        r=8*d+i;sense[r]=b'=';emit(r,b,1.);emit(r,u,-1.)
        if i==0:rhs[r]=p['a']+1/delta
        else:emit(r,b-1,-p['g']);rhs[r]=p['c']+(1-p['g'])/delta
    A=coo_array((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc();del rr,cc,vv
    qi=np.arange(2*d+2,dtype=np.int32);qd=np.r_[np.tile(np.where(idx%2,p['rv'],p['q']),2),np.repeat(p['R']/delta**2,2)];lo=np.full(nv,-gp.GRB.INFINITY);hi=-lo;lo[2*d:]=0;hi[2*d:2*d+2]=M
    # The zero-input projected state is feasible and has physical objective
    # q*loss^2. Each positive quadratic term of any improving solution is
    # bounded by this incumbent. These implied bounds let presolve certify
    # distant membership faces without an ill-conditioned barrier system.
    cap=1.+np.sqrt(float(p['q'])*float(p['loss'])**2/qd[:2*d])/delta
    lo[:2*d]=-cap;hi[:2*d]=cap
    lo[-2:]=[p['a']+1/delta,p['c']+p['g']*p['a']+1/delta]
    hi[-2:]=[p['a']+M+1/delta,p['c']+p['g']*(p['a']+M)+M+1/delta]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,lb=lo,ub=hi,qobj_coo=(qd,(qi,qi)),rhs=rhs,sense=sense,constr_csc=(A.data,A.indices,A.indptr)) as model:
            del A,rhs,lo,hi,qi,qd
            model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-ts));model.Params.Method=2;model.Params.BarConvTol=1e-11;model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ArithmeticError('full reachable-set QP returned '+str(model.Status))
            vals=np.asarray(model.getAttr('X'));t=p['t'];loss=p['loss']-p['L0']*t;obj=p['q']*loss**2+p['R']*t*t
            dev=-sign*float(loss)/delta
            if max(abs(vals[0]-dev),np.max(abs(vals[1:2*d])),abs(vals[2*d]-float(t)),abs(vals[2*d+1]),abs(model.ObjVal-float(obj)/delta**2))>3e-5:raise ArithmeticError('native state/control or objective differs from the exact active-set certificate')
            z=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,raw_status=model.Status,native_runtime=model.Runtime,native_objective=model.ObjVal,objective_scale=delta**2,original_variables=2*d+2,original_constraints=8*d+4,source_offline_D_rank=d+4,source_Z_plus_rank=d+1,source_joint_Hankel_rank=9)
    xs=sign*(p['target']-loss)
    return dict(instance_id=case['instance_id'],status='OPTIMAL',objective_value=float(obj),objective_exact=str(obj),variables={'encoding':'sparse_rational_physical_coordinates','u':[str(sign*t),'0'],'x':[{'size':d,'default':'0','exceptions':{'0':str(xs)}},{'size':d,'default':'0','exceptions':{'0':str(sign*p['target'])}}]},
       historical_whole_U_variant={'status':'optimal','u':['0','0'],'first_state':str(sign*min(p['target'],delta*(p['a']+M)+1+p['k']*M)),'second_state':str(sign*p['target']),'other_states':0},solver_metadata=z)



def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--time-limit',type=float,default=3600)
    args = parser.parse_args()
    raw = args.instance.read_bytes()
    case_id = None
    try:
        case = json.loads(raw, parse_float=F, parse_constant=reject_constant)
        case_id = case['instance_id']
        result = solve_platoon(case,args.time_limit) if case.get('layout')=='excited_koopman_platoon' else solve(case)
    except OutsideFamily as exc:
        result = {'instance_id': case_id, 'status': 'unsupported', 'reason': str(exc)}
    except (ValueError, TypeError, KeyError, IndexError, ArithmeticError) as exc:
        result = {'instance_id': case_id, 'status': 'error', 'reason': str(exc)}
    result['input_bytes'] = len(raw)
    result['output_bytes'] = 0
    while True:
        data = (json.dumps(result, default=encode, separators=(',', ':'), allow_nan=False) + '\n').encode('utf-8')
        if len(data) == result['output_bytes']:
            break
        result['output_bytes'] = len(data)
    args.output.write_bytes(data)


if __name__ == '__main__':
    main()
