import itertools
import json
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path


LIMITS = [
    'One synthetic online horizon of (50), with the fixed generator structure and exact rational arithmetic.',
    'The residual check establishes existence on the supplied trace. It does not observe the physical noise or establish a probability law.',
    'General CORA enclosure choices, encoder training, applied controls and closed-loop guarantees are outside this check.',
    'Search counts describe the deterministic search implied by the data. Timing, peak memory, seed-to-file provenance and free-text annotations are not certified.'
]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def reject(token):
    raise ValueError('unexpected JSON numeric literal ' + token[:60])


def primary_decimal(token):
    # The generator emits exactly one possible nonintegral JSON number.
    if Decimal(token) == Decimal('0.5'):
        return F(1, 2)
    return reject(token)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        need(key not in obj, 'duplicate JSON key ' + key[:80])
        obj[key] = value
    return obj


def read_file(path, solution=False):
    with path.open('rb') as stream:
        raw = stream.read()
    obj = json.loads(raw.decode('utf-8'), object_pairs_hook=unique_object,
                     parse_float=reject if solution else primary_decimal, parse_constant=reject)
    need(type(obj) is dict, 'expected a JSON object')
    return obj, len(raw)


def number(value, label, encoded=False):
    if type(value) in (int, F):
        return F(value)
    if encoded and type(value) is str:
        top, sep, bottom = value.partition('/')
        digits = top[1:] if top.startswith('-') else top
        if sep and digits.isascii() and digits.isdigit() and bottom.isascii() and bottom.isdigit():
            den = int(bottom)
            need(den > 0, label + ' has a nonpositive denominator')
            answer = F(int(top), den)
            need(answer.denominator > 1 and str(answer) == value, label + ' is not a reduced fraction')
            return answer
    raise ValueError(label + ' requires an exact number')


def array(value, size, label):
    need(type(value) is list and len(value) == size, label + ' has the wrong length')
    return value


def vector(value, size, label, encoded=False):
    return [number(x, label, encoded) for x in array(value, size, label)]


def matrix(value, rows, cols, label):
    return [vector(row, cols, label) for row in array(value, rows, label)]


def same(actual, expected, label):
    if isinstance(expected, dict):
        need(type(actual) is dict, label + ' requires an object')
        for key, value in expected.items():
            need(key in actual, label + '.' + key + ' is missing')
            same(actual[key], value, label + '.' + key)
    elif isinstance(expected, (list, tuple)):
        array(actual, len(expected), label)
        for i, value in enumerate(expected):
            same(actual[i], value, f'{label}[{i}]')
    elif type(expected) in (int, F):
        value = number(actual, label, True)
        need(value == expected, f'{label} is {value}, expected {expected}')
    else:
        need(type(actual) is type(expected) and actual == expected, label + ' differs')


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), F(0))


def transpose(a):
    return [list(col) for col in zip(*a)]


def multiply(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def gram(rows):
    return [[dot(a, b) for b in rows] for a in rows]


def factor(g):
    # LDL^T without square roots. A Gram matrix is positive semidefinite.
    n = len(g)
    lower = identity(n)
    diag = []
    for i in range(n):
        for j in range(i):
            correction = sum(lower[i][k]*diag[k]*lower[j][k] for k in range(j))
            lower[i][j] = (g[i][j] - correction) / diag[j]
        pivot = F(g[i][i]) - sum(lower[i][k]**2*diag[k] for k in range(i))
        if pivot <= 0:
            return None
        diag.append(pivot)
    return lower, diag


def solve_factored(ld, rhs):
    lower, diag = ld
    x = [F(v) for v in rhs]
    for i in range(len(x)):
        x[i] -= dot(lower[i][:i], x[:i])
    x = [a/b for a, b in zip(x, diag)]
    for i in reversed(range(len(x))):
        x[i] -= sum(lower[j][i]*x[j] for j in range(i+1, len(x)))
    return x


def norm_one(a):
    return max(sum(abs(x) for x in col) for col in zip(*a))


def inverse_evidence(rows, report, label):
    g = gram(rows)
    n = len(rows)
    ld = factor(g)
    need(ld is not None, label + ' lacks full row rank')
    inv = transpose([solve_factored(ld, axis) for axis in identity(n)])
    need(multiply(g, inv) == identity(n), label + ' Gram inverse failed')
    p = multiply(transpose(rows), inv)
    pa = multiply(p, rows)
    # AP=I gives APA=A and PAP=P. AP and PA must both be symmetric.
    need(multiply(rows, p) == identity(n) and pa == transpose(pa), label + ' pseudoinverse failed')
    condition = norm_one(g)*norm_one(inv)
    if report is not None: same(report, {'shape': [n, len(rows[0])], 'rank': n, 'row_gram': g,
                  'gram_condition_1': condition, 'rank_tolerance': 0,
                  'gram_elimination_pivots_zero_based': [[i, i, v] for i, v in enumerate(ld[1])],
                  'penrose_residual_maxima_in_standard_order': [0]*4}, label)
    return p, condition


def norm_forms(rows):
    # Sum absolute row forms on each unoriented line, preserving its scale.
    result = {}
    for row in rows:
        lead = next((v for v in row if v), None)
        if lead is not None:
            key = tuple(F(x)/lead for x in row)
            result[key] = result.get(key, 0) + abs(lead)
    return result


def check_forms(p, d):
    size = len(p[0])
    axes = identity(size)
    expected = {tuple(axes[j]): F(1) for j in range(size) if j not in (0, d)}
    for sign in (-1, 1):
        row = axes[0][:]
        row[d] = sign
        expected[tuple(row)] = F(1, 2)
    need(norm_forms(p) == expected, 'absolute row forms do not establish the required norm identity')


def sparse_rows(p):
    return [[(j, v) for j, v in enumerate(row) if v] for row in p if any(row)]


def image_norm(rows, point):
    return sum(abs(sum(v*point[j] for j, v in row)) for row in rows)


def vertices(center, radius):
    return itertools.product(*[(c-r, c+r) if r else (c,) for c, r in zip(center, radius)])


def clipped(x, lo, hi):
    return min(hi, max(lo, x))


class Fixture:
    def __init__(self, case, sol, checks):
        for key in ('n', 'N', 'n_z', 'T', 'S', 'k', 'seed', 'hankel_depth'):
            need(type(case[key]) is int, key + ' must be an integer')
        n, N, m, T = (case[k] for k in ('n', 'N', 'n_z', 'T'))
        d = 2*n
        self.N, self.d, self.m = N, d, m
        index, L = case['k']+1, case['hankel_depth']
        need(((n == 3 and N in (1, 2, 3)) or (n, N) == (17, 3)) and m == d+1 and case['S'] == (d+1)*N, 'tier dimensions')
        tier, cases = ('small', 3) if n == 17 else [('small', 3), ('medium', 4), ('large', 3)][N-1]
        need(1 <= index <= cases and case['instance_id'] == f'{tier}_{index:02d}', 'tier/index/time mismatch')
        need(L == N+1 and 4*d+1+4*L <= T <= 4*d+4+4*L, 'transition count or Hankel depth')
        self.kappa = F(2, 3)
        self.x0 = vector(case['measurement']['state'], d, 'measurement.state')
        x0 = self.x0
        need((-1)**index*x0[0] in range(index+1, index+4) and x0[1] in range(-2, 3)
             and not any(x0[2:]), 'measurement outside generated state family')
        need(number(case['measurement']['disturbance'], 'measured disturbance') == 0, 'disturbance center')
        enc = case['encoder']
        need(type(enc['n_e']) is int and enc['n_e'] == 2 and enc['widths'] == [d, 3, 1]
             and all(type(v) is int for v in enc['widths']), 'encoder architecture')
        ew = array(enc['weights'], 2, 'encoder.weights')
        eb = array(enc['biases'], 2, 'encoder.biases')
        w0, w1 = matrix(ew[0], 3, d, 'hidden weights'), matrix(ew[1], 1, 3, 'final weights')
        b0, b1 = vector(eb[0], 3, 'hidden biases'), vector(eb[1], 1, 'final bias')
        axis = w0[0]
        need(abs(axis[0]) == 1 and not any(axis[1:]) and w0[1] == [-v for v in axis]
             and not any(w0[2]) and w1 == [[1, 1, 1]] and b0[:2] == [0, 0]
             and b0[2] in range(1, 5) and b1 == [-b0[2]], 'encoder parameters outside frozen family')

        def lift(x):
            hidden = [max(0, dot(row, x)+b) for row, b in zip(w0, b0)]
            z = list(x) + [dot(w1[0], hidden)+b1[0]]
            need(z[-1] == abs(x[0]), 'signed ReLU or bias cancellation failed')
            return z

        self.z0 = lift(x0)
        self.f0 = max(abs(self.z0[0]), abs(self.z0[-1])) + sum(map(abs, self.z0[1:d]))
        unc = case['uncertainty']
        self.e = number(unc['epsilon_max'], 'epsilon_max')
        self.theta = number(unc['vartheta_max'], 'vartheta_max')
        self.s = vector(unc['sigma_max'], m, 'sigma_max')
        h = vector(unc['varrho_max'], d, 'varrho_max')
        omega = vector(unc['omega_max'], d, 'omega_max')
        need(self.e in (1, 2) and self.theta in (1, 2) and self.s[:d] == [1]*d
             and self.s[-1] in (5, 6) and h == omega == [1]*d, 'uncertainty radii')
        self.gamma = self.s[-1]+d-1
        self.delta = self.gamma+1
        lim = case['limits']
        self.M, self.ds, self.dv = [number(lim[k], k) for k in ('input_magnitude', 'spacing_deviation', 'velocity_deviation')]
        need(self.M == 3, 'input range')
        rr = case['reference']
        self.r = [v for pair in zip(vector(rr['spacings'], n, 'spacing reference'),
                                    vector(rr['velocities'], n, 'velocity reference')) for v in pair]
        self.target = abs(self.r[0])
        self.sign = -1 if self.r[0] < 0 else 1
        w = case['weights']
        qs, qv, xi, self.R = [number(w[k], k) for k in ('rho_s', 'rho_v', 'xi', 'R')]
        self.q = [v*xi**j for j in range(n) for v in (qs, qv)]
        widths = []
        previous = self.f0
        for _ in range(N):
            a = 1+previous+self.e+self.theta+self.M
            widths.append(self.delta*a+1)
            previous = self.gamma*a
        j = (index-1) % N
        need(not any(self.r[1:]) and self.sign == (-1)**(index+N)
             and self.target-widths[j] in range(3, 9), 'reference design')
        need(qs in (1, 2, 3) and qv in range(1, 5) and xi in (F(1, 2), 1)
             and self.R == (1 if index == 1 else qs*((self.delta+1)*self.gamma**j)**2), 'weight design')
        need(self.dv == widths[-1] and self.ds == self.target+widths[-1]+2, 'state-limit design')
        # b_i increases with each magnitude. These are sufficient bounds for BOTH signs.
        need(max(widths) <= self.dv and self.target+max(widths)+self.kappa*self.M <= self.ds,
             'full input cube containment failed')
        self.lo = [r-(self.ds, self.dv)[j%2] for j, r in enumerate(self.r)]
        self.hi = [r+(self.ds, self.dv)[j%2] for j, r in enumerate(self.r)]
        if 'offline_construction' in sol: same(sol, {'instance_id': case['instance_id'], 'online_time_k': index-1,
                   'initial_physical_set': {'center': x0, 'generators': [[] for _ in x0]},
                   'derived_initial_lifted_set': {'center': self.z0, 'generators': [[] for _ in self.z0]},
                   'reference_each_stage': self.r, 'Q_diagonal': self.q, 'input_weight': self.R,
                   'admissible_state_lower': self.lo, 'admissible_state_upper': self.hi}, 'solution')
        checks.append({'tier': tier, 'tier_case_count_in_source': cases, 'online_time': index-1,
                       'N': N, 'T': T, 'decisions': N*(d+1), 'initial_lift': self.z0,
                       'saturated_singleton_physical_halfwidths': widths,
                       'minimum_cube_velocity_containment_margin': self.dv-max(widths),
                       'minimum_cube_first_spacing_containment_margin': self.ds-self.target-max(widths)-self.kappa*self.M,
                       'stage_one_unavoidable_tracking_distance': self.target-widths[0]-self.kappa*self.M})

        raw = case['offline']
        X = matrix(raw['X'], d, T+1, 'X')
        signals = [matrix(raw[k], 1, T+1, k)[0] for k in ('U', 'E', 'F')]
        for i, row in enumerate(X):
            expected = [0]*(T+1)
            expected[4*i+1], expected[4*i+3] = 1, -1
            need(row == expected, f'offline physical trace row {i}')
        for i, row in enumerate(signals):
            expected = [0]*(T+1)
            if i == 0:
                expected[0], expected[2] = 1, -1
            expected[4*d+(i+1)*L] = 1
            need(row == expected, f'offline input trace row {i}')
        need(max(map(abs, signals[1])) <= self.e and max(map(abs, signals[2])) <= self.theta,
             'offline absolute exogenous bounds')
        Z = transpose([lift(x) for x in transpose(X)])
        zm, zp = [row[:-1] for row in Z], [row[1:] for row in Z]
        xp = [row[1:] for row in X]
        sm = [row[:-1] for row in signals]
        D = zm+sm
        H = [row[lag:lag+T-L+1] for lag in range(L) for row in sm]
        off = sol.get('offline_construction',dict.fromkeys(('D','Z_plus','joint_input_Hankel')))
        need(isinstance(off, dict), 'offline_construction must be an object')
        missing = [key for key in ('D', 'Z_plus', 'joint_input_Hankel') if key not in off]
        need(not missing, 'offline_construction missing matrices: ' + ', '.join(missing))
        P, cd = inverse_evidence(D, off['D'], 'offline.D')
        V, cz = inverse_evidence(zp, off['Z_plus'], 'offline.Z_plus')
        _, ch = inverse_evidence(H, off['joint_input_Hankel'], 'offline.Hankel')
        check_forms(P, d)
        check_forms(V, d)
        self.p_rows, self.v_rows = sparse_rows(P), sparse_rows(V)
        K, C = multiply(zp, P), multiply(xp, V)
        expected_k = [[0]*(m+3) for _ in range(m)]
        expected_k[0][m] = self.kappa
        need(K == expected_k and C == [row+[0] for row in identity(d)], 'model centers')
        # Each independent history coefficient (j,t) contributes exactly one model row,
        # -s[j]*P[t] or -h[j]*V[t]. The full factors below check even zero images.
        predictor = [row[:] for row in K]
        predictor[0][m+2], predictor[1][m+1] = self.kappa, F(1, 2)
        def errors(actual, prediction):
            return [max(abs(a-b) for a, b in zip(x, y)) for x, y in zip(actual, prediction)]
        er = errors(zp, multiply(predictor, D))
        pr = errors(xp, multiply(C, zp))
        need(all(a <= b for a, b in zip(er, self.s)) and all(a <= b for a, b in zip(pr, h))
             and all(a <= b for a, b in zip(er[:d], omega)) and any(er[:d]), 'residual witness')
        trans = {'X_minus': [row[:-1] for row in X], 'X_plus': xp, 'Z_minus': zm, 'Z_plus': zp}
        trans.update({name: [row] for name, row in zip(('U_minus', 'E_minus', 'F_minus'), sm)})
        if 'offline_construction' in sol: same(off, {'Z': Z, 'transitions': trans, 'Hankel_depth': L,
                   'Hankel_columns_use_first_T_signal_samples': True,
                   'model_sets': {'K_center': K, 'C_center': C, 'P': P, 'V': V, 's': self.s, 'h': h,
                     'history_centers': 'zero', 'history_generator_shapes_count_rows_cols': [[m*T,m,T],[d*T,d,T]],
                     'model_generator_shapes_count_rows_cols': [[m*T,m,m+3],[d*T,d,m]],
                     'nonzero_model_generators': [m*len(self.p_rows), d*len(self.v_rows)]},
                   'data_consistency_witness': {'predictor': predictor, 'projection': C,
                     'lifted_max_abs_residual_by_row': er, 'physical_projection_max_abs_residual_by_row': pr,
                     'physical_process_noise_max_abs_by_row': er[:d], 'physical_noise_bound': omega}}, 'offline')
        dense = (1+m*T)*m*(T+m+3) + (1+d*T)*d*(T+m)
        slots = (2*m+3)*T + m*(m+3) + d*m + m+d
        dims = {'vehicles': n, 'physical_dimension': d, 'lifted_dimension': m, 'T': T, 'horizon': N,
                'source_state_decisions': d*N, 'source_control_decisions': N, 'source_decisions': (d+1)*N,
                'containment_inequalities': 2*d*N, 'membership_inequalities': 2*d*N, 'scalar_input_bounds': 2*N,
                'raw_offline_numeric_slots': (d+3)*(T+1), 'lifted_data_slots': m*(T+1),
                'seven_transition_slices_slots': (2*d+2*m+3)*T, 'encoder_coefficients_including_biases': 3*d+7,
                'four_model_sets_dense_equivalent_slots': dense, 'four_sets_factor_arrays_K_C_P_V_s_h_slots': slots,
                'each_run_stage_1_through_N_set_slots': 2*N*(d+m), 'initial_singleton_center_slots': d+m,
                'primary_propagation_argument_dimension': m+3, 'primary_control_set_generator_count_per_stage': 0,
                'reduced_magnitude_variables': N, 'reduced_linear_inequalities': 5*N, 'squared_hinges': N}
        if 'offline_construction' in sol: same(sol['dimensions'], dims, 'dimensions')
        checks.append({'ranks_D_Zplus_Hankel': [len(D), len(zp), len(H)], 'rank_tolerance': 0,
                       'Gram_condition_numbers_1': [cd, cz, ch], 'lifted_residual_maxima': er,
                       'projection_residual_maxima': pr, 'history_generator_counts': [m*T, d*T],
                       'dense_equivalent_slots': dense, 'model_factor_slots': slots,
                       'interval_inequalities': 4*d*N, 'input_bounds': 2*N})

    def replay(self, controls, whole=False):
        d, m = self.d, self.m
        center, radius = self.z0[:], [0]*m
        previous = self.f0
        trace, states = [], []
        total, tracking = F(0), F(0)
        for i, u in enumerate(controls):
            need(abs(u) <= self.M, f'input bound at stage {i}')
            end = self.M if whole else u
            tail = [end, self.e, self.theta]
            # The verified row forms separate the three signal magnitudes. A convex
            # norm on the previous lifted box attains its maximum at a vertex.
            # check_forms proves that these are the exact absolute row forms.
            ext = [abs(c)+r for c,r in zip(center,radius)]
            peak = max(ext[0],ext[d]) + sum(ext[1:d]) + sum(map(abs, tail))
            arg = [v+w for v, w in zip(center, radius)]+tail
            need(image_norm(self.p_rows, arg) == peak == previous+abs(end)+self.e+self.theta,
                 'predictor vertex maximum or reported extremizer')
            a = 1+peak
            center = [F(0)]*m
            radius = [s*a for s in self.s]
            if whole:
                # Endpoint input boxes have equal radii and centers at +/-kappa*M.
                need(a >= self.kappa*self.M, 'whole-input endpoint boxes do not cover the center')
                radius[0] += self.kappa*self.M
            else:
                center[0] = self.kappa*u
            need(abs(center[0])+radius[0] <= radius[-1], 'latent domination')
            # At a fixed physical corner the latent endpoint dominates x0.
            # For j=1..d-1, interval endpoints can be selected independently.
            lo_norm = radius[-1]
            hi_norm = radius[-1]
            for c, r in zip(center[1:d], radius[1:d]):
                lo_norm += min(abs(c+r), abs(c-r))
                hi_norm += abs(c)+r
            corner_values = (lo_norm, hi_norm)
            full_peak = max(abs(center[0])+radius[0],radius[-1]) + sum(abs(c)+r for c,r in zip(center[1:d],radius[1:d]))
            need(min(corner_values) == max(corner_values) == full_peak == self.gamma*a,
                 'projection radius unattained at a physical corner')
            need(full_peak >= max(radius[:d]), 'corner boxes leave a gap')
            previous = full_peak
            pc = center[:d]
            widths = [v+full_peak+1 for v in radius[:d]]
            lo, hi = [c-b for c, b in zip(pc, widths)], [c+b for c, b in zip(pc, widths)]
            state = [clipped(r, l, h) for r, l, h in zip(self.r, lo, hi)]
            cl = [l-x for l, x in zip(lo, self.lo)]
            cu = [x-h for x, h in zip(self.hi, hi)]
            ml = [x-l for x, l in zip(state, lo)]
            mu = [h-x for h, x in zip(hi, state)]
            im = [self.M+u, self.M-u]
            need(min(cl+cu+ml+mu+im) >= 0, f'negative feasible margin at stage {i+1}')
            dist = [abs(x-r) for x, r in zip(state, self.r)]
            loss = sum(q*v*v for q, v in zip(self.q, dist))
            cost = loss+self.R*u*u
            states.append(state)
            tracking += loss
            total += cost
            generators = m if i else 0
            trace.append({'state_stage': i+1, 'control_stage': i, 'u_decision': u,
                'propagation_input_interval': [-self.M, self.M] if whole else [u,u],
                'propagation_input_zonotope': {'center': [0], 'generators': [[self.M]]} if whole else {'center': [u], 'generators': [[]]},
                'epsilon_interval': [-self.e,self.e], 'vartheta_interval': [-self.theta,self.theta],
                'previous_lifted_generator_count': generators,
                'cartesian_argument_generator_count': generators+(3 if whole else 2),
                'maximizing_predictor_argument': arg, 'norm_P_at_argument': peak,
                'lifted_center': center, 'lifted_diagonal_generators': radius, 'lifted_generator_count': m,
                'projection_physical_corners_checked': 2**d,
                'projection_corner_norm_range': [min(corner_values), max(corner_values)],
                'physical_center': pc, 'physical_diagonal_generators': widths, 'physical_generator_count': d,
                'H_lower': lo, 'H_upper': hi, 'containment_lower_slack': cl, 'containment_upper_slack': cu,
                'membership_lower_slack': ml, 'membership_upper_slack': mu, 'input_lower_upper_slack': im,
                'distance_to_interval_by_coordinate': dist, 'tracking_cost': loss, 'stage_cost': cost})
        return {'u': controls, 'first_input': controls[0], 'x': states, 'objective': total, 'feasible': True,
                'stage_trace': trace, 'sum_weighted_squared_interval_distances': tracking}

    def affine_problem(self):
        # b_i is affine in all magnitudes t_0,...,t_i. Eliminate the lifted widths.
        rows, hinges = [], []
        units = identity(self.N)
        for i, unit in enumerate(units):
            rows.extend([(f't[{i}] upper', unit, self.M), (f't[{i}] lower', [-a for a in unit], F(0))])
        for i in range(self.N):
            constant = self.gamma**i*self.f0 + (1+self.e+self.theta)*sum(self.gamma**j for j in range(i+1))
            b0 = self.delta*constant+1
            width = [self.delta*self.gamma**(i-j) if j <= i else F(0) for j in range(self.N)]
            toward, away = width[:], width[:]
            toward[i] += self.kappa
            away[i] -= self.kappa
            hinges.append((self.target-b0, toward))
            rows.extend([(f'stage {i+1} first spacing face toward reference', toward, self.ds+self.target-b0),
                         (f'stage {i+1} first spacing opposite face', away, self.ds-self.target-b0),
                         (f'stage {i+1} other coordinates', width, min(self.ds,self.dv)-b0)])
        return rows, hinges


def search_counts(rows, model, t, heights, negative_gradient):
    # R>0 makes the reduced optimum unique. A piece can certify it exactly when
    # its signs match and independent tight normals admit nonnegative multipliers.
    # Positive definiteness makes a KKT system singular exactly for dependent normals.
    N = model.N
    eligible = [(a,b) for _, a, b in rows if model.M*sum(max(0,x) for x in a) >= b]
    logs = []
    for mask in itertools.product((0,1), repeat=N):
        signs_ok = all(h >= 0 if bit else h <= 0 for h, bit in zip(heights, mask))
        counts = [0]*(N+1)
        item = {'positive_hinge_piece': list(mask), 'systems_by_number_of_active_rows': counts, 'singular_systems': 0}
        logs.append(item)
        for size in range(N+1):
            for subset in itertools.combinations(eligible, size):
                counts[size] += 1
                normals = [a for a, b in subset]
                ld = factor(gram(normals))
                if ld is None:
                    item['singular_systems'] += 1
                    continue
                if not signs_ok or any(dot(a,t) != b for a,b in subset):
                    continue
                mu = solve_factored(ld, [dot(a, negative_gradient) for a in normals])
                if any(v < 0 for v in mu):
                    continue
                combination = [sum(v*a[j] for v,a in zip(mu,normals)) for j in range(N)]
                if combination == negative_gradient:
                    return logs
    raise ValueError('no certifying active normal subset exists')


def certify(model, sol, primal, checks):
    t = list(map(abs, primal['u']))
    N, R, q = model.N, model.R, model.q[0]
    rows, hinges = model.affine_problem()
    heights = [c-dot(v,t) for c,v in hinges]
    alpha = [2*q*max(0,h) for h in heights]
    gain = [sum(a*v[j] for a,(_,v) in zip(alpha,hinges)) for j in range(N)]
    offset = sum(a*c-a*a/(4*q) for a,(c,v) in zip(alpha,hinges))
    # For any signed sequence, t=abs(u) lies in this cube. Each first-coordinate
    # tracking square is at least its hinge square, which dominates its tangent.
    # Minimize that lower quadratic exactly, coordinate by coordinate, over the cube.
    minimizer = [clipped(g/(2*R), F(0), model.M) for g in gain]
    independent = offset + sum(R*z*z-g*z for z,g in zip(minimizer,gain))
    need(primal['objective'] == independent, 'positive gap to independent cube lower bound: '+str(primal['objective']-independent))
    cert = sol['certificate']
    reported = array(cert['linear_rows_A_t_le_b'], len(rows), 'dual rows')
    multipliers = [number(row['mu'], 'row multiplier', True) for row in reported]
    for (name,a,b), mu in zip(rows,multipliers):
        slack = b-dot(a,t)
        need(slack >= 0 and mu >= 0 and mu*slack == 0, name+' fails primal/dual feasibility or complementarity')
    linear = [sum(mu*a[j] for mu,(_,a,b) in zip(multipliers,rows))-gain[j] for j in range(N)]
    need(all(2*R*z+v == 0 for z,v in zip(t,linear)), 'reported dual stationarity')
    dual = offset - sum(mu*b for mu,(_,a,b) in zip(multipliers,rows)) - dot(linear,linear)/(4*R)
    need(dual == independent, 'reported dual fails to attain the independent bound')
    same(cert, {'magnitude_solution': t, 'common_orientation': model.sign,
                'linear_rows_A_t_le_b': [{'name': name, 'A': a, 'b': b, 'mu': mu} for (name,a,b),mu in zip(rows,multipliers)],
                'hinges_max_zero_c_minus_v_t': [{'c': c, 'v': v, 'alpha': a} for (c,v),a in zip(hinges,alpha)],
                'q_first': q, 'R': R, 'dual_linear_coefficient': linear,
                'global_lower_bound': dual, 'primal_minus_lower_bound': 0}, 'primary.certificate')
    need(primal['u'] == [model.sign*z for z in t], 'claimed common orientation differs from signed decisions')
    logs = search_counts(rows, model, t, heights, [g-2*R*z for g,z in zip(gain,t)])
    same(sol['active_set_search_trace'], logs, 'active_set_search_trace')
    checks.append({'original_primal_cost': primal['objective'], 'independent_cube_lower_bound': independent,
                   'reported_dual_recomputed': dual, 'exact_global_gap': primal['objective']-independent,
                   'cube_quadratic_minimizing_magnitudes': minimizer, 'hinge_heights': heights,
                   'search_pieces': len(logs), 'search_systems': sum(sum(i['systems_by_number_of_active_rows']) for i in logs),
                   'singular_systems': sum(i['singular_systems'] for i in logs)})


def verify(case, sol, input_bytes, solution_bytes, checks):
    if 'offline_construction' not in sol:
        model=Fixture(case,sol,checks)
        controls=vector(sol['u'],model.N,'submitted controls',True)
        primal=model.replay(controls)
        same(sol,{k:primal[k] for k in ('u','x','first_input','objective')},'physical trajectory')
        need(primal['feasible'],'state and control constraints')
        checks.append({'scope':'independent singleton propagation and primal cost','optimality_checked':False})
        return
    if sol.get('control_set_in_50b')=='singleton':
        sol=dict(sol,control_set_in_50b='decision singleton')
    same(sol, {'instance_id': case['instance_id'], 
               'status': 'optimal', 'control_set_in_50b': 'decision singleton'}, 'primary')
    model = Fixture(case, sol, checks)
    controls = vector(sol['u'], model.N, 'submitted controls', True)
    primary = model.replay(controls)
    same(sol, primary, 'primary')
    x = [vector(row, model.d, 'submitted state', True) for row in array(sol['x'], model.N, 'submitted x')]
    original_cost = sum(model.R*u*u + sum(q*(v-r)**2 for q,v,r in zip(model.q,row,model.r))
                        for u,row in zip(controls,x))
    need(original_cost == primary['objective'], 'original (50a) cost')
    margins = ['containment_lower_slack','containment_upper_slack','membership_lower_slack',
               'membership_upper_slack','input_lower_upper_slack']
    checks.append({'input_bytes': input_bytes, 'solution_bytes': solution_bytes, 'first_input': controls[0],
                   'primary_stage_evidence': [{'state_stage': s['state_stage'], 'singleton': s['propagation_input_interval'],
                     'predictor_norm_max': s['norm_P_at_argument'], 'projection_corner_norm_range': s['projection_corner_norm_range'],
                     'physical_halfwidths': s['physical_diagonal_generators'], 'stage_cost': s['stage_cost'],
                     'minimum_margins': {k:min(s[k]) for k in margins}} for s in primary['stage_trace']]})
    certify(model, sol, primary, checks)
    saturated = model.replay([model.sign*model.M]*model.N)
    stage_margins = [{k:s[k] for k in ['state_stage']+margins} for s in saturated['stage_trace']]
    same(sol['singleton_saturated_bound_check'], {'u': saturated['u'], 'x': saturated['x'],
         'feasible': True, 'stage_margins': stage_margins}, 'saturated_singleton')
    historical = model.replay([F(0)]*model.N, whole=True)
    lower = historical['sum_weighted_squared_interval_distances']
    need(lower == historical['objective'], 'whole-input bound differs from its attainable cost')
    same(sol['historical_whole_U_variant'], dict(historical, status='optimal',
         certificate={'global_lower_bound': lower, 'primal_minus_lower_bound': 0}), 'historical_whole_U_variant')
    checks.append({'saturated_controls': saturated['u'], 'final_saturated_velocity_lower_margin': stage_margins[-1]['containment_lower_slack'][1],
                   'final_saturated_velocity_upper_margin': stage_margins[-1]['containment_upper_slack'][1],
                   'historical_whole_input_lower_bound': lower, 'historical_attained_cost': historical['objective'],
                   'historical_first_spacing_halfwidths': [s['physical_diagonal_generators'][0] for s in historical['stage_trace']]})


def verify_documents(instance, solution_doc):
    checks = []
    sol=None
    report = {'instance_id': None, 'passed': False, 'checks': checks, 'limitations': LIMITS}
    try:
        case, input_bytes = read_file(instance)
        need(type(case.get('instance_id')) is str, 'instance_id must be a string')
        report['instance_id'] = case['instance_id']
        sol, solution_bytes = read_file(solution_doc, solution=True)
        verify(case, sol, input_bytes, solution_bytes, checks)
        report['passed'] = True
    except (OSError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, RecursionError) as exc:
        checks.append({'error_type': type(exc).__name__, 'error': str(exc)[:800]})
        report['reason']=str(exc)[:500]
        # The optional offline/optimality certificate can fail even though
        # the physical trajectory is verifiable. Keep that failure intact.
        if (isinstance(sol,dict) and 'offline_construction' in sol
                and sol.get('control_set_in_50b') in ('singleton','decision singleton')
                and sol.get('instance_id')==case['instance_id']):
            try:
                trajectory={k:sol[k] for k in ('u','x','first_input','objective')}
                verify(case,trajectory,input_bytes,solution_bytes,checks)
            except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,RecursionError) as primal_error:
                checks.append({'trajectory_error':str(primal_error)[:500]})
                report['reason']='Physical trajectory: '+str(primal_error)[:400]
            else:
                report.update(feasibility_passed=True,optimality_passed=None,
                              objective_exact=str(sol['objective']),category='certificate_rejected',
                              reason='Physical trajectory verified; certificate rejected: '+str(exc)[:400])
    return json.loads(json.dumps(report, default=str, allow_nan=False))
