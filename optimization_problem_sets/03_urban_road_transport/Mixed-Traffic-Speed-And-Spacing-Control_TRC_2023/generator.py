#!/usr/bin/env python3
"""Generate synthetic equation (50) inputs from synchronous vehicle trajectories."""

import math
import numpy as np


ABS_TOL = 1e-8


REL_TOL = 1e-9


class Rejected(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def plain(value):
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, dict):
        return {str(k): plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(v) for v in value]
    return value


def maximum(values):
    a = np.asarray(values, dtype=float)
    return float(np.max(np.abs(a))) if a.size else 0.0


def hankel(samples, rows):
    a = np.asarray(samples, dtype=float)
    if a.ndim == 1:
        a = a[:, None]
    columns = a.shape[0] - rows + 1
    require(columns > 0, 'invalid Hankel dimensions')
    return np.vstack([a[j:j + columns].T for j in range(rows)])


def canonical(primary):
    n, past, horizon = primary['n'], primary['T_ini'], primary['N']
    keys = [str(i) for i in range(1, n + 1)]
    names = ('U_p', 'U_f', 'E_p', 'E_f', 'Y_p', 'Y_f', 'K', 'P',
             'A_g', 'b_g', 'Q_i', 'Q_g', 'c_g')
    derived = {name: {} for name in names}
    local = list(range(1, n + 1))
    derived['index_sets'] = {
        'local': local, 'outgoing': local[:-1], 'first': [1],
        'remaining': local[1:], 'neighbor_pairs': [[i, i + 1] for i in local[:-1]]}
    hdv = {k: [f'HDV:{k}:{j}' for j in range(1, primary['m_i'][k] + 1)] for k in keys}
    derived['vehicle_sets'] = {
        'cav': [f'CAV:{k}' for k in keys], 'hdv_by_subsystem': hdv,
        'hdv': [label for k in keys for label in hdv[k]],
        'omega': [label for k in keys for label in [f'CAV:{k}'] + hdv[k]],
        'head': 'HEAD:0',
    }
    derived['epsilon_hat'] = np.zeros(horizon)
    ri = {}
    for key in keys:
        q = primary['m_i'][key] + 2
        length = primary['T_i'][key]
        d = length - past - horizon + 1
        hu = hankel(primary['u_d'][key], past + horizon)
        he = hankel(primary['epsilon_d'][key], past + horizon)
        hy = hankel(np.asarray(primary['y_d'][key]).reshape(length, q), past + horizon)
        up, uf = hu[:past], hu[past:]
        ep, ef = he[:past], he[past:]
        yp, yf = hy[:q * past], hy[q * past:]
        for name, value in [('U_p', up), ('U_f', uf), ('E_p', ep),
                            ('E_f', ef), ('Y_p', yp), ('Y_f', yf)]:
            derived[name][key] = value
        selector = np.zeros((horizon, q * horizon), dtype=int)
        selector[np.arange(horizon), np.arange(horizon) * q + q - 1] = 1
        derived['P'][key] = selector
        if key != keys[-1]:
            selector = np.zeros((horizon, q * horizon), dtype=int)
            selector[np.arange(horizon), np.arange(horizon) * q + q - 2] = 1
            derived['K'][key] = selector
        matrices = [up, ep] + ([ef] if key == '1' else [])
        rhs = [primary['u_ini'][key], primary['epsilon_ini'][key]]
        if key == '1':
            rhs.append(np.zeros(horizon))
        derived['A_g'][key] = np.vstack(matrices)
        derived['b_g'][key] = np.concatenate(rhs)
        stage = np.array([primary['omega_v']] * (q - 1) + [primary['omega_s']])
        derived['Q_i'][key] = np.diag(stage)
        ri[key] = primary['omega_u'] * np.eye(horizon)
        ly, lg = primary['lambda_y'][key], primary['lambda_g'][key]
        qg = yf.T @ (np.tile(stage, horizon)[:, None] * yf)
        qg += primary['omega_u'] * (uf.T @ uf)
        qg += ly * (yp.T @ yp)
        qg[np.diag_indices(d)] += lg
        derived['Q_g'][key] = qg
        derived['c_g'][key] = -ly * (yp.T @ np.asarray(primary['y_ini'][key]))
    return plain(derived), plain(ri)


def excitation_checks(primary):
    result = {}
    for key in primary['m_i']:
        order = primary['T_ini'] + primary['N'] + 2 + 2 * primary['m_i'][key]
        values = np.asarray(primary['u_d'][key])
        normalization = maximum(values)
        require(normalization > 0, 'zero offline excitation')
        matrix = hankel(values / normalization, order)
        singular = np.linalg.svd(matrix, compute_uv=False)
        tol = float(np.finfo(float).eps * max(matrix.shape) * singular[0])
        rank = int(np.count_nonzero(singular > tol))
        ratio = float(singular[-1] / singular[0])
        require(rank == order and ratio >= 1e-4, 'persistent excitation rank/conditioning filter')
        result[key] = {
            'order': order, 'shape': list(matrix.shape), 'numerical_rank': rank,
            'method': 'float64 SVD of H_l(u_d/max_abs(u_d))',
            'normalization': normalization, 'singular_values_scaled': singular.tolist(),
            'singular_values': (normalization * singular).tolist(),
            'tolerance_scaled': tol, 'tolerance': normalization * tol,
            'tolerance_rule': 'float64_epsilon*max(shape)*largest_scaled_singular_value',
            'smallest_to_largest_ratio': ratio, 'additional_generation_ratio_floor': 1e-4,
            'qualification': 'Numerical full-row-rank check, not a symbolic proof of rank.',
        }
    return result


def affine_system(raw):
    n, horizon = raw['n'], raw['N']
    keys = list(raw['m_i'])
    offsets, total = {}, 0
    for key in keys:
        d = raw['T_i'][key] - raw['T_ini'] - horizon + 1
        offsets[key] = slice(total, total + d)
        total += d
    rows, rhs = [], []
    local_diagnostics = {}
    for key in keys:
        ag = np.asarray(raw['derived']['A_g'][key])
        block = np.zeros((ag.shape[0], total))
        block[:, offsets[key]] = ag
        rows.append(block)
        rhs.extend(raw['derived']['b_g'][key])
        diagonal = np.vstack([raw['derived'][name][key] for name in ('U_p', 'E_p', 'E_f')])
        norms = np.linalg.norm(diagonal, axis=1)
        require(np.all(norms > 0), 'zero local affine row')
        sv = np.linalg.svd(diagonal / norms[:, None], compute_uv=False)
        tol = np.finfo(float).eps * max(diagonal.shape) * sv[0]
        require(np.count_nonzero(sv > tol) == diagonal.shape[0], 'local affine full-row-rank filter')
        local_diagnostics[key] = {'shape': list(diagonal.shape),
                                  'singular_values_row_scaled': sv.tolist(),
                                  'tolerance': float(tol)}
    for i in range(1, n):
        key, following = str(i), str(i + 1)
        block = np.zeros((horizon, total))
        block[:, offsets[following]] = raw['derived']['E_f'][following]
        block[:, offsets[key]] = -(np.asarray(raw['derived']['K'][key])
                                   @ np.asarray(raw['derived']['Y_f'][key]))
        rows.append(block)
        rhs.extend([0.0] * horizon)
    matrix = np.vstack(rows)
    rhs = np.asarray(rhs)
    norms = np.linalg.norm(matrix, axis=1)
    require(np.all(norms > 0), 'zero joint affine row')
    scaled = matrix / norms[:, None]
    left, singular, vh = np.linalg.svd(scaled, full_matrices=True)
    tol = float(np.finfo(float).eps * max(scaled.shape) * singular[0])
    rank = int(np.count_nonzero(singular > tol))
    require(rank == matrix.shape[0] and singular[-1] / singular[0] >= 1e-5,
            'joint affine rank/conditioning filter')
    g = vh[:rank].T @ ((left.T @ (rhs / norms)) / singular)
    null = vh[rank:].T
    require(maximum(matrix @ g - rhs) <= ABS_TOL, 'reference affine residual')
    require(maximum(matrix @ null) <= ABS_TOL, 'nullspace residual')
    require(maximum(g) <= 10.0 and np.linalg.norm(g) <= 40.0,
            'reference coefficient scaling filter')
    require(np.linalg.norm(rhs) > 0.05, 'empty current-history workload')
    diagnostics = {
        'shape': list(matrix.shape), 'rank': rank, 'nullity': int(null.shape[1]),
        'method': 'Minimum-norm solution and orthonormal nullspace from row-scaled float64 SVD',
        'row_scales': norms.tolist(), 'singular_values_scaled': singular.tolist(),
        'rank_tolerance_scaled': tol,
        'row_scaled_condition_number': float(singular[0] / singular[-1]),
        'reference_max_absolute_residual': maximum(matrix @ g - rhs),
        'nullspace_max_absolute_residual': maximum(matrix @ null),
        'local_diagonal_blocks': local_diagnostics,
        'analytic_structure': 'Ordering equations by subsystem gives diagonal blocks [U_p;E_p;E_f]. Their full row ranks imply full row rank of the block lower triangular joint affine system. Numerical ranks are checked separately.',
        'scope': 'Elimination is used only to construct certificates; all four decision families are stored and checked.',
    }
    return g, null, offsets, matrix, rhs, diagnostics


def decision(raw, vector, offsets):
    result = {'g': {}, 'z': {}, 'tilde_s': {}, 'u': {}}
    for key, span in offsets.items():
        g = vector[span]
        result['g'][key] = g.tolist()
        result['z'][key] = g.tolist()
        result['u'][key] = (np.asarray(raw['derived']['U_f'][key]) @ g).tolist()
        result['tilde_s'][key] = (np.asarray(raw['derived']['P'][key])
                                @ np.asarray(raw['derived']['Y_f'][key]) @ g).tolist()
    return result


def concatenate(group):
    return np.concatenate([np.asarray(v, dtype=float) for v in group.values()])


def check_decision(raw, values, omit=None):
    families = {name: [[], []] for name in ('copy', 'affine_domain', 'neighbor',
                                          'spacing_reconstruction', 'input_reconstruction')}
    def add(name, lhs, rhs):
        families[name][0].extend(np.asarray(lhs).ravel().tolist())
        families[name][1].extend(np.asarray(rhs).ravel().tolist())
    terms = dict(output=0.0, input=0.0, coefficient_regularization=0.0,
                 output_mismatch=0.0)
    expanded = 0.0
    for key in raw['m_i']:
        g, z = np.asarray(values['g'][key]), np.asarray(values['z'][key])
        d = raw['derived']
        yf = np.asarray(d['Y_f'][key]) @ g
        uf = np.asarray(d['U_f'][key]) @ g
        yp = np.asarray(d['Y_p'][key]) @ g
        yi = np.asarray(raw['y_ini'][key])
        add('copy', g, z)
        add('affine_domain', np.asarray(d['A_g'][key]) @ g, d['b_g'][key])
        add('spacing_reconstruction', np.asarray(d['P'][key]) @ yf, values['tilde_s'][key])
        add('input_reconstruction', uf, values['u'][key])
        weights = np.tile(np.diag(np.asarray(d['Q_i'][key])), raw['N'])
        terms['output'] += float(np.dot(weights * yf, yf))
        terms['input'] += float(raw['omega_u'] * (uf @ uf))
        terms['coefficient_regularization'] += float(raw['lambda_g'][key] * (g @ g))
        mismatch = yp - yi
        terms['output_mismatch'] += float(raw['lambda_y'][key] * (mismatch @ mismatch))
        expanded += float(g @ np.asarray(d['Q_g'][key]) @ g
                          + 2 * np.asarray(d['c_g'][key]) @ g
                          + raw['lambda_y'][key] * (yi @ yi))
    for i in range(1, raw['n']):
        key, following = str(i), str(i + 1)
        add('neighbor', np.asarray(raw['derived']['E_f'][following]) @ values['g'][following],
            np.asarray(raw['derived']['K'][key]) @ np.asarray(raw['derived']['Y_f'][key])
            @ values['z'][key])
    equality_records = {}
    for name, (left, right) in families.items():
        left, right = np.asarray(left), np.asarray(right)
        residual = left - right
        absolute = maximum(residual)
        normalized = maximum(residual / (1.0 + np.abs(left) + np.abs(right)))
        require(absolute <= ABS_TOL and normalized <= REL_TOL, name + ' certificate residual')
        equality_records[name] = {'rows': int(residual.size),
                                  'max_absolute_residual': absolute,
                                  'max_normalized_residual': normalized,
                                  'l2_residual': float(np.linalg.norm(residual))}
    u, s = concatenate(values['u']), concatenate(values['tilde_s'])
    specifications = {
        'acceleration_min': (u, raw['acceleration_min'], raw['acceleration_max'], True),
        'acceleration_max': (u, raw['acceleration_min'], raw['acceleration_max'], False),
        'spacing_min': (s, raw['derived']['spacing_error_min'], raw['derived']['spacing_error_max'], True),
        'spacing_max': (s, raw['derived']['spacing_error_min'], raw['derived']['spacing_error_max'], False),
    }
    bound_records = {}
    for name, (v, lower, upper, lower_side) in specifications.items():
        slack = v - lower if lower_side else upper - v
        width = upper - lower
        require(width > 0 and np.isfinite(slack).all(), 'invalid certificate box')
        violation = max(0.0, -float(slack.min()))
        if name != omit:
            require(violation <= ABS_TOL, name + ' certificate violation')
        bound_records[name] = {
            'scalar_sides': int(slack.size), 'minimum_slack': float(slack.min()),
            'maximum_slack': float(slack.max()), 'slacks': slack.tolist(),
            'minimum_normalized_slack': float(slack.min() / width),
            'maximum_violation': violation,
            'active_count_at_absolute_tolerance': int(np.count_nonzero(np.abs(slack) <= ABS_TOL)),
            'activity_scope': 'This certificate only; no optimal activity is asserted.',
        }
    quadratic = sum(terms.values())
    require(math.isfinite(quadratic) and math.isfinite(expanded), 'nonfinite quadratic objective')
    require(abs(expanded - quadratic) <= 2e-8 * (1 + quadratic), 'objective expansion identity')
    return {'equalities': equality_records, 'box_sides': bound_records,
            'omitted_bound_family': omit, 'quadratic_terms': terms,
            'quadratic_part': quadratic, 'expanded_quadratic_part_including_constant': expanded,
            'objective_expansion_absolute_residual': abs(expanded - quadratic),
            'indicator_cost_finite': all(v['maximum_violation'] <= ABS_TOL
                                         for v in bound_records.values())}


def calibrate_bounds(raw, values, rng):
    u, s = concatenate(values['u']), concatenate(values['tilde_s'])
    require(maximum(u) < 3.0 and maximum(s) < 5.0, 'reference physical scaling filter')
    require(np.ptp(u) > 0.05 and np.ptp(s) > 0.05, 'nonconstant reconstructed workload')
    traces = {}
    for name, v, floor in [('acceleration', u, 0.4), ('spacing_error', s, 0.5)]:
        scale = max(float(np.ptp(v)), floor)
        fractions = rng.uniform(0.04, 0.10, 2)
        lower = float(v.min() - scale * fractions[0])
        upper = float(v.max() + scale * fractions[1])
        traces[name] = {
            'reference_minimum': float(v.min()), 'reference_maximum': float(v.max()),
            'margin_scale': scale, 'margin_fractions': fractions.tolist(),
            'margins': (scale * fractions).tolist(), 'lower': lower, 'upper': upper,
            'reference_span_to_box_width': float(np.ptp(v) / (upper - lower)),
        }
        if name == 'acceleration':
            raw['acceleration_min'], raw['acceleration_max'] = lower, upper
        else:
            raw['spacing_min'] = raw['s_star'] + lower
            raw['spacing_max'] = raw['s_star'] + upper
            raw['derived']['spacing_error_min'] = raw['spacing_min'] - raw['s_star']
            raw['derived']['spacing_error_max'] = raw['spacing_max'] - raw['s_star']
    require(raw['spacing_min'] > 1.0, 'calibrated positive spacing filter')
    traces['policy'] = 'Only four common scalar box limits are adjustable. Each side uses a 4-10% margin of max(reference range, declared unit-scale floor). These signed interval bounds are not capacities; no capacity utilization rule is imposed.'
    traces['interpretation'] = 'Synthetic instance-specific limits, not prescribed physical deployment limits.'
    return traces


def generate(seed,scale="large"):
    n,N={'small':(3,5),'medium':(4,8),'large':(8,16)}[scale]
    rng=np.random.default_rng(seed)
    keys=[str(i+1) for i in range(n)]
    m=dict(zip(keys,map(int,rng.permutation(1+np.arange(n)%3))))
    T={k:2*(2+N+2+2*m[k])+int(rng.integers(3,9)) for k in keys}
    raw=dict(n=n,N=N,T_ini=2,m_i=m,T_i=T,s_star=float(rng.uniform(16,24)),
             omega_v=float(rng.uniform(.6,1.8)),omega_s=float(rng.uniform(.4,1.3)),
             omega_u=float(rng.uniform(.12,.5)),
             lambda_g={k:float(rng.uniform(.5,1.4)) for k in keys},
             lambda_y={k:float(rng.uniform(.6,2)) for k in keys})
    # Synchronous vehicle chain, independent sessions. Vary offline record
    # lengths by truncating each subsystem's prefix after sensing.
    dt=rng.uniform(.15,.23)
    gain={k:rng.uniform(.35,.65,m[k]) for k in keys}
    for stage,steps in [('d',max(T.values())),('ini',2)]:
        head=np.zeros(steps+1)
        for t in range(steps):
            head[t+1]=.55*head[t]+rng.uniform(-.45,.45)
        ref=head+rng.uniform(-.04,.04,steps+1)
        for key in keys:
            count=T[key] if stage=='d' else steps
            amp=.6 if stage=='d' else .21
            u=rng.uniform(-amp,amp,steps)
            vel=rng.uniform(-.25,.25,(steps+1,m[key]+1))
            gap=np.zeros(steps+1)
            for t in range(steps):
                gap[t+1]=gap[t]+dt*(head[t]-vel[t,0])
                vel[t+1,0]=vel[t,0]+dt*u[t]
                vel[t+1,1:]=vel[t,1:]+gain[key]*np.diff(-vel[t])
            y=np.column_stack((vel,gap))
            y+=rng.uniform(-.04,.04,y.shape)
            require(raw["s_star"]+y[:,-1].min()>1,'spacing')
            for field,data in [('u',u),('epsilon',ref),('y',y)]:
                raw.setdefault(field+'_'+stage,{})[key]=data[:count].ravel().tolist()
            head,ref=vel[:,-1],y[:,-2]
    excitation_checks(raw)
    raw['derived'],raw['R_i']=canonical(raw)
    g,_,offsets,*_=affine_system(raw)
    witness=decision(raw,g,offsets)
    calibrate_bounds(raw,witness,rng)
    check_decision(raw,witness)
    return raw,{}


PROBLEM = "P0442"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
