"""Risk-aware operating room scheduling; source sample-average CVaR model."""
import numpy as np

from core import csc_model
import surgery181


def generate(rng, small):
    d, a = surgery181.generate(rng, small)
    if small:
        # Keep unrestricted joint enumeration practical in the independent check.
        a['duration'] = a['duration'][:, :3].copy()
        for name in ('shift_start', 'shift_end', 'staff_open', 'room_open', 'staff_ot', 'room_ot'):
            a[name] = a[name][:2].copy()
        a['on_call'] = np.array([False, True])
        a['staff'] = np.array([[0, 1], [1, 0], [0, 1]])
        a['room'] = np.array([[1, 0], [1, 0], [0, 1]])
    a['staff_idle'] = rng.uniform(.25, 1.35, len(a['on_call']))
    a['room_idle'] = rng.uniform(.35, 1.85, len(a['room_open']))
    a['wait_cost'] = rng.uniform(.7, 3.8, len(a['staff']))
    d.update(gamma=.68 if small else .88, model_scope='原有限样本 CVaR 模型内变参',
             paper_difference='使用合成的随机手术时长、重叠资格、班次，以及逐人、逐房和逐病人的成本。保留共同的计划时刻、分配与排序及跨情景风险成本。按归档原式启用待命人员松弛其加班项。以等价投影消去等待、闲置和资源顺序辅助量。')
    return d, a


def structure(d, a):
    checks = surgery181.structure(d, a)
    tail_mass = len(a['duration']) * (1. - d['gamma'])
    checks.update(multiple_tail_outcomes=bool(1. < tail_mass < len(a['duration']) / 2),
                  heterogeneous_wait_and_idle_tradeoffs=bool(np.ptp(a['wait_cost']) > 0
                      and np.min(a['room_idle']) > 0 and np.min(a['staff_idle']) > 0
                      and np.ptp(a['staff_idle']) > 0),
                  planned_starts_have_slack=bool(np.max(a['shift_start']) < d['room_end']))
    return checks


def build(env, d, a):
    ztime = a['duration']
    ns, count = ztime.shape
    staff, room, call = a['staff'], a['room'], a['on_call']
    regs = np.flatnonzero(~call)
    calls = np.flatnonzero(call)
    nr = len(a['room_open'])
    T = d['room_end']
    big = float(T + ztime.sum(axis=1).max() + 1.)
    pos = 0
    def block(shape):
        nonlocal pos
        w = int(np.prod(shape))
        pos += w
        return np.arange(pos - w, pos).reshape(shape)

    x, z = block(staff.shape), block(room.shape)
    y, v = block(len(calls)), block(nr)
    pairs = surgery181.conflicts(a)
    u = block((len(pairs), 2))
    nbin = pos
    s, tau = block(count), block(1)[0]
    nfirst = pos
    first, rhs0, signs0 = [], [], []
    def row(terms, sign, rhs):
        first.append(terms)
        signs0.append(sign)
        rhs0.append(rhs)

    for i in range(count):
        row([(j, 1.) for j in x[i]], b'=', 1.)
        row([(j, 1.) for j in z[i]], b'=', 1.)
        row([(s[i], 1.)] + [(x[i, j], -a['shift_start'][k]) for j, k in enumerate(staff[i])], b'>', 0.)
        for j, r in enumerate(room[i]):
            row([(z[i, j], 1.), (v[r], -1.)], b'<', 0.)
        for j, k in enumerate(staff[i]):
            if call[k]:
                row([(x[i, j], 1.), (y[np.searchsorted(calls, k)], -1.)], b'<', 0.)
    for t, (i, j) in enumerate(pairs):
        f, b = u[t]
        row([(f, 1.), (b, 1.)], b'<', 1.)
        for elig, choice in ((staff, x), (room, z)):
            for k in np.intersect1d(elig[i], elig[j]):
                ci = choice[i, np.flatnonzero(elig[i] == k)[0]]
                cj = choice[j, np.flatnonzero(elig[j] == k)[0]]
                row([(ci, 1.), (cj, 1.), (f, -1.), (b, -1.)], b'<', 1.)

    q = np.arange(count)
    staff_ot = count + np.arange(len(regs))
    room_ot = count + len(regs) + np.arange(nr)
    eta = count + len(regs) + nr
    nrec = eta + 1
    common, local, offsets, i_duration = [], [], [], []
    def sample(first_terms, local_terms, offset, i=-1):
        common.append(first_terms)
        local.append(local_terms)
        offsets.append(offset)
        i_duration.append(i)

    for i in range(count):
        sample([(s[i], -1.)], [(q[i], 1.)], 0.)
        for j, r in enumerate(room[i]):
            sample([(z[i, j], -big)], [(room_ot[r], 1.), (q[i], -1.)], -T - big, i)
        for j, k in enumerate(staff[i]):
            if not call[k]:
                sample([(x[i, j], -big)], [(staff_ot[np.searchsorted(regs, k)], 1.), (q[i], -1.)],
                       -a['shift_end'][k] - big, i)
    for t, (i, j) in enumerate(pairs):
        for first_case, second_case, k in ((i, j, 0), (j, i, 1)):
            sample([(u[t, k], -big)], [(q[second_case], 1.), (q[first_case], -1.)], -big, first_case)

    # Waiting equals q_i-s_i. Idle time is shift length minus assigned work
    # plus overtime. Its affine lower bound is already nonnegative: assigned
    # intervals are disjoint, begin after shift start, and end by shift end+OT.
    # Opening a room even when unused still incurs its entire idle-time cost.
    recurring = [(tau, 1.)] + list(zip(s, a['wait_cost'])) + list(zip(v, -T * a['room_idle']))
    variable_durations = []
    for i in range(count):
        for j, r in enumerate(room[i]):
            variable_durations.append((z[i, j], i, a['room_idle'][r]))
        for j, k in enumerate(staff[i]):
            if not call[k]:
                variable_durations.append((x[i, j], i, a['staff_idle'][k]))
    recurring.extend((col, 1.) for col, _, _ in variable_durations)
    sample(recurring, [(eta, 1.)] + list(zip(q, -a['wait_cost']))
           + list(zip(staff_ot, -(a['staff_ot'] + a['staff_idle'])[regs]))
           + list(zip(room_ot, -(a['room_ot'] + a['room_idle']))),
           float((a['shift_end'][regs] - a['shift_start'][regs]) @ a['staff_idle'][regs]))
    matrix = surgery181.assemble(first, common, local, ns, nfirst, nrec)
    # The loss row is the last row of each scenario. Its assignment coefficients
    # vary by scenario even though the identifiers of nonzero entries do not.
    for col, i, rate in variable_durations:
        begin, end = matrix.indptr[col:col + 2]
        rows = matrix.indices[begin:end]
        skip = np.searchsorted(rows, len(first))
        values = matrix.data[begin + skip:end].reshape(ns, -1)
        assert rows[-1] == matrix.shape[0] - 1
        values[:, -1] = rate * ztime[:, i]
    idx = np.array(i_duration)
    included = idx >= 0
    rhs = np.broadcast_to(offsets, (ns, len(common))).copy()
    rhs[:, included] += ztime[:, idx[included]]
    cost = np.zeros(matrix.shape[1])
    cost[v], cost[y], cost[tau] = a['room_open'], a['staff_open'][calls], 1.
    cost[nfirst:].reshape(ns, nrec)[:, eta] = 1. / (ns * (1. - d['gamma']))
    upper = np.full_like(cost, np.inf)
    upper[:nbin] = 1.
    upper[s] = T
    upper[nfirst:].reshape(ns, nrec)[:, :count] = big - ztime
    types = np.full(len(cost), b'C')
    types[:nbin] = b'B'
    signs = np.full(matrix.shape[0], b'>')
    signs[:len(first)] = signs0
    model = csc_model(env, matrix, cost, signs, np.r_[rhs0, rhs.ravel()], types, ub=upper)
    model.Params.Method = 1
    model.Params.NodeMethod = 1
    def read(raw):
        rec = raw[nfirst:].reshape(ns, nrec)
        return dict(staff_choice=raw[x], room_choice=raw[z], staff_active=raw[y], room_active=raw[v],
                    directions=raw[u], planned=raw[s], tau=raw[[tau]], start=rec[:, :count],
                    staff_over=rec[:, staff_ot], room_over=rec[:, room_ot], excess=rec[:, eta])
    return model, None, read


def verify(d, a, sol):
    tol = 2e-5
    count = len(a['staff'])
    assigned_staff = a['staff'][np.arange(count), sol['staff_choice'].argmax(axis=1)]
    assigned_room = a['room'][np.arange(count), sol['room_choice'].argmax(axis=1)]
    regs = np.flatnonzero(~a['on_call'])
    # Check the scheduling inequalities and closure using the original shared
    # resource replay. P0087's valid completion horizon includes appointments.
    original_start = a['shift_start']
    # start/finish checks below use P0087's T-based horizon explicitly.
    valid = True
    for name in ('staff_choice', 'room_choice', 'staff_active', 'room_active', 'directions'):
        values = sol[name]
        valid &= bool(np.all(np.isfinite(values)) and np.all(np.abs(values - np.rint(values)) <= tol)
                      and np.all(values >= -tol) and np.all(values <= 1. + tol))
    valid &= bool(np.all(np.abs(sol['staff_choice'].sum(axis=1) - 1.) <= tol) and
                  np.all(np.abs(sol['room_choice'].sum(axis=1) - 1.) <= tol))
    available = ~a['on_call'].copy()
    available[~available] = sol['staff_active'] > .5
    planned, actual = sol['planned'], sol['start']
    ends = actual + a['duration']
    valid &= bool(np.all(available[assigned_staff]) and np.all(sol['room_active'][assigned_room] > .5)
                  and np.all(planned >= original_start[assigned_staff] - tol)
                  and np.all(planned <= d['room_end'] + tol) and np.all(actual >= planned - tol)
                  and np.all(ends <= d['room_end'] + a['duration'].sum(axis=1).max() + 1. + tol))
    edges = np.zeros((count, count), dtype=bool)
    for t, (i, j) in enumerate(surgery181.conflicts(a)):
        bits = sol['directions'][t] > .5
        valid &= bool(bits.sum() <= 1 and ((assigned_staff[i] != assigned_staff[j]
                      and assigned_room[i] != assigned_room[j]) or bits.sum() == 1))
        edges[i, j], edges[j, i] = bits
    for i in range(count):
        edges |= edges[:, [i]] & edges[[i], :]
    valid &= not edges.diagonal().any()
    for i, j in zip(*np.nonzero(edges)):
        valid &= bool(np.all(actual[:, j] >= ends[:, i] - tol))
    staff_ot, room_ot = sol['staff_over'], sol['room_over']
    valid &= bool(np.all(staff_ot >= -tol) and np.all(room_ot >= -tol))
    loss = (actual - planned) @ a['wait_cost']
    for j, k in enumerate(regs):
        member = assigned_staff == k
        if member.any():
            valid &= bool(np.all(staff_ot[:, j] >= ends[:, member].max(axis=1) - a['shift_end'][k] - tol))
        idle = a['shift_end'][k] - a['shift_start'][k] - a['duration'][:, member].sum(axis=1) + staff_ot[:, j]
        loss += np.maximum(0., idle) * a['staff_idle'][k] + staff_ot[:, j] * a['staff_ot'][k]
    for k in range(len(a['room_open'])):
        member = assigned_room == k
        if member.any():
            valid &= bool(np.all(room_ot[:, k] >= ends[:, member].max(axis=1) - d['room_end'] - tol))
        idle = d['room_end'] * sol['room_active'][k] - a['duration'][:, member].sum(axis=1) + room_ot[:, k]
        loss += np.maximum(0., idle) * a['room_idle'][k] + room_ot[:, k] * a['room_ot'][k]
    tau = float(sol['tau'][0])
    excess = sol['excess']
    valid &= bool(np.all(excess >= -tol) and np.all(excess >= loss - tau - tol))
    objective = (sol['room_active'] @ a['room_open'] + sol['staff_active'] @ a['staff_open'][a['on_call']]
                 + tau + excess.mean() / (1. - d['gamma']))
    return dict(passed=bool(valid and np.isfinite(objective)), objective=float(objective))
