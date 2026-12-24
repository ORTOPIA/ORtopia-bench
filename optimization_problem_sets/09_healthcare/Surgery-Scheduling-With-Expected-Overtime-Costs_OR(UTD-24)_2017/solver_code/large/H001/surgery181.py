"""Finite-sample stochastic surgery scheduling with shared assignments and sequence."""
from itertools import combinations

import numpy as np
from scipy import sparse
from core import csc_model




def conflicts(a):
    staff, room = a['staff'], a['room']
    return [(i, j) for i, j in combinations(range(len(staff)), 2)
            if np.intersect1d(staff[i], staff[j]).size
            or np.intersect1d(room[i], room[j]).size]


def structure(d, a):
    staff, room, duration = a['staff'], a['room'], a['duration']
    connected = {0}
    pairs = conflicts(a)
    for _ in range(len(staff)):
        for i, j in pairs:
            if i in connected or j in connected:
                connected.update((i, j))
    return dict(multiple_staff_and_room_choices=bool(np.all(np.diff(staff, axis=1) != 0)
                    and np.all(np.diff(room, axis=1) != 0)),
                shared_assignment_and_sequence_graph=bool(len(connected) == len(staff)
                    and np.all(np.bincount(staff.ravel()) >= 2)
                    and np.all(np.bincount(room.ravel()) >= 1)),
                regular_and_on_call_choices=bool(np.any(a['on_call'][staff] != a['on_call'][staff][:, :1])),
                every_surgery_has_sample_risk=bool(np.linalg.matrix_rank(duration) == len(staff)
                    and np.unique(duration[:, 0]).size == len(duration)),
                peak_day_forces_room_overtime=bool(duration.sum(axis=1).max() > len(a['room_open']) * d['room_end']),
                shifts_and_costs_differ=bool(np.ptp(a['shift_start']) > 0 and np.ptp(a['room_ot']) > 0))


def assemble(first_rows, shared_rows, recourse_rows, samples, nfirst, nrecourse):
    """Build the block-angular CSC without duplicating a full scenario matrix."""
    def template(rows, width):
        ri, ci, val = [], [], []
        for i, row in enumerate(rows):
            for j, x in row:
                ri.append(i)
                ci.append(j)
                val.append(x)
        return sparse.csc_matrix((val, (ri, ci)), shape=(len(rows), width))

    first = template(first_rows, nfirst)
    shared = template(shared_rows, nfirst)
    local = template(recourse_rows, nrecourse)
    n0, block = first.shape[0], local.shape[0]
    widths = np.r_[np.diff(first.indptr) + samples * np.diff(shared.indptr),
                   np.tile(np.diff(local.indptr), samples)]
    ptr = np.empty(widths.size + 1, dtype='i4')
    ptr[0] = 0
    np.cumsum(widths, out=ptr[1:])
    indices = np.empty(ptr[-1], dtype='i4')
    values = np.empty(ptr[-1], dtype=float)
    offsets = n0 + np.arange(samples, dtype='i4')[:, None] * block
    for col in range(nfirst):
        start = ptr[col]
        f = slice(first.indptr[col], first.indptr[col + 1])
        end = start + f.stop - f.start
        indices[start:end], values[start:end] = first.indices[f], first.data[f]
        s = slice(shared.indptr[col], shared.indptr[col + 1])
        if s.start != s.stop:
            last = ptr[col + 1]
            indices[end:last] = (offsets + shared.indices[s]).ravel()
            values[end:last].reshape(samples, -1)[:] = shared.data[s]
    for i in range(0, samples, 512):
        end = min(i + 512, samples)
        chunk = slice(ptr[nfirst + i * nrecourse], ptr[nfirst + end * nrecourse])
        indices[chunk] = (offsets[i:end] + local.indices).ravel()
        values[chunk].reshape(end - i, -1)[:] = local.data
    return sparse.csc_matrix((values, indices, ptr),
                             shape=(n0 + block * samples, widths.size), copy=False)


def build(env, d, a):
    staff, room, duration, call = a['staff'], a['room'], a['duration'], a['on_call']
    samples, count = duration.shape
    regular = np.flatnonzero(~call)
    calls = np.flatnonzero(call)
    rooms = len(a['room_open'])
    big = float(np.max(a['shift_start']) + np.max(duration.sum(axis=1)) + 1.)
    pos = 0
    def allocate(shape):
        nonlocal pos
        size = int(np.prod(shape))
        pos += size
        return np.arange(pos - size, pos).reshape(shape)

    x, z = allocate(staff.shape), allocate(room.shape)
    y, v = allocate((len(calls),)), allocate((rooms,))
    pairs = conflicts(a)
    u = allocate((len(pairs), 2))
    nfirst = pos
    first, fsign, frhs = [], [], []
    def fixed(terms, sign, value):
        first.append(terms)
        fsign.append(sign)
        frhs.append(value)

    for i in range(count):
        fixed([(k, 1.) for k in x[i]], b'=', 1.)
        fixed([(k, 1.) for k in z[i]], b'=', 1.)
        for j, r in enumerate(room[i]):
            fixed([(z[i, j], 1.), (v[r], -1.)], b'<', 0.)
        for j, k in enumerate(staff[i]):
            if call[k]:
                fixed([(x[i, j], 1.), (y[np.searchsorted(calls, k)], -1.)], b'<', 0.)
    for t, (i, j) in enumerate(pairs):
        forward, reverse = u[t]
        fixed([(forward, 1.), (reverse, 1.)], b'<', 1.)
        # A shared assigned resource requires one common direction. Resource-
        # specific alpha/beta equal that direction iff both cases use it.
        for choices, assignment in ((staff, x), (room, z)):
            for k in np.intersect1d(choices[i], choices[j]):
                ci = assignment[i, np.flatnonzero(choices[i] == k)[0]]
                cj = assignment[j, np.flatnonzero(choices[j] == k)[0]]
                fixed([(ci, 1.), (cj, 1.), (forward, -1.), (reverse, -1.)], b'<', 1.)

    start = np.arange(count)
    staff_over = count + np.arange(len(regular))
    room_over = count + len(regular) + np.arange(rooms)
    nrecourse = count + len(regular) + rooms
    shared, recourse, offsets, duration_index = [], [], [], []
    def scenario(common, local, offset, i=-1):
        shared.append(common)
        recourse.append(local)
        offsets.append(offset)
        duration_index.append(i)

    for i in range(count):
        # With no waiting penalty or coupling between planned starts, each s_i
        # may take its assigned shift start without affecting any other row.
        scenario([(x[i, j], -a['shift_start'][k]) for j, k in enumerate(staff[i])],
                 [(start[i], 1.)], 0.)
        for j, r in enumerate(room[i]):
            scenario([(z[i, j], -big)], [(room_over[r], 1.), (start[i], -1.)],
                     -big - d['room_end'], i)
        for j, k in enumerate(staff[i]):
            if not call[k]:
                scenario([(x[i, j], -big)], [(staff_over[np.searchsorted(regular, k)], 1.),
                         (start[i], -1.)], -big - a['shift_end'][k], i)
    for t, (i, j) in enumerate(pairs):
        for left, right, orientation in ((i, j, 0), (j, i, 1)):
            scenario([(u[t, orientation], -big)], [(start[right], 1.), (start[left], -1.)],
                     -big, left)
    # Positive durations enforce acyclicity. Transitive closure gives the
    # original full precedence matrix, and every path implies its endpoint
    # timing row. Bounding each completion by big is exact for earliest starts
    # (all surgeries run serially after the latest shift start in the worst case).
    matrix = assemble(first, shared, recourse, samples, nfirst, nrecourse)
    idx = np.asarray(duration_index)
    rhs = np.broadcast_to(offsets, (samples, len(offsets))).copy()
    used = idx >= 0
    rhs[:, used] += duration[:, idx[used]]
    cost = np.zeros(matrix.shape[1])
    cost[v], cost[y] = a['room_open'], a['staff_open'][calls]
    recurrent_cost = cost[nfirst:].reshape(samples, nrecourse)
    recurrent_cost[:, room_over] = a['room_ot'] / samples
    recurrent_cost[:, staff_over] = a['staff_ot'][regular] / samples
    upper = np.full_like(cost, np.inf)
    upper[:nfirst] = 1.
    upper[nfirst:].reshape(samples, nrecourse)[:, :count] = big - duration
    types = np.full(len(cost), b'C')
    types[:nfirst] = b'B'
    signs = np.full(matrix.shape[0], b'>')
    signs[:len(first)] = fsign
    model = csc_model(env, matrix, cost, signs, np.r_[frhs, rhs.ravel()], types, ub=upper)
    model.Params.Method = 1
    model.Params.NodeMethod = 1

    def read(raw):
        rec = raw[nfirst:].reshape(samples, nrecourse)
        return dict(staff_choice=raw[x], room_choice=raw[z], staff_active=raw[y],
                    room_active=raw[v], directions=raw[u], start=rec[:, :count],
                    staff_over=rec[:, staff_over], room_over=rec[:, room_over])
    return model, None, read


def verify(d, a, s):
    tol = 2e-5
    decisions = [s[k] for k in ('staff_choice', 'room_choice', 'staff_active', 'room_active', 'directions')]
    valid = all(np.all(np.isfinite(m)) and np.all(np.abs(m - np.rint(m)) <= tol)
                and np.min(m) >= -tol and np.max(m) <= 1 + tol for m in decisions)
    x, z, y, v, u = [np.rint(m).astype(int) for m in decisions]
    valid &= bool(np.all(x.sum(axis=1) == 1) and np.all(z.sum(axis=1) == 1))
    count = len(x)
    anesth = a['staff'][np.arange(count), x.argmax(axis=1)]
    room = a['room'][np.arange(count), z.argmax(axis=1)]
    regular, calls = np.flatnonzero(~a['on_call']), np.flatnonzero(a['on_call'])
    active = ~a['on_call'].copy()
    active[calls] = y.astype(bool)
    begin, staff_ot, room_ot = s['start'], s['staff_over'], s['room_over']
    finish = begin + a['duration']
    valid &= bool(np.all(active[anesth]) and np.all(v[room] == 1) and
                  np.all(begin >= a['shift_start'][anesth] - tol) and
                  np.all(staff_ot >= -tol) and np.all(room_ot >= -tol))
    # Reconstruct a full precedence closure, independently validating all of
    # its original scenario rows, even for pairs with disjoint eligibility.
    precedes = np.zeros((count, count), dtype=bool)
    for t, (i, j) in enumerate(conflicts(a)):
        directions = u[t].sum()
        valid &= directions <= 1 and (anesth[i] != anesth[j] and room[i] != room[j] or directions == 1)
        precedes[i, j], precedes[j, i] = u[t]
    for i in range(count):
        precedes |= precedes[:, [i]] & precedes[[i], :]
    valid &= not np.any(precedes.diagonal())
    for i, j in zip(*np.nonzero(precedes)):
        valid &= bool(np.all(begin[:, j] >= finish[:, i] - tol))
    big = a['shift_start'].max() + a['duration'].sum(axis=1).max() + 1.
    valid &= bool(np.all(finish <= big + tol))
    for i in range(count):
        if not a['on_call'][anesth[i]]:
            valid &= bool(np.all(staff_ot[:, np.searchsorted(regular, anesth[i])] >=
                                finish[:, i] - a['shift_end'][anesth[i]] - tol))
        valid &= bool(np.all(room_ot[:, room[i]] >= finish[:, i] - d['room_end'] - tol))
    objective = (v @ a['room_open'] + y @ a['staff_open'][calls]
                 + staff_ot.mean(axis=0) @ a['staff_ot'][regular]
                 + room_ot.mean(axis=0) @ a['room_ot'])
    return dict(passed=bool(valid and np.isfinite(objective)), objective=float(objective))
