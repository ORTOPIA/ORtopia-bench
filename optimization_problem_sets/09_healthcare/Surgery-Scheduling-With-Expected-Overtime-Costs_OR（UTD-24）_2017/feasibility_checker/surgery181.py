"""P0181 registered large-instance feasibility checks."""

from itertools import combinations
import numpy as np

def conflicts(a):
    staff, room = a['staff'], a['room']
    return [(i, j) for i, j in combinations(range(len(staff)), 2)
            if np.intersect1d(staff[i], staff[j]).size
            or np.intersect1d(room[i], room[j]).size]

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
