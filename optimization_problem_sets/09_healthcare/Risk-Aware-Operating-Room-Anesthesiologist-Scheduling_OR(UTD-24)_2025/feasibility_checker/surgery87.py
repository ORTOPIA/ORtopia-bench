"""P0087 registered large-instance feasibility checks."""

import numpy as np
import surgery181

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
