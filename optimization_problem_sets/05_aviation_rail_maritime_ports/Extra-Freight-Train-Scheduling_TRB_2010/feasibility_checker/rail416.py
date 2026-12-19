"""P0416 registered large-instance feasibility checks."""

import numpy as np

def schedule_clear(a, visits):
    by_edge = {}
    for edge, minute, direction in visits:
        by_edge.setdefault(int(edge), []).append((int(minute), int(direction)))
    for edge, events in by_edge.items():
        latest = {}
        for minute, direction in sorted(events):
            if direction in latest and minute-latest[direction]<max(a['arrival_gap'][edge], a['departure_gap'][edge]): return False
            if 1-direction in latest and minute-latest[1-direction]<a['travel'][edge]+a['opposing_gap'][edge]: return False
            latest[direction] = minute
    return True

def verify(d, a, s):
    y = s['selected'].astype('i4'); depart = s['departure'].astype('i4'); delta = s['deviation']
    n = len(a['target']); track = a['track'].reshape(2*n, 3); run = a['travel'][track]
    target = np.repeat(a['target'], 2); flex = np.repeat(a['flex'], 2)
    dwell = np.diff(depart, axis=1) - run[:,:2]*y[:,None]
    extra = dwell - a['dwell'].reshape(-1, 2)*y[:,None]
    shift = np.abs(depart[:,0]-target*y)
    ok = (np.all((y==0)|(y==1)) and np.all(y.reshape(n, 2).sum(axis=1)<=1) and np.all((delta>=shift)&(delta<=flex*y))
          and np.all(extra>=0) and np.all(extra<=a['extra'].reshape(-1, 2)*y[:,None]) and np.all(depart>=0)
          and np.all(depart+run*y[:,None]<=d['horizon']*y[:,None]))
    ids = np.flatnonzero(y)
    visits = list(zip(a['passenger_edge'], a['passenger_time'], a['passenger_east']))
    for i in ids:
        visits.extend(zip(track[i], depart[i], [a['east'][i//2]]*3))
    ok = ok and schedule_clear(a, visits)
    excess = run.sum(axis=1)-run.sum(axis=1).reshape(n, 2).min(axis=1).repeat(2)
    income = ((a['profit'].repeat(2)-excess*a['route_price'].repeat(2))@y
              - a['wait_price'].repeat(2)@extra.sum(axis=1))
    return dict(passed=bool(ok), objective=float(income-a['shift_price'].repeat(2)@delta),
                exact_schedule_profit=float(income-a['shift_price'].repeat(2)@shift), scheduled_trains=len(ids))
