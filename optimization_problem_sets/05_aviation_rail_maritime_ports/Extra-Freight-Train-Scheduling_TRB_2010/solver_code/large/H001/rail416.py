"""Minute-level single-track freight scheduling between two banks of terminals."""
import numpy as np
from scipy import sparse
from core import csc_model




def conflict_pairs(d, a):
    track = a['track'].reshape(-1, 3)
    direction = np.repeat(a['east'], 6)
    run = a['travel'][track]
    minimum = run[:, :-1] + a['dwell'].reshape(-1, 2)
    maximum = minimum + a['extra'].reshape(-1, 2)
    low = np.maximum(a['target']-a['flex'], 0).repeat(2)[:, None] + np.column_stack((np.zeros(len(track), int), minimum.cumsum(axis=1)))
    high = np.minimum(a['target']+a['flex'], d['horizon']).repeat(2)[:, None] + np.column_stack((np.zeros(len(track), int), maximum.cumsum(axis=1)))
    high = np.minimum(high, d['horizon']-run)
    low, high = low.ravel(), high.ravel()
    freight, passenger = [], []
    for edge in np.unique(track):
        visit = np.flatnonzero(track.ravel()==edge)
        fixed = np.flatnonzero(a['passenger_edge']==edge)
        same = max(a['departure_gap'][edge], a['arrival_gap'][edge])
        opposite = a['travel'][edge]+a['opposing_gap'][edge]
        for offset in range(0, len(visit), 128):
            i = visit[offset:offset+128, None]
            sep = np.where(direction[i]==direction[visit], same, opposite)
            mask = ((i<visit) & (i//6!=visit//6) & (high[i]+sep>low[visit]) & (high[visit]+sep>low[i]))
            row, col = np.nonzero(mask)
            if len(row):
                freight.append(np.column_stack((i[row, 0], visit[col], sep[row, col])).astype('i4'))
        if len(fixed):
            sep = np.where(direction[visit, None]==a['passenger_east'][fixed], same, opposite)
            p = a['passenger_time'][fixed]
            row, col = np.nonzero((high[visit, None]+sep>p) & (p+sep>low[visit, None]))
            if len(row):
                passenger.append(np.column_stack((visit[row], p[col], sep[row, col])).astype('i4'))
    empty = np.empty((0, 3), dtype='i4')
    return np.vstack(freight) if freight else empty, np.vstack(passenger) if passenger else empty


def structure(d, a):
    track = a['track']; same_start = np.stack((track[:, 0, 0], track[:, 1, 0], a['east'], a['target']), axis=1)
    _, mult = np.unique(same_start, axis=0, return_counts=True)
    running = a['travel'][track].sum(axis=2)
    passengers = schedule_clear(a, list(zip(a['passenger_edge'], a['passenger_time'], a['passenger_east'])))
    return dict(two_routes_per_request=bool(np.all(np.any(track[:, 0]!=track[:, 1], axis=1))),
                conflicting_ideal_departures=bool(mult.max()>2), both_directions=bool(len(np.unique(a['east']))==2),
                unequal_route_durations=bool(np.any(running[:, 0]!=running[:, 1])),
                flexible_dwell_and_departure=bool(np.min(a['extra'])>0 and np.min(a['flex'])>0),
                distinct_revenues=bool(np.ptp(a['profit'])>0), valid_fixed_passenger_timetable=bool(passengers))


def build(env, d, a):
    n = len(a['target']); routes = 2*n; horizon = d['horizon']
    track = a['track'].reshape(routes, 3); run = a['travel'][track]
    dwell = a['dwell'].reshape(routes, 2); extra = a['extra'].reshape(routes, 2)
    ff, fp = conflict_pairs(d, a)
    order = 5*routes
    size = order+len(ff)+len(fp)
    y = np.arange(routes, dtype='i4')
    depart = (routes+np.arange(3*routes, dtype='i4')).reshape(routes, 3)
    deviation = 4*routes+y
    matrices, bounds = [], []
    def rows(columns, coefficients, limit):
        # Each group has a fixed number of nonzeros per row.
        length = len(columns[0])
        if not length: return
        indices = np.column_stack(columns).astype('i4', copy=False).ravel()
        values = np.column_stack([np.broadcast_to(c, (length,)) for c in coefficients]).ravel()
        ptr = np.arange(length+1, dtype='i4')*len(columns)
        matrices.append(sparse.csr_matrix((values, indices, ptr), shape=(length, size)))
        bounds.append(np.broadcast_to(limit, (length,)))
    rows([y[::2], y[1::2]], [1, 1], 1)
    t = a['target'].repeat(2); flex = a['flex'].repeat(2)
    rows([depart[:,0], y], [1, -np.minimum(t+flex, horizon)], 0)
    rows([depart[:,0], y], [-1, np.maximum(t-flex, 0)], 0)
    rows([deviation, y], [1, -flex], 0)
    rows([depart[:,0], y, deviation], [1, -t, -1], 0)
    rows([depart[:,0], y, deviation], [-1, t, -1], 0)
    rows([depart[:,2], y], [1, run[:,2]-horizon], 0)
    for leg in (0, 1):
        mn = run[:,leg]+dwell[:,leg]
        rows([depart[:,leg+1], depart[:,leg], y], [1, -1, -mn-extra[:,leg]], 0)
        rows([depart[:,leg+1], depart[:,leg], y], [-1, 1, mn], 0)
    big = horizon+int(a['travel'].max())+int(max(a['opposing_gap'].max(),a['arrival_gap'].max(),a['departure_gap'].max()))
    i, j, sep = ff.T; b = order+np.arange(len(ff), dtype='i4')
    flat = depart.ravel()
    rows([flat[i],flat[j],y[i//3],y[j//3],b], [1,-1,big,big,big], 3*big-sep)
    rows([flat[j],flat[i],y[i//3],y[j//3],b], [1,-1,big,big,-big], 2*big-sep)
    i, when, sep = fp.T; b = order+len(ff)+np.arange(len(fp), dtype='i4')
    rows([flat[i],y[i//3],b], [1,big,big], when+2*big-sep)
    rows([flat[i],y[i//3],b], [-1,big,-big], big-sep-when)
    cost = np.zeros(size); wait = a['wait_price'].repeat(2)
    excess = run.sum(axis=1) - run.sum(axis=1).reshape(n, 2).min(axis=1).repeat(2)
    cost[y] = a['profit'].repeat(2) - a['route_price'].repeat(2)*excess + wait*(run[:,:2]+dwell).sum(axis=1)
    cost[depart[:,0]] = wait; cost[depart[:,2]] = -wait; cost[deviation] = -a['shift_price'].repeat(2)
    types = np.full(size, b'B'); types[routes:order] = b'I'
    ub = np.ones(size); ub[routes:order] = horizon
    mat = sparse.vstack(matrices, format='csr')
    model = csc_model(env, mat, cost, np.full(mat.shape[0], b'<'), np.concatenate(bounds), types, ub=ub, maximize=True)
    model.Params.Method = 1
    def reader(x):
        value = np.rint(x[:order])
        if np.max(np.abs(x[:order]-value))>1.1e-5: raise ValueError('Fractional timetable')
        return dict(selected=value[y].astype('i1'), departure=value[depart].astype('i2'), deviation=value[deviation].astype('i2'))
    return model, None, reader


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
