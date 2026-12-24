"""Two-stage flight precancellation and recovery, with complete physical route sets."""
import numpy as np
from scipy import sparse
from core import csc_model


def slot_codes(a, flight, delay):
    start = a['depart'][flight] + delay
    end = start + a['duration'][flight]
    # An airport's interval counts every departure and arrival within it.
    return (int(a['origin'][flight] * 100 + start // 10),
            int(a['destination'][flight] * 100 + end // 10))




def routes(d, a, profile):
    """DFS of all chronological flight-copy sequences, including the idle route."""
    planes = len(a['home'])
    schedules = []
    for plane in range(planes):
        options = [[] for _ in a['needed']]
        for flight in np.flatnonzero(a['allowed'][plane]):
            for copy, dt in enumerate(a['delay']):
                start = a['depart'][flight] + dt
                end = start + a['duration'][flight]
                if end <= d['horizon']:
                    options[a['origin'][flight]].append((int(start), int(end), int(flight), copy))
        choices = []
        def extend(base, earliest, legs, chosen):
            choices.append((base, tuple(legs)))
            for start, end, flight, copy in options[base]:
                if start >= earliest and flight not in chosen:
                    extend(a['destination'][flight], end + a['turn'][plane],
                           legs + [(flight, copy)], chosen | {flight})
        extend(a['home'][plane], a['ready'][profile, plane], [], set())
        schedules.append(choices)
    return schedules


def structure(d, a):
    base = routes(d, a, 0)
    alts = [set(f for _, legs in choices for f, _ in legs) for choices in base]
    profile_changes = any(len(choices) != len(base[plane])
                          for plane, choices in enumerate(routes(d, a, 1)))
    return dict(shared_flight_decisions=bool(len(a['depart']) >= 6 and (len(a['profile']) < 100 or len(a['depart']) >= 25)),
                aircraft_compete_for_flights=bool(any(alts[i] & alts[j] for i in range(len(alts)) for j in range(i))),
                real_multileg_routes=bool(any(len(legs) >= 2 for choices in base for _, legs in choices)),
                alternate_timing_copies=bool(any(copy > 0 for choices in base for _, legs in choices for _, copy in legs)),
                competing_airport_windows=bool(len(a['slots']) >= 2 and np.any(np.ptp(a['cap'], axis=0) > 0)),
                changing_aircraft_availability=bool(profile_changes and len(np.unique(a['profile'])) == len(a['ready'])),
                alternative_end_bases=bool(all(len(set(end for end, _ in choices)) >= 2 for choices in base)),
                distinct_cost_and_capacity_scenarios=bool(np.unique(a['realtime'][:, 0]).size == len(a['profile'])
                    and np.all(a['realtime'] > a['advance_cost'])))


def block(d, a, p):
    choices = routes(d, a, p)
    nf, na, nb, nq = len(a['depart']), len(a['home']), len(a['needed']), len(a['slots'])
    slotmap = {h: k for k, h in enumerate(a['slots'])}
    row = []
    col = []
    val = []
    costs = []
    def add(i, j, value=1):
        row.append(i)
        col.append(j)
        val.append(value)
    starts = [nf]
    for f in range(nf):
        add(f, f)
    for j, menu in enumerate(choices):
        for end, legs in menu:
            v = nf + len(costs)
            add(nf + j, v)
            add(nf + na + nq + end, v)
            cost = 0.
            for f, copy in legs:
                add(f, v)
                dt = a['delay'][copy]
                cost += a['swap'][j, f] + a['delay_rate'][f] * dt
                for h in slot_codes(a, f, dt):
                    if h in slotmap:
                        add(nf + na + slotmap[h], v)
            costs.append(cost)
        starts.append(nf + len(costs))
    last = starts[-1]
    for j in range(nb):
        add(nf + na + nq + j, last + j)
    mat = sparse.coo_matrix((val, (row, col)), shape=(nf + na + nq + nb, last + nb), dtype=float).tocsc()
    mat.sum_duplicates()
    return mat, np.array(costs), starts


def build(env, d, a):
    ns, nf = a['realtime'].shape
    na, nq, nb = len(a['home']), len(a['slots']), len(a['needed'])
    nr = nf + na + nq + nb
    prob = a['weights'] / a['weights'].sum()
    profiles = a['profile']
    templates, targets = [], []
    widths = [np.full(nf, ns, dtype='i4')]
    pos = nf
    for p in range(len(a['ready'])):
        where = np.flatnonzero(profiles == p)
        n = len(where)
        mat, costs, offsets = block(d, a, p)
        w = mat.shape[1]
        templates.append((mat, costs))
        widths.append(np.tile(np.diff(mat.indptr), n))
        targets.append((where, pos, w, offsets))
        pos += n * w
    # Write scenario columns directly to their permanent CSC slices, avoiding
    # copies of the complete route incidence matrix during block assembly.
    pointers = np.empty(pos + 1, dtype='i4')
    pointers[0] = 0
    np.cumsum(np.concatenate(widths), out=pointers[1:])
    del widths
    indices = np.empty(pointers[-1], dtype='i4')
    coeffs = np.empty(pointers[-1], dtype=float)
    starts = np.arange(ns, dtype='i4') * nr
    for f in range(nf):
        section = slice(pointers[f], pointers[f + 1])
        indices[section] = starts + f
        coeffs[section] = 1.
    first_scenario = 0
    cost = np.empty(pos)
    cost[:nf] = a['advance_cost']
    types = np.full(pos, b'B')
    upper = np.ones(pos)
    rr = np.ones((ns, nr))
    for (where, start, w, offsets), (mat, costs) in zip(targets, templates):
        n = len(where)
        for i in range(0, n, 256):
            j = min(i + 256, n)
            section = slice(pointers[start + i*w], pointers[start + j*w])
            indices[section] = (starts[first_scenario+i:first_scenario+j, None] + mat.indices).ravel()
            coeffs[section].reshape(j - i, -1)[:] = mat.data
        section = slice(start, start + n*w)
        baseobj = cost[section].reshape(n, w)
        baseobj[:, :nf] = a['realtime'][where]
        baseobj[:, nf:offsets[-1]] = costs
        baseobj[:, offsets[-1]:] = a['base_cost']
        baseobj *= prob[where, None]
        types[section].reshape(n, w)[:, offsets[-1]:] = b'I'
        upper[section].reshape(n, w)[:, offsets[-1]:] = a['needed']
        rr[first_scenario:first_scenario+n, nf + na:nf + na + nq] = a['cap'][where]
        rr[first_scenario:first_scenario+n, nf + na + nq:] = a['needed']
        first_scenario += n
    mat = sparse.csc_matrix((coeffs, indices, pointers), shape=(ns*nr, pos), copy=False)
    signs = np.tile(np.r_[np.full(nf, b'='), np.full(na + nq, b'<'), np.full(nb, b'>')], ns)
    model = csc_model(env, mat, cost, signs, rr.ravel(), types, ub=upper)
    model.Params.Method = 1
    model.Params.NodeMethod = 1

    def read(raw):
        chosen = np.full((ns, na), -1, dtype='i4')
        shortage = np.zeros((ns, nb), dtype='i4')
        realtime = np.zeros((ns, nf), dtype='i1')
        for where, start, w, offsets in targets:
            values = raw[start:start + len(where) * w].reshape(len(where), w)
            if np.max(np.abs(values - np.rint(values))) > 1.1e-5:
                raise ValueError('Nonintegral native recovery decision')
            realtime[where] = np.rint(values[:, :nf]).astype('i1')
            shortage[where] = np.rint(values[:, offsets[-1]:]).astype('i4')
            for j, (lo, hi) in enumerate(zip(offsets, offsets[1:])):
                picks = values[:, lo:hi] > .5
                if np.any(picks.sum(axis=1) > 1):
                    raise ValueError('Multiple routes for one aircraft')
                chosen[where, j] = np.where(picks.any(axis=1), picks.argmax(axis=1), -1)
        return dict(advance=raw[:nf], route=chosen, realtime=realtime, shortage=shortage)
    return model, None, read


def verify(d, a, s):
    ns, nf = a['realtime'].shape
    na, nq, nb = len(a['home']), len(a['slots']), len(a['needed'])
    x, cancel, gap, ids = s['advance'], s['realtime'], s['shortage'], s['route']
    if not all(np.all(np.isfinite(v)) and np.all(np.abs(v - np.rint(v)) <= 1.1e-5)
               for v in (x, cancel, gap, ids)):
        return dict(passed=False, objective=0.)
    x = np.rint(x).astype('i1')
    ok = bool(np.all((x == 0) | (x == 1)) and np.all((cancel == 0) | (cancel == 1))
              and np.all(gap >= 0) and np.all(ids >= -1))
    slotmap = {h: k for k, h in enumerate(a['slots'])}
    cost = (cancel * a['realtime']).sum(axis=1) + gap @ a['base_cost']
    for p in range(len(a['ready'])):
        group = np.flatnonzero(a['profile'] == p)
        served = np.zeros((len(group), nf), dtype='i2')
        moves = np.zeros((len(group), nq), dtype='i2')
        bases = np.zeros((len(group), nb), dtype='i2')
        for j, menu in enumerate(routes(d, a, p)):
            labels = ids[group, j]
            if np.any(labels >= len(menu)):
                return dict(passed=False, objective=0.)
            for label in np.unique(labels[labels >= 0]):
                loc = np.flatnonzero(labels == label)
                stop, legs = menu[label]
                port, ready = a['home'][j], a['ready'][p, j]
                used = set()
                factor = 0.
                for f, copy in legs:
                    dt = a['delay'][copy]
                    dep = a['depart'][f] + dt
                    arr = dep + a['duration'][f]
                    ok &= bool(a['allowed'][j, f] and port == a['origin'][f] and ready <= dep
                               and arr <= d['horizon'] and f not in used)
                    used.add(f)
                    served[loc, f] += 1
                    factor += a['swap'][j, f] + a['delay_rate'][f] * dt
                    for h in (int(port * 100 + dep // 10), int(a['destination'][f] * 100 + arr // 10)):
                        if h in slotmap:
                            moves[loc, slotmap[h]] += 1
                    port, ready = a['destination'][f], arr + a['turn'][j]
                ok &= port == stop
                bases[loc, port] += 1
                cost[group[loc]] += factor
        ok &= bool(np.all(x + cancel[group] + served == 1) and np.all(moves <= a['cap'][group])
                   and np.all(bases + gap[group] >= a['needed']))
    objective = float(x @ a['advance_cost'] + a['weights'] @ cost / a['weights'].sum())
    return dict(passed=bool(ok), objective=objective)
