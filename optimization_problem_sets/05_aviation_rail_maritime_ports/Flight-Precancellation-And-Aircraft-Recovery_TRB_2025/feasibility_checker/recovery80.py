"""P0080 registered large-instance feasibility checks."""

import numpy as np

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
