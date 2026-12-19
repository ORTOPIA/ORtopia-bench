"""Paper 42 location selection and service-interval construction on the released instance family."""
from fractions import Fraction


def need(condition, message):
    if not condition:
        raise ValueError(message)


def number(value):
    need(type(value) in (int, Fraction), 'expected finite JSON number')
    return Fraction(value)


def table(value, indices):
    need(isinstance(value, dict) and set(value) == {str(i) for i in indices}, 'indexed table has different keys')
    return {i: value[str(i)] for i in indices}


def ordinals(values, limit):
    need(isinstance(values, list) and 1 <= len(values) <= limit, 'index count outside solver family')
    need(all(type(i) is int and i == k for k, i in enumerate(values, 1)), 'expected consecutive ordinal IDs')
    return values


def coordinate(pair):
    need(isinstance(pair, list) and len(pair) == 2 and number(pair[1]) == 0, 'coordinates must lie on the x axis')
    return number(pair[0])


def window(obj):
    need(set(obj) == {'E', 'L'}, 'interval requires E and L')
    a, b = number(obj['E']), number(obj['L'])
    need(a <= b, 'reversed interval')
    return a, b


def intersect(left, right):
    a, b = max(left[0], right[0]), min(left[1], right[1])
    return (a, b) if a <= b else ()


def upstream(case, customers, fleet):
    ks = table(case['sets']['K'], customers)
    coordinates = table(case['customer_coordinates'], customers)
    customer_windows = table(case['customer_windows'], customers)
    walking = table(case['walking_range'], customers)
    radii = table(case['service_radius'], fleet)
    need(all(number(x) == 1 for x in radii.values()), 'family uses radius one')
    pos, times = {}, {}
    for n in customers:
        need(ks[n] == [1] and type(ks[n][0]) is int, 'family requires one stop per customer')
        need(number(walking[n]) == 1, 'family uses walking range one')
        pos[n] = coordinate(table(coordinates[n], [1])[1])
        times[n] = window(table(customer_windows[n], [1])[1])
    need(len(set(times.values())) == 1, 'family requires identical customer windows')
    contract = case['distance_contract']
    need(contract['evaluator'] == 'euclidean2_v1' and contract['coordinate_unit'] == contract['distance_unit'] == 'km', 'distance contract outside family')
    depot = coordinate(contract['depot_xy'])
    ordered = sorted(customers, key=lambda n: (pos[n], n))
    groups = []
    for n in ordered:
        if not groups or pos[n] - pos[groups[-1][-1]] > 2:
            groups.append([])
        groups[-1].append(n)
    p = len(groups)
    need(p <= 8, 'solver supports at most eight parking groups')
    spaces = list(range(1, p + 1))
    nodes = [0] + spaces
    centre = {i: sum(pos[n] for n in group) / len(group) for i, group in zip(spaces, groups)}
    walking_dist = {i: {n: {1: abs(centre[i] - pos[n])} for n in customers} for i in spaces}
    label, group_trace = {}, []
    for i, group in zip(spaces, groups):
        for n in group:
            dist = walking_dist[i][n][1]
            need(dist <= 1 and all(dist ** 2 < walking_dist[j][n][1] ** 2 for j in spaces if i != j), 'centroid pairing outside proved family')
            label[n] = {1: i}
        group_trace.append({'i': i, 'customer_ids': group, 'mean_denominator': len(group),
                            'sum_x': sum(pos[n] for n in group), 'mean_x': centre[i],
                            'distance_comparisons': len(group) * (p - 1)})
    reps = [group[0] for group in groups]
    gaps = [pos[b] - pos[a] for a, b in zip(reps, reps[1:])]
    need(all(g > 2 for g in gaps), 'separation certificate failed')
    node_x = {0: depot, **centre}
    distance = [[abs(node_x[i] - node_x[j]) for j in nodes] for i in nodes]
    available = table(case['parking_windows'], spaces)
    service = table(case['service_time'], spaces)
    demands = table(case['derived']['task_demand'], spaces)
    s, q, windows = [None], [None], [None]
    prime, opt, task_windows, records, task_trace = {}, {}, {}, [], []
    for i in spaces:
        parking = window(available[i])
        leaves = {intersect(parking, times[n]) for n in customers}
        need(leaves == {parking}, 'equation (15) outside singleton family')
        prime[i] = sorted(leaves)
        low, high = times[customers[0]]
        reduced = set()
        for n in customers:
            low, high = min(low, times[n][0]), max(high, times[n][1])
            for leaf in leaves:
                reduced.add(intersect((low, high), leaf))
        length = number(service[i])
        need(reduced == {parking} and length > 0 and parking[1] - parking[0] == length, 'reduced span must equal one positive service time')
        opt[i] = sorted(reduced)
        s.append(length)
        windows.append(parking)
        q.append(number(table(demands[i], [1])[1]))
        need(q[i] >= 0, 'negative demand outside family')
        task_windows[i] = {1: {'e': parking[0], 'l': parking[1]}}
        for m in fleet:
            records.append({'i': i, 'm': m, 'a': 1, 'tuple': [q[i], m, i, parking]})
        task_trace.append({'i': i, 'indexed_intersections_15': len(customers), 'prefix_intersections_16': len(customers),
                           'full_count': 1, 'reduced_count': 1, 'width': length})
    derived = {'P': p, 'I': spaces, 'V': nodes, 'intrinsic_centres': centre,
               'g': {i: [centre[i], 0] for i in spaces}, 'b': label,
               'customer_parking_distance': walking_dist,
               'distance': {i: dict(zip(nodes, distance[i])) for i in nodes},
               'U_prime': prime, 'U_opt': opt, 'U_i': {i: [1] for i in spaces}, 'U': [[1] for i in spaces],
               'task_windows': task_windows, 'task_demand': {i: {1: q[i]} for i in spaces}, 'O': records}
    certificate = {'minimum_P_lower_bound': len(reps), 'minimum_P_attained': p, 'representative_customers': reps,
                   'successive_representative_gaps': gaps, 'group_trace': group_trace, 'interval_trace': task_trace}
    return derived, certificate, s, q, windows, distance
