from itertools import permutations
from math import fsum
from typing import NamedTuple


class _Route(NamedTuple):
    stops: tuple
    end_time: int
    road_cost: int


def _return_label(data):
    occupied = {data['depot'], *(order['node'] for order in data['orders'].values())}
    remaining_nodes = set(data['travel_time']) - occupied
    if len(remaining_nodes) != 1:
        raise ValueError('Expected one separate return label in the instance matrix')
    return remaining_nodes.pop()


def _route_catalogs(data):
    """Local zero-based IDs: direct first where available, then feasible
    sequences by length and input order (ordered permutations of order IDs).
    """
    orders = tuple(data['orders'])
    order_data = data['orders']
    travel = data['travel_time']
    depot = data['depot']
    return_node = _return_label(data)
    catalogs = {}
    for is_shared, group in ((True, 'shared'), (False, 'dedicated')):
        for vehicle, spec in data[group].items():
            catalog = []
            if is_shared:
                catalog.append(_Route((), 0, spec['direct_cost']))
                terminal = spec['destination']
                start_floor = max(0, spec['earliest_depot'])
                terminal_due = spec['latest_arrival']
                access = spec['to_depot_cost']
            else:
                terminal = return_node
                start_floor = access = 0
                terminal_due = data['dedicated_deadline']
            costs = spec['arc_cost']
            for size in range(1, min(spec['capacity'], len(orders)) + 1):
                for stops in permutations(orders, size):
                    time = max(start_floor, *(order_data[stop]['ready'] for stop in stops))
                    last = depot
                    cost = access
                    for stop in stops:
                        node = order_data[stop]['node']
                        time += travel[last][node]
                        if time > order_data[stop]['deadline']:
                            break
                        cost += costs[last][node]
                        last = node
                    else:
                        time += travel[last][terminal]
                        if time <= terminal_due:
                            catalog.append(_Route(stops, time, cost + costs[last][terminal]))
            catalogs[vehicle] = catalog
    return catalogs


def _route_price(data, vehicle, route):
    if vehicle in data['shared']:
        original = data['shared'][vehicle]['direct_cost']
        return (data['detour_compensation'] * (route.road_cost - original)
                + data['order_compensation'] * len(route.stops))
    return route.road_cost + data['dedicated'][vehicle]['fixed_cost']


def _best_pairs(catalog, order_index):
    best = {}
    for route in catalog:
        if len(route.stops) == 2:
            pair = tuple(sorted(order_index[stop] for stop in route.stops))
            incumbent = best.get(pair)
            if incumbent is None or route.end_time < incumbent.end_time:
                best[pair] = route
    return best


def build_model(data):
    """Project the route model onto pairs and shared/dedicated class.

    Saturation forces all vehicles to carry a pair. Within each class, the
    earliest finishing orientation also minimizes cost because departure time
    is orientation-independent and arc costs equal times. There is no loss of
    admissible covers or optimal solutions in value from this dominance.

    Sorting chosen shared pairs by finish assigns them to cars sorted by
    deadline exactly when each deadline prefix has enough eligible pairs.
    Dedicated dates and road costs are identical, and all fixed fees are paid.
    """
    import gurobipy as gp

    orders = tuple(data['orders'])
    order_index = {order: index for index, order in enumerate(orders)}
    shared = data['shared']
    dedicated = data['dedicated']
    by_deadline = sorted(shared, key=lambda vehicle: shared[vehicle]['latest_arrival'])
    loosest = by_deadline[-1]
    representative = next(iter(dedicated))
    specs = (*shared.values(), *dedicated.values())
    baseline = shared[loosest]
    if (len(orders) != 2 * len(specs)
            or any(spec['capacity'] != 2 or spec['arc_cost'] != data['travel_time']
                   for spec in specs)
            or any(any(spec[key] != baseline[key] for key in
                       ('destination', 'earliest_depot', 'direct_cost', 'to_depot_cost'))
                   for spec in shared.values())
            or data['detour_compensation'] < 0):
        raise ValueError('Instance does not meet the exact pair-projection conditions')

    catalogs = _route_catalogs(data)
    shared_pairs = _best_pairs(catalogs[loosest], order_index)
    dedicated_pairs = _best_pairs(catalogs[representative], order_index)
    model = gp.Model('paired_route_selection')
    shared_vars = model.addVars(
        list(shared_pairs), vtype=gp.GRB.BINARY, name='shared_pair',
        obj={pair: _route_price(data, loosest, route) for pair, route in shared_pairs.items()},
    )
    dedicated_vars = model.addVars(
        list(dedicated_pairs), vtype=gp.GRB.BINARY, name='dedicated_pair',
        obj={pair: route.road_cost for pair, route in dedicated_pairs.items()},
    )
    model.ModelSense = gp.GRB.MINIMIZE
    model.ObjCon = fsum(spec['fixed_cost'] for spec in dedicated.values())
    model.addConstr(shared_vars.sum() == len(shared), name='shared_count')
    model.addConstr(dedicated_vars.sum() == len(dedicated), name='dedicated_count')
    incident = [[] for _ in orders]
    for variables in (shared_vars, dedicated_vars):
        for (first, second), variable in variables.items():
            incident[first].append(variable)
            incident[second].append(variable)
    for order, edges in zip(orders, incident):
        model.addConstr(gp.quicksum(edges) == 1, name=f'cover[{order}]')

    prefix_count = {}
    for index, vehicle in enumerate(by_deadline, start=1):
        prefix_count[shared[vehicle]['latest_arrival']] = index
    for deadline, count in prefix_count.items():
        if count < len(shared):
            model.addConstr(gp.quicksum(shared_vars[pair] for pair, route in shared_pairs.items()
                                        if route.end_time <= deadline) >= count,
                            name=f'prefix[{deadline}]')

    model.update()
    return model, (catalogs, by_deadline, shared_pairs, shared_vars,
                   dedicated_pairs, dedicated_vars)


def extract_solution(model, ctx, data):
    if model.SolCount == 0:
        raise RuntimeError('The solver found no route plan')
    catalogs, by_deadline, shared_pairs, shared_vars, dedicated_pairs, dedicated_vars = ctx
    chosen_shared = [shared_pairs[pair] for pair, variable in shared_vars.items()
                     if variable.X > 0.5]
    chosen_shared.sort(key=lambda route: (route.end_time, route.stops))
    chosen_dedicated = [dedicated_pairs[pair] for pair, variable in dedicated_vars.items()
                        if variable.X > 0.5]
    if len(chosen_shared) != len(by_deadline) or len(chosen_dedicated) != len(data['dedicated']):
        raise RuntimeError('Wrong number of active vehicles')
    selected = dict(zip(by_deadline, chosen_shared))
    selected.update(zip(data['dedicated'], chosen_dedicated))
    covered = [order for route in selected.values() for order in route.stops]
    if len(covered) != len(data['orders']) or set(covered) != set(data['orders']):
        raise RuntimeError('The incumbent is not an exact order cover')
    decisions = {}
    prices = []
    for vehicle, catalog in catalogs.items():
        selected_index = catalog.index(selected[vehicle])
        for index in range(len(catalog)):
            decisions[f'route[{vehicle},{index}]'] = int(index == selected_index)
        prices.append(_route_price(data, vehicle, catalog[selected_index]))
    return {
        'schema_version': 'benchmark.template.v1',
        'problem_id': 'P0193',
        'instance_sha256': '8d111009d07e0ac80ad5c203b3188196825732a4ef4ac56fa0e8f56fdc3b5281',
        'objective_value': fsum(prices),
        'decisions': decisions,
    }
