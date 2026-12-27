"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    # The source data ID and the benchmark folder ID may differ.
    native_id = json.loads(instance.read_bytes()).get('instance_id')
    stated = packet.get('instance_id', 'P0049-REAL45-R3')
    if stated != 'P0049-REAL45-R3' and not (isinstance(native_id, str)
            and stated == native_id and packet.get('instance_sha256') == __import__('hashlib').sha256(instance.read_bytes()).hexdigest()):
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    from decimal import Decimal
    model = json.loads(instance.read_bytes(), parse_float=Decimal)
    decisions = json.loads(solution.read_bytes(), parse_float=Decimal)['decisions']
    try:
        value = audit49(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from decimal import Decimal as D

def sequence(v, label, count=None):
    require(type(v) is list and (count is None or len(v) == count), label)
    return v

def require(test, label, *detail):
    if not test:
        raise ValueError(label + (' ' + repr(detail) if detail else ''))

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def audit49(x, d):
    hardware, logical = (x['hardware_sites'], x['logical_qubits'])
    layers = x['gate_layers']
    placements = sequence(d['layout'], 'Layouts', len(layers))
    circuit = sequence(d['gates'], 'Directed gates', len(layers))
    movement = sequence(d['transitions'], 'Transitions', len(layers) - 1)
    n = len(hardware)
    directed = {tuple(edge) for edge in x['native_edges']}
    cost = {(i, j): D(c) for i, j, c in x['edge_costs']}
    cross = {(i, j, k): D(c) for i, j, k, c, _ in x['crosstalk_costs']}
    require(set(cost) == directed and all(((j, i) in directed for i, j in directed)), 'Hardware cost domain')
    neighbours = {i: {k for a, k in directed if i == a} for i in hardware}
    require(set(cross) == {(i, j, k) for i, j in directed for k in (neighbours[i] | neighbours[j]) - {i, j}}, 'Crosstalk domain')
    dist = [[0 if i == j else 1 if (i, j) in directed else n + 1 for j in hardware] for i in hardware]
    for k in hardware:
        for i in hardware:
            for j in hardware:
                dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    occupied = set(placements[0])
    site_cost = gate_cost = cross_cost = D(0)
    moves = gate_count = exposures = 0
    # Accept one convention for the whole circuit. Labelled arcs and
    # transfers include logical IDs. Hops are then fixed by the layout.
    widths = {len(t) for line in circuit for t in line}
    require(widths in (set(), {2}, {4}), 'Mixed or unknown gate encodings')
    labelled = widths == {4}
    for layer, row in enumerate(placements):
        sequence(row, 'Layout length', len(logical))
        for i in row:
            integer(i, 0, n - 1, 'Hardware site')
            site_cost += D(x['site_costs'][i])
        require(len(set(row)) == len(logical) and set(row) == occupied, 'Changing occupied set or collision', layer)
        gates = layers[layer]
        for (a, b), arc in zip(gates, sequence(circuit[layer], 'Gate count', len(gates))):
            if isinstance(arc,list) and len(arc)==4:
                require(arc[:2] == [a,b], 'Logical endpoints', layer, a, b)
                arc = arc[2:]
            i, j = sequence(arc, 'Gate endpoints', 2)
            integer(i,0,n-1,'Gate source')
            integer(j,0,n-1,'Gate target')
            require((i, j) == (row[a], row[b]) and (i, j) in directed, 'Gate placement', layer, a, b)
            gate_count += 1
            gate_cost += cost[i, j]
            spectators = (neighbours[i] | neighbours[j]) - {i, j}
            for k in row:
                if k in spectators:
                    cross_cost += cross[i, j, k]
                    exposures += 1
        if layer:
            links = sequence(movement[layer - 1], 'Transition count', len(logical))
            for q in logical:
                i, j, hops = sequence(links[q], 'Movement tuple', 3)
                if labelled:
                    require(i == q, 'Logical transfer index', layer, q)
                    i, j = j, hops
                    integer(i,0,n-1,'Movement source')
                    integer(j,0,n-1,'Movement target')
                    hops = dist[i][j]
                require(i == placements[layer - 1][q] and j == row[q] and (hops == dist[i][j] <= n), 'Logical transfer distance', layer, q)
                moves += hops
    weight = D(x['lambda'])
    return (1 - weight) * moves + weight * (site_cost + gate_cost + cross_cost)
