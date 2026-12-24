#!/usr/bin/env python3
"""Solve the supplied one-customer average-cost hydrogen dispatch instance."""

FORMULATION_SHA256 = "4ca10c503d41901a85dceea86220235ea55cddcf9bb352883f3a0032ea4de00f"

import hashlib
import json
import math
import sys
from fractions import Fraction
from functools import reduce
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from scipy.sparse.csgraph import connected_components


def rational(value):
    return Fraction(str(value))


def number(value):
    """Write integral physical quantities as JSON integers."""
    value = float(value)
    rounded = round(value)
    return int(rounded) if abs(value - rounded) < 1e-10 else value


def read_data(path):
    raw = Path(path).read_bytes()
    data = json.loads(raw)
    capacities = [rational(data['supplier_buffer_kg']),
                  rational(data['customer_buffer_kg'])]
    supply = [rational(v) for v in data['supply_kg']]
    supply_probability = [rational(v) for v in data['supply_probabilities']]
    demand = sorted(rational(v) for v in data['demand_days'])
    counts = {rational(k): rational(v) for k, v in data['demand_days'].items()}
    total_days = sum(counts.values())
    demand_probability = [counts[v] / total_days for v in demand]
    initial = [rational(v) for v in data['initial_kg']]
    vehicle_capacity = rational(data['shipment_kg'])
    fleet = int(data['vehicles'])
    if fleet < 0 or fleet != data['vehicles']:
        raise ValueError('The fleet size must be a nonnegative integer.')
    if len(initial) != 2:
        raise ValueError('This solver supports the supplied single-customer input.')
    if len(supply) != len(supply_probability) or sum(supply_probability) != 1:
        raise ValueError('Invalid supply probability law.')
    if total_days <= 0 or any(p <= 0 for p in demand_probability + supply_probability):
        raise ValueError('Outcome probabilities must be positive and normalized.')
    quantities = capacities + supply + demand + initial + [vehicle_capacity]
    if any(v < 0 for v in quantities):
        raise ValueError('Physical quantities must be nonnegative.')
    if any(initial[i] > capacities[i] for i in range(2)):
        raise ValueError('Initial stock exceeds storage capacity.')
    denominator = math.lcm(*(v.denominator for v in quantities))
    numerator = reduce(math.gcd, (int(v * denominator) for v in quantities))
    unit = Fraction(numerator, denominator) if numerator else Fraction(1)
    dims = [int(v / unit) + 1 for v in capacities]
    if math.prod(dims) > 10000:
        raise ValueError('The inventory lattice exceeds the supported state budget.')
    return dict(raw=raw, data=data, capacities=capacities, supply=supply,
                supply_probability=supply_probability, demand=demand,
                demand_probability=demand_probability, initial=initial,
                vehicle_capacity=vehicle_capacity, fleet=fleet, unit=unit,
                dims=dims)


def build_mdp(inputs):
    data = inputs['data']
    unit = inputs['unit']
    supplier_max, customer_max = [d - 1 for d in inputs['dims']]
    states = [(x0, x1) for x0 in range(supplier_max + 1)
              for x1 in range(customer_max + 1)]
    state_index = {state: i for i, state in enumerate(states)}
    vehicle_capacity = int(inputs['vehicle_capacity'] / unit)
    fleet = inputs['fleet']
    fixed = rational(data['fixed_dispatch_cost'])
    travel = (2 * rational(data['variable_cost_per_route_unit'])
              * rational(data['one_way_distance_in_route_units']))
    trip = fixed + travel
    revenue = rational(data['external_sale_per_kg'])
    supplier_holding = rational(data['holding_supplier'])
    customer_holding = rational(data['holding_customer'])
    penalty = rational(data['lost_sale'])
    outcomes = []
    for supply, ps in zip(inputs['supply'], inputs['supply_probability']):
        for demand, pd in zip(inputs['demand'], inputs['demand_probability']):
            outcomes.append((int(supply / unit), int(demand / unit), ps * pd))
    probabilities = np.array([float(o[2]) for o in outcomes])
    actions = []
    costs = []
    exact_costs = []
    successors = []
    owners = []
    offsets = [0]
    for owner, (x0, x1) in enumerate(states):
        max_delivery = min(x0, customer_max - x1, fleet * vehicle_capacity)
        for delivery in range(max_delivery + 1):
            vehicles = ((delivery + vehicle_capacity - 1) // vehicle_capacity
                        if delivery else 0)
            for sale in range(x0 - delivery + 1):
                remaining = x0 - delivery - sale
                customer_stock = x1 + delivery
                cost = trip * vehicles - revenue * unit * sale
                next_states = []
                for supply, demand, probability in outcomes:
                    next_supplier = min(supplier_max, remaining + supply)
                    overflow = max(0, remaining + supply - supplier_max)
                    next_customer = max(0, customer_stock - demand)
                    lost = max(0, demand - customer_stock)
                    next_states.append(state_index[(next_supplier, next_customer)])
                    realization_cost = unit * (
                        supplier_holding * next_supplier - revenue * overflow
                        + customer_holding * next_customer + penalty * lost)
                    cost += probability * realization_cost
                owners.append(owner)
                actions.append((sale, delivery, vehicles))
                exact_costs.append(cost)
                costs.append(float(cost))
                successors.append(next_states)
        offsets.append(len(actions))
    return dict(states=states, state_index=state_index, actions=actions,
                costs=np.asarray(costs), exact_costs=exact_costs,
                successors=np.asarray(successors, dtype=np.int32),
                owners=np.asarray(owners, dtype=np.int32), offsets=offsets,
                probabilities=probabilities, outcomes=outcomes)


def optimize(mdp):
    """Average-cost Bellman inequalities, then a minimizing stationary policy."""
    state_count = len(mdp['states'])
    action_count = len(mdp['actions'])
    outcome_count = len(mdp['probabilities'])
    rows = np.repeat(np.arange(action_count), outcome_count)
    transitions = sparse.coo_matrix(
        (np.tile(mdp['probabilities'], action_count),
         (rows, mdp['successors'].ravel())),
        shape=(action_count, state_count)).tocsr()
    state_rows = sparse.coo_matrix(
        (np.ones(action_count), (np.arange(action_count), mdp['owners'])),
        shape=(action_count, state_count)).tocsr()
    # g + h(x) <= expected_cost(x,a) + P(x,a)h.
    inequalities = sparse.hstack(
        [np.ones((action_count, 1)), state_rows - transitions], format='csr')
    objective = np.zeros(state_count + 1)
    objective[0] = -1
    bounds = [(None, None)] * (state_count + 1)
    bounds[1] = (0, 0)
    result = linprog(objective, A_ub=inequalities, b_ub=mdp['costs'],
                     bounds=bounds, method='highs',
                     options={'time_limit': 600,
                              'dual_feasibility_tolerance': 1e-9,
                              'primal_feasibility_tolerance': 1e-9})
    if not result.success:
        # Relative value iteration provides an incumbent if the LP stops early.
        bias = np.zeros(state_count)
        gain = 0.0
        for iteration in range(20000):
            action_values = mdp['costs'] + transitions @ bias
            updated = np.minimum.reduceat(action_values, mdp['offsets'][:-1])
            differences = updated - bias
            gain = float(updated[0])
            bias = updated - updated[0]
            if np.ptp(differences) < 1e-10:
                break
    else:
        gain = float(result.x[0])
        bias = result.x[1:]
    # The gain LP can leave slack in transient-state inequalities. Refine its
    # bias with relative value iteration to select good transient actions too.
    for iteration in range(10000):
        action_values = mdp['costs'] + transitions @ bias
        updated = np.minimum.reduceat(action_values, mdp['offsets'][:-1])
        differences = updated - bias
        gain = float(updated[0])
        bias = updated - updated[0]
        if np.ptp(differences) < 1e-11:
            break
    action_values = mdp['costs'] + transitions @ bias
    policy = np.empty(state_count, dtype=np.int32)
    for state in range(state_count):
        start, stop = mdp['offsets'][state:state + 2]
        policy[state] = start + int(np.argmin(action_values[start:stop]))
    bellman_difference = (mdp['costs'] + transitions @ bias
                         - bias[mdp['owners']])
    lower_bound = float(np.min(bellman_difference))
    residual = float(np.max(np.abs(
        action_values[policy] - bias - gain)))
    return policy, transitions[policy].toarray(), lower_bound, residual, bias


def evaluate(mdp, policy, transition, initial_index):
    """Evaluate recurrent classes and absorption from the actual initial state."""
    costs = mdp['costs'][policy]
    count, labels = connected_components(sparse.csr_matrix(transition > 0),
                                         directed=True, connection='strong')
    recurrent = []
    recurrent_indices = set()
    for label in range(count):
        indices = np.flatnonzero(labels == label)
        outside = np.flatnonzero(labels != label)
        if len(outside) and np.any(transition[np.ix_(indices, outside)] > 0):
            continue
        local_transition = transition[np.ix_(indices, indices)]
        system = local_transition.T - np.eye(len(indices))
        system[-1, :] = 1
        rhs = np.zeros(len(indices))
        rhs[-1] = 1
        stationary = np.linalg.solve(system, rhs)
        stationary[np.abs(stationary) < 1e-14] = 0
        if np.min(stationary) < -1e-9:
            raise ArithmeticError('Invalid stationary probabilities.')
        stationary = np.maximum(stationary, 0)
        stationary /= stationary.sum()
        average = float(stationary @ costs[indices])
        recurrent.append(dict(indices=indices, stationary=stationary,
                              average=average))
        recurrent_indices.update(int(i) for i in indices)
    transient = np.array([i for i in range(len(costs))
                          if i not in recurrent_indices], dtype=int)
    absorption = np.zeros((len(costs), len(recurrent)))
    for column, item in enumerate(recurrent):
        absorption[item['indices'], column] = 1
    if len(transient):
        rhs = transition[transient] @ absorption
        absorption[transient] = np.linalg.solve(
            np.eye(len(transient)) - transition[np.ix_(transient, transient)], rhs)
    class_weights = absorption[initial_index]
    average = sum(float(weight) * item['average']
                  for weight, item in zip(class_weights, recurrent))
    limiting = np.zeros(len(costs))
    class_details = []
    for weight, item in zip(class_weights, recurrent):
        limiting[item['indices']] += float(weight) * item['stationary']
        class_details.append(dict(
            state_indices=[int(i) for i in item['indices']],
            probability_from_initial=float(weight),
            average_cost_per_day=item['average']))
    residual = float(np.max(np.abs(limiting @ transition - limiting)))
    return float(average), limiting, class_details, residual


def verify_policy(inputs, mdp, policy):
    unit = inputs['unit']
    for state, action_index in zip(mdp['states'], policy):
        x0, x1 = state
        sale, delivery, vehicles = mdp['actions'][action_index]
        assert sale >= 0 and delivery >= 0
        assert sale + delivery <= x0
        assert unit * (x1 + delivery) <= inputs['capacities'][1]
        assert 0 <= vehicles <= inputs['fleet']
        assert unit * delivery <= vehicles * inputs['vehicle_capacity']


def main(instance_path, output_path):
    inputs = read_data(instance_path)
    mdp = build_mdp(inputs)
    policy, transition, lower_bound, bellman_residual, bias = optimize(mdp)
    verify_policy(inputs, mdp, policy)
    initial_grid = tuple(int(x / inputs['unit']) for x in inputs['initial'])
    initial_index = mdp['state_index'][initial_grid]
    average, distribution, classes, evaluation_residual = evaluate(
        mdp, policy, transition, initial_index)
    unit = inputs['unit']
    table = []
    for index, (state, action_index) in enumerate(zip(mdp['states'], policy)):
        sale, delivery, vehicles = mdp['actions'][action_index]
        table.append(dict(
            state_kg=[number(unit * x) for x in state],
            external_sale_kg=number(unit * sale),
            deliveries_kg=[number(unit * delivery)],
            vehicles=[vehicles]))
    instance_id = inputs['data'].get('instance_id', 'P0501')
    output = dict(
        problem_id='P0501', schema_version='benchmark.template.v1',
        instance_sha256=hashlib.sha256(inputs['raw']).hexdigest(),
        decisions=dict(
            instance_id=instance_id,
            objective_value=average,
            reference_evaluation=dict(
                criterion='expected_long_run_average_cost_per_day',
                method='stationary Markov-chain recurrent-class and absorption evaluation',
                initial_state_kg=[number(x) for x in inputs['initial']],
                average_cost_per_day=average,
                inventory_grid_kg=number(unit),
                lattice_bellman_lower_bound=lower_bound,
                lattice_optimality_gap=max(0.0, average - lower_bound),
                bellman_residual=bellman_residual,
                stationary_probability_residual=evaluation_residual,
                recurrent_classes=classes,
                long_run_state_probabilities=[float(p) for p in distribution]),
            variables=dict(
                policy_type='stationary_state_action_table',
                state_order=['supplier', 'customer'],
                quantity_unit='kg',
                inventory_grid_kg=number(unit),
                policy=table,
                off_grid_action=dict(
                    external_sale_kg=0,
                    deliveries_kg=[0], vehicles=[0]),
                off_grid_action_rule='At any state absent from the table, choose zero external sales, zero deliveries, and zero vehicle dispatches.',
                formulation_sha256=FORMULATION_SHA256)))
    # Write only a complete, finite JSON document, including the evaluated incumbent.
    destination = Path(output_path)
    temporary = destination.with_name(destination.name + '.tmp')
    temporary.write_text(json.dumps(output, indent=2, allow_nan=False) + '\n')
    temporary.replace(destination)
    print(json.dumps(dict(average_cost=average, states=len(mdp['states']),
                          actions=len(mdp['actions']), lower_bound=lower_bound,
                          bellman_residual=bellman_residual)))


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH')
    main(sys.argv[1], sys.argv[2])
