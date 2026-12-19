"""Evaluate submitted stochastic policies in the shared-reserve ridesharing MDP."""
import math
import numpy as np


def reachable_action_counts(spec):
    clock, capacity, _, initial, stages = spec
    reachable = initial > 0
    state_count = probability_count = 0
    for t, (_, debit, kernel) in enumerate(stages):
        state_count += int(reachable.sum())
        upcoming = np.zeros_like(reachable)
        for state, balance in zip(*np.nonzero(reachable)):
            affordable = np.flatnonzero(debit[state] <= balance)
            probability_count += len(affordable)
            if t+1 < len(clock):
                remaining = balance-debit[state,affordable]
                for after in np.unique(remaining):
                    indices = affordable[remaining==after]
                    upcoming[:,after] |= np.any(kernel[state,indices,:]>0, axis=0)
        reachable = upcoming
    return state_count, probability_count


def action_distribution(row, count):
    if type(row) is int:
        indices, weights = [row], [1.0]
    elif isinstance(row, list):
        if len(row) != count:
            raise ValueError("Dense policy row must have one probability for each listed action")
        indices, weights = range(count), row
    elif isinstance(row, dict):
        if not row or len(row) > count:
            raise ValueError("Sparse policy row has an invalid number of actions")
        indices = []
        for key in row:
            if not isinstance(key, str) or not key.isascii() or not key.isdecimal() or str(int(key)) != key:
                raise ValueError("Sparse policy keys must be zero-based action indices")
            indices.append(int(key))
        weights = list(row.values())
    else:
        raise ValueError("Expected an action index, a probability vector, or a sparse probability map")
    if any(i < 0 or i >= count for i in indices):
        raise ValueError("Action outside the input action table")
    if any(type(w) not in (int,float) or not math.isfinite(w) or w < 0 or w > 1 for w in weights):
        raise ValueError("Action probabilities must be finite and lie in [0,1]")
    if abs(math.fsum(weights)-1.0) > 1e-9:
        raise ValueError("Each state must have total action probability one")
    weights = np.asarray(weights, dtype=float)
    positive = weights > 0
    return np.asarray(indices, dtype=np.int64)[positive], weights[positive]


def check_probabilities(data, candidate, arrays):
    try:
        clock, capacity, actions, initial, stages = arrays(data)
        gamma = data["model_data"]["gamma"]
        policy = candidate["policy_action_index"]
        state_count = sum(len(states) for states in clock) * (capacity+1)
        if not isinstance(policy, dict) or len(policy) != state_count:
            raise ValueError("Policy must include every operating state and reserve balance")
        supplied = candidate.get("value_function")
        if "value_function" in candidate and (not isinstance(supplied,dict) or
                len(supplied) != state_count+1 or type(supplied.get("terminal")) not in (int,float) or supplied["terminal"] != 0):
            raise ValueError("Invalid terminal value or value-function table size")
        track_flows = data["shared_premium_reserve"].get("accounting") == "individual-premium-trip-v2"
        uses = [None] * len(clock)
        future = np.zeros_like(initial)
        maximum_error = 0.0
        mixed_states = 0
        for index in reversed(range(len(clock))):
            reward, debit, transitions = stages[index]
            values = np.empty_like(future)
            origins, balances, actions_used, conditional_mass = [], [], [], []
            for s, state in enumerate(clock[index]):
                expected = transitions[s] @ future
                for balance in range(capacity+1):
                    key = f"{state}|reserve={balance}"
                    choices, probabilities = action_distribution(policy[key], actions)
                    remaining = balance-debit[s,choices]
                    if np.any(remaining < 0):
                        raise ValueError(f"Positive probability on an unaffordable action at {key}")
                    if track_flows:
                        origins.extend([s] * len(choices))
                        balances.extend([balance] * len(choices))
                        actions_used.extend(choices.tolist())
                        conditional_mass.extend(probabilities.tolist())
                    conditional = reward[s,choices] + gamma*expected[choices,remaining]
                    values[s,balance] = float(probabilities @ conditional)
                    mixed_states += int(len(choices)>1)
                    if supplied is not None:
                        value = supplied[key]
                        if type(value) not in (int,float) or not math.isfinite(value):
                            raise ValueError(f"Invalid state value at {key}")
                        maximum_error = max(maximum_error, abs(value-float(values[s,balance])))
            if track_flows:
                uses[index] = tuple(np.asarray(a) for a in (origins, balances, actions_used, conditional_mass))
            future = values
        objective = float(np.sum(initial*future))
        if "objective_value" in candidate:
            value = candidate["objective_value"]
            if type(value) not in (int,float) or not math.isfinite(value):
                raise ValueError("Invalid expected return")
            maximum_error = max(maximum_error, abs(objective-value))
        forward = {}
        if track_flows:
            arriving = initial.copy()
            earned = mass_error = 0.
            for t, (s, b, a, weights) in enumerate(uses):
                reward, debit, transitions = stages[t]
                mass = arriving[s, b] * weights
                departure = np.bincount(s*(capacity+1)+b, weights=mass, minlength=arriving.size).reshape(arriving.shape)
                mass_error = max(mass_error, float(np.max(np.abs(arriving-departure))))
                earned += gamma**t * float(mass @ reward[s, a])
                remaining = b-debit[s, a]
                arriving = np.array([np.bincount(remaining, weights=mass*transitions[s, a, j],
                                                minlength=capacity+1) for j in range(len(clock[t]))])
            mass_error = max(mass_error, abs(float(arriving.sum())-1.))
            maximum_error = max(maximum_error, abs(earned-objective), mass_error)
            forward = dict(forward_expected_return=earned, maximum_state_flow_residual=mass_error)
        return dict(passed=maximum_error<=1e-6, objective_recomputed=objective, **forward,
                    maximum_value_residual=maximum_error, policy_states=state_count,
                    randomized_states=mixed_states, replayed_remaining_reserve=True)
    except (KeyError, TypeError, ValueError, IndexError, OverflowError) as error:
        return dict(passed=False, violation=str(error))
