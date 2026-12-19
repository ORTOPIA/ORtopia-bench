import base64

import zlib

import numpy as np

def dimensions(data):
    return data["number_of_legs"], data["deadline_twice_minutes"]//2, data["station_widths"]

def increments(data):
    return [[w+r for r in row] for w, row in zip(data["entry_wait_bases"], data["ride_bases"])]

def forward_reach(data):
    legs, deadline, widths = dimensions(data)
    times = increments(data)
    accessible = [np.zeros((widths[0],deadline+1),dtype=bool)]
    accessible[0][0,0] = True
    elapsed = np.arange(deadline+1)
    for k, layer in enumerate(data["stations"][:-1]):
        next_layer = np.zeros((widths[k+1], deadline+1), dtype=bool)
        for j, lines in enumerate(layer):
            for line, ds in zip(lines, times):
                for dt in ds:
                    next_layer[line["next"],dt:] |= accessible[-1][j,:-dt]
        left = legs-k-1
        next_layer &= (elapsed+2*left <= deadline) & (elapsed+7*left > deadline)
        accessible.append(next_layer)
    return accessible

def solve(data):
    legs, deadline, widths = dimensions(data)
    times = increments(data)
    masks = forward_reach(data)
    elapsed = np.arange(deadline+1)
    scale = 1
    # At the destination the value is one if the physical arrival met the deadline.
    values = np.zeros((1,deadline+11),dtype=object)
    values[0,:deadline+1] = 1
    layer_policy = [None]*legs
    choices = [0,0]
    for k in reversed(range(legs)):
        layer = data["stations"][k]
        candidates = []
        for mode,ds in enumerate(times):
            nxt = np.array([lines[mode]["next"] for lines in layer])
            numer = np.array([lines[mode]["probability_numerators"] for lines in layer])
            score = np.zeros((len(layer),deadline+1),dtype=object)
            for i,dt in enumerate(ds):
                score += numer[:,i,None]*values[nxt,dt:dt+deadline+1]
            candidates.append(score)
        choose_second = candidates[1] > candidates[0]
        selected = np.where(choose_second,candidates[1],candidates[0])
        scale *= data["probability_denominator"]
        mask = masks[k]
        if np.any(selected[mask] <= 0) or np.any(selected[mask] >= scale):
            raise ValueError("Nontrivial reachable state has trivial value")
        bits = choose_second[mask]
        choices[1] += int(bits.sum())
        choices[0] += bits.size-int(bits.sum())
        layer_policy[k] = base64.b64encode(zlib.compress(np.packbits(bits,bitorder="little").tobytes())).decode()
        values = np.zeros((len(layer),deadline+11),dtype=object)
        # Unreachable histories never enter the reachable recurrence.
        values[:,:deadline+1] = selected
        values[:,np.nonzero(elapsed+7*(legs-k) <= deadline)[0]]=scale
        values[:,np.nonzero(elapsed+2*(legs-k) > deadline)[0]]=0
    count = sum(int(mask.sum()) for mask in masks)
    if count < data["target"] or not all(choices):
        raise ValueError(f"Too few active states or trivial policy: {count}, {choices}")
    from fractions import Fraction
    probability = Fraction(int(values[0,0]),scale)
    return {"case":data["case"], "claim":"exact_global_optimum", "original_model":"continuous_on_time_probability",
            "variable_type":"nonterminal reachable Bellman value", "num_variables":count,
            "constraint_type":"boarding option or conditional wait-for-second option", "num_constraints":2*count,
            "objective_numerator":str(probability.numerator), "objective_denominator":str(probability.denominator),
            "on_time_probability":float(probability), "layers_active":[int(m.sum()) for m in masks],
            "selected_action_counts":choices, "policy_bits_by_layer":layer_policy}
