"""Map the seven primary fields to the reviewed rational independent-arrival backend."""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def to_backend(data):
    ids = data["service_region"]["locations"]
    depot = data["depot"]["id"]
    if data["service_region"]["kind"] != "finite" or ids[0] != depot or len(set(ids)) != len(ids):
        raise ValueError("Expected a finite region with distinct IDs and the depot first")
    T, wait = data["working_day_duration"], data["base_wait_duration"]
    if type(T) is not int or type(wait) is not int or not 0 < wait <= T:
        raise ValueError("Expected positive integer horizon and wait")
    if data["travel_time"]["kind"] != "table" or data["request_law"]["kind"] != "finite_trajectory_pmf":
        raise ValueError("Expected a travel table and finite trajectory PMF")
    d = [[data["travel_time"]["values"][a][b] for b in ids] for a in ids]
    if any(type(t) is not int or (t != 0 if i == j else t <= 0)
           for i, row in enumerate(d) for j, t in enumerate(row)):
        raise ValueError("Travel times must be positive integers off the zero diagonal")
    early = sorted(ids.index(p["id"]) for p in data["early_customers"])
    if 0 in early or len(set(early)) != len(early):
        raise ValueError("Expected distinct mandatory non-depot customers")
    trajectories = []
    times = {}
    for world in data["request_law"]["trajectories"]:
        mass = Fraction(str(world["probability"]))
        arrivals = defaultdict(list)
        for req in world["requests"]:
            t, i = req["time"], ids.index(req["location"]["id"])
            if type(t) is not int or not 0 < t <= T or i == 0 or i in early or i in arrivals[t]:
                raise ValueError("Invalid or repeated request identity")
            if times.setdefault(i, t) != t:
                raise ValueError("Different activation times for one customer identity")
            arrivals[t].append(i)
        if mass <= 0:
            raise ValueError("Expected positive trajectory masses")
        trajectories.append((mass, arrivals))
    epochs = sorted(set(times.values()))
    marginals = [defaultdict(Fraction) for t in epochs]
    joint = defaultdict(Fraction)
    for p, arrivals in trajectories:
        key = tuple(tuple(sorted(arrivals[t])) for t in epochs)
        joint[key] += p
        for marginal, batch in zip(marginals, key):
            marginal[batch] += p
    if sum(joint.values()) != 1:
        raise ValueError("Trajectory probabilities do not sum to one")
    for key in product(*marginals):
        prob = Fraction(1)
        for marginal, batch in zip(marginals, key):
            prob *= marginal[batch]
        if joint.get(key, 0) != prob:
            raise ValueError("Correlated arrival epochs are outside this implementation contract")
    events = [[t, [[str(p), list(batch)] for batch, p in sorted(marginal.items())]]
              for t, marginal in zip(epochs, marginals)]
    return {"T": T, "wait": wait, "early": early, "d": d, "events": events}
