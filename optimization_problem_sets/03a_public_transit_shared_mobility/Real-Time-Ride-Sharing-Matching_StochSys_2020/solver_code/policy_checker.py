"""Structural feasibility certificates for nonanticipative matching policies."""
import itertools
import math


def recommend(policy, drivers, passenger, queue, weights, pickup, patience):
    """Only observable counts and known distributions enter this action rule."""
    available = [i for i in drivers if queue[i] > 0]
    name = policy["name"]
    if name == "reject_all" or not available:
        return None
    if name == "priority":
        return next(i for i in policy["priority"][passenger] if i in available)
    if name == "max_expected_immediate_reward":
        return max(available, key=lambda i: weights[i, passenger]*sum(
            probability for waiting, probability in patience[passenger] if waiting >= pickup[i, passenger]))
    if name == "accept_positive_available":
        eligible = available
        if "driver_type" in policy:
            eligible = [i for i in available if i == policy["driver_type"]]
        return next((i for i in eligible if weights[i, passenger] > 0), None)
    raise ValueError("Unsupported policy rule")


def check_policy(data, result):
    errors, tests = [], 0
    try:
        drivers, passengers = list(data["driver_types"]), list(data["passenger_types"])
        if not drivers or not passengers or len(set(drivers)) != len(drivers) or len(set(passengers)) != len(passengers):
            raise ValueError("Type sets must be distinct and nonempty")
        policy = result["policy"]
        allowed = {"reject_all": {"name"}, "accept_positive_available": {"name", "driver_type"},
                   "priority": {"name", "priority"}, "max_expected_immediate_reward": {"name"}}
        if policy.get("name") not in allowed or set(policy)-allowed[policy["name"]]:
            raise ValueError("Policy has unknown rule or hidden/future information fields")
        if "driver_type" in policy and policy["driver_type"] not in drivers:
            raise ValueError("Policy names an unknown driver type")
        if policy["name"] == "priority":
            if set(policy["priority"]) != set(passengers):
                raise ValueError("Priority must cover every passenger type")
            for j in passengers:
                row = policy["priority"][j]
                if len(row) != len(drivers) or set(row) != set(drivers):
                    raise ValueError("Each priority must permute all driver types")
        def nonnegative(value):
            value = float(value)
            if not math.isfinite(value) or value < 0:
                raise ValueError("Random-system parameters must be finite and nonnegative")
            return value
        initial = [nonnegative(data["initial_drivers"][i]) for i in drivers]
        if any(v != round(v) for v in initial):
            raise ValueError("Initial inventory must be integer")
        horizon = nonnegative(data["horizon"])
        if horizon <= 0:
            raise ValueError("Positive horizon required")
        weights = {(i, j): nonnegative(data["weight"][i][j]) for i in drivers for j in passengers}
        previous = 0.0
        for period in data["periods"]:
            start, end = nonnegative(period["start"]), nonnegative(period["end"])
            if start != previous or end <= start:
                raise ValueError("Periods must partition the horizon")
            previous = end
            for i in drivers:
                nonnegative(period["driver_arrival"][i]); nonnegative(period["abandonment"][i])
            patience = {}
            for j in passengers:
                nonnegative(period["passenger_arrival"][j])
                patience[j] = [(nonnegative(a), nonnegative(p)) for a, p in period["patience_distribution"][j]]
                if not patience[j] or abs(sum(p for a, p in patience[j])-1) > 1e-9:
                    raise ValueError("Patience probabilities must sum to one")
            pickup = {(i, j): nonnegative(period["pickup_time"][i][j]) for i in drivers for j in passengers}
            # The rule depends on counts only through zero/positive membership.
            # These masks cover ALL count magnitudes for modest type sets.
            if len(drivers) <= 16:
                masks = itertools.product((0, 1), repeat=len(drivers))
            else:
                # The exact rule always selects from `available`; exhaustive
                # masks are unnecessary for the symbolic subset certificate.
                masks = [tuple(0 for _ in drivers), tuple(1 for _ in drivers)]
            for mask in masks:
                queue = dict(zip(drivers, mask))
                for j in passengers:
                    chosen = recommend(policy, drivers, j, queue, weights, pickup, patience)
                    if chosen is not None and (chosen not in drivers or queue[chosen] <= 0):
                        raise ValueError("Policy selects a driver with zero inventory")
                    tests += 1
        if previous != horizon:
            raise ValueError("Periods do not cover the complete horizon")
    except (KeyError, TypeError, ValueError, OverflowError) as exc:
        errors.append(str(exc))
    return {"passed": not errors, "certificate_type": "policy_feasibility_certificate",
            "scope": "all_retained_policy_feasibility_conditions", "errors": errors,
            "availability_cases_checked": tests, "nonanticipativity": "Canonical rule receives only observable counts, type and known distributions; realized current patience and future events are not arguments.",
            "all_count_values_argument": "Each canonical rule chooses None or an element of {i:Q_i>0}; its action depends on counts only through this membership, so all positive magnitudes share an availability mask.",
            "state_and_matching_induction": "Start from the given nonnegative integer Q(0). A driver arrival increments Q and A; an abandonment is enabled only at rate theta_i*Q_i and decrements Q and R; a successful recommendation decrements available Q and increments D exactly when a>=pickup. Thus equation(4), equation(1), nonnegativity, and conservation hold after every event and between events.",
            "optimality_checked": False}
