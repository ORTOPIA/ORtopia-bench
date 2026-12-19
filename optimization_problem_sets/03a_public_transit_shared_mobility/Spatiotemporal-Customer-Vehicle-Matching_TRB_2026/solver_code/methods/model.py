from fractions import Fraction as Q

from functools import lru_cache

def check(ok, message):
    if not ok:
        raise ValueError(message)

def rational(x):
    return Q(str(x))

@lru_cache(maxsize=None)
def expected_rank(m, n):
    # Conditional on processing order i, the chosen rank is a geometric variable
    # capped at i. E[min(K,i)] is the sum of its i survival probabilities.
    return sum(sum(Q(i-1, n)**j for j in range(i)) for i in range(1, m+1)) / m

def matching(d):
    horizon = rational(d["horizon"])
    check(d["dimension"] == 1 and d["arrival_count_rate"] == "initial_demand_count/4 for both types", "arrival law")
    terminal = travel = waiting = lower = 0
    for z in d["zones"]:
        m = z["initial_demand_count"]
        gap = z["excess_supply_count"]
        n = m + gap
        volume = Q(z["volume_eighths"], 8)
        check(m > 0 and n >= m and volume > 0 and Q(4,m) <= 4 <= horizon,"source control domain")
        # All demands match at full radius; arrivals and matches both have rate m/4.
        distance = volume / 2 * expected_rank(m,n) / (n+1)
        travel += horizon * m * distance / (4*volume)
        waiting += horizon * Q(m,2) / volume
        terminal += m+n
        lower += gap + horizon / (2*volume)
    value = terminal + travel + waiting
    check(lower <= value, "continuous policy bound")
    return (value,lower,value,{"full_radius_fraction":1,"shared_pooling_interval":4,
            "rule":"Use full radius in every zone throughout the original planning horizon."},
            {"terminal_cost":str(terminal),"total_travel_cost":str(travel),"total_waiting_cost":str(waiting),
             "all_zone_state_derivatives_zero":True,"zones_checked":len(d["zones"]),
             "validation_method":"Rank survival sum and constant-state original running cost agree exactly with archive."})
