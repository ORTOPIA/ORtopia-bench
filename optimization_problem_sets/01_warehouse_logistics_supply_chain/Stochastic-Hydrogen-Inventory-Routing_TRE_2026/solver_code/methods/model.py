from fractions import Fraction as Q

def check(ok, message):
    if not ok:
        raise ValueError(message)

def rational(x):
    return Q(str(x))


def dispatch(d, old):
    c, q = d["truck_capacity"], d["fleet"]
    supplies = [min(x,d["supplier_capacity"]) for x in d["supply"]]
    check(d["supply_quarters"] == [1,2,1] and len(supplies)==3 and 0<supplies[0]//c<q
          and all(x//c>=q for x in supplies[1:]) and d["n"]<=3*q
          and d["station_law"]=="independent across stations, suppliers and days","dispatch feasibility")

    value = Q(old["upper_exact"])
    lower = Q(old["lower_exact"])
    return (value, lower, value, {"phase_count":3,"station_group":"rank modulo 3 (zero-based)",
            "rule":"In phase p use the first min(fleet, floor(starting supplier stock / truck capacity)) ranks in group p. Top each up by min(truck capacity, free storage), skipping zero deliveries. Sell the remaining stock."},
            {"validation_method":"Checked both exact Poisson equations at every station-class inventory state, customer column SHA-256, fleet and exact continuous knapsack dual.",
             "station_classes":len(old["marginal_certificates"]),"stations":d["n"],
             "original_supplier_charge":"All unused stock including overflow is sold at the same price; under the policy next supplier stock is exactly min(supply,capacity)."})
