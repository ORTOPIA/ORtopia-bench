"""Independent primal checks for the registered empirical instance."""
import json
import math
from fractions import Fraction as F


def nonnegative(x):
    if type(x) is not int or x < 0:
        raise ValueError("Expected a nonnegative integer")
    return x


def evaluate(data, decisions):
    """Rebuild service legs, product variables, prices and residual demand."""
    od = data["od"]
    demand = [row["D"] for row in od]
    lookup = {(o["i"], o["j"]): i for i, o in enumerate(od)}
    fee = int(-F(data["beta_cost"])*1000000)
    incentive = int(F(data["beta_frequency"])*1000000)
    assert nonnegative(decisions["denominator"]) == fee, "Incorrect revenue denominator"
    if set(decisions) - {"schedule", "denominator", "lift"}:
        raise ValueError("Expected the compact schedule representation")
    lift = ("Unlisted schedules, vessels, frequencies and operator flows are zero. "
            "Each OD selects the first highest-utility competitor for residual demand. "
            "lambda=0. Set price=max(0,(bar+beta_frequency*all_serving_frequencies)/(-beta_cost)). "
            "Digits are the native service-frequency bits and products are bit times cargo. "
            "For each alternative yI=1 iff utility is strictly below zero, yII=1 iff its flow is positive.")
    if decisions.get("lift", lift) != lift:
        raise NotImplementedError("Provide the standard frequency-product and shipper-choice lift")
    assert isinstance(decisions["schedule"], list)
    seen, served, frequency = set(), [0]*len(od), [0]*len(od)
    fleet = [0]*len(data["V"])
    obj = 0
    for item in decisions["schedule"]:
        assert isinstance(item, dict) and set(item) == {"item","s","k","f","v","x"}, "Invalid schedule row"
        s, k, f, v = (nonnegative(item[key]) for key in ("s","k","f","v"))
        assert k < len(fleet) and s < len(data["services"]), "Invalid service or vessel type"
        assert nonnegative(item["item"]) == len(fleet)*s + k, "Service ID mismatch"
        assert (s, k) not in seen, "Duplicate service"
        seen.add((s, k))
        fleet[k] += v
        assert fleet[k] <= data["V"][k], "Fleet limit exceeded"

        seq = data["services"][s]
        path = seq + seq[-2::-1]
        legs = list(zip(path, path[1:]))
        hours = sum(data["sailing"][k][a][b] + data["wait"][b] + 2*data["handling"][k] for a,b in legs)
        assert f <= data["cap"] and f*hours <= v*data["T"], "Frequency or vessel time exceeded"
        obj -= fee * f * sum(data["operating"][k][a][b] for a,b in legs)
        bit_count = 0
        while ((1 << bit_count) - 1)*hours < data["V"][k]*data["T"]:
            bit_count += 1
        bits = [(f >> b) & 1 for b in range(bit_count)]
        assert f == sum(z << b for b, z in enumerate(bits)), "Frequency encoding overflow"

        assert isinstance(item["x"], list)
        cargo = {}
        for pair in item["x"]:
            a, volume = map(nonnegative, pair)
            assert a not in cargo, "Duplicate cargo assignment"
            cargo[a] = volume
        loads = [0]*len(legs)
        for ix, origin in enumerate(seq):
            for jx, destination in enumerate(seq):
                if ix == jx:
                    continue
                a = lookup[origin,destination]
                lo, hi = (ix,jx) if ix < jx else (len(legs)-ix,len(legs)-jx)
                quantity = cargo.pop(a, 0)
                frequency[a] += f
                served[a] += quantity
                assert served[a] <= demand[a], "Cargo exceeds OD demand"
                for h in range(lo, hi):
                    loads[h] += quantity
                cost = sum(data["carriage"][k][u][z] for u,z in legs[lo:hi])
                base = int(F(od[a]["bar"])*1000000) - fee*cost
                products = [z*quantity for z in bits]
                for product, bit in zip(products, bits):
                    assert max(0, quantity-demand[a]*(1-bit)) <= product <= min(quantity, demand[a]*bit)
                obj += base*quantity + incentive*sum(z << b for b,z in enumerate(products))
        assert not cargo, "Cargo OD not served by this route"
        assert all(load <= f*data["Q"][k] for load in loads), "Leg capacity exceeded"

    for a, row in enumerate(od):
        utilities = list(map(F, row["U"]))
        assert max(utilities) == 0
        raw = F(row["bar"]) + F(data["beta_frequency"])*frequency[a]
        price = max(0, raw / -F(data["beta_cost"]))
        own = raw + F(data["beta_cost"])*price
        residual = demand[a] - served[a]
        outside = [residual if i == utilities.index(0) else 0 for i in range(len(utilities))]
        assert sum(outside) + served[a] == demand[a]
        # The compressed lift sets lambda to zero. Positive flow must
        # choose a zero-utility alternative, while all others have utility <= 0.
        for utility, volume in zip([own, *utilities], [served[a], *outside]):
            below, used = int(utility < 0), int(volume > 0)
            assert 0 <= -utility <= data["M"]*below and 0 <= volume <= demand[a]*used
            assert below + used <= 1, "Shipper choice complementarity failed"
        assert sum(u*q for u,q in zip(utilities, outside)) == 0
    return F(obj, fee)



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'rhine_service_choice') != 'rhine_service_choice':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
