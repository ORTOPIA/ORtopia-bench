"""Independent primal checks for the registered empirical instance."""
import csv
import hashlib
import io
import json
import math
import os
from fractions import Fraction
from pathlib import Path

import numpy as np


class MissingObservations(Exception):
    pass


def observations():
    directory = os.environ.get("ORTOPIA_EMPIRICAL_DIR")
    if not directory:
        raise MissingObservations("Provide --empirical-dir containing registered observations.csv")
    path = Path(directory) / "observations.csv"
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != "9e305cec9814c85d6ede6bf475bb361023c57ee9c986711ad14979eac2b5c72c":
        raise MissingObservations("observations.csv differs from the registered empirical series")
    return list(csv.DictReader(io.StringIO(data.decode("utf-8"))))


def integer(x):
    if type(x) not in (str, int) or isinstance(x, str) and not x.removeprefix("-").isascii():
        raise ValueError("Expected an integer coefficient")
    return int(x)


def feature(row):
    tag, car, hour = row
    assert isinstance(tag, str) and type(car) is int and type(hour) is int, "Invalid feature key"
    return tag, car, hour


def evaluate(inst, cert):
    """Recover the exact trajectory from the compact multiplier representation."""
    table = observations()
    n, p, t = inst["horizon"], inst["past"], inst["train_samples"]
    w = t - p - n + 1
    weights = {name:Fraction(val) for name,val in inst["weights"].items()}
    assert set(weights)=={"velocity","spacing","acceleration","coefficient","past_output"}
    assert min(weights.values())>0
    row_weights={"vf":weights["velocity"],"sf":weights["spacing"],"uf":weights["acceleration"],"vp":weights["past_output"],"sp":weights["past_output"]}
    assert len(table) + 1 == inst["measured_sample_count"]  # one row per transition
    units = inst["scale"]
    reg = units**2
    den = integer(cert["denominator"])
    gd = reg * den
    assert den > 0, "Nonpositive denominator"
    keys = [feature(row) for row in cert["row_order"]]
    active = [(feature(row), integer(bound)) for row, bound in cert["active"]]
    coefficients = list(map(integer, cert["numerators"]))
    dual = dict(zip(keys, coefficients[:len(keys)], strict=True))
    actdual = dict(zip((k for k, _ in active), coefficients[len(keys):], strict=True))
    assert len(dual) == len(keys) and len(actdual) == len(active), "Duplicate feature"
    objective = {"vf", "sf", "uf", "vp", "sp"}
    cut = cert["objective_rows"]
    assert type(cut) is int and cut == inst["subsystems"] * (3*n + 2*p), "Wrong objective row count"
    assert all((k[0] in objective) == (i < cut) for i, k in enumerate(keys)), "Wrong row partition"
    lhs, aux, target, expected = {}, {}, {}, set()
    norm2 = 0

    def series(field, center=0):
        return np.array([int(row[field])-center for row in table], dtype=np.int64)

    def multiplier(k):
        expected.add(k)
        return dual[k] + actdual.get(k, 0)

    for car in range(inst["subsystems"]):
        v = series(f"Speed{car+2}", inst["speed_reference_milli"])
        e = series(f"Speed{car+1}", inst["speed_reference_milli"])
        s = series(f"IVS{car+1}", inst["spacing_reference_milli"])
        u = series(f"Accel{car+2}")
        features, matrix, co = [], [], []
        for typ, vec, start, count in (("up",u,0,p), ("ep",e,0,p), ("vp",v,0,p), ("sp",s,0,p),
                                       ("uf",u,p,n), ("vf",v,p,n), ("sf",s,p,n), ("eflocal",e,p,n)):
            for h in range(count):
                k = typ, car, h
                features.append(k)
                matrix.append(vec[start+h:start+h+w])
                if typ == "eflocal":
                    a = multiplier(("ef" if car == 0 else "couple", car, h))
                else:
                    a = multiplier(k)
                    if car+1 < inst["subsystems"] and typ == "vf":
                        a -= multiplier(("couple", car+1, h))
                co.append(a)
                if typ in ("up", "ep", "vp", "sp"):
                    target[k] = int(vec[t+h])
        # g = H.T @ co / gd. Compute H @ g and g.T @ g via the small
        # integral Gram matrix. Only H @ H.T uses fixed-width arithmetic.
        H = np.stack(matrix)
        assert int(np.abs(H).max())**2 * w < 2**63
        gram = (H @ H.T).tolist()
        predicted = [sum(x*y for x, y in zip(row, co)) for row in gram]
        norm2 += sum(x*y for x, y in zip(predicted, co))
        aux.update(zip(features, predicted))
    assert expected == set(dual), "Unexpected feature row"
    bounds = {"uf": inst["accel_box_milli"],
              "sf": [b - inst["spacing_reference_milli"] for b in inst["spacing_box_milli"]]}
    residual_cost = 0
    for k in keys:
        name, car, h = k
        if name == "couple":
            value = aux["eflocal",car,h] - aux["vf",car-1,h]
        elif name == "ef":
            value = aux["eflocal",0,h]
        else:
            value = aux[k]
        lhs[k] = value
        residual = target.get(k, 0)*gd - value
        if name in ("up", "ep", "couple", "ef"):
            assert residual == 0, "Past input or coupling equality violated"
        else:
            assert row_weights[name]*residual == reg*weights["coefficient"]*dual[k], "Inconsistent lifted residual"
            residual_cost += row_weights[name]*residual**2
        if name in bounds:
            lo, hi = bounds[name]
            assert lo*gd <= value <= hi*gd, "Acceleration or spacing bound violated"
    for k, b in active:
        assert k[0] in bounds and b in bounds[k[0]] and lhs[k] == b*gd, "Invalid active bound"
        assert actdual[k] >= 0 if b == bounds[k[0]][0] else actdual[k] <= 0
    return Fraction(residual_cost + reg*weights["coefficient"]*norm2, reg*gd*gd)



def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'openacc_astazero') != 'openacc_astazero':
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
    except (MissingObservations, OSError) as exc:
        return {"passed": None, "category": "missing_empirical_data", "reason": str(exc)[:300]}
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
