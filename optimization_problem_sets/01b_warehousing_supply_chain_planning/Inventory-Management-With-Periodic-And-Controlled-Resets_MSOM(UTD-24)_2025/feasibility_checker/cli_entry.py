"""Check native decisions for P0489 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0489"
SOLVER = Path(__file__).resolve().parents[1] / "solver_code"


def _read(path):
    def unique(pairs):
        values = dict(pairs)
        if len(values) != len(pairs):
            raise ValueError("Duplicate JSON property")
        return values

    def invalid(value):
        raise ValueError("Invalid JSON number " + value)

    def finite(value):
        x = float(value)
        if not math.isfinite(x):
            raise ValueError("Nonfinite number")
        return x

    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique,
                      parse_constant=invalid, parse_float=finite)


def _candidate(instance, solution):
    raw = _read(solution)
    if type(raw) is not dict:
        raise ValueError("Expected a submission object")
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if raw.get("instance_sha256", digest) != digest or raw.get("problem_id", PROBLEM_ID) != PROBLEM_ID:
        raise ValueError("Wrong problem or instance identity")
    if not any(key in raw for key in ("schema_version", "contract_sha256", "representation", "template")):
        return raw, False
    fields = {"schema_version", "problem_id", "instance_sha256", "decisions"}
    if raw.get("schema_version") in ("benchmark.template.v1", "benchmark.solution.v1"):
        if not fields <= raw.keys() <= fields | {"instructions"}:
            raise ValueError("Fill the template and remove its blank marker")
    else:
        raise ValueError("Supply native decisions or a completed benchmark.template.v1")
    if type(raw["decisions"]) is not dict or not raw["decisions"]:
        raise ValueError("Missing decision object")
    return raw["decisions"], True


def check(pid, instance, solution, scratch):
    if pid != PROBLEM_ID:
        raise ValueError("Wrong problem")
    if not __debug__:
        raise RuntimeError("Enable Python assertions for mathematical verification")
    try:
        row, wrapped = _candidate(instance, solution)
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        # Only the exact inventory mesh check emits this independently
        # revalued initial policy cost. Do not use the submitted objective.
        if report["passed"]:
            from fractions import Fraction
            for item in report.get("checks", []):
                if isinstance(item, dict) and {"states_checked", "objective", "fresh_value"} <= item.keys():
                    initial = Fraction(item["objective"])
                    report.update(objective=float(initial), objective_exact=str(initial), objective_verified=True)
                    break
        return {**report, "problem_id": pid}
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


def _check_sparse_policy(data,row):
    # A finite closed policy with discounted transitions has a unique value.
    # Check every exported Bellman equality exactly. No optimality claim is
    # made for states/actions outside the submitted policy's support.
    from fractions import Fraction as F
    def q(x):
        if type(x) not in (str,int,float):raise ValueError('Expected numeric value')
        return F(str(x))
    k=data['k'];cap=q(data['capacity']);gamma=q(data['gamma'])
    law=[(q(r['d']),q(r['prob'])) for r in data['demand']]
    if not 0<gamma<1 or sum(prob for _,prob in law)!=1 or any(p<=0 or x<0 for x,p in law):
        raise ValueError('Discount or demand law')
    if row['instance_id']!=data['instance_id']:raise ValueError('Wrong instance')
    def action(r):return (r['r'],q(r['u']),q(r['z']))
    table={}
    for a in row['certificate']['policy']:
        key=(a['t'],q(a['x']))
        if key in table or type(key[0])!=int:raise ValueError('Duplicate policy state or nonintegral age')
        table[key]=(action(a),q(a['value']))
    root=(data['t0'],q(data['x0']))
    if table[root][0]!=action(row['initial_decision']):raise ValueError('Conflicting initial action')
    fresh=(0,F(0));claim=(action(row['fresh_decision']),q(row['fresh_value']))
    if table.setdefault(fresh,claim)!=claim:raise ValueError('Inconsistent fresh decision')
    frontier=[fresh,root];seen=set()
    while frontier:
        state=frontier.pop()
        if state in seen:continue
        if state not in table:raise ValueError('Missing positive-probability state')
        seen.add(state)
        t,x=state;(r,u,z),v=table[state];age=t*(1-r)
        if type(r)!=int or r not in (0,1) or not 0<=t<=k or x<0:raise ValueError('Invalid reset or state')
        if age>=k or u<0 or z!=x*(1-r)+u or z>cap:
            return dict(passed=False,feasibility_passed=False,reason=f'Purchase or reset deadline at {state}')
        if r and z!=claim[0][2]:raise ValueError('Reset target disagrees with fresh action')
        expected=q(data['c_u'])*u+q(data['c_r'])*r*x
        for demand,prob in law:
            child=(age+1,max(F(0),z-demand))
            if child not in table:raise ValueError('Missing demand branch')
            frontier.append(child)
            expected+=prob*(q(data['p'])*max(F(0),demand-z)+q(data['q'][age])*min(z,demand)+gamma*table[child][1])
        if expected!=v:raise ValueError('Incorrect discounted policy value at '+str(state))
    if seen!=set(table) or table[root][1]!=q(row['objective']):raise ValueError('Support or initial cost mismatch')
    return dict(passed=True,feasibility_passed=True,optimality_passed=None,objective_verified=True,
                objective_exact=str(table[root][1]),objective=float(table[root][1]),
                verification_scope='Reachable states and exact discounted policy value',states_checked=len(seen))


def _verify(instance, solution, scratch, row, wrapped):
    if (not strict_mode() and 'actions_by_age' not in row and isinstance(row.get('certificate'),dict)
            and 'policy' in row['certificate'] and _read(instance).get('mesh_encoding')=='integer_half_lots_v1'):
        return _check_sparse_policy(_read(instance),row)
    sys.path.insert(0, str(SOLVER / "source"))
    from publication_check import check as verify
    # Compact archives retain the entire policy and its initial cost,
    # either as a rational value or as an exact value and decimal display.
    # The benchmark annotation cannot substitute for either of them.
    required = {"fresh_target_half_lots", "policy_encoding", "actions_by_age", "objective_value"}
    optional = {"instance_sha256", "instance_id", "problem_id", "benchmark",
                "objective_sense", "objective_exact", "status"}
    if required <= row.keys() <= required | optional:
        from fractions import Fraction
        data = _read(instance)
        if (row.get("problem_id", PROBLEM_ID) != PROBLEM_ID
                or row.get("instance_id", data["instance_id"]) != data["instance_id"]):
            raise ValueError("Incorrect policy identity")
        digest = hashlib.sha256(instance.read_bytes()).hexdigest()
        if row.get("instance_sha256", digest if wrapped else None) != digest:
            raise ValueError("Incorrect policy input digest")
        if row.get("status", "optimal") != "optimal" or row.get("objective_sense", "min") != "min":
            raise ValueError("Incorrect inventory policy claim")
        if row["policy_encoding"] != ("zlib-base64 little-endian signed int32, increasing inventory "
                                      "at each age; -1 means purge"):
            raise ValueError("Unknown action encoding")
        display = row["objective_value"]
        if type(display) not in (str, int, float) or type(row.get("objective_exact", 0)) not in (str, int):
            raise ValueError("Expected a rational objective and optional decimal display")
        exact = Fraction(row.get("objective_exact", display))
        matches = float(exact) == display if type(display) is float else exact == Fraction(display)
        if not matches:
            raise ValueError("Conflicting exact and displayed policy costs")
        if "benchmark" in row:
            annotation = row["benchmark"]
            if (not isinstance(annotation, dict) or annotation.get("sense") != "min"
                    or annotation.get("type") != "optimal" or Fraction(annotation["value"]) != exact):
                raise ValueError("Conflicting benchmark annotation")
        # The packed checker requires the optimality claim and independently
        # proves it on every state before returning the verified objective.
        row = dict(row, status="optimal", objective_exact=str(exact))
        row = _restore_policy_certificate(data, row)
        wrapped = True
    if not strict_mode() and "actions_by_age" in row:
        # A fresh instance need not have a serialization hint. Verify the
        # complete packed certificate using the exact same admissible mesh
        # and Bellman tests as a registered packed input.
        from verify_solution import read_json, verify_inventory_mesh
        data = read_json(instance)
        if "mesh_encoding" not in data:
            encoding = ("zlib-base64 little-endian signed int32, increasing inventory "
                        "at each age; -1 means purge")
            if row.get("policy_encoding") != encoding:
                raise ValueError("Unknown action encoding")
            checks = []
            verify_inventory_mesh(data, row, checks)
            return {"passed": True, "checks": checks}
    if wrapped:
        solution = scratch / "submitted.json"
        solution.write_text(json.dumps(row, ensure_ascii=False, allow_nan=False), encoding="utf8")
    result = verify(instance, solution)
    if isinstance(result, dict) and result.get("passed") is True:
        for check in result.get("checks", ()):
            if isinstance(check, dict) and "initial_lower_and_upper" in check:
                from fractions import Fraction
                lo, hi = map(Fraction, check["initial_lower_and_upper"])
                if lo == hi:
                    result.update(objective_exact=str(lo), objective=float(lo))
                else:
                    result.update(verified_objective_interval=[str(lo), str(hi)])
                break
    return result if isinstance(result, dict) else {"passed": result}


def _restore_policy_certificate(data, row):
    """Recover the omitted renewal value from the submitted actions without optimizing."""
    import base64
    from functools import lru_cache
    import zlib
    from verify_solution import mesh_inventory
    g = mesh_inventory(data)
    np, F, points = g["np"], g["F"], g["endpoints"]
    if not isinstance(row["actions_by_age"], list) or len(row["actions_by_age"]) != g["k"]:
        raise ValueError("Inconsistent policy length")
    n = len(points)
    position = np.full(g["n"], -1, dtype=np.int64)
    position[points] = np.arange(n)
    tables = []
    for entry in row["actions_by_age"]:
        dec = zlib.decompressobj()
        try:
            raw = dec.decompress(base64.b64decode(entry, validate=True), 4*n + 1)
        except zlib.error as exc:
            raise ValueError("Invalid compressed policy") from exc
        if not dec.eof or dec.unused_data or len(raw) != 4*n:
            raise ValueError("Invalid action encoding")
        tables.append(np.frombuffer(raw, dtype="<i4"))

    @lru_cache(None)
    def recover(t, inventory):
        # Each continuation cost under a fixed policy is constant + slope * renewal_value.
        if t == g["k"]:
            return inventory * g["half"] * g["cr"], F(1)
        target = row["fresh_target_half_lots"] if t == 0 else int(tables[t][position[inventory]])
        if target == -1 and t:
            return inventory * g["half"] * g["cr"], F(1)
        if type(target) is not int or not inventory <= target < g["n"] or position[target] < 0:
            raise ValueError("Invalid renewal policy action")
        cost, slope = (target-inventory)*g["half"]*g["cu"], F(0)
        for demand, weight in zip(g["atoms"], g["weights"]):
            mass = F(weight, g["wd"])
            hold = min(target, demand)*g["q"][t]
            lost = max(0, demand-target)*g["penalty"]
            intercept, coefficient = recover(t+1, max(0, target-demand))
            cost += mass * (g["half"]*(hold+lost) + g["gamma"]*intercept)
            slope += mass * g["gamma"]*coefficient
        return cost, slope

    cost, slope = recover(0, 0)
    count = (g["k"]+1) * n
    return dict(row, instance_id=data["instance_id"], objective=row["objective_exact"],
                fresh_value=str(cost / (1-slope)), dimensions={"bellman_rows": count, "value_coordinates": count})


def strict_mode():
    import os
    return os.getenv("ORTOPIA_STRICT") == "1" or bool(os.getenv("ORTOPIA_OFFICIAL_DIR"))
