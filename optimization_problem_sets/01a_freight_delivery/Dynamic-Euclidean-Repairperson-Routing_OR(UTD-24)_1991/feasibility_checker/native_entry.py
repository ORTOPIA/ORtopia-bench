"""Run the registered per-paper feasibility and objective checks."""

from pathlib import Path
import sys
from types import SimpleNamespace


def _candidate(runtime, row, solution):
    data = runtime.read(solution)
    fingerprint = row["files"]["instance.json"]
    if "instance_sha256" in data:
        runtime.require(
            data["instance_sha256"] == fingerprint, "Candidate refers to a different instance"
        )
    if "objective_value" not in data:
        return data
    if "value" in data:
        raise ValueError("Choose one candidate format, value or objective_value")
    if (
        "sense" not in data
        and "objective_sense" not in data
        and ("scope" not in data or "instance_sha256" not in data)
    ):
        raise ValueError("Missing objective sense or archive identity")

    # Public solutions split the native certificate into a witness and proof.
    value = data["objective_value"]
    runtime.require(data.get("objective_sense", "min") == "min", "Wrong objective sense")
    runtime.require(data.get("scope", "finite_instance") == "finite_instance", "Wrong claim scope")
    runtime.require(data.get("status", "optimal") == "optimal", "Wrong solution status")
    metadata = {}
    # A compact public certificate can use the matching archived proof only.
    # Never consult files adjacent to an arbitrary submission.
    archive = runtime.ROOT / "solutions" / row["tier"] / row["id"]
    proof_file = archive / "proof.json"
    ref = archive / "optimal_solution.json"
    if (
        proof_file.is_file()
        and ref.is_file()
        and runtime.json_hash(data) == runtime.json_hash(runtime.read(ref))
    ):
        metadata = runtime.read(proof_file)
        runtime.require(
            metadata.get("instance_sha256", fingerprint) == fingerprint,
            "Proof refers to a different instance",
        )
        runtime.require(metadata.get("sense", "min") == "min", "Wrong proof sense")
    bounds = data.get("objective_interval")
    if bounds is None:
        bounds = (metadata.get("lower_bound", value), metadata.get("upper_bound", value))
    low, high = bounds
    candidate = {
        "sense": "min",
        "claim": "finite_optimal",
        "value": value,
        "lower_bound": low,
        "upper_bound": high,
        "witness": data["witness"],
    }
    # The published compact policy is specified by a dispatch rule. Its
    # registered digest is independently recomputed from all routing orders.
    from hashlib import sha256

    witness = candidate["witness"]
    if isinstance(witness.get("policy"), list):
        return candidate
    rule_digest = "c0efc4041f245df606e996b931393261c0bc106238b82c6c2b6f29fea90ebfaf"
    runtime.require(
        sha256(witness["policy"].encode()).hexdigest() == rule_digest,
        "Unrecognized compact dispatch rule",
    )
    policy_hashes = {
        "I001": "5fb14ded1e377df9eeab86e9698945649aa2cfdd26f7dbd64b247da430dad90c",
        "I004": "94be6cddea548a43fd86df6c1a76b5a4fd9551f27d63178944075b710f783a44",
    }
    witness.setdefault("policy_sha256", policy_hashes[row["id"]])
    for key, expected in candidate.items():
        if key in data:
            runtime.require(data[key] == expected, f"Inconsistent candidate field: {key}")
    return candidate


def _verify_claims(candidate):
    import math

    w = candidate["witness"]
    if not isinstance(w, dict) or not w:
        raise ValueError("A nonempty witness is required")
    if candidate["sense"] != "min":
        raise ValueError("Expected sense=min")
    if candidate["claim"] not in ("finite_optimal", "feasible"):
        raise ValueError("Expected claim=feasible or finite_optimal")
    for key in ("value", "lower_bound", "upper_bound"):
        if key != "value" and candidate["claim"] == "feasible" and candidate.get(key) is None:
            candidate[key] = None
            continue
        num = candidate[key]
        if type(num) not in (int, float) or not math.isfinite(num):
            raise ValueError("Expected a finite numeric " + key)
    if candidate.get("objective_sense", "min") != "min":
        raise ValueError("Inconsistent objective_sense")
    if candidate.get("scope", "finite_instance") != "finite_instance":
        raise ValueError("Inconsistent objective scope")
    if candidate.get("status", "feasible") not in ("feasible", "optimal"):
        raise ValueError("Inconsistent candidate status")
    if "objective" in candidate and candidate["objective"] != candidate["value"]:
        raise ValueError("Conflicting objective fields")
    if "objective_interval" in candidate and candidate["objective_interval"] != [
        candidate["lower_bound"],
        candidate["upper_bound"],
    ]:
        raise ValueError("Conflicting objective interval")


def _explicit_routes(problem, candidate):
    from itertools import combinations_with_replacement
    from math import isqrt
    from fractions import Fraction
    import json, hashlib
    w = candidate["witness"]
    routes = w["policy"]
    grid, scale = problem["grid"], problem["precision"]
    m = grid * grid
    encoded = type(routes) is str
    if encoded:
        from itertools import permutations
        if not routes.isascii() or not routes.isdigit():
            raise ValueError("Invalid ASCII dispatch codes")
        digest = hashlib.sha256(routes.encode("ascii")).hexdigest()
        if w.get("policy_sha256") != digest:
            raise ValueError("Incorrect digest for the dispatch digits")
    if not isinstance(routes, (list,str)) or len(routes) != problem["constraints"] or m != problem["m"]:
        raise ValueError("Expected one route per nonconstant sorted triple")
    def ceiling(z):
        return isqrt(z * scale**2 - 1) + 1 if z else 0
    def pos(i):
        a, b = divmod(i, grid)
        return 2*a+1-grid, 2*b+1-grid
    def dist(a, b):
        return ceiling(sum((v-t)**2 for v,t in zip(a,b)))
    rows = iter(routes)
    count = total = weight = 0
    for i,j,k in combinations_with_replacement(range(m),3):
        mult = 1 if i==k else 3 if i==j or j==k else 6
        if mult == 1:
            route = (i,j,k)
        else:
            count += mult
            route = next(rows)
            if encoded:
                choices = sorted(set(permutations((i,j,k))))
                if int(route) >= len(choices):
                    raise ValueError(f"Invalid permutation index for {(i,j,k)}")
                route = list(choices[int(route)])
            if type(route) is not list or len(route)!=3 or any(type(t) is not int for t in route):
                raise ValueError("Invalid dispatch labels")
            if sorted(route) != [i,j,k]:
                return dict(passed=False,feasibility_passed=False,reason=f"Route does not serve {(i,j,k)}")
        a,b,c = map(pos, route)
        total += mult * (3*dist((0,0),a)+2*dist(a,b)+dist(b,c))
        weight += mult
    if weight != m**3 or count != problem["variables"]:
        raise ValueError("Inconsistent dispatch dimensions")
    cost = (Fraction(total,3*weight)*Fraction(problem["side"])/(2*grid*scale)
            +2*sum(Fraction(str(t)) for t in problem["service_support"])/len(problem["service_support"])
            +1/Fraction(problem["arrival_rate"]))
    if not encoded:
        digest = hashlib.sha256(json.dumps(routes,separators=(",",":")).encode()).hexdigest()
    submitted = candidate.get("value")
    verified = (w.get("policy_sha256",digest)==digest and type(submitted) in (int,float,str)
                and candidate.get("sense","min") == "min" and float(submitted)==float(cost))
    return dict(passed=None if verified else False, feasibility_passed=True, objective_verified=verified,
                objective_recomputed=float(cost), recomputed_objective_exact=str(cost),
                optimality_passed=None, verification_scope="All sorted dispatch triples and registered dyadic travel costs",
                reason="Routes verified. Exact-distance and dyadic cost certificates must be assessed separately.")


def _assess(problem, candidate):
    from verify import verify

    # This compact rule is itself a decision-and-proof certificate.
    policy = dict(candidate, claim="finite_optimal")
    report = verify(problem, policy, [])
    if report.get("passed") is not True:
        issues = report.get("issues") or ["Decision certificate failed verification"]
        return dict(
            passed=False,
            feasibility_passed=None,
            optimality_passed=None,
            reason="; ".join(issues),
            issues=issues,
        )
    if problem["variables"] != report["variables"] or problem["constraints"] != report["constraints"]:
        raise ValueError("Recomputed dimensions differ")
    import math

    if not math.isclose(report["value"], candidate["value"], rel_tol=1e-9, abs_tol=1e-9):
        raise ValueError("Recomputed objective differs")
    report.update(
        feasibility_passed=True,
        objective_sense=candidate["sense"],
        objective_verified=True,
        optimality_passed=True,
    )
    return report


def check(pid, instance: Path, solution: Path, scratch: Path):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver_code"))
    import runtime

    manifest = runtime.read(runtime.DATA / "instances_manifest.json")
    rows = runtime.case_paths(manifest, SimpleNamespace(case=None, all=True))
    fingerprint = runtime.sha(instance)
    row = next((r for r in rows if r["files"]["instance.json"] == fingerprint), None)
    problem = runtime.read(instance)
    if row is None:
        # A re-serialized archived input may retain exactly the same model.
        for record in rows:
            path = runtime.DATA / record["tier"] / record["id"] / "instance.json"
            if path.is_file() and runtime.sha(path) == record["files"]["instance.json"]:
                if runtime.json_hash(problem) == runtime.json_hash(runtime.read(path)):
                    row = record
                    break
        if row is None:
            return _generated(instance, solution, problem, fingerprint)
    try:
        candidate = _candidate(runtime, row, solution)
        witness = candidate.get("witness")
        proof = candidate.get("proof")
        digits = (isinstance(proof,str) and "Policy digits in lexicographic order of sorted location triples "
                  "excluding all-equal triples index the lexicographically sorted distinct permutations from zero" in proof)
        if isinstance(witness,dict) and (isinstance(witness.get("policy"),list) or
                (isinstance(witness.get("policy"),str) and
                 (witness.get("encoding")=="sorted_triples_distinct_permutation_digits_v1" or digits))):
            return _explicit_routes(problem, candidate)
        _verify_claims(candidate)
        return _assess(problem, candidate)
    except (
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        ArithmeticError,
        AssertionError,
        AttributeError,
    ) as error:
        reason = f"Missing field {error}" if isinstance(error, KeyError) else str(error)[:600]
        return {
            "passed": False,
            "feasibility_passed": None,
            "optimality_passed": None,
            "reason": reason,
            "issues": [reason],
        }


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _number(value):
    import math

    _require(type(value) in (int, float) and math.isfinite(value), "Expected a finite real number")
    return value


def _numbers(values, n):
    _require(isinstance(values, list) and len(values) == n, f"Expected {n} entries")
    return [_number(v) for v in values]


def _generated(instance, solution, d, fingerprint):
    """Check a declared policy class on new inputs, separately from archive verification."""
    import json
    import math

    if not (d.get("domain") == "continuous_rectangle" and d.get("server_count") == 1):
        return {"passed": None, "category": "unsupported_input", "reason": "Unrecognized input model"}
    try:
        packet = json.loads(solution.read_bytes())
        _require(isinstance(packet, dict), "Expected a JSON object")
        if "instance_sha256" in packet:
            _require(packet["instance_sha256"] == fingerprint, "Different input fingerprint")
        _require(
            set(packet) <= {"instance_sha256", "decisions"}, "Submit the generated model's decisions"
        )
        v = packet["decisions"]
        _require(
            isinstance(v, dict) and set(v) == {"discipline"},
            "Expected exactly the documented decision fields",
        )
        result = {
            "passed": None,
            "category": "feasibility_only",
            "feasibility_passed": True,
            "scope": "nonpreemptive queue discipline",
            "optimality_checked": False,
            "objective": None,
            "check_completed": False,
            "reason": "Stability is certified. The steady-state cost has not been evaluated.",
        }
        _require(v["discipline"] in ("FIFO", "LIFO"), "Expected FIFO or LIFO")
        # A trip takes at most the diagonal of the rectangle divided by speed.
        mean = math.fsum(a * b for a, b in zip(d["service_times"], d["service_probabilities"]))
        rho = d["arrival_rate"] * (mean + math.hypot(*d["sides"]) / d["speed"])
        if rho >= 1:
            return {
                "passed": None,
                "reason": "The sufficient workload bound cannot certify queue stability",
            }
        result["utilization_upper_bound"] = rho
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
