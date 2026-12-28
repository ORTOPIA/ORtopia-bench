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
    proof = data.get("proof", metadata.get("proof"))
    if proof is None and row["tier"] == "large":
        # The compact large certificate omits the paper's common proof text.
        # The same text is already published with the small certificate.
        proof = runtime.read(runtime.ROOT / "solutions/small/I001/proof.json")["proof"]
    candidate["proof"] = proof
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


def _full_grid(problem, candidate):
    """Read complete stock-major tables without guessing an unstated order."""
    from fractions import Fraction
    import json
    import verify

    w = candidate["witness"]
    r = problem["review"]
    lead = r["lead_steps"]
    scope = w["scope"]
    _require(isinstance(scope, str) and (scope in ("finite_periodic_review_inventory",
                      "Auxiliary finite review DP on all reachable pre-action states")
             or scope.lower().startswith(("finite review model only,", "exact finite review surrogate only;"))),
             "Full tables must explicitly describe the finite review model")
    encoding = w["decoding"]
    padded = (f"One word per period from 0. Sort (stock ticks, {lead - 1} pending order ticks "
              "oldest first) lexicographically; pad absent orders with zeros. Stock excludes the "
              "initial profile and deterministic drift. Zero-based alphabet index = 9*up+down.")
    stock_first = ("One word per period, states lexicographic (net stock ticks, outstanding order "
                   "ticks oldest first), alphabet index = up*(down_limit+1)+down. Stock starts at "
                   "tick zero, moves by -down + next arrival + shock (-1,0,1).")
    _require(isinstance(encoding, str) and (encoding in ("stock_ticks_then_oldest_first", padded)
             or encoding.startswith(stock_first)
             or encoding.startswith("One word per period, ordered by increasing net stock tick offset then "
                                    "lexicographic pending up ticks oldest first. Alphabet index=9*up+down. ")),
             "Unknown full-grid stock/queue order or action code")
    _require(w["action_alphabet"] == verify._ALPHABET, "Incorrect policy alphabet")
    _require(not any(k in candidate for k in ("decisions", "policy", "operation", "result")),
             "Ambiguous additional decision payload")
    layers, variables, constraints = verify._dimensions(r["periods"], lead)
    _require((variables, constraints) == (problem["variables"], problem["constraints"]),
             "Recomputed dimensions differ")
    words = w["policy_words"]
    _require(type(words) is list and len(words) == len(layers), "Wrong number of policy layers")
    sizes = [(hi - lo + 1) * len(qs) for lo, hi, qs, _ in layers]
    # Budget one character per registered state in addition to the metadata limit.
    _require(len(json.dumps(candidate, allow_nan=False, separators=(",", ":"))) < sum(sizes) + 1000000,
             "Full policy exceeds its registered table size and metadata limit")
    verify._integer_list(w["support_sizes"], sizes, "full policy layer sizes")
    # The native evaluator orders reachable states by (queue, stock). Queue
    # integers are fixed-width base-3 strings with the oldest digit first.
    # Keep every submitted action on support and validate the other cells too.
    reachable = {(0, 0)}
    divisor = 3 ** (lead - 2)
    compact = []
    for t, ((lo, hi, queues, n_up), word) in enumerate(zip(layers, words)):
        _require(type(word) is str and len(word) == sizes[t],
                 f"Wrong full state count at period {t}")
        _require(set(word) <= set(verify._ALPHABET[:9 * n_up]),
                 f"Unknown action or ineligible late order at period {t}")
        rows = {queue: j for j, queue in enumerate(queues)}
        actions = []
        following = set()
        for queue, stock in sorted(reachable):
            _require(queue in rows and lo <= stock <= hi, f"State outside layer {t}")
            char = word[(stock - lo) * len(queues) + rows[queue]]
            actions.append(char)
            up, down = divmod(verify._ALPHABET.index(char), 9)
            next_queue = 3 * (queue % divisor) + up
            center = stock - down + queue // divisor
            following.update((next_queue, center + shock) for shock in (-1, 0, 1))
        compact.append("".join(actions))
        reachable = following
    initial = w["initial_action_ticks"]
    if isinstance(initial, dict):
        initial = [initial["upward"], initial["downward"]]
    verify._integer_list(initial, divmod(verify._ALPHABET.index(compact[0]), 9), "initial action")
    costs = verify._costs(problem, layers, lead)
    attained = verify._evaluate(compact, layers, lead, *costs, None)
    optimum, _ = verify._exact_optimum(layers, lead, *costs, False)

    # The review objective integrates holding costs across receipt dates.
    # A continuous estimate or a different finite step cost cannot replace it.
    exact = w.get("exact_value")
    exact_ok = False
    if isinstance(exact, str):
        import re
        if re.fullmatch(r"-?[0-9]{1,2048}/[1-9][0-9]{0,2047}", exact):
            exact_ok = Fraction(exact) == attained
    elif isinstance(exact, dict):
        num, den = exact.get("numerator"), exact.get("denominator")
        exact_ok = type(num) is int and type(den) is int and den > 0 and Fraction(num, den) == attained
    if scope == "finite_periodic_review_inventory" and exact_ok:
        # Apply the original proof, tie rule, value and bound checks as well.
        native = dict(w, policy_words=compact, support_sizes=list(map(len, compact)),
                      initial_action_ticks=dict(zip(("upward", "downward"), initial)),
                      exact_value=dict(numerator=attained.numerator, denominator=attained.denominator))
        report = _assess(problem, dict(candidate, witness=native))
        if report.get("passed") is True:
            return report
        reason = report["reason"]
    else:
        reason = ("Full policy replayed on the registered finite grid. "
                  "Continuous controls and values are outside this certificate.")
        if not exact_ok:
            reason += " Witness cost missing or different from the receipt-segment replay."
    return dict(passed=False, feasibility_passed=True, objective_verified=False,
                claim_verified=False, optimality_passed=None, category="claim_rejected",
                objective_recomputed=float(attained), recomputed_objective_exact=str(attained),
                finite_optimum_exact=str(optimum), decision_attains_finite_optimum=attained == optimum,
                verification_scope="Registered finite periodic-review inventory only",
                states_checked=constraints, reachable_states=sum(map(len, compact)), reason=reason)


def _assess(problem, candidate):
    from verify import verify

    report = verify(problem, candidate, [])
    certified = candidate["claim"] == "finite_optimal" and report.get("passed") is True
    if not certified and candidate["claim"] == "finite_optimal":
        # Keep every primal field and declared bound during the weaker replay.
        report = verify(problem, dict(candidate, claim="feasible"), [])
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
        optimality_passed=True if certified else None,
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
        _verify_claims(candidate)
        witness = candidate["witness"]
        words = witness.get("policy_words")
        if ("decoding" in witness and isinstance(words, list) and len(words) > 1
                and isinstance(words[1], str) and len(words[1]) > 3):
            return _full_grid(problem, candidate)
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

    if not (d.get("review") == "continuous" and "lead_time" in d["parameters"]):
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
            isinstance(v, dict) and set(v) == {"down", "up", "times"},
            "Expected exactly the documented decision fields",
        )
        result = {
            "passed": True,
            "category": "feasible",
            "scope": "deterministic step adjustment policies",
            "optimality_checked": False,
        }
        n = len(v["times"])
        times = _numbers(v["times"], n)
        _require(
            n > 0 and times[0] == 0 and all(a < b for a, b in zip(times, times[1:])),
            "Invalid time sequence",
        )
        for name in ("up", "down"):
            x = _numbers(v[name], n)
            _require(
                x[0] >= 0 and all(a <= b for a, b in zip(x, x[1:])),
                "Cumulative controls must be nondecreasing",
            )
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
