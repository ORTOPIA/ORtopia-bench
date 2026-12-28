"""P0458 executable online-policy checks for the registered, finite cases."""
import copy
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from policy_value import evaluate_independent, evaluate_small, small_reference, ReferenceUnavailable


def _actions(document):
    body = document.get("decisions", document)
    return body["variables"]["algorithm2_periods"]


def _legal(actions, data):
    h, b = data["B_h"], data["B_p"]
    if not isinstance(actions, list) or len(actions) != data["T"]:
        return False
    for step in actions:
        if not isinstance(step, dict) or set(step) != {"first_action", "second_action"}:
            return False
        a, s = step["first_action"], step["second_action"]
        if a not in ("a", "p", "r") or (s not in ("a", "r") if a == "p" else s is not None):
            return False
        h -= a == "a" or s == "a"
        b -= a == "p"
        if min(h, b) < 0:
            return False
    return True


def _run(script, raw, timeout, *, extract=False):
    # The caller must explicitly supply a trusted local Python file. Never
    # discover executables in a candidate JSON or in an instance directory.
    with TemporaryDirectory(prefix="probing-replay-") as root:
        work = Path(root)
        (work / "input").mkdir()
        (work / "input/instance.json").write_bytes(raw)
        (work / "solver.py").write_bytes(script)
        cmd = [sys.executable, "-I", "-B", "-X", "utf8"]
        if extract:
            cmd += [str(Path(__file__).with_name("extract_policy.py")), "solver.py", "input/instance.json"]
        else:
            cmd += ["solver.py", "input/instance.json", "answer.json"]
        run = subprocess.run(cmd, cwd=work, env=dict(os.environ, ORTOPIA_SECONDS_LEFT=str(timeout)),
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE if extract else subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, timeout=timeout, check=True)
        if extract:
            return json.loads(run.stdout)
        out = work / "answer.json"
        if out.is_symlink() or not out.is_file() or out.stat().st_size > 256 * 1024**2:
            raise ValueError("No regular replay output")
        doc = json.loads(out.read_bytes())
        if (doc.get("instance_sha256", hashlib.sha256(raw).hexdigest()) != hashlib.sha256(raw).hexdigest()
                or doc.get("problem_id", "P0458") != "P0458"):
            raise ValueError("Replay output bound to a different input")
        return _actions(doc)


def _variants(data):
    # t is time remaining. The first item to arrive is stored LAST.
    tr = data["trajectory"]
    for pos in range(data["T"]):
        for field in ("subtype", "public_type"):
            if field == "public_type" and pos == data["T"] - 1:
                continue
            old = tr[field][pos]
            size = data["m" if field == "subtype" else "n"]
            new = old % size + 1
            alt = copy.deepcopy(data)
            path = alt["trajectory"]
            path[field][pos] = new
            if field == "public_type" and "derived" in alt:
                counts = [[0] * size]
                for kind in path[field]:
                    counts.append(counts[-1].copy())
                    counts[-1][kind-1] += 1
                alt["derived"]["Z"] = counts
            if "q" in data:
                if data["q"][path["public_type"][pos]-1][path["subtype"][pos]-1] <= 0:
                    continue
                ix = 0
                for kind in reversed(path["public_type"]):
                    ix = ix * data["n"] + kind - 1
                if data["public_type_law"]["probabilities"][ix] <= 0:
                    continue
            yield field, pos, alt


def _witness(data, before, after, field, pos, alt):
    # Prior to the changed event both stages must agree. At that event,
    # a hidden subtype still cannot affect the decision whether to probe.
    for i, (left, right) in enumerate(zip(before, after)):
        current = data["T"] - i - 1
        if current < pos or (current == pos and field == "public_type"):
            break
        if left["first_action"] != right["first_action"]:
            stage = "first_action"
        elif current > pos and left["second_action"] != right["second_action"]:
            stage = "second_action"
        else:
            continue
        return dict(period=i+1, time_remaining=current+1, stage=stage, changed_field=field,
                    changed_array_index=pos, revealed_in_period=data["T"]-pos,
                    before=data["trajectory"], after=alt["trajectory"],
                    original_action=left, alternate_action=right)


def _table(rows, data):
    # Each state is [time remaining, hires, probes, one-based type, first, seconds].
    if not isinstance(rows, list):
        raise ValueError("Expected an online decision table")
    table = {}
    limits = (data["T"], data["B_h"], data["B_p"], data["n"])
    for row in rows:
        if not isinstance(row, list) or len(row) != 6:
            raise ValueError("Invalid online decision row")
        if any(type(x) is not int or x < lo or x > hi
               for x, lo, hi in zip(row[:4], (1, 0, 0, 1), limits)):
            raise ValueError("Invalid state coordinates")
        key = tuple(row[:4])
        if key in table:
            raise ValueError("Duplicate online decision")
        a, seconds = row[4:]
        if a not in ("a", "p", "r") or (a != "p" and seconds is not None):
            raise ValueError("Invalid first/second action pair")
        if a == "p" and (not isinstance(seconds, list) or len(seconds) != data["m"]
                         or any(s not in ("a", "r") for s in seconds)):
            raise ValueError("Expected accept/reject for each subtype after probing")
        table[key] = a, seconds

    def decide(t, h, b, j):
        if (t, h, b, j+1) not in table:
            raise LookupError("Missing reachable policy state")
        return table[t, h, b, j+1]
    return decide


def _matches(data, actions, decide):
    h, b = data["B_h"], data["B_p"]
    for i, step in enumerate(actions):
        t = data["T"] - i
        tr = data["trajectory"]
        a, seconds = decide(t, h, b, tr["public_type"][t-1]-1)
        s = seconds[tr["subtype"][t-1]-1] if a == "p" else None
        if (a, s) != (step["first_action"], step["second_action"]):
            return False
        h -= a == "a" or s == "a"
        b -= a == "p"
    return True


def audit(result, instance, packet, tier, solver, timeout):
    """Keep path and policy claims separate. Failed extraction proves nothing."""
    data = json.loads(instance.read_bytes())
    actions = _actions(packet)
    variables = packet.get("decisions", packet)["variables"]
    checks = [(data, actions)]
    result.update(policy_verified=None, nonanticipativity_passed=None,
                  path_feasibility_passed=True, policy_replays=0)
    if solver is None and "online_policy" not in variables:
        return dict(result, reason="Budget-feasible path only. Provide a trusted solver for online checks "
                                   "or an explicit online_policy table.")
    if solver is not None:
        script = solver.read_bytes()
        result["policy_solver_sha256"] = hashlib.sha256(script).hexdigest()
        raw = instance.read_bytes()
        if _run(script, raw, timeout) != actions:
            return dict(result, reason="Solver replay does not reproduce the submitted actions")
        # Use the same serialization on both sides. Otherwise a change to
        # whitespace alone can be mistaken for a change in the observation.
        def encode(d):
            return (json.dumps(d, separators=(",", ":"), ensure_ascii=False,
                               allow_nan=False) + "\n").encode("utf8")
        control = encode(data)
        if control != raw and _run(script, control, timeout) != actions:
            return dict(result, reason="Replay changes with input serialization alone")
        for field, pos, alt in _variants(data):
            other = encode(alt)
            trial = _run(script, other, timeout)
            if not _legal(trial, alt):
                return dict(result, reason="Counterfactual replay did not yield a valid path")
            result["policy_replays"] += 1
            witness = _witness(data, actions, trial, field, pos, alt)
            if witness:
                if (_run(script, control, timeout) != actions or _run(script, other, timeout) != trial):
                    return dict(result, reason="Nondeterministic replays cannot certify a timing violation")
                return dict(result, passed=False, feasibility_passed=False, policy_verified=False,
                            nonanticipativity_passed=False, category="nonanticipativity_violation",
                            verification_scope="Nonanticipativity under a paired change of observation",
                            counterexample=witness, check_completed=True, format_passed=True,
                            reason="The action changes before the altered observation is available.")
            checks.append((alt, trial))
    rows = variables.get("online_policy")
    extracted = solver is not None and "online_policy" not in variables
    if extracted:
        try:
            rows = _run(script, raw, timeout, extract=True)
        except subprocess.CalledProcessError:
            return dict(result, reason="No counterexample on the replayed paths. Cannot extract a "
                                       "finite policy. Supply an explicit online_policy table.")
    try:
        decide = _table(rows, data)
        if not all(_matches(d, a, decide) for d, a in checks):
            return dict(result, reason="State policy and submitted or replayed actions differ")
        if tier == "small":
            evidence = evaluate_small(data, decide, small_reference(data))
        else:
            evidence = evaluate_independent(data, decide)
    except LookupError as err:
        return dict(result, reason=str(err))
    except ReferenceUnavailable as err:
        return dict(result, category="reference_unavailable", reason=str(err))
    except ValueError as err:
        if extracted:
            return dict(result, reason=f"Could not certify extracted policy: {err}")
        return dict(result, passed=False, category="invalid_policy", reason=str(err), check_completed=True,
                    feasibility_passed=False)
    value, baseline = evidence["candidate_exact"], evidence["reference_exact"]
    return dict(result, passed=True, feasibility_passed=True, objective_verified=True,
                check_completed=True, policy_verified=True, nonanticipativity_passed=True,
                category="online_policy_checked", policy_evaluation=evidence,
                objective_kind="expected_reward", objective_scope="unconditional_online_policy",
                verified_objective=evidence["candidate_expected"], objective_exact=value,
                reference_policy_exact=baseline, reference_passed=Fraction(value) >= Fraction(baseline),
                verification_scope="Reachable states of the finite decision table under the joint law",
                reason="Expected rewards recomputed for both policies. No claim of global optimality.")
