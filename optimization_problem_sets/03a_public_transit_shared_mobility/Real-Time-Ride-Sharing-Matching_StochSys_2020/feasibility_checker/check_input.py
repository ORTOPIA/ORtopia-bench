"""Input identity, array integrity, and routing for one optimization problem."""
from __future__ import annotations
import argparse
import contextlib
import hashlib
import io
import json
import math
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory


class InputError(ValueError):
    pass


class SubmissionError(ValueError):
    pass


def digest(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for block in iter(lambda: stream.read(4 * 1024**2), b""):
            h.update(block)
        return h.hexdigest()


def pairs(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("Duplicate property")
    return result


def number(value):
    out = float(value)
    if not math.isfinite(out):
        raise ValueError("Nonfinite JSON number")
    return out


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=pairs, parse_float=number,
                      parse_constant=number)


def link(source, dest):
    try:
        dest.symlink_to(source.resolve())
    except OSError:
        shutil.copyfile(source, dest)


def identify(instance, cases, registered, scratch):
    raw = instance.read_bytes()
    wanted = {r[2] for r in cases.values()} | {registered[0]}
    actual = hashlib.sha256(raw).hexdigest()
    if actual in wanted or b"\n" not in raw:
        return actual, instance, False
    # Only use a normalized file if its digest matches a known original exactly.
    lf = raw.replace(b"\r\n", b"\n")
    for normalized in (lf, lf.replace(b"\n", b"\r\n")):
        fingerprint = hashlib.sha256(normalized).hexdigest()
        if fingerprint not in wanted:
            continue
        dest = scratch / "normalized"
        dest.mkdir()
        for p in instance.parent.iterdir():
            if p.is_file() and p.name != instance.name and p.suffix not in (".py", ".pyc"):
                link(p, dest / p.name)
        (dest / instance.name).write_bytes(normalized)
        return fingerprint, dest / instance.name, True
    return actual, instance, False


def arrays(instance, scratch, expected):
    source = instance.with_name("data.npz")
    if not source.is_file():
        manifest = source.with_name("data.npz.parts.json")
        if not manifest.is_file():
            raise InputError("Missing data.npz next to the instance")
        record = read(manifest)
        if record.get("sha256") != expected or not record.get("parts"):
            raise InputError("Wrong data.npz fragment manifest")
        source = scratch / "data.npz"
        with source.open("xb") as output:
            for n, entry in enumerate(record["parts"], 1):
                name = f"data.npz.part{n:04d}"
                part = instance.with_name(name)
                if entry["name"] != name or part.stat().st_size != entry["size"] or digest(part) != entry["sha256"]:
                    raise InputError("Fragment failed validation: " + name)
                with part.open("rb") as stream:
                    shutil.copyfileobj(stream, output, length=4194304)
    if digest(source) != expected:
        raise InputError("Input array fingerprint mismatch")
    return source


# Only use senses documented for this particular tier. A paper may use
# opposite directions on the empirical and synthetic data.
PUBLISHED_SENSES = {'large': 'pathwise_vector', 'real': 'max'}


def _number(x):
    """Read numeric values returned by mathematical verifiers, including rationals."""
    from fractions import Fraction
    import re
    try:
        if hasattr(x, "item") and getattr(x, "ndim", None) == 0:
            x = x.item()
        if type(x) is int:
            return x
        if type(x) is float:
            return x if math.isfinite(x) else None
        if isinstance(x, dict) and set(x) == {"numerator", "denominator"}:
            n, d = x["numerator"], x["denominator"]
            if type(n) is not int or type(d) is not int:
                return None
            q = Fraction(n, d)
        elif isinstance(x, str) and len(x) <= 200:
            if not re.fullmatch(r"[+-]?(?:\d+/[1-9]\d*|(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d{1,3})?)", x.strip()):
                return None
            q = Fraction(x)
        else:
            return None
        if q.denominator == 1:
            return q.numerator
        out = float(q)
        return out if math.isfinite(out) else None
    except (ValueError, ArithmeticError):
        return None


def _consistent(a, b):
    if type(a) is type(b) is int:
        return a == b
    try:
        return abs(a - b) <= 1e-3 and math.isclose(a, b, rel_tol=1e-8, abs_tol=1e-6)
    except OverflowError:
        return False


def validate_submission(packet, cases, tier, info, state):
    """Check metadata, never using a submission to select the model or objective."""
    labels = {str(info[key]) for key in ("id", "instance_id", "case", "case_id")
              if type(info.get(key)) in (str, int)}
    if tier:
        labels.add(cases[tier][0])
    for key in ("case", "case_id", "instance_id"):
        if key in packet and labels and (type(packet[key]) not in (str, int)
                                        or str(packet[key]) not in labels):
            state["instance_matched"] = False
            raise SubmissionError(f"Wrong {key} for the selected instance")
    chosen = tier or info.get("scale") or info.get("tier")
    for key in ("scale", "tier"):
        if key in packet and chosen and packet[key] != chosen:
            state["instance_matched"] = False
            raise SubmissionError(f"Wrong {key} for the selected input")
    state["instance_matched"] = True if tier else None
    if "status" in packet:
        status = packet["status"]
        if isinstance(status, str):
            status = status.lower()
        allowed = {"optimal", "feasible", "reference", "candidate", "verified", "incumbent",
                   "feasible_not_proven_optimal", "feasible_heuristic", "time_limit_feasible",
                   "time_limit", "completed", "exact_optimal", "certified_global_interval",
                   "analytic_global_optimum_certified", "analytic_fixed_band_profit_global_optimum"}
        if not tier and state["problem_id"] == "P0491":
            allowed.add("conflicting_printed_no_sale_dynamics")
        if not tier and state["problem_id"] == "P0172":
            allowed.update(("2", 2))
        if type(status) not in (str, int) or status not in allowed:
            raise SubmissionError("Invalid status for a submitted decision")
    if packet.get("no_decisions") is True:
        raise SubmissionError("Expected a decision, not a no_decisions record")
    direction = PUBLISHED_SENSES.get(tier)
    if not direction:
        for key in ("objective_sense", "sense", "direction"):
            if info.get(key) in ("min", "max", "pathwise_vector"):
                direction = info[key]
                break
    declared = [packet[key] for key in ("sense", "objective_sense", "direction") if key in packet]
    if declared and (declared[0] not in ("min", "max", "pathwise_vector")
                     or any(v != declared[0] for v in declared)
                     or (direction and declared[0] != direction)):
        raise SubmissionError("Invalid or conflicting objective sense")
    exact = _number(packet.get("objective_exact"))
    if exact is not None:
        for key in ("objective_value", "value", "objective"):
            scalar = _number(packet.get(key))
            if scalar is not None and not _consistent(scalar, exact):
                raise SubmissionError("Conflicting objective_exact and " + key)
    # Optional duplicate scalar fields must agree. Preserve non-scalar model payloads.
    if "objective" in packet and ("objective_value" in packet or "value" in packet):
        a = _number(packet["objective"])
        b = _number(packet.get("objective_value", packet.get("value")))
        if a is None or b is None or not _consistent(a, b):
            raise SubmissionError("Conflicting objective fields")
    return direction


def measured_objective(report):
    """Read only verifier-owned results. Do not walk arbitrary diagnostics or decisions."""
    kind = str(report.get("objective_kind", "")).lower()
    if (report.get("objective_verified") is False or report.get("objective_checked") is False
            or "bound" in kind or report.get("bound_type") or report.get("model_conflict")
            or report.get("check_completed") is False or report.get("official_replay") is False
            or report.get("category") == "model_conflict"):
        return None
    for name in ("objective_recomputed", "recomputed_objective", "objective_original",
                 "original_objective", "objective_exact", "exact_objective",
                 "exact_policy_value", "objective", "value", "objective_value",
                 "details.checks.objective_recomputed", "details.objective_recomputed",
                 "details.recomputed_objective", "details.original_objective_recomputed",
                 "details.details.objective_recomputed", "details.objective",
                 "details.details.business_replay.objective_recomputed",
                 "details.objective_forward_evaluation", "submitted_profit", "policy_reward"):
        item = report
        for part in name.split("."):
            item = item.get(part) if isinstance(item, dict) else None
        value = _number(item)
        if value is not None:
            return value
    return None


def separate_verdict(report, packet, direction, pid):
    category = report.get("category") or report.get("state")
    accepted = report["passed"]
    detail = report.get("reason") or report.get("error") or ""
    if "feasibility_passed" not in report:
        if accepted is True:
            report["feasibility_passed"] = True
        elif accepted is False and (category in ("infeasible", "constraint_violation")
                or detail in ("Feasibility checks failed", "A mathematical constraint failed",
                              "constraint violation", "Generated constraints failed")
                or str(detail).startswith(("Ramp-down limit exceeded", "Ramp-up limit exceeded"))):
            report["feasibility_passed"] = False
        else:
            # Invalid encodings and incomplete checks do not prove infeasibility.
            report["feasibility_passed"] = None
    feasible = report["feasibility_passed"]
    if direction:
        report.setdefault("objective_sense", direction)
    report["sense_verified"] = bool(direction) if direction else None
    if isinstance(detail, str) and detail.startswith(("ModuleNotFoundError:", "ImportError:", "FileNotFoundError:")):
        report.update(passed=None, feasibility_passed=None, optimality_passed=None,
                      category="missing_dependency", check_completed=False, reason=detail)
        return report
    if accepted is False and str(detail).startswith(("Missing field ", "Invalid padding", "Invalid length",
                                                    "Expected sense=", "Expected a finite numeric ")):
        report["format_passed"] = False
    if accepted is True and feasible is False:
        report.update(passed=False, reason="Mathematical feasibility check failed")
    if report.get("global_finite_optimality_proven") is True and feasible is True:
        report.setdefault("optimality_passed", True)
        report.setdefault("optimality_scope", "finite_instance")
    if feasible is not True:
        report["optimality_passed"] = None
        return report
    sub = report.get("details")
    if isinstance(sub, dict) and sub.get("optimality_checked") is True and type(sub.get("optimality_passed")) is bool:
        report.setdefault("optimality_passed", sub["optimality_passed"])
    if str(packet.get("status", "")).lower() in ("optimal", "exact_optimal"):
        report["optimality_claimed"] = True
        report["claim_verified"] = report.get("optimality_passed")
    score = measured_objective(report)
    if score is not None:
        report["verified_objective"] = score
        report.setdefault("objective_verified", True)
    else:
        report.setdefault("objective_verified", None)
    # Distinguish a conflicting optional score from the feasibility of the actual decision.
    if report["passed"] is True:
        for key in ("sense", "objective_sense", "direction"):
            if key in packet and report.get("objective_sense") and packet[key] != report["objective_sense"]:
                report.update(passed=False, format_passed=False, reason="Objective direction differs")
        if score is not None:
            for key in ("objective", "objective_value", "value"):
                if key not in packet or (key == "objective_value" and isinstance(packet[key], (dict, list))):
                    continue
                if key == "objective_value" and packet[key] is None and pid == "P0523":
                    continue
                val = _number(packet[key])
                if val is None or not _consistent(val, score):
                    report.update(passed=False, objective_verified=False,
                                  reason=f"Reported {key} differs from the recomputed objective")
    if report.get("claim_verified") is not None and report["passed"] is False:
        report["claim_verified"] = False
    return report


def finish_verdict(report):
    reason = report.get("reason") or report.get("error")
    category = report.get("category") or report.get("state")
    if category in ("format_error", "malformed", "input_mismatch"):
        report.setdefault("format_passed", False if category != "input_mismatch" else None)
    report.setdefault("format_passed", True if report["passed"] is True else None)
    if report.get("passed") is False and not reason and not report.get("issues"):
        report["reason"] = reason = "Decision did not pass the model checks. See the checker details."
    for key in ("feasibility_passed", "optimality_passed", "objective_verified"):
        report.setdefault(key, None)
    if reason and not report.get("issues") and report["passed"] is False:
        report["issues"] = [str(reason)[:600]]
    return report


def invalid(message):
    return dict(passed=False, check_completed=False, category="format_error", reason=message)


def incomplete(message, category="unsupported_input"):
    return dict(passed=None, check_completed=False, category=category, reason=message)


def unpack(pid, packet, instance, solution, scratch, array_hash):
    if "array_sha256" not in packet and "instance_sha256" not in packet:
        return solution
    if "array_sha256" in packet and (not array_hash or packet["array_sha256"] != array_hash):
        raise SubmissionError("Solution belongs to a different array archive")
    keys = {"problem_id","instance_sha256","array_sha256","objective_sense","objective_value","status",
            "objective_interval","objective_exact","exact_solution","objective_scope",
            "representation","policy_npz_base64","policy_encoding"}
    allowed = ("npz_base64","decisions","solution")
    payload = [k for k in allowed if k in packet]
    if len(payload) != 1 or packet.keys() - keys - set(payload):
        raise SubmissionError("Supply exactly one recognized decision payload")
    if pid in ("P0473","P0475","P0537") and (payload[0] == "solution" or
            (payload[0] == "npz_base64" and pid != "P0475")):
        from public_candidate import normalize
        candidate = normalize(packet, instance, scratch)
    else:
        candidate = {payload[0]: packet[payload[0]]}
    path = scratch / "decisions.json"
    path.write_text(json.dumps(candidate, allow_nan=False), encoding="utf8")
    return path


def route_check(pid, route, tier, instance, solution, scratch, info, packet, array_hash):
    if tier == "real":
        try:
            import empirical
        except ModuleNotFoundError as exc:
            if exc.name != "empirical":
                raise
            return incomplete("This empirical model requires its own decision verifier. No verdict for this submission.")
        return empirical.check(pid, instance, solution, scratch)
    if pid >= "P0524":
        native = (route == "native" or tier in ("small","medium") or
                  info.get("model_id") == "Example-2-fixed-uniform" or
                  ("dimension" in info and "modes" in info and pid == "P0542") or
                  info.get("domain") == "continuous_rectangle")
        if not tier and pid in ("P0527","P0532","P0542") and set(packet) in ({"decisions"},{"npz_base64"}):
            native=False
        if native:
            import native_entry
            return native_entry.check(pid, instance, solution, scratch)
    if tier in ("small","medium") and (Path(__file__).with_name("classic.py")).exists():
        import classic
        return classic.check(pid, instance, solution, scratch)
    if route == "replay":
        if tier in ("small","medium"):
            return incomplete("Historical JSON model requires a native checker")
        import replay
        solution = unpack(pid, packet, instance, solution, scratch, array_hash)
        return replay.check(pid, instance, solution, scratch)
    import cli_entry
    return cli_entry.check(pid, instance, solution, scratch)


def compare_policy(result, packet, tier, cases, fingerprint, registered):
    """Compare a checked policy only against the matching registered case."""
    rewards = result.pop("_leaf_rewards", None)
    if result.get("passed") is not True or tier not in ("small", "medium", "large"):
        return
    case, _, published_hash, archive_hash = cases[tier]
    folder = Path(__file__).resolve().parents[1] / "solutions" / tier / case
    if tier in ("small", "medium"):
        source = folder / "optimal_solution.json"
        if fingerprint != published_hash or not source.is_file():
            return
        reference = read(source)
        if (reference.get("instance_sha256") != fingerprint or
                reference.get("benchmark", {}).get("type") != "optimal"):
            return
        # Equality to the proved policy suffices. A different policy need
        # not be suboptimal and receives no optimality verdict here.
        policy = packet.get("policy")
        if packet.get("schema_version") == "benchmark.template.v1":
            policy = packet["decisions"].get("policy")
        expected = reference.get("policy")
        if (isinstance(expected, dict) and expected and
                json.dumps(policy, sort_keys=True) == json.dumps(expected, sort_keys=True)):
            result.update(verified_policy_match=True, optimality_checked=True, optimality_passed=True,
                          optimality_scope="pathwise_policy")
        return
    source = folder / "bounds.json"
    if rewards is None or fingerprint != registered[0] or not source.is_file():
        return
    reference = read(source)
    if (reference.get("instance_sha256") != published_hash or
            reference.get("array_sha256") != archive_hash or
            reference.get("objective_sense") != "pathwise_vector"):
        return
    import numpy as np
    upper = np.asarray(reference["upper_bound"])
    if (upper.shape != rewards.shape or upper.ndim != 1 or not upper.size or
            upper.dtype.kind not in "iuf" or not np.isfinite(upper).all() or
            np.any(upper < 0) or np.any(rewards > upper) or np.any(rewards < 0)):
        result["model_conflict"] = True
        return
    # Compare aligned leaves. When both rewards are zero, their gap is zero.
    delta = upper.astype(float) - rewards
    ratios = np.divide(delta, upper, out=np.zeros_like(delta), where=upper != 0)
    result.update(pathwise_verified=True, pathwise_leaf_count=int(upper.size),
                  pathwise_gap_max=float(ratios.max()))


def check(args, pid, cases, registered, route, instance, solution, scratch, state):
    os.environ.pop("ORTOPIA_OFFICIAL_DIR", None)
    os.environ.pop("ORTOPIA_STRICT", None)
    os.environ.pop("ORTOPIA_EMPIRICAL_DIR", None)
    if args.strict or args.official_dir:
        os.environ["ORTOPIA_STRICT"] = "1"
    # The released input and its full evaluation copy have separate identities.
    # Verify both before linking a submission to the same registered large case.
    paired = False
    if args.official_dir:
        submitted = scratch / "published"
        submitted.mkdir()
        selected_hash, selected_path, restored = identify(instance, cases, registered, submitted)
        if selected_hash not in {registered[0], cases["large"][2]}:
            raise InputError("Official inputs are only available for the matching large case")
        paired = selected_hash == cases["large"][2]
        if paired:
            public_array = cases["large"][3]
            if public_array:
                arrays(selected_path, submitted, public_array)
            state.update(published_instance_sha256=selected_hash, published_array_sha256=public_array,
                         published_line_endings_restored=restored)
        instance = args.official_dir.resolve() / "instance.json"
        os.environ["ORTOPIA_OFFICIAL_DIR"] = str(instance.parent)
    fingerprint, instance, normalized = identify(instance, cases, registered, scratch)
    selected = [name for name, row in cases.items() if row[2] == fingerprint]
    if fingerprint == registered[0] and "large" not in selected:
        selected.append("large")
    tier = args.scale if args.scale in selected else next(iter(selected), None)
    if args.strict or args.official_dir:
        if tier is None or (tier == "large" and fingerprint != registered[0]):
            raise InputError("Strict mode needs a complete registered input. Supply its verified --official-dir.")
        if args.official_dir and fingerprint != registered[0]:
            raise InputError("Unexpected official input fingerprint")
    if args.empirical_dir:
        if tier!="real" or not args.empirical_dir.is_dir():
            raise InputError("Supplementary empirical coefficients require the registered real case and a directory")
        os.environ["ORTOPIA_EMPIRICAL_DIR"] = str(args.empirical_dir)
    if args.case and (tier is None or args.case != cases[tier][0]):
        raise InputError("Case ID does not match the selected input")
    if args.scale and tier and tier != args.scale:
        raise InputError("Scale differs from the registered input")
    state.update(instance_sha256=fingerprint, scale=tier or "custom",
                 input_scope=("registered" if fingerprint == registered[0] else "published" if tier else "custom"),
                 line_endings_restored=normalized)
    try:
        info = read(instance)
        if not isinstance(info, dict) or not info:
            raise ValueError("Expected a nonempty instance object")
        if tier is None:
            expected = info.get("problem_id", info.get("problem"))
            if isinstance(expected,str) and len(expected)==5 and expected.startswith("P") and expected[1:].isdigit() and expected!=pid:
                raise InputError("Wrong problem identifier")
            if args.scale and info.get("scale") in cases and args.scale != info.get("scale"):
                raise InputError("Wrong generated scale")
        array_hash = registered[1] if fingerprint == registered[0] else (cases[tier][3] if tier else None)
        if not array_hash and route=="replay" and not tier:
            array_hash = info.get("array_sha256")
        if array_hash:
            if info.get("array_sha256", array_hash) != array_hash:
                raise InputError("JSON binds a different data archive")
            arrays(instance, scratch, array_hash)
            state["array_sha256"] = array_hash
    except (ValueError, TypeError, KeyError) as exc:
        raise InputError(str(exc)) from exc
    if paired:
        state.update(published_input_verified=True, evaluation_input_verified=True)
    oracle = args.oracle_file
    if oracle is None and info.get("oracle_sha256") and instance.with_name("design-oracle.npz").is_file():
        oracle = instance.with_name("design-oracle.npz")
    if oracle is not None:
        if not info.get("oracle_sha256") or oracle.stat().st_size > 512 * 1024**2:
            raise InputError("Unexpected private archive or size")
        # Use a regular file in the isolated directory. The model verifies the
        # same bytes and refuses links to mutable external data.
        snapshot = scratch / "design-oracle.npz"
        shutil.copyfile(oracle, snapshot)
        if digest(snapshot) != info["oracle_sha256"]:
            raise InputError("The private archive is not bound to this instance")
        state["oracle_checked"]=True
    if args.inspect_input:
        return dict(passed=None, category="input_checked", identity_checked=bool(tier),
                    array_checked=bool(array_hash), check_completed=False)
    if solution.stat().st_size > 256*1024**2 and route == "replay" and tier not in ("small","medium","real"):
        raise SubmissionError("Submission exceeds checker size limit")
    try:
        packet = read(solution)
    except (ValueError, TypeError, OverflowError, RecursionError) as exc:
        raise SubmissionError("Invalid candidate JSON: " + str(exc)) from exc
    if not isinstance(packet,dict) or not packet or packet.get("template") is True:
        raise SubmissionError("A completed solution JSON object is required")
    # Reject empty submissions before entering a model verifier. Numeric zero and
    # False are valid decisions. A score or status is not evidence of feasibility.
    metadata = {"instance_sha256","array_sha256","problem_id","instance_id","sense",
                "objective_sense","objective_value","objective","lower_bound","upper_bound",
                "status","bound","objective_interval","no_decisions","reference_evaluation",
                "schema_version","contract_sha256","representation","template"}
    body = packet.keys() - metadata
    if not body or all(packet[key] is None or
                       (isinstance(packet[key],(list,dict,str)) and not packet[key])
                       for key in body):
        raise SubmissionError("Supply nonempty decisions, not just a score, status or bounds")
    if pid=="P0310" and tier!="real" and "variables" in packet and (not isinstance(packet["variables"],dict) or not packet["variables"]):
        raise SubmissionError("P0310 requires a nonempty variable map")
    if packet.get("problem_id",pid) != pid:
        state["instance_matched"] = False
        raise SubmissionError("Wrong submission problem")
    # Check a single identity pair. A published JSON cannot be combined with
    # the private archive digest (or conversely). Never accept a custom input here.
    if paired and packet.get("instance_sha256", selected_hash) == selected_hash:
        if "array_sha256" in packet and (not public_array or packet["array_sha256"] != public_array):
            state["instance_matched"] = False
            raise SubmissionError("Submission does not match the published data archive")
        state["submission_instance_sha256"] = selected_hash
        # Pass the checked identity to the evaluator in memory. Keep the
        # original submission file and the location of any decision assets.
        if "instance_sha256" in packet:
            packet["instance_sha256"] = fingerprint
        if "array_sha256" in packet:
            packet["array_sha256"] = array_hash
    if packet.get("instance_sha256",fingerprint) != fingerprint:
        state["instance_matched"] = False
        raise SubmissionError("Submission does not match the selected instance")
    direction = validate_submission(packet, cases, tier, info, state)
    if args.certificate_file:
        if not Path(__file__).with_name("proof_link.py").is_file():
            raise InputError("This model takes a standalone candidate, not an external certificate")
        import proof_link
        if tier not in ("small","medium","real"):
            raise InputError("No supplemental certificate adapter for this case")
        solution=proof_link.reconcile(pid,tier,fingerprint,packet,args.certificate_file)
        state["full_certificate_checked"]=True
        packet=read(solution)
    result = route_check(pid,route,tier,instance,solution,scratch,info,packet,array_hash)
    if not isinstance(result,dict) or "passed" not in result or type(result["passed"]) not in (bool,type(None)):
        return incomplete("No mathematical verdict returned", "check_error")
    if tier == "large":
        claimed = any(packet.get(key) is not None for key in ("objective", "objective_value", "value", "objective_exact"))
        if (result.get("category") == "private_input_required"
                and result.get("feasibility_passed") is True and not claimed):
            # The published policy constraints can be certified independently
            # of the unavailable reward environment. No score is inferred.
            result.update(passed=True, category="verified", objective_verified=False,
                          scoring_requires_private_input=True)
        if (claimed and result.get("passed") is True and measured_objective(result) is None):
            result.update(passed=None, feasibility_passed=True, category="evaluation_unavailable",
                          objective_verified=False, reason="No comparable scalar was verified for this objective claim.")
    if state["strict"] and result.get("official_replay") is False:
        result["feasibility_passed"]=result.get("passed")
        result.update(passed=None,category="not_official",reason="The public certificate cannot replace the registered scoring protocol.")
    if result.get("state") in ("unsupported_policy","check_error") or result.get("unsupported") or (result.get("check_completed") is False and result.get("category") not in ("format_error","malformed")):
        result["passed"] = None
    if result["passed"] is None:
        result["check_completed"] = False
        result.setdefault("category",result.get("state","incomplete"))
    compare_policy(result, packet, tier, cases, fingerprint, registered)
    return separate_verdict(result, packet, direction, pid)


def convert(value):
    if hasattr(value,"tolist"):
        return value.tolist()
    if isinstance(value,Path):
        return str(value)
    raise TypeError(type(value).__name__)


def main(root, pid, cases, registered, route):
    p = argparse.ArgumentParser(description=f"{pid}: verify a submitted decision without trusting its reported score.")
    p.add_argument("--problem", choices=[pid], default=pid)
    p.add_argument("--case", choices=sorted(set(row[0] for row in cases.values())))
    p.add_argument("--scale",choices=sorted(cases))
    p.add_argument("--strict", action="store_true",help="Require a known registered input. The large case must match its original evaluation copy.")
    p.add_argument("--official-dir", type=Path,help="Private directory containing the registered large instance and its attachments")
    p.add_argument("--empirical-dir",type=Path,help="Optional verified source coefficients for the registered real case")
    p.add_argument("--oracle-file",type=Path,help="Private NPZ with SHA-256 bound by this generated instance")
    p.add_argument("--certificate-file",type=Path,help="Original full submission for an abbreviated archive decision, when supported")
    p.add_argument("--instance-file","--instance",type=Path,help="Input JSON. Defaults to the published large instance.")
    p.add_argument("--solution",type=Path,help="Submitted decisions (JSON)")
    p.add_argument("--output",type=Path,help="New JSON report file")
    p.add_argument("--inspect-input", action="store_true", help="Check input identity and bound arrays only. Does not issue a feasibility verdict.")
    args=p.parse_args()
    if not args.solution and not args.inspect_input:
        p.error("--solution is required for a feasibility check")
    if args.inspect_input and args.solution:
        p.error("--inspect-input cannot evaluate a solution")
    if args.empirical_dir:
        args.empirical_dir=args.empirical_dir.resolve()
    if args.oracle_file:
        args.oracle_file=args.oracle_file.resolve()
    if args.certificate_file:
        args.certificate_file=args.certificate_file.resolve()
    if args.official_dir:
        args.official_dir=args.official_dir.resolve()
    if args.instance_file:
        args.instance_file=args.instance_file.resolve()
    scale=args.scale or "large"
    if args.case and not args.instance_file:
        choices=[s for s,row in cases.items() if row[0]==args.case and (not args.scale or s==args.scale)]
        if len(choices)!=1:
            p.error("Choose --scale to disambiguate this case identifier")
        scale=choices[0]
    instance=(args.instance_file or root/cases[scale][1]).resolve()
    solution=args.solution.resolve() if args.solution else None
    state={"problem_id":pid,"strict":bool(args.strict or args.official_dir)}
    state["instance_matched"] = None
    try:
        if not __debug__:
            raise RuntimeError("Enable Python assertions for mathematical verification")
        with TemporaryDirectory(prefix="ortopia-check-") as directory:
            previous=Path.cwd()
            try:
                os.chdir(directory)
                with contextlib.redirect_stdout(io.StringIO()):
                    result=check(args,pid,cases,registered,route,instance,solution,Path(directory),state)
            finally:
                os.chdir(previous)
        text=json.dumps({**finish_verdict(result),**state},allow_nan=False,default=convert)
    except (Exception,SystemExit) as exc:
        reason=f"{type(exc).__name__}: {str(exc)[:620]}"
        if isinstance(exc,InputError):
            result=incomplete(reason,"input_mismatch")
        elif isinstance(exc,SubmissionError) or getattr(exc,"category",None)=="format_error":
            result=invalid(reason)
        elif isinstance(exc,FileNotFoundError):
            result=incomplete(reason,"missing_artifact")
        else:
            result=incomplete(reason,"check_error")
        text=json.dumps({**finish_verdict(result),**state})
    if args.output:
        with args.output.open("x",encoding="utf8") as out:
            out.write(text+"\n")
    print(text)
    if args.inspect_input and result.get("category")=="input_checked":
        return 0
    return 2 if result["passed"] is None else int(not result["passed"])

