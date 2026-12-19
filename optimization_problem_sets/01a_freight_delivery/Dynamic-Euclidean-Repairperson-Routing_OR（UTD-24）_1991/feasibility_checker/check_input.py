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


def invalid(message):
    return dict(passed=False, check_completed=False, category="format_error", reason=message)


def incomplete(message, category="unsupported_input"):
    return dict(passed=None, check_completed=False, category=category, reason=message)


def unpack(pid, packet, instance, solution, scratch, array_hash):
    if "array_sha256" not in packet:
        return solution
    if packet.get("array_sha256") != array_hash:
        raise SubmissionError("Solution belongs to a different array archive")
    keys = {"instance_sha256","array_sha256","objective_sense","objective_value","status",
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
        if not tier and set(packet) in ({"decisions"},{"npz_base64"}):
            # Route the documented JSON schema separately from the numeric archive protocol.
            fields = packet.get("decisions")
            native = isinstance(fields, dict) and set(fields) == {"discipline"}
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


def check(args, pid, cases, registered, route, instance, solution, scratch, state):
    os.environ.pop("ORTOPIA_OFFICIAL_DIR", None)
    os.environ.pop("ORTOPIA_STRICT", None)
    os.environ.pop("ORTOPIA_EMPIRICAL_DIR", None)
    if args.strict or args.official_dir:
        os.environ["ORTOPIA_STRICT"] = "1"
    if args.official_dir:
        if args.instance_file and digest(instance) not in {registered[0], cases["large"][2]}:
            raise InputError("Official inputs are only available for the matching large case")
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
    except (ValueError, TypeError, KeyError) as exc:
        raise InputError(str(exc)) from exc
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
        raise SubmissionError("Wrong submission problem")
    if packet.get("instance_sha256",fingerprint) != fingerprint:
        raise SubmissionError("Submission does not match the selected instance")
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
    if state["strict"] and result.get("official_replay") is False:
        result["feasibility_passed"]=result.get("passed")
        result.update(passed=None,category="not_official",reason="The public certificate cannot replace the registered scoring protocol.")
    if result.get("state") in ("unsupported_policy","check_error") or result.get("unsupported") or (result.get("check_completed") is False and result.get("category") not in ("format_error","malformed")):
        result["passed"] = None
    if result["passed"] is None:
        result["check_completed"] = False
        result.setdefault("category",result.get("state","incomplete"))
    return result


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
        text=json.dumps({**result,**state},allow_nan=False,default=convert)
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
        text=json.dumps({**result,**state})
    if args.output:
        with args.output.open("x",encoding="utf8") as out:
            out.write(text+"\n")
    print(text)
    if args.inspect_input and result.get("category")=="input_checked":
        return 0
    return 2 if result["passed"] is None else int(not result["passed"])

