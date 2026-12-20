"""Check a pilot model against its pinned reference using PlanGraph.Equivalent."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import alignment
import ast_frontend

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from whole_support import LeanWithImports, audit, problem_dirs, run_lean, source_digest
import proof_limits
# graph_formula uses only the trusted probe data builders from this module.
import model_counterexamples


ROWS = {"P0029": ["activation", "assignment", "capacityRule", "risk", "integrality", "extra"],
        "P0433": ["service", "integrality", "extra"],
        "P0060": ["balance", "assessment", "amountDomain", "riskDomain", "extra"],
        "P0099": ["positiveRule", "negativeRule", "positiveLabel", "negativeLabel", "cardinality",
                  "strengthening", "labelDomain", "acceptDomain", "ruleDomain", "extra"],
        "P0432": ["coverage", "recognition", "probability", "integrality", "extra"]}
# Populated by the pilot profile registry for diagnostic compatibility.
DETAIL = {}
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9]*")
TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9]*|[0-9]+|=>|→|↔|∧|∨|¬|≤|≥|≠|∀|∃|[._(),+*=/<>-]|\s+")


class InvalidSubmission(ValueError):
    pass


class MathlibUnavailable(RuntimeError):
    """A referee-side P0411 prerequisite is missing."""


def validate(text, pid, contract, mapping=None):
    # A term-only fragment of Lean. Use the original source bytes to compile.
    # No submitter imports, tactics, commands, plugins, strings or option changes.
    if "/-" in text or "-/" in text or re.search(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u2028\u2029]", text):
        raise InvalidSubmission("Unsupported comment or control character")
    lines = [line.split("--", 1)[0].rstrip() for line in text.replace("\r\n", "\n").split("\n")]
    lines = [line for line in lines if line.strip()]
    api, ns = ("SubmissionContract", "Submission") if mapping is not None else ("Contract", "Candidate")
    if lines[:3] != [f"import {api}", f"open {api} Pilot",
                    f"def {ns}.model (p : Parameter) : Form p where"]:
        raise InvalidSubmission("Use the public Contract and the model-only submission header")
    fields = ["accepts", *ROWS[pid], "objective", "sense"]
    allowed = set(re.findall(r"^  (\w+) :", contract, re.M))
    allowed |= {"fun", "True", "False", "true", "false", "sum", "binary", "if", "then", "else", "min", "max"}
    seen = set()
    for line in lines[3:]:
        matched = re.fullmatch(r"  (\w+) := (.+)", line)
        if not matched or matched[1] not in fields or matched[1] in seen:
            raise InvalidSubmission("One named model field per line; duplicate, extra or malformed field")
        seen.add(matched[1])
        rhs = matched[2]
        if mapping is not None:
            # Allow custom names only as projections of local variables. This
            # normalization is for the token filter; Lean compiles the original.
            aliases = {entry["field"] for entry in mapping.values()}
            rhs = re.sub(r"\b([a-z](?:\d{1,2})?)\.([a-z][A-Za-z0-9]*)\b",
                         lambda m: m[1] + ".n" if m[2] in aliases else m[0], rhs)
        tokens = TOKEN.findall(rhs)
        if len(rhs) > 16000 or "".join(tokens) != rhs:
            raise InvalidSubmission("Expression outside the mathematical submission grammar")
        for tok in tokens:
            if IDENT.fullmatch(tok) and tok not in allowed and not re.fullmatch(r"[a-z](?:\d{1,2})?", tok):
                raise InvalidSubmission(f"Unsupported identifier {tok!r}")
            if tok.isdecimal() and len(tok) > 8:
                raise InvalidSubmission("Integer literal outside pilot limit")
    if seen != set(fields):
        raise InvalidSubmission(f"Missing fields: {sorted(set(fields) - seen)}")


def fingerprint(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def p0411_mathlib_paths():
    project = HERE / "P0411"
    configured = os.getenv("RCO_MATHLIB_ROOT")
    packages = project / ".lake/packages"
    root = Path(configured).expanduser().resolve() if configured else packages / "mathlib"
    library = root / ".lake/build/lib"
    if not (library / "Mathlib/Algebra/BigOperators/Fin.olean").is_file():
        raise MathlibUnavailable("P0411 requires the compiled mathlib v4.8.0 package. "
                                 "Prepare its Lake dependencies or set RCO_MATHLIB_ROOT to a built mathlib checkout.")
    toolchain = root / "lean-toolchain"
    if not toolchain.is_file() or toolchain.read_text(encoding="utf-8-sig").strip() != "leanprover/lean4:v4.8.0":
        raise MathlibUnavailable("P0411 requires mathlib built with leanprover/lean4:v4.8.0")
    # Lake puts transitive dependencies alongside mathlib in a project.
    # A separate mathlib checkout owns its dependencies under its own .lake.
    dependency_root = (root.parent if root.parent.name == "packages" and root.parent.parent.name == ".lake"
                       else root / ".lake/packages")
    dependencies = sorted(path for path in dependency_root.glob("*/.lake/build/lib")
                          if path.is_dir() and path != library)
    return (library, *dependencies)


def row_arithmetic(pid, field):
    if pid == "P0099":
        return ", p.subLeZero, p.zeroLeSub"
    if pid == "P0411" and field == "capacityRule":
        return ", Contract.sum_mask_swap p"
    return ""


def reference_pins(pid):
    folder = HERE / pid
    pins = json.loads((folder / "pins.json").read_text(encoding="utf-8"))
    expected = {"paper": source_digest((problem_dirs()[pid] / "mathematical_model.tex").read_bytes())}
    expected.update({name: fingerprint(folder / name) for name in ("Contract.lean","Reference.lean","Probe.lean")})
    if pins != expected:
        raise RuntimeError("Pilot reference or paper changed; review the source correspondence")
    return pins


def grade(pid, filename, lean, *, inspect_build=None, whole_only=False):
    """Use one proof criterion for both submission formats and both whole_only values.

    The trusted inspector receives the compiled, audited pilot before judgment.
    Public formula submissions use it to run the same PlanGraph proof on their
    normalized model while keeping the outer receipt tied to the original bytes.
    """
    with proof_limits.proof_window():
        result = _grade(pid, filename, lean, inspect_build)
        if proof_limits.expired():
            raise subprocess.TimeoutExpired("lean", proof_limits.PROOF_SECONDS)
        return result


def _grade(pid, filename, lean, inspect_build):
    if pid not in ROWS:
        raise InvalidSubmission("Unknown pilot problem")
    if filename.stat().st_size > 128000:
        raise InvalidSubmission("Submission too large for this pilot")
    raw = filename.read_bytes()
    if len(raw) > 128000:
        raise InvalidSubmission("Submission too large for this pilot")
    folder = HERE / pid
    pins = reference_pins(pid)
    original = raw.decode("utf-8-sig")
    contract = (folder / "Contract.lean").read_text(encoding="utf-8")
    ast = filename.suffix.lower() == ".json"
    if ast:
        original, mapping = ast_frontend.compile_model(pid, raw, ROWS[pid])
        candidate_bytes = original.encode("utf-8")
        custom = mapping is not None
    else:
        custom = any(l.lstrip().startswith("--@") or l.strip() == "import SubmissionContract"
                     for l in original.splitlines())
        mapping = alignment.bindings(pid, original) if custom else None
        validate(original, pid, contract, mapping)
        candidate_bytes = raw
    if not lean:
        raise RuntimeError("Provide Lean 4.8.0 with --lean or LEAN_BIN")
    lean = str(Path(lean).resolve()) if Path(lean).is_file() else lean
    if pid == "P0411":
        lean = LeanWithImports(lean, p0411_mathlib_paths())
    with tempfile.TemporaryDirectory(prefix="rco-model-pilot-") as name:
        build = Path(name)
        if "version 4.8.0," not in run_lean(lean, build, ["--version"]):
            raise RuntimeError("Use Lean 4.8.0")
        # The common graph proof unfolds ModelAST.eval even on raw Lean inputs.
        common = [HERE.parent / "lean_equivalence/ModelJudge.lean", HERE / "Pilot.lean",
                  folder / "Contract.lean", HERE / "ModelAST.lean"]
        modules = [(p.stem, p.read_bytes()) for p in common]
        alignment_proofs = []
        if custom:
            interface, adapter, alignment_proofs = alignment.modules(pid, mapping, contract, ROWS[pid])
            modules += [("SubmissionContract",interface.encode()), ("Submitted",candidate_bytes), ("Candidate",adapter.encode())]
        else:
            modules += [("Candidate",candidate_bytes)]
        modules += [(name,(folder / (name + ".lean")).read_bytes()) for name in ("Reference","Probe")]
        for module, content in modules:
            file = build / (module + ".lean")
            if module in ("Contract", "Reference", "Probe") and source_digest(content) != pins[file.name]:
                raise RuntimeError(f"Pilot source changed before compilation: {file.name}")
            file.write_bytes(content)
            is_submission = module == ("Submitted" if custom else "Candidate")
            try:
                flags = ["-Dlinter.unusedVariables=false"] if is_submission else []
                run_lean(lean, build, [*flags, "-o", module + ".olean", file.name])
            except ValueError as error:
                if is_submission:
                    raise InvalidSubmission(str(error)) from error
                if pid == "P0411" and module == "Contract" and (
                        "unknown package" in str(error) or "object file" in str(error)):
                    raise MathlibUnavailable("P0411 cannot import its compiled mathlib dependencies. "
                                             "Fetch the v4.8.0 Lake cache and use the complete Lean 4.8.0 toolchain.") from error
                raise
        arithmetic = ["Finset.sum_comm", "Contract.sum_mask_swap"] if pid == "P0411" else []
        names = ["Candidate.model", "Reference.model", *arithmetic, *alignment_proofs]
        stamps = "import Candidate\nimport Probe\n" + "\n".join("#print axioms " + n for n in names)
        audit(run_lean(lean, build, ["--stdin"], stamps), names)
        if inspect_build is not None:
            return inspect_build(lean, build)

        # Delay the import until the pilot registry has been initialized.
        from whole import graph_formula
        base = dict(problem=pid, mode="whole-only", criterion="lean-plan-1", scope="reference-only",
                    submission_sha256=sha256(raw).hexdigest(), reference_sha256=pins["paper"],
                    gold_pins=pins, emitted_lean_sha256=sha256(candidate_bytes).hexdigest(),
                    proof_timeout_seconds=proof_limits.PROOF_SECONDS)
        text = graph_formula._pilot_text(pid, custom)
        if not ast:
            text = "import ModelAST\n" + text
        status = graph_formula._check(lean, build, text, base)
        record = graph_formula._result(base, status)
        record["reformulation"] = record["lean"]["reformulation"]
        if arithmetic:
            record["audited_arithmetic_lemmas"] = arithmetic
        if custom:
            record["alignment"] = {"status": "aligned", "bindings": mapping,
                "binding_sha256": alignment.manifest_hash(mapping),
                "adapter_sha256": sha256(adapter.encode()).hexdigest(), "kernel_checked": alignment_proofs}
        elif ast:
            record["alignment"] = {"status": "shared-symbols"}
        return record


if __name__ == "__main__":
    # Share this module with the ordinary judge when the file is the CLI.
    sys.modules["grade"] = sys.modules[__name__]
    from whole import graph_formula
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", choices=sorted(ROWS))
    parser.add_argument("submission", type=Path)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN") or shutil.which("lean"))
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--emit-lean", action="store_true", help="Emit the checked AST syntax as a Lean submission")
    outputs.add_argument("--emit-contract", action="store_true",
                        help="Write the participant-side SubmissionContract.lean source to stdout")
    args = parser.parse_args()
    try:
        if args.emit_contract or args.emit_lean:
            if args.submission.stat().st_size > 128000:
                raise InvalidSubmission("Submission too large for this pilot")
            if args.submission.suffix.lower() == ".json":
                code, mapping = ast_frontend.compile_model(args.problem, args.submission.read_bytes(), ROWS[args.problem])
                if args.emit_lean:
                    sys.stdout.buffer.write(code.encode("utf-8"))
                    sys.exit(0)
            elif args.emit_lean:
                raise InvalidSubmission("--emit-lean expects a JSON AST")
            else:
                mapping = alignment.bindings(args.problem, args.submission.read_text(encoding="utf-8-sig"))
            contract = (HERE / args.problem / "Contract.lean").read_text(encoding="utf-8")
            output = contract if mapping is None else alignment.modules(args.problem, mapping, contract, ROWS[args.problem])[0]
            sys.stdout.buffer.write(output.encode("utf-8"))
        else:
            print(json.dumps(grade(args.problem, args.submission, args.lean), ensure_ascii=False, indent=2))
    except alignment.Unresolved as error:
        if args.emit_contract or args.emit_lean:
            sys.exit("Alignment unresolved; no interface emitted.\n" + str(error))
        print(json.dumps({"problem":args.problem, "alignment":{"status":"unresolved","reason":str(error)},
                          "whole":"not-graded", "strict_result":"not-graded"}, ensure_ascii=False))
    except (ast_frontend.ASTError, json.JSONDecodeError, UnicodeDecodeError) as error:
        if args.submission.suffix.lower() == ".json" and not (args.emit_lean or args.emit_contract):
            print(json.dumps({"problem":args.problem, "status":"invalid-submission", "reason":str(error),
                              "whole":"not-graded", "strict_result":"not-graded"}, ensure_ascii=False))
        else:
            sys.exit("Invalid submission.\n" + str(error))
    except InvalidSubmission as error:
        sys.exit("Submission interface error; no mathematical verdict.\n" + str(error))
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        sys.exit("Evaluator error; no mathematical verdict.\n" + str(error))
