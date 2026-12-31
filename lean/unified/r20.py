"""Optional, explicitly distinct whole-model-1 interface for 40 R20 references."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import shutil

import proof_limits
from whole import basis, general_kernel as kernel, general_terms as terms
from whole import observation
from . import late_adapter as late

_PINS = "6b0db3dc19a15ac50fdb4c69c68482c0bd66add215ce2aff30bdfd8a3a081525"
_REF = {
    "SelectedModel.lean",
    "AllocationVariants.lean",
    "Bellman.lean",
    "SignedIntegral.lean",
    "Diffusion.lean",
    "WholeReference.lean",
}


def _pins():
    return json.loads(late._read(late._BASE / "r20_routes.json", _PINS))


def supported():
    return frozenset(_pins())


def _reference(pid):
    pins = _pins()
    if pid not in pins:
        raise ValueError("No separate R20 interface for this problem")
    folder = late._BASE / "late" / "r20" / pid
    plan = json.loads(late._read(folder / "plan.json", pins[pid]))
    # Whitelist reference definitions only. Never import a historical submission.
    return {n: late._read(folder / n, plan["hashes"][n]) for n in plan["modules"] if n in _REF}


def _contract(pid, modules):
    roots = dict(
        parameter="WholeReference.Parameter",
        input="WholeReference.Input p",
        plan="WholeReference.Plan p",
        value="WholeReference.Value p",
    )
    public = dict(
        problem=pid,
        version="whole-model-1",
        interface="r20",
        roots=roots,
        fields={},
        structures={},
        variants={},
        constructors={},
        type_notation={},
    )
    with tempfile.TemporaryDirectory(prefix="r20-fields-") as td:
        folder = Path(td)
        for name, raw in modules.items():
            item = folder / name
            item.write_bytes(raw)
            terms._declarations(item, public)
        terms._public_shapes(public)
        public["observation"] = observation.describe(pid, public, folder)
    # Only reuse labels of identical field declarations. Omitted or changed
    # coordinates must be selected under the new contract, never by position.
    original = terms.contract(pid, basis.rows.problem_dirs()[pid])
    for key, field in public["fields"].items():
        prev = original["fields"].get(key)
        if prev and prev["type"] == field["type"] and prev["owner"] == field["owner"]:
            field["meaning"] = prev["meaning"]
            field["aliases"] = prev["aliases"]
    # A shared field type does not imply identical uses. With buyMax present
    # gridLimit no longer bounds grid purchases in this contract.
    if pid == "P0173" and "WholeReference.Input.buyMax" in public["fields"]:
        field = public["fields"]["WholeReference.Input.gridLimit"]
        title = "Limit on leaf active and reactive power flows"
        field["aliases"] = [title, *(w for w in field["aliases"] if w != field["meaning"])]
        field["meaning"] = title
    # Qualify new or ambiguous labels without introducing mathematical assumptions.
    words = json.loads((late._BASE / "r20_field_labels.en.json").read_bytes())
    names = public["fields"]
    owners = {}
    for key, info in names.items():
        for word in info["aliases"]:
            owners.setdefault(terms._normal(word), set()).add(key)
    for key, info in names.items():
        title = info.get("meaning", "")
        if title and owners.get(terms._normal(title)) == {key}:
            continue
        label = title or words[info["name"]]
        full = f"{label} ({key})"
        info["meaning"] = full
        info["aliases"] = [full, *info["aliases"]]
    public["reference_modules"] = {n: late._hash(raw) for n, raw in modules.items()}
    if pid == "P0462":
        public["allocation_rule"] = "divisible"
    return public


def legacy_aliases(pid, fields, names):
    """Old R20 submissions qualified labels for projections absent from the base schema."""
    words = json.loads((late._BASE / "r20_field_labels.json").read_bytes())
    original = terms.meanings.catalogue()[pid]
    return {
        key: [names[key]] if (field["meaning"] == original.get(key) or
                              (key in names and terms.meanings.replay_label(pid, key, field["meaning"])))
        else [f"{words[field['name']]}（{key}）"]
        for key, field in fields.items()
    }


def schema(pid):
    return _contract(pid, _reference(pid))


def _compile(compiler, work, name, source):
    (work / name).write_bytes(source)
    basis.rows.run_lean(
        compiler, work, ["-Dlinter.unusedVariables=false", "-o", name[:-5] + ".olean", name]
    )


def _build(pid, refs, model, lean, work):
    cache = Path(os.environ.get("RCO_WHOLE_CORE_CACHE") or work / "core")
    core = kernel._core(lean, cache)
    for src in kernel.CORE:
        file = core / src.with_suffix(".olean").name
        (work / file.name).write_bytes(file.read_bytes())
    compiler = basis.with_mathlib(lean)
    proof_limits.mark_phase("r20-reference")
    for name, raw in refs.items():
        _compile(compiler, work, name, raw)
    opts = (
        "set_option linter.unnecessarySeqFocus false\n"
        "set_option linter.unreachableTactic false\n" + kernel.OPTIONS
    )
    if "structured_source" in model:
        from . import structured20
        proof_limits.mark_phase("r20-input-contract")
        _compile(compiler, work, "InputContract.lean", structured20.input_contract(pid))
        if model["math_parser"]:
            _compile(compiler, work, "MathField.lean", structured20.MATH.read_bytes())
        source = model["structured_source"]
        proof_limits.mark_phase("r20-submission")
        _compile(compiler, work, "Submission.lean", source.encode())
        return compiler, opts, source
    imports = model.get("imports", ())
    deps = dict.fromkeys(["WholeReference", "Pilot", "Reformulation", *imports])
    contract = "".join("import " + n + "\n" for n in deps) + opts
    contract += """abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end
"""
    proof_limits.mark_phase("r20-input-contract")
    _compile(compiler, work, "InputContract.lean", contract.encode())
    source = "import InputContract\n" + opts
    if "Mathlib.Algebra.BigOperators.Fin" in imports:
        source += "open scoped BigOperators\n"
    guards = kernel._domain_guards(model, {"fixed": "WholeReference.model p"})
    if guards:
        source = "import GraphTransfer\n" + source + guards
    if model.get("dispatch_trace"):
        source += (basis.LEAN / "whole/reformulation/DispatchEvents.lean").read_text(
            encoding="utf8"
        ) + "\n"
    source += kernel._model(model) + "end\n"
    proof_limits.mark_phase("r20-submission")
    _compile(compiler, work, "Submission.lean", source.encode())
    return compiler, opts, source


def _has_aliases(source, contract_source):
    # An InputContract compiled only for a later comparison is invisible to
    # probes importing Submission. P0082 and P0474 have this layout.
    return "abbrev GParam" in source or (
        "import InputContract" in source.splitlines() and "abbrev GParam" in contract_source
    )


def _bounded_graph_search(model, compiler, work, opts, receipt):
    """Try the shared audited solver on the current R20 modules only."""
    if ("structured_source" in model or receipt.get("example_based")
            or proof_limits.expired() or not (work / "Submission.olean").is_file()):
        return False
    from whole import solver_search
    reference = (work / "WholeReference.lean").read_text(encoding="utf-8")
    prefix = "import PlanGraph\nimport GraphTransfer\nimport Pilot\nimport Submission\n" + opts
    counts = dict(attempted=0, completed=0, constructible_inputs=0, admitted_inputs=0)
    verdict, problem = solver_search.search_fixed(
        kernel._proof_result, compiler, work, prefix, reference, model, 32, counts)
    receipt["r20_solver_search"] = counts
    if problem:
        receipt.update(stage="certificate-audit-error", whole="not-graded", reason=problem)
        return True
    if verdict not in ("equivalent", "different"):
        return False
    hits = [v for v in counts.get("solver_search", {}).values()
            if v.get("status") == verdict and v.get("source_sha256") and not v.get("issue")]
    if not hits:
        receipt.update(stage="certificate-audit-error", whole="not-graded",
                       reason="Missing audited R20 solver source")
        return True
    receipt.update(
        whole=verdict, stage="lean",
        business_status="equivalent" if verdict == "equivalent" else "counterexample-needs-review",
        certificate=("universal-whole-equivalence" if verdict == "equivalent"
                     else "refutation-of-whole-equivalence"),
        effective_check={"fixed": dict(criterion="PlanGraph.Equivalent",
                                        status=verdict, scope="r20-reference-only",
                                        source_sha256=hits[-1]["source_sha256"])})
    return True


def _verify(pid, refs, model, lean, work, receipt):
    compiler, opts, source = _build(pid, refs, model, lean, work)
    receipt["compiled_submission_sha256"] = late._hash(source.encode())
    receipt["lean_binding"] = dict(
        compiled_submission_sha256=late._hash((work / "Submission.lean").read_bytes()),
        reference_sha256=late._hash((work / "WholeReference.lean").read_bytes()),
    )
    from . import live, r20_evidence, revised32, supplement
    if not receipt.get("example_based") and "structured_source" not in model:
        from whole import pair_proofs
        scoped = pair_proofs.scoped_graph(work, compiler)
        if scoped and all(scoped[k] == v for k, v in receipt["lean_binding"].items()):
            receipt["scoped_graph"] = scoped
        # Separation uses the very same all-input goal, negated. Keep
        # narrower scoped theorems as separate evidence on the receipt.
        found = pair_proofs.attempt(pid, work, compiler)
        if (found and found.get("proof_route") in
                ("live-pair-equivalence", "live-pair-separation", "live-pair-alignment")
                and all(found["strict_check"].get(k) == v for k, v in receipt["lean_binding"].items())):
            if found["proof_route"] == "live-pair-equivalence":
                found["effective_check"]["fixed"]["scope"] = "r20-reference-only"
            for key in ("whole", "business_status", "effective_check", "certificate",
                        "proof_route", "strict_check", "stage"):
                if key in found:
                    receipt[key] = found[key]
            return
    if not receipt.get("example_based"):
        found = supplement.early(pid, work, compiler, "Submission", "r20")
        if found:
            receipt.update(found)
            return
    semantic = revised32.check_ready(pid, work, compiler)
    if semantic is not None:
        receipt["semantic_check"] = semantic
    if r20_evidence.verify(pid, work, compiler, receipt):
        return
    if "structured_source" in model or pid == "P0452":
        from . import structured20
        proof_limits.mark_phase("r20-current-fields")
        if structured20.replay(pid, work, compiler, receipt):
            return

    contract = (
        "WholeReference",
        "WholeReference.Parameter",
        "WholeReference.Input",
        "WholeReference.Plan",
        "WholeReference.Value p",
        {"fixed": "WholeReference.model p"},
    )
    aliases = ""
    if "structured_source" in model:
        contract_source = (work / "InputContract.lean").read_text(encoding="utf8")
        if pid == "P0507":
            # The template's global aliases describe the diffusion component.
            # Both proof searches below compare the combined model instead.
            aliases = (
                'local notation "GInput" => WholeReference.Input\n'
                'local notation "GPlan" => WholeReference.Plan\n'
                'local notation "GValue" => WholeReference.Value\n'
            )
            opts += aliases
        elif not _has_aliases(source, contract_source):
            aliases = live.model_header(contract)
            opts += aliases
    if (work / "Submission.olean").is_file():
        proof = live.check_ready(pid, work, compiler, contract, aliases=aliases)
        if proof is not None:
            for name in (
                "whole",
                "business_status",
                "effective_check",
                "certificate",
                "proof_route",
            ):
                receipt[name] = proof[name]
            receipt["effective_check"]["fixed"]["scope"] = "r20-reference-only"
            receipt["stage"] = "lean"
            return
    proof_limits.mark_phase("r20-plan-graph")
    aim = "import PlanGraph\nimport GraphTransfer\nimport Pilot\nimport Submission\n" + opts
    aim += kernel._find(
        pid, "WholeReference.model p", ["WholeReference.model"], mathlib=True, extended=False
    )
    status, _, issue = kernel._proof_result(compiler, work, aim)
    if issue:
        receipt["probe"] = issue.split(":", 1)[0]
    receipt.update(stage="lean", whole=status, business_status="unknown")
    if status in ("equivalent", "different"):
        receipt.update(
            business_status=(
                "equivalent" if status == "equivalent" else "counterexample-needs-review"
            ),
            effective_check={
                "fixed": {
                    "criterion": "PlanGraph.Equivalent",
                    "status": status,
                    "scope": "r20-reference-only",
                    "source_sha256": late._hash(aim.encode()),
                }
            },
        )
        return
    if issue and issue.startswith(("dependency-unavailable:", "certificate-audit-error:")):
        receipt.update(stage=issue.split(":", 1)[0], whole="not-graded", reason=issue[:500])
        return
    from . import pipeline

    # Reuse the same checked theorem routes, with the actual R20 modules in work.
    # The receiver keeps this interface's scope and hashes throughout.
    extra, notes = pipeline.prove(pid, work, compiler, "WholeReference", interface="r20")
    if notes:
        receipt["additional_proofs"] = notes
    if extra:
        for name in ("whole", "business_status", "effective_check", "certificate", "proof_route"):
            if name in extra:
                receipt[name] = extra[name]
        return
    if any("graph_refutation" in note for note in notes):
        receipt.update(
            whole="different",
            business_status="counterexample-needs-review",
            certificate="refutation-of-whole-equivalence",
        )
        return
    rule = {"fixed": "WholeReference.model p"}
    contract = (
        "WholeReference",
        "WholeReference.Parameter",
        "WholeReference.Input",
        "WholeReference.Plan",
        "WholeReference.Value p",
        rule,
    )
    verdict, attempts = pipeline.search(
        pid, work, compiler, contract, model, "fixed", rule["fixed"], scope="r20"
    )
    receipt["extended_search"] = attempts
    if verdict == "unknown" and _bounded_graph_search(model, compiler, work, opts, receipt):
        return
    if verdict == "different":
        receipt.update(
            whole=verdict,
            business_status="counterexample-needs-review",
            certificate="refutation-of-whole-equivalence",
        )
    elif verdict == "equivalent":
        receipt.update(
            whole=verdict, business_status=verdict, certificate="universal-whole-equivalence"
        )
    else:
        receipt["business_status"] = "unresolved"


def check(pid, raw, lean, validate_only=False):
    if validate_only:
        return _dispatch(pid, raw, lean, True)
    with proof_limits.proof_window():
        result = _dispatch(pid, raw, lean, False)
        if proof_limits.expired():
            result = dict(
                problem=pid,
                interface="r20",
                scope="r20-reference-only",
                criterion="r20-plan-graph",
                submission_sha256=late._hash(raw),
                whole="not-graded",
                stage="referee-timeout",
                timeout_phase=proof_limits.current_phase(),
            )
        result["proof_timeout_seconds"] = proof_limits.PROOF_SECONDS
        result["strict_result"] = {
            "equivalent": "correct",
            "different": "not-passed",
            "unknown": "unknown",
        }.get(result["whole"], "not-graded")
        from . import verdict32
        return verdict32.classify(result)


def _dispatch(pid, raw, lean, validate_only):
    import judge

    receipt = dict(
        problem=pid,
        interface="r20",
        scope="r20-reference-only",
        criterion="r20-plan-graph",
        whole="not-graded",
        submission_sha256=late._hash(raw),
    )
    try:
        refs = _reference(pid)
        public = _contract(pid, refs)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return dict(receipt, stage="reference-unavailable", reason=str(exc)[:500])
    try:
        receipt["reference_modules"] = public["reference_modules"]
        if pid == "P0462":
            receipt["allocation_rule"] = "divisible"
        from . import structured20
        doc = judge.unpack(raw)
        if isinstance(doc, dict) and doc.get("version") == structured20.VERSION:
            model = structured20.compile_fields(pid, doc)
            receipt.update(input_version=structured20.VERSION, example_based=True,
                           edited_fields=model["edited_fields"],
                           contract_sha256=model["contract_sha256"],
                           scope="r20-reference-only")
        else:
            model = terms.compile_model(doc, public)
            receipt.update(input_version="whole-model-1", example_based=False)
        if pid == "P0478":
            receipt.update(scored_component="primary", scored_components=["primary"],
                           unscored_components=["general"])
        elif pid == "P0507":
            receipt.update(scored_components=["diffusion", "queue"], unscored_components=[])
        if receipt["example_based"] and "scored_components" in receipt:
            receipt["scored_edited_fields"] = [
                field for field in model["edited_fields"]
                if field.split(".", 1)[0] in receipt["scored_components"]
            ]
    except (ValueError, UnicodeError, TypeError, RecursionError, KeyError) as exc:
        return dict(receipt, stage="invalid-submission", whole="not-graded", reason=str(exc)[:500])
    if validate_only:
        return dict(receipt, stage="valid-syntax")
    if not lean:
        return dict(receipt, stage="dependency-unavailable", reason="Lean 4.8.0 is required.")
    from whole.public_model import _toolchain_version

    try:
        exe = Path(shutil.which(str(lean)) or str(lean)).resolve()
        version = _toolchain_version(str(exe), exe.stat().st_mtime_ns)
        if "version 4.8.0," not in version:
            return dict(receipt, stage="dependency-unavailable", reason="Lean 4.8.0 required")
        lean = str(exe)
    except (OSError, subprocess.CalledProcessError) as exc:
        return dict(receipt, stage="dependency-unavailable", reason=str(exc)[:500])
    except subprocess.TimeoutExpired:
        return dict(receipt, stage="referee-timeout", timeout_phase=proof_limits.current_phase())
    with proof_limits.proof_window():
        try:
            with tempfile.TemporaryDirectory(prefix="r20-model-") as tmp:
                _verify(pid, refs, model, lean, Path(tmp), receipt)
                from . import business_proofs, supplement
                if not receipt.get("example_based") and not receipt.get("proof_extension"):
                    supplement.extend(pid, Path(tmp), lean, receipt, interface="r20")
                business_proofs.attempt(pid, "r20", Path(tmp), lean, receipt)
                business_proofs.bind_submission(receipt, raw)
        except subprocess.TimeoutExpired:
            return dict(
                receipt,
                stage="referee-timeout",
                whole="not-graded",
                timeout_phase=proof_limits.current_phase(),
            )
        except basis.pilot.grade.MathlibUnavailable as exc:
            return dict(receipt, stage="dependency-unavailable", reason=str(exc)[:500])
        except (ValueError, OSError, RuntimeError) as exc:
            stage = proof_limits.current_phase()
            return dict(
                receipt,
                stage="invalid-submission" if stage == "r20-submission" else "evaluator-error",
                whole="not-graded",
                phase=stage,
                reason=str(exc)[:700],
            )
        if proof_limits.expired():
            return dict(receipt, stage="referee-timeout", whole="not-graded")
    return receipt
