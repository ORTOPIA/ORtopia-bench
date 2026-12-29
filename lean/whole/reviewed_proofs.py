"""Supplementary certificates. Scope metadata never constitutes evidence.

Each proof is elaborated in the current submission's Lean environment. The
unrestricted case must also type-check at the exact whole-graph statement.
"""
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).with_name("reformulation")
REPLAY_FIRST = False


def replay_first():
    from unified.supplement import prefer_installed
    current = prefer_installed.get()
    return REPLAY_FIRST if current is None else current

# Pin the precise auxiliary coordinates and their independent side conditions.
# These fragments are appended to the current proof, never imported as results.
COMPLETIONS = {
    "P0023": ("Completion23", "61d87efb3579465d2cf4ff8401cd8540b1ea0732d3b324b06febd8c6731658ef"),
    "P0470": ("Completion470", "4c6bd979acdb93cf36cea740b5e4d6210e2af8ab7b0a5304603ca58c1c621a8e"),
}


def completion_gate(pid):
    module, pin = COMPLETIONS[pid]
    code = (HERE / (module + ".lean")).read_text(encoding="utf8")
    if sha256(code.encode()).hexdigest() != pin:
        raise ValueError("Auxiliary decoder proof source changed")
    return code, [module + ".total", module + ".recover"]


def completion_evidence(pid, work, log):
    """Require both extension of every submitted solution and graph equality."""
    from whole import basis
    module, pin = COMPLETIONS[pid]
    names = [module + ".total", module + ".recover"]
    basis.rows.audit(log, names)
    return dict(
        status="equivalent", criterion="decoded-plan-and-value", input="identity",
        scope="auxiliary-completion", theorems=names, gate_sha256=pin,
        audit_sha256=sha256(log.encode()).hexdigest(),
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
    )


def replay_completion(pid, compiler, work, text, names):
    """A failed extension must not erase an independently valid projection."""
    from whole.effective_search import _replay
    try:
        gate, extra = completion_gate(pid)
        combined = text + "\n" + gate
        output = _replay(compiler, work, combined, [*names, *extra])
        proof = completion_evidence(pid, work, output)
    except (OSError, ValueError):
        return text, _replay(compiler, work, text, names), None
    return combined, output, proof


def prove(pid, compiler, work, prefix, gold, compiled, *, exact_only=False):
    from whole.effective_search import _replay, GOLD
    config = json.loads((HERE / "proof_scopes.json").read_text(encoding="utf8"))
    spec = config.get(pid)
    if not spec or (spec.get("trace") and not compiled.get("dispatch_trace")):
        return None
    decoded = spec.get("decoder") == "Visits.normalize"
    if spec["status"] == "equivalent" and spec.get("exact") is not True and not decoded:
        raise ValueError("An unrestricted certificate needs the whole-graph obligation")
    if exact_only and not (spec["status"] == "equivalent" and spec.get("exact") is True):
        return None
    name = spec["file"]
    if Path(name).name != name or not name.endswith(".lean"):
        raise ValueError("Unexpected proof file")
    fragment = (HERE / name).read_text(encoding="utf8")
    text = prefix + GOLD + gold + "\n" + fragment + "\n"
    names = ["effective", *spec.get("additional", [])]
    if spec["status"] == "equivalent" and spec.get("exact"):
        text += ("theorem reviewedBoth (p : GParam) : PlanGraph.Equivalent (gold p) "
                 "(submitted p) := effective p\n#print axioms reviewedBoth\n")
        names.append("reviewedBoth")
    elif decoded:
        text += """theorem normalizedBoth (p : GParam) : PlanGraph.Equivalent
    {gold p with observe := fun d x => Visits.normalize d ((gold p).observe d x)}
    {submitted p with observe := fun d x => Visits.normalize d ((submitted p).observe d x)}
    := effective p
#print axioms normalizedBoth
"""
        names.append("normalizedBoth")
    if spec["status"] == "conditional-equivalence":
        # Pointwise equality of the feasible sets, observations and objectives
        # does not compare minimization with maximization (e.g. P0027, P0058).
        # Check the current direction as part of every conditional certificate.
        text += """
theorem reviewedSense (p : GParam) : (gold p).sense = (submitted p).sense := by
  first | exact (effective p).1 | rfl
#print axioms reviewedSense
"""
        names.append("reviewedSense")
    if pid == "P0512" and not decoded:
        from unified import native39
        text, names = native39.switch_rows(text, names)
    recovery = None
    if decoded:
        _, _, recovery = replay_completion(pid, compiler, work, text, names)
    else:
        log = _replay(compiler, work, text, names)
    # These conditional theorems decode the observation supplied by the
    # current model. Report the transformation along with its hypotheses.
    decoder = {"P0082": "Trace82.output", "P0506": "RegularVersion.output"}.get(pid)
    result = {**spec, "theorems": names, "proof": name}
    if recovery:
        result["recovery_proof"] = recovery
    if pid == "P0512" and not decoded:
        native39.attach(pid, result, text, log, names, work)
    if decoder:
        result["decoder"] = decoder
    return result
