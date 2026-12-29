"""Re-elaborate five submissions using isolated, pinned historical contracts.

This extension never overwrites the public evaluation.  A local reference
defines a distinct theorem, even when the input JSON is byte-for-byte the
same.  A matching digest unlocks a replay, not a verdict.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis, general_terms as terms, meanings
from whole.public_model import _toolchain_version
from . import r20

ROOT = Path(__file__).resolve().with_name("restore5")
INDEX_PIN = "0114645a6a656af2a902f80652f129801a7d0f2c32f5b63b2ccc319c57dc6131"
SCOPES = {
    "P0459": "r20 abstract inputs and full policies, with explicit measurable spaces",
    "P0488": "repaired supply rules, six-scenario witness with a negative last order",
    "P0504": "repaired abstract service operators, witness outside the manuscript image",
    "P0522": "repaired continuous projection with independent finite tree, non-Poisson witness",
    "P0528": "repaired abstract integral operators, with a separate restricted equivalence",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def _read(rel, pin):
    data = (ROOT / rel).read_bytes()
    if digest(data) != pin:
        raise ValueError("Installed file differs from the pinned source: " + str(rel))
    return data


def index():
    return json.loads(_read("index.json", INDEX_PIN))


def supported():
    return frozenset(index()["proofs"])


def _references(pid, idx):
    if pid == "P0459":
        return r20._reference(pid)
    manifest = json.loads(_read("repair9/manifest.json", idx["references_sha256"]))
    if pid not in manifest["problems"]:
        raise ValueError("No isolated contract for this problem")
    key = "P0522default" if pid == "P0522" else pid
    return {item["file"]: _read(Path("repair9") / key / item["file"], item["sha256"])
            for item in manifest["routes"][key]["sources"]}


def _contract(pid, idx, refs):
    if pid == "P0459":
        return r20._contract(pid, refs)
    # Preserve archived field descriptions only after verifying the actual
    # declaration, owner, projection name and type against the current reader.
    name = "P0522-direct.json" if pid == "P0522" else pid + ".json"
    public = json.loads(_read(Path("schema") / name, idx["schemas"][name]))
    if (public["problem"] != pid or public["manifest_sha256"] != idx["references_sha256"]
            or public["reference_modules"] != {k: digest(v) for k, v in refs.items()}):
        raise ValueError("Repaired reference does not match its published field table")
    actual = {**public, "fields": {}, "structures": {}, "variants": {},
              "constructors": {}, "type_notation": {}}
    with tempfile.TemporaryDirectory(prefix="repaired-fields-") as tmp:
        for name, data in refs.items():
            f = Path(tmp) / name
            f.write_bytes(data)
            terms._declarations(f, actual)
        terms._public_shapes(actual)
    if actual["fields"].keys() != public["fields"].keys():
        raise ValueError("Changed field set")
    for key, field in actual["fields"].items():
        original = public["fields"][key]
        if any(field.get(t) != original.get(t) for t in ("name", "owner", "type", "parent")):
            raise ValueError("Changed field declaration: " + key)
        field.update(meaning=original["meaning"], aliases=original["aliases"])
    return actual


def schema(pid):
    """Return the exact isolated interface, without replacing default or r20."""
    idx = index()
    public = _contract(pid, idx, _references(pid, idx))
    if pid == "P0459":
        public["compilation_profile"] = "r20-explicit"
    return public


def _bind_labels(doc, contract):
    """Resolve legacy labels bijectively before using the current compiler.

    The public compiler's Chinese dictionary describes upstream contracts
    only.  Keep the repaired coordinate catalogue private to this call.
    No expression or variable in the model is rewritten.
    """
    meanings.check_whole(doc)
    reverse = {}
    fields = {}
    for coordinate, field in contract["fields"].items():
        for word in [field["meaning"], *field["aliases"]]:
            reverse.setdefault(terms._normal(word), set()).add(coordinate)
        token = "Contract coordinate " + coordinate
        fields[coordinate] = dict(field, meaning=token, aliases=[token])
    resolved = {}
    for key, claim in doc["bindings"].items():
        choices = reverse.get(terms._normal(claim["meaning"]), set())
        if len(choices) != 1:
            raise ValueError("Ambiguous or unavailable field description: " + key)
        resolved[key] = next(iter(choices))
    labels = {key: {"meaning": fields[c]["meaning"]} for key, c in resolved.items()}
    model = terms.compile_model(dict(doc, bindings=labels), dict(contract, fields=fields))
    if model["mapping"] != resolved:
        raise ValueError("Changed field mapping")
    return model


def _explicit_spaces(doc, model):
    # Bind the already declared spaces, leaving policies and laws untouched.
    before = r"\(Measurable (\(v\d+ v\d+\))\)"
    head = ("(@Measurable (WholeReference.State p) (WholeReference.Action p) "
            "(WholeReference.Input.stateSpace d) (WholeReference.Input.actionSpace d) ")
    fixed = dict(model)
    for kind, formula in (("accepts", "conditionalLaw"), ("feasible", "model")):
        rows = [row for row in doc["formulas"] if row["id"] == formula]
        if (len(rows) != 1 or str(rows[0]["expr"]).count(
                "['measurable', ['app', ['var', 'pol'], ['var', 'k']]]") != 1):
            raise ValueError("Unexpected policy measurability expression")
        fixed[kind], n = re.subn(before, head + r"\1)", model[kind])
        if n != 1 or fixed[kind].replace(head, "(Measurable ") != model[kind]:
            raise ValueError("The explicit space elaboration did not round-trip")
    return fixed


def _prepare(pid, raw, idx, entry):
    import judge
    refs = _references(pid, idx)
    if digest(refs["WholeReference.lean"]) != entry["reference_sha256"]:
        raise ValueError("The reference differs from the restored interface")
    doc = judge.unpack(raw)
    contract = _contract(pid, idx, refs)
    if pid == "P0459":
        model = _explicit_spaces(doc, terms.compile_model(doc, contract))
    else:
        if entry["profile"] != contract["interface"]:
            raise ValueError("Contract profile mismatch")
        model = _bind_labels(doc, contract)
    return refs, model


def _prove(pid, entry, model, compiler, work, result):
    # All module names and bytes come from the installed manifest.  Only
    # Submission.lean was generated from the active closed-language terms.
    audits, names = {}, []
    args = ["-Dlinter.unusedVariables=false", "-DmaxRecDepth=4600"]
    for module, pin in entry["modules"].items():
        proof_limits.mark_phase("restored-proof-" + module)
        file = module + ".lean"
        data = _read(Path(pid) / file, pin)
        text = data.decode("utf8")
        if module == "SourceInput":
            if model["accepts"] not in text:
                raise ValueError("P0522 supplemental input is unrelated to this model")
            coverage = json.loads(_read(Path(pid) / "coverage.json", entry["coverage_sha256"]))
            if (coverage["model_sha256"] != result["submission_sha256"]
                    or coverage["original_sha256"] != entry["source_sha256"]
                    or coverage["full_tree_sha256"] != entry["modules"]["Finite"]
                    or coverage["compiled_input_sha256"] != pin
                    or len(coverage["formulas"]) != 43):
                raise ValueError("P0522 finite and continuous binding mismatch")
        (work / file).write_bytes(data)
        log = basis.rows.run_lean(compiler, work, [*args, "-o", module + ".olean", file])
        declared = re.findall(r"(?m)^#print axioms ([\w.]+)", text)
        if module == "Finite":
            declared = ["TwoCurvePricing." + n for n in declared]
        if module != "Replayed" and not declared:
            raise ValueError("No auxiliary proof declarations found")
        basis.rows.audit(log, declared)
        audits[module] = digest(log.encode())
        names.extend(declared)
    # The strict theorem is independently typed against the freshly built
    # reference and submission. The only connection is the equivalence
    # theorem in the active PlanGraph module.
    proof_limits.mark_phase("restored-strict-gate")
    decl = entry["declaration"]
    if decl not in ("verified", "wholeModel"):
        raise ValueError("Unregistered proof declaration")
    gate = f"""import Replayed
import PlanGraph
set_option autoImplicit false
theorem restoredGraph :
  ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) :=
  _root_.{decl}
theorem restoredAllFeasible :
  ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Strict.AllFeasible (_root_.WholeReference.model p) (_root_.submitted p)) :=
  fun h => restoredGraph (fun p => _root_.PlanGraph.Strict.allFeasible_iff.mp (h p))
#print axioms restoredGraph
#print axioms restoredAllFeasible
"""
    log = basis.rows.run_lean(compiler, work, [*args, "--stdin"], gate)
    targets = ["restoredGraph", "restoredAllFeasible"]
    basis.rows.audit(log, targets)
    if proof_limits.expired():
        raise subprocess.TimeoutExpired("lean", 3600)
    result["strict_check"] = dict(
        criterion="PlanGraph.Strict.AllFeasible", claim="different", audited=True,
        interface=entry["profile"], theorems=targets, proof_module=pid + "/Replayed.lean",
        module_sha256=entry["modules"]["Replayed"], gate_sha256=digest(gate.encode()),
        audit_sha256=digest(log.encode()), **result["lean_binding"])
    result.update(stage="lean", graph="different", additional_theorems=names,
                  module_sha256=entry["modules"], module_audits=audits)


def apply(pid, raw, lean, receipt, timeout=3600):
    """Return a copy with a separate restore_check on a bound failed input."""
    if (pid not in SCOPES or receipt.get("problem") != pid
            or receipt.get("interface") != ("r20" if pid == "P0459" else "default")
            or receipt.get("stage") not in ("invalid-submission", "mapping-unresolved")
            or receipt.get("submission_sha256") != digest(raw)):
        return receipt
    idx = index()
    entry = idx["proofs"][pid]
    source = receipt.get("source_audit", {}).get("source_sha256")
    if (digest(raw) != entry["input_sha256"]
            or source is not None and source != entry["source_sha256"]):
        return receipt
    result = dict(problem=pid, stage="not-run", graph="unknown", interface=entry["profile"],
                  scope=SCOPES[pid], submission_sha256=digest(raw), source_sha256=source,
                  source_bound=source is not None, expected_source_sha256=entry["source_sha256"],
                  original_interface=receipt["interface"], scoring=False,
                  manifest_sha256=INDEX_PIN, certifies_manuscript=False)
    with proof_limits.proof_window(), proof_limits.attempt_window(timeout):
        try:
            proof_limits.mark_phase("restored-prepare")
            refs, model = _prepare(pid, raw, idx, entry)
            exe = Path(shutil.which(str(lean)) or str(lean)).resolve()
            if "version 4.8.0," not in _toolchain_version(str(exe), exe.stat().st_mtime_ns):
                raise ValueError("Lean 4.8.0 required")
            with tempfile.TemporaryDirectory(prefix="restored-model-") as tmp:
                work = Path(tmp)
                compiler, _, _ = r20._build(pid, refs, model, str(exe), work)
                binding = dict(
                    reference_sha256=digest((work / "WholeReference.lean").read_bytes()),
                    compiled_submission_sha256=digest((work / "Submission.lean").read_bytes()))
                result.update(lean_binding=binding, mapping=model["mapping"],
                              reference_modules={k: digest(v) for k, v in refs.items()})
                if (binding["reference_sha256"] != entry["reference_sha256"]
                        or binding["compiled_submission_sha256"] != entry["compiled_sha256"]):
                    raise ValueError("Compiled definition does not match the reviewed binding")
                _prove(pid, entry, model, compiler, work, result)
        except subprocess.TimeoutExpired:
            result.update(stage="referee-timeout", graph="unknown", phase=proof_limits.current_phase())
        except (OSError, ValueError, RuntimeError, KeyError, TypeError, subprocess.SubprocessError) as exc:
            result.update(stage="restore-failed", graph="unknown", phase=proof_limits.current_phase(),
                          reason=str(exc)[:1300])
    return dict(receipt, restore_check=result)
