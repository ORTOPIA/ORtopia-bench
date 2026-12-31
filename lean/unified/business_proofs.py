"""Replay statement-level Lean obligations on the current compiled model.

A route identifies a theorem to try, never an answer. The evaluator owns the
modules and checks their digests, type checking and axiom reports. Public
receipts (including serialized copies of successful certificates) are not inputs.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis

HERE = Path(__file__).resolve().parent
PROOFS = HERE / "business_proofs"
PIN = "bee752ee9d628d0e05dbe190ee4cd8669aa022a5d72df0c34da34501b14b2b7c"
BINDING = ("compiled_submission_sha256", "reference_sha256")


def _hash(b):
    return sha256(b).hexdigest()


def _read(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


@lru_cache(maxsize=1)
def obligations():
    data = _read(PROOFS / "obligations.json")
    if _hash(data) != PIN:
        raise ValueError("Business obligation manifest changed")
    return json.loads(data)


def _modules(pid, spec):
    """Use existing evaluator sources. Never read a prior participant model."""
    from . import semantic32
    pins = spec["modules"]
    chain = {}
    if "Proof" in pins and ("Rows" in pins or "Witness" in pins):
        chain["Proof"] = _read(HERE / "routes" / (pins["Proof"] + ".lean"))
    if "Witness" in pins:
        chain["Witness"] = _read(HERE / "strict34" / (pid + ".lean"))
    elif "Recovery" in pins:
        chain["Recovery"] = _read(HERE / "r20_probes" / ("recovery" + pid[-3:] + ".lean"))
    elif set(pins) != {"Business"}:
        # A standalone obligation imports the live Submission directly.
        # No older semantic chain is materialized for this proof shape.
        raw = semantic32._chain(pid)
        if _hash(raw["Repair"].replace(b"\r\n", b"\n")) != pins["Repair"]:
            raw["Repair"] = semantic32._gate(pid, raw["Repair"])[0]
        chain.update(raw)
    for name, source in (("Boundary", "domain37/" + pid + ".lean"),
                         ("SectionsMap", "transfer39/Sections.lean"),
                         ("Controller", "real31_extra/" + pid + ".lean")):
        if name in pins:
            chain[name] = b"import Repair\n" + _read(HERE / source)
    if "pair_module" in spec:
        chain["Business"] = _read(HERE.parent / "whole" / "pair_proofs" / (spec["pair_module"] + ".lean"))
    else:
        chain["Business"] = _read(PROOFS / (pid + ".lean"))
    if "ValidBound" in pins:
        chain["ValidBound"] = _read(PROOFS / (pid + "_ValidBound.lean"))
    if "Resolution" in pins:
        chain["Resolution"] = _read(PROOFS / (pid + "_Resolution.lean"))
    chain = {key: code.replace(b"\r\n", b"\n") for key, code in chain.items()}
    if {key: _hash(value) for key, value in chain.items()} != pins:
        raise ValueError("Business theorem dependency changed")
    return chain


class _LiveProof(dict):
    """Only created after replay. JSON input cannot construct this type."""

    def __init__(self, **fields):
        super().__init__(fields)
        self._fingerprint = self.fingerprint()
        self._submission = None

    def fingerprint(self):
        return _hash(json.dumps(self, sort_keys=True).encode())


def bind_submission(receipt, raw):
    """The front end alone has both the original bytes and compiler result."""
    proof = receipt.get("business_proof")
    if isinstance(proof, _LiveProof) and proof._submission is None:
        proof._submission = _hash(raw)


def _prove(pid, spec, work, compiler, binding, root, reuse):
    chain = _modules(pid, spec)
    actual = dict(zip(BINDING, (_hash((work / file).read_bytes())
                               for file in ("Submission.lean", "WholeReference.lean"))))
    if actual != binding:
        raise ValueError("Current models differ from the active binding")
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    # Only copy dependencies of the model and the referee kernel. In particular
    # do not inherit an old Proof.olean or a submission-specific business lemma.
    if reuse is None:
        for path in work.glob("*.olean"):
            if path.stem not in chain:
                shutil.copyfile(path, root / path.name)
    compiled, logs = {}, {}
    witnessed = []
    for name, body in chain.items():
        proof_limits.mark_phase("business-" + name)
        digest = _hash(body)
        # Reuse a module only inside the very same semantic32 compiler session.
        if (reuse and reuse["module_sha256"].get(name) == digest
                and (root / (name + ".olean")).is_file()
                and (root / (name + ".lean")).read_bytes() == body):
            logs[name] = reuse["log_sha256"][name]
        else:
            (root / (name + ".lean")).write_bytes(body)
            log = basis.rows.run_lean(compiler, root, [
                "-j1", "-Dlinter.unusedVariables=false", "-o", name + ".olean", name + ".lean"])
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                raise ValueError("Incomplete business proof")
            if name in ("Business", "ValidBound", "Resolution"):
                names = re.findall(r"(?m)^#print axioms ([\w.]+)", body.decode("utf8"))
                if not names:
                    raise ValueError("Missing theorem audit")
                basis.rows.audit(log, names)
                witnessed.extend(names)
            logs[name] = _hash(log.encode())
        compiled[name] = digest
    if (spec["claim"] not in spec["required"] or
            not set(spec["required"]).issubset(witnessed) or proof_limits.expired()):
        raise ValueError("Missing business obligation")
    return _LiveProof(problem=pid, interface=spec["interface"], manifest_sha256=PIN,
                      claim=spec["claim"], theorems=list(spec["required"]),
                      module_sha256=compiled, log_sha256=logs, **actual)


def attempt(pid, interface, work, compiler, receipt, *, root=None, reuse=None):
    """Run inside the normal proof deadline. Failure gives no new verdict."""
    from . import business
    if (pid not in obligations() or receipt.get("stage") != "lean"
            or receipt.get("variants") is not None or not receipt.get("lean_binding")
            or proof_limits.expired() or "business_proof" in receipt):
        return
    phase = proof_limits.current_phase()
    try:
        spec = obligations()[pid]
        if "pair_module" in spec and receipt.get("proof_route") != "live-pair-separation":
            return
        if interface != spec["interface"] or not business.source_matches(pid):
            return
        args = pid, spec, Path(work), compiler, receipt["lean_binding"]
        with proof_limits.attempt_window(720):
            if reuse is not None:
                if any(reuse.get(k) != receipt["lean_binding"][k] for k in BINDING):
                    raise ValueError("Cannot reuse modules across models")
                evidence = _prove(*args, root, reuse)
            else:
                with tempfile.TemporaryDirectory(prefix="ortopia-business-") as tmp:
                    evidence = _prove(*args, Path(tmp), None)
        receipt["business_proof"] = evidence
    except (ValueError, OSError, RuntimeError, KeyError, subprocess.TimeoutExpired) as exc:
        receipt["business_attempt"] = dict(stage=proof_limits.current_phase(),
                                           status="unproved", reason=str(exc)[:400])
    finally:
        proof_limits.mark_phase(phase)


def evidence(receipt):
    """Return only the conclusion of an audited, live, correctly scoped proof."""
    proof = receipt.get("business_proof")
    if (not isinstance(proof, _LiveProof) or not proof._submission
            or proof._submission != receipt.get("submission_sha256")
            or proof._fingerprint != proof.fingerprint()):
        return None
    pid = receipt.get("problem")
    spec = obligations().get(pid)
    binding = receipt.get("lean_binding", {})
    if (not spec or receipt.get("stage") != "lean"
            or receipt.get("variants") is not None or proof.get("problem") != pid
            or receipt.get("interface") != spec["interface"]
            or proof.get("interface") != spec["interface"] or proof.get("manifest_sha256") != PIN
            or proof.get("claim") != spec["claim"] or proof.get("theorems") != spec["required"]
            or proof.get("module_sha256") != spec["modules"]
            or not isinstance(proof.get("log_sha256"), dict)
            or proof["log_sha256"].keys() != spec["modules"].keys()
            or not all(re.fullmatch("[0-9a-f]{64}", s) for s in proof["log_sha256"].values())
            or any(not binding.get(k) or binding[k] != proof.get(k) for k in BINDING)
            or receipt.get(BINDING[0], binding[BINDING[0]]) != binding[BINDING[0]]):
        return None
    return spec


def conclusion(spec):
    # A pinned proof of an extra premise or of a component is not a proof
    # for the full problem. Do not promote a rawMismatch diagnostic either.
    name = spec["claim"]
    target = name.rsplit(".", 1)[-1]
    kind = "incomplete"
    if "pair_module" in spec and target == "separation":
        return "counterexample", name, spec["note"]
    if target in ("allPairs", "arcGraph", "statementRows"):
        kind = "source"
    elif target in ("menuMismatch", "positiveType", "interiorFailure",
                    "missingSchedule", "stockoutGap", "missingOrder"):
        kind = "counterexample"
    return kind, name, spec["note"]

