"""Additional mathematical rows and live counterexamples.

Two contracts omitted an operator. Its definition is emitted in Submission,
never inferred from a problem ID, a label or an old proof. A successful test
is a refutation of the indicated requirement, not a generic assertion about
the infima of stochastic control problems.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis
from . import interface35


FIELDS = {
    "P0498": {
        "feature_arguments": ["context-and-posted-price", "context-only"],
        "post_exploration": ["causal-private", "algorithm-1"],
    },
    "P0505": {
        "diffusion_low_if": ["lt", "le"],
        "sampled_low_if": ["lt", "le"],
    },
}

# Each test must audit the corresponding theorem, not just its helper lemmas.
CASES = {
    "P0465": (
        "Retail41.separation", "optimal-cycle-and-finite-evaluation",
        "The selected model prices on opening stock. With the same optimal cycle "
        "rate zero, its 100-period evaluation can be -9/100. Pricing after the "
        "order cannot reproduce this pair. This does not separate long-run rates.",
        "06ae9bfea5afffcd5c4be1645c93b449d997980a245183a87caa50f30a2172d6"),
    "P0498": (
        "Pricing41.expectedGap", "algorithm-and-expected-revenue",
        "On three periods the posted-price feature in line 10 forces a last "
        "price of one for every release and estimate. The submitted private "
        "policy can post 3/4 and earn strictly more in expectation.",
        "a748202e20bce8317582396c73dead31bbe283edfa4657009631352cce61c71d"),
    "P0505": (
        "Switch41.witness", "pointwise-diffusion-feedback",
        "Equation (2.25) includes equality in the low mode. No submitted "
        "strict-threshold rule reproduces it at all initial workloads. "
        "Finite-queue sampling agrees. No cost gap is asserted.",
        "d64b5e1fe375cdc01cc7c05185e0eadc1b08d260bf5e2d0d94d1fd69c58625e6"),
    "P0512": (
        "Hire41.strictGap", "working-state-incentive-constraint",
        "At a random start, testing the state before the jump misses the "
        "reference pointwise IC. At the same switching policy the example "
        "earns 7 against a bound of 13/2 under the first-event law. "
        "No comparison of unrestricted optima is asserted.",
        "33035158a747c7da5f266c60b1d44b37a1dc6056a8f17e1d70b37bb2b699df35"),
}
PINS = {
    "P0465": "9e615713584a694470cefbeb56aab6ee3746b7de0af783737f121cc11579607f",
    "P0498": "7a5440f637f6f5245136d7f8ad21059b072d3f11cf5b3349a45f170e2b30a935",
    "P0505": "1f5fe5d3d16a96d0363927c0b1883f59be33d484ab1db3ef305aaa945cd2020d",
    "P0512": "25c6128fe222713168e357e58e72476b34fb30a24ddfd6e9af024e8aa35f2268"
}


def validate(pid, fields):
    spec = FIELDS.get(pid)
    if (not spec or not isinstance(fields, dict) or set(fields) != set(spec)
            or any(fields[k] not in options for k, options in spec.items())):
        raise ValueError("Invalid mathematical_rows for this contract")
    return fields


def declarations(pid, fields):
    if not fields:
        return ""
    validate(pid, fields)
    if pid == "P0498":
        argument = "b" if fields["feature_arguments"] == "context-and-posted-price" else "0"
        return ("def submittedFeature (phi : Fin 9 → ℝ → ℝ) (a : Fin 9) (b : ℝ) : ℝ := phi a "
                + argument + "\n")
    rows = []
    for name, field in (("submittedDiffusion", "diffusion_low_if"), ("submittedSample", "sampled_low_if")):
        op = {"lt": "<", "le": "≤"}[fields[field]]
        rows.append(f"def {name} {{α : Type}} (lo hi : α) (z w : ℝ) : α := if w {op} z then lo else hi\n")
    return "".join(rows)


def _applicable(pid, fields):
    if pid not in FIELDS:
        return not fields
    if not fields:
        return False
    validate(pid, fields)
    if pid == "P0498":
        return fields["post_exploration"] == "causal-private" and fields["feature_arguments"] == "context-and-posted-price"
    return True


def _hash(data):
    return sha256(data.encode("utf8")).hexdigest()


def _source(pid):
    main, _, _, manuscript = CASES[pid]
    reference = basis.rows.problem_dirs()[pid] / "mathematical_model.tex"
    if _hash(reference.read_text(encoding="utf8")) != manuscript:
        raise ValueError("Reference equations changed")
    src = (Path(__file__).with_suffix("") / (pid + ".lean")).read_text(encoding="utf8")
    names = re.findall(r"(?m)^#print axioms ([\w.]+)$", src)
    if (_hash(src) != PINS.get(pid) or main not in names or len(set(names)) != len(names)
            or re.search(r"\b(sorry|admit|axiom|unsafe)\b", src)):
        raise ValueError("Unreviewed proof source")
    return src, names


def attempt(pid, work, compiler, compiled, receipt):
    if pid not in CASES or receipt.get("stage") != "lean" or proof_limits.expired():
        return
    fields = compiled.get("mathematical_rows")
    if fields:
        receipt["mathematical_rows"] = fields
    if not _applicable(pid, fields):
        return
    if not fields and receipt.get("whole") != "different":
        return
    try:
        src, names = _source(pid)
        with proof_limits.attempt_window(360):
            output = basis.rows.run_lean(compiler, work, ["--stdin"], src)
            basis.rows.audit(output, names)
            if proof_limits.expired() or "sorryAx" in output:
                return
            receipt["counterexample41"] = dict(
                problem=pid, audited=True, theorems=names, source_sha256=_hash(src),
                audit_sha256=_hash(output), mathematical_model_sha256=CASES[pid][3],
                **{k: sha256((work / n).read_bytes()).hexdigest() for k, n in
                   zip(interface35.BINDING, ("Submission.lean", "WholeReference.lean"))})
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
        # Failure of proof search must not be converted to a failed model.
        return


def classify(r, raw):
    pid = r.get("problem")
    if (pid not in CASES or r.get("stage") != "lean" or r.get("interface") != "default"
            or r.get("variants") is not None or r.get("submission_sha256") != sha256(raw).hexdigest()):
        return None
    proof = r.get("counterexample41")
    if not isinstance(proof, dict) or not interface35._bound(r, proof):
        return None
    try:
        import judge
        fields = judge.unpack(raw).get("mathematical_rows")
        if r.get("mathematical_rows") != fields or not _applicable(pid, fields):
            return None
        src, names = _source(pid)
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return None
    _, criterion, detail, manuscript = CASES[pid]
    if (proof.get("audited") is not True or proof.get("problem") != pid
            or proof.get("theorems") != names or proof.get("source_sha256") != _hash(src)
            or proof.get("mathematical_model_sha256") != manuscript
            or not interface35._hash(proof.get("audit_sha256"))):
        return None
    return dict(verdict="fail", reason="same-input-counterexample", criterion=criterion,
                target="reference-mathematics", semantic_evidence=dict(
                    detail=detail, theorems=names, source_sha256=_hash(src), kind="reference-requirement"))
