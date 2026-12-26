"""Independently check the unconverted graph while its decoder is in scope.

Each witness proves the negation of PlanGraph.Equivalent on the current
Submission. The decoder proof concerns a different statement and is retained.
"""
from hashlib import sha256
from pathlib import Path
import subprocess

import proof_limits
from whole import basis


# Only these trusted sources can be imported into the temporary proof tree.
PINS = {
    "P0112": "c04b0c9d04043c6f3454cef33c1b6ca8e614d3b8148b1431157f7debf7da6d99",
    "P0191": "dea9bec0b1899eac50af142a5ca6a1fce5689cabfc101291fb5bcd5d6bbe3323",
    "P0199": "256d540cc8447854269d939fb7aef2432d895cfdc7531af05f939a57f8837c0c",
    "P0202": "c679a913cf8dfd06f63770e9b6973acbefc6c83d06ad5bc3ed6739588761e2ea",
    "P0204": "b681b5554e53cb093401892d3beef036dfa805aba9cef03ff73bc803d5bfc74f",
    "P0206": "4af9965f07fefa2b794600615e0c6af6c80f0b7c881b2d01be4e04a64c9588a4",
    "P0435": "936477b8cd3d1a0d229e1ca5c076d36a6b872b6c20239516a9a281bb1166b9de",
    "P0436": "2e9438ad9107dc802e7effa1bf28815329712473444108f1e3cb893b0bb8a97e",
    "P0437": "e36ad3b2b3b82ce34a1a5135760f2471ed945d4bdbc1a6f4a079f4e88af11438",
    "P0446": "1c210bf6a8d444468bd6694b71cbfd95512be8ff11222332b2ede7b0da3e154d",
    "P0454": "4c13f6b40a88ade9e95a8acd3d16d7341c05a79abc8411532ea21bcd290c5762",
    "P0458": "a86d65befa206f462b474cfb3f5545877bfd0b1867148d931dd32d7b740ab435",
    "P0460": "15cd2e097acf1cb9ccf4cd370db00903c79860b82f323370752a6ed3df493c7f",
}


def source(pid):
    pin = PINS[pid]
    text = (Path(__file__).with_suffix("") / (pid + ".lean")).read_text(encoding="utf8")
    if sha256(text.encode()).hexdigest() != pin:
        raise ValueError("Changed graph proof source")
    return text


def check_ready(pid, work, compiler, checked):
    if (pid not in PINS or checked.get("status") != "unknown"
            or checked.get("business_status") != "equivalent"
            or "Proof" not in checked.get("modules", {})
            or checked.get("reference", "WholeReference.lean") != "WholeReference.lean"):
        return None
    return _prove(pid, work, compiler, checked)


def standalone(pid, work, compiler):
    """Run a self-contained witness even if no historical decoder elaborates."""
    if pid not in PINS or proof_limits.expired():
        return None
    try:
        if not source(pid).startswith("import PlanGraph\nimport Submission\n"):
            return None
        checked = dict(
            modules={},
            compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
            reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
        )
    except (ValueError, OSError):
        return None
    proof = _prove(pid, work, compiler, checked)
    if proof is None:
        return None
    return dict(
        problem=pid, stage="lean", whole="different", business_status="counterexample-needs-review",
        proof_route="identity-graph-witness", scope="reference-only", strict_check=proof,
        effective_check={"fixed": proof}, certificate="refutation-of-whole-equivalence",
    )


def _prove(pid, work, compiler, checked):
    phase = proof_limits.current_phase()
    try:
        # Reserve time for returning the already checked decoder certificate.
        remaining = proof_limits.timeout_seconds()
        if remaining < 10:
            return None
        with proof_limits.attempt_window(min(140, remaining - 5)):
            proof_limits.mark_phase("identity-graph")
            log = basis.rows.run_lean(compiler, work, ["--stdin"], source(pid))
            names = ["Strict34.separate"]
            basis.rows.audit(log, names)
            if proof_limits.expired():
                return None
            return dict(
                status="different", route="identity-graph-witness",
                criterion="PlanGraph.Equivalent", theorems=names,
                limitation="The refutation concerns the unconverted public plan and objective only.",
                source_sha256=PINS[pid], audit_sha256=sha256(log.encode()).hexdigest(),
                modules=checked["modules"],
                compiled_submission_sha256=checked["compiled_submission_sha256"],
                reference_sha256=checked["reference_sha256"],
            )
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)
