"""Certify recovery of the full public decision and its exact objective.

The map must operate on the submitted observation. For coordinates represented
by a canonical value, the inverse relation must account for every original
plan and may not consult an optimizer or hidden submitted variables.
"""
from hashlib import sha256
from pathlib import Path
import subprocess

import proof_limits
from whole import basis


PINS = {
    "Advertising": "b01bae193a22e6cbd5dd01892e0b043fc6c974518490f9625a3b568e4014d562",
    "Cranes": "3aea6b4ae679ccc79234f41f81b32c6bd7cd381f545b66b1782ea356ec5dd622",
    "Destination": "d9319cc45488956d87ed8beb400793a6ba06bca512f6ef6edf8edec0cf9d0d19",
    "Profile": "78ef831a82a8869f6ffbfff471338da5416b0419f4cc5d93379229816d6983eb",
    "Public": "c5a7e5c1e7b98a3328d349cf9adb2ddeb465da09c045e5403eccdd789f18eaf4",
    "Vehicle": "773f028d98c2d0fcc69880ad2f335bdfafe340baaa4e91b86a47891d43fb61f3",
}


def strategy(pid, scope):
    """Select a theorem to attempt. Narrower observation goals do not qualify."""
    if scope == "plan-decoder":
        return ("Advertising" if pid == "P0454" else "Public", "public-plan-decoder", "identity")
    if scope == "canonical-inactive-coordinates":
        name = {"P0199": "Destination", "P0204": "Cranes"}.get(pid)
        if name:
            return name, "inactive-coordinates", "identity"
    if scope == "invertible-index-shift":
        return "Profile", "indexed-input", "lossless-index-shift"
    if scope == "vehicle-permutation":
        return "Vehicle", "vehicle-permutation", "identity"
    return None


def source(name):
    pin = PINS[name]
    code = (Path(__file__).with_suffix("") / (name + ".lean")).read_text(encoding="utf8")
    if sha256(code.encode()).hexdigest() != pin:
        raise ValueError("Changed recovery proof source")
    return code


def check(pid, scope, code, compiler, work):
    """Elaborate both gates in one invocation. Preserve the weaker gate on failure."""
    candidate = strategy(pid, scope)
    if candidate:
        name, target, mapping = candidate
        try:
            combined = code + "\n" + source(name)
            log = basis.rows.run_lean(compiler, work, ["--stdin"], combined)
        except (ValueError, OSError, RuntimeError):
            # Changed observations may still satisfy the original, weaker claim.
            pass
        else:
            names = ["ortopiaRecovery"]
            basis.rows.audit(log, names)
            if proof_limits.expired():
                raise subprocess.TimeoutExpired("lean", proof_limits.PROOF_SECONDS)
            proof = dict(status="equivalent", criterion="decoded-plan-and-value",
                         input=mapping, scope=target, theorems=names,
                         source_sha256=PINS[name],
                         gate_sha256=sha256(combined.encode()).hexdigest(),
                         audit_sha256=sha256(log.encode()).hexdigest())
            return combined, log, proof
    return code, basis.rows.run_lean(compiler, work, ["--stdin"], code), None
