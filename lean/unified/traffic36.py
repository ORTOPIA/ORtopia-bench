"""Check the traffic witness on one and the same admissible input."""
import subprocess

import proof_limits
from whole import basis
from . import late_adapter as late, library, interface35

PIN = "c43e7cd22d8a7a5bea36c125ba6a22dd3f15052af8ce31c26c157e7872df1a03"
NAMES = ("Traffic36.prepared", "Traffic36.admissible", "Traffic36.sameInput")


def verify(compiler, work, fixed):
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(90):
            proof_limits.mark_phase("same-traffic-input")
            src = late._read(late._BASE / "r20_probes/traffic36.lean", PIN)
            log = basis.rows.run_lean(compiler, work, ["--stdin"], src.decode())
            library.audit(log, NAMES)
            basis.rows.audit(log, NAMES)
            if proof_limits.expired():
                return
            fixed["module_sha256"]["Traffic36.lean"] = PIN
            fixed["audit_sha256"]["Traffic36.lean"] = late._hash(log.encode())
            fixed["theorems"].extend(NAMES)
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired):
        return
    finally:
        proof_limits.mark_phase(phase)


def classify(r):
    fixed = r.get("effective_check", {}).get("fixed", {})
    if (r.get("proof_route") == "r20-current-witness"
            and r.get("whole") == "different"
            and fixed.get("status") == "separated-feasibility"
            and fixed.get("criterion") == "feasible-existence"
            and fixed.get("module_sha256", {}).get("Traffic36.lean") == PIN
            and set(NAMES) | {"R20Probe.checked"} <= set(fixed.get("theorems", ()))
            and interface35._bound(r, fixed)
            and interface35._audit_chain(dict(fixed, log_sha256=fixed.get("audit_sha256")))):
        return dict(certified=False, refuted=True, scope="fixed-lane-orientation",
                    evidence="effective_check.fixed", theorem=NAMES[-1],
                    condition="Two vehicles can enter the same gap. The signal and adjacency data are "
                              "coherent and unchanged by preprocessing. Swapping the two lists "
                              "would change the given input.")
    return dict(certified=False, scope="traffic-encoding", evidence="semantic_check",
                condition="The prepared comparison swaps the two adjacency lists.")
