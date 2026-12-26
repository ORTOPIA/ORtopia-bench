"""R30 direct witnesses against the current WholeReference and Submission.

The fourteen historical plans have seven distinct mathematical interfaces.
Where the public contract changed, their lemmas are restated on that contract.
The proof assets below contain no archived submissions or reference models.
"""

from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis
from .late_adapter import _read

ROOT = Path(__file__).resolve().with_name("direct30")
PIN = "b8780140897b48ded19aaa31295b7d54e892068fb321f058fd62be7d2aaacbe3"
HEADER = """import Submission
import GraphTransfer
import PlanGraph
import Pilot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
"""
INTRO = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
namespace Direct30
open WholeReference
open scoped BigOperators
variable {p : WholeReference.Parameter}
"""


@lru_cache(maxsize=1)
def _index():
    return json.loads(_read(ROOT / "manifest.json", PIN))


def routes():
    """List the historical families sharing each live, typed port."""
    return {key: list(entry["rounds"]) for key, entry in _index()["cases"].items()}


def _source(pid):
    index = _index()
    case = index["cases"][pid]
    link = _read(ROOT / "Link.lean", index["link"]).decode()
    body = _read(ROOT / (pid + ".lean"), case["sha256"]).decode()
    targets = ["Direct30." + k for k in case["targets"] + ["liveRows", "liveScore", "liveGraph"]]
    # Do not reorder conjunctions inside P0522's deeply nested integrals.
    link = link.replace("{{row_defs}}", "" if pid == "P0522" else "model,")
    imports = ""
    if pid == "P0522":
        imports = ("import Mathlib.MeasureTheory.Integral.SetIntegral\n"
                   "import Mathlib.MeasureTheory.Measure.Lebesgue.Basic\n")
    src = HEADER + imports + INTRO + body + "\n" + link + "\n"
    return src + "".join("#print axioms " + k + "\n" for k in targets), targets


def _verify(pid, work, compiler):
    src, targets = _source(pid)
    proof_limits.mark_phase("direct30")
    log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
    basis.rows.audit(log, targets)
    states = re.findall(r"(?m)^Pilot\.Status\.(equivalent|unknown)\s*$", log)
    if len(states) != 3:
        raise ValueError("Invalid or ambiguous local proof status")
    proved = [name for name, status in zip(("feasible-rows", "objective-values"), states)
              if status == "equivalent"]
    if not proved or proof_limits.expired():
        return None
    whole = states[-1] == "equivalent"
    if whole and len(proved) != 2:
        raise ValueError("Missing graph premises")
    case = _index()["cases"][pid]
    used = [name for name, status in zip(targets[-3:], states) if status == "equivalent"]
    evidence = dict(
        route="direct30", scope="current-reference-graph" if whole else "component-only",
        status="equivalent" if whole else "specialized-theorem-only",
        whole_verdict=whole, components=proved, proof_sources=case["rounds"],
        theorems=used, audited=targets, reference_lemmas=targets[:-3],
        source_sha256=sha256(src.encode()).hexdigest(),
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
        audit_sha256=sha256(log.encode()).hexdigest(),
    )
    if not whole:
        return {"specialized": [evidence]}
    return dict(problem=pid, stage="lean", whole="equivalent", criterion="lean-plan-1",
                scope="reference-only", business_status="equivalent",
                certificate="universal-whole-equivalence", effective_check={"fixed": evidence},
                proof_route="direct30")


def check_ready(pid, work, compiler):
    """Only for a fresh current build of the default WholeReference contract."""
    if pid not in routes() or proof_limits.expired():
        return None
    work = Path(work)
    if not all((work / (n + ext)).is_file() for n in ("WholeReference", "Submission")
               for ext in (".olean", ".lean")):
        return None
    try:
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
        with proof_limits.attempt_window(140):
            return _verify(pid, work, compiler)
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return None
