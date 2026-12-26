"""Reusable proof patterns recovered from standalone R20–R28 calculations.

The archived model definitions are never imported. Each fixed calculation contributes
a traceable set of rewrites, case splits and arithmetic tactics. Some calculations
also have a direct proof fragment after replacing the original model imports.
Only a closed, audited theorem at the live proposition can establish a verdict.
"""

from pathlib import Path
from hashlib import sha256
import json, re, subprocess
from functools import lru_cache
import proof_limits
from whole import basis, graph_arithmetic
from .late_adapter import _read

ROOT = Path(__file__).resolve().with_name("fixed_transfer")
INDEX = "1ba23ea389bd74effeaf3e2e20277af75f27d223b146dc6f45e340fff0258dcf"
SCOPES = {
    "P0177": "minimum-thresholds-and-optimum-recovery",
    "P0189": "public-plan-counterexample",
    "P0446": "achievable-values",
    "P0455": "reference-to-submission-feasible-value",
    "P0458": "achievable-values",
    "P0460": "maximum-thresholds-under-originalRows",
}


@lru_cache(maxsize=1)
def routes():
    return json.loads(_read(ROOT / "rules.json", INDEX))


def _hash(raw):
    return sha256(raw).hexdigest()


def _shape(pid, rule, gold):
    if pid == "P0462":
        if (
            rule not in ("divisible", "wholeUnits")
            or gold != "AllocationVariants.model ." + rule + " p"
        ):
            raise ValueError("unregistered allocation branch")
        return "AllocationVariants.model"
    if rule != "fixed" or gold != "WholeReference.model p":
        raise ValueError("unregistered reference")
    return "WholeReference.model"


def _search(pid, rule, gold):
    ref = _shape(pid, rule, gold)
    items = routes()[pid]
    steps = {s for i in items for s in i["tactics"]}
    # Avoid recursively opening the same indexed sum on both axes. A sum
    # rewrite unfolds only when the source actually used that reduction.
    tools = sorted({s for i in items for s in i["rules"]} - {"Finset.sum_comm"})
    simp = ", ".join(dict.fromkeys(["submitted", ref, "true_and", "and_true", "and_self", *tools]))
    finish = ["assumption", "rfl", "exact hx", "ortopia_from hx"]
    for tactic in ["decide", "omega", "ring", "linarith", "nlinarith", "positivity"]:
        if tactic in steps:
            finish.append(tactic)
    if "ext" in steps or "funext" in steps:
        finish.append("(funext t; solve | rfl | simp | ring)")
    if "split_ifs" in steps or "by_cases" in steps:
        finish.append("(split <;> solve | assumption | rfl | simp_all | linarith)")
    solve = "(solve | " + " | ".join(finish) + ")"
    actions = [f"(simp only [{simp}] at hx ⊢ <;> {solve})", f"(simp only [{simp}] <;> {solve})"]
    if "norm_num" in steps:
        actions.append(f"(norm_num [{simp}] at hx ⊢ <;> {solve})")
    if "constructor" in steps:
        actions.append(f"(simp only [{simp}] at hx ⊢ <;> constructor <;> {solve})")
    if "simpa" in steps:
        actions.append(f"(simpa only [{simp}] using hx)")
    close = "(solve | " + solve + " | " + " | ".join(actions) + ")"
    lift = "    first\n" + "".join(
        f"    | ortopia_try 180000 => (refine ⟨{z}, ?_, ?_, ?_⟩ <;> {close})\n"
        for z in ["x", "x.1", "(x, 0)", "(x, ())"]
    )
    return (
        "".join("import " + n + "\n" for n in graph_arithmetic.IMPORTS)
        + f"""import Mathlib.Tactic.Positivity
import Pilot
import Submission
import GraphTransfer
import PlanGraph
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 6200
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
theorem r29checked : ∀ p : GParam, PlanGraph.Equivalent ({gold}) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
{lift}  · intro d hd x hx
{lift}end
#print axioms r29checked
"""
    )


def _certificate(pid, work, compiler, src, kind, scope, rule):
    # A threshold, projected value or one-sided theorem may be useful but does
    # not prove a full graph. Let Lean choose the polarity, including unknown.
    gold = "WholeReference.model p" if rule == "fixed" else f"AllocationVariants.model .{rule} p"
    _shape(pid, rule, gold)
    src += f"""
set_option maxHeartbeats 1300000
def r29LiveGraph : Pilot.Finding
    (∀ p : GParam, PlanGraph.Equivalent ({gold}) (submitted p)) := by
  first
  | exact .equivalent r29checked
  | exact .different r29checked
  | exact .unknown
#print axioms r29LiveGraph
#reduce r29LiveGraph.status
"""
    with proof_limits.attempt_window(160 if kind == "direct" else 52):
        proof_limits.mark_phase("fixed-transfer-" + kind)
        output = basis.rows.run_lean(compiler, work, ["--stdin"], src)
        basis.rows.audit(output, ["r29checked", "r29LiveGraph"])
    verdict = re.findall(r"(?m)^Pilot\.Status\.(equivalent|different|unknown)\s*$", output)
    if len(verdict) != 1:
        raise ValueError("ambiguous live theorem")
    return dict(
        route="fixed-transfer-" + kind,
        scope=scope,
        rule=rule,
        theorems=["r29checked", "r29LiveGraph"],
        graph_status=verdict[0],
        proof_sources=[
            r["round"] for r in routes()[pid] if kind != "direct" or "direct_sha256" in r
        ],
        source_sha256=_hash(src.encode()),
        compiled_submission_sha256=_hash((work / "Submission.lean").read_bytes()),
        audit_sha256=_hash(output.encode()),
    )


def check_ready(pid, work, compiler, *, rule="fixed", gold="WholeReference.model p"):
    if pid not in routes() or proof_limits.expired():
        return None
    try:
        _shape(pid, rule, gold)
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
    except (RuntimeError, ValueError, OSError):
        return None
    notes = []
    with proof_limits.attempt_window(235):
        for kind in (["direct", "strategy"] if pid in SCOPES else ["strategy"]):
            if proof_limits.expired():
                break
            try:
                if kind == "direct":
                    pin = next(r["direct_sha256"] for r in routes()[pid] if "direct_sha256" in r)
                    src = _read(ROOT / (pid + ".lean"), pin).decode("utf8")
                    scope = SCOPES[pid]
                else:
                    src = _search(pid, rule, gold)
                    scope = "current-reference-graph"
                proof = _certificate(pid, work, compiler, src, kind, scope, rule)
                if proof_limits.expired():
                    break
                if proof["graph_status"] == "unknown":
                    proof.update(
                        status="specialized-theorem-only",
                        whole_verdict=False,
                        statement=src.rsplit("theorem r29checked", 1)[1].split(":=")[0].strip(),
                    )
                    notes.append(proof)
                    continue
                yes = proof["graph_status"] == "equivalent"
                proof.update(status=proof["graph_status"])
                return dict(
                    problem=pid,
                    stage="lean",
                    whole=proof["status"],
                    criterion="lean-plan-1",
                    scope="reference-only",
                    certificate=(
                        "universal-whole-equivalence" if yes else "refutation-of-whole-equivalence"
                    ),
                    business_status="equivalent" if yes else "counterexample-needs-review",
                    effective_check={rule: proof},
                    specialized=notes,
                    proof_route="fixed-transfer-" + kind,
                )
            except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
                continue
    return {"specialized": notes} if notes else None
