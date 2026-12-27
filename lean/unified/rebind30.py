"""Transport through independently proved paper formulations.

The three intermediate models only implement mathematical decisions. Every
successful call constructs both transfers using the *current* Submission.olean
and checks a closed theorem against the exported reference. Failed attempts
supply no verdict, including when the paper theorem alone succeeds.
"""

from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import re

import proof_limits
from whole import basis
from . import live
from .late_adapter import _read

ROOT = Path(__file__).resolve().with_name("rebind30")
PIN = "0603849caaa381c3a72e0d5445c1d2834524669a62b8269fe7092e70912a6790"


@lru_cache(maxsize=1)
def routes():
    return json.loads(_read(ROOT / "manifest.json", PIN))


def paper(pid):
    spec = routes()[pid]
    return _read(ROOT / (pid + ".lean"), spec["sha256"]).decode("utf8")


# Flatten private records to products. Each inverse is an attempted lift,
# not a new definition of the public observation, feasibility or value.
def products(pid):
    if pid == "P0019":
        return [
            (
                "(x.policy, x.pool, x.matched, x.poolBefore, x.matchedBefore)",
                "⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩",
            ),
            (
                "(x.policy, x.pool, x.poolBefore, x.matched, x.matchedBefore)",
                "⟨x.1,x.2.1,x.2.2.2.1,x.2.2.1,x.2.2.2.2⟩",
            ),
        ]
    if pid == "P0059":
        return [("(x.policy, x.law)", "⟨x.1,x.2⟩"), ("(x.law, x.policy)", "⟨x.2,x.1⟩")]
    return [
        ("(x.build,x.stages,x.cycles,x.ends)", "⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩"),
        ("(x.build,x.cycles,x.ends,x.stages)", "⟨x.1,x.2.2.2,x.2.1,x.2.2.1⟩"),
    ]


def live_goal(pid):
    ns = namespace = "Via" + pid
    f, b = zip(*products(pid))
    val = "(raw p).value d x"
    fw = (*f, "x", f"(x, {val})", f"({val}, x)", "(x, ())", "((), x)")
    bw = (*b, "x", "x.1", "x.2")

    def transfer(maps):
        return "".join(line[2:] for line in live._transfer(maps).splitlines(keepends=True))

    return f"""
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace {namespace}
theorem currentGraph : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  apply throughPaper p (_root_.submitted p)
  · rfl
  · intro d hd x hx
{transfer(fw)}  · intro d hd x hx
{transfer(bw)}
end {namespace}
#print axioms {ns}.currentGraph
"""


# A slice theorem carries its own proposition and proof. Its proposition is
# never the public graph. An inapplicable encoding yields no local evidence.
SLICES = {
    "P0019": (
        "policy-and-terminal-revenue-on-matching-counts",
        """
∀ (p : GParam) (d : GInput p) (x : (_root_.submitted p).Raw d),
  (_root_.submitted p).sense = (gold p).sense ∧
  (_root_.submitted p).observe d x = x.1 ∧
  (_root_.submitted p).value d x = (fun ω => ∑ i, ∑ j, d.weight i j *
      (x.2.2.2 i j ω d.horizon : ℝ)) ∧
  ∀ y : Run p, (gold p).accepts d → (gold p).feasible d y →
    y.policy = x.1 → y.matched = x.2.2.2 →
    (raw p).feasible d y ∧ (raw p).observe d y = (_root_.submitted p).observe d x ∧
    (raw p).value d y = (_root_.submitted p).value d x
""",
        """
intro p d x
refine ⟨rfl,rfl,rfl,?_⟩
intro y hd hy hp hm
have h := (sameRules d hd y).mp hy
refine ⟨h,hp,?_⟩
rw [← reward d y hd.1.le h]
change (fun ω => ∑ i, ∑ j, d.weight i j * (y.matched i j ω d.horizon : ℝ)) = _
rw [hm]
rfl
""",
    ),
    "P0059": (
        "first-event-probability-on-empty-history",
        """
∀ (p : GParam) (d : GInput p) (x : (_root_.submitted p).Raw d),
  (_root_.submitted p).sense = (gold p).sense ∧
  ∀ (h : Fin 0 → Step p) (e : Event p) (a : Action p),
    ((_root_.submitted p).observe d x).probability 0 h e a =
      x 0 ((fun i : Fin 0 => Fin.elim0 i),e.1,e.2,Aliases.changed (fun _ => 0) e.2) a
""",
        """
intro p d x
refine ⟨rfl,?_⟩
intro h e a
simp only [_root_.submitted, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
apply congrArg (fun u => x 0 u a)
refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
· funext i; exact Fin.elim0 i
· funext i
  simp only [Aliases.changed]
  by_cases hi : e.2.1 = i <;> cases ht : e.2.2 <;> simp [hi,ht]
""",
    ),
    "P0165": (
        "exact-investment-cost-on-aligned-builds",
        """
∀ (p : GParam) (d : GInput p) (x : (_root_.submitted p).Raw d),
  (_root_.submitted p).sense = (gold p).sense ∧
  (_root_.submitted p).observe d x = x.1 ∧
  ∀ y : Decision p, y.investment = x.1 →
     (gold p).value d y = (_root_.submitted p).value d x ∧
     (project d y.investment → invoice d y.investment = (_root_.submitted p).value d x)
""",
        """
intro p d x
refine ⟨rfl,rfl,?_⟩
intro y h
have hv : (gold p).value d y = (_root_.submitted p).value d x := by
  simp only [gold,WholeReference.model,h]
  rfl
exact ⟨hv,fun hproj => (bill d y hproj).trans hv⟩
""",
    ),
}


def _indented(txt, n):
    return "\n".join(" " * n + line for line in txt.strip("\n").splitlines())


def trial(pid):
    ns = "Via" + pid
    _, statement, proof = SLICES[pid]
    script = live_goal(pid)
    pre, rest = script.split("theorem currentGraph : ", 1)
    claim, rest = rest.split(" := by", 1)
    body = rest.split("\nend " + ns, 1)[0]
    return (
        pre
        + f"""
def currentGraph : Pilot.Finding ({claim}) := by
  first
  | ortopia_try 900000 =>
    apply Pilot.Finding.equivalent
{_indented(body,2)}
  | exact .unknown
#print axioms {ns}.currentGraph
#reduce currentGraph.status
open WholeReference
open scoped BigOperators
inductive Fragment where
  | proved (claim : Prop) (h : claim)
  | inapplicable
def Fragment.present : Fragment → Bool
  | .proved _ _ => true
  | .inapplicable => false
def currentSlice : Fragment := by
  first
  | ortopia_try 550000 =>
    have proof :
{_indented(statement,6)} := by
{_indented(proof,6)}
    exact .proved _ proof
  | exact .inapplicable
#print axioms {ns}.currentSlice
#reduce currentSlice.present
end {ns}
"""
    )


def source(pid):
    return "import Submission\nimport GraphTransfer\nimport Pilot\n" + paper(pid) + trial(pid)


def _verify(pid, work, compiler):
    spec = routes()[pid]
    src = source(pid)
    names = [*spec["names"], "Via" + pid + ".currentGraph", "Via" + pid + ".currentSlice"]
    proof_limits.mark_phase("paper-transfer-" + pid)
    log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
    basis.rows.audit(log, names)
    if proof_limits.expired():
        return None
    result = dict(
        route="paper-transfer",
        scope="reference-only",
        criterion="PlanGraph.Equivalent",
        status="equivalent",
        theorems=names,
        proof_sources=spec["rounds"],
        source_sha256=sha256(src.encode()).hexdigest(),
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
        audit_sha256=sha256(log.encode()).hexdigest(),
    )
    states = live.read_states(log)
    local = re.findall(r"(?m)^(true|false)$", log)
    if len(states) != 1 or len(local) != 1:
        return None
    if states[0] != "equivalent":
        if local[0] != "true":
            return None
        scope, statement, _ = SLICES[pid]
        result.update(
            scope=scope,
            status="specialized-theorem-only",
            whole_verdict=False,
            statement=statement.strip(),
            criterion="partial-lemma",
        )
        return {"specialized": [result]}
    return dict(
        problem=pid,
        stage="lean",
        whole="equivalent",
        business_status="equivalent",
        criterion="lean-plan-1",
        scope="reference-only",
        proof_route=result["route"],
        certificate="universal-whole-equivalence",
        effective_check={"fixed": result},
    )


_CLOCK_NAMES = ("rows", "kernel", "longRun", "whole", "totalize", "restrict",
                "density", "lawGraph", "calendar")


def clock_source():
    # A trajectory measure and a policy are submitted together. Structural
    # folds in the closed AST require induction rather than reflexivity.
    module = Path(__file__).with_name("clock40.lean").read_text(encoding="utf8")
    if sha256(module.encode()).hexdigest() != "06b6e1854c40445a0977f1cf623a563c6a5fbffa17a37ebcf074e1f0e0eb59d9":
        raise ValueError("Changed trajectory law proof")
    return ("import Submission\nimport Mathlib.Analysis.SpecialFunctions.ImproperIntegrals\n"
            + paper("P0059") + "\n"
            + module)


def _clock_check(work, compiler):
    """Only an audited whole-graph theorem on the live policy, law and score counts."""
    if proof_limits.expired():
        return None
    try:
        model = (work / "Submission.lean").read_bytes()
        # An applicability hint only. No submission identity or archived answer
        # is consulted, and an unsuccessful proof falls through to other routes.
        if b"MeasureTheory.Measure " not in model or b"Nat.rec " not in model:
            return None
        with proof_limits.attempt_window(200):
            proof_limits.mark_phase("absolute-history-law")
            src = clock_source()
            names = [*routes()["P0059"]["names"], *("Clock40." + k for k in _CLOCK_NAMES)]
            log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
            basis.rows.audit(log, names)
            if proof_limits.expired():
                return None
            checked = dict(
                route="absolute-history-law", status="equivalent", scope="reference-only",
                criterion="PlanGraph.Equivalent", theorems=names,
                source_sha256=sha256(src.encode()).hexdigest(),
                compiled_submission_sha256=sha256(model).hexdigest(),
                reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
                audit_sha256=sha256(log.encode()).hexdigest())
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return None
    return dict(problem="P0059", stage="lean", whole="equivalent",
                business_status="equivalent", criterion="lean-plan-1", scope="reference-only",
                proof_route=checked["route"], certificate="universal-whole-equivalence",
                effective_check={"fixed": checked})


def check_ready(pid, work, compiler):
    if pid not in routes() or proof_limits.expired():
        return None
    try:
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
        if pid == "P0059":
            checked = _clock_check(work, compiler)
            if checked:
                return checked
        with proof_limits.attempt_window(200):
            return _verify(pid, work, compiler)
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return None
