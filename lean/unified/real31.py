"""Kernel probes for the scalar dictionaries, independent of real-number scores.

Each probe constructs a public input and proves non-attainment of the same
plan/value on the opposite side.  Its nonstandard operators deliberately
violate ordinary arithmetic and cannot refute a numeric optimization model.
"""

from .r10lib import arithmetic
from whole import formula19


def collapse(unfold):
    # Every scenario has a demanded component on the reference domain. If
    # the two bit values coincide, that one edge implies every edge by
    # equality substitution, even when the order is not reflexive.
    return r"""
  | ortopia_try 2000000 =>
    apply Finding.equivalent
    intro p
    apply samePlan
    · rfl
    · intro d x hd
      by_cases bit : (0 : p.num.R) = 1
      · have zeros (a : p.num.R) (ha : binary a) : a = 0 :=
          ha.elim id (fun e => e.trans bit.symm)
        have active : ∀ s, ∃ j, d.demand j s = true := hd.2.2.2.2
        simp only [DEFS]
        constructor
        · rintro ⟨cov,recog,prob,⟨sel,covered,met⟩⟩
          refine ⟨sel,covered,met,cov,?_,prob⟩
          intro j s _
          obtain ⟨k,hk⟩ := active s
          rw [zeros _ (covered j), ← zeros _ (covered k)]
          exact recog k s hk
        · rintro ⟨sel,covered,met,cov,recog,prob⟩
          refine ⟨cov,?_,prob,sel,covered,met⟩
          intro j s h
          exact recog j s (if_pos h)
      · have flag (b : Bool) : ((if b then (1:p.num.R) else 0) = 1) ↔ b = true := by
          cases b <;> simp [bit]
        simp only [DEFS, flag]
        constructor <;> intro h <;> ortopia_from h
    · intros; rfl
""".replace("DEFS", unfold + ", and_true, true_and, and_self")


_PARAMS = {
    "P0007": ("1,1,1", "2", """
def d : Data p := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
  fun _ _ => true, fun _ _ => true⟩
def x : Decision p := ⟨fun _ _ => 1, fun _ => 1⟩
"""),
    "P0046": ("0,1,1,0,1,0", "1", """
def d : Data p := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0,
  fun _ _ => 0, fun _ _ => 0, fun _ _ => false, fun _ _ => 0, fun _ => 0⟩
def x : Decision p := ⟨fun _ _ => 0, fun _ => 0⟩
"""),
    "P0060": ("1,1,1", "0", """
def d : Data p := ⟨fun _ => 1, fun _ => 1, fun _ _ => 0, 0, 1, fun _ _ => true,
  fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
def x : Decision p := ⟨fun _ => 0, 0, fun _ => (-1:Int)⟩
"""),
    "P0099": ("1,1,1", "a + b", """
def d : Data p := ⟨fun _ => 1, fun _ => true, fun _ _ => 1, 1⟩
def x : Decision p := ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩
"""),
    "P0198": ("1,1", "0", """
def d : Data p := ⟨fun _ _ => true⟩
def x : Decision p := ⟨fun _ => 1⟩
"""),
    "P0411": ("1,1,1", "2", """
def d : Data p := ⟨fun _ => 1, fun _ => 1, fun _ _ => 1,
  fun _ => 1, fun _ => 1, fun _ _ => true⟩
def x : Decision p := ⟨fun _ _ => 1, fun _ => 0⟩
"""),
    "P0427": ("1,2,1,1", "1", """
def d : Data p := ⟨fun _ i => decide (i.val = 0), fun _ _ => 1⟩
def x : Decision p := ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ _ => 1, 1⟩
"""),
}


def dictionary(pid, aligned):
    if pid not in _PARAMS:
        return None
    dims, op, data = _PARAMS[pid]
    un = "asModel, Reference.model, Candidate.model, ModelAST.eval"
    if aligned:
        un += ", Submission.model, Align.toSubmittedData, Align.toSubmittedDecision"
    mul = f"⟨fun (a b : Int) => ({op} : Int)⟩"
    nums = "{integers with mul := " + mul + "}"
    if pid == "P0046":
        nums = "{integers with one := ⟨(0:Int)⟩, mul := " + mul + "}"
    if pid == "P0411":
        nums = "⟨Int, inferInstance, inferInstance, inferInstance, " + mul + ", inferInstance, inferInstance⟩"
    if pid == "P0099":
        dims += ", (show ∀ a b : Int, a-b ≤ 0 ↔ a ≤ b from by intros; constructor <;> intro <;> omega), (show ∀ a b : Int, 0 ≤ a-b ↔ b ≤ a from by intros; constructor <;> intro <;> omega)"
    way = "candOnly" if pid == "P0060" else "refOnly"
    accepted = {
        "P0411": "trivial",
        "P0060": "exact ⟨⟨0,trivial⟩,⟨0,trivial⟩,fun _ => ⟨0,rfl⟩⟩",
        "P0427": "exact ⟨⟨0,trivial⟩,fun _ => ⟨0,rfl⟩⟩",
    }.get(pid, "CLOSED")
    feasible = {
        "P0411": "exact ⟨fun _ => rfl, fun _ => (by decide : (1:Int) ≤ 1), fun _ _ => ⟨1,rfl⟩, fun _ => ⟨0,rfl⟩, trivial⟩",
    }.get(pid, "CLOSED")
    absent = {
        "P0046": "have e : y = x := congrArg (fun u : Plan p => Decision.mk (p:=p) u.1 u.2) hp\n    subst y\n    revert hy; CLOSED",
        "P0198": "have e : y = x := congrArg Decision.mk hp\n    subst y\n    revert hy; CLOSED",
        "P0411": """have e : y = x := congrArg (fun u : Plan p => Decision.mk (p:=p) u.1 u.2) hp
    subst y
    simp only [DEFS, and_true, true_and, and_self] at hy
    have h : (2:Int) ≤ 1 := hy.2.2.2 0
    exact (by decide : ¬(2:Int) ≤ 1) h""",
        "P0007": """have e : y.opened = x.opened := congrArg Prod.snd hp
    simp only [DEFS, and_true, true_and, and_self] at hy
    have h := hy.2.2.2.2.1 0 0
    rw [e] at h
    exact (by decide : ¬(2:Int) ≤ 1) h""",
        "P0099": """have e : y.label = x.label := congrArg Prod.snd hp
    simp only [DEFS, e] at hv
    exact (by decide : (3:Int) ≠ 1) hv""",
        "P0427": """have cost : y.loss = (1:Int) := hv
    simp only [DEFS, and_true, true_and, and_self] at hy
    have other : y.loss = (2:Int) := hy.2.2.2.2.2
    exact (by decide : (1:Int) ≠ 2) (cost.symm.trans other)""",
        "P0060": """have h : (0:Int) ≤ y.rho 0 := hy.2.1 0 0 rfl
    change (0:Int) + (0 + y.rho 0) = -1 at hv
    rw [Int.zero_add, Int.zero_add] at hv
    have e : y.rho 0 = (-1:Int) := hv
    rw [e] at h
    exact (by decide : ¬ (0:Int) ≤ -1) h""",
    }[pid]
    return f"""import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨{nums}, {dims}⟩
{data}
theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.{way} d x ?_ ?_ ?_
  · {accepted}
  · {feasible}
  · rintro ⟨y,hy,hp,hv⟩
    {absent}
end NonArithmetic31
#print axioms NonArithmetic31.operatorGap
""".replace("CLOSED", "simp only [DEFS, d, x, p, Pilot.binary] <;> decide").replace("DEFS",un)



def numeric(pid, aligned):
    """Produce a direct graph proof for public inputs over actual ℝ.

    The candidate is checked afresh. No assumption on its input predicate or
    on its outputs is used. In particular this module does not import the
    proof for the dictionary interface or deduce a verdict from its status.
    """
    from whole.graph_formula import _SAME
    args = arithmetic.dims[pid]
    un = "goldModel, userModel, asModel, Reference.model, Candidate.model, ModelAST.eval"
    if aligned:
        un += ", Submission.model, Align.toSubmittedData, Align.toSubmittedDecision"
    un += ", and_true, true_and, and_self"
    # Reuse the signature of the scalar constructor, but do not import R8 or
    # its certificate. Every arithmetic fact below is instantiated on ℝ.
    head = arithmetic.proof(pid).split("theorem ordered (R", 1)[0].replace(
        "import R8", "import PlanGraph\nimport GraphTransfer\nimport Candidate\nimport Reference"
    )
    terms = []
    for name in formula19.law_names(pid):
        terms.append(f"  have {name} : {formula19._LAWS[name]} := law_{name} ℝ")
    body = formula19._PILOTS[pid][1].replace("DEFS", un).strip()
    # On an unaligned form the normalized conjunction may itself be
    # definitionally equal. Only transfer any goals left after simp.
    if not aligned:
        body = body.replace("  constructor <;> intro h <;> ortopia_from h",
                            "  all_goals (constructor <;> intro h <;> ortopia_from h)")
    # An inequality on concrete real zero is already closed by rw.
    body = body.replace("rw [off g i h]; exact refl _", "rw [off g i h]")
    return head + """
open Pilot ModelJudge
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
namespace RealGraph31
private abbrev goldModel (p : Parameter) := asModel p (Reference.model p)
private abbrev userModel (p : Parameter) := asModel p (Candidate.model p)
""" + _SAME + f"""
abbrev reference ({args} : Nat) := goldModel (parameter ℝ {args})
abbrev candidate ({args} : Nat) := userModel (parameter ℝ {args})

theorem allInputs ({args} : Nat) :
    PlanGraph.Equivalent (reference {args}) (candidate {args}) := by
  let p := parameter ℝ {args}
  change PlanGraph.Equivalent (goldModel p) (userModel p)
""" + "\n".join(terms) + "\n" + "\n".join("  " + line for line in body.splitlines()) + """
end RealGraph31
#print axioms RealGraph31.allInputs
"""



def inspect_domains(pid, compiler, work, aligned, verdict, base):
    """Keep the all-dictionary graph and the real-number graph disjoint."""
    from hashlib import sha256
    from subprocess import TimeoutExpired

    import proof_limits
    from whole import basis

    if pid not in arithmetic.dims or proof_limits.expired():
        return
    phase = proof_limits.current_phase()

    def verify(lean, src, theorem):
        log = basis.rows.run_lean(lean, work, ["--stdin"], src)
        basis.rows.audit(log, [theorem])
        return dict(
            theorems=[theorem],
            source_sha256=sha256(src.encode()).hexdigest(),
            log_sha256=sha256(log.encode()).hexdigest(),
        )

    try:
        if verdict != "equivalent" and pid in _PARAMS:
            proof_limits.mark_phase("nonarithmetic-operator-probe")
            with proof_limits.attempt_window(48):
                evidence = verify(compiler, dictionary(pid, aligned), "NonArithmetic31.operatorGap")
            dims, mul, _ = _PARAMS[pid]
            base["nonarithmetic_counterexample"] = dict(
                status="different",
                criterion="PlanGraph.Equivalent",
                scope="unrestricted operator dictionaries only",
                dimensions=[int(d) for d in dims.split(",")],
                multiply=mul,
                one=0 if pid == "P0046" else 1,
                detail="乘法或常量解释违反普通算术。该反例仅适用于未施加代数公理的抽象接口，不能反驳真实数值模型。",
                **evidence,
            )
    except (ValueError, OSError, RuntimeError, TimeoutExpired) as exc:
        # A failed tactic cannot show this or any other dictionary differs.
        base["nonarithmetic_probe"] = dict(status="unknown", issue=str(exc)[:240])
    finally:
        proof_limits.mark_phase(phase)
    if proof_limits.expired():
        return
    try:
        proof_limits.mark_phase("real-graph-direct")
        with proof_limits.attempt_window(125):
            ml = (compiler if isinstance(compiler, basis.rows.LeanWithImports)
                  else basis.with_mathlib(compiler))
            evidence = verify(ml, numeric(pid, aligned), "RealGraph31.allInputs")
        base["real_graph"] = dict(
            status="equivalent", criterion="PlanGraph.Equivalent",
            scope="real scalars, all dimensions, all reference-admissible inputs",
            reference="RealGraph31.reference",
            submitted="RealGraph31.candidate",
            **evidence,
        )
    except (ValueError, OSError, RuntimeError, TimeoutExpired) as exc:
        base["real_graph"] = dict(status="unknown", issue=str(exc)[:240])
    finally:
        proof_limits.mark_phase(phase)

