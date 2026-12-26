import PlanGraph
import GraphTransfer
import Candidate
import Probe

set_option autoImplicit false
set_option linter.unusedVariables false
open Pilot ModelJudge
namespace GraphFormula
variable {I B V : Type}
-- This lemma changes only the coordinates of the pinned reference. It
-- transports both polarities without assuming any submitted input predicate.
theorem coordinates {r s t : Model I B V} (h : ModelJudge.Equivalent r s) :
    PlanGraph.Equivalent r t ↔ PlanGraph.Equivalent s t := by
  constructor
  · rintro ⟨hs,hg⟩
    refine ⟨h.1.symm.trans hs, ?_⟩
    intro d hd plan value
    have hr := (h.2.1 d).mpr hd
    have hq : PlanGraph.Reachable r d plan value ↔ PlanGraph.Reachable s d plan value :=
      ⟨fun z => ((h.2.2 d plan value).mp ⟨hr,z⟩).2,
       fun z => ((h.2.2 d plan value).mpr ⟨hd,z⟩).2⟩
    exact hq.symm.trans (hg d hr plan value)
  · rintro ⟨hs,hg⟩
    refine ⟨h.1.trans hs, ?_⟩
    intro d hd plan value
    have hs' := (h.2.1 d).mp hd
    have hq : PlanGraph.Reachable r d plan value ↔ PlanGraph.Reachable s d plan value :=
      ⟨fun z => ((h.2.2 d plan value).mp ⟨hd,z⟩).2,
       fun z => ((h.2.2 d plan value).mpr ⟨hs',z⟩).2⟩
    exact hq.trans (hg d hs' plan value)
end GraphFormula
open GraphFormula

open Contract
private abbrev goldModel (p : Parameter) := asModel p (Reference.model p)
private abbrev userModel (p : Parameter) := asModel p (Candidate.model p)

private theorem samePlan (p : Parameter)
    (hs : (goldModel p).sense = (userModel p).sense)
    (hf : ∀ d x, (goldModel p).accepts d →
      ((goldModel p).feasible d x ↔ (userModel p).feasible d x))
    (hv : ∀ d x, (goldModel p).accepts d → (goldModel p).feasible d x →
      (goldModel p).value d x = (userModel p).value d x) :
    PlanGraph.Equivalent (goldModel p) (userModel p) := by
  refine ⟨hs, ?_⟩
  intro d hd plan value
  constructor
  · rintro ⟨x,hx,hp,hv'⟩
    exact ⟨x,(hf d x hd).mp hx,hp,(hv d x hd hx).symm.trans hv'⟩
  · rintro ⟨x,hx,hp,hv'⟩
    have hx' := (hf d x hd).mpr hx
    exact ⟨x,hx',hp,(hv d x hd hx').trans hv'⟩

def graphData2 : Data Probe.p := Probe.d
def graphPlan2 : Decision Probe.p := { Probe.x with opened := fun _ => (1 : Int), assigned := fun _ _ => (1 : Int), marked := fun _ _ => (1 : Int) }
def graphData3 : Data Probe.p := { Probe.d with size := fun _ _ => (1 : Int), capacity := fun _ => (2 : Int), opening := fun _ => (1 : Int), assignmentFee := fun _ _ => (2 : Int), prob := fun _ => (1 : Int), bigM := fun _ _ => (2 : Int), epsilon := (1 : Int), validM := True }
def graphPlan3 : Decision Probe.p := { Probe.x with opened := fun _ => (1 : Int), assigned := fun _ _ => (1 : Int), marked := fun _ _ => (1 : Int) }
def whole : Finding (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  first
  | ortopia_try 50000 =>
    apply Finding.different
    intro h
    have bad := (h Probe.p).1
    contradiction
  | ortopia_try 1000000 =>
    apply Finding.equivalent
    intro p
    apply samePlan
    · rfl
    · intro d x hd
      first
      | rfl
      | ortopia_try 150000 => (constructor <;> intro h <;> ortopia_from h)
      | solve
        | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, and_true, true_and, and_self] at hd ⊢
          constructor <;> revert hd <;> simp only [and_imp] <;> intros
          all_goals repeat' (first | assumption | apply And.intro)
      | ortopia_try 150000 =>
        simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, and_true, true_and, and_self]
        constructor <;> intro h <;> ortopia_from h
      | ortopia_try 12000 => (simp [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, and_true, true_and, and_self, and_assoc, and_comm, and_left_comm])
    · intro d x hd hx
      first
      | rfl
      | solve | simp [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, and_true, true_and, and_self]
      | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, and_true, true_and, and_self] at hd hx ⊢
        revert hd hx
        simp only [and_imp]
        intros
        simp_all
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.x ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · intro z
      exact Probe.absent _ ⟨by simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide, z⟩
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.x ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.x ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.x, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.assignedClosed ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel Probe.p) (b := userModel Probe.p) Probe.d Probe.assignedClosed ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, Probe.d, Probe.assignedClosed, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel Probe.p) (b := userModel Probe.p) graphData2 graphPlan2 ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel Probe.p) (b := userModel Probe.p) graphData2 graphPlan2 ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData2, graphPlan2, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.refOnly (a := goldModel Probe.p) (b := userModel Probe.p) graphData3 graphPlan3 ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | ortopia_try 450000 =>
    apply Finding.different
    intro h
    refine PlanGraph.candOnly (a := goldModel Probe.p) (b := userModel Probe.p) graphData3 graphPlan3 ?_ ?_ ?_ (h Probe.p)
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · solve | simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary] <;> decide
    · rintro ⟨y, hy, hp, hv⟩
      simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary] at hp
      obtain ⟨h1,h2⟩ := Prod.mk.inj hp
      first
      | solve | revert hv; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2] <;> decide
      | solve | revert hy; simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, ModelAST.eval, graphData3, graphPlan3, Probe.d, Probe.x, Probe.p, Pilot.binary, h1,h2,and_imp]; intros; contradiction
  | exact .unknown





-- A kernel term, independent of any printed verdict.
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem effective : ∀ p, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p)) :=
  Pilot.Finding.proved whole rfl
#print axioms effective

example : ∀ p, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p)) := effective
