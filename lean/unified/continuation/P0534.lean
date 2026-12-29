import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Ring

open WholeReference
set_option maxHeartbeats 1300000
-- Uniqueness is the absence of a strictly later exercise after any exercise.
-- First compare the full path payments, then apply the same expectation.
theorem matchFeas (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨u,m,a⟩
    refine ⟨?_,m,fun w z t => a t w z⟩
    intro w i j h g
    have he := u w i j ⟨h.1,g⟩
    exact (ne_of_lt (show i < j from h.2)) he
  · rintro ⟨u,m,a⟩
    refine ⟨?_,m,fun t w z => a w z t⟩
    intro w i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (u w i j ⟨h.1,lt⟩ h.2)
    · exact eq
    · exact False.elim (u w j i ⟨h.2,gt⟩ h.1)

theorem matchValue (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  apply congrArg d.expectation
  funext w
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun j : Fin p.nDate => if j.val < i.val then d.shortRate w j else 0) =
      (fun j : Fin p.nDate => if j < i then d.shortRate w j else 0) from rfl]
  split <;> ring

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨x, (matchFeas p d x).mp h, rfl, (matchValue p d x).symm⟩
  · intro d _ x h
    exact ⟨x, (matchFeas p d x).mpr h, rfl, matchValue p d x⟩
#print axioms verified
