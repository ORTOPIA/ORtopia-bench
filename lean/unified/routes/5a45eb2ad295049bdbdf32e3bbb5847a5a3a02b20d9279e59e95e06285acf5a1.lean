import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

open WholeReference
open scoped BigOperators


theorem fullClaim : (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  intro p
  have ok : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d →
      ((gold p).feasible d x ↔ (submitted p).feasible d x) := by
    intro d x hd
    constructor
    · rintro ⟨terminal,step⟩
      have late : ∀ k, k ≤ d.layers → ∀ i t, t > d.deadline → x.table k i t = 0 := by
        intro k hk
        suffices ∀ n, ∀ j, j+n = d.layers → ∀ i t, t > d.deadline → x.table j i t = 0 by
          exact this (d.layers-k) k (by omega)
        intro n
        induction n with
        | zero =>
          intro j hj i t ht
          simp only [add_zero] at hj
          subst j
          rw [terminal,if_neg (not_le_of_gt ht)]
        | succ n recStep =>
          intro j hj i t ht
          have ih := recStep (j+1) (by omega)
          rw [(step j (by omega) i t).1]
          simp [ih _ _ (show t+2 > d.deadline by omega),ih _ _ (show t+3 > d.deadline by omega),
            ih _ _ (show t+4 > d.deadline by omega),ih _ _ (show t+5 > d.deadline by omega),
            ih _ _ (show t+6 > d.deadline by omega),ih _ _ (show t+7 > d.deadline by omega),
            ih _ _ (show t+9 > d.deadline by omega),ih _ _ (show t+10 > d.deadline by omega)]
      refine ⟨⟨fun _ _ _ => True,trivial,fun _ _ _ _ _ _ => trivial⟩,?_,?_⟩
      · intro k i t hk
        exact ⟨fun h => h.symm ▸ terminal i t, late k hk i t⟩
      · rintro k i t ⟨hk,_⟩
        simpa [Fin.sum_univ_succ,add_assoc] using step k hk i t
    · rintro ⟨_,terminal,step⟩
      refine ⟨fun i t => (terminal _ i t le_rfl).1 rfl,?_⟩
      intro k hk i t
      by_cases h : t ≤ d.deadline
      · simpa [Fin.sum_univ_succ,add_assoc] using step k i t ⟨hk,h⟩
      · have z := fun i t h => (terminal (k+1) i t hk).2 h
        rw [(terminal k i t hk.le).2 (lt_of_not_ge h)]
        simp [z _ _ (show t+2 > d.deadline by omega),z _ _ (show t+3 > d.deadline by omega),
          z _ _ (show t+4 > d.deadline by omega),z _ _ (show t+5 > d.deadline by omega),
          z _ _ (show t+6 > d.deadline by omega),z _ _ (show t+7 > d.deadline by omega),
          z _ _ (show t+9 > d.deadline by omega),z _ _ (show t+10 > d.deadline by omega)]
  have price : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d → (gold p).feasible d x →
      (gold p).value d x = (submitted p).value d x := by
    intro d x hd hx
    rfl
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(ok d x hd).mp hx,rfl,(price d x hd hx).symm⟩
  · intro d hd x hx
    have h := (ok d x hd).mpr hx
    exact ⟨x,h,rfl,price d x hd h⟩

end
#print axioms fullClaim
#check fullClaim

#check fullClaim

#check fullClaim
