import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
namespace Rail
set_option maxHeartbeats 3500000
variable {p : GParam} (d : GInput p)
def goes (u v : Passage p) (s e t f : ℝ) : Prop :=
  if u.direction=v.direction then t ≥ s+d.departureGap ∧ f ≥ e+d.arrivalGap
  else t ≥ e+d.opposingGap
theorem safe (u v : Passage p) (s e t f : ℝ) (h : u.track=v.track) :
    orderSafe d u v s e t f ↔ goes d u v s e t f ∨ goes d v u t f s e := by
  by_cases a : u.direction=v.direction
  · simp only [orderSafe,goes,h,a,ite_true,true_implies,ge_iff_le]
  · simp [orderSafe,goes,h,a,Ne.symm a,ge_iff_le]
theorem makeOrder {u v : Passage p} {s e t f : ℝ} {P : Prop}
    (h : u.track=v.track) (ok : P → orderSafe d u v s e t f) :
    ∃ b : Bool, P → (b=true ∧ goes d u v s e t f) ∨ (b=false ∧ goes d v u t f s e) := by
  by_cases w : P
  · obtain a|b := (safe d _ _ _ _ _ _ h).mp (ok w)
    · exact ⟨true,fun _ => .inl ⟨rfl,a⟩⟩
    · exact ⟨false,fun _ => .inr ⟨rfl,b⟩⟩
  · exact ⟨false,fun q => (w q).elim⟩
theorem readOrder {u v : Passage p} {s e t f : ℝ} {P : Prop}
    (h : u.track=v.track) (w : P)
    (record : ∃ b : Bool, P → (b=true ∧ goes d u v s e t f) ∨ (b=false ∧ goes d v u t f s e)) :
    orderSafe d u v s e t f := by
  obtain ⟨b,r⟩ := record
  apply (safe d _ _ _ _ _ _ h).mpr
  exact (r w).imp And.right And.right
theorem reverse {u v : Passage p} {s e t f : ℝ} (h : u.track=v.track)
    (ok : orderSafe d v u t f s e) : orderSafe d u v s e t f :=
  (safe d _ _ _ _ _ _ h).mpr ((safe d _ _ _ _ _ _ h.symm).mp ok).symm
theorem both (hd : accepts d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold, WholeReference.model,feasible,routeRules,submitted]
  constructor
  · rintro ⟨pp,ch,rules,ff,fp⟩
    refine ⟨ch,?_,?_,?_,?_⟩
    · intro j r
      obtain ⟨run,lo,hi,a,b,c,f,w⟩ := rules j r
      exact ⟨run,lo,hi,a,f,neg_le.mp c,b,w⟩
    · rintro j r e l u t ⟨lt,eq⟩
      exact makeOrder d eq (fun w => ff j l (ne_of_lt lt) r u w.1 w.2 e t)
    · rintro j r e l t ⟨_,eq⟩
      exact makeOrder d eq (fun w => fp j r w.1 e l t)
    · rintro j e l t ⟨lt,eq⟩
      exact makeOrder d eq (fun _ => pp j l (ne_of_lt lt) e t)
  · rintro ⟨ch,rules,ff,fp,pp⟩
    refine ⟨?_,ch,?_,?_,?_⟩
    · intro j l ne e t eq
      obtain lt|lt := lt_or_gt_of_ne ne
      · exact readOrder d eq ⟨trivial,trivial⟩ (pp j e l t ⟨lt,eq⟩) eq
      · exact reverse d eq (readOrder d eq.symm ⟨trivial,trivial⟩ (pp l t j e ⟨lt,eq.symm⟩)) eq
    · intro j r
      obtain ⟨run,lo,hi,a,f,c,b,w⟩ := rules j r
      exact ⟨run,lo,hi,a,b,neg_le.mpr c,f,w⟩
    · intro j l ne r u a b e t eq
      obtain lt|lt := lt_or_gt_of_ne ne
      · exact readOrder d eq ⟨a,b⟩ (ff j r e l u t ⟨lt,eq⟩) eq
      · exact reverse d eq (readOrder d eq.symm ⟨b,a⟩ (ff l u t j r e ⟨lt,eq.symm⟩)) eq
    · intro j r a e l t eq
      exact readOrder d eq ⟨a,trivial⟩ (fp j r e l t ⟨trivial,eq⟩) eq
end Rail
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have val (d : GInput p) (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
    have cast (b : Bool) : ((if b then 1 else 0 : ℕ) : ℝ) = if b then 1 else 0 := by cases b <;> simp
    simp only [gold, WholeReference.model,revenue,submitted,cast]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨x,(Rail.both d hd x).mp h,rfl,(val d x).symm⟩
  · exact fun d hd x h => ⟨x,(Rail.both d hd x).mpr h,rfl,val d x⟩
end
#print axioms Rail.safe
#print axioms Rail.both
#print axioms fullClaim

theorem R20Graph : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R20Graph
#check R20Graph
#check Rail.safe
#check Rail.both
#check fullClaim
