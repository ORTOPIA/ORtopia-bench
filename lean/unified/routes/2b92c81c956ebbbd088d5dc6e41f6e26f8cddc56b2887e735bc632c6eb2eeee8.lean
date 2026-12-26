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
namespace Maintenance
variable {p : GParam}
/-- Positive discounted operators and splitting a constant annuity
into the part before the stopping time and its continuation. -/
structure Laws (d : GInput p) : Prop where
  zero : ∀ l, d.flow l d.discount (fun _ => 0) = 0
  flow : ∀ l f g, (∀ i, f i ≤ g i) → d.flow l d.discount f ≤ d.flow l d.discount g
  transfer : ∀ l f, (∀ i, 0 ≤ f i) → (∀ i j, d.precedes i j → f i ≤ f j) →
    0 ≤ d.transfer l d.discount f
  term : ∀ l a b c e, a ≤ c → b ≤ e →
    d.terminal l d.discount a b ≤ d.terminal l d.discount c e
  splitCost : ∀ l a, d.flow l d.discount (fun _ => a) +
    d.terminal l d.discount (a/d.discount) (a/d.discount) = a/d.discount

theorem bound (d : GInput p) (ha : (gold p).accepts d) (h : Laws d)
    (x : GPlan p) (hn : ∀ i, 0 ≤ x.payment i)
    (hm : ∀ i j, d.precedes i j → x.payment i ≤ x.payment j) (l : p.Law) :
    d.flow l d.discount (fun i => (if d.up i then d.revenue else 0) -
        (if d.up i then d.costUp else d.costDown)) -
      d.transfer l d.discount x.payment +
      d.terminal l d.discount
        (d.revenue / d.discount * (d.discount + d.repairSlow) /
          (d.discount + d.breakFast + d.repairSlow))
        (d.revenue / d.discount * d.repairSlow /
          (d.discount + d.breakFast + d.repairSlow)) ≤ d.revenue / d.discount := by
  obtain ⟨⟨hr,hv,hu,hd⟩,hb,hf,hs,_⟩ := ha
  have den := add_pos (add_pos hr (hb.trans hf)) hs
  have pos := (div_pos hv hr).le
  apply le_trans _ (h.splitCost l d.revenue).le
  apply add_le_add
  · apply le_trans (sub_le_self _ (h.transfer _ _ hn hm))
    apply h.flow
    intro i
    split <;> linarith
  · apply h.term
    · exact (div_le_iff den).mpr (mul_le_mul_of_nonneg_left (by linarith) pos)
    · exact (div_le_iff den).mpr (mul_le_mul_of_nonneg_left (by linarith) pos)

theorem value (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,submitted,WholeReference.model,if_true,if_false,zero_add]

theorem feas (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,submitted,WholeReference.model,ite_not,if_true,if_false,zero_add,h.zero,add_zero,and_assoc]
  constructor
  · rintro ⟨a,b,c,s,t,u,q,ic,ir⟩
    have hn := fun i => (q i).1
    have hm := fun i j => (q j).2.2.2 i
    exact ⟨s,a,b,c,t,u,fun i => ⟨(q i).2.1,(q i).2.2.1,hn i⟩,
      hm,ic,ir,fun _ _ _ => bound d ha h x hn hm _⟩
  · rintro ⟨s,a,b,c,t,u,q,hm,ic,ir,_⟩
    exact ⟨a,b,c,s,t,u,fun i => ⟨(q i).2.2,(q i).1,(q i).2.1,fun j => hm j i⟩,ic,ir⟩
end Maintenance
theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Maintenance.Laws d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Maintenance.feas d h.1 h.2 x).mp hx,rfl,(Maintenance.value d x).symm⟩
  · exact fun d h x hx => ⟨x,(Maintenance.feas d h.1 h.2 x).mpr hx,rfl,Maintenance.value d x⟩
end
#print axioms effective


#check effective

#check effective
