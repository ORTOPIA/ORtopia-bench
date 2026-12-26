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
namespace Offer
open PrivateScalarPricing MeasureTheory
open scoped BigOperators
variable {p : GParam}
abbrev Tape (p : GParam) := (T p → ℝ) × (T p → ℝ)
abbrev Record (p : GParam) := (T p → Fin 9) × (T p → Bool) × Tape p
def published (u : Record p) (t : T p) := if t.val < p.explore then u.2.2.1 t else 0
def output (d : GInput p) (k : Fin 128) : Trace p where
  price := fun t => if t.val < p.explore then (d.marks k).explore t else 0
  sale := fun t => decide ((d.marks k).buy t < logistic (feature d t*d.theta))
  cache := fun _ => d.rho
  calls := fun _ => 0
  estimate := fun _ => 0
def witness (d : GInput p) : (submitted p).Raw d := (output d,published,fun _ _ => 0)

theorem privateInequality (d : GInput p) (f : Tape p → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∫ u, f u) ≤ Real.exp (d.eps1+d.eps2)*(∫ u, f u)+d.delta1+d.delta2 := by
  have e := d.valid.2.2.2.2
  have bound := Real.one_le_exp_iff.mpr (add_pos e.1 e.2.1).le
  have v : 0 ≤ ∫ u, f u := integral_nonneg hf
  exact (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_mul_of_one_le_left v bound) e.2.2.1.le) e.2.2.2.2.1.le)
set_option maxHeartbeats 1000000 in
theorem allowed (d : GInput p) : (submitted p).feasible d (witness d) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · apply measurable_pi_lambda
    intro t
    by_cases h : t.val < p.explore
    · simp only [witness,published,if_pos h]
      exact (measurable_pi_apply t).comp measurable_snd.snd.fst
    · simp only [witness,published,if_neg h]
      exact measurable_const
  · intro t a y u hu
    constructor
    · by_cases h : t.val < p.explore
      · simpa only [witness,published,if_pos h] using (hu t).1
      · simp [witness,published,h]
    · intro b z v hv
      simp only [witness,published,(hv.2.1 t).2 le_rfl]
  · intro t a y u h
    exact if_pos h.2
  · intro t a b y z g h
    apply privateInequality d
    intro u
    split
    · split <;> norm_num
    · exact le_rfl
  · intro k
    refine ⟨?_,rfl,?_⟩
    · exact fun t => ⟨⟨((d.marks k).uniforms t).1,((d.marks k).uniforms t).2.1⟩,le_rfl,zero_le_one⟩
    · intro t
      simp only [witness,output,logistic,feature,decide_eq_true_eq,neg_mul]
theorem noReplay (d : GInput p) (h : p.explore < p.periods) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (gold p).observe d x ≠ (submitted p).observe d (witness d) := by
  intro e
  change x = output d at e
  let t : T p := ⟨p.explore,h⟩
  have rate := (hx 0 t).2.1
  rw [e] at rate
  simp [output,t] at rate
theorem separates (d : GInput p) (h : p.explore < p.periods) :
    ¬ PlanGraph.Equivalent (gold p) (submitted p) := by
  refine PlanGraph.candOnly d (witness d) trivial (allowed d) ?_
  rintro ⟨x,hx,e,_⟩
  exact noReplay d h x hx e

abbrev par : GParam := ⟨3,2,1,by decide⟩
def exampleInput : GInput par where
  context := fun t => if t.val=0 then 0 else 8
  endpoints := ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  theta := 1
  rho := 1
  gamma := 1
  eps1 := 1
  eps2 := 1
  delta1 := 1/4
  delta2 := 1/4
  valid := by norm_num
  marks := fun _ => ⟨fun _ => 1/2,fun _ => 1/2,fun _ => 0,fun _ => 0,fun _ => by norm_num⟩
end Offer
open Offer
theorem effective : ¬ PlanGraph.Equivalent (gold par) (submitted par) :=
  separates exampleInput (by decide)
end
#print axioms Offer.privateInequality
#print axioms Offer.allowed
#print axioms Offer.noReplay
#print axioms Offer.separates
#print axioms effective

theorem checkedDifference : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => effective (h Offer.par)
#print axioms checkedDifference
