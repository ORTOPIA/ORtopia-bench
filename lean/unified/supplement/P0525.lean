import Submission
import PlanGraph
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.NormNum
set_option linter.unusedVariables false
set_option maxRecDepth 3600

/- A deterministic, two-port instance with actual point evaluation for
   expectations, the exact fuel recurrence and Borel purchase policies.
   The departure from port 0 needs one unit of fuel. The final port has
   no outgoing leg. This tests the submitted coordinates as published. -/
namespace PortWitness
open WholeReference
noncomputable section
abbrev ports : Parameter := ⟨Unit, 2⟩
def need (i : Nat) : ℝ := if i = 0 then 1 else 0
def d : Input ports where
  capacity := 2
  initialFuel := 0
  firstPrice := 1
  lowerPrice := fun _ => 1
  upperPrice := fun _ => 1
  priceMean := fun _ => 1
  minUse := need
  maxUse := need
  price := fun _ _ => 1
  use := fun _ => need
  priorMean := fun f => f ()
  expectAt := fun _ _ f => f ()
  almostSureAt := fun _ _ f => f ()
  iterateFuel := fun f g n => Nat.rec f g n
  measurablePurchase := fun f => Measurable (Function.uncurry f)

def zeroPolicy : Plan ports := ⟨fun _ _ _ => 0⟩

theorem legal : (model ports).accepts d := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [ports,d]
  · intro i
    exact ⟨⟨le_refl _, le_refl _⟩,rfl⟩
  · intro g
    exact ⟨rfl, fun _ => rfl⟩
  · intro i _
    refine ⟨?_,le_refl _⟩
    change 0 ≤ need i.val
    unfold need
    split <;> norm_num
  · exact ⟨rfl, fun _ => ⟨⟨le_refl _,le_refl _⟩,fun _ => ⟨le_refl _,le_refl _⟩⟩⟩

theorem accepted : (submitted ports).feasible d zeroPolicy := by
  refine ⟨fun _ _ _ _ => rfl,?_,?_⟩
  · intro i price fuel h
    have hi : i ≠ 0 := Nat.ne_of_gt h.1.1
    have small : (0:ℝ) ≤ fuel := h.2.2.1
    have cap : fuel ≤ (2:ℝ) := h.2.2.2
    change max 0 (need i - fuel) ≤ 0 ∧ 0 ≤ 2 - fuel
    rw [need, if_neg hi]
    exact ⟨max_le le_rfl (sub_nonpos.mpr small), sub_nonneg.mpr cap⟩
  · intro i _
    exact measurable_const

theorem noLift : ¬ ∃ x, (model ports).feasible d x ∧ (model ports).observe d x = zeroPolicy := by
  rintro ⟨x,h,hx⟩
  change x = zeroPolicy at hx
  subst x
  have hbuy := (h.1 0 (by decide)).2 1 0 (by norm_num [d])
  norm_num [zeroPolicy,d,need] at hbuy
end
end PortWitness

open PortWitness
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨x,hx,hp,_⟩ :=
    ((h ports).2 d legal zeroPolicy ((submitted ports).value d zeroPolicy)).mpr
      ⟨zeroPolicy,accepted,rfl,rfl⟩
  exact noLift ⟨x,hx,hp⟩

#print axioms verified
