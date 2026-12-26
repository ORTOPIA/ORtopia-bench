import Search
import Submission
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
noncomputable section
namespace Full522
open RegretAudit RegretAudit.Stock WholeReference Set MeasureTheory
variable {p : Parameter} (d : Input p) [inst : MeasurableSpace p.Omega]
variable (P : p.Curve → @Measure p.Omega inst)

-- The same price/observation history and path regularity occur on both sides.
-- This sigma-field uses the complete price-and-demand path BEFORE t.
def common : Set (Plan p) :=
  {x | (∀ c w, d.cadlag d.horizon (x.post c w)) ∧
       ∀ t ∈ Icc 0 d.horizon, ∀ c,
         Measurable[MeasurableSpace.comap (observe26 d x t c) inferInstance]
            (fun w => x.post c w t)}
def policies : Set (Plan p) :=
  {x | x ∈ common d ∧ causal26 d x ∧ paper d x P}
def proposed : Set (Plan p) :=
  {x | x ∈ common d ∧ executable26 d x ∧ admissible d x P}
theorem domain (hp : primitive d P) :
    policies d P = proposed d P := by
  ext x
  simp only [policies,proposed,mem_setOf_eq,exactHistory26,admissiblePolicies d x P hp]

-- reference.tex last line: J^pi ≤ J^D, regret in [0,1].
-- No such extra inequalities are inserted into the reference policy set.
def paperBounds :=
  ∀ x ∈ policies d P, ∀ c, revenue d x c ≤ d.benchmark c ∧
    1 - revenue d x c / d.benchmark c ∈ Icc (0:ℝ) 1
theorem revenueRange (pos : ∀ c, 0 < d.benchmark c) (h : paperBounds d P) :
    ∀ x ∈ policies d P, within d x := by
  intro x hx c
  obtain ⟨hu,_,hl⟩ := h x hx c
  have tmp : 0 ≤ revenue d x c / d.benchmark c := by linarith
  exact ⟨pos c,by simpa only [zero_mul] using (le_div_iff (pos c)).mp tmp,hu⟩

theorem exact (hp : primitive d P) (c : p.Curve)
    (pos : ∀ j, 0 < d.benchmark j) (h : paperBounds d P) :
    let A := policies d P
    let B := {y | y ∈ proposed d P ∧ within d y}
    A = B ∧ lowerBounds (admissibleValues d A) = lowerBounds (submittedValues d B) ∧
    ∀ x, (x ∈ A ∧ IsLeast (admissibleValues d A) (paperWorst d x)) ↔
      (x ∈ B ∧ ∃ r, checked d x r ∧ IsLeast (submittedValues d B) r) := by
  have hw := revenueRange d P pos h
  have e : policies d P = {x | x ∈ proposed d P ∧ within d x} := by
    rw [← domain d P hp]
    exact Set.ext (fun y => ⟨fun hy => ⟨hy,hw y hy⟩,fun hy => hy.1⟩)
  dsimp only
  rw [← e]
  exact ⟨rfl,allLowerBounds d _ hw c,fun x => and_congr_right
    (fun hx => optimizers d _ hw c x hx)⟩

-- The R20 reference supplies these three premises, independently of the
-- missing real-world constraints on its abstract integrals and probability.
theorem primitiveOfInput (hd : (model p).accepts d) :
    primitive d P ∧ Nonempty p.Curve ∧ (∀ c, 0 < d.benchmark c) := by
  obtain ⟨ht,_,_,_,_,_,_,_,⟨c,_⟩,_,_,_,_,_,hz,hm⟩ := hd
  exact ⟨⟨ht,fun _ => Filter.eventually_of_forall hz⟩,⟨c⟩,fun j => (hm j).1⟩

end Full522
end
#print axioms Full522.domain
#print axioms Full522.revenueRange
#print axioms Full522.exact
#print axioms Full522.primitiveOfInput
