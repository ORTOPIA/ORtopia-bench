import PlanGraph
import GraphTransfer
import Predicates
open WholeReference
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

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


private abbrev goldModel := gradingModel
private abbrev userModel := submitted

private theorem graphIndicator01 (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1) := by
  by_cases h : P <;> simp [h]


-- A pair of endpoint selectors reduces a finite double sum to one cell.
private theorem graphCell {m n : ℕ} (a : Fin m) (b : Fin n) (f : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, if a = i ∧ b = j then f i j else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem graphForallCell {m n : ℕ} (a : Fin m) (b : Fin n)
    (f : Fin m → Fin n → Prop) :
    (∀ i j, a = i ∧ b = j → f i j) ↔ f a b := by
  constructor
  · exact fun h => h a b ⟨rfl, rfl⟩
  · rintro h i j ⟨rfl, rfl⟩
    exact h

private theorem graphForallIndex {m : ℕ} (a : Fin m) (f : Fin m → Prop) :
    (∀ i, a = i → f i) ↔ f a := by
  constructor
  · exact fun h => h a rfl
  · rintro h i rfl
    exact h

private theorem graphForallTrue (α : Sort _) : (∀ _ : α, True) ↔ True :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩

private theorem graphBitLe (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) ≤ (if Q then (1 : ℝ) else 0)) ↔ (P → Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphBitOff (b : Bool) :
    ((if b = true then (1 : ℝ) else 0) = 0) ↔ b = false := by
  cases b <;> simp

private theorem graphSelectCost (v : ℝ) (P : Prop) [Decidable P] :
    v * (if P then (1 : ℝ) else 0) = if P then v else 0 := by
  by_cases h : P <;> simp [h]

private theorem graphSelectCostFilter (v : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] :
    v * (if P then (if Q then (1 : ℝ) else 0) else 0) = if Q ∧ P then v else 0 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]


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




def whole : Finding ((∀ (p : Parameter) (d : Data) (x : Decision),
    (goldModel p).accepts d → (goldModel p).feasible d x → (∀ (idx0 : Fin (p)), 0 ≤ ((((idx0).val) : ℝ) + (1 : ℝ))) ∧ (∀ (idx1 : Fin (p)), (Real.sqrt ((((idx1).val) : ℝ) + (1 : ℝ))) ≠ 0) ∧ (∀ (idx1 : Fin (p)), 0 ≤ ((((idx1).val) : ℝ) + (1 : ℝ))) ∧ (∀ (idx1 : Fin (p)), 0 ≤ ((((idx1).val) : ℝ) + (1 : ℝ))) ∧ (0 ≤ ((((x.arc)) * ((x.speed))) / ((p) : ℝ))) ∧ (((p) : ℝ) ≠ 0) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (((p) : ℝ) * ((x.speed))) ≠ 0) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (Real.sqrt ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) ≠ 0) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → 0 ≤ ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (((p) : ℝ) * ((x.speed))) ≠ 0) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (Real.sqrt ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) ≠ 0) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → 0 ≤ ((((((idx0).val) : ℝ) + (1 : ℝ)) * ((x.arc))) / (((p) : ℝ) * ((x.speed))))) ∧ (∀ (idx0 : Fin (p)), (((((x.centers)) > (0 : ℝ)) ∧ (((x.speed)) > (0 : ℝ)) ∧ (((x.arc)) > (0 : ℝ)))) → (((p) : ℝ) * ((x.speed))) ≠ 0) ∧ (∀ (idx4 : Fin (p)), (Real.sqrt ((((idx4).val) : ℝ) + (1 : ℝ))) ≠ 0) ∧ (∀ (idx4 : Fin (p)), 0 ≤ ((((idx4).val) : ℝ) + (1 : ℝ))) ∧ (0 ≤ ((((x.arc)) * ((x.speed))) / ((p) : ℝ))) ∧ (((p) : ℝ) ≠ 0) ∧ (∀ (idx5 : Fin (p)), 0 ≤ ((((idx5).val) : ℝ) + (1 : ℝ)))) ∧
    (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p))) := by
  classical
  first
  | ortopia_try 2400000 =>
    apply Finding.equivalent
    constructor
    · intro p d x hd hx
      have hp : 0 < (p:ℝ) := hd.1
      have a : 0 ≤ x.arc := hx.2.2.1
      have s : 0 ≤ x.speed := hx.2.1
      repeat' apply And.intro
      all_goals intros
      all_goals first
        | solve | positivity
        | have h : x.centers > 0 ∧ x.speed > 0 ∧ x.arc > 0 := by assumption
          have hs : 0 < x.speed := h.2.1
          have ha : 0 < x.arc := h.2.2
          first
          | solve | apply ne_of_gt; apply Real.sqrt_pos.mpr; positivity
          | positivity
    · intro p
      apply samePlan
      · rfl
      · intro d x hd
        change _ ↔ actual_constraint p d x
        rw [cover_constraint p d x]
        have hp : 0 < (p : ℝ) := hd.1
        have scale : 0 < d.demandScale := hd.2.1
        constructor
        · intro h
          refine ⟨h,?_,rfl,rfl,?_,?_⟩
          · intro i
            have pos : 0 < (i.val : ℝ) + 1 := by positivity
            exact ⟨Real.sqrt_pos.mpr pos,Real.mul_self_sqrt pos.le⟩
          · exact ⟨Real.sqrt_nonneg _,Real.mul_self_sqrt
              (div_nonneg (mul_nonneg h.2.2.1 h.2.1) hp.le),rfl⟩
          · intro i
            by_cases b : x.centers > 0 ∧ x.speed > 0 ∧ x.arc > 0
            · left
              refine ⟨b,?_⟩
              simp only [if_pos b]
              have u := mul_pos hp b.2.1
              have ratio := div_pos (mul_pos (show 0 < (i.val:ℝ)+1 by positivity) b.2.2) u
              have sqPos := Real.sqrt_pos.mpr ratio
              refine ⟨?_,div_pos scale sqPos,?_⟩
              · rw [mul_assoc, div_mul_cancel₀ _ u.ne']
              · rw [div_mul_div_comm, Real.mul_self_sqrt ratio.le, div_mul_cancel₀ _ ratio.ne']
            · right
              exact ⟨b,if_neg b,if_neg b⟩
        · exact fun h => h.1
      · intro d x hd hx
        change _ = actual_objective p d x
        rw [cover_objective p d x]
        have hp : 0 < (p : ℝ) := hd.1
        have nn : 0 ≤ x.speed := hx.2.1
        have arc : 0 ≤ x.arc := hx.2.2.1
        let r := Real.sqrt (x.arc*x.speed / (p:ℝ))
        have rr : r^2 = x.arc*x.speed / (p:ℝ) :=
          Real.sq_sqrt (div_nonneg (mul_nonneg arc nn) hp.le)
        have collapse : Real.sqrt (x.speed^5*x.arc^3/(p:ℝ)^3) = x.speed * r * r * r := by
          have sqv : (x.speed*r*r*r)^2 = x.speed^5*x.arc^3/(p:ℝ)^3 := by
            calc
              _ = x.speed^2*(r^2)^3 := by ring
              _ = _ := by rw [rr,div_pow]; ring
          rw [← sqv, Real.sqrt_sq]
          exact mul_nonneg (mul_nonneg (mul_nonneg nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
        simp only [actual_objective, gold9, sub6, collapse, sq, r]
  | exact .unknown





-- A kernel term, independent of any printed verdict.
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem effective : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) :=
  (Pilot.Finding.proved whole rfl).2
#print axioms effective

example : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
