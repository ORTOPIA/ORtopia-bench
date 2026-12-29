import PlanGraph
import GraphTransfer
import Candidate
import Reference
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
set_option linter.unusedVariables false
set_option maxRecDepth 3600
set_option autoImplicit false
open scoped BigOperators
noncomputable section
variable (R : Type) [LinearOrderedCommRing R]

/-- The pilot dictionary is instantiated by the ambient ordered ring.
    Numeric decisions use this same ring in every coordinate. -/
abbrev numbers : Pilot.Numbers :=
  ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance⟩

/-- The recursive evaluator implements the ordinary vector sum for
    arbitrary lengths, including the empty index set. -/
theorem sum_standard (n : Nat) (f : Fin n → R) : Pilot.sum n f = ∑ i, f i := by
  induction n with
  | zero => exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun v => v + f (Fin.last n)) (ih (fun i => f i.castSucc))

theorem law_bit : (0 : R) ≠ 1 := zero_ne_one
theorem law_timesOne : ∀ a : R, 1 * a = a := one_mul
theorem law_timesZero : ∀ a : R, 0 * a = 0 := zero_mul
theorem law_zeroRight : ∀ a : R, a * 0 = 0 := mul_zero
theorem law_unit : ∀ a : R, 0 + a = a := zero_add
theorem law_unitRight : ∀ a : R, a + 0 = a := add_zero
theorem law_minusOne : (1 : R) - 1 = 0 := sub_self _
theorem law_minusZero : (1 : R) - 0 = 1 := sub_zero _
theorem law_refl : ∀ a : R, a ≤ a := fun _ => le_rfl
theorem law_zeroOne : (0 : R) ≤ 1 := zero_le_one
theorem law_notOneZero : ¬ (1 : R) ≤ 0 := not_le_of_gt zero_lt_one
theorem law_comm : ∀ a b : R, a*b = b*a := mul_comm
theorem law_mulOrder : ∀ a b c : R, a*b*c = a*(b*c) := mul_assoc
theorem law_distribute : ∀ a b c : R, a*(b-c) = a*b - a*c := mul_sub
theorem law_swapSub (a b : R) : 0-a+b = b-a := by ring
theorem law_regroup (a b c d e : R) : (a-b + (c-d)) - e = 0-e+a-b-d+c := by ring
theorem law_move (n : Nat) (c : R) (f : Fin n → R) :
    c * Pilot.sum n f = Pilot.sum n (fun i => c * f i) := by
  simp only [sum_standard,Finset.mul_sum]
theorem law_split (n : Nat) (f g : Fin n → R) :
    Pilot.sum n (fun i => f i - g i) = Pilot.sum n f - Pilot.sum n g := by
  simp only [sum_standard,Finset.sum_sub_distrib]
theorem law_sumPlus (n : Nat) (f g : Fin n → R) :
    Pilot.sum n f + Pilot.sum n g = Pilot.sum n (fun i => f i + g i) := by
  simp only [sum_standard,Finset.sum_add_distrib]
theorem law_sumZero (n : Nat) : Pilot.sum n (fun _ => (0 : R)) = 0 := by
  simp only [sum_standard,Finset.sum_const_zero]
theorem law_sumNonnegative (n : Nat) (f : Fin n → R)
    (h : ∀ i, 0 ≤ f i) (hz : Pilot.sum n f = 0) (i : Fin n) : f i = 0 := by
  rw [sum_standard] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz i (Finset.mem_univ i)

open Contract
abbrev parameter (R : Type) [LinearOrderedCommRing R] (cargo path arc : Nat) : Parameter :=
  ⟨numbers R, cargo, path, arc⟩


open Pilot ModelJudge
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
namespace RealGraph31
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

abbrev reference (cargo path arc : Nat) := goldModel (parameter ℝ cargo path arc)
abbrev candidate (cargo path arc : Nat) := userModel (parameter ℝ cargo path arc)

theorem allInputs (cargo path arc : Nat) :
    PlanGraph.Equivalent (reference cargo path arc) (candidate cargo path arc) := by
  let p := parameter ℝ cargo path arc
  change PlanGraph.Equivalent (goldModel p) (userModel p)
  have timesOne : ∀ a : p.num.R, 1 * a = a := law_timesOne ℝ
  have timesZero : ∀ a : p.num.R, 0 * a = 0 := law_timesZero ℝ
  have zeroRight : ∀ a : p.num.R, a * 0 = 0 := law_zeroRight ℝ
  have move : ∀ (n : Nat) (c : p.num.R) (f : Fin n → p.num.R), c * Pilot.sum n f = Pilot.sum n (fun i => c * f i) := law_move ℝ
  have comm : ∀ a b : p.num.R, a * b = b * a := law_comm ℝ
  have mulOrder : ∀ a b c : p.num.R, (a*b)*c = a*(b*c) := law_mulOrder ℝ
  have refl : ∀ a : p.num.R, a ≤ a := law_refl ℝ
  have zeroOne : (0 : p.num.R) ≤ 1 := law_zeroOne ℝ
  have notOneZero : ¬ ((1 : p.num.R) ≤ 0) := law_notOneZero ℝ
  have mask (b : Bool) (v : p.num.R) :
      (if b then (1:p.num.R) else 0) * v = if b then v else 0 := by
    cases b <;> simp [timesOne,timesZero]
  
  have common (d : Data p) (x : Decision p)
      (off : ∀ i r, d.allowed i r = false → x.take i r = 0) :
      ((goldModel p).feasible d x ↔ (userModel p).feasible d x) ∧
      (goldModel p).value d x = (userModel p).value d x := by
    have use (i r) : (if d.allowed i r then x.take i r else 0) = x.take i r := by
      cases h : d.allowed i r
      · simp [off i r h]
      · rfl
    have price (i r) (c : p.num.R) :
        (if d.allowed i r then d.demand i * c * x.take i r else 0) =
          d.demand i * (x.take i r * c) := by
      cases h : d.allowed i r
      · simp [off i r h,zeroRight,timesZero]
      · rw [if_pos rfl, mulOrder, comm c]
    have arc (i r a) :
        (if d.allowed i r then (if d.uses r a then x.take i r else 0) else 0) =
          (if d.uses r a then x.take i r else 0) := by
      cases h : d.allowed i r <;> cases g : d.uses r a <;> simp [*,off]
    have load (i r a) :
        (if d.allowed i r then (if d.uses r a then d.demand i * x.take i r else 0) else 0) =
          d.demand i * (if d.uses r a then x.take i r else 0) := by
      cases h : d.allowed i r <;> cases g : d.uses r a <;> simp [*,off,zeroRight]
    constructor
    · simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self, mask, use, arc, load, move]
      constructor
      · rintro ⟨choose,cap,bin,link,dom⟩
        have b (i r) : binary (x.take i r) := by
          cases h : d.allowed i r
          · exact Or.inl (off i r h)
          · exact dom i r h
        refine ⟨b,bin,?_,choose,link,cap⟩
        intro i r h
        cases ha : d.allowed i r
        · exact off i r ha
        · simp only [ha, if_true] at h
          exact (one_ne_zero h).elim
      · exact fun h => ⟨h.2.2.2.1,h.2.2.2.2.2,h.2.1,h.2.2.2.2.1,fun i r _ => h.1 i r⟩
    · simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self, mask, price, move p.path]
  apply PlanGraph.equivalentOfTransfers (a := goldModel p) (b := userModel p) rfl
  · intro d hd x hx
    let z : Decision p := ⟨fun i r => if d.allowed i r then x.take i r else 0,x.opened⟩
    have g := common d z (fun i r h => by simp [z,h])
    refine ⟨z,g.1.mp ?_,?_,g.2.symm.trans ?_⟩
    · simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self] at hx ⊢
      simpa (config := {contextual := true}) [z] using hx
    · simp (config := {contextual := true}) [goldModel,userModel,asModel,z]
    · simp (config := {contextual := true}) [goldModel, userModel, asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self,z]
  · intro d hd x hx
    have h := hx
    simp only [goldModel, userModel, asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self] at h
    have off (i r) (ho : d.allowed i r = false) : x.take i r = 0 := by
      exact h.2.2.1 i r (by simp [ho])
    have g := common d x off
    exact ⟨x,g.1.mpr hx,rfl,g.2⟩
end RealGraph31
#print axioms RealGraph31.allInputs
