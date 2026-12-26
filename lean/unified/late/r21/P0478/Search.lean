import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
namespace RailWitness
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
abbrev p : Parameter := ⟨1,1,1,1,1,0,0,0⟩
def d : Input p where
  component _ := 0
  initial _ := 1
  position _ := 5
  renewed _ := 0
  natural _ := 1
  renewal _ _ := 0
  deterioration _ _ z := z+1
  reference _ := 0
  limit _ := 1
  renewalCost _ := 1
  slow _ := 1/2
  fast _ := 1/2
  eta := 1/2
  costScale := 1
  crew := 0
  boundary k := k.val
  traffic _ := 1
  minSlot := 1
  timeGap := 1
  setup := 0
  slotFee := 1
  slotWeight := 1
  trackMin := 0
  trackMax := 10
  minLength := 1
  maxLength := 10
  geometryGap := 1
  onSpeed := 1
  offSpeed := 1
  startTime := 0
  stopTime := 0
  reward := 1
  feedback := 1

theorem legal : (model p).accepts d ∧ (submitted p).accepts d := by
  norm_num [model,submitted,d,p,C,U,Tariff,Fin.forall_fin_one,Fin.exists_fin_one]

theorem unschedulable (h : Strategic p) :
    ¬ highOK d d.initial h ∧ ¬ Benchmark.feasibleDay d d.initial h := by
  cases e : h 0 with
  | none =>
    have no (m) : ¬healthy d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [RenewalMaintenance.cond,e,avg,d,p,U,Finset.sum_const,Fin.sum_univ_one] at h1
    have no' (m) : ¬Benchmark.safe d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [Benchmark.state,e,avg,d,p,U,Finset.sum_const,Fin.sum_univ_one] at h1
    have prodOne (f : C p → ℝ) : (∏ c : C p, f c) = f 0 := Fin.prod_univ_one _
    constructor
    · intro ok
      have hh := ok.2
      rw [prodOne,if_neg (no false),if_neg (no true)] at hh
      norm_num [d] at hh
    · intro ok
      have hh := ok.2
      rw [prodOne,if_neg (no' false),if_neg (no' true)] at hh
      norm_num [d] at hh
  | some t =>
    have hh : 0 < (Finset.univ.filter fun c => h c = some t).card :=
      Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    exact ⟨fun ok => (not_le_of_gt hh) (ok.1 t), fun ok => (not_le_of_gt hh) (ok.1 t)⟩

-- The special benchmark reports an empty output on failure. The manuscript
-- rejects it. Neither produces an actual first-day operation.
theorem terminationOnly :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (model p).feasible d [] ∧ (∀ x, (model p).feasible d x → x = []) ∧
    ¬ ∃ x, (submitted p).feasible d x := by
  refine ⟨legal.1,legal.2,?_,?_,?_⟩
  · change ¬ ∃ h, highOK d d.initial h
    exact fun ⟨h,hh⟩ => (unschedulable h).1 hh
  · intro x hx
    cases x with
    | nil => rfl
    | cons a xs =>
      change execute d 1 d.initial (a::xs) at hx
      rw [execute] at hx
      exact False.elim ((unschedulable a.high).1 hx.1)
  · rintro ⟨x,hx⟩
    cases x with
    | nil => exact hx
    | cons a xs =>
      change Benchmark.run d 1 d.initial (a::xs) at hx
      rw [Benchmark.run] at hx
      exact (unschedulable a.high).2 hx.1

theorem zeroDenominator (r : ℝ) (hr : 0 ≤ r) :
    ¬ (0 : ℝ) / 0 > r ∧ ¬ (0 : ℝ) < 0 := by simp [hr]
#print axioms terminationOnly
#print axioms zeroDenominator
end
end RailWitness
