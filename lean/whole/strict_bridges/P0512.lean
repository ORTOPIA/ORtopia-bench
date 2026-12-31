import StrictExtension
import Submission
import PlanGraph
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/- Conditional comparison only. On the never-hired branch let the base
arrival rate be zero and all payments occur at zero. The only effort is
obedience, there are no random events, and W after payment stays zero.
Every realized initial transfer is finite. A cap on post-transfer
continuation utility differs from a cap on the pre-transfer total. -/
namespace InitialPromise
open WholeReference MeasureTheory
noncomputable section
set_option autoImplicit false
private abbrev p : Parameter := ⟨ℝ, Unit⟩

private def amount (f : ℝ → ℝ) (t : ℝ) : ℝ := if t = 0 then f 0 else 0

-- Integration ignores the value at zero, which is outside (0,t].
private def elapsed (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) t, if s = 0 then 0 else f s

private theorem drift (t : ℝ) :
    elapsed (fun s => if s = 0 then 101 else 0) t = 0 := by
  have h : (fun s : ℝ => if s = 0 then (0 : ℝ) else if s = 0 then 101 else 0) =
      (fun _ => 0) := by
    funext s
    by_cases e : s = 0 <;> simp [e]
  unfold elapsed
  rw [h]
  simp

-- A deterministic history records time only. The public processes in
-- this subdomain are exactly initial lump payments and no transitions.
private def data : Input p where
  mu := 1
  baseRate := 0
  revenue := 1
  effort := 0
  operating := 0
  setup := 1
  rate := 1
  rho := 1
  cap := 100
  predictable := fun z => ∀ t, z t = 0
  integrableRate := fun z => ∀ t, z t = 0
  counting := fun z => ∀ t, z t = 0
  paymentProcess := fun f => 0 ≤ f 0 ∧ ∀ t, f t = f 0
  flow := fun _ _ => 0
  impulse := amount
  initial := fun _ => 0
  before := fun _ _ _ => False
  after := fun _ _ _ => False
  switches := fun _ _ _ => 0
  priorPromise := fun f _ _ => amount f
  promise := fun _ _ _ _ => 0
  arrivalGain := fun _ _ _ _ => 0
  switchLoss := fun _ _ _ _ => 0
  timeIntegral := elapsed
  arrivalIntegral := fun _ _ => 0
  switchIntegral := fun _ _ => 0
  discountedCount := fun _ _ => 0
  discountedPayments := fun _ f _ => f 0
  discountedTime := fun r f _ => ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(r * s)) * f s
  discountedChanges := fun _ _ _ => 0
  expect := fun _ _ f => f ()

private def cashOnly (a : ℝ) : Plan p where
  paid := fun _ => a
  planned := fun _ => 0
  intensity := fun _ => 0

theorem sourceBoundary :
    (WholeReference.model p).accepts data ∧ (submitted p).accepts data ∧
    data.baseRate = 0 ∧ 0 < data.mu ∧ 0 < data.revenue ∧
    0 ≤ data.effort ∧ data.effort ≤ data.operating ∧ 0 < data.setup ∧
    data.operating < (data.mu - data.baseRate) * data.revenue ∧
    0 < data.rate ∧ data.rate ≤ data.rho ∧
    data.effort < data.cap * (data.mu - data.baseRate) ∧
    (∃ w, ¬ data.before (fun _ => 0) (fun _ => 0) (data.initial w)) := by
  refine ⟨?_, by trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨(), id⟩⟩ <;>
    norm_num [WholeReference.model, data]

end
end InitialPromise
#print axioms InitialPromise.sourceBoundary

/- Lines 62, 291 and 351 of the frozen draft: the promise ceiling is
   finite, fixed before choosing a contract, and bounds upfront cash plus
   the nonnegative continuation. It need not equal the public rate cap. -/
namespace Manuscript
open InitialPromise WholeReference
noncomputable section
theorem driftAny (a t : ℝ) :
    elapsed (fun s => if s = 0 then a else 0) t = 0 := by
  have h : (fun s : ℝ => if s = 0 then (0 : ℝ) else if s = 0 then a else 0) =
      (fun _ => 0) := by
    funext s
    by_cases e : s = 0 <;> simp [e]
  unfold elapsed
  rw [h]
  simp

theorem cash (a : ℝ) (ha : 0 ≤ a) : (model p).feasible data (cashOnly a) := by
  dsimp only [model, data, cashOnly, amount]
  norm_num [driftAny, ha]
  intro h
  split_ifs <;> norm_num [ha]

abbrev Models := ∀ q : GParam, ModelJudge.Model (GInput q) (GPlan q) (GValue q)

-- C10 and the nonnegative continuation at the initial payment.
-- One finite ceiling per input, independent of the chosen contract.
def Preserves (s : Models) : Prop :=
  ∀ q : GParam, ∀ d : GInput q, (model q).accepts d →
    ∃ limit : ℝ, ∀ x : (s q).Raw d, (s q).feasible d x →
      ∀ w : q.Omega, ∃ initial left : ℝ, initial ≤ limit ∧ 0 ≤ left ∧
        initial = d.impulse ((s q).observe d x).paid (d.initial w) + left

theorem rejected : ¬ ∃ s : Models, (∀ q, PlanGraph.Equivalent (model q) (s q)) ∧
    Preserves s := by
  rintro ⟨s,eq,keep⟩
  obtain ⟨limit,h⟩ := keep p data sourceBoundary.1
  let a : ℝ := max 0 limit + 1
  have pos : 0 ≤ a := add_nonneg (le_max_left _ _) zero_le_one
  have big : limit < a := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have ref : PlanGraph.Reachable (model p) data (cashOnly a)
      ((model p).value data (cashOnly a)) := ⟨_,cash a pos,rfl,rfl⟩
  obtain ⟨x,hx,ho,_⟩ := ((eq p).2 data sourceBoundary.1 _ _).mp ref
  obtain ⟨w,t,hw,ht,e⟩ := h x hx ()
  rw [ho] at e
  norm_num [data, amount, cashOnly] at e
  rw [e] at hw
  exact big.not_le (le_trans (le_add_of_nonneg_right ht) hw)
end
end Manuscript
#print axioms Manuscript.cash
#print axioms Manuscript.rejected
