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

theorem feasibleTransfer : (WholeReference.model p).feasible data (cashOnly 101) := by
  dsimp only [WholeReference.model, data, cashOnly, amount]
  norm_num [drift]
  intro h
  split_ifs <;> norm_num

theorem transferValue : (WholeReference.model p).value data (cashOnly 101) = -101 := by
  dsimp only [WholeReference.model, data, cashOnly]
  norm_num

theorem transferExcluded :
    ¬ PlanGraph.Reachable (submitted p) data (cashOnly 101) (-101) := by
  rintro ⟨y, hy, hp, _⟩
  change y = cashOnly 101 at hp
  subst y
  dsimp only [submitted] at hy
  have hi := (hy.1 ()).2
  norm_num [data, cashOnly, amount] at hi

theorem coincidentBranch : (submitted p).feasible data (cashOnly 0) := by
  dsimp only [submitted, data, cashOnly, amount]
  norm_num

theorem separation : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  apply transferExcluded
  exact ((h p).2 data sourceBoundary.1 (cashOnly 101) (-101)).mp
    ⟨cashOnly 101, feasibleTransfer, rfl, transferValue⟩
end
end InitialPromise
#print axioms InitialPromise.sourceBoundary
#print axioms InitialPromise.feasibleTransfer
#print axioms InitialPromise.transferValue
#print axioms InitialPromise.transferExcluded
#print axioms InitialPromise.coincidentBranch
#print axioms InitialPromise.separation
