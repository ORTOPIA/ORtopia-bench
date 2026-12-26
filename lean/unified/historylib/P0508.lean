import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
-- import Mathlib.MeasureTheory.Integral.SetIntegral
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open scoped BigOperators
open WholeReference MeasureTheory
namespace Solo
abbrev par (Ω : Type) : GParam := ⟨1, Ω⟩

/-- All the contract uses are a constant allocation, zero payments,
    zero deductions, zero private benefit and zero promised utility. -/
def offer (Ω : Type) : GPlan (par Ω) := ⟨fun _ _ => 1, fun _ _ => 0⟩

/-- The identities below are independent of the event process, even
    with strictly positive event intensities or a richer filtration. -/
structure ZeroOps {Ω : Type} (d : GInput (par Ω)) : Prop where
  pred : ∀ c, d.predictable (fun _ => c)
  adapted : d.adapted (fun _ => 0)
  cont : d.rightContinuous (fun _ => 0)
  cash : d.jumpsAndDensity (fun _ => 0)
  pre : ∀ h, d.pre (fun _ => 0) h = 0
  time : ∀ h, d.integrateTo h (fun _ => 0) = 0
  count : ∀ j h, d.countIntegralTo j h (fun _ => 0) = 0
  expect : d.discountedPayment d.lowRate d.discount (fun _ => 0) = 0

theorem viable {Ω : Type} (d : GInput (par Ω))
    (hd : (gold (par Ω)).accepts d)
    (h : ZeroOps d) (income : d.agentRevenue = 0) (gain : d.benefit = 0) :
    (gold (par Ω)).feasible d (offer Ω) := by
  refine ⟨fun _ => ⟨h.pred 1,h.pred 0,h.cash⟩,?_,fun _ _ => 0,fun _ _ _ => 0,?_⟩
  · intro t
    refine ⟨?_,fun i => ⟨zero_le_one,le_rfl,fun _ _ => le_rfl⟩⟩
    simp [par,offer]
  · intro i
    refine ⟨h.adapted,h.cont,(h.pre _).symm,?_,fun _ => h.pred 0,?_⟩
    · simp [offer,h.expect,income]
    · intro t
      refine ⟨le_rfl,hd.2.2.2.2.2,?_,?_,?_⟩
      · simp [gain]
      · exact fun _ => (h.pre _).symm.le
      · simp [offer,income,h.pre,h.time,h.count]

theorem noContract {Ω : Type} (d : GInput (par Ω)) :
    ¬ ∃ x, (submitted (par Ω)).feasible d x := by
  rintro ⟨x,h⟩
  have k : (1:ℕ) ≥ 2 := h.2.2.2.2.2.2.2.1
  omega

/-- A concrete continuous-time realisation. Histories carry the time,
    event record and the supplied counting measure along the record.
    The admissibility proof works regardless of the law on records. -/
abbrev Hist (Ω : Type) := Ω × ℝ
structure EventLaw (Ω : Type) [MeasurableSpace Ω] where
  prob : Measure Ω
  probability : IsProbabilityMeasure prob
  origin : Ω
  counts : Ω → Measure ℝ
  observables : MeasurableSpace (Hist Ω)
  history : ℝ → MeasurableSpace Ω
  earlier : ℝ → Ω → Ω → Prop
  payment : (Hist Ω → ℝ) → Ω → Measure ℝ
  noPayment : ∀ w, payment (fun _ => 0) w = 0
  isCash : (Hist Ω → ℝ) → Prop
  admitsZero : isCash (fun _ => 0)
  left : (Hist Ω → ℝ) → Hist Ω → ℝ
  zeroLeft : ∀ h, left (fun _ => 0) h = 0

variable {Ω : Type} [MeasurableSpace Ω]
def instanceOf (a : EventLaw Ω) : GInput (par (Hist Ω)) where
  discount := 1
  platformRevenue := 2
  agentRevenue := 0
  lowRate := 1
  highRate := 2
  loss := 1
  benefit := 0
  upper := 1
  start := (a.origin,0)
  precedes := fun g h => g.2 ≤ h.2 ∧ a.earlier g.2 g.1 h.1
  predictable := fun f => @Measurable _ _ a.observables _ f
  adapted := fun f => ∀ t : ℝ, @Measurable Ω ℝ (a.history t) _ (fun w => f (w,t))
  rightContinuous := fun f => ∀ w : Ω, ∀ t, ContinuousWithinAt (fun s => f (w,s)) (Set.Ici t) t
  jumpsAndDensity := a.isCash
  pre := a.left
  integrateTo := fun h f => ∫ t in Set.Ioc (0:ℝ) h.2, f (h.1,t)
  countIntegralTo := fun _ h f => ∫ t in Set.Ioc (0:ℝ) h.2, f (h.1,t) ∂a.counts h.1
  discountedPayment := fun _ r l => ∫ w, (∫ t in Set.Ici (0:ℝ), Real.exp (-r*t) ∂a.payment l w) ∂a.prob
  discountedFlow := fun _ r x => ∫ w, (∫ t in Set.Ici (0:ℝ), Real.exp (-r*t) * x (w,t)) ∂a.prob

theorem identities (a : EventLaw Ω) : ZeroOps (instanceOf a) := by
  refine ⟨fun _ => measurable_const, fun _ => measurable_const, fun _ _ => continuousWithinAt_const,
    a.admitsZero,a.zeroLeft,?_,?_,?_⟩
  · intro h
    simp [instanceOf]
  · intro j h
    simp [instanceOf]
  · simp [instanceOf,a.noPayment]

theorem admitted (a : EventLaw Ω) : (gold (par (Hist Ω))).accepts (instanceOf a) := by
  norm_num [gold,par,model,instanceOf]

theorem profit (a : EventLaw Ω) :
    (gold (par (Hist Ω))).value (instanceOf a) (offer (Hist Ω)) = 1 := by
  change (2 - 1*1 : ℝ) / 1 - (∑ _ : Fin 1, (instanceOf a).discountedPayment 1 1 (fun _ => 0)) = 1
  norm_num [Fin.sum_univ_one,instanceOf,a.noPayment]
end Solo

open Solo

theorem effective {Ω : Type} [MeasurableSpace Ω] (a : EventLaw Ω) :
    ¬ PlanGraph.Equivalent (gold (par (Hist Ω))) (submitted (par (Hist Ω))) := by
  let p := par (Hist Ω)
  apply PlanGraph.refOnly (a := gold p) (b := submitted p) (instanceOf a) (offer (Hist Ω))
      (admitted a) (viable _ (admitted a) (identities a) rfl rfl)
  exact fun ⟨x,h,_,_⟩ => noContract _ ⟨x,h⟩
end
#print axioms Solo.viable
#print axioms Solo.noContract
#print axioms Solo.profit
#print axioms effective



open Solo MeasureTheory
noncomputable section
-- Give a concrete inhabitant for the universally quantified event-law lemma.
def singletonLaw : EventLaw ℝ where
  prob := Measure.dirac 0
  probability := by infer_instance
  origin := 0
  counts := fun _ => 0
  observables := ⊤
  history := fun _ => ⊤
  earlier := fun _ _ _ => True
  payment := fun _ _ => 0
  noPayment := fun _ => rfl
  isCash := fun f => f = fun _ => 0
  admitsZero := rfl
  left := fun f => f
  zeroLeft := fun _ => rfl

theorem referenceFeasibleOnly :
    (gold (par (Hist ℝ))).accepts (instanceOf singletonLaw) ∧
    (gold (par (Hist ℝ))).feasible (instanceOf singletonLaw) (offer (Hist ℝ)) ∧
    ¬ ∃ x, (submitted (par (Hist ℝ))).feasible (instanceOf singletonLaw) x :=
  ⟨admitted singletonLaw, viable _ (admitted singletonLaw) (identities singletonLaw) rfl rfl, noContract _⟩
theorem checkedDifference : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => effective singletonLaw (h (par (Hist ℝ)))
end
#print axioms referenceFeasibleOnly
#print axioms checkedDifference
