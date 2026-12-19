import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical
-- The option space has one extra measurable atom for an absent event.
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
structure Parameter where
  drivers : Nat
  passengers : Nat
  Sample : Type
  sigma : MeasurableSpace Sample
instance (p : Parameter) : MeasurableSpace p.Sample := p.sigma
abbrev I (p : Parameter) := Fin p.drivers
abbrev J (p : Parameter) := Fin p.passengers
abbrev Source (p : Parameter) := Sum (I p × Bool) (J p)
abbrev Primitive (p : Parameter) := Sum (Source p) (Sum (J p × Nat) Bool)
structure Input (p : Parameter) where
  law : Measure p.Sample
  counts : Source p → p.Sample → ℝ → Nat
  initial : p.Sample → I p → Nat
  patience : J p → Nat → p.Sample → Nat → ℝ
  independentSeed : p.Sample → ℝ
  horizon : ℝ
  driverRate : I p → ℝ → ℝ
  exitRate : I p → ℝ → ℝ
  riderRate : J p → ℝ → ℝ
  boundary : Nat → ℝ
  travel : I p → J p → Nat → ℝ
  weight : I p → J p → ℝ
structure Plan (p : Parameter) where
  recommendation : J p → Nat → p.Sample → Option (I p)
structure Run (p : Parameter) where
  policy : Plan p
  pool : I p → p.Sample → ℝ → Nat
  matched : I p → J p → p.Sample → ℝ → Nat
  poolBefore : I p → p.Sample → ℝ → Nat
  matchedBefore : I p → J p → p.Sample → ℝ → Nat
abbrev Value (p : Parameter) := p.Sample → ℝ
private def clock (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioc 0 t, f s ∂StieltjesFunction.id.measure
private def riders {p : Parameter} (d : Input p) (j : J p) (ω : p.Sample) (t : ℝ) :=
  d.counts (.inr j) ω (clock (d.riderRate j) t)
private def timeOf {p : Parameter} (d : Input p) (j : J p) (k : Nat) (ω : p.Sample) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ k < riders d j ω t}
private def abandonment {p : Parameter} (d : Input p) (x : Run p) (i : I p) (ω : p.Sample) (t : ℝ) :=
  d.counts (.inl (i,true)) ω (clock (fun s => d.exitRate i s*(x.pool i ω s : ℝ)) t)
private def settled (f : ℝ → Nat) (t : ℝ) (v : Nat) : Prop :=
  (t = 0 → v = f 0) ∧ (0 < t → ∃ a : ℝ, 0 ≤ a ∧ a < t ∧ ∀ s, a < s → s < t → f s = v)
private def observed {p : Parameter} (d : Input p) (x : Run p) (j : J p) (k : Nat) (ω : p.Sample) :=
  let t := if k < riders d j ω d.horizon then timeOf d j k ω else d.horizon
  let u := fun s : ℝ => min t (max 0 s)
  ((fun (s : ℝ) (i : I p) => d.counts (.inl (i,false)) ω (clock (d.driverRate i) (u s))),
   (fun (s : ℝ) (l : J p) => riders d l ω (u s)),
   (fun (s : ℝ) (i : I p) => sSup {v : Nat | ∃ t' : ℝ, 0 ≤ t' ∧ t' < u s ∧ abandonment d x i ω t' = v}),
   (fun (s : ℝ) (i : I p) (l : J p) => x.matchedBefore i l ω (u s)),
   (fun (s : ℝ) (i : I p) => x.poolBefore i ω (u s)),
   (fun (l : J p) (n m : Nat) => if (l = j ∧ n < k) ∨
       (l ≠ j ∧ n < riders d l ω d.horizon ∧ timeOf d l n ω < t)
     then some (d.patience l n ω m) else none),
   d.independentSeed ω)
private def family {p : Parameter} (d : Input p) : Primitive p → MeasurableSpace p.Sample
  | .inl s => MeasurableSpace.comap (d.counts s) inferInstance
  | .inr (.inl (j,k)) => MeasurableSpace.comap (d.patience j k) inferInstance
  | .inr (.inr false) => MeasurableSpace.comap d.initial inferInstance
  | .inr (.inr true) => MeasurableSpace.comap d.independentSeed inferInstance
private def validPrimitives {p : Parameter} (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ (∀ s, family d s ≤ p.sigma) ∧
  -- Independence of complete source processes, initial state, private seed and passenger
  -- patience vectors. A given passenger's patience across successive slots may be correlated.
  (∀ A : Finset (Primitive p), ∀ events : Primitive p → Set p.Sample,
    (∀ s ∈ A, @MeasurableSet _ (family d s) (events s)) →
    d.law {ω | ∀ s ∈ A, ω ∈ events s} = ∏ s ∈ A, d.law (events s)) ∧
  (∀ j k m B, MeasurableSet B →
    d.law {ω | d.patience j k ω m ∈ B} = d.law {ω | d.patience j 0 ω m ∈ B}) ∧
  (∀ s ω, d.counts s ω 0 = 0 ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → d.counts s ω a ≤ d.counts s ω b) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ h : ℝ, 0 < h ∧ ∀ u, t ≤ u → u < t+h → d.counts s ω u = d.counts s ω t) ∧
    (∀ m : Nat, ∃ t : ℝ, 0 ≤ t ∧ d.counts s ω t = m)) ∧
  (∀ s (n : Nat) (t : Fin (n+1) → ℝ) (c : Fin n → Nat), 0 ≤ t 0 → Monotone t →
    (d.law {ω | ∀ k : Fin n, d.counts s ω (t k.succ) = d.counts s ω (t k.castSucc)+c k}).toReal =
    ∏ k : Fin n, (Real.exp (-(t k.succ-t k.castSucc))*(t k.succ-t k.castSucc)^(c k)/(Nat.factorial (c k) : ℝ)))
private def evolves {p : Parameter} (d : Input p) (x : Run p) : Prop :=
  (∀ i ω, x.pool i ω 0 = d.initial ω i ∧
    Integrable (fun s => d.exitRate i s*(x.pool i ω s : ℝ)) (StieltjesFunction.id.measure.restrict (Set.Ioc 0 d.horizon))) ∧
  (∀ i ω t, 0 ≤ t → t ≤ d.horizon →
    settled (x.pool i ω) t (x.poolBefore i ω t) ∧
    x.pool i ω t + abandonment d x i ω t + (∑ j, x.matched i j ω t) =
      d.initial ω i+d.counts (.inl (i,false)) ω (clock (d.driverRate i) t)) ∧
  (∀ i j ω t, 0 ≤ t → t ≤ d.horizon →
    settled (x.matched i j ω) t (x.matchedBefore i j ω t) ∧
    x.matched i j ω t = ∑ k ∈ Finset.range (riders d j ω t),
      (if (∃ m, d.boundary m ≤ timeOf d j k ω ∧ timeOf d j k ω < d.boundary (m+1) ∧
        d.travel i j m ≤ d.patience j k ω m) ∧ x.policy.recommendation j k ω = some i then 1 else 0))
private def validRate (f : ℝ → ℝ) (T : ℝ) :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧ Integrable f (StieltjesFunction.id.measure.restrict (Set.Ioc 0 T))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := fun d => 0 < d.horizon ∧ d.boundary 0 = 0 ∧ StrictMono d.boundary ∧
    (∀ t : ℝ, ∃ m, t < d.boundary m) ∧ (∀ i, validRate (d.driverRate i) d.horizon ∧ validRate (d.exitRate i) d.horizon) ∧
    (∀ j, validRate (d.riderRate j) d.horizon) ∧ (∀ i j m, 0 ≤ d.travel i j m ∧ 0 ≤ d.weight i j) ∧
    (∀ j k ω m, 0 ≤ d.patience j k ω m) ∧ validPrimitives d
  feasible := fun d x => evolves d x ∧ ∀ j k,
    @Measurable _ _ (MeasurableSpace.comap (observed d x j k) inferInstance) _ (x.policy.recommendation j k) ∧
    ∀ ω, (riders d j ω d.horizon ≤ k → x.policy.recommendation j k ω = none) ∧
      (k < riders d j ω d.horizon → ∀ i, x.poolBefore i ω (timeOf d j k ω) = 0 → x.policy.recommendation j k ω ≠ some i)
  observe := fun _ x => x.policy
  value := fun d x ω => ∑ i, ∑ j, d.weight i j*(x.matched i j ω d.horizon : ℝ)
  sense := .max
end
end WholeReference
