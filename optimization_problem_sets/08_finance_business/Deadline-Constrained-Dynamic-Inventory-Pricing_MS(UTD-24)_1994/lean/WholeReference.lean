import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Classical
-- The option space has one extra measurable atom for an absent event.
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
/- (2)–(7). The finitely many, strictly ordered, optional sale times describe
every simple counting path with at most the prescribed inventory. The hazard
identities below characterize the controlled counting process on all observed
history cylinders and permit time-varying prices between consecutive sales. -/
structure Parameter where
  inventory : Nat
structure Input (_ : Parameter) where
  horizon : ℝ
  demand : ℝ → ℝ
  nullPrice : Option ℝ
  inverse : ℝ → ℝ
structure Plan (_ : Parameter) where
  -- Finite sale history, private seed, calendar time -> demand intensity.
  rate : (k : Nat) → (Fin k → ℝ) → ℝ → ℝ → ℝ
abbrev Path (p : Parameter) := ℝ × (Fin p.inventory → Option ℝ)
structure Run (p : Parameter) where
  policy : Plan p
  law : Measure (Path p)
abbrev Value (_ : Parameter) := ℝ
private def rates {p : Parameter} (d : Input p) : Set ℝ :=
  insert 0 (d.demand '' Set.Ici 0)
private def revenue {p : Parameter} (d : Input p) (l : ℝ) : ℝ :=
  if l = 0 then 0 else l*d.inverse l
private def regular {p : Parameter} (d : Input p) : Prop :=
  0 < d.horizon ∧ (∀ q, 0 ≤ q → 0 ≤ d.demand q) ∧
  AntitoneOn d.demand (Set.Ici 0) ∧ Set.InjOn d.demand (Set.Ici 0) ∧
  (∀ q, 0 ≤ q → (d.demand q = 0 ↔ d.nullPrice = some q)) ∧
  (∀ q, 0 ≤ q → 0 < d.demand q → d.inverse (d.demand q) = q) ∧
  (match d.nullPrice with
    | none => Filter.Tendsto d.demand Filter.atTop (nhds 0) ∧
              Filter.Tendsto (fun q => q*d.demand q) Filter.atTop (nhds 0)
    | some a => 0 ≤ a ∧ Filter.Tendsto d.demand (nhdsWithin a (Set.Ici 0)) (nhds 0) ∧
                Filter.Tendsto (fun q => q*d.demand q) (nhdsWithin a (Set.Ici 0)) (nhds 0)) ∧
  ContinuousOn (revenue d) (rates d) ∧ BddAbove (revenue d '' rates d) ∧
  (∀ l ∈ rates d, ∀ m ∈ rates d, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a*l+(1-a)*m ∈ rates d ∧ a*revenue d l+(1-a)*revenue d m ≤ revenue d (a*l+(1-a)*m)) ∧
  Filter.Tendsto (revenue d) (nhdsWithin 0 (rates d)) (nhds 0) ∧
  ∃ l ∈ rates d, (∀ q ∈ rates d, revenue d q ≤ revenue d l) ∧
       ∀ q ∈ rates d, revenue d q = revenue d l → l ≤ q

private def readTime {p : Parameter} (w : Path p) (j : Nat) : Option ℝ :=
  if hj : j < p.inventory then w.2 ⟨j,hj⟩ else none
private def history {p : Parameter} (w : Path p) (k : Nat) : Fin k → ℝ :=
  fun j => (readTime w j.val).getD 0
private def lastTime (k : Nat) (h : Fin k → ℝ) : ℝ :=
  if hk : 0 < k then h ⟨k-1,Nat.sub_lt hk (by decide)⟩ else 0
private def observedPrefix {p : Parameter} (w : Path p) (k : Nat) : Prop :=
  ∀ j : Fin k, (readTime w j.val).isSome
private def pathLaw {p : Parameter} (d : Input p) (r : Run p) : Prop :=
  IsProbabilityMeasure r.law ∧
  (∀ᵐ w ∂r.law, w.1 ∈ Set.Icc 0 1 ∧ (∀ i t, w.2 i = some t → 0 < t ∧ t ≤ d.horizon) ∧
      ∀ i j t, i < j → w.2 j = some t → ∃ u, w.2 i = some u ∧ u < t) ∧
  (∀ z ∈ Set.Icc (0:ℝ) 1, (r.law {w | w.1 ≤ z}).toReal = z) ∧
  ∀ i : Fin p.inventory, ∀ H : Set ((Fin i.val → ℝ) × ℝ), MeasurableSet H →
    ∀ z ∈ Set.Icc 0 d.horizon,
    let seen := {w : Path p | observedPrefix w i.val ∧ (history w i.val,w.1) ∈ H ∧
                                lastTime i.val (history w i.val) ≤ z}
    let noSale := {w : Path p | ∀ t, w.2 i = some t → z < t}
    (r.law (seen ∩ noSale)).toReal =
      ∫ w in seen, Real.exp (-(∫ s in Set.Ioc (lastTime i.val (history w i.val)) z,
        r.policy.rate i.val (history w i.val) w.1 s ∂StieltjesFunction.id.measure)) ∂r.law

private def controls {p : Parameter} (d : Input p) (u : Plan p) : Prop :=
  ∀ k, Measurable (fun z : (Fin k → ℝ) × ℝ × ℝ => u.rate k z.1 z.2.1 z.2.2) ∧
    ∀ h : Fin k → ℝ, StrictMono h → (∀ i, 0 < h i ∧ h i ≤ d.horizon) →
     ∀ seed ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (lastTime k h) d.horizon,
       u.rate k h seed t ∈ rates d ∧ (p.inventory ≤ k → u.rate k h seed t = 0)

private def proceeds {p : Parameter} (d : Input p) (r : Run p) (w : Path p) : ℝ :=
  ∑ i : Fin p.inventory, match w.2 i with
    | none => 0
    | some t => let l := r.policy.rate i.val (history w i.val) w.1 t
                if l = 0 then 0 else d.inverse l

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := regular
  feasible := fun d r => controls d r.policy ∧ pathLaw d r ∧ Integrable (proceeds d r) r.law
  observe := fun _ r => r.policy
  value := fun d r => ∫ w, proceeds d r w ∂r.law
  sense := .max
end
end WholeReference
