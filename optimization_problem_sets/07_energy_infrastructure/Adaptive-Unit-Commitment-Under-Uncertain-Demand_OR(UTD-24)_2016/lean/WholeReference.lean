import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  generators : Nat
  demands : Nat
  buses : Nat
  lines : Nat
  extraPeriods : Nat
  extraVertices : Nat

abbrev Gen (p : Parameter) := Fin p.generators
abbrev Load (p : Parameter) := Fin p.demands
abbrev Period (p : Parameter) := Fin (p.extraPeriods+1)
abbrev Vertex (p : Parameter) := Fin (p.extraVertices+1)
structure Input (p : Parameter) where
  vertex : Vertex p → Load p → Period p → ℝ
  commitmentCost : Gen p → ℝ
  startupCost : Gen p → ℝ
  generationCost : Gen p → ℝ
  minPower : Gen p → ℝ
  maxPower : Gen p → ℝ
  downRamp : Gen p → ℝ
  stopRamp : Gen p → ℝ
  upRamp : Gen p → ℝ
  startRamp : Gen p → ℝ
  upTime : Gen p → Nat
  downTime : Gen p → Nat
  initialCommit : Gen p → Bool
  initialPower : Gen p → ℝ
  shiftFactor : Fin p.lines → Fin p.buses → ℝ
  genIncidence : Fin p.buses → Gen p → ℝ
  demandIncidence : Fin p.buses → Load p → ℝ
  limit : Fin p.lines → ℝ

structure Plan (p : Parameter) where
  commit : Gen p → Period p → Bool
  start : Gen p → Period p → Bool
  stop : Gen p → Period p → Bool
  intercept : Gen p → Period p → ℝ
  coefficient : Gen p → (t : Period p) → Load p → Fin (t.val+1) → ℝ
  epigraph : ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ i, 0 < d.upTime i ∧ d.upTime i ≤ p.extraPeriods+1 ∧
    0 < d.downTime i ∧ d.downTime i ≤ p.extraPeriods+1) ∧
  ∀ r (weight : Vertex p → ℝ), (∀ u, 0 ≤ weight u) → (∑ u, weight u) = 1 →
    (∀ j t, (∑ u, weight u * d.vertex u j t) = d.vertex r j t) →
    ∀ u, 0 < weight u → d.vertex u = d.vertex r

def prior {p : Parameter} {α : Type} (series : Period p → α) (initial : α) (t : Period p) : α :=
  if t.val = 0 then initial else series ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

def dispatch {p : Parameter} (d : Input p) (x : Plan p) (r : Vertex p) (i : Gen p) (t : Period p) : ℝ :=
  x.intercept i t + ∑ j, ∑ s, x.coefficient i t j s *
    d.vertex r j ⟨s.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) t.isLt⟩

def flow {p : Parameter} (d : Input p) (x : Plan p) (r : Vertex p) (l : Fin p.lines) (t : Period p) : ℝ :=
  (∑ b, ∑ i, d.shiftFactor l b * d.genIncidence b i * dispatch d x r i t) -
    ∑ b, ∑ j, d.shiftFactor l b * d.demandIncidence b j * d.vertex r j t

def commitmentOk {p : Parameter} (d : Input p) (x : Plan p) (i : Gen p) (t : Period p) : Prop :=
  bit (x.commit i t) - bit (prior (x.commit i) (d.initialCommit i) t) = bit (x.start i t) - bit (x.stop i t) ∧
  (∀ s : Period p, t ≤ s → s.val < t.val + d.upTime i → x.start i t = true → x.commit i s = true) ∧
  (∀ s : Period p, t ≤ s → s.val < t.val + d.downTime i → x.stop i t = true → x.commit i s = false)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i t, commitmentOk d x i t) ∧
  (∀ r, (∑ t, ∑ i, d.generationCost i * dispatch d x r i t) ≤ x.epigraph) ∧
  (∀ r t, (∑ i, dispatch d x r i t) = ∑ j, d.vertex r j t) ∧
  (∀ r l t, |flow d x r l t| ≤ d.limit l) ∧
  (∀ r i t, let active := bit (x.commit i t)
            let previous := bit (prior (x.commit i) (d.initialCommit i) t)
            let change := dispatch d x r i t - prior (dispatch d x r i) (d.initialPower i) t
            d.minPower i * active ≤ dispatch d x r i t ∧ dispatch d x r i t ≤ d.maxPower i * active ∧
              -d.downRamp i * active - d.stopRamp i * bit (x.stop i t) ≤ change ∧
              change ≤ d.upRamp i * previous + d.startRamp i * bit (x.start i t))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ t, ∑ i, (d.commitmentCost i * bit (x.commit i t) + d.startupCost i * bit (x.start i t))) + x.epigraph
  sense := .min

end
end WholeReference
