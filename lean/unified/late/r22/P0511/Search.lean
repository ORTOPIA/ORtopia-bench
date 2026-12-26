import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search511
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- data, paths, actions. true = up, false = down. The public history
-- determines the machine state by the parity of the realized jump count.
variable {Ω : Type} [MeasurableSpace Ω]
abbrev Act (Ω : Type) := Ω → ℝ → Bool
structure Machine (Ω : Type) where
  r : ℝ
  R : ℝ
  μ : Bool → Bool → ℝ
  cost : Bool → ℝ
  N : Ω → ℝ → ℕ
  marked : Ω → Set ℝ
  disc : 0 < r
  revenue : 0 < R
  origin : ∀ w, N w 0 = 0
  jump : ∀ w t, t ∈ marked w → 0 < t
  rates : 0 < μ true true ∧ μ true true < μ true false ∧
          0 < μ false false ∧ μ false false < μ false true
  nonneg : ∀ i, 0 ≤ cost i
def state (d : Machine Ω) (i : Bool) (w : Ω) (t : ℝ) :=
  if d.N w t % 2 = 0 then i else !i
def outside (d : Machine Ω) (i : Bool) :=
  d.R/d.r * ((if i then d.r else 0)+d.μ false false) /
    (d.r+d.μ true false+d.μ false false)

-- controls, payments, stop. none represents infinity, M includes payment atoms.
structure Contract (Ω : Type) where
  D : Ω → Option ℝ
  q : Ω → ℝ → ℝ
  M : Ω → Measure ℝ
def ledger (c : Contract Ω) (w : Ω) (t : ℝ) := c.M w (Ico 0 t)
def instant (c : Contract Ω) (w : Ω) (t : ℝ) := c.M w {t}
def stop (d : Machine Ω) (c : Contract Ω) (w : Ω) : Option ℝ :=
  let ends := {s | c.D w = some s ∨ s ∈ d.marked w}
  if ends.Nonempty then some (sInf ends) else none
def active (u : Option ℝ) : Set ℝ :=
  match u with
  | none => Ici 0
  | some t => Icc 0 t
def paid (d : Machine Ω) (c : Contract Ω) (w : Ω) :=
  ∫ t in active (stop d c w), Real.exp (-d.r*t) ∂c.M w
def kept (d : Machine Ω) (i : Bool) (c : Contract Ω) (a : Act Ω) (w : Ω) :=
  ∫ t in active (stop d c w), Real.exp (-d.r*t) *
    (if a w t then 0 else d.cost (state d i w t))
def net (d : Machine Ω) (i : Bool) (c : Contract Ω) (w : Ω) :=
  ∫ t in active (stop d c w), Real.exp (-d.r*t) *
    ((if state d i w t then d.R else 0) - d.cost (state d i w t))
def terminal (d : Machine Ω) (i : Bool) (c : Contract Ω) (w : Ω) :=
  match stop d c w with
  | none => 0
  | some t => Real.exp (-d.r*t) * outside d (state d i w t)
abbrev Laws (Ω : Type) [MeasurableSpace Ω] :=
  Bool → Act Ω → Contract Ω → Measure Ω
def agent (d : Machine Ω) (P : Laws Ω) (i : Bool) (c : Contract Ω) (a : Act Ω) :=
  ∫ w, paid d c w + kept d i c a w ∂P i a c
def profit (d : Machine Ω) (P : Laws Ω) (i : Bool) (c : Contract Ω) (a : Act Ω) :=
  ∫ w, net d i c w - paid d c w + terminal d i c w ∂P i a c

-- An immediate deterministic termination requires neither a jump nor a
-- decision about how a hypothetical mark before time zero would be drawn.
def now (Ω : Type) : Contract Ω := ⟨fun _ => some 0,fun _ _ => 1,fun _ => 0⟩
def full : Act Ω := fun _ _ => true

theorem stopsNow (d : Machine Ω) (w : Ω) : stop d (now Ω) w = some 0 := by
  let E : Set ℝ := {s | (now Ω).D w = some s ∨ s ∈ d.marked w}
  have he : IsLeast E 0 := by
    constructor
    · exact Or.inl rfl
    · intro s hs
      rcases hs with hs|hs
      · have ht : (0:ℝ) = s := Option.some.inj hs
        exact ht.le
      · exact (d.jump w s hs).le
  change (if E.Nonempty then some (sInf E) else none) = some 0
  rw [if_pos (show E.Nonempty from ⟨0,he.1⟩), he.csInf_eq]

theorem immediate (d : Machine Ω) (P : Laws Ω) (i : Bool) (a : Act Ω) :
    agent d P i (now Ω) a = 0 := by
  simp only [agent,paid,kept,stopsNow,active]
  simp [now]

theorem globalIC (d : Machine Ω) (P : Laws Ω) :
    ∀ i a, agent d P i (now Ω) a ≤ agent d P i (now Ω) full := by
  intro i a
  rw [immediate,immediate]

theorem settlement (d : Machine Ω) (P : Laws Ω) (i : Bool) (a : Act Ω)
    (hp : IsProbabilityMeasure (P i a (now Ω))) :
    profit d P i (now Ω) a = outside d i := by
  letI := hp
  have hs : ∀ w, net d i (now Ω) w - paid d (now Ω) w +
      terminal d i (now Ω) w = outside d i := by
    intro w
    simp only [net,paid,terminal,stopsNow,active]
    simp [state,d.origin,now]
  simp [profit,hs]

-- mark, threshold, localIC. Under q=1 and W₀₋=0, the average mark
-- is zero for every H. This includes either convention for θ₀₋.
def gain (q W H : ℝ) := (1-q)*H-q*W
def localIC (d : Machine Ω) (up : Bool) (q W H : ℝ) :=
  if up then d.cost true/(d.μ true false-d.μ true true) ≤ -gain q W H
  else d.cost false/(d.μ false true-d.μ false false) ≤ gain q W H
theorem noLocalAtZero (d : Machine Ω) (P : Laws Ω)
    (hc : ∀ i, 0 < d.cost i) (i before : Bool) (H : ℝ) :
    ¬ localIC d before 1 (agent d P i (now Ω) full) H := by
  have u := div_pos (hc true) (sub_pos.mpr d.rates.2.1)
  have v := div_pos (hc false) (sub_pos.mpr d.rates.2.2.2)
  cases before <;> simp [localIC,gain,immediate] <;> linarith
#print axioms stopsNow
#print axioms globalIC
#print axioms settlement
#print axioms noLocalAtZero
end Search511
end
