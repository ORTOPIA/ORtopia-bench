import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- M1–M8 on real controls and complex matrices represented by pairs of reals.
   The auxiliary evolution, loss and risk variables are existential. Only the
   control schedule is the observable plan. -/
namespace WholeReference

/- Choose the unique nonnegative real square root when it exists. The
   fallback agrees with the convention for a negative radicand. -/
private noncomputable def nonnegativeRoot (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0

structure Parameter where
  dim : Nat
  channels : Nat
  scenarios : Nat
  steps : Nat

structure Input (p : Parameter) where
  drift : Audit56.Mat ℝ p.dim
  channel : Fin p.channels → Audit56.Mat ℝ p.dim
  initial : Audit56.Mat ℝ p.dim
  target : Audit56.Mat ℝ p.dim
  driftNoise : Fin p.scenarios → Fin p.steps → ℝ
  noise : Fin p.scenarios → Fin p.channels → Fin p.steps → ℝ
  probability : Fin p.scenarios → ℝ
  dt : ℝ
  tail : ℝ
  weight : ℝ
  penalty : ℝ

abbrev Plan (p : Parameter) := Fin p.channels → Fin p.steps → ℝ
abbrev Value (_ : Parameter) := ℝ

private noncomputable def extend {n : Nat} (f : Fin n → ℝ) (i : Nat) : ℝ :=
  if h : i < n then f ⟨i,h⟩ else 0

private noncomputable def data {p : Parameter} (d : Input p) : Audit56.Data ℝ p.dim p.channels p.scenarios :=
  ⟨d.drift, d.channel, d.initial, d.target, fun s => extend (d.driftNoise s),
   fun s j => extend (d.noise s j), d.probability, d.dt, d.tail, d.weight, d.penalty, (p.dim : ℝ)⟩

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Audit56.Point ℝ p.dim p.channels p.scenarios
  accepts := fun d => 0 < p.dim ∧ 0 < d.dt ∧ (∀ s, 0 ≤ d.probability s) ∧
    Audit56.sum p.scenarios d.probability = 1 ∧ 0 < d.tail ∧ d.tail ≤ 1 ∧
    0 ≤ d.weight ∧ d.weight ≤ 1 ∧ 0 ≤ d.penalty
  feasible := fun d => Audit56.reference p.steps nonnegativeRoot (data d)
  observe := fun _ x j k => x.u j k.val
  value := fun d => Audit56.refCost p.steps (data d)
  sense := .min

end WholeReference
