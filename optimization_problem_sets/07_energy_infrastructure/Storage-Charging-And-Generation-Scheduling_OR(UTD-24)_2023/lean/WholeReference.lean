import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- M1–M11. Project both power/mode variables to the T operating periods and
   the state to the T+1 genuine time points. The initial energy is a decision. -/
namespace WholeReference

abbrev Parameter := Nat
structure Input (T : Parameter) where
  revenue : Fin T → ℝ
  fee : Fin T → ℝ
  minP : ℝ
  maxP : ℝ
  minG : ℝ
  maxG : ℝ
  low : ℝ
  high : ℝ
  chargeFactor : ℝ
  generationFactor : ℝ
  target : Option ℝ

structure Plan (T : Parameter) where
  charge : Fin T → ℝ
  generate : Fin T → ℝ
  energy : Fin (T+1) → ℝ
  chargeMode : Fin T → Bool
  generationMode : Fin T → Bool
abbrev Value (_ : Parameter) := ℝ

private def extend {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Nat) : α :=
  if h : i < n then f ⟨i,h⟩ else default

private noncomputable def data {T : Nat} (d : Input T) : P0062.Data ℝ :=
  ⟨T, extend d.revenue, extend d.fee, d.minP, d.maxP, d.minG, d.maxG,
   d.low, d.high, d.chargeFactor, d.generationFactor, d.target⟩

private noncomputable def decision {T : Nat} (x : Plan T) : P0062.Decision ℝ :=
  ⟨extend x.charge, extend x.generate, extend x.energy, extend x.chargeMode, extend x.generationMode⟩

noncomputable def model (T : Parameter) : ModelJudge.Model (Input T) (Plan T) (Value T) where
  Raw := fun _ => Plan T
  accepts := fun _ => True
  feasible := fun d x => P0062.Reference (data d) (decision x)
  observe := fun _ x => x
  value := fun d x => P0062.reg (data d) (decision x)
  sense := .max

end WholeReference
