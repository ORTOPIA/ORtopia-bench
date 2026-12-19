import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  precedingPeriods : Nat
  upper : ℚ

abbrev Period (p : Parameter) := Fin (p.precedingPeriods+1)
abbrev Demand (p : Parameter) := {z : ℚ // 0 ≤ z ∧ z ≤ p.upper}
abbrev Path (p : Parameter) := Period p → Demand p
abbrev History {p : Parameter} (t : Period p) := Fin t.val → Demand p
abbrev Plan (p : Parameter) := (t : Period p) → History t → ℚ
abbrev Value (_ : Parameter) := ℝ

structure Input (_ : Parameter) where
  initial : ℚ
  mean : ℚ
  backorder : ℚ

def prefixOf {p : Parameter} (w : Path p) (t : Period p) : History t :=
  fun i => w ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩

-- Nonnegative series on all rational histories, including genuinely infinite
-- support. The supremum is over all finite partial sums with no cutoff.
def massSum {ι : Type} (g : ι → ℝ) : ℝ :=
  sSup {z | ∃ S : Finset ι, z = ∑ w in S, g w}

def admissible {p : Parameter} (d : Input p) (π : Plan p) : Prop :=
  (∀ t h, 0 ≤ π t h ∧ π t h ≤ p.upper) ∧
  (∀ h : History (0 : Period p), d.initial ≤ π 0 h) ∧
  ∀ (w : Path p) (s t : Period p), s.val+1 = t.val →
    π s (prefixOf w s) - (w s).val ≤ π t (prefixOf w t)

def law {p : Parameter} (d : Input p) (m : Path p → ℝ) : Prop := by
  classical exact (∀ w, 0 ≤ m w) ∧ (∀ S : Finset (Path p), (∑ w in S, m w) ≤ 1) ∧ massSum m = 1 ∧
    (∀ t, massSum (fun w => m w * ((w t).val : ℝ)) = (d.mean : ℝ)) ∧
    ∀ (s t : Period p), s.val+1 = t.val → ∀ h : History t,
      massSum (fun w => if prefixOf w t = h then m w * ((w t).val : ℝ) else 0) =
      massSum (fun w => if prefixOf w t = h then m w * ((w s).val : ℝ) else 0)

def pathCost {p : Parameter} (d : Input p) (π : Plan p) (w : Path p) : ℝ :=
  ∑ t : Period p, let x := π t (prefixOf w t)
                  ((d.backorder * max ((w t).val - x) 0 + max (x-(w t).val) 0 : ℚ) : ℝ)

-- On each positive-probability prefix the equality in law is precisely the
-- conditional martingale equation multiplied by the prefix probability.
-- It imposes no conditional restriction when the prefix has zero mass.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.upper ∧ 0 < d.backorder ∧ 0 ≤ d.initial ∧ d.initial ≤ p.upper ∧
    0 ≤ d.mean ∧ d.mean ≤ p.upper
  feasible := admissible
  observe := fun _ π => π
  value := fun d π => sSup {v | ∃ m : Path p → ℝ, law d m ∧
    v = massSum (fun w => m w * pathCost d π w)}
  sense := .min

end
end WholeReference
