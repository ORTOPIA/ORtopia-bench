import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search518
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- features, environments and response. A policy sees the chronological
-- vector of contexts and past reports, never the true coefficients.
variable {n d : ℕ}
abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Context (n d : ℕ) := Fin n → Vec d
abbrev Report (n : ℕ) := Vec n × Fin n × Bool
abbrev Rule (n d : ℕ) := List (Context n d) → List (Report n) → Measure (Vec n)
structure Market (n d : ℕ) where
  intercept : Vec n
  slope : Fin n → Vec d
  beta : Vec n
  link : ℝ → ℝ
  q : Vec n
  positive : ∀ i, 0 < q i
  mass : ∑ i, q i = 1
  lo : ℝ
  hi : ℝ
  bounds : 0 ≤ lo ∧ lo < hi
  F : Measure (ℕ → Context n d)
  exogenous : IsProbabilityMeasure F

def response (m : Market n d) (z : Context n d) (p : Vec n) (j : Fin n) :=
  m.link (m.intercept j + (∑ k, m.slope j k * z j k) + m.beta j * p j)

def posted (m : Market n d) (π : Rule n d) :=
  ∀ z h, z.length = h.length + 1 →
    IsProbabilityMeasure (π z h) ∧
    ∀ᵐ p ∂π z h, ∀ i, p i ∈ Icc m.lo m.hi

-- trajectory: integrate the current Bernoulli mark *after* the search.
-- mean=true uses r_t=p_t u_t; false uses the cash receipt p_t Y_t.
-- In both cases the actual mark remains part of the next history.
def stage (mean : Bool) (p u yes no : ℝ) :=
  if mean then u*(p*u+yes)+(1-u)*(p*u+no)
  else u*(p+yes)+(1-u)*no

def run (m : Market n d) (π : Rule n d) (z : ℕ → Context n d) (mean : Bool) :
    ℕ → List (Report n) → ℝ
  | 0, _ => 0
  | k+1, h =>
    let ctx := (List.range (h.length+1)).map z
    ∫ p, (∑ j, m.q j * stage mean (p j) (response m (z h.length) p j)
      (run m π z mean k (h ++ [(p,j,true)]))
      (run m π z mean k (h ++ [(p,j,false)]))) ∂π ctx h

def revenue (m : Market n d) (π : Rule n d) (T : ℕ) (mean : Bool) :=
  ∫ z, run m π z mean T [] ∂m.F

theorem stageBoth (p u y n : ℝ) :
    stage true p u y n = stage false p u y n := by
  simp only [stage,if_true,Bool.false_eq_true,if_false]
  ring

theorem adaptive (m : Market n d) (π : Rule n d) (z : ℕ → Context n d) (T : ℕ) :
    ∀ h, run m π z true T h = run m π z false T h := by
  induction T with
  | zero => intro h; rfl
  | succ k ih =>
    intro h
    simp only [run,ih,stageBoth]

theorem realized (m : Market n d) (π : Rule n d) (T : ℕ) :
    revenue m π T true = revenue m π T false := by
  simp only [revenue,adaptive]

-- Future prices may react to a first purchase. Replacing its observed
-- outcome by its mean or dropping one feedback branch is not part of (3).
theorem feedback : stage true 1 (1/2) 2 0 = 3/2 ∧
    stage true 1 (1/2) 2 0 ≠ stage true 1 (1/2) 0 0 ∧
    stage true 1 (1/2) 2 0 ≠ stage true 1 (1/2) 2 2 := by
  norm_num [stage]
#print axioms adaptive
#print axioms realized
#print axioms feedback
end Search518
end
