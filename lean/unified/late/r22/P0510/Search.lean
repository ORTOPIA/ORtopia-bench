import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
set_option autoImplicit false
noncomputable section
namespace Search510
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- parameters: θb=1, θg=2, cM=1, u(c)=c, aM=-1, G(-1)=1,
-- r=σ=1, R=0, pb=pg=1/2. Both efforts have nonpositive output drift.
def effort (a : ℝ) := a = 0 ∨ a = -1
def cost (a : ℝ) := -a
def score (e a : ℝ) := e*a-cost a
def enforces (e a : ℝ) := effort a ∧ ∀ b, effort b → score e b ≤ score e a

-- observations, utility, response, profit, comparison. The public payment rule
-- acts on a restricted output history, and every effort uses its own law.
variable {Ω : Type} [MeasurableSpace Ω]
abbrev Act (Ω : Type) := Ω → ℝ → ℝ
abbrev Rule := ℝ → (ℝ → ℝ) → ℝ
def observed (Y : Act Ω) (t : ℝ) (w : Ω) (s : ℝ) :=
  if 0 ≤ s ∧ s ≤ t then Y w s else 0
def wage (Y : Act Ω) (c : Rule) : Act Ω := fun w t => c t (observed Y t w)
def discounted (P : Act Ω → Measure Ω) (a f : Act Ω) :=
  ∫ w, (∫ t in Ici (0:ℝ), Real.exp (-t) * f w t) ∂P a
def util (P : Act Ω → Measure Ω) (θ : ℝ) (Y : Act Ω) (c : Rule) (a : Act Ω) :=
  discounted P a (fun w t => θ*wage Y c w t - cost (a w t))
def profit (P : Act Ω → Measure Ω) (Y : Act Ω) (c : Rule) (a : Act Ω) :=
  discounted P a (fun w t => a w t - wage Y c w t)
def legal (a : Act Ω) := ∀ w t, effort (a w t)
def nilAct : Act Ω := fun _ _ => 0
def nilRule : Rule := fun _ _ => 0

-- The sign arguments hold even for arbitrary distinct probability laws of
-- deviations. Hence no comparison silently replaces a deviator's measure.
theorem noGain (P : Act Ω → Measure Ω) (Y : Act Ω) (θ : ℝ)
    (a : Act Ω) (ha : legal a) :
    util P θ Y nilRule a ≤ util P θ Y nilRule nilAct ∧
    util P θ Y nilRule nilAct = 0 ∧ profit P Y nilRule nilAct = 0 := by
  have hu : util P θ Y nilRule nilAct = 0 := by
    simp [util,discounted,wage,nilRule,nilAct,cost]
  refine ⟨?_,hu,by simp [profit,discounted,wage,nilRule,nilAct]⟩
  rw [hu]
  apply integral_nonpos
  intro w
  apply integral_nonpos
  intro t
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  rcases ha w t with h|h <;> simp [wage,cost,nilRule,h]

theorem profitCap (P : Act Ω → Measure Ω) (Y : Act Ω) (c : Rule) (a : Act Ω)
    (ha : legal a) (hc : ∀ t x, 0 ≤ c t x) : profit P Y c a ≤ 0 := by
  apply integral_nonpos
  intro w
  apply integral_nonpos
  intro t
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  apply sub_nonpos.mpr
  exact le_trans (by rcases ha w t with h|h <;> linarith : a w t ≤ 0) (hc _ _)

-- frontierHJB exactly at critical, with linear utility and θg/θb = 2.
def H (x d c hb hg e : ℝ) :=
  (2*c-cost hg) + 2*(x-(c-cost hb)+e*(hg-hb)) + (1/2:ℝ)*d*e^2
def criticalChoice (x y : ℝ) : Prop :=
  ∃ d c hb hg e : ℝ, c ∈ Icc (0:ℝ) 1 ∧ enforces e hb ∧ enforces (2*e) hg ∧
    e ≤ 2*e ∧ y = H x d c hb hg e ∧
    ∀ c' b g e', c' ∈ Icc (0:ℝ) 1 → enforces e' b → effort g → H x d c' b g e' ≤ y

theorem zeroChosen (e a : ℝ) (he : 0 ≤ e) (ha : enforces e a) : a = 0 := by
  have hz := ha.2 0 (Or.inl rfl)
  rcases ha.1 with h|h
  · exact h
  · simp [score,h,cost] at hz
    linarith

theorem implementsZero (e : ℝ) (he : 0 ≤ e) : enforces e 0 := by
  refine ⟨Or.inl rfl,?_⟩
  rintro a (rfl|rfl) <;> simp [score,cost] <;> linarith

theorem noCriticalChoice (x y : ℝ) (hy : 2*x < y) : ¬ criticalChoice x y := by
  rintro ⟨d,c,b,g,e,hc,hb,hg,hord,hvalue,hmax⟩
  have he : 0 ≤ e := by linarith
  have hb0 := zeroChosen _ _ he hb
  have hg0 := zeroChosen _ _ (by linarith) hg
  have hh := hmax c 0 0 (2*e) hc (implementsZero _ (by linarith)) (Or.inl rfl)
  rw [hb0,hg0] at hvalue
  unfold H cost at hh hvalue
  linarith

-- geometry: strict concavity (frontierHJB meaning), endpoint values and critical.
theorem obstruction (U : ℝ → ℝ) (h0 : U 0 = 0) (h1 : U 1 = 2)
    (sc : ∀ a b t : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a ≠ b →
      t ∈ Ioo (0:ℝ) 1 → t*U a+(1-t)*U b < U (t*a+(1-t)*b))
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ¬ criticalChoice x (U x) := by
  have h := sc 1 0 x ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ one_ne_zero hx
  rw [h1,h0] at h
  simp only [mul_one,mul_zero,add_zero] at h
  exact noCriticalChoice _ _ (by linarith)

#print axioms noGain
#print axioms profitCap
#print axioms obstruction
end Search510
end
