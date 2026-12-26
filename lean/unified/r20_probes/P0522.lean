import Submission
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace R20Probe
open WholeReference Classical
noncomputable section

-- This witness concerns the public R20 *operator* domain only. Its axioms
-- require a count of zero at time zero, but do not require the law of a
-- unit-rate Poisson process. The sole trajectory below has two jumps.
abbrev p : Parameter := ⟨Unit,Unit⟩
def d : Input p where
  horizon := 1
  inventory := 2
  low := 1
  high := 2
  maxRate := 1
  lowerK := 1
  upperK := 1
  minPeak := 1
  demand := fun _ x => 2-x
  poisson := fun _ t => if t < 1/3 then 0 else if t < 2/3 then 1 else 2
  cadlag := fun _ _ => True
  measurable := fun _ _ => True
  integral := fun t f => ∫ u in (0:ℝ)..t, f u
  stieltjes := fun t f n =>
    f (t/3) * (n (t/3) - n 0) + f (2*t/3) * (n t - n (t/3))
  almostSure := fun f => f ()
  expect := fun f => f ()
  benchmark := fun _ => 1

theorem legal : (model p).accepts d := by
  refine ⟨by norm_num [d],by norm_num [d],by norm_num [d],by norm_num [d],
    by norm_num [d],by norm_num [d],by norm_num [d],by norm_num [d],
    ⟨(),trivial⟩,⟨(),trivial⟩,?_,?_,?_,?_,?_,?_⟩
  · intro c x h
    dsimp [d] at h ⊢
    constructor <;> linarith
  · intro c x y _
    dsimp [d]
    constructor <;> linarith
  · intro c
    exact ⟨1,by norm_num [d]⟩
  · rintro c x y t ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,ht,ht'⟩
    dsimp [d] at hx hx' hy hy' ⊢
    refine ⟨t*x+(1-t)*y, ⟨?_,?_⟩,?_,?_⟩
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr hx),
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hy)]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr hx'),
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hy')]
    · ring
    · nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (x-y))]
  · intro; norm_num [d]
  · intro c
    refine ⟨by norm_num [d],?_⟩
    symm
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨fun _ => 1,?_⟩
      norm_num [d]
    · rintro _ ⟨f,rfl⟩
      dsimp [d]
      split
      · let g (u : ℝ) := f u * (if f u = 0 then 0 else 2 - f u)
        change (∫ u in (0:ℝ)..1, g u) ≤ 1
        by_cases h : IntervalIntegrable g MeasureTheory.volume 0 1
        · have cmp : (∫ u in (0:ℝ)..1, g u) ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
            apply intervalIntegral.integral_mono_on (by norm_num) h intervalIntegrable_const
            intro u _
            dsimp only [g]
            split <;> nlinarith [sq_nonneg (f u-1)]
          simpa using cmp
        · rw [intervalIntegral.integral_undef h]
          norm_num
      · norm_num

def x : Plan p := ⟨fun _ _ _ => 1⟩
theorem checked :
    (model p).accepts d ∧ (model p).sense = .min ∧ (submitted p).sense = .min ∧
    (model p).feasible d (x,-1) ∧ (model p).value d (x,-1) = -1 ∧
    (∀ y, (submitted p).feasible d y → 0 ≤ (submitted p).value d y) ∧ (-1:ℝ) < 0 := by
  refine ⟨legal,rfl,rfl,⟨?_,?_⟩,rfl,?_,by norm_num⟩
  · refine ⟨?_,?_,?_⟩ <;> norm_num [d,x]
  · intro c; norm_num [revenue,d,x]
  · intro y hy; exact (hy.2.2.2.2 ()).2.1.1
#print axioms checked
end
end R20Probe
