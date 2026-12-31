import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Daily decisions use the strictly earlier demand prefix. In particular
there is no assumption of measurability with respect to future demand.
Only countable intersections of full-measure events are used below. -/
namespace Water489
open WholeReference MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable (d : Data) (x : Policy) (w : Path)

private def trace : ℕ → ℝ × ℕ :=
  Nat.rec (motive := fun _ => ℝ × ℕ) (d.initialWater,d.initialAge)
    (fun n s => (max (((if (act x w n).1 then 0 else s.1)+(act x w n).2)-w n) 0,
                  (if (act x w n).1 then 0 else s.2) + 1))

theorem states (n : ℕ) : trace d x w n = stock d x w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stock,← ih]
    rfl

private def limits (n : ℕ) (s : ℝ × ℕ) : Prop :=
  let a := act x w n
  let y := (if a.1 then 0 else s.1) + a.2
  0 ≤ a.2 ∧ 0 ≤ y ∧ y ≤ d.capacity ∧
    (s.2 = d.gapLimit → a.1 = true) ∧ (d.capacity < s.1 → a.1 = true)

private def day (n : ℕ) (s : ℝ × ℕ) :=
  let a := act x w n
  let y := (if a.1 then 0 else s.1) + a.2
  d.purchaseCost * a.2 + d.lostCost * max (w n-y) 0 +
    d.flushCost * (if a.1 then s.1 else 0) +
    d.health (if a.1 then 0 else (s.2:ℝ)) * min y (w n)

theorem rows (p : Parameter) :
    (submitted p).feasible d x ↔
      (∀ n, Measurable (x.action n)) ∧ ∀ n, ∀ᵐ z ∂d.paths,
         limits d x z n (stock d x z n) := by
  change ((∀ n, Measurable (x.action n)) ∧ ∀ n, ∀ᵐ z ∂d.paths,
    limits d x z n (trace d x z n)) ↔ _
  simp only [states]

private theorem shortage (y v : ℝ) : max (v-y) 0 = -min (y-v) 0 := by
  rcases le_total y v with h|h
  · rw [max_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith),min_eq_right (by linarith),neg_zero]

private theorem consumed (y v : ℝ) : min y v = y - max (y-v) 0 := by
  rcases le_total y v with h|h
  · rw [min_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [min_eq_right h,max_eq_left (by linarith)]
    ring

theorem cost (n : ℕ) : day d x w n (trace d x w n) = stage d x w n := by
  rw [states]
  unfold day stage
  dsimp only
  by_cases flush : (act x w n).1 = true <;>
    simp only [flush, if_true, if_false, Nat.cast_zero] <;>
    rw [consumed,shortage] <;> ring

theorem value (p : Parameter) : (submitted p).value d x = (model p).value d x := by
  change (∫⁻ z, ∑' n : ℕ, ENNReal.ofReal (d.discount^n * day d x z n (trace d x z n))
    ∂d.paths) = _
  simp only [cost]
  rfl
end
end Water489
#print axioms Water489.states
#print axioms Water489.rows
#print axioms Water489.cost
#print axioms Water489.value

namespace Water489
open WholeReference MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {p : Parameter} {d : Data} {x : Policy}

private theorem water (hd : valid d) (w : Path) (n : ℕ) : 0 ≤ (stock d x w n).1 := by
  cases n with
  | zero => exact hd.2.2.2.2.2.2.1
  | succ n =>
    rw [stock]
    exact le_max_right _ _

-- At the deadline retaining would exceed tomorrow's age bound. Capacity
-- similarly implies draining whenever the current volume exceeds the tank.
theorem forward (hx : (model p).feasible d x) : (submitted p).feasible d x := by
  apply (rows d x p).mpr
  refine ⟨hx.1,?_⟩
  intro n
  filter_upwards [hx.2 n,hx.2 (n+1)] with w h hn
  dsimp only at h hn
  unfold limits
  dsimp only
  obtain ⟨hw,_,hb,hc⟩ := h
  refine ⟨hb,add_nonneg ?_ hb,?_,?_,?_⟩
  · split
    · exact le_rfl
    · exact hw
  · linarith
  · intro deadline
    by_contra kept
    have ha : (stock d x w (n+1)).2 ≤ d.gapLimit := hn.2.1
    simp [stock,kept,deadline] at ha
  · intro over
    by_contra kept
    rw [if_neg kept] at hc
    linarith

-- Conversely, induction propagates the age bound almost surely.
theorem age (hd : valid d) (hx : (submitted p).feasible d x) (n : ℕ) :
    ∀ᵐ w ∂d.paths, (stock d x w n).2 ≤ d.gapLimit := by
  induction n with
  | zero =>
    filter_upwards with _
    exact hd.2.2.2.2.2.1
  | succ n ih =>
    filter_upwards [ih, ((rows d x p).mp hx).2 n] with w bound daily
    have drain := daily.2.2.2.1
    have pos : 0 < d.gapLimit := hd.2.2.2.2.1
    by_cases h : (act x w n).1 = true
    · simp [stock,h]
      exact pos
    · have neq := mt drain h
      simp only [stock,h,if_false]
      omega

theorem reverse (hd : valid d) (hx : (submitted p).feasible d x) :
    (model p).feasible d x := by
  have h := (rows d x p).mp hx
  refine ⟨h.1,?_⟩
  intro n
  filter_upwards [age hd hx n,h.2 n] with w bound daily
  dsimp only
  refine ⟨water (x := x) hd w n,bound,daily.1,?_⟩
  have cap := daily.2.2.1
  linarith

theorem equivalent : ∀ q, PlanGraph.Equivalent (model q) (submitted q) := by
  intro q
  refine ⟨rfl,?_⟩
  intro e he y v
  constructor
  · rintro ⟨z,hz,h,hv⟩
    exact ⟨z,forward hz,h,(value e z q).trans hv⟩
  · rintro ⟨z,hz,h,hv⟩
    exact ⟨z,reverse he hz,h,(value e z q).symm.trans hv⟩
end
end Water489
#print axioms Water489.forward
#print axioms Water489.age
#print axioms Water489.reverse
#print axioms Water489.equivalent

namespace Water489
open WholeReference MeasureTheory Filter Set
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {p : Parameter} {d : Data} {x : Policy}

theorem demand (hd : valid d) (n : ℕ) : ∀ᵐ w ∂d.paths, 0 ≤ w n := by
  have h := hd.2.2.2.1 {n} (fun _ => Iio 0) (fun _ _ => measurableSet_Iio)
  have noNegative : d.paths {w | w n < 0} = 0 := by
    simpa [hd.2.2.1] using h
  rw [ae_iff]
  simpa only [not_le] using noNegative

private theorem nonnegativeDay (hd : valid d) (w : Path) (n : ℕ) (hn : 0 ≤ w n)
    (buy : 0 ≤ (act x w n).2) : 0 ≤ day d x w n (stock d x w n) := by
  have stock0 := water (x := x) hd w n
  obtain ⟨_,_,_,_,_,_,_,_,cpu,cfl,clost,_,_,health,_⟩ := hd
  unfold day
  dsimp only
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg cpu buy)
    (mul_nonneg clost (le_max_right _ _))) (mul_nonneg cfl ?_))
    (mul_nonneg (health _ ?_) (le_min (add_nonneg ?_ buy) hn))
  · split
    · exact stock0
    · exact le_rfl
  · split
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · split
    · exact le_rfl
    · exact stock0

theorem nonnegative (hd : valid d) (hx : (submitted p).feasible d x) :
    ∀ᵐ w ∂d.paths, ∀ n : ℕ, 0 ≤ d.discount^n * day d x w n (trace d x w n) := by
  rw [ae_all_iff]
  intro n
  filter_upwards [demand hd n, ((rows d x p).mp hx).2 n] with w hn h
  rw [states]
  have disc : 0 ≤ d.discount := hd.2.2.2.2.2.2.2.2.2.2.2.1
  exact mul_nonneg (pow_nonneg disc n) (nonnegativeDay hd w n hn h.1)

theorem noTruncation (hd : valid d) (hx : (submitted p).feasible d x) :
    ∀ᵐ w ∂d.paths, ∀ n : ℕ,
      (ENNReal.ofReal (d.discount^n * day d x w n (trace d x w n))).toReal =
      d.discount^n * stage d x w n := by
  filter_upwards [nonnegative hd hx] with w h
  intro n
  rw [ENNReal.toReal_ofReal (h n),cost]

-- Taking the supremum after real finite sums preserves +infinity. No
-- finite first moment of demand or finiteness of the optimum is needed.
theorem fullHorizon (hd : valid d) (hx : (submitted p).feasible d x) :
    (submitted p).value d x =
      ∫⁻ w, (⨆ N : ℕ, ENNReal.ofReal
        (∑ n ∈ Finset.range N, d.discount^n * stage d x w n)) ∂d.paths := by
  change (∫⁻ z, ∑' n : ℕ, ENNReal.ofReal
    (d.discount^n * day d x z n (trace d x z n)) ∂d.paths) = _
  apply lintegral_congr_ae
  filter_upwards [nonnegative hd hx] with w h
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range N)
    (f := fun n => d.discount^n * day d x w n (trace d x w n)) (fun n _ => h n)]
  simp only [cost]

end
end Water489
#print axioms Water489.demand
#print axioms Water489.nonnegative
#print axioms Water489.noTruncation
#print axioms Water489.fullHorizon
