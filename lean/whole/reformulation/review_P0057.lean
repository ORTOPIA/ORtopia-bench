
open scoped BigOperators
namespace DispatchCurve
open WholeReference
abbrev size : Parameter := ⟨1, fun _ => 1⟩
def input : Input size where
  prevOn := false
  initialOutput := 0
  upTime := 0
  downTime := 0
  low := 1
  high := 2
  normalRamp := 1
  switchRamp := 1
  fuelLimit := 0
  length := 1
  startupCost := 0
  shutdownCost := 0
  fixedCost := fun _ => 0
  price := fun _ => 0
  breakMW := fun _ k => if k.val = 0 then 1 else 2
  breakCost := fun _ _ => 0
def x : Raw size := ⟨⟨fun _ => false, fun _ => false, fun _ => 0⟩, fun _ => 0⟩
theorem valid : (gold size).accepts input := by
  refine ⟨zero_lt_one, fun t => ⟨Nat.zero_lt_succ _, fun k => ?_⟩⟩
  have hk : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  simp [input, hk]
theorem feasible : (gold size).feasible input x := by
  constructor
  · change (∑ _ : Fin 1, (0 : ℝ)) ≤ 0
    simp
  · intro t
    have ht : t = (0 : Fin 1) := Fin.eq_zero t
    subst t

    refine ⟨le_of_eq ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl, 0, ?_, ?_⟩
    · change (∑ j : Fin 1, if j.val ≤ 0 ∧ (0 : Nat) < j.val + 0 then (0 : ℝ) else 0) = 0
      simp
    · change (∑ j : Fin 1, if j.val ≤ 0 ∧ (0 : Nat) < j.val + 0 then (0 : ℝ) else 0) ≤ 1-0
      simp
    · change (0:ℝ) - 0 ≤ 0
      simp
    · change (1:ℝ) * 0 ≤ 0
      simp
    · change (0:ℝ) ≤ 2 * 0
      simp
    · change (0:ℝ) - 0 ≤ 1*0 + 1*(1-0)
      simp
    · change (0:ℝ) - 0 ≤ 1*0 + 1*(1-0)
      simp
    · refine ⟨(0:Fin 1), -1, .inl rfl, .inl rfl, ?_, ?_⟩ <;> norm_num [input, x]
    · change (0:ℝ) = 1 * 0
      simp
end DispatchCurve

open DispatchCurve
theorem effective :
    (gold DispatchCurve.size).accepts input ∧
    (gold DispatchCurve.size).feasible input x ∧
    ¬ ∃ y, (submitted DispatchCurve.size).feasible input y := by
  refine ⟨valid,feasible,?_⟩
  rintro ⟨y,hy⟩
  have cap := hy.2.2.2.2.2.2.2.1
  change (∑ i : Fin 1, y.1.output i) ≤ 0 at cap
  rw [Fin.sum_univ_one] at cap
  have last := hy.2.2.2.2.2.2.2.2 (0 : Fin 1)
  obtain ⟨k,hk,_⟩ := last
  have hv : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  simp [input,hv] at hk
  exact (not_le.mpr zero_lt_one) (le_trans hk cap)
end
#print axioms effective
