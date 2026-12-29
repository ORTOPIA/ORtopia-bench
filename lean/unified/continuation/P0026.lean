import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open WholeReference
open scoped BigOperators

private abbrev sampleSize : Parameter := ⟨2, 1, 1⟩

private def radius : ℝ := Real.pi / 4

private theorem radius_pos : 0 < radius := by
  unfold radius
  linarith only [Real.pi_pos]

private theorem cos_range {u : ℝ} (hl : -radius ≤ u) (hu : u ≤ radius) :
    0 < Real.cos u := by
  apply Real.cos_pos_of_mem_Ioo
  unfold radius at hl hu
  constructor <;> linarith only [hl, hu, Real.pi_pos]

private theorem half_cos_pos : 0 < Real.cos (radius / 2) := by
  apply cos_range <;> linarith only [radius_pos]

-- The open line has zero flow and an angle difference twice its active angle limit.
private def sampleData : Input sampleSize where
  fromBus := fun _ => 0
  toBus := fun _ => 1
  generatorBus := fun _ => 0
  demand := fun _ => 0
  shunt := fun _ => 0
  reference := fun _ => false
  leafLine := fun _ => some 0
  lowG := fun _ => 0
  highG := fun _ => 0
  voltage := fun _ _ => 1
  angle := fun _ high => if high then radius else -radius
  bigM := 2 * radius
  admittance := fun _ => 0
  charging := fun _ _ => 0
  tap := fun _ => 1
  rating := fun _ => 1
  fixed := fun _ => 0
  linear := fun _ => 0
  quadratic := fun _ => 0

private def samplePlan : Plan sampleSize where
  generation := fun _ => 0
  voltage := fun _ => 1
  angle := fun i => if i = 0 then 2 * radius else 0
  square := fun _ => 1
  useLine := fun _ => false
  angleDiff := fun _ => 2 * radius
  flow := fun _ _ => 0
  gatedSquare := fun _ _ => 0
  product := fun _ => 0
  trig := fun _ _ => 0
  weight := fun _ _ _ _ _ => 0
  current := fun _ => 0

private theorem sample_endpoints (i : Fin 2) :
    (0 : Fin 2) = i ∨ (1 : Fin 2) = i := by
  refine Fin.cases ?_ ?_ i
  · exact Or.inl rfl
  · intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact Or.inr rfl

private theorem sample_admitted : (model sampleSize).accepts sampleData := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ 2 * radius
    linarith only [radius_pos]
  · intro i
    refine ⟨zero_lt_one, le_rfl, ?_⟩
    intro e
    constructor
    · intro _
      exact ⟨rfl, sample_endpoints i, fun f _ => Subsingleton.elim f e⟩
    · intro _
      exact congrArg (fun k : Fin 1 => some k)
        (show (0 : Fin 1) = e from Subsingleton.elim _ _)
  · intro e
    refine ⟨one_ne_zero, ?_, ?_, ?_⟩
    · exact (show (0 : Fin 2) ≠ 1 by decide)
    · change -radius < radius
      linarith only [radius_pos]
    · intro u hl hu
      change min 0 (-radius) ≤ u at hl
      change u ≤ max 0 radius at hu
      rw [min_eq_right (neg_nonpos.mpr radius_pos.le)] at hl
      rw [max_eq_right radius_pos.le] at hu
      exact cos_range hl hu

private theorem zero_conjugate : (⟨0, -0⟩ : ℂ) = 0 :=
  congrArg (fun t : ℝ => (⟨0, t⟩ : ℂ)) (show -(0 : ℝ) = 0 from neg_zero)

private theorem corner_voltage :
    let total := ∑ _a : Bool, ∑ _b : Bool, ∑ _c : Bool, (0 : ℝ) * 1
    total + (1 - 0) * 1 ≤ 1 ∧ (1 : ℝ) ≤ total + (1 - 0) * 1 := by
  simp only [zero_mul, Finset.sum_const_zero, zero_add, sub_zero, mul_one,
    le_refl, and_true]

private theorem sample_feasible :
    (model sampleSize).feasible sampleData samplePlan := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 2 * radius = 2 * radius - 0
      exact (sub_zero _).symm
    · change -radius * 0 - (2 * radius) * (1 - 0) ≤ 2 * radius ∧
        2 * radius ≤ radius * 0 + (2 * radius) * (1 - 0)
      constructor <;> linarith only [radius_pos]
    · intro side
      change ((0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1 ^ 2 * 0 ^ 2) ∧
        ((1 : ℝ) - (1 - 0) * 1 ^ 2 ≤ 0 ∧
          (0 : ℝ) ≤ 1 - (1 - 0) * 1 ^ 2) ∧
        ((1 : ℝ) ^ 2 * 0 ≤ 0 ∧ (0 : ℝ) ≤ 1 ^ 2 * 0)
      norm_num
    · change (0 : ℂ) = (_ : ℂ) * (0 : ℂ) / (_ : ℂ) -
        (_ : ℂ) * (0 : ℂ) / (_ : ℂ)
      simp only [mul_zero, zero_div, sub_zero]
    · change (0 : ℂ) = (_ : ℂ) * (0 : ℂ) -
        (⟨0, -0⟩ : ℂ) * (_ : ℂ) / (_ : ℂ)
      simp only [zero_conjugate, mul_zero, zero_mul, zero_div, sub_zero]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change -(0 : ℝ) +
            ((Real.cos radius - Real.cos (-radius)) / (radius - (-radius))) *
              (2 * radius) ≤
          (_ : ℝ) * 0 +
            |(Real.cos radius - Real.cos (-radius)) / (radius - (-radius))| *
              (2 * radius) * (1 - 0)
        simp only [Real.cos_neg, sub_self, zero_div, zero_mul, neg_zero,
          abs_zero, mul_zero, add_zero, le_refl]
      · change (0 : ℝ) ≤ 0 - (_ : ℝ) * (2 * radius) ^ 2 +
          (_ : ℝ) * (2 * radius) ^ 2 * (1 - 0)
        simp only [sub_zero, mul_one, sub_add_cancel, le_refl]
      · intro _
        change (0 : ℝ) - Real.cos (max |(-radius)| |radius| / 2) *
            (2 * radius) ≤
          (_ : ℝ) * 0 + Real.cos (max |(-radius)| |radius| / 2) *
            (2 * radius) * (1 - 0)
        simp only [abs_neg, abs_of_pos radius_pos, max_self, mul_zero,
          zero_add, sub_zero, mul_one]
        linarith only [mul_pos half_cos_pos radius_pos]
      · intro _
        change -(0 : ℝ) + (_ : ℝ) * (2 * radius) ≤
          (_ : ℝ) * 0 + (_ : ℝ) * (2 * radius) * (1 - 0)
        simp only [neg_zero, zero_add, mul_zero, sub_zero, mul_one, le_refl]
      · intro h
        change radius ≤ 0 at h
        exact False.elim ((not_le_of_gt radius_pos) h)
      · intro h
        change 0 ≤ -radius at h
        have hf : False := by linarith only [h, radius_pos]
        exact hf.elim
      · intro sine
        change (_ : ℝ) * 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (_ : ℝ) * 0
        simp only [mul_zero, le_refl, and_true]
    · refine ⟨?_, ?_⟩
      · intro s
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b c
          exact le_rfl
        · change (∑ _a : Bool, ∑ _b : Bool, ∑ _c : Bool, (0 : ℝ)) = 0
          simp only [Finset.sum_const_zero]
        · change (if s then (0 : ℝ) else 0) =
            ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, (0 : ℝ) * (_ : ℝ)
          simp only [ite_self, zero_mul, Finset.sum_const_zero]
        · change (0 : ℝ) =
            ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, (0 : ℝ) * (_ : ℝ)
          simp only [zero_mul, Finset.sum_const_zero]
        · exact corner_voltage
        · exact corner_voltage
      · change (∑ _a : Bool, ∑ _b : Bool,
          (∑ _c : Bool, ((0 : ℝ) - 0)) * (1 * 1)) = 0
        simp only [sub_self, Finset.sum_const_zero, zero_mul]
    · refine ⟨?_, ?_⟩
      · change Real.tan (-radius) * 0 ≤ 0 ∧ (0 : ℝ) ≤ Real.tan radius * 0
        simp only [mul_zero, le_refl, and_true]
      · intro high
        change (_ : ℝ) * 0 ≤
          (_ : ℝ) * (Real.cos _ * 0 + Real.sin _ * 0) -
            (_ : ℝ) * 0 - (_ : ℝ) * 0
        simp only [mul_zero, add_zero, sub_zero, le_refl]
    · change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ (_ : ℝ) * 0
      simp only [pow_two, zero_mul, mul_zero, add_zero, le_refl]
    · change (0 : ℝ) = ((0 : ℝ) ^ 2 + 0 ^ 2) * (_ : ℝ) -
        (_ : ℝ) * 0 + 2 * ((0 : ℝ) * 0 - 0 * 0)
      simp only [pow_two, zero_mul, mul_zero, add_zero, sub_zero]
    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (_ : ℝ) * 0
      simp only [mul_zero, le_refl, and_true]
  · intro g
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
  · intro i
    refine ⟨?_, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · intro h
      exact False.elim ((show false ≠ true by decide) h)
    · change (1 : ℝ) ^ 2 ≤ 1 ∧ (1 : ℝ) ≤ (1 + 1) * 1 - 1 * 1
      norm_num
    · change (∑ g : G sampleSize,
            if sampleData.generatorBus g = i then (0 : ℂ) else 0) -
          0 - (⟨0, -0⟩ : ℂ) * (_ : ℂ) =
        (∑ e : E sampleSize,
            if sampleData.fromBus e = i then (0 : ℂ) else 0) +
        (∑ e : E sampleSize,
            if sampleData.toBus e = i then (0 : ℂ) else 0)
      simp only [ite_self, Finset.sum_const_zero, zero_conjugate,
        zero_mul, sub_zero, add_zero]

-- The submitted sine tangent uses the active radius in place of the larger bigM.
private theorem submitted_infeasible :
    ¬ (submitted sampleSize).feasible sampleData samplePlan := by
  intro hx
  have tail10 := hx.2.2.2.2.2.2.2.2.2.2
  have tail20 := tail10.2.2.2.2.2.2.2.2.2.2
  have tail30 := tail20.2.2.2.2.2.2.2.2.2.2
  have lower := (tail30.2.2.2.2.1 (0 : E sampleSize)).2
  have bad := lower (show -radius ≤ 0 from neg_nonpos.mpr radius_pos.le)
  simp [sampleData, samplePlan, abs_of_pos radius_pos] at bad
  linarith only [bad, mul_pos half_cos_pos radius_pos]

private theorem submitted_unreachable :
    ¬ PlanGraph.Reachable (submitted sampleSize) sampleData
      ((model sampleSize).observe sampleData samplePlan)
      ((model sampleSize).value sampleData samplePlan) := by
  rintro ⟨y, hy, hp, _⟩
  change y = samplePlan at hp
  exact submitted_infeasible
    ((congrArg ((submitted sampleSize).feasible sampleData) hp).mp hy)

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact PlanGraph.refOnly
    (a := WholeReference.model sampleSize) (b := submitted sampleSize)
    sampleData samplePlan sample_admitted sample_feasible
    submitted_unreachable (h sampleSize)

#print axioms verified
