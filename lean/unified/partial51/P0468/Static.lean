import Conditional
import Mathlib.Tactic.Positivity

namespace Static468
open LearningQueues
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

/-- Every valid flow loses exactly these two nonnegative terms relative
    to the antidiagonal optimum. Capacities need only hold for feasibility. -/
theorem gapFormula (x : Flow q468_network) (h : validFlow q468_data q468_data.epsilon x) :
    rewardRate q468_data x = 10/8 - (2/8)*x (0:Fin 2) (0:Fin 2)
      - (5/8)*x (1:Fin 2) (1:Fin 2) := by
  have h0 : (∑ j : Fin 2, x (0:Fin 2) j) = 1 := h.2.1 (0:Fin 2)
  have h1 : (∑ j : Fin 2, x (1:Fin 2) j) = 1 := h.2.1 (1:Fin 2)
  change (∑ i : Fin 2, ∑ j : Fin 2, q468_theta i j * x i j) = _
  norm_num [Fin.sum_univ_two,q468_theta] at h0 h1 ⊢
  linarith

theorem optimal (x : Flow q468_network) (h : validFlow q468_data q468_data.epsilon x) :
    rewardRate q468_data x ≤ rewardRate q468_data q468_opposite := by
  rw [gapFormula x h,q468_opposite_value]
  linarith [h.1 (0:Fin 2) (0:Fin 2),h.1 (1:Fin 2) (1:Fin 2)]

theorem unique (x : Flow q468_network) (h : validFlow q468_data q468_data.epsilon x)
    (ho : ∀ y, validFlow q468_data q468_data.epsilon y →
      rewardRate q468_data y ≤ rewardRate q468_data x) : x = q468_opposite := by
  have he := ho _ q468_opposite_valid
  rw [q468_opposite_value,gapFormula x h] at he
  have hh0 := h.1 (0:Fin 2) (0:Fin 2)
  have hh1 := h.1 (1:Fin 2) (1:Fin 2)
  have h0 : (∑ j : Fin 2, x (0:Fin 2) j) = 1 := h.2.1 (0:Fin 2)
  have h1 : (∑ j : Fin 2, x (1:Fin 2) j) = 1 := h.2.1 (1:Fin 2)
  rw [Fin.sum_univ_two] at h0 h1
  funext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> norm_num [q468_opposite,Fin.ext_iff] <;> linarith

/-- All six actions and both service loads, without rounding. -/
theorem loads (a : A q468_network) (j : I q468_network) :
    (∑ i, q468_data.basic a i j) = 1/2 ∨
    (∑ i, q468_data.basic a i j) = 1 ∨
    (∑ i, q468_data.basic a i j) = 3/2 := by
  change Fin 6 at a
  change Fin 2 at j
  change (∑ i : Fin 2, q468_catalogue a i j) = 1/2 ∨
    (∑ i : Fin 2, q468_catalogue a i j) = 1 ∨ (∑ i : Fin 2, q468_catalogue a i j) = 3/2
  simp only [Fin.sum_univ_two]
  fin_cases a <;> fin_cases j <;> norm_num [q468_catalogue,q468_route]

theorem alphaBound (l : ℝ) (hl : l = 1/2 ∨ l = 1 ∨ l = 3/2) :
    0 < l/2 ∧ l/2 < 1 ∧
    (3*(l+2)*Real.log (l/2) - 2*Real.sqrt ((2-l)^2 + 9*l*2*(Real.log (l/2))^2)) /
      (2*(2-l)^2*Real.log (l/2)) ≤ 1000 := by
  have hpos : 0 < l/2 := by rcases hl with h|h|h <;> linarith
  have hr : l/2 < 1 := by rcases hl with h|h|h <;> linarith
  have hn := Real.log_le_sub_one_of_pos hpos
  have hd : 2*(2-l)^2*Real.log (l/2) < 0 := by
    have hp : 0 < 2-l := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hpos hr)
  have hh : Real.log (l/2) ≤ -(1/4:ℝ) := by rcases hl with h|h|h <;> linarith
  have hb : (1/4:ℝ)^2 ≤ (Real.log (l/2))^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -(1/4:ℝ)-Real.log (l/2) by linarith)
      (show 0 ≤ (1/4:ℝ)-Real.log (l/2) by linarith)]
  have hs : Real.sqrt ((2-l)^2 + 9*l*2*(Real.log (l/2))^2) ≤ -10*Real.log (l/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith,?_⟩
    rcases hl with h|h|h <;> rw [h] at hb ⊢ <;> nlinarith only [hb]
  refine ⟨hpos,hr,(div_le_iff_of_neg hd).mpr ?_⟩
  rcases hl with h|h|h <;> rw [h] at hs hh ⊢ <;> linarith only [hs,hh]

theorem tuned : tuning q468_data := by
  refine ⟨by norm_num [q468_data],by norm_num [q468_data],by norm_num [q468_data],?_⟩
  intro a
  constructor
  · intro i j
    change Fin 6 at a
    change Fin 2 at i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [q468_data,q468_catalogue,q468_route]
  · intro j
    exact alphaBound _ (loads a j)

end
end Static468
#print axioms Static468.gapFormula
#print axioms Static468.optimal
#print axioms Static468.unique
#print axioms Static468.loads
#print axioms Static468.alphaBound
#print axioms Static468.tuned
