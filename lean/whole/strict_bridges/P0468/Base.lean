import Parameterized
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
open LearningQueues
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
namespace Exact468
def q468_network : LearningQueues.Parameter := ⟨2, 5⟩

def q468_route (u v : ℝ) : LearningQueues.Flow q468_network :=
  fun i j =>
    let w := if i.val = 0 then u else v
    if j.val = 0 then w else 1 - w

def q468_catalogue :
    LearningQueues.A q468_network → LearningQueues.Flow q468_network :=
  fun a =>
    match a.val with
    | 0 => q468_route 1 0
    | 1 => q468_route 0 1
    | 2 => q468_route 0 (1 / 2)
    | 3 => q468_route (1 / 2) 0
    | 4 => q468_route 1 (1 / 2)
    | _ => q468_route (1 / 2) 1

def q468_theta : LearningQueues.Flow q468_network :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then 1 / 8 else 3 / 8
    else
      if j.val = 0 then 7 / 8 else 2 / 8

def q468_data : LearningQueues.Input q468_network where
  algo := .ucb
  arrival := fun _ => 1
  service := fun _ => 2
  epsilon := 1 / 2
  alpha := 1000
  beta := 2
  hzero := 8
  trueMean := q468_theta
  basic := q468_catalogue
  tie := fun _ _ s => if h : s.Nonempty then s.min' h else 0

def q468_diagonal : LearningQueues.Flow q468_network :=
  fun i j => if i = j then 1 else 0

def q468_opposite : LearningQueues.Flow q468_network :=
  fun i j => if i = j then 0 else 1

theorem q468_opposite_valid :
    LearningQueues.validFlow q468_data q468_data.epsilon q468_opposite := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold q468_opposite
    split <;> norm_num
  · change ∀ i : Fin 2, (∑ j : Fin 2, q468_opposite i j) = 1
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, q468_opposite, Fin.ext_iff]
  · change ∀ j : Fin 2, (∑ i : Fin 2, q468_opposite i j) ≤
      (2 : ℝ) - 1 / 2
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_two, q468_opposite, Fin.ext_iff]

theorem q468_diagonal_value :
    LearningQueues.rewardRate q468_data q468_diagonal = 3 / 8 := by
  change (∑ i : Fin 2, ∑ j : Fin 2,
    q468_theta i j * q468_diagonal i j) = (3 : ℝ) / 8
  norm_num [Fin.sum_univ_two, q468_theta, q468_diagonal, Fin.ext_iff]

theorem q468_opposite_value :
    LearningQueues.rewardRate q468_data q468_opposite = 10 / 8 := by
  change (∑ i : Fin 2, ∑ j : Fin 2,
    q468_theta i j * q468_opposite i j) = (10 : ℝ) / 8
  norm_num [Fin.sum_univ_two, q468_theta, q468_opposite, Fin.ext_iff]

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


abbrev C := Fin 2
abbrev F := C → C → ℝ
abbrev d := q468_data
abbrev route := q468_route
abbrev cat := q468_catalogue

lemma fext {x y : F} (a : x 0 0 = y 0 0) (b : x 0 1 = y 0 1)
    (c : x 1 0 = y 1 0) (e : x 1 1 = y 1 1) : x = y := by
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma shape {x : F} {m : ℝ} (h : validFlow d m x) :
  (0 ≤ x 0 0 ∧ 0 ≤ x 0 1 ∧ 0 ≤ x 1 0 ∧ 0 ≤ x 1 1) ∧
  (x 0 0 + x 0 1 = 1 ∧ x 1 0 + x 1 1 = 1) ∧
  (x 0 0 + x 1 0 ≤ 2 - m ∧ x 0 1 + x 1 1 ≤ 2 - m) := by
  have ha : ∀ i : C, ∑ j : C, x i j = 1 := h.2.1
  have hb : ∀ j : C, ∑ i : C, x i j ≤ 2 - m := h.2.2
  simp only [C,Fin.sum_univ_two] at ha hb
  exact ⟨⟨h.1 (0:C) (0:C),h.1 (0:C) (1:C),h.1 (1:C) (0:C),h.1 (1:C) (1:C)⟩,⟨ha 0,ha 1⟩,hb 0,hb 1⟩

lemma polygon (a b m : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
  (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : m ≤ a+b) (hs' : a+b ≤ 2-m) :
  validFlow d m (route a b) := by
  constructor
  · change ∀ i j : Fin 2, 0 ≤ route a b i j
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [route,q468_route] <;> linarith
  constructor
  · change ∀ i : Fin 2, (∑ j : Fin 2, route a b i j) = 1
    intro i
    fin_cases i <;> norm_num [route,q468_route,Fin.sum_univ_two]
  · change ∀ j : Fin 2, (∑ i : Fin 2, route a b i j) ≤ 2-m
    intro j
    fin_cases j <;> norm_num [route,q468_route,Fin.sum_univ_two] <;> linarith

lemma catalogueValid (a : Fin 6) : validFlow d d.epsilon (cat a) := by
  fin_cases a <;> apply polygon <;> norm_num [d,q468_data]

lemma extreme {x : F} {m : ℝ} (h : validFlow d m x)
    (hk : ((x 0 0 = 0 ∨ x 0 0 = 1) ∧ (x 1 0 = 0 ∨ x 1 0 = 1)) ∨
          (((x 0 0 = 0 ∨ x 0 0 = 1) ∨ (x 1 0 = 0 ∨ x 1 0 = 1)) ∧
          (x 0 0+x 1 0 = m ∨ x 0 0+x 1 0 = 2-m))) : vertex d m x := by
  refine ⟨h,?_⟩
  intro y z hy hz hj
  have hy' := shape hy
  have hz' := shape hz
  have h0 := hj (0:C) (0:C)
  have h1 := hj (1:C) (0:C)
  rcases hk with ⟨h|h,g|g⟩ | ⟨(h|h)|(h|h),g|g⟩ <;>
    apply fext <;> linarith

lemma catalogueExtreme (a : Fin 6) : vertex d d.epsilon (cat a) := by
  apply extreme (catalogueValid a)
  fin_cases a <;> norm_num [d,q468_data,cat,q468_catalogue,q468_route]
end Exact468
#print axioms Exact468.catalogueExtreme
#print axioms Exact468.tuned
