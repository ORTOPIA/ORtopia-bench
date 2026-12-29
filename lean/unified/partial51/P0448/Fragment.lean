import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: graph
-- IDS: f_Rt, f_Ur, f_E, f_law, f_rho, f_Rev, f_Val, c_Xnonneg, c_mass, c_cover_terminal, c_couple, obj
-- CLAIM: 取 m=n=τ=c₁=f₁=p₁₁=1。需求为零时，原稿 f_law 对拒绝动作的同一下一状态事件同时要求概率为零和一。
-- CLAIM: 需求为一时，参考分配允许全部拒绝且收入为零，参考估值允许偏置为二、出价为零且价值为二。原稿逐方案耦合与末期覆盖排除前者，原稿质量约束与收入目标排除后者。
-- LINK: 两个输入均在公开数据域内。对任意私有提升和观察映射，只要可行提升满足下述相应原稿必要片段，即证明与实际参考模型的公开方案目标图不等价。
-- LINK: f_law 按原概率等式逐项保留，不合并重合事件。耦合片段按 c_couple 文字明确要求的逐方案等值解释；若仅将其双条件读作恒等展开，另两项反证仍独立成立。
-- LINK: 分配与估值分别使用参考模型的两个参数分支，不要求从公开的单侧方案恢复联合决定，也不假设私有提升唯一。

open scoped BigOperators
open WholeReference

noncomputable section

def p448Parameter (b : Bool) : Parameter where
  resources := 1
  classes := 1
  lastIndex := 0
  capacity := fun _ => 1
  primal := b

def p448Data (b : Bool) (k : ℤ) : Input (p448Parameter b) where
  use := fun _ _ => k
  fare := fun _ => 1
  chance := fun _ _ => 1

def p448Full (b : Bool) : State (p448Parameter b) :=
  fun _ => (1 : Fin 2)

def p448Reject (b : Bool) : Action (p448Parameter b) :=
  fun _ => false

theorem p448Accepted (b : Bool) (k : ℤ) :
    (model (p448Parameter b)).accepts (p448Data b k) := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, fun _ => Nat.zero_lt_one,
    fun _ => zero_lt_one, ?_⟩
  intro t
  refine ⟨fun _ => zero_le_one, ?_⟩
  change (∑ _j : Fin 1, (1 : ℝ)) ≤ 1
  simp [Fin.sum_univ_one]

-- 在完整的公开状态动作坐标上，将唯一的单位质量放在初始状态的拒绝动作。
def p448Allocation : Allocation (p448Parameter true) := by
  classical
  exact ⟨fun _ s a =>
    if a = p448Reject true then
      if s = p448Full true then 1 else 0
    else 0⟩

theorem p448WeightedSum (t : T (p448Parameter true))
    (w : State (p448Parameter true) → Action (p448Parameter true) → ℝ) :
    (∑ s : State (p448Parameter true), ∑ a : Action (p448Parameter true),
      w s a * p448Allocation.mass t s a) =
      w (p448Full true) (p448Reject true) := by
  classical
  simp [p448Allocation, mul_ite]

theorem p448PrimalPoint (k : ℤ) :
    PlanGraph.Reachable (model (p448Parameter true)) (p448Data true k)
      (Sum.inl p448Allocation) 0 := by
  classical
  refine ⟨Sum.inl p448Allocation, ?_, rfl, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro t s a
      by_cases ha : a = p448Reject true
      · subst a
        by_cases hs : s = p448Full true
        · subst s
          constructor
          · simp [p448Allocation]
          · intro hn
            exfalso
            apply hn
            constructor
            · intro _ i
              rfl
            · intro i j
              change (0 : ℤ) ≤ 1
              decide
        · simp [p448Allocation, hs]
      · simp [p448Allocation, ha]
    · intro t
      simpa only [one_mul] using
        (p448WeightedSum t (fun _ _ => 1))
    · intro i
      exact p448WeightedSum 0 (fun s _ => ((s i).val : ℝ))
    · intro t u h
      have hu : u.val < 1 := u.isLt
      rw [← h] at hu
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hu))
  · change (∑ t : Fin 1, ∑ s : State (p448Parameter true),
        ∑ a : Action (p448Parameter true),
          (∑ j : Fin 1, (1 : ℝ) * 1 * (if a j then 1 else 0)) *
            p448Allocation.mass t s a) = 0
    simp only [Fin.sum_univ_one]
    refine (p448WeightedSum 0 (fun _ a =>
      (1 : ℝ) * 1 * (if a (0 : Fin 1) then 1 else 0))).trans ?_
    simp [p448Reject]

-- 独立估值分支中，偏置二与零出价覆盖所有动作，包括接受动作。
def p448Valuation : Valuation (p448Parameter false) where
  offset := fun _ => 2
  bid := fun _ _ => 0

theorem p448DualPoint (k : ℤ) :
    PlanGraph.Reachable (model (p448Parameter false)) (p448Data false k)
      (Sum.inr p448Valuation) 2 := by
  refine ⟨Sum.inr p448Valuation, ?_, rfl, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro t s a _
    change (∑ j : Fin 1, (1 : ℝ) * 1 * (if a j then 1 else 0)) ≤
      (2 : ℝ) + (∑ i : Fin 1, (0 : ℝ) * ((s i).val : ℝ)) -
        (∑ u : Fin 1, if t.val + 1 = u.val then
          (2 : ℝ) + (∑ i : Fin 1, (0 : ℝ) *
            (((s i).val : ℝ) -
              ∑ j : Fin 1, (1 : ℝ) * (k : ℝ) * (if a j then 1 else 0)))
          else 0)
    have hn : t.val + 1 ≠ (0 : Fin 1).val := Nat.succ_ne_zero _
    simp only [Fin.sum_univ_one, if_neg hn, zero_mul, add_zero, sub_zero,
      one_mul]
    cases a (0 : Fin 1) <;> norm_num
  · change (2 : ℝ) + (∑ _i : Fin 1, (0 : ℝ) * ((1 : ℕ) : ℝ)) = 2
    simp

theorem p448ReferencePoint (b : Bool) (k : ℤ) :
    ∃ plan : Plan (p448Parameter b),
      PlanGraph.Reachable (model (p448Parameter b)) (p448Data b k)
        plan (if b then (0 : ℝ) else 2) := by
  cases b
  · exact ⟨Sum.inr p448Valuation, p448DualPoint k⟩
  · exact ⟨Sum.inl p448Allocation, p448PrimalPoint k⟩

-- q 给出固定时期、状态、动作下，每个整数资源向量对应的单点事件概率。
-- 仅抽取 f_law 的两个等式，甚至不需要另加概率非负性或归一化。
def p448Law (b : Bool) (d : Input (p448Parameter b)) : Prop :=
  ∃ q : T (p448Parameter b) → State (p448Parameter b) →
      Action (p448Parameter b) → (Fin 1 → ℤ) → ℝ,
    ∀ (t : T (p448Parameter b)) (s : State (p448Parameter b))
      (a : Action (p448Parameter b)),
      (t.val = 0 → ∀ i, (s i).val = (p448Parameter b).capacity i) →
      (∀ i j, d.use i j * (if a j then (1 : ℤ) else 0) ≤
        ((s i).val : ℤ)) →
      (∀ j, q t s a (fun i => ((s i).val : ℤ) - d.use i j) =
        d.chance t j * (if a j then 1 else 0)) ∧
      q t s a (fun i => ((s i).val : ℤ)) =
        1 - ∑ j, d.chance t j * (if a j then 1 else 0)

theorem p448LawImpossible (b : Bool) :
    ¬ p448Law b (p448Data b 0) := by
  rintro ⟨q, hq⟩
  obtain ⟨hj, hr⟩ := hq 0 (p448Full b) (p448Reject b)
    (by
      intro _ i
      rfl)
    (by
      intro i j
      change (0 : ℤ) * 0 ≤ 1
      decide)
  have hzero := hj (0 : Fin 1)
  change q 0 (p448Full b) (p448Reject b) (fun _ => (1 : ℤ) - 0) =
    (1 : ℝ) * 0 at hzero
  change q 0 (p448Full b) (p448Reject b) (fun _ => (1 : ℤ)) =
    1 - (∑ _j : Fin 1, (1 : ℝ) * 0) at hr
  simp only [sub_zero, mul_zero] at hzero
  simp only [Fin.sum_univ_one, mul_zero, sub_zero] at hr
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (hzero.symm.trans hr)

-- 以下片段取需求为一。唯一合格状态为一，两种二元动作均合格。
-- x false 与 x true 精确枚举原稿 X 的两个合格坐标。
def p448Rho (u : Bool) : ℝ :=
  1 * 1 * (if u then 1 else 0)

def p448Rev (x : Bool → ℝ) : ℝ :=
  p448Rho false * x false + p448Rho true * x true

def p448Val (θ w : ℝ) : ℝ :=
  θ + w * 1

-- 末期覆盖、逐方案等值和原目标。私有质量、偏置、出价全部存在量化。
def p448CoupledFragment (v : ℝ) : Prop :=
  ∃ (x : Bool → ℝ) (θ w : ℝ),
    (∀ u, p448Rho u ≤ θ + w * 1) ∧
    p448Val θ w = p448Rev x ∧
    v = p448Rev x

theorem p448CoupledLower (v : ℝ) (h : p448CoupledFragment v) :
    1 ≤ v := by
  obtain ⟨x, θ, w, hcover, heq, hv⟩ := h
  rw [hv, ← heq]
  simpa [p448Val, p448Rho] using hcover true

-- 此片段独立于耦合等式及覆盖条件，只保留非负性、单位质量与原稿唯一目标。
def p448ObjectiveFragment (v : ℝ) : Prop :=
  ∃ x : Bool → ℝ,
    (∀ u, 0 ≤ x u) ∧
    x false + x true = 1 ∧
    v = p448Rev x

theorem p448ObjectiveUpper (v : ℝ) (h : p448ObjectiveFragment v) :
    v ≤ 1 := by
  obtain ⟨x, hnonneg, hmass, hv⟩ := h
  have hbound : x true ≤ x false + x true :=
    le_add_of_nonneg_left (hnonneg false)
  rw [hmass] at hbound
  rw [hv]
  simpa [p448Rev, p448Rho] using hbound

-- 三个充分反证条件彼此独立。第一项适用于任一分支，后两项分别针对
-- 公开分配分支和公开估值分支。条件仅作用于候选模型的可行原始提升。
theorem verified :
    ∀ (b : Bool)
      (M : ModelJudge.Model (Input (p448Parameter b))
        (Plan (p448Parameter b)) (Value (p448Parameter b))),
      ((∀ y : M.Raw (p448Data b 0),
          M.feasible (p448Data b 0) y →
          p448Law b (p448Data b 0)) ∨
       (b = true ∧
        ∀ y : M.Raw (p448Data b 1),
          M.feasible (p448Data b 1) y →
          p448CoupledFragment (M.value (p448Data b 1) y)) ∨
       (b = false ∧
        ∀ y : M.Raw (p448Data b 1),
          M.feasible (p448Data b 1) y →
          p448ObjectiveFragment (M.value (p448Data b 1) y))) →
      ¬ PlanGraph.Equivalent (WholeReference.model (p448Parameter b)) M := by
  intro b M h hequiv
  have hlift : ∀ k : ℤ, ∃ y : M.Raw (p448Data b k),
      M.feasible (p448Data b k) y ∧
      M.value (p448Data b k) y = (if b then (0 : ℝ) else 2) := by
    intro k
    obtain ⟨plan, hp⟩ := p448ReferencePoint b k
    obtain ⟨y, hy, _, hv⟩ :=
      (hequiv.2 (p448Data b k) (p448Accepted b k) plan _).mp hp
    exact ⟨y, hy, hv⟩
  rcases h with hlaw | ⟨hb, hcouple⟩ | ⟨hb, hobj⟩
  · obtain ⟨y, hy, _⟩ := hlift 0
    exact p448LawImpossible b (hlaw y hy)
  · obtain ⟨y, hy, hv⟩ := hlift 1
    have hlow := p448CoupledLower _ (hcouple y hy)
    rw [hv, hb] at hlow
    norm_num at hlow
  · obtain ⟨y, hy, hv⟩ := hlift 1
    have hupp := p448ObjectiveUpper _ (hobj y hy)
    rw [hv, hb] at hupp
    norm_num at hupp

end
#check _root_.verified
#print axioms verified
