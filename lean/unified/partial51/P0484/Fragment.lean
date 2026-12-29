import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: contradiction
-- IDS: horizon, tree, depth, levels, prob, rootstate, assign, pos, insert, wlen, seg, times, pred, price, base, J
-- CLAIM: 原稿对全部节点施加的概率守恒与有限层树及根概率为一矛盾，任意时域均无解。
-- CLAIM: 另取两个公开合法实例，均为单车单座、单节点、空余线，接送序位为 (1,2)，参考目标分别为 2 和 1。
-- LINK: prob 的最后一个等式按其原作用域包含叶节点，不补加非叶条件。允许隐藏节点、深度、子集及概率任意选取，仍推出矛盾。
-- LINK: 第二个实例的上车地点就是实际起点，作业延误为零。由原稿的插入及路段公式推出首段为零，与 times 的严格正性独立冲突。
-- LINK: 两个实例均在公开参考输入域内。对所有在可行提升中落实上述任一必要片段的模型排除图等价，不以提交模型的 accepts 代替可行性。
-- LINK: 未补写旧乘客的地点映射，也未把印刷附录的诊断矩阵当作核准预测。见证不含旧乘客。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1200000

abbrev p484Par : Parameter := ⟨0, 1, 1, 0⟩

def p484Start : Anchor p484Par :=
  ⟨(0, 0), ∅, []⟩

def p484Drive (x y : Point) : ℝ :=
  if x = y then 0 else 1

-- 实际起点为 (0,0)，来电起终点分别为 (t,0)、(t,1)。
-- 行驶时间取离散距离，所有作业延误为零，旧路线为空。
def p484Data (t : ℝ) : Input p484Par where
  parent := fun _ => none
  depth := fun _ => 0
  issue := fun _ => 0
  probability := fun _ => 1
  request := fun _ => 0
  location := fun _ _ b => if b then (t, 0) else (t, 1)
  capacity := fun _ => 1
  initial := fun _ => p484Start
  oldStops := fun _ => []
  oldClock := fun _ _ => 0
  oldLoad := fun _ _ => 0
  travel := fun _ _ _ _ x y => p484Drive x y
  service := fun _ _ _ _ _ => 0
  motion := fun _ _ _ _ x y r =>
    (x.1 + (y.1 - x.1) * r, x.2 + (y.2 - x.2) * r)

def p484Lift : Decision p484Par :=
  ⟨⟨fun _ => 0, fun _ => 1, fun _ => 2⟩,
    fun _ _ => p484Start,
    fun _ _ => [(0, true), (0, false)]⟩

theorem p484Accepted (t : ℝ) :
    (model p484Par).accepts (p484Data t) := by
  change domain (p484Data t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro h
    refine ⟨Nat.le_refl 0, zero_le_one, ?_, ?_, ?_⟩
    · intro hn
      have hh : h = 0 := @Subsingleton.elim (Fin 1) _ _ _
      exact (hn hh).elim
    · intro hn
      exact (Nat.lt_irrefl 0 hn).elim
    · change ([(p484Data t).request h] : List (Person p484Par)).Nodup
      simp
  · intro h v z i pos dest
    by_cases he : pos = dest <;>
      norm_num [p484Data, p484Drive, he]
  · intro h v z i s
    exact le_rfl
  · intro h a ha
    change (none : Option (H p484Par)) = some a at ha
    cases ha
  · intro v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [p484Data, p484Start, legal]
    · intro k
      exact Nat.zero_le _
    · rfl
    · intro k
      exact Fin.elim0 k
    · intro l b
      simp [p484Data, p484Start]
  · intro v w l hvw
    have hv : v = w := @Subsingleton.elim (Fin 1) _ _ _
    exact (hvw hv).elim
  · intro h v
    simp [p484Data, p484Start]

theorem p484Feasible (t : ℝ) :
    (model p484Par).feasible (p484Data t) p484Lift := by
  refine ⟨?_, ?_⟩
  · intro h v
    have hv : v = 0 := @Subsingleton.elim (Fin 1) _ _ _
    subst v
    norm_num [states, p484Data, p484Lift, p484Start, inserted,
      legal, afterStop]
  · intro h k _
    exact ⟨rfl, rfl, rfl⟩

theorem p484Baseline (t : ℝ) :
    baseline (p484Data t) = 0 := by
  unfold baseline
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro i _
  exact Fin.elim0 i

theorem p484SingleSum (f : Fin 1 → ℝ) :
    (∑ i, f i) = f 0 := by
  refine Finset.sum_eq_single 0 ?_ ?_
  · intro i _ hi
    exact (hi (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem p484Value (t : ℝ) :
    (model p484Par).value (p484Data t) p484Lift =
      p484Drive (0, 0) (t, 0) + 1 := by
  have hsecond : p484Drive (t, 0) (t, 1) = 1 := by
    unfold p484Drive
    apply if_neg
    intro he
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Prod.snd he)
  change (∑ h : Fin 1, (p484Data t).probability h *
    (cost (p484Data t) p484Lift h - baseline (p484Data t))) =
      p484Drive (0, 0) (t, 0) + 1
  rw [p484SingleSum, p484Baseline, sub_zero]
  unfold cost
  rw [p484SingleSum]
  norm_num [p484Data, p484Lift, p484Start, charge, afterStop, hsecond]

theorem p484ReachTwo :
    PlanGraph.Reachable (model p484Par) (p484Data 1)
      p484Lift.toPlan 2 := by
  refine ⟨p484Lift, p484Feasible 1, rfl, ?_⟩
  rw [p484Value]
  have hne : ((0, 0) : Point) ≠ (1, 0) := by
    intro he
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Prod.fst he)
  norm_num [p484Drive, hne]

theorem p484ReachOne :
    PlanGraph.Reachable (model p484Par) (p484Data 0)
      p484Lift.toPlan 1 := by
  refine ⟨p484Lift, p484Feasible 0, rfl, ?_⟩
  rw [p484Value]
  norm_num [p484Drive]

-- 原稿 tree、depth、levels、prob 的必要片段。
-- last 为 N-1。有限非空节点集可重新编号为 Fin (m+1)。
-- 不固定其大小或编号，也不要求隐含概率预先等于参考概率。
-- 仅保留子节点深度、末层无子节点、根概率与全节点守恒。
def p484ProbabilityFragment (last : ℕ) : Prop :=
  ∃ (m : ℕ) (root : Fin (m + 1))
    (depth : Fin (m + 1) → ℕ)
    (children : Fin (m + 1) → Finset (Fin (m + 1)))
    (mass : Fin (m + 1) → ℝ),
    depth root = 0 ∧
    (∀ n c, c ∈ children n → depth c = depth n + 1) ∧
    (∀ n, depth n = last → children n = ∅) ∧
    mass root = 1 ∧
    ∀ n, (∑ c in children n, mass c) = mass n

theorem p484ProbabilityImpossible (last : ℕ) :
    ¬ p484ProbabilityFragment last := by
  rintro ⟨m, root, depth, children, mass, hd, hstep, hleaf, hm, hsum⟩
  have vanish :
      ∀ r : ℕ, ∀ n : Fin (m + 1), depth n + r = last → mass n = 0 := by
    intro r
    induction r with
    | zero =>
      intro n hn
      rw [← hsum n, hleaf n hn, Finset.sum_empty]
    | succ r ih =>
      intro n hn
      rw [← hsum n]
      apply Finset.sum_eq_zero
      intro c hc
      apply ih c
      rw [hstep n c hc, Nat.add_assoc, Nat.add_comm 1 r]
      exact hn
  have hz : mass root = 0 :=
    vanish last root (by rw [hd, Nat.zero_add])
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (hm.symm.trans hz)

-- 第二条独立检验不使用 prob。
-- 单车时 assign 强制 a=1。保留内部序位、余线、下发路线、
-- 首站身份和标志、位置以及首段时间作为存在量。
-- 插入式直接采用原稿的三个左闭右开切片。
-- 此处两类作业延误均固定为零，seg 的作业项即参考的 service。
def p484FirstLegFragment (q : Plan p484Par) : Prop :=
  ∃ (a i j : ℕ) (x : Point)
    (R S : List (Stop p484Par)) (l : Person p484Par)
    (b : Bool) (rest : List (Stop p484Par))
    (dest : Point) (gamma : ℝ),
    a = 1 ∧
    i = q.pickRank 0 ∧
    j = q.dropRank 0 ∧
    x = ((p484Data 0).initial (q.vehicle 0)).position ∧
    R = ((p484Data 0).initial (q.vehicle 0)).pending ∧
    S = (if a = 1 then
      R.take (i - 1) ++ [((p484Data 0).request 0, true)] ++
      (R.drop (i - 1)).take ((j - 2) - (i - 1)) ++
      [((p484Data 0).request 0, false)] ++ R.drop (j - 2)
      else R) ∧
    S = (l, b) :: rest ∧
    dest = (p484Data 0).location 0 l b ∧
    gamma =
      (p484Data 0).travel 0 (q.vehicle 0) ⟨x, ∅, S⟩ 1 x dest +
      (p484Data 0).service 0 (q.vehicle 0) ⟨x, ∅, S⟩ 1 (l, b) ∧
    0 < gamma

theorem p484FirstLegImpossible :
    ¬ p484FirstLegFragment p484Lift.toPlan := by
  rintro ⟨a, i, j, x, R, S, l, b, rest, dest, gamma,
    ha, hi, hj, hx, hR, hS, hhead, hd, hg, hp⟩
  rw [ha, hi, hj, hR] at hS
  rw [hS] at hhead
  change ([(0, true), (0, false)] : List (Stop p484Par)) =
    (l, b) :: rest at hhead
  have hb : true = b :=
    congrArg Prod.snd (List.cons.inj hhead).1
  rw [hg, hx, hd, ← hb] at hp
  simp [p484Data, p484Start, p484Drive] at hp

-- 两个条件分别约束提交模型的实际可行提升。
-- 第一项允许任意隐藏树，第二项只要求同一公开计划所诱导的首段。
-- 任一片段都足以排除整个公开计划与目标值联合图的等价性。
theorem verified :
    (∀ last : ℕ, ¬ p484ProbabilityFragment last) ∧
    ((model p484Par).accepts (p484Data 1) ∧
      PlanGraph.Reachable (model p484Par) (p484Data 1)
        p484Lift.toPlan 2) ∧
    ((model p484Par).accepts (p484Data 0) ∧
      PlanGraph.Reachable (model p484Par) (p484Data 0)
        p484Lift.toPlan 1) ∧
    ∀ m : ModelJudge.Model (Input p484Par) (Plan p484Par) (Value p484Par),
      ((∀ y : m.Raw (p484Data 1),
          m.feasible (p484Data 1) y →
          p484ProbabilityFragment p484Par.extraDepth) ∨
       (∀ y : m.Raw (p484Data 0),
          m.feasible (p484Data 0) y →
          p484FirstLegFragment (m.observe (p484Data 0) y))) →
      ¬ PlanGraph.Equivalent (model p484Par) m := by
  refine ⟨p484ProbabilityImpossible,
    ⟨p484Accepted 1, p484ReachTwo⟩,
    ⟨p484Accepted 0, p484ReachOne⟩, ?_⟩
  intro m hfrag heq
  rcases hfrag with hprob | hleg
  · obtain ⟨y, hy, _, _⟩ :=
      (heq.2 (p484Data 1) (p484Accepted 1) p484Lift.toPlan 2).mp
        p484ReachTwo
    exact p484ProbabilityImpossible p484Par.extraDepth (hprob y hy)
  · obtain ⟨y, hy, hplan, _⟩ :=
      (heq.2 (p484Data 0) (p484Accepted 0) p484Lift.toPlan 1).mp
        p484ReachOne
    have hf := hleg y hy
    rw [hplan] at hf
    exact p484FirstLegImpossible hf

end
#check _root_.verified
#print axioms verified
