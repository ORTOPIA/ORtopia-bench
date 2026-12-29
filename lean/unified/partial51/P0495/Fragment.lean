import WholeReference
import PlanGraph
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

-- TYPE: contradiction
-- IDS: f41, f42, f43
-- CLAIM: f42 按原稿全称量词在 m=1、ρ=1 处给出 1≥1/(1−η)，与 0<η<1 矛盾。
-- 具体取单区、单车、单位置、η=1/2、b=0，参考模型接受空请求回放，
-- 四种约定的公开计划均为空列表，目标值为 ()。任何满足该必要片段的模型均与参考图不等价。
-- LINK: 保留 f42 明列的所有正整数 m、所有正实数 ρ 的作用域及末尾不等式，
-- 对隐藏函数 F 作存在量化。未将该不等式擅自限缩至 f43 选择的根。
-- 参考输入使用正根 √(1/2)，并逐项证明其根等式。实例属于公开输入域，
-- 道路为双向单位速度直线，提供三期前置历史，无新请求，车辆已停驻。
-- 矛盾来自全局系数定义，不依赖任何尚未到达的派车或再定位分支。

open scoped BigOperators

def p495PrintedFragment {p : WholeReference.Parameter}
    (d : WholeReference.Input p) : Prop :=
  ∃ F : ℕ → ℝ → ℝ,
    ∀ m : ℕ, 0 < m → ∀ ρ : ℝ, 0 < ρ →
      F m ρ =
        (∑ k ∈ Finset.range m,
          (((m - k) * m.factorial * m ^ d.waiting : ℕ) : ℝ) /
            ((k.factorial : ℝ) * ρ ^ (m + d.waiting + 1 - k))) ∧
      F m ρ ≥ 1 / (1 - d.reliability)

theorem p495PrintedImpossible {p : WholeReference.Parameter}
    (d : WholeReference.Input p) :
    ¬ p495PrintedFragment d := by
  rintro ⟨F, hF⟩
  obtain ⟨hformula, hbound⟩ := hF 1 (by decide) 1 zero_lt_one
  have hone : F 1 1 = 1 := by
    simpa [Finset.sum_range_one, Nat.factorial] using hformula
  have hpos : 0 < d.reliability := d.valid.2.2.2.1
  have hlt : d.reliability < 1 := d.valid.2.2.2.2.1
  rw [hone] at hbound
  have hle : (1 : ℝ) ≤ 1 * (1 - d.reliability) :=
    (div_le_iff (sub_pos.mpr hlt)).mp hbound
  rw [one_mul] at hle
  exact (not_le_of_gt (sub_lt_self (1 : ℝ) hpos)) hle

-- 任意私有决策类型、观察映射及目标映射均不能消除上述矛盾。
theorem p495EmptyGraph {p : WholeReference.Parameter}
    (d : WholeReference.Input p)
    (M : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p))
    (hfragment : ∀ x : M.Raw d, M.feasible d x → p495PrintedFragment d)
    (plan : WholeReference.Plan p) (value : WholeReference.Value p) :
    ¬ PlanGraph.Reachable M d plan value := by
  rintro ⟨x, hx, _, _⟩
  exact p495PrintedImpossible d (hfragment x hx)

-- 对任一已有合法输入，保留其外生参数及系数，取一辆停驻车辆和空请求序列。
noncomputable def p495Quiet {p : WholeReference.Parameter}
    (d : WholeReference.Input p) : WholeReference.Input p :=
  { d with
    cars := [⟨0, 0, [], [], none⟩]
    requests := []
    geography := ⟨d.geography.1, d.geography.2.1, by simp⟩
    distinct := ⟨d.distinct.1, by simp, by simp, d.distinct.2.2.2⟩
    operating := by
      obtain ⟨hr, hg, hg', hb, ht, hw, hf, _⟩ := d.operating
      exact ⟨hr, hg, hg', hb, ht, hw, hf, by simp⟩ }

theorem p495QuietAttains {p : WholeReference.Parameter}
    (d : WholeReference.Input p) :
    ModelJudge.Attains (WholeReference.model p)
      (p495Quiet d) (fun _ _ => []) () := by
  refine ⟨True.intro, ((fun _ _ => []) : WholeReference.Plan p),
    ?_, rfl, rfl⟩
  change ∀ negative positive : Bool,
    TransitReplay.complete (p495Quiet d) negative positive
      (TransitReplay.initial (p495Quiet d)) []
  intro _ _
  change TransitReplay.ends (p495Quiet d)
    (TransitReplay.initial (p495Quiet d))
  refine ⟨rfl, rfl, ?_⟩
  simp [TransitReplay.delivered, TransitReplay.initial, p495Quiet]

-- 因而只要参数类型具有一个合法输入，便可构造公开图的分离见证。
theorem p495GeneralSeparation {p : WholeReference.Parameter}
    (d : WholeReference.Input p)
    (M : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p))
    (hfragment : ∀ x : M.Raw (p495Quiet d),
      M.feasible (p495Quiet d) x → p495PrintedFragment (p495Quiet d)) :
    ¬ PlanGraph.Equivalent (WholeReference.model p) M := by
  intro heq
  have href := p495QuietAttains d
  have hreach : PlanGraph.Reachable M (p495Quiet d) (fun _ _ => []) () :=
    (heq.2 (p495Quiet d) href.1 (fun _ _ => []) ()).mp href.2
  exact p495EmptyGraph (p495Quiet d) M hfragment
    (fun _ _ => []) () hreach

def p495Parameter : WholeReference.Parameter where
  zones := {0}
  nonempty := ⟨0, by simp⟩
  slots := fun _ => 1

noncomputable def p495Input : WholeReference.Input p495Parameter where
  stations := [0, 1]
  location := fun i => ⟨(i : ℝ), 0⟩
  trains := [⟨0, 1, 0, 2, 1⟩]
  cars := [⟨0, 0, [], [], none⟩]
  requests := []
  history := [
    ⟨-3, 0, [0], [1]⟩,
    ⟨-2, 0, [0], [1]⟩,
    ⟨-1, 0, [0], [1]⟩]
  directed := fun x y => |x - y|
  walking := fun x y => |x - y|
  enRoute := fun x y s => x + s / |x - y| * (y - x)
  seats := 1
  k := 2
  radius := 10
  gamma := 1 / 2
  beta := 1
  gap := 4
  warmup := 0
  region := fun _ => 0
  serviceTime := fun x y => |x - y|
  geography := by
    simp [p495Parameter]
  metric := by
    refine ⟨fun x y =>
      ⟨abs_nonneg (x - y), abs_nonneg (x - y), abs_nonneg (x - y)⟩,
      ?_, ?_, ?_⟩
    · intro x
      simp
    · intro x y z
      exact abs_sub_le x y z
    · intro x y h
      change 0 < |x - y| at h
      constructor
      · simp
      · change x + |x - y| / |x - y| * (y - x) = y
        rw [div_self (ne_of_gt h), one_mul, add_comm, sub_add_cancel]
  flowCost := fun _ _ => 0
  theta := 1
  waiting := 0
  reliability := 1 / 2
  intensity := fun _ _ => Real.sqrt (1 / 2)
  valid := by
    norm_num
  distinct := by
    simp
  operating := by
    norm_num
  roots := by
    intro _ _ m
    have hm : m.val = 0 :=
      Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (show m.val < 1 from m.isLt))
    have hs : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 :=
      Real.sq_sqrt (by norm_num)
    constructor
    · exact Real.sqrt_pos.2 (by norm_num)
    · norm_num [hm, Finset.sum_range_one, Nat.factorial, hs]

-- 此处的可行性和值完全由参考模型本身给出，无须假设任何原稿辅助量存在。
theorem p495ConcreteAttains :
    ModelJudge.Attains (WholeReference.model p495Parameter)
      p495Input (fun _ _ => []) () := by
  exact p495QuietAttains p495Input

theorem verified :
    ModelJudge.Attains (WholeReference.model p495Parameter)
      p495Input (fun _ _ => []) () ∧
    ∀ M : ModelJudge.Model (WholeReference.Input p495Parameter)
        (WholeReference.Plan p495Parameter)
        (WholeReference.Value p495Parameter),
      (∀ x : M.Raw p495Input,
        M.feasible p495Input x → p495PrintedFragment p495Input) →
      ¬ PlanGraph.Equivalent (WholeReference.model p495Parameter) M := by
  refine ⟨p495ConcreteAttains, ?_⟩
  intro M hfragment
  exact p495GeneralSeparation p495Input M hfragment
#check _root_.verified
#print axioms verified
