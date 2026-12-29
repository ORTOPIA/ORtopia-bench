import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- TYPE: necessary
-- IDS: f22, f26, f27, f29, f30, f31, f33, f34, f35, f36, f37, f44
-- CLAIM: 取一天、一个构件、一个单元、两个时段、两个费率区间和一个作业区间。
-- 参考模型接受该输入，方案在第零步更新，时段为 [0,5]、[7,8]，
-- 作业区间均为 [2,3]，最终处理集合为空，精确报告为 [(0,[(0,[2])])]。
-- 原稿要求两个时段各自容纳至少 4 小时准备时间及非负作业时间，
-- 加上 2 小时间隔至少需要 10 小时，但末端上界只有 9 小时。
-- 因而任何保留该必要片段的模型，在此参数上均与实际参考模型图不等价。
-- LINK: f37 的循环明确遍历 i=1,...,S，未以前述 A_i 为条件；
-- f34 的最大化选择蕴含 f33 的可行性，f27 同理蕴含 f26。
-- 下文保留隐藏的有效时间、全部时段、各时段时长和全部作业区间的存在量词，
-- 甚至允许它们与公开方案中的具体时段和区间不同，仍证出矛盾。
-- 参考 trialOK 仅要求启用时段满足低层最优性，故可取上述方案。
-- 见证属于公开输入域及原稿一般参数域，未采用 f28 的专用数值基准。
-- 不对原稿未给出的其他接口作补充，也不要求不同模型具有相同的私有变量类型。

open RenewalMaintenance
open scoped BigOperators

noncomputable section

abbrev p478Grid : RenewalMaintenance.Parameter :=
  ⟨1, 1, 1, 1, 1, 1, 1, 0⟩

def p478Data : RenewalMaintenance.Input p478Grid where
  component := fun _ => 0
  initial := fun _ => 1
  position := fun _ => 0
  renewed := fun _ => 0
  natural := fun _ => 0
  renewal := fun _ _ => 0
  deterioration := fun _ _ x => x
  reference := fun _ => 0
  limit := fun _ => 1
  renewalCost := fun _ => 0
  slow := fun _ => 1 / 2
  fast := fun _ => 1 / 2
  eta := 1 / 2
  costScale := 1
  crew := 1
  boundary := fun j =>
    if j.val = 0 then 0 else if j.val = 1 then 1 else 5
  traffic := fun _ => 0
  minSlot := 1
  timeGap := 2
  setup := 4
  slotFee := 0
  slotWeight := 1
  trackMin := 0
  trackMax := 1
  minLength := 1
  maxLength := 1
  geometryGap := 1
  onSpeed := 1
  offSpeed := 1
  startTime := 0
  stopTime := 0
  reward := 2
  feedback := 1

def p478High : Strategic p478Grid :=
  fun _ => some 0

def p478Slots : Slots p478Grid :=
  fun i => if i.val = 0 then ⟨0, 5⟩ else ⟨7, 8⟩

def p478Off : Clusters p478Grid :=
  fun _ => ⟨2, 3⟩

def p478Trial : Trial p478Grid :=
  ⟨p478Slots, fun _ => p478Off⟩

def p478Day : Daily p478Grid :=
  ⟨p478High, [p478Trial], ∅⟩

def p478Plan : WholeReference.Plan p478Grid :=
  [p478Day]

def p478Report : WholeReference.Value p478Grid :=
  [(0, [(0, [2])])]

theorem p478Pair : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
  decide

theorem p478Step :
    ∀ i j : Fin 2, i.val + 1 = j.val → i = 0 ∧ j = 1 := by
  decide

theorem p478ClusterZero :
    ∀ i : Cluster p478Grid, i = 0 := by
  change ∀ i : Fin 1, i = 0
  decide

theorem p478One :
    (Finset.univ : Finset (Cluster p478Grid)) = {0} := by
  apply Finset.ext
  intro i
  rw [p478ClusterZero i]
  simp

theorem p478Accepted :
    (WholeReference.model p478Grid).accepts p478Data := by
  have ho : ∀ c : C p478Grid, ∃ u : U p478Grid,
      p478Data.component u = c := by
    intro c
    exact ⟨0, Subsingleton.elim _ _⟩
  have hb : ∀ j : Tariff p478Grid,
      p478Data.boundary j.castSucc < p478Data.boundary j.succ := by
    intro j
    rcases p478Pair j with hj | hj
    · subst j
      change (0 : ℝ) < 1
      norm_num
    · subst j
      change (1 : ℝ) < 5
      norm_num
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ho, ?_, by decide, hb⟩
  all_goals norm_num [p478Data]

theorem p478Post (c : C p478Grid) (b : Bool)
    (t : Fin p478Grid.prediction) :
    RenewalMaintenance.cond p478Data p478Data.initial p478High c b
      (t.val + 1) = 0 := by
  rw [Subsingleton.elim t (0 : Fin p478Grid.prediction)]
  simp [RenewalMaintenance.cond, p478High, p478Data]

theorem p478HighOK :
    highOK p478Data p478Data.initial p478High := by
  have hh (c : C p478Grid) (b : Bool) :
      healthy p478Data p478Data.initial p478High c b := by
    intro t
    rw [p478Post]
    change (0 : ℝ) ≤ 1
    norm_num
  constructor
  · intro t
    rw [Subsingleton.elim t (0 : Fin p478Grid.control)]
    simp [p478High, p478Data, C, p478Grid]
  · simp only [hh, if_true]
    norm_num [p478Data]

theorem p478HighCost :
    highCost p478Data p478Data.initial p478High = 0 := by
  simp only [highCost, p478Post]
  simp [p478Data]

theorem p478HighLower (h : Strategic p478Grid) :
    0 ≤ highCost p478Data p478Data.initial h := by
  have hc : (Finset.univ : Finset (C p478Grid)) = {0} :=
    p478One
  have ht : (Finset.univ : Finset (Fin p478Grid.prediction)) = {0} :=
    p478One
  simp only [highCost, hc, ht, Finset.sum_singleton]
  apply add_nonneg
  · exact add_nonneg
      (mul_nonneg (by norm_num [p478Data]) (abs_nonneg _))
      (mul_nonneg (by norm_num [p478Data]) (abs_nonneg _))
  · simp [p478Data]

theorem p478Eligible :
    eligibleSet p478Data p478High = {0} := by
  apply Finset.ext
  intro u
  rw [renewalAtZero, Finset.mem_singleton]
  exact iff_of_true rfl (Subsingleton.elim _ _)

theorem p478Duration (a : Clusters p478Grid) :
    duration p478Data a =
      if (a 0).hi ≤ 1 then (a 0).hi - (a 0).lo else 0 := by
  simp only [duration, p478One, Finset.sum_singleton]
  norm_num [p478Data]

theorem p478Greedy :
    greedy p478Data p478Grid.units {0} = [⟨0, 1⟩] := by
  norm_num [greedy, p478Grid, p478Data, min_def, max_def]

theorem p478Estimate :
    estimate p478Data {0} = 1 := by
  unfold estimate
  rw [p478Greedy]
  simp only [p478Duration]
  change (if (1 : ℝ) ≤ 1 then (1 : ℝ) - 0 else 0) = 1
  norm_num

theorem p478MidOK :
    midOK p478Data 1 p478Slots := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ≤ 0
    exact le_rfl
  · change (8 : ℝ) ≤ 5 + 2 * ((↑(1 : Nat) : ℝ) + 1) * 1
    norm_num
  · intro i
    rcases p478Pair i with hi | hi
    · subst i
      change (1 : ℝ) ≤ 5 - 0 ∧
        ((0 : ℝ) ≤ 5 → (5 : ℝ) ≤ 5)
      norm_num
    · subst i
      change (1 : ℝ) ≤ 8 - 7 ∧
        ((7 : ℝ) ≤ 5 → (8 : ℝ) ≤ 5)
      norm_num
  · intro i j hij _
    obtain ⟨hi, hj⟩ := p478Step i j hij
    subst i
    subst j
    change (5 : ℝ) + 2 ≤ 7
    norm_num
  · rw [Fin.sum_univ_two]
    change (1 : ℝ) ≤
      (if (5 : ℝ) ≤ 5 then 5 - 0 - 4 else 0) +
      (if (8 : ℝ) ≤ 5 then 8 - 7 - 4 else 0)
    norm_num

theorem p478MidCost (m : Slots p478Grid) :
    midCost p478Data m = 0 := by
  simp [midCost, p478Data]

theorem p478OffOK :
    lowOK p478Data (5 - 0) p478Off := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ≤ 2
    norm_num
  · change (3 : ℝ) ≤
      1 + 2 * ((↑(0 : Nat) : ℝ) + 1) * (1 + 1)
    norm_num
  · intro i
    change (1 : ℝ) ≤ 3 - 2 ∧ (3 : ℝ) - 2 ≤ 1 ∧
      ((2 : ℝ) ≤ 1 ↔ (3 : ℝ) ≤ 1)
    norm_num
  · intro i j hij
    rw [p478ClusterZero i, p478ClusterZero j] at hij
    exact False.elim (Nat.succ_ne_zero _ hij)
  · rw [p478Duration]
    norm_num [p478Off, p478Data]

theorem p478OffValue (us : Finset (U p478Grid)) :
    lowValue p478Data p478Data.initial us p478Off = 2 := by
  simp only [lowValue, p478One, Finset.sum_singleton]
  norm_num [p478Off, p478Data, covered]

theorem p478UnitSets (us : Finset (U p478Grid)) :
    us = ∅ ∨ us = {0} := by
  by_cases h : (0 : U p478Grid) ∈ us
  · right
    apply Finset.ext
    intro u
    rw [Subsingleton.elim u (0 : U p478Grid)]
    simp [h]
  · left
    apply Finset.ext
    intro u
    rw [Subsingleton.elim u (0 : U p478Grid)]
    simp [h]

theorem p478LowUpper (us : Finset (U p478Grid))
    (a : Clusters p478Grid) (ha : lowOK p478Data (5 - 0) a) :
    lowValue p478Data p478Data.initial us a ≤ 2 := by
  have hlen := (ha.2.2.1 0).2.1
  change (a 0).hi - (a 0).lo ≤ 1 at hlen
  simp only [lowValue, p478One, Finset.sum_singleton]
  by_cases h : (1 : ℝ) < (a 0).hi
  · have hn : ¬ covered (a 0) 0 := by
      intro hc
      have hl := hc.1
      linarith
    rcases p478UnitSets us with hu | hu <;>
      rw [hu] <;> norm_num [p478Data, h, hn]
  · by_cases hc : covered (a 0) 0
    · rcases p478UnitSets us with hu | hu <;>
        rw [hu] <;> norm_num [p478Data, h, hc]
    · rcases p478UnitSets us with hu | hu <;>
        rw [hu] <;> norm_num [p478Data, h, hc]

theorem p478TrialOK :
    trialOK p478Data p478Data.initial {0} 1 p478Trial := by
  refine ⟨p478MidOK, ?_, ?_⟩
  · intro m _
    rw [p478MidCost, p478MidCost]
  · intro s hs
    rcases p478Pair s with h | h
    · subst s
      refine ⟨p478OffOK, ?_⟩
      intro a ha
      have hu := p478LowUpper
        (unserved p478Data {0} p478Trial 0) a ha
      exact le_trans hu (le_of_eq (p478OffValue _).symm)
    · subst s
      change (8 : ℝ) ≤ 5 at hs
      norm_num at hs

theorem p478Remaining :
    remaining p478Data {0} p478Trial (p478Grid.extraSlots + 1) =
      {0} := by
  classical
  unfold remaining
  apply Finset.ext
  intro u
  rw [Finset.mem_filter]
  norm_num [p478Trial, p478Off, p478Data, covered]

theorem p478Iterate :
    iterate p478Data p478Data.initial {0} 1 [p478Trial] ∅ := by
  simp only [iterate, p478Remaining]
  refine ⟨p478TrialOK, ?_⟩
  norm_num [p478Data]

theorem p478Execute :
    execute p478Data p478Grid.days p478Data.initial p478Plan := by
  change execute p478Data 1 p478Data.initial [p478Day]
  rw [execute]
  refine ⟨p478HighOK, ?_, ?_, ?_⟩
  · intro h _
    change highCost p478Data p478Data.initial p478High ≤
      highCost p478Data p478Data.initial h
    rw [p478HighCost]
    exact p478HighLower h
  · simp only [p478Day, p478Eligible, Finset.singleton_ne_empty, if_false]
    refine ⟨?_, ?_, ?_⟩
    · rw [p478Greedy]
      decide
    · norm_num [p478Data]
    · rw [p478Estimate]
      exact p478Iterate
  · simp [execute]

theorem p478Enabled :
    enabled p478Data p478Trial = [0] := by
  have hr : List.finRange (p478Grid.extraSlots + 1) =
      [(0 : Slot p478Grid), 1] := by
    rfl
  have h₀ : (p478Trial.slots 0).hi ≤ lineEnd p478Data := by
    change (5 : ℝ) ≤ 5
    exact le_rfl
  have h₁ : ¬ (p478Trial.slots 1).hi ≤ lineEnd p478Data := by
    change ¬ (8 : ℝ) ≤ 5
    norm_num
  unfold enabled
  rw [hr]
  simp [List.filter, h₀, h₁, List.mergeSort]

theorem p478TrialClusters (s : Slot p478Grid) :
    p478Trial.clusters s = p478Off := by
  rfl

theorem p478Values :
    values p478Data p478Data.initial p478Plan = p478Report := by
  simp only [p478Plan, p478Report, p478Day, values, p478HighCost,
    List.map_cons, List.map_nil, p478MidCost, p478Enabled,
    p478TrialClusters, p478OffValue]

theorem p478ReferencePoint :
    PlanGraph.Reachable (WholeReference.model p478Grid)
      p478Data p478Plan p478Report := by
  exact ⟨p478Plan, p478Execute, rfl, p478Values⟩

-- 保留 f26 和 f33 的全部可行性条件。
-- f37 对每个候选时段定义 T_i，并要求选择相应的可行作业区间。
-- 这里消去最优性、覆盖集合及后续迭代，得到原稿首次分配的必要片段。
def p478Allocation (d : RenewalMaintenance.Input p478Grid) : Prop :=
  ∃ (E₀ : ℝ) (m : Slots p478Grid)
    (T : Slot p478Grid → ℝ)
    (a : Slot p478Grid → Clusters p478Grid),
    0 ≤ E₀ ∧
    midOK d E₀ m ∧
    ∀ i, T i = (m i).hi - (m i).lo ∧ lowOK d (T i) (a i)

-- 从 f33 的长度条件及实际时间表达式推出准备时间下界。
theorem p478SetupBound (T : ℝ) (a : Clusters p478Grid)
    (ha : lowOK p478Data T a) :
    4 ≤ T := by
  have hlen := (ha.2.2.1 0).1
  change (1 : ℝ) ≤ (a 0).hi - (a 0).lo at hlen
  have hn : 0 ≤ duration p478Data a := by
    rw [p478Duration]
    split
    · linarith
    · exact le_rfl
  have ht := ha.2.2.2.2
  change duration p478Data a + 4 ≤ T at ht
  linarith

-- 无论初始有效时间为何，也无论如何另选隐藏时段和区间，均无法完成首次分配。
theorem p478AllocationImpossible :
    ¬ p478Allocation p478Data := by
  rintro ⟨_, m, T, a, _, hm, hall⟩
  have hfirst := hm.1
  have hlast := hm.2.1
  have hgap := hm.2.2.2.1 0 1 rfl (by decide)
  change (0 : ℝ) ≤ (m 0).lo at hfirst
  change (m 1).hi ≤ 5 + 2 * ((↑(1 : Nat) : ℝ) + 1) * 1 at hlast
  change (m 0).hi + 2 ≤ (m 1).lo at hgap
  norm_num at hlast
  have hlength (i : Slot p478Grid) :
      4 ≤ (m i).hi - (m i).lo := by
    have ht := p478SetupBound (T i) (a i) (hall i).2
    rw [(hall i).1] at ht
    exact ht
  have h₀ := hlength 0
  have h₁ := hlength 1
  linarith

-- f35、f36 触发首次分配。条件只读取公开的首日战略选择，
-- 对私有决策、目标值计算以及公开时段的具体编码均不作限制。
def p478FaithfulFragment
    (M : ModelJudge.Model (WholeReference.Input p478Grid)
      (WholeReference.Plan p478Grid) (WholeReference.Value p478Grid)) : Prop :=
  ∀ x : M.Raw p478Data, M.feasible p478Data x →
    ∀ (day : Daily p478Grid) (rest : WholeReference.Plan p478Grid),
      M.observe p478Data x = day :: rest →
      eligibleSet p478Data day.high ≠ ∅ →
      p478Allocation p478Data

theorem verified :
    (WholeReference.model p478Grid).accepts p478Data ∧
    PlanGraph.Reachable (WholeReference.model p478Grid)
      p478Data p478Plan p478Report ∧
    ¬ p478Allocation p478Data ∧
    ∀ M : ModelJudge.Model (WholeReference.Input p478Grid)
      (WholeReference.Plan p478Grid) (WholeReference.Value p478Grid),
      p478FaithfulFragment M →
      (∀ v, ¬ PlanGraph.Reachable M p478Data p478Plan v) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model p478Grid) M := by
  refine ⟨p478Accepted, p478ReferencePoint, p478AllocationImpossible, ?_⟩
  intro M hM
  have hdue : eligibleSet p478Data p478Day.high ≠ ∅ := by
    change eligibleSet p478Data p478High ≠ ∅
    rw [p478Eligible]
    exact Finset.singleton_ne_empty _
  have hexcluded :
      ∀ v, ¬ PlanGraph.Reachable M p478Data p478Plan v := by
    intro v hv
    obtain ⟨x, hx, hp, _⟩ := hv
    exact p478AllocationImpossible (hM x hx p478Day [] hp hdue)
  refine ⟨hexcluded, ?_⟩
  intro heq
  exact hexcluded p478Report
    ((heq.2 p478Data p478Accepted p478Plan p478Report).mp
      p478ReferencePoint)

end
#check _root_.verified
#print axioms verified
