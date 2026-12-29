import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: c_balance, c_flow, c_linecap, c_pc, c_ph, c_h2send, c_h2recv, c_demand, obj
-- CLAIM: 两地点、两节点、两条互逆线路的实例中，参考模型可达费用为 18 的计划。
-- 节点 1 制氢功率为 2，两种供电均为 0。原式却强制该节点制氢功率等于两种供电之和。
-- 因此任何在该输入上忠实满足原式 c_balance 的模型均不与参考模型图等价。
-- LINK: 原式入流求和按 (n,m)∈L 筛选，却仍读取 p_mn。这里严格保留该下标，
-- 用存在量化的端点潮流表连接公开线路潮流，并证明双向线路使两侧潮流和相消。
-- 两条反向线路均实际存在，不涉及未定义的潮流或域外补值。出行恰为两个不同地点
-- 之间的两次有序往返，起点与往返索引一致，协方差及其平方根均为零。
-- 该实例属于原稿及公开题面的输入域。参考模型的全部约束和费用均直接验证。
-- 对原稿只要求一个必要约束片段，结论允许任意其他约束及任意隐藏变量。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1200000

abbrev hydrogenSize : Parameter := ⟨2, 2, 2, 2, 1⟩

def hydrogenData : Input hydrogenSize where
  roundTrip := fun i _ _ => i
  distance := fun i j => if i = j then 0 else 1
  tolerance := 0
  candidate := fun _ _ => true
  needs := fun _ _ _ => true
  applicable := fun _ _ => true
  tripOrigin := fun t => t
  length := fun _ => 1
  fallback := fun _ => 1
  volume := fun _ => 1
  unmetWeight := fun _ => 1
  siteCoeff := fun _ _ => 1
  requiredService := 1
  siteLimit := fun _ => 2
  mean := fun _ _ => 0
  threshold := fun _ => 0
  covariance := fun _ _ _ => 0
  covarianceRoot := fun _ _ _ => 0
  sender := fun l => l
  receiver := fun l => if l = 0 then 1 else 0
  susceptance := fun _ => 1
  renewableLimit := fun _ => 4
  timeScale := 1
  conversion := 1
  operatingFactor := 1
  bigM := 1
  siteCost := fun _ => 1
  powerCost := fun _ => 1
  lineCost := fun _ => 1
  renewableCost := fun _ => 1
  importCost := fun _ => 1
  transportCost := fun _ _ => 1

def hydrogenPlan : Plan hydrogenSize where
  opened := fun _ => true
  cover := fun _ _ => true
  reaches := fun _ => true
  jointOpen := fun _ => true
  pair := fun _ _ _ => true
  triple := fun _ _ _ => true
  fraction := fun _ => 1
  capacity := fun _ => 2
  demand := fun _ => 2
  alpha := fun _ => 0
  beta := fun _ => 0
  chosen := fun _ _ => true
  fallback := fun _ => false
  served := fun _ _ => 1
  project := fun _ => 2
  renewable := fun n => if n = 0 then 4 else 0
  imported := fun _ => 0
  consumed := fun _ => 2
  angle := fun n => if n = 0 then 1 else 0
  flow := fun l => if l = 0 then 1 else -1
  lineCapacity := fun _ => 1
  shipped := fun _ _ => 1
  routeValue := fun _ => 1
  dual := fun _ _ => 0
  activeDual := fun _ _ => 0

theorem hydrogenTwoCases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by
  decide

theorem hydrogenDistinct : (1 : Fin 2) ≠ 0 := by
  decide

theorem hydrogenTripOrigin :
    ∀ i j : I hydrogenSize, ∀ h : i ≠ j,
      hydrogenData.tripOrigin (hydrogenData.roundTrip i j h) = i := by
  intro i j h
  rfl

theorem hydrogenAccepted :
    (model hydrogenSize).accepts hydrogenData := by
  constructor
  · intro i j k
    simp [hydrogenData]
  · change (0 : ℝ) ≤ 1
    exact zero_le_one

theorem hydrogenLineSum (f : L hydrogenSize → ℝ) :
    (∑ l, f l) = f 0 + f 1 := by
  change (∑ l : Fin 2, f l) = f 0 + f 1
  rw [Fin.sum_univ_two]

theorem hydrogenFeasible :
    (model hydrogenSize).feasible hydrogenData hydrogenPlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨zero_le_one, le_rfl, le_rfl, rfl, ?_, ?_, rfl,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, le_rfl, ?_⟩
    · norm_num [hydrogenData]
    · norm_num [hydrogenData]
    · norm_num [hydrogenPlan]
    · norm_num [hydrogenPlan]
    · norm_num [hydrogenPlan]
    · norm_num [hydrogenData, hydrogenPlan]
    · change (0 : ℝ) = (∑ _j : Fin 2, (0 : ℝ) * 1) - 0 * 1
      norm_num
    · norm_num [hydrogenData, hydrogenPlan]
    · change (0 : ℝ) ≤ 2
      norm_num
    · change (0 : ℝ) ≤ 2
      norm_num
    · change (2 : ℝ) ≤ 2 * 1
      norm_num
  · intro i j hij
    change
      ((∑ _r : Fin 1, (1 : ℝ) * 1) + 1 * 0) + 1 * (1 - 1) ≤
        ((1 : ℝ) + 0) * (if i = j then 0 else 1) ∧
      ((1 : ℝ) + 0) * (if i = j then 0 else 1) ≤
        ((∑ _r : Fin 1, (1 : ℝ) * 1) + 1 * 0) + 1 * 1
    norm_num [hij, Fin.sum_univ_one]
  · intro i j k
    exact ⟨rfl, rfl⟩
  · intro t r
    constructor
    · simp [hydrogenData]
    · intro _
      refine ⟨zero_le_one, ?_⟩
      intro i _
      refine ⟨le_rfl, le_rfl, ?_⟩
      change (1 : ℝ) + 1 - 1 ≤ 1
      norm_num
  · intro i
    change
      (2 : ℝ) = (∑ _t : Fin 2, ∑ _r : Fin 1, (1 : ℝ) * 1 * 1) ∧
      (2 : ℝ) = ∑ _n : Fin 2, (1 : ℝ)
    norm_num [Fin.sum_univ_two, Fin.sum_univ_one]
  · norm_num [hydrogenData, hydrogenPlan]
  · intro l
    rcases hydrogenTwoCases l with rfl | rfl <;>
      norm_num [hydrogenData, hydrogenPlan, N, L, hydrogenSize,
        hydrogenDistinct, Ne.symm hydrogenDistinct]
  · intro n
    constructor
    · rw [hydrogenLineSum, hydrogenLineSum]
      rcases hydrogenTwoCases n with rfl | rfl <;>
        norm_num [hydrogenData, hydrogenPlan, N, L, hydrogenSize,
          hydrogenDistinct, Ne.symm hydrogenDistinct]
    · rcases hydrogenTwoCases n with rfl | rfl <;>
        norm_num [hydrogenData, hydrogenPlan, I, N, hydrogenSize,
          Fin.sum_univ_two, hydrogenDistinct, Ne.symm hydrogenDistinct]
  · intro t
    change
      ((∑ _r : Fin 1, (1 : ℝ)) + 0 = 1) ∧
      (1 : ℝ) ≤ 1 ∧
      (∑ _r : Fin 1, (1 : ℝ) * 1) + 1 * 0 ≤
        (1 : ℝ) - (∑ _r : Fin 1, ∑ _i : Fin 2, (0 : ℝ))
    norm_num [Fin.sum_univ_one, Fin.sum_univ_two]
  · intro t r _
    constructor
    · norm_num [hydrogenData, hydrogenPlan]
    · intro i _
      change
        (1 : ℝ) ≤ 1 ∧
        (0 : ℝ) ≤ 0 ∧
        (0 : ℝ) ≤ 0 ∧
        (0 : ℝ) ≤ 0 ∧
        (0 : ℝ) ≤ 1 * 1 ∧
        (0 : ℝ) - 1 * (1 - 1) ≤ 0
      norm_num
  · intro r i _
    exact ⟨rfl, rfl⟩

-- 五项费用依次为 4、4、2、4、4。
theorem hydrogenValue :
    (model hydrogenSize).value hydrogenData hydrogenPlan = (18 : ℝ) := by
  change
    (∑ _i : Fin 2, (1 : ℝ) * 2) +
    (∑ _n : Fin 2, (1 : ℝ) * 2) +
    (∑ _l : Fin 2, (1 : ℝ) * 1) +
    (1 : ℝ) * 1 *
      (∑ n : Fin 2, ((1 : ℝ) * (if n = 0 then 4 else 0) + 1 * 0)) +
    (1 : ℝ) * (∑ _n : Fin 2, ∑ _i : Fin 2, (1 : ℝ) * 1) = 18
  norm_num [Fin.sum_univ_two, hydrogenDistinct, Ne.symm hydrogenDistinct]

theorem hydrogenReachable :
    PlanGraph.Reachable (model hydrogenSize) hydrogenData hydrogenPlan
      (18 : ℝ) := by
  exact ⟨hydrogenPlan, hydrogenFeasible, rfl, hydrogenValue⟩

-- 直接从输入的发送节点和接收节点构造原稿的有序线路集合。
def hydrogenLines : Finset (N hydrogenSize × N hydrogenSize) :=
  Finset.univ.image
    (fun l : L hydrogenSize =>
      (hydrogenData.sender l, hydrogenData.receiver l))

theorem hydrogenReverse {m n : N hydrogenSize}
    (h : (m, n) ∈ hydrogenLines) :
    (n, m) ∈ hydrogenLines := by
  unfold hydrogenLines at h ⊢
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h
  have he :
      (hydrogenData.receiver l, hydrogenData.sender l) = (n, m) :=
    congrArg Prod.swap hl
  rw [← he]
  apply Finset.mem_image.mpr
  rcases hydrogenTwoCases l with rfl | rfl
  · exact ⟨1, Finset.mem_univ _, rfl⟩
  · exact ⟨0, Finset.mem_univ _, rfl⟩

def hydrogenOutgoing (m : N hydrogenSize) : Finset (N hydrogenSize) :=
  Finset.univ.filter (fun n => (m, n) ∈ hydrogenLines)

def hydrogenIncoming (m : N hydrogenSize) : Finset (N hydrogenSize) :=
  Finset.univ.filter (fun n => (n, m) ∈ hydrogenLines)

theorem hydrogenNeighbourEquality (m : N hydrogenSize) :
    hydrogenOutgoing m = hydrogenIncoming m := by
  apply Finset.ext
  intro n
  simp only [hydrogenOutgoing, hydrogenIncoming, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨hydrogenReverse, hydrogenReverse⟩

-- 端点潮流表在每条实际线路上等于公开计划给出的潮流。
-- 原稿 c_balance 两侧的求和项均为 p m n，只有筛选线路的方向不同。
-- 对角位置不属于线路集合，任意补全均不影响此片段的真假。
def hydrogenFrozenBalance (q : Plan hydrogenSize) : Prop :=
  ∃ p : N hydrogenSize → N hydrogenSize → ℝ,
    (∀ l : L hydrogenSize,
      p (hydrogenData.sender l) (hydrogenData.receiver l) = q.flow l) ∧
    ∀ m : N hydrogenSize,
      (∑ n in hydrogenOutgoing m, p m n) + q.consumed m =
        (∑ n in hydrogenIncoming m, p m n) + q.renewable m + q.imported m

-- 消去任意端点潮流表，得到每个公开计划都必须满足的节点功率等式。
theorem hydrogenLocalPower (q : Plan hydrogenSize)
    (hq : hydrogenFrozenBalance q) :
    ∀ m : N hydrogenSize,
      q.consumed m = q.renewable m + q.imported m := by
  obtain ⟨p, _, hb⟩ := hq
  intro m
  have hm := hb m
  rw [hydrogenNeighbourEquality m, add_assoc] at hm
  exact add_left_cancel hm

theorem hydrogenFrozenExclusion :
    ¬ hydrogenFrozenBalance hydrogenPlan := by
  intro h
  have hp := hydrogenLocalPower hydrogenPlan h 1
  change (2 : ℝ) = 0 + 0 at hp
  norm_num at hp

-- 任意隐藏决策空间均可。只要求其每个可行提升在该具体输入上的
-- 公开计划能够实现原稿逐字保留的 c_balance 片段。
theorem verified :
    ∀ submitted : ModelJudge.Model
      (Input hydrogenSize) (Plan hydrogenSize) (Value hydrogenSize),
      (∀ z : submitted.Raw hydrogenData,
        submitted.feasible hydrogenData z →
          hydrogenFrozenBalance (submitted.observe hydrogenData z)) →
      ¬ PlanGraph.Equivalent (model hydrogenSize) submitted := by
  intro submitted faithful equiv
  obtain ⟨z, hz, hplan, _⟩ :=
    (equiv.2 hydrogenData hydrogenAccepted hydrogenPlan (18 : ℝ)).mp
      hydrogenReachable
  have hb := faithful z hz
  rw [hplan] at hb
  exact hydrogenFrozenExclusion hb

end
#check _root_.verified
#print axioms verified
