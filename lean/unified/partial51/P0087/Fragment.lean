import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: bin_v, bin_y, c_oneA, c_oneR, c_zv, c_xhy, c_oa, c_ga, c_eta, obj
-- CLAIM: 四个轴均取单元素。参考模型允许召集唯一麻醉师且加班为零，目标值为2。
-- 原稿在同一输入上强制麻醉师加班及空闲各至少为1，任意阈值下目标值均至少为4。
-- 进一步精确刻画固定阈值时原稿全部约束允许的目标值集合。
-- LINK: c_oa 原式保留 1-(x+y)，参考式采用 (1-x)+y。见证属于原稿合法输入域。
-- 原稿独立输入 tau 保持为实数参数。排除证明甚至允许每个隐藏提升自行选择 tau，
-- 并允许任意公开观察映射，故不依赖阈值接口差异或某个特定提升的失败。

open WholeReference
open scoped BigOperators

noncomputable section

def p087Size : Parameter := ⟨1, 1, 1, 1⟩

def p087Data : Input p087Size where
  doctorEligible := fun _ _ => true
  roomEligible := fun _ _ => true
  regular := fun _ => false
  callable := fun _ => true
  shiftStart := fun _ => 0
  shiftEnd := fun _ => 1
  endTime := 1
  mStart := 1
  mSeq := 1
  mDoctor := 1
  mRoom := 1
  duration := fun _ _ => 1
  openFee := fun _ => 1
  summonFee := fun _ => 1
  idleDoctorRate := fun _ => 1
  overtimeDoctorRate := fun _ => 1
  idleRoomRate := fun _ => 1
  overtimeRoomRate := fun _ => 1
  waitRate := fun _ => 1
  confidence := 1 / 2

def p087Plan : Plan p087Size where
  doctor := fun _ _ => true
  room := fun _ _ => true
  opened := fun _ => true
  summoned := fun _ => true
  planned := fun _ => 0
  before := fun _ _ => false
  doctorOrder := fun _ _ _ => false
  roomOrder := fun _ _ _ => false
  threshold := 0
  excess := fun _ => 0
  actual := fun _ _ => 0
  wait := fun _ _ => 0
  overtimeDoctor := fun _ _ => 0
  overtimeRoom := fun _ _ => 0
  idleDoctor := fun _ _ => 0
  idleRoom := fun _ _ => 0

theorem p087Sum (f : Fin 1 → ℝ) : (∑ i, f i) = f 0 := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by
    apply Finset.ext
    intro i
    rw [Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Finset.mem_univ i⟩
  rw [hu, Finset.sum_singleton]

theorem p087Accepts :
    (WholeReference.model p087Size).accepts p087Data := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℕ) < 1
    norm_num
  · change (0 : ℝ) ≤ 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num
  · intro _ _
    change (0 : ℝ) ≤ 1
    norm_num

theorem p087Feasible :
    (WholeReference.model p087Size).feasible p087Data p087Plan := by
  have same : ∀ i j : I p087Size, i = j := by
    change ∀ i j : Fin 1, i = j
    exact fun i j => Subsingleton.elim i j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    change (∑ _a : Fin 1, (1 : ℝ)) = 1 ∧
      (∑ _r : Fin 1, (1 : ℝ)) = 1 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ false = false
    norm_num [p087Sum]
  · intro _ _
    change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  · intro _ _
    change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 0 + 1 ∧
      (true = true → (0 : ℝ) - 1 * (1 - 1) ≤ 0)
    norm_num
  · intro _
    change (1 : ℝ) ≤ 1
    norm_num
  · intro i j hij
    exact False.elim (hij (same i j))
  · intro i j _ hij
    exact False.elim (hij (same i j))
  · intro i j _
    exact Or.inr ⟨same i j, rfl⟩
  · intro i j _
    exact Or.inr ⟨same i j, rfl⟩
  · intro i j _ _ hij
    exact False.elim (hij (same i j))
  · intro _
    change (0 : ℝ) ≤ 0 ∧
      (∑ _a : Fin 1, ((1 : ℝ) * 0 + 1 * 0)) +
      (∑ _r : Fin 1, ((1 : ℝ) * 0 + 1 * 0)) +
      (∑ _i : Fin 1, (1 : ℝ) * 0) - 0 ≤ 0
    norm_num [p087Sum]
  · intro _ i j hij
    exact False.elim (hij (same i j))
  · intro _ _
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) - 0 ≤ 0
    norm_num
  · intro _ _ _
    change true = true →
      (0 : ℝ) + 1 - 1 - 1 * (1 - 1 + 1) ≤ 0
    norm_num
  · intro _ _ _
    change true = true →
      (0 : ℝ) + 1 - 1 - 1 * (1 - 1) ≤ 0
    norm_num
  · intro _ _
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      ((1 : ℝ) - 0 - (∑ _i : Fin 1, (1 : ℝ) * 1)) * 0 + 0 ≤ 0
    norm_num [p087Sum]
  · intro _ _
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      (1 : ℝ) * 1 - (∑ _i : Fin 1, (1 : ℝ) * 1) + 0 ≤ 0
    norm_num [p087Sum]

theorem p087Value :
    (WholeReference.model p087Size).value p087Data p087Plan = 2 := by
  change (∑ _r : Fin 1, (1 : ℝ) * 1) +
    (∑ _a : Fin 1, (1 : ℝ) * 1) + 0 +
    (∑ _s : Fin 1, (0 : ℝ)) /
      (((1 : ℕ) : ℝ) * (1 - 1 / 2)) = 2
  norm_num [p087Sum]

theorem p087ReferencePoint :
    PlanGraph.Reachable (WholeReference.model p087Size)
      p087Data p087Plan 2 := by
  exact ⟨p087Plan, p087Feasible, rfl, p087Value⟩

-- 单元素轴上的原稿记录。保留原稿的 number 与 nat 两种声明。
-- 情景与手术索引均唯一，所有求和均为单项。
structure P087Records where
  x : ℝ
  z : ℝ
  v : ℝ
  y : ℝ
  s : ℕ
  u : ℝ
  alpha : ℝ
  beta : ℝ
  q : ℕ
  oanes : ℕ
  oroom : ℕ
  w : ℕ
  ganes : ℕ
  groom : ℕ
  eta : ℕ

def p087Binary (b : ℝ) : Prop := b = 0 ∨ b = 1

-- 精确实例化原稿中足以排除参考目标值的约束。
-- FA=FR=1，hreg=0，hcall=1，所有费用及持续时间均为1。
def p087Rows (τ : ℝ) (b : P087Records) : Prop :=
  b.x = 1 ∧
  b.z = 1 ∧
  b.z ≤ b.v ∧
  b.x ≤ 0 + b.y ∧
  p087Binary b.v ∧
  p087Binary b.y ∧
  (b.q : ℝ) + 1 - 1 - 1 * (1 - (b.x + b.y)) ≤ (b.oanes : ℝ) ∧
  0 * ((1 : ℝ) - 0 - b.x * 1) + (b.oanes : ℝ) ≤ (b.ganes : ℝ) ∧
  (1 * (b.ganes : ℝ) + 1 * (b.oanes : ℝ)) +
    (1 * (b.groom : ℝ) + 1 * (b.oroom : ℝ)) +
    1 * (b.w : ℝ) - τ ≤ (b.eta : ℝ)

def p087Objective (τ : ℝ) (b : P087Records) : ℝ :=
  (1 * b.v + 1 * b.y) +
    (τ + (b.eta : ℝ) / (1 * (1 - 1 / 2)))

-- 补齐同一实例的其余非空约束。
-- c_u1、c_utrans、c_alx、c_bez、c_link、c_seq 的前件均要求不同手术，
-- 故在本实例上恒假。c_alu 与 c_beu 保留原稿对角线上的要求。
def p087Full (τ : ℝ) (b : P087Records) : Prop :=
  p087Rows τ b ∧
  p087Binary b.x ∧
  p087Binary b.z ∧
  p087Binary b.u ∧
  p087Binary b.alpha ∧
  p087Binary b.beta ∧
  b.x ≤ 1 ∧
  b.z ≤ 1 ∧
  b.y ≤ 1 ∧
  (0 : ℝ) - 1 * (1 - b.x) ≤ (b.s : ℝ) ∧
  (b.s : ℝ) ≤ 1 ∧
  b.alpha ≤ b.u ∧
  b.beta ≤ b.u ∧
  (b.s : ℝ) ≤ (b.q : ℝ) ∧
  (b.q : ℝ) + 1 - 1 - 1 * (1 - b.z) ≤ (b.oroom : ℝ) ∧
  (b.q : ℝ) - (b.s : ℝ) ≤ (b.w : ℝ) ∧
  1 * b.v - b.z * 1 + (b.oroom : ℝ) ≤ (b.groom : ℝ)

-- 由原始行推出两个独立的正费用下限以及目标值的精确表达式。
theorem p087Restriction (τ : ℝ) (b : P087Records)
    (h : p087Rows τ b) :
    1 ≤ (b.oanes : ℝ) ∧
    1 ≤ (b.ganes : ℝ) ∧
    2 - τ ≤ (b.eta : ℝ) ∧
    p087Objective τ b = 2 + (τ + (b.eta : ℝ) * 2) := by
  rcases h with ⟨hx, hz, hzv, hxy, hv, hy, hoa, hga, heta⟩
  have hv1 : b.v = 1 := by
    rcases hv with hv0 | hv1
    · linarith only [hz, hzv, hv0]
    · exact hv1
  have hy1 : b.y = 1 := by
    rcases hy with hy0 | hy1
    · linarith only [hx, hxy, hy0]
    · exact hy1
  have hq : (0 : ℝ) ≤ (b.q : ℝ) := Nat.cast_nonneg _
  have hor : (0 : ℝ) ≤ (b.oroom : ℝ) := Nat.cast_nonneg _
  have hgr : (0 : ℝ) ≤ (b.groom : ℝ) := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ (b.w : ℝ) := Nat.cast_nonneg _
  have ho : 1 ≤ (b.oanes : ℝ) := by
    linarith only [hoa, hx, hy1, hq]
  have hg : 1 ≤ (b.ganes : ℝ) := by
    linarith only [hga, ho]
  refine ⟨ho, hg, ?_, ?_⟩
  · linarith only [heta, ho, hg, hor, hgr, hw]
  · have hinv : ((1 : ℝ) * (1 - 1 / 2))⁻¹ = 2 := by
      norm_num
    unfold p087Objective
    rw [hv1, hy1, div_eq_mul_inv, hinv]
    norm_num

theorem p087LowerBound (τ : ℝ) (b : P087Records)
    (h : p087Rows τ b) :
    4 ≤ p087Objective τ b := by
  obtain ⟨_, _, heta, hcost⟩ := p087Restriction τ b h
  have hn : (0 : ℝ) ≤ (b.eta : ℝ) := Nat.cast_nonneg _
  rw [hcost]
  linarith only [heta, hn]

-- 原稿确有可行提升。超额记录取任意满足其下限的自然数。
def p087Tight (k : ℕ) : P087Records where
  x := 1
  z := 1
  v := 1
  y := 1
  s := 0
  u := 0
  alpha := 0
  beta := 0
  q := 0
  oanes := 1
  oroom := 0
  w := 0
  ganes := 1
  groom := 0
  eta := k

theorem p087TightFeasible (τ : ℝ) (k : ℕ)
    (hk : 2 - τ ≤ (k : ℝ)) :
    p087Full τ (p087Tight k) := by
  norm_num [p087Full, p087Rows, p087Binary, p087Tight]
  linarith only [hk]

-- 固定外生阈值时的精确目标值投影，同时证明两个方向。
theorem p087ExactValues (τ v : ℝ) :
    (∃ b : P087Records, p087Full τ b ∧ p087Objective τ b = v) ↔
    ∃ k : ℕ, 2 - τ ≤ (k : ℝ) ∧ 2 + (τ + (k : ℝ) * 2) = v := by
  constructor
  · rintro ⟨b, hb, hv⟩
    obtain ⟨_, _, hk, he⟩ := p087Restriction τ b hb.1
    exact ⟨b.eta, hk, he.symm.trans hv⟩
  · rintro ⟨k, hk, hv⟩
    have hf := p087TightFeasible τ k hk
    have he := (p087Restriction τ (p087Tight k) hf.1).2.2.2
    exact ⟨p087Tight k, hf, he.trans hv⟩

theorem p087Sharp :
    ∃ b : P087Records, p087Full 2 b ∧ p087Objective 2 b = 4 := by
  apply (p087ExactValues 2 4).mpr
  exact ⟨0, by norm_num, by norm_num⟩

-- 对任意原始提升类型，必要条件只要求存在满足上述原稿行且忠实计价的记录。
-- 不要求公开计划决定这些隐藏记录，也不要求不同提升使用同一阈值。
def p087FaithfulFragment
    (m : ModelJudge.Model (Input p087Size) (Plan p087Size) (Value p087Size)) :
    Prop :=
  ∀ r : m.Raw p087Data, m.feasible p087Data r →
    ∃ (τ : ℝ) (b : P087Records),
      p087Rows τ b ∧ m.value p087Data r = p087Objective τ b

theorem verified :
    (WholeReference.model p087Size).accepts p087Data ∧
    (WholeReference.model p087Size).feasible p087Data p087Plan ∧
    (WholeReference.model p087Size).value p087Data p087Plan = 2 ∧
    PlanGraph.Reachable (WholeReference.model p087Size)
      p087Data p087Plan 2 ∧
    (∃ b : P087Records, p087Full 2 b ∧ p087Objective 2 b = 4) ∧
    ∀ m : ModelJudge.Model (Input p087Size) (Plan p087Size) (Value p087Size),
      p087FaithfulFragment m →
      (∀ (p : Plan p087Size) (v : ℝ),
        PlanGraph.Reachable m p087Data p v → 4 ≤ v) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model p087Size) m := by
  refine ⟨p087Accepts, p087Feasible, p087Value,
    p087ReferencePoint, p087Sharp, ?_⟩
  intro m hm
  have lower : ∀ (p : Plan p087Size) (v : ℝ),
      PlanGraph.Reachable m p087Data p v → 4 ≤ v := by
    intro p v hreach
    rcases hreach with ⟨r, hr, _, hv⟩
    obtain ⟨τ, b, hb, he⟩ := hm r hr
    rw [← hv, he]
    exact p087LowerBound τ b hb
  refine ⟨lower, ?_⟩
  intro hequiv
  have hreach := (hequiv.2 p087Data p087Accepts p087Plan 2).mp
    p087ReferencePoint
  have himpossible : (4 : ℝ) ≤ 2 := lower p087Plan 2 hreach
  norm_num at himpossible

end
#check _root_.verified
#print axioms verified
