import WholeReference
import PlanGraph
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: inParallel, binLine, invDomain, lineUndamaged, lineDamaged, lineNoHarden, switchUse, connectDef, loopParallel, loopRadial
-- CLAIM: 三母线四线路，指定三角回路为线路0、1、2，线路3与线路0平行。前三条损坏且不可加固，线路3完好，均无开关。参考模型接受该输入，零投资方案可行且费用为零。原式必要片段不存在任何运营提升，因此所有忠实满足该片段的模型均与参考模型的方案目标图不等价。
-- LINK: 原式loopParallel直接比较cnL，迫使损坏的线路0接通记录至少为完好平行线路3的接通记录。参考topology使用独立的cycleEdge记录，可以令线路0的回路记录为一而接通记录为零。下文保留原式的关联矩阵内积、二元记录及隐藏投资变量，未替换其回路约束。见证属于公开输入域，三相均存在，需求为零，供电比例均为一，热限额均为一，采用四边形，无需利用额外独立参数或输入域差异。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev p165Size : Parameter where
  buses := 3
  lines := 4
  commNodes := 1
  commEdges := 0
  generators := 0
  scenarios := 1
  cycles := 1
  polygon := 4

def p165Head (e : Fin 4) : Fin 3 :=
  if e = 1 then 1 else if e = 2 then 2 else 0

def p165Tail (e : Fin 4) : Fin 3 :=
  if e = 1 then 2 else if e = 2 then 0 else 1

def p165Triangle : Finset (Fin 4) := {0, 1, 2}

def p165On (e : Fin 4) : Bool :=
  if e = 3 then true else false

def p165Available : Edge p165Size → Bool
  | .inl e => p165On e
  | .inr _ => false

def p165Mark (e : Fin 4) : Bool :=
  if (p165Head e = p165Head 3 ∧ p165Tail e = p165Tail 3) ∨
     (p165Head e = p165Tail 3 ∧ p165Tail e = p165Head 3)
  then true else false

def p165Data : Input p165Size where
  head := p165Head
  tail := p165Tail
  wireHead := fun _ => 0
  wireTail := fun _ => 0
  dummy := 0
  controls := ∅
  genBus := fun _ => 0
  genControl := fun _ => 0
  switchControl := fun _ => 0
  newEdge := fun _ => false
  hardenable := fun _ => false
  oldSwitch := fun _ => false
  newSwitch := fun _ => false
  transformer := fun _ => false
  newGen := fun _ => false
  damaged := fun _ e => !(p165Available e)
  critical := fun _ => false
  cycle := fun _ => p165Triangle
  busPhase := fun _ => Finset.univ
  linePhase := fun _ => Finset.univ
  genPhase := fun _ => Finset.univ
  buildCost := fun _ => 1
  hardCost := fun _ => 1
  switchCost := fun _ => 1
  genCost := fun _ => 1
  cap := fun _ _ _ => 1
  demand := fun _ _ _ => 0
  criticalService := 1
  totalService := 1
  thermal := fun _ _ => 1
  lowShare := fun _ => 0
  highShare := fun _ => 1
  lowVolt := fun _ _ => 1
  highVolt := fun _ _ => 1
  resist := fun _ _ _ => 0
  react := fun _ _ _ => 0
  rootThree := Real.sqrt 3
  cosStep := 0
  sinStep := 1

def p165Plan : Plan p165Size where
  build := fun _ => false
  harden := fun _ => false
  switch := fun _ => false
  gen := fun _ => false

def p165State : WholeReference.State p165Size where
  available := p165Available
  harden := fun _ => false
  switch := fun _ => false
  gen := fun _ => false
  active := p165On
  cycleEdge := p165Mark
  direction := fun _ _ => false
  flow := fun _ _ _ => 0
  generation := fun _ _ _ => 0
  served := fun _ _ _ => 0
  voltage := fun _ _ => 1
  commFlow := fun _ => 0
  connected := fun _ => 0

def p165Decision : Decision p165Size where
  investment := p165Plan
  state := fun _ => p165State

-- 四边形的旋转参数满足参考模型所要求的最大余弦条件。
theorem p165Polygon : polygonData 4 0 1 := by
  refine ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [rotate], ?_⟩⟩
  intro a b hu ha _ hr
  have hs : (a * b) ^ 2 = 0 := by
    calc
      (a * b) ^ 2 =
          ((a ^ 2 + b ^ 2) ^ 2 - (rotate a b 4).1) / 8 := by
            simp only [rotate]
            ring
      _ = 0 := by
        rw [hu, hr]
        norm_num
  have hz : a * b = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hs
  rcases mul_eq_zero.mp hz with h | h
  · exact le_of_eq h
  · subst b
    by_contra hn
    have hp : 0 < a := lt_of_not_ge hn
    have hl : 0 < (1 - a) * (1 + a) :=
      mul_pos (sub_pos.mpr ha) (add_pos zero_lt_one hp)
    nlinarith only [hu, hl]

theorem p165Accepted : (model p165Size).accepts p165Data := by
  refine ⟨p165Polygon, Real.sqrt_nonneg 3,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ?_, ?_⟩
  · intro e
    have hne : ∀ f : Fin 4, p165Head f ≠ p165Tail f := by decide
    refine ⟨hne e, ?_⟩
    simp [p165Data]
  · intro g
    exact Fin.elim0 g

theorem p165Asset (s : Scenario p165Size) :
    asset p165Data p165Plan s p165State := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    simp only [p165Data, p165Plan, p165State]
    cases p165Available e <;> norm_num [WholeReference.bit]
  · intro e
    simp [p165Data, p165Plan, p165State, p165Available,
      WholeReference.bit]
  · intro w
    rfl
  · intro g
    exact Fin.elim0 g

theorem p165Balance : powerBalance p165Data p165State := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k a
    simp [p165Data, p165State, box]
  · intro g
    exact Fin.elim0 g
  · intro k a criticalOnly
    simp [p165Data, p165State]

theorem p165Control : control p165Data p165State := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [p165Data, p165State]
  · intro w
    exact Fin.elim0 w
  · intro e
    simp [p165Data]

-- 回路记录在指定三条边上依次为一、零、零。
-- 完好平行边的接通不要求损坏线路本身接通。
theorem p165Topology : topology p165Data p165State := by
  intro c
  constructor
  · have h0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
    have h1 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    have hcard : p165Triangle.card = 3 := by decide
    change (∑ e ∈ p165Triangle, WholeReference.bit (p165Mark e)) ≤
      (p165Triangle.card : ℝ) - 1
    rw [hcard]
    unfold p165Triangle
    rw [Finset.sum_insert h0, Finset.sum_insert h1,
      Finset.sum_singleton]
    change (1 : ℝ) + (0 + 0) ≤ ((3 : ℕ) : ℝ) - 1
    norm_num
  · intro e _ f h
    change WholeReference.bit (p165On f) ≤
      WholeReference.bit (p165Mark e)
    by_cases hf : f = (3 : Fin 4)
    · subst f
      change (p165Head e = p165Head 3 ∧ p165Tail e = p165Tail 3) ∨
        (p165Head e = p165Tail 3 ∧ p165Tail e = p165Head 3) at h
      have hm : p165Mark e = true := by
        unfold p165Mark
        exact if_pos h
      simp [p165On, hm]
    · cases p165Mark e <;>
        norm_num [p165On, hf, WholeReference.bit]

theorem p165Physics : physics p165Data p165State := by
  constructor
  · intro i k _
    norm_num [p165Data, p165State, box]
  · intro e k
    refine ⟨fun _ _ => rfl, ?_⟩
    intro _
    refine ⟨?_, ?_, ?_⟩
    · norm_num [p165Data, p165State, box, voltageDrop]
    · intro a
      norm_num [p165Data, p165State, box, WholeReference.bit]
    · intro n
      norm_num [p165Data, p165State, box]

theorem p165Feasible :
    (model p165Size).feasible p165Data p165Decision := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_⟩
  intro s
  exact ⟨p165Asset s, p165Balance, p165Control,
    p165Topology, p165Physics⟩

theorem p165Cost :
    (model p165Size).value p165Data p165Decision = (0 : ℝ) := by
  simp [model, p165Data, p165Decision, p165Plan,
    WholeReference.bit]

theorem p165Reachable :
    PlanGraph.Reachable (model p165Size) p165Data p165Plan (0 : ℝ) := by
  exact ⟨p165Decision, p165Feasible, rfl, p165Cost⟩

-- 公开端点函数对应原式frL、toL的零一关联矩阵。
-- 这里直接保留inParallel中的矩阵内积。
def p165Dot {p : Parameter} (u v : Line p → Bus p)
    (l m : Line p) : ℝ :=
  ∑ i : Bus p, (if u l = i then (1 : ℝ) else 0) *
    (if v m = i then (1 : ℝ) else 0)

theorem p165DotSame {p : Parameter} (u : Line p → Bus p)
    (l m : Line p) (h : u l = u m) :
    p165Dot u u l m = 1 := by
  unfold p165Dot
  rw [Finset.sum_eq_single (u m)]
  · simp [h]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

def p165Binary (x : ℝ) : Prop := x = 0 ∨ x = 1

-- 原式必要片段。prL按inParallel确定，lpE按给定回路成员关系确定。
-- exL取公开候选指示的反值，其余结构指示直接取相应布尔量的数值。
-- 投资xSw以及所有逐情景记录均在片段内部存在量化。
-- invDomain仅取其中的开关投资上界，其余未用约束可任意加强。
def p165Fragment {p : Parameter} (d : Input p) : Prop :=
  ∃ (prL : Line p → Line p → ℝ)
    (xSw : Line p → ℝ)
    (avL hrL usL cnL drP drQ : Scenario p → Line p → ℝ),
    (∀ l m, prL l m =
      if (p165Dot d.head d.head l m = 1 ∧
          p165Dot d.tail d.tail l m = 1) ∨
         (p165Dot d.head d.tail l m = 1 ∧
          p165Dot d.tail d.head l m = 1)
      then 1 else 0) ∧
    (∀ s l, p165Binary (avL s l) ∧
      p165Binary (hrL s l) ∧
      p165Binary (usL s l) ∧
      p165Binary (cnL s l) ∧
      p165Binary (drP s l) ∧
      p165Binary (drQ s l)) ∧
    (∀ l, xSw l ≤ WholeReference.bit (d.newSwitch l)) ∧
    (∀ s l, (WholeReference.bit (!(d.newEdge (.inl l))) = 1 ∧
      WholeReference.bit (d.damaged s (.inl l)) = 0) →
      avL s l = 1) ∧
    (∀ s l, WholeReference.bit (d.damaged s (.inl l)) = 1 →
      avL s l = hrL s l) ∧
    (∀ s l, WholeReference.bit (d.hardenable (.inl l)) = 0 →
      hrL s l = 0) ∧
    (∀ s l, usL s l ≤ WholeReference.bit (d.oldSwitch l) + xSw l) ∧
    (∀ s l, cnL s l = avL s l - usL s l) ∧
    (∀ s o l m, ((if l ∈ d.cycle o then (1 : ℝ) else 0) = 1 ∧
      prL l m = 1) → cnL s m ≤ cnL s l)

-- 一般性排除引理。任意同向平行线路对满足下列损坏与开关条件时，
-- 原式已经在所有隐藏变量上产生矛盾，无需固定投资方案或运营提升。
theorem p165Excluded {p : Parameter} (d : Input p)
    (s : Scenario p) (o : Fin p.cycles) (l m : Line p)
    (hmem : l ∈ d.cycle o)
    (hhead : d.head l = d.head m)
    (htail : d.tail l = d.tail m)
    (hdl : d.damaged s (.inl l) = true)
    (hhl : d.hardenable (.inl l) = false)
    (hex : d.newEdge (.inl m) = false)
    (hdm : d.damaged s (.inl m) = false)
    (hold : d.oldSwitch m = false)
    (hnew : d.newSwitch m = false) :
    ¬ p165Fragment d := by
  rintro ⟨prL, xSw, avL, hrL, usL, cnL, drP, drQ,
    hpr, hbin, hx, hu, hd, hh, hw, hc, hp⟩
  have heq : prL l m = 1 := by
    rw [hpr l m]
    exact if_pos (Or.inl ⟨p165DotSame d.head l m hhead,
      p165DotSame d.tail l m htail⟩)
  have hcmp : cnL s m ≤ cnL s l :=
    hp s o l m ⟨if_pos hmem, heq⟩
  have hlive : avL s m = 1 :=
    hu s m ⟨by simp [hex, WholeReference.bit],
      by simp [hdm, WholeReference.bit]⟩
  have hlost : avL s l = hrL s l :=
    hd s l (by simp [hdl, WholeReference.bit])
  have hzero : hrL s l = 0 :=
    hh s l (by simp [hhl, WholeReference.bit])
  have hinv := hx m
  rw [hnew] at hinv
  change xSw m ≤ 0 at hinv
  have huse := hw s m
  rw [hold] at huse
  change usL s m ≤ 0 + xSw m at huse
  rw [hc s m, hc s l, hlive, hlost, hzero] at hcmp
  have hbinary : usL s l = 0 ∨ usL s l = 1 :=
    (hbin s l).2.2.1
  rcases hbinary with h | h <;>
    linarith only [hcmp, hinv, huse, h]

theorem p165NoLift : ¬ p165Fragment p165Data := by
  have hmem : (0 : Fin 4) ∈ p165Triangle := by decide
  exact p165Excluded p165Data (0 : Fin 1) (0 : Fin 1)
    (0 : Fin 4) (3 : Fin 4) hmem
    rfl rfl rfl rfl rfl rfl rfl rfl

-- 对任何原始决策类型及任何隐藏变量编码，忠实实现上述必要片段
-- 都会使该输入的整个方案目标图为空。参考图则包含明确的零费用点。
theorem verified :
    (model p165Size).accepts p165Data ∧
    PlanGraph.Reachable (model p165Size) p165Data p165Plan (0 : ℝ) ∧
    (¬ p165Fragment p165Data) ∧
    ∀ M : ModelJudge.Model (Input p165Size) (Plan p165Size) (Value p165Size),
      (∀ y : M.Raw p165Data, M.feasible p165Data y →
        p165Fragment p165Data) →
      (∀ q z, ¬ PlanGraph.Reachable M p165Data q z) ∧
      ¬ PlanGraph.Equivalent (model p165Size) M := by
  refine ⟨p165Accepted, p165Reachable, p165NoLift, ?_⟩
  intro M hfaithful
  have hempty : ∀ q z, ¬ PlanGraph.Reachable M p165Data q z := by
    intro q z
    rintro ⟨y, hy, _, _⟩
    exact p165NoLift (hfaithful y hy)
  refine ⟨hempty, ?_⟩
  intro hequiv
  exact hempty p165Plan (0 : ℝ)
    ((hequiv.2 p165Data p165Accepted p165Plan (0 : ℝ)).mp p165Reachable)

end
#check _root_.verified
#print axioms verified
