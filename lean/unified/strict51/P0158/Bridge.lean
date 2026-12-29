import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 三站双向各一班，站号减一，d、η、κ、b 对应 start、short、turn、board；单情景零需求下按交路端点计算 LP、LB，原稿 Z 为 4/3，参考 score 为 2。
-- ROWS: d_ox,d_ex,d_na,d_nta,d_bt,d_eq,d_el,d_ntb,d_lfb,c_bt,c_on,d_fl,d_lp,d_lb,o_z
-- CAVEAT: 两方向物理站序反向且全站设车场，按到达率给数；仅取始端流量等式，未注明的队列分支及其余隐藏条件任意补全，反例限于该合法输入。
open scoped BigOperators

abbrev Rail158Model := ModelJudge.Model
  (Input p158Param) (Plan p158Param) (Value p158Param)

abbrev Rail158Station := Station p158Param

def rail158Origin (q : Plan p158Param) (a : Dir) : Nat :=
  1 + (if q.short a 0 then 1 else 0) *
    (p158Input.shortStart a).val

def rail158End (q : Plan p158Param) (a : Dir) : Nat :=
  3 - (if q.short a 0 then 1 else 0) *
    (3 - ((p158Input.shortEnd a).val + 1))

def rail158Sites (q : Plan p158Param) (a : Dir) :
    Finset Rail158Station :=
  Finset.univ.filter fun s =>
    rail158Origin q a ≤ s.val + 1 ∧ s.val + 1 < rail158End q a

-- 原稿站号为 s.val+1。短交路始端为 1，末端为 2，
-- 故两个指标的半开求和区间都只含 Lean 站号 0。
theorem rail158SitesShort (q : Plan p158Param) (a : Dir)
    (h : q.short a 0 = true) :
    rail158Sites q a = {0} := by
  have ho : rail158Origin q a = 1 := by
    unfold rail158Origin
    rw [h]
    rfl
  have he : rail158End q a = 2 := by
    unfold rail158End
    rw [h]
    rfl
  have hs : ∀ s : Fin 3,
      (1 ≤ s.val + 1 ∧ s.val + 1 < 2) ↔ s = 0 := by
    decide
  ext s
  simp only [rail158Sites, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, ho, he]
  exact hs s

def rail158Board (q : Plan p158Param) (a : Dir)
    (s : Rail158Station) : ℝ :=
  ∑ c : WholeReference.Class, ∑ j : Rail158Station,
    q.board 0 a 0 s j c

-- 类别 0、1、2 分别为 D、L、W。保留原稿的目的地严格晚于本站条件。
def rail158Eligible (q : Plan p158Param) (a : Dir)
    (s j : Rail158Station) (c : WholeReference.Class) : ℝ :=
  if q.short a 0 then
    (if p158Input.shortStart a ≤ s ∧ s < p158Input.shortEnd a ∧ s < j
      then 1 else 0) *
    (if c = 0 ∨ c = 2 then 1 else 0)
  else
    if s.val + 1 < 3 ∧ s < j then 1 else 0

def rail158Waiting (q : Plan p158Param) (qh : Pax p158Param)
    (a : Dir) (s : Rail158Station) : ℝ :=
  ∑ c : WholeReference.Class, ∑ j : Rail158Station,
    rail158Eligible q a s j c * qh 0 a 0 s j c

def rail158Load (n : Riders p158Param) (a : Dir)
    (s : Rail158Station) : ℝ :=
  (∑ j : Rail158Station, n 0 a 0 s j) / p158Input.capacity

-- 本输入长短交路均从站号 0 始发，故 d_na 的始端分支总是适用。
-- 每方向仅一班、仅一个情景，直接实例化相应的两个单元素求和。
def rail158Rows (q : Plan p158Param) (z : ℝ) : Prop :=
  ∃ (pre n : Riders p158Param) (qh : Pax p158Param)
    (f lp lb : ℝ),
    (∀ (a : Dir) (j : Rail158Station), pre 0 a 0 0 j = 0) ∧
    (∀ (a : Dir) (j : Rail158Station),
      n 0 a 0 0 j = pre 0 a 0 0 j +
        ∑ c : WholeReference.Class, q.board 0 a 0 0 j c) ∧
    (∀ a : Dir, rail158Board q a 0 =
      min (p158Input.capacity - ∑ j : Rail158Station, pre 0 a 0 0 j)
        (rail158Waiting q qh a 0)) ∧
    f = (1 + 1 : ℝ) -
      (bit (q.turn 0 1 0 0) + bit (q.turn 1 0 0 0)) ∧
    lp = (∑ a : Dir, ∑ s ∈ rail158Sites q a,
      (max 0 (rail158Load n a s - p158Input.highLoad) +
       p158Input.underuse * max 0 (p158Input.lowLoad - rail158Load n a s))) ∧
    lb = (∑ a : Dir, ∑ s ∈ rail158Sites q a,
      (rail158Waiting q qh a s - rail158Board q a s)) ∧
    z = p158Input.probability 0 *
      (((p158Input.weight 0 / p158Input.scale 0) * lp +
        (p158Input.weight 1 / p158Input.scale 1) * lb +
        (p158Input.weight 2 / p158Input.scale 2) * f) /
       (p158Input.weight 0 + p158Input.weight 1 + p158Input.weight 2))

theorem rail158Necessary (q : Plan p158Param) (z : ℝ)
    (h : rail158Rows q z) : p158Fragment q z := by
  intro hshort
  obtain ⟨pre, n, qh, f, lp, lb, hp, hn, hm, hf, hlp, hlb, hz⟩ := h
  have sites (a : Dir) : rail158Sites q a = {0} :=
    rail158SitesShort q a (hshort a)
  -- 将隐藏的逐站向量投影到唯一计分站，分别求和得到上下客前后总人数。
  refine ⟨(fun a j => pre 0 a 0 0 j),
    (fun a j => n 0 a 0 0 j),
    (fun a => ∑ j : Rail158Station, pre 0 a 0 0 j),
    (fun a => ∑ j : Rail158Station, n 0 a 0 0 j),
    (fun a => rail158Load n a 0),
    (fun a => rail158Board q a 0),
    (fun a => rail158Waiting q qh a 0),
    f, lp, lb, hp, (fun _ => rfl), hn, (fun _ => rfl),
    (fun _ => rfl), (fun _ => rfl), hm, hf, ?_, ?_, hz⟩
  · simp only [sites, Finset.sum_singleton] at hlp
    exact hlp
  · simp only [sites, Finset.sum_singleton] at hlb
    exact hlb

def rail158Candidate (m : Rail158Model) : Rail158Model :=
  Bound.atInput m p158Input rail158Rows

-- 零上客使始端在车人数为零，且 0=min(1,E) 强制 E=0。
-- 每方向仅一次单位低载惩罚，车底数为 2，故原稿目标为 (2+0+2)/3。
-- 参考模型每方向另计第二站，已由 p158Reachable 核验同一公开方案的值为 2。
theorem strictResult : ∀ m : Rail158Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p158Param)
      (rail158Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified (rail158Candidate m)
  intro x hx
  exact rail158Necessary _ _ (Bound.rowHolds m p158Input rail158Rows x hx)

end
#print axioms strictResult
