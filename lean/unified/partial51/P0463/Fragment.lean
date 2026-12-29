import WholeReference
import PlanGraph
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- TYPE: necessary
-- IDS: in_muReq, in_timing, def_theta, def_mu, def_muCp, def_muStar, def_K, def_kStar, def_muBar, in_bound_ok, def_QBar, in_denom, def_NMin, con_xdom, con_count, con_cover, def_T, def_edgeT, def_cT, obj
-- CLAIM: 单车库、单卫星、单客户、单结果，需求和权重均为1，容量为2和1，概率水平及边费均为1。参考接受该输入，单棵配送树可行且成本为2。固定独立系数为1或3时原式门槛分别为1和2。证明任意满足原式二元选择及计数片段且该系数大于2的模型均与参考图不等价。
-- LINK: 该见证的全部公开数据满足自备实例范围及均值下标共识。独立的muReq不是公开接口字段，分别在选择前固定，不能作为决策。对任意有限树表消去二元变量，保留搜索、非零分母和整数上取整。另证明系数总和等于均值总和时的全域图等价，故不把缺失字段本身当作无条件不等价的证明。

open AgreedTourCount
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def p463Minimum {p : Parameter} (d : Input p) (u : C p → ℝ) (q : ℝ) : ℤ :=
  ⌈(∑ i, u i) / ((theta d : ℝ) * q)⌉

def p463Count {p : Parameter} (d : Input p) (u : C p → ℝ) (k : ℕ) : Prop :=
  ∃ (q : ℝ) (n : ℤ),
    scan d q ∧ (theta d : ℝ) * q ≠ 0 ∧
    n = p463Minimum d u q ∧ n ≤ (k : ℤ)

-- T在选择前固定。这里只使用适用于任意有限T的原式计数片段。
def p463Rows {p : Parameter} (d : Input p) (u : C p → ℝ)
    (ts a : Plan p) : Prop :=
  ∃ x : Tree p → ℕ,
    (∀ t ∈ ts, x t = 0 ∨ x t = 1) ∧
    ts.filter (fun t => x t = 1) = a ∧
    p463Count d u (∑ t ∈ ts, x t)

theorem p463BinarySum {p : Parameter} (ts : Plan p) (x : Tree p → ℕ)
    (hx : ∀ t ∈ ts, x t = 0 ∨ x t = 1) :
    (∑ t ∈ ts, x t) = (ts.filter (fun t => x t = 1)).card := by
  calc
    (∑ t ∈ ts, x t) =
        ∑ t ∈ ts, if x t = 1 then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          rcases hx t ht with h | h <;> simp [h]
    _ = (ts.filter (fun t => x t = 1)).card := by
          rw [← Finset.sum_filter]
          simp

theorem p463Projection {p : Parameter} (d : Input p) (u : C p → ℝ)
    (ts a : Plan p) :
    p463Rows d u ts a ↔ a ⊆ ts ∧ p463Count d u a.card := by
  constructor
  · rintro ⟨x, hx, ha, hc⟩
    rw [p463BinarySum ts x hx, ha] at hc
    refine ⟨?_, hc⟩
    rw [← ha]
    exact Finset.filter_subset _ _
  · rintro ⟨hsub, hc⟩
    let x : Tree p → ℕ := fun t => if t ∈ a then 1 else 0
    have hx : ∀ t ∈ ts, x t = 0 ∨ x t = 1 := by
      intro t _
      by_cases h : t ∈ a <;> simp [x, h]
    have ha : ts.filter (fun t => x t = 1) = a := by
      ext t
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, ht⟩
        by_contra hn
        simp [x, hn] at ht
      · intro ht
        exact ⟨hsub ht, by simp [x, ht]⟩
    refine ⟨x, hx, ha, ?_⟩
    rw [p463BinarySum ts x hx, ha]
    exact hc

theorem p463ScanUnique {p : Parameter} {d : Input p} {q r : ℝ}
    (hq : scan d q) (hr : scan d r) : q = r := by
  obtain ⟨_, _, ⟨s, hs, hps⟩, _⟩ := hq.1
  obtain ⟨_, _, ⟨t, ht, hpt⟩, _⟩ := hr.1
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hps) (hr.2 s (by rw [hs]; exact h))
  · apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hpt) (hq.2 t (by rw [ht]; exact h))

theorem p463CountAt {p : Parameter} {d : Input p} {q : ℝ}
    (u : C p → ℝ) (k : ℕ)
    (hs : scan d q) (hd : (theta d : ℝ) * q ≠ 0) :
    p463Count d u k ↔
      (∑ i, u i) / ((theta d : ℝ) * q) ≤ (k : ℝ) := by
  have he : p463Minimum d u q ≤ (k : ℤ) ↔
      (∑ i, u i) / ((theta d : ℝ) * q) ≤ (k : ℝ) := by
    simp [p463Minimum, Int.ceil_le]
  constructor
  · rintro ⟨r, n, hr, _, hn, hk⟩
    have h : r = q := p463ScanUnique hr hs
    subst r
    rw [hn] at hk
    exact he.mp hk
  · intro hk
    exact ⟨q, p463Minimum d u q, hs, hd, rfl, he.mpr hk⟩

-- 以被选树集合表示二元选择的支集，完整树集合由valid逐树刻画。
-- 每棵合格树中每个客户至多出现一次，故visits恰为原式覆盖系数。
def p463Model (p : Parameter) (u : Input p → C p → ℝ) :
    ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d a =>
    (∀ t ∈ a, valid d t) ∧
    (∀ c, (∑ t ∈ a, visits t c) = 1) ∧
    p463Count d (u d) a.card
  observe := fun _ a => a
  value := fun d a => ∑ t ∈ a, treeCost d t
  sense := .min

theorem p463NatCeiling {z : ℝ} {n : ℕ} (k : ℕ) (h : ceiling z n) :
    n ≤ k ↔ z ≤ (k : ℝ) := by
  constructor
  · intro hnk
    exact h.1.trans (by exact_mod_cast hnk)
  · intro hz
    rcases h.2 with hn | hn
    · rw [hn]
      exact Nat.zero_le _
    · by_contra hnk
      have hs : k + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge hnk)
      have hr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hs
      linarith

-- 这是额外输入关系成立时的转移定理，不把该关系加入原稿。
theorem p463Matched (p : Parameter) (u : Input p → C p → ℝ)
    (hu : ∀ d, (WholeReference.model p).accepts d →
      (∑ i, u d i) = quantity d Finset.univ) :
    PlanGraph.Equivalent (WholeReference.model p) (p463Model p u) := by
  refine ⟨rfl, ?_⟩
  intro d hd a v
  have hsum := hu d hd
  obtain ⟨_, _, _, hse, hcap, _, _, _, _, _, q, n, hq, hs, hc⟩ := hd
  have ht : 0 < theta d := Nat.div_pos (Nat.le_of_lt hcap) hse
  have htr : (0 : ℝ) < (theta d : ℝ) := by exact_mod_cast ht
  have key (r : ℝ) (m k : ℕ) (hp : 0 < r)
      (hscan : scan d r) (hcons : consensus d r m) :
      p463Count d (u d) k ↔ m ≤ k := by
    rw [p463CountAt (u d) k hscan (mul_ne_zero htr.ne' hp.ne'), hsum]
    exact (p463NatCeiling k hcons.1).symm
  constructor
  · rintro ⟨b, hb, ho, hv⟩
    obtain ⟨hvalid, hcover, r, m, hp, hscan, hcons, hk⟩ := hb
    exact ⟨b, ⟨hvalid, hcover, (key r m _ hp hscan hcons).mpr hk⟩, ho, hv⟩
  · rintro ⟨b, hb, ho, hv⟩
    obtain ⟨hvalid, hcover, hk⟩ := hb
    exact ⟨b, ⟨hvalid, hcover, q, n, hq, hs, hc,
      (key q n _ hq hs hc).mp hk⟩, ho, hv⟩

abbrev p463Param : Parameter := ⟨1, 1, 1, 1⟩

def p463Data : Input p463Param :=
  ⟨2, 1, 1, fun _ => 1, fun _ _ => 1, fun _ => 1⟩

def p463Loaded : Tree p463Param :=
  ⟨0, [(0, {[0]})]⟩

def p463Bare : Tree p463Param :=
  ⟨0, [(0, ∅)]⟩

def p463Single : Plan p463Param := {p463Loaded}

def p463Both : Plan p463Param := {p463Bare, p463Loaded}

def p463Fixed (r : ℝ) :
    ModelJudge.Model (Input p463Param) (Plan p463Param) ℝ :=
  p463Model p463Param (fun _ _ => r)

theorem p463CustUniv :
    (Finset.univ : Finset (C p463Param)) = {0} := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi]

theorem p463OutUniv :
    (Finset.univ : Finset (O p463Param)) = {0} :=
  p463CustUniv

theorem p463Mean (i : C p463Param) : mean p463Data i = 1 := by
  rw [mean, p463OutUniv, Finset.sum_singleton]
  norm_num [p463Data]

theorem p463Total : quantity p463Data Finset.univ = 1 := by
  rw [quantity, p463CustUniv, Finset.sum_singleton, p463Mean]

theorem p463Prob : probability p463Data {0} = 1 := by
  unfold probability
  rw [p463OutUniv]
  norm_num [p463Data]

theorem p463Theta : theta p463Data = 2 := by
  decide

theorem p463Level : p463Data.level = 1 := rfl

theorem p463Scan : scan p463Data 1 := by
  constructor
  · refine ⟨0, ?_, ⟨{0}, ?_, le_of_eq p463Prob.symm⟩, ?_⟩
    · rw [p463Total]
      norm_num
    · rw [quantity, Finset.sum_singleton, p463Mean]
    · intro j hj
      exact (Nat.not_lt_zero j hj).elim
  · intro s hs
    by_cases hm : (0 : C p463Param) ∈ s
    · have he : s = Finset.univ := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        simp [hi, hm]
      rw [he, p463Total] at hs
      exact (lt_irrefl _ hs).elim
    · have he : s = ∅ := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        simp [hi, hm]
      norm_num [he, quantity] at hs

theorem p463Den : (theta p463Data : ℝ) * 1 ≠ 0 := by
  norm_num [p463Theta]

theorem p463Consensus : consensus p463Data 1 1 := by
  constructor
  · rw [p463Total, p463Theta]
    norm_num [ceiling]
  · intro c
    rw [p463Mean, p463Theta]
    norm_num [ceiling, p463Param]

theorem p463Accepted :
    (WholeReference.model p463Param).accepts p463Data := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    zero_le_one, le_rfl, ?_, fun _ => zero_lt_one,
    fun _ _ => zero_lt_one, 1, 1, zero_lt_one, p463Scan, p463Consensus⟩
  simp [p463OutUniv, p463Data]

theorem p463LoadedVisits (c : C p463Param) :
    visits p463Loaded c = 1 := by
  have hc : c = 0 := Subsingleton.elim _ _
  subst c
  decide

theorem p463BareVisits (c : C p463Param) :
    visits p463Bare c = 0 := by
  simp [visits, p463Bare]

theorem p463LoadedValid : valid p463Data p463Loaded := by
  refine ⟨by decide, by decide, by decide,
    fun c => le_of_eq (p463LoadedVisits c), ?_⟩
  intro stop hstop r hr
  have he : stop = (0, {[(0 : C p463Param)]}) := by
    simpa [p463Loaded] using hstop
  subst stop
  have hr' : r = [0] := Finset.mem_singleton.mp hr
  subst r
  refine ⟨by decide, by decide, ?_⟩
  have hset : ([(0 : C p463Param)]).toFinset = {0} := by decide
  rw [hset, p463Prob, p463Level]

theorem p463BareValid : valid p463Data p463Bare := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro c
    rw [p463BareVisits]
    exact Nat.zero_le _
  · simp [p463Bare]

-- 无向边按集合计费。载客树只有两条不同边，空附属树只有一条。
theorem p463LoadedCost : treeCost p463Data p463Loaded = 2 := by
  have he : (treeEdges p463Loaded).card = 2 := by decide
  change (∑ _e ∈ treeEdges p463Loaded, (1 : ℝ)) = 2
  norm_num [Finset.sum_const, he, nsmul_eq_mul]

theorem p463BareCost : treeCost p463Data p463Bare = 1 := by
  have he : (treeEdges p463Bare).card = 1 := by decide
  change (∑ _e ∈ treeEdges p463Bare, (1 : ℝ)) = 1
  norm_num [Finset.sum_const, he, nsmul_eq_mul]

theorem p463Feasible :
    (WholeReference.model p463Param).feasible p463Data p463Single := by
  refine ⟨?_, ?_, 1, 1, zero_lt_one, p463Scan, p463Consensus, ?_⟩
  · intro t ht
    have he : t = p463Loaded := Finset.mem_singleton.mp ht
    subst t
    exact p463LoadedValid
  · intro c
    simp [p463Single, p463LoadedVisits]
  · simp [p463Single]

theorem p463Value :
    (∑ t ∈ p463Single, treeCost p463Data t) = 2 := by
  simp [p463Single, p463LoadedCost]

theorem p463Reach :
    PlanGraph.Reachable (WholeReference.model p463Param)
      p463Data p463Single 2 := by
  exact ⟨p463Single, p463Feasible, rfl, p463Value⟩

theorem p463MinValues :
    p463Minimum p463Data (fun _ => 1) 1 = 1 ∧
    p463Minimum p463Data (fun _ => 3) 1 = 2 := by
  constructor <;> unfold p463Minimum <;>
    rw [p463CustUniv, Finset.sum_singleton, p463Theta, Int.ceil_eq_iff] <;>
    norm_num

theorem p463CountTest (u : C p463Param → ℝ) :
    p463Count p463Data u p463Single.card ↔ u 0 ≤ 2 := by
  rw [p463CountAt u p463Single.card p463Scan p463Den,
    p463CustUniv, Finset.sum_singleton, p463Theta]
  norm_num [p463Single]
  constructor
  · intro h
    linarith
  · intro h
    linarith

-- 对该公开方案给出完整的系数与目标值判据。
theorem p463FrozenIff (r v : ℝ) :
    PlanGraph.Reachable (p463Fixed r) p463Data p463Single v ↔
      r ≤ 2 ∧ v = 2 := by
  constructor
  · rintro ⟨a, ha, ho, hv⟩
    change a = p463Single at ho
    subst a
    exact ⟨(p463CountTest (fun _ => r)).mp ha.2.2, hv.symm.trans p463Value⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨p463Single, ⟨p463Feasible.1, p463Feasible.2.1,
      (p463CountTest (fun _ => r)).mpr hr⟩, rfl, p463Value⟩

theorem p463ThreeBoth :
    PlanGraph.Reachable (p463Fixed 3) p463Data p463Both 3 := by
  have hne : p463Bare ≠ p463Loaded := by decide
  refine ⟨p463Both, ⟨?_, ?_, ?_⟩, rfl, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · subst t
      exact p463BareValid
    · have he : t = p463Loaded := Finset.mem_singleton.mp h
      subst t
      exact p463LoadedValid
  · intro c
    simp [p463Both, hne, p463BareVisits, p463LoadedVisits]
  · refine ⟨1, 2, p463Scan, p463Den, p463MinValues.2.symm, ?_⟩
    norm_num [p463Both, hne]
  · change (∑ t ∈ p463Both, treeCost p463Data t) = 3
    norm_num [p463Both, hne, p463BareCost, p463LoadedCost]

-- 即便允许每个隐藏可行解提供任意有限树表，二元计数仍排除所有该方案的提升。
theorem p463Exclusion (u : C p463Param → ℝ) (hu : 2 < u 0)
    (m : ModelJudge.Model (Input p463Param) (Plan p463Param) ℝ)
    (hf : ∀ x : m.Raw p463Data, m.feasible p463Data x →
      ∃ ts : Plan p463Param, p463Rows p463Data u ts (m.observe p463Data x)) :
    ¬ PlanGraph.Equivalent (WholeReference.model p463Param) m := by
  intro he
  obtain ⟨x, hx, ho, _⟩ :=
    (he.2 p463Data p463Accepted p463Single 2).mp p463Reach
  obtain ⟨ts, ht⟩ := hf x hx
  have hk := ((p463Projection p463Data u ts (m.observe p463Data x)).mp ht).2
  rw [ho] at hk
  exact (not_le_of_gt hu) ((p463CountTest u).mp hk)

theorem verified :
    (WholeReference.model p463Param).accepts p463Data ∧
    (WholeReference.model p463Param).feasible p463Data p463Single ∧
    PlanGraph.Reachable (WholeReference.model p463Param)
      p463Data p463Single 2 ∧
    p463Minimum p463Data (fun _ => 1) 1 = 1 ∧
    p463Minimum p463Data (fun _ => 3) 1 = 2 ∧
    PlanGraph.Reachable (p463Fixed 1) p463Data p463Single 2 ∧
    (∀ v : ℝ, ¬ PlanGraph.Reachable (p463Fixed 3) p463Data p463Single v) ∧
    PlanGraph.Reachable (p463Fixed 3) p463Data p463Both 3 ∧
    (¬ PlanGraph.Equivalent (WholeReference.model p463Param) (p463Fixed 3)) ∧
    (∀ (u : C p463Param → ℝ), 2 < u 0 →
      ∀ m : ModelJudge.Model (Input p463Param) (Plan p463Param) ℝ,
        (∀ x : m.Raw p463Data, m.feasible p463Data x →
          ∃ ts : Plan p463Param,
            p463Rows p463Data u ts (m.observe p463Data x)) →
        ¬ PlanGraph.Equivalent (WholeReference.model p463Param) m) ∧
    (∀ (p : Parameter) (u : Input p → C p → ℝ),
      (∀ d, (WholeReference.model p).accepts d →
        (∑ i, u d i) = quantity d Finset.univ) →
      PlanGraph.Equivalent (WholeReference.model p) (p463Model p u)) := by
  have hnone : ∀ v : ℝ,
      ¬ PlanGraph.Reachable (p463Fixed 3) p463Data p463Single v := by
    intro v hv
    have h := ((p463FrozenIff 3 v).mp hv).1
    norm_num at h
  refine ⟨p463Accepted, p463Feasible, p463Reach,
    p463MinValues.1, p463MinValues.2, ?_, hnone, p463ThreeBoth,
    ?_, p463Exclusion, p463Matched⟩
  · exact (p463FrozenIff 1 2).mpr ⟨by norm_num, rfl⟩
  · intro he
    exact hnone 2 ((he.2 p463Data p463Accepted p463Single 2).mp p463Reach)

end
#check _root_.verified
#print axioms verified
