import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open TwoWaveKitchen
open scoped BigOperators
namespace Kitchen
set_option maxHeartbeats 250000
variable {p : GParam}
abbrev Data (p : GParam) := Plan p × (W p → ℕ → I p → Job p) × (W p → ℕ → I p → ℝ) × (W p → ℕ → Resource → T p → ℝ)
abbrev last (d : Input p) (w : W p) := (d.orders w).card + 1
abbrev prior (d : Input p) (w : W p) (i j : I p) :=
  j ∈ d.orders w ∧ (d.release j < d.release i ∨ (d.release j = d.release i ∧ j < i))
def rank (d : Input p) (w : W p) (i : I p) :=
  (∑ j : I p, if prior d w i j then (1:ℝ) else 0) + 1
abbrev seen (d : Input p) (w : W p) (n : ℕ) (i : I p) := i ∈ d.orders w ∧ rank d w i ≤ (n:ℝ)
def tick (d : Input p) (w : W p) (n : ℕ) :=
  if n = last d w then d.capture else
    ∑ i : I p, if i ∈ d.orders w ∧ rank d w i = (n:ℝ) then d.release i else 0
abbrev ontrip (j : Job p) (v : Resource) (t : T p) :=
  j.vehicle = v ∧ (j.depart.val : ℝ) = (t.val:ℝ)
abbrev jOf (x : Data p) := x.2.1
abbrev st (x : Data p) (w : W p) (n : ℕ) (i : I p) : ℝ := (jOf x w n i).start.val
abbrev dp (x : Data p) (w : W p) (n : ℕ) (i : I p) : ℝ := (jOf x w n i).depart.val
abbrev ar (x : Data p) := x.2.2.1
abbrev rt (x : Data p) := x.2.2.2
def rows (d : Input p) (x : Data p) :=
  (∀ w v n, n ≤ last d w ∧ n ≤ last d v ∧ tick d w n = tick d v n ∧
    (∀ i, seen d w n i ↔ seen d v n i) ∧ (if n = 0 then True else
      ∀ i, seen d w (n-1) i → jOf x w (n-1) i = jOf x v (n-1) i) →
    ∀ i, seen d w n i → jOf x w n i = jOf x v n i) ∧
  (∀ w n i, n ≤ last d w ∧ seen d w n i → st x w n i ≥ 1 ∧ st x w n i ≥ d.release i ∧
    dp x w n i ≥ d.capture ∧ dp x w n i ≥ d.release i ∧ dp x w n i ≥ tick d w n) ∧
  (∀ w n i, (n ≤ last d w ∧ seen d w n i) ∧ n > 0 ∧ seen d w (n-1) i →
    (st x w (n-1) i ≤ tick d w n → st x w (n-1) i = st x w n i) ∧
    (st x w n i < tick d w n → st x w (n-1) i = st x w n i)) ∧
  (∀ w n i, n ≤ last d w ∧ seen d w n i → ¬(st x w n i ≥ tick d w n ∧ st x w n i ≤ d.release i) ∧
    (n > 0 ∧ n ≤ (d.orders w).card → ¬(dp x w n i ≥ tick d w n ∧ dp x w n i ≤ d.release i))) ∧
  (∀ w n i j, (n ≤ last d w ∧ seen d w n i) ∧ seen d w n j ∧ i ≠ j ∧ d.cook i = d.cook j →
    st x w n i ≠ st x w n j) ∧
  (∀ w n i, n ≤ last d w ∧ seen d w n i → st x w n i + 1 ≤ dp x w n i) ∧
  (∀ w n, n ≤ last d w →
    (∀ i, seen d w n i → (ar x w n i ≥ tick d w n ∧ ar x w n i ≤ p.horizon) ∧
      ar x w n i - (st x w n i + 1) ≤ d.fresh (d.cook i)) ∧
    (∀ v t, (t.val:ℝ) ≥ tick d w n → rt x w n v t ≥ tick d w n ∧ rt x w n v t ≤ p.horizon)) ∧
  (∀ w n i v t, (n ≤ last d w ∧ (t.val:ℝ) ≥ tick d w n) ∧ seen d w n i →
    ar x w n i ≥ (if ontrip (jOf x w n i) v t then (t.val:ℝ) else 0) + d.outTime i ∧
    rt x w n v t ≥ ar x w n i + d.backTime i - (if ¬ontrip (jOf x w n i) v t then (p.horizon:ℝ) else 0)) ∧
  (∀ w n i v t u, (n ≤ last d w ∧ (t.val:ℝ) ≥ tick d w n) ∧ seen d w n i ∧ (u.val:ℝ) ≥ tick d w n ∧ u < t →
    rt x w n v u ≤ (if ontrip (jOf x w n i) v t then (t.val:ℝ) else p.horizon)) ∧
  (∀ w n v t, n ≤ last d w ∧ (t.val:ℝ) ≥ tick d w n →
    (∑ i : I p, if seen d w n i ∧ ontrip (jOf x w n i) v t then (1:ℝ) else 0) ≤ min 1 (d.capacity:ℝ)) ∧
  (∀ w n i j (t : T p), (n ≤ last d w ∧ (t.val:ℝ) ≥ tick d w n) ∧ seen d w n i ∧ seen d w n j ∧ i ≠ j →
    ar x w n j - ar x w n i ≥ d.between i j - p.horizon) ∧
  (∀ w v, (∀ i, i ∈ d.orders w ∧ d.release i < 1 ↔ i ∈ d.orders v ∧ d.release i < 1) →
    ∀ i, i ∈ d.orders w ∧ st x w (last d w) i = 1 ↔ i ∈ d.orders v ∧ st x v (last d v) i = 1) ∧
  (∀ w i, x.1 w i = (if i ∈ d.orders w then some (jOf x w (last d w) i) else none))

theorem verbatim (d : Input p) (x : Data p) : (submitted p).feasible d x ↔ rows d x := Iff.rfl

abbrev ok (d : Input p) := (model p).accepts d
abbrev valid (d : Input p) (y : Decision p) := (model p).feasible d y
def nr (d : Input p) (w : W p) (i : I p) := (Finset.univ.filter (prior d w i)).card+1
theorem cardSum (P : I p → Prop) [DecidablePred P] :
    (∑ j, if P j then (1:ℝ) else 0) = ((Finset.univ.filter P).card:ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
theorem rankEq (d : Input p) (w : W p) (i : I p) : rank d w i = (nr d w i:ℝ) := by
  unfold rank nr
  rw [cardSum, Nat.cast_add, Nat.cast_one]
theorem rankLe (d : Input p) {w : W p} {i : I p} (hi : i ∈ d.orders w) :
    nr d w i ≤ (d.orders w).card := by
  apply Finset.card_lt_card
  refine ⟨fun j hj => (Finset.mem_filter.mp hj).2.1, ?_⟩
  intro h
  rcases (Finset.mem_filter.mp (h hi)).2.2 with h'|h'
  · exact lt_irrefl _ h'
  · exact lt_irrefl _ h'.2
theorem seenAll (d : Input p) (w : W p) (i : I p) :
    seen d w (last d w) i ↔ i ∈ d.orders w := by
  refine ⟨And.left, fun hi => ⟨hi,?_⟩⟩
  rw [rankEq]
  exact Nat.cast_le.mpr ((rankLe d hi).trans (Nat.le_succ _))
theorem rankMono (d : Input p) {w : W p} {i j : I p} (hi : i ∈ d.orders w)
    (lt : d.release i < d.release j) : nr d w i < nr d w j := by
  apply Nat.succ_lt_succ
  apply Finset.card_lt_card
  constructor
  · intro k hk
    obtain ⟨hk,hk',hk''⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk,hk',.inl (lt_of_le_of_lt
      (hk''.elim le_of_lt (fun he => he.1.le)) lt)⟩
  · intro h
    have h' := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi,.inl lt⟩))).2.2
    exact h'.elim (lt_irrefl _) (fun he => lt_irrefl _ he.2)
theorem tickCases {d : Input p} (h : ok d) (w : W p) (n : ℕ) :
    (tick d w n = d.capture ∧ n = last d w) ∨ tick d w n = 0 ∨
    ∃ j ∈ d.orders w, tick d w n = d.release j ∧ nr d w j = n := by
  unfold tick
  split_ifs with he
  · exact .inl ⟨rfl,he⟩
  right
  by_cases ex : ∃ j ∈ d.orders w, rank d w j = (n:ℝ)
  · obtain ⟨j,hj,heq⟩ := ex
    refine .inr ⟨j,hj,?_,Nat.cast_injective (R:=ℝ) ((rankEq d w j).symm.trans heq)⟩
    rw [Finset.sum_eq_single j, if_pos (And.intro hj heq)]
    · intro i _ hij
      apply if_neg
      rintro ⟨hi,he'⟩
      have ee := he'.trans heq.symm
      rw [rankEq,rankEq] at ee
      have same := Nat.cast_injective (R:=ℝ) ee
      rcases lt_trichotomy (d.release i) (d.release j) with l|e|l
      · exact (rankMono d hi l).ne same
      · exact hij (h.2.2.2.2.2.2.2.2 w i hi j hj e)
      · exact (rankMono d hj l).ne same.symm
    · exact fun hp => False.elim (hp (Finset.mem_univ j))
  · left
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun e => ex ⟨i,e.1,e.2⟩))
theorem tickBound {d : Input p} (h : ok d) (w : W p) (n : ℕ) :
    0 ≤ tick d w n ∧ tick d w n ≤ d.capture := by
  have b := h.1
  rcases tickCases h w n with ⟨he,_⟩|he|⟨i,_,he,_⟩
  · rw [he]; constructor <;> linarith
  · rw [he]; constructor <;> linarith
  · have hi := h.2.2.2.2.2.2.1 i
    rw [he]; exact ⟨hi.1,hi.2.1.le⟩
theorem allEarly {d : Input p} (h : ok d) {w : W p} {n : ℕ} (ht : 1 ≤ tick d w n)
    {i : I p} (hi : i ∈ firstObs d w) : seen d w (n-1) i ∧ seen d w n i := by
  obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hi
  have bound : nr d w i < n := by
    rcases tickCases h w n with ⟨_,hn⟩|he|⟨j,_,he,hh⟩
    · rw [hn]; exact Nat.lt_succ.mpr (rankLe d hm)
    · linarith
    · rw [← hh]; exact rankMono d hm (by linarith)
  unfold seen
  rw [rankEq]
  exact ⟨⟨hm,Nat.cast_le.mpr (by omega)⟩,⟨hm,Nat.cast_le.mpr bound.le⟩⟩


theorem atLast (d : Input p) (w : W p) : tick d w (last d w) = d.capture := by
  rw [tick,if_pos rfl]
def project (d : Input p) (x : Data p) : Decision p :=
  ⟨fun w => jOf x w (last d w), fun w => ar x w (last d w),
    fun w v t => if d.capture ≤ (t.val:ℝ) then rt x w (last d w) v t else 0⟩
theorem align (y : Decision p) (w : W p) (i : I p) (v : Resource) (t : T p) :
    ontrip (y.job w i) v t ↔ used y w i v t := by
  simp [ontrip,used,Fin.ext_iff]
theorem active (y : Decision p) (w : W p) (i : I p) (v : Resource) (t : T p)
    (d : Input p) (hh : d.capture < ((y.job w i).depart.val:ℝ)) (hu : used y w i v t) :
    d.capture ≤ (t.val:ℝ) := by rw [← hu.2]; exact hh.le
theorem startStrict {d : Input p} (h : ok d) (j : Job p) {i : I p}
    (a : 1 ≤ (j.start.val:ℝ)) (b : d.release i ≤ (j.start.val:ℝ)) :
    d.release i < (j.start.val:ℝ) := by
  have hi := h.2.2.2.2.2.2.1 i
  have hb := h.2.1
  refine lt_of_le_of_ne b ?_
  intro he
  have h1 : 1 ≤ j.start.val := by exact_mod_cast a
  have h2 : (j.start.val:ℝ) < 2 := he ▸ hi.2.1.trans hb
  have h3 : j.start.val < 2 := by exact_mod_cast h2
  have e : j.start.val = 1 := by omega
  rw [e,Nat.cast_one] at he
  exact hi.2.2.1 he
theorem travel {d : Input p} (h : ok d) {x : Data p} (hx : rows d x)
    {w : W p} {i : I p} (hi : i ∈ d.orders w) (v : Resource) (t : T p) :
    let y := project d x
    let c : ℝ := if used y w i v t then 1 else 0
    (c-1)*p.horizon+y.arrived w i+d.backTime i ≤ y.returned w v t ∧
    (t.val:ℝ)*c+d.outTime i ≤ y.arrived w i ∧
    ∀ u : T p, d.capture ≤ (u.val:ℝ) → u.val<t.val → y.returned w v u ≤ c*t.val+p.horizon*(1-c) := by
  let y := project d x
  let n := last d w
  have hs := (seenAll d w i).mpr hi
  have hb := (hx.2.1 w n i ⟨le_rfl,hs⟩).2.2.1
  have depart : d.capture ≤ ((y.job w i).depart.val:ℝ) := hb
  have go : ∀ v (t : T p), d.capture ≤ (t.val:ℝ) →
      (if used y w i v t then (t.val:ℝ) else 0) + d.outTime i ≤ y.arrived w i ∧
      y.arrived w i + d.backTime i - (if ¬used y w i v t then (p.horizon:ℝ) else 0) ≤
        y.returned w v t := by
    intro v t ht
    have a := hx.2.2.2.2.2.2.2.1 w n i v t ⟨⟨le_rfl,by rw [atLast];exact ht⟩,hs⟩
    have ha : ontrip (jOf x w n i) v t ↔ used y w i v t := align y w i v t
    simp only [ha] at a
    have eqr : y.returned w v t = rt x w n v t := if_pos ht
    rw [eqr]
    exact a
  constructor
  · by_cases ht : d.capture ≤ (t.val:ℝ)
    · have g := (go v t ht).2
      by_cases u : used y w i v t
      · simp only [if_pos u, if_neg (not_not.mpr u),sub_self,zero_mul,zero_add,sub_zero] at g ⊢
        exact g
      · rw [if_pos u] at g
        change ((if used y w i v t then (1:ℝ) else 0)-1)*p.horizon+y.arrived w i+d.backTime i ≤ y.returned w v t
        rw [if_neg u]; linarith
    · have u : ¬used y w i v t := by intro u; apply ht; rw [← u.2]; exact depart
      let j := y.job w i
      have g := (go j.vehicle j.depart depart).2
      have aa : y.returned w j.vehicle j.depart ≤ (p.horizon:ℝ) := by
        have eqr : y.returned w j.vehicle j.depart = rt x w n j.vehicle j.depart := if_pos depart
        rw [eqr]
        exact ((hx.2.2.2.2.2.2.1 w n le_rfl).2 _ _ (by rw [atLast]; exact depart)).2
      have uj : used y w i j.vehicle j.depart := ⟨rfl,rfl⟩
      rw [if_neg (not_not.mpr uj)] at g
      change ((if used y w i v t then (1:ℝ) else 0)-1)*p.horizon+y.arrived w i+d.backTime i ≤ y.returned w v t
      have ze : y.returned w v t = 0 := if_neg ht
      rw [ze,if_neg u]; linarith
  constructor
  · by_cases ht : d.capture ≤ (t.val:ℝ)
    · have g := (go v t ht).1
      by_cases u : used y w i v t <;> simp only [u,if_true,if_false,mul_zero,mul_one] at g ⊢ <;> exact g
    · have u : ¬used y w i v t := by intro u; apply ht; rw [← u.2]; exact depart
      let j := y.job w i
      have g := (go j.vehicle j.depart depart).1
      have uj : used y w i j.vehicle j.depart := ⟨rfl,rfl⟩
      rw [if_pos uj] at g
      change (t.val:ℝ)*(if used y w i v t then (1:ℝ) else 0)+d.outTime i ≤ y.arrived w i
      rw [if_neg u,mul_zero]
      exact le_trans (add_le_add_right (Nat.cast_nonneg j.depart.val) _) g
  · intro u hu hul
    have ht : d.capture ≤ (t.val:ℝ) := hu.trans (Nat.cast_le.mpr hul.le)
    have g := hx.2.2.2.2.2.2.2.2.1 w n i v t u ⟨⟨le_rfl,by rw [atLast];exact ht⟩,hs,
      by rw [atLast];exact hu,hul⟩
    have ha : ontrip (jOf x w n i) v t ↔ used y w i v t := align y w i v t
    have eqr : y.returned w v u = rt x w n v u := if_pos hu
    change y.returned w v u ≤ _
    rw [eqr]
    by_cases hh : used y w i v t <;> simp only [ha,hh,if_true,if_false,one_mul,zero_mul,
      sub_self,sub_zero,mul_one,mul_zero,add_zero,zero_add] at g ⊢ <;> exact g


theorem projectValid {d : Input p} (h : ok d) {x : Data p} (hx : rows d x) :
    valid d (project d x) := by
  let y := project d x
  constructor
  · intro w
    let n := last d w
    have hj (i : I p) (hi : i ∈ d.orders w) : d.capture < ((y.job w i).depart.val:ℝ) := by
      have si := (seenAll d w i).mpr hi
      have hb := (hx.2.1 w n i ⟨le_rfl,si⟩).1
      have hd := (hx.2.2.2.2.2.1 w n i ⟨le_rfl,si⟩)
      change d.capture < dp x w n i
      linarith only [h.2.1,hb,hd]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have si := (seenAll d w i).mpr hi
      have hb := hx.2.1 w n i ⟨le_rfl,si⟩
      have hd := hx.2.2.2.2.2.1 w n i ⟨le_rfl,si⟩
      have ha := (hx.2.2.2.2.2.2.1 w n le_rfl).1 i si
      rw [atLast] at ha
      refine ⟨?_,startStrict h _ hb.1 hb.2.1,?_,hj i hi,ha.1.1,ha.1.2,ha.2,travel h hx hi⟩
      · change 1 ≤ (jOf x w n i).start.val
        have a := hb.1
        unfold st at a
        exact_mod_cast a
      · change (jOf x w n i).start.val + 1 ≤ (jOf x w n i).depart.val
        unfold st dp at hd
        exact_mod_cast hd
    · intro i hi j hh hij
      have si := (seenAll d w i).mpr hi
      have sj := (seenAll d w j).mpr hh
      constructor
      · intro hc he
        apply hx.2.2.2.2.1 w n i j ⟨⟨le_rfl,si⟩,sj,hij,hc⟩
        exact congrArg (fun z : T p => (z.val:ℝ)) he
      · have g := hx.2.2.2.2.2.2.2.2.2.2.1 w n i j (Fin.last p.horizon)
          ⟨⟨le_rfl,by
            rw [atLast,Fin.val_last]
            have hl : (2:ℝ) ≤ p.horizon := by exact_mod_cast h.2.2.2.1
            exact h.2.1.le.trans hl⟩,si,sj,hij⟩
        rw [add_comm,← sub_eq_add_neg]; exact g
    · intro v t
      let f := (d.orders w).filter (fun i => used y w i v t)
      by_cases ht : d.capture ≤ (t.val:ℝ)
      · have cap := hx.2.2.2.2.2.2.2.2.2.1 w n v t ⟨le_rfl,by rw [atLast]; exact ht⟩
        rw [cardSum] at cap
        have eq : (Finset.univ.filter (fun i => seen d w n i ∧ ontrip (jOf x w n i) v t)) = f := by
          ext i
          have ha : ontrip (jOf x w n i) v t ↔ used y w i v t := align y w i v t
          simp only [f,Finset.mem_filter,Finset.mem_univ,true_and,ha,seenAll,n]
        rw [eq,le_min_iff] at cap
        refine ⟨Nat.cast_le.mp cap.2,?_,fun _ => ?_⟩
        · change f.card ≤ 1
          exact_mod_cast cap.1
        · have hs := (hx.2.2.2.2.2.2.1 w n le_rfl).2 v t (by rw [atLast];exact ht)
          rw [atLast] at hs
          have r : y.returned w v t = rt x w n v t := if_pos ht
          change d.capture ≤ y.returned w v t ∧ y.returned w v t ≤ p.horizon
          rw [r]; exact hs
      · have em : f = ∅ := by
          apply Finset.eq_empty_of_forall_not_mem
          intro i hi
          obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hi
          exact ht (active y w i v t d (hj i hm) hu)
        change f.card ≤ _ ∧ f.card ≤ 1 ∧ _
        rw [em,Finset.card_empty]
        exact ⟨Nat.zero_le _,Nat.zero_le _,fun bad => False.elim (ht bad)⟩
  · intro w v eq
    have hh := hx.2.2.2.2.2.2.2.2.2.2.2.1 w v (by
      intro i
      have he : i ∈ firstObs d w ↔ i ∈ firstObs d v := by rw [eq]
      simpa only [firstObs,Finset.mem_filter] using he)
    ext i
    simpa only [starts,Finset.mem_filter,st,project,Nat.cast_eq_one] using hh i

def score (d : Input p) (y : Decision p) (w : W p) :=
  ∑ i ∈ d.orders w, max 0 (((y.job w i).depart.val:ℝ)-d.release i-d.promise)
theorem projectCost (d : Input p) (x : Data p) :
    (submitted p).value d x = (model p).value d (project d x) := by
  change (∑ w, ∑ i : I p, d.probability w *
    (if i ∈ d.orders w then max (dp x w (last d w) i - d.release i - d.promise) 0 else 0)) =
    ∑ w, d.probability w * score d (project d x) w
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum,← Finset.sum_filter]
  have eq : (Finset.univ.filter (fun i => i ∈ d.orders w)) = d.orders w := by ext; simp
  rw [eq]
  unfold score
  congr 1
  exact Finset.sum_congr rfl (fun i _ => max_comm _ _)
theorem projectPlan {d : Input p} {x : Data p} (hx : rows d x) :
    (submitted p).observe d x = (model p).observe d (project d x) := by
  funext w i
  exact hx.2.2.2.2.2.2.2.2.2.2.2.2 w i


-- A representative depends only on the observed orders. Prefer an exact leaf;
-- otherwise, if the first wave could be complete, preserve it. Ties go to the
-- least-cost continuation, covering duplicate labels in the public interface.
def wave (d : Input p) (s : Finset (I p)) := s.filter (fun i => d.release i < 1)
def fits (d : Input p) (s : Finset (I p)) (u : W p) :=
  s ⊆ d.orders u ∧ ((∃ w, d.orders w = s) → d.orders u = s) ∧
    ((∃ w, s ⊆ d.orders w ∧ firstObs d w = wave d s) → firstObs d u = wave d s)
theorem exactFits (d : Input p) (w : W p) : fits d (d.orders w) w :=
  ⟨Finset.Subset.refl _,fun _ => rfl, fun _ => rfl⟩
theorem chooseFit (d : Input p) (y : Decision p) (s : Finset (I p)) (hs : ∃ w, s ⊆ d.orders w) :
    ∃ u, fits d s u ∧ ∀ v, fits d s v → score d y u ≤ score d y v := by
  let g := Finset.univ.filter (fits d s)
  have existsFits : ∃ u, fits d s u := by
    by_cases ex : ∃ w, d.orders w = s
    · obtain ⟨w,rfl⟩ := ex; exact ⟨w,exactFits d w⟩
    by_cases ey : ∃ w, s ⊆ d.orders w ∧ firstObs d w = wave d s
    · obtain ⟨w,hw,hf⟩ := ey
      exact ⟨w,hw,fun he => (ex he).elim,fun _ => hf⟩
    obtain ⟨w,hw⟩ := hs
    exact ⟨w,hw,fun he => (ex he).elim,fun he => (ey he).elim⟩
  obtain ⟨w,hw⟩ := existsFits
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image g (score d y)
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  exact ⟨u,(Finset.mem_filter.mp hu).2,fun v hv => hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)⟩
def known (d : Input p) (w : W p) (n : ℕ) := Finset.univ.filter (seen d w n)
theorem subKnown (d : Input p) (w : W p) (n : ℕ) : known d w n ⊆ d.orders w :=
  fun _ hi => (Finset.mem_filter.mp hi).2.1
theorem knownAll (d : Input p) (w : W p) : known d w (last d w) = d.orders w := by
  ext; simp [known,seenAll]
def resolve (d : Input p) (y : Decision p) (s : Finset (I p)) (hs : ∃ w, s ⊆ d.orders w) :=
  Classical.choose (chooseFit d y s hs)
def pick (d : Input p) (y : Decision p) (w : W p) (n : ℕ) :=
  resolve d y (known d w n) ⟨w,subKnown d w n⟩
theorem pickGood (d : Input p) (y : Decision p) (w : W p) (n : ℕ) :
    fits d (known d w n) (pick d y w n) ∧
    ∀ v, fits d (known d w n) v → score d y (pick d y w n) ≤ score d y v :=
  Classical.choose_spec (chooseFit d y (known d w n) ⟨w,subKnown d w n⟩)
theorem pickMem (d : Input p) (y : Decision p) {w : W p} {n : ℕ} {i : I p}
    (hi : seen d w n i) : i ∈ d.orders (pick d y w n) :=
  (pickGood d y w n).1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
theorem pickEq (d : Input p) (y : Decision p) (w v : W p) (n : ℕ)
    (hs : ∀ i, seen d w n i ↔ seen d v n i) :
    pick d y w n = pick d y v n := by
  have eq : known d w n = known d v n := by ext; simp [known,hs]
  unfold pick
  congr
theorem finalPick (d : Input p) (y : Decision p) (w : W p) :
    d.orders (pick d y w (last d w)) = d.orders w ∧
    score d y (pick d y w (last d w)) ≤ score d y w := by
  have g := pickGood d y w (last d w)
  rw [knownAll] at g
  exact ⟨g.1.2.1 ⟨w,rfl⟩,g.2 _ (exactFits d w)⟩
theorem pickWaves {d : Input p} (h : ok d) (y : Decision p) {w : W p} {n : ℕ}
    (ht : 1 ≤ tick d w n) :
    firstObs d (pick d y w (n-1)) = firstObs d (pick d y w n) := by
  have one (m : ℕ) (hm : ∀ i ∈ firstObs d w, seen d w m i) :
      firstObs d (pick d y w m) = firstObs d w := by
    have he : firstObs d w = wave d (known d w m) := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm i hi⟩,
          (Finset.mem_filter.mp hi).2⟩
      · intro hi
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨subKnown d w m h1,h2⟩
    exact ((pickGood d y w m).1.2.2 ⟨w,subKnown d w m,he⟩).trans he.symm
  exact (one _ (fun _ hi => (allEarly h ht hi).1)).trans (one _ (fun _ hi => (allEarly h ht hi).2)).symm

def extend (d : Input p) (y : Decision p) : Data p :=
  (fun w i => if i ∈ d.orders w then some (y.job (pick d y w (last d w)) i) else none,
   fun w n => y.job (pick d y w n),
   fun w n => y.arrived (pick d y w n),
   fun w n v t => if d.capture ≤ (t.val:ℝ) then y.returned (pick d y w n) v t else tick d w n)
theorem oneStart {d : Input p} (h : ok d) {y : Decision p} (hy : valid d y)
    {u : W p} {i : I p} (hi : i ∈ d.orders u)
    (he : ((y.job u i).start.val:ℝ) ≤ d.capture) : (y.job u i).start.val = 1 := by
  have hl := ((hy.1 u).1 i hi).1
  have hg : ((y.job u i).start.val:ℝ) < 2 := he.trans_lt h.2.1
  have hn : (y.job u i).start.val < 2 := by exact_mod_cast hg
  omega
theorem lock {d : Input p} (h : ok d) {y : Decision p} (hy : valid d y)
    {w : W p} {n : ℕ} {i : I p} (h1 : seen d w (n-1) i) (h2 : seen d w n i) :
    (st (extend d y) w (n-1) i ≤ tick d w n → st (extend d y) w (n-1) i = st (extend d y) w n i) ∧
    (st (extend d y) w n i < tick d w n → st (extend d y) w (n-1) i = st (extend d y) w n i) := by
  let a := pick d y w (n-1)
  let b := pick d y w n
  have ha := pickMem d y h1
  have hb := pickMem d y h2
  have ht := (tickBound h w n).2
  constructor
  · intro he
    have h0 : (1:ℝ) ≤ st (extend d y) w (n-1) i := by
      change (1:ℝ) ≤ ((y.job a i).start.val:ℝ)
      exact_mod_cast ((hy.1 a).1 i ha).1
    have hs := hy.2 a b (pickWaves h y (h0.trans he))
    have hA := oneStart h hy ha (he.trans ht)
    have hB := (Finset.mem_filter.mp (show i ∈ starts d y b from hs ▸
      (show i ∈ starts d y a from Finset.mem_filter.mpr ⟨ha,hA⟩))).2
    exact congrArg (fun z : ℕ => (z:ℝ)) (hA.trans hB.symm)
  · intro he
    have h0 : (1:ℝ) ≤ st (extend d y) w n i := by
      change (1:ℝ) ≤ ((y.job b i).start.val:ℝ)
      exact_mod_cast ((hy.1 b).1 i hb).1
    have hs := hy.2 a b (pickWaves h y (h0.trans he.le))
    have hB := oneStart h hy hb (he.le.trans ht)
    have hA := (Finset.mem_filter.mp (show i ∈ starts d y a from hs.symm ▸
      (show i ∈ starts d y b from Finset.mem_filter.mpr ⟨hb,hB⟩))).2
    exact congrArg (fun z : ℕ => (z:ℝ)) (hA.trans hB.symm)


theorem earlyTravel {d : Input p} {y : Decision p} (hy : valid d y) {a : W p} {i : I p}
    (hi : i ∈ d.orders a) : d.outTime i ≤ y.arrived a i ∧ y.arrived a i+d.backTime i ≤ p.horizon := by
  let j := y.job a i
  have ha := (hy.1 a).1 i hi
  have rett := ((hy.1 a).2.2 j.vehicle j.depart).2.2 ha.2.2.2.1.le
  have go := ha.2.2.2.2.2.2.2 j.vehicle j.depart
  have hu : used y a i j.vehicle j.depart := ⟨rfl,rfl⟩
  simp only [if_pos hu,sub_self,zero_mul,zero_add,mul_one] at go
  exact ⟨(le_add_of_nonneg_left (Nat.cast_nonneg _)).trans go.2.1, go.1.trans rett.2⟩
theorem extendDirect {d : Input p} (h : ok d) {y : Decision p} (hy : valid d y)
    {w : W p} {n : ℕ} {i : I p} (hi : seen d w n i) (v : Resource) (t : T p) :
    let x := extend d y
    ar x w n i ≥ (if ontrip (jOf x w n i) v t then (t.val:ℝ) else 0) + d.outTime i ∧
    rt x w n v t ≥ ar x w n i + d.backTime i - (if ¬ontrip (jOf x w n i) v t then (p.horizon:ℝ) else 0) := by
  let a := pick d y w n
  have ha := (hy.1 a).1 i (pickMem d y hi)
  have go := ha.2.2.2.2.2.2.2 v t
  have atp : ontrip (jOf (extend d y) w n i) v t ↔ used y a i v t := align y a i v t
  dsimp only
  rw [show rt (extend d y) w n v t =
    (if d.capture ≤ (t.val:ℝ) then y.returned a v t else tick d w n) from rfl]
  change y.arrived a i ≥ _ ∧ _ ≥ y.arrived a i + _ - _
  by_cases hu : used y a i v t
  · have ht := active y a i v t d ha.2.2.2.1 hu
    simp only [atp,hu,not_true,if_true,if_false,if_pos ht,sub_self,zero_mul,zero_add,
      mul_one,sub_zero] at go ⊢
    exact ⟨go.2.1,go.1⟩
  · simp only [atp,hu,not_false_eq_true,if_true,if_false,mul_zero,zero_add] at go ⊢
    refine ⟨go.2.1,?_⟩
    split_ifs with ht
    · linarith only [go.1]
    · have hb : y.arrived a i + d.backTime i ≤ p.horizon := (earlyTravel hy (pickMem d y hi)).2
      linarith only [hb,(tickBound h w n).1]
theorem extendTurn {d : Input p} (h : ok d) {y : Decision p} (hy : valid d y)
    {w : W p} {n : ℕ} {i : I p} (hi : seen d w n i) (v : Resource) (t u : T p)
    (ht : (t.val:ℝ) ≥ tick d w n) (hul : u < t) :
    rt (extend d y) w n v u ≤ (if ontrip (jOf (extend d y) w n i) v t then (t.val:ℝ) else p.horizon) := by
  let a := pick d y w n
  have atp : ontrip (jOf (extend d y) w n i) v t ↔ used y a i v t := align y a i v t
  change (if d.capture ≤ (u.val:ℝ) then y.returned a v u else tick d w n) ≤ _
  by_cases hu : d.capture ≤ (u.val:ℝ)
  · rw [if_pos hu]
    have go := (((hy.1 a).1 i (pickMem d y hi)).2.2.2.2.2.2.2 v t).2.2 u hu hul
    by_cases hh : used y a i v t <;> simp only [atp,hh,if_true,if_false,one_mul,zero_mul,
      sub_self,sub_zero,mul_one,mul_zero,add_zero,zero_add] at go ⊢ <;> exact go
  · rw [if_neg hu]
    split_ifs
    · exact ht
    · exact le_trans ht (Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt))

theorem extendOK {d : Input p} (h : ok d) {y : Decision p} (hy : valid d y) :
    rows d (extend d y) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w v n hh i _
    exact congrArg (fun a => y.job a i) (pickEq d y w v n hh.2.2.2.1)
  · intro w n i hi
    let a := pick d y w n
    have ha := (hy.1 a).1 i (pickMem d y hi.2)
    have dep := ha.2.2.2.1
    exact ⟨by
      change ((y.job a i).start.val:ℝ) ≥ 1
      exact_mod_cast ha.1, ha.2.1.le,dep.le, ((h.2.2.2.2.2.2.1 i).2.1.trans dep).le,
      (tickBound h w n).2.trans dep.le⟩
  · intro w n i hi
    exact lock h hy hi.2.2 hi.1.2
  · intro w n i hi
    have ha := (hy.1 _).1 i (pickMem d y hi.2)
    exact ⟨fun hh => ha.2.1.not_le hh.2, fun _ hh =>
      ((h.2.2.2.2.2.2.1 i).2.1.trans ha.2.2.2.1).not_le hh.2⟩
  · intro w n i j hi he
    have ha := ((hy.1 _).2.1 i (pickMem d y hi.1.2) j (pickMem d y hi.2.1) hi.2.2.1).1 hi.2.2.2
    exact ha (Fin.ext (Nat.cast_injective (R:=ℝ) he))
  · intro w n i hi
    let a := pick d y w n
    change ((y.job a i).start.val:ℝ) + 1 ≤ ((y.job a i).depart.val:ℝ)
    exact_mod_cast ((hy.1 a).1 i (pickMem d y hi.2)).2.2.1
  · intro w n _
    have bound := (tickBound h w n).2
    constructor
    · intro i hi
      have ha := ((hy.1 _).1 i (pickMem d y hi)).2.2.2.2
      exact ⟨⟨bound.trans ha.1,ha.2.1⟩,ha.2.2.1⟩
    · intro v t ht
      let a := pick d y w n
      dsimp only [rt,extend]
      split_ifs with hh
      · have g := ((hy.1 a).2.2 v t).2.2 hh
        exact ⟨bound.trans g.1,g.2⟩
      · exact ⟨le_rfl,le_trans ht (Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt))⟩
  · intro w n i v t hi
    exact extendDirect h hy hi.2 v t
  · intro w n i v t u hi
    exact extendTurn h hy hi.2.1 v t u hi.1.2 hi.2.2.2
  · intro w n v t _
    rw [cardSum]
    let a := pick d y w n
    let f := (d.orders a).filter (fun i => used y a i v t)
    have subs : (Finset.univ.filter (fun i => seen d w n i ∧ ontrip (jOf (extend d y) w n i) v t)) ⊆ f := by
      intro i hi
      obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨pickMem d y hs,(align y a i v t).mp ht⟩
    have g := (hy.1 a).2.2 v t
    apply le_trans (Nat.cast_le.mpr (Finset.card_le_card subs))
    exact le_min (by exact_mod_cast g.2.1) (Nat.cast_le.mpr g.1)
  · intro w n i j t hi
    have ha := ((hy.1 _).2.1 i (pickMem d y hi.2.1) j (pickMem d y hi.2.2.1) hi.2.2.2).2
    rw [add_comm,← sub_eq_add_neg] at ha
    exact ha
  · intro w v he i
    let a := pick d y w (last d w)
    let b := pick d y v (last d v)
    have ha : d.orders a = d.orders w := (finalPick d y w).1
    have hb : d.orders b = d.orders v := (finalPick d y v).1
    have ho : firstObs d a = firstObs d b := by
      unfold firstObs
      rw [ha,hb]
      ext j
      simp only [Finset.mem_filter,he]
    have hst : i ∈ starts d y a ↔ i ∈ starts d y b := by rw [hy.2 _ _ ho]
    simp only [starts,Finset.mem_filter,ha,hb] at hst
    simp only [st,Nat.cast_eq_one]
    exact hst
  · intro w i
    rfl


theorem scoreEq (d : Input p) (y : Decision p) (w : W p) :
    score d (project d (extend d y)) w = score d y (pick d y w (last d w)) := by
  unfold score
  rw [(finalPick d y w).1]
  rfl
theorem extendCost {d : Input p} (h : ok d) (y : Decision p) :
    (submitted p).value d (extend d y) ≤ (model p).value d y := by
  rw [projectCost]
  change (∑ w, d.probability w * score d (project d (extend d y)) w) ≤
    ∑ w, d.probability w * score d y w
  apply Finset.sum_le_sum
  intro w _
  rw [scoreEq]
  exact mul_le_mul_of_nonneg_left (finalPick d y w).2 (h.2.2.2.2.2.1 w).le

end Kitchen
open Kitchen

-- Feasible objective thresholds coincide even if the same history has several labels.
theorem effective {p : GParam} (d : Input p) (hd : (gold p).accepts d) (z : ℝ) :
    (∃ x : Data p, (submitted p).feasible d x ∧ (submitted p).value d x ≤ z) ↔
    (∃ y : Decision p, (gold p).feasible d y ∧ (gold p).value d y ≤ z) := by
  constructor
  · rintro ⟨x,hx,hz⟩
    rw [projectCost] at hz
    exact ⟨project d x,projectValid hd ((verbatim _ _).mp hx),hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨extend d y,(verbatim _ _).mpr (extendOK hd hy),(extendCost hd y).trans hz⟩

-- When histories are elements of a set, the entire plan / value graph agrees.
theorem effectiveGraph {p : GParam} (d : Input p) (hd : (gold p).accepts d)
    (hi : Function.Injective d.orders) (b : Plan p) (z : ℝ) :
    (∃ x : Data p, (submitted p).feasible d x ∧ (submitted p).observe d x = b ∧
      (submitted p).value d x = z) ↔
    (∃ y : Decision p, (gold p).feasible d y ∧ (gold p).observe d y = b ∧
      (gold p).value d y = z) := by
  constructor
  · rintro ⟨x,hx,hb,hz⟩
    have hr := (verbatim _ _).mp hx
    exact ⟨project d x,projectValid hd hr,(projectPlan hr).symm.trans hb,(projectCost _ _).symm.trans hz⟩
  · rintro ⟨y,hy,hb,hz⟩
    have hr := extendOK hd hy
    refine ⟨extend d y,(verbatim _ _).mpr hr,?_,?_⟩
    · apply Eq.trans (projectPlan hr)
      apply Eq.trans _ hb
      funext w i
      change (if i ∈ d.orders w then some (y.job (pick d y w (last d w)) i) else none) =
        (if i ∈ d.orders w then some (y.job w i) else none)
      rw [hi (finalPick d y w).1]
    · rw [projectCost]
      apply Eq.trans _ hz
      change (∑ w, d.probability w * score d (project d (extend d y)) w) =
        ∑ w, d.probability w * score d y w
      apply Finset.sum_congr rfl
      intro w _
      rw [scoreEq,hi (finalPick d y w).1]
end
#print axioms effective
#print axioms effectiveGraph

#check effective

#check effective
#check effectiveGraph
