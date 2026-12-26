import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
private theorem flagBounds (s t : Nat) (M : ℝ)
    (hi : (s:ℝ) - (t:ℝ) ≤ M) (lo : (t:ℝ) - (s:ℝ) ≤ M) :
    let c : ℝ := if s ≤ t then 1 else 0
    (s:ℝ) - (t:ℝ) ≤ M*(1-c) ∧ 1-(M+1)*c ≤ (s:ℝ) - (t:ℝ) := by
  dsimp
  by_cases h : s ≤ t
  · have h' : (s:ℝ) ≤ t := by exact_mod_cast h
    rw [if_pos h]
    constructor <;> linarith
  · have h' : (t:ℝ)+1 ≤ s := by exact_mod_cast Nat.lt_of_not_ge h
    rw [if_neg h]
    constructor <;> linarith

private theorem overlapFlag (s t u : Nat) (b : Bool) :
    (if s ≤ t then (1:ℝ) else 0)*(if t ≤ u then (1:ℝ) else 0)*bit b =
      (if ((t:ℝ) ≥ s ∧ (t:ℝ) ≤ u ∧ b = true) then (1:ℝ) else 0) := by
  by_cases a : s ≤ t <;> by_cases c : t ≤ u <;> cases b <;> simp [bit,a,c,ge_iff_le]

theorem gaps (p : GParam) (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x)
    (cover : ∀ i j a b, |(x.enter i a:ℝ) - (x.enter j b:ℝ)| ≤ d.bigM) :
    (gold p).value d x = (submitted p).value d x ∧
    ∀ i j a b, d.checkPair i j a b = true → brakingSafe d x i j a b := by
  refine ⟨rfl,?_⟩
  intro i j a b hc
  have h := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j a b hc
  have cap : ∀ k l e f, (x.enter k e:ℝ) - (x.enter l f:ℝ) ≤ d.bigM :=
    fun k l e f => le_trans (le_abs_self _) (cover k l e f)
  have h1 := flagBounds (x.enter j b.castSucc) (x.enter i a.succ) d.bigM (cap _ _ _ _) (cap _ _ _ _)
  have h2 := flagBounds (x.enter i a.succ) (x.enter j b.succ) d.bigM (cap _ _ _ _) (cap _ _ _ _)
  unfold brakingSafe
  refine ⟨h1.1,h1.2,h2.1,h2.2,?_⟩
  simp only [overlapFlag]
  simp only [bit,decide_eq_true_eq,mul_comm d.bigM,ge_iff_le] at h ⊢
  exact h
open scoped BigOperators
namespace Railway
variable {p : Parameter}
def link (d : Input p) (i j : Train p) : Prop := i ≠ j ∧ d.path i 0 = d.path j 0
def share (d : Input p) (i j : Train p) (s : Seg p) : Prop := i ≠ j ∧ uses d i s ∧ uses d j s
def trimmed (d : Input p) (x : Plan p) : Plan p :=
  {x with
   leads := fun i j s => if share d i j s then x.leads i j s else false
   next := fun i j => if link d i j then x.next i j else false}

theorem active {d : Input p} {i j : Train p} {a : Leg p i} {b : Leg p j}
    (hi : i ≠ j) (he : d.path i a = d.path j b) : share d i j (d.path i a) :=
  ⟨hi, ⟨a,rfl⟩,⟨b,he.symm⟩⟩
theorem flip {d : Input p} {i j : Train p} (h : link d i j) : link d j i :=
  ⟨Ne.symm h.1,h.2.symm⟩
theorem pairs {a b : Bool} (e : a ≠ b) : bit a + bit b = 1 := by
  cases a <;> cases b <;> simp_all [bit]
theorem flipBit {a b : Bool} (e : a ≠ b) : bit b = 1 - bit a := by linarith [pairs e]
theorem bits (x : Plan p) (d : Input p) (i j : Train p) :
    bit ((trimmed d x).next i j) = (if link d i j then bit (x.next i j) else 0) := by
  by_cases e : link d i j <;> simp [trimmed,e,bit]

theorem motion (d : Input p) (x : Plan p) (hx : (submitted p).feasible d x)
    (k : Train p) (e : Leg p k) : trajectory d (trimmed d x) k e := by
  obtain ⟨_,⟨_,ts⟩,_⟩ := hx.1.1
  obtain ⟨a,b,c,_⟩ := ts k e
  obtain ⟨t,u⟩ := hx.2.1 k e
  obtain ⟨v1,v2,w1,w2,a1,a2,b1,b2⟩ := hx.2.2.1 k e
  refine ⟨v1,v2,w1,w2,a1,a2,b1,b2,?_,?_,?_,?_,hx.2.2.2.1 k e,u,?_⟩
  · exact_mod_cast t
  · exact_mod_cast a
  · exact_mod_cast b
  · exact_mod_cast c
  · have l := hx.2.2.2.2.1 k e
    dsimp only [trimmed]
    rw [l]
    ring

theorem count (d : Input p) (x : Plan p) (i : Train p) :
    let z := trimmed d x
    (∑ j, bit (z.next i j) * bit (d.through j)) +
      (∑ j, ∑ h, if i ≠ h ∧ j ≠ h ∧ i ≠ j then bit (z.next i j) * bit (z.next j h) * bit (d.through h) else 0) =
    (∑ j, if link d i j then bit (x.next i j) *
      (bit (d.through j) + ∑ h, if link d i h ∧ j ≠ h then bit (x.next j h)*bit (d.through h) else 0) else 0) := by
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : link d i j
  · rw [if_pos a,bits,if_pos a,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    simp only [bits,if_pos a]
    have eq : d.path i 0 = d.path j 0 := a.2
    by_cases b : i = h
    · subst h
      simp [link]
    · by_cases c : j = h
      · subst h
        simp [link]
      · simp [link,b,c,a.1,eq,mul_assoc]
  · simp [bits,a]

end Railway
open Railway
theorem forwardRail (p : GParam) (d : GInput p) (x : GPlan p)
    (ad : (gold p).accepts d) (hx : (submitted p).feasible d x)
    (cover : ∀ i j a b, |(x.enter i a:ℝ) - (x.enter j b:ℝ)| ≤ d.bigM) :
    (gold p).feasible d (trimmed d x) ∧
    (gold p).value d (trimmed d x) = (submitted p).value d x := by
  have safe := (gaps p d x hx cover).2
  have motion' := motion d x hx
  rcases hx with ⟨_,dur,_,_,_,still,ord,track,duo,head,next,deg,path,ct,_⟩
  refine ⟨⟨?_,still,motion',?_⟩,rfl⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i j s h
      change share d i j s
      by_contra hn
      simp only [trimmed,if_neg hn] at h
    · rintro i j s ne ⟨a,ha⟩ ⟨b,hb⟩
      have ab : share d i j s := ⟨ne,⟨a,ha⟩,⟨b,hb⟩⟩
      have ba : share d j i s := ⟨ne.symm,⟨b,hb⟩,⟨a,ha⟩⟩
      simp only [trimmed,if_pos ab,if_pos ba]
      apply pairs
      rcases lt_or_gt_of_ne ne with le|gt
      · rw [← ha]
        exact ord i j a b ⟨le,ha.trans hb.symm⟩
      · rw [← hb]
        exact Ne.symm (ord j i b a ⟨gt,hb.trans ha.symm⟩)
    · intro i j a b lt eq off
      have share' := active (ne_of_lt lt) eq
      have z := track i j a b ⟨⟨lt,eq⟩,by simp [off]⟩
      rw [(dur i a).1,(dur j b).1] at z
      simp only [trimmed,if_pos share',bit,mul_comm d.bigM,ge_iff_le] at z ⊢
      exact z
    · intro i j he
      have a : link d i j := by
        by_contra hn
        simp [trimmed,hn] at he
      have lead := (next i j a).1 (by simpa only [trimmed,if_pos a] using he)
      exact ⟨a.1,a.2,by simp only [trimmed,startSeg,if_pos (active a.1 a.2),lead]⟩
    · intro i
      have rev (j : Train p) : link d j i ↔ link d i j := ⟨Railway.flip,Railway.flip⟩
      simp only [bits]
      simp only [rev]
      simp only [link,bit]
      exact deg i
    · intro i
      simp only [bits]
      simp only [startSeg,link,bit]
      rw [show (∑ k, if d.path k 0 = d.path i 0 then (1:ℝ) else 0) =
              ∑ k, if d.path i 0 = d.path k 0 then (1:ℝ) else 0 by simp [eq_comm]]
      rw [← path i]
      apply Finset.sum_congr rfl
      intro k _
      by_cases e : d.path k 0 = d.path i 0
      · simp only [if_pos e,if_pos e.symm]
      · simp [e,Ne.symm e]
    · intro i j ne eq
      have a : link d i j := ⟨ne,eq⟩
      have b := Railway.flip a
      have e := duo i j a
      have h := head i j a
      have r := head j i b
      dsimp only [startSeg] at eq
      rw [← eq] at e r
      have f := flipBit e
      simp only [trimmed, startSeg,if_pos (active ne eq),if_pos a,if_pos b,bit] at f ⊢
      rw [f] at r
      constructor
      · linarith only [h.1]
      refine ⟨?_,?_,?_⟩
      · linarith only [r.1]
      · linarith only [h.2]
      · linarith only [r.2]
    · intro i
      dsimp only
      rw [Railway.count]
      simp only [bits]
      simp only [link,bit]
      exact ct i
  · intro i j a b pair
    have h := (ad.2 i j a b).mp pair
    have sh : share d i j (d.path i a) := ⟨h.1,⟨a,rfl⟩,h.2.1⟩
    have z := safe i j a b pair
    simpa only [brakingSafe,trimmed,if_pos sh] using z


namespace SortProof
variable {p : GParam} {d : GInput p} {x : GPlan p}
def time (x : GPlan p) (i : Train p) : Nat := x.enter i 0

theorem unique (h : ordering d x) {i j k : Train p}
    (a : x.next i j = true) (b : x.next i k = true) : j = k := by
  have deg := (h.2.2.2.2.1 i).1
  simp only [bit,Finset.sum_boole,Nat.cast_le_one] at deg
  exact Finset.card_le_one_iff.mp deg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)

theorem rising (h : ordering d x) (pos : 0 < d.minHeadway) {i j : Train p}
    (e : x.next i j = true) : time x i < time x j := by
  obtain ⟨ne,s,g⟩ := h.2.2.2.1 i j e
  have a := (h.2.2.2.2.2.2.1 i j ne s).2.1
  simp only [g,bit,if_true,sub_self,zero_mul,sub_zero] at a
  exact_mod_cast (lt_of_lt_of_le (lt_add_of_pos_right _ pos) a)

theorem different (h : ordering d x) (pos : 0 < d.minHeadway) {i j : Train p}
    (s : startSeg d i = startSeg d j) (eq : time x i = time x j) : i = j := by
  by_contra n
  have a := h.2.2.2.2.2.2.1 i j n s
  change x.enter i 0 = x.enter j 0 at eq
  cases e : x.leads i j (startSeg d i) <;> simp [bit,e,eq] at a <;> linarith

theorem incoming (h : ordering d x) (pos : 0 < d.minHeadway) {i j : Train p}
    (eq : startSeg d i = startSeg d j) (lt : time x i < time x j) :
    ∃ k, x.next k j = true := by
  let G := fun k => startSeg d k = startSeg d j
  let group := Finset.univ.filter G
  have mi : i ∈ group := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
  obtain ⟨a,ma,mina⟩ := Finset.exists_min_image group (time x) ⟨i,mi⟩
  have ga : G a := (Finset.mem_filter.mp ma).2
  have ja : j ≠ a := by intro e; exact lt.not_le (e.symm ▸ mina i mi)
  let col := fun b => ∑ k, if G k then bit (x.next k b) else 0
  let cap := fun b => (if G b then (1:ℝ) else 0) - if a = b then 1 else 0
  have le (b : Train p) (_ : b ∈ Finset.univ) : col b ≤ cap b := by
    by_cases ab : a = b
    · subst b
      have no (k : Train p) (gk : G k) : x.next k a = false := by
        by_contra e
        have fa : x.next k a = true := by simpa using e
        exact (rising h pos fa).not_le (mina k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gk⟩))
      have z : col a = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases gk : G k
        · rw [if_pos gk,no k gk]
          simp [bit]
        · rw [if_neg gk]
      simp only [z,cap,if_pos ga,if_true,sub_self,le_refl]
    by_cases gb : G b
    · simp only [cap,if_pos gb,if_neg ab,sub_zero]
      apply le_trans _ (h.2.2.2.2.1 b).2
      apply Finset.sum_le_sum
      intro k _
      split
      · exact le_rfl
      · unfold bit; split <;> norm_num
    · have z : col b = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        split
        · rename_i gk
          have no : x.next k b ≠ true := fun e => gb ((h.2.2.2.1 k b e).2.1.symm.trans gk)
          simp [bit,no]
        · rfl
      simp [z,cap,gb,ab]
  have same : ∑ b,col b = ∑ b,cap b := by
    dsimp only [col,cap]
    rw [Finset.sum_comm,Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact h.2.2.2.2.2.1 j
  have full := (Finset.sum_eq_sum_iff_of_le le).mp same j (Finset.mem_univ _)
  by_contra! no
  have z : col j = 0 := by simp [col,bit,no]
  have gj : G j := rfl
  simp only [z,cap,if_pos gj,if_neg (Ne.symm ja),sub_zero,zero_ne_one] at full

def adjacent (d : GInput p) (x : GPlan p) (i j : Train p) :=
  startSeg d i = startSeg d j ∧ time x i < time x j ∧
  ¬∃ k, startSeg d i = startSeg d k ∧ time x i < time x k ∧ time x k < time x j

theorem pick {i j : Train p} (s : startSeg d i = startSeg d j) (lt : time x i < time x j) :
    ∃ k, adjacent d x i k ∧ time x k ≤ time x j := by
  let group := Finset.univ.filter (fun k => startSeg d i = startSeg d k ∧ time x i < time x k)
  have mj : j ∈ group := Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,lt⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image group (time x) ⟨j,mj⟩
  have a := (Finset.mem_filter.mp hk).2
  refine ⟨k,⟨a.1,a.2,?_⟩,hmin j mj⟩
  rintro ⟨l,sl,lo,hi⟩
  exact hi.not_le (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sl,lo⟩))

theorem edge (h : ordering d x) (pos : 0 < d.minHeadway) (n : Nat) (i j : Train p)
    (hj : time x j = n) (e : adjacent d x i j) : x.next i j = true := by
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    obtain ⟨k,hk⟩ := incoming h pos e.1 e.2.1
    have eq : startSeg d k = startSeg d i := (h.2.2.2.1 k j hk).2.1.trans e.1.symm
    rcases lt_trichotomy (time x k) (time x i) with a|b|c
    · obtain ⟨l,hl,le⟩ := pick eq a
      have lt := lt_of_le_of_lt le e.2.1
      have edge' := ih _ (lt.trans_eq hj) k l rfl hl
      exact (lt.ne (congrArg (time x) (unique h edge' hk))).elim
    · exact (different h pos eq b) ▸ hk
    · exact (e.2.2 ⟨k,eq.symm,c,rising h pos hk⟩).elim

theorem chain (h : ordering d x) (pos : 0 < d.minHeadway) {i j : Train p}
    (s : startSeg d i = startSeg d j) :
    x.next i j = true ↔ (time x i:ℝ) - time x j < 0 ∧
    ¬∃ k, d.path i 0 = d.path k 0 ∧ (time x k:ℝ) > time x i ∧ (time x k:ℝ) < time x j := by
  simp only [sub_neg,Nat.cast_lt,gt_iff_lt]
  constructor
  · intro e
    refine ⟨rising h pos e,?_⟩
    rintro ⟨k,sk,a,b⟩
    obtain ⟨l,hl,le⟩ := pick (d := d) sk a
    have eq := unique h (edge h pos _ _ _ rfl hl) e
    exact (le.trans_lt b).ne (congrArg (time x) eq)
  · intro e
    exact edge h pos _ i j rfl ⟨s,e⟩
end SortProof




namespace Reverse
variable {p : GParam} {d : GInput p} {x : GPlan p}
def regular (d : GInput p) :=
  0 < d.minHeadway ∧ d.minHeadway ≤ d.maxHeadway ∧ 0 < d.bigM ∧ 0 ≤ d.safety

theorem unchanged (h : ordering d x) : trimmed d x = x := by
  have e₁ : (fun i j s => if share d i j s then x.leads i j s else false) = x.leads := by
    funext i j s
    split
    · rfl
    · rename_i no
      cases e : x.leads i j s with
      | true => exact (no (h.1 i j s e)).elim
      | false => rfl
  have e₂ : (fun i j => if link d i j then x.next i j else false) = x.next := by
    funext i j
    split
    · rfl
    · rename_i no
      cases e : x.next i j with
      | true =>
        obtain ⟨a,b,_⟩ := h.2.2.2.1 i j e
        exact (no ⟨a,b⟩).elim
      | false => rfl
  simp only [trimmed,e₁,e₂]

theorem leadsNe (h : ordering d x) {i j : Train p} {s : Seg p} (a : share d i j s) :
    x.leads i j s ≠ x.leads j i s := by
  have e := h.2.1 i j s a.1 a.2.1 a.2.2
  intro b
  rw [b] at e
  cases hb : x.leads j i s <;> norm_num [hb,bit] at e

theorem backward (hd : regular d) (hx : (gold p).feasible d x) : (submitted p).feasible d x := by
  obtain ⟨ord,still,tr,safe⟩ := hx
  have fixed := unchanged ord
  have bitEq (i j : Train p) := bits x d i j
  simp only [fixed] at bitEq
  have dur (k : Train p) (e : Leg p k) :
      (x.enter k e.succ:ℝ) = (x.enter k e.castSucc:ℝ) + d.duration k e := by
    have a := (tr k e).2.2.2.2.2.2.2.2.1
    exact_mod_cast a
  have orderingCopy := ord
  obtain ⟨_,_,track,lead,deg,path,head,ct⟩ := orderingCopy
  refine ⟨⟨?_,hd⟩,?_,?_,?_,?_,still,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · let size := fun k => ∑ e : Leg p k, x.enter k e.succ + ∑ e : Leg p k, d.duration k e
    let cap := 1 + ∑ k,size k
    have q (k : Train p) : size k ≤ cap :=
      le_trans (Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
        (Nat.le_add_left _ 1)
    refine ⟨cap,⟨Nat.add_pos_left Nat.one_pos _,?_⟩,?_⟩
    · intro k e
      obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,_⟩ := tr k e
      have lim : x.enter k e.succ ≤ cap := le_trans (Finset.single_le_sum
        (f := fun e : Leg p k => x.enter k e.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
        ((Nat.le_add_right _ _).trans (q k))
      exact ⟨Nat.cast_le.mpr a,Nat.cast_le.mpr b,Nat.cast_le.mpr c,Nat.cast_le.mpr lim⟩
    · intro k
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (q k))
  · intro k e
    exact ⟨dur k e,(tr k e).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro k e
    obtain ⟨a,b,c,z,u,v,w,g,_⟩ := tr k e
    exact ⟨a,b,c,z,u,v,w,g⟩
  · intro k e
    exact (tr k e).2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro k e
    have g := (tr k e).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [g]
    ring
  · intro i j a b h
    exact leadsNe ord (active (ne_of_lt h.1) h.2)
  · rintro i j a b ⟨⟨lt,eq⟩,off⟩
    have h := track i j a b lt eq (by simpa using off)
    rw [dur i a,dur j b]
    simpa only [bit,mul_comm d.bigM,ge_iff_le] using h
  · intro i j a
    have e := leadsNe ord (active a.1 a.2)
    rw [← a.2]
    exact e
  · intro i j a
    have t := head i j a.1 a.2
    simp only [startSeg,bit] at t
    constructor
    · linarith only [t.1]
    · linarith only [t.2.2.1]
  · intro i j a
    exact ⟨fun e => (lead i j e).2.2,SortProof.chain ord hd.1 a.2⟩
  · intro i
    have e := deg i
    have rev (j : Train p) : link d j i ↔ link d i j := ⟨Railway.flip,Railway.flip⟩
    have l (j : Train p) : bit (x.next j i) = (if link d i j then bit (x.next j i) else 0) := by
      rw [← rev]
      exact bitEq j i
    have a : (∑ j, if link d i j then bit (x.next i j) else 0) ≤ 1 ∧
        (∑ j,if link d i j then bit (x.next j i) else 0) ≤ 1 := by
      have a' : (∑ j,bit (x.next i j)) = ∑ j,if link d i j then bit (x.next i j) else 0 := Finset.sum_congr rfl (fun j _ => bitEq i j)
      have b' : (∑ j,bit (x.next j i)) = ∑ j,if link d i j then bit (x.next j i) else 0 := Finset.sum_congr rfl (fun j _ => l j)
      rw [← a',← b']
      exact e
    simpa only [link,bit] using a
  · intro i
    have e := path i
    have f (k : Train p) : (∑ j, if link d k j then bit (x.next k j) else 0) = ∑ j,bit (x.next k j) :=
      Finset.sum_congr rfl (fun j _ => (bitEq k j).symm)
    have z : (∑ k, if d.path i 0 = d.path k 0 then
      (∑ j,if link d k j then bit (x.next k j) else 0) else 0) =
      (∑ k, if d.path i 0 = d.path k 0 then (1:ℝ) else 0)-1 := by
      simp only [f]
      simp only [startSeg,Finset.sum_ite_irrel,Finset.sum_const_zero] at e
      simpa only [eq_comm (a := d.path i 0)] using e
    simpa only [link,bit] using z
  · intro i
    have c := ct i
    have g := Railway.count d x i
    dsimp only at g c
    rw [fixed] at g
    rw [g] at c
    have e : (∑ j,bit (x.next i j)) = ∑ j,if link d i j then bit (x.next i j) else 0 :=
      Finset.sum_congr rfl (fun j _ => bitEq i j)
    rw [e] at c
    simpa only [link,bit] using c
  · intro i j a b hc
    have g := (safe i j a b hc).2.2.2.2
    simp only [overlapFlag] at g
    simp only [bit,decide_eq_true_eq,mul_comm d.bigM,ge_iff_le] at g ⊢
    exact g
end Reverse

theorem effective (p : GParam) (d : GInput p) (ad : (gold p).accepts d)
    (hd : Reverse.regular d) (v : ℝ) :
    (∃ x, (gold p).feasible d x ∧ (gold p).value d x = v ∧
      ∀ i j a b, |(x.enter i a:ℝ) - (x.enter j b:ℝ)| ≤ d.bigM) ↔
    (∃ x, (submitted p).feasible d x ∧ (submitted p).value d x = v ∧
      ∀ i j a b, |(x.enter i a:ℝ) - (x.enter j b:ℝ)| ≤ d.bigM) := by
  constructor
  · rintro ⟨x,h,e,q⟩
    exact ⟨x,Reverse.backward hd h,e,q⟩
  · rintro ⟨x,h,e,q⟩
    obtain ⟨a,b⟩ := forwardRail p d x ad h q
    exact ⟨_,a,b.trans e,q⟩
end
#print axioms SortProof.chain
#print axioms forwardRail
#print axioms Reverse.backward
#print axioms effective





#check effective

#check SortProof.chain
#check forwardRail
#check Reverse.backward
#check effective
