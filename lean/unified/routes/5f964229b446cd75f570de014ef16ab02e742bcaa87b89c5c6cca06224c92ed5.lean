import Upgrade
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 题面声明两个标记当且仅当相应比较成立，等时取一，原稿 timeFlags 使用指示函数，有限大界仍用于安全不等式。
open Railway Reverse
def safeByTime {p : Parameter} (d : Input p) (x : Plan p) (i j : Train p) (a : Leg p i) (b : Leg p j) : Prop :=
  let exit := x.enter i a.succ
  let beginTime := x.enter j b.castSucc
  let endTime := x.enter j b.succ
  let check : ℝ := if beginTime ≤ exit then 1 else 0
  let inside : ℝ := if exit ≤ endTime then 1 else 0
  let active := check*inside*bit (x.leads i j (d.path i a))
  let u := x.speed j b.castSucc
  let v := x.cruiseSpeed j b
  let w := x.speed j b.succ
  let bound := fun (s t : Bool) => max u (max v w) / d.emergencyBrake + d.safety -
    (3-bit s-bit t-active)*d.bigM ≤ (endTime-exit : ℝ)
  bound (decide (u ≤ v)) (decide (v ≤ w)) ∧ bound (decide (v ≤ u)) (decide (w ≤ v)) ∧
  bound (decide (u = v)) (decide (v = w)) ∧ bound (decide (u ≤ v)) (decide (v = w)) ∧
  bound (decide (u = v)) (decide (w ≤ v)) ∧ bound (decide (u ≤ v)) (decide (w ≤ v))

def corrected (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => Reverse.regular d ∧ 0 < d.emergencyBrake ∧
    ∀ i j a b, d.checkPair i j a b = true ↔ i ≠ j ∧ uses d j (d.path i a) ∧
      ((d.moving (d.path j b) = true ∧ d.path i a = d.path j b) ∨
       (d.moving (d.path j b) = false ∧ d.moving (d.path i a) = false ∧
         ∃ e : Leg p j, e.val = b.val+1 ∧ d.path j e = d.path i a))
  feasible := fun d x => ordering d x ∧ (∀ k, x.speed k 0 = 0 ∧ x.speed k (Fin.last (p.extraLegs k+1)) = 0) ∧
    (∀ k e, trajectory d x k e) ∧ ∀ i j a b, d.checkPair i j a b = true → safeByTime d x i j a b
  observe := fun _ x => x
  value := fun _ x => ∑ k, (x.enter k (Fin.last (p.extraLegs k+1)) : ℝ)
  sense := .min
private theorem overlapFlag (s t u : Nat) (b : Bool) :
    (if s ≤ t then (1:ℝ) else 0)*(if t ≤ u then (1:ℝ) else 0)*bit b =
      (if ((t:ℝ) ≥ s ∧ (t:ℝ) ≤ u ∧ b = true) then (1:ℝ) else 0) := by
  by_cases a : s ≤ t <;> by_cases c : t ≤ u <;> cases b <;> simp [bit,a,c,ge_iff_le]

theorem gaps (p : GParam) (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) :
    (gold p).value d x = (submitted p).value d x ∧
    ∀ i j a b, d.checkPair i j a b = true → safeByTime d x i j a b := by
  refine ⟨rfl,?_⟩
  intro i j a b hc
  have h := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j a b hc
  unfold safeByTime
  simp only [overlapFlag]
  simp only [bit,decide_eq_true_eq,mul_comm d.bigM,ge_iff_le] at h ⊢
  exact h
theorem forwardRail (p : GParam) (d : GInput p) (x : GPlan p)
    (ad : (gold p).accepts d) (hx : (submitted p).feasible d x)
    :
    (corrected p).feasible d (trimmed d x) ∧
    (gold p).value d (trimmed d x) = (submitted p).value d x := by
  have safe := (gaps p d x hx).2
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
    simpa only [safeByTime,trimmed,if_pos sh] using z
variable {p : GParam} {d : GInput p} {x : GPlan p}
theorem backward (hd : regular d) (hx : (corrected p).feasible d x) : (submitted p).feasible d x := by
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
    have g := safe i j a b hc
    unfold safeByTime at g
    simp only [overlapFlag] at g
    simp only [bit,decide_eq_true_eq,mul_comm d.bigM,ge_iff_le] at g ⊢
    exact g
def asRoute (p : GParam) := { submitted p with observe := fun d x => trimmed d x }
theorem result (p : GParam) : PlanGraph.Equivalent (corrected p) (asRoute p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,backward hd.1 h,Reverse.unchanged h.1,rfl⟩
  · intro d hd x h
    have q := forwardRail p d x hd.2 h
    exact ⟨_,q.1,rfl,q.2⟩
end R15
end
#check R15.result
#print axioms R15.result

