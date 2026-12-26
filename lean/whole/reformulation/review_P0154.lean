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

theorem effective (p : GParam) (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x)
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
  have safe := (effective p d x hx cover).2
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
#print axioms forwardRail

end
#print axioms effective
