"""Kernel-checked transport and boundary cases for three public contracts."""

# A missing arc has zero flow, so masking it leaves every sum unchanged.
# The reference input invariant yields the extra network response bounds.
_BASKET = """
open scoped BigOperators

private theorem gated (a b lo hi : ℝ) (flag : Bool)
    (h : a ≤ b ∧ 0 ≤ b ∧ b ≤ a - lo * (1 - (if flag then 1 else 0)) ∧
      b ≤ hi * (if flag then 1 else 0)) : b = max a 0 := by
  refine le_antisymm ?_ (max_le h.1 h.2.1)
  cases flag
  · exact le_trans (show b ≤ 0 by simpa using h.2.2.2) (le_max_right ..)
  · exact le_trans (show b ≤ a by simpa using h.2.2.1) (le_max_left ..)

private theorem transportDomain {p : GParam} (d : GInput p) (x : GPlan p) :
    (∀ i j k, if d.arc i j = true then x.flow i j k ≥ 0 else x.flow i j k = 0) ↔
    (∀ i j k, 0 ≤ x.flow i j k ∧ (d.arc i j = false → x.flow i j k = 0)) := by
  constructor
  · intro h i j k
    have hk := h i j k
    cases e : d.arc i j <;> simp [e] at hk ⊢
    · exact ⟨hk.ge, hk⟩
    · exact hk
  · intro h i j k
    cases e : d.arc i j
    · exact (h i j k).2 e
    · exact (h i j k).1

private theorem maskedFlow {p : GParam} {d : GInput p} {x : GPlan p}
    (h : ∀ i j k, 0 ≤ x.flow i j k ∧ (d.arc i j = false → x.flow i j k = 0)) (i j k) :
    (if d.arc i j = true then x.flow i j k else 0) = x.flow i j k := by
  cases e : d.arc i j
  · exact ((h i j k).2 e).symm
  · rfl

private theorem maskedCost {p : GParam} {d : GInput p} {x : GPlan p}
    (h : ∀ i j k, 0 ≤ x.flow i j k ∧ (d.arc i j = false → x.flow i j k = 0)) (i j) :
    (if d.arc i j = true then ∑ k, d.transport i j k * x.flow i j k else 0) =
      ∑ k, d.transport i j k * x.flow i j k := by
  cases e : d.arc i j
  · simp [fun k => (h i j k).2 e]
  · rfl
"""
_BASKET_BRANCH = """  | ortopia_try 4500000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [gold, WholeReference.model, submitted] at hx ⊢
        ortopia_open hx [inDomain, pre, bit]
        obtain ⟨hf, hb, hdel, hp, ht, hn, hsa, hsu, hdom, hth, hi, hr, hs⟩ := hx
        have init : x.activation 0 = x.food := funext hi
        simp only [gold, WholeReference.model] at hd
        ortopia_open hd [pre]
        have hrange := hd.2.2 x.activation (by rw [init]; exact hdom)
          (fun l r => by
            have h := hr l r
            rw [← h.1]
            exact gated _ _ (d.low l r) (d.high l r) (x.active l r) h.2)
        simp only [maskedFlow hf, Finset.mul_sum]
        refine ⟨(transportDomain d x).mpr hf, hb, hdel, hp, ht, hn, ⟨hsa, hsu⟩, hdom.1,
          hdom.2, hi, fun l r => (hr l r).1, ?_, fun l r =>
            ⟨(hr l r).2.2.1, (hr l r).2.1⟩, fun l r => ?_, hs, hth⟩
        · intro l r
          rw [(hr l r).1]
          exact hrange l r
        · have pair := (hr l r).2.2.2
          cases e : x.active l r <;> simp [e] at pair ⊢ <;> exact pair
      · have hf := hx.1
        simp only [gold, WholeReference.model, submitted, maskedCost hf, maskedFlow hf, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro _ _
        exact Finset.sum_comm
    · intro d hd x hx
      have hf := (transportDomain d x).mp hx.1
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [gold, WholeReference.model, submitted, maskedFlow hf, Finset.mul_sum] at hx ⊢
        ortopia_open hx [inDomain, pre, bit]
        obtain ⟨_, hb, hdel, hp, ht, hn, ⟨hsa, hsu⟩, hfood, hcat, hi, hpre, _, hlo, hhi, hs, hth⟩ := hx
        refine ⟨hf, hb, hdel, hp, ht, hn, hsa, hsu, ⟨hfood, hcat⟩, hth, hi,
          fun l r => ⟨hpre l r, (hlo l r).2, (hlo l r).1, ?_⟩, hs⟩
        have pair := hhi l r
        cases e : x.active l r <;> simp [e] at pair ⊢ <;> exact pair
      · simp only [gold, WholeReference.model, submitted, maskedCost hf, maskedFlow hf, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro _ _
        exact Finset.sum_comm
"""

# A single allowed trip starts and ends at the same node. This distinguishes
# mutually exclusive source/sink cases from a difference of two indicators.
_STOP = """
private abbrev w : GParam := ⟨1, 0, 1, 0, fun _ => 0, fun _ => 0⟩
private def sameStop : GInput w :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => false, fun _ _ => 0, fun _ _ _ => 0,
    fun _ _ _ => 0, fun _ => 1, fun _ _ _ _ => false, fun _ _ => 0, fun _ _ => 0, 0,
    fun _ _ => true, fun _ _ => true⟩
private def idle : GPlan w :=
  ⟨fun _ _ => false, fun _ _ _ => false, fun _ _ _ => false, fun _ => 0,
    fun _ _ => false, fun _ _ => false⟩
"""
_STOP_BRANCH = """  | ortopia_try 500000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.candOnly (a := gold w) (b := submitted w) sameStop idle ?_ ?_ ?_ (eqv w)
    · exact ⟨fun h => Fin.elim0 h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · simp [submitted, w, sameStop, idle]
    · rintro ⟨y, hy, hp, _⟩
      change y = idle at hp
      subst y
      have bad := hy.2.2.2.2.2.1 (Sum.inl 0) 0
      simp [sameStop, idle, w, WholeReference.N, WholeReference.H] at bad
"""

# Match adjacent periods and transport the binary selection counts from
# natural numbers to the real-valued constraints of the reference.
_HEALTH = """
open scoped BigOperators
private theorem neighboring {n : Nat} (t u : Fin (n+1)) (h : t.val + 1 = u.val) :
    ∃ j : Fin n, t = j.castSucc ∧ u = j.succ := by
  refine ⟨⟨t.val, ?_⟩, rfl, Fin.ext h.symm⟩
  omega

private theorem chooseCount {n : Nat} (f : Fin n → Bool) (z : Nat) :
    ((∑ j, if f j = true then (1 : Nat) else 0) ≤ 1 ∧
     z = ∑ j, (j.val + 1) * (if f j = true then 1 else 0)) ↔
    ((∑ j, if f j = true then (1 : ℝ) else 0) ≤ 1 ∧
     (z : ℝ) = ∑ j, ((j.val : ℝ) + 1) * (if f j = true then 1 else 0)) := by
  have c (b : Bool) : ((↑(if b = true then 1 else 0 : Nat)) : ℝ) =
      (if b = true then 1 else 0) := by cases b <;> simp
  have le (a : Nat) : a ≤ 1 ↔ (a : ℝ) ≤ 1 := by simp
  have eq (a : Nat) : z = a ↔ (z : ℝ) = (a : ℝ) := by simp
  rw [le, eq]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, c]
"""
_HEALTH_BRANCH = """  | ortopia_try 6000000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d _ y v
    have transfer (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold, WholeReference.model, submitted]
      have guard : True := trivial
      ortopia_open guard [positiveState, evolution, bit, number]
      simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul,
        mul_comm, mul_left_comm, mul_assoc]
      constructor
      · rintro ⟨⟨init, pos, steps⟩, ex, total, cap, loc⟩
        have upd (t : Fin p.horizon) := steps t.castSucc t.succ rfl
        refine ⟨?_, ⟨ex, total⟩, ?_, cap, ?_, ?_, ?_, ?_, ?_, ?_, pos, init,
          fun t => (upd t).1, fun t => (upd t).2.1, fun t => (upd t).2.2.1,
          fun t => (upd t).2.2.2.1, fun t => (upd t).2.2.2.2.1, fun t => (upd t).2.2.2.2.2⟩
        · intro i
          obtain ⟨a,b,c,_⟩ := loc i
          exact ⟨⟨a,c⟩,b⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := loc i
          exact ⟨(q t).1, (q t).2.1, (q t).2.2.1⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,q,_⟩ := loc i
          exact q t.castSucc t.succ rfl
        · intro i
          obtain ⟨_,_,_,_,_,actual,count,_⟩ := loc i
          apply (chooseCount (x.choose i) (x.facilities i)).mpr
          exact ⟨count, by simpa only [mul_comm, mul_left_comm, mul_assoc] using actual⟩
        · intro i
          obtain ⟨_,_,_,a,b,_,_,c,_⟩ := loc i
          exact ⟨⟨a,b⟩,c⟩
        · intro i j
          obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := loc i
          obtain ⟨a,b,rest⟩ := q j
          cases e : x.choose i j <;> simp [e] at rest ⊢ <;> exact ⟨⟨a,b⟩,rest⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := loc i
          exact ⟨(q t).2.2.2.1, (q t).2.2.2.2.1⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := loc i
          simpa only [ge_iff_le, add_comm] using (q t).2.2.2.2.2
      · rintro ⟨fac,⟨ex,total⟩,bgt,cap,dc,choose,recip,links,minimum,bounds,pos,init,s1,s2,s3,s4,s5,s6⟩
        refine ⟨⟨init,pos,?_⟩, ex, total, cap, ?_⟩
        · intro t u h
          obtain ⟨j,rfl,rfl⟩ := neighboring t u h
          exact ⟨s1 j,s2 j,s3 j,s4 j,s5 j,s6 j⟩
        · intro i
          obtain ⟨⟨a,c⟩,b⟩ := fac i
          obtain ⟨⟨lower,upper⟩,sum⟩ := recip i
          obtain ⟨count,actual⟩ := (chooseCount (x.choose i) (x.facilities i)).mp (choose i)
          refine ⟨a,b,c,lower,upper,?_,count,sum,?_,?_,?_⟩
          · simpa only [mul_comm, mul_left_comm, mul_assoc] using actual
          · intro j
            obtain ⟨⟨l,h⟩,rest⟩ := links i j
            cases e : x.choose i j <;> simp [e] at rest ⊢ <;> exact ⟨l,h,rest⟩
          · intro t u h
            obtain ⟨j,rfl,rfl⟩ := neighboring t u h
            exact dc i j
          · intro t
            obtain ⟨l,m,h⟩ := bgt i t
            refine ⟨l,m,h,(minimum i t).1,(minimum i t).2,?_⟩
            simpa only [ge_iff_le, add_comm] using bounds i t
    constructor
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,(transfer x).mp hx,hp,hv⟩
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,(transfer x).mpr hx,hp,hv⟩
"""


def alternatives(pid):
    if pid == "P0024":
        return (), _BASKET, _BASKET_BRANCH
    if pid == "P0027":
        return (), _STOP, _STOP_BRANCH
    if pid == "P0053":
        return (), _HEALTH, _HEALTH_BRANCH
    return (), "", ""
