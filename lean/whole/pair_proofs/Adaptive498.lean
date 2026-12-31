import Submission
import PlanGraph
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic.Linarith

/- Scalar price-independent feature model, with a fixed tie rule on
the public coordinates. Compare the complete observable and objective
for every legal horizon, including adaptive releases and refits. -/
namespace ScalarPricingProjection
open PrivateScalarPricing
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {p : Parameter} {d : Input p} {x y : Plan p}

theorem equalRevenue (d : Input p) (x y : Plan p) :
    (submitted p).value d x = (WholeReference.model p).value d y := by
  change (∑ t : T p, (if t.val < p.explore then (1 : ℝ)/2 else (1 : ℝ)/1) *
    logistic (d.theta * feature d t)) = oracle d - loss d
  unfold oracle loss
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm d.theta (feature d t)]
  split_ifs <;> ring

theorem quoted (hx : (submitted p).feasible d x) (j : Fin 128) (t : T p) :
    (x j).price t = if t.val < p.explore then (d.marks j).explore t else 1 := by
  dsimp only [submitted] at hx
  simpa only [div_one] using hx.1 j t

theorem bought (hx : (submitted p).feasible d x) (j : Fin 128) (t : T p) :
    (x j).sale t = decide ((d.marks j).buy t < logistic (feature d t * d.theta)) := by
  dsimp only [submitted] at hx
  rw [mul_comm (feature d t) d.theta]
  exact hx.2.1 j t

private theorem simplified {w : Marks p} {z : Trace p} (h : realizes d w z)
    (t : T p) (ht : t.val < p.explore) :
    z.cache t = previous z.cache d.rho t ∧ z.calls t = previous z.calls 0 t ∧
    z.estimate t = previous z.estimate 0 t := by
  have a := (h t).1
  simpa [not_le.mpr ht] using a

theorem referenceExploration (hx : (WholeReference.model p).feasible d x)
    (j : Fin 128) (t : T p) (ht : t.val < p.explore) :
    (x j).cache t = d.rho ∧ (x j).estimate t = 0 ∧ (x j).calls t = 0 := by
  change ∀ k, realizes d (d.marks k) (x k) at hx
  generalize he : t.val = n
  induction n generalizing t with
  | zero =>
    obtain ⟨hc, hn, hu⟩ := simplified (hx j) t ht
    rw [hc, hn, hu]
    simp [previous, he]
  | succ n ih =>
    let r : T p := ⟨n, by omega⟩
    have hr : r.val < p.explore := by change n < p.explore; omega
    obtain ⟨h0,h1,h2⟩ := ih r hr rfl
    obtain ⟨hc, hn, hu⟩ := simplified (hx j) t ht
    have pos : 0 < t.val := by omega
    have idx : (⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : T p) = r :=
      Fin.ext (by change t.val - 1 = n; omega)
    rw [hc, hn, hu]
    simp [previous, pos, idx, h0, h1, h2]

end
end ScalarPricingProjection
#print axioms ScalarPricingProjection.equalRevenue
#print axioms ScalarPricingProjection.quoted
#print axioms ScalarPricingProjection.bought
#print axioms ScalarPricingProjection.referenceExploration

namespace AdaptivePricing
open PrivateScalarPricing ScalarPricingProjection
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {p : Parameter} {d : Input p} {x : Plan p}

private def levels (p : Parameter) : ℝ :=
  ∑ k : T p, if 2^k.val < p.periods then (1:ℝ)/1 else 0/1

theorem levelCount (p : Parameter) : levels p = depth p := by
  let n := p.periods
  let b := (n-1).log2 + 1
  have hn : 2 ≤ n := p.limits.1
  have h0 : n-1 ≠ 0 := by omega
  have hb : b ≤ n := (Nat.log2_lt h0).mpr (by have := Nat.lt_two_pow n; omega)
  let f := fun k : ℕ => if 2^k < n then (1:ℝ)/1 else 0/1
  have flag : ∀ k, 2^k < n ↔ k < b := by
    intro k
    have h := Nat.le_log2 (k:=k) h0
    dsimp [b]
    omega
  change (∑ i : Fin n, f i.val) = (b:ℝ)
  rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_range_add_sum_Ico f hb]
  have hOne : ∀ k ∈ Finset.range b, f k = 1 := by
    intro k hk
    simp [f, (flag k).mpr (Finset.mem_range.mp hk)]
  have hZero : ∀ k ∈ Finset.Ico b n, f k = 0 := by
    intro k hk
    have h : ¬ 2^k < n := mt (flag k).mp (not_lt.mpr (Finset.mem_Ico.mp hk).1)
    simp [f, h]
  rw [Finset.sum_congr rfl hOne, Finset.sum_eq_zero hZero]
  simp

private theorem dvdTest (a b : ℕ) : a / b * b = a ↔ b ∣ a := by
  constructor
  · intro h
    exact ⟨a / b, (mul_comm b _).trans h |>.symm⟩
  · exact Nat.div_mul_cancel

private theorem uniqueBit (t : T p) :
    ∃ k : T p, blockWidth p t = 2^k.val ∧
      ∀ j : T p, (2^j.val ∣ t.val+1 ∧ ¬2 * 2^j.val ∣ t.val+1) ↔ j = k := by
  let e := t.val + 1
  obtain ⟨v, _, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right e (2^p.periods))
  have base : 2^v ∣ e := h ▸ Nat.gcd_dvd_left e (2^p.periods)
  have hv : v < p.periods :=
    lt_of_lt_of_le (Nat.lt_two_pow v) (le_trans (Nat.le_of_dvd (Nat.succ_pos _) base) t.isLt)
  have divs (j : T p) : 2^j.val ∣ e ↔ j.val ≤ v := by
    constructor
    · intro hdiv
      have d := Nat.dvd_gcd hdiv (Nat.pow_dvd_pow 2 (le_of_lt j.isLt))
      rw [h] at d
      have hle := Nat.le_of_dvd (by positivity) d
      by_contra! hlt
      have higher := Nat.pow_le_pow_right (by decide : (2:ℕ)>0) (show v+1 ≤ j.val from hlt)
      rw [pow_succ] at higher
      have hp : 0 < (2:ℕ)^v := by positivity
      omega
    · intro le
      exact dvd_trans (Nat.pow_dvd_pow 2 le) base
  have noExtra : ¬ 2 * 2^v ∣ e := by
    intro he
    rw [mul_comm, ← pow_succ] at he
    have hd := Nat.dvd_gcd he (Nat.pow_dvd_pow 2 (show v + 1 ≤ p.periods from hv))
    rw [h] at hd
    have bad := Nat.le_of_dvd (by positivity) hd
    rw [pow_succ] at bad
    omega
  refine ⟨⟨v,hv⟩, h, fun j => ?_⟩
  constructor
  · rintro ⟨hd, noHigher⟩
    apply Fin.ext
    apply le_antisymm ((divs j).mp hd)
    by_contra! hlt
    apply noHigher
    rw [mul_comm, ← pow_succ]
    exact dvd_trans (Nat.pow_dvd_pow 2 hlt) base
  · rintro rfl
    exact ⟨base, noExtra⟩
#print axioms AdaptivePricing.levelCount

private def covNoise (d : Input p) : ℝ :=
  let delta := d.delta1 / (2 * levels p)
  Real.sqrt (2 * Real.log ((5 / 4) / delta)) /
    (d.eps1 / (2 * levels p * Real.log (1 / delta)))

private def rawRelease (d : Input p) (w : Marks p) (n : ℕ) : ℝ :=
  ∑ t : T p, ∑ k : T p,
    let e := t.val+1
    let b := 2^k.val
    if e ≤ n ∧ n < e+b ∧ e / b * b = e ∧ ¬ e / (2*b) * (2*b) = e then
      (∑ s : T p, if e-b ≤ s.val ∧ s.val < e then feature d s * feature d s else 0/1) +
      covNoise d * w.tree t
    else 0/1

theorem releaseEqual (d : Input p) (w : Marks p) (n : ℕ) :
    rawRelease d w n = release d w n := by
  have noise : covNoise d = covSD d := by
    simp only [covNoise, levelCount]
    rfl
  unfold rawRelease release
  refine Finset.sum_congr rfl ?_
  intro t _
  obtain ⟨k, width, bits⟩ := uniqueBit t
  rw [Finset.sum_eq_single k]
  · simp only [dvdTest, (bits k).mpr rfl, not_false_eq_true, and_true, width, div_one, pow_two, noise]
  · intro j _ hj
    simp only [dvdTest, bits, hj, and_false, if_false, div_one]
  · simp

private def rawLoss (d : Input p) (w : Marks p) (z : Trace p)
    (t : T p) (i : Fin p.cap) (u : ℝ) :=
  (∑ j : T p, if j.val < t.val then
    Real.log (1 + Real.exp (feature d j * u)) -
      (if z.sale j = true then feature d j * u else 0 / 1) else 0 / 1) +
   max d.rho (2 * (2 + Real.exp (2 / 1) + Real.exp (-2 / 1)) / fitEps d) * (u*u) / 2 +
   2 / fitEps d * Real.sqrt (8 * Real.log (2 / fitDelta d) + 4 * fitEps d) * w.fit i * u

theorem lossEqual (d : Input p) (w : Marks p) (z : Trace p)
    (t : T p) (i : Fin p.cap) (u : ℝ) :
    rawLoss d w z t i u = disutility d w z t i u := by
  simp only [rawLoss, disutility, ridge, fitSD, div_one, pow_two]
  ring
#print axioms AdaptivePricing.releaseEqual
#print axioms AdaptivePricing.lossEqual

private def aligned (t r : T p) := t.val = r.val + 1 ∧ p.explore ≤ t.val

private def Rows (d : Input p) (x : Plan p)
    (rel : Input p → Marks p → ℕ → ℝ)
    (cost : Input p → Marks p → Trace p → T p → Fin p.cap → ℝ → ℝ) : Prop :=
  (∀ (j : Fin 128) (t : T p), (x j).price t =
    if t.val < p.explore then (d.marks j).explore t else (1:ℝ)/1) ∧
  (∀ (j : Fin 128) (t : T p), (x j).sale t =
    decide ((d.marks j).buy t < logistic (d.theta * feature d t))) ∧
  (∀ (j : Fin 128) (t : T p), t.val < p.explore →
    (x j).cache t = d.rho ∧ (x j).estimate t = 0 ∧ (x j).calls t = 0) ∧
  (∀ (j : Fin 128) (t r : T p), aligned t r →
    let next := rel d (d.marks j) t.val + d.rho
    let z := x j
    if 2*z.cache r < next ∧ z.calls r < p.cap then
      z.cache t = next ∧ z.calls t = z.calls r + 1
    else z.cache t = z.cache r ∧ z.estimate t = z.estimate r ∧ z.calls t = z.calls r) ∧
  (∀ (j : Fin 128) (t r : T p) (i : Fin p.cap),
    let next := rel d (d.marks j) t.val + d.rho
    let z := x j
    (aligned t r ∧ (2*z.cache r < next ∧ z.calls r < p.cap) ∧ i.val = z.calls r) →
    ∀ q : ℝ, (-2/1 ≤ q ∧ q ≤ 2) →
       cost d (d.marks j) z t i (z.estimate t) ≤ cost d (d.marks j) z t i q) ∧
  (∀ (j : Fin 128) (t : T p), 0 < (x j).cache t ∧
    (-2/1 ≤ (x j).estimate t ∧ (x j).estimate t ≤ 2) ∧ (x j).calls t ≤ p.cap)

private theorem current (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ Rows d x release disutility := by
  change Rows d x rawRelease rawLoss ↔ _
  have r : @rawRelease p = @release p := by
    funext a w n
    exact releaseEqual a w n
  have l : @rawLoss p = @disutility p := by
    funext a w z t i u
    exact lossEqual a w z t i u
  rw [r,l]

-- Normalize the predecessor access without extending the first time slot.
private theorem adjacency {α : Type} (v : T p → α) (v0 : α) {t r : T p}
    (h : t.val = r.val + 1) : previous v v0 t = v r := by
  unfold previous
  rw [if_pos (show 0 < t.val by omega)]
  congr 1
  exact Fin.ext (by simp [h])

private def update (d : Input p) (w : Marks p) (z : Trace p) (t : T p)
    (c u : ℝ) (n : ℕ) : Prop :=
  let a := d.rho + release d w t.val
  if go : p.explore ≤ t.val ∧ 2*c < a ∧ n < p.cap then
    z.cache t = a ∧ z.calls t = n+1 ∧ -2 ≤ z.estimate t ∧ z.estimate t ≤ 2 ∧
      ∀ q : ℝ, -2 ≤ q → q ≤ 2 →
        disutility d w z t ⟨n,go.2.2⟩ (z.estimate t) ≤ disutility d w z t ⟨n,go.2.2⟩ q
  else z.cache t = c ∧ z.calls t = n ∧ z.estimate t = u

private theorem transition (h : (WholeReference.model p).feasible d x)
    (j : Fin 128) (t r : T p) (a : t.val = r.val + 1) :
    update d (d.marks j) (x j) t ((x j).cache r) ((x j).estimate r) ((x j).calls r) := by
  change ∀ j, realizes d (d.marks j) (x j) at h
  rw [← adjacency (x j).cache d.rho a, ← adjacency (x j).estimate 0 a,
      ← adjacency (x j).calls 0 a]
  exact (h j t).1

theorem referenceBounds (hx : (WholeReference.model p).feasible d x)
    (j : Fin 128) (t : T p) :
    0 < (x j).cache t ∧ (-2 ≤ (x j).estimate t ∧ (x j).estimate t ≤ 2) ∧ (x j).calls t ≤ p.cap := by
  generalize he : t.val = n
  induction n generalizing t with
  | zero =>
    have et : t.val < p.explore := by have h := p.limits.2.1; omega
    obtain ⟨hc,hu,hn⟩ := referenceExploration hx j t et
    rw [hc,hu,hn]
    norm_num
    exact lt_of_lt_of_le zero_lt_one d.valid.2.2.1
  | succ n ih =>
    let r : T p := ⟨n, by omega⟩
    obtain ⟨hc,hu,hn⟩ := ih r rfl
    have h := transition hx j t r he
    unfold update at h
    dsimp only at h
    split at h
    · rename_i go
      obtain ⟨c,b,l,u,_⟩ := h
      rw [c,b]
      exact ⟨lt_trans (by linarith) go.2.1, ⟨l,u⟩, go.2.2⟩
    · rw [h.1,h.2.1,h.2.2]
      exact ⟨hc,hu,hn⟩

theorem forward (hx : (WholeReference.model p).feasible d x) :
    (submitted p).feasible d x := by
  apply (current d x).mpr
  have feasible : ∀ j, realizes d (d.marks j) (x j) := hx
  refine ⟨?_, ?_, referenceExploration hx, ?_, ?_, ?_⟩
  · intro j t
    simpa only [div_one] using (feasible j t).2.1
  · intro j t
    rw [mul_comm d.theta]
    exact (feasible j t).2.2
  · intro j t r h
    have step := transition hx j t r h.1
    dsimp only [update] at step ⊢
    rw [add_comm (release d (d.marks j) t.val)]
    split
    · rename_i go
      rw [dif_pos ⟨h.2,go⟩] at step
      exact ⟨step.1,step.2.1⟩
    · rename_i no
      rw [dif_neg (fun a => no a.2)] at step
      exact ⟨step.1,step.2.2,step.2.1⟩
  · intro j t r i
    dsimp only
    intro h q hq
    obtain ⟨a,g,hi⟩ := h
    rw [add_comm (release d (d.marks j) t.val)] at g
    have step := transition hx j t r a.1
    dsimp only [update] at step
    rw [dif_pos ⟨a.2,g⟩] at step
    have same : i = ⟨(x j).calls r,g.2⟩ := Fin.ext hi
    rw [same]
    rw [div_one] at hq
    exact step.2.2.2.2 q hq.1 hq.2
  · intro j t
    simpa only [div_one] using referenceBounds hx j t
#print axioms AdaptivePricing.referenceBounds
#print axioms AdaptivePricing.forward

theorem reverse (hx : (submitted p).feasible d x) :
    (WholeReference.model p).feasible d x := by
  have rows := (current d x).mp hx
  obtain ⟨_,_,init,steps,fit,bounds⟩ := rows
  change ∀ j, realizes d (d.marks j) (x j)
  intro j t
  refine ⟨?_, quoted hx j t, bought hx j t⟩
  change update d (d.marks j) (x j) t (previous (x j).cache d.rho t)
    (previous (x j).estimate 0 t) (previous (x j).calls 0 t)
  by_cases early : t.val < p.explore
  · obtain ⟨hc, hu, hn⟩ := init j t early
    unfold update
    dsimp only
    rw [dif_neg (fun a => (not_le.mpr early) a.1), hc, hn, hu]
    by_cases pos : 0 < t.val
    · let r : T p := ⟨t.val-1, by omega⟩
      have a : t.val = r.val + 1 := by change t.val = t.val-1+1; omega
      rw [adjacency _ _ a, adjacency _ _ a, adjacency _ _ a]
      obtain ⟨c, u, n⟩ := init j r (by omega)
      exact ⟨c.symm,n.symm,u.symm⟩
    · simp [previous,pos]
  · have adaptive := le_of_not_gt early
    have pos : 0 < t.val := Nat.le_trans p.limits.2.1 adaptive
    let r : T p := ⟨t.val-1, by omega⟩
    have a : t.val = r.val+1 := by change t.val = t.val-1+1; omega
    have step := steps j t r ⟨a,adaptive⟩
    rw [adjacency _ _ a, adjacency _ _ a, adjacency _ _ a]
    dsimp only [update] at step ⊢
    rw [add_comm (release d (d.marks j) t.val)] at step
    split
    · rename_i go
      rw [if_pos go.2] at step
      have dom := (bounds j t).2.1
      rw [div_one] at dom
      refine ⟨step.1,step.2,dom.1,dom.2,?_⟩
      intro q lo hi
      have gate := go.2
      rw [add_comm d.rho] at gate
      exact fit j t r ⟨(x j).calls r,go.2.2⟩ ⟨⟨a,adaptive⟩,gate,rfl⟩ q
        ⟨by simpa only [div_one] using lo,hi⟩
    · rename_i no
      rw [if_neg (fun a => no ⟨adaptive,a⟩)] at step
      exact ⟨step.1,step.2.2,step.2.1⟩

theorem allPeriods : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl, ?_⟩
  intro d _ plan value
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,forward hx,hp,(equalRevenue d x x).trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,reverse hx,hp,(equalRevenue d x x).symm.trans hv⟩
end
end AdaptivePricing
#print axioms AdaptivePricing.reverse
#print axioms AdaptivePricing.allPeriods
