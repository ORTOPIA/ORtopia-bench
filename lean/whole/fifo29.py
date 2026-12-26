"""Lean transfers for car sequencing and bus charging.

The lane proof uses uniqueness of lane selection to relate the two FIFO
conditions. The charging proof constructs states for arbitrary actual losses,
using a sum of clipped energy deliveries and induction on consecutive stops.

Each attempt supplies a proof over the parsed submission. The search may
fail on a different submission and must then yield to generic strategies.
"""

_P0020_HELPERS = r"""
open scoped BigOperators
namespace OrtopiaAssembly
open WholeReference
variable {p : Parameter}
abbrev b01 (b : Bool) : ℝ := if b = true then 1 else 0
abbrev rel (x : Plan p) (i v : V p) := ∑ l, b01 (x.released i v l)
def alignment (x : Plan p) :=
  (∀ v, (∑ l, b01 (x.lane v l)) = 1) ∧
  (∀ v l, (∑ i, b01 (x.released i v l)) ≤ b01 (x.lane v l)) ∧
  (∀ i v l, i < v → x.released i v l = false)
theorem nonneg (b : Bool) : 0 ≤ b01 b := by cases b <;> simp [b01]
theorem relNonneg (x : Plan p) (i v : V p) : 0 ≤ rel x i v :=
  Finset.sum_nonneg (fun _ _ => nonneg _)
theorem relLimit {x : Plan p} (ha : alignment x) (v : V p) :
    (∑ i, rel x i v) ≤ 1 := by
  unfold rel
  rw [Finset.sum_comm, ← ha.1 v]
  exact Finset.sum_le_sum (fun l _ => ha.2.1 v l)
theorem singleRel {x : Plan p} (ha : alignment x) (i v : V p) : rel x i v ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun a => rel x a v)
    (fun _ _ => relNonneg ..) (Finset.mem_univ i)) (relLimit ha v)
theorem usesLane {x : Plan p} (ha : alignment x) (i v : V p) (l : L p) :
    b01 (x.released i v l) ≤ b01 (x.lane v l) :=
  le_trans (Finset.single_le_sum (f := fun a => b01 (x.released a v l))
    (fun _ _ => nonneg _) (Finset.mem_univ i)) (ha.2.1 v l)
theorem uniqueLane {x : Plan p} (ha : alignment x) (i v : V p) (l : L p)
    (hl : x.lane v l = true) : rel x i v = b01 (x.released i v l) := by
  unfold rel
  rw [Finset.sum_eq_single l]
  · intro k _ hk
    have h0 := Finset.sum_erase_add Finset.univ (fun t => b01 (x.lane v t)) (Finset.mem_univ l)
    dsimp only at h0
    rw [ha.1 v, hl, show b01 true = 1 by rfl] at h0
    have h1 := Finset.single_le_sum (f := fun t => b01 (x.lane v t))
      (fun _ _ => nonneg _) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    apply le_antisymm _ (nonneg _)
    exact le_trans (usesLane ha i v k) (le_trans h1 (by linarith))
  · simp

theorem fifoRule {x : Plan p} (ha : alignment x) (a v i : V p) (l : L p) :
    (b01 (x.lane a l) + b01 (x.lane v l) + rel x i v - 2 ≤
      ∑ t, if a ≤ t ∧ t < i then rel x t a else 0) ↔
    (b01 (x.lane a l) + b01 (x.released i v l) ≤
      (∑ t, if a ≤ t ∧ t < i then b01 (x.released t a l) else 0) + 1) := by
  have z1 : 0 ≤ ∑ t, if a ≤ t ∧ t < i then rel x t a else 0 :=
    Finset.sum_nonneg (fun _ _ => by split; exact relNonneg ..; exact le_rfl)
  have z2 : 0 ≤ ∑ t, if a ≤ t ∧ t < i then b01 (x.released t a l) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split; exact nonneg _; exact le_rfl)
  have u := singleRel ha i v
  have r := usesLane ha i v l
  by_cases h1 : x.lane a l = true
  · by_cases h2 : x.lane v l = true
    · simp only [uniqueLane ha _ a l h1, uniqueLane ha _ v l h2, h1, h2,
        show b01 true = 1 by rfl]
      constructor <;> intro h <;> linarith
    · simp only [b01, if_neg h2, if_pos h1] at r ⊢
      constructor <;> intro h <;> linarith
  · have w : b01 (x.lane v l) ≤ 1 := by cases h : x.lane v l <;> simp [b01]
    rw [show b01 (x.lane a l) = 0 from if_neg h1]
    constructor <;> intro h <;> linarith

theorem omit {x : Plan p} (ha : alignment x) (i v : V p) (l : L p) :
    (if v ≤ i then b01 (x.released i v l) else 0) = b01 (x.released i v l) := by
  by_cases h : v ≤ i
  · exact if_pos h
  · rw [if_neg h, ha.2.2 i v l (lt_of_not_ge h)]
    rfl
theorem stock {x : Plan p} (ha : alignment x) (i : V p) (l : L p) :
    (∑ t, if t ≤ i then ∑ v, b01 (x.released t v l) else 0) ≤
    ∑ t, if t ≤ i then b01 (x.lane t l) else 0 := by
  have b (t : V p) : (if t ≤ i then ∑ v, b01 (x.released t v l) else 0) =
      ∑ v, if t ≤ i then b01 (x.released t v l) else 0 := by
    by_cases ht : t ≤ i <;> simp [ht]
  simp_rw [b]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : v ≤ i
  · rw [if_pos h]
    refine le_trans ?_ (ha.2.1 v l)
    exact Finset.sum_le_sum (fun t _ => by split; exact le_rfl; exact nonneg _)
  · rw [if_neg h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro t _
    split
    · rename_i ht
      rw [ha.2.2 t v l (lt_of_le_of_lt ht (lt_of_not_ge h))]
      rfl
    · rfl

theorem capSplit (x : Plan p) (i : V p) (l : L p) :
    (∑ t, if t ≤ i then b01 (x.lane t l) - ∑ v, b01 (x.released t v l) else 0) =
    (∑ t, if t ≤ i then b01 (x.lane t l) else 0) -
      ∑ t, if t ≤ i then ∑ v, b01 (x.released t v l) else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t ≤ i <;> simp [h]

theorem switch {x : Plan p} (ha : alignment x) (i : V p) :
    (↑(1 - ∑ l, if x.released i i l = true then (1 : ℕ) else 0 : ℕ) : ℝ) =
      1 - rel x i i := by
  have h : (∑ l, if x.released i i l = true then (1 : ℕ) else 0) ≤ 1 := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    exact singleRel ha i i
  rw [Nat.cast_sub h]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

theorem relSwap (x : Plan p) (i : V p) :
    (∑ l, ∑ v, b01 (x.released i v l)) = ∑ v, rel x i v := Finset.sum_comm

theorem deviation (d : Input p) (x : Plan p) (v : V p) (w : W p) :
    (∑ k, if k ≤ v then ∑ i, ∑ j, d.requirement j w * b01 (x.placedConfig i k j) else 0) =
     ∑ j, d.requirement j w * ∑ k, if k ≤ v then ∑ i, b01 (x.placedConfig i k j) else 0 := by
  symm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k ≤ v
  · simp only [if_pos h, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [h]

theorem leSum {α : Type} [Fintype α] (f : α → ℕ) (n : ℕ) :
    (∑ i, f i) ≤ n ↔ (∑ i, (f i : ℝ)) ≤ (n : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_le]
theorem eqSum {α : Type} [Fintype α] (f : α → ℕ) (n : ℕ) :
    (∑ i, f i) = n ↔ (∑ i, (f i : ℝ)) = (n : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_inj]
theorem addLe (x y z : ℕ) : x + y ≤ z ↔ (x : ℝ) + (y : ℝ) ≤ (z : ℝ) := by
  rw [← Nat.cast_add, Nat.cast_le]
theorem oneLe (x y : ℕ) : x + 1 ≤ y + 1 ↔ x ≤ y := Nat.add_le_add_iff_right
theorem wnd1 (x y z : ℕ) : x + 1 + y ≤ z + 1 ↔ x + y ≤ z := by omega
theorem wnd2 (x y z : ℕ) : z + 1 ≤ x + 1 + y ↔ z ≤ x + y := by omega
theorem positive (x : ℕ) : 2 ≤ x + 1 ↔ 0 < x := by omega
theorem noEarly (b : Bool) : (if b = true then 1 else 0 : ℕ) = 0 ↔ b = false := by
  cases b <;> simp
theorem absSplit (x y z : ℝ) : |x - y| ≤ z ↔ (x-y ≤ z ∧ y-x ≤ z) := by
  rw [abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem mark (b : Bool) : (if b = true then (1 : ℝ) else 0) = b01 b := rfl
theorem natSumBound (i j k : ℕ) : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) ↔ i + j ≤ k := by
  rw [← Nat.cast_add, Nat.cast_le]
theorem fifoSum (x y a b : ℝ) : x + y + a + b ≤ 3 ↔ a + b + (x + y) ≤ 3 := by
  rw [add_assoc (x+y) a b, add_comm (x+y)]
theorem delay (a b c : ℝ) : (1 - a)*b + 1 ≤ c ↔ 1 + b*(1-a) ≤ c := by
  rw [mul_comm, add_comm]
theorem posRank (a b c : ℝ) : 1 + a - b ≤ c ∧ c ≤ 1 + a + b ↔
    a + 1 ≤ c + b ∧ c ≤ a + 1 + b := by rw [add_comm (1 : ℝ), sub_le_iff_le_add]
theorem relRank (a b c : ℝ) : 1 - a ≤ b - c ↔ c + 1 ≤ b + a := by
  constructor <;> intro h <;> linarith
end OrtopiaAssembly
open OrtopiaAssembly
"""

_P0020_BRANCH = r"""  | ortopia_try 3000000 =>
    apply Pilot.Finding.equivalent
    intro p
    have L (d : GInput p) (x : GPlan p) : (gold p).feasible d x → alignment x := by
      intro hx
      exact ⟨fun i => (hx.2.2.2.2.1 i).1,
        hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.1⟩
    have R (d : GInput p) (x : GPlan p) : (submitted p).feasible d x → alignment x := by
      intro hx
      obtain ⟨⟨_,_,_,early⟩,_,_,_,_,_,lane,_,_,_,_,lim,_⟩ := hx
      simp only [noEarly, ge_iff_le, gt_iff_lt, eqSum, leSum, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_zero, Nat.cast_one, mark] at early lane lim
      refine ⟨lane, ?_, early⟩
      intro v l
      have h := lim v l
      have eq (i : WholeReference.V p) :
          (if v ≤ i then b01 (x.released i v l) else 0) = b01 (x.released i v l) := by
        by_cases he : v ≤ i
        · exact if_pos he
        · rw [if_neg he, early i v l (lt_of_not_ge he)]
          rfl
      simp only [eq] at h
      exact h
    have H (d : GInput p) (x : GPlan p) (ha : alignment x) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have hx : True := trivial
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hx [bit, carPos, pos, ideal, body, colour, releases]
      simp only [ge_iff_le, gt_iff_lt, wnd1, wnd2, positive, oneLe, noEarly]
      simp only [eqSum, leSum, addLe, Nat.cast_sum, Nat.cast_ite, Nat.cast_add,
        Nat.cast_mul, switch ha, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mark]
      simp only [omit ha, relSwap, capSplit, deviation, absSplit, natSumBound,
        delay, posRank, relRank, fifoSum]
      constructor
      · rintro ⟨choice,bal,win,ch,lanes,fill,fifo,early,ex,lim,_,del,dr,rr,cap,laneLim,
          cfg,inter,dev⟩
        refine ⟨⟨fun i => ⟨(ch i).1,(ch i).2.1⟩, fun i j => (cfg i j).2,
          fun i w => (dev i w).1, early⟩, choice, bal, fun m i => win i m,
          ?_, ?_, fun i => (lanes i).1, fun i => (lanes i).2, fill,
          fun l v a b => fifo a b v l, lim, laneLim, ?_, ?_, del, dr,
          fun v i => rr i v, fun i j => (cfg i j).1, ?_, fun i w => (dev i w).2⟩
        · intro b i
          simpa only [Finset.sum_sub_distrib] using (ch i).2.2.1 b
        · intro m i
          simpa only [Finset.sum_sub_distrib] using (ch i).2.2.2 m
        · exact fun l a v i h => (fifoRule ha a v i l).mp (ex a v i l h.1 h.2)
        · exact fun i l => ⟨stock ha i l, by simpa only [sub_le_iff_le_add,add_comm] using cap i l⟩
        · intro i v j
          have h := inter i v j
          exact ⟨h.2.1,h.1,by simpa only [add_comm] using h.2.2⟩
      · rintro ⟨⟨ch,box,dn,early⟩,choice,bal,win,body,colour,lane,slot,fill,fifo,lim,
          laneLim,ex,cap,del,dr,rr,cfg,inter,dev⟩
        refine ⟨choice,bal,fun i m => win m i, ?_,fun i => ⟨lane i,slot i⟩,fill,
          fun a b v l => fifo l v a b, early, ?_,lim,relLimit ha,del,dr,
          fun i v => rr v i,?_,laneLim,fun i j => ⟨cfg i j, box i j⟩,?_,
          fun i w => ⟨dn i w, dev i w⟩⟩
        · intro i
          refine ⟨(ch i).1,(ch i).2,?_,?_⟩
          · intro b
            simpa only [Finset.sum_sub_distrib] using body b i
          · intro m
            simpa only [Finset.sum_sub_distrib] using colour m i
        · exact fun a v i l h g => (fifoRule ha a v i l).mpr (ex l a v i ⟨h,g⟩)
        · exact fun i l => by simpa only [sub_le_iff_le_add,add_comm] using (cap i l).2
        · intro i v j
          have h := inter i v j
          exact ⟨h.2.1,h.1,by simpa only [add_comm] using h.2.2⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(H d x (L d x h)).mp h,rfl,rfl⟩
    · exact fun d _ x h => ⟨x,(H d x (R d x h)).mpr h,rfl,rfl⟩
"""

_P0052_HELPERS = r"""
open scoped BigOperators
namespace OrtopiaCharging
open WholeReference
abbrev bit (b : Bool) : ℝ := if b = true then 1 else 0
theorem bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

/-- Clipping successive nonnegative charges to the unused capacity gives
    the same total as clipping the whole block once. -/
theorem truncate {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (r : ℝ) (hr : 0 ≤ r) :
    (∑ i, min (a i) (max (r - ∑ j, if j.val < i.val then a j else 0) 0)) =
      min r (∑ i, a i) := by
  induction m with
  | zero => simp [min_eq_right hr]
  | succ m ih =>
    let b (i : Fin m) := a i.castSucc
    have h0 (i : Fin m) : (∑ j, if j.val < i.castSucc.val then a j else 0) =
        ∑ j, if j.val < i.val then b j else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [b, not_lt_of_ge (Nat.le_of_lt i.isLt)]
    have h1 : (∑ j, if j.val < (Fin.last m).val then a j else 0) = ∑ i, b i := by
      rw [Fin.sum_univ_castSucc]
      simp [b, Fin.isLt]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc a, h1]
    simp_rw [h0]
    change (∑ i, min (b i) (max (r - ∑ j, if j.val < i.val then b j else 0) 0)) +
      min (a (Fin.last m)) (max (r - ∑ i, b i) 0) = min r ((∑ i, b i) + a (Fin.last m))
    rw [ih b (fun i => ha i.castSucc)]
    have hl := ha (Fin.last m)
    rcases le_total r (∑ i, b i) with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), min_eq_right hl, add_zero,
        min_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      rcases le_total (a (Fin.last m)) (r - ∑ i, b i) with ht|ht
      · rw [min_eq_left ht, min_eq_right (by linarith)]
      · rw [min_eq_right ht, min_eq_left (by linarith)]
        linarith

def previous {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then c else ∑ j, if j.val + 1 = i.val then f j else 0
theorem prevSucc {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i j : Fin n) (h : j.val + 1 = i.val) :
    previous c f i = f j := by
  have aux (u : Fin n) : u.val + 1 = i.val ↔ u = j :=
    ⟨fun he => Fin.ext (Nat.add_right_cancel (he.trans h.symm)), by rintro rfl; exact h⟩
  unfold previous
  rw [if_neg (by omega)]
  simp_rw [aux]
  simp
theorem initialOrPrev {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i : Fin n) (loss q : ℝ) :
    q = previous c f i - loss ↔
      (i.val = 0 → q = c - loss) ∧ (∀ j, j.val + 1 = i.val → q = f j - loss) := by
  constructor
  · rintro rfl
    exact ⟨fun h => by simp [previous,h], fun j h => by rw [prevSucc c f i j h]⟩
  · intro h
    by_cases hi : i.val = 0
    · simpa [previous,hi] using h.1 hi
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
      rw [prevSucc c f i j hj]
      exact h.2 j hj

theorem tracePlan {n m : ℕ} (cap : ℝ) (arrival departure loss : Fin n → ℝ)
    (charge : Fin n → Fin m → ℝ) (hc : ∀ i w, 0 ≤ charge i w)
    (ha : ∀ i, arrival i = previous cap departure i - loss i)
    (hd : ∀ i, departure i = arrival i + ∑ w, charge i w)
    (hu : ∀ i, departure i ≤ cap)
    (e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i ∧ e i ≤ loss i) :
    ∃ f : Fin n → ℝ, ∀ i,
      let y := previous cap f i - e i
      let step := fun w => min (charge i w)
        (max (cap - y - ∑ l, if l.val < w.val then charge i l else 0) 0)
      f i = y + ∑ w, step w ∧ arrival i ≤ y ∧ y ≤ f i ∧
        (departure i ≤ f i ∧ f i ≤ cap) ∧ ∀ w, 0 ≤ step w ∧ step w ≤ charge i w := by
  let state : ℕ → ℝ := Nat.rec cap (fun j prev =>
    if h : j < n then min cap (prev - e ⟨j,h⟩ + ∑ w, charge ⟨j,h⟩ w) else prev)
  let f (i : Fin n) := state (i.val+1)
  have step (i : Fin n) : f i = min cap (state i.val - e i + ∑ w, charge i w) := by
    change (if h : i.val < n then min cap
        (state i.val - e ⟨i.val,h⟩ + ∑ w, charge ⟨i.val,h⟩ w) else state i.val) = _
    rw [dif_pos i.isLt]
  have inv : ∀ j, j ≤ n → state j ≤ cap ∧ ∀ i : Fin n, i.val + 1 = j → departure i ≤ state j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨le_rfl, fun i h => by omega⟩
    | succ j ih =>
      intro hj
      let i : Fin n := ⟨j, hj⟩
      have hstep : state (j+1) = min cap (state j - e i + ∑ w, charge i w) := step i
      rw [hstep]
      refine ⟨min_le_left .., ?_⟩
      intro v hv
      have eq : v = i := Fin.ext (Nat.add_right_cancel hv)
      subst v
      refine le_min (hu i) ?_
      rw [hd i,ha i]
      apply add_le_add _ le_rfl
      apply sub_le_sub _ (he i).2
      by_cases hz : j = 0
      · simp [previous,i,hz,state]
      · let k : Fin n := ⟨j-1, by omega⟩
        have hk : k.val + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
        rw [prevSucc cap departure i k hk]
        exact (ih (by omega)).2 k hk
  refine ⟨f, ?_⟩
  intro i
  have prev : previous cap f i = state i.val := by
    by_cases hz : i.val = 0
    · simp [previous,hz,state]
    · let k : Fin n := ⟨i.val-1, by omega⟩
      have hk : k.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
      rw [prevSucc cap f i k hk]
      exact congrArg state hk
  have init : previous cap departure i ≤ state i.val := by
    by_cases hz : i.val = 0
    · simp [previous,hz,state]
    · let k : Fin n := ⟨i.val-1, by omega⟩
      have hk : k.val + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
      rw [prevSucc cap departure i k hk]
      exact (inv _ (Nat.le_of_lt i.isLt)).2 k hk
  have htop := (inv _ (Nat.le_of_lt i.isLt)).1
  have hroom : 0 ≤ cap - (state i.val - e i) := by linarith [(he i).1]
  have hsum : 0 ≤ ∑ w, charge i w := Finset.sum_nonneg (fun w _ => hc i w)
  dsimp only
  rw [prev]
  refine ⟨?_, ?_, ?_, ⟨(inv (i.val+1) i.isLt).2 i rfl, (inv (i.val+1) i.isLt).1⟩, ?_⟩
  · rw [truncate (charge i) (hc i) _ hroom, step]
    rw [min_def, min_def]
    split_ifs <;> linarith
  · rw [ha]
    exact sub_le_sub init (he i).2
  · rw [step]
    exact le_min (by linarith) (by linarith)
  · intro w
    exact ⟨le_min (hc i w) (le_max_right ..), min_le_left ..⟩

variable {p : Parameter}
theorem bitMark (b : Bool) : (if b = true then (1 : ℝ) else 0) = bit b := rfl
theorem bitOff (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> simp [bit]
theorem mulBit (b : Bool) (w : ℝ) : bit b * w = w * bit b := mul_comm _ _
theorem countMul (n : ℕ) (w : ℝ) : (n : ℝ) * w = w * (n : ℝ) := mul_comm _ _
theorem lossMul (d : Input p) (b : B p) (h : H p b) :
    d.deviation b h * min 1 (d.uncertainty (d.route b)) =
    min 1 (d.uncertainty (d.route b)) * d.deviation b h := mul_comm _ _
theorem fleetCount (d : Input p) (t : T p) :
    (∑ r, if d.serves r t = true then ∑ b, if d.route b = r then (1 : ℝ) else 0 else 0) =
      ∑ b, if d.serves (d.route b) t = true then (1 : ℝ) else 0 := by
  have sw (r : R p) : (if d.serves r t = true then ∑ b, if d.route b = r then (1 : ℝ) else 0 else 0) =
      ∑ b, if d.route b = r then (if d.serves r t = true then (1 : ℝ) else 0) else 0 := by
    cases hs : d.serves r t <;> simp [hs]
  simp_rw [sw]
  rw [Finset.sum_comm]
  simp
theorem fleetCost (g : R p → E p → ℝ) (d : Input p) :
    (∑ r, ∑ e, g r e * (∑ b, if d.route b = r then (1 : ℝ) else 0)) =
    ∑ b, ∑ e, g (d.route b) e := by
  simp only [Finset.mul_sum]
  have swap (r : R p) :
      (∑ e, ∑ b, g r e * (if d.route b = r then (1 : ℝ) else 0)) =
      ∑ b, ∑ e, g r e * (if d.route b = r then (1 : ℝ) else 0) := Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (d.route b)]
  · simp
  · intro r _ h
    simp [Ne.symm h]
  · simp

theorem foldMax (l : List ℝ) (z : ℝ) :
    z ≤ l.foldl max z ∧ ∀ a ∈ l, a ≤ l.foldl max z := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    have h := ih (max z a)
    refine ⟨le_trans (le_max_left _ _) h.1,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 _ hm

theorem powerBound (f : C p → ℝ) (hf : ∀ i, 0 ≤ f i)
    (choose : C p → Bool) (hc : (∑ i, bit (choose i)) ≤ 1) :
    0 ≤ (∑ i, f i * bit (choose i)) ∧
      (∑ i, f i * bit (choose i)) ≤ (List.ofFn f).foldl max 0 := by
  have h := foldMax (List.ofFn f) 0
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hf i) (bit_nn _)), ?_⟩
  calc
    _ ≤ ∑ i, (List.ofFn f).foldl max 0 * bit (choose i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (bit_nn _)
      exact h.2 _ ((List.mem_ofFn f _).mpr ⟨i,rfl⟩)
    _ = (List.ofFn f).foldl max 0 * ∑ i, bit (choose i) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_of_le_one_right h.1 hc

theorem combine (P rated maxP : ℝ) (b : Bool) (h : 0 ≤ rated ∧ rated ≤ maxP) :
    (P ≤ maxP * bit b ∧ P ≤ rated) ↔ P ≤ rated * bit b := by
  cases b <;> simp [bit]
  · exact fun a => le_trans a h.1
  · exact fun a => le_trans a h.2

theorem chargeMask (w p : ℝ) (h : 0 ≤ w) :
    (if 0 < w then w * p else 0) = w * p := by
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]; simp
  · exact if_pos hh
theorem stepMask (w p z : ℝ) (h : 0 ≤ w) :
    (if 0 < w then min (w * p) (max z 0) else 0) = min (w * p) (max z 0) := by
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]; simp [min_eq_left (le_max_right z 0)]
  · exact if_pos hh
theorem costMask (w p t : ℝ) (h : 0 ≤ w) :
    (if 0 < w then t * w * p else 0) = t * w * p := by
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]; simp
  · exact if_pos hh
theorem termMask (P : Prop) [Decidable P] (w z : ℝ) (h : 0 ≤ w) (h0 : w = 0 → z = 0) :
    (if P ∧ 0 < w then z else 0) = (if P then z else 0) := by
  rcases h.eq_or_lt with hh|hh
  · simp [h0 hh.symm]
  · simp [hh]

theorem batteryCost (d : Input p) (x : Plan p) (w : E p → ℝ) :
    (∑ r, ∑ e, w e * d.batteryPrice e * (∑ b, if d.route b = r then (1 : ℝ) else 0) *
      bit (x.battery r e)) =
      ∑ b, ∑ e, bit (x.battery (d.route b) e) * d.batteryPrice e * w e := by
  rw [← fleetCost (fun r e => bit (x.battery r e) * d.batteryPrice e * w e) d]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro e _
  ac_rfl

def inactive (d : Input p) (x : Plan p) :=
  ∀ b h w, d.overlap b h w = 0 → bit (x.used b h w) = 0 ∧ x.power b h w = 0
theorem overlap {d : Input p} (hd : (gold p).accepts d) (b : B p) (h : H p b) (w : W p) :
    0 ≤ d.overlap b h w := ((hd.2.2.2.2.2.2.2.2.2.2 b).2 h).2.2.2 w |>.1
theorem rating {d : Input p} (hd : (gold p).accepts d) (c : C p) :
    0 ≤ d.powerRating c := (hd.2.2.2.2.2.2.2.2.1 c).2
theorem nonnegCap {d : Input p} (hd : (gold p).accepts d) (x : Plan p) (r : R p) :
    0 ≤ d.lowerSOC * ∑ e, d.batterySize e * bit (x.battery r e) :=
  mul_nonneg hd.2.2.2.1 (Finset.sum_nonneg (fun e _ =>
    mul_nonneg (hd.2.2.2.2.2.2.2.1 e).2 (bit_nn _)))
end OrtopiaCharging
open OrtopiaCharging
"""

_P0052_BRANCH = r"""  | ortopia_try 3000000 =>
    apply Pilot.Finding.equivalent
    intro p
    have L (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) : inactive d x := by
      intro b h w he
      have a := (hx.2.2.1 b h).2.2.2.2.2.2.2.2.2.2.2 w
      have u := a.1 he
      refine ⟨by simp [bit,u], le_antisymm ?_ a.2.1⟩
      exact le_trans a.2.2.1 (by change _ * bit (x.used b h w) ≤ (0 : ℝ); simp [u,bit])
    have R (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) : inactive d x := by
      intro b h w he
      have a := hx.2.2.2.2.2.1 b h w
      have u : bit (x.used b h w) = 0 := (hx.2.2.2.2.2.2.1 b h w).2.2 (by simp [he])
      refine ⟨u, le_antisymm ?_ a.1⟩
      exact le_trans a.2 (by change bit (x.used b h w) * _ ≤ (0 : ℝ); rw [u,zero_mul])
    have V (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d) :
        (gold p).value d x = (submitted p).value d x := by
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hd [bit, fleet, annual]
      have cm (b h w) := costMask _ (x.power b h w) (d.tariff w) (overlap hd b h w)
      have bc := batteryCost d x (fun e => d.discount / (1-1/(1+d.discount)^d.batteryLife e))
      simp only [bitMark, gt_iff_lt, cm, bc, Finset.sum_add_distrib, add_assoc]
    have H (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d) (off : inactive d x) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have cm (b h w) := chargeMask _ (x.power b h w) (overlap hd b h w)
      have sm (b h w z) := stepMask _ (x.power b h w) z (overlap hd b h w)
      have tm (t b h w) := termMask (d.terminal b h = t) _ _ (overlap hd b h w)
        (fun he => (off b h w he).1)
      have pm (t b h w) := termMask (d.terminal b h = t) _ _ (overlap hd b h w)
        (fun he => (off b h w he).2)
      have em (t b h w) := termMask (d.terminal b h = t) _ (d.overlap b h w * x.power b h w)
        (overlap hd b h w) (fun he => by rw [he,zero_mul])
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hd [bit, fleet, capacity, forTerminal]
      simp only [fleetCount, bitMark, ge_iff_le, gt_iff_lt, lossMul, mulBit, countMul,
        cm, sm, tm, pm, em]
      let cap (b : WholeReference.B p) :=
        d.upperSOC * ∑ e, d.batterySize e * bit (x.battery (d.route b) e)
      let loss (b : WholeReference.B p) (h : WholeReference.H p b) :=
        d.meanUse b h + min 1 (d.uncertainty (d.route b)) * d.deviation b h
      constructor
      · rintro ⟨bat,station,leg,term⟩
        have arr (b h) : x.arrival b h = previous (cap b) (x.departure b) h - loss b h :=
          (initialOrPrev ..).mpr ⟨(leg b h).1,(leg b h).2.1⟩
        have pow (b h w) := (leg b h).2.2.2.2.2.2.2.2.2.2.2 w
        have bound (t) := powerBound (p := p) d.powerRating (rating hd) (x.install t) (station t).1
        refine ⟨bat,fun t => ⟨(station t).1,(station t).2.2⟩,arr,
          fun b h => (leg b h).2.2.2.2.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
        · intro b h
          have a := (leg b h).2.2.2.2
          exact ⟨⟨a.1,a.2.1⟩,a.2.2.1,a.2.2.2.1⟩
        · intro b h w
          have a := (pow b h w).2
          exact ⟨a.1,(combine _ _ _ _ (bound (d.terminal b h))).mp ⟨a.2.1,a.2.2.1⟩⟩
        · intro b h w
          have a := pow b h w
          exact ⟨a.2.2.2.2.2,a.2.2.2.2.1,
            fun h0 => (off b h w (le_antisymm (le_of_not_gt h0) (overlap hd b h w))).1⟩
        · intro b h
          have a := (leg b h).2.2.2.2.2.2.2.2.2
          exact ⟨a.1,a.2.1⟩
        · exact fun t w => ⟨(term t w).1,(term t w).2.1⟩
        · intro t q
          refine ⟨?_,(station t).2.1 q⟩
          rintro w rfl
          exact (term t w).2.2
        · intro b e he
          obtain ⟨f,hf⟩ := tracePlan (cap b) (x.arrival b) (x.departure b) (loss b)
            (fun h w => d.overlap b h w * x.power b h w)
            (fun h w => mul_nonneg (overlap hd b h w) (pow b h w).2.1)
            (arr b) (fun h => (leg b h).2.2.2.2.2.2.2.2.1)
            (fun h => (leg b h).2.2.2.2.2.2.2.1) e he
          refine ⟨f, ?_⟩
          intro i
          have z := hf i
          exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,fun w _ => z.2.2.2.2 w⟩
      · rintro ⟨bat,station,arr,dep,box,pow,used,ev,term,peak,_⟩
        have bound (t) := powerBound (p := p) d.powerRating (rating hd) (x.install t) (station t).1
        refine ⟨bat, fun t => ⟨(station t).1, fun q => (peak t q).2, (station t).2⟩,
          ?_,fun t w => ⟨(term t w).1,(term t w).2,(peak t (d.peak w)).1 w rfl⟩⟩
        intro b h
        have a := (initialOrPrev (cap b) (x.departure b) h (loss b h) (x.arrival b h)).mp (arr b h)
        have z := box b h
        have lo := nonnegCap hd x (d.route b)
        refine ⟨a.1,a.2,le_trans lo z.1.1,le_trans lo z.2.1,z.1.1,z.1.2,z.2.1,z.2.2,
          dep b h,(ev b h).1,(ev b h).2,?_⟩
        intro w
        have u := used b h w
        have a := (combine _ _ _ (x.used b h w) (bound (d.terminal b h))).mpr (pow b h w).2
        exact ⟨fun hw => (bitOff _).mp (off b h w hw).1,(pow b h w).1,a.1,a.2,u.2.1,u.1⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨x,(H d x hd (L d x h)).mp h,rfl,(V d x hd).symm⟩
    · exact fun d hd x h => ⟨x,(H d x hd (R d x h)).mpr h,rfl,V d x hd⟩
"""


def alternatives(pid):
    if pid == "P0020":
        return ("Mathlib.Algebra.Order.BigOperators.Group.Finset", "Mathlib.Tactic.Linarith",), _P0020_HELPERS, _P0020_BRANCH
    if pid == "P0052":
        return ("Mathlib.Algebra.Order.BigOperators.Group.Finset", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.SplitIfs",), _P0052_HELPERS, _P0052_BRANCH
    return (), "", ""

