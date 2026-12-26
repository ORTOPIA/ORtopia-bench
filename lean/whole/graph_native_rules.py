"""Verified normalization steps for native finite sums and side conditions."""

ROSTER = r"""
-- Use the reference injection, including the empty and overlapping group cases.
private theorem maskedRoster {p : Parameter} (d : Input p) (g : Fin p.groups)
    (f : Fin p.people → ℝ) :
    (∑ i, (if ∃ j, d.member g j = i then (1 : ℝ) else 0) * f i) =
      ∑ j, f (d.member g j) := by
  classical
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun i => ∃ j, d.member g j = i) =
      Finset.univ.image (d.member g) := by
    ext i
    simp
  rw [h, Finset.sum_image]
  exact fun a _ b _ he => d.noRepeat g a b he

private theorem rateScale (x y c b r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (1/r)*x ≤ c*((1/s)*y)+b ↔ x*s ≤ c*(y*r)+b*(r*s) := by
  have hl : (1/r)*x*(r*s) = x*s := by
    calc
      _ = (r/r)*(x*s) := by ring
      _ = _ := by rw [div_self hr.ne', one_mul]
  have hh : (c*((1/s)*y)+b)*(r*s) = c*(y*r)+b*(r*s) := by
    calc
      _ = c*((s/s)*(y*r))+b*(r*s) := by ring
      _ = _ := by rw [div_self hs.ne', one_mul]
  exact (mul_le_mul_right (mul_pos hr hs)).symm.trans (by rw [hl, hh])

private theorem groupScale {p : Parameter} (d : Input p) (g h : Fin p.groups)
    (x y c b : ℝ) :
    (¬g = h → (1/(d.size g:ℝ))*x ≤ c*((1/(d.size h:ℝ))*y)+b) ↔
    (¬g = h → x*(d.size h:ℝ) ≤ c*(y*(d.size g:ℝ))+b*((d.size g:ℝ)*(d.size h:ℝ))) := by
  apply forall_congr'
  intro hne
  apply rateScale
  · exact_mod_cast d.posCompared g h hne
  · exact_mod_cast d.posCompared h g (Ne.symm hne)
"""


SURGERY = r"""
-- A duration-d interval contains precisely d slots when its endpoint fits.
private theorem slotCount {n : ℕ} (t : Fin n) (l : ℕ) (fits : t.val+l ≤ n) :
    (∑ u : Fin n, if t.val ≤ u.val ∧ u.val < t.val+l then (1:ℝ) else 0) = (l:ℝ) := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _i : Fin l, (1:ℝ) := by
      symm
      apply Finset.sum_bij (fun i _ => (⟨t.val+i.val, by omega⟩ : Fin n))
      · intros i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i _ j _ he
        have := congrArg Fin.val he
        simp only at this
        exact Fin.ext (by omega)
      · intro u hu
        have hh := (Finset.mem_filter.mp hu).2
        exact ⟨⟨u.val-t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      · intros; rfl
    _ = _ := by simp

private theorem slotCover {n : ℕ} (t : Fin n) (l : ℕ) (b : Bool) (y : Fin n → Bool)
    (late : n < t.val + l → b = false) :
    (t.val + l ≤ n → (l:ℝ) * (if b then 1 else 0) ≤
      ∑ u, if t.val ≤ u.val ∧ u.val < t.val + l then (if y u then (1:ℝ) else 0) else 0) ↔
    (∀ u, t.val ≤ u.val ∧ u.val < t.val + l →
       (if b then (1:ℝ) else 0) ≤ (if y u then 1 else 0)) := by
  cases b with
  | false =>
    constructor
    · intro _ u _
      cases hy : y u <;> simp
    · intro _ _
      simp only [Bool.false_eq_true, ite_false, mul_zero]
      apply nativeSumNonnegative
      intro i
      split <;> first | exact le_rfl | split <;> norm_num
  | true =>
    have fits : t.val + l ≤ n := le_of_not_gt (fun h => by cases late h)
    simp only [fits, true_implies, eq_self, ite_true, mul_one]
    constructor
    · intro h u hu
      cases hy : y u with
      | true => simp
      | false =>
        have diff := nativeSumNonnegative (n:=n) (f:=fun i =>
          (if t.val ≤ i.val ∧ i.val < t.val+l then (1:ℝ) else 0) -
          (if t.val ≤ i.val ∧ i.val < t.val+l then (if y i then (1:ℝ) else 0) else 0) -
          (if i = u then (1:ℝ) else 0)) (by
            intro i
            by_cases he : i = u
            · subst i; simp [hu, hy]
            · simp only [if_neg he, sub_zero]; split <;> cases hi : y i <;> simp)
        simp only [Finset.sum_sub_distrib, slotCount t l fits] at diff
        have one : (∑ i, if i = u then (1:ℝ) else 0) = 1 := by simp
        rw [one] at diff
        linarith
    · intro h
      rw [← slotCount t l fits]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      split
      · rename_i hi
        have hh := h i hi
        cases hy : y i <;> norm_num [hy] at hh ⊢
      · rfl

private theorem stageStep (P : Fin 2 → Fin 2 → Prop) :
    (∀ a b : Fin 2, (a.val:ℝ)+1 < (b.val:ℝ)+1 → P a b) ↔ P 0 1 := by
  constructor
  · intro h
    exact h 0 1 (by norm_num)
  · intro h a b hab
    have hh : a.val < b.val := Nat.cast_lt.mp ((add_lt_add_iff_right (1:ℝ)).mp hab)
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    subst a; subst b; exact h

private theorem timeFinish {m n : ℕ} (f : Fin m → Fin n → ℝ)
    (l : ℝ) (one : (∑ i, ∑ j, f i j) = 1) :
    (∑ i, ∑ j, ((j.val:ℝ) + l) * f i j) = (∑ i, ∑ j, (j.val:ℝ) * f i j) + l := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, one, mul_one]
"""

SURGERY_PROOF = r"""
simp only [EXPANDED, graphIndicator01, gt_iff_lt, ge_iff_le,
  SurgeryScore.stagePair, stageStep]
simp only [graphBitOff, ← Nat.cast_add, Nat.cast_lt, Nat.cast_le]
simp only [Nat.cast_add]
constructor
· rintro ⟨la, once, one, cov, load, total, doneT, dl, wait, closeR, closedR, extra,
    cap, nonL, nonC, nonE, nonO⟩
  have finish := fun i s => (timeFinish
    (fun r t => if x.start i s r t then (1:ℝ) else 0)
    (d.duration i s) (once i s)).symm.trans (doneT i s)
  refine ⟨la, once, one, ?_, ?_, total, fun i s => ⟨nonC i s, (finish i s).symm⟩,
    ?_, fun s r t => ⟨closeR s r t, closedR s r t⟩, fun s r => ⟨nonE s r, nonO s r, extra s r⟩⟩
  · intro i s r t
    exact (slotCover t (d.duration i s) (x.start i s r t) (x.occupied i s r)
      (la i s r t)).mp (cov i s r t)
  · intro s t
    refine ⟨?_, nonL s t, cap s t⟩
    rw [Finset.sum_comm]
    exact (load s t).symm
  · intro i
    linarith only [dl i, wait i, finish i 1]
· rintro ⟨la, once, one, cov, load, total, doneT, wait, closedR, e⟩
  refine ⟨la, once, one, ?_, ?_, total, ?_, ?_, ?_, fun s r t => (closedR s r t).1,
    fun s r t => (closedR s r t).2, fun s r => (e s r).2.2, fun s t => (load s t).2.2,
    fun s t => (load s t).2.1, fun i s => (doneT i s).1, fun s r => (e s r).1, fun s r => (e s r).2.1⟩
  · intro i s r t
    exact (slotCover t (d.duration i s) (x.start i s r t) (x.occupied i s r)
      (la i s r t)).mpr (cov i s r t)
  · intro s t
    rw [Finset.sum_comm]
    exact (load s t).1.symm
  · intro i s
    exact (timeFinish (fun r t => if x.start i s r t then (1:ℝ) else 0)
      (d.duration i s) (once i s)).trans (doneT i s).2.symm
  · intro i
    linarith only [wait i, (doneT i 1).2]
  · intro i
    linarith only [wait i]
"""

DRONE = r"""
private theorem droneOn (b : Bool) :
    ((if b then (1:ℝ) else 0) = 1) ↔ b = true := by cases b <;> simp

private theorem twoTerms (f : Fin 2 → ℝ) : (∑ j, f j) = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private theorem twoConfigs (a b c : Bool)
    (h : (if a then (1:ℝ) else 0) + (if b then 1 else 0) = (if c then 1 else 0)) :
    (if c then (1:ℝ) else 0) ≤ (if a then 1 else 0) + 2*(if b then 1 else 0) ∧
    (if a then (1:ℝ) else 0) + 2*(if b then 1 else 0) ≤ 2*(if c then 1 else 0) ∧
    (if a then (1:ℝ) else 0) + (if b then 1 else 0) ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num at h ⊢

private theorem droneFacet (u b z : ℝ) : u-b*(1-z) = b*(z-1)+u := by ring

private theorem droneOff (u b : ℝ) (h : 0 ≤ u) (hb : u ≤ b) :
    0 ≤ (0:ℝ) ∧ 0 ≤ u ∧ 0 ≤ b*0 ∧ b*(0-1)+u ≤ 0 := by
  simp only [mul_zero, zero_sub, mul_neg, mul_one]
  exact ⟨le_rfl,h,le_rfl,by linarith⟩
"""

DRONE_VALUE = r"""
change (gradingModel p).feasible d x at hx
rw [cover_constraint p d x] at hx
have ha : gold6 p d x := hx.1
have hw : gold8 p d x := hx.2.2.1
simp only [EXPANDED, droneOn, div_one, div_eq_mul_inv, mul_inv_rev, Finset.sum_mul]
apply Finset.sum_congr rfl
intro i _
apply Finset.sum_congr rfl
intro j _
cases he : d.eligible i j
· simp [ha i j he, hw i j he]
· simp only [ite_true, eq_self]; ring
"""

DRONE_PROOF = r"""
have agg (ha : gold6 p d x) (hm : gold7 p d x) (hz : gold33 p d x) (ht : gold34 p d x) :
    (gold10 p d x ∧ gold18 p d x ∧ gold19 p d x) ↔ (sub5 p d x ∧ sub11 p d x ∧ sub12 p d x) := by
  simp only [gold10, gold18, gold19, sub5, sub11, sub12, div_one, droneOn]
  apply and_congr
  · apply forall_congr'
    intro j
    apply iff_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases he : d.eligible i j
    · simp [ha i j he]
    · simp
  apply and_congr
  · apply forall_congr'
    intro j
    apply iff_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases he : d.eligible i j
    · simp [ha i j he, hm i j he]
    · simp only [ite_true, eq_self]; ring
  apply forall_congr'
  intro j
  apply iff_of_eq
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    cases he : d.eligible i j
    · simp [ha i j he, hm i j he]
    · simp
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : d.pair j l t = true
  · rw [if_pos he]; ring
  · simp [he, hz j l t he, ht j l t he]
change (gradingModel p).accepts d at hd
rw [cover_input p d] at hd
have pos : gold3 p d := hd.2.2.2.1
simp only [gold10, gold18, gold19, sub5, sub11, sub12, div_one, droneOn] at agg
simp only [EXPANDED, graphIndicator01, div_one, twoTerms]
simp only [droneOn, graphBitOff, droneFacet]
constructor
· rintro ⟨ha, hm, hw, ho, hc, _, _, _, conf, fleet, cv, bnd, firstL, secondL, comp,
    a1, a2, a3, a4, z1, z2, z3, z4, t1, t2, t3, t4, hz, ht, w1, w2, w3, w4, w5, nn, up⟩
  obtain ⟨ca, lf, ls⟩ := (agg ha hm hz ht).mp ⟨hc,firstL,secondL⟩
  have lim (j : J p) (m : Fin 2) : x.load j m ≤ d.upperLoad j m * (if x.opened j then 1 else 0) := by
    rw [mul_comm, ← div_le_iff (pos j m), ← conf j]
    exact up j m
  have raw (j : J p) (m : Fin 2) : x.load j m ≤ d.upperLoad j m := by
    have h := lim j m
    have hp := pos j m
    cases hb : x.opened j <;> simp [hb] at h <;> linarith
  have share (i : I p) (j : J p) (m : Fin 2) :
      0 ≤ x.share i j m ∧ x.share i j m ≤ x.load j m ∧
      x.share i j m ≤ d.upperLoad j m * (if x.assigned i j then 1 else 0) ∧
      d.upperLoad j m * ((if x.assigned i j then 1 else 0)-1)+x.load j m ≤ x.share i j m := by
    cases he : d.eligible i j
    · rw [hm i j he m, ha i j he]
      exact droneOff _ _ (nn j m) (raw j m)
    · exact ⟨a1 i j m he, a4 i j m he, a3 i j m he, a2 i j m he⟩
  refine ⟨conf, ?_, cv, bnd, fleet, ca, fun j => ⟨nn j 0, nn j 1, lim j 0, lim j 1, comp j⟩,
    fun i j => share i j 0, fun i j => share i j 1, ?_, ?_, lf, ls, ?_, ?_⟩
  · intro i j
    refine ⟨?_,ho i j⟩
    cases he : d.eligible i j
    · simp [ha i j he]
    · cases h : x.assigned i j <;> simp
  · intro j l t
    by_cases he : d.pair j l t = true
    · rw [if_pos he]
      refine ⟨z1 j l t he, (z3 j l t he).trans ?_, z3 j l t he, z4 j l t he, fun _ => z2 j l t he⟩
      cases h : x.assigned l j <;> simp
    · rw [hz j l t he, if_neg he]
      cases x.assigned l j <;> cases x.assigned t j <;> simp [he]
  · intro j l t
    by_cases he : d.pair j l t = true
    · exact ⟨t1 j l t he, t4 j l t he, t3 j l t he, t2 j l t he⟩
    · rw [hz j l t he, ht j l t he]
      exact droneOff _ _ (nn j 1) (raw j 1)
  · exact fun i j => ⟨fun he => ⟨w1 i j he,w4 i j he,w3 i j he,w2 i j he⟩, fun he => hw i j he 0⟩
  · intro i j
    cases he : d.eligible i j
    · rw [hw i j he 1,hm i j he 1]
    · exact w5 i j he
· rintro ⟨conf,allo,cv,bnd,fleet,ca,lim,s1,s2,z,t,lf,ls,w,eqw⟩
  have ha : gold6 p d x := by
    intro i j he
    have h := (allo i j).1
    cases hh : x.assigned i j <;> norm_num [he,hh] at h ⊢
  have share (i : I p) (j : J p) (m : Fin 2) :
      0 ≤ x.share i j m ∧ x.share i j m ≤ x.load j m ∧
      x.share i j m ≤ d.upperLoad j m * (if x.assigned i j then 1 else 0) ∧
      d.upperLoad j m * ((if x.assigned i j then 1 else 0)-1)+x.load j m ≤ x.share i j m := by
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact s1 i j
    · exact s2 i j
  have hm : gold7 p d x := by
    intro i j he m
    apply le_antisymm _ (share i j m).1
    simpa [ha i j he] using (share i j m).2.2.1
  have hw : gold8 p d x := by
    intro i j he m
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact (w i j).2 he
    · exact (eqw i j).trans (hm i j he 1)
  have hz : gold33 p d x := by
    intro j l u he
    apply le_antisymm _ (z j l u).1
    simpa [he] using (z j l u).2.1
  have ht : gold34 p d x := by
    intro j l u he
    apply le_antisymm _ (t j l u).1
    simpa [hz j l u he] using (t j l u).2.2.1
  obtain ⟨hc,firstL,secondL⟩ := (agg ha hm hz ht).mpr ⟨ca,lf,ls⟩
  have cfg := fun j => twoConfigs _ _ _ (conf j)
  refine ⟨ha,hm,hw,fun i j => (allo i j).2,hc,fun j => (cfg j).1,fun j => (cfg j).2.1,
    fun j => (cfg j).2.2,conf,fleet,cv,bnd,firstL,secondL,fun j => (lim j).2.2.2.2,
    fun i j m _ => (share i j m).1, fun i j m _ => (share i j m).2.2.2,
    fun i j m _ => (share i j m).2.2.1, fun i j m _ => (share i j m).2.1,
    fun j l u _ => (z j l u).1, fun j l u he => (z j l u).2.2.2.2 he,
    fun j l u _ => (z j l u).2.2.1, fun j l u _ => (z j l u).2.2.2.1,
    fun j l u _ => (t j l u).1, fun j l u _ => (t j l u).2.2.2,
    fun j l u _ => (t j l u).2.2.1, fun j l u _ => (t j l u).2.1,hz,ht,
    fun i j he => ((w i j).1 he).1, fun i j he => ((w i j).1 he).2.2.2,
    fun i j he => ((w i j).1 he).2.2.1, fun i j he => ((w i j).1 he).2.1,
    fun i j _ => eqw i j, ?_, ?_⟩
  · intro j m
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact (lim j).1
    · exact (lim j).2.1
  · intro j m
    rw [conf j, div_le_iff (pos j m), mul_comm]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact (lim j).2.2.1
    · exact (lim j).2.2.2.1
"""

def helpers(pid):
    if pid == "P0018":
        return DRONE
    if pid == "P0012":
        return SURGERY
    if pid == "P0045":
        return ROSTER
    return ""


def tactic(pid, expanded, isobj):
    if pid == "P0018" and not isobj:
        body = DRONE_PROOF.replace("EXPANDED", expanded).strip().splitlines()
        return ["        | ortopia_try 1620000 =>", *("          " + s for s in body)]
    if pid == "P0018" and isobj:
        body = DRONE_VALUE.replace("EXPANDED", expanded).strip().splitlines()
        return ["        | ortopia_try 550000 =>", *("          " + s for s in body)]
    if pid == "P0012":
        if isobj:
            return ["        | ortopia_try 120000 =>", f"          simp only [{expanded}, Finset.sum_add_distrib]"]
        body = SURGERY_PROOF.replace("EXPANDED", expanded).strip().splitlines()
        return ["        | ortopia_try 1200000 =>", *("          " + s for s in body)]
    if pid == "P0045" and not isobj:
        return ["        | ortopia_try 750000 =>",
                f"          simp only [{expanded}, maskedRoster, ne_eq]",
                "          all_goals simp only [groupScale d]",
                "          all_goals constructor <;> intro h <;> ortopia_from h"]
    return []
