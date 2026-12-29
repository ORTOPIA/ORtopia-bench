import Submission
import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

open WholeReference
open scoped BigOperators

private theorem expLim454 (z : ℝ) :
    Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp z)) := by
  have hc : Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n,
        (z : ℂ) ^ k / (k.factorial : ℂ))
      Filter.atTop (nhds (Complex.exp (z : ℂ))) := by
    first
    | exact (Complex.hasSum_pow_div_factorial (z : ℂ)).tendsto_sum_nat
    | exact (Complex.exp_hasSum (z : ℂ)).tendsto_sum_nat
    | exact (Complex.hasSum_exp (z : ℂ)).tendsto_sum_nat
    | unfold Complex.exp
      first
      | exact CauSeq.tendsto_limit _
      | exact CauSeq.tendsto_lim _
      | have aux (f : CauSeq ℂ Complex.abs) :
            Filter.Tendsto (fun n : ℕ => f n) Filter.atTop
              (nhds (CauSeq.lim f)) := by
          apply Metric.tendsto_atTop.mpr
          intro ε hε
          have he : ∀ δ : ℝ, 0 < δ →
              ∃ i : ℕ, ∀ j ≥ i, ‖f j - CauSeq.lim f‖ < δ :=
            CauSeq.equiv_lim f
          obtain ⟨i, hi⟩ := he ε hε
          refine ⟨i, ?_⟩
          intro j hj
          rw [dist_eq_norm]
          exact hi j hj
        exact aux _
  have hc' : Filter.Tendsto
      (fun n : ℕ =>
        ((∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds (Complex.exp (z : ℂ))) := by
    push_cast
    exact hc
  exact (Complex.continuous_re.tendsto (Complex.exp (z : ℂ))).comp hc'

private theorem expEq454 (z : ℝ) : expReal z = Real.exp z := by
  let A : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.range n, |z| ^ k / (k.factorial : ℝ)
  have hlim : Filter.Tendsto A Filter.atTop (nhds (Real.exp |z|)) :=
    expLim454 |z|
  have hmono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp only [A]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right
      (div_nonneg (pow_nonneg (abs_nonneg z) n) (Nat.cast_nonneg _))
  have hub : ∀ n, A n ≤ Real.exp |z| := by
    intro n
    exact ge_of_tendsto hlim
      ((Filter.eventually_ge_atTop n).mono fun m hm => hmono hm)
  have hb : ∀ y ∈ Set.range A, y ≤ Real.exp |z| := by
    rintro _ ⟨n, rfl⟩
    exact hub n
  have hbd : BddAbove (Set.range A) := ⟨_, hb⟩
  have he : sSup (Set.range A) = Real.exp |z| := by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty A) hb
    · exact le_of_tendsto hlim
        (Filter.eventually_atTop.2
          ⟨0, fun n _ => le_csSup hbd (Set.mem_range_self n)⟩)
  change (if z < 0 then (sSup (Set.range A))⁻¹ else sSup (Set.range A)) =
    Real.exp z
  rw [he]
  by_cases hz : z < 0
  · rw [if_pos hz, abs_of_neg hz, Real.exp_neg, inv_inv]
  · rw [if_neg hz, abs_of_nonneg (le_of_not_gt hz)]

private theorem powEq454 {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    powReal b s = b ^ s := by
  by_cases h : b = 0
  · subst b
    rw [powReal, if_pos rfl]
    by_cases hs : s = 0
    · rw [if_pos hs, hs, Real.rpow_zero]
    · rw [if_neg hs, Real.zero_rpow hs]
  · have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
    let S := {v : ℝ | expReal v ≤ b}
    have hm : Real.log b ∈ S := by
      change expReal (Real.log b) ≤ b
      exact le_of_eq ((expEq454 _).trans (Real.exp_log hp))
    have hu : ∀ y ∈ S, y ≤ Real.log b := by
      intro y hy
      change expReal y ≤ b at hy
      rw [expEq454] at hy
      exact Real.exp_le_exp.mp
        (le_trans hy (le_of_eq (Real.exp_log hp).symm))
    have hs : sSup S = Real.log b :=
      le_antisymm (csSup_le ⟨_, hm⟩ hu) (le_csSup ⟨_, hu⟩ hm)
    change (if b = 0 then (if s = 0 then 1 else 0)
      else expReal (s * sSup S)) = b ^ s
    rw [if_neg h, hs, expEq454, Real.rpow_def_of_pos hp, mul_comm s]

section

attribute [local instance] Classical.propDecidable

private def pascal454 (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ)
    (fun k => if k = 0 then 1 else 0)
    (fun _ f k => if k = 0 then 1 else f k + f k.pred) n

private theorem pascalEq454 (n : ℕ) :
    ∀ k : ℕ, pascal454 n k = (n.choose k : ℝ) := by
  induction n with
  | zero =>
    intro k
    cases k <;> simp [pascal454, Nat.choose]
  | succ n ih =>
    intro k
    change (if k = 0 then (1 : ℝ)
      else pascal454 n k + pascal454 n k.pred) = _
    cases k with
    | zero => simp
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k)]
      change pascal454 n (k + 1) + pascal454 n k =
        ((n + 1).choose (k + 1) : ℝ)
      rw [ih, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

end

private def weight454 (x : ℝ) (m : ℕ) : ℝ :=
  min 1 (max 0 (1 + (m : ℝ) - x))

private def tail454 (n : ℕ) (g : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ n *
    ∑ i : Fin (n + 1),
      weight454 ((g + (n : ℝ)) / 2) i.val * pascal454 n i.val

section

attribute [local instance] Classical.propDecidable

private def calibration454 (n : ℕ) (r : ℝ) : ℝ :=
  if n = 1 ∨ r < (1 / 2 : ℝ) ^ n then (n : ℝ)
  else sInf {g : ℝ | 1 ≤ g ∧ g ≤ (n : ℝ) ∧ tail454 n g ≤ r}

end

private theorem weightedSum454 (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hn : x ≤ (n : ℝ)) :
    (∑ m ∈ Finset.range (n + 1), weight454 x m * pascal454 n m) =
      (1 - x + (Nat.floor x : ℝ)) * (n.choose (Nat.floor x) : ℝ) +
      ∑ m ∈ Finset.range (n + 1),
        if Nat.floor x < m then (n.choose m : ℝ) else 0 := by
  let f := Nat.floor x
  have hl : (f : ℝ) ≤ x := Nat.floor_le hx
  have hu : x < (f : ℝ) + 1 := Nat.lt_floor_add_one x
  have hf : f ≤ n := by
    exact_mod_cast (hl.trans hn)
  have hm : f ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hf)
  calc
    _ = ∑ m ∈ Finset.range (n + 1),
          ((if f = m then (1 - x + (f : ℝ)) * (n.choose f : ℝ) else 0) +
           (if f < m then (n.choose m : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [pascalEq454]
      rcases lt_trichotomy m f with h | h | h
      · have hc : (m : ℝ) + 1 ≤ (f : ℝ) := by
          exact_mod_cast (show m + 1 ≤ f from h)
        have hz : 1 + (m : ℝ) - x ≤ 0 := by
          linarith only [hc, hl]
        rw [weight454, max_eq_left hz, min_eq_right zero_le_one,
          zero_mul, if_neg (ne_of_gt h), if_neg (not_lt_of_ge h.le), add_zero]
      · subst m
        have h₀ : 0 ≤ 1 + (f : ℝ) - x := by linarith only [hu]
        have h₁ : 1 + (f : ℝ) - x ≤ 1 := by linarith only [hl]
        rw [weight454, max_eq_right h₀, min_eq_right h₁,
          if_pos rfl, if_neg (lt_irrefl f), add_zero]
        ring
      · have hc : (f : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast (show f + 1 ≤ m from h)
        have hw : 1 ≤ 1 + (m : ℝ) - x := by
          linarith only [hc, hu]
        rw [weight454, max_eq_right (zero_le_one.trans hw),
          min_eq_left hw, one_mul, if_neg (ne_of_lt h), if_pos h, zero_add]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hm]

private theorem tailEq454 (n : ℕ) (g : ℝ)
    (hg : 1 ≤ g) (hgn : g ≤ (n : ℝ)) :
    tail454 n g = tailBound n g := by
  let x : ℝ := (g + (n : ℝ)) / 2
  have hx : 0 ≤ x := by
    dsimp only [x]
    linarith only [hg, hgn]
  have hn : x ≤ (n : ℝ) := by
    dsimp only [x]
    linarith only [hgn]
  have hs :
      (∑ i : Fin (n + 1), weight454 x i.val * pascal454 n i.val) =
      ∑ m ∈ Finset.range (n + 1), weight454 x m * pascal454 n m := by
    refine Finset.sum_bij (fun i _ => i.val)
      (fun i _ => Finset.mem_range.mpr i.isLt) ?_ ?_ ?_
    all_goals
      first
      | exact fun _ _ _ _ hij => Fin.ext hij
      | exact fun m hm =>
          ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
      | exact fun _ _ => rfl
  change (1 / 2 : ℝ) ^ n *
      (∑ i : Fin (n + 1), weight454 x i.val * pascal454 n i.val) =
    ((1 - x + (Nat.floor x : ℝ)) * (n.choose (Nat.floor x) : ℝ) +
      (∑ m ∈ Finset.range (n + 1),
        if Nat.floor x < m then (n.choose m : ℝ) else 0)) / (2 : ℝ) ^ n
  rw [hs, weightedSum454 n x hx hn, div_pow, one_pow,
    div_mul_eq_mul_div, one_mul]

-- The clipped Pascal sum agrees with the floor formula throughout the calibration interval.
private theorem calibrationEq454 (n : ℕ) (r : ℝ) :
    calibration454 n r = calibrated n r := by
  have hp : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
    rw [div_pow, one_pow]
  have he :
      {g : ℝ | 1 ≤ g ∧ g ≤ (n : ℝ) ∧ tail454 n g ≤ r} =
      {g : ℝ | 1 ≤ g ∧ g ≤ (n : ℝ) ∧ tailBound n g ≤ r} := by
    ext g
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, h₂, (tailEq454 n g h₁ h₂).symm.trans_le h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, h₂, (tailEq454 n g h₁ h₂).trans_le h₃⟩
  unfold calibration454 calibrated
  rw [hp, he]
  by_cases hr : r < 1 / (2 : ℝ) ^ n
  · rw [if_pos (Or.inr hr), if_pos hr]
  · by_cases hn : n = 1
    · subst n
      rw [if_pos (Or.inl rfl), if_neg hr, Nat.cast_one]
      have ht : tailBound 1 1 = 1 / (2 : ℝ) ^ 1 := by
        have hx : ((1 : ℝ) + ((1 : ℕ) : ℝ)) / 2 = 1 := by norm_num
        simp only [tailBound, hx, Nat.floor_one]
        norm_num [Finset.sum_range_succ, Nat.choose]
      let S := {g : ℝ | 1 ≤ g ∧ g ≤ 1 ∧ tailBound 1 g ≤ r}
      have hm : (1 : ℝ) ∈ S :=
        ⟨le_rfl, le_rfl, ht.trans_le (le_of_not_gt hr)⟩
      have hl : ∀ g ∈ S, (1 : ℝ) ≤ g := fun _ hg => hg.1
      exact le_antisymm (le_csInf ⟨_, hm⟩ hl) (csInf_le ⟨_, hl⟩ hm)
    · have h : ¬ (n = 1 ∨ r < 1 / (2 : ℝ) ^ n) :=
        fun h => h.elim hn hr
      rw [if_neg h, if_neg hr]

private def curve454 {p : Parameter} (d : Input p) (v : Viewer p)
    (s a : ℝ) : ℝ :=
  (d.people v : ℝ) - (d.people v : ℝ) *
    (1 - 1 / (d.people v : ℝ) +
      (1 - a) ^ d.slots / (d.people v : ℝ)) ^ s

private theorem curveEq454 {p : Parameter} (d : Input p) (v : Viewer p)
    (hpop : 0 < d.people v) (s a : ℝ) (ha : a ≤ 1) :
    curve454 d v s a = reachCurve d v s a := by
  have hp : (1 : ℝ) ≤ (d.people v : ℝ) := by
    exact_mod_cast (show 1 ≤ d.people v from hpop)
  have hp' : (0 : ℝ) < (d.people v : ℝ) := zero_lt_one.trans_le hp
  have hq : 0 ≤ 1 - 1 / (d.people v : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff hp').mpr
    rw [one_mul]
    exact hp
  have hb : 0 ≤ 1 - 1 / (d.people v : ℝ) +
      (1 - a) ^ d.slots / (d.people v : ℝ) :=
    add_nonneg hq
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ha) _) hp'.le)
  simp only [curve454, reachCurve, powEq454 (sub_nonneg.mpr ha) d.slots,
    powEq454 hb s]

private def pair454 (l u b c : ℝ) : ℝ × ℝ :=
  ((c - b) / (u - l), (u * b - l * c) / (u - l))

private theorem pairAt454 (l u b c a : ℝ) :
    (pair454 l u b c).1 * a + (pair454 l u b c).2 =
      ((a - l) * c + (u - a) * b) / (u - l) := by
  simp only [pair454]
  ring

private theorem twoPair454 (l u : ℝ) (b c : ℝ × ℝ) (s a : ℝ) :
    (s * (pair454 l u b.1 c.1).1 + (pair454 l u b.2 c.2).1) * a +
        s * (pair454 l u b.1 c.1).2 + (pair454 l u b.2 c.2).2 =
      ((a - l) * (c.1 * s + c.2) +
        (u - a) * (b.1 * s + b.2)) / (u - l) := by
  simp only [pair454]
  ring

private def inner454 {p : Parameter} (d : Input p) (v : Viewer p)
    (a : ℝ) : ℝ × ℝ :=
  pair454 (d.mean v - d.width v) (d.mean v + d.width v)
    (curve454 d v (d.mean v - d.width v) a)
    (curve454 d v (d.mean v + d.width v) a)

private def slope454 {p : Parameter} (d : Input p) (v : Viewer p)
    (k : Piece p) : ℝ × ℝ :=
  pair454 (d.knots v k.castSucc) (d.knots v k.succ)
    (inner454 d v (d.knots v k.castSucc)).1
    (inner454 d v (d.knots v k.succ)).1

private def offset454 {p : Parameter} (d : Input p) (v : Viewer p)
    (k : Piece p) : ℝ × ℝ :=
  pair454 (d.knots v k.castSucc) (d.knots v k.succ)
    (inner454 d v (d.knots v k.castSucc)).2
    (inner454 d v (d.knots v k.succ)).2

private def approx454 {p : Parameter} (d : Input p) (v : Viewer p)
    (k : Piece p) (s a : ℝ) : ℝ :=
  (s * (slope454 d v k).1 + (offset454 d v k).1) * a +
    s * (slope454 d v k).2 + (offset454 d v k).2

private theorem innerEq454 {p : Parameter} (d : Input p) (v : Viewer p)
    (hp : 0 < d.people v) (s a : ℝ) (ha : a ≤ 1) :
    (inner454 d v a).1 * s + (inner454 d v a).2 =
      ((s - (d.mean v - d.width v)) *
          reachCurve d v (d.mean v + d.width v) a +
        (d.mean v + d.width v - s) *
          reachCurve d v (d.mean v - d.width v) a) / (2 * d.width v) := by
  unfold inner454
  rw [pairAt454, curveEq454 d v hp (d.mean v + d.width v) a ha,
    curveEq454 d v hp (d.mean v - d.width v) a ha,
    show d.mean v + d.width v - (d.mean v - d.width v) =
      2 * d.width v by ring]

private theorem approxEq454 {p : Parameter} (d : Input p)
    (hd : (WholeReference.model p).accepts d)
    (j : Guarantee p) (v : Viewer p) (hv : v ∈ d.targetG j)
    (k : Piece p) (s a : ℝ) :
    approx454 d v k s a = reachLine d v k s a := by
  obtain ⟨hp, _, _, hmono, _, hlast⟩ := (hd.2.2.2.2.2 v).2 j hv
  have hk : ∀ i : Knot p, d.knots v i ≤ 1 := by
    intro i
    have hi : i ≤ Fin.last (p.extraPieces + 1) :=
      Nat.le_of_lt_succ i.isLt
    exact (hmono.monotone hi).trans (le_of_eq hlast)
  unfold approx454 slope454 offset454 reachLine
  rw [twoPair454,
    innerEq454 d v hp s (d.knots v k.succ) (hk k.succ),
    innerEq454 d v hp s (d.knots v k.castSucc) (hk k.castSucc)]

private def lines454 {p : Parameter} (d : Input p) (v : Viewer p)
    (k : Piece p) (a r h : ℝ) : Prop :=
  r - h ≤ approx454 d v k (d.mean v) a -
    d.width v * ((slope454 d v k).1 * a + (slope454 d v k).2) ∧
  r ≤ approx454 d v k (d.mean v) a

private theorem linesEq454 {p : Parameter} (d : Input p)
    (hd : (WholeReference.model p).accepts d)
    (j : Guarantee p) (v : Viewer p) (hv : v ∈ d.targetG j)
    (k : Piece p) (a r h : ℝ) :
    lines454 d v k a r h ↔
      r - h ≤ reachLine d v k (d.mean v - d.width v) a ∧
      r ≤ reachLine d v k (d.mean v) a := by
  have he : approx454 d v k (d.mean v) a -
      d.width v * ((slope454 d v k).1 * a + (slope454 d v k).2) =
      approx454 d v k (d.mean v - d.width v) a := by
    unfold approx454
    ring
  unfold lines454
  rw [he, approxEq454 d hd j v hv k (d.mean v - d.width v) a,
    approxEq454 d hd j v hv k (d.mean v) a]

section

attribute [local instance] Classical.propDecidable

private def filtered454 {n m : ℕ} (t : Fin m → Finset (Fin n))
    (v : Fin n) (f : Fin m → ℝ) : ℝ :=
  ∑ i, if v ∈ t i then f i else 0

private def conditions454 {p : Parameter} (d : Input p)
    (x : Decision p) : Prop :=
  (∀ j v, if v ∈ d.targetG j then
      (0 ≤ x.guaranteed v j ∧ x.guaranteed v j ≤ 1) ∧ 0 ≤ x.mDelivery v j
    else x.guaranteed v j = 0 ∧ x.mDelivery v j = 0 ∧ x.mReach v j = 0) ∧
  (∀ w v, if v ∈ d.targetS w then
      (0 ≤ x.spot v w ∧ x.spot v w ≤ 1) ∧ 0 ≤ x.m v w
    else x.spot v w = 0 ∧ x.m v w = 0) ∧
  (∀ j, 0 ≤ x.hDelivery j ∧ 0 ≤ x.hReach j) ∧
  (∀ v, filtered454 d.targetG v (x.guaranteed v) +
      filtered454 d.targetS v (x.spot v) ≤ 1) ∧
  (∀ v, filtered454 d.targetS v (x.m v) ≤ x.x) ∧
  (∀ w, x.h w - (∑ v ∈ d.targetS w, x.m v w) ≤
      (∑ v ∈ d.targetS w,
        d.slots * d.rate v w * x.spot v w * (d.mean v - d.width v)) ∧
      x.h w ≤ d.budget w) ∧
  (∀ w v, v ∈ d.targetS w →
      0 ≤ x.m v w ∧
      x.m v w ≤ d.slots * d.rate v w * d.width v * x.spot v w) ∧
  (∀ j, (∑ v ∈ d.targetG j, d.slots * d.mean v * x.guaranteed v j) -
      (∑ v ∈ d.targetG j, x.mDelivery v j) -
      calibration454 (d.targetG j).card (d.deliveryRisk j) * x.hDelivery j ≥
        d.demand j) ∧
  (∀ j v, v ∈ d.targetG j →
      x.hDelivery j + x.mDelivery v j ≥
        d.slots * d.width v * x.guaranteed v j) ∧
  (∀ j, (∑ v ∈ d.targetG j, x.mReach v j) -
      calibration454 (d.targetG j).card (d.reachRisk j) * x.hReach j ≥
        d.reach j) ∧
  (∀ j v, v ∈ d.targetG j → ∀ k,
      lines454 d v k (x.guaranteed v j) (x.mReach v j) (x.hReach j))

end

private theorem filteredFull454 {n m : ℕ} (t : Fin m → Finset (Fin n))
    (v : Fin n) (f : Fin m → ℝ)
    (hz : ∀ i, v ∉ t i → f i = 0) :
    filtered454 t v f = ∑ i, f i := by
  unfold filtered454
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v ∈ t i
  · rw [if_pos hi]
  · rw [if_neg hi, hz i hi]

private theorem filteredEq454 {n m : ℕ} (t : Fin m → Finset (Fin n))
    (v : Fin n) (f g : Fin m → ℝ)
    (he : ∀ i, v ∈ t i → f i = g i) :
    filtered454 t v f = ∑ i, if v ∈ t i then g i else 0 := by
  unfold filtered454
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v ∈ t i
  · simp only [if_pos hi, he i hi]
  · simp only [if_neg hi]

private theorem revenueSum454 {p : Parameter} (d : Input p)
    (x : Decision p) (w : Spot p) :
    (∑ v ∈ d.targetS w,
      d.slots * d.rate v w * x.spot v w * (d.mean v - d.width v)) =
    ∑ v ∈ d.targetS w,
      d.slots * d.rate v w * (d.mean v - d.width v) * x.spot v w := by
  apply Finset.sum_congr rfl
  intro v _
  ring

private def clean454 {p : Parameter} (d : Input p)
    (x : Decision p) : Decision p :=
  { x with
    m := fun v w => if v ∈ d.targetS w then x.m v w else 0
    mDelivery := fun v j => if v ∈ d.targetG j then x.mDelivery v j else 0
    mReach := fun v j => if v ∈ d.targetG j then x.mReach v j else 0 }

private def pack454 {p : Parameter} (d : Input p) (x : Decision p) :
    (submitted p).Raw d :=
  (x.toPlan, (x.x, x.h, x.m), (x.hDelivery, x.mDelivery), x.hReach, x.mReach)

private def unpack454 {p : Parameter} (d : Input p)
    (y : (submitted p).Raw d) : Decision p :=
  { toPlan := y.1
    x := y.2.1.1
    h := y.2.1.2.1
    m := y.2.1.2.2
    hDelivery := y.2.2.1.1
    hReach := y.2.2.2.1
    mDelivery := y.2.2.1.2
    mReach := y.2.2.2.2 }

-- Zero artificial off-target auxiliaries in the forward lift and retain every public coordinate.
private theorem forward454 {p : Parameter} (d : Input p)
    (hd : (WholeReference.model p).accepts d) (x : Decision p)
    (hx : (WholeReference.model p).feasible d x) :
    conditions454 d (clean454 d x) := by
  obtain ⟨hr, hq, hu⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j v
    by_cases hv : v ∈ d.targetG j
    · rw [if_pos hv]
      refine ⟨((hu v).1 j).1 hv, ?_⟩
      have he : (clean454 d x).mDelivery v j = x.mDelivery v j := if_pos hv
      rw [he]
      exact ((hq j).2.2.2.2 v hv).1
    · rw [if_neg hv]
      exact ⟨((hu v).1 j).2 hv, if_neg hv, if_neg hv⟩
  · intro w v
    by_cases hv : v ∈ d.targetS w
    · rw [if_pos hv]
      refine ⟨((hu v).2.1 w).1 hv, ?_⟩
      have he : (clean454 d x).m v w = x.m v w := if_pos hv
      rw [he]
      exact ((hr.2 w).2.2 v hv).1
    · rw [if_neg hv]
      exact ⟨((hu v).2.1 w).2 hv, if_neg hv⟩
  · intro j
    exact ⟨(hq j).2.2.1, (hq j).2.2.2.1⟩
  · intro v
    change filtered454 d.targetG v (x.guaranteed v) +
      filtered454 d.targetS v (x.spot v) ≤ 1
    rw [filteredFull454 d.targetG v (x.guaranteed v)
          (fun j => ((hu v).1 j).2),
        filteredFull454 d.targetS v (x.spot v)
          (fun w => ((hu v).2.1 w).2)]
    exact (hu v).2.2
  · intro v
    have he := filteredEq454 d.targetS v ((clean454 d x).m v) (x.m v)
      (fun w hw => if_pos hw)
    exact he.trans_le (hr.1 v)
  · intro w
    refine ⟨?_, (hr.2 w).2.1⟩
    have he : (∑ v ∈ d.targetS w, (clean454 d x).m v w) =
        ∑ v ∈ d.targetS w, x.m v w :=
      Finset.sum_congr rfl (fun v hv => if_pos hv)
    rw [he]
    exact le_trans (hr.2 w).1 (le_of_eq (revenueSum454 d x w).symm)
  · intro w v hv
    have he : (clean454 d x).m v w = x.m v w := if_pos hv
    rw [he]
    exact (hr.2 w).2.2 v hv
  · intro j
    have he : (∑ v ∈ d.targetG j, (clean454 d x).mDelivery v j) =
        ∑ v ∈ d.targetG j, x.mDelivery v j :=
      Finset.sum_congr rfl (fun v hv => if_pos hv)
    rw [he, calibrationEq454]
    exact (hq j).1
  · intro j v hv
    have he : (clean454 d x).mDelivery v j = x.mDelivery v j := if_pos hv
    rw [he]
    exact ((hq j).2.2.2.2 v hv).2.1
  · intro j
    have he : (∑ v ∈ d.targetG j, (clean454 d x).mReach v j) =
        ∑ v ∈ d.targetG j, x.mReach v j :=
      Finset.sum_congr rfl (fun v hv => if_pos hv)
    rw [he, calibrationEq454]
    exact (hq j).2.1
  · intro j v hv k
    have he : (clean454 d x).mReach v j = x.mReach v j := if_pos hv
    rw [he]
    exact (linesEq454 d hd j v hv k (x.guaranteed v j)
      (x.mReach v j) (x.hReach j)).mpr (((hq j).2.2.2.2 v hv).2.2 k)

private theorem backward454 {p : Parameter} (d : Input p)
    (hd : (WholeReference.model p).accepts d) (x : Decision p)
    (hx : conditions454 d x) :
    (WholeReference.model p).feasible d x := by
  obtain ⟨hg, hs, hh, hc, hxub, hr, hm, hdemand, hdel, hreach, hlines⟩ := hx
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    have he := filteredEq454 d.targetS v (x.m v) (x.m v)
      (fun _ _ => rfl)
    exact he.symm.trans_le (hxub v)
  · intro w
    exact ⟨le_trans (hr w).1 (le_of_eq (revenueSum454 d x w)),
      (hr w).2, hm w⟩
  · intro j
    have hd₁ := hdemand j
    have hr₁ := hreach j
    rw [calibrationEq454] at hd₁ hr₁
    refine ⟨hd₁, hr₁, (hh j).1, (hh j).2, ?_⟩
    intro v hv
    have h := hg j v
    rw [if_pos hv] at h
    refine ⟨h.2, hdel j v hv, ?_⟩
    intro k
    exact (linesEq454 d hd j v hv k (x.guaranteed v j)
      (x.mReach v j) (x.hReach j)).mp (hlines j v hv k)
  · intro v
    have hgz : ∀ j, v ∉ d.targetG j → x.guaranteed v j = 0 := by
      intro j hv
      have h := hg j v
      rw [if_neg hv] at h
      exact h.1
    have hsz : ∀ w, v ∉ d.targetS w → x.spot v w = 0 := by
      intro w hv
      have h := hs w v
      rw [if_neg hv] at h
      exact h.1
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine ⟨?_, hgz j⟩
      intro hv
      have h := hg j v
      rw [if_pos hv] at h
      exact h.1
    · intro w
      refine ⟨?_, hsz w⟩
      intro hv
      have h := hs w v
      rw [if_pos hv] at h
      exact h.1
    · have h := hc v
      rw [filteredFull454 d.targetG v (x.guaranteed v) hgz,
        filteredFull454 d.targetS v (x.spot v) hsz] at h
      exact h

private theorem score454 {p : Parameter} (d : Input p) (x : Decision p) :
    (∑ w, x.h w) - calibration454 p.segments d.revenueRisk * x.x =
      (WholeReference.model p).value d x := by
  change (∑ w, x.h w) - calibration454 p.segments d.revenueRisk * x.x =
    -calibrated p.segments d.revenueRisk * x.x + ∑ w, x.h w
  rw [calibrationEq454, neg_mul, sub_eq_add_neg, add_comm]

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    refine ⟨pack454 d (clean454 d x), ?_, rfl, ?_⟩
    · change conditions454 d (clean454 d x)
      exact forward454 d hd x hx
    · exact score454 d x
  · intro d hd y hy
    refine ⟨unpack454 d y, ?_, rfl, ?_⟩
    · change conditions454 d (unpack454 d y) at hy
      exact backward454 d hd (unpack454 d y) hy
    · exact (score454 d (unpack454 d y)).symm

#print axioms verified
