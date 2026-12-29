import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

open scoped BigOperators

namespace RailProof416

open WholeReference

variable {p : Parameter}

private def indNat (b : Bool) : Nat :=
  if b = true then 1 else 0

private theorem normalizeInd (b : Bool) (h : Decidable (b = true)) :
    @ite Nat (b = true) h 1 0 = indNat b := by
  unfold indNat
  apply congrArg (fun inst : Decidable (b = true) => @ite Nat (b = true) inst 1 0)
  exact Subsingleton.elim _ _

private theorem indReal (b : Bool) :
    (indNat b : ℝ) = (if b = true then 1 else 0 : ℝ) := by
  cases b <;> simp [indNat]

private theorem castRunning {n : Nat} (f : Fin n → Nat) :
    ((∑ i, f i : Nat) : ℝ) = ∑ i, (f i : ℝ) := by
  suffices h : ∀ S : Finset (Fin n),
      ((∑ i in S, f i : Nat) : ℝ) = ∑ i in S, (f i : ℝ) from
    h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Nat.cast_zero]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha, Nat.cast_add, ih]

private theorem windowIff (a b y s : Nat) :
    ((y : ℤ) * max (0 : ℤ) ((a : ℤ) - (b : ℤ)) ≤ (s : ℤ) ∧
      s ≤ y * min 1440 (a + b)) ↔
    ((a - b) * y ≤ s ∧ s ≤ min 1440 (a + b) * y) := by
  have h : max (0 : ℤ) ((a : ℤ) - (b : ℤ)) = ((a - b : Nat) : ℤ) := by
    rcases le_total a b with hab | hba
    · have hab' : (a : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr hab
      rw [max_eq_left (sub_nonpos.mpr hab'), Nat.sub_eq_zero_of_le hab,
        Nat.cast_zero]
    · have hba' : (b : ℤ) ≤ (a : ℤ) := Nat.cast_le.mpr hba
      rw [max_eq_right (sub_nonneg.mpr hba'), Nat.cast_sub hba]
  rw [h, ← Nat.cast_mul, Nat.cast_le, Nat.mul_comm y (a - b),
    Nat.mul_comm y (min 1440 (a + b))]

private theorem stopIff (m n y w : Nat) :
    (m * y ≤ w ∧ w ≤ (m + n) * y) ↔
    (y * m ≤ w ∧ w ≤ y * (m + n)) := by
  rw [Nat.mul_comm m y, Nat.mul_comm (m + n) y]

-- An unselected route has zero departure and hence zero arrival on every leg.
private theorem arrivalIff (b : Bool) (s t n : Nat)
    (hs : s ≤ 1440 * indNat b)
    (he : t = s + n * indNat b) :
    t ≤ 1440 * indNat b ↔ t ≤ 1440 := by
  have hb : indNat b = 0 ∨ indNat b = 1 := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hb with h0 | h1
  · simp only [h0, Nat.mul_zero] at hs he ⊢
    omega
  · rw [h1, Nat.mul_one]

private def schedule (d : Input p) (x : Plan p) (j : Train p) (r : Route j) : Prop :=
  let y := indNat (x.selected j r)
  let s := x.depart j r 0
  (∀ e : Leg r,
    0 ≤ x.depart j r e ∧
    x.depart j r e ≤ 1440 * y ∧
    0 ≤ x.arrive j r e ∧
    x.arrive j r e ≤ 1440 * y ∧
    x.arrive j r e = x.depart j r e + d.running j r e * y) ∧
  (∀ k : Stop r,
    x.depart j r k.succ = x.arrive j r k.castSucc + x.waitTime j r k) ∧
  ((y : ℤ) * max (0 : ℤ) ((d.idealStart j : ℤ) - (d.slack j : ℤ)) ≤
      (s : ℤ) ∧
    s ≤ y * min 1440 (d.idealStart j + d.slack j)) ∧
  (∀ k : Stop r,
    y * d.minimumStop j r k ≤ x.waitTime j r k ∧
    x.waitTime j r k ≤ y * (d.minimumStop j r k + d.extraStop j r k)) ∧
  (0 ≤ x.deviation j r ∧
    x.deviation j r ≤ ((d.slack j * y : Nat) : ℝ) ∧
    x.deviation j r ≥ (s : ℝ) - ((d.idealStart j * y : Nat) : ℝ) ∧
    x.deviation j r ≥ ((d.idealStart j * y : Nat) : ℝ) - (s : ℝ))

private theorem routeIff (d : Input p) (x : Plan p) (j : Train p) (r : Route j) :
    routeRules d x j r ↔ schedule d x j r := by
  let y := indNat (x.selected j r)
  have hw := windowIff (d.idealStart j) (d.slack j) y (x.depart j r 0)
  constructor
  · rintro ⟨legs, lo, hi, hz, hp, hn, hc, stops⟩
    rw [neg_sub] at hn
    refine ⟨?_, fun k => (stops k).2.2, hw.mpr ⟨lo, hi⟩, ?_, hz, hc, hp, hn⟩
    · intro e
      obtain ⟨hs, ht, he⟩ := legs e
      have ha := arrivalIff (x.selected j r) (x.depart j r e)
        (x.arrive j r e) (d.running j r e) hs he
      exact ⟨Nat.zero_le _, hs, Nat.zero_le _, ha.mpr ht, he⟩
    · intro k
      exact (stopIff (d.minimumStop j r k) (d.extraStop j r k) y
        (x.waitTime j r k)).mp ⟨(stops k).1, (stops k).2.1⟩
  · rintro ⟨legs, links, win, stops, hz, hc, hp, hn⟩
    obtain ⟨lo, hi⟩ := hw.mp win
    refine ⟨?_, lo, hi, hz, hp, ?_, hc, ?_⟩
    · intro e
      obtain ⟨_, hs, _, ht, he⟩ := legs e
      have ha := arrivalIff (x.selected j r) (x.depart j r e)
        (x.arrive j r e) (d.running j r e) hs he
      exact ⟨hs, ha.mp ht, he⟩
    · rw [neg_sub]
      exact hn
    · intro k
      obtain ⟨hl, hu⟩ :=
        (stopIff (d.minimumStop j r k) (d.extraStop j r k) y
          (x.waitTime j r k)).mpr (stops k)
      exact ⟨hl, hu, links k⟩

private def firstOK (d : Input p) (u v : Passage p) (s e t f : Nat) : Prop :=
  (u.direction = v.direction ∧
    s + d.departureGap ≤ t ∧ e + d.arrivalGap ≤ f) ∨
  (u.direction ≠ v.direction ∧ e + d.opposingGap ≤ t)

private def ordered (d : Input p) (u v : Passage p) (s e t f : Nat)
    (b : Bool) : Prop :=
  (b = true ∧ firstOK d u v s e t f) ∨
  (b = false ∧ firstOK d u v t f s e)

private noncomputable def pick (d : Input p) (u v : Passage p)
    (s e t f : Nat) : Bool := by
  classical
  exact if firstOK d u v s e t f then true else false

-- The private bits choose a valid precedence, and reversing a freight pair preserves safety.
private theorem encode {d : Input p} {u v : Passage p} {s e t f : Nat}
    (h : orderSafe d u v s e t f) (ht : u.track = v.track) :
    ordered d u v s e t f (pick d u v s e t f) := by
  have hs := h ht
  have hab : firstOK d u v s e t f ∨ firstOK d u v t f s e := by
    by_cases hd : u.direction = v.direction
    · rw [if_pos hd] at hs
      rcases hs with ha | hb
      · exact Or.inl (Or.inl ⟨hd, ha⟩)
      · exact Or.inr (Or.inl ⟨hd, hb⟩)
    · rw [if_neg hd] at hs
      rcases hs with ha | hb
      · exact Or.inl (Or.inr ⟨hd, ha⟩)
      · exact Or.inr (Or.inr ⟨hd, hb⟩)
  unfold pick
  by_cases ha : firstOK d u v s e t f
  · rw [if_pos ha]
    exact Or.inl ⟨rfl, ha⟩
  · rw [if_neg ha]
    exact Or.inr ⟨rfl, hab.resolve_left ha⟩

private theorem decode {d : Input p} {u v : Passage p} {s e t f : Nat}
    {b : Bool}
    (h : u.track = v.track → ordered d u v s e t f b) :
    orderSafe d u v s e t f := by
  intro ht
  rcases h ht with ⟨_, ha⟩ | ⟨_, hb⟩
  · rcases ha with ⟨hd, hg⟩ | ⟨hd, hg⟩
    · rw [if_pos hd]
      exact Or.inl hg
    · rw [if_neg hd]
      exact Or.inl hg
  · rcases hb with ⟨hd, hg⟩ | ⟨hd, hg⟩
    · rw [if_pos hd]
      exact Or.inr hg
    · rw [if_neg hd]
      exact Or.inr hg

private theorem safeFlip {d : Input p} {u v : Passage p} {s e t f : Nat}
    (h : orderSafe d u v s e t f) :
    orderSafe d v u t f s e := by
  intro ht
  have hs := h ht.symm
  by_cases hd : u.direction = v.direction
  · rw [if_pos hd] at hs
    rw [if_pos hd.symm]
    exact hs.elim Or.inr Or.inl
  · rw [if_neg hd] at hs
    rw [if_neg (Ne.symm hd)]
    exact hs.elim Or.inr Or.inl

private noncomputable def liftPlan (d : Input p) (x : Plan p) :
    (submitted p).Raw d := by
  refine ⟨x, ?_, ?_⟩
  · intro j r e k q f
    exact pick d (d.freight j r e) (d.freight k q f)
      (x.depart j r e) (x.arrive j r e) (x.depart k q f) (x.arrive k q f)
  · intro j r e t a
    exact pick d (d.freight j r e) (d.passenger t a)
      (x.depart j r e) (x.arrive j r e) (d.fixedDep t a) (d.fixedArr t a)

private theorem cost (d : Input p) (z : (submitted p).Raw d) :
    (submitted p).value d z = revenue d ((submitted p).observe d z) := by
  simp only [submitted, revenue, normalizeInd, indReal, castRunning]

private theorem forward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (model p) (submitted p) := by
  intro d _ x hx
  change Plan p at x
  change feasible d x at hx
  refine ⟨liftPlan d x, ?_, rfl, cost d (liftPlan d x)⟩
  rcases hx with ⟨count, routes, freight, passenger⟩
  have hr (j : Train p) (r : Route j) : schedule d x j r :=
    (routeIff d x j r).mp (routes j r)
  simp only [submitted, liftPlan, normalizeInd]
  refine ⟨count, fun j r => (hr j r).1, fun j r => (hr j r).2.1,
    fun j r => (hr j r).2.2.1, fun j r => (hr j r).2.2.2.1,
    fun j r => (hr j r).2.2.2.2, ?_, ?_⟩
  · intro j r e k q f htrack hsel
    have hne : j ≠ k := ne_of_lt (show j < k from htrack.1)
    exact encode (freight j k hne r q hsel.1 hsel.2 e f) htrack.2
  · intro j r e t a htrack hsel
    exact encode (passenger j r hsel e t a) htrack

private theorem backward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (submitted p) (model p) := by
  intro d _ z hz
  rcases z with ⟨x, ff, fp⟩
  refine ⟨x, ?_, rfl, (cost d (x, ff, fp)).symm⟩
  change feasible d x
  simp only [submitted, normalizeInd] at hz
  rcases hz with ⟨count, legs, links, windows, stops, deviations, freight, passenger⟩
  refine ⟨count, ?_, ?_, ?_⟩
  · intro j r
    exact (routeIff d x j r).mpr
      ⟨legs j r, links j r, windows j r, stops j r, deviations j r⟩
  · intro j k hne r q hj hk e f
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine decode (b := ff j r e k q f) ?_
      intro ht
      exact freight j r e k q f ⟨hlt, ht⟩ ⟨hj, hk⟩
    · refine safeFlip ?_
      refine decode (b := ff k q f j r e) ?_
      intro ht
      exact freight k q f j r e ⟨hgt, ht⟩ ⟨hk, hj⟩
  · intro j r hj e t a
    refine decode (b := fp j r e t a) ?_
    intro ht
    exact passenger j r e t a ht hj

end RailProof416

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  exact PlanGraph.equivalentOfTransfers rfl
    (RailProof416.forward p) (RailProof416.backward p)

#print axioms verified
