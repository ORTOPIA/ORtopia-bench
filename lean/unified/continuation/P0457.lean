import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option autoImplicit false

namespace InventoryProof

noncomputable section

open WholeReference Filter
open scoped BigOperators Topology

abbrev Route (p : Parameter) := WholeReference.Path p

def historyMoment {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (h : History t) (u : Period p) : ℝ := by
  classical
  exact massSum (fun w => if prefixOf w t = h then
    m w * ((w u).val : ℝ) else 0)

open Classical
attribute [local instance] Classical.propDecidable

def DataOK {p : Parameter} (d : Input p) : Prop :=
  0 < p.upper ∧ 0 < d.backorder ∧ 0 ≤ d.initial ∧
  d.initial ≤ p.upper ∧ 0 ≤ d.mean ∧ d.mean ≤ p.upper

def Probability {α : Type} (f : α → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ Summable f ∧ (∑' i, f i) = 1

def WithMean {α : Type} (c : α → ℝ) (x : ℝ) (f : α → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ Summable f ∧
  (∑' i, f i) = 1 ∧ (∑' i, c i * f i) = x

private theorem finiteMono {α : Type} {f : α → ℝ}
    (hn : ∀ i, 0 ≤ f i) {s t : Finset α} (hst : s ⊆ t) :
    (∑ i in s, f i) ≤ ∑ i in t, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => hn i)

private theorem finiteBelow {α : Type} {f : α → ℝ} {b : ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : HasSum f b) (s : Finset α) :
    (∑ i in s, f i) ≤ b := by
  change Tendsto (fun t : Finset α => ∑ i in t, f i) atTop (𝓝 b) at hs
  have hc : Tendsto (fun _ : Finset α => ∑ i in s, f i)
      atTop (𝓝 (∑ i in s, f i)) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hc hs
    ((eventually_ge_atTop s).mono (fun t hst => finiteMono hn hst))

private theorem limitBelow {α : Type} {f : α → ℝ} {b c : ℝ}
    (hs : HasSum f b)
    (hu : ∀ s : Finset α, (∑ i in s, f i) ≤ c) : b ≤ c := by
  change Tendsto (fun s : Finset α => ∑ i in s, f i) atTop (𝓝 b) at hs
  have hc : Tendsto (fun _ : Finset α => c) atTop (𝓝 c) :=
    tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hs hc (eventually_of_forall hu)

private theorem scaleSeries {α : Type} {f : α → ℝ} {b : ℝ}
    (hs : HasSum f b) (c : ℝ) :
    HasSum (fun i => f i * c) (b * c) := by
  change Tendsto (fun s : Finset α => ∑ i in s, f i) atTop (𝓝 b) at hs
  change Tendsto (fun s : Finset α => ∑ i in s, f i * c)
    atTop (𝓝 (b * c))
  have hc : Tendsto (fun _ : Finset α => c) atTop (𝓝 c) :=
    tendsto_const_nhds
  have ht : Tendsto (fun s : Finset α => (∑ i in s, f i) * c)
      atTop (𝓝 (b * c)) := hs.mul hc
  simpa only [Finset.sum_mul] using ht

-- Nonnegative bounded finite sums converge to precisely the reference supremum.
private theorem boundedSeries {α : Type} {f : α → ℝ} {c : ℝ}
    (hn : ∀ i, 0 ≤ f i)
    (hb : ∀ s : Finset α, (∑ i in s, f i) ≤ c) :
    HasSum f (massSum f) ∧ 0 ≤ massSum f ∧ massSum f ≤ c := by
  let A : Set ℝ := {z | ∃ s : Finset α, z = ∑ i in s, f i}
  have hne : A.Nonempty := ⟨_, ∅, rfl⟩
  have hub : BddAbove A := by
    refine ⟨c, ?_⟩
    rintro z ⟨s, rfl⟩
    exact hb s
  have hle (s : Finset α) : (∑ i in s, f i) ≤ massSum f := by
    change (∑ i in s, f i) ≤ sSup A
    exact le_csSup hub (show (∑ i in s, f i) ∈ A from ⟨s, rfl⟩)
  have hzero : 0 ≤ massSum f := by
    simpa only [Finset.sum_empty] using hle ∅
  have hbound : massSum f ≤ c := by
    change sSup A ≤ c
    apply csSup_le hne
    rintro z ⟨s, rfl⟩
    exact hb s
  refine ⟨?_, hzero, hbound⟩
  change Tendsto (fun s : Finset α => ∑ i in s, f i)
    atTop (𝓝 (massSum f))
  apply tendsto_order.2
  constructor
  · intro a ha
    have hex : ∃ s : Finset α, a < ∑ i in s, f i := by
      by_contra hnone
      apply not_le_of_gt ha
      change sSup A ≤ a
      apply csSup_le hne
      rintro z ⟨s, rfl⟩
      exact le_of_not_gt (fun h => hnone ⟨s, h⟩)
    obtain ⟨s, hs⟩ := hex
    exact (eventually_ge_atTop s).mono
      (fun t hst => lt_of_lt_of_le hs (finiteMono hn hst))
  · intro a ha
    exact eventually_of_forall (fun s => lt_of_le_of_lt (hle s) ha)

private theorem dominatedSeries {α : Type} {f g : α → ℝ} {b : ℝ}
    (hg : HasSum g b) (h : ∀ i, 0 ≤ f i ∧ f i ≤ g i) :
    HasSum f (massSum f) ∧ 0 ≤ massSum f ∧ massSum f ≤ b := by
  have hgn : ∀ i, 0 ≤ g i := fun i => (h i).1.trans (h i).2
  apply boundedSeries (fun i => (h i).1)
  intro s
  calc
    (∑ i in s, f i) ≤ ∑ i in s, g i :=
      Finset.sum_le_sum (fun i _ => (h i).2)
    _ ≤ b := finiteBelow hgn hg s

private theorem weightedSeries {α : Type} {f r : α → ℝ} {b u : ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : HasSum f b)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ u) :
    HasSum (fun i => f i * r i) (massSum (fun i => f i * r i)) ∧
    0 ≤ massSum (fun i => f i * r i) ∧
    massSum (fun i => f i * r i) ≤ b * u := by
  apply dominatedSeries (scaleSeries hs u)
  intro i
  exact ⟨mul_nonneg (hn i) (hr i).1,
    mul_le_mul_of_nonneg_left (hr i).2 (hn i)⟩

private theorem probabilitySum {α : Type} {f : α → ℝ}
    (hf : Probability f) : HasSum f 1 := by
  have hs := hf.2.1.hasSum
  rw [hf.2.2] at hs
  exact hs

private theorem probabilityOfSum {α : Type} {f : α → ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : HasSum f 1) : Probability f := by
  refine ⟨?_, hs.summable, hs.tsum_eq⟩
  intro i
  refine ⟨hn i, ?_⟩
  simpa only [Finset.sum_singleton] using finiteBelow hn hs {i}

def piece {α β : Type} (a : α → β) (f : α → ℝ) (z : β) (i : α) : ℝ :=
  if a i = z then f i else 0

def grouped {α β : Type} (a : α → β) (f : α → ℝ) (z : β) : ℝ :=
  tsum (piece a f z)

private theorem pieceSeries {α β : Type} {f : α → ℝ} {b : ℝ}
    (a : α → β) (hn : ∀ i, 0 ≤ f i) (hs : HasSum f b) (z : β) :
    HasSum (piece a f z) (grouped a f z) ∧ 0 ≤ grouped a f z := by
  have hdom : ∀ i, 0 ≤ piece a f z i ∧ piece a f z i ≤ f i := by
    intro i
    by_cases he : a i = z
    · simp only [piece, if_pos he]
      exact ⟨hn i, le_rfl⟩
    · simp only [piece, if_neg he]
      exact ⟨le_rfl, hn i⟩
  obtain ⟨ht, hz, _⟩ := dominatedSeries hs hdom
  have he : grouped a f z = massSum (piece a f z) := ht.tsum_eq
  rw [he]
  exact ⟨ht, hz⟩

private theorem finitePieces {α β : Type}
    (a : α → β) (f : α → ℝ) (s : Finset β) (i : α) :
    (∑ z in s, piece a f z i) = if a i ∈ s then f i else 0 := by
  by_cases hi : a i ∈ s
  · rw [if_pos hi]
    calc
      (∑ z in s, piece a f z i) = piece a f (a i) i := by
        apply Finset.sum_eq_single_of_mem (a i) hi
        intro z _ hz
        unfold piece
        exact if_neg (Ne.symm hz)
      _ = f i := by
        unfold piece
        exact if_pos rfl
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro z hz
    have hne : a i ≠ z := fun h => hi (h.symm ▸ hz)
    exact if_neg hne

private theorem groupedSeries {α β : Type} {f : α → ℝ} {b : ℝ}
    (a : α → β) (hn : ∀ i, 0 ≤ f i) (hs : HasSum f b) :
    (∀ z, 0 ≤ grouped a f z) ∧ HasSum (grouped a f) b := by
  have hgn : ∀ z, 0 ≤ grouped a f z :=
    fun z => (pieceSeries a hn hs z).2
  have hfinite (s : Finset β) :
      HasSum (fun i => ∑ z in s, piece a f z i)
        (∑ z in s, grouped a f z) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasSum_zero
    | @insert z s hz ih =>
      simp only [Finset.sum_insert hz]
      exact (pieceSeries a hn hs z).1.add ih
  have hpoint (s : Finset β) (i : α) :
      0 ≤ (∑ z in s, piece a f z i) ∧
      (∑ z in s, piece a f z i) ≤ f i := by
    rw [finitePieces]
    by_cases hi : a i ∈ s
    · rw [if_pos hi]
      exact ⟨hn i, le_rfl⟩
    · rw [if_neg hi]
      exact ⟨le_rfl, hn i⟩
  have hupper (s : Finset β) : (∑ z in s, grouped a f z) ≤ b := by
    apply limitBelow (hfinite s)
    intro t
    calc
      (∑ i in t, ∑ z in s, piece a f z i) ≤ ∑ i in t, f i :=
        Finset.sum_le_sum (fun i _ => (hpoint s i).2)
      _ ≤ b := finiteBelow hn hs t
  obtain ⟨hg, _, hle⟩ := boundedSeries hgn hupper
  have hge : b ≤ massSum (grouped a f) := by
    apply limitBelow hs
    intro t
    calc
      (∑ i in t, f i) = ∑ i in t, ∑ z in t.image a, piece a f z i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [finitePieces, if_pos (Finset.mem_image_of_mem a hi)]
      _ ≤ ∑ z in t.image a, grouped a f z :=
        finiteBelow (fun i => (hpoint (t.image a) i).1)
          (hfinite (t.image a)) t
      _ ≤ massSum (grouped a f) := finiteBelow hgn hg (t.image a)
  have he := le_antisymm hle hge
  rw [he] at hg
  exact ⟨hgn, hg⟩

private theorem groupedMoment {α β : Type} {f : α → ℝ} {b u : ℝ}
    (a : α → β) (c : β → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hs : HasSum f b)
    (hc : ∀ z, 0 ≤ c z ∧ c z ≤ u) :
    HasSum (fun z => c z * grouped a f z)
      (massSum (fun i => f i * c (a i))) := by
  let g : α → ℝ := fun i => f i * c (a i)
  have hgn : ∀ i, 0 ≤ g i :=
    fun i => mul_nonneg (hn i) (hc (a i)).1
  have hgs : HasSum g (massSum g) :=
    (weightedSeries (r := fun i => c (a i)) hn hs
      (fun i => hc (a i))).1
  have he : (fun z => c z * grouped a f z) = grouped a g := by
    funext z
    have hp : piece a g z = (fun i => piece a f z i * c z) := by
      funext i
      by_cases hi : a i = z
      · unfold piece
        rw [if_pos hi, if_pos hi]
        change f i * c (a i) = f i * c z
        rw [hi]
      · simp only [piece, if_neg hi, zero_mul]
    calc
      c z * grouped a f z = grouped a f z * c z := mul_comm _ _
      _ = ∑' i, piece a f z i * c z :=
        (scaleSeries (pieceSeries a hn hs z).1 (c z)).tsum_eq.symm
      _ = grouped a g z := by
        unfold grouped
        rw [hp]
  rw [he]
  exact (groupedSeries a hgn hgs).2

private theorem normalizedMoment {α β : Type} {f : α → ℝ} {b u : ℝ}
    (a : α → β) (c : β → ℝ) (x : ℝ)
    (hn : ∀ i, 0 ≤ f i) (hs : HasSum f b)
    (hc : ∀ z, 0 ≤ c z ∧ c z ≤ u) :
    (0 < b → WithMean c x (fun z => grouped a f z / b)) ↔
      massSum (fun i => f i * c (a i)) = b * x := by
  obtain ⟨hgn, hgs⟩ := groupedSeries a hn hs
  have hb0 : 0 ≤ b := by
    simpa only [Finset.sum_empty] using finiteBelow hn hs ∅
  have hw := weightedSeries (r := fun i => c (a i)) hn hs
    (fun i => hc (a i))
  have hmoment :
      (∑' z, c z * (grouped a f z / b)) =
        massSum (fun i => f i * c (a i)) / b := by
    simpa only [div_eq_mul_inv, ← mul_assoc] using
      (scaleSeries (groupedMoment a c hn hs hc) b⁻¹).tsum_eq
  constructor
  · intro h
    rcases eq_or_lt_of_le hb0 with he | hb
    · have hu := hw.2.2
      rw [← he, zero_mul] at hu
      rw [← he, zero_mul]
      exact le_antisymm hu hw.2.1
    · have hd : massSum (fun i => f i * c (a i)) / b = x :=
        hmoment.symm.trans (h hb).2.2.2
      exact ((div_eq_iff (ne_of_gt hb)).mp hd).trans (mul_comm x b)
  · intro he hb
    have hdiv : HasSum (fun z => grouped a f z / b) (b / b) := by
      simpa only [div_eq_mul_inv] using scaleSeries hgs b⁻¹
    rw [div_self (ne_of_gt hb)] at hdiv
    have hp := probabilityOfSum
      (fun z => div_nonneg (hgn z) (le_of_lt hb)) hdiv
    refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
    exact hmoment.trans ((div_eq_iff (ne_of_gt hb)).mpr
      (he.trans (mul_comm b x)))

def demandValue {p : Parameter} (z : Demand p) : ℝ :=
  (z.val : ℝ)

private theorem demandRange {p : Parameter} (z : Demand p) :
    0 ≤ demandValue z ∧ demandValue z ≤ (p.upper : ℝ) := by
  unfold demandValue
  constructor
  · exact_mod_cast z.property.1
  · exact_mod_cast z.property.2

def restrictedMass {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (w v : Route p) : ℝ :=
  if (∀ i : Period p, i.val < t.val → w i = v i) then m v else 0

def prefixMass {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (w : Route p) : ℝ :=
  ∑' v, restrictedMass m t w v

def jointMass {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (w : Route p) (z : Demand p) : ℝ :=
  ∑' v : Route p, if (∀ i : Period p, i.val < t.val → w i = v i) ∧ v t = z then m v else 0

def conditionalMass {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (w : Route p) (z : Demand p) : ℝ :=
  jointMass m t w z / prefixMass m t w

def successiveMeans {p : Parameter} (m : Route p → ℝ) : Prop :=
  ∀ (i : Fin p.precedingPeriods) (w : Route p),
    prefixMass m i.succ w > 0 →
    WithMean (@demandValue p) (demandValue (w i.castSucc))
      (conditionalMass m i.succ w)

def generatedLaw {p : Parameter} (d : Input p) (m : Route p → ℝ) : Prop :=
  Probability m ∧
  (∀ t : Period p, (∑' w : Route p, demandValue (w t) * m w) =
    (d.mean : ℝ)) ∧
  successiveMeans m

private theorem consecutive {p : Parameter} (s t : Period p)
    (hst : s.val + 1 = t.val) :
    ∃ i : Fin p.precedingPeriods, s = i.castSucc ∧ t = i.succ := by
  have hlt : s.val + 1 < p.precedingPeriods + 1 := by
    rw [hst]
    exact t.isLt
  let i : Fin p.precedingPeriods :=
    ⟨s.val, Nat.lt_of_succ_lt_succ hlt⟩
  exact ⟨i, Fin.ext rfl, Fin.ext hst.symm⟩

private theorem extendHistory {p : Parameter} (hu : 0 ≤ p.upper)
    (t : Period p) (h : History t) :
    ∃ w : Route p, prefixOf w t = h := by
  let z : Demand p := ⟨0, le_rfl, hu⟩
  let w : Route p := fun j =>
    if hj : j.val < t.val then h ⟨j.val, hj⟩ else z
  refine ⟨w, ?_⟩
  funext i
  change (if hi : i.val < t.val then h ⟨i.val, hi⟩ else z) = h i
  rw [dif_pos i.isLt]

private theorem agreeIff {p : Parameter} (t : Period p)
    (w v : Route p) :
    (∀ i : Period p, i.val < t.val → w i = v i) ↔ prefixOf v t = prefixOf w t := by
  constructor
  · intro h
    funext i
    exact (h ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ i.isLt).symm
  · intro h i hi
    exact (congrFun h ⟨i.val, hi⟩).symm

private theorem restrictedSeries {p : Parameter} {m : Route p → ℝ}
    (hm : Probability m) (t : Period p) (w : Route p) :
    (∀ v, 0 ≤ restrictedMass m t w v) ∧
    HasSum (restrictedMass m t w) (prefixMass m t w) := by
  have hd : ∀ v, 0 ≤ restrictedMass m t w v ∧
      restrictedMass m t w v ≤ m v := by
    intro v
    by_cases h : (∀ i : Period p, i.val < t.val → w i = v i)
    · simp only [restrictedMass, if_pos h]
      exact ⟨(hm.1 v).1, le_rfl⟩
    · simp only [restrictedMass, if_neg h]
      exact ⟨le_rfl, (hm.1 v).1⟩
  have hs := (dominatedSeries (probabilitySum hm) hd).1
  exact ⟨fun v => (hd v).1, hs.summable.hasSum⟩

private theorem jointGrouped {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (w : Route p) (z : Demand p) :
    jointMass m t w z =
      grouped (fun v : Route p => v t) (restrictedMass m t w) z := by
  unfold jointMass grouped
  apply congrArg (fun f : Route p → ℝ => tsum f)
  funext v
  by_cases ha : (∀ i : Period p, i.val < t.val → w i = v i)
  · by_cases hz : v t = z
    · simp only [piece, restrictedMass, if_pos (And.intro ha hz),
        if_pos ha, if_pos hz]
    · have hno : ¬ ((∀ i : Period p, i.val < t.val → w i = v i) ∧ v t = z) :=
        fun h => hz h.2
      simp only [piece, if_neg hno, if_neg hz]
  · have hno : ¬ ((∀ i : Period p, i.val < t.val → w i = v i) ∧ v t = z) :=
      fun h => ha h.1
    by_cases hz : v t = z
    · simp only [piece, restrictedMass, if_neg hno, if_pos hz, if_neg ha]
    · simp only [piece, if_neg hno, if_neg hz]

private theorem momentRestricted {p : Parameter} (m : Route p → ℝ)
    (t : Period p) (w : Route p) (u : Period p) :
    historyMoment m t (prefixOf w t) u =
      massSum (fun v => restrictedMass m t w v * demandValue (v u)) := by
  unfold historyMoment
  apply congrArg (@massSum (Route p))
  funext v
  by_cases ha : (∀ i : Period p, i.val < t.val → w i = v i)
  · have he := (agreeIff t w v).mp ha
    simp only [restrictedMass, if_pos he, if_pos ha, demandValue]
  · have he : prefixOf v t ≠ prefixOf w t :=
      fun h => ha ((agreeIff t w v).mpr h)
    simp only [restrictedMass, if_neg he, if_neg ha, zero_mul]

private theorem previousMoment {p : Parameter} {m : Route p → ℝ}
    (hm : Probability m) (i : Fin p.precedingPeriods) (w : Route p) :
    historyMoment m i.succ (prefixOf w i.succ) i.castSucc =
      prefixMass m i.succ w * demandValue (w i.castSucc) := by
  rw [momentRestricted]
  have he :
      (fun v => restrictedMass m i.succ w v * demandValue (v i.castSucc)) =
      (fun v => restrictedMass m i.succ w v * demandValue (w i.castSucc)) := by
    funext v
    by_cases h : (∀ j : Period p, j.val < i.succ.val → w j = v j)
    · have hv : w i.castSucc = v i.castSucc :=
        h i.castSucc (Nat.lt_succ_self i.val)
      rw [hv]
    · simp only [restrictedMass, if_neg h, zero_mul]
  rw [he]
  obtain ⟨hn, hs⟩ := restrictedSeries hm i.succ w
  have hw := weightedSeries
    (r := fun _ : Route p => demandValue (w i.castSucc))
    hn hs (fun _ => demandRange (w i.castSucc))
  exact hw.1.tsum_eq.symm.trans
    (scaleSeries hs (demandValue (w i.castSucc))).tsum_eq

-- Grouping each prefix by its next demand gives the conditional equation, including zero mass.
private theorem conditionalIff {p : Parameter} {m : Route p → ℝ}
    (hm : Probability m) (i : Fin p.precedingPeriods) (w : Route p) :
    (prefixMass m i.succ w > 0 →
      WithMean (@demandValue p) (demandValue (w i.castSucc))
        (conditionalMass m i.succ w)) ↔
    historyMoment m i.succ (prefixOf w i.succ) i.succ =
      historyMoment m i.succ (prefixOf w i.succ) i.castSucc := by
  have he : conditionalMass m i.succ w =
      (fun z => grouped (fun v : Route p => v i.succ)
        (restrictedMass m i.succ w) z / prefixMass m i.succ w) := by
    funext z
    unfold conditionalMass
    rw [jointGrouped]
  rw [he, previousMoment hm i w, momentRestricted]
  obtain ⟨hn, hs⟩ := restrictedSeries hm i.succ w
  exact normalizedMoment (fun v : Route p => v i.succ)
    (@demandValue p) (demandValue (w i.castSucc))
    hn hs (@demandRange p)

private theorem successiveIff {p : Parameter} {m : Route p → ℝ}
    (hu : 0 ≤ p.upper) (hm : Probability m) :
    successiveMeans m ↔
    ∀ (s t : Period p), s.val + 1 = t.val → ∀ h : History t,
      historyMoment m t h t = historyMoment m t h s := by
  constructor
  · intro h s t hst
    obtain ⟨i, rfl, rfl⟩ := consecutive s t hst
    intro r
    obtain ⟨w, hw⟩ := extendHistory (p := p) hu i.succ r
    rw [← hw]
    exact (conditionalIff hm i w).mp (h i w)
  · intro h i w
    apply (conditionalIff hm i w).mpr
    exact h i.castSucc i.succ rfl (prefixOf w i.succ)

private theorem unconditionalMoment {p : Parameter} {m : Route p → ℝ}
    (hm : Probability m) (t : Period p) :
    (∑' w : Route p, demandValue (w t) * m w) =
      massSum (fun w => m w * ((w t).val : ℝ)) := by
  have hw := weightedSeries
    (r := fun w : Route p => demandValue (w t))
    (fun w => (hm.1 w).1) (probabilitySum hm)
    (fun w => demandRange (w t))
  have he :
      (fun w : Route p => demandValue (w t) * m w) =
      (fun w : Route p => m w * demandValue (w t)) :=
    funext (fun w => mul_comm _ _)
  rw [he]
  exact hw.1.tsum_eq

private theorem lawIff {p : Parameter} {d : Input p}
    (hd : DataOK d) (m : Route p → ℝ) :
    generatedLaw d m ↔ law d m := by
  constructor
  · intro h
    have hm : Probability m := h.1
    have hn : ∀ w, 0 ≤ m w := fun w => (hm.1 w).1
    have hs := probabilitySum hm
    have hb : ∀ s : Finset (Route p), (∑ w in s, m w) ≤ 1 :=
      finiteBelow hn hs
    have he : massSum m = 1 :=
      (boundedSeries hn hb).1.tsum_eq.symm.trans hm.2.2
    refine ⟨hn, hb, he, ?_, (successiveIff (le_of_lt hd.1) hm).mp h.2.2⟩
    intro t
    exact (unconditionalMoment hm t).symm.trans (h.2.1 t)
  · intro h
    have hs := (boundedSeries h.1 h.2.1).1
    rw [h.2.2.1] at hs
    have hm := probabilityOfSum h.1 hs
    refine ⟨hm, ?_, (successiveIff (le_of_lt hd.1) hm).mpr h.2.2.2.2⟩
    intro t
    exact (unconditionalMoment hm t).trans (h.2.2.2.1 t)

abbrev ReadHistory (p : Parameter) :=
  (t : Period p) → Route p → History t

def canonical (p : Parameter) : ReadHistory p :=
  fun t w => prefixOf w t

def readerCorrect {p : Parameter} (r : ReadHistory p) : Prop :=
  ∀ (t : Period p) (w : Route p) (j : Fin t.val) (k : Period p),
    j.val = k.val → r t w j = w k

private theorem canonicalCorrect (p : Parameter) :
    readerCorrect (canonical p) := by
  intro t w j k hj
  change w ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ = w k
  exact congrArg w (Fin.ext hj)

private theorem readerUnique {p : Parameter} {r : ReadHistory p}
    (hr : readerCorrect r) : r = canonical p := by
  funext t w j
  exact hr t w j ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ rfl

def inventory {p : Parameter} (d : Input p) (π : Plan p) : Prop :=
  ∀ w : Route p,
    π 0 (prefixOf w 0) ≥ d.initial ∧
    ∀ i : Fin p.precedingPeriods,
      π i.succ (prefixOf w i.succ) -
        (π i.castSucc (prefixOf w i.castSucc) - (w i.castSucc).val) ≥ 0

def inBox {p : Parameter} (π : Plan p) : Prop :=
  ∀ (t : Period p) (h : History t), 0 ≤ π t h ∧ π t h ≤ p.upper

private theorem inventoryIff {p : Parameter} {d : Input p}
    (hd : DataOK d) (π : Plan p) :
    admissible d π ↔ inventory d π ∧ inBox π := by
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    intro w
    refine ⟨h.2.1 (prefixOf w 0), ?_⟩
    intro i
    exact sub_nonneg.mpr (h.2.2 w i.castSucc i.succ rfl)
  · intro h
    refine ⟨h.2, ?_, ?_⟩
    · intro r
      obtain ⟨w, hw⟩ := extendHistory (p := p) (le_of_lt hd.1) 0 r
      rw [← hw]
      exact (h.1 w).1
    · intro w s t hst
      obtain ⟨i, rfl, rfl⟩ := consecutive s t hst
      exact sub_nonneg.mp ((h.1 w).2 i)

def penalty {p : Parameter} (d : Input p) (x y : ℝ) : ℝ :=
  (d.backorder : ℝ) * max (y - x) 0 + 1 * max (-(y - x)) 0

def stage {p : Parameter} (d : Input p) (π : Plan p)
    (w : Route p) (t : Period p) : ℝ :=
  penalty d (π t (prefixOf w t) : ℝ) (demandValue (w t))

def total {p : Parameter} (d : Input p) (π : Plan p) (w : Route p) : ℝ :=
  ∑ t : Period p, stage d π w t

def expected {p : Parameter} (d : Input p) (π : Plan p)
    (m : Route p → ℝ) : ℝ :=
  ∑' w : Route p, if w ∈ {v : Route p | m v > 0} then
    m w * total d π w else 0

def costLimit {p : Parameter} (d : Input p) : ℝ :=
  ((Nat.succ p.precedingPeriods : ℕ) : ℝ) * (p.upper : ℝ) *
    max (d.backorder : ℝ) 1

def charge (b x y : ℚ) : ℚ :=
  b * max (y - x) 0 + max (x - y) 0

private theorem castMax (x y : ℚ) :
    ((max x y : ℚ) : ℝ) = max (x : ℝ) (y : ℝ) := by
  rcases le_total x y with h | h
  · have hr : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
    rw [max_eq_right h, max_eq_right hr]
  · have hr : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    rw [max_eq_left h, max_eq_left hr]

private theorem stageEq {p : Parameter} (d : Input p) (π : Plan p)
    (w : Route p) (t : Period p) :
    stage d π w t =
      (charge d.backorder (π t (prefixOf w t)) (w t).val : ℝ) := by
  simp only [stage, penalty, demandValue, charge, Rat.cast_add,
    Rat.cast_mul, castMax, Rat.cast_sub, Rat.cast_zero, neg_sub, one_mul]

private theorem totalEq {p : Parameter} (d : Input p) (π : Plan p)
    (w : Route p) : total d π w = pathCost d π w := by
  unfold total pathCost
  apply Finset.sum_congr rfl
  intro t _
  exact stageEq d π w t

private theorem chargeLow (b : ℚ) {x y : ℚ} (h : x ≤ y) :
    charge b x y = b * (y - x) := by
  rw [charge, max_eq_left (sub_nonneg.mpr h),
    max_eq_right (sub_nonpos.mpr h), add_zero]

private theorem chargeHigh (b : ℚ) {x y : ℚ} (h : y ≤ x) :
    charge b x y = x - y := by
  rw [charge, max_eq_right (sub_nonpos.mpr h),
    max_eq_left (sub_nonneg.mpr h), mul_zero, zero_add]

private theorem chargeBound {b x y u : ℚ} (hb : 0 ≤ b)
    (hx : 0 ≤ x ∧ x ≤ u) (hy : 0 ≤ y ∧ y ≤ u) :
    0 ≤ charge b x y ∧ charge b x y ≤ u * max b 1 := by
  rcases le_total x y with h | h
  · rw [chargeLow b h]
    refine ⟨mul_nonneg hb (sub_nonneg.mpr h), ?_⟩
    calc
      b * (y - x) = (y - x) * b := mul_comm _ _
      _ ≤ u * max b 1 :=
        mul_le_mul ((sub_le_self y hx.1).trans hy.2)
          (le_max_left _ _) hb (hy.1.trans hy.2)
  · rw [chargeHigh b h]
    refine ⟨sub_nonneg.mpr h, ?_⟩
    calc
      x - y = (x - y) * 1 := (mul_one _).symm
      _ ≤ u * max b 1 :=
        mul_le_mul ((sub_le_self x hy.1).trans hx.2)
          (le_max_right _ _) zero_le_one (hx.1.trans hx.2)

private theorem stageBound {p : Parameter} {d : Input p} {π : Plan p}
    (hd : DataOK d) (hπ : inBox π) (w : Route p) (t : Period p) :
    0 ≤ stage d π w t ∧
      stage d π w t ≤ (p.upper : ℝ) * max (d.backorder : ℝ) 1 := by
  rw [stageEq]
  obtain ⟨hl, hu⟩ := chargeBound (le_of_lt hd.2.1)
    (hπ t (prefixOf w t)) (w t).property
  constructor
  · exact_mod_cast hl
  · have hr :
        (charge d.backorder (π t (prefixOf w t)) (w t).val : ℝ) ≤
          ((p.upper * max d.backorder 1 : ℚ) : ℝ) := by
      exact_mod_cast hu
    simpa only [Rat.cast_mul, castMax, Rat.cast_one] using hr

private theorem pathBound {p : Parameter} {d : Input p} {π : Plan p}
    (hd : DataOK d) (hπ : inBox π) (w : Route p) :
    0 ≤ pathCost d π w ∧ pathCost d π w ≤ costLimit d := by
  rw [← totalEq]
  unfold total
  constructor
  · exact Finset.sum_nonneg (fun t _ => (stageBound hd hπ w t).1)
  · calc
      (∑ t : Period p, stage d π w t) ≤
          ∑ _t : Period p, (p.upper : ℝ) * max (d.backorder : ℝ) 1 :=
        Finset.sum_le_sum (fun t _ => (stageBound hd hπ w t).2)
      _ = costLimit d := by
        simp only [Period, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, costLimit, mul_assoc]

private theorem expectedStats {p : Parameter} {d : Input p}
    {π : Plan p} {m : Route p → ℝ}
    (hd : DataOK d) (hπ : inBox π) (hm : Probability m) :
    expected d π m = massSum (fun w => m w * pathCost d π w) ∧
    0 ≤ expected d π m ∧ expected d π m ≤ costLimit d := by
  have hterm :
      (fun w : Route p => if w ∈ {v : Route p | m v > 0} then
        m w * total d π w else 0) =
      (fun w : Route p => m w * pathCost d π w) := by
    funext w
    by_cases hw : w ∈ {v : Route p | m v > 0}
    · rw [if_pos hw, totalEq]
    · have hn : ¬ 0 < m w := hw
      have hz : m w = 0 := le_antisymm (le_of_not_gt hn) (hm.1 w).1
      rw [if_neg hw, hz, zero_mul]
  have hw := weightedSeries (r := pathCost d π)
    (fun w => (hm.1 w).1) (probabilitySum hm) (pathBound hd hπ)
  have hu := hw.2.2
  rw [one_mul] at hu
  unfold expected
  rw [hterm, hw.1.tsum_eq]
  exact ⟨rfl, hw.2.1, hu⟩

def clip (p : Parameter) (x : ℚ) : ℚ :=
  min p.upper (max 0 x)

def clipped {p : Parameter} (π : Plan p) : Plan p :=
  fun t h => clip p (π t h)

private theorem clipStep {p : Parameter} {a b y : ℚ}
    (hy : 0 ≤ y) (h : a - y ≤ b) :
    clip p a - y ≤ clip p b := by
  unfold clip
  apply le_min
  · exact (sub_le_self _ hy).trans (min_le_left _ _)
  · apply sub_le_iff_le_add.mpr
    apply le_trans (min_le_right _ _)
    apply max_le
    · exact add_nonneg (le_max_left _ _) hy
    · exact sub_le_iff_le_add.mp (h.trans (le_max_right _ _))

private theorem clipCharge {p : Parameter} {b : ℚ}
    (hb : 0 ≤ b) (x : ℚ) (y : Demand p) :
    charge b (clip p x) y.val ≤ charge b x y.val := by
  rcases le_total x 0 with hx | hx
  · have he : clip p x = 0 := by
      rw [clip, max_eq_left hx, min_eq_right (y.property.1.trans y.property.2)]
    rw [he, chargeLow b y.property.1, chargeLow b (hx.trans y.property.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx y.val) hb
  · unfold clip
    rw [max_eq_right hx]
    rcases le_total x p.upper with hu | hu
    · exact le_of_eq (congrArg (fun z => charge b z y.val) (min_eq_right hu))
    · rw [min_eq_left hu, chargeHigh b y.property.2,
        chargeHigh b (y.property.2.trans hu)]
      exact sub_le_sub_right hu _

private theorem clippedInventory {p : Parameter} {d : Input p}
    {π : Plan p} (hd : DataOK d) (hπ : inventory d π) :
    inventory d (clipped π) := by
  intro w
  constructor
  · exact le_min hd.2.2.2.1
      (le_trans (hπ w).1 (le_max_right _ _))
  · intro i
    exact sub_nonneg.mpr (clipStep (p := p) (w i.castSucc).property.1
      (sub_nonneg.mp ((hπ w).2 i)))

private theorem clippedBox {p : Parameter} (hu : 0 ≤ p.upper)
    (π : Plan p) : inBox (clipped π) := by
  intro t h
  exact ⟨le_min hu (le_max_left _ _), min_le_left _ _⟩

private theorem clippedStage {p : Parameter} {d : Input p}
    (hd : DataOK d) (π : Plan p) (w : Route p) (t : Period p) :
    stage d (clipped π) w t ≤ stage d π w t := by
  rw [stageEq, stageEq]
  have hc := clipCharge (le_of_lt hd.2.1)
    (π t (prefixOf w t)) (w t)
  unfold clipped
  exact_mod_cast hc

def costCertificate {p : Parameter} (d : Input p) : Prop :=
  ∀ π : Plan p, (inventory d π ∧ inBox π) →
    ∀ m : Route p → ℝ, generatedLaw d m →
      let v := expected d π m
      0 ≤ v ∧ v ≤ costLimit d

def clipCertificate {p : Parameter} (d : Input p) : Prop :=
  ∀ π : Plan p, inventory d π →
    ∃ ρ : Plan p, (inventory d ρ ∧ inBox ρ) ∧
      (∀ (t : Period p) (h : History t), ρ t h = clip p (π t h)) ∧
      ∀ (w : Route p) (t : Period p), stage d ρ w t ≤ stage d π w t

private theorem allCosts {p : Parameter} {d : Input p}
    (hd : DataOK d) : costCertificate d := by
  intro π hπ m hm
  exact (expectedStats hd hπ.2 hm.1).2

private theorem allClips {p : Parameter} {d : Input p}
    (hd : DataOK d) : clipCertificate d := by
  intro π hπ
  exact ⟨clipped π,
    ⟨clippedInventory hd hπ, clippedBox (le_of_lt hd.1) π⟩,
    fun _ _ => rfl, clippedStage hd π⟩

def generatedValue {p : Parameter} (d : Input p) (π : Plan p) : ℝ :=
  sSup {v : ℝ | ∃ m : Route p → ℝ, generatedLaw d m ∧ v = expected d π m}

private theorem canonicalFeasible {p : Parameter} {d : Input p}
    (hd : DataOK d) (π : Plan p) :
    (submitted p).feasible d (π, canonical p) ↔ admissible d π := by
  change (readerCorrect (canonical p) ∧ inventory d π ∧ inBox π ∧
    costCertificate d ∧ clipCertificate d) ↔ admissible d π
  constructor
  · intro h
    exact (inventoryIff hd π).mpr ⟨h.2.1, h.2.2.1⟩
  · intro h
    obtain ⟨hi, hb⟩ := (inventoryIff hd π).mp h
    exact ⟨canonicalCorrect p, hi, hb, allCosts hd, allClips hd⟩

private theorem canonicalValue {p : Parameter} {d : Input p}
    (hd : DataOK d) (π : Plan p) (hπ : admissible d π) :
    (submitted p).value d (π, canonical p) = (model p).value d π := by
  change generatedValue d π =
    sSup {v : ℝ | ∃ m : Route p → ℝ, law d m ∧
      v = massSum (fun w => m w * pathCost d π w)}
  unfold generatedValue
  apply congrArg (fun S : Set ℝ => sSup S)
  apply Set.ext
  intro v
  constructor
  · rintro ⟨m, hm, hv⟩
    exact ⟨m, (lawIff hd m).mp hm,
      hv.trans (expectedStats hd hπ.1 hm.1).1⟩
  · rintro ⟨m, hm, hv⟩
    have hgen := (lawIff hd m).mpr hm
    exact ⟨m, hgen, hv.trans (expectedStats hd hπ.1 hgen.1).1.symm⟩

private theorem backwardAt {p : Parameter} {d : Input p}
    (hd : DataOK d) (x : Plan p × ReadHistory p)
    (hx : (submitted p).feasible d x) :
    PlanGraph.Reachable (model p) d
      ((submitted p).observe d x) ((submitted p).value d x) := by
  rcases x with ⟨π, r⟩
  have hr : readerCorrect r := hx.1
  have he : r = canonical p := readerUnique hr
  subst r
  have hπ := (canonicalFeasible hd π).mp hx
  exact ⟨π, hπ, rfl, (canonicalValue hd π hπ).symm⟩

theorem forward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (model p) (submitted p) := by
  intro d hd π hπ
  have hok : DataOK d := hd
  exact ⟨(π, canonical p), (canonicalFeasible hok π).mpr hπ,
    rfl, canonicalValue hok π hπ⟩

theorem backward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (submitted p) (model p) := by
  intro d hd x hx
  exact backwardAt (p := p) (d := d) hd x hx

end

end InventoryProof

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p) := by
  intro p
  exact _root_.PlanGraph.equivalentOfTransfers
    (a := _root_.WholeReference.model p) (b := _root_.submitted p)
    rfl (InventoryProof.forward p) (InventoryProof.backward p)

#print axioms verified
