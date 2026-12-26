-- import Mathlib.MeasureTheory.Measure.Typeclasses
open scoped BigOperators
namespace Slots
open MeasureTheory
variable {p : GParam}
abbrev A (p : GParam) := Fin p.nClass → Fin p.nServer → p.Omega → ℝ → ℝ
abbrev Z (p : GParam) := Fin p.nClass → Fin p.nServer → p.Omega → ℝ → ℤ

/-- Rows 12 and 16 share one event, simultaneously for all times. -/
def good (d : GInput p) (x : GPlan p) (w : p.Omega) : Prop :=
  (∀ k, (∀ i, x.allocation i k w 0 = 0) ∧ ∀ t : ℝ, t ≥ 0 → ∀ s : ℝ, s ≥ 0 ∧ s ≤ t →
    (∀ i, x.allocation i k w t - x.allocation i k w s ≥ 0) ∧
    (∑ i, (x.allocation i k w t - x.allocation i k w s)) ≤ t-s) ∧
  (∀ i, (d.arrivals i w 0 : ℝ) -
      (∑ k, (d.potential i k w (x.allocation i k w 0) : ℝ)) = 0 ∧
    ∀ t : ℝ, t ≥ 0 → (d.arrivals i w t : ℝ) -
      (∑ k, (d.potential i k w (x.allocation i k w t) : ℝ)) ≥ 0)

def departures (d : GInput p) (x : GPlan p) : Z p :=
  fun i k w t => d.potential i k w (x.allocation i k w t)

/-- Replace the entire exceptional trajectory by idle service. No
    operation is performed on the common event of probability one. -/
def version (d : GInput p) (x : GPlan p) : GPlan p :=
  ⟨fun i k w => if good d x w then x.allocation i k w else fun _ => 0⟩

variable [MeasurableSpace p.Omega] {μ : Measure p.Omega} [IsProbabilityMeasure μ]

/-- Shared probability and time operators. The third field is the
    completed-history convention: changes of the control and departure
    histories on a common null event preserve adaptedness. There is no
    restriction on atom sizes, simultaneity, or the renewal laws. -/
structure Laws (μ : Measure p.Omega) (d : GInput p) : Prop where
  prob : ∀ a : p.Omega → Prop,
    d.expect (fun w => if a w then 0 else 1) = (μ {w | ¬ a w}).toReal
  mean : ∀ f g, (∀ᵐ w ∂μ, f w = g w) → d.expect f = d.expect g
  history : ∀ (a b : A p) (u v : Z p),
    (∀ᵐ w ∂μ, ∀ i k, a i k w = b i k w ∧ u i k w = v i k w) →
    d.adapted a d.arrivals u → d.adapted b d.arrivals v
  count : ∀ i w t, 0 ≤ t → 0 ≤ d.arrivals i w t
  zero : ∀ t, 0 ≤ t → d.integrateTo t (fun _ => 0) = 0
  half : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g

theorem eventCore (d : GInput p) (prob : ∀ a : p.Omega → Prop,
    d.expect (fun w => if a w then 0 else 1) = (μ {w | ¬ a w}).toReal)
    (x : GPlan p) (inst : DecidablePred (good d x)) :
    d.expect (fun w => @ite ℝ (good d x w) (inst w) 0 1) = 0 ↔ ∀ᵐ w ∂μ, good d x w := by
  have e : inst = fun w => Classical.propDecidable (good d x w) := Subsingleton.elim _ _
  subst inst
  rw [prob,ae_iff]
  simp only [ENNReal.toReal_eq_zero_iff,measure_ne_top,or_false]

theorem event (d : GInput p) (h : Laws μ d) (x : GPlan p) (inst : DecidablePred (good d x)) :
    d.expect (fun w => @ite ℝ (good d x w) (inst w) 0 1) = 0 ↔ ∀ᵐ w ∂μ, good d x w :=
  eventCore d h.prob x inst

theorem value (d : GInput p) (h : Laws μ d) (x y : GPlan p)
    (he : ∀ᵐ w ∂μ, ∀ i k, x.allocation i k w = y.allocation i k w) :
    (gold p).value d x = (submitted p).value d y := by
  apply h.mean
  apply he.mono
  intro w hw
  apply h.half
  intro t ht
  simp only [hw,if_pos ht,neg_mul,Int.cast_sub,Int.cast_sum,mul_div_assoc]

theorem original (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    ∀ w, good d x w := by
  obtain ⟨a,_,m,q,_⟩ := hx
  intro w
  constructor
  · intro k
    refine ⟨fun i => (a w i k).1,?_⟩
    rintro t ht s ⟨hs,st⟩
    refine ⟨fun i => sub_nonneg.mpr ((a w i k).2 s t ⟨hs,st⟩).1,?_⟩
    rw [Finset.sum_sub_distrib]
    have b := (m w k).2 s t ⟨hs,st⟩
    linarith
  · intro i
    constructor
    · simpa only [Int.cast_sub,Int.cast_sum,Int.cast_zero] using
        congrArg (fun z : ℤ => (z : ℝ)) (q w i).1
    · intro t ht
      simpa only [Int.cast_sub,Int.cast_sum,Int.cast_zero] using
        (Int.cast_le (R := ℝ)).mpr ((q w i).2 t ht)

theorem forward (d : GInput p) (h : Laws μ d) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (submitted p).feasible d x ∧ version d x = x := by
  have a := original d x hx
  constructor
  · obtain ⟨_,⟨r,hr⟩,_,_,o⟩ := hx
    refine ⟨(event d h x _).mpr (Filter.eventually_of_forall a),⟨r,?_⟩,o⟩
    intro w k t ht
    obtain ⟨b,c⟩ := hr w k t ht
    refine ⟨b,fun i => ⟨(c i).1,?_,(c i).2⟩⟩
    exact le_trans (Finset.single_le_sum (f := fun j => r j k w t)
      (fun j _ => (c j).1) (Finset.mem_univ i)) b
  · simp only [version,a,if_true]

theorem valid (d : GInput p) (h : Laws μ d) (hd : (gold p).accepts d)
    (x : GPlan p) (w : p.Omega) : good d (version d x) w := by
  by_cases e : good d x w
  · unfold good
    simp only [version,if_pos e]
    exact e
  · constructor
    · intro k
      refine ⟨fun i => by simp [version,e],?_⟩
      rintro t ht s ⟨hs,st⟩
      simp [version,e,sub_nonneg.mpr st]
    · intro i
      obtain ⟨a,b⟩ := (hd.2 i).2 w
      constructor
      · simp [version,e,a,b]
      · intro t ht
        simpa [version,e,b] using (Int.cast_le (R := ℝ)).mpr (h.count i w t ht)

theorem back (d : GInput p) (h : Laws μ d) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d (version d x) ∧
    (gold p).value d (version d x) = (submitted p).value d x := by
  obtain ⟨e,⟨r,hr⟩,o⟩ := hx
  have ae := (event d h x _).mp e
  let y := version d x
  have a : ∀ w, good d y w := valid d h hd x
  have inc (w : p.Omega) (k : Fin p.nServer) (s t : ℝ) (u : 0 ≤ s ∧ s ≤ t) :=
    ((a w).1 k).2 t (u.1.trans u.2) s u
  refine ⟨⟨?_,?_,?_,?_,?_⟩,value d h _ _ ?_⟩
  · intro w i k
    refine ⟨((a w).1 k).1 i,?_⟩
    intro s t u
    obtain ⟨n,b⟩ := inc w k s t u
    exact ⟨sub_nonneg.mp (n i),le_trans
      (Finset.single_le_sum (f := fun j => y.allocation j k w t - y.allocation j k w s)
        (fun j _ => n j) (Finset.mem_univ i)) b⟩
  · refine ⟨fun i k w => if good d x w then r i k w else fun _ => 0,?_⟩
    intro w k t ht
    by_cases hw : good d x w
    · simp only [version,if_pos hw]
      obtain ⟨b,c⟩ := hr w k t ht
      exact ⟨b,fun i => ⟨(c i).1,(c i).2.2⟩⟩
    · simp [version,hw,h.zero t ht]
  · intro w k
    refine ⟨sub_eq_zero.mpr (Finset.sum_eq_zero (fun i _ => ((a w).1 k).1 i)).symm,?_⟩
    intro s t u
    have b := (inc w k s t u).2
    rw [Finset.sum_sub_distrib] at b
    change s - (∑ i, y.allocation i k w s) ≤ t - (∑ i, y.allocation i k w t)
    linarith
  · intro w i
    constructor
    · have e0 := ((a w).2 i).1
      rw [← Int.cast_sum,← Int.cast_sub] at e0
      exact Int.cast_injective (e0.trans Int.cast_zero.symm)
    · intro t ht
      have en := ((a w).2 i).2 t ht
      rw [← Int.cast_sum,← Int.cast_sub] at en
      exact (Int.cast_le (R := ℝ)).mp (by simpa only [Int.cast_zero] using en)
  · refine h.history x.allocation y.allocation (departures d x) (departures d y) ?_ o
    apply ae.mono
    intro w hw i k
    constructor
    · simp [y,version,hw]
    · funext t
      simp [departures,y,version,hw]
  · exact ae.mono (fun w hw i k => by simp [version,hw])

/-- Serve a single activity only on N. The corresponding rate is
    measurable on each time path and is either zero or one. -/
def exceptional (N : p.Omega → Prop) (i : Fin p.nClass) (k : Fin p.nServer) : GPlan p :=
  ⟨fun j l w t => if N w ∧ j = i ∧ l = k then t else 0⟩

/-- Distinguish pointwise equality of paths from control equivalence.
    N can be a null event in the auxiliary initial randomisation. At a
    sample point where the first service opportunity precedes an arrival,
    the exceptional allocation cannot be realised by the pointwise model. -/
theorem rawGap (d : GInput p) (hd : (gold p).accepts d)
    (h : Laws μ d) (N : p.Omega → Prop) (hN : ∀ᵐ w ∂μ, ¬ N w)
    (i : Fin p.nClass) (k : Fin p.nServer) (w : p.Omega) (hw : N w)
    (t : ℝ) (ht : 0 ≤ t) (early : d.arrivals i w t < d.potential i k w t)
    (one : ∀ u, 0 ≤ u → d.integrateTo u (fun _ => 1) = u)
    (idle : d.adapted (fun _ _ _ _ => 0) d.arrivals (fun _ _ _ _ => 0)) :
    ¬ PlanGraph.Equivalent (gold p) (submitted p) := by
  let x := exceptional N i k
  have zero (v : p.Omega) (hv : ¬ N v) (j : Fin p.nClass) (l : Fin p.nServer)
      (u : ℝ) : x.allocation j l v u = 0 := by simp [x,exceptional,hv]
  refine PlanGraph.candOnly d x hd ?_ ?_
  · refine ⟨(event d h x _).mpr ?_,⟨fun j l v _ =>
        if N v ∧ j = i ∧ l = k then 1 else 0,?_⟩,?_⟩
    · apply hN.mono
      intro v hv
      constructor
      · intro l
        refine ⟨fun j => zero v hv j l 0,?_⟩
        rintro u hu s ⟨hs,su⟩
        simp [zero v hv,sub_nonneg.mpr su]
      · intro j
        obtain ⟨a,b⟩ := (hd.2 j).2 v
        constructor
        · simp [zero v hv,a,b]
        · intro u hu
          simpa [zero v hv,b] using (Int.cast_le (R := ℝ)).mpr (h.count j v u hu)
    · intro v l u hu
      constructor
      · rw [Finset.sum_eq_single i]
        · dsimp only
          split <;> simp
        · intro j _ hj
          simp [hj]
        · simp
      · intro j
        by_cases e : N v ∧ j = i ∧ l = k
        · simp [x,exceptional,e,one u hu]
        · simp [x,exceptional,e,h.zero u hu]
    · refine h.history (fun _ _ _ _ => 0) x.allocation (fun _ _ _ _ => 0)
        (departures d x) ?_ idle
      apply hN.mono
      intro v hv j l
      constructor
      · exact funext (fun u => (zero v hv j l u).symm)
      · funext u
        simp [departures,zero v hv,((hd.2 j).2 v).2]
  · rintro ⟨y,hy,e,_⟩
    change y = x at e
    subst y
    have q := (hy.2.2.2.1 w i).2 t ht
    have z : (∑ j, d.potential i j w (x.allocation i j w t)) = d.potential i k w t := by
      rw [Finset.sum_eq_single k]
      · simp [x,exceptional,hw]
      · intro j _ hj
        simp [x,exceptional,hj,((hd.2 i).2 w).2]
      · simp
    rw [z] at q
    exact (not_le_of_gt early) (sub_nonneg.mp q)

/-- An example family for the *uncompleted* history filtration. With
    constant initial randomisation the filtration is trivial before the
    first arrival or actual service completion. Assume all first events
    are at or after one, the selected service has no atom at one but can
    equal one, and the selected class can have its first arrival later.
    This is compatible with continuous positive renewal times. -/
def cutoff (i : Fin p.nClass) (k : Fin p.nServer) : GPlan p :=
  ⟨fun j l _ t => if j = i ∧ l = k then min t 1 else 0⟩

theorem cutoffGap (d : GInput p) (hd : (gold p).accepts d)
    (prob : ∀ a : p.Omega → Prop,
      d.expect (fun v => if a v then 0 else 1) = (μ {v | ¬ a v}).toReal)
    (count : ∀ i v t, 0 ≤ t → 0 ≤ d.arrivals i v t)
    (zero : ∀ t, 0 ≤ t → d.integrateTo t (fun _ => 0) = 0)
    (i : Fin p.nClass) (k : Fin p.nServer) (w : p.Omega)
    (firstA : ∀ j v s, 0 ≤ s → s < 1 → d.arrivals j v s = 0)
    (firstS : ∀ j l v s, 0 ≤ s → s < 1 → d.potential j l v s = 0)
    (later : ∀ᵐ v ∂μ, d.potential i k v 1 = 0)
    (early : d.arrivals i w 1 < d.potential i k w 1)
    (counts : ∀ l t, 0 ≤ t → 0 ≤ d.potential i l w t)
    (unit : ∀ t, 0 ≤ t → d.integrateTo t (fun s => if s ≤ 1 then 1 else 0) = min t 1)
    (det : ∀ (a : A p) (u : Z p), (∀ j l v v' t, a j l v t = a j l v' t) →
      d.adapted a d.arrivals u)
    (history : ∀ (a : A p) (u : Z p), d.adapted a d.arrivals u →
      ∀ v v' t, 0 ≤ t → t < 1 →
      (∀ s, 0 ≤ s → s ≤ t → (∀ j, d.arrivals j v s = d.arrivals j v' s) ∧
        (∀ j l, u j l v s = u j l v' s)) →
      ∀ j l, a j l v t = a j l v' t) :
    (submitted p).feasible d (cutoff i k) ∧
    ¬ ∃ y : GPlan p, (gold p).feasible d y ∧
      (∀ᵐ v ∂μ, ∀ j l, y.allocation j l v = (cutoff i k).allocation j l v) := by
  constructor
  · refine ⟨(eventCore d prob (cutoff i k) _).mpr ?_,
      ⟨fun j l _ s => if j = i ∧ l = k then (if s ≤ 1 then 1 else 0) else 0,?_⟩,
      det _ _ (fun _ _ _ _ _ => rfl)⟩
    · apply later.mono
      intro v hv
      constructor
      · intro l
        refine ⟨fun j => by simp [cutoff],?_⟩
        rintro t ht s ⟨hs,st⟩
        constructor
        · intro j
          by_cases e : j = i ∧ l = k
          · simpa only [cutoff,if_pos e] using
              sub_nonneg.mpr (min_le_min st (le_refl (1:ℝ)))
          · simp [cutoff,e]
        · rw [Finset.sum_eq_single i]
          · by_cases e : l = k
            · simp only [cutoff,e,eq_self_iff_true,and_self,if_true]
              rcases le_total (1:ℝ) s with hs1|hs1
              · rw [min_eq_right (hs1.trans st),min_eq_right hs1]
                simpa using sub_nonneg.mpr st
              · rw [min_eq_left hs1]
                exact sub_le_sub_right (min_le_left _ _) _
            · simpa [cutoff,e] using sub_nonneg.mpr st
          · intro j _ hj
            simp [cutoff,hj]
          · simp
      · intro j
        have z (l : Fin p.nServer) (t : ℝ) (ht : 0 ≤ t) :
            d.potential j l v ((cutoff i k).allocation j l v t) = 0 := by
          by_cases e : j = i ∧ l = k
          · obtain ⟨rfl,rfl⟩ := e
            simp only [cutoff,eq_self_iff_true,and_self,if_true]
            rcases lt_or_ge t 1 with lt|ge
            · rw [min_eq_left lt.le]
              exact firstS _ _ _ _ ht lt
            · rw [min_eq_right ge]
              exact hv
          · simp [cutoff,e,((hd.2 j).2 v).2]
        constructor
        · simp [fun l => z l 0 le_rfl,((hd.2 j).2 v).1]
        · intro t ht
          simpa [fun l => z l t ht] using (Int.cast_le (R := ℝ)).mpr (count j v t ht)
    · intro v l t ht
      constructor
      · rw [Finset.sum_eq_single i]
        · dsimp only
          split_ifs <;> simp
        · intro j _ hj
          simp [hj]
        · simp
      · intro j
        by_cases e : j = i ∧ l = k
        · simp only [cutoff,if_pos e,unit t ht]
          split_ifs <;> simp
        · simp [cutoff,e,zero t ht]
  · rintro ⟨y,hy,he⟩
    obtain ⟨v,hv⟩ := he.exists
    have bounded (j l v s) (hs : 0 ≤ s) :
        0 ≤ y.allocation j l v s ∧ y.allocation j l v s ≤ s := by
      simpa [(hy.1 v j l).1] using (hy.1 v j l).2 0 s ⟨le_rfl,hs⟩
    have matched (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) : y.allocation i k w t = t := by
      have same := history y.allocation (departures d y) hy.2.2.2.2 w v t ht ht1
      have z (j l v s) (hs : 0 ≤ s) (st : s ≤ t) : departures d y j l v s = 0 :=
        firstS _ _ _ _ (bounded j l v s hs).1
          (lt_of_le_of_lt ((bounded j l v s hs).2.trans st) ht1)
      rw [same (fun s hs st => ⟨fun j => by
            rw [firstA _ _ s hs (lt_of_le_of_lt st ht1),firstA _ _ s hs (lt_of_le_of_lt st ht1)],
          fun j l => (z j l w s hs st).trans (z j l v s hs st).symm⟩) i k,hv i k]
      simp [cutoff,min_eq_left ht1.le]
    have endTime : y.allocation i k w 1 = 1 := by
      obtain ⟨b,c⟩ := bounded i k w 1 zero_le_one
      refine le_antisymm c (le_of_not_gt ?_)
      intro lt
      let m := (y.allocation i k w 1 + 1) / 2
      have hm : 0 ≤ m := by dsimp [m]; linarith
      have hm1 : m < 1 := by dsimp [m]; linarith
      have le := ((hy.1 w i k).2 m 1 ⟨hm,hm1.le⟩).1
      rw [matched m hm hm1] at le
      dsimp [m] at le
      linarith
    have z := Finset.single_le_sum
      (f := fun l => d.potential i l w (y.allocation i l w 1))
      (fun l _ => counts l _ (bounded i l w 1 zero_le_one).1) (Finset.mem_univ k)
    dsimp only at z
    rw [endTime] at z
    exact (not_le_of_gt early) (z.trans (sub_nonneg.mp ((hy.2.2.2.1 w i).2 1 zero_le_one)))
end Slots

/-- Under completed observation histories, the canonical version retains
    the cumulative allocations and actual departures on the same common
    event, preserving the entire discounted expected cost. -/
theorem completedLaws (p : GParam) [MeasurableSpace p.Omega]
    (μ : MeasureTheory.Measure p.Omega) [MeasureTheory.IsProbabilityMeasure μ] :
    PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Slots.Laws μ d}
    {submitted p with observe := fun d x => Slots.version d x} := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    obtain ⟨a,b⟩ := Slots.forward d h.2 x hx
    exact ⟨x,a,b,(Slots.value d h.2 x x (Filter.eventually_of_forall
      (fun _ _ _ => rfl))).symm⟩
  · intro d h x hx
    obtain ⟨a,b⟩ := Slots.back d h.2 h.1 x hx
    exact ⟨_,a,rfl,b⟩
-- import Mathlib.MeasureTheory.Integral.SetIntegral
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Slots.Physical
open MeasureTheory

section Expectation
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The submitted failure flag is Boolean. On such functions use outer
    probability, so a nonmeasurable event cannot be integrated as zero by
    the total Bochner integral. For signed costs use the real integral.
    agree proves agreement with ordinary expectation whenever measurable
    up to null sets, including every integrable real-valued cost. -/
def bit (f : Ω → ℝ) : Prop := ∀ᵐ w ∂μ, f w = 0 ∨ f w = 1

def expect (f : Ω → ℝ) : ℝ :=
  if bit μ f then (μ {w | f w = 1}).toReal else ∫ w, f w ∂μ

theorem flag (P : Ω → Prop) :
    expect μ (fun w => if P w then 0 else 1) = (μ {w | ¬ P w}).toReal := by
  have b : bit μ (fun w => if P w then 0 else 1) := by
    apply ae_of_all
    intro w
    by_cases hw : P w <;> simp [hw]
  have e : {w | (if P w then (0 : ℝ) else 1) = 1} = {w | ¬ P w} := by
    ext w
    by_cases hw : P w <;> simp [hw]
  rw [expect, if_pos b, e]

theorem oneSet {f g : Ω → ℝ} (e : f =ᵐ[μ] g) :
    μ {w | f w = 1} = μ {w | g w = 1} := by
  apply measure_congr
  refine e.mono ?_
  intro w hw
  change (f w = 1) = (g w = 1)
  rw [hw]

theorem mean {f g : Ω → ℝ} (e : f =ᵐ[μ] g) :
    expect μ f = expect μ g := by
  have b : bit μ f ↔ bit μ g := by
    constructor
    · intro h
      exact (e.and h).mono (fun w hw => by rw [← hw.1]; exact hw.2)
    · intro h
      exact (e.and h).mono (fun w hw => by rw [hw.1]; exact hw.2)
  unfold expect
  rw [b, oneSet μ e, integral_congr_ae e]

theorem agree (f : Ω → ℝ) (hf : AEMeasurable f μ) :
    expect μ f = ∫ w, f w ∂μ := by
  by_cases b : bit μ f
  · rw [expect, if_pos b]
    obtain ⟨g,hg,e⟩ := hf
    have hs : MeasurableSet {w | g w = 1} := hg (measurableSet_singleton (1 : ℝ))
    have eg : f =ᵐ[μ] ({w | g w = 1} : Set Ω).indicator (fun _ => (1:ℝ)) := by
      refine (e.and b).mono ?_
      rintro w ⟨hw,hb⟩
      rcases hb with h|h
      · have n : g w ≠ 1 := by rw [← hw,h]; exact zero_ne_one
        simp [Set.indicator,n,h]
      · have n : g w = 1 := hw.symm.trans h
        simp [Set.indicator,n,h]
    rw [oneSet μ e, integral_congr_ae eg, integral_indicator_const (1:ℝ) hs,
      smul_eq_mul, mul_one]
  · exact if_neg b
end Expectation

variable {p : GParam} {Ξ : Type}
abbrev Arr (p : GParam) := Fin p.nClass → p.Omega → ℝ → ℤ
abbrev Hist (p : GParam) (Ξ : Type) (t : ℝ) :=
  (Fin p.nClass → Set.Icc (0:ℝ) t → ℤ) ×
  (Fin p.nClass → Fin p.nServer → Set.Icc (0:ℝ) t → ℤ) × Ξ

/-- Ξ encodes the entire auxiliary sequence. Neither renewal independence
    nor any assumption excluding tied arrivals or departures is needed.
    In particular this applies to independent renewal inputs and a separate
    randomization sequence. Counts are numbers of completed events. -/
structure Data (p : GParam) (Ξ : Type) where
  raw : GInput p
  arrivals : Fin p.nClass → p.Omega → ℝ → ℕ
  potential : Fin p.nClass → Fin p.nServer → p.Omega → ℝ → ℕ
  seed : p.Omega → Ξ

def report (a : Data p Ξ) (r : Arr p) (u : Z p) (t : ℝ) (w : p.Omega) :
    Hist p Ξ t :=
  (fun i s => r i w s.val, fun i k s => u i k w s.val, a.seed w)

variable [MeasurableSpace p.Omega] [MeasurableSpace Ξ] (μ : Measure p.Omega)

/-- Observable controls on the globally null-augmented observation
    histories. The rule may depend only on the arrivals, *actual*
    departures through t, and initial randomization. -/
def observed (a : Data p Ξ) (x : A p) (r : Arr p) (u : Z p) : Prop :=
  ∀ i k t, 0 ≤ t → ∃ F : Hist p Ξ t → ℝ, Measurable F ∧
    ∀ᵐ w ∂μ, x i k w t = F (report a r u t w)

theorem changeVersion (a : Data p Ξ) (r : Arr p) (x y : A p) (u v : Z p)
    (he : ∀ᵐ w ∂μ, ∀ i k, x i k w = y i k w ∧ u i k w = v i k w)
    (h : observed μ a x r u) : observed μ a y r v := by
  intro i k t ht
  obtain ⟨F,hF,e⟩ := h i k t ht
  refine ⟨F,hF,(he.and e).mono ?_⟩
  intro w hw
  have dep : (fun j l (s : Set.Icc (0:ℝ) t) => u j l w s.val) =
      (fun j l (s : Set.Icc (0:ℝ) t) => v j l w s.val) := by
    funext j l s
    exact congrFun (hw.1 j l).2 s.val
  have hist : report a r u t w = report a r v t w := by
    unfold report
    rw [dep]
  rw [← (hw.1 i k).1, hw.2, hist]

def decode (a : Data p Ξ) : GInput p :=
  { a.raw with
    arrivals := fun i w t => (a.arrivals i w t : ℤ)
    potential := fun i k w t => (a.potential i k w t : ℤ)
    expect := expect μ
    adapted := observed μ a
    integrateTo := fun t f => ∫ s in Set.Ioc (0:ℝ) t, f s
    integral := fun f => ∫ s in Set.Ici (0:ℝ), f s }

theorem derived (a : Data p Ξ) : Laws μ (decode μ a) := by
  constructor
  · exact flag μ
  · exact fun _ _ e => mean μ e
  · exact changeVersion μ a (decode μ a).arrivals
  · exact fun i w t _ => Int.ofNat_nonneg (a.arrivals i w t)
  · intro t _
    simp only [decode, integral_zero]
  · intro f g e
    apply integral_congr_ae
    refine (ae_restrict_mem (μ:=volume) (s:=Set.Ici (0:ℝ)) measurableSet_Ici).mono ?_
    exact fun t ht => e t ht

def interpret (Ξ : Type) [MeasurableSpace Ξ]
    (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Data p Ξ) (GPlan p) (GValue p) where
  Raw := fun a => m.Raw (decode μ a)
  accepts := fun a => m.accepts (decode μ a)
  feasible := fun a => m.feasible (decode μ a)
  observe := fun a => m.observe (decode μ a)
  value := fun a => m.value (decode μ a)
  sense := m.sense

/-- No operator laws are appended to the reference domain. This statement
    concerns completed observation histories, with the same probability,
    primitive counts, auxiliary randomness and cost on both sides. -/
theorem physical (p : GParam) [MeasurableSpace p.Omega]
    (μ : Measure p.Omega) [IsProbabilityMeasure μ] (Ξ : Type) [MeasurableSpace Ξ] :
    PlanGraph.Equivalent
      (interpret μ Ξ (gold p))
      (interpret μ Ξ {submitted p with observe := fun d x => version d x}) := by
  refine ⟨(completedLaws p μ).1, ?_⟩
  intro a ha plan val
  exact (completedLaws p μ).2 (decode μ a) ⟨ha,derived μ a⟩ plan val

end Slots.Physical
#print axioms Slots.Physical.agree
#print axioms Slots.Physical.physical

namespace Slots.Physical
open MeasureTheory
noncomputable section
variable {p : GParam} {Ξ : Type} [MeasurableSpace p.Omega] [MeasurableSpace Ξ]
  (μ : Measure p.Omega) [IsProbabilityMeasure μ]

/-- Strict observation without the global null augmentation. The
    decision must be a measurable function of the actual report at
    every sample point, including the null ones. -/
def exactHistory (a : Data p Ξ) (x : A p) (r : Arr p) (u : Z p) : Prop :=
  ∀ i k t, 0 ≤ t → ∃ F : Hist p Ξ t → ℝ, Measurable F ∧
    ∀ w, x i k w t = F (report a r u t w)

def strict (a : Data p Ξ) : GInput p :=
  {decode μ a with adapted := exactHistory a}

theorem unitIntegral (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in Set.Ioc (0:ℝ) t, if s ≤ 1 then (1 : ℝ) else 0) = min t 1 := by
  have e : (fun s : ℝ => if s ≤ 1 then (1 : ℝ) else 0) =
      (Set.Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases b : s ≤ 1 <;> simp [Set.indicator,b]
  rw [e,setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,
    setIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal
      (show 0 ≤ (t ⊓ 1) from le_min ht zero_le_one),smul_eq_mul,mul_one] <;> rfl

/-- The first-event counterexample with the literal observation
    filtration and actual time integrals. None of the operator laws is
    postulated. It suffices that an attainable first-service endpoint
    has probability zero, with the first arrival strictly later on at
    least one such path. Randomisation can be constant. -/
theorem strictGap (a : Data p Ξ) (hd : (gold p).accepts (strict μ a))
    (seed : ∀ v v', a.seed v = a.seed v')
    (i : Fin p.nClass) (k : Fin p.nServer) (w : p.Omega)
    (firstA : ∀ j v s, 0 ≤ s → s < 1 → a.arrivals j v s = 0)
    (firstS : ∀ j l v s, 0 ≤ s → s < 1 → a.potential j l v s = 0)
    (later : ∀ᵐ v ∂μ, a.potential i k v 1 = 0)
    (early : a.arrivals i w 1 < a.potential i k w 1) :
    (submitted p).feasible (strict μ a) (cutoff i k) ∧
    ¬ ∃ y : GPlan p, (gold p).feasible (strict μ a) y ∧
      (∀ᵐ v ∂μ, ∀ j l, y.allocation j l v = (cutoff i k).allocation j l v) := by
  refine cutoffGap (strict μ a) hd (flag μ) (derived μ a).count
    (derived μ a).zero i k w ?_ ?_ ?_ ?_ ?_ unitIntegral ?_ ?_
  · intro j v s hs hs1
    simp [strict,decode,firstA j v s hs hs1]
  · intro j l v s hs hs1
    simp [strict,decode,firstS j l v s hs hs1]
  · exact later.mono (fun v hv => by simp [strict,decode,hv])
  · exact Int.ofNat_lt.mpr early
  · exact fun l t _ => Int.ofNat_nonneg (a.potential i l w t)
  · intro x u h j l t _
    exact ⟨fun _ => x j l w t,measurable_const,fun v => h j l v w t⟩
  · intro x u hx v v' t ht ht1 same j l
    obtain ⟨F,_,hF⟩ := hx j l t ht
    have ha : (fun i (s : Set.Icc (0:ℝ) t) => (strict μ a).arrivals i v s.val) =
        (fun i (s : Set.Icc (0:ℝ) t) => (strict μ a).arrivals i v' s.val) := by
      funext i s
      exact (same s.val s.property.1 s.property.2).1 i
    have hu : (fun i k (s : Set.Icc (0:ℝ) t) => u i k v s.val) =
        (fun i k (s : Set.Icc (0:ℝ) t) => u i k v' s.val) := by
      funext i k s
      exact (same s.val s.property.1 s.property.2).2 i k
    have hr : report a (strict μ a).arrivals u t v =
        report a (strict μ a).arrivals u t v' := by
      unfold report
      rw [ha,hu,seed v v']
    exact (hF v).trans ((congrArg F hr).trans (hF v').symm)

end
end Slots.Physical
#print axioms Slots.Physical.strictGap

-- import Mathlib.MeasureTheory.Measure.Dirac
namespace Slots.Counter
open Slots.Physical MeasureTheory
noncomputable section

/-- A concrete witness for the **public finite-system interface** only.
    That interface checks counts and positivity but has no primitive
    variance, scaling sequence, or independence fields. This two-path
    example is not claimed to specify the paper's six renewal laws. -/
abbrev par : GParam := ⟨2,2,Bool⟩
abbrev law : Measure par.Omega := Measure.dirac false
def half (t : ℝ) : ℕ := ⌊t / 2⌋₊
def service (w : Bool) (t : ℝ) : ℕ := if w then ⌊t⌋₊ else half t

/-- Only scale, discount and holding are taken from raw. The strict
    decoder installs actual cumulative counts, history observation,
    Lebesgue time integrals and the expectation for law. -/
def sample : Data par Bool where
  raw := {
    scale := 1
    discount := 1
    holding := fun _ => 1
    arrivals := fun _ _ t => (half t : ℤ)
    potential := fun _ _ w t => (service w t : ℤ)
    adapted := fun x _ _ => ∀ j l v v' t, x j l v t = x j l v' t
    integrateTo := fun t f => ∫ s in Set.Ioc (0:ℝ) t, f s
    integral := fun f => ∫ s in Set.Ici (0:ℝ), f s
    expect := fun f => f false }
  arrivals := fun _ _ => half
  potential := fun _ _ => service
  seed := fun _ => false

def input : GInput par := strict law sample
def policy : GPlan par := cutoff (p := par) 0 0

theorem accepts : (gold par).accepts input := by
  refine ⟨⟨Nat.zero_lt_one,zero_lt_one,rfl,rfl⟩,fun i => ⟨zero_lt_one,fun v => ?_⟩⟩
  simp [input,strict,decode,sample,service,half]

theorem silent {t : ℝ} (ht : t ≤ 1) : half t = 0 := by
  apply Nat.floor_eq_zero.mpr
  linarith

theorem witness : (submitted par).feasible input policy ∧
    ¬ ∃ y : GPlan par, (gold par).feasible input y ∧
      (∀ᵐ v ∂law, ∀ j l, y.allocation j l v = policy.allocation j l v) := by
  refine strictGap law sample accepts (fun _ _ => rfl) 0 0 true ?_ ?_ ?_ ?_
  · intro j v s hs hs1
    exact silent hs1.le
  · intro j l v s hs hs1
    change service v s = 0
    simp [service,silent hs1.le,Nat.floor_eq_zero.mpr hs1]
  · have hv : ∀ᵐ v ∂law, v = false := by simp [law,ae_dirac_eq]
    exact hv.mono (fun v e => by
      change service v 1 = 0
      rw [e]
      exact silent le_rfl)
  · change half 1 < service true 1
    simp [service,silent le_rfl]

/-- No change of the submitted-domain predicate or cost comparison is
    involved. This is the unmodified pointwise decision graph. -/
theorem publicGap : ¬ PlanGraph.Equivalent (gold par) (submitted par) := by
  refine PlanGraph.candOnly input policy accepts witness.1 ?_
  rintro ⟨y,hy,e,_⟩
  change y = policy at e
  subst y
  exact witness.2 ⟨policy,hy,Filter.eventually_of_forall (fun _ _ _ => rfl)⟩
end
end Slots.Counter
#print axioms Slots.Counter.accepts
#print axioms Slots.Counter.witness
#print axioms Slots.Counter.publicGap

namespace Slots.Law
open MeasureTheory Slots.Physical
noncomputable section
open Classical
variable {p : GParam} {Ξ : Type}

/-- The entire random vector, not just individual marginals. -/
abbrev Bundle (p : GParam) (Ξ : Type) :=
  (Fin p.nClass → ℝ → ℕ) × (Fin p.nClass → Fin p.nServer → ℝ → ℕ) × Ξ

def bundle (a : Data p Ξ) (v : p.Omega) : Bundle p Ξ :=
  (fun j => a.arrivals j v, fun j l => a.potential j l v, a.seed v)

/-- On one null sample path replace service clocks with unit-spaced
    events. There is no change to arrival paths or initial information. -/
def endpoint (a : Data p Ξ) (w : p.Omega) : Data p Ξ :=
  {a with potential := fun j l v t => if v = w then ⌊t⌋₊ else a.potential j l v t}

variable [MeasurableSpace p.Omega] [MeasurableSpace Ξ]
  (μ : Measure p.Omega) [IsProbabilityMeasure μ]

theorem paths (a : Data p Ξ) (w : p.Omega) (hn : ∀ᵐ v ∂μ, v ≠ w) :
    bundle (endpoint a w) =ᵐ[μ] bundle a := by
  apply hn.mono
  intro v hv
  simp [bundle,endpoint,hv]

/-- This also preserves joint distributions of arbitrary measurable
    readouts, e.g. the full sequence of renewal intervals of every
    activity together with the shared randomisation. -/
theorem joint (a : Data p Ξ) (w : p.Omega) (hn : ∀ᵐ v ∂μ, v ≠ w)
    {Y : Type} [MeasurableSpace Y] (F : Bundle p Ξ → Y) :
    Measure.map (fun v => F (bundle (endpoint a w) v)) μ =
    Measure.map (fun v => F (bundle a v)) μ :=
  Measure.map_congr ((paths μ a w hn).mono (fun _ h => congrArg F h))

theorem costs (a : Data p Ξ) (w : p.Omega) (hn : ∀ᵐ v ∂μ, v ≠ w) (x : GPlan p) :
    (submitted p).value (strict μ (endpoint a w)) x = (submitted p).value (strict μ a) x := by
  apply mean μ
  apply hn.mono
  intro v hv
  simp only [strict,decode,endpoint,if_neg hv]

/-- A strict submitted policy remains adapted in the augmented
    observation filtration. The model then has a pointwise feasible
    version, with identical cost and almost surely identical controls. -/
theorem completed (a : Data p Ξ) (hd : (gold p).accepts (strict μ a)) (x : GPlan p)
    (hx : (submitted p).feasible (strict μ a) x) :
    ∃ y : GPlan p, (gold p).feasible (decode μ a) y ∧
      (∀ᵐ v ∂μ, ∀ j l, y.allocation j l v = x.allocation j l v) ∧
      (gold p).value (decode μ a) y = (submitted p).value (strict μ a) x := by
  have h : (submitted p).feasible (decode μ a) x := by
    refine ⟨hx.1,hx.2.1,?_⟩
    intro j l t ht
    obtain ⟨F,hF,e⟩ := hx.2.2 j l t ht
    exact ⟨F,hF,Filter.eventually_of_forall e⟩
  obtain ⟨ok,cost⟩ := back (decode μ a) (derived μ a) hd x h
  refine ⟨_,ok,?_,cost⟩
  exact ((event _ (derived μ a) x _).mp h.1).mono (fun v hv j l => by simp [version,hv])

/-- Apply the strict-history theorem after a change of version. The
    simultaneous full-process law is unchanged. The cutoff plan remains
    admissible in the submission, but has no almost surely equal strict
    representative under the reference. -/
theorem boundary (a : Data p Ξ) (hd : (gold p).accepts (strict μ a))
    (seed : ∀ v v', a.seed v = a.seed v')
    (i : Fin p.nClass) (k : Fin p.nServer) (w : p.Omega) (hn : ∀ᵐ v ∂μ, v ≠ w)
    (firstA : ∀ j v s, 0 ≤ s → s ≤ 1 → a.arrivals j v s = 0)
    (firstS : ∀ j l v s, 0 ≤ s → s ≤ 1 → a.potential j l v s = 0) :
    (gold p).accepts (strict μ (endpoint a w)) ∧
    (submitted p).feasible (strict μ (endpoint a w)) (cutoff i k) ∧
    ¬ ∃ y : GPlan p, (gold p).feasible (strict μ (endpoint a w)) y ∧
      (∀ᵐ v ∂μ, ∀ j l, y.allocation j l v = (cutoff i k).allocation j l v) := by
  have hs (j l v s) (h₁ : 0 ≤ s) (h₂ : s < 1) :
      (endpoint a w).potential j l v s = 0 := by
    simp [endpoint,Nat.floor_eq_zero.mpr h₂,firstS j l v s h₁ h₂.le]
  have hd' : (gold p).accepts (strict μ (endpoint a w)) := by
    refine ⟨hd.1,fun j => ⟨(hd.2 j).1,fun v => ⟨((hd.2 j).2 v).1,?_⟩⟩⟩
    intro l
    exact congrArg (fun n : ℕ => (n : ℤ)) (hs j l v 0 le_rfl zero_lt_one)
  refine ⟨hd',strictGap μ (endpoint a w) hd' seed i k w
    (fun j v s ht ht1 => firstA j v s ht ht1.le) hs ?_ ?_⟩
  · exact hn.mono (fun v hv => by simp [endpoint,hv,firstS i k v 1 zero_le_one le_rfl])
  · simp [endpoint,firstA i w 1 zero_le_one le_rfl]

/-- In contrast the unmodified strict system permits this very same
    policy on every path. An almost sure witness from the augmented
    system supplies the rate function. The action is deterministic,
    so these rate and clock bounds apply at every sample point. -/
theorem baseline (a : Data p Ξ) (hd : (gold p).accepts (strict μ a))
    (seed : ∀ v v', a.seed v = a.seed v')
    (i : Fin p.nClass) (k : Fin p.nServer) (w : p.Omega) (hn : ∀ᵐ v ∂μ, v ≠ w)
    (firstA : ∀ j v s, 0 ≤ s → s ≤ 1 → a.arrivals j v s = 0)
    (firstS : ∀ j l v s, 0 ≤ s → s ≤ 1 → a.potential j l v s = 0) :
    (gold p).feasible (strict μ a) (cutoff i k) := by
  obtain ⟨hd',hs,_⟩ := boundary μ a hd seed i k w hn firstA firstS
  obtain ⟨y,hy,he,_⟩ := completed μ (endpoint a w) hd' _ hs
  obtain ⟨v,hv⟩ := he.exists
  obtain ⟨c,⟨r,hr⟩,m,_,_⟩ := hy
  refine ⟨?_,⟨fun j l _ => r j l v,?_⟩,?_,?_,?_⟩
  · intro z j l
    have b := c v j l
    rw [hv j l] at b
    exact b
  · intro z l t ht
    obtain ⟨cap,h⟩ := hr v l t ht
    refine ⟨cap,?_⟩
    intro j
    have b := h j
    rw [hv j l] at b
    exact b
  · intro z l
    have b := m v l
    simp only [hv] at b
    exact b
  · intro z j
    have d (l : Fin p.nServer) (t : ℝ) (ht : 0 ≤ t) :
        (strict μ a).potential j l z ((cutoff i k).allocation j l z t) = 0 := by
      have h : 0 ≤ (cutoff i k).allocation j l z t ∧ (cutoff i k).allocation j l z t ≤ 1 := by
        dsimp [cutoff]
        split
        · exact ⟨le_min ht zero_le_one,min_le_right _ _⟩
        · exact ⟨le_rfl,zero_le_one⟩
      exact congrArg (fun n : ℕ => (n : ℤ)) (firstS j l z _ h.1 h.2)
    constructor
    · simp [fun l => d l 0 le_rfl,((hd.2 j).2 z).1]
    · intro t ht
      simpa only [fun l => d l t ht,Finset.sum_const_zero,sub_zero]
        using (derived μ a).count j z t ht
  · intro j l t ht
    exact ⟨fun _ => (cutoff i k).allocation j l v t,measurable_const,fun _ => rfl⟩
end
end Slots.Law
#print axioms Slots.Law.paths
#print axioms Slots.Law.joint
#print axioms Slots.Law.costs
#print axioms Slots.Law.completed
#print axioms Slots.Law.boundary
#print axioms Slots.Law.baseline

/-- Strict history and pointwise admissibility as in the pinned reference. -/
theorem effective : ¬ PlanGraph.Equivalent (gold Slots.Counter.par) (submitted Slots.Counter.par) := by
  exact Slots.Counter.publicGap
end
#print axioms effective
#print axioms completedLaws
#print axioms Slots.rawGap
#print axioms Slots.cutoffGap
