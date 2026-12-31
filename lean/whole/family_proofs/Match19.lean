import Parameterized
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2600

variable {p : GParam} (d : GInput p)
variable (draw : J p → Nat → p.Sample → ℝ)
variable (tail : J p → ℝ → ℝ)
variable (poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop)
variable (iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop)
variable (indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop)
variable (event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop)

-- Neither the observation pair nor the optimized feasible rows evaluate
-- the tail. Admissibility of that tail remains a separate input check.
theorem pairTailInvariant (other : J p → ℝ → ℝ) (y : GPlan p) (v : GValue p) :
    submittedPairs p d draw tail poisson iid indep event y v ↔
    submittedPairs p d draw other poisson iid indep event y v := Iff.rfl

theorem activeInfimum (f : ℝ → Nat) (T : ℝ) (k : Nat)
    (pos : 0 ≤ T) (active : k < f T) :
    sInf {t : ℝ | (0 ≤ t ∧ t ≤ T) ∧ k < f t} =
    sInf {t : ℝ | 0 ≤ t ∧ k < f t} := by
  have cut : T ∈ {t : ℝ | (0 ≤ t ∧ t ≤ T) ∧ k < f t} := ⟨⟨pos,le_rfl⟩,active⟩
  have wide : T ∈ {t : ℝ | 0 ≤ t ∧ k < f t} := ⟨pos,active⟩
  have bounded : BddBelow {t : ℝ | (0 ≤ t ∧ t ≤ T) ∧ k < f t} :=
    ⟨0, fun _ h => h.1.1⟩
  apply le_antisymm
  · apply le_csInf ⟨T,wide⟩
    intro t ht
    rcases le_total t T with earlier | later
    · exact csInf_le bounded ⟨⟨ht.1,earlier⟩,ht.2⟩
    · exact le_trans (csInf_le bounded cut) later
  · apply le_csInf ⟨T,cut⟩
    intro t ht
    exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨ht.1.1,ht.2⟩

def arrivals (j : J p) (w : p.Sample) (t : ℝ) : Nat :=
  d.counts (.inr j) w (∫ u in Set.Ioc 0 t, d.riderRate j u ∂volume)
def hit (j : J p) (w : p.Sample) (k : Nat) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ k < arrivals d j w t}
def limited (j : J p) (w : p.Sample) (k : Nat) : ℝ :=
  sInf {t : ℝ | (0 ≤ t ∧ t ≤ d.horizon) ∧ k < arrivals d j w t}
def acceptsRide (i : I p) (j : J p) (w : p.Sample) (k : Nat) (t : ℝ) : Prop :=
  ∃ m, d.boundary m ≤ t ∧ t < d.boundary (m+1) ∧ d.travel i j m ≤ d.patience j k w m
def matchCount (y : GPlan p) (i : I p) (j : J p) (w : p.Sample) : Nat :=
  ∑ k ∈ Finset.range (arrivals d j w d.horizon),
   (if acceptsRide d i j w k (hit d j w k) ∧ y.recommendation j k w = some i then 1 else 0)
def realized (y : GPlan p) : GValue p := fun w =>
  ∑ i, ∑ j, d.weight i j * (matchCount d y i j w : ℝ)

theorem submittedValue (ok : (WholeReference.model p).accepts d)
    {y : GPlan p} {v : GValue p}
    (sub : submittedPairs p d draw tail poisson iid indep event y v) : v = realized d y := by
  rcases sub with ⟨x,rows,rfl,rfl⟩
  have t0 : 0 ≤ d.horizon := le_of_lt ok.1
  funext w
  unfold modelValue realized
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun n : Nat => d.weight i j * (n:ℝ))
  have form := rows.2.2.2.2.1 i j w d.horizon ⟨t0,le_rfl⟩
  change x.2.2.1 i j w d.horizon =
    ∑ k ∈ Finset.range (arrivals d j w d.horizon),
      (if x.1.recommendation j k w = some i ∧ acceptsRide d i j w k (limited d j w k)
      then (1:Nat) else 0) at form
  refine form.trans ?_
  unfold matchCount
  apply Finset.sum_congr rfl
  intro k hk
  have tm : limited d j w k = hit d j w k :=
    activeInfimum (arrivals d j w) d.horizon k t0 (Finset.mem_range.mp hk)
  change (if x.1.recommendation j k w = some i ∧ acceptsRide d i j w k (limited d j w k)
      then (1:Nat) else 0) = (if acceptsRide d i j w k (hit d j w k) ∧
      x.1.recommendation j k w = some i then (1:Nat) else 0)
  rw [tm]
  by_cases h : x.1.recommendation j k w = some i <;> simp [h]

theorem publicValue (ok : (WholeReference.model p).accepts d)
    (x : Run p) (feas : (WholeReference.model p).feasible d x) :
    (WholeReference.model p).value d x = realized d x.policy := by
  have t0 : 0 ≤ d.horizon := le_of_lt ok.1
  funext w
  change (∑ i, ∑ j, d.weight i j * (x.matched i j w d.horizon : ℝ)) = _
  unfold realized
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun n : Nat => d.weight i j * (n:ℝ))
  have eq := (feas.1.2.2 i j w d.horizon t0 le_rfl).2
  unfold matchCount hit arrivals
  rw [Real.volume_eq_stieltjes_id]
  exact eq


/-- Once both sides admit the same policy, their values agree as functions
    of the complete sample, before taking any expectations. -/
theorem commonPolicy (ok : (WholeReference.model p).accepts d)
    {y : GPlan p} {v : GValue p}
    (sub : submittedPairs p d draw tail poisson iid indep event y v)
    (x : Run p) (feas : (WholeReference.model p).feasible d x) (hy : x.policy = y) :
    (WholeReference.model p).value d x = v := by
  rw [publicValue d ok x feas,hy]
  exact (submittedValue d draw tail poisson iid indep event ok sub).symm

theorem reduceToPolicies (ok : (WholeReference.model p).accepts d) :
    samePairs p d draw tail poisson iid indep event ↔
      ∀ y : GPlan p, (∃ v, submittedPairs p d draw tail poisson iid indep event y v) ↔
      ∃ x : Run p, (WholeReference.model p).feasible d x ∧ x.policy = y := by
  constructor
  · intro eq y
    constructor
    · rintro ⟨v,sub⟩
      obtain ⟨x,h,hy,_⟩ := ((eq ok).2 y v).mp sub
      exact ⟨x,h,hy⟩
    · rintro ⟨x,h,hy⟩
      exact ⟨_, ((eq ok).2 y _).mpr ⟨x,h,hy,rfl⟩⟩
  · intro policies _
    refine ⟨rfl,?_⟩
    intro y v
    constructor
    · intro sub
      obtain ⟨x,h,hy⟩ := (policies y).mp ⟨v,sub⟩
      exact ⟨x,h,hy,commonPolicy d draw tail poisson iid indep event ok sub x h hy⟩
    · rintro ⟨x,h,hy,hv⟩
      obtain ⟨z,sub⟩ := (policies y).mpr ⟨x,h,hy⟩
      have zv : z = v :=
        (commonPolicy d draw tail poisson iid indep event ok sub x h hy).symm.trans hv
      exact zv ▸ sub

end
end Matching19
#print axioms Matching19.pairTailInvariant
#print axioms Matching19.activeInfimum
#print axioms Matching19.submittedValue
#print axioms Matching19.publicValue
#print axioms Matching19.commonPolicy
#print axioms Matching19.reduceToPolicies

namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2600

abbrev Record (p : GParam) :=
  GPlan p × (I p → p.Sample → ℝ → Nat) × (I p → J p → p.Sample → ℝ → Nat) × (I p → p.Sample → ℝ → Nat)

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}

theorem sameCounts (rows : feasibleRows p d draw tail poisson iid indep event x)
    (feas : (WholeReference.model p).feasible d z) (same : z.policy = x.1)
    (i : I p) (j : J p) (w : p.Sample) {t : ℝ} (h : 0 ≤ t ∧ t ≤ d.horizon) :
    x.2.2.1 i j w t = z.matched i j w t := by
  have form := rows.2.2.2.2.1 i j w t h
  change x.2.2.1 i j w t =
    ∑ k ∈ Finset.range (arrivals d j w t),
      (if x.1.recommendation j k w = some i ∧ acceptsRide d i j w k (limited d j w k)
      then (1:Nat) else 0) at form
  have official : z.matched i j w t =
      ∑ k ∈ Finset.range (arrivals d j w t),
        (if acceptsRide d i j w k (hit d j w k) ∧ z.policy.recommendation j k w = some i
        then (1:Nat) else 0) := by
    unfold hit arrivals
    rw [Real.volume_eq_stieltjes_id]
    exact (feas.1.2.2 i j w t h.1 h.2).2
  rw [form,official,same]
  apply Finset.sum_congr rfl
  intro k hk
  have active : k < arrivals d j w d.horizon :=
    ((rows.2.2.2.1 j k w t h).mp (Finset.mem_range.mp hk)).1
  have tm : limited d j w k = hit d j w k :=
    activeInfimum (arrivals d j w) d.horizon k (le_trans h.1 h.2) active
  rw [tm]
  by_cases g : x.1.recommendation j k w = some i <;> simp [g]

def exits (d : GInput p) (z : Run p) (i : I p) (w : p.Sample) (t : ℝ) : Nat :=
  d.counts (.inl (i,true)) w
    (∫ s in Set.Ioc 0 t, d.exitRate i s * (z.pool i w s : ℝ) ∂volume)

theorem sameAggregate (rows : feasibleRows p d draw tail poisson iid indep event x)
    (feas : (WholeReference.model p).feasible d z) (same : z.policy = x.1)
    (i : I p) (w : p.Sample) {t : ℝ} (h : 0 ≤ t ∧ t ≤ d.horizon) :
    x.2.1 i w t + x.2.2.2 i w t = z.pool i w t + exits d z i w t := by
  have official : z.pool i w t + exits d z i w t + (∑ j, z.matched i j w t) =
      d.initial w i + d.counts (.inl (i,false)) w
      (∫ s in Set.Ioc 0 t, d.driverRate i s ∂volume) := by
    unfold exits
    rw [Real.volume_eq_stieltjes_id]
    exact (feas.1.2.1 i w t h.1 h.2).2
  have counts : (∑ j, x.2.2.1 i j w t) = ∑ j, z.matched i j w t :=
    Finset.sum_congr rfl (fun j _ => sameCounts rows feas same i j w h)
  apply Nat.add_right_cancel (m := ∑ j, z.matched i j w t)
  rw [official,← counts,Nat.add_right_comm]
  exact rows.2.2.1 i w t h
end
end Matching19
#print axioms Matching19.sameCounts
#print axioms Matching19.sameAggregate

namespace Matching19
open WholeReference MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

def loss (rate : ℝ → ℝ) (counts : ℝ → Nat) (pool : ℝ → Nat) (t : ℝ) :=
  counts (∫ u in Set.Ioc 0 t, rate u * (pool u : ℝ))

theorem uniqueStock {T : ℝ} {rate : ℝ → ℝ} {counts : ℝ → Nat}
    (pos : ∀ t, 0 ≤ t → 0 ≤ rate t)
    (inc : ∀ s t, 0 ≤ s → s ≤ t → counts s ≤ counts t)
    {x y : ℝ → Nat}
    (ix : Integrable (fun s => rate s * (x s : ℝ)) (volume.restrict (Set.Ioc 0 T)))
    (iy : Integrable (fun s => rate s * (y s : ℝ)) (volume.restrict (Set.Ioc 0 T)))
    (balance : ∀ s, 0 ≤ s → s ≤ T →
      x s + loss rate counts x s = y s + loss rate counts y s)
    (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ T) : x t = y t := by
  let A := loss rate counts x
  let B := loss rate counts y
  have nonneg : ∀ (u : ℝ → Nat) (s : ℝ), ∀ᵐ r ∂volume.restrict (Set.Ioc 0 s),
      0 ≤ rate r * (u r : ℝ) := by
    intro u s
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 s))] with r hr
    exact mul_nonneg (pos r hr.1.le) (Nat.cast_nonneg _)
  have mono : ∀ u v : ℝ → Nat,
      Integrable (fun s => rate s * (u s : ℝ)) (volume.restrict (Set.Ioc 0 T)) →
      Integrable (fun s => rate s * (v s : ℝ)) (volume.restrict (Set.Ioc 0 T)) →
      ∀ t, t ≤ T → (∀ r, 0 ≤ r → r ≤ t → u r ≤ v r) →
      loss rate counts u t ≤ loss rate counts v t := by
    intro u v iu iv b hb pool
    apply inc _ _ (integral_nonneg_of_ae (nonneg u b))
    have sub := Measure.restrict_mono (Set.Ioc_subset_Ioc_right hb : Set.Ioc (0:ℝ) b ⊆ Set.Ioc (0:ℝ) T) (le_refl volume)
    apply integral_mono_ae (iu.mono_measure sub) (iv.mono_measure sub)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 b))] with r hr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pool r hr.1.le hr.2)) (pos r hr.1.le)
  have am : ∀ r b, r ≤ b → b ≤ T → A r ≤ A b := by
    intro r b hr hb
    apply inc _ _ (integral_nonneg_of_ae (nonneg x r))
    exact integral_mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) (le_refl volume))
      (nonneg x b) (ix.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hb) (le_refl volume)))
  have bm : ∀ r b, r ≤ b → b ≤ T → B r ≤ B b := by
    intro r b hr hb
    apply inc _ _ (integral_nonneg_of_ae (nonneg y r))
    exact integral_mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) (le_refl volume))
      (nonneg y b) (iy.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hb) (le_refl volume)))
  suffices all : ∀ n : Nat, ∀ b, 0 ≤ b → b ≤ T → A b + B b = n → x b = y b from
    all _ t h0 ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb bt total
    have bb : x b + A b = y b + B b := balance b hb bt
    have prior : ∀ r, 0 ≤ r → r ≤ b → x r ≠ y r → A r = A b ∧ B r = B b := by
      intro r hr rb neq
      have a := am r b rb bt
      have c := bm r b rb bt
      have bad : ¬ A r + B r < n := fun h => neq (ih _ h r hr (le_trans rb bt) rfl)
      omega
    by_contra neq
    rcases lt_or_gt_of_ne neq with h | h
    · have le : A b ≤ B b := by
        apply mono x y ix iy b bt
        intro r hr rb
        have br : x r + A r = y r + B r := balance r hr (le_trans rb bt)
        by_cases eq : x r = y r
        · exact eq.le
        obtain ⟨a,c⟩ := prior r hr rb eq
        omega
      omega
    · have le : B b ≤ A b := by
        apply mono y x iy ix b bt
        intro r hr rb
        have br : x r + A r = y r + B r := balance r hr (le_trans rb bt)
        by_cases eq : x r = y r
        · exact eq.ge
        obtain ⟨a,c⟩ := prior r hr rb eq
        omega
      omega

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}

theorem commonStock (ok : (WholeReference.model p).accepts d)
    (rows : feasibleRows p d draw tail poisson iid indep event x)
    (feas : (WholeReference.model p).feasible d z) (same : z.policy = x.1)
    (i : I p) (w : p.Sample) {t : ℝ} (h : 0 ≤ t ∧ t ≤ d.horizon) :
    x.2.1 i w t = z.pool i w t ∧ x.2.2.2 i w t = exits d z i w t := by
  have ht := le_trans h.1 h.2
  have pos : ∀ u, 0 ≤ u → 0 ≤ d.exitRate i u := (ok.2.2.2.2.1 i).2.1
  have inc := (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inl (i,true)) w).2.1
  have ix := (rows.2.1 i w d.horizon ⟨ht,le_rfl⟩).1
  have iy := (feas.1.1 i w).2
  rw [← Real.volume_eq_stieltjes_id] at iy
  have split : ∀ s, 0 ≤ s → s ≤ d.horizon →
      x.2.1 i w s + loss (d.exitRate i) (d.counts (.inl (i,true)) w) (x.2.1 i w) s =
      z.pool i w s + loss (d.exitRate i) (d.counts (.inl (i,true)) w) (z.pool i w) s := by
    intro s ha hb
    have eq := sameAggregate rows feas same i w ⟨ha,hb⟩
    rw [(rows.2.1 i w s ⟨ha,hb⟩).2] at eq
    exact eq
  have eq := uniqueStock pos inc ix iy split t h.1 h.2
  have ag := sameAggregate rows feas same i w h
  rw [eq] at ag
  exact ⟨eq,Nat.add_left_cancel ag⟩

end
end Matching19
#print axioms Matching19.uniqueStock
#print axioms Matching19.commonStock

namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


abbrev InHorizon (d : GInput p) (t : ℝ) := 0 ≤ t ∧ t ≤ d.horizon

def calendar (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 t, r s

theorem calendarMono {r : ℝ → ℝ} {T : ℝ}
    (pos : ∀ s, 0 ≤ s → 0 ≤ r s)
    (int : Integrable r (volume.restrict (Set.Ioc 0 T)))
    {s t : ℝ} (st : s ≤ t) (ht : t ≤ T) :
    calendar r s ≤ calendar r t := by
  apply integral_mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right st) (le_refl volume))
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 t))] with u hu
    exact pos u hu.1.le
  · exact int.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) (le_refl volume))

theorem calendarNonneg {r : ℝ → ℝ} (pos : ∀ s, 0 ≤ s → 0 ≤ r s)
    (t : ℝ) : 0 ≤ calendar r t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 t))] with u hu
  exact pos u hu.1.le

theorem countMono (ok : (WholeReference.model p).accepts d)
    (s : Source p) (w : p.Sample) {r : ℝ → ℝ}
    (pos : ∀ u, 0 ≤ u → 0 ≤ r u)
    (int : Integrable r (volume.restrict (Set.Ioc 0 d.horizon)))
    {a b : ℝ} (ab : a ≤ b) (hb : b ≤ d.horizon) :
    d.counts s w (calendar r a) ≤ d.counts s w (calendar r b) :=
  (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 s w).2.1 _ _ (calendarNonneg pos _)
    (calendarMono pos int ab hb)

theorem riderInt (ok : (WholeReference.model p).accepts d)
    (j : J p) : Integrable (d.riderRate j) (volume.restrict (Set.Ioc 0 d.horizon)) := by
  rw [Real.volume_eq_stieltjes_id]
  exact (ok.2.2.2.2.2.1 j).2

theorem riderMono (ok : (WholeReference.model p).accepts d)
    (j : J p) (w : p.Sample) {s t : ℝ} (st : s ≤ t) (ht : t ≤ d.horizon) :
    arrivals d j w s ≤ arrivals d j w t :=
  countMono ok (.inr j) w (ok.2.2.2.2.2.1 j).1 (riderInt ok j) st ht

theorem arrivalAt (ok : (WholeReference.model p).accepts d)
    (j : J p) (k : Nat) (w : p.Sample) (t : ℝ) (ht : InHorizon d t) :
    k < arrivals d j w t ↔ k < arrivals d j w d.horizon ∧ limited d j w k ≤ t := by
  let S := {u : ℝ | InHorizon d u ∧ k < arrivals d j w u}
  have bdd : BddBelow S := ⟨0,fun _ h => h.1.1⟩
  constructor
  · intro arrived
    exact ⟨lt_of_lt_of_le arrived (riderMono ok j w ht.2 le_rfl),
        csInf_le bdd ⟨ht,arrived⟩⟩
  · rintro ⟨active,hit⟩
    have nonempty : S.Nonempty := ⟨d.horizon,⟨ok.1.le,le_rfl⟩,active⟩
    let f := calendar (d.riderRate j)
    have cts : ContinuousOn f (Set.Icc 0 d.horizon) :=
      intervalIntegral.continuousOn_primitive (integrableOn_Icc_iff_integrableOn_Ioc.mpr (riderInt ok j))
    have right := (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr j) w).2.2.1
    obtain ⟨r,hr,flat⟩ := right (f t) (calendarNonneg (ok.2.2.2.2.2.1 j).1 t)
    obtain ⟨δ,hδ,cont⟩ := Metric.continuousWithinAt_iff.mp (cts t ht) r hr
    have bound : sInf S < t + δ := lt_of_le_of_lt hit (lt_add_of_pos_right _ hδ)
    obtain ⟨u,hu,dist⟩ := exists_lt_of_csInf_lt nonempty bound
    rcases le_total u t with small | large
    · exact lt_of_lt_of_le hu.2 (riderMono ok j w small ht.2)
    · have clos : Dist.dist u t < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr large)]
        exact sub_lt_iff_lt_add'.mpr dist
      have c := cont hu.1 clos
      have rising : f t ≤ f u := calendarMono (ok.2.2.2.2.2.1 j).1 (riderInt ok j) large hu.1.2
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr rising)] at c
      have eq : arrivals d j w u = arrivals d j w t := flat (f u) rising (sub_lt_iff_lt_add'.mp c)
      exact lt_of_lt_of_eq hu.2 eq

end
end Matching19
#print axioms Matching19.calendarMono
#print axioms Matching19.calendarNonneg
#print axioms Matching19.countMono
#print axioms Matching19.riderInt
#print axioms Matching19.riderMono
#print axioms Matching19.arrivalAt


namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


-- Algebraic projection: this erases precisely the last (information)
-- constraint for a proof of dynamical compatibility. It is never a
-- submission or choice of a law, and is not used to declare samePairs.
def stateRows (d : GInput p) (a : Record p) : Prop :=
  feasibleRows p d (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ => False)
    (fun _ _ => False) (fun _ _ => False) (fun _ _ => True) a

def project (d : GInput p) (a : Run p) : Record p :=
  (a.policy,a.pool,a.matched,exits d a)

def supply (d : GInput p) (i : I p) (w : p.Sample) (t : ℝ) :=
  d.initial w i + d.counts (.inl (i,false)) w (calendar (d.driverRate i) t)

def accepted (d : GInput p) (policy : GPlan p) (i : I p) (j : J p)
    (w : p.Sample) (t : ℝ) : Nat :=
  ∑ k ∈ Finset.range (arrivals d j w t),
    (if acceptsRide d i j w k (hit d j w k) ∧ policy.recommendation j k w = some i
      then 1 else 0)

theorem submittedMechanics (rows : feasibleRows p d draw tail poisson iid indep event x) :
    stateRows d x :=
  ⟨rows.1,rows.2.1,rows.2.2.1,rows.2.2.2.1,rows.2.2.2.2.1,rows.2.2.2.2.2.1,
   rows.2.2.2.2.2.2.1,rows.2.2.2.2.2.2.2.1,fun _ _ _ => trivial⟩

theorem counted (ok : (WholeReference.model p).accepts d)
    (y : GPlan p) (i : I p) (j : J p) (w : p.Sample) (t : ℝ) (h : InHorizon d t) :
    accepted d y i j w t = ∑ k ∈ Finset.range (arrivals d j w t),
      (if y.recommendation j k w = some i ∧ acceptsRide d i j w k (limited d j w k)
      then (1:Nat) else 0) := by
  unfold accepted
  apply Finset.sum_congr rfl
  intro k hk
  have active : k < arrivals d j w d.horizon :=
    ((arrivalAt ok j k w t h).mp (Finset.mem_range.mp hk)).1
  have tm : limited d j w k = hit d j w k :=
    activeInfimum (arrivals d j w) d.horizon k ok.1.le active
  rw [tm]
  by_cases g : y.recommendation j k w = some i <;> simp [g]

theorem hitBounds (ok : (WholeReference.model p).accepts d)
    {j : J p} {w : p.Sample} {k : Nat} (active : k < arrivals d j w d.horizon) :
    0 < hit d j w k ∧ hit d j w k ≤ d.horizon := by
  have tm : limited d j w k = hit d j w k :=
    activeInfimum (arrivals d j w) d.horizon k ok.1.le active
  have noArrival : arrivals d j w 0 = 0 := by
    unfold arrivals
    simp only [Set.Ioc_self,Measure.restrict_empty,integral_zero_measure]
    exact (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr j) w).1
  constructor
  · by_contra! early
    have h := (arrivalAt ok j k w 0 ⟨le_rfl,ok.1.le⟩).mpr ⟨active,tm.le.trans early⟩
    rw [noArrival] at h
    exact Nat.not_lt_zero _ h
  · exact tm.ge.trans (((arrivalAt ok j k w d.horizon ⟨ok.1.le,le_rfl⟩).mp active).2)

theorem publicMatching (feas : (WholeReference.model p).feasible d z)
    (i : I p) (j : J p) (w : p.Sample) {t : ℝ} (h : InHorizon d t) :
    z.matched i j w t = accepted d z.policy i j w t := by
  unfold accepted hit arrivals
  rw [Real.volume_eq_stieltjes_id]
  exact (feas.1.2.2 i j w t h.1 h.2).2

theorem publicToDraft (ok : (WholeReference.model p).accepts d)
    (feas : (WholeReference.model p).feasible d z) : stateRows d (project d z) := by
  refine ⟨?_,?_,?_,arrivalAt ok,?_,?_,?_,?_,fun _ _ _ => trivial⟩
  · intro i w
    refine ⟨(feas.1.1 i w).1,?_,?_⟩
    · change exits d z i w 0 = 0
      simp only [exits,Set.Ioc_self,Measure.restrict_empty,integral_zero_measure]
      exact (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inl (i,true)) w).1
    · intro j
      change z.matched i j w 0 = 0
      have h : arrivals d j w 0 = 0 := by
        simp only [arrivals,Set.Ioc_self,Measure.restrict_empty,integral_zero_measure]
        exact (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr j) w).1
      rw [publicMatching feas i j w (t:=0) ⟨le_rfl,ok.1.le⟩]
      simp [accepted,h]
  · intro i w t ht
    refine ⟨?_,rfl⟩
    rw [Real.volume_eq_stieltjes_id]
    exact (feas.1.1 i w).2.mono_measure (Measure.restrict_mono
      (Set.Ioc_subset_Ioc_right ht.2) (le_refl _))
  · intro i w t h
    change z.pool i w t + (∑ j, z.matched i j w t) + exits d z i w t = supply d i w t
    unfold supply calendar exits
    rw [Nat.add_right_comm,Real.volume_eq_stieltjes_id]
    exact (feas.1.2.1 i w t h.1 h.2).2
  · intro i j w t h
    exact (publicMatching feas i j w h).trans (counted ok z.policy i j w t h)
  · intro i j w a b h
    change z.matched i j w a ≤ z.matched i j w b
    rw [publicMatching feas i j w h.1,publicMatching feas i j w h.2.1]
    unfold accepted
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (riderMono ok j w h.2.2 h.2.1.2))
  · intro i j k w h
    have active : k < arrivals d j w d.horizon := h.1
    obtain ⟨pos,bnd⟩ := hitBounds ok active
    have elig : k < arrivals d j w d.horizon → ∀ a, z.poolBefore a w (hit d j w k) = 0 →
        z.policy.recommendation j k w ≠ some a := by
      unfold hit arrivals
      rw [Real.volume_eq_stieltjes_id]
      exact ((feas.2 j k).2 w).2
    have live : 0 < z.poolBefore i w (hit d j w k) :=
      Nat.pos_of_ne_zero (fun hz => elig active i hz h.2)
    obtain ⟨a,ha,lt,flat⟩ := (feas.1.2.1 i w _ pos.le bnd).1.2 pos
    change ∃ r, 0 < r ∧ r ≤ limited d j w k ∧
        ∀ s, limited d j w k - r < s ∧ s < limited d j w k → 0 < z.pool i w s
    rw [show limited d j w k = hit d j w k from activeInfimum _ _ _ ok.1.le active]
    refine ⟨_,sub_pos.mpr lt,sub_le_self _ ha,?_⟩
    intro s hs
    rw [sub_sub_cancel] at hs
    exact (flat s hs.1 hs.2).symm ▸ live
  · intro j k w h
    have noneWhen : arrivals d j w d.horizon ≤ k → z.policy.recommendation j k w = none := by
      unfold arrivals
      rw [Real.volume_eq_stieltjes_id]
      exact ((feas.2 j k).2 w).1
    exact noneWhen (le_of_not_gt h)

end
end Matching19
#print axioms Matching19.submittedMechanics
#print axioms Matching19.counted
#print axioms Matching19.hitBounds
#print axioms Matching19.publicMatching
#print axioms Matching19.publicToDraft


namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


def Before (f : ℝ → Nat) (t : ℝ) (v : Nat) :=
  (t = 0 → v = f 0) ∧ (0 < t → ∃ a : ℝ, 0 ≤ a ∧ a < t ∧ ∀ s, a < s → s < t → f s = v)

def previous (f : ℝ → Nat) (t : ℝ) : Nat :=
  if h : ∃ v, Before f t v then Classical.choose h else 0

theorem previousSpec {f : ℝ → Nat} {t : ℝ} (h : ∃ v, Before f t v) :
    Before f t (previous f t) := by
  rw [previous,dif_pos h]
  exact Classical.choose_spec h

theorem monoSettles {f : ℝ → Nat} {t : ℝ} (ht : 0 < t)
    (mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → f a ≤ f b) :
    ∃ a, 0 ≤ a ∧ a < t ∧ ∀ b, a < b → b < t → f b = f a := by
  let S := f '' Set.Ico 0 t
  have nonempty : S.Nonempty := ⟨f 0,0,⟨le_rfl,ht⟩,rfl⟩
  have bdd : BddAbove S := by
    refine ⟨f t,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact mono a t ha.1 ha.2.le le_rfl
  obtain ⟨a,ha,eq⟩ := Nat.sSup_mem nonempty bdd
  refine ⟨a,ha.1,ha.2,?_⟩
  intro b ab bt
  have pos := ha.1.trans ab.le
  apply le_antisymm
  · rw [eq]
    exact le_csSup bdd ⟨b,⟨pos,bt⟩,rfl⟩
  · exact mono a b ha.1 ab.le bt.le

theorem leftMono {f : ℝ → Nat} {t : ℝ} (ht : 0 ≤ t)
    (mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → f a ≤ f b) :
    Before f t (previous f t) := by
  apply previousSpec
  rcases ht.eq_or_lt with hz | pos
  · exact ⟨f 0,fun _ => rfl,fun h => (ne_of_gt h hz.symm).elim⟩
  obtain ⟨a,ha,lt,flat⟩ := monoSettles pos mono
  exact ⟨f a,fun h => (ne_of_gt pos h).elim,fun _ => ⟨a,ha,lt,flat⟩⟩

theorem leftBalance {f g h : ℝ → Nat} {t : ℝ} (ht : 0 ≤ t)
    (balance : ∀ s, 0 ≤ s → s ≤ t → f s + g s = h s)
    (mg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → g a ≤ g b)
    (mh : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → h a ≤ h b) :
    Before f t (previous f t) := by
  apply previousSpec
  rcases ht.eq_or_lt with hz | pos
  · exact ⟨f 0,fun _ => rfl,fun h => (ne_of_gt h hz.symm).elim⟩
  obtain ⟨a,ha,at',ga⟩ := monoSettles pos mg
  obtain ⟨b,_,bt,hb'⟩ := monoSettles pos mh
  refine ⟨h b - g a,fun h => (ne_of_gt pos h).elim,fun _ =>
    ⟨max a b,le_max_of_le_left ha,max_lt at' bt,?_⟩⟩
  intro s hs st
  have lt1 := lt_of_le_of_lt (le_max_left _ _) hs
  have lt2 := lt_of_le_of_lt (le_max_right _ _) hs
  have bal := balance s (ha.trans lt1.le) st.le
  rw [ga s lt1 st,hb' s lt2 st] at bal
  omega

def restore (x : Record p) : Run p where
  policy := x.1
  pool := x.2.1
  matched := x.2.2.1
  poolBefore i w := previous (x.2.1 i w)
  matchedBefore i j w := previous (x.2.2.1 i j w)

theorem leftMatched (rows : stateRows d x)
    (i : I p) (j : J p) (w : p.Sample) {t : ℝ} (ht : InHorizon d t) :
    Before (x.2.2.1 i j w) t ((restore x).matchedBefore i j w t) := by
  apply leftMono ht.1
  intro a b ha ab bt
  exact rows.2.2.2.2.2.1 i j w a b ⟨⟨ha,ab.trans (bt.trans ht.2)⟩,⟨ha.trans ab,bt.trans ht.2⟩,ab⟩

theorem leftPool (ok : (WholeReference.model p).accepts d) (rows : stateRows d x)
    (i : I p) (w : p.Sample) {t : ℝ} (ht : InHorizon d t) :
    Before (x.2.1 i w) t ((restore x).poolBefore i w t) := by
  apply leftBalance (g := fun b => (∑ j, x.2.2.1 i j w b) + x.2.2.2 i w b)
    (h := supply d i w) ht.1
  · intro s hs st
    rw [← Nat.add_assoc]
    exact rows.2.2.1 i w s ⟨hs,st.trans ht.2⟩
  · intro a b ha ab bt
    have bh := bt.trans ht.2
    have h1 : InHorizon d a := ⟨ha,ab.trans bh⟩
    have h2 : InHorizon d b := ⟨ha.trans ab,bh⟩
    apply Nat.add_le_add
    · exact Finset.sum_le_sum fun j _ => rows.2.2.2.2.2.1 i j w a b ⟨h1,h2,ab⟩
    · rw [(rows.2.1 i w a h1).2,(rows.2.1 i w b h2).2]
      apply countMono ok (.inl (i,true)) w (r := fun s => d.exitRate i s * (x.2.1 i w s : ℝ)) _
        (rows.2.1 i w d.horizon ⟨ok.1.le,le_rfl⟩).1 ab bh
      exact fun s h => mul_nonneg ((ok.2.2.2.2.1 i).2.1 s h) (Nat.cast_nonneg _)
  · intro a b _ ab bt
    unfold supply
    apply Nat.add_le_add_left
    apply countMono ok (.inl (i,false)) w (ok.2.2.2.2.1 i).1.1 _ ab (bt.trans ht.2)
    rw [Real.volume_eq_stieltjes_id]
    exact (ok.2.2.2.2.1 i).1.2
end
end Matching19
#print axioms Matching19.previousSpec
#print axioms Matching19.monoSettles
#print axioms Matching19.leftMono
#print axioms Matching19.leftBalance
#print axioms Matching19.leftMatched
#print axioms Matching19.leftPool


namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


-- Extract the exact type B of a conjunct, not a proof of A → B.
-- This keeps each information clause tied to the originating module
-- without restating its observation function or its sigma-algebra.
def conclusion {A B : Prop} (_ : A → B) : Prop := B

def PublicInfo (d : GInput p) (z : Run p) : Prop :=
  ∀ (j : J p) (k : Nat),
    conclusion (fun h : (WholeReference.model p).feasible d z => (h.2 j k).1)

def DraftInfo (d : GInput p) (draw : J p → Nat → p.Sample → ℝ)
    (event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop) (x : Record p) : Prop :=
  conclusion (fun h : feasibleRows p d draw (fun _ _ => 0) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) event x => h.2.2.2.2.2.2.2.2)

theorem splitDraft :
    feasibleRows p d draw tail poisson iid indep event x ↔ stateRows d x ∧ DraftInfo d draw event x := by
  constructor
  · intro rows
    exact ⟨submittedMechanics rows,rows.2.2.2.2.2.2.2.2⟩
  · rintro ⟨rows,hInfo⟩
    exact ⟨rows.1,rows.2.1,rows.2.2.1,rows.2.2.2.1,rows.2.2.2.2.1,rows.2.2.2.2.2.1,
       rows.2.2.2.2.2.2.1,rows.2.2.2.2.2.2.2.1,hInfo⟩

theorem projectIff (ok : (WholeReference.model p).accepts d)
    (feas : (WholeReference.model p).feasible d z) :
    feasibleRows p d draw tail poisson iid indep event (project d z) ↔
    DraftInfo d draw event (project d z) :=
  splitDraft.trans (and_iff_right (publicToDraft ok feas))

theorem restoreBalance (rows : stateRows d x) (i : I p) (w : p.Sample) {t : ℝ}
    (h : InHorizon d t) :
    (restore x).pool i w t + exits d (restore x) i w t +
      (∑ j, (restore x).matched i j w t) = supply d i w t := by
  have b := rows.2.2.1 i w t h
  rw [Nat.add_right_comm, (rows.2.1 i w t h).2] at b
  exact b

theorem restoreStock (ok : (WholeReference.model p).accepts d)
    (rows : stateRows d x) (j : J p) (k : Nat) (w : p.Sample) :
    (arrivals d j w d.horizon ≤ k → x.1.recommendation j k w = none) ∧
    (k < arrivals d j w d.horizon → ∀ i, (restore x).poolBefore i w (hit d j w k) = 0 →
      x.1.recommendation j k w ≠ some i) := by
  refine ⟨fun h => rows.2.2.2.2.2.2.2.1 j k w (not_lt_of_ge h),?_⟩
  intro active i zero offer
  obtain ⟨pos,hT⟩ := hitBounds ok active
  have tm : limited d j w k = hit d j w k :=
    activeInfimum (arrivals d j w) d.horizon k ok.1.le active
  have r : ∃ δ, 0 < δ ∧ δ ≤ limited d j w k ∧
      ∀ s, limited d j w k - δ < s ∧ s < limited d j w k → 0 < x.2.1 i w s :=
    rows.2.2.2.2.2.2.1 i j k w ⟨active,offer⟩
  rw [tm] at r
  obtain ⟨δ,hd,_,live⟩ := r
  obtain ⟨a,_,ha,flat⟩ := (leftPool ok rows i w (t:=hit d j w k) ⟨pos.le,hT⟩).2 pos
  obtain ⟨s,hs,st⟩ := exists_between (max_lt ha (sub_lt_self _ hd))
  have positive := live s ⟨lt_of_le_of_lt (le_max_right _ _) hs,st⟩
  rw [flat s (lt_of_le_of_lt (le_max_left _ _) hs) st,zero] at positive
  exact (lt_irrefl _ positive)

theorem restoreIff (ok : (WholeReference.model p).accepts d) (rows : stateRows d x) :
    (WholeReference.model p).feasible d (restore x) ↔ PublicInfo d (restore x) := by
  constructor
  · intro feasible j k
    exact (feasible.2 j k).1
  · intro info
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i w
      refine ⟨(rows.1 i w).1,?_⟩
      have integrable := (rows.2.1 i w d.horizon ⟨ok.1.le,le_rfl⟩).1
      rw [Real.volume_eq_stieltjes_id] at integrable
      exact integrable
    · intro i w t a b
      refine ⟨leftPool ok rows i w ⟨a,b⟩,?_⟩
      have eq := restoreBalance rows i w (t:=t) ⟨a,b⟩
      unfold exits supply calendar at eq
      rw [Real.volume_eq_stieltjes_id] at eq
      exact eq
    · intro i j w t a b
      refine ⟨leftMatched rows i j w ⟨a,b⟩,?_⟩
      have eq : x.2.2.1 i j w t = accepted d x.1 i j w t :=
        (rows.2.2.2.2.1 i j w t ⟨a,b⟩).trans (counted ok x.1 i j w t ⟨a,b⟩).symm
      unfold accepted hit arrivals at eq
      rw [Real.volume_eq_stieltjes_id] at eq
      exact eq
    · intro j k
      refine ⟨info j k,?_⟩
      intro w
      have h := restoreStock ok rows j k w
      unfold hit arrivals at h
      rw [Real.volume_eq_stieltjes_id] at h
      exact h

theorem recoverPairs (ok : (WholeReference.model p).accepts d)
    (forward : ∀ y : Record p, stateRows d y → DraftInfo d draw event y → PublicInfo d (restore y))
    (backward : ∀ y : Run p, (WholeReference.model p).feasible d y → DraftInfo d draw event (project d y)) :
    samePairs p d draw tail poisson iid indep event := by
  apply (reduceToPolicies d draw tail poisson iid indep event ok).mpr
  intro y
  constructor
  · rintro ⟨_,a,rows,rfl,_⟩
    obtain ⟨mech,info⟩ := splitDraft.mp rows
    exact ⟨restore a,(restoreIff ok mech).mpr (forward a mech info),rfl⟩
  · rintro ⟨a,feas,rfl⟩
    exact ⟨_,project d a,(projectIff ok feas).mpr (backward a feas),rfl,rfl⟩

end
end Matching19
#print axioms Matching19.splitDraft
#print axioms Matching19.projectIff
#print axioms Matching19.restoreBalance
#print axioms Matching19.restoreStock
#print axioms Matching19.restoreIff
#print axioms Matching19.recoverPairs


namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


theorem draftInfoEq (ok : (WholeReference.model p).accepts d)
    (rows : stateRows d x)
    (feas : (WholeReference.model p).feasible d z) (same : z.policy = x.1) :
    DraftInfo d draw event x ↔ DraftInfo d draw event (project d z) := by
  unfold stateRows at rows
  unfold DraftInfo conclusion
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  apply forall_congr'
  intro a
  apply iff_of_eq
  apply congrArg₂ event
  · funext f
    apply propext
    refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
    apply exists_congr
    intro t
    apply exists_congr
    intro i
    apply and_congr_right
    intro ht
    have pool : ∀ w, x.2.1 i w t = (project d z).2.1 i w t :=
      fun w => (commonStock ok rows feas same i w (t:=t) ht).1
    have gone : ∀ w, x.2.2.2 i w t = (project d z).2.2.2 i w t :=
      fun w => (commonStock ok rows feas same i w (t:=t) ht).2
    have counts : ∀ l w, x.2.2.1 i l w t = (project d z).2.2.1 i l w t :=
      fun l w => sameCounts rows feas same i l w ht
    simp only [pool,gone,counts]
  · rw [show (project d z).1 = x.1 from same]

theorem samePrevious {f g : ℝ → Nat} {t : ℝ} {a b : Nat}
    (ht : 0 ≤ t) (pf : Before f t a) (pg : Before g t b)
    (eq : ∀ s, 0 ≤ s → s ≤ t → f s = g s) : a = b := by
  rcases ht.eq_or_lt with h | h
  · exact (pf.1 h.symm).trans ((eq 0 le_rfl ht).trans (pg.1 h.symm).symm)
  obtain ⟨l,hl,lt,fl⟩ := pf.2 h
  obtain ⟨r,_,rt,gr⟩ := pg.2 h
  obtain ⟨s,hs,st⟩ := exists_between (max_lt lt rt)
  have left := lt_of_le_of_lt (le_max_left _ _) hs
  have right := lt_of_le_of_lt (le_max_right _ _) hs
  exact (fl s left st).symm.trans ((eq s (hl.trans left.le) st.le).trans (gr s right st))

def whenVisible (d : GInput p) (j : J p) (k : Nat) (w : p.Sample) (s : ℝ) : ℝ :=
  let n := fun t : ℝ => d.counts (.inr j) w
    (∫ u in Set.Ioc 0 t, d.riderRate j u ∂StieltjesFunction.id.measure)
  min (if k < n d.horizon then sInf {t : ℝ | 0 ≤ t ∧ k < n t} else d.horizon) (max 0 s)

theorem visibleBound (ok : (WholeReference.model p).accepts d)
    (j : J p) (k : Nat) (w : p.Sample) (s : ℝ) : InHorizon d (whenVisible d j k w s) := by
  unfold whenVisible
  rw [← Real.volume_eq_stieltjes_id]
  change InHorizon d (min (if k < arrivals d j w d.horizon then hit d j w k else d.horizon) (max 0 s))
  split
  · next h =>
      have b := hitBounds ok h
      exact ⟨le_min b.1.le (le_max_left _ _),(min_le_left _ _).trans b.2⟩
  · exact ⟨le_min ok.1.le (le_max_left _ _),min_le_left _ _⟩

theorem commonExit (rows : stateRows d x) (ok : (WholeReference.model p).accepts d)
    (feas : (WholeReference.model p).feasible d z) (same : z.policy = x.1)
    (i : I p) (w : p.Sample) {t : ℝ} (ht : InHorizon d t) :
    exits d (restore x) i w t = exits d z i w t := by
  have a : x.2.2.2 i w t = exits d (restore x) i w t := (rows.2.1 i w t ht).2
  unfold stateRows at rows
  exact a.symm.trans (commonStock ok rows feas same i w ht).2

theorem transferMeasurable {α β γ : Type} {mb : MeasurableSpace β} {mc : MeasurableSpace γ}
    {f g : α → β} {a b : α → γ}
    (h : @Measurable _ _ (MeasurableSpace.comap f mb) mc a)
    (info : g = f) (actions : b = a) :
    @Measurable _ _ (MeasurableSpace.comap g mb) mc b := by
  rw [info,actions]
  exact h

theorem transferPublic (ok : (WholeReference.model p).accepts d)
    (rows : stateRows d x) (feas : (WholeReference.model p).feasible d z)
    (same : z.policy = x.1) : PublicInfo d (restore x) := by
  intro j k
  apply transferMeasurable (feas.2 j k).1
  · funext w
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext s i
      let lim := whenVisible d j k w s
      let departures := fun (r : Run p) (u : ℝ) =>
        d.counts (.inl (i,true)) w
          (∫ b in Set.Ioc 0 u, d.exitRate i b * (r.pool i w b : ℝ) ∂StieltjesFunction.id.measure)
      change sSup {v : Nat | ∃ t : ℝ, 0 ≤ t ∧ t < lim ∧ departures (restore x) t = v} =
        sSup {v : Nat | ∃ t : ℝ, 0 ≤ t ∧ t < lim ∧ departures z t = v}
      apply congrArg sSup
      ext v
      apply exists_congr
      intro t
      apply and_congr_right
      intro t0
      apply and_congr_right
      intro tb
      have b : InHorizon d t := ⟨t0,tb.le.trans (visibleBound ok j k w s).2⟩
      have eq := commonExit rows ok feas same i w b
      unfold exits at eq
      rw [Real.volume_eq_stieltjes_id] at eq
      rw [show departures (restore x) t = departures z t from eq]
    apply Prod.ext
    · funext s i l
      have b := visibleBound ok j k w s
      unfold stateRows at rows
      exact samePrevious b.1 (leftMatched rows i l w b)
        (feas.1.2.2 i l w _ b.1 b.2).1
        (fun t a h => sameCounts rows feas same i l w ⟨a,h.trans b.2⟩)
    apply Prod.ext
    · funext s i
      have b := visibleBound ok j k w s
      unfold stateRows at rows
      exact samePrevious b.1 (leftPool ok rows i w b)
        (feas.1.2.1 i w _ b.1 b.2).1
        (fun t a h => (commonStock ok rows feas same i w ⟨a,h.trans b.2⟩).1)
    · rfl
  · exact congrArg (fun r : GPlan p => r.recommendation j k) same.symm

theorem exactInformationCriterion (ok : (WholeReference.model p).accepts d) :
    samePairs p d draw tail poisson iid indep event ↔
     (∀ y : Record p, stateRows d y → DraftInfo d draw event y → PublicInfo d (restore y)) ∧
     (∀ y : Run p, (WholeReference.model p).feasible d y → DraftInfo d draw event (project d y)) := by
  constructor
  · intro eq
    have equivalent := (reduceToPolicies d draw tail poisson iid indep event ok).mp eq
    constructor
    · intro a mech info
      have full : feasibleRows p d draw tail poisson iid indep event a :=
        splitDraft.mpr ⟨mech,info⟩
      obtain ⟨z,feas,same⟩ := (equivalent a.1).mp ⟨_,a,full,rfl,rfl⟩
      exact transferPublic ok mech feas same
    · intro z feas
      obtain ⟨_,a,full,same,_⟩ := (equivalent z.policy).mpr ⟨z,feas,rfl⟩
      exact (draftInfoEq ok (submittedMechanics full) feas same.symm).mp (splitDraft.mp full).2
  · rintro ⟨f,g⟩
    exact recoverPairs ok f g

theorem criterion (ok : (WholeReference.model p).accepts d) :
    samePairs p d draw tail poisson iid indep event ↔
    ∀ a : Record p, stateRows d a → (DraftInfo d draw event a ↔ PublicInfo d (restore a)) := by
  rw [exactInformationCriterion ok]
  constructor
  · rintro ⟨forward,backward⟩ a mech
    refine ⟨forward a mech, ?_⟩
    intro info
    have feas := (restoreIff ok mech).mpr info
    exact (draftInfoEq ok mech feas rfl).mpr (backward (restore a) feas)
  · intro both
    refine ⟨fun a h => (both a h).mp, ?_⟩
    intro z feas
    have mech := publicToDraft ok feas
    exact (both _ mech).mpr (transferPublic ok mech feas rfl)

end
end Matching19
#print axioms Matching19.draftInfoEq
#print axioms Matching19.samePrevious
#print axioms Matching19.visibleBound
#print axioms Matching19.commonExit
#print axioms Matching19.transferMeasurable
#print axioms Matching19.transferPublic
#print axioms Matching19.exactInformationCriterion
#print axioms Matching19.criterion


namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


-- Minimal consequences of the intended generated sigma-algebra.
-- These two operations never query an answer or a candidate policy.
def EventLaws (event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop) :=
  (∀ G, event G (fun _ => False)) ∧ (∀ G f, G f → event G (fun w => 0 ≤ f w))

theorem noOffers (ok : (WholeReference.model p).accepts d) (rows : stateRows d x)
    (empty : ∀ i w t, InHorizon d t → supply d i w t = 0) :
    ∀ j k w, x.1.recommendation j k w = none := by
  intro j k w
  by_cases active : k < arrivals d j w d.horizon
  · cases chose : x.1.recommendation j k w with
    | none => rfl
    | some i =>
      have live : ∃ δ, 0 < δ ∧ δ ≤ limited d j w k ∧
          ∀ s, limited d j w k - δ < s ∧ s < limited d j w k → 0 < x.2.1 i w s :=
        rows.2.2.2.2.2.2.1 i j k w ⟨active,chose⟩
      obtain ⟨δ,hd,bd,positive⟩ := live
      obtain ⟨s,ls,st⟩ := exists_between (sub_lt_self (limited d j w k) hd)
      have b := ((arrivalAt ok j k w d.horizon ⟨ok.1.le,le_rfl⟩).mp active).2
      have h : InHorizon d s := ⟨(sub_nonneg.mpr bd).trans ls.le,st.le.trans b⟩
      have zero : x.2.1 i w s + (∑ l, x.2.2.1 i l w s) + x.2.2.2 i w s = 0 :=
        (rows.2.2.1 i w s h).trans (empty i w s h)
      have pos := positive s ⟨ls,st⟩
      omega
  · exact rows.2.2.2.2.2.2.2.1 j k w active

theorem rejectPublic (noneChosen : ∀ j k w, x.1.recommendation j k w = none) :
    PublicInfo d (restore x) := by
  intro j k
  unfold conclusion
  rw [show (restore x).policy.recommendation j k = (fun _ => none) from funext (noneChosen j k)]
  exact measurable_const

theorem rejectDraft (ok : (WholeReference.model p).accepts d)
    (input : externalInputs p d draw tail poisson iid indep event)
    (laws : EventLaws (p:=p) event)
    (noneChosen : ∀ j k w, x.1.recommendation j k w = none) :
    DraftInfo d draw event x := by
  unfold DraftInfo conclusion
  intro j k action
  let visible : p.Sample → ℝ := fun w =>
    if k < arrivals d j w d.horizon ∧ 0 ≤ limited d j w k then draw j k w else (-1:ℝ) / 1
  cases action with
  | some i =>
    have zero : (fun w => k < arrivals d j w d.horizon ∧ x.1.recommendation j k w = some i) =
        (fun _ : p.Sample => False) := by funext w; simp [noneChosen]
    change event _ (fun w => k < arrivals d j w d.horizon ∧ x.1.recommendation j k w = some i)
    rw [zero]
    apply laws.1
  | none =>
    have eq : (fun w => k < arrivals d j w d.horizon ∧ x.1.recommendation j k w = none) =
        (fun w => 0 ≤ visible w) := by
      funext w
      simp only [noneChosen,and_true,visible]
      apply propext
      constructor
      · intro active
        have tm : limited d j w k = hit d j w k :=
          activeInfimum (arrivals d j w) d.horizon k ok.1.le active
        rw [if_pos ⟨active,(hitBounds ok active).1.le.trans tm.ge⟩]
        exact (input.2.2.2.2.2.2.2.2.2.2.1 j k).2.1 w |>.1
      · intro nonneg
        by_contra notActive
        simp [notActive] at nonneg
        exact not_le_of_gt zero_lt_one nonneg
    change event _ (fun w => k < arrivals d j w d.horizon ∧ x.1.recommendation j k w = none)
    rw [eq]
    apply laws.2
    exact Or.inr (Or.inr (Or.inr rfl))

theorem noSupplyEquivalent (ok : (WholeReference.model p).accepts d)
    (input : externalInputs p d draw tail poisson iid indep event)
    (laws : EventLaws (p:=p) event)
    (empty : ∀ i w t, InHorizon d t → supply d i w t = 0) :
    samePairs p d draw tail poisson iid indep event := by
  apply (criterion ok).mpr
  intro a mechanics
  have none := noOffers ok mechanics empty
  exact iff_of_true (rejectDraft ok input laws none) (rejectPublic none)

-- Actual event semantics of the submitted list of real-valued observations.
def signals (G : (p.Sample → ℝ) → Prop) : Set (Set p.Sample) :=
  {A | ∃ f, G f ∧ ∃ B : Set ℝ, MeasurableSet B ∧ A = f ⁻¹' B}

def generated (G : (p.Sample → ℝ) → Prop) (A : p.Sample → Prop) : Prop :=
  @MeasurableSet _ (MeasurableSpace.generateFrom (signals (p:=p) G)) {w | A w}

theorem generatedLaws (p : GParam) : EventLaws (p:=p) (generated (p:=p)) := by
  constructor
  · intro G
    exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (signals (p:=p) G))
  · intro G f hf
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨f,hf,Set.Ici 0,measurableSet_Ici,rfl⟩

def nobody (p : GParam) : GPlan p := ⟨fun _ _ _ => none⟩
def standby (p : GParam) : Record p :=
  (nobody p,fun _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ => 0)

theorem standbyRows (ok : (WholeReference.model p).accepts d)
    (empty : ∀ i w t, InHorizon d t → supply d i w t = 0) :
    stateRows d (standby p) := by
  refine ⟨?_,?_,?_,arrivalAt ok,?_,?_,?_,?_,fun _ _ _ => trivial⟩
  · intro i w
    have none := empty i w 0 ⟨le_rfl,ok.1.le⟩
    unfold supply at none
    exact ⟨(Nat.eq_zero_of_add_eq_zero_right none).symm,rfl,fun _ => rfl⟩
  · intro i w t _
    simp only [standby,Nat.cast_zero,mul_zero,integrable_zero,integral_zero,true_and]
    exact (ok.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inl (i,true)) w).1.symm
  · intro i w t ht
    change 0 + (∑ _j : J p, (0:Nat)) + 0 = supply d i w t
    simp [empty i w t ht]
  · intro i j w t _
    simp [standby,nobody]
  · intro _ _ _ _ _ _
    exact le_rfl
  · intro i j k w h
    exact (Option.noConfusion h.2)
  · intro _ _ _ _
    rfl

theorem emptyFleet (ok : (WholeReference.model p).accepts d)
    (input : externalInputs p d draw tail poisson iid indep (generated (p:=p)))
    (empty : ∀ i w t, InHorizon d t → supply d i w t = 0) :
    samePairs p d draw tail poisson iid indep (generated (p:=p)) ∧
    submittedPairs p d draw tail poisson iid indep (generated (p:=p)) (nobody p) (fun _ => 0) := by
  refine ⟨noSupplyEquivalent ok input (generatedLaws p) empty,standby p,?_,rfl,?_⟩
  · exact splitDraft.mpr ⟨standbyRows ok empty,
        rejectDraft ok input (generatedLaws p) (fun _ _ _ => rfl)⟩
  · funext w
    simp [modelValue,standby]

end
end Matching19
#print axioms Matching19.noOffers
#print axioms Matching19.rejectPublic
#print axioms Matching19.rejectDraft
#print axioms Matching19.noSupplyEquivalent
#print axioms Matching19.generatedLaws
#print axioms Matching19.standbyRows
#print axioms Matching19.emptyFleet



namespace Matching19
open WholeReference MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

variable {p : GParam} {d : GInput p}
variable {draw : J p → Nat → p.Sample → ℝ}
variable {tail : J p → ℝ → ℝ}
variable {poisson : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop}
variable {iid : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop}
variable {indep : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop}
variable {event : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop}
variable {x : Record p} {z : Run p}


-- Extract the source sigma-algebra *from the actual public requirement*.
def informationOf {α β : Type} {ma : MeasurableSpace α} {mb : MeasurableSpace β}
    {f : α → β} {P : Prop} (_ : P → @Measurable _ _ ma mb f) : MeasurableSpace α := ma

def visibleEvents (d : GInput p) (z : Run p) (j : J p) (k : Nat) : MeasurableSpace p.Sample :=
  informationOf (fun h : (WholeReference.model p).feasible d z => (h.2 j k).1)

def twins (d : GInput p) (z : Run p) (j : J p) (k : Nat) (u v : p.Sample) :=
  ∀ S : Set p.Sample, @MeasurableSet _ (visibleEvents d z j k) S → (u ∈ S ↔ v ∈ S)

theorem indistinguishable (info : PublicInfo d z) {j : J p} {k : Nat} {u v : p.Sample}
    (tw : twins d z j k u v) :
    z.policy.recommendation j k u = none ↔ z.policy.recommendation j k v = none := by
  have measurable := info j k
  unfold conclusion at measurable
  have setOK : @MeasurableSet _ (visibleEvents d z j k)
      (z.policy.recommendation j k ⁻¹' {none}) := by
    apply measurable
    apply MeasurableSpace.measurableSet_generateFrom
    exact Or.inr rfl
  exact tw _ setOK

-- Conditional diagnostic only. A complete counterexample must instantiate
-- both input laws, an eligible source policy and the pair of samples.
theorem twinSeparation (ok : (WholeReference.model p).accepts d)
    (input : externalInputs p d draw tail poisson iid indep (generated (p:=p)))
    (rows : feasibleRows p d draw tail poisson iid indep (generated (p:=p)) x)
    {j : J p} {k : Nat} {u v : p.Sample}
    (tw : twins d (restore x) j k u v)
    (reject : x.1.recommendation j k u = none)
    (offer : x.1.recommendation j k v ≠ none) :
    externalInputs p d draw tail poisson iid indep (generated (p:=p)) ∧
    ¬ samePairs p d draw tail poisson iid indep (generated (p:=p)) := by
  refine ⟨input,?_⟩
  intro eq
  obtain ⟨mech,legal⟩ := splitDraft.mp rows
  have public := ((criterion ok).mp eq x mech).mp legal
  exact offer ((indistinguishable public tw).mp reject)

end
end Matching19
#print axioms Matching19.indistinguishable
#print axioms Matching19.twinSeparation
