import Bridge

open WholeReference
open Storage360
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

noncomputable section
namespace SixTrain360
variable {p : Parameter}

/-- Keep the six-train instance, nonnegative and increasing gear tables and
    the lower-end coverage condition. Allow the two passenger coefficients
    to depend on both s and j, as in mathematical_model.tex lines 35,36,109. -/
def Sheet (d : Input p) : Prop :=
  p.extraTrains + 1 = 6 ∧ (model p).accepts d ∧
  (∀ s a, 0 ≤ d.lower s a) ∧
  ∀ s, ∃ a : Fin (p.levels s), a.val = 0 ∧ ∀ j,
    d.lower s a ≤ if s = 4 then max 300 (d.running s j + d.runNoise s j - 30)
      else d.running s j + d.runNoise s j - 30

/-- Exact reconstruction of the two data vectors in the manuscript. -/
def Reconstructible (d : Input p) : Prop :=
  ∃ rate fraction : Station → ℝ, ∀ s j,
    d.rate s j = rate s ∧ d.fraction s j = fraction s

theorem station_iff (d : Input p) :
    Reconstructible d ↔ ∀ s j k,
      d.rate s j = d.rate s k ∧ d.fraction s j = d.fraction s k := by
  constructor
  · rintro ⟨r, f, h⟩ s j k
    exact ⟨(h s j).1.trans (h s k).1.symm, (h s j).2.trans (h s k).2.symm⟩
  · intro h
    exact ⟨fun s => d.rate s 0, fun s => d.fraction s 0, fun s j => h s j 0⟩

theorem input_iff (d : Input p) :
    literalDomain d ↔ Sheet d ∧ Reconstructible d := by
  constructor
  · intro a
    refine ⟨⟨a.1, accepted a, fun s i => ((a.2.2.2 s).2.2 i).1,
      fun s => (a.2.2.2 s).1⟩, fun s => d.rate s 0, fun s => d.fraction s 0, a.2.1⟩
  · rintro ⟨⟨hc, ha, hl, hb⟩, hr⟩
    exact ⟨hc, fun s j => (station_iff d).mp hr s j 0, ha.1,
      fun s => ⟨hb s, (ha.2 s).2.1, fun i => ⟨hl s i, (ha.2 s).2.2 i⟩⟩⟩

/-- A plan and objective occur in the submitted graph exactly when they
    occur in the reference graph AND the original data can be reconstructed.
    No nonemptiness assumption, and no change of passenger coefficients. -/
theorem reach_iff (d : Input p) (hd : Sheet d) (x : Plan p) (v : ℝ) :
    PlanGraph.Reachable (literal p) d x v ↔
      PlanGraph.Reachable (model p) d x v ∧ Reconstructible d := by
  constructor
  · intro h
    obtain ⟨⟨a, _⟩, _⟩ := (show PlanGraph.Reachable (literal p) d x v from h)
    exact ⟨(graphOnImage d a.input_rows x v).mpr h, ((input_iff d).mp a.input_rows).2⟩
  · rintro ⟨h, hr⟩
    exact (graphOnImage d ((input_iff d).mpr ⟨hd, hr⟩) x v).mp h

theorem exact_classification (d : Input p) (hd : Sheet d) :
    (∀ x v, PlanGraph.Reachable (model p) d x v ↔
      PlanGraph.Reachable (literal p) d x v) ↔
    Reconstructible d ∨ ¬ ∃ x v, PlanGraph.Reachable (model p) d x v := by
  constructor
  · intro h
    by_cases h' : ∃ x v, PlanGraph.Reachable (model p) d x v
    · obtain ⟨x,v,hx⟩ := h'
      exact Or.inl ((reach_iff d hd x v).mp ((h x v).mp hx)).2
    · exact Or.inr h'
  · intro h x v
    rw [reach_iff d hd x v]
    refine ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
    exact h.resolve_right (fun he => he ⟨x,v,hx⟩)

/-- Passenger counts observed in a physical replay determine all arrival
    rates where the headway is positive. This is automatic after train 0. -/
theorem no_station_replay (d : Input p) (x : State p)
    (ht : timetable d x) (s : Station) (j k : Train p)
    (hj : j.val ≠ 0) (hk : k.val ≠ 0) (hne : d.rate s j ≠ d.rate s k) :
    ¬ ∃ r : Station → ℝ, ∀ i a, waitingBefore d x i a =
      r i * gap d x i a + previousTrain (x.left i) 0 a := by
  rintro ⟨r,h⟩
  have eq (a : Train p) (ha : a.val ≠ 0) : d.rate s a = r s := by
    have hg := (ht.2.2.2 s a).2.2.2
    rw [if_neg ha] at hg
    have hp : 0 < gap d x s a := lt_of_lt_of_le (by norm_num) hg
    exact mul_right_cancel₀ hp.ne' (add_right_cancel (h s a))
  exact hne ((eq j hj).trans (eq k hk).symm)

/-- One gear, zero acceleration/deceleration parameters, the same regular
    300-second headways and zero controls as in the checked reference case.
    Rates are 0.10 throughout except for 0.20 at (9,1). The alighting
    fraction is constant across trains. Both rates lie in the numerical
    range [0.03,0.22] of the generator. No generated instance is assumed. -/
def d6 : Input p360Par := { p360Data 0 with
  rate := fun s j => if s = 9 ∧ j = 1 then 0.20 else 0.10
  fraction := fun _ _ => 1
  tractionCoef := fun _ _ => 0
}
def count (s : Station) (j : Train p360Par) : ℝ := d6.rate s j * 300
def x6 : State p360Par := { p360State 0 p360Init with
  board := count
  onboard := count
  energyAfter := fun _ _ => 250
}

theorem rate_bounds (s : Station) (j : Train p360Par) :
    0.03 ≤ d6.rate s j ∧ d6.rate s j ≤ 0.22 := by
  simp only [d6]
  split <;> norm_num

theorem sheet6 : Sheet d6 := by
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s j
    simp only [d6]
    split <;> norm_num
  · intro s
    refine ⟨Nat.zero_lt_one, ((p360Accepted 0).2 s).2.1, ?_⟩
    intro a
    norm_num [d6, p360Data]
  · exact (p360Valid 0).2.2.1
  · intro s
    exact ⟨⟨0, Nat.zero_lt_one⟩, rfl, (p360Valid 0).2.2.2 s⟩

theorem regular : timetable d6 x6 := p360Times 0 p360Init

theorem count_bounds (s : Station) (j : Train p360Par) :
    0 ≤ count s j ∧ count s j ≤ 60 := by
  simp only [count,d6]
  split <;> norm_num

theorem flow6 : passengers d6 x6 := by
  intro s j
  have h : 0 ≤ incoming x6 s j ∧ incoming x6 s j ≤ 60 := by
    induction s using Fin.cases with
    | zero => norm_num [incoming, previousStation]
    | succ i => simpa [incoming, previousStation, x6] using count_bounds i.castSucc j
  have hw : waitingBefore d6 x6 s j = count s j := by
    have hg : gap d6 x6 s j = 300 := p360Gap 0 p360Init s j
    have hm : previousTrain (x6.left s) 0 j = 0 := by
      induction j using Fin.cases <;> simp [previousTrain, x6, p360State]
    rw [waitingBefore,hg,hm,add_zero]
    rfl
  have hq : alight d6 x6 s j = incoming x6 s j := by
    change (1:ℝ) * incoming x6 s j = _
    exact one_mul _
  have hb : x6.board s j = count s j := rfl
  have hn : x6.onboard s j = count s j := rfl
  have hl : x6.left s j = 0 := rfl
  have hd : dwell d6 x6 s j = 20 := by norm_num [dwell, d6, p360Data, x6, p360State, p360Plan]
  have hc := count_bounds s j
  have hh : count s j ≤ 1200 - incoming x6 s j + incoming x6 s j := by linarith
  simp only [hq,hw,hb,hn,hl,hd,min_eq_left hh]
  refine ⟨trivial, ?_, ?_, hc.1, ?_, hc.1, h.1, hc.1, le_rfl, ?_⟩ <;>
    norm_num <;> linarith [hc.2, h.2]

theorem energy6 : energies d6 x6 := by
  constructor
  · intro s j k
    exact ⟨le_rfl, mul_nonneg (by norm_num) (le_max_left _ _)⟩
  · intro s j
    have ht : traction d6 x6 s j = 0 := by
      simp [traction, d6, outbound]
    have hb : braking d6 x6 s j = 0 := by
      induction s using Fin.cases <;> simp [braking, inbound, d6, p360Data]
    have hs : stored x6 s j = 250 := by
      induction j using Fin.cases <;> simp [stored, previousTrain, x6]
    have hu : sent x6 s j = 0 := p360TestSent 0 p360Init s j
    have hv : received x6 s j = 0 := p360TestReceived 0 p360Init s j
    have he : x6.energyAfter s j = 250 := rfl
    have ha : 0 ≤ auxiliary x6 s j := by
      induction s using Fin.cases with
      | zero => simp [auxiliary]
      | succ i =>
        have hn : 0 ≤ x6.onboard i.castSucc j := (count_bounds _ _).1
        have htime : x6.arrive i.succ j - x6.arrive i.castSucc j = 320 := by
          norm_num [x6, p360State]
          ring
        simp only [auxiliary, Fin.cases_succ, htime]
        exact div_nonneg (mul_nonneg
          (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hn)) (by norm_num)) (by norm_num)
    norm_num [taken, saved, hu, hv, hs, hb, ht, he, min_def, max_def]
    exact ha

theorem positive_witness :
    Sheet d6 ∧ (∀ s j, 0.03 ≤ d6.rate s j ∧ d6.rate s j ≤ 0.22) ∧
    (∀ s j k, d6.fraction s j = d6.fraction s k) ∧
    (model p360Par).feasible d6 x6 ∧
    PlanGraph.Reachable (model p360Par) d6 p360Plan ((model p360Par).value d6 x6) ∧
    (∀ x v, ¬ PlanGraph.Reachable (literal p360Par) d6 x v) ∧
    ¬ ∃ r : Station → ℝ, ∀ i a, waitingBefore d6 x6 i a =
      r i * gap d6 x6 i a + previousTrain (x6.left i) 0 a := by
  have hne : d6.rate 9 1 ≠ d6.rate 9 2 := by
    have h21 : (2 : Train p360Par) ≠ 1 := by decide
    norm_num [d6, h21]
  have hv : (model p360Par).feasible d6 x6 := ⟨regular, flow6, energy6⟩
  refine ⟨sheet6, rate_bounds, fun _ _ _ => rfl, hv, ⟨x6,hv,rfl,rfl⟩, ?_,
    no_station_replay d6 x6 regular 9 1 2 (by decide) (by decide) hne⟩
  intro x v h
  exact hne (((station_iff d6).mp ((reach_iff d6 sheet6 x v).mp h).2 9 1 2).1)

theorem six_domain_difference :
    ¬ (∀ (p : Parameter) (d : Input p), Sheet d →
      ∀ (x : Plan p) (v : ℝ), PlanGraph.Reachable (model p) d x v ↔
        PlanGraph.Reachable (literal p) d x v) := by
  intro hall
  have h := positive_witness.2.2.2.2
  exact h.2.1 _ _ ((hall p360Par d6 sheet6 _ _).mp h.1)

#print axioms SixTrain360.exact_classification
#print axioms SixTrain360.positive_witness
#print axioms SixTrain360.six_domain_difference
end SixTrain360
end
