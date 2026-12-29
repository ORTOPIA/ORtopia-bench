import Bound
import Fragment
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open WholeReference
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Storage360
abbrev Train (p : Parameter) := Fin (p.extraTrains+1)
variable {p : Parameter}

/-- in_sets, in_data and in_gear. Fields constant in j are the image of
    station-only data. A lower threshold must exist and cover the
    lower endpoint of the admissible running-time range. -/
def literalDomain (d : Input p) : Prop :=
  p.extraTrains + 1 = 6 ∧
  (∀ s j, d.rate s j = d.rate s 0 ∧ d.fraction s j = d.fraction s 0) ∧
  (∀ s j, 0 ≤ d.rate s j ∧ 0 ≤ d.fraction s j ∧ d.fraction s j ≤ 1) ∧
  ∀ s, (∃ a : Fin (p.levels s), a.val = 0 ∧ ∀ j,
    d.lower s a ≤ if s = 4 then max 300 (d.running s j + d.runNoise s j - 30)
      else d.running s j + d.runNoise s j - 30) ∧
    StrictMono (d.lower s) ∧ ∀ a, 0 ≤ d.lower s a ∧
      0 ≤ d.tractionCoef s a ∧ 0 ≤ d.brakeCoef s a ∧
      0 ≤ d.acceleration s a ∧ 0 ≤ d.deceleration s a

theorem accepted {d : Input p} (h : literalDomain d) : (model p).accepts d := by
  refine ⟨h.2.2.1, ?_⟩
  intro s
  obtain ⟨⟨a, _, _⟩, hm, hc⟩ := h.2.2.2 s
  exact ⟨lt_of_le_of_lt (Nat.zero_le a.val) a.isLt, hm, fun k => (hc k).2⟩

/-- def_E1 is written with an undeclared E3[s,0]. Keep it private and
    enforce the independently stated Einit of 250 before the first train. -/
def E1 (u : P360Register) (x : State p) (s : Station) :
    Fin (p.extraTrains+2) → ℝ :=
  Fin.cases 250 (previousTrain (x.energyAfter s) (u s))

def E3 (u : P360Register) (x : State p) (s : Station) :
    Fin (p.extraTrains+2) → ℝ := Fin.cases (u s) (x.energyAfter s)

def boundary (u : P360Register) (x : State p) : Prop :=
  ∀ s, E1 u x s 0 = 250 ∧ E1 u x s (Fin.succ 0) = 250 ∧
    ∀ j : Train p, E1 u x s j.succ = E3 u x s j.castSucc

theorem boundary_iff (u : P360Register) (x : State p) :
    boundary u x ↔ u = p360Init := by
  constructor
  · intro h
    funext s
    exact (h s).2.1
  · rintro rfl s
    refine ⟨rfl, rfl, ?_⟩
    intro j
    induction j using Fin.cases with
    | zero => rfl
    | succ i =>
      have he : i.succ.castSucc = i.castSucc.succ := rfl
      simp [E1, E3, previousTrain, he]

/-- def_r through def_h, def_k, con_x, con_g, con_h, con_l, con_turn.
    IsGreatest retains the full set of eligible gears and has no upper cutoff. -/
def times (d : Input p) (x : State p) : Prop :=
  (∀ j, x.arrive 0 j = d.firstArrival j) ∧
  (∀ s j, x.arrive s.succ j = depart d x s.castSucc j + run d x s j ∧
    -30 ≤ x.runControl s j ∧ x.runControl s j ≤ 30 ∧
    IsGreatest {a | d.lower s a ≤ run d x s j} (x.level s j)) ∧
  (∀ j, 300 ≤ run d x 4 j ∧ run d x 4 j ≤ 600) ∧
  ∀ s j, -15 ≤ x.dwellControl s j ∧ x.dwellControl s j ≤ 15 ∧
    20 ≤ dwell d x s j ∧ (if j.val = 0 then 0 else 270) ≤ gap d x s j

theorem times_iff (d : Input p) (x : State p) :
    times d x ↔ timetable d x := by
  simp only [times, timetable, IsGreatest, upperBounds, Set.mem_setOf_eq]

/-- def_nprev through def_m, con_pax and con_dwell_pax. -/
def people (d : Input p) (x : State p) : Prop :=
  ∀ s j,
    let n₀ := previousStation (fun t => x.onboard t j) s
    let m₀ := previousTrain (x.left s) 0 j
    let q := d.fraction s j * n₀
    let a := d.rate s j * gap d x s j + m₀
    x.board s j = min a (1200 - n₀ + q) ∧
    x.onboard s j = n₀ + x.board s j - q ∧ x.left s j = a - x.board s j ∧
    0 ≤ x.onboard s j ∧ x.onboard s j ≤ 1200 ∧ 0 ≤ x.board s j ∧
    0 ≤ q ∧ 0 ≤ a ∧ 0 ≤ x.left s j ∧ 3 + 0.03 * (x.board s j + q) ≤ dwell d x s j

theorem people_iff (d : Input p) (x : State p) :
    people d x ↔ passengers d x := Iff.rfl

def pre (u : P360Register) (x : State p) (s : Station) (j : Train p) :=
  previousTrain (x.energyAfter s) (u s) j
def charge (u : P360Register) (d : Input p) (x : State p) (s : Station) (j : Train p) :=
  min (0.9 * max 0 (braking d x s j - sent x s j / 0.7)) (500 - pre u x s j)
def E2 (u : P360Register) (d : Input p) (x : State p) (s : Station) (j : Train p) :=
  pre u x s j + charge u d x s j
def discharge (u : P360Register) (d : Input p) (x : State p) (s : Station) (j : Train p) :=
  min (0.9 * E2 u d x s j) (max 0 (traction d x s j - received x s j))

/-- con_z is imposed only at the nine positions with incoming segments.
    Padding station zero belongs to the public embedding, with value zero. -/
def delivery (d : Input p) (x : State p) : Prop :=
  (∀ j k, x.transfer 0 j k = 0) ∧
  ∀ (s : SectionIdx) j k, 0 ≤ x.transfer s.succ j k ∧
    x.transfer s.succ j k ≤ (500/3600) * overlap d x s.succ j k

theorem overlap_zero (d : Input p) (x : State p) (j k : Train p) :
    overlap d x 0 j k = 0 := by
  unfold overlap
  simp only [inbound, Fin.cases_zero, sub_zero]
  exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _)))

theorem delivery_iff (d : Input p) (x : State p) : delivery d x ↔
    ∀ s j k, 0 ≤ x.transfer s j k ∧
      x.transfer s j k ≤ (500/3600) * overlap d x s j k := by
  constructor
  · rintro ⟨h₀, h⟩ s
    induction s using Fin.cases with
    | zero => intro j k; simp [h₀, overlap_zero]
    | succ i => exact h i
  · intro h
    refine ⟨?_, fun i => h i.succ⟩
    intro j k
    have a := h 0 j k
    rw [overlap_zero, mul_zero] at a
    exact le_antisymm a.2 a.1

theorem endpoints {d : Input p} {x : State p} (h : delivery d x) (j : Train p) :
    sent x 0 j = 0 ∧ received x 9 j = 0 := by
  have he : opposite 9 = 0 := rfl
  simp [sent, received, he, h.1]

/-- def_U, def_V, def_Esav through def_Eaux, con_U, con_V and con_E. -/
def power (u : P360Register) (d : Input p) (x : State p) : Prop :=
  delivery d x ∧ ∀ s j,
    sent x s j ≤ 0.7 * braking d x s j ∧ received x s j ≤ traction d x s j ∧
    x.energyAfter s j = E2 u d x s j - discharge u d x s j / 0.9 ∧
    0 ≤ x.energyAfter s j ∧ x.energyAfter s j ≤ 500 ∧
    0 ≤ charge u d x s j ∧ 0 ≤ discharge u d x s j ∧
    0 ≤ E2 u d x s j ∧ E2 u d x s j ≤ 500 ∧ 0 ≤ auxiliary x s j ∧
    0 ≤ pre u x s j ∧ pre u x s j ≤ 500 ∧
    0 ≤ traction d x s j ∧ 0 ≤ braking d x s j

theorem power_iff (d : Input p) (x : State p) :
    power p360Init d x ↔ energies d x := by
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨(delivery_iff d x).mp hz, ?_⟩
    intro s j
    obtain ⟨u, v, e, a, b, c, f, g, l, m, _⟩ := h s j
    exact ⟨u, v, e, a, b, c, f, g, l, m⟩
  · rintro ⟨hz, h⟩
    refine ⟨(delivery_iff d x).mpr hz, ?_⟩
    intro s j
    obtain ⟨u, v, e, a, b, c, f, g, l, m⟩ := h s j
    have st : 0 ≤ pre p360Init x s j ∧ pre p360Init x s j ≤ 500 := by
      induction j using Fin.cases with
      | zero => norm_num [pre, previousTrain, p360Init]
      | succ i =>
        have q := (h s i.castSucc).2.2.2
        simpa [pre, previousTrain] using And.intro q.1 q.2.1
    have hu : 0 ≤ sent x s j := Finset.sum_nonneg (fun k _ => (hz s j k).1)
    have hv : 0 ≤ received x s j :=
      Finset.sum_nonneg (fun k _ => (hz (opposite s) k j).1)
    exact ⟨u, v, e, a, b, c, f, g, l, m, st.1, st.2, hv.trans v, nonneg_of_mul_nonneg_right (hu.trans u) (by norm_num)⟩

theorem massPositive {d : Input p} {x : State p} (h : people d x)
    (s : Station) (j : Train p) : 0 < 200 + 0.075 * x.onboard s j :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (h s j).2.2.2.1)

theorem durations {d : Input p} (hd : (model p).accepts d) (x : State p)
    (s : Station) (j k : Train p) :
    0 ≤ outbound (fun i => d.acceleration i (x.level i k)) s ∧
    0 ≤ inbound (fun i => d.deceleration i (x.level i j)) s ∧
    0 ≤ overlap d x s j k := by
  refine ⟨?_, ?_, le_max_left _ _⟩
  · unfold outbound
    split
    · exact ((hd.2 _).2.2 _).2.2.1
    · exact le_rfl
  · induction s using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa [inbound] using ((hd.2 i).2.2 (x.level i j)).2.2.2

def F1 (d : Input p) (x : State p) : ℝ :=
  0.8 * (∑ s, ∑ j, (depart d x s j - d.plannedDepart s j)^2) +
  ∑ s, ∑ j : Train p, if j.val = 0 then 0 else (gap d x s j - 300)^2
def F2 (d : Input p) (x : State p) : ℝ :=
  ∑ s, ∑ j, ((1/2) * d.rate s j * (gap d x s j)^2 +
    1.5 * previousTrain (x.left s) 0 j * gap d x s j)
def F3 (u : P360Register) (d : Input p) (x : State p) : ℝ :=
  10 * ∑ s, ∑ j, (traction d x s j + auxiliary x s j - received x s j -
    discharge u d x s j)
def F4 (x : State p) : ℝ :=
  0.5 * ((∑ s, ∑ j, (x.runControl s j)^2) + ∑ s, ∑ j, (x.dwellControl s j)^2)
def objective (u : P360Register) (d : Input p) (x : State p) : ℝ :=
  F1 d x + F2 d x + F3 u d x + F4 x

theorem value_eq (d : Input p) (x : State p) :
    objective p360Init d x = (model p).value d x := by
  change (0.8 * (∑ s, ∑ j, (depart d x s j - d.plannedDepart s j)^2) +
    (∑ s, ∑ j : Train p, if j.val = 0 then 0 else (gap d x s j - 300)^2)) +
    F2 d x + (10 * ∑ s, ∑ j, (traction d x s j + auxiliary x s j -
    received x s j - taken d x s j)) + F4 x = _
  simp only [model, F2, F4, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

def generalized (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => P360Register × State p
  accepts := literalDomain
  feasible := fun d y =>
    boundary y.1 y.2 ∧ times d y.2 ∧ people d y.2 ∧ power y.1 d y.2
  observe := fun _ y => y.2.toPlan
  value := fun d y => objective y.1 d y.2
  sense := namedSheet.sense

theorem graph (p : Parameter) :
    PlanGraph.Strict.AllFeasible (model p) (generalized p) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro d _ x hx
    exact ⟨(p360Init, x),
      ⟨(boundary_iff _ _).mpr rfl, (times_iff _ _).mpr hx.1,
       (people_iff _ _).mpr hx.2.1, (power_iff _ _).mpr hx.2.2⟩,
      rfl, value_eq d x⟩
  · rintro d _ ⟨u, x⟩ ⟨hw, ht, hp, he⟩
    have hu : u = p360Init := (boundary_iff u x).mp hw
    subst u
    exact ⟨x, ⟨(times_iff _ _).mp ht, (people_iff _ _).mp hp,
       (power_iff _ _).mp he⟩, rfl, (value_eq d x).symm⟩

/-- A reference datum with six trains and one gear. At the terminal only,
    train 1 has arrival rate 1, other trains have rate 0. Alighting fractions
    also differ between trains. Three hundred passengers board at that stop.
    This changes passenger cost, but not energy or timing. -/
def varying : Input p360Par := { p360Data 0 with
  rate := fun s j => if s = 9 ∧ j = 0 then 1 else 0
  fraction := fun _ j => if j = 0 then 1 else 0
}

def load (s : Station) (j : Train p360Par) : ℝ :=
  if s = 9 ∧ j = 0 then 300 else 0

def variedState : State p360Par := { p360State 0 p360Init with
  board := load
  onboard := load
}

theorem noLast (s : SectionIdx) (j : Train p360Par) :
    load s.castSucc j = 0 := by
  have hs : (s.castSucc : Station) ≠ 9 := by
    intro h
    have h' : s.val = 9 := congrArg Fin.val h
    exact (Nat.ne_of_lt s.isLt) h'
  simp [load, hs]

theorem varyingAccepted : (model p360Par).accepts varying := by
  refine ⟨?_, (p360Accepted 0).2⟩
  intro s j
  simp only [varying]
  split_ifs <;> norm_num

theorem varyingPeople : passengers varying variedState := by
  intro s j
  have hi : incoming variedState s j = 0 := by
    induction s using Fin.cases <;> simp [incoming, previousStation, variedState, noLast]
  have hg : gap varying variedState s j = 300 := p360Gap 0 p360Init s j
  have hm : previousTrain (variedState.left s) 0 j = 0 := by
    induction j using Fin.cases <;> simp [previousTrain, variedState, p360State]
  simp only [alight, hi, mul_zero, waitingBefore, hm, hg]
  by_cases hs : s = 9 ∧ j = 0 <;>
    norm_num [variedState, varying, p360Data, load, hs, p360State, p360Plan, dwell, min_def]

theorem varyingEnergy : energies varying variedState := by
  have h : energies (p360Data 0) (p360State 0 p360Init) :=
    p360TestEnergy 0 p360Init p360InitBox
  simp only [energies, saved, taken, traction, braking, mass, auxiliary,
    variedState, varying, noLast] at h ⊢
  exact h

theorem varyingFeasible : (model p360Par).feasible varying variedState :=
  ⟨p360Times 0 p360Init, varyingPeople, varyingEnergy⟩

theorem varyingCost : (model p360Par).value varying variedState = 75150 := by
  have h : (model p360Par).value (p360Data 0) (p360State 0 p360Init) = 30150 := by
    change p360Value p360Init (p360Data 0) (p360State 0 p360Init) = _
    rw [p360TestValue 0 p360Init p360InitBox]; norm_num [p360Init]
  rw [← value_eq] at h ⊢
  have hv : F2 varying variedState = 45000 := by
    have hg (s j) : gap varying variedState s j = 300 := p360Gap 0 p360Init s j
    have hm (s) (j : Train p360Par) : previousTrain (variedState.left s) 0 j = 0 := by
      induction j using Fin.cases <;> simp [previousTrain, variedState, p360State]
    simp only [F2, hg, hm]
    norm_num [varying, ite_mul, mul_ite, Finset.sum_ite_irrel, ite_and]
  have h₀ : F2 (p360Data 0) (p360State 0 p360Init) = 0 := by
    have hm (s) (j : Train p360Par) :
        previousTrain ((p360State 0 p360Init).left s) 0 j = 0 := by
      induction j using Fin.cases <;> simp [previousTrain, p360State]
    simp only [F2, hm]
    simp [p360Data]
  have h₃ : F3 p360Init varying variedState =
      F3 p360Init (p360Data 0) (p360State 0 p360Init) := by
    simp only [F3, discharge, E2, charge, traction, braking, mass, auxiliary,
      variedState, varying, noLast]
    rfl
  unfold objective at h ⊢
  rw [h₀] at h
  rw [hv, h₃]
  change F1 (p360Data 0) (p360State 0 p360Init) + 45000 +
    F3 p360Init (p360Data 0) (p360State 0 p360Init) +
    F4 (p360State 0 p360Init) = 75150
  linarith only [h]

theorem noStationRate : ¬ ∃ l : Station → ℝ,
    ∀ s j, varying.rate s j = l s := by
  rintro ⟨f, h⟩
  have eq := (h 9 0).trans (h 9 1).symm
  norm_num [varying, p360Par] at eq

theorem noStationFraction : ¬ ∃ α₀ : Station → ℝ,
    ∀ s j, varying.fraction s j = α₀ s := by
  rintro ⟨f, h⟩
  have eq := (h 9 0).trans (h 9 1).symm
  norm_num [varying, p360Par] at eq

theorem noPreimage : ¬ literalDomain varying := by
  intro h
  exact noStationRate ⟨fun s => varying.rate s 0, fun s j => (h.2.1 s j).1⟩

theorem varyingWitness :
    ModelJudge.Attains (model p360Par) varying p360Plan 75150 ∧ ¬ literalDomain varying :=
  ⟨⟨varyingAccepted, variedState, varyingFeasible, rfl, varyingCost⟩, noPreimage⟩

/-- A single-train input is accepted even though it admits no bijection
    from the manuscript's fixed train labels. This obstruction is independent
    of the station-rate discrepancy. -/
abbrev single : Parameter := ⟨0, fun _ => 1⟩
def oneDatum : Input single :=
  ⟨fun _ _ => 300, fun _ _ => 20, fun s _ => 320*s.val + 20,
   fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
   fun s => 320*s.val - 280, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
   fun _ _ => 0, fun _ _ => 0⟩

theorem cardinalWitness :
    (model single).accepts oneDatum ∧ ¬ literalDomain oneDatum ∧
      ¬ Nonempty (Fin 6 ≃ Train single) := by
  refine ⟨⟨?_, ?_⟩, fun h => (by decide : 1 ≠ 6) h.1, ?_⟩
  · intro s j
    norm_num [oneDatum]
  · intro s
    refine ⟨Nat.zero_lt_one, ?_, ?_⟩
    · intro i j h
      exact (h.ne (@Subsingleton.elim (Fin 1) _ i j)).elim
    · intro i
      norm_num [oneDatum]
  · rintro ⟨e⟩
    have hc := Fintype.card_congr e
    norm_num [Train, single] at hc

/-- Exact business representation of the original data. A lift requires
    station-level parameters matching the actual input at every train.
    No projection, averaging, guessed coordinates or extrapolation. -/
structure Match (d : Input p) where
  count : p.extraTrains + 1 = 6
  arrival : Station → ℝ
  alighting : Station → ℝ
  arrival_eq : ∀ s j, d.rate s j = arrival s
  alighting_eq : ∀ s j, d.fraction s j = alighting s
  input_rows : literalDomain d

theorem match_iff (d : Input p) : Nonempty (Match d) ↔ literalDomain d := by
  constructor
  · rintro ⟨h⟩
    exact h.input_rows
  · intro h
    exact ⟨⟨h.1, fun s => d.rate s 0, fun s => d.fraction s 0,
      fun s j => (h.2.1 s j).1, fun s j => (h.2.1 s j).2, h⟩⟩

/-- Image of the literal six-train graph in the official coordinates.
    Raw witnesses carry the actual preimage. This is distinct from simply
    changing 'accepts', which PlanGraph ignores on the submitted side. -/
def literal (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => Match d × (generalized p).Raw d
  accepts := literalDomain
  feasible := fun d y => (generalized p).feasible d y.2
  observe := fun d y => (generalized p).observe d y.2
  value := fun d y => (generalized p).value d y.2
  sense := namedSheet.sense

theorem graphOnImage (d : Input p) (hd : literalDomain d) (pl : Plan p) (v : ℝ) :
    PlanGraph.Reachable (model p) d pl v ↔ PlanGraph.Reachable (literal p) d pl v := by
  rw [((PlanGraph.Strict.allFeasible_iff.mp (graph p)).2 d (accepted hd) pl v)]
  constructor
  · rintro ⟨y, hy, ey, ev⟩
    obtain ⟨m⟩ := (match_iff d).mpr hd
    exact ⟨(m, y), hy, ey, ev⟩
  · rintro ⟨⟨_, y⟩, hy, ey, ev⟩
    exact ⟨y, hy, ey, ev⟩

theorem literalDifference :
    ¬ PlanGraph.Strict.AllFeasible (model p360Par) (literal p360Par) := by
  intro he
  obtain ⟨y, _⟩ := he.2.1 varying varyingAccepted variedState varyingFeasible
  exact noStationRate ⟨y.1.arrival, y.1.arrival_eq⟩

/-- The original accepted test case is in the literal domain. -/
theorem literalTest (i : SectionIdx) : literalDomain (p360Data i) := by
  have h := p360Valid i
  refine ⟨rfl, h.2.1, h.1.1, ?_⟩
  intro s
  exact ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl, h.2.2.2 s⟩, (h.1.2 s).2.1,
    fun a => ⟨h.2.2.1 s a, (h.1.2 s).2.2 a⟩⟩

theorem freeRegister :
    literalDomain (p360Data 0) ∧
    PlanGraph.Reachable (p360Model (fun _ => True)) (p360Data 0) p360Plan 32400 ∧
    PlanGraph.Reachable (literal p360Par) (p360Data 0) p360Plan 30150 ∧
    ¬ PlanGraph.Reachable (model p360Par) (p360Data 0) p360Plan 32400 := by
  refine ⟨literalTest 0, ?_, ?_, ?_⟩
  · apply (p360CompletedGraph (fun _ => True) 0 32400).mpr
    refine ⟨fun _ => 0, trivial, ?_, ?_⟩
    · intro s
      norm_num
    · norm_num
  · apply (graphOnImage _ (literalTest 0) _ _).mp
    rw [p360ReferenceGraph]
  · rw [p360ReferenceGraph]
    norm_num

#print axioms literalDifference
#print axioms graphOnImage
#print axioms varyingWitness
#print axioms cardinalWitness
#print axioms freeRegister

end Storage360

theorem generalizedResult : ∀ p : WholeReference.Parameter,
    PlanGraph.Strict.AllFeasible (WholeReference.model p) (Storage360.generalized p) := Storage360.graph

theorem strictResult : ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p360Par) (Storage360.literal p360Par) :=
  Storage360.literalDifference

#print axioms generalizedResult

#print axioms strictResult
end

