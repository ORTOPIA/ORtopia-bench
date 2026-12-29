import Delay

/-! P0468. Distinguish pointwise evaluation, the long-run limit, and
dispatch under the within-episode rule. All comparisons below retain
the feasible relation of the given candidate verbatim. -/

open MeasureTheory LearningQueues.JointInput LearningQueues.JointInput.Revenue
open scoped BigOperators ENNReal Classical
open Queue468 Joint468 Delayed468

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

namespace Policy468

/-- For positive cardinalities the manuscript and the reference text
    require precisely this range. No sampled instances are needed. -/
theorem network_iff (I J : Nat) (hI : 0 < I) (hJ : 0 < J) :
    I*J > I+J-1 ↔ 2 ≤ I ∧ 2 ≤ J := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have he : I = 1 := by omega
      rw [he, one_mul] at h
      omega
    · by_contra hn
      have he : J = 1 := by omega
      rw [he, mul_one] at h
      omega
  · rintro ⟨hi,hj⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hI.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    have hp : 0 < a*b := Nat.mul_pos (by omega) (by omega)
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

theorem one_type_excluded (J : Nat) : ¬ 1*J > 1+J-1 := by
  rw [one_mul]
  omega

abbrev P := q468_parameter Ω
abbrev D := WholeReference.Input P
abbrev A := WholeReference.Plan P
abbrev C := WholeReference.Rule P
abbrev R := WholeReference.JointRun e

/-- Changing the evaluation time does not change the joint noise,
    the physical trajectory, or the controller. -/
def atTime (t : ℝ) : D := ⟨q468_data, some e, some t⟩
def earlyRun : R := ⟨rule P, trace X law, none⟩
def earlyPlan : A := ⟨some (rule P), none⟩

lemma acceptTime (t : ℝ) (ht : 0 < t) : Ref.accepts (atTime t) := by
  have h := Queue468.accepted
  change 0 < q468_network.order ∧ 0 ≤ q468_data.epsilon ∧
    (∀ i j, 0 ≤ q468_data.trueMean i j ∧ q468_data.trueMean i j ≤ 1) ∧
    WholeReference.validNoise e ∧ ∀ b : ℝ, none = some b → 0 < b at h
  change 0 < q468_network.order ∧ 0 ≤ q468_data.epsilon ∧
    (∀ i j, 0 ≤ q468_data.trueMean i j ∧ q468_data.trueMean i j ≤ 1) ∧
    WholeReference.validNoise e ∧ ∀ b : ℝ, some t = some b → 0 < b
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun b he => Option.some.inj he ▸ ht⟩

lemma noCompletions (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (i j : Mark) :
    expected (trace X law) i j t = 0 := by
  rw [shifted _ _ _ _ _ ht.le, show lag t = 0 from max_eq_left (sub_nonpos.mpr hu)]
  have hz : (fun w => (count X (Queue468.q468_run X law).dispatch i j 0 w : ℝ)) =ᵐ[X.law]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [initially_empty X (Queue468.q468_run X law).dispatch i j] with w hw
    simp [hw]
  unfold expected
  rw [integral_congr_ae hz, integral_zero]

theorem pointwise_zero (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    Ref.accepts (atTime t) ∧ PlanGraph.Reachable Ref (atTime t) earlyPlan 0 := by
  let z : WholeReference.Raw (atTime t) := Sum.inr ⟨e,earlyRun⟩
  refine ⟨acceptTime t ht, z, ?_, rfl, ?_⟩
  · change WholeReference.jointOK (atTime t) e earlyRun
    exact ⟨rfl,observable e law,steady X law,cap X law,ht⟩
  · change cumulative (trace X law) t / t = 0
    simp [cumulative, noCompletions t ht hu]

theorem two_evaluations :
    q468_data.algo = .ucb ∧
    earlyPlan.controller = plan.controller ∧
    Ref.accepts (atTime (1/2)) ∧
    PlanGraph.Reachable Ref (atTime (1/2)) earlyPlan 0 ∧
    Ref.accepts (q468_input e) ∧
    PlanGraph.Reachable Ref (q468_input e) plan (3/8) ∧
    longRun (trace X law) (3/8) ∧ (0:ℝ) < 3/8 := by
  obtain ⟨ha,hr⟩ := pointwise_zero (1/2) (by norm_num) (by norm_num)
  refine ⟨rfl,rfl,ha,hr,Queue468.accepted,Delayed468.reachable,?_,by norm_num⟩
  rw [← q468_diagonal_value]
  exact q468_payoff_from_lines (trace X law) q468_diagonal (rates X law)

/-- On the first half-unit, there is a positive-probability event where
    a given immediate-start trace must differ from the delayed rule.
    No assumption on optimal flow, stability, or other reported data. -/
def miss (r : Run X) (u : C) : Set Ω :=
  {w | u (1/2) (WholeReference.seen e r (1/2) w) (0:Fin 2) 0 ≠
    rule P (1/2) (WholeReference.seen e r (1/2) w) (0:Fin 2) 0}

theorem positive_difference (r : Run X) (u : C)
    (ha : WholeReference.adapted e r u) (hw : within r) :
    0 < X.law solo ∧ X.law solo ≤ X.law (miss r u) := by
  refine ⟨Delayed468.positive, measure_mono_ae ?_⟩
  filter_upwards [firstEvent,hw,ha.2] with w hfirst hwi hobs
  intro hs
  obtain ⟨hf,ht⟩ := hfirst hs
  obtain ⟨j,hj⟩ := hwi (0:Fin 2) 0
  obtain ⟨z,hz,_,he⟩ := hj (fun i n hi => Or.inl (hf i n hi))
  have hle : z.time ≤ 1/2 := he.trans_le ht
  change u (1/2) (WholeReference.seen e r (1/2) w) (0:Fin 2) 0 ≠
    rule P (1/2) (WholeReference.seen e r (1/2) w) (0:Fin 2) 0
  rw [hobs _ (by norm_num) (0:Fin 2) 0, noStart, hz]
  simpa [WholeReference.started] using hle

theorem controller_exclusion (r : Run X) (u : C)
    (ha : WholeReference.adapted e r u) (hw : within r) :
    u ≠ rule P := by
  intro he
  have hm := positive_difference r u ha hw
  have hpos := hm.1.trans_le hm.2
  simp [miss,he] at hpos

/-- Check the given feasible relation, irrespective of its hidden state.
    Only a physical trace obeying 'within' and a truthful public controller
    are required. The objective and any auxiliary flow report are arbitrary. -/
def runsWithin (m : SubmissionModel Ω) (d : D) : Prop :=
  ∀ z : m.Raw d, m.feasible d z →
    ∃ (r : Run X) (u : C), (m.observe d z).controller = some u ∧
      WholeReference.adapted e r u ∧ within r

/-- Sufficient implementation contract for a joint run on this same
    environment, both at any evaluation time and at the limit. -/
def atHorizon (t : Option ℝ) : D := ⟨q468_data, some e, t⟩
def jointImplementation (m : SubmissionModel Ω) (t : Option ℝ) : Prop :=
  ∀ z : m.Raw (atHorizon t), m.feasible (atHorizon t) z →
    ∃ r : R, WholeReference.jointOK (atHorizon t) e r ∧ within r.trace ∧
      (m.observe (atHorizon t) z).controller = some r.controller

lemma via_jointOK (m : SubmissionModel Ω) (t : Option ℝ)
    (h : jointImplementation m t) : runsWithin m (atHorizon t) := by
  intro z hz
  obtain ⟨r,hok,hw,hu⟩ := h z hz
  exact ⟨r.trace, r.controller, hu, hok.2.1, hw⟩

theorem no_raw_lift (m : SubmissionModel Ω) (d : D) (h : runsWithin m d)
    (z : m.Raw d) (hz : m.feasible d z) :
    (m.observe d z).controller ≠ some (rule P) := by
  obtain ⟨r,u,hu,ha,hw⟩ := h z hz
  intro hobs
  exact controller_exclusion r u ha hw (Option.some.inj (hu.symm.trans hobs))

theorem no_plan (m : SubmissionModel Ω) (d : D) (h : runsWithin m d)
    (a : A) (ha : a.controller = some (rule P)) (v : ℝ) :
    ¬ PlanGraph.Reachable m d a v := by
  rintro ⟨z,hz,hp,_⟩
  exact no_raw_lift m d h z hz ((congrArg WholeReference.Plan.controller hp).trans ha)

theorem separate (m : SubmissionModel Ω) (d : D) (h : runsWithin m d)
    (a : A) (ha : a.controller = some (rule P)) (v : ℝ)
    (hd : Ref.accepts d) (hr : PlanGraph.Reachable Ref d a v) :
    ¬ PlanGraph.Strict.AllFeasible Ref m := by
  intro he
  exact no_plan m d h a ha v (((PlanGraph.Strict.allFeasible_iff.mp he).2 d hd a v).mp hr)

theorem unmodified_long (m : SubmissionModel Ω)
    (h : runsWithin m (q468_input e)) :
    (∀ v, ¬ PlanGraph.Reachable m (q468_input e) plan v) ∧
    ¬ PlanGraph.Strict.AllFeasible Ref m :=
  ⟨no_plan m _ h plan rfl, separate m _ h plan rfl (3/8)
    Queue468.accepted Delayed468.reachable⟩

theorem unmodified_pointwise (m : SubmissionModel Ω) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (h : runsWithin m (atTime t)) :
    (∀ v, ¬ PlanGraph.Reachable m (atTime t) earlyPlan v) ∧
    ¬ PlanGraph.Strict.AllFeasible Ref m := by
  obtain ⟨ha,hr⟩ := pointwise_zero t ht hu
  exact ⟨no_plan m _ h earlyPlan rfl, separate m _ h earlyPlan rfl 0 ha hr⟩

theorem both_branches (m : SubmissionModel Ω)
    (hLong : jointImplementation m none)
    (hEarly : jointImplementation m (some (1/2))) :
    ¬ PlanGraph.Strict.AllFeasible Ref m ∧
    (∀ v, ¬ PlanGraph.Reachable m (q468_input e) plan v) ∧
    (∀ v, ¬ PlanGraph.Reachable m (atTime (1/2)) earlyPlan v) := by
  have hl := unmodified_long m (via_jointOK m _ hLong)
  have hs := unmodified_pointwise m (1/2) (by norm_num) (by norm_num) (via_jointOK m _ hEarly)
  exact ⟨hl.2, hl.1, hs.1⟩

/-- A direct unconditional statement about the existing reference:
    its joint branch accepts an algorithm-tagged run which cannot be
    implemented by the within-episode immediate-start rule. -/
theorem reference_allows_delay :
    q468_data.algo = .ucb ∧ WholeReference.jointOK (q468_input e) e joint ∧
    ¬ within joint.trace ∧ ¬ runsWithin Ref (q468_input e) ∧
    ¬ runsWithin Ref (atTime (1/2)) := by
  have hj : WholeReference.jointOK (q468_input e) e joint :=
    ⟨rfl,observable e law,steady X law,cap X law,rates X law,
     q468_payoff_from_lines (trace X law) q468_diagonal (rates X law)⟩
  refine ⟨rfl,hj,?_,?_,?_⟩
  · intro hw
    exact controller_exclusion joint.trace joint.controller hj.2.1 hw rfl
  · intro hw
    exact (unmodified_long Ref hw).1 _ Delayed468.reachable
  · intro hw
    exact (unmodified_pointwise Ref (1/2) (by norm_num) (by norm_num) hw).1 _
      (pointwise_zero _ (by norm_num) (by norm_num)).2

#print axioms Policy468.network_iff
#print axioms Policy468.two_evaluations
#print axioms Policy468.positive_difference
#print axioms Policy468.no_raw_lift
#print axioms Policy468.unmodified_long
#print axioms Policy468.unmodified_pointwise
#print axioms Policy468.both_branches
#print axioms Policy468.reference_allows_delay
end Policy468
end
