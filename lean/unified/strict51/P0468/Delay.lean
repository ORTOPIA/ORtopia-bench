import Bridge

/-!
No optimality condition is required for this second comparison. Delay
all starts by one physical time unit, keeping the original routing. This
is a feasible reference policy. The immediate-start clause of the
manuscript rules it out on a positive-probability, one-arrival event.
-/
open MeasureTheory Filter LearningQueues.JointInput LearningQueues.JointInput.Revenue
open scoped BigOperators ENNReal Topology Classical
open Queue468 Joint468
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Delayed468
variable {Y : Type} [MeasurableSpace Y]

def starts (x : Process q468_data Y) : Dispatch q468_network Y :=
  fun i n w => some ⟨i,n,x.arrival i n w + 1⟩

lemma legal (x : Process q468_data Y) (hc : Clock x) : physical x (starts x) := by
  filter_upwards [hc.prior] with w hn
  intro i n z hz
  have he : (⟨i,n,x.arrival i n w + 1⟩ : Start q468_network) = z := Option.some.inj hz
  subst z
  refine ⟨le_add_of_nonneg_right zero_le_one, ?_, ?_⟩
  · intro i' n' z' hz' hj hk
    have he' : (⟨i',n',x.arrival i' n' w + 1⟩ : Start q468_network) = z' :=
      Option.some.inj hz'
    subst z'
    exact ⟨hj,hk⟩
  · intro k hk
    change n = k+1 at hk
    subst n
    refine ⟨i,k,⟨i,k,x.arrival i k w + 1⟩,rfl,rfl,rfl,?_⟩
    change x.arrival i k w + 1 + x.duration i k w ≤ x.arrival i (k+1) w + 1
    linarith [hn i k]

def lag (t : ℝ) := max 0 (t-1)
lemma nonneg (t : ℝ) : 0 ≤ lag t := le_max_left _ _
lemma lag_le {t : ℝ} (h : 0 ≤ t) : lag t ≤ t := max_le h (by linarith)

lemma sameCounts (x : Process q468_data Y) (i j : Mark) (t : ℝ) (ht : 0 ≤ t) :
    (fun w => (count x (starts x) i j t w : ℝ)) =ᵐ[x.law]
      (fun w => (count x (q468_dispatch x) i j (lag t) w : ℝ)) := by
  filter_upwards [x.paths] with w hp
  simp only [count]
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext k
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_range,Finset.mem_range,
     (hp i).2.2.2 t ht k,(hp i).2.2.2 _ (nonneg t) k]
  have ha := ((hp i).2.1 k).1
  have hd := (hp i).2.2.1 k
  have existsRight {α : Type} {b : α} {p : α → Prop} : (∃ z, b=z ∧ p z) ↔ p b :=
    ⟨fun ⟨_,h,hp⟩ => h.symm ▸ hp, fun h => ⟨b,rfl,h⟩⟩
  simp only [completed,starts,q468_dispatch,Option.some.injEq,existsRight,finish]
  unfold lag
  by_cases h : 0 ≤ t - 1
  · rw [max_eq_right h]
    exact ⟨fun ⟨_,he,_,hf⟩ => ⟨by linarith,he,by linarith,by linarith⟩,
      fun ⟨_,he,_,hf⟩ => ⟨by linarith,he,by linarith,by linarith⟩⟩
  · rw [max_eq_left (le_of_not_ge h)]
    exact ⟨fun ⟨_,_,_,hf⟩ => False.elim (by linarith),
      fun ⟨he,_⟩ => False.elim (by linarith)⟩

def trace (x : Process q468_data Y) (hc : Clock x) : Run x where
  dispatch := starts x
  legal := legal x hc
  integrable := fun i j t ht =>
    ((Queue468.q468_run x hc).integrable i j _ (nonneg t)).congr (sameCounts x i j t ht).symm

lemma shifted (x : Process q468_data Y) (hc : Clock x) (i j : Mark) (t : ℝ) (ht : 0 ≤ t) :
    expected (trace x hc) i j t = expected (Queue468.q468_run x hc) i j (lag t) :=
  integral_congr_ae (sameCounts x i j t ht)

lemma lag_large : Tendsto lag atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+1)] with t ht
  exact le_trans (by linarith : b ≤ t-1) (le_max_right _ _)

lemma steady (x : Process q468_data Y) (hc : Clock x) : stable (trace x hc) := by
  intro i
  obtain ⟨b,h⟩ := Queue468.q468_stable x hc i
  refine ⟨b+1,?_⟩
  apply ((h.comp lag_large).add_const 1).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  simp only [Function.comp_apply,shifted x hc _ _ t (by linarith : 0 ≤ t)]
  have he : lag t = t-1 := max_eq_right (by linarith)
  change 1 * lag t - _ + 1 = 1 * t - _
  rw [he]; ring

lemma cap (x : Process q468_data Y) (hc : Clock x) : workload (trace x hc) := by
  intro j t ht
  simp only [shifted x hc _ _ t ht]
  exact (Queue468.q468_workload x hc j (lag t) (nonneg _)).trans
    (mul_le_mul_of_nonneg_right (lag_le ht) (by norm_num [q468_data]))

lemma rates (x : Process q468_data Y) (hc : Clock x) :
    lineLimits (trace x hc) q468_diagonal := by
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨b,hb⟩ := steady x hc i
    have h := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub (hb.div_atTop tendsto_id)
    rw [sub_zero] at h
    simp only [q468_diagonal,if_pos rfl]
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hp (j : Mark) : expected (trace x hc) i j t =
        if i = j then lag t - bmass (lag t) else 0 := by
      rw [shifted x hc i j t ht.le,Queue468.q468_expected x hc i j _ (nonneg t)]
    simp [hp,q468_data,sub_div,div_self ht.ne']
  · simp only [q468_diagonal,if_neg hij]
    have hz : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    apply hz.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [shifted x hc i j t ht,Queue468.q468_expected x hc i j _ (nonneg t),
      if_neg hij,zero_div]

def rule (p : WholeReference.Parameter) : WholeReference.Rule p := fun t h i n =>
  if 0 ≤ h.2.1 i n ∧ h.2.1 i n + 1 ≤ t then some ⟨i,n,h.2.1 i n + 1⟩ else none

lemma ruleMeas (p : WholeReference.Parameter) (t : ℝ) (i : WholeReference.Agent p)
    (n : ℕ) (j : WholeReference.Agent p) (k : ℕ) :
    MeasurableSet {h : WholeReference.Seen p | ∃ z, rule p t h i n = some z ∧
      z.server = j ∧ z.slot = k} := by
  have hm : Measurable (fun h : WholeReference.Seen p => h.2.1 i n) :=
    (measurable_pi_apply n).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have he : {h : WholeReference.Seen p | ∃ z, rule p t h i n = some z ∧
      z.server = j ∧ z.slot = k} =
    {h : WholeReference.Seen p | 0 ≤ h.2.1 i n} ∩ {h | h.2.1 i n + 1 ≤ t} ∩
    {_h | i = j ∧ n = k} := by
    ext h
    by_cases ha : 0 ≤ h.2.1 i n ∧ h.2.1 i n + 1 ≤ t <;> simp [rule,ha]
  rw [he]
  apply MeasurableSet.inter ((measurableSet_le measurable_const hm).inter
    (measurableSet_le (hm.add measurable_const) measurable_const))
  by_cases hij : i = j ∧ n = k <;> simp [hij]

lemma observable (env : Env Y) (hc : Clock env.process) :
    WholeReference.adapted env (trace env.process hc) (rule (q468_parameter Y)) := by
  constructor
  · exact fun t _ i n j k => ruleMeas _ t i n j k
  filter_upwards [env.process.paths] with w hw
  intro t _ i n
  let a := env.process.arrival i n w
  let v := if a ≤ t then a else -1
  change (if 0 ≤ v ∧ v+1 ≤ t then some (⟨i,n,v+1⟩ : Start q468_network) else none) =
    (if a+1 ≤ t then some (⟨i,n,a+1⟩ : Start q468_network) else none)
  have ha : 0 < a := ((hw i).2.1 n).1
  by_cases hat : a ≤ t
  · simp [v,hat,ha.le]
  · simp [v,hat,show ¬a+1 ≤ t by linarith]

def joint : WholeReference.JointRun e where
  controller := rule (q468_parameter Ω)
  trace := trace X law
  limits := some q468_diagonal

abbrev Ref := WholeReference.model (q468_parameter Ω)
def plan : WholeReference.Plan (q468_parameter Ω) :=
  ⟨some (rule (q468_parameter Ω)),some q468_diagonal⟩

lemma reachable : PlanGraph.Reachable Ref (q468_input e) plan (3/8) := by
  let z : WholeReference.Raw (q468_input e) := Sum.inr ⟨e,joint⟩
  refine ⟨z,?_,rfl,q468_diagonal_value⟩
  change WholeReference.jointOK (q468_input e) e joint
  exact ⟨rfl,observable e law,steady X law,cap X law,rates X law,
    q468_payoff_from_lines (trace X law) q468_diagonal (rates X law)⟩

/-- The sole customer in (0,1/2] is of type zero. This event has strictly
    positive probability. In particular the comparison survives changes of
    a representative on a null event. -/
def goalCount (i : Fin 2) : ℕ := if i.val = 0 then 1 else 0

def window (i : Fin 2) : Window q468_network := ⟨i,0,1/2,goalCount i,le_rfl,by norm_num⟩

def solo : Set Ω := {w | ∀ i : Fin 2,
  X.count i (1/2) w - X.count i 0 w = goalCount i}

lemma positive : 0 < X.law solo := by
  have h := X.increments 2 window (fun i j hij => Or.inl hij)
  change X.law solo = _ at h
  rw [h,ENNReal.ofReal_pos,Fin.prod_univ_two]
  simp only [window,poissonMass,q468_data]
  positivity

def first (w : Ω) (i : Mark) (n : ℕ) : Prop :=
  ∀ j k, X.arrival j k w ≤ X.arrival i n w → j=i ∧ k=n

lemma firstEvent : ∀ᵐ w ∂X.law, w ∈ solo →
    first w (0:Fin 2) 0 ∧ X.arrival (0:Fin 2) 0 w ≤ 1/2 := by
  filter_upwards [X.paths] with w hw
  intro he
  have hh (i : Fin 2) : X.count i (1/2) w = goalCount i := by
    have := he i
    rwa [(hw i).1,Nat.sub_zero] at this
  have ht : X.arrival (0:Fin 2) 0 w ≤ 1/2 := by
    apply ((hw (0:Fin 2)).2.2.2 _ (by norm_num) 0).mp
    rw [hh]; decide
  refine ⟨?_,ht⟩
  intro j k hj
  have hk := ((hw j).2.2.2 _ (by norm_num : (0:ℝ) ≤ 1/2) k).mpr (hj.trans ht)
  change Fin 2 at j
  rw [hh] at hk
  fin_cases j
  · change k < 1 at hk
    exact ⟨rfl, by omega⟩
  · change k < 0 at hk
    exact False.elim (Nat.not_lt_zero _ hk)

/-- Only the necessary first-customer consequence of 'within'. There is
    no fixed routing choice or policy class in this condition. The history
    may be arbitrary. Reconstructing the actual starts through time 1/2 is
    the public meaning of the rule. -/
def immediate (d : WholeReference.Input (q468_parameter Ω))
    (p : WholeReference.Plan (q468_parameter Ω)) (_v : ℝ) : Prop :=
  d = q468_input e →
  ∃ (D : Dispatch q468_network Ω) (u : WholeReference.Rule (q468_parameter Ω)),
    p.controller = some u ∧
    ∀ᵐ w ∂X.law, ∀ i n, first w i n →
      (∃ z, D i n w = some z ∧ z.time = X.arrival i n w) ∧
      ∃ h, u (1/2) h i n = WholeReference.started (p:=q468_parameter Ω) (D i n w) (1/2)

lemma noStart (h : WholeReference.Seen (q468_parameter Ω)) (i : Mark) (n : ℕ) :
    rule (q468_parameter Ω) (1/2) h i n = none := by
  unfold rule
  rw [if_neg]
  rintro ⟨h₁,h₂⟩
  linarith

lemma impossible (v : ℝ) : ¬ immediate (q468_input e) plan v := by
  intro hi
  obtain ⟨D,u,hp,hh⟩ := hi rfl
  have he : rule (q468_parameter Ω) = u := Option.some.inj hp
  subst u
  have hn : ∀ᵐ w ∂X.law, w ∉ solo := by
    filter_upwards [firstEvent,hh] with w hw hr
    intro hs
    obtain ⟨hf,ht⟩ := hw hs
    obtain ⟨⟨z,hz,htime⟩,h,hu⟩ := hr _ _ hf
    rw [noStart,hz] at hu
    have hle : z.time ≤ 1/2 := htime.trans_le ht
    simp only [WholeReference.started,if_pos hle] at hu
  rw [ae_iff] at hn
  exact positive.ne' (by simpa using hn)

/-- The selected server cannot be busy when every other customer who has
    already arrived either finished or started on another server. In this
    case the 'within' clause requires an immediate start. The server,
    assignment probabilities and action choice are unrestricted. -/
def within (r : Run X) : Prop :=
  ∀ᵐ w ∂X.law, ∀ i n, ∃ j : Mark,
    (∀ i' n', X.arrival i' n' w ≤ X.arrival i n w →
      (i' = i ∧ n' = n) ∨
      ∃ z, r.dispatch i' n' w = some z ∧ z.time ≤ X.arrival i n w ∧
        (z.server ≠ j ∨ finish X w z ≤ X.arrival i n w)) →
      ∃ z, r.dispatch i n w = some z ∧ z.server = j ∧ z.time = X.arrival i n w

lemma fromWithin (r : Run X) (u : WholeReference.Rule (q468_parameter Ω))
    (hobs : WholeReference.adapted e r u) (hw : within r)
    (a : WholeReference.Plan (q468_parameter Ω)) (ha : a.controller = some u) (v : ℝ) :
    immediate (q468_input e) a v := by
  intro _
  refine ⟨r.dispatch,u,ha,?_⟩
  filter_upwards [hw,hobs.2] with w hw' hobs'
  intro i n hf
  obtain ⟨j,hj⟩ := hw' i n
  obtain ⟨z,hz,_,ht⟩ := hj (fun j k hk => Or.inl (hf j k hk))
  exact ⟨⟨z,hz,ht⟩,WholeReference.seen e r (1/2) w,hobs' _ (by norm_num) i n⟩

lemma noLift (m : SubmissionModel Ω) (v : ℝ) :
    ¬ PlanGraph.Reachable (Bound.restrict m immediate) (q468_input e) plan v := by
  rintro ⟨z,hz,hp,hv⟩
  apply impossible v
  rw [← hp,← hv]
  exact hz.2

end Delayed468

theorem strictNoOptimal468 : ∀ m : Joint468.SubmissionModel Queue468.Ω,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (q468_parameter Queue468.Ω))
      (Bound.restrict m Delayed468.immediate) := by
  intro m h
  exact Delayed468.noLift m _ (((PlanGraph.Strict.allFeasible_iff.mp h).2
    _ Queue468.accepted _ _).mp Delayed468.reachable)

theorem sourceNoOptimal468 :
    Manuscript.Separated (WholeReference.model (q468_parameter Queue468.Ω)) Delayed468.immediate :=
  Manuscript.lift _ _ strictNoOptimal468

theorem executableNoOptimal468 {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input (q468_parameter Queue468.Ω)) X
      (WholeReference.Plan (q468_parameter Queue468.Ω)) ℝ D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (q468_parameter Queue468.Ω))
      (SourceKernel.executable (Manuscript.interpret k Delayed468.immediate) indexedSheet) :=
  sourceNoOptimal468 k

end
#print axioms Delayed468.reachable
#print axioms Delayed468.positive
#print axioms Delayed468.fromWithin
#print axioms strictNoOptimal468
#print axioms executableNoOptimal468
