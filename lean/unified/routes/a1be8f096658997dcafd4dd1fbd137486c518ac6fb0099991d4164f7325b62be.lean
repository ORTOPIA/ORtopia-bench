import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
namespace Pipeline
open PipelineInitializationScopes MeasureTheory
open scoped ENNReal Classical
variable {p : GParam}

/-- The empty-start variant is useful for checking the Dirac case.
    The full initial-law interface below uses suppliedDayOne. -/
def general (p : GParam) := PipelineInitializationScopes.model .emptyDayOne .nonnegative p
def valid (s : State p) : Prop := 0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i
def net (s : State p) (z : ℝ) := s.1+(if h : 0<p.lead then s.2 ⟨0,h⟩ else 0)-z
def step (s : State p) (q z : ℝ) : State p :=
  (max (net s z) 0, fun i => if h : i.val+1<p.lead then s.2 ⟨i.val+1,h⟩ else q)
def bill (d : Input p) (s : State p) (t : Nat) (z : ℝ) : ℝ≥0∞ :=
  if t<p.lead then 0 else ENNReal.ofReal (d.holding*max (net s z) 0+d.lost*max (-net s z) 0)
def tail (d : Input p) (u : Policy p) : Nat → Nat → State p → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, t, s =>
    let afterOrder := fun q : ℝ => ∫⁻ z, bill d s t z + tail d u n (t+1) (step s q z) ∂d.demand
    if h : t<p.horizon then ∫⁻ q, afterOrder q ∂(u.orders ⟨t,h⟩ s) else afterOrder 0
def root (p : GParam) : State p := (0,fun _ => 0)
theorem inductionTail (d : GInput p) (u : GPlan p) (f : Nat → Nat → State p → ℝ≥0∞)
    (initial : State p)
    (zero : ∀ t s, f 0 t s = 0)
    (stepEq : ∀ n t s, f (n+1) t s =
       let afterOrder := fun q : ℝ => ∫⁻ z, bill d s t z + f n (t+1) (step s q z) ∂d.demand
       if h : t<p.horizon then ∫⁻ q, afterOrder q ∂(u.orders ⟨t,h⟩ s) else afterOrder 0) :
    f (p.horizon+p.lead) 0 initial = tail d u (p.horizon+p.lead) 0 initial := by
  suffices f = tail d u by rw [this]
  funext n t s
  induction n generalizing t s with
  | zero => rw [zero,tail]
  | succ n ih =>
    rw [stepEq,tail]
    simp only [ih]
theorem formula (d : GInput p) (u : GPlan p) :
    (general p).value d u = tail d u (p.horizon+p.lead) 0 (root p) := by
  unfold general PipelineInitializationScopes.model
  dsimp only
  apply inductionTail
  · exact fun _ _ => rfl
  · exact fun _ _ _ => rfl
def complete (x : GPlan p) : GPlan p :=
  ⟨fun t s => if valid s then x.orders t s else Measure.dirac 0⟩

def table (d : GInput p) (x : GPlan p) (t : Nat) :=
  tail d x (p.horizon + p.lead - t) t
def stock (d : GInput p) : GInput p := {d with first := root p}
theorem support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ {x | x < 0}).toReal = 0 ↔ ∀ᵐ q ∂μ, 0 ≤ q := by
  rw [ae_iff]
  simp only [not_le,ENNReal.toReal_eq_zero_iff,measure_ne_top,or_false]
theorem full (d : GInput p) (x : GPlan p)
    (h : (general p).feasible d x) (t : Fin p.horizon) (s : State p) :
    IsProbabilityMeasure (x.orders t s) ∧ ∀ᵐ q ∂(x.orders t s), 0 ≤ q := (h t).2 s

theorem good : MeasurableSet {s : State p | valid s} := by
  unfold valid
  rw [Set.setOf_and,Set.setOf_forall]
  refine (measurableSet_le measurable_const measurable_fst).inter (MeasurableSet.iInter ?_)
  intro i
  refine measurableSet_le measurable_const ?_
  have m : Measurable (fun s : State p => s.2) := measurable_snd
  simpa only [Function.comp_def] using (measurable_pi_apply i).comp m

/-- Probability kernels on the real line are measurable if their CDFs are
measurable at every threshold. -/
def CdfLaw (p : GParam) : Prop :=
  ∀ f : State p → Measure ℝ, (∀ s, IsProbabilityMeasure (f s)) →
    (∀ a, Measurable (fun s => (f s (Set.Iic a)).toReal)) →
    ∀ A : Set ℝ, MeasurableSet A → Measurable (fun s => f s A)


/-- Half-lines generate the Borel sets. No assumption on atoms of the
    ordering kernel or on the support of the demand law is required. -/
theorem cdf_measurable (p : GParam) : CdfLaw p := by
  intro f hp hc A hA
  letI : ∀ s, IsProbabilityMeasure (f s) := hp
  refine MeasurableSpace.induction_on_inter
    (C := fun B => Measurable (fun s => f s B))
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_ ?_ ?_ hA
  · simp only [measure_empty, measurable_const]
  · rintro B ⟨a,rfl⟩
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using (hc a).ennreal_ofReal
  · intro B hB ih
    have e : (fun s => f s Bᶜ) = (fun _ => (1 : ℝ≥0∞)) - fun s => f s B := by
      funext s
      rw [measure_compl hB (measure_ne_top _ _),measure_univ,Pi.sub_apply]
    rw [e]
    exact Measurable.sub measurable_const ih
  · intro g disj meas ih
    simp_rw [measure_iUnion disj meas]
    exact Measurable.ennreal_tsum ih

theorem preserves {s : State p} (hs : valid s) {q : ℝ} (hq : 0 ≤ q) (z : ℝ) :
    valid (step s q z) := by
  refine ⟨le_max_right _ _,?_⟩
  intro i
  dsimp only [step]
  split
  · exact hs.2 _
  · exact hq

theorem recur (d : GInput p) (x : GPlan p) (t : Fin p.horizon) (s : State p) :
    table d x t.val s =
      ∫⁻ q, ∫⁻ z, bill d s t.val z +
        table d x (t.val+1) (step s q z) ∂d.demand ∂x.orders t s := by
  have e : p.horizon + p.lead - t.val = (p.horizon + p.lead - (t.val+1)) + 1 := by omega
  unfold table
  rw [e,tail,dif_pos t.isLt]

theorem runout (d : GInput p) (x : GPlan p) (t : Nat)
    (ht : p.horizon ≤ t ∧ t < p.horizon + p.lead) (s : State p) :
    table d x t s =
      ∫⁻ z, bill d s t z + table d x (t+1) (step s 0 z) ∂d.demand := by
  have e : p.horizon + p.lead - t = (p.horizon + p.lead - (t+1)) + 1 := by omega
  unfold table
  rw [e,tail,dif_neg (not_lt_of_ge ht.1)]

theorem terminal (d : GInput p) (x : GPlan p) (s : State p) :
    table d x (p.horizon+p.lead) s = 0 := by
  rw [table,Nat.sub_self,tail]

theorem forward (d : GInput p) (ha : (general p).accepts d) (x : GPlan p)
    (hx : (general p).feasible d x) : (submitted p).feasible (stock d) (x,table d x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    constructor
    · intro s _
      haveI := (full d x hx t s).1
      exact ⟨this,(support _).mpr (full d x hx t s).2⟩
    · intro a
      have m : Measurable (fun s => (x.orders t s (Set.Iic a)).toReal) :=
        ((hx t).1 _ measurableSet_Iic).ennreal_toReal
      exact Measurable.ite good m measurable_const
  · exact fun s _ => terminal d x s
  · exact fun t s _ => recur d x t s
  · exact fun t ht s _ => runout d x t ht s

theorem back (law : CdfLaw p) (d : GInput p) (x : (submitted p).Raw (stock d))
    (hx : (submitted p).feasible (stock d) x) : (general p).feasible d (complete x.1) := by
  intro t
  have prob (s : State p) : IsProbabilityMeasure ((complete x.1).orders t s) ∧
      ∀ᵐ q ∂((complete x.1).orders t s), 0 ≤ q := by
    dsimp only [complete]
    split
    · next h =>
        obtain ⟨u,v⟩ := (hx.1 t).1 s h
        haveI := u
        exact ⟨u,(support _).mp v⟩
    · exact ⟨inferInstance,by simp [ae_dirac_eq]⟩
  refine ⟨law _ (fun s => (prob s).1) ?_,prob⟩
  intro a
  let f := fun s : State p => if valid s then (x.1.orders t s (Set.Iic a)).toReal else 0
  have m : Measurable f := by
    convert (hx.1 t).2 a using 1
    funext s
    by_cases hs : valid s
    · exact (if_pos hs).trans (if_pos (show s.1 ≥ 0 ∧ ∀ i, s.2 i ≥ 0 from hs)).symm
    · exact (if_neg hs).trans (if_neg (show ¬ (s.1 ≥ 0 ∧ ∀ i, s.2 i ≥ 0) from hs)).symm
  have c : Measurable (fun _ : State p => (Measure.dirac (0:ℝ) (Set.Iic a)).toReal) := measurable_const
  have b : Measurable (fun s => if valid s then f s else (Measure.dirac (0:ℝ) (Set.Iic a)).toReal) :=
    Measurable.ite good m c
  convert b using 1
  funext s
  by_cases h : valid s <;> simp [complete,h,f]


/-- Uniqueness of the submitted cost table on physical states. Neither
    unreachable states nor post-terminal private entries affect cost. -/
theorem same (d : GInput p) (x : (submitted p).Raw (stock d))
    (hx : (submitted p).feasible (stock d) x) (n t : Nat) (s : State p)
    (hs : valid s) (sum : t+n = p.horizon+p.lead) :
    x.2 t s = table d (complete x.1) t s := by
  induction n generalizing t s with
  | zero =>
    have e : t = p.horizon+p.lead := by omega
    rw [e,terminal]
    exact hx.2.1 s hs
  | succ n ih =>
    have rem : t+1+n = p.horizon+p.lead := by omega
    by_cases ht : t < p.horizon
    · let j : Fin p.horizon := ⟨t,ht⟩
      have hj : x.2 t s = ∫⁻ q, ∫⁻ z, bill d s t z +
          x.2 (t+1) (step s q z) ∂d.demand ∂x.1.orders j s := hx.2.2.1 j s hs
      change x.2 t s = table d (complete x.1) j.val s
      rw [hj,recur]
      have e : (complete x.1).orders j s = x.1.orders j s := if_pos hs
      rw [e]
      obtain ⟨u,v⟩ := (hx.1 j).1 s hs
      haveI := u
      apply lintegral_congr_ae
      apply ((support _).mp v).mono
      intro q hq
      apply lintegral_congr_ae
      apply Filter.eventually_of_forall
      intro z
      exact congrArg (bill d s t z + ·) (ih (t+1) _ (preserves hs hq z) rem)
    · have h : p.horizon ≤ t ∧ t < p.horizon+p.lead := by omega
      have hj : x.2 t s = ∫⁻ z, bill d s t z +
          x.2 (t+1) (step s 0 z) ∂d.demand := hx.2.2.2 t h s hs
      rw [hj,runout d _ t h]
      apply lintegral_congr_ae
      apply Filter.eventually_of_forall
      intro z
      exact congrArg (bill d s t z + ·) (ih (t+1) _ (preserves hs le_rfl z) rem)

theorem start (d : GInput p) (x : GPlan p) :
    (general p).value d x = table d x 0 (root p) := by
  rw [formula]
  simp only [table,Nat.sub_zero]
theorem idem (x : GPlan p) : complete (complete x) = complete x := by
  unfold complete
  congr 1
  funext t s
  split <;> simp_all
end Pipeline
open Pipeline

/-- The business observation is a kernel on nonnegative states. We use
    the same canonical value outside this state space for both sides.
    The submitted initial law receives the Dirac encoding at zero.
    This theorem compares kernels, not individual uniform random seeds. -/
theorem emptyStart (p : GParam) : PlanGraph.Equivalent
    {general p with observe := fun d x => complete ((general p).observe d x)}
    {submitted p with
      Raw := fun d => (submitted p).Raw (stock d)
      feasible := fun d => (submitted p).feasible (stock d)
      observe := fun d x => complete ((submitted p).observe (stock d) x)
      value := fun d => (submitted p).value (stock d)} := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨_,forward d h x hx,rfl,(start d x).symm⟩
  · intro d h x hx
    exact ⟨_,back (cdf_measurable p) d x hx,idem _,(start d _).trans
      (same d x hx (p.horizon+p.lead) 0 (root p) ⟨le_rfl,fun _ => le_rfl⟩
        (Nat.zero_add _)).symm⟩

namespace Pipeline
open PipelineInitializationScopes MeasureTheory
open scoped ENNReal Classical
variable {p : GParam}

/-- One shared external distribution for the joint on-hand inventory
    and entire pipeline. It is never selected by the ordering policy. -/
structure Instance (p : GParam) where
  holding : ℝ
  lost : ℝ
  demand : Measure ℝ
  initial : Measure (State p)

def atState (a : Instance p) (s : State p) : GInput p :=
  ⟨a.holding,a.lost,a.demand,s⟩
def base (a : Instance p) := atState a (root p)
def supplied (p : GParam) := PipelineInitializationScopes.model .suppliedDayOne .nonnegative p

/-- Both feasibility predicates are independent of the initial state.
    In particular the same table and policy are used in every integrand. -/
theorem independent (a : Instance p) (s : State p) (x : GPlan p)
    (y : (submitted p).Raw (base a)) :
    ((supplied p).feasible (atState a s) x ↔ (supplied p).feasible (base a) x) ∧
    ((submitted p).feasible (atState a s) y ↔ (submitted p).feasible (base a) y) :=
  ⟨Iff.rfl,Iff.rfl⟩

def domain (a : Instance p) : Prop :=
  (general p).accepts (base a) ∧ IsProbabilityMeasure a.initial ∧
  ∀ᵐ s ∂a.initial, valid s

theorem acceptsAt (a : Instance p) (ha : domain a) :
    ∀ᵐ s ∂a.initial, (supplied p).accepts (atState a s) := by
  obtain ⟨⟨u,v,h,l,b,c,m,f,_⟩,_,ok⟩ := ha
  exact ok.mono (fun s hs => ⟨u,v,h,l,b,c,m,f,hs⟩)

def reference (p : GParam) : ModelJudge.Model (Instance p) (GPlan p) ℝ≥0∞ where
  Raw := fun a => (supplied p).Raw (base a)
  accepts := domain
  feasible := fun a x => (supplied p).feasible (base a) x
  observe := fun a x => complete ((supplied p).observe (base a) x)
  value := fun a x => ∫⁻ s, (supplied p).value (atState a s) x ∂a.initial
  sense := (supplied p).sense

/-- The final submission's root clause additionally fixes the empty
    start on its special one-slot, equiprobable two-point demand family.
    The full law theorem below does not rely on this restriction. -/
def rootClause (a : Instance p) : Prop :=
  p.lead = 1 → ∀ b : ℝ, 0 < b →
    a.demand = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac b) →
    a.initial = Measure.dirac (root p)

def candidate (p : GParam) : ModelJudge.Model (Instance p) (GPlan p) ℝ≥0∞ where
  Raw := fun a => (submitted p).Raw (base a)
  accepts := fun a => domain a ∧ rootClause a
  feasible := fun a y => (submitted p).feasible (base a) y
  observe := fun a y => complete ((submitted p).observe (base a) y)
  value := fun a y => ∫⁻ s, (submitted p).value (atState a s) y ∂a.initial
  sense := (submitted p).sense

theorem suppliedValue (a : Instance p) (s : State p) (x : GPlan p) :
    (supplied p).value (atState a s) x = table (base a) x 0 s := by
  rw [table,Nat.sub_zero]
  unfold supplied PipelineInitializationScopes.model
  dsimp only
  apply inductionTail
  · exact fun _ _ => rfl
  · exact fun _ _ _ => rfl

theorem diracValues (a : Instance p) (s : State p) (x : GPlan p)
    (y : (candidate p).Raw a) :
    (reference p).value {a with initial := Measure.dirac s} x =
      (supplied p).value (atState a s) x ∧
    (candidate p).value {a with initial := Measure.dirac s} y =
      (submitted p).value (atState a s) y := by
  exact ⟨lintegral_dirac s (fun z => (supplied p).value (atState a z) x),
    lintegral_dirac s (fun z => (submitted p).value (atState a z) y)⟩

/-- Both sides integrate the cost of exactly one policy against the
    same exogenous initial law. No finite-support or moment condition
    is imposed on initial inventory. -/
theorem allLaws (p : GParam) : PlanGraph.Equivalent (reference p) (candidate p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a h x hx
    refine ⟨(x,table (base a) x),forward (base a) h.1 x hx,rfl,?_⟩
    apply lintegral_congr_ae
    exact Filter.eventually_of_forall (fun s => (suppliedValue a s x).symm)
  · intro a h y hy
    refine ⟨_,back (cdf_measurable p) (base a) y hy,idem _,?_⟩
    apply lintegral_congr_ae
    apply h.2.2.mono
    intro s hs
    exact (suppliedValue a s (complete y.1)).trans
      (same (base a) y hy (p.horizon+p.lead) 0 s hs (Nat.zero_add _)).symm
end Pipeline

/-- The submission manually fixes the initial state in its two-point
    example. Its stated restriction follows as a special case. -/
theorem specialRoot (p : GParam) : PlanGraph.Equivalent
    {reference p with accepts := fun a => domain a ∧ rootClause a} (candidate p) := by
  exact ⟨(allLaws p).1,fun a h => (allLaws p).2 a h.1⟩

/-- Use the reference acceptance domain alone, for all admissible
    lead times, demands and joint distributions of initial stock. -/
theorem effective (p : GParam) : PlanGraph.Equivalent (reference p) (candidate p) :=
  allLaws p
example (p : GParam) : PlanGraph.Equivalent (reference p) (candidate p) := effective p

end
#print axioms emptyStart
#print axioms Pipeline.independent
#print axioms Pipeline.acceptsAt
#print axioms Pipeline.diracValues
#print axioms Pipeline.allLaws
#print axioms specialRoot
#print axioms effective

#check effective
