import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
namespace LostSales
open PlanGraph MeasureTheory PipelineInitializationScopes Classical
open private net first next periodCost expected admissible from SelectedModel
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {p : Parameter} {d : Input p}
def legal (s : State p) : Prop := 0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i
def clamp (s : State p) : {s : State p // legal s} :=
  ⟨(max s.1 0,fun i => max (s.2 i) 0),le_max_right _ _,fun _ => le_max_right _ _⟩
theorem measurable : Measurable (clamp (p := p)) := by
  apply Measurable.subtype_mk
  exact (measurable_fst.max measurable_const).prod_mk (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_snd).max measurable_const)
theorem fixed (s : State p) (h : legal s) : (clamp s).val = s := by
  simp [clamp,max_eq_left h.1,fun i => max_eq_left (h.2 i)]
def project (x : Policy p) : Policy p := ⟨fun t s => x.orders t (clamp s).val⟩
theorem idempotent (x : Policy p) : project (project x) = project x := by
  have e (s : State p) := fixed _ (clamp s).property
  simp [project,e]
theorem support (μ : Measure ℝ) : (∀ᵐ q ∂μ, 0 ≤ q) ↔ μ {q | q < 0} = 0 := by
  simp only [ae_iff,not_le]
abbrev full (p : Parameter) := PipelineInitializationScopes.model .emptyDayOne .nonnegative p
theorem restrictPolicy (x : Policy p) (h : (full p).feasible d x) :
    (submitted p).feasible d x := by
  constructor
  · intro t s _
    exact ⟨((h t).2 s).1,(support _).mp ((h t).2 s).2⟩
  · intro t A hA
    exact ((h t).1 A hA).comp measurable_subtype_coe
theorem extendPolicy (x : Policy p) (h : (submitted p).feasible d x) :
    (full p).feasible d (project x) := by
  intro t
  constructor
  · intro A hA
    exact (h.2 t A hA).comp measurable
  · intro s
    have a := h.1 t _ (clamp s).property
    exact ⟨a.1,(support _).mpr a.2⟩
def start (p : Parameter) : State p := (0,fun _ => 0)
def volumeIn (s : State p) := s.1 + ∑ i, if i.val = 0 then s.2 i else 0
def charge (d : Input p) (s : State p) (t : Nat) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if p.lead ≤ t then
    d.holding*max (volumeIn s-z) 0 + d.lost*max (z-volumeIn s) 0 else 0)
def shift (s : State p) (q z : ℝ) : State p :=
  (max (volumeIn s-z) 0,fun i => if b : i.val+1 < p.lead then s.2 ⟨i.val+1,b⟩ else q)
def future (d : Input p) (r : State p → ℝ≥0∞) (t : Nat) (s : State p) (q : ℝ) :=
  ∫⁻ z, charge d s t z + r (shift s q z) ∂d.demand
def step (d : Input p) (x : Policy p) (n : ℕ) (r : State p → ℝ≥0∞) (s : State p) :=
  let t := p.horizon + p.lead - n - 1
  if t < p.horizon then ∑ i, if i.val = t then ∫⁻ q, future d r t s q ∂x.orders i s else 0
  else future d r t s 0
def recurse (d : Input p) (x : Policy p) : ℕ → State p → ℝ≥0∞ :=
  Nat.rec (motive := fun _ => State p → ℝ≥0∞) (fun _ => 0) (step d x)
theorem netEq (s : State p) (z : ℝ) (hlead : 0 < p.lead) : net s z = volumeIn s - z := by
  let j : Fin p.lead := ⟨0,hlead⟩
  have e (i : Fin p.lead) : i.val = 0 ↔ i = j := by rw [Fin.ext_iff]
  simp [net,volumeIn,hlead,e,j]
theorem costEq (s : State p) (z : ℝ) (hlead : 0 < p.lead) (t : ℕ) :
    periodCost d s t z = charge d s t z := by
  unfold periodCost charge
  by_cases h : t < p.lead
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h,netEq s z hlead,neg_sub]
theorem nextEq (s : State p) (z q : ℝ) (hlead : 0 < p.lead) :
    next s q z = shift s q z := by
  simp [next,shift,netEq s z hlead]
theorem legalStep (s : State p) (h : legal s) (q z : ℝ) (hq : 0 ≤ q) :
    legal (shift s q z) := by
  refine ⟨le_max_right _ _,?_⟩
  intro i
  dsimp only [shift]
  split
  · exact h.2 _
  · exact hq
theorem orderSum (t : ℕ) (h : t < p.horizon) (f : Fin p.horizon → ℝ≥0∞) :
    (∑ i, if i.val = t then f i else 0) = f ⟨t,h⟩ := by
  have e (i : Fin p.horizon) : i.val = t ↔ i = ⟨t,h⟩ := by rw [Fin.ext_iff]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem transfer (x y : Policy p) (h : (submitted p).feasible d x)
    (hy : ∀ t s, legal s → y.orders t s = x.orders t s) (hlead : 0 < p.lead)
    (n t : ℕ) (ht : n+t=p.horizon+p.lead) (s : State p) (hs : legal s) :
    expected d y n t s = recurse d x n s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    have et : p.horizon+p.lead-n-1=t := by omega
    have nextStep (q : ℝ) (hq : 0 ≤ q) :
        (∫⁻ z, periodCost d s t z + expected d y n (t+1) (next s q z) ∂d.demand) =
          future d (recurse d x n) t s q := by
      apply lintegral_congr
      intro z
      rw [costEq s z hlead,nextEq s z q hlead,ih _ (by omega) _ (legalStep s hs q z hq)]
    rw [expected]
    change _ = step d x n (recurse d x n) s
    dsimp only [step]
    rw [et]
    by_cases eq : t < p.horizon
    · rw [dif_pos eq,if_pos eq,hy _ s hs,orderSum (p := p) t eq]
      apply lintegral_congr_ae
      have hq := (support _).mpr (h.1 ⟨t,eq⟩ s hs).2
      filter_upwards [hq] with q pos
      exact nextStep q pos
    · rw [dif_neg eq,if_neg eq]
      exact nextStep 0 le_rfl
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Policy p) ℝ≥0∞ :=
  {full p with observe := fun _ x => project x}
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Policy p) ℝ≥0∞ :=
  {submitted p with
    observe := fun _ x => project x
    value := fun d x => (submitted p).value {d with first := start p} x}
theorem objective (x y : Policy p) (h : (submitted p).feasible d x)
    (hy : ∀ t s, legal s → y.orders t s = x.orders t s) (hlead : 0 < p.lead) :
    (refGraph p).value d y = (candGraph p).value d x := by
  exact transfer x y h hy hlead (p.horizon+p.lead) 0 rfl (start p) ⟨le_rfl,fun _ => le_rfl⟩
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have a := restrictPolicy x (d := d) hx
    exact ⟨x,a,rfl,(objective x x a (fun _ _ _ => rfl) ok.1).symm⟩
  · intro d ok x hx
    have same (t : Fin p.horizon) (s : State p) (h : legal s) :
        (project x).orders t s = x.orders t s := by simp [project,fixed _ h]
    exact ⟨project x,extendPolicy x (d := d) hx,idempotent x,objective x (project x) hx same ok.1⟩
def twoPoints : Measure ℝ :=
  (1/2:ℝ≥0∞) • Measure.dirac (0:ℝ) + (1/2:ℝ≥0∞) • Measure.dirac (1:ℝ)
theorem pointMass (a : ℝ) :
    twoPoints {a} = if a = 0 ∨ a = 1 then (1/2:ℝ≥0∞) else 0 := by
  by_cases h : a = 0
  · subst a
    simp [twoPoints,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]
  by_cases g : a = 1
  · subst a
    simp [twoPoints,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]
  simp [twoPoints,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
    Set.indicator,h,g,Ne.symm h,Ne.symm g]
theorem thirdMoment (a : ℝ) :
    Integrable (fun z : ℝ => z^3) ((1/2:ℝ≥0∞) • Measure.dirac a) := by
  have h : Integrable (fun z : ℝ => z^3) (Measure.dirac a) := by
    apply (integrable_const (a^3)).congr
    simp [Filter.EventuallyEq,ae_dirac_eq]
  exact h.smul_measure (by simp)
theorem separation : ¬ (∀ q, Equivalent (WholeReference.model q) (submitted q)) := by
  intro he
  let q : Parameter := ⟨2,1⟩
  let data : Input q := ⟨1,1,twoPoints,(0,fun _ => 0)⟩
  let x : Policy q := ⟨fun _ s => if 0 ≤ s.1 then Measure.dirac 0 else 0⟩
  have ok : (WholeReference.model q).accepts data := by
    refine ⟨⟨by decide,by decide,zero_lt_one,zero_lt_one,?_,?_,?_,?_,trivial⟩,
      rfl,1,zero_lt_one,?_,?_⟩
    · constructor
      change twoPoints Set.univ = 1
      simp [twoPoints,Measure.add_apply,Measure.smul_apply]
      simpa only [one_div] using ENNReal.add_halves 1
    · rw [ae_iff]
      simp [data,twoPoints,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator]
    · exact (thirdMoment 0).add_measure (thirdMoment 1)
    · intro z
      change twoPoints {z} ≠ 1
      rw [pointMass]
      split
      · intro h
        have hh := ENNReal.add_halves 1
        rw [h] at hh
        have bad := congrArg ENNReal.toReal hh
        norm_num [ENNReal.toReal_add] at bad
      · exact zero_ne_one
    · simpa only [if_pos (Or.inl rfl : (0:ℝ) = 0 ∨ 0 = 1)] using pointMass 0
    · change twoPoints {1} = 1/2
      rw [pointMass,if_pos (Or.inr rfl)]
  refine PlanGraph.candOnly (a := WholeReference.model q) (b := submitted q) data x ok ?_ ?_ (he q)
  · dsimp only [submitted,x]
    constructor
    · intro _ s hs
      simp only [if_pos hs.1]
      exact ⟨inferInstance,by simp [Measure.dirac_apply,Set.indicator]⟩
    · intro _ A _
      convert (measurable_const (a := (Measure.dirac (0:ℝ)) A)) using 1
      funext s
      simp only [if_pos s.property.1]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have required := ((hy 0).2 (-1,fun _ => 0)).1
    have bad : (if (0:ℝ) ≤ -1 then Measure.dirac (0:ℝ) else 0) Set.univ = 1 :=
      required.measure_univ
    norm_num at bad
end
end LostSales
#print axioms LostSales.measurable
#print axioms LostSales.fixed
#print axioms LostSales.idempotent
#print axioms LostSales.support
#print axioms LostSales.restrictPolicy
#print axioms LostSales.extendPolicy
#print axioms LostSales.netEq
#print axioms LostSales.costEq
#print axioms LostSales.nextEq
#print axioms LostSales.legalStep
#print axioms LostSales.orderSum
#print axioms LostSales.transfer
#print axioms LostSales.objective
#print axioms LostSales.operational
#print axioms LostSales.separation
