import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
-- import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
namespace Posterior
open ArrivalLearning MeasureTheory
open scoped BigOperators ENNReal Interval
variable {p : GParam}
/-- The released input family has coincident positive-weight components.
    Raw Bayes updating is still performed, including every zero weight. -/
abbrev Component (p : GParam) := Fin p.components
abbrev Vector (p : GParam) := Component p → ℝ
abbrev Summary (p : GParam) := Vector p × Vector p × Vector p
theorem existsActive (d : GInput p) : ∃ i, 0 < d.weight i := by
  by_contra! h
  have b : ∑ i, d.weight i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  rw [d.sumWeight] at b
  exact zero_lt_one.not_le b
def active (d : GInput p) := Classical.choose (existsActive d)
def factor (a b : ℝ) (n : Nat) (u : ℝ) :=
  b ^ a * Real.Gamma (a + n) / (Real.Gamma a * (b + u) ^ (a + n))
def likelihood (d : GInput p) (n : Nat) (u : ℝ) (k : Component p) :=
  d.weight k * factor (d.shape k) (d.rate k) n u
theorem factorPos (d : GInput p) (k : Component p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) :
    0 < factor (d.shape k) (d.rate k) n u := by
  obtain ⟨a,b,_⟩ := d.valid.2.2 k
  exact div_pos (mul_pos (Real.rpow_pos_of_pos b _)
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg a (Nat.cast_nonneg _))))
    (mul_pos (Real.Gamma_pos_of_pos a) (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg b hu) _))
theorem common (d : GInput p) (n : Nat) (u : ℝ) (k : Component p) :
    likelihood d n u k = d.weight k * factor (d.shape (active d)) (d.rate (active d)) n u := by
  by_cases h : 0 < d.weight k
  · obtain ⟨a,b⟩ := d.homogeneous k (active d) h (Classical.choose_spec (existsActive d))
    rw [likelihood,a,b]
  · have z := le_antisymm (not_lt.mp h) (d.valid.2.2 k).2.2
    simp [likelihood,z]
theorem bayes (d : GInput p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) (k : Component p) :
    likelihood d n u k / ∑ j, likelihood d n u j = d.weight k := by
  simp only [common,← Finset.sum_mul,d.sumWeight,one_mul]
  exact mul_div_cancel_right₀ _ (factorPos d (active d) n u hu).ne'
def update (d : GInput p) (n : Nat) (u : ℝ) : Summary p :=
  (fun j => d.shape j + n,fun j => d.rate j + u,d.weight)
theorem posteriorFormula (d : GInput p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) :
    update d n u = (fun j => d.shape j+n,fun j => d.rate j+u,
      fun j => likelihood d n u j / ∑ k, likelihood d n u k) := by
  simp only [update,bayes d n u hu]

/-- An actual stock-and-posterior pricing rule plus the realizing autonomous
    exposure flow. The action is never evaluated at stock zero. -/
structure Rule (p : GParam) where
  action : Nat → Summary p → ℝ
  flow : Fin p.units → ℝ → ℝ → ℝ
def read (d : GInput p) (x : Rule p) (i : Fin p.units) (u : ℝ) :=
  x.action (p.units-i.val) (update d i.val u)
def compressed (d : GInput p) (x : Rule p) : Realization p := ⟨read d x,x.flow⟩
def expand (d : GInput p) (r : Realization p) : Rule p where
  action := fun stock z =>
    if h : p.units-stock < p.units then r.price ⟨p.units-stock,h⟩ (z.2.1 (active d) - d.rate (active d))
    else 0
  flow := r.exposure
theorem retraction (d : GInput p) (r : Realization p) :
    compressed d (expand d r) = r := by
  have same : read d (expand d r) = r.price := by
    funext i u
    have h : p.units - (p.units-i.val) = i.val := by omega
    simp [read,expand,update,h,i.isLt]
  exact congrArg (fun f => Realization.mk f r.exposure) same
theorem updating (d : GInput p) (n : Nat) : Measurable (update d n) := by
  unfold update
  exact measurable_const.prod_mk ((measurable_pi_lambda _ (fun j =>
    (measurable_const.add measurable_id))).prod_mk measurable_const)
def lawful (d : GInput p) (x : Rule p) :=
  (∀ m, Measurable (x.action m)) ∧ ∀ i,
    Measurable (fun a : ℝ × ℝ => x.flow i a.1 a.2) ∧
    (∀ b t, 0 ≤ b → 0 ≤ t →
      x.flow i b t = b + ∫ u in (0:ℝ)..t,
        Real.exp (-d.willingnessRate * max (read d x i (x.flow i b u)) 0)) ∧
    (∀ b t u, 0 ≤ b → 0 ≤ t → 0 ≤ u →
      x.flow i b (t+u) = x.flow i (x.flow i b t) u)
theorem forward (d : GInput p) (x : Rule p) (hx : lawful d x) :
    admissible d (compressed d x) := by
  intro i
  exact ⟨(hx.1 _).comp (updating d i.val),hx.2 i⟩
theorem backward (d : GInput p) (r : Realization p) (hr : admissible d r) :
    lawful d (expand d r) := by
  constructor
  · intro stock
    unfold expand
    dsimp only
    split
    · exact (hr _).1.comp (((measurable_pi_apply _).comp measurable_snd.fst).sub measurable_const)
    · exact measurable_const
  · have a : admissible d (compressed d (expand d r)) := by rw [retraction]; exact hr
    exact fun i => (a i).2

/-- Nonnegative exposure and therefore genuine, normalized posterior states at
    every nonnegative elapsed time. -/
theorem inDomain (d : GInput p) (x : Rule p) (hx : lawful d x) (i : Fin p.units)
    (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) : b ≤ x.flow i b t := by
  rw [(hx.2 i).2.1 _ _ hb ht]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht (fun u _ => (Real.exp_pos _).le))

def event (d : GInput p) (x : Rule p) (hidden : ℝ) (s : State) (mark : ℝ × ℝ) : State :=
  let t := s.elapsed + mark.1 / hidden
  if h : s.sold < p.units then
    let b := x.flow ⟨s.sold,h⟩ s.exposure (mark.1/hidden)
    let offer := x.action (p.units-s.sold) (update d s.sold b)
    if mark.2 ≥ offer then ⟨s.sold+1,t,b,Real.exp (-d.discount*t)*offer⟩
    else ⟨s.sold,t,b,0⟩
  else ⟨s.sold,t,s.exposure,0⟩
theorem stream (d : GInput p) (x : Rule p) (hidden : ℝ) (s : State) (marks : List (ℝ × ℝ)) :
    marks.foldl (event d x hidden) s =
    marks.foldl (afterArrival d (compressed d x) hidden) s := by rfl
def parts (d : GInput p) (x : Rule p) (sign : ℝ) : ℝ≥0∞ :=
  ∫⁻ hidden : ℝ, prior d hidden * ∑' n : Nat,
    ∫⁻ marks : Fin (n+1) → ℝ × ℝ,
      (∏ j, markDensity d (marks j)) * ENNReal.ofReal (sign *
        ((List.ofFn marks).foldl (event d x hidden) ⟨0,0,0,0⟩).lastReceipt)
def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) EReal where
  Raw := fun _ => Rule p
  accepts := fun _ => True
  feasible := lawful
  observe := fun d x i u => read d x i u.val
  value := fun d x => (parts d x 1 : EReal) - (parts d x (-1) : EReal)
  sense := .max
end Posterior
open Posterior ArrivalLearning
theorem homogeneousCase (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ r hr
    refine ⟨expand d r,backward d r hr,?_,?_⟩
    · change (gold p).observe d (compressed d (expand d r)) = _
      rw [retraction]
    · change (gold p).value d (compressed d (expand d r)) = _
      rw [retraction]
  · exact fun d _ x hx => ⟨compressed d x,forward d x hx,rfl,rfl⟩

namespace Mixture
open MeasureTheory
open scoped BigOperators ENNReal Interval
abbrev Parameter := ArrivalLearning.Parameter
structure Input (p : Parameter) where
  discount : ℝ
  willingnessDensity : ℝ → ℝ
  acceptance : ℝ → ℝ
  shape : Fin p.components → ℝ
  rate : Fin p.components → ℝ
  weight : Fin p.components → ℝ
  valid : 0 < discount ∧ (∀ u, 0 ≤ acceptance u) ∧ ∀ i, 0 < shape i ∧ 0 < rate i ∧ 0 ≤ weight i
  sumWeight : ∑ i, weight i = 1

/-- Row i is the quote after i sales and before stockout. All elapsed learning is represented by cumulative acceptance exposure. -/
abbrev Plan (p : Parameter) := Fin p.units → ℝ → ℝ
structure Realization (p : Parameter) where
  price : Plan p
  exposure : Fin p.units → ℝ → ℝ → ℝ
def admissible {p} (d : Input p) (r : Realization p) : Prop := ∀ i,
  Measurable (r.price i) ∧ Measurable (fun a : ℝ × ℝ => r.exposure i a.1 a.2) ∧
  (∀ b t, 0 ≤ b → 0 ≤ t →
    r.exposure i b t = b + ∫ u in (0:ℝ)..t,
      d.acceptance (r.price i (r.exposure i b u))) ∧
  (∀ b t u, 0 ≤ b → 0 ≤ t → 0 ≤ u →
    r.exposure i b (t + u) = r.exposure i (r.exposure i b t) u)
structure State where
  sold : Nat
  elapsed : ℝ
  exposure : ℝ
  lastReceipt : ℝ
def afterArrival {p} (d : Input p) (r : Realization p) (hidden : ℝ)
    (s : State) (mark : ℝ × ℝ) : State :=
  let t := s.elapsed + mark.1/hidden
  if h : s.sold < p.units then
    let i : Fin p.units := ⟨s.sold,h⟩
    let b := r.exposure i s.exposure (mark.1/hidden)
    let quote := r.price i b
    if quote ≤ mark.2 then ⟨s.sold+1,t,b,Real.exp (-d.discount*t)*quote⟩
    else ⟨s.sold,t,b,0⟩
  else ⟨s.sold,t,s.exposure,0⟩
/-- Density kernels are normalized on the positive half-line. The same hidden rate persists across all arrivals. -/
def gammaKernel (a b x : ℝ) : ℝ := if 0 < x then x^(a-1)*Real.exp (-b*x) else 0
def prior {p} (d : Input p) (x : ℝ) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (d.weight i * d.rate i ^ d.shape i *
    gammaKernel (d.shape i) (d.rate i) x / Real.Gamma (d.shape i))
def markDensity {p} (d : Input p) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 ≤ z.1 ∧ 0 ≤ z.2 then ENNReal.ofReal (Real.exp (-z.1) * d.willingnessDensity z.2) else 0
def expectedPart {p} (d : Input p) (r : Realization p) (sign : ℝ) : ℝ≥0∞ :=
  ∫⁻ hidden : ℝ, prior d hidden * ∑' n : Nat,
    ∫⁻ marks : Fin (n+1) → ℝ × ℝ,
      (∏ j, markDensity d (marks j)) * ENNReal.ofReal (sign *
        ((List.ofFn marks).foldl (afterArrival d r hidden) ⟨0,0,0,0⟩).lastReceipt)
abbrev PublishedPolicy (p : Parameter) := Fin p.units → Set.Ici (0 : ℝ) → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (PublishedPolicy p) EReal where
  Raw := fun _ => Realization p
  accepts := fun _ => True
  feasible := admissible
  observe := fun _ r i exposure => r.price i exposure.val
  value := fun d r => (expectedPart d r 1 : EReal) - (expectedPart d r (-1) : EReal)
  sense := .max
variable {p : GParam}
abbrev Component (p : GParam) := Fin p.components
abbrev Vector (p : GParam) := Component p → ℝ
abbrev Summary (p : GParam) := Vector p × Vector p × Vector p
theorem existsActive (d : Input p) : ∃ i, 0 < d.weight i := by
  by_contra! h
  have b : ∑ i, d.weight i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  rw [d.sumWeight] at b
  exact zero_lt_one.not_le b
def active (d : Input p) := Classical.choose (existsActive d)
def factor (a b : ℝ) (n : Nat) (u : ℝ) :=
  b ^ a * Real.Gamma (a + n) / (Real.Gamma a * (b + u) ^ (a + n))
def likelihood (d : Input p) (n : Nat) (u : ℝ) (k : Component p) :=
  d.weight k * factor (d.shape k) (d.rate k) n u
theorem factorPos (d : Input p) (k : Component p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) :
    0 < factor (d.shape k) (d.rate k) n u := by
  obtain ⟨a,b,_⟩ := d.valid.2.2 k
  exact div_pos (mul_pos (Real.rpow_pos_of_pos b _)
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg a (Nat.cast_nonneg _))))
    (mul_pos (Real.Gamma_pos_of_pos a) (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg b hu) _))

def mass (d : Input p) (n : Nat) (u : ℝ) := ∑ j, likelihood d n u j
theorem massPos (d : Input p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) :
    0 < mass d n u := by
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (d.valid.2.2 i).2.2 (factorPos d i n u hu).le
  · obtain ⟨k,hk⟩ := existsActive d
    exact ⟨k,Finset.mem_univ _,mul_pos hk (factorPos d k n u hu)⟩
def w (d : Input p) (n : Nat) (u : ℝ) (k : Component p) :=
   likelihood d n u k / mass d n u
theorem probability (d : Input p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) :
    (∀ k, 0 ≤ w d n u k ∧ w d n u k ≤ 1) ∧ ∑ k, w d n u k = 1 := by
  have nonneg : ∀ k, 0 ≤ w d n u k := fun k =>
    div_nonneg (mul_nonneg (d.valid.2.2 k).2.2 (factorPos d k n u hu).le) (massPos d n u hu).le
  have total : ∑ k, w d n u k = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self (massPos d n u hu).ne'
  refine ⟨fun k => ⟨nonneg k,?_⟩,total⟩
  rw [← total]
  exact Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ k)

def update (d : Input p) (n : Nat) (u : ℝ) : Summary p :=
  (fun j => d.shape j + n,fun j => d.rate j + u,w d n u)
theorem support (d : Input p) (n : Nat) (u : ℝ) (hu : 0 ≤ u) (k : Component p) :
    0 < (update d n u).2.2 k ↔ 0 < d.weight k := by
  change 0 < d.weight k * factor (d.shape k) (d.rate k) n u / mass d n u ↔ _
  rw [lt_div_iff (massPos d n u hu),zero_mul,mul_pos_iff_of_pos_right (factorPos d k n u hu)]
theorem measurableLikelihood (d : Input p) (n : Nat) (k : Component p) :
    Measurable (fun u => likelihood d n u k) := by
  unfold likelihood factor
  exact measurable_const.mul (measurable_const.div (measurable_const.mul
     ((measurable_const.add measurable_id).pow_const _)))
theorem measurableWeight (d : Input p) (n : Nat) (k : Component p) :
    Measurable (fun u => w d n u k) := by
  exact (measurableLikelihood d n k).div
    (Finset.measurable_sum _ (fun i _ => measurableLikelihood d n i))

/-- An actual stock-and-posterior pricing rule plus the realizing autonomous
    exposure flow. The action is never evaluated at stock zero. -/
structure Rule (p : GParam) where
  action : Nat → Summary p → ℝ
  flow : Fin p.units → ℝ → ℝ → ℝ
def read (d : Input p) (x : Rule p) (i : Fin p.units) (u : ℝ) :=
  x.action (p.units-i.val) (update d i.val u)
def compressed (d : Input p) (x : Rule p) : Realization p := ⟨read d x,x.flow⟩
def expand (d : Input p) (r : Realization p) : Rule p where
  action := fun stock z =>
    if h : p.units-stock < p.units then r.price ⟨p.units-stock,h⟩ (z.2.1 (active d) - d.rate (active d))
    else 0
  flow := r.exposure
theorem retraction (d : Input p) (r : Realization p) :
    compressed d (expand d r) = r := by
  have same : read d (expand d r) = r.price := by
    funext i u
    have h : p.units - (p.units-i.val) = i.val := by omega
    simp [read,expand,update,h,i.isLt]
  exact congrArg (fun f => Realization.mk f r.exposure) same
theorem updating (d : Input p) (n : Nat) : Measurable (update d n) := by
  unfold update
  exact measurable_const.prod_mk ((measurable_pi_lambda _ (fun j =>
    (measurable_const.add measurable_id))).prod_mk (measurable_pi_lambda _ (measurableWeight d n)))
def lawful (d : Input p) (x : Rule p) :=
  (∀ m, Measurable (x.action m)) ∧ ∀ i,
    Measurable (fun a : ℝ × ℝ => x.flow i a.1 a.2) ∧
    (∀ b t, 0 ≤ b → 0 ≤ t →
      x.flow i b t = b + ∫ u in (0:ℝ)..t,
        d.acceptance (read d x i (x.flow i b u))) ∧
    (∀ b t u, 0 ≤ b → 0 ≤ t → 0 ≤ u →
      x.flow i b (t+u) = x.flow i (x.flow i b t) u)
theorem forward (d : Input p) (x : Rule p) (hx : lawful d x) :
    admissible d (compressed d x) := by
  intro i
  exact ⟨(hx.1 _).comp (updating d i.val),hx.2 i⟩
theorem backward (d : Input p) (r : Realization p) (hr : admissible d r) :
    lawful d (expand d r) := by
  constructor
  · intro stock
    unfold expand
    dsimp only
    split
    · exact (hr _).1.comp (((measurable_pi_apply _).comp measurable_snd.fst).sub measurable_const)
    · exact measurable_const
  · have a : admissible d (compressed d (expand d r)) := by rw [retraction]; exact hr
    exact fun i => (a i).2

/-- Nonnegative exposure and therefore genuine, normalized posterior states at
    every nonnegative elapsed time. -/
theorem inDomain (d : Input p) (x : Rule p) (hx : lawful d x) (i : Fin p.units)
    (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) : b ≤ x.flow i b t := by
  rw [(hx.2 i).2.1 _ _ hb ht]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht (fun u _ => d.valid.2.1 _))

def event (d : Input p) (x : Rule p) (hidden : ℝ) (s : State) (mark : ℝ × ℝ) : State :=
  let t := s.elapsed + mark.1 / hidden
  if h : s.sold < p.units then
    let b := x.flow ⟨s.sold,h⟩ s.exposure (mark.1/hidden)
    let offer := x.action (p.units-s.sold) (update d s.sold b)
    if mark.2 ≥ offer then ⟨s.sold+1,t,b,Real.exp (-d.discount*t)*offer⟩
    else ⟨s.sold,t,b,0⟩
  else ⟨s.sold,t,s.exposure,0⟩
theorem stream (d : Input p) (x : Rule p) (hidden : ℝ) (s : State) (marks : List (ℝ × ℝ)) :
    marks.foldl (event d x hidden) s =
    marks.foldl (afterArrival d (compressed d x) hidden) s := by rfl
def parts (d : Input p) (x : Rule p) (sign : ℝ) : ℝ≥0∞ :=
  ∫⁻ hidden : ℝ, prior d hidden * ∑' n : Nat,
    ∫⁻ marks : Fin (n+1) → ℝ × ℝ,
      (∏ j, markDensity d (marks j)) * ENNReal.ofReal (sign *
        ((List.ofFn marks).foldl (event d x hidden) ⟨0,0,0,0⟩).lastReceipt)
def original (p : GParam) : ModelJudge.Model (Input p) (PublishedPolicy p) EReal where
  Raw := fun _ => Rule p
  accepts := fun _ => True
  feasible := lawful
  observe := fun d x i u => read d x i u.val
  value := fun d x => (parts d x 1 : EReal) - (parts d x (-1) : EReal)
  sense := .max
theorem general (p : GParam) : PlanGraph.Equivalent (model p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ r hr
    refine ⟨expand d r,backward d r hr,?_,?_⟩
    · change (model p).observe d (compressed d (expand d r)) = _
      rw [retraction]
    · change (model p).value d (compressed d (expand d r)) = _
      rw [retraction]
  · exact fun d _ x hx => ⟨compressed d x,forward d x hx,rfl,rfl⟩

end Mixture
theorem effective (p : GParam) :
    PlanGraph.Equivalent (Mixture.model p) (Mixture.original p) := Mixture.general p
end
#print axioms homogeneousCase
#print axioms Mixture.massPos
#print axioms Mixture.probability
#print axioms Mixture.support
#print axioms Mixture.updating
#print axioms Mixture.retraction
#print axioms Mixture.forward
#print axioms Mixture.backward
#print axioms Mixture.inDomain
#print axioms Mixture.stream
#print axioms Posterior.posteriorFormula
#print axioms Posterior.retraction
#print axioms Posterior.inDomain
#print axioms Posterior.stream
#print axioms effective

#check homogeneousCase
#check Mixture.massPos
#check Mixture.probability
#check Mixture.support
#check Mixture.updating
#check Mixture.retraction
#check Mixture.forward
#check Mixture.backward
#check Mixture.inDomain
#check Mixture.stream
#check Posterior.posteriorFormula
#check Posterior.retraction
#check Posterior.inDomain
#check Posterior.stream
#check effective
