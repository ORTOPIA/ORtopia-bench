import Submission
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition
import PlanGraph
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.SetIntegral
/- Deliberately non-probabilistic. This witness applies to the unguarded
public input type only. The prior sends even the zero function to one.
It cannot be used to reject the source-level stochastic model. -/
namespace SquareAbstract
open WholeReference
noncomputable section
set_option autoImplicit false
abbrev p : Parameter := ⟨Unit,Unit,Unit,ℕ⟩

def data : Input p where
  initial := ()
  discount := 1/2
  lower := 1
  upper := 2
  densityCap := 1
  actionAllowed := fun _ _ => True
  lastSeen := fun _ => ()
  startHistory := fun _ => 0
  appendHistory := fun n _ _ => n+1
  cost := fun _ _ _ => 1
  density := fun _ _ _ _ _ => 1
  integrateJoint := fun f => f () ()
  expectPrior := fun _ => 1
  measurablePolicy := fun _ => True
  measurableSelector := fun _ => True
  compactUpper := fun _ => True
  borelGraph := fun _ => True
  boundedContinuousCost := fun _ _ => True
  continuousDensity := fun _ _ => True

def policy : Plan p := ⟨fun _ => ()⟩

theorem admitted : (model p).accepts data := by
  norm_num [model,p,data]

theorem invalidPrior : data.expectPrior (fun _ => 0) ≠ 0 := one_ne_zero

theorem reference : (model p).value data policy = 1 := by
  change sSup (Set.range (fun _ : ℕ => (1:ℝ))) = 1
  simp

theorem submittedZero (x : Plan p) : (submitted p).value data x = 0 := by
  change ∑' _ : ℕ, (1:ℝ) = 0
  apply tsum_eq_zero_of_not_summable
  intro h
  have e : (1:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero
  exact one_ne_zero e

theorem separation : ¬ (∀ q, PlanGraph.Equivalent (model q) (submitted q)) := by
  intro h
  have legal : (model p).feasible data policy := ⟨trivial,fun _ => trivial⟩
  obtain ⟨x,_,_,hv⟩ := ((h p).2 data admitted policy 1).mp ⟨policy,legal,rfl,reference⟩
  exact zero_ne_one ((submittedZero x).symm.trans hv)
end
end SquareAbstract
#print axioms SquareAbstract.admitted
#print axioms SquareAbstract.invalidPrior
#print axioms SquareAbstract.reference
#print axioms SquareAbstract.submittedZero
#print axioms SquareAbstract.separation



namespace Square541
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {p : Parameter} (d : Input p) (x : Plan p)

def stage (h : p.Hist) (s : p.Hidden) :=
  d.cost (d.lastSeen h) s (x.policy h)

def step (h : p.Hist) (s : p.Hidden) (g : p.Visible → p.Hidden → ℝ) :=
  d.integrateJoint (fun o y => d.density (d.lastSeen h) s (x.policy h) o y * g o y)

def future : ℕ → p.Hist → p.Hidden → ℝ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => p.Hist → p.Hidden → ℝ → ℝ → ℝ)
    (fun _ _ c _ => c^2)
    (fun _ recU h s c r => step d x h s (fun o y =>
      recU (d.appendHistory h (x.policy h) o) y (c + r * stage d x h s) (r*d.discount)))

def gain : ℕ → p.Hidden → p.Hist → ℝ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => p.Hidden → p.Hist → ℝ → ℝ → ℝ)
    (fun s h c r => 2*r*c*stage d x h s + (r*r)*(stage d x h s*stage d x h s))
    (fun _ recD s h c r => step d x h s (fun o y =>
      recD y (d.appendHistory h (x.policy h) o) (c + r * stage d x h s) (d.discount*r)))

def next (h : p.Hist) (s : p.Hidden) (n : ℕ) (c r : ℝ) (o : p.Visible) (y : p.Hidden) :=
  future d x n (d.appendHistory h (x.policy h) o) y (c + r * stage d x h s) (r*d.discount)

def start (n : ℕ) (y : p.Hidden) := future d x n (d.startHistory d.initial) y 0 1
def total (n : ℕ) := d.expectPrior (start d x n)
def increment (n : ℕ) := d.expectPrior (fun y => gain d x n y (d.startHistory d.initial) 0 1)

theorem compiled :
    (submitted p).value d x = ∑' n, increment d x n := rfl
theorem reference :
    (model p).value d x = sSup (Set.range (total d x)) := rfl

-- Probability laws restricted to finite-horizon continuation payoffs.
-- No algebra is required on nonmeasurable or unbounded test functions.
structure Probability {α : Type} (E : (α → ℝ) → ℝ) (good : (α → ℝ) → Prop) : Prop where
  const : ∀ c : ℝ, E (fun _ => c) = c
  constants : ∀ c : ℝ, good (fun _ => c)
  mono : ∀ f g, good f → good g → (∀ a, f a ≤ g a) → E f ≤ E g
  sub : ∀ f g, good f → good g → E (fun a => f a - g a) = E f - E g

structure Laws where
  kernelClass : p.Hist → p.Hidden → (p.Visible → p.Hidden → ℝ) → Prop
  priorClass : (p.Hidden → ℝ) → Prop
  kernel : ∀ h s, Probability (fun g : p.Visible × p.Hidden → ℝ =>
    step d x h s (fun o y => g (o,y))) (fun g => kernelClass h s (fun o y => g (o,y)))
  prior : Probability d.expectPrior priorClass
  tails : ∀ h s n c r, kernelClass h s (next d x h s n c r)
  origins : ∀ n, priorClass (start d x n)

variable {d x}
theorem difference (law : Laws d x) (n : ℕ) (h : p.Hist) (s : p.Hidden) (c r : ℝ) :
    gain d x n s h c r = future d x (n+1) h s c r - future d x n h s c r := by
  induction n generalizing h s c r with
  | zero =>
    change 2*r*c*stage d x h s + (r*r)*(stage d x h s*stage d x h s) =
      step d x h s (fun _ _ => (c+r*stage d x h s)^2) - c^2
    have hc : step d x h s (fun _ _ => (c+r*stage d x h s)^2) =
        (c+r*stage d x h s)^2 := (law.kernel h s).const _
    rw [hc]
    ring
  | succ n ih =>
    change step d x h s (fun o y =>
      gain d x n y (d.appendHistory h (x.policy h) o) (c+r*stage d x h s) (d.discount*r)) =
      step d x h s (next d x h s (n+1) c r) - step d x h s (next d x h s n c r)
    rw [mul_comm d.discount r]
    simp only [ih]
    exact (law.kernel h s).sub (Function.uncurry (next d x h s (n+1) c r))
      (Function.uncurry (next d x h s n c r)) (law.tails _ _ _ _ _) (law.tails _ _ _ _ _)

theorem telescope (law : Laws d x) (n : ℕ) :
    increment d x n = total d x (n+1) - total d x n := by
  unfold increment
  simp only [difference law]
  exact law.prior.sub _ _ (law.origins (n+1)) (law.origins n)
end
end Square541
#print axioms Square541.compiled
#print axioms Square541.reference
#print axioms Square541.difference
#print axioms Square541.telescope

namespace Square541
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {p : Parameter} {d : Input p} {x : Plan p}
variable (law : Laws d x) (hd : (model p).accepts d) (hx : (model p).feasible d x)

private theorem costs (hd : (model p).accepts d) (hx : (model p).feasible d x)
    (h : p.Hist) (s : p.Hidden) : 0 ≤ stage d x h s ∧ stage d x h s ≤ d.upper := by
  have hcost := (hd.2.2.2.2.2.2 (d.lastSeen h) s (x.policy h) (hx.2 h)).1
  exact ⟨hd.1.2.1.1.le.trans hcost.1,hcost.2⟩

theorem increasing (n : ℕ) (h : p.Hist) (s : p.Hidden) (c r : ℝ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) :
    future d x n h s c r ≤ future d x (n+1) h s c r := by
  have cb := costs hd hx
  induction n generalizing h s c r with
  | zero =>
    have hcst : step d x h s (fun _ _ => (c+r*stage d x h s)^2) =
        (c+r*stage d x h s)^2 := (law.kernel h s).const _
    change c^2 ≤ step d x h s (fun _ _ => (c+r*stage d x h s)^2)
    rw [hcst]
    exact pow_le_pow_left hc (le_add_of_nonneg_right (mul_nonneg hr (cb h s).1)) _
  | succ n ih =>
    refine (law.kernel h s).mono (Function.uncurry (next d x h s n c r))
      (Function.uncurry (next d x h s (n+1) c r)) (law.tails _ _ _ _ _) (law.tails _ _ _ _ _) ?_
    intro a
    exact ih _ _ _ _ (add_nonneg hc (mul_nonneg hr (cb h s).1)) (mul_nonneg hr hd.1.1.1.le)

theorem bounded (U : ℝ) (hu : 0 ≤ U) (he : d.upper + d.discount * U = U)
    (n : ℕ) (h : p.Hist) (s : p.Hidden) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    future d x n h s c r ≤ (c+r*U)^2 := by
  have cb := costs hd hx
  induction n generalizing h s c r with
  | zero => exact pow_le_pow_left hc (le_add_of_nonneg_right (mul_nonneg hr hu)) _
  | succ n ih =>
    refine le_trans ((law.kernel h s).mono (Function.uncurry (next d x h s n c r))
      (fun _ => (c+r*U)^2) (law.tails _ _ _ _ _) ((law.kernel h s).constants _) ?_)
      (le_of_eq ((law.kernel h s).const _))
    intro a
    have hc' := add_nonneg hc (mul_nonneg hr (cb h s).1)
    have hr' := mul_nonneg hr hd.1.1.1.le
    refine le_trans (ih _ _ _ _ hc' hr') ?_
    apply pow_le_pow_left (add_nonneg hc' (mul_nonneg hr' hu))
    have bound := mul_le_mul_of_nonneg_left (cb h s).2 hr
    linarith only [bound,congrArg (fun z => r*z) he]

theorem prices :
    (submitted p).value d x = (model p).value d x := by
  let U := d.upper / (1-d.discount)
  have hu : 0 ≤ U := div_nonneg (hd.1.2.1.1.trans hd.1.2.1.2).le
    (sub_pos.mpr hd.1.1.2).le
  have he : d.upper + d.discount * U = U := by
    have hh : U * (1-d.discount) = d.upper := div_mul_cancel₀ _ (sub_pos.mpr hd.1.1.2).ne'
    linarith
  have mono : Monotone (total d x) := by
    apply monotone_nat_of_le_succ
    intro n
    exact law.prior.mono _ _ (law.origins n) (law.origins _) fun s =>
      increasing law hd hx n _ s 0 1 le_rfl zero_le_one
  have cap : BddAbove (Set.range (total d x)) := by
    refine ⟨(0+1*U)^2,?_⟩
    rintro _ ⟨n,rfl⟩
    refine le_trans (law.prior.mono _ _ (law.origins n) (law.prior.constants _) ?_)
      (le_of_eq (law.prior.const _))
    intro s
    exact bounded law hd hx U hu he n _ s 0 1 le_rfl zero_le_one
  have start0 : total d x 0 = 0 := by
    change d.expectPrior (fun _ => (0:ℝ)^2) = 0
    rw [law.prior.const]
    norm_num
  have sums (n : ℕ) : ∑ i ∈ Finset.range n, increment d x i = total d x n := by
    simp only [telescope law, Finset.sum_range_sub, start0,sub_zero]
  have pos (n : ℕ) : 0 ≤ increment d x n := by
    rw [telescope law]
    exact sub_nonneg.mpr (mono (Nat.le_succ _))
  rw [compiled,reference]
  apply HasSum.tsum_eq
  apply hasSum_of_isLUB_of_nonneg _ pos
  constructor
  · rintro _ ⟨s,rfl⟩
    let n := s.sup id + 1
    have sub : s ⊆ Finset.range n := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)) ?_
    rw [sums]
    exact le_csSup cap (Set.mem_range_self _)
  · intro b hb
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    rw [← sums n]
    exact hb (Set.mem_range_self (Finset.range n))

end
end Square541
#print axioms Square541.increasing
#print axioms Square541.bounded
#print axioms Square541.prices

namespace Square541
open WholeReference
set_option autoImplicit false

theorem graph {p : Parameter} (d : Input p) (hd : (model p).accepts d)
    (valid : ∀ x : Plan p, (model p).feasible d x → Nonempty (Laws d x))
    (y : Plan p) (v : ℝ) :
    PlanGraph.Reachable (model p) d y v ↔ PlanGraph.Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,hx,e,hv⟩
    obtain ⟨law⟩ := valid x hx
    exact ⟨x,hx,e,(prices law hd hx).trans hv⟩
  · rintro ⟨x,hx,e,hv⟩
    obtain ⟨law⟩ := valid x hx
    exact ⟨x,hx,e,(prices law hd hx).symm.trans hv⟩

theorem equivalent (p : Parameter)
    (valid : ∀ d : Input p, (model p).accepts d →
      ∀ x : Plan p, (model p).feasible d x → Nonempty (Laws d x)) :
    PlanGraph.Equivalent (model p) (submitted p) :=
  ⟨rfl,fun d hd => graph d hd (valid d hd)⟩
end Square541
#print axioms Square541.graph
#print axioms Square541.equivalent



namespace SquareProbability
open WholeReference MeasureTheory Square541
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

-- Integrability is only invoked for constants and finite-horizon payoffs.
-- In particular the proof needs no interchange of a limit and an integral.
theorem realLaw {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (E : (α → ℝ) → ℝ)
    (rep : ∀ g, Integrable g μ → E g = ∫ x, g x ∂μ) :
    Probability E (fun g => Integrable g μ) where
  const := by
    intro c
    rw [rep _ (integrable_const _)]
    simp
  constants := fun _ => integrable_const _
  mono := by
    intro f g hf hg le
    rw [rep _ hf,rep _ hg]
    exact integral_mono hf hg le
  sub := by
    intro f g hf hg
    rw [rep (fun a => f a - g a) (hf.sub hg),rep _ hf,rep _ hg]
    exact integral_sub hf hg

variable {p : Parameter} [MeasurableSpace p.Visible] [MeasurableSpace p.Hidden]
    (d : Input p) (x : Plan p)

structure Realization where
  prior : Measure p.Hidden
  joint : p.Hist → p.Hidden → Measure (p.Visible × p.Hidden)
  priorProbability : IsProbabilityMeasure prior
  jointProbability : ∀ h s, IsProbabilityMeasure (joint h s)
  priorIntegral : ∀ g, Integrable g prior → d.expectPrior g = ∫ y, g y ∂prior
  transitionIntegral : ∀ h s g, Integrable g (joint h s) →
    step d x h s (fun o y => g (o,y)) = ∫ z, g z ∂(joint h s)
  terminal : ∀ n, Integrable (start d x n) prior
  finiteStep : ∀ h s n c r,
    Integrable (Function.uncurry (Square541.next d x h s n c r)) (joint h s)

def toLaws (r : Realization d x) : Laws d x where
  kernelClass := fun h s g => Integrable (Function.uncurry g) (r.joint h s)
  priorClass := fun g => Integrable g r.prior
  kernel := by
    intro h s
    letI := r.jointProbability h s
    exact realLaw _ _ (r.transitionIntegral h s)
  prior := by
    letI := r.priorProbability
    exact realLaw _ _ r.priorIntegral
  tails := r.finiteStep
  origins := r.terminal

theorem business (hd : (model p).accepts d)
    (law : ∀ z : Plan p, (model p).feasible d z → Nonempty (Realization d z)) :
    ∀ y : Plan p, ∀ v : ℝ, PlanGraph.Reachable (model p) d y v ↔
                          PlanGraph.Reachable (submitted p) d y v := by
  refine graph d hd ?_
  intro z hz
  obtain ⟨r⟩ := law z hz
  exact ⟨toLaws d z r⟩

end
end SquareProbability
#print axioms SquareProbability.realLaw
#print axioms SquareProbability.toLaws
#print axioms SquareProbability.business

namespace BorelSquare
open WholeReference Square541 MeasureTheory ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000
variable {p : Parameter} [MeasurableSpace p.Visible] [MeasurableSpace p.Hidden] [MeasurableSpace p.Hist]
variable {d : Input p} {x : Plan p}

abbrev State (q : Parameter) := (q.Hist × q.Hidden) × ℝ × ℝ
abbrev Noise (q : Parameter) := q.Visible × q.Hidden

def move (d : Input p) (x : Plan p) (a : State p) (z : Noise p) : State p :=
  ((d.appendHistory a.1.1 (x.policy a.1.1) z.1,z.2),
    a.2.1 + a.2.2 * stage d x a.1.1 a.1.2,a.2.2*d.discount)

/-- The ordinary Borel interpretation. No integrability of continuation
values and no equality of objective values are required. -/
structure Data (d : Input p) (x : Plan p) where
  prior : Measure p.Hidden
  prob : IsProbabilityMeasure prior
  joint : kernel (p.Hist × p.Hidden) (Noise p)
  markov : IsMarkovKernel joint
  motion : Measurable (Function.uncurry (move d x))
  priorIntegral : ∀ g, Integrable g prior → d.expectPrior g = ∫ y, g y ∂prior
  transition : ∀ h s (g : Noise p → ℝ), Integrable g (joint (h,s)) →
    step d x h s (fun o y => g (o,y)) = ∫ z, g z ∂(joint (h,s))

def payoff (d : Input p) (x : Plan p) (n : ℕ) (a : State p) : ℝ :=
  future d x n a.1.1 a.1.2 a.2.1 a.2.2

def cap (U : ℝ) (a : State p) : ℝ := (|a.2.1| + |a.2.2| * U)^2

lemma smaller (hd : (model p).accepts d) (hx : (model p).feasible d x)
    {U : ℝ} (hu : 0 ≤ U) (he : d.upper + d.discount * U = U)
    (a : State p) (z : Noise p) : cap U (move d x a z) ≤ cap U a := by
  have hcost := (hd.2.2.2.2.2.2 (d.lastSeen a.1.1) a.1.2 (x.policy a.1.1) (hx.2 a.1.1)).1
  have cost : 0 ≤ stage d x a.1.1 a.1.2 := hd.1.2.1.1.le.trans hcost.1
  dsimp only [cap,move]
  apply pow_le_pow_left (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hu))
  calc
    _ ≤ (|a.2.1| + |a.2.2 * stage d x a.1.1 a.1.2|) + |a.2.2*d.discount| * U :=
      add_le_add (abs_add _ _) le_rfl
    _ ≤ (|a.2.1| + |a.2.2| * d.upper) + |a.2.2| * d.discount*U := by
      rw [abs_mul,abs_of_nonneg cost,abs_mul,abs_of_nonneg hd.1.1.1.le]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost.2 (abs_nonneg _))) le_rfl
    _ = _ := by rw [add_assoc,mul_assoc,← mul_add,he]

theorem finite {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (C : ℝ) (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ C) :
    Integrable f μ ∧ ‖∫ z, f z ∂μ‖ ≤ C := by
  have hh : ∀ᵐ z ∂μ, ‖f z‖ ≤ C := Filter.eventually_of_forall hb
  refine ⟨(integrable_const C).mono' hm.aestronglyMeasurable hh,?_⟩
  simpa using norm_integral_le_of_norm_le_const hh

theorem regular (r : Data d x) (hd : (model p).accepts d) (hx : (model p).feasible d x)
    {U : ℝ} (hu : 0 ≤ U) (he : d.upper + d.discount * U = U)
    (n : ℕ) : Measurable (payoff d x n) ∧ ∀ a, ‖payoff d x n a‖ ≤ cap U a := by
  letI := r.markov
  induction n with
  | zero =>
    change Measurable (fun a : State p => a.2.1^2) ∧ _
    refine ⟨measurable_snd.fst.pow_const _,?_⟩
    intro a
    change ‖a.2.1^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left (abs_nonneg _) (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hu)) _
  | succ n ih =>
    let κ : kernel (State p) (Noise p) := ProbabilityTheory.kernel.comap r.joint (fun a : State p => a.1) measurable_fst
    let f := fun (a : State p) (z : Noise p) => payoff d x n (move d x a z)
    have fm : Measurable (Function.uncurry f) := ih.1.comp r.motion
    have h (a : State p) : Integrable (f a) (κ a) ∧ ‖∫ z, f a z ∂(κ a)‖ ≤ cap U a := by
      exact finite _ _ _ (fm.comp (measurable_const.prod_mk measurable_id))
        (fun z => (ih.2 _).trans (smaller hd hx hu he a z))
    have e : payoff d x (n+1) = fun a => ∫ z, f a z ∂(κ a) := by
      funext a
      exact r.transition a.1.1 a.1.2 (f a) (h a).1
    rw [e]
    exact ⟨(fm.stronglyMeasurable.integral_kernel_prod_right (κ:=κ)).measurable, fun a => (h a).2⟩

def realize (r : Data d x) (hd : (model p).accepts d) (hx : (model p).feasible d x) :
    SquareProbability.Realization d x := by
  letI := r.markov
  letI := r.prob
  let U := d.upper / (1-d.discount)
  have hu : 0 ≤ U := div_nonneg (hd.1.2.1.1.trans hd.1.2.1.2).le (sub_pos.mpr hd.1.1.2).le
  have he : d.upper + d.discount * U = U := by
    have hh : U * (1-d.discount) = d.upper := div_mul_cancel₀ _ (sub_pos.mpr hd.1.1.2).ne'
    linarith
  have h := regular r hd hx hu he
  refine ⟨r.prior,fun a b => r.joint (a,b),r.prob,fun _ _ => inferInstance,
    r.priorIntegral,r.transition,?_,?_⟩
  · intro n
    let a := fun s : p.Hidden => ((d.startHistory d.initial,s),(0:ℝ),(1:ℝ))
    have hm : Measurable a := (measurable_const.prod_mk measurable_id).prod_mk measurable_const
    exact (finite _ _ ((|(0:ℝ)|+|(1:ℝ)| * U)^2) ((h n).1.comp hm) (fun s => (h n).2 (a s))).1
  · intro i s n c t
    let a : State p := ((i,s),c,t)
    have hm : Measurable (move d x a) := r.motion.comp (measurable_const.prod_mk measurable_id)
    exact (finite _ _ (cap U a) ((h n).1.comp hm)
      (fun z => ((h n).2 _).trans (smaller hd hx hu he a z))).1

theorem full (hd : (model p).accepts d)
    (law : ∀ z : Plan p, (model p).feasible d z → Nonempty (Data d z)) :
    ∀ y : Plan p, ∀ v : ℝ, PlanGraph.Reachable (model p) d y v ↔
                          PlanGraph.Reachable (submitted p) d y v := by
  apply SquareProbability.business d hd
  intro z hz
  obtain ⟨r⟩ := law z hz
  exact ⟨realize r hd hz⟩
end
end BorelSquare
#print axioms BorelSquare.smaller
#print axioms BorelSquare.regular
#print axioms BorelSquare.realize
#print axioms BorelSquare.full
