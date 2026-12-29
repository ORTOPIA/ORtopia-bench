import Mathlib.MeasureTheory.Integral.Bochner
import Submission
import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open WholeReference
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable {p : Parameter}

-- Cancellation uses both simultaneous revenue identities, never a
-- pathwise substitution for a conditional expectation.
theorem cancellation (e pay v q cap : ℝ)
    (h : e - pay + v*q = (1-q)*cap - pay)
    (h' : e = (1-q)*cap) : v*q=0 := by
  rw [h'] at h
  linarith

theorem necessaryRevenue (d : Input p) (x : Plan p × ℝ)
    (hx : (submitted p).feasible d x) :
    d.baseRate*d.reward/d.rate *
      d.expect d.full (fun w => d.discount d.rate (x.1.termination w)) = 0 := by
  obtain ⟨f,g,_,hx0,hx1⟩ := hx
  obtain ⟨W,_,_,hg,_⟩ := hx1 x.1 hx0
  exact cancellation _ _ _ _ _ hg.2.2.1 hg.2.2.2.1

def immediate (z : p.Stop) : Plan p := ⟨fun _ => 0,fun _ => z⟩

-- The following hypotheses mention only the operators at the stopping
-- time zero. No generator, distribution or extension at positive times
-- needs to be selected in the separation theorem.
structure AtZero (d : Input p) (z : p.Stop) : Prop where
  adapted : d.adapted (fun _ => 0)
  decomposes : d.decomposes (fun _ => 0)
  stop : d.stopping (fun _ => z)
  impulse : ∀ h, d.impulse (fun _ => 0) h = 0
  flow : ∀ h, d.flow (fun _ => 0) h = 0
  discount : d.discount d.rate z = 1
  events : ∀ w, d.discountedEvents d.rate z w = 0
  payments : ∀ r w, d.discountedPayments r z (fun _ => 0) w = 0
  work : ∀ a w, d.discountedWork d.rho z a w = 0
  zeroExpectation : ∀ a, (d.predictable a ∧ ∀ h, a h = d.baseRate ∨ a h = d.fullRate) →
      d.expect a (fun _ => 0) = 0
  fullExpectation : ∀ c : ℝ, d.expect d.full (fun _ => c) = c

theorem immediateReference (d : Input p) (z : p.Stop) (h : AtZero d z) :
    PlanGraph.Reachable (model p) d (immediate z) (d.baseRate*d.reward/d.rate) := by
  refine ⟨immediate z,⟨h.adapted,h.decomposes,h.stop,?_,?_⟩,rfl,?_⟩
  · intro t
    exact ⟨le_of_eq (h.impulse t).symm,le_of_eq (h.flow t).symm⟩
  · intro a ha
    dsimp only [immediate]
    simp only [h.payments,h.work,mul_zero,sub_zero,h.zeroExpectation a ha,h.fullExpectation]
    exact le_rfl
  · change d.expect d.full _ = _
    dsimp only [immediate]
    simp only [h.events,h.payments,h.discount,mul_zero,sub_zero,zero_add,one_mul,h.fullExpectation]

theorem allZeroLaws (d : Input p) (z : p.Stop) (h : AtZero d z)
    (hp : 0 < d.baseRate*d.reward/d.rate) :
    PlanGraph.Reachable (model p) d (immediate z) (d.baseRate*d.reward/d.rate) ∧
    ∀ u, ¬ PlanGraph.Reachable (submitted p) d (immediate z) u := by
  refine ⟨immediateReference d z h,?_⟩
  rintro u ⟨y,hy,he,_⟩
  have hn := necessaryRevenue d y hy
  change y.1 = immediate z at he
  rw [he] at hn
  simp only [immediate,h.discount,h.fullExpectation,mul_one] at hn
  exact ne_of_gt hp hn

theorem noAgreement (d : Input p) (z : p.Stop) (h : AtZero d z)
    (hd : (model p).accepts d) (hp : 0 < d.baseRate*d.reward/d.rate) :
    ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  intro hEq
  obtain ⟨yes,no⟩ := allZeroLaws d z h hp
  exact no _ ((hEq.2 d hd _ _).mp yes)

-- Source parameters in the example, without selecting any extension.
theorem sourceSlice (d : Input p) (z : p.Stop)
    (a : d.reward = 2) (b : d.baseRate = 1/2) (c : d.fullRate = 1)
    (e : d.effortCost = 0) (r : d.rate = 1) (s : d.rho = 1)
    (f : ∀ h, d.full h = d.fullRate) (h : AtZero d z) :
    (model p).accepts d ∧ PlanGraph.Reachable (model p) d (immediate z) 1 ∧
    (∀ u, ¬ PlanGraph.Reachable (submitted p) d (immediate z) u) := by
  have one : d.baseRate*d.reward/d.rate = 1 := by rw [b,a,r]; norm_num
  have hpos : 0 < d.baseRate*d.reward/d.rate := one.symm ▸ zero_lt_one
  refine ⟨⟨?_,?_,?_,?_,?_,?_,f⟩,?_⟩
  · rw [b]; norm_num
  · rw [b,c]; norm_num
  · rw [r]; norm_num
  · rw [s,r]
  · rw [e]
  · rw [e,a]; norm_num
  · rw [← one]
    exact allZeroLaws d z h hpos
open MeasureTheory

theorem constLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : (∫ _ : Ω, c ∂P) = c := by
  simp [integral_const]

-- These are only the elementary zero-time identities. A full controlled
-- law can have arbitrary positive-time behavior; none of it enters.
structure ZeroOperations (d : Input p) (z : p.Stop) : Prop where
  adapted : d.adapted (fun _ => 0)
  decomposes : d.decomposes (fun _ => 0)
  stop : d.stopping (fun _ => z)
  impulse : ∀ h, d.impulse (fun _ => 0) h = 0
  flow : ∀ h, d.flow (fun _ => 0) h = 0
  discount : d.discount d.rate z = Real.exp (-(d.rate * 0))
  events : ∀ w, d.discountedEvents d.rate z w = 0
  payments : ∀ r w, d.discountedPayments r z (fun _ => 0) w = 0
  work : ∀ a w, d.discountedWork d.rho z a w = 0

theorem forEveryProbability [MeasurableSpace p.Omega]
    (d : Input p) (z : p.Stop) (h : ZeroOperations d z)
    (ad : d.predictable d.full)
    (law : ∀ a : p.Hist → ℝ, (d.predictable a ∧ ∀ h, a h = d.baseRate ∨ a h = d.fullRate) →
      ∃ P : Measure p.Omega, IsProbabilityMeasure P ∧
      ∀ c : ℝ, d.expect a (fun _ => c) = ∫ _ : p.Omega, c ∂P)
    (a : d.reward = 2) (b : d.baseRate = 1/2) (c : d.fullRate = 1)
    (e : d.effortCost = 0) (r : d.rate = 1) (s : d.rho = 1)
    (f : ∀ h, d.full h = d.fullRate) :
    (model p).accepts d ∧ PlanGraph.Reachable (model p) d (immediate z) 1 ∧
    (∀ u, ¬ PlanGraph.Reachable (submitted p) d (immediate z) u) := by
  apply sourceSlice d z a b c e r s f
  refine ⟨h.adapted,h.decomposes,h.stop,h.impulse,h.flow,?_,h.events,h.payments,h.work,?_,?_⟩
  · rw [h.discount,mul_zero,neg_zero,Real.exp_zero]
  · intro v hv
    obtain ⟨P,prob,hP⟩ := law v hv
    exact (hP 0).trans (@constLaw _ _ P prob 0)
  · intro z0
    obtain ⟨P,prob,hP⟩ := law d.full ⟨ad,fun i => Or.inr (f i)⟩
    exact (hP z0).trans (@constLaw _ _ P prob z0)

-- At a unit lump-sum payment at zero and immediate termination,
-- the terminal boundary W=0 conflicts with W=E[1].
theorem pulseConflict {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ) (bc : W=0)
    (u : W=(∫ _ : Ω, (1:ℝ) ∂P)) : False := by
  rw [constLaw] at u
  exact zero_ne_one (bc.symm.trans u)

-- The original def_U and def_U_alt alone at the immediate contract,
-- independent of any denotation of the submitted hidden variables.
theorem sourceConflict {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v revenue u : ℝ) (hv : 0 < v)
    (defU : u = ∫ _ : Ω, ((0:ℝ) - 0 + 1*v) ∂P)
    (defUAlt : u = (1 - ∫ _ : Ω, (1:ℝ) ∂P)*revenue - ∫ _ : Ω, (0:ℝ) ∂P) :
    False := by
  rw [constLaw,one_mul,sub_zero,zero_add] at defU
  rw [constLaw,constLaw,sub_self,zero_mul,sub_zero] at defUAlt
  exact ne_of_gt hv (defU.symm.trans defUAlt)

theorem scalarInput :
    let R := (2:ℝ)
    let m := (1:ℝ)
    let b := (1:ℝ)/2
    let c := (0:ℝ)
    let r := (1:ℝ)
    let ρ := (1:ℝ)
    let β := c/(m-b)
    0 ≤ R ∧ 0 ≤ b ∧ b < m ∧ 0 ≤ c ∧ 0 < r ∧ r ≤ ρ ∧ β ≤ R ∧
    m-b=1/2 ∧ β=0 ∧ b*R/r=1 ∧ (m*β-c)/ρ=b*β/ρ ∧ (m*R-c)/r=2 ∧ m*R/r=2 := by
  norm_num

-- The universal public graph test also needs one inhabitant of the
-- elementary zero-time laws. This extension is only for that purpose,
-- not a construction of the controlled Poisson process.
abbrev auxP : Parameter := ⟨ℝ × Bool, ℝ, ℝ⟩
def auxD : Input auxP where
  baseRate := 1/2
  fullRate := 1
  reward := 2
  rate := 1
  rho := 1
  effortCost := 0
  full := fun _ => 1
  predictable := fun _ => True
  adapted := fun _ => True
  decomposes := fun _ => True
  stopping := fun _ => True
  flow := fun x h => x (h.1,false)
  impulse := fun x h => x (h.1,true)
  discount := fun r t => Real.exp (-(r*t))
  discountedEvents := fun _ _ _ => 0
  discountedPayments := fun _ _ x _ => x (0,true)
  discountedWork := fun _ _ _ _ => 0
  expect := fun _ g => g 0

theorem zeroIdentities : AtZero auxD (0:ℝ) := by
  refine ⟨trivial,trivial,trivial,fun _ => rfl, fun _ => rfl,?_,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  change Real.exp (-((1:ℝ)*0)) = 1
  rw [mul_zero,neg_zero,Real.exp_zero]
end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  obtain ⟨hd,hr,hn⟩ := sourceSlice auxD (0:ℝ) rfl rfl rfl rfl rfl rfl (fun _ => rfl) zeroIdentities
  exact hn 1 (((hall auxP).2 auxD hd (immediate (0:ℝ)) 1).mp hr)

#print axioms verified

#print axioms sourceSlice

#print axioms forEveryProbability

#print axioms pulseConflict

#print axioms sourceConflict

#print axioms scalarInput

#print axioms zeroIdentities
