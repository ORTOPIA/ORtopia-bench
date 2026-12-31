import WholeReference

/- P0510. Frozen draft lines 124–152, 240–248, 274–299, 314–327.
   The theorem begins at global best responses. It does not infer them
   from local stochastic differential equations or assume they exist. -/
namespace MenuProjection
open WholeReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter}

abbrev Process (p : Parameter) := p.History → ℝ

def legal (d : Input p) (a : Process p) : Prop :=
  d.progressive a ∧ ∀ h, a h = 0 ∨ a h = d.effortMax

def controls (d : Input p) (w a : Process p) : Prop :=
  d.observed w ∧ d.observed a ∧ legal d a ∧ ∀ h, 0 ≤ w h ∧ w h ≤ d.wageCap

def U (d : Input p) (θ : ℝ) (w a : Process p) : ℝ :=
  d.normalized d.discount d.volatility a (fun h => θ * d.utility (w h) - d.effortCost (a h))

def best (d : Input p) (θ : ℝ) (w a : Process p) :=
  legal d a ∧ ∀ b, legal d b → U d θ w b ≤ U d θ w a

def high (d : Input p) (x : Plan p) := U d d.thetaGood x.goodWage x.goodEffort
def low (d : Input p) (x : Plan p) := U d d.thetaBad x.badWage x.badEffort

-- These two properties are consequences of the draft's monotone utility
-- and normalized expectation. The public structure exposes functions
-- without axioms, so the properties are named rather than inferred.
def EconomicLaw (d : Input p) : Prop :=
  (∀ w, 0 ≤ w → w ≤ d.wageCap → 0 ≤ d.utility w) ∧
  ∀ a : Process p, legal d a → ∀ f g : Process p, (∀ h, f h ≤ g h) →
    d.normalized d.discount d.volatility a f ≤ d.normalized d.discount d.volatility a g

theorem dominance (d : Input p) (hd : (model p).accepts d) (law : EconomicLaw d)
    (w a : Process p) (ha : controls d w a) :
    U d d.thetaBad w a ≤ U d d.thetaGood w a := by
  apply law.2 a ha.2.2.1
  intro h
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_right (le_of_lt hd.1.1)
    (law.1 (w h) (ha.2.2.2 h).1 (ha.2.2.2 h).2)

-- bOnG is the low type's response to the high contract.
-- gOnB is only needed if the second contract is actually offered.
def Responses (d : Input p) (x : Plan p) (bOnG gOnB : Process p) :=
  best d d.thetaBad x.goodWage bOnG ∧
  (x.hireBoth → best d d.thetaGood x.badWage gOnB)

-- At the primitive level there is only one participation test in the
-- screening branch. In the single-contract branch the absent contract
-- is represented by zero functions, as required by the public plan.
def menu (d : Input p) (x : Plan p) (bOnG gOnB : Process p) :=
  controls d x.goodWage x.goodEffort ∧ best d d.thetaGood x.goodWage x.goodEffort ∧
  (x.hireBoth →
    controls d x.badWage x.badEffort ∧ best d d.thetaBad x.badWage x.badEffort ∧
    d.reservation ≤ low d x ∧ U d d.thetaGood x.badWage gOnB ≤ high d x ∧
    U d d.thetaBad x.goodWage bOnG ≤ low d x) ∧
  (¬ x.hireBoth → (∀ h, x.badWage h = 0 ∧ x.badEffort h = 0) ∧
    d.reservation ≤ high d x ∧ U d d.thetaBad x.goodWage bOnG ≤ d.reservation)

theorem highParticipation (d : Input p) (hd : (model p).accepts d)
    (law : EconomicLaw d) (x : Plan p) (bOnG gOnB : Process p)
    (br : Responses d x bOnG gOnB) (m : menu d x bOnG gOnB) :
    d.reservation ≤ high d x := by
  by_cases both : x.hireBoth
  · obtain ⟨ctl,_,ir,ic,_⟩ := m.2.2.1 both
    exact ir.trans ((dominance d hd law _ _ ctl).trans
      (((br.2 both).2 x.badEffort ctl.2.2.1).trans ic))
  · exact (m.2.2.2 both).2.1

-- Forward transfer expands each best-response test into comparisons with
-- all deviations. Reverse transfer evaluates these inequalities at the two
-- certified responses. Neither implication requires uniqueness.
theorem comparison (d : Input p) (hd : (model p).accepts d) (law : EconomicLaw d)
    (x : Plan p) (bOnG gOnB : Process p) (br : Responses d x bOnG gOnB) :
    menu d x bOnG gOnB ↔ (model p).feasible d x := by
  constructor
  · intro m
    refine ⟨⟨m.1,highParticipation d hd law x bOnG gOnB br m⟩,?_,?_,?_⟩
    · intro both
      obtain ⟨ctl,_,ir,_,_⟩ := m.2.2.1 both
      exact ⟨ctl,ir⟩
    · exact fun h => (m.2.2.2 h).1
    · intro a ha
      refine ⟨m.2.1.2 a ha,?_,?_⟩
      · intro both
        obtain ⟨_,bb,_,ig,ib⟩ := m.2.2.1 both
        exact ⟨((br.2 both).2 a ha).trans ig,bb.2 a ha,(br.1.2 a ha).trans ib⟩
      · intro one
        exact (br.1.2 a ha).trans (m.2.2.2 one).2.2
  · rintro ⟨⟨hg,ir⟩,hb,zero,dev⟩
    refine ⟨hg,⟨hg.2.2.1,fun a ha => (dev a ha).1⟩,?_,?_⟩
    · intro both
      obtain ⟨ctl,irb⟩ := hb both
      exact ⟨ctl,⟨ctl.2.2.1,fun a ha => ((dev a ha).2.1 both).2.1⟩,irb,
        ((dev gOnB (br.2 both).1).2.1 both).1,((dev bOnG br.1.1).2.1 both).2.2⟩
    · intro one
      exact ⟨zero one,ir,(dev bOnG br.1.1).2.2 one⟩

def profit (d : Input p) (w a : Process p) : ℝ :=
  d.normalized d.discount d.volatility a (fun h => a h - w h)

theorem pay (d : Input p) (x : Plan p) :
    (model p).value d x =
      (if x.hireBoth then d.probGood * profit d x.goodWage x.goodEffort +
        d.probBad * profit d x.badWage x.badEffort
       else profit d x.goodWage x.goodEffort) := by
  classical
  rfl

end
end MenuProjection
#print axioms MenuProjection.dominance
#print axioms MenuProjection.highParticipation
#print axioms MenuProjection.comparison
#print axioms MenuProjection.pay
