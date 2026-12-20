import Init

namespace ReformulationCheck

attribute [local instance] Classical.propDecidable

structure Data (H S V : Type) where
  maxPrice : S
  desiredDuration : S → S
  usageUtility : S → S
  waitingCost : S → S
  predictable : (H → S) → Prop
  adapted : (H → S) → Prop
  preWork : (H → S) → H → S
  initialPreWork : (H → S) → S
  /-- Workload dynamics (9), given realized service increments. -/
  workloadDynamics : (H → S) → (H → S) → Prop
  /-- Arrival integral, expectation, division by horizon and limit inferior. -/
  longRunArrivalRevenue : (H → S) → V

variable {H S V : Type}
def joins [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V)
    (p w : H → S) (s : H) : Prop :=
  0 ≤ d.usageUtility (d.desiredDuration (p s)) - p s * d.desiredDuration (p s) -
    d.waitingCost (d.preWork w s)

noncomputable def served [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V)
    (p w : H → S) : H → S :=
  fun s => if joins d p w s then d.desiredDuration (p s) else 0

def domain [LE S] [OfNat S 0] (d : Data H S V) (p w : H → S) : Prop :=
  d.predictable p ∧ d.adapted w ∧ d.initialPreWork w = 0 ∧ ∀ s, 0 ≤ p s ∧ p s ≤ d.maxPrice ∧ 0 ≤ w s

def sourceOutcomes [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V)
    (p w : H → S) (z : V) : Prop :=
  (domain d p w ∧ d.workloadDynamics w (served d p w) ∧
      d.longRunArrivalRevenue (fun s => p s * served d p w s) = z)

def rebuiltOutcomes [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V)
    (p w : H → S) (z : V) : Prop :=
  ∃ duration : H → S, domain d p w ∧
      (∀ s, (joins d p w s → duration s = d.desiredDuration (p s)) ∧
            (¬ joins d p w s → duration s = 0)) ∧
      d.workloadDynamics w duration ∧
      d.longRunArrivalRevenue (fun s => p s * duration s) = z

/-- Replacing the indicator in (6) by a realized-service variable and two
exclusive cases preserves both the workload dynamics and the average revenue.
The weak inequality is essential: a zero-surplus customer joins. -/
theorem equivalent [LE S] [OfNat S 0] [Sub S] [Mul S] (d : Data H S V)
    (p w : H → S) (z : V) :
    sourceOutcomes d p w z ↔ rebuiltOutcomes d p w z := by
  unfold sourceOutcomes rebuiltOutcomes
  constructor
  · intro ⟨hd, hw, hz⟩
    refine ⟨served d p w, hd, ?_, hw, hz⟩
    intro s
    constructor <;> intro h <;> simp [served, h]
  · intro ⟨duration, hd, hc, hw, hz⟩
    have eqv : duration = served d p w := by
      funext s
      by_cases h : joins d p w s
      · simpa [served, h] using (hc s).1 h
      · simpa [served, h] using (hc s).2 h
    cases eqv
    exact ⟨hd, hw, hz⟩

end ReformulationCheck
