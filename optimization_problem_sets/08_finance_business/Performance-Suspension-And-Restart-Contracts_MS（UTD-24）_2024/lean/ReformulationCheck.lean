import Init

namespace ReformulationCheck

inductive Mode where
  | suspended | working
  deriving DecidableEq

def fee [OfNat S 0] (cost : S) : Mode → Mode → S
  | .suspended, .working => cost
  | _, _ => 0

structure Data (H S V : Type) where
  before : H → Mode
  after : H → Mode
  flowPay : H → S
  impulsePay : H → S
  prePromise : H → S
  arrivalJump : H → S
  switchJump : H → S
  promise : H → S
  cap : S
  effortCost : S
  beta : S
  startCost : S
  switchingProcessAndIntegrability : Prop
  promiseKeeping : Prop
  /-- Expected discounted operating receipts less wages, net operating costs
  and the supplied stream of switching fees, including time zero. -/
  payoff : (H → S) → V

variable {H S V : Type}

def common [LE S] [OfNat S 0] [Neg S] (d : Data H S V) : Prop :=
  d.switchingProcessAndIntegrability ∧ d.promiseKeeping ∧ ∀ h,
    0 ≤ d.impulsePay h ∧ 0 ≤ d.flowPay h ∧ 0 ≤ d.promise h ∧ d.promise h ≤ d.cap ∧
    -d.prePromise h ≤ d.arrivalJump h ∧ d.switchJump h ≤ d.prePromise h

def sourceOutcomes [LE S] [OfNat S 0] [Neg S] (d : Data H S V) (z : V) : Prop :=
  (common d ∧
      (∀ h, (if d.after h = .working then d.effortCost else 0) ≤ d.flowPay h) ∧
      (∀ h, d.after h = .working → d.beta ≤ d.arrivalJump h) ∧
      d.payoff (fun h => fee d.startCost (d.before h) (d.after h)) = z)

def rebuiltOutcomes [LE S] [OfNat S 0] [Neg S] (d : Data H S V) (z : V) : Prop :=
  (common d ∧
      (∀ h, d.after h = .working → d.effortCost ≤ d.flowPay h ∧ d.beta ≤ d.arrivalJump h) ∧
      d.payoff (fun h => if d.before h = .suspended ∧ d.after h = .working
                         then d.startCost else 0) = z)

/-- The transition lookup equals a charge on starts and restarts only;
LL and local working-mode IC become implications for explicit modes.
The same discounting operator receives pointwise identical fees. -/
theorem equivalent [LE S] [OfNat S 0] [Neg S] (d : Data H S V) (z : V) :
    sourceOutcomes d z ↔ rebuiltOutcomes d z := by
  unfold sourceOutcomes rebuiltOutcomes
  have amounts : (fun h => fee d.startCost (d.before h) (d.after h)) =
      (fun h => if d.before h = .suspended ∧ d.after h = .working then d.startCost else 0) := by
    funext h
    cases d.before h <;> cases d.after h <;> rfl
  rw [amounts]
  constructor
  · intro ⟨hc, hl, hi, hz⟩
    refine ⟨hc, ?_, hz⟩
    intro h ha
    exact ⟨by simpa [ha] using hl h, hi h ha⟩
  · intro ⟨hc, hw, hz⟩
    refine ⟨hc, ?_, fun h ha => (hw h ha).2, hz⟩
    intro h
    by_cases ha : d.after h = .working
    · simpa [ha] using (hw h ha).1
    · simpa [ha] using (hc.2.2 h).2.1

end ReformulationCheck
