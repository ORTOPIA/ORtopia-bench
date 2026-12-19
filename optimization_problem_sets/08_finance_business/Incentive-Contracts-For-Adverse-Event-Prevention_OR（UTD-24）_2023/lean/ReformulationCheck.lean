import Init

namespace ReformulationCheck

/-- T indexes time/history; I indexes agents. X, L and W and their
observability and initial conditions are held fixed while the jump kernel is
reparametrized. Each quantity can be supplied on the paper's stochastic basis. -/
structure Data (T I S : Type) where
  share : T → I → S
  promise : T → I → S
  prePromise : T → I → S
  beta : S
  upperPromise : S
  sum : (I → S) → S
  predictablePaymentsAndShares : Prop
  initialUtilitiesMatch : Prop
  limitedLiability : Prop
  rightContinuousPromise : Prop
  predictableKernel : (T → I → I → S) → Prop
  promiseKeeping : (T → I → I → S) → Prop
  baseProfit : S
  discountedPayments : S

variable {T I S : Type}
abbrev Kernel (T I S : Type) := T → I → I → S

def flip [Sub S] (d : Data T I S) (h : Kernel T I S) : Kernel T I S :=
  fun t i j => d.prePromise t i - h t i j

/-- Recover each signed jump on the same payment, traffic and promise path. -/
theorem roundtrip [Sub S] (invol : ∀ a b : S, a - (a - b) = b)
    (d : Data T I S) (h : Kernel T I S) : flip d (flip d h) = h := by
  funext t i j
  exact invol _ _

def fixedRows [LE S] [OfNat S 0] [OfNat S 1] (d : Data T I S) : Prop :=
  d.predictablePaymentsAndShares ∧ d.initialUtilitiesMatch ∧ d.limitedLiability ∧
  d.rightContinuousPromise ∧ (∀ t, d.sum (d.share t) = 1) ∧
  ∀ t i, 0 ≤ d.share t i ∧ 0 ≤ d.promise t i ∧ d.promise t i ≤ d.upperPromise

def kernelRows [LE S] [Mul S] (d : Data T I S) (h : Kernel T I S) : Prop :=
  d.predictableKernel h ∧ d.promiseKeeping h ∧ ∀ t i, d.beta * d.share t i ≤ h t i i

def sourceOutcomes [LE S] [OfNat S 0] [OfNat S 1] [Sub S] [Mul S] (d : Data T I S) (z : S) : Prop :=
  (∃ h : Kernel T I S, fixedRows d ∧ kernelRows d h ∧
        (∀ t i j, h t i j ≤ d.prePromise t i) ∧ d.baseProfit - d.discountedPayments = z)

def rebuiltOutcomes [LE S] [OfNat S 0] [OfNat S 1] [Sub S] [Mul S] (d : Data T I S) (z : S) : Prop :=
  (∃ k : Kernel T I S, fixedRows d ∧ kernelRows d (flip d k) ∧
        (∀ t i j, 0 ≤ k t i j) ∧ d.baseProfit - d.discountedPayments = z)

/-- The post-event coordinate k = W_before - H turns the jump bound on
the potentially signed kernel into nonnegativity. IC and promise keeping use
the reconstructed signed kernel, including all off-diagonal entries. -/
theorem equivalent [LE S] [OfNat S 0] [OfNat S 1] [Sub S] [Mul S]
    (invol : ∀ a b : S, a - (a - b) = b)
    (orderSub : ∀ a b : S, b ≤ a ↔ 0 ≤ a - b)
    (d : Data T I S) (z : S) :
    sourceOutcomes d z ↔ rebuiltOutcomes d z := by
  unfold sourceOutcomes rebuiltOutcomes
  constructor
  · intro ⟨h, hf, hr, hb, hz⟩
    refine ⟨flip d h, hf, ?_, ?_, hz⟩
    · rw [roundtrip invol]; exact hr
    · intro t i j
      exact (orderSub _ _).mp (hb t i j)
  · intro ⟨k, hf, hr, hk, hz⟩
    refine ⟨flip d k, hf, hr, ?_, hz⟩
    intro t i j
    apply (orderSub _ _).mpr
    change 0 ≤ d.prePromise t i - (d.prePromise t i - k t i j)
    rw [invol]; exact hk t i j

end ReformulationCheck
