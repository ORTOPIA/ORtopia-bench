import Init

namespace ReformulationCheck

/-- A decision C is a pair (cumulative payment process, termination time).
E is the set of rates/effort paths; H and Ω are time/history and sample paths. -/
structure Data (C E H Ω S V : Type) where
  full : E
  predictableEffort : E → Prop
  adaptedPayment : C → Prop
  stoppingTime : C → Prop
  paymentDecomposition : C → Prop
  impulse : C → H → S
  rate : C → H → S
  utility : C → E → S
  netRevenueBeforeStop : C → Ω → S
  discountedBaselineAtStop : C → Ω → S
  expectedAtFullEffort : (Ω → S) → V

variable {C E H Ω S V : Type}

def cashRows [LE S] [OfNat S 0] (d : Data C E H Ω S V) (c : C) : Prop :=
  d.adaptedPayment c ∧ d.stoppingTime c ∧ d.paymentDecomposition c ∧
  ∀ t, 0 ≤ d.impulse c t ∧ 0 ≤ d.rate c t

def profit [Add S] (d : Data C E H Ω S V) (c : C) : V :=
  d.expectedAtFullEffort (fun ω => d.netRevenueBeforeStop c ω + d.discountedBaselineAtStop c ω)

def sourceOutcomes [LE S] [OfNat S 0] [Add S] (d : Data C E H Ω S V) (c : C) (z : V) : Prop :=
  (cashRows d c ∧ (∀ e, d.predictableEffort e → d.utility c e ≤ d.utility c d.full) ∧
      profit d c = z)

def rebuiltOutcomes [LE S] [OfNat S 0] [Add S] (d : Data C E H Ω S V) (c : C) (z : V) : Prop :=
  ∃ ceiling : S, cashRows d c ∧ (∀ e, d.predictableEffort e → d.utility c e ≤ ceiling) ∧
      ceiling ≤ d.utility c d.full ∧ profit d c = z

/-- Factor all effort-deviation inequalities through a common utility bound.
The forward map uses the utility of full effort. The reverse map only needs
transitivity. Contract terms and the baseline payoff after termination
are identical in both models. -/
theorem equivalent [LE S] [OfNat S 0] [Add S]
    (refl : ∀ s : S, s ≤ s)
    (trans : ∀ {a b c : S}, a ≤ b → b ≤ c → a ≤ c)
    (d : Data C E H Ω S V) (c : C) (z : V) :
    sourceOutcomes d c z ↔ rebuiltOutcomes d c z := by
  unfold sourceOutcomes rebuiltOutcomes
  constructor
  · intro ⟨hc, hi, hz⟩
    exact ⟨d.utility c d.full, hc, hi, refl _, hz⟩
  · intro ⟨_, hc, ha, hb, hz⟩
    exact ⟨hc, fun e he => trans (ha e he) hb, hz⟩

end ReformulationCheck
