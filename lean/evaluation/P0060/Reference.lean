import Contract
open Contract Pilot

-- (25a–d). The active mask enumerates each scenario's K_s supplied records.
def Reference.model (p : Parameter) : Form p where
  accepts := fun d => (∃ _ : Fin p.n, True) ∧ (∃ _ : Fin p.s, True) ∧ ∀ s, ∃ k, d.active s k = true
  balance := fun d x => sum p.n (fun i => d.rate i * x.allocated i) = d.total
  assessment := fun d x => ∀ s k, d.active s k = true → x.rho s ≥
    0 - (d.tauRisk s k * x.allowance) + sum p.n (fun i => d.tauAlloc s k i * x.allocated i) -
    sum p.n (fun i => d.tauAlloc s k i * d.observed s i) - sum p.n (fun i => d.tauSeven s k i) +
    sum p.n (fun i => d.tauEight s k i)
  amountDomain := fun _ x => ∀ i, 0 ≤ x.allocated i
  riskDomain := fun _ x => 0 ≤ x.allowance
  extra := fun _ _ => True
  objective := fun d x => 0 - sum p.n (fun i => d.benefit i * x.allocated i) +
    d.price * x.allowance + sum p.s x.rho
  sense := .min
