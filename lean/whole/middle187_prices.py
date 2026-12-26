"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0441 = (r"""
namespace Prices
theorem tie (a b q r : ℝ) : (a ≤ b ∧ (b = a → q ≤ r)) ↔ (a < b ∨ a = b ∧ q ≤ r) := by
  constructor
  · rintro ⟨h,h'⟩
    rcases lt_or_eq_of_le h with hl|he
    · exact .inl hl
    · exact .inr ⟨he,h' he.symm⟩
  · rintro (h|⟨e,k⟩)
    · exact ⟨h.le,fun e => (h.ne e.symm).elim⟩
    · exact ⟨e.le,fun _ => k⟩
end Prices
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    have both : ∀ (d : GInput p) (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x := by
      intro d x
      have h : True := trivial
      simp only [gold,WholeReference.model,SubsidyEconomicResponse.model,submitted,Prices.tie]
      ortopia_open h [SubsidyEconomicResponse.maximizing, SubsidyEconomicResponse.domain]
      simp only [and_assoc]
      constructor
      · rintro ⟨a,b,c,e,f,g,h⟩
        exact ⟨a,c,e,f,g,h,b⟩
      · rintro ⟨a,c,e,f,g,h,b⟩
        exact ⟨a,b,c,e,f,g,h⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(both d x).mp h,rfl,rfl⟩
    · exact fun d _ x h => ⟨x,(both d x).mpr h,rfl,rfl⟩
""")

_PROOFS = {
    "P0441": _P0441,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

