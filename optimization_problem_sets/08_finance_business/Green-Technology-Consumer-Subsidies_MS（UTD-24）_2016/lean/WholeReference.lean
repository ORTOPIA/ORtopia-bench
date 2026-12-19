import SelectedModel

namespace WholeReference
/- The fully specified numeric family in the symbol-free statement (last
paragraph) fixes c=3, Gamma=3, nominal demand 8-2(p-r), and uniform noise
on [-1,1]. The admissible prices are the whole interval [0,r+7/2].
The truncated-sale expectation below is the exact elementary uniform integral. -/
abbrev Parameter := Unit
abbrev Input (_ : Parameter) := Unit
abbrev Plan (_ : Parameter) := ConsumerSubsidyScopes.Plan
abbrev Value (_ : Parameter) := ℝ
noncomputable section
private def admitted (r p q : ℝ) := 0≤q ∧ 0≤p ∧ p≤r+7/2
private def sales (r p q : ℝ) : ℝ :=
  let mean := 8-2*(p-r)
  if q≤mean-1 then q else if mean+1≤q then mean else mean-(mean+1-q)^2/4
private def profit (r p q : ℝ) := p*sales r p q-3*q
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun _ x => 0≤x.subsidy ∧ admitted x.subsidy x.price x.units ∧
    3≤sales x.subsidy x.price x.units ∧
    ∀ price quantity, admitted x.subsidy price quantity →
      profit x.subsidy price quantity ≤ profit x.subsidy x.price x.units
  observe := fun _ x => x
  value := fun _ x => x.subsidy*sales x.subsidy x.price x.units
  sense := .min
end
end WholeReference
