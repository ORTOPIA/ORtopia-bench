"""Admitted one-path inputs for the public P0082 multistage contract."""

# Every stage has a real action and two resource inequalities v >= 0 and
# -v >= 0. This makes the local set compact and supplies zero recourse
# without declaring that an arbitrary candidate policy is feasible.
_HELPERS = """
open scoped BigOperators
open MeasureTheory
private def w : GParam := ⟨@horizon@,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 2⟩
private def atom : WholeReference.Path w := fun t _ => if t.val = 0 then 1 else (@level@)
private def d0 : GInput w where
  law := Measure.dirac atom
  support := {atom}
  cost := fun _ _ _ => 1
  rhs := fun _ _ _ => 0
  minimum := fun _ _ _ => 0
  stateMatrix := fun _ _ _ _ => 0
  previousMatrix := fun _ _ _ _ _ => 0
  resourceMatrix := fun _ _ r _ => if r.val = 0 then 1 else -1

private theorem integrableAtom (f : WholeReference.Path w → ℝ) :
    Integrable f (Measure.dirac atom) := by
  apply (integrable_const (f atom)).congr
  simp [Filter.EventuallyEq, ae_dirac_eq]

private theorem onlyZero (v : Fin 1 → ℝ)
    (h : ∀ r : Fin 2, (0:ℝ) ≤ ∑ i : Fin 1, (if r.val = 0 then (1:ℝ) else -1) * v i) : v = 0 := by
  have hp := h 0
  have hn := h 1
  simp [Fin.sum_univ_one] at hp hn
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim ..
  rw [hi]
  exact le_antisymm hn hp

private theorem pathAdmitted : (WholeReference.model w).accepts d0 := by
  refine ⟨?_, rfl, fun _ => Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac atom))
  · exact fun _ => ⟨fun _ => measurable_const, fun _ => ⟨measurable_const, fun _ => measurable_const⟩,
      fun _ _ _ _ => measurable_const, fun _ => ⟨measurable_const, fun _ => measurable_const⟩⟩
  · intro ω
    change ω ∈ ({atom} : Set (WholeReference.Path w)) ↔
      ∀ U : Set (WholeReference.Path w), IsOpen U → ω ∈ U → Measure.dirac atom U ≠ 0
    constructor
    · intro h U _ hU
      rw [Set.mem_singleton_iff.mp h] at hU
      rw [Measure.dirac_apply_of_mem hU]
      exact one_ne_zero
    · intro h
      by_contra bad
      apply h {atom}ᶜ isOpen_compl_singleton bad
      simp [Measure.dirac_apply]
  · intro ω h i
    rw [Set.mem_singleton_iff.mp h]
    rfl
  · intro t
    refine ⟨?_, integrableAtom _⟩
    filter_upwards with ω
    apply Set.Subsingleton.isCompact
    intro a ha b hb
    exact (onlyZero a ha.2).trans (onlyZero b hb.2).symm
  · intro ω _ t y _
    refine ⟨fun _ => 0, ⟨fun i hi => False.elim (Nat.not_lt_zero _ hi), fun r => ?_⟩,
      fun r => Fin.elim0 r⟩
    simp [d0]
  · exact fun _ _ => integrableAtom _
"""


def sample(seed):
    """Use all seed components without introducing any submission-dependent facts."""
    horizon, level, raw = seed
    helpers = _HELPERS.replace("@horizon@", str(horizon)).replace("@level@", str(level))
    plan = f"exact (⟨fun _ _ _ => ({raw})⟩ : GPlan w)"
    return helpers, "exact w", "exact d0", plan, "| exact pathAdmitted "
