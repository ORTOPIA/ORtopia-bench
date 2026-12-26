"""Test whether a policy can depend on an as yet unobserved coordinate."""

from whole import measure_inputs


# Under the point mass at (1, 0) the late coordinate is zero. At (1, 1)
# it is one, even though the first-stage histories are identical.
_PLANS = """
private def late : GPlan w where
  action := fun _ ω _ => ω (1 : Fin 2) (0 : Fin 1)
private def ones : WholeReference.Path w := fun _ _ => 1
"""

_PROBE = """  | ortopia_try 650000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold w) (b := submitted w) d0 late pathAdmitted ?_ ?_ (h w)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ω hω u hu i
        rw [Set.mem_singleton_iff.mp hω, Set.mem_singleton_iff.mp hu.1]
      · intro t g hg i b
        by_cases hb : (0 : ℝ) ≤ b
        · have eq : (fun ω : WholeReference.Path w => ω ∈ d0.support ∧ late.action t ω i ≤ b) =
              (fun ω => ω ∈ d0.support) := by
            funext ω
            exact propext ⟨And.left, fun hω => ⟨hω, by rw [Set.mem_singleton_iff.mp hω]; exact hb⟩⟩
          rw [eq]
          exact hg.1
        · have eq : (fun ω : WholeReference.Path w => ω ∈ d0.support ∧ late.action t ω i ≤ b) =
              (fun ω => ω ∈ d0.support ∧ ω ∉ d0.support) := by
            funext ω
            apply propext
            constructor
            · rintro ⟨hω, hv⟩
              rw [Set.mem_singleton_iff.mp hω] at hv
              exact False.elim (hb hv)
            · exact fun hω => False.elim (hω.2 hω.1)
          rw [eq]
          exact hg.2.1 _ hg.1
      · simp only [d0, integral_dirac]
        apply if_pos
        refine ⟨rfl, fun t => ⟨fun i hi => False.elim (Nat.not_lt_zero _ hi), fun j => ?_,
          fun j => Fin.elim0 j⟩⟩
        simp [late, atom]
      · simp [d0, integral_dirac, late, atom]
    · rintro ⟨y,hy,hp,_⟩
      change y = late at hp
      subst y
      have bad := congrFun ((hy.1 (0 : Fin 2)).1 ones) (0 : Fin 1)
      change (1 : ℝ) = 0 at bad
      exact one_ne_zero bad
"""


def alternatives(pid):
    if pid != "P0082":
        return (), "", ""
    helpers, *_ = measure_inputs.sample((1, 0, 1))
    return (), helpers + _PLANS, _PROBE
