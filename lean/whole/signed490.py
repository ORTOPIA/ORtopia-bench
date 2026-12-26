"""Policy support outside the submitted nonnegative-inventory domain.

Use horizon two, lead one, holding and lost-sales cost one, and equal
mass at zero and one demand. The policy is Dirac at zero on all legal
states of the candidate and the zero measure for negative inventory.
The value recursion is evaluated exactly, without estimating integrals.
"""

_HELPERS = """
open MeasureTheory PipelineInitializationScopes
open scoped ENNReal

private abbrev w : GParam := ⟨2,1⟩
private def coins : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
private def exampleData : GInput w := ⟨1,1,coins,(0,fun _ => 0)⟩

private theorem onAtom (a : ℝ) (f : ℝ → ℝ) : Integrable f (Measure.dirac a) := by
  apply (integrable_const (f a)).congr
  simp [Filter.EventuallyEq, ae_dirac_eq]

private theorem legalInput : (WholeReference.model w).accepts exampleData := by
  have point (a : ℝ) : coins {a} = if a = 0 ∨ a = 1 then (1 / 2 : ℝ≥0∞) else 0 := by
    by_cases z : a = 0
    · subst a
      simp [coins,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]
    by_cases o : a = 1
    · subst a
      simp [coins,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]
    simp [coins,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
      Set.indicator, z, o, Ne.symm z, Ne.symm o]
  refine ⟨⟨by decide, by decide, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_, trivial⟩,
    rfl, 1, zero_lt_one, ?_, ?_⟩
  · constructor
    change coins Set.univ = 1
    simp [coins, Measure.add_apply, Measure.smul_apply]
    simpa only [one_div] using ENNReal.add_halves 1
  · rw [ae_iff]
    simp [exampleData,coins,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator]
  · exact ((onAtom 0 (fun z => z^3)).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by simp)).add_measure
      ((onAtom 1 (fun z => z^3)).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by simp))
  · intro a
    change coins {a} ≠ 1
    rw [point]
    split
    · intro h
      have b := ENNReal.add_halves 1
      rw [h] at b
      have c := congrArg ENNReal.toReal b
      norm_num [ENNReal.toReal_add] at c
    · exact zero_ne_one
  · simpa only [if_pos (Or.inl rfl : (0 : ℝ) = 0 ∨ 0 = 1)] using point 0
  · change coins {1} = 1 / 2
    rw [point, if_pos (Or.inr rfl)]

private def act : GPlan w where
  orders := fun _ s => if s.1 ≥ 0 then Measure.dirac 0 else 0
private def netAmount (s : State w) (z : ℝ) := s.1 + s.2 (0 : Fin 1) - z
private def stepCost (s : State w) (z : ℝ) :=
  ENNReal.ofReal (exampleData.holding * max (netAmount s z) 0 +
                 exampleData.lost * max (-(netAmount s z)) 0)
private def terminalV (s : State w) : ℝ≥0∞ := ∫⁻ z, stepCost s z ∂exampleData.demand
private def updateV (t : Fin 2) (f : State w → ℝ≥0∞) (s : State w) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ z, (if t.val = 0 then 0 else stepCost s z) +
    f (max (netAmount s z) 0,fun _ => a) ∂exampleData.demand ∂(act.orders t s)
private def vals : Fin 3 → State w → ℝ≥0∞ :=
  Fin.cases (updateV 0 (updateV 1 terminalV)) (Fin.cases (updateV 1 terminalV) (fun _ => terminalV))

"""

_PROBE = """  | ortopia_try 900000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.candOnly (a := gold w) (b := submitted w) exampleData (act,vals)
      legalInput ?_ ?_ (eqv w)
    · refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro t
        constructor
        · intro s h
          change IsProbabilityMeasure (act.orders t s) ∧ _
          simp only [act, if_pos h.1]
          exact ⟨inferInstance, by simp [Measure.dirac_apply, Set.indicator]⟩
        · intro b
          have A : MeasurableSet {s : State w | s.1 ≥ 0 ∧ ∀ i, s.2 i ≥ 0} := by
            have eq : {s : State w | s.1 ≥ 0 ∧ ∀ i, s.2 i ≥ 0} =
                {s : State w | s.1 ≥ 0} ∩ {s : State w | s.2 (0 : Fin 1) ≥ 0} := by
              ext s
              refine ⟨fun h => ⟨h.1,h.2 0⟩, fun h => ⟨h.1, fun i => ?_⟩⟩
              rw [show i = (0 : Fin 1) from Subsingleton.elim ..]
              exact h.2
            rw [eq]
            refine (measurableSet_le measurable_const measurable_fst).inter ?_
            change MeasurableSet {s : ℝ × (Fin 1 → ℝ) | 0 ≤ s.2 0}
            have hs : Measurable (fun s : ℝ × (Fin 1 → ℝ) => s.2) := measurable_snd
            have ht : Measurable (fun f : Fin 1 → ℝ => f 0) := measurable_pi_apply _
            have hl : Measurable (fun s : ℝ × (Fin 1 → ℝ) => s.2 0) := by
              simpa only [Function.comp_def] using ht.comp hs
            exact measurableSet_le measurable_const hl
          apply Measurable.ite A _ measurable_const
          have B : MeasurableSet {s : State w | s.1 ≥ 0} :=
            measurableSet_le measurable_const measurable_fst
          let F := fun m : Measure ℝ => (m {z | z ≤ b}).toReal
          have M : Measurable (fun s : State w => if s.1 ≥ 0 then F (Measure.dirac 0) else F 0) :=
            Measurable.ite B measurable_const measurable_const
          convert M using 1
          funext s
          by_cases hs : s.1 ≥ 0 <;> simp [act,F,hs]
      · intro t s _
        change Fin 2 at t
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl
    · rintro ⟨u,hu,hplan,_⟩
      change u = act at hplan
      subst u
      have hp := ((hu (0 : Fin 2)).2 (-1,fun _ => 0)).1
      have hu0 := hp.measure_univ
      norm_num [act] at hu0
"""


def alternatives(pid):
    if pid != "P0490":
        return (), "", ""
    return ("Mathlib.Tactic.NormNum",), _HELPERS, _PROBE
