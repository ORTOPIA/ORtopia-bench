"""A singleton-cluster probe for the public orientation of undirected edges.

The depot shuttle uses one edge twice. The reference records the forward
coordinate and masks its reverse. A symmetric observation can therefore
describe the same trip but produce a distinct public plan. The proof must
establish feasibility and the observation mismatch for the actual submission.
"""

_HELPERS = r"""
namespace OrtopiaPair
open WholeReference

abbrev size : Parameter := ⟨1, 1⟩
def input : Input size := ⟨fun _ => (0 : Fin 1), fun _ => 1, 1, 1, fun _ _ => 0, fun _ _ => 0⟩
def plan : Plan size := fun e => if e.1 = e.2 then 0 else 2
def reverse : Edge size := (some (0 : Fin 1), none)

theorem legal : (gold size).accepts input := by
  refine ⟨zero_lt_one, fun _ => zero_lt_one, ?_, fun _ _ _ => rfl, ?_⟩
  · intro c
    have hc : c = (0 : Fin 1) := Fin.eq_zero c
    subst c
    refine ⟨⟨(0 : Fin 1), rfl⟩, ?_⟩
    change (1 : ℝ) + 0 ≤ 1
    exact le_of_eq (add_zero _)
  · intro i j h
    exact (h ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim

theorem reverseZero (x : Plan size) : (gold size).observe input x reverse = 0 := by
  rfl

theorem reverseTwo : plan reverse = 2 := by
  rfl

end OrtopiaPair
"""

_PROBE = r"""  | ortopia_try 350000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold OrtopiaPair.size) (b := submitted OrtopiaPair.size)
      OrtopiaPair.input OrtopiaPair.plan OrtopiaPair.legal ?_ ?_ (h OrtopiaPair.size)
    · simp [submitted, OrtopiaPair.plan, OrtopiaPair.input, OrtopiaPair.size,
            Fin.sum_univ_one, eq_comm]
      constructor
      · intro j
        rw [Fin.eq_zero j]
        simp
      · intro S hS
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hS
        rw [Fin.eq_zero i] at hi
        exact ⟨1, by simp [hi]⟩
    · rintro ⟨x, _, heq, _⟩
      have hrev := congrFun heq OrtopiaPair.reverse
      change (gold OrtopiaPair.size).observe OrtopiaPair.input x OrtopiaPair.reverse =
        OrtopiaPair.plan OrtopiaPair.reverse at hrev
      rw [OrtopiaPair.reverseZero, OrtopiaPair.reverseTwo] at hrev
      exact (two_ne_zero : (2 : ℝ) ≠ 0) hrev.symm
"""


def alternatives(pid):
    if pid == "P0048":
        return (), _HELPERS, _PROBE
    return (), "", ""

