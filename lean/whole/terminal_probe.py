"""A depot-only round trip with one zero-demand customer.

The two terminal conventions can have the same objective and disagree on
reachable plans. The branch below leaves every submitted load witness free.
"""

_HELPERS = r"""
namespace OrtopiaTerminal
open WholeReference
open scoped BigOperators

abbrev size : Parameter := ⟨1, 1⟩
def input : Input size :=
  ⟨fun _ => true, fun _ => 0, fun _ _ => 0, fun _ _ => 0, 1, 1⟩
def route : Plan size :=
  ⟨fun _ i j => decide (i ≠ j ∧ i.val < 2 ∧ j.val < 2), fun _ _ => 0⟩
def assignment : Decision size := ⟨route, fun _ _ => 0⟩
def visible : Plan size := ⟨active route, route.handled⟩

theorem admitted : legal input := by
  simp [legal, input]

theorem feasibleRoundTrip : feasible input assignment := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change (∑ j : Fin 3, edge route k (start size) j) =
           (∑ i : Fin 3, edge route k i (finish size))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (0 : ℝ) + (1 + 0) = 1 + (0 + 0)
    simp
  · intro k i
    apply Finset.sum_congr rfl
    intro j _
    simp [assignment, edge, active, route, ne_comm, and_assoc, and_left_comm, and_comm]
  · simp [assignment, route, input]
  · intro k i _
    simp [assignment, route, input]
  · intro k i j _ _
    change (0 : ℝ) + 0 + (edge route k i j - 1) * (1 + 1) ≤ 0
    unfold edge
    split <;> norm_num
  · simp [assignment, input]
  · simp [input]
  · intro k s onlyCustomers two
    have only : ∀ i : Node size, 2 ≤ i.val → i = (2 : Fin 3) := by decide
    have hs : s ⊆ {(2 : Fin 3)} := by
      intro i hi
      exact Finset.mem_singleton.mpr (only i (onlyCustomers i hi))
    exact False.elim ((not_le_of_gt two) (by simpa using Finset.card_le_card hs))
  · exact fun _ => ⟨rfl, rfl⟩
end OrtopiaTerminal
open OrtopiaTerminal
"""

_BRANCH = r"""  | ortopia_try 350000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.refOnly (a := gold OrtopiaTerminal.size)
      (b := submitted OrtopiaTerminal.size) OrtopiaTerminal.input
      OrtopiaTerminal.assignment OrtopiaTerminal.admitted
      OrtopiaTerminal.feasibleRoundTrip ?_ (eqv OrtopiaTerminal.size)
    rintro ⟨y, hy, hp, _⟩
    change y.1 = OrtopiaTerminal.visible at hp
    have counts := hy.2.1 (0 : Fin 1)
    rw [hp] at counts
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at counts
    change (0 : ℕ) + (1 + 0) = 0 + (0 + 0) at counts
    exact Nat.one_ne_zero counts
"""


def alternatives(pid):
    if pid == "P0051":
        return ("Mathlib.Tactic.NormNum.Ineq",), _HELPERS, _BRANCH
    return (), "", ""
