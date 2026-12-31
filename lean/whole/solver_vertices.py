"""A finite vertex reduction for arbitrary-horizon linear safety constraints.

Each time step is a convex combination of matrices. Propagating a linear
inequality backwards through all matrix words is equivalent to checking it
for every admissible sequence of mixtures. No horizon or dimension is fixed.
"""

IMPORTS = ("Mathlib.Algebra.Order.BigOperators.Group.Finset", "Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Data.Real.Basic", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    return ("Nat.rec" in reference and "List.foldr" in compiled.get("feasible", "")
            and "∑" in reference)


PROOF = """
open scoped BigOperators
namespace VertexSearch
variable {m n : ℕ}

def dot (a x : Fin n → ℝ) := ∑ k, a k * x k

def pull (A : Fin m → Fin n → Fin n → ℝ) (j : Fin m) (a : Fin n → ℝ) (k : Fin n) :=
  ∑ i, A j i k * a i

def act (A : Fin m → Fin n → Fin n → ℝ) (w : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  ∑ k, (∑ j, w j * A j i k) * x k

theorem dual (A : Fin m → Fin n → Fin n → ℝ) (w : Fin m → ℝ) (a x : Fin n → ℝ) :
    dot a (act A w x) = ∑ j, w j * dot (pull A j a) x := by
  simp only [dot, act, pull, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intros
  ring

def state (A : Fin m → Fin n → Fin n → ℝ) (w : ℕ → Fin m → ℝ) (x : Fin n → ℝ) :=
  Nat.rec (motive := fun _ => Fin n → ℝ) x (fun t z => act A (w t) z)

def simplex (w : ℕ → Fin m → ℝ) := ∀ t, (∑ j, w t j) = 1 ∧ ∀ j, w t j ≥ 0

def vertex (j k : Fin m) : ℝ := if k = j then 1 else 0

theorem vertexOK (j : Fin m) : simplex (fun _ => vertex j) := by
  intro t
  constructor
  · simp [vertex]
  · intro k
    by_cases h : k = j <;> simp [vertex, h]

theorem prepend (A : Fin m → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (v : Fin m → ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ) :
    state A (fun i => Nat.casesOn i v w) x (t+1) = state A w (act A v x) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (act A (w t)) ih

theorem vertices {ι : Type} (A : Fin m → Fin n → Fin n → ℝ)
    (a : ι → Fin n → ℝ) (b : ι → ℝ) (x : Fin n → ℝ) (hm : 0 < m) :
    (∀ w, simplex w → ∀ t i, dot (a i) (state A w x t) ≤ b i) ↔
    (∀ i (l : List (Fin m)), dot (l.foldr (pull A) (a i)) x ≤ b i) := by
  constructor
  · intro h i l
    induction l generalizing x with
    | nil => exact h _ (vertexOK ⟨0, hm⟩) 0 i
    | cons j l ih =>
      have next := ih (act A (vertex j) x) (by
        intro w hw t i
        rw [← prepend]
        apply h
        intro r
        cases r with
        | zero => exact vertexOK j 0
        | succ s => exact hw s)
      rw [dual] at next
      simpa [vertex] using next
  · intro h w hw t i
    suffices hall : ∀ l : List (Fin m), dot (l.foldr (pull A) (a i)) (state A w x t) ≤ b i from
      hall []
    induction t with
    | zero => exact h i
    | succ t ih =>
      intro l
      change dot _ (act A (w t) (state A w x t)) ≤ b i
      rw [dual]
      calc
        _ ≤ ∑ j, w t j * b i :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (j :: l)) ((hw t).2 j)
        _ = _ := by rw [← Finset.sum_mul, (hw t).1, one_mul]

end VertexSearch
"""


def source(reference, compiled):
    return PROOF + """
set_option linter.unreachableTactic false
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 450000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      dsimp only [gold, submitted, WholeReference.model] at hd hx ⊢
      apply (VertexSearch.vertices _ _ _ _ ?_).mp
      · exact hx
      · ortopia_from hd
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      dsimp only [gold, submitted, WholeReference.model] at hd hx ⊢
      apply (VertexSearch.vertices _ _ _ _ ?_).mpr
      · exact hx
      · ortopia_from hd
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
