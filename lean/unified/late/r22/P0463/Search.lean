import Mathlib.Data.Real.Basic
namespace Search463

-- weighted_law, subset_values. One atom with demand vector (1,3).
-- One depot, one satellite, FE=5, SE=4, eta=1.
def load (a b : Bool) : ℕ := (if a then 1 else 0) + (if b then 3 else 0)
def candidate (k : ℕ) : Prop := ∃ a b, load a b + k = 4 ∧ load a b ≤ 4
def ceiling (mean n : ℕ) : Prop := 2*mean ≤ n*4 ∧ ∀ m : ℕ, 2*mean ≤ m*4 → n ≤ m
theorem bounds :
    5 / 4 = (1:ℕ) ∧ (∀ a b, load a b ≤ 4) ∧ candidate 0 ∧
    ceiling 1 1 ∧ ceiling 3 2 ∧ ¬ ∃ n, ceiling 1 n ∧ ceiling 3 n := by
  have h : ∀ a b, load a b ≤ 4 := by
    intro a b
    cases a <;> cases b <;> decide
  refine ⟨by decide, h, ⟨true,true,rfl, h _ _⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  · intro m hm
    omega
  · intro m hm
    omega
  · rintro ⟨n,hn,kn⟩
    have := hn.2 1 (by decide)
    have := kn.1
    omega

-- fe_routes, se_routes, all_trees, tree_identity. FE can carry just one route.
-- empty, A, B, AB, BA. Costs use the depot edge once (4) and every used SE edge once (1).
structure Plan where
  empty : ℕ
  a : ℕ
  b : ℕ
  ab : ℕ
  ba : ℕ
def valid (L : ℕ) (x : Plan) :=
  x.empty ≤ 1 ∧ x.a ≤ 1 ∧ x.b ≤ 1 ∧ x.ab ≤ 1 ∧ x.ba ≤ 1 ∧
  x.a + x.ab + x.ba = 1 ∧ x.b + x.ab + x.ba = 1 ∧
  L ≤ x.empty + x.a + x.b + x.ab + x.ba
def cost (x : Plan) := 4*x.empty + 5*x.a + 5*x.b + 7*x.ab + 7*x.ba
def optimum (L v : ℕ) := (∃ x, valid L x ∧ cost x = v) ∧ ∀ x, valid L x → v ≤ cost x
theorem sensitivity : optimum 1 7 ∧ optimum 2 10 := by
  refine ⟨⟨⟨⟨0,0,0,1,0⟩, ?_, rfl⟩, ?_⟩, ⟨⟨⟨0,1,1,0,0⟩, ?_, rfl⟩, ?_⟩⟩
  · simp [valid]
  · intro x hx
    unfold valid at hx
    unfold cost
    omega
  · simp [valid]
  · intro x hx
    unfold valid at hx
    unfold cost
    omega
#print axioms bounds
#print axioms sensitivity
end Search463
