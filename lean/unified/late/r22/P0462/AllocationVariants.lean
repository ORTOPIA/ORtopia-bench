import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

namespace AllocationVariants
open scoped BigOperators
set_option autoImplicit false
noncomputable section

inductive AllocationRule where
  | divisible | wholeUnits
abbrev Customer (n : Nat) := Fin n
abbrev Node (n : Nat) := Option (Customer n)
abbrev Route (n : Nat) := List (Customer n)
abbrev Plan (n : Nat) := Finset (Route n)
structure Input (n : Nat) where
  cost : Node n → Node n → ℝ
  capacity : ℝ
  target : ℝ
  -- Index k denotes positive demand k+1. All customers have the same law.
  mass : Nat → ℝ
  mean : ℝ
  -- Optional operating data of the submission. Positions and demand are 1-based.
  states : Route n → Nat → Set ℝ
  offers : Route n → Nat → ℝ → Nat → Set ℝ

def series (g : Nat → ℝ) : ℝ := sSup (Set.range fun n : Nat => ∑ k : Fin n, g k.val)
def accepts {n : Nat} (d : Input n) : Prop :=
  0 < n ∧ 0 ≤ d.capacity ∧ 0 ≤ d.target ∧ d.target ≤ 1 ∧
  (∀ k, 0 ≤ d.mass k) ∧ (∀ n : Nat, (∑ k : Fin n, d.mass k.val) ≤ 1) ∧ series d.mass = 1 ∧
  (∀ n : Nat, (∑ k : Fin n, d.mass k.val*(k.val+1 : Nat)) ≤ d.mean) ∧
  series (fun k => d.mass k*(k+1 : Nat)) = d.mean

def allowed (rule : AllocationRule) (remaining demand amount : ℝ) : Prop :=
  0 ≤ amount ∧ amount ≤ min remaining demand ∧
  match rule with
  | .divisible => True
  | .wholeUnits => ∃ k : Nat, amount = (k : ℝ)

-- Reward distribution is i.i.d., so only remaining route length and remaining
-- capacity affect its continuation. The transport cost still depends on the order.
def continuation {n : Nat} (rule : AllocationRule) (d : Input n) : Nat → ℝ → ℝ
  | 0, _ => 1
  | 1, q => series (fun k => d.mass k * (min q (k+1 : Nat) / (k+1 : Nat)))
  | m+2, q =>
      series (fun k => d.mass k * sSup {v : ℝ | ∃ x : ℝ,
        allowed rule q (k+1 : Nat) x ∧ v = min (x/(k+1 : Nat)) (continuation rule d (m+1) (q-x))})

def travel {n : Nat} (d : Input n) (prev : Node n) : Route n → ℝ
  | [] => d.cost prev none
  | j :: js => d.cost prev (some j) + travel d (some j) js

def model (rule : AllocationRule) (n : Nat) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Plan n
  accepts := accepts
  feasible := fun d x =>
    (∀ r ∈ x, r ≠ [] ∧ r.Nodup ∧ d.target ≤ continuation rule d r.length d.capacity) ∧
    (∀ j : Customer n, (x.filter fun r => j ∈ r).card = 1)
  observe := fun _ x => x
  value := fun d x => ∑ r in x, travel d none r
  sense := .min

theorem divisible_split : allowed .divisible 1 1 (1/2) := by norm_num [allowed]

end
end AllocationVariants
