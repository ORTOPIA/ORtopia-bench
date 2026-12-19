import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace InitialInventory
-- T = 2, L = 1, h = c = 1. No orders. Each of the three daily demands
-- is independently either zero or one with equal probability.
def step (inventory demand : Nat) : Nat := inventory - demand
def cost (inventory demand : Nat) : Nat := inventory - demand + (demand - inventory)
def charged (initial a b c : Nat) : Nat :=
  let second := step initial a
  cost second b + cost (step second b) c
def total (initial : Nat) : Nat :=
  (([0,1] : List Nat).bind fun a =>
    ([0,1] : List Nat).bind fun b =>
      ([0,1] : List Nat).map fun c => charged initial a b c).foldl Nat.add 0
noncomputable def expected (initial : Nat) : ℝ := (total initial : ℝ) / 8
theorem empty_day_one : expected 0 = 1 := by
  have h : total 0 = 8 := by decide
  norm_num [expected, h]
theorem four_units_day_one : expected 4 = 11/2 := by
  have h : total 4 = 44 := by decide
  norm_num [expected, h]
theorem boundary_changes_objective : expected 0 ≠ expected 4 := by
  rw [empty_day_one, four_units_day_one]
  norm_num
end InitialInventory
