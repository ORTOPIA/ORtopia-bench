import Lean

/- P0444. Reference lines 9-13,25-45,96-103. Two periods, two
   locations A=false,B=true, one vehicle type, one customer class,
   deterministic demands. Transit time to A is 2, to B is 1.
   At t=1 the given R has one future arrival at B in period 2,
   within the reference state vector [1,3). A conditional plan at this
   R is feasible under the displayed operating rows. Original prior,
   separately tagged constraint, requires a pre-horizon dispatch,
   rejecting the entire initial condition. This distinguishes the
   algebraic reference from physical reachability of its input. -/
namespace Audit444
abbrev Table := Bool → Bool → Nat
abbrev State := Bool → Nat → Nat
def tau (_i j : Bool) : Nat := if j then 1 else 2
def R (j : Bool) (s : Nat) : Nat := if j then (if s = 2 then 1 else 0) else 0
def demand (i j : Bool) : Nat := if i && j then 1 else 0
def zero : Table := fun _ _ => 0
def feasible (t : Nat) (r : State) (d e l : Table) :=
  (∀ i, e i false + l i false + (e i true + l i true) = r i t) ∧
  (∀ i j, l i j ≤ d i j)

-- Exactly ref lines 39-43. Inactive outside-window components of the
-- given initial state have been set to zero in this witness.
def inbound (t : Nat) (r : State) (e l : Table) (j : Bool) (s : Nat) :=
  (if s-t = tau false j then e false j + l false j else 0) +
  (if s-t = tau true j then e true j + l true j else 0) + r j s

def prior (r : State) :=
  ∀ j s, 1 ≤ s → s < 3 → 0 < r j s → ∃ i, s ≤ tau i j

-- First period all zero. Second period serve the one B->B load.
-- Empty cost zero, unit revenue for B->B only.
theorem conditional_plan :
    feasible 1 R zero zero zero ∧
    feasible 2 (inbound 1 R zero zero) demand zero demand ∧
    inbound 2 (inbound 1 R zero zero) zero demand true 3 = 1 ∧
    demand true true = 1 ∧
    (∀ e l, feasible 2 (inbound 1 R zero zero) demand e l → l true true ≤ 1) ∧
    ¬ prior R := by
  refine ⟨⟨?_,fun _ _ => Nat.le_refl _⟩,⟨?_,fun _ _ => Nat.le_refl _⟩,
    rfl,rfl,fun _ _ h => h.2 true true,?_⟩
  · intro i
    cases i <;> rfl
  · intro i
    cases i <;> rfl
  · intro hp
    obtain ⟨i,hi⟩ := hp true 2 (by decide) (by decide) (by decide)
    exact (by decide : ¬ (2:Nat) ≤ 1) hi
end Audit444
#print axioms Audit444.conditional_plan
