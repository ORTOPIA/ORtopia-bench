import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
structure Parameter where
  followers : Nat
  horizon : Nat
abbrev Coord (p : Parameter) := Fin (2*(p.followers+1))
abbrev Step (p : Parameter) := Fin p.horizon
structure Input (p : Parameter) where
  measured : Coord p → ℝ
  referenceGap : ℝ
  featureRadius : ℝ
  disturbanceRadius : ℝ
  inputErrorRadius : ℝ
  gapTolerance : ℝ
  speedTolerance : ℝ
  gapWeight : ℝ
  speedWeight : ℝ
  inputWeight : ℝ
  decay : ℝ
structure Plan (p : Parameter) where
  command : Step p → ℝ
  state : Step p → Coord p → ℝ
abbrev Value (_ : Parameter) := ℝ
variable {p : Parameter}

def measuredWidth (d : Input p) := ∑ i, |d.measured i|
def commandAt (x : Plan p) (n : Nat) : ℝ := if h : n < p.horizon then x.command ⟨n,h⟩ else 0
def commonWidth (d : Input p) (previous command : ℝ) :=
  previous + |command| + d.disturbanceRadius + d.inputErrorRadius + 1
-- The running width is measured before the current action. An auxiliary
-- feature and all physical coordinates except the first feed the next step.
def previousWidth (d : Input p) (x : Plan p) : Nat → ℝ
  | 0 => measuredWidth d
  | n+1 => (d.featureRadius + ((2*(p.followers+1)-1 : Nat) : ℝ)) *
      commonWidth d (previousWidth d x n) (commandAt x n)
def radius (d : Input p) (x : Plan p) (t : Step p) :=
  previousWidth d x (t.val+1) + commonWidth d (previousWidth d x t.val) (x.command t) + 1
def center (x : Plan p) (t : Step p) (i : Coord p) : ℝ := if i.val=0 then 2*x.command t/3 else 0
def target (d : Input p) (i : Coord p) : ℝ := if i.val=0 then d.referenceGap else 0
def tolerance (d : Input p) (i : Coord p) := if i.val%2=0 then d.gapTolerance else d.speedTolerance
def weight (d : Input p) (i : Coord p) := (if i.val%2=0 then d.gapWeight else d.speedWeight)*d.decay^(i.val/2)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.horizon ∧ (d.featureRadius=5 ∨ d.featureRadius=6) ∧
    0 ≤ d.disturbanceRadius ∧ 0 ≤ d.inputErrorRadius ∧ 0 ≤ d.gapTolerance ∧ 0 ≤ d.speedTolerance ∧
    0 < d.gapWeight ∧ 0 < d.speedWeight ∧ 0 < d.inputWeight ∧ 0 < d.decay ∧ d.decay ≤ 1
  feasible := fun d x => ∀ t, (-3 ≤ x.command t ∧ x.command t ≤ 3) ∧
    ∀ i, let low := center x t i - radius d x t
         let high := center x t i + radius d x t
         target d i-tolerance d i ≤ low ∧ high ≤ target d i+tolerance d i ∧
         low ≤ x.state t i ∧ x.state t i ≤ high
  observe := fun _ x => x
  value := fun d x => ∑ t, ((∑ i, weight d i*(x.state t i-target d i)^2) + d.inputWeight*(x.command t)^2)
  sense := .min
end
end WholeReference
