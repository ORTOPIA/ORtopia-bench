import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
structure Parameter where
  followers : Nat
  horizon : Nat
  features : Nat
  samples : Nat
abbrev Coord (p : Parameter) := Fin (2*(p.followers+1))
abbrev Step (p : Parameter) := Fin p.horizon
abbrev Feature (p : Parameter) := Fin (2*(p.followers+1)+p.features)
abbrev Obs (p : Parameter) := Fin p.samples
abbrev Channel (p : Parameter) := Option (Option (Option (Feature p)))
abbrev State (p : Parameter) := Coord p → ℝ
abbrev Lift (p : Parameter) := Feature p → ℝ
structure Envelope (p : Parameter) where
  center : State p
  count : Nat
  generator : Fin count → State p
structure Input (p : Parameter) where
  measured : State p
  reference : State p
  leadSpeed : ℝ
  commandLimit : ℝ
  encode : State p → Lift p
  physical : Fin (p.samples+1) → State p
  control : Obs p → ℝ
  disturbance : Obs p → ℝ
  attack : Obs p → ℝ
  pinvD : Obs p → Channel p → ℝ
  pinvZ : Obs p → Feature p → ℝ
  liftError : Lift p
  projectionError : State p
  enclose : Set (State p) → Envelope p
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

def commandAt (x : Plan p) (n : Nat) : ℝ := if h : n < p.horizon then x.command ⟨n,h⟩ else 0
def stack (z : Lift p) (u e a : ℝ) : Channel p → ℝ
  | none => a
  | some none => e
  | some (some none) => u
  | some (some (some j)) => z j
def dataD (d : Input p) (j : Channel p) (t : Obs p) :=
  stack (d.encode (d.physical t.castSucc)) (d.control t) (d.disturbance t) (d.attack t) j
def dataZ (d : Input p) (j : Feature p) (t : Obs p) := d.encode (d.physical t.succ) j
-- For full row rank A, AB=I and BA=(BA)^T characterize B=A†.
def rightPinv {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
    (a : J → K → ℝ) (b : K → J → ℝ) : Prop :=
  (∀ i j, ∑ k, a i k * b k j = if i = j then 1 else 0) ∧
  (∀ k l, ∑ j, b k j * a j l = ∑ j, b l j * a j k)
def applyModel {I J K : Type} [Fintype J] [Fintype K]
    (y noise : I → K → ℝ) (pinv : K → J → ℝ) (x : J → ℝ) : I → ℝ :=
  fun i => ∑ j, (∑ k, (y i k - noise i k) * pinv k j) * x j
def reachable (d : Input p) (x : Plan p) : Nat → Set (Lift p)
  | 0 => {d.encode d.measured}
  | n+1 => {z | ∃ prev ∈ reachable d x n, ∃ (e a : ℝ) (noise : Feature p → Obs p → ℝ) (b : Lift p),
      |e-d.leadSpeed| ≤ d.disturbanceRadius ∧ |a| ≤ d.inputErrorRadius ∧
      (∀ i k, |noise i k| ≤ d.liftError i) ∧ (∀ i, |b i| ≤ d.liftError i) ∧
      z = fun i => applyModel (dataZ d) noise d.pinvD (stack prev (commandAt x n) e a) i + b i}
def projected (d : Input p) (x : Plan p) (t : Step p) : Set (State p) :=
  {y | ∃ z ∈ reachable d x (t.val+1), ∃ (noise : Coord p → Obs p → ℝ) (b : State p),
    (∀ i k, |noise i k| ≤ d.projectionError i) ∧ (∀ i, |b i| ≤ d.projectionError i) ∧
    y = fun i => applyModel (fun j k => d.physical k.succ j) noise d.pinvZ z i + b i}
def radius (z : Envelope p) (i : Coord p) := ∑ k, |z.generator k i|
def covers (z : Envelope p) (ys : Set (State p)) :=
  ∀ y ∈ ys, ∃ a : Fin z.count → ℝ, (∀ k, |a k| ≤ 1) ∧
    ∀ i, y i = z.center i + ∑ k, a k * z.generator k i
def tolerance (d : Input p) (i : Coord p) := if i.val%2=0 then d.gapTolerance else d.speedTolerance
def weight (d : Input p) (i : Coord p) := (if i.val%2=0 then d.gapWeight else d.speedWeight)*d.decay^(i.val/2)
def domain (d : Input p) :=
  0 < p.horizon ∧ 0 < p.features ∧ 0 ≤ d.commandLimit ∧
  (∀ x (j : Coord p), d.encode x ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = x j) ∧
  rightPinv (dataD d) d.pinvD ∧ rightPinv (dataZ d) d.pinvZ ∧
  (∀ t, |d.disturbance t| ≤ d.disturbanceRadius ∧ |d.attack t| ≤ d.inputErrorRadius) ∧
  (∀ i, 0 ≤ d.liftError i) ∧ (∀ i, 0 ≤ d.projectionError i) ∧
  0 ≤ d.disturbanceRadius ∧ 0 ≤ d.inputErrorRadius ∧ 0 ≤ d.gapTolerance ∧ 0 ≤ d.speedTolerance ∧
  0 < d.gapWeight ∧ 0 < d.speedWeight ∧ 0 < d.inputWeight ∧ 0 < d.decay ∧ d.decay ≤ 1
def allowed (bound u : ℝ) := -bound ≤ u ∧ u ≤ bound
def checkBox (d : Input p) (x : Plan p) (t : Step p) (i : Coord p) (lo hi : ℝ) :=
  d.reference i-tolerance d i ≤ lo ∧ hi ≤ d.reference i+tolerance d i ∧
    lo ≤ x.state t i ∧ x.state t i ≤ hi
def objective (d : Input p) (x : Plan p) :=
  ∑ t, ((∑ i, weight d i*(x.state t i-d.reference i)^2) + d.inputWeight*(x.command t)^2)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d x => ∀ t, allowed d.commandLimit (x.command t) ∧
    let y := projected d x t
    let b := d.enclose y
    covers b y ∧ ∀ i, checkBox d x t i (b.center i - radius b i) (b.center i + radius b i)
  observe := fun _ x => x
  value := objective
  sense := .min
end
end WholeReference
