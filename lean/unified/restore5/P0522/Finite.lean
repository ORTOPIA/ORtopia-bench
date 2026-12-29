import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor
import Mathlib.Algebra.BigOperators.Group.List

/- Independent finite-epoch part of P0522. Bool false,true stand for the two
curves, and independently for the two regular actions. The tree carries no
parameter for a hidden curve. Its two edges are distinguished only by observed
sales; an off node has only the zero-sales edge. -/
namespace TwoCurvePricing
noncomputable section

structure Instance where
  inventory : ℝ
  horizon : ℝ
  cap : ℝ
  lengths : List ℝ
  ordinary : Bool → ℝ
  shutoff : Option ℝ
  A : Bool → ℝ
  B : Bool → ℝ
  benchmark : Bool → ℝ

inductive Tree where
  | stop : Tree
  | regular (a : Bool) (zero positive : Tree)
  | shut (zero : Tree)

def demand (d : Instance) (curve : Bool) (p : ℝ) := max 0 (d.A curve - d.B curve * p)
def batch (d : Instance) (dt : ℝ) : ℝ := 1 + (⌊d.cap * dt⌋₊ : ℝ)
def probability (d : Instance) (curve : Bool) (dt : ℝ) (a : Bool) :=
  demand d curve (d.ordinary a) * dt / batch d dt
def amount (d : Instance) (s dt : ℝ) := min s (batch d dt)
def allowed (d : Instance) : Prop :=
  0 < d.inventory ∧ 0 < d.horizon ∧ 0 < d.cap ∧
  d.lengths ≠ [] ∧ d.lengths.sum = d.horizon ∧
  (∀ dt ∈ d.lengths, 0 < dt) ∧
  (∀ p, d.shutoff = some p → 0 < p) ∧ (∀ a, 0 < d.ordinary a) ∧
  ∀ i, 0 < d.B i ∧ 0 < d.benchmark i ∧
    ∀ dt ∈ d.lengths, ∀ a, 0 ≤ probability d i dt a ∧ probability d i dt a ≤ 1

def valid (d : Instance) : List ℝ → ℝ → Tree → Prop
  | [], _, tree => tree = .stop
  | _ :: _, s, .stop => s ≤ 0
  | _ :: rest, s, .shut z => 0 < s ∧ valid d rest s z
  | dt :: rest, s, .regular _ z pos =>
      0 < s ∧ valid d rest s z ∧ valid d rest (s - amount d s dt) pos

def revenue (d : Instance) (curve : Bool) : List ℝ → ℝ → Tree → ℝ
  | [], _, _ => 0
  | _ :: _, _, .stop => 0
  | _ :: rest, s, .shut z => revenue d curve rest s z
  | dt :: rest, s, .regular a z pos =>
      let rho := probability d curve dt a
      let sold := amount d s dt
      (1 - rho) * revenue d curve rest s z +
        rho * (d.ordinary a * sold + revenue d curve rest (s - sold) pos)

def regret (d : Instance) (tree : Tree) (curve : Bool) : ℝ :=
  1 - revenue d curve d.lengths d.inventory tree / d.benchmark curve
def value (d : Instance) (tree : Tree) : ℝ :=
  max (regret d tree false) (regret d tree true)

def optimum (d : Instance) : ℝ :=
  sInf {v | ∃ tree, valid d d.lengths d.inventory tree ∧ value d tree = v}

def off : List ℝ → Tree
  | [] => .stop
  | _ :: rest => .shut (off rest)

theorem off_valid (d : Instance) (ls : List ℝ) (s : ℝ) (hs : 0 < s) :
    valid d ls s (off ls) := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ⟨hs,ih⟩

theorem off_revenue (d : Instance) (i : Bool) (ls : List ℝ) (s : ℝ) :
    revenue d i ls s (off ls) = 0 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem off_value (d : Instance) : value d (off d.lengths) = 1 := by
  simp [value,regret,off_revenue]

theorem one_step (d : Instance) (i a : Bool) (s dt : ℝ) :
    revenue d i [dt] s (.regular a .stop .stop) =
    probability d i dt a * (d.ordinary a * min s (batch d dt)) := by
  simp [revenue,amount]
#print axioms off_valid
#print axioms off_revenue
#print axioms off_value
#print axioms one_step
end
end TwoCurvePricing
