import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

structure Parameter where
  n : Nat
  m : Nat
  d : Nat

abbrev Job (p : Parameter) := Fin p.n
abbrev Limit (p : Parameter) := Fin p.m
abbrev Point (p : Parameter) := Fin (p.d + 2)
abbrev Segment (p : Parameter) := Fin (p.d + 1)

structure Input (p : Parameter) where
  bilinear : Job p → Job p → Bool
  quadratic : Job p → Bool
  breakpoint : Job p → Point p → ℝ
  r0 : Job p → ℝ
  q0 : Job p → Job p → ℝ
  r : Limit p → Job p → ℝ
  q : Limit p → Job p → Job p → ℝ
  rhs : Limit p → ℝ

def active {p : Parameter} (d : Input p) (i : Job p) : Prop :=
  d.quadratic i = true ∨ ∃ j, d.bilinear i j = true ∨ d.bilinear j i = true

def accepts (p : Parameter) (d : Input p) : Prop :=
  0 < p.n ∧ 0 < p.m ∧ 1 ≤ p.d ∧
  (∀ i j, d.bilinear i j = true → i < j) ∧
  (∀ i j, d.q0 i j = d.q0 j i) ∧ (∀ h i j, d.q h i j = d.q h j i) ∧
  ∀ i, active d i → d.breakpoint i 0 = 0 ∧ d.breakpoint i (Fin.last (p.d+1)) = 1 ∧
    ∀ a b, a ≤ b → d.breakpoint i a ≤ d.breakpoint i b

-- Report the job levels, symmetric interaction records, and shared interval
-- choices on the active jobs. Lambda coordinates are private certificates.
structure Plan (p : Parameter) where
  level : Job p → ℝ
  lifted : Job p → Job p → ℝ
  chosen : Job p → Segment p → Bool

structure Raw (p : Parameter) extends Plan p where
  pairWeight : Job p → Job p → Point p → Point p → ℝ
  singleWeight : Job p → Point p → ℝ

noncomputable def flag {p : Parameter} (x : Raw p) (i : Job p) (s : Segment p) : ℝ :=
  if x.chosen i s then 1 else 0

-- At an endpoint just one segment is incident; at an interior breakpoint
-- the two incident segments contribute. Repeated breakpoint values stay distinct indices.
noncomputable def adjacent {p : Parameter} (x : Raw p) (i : Job p) (t : Point p) : ℝ :=
  ∑ s : Segment p, if s.val = t.val ∨ s.val + 1 = t.val then flag x i s else 0

noncomputable def charge {p : Parameter} (r : Job p → ℝ) (q : Job p → Job p → ℝ) (x : Raw p) : ℝ :=
  (∑ i, r i * x.level i) + (∑ i, q i i * x.lifted i i) +
    2 * ∑ i, ∑ j, if i < j then q i j * x.lifted i j else 0

noncomputable def pairRows {p : Parameter} (d : Input p) (x : Raw p) (i j : Job p) : Prop :=
  let w := x.pairWeight i j
  (∀ k l, 0 ≤ w k l) ∧
  x.level i = (∑ k, ∑ l, w k l * d.breakpoint i l) ∧
  x.level j = (∑ k, ∑ l, w k l * d.breakpoint j k) ∧
  x.lifted i j = (∑ k, ∑ l, w k l * d.breakpoint i l * d.breakpoint j k) ∧
  (∑ k, ∑ l, w k l) = 1 ∧
  (∀ l, (∑ k, w k l) ≤ adjacent x i l) ∧ (∀ k, (∑ l, w k l) ≤ adjacent x j k)

noncomputable def squareRows {p : Parameter} (d : Input p) (x : Raw p) (i : Job p) : Prop :=
  let w := x.singleWeight i
  (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
  x.level i = (∑ t, w t * d.breakpoint i t) ∧
  x.level i ^ 2 ≤ x.lifted i i ∧ x.lifted i i ≤ (∑ t, w t * d.breakpoint i t ^ 2) ∧
  (∑ s : Segment p, flag x i s * d.breakpoint i s.castSucc) ≤ x.level i ∧
  x.level i ≤ (∑ s : Segment p, flag x i s * d.breakpoint i s.succ) ∧
  (∀ t, w t ≤ adjacent x i t)

noncomputable def feasible {p : Parameter} (d : Input p) (x : Raw p) : Prop :=
  (∀ i, 0 ≤ x.level i ∧ x.level i ≤ 1) ∧ (∀ i j, x.lifted i j = x.lifted j i) ∧
  (∀ h, charge (d.r h) (d.q h) x ≤ d.rhs h) ∧
  (∀ i j, d.bilinear i j = true → pairRows d x i j) ∧
  (∀ i, d.quadratic i = true → squareRows d x i) ∧
  (∀ i, active d i → (∑ s, flag x i s) = 1) ∧
  (∀ i, ¬ active d i → ∀ s, x.chosen i s = false)

abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := accepts p
  feasible := feasible
  observe := fun _ x => x.toPlan
  value := fun d x => charge d.r0 d.q0 x
  sense := .min

end WholeReference
