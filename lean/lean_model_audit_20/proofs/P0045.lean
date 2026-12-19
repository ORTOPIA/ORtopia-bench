import AuditCore

namespace P0045
open Audit
set_option autoImplicit false
variable {R : Type} [OfNat R 0] [OfNat R 1] [LE R] [Add R] [Mul R] [Div R]

-- Enumeration of each group, without repeats, embeds its own Fin-cardinality
-- into the population. Different groups have independent embeddings.
structure Data (R : Type) (I A G : Nat) where
  size : Fin G → Nat
  member : (g : Fin G) → Fin (size g) → Fin I
  noRepeat : ∀ g u v, member g u = member g v → u = v
  posCompared : ∀ g h : Fin G, g ≠ h → 0 < size g
  gain : Fin I → Fin A → R
  resource : Fin I → Fin A → R
  effect : Fin I → Fin A → R
  low : Fin G → Fin A → R
  high : Fin G → Fin A → R
  lower : Fin G → R
  upper : Fin G → R
  multiple : Fin G → Fin G → Fin A → R
  tolerance : Fin G → Fin G → Fin A → R
  ratio : Fin G → Fin G → R
  slack : Fin G → Fin G → R
  budget : Fin I → R

def scalar : Nat → R
  | 0 => 0
  | n+1 => scalar n + 1

variable {I A G : Nat} (d : Data R I A G)
abbrev Decision (R : Type) (I A : Nat) := Fin I → Fin A → R
variable (x : Decision R I A)

def contact (g : Fin G) (a : Fin A) := total (d.size g) (fun k => x (d.member g k) a)
def resource (g : Fin G) := total (d.size g) (fun k =>
  total A (fun a => d.resource (d.member g k) a * x (d.member g k) a))
def effect (g : Fin G) := total (d.size g) (fun k =>
  total A (fun a => d.effect (d.member g k) a * x (d.member g k) a))
def value := total I (fun i => total A (fun a => d.gain i a * x i a))

-- references/P0045.tex L28–43, in source order. Reciprocals are explicit.
def Reference :=
  (∀ g a, d.low g a ≤ total (d.size g) (fun k => x (d.member g k) a) ∧
    total (d.size g) (fun k => x (d.member g k) a) ≤ d.high g a) ∧
  (∀ g, d.lower g ≤ resource d x g ∧ resource d x g ≤ d.upper g) ∧
  (∀ a g h, g ≠ h → (1 / scalar (d.size g)) * contact d x g a ≤
    d.multiple g h a * ((1 / scalar (d.size h)) * contact d x h a) + d.tolerance g h a) ∧
  (∀ g h, g ≠ h → (1 / scalar (d.size g)) * effect d x g ≤
    d.ratio g h * ((1 / scalar (d.size h)) * effect d x h) + d.slack g h) ∧
  (∀ i, total A (x i) ≤ d.budget i) ∧ (∀ i a, 0 ≤ x i a ∧ x i a ≤ 1)

-- Candidate variables, C1–C5. The C3/C4 averages divide the aggregate.
def Candidate :=
  (∀ i a, 0 ≤ x i a ∧ x i a ≤ 1) ∧
  (∀ g a, d.low g a ≤ contact d x g a ∧ contact d x g a ≤ d.high g a) ∧
  (∀ g, d.lower g ≤ resource d x g ∧ resource d x g ≤ d.upper g) ∧
  (∀ g h a, g ≠ h → contact d x g a / scalar (d.size g) ≤
    d.multiple g h a * (contact d x h a / scalar (d.size h)) + d.tolerance g h a) ∧
  (∀ g h, g ≠ h → effect d x g / scalar (d.size g) ≤
    d.ratio g h * (effect d x h / scalar (d.size h)) + d.slack g h) ∧
  (∀ i, total A (x i) ≤ d.budget i)

-- Standard arithmetic identity of real scalars, not a model-specific axiom.
variable (recip : ∀ a b : R, (1/b)*a = a/b)
theorem feasible_iff : Reference d x ↔ Candidate d x := by
  unfold Reference Candidate
  simp only [recip]
  constructor
  · intro ⟨c,r,p,q,b,z⟩
    exact ⟨z,c,r,fun g h a => p a g h,q,b⟩
  · intro ⟨z,c,r,p,q,b⟩
    exact ⟨c,r,fun a g h => p g h a,q,b,z⟩

-- OBJ and L20–23 use the same nested sums; both maximize.
def MaxAt (F : Decision R I A → Prop) (x : Decision R I A) :=
  F x ∧ ∀ y, F y → value d y ≤ value d x
theorem maximizers_iff : MaxAt d (Reference d) x ↔ MaxAt d (Candidate d) x := by
  simp only [MaxAt, feasible_iff d _ recip]
end P0045
