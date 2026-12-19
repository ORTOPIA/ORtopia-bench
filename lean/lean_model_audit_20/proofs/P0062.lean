import AuditCore
namespace P0062
open Audit
set_option autoImplicit false
variable {R : Type} [OfNat R 0] [OfNat R 1] [LE R] [Add R] [Mul R] [Sub R]

-- A zero-based prefix, including periods 0,...,n-1.
def ps (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => ps f n + f n

-- Only universally valid arithmetic identities of the real numbers are needed.
structure Laws (R : Type) [OfNat R 0] [Add R] [Sub R] : Prop where
  addZero : ∀ a : R, a + 0 = a
  zeroSubZero : (0:R)-0=0
  assoc : ∀ a b c : R, (a+b)+c=a+(b+c)
  subAssoc : ∀ a b c : R, (a+b)-c=a+(b-c)
  difference : ∀ a b c d : R, (a-b)+(c-d)=(a+c)-(b+d)

structure Data (R : Type) where
  horizon : Nat
  revenue : Nat → R
  fee : Nat → R
  minP : R
  maxP : R
  minG : R
  maxG : R
  low : R
  high : R
  α : R
  β : R
  target : Option R
structure Decision (R : Type) where
  p : Nat → R
  g : Nat → R
  energy : Nat → R
  u : Nat → Bool
  v : Nat → Bool

variable (d : Data R) (x : Decision R)
def Boxes := ∀ t, t < d.horizon →
  d.minP * bit (x.u t) ≤ x.p t ∧ x.p t ≤ d.maxP * bit (x.u t) ∧
  d.minG * bit (x.v t) ≤ x.g t ∧ x.g t ≤ d.maxG * bit (x.v t)
def Modes := ∀ t, t < d.horizon → (bit (x.u t) : R) + bit (x.v t) ≤ 1
def Nonneg := ∀ t, t < d.horizon → (0:R) ≤ x.p t ∧ (0:R) ≤ x.g t
def Initial := d.low ≤ x.energy 0 ∧ x.energy 0 ≤ d.high
def Dynamics := ∀ t, t < d.horizon →
  x.energy (t+1) = (x.energy t + d.α*x.p t) - d.β*x.g t
def RunBounds := ∀ t, t < d.horizon →
  x.energy t + d.α*x.p t ≤ d.high ∧ d.low ≤ x.energy t - d.β*x.g t
def delta (t : Nat) := d.α*x.p t - d.β*x.g t

-- M2--M10 L26–66 and optional M11 L71–74 with its explicit sum.
def Reference := Boxes d x ∧ Modes d x ∧ Dynamics d x ∧ Initial d x ∧
  RunBounds d x ∧ Nonneg d x ∧
  ∀ v, d.target = some v → x.energy 0 + ps (delta d x) d.horizon = v
-- C1--C5 and nonnegative continuous power domains; optional endpoint version.
def Candidate := Nonneg d x ∧ Modes d x ∧ Boxes d x ∧ (Initial d x ∧ Dynamics d x) ∧
  RunBounds d x ∧ ∀ v, d.target = some v → x.energy d.horizon = v

variable (h : Laws R)
theorem telescope (dyn : Dynamics d x) (k : Nat) (hk : k ≤ d.horizon) :
    x.energy k = x.energy 0 + ps (delta d x) k := by
  induction k with
  | zero => exact (h.addZero _).symm
  | succ n ih =>
    have hn : n < d.horizon := hk
    calc
      x.energy (n+1) = (x.energy n + d.α*x.p n) - d.β*x.g n := dyn n hn
      _ = x.energy n + delta d x n := h.subAssoc _ _ _
      _ = (x.energy 0 + ps (delta d x) n) + delta d x n := by rw [ih (Nat.le_of_lt hn)]
      _ = x.energy 0 + ps (delta d x) (n+1) := h.assoc _ _ _

theorem feasible_iff : Reference d x ↔ Candidate d x := by
  constructor
  · intro ⟨b,m,y,i,r,n,t⟩
    exact ⟨n,m,b,⟨i,y⟩,r,fun v hv =>
      (telescope d x h y _ (Nat.le_refl _)).trans (t v hv)⟩
  · intro ⟨n,m,b,⟨i,y⟩,r,t⟩
    exact ⟨b,m,y,i,r,n,fun v hv =>
      (telescope d x h y _ (Nat.le_refl _)).symm.trans (t v hv)⟩

theorem sum_sub (f g : Nat → R) (k : Nat) :
    ps (fun t => f t - g t) k = ps f k - ps g k := by
  induction k with
  | zero => exact h.zeroSubZero.symm
  | succ n ih =>
    change ps (fun t => f t - g t) n + (f n - g n) = (ps f n + f n) - (ps g n + g n)
    rw [ih, h.difference]

def reg := ps (fun t => d.revenue t*x.g t) d.horizon - ps (fun t => d.fee t*x.p t) d.horizon
def cand := ps (fun t => d.revenue t*x.g t-d.fee t*x.p t) d.horizon
theorem objective_eq : cand d x = reg d x := sum_sub h _ _ _
def MaxAt (F : Decision R → Prop) (v : Decision R → R) (z : Decision R) :=
  F z ∧ ∀ y, F y → v y ≤ v z
theorem maximizers_iff :
    MaxAt (Reference d) (reg d) x ↔ MaxAt (Candidate d) (cand d) x := by
  simp only [MaxAt, feasible_iff d _ h, objective_eq d _ h]
end P0062
