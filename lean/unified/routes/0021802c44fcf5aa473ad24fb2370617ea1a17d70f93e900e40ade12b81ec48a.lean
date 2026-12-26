import Proof
open WholeReference PlanGraph
set_option autoImplicit false
namespace Exact44
variable {p : Parameter}

structure Lists (p : Parameter) where
  nx : Nat
  nw : Nat
  ny : Nat
  first : Fin nx → X p → ℝ
  acquire : Fin nw → U p → ℝ
  future : Fin ny → Y p → ℝ

def binary {J : Type} {n : Nat} (t : Fin n → J → ℝ) : Prop :=
  ∀ a j, t a j = 0 ∨ t a j = 1
def atRow {J : Type} {n : Nat} (t : Fin n → J → ℝ) (x : J → Bool) : Prop :=
  ∃ a, ∀ j, (if x j then (1:ℝ) else 0) = t a j
def member {J : Type} {n : Nat} (t : Fin n → J → ℝ) (x : J → Bool) : Prop :=
  ∃ a, ∀ j, x j = true ↔ t a j = 1

theorem rows {J : Type} {n : Nat} (t : Fin n → J → ℝ) (h : binary t) (x : J → Bool) :
    member t x ↔ atRow t x := by
  unfold member atRow
  apply exists_congr
  intro a
  apply forall_congr'
  intro j
  rcases h a j with e | e <;> cases x j <;> simp [e]

def pack (d : Input p) (l : Lists p) : Input p :=
  {d with allowedX := member l.first, allowedW := member l.acquire, allowedY := member l.future}

theorem result (d : Input p) (l : Lists p) (x : Plan p)
    (hm : 0 ≤ d.bigM) (hx : binary l.first) (hw : binary l.acquire)
    (hy : binary l.future) :
    let e := pack d l
    (e.allowedX x.first ↔ atRow l.first x.first) ∧
    (e.allowedW x.acquire ↔ atRow l.acquire x.acquire) ∧
    (∀ k, e.allowedY (x.recourse k) ↔ atRow l.future (x.recourse k)) ∧
    ∀ v, Reachable (model p) e x v ↔ Reachable (submitted p) e x v := by
  exact ⟨rows _ hx _, rows _ hw _, fun k => rows _ hy _,
    fun v => (effective p).2 (pack d l) hm x v⟩
end Exact44
#check Exact44.result
#print axioms Exact44.result
