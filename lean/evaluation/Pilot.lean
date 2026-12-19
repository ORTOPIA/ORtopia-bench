import ModelJudge

namespace Pilot

structure Numbers where
  R : Type
  zero : OfNat R 0
  one : OfNat R 1
  add : Add R
  sub : Sub R
  mul : Mul R
  le : LE R
  lt : LT R

attribute [instance] Numbers.zero Numbers.one Numbers.add Numbers.sub Numbers.mul Numbers.le Numbers.lt

abbrev integers : Numbers := ⟨Int, inferInstance, inferInstance, inferInstance, inferInstance,
  inferInstance, inferInstance, inferInstance⟩

def sum {R : Type} [OfNat R 0] [Add R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => sum n (fun i => f i.castSucc) + f (Fin.last n)

def binary {R : Type} [OfNat R 0] [OfNat R 1] (v : R) : Prop := v = 0 ∨ v = 1

def natValue {R : Type} [OfNat R 0] [OfNat R 1] [Add R] (v : R) : Prop :=
  ∃ n : Nat, v = sum n (fun _ => (1 : R))

inductive Finding (claim : Prop) where
  | equivalent (proof : claim)
  | different (refutation : ¬ claim)
  | unknown

inductive Status where
  | equivalent | different | unknown
  deriving Repr, DecidableEq

def Finding.status {p : Prop} : Finding p → Status
  | .equivalent _ => .equivalent
  | .different _ => .different
  | .unknown => .unknown

theorem Finding.proved {p : Prop} (f : Finding p) (h : f.status = .equivalent) : p := by
  cases f with
  | equivalent proof => exact proof
  | different _ => cases h
  | unknown => cases h

theorem modelOfPointwise {I X P V : Type} {a b : ModelJudge.Model I P V}
    (mkA : ∀ i, X → a.Raw i) (mkB : ∀ i, X → b.Raw i)
    (ontoA : ∀ i y, ∃ x, mkA i x = y) (ontoB : ∀ i y, ∃ x, mkB i x = y)
    (sense : a.sense = b.sense) (inputs : ∀ d, a.accepts d ↔ b.accepts d)
    (rows : ∀ d x, a.feasible d (mkA d x) ↔ b.feasible d (mkB d x))
    (obs : ∀ d x, a.observe d (mkA d x) = b.observe d (mkB d x))
    (fee : ∀ d x, a.value d (mkA d x) = b.value d (mkB d x)) :
    ModelJudge.Equivalent a b := by
  apply ModelJudge.equivalentOfTransfers sense inputs
  · intro d _ y hy
    obtain ⟨x,rfl⟩ := ontoA d y
    exact ⟨mkB d x,(rows d x).mp hy,(obs d x).symm,(fee d x).symm⟩
  · intro d _ y hy
    obtain ⟨x,rfl⟩ := ontoB d y
    exact ⟨mkA d x,(rows d x).mpr hy,obs d x,fee d x⟩

end Pilot
