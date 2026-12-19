import Pilot

namespace ModelAST
open Pilot

/-- Only the operators in the submission language can occur in the emitted tree.
    Binders carry their finite domain. A leaf is a typed field lookup or literal. -/
inductive Expr (p : Numbers) : Type → Type 1 where
  | leaf {a : Type} : a → Expr p a
  | add : Expr p p.R → Expr p p.R → Expr p p.R
  | sub : Expr p p.R → Expr p p.R → Expr p p.R
  | mul : Expr p p.R → Expr p p.R → Expr p p.R
  | le : Expr p p.R → Expr p p.R → Expr p Prop
  | lt : Expr p p.R → Expr p p.R → Expr p Prop
  | eqv {a : Type} : Expr p a → Expr p a → Expr p Prop
  | binary : Expr p p.R → Expr p Prop
  | natValue : Expr p p.R → Expr p Prop
  | conj : Expr p Prop → Expr p Prop → Expr p Prop
  | impl : Expr p Prop → Expr p Prop → Expr p Prop
  | allN (n : Nat) : (Fin n → Expr p Prop) → Expr p Prop
  | someN (n : Nat) : (Fin n → Expr p Prop) → Expr p Prop
  | sumN (n : Nat) : (Fin n → Expr p p.R) → Expr p p.R
  | branch {a : Type} : Expr p Bool → Expr p Bool → Expr p a → Expr p a → Expr p a

def eval (p : Numbers) {a : Type} : Expr p a → a
  | .leaf v => v
  | .add x y => eval p x + eval p y
  | .sub x y => eval p x - eval p y
  | .mul x y => eval p x * eval p y
  | .le x y => eval p x ≤ eval p y
  | .lt x y => eval p x < eval p y
  | .eqv x y => eval p x = eval p y
  | .binary x => Pilot.binary (eval p x)
  | .natValue x => Pilot.natValue (eval p x)
  | .conj x y => eval p x ∧ eval p y
  | .impl x y => eval p x → eval p y
  | .allN _ f => ∀ i, eval p (f i)
  | .someN _ f => ∃ i, eval p (f i)
  | .sumN n f => sum n (fun i => eval p (f i))
  | .branch l r x y => if eval p l = eval p r then eval p x else eval p y

end ModelAST
