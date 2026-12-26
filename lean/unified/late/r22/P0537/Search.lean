import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Basic
namespace Audit537
variable {X : Type} {q : ℕ}
-- X is the feasible set, initial observations are fixed before both rules.
abbrev Batch (X : Type) (q : ℕ) := Fin q → X
abbrev H (X : Type) (q : ℕ) := List (Batch X q × Batch ℝ q)
abbrev R (X : Type) (q : ℕ) := List (Batch (X × ℝ) q)
def pack (l : H X q) : R X q := l.map fun b i => (b.1 i,b.2 i)
def unpack (l : R X q) : H X q := l.map fun b => (fun i => (b i).1,fun i => (b i).2)
@[simp] theorem recover (l : H X q) : unpack (pack l) = l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [pack,unpack,List.map_cons] at ih ⊢; rw [ih]
@[simp] theorem restore (l : R X q) : pack (unpack l) = l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [pack,unpack,List.map_cons] at ih ⊢; rw [ih]
abbrev Rule (X : Type) (q : ℕ) (L : Type) := L → ℕ → Option (Batch X q) × X
def encode (p : Rule X q (H X q)) : Rule X q (R X q) := fun r => p (unpack r)
def decode (p : Rule X q (R X q)) : Rule X q (H X q) := fun r => p (pack r)
theorem bothRules (p : Rule X q (H X q)) (s : Rule X q (R X q)) :
    decode (encode p) = p ∧ encode (decode s) = s := by
  constructor <;> funext r <;> simp [decode,encode]
-- Number of full batches is a structural recursion parameter. All q positions
-- are selected before responses, and repetitions are charged separately.
def run (f : X → ℝ) (p : Rule X q (H X q)) : ℕ → ℕ → H X q → H X q × ℕ × X
 | 0, b, l => (l,b,(p l b).2)
 | n+1,b,l =>
   if b < q then (l,b,(p l b).2) else
   match (p l b).1 with
   | none => (l,b,(p l b).2)
   | some x => run f p n (b-q) (l ++ [(x, f ∘ x)])
def tracked (f : X → ℝ) (p : Rule X q (R X q)) : ℕ → ℕ → R X q → R X q × ℕ × X
 | 0,b,r => (r,b,(p r b).2)
 | n+1,b,r =>
   if b < q then (r,b,(p r b).2) else
   match (p r b).1 with
   | none => (r,b,(p r b).2)
   | some x => tracked f p n (b-q) (r ++ [fun i => (x i,f (x i))])
def observe (u : H X q × ℕ × X) := (pack u.1,u.2)
theorem trace (f : X → ℝ) (p : Rule X q (H X q)) (n b : ℕ) (l : H X q) :
    tracked f (encode p) n b (pack l) = observe (run f p n b l) := by
  induction n generalizing b l with
  | zero => simp [run,tracked,observe,encode]
  | succ n ih =>
    rw [tracked,run]
    simp only [encode,recover]
    by_cases hb : b < q
    · simp [hb,observe]
    simp only [if_neg hb]
    cases ha : (p l b).1 with
    | none => rfl
    | some x =>
      have step := ih (b-q) (l ++ [(x, f ∘ x)])
      rw [show pack (l ++ [(x, f ∘ x)]) = pack l ++ [fun i => (x i, f (x i))] by
        simp [pack,Function.comp_def]] at step
      exact step
theorem output (f : X → ℝ) (p : Rule X q (H X q)) (B : ℕ) :
    let a := tracked f (encode p) (B/q) B []
    let b := run f p (B/q) B []
    a.1 = pack b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 ∧ f a.2.2 = f b.2.2 := by
  have h := trace f p (B/q) B []
  rw [show pack ([] : H X q) = [] by rfl] at h
  simp only [h,observe,and_self]
#print axioms bothRules
#print axioms trace
#print axioms output
end Audit537
