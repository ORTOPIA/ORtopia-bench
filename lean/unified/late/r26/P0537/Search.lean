import Mathlib.Data.Finset.Basic

import Mathlib.Order.Bounds.Basic
import Mathlib.Data.List.Nodup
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

noncomputable section
namespace Audit537
open Set
attribute [local instance] Classical.propDecidable
variable {X : Type} {q : ℕ}
def distinct (seen : Set X) : List X → List X
  | [] => []
  | x::xs => if x ∈ seen then distinct seen xs else x::distinct (insert x seen) xs
def firstPositions (seen : Set X) (l : List X) (x : X) :=
  ∃ i : ℕ, l.get? i = some x ∧ x ∉ seen ∧ x ∉ l.take i

theorem first (s : Set X) (l : List X) (x : X) :
    x ∈ distinct s l ↔ firstPositions s l x := by
  induction l generalizing s with
  | nil =>
    constructor
    · simp [distinct]
    · rintro ⟨i,hi,_⟩; simp at hi
  | cons y l ih =>
    by_cases hy : y ∈ s
    · rw [distinct,if_pos hy,ih]
      constructor
      · rintro ⟨i,hg,hn,h⟩
        exact ⟨i+1,hg,hn,by simp [show x ≠ y by rintro rfl; contradiction,h]⟩
      · rintro ⟨i,hg,hn,h⟩
        cases i with
        | zero =>
          have he : y = x := Option.some.inj hg
          exact False.elim (hn (he ▸ hy))
        | succ i => exact ⟨i,hg,hn,fun he => h (List.mem_cons_of_mem _ he)⟩
    · rw [distinct,if_neg hy,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨i,hg,hn,h⟩)
        · exact ⟨0,rfl,hy,by simp⟩
        · simp only [mem_insert_iff,not_or] at hn
          exact ⟨i+1,hg,hn.2,by simp [hn.1,h]⟩
      · rintro ⟨i,hg,hn,h⟩
        cases i with
        | zero => exact Or.inl (Option.some.inj hg).symm
        | succ i =>
          simp only [List.take_succ_cons,List.mem_cons,not_or] at h
          exact Or.inr ⟨i,hg,by simp [h.1,hn],h.2⟩

theorem uniqueRecords (s : Set X) (l : List X) :
    (distinct s l).Nodup ∧ ∀ x, x ∈ distinct s l ↔ x ∈ l ∧ x ∉ s := by
  induction l generalizing s with
  | nil => simp [distinct]
  | cons y l ih =>
    rw [distinct]
    split
    · rename_i h
      refine ⟨(ih s).1,fun x => ?_⟩
      rw [(ih s).2,List.mem_cons]
      by_cases he : x = y <;> simp_all
    · rename_i h
      rw [List.nodup_cons]
      refine ⟨⟨?_,(ih _).1⟩,fun x => ?_⟩
      · simp [(ih _).2]
      · rw [List.mem_cons,(ih _).2,List.mem_cons]
        by_cases he : x = y <;> simp [he,h]

theorem sameBest (l : List X) (f : X → ℝ) (v : ℝ) :
    IsLeast (f '' {x | x ∈ distinct ∅ l}) v ↔ IsLeast (f '' {x | x ∈ l}) v := by
  simp [(uniqueRecords (∅ : Set X) l).2]

theorem charged (f : X → ℝ) (p : Rule X q (H X q)) (n b : ℕ) (l : H X q) :
    (run f p n b l).1.length * q + (run f p n b l).2.1 = l.length*q + b := by
  induction n generalizing b l with
  | zero => rfl
  | succ n ih =>
    rw [run]
    split
    · rfl
    · rename_i h
      cases he : (p l b).1 with
      | none => rfl
      | some x =>
        rw [ih]
        simp only [List.length_append,List.length_singleton,add_mul,one_mul,add_assoc]
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)]
#print axioms first
#print axioms uniqueRecords
#print axioms sameBest
#print axioms charged
end Audit537
end
namespace Audit537
variable {X : Type} {q : ℕ}
abbrev Startup (X : Type) := List (X × ℝ)
def compatible (f : X → ℝ) (r : Startup X) :=
  (r.map Prod.fst).Nodup ∧ ∀ v ∈ r, v.2 = f v.1
def proper {L : Type} (p : Rule X q L) :=
  ∀ l b, b < q → (p l b).1 = none
def enforce {L : Type} (p : Rule X q L) : Rule X q L :=
  fun l b => if b < q then (none,(p l b).2) else p l b

theorem forceStop {L : Type} (p : Rule X q L) : proper (enforce p) := by
  intro l b h; simp [enforce,h]

theorem safeRun (f : X → ℝ) (p : Rule X q (H X q)) (n b : ℕ) (l : H X q) :
    run f (enforce p) n b l = run f p n b l := by
  induction n generalizing b l with
  | zero => by_cases h : b < q <;> simp [run,enforce,h]
  | succ n ih =>
    rw [run,run]
    by_cases h : b < q
    · simp [enforce,h]
    · simp only [if_neg h,show enforce p l b = p l b from if_neg h]
      cases (p l b).1 with
      | none => rfl
      | some x => exact ih _ _

theorem exactStop (f : X → ℝ) (p : Rule X q (H X q)) (hp : proper p)
    (n b : ℕ) (l : H X q) (h : b < (n+1)*q) :
    (p (run f p n b l).1 (run f p n b l).2.1).1 = none := by
  induction n generalizing b l with
  | zero => exact hp l b (by simpa using h)
  | succ n ih =>
    rw [run]
    by_cases hb : b < q
    · simp [hb,hp l b hb]
    · simp only [if_neg hb]
      cases hx : (p l b).1 with
      | none => exact hx
      | some x =>
        apply ih
        rw [Nat.succ_mul (n+1)] at h
        omega

def consistent (f : X → ℝ) (l : H X q) :=
  ∀ t ∈ l, ∀ j : Fin q, t.2 j = f (t.1 j)
theorem trueHistory (f : X → ℝ) (p : Rule X q (H X q)) (n b : ℕ) (l : H X q)
    (h : consistent f l) : consistent f (run f p n b l).1 := by
  induction n generalizing b l with
  | zero => exact h
  | succ n ih =>
    rw [run]
    split
    · exact h
    · cases (p l b).1 with
      | none => exact h
      | some x =>
        apply ih
        intro t ht j
        rcases List.mem_append.mp ht with ht|ht
        · exact h t ht j
        · obtain rfl := List.mem_singleton.mp ht
          rfl

-- Compare executable response maps as functions of the oracle, not just
-- recommendation sets on one realized function. The policy cannot read f.
abbrev Experiment (X : Type) (q : ℕ) (L : Type) := Startup X → Rule X q L
def submitted (B : ℕ) (p : Experiment X q (H X q)) (r : Startup X) (f : X → ℝ) :=
  let a := run f (p r) (B/q) B []
  (pack a.1, a.2.1, a.2.2, f a.2.2)
def reference (B : ℕ) (p : Experiment X q (R X q)) (r : Startup X) (f : X → ℝ) :=
  let a := tracked f (p r) (B/q) B []
  (a.1, a.2.1, a.2.2, f a.2.2)

theorem entireExperiment (B : ℕ) :
    {v | ∃ p : Experiment X q (H X q), (∀ r, proper (p r)) ∧ submitted B p = v} =
    Set.range (fun p : Experiment X q (R X q) => reference B p) := by
  ext v
  constructor
  · rintro ⟨p,_,rfl⟩
    refine ⟨fun r => encode (p r),?_⟩
    funext r f
    have e := trace f (p r) (B/q) B []
    rw [show pack ([] : H X q) = [] from rfl] at e
    simp only [submitted,reference,e,observe]
  · rintro ⟨p,rfl⟩
    refine ⟨fun r => enforce (decode (p r)),fun r => forceStop _,?_⟩
    funext r f
    have e := trace f (decode (p r)) (B/q) B []
    rw [(bothRules (decode (p r)) (p r)).2,show pack ([] : H X q) = [] from rfl] at e
    simp only [submitted,reference,safeRun,e,observe]

theorem legalOutput (B : ℕ) (hq : 0 < q) (f : X → ℝ) (p : Experiment X q (H X q))
    (hp : ∀ r, proper (p r)) (r : Startup X) (hr : compatible f r) :
    let a := run f (p r) (B/q) B []
    (p r a.1 a.2.1).1 = none ∧ a.1.length * q + a.2.1 = B ∧
      consistent f a.1 ∧ ∀ v ∈ r, v.2 = f v.1 := by
  have h : B < (B/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  exact ⟨exactStop _ _ (hp r) _ _ _ h,by simpa using charged f (p r) (B/q) B [],
    trueHistory _ _ _ _ _ (by simp [consistent]),hr.2⟩
#print axioms forceStop
#print axioms safeRun
#print axioms exactStop
#print axioms trueHistory
#print axioms entireExperiment
#print axioms legalOutput
end Audit537
namespace Audit537
open Set
variable {X : Type} {q : ℕ}
-- Keep a common algorithm for every startup record and every realized function.
-- No access to the hidden function in the choice of recommendation.
def attainable26 (B : ℕ) (q : ℕ) (f : X → ℝ) (r : Startup X) :=
  {a : X × ℝ | ∃ p : Experiment X q (H X q), (∀ h, proper (p h)) ∧
    (submitted B p r f).2.2 = a}
theorem graph26 (B q : ℕ) (f : X → ℝ) (r : Startup X) :
    attainable26 B q f r = range (fun x => (x, f x)) := by
  ext a
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨(run f (p r) (B/q) B []).2.2,rfl⟩
  · rintro ⟨x,rfl⟩
    let p : Experiment X q (H X q) := fun _ _ _ => (none,x)
    refine ⟨p,fun _ _ _ _ => rfl,?_⟩
    simp only [submitted]
    cases B/q with
    | zero => rfl
    | succ n => by_cases hb : B < q <;> simp [run,p,hb]

-- Compare attainable true values with and without the expensive evaluation
-- protocol. This is pointwise in f; it does not promise an oracle finding argmin.
theorem outer26 (B q : ℕ) (f : X → ℝ) (r : Startup X) (v : ℝ) :
    IsLeast (Prod.snd '' attainable26 B q f r) v ↔
    ∃ x, f x = v ∧ ∀ y, f x ≤ f y := by
  rw [graph26]
  constructor
  · rintro ⟨⟨_,⟨x,rfl⟩,rfl⟩,h⟩
    exact ⟨x,rfl,fun y => h ⟨_,⟨y,rfl⟩,rfl⟩⟩
  · rintro ⟨x,rfl,h⟩
    refine ⟨⟨_,⟨x,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact h y

-- The recorded distinct points are precisely the conditioning constraints for
-- every oracle. Redundant observations do not create an extra restriction.
theorem observations26 [DecidableEq X] (f g : X → ℝ) (ys : List X) :
    (∀ x ∈ ys, f x = g x) ↔ ∀ x ∈ ys.toFinset, f x = g x := by
  classical
  simp
#print axioms graph26
#print axioms outer26
#print axioms observations26
end Audit537
