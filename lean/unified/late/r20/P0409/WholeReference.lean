import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

abbrev Parameter := Nat -- number of supplied demand periods
abbrev Depot := Fin 2
abbrev Line := Fin 2
abbrev Station := Fin 4
abbrev Direction := Fin 2
abbrev Minute := Fin 481
abbrev Arc := Fin 12
-- 0..3 wait at one station; 4,5 run; 6,7 turn; 8,9 pull out; 10,11 pull in.
-- Station codes: 0=A up, 1=B up, 2=B down, 3=A down; 4,5 are depots.
def origin (a : Arc) : Nat :=
  match a.val with
  | 4 => 0 | 5 => 2 | 6 => 1 | 7 => 3 | 8 => 4 | 9 => 5 | 10 => 3 | 11 => 1 | n => n

def dest (a : Arc) : Nat :=
  match a.val with
  | 4 => 1 | 5 => 3 | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 2 | 10 => 4 | 11 => 5 | n => n

structure Input (p : Parameter) where
  capacity : Depot → Nat
  running : Line → Nat
  turnaround : Nat
  deadhead : Line → Nat
  headwaySeconds : Line → ℝ
  first : Fin p → Nat
  pastLast : Fin p → Nat
  target : Line → Fin p → ℝ
  fleetWeight : ℝ
  timetableWeight : ℝ

def duration {p : Parameter} (d : Input p) (l : Line) (a : Arc) : Nat :=
  if a.val < 4 then 1 else if a.val < 6 then d.running l else if a.val < 8 then d.turnaround else d.deadhead l

def legalArc {p : Parameter} (d : Input p) (l : Line) (a : Arc) (t : Minute) : Prop :=
  t.val + duration d l a ≤ 480 ∧ ((4 ≤ a.val ∧ a.val < 6) ∨ (8 ≤ a.val ∧ a.val < 10) → t.val < 420)

structure Plan (p : Parameter) where
  useArc : Line → Arc → Minute → Bool
  fleet : Depot → Nat
  allocation : Depot → Line → Nat
  errorAmount : Line → Direction → Fin p → ℝ

noncomputable def count {p : Parameter} (x : Plan p) (l : Line) (filter : Arc → Minute → Prop) : Nat := by
  classical exact ∑ a, ∑ t, if filter a t ∧ x.useArc l a t = true then 1 else 0

noncomputable def departed {p : Parameter} (x : Plan p) (k : Depot) (l : Line) (t : Nat) : Nat :=
  count x l (fun a s => a.val = 8+k.val ∧ s.val ≤ t)

noncomputable def returned {p : Parameter} (d : Input p) (x : Plan p) (k : Depot) (l : Line) (t : Nat) : Nat :=
  count x l (fun a s => a.val = 10+k.val ∧ s.val + duration d l a ≤ t)

noncomputable def headway {p : Parameter} (d : Input p) (x : Plan p) (l : Line) (i : Direction) (t : Minute) : Prop :=
  let b := t.val
  -- For integer m, m < b + ceil(seconds / 60) iff 60*m < 60*b + seconds.
  let inside := fun m : Nat => b ≤ m ∧ m < 481 ∧ (60 : ℝ)*m < 60*b + d.headwaySeconds l
  count x l (fun a s => a.val = 4+i.val ∧ inside s.val) ≤ 1 ∧
  count x l (fun a s => a.val = 4+i.val ∧ inside (s.val + duration d l a)) ≤ 1

noncomputable def deviation {p : Parameter} (d : Input p) (x : Plan p) (l : Line) (i : Direction) (k : Fin p) : Prop :=
  let actual : ℝ := count x l (fun a t => a.val = 4+i.val ∧ d.first k ≤ t.val ∧ t.val < d.pastLast k)
  0 ≤ x.errorAmount l i k ∧ (d.target l k : ℝ) - actual ≤ x.errorAmount l i k ∧
    actual - d.target l k ≤ x.errorAmount l i k

noncomputable def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ l a t, x.useArc l a t = true → legalArc d l a t) ∧
  (∀ k, x.fleet k ≤ d.capacity k ∧ (∑ l, x.allocation k l) ≤ x.fleet k) ∧
  (∑ k, x.fleet k) ≤ ∑ k, d.capacity k ∧
  (∀ k l t, t < 480 → departed x k l t ≤ x.allocation k l + returned d x k l t) ∧
  (∀ k l, departed x k l 480 = returned d x k l 480) ∧
  (∀ l (n : Station) (t : Minute),
    count x l (fun a s => origin a = n.val ∧ s = t) =
    count x l (fun a s => dest a = n.val ∧ s.val + duration d l a = t.val)) ∧
  (∀ l i t, headway d x l i t) ∧ (∀ l i k, deviation d x l i k)

abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ l, 0 < d.running l ∧ 0 < d.deadhead l) ∧ 0 < d.turnaround ∧
    (∀ k, d.first k < d.pastLast k) ∧ (∀ l, 0 ≤ d.headwaySeconds l) ∧
    (∀ l k, 0 ≤ d.target l k) ∧ 0 ≤ d.fleetWeight ∧ 0 ≤ d.timetableWeight
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => d.fleetWeight*(∑ k, 50000*(x.fleet k : ℝ)) +
    d.timetableWeight*(∑ l, ∑ k, ∑ i, x.errorAmount l i k)
  sense := .min

end WholeReference
