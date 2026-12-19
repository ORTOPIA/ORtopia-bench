import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
structure Parameter where
  lines : Nat
  visits : Fin lines → Nat
  scenarios : Nat
  periods : Nat
  slots : Fin lines → Nat
abbrev Line (p : Parameter) := Fin p.lines
abbrev Visit {p : Parameter} (l : Line p) := Fin (p.visits l)
abbrev Train {p : Parameter} (l : Line p) := Fin (p.slots l)
abbrev Sc (p : Parameter) := Fin p.scenarios
abbrev Tick (p : Parameter) := Fin p.periods

structure Input (p : Parameter) where
  prob : Sc p → ℝ
  offset : (l : Line p) → Visit l → Nat
  dwell : (l : Line p) → Visit l → Nat
  lowCount : Line p → Nat
  highCount : Line p → Nat
  lowGap : Line p → Nat
  highGap : Line p → Nat
  cap : Line p → Nat
  cost : Line p → ℝ
  arrival : Sc p → (l : Line p) → Visit l → Tick p → Nat
  alightFraction : Sc p → (l : Line p) → Visit l → ℝ
  walk : (l : Line p) → Visit l → (m : Line p) → Visit m → Option Nat
  fraction : (l : Line p) → Visit l → (m : Line p) → Visit m → ℝ
  step : ℝ
  terminalWeight : ℝ
  passengerWeight : ℝ

structure Plan (p : Parameter) where
  count : Line p → Nat
  depart : (l : Line p) → Train l → Nat
  board : Sc p → (l : Line p) → Train l → Visit l → Nat
  alight : Sc p → (l : Line p) → Train l → Visit l → Nat
  load : Sc p → (l : Line p) → Train l → Visit l → Nat
abbrev Value (_ : Parameter) := ℝ

def boardAt {p : Parameter} (d : Input p) (x : Plan p) (l : Line p) (k : Train l) (i : Visit l) : Int :=
  (x.depart l k : Int) + d.offset l i

def transferQty {p : Parameter} (d : Input p) (x : Plan p) (s : Sc p)
    (l : Line p) (i : Visit l) (m : Line p) (j : Visit m) (k : Train l) : Nat :=
  ⌊d.fraction l i m j * x.alight s l k i⌋₊

-- All arrivals at the epoch are available to board. The final argument
-- determines whether boarding at precisely that epoch is already deducted.
def queue {p : Parameter} (d : Input p) (x : Plan p) (s : Sc p)
    (m : Line p) (j : Visit m) (t : Int) (afterBoard : Bool) : Int :=
  (∑ u : Tick p, if (u.val + 1 + d.offset m j : Nat) ≤ t then (d.arrival s m j u : Int) else 0) +
  (∑ l, ∑ i : Visit l, ∑ k : Train l, match d.walk l i m j with
    | none => 0
    | some f => if k.val < x.count l ∧ boardAt d x l k i - d.dwell l i + f ≤ t
                then (transferQty d x s l i m j k : Int) else 0) -
  (∑ k : Train m, if k.val < x.count m ∧
     (boardAt d x m k j < t ∨ afterBoard = true ∧ boardAt d x m k j = t)
     then (x.board s m k j : Int) else 0)

def finalQueue {p : Parameter} (d : Input p) (x : Plan p) (s : Sc p) (m : Line p) (j : Visit m) : Int :=
  (∑ u, (d.arrival s m j u : Int)) +
  (∑ l, ∑ i : Visit l, ∑ k : Train l,
    if k.val < x.count l ∧ (d.walk l i m j).isSome then (transferQty d x s l i m j k : Int) else 0) -
  (∑ k : Train m, (x.board s m k j : Int))

def valid {p : Parameter} (d : Input p) : Prop :=
  0 < p.periods ∧ 0 < d.step ∧ (∀ s, 0 ≤ d.prob s) ∧ ∑ s, d.prob s = 1 ∧
  (∀ l, 0 < p.visits l ∧ d.lowCount l ≤ d.highCount l ∧ d.highCount l ≤ p.slots l ∧
    0 < d.lowGap l ∧ d.lowGap l ≤ d.highGap l) ∧
  (∀ s l i, 0 ≤ d.alightFraction s l i ∧ d.alightFraction s l i ≤ 1 ∧
    (i.val + 1 = p.visits l → d.alightFraction s l i = 1 ∧ ∀ t, d.arrival s l i t = 0)) ∧
  (∀ l i m j, 0 ≤ d.fraction l i m j ∧ d.fraction l i m j ≤ 1 ∧
    (d.walk l i m j = none → d.fraction l i m j = 0)) ∧
  ∀ l i, (∑ m, ∑ j : Visit m, d.fraction l i m j) ≤ 1

def timetable {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ l, d.lowCount l ≤ x.count l ∧ x.count l ≤ d.highCount l) ∧
  ∀ l (k : Train l), if k.val < x.count l then
    1 ≤ x.depart l k ∧ x.depart l k ≤ p.periods ∧
    (k.val = 0 → d.lowGap l ≤ x.depart l k ∧ x.depart l k ≤ d.highGap l) ∧
    ∀ h : Train l, h.val + 1 = k.val →
      x.depart l h + d.lowGap l ≤ x.depart l k ∧ x.depart l k ≤ x.depart l h + d.highGap l
    else x.depart l k = 0

def passengerFlow {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ s l (k : Train l) (i : Visit l),
    if k.val < x.count l then
      let incoming := ∑ j : Visit l, if j.val + 1 = i.val then x.load s l k j else 0
      x.alight s l k i = ⌈d.alightFraction s l i * incoming⌉₊ ∧
      x.alight s l k i ≤ incoming ∧ x.load s l k i + x.alight s l k i = incoming + x.board s l k i ∧
      x.load s l k i ≤ d.cap l ∧ (i.val + 1 = p.visits l → x.load s l k i = 0) ∧
      (x.board s l k i : Int) ≤ queue d x s l i (boardAt d x l k i) false
    else x.board s l k i = 0 ∧ x.alight s l k i = 0 ∧ x.load s l k i = 0) ∧
  ∀ s l i t, 0 ≤ queue d x s l i t true

def waiting {p : Parameter} (d : Input p) (x : Plan p) (s : Sc p) : ℝ :=
  (d.step / 2) * (∑ l, ∑ i : Visit l, ∑ t, (d.arrival s l i t : ℝ)) +
  d.step * (∑ l, ∑ i : Visit l, ∑ t : Tick p,
    if t.val + 1 < p.periods then (queue d x s l i (t.val + 1 + d.offset l i : Nat) true : ℝ) else 0) +
  d.terminalWeight * (∑ l, ∑ i : Visit l, (finalQueue d x s l i : ℝ))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := valid
  feasible := fun d x => timetable d x ∧ passengerFlow d x
  observe := fun _ x => x
  value := fun d x => (∑ l, d.cost l * x.count l) + d.passengerWeight * ∑ s, d.prob s * waiting d x s
  sense := .min
end
end WholeReference
