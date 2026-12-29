import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  followingPatients : Nat
  followingStations : Nat
  scenarios : Nat
abbrev K (p : Parameter) := Fin (p.followingPatients + 1)
abbrev N (p : Parameter) := Fin (p.followingStations + 1)
abbrev S (p : Parameter) := Fin p.scenarios
structure Input (p : Parameter) where
  duration : S p → K p → N p → ℝ
  normal : N p → ℝ
  waitRate : K p → ℝ
  leisureRate : K p → ℝ
  idleRate : N p → ℝ
  usableRate : N p → ℝ
  overtimeRate : N p → ℝ
structure Plan (p : Parameter) where
  appointment : K p → N p → ℝ
abbrev Value (_ : Parameter) := ℝ

variable {p : Parameter}
private def prev {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Each step visits a predecessor with one smaller index sum. At the first
patient and first station there is no predecessor. -/
def startAt (d : Input p) (x : Plan p) (s : S p) (k : K p) (n : N p) : ℝ :=
  let a := x.appointment k n
  let r := if n.val = 0 then a else
    max a (startAt d x s k (prev n) + d.duration s k (prev n))
  let v := if k.val = 0 then a else
    max a (startAt d x s (prev k) n + d.duration s (prev k) n)
  max r v
termination_by k.val + n.val
decreasing_by
  all_goals
    simp_wf
    simp [prev, Fin.lt_def]
    omega

def completed (d : Input p) (x : Plan p) (s : S p) (k : K p) (n : N p) :=
  startAt d x s k n + d.duration s k n

def scenarioCost (d : Input p) (x : Plan p) (s : S p) : ℝ :=
  let c := completed d x s
  let visits := ∑ k, ∑ n,
    let a := x.appointment k n
    let t := startAt d x s k n
    let incoming := if n.val = 0 then a else c k (prev n)
    let free := if k.val = 0 then a else c (prev k) n
    let r := max a incoming
    let v := max a free
    (d.waitRate k * (t - r) + d.leisureRate k * (r - incoming) +
      d.idleRate n * (t - v) + d.usableRate n * (v - free))
  visits + ∑ n, d.overtimeRate n * (max (d.normal n) (c (Fin.last _) n) - d.normal n)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.scenarios ∧
    (∀ s k n, 0 ≤ d.duration s k n) ∧ (∀ n, 0 ≤ d.normal n) ∧
    (∀ k, 0 ≤ d.leisureRate k ∧ d.leisureRate k ≤ d.waitRate k) ∧
    (∀ n, 0 ≤ d.usableRate n ∧ d.usableRate n ≤ d.idleRate n ∧ 0 ≤ d.overtimeRate n)
  feasible := fun d x =>
    x.appointment 0 0 = 0 ∧ (∀ k n, 0 ≤ x.appointment k n ∧ x.appointment k n ≤ d.normal n) ∧
    (∀ (i : Fin p.followingPatients) n, x.appointment i.castSucc n ≤ x.appointment i.succ n) ∧
    (∀ k (j : Fin p.followingStations), x.appointment k j.castSucc ≤ x.appointment k j.succ)
  observe := fun _ x => x
  value := fun d x => (∑ s, scenarioCost d x s) / p.scenarios
  sense := .min
end
end WholeReference
