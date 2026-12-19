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
  duration : S p → K p → N p → Nat
  normal : N p → Nat
  waitRate : K p → ℝ
  leisureRate : K p → ℝ
  idleRate : N p → ℝ
  usableRate : N p → ℝ
  overtimeRate : N p → ℝ
structure Plan (p : Parameter) where
  appointment : K p → N p → ℝ
  ready : S p → K p → N p → ℝ
  available : S p → K p → N p → ℝ
  start : S p → K p → N p → ℝ
  finish : S p → N p → ℝ
  patientBranch : S p → K p → Fin p.followingStations → Bool
  doctorBranch : S p → Fin p.followingPatients → N p → Bool
  wait : S p → K p → ℝ
  leisure : S p → K p → ℝ
  idle : S p → N p → ℝ
  usable : S p → N p → ℝ
  overtime : S p → N p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def maxVal {n : Nat} (f : Fin n → Nat) : Nat :=
  Classical.epsilon (fun m : Nat => (∃ i, m = f i) ∧ ∀ i, f i ≤ m)
private def bigM {p : Parameter} (d : Input p) : ℝ :=
  (max 1 (maxVal d.normal + maxVal (fun s => ∑ k, ∑ n, d.duration s k n)) : Nat)
private def branch (u a b m : ℝ) (choice : Bool) : Prop :=
  let z : ℝ := if choice then 1 else 0
  a ≤ u ∧ b ≤ u ∧ u ≤ a + m*(1-z) ∧ u ≤ b + m*z
private def completed {p : Parameter} (d : Input p) (x : Plan p) (s : S p) (k : K p) (n : N p) : ℝ :=
  x.start s k n + d.duration s k n

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.scenarios ∧
    (∀ k, 0 ≤ d.leisureRate k ∧ d.leisureRate k ≤ d.waitRate k) ∧
    (∀ n, 0 ≤ d.usableRate n ∧ d.usableRate n ≤ d.idleRate n ∧ 0 ≤ d.overtimeRate n)
  feasible := fun d x =>
    x.appointment 0 0 = 0 ∧ (∀ k n, 0 ≤ x.appointment k n ∧ x.appointment k n ≤ d.normal n) ∧
    (∀ (i : Fin p.followingPatients) n, x.appointment i.castSucc n ≤ x.appointment i.succ n) ∧
    (∀ k (j : Fin p.followingStations), x.appointment k j.castSucc ≤ x.appointment k j.succ) ∧
    (∀ s k n, x.ready s k n ≤ x.start s k n ∧ x.available s k n ≤ x.start s k n ∧
      0 ≤ x.start s k n ∧ 0 ≤ x.ready s k n ∧ 0 ≤ x.available s k n) ∧
    (∀ s k, x.ready s k 0 = x.appointment k 0) ∧ (∀ s n, x.available s 0 n = x.appointment 0 n) ∧
    (∀ s k (j : Fin p.followingStations), branch (x.ready s k j.succ) (x.appointment k j.succ)
      (completed d x s k j.castSucc) (bigM d) (x.patientBranch s k j)) ∧
    (∀ s (i : Fin p.followingPatients) n, branch (x.available s i.succ n) (x.appointment i.succ n)
      (completed d x s i.castSucc n) (bigM d) (x.doctorBranch s i n)) ∧
    (∀ s n, (d.normal n : ℝ) ≤ x.finish s n ∧ completed d x s (Fin.last _) n ≤ x.finish s n ∧ 0 ≤ x.finish s n) ∧
    (∀ s k, x.wait s k = (∑ n, (x.start s k n - x.ready s k n)) ∧
      x.leisure s k = (∑ j : Fin p.followingStations, (x.ready s k j.succ - completed d x s k j.castSucc)) ∧
      0 ≤ x.wait s k ∧ 0 ≤ x.leisure s k) ∧
    (∀ s n, x.idle s n = (∑ k, (x.start s k n - x.available s k n)) ∧
      x.usable s n = (∑ i : Fin p.followingPatients, (x.available s i.succ n - completed d x s i.castSucc n)) ∧
      x.overtime s n = x.finish s n - d.normal n ∧ 0 ≤ x.idle s n ∧ 0 ≤ x.usable s n ∧ 0 ≤ x.overtime s n)
  observe := fun _ x => x
  value := fun d x => (∑ s, ((∑ k, (d.waitRate k*x.wait s k + d.leisureRate k*x.leisure s k)) +
    ∑ n, (d.idleRate n*x.idle s n + d.usableRate n*x.usable s n + d.overtimeRate n*x.overtime s n))) / p.scenarios
  sense := .min
end
end WholeReference
