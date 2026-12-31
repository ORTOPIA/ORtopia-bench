"""Recover a Boolean service table from a unit sum of natural flows.

Each nonnegative count is at most one. Transport capacities, rider
penalties and elapsed times through this indicator, using signed
arithmetic for the slack. A finite nonempty deadline family has an
attained supremum, so its choice-based maximum gives the same bound.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Real.Archimedean",
           "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in ("private def bit ", "private def served ",
                       "private def maxDeadline ", "x.rideTime", "x.active", "x.excessRiders"))
            and all(t in compiled.get("feasible", "") for t in
                    (".excessRiders", ".between", ".deadline", ".carried", "sSup", "Prod.snd")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private served bit maxDeadline from WholeReference

private theorem maximum {p : GParam} (d : GInput p) (hd : (gold p).accepts d) :
    sSup {v : ℝ | ∃ i, v = d.deadline i} = maxDeadline d := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d.deadline
    ⟨⟨0,hd.1⟩, Finset.mem_univ _⟩
  have h : (∃ i, maxDeadline d = d.deadline i) ∧ ∀ i, d.deadline i ≤ maxDeadline d :=
    Classical.epsilon_spec (p:=fun v : ℝ => (∃ i, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v)
      ⟨d.deadline i,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _)⟩
  apply IsGreatest.csSup_eq
  refine ⟨h.1,?_⟩
  rintro _ ⟨j,rfl⟩
  exact h.2 j

private theorem nEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := Nat.cast_inj.symm
private theorem iLe (a b : Int) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := Int.cast_le.symm

private theorem allocate {p : GParam} (x : GPlan p)
    (once : ∀ i, (∑ k, served x k i) = 1) :
    ∃ z : K p → R p → Bool, ∀ k i, bit (z k i) = served x k i := by
  let count := fun k i => (if x.last k i then (1:Nat) else 0) +
    ∑ a : Pair p, if a.val.1 = i then (if x.between k a then (1:Nat) else 0) else 0
  have eq : ∀ k i, (count k i:ℝ) = served x k i := by
    intro k i
    simp only [count,served,bit,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine ⟨fun k i => decide (count k i = 1),?_⟩
  intro k i
  have total : (∑ j, count j i) = 1 := (nEq _ _).mpr (by
    simp only [Nat.cast_sum,eq,once,Nat.cast_one])
  have lim : count k i ≤ 1 := total ▸ Finset.single_le_sum
    (f:=fun j => count j i) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [← eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp lim with h|h <;> simp [bit,h]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2400000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p) z, (gold p).accepts d →
        ((submitted p).feasible d (x,z) ↔ (gold p).feasible d x ∧
          ∀ k i, bit (z k i) = served x k i))
        (cost : ∀ d (x : GPlan p) z, (submitted p).value d (x,z) = (gold p).value d x) =>
        ?_) ?rows ?cost
    case cost =>
      intro d x z
      dsimp only [submitted,gold,WholeReference.model,bit]
      rw [add_assoc]
      congr 1
      · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_add_distrib]
        ring
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases d.priority i <;> simp
    case rows =>
      intro d x z hd
      dsimp only [gold,WholeReference.model,submitted,served,bit]
      simp only [maximum d hd,nEq,ge_iff_le,iLe,Int.cast_sub,Int.cast_mul,Int.cast_ite,
        Int.cast_sum,Int.cast_natCast,Int.cast_zero,Int.cast_one,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,
        Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_and]
      constructor
      · rintro ⟨a,b,once,out,inc,active,cap,riders,clock,start,link,finish,stop,ride,late⟩
        have s : ∀ k i, bit (z k i) = served x k i := by
          intro k i
          exact (out i k).trans (add_comm _ _)
        simp only [served,bit] at s
        simp only [s] at once inc cap riders stop ride
        exact ⟨⟨once,fun k i => (inc i k).symm,active,cap,fun k i => riders i k,
          fun k l => link l k,fun k i => ⟨finish i k,start i k,((clock k).2 i).1,
          ((clock k).2 i).2,(stop k).1 i,ride i k,(a k).2.2 i⟩,
          fun k => ⟨(stop k).2,(clock k).1,(a k).1,(a k).2.1⟩,fun i => ⟨late i,b i⟩⟩,s⟩
      · rintro ⟨⟨once,inc,active,cap,riders,link,clock,stop,ride⟩,s⟩
        simp only [s]
        refine ⟨fun k => ⟨(stop k).2.2.1,(stop k).2.2.2,fun i => (clock k i).2.2.2.2.2.2⟩,
          fun i => (ride i).2,once,fun _ _ => add_comm _ _,fun i k => (inc k i).symm,
          active,cap,fun i k => riders k i,fun k => ⟨(stop k).2.1,fun i =>
          ⟨(clock k i).2.2.1,(clock k i).2.2.2.1⟩⟩,
          fun i k => (clock k i).2.1,fun a k => link k a,fun i k => (clock k i).1,
          fun k => ⟨fun i => (clock k i).2.2.2.2.1,(stop k).1⟩,
          fun i k => (clock k i).2.2.2.2.2.1,fun i => (ride i).1⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x h
      obtain ⟨z,hz⟩ := allocate x h.1
      exact ⟨(x,z),(rows d x z hd).mpr ⟨h,hz⟩,rfl,cost d x z⟩
    · rintro d hd ⟨x,z⟩ h
      exact ⟨x,((rows d x z hd).mp h).1,rfl,(cost d x z).symm⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
