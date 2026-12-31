"""Lift rooted scenario trees to one probability variable per node.

An edge strictly lowers the index when followed backwards. After as
many steps as there are non-root nodes, the recursion has stabilized.
Show that sibling normalization bounds every factor and the recurrence
uniquely fixes the weights. Equal paths have the same terminal node.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in ("private def mass ", "private def bit ", "d.parent",
                                            "d.conditionalProb", "d.expansion", "p.descendants"))
            and all(t in compiled.get("feasible", "") for t in
                    (".parent", ".conditionalProb", "List", ".inventory", ".capacity",
                     ".production", ".shipment", ".activated", "Prod.snd")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private mass bit from WholeReference

namespace TreeWeights
variable {p : GParam} (d : GInput p)
private theorem edge (hd : (gold p).accepts d) (i j : N p) (e : d.parent i = some j) :
    j.val < i.val ∧ 0 ≤ d.conditionalProb i := by
  have hi : i ≠ 0 := fun h => by subst i; rw [hd.1] at e; contradiction
  obtain ⟨k,ek,hk⟩ := hd.2.1 i hi
  exact (Option.some.inj (ek.symm.trans e)) ▸ hk

private theorem prob (hd : (gold p).accepts d) (i j : N p) (e : d.parent i = some j) :
    d.conditionalProb i ≤ 1 := by
  have h := Finset.single_le_sum (f:=fun a => if d.parent a = some j then d.conditionalProb a else 0)
    (by
      intro a _
      dsimp only
      split
      · next ha => exact (edge d hd a j ha).2
      · exact le_rfl)
    (Finset.mem_univ i)
  dsimp only at h
  rw [hd.2.2 j ⟨i,e⟩,if_pos e] at h
  exact h

private theorem bounded (hd : (gold p).accepts d) (n : Nat) (i : N p) :
    0 ≤ mass d n i ∧ mass d n i ≤ 1 := by
  induction n generalizing i with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    cases e : d.parent i with
    | none => simp
    | some j =>
      exact ⟨mul_nonneg (edge d hd i j e).2 (ih j).1,
        mul_le_one (prob d hd i j e) (ih j).1 (ih j).2⟩

private theorem stable (hd : (gold p).accepts d) (n : Nat) (i : N p) (hi : i.val ≤ n) :
    mass d n i = mass d (n+1) i := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    simp [h,mass,hd.1]
  | succ n ih =>
    conv => lhs; rw [mass]
    conv => rhs; rw [mass]
    cases e : d.parent i with
    | none => rfl
    | some j =>
      have := (edge d hd i j e).1
      exact congrArg (d.conditionalProb i * ·) (ih j (by omega))

private def Law (w : N p → ℝ) :=
  ∀ i, w i ≥ 0 ∧ w i ≤ 1 ∧ (d.parent i = none → w i = 1) ∧
    ∀ j, d.parent i = some j → w i = w j * d.conditionalProb i

private theorem law (hd : (gold p).accepts d) : Law d (mass d p.descendants) := by
  intro i
  refine ⟨(bounded d hd _ i).1,(bounded d hd _ i).2,?_,?_⟩
  · intro e
    rw [stable d hd p.descendants i (Nat.le_of_lt_succ i.isLt),mass,e]
    rfl
  · intro j e
    rw [stable d hd p.descendants i (Nat.le_of_lt_succ i.isLt),mass,e,mul_comm]
    rfl

private theorem unique (hd : (gold p).accepts d) (w : N p → ℝ) (hw : Law d w) :
    w = mass d p.descendants := by
  have eq (n : Nat) (i : N p) (hi : i.val ≤ n) : w i = mass d n i := by
    induction n generalizing i with
    | zero =>
      have h : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst i
      exact (hw 0).2.2.1 hd.1
    | succ n ih =>
      rw [mass]
      cases e : d.parent i with
      | none => exact (hw i).2.2.1 e
      | some j =>
        have := (edge d hd i j e).1
        rw [(hw i).2.2.2 j e, ih j (by omega), mul_comm]
        rfl
  exact funext fun i => eq _ i (Nat.le_of_lt_succ i.isLt)
private theorem single (g : L p → Bool) :
    ((∑ l, if g l then (1:Nat) else 0) ≤ 1) ↔ (∑ l, bit (g l)) ≤ 1 := by
  rw [← Nat.cast_le (α:=ℝ)]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit]
private theorem monotoneBit (a b : Bool) : (a = true → b = true) ↔ bit a ≤ bit b := by
  cases a <;> cases b <;> norm_num [bit]
private theorem endpoint (l : N p → List (N p))
    (h : ∀ i, (d.parent i = none → l i = [i]) ∧ ∀ a, d.parent i = some a → l i = l a ++ [i]) :
    Function.Injective l := by
  have last (i : N p) : (l i).reverse.head? = some i := by
    cases e : d.parent i with
    | none => simp [(h i).1 e]
    | some a => rw [(h i).2 a e]; simp
  intro i j e
  apply Option.some.inj
  rw [← last i,e,last j]
end TreeWeights
open TreeWeights

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2200000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p) (w : N p → ℝ),
        (submitted p).feasible d (x,w) ↔ Law d w ∧ (gold p).feasible d x)
        (cost : ∀ d (x : GPlan p),
          (submitted p).value d (x,mass d p.descendants) = (gold p).value d x) =>
        ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [submitted,gold,WholeReference.model,bit]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
           (f:=fun a j => d.freight i a j * x.shipment i a j)]
      simp only [mul_comm]
    case rows =>
      intro d x w
      dsimp only [gold,WholeReference.model,submitted]
      constructor
      · rintro ⟨m,pos,_,_,inv,cap,inv',cap',prod,dem,oneMode,mono⟩
        refine ⟨m,fun n i => ⟨dem n i,((pos n).2 i).1⟩,?_,
          fun n i j => ((pos n).2 i).2 j,fun n => (single (x.activated n)).mp (oneMode n),
          fun n a l e => (monotoneBit _ _).mp (mono n a e l)⟩
        intro n j
        refine ⟨?_,prod n j,?_,((pos n).1 j).2.1,((pos n).1 j).2.2,((pos n).1 j).1⟩
        · cases e : d.parent n with
          | none => rw [inv n e j]; simp only [Option.elim]; ring
          | some a => rw [inv' n a e j]; simp only [Option.elim]; ring
        · cases e : d.parent n with
          | none => exact cap n e j
          | some a => exact cap' n a e j
      · rintro ⟨m,dem,r,ship,oneMode,mono⟩
        refine ⟨m,fun n => ⟨fun j => ⟨(r n j).2.2.2.2.2,(r n j).2.2.2.1,(r n j).2.2.2.2.1⟩,
            fun i => ⟨(dem n i).2,ship n i⟩⟩,?_,?_,?_,?_,?_,?_,
            fun n j => (r n j).2.1,fun n i => (dem n i).1,
            fun n => (single (x.activated n)).mpr (oneMode n),
            fun n a e l => (monotoneBit _ _).mpr (mono n a l e)⟩
        · intro n l
          cases x.activated n l <;> simp
        · intro f hf n a e
          have h := endpoint d f hf e
          subst n
          exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        · intro n e j
          rw [(r n j).1,e]
          simp only [Option.elim]
          ring
        · intro n e j
          rw [(r n j).2.2.1,e]
          rfl
        · intro n a e j
          rw [(r n j).1,e]
          simp only [Option.elim]
          ring
        · intro n a e j
          rw [(r n j).2.2.1,e]
          rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x h
      exact ⟨(x,mass d p.descendants),(rows d x _).mpr ⟨law d hd,h⟩,rfl,cost d x⟩
    · rintro d hd ⟨x,w⟩ h
      obtain ⟨hw,g⟩ := (rows d x w).mp h
      rw [unique d hd w hw]
      exact ⟨x,g,rfl,(cost d x).symm⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
