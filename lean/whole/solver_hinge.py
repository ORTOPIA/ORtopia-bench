"""Lift a positive part to an indicator and project arbitrary feasible lifts.

The interval proof works for any finite Boolean feature vector. Its bounds
use the positive and negative parts of each coefficient independently.
For arc-indexed features, split counts over starts, internal arcs and
terminals so that degree and cut rows can transfer in both directions.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Linarith",
           "Mathlib.Algebra.Order.BigOperators.Group.Finset")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in rows for t in ("Prod.snd", ".excess", ".coefficient", ".score", "max", "min"))
            and all("private def " + t + " " in reference for t in (
                "bit", "origin", "dest", "inside", "count", "incoming", "outgoing"))
            and all(t in reference for t in ("CustomerPair", "x.belongs", "max (x.score", "d.threshold")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private bit count inside incoming outgoing origin dest from WholeReference

private theorem starts {p : GParam} (f : Arc p → Bool) :
    outgoing f none = ∑ i, bit (f (.inl i)) := by
  simp only [outgoing,count,origin,Fintype.sum_sum_type,
    Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
  simp

private theorem stops {p : GParam} (f : Arc p → Bool) (l : D p) :
    incoming f (some (.inr l)) = ∑ i, bit (f (.inr (.inr (i,l)))) := by
  simp only [incoming,count,dest,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
  simp

private theorem enter {p : GParam} (f : Arc p → Bool) (i : I p) :
    incoming f (some (.inl i)) = bit (f (.inl i)) +
      ∑ q : CustomerPair p, if q.val.2 = i then bit (f (.inr (.inl q))) else 0 := by
  simp only [incoming,count,dest,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
  simp

private theorem leaveNode {p : GParam} (f : Arc p → Bool) (i : I p) :
    outgoing f (some (.inl i)) =
      (∑ q : CustomerPair p, if q.val.1 = i then bit (f (.inr (.inl q))) else 0) +
      ∑ l : D p, bit (f (.inr (.inr (i,l)))) := by
  simp only [outgoing,count,origin,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
  simp
  rw [Finset.sum_comm]
  simp

private theorem crossCut {p : GParam} (f : Arc p → Bool) (s : Finset (I p)) :
    count f (fun a => inside s (origin a) ∧ ¬ inside s (dest a)) =
      (∑ q : CustomerPair p, if q.val.1 ∈ s then
        if q.val.2 ∈ s then 0 else bit (f (.inr (.inl q))) else 0) +
      ∑ i ∈ s, ∑ l : D p, bit (f (.inr (.inr (i,l)))) := by
  simp only [count,origin,dest,inside,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
  simp
  apply Finset.sum_congr rfl
  intro q _
  by_cases a : q.val.1 ∈ s <;> by_cases b : q.val.2 ∈ s <;> simp [a,b]

private theorem implies (a b : Bool) : bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [bit]

private theorem install {α : Type} [Fintype α] (a : α → ℝ) (f : α → Bool)
    (b t y : ℝ) (h : y = (∑ i, a i * bit (f i)) + b - t) :
    let z := bit (decide (0 ≤ y))
    max y 0 ≥ y ∧ max y 0 ≤ max (b - t + ∑ i, max (a i) 0) 0 * z ∧
      max y 0 ≤ y + max (-(b - t + ∑ i, min (a i) 0)) 0 * (1-z) := by
  have up : (∑ i, a i * bit (f i)) ≤ ∑ i, max (a i) 0 :=
    Finset.sum_le_sum fun i _ => by cases f i <;> simp [bit]
  have lo : (∑ i, min (a i) 0) ≤ ∑ i, a i * bit (f i) :=
    Finset.sum_le_sum fun i _ => by cases f i <;> simp [bit]
  refine ⟨le_max_left _ _,?_⟩
  by_cases e : 0 ≤ y
  · simp only [bit,decide_eq_true e,ite_true,max_eq_left e,mul_one,sub_self,mul_zero,add_zero]
    exact ⟨le_trans (by linarith only [up,h]) (le_max_left (b - t + ∑ i, max (a i) 0) 0), le_rfl⟩
  · simp only [bit,decide_eq_false e,Bool.false_eq_true,ite_false,max_eq_right (le_of_not_ge e),
      mul_zero,sub_zero,mul_one]
    refine ⟨le_rfl,?_⟩
    linarith only [lo,h,le_max_left (-(b - t + ∑ i, min (a i) 0)) 0]

private theorem extract (y v U L : ℝ) (b : Bool) (nn : 0 ≤ v)
    (h : v ≥ y ∧ v ≤ U * bit b ∧ v ≤ y + L * (1-bit b)) : v = max y 0 := by
  refine le_antisymm ?_ (max_le h.1 nn)
  cases b
  · exact le_max_of_le_right (by simpa [bit] using h.2.1)
  · exact le_max_of_le_left (by simpa [bit] using h.2.2)

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2200000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x h
      refine ⟨(x,fun l t => decide (0 ≤ x.score l t)),?_,rfl,rfl⟩
      dsimp only [gold, WholeReference.model, submitted] at h ⊢
      simp only [starts,stops,enter,leaveNode,crossCut,implies] at h
      simp only [bit,ite_and,ite_not,ge_iff_le] at h ⊢
      obtain ⟨a,b,c,f,g,i,j,k,m⟩ := h
      refine ⟨fun v => (a v).2, fun v => (a v).1, b, fun l => (c l).1, fun l => (c l).2.1,
        fun l => (c l).2.2, fun v l => f l v, fun v l => g l v, i, j,
        fun l t => (k l t).1, fun l t => (k l t).2.2, ?_, m⟩
      intro l t
      rw [(k l t).2.1]
      exact install (d.coefficient t) (x.belongs l) (d.intercept t) d.threshold
        (x.score l t) (k l t).1
    · rintro d _ ⟨x,z⟩ h
      refine ⟨x,?_,rfl,rfl⟩
      dsimp only [gold, WholeReference.model, submitted] at h ⊢
      simp only [starts,stops,enter,leaveNode,crossCut,implies]
      simp only [bit,ite_and,ite_not,ge_iff_le] at h ⊢
      obtain ⟨a,b,c,f,g,i,j,k,m,n,o,q,r,s⟩ := h
      exact ⟨fun v => ⟨b v,a v⟩,c,fun l => ⟨f l,g l,i l⟩,fun l v => j v l,
        fun l v => k v l,m,n,fun l t =>
          ⟨o l t,extract _ _ _ _ (z l t) (q l t) (r l t),q l t⟩,s⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
