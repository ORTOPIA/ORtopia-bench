namespace MakerDeviation
open WholeReference
open scoped BigOperators
variable {p : GParam}

theorem matrixRule (d : GInput p) (z : Retail p) (j : Store p) (g : Product p) :
    (∑ r, ∑ h, (d.sensitivity j g r h + (if j = r then d.sensitivity j g r h else 0))*z r h) =
      matrix d z j g := by
  unfold matrix
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  by_cases same : j = r
  · simp only [if_pos same, if_pos same.symm, two_mul]
  · simp only [if_neg same, if_neg (Ne.symm same), add_zero, one_mul]

theorem outputSum (y : Plan p) (i : Maker p) (g : Product p) :
    (∑ k, y.production k g) =
    y.production i g + ∑ k, if k=i then 0 else y.production k g := by
  have h : (∑ k, if k=i then y.production i g else (0:ℝ)) = y.production i g := by simp
  calc
    _ = ∑ k, ((if k=i then y.production i g else 0) + (if k=i then 0 else y.production k g)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k=i <;> simp [hk]
    _ = _ := by rw [Finset.sum_add_distrib,h]

theorem sameMarket (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted, gold, WholeReference.model, matrixRule]
  constructor
  · rintro ⟨⟨hp,hbalance,hslack⟩,best⟩
    refine ⟨hp,⟨fun j g => ⟨(hslack j g).2.1,(hslack j g).1,(hslack j g).2.2⟩,hbalance⟩,?_⟩
    rintro i u z w ⟨hu,hz,hw⟩
    let y : Plan p := ⟨fun k => if k=i then u else x.production k,z,w⟩
    have own : y.production i = u := if_pos rfl
    have other : ∀ k, k ≠ i → ∀ g, x.production k g = y.production k g := by
      intro k hk g
      simp only [y,if_neg hk]
    have block : feasibleBlock d y := by
      refine ⟨?_,?_,fun j g => ⟨(hz j g).2.1,(hz j g).1,(hz j g).2.2⟩⟩
      · intro k g
        by_cases hk : k=i
        · rw [hk,own]; exact hu g
        · rw [← other k hk g]; exact hp k g
      · intro g
        rw [outputSum y i g,own]
        refine Eq.trans ?_ (hw g)
        apply congrArg (fun r => u g + r)
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k=i
        · simp only [if_pos hk]
        · simp only [if_neg hk]
    have h := best i y block other
    unfold profit at h
    rw [own] at h
    exact h
  · rintro ⟨hp,⟨hslack,hbalance⟩,best⟩
    refine ⟨⟨hp,hbalance,fun j g => ⟨(hslack j g).2.1,(hslack j g).1,(hslack j g).2.2⟩⟩,?_⟩
    rintro i y ⟨hu,hw,hz⟩ other
    refine best i (y.production i) y.orders y.wholesale ⟨hu i,fun j g => ⟨(hz j g).2.1,(hz j g).1,(hz j g).2.2⟩,?_⟩
    intro g
    refine Eq.trans ?_ (hw g)
    rw [outputSum y i g]
    apply congrArg (fun r => y.production i g + r)
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=i
    · simp only [if_pos hk]
    · simp only [if_neg hk]
      exact other k hk g
end MakerDeviation

theorem effective (p : GParam) (d : GInput p) (x : GPlan p) :
    ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
    (gold p).observe d x = (submitted p).observe d x ∧
    (gold p).value d x = WholeReference.profit d ((submitted p).observe d x) ∧
    (submitted p).value d x = (fun _ => (0:ℝ)) :=
  ⟨MakerDeviation.sameMarket d x,rfl,rfl,rfl⟩

namespace Equilibrium31
open WholeReference
variable {p : GParam}

/-- The equilibrium requirement compares individual unilateral deviations.
    There is no objective ranking distinct equilibria in the coupled MPEC. -/
def joint (d : GInput p) (x : GPlan p) : Prop :=
  feasibleBlock d x ∧
  ∀ i y, feasibleBlock d y →
    (∀ k, k ≠ i → ∀ g, x.production k g = y.production k g) →
    profit d y i ≤ profit d x i

def solves (d : GInput p) (x : GPlan p) : Prop :=
  (submitted p).feasible d x ∧
    ∀ y, (submitted p).feasible d y →
      ∀ i, (submitted p).value d x i ≤ (submitted p).value d y i

/-- Quantify over all solutions, observations and every manufacturer's profit.
    For an unknown formulation the obligation that all its feasible points
    minimize its own objective must be proved again. -/
theorem solutions (p : GParam) :
    (gold p).sense = .max ∧ (submitted p).sense = .min ∧
    ∀ d : GInput p, (gold p).accepts d → ∀ z : GPlan p, ∀ v : GValue p,
      (PlanGraph.Reachable (gold p) d z v ↔
        ∃ x, solves d x ∧ (submitted p).observe d x = z ∧
          profit d ((submitted p).observe d x) = v ∧ joint d z) := by
  refine ⟨rfl, rfl, ?_⟩
  intro d hd z v
  constructor
  · rintro ⟨x, hx, hp, hv⟩
    have he := effective p d x
    change x = z at hp
    subst z
    refine ⟨x, ⟨he.1.mp hx, ?_⟩, he.2.1.symm, he.2.2.1.symm.trans hv, hx⟩
    intro y _ i
    rw [he.2.2.2, (effective p d y).2.2.2]
  · rintro ⟨x, h, hp, hv, _⟩
    have he := effective p d x
    exact ⟨x, he.1.mpr h.1, he.2.1.trans hp, he.2.2.1.trans hv⟩

theorem bestResponses (p : GParam) (d : GInput p) :
    ∀ x : GPlan p, solves d x ↔ joint d ((submitted p).observe d x) := by
  intro x
  constructor
  · intro h
    exact (effective p d x).1.mpr h.1
  · intro h
    refine ⟨(effective p d x).1.mp h, ?_⟩
    intro y _ i
    rw [(effective p d x).2.2.2, (effective p d y).2.2.2]

end Equilibrium31
end
#print axioms effective
#print axioms Equilibrium31.solutions
#print axioms Equilibrium31.bestResponses
