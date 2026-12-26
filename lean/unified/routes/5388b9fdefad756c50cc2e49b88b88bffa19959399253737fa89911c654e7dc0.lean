import Proof
open OrtopiaDistribution
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
namespace Original6
-- sales follows from the two paid-discount inequalities, even when
-- no discounted bound on the entire physical polyhedron is presupposed.
theorem result (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => ∀ i j, (∀ s, 0 ≤ d.probability i j s) ∧
      (∑ s, d.probability i j s) = 1}
    (submitted p) := by
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · have sale : ∀ i j s, x.discounted i j s ≤ d.discountedBound i j s := by
          intro i j s
          have bounds := (hx.2 i j s).2
          have u := bounds.2.2.1
          have l := bounds.2.2.2
          linarith
        obtain ⟨⟨cap, lvl, dist, rel, inv⟩, mc⟩ := hx
        simp only [submitted, castBit]
        refine ⟨⟨fun i f => (lvl i f).2.1, ?_⟩, ?_, ?_, cap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j s
          have a := (inv i j s).2.2.2
          have c := mc i j s
          exact ⟨a.2.2, a.1, a.2.1, c.1.1, c.2.1⟩
        · exact fun i f => (one (x.level i f)).mpr (lvl i f).1
        · intro i f
          simp_rw [min_comm (d.upper i f _) (d.facilityBound f)]
          exact (lvl i f).2.2
        · exact fun i => (one (x.distribution i)).mpr (dist i)
        · exact fun i f j => (matchAll (x.distribution i j)
            (fun t => x.level i t (d.required i t j))).mp (rel i j) f
        · exact fun i j s => prob _ (hd i j) _ s
        · exact fun i j s => (inv i j s).1
        · exact fun i j s => ⟨(inv i j s).2.1, sale i j s, (inv i j s).2.2.1⟩
        · exact fun i j s => (mc i j s).1.2
        · exact fun i j s => (mc i j s).2.2
      · exact (sub_eq_add_neg _ _).trans (add_comm _ _)
    · intro d _ x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [submitted, castBit] at hx
        obtain ⟨⟨prod, dom⟩, lvl, bound, cap, dist, rel, _, inv, sale, full, disc⟩ := hx
        refine ⟨⟨cap, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro i f
          have b := bound i f
          simp_rw [min_comm (d.upper i f _) (d.facilityBound f)] at b
          exact ⟨(one (x.level i f)).mp (lvl i f), prod i f, b⟩
        · exact fun i => (one (x.distribution i)).mp (dist i)
        · exact fun i j => (matchAll (x.distribution i j)
            (fun t => x.level i t (d.required i t j))).mpr (fun f => rel i f j)
        · intro i j s
          have a := dom i j s
          exact ⟨inv i j s, (sale i j s).1, (sale i j s).2.2, a.2.1, a.2.2.1, a.1⟩
        · intro i j s
          have c := (dom i j s).2.2.2
          exact ⟨⟨c.1, full i j s⟩, ⟨c.2, disc i j s⟩⟩
      · exact ((sub_eq_add_neg _ _).trans (add_comm _ _)).symm
end Original6
#check Original6.result
#print axioms Original6.result
