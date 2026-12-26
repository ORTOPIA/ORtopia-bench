-- A completion is allowed by the Brownian model, which optimizes over
-- filtered spaces. Preserve the reported control and the underlying space.
theorem operator36 (p : GParam) (d : GInput p)
    (ha : (_root_.WholeReference.model p).accepts d)
    (h : RegularVersion.Laws d) (pick : p.Space → p.Space)
    (hp : ∀ s, Completion d s (pick s)) :
    ∀ plan value, PlanGraph.Reachable (_root_.WholeReference.model p) d plan value ↔
      ∃ y, PlanGraph.Reachable (_root_.submitted p) d y value ∧
        RegularVersion.canon d pick y = plan := by
  intro plan value
  constructor
  · rintro ⟨x, hx, ob, val⟩
    refine ⟨x, ⟨x, RegularVersion.forward d ha h x hx, observed32 p d x,
      (RegularVersion.plainValue d h x).symm.trans val⟩, ?_⟩
    exact (RegularVersion.fixed pick hx).trans ob
  · rintro ⟨y, ⟨x, hx, ob, val⟩, eq⟩
    rw [observed32] at ob
    subst y
    have r := RegularVersion.reverse d h pick hp x hx
    exact ⟨RegularVersion.canon d pick x, r.1, eq, r.2.trans val⟩

-- The inverse fixes every already regular plan. The completed plan can
-- differ only on one null set for all coordinates and all times together.
theorem standard36 (p : GParam) [MeasurableSpace p.Omega] (a : Data p)
    (ha : (_root_.WholeReference.model (enlarged p)).accepts (decode a)) :
    (∀ plan value,
      PlanGraph.Reachable (_root_.WholeReference.model (enlarged p)) (decode a) plan value ↔
        ∃ y, PlanGraph.Reachable (_root_.submitted (enlarged p)) (decode a) y value ∧
          canon (decode a) (completeSpace p) y = plan) ∧
    (∀ x value, PlanGraph.Reachable (_root_.submitted (enlarged p)) (decode a) x value →
      let y := canon (decode a) (completeSpace p) x
      y.space.1 = x.space.1 ∧ ∀ᵐ w ∂(a.law x.space.1), ∀ i, y.control i w = x.control i w) ∧
    (∀ x value, PlanGraph.Reachable (_root_.WholeReference.model (enlarged p)) (decode a) x value →
      canon (decode a) (completeSpace p) x = x) := by
  refine ⟨operator36 (enlarged p) (decode a) ha (derived a) (completeSpace p) (paired a), ?_, ?_⟩
  · rintro x value ⟨u, hu, ob, _⟩
    rw [observed32] at ob
    subst x
    exact RegularVersion.faithful a u hu
  · rintro x value ⟨u, hu, ob, _⟩
    change u = x at ob
    subst x
    exact RegularVersion.fixed _ hu

#print axioms RegularVersion.observable
#print axioms RegularVersion.independence
#print axioms RegularVersion.martingaleTest
#print axioms RegularVersion.faithful
