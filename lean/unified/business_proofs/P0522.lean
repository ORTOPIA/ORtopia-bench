import Recovery
import PlanGraph
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
noncomputable section
namespace Business0522
open WholeReference Regret39 Pricing40 MeasureTheory PlanGraph
variable {p : Parameter}
-- The R20 reference exposes the unrestricted epigraph. Even a fixed
-- lawful policy with a loose upper bound can separate the public pairs.
theorem looseBound (d : Input p) (ha : (model p).accepts d) (x : Plan p)
    (hx : (directModel p).feasible d x) (hn : ∀ c, 0 ≤ revenue d x c) :
    Reachable (model p) d x 2 ∧ ¬ Reachable (submitted p) d x 2 := by
  obtain ⟨c0,_⟩ := ha.2.2.2.2.2.2.2.2.1
  constructor
  · refine ⟨(x,2),⟨hx,?_⟩,rfl,rfl⟩
    intro c
    have pos : 0 < d.benchmark c := (ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c).1
    have h := div_nonneg (hn c) pos.le
    change 1 - revenue d x c / d.benchmark c ≤ (2:ℝ)
    linarith
  · rintro ⟨y,hy,_,v⟩
    have le : y.2 ≤ 1 := ((hy.2.2.2.2 c0).2.1).2
    change y.2 = 2 at v
    linarith

-- Under the real law, the source objective is worst-case regret itself.
-- If a policy has regret strictly less than one, reporting one is feasible
-- for the submitted epigraph but is not the source value of this policy.
variable [MeasurableSpace p.Omega] (μ : Measure p.Omega) [IsProbabilityMeasure μ]
theorem slack (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d)
    (x : Plan p) (hx : policy d x) (phys : physical μ d x) (better : worst d x < 1) :
    Reachable (submitted p) (data d) x 1 ∧ ¬ Reachable (manuscript p) d x 1 := by
  have cert := Pricing40.regret μ d hd op x hx phys
  constructor
  · exact ⟨(x,1),(rows d hd x 1).mpr ⟨hx,cert,⟨zero_le_one,le_rfl⟩,fun c =>
      (cert c).2.2⟩,rfl,rfl⟩
  · rintro ⟨y,_,e,v⟩
    change y = x at e
    subst y
    exact better.ne v
end Business0522
end
#print axioms Business0522.looseBound
#print axioms Business0522.slack

-- BUSINESS EXTENSION
noncomputable section
namespace Business0522
open WholeReference Regret39 Pricing40 MeasureTheory PlanGraph
variable {p : Parameter} [MeasurableSpace p.Omega] (μ : Measure p.Omega) [IsProbabilityMeasure μ]
-- The bound r is the actual value returned by the submission.
-- Compare its entire attainable set, not just its infimum.
theorem interval (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d)
    (x : Plan p) (phys : physical μ d x) (r : ℝ) :
    Reachable (submitted p) (data d) x r ↔
      policy d x ∧ worst d x ≤ r ∧ r ≤ 1 := by
  have k := Pricing40.recover μ d hd op
  constructor
  · rintro ⟨⟨y,v⟩,h,e,b⟩
    change y = x at e
    change v = r at b
    subst y
    subst v
    have a := k.2.2.2 (x,r) ⟨h,phys⟩
    exact ⟨a.1.1,a.2.2,((rows d hd x r).mp h).2.2.1.2⟩
  · rintro ⟨hx,h,le⟩
    have b := ((rows d hd x _).mp (k.2.2.1 x ⟨hx,phys⟩).1.1)
    exact ⟨(x,r),(rows d hd x r).mpr
      ⟨hx,b.2.1,⟨b.2.2.1.1.trans h,le⟩,fun c => (b.2.2.2 c).trans h⟩,rfl,rfl⟩

theorem exactCriterion (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d) :
    (∀ x, physical μ d x → ∀ r, Reachable (manuscript p) d x r ↔
        Reachable (submitted p) (data d) x r) ↔
      ∀ x, physical μ d x → policy d x → worst d x = 1 := by
  constructor
  · intro h x phys hx
    have a := (Pricing40.recover μ d hd op).2.2.1 x ⟨hx,phys⟩
    have le := ((rows d hd x _).mp a.1.1).2.2.1.2
    obtain ⟨y,_,e,v⟩ := (h x phys 1).mpr
      ((interval μ d hd op x phys 1).mpr ⟨hx,le,le_rfl⟩)
    change y = x at e
    subst y
    exact v
  · intro h x phys r
    rw [interval μ d hd op x phys r]
    constructor
    · rintro ⟨y,hy,e,v⟩
      change y = x at e
      subst y
      change worst d x = r at v
      exact ⟨hy,v.le,v.symm.le.trans (h x phys hy).le⟩
    · rintro ⟨hx,a,b⟩
      exact ⟨x,hx,rfl,le_antisymm a (b.trans (h x phys hx).ge)⟩
end Business0522
end
#print axioms Business0522.interval
#print axioms Business0522.exactCriterion
