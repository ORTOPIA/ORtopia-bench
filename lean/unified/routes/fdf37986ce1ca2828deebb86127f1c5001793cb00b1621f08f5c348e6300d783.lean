import Upgrade

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Pricing
-- A policy has to be executable from its own observed demand stream.
-- The auxiliary epigraph coordinate is minimized with that policy held fixed.
def resolved (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := (submitted p).Raw
  accepts := (submitted p).accepts
  feasible d u := Fluid.runnable d u.1 ∧ IsLeast {r : ℝ | (submitted p).feasible d (u.1,r)} u.2
  observe := (submitted p).observe
  value := (submitted p).value
  sense := (submitted p).sense

theorem priceGraph (p : GParam) (d : GInput p) (hd : (gold p).accepts d)
    (x : GPlan p) (v : ℝ) :
    PlanGraph.Reachable (resolved p) d x v ↔
    (gold p).feasible d x ∧ extra d x ∧ (gold p).value d x = v := by
  constructor
  · rintro ⟨⟨y,r⟩,⟨hy,hm⟩,e,c⟩
    change y = x at e
    change r = v at c
    subst y r
    have h := (Fluid.replay d x).mp hy
    have z := (priceRows d hd x v).mp ⟨hm.1,h⟩
    have u := ((effective p d hd x).mp ⟨z.1,z.2.1⟩).2
    exact ⟨z.1,z.2.1,u.unique hm⟩
  · rintro ⟨h,e,rfl⟩
    obtain ⟨u,m⟩ := (effective p d hd x).mp ⟨h,e⟩
    exact ⟨(x,_),⟨(Fluid.replay d x).mpr u,m⟩,rfl,rfl⟩
theorem exactBoundary (p : GParam) :
    PlanGraph.Equivalent (gold p) (resolved p) ↔
      ∀ d, (gold p).accepts d → ∀ x, (gold p).feasible d x → extra d x := by
  constructor
  · intro e d hd x hx
    have g := (e.2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ((priceGraph p d hd x _).mp g).2.1
  · intro h
    refine ⟨rfl,?_⟩
    intro d hd x v
    rw [priceGraph p d hd x v]
    constructor
    · rintro ⟨y,hy,e,z⟩
      change y = x at e
      subst y
      exact ⟨hy,h d hd x hy,z⟩
    · rintro ⟨hx,_,z⟩
      exact ⟨x,hx,rfl,z⟩

-- Separate numerical compensation from the old non-executable price path.
theorem result (p : GParam) :
    (PlanGraph.Equivalent (gold p) (resolved p) ↔
      ∀ d, (gold p).accepts d → ∀ x, (gold p).feasible d x → extra d x) ∧
    (∀ d, (gold p).accepts d → Fluid.Laws d → ∀ x v,
      PlanGraph.Reachable (gold p) d x v ↔ PlanGraph.Reachable (resolved p) d x v) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (m : SelfHistory.Experiment Ω),
      ¬Fluid.runnable (SelfHistory.d m) (SelfHistory.plan m) := by
  refine ⟨exactBoundary p,?_,?_⟩
  · intro d hd hl x v
    rw [priceGraph p d hd x v]
    constructor
    · rintro ⟨y,hy,e,z⟩
      change y = x at e
      subst y
      exact ⟨hy,Fluid.extraRows d hd hl x hy,z⟩
    · rintro ⟨hx,_,z⟩
      exact ⟨x,hx,rfl,z⟩
  · intro Ω _ m h
    obtain ⟨ok,bad⟩ := SelfHistory.separated m
    exact bad ((priceRows _ (SelfHistory.ok m) _ 1).mp ⟨ok,(Fluid.replay _ _).mp h⟩).1
end R15
end
#print axioms R15.result
#check R15.result
