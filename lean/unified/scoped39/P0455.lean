/- Exact transfer boundary. A finite budget is tested using the
   nonnegative integral, so totalizing a Bochner integral cannot make an
   infinite bill fit the budget. No second moment is assumed. -/
namespace Scope39
open WholeReference Contract MeasureTheory
theorem valid :
    (∀ (p : GParam) (d : GInput p), (model p).accepts d →
       (∀ x, (model p).feasible d x →
          (submitted p).feasible d x ∧ (submitted p).value d x = (model p).value d x) ∧
       (∀ x, (submitted p).feasible d x →
          (budgetDomain d x ↔ ∃ y, (model p).feasible d y ∧
             payment d y =ᵐ[d.law] payment d x ∧
             (model p).value d y = (submitted p).value d x))) ∧
    (model Scope31.par).accepts Scope31.d ∧
      (submitted Scope31.par).feasible Scope31.d Scope31.posted ∧
      ¬ budgetDomain Scope31.d Scope31.posted := by
  refine ⟨?_,Scope31.admitted,Scope31.offered,?_⟩
  · intro p d hd
    refine ⟨(r29checked p).2 d hd,?_⟩
    intro x hx
    constructor
    · intro hb
      obtain ⟨a,b⟩ := enough d hd x hx hb
      obtain ⟨hc,price,cost⟩ := (exchange p d hd x).2 hx a b
      refine ⟨clean x,hc,?_,cost⟩
      filter_upwards [price] with w h
      unfold payment ordered
      simp only [h]
      rfl
    · rintro ⟨y,hy,e,_⟩
      have bound := necessary d hd y hy
      have eq : (∫⁻ w, ENNReal.ofReal (payment d y w) ∂d.law) =
          ∫⁻ w, ENNReal.ofReal (payment d x w) ∂d.law :=
        lintegral_congr_ae (e.mono fun _ h => congrArg ENNReal.ofReal h)
      unfold budgetDomain at bound ⊢
      rw [← eq]
      exact bound
  · intro budget
    exact Scope31.infinite (enough _ Scope31.admitted _ Scope31.offered budget).1
end Scope39
#print axioms Scope39.valid

/- A Bochner integral outside its domain is zero in Lean. Check the
   actual two functions under the submitted event integrals. Require no
   distributional moments beyond the reference's real-valued claims. -/
noncomputable section
namespace Payment39
open Contract WholeReference MeasureTheory Set Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam}

def bill (d : GInput p) (x : Plan p) (a : Set p.Outcome) (w : p.Outcome) :=
  if w ∈ a then x.price w *
    max ((d.forecast d.procurement w-(1+x.multiplier)*x.price w)/(2*d.slope)) 0 else 0

def income (d : GInput p) (x : Plan p) (a : Set p.Outcome) (w : p.Outcome) :=
  if w ∈ a then (x.price w-d.cost d.procurement) *
    max ((d.forecast d.procurement w-(1+x.multiplier)*x.price w)/(2*d.slope)) 0 else 0

theorem bind (d : GInput p) (x : Plan p) :
    ((submitted p).feasible d x ↔
      (0 ≤ x.multiplier ∧ d.law {w | x.price w < 0} = 0 ∧
        (∀ z, event d d.procurement {w | x.price w ≤ z})) ∧
      ∀ a, event d 0 a → (∫ w, bill d x a w ∂d.law) ≤ d.budget * (d.law a).toReal) ∧
    (∀ a, (submitted p).value d x a =
      if event d 0 a then (∫ w, income d x a w ∂d.law) else 0) := by
  refine ⟨Iff.rfl,?_⟩
  intro a
  simp only [submitted,event,income]

def defined (d : GInput p) (x : Plan p) :=
  ∀ a, event d 0 a →
    Integrable (bill d x a) d.law ∧ Integrable (income d x a) d.law

theorem domain (d : GInput p) (hd : (model p).accepts d) (x : Plan p) :
    defined d x ↔ Integrable (payment d x) d.law ∧ Integrable (profit d x) d.law := by
  have eq (a : Set p.Outcome) :
      bill d x a = a.indicator (payment d x) ∧ income d x a = a.indicator (profit d x) := by
    constructor <;> funext w <;> simp [bill,income,Set.indicator,payment,profit,ordered,max_comm,mul_comm]
  constructor
  · intro h
    have e := (gen d 0 univ).mpr (@MeasurableSet.univ _ (history d 0))
    have q := h univ e
    rw [(eq univ).1,(eq univ).2,Set.indicator_univ,Set.indicator_univ] at q
    exact q
  · rintro ⟨a,b⟩ s hs
    have m : MeasurableSet s := histLe d hd _ hd.2.1.le _ ((gen d 0 s).mp hs)
    rw [(eq s).1,(eq s).2]
    exact ⟨a.indicator m,b.indicator m⟩

theorem complete (p : GParam) :
    (model p).sense = (submitted p).sense ∧
    ∀ d : GInput p, (model p).accepts d →
      (∀ x, (model p).feasible d x → (submitted p).feasible d x ∧ defined d x ∧
        clean x = x ∧ (submitted p).value d x = (model p).value d x) ∧
      (∀ x, (submitted p).feasible d x → defined d x →
        (model p).feasible d (clean x) ∧
        (clean x).multiplier = x.multiplier ∧ (clean x).price =ᵐ[d.law] x.price ∧
        (model p).value d (clean x) = (submitted p).value d x) := by
  refine ⟨rfl,?_⟩
  intro d hd
  constructor
  · intro x hx
    obtain ⟨hs,eq⟩ := (exchange p d hd x).1 hx
    exact ⟨hs,(domain d hd x).mpr ⟨hx.2.2.2.1,hx.2.2.2.2.1⟩,eq,Contract.value d hd x⟩
  · intro x hx definedCost
    obtain ⟨a,b⟩ := (domain d hd x).mp definedCost
    obtain ⟨hr,e,v⟩ := (exchange p d hd x).2 hx a b
    exact ⟨hr,rfl,e,v⟩
end Payment39
end
#print axioms Payment39.bind
#print axioms Payment39.domain
#print axioms Payment39.complete
