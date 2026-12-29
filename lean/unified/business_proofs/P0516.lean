import Recovery
import PlanGraph
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200
namespace Business0516
open Stock39 WholeReference PlanGraph MeasureTheory
variable {p : Parameter}
-- Every posted price must be in the stated interval. At every reached
-- history the order-up-to level must cover opening inventory, even off support.
def legalActions (d : Input p) (x : Plan p) : Prop :=
  (∀ a, d.low ≤ x.post a ∧ x.post a ≤ d.high) ∧
  ∀ w (j : Fin p.nPeriod), inv d x w j.val ≤ x.target (hist d x w j.val)

theorem samePolicy (d : Input p) (ha : (model p).accepts d) {s}
    (h : Dynamics d s) (x : Plan p) :
    ((model p).feasible d x ∧ legalActions d x ↔ (submitted p).feasible d x) ∧
      (model p).value d x = (submitted p).value d x := by
  refine ⟨?_,rfl⟩
  constructor
  · rintro ⟨hx,prices,stock⟩
    refine ⟨hx.1,prices,h.start x,stock,?_,fun w i _ => (h.step x w i).2⟩
    intro w i
    have e := (h.step x w i).1
    exact ⟨e,e.trans (balance _ _)⟩
  · intro hx
    exact ⟨((recover d ha h).2.2 x hx).1,hx.2.1,hx.2.2.2.1⟩

theorem allPairs (d : Input p) (ha : (model p).accepts d) {s}
    (h : Dynamics d s) (x : Plan p) (v : ℝ) :
    ((model p).feasible d x ∧ legalActions d x ∧ (model p).value d x = v) ↔
    Reachable (submitted p) d x v := by
  obtain ⟨ok,eq⟩ := samePolicy d ha h x
  constructor
  · rintro ⟨hx,a,hv⟩
    exact ⟨x,ok.mp ⟨hx,a⟩,rfl,eq.symm.trans hv⟩
  · rintro ⟨y,hy,e,hv⟩
    change y = x at e
    subst y
    exact ⟨(ok.mpr hy).1,(ok.mpr hy).2,eq.trans hv⟩
end Business0516
#print axioms Stock39.dynamics
#print axioms Business0516.samePolicy
#print axioms Business0516.allPairs

