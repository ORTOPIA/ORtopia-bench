set_option autoImplicit false
noncomputable section
namespace Reform38
open WholeReference

-- A feasibility formulation of the joint equilibrium must encode every
-- unilateral profit comparison. Recover profits from public trades alone.
def market (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { _root_.submitted p with
    sense := .max
    value := fun d x => profit d ((_root_.submitted p).observe d x) }

theorem marketGraph (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (market p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    have h := effective p d x
    exact ⟨x,h.1.mp hx,h.2.1.symm,h.2.2.1.symm⟩
  · intro d _ x hx
    have h := effective p d x
    exact ⟨x,h.1.mpr hx,h.2.1,h.2.2.1⟩

-- The reported zero objective may not exclude any equilibrium or admit
-- any spurious solution. All manufacturer components must be recovered.
theorem valid (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (market p) ∧
    (WholeReference.model p).sense = .max ∧ (_root_.submitted p).sense = .min ∧
    ∀ d : Input p, (WholeReference.model p).accepts d →
      (∀ x : Plan p,
        ((_root_.submitted p).feasible d x ↔ (WholeReference.model p).feasible d x) ∧
        (_root_.submitted p).observe d x = x ∧
        (_root_.submitted p).value d x = (fun _ => (0 : ℝ)) ∧
        ((_root_.submitted p).feasible d x ↔ Equilibrium31.solves d x) ∧
        (Equilibrium31.solves d x ↔ feasibleBlock d x ∧
          ∀ i y, feasibleBlock d y →
            (∀ k, k ≠ i → ∀ g, x.production k g = y.production k g) →
            profit d y i ≤ profit d x i)) ∧
      (∀ z : Plan p, ∀ v : Value p,
        PlanGraph.Reachable (WholeReference.model p) d z v ↔
          ∃ x : Plan p, Equilibrium31.solves d x ∧
            (_root_.submitted p).observe d x = z ∧
            ∀ i, profit d ((_root_.submitted p).observe d x) i = v i) := by
  have eq := Equilibrium31.solutions p
  refine ⟨marketGraph p,eq.1,eq.2.1,?_⟩
  intro d hd
  constructor
  · intro x
    have h := effective p d x
    have br := Equilibrium31.bestResponses p d x
    exact ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.1.symm.trans br.symm,br⟩
  · intro z v
    constructor
    · intro h
      obtain ⟨x,hx,hz,hv,_⟩ := (eq.2.2 d hd z v).mp h
      exact ⟨x,hx,hz,fun i => congrFun hv i⟩
    · rintro ⟨x,hx,hz,hv⟩
      have h := effective p d x
      exact ⟨x,h.1.mpr hx.1,h.2.1.trans hz,h.2.2.1.trans (funext hv)⟩

end Reform38
end
#print axioms Reform38.marketGraph
#print axioms Reform38.valid
