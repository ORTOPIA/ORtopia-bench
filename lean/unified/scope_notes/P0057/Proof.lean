import Policy
import Curve
import PlanGraph

open WholeReference Policy57 Curve57
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 4000

namespace Joint57
variable {p : Parameter}

def amount (d : Input p) (x : Decision p) (t : T p) : ℝ :=
  d.length * curve (d.breakMW t) (d.breakCost t) (x.output t)

def total (d : Input p) (x : Decision p) :=
  ∑ t, (amount d x t + d.fixedCost t*bit (x.online t) +
    d.startupCost*bit (x.startup t) +
    d.shutdownCost*(status d x t.val - bit (x.online t) + bit (x.startup t)) -
    d.price t*x.output t)

theorem asSubmitted (d : Input p) (x : Decision p) :
    (submitted p).value d x = total d x := by rfl

theorem agree (d : Input p) (r : Raw p) (hc : ∀ t, r.productionCost t = amount d r.toDecision t) :
    (model p).value d r = (submitted p).value d r.toDecision := by
  rw [asSubmitted]
  change (∑ t, (r.productionCost t + d.fixedCost t*bit (r.online t) +
    d.startupCost*bit (r.startup t) +
    d.shutdownCost*(bit (past d.prevOn r.online t 1) - bit (r.online t) + bit (r.startup t)) -
    d.price t*r.output t)) = total d r.toDecision
  unfold total
  apply Finset.sum_congr rfl
  intro t _
  rw [hc t,previous]

theorem project {d : Input p} (hd : sourceData p d) {r : Raw p}
    (hr : (model p).feasible d r) :
    common d r.toDecision ∧ ∀ t, r.productionCost t = amount d r.toDecision t := by
  have h : common d r.toDecision := by
    refine ⟨hr.1,?_⟩
    intro t
    obtain ⟨ha,hb,hc,he,hf,hg,hh,hk,_⟩ := hr.2 t
    exact ⟨ha,hb,hc,he,hf,hg,hh,hk⟩
  refine ⟨h,?_⟩
  intro t
  obtain ⟨_,_,_,_,_,_,_,_,_,v,hv,he⟩ := hr.2 t
  have hb := within hd h t
  have hm := Fin.strictMono_iff_lt_succ.mpr (hd.2.2.2.2 t).2
  have hf := forcedCurve (d.breakMW t) (d.breakCost t) hm hb.1 hb.2 (v:=v) hv
  exact he.trans (congrArg (fun z => d.length * z) hf)

def addCosts (d : Input p) (x : Decision p) : Raw p :=
  ⟨x,amount d x⟩

theorem lift {d : Input p} (hd : sourceData p d) {x : Decision p}
    (h : common d x) : (model p).feasible d (addCosts d x) := by
  refine ⟨h.1,?_⟩
  intro t
  obtain ⟨ha,hb,hc,he,hf,hg,hh,hk⟩ := h.2 t
  have hx := within hd h t
  have hs := hd.2.2.2.2 t
  have hp := hd.2.1 t
  obtain ⟨hn,hr⟩ := liftCurve (d.breakMW t) (d.breakCost t)
    (Fin.strictMono_iff_lt_succ.mpr hs.2) (fun k => (hs.1 k).2.1) hp.1 hx.1 hx.2
  exact ⟨ha,hb,hc,he,hf,hg,hh,hk,mul_nonneg hp.2.1 hn,_,hr,rfl⟩

/-- Even if the length is zero the fixed-input graph equality still holds.
    Reference admissibility is not needed in this direction. -/
theorem pointwise {d : Input p} (hd : sourceData p d) (x : Plan p) (v : Value p) :
    PlanGraph.Reachable (model p) d x v ↔
    PlanGraph.Reachable (submitted p) d x v := by
  constructor
  · rintro ⟨r,hr,hx,hv⟩
    obtain ⟨hc,he⟩ := project hd hr
    exact ⟨r.toDecision,(candidateIff d _).mpr hc,hx,(agree d r he).symm.trans hv⟩
  · rintro ⟨q,hq,hx,hv⟩
    exact ⟨addCosts d q,lift hd ((candidateIff d q).mp hq),hx,
      (agree d (addCosts d q) (fun _ => rfl)).trans hv⟩

end Joint57

/-- No change of either model. For every datum in the canonical source image
    the two policy/value graphs agree exactly, including non-optimal policies. -/
theorem verifiedOnInputImage :
    ∀ p : WholeReference.Parameter,
      (WholeReference.model p).sense = (submitted p).sense ∧
      ∀ d : Input p, sourceData p d → ∀ x v,
        PlanGraph.Reachable (WholeReference.model p) d x v ↔
        PlanGraph.Reachable (submitted p) d x v :=
  fun _ => ⟨rfl,fun _ hd => Joint57.pointwise hd⟩

theorem allSourceClauses (p : Parameter) (d : Input p) :
    sourceData p d ↔ sourceInput p d := ⟨curveData,forgetCurve⟩

theorem acceptedOnSource (p : Parameter) (d : Input p) (hd : sourceData p d) :
    (WholeReference.model p).accepts d ↔ 0 < d.length := by
  exact ⟨fun h => h.1,fun h => ⟨h,fun t => ⟨(hd.2.1 t).1,(hd.2.2.2.2 t).2⟩⟩⟩

/-- Explicit restriction only for restating the joint domain as Equivalent.
    The two original compiled models remain untouched. -/
theorem verifiedIntersection (p : WholeReference.Parameter) :
    PlanGraph.Equivalent
      { WholeReference.model p with
        accepts := fun d => (WholeReference.model p).accepts d ∧ sourceData p d }
      (submitted p) :=
  ⟨rfl,fun _ hd => Joint57.pointwise hd.2⟩

theorem fullSourceOnly (p : WholeReference.Parameter) :
    PlanGraph.Equivalent
      { WholeReference.model p with accepts := sourceInput p }
      (submitted p) :=
  ⟨rfl,fun _ hd => Joint57.pointwise (forgetCurve hd)⟩

#print axioms Joint57.asSubmitted
#print axioms Joint57.agree
#print axioms Joint57.project
#print axioms Joint57.lift
#print axioms Joint57.pointwise
#print axioms verifiedOnInputImage
#print axioms allSourceClauses
#print axioms acceptedOnSource
#print axioms verifiedIntersection
#print axioms fullSourceOnly
end
