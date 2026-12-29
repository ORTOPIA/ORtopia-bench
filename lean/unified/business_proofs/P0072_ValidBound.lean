import Repair
set_option autoImplicit false
namespace Business0072
-- M is required to bound the inactive residuals on the independent
-- indicator domain. No feasible plan or objective is projected away.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (Audit72.bounded32 p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (Audit72.compared32 p)
end Business0072
#print axioms Business0072.allPairs
#print axioms Domain36.exactBound
#print axioms Domain36.graph

-- Extension
noncomputable section
namespace Business0072
open WholeReference Audit72 PlanGraph
open private WholeReference.trucksUsing from WholeReference
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400
variable {p : GParam}
-- Start with row 63 on moving arcs, then retain every finite inactive
-- row on permitted roads. This definition refers only to reference data.
def roads (d : GInput p) (x : GPlan p) :=
  (indicatorModel p).feasible d x ∧
  ∀ i j, d.arc (some i) j = true →
    x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j ≤
      d.mDrive i j * (1 - WholeReference.trucksUsing x (some i) j)
def network (p : GParam) := {gold p with feasible := roads}
theorem rows (d : GInput p) (x : GPlan p) :
    roads d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨ar,off,one,out,flow,energy,launch,bal,pair,seq,fan,load,cap,dep,_,fly,link,dwell,clock,equip⟩,drive⟩
    dsimp only [submitted]
    simp only [bz,bf,filterSeq d x off,filterQty d x off]
    refine ⟨?_,fun i j e => (off i j e).1,?_,one,fun k => (out k).1,fun v k => flow k v,energy,
      fun i k => launch k i,fun k => (out k).2,equip,bal,
      fun i j q => ((pair i j q.2).1 q.1).1,fun i j q => (pair i j q.2).2 q.1,
      fun l i j q => ((pair i j q.2).1 q.1).2.1 l,fun i j q => ((pair i j q.2).1 q.1).2.2,
      seq,fan,load,cap,dep,drive,fun i j h => (fly i j h).1,
      fun l i j q => link l i j q.1 q.2,dwell,fun i j h => (fly i j h).2,clock⟩
    · exact fun i j k e => bf.mp (fun t => bf.mpr e (ar k i j t))
    · intro i j e
      by_contra n
      exact bf.mpr (off i j (bf.mp n)).2 e
  · intro h
    refine ⟨allowedToIndicator d x h,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,drive,_⟩ := h
    exact drive

theorem expense (d : GInput p) (x : GPlan p) (h : roads d x) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  apply congrArg₂ (·+·) _ rfl
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next n =>
    have e : WholeReference.trucksUsing x i j = 0 :=
        Finset.sum_eq_zero (fun k _ => (bz _).mpr (bf.mp (fun z => n (h.1.1 k i j z))))
    rw [e,mul_zero]
theorem arcGraph (p : GParam) :
    PlanGraph.Strict.AllFeasible (network p) (submitted p) := by
  apply PlanGraph.Strict.allFeasible_iff.mpr
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(rows d x).mp h,rfl,(expense d x h).symm⟩
  · intro d _ x h
    have e := (rows d x).mpr h
    exact ⟨x,e,rfl,expense d x e⟩

-- If (63) is indexed over all node pairs, the only needed bounds are
-- on absent roads. The body never tests submitted feasibility.
def bounds (d : GInput p) : Prop :=
  ∀ i j, d.arc (some i) j = false → d.mDrive i j ∈ upperBounds
    {r : ℝ | ∃ x, roads d x ∧
      r = x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j}
theorem allNodePairs (d : GInput p) (valid : bounds d) (x : GPlan p) (v : ℝ) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v := by
  constructor
  · rintro ⟨a,h,e,u⟩
    exact ⟨a,((same d a).mp h).1,e,(cost d a h).symm.trans u⟩
  · rintro ⟨a,h,e,u⟩
    have r := (rows d a).mpr h
    have z : absent d a := by
      intro i j h0
      have point : WholeReference.trucksUsing a (some i) j = 0 :=
        Finset.sum_eq_zero (fun k _ => (bz _).mpr (bf.mp (fun y => bf.mpr h0 (r.1.1 k _ _ y))))
      rw [point,sub_zero,mul_one]
      exact valid i j h0 ⟨a,r,rfl⟩
    have ha := (same d a).mpr ⟨h,z⟩
    exact ⟨a,ha,e,(cost d a ha).trans u⟩
end Business0072
end
#print axioms Business0072.arcGraph
#print axioms Business0072.allNodePairs
