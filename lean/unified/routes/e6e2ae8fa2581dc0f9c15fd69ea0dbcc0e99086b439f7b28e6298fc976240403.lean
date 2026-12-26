import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open WholeReference
abbrev p : Parameter := ⟨0,1,1,0⟩
def emptyVan : Anchor p := ⟨(0,0), ∅, []⟩
def d : Input p where
  parent := fun _ => none
  depth := fun _ => 0
  issue := fun _ => 0
  probability := fun _ => 1
  request := fun _ => 0
  location := fun _ _ => (1,0)
  capacity := fun _ => 1
  initial := fun _ => emptyVan
  oldClock := fun _ _ => 0
  oldLoad := fun _ _ => 0
  travel := fun _ _ a b => if a = b then 0 else 1
  service := fun _ _ _ => 0
def route : Decision p :=
  ⟨⟨fun _ => 0,fun _ => 1,fun _ => 2⟩,fun _ _ => emptyVan,fun _ _ => [(0,true),(0,false)]⟩
theorem valid : (model p).accepts d := by
  simp [model,d,p,emptyVan,tree,H,V,path,legal,Fin.forall_fin_one]
  all_goals intros; split <;> norm_num
theorem feasible : (model p).feasible d route := by
  simp [model,d,p,route,tree,states,emptyVan,V,H,inserted,legal,afterStop,Fin.forall_fin_one]
theorem costOne : (model p).value d route = 1 := by
  unfold model
  simp [d,p,route,emptyVan,cost,baseline,H,V,charge,afterStop,Fin.sum_univ_one]
theorem missing (u : Plan p) : (submitted p).value d u = 0 := by
  simp [submitted,d,emptyVan]
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨u,_,_,v⟩ := ((h p).2 d valid _ 1).mp ⟨route,feasible,rfl,costOne⟩
  exact zero_ne_one ((missing u).symm.trans v)
theorem separation : (model p).accepts d ∧
    (∃ y, (submitted p).feasible d y ∧ (submitted p).value d y = 0) ∧
    (∀ r, (model p).feasible d r → (model p).value d r = 1) := by
  refine ⟨valid,⟨route.toPlan,?_,missing _⟩,?_⟩
  · unfold submitted
    norm_num [p,d,route,emptyVan,V,H,Fin.forall_fin_one]
  · intro r hr
    have h := hr.1 0 0
    have hv : r.vehicle 0 = 0 := Subsingleton.elim _ _
    have e : r.before 0 0 = emptyVan := h.1
    have l := h.2.1
    rw [if_pos hv.symm,e] at l
    have bounds : 1 ≤ r.pickRank 0 ∧ r.pickRank 0 < r.dropRank 0 ∧ r.dropRank 0 ≤ 2 :=
      ⟨l.1,l.2.1,l.2.2.1⟩
    have a : r.pickRank 0 = 1 := by omega
    have b : r.dropRank 0 = 2 := by omega
    have q : r.issued 0 0 = [(0,true),(0,false)] := by
      rw [l.2.2.2,a,b]
      rfl
    unfold model
    simp [cost,d,p,baseline,H,V,Fin.sum_univ_one,charge,e,q,afterStop,emptyVan]
#print axioms R14.separation
#check R14.separation
end R14
end
#print axioms R14.different
#check R14.different

