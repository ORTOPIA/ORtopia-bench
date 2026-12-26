
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
open CommonStorage
-- The lower bound itself may be negative. Only the actually reachable energy
-- stocks matter to this comparison.
theorem physical (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d)
    (hs : ∀ i, 0 ≤ x.storage i) (h : (gold p).feasible d x) : (submitted p).feasible d x := by
  simp only [submitted,numBit,prevBit]
  refine ⟨⟨h.1,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro i
    obtain ⟨tu,td,ia,ib,ic,ol,oh,ra,rb,eq,bal,pw,pr,pc,qc,pd,qd,ps,qs,ter,po,pf⟩ := h.2 i
  · exact ⟨pr,po,pc,pd,hs i,pf⟩
  · exact ⟨ia,ib,ic⟩
  · rintro j ⟨hle,ht,he⟩
    have ht' : (d.period j).val < (d.period i).val + d.minUp := by omega
    have ij := tu j (chain d hd i j hle he (fun _ => .self) (fun _ _ _ hr e => .step hr e)) ht'
    have hj := turn ((d.parent i).elim d.initialOn x.online) (x.online i) (x.start i) ⟨ia,ib,ic⟩
    rcases hj.1 with z|z
    · rw [z]; exact positive _
    · rw [← z]; exact ij
  · rintro j ⟨hle,ht,he⟩
    have ht' : (d.period j).val < (d.period i).val + d.minDown := by omega
    have ij := td j (chain d hd i j hle he (fun _ => .self) (fun _ _ _ hr e => .step hr e)) ht'
    have hj := turn ((d.parent i).elim d.initialOn x.online) (x.online i) (x.start i) ⟨ia,ib,ic⟩
    rcases hj.2 with z|z
    · rw [z,sub_zero]; exact bounded _
    · rw [z,add_zero]
      change Bit ((d.parent i).elim d.initialOn x.online) - Bit (x.online i) ≤ 1-Bit (x.online j) at ij
      exact le_sub_comm.mp ij
  · exact ⟨ol,oh⟩
  · exact ra
  · exact rb
  · exact ⟨⟨pc,qc⟩,pd,qd⟩
  · exact ⟨eq,ps,qs⟩
  · rintro w ⟨leaf,et⟩
    exact ter w et (fun j e => leaf ⟨j,e⟩)
  · exact bal
  · obtain ⟨m,a,h0,h1,u,v⟩ := pw
    exact ⟨m,a,⟨h0,h1⟩,u,v⟩
theorem graph (p : GParam) (d : GInput p) (hd : (model p).accepts d)
    (stock : ∀ x, (model p).feasible d x → ∀ i, 0 ≤ x.storage i) :
    ∀ y v, PlanGraph.Reachable (model p) d y v ↔ PlanGraph.Reachable (_root_.submitted p) d y v := by
  intro y v
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨x,physical d x hd (stock x hx) hx,rfl,(CommonStorage.profit d x).symm⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨x,CommonStorage.backward d x hd hx,rfl,CommonStorage.profit d x⟩

theorem bound (p : GParam) (d : GInput p) (hd : (model p).accepts d)
    (s : 0 ≤ d.minStorage) :
    ∀ y v, PlanGraph.Reachable (model p) d y v ↔ PlanGraph.Reachable (_root_.submitted p) d y v := by
  apply graph p d hd
  intro x h i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ps,_⟩ := h.2 i
  exact s.trans ps
end Domain36
end
#print axioms Domain36.physical
#print axioms Domain36.graph
#print axioms Domain36.bound
