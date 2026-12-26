import Proof
-- status: counter
-- scope: 接口反例。零路时、零服务时长、零耗能允许两个客户构成不连仓的子环，提交的排序证书会排除它。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open EV
abbrev par : Parameter := ⟨4,1,0⟩
def dataX : Input par :=
  ⟨fun i => if i.val=0 then 0 else if i.val=1 then 1 else 2,fun _ _ => 0,fun _ _ => 0,
   fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,1,1,1,1,fun _ => 0,fun _ => 0,0⟩
def pathX : Plan par :=
  ⟨fun i j _ => if (i.val=0 ∧ j.val=1) ∨ (i.val=2 ∧ j.val=3) ∨ (i.val=3 ∧ j.val=2) then 1 else 0,
   fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1⟩
theorem legalX : (model par).accepts dataX := by
  simp only [model,nodeRoles,depots,units,data,par,dataX,Fin.sum_univ_succ,Fin.forall_fin_succ]
  norm_num [model,nodeRoles,depots,units,data,par,dataX,Fin.sum_univ_succ,Fin.forall_fin_succ,Fin.isValue]
theorem feasX : (model par).feasible dataX pathX := by
  unfold model
  dsimp only
  norm_num [model,binaryArcs,binaryCharging,domains,once,returnOnce,balance,serviceClock,powerClock,windows,initial,
    energyUpper,chargeMax,sellMax,exclusive,beforeCharge,cargoUpper,visitedEnergy,departOnce,noLoop,stationOnce,
    chargeWhenVisited,energyExact,cargoExact,prefixCharge,startTime,par,dataX,pathX,Fin.sum_univ_succ,Fin.forall_fin_succ,
    Fin.isValue,Fin.ext_iff]
  all_goals decide
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro eq
  obtain ⟨⟨x,o⟩,h,hp,_⟩ := ((eq par).2 dataX legalX pathX _).mp ⟨pathX,feasX,rfl,rfl⟩
  change x=pathX at hp
  subst x
  have ho := ((EV.eqv dataX pathX o).mpr h).2
  have hn := (EV.characterize dataX pathX feasX).mp ⟨o,ho⟩
  apply hn 0 2
  exact Relation.TransGen.tail (b:=3) (Relation.TransGen.single (by rfl)) (by rfl)
abbrev network : Parameter := ⟨4,1,1⟩
def routeData : Input network :=
  ⟨fun i => if i.val=0 then 0 else if i.val=1 then 1 else 2,fun i j => if i.val/2 = j.val/2 then 0 else 2,fun _ _ => 0,
   fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,1,1,1,1,fun _ => 0,fun _ => 0,0⟩
def pathS : Plan network :=
  ⟨fun i j _ => if (i.val=0 ∧ j.val=1) ∨ (i.val=2 ∧ j.val=3) ∨ (i.val=3 ∧ j.val=2) then 1 else 0,
   fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1⟩
theorem legalS : (model network).accepts routeData := by
  simp only [model,nodeRoles,depots,units,data,network,routeData,Fin.sum_univ_succ,Fin.forall_fin_succ]
  norm_num [model,nodeRoles,depots,units,data,network,routeData,Fin.sum_univ_succ,Fin.forall_fin_succ,Fin.isValue]
theorem feasS : (model network).feasible routeData pathS := by
  unfold model
  dsimp only
  norm_num [model,binaryArcs,binaryCharging,domains,once,returnOnce,balance,serviceClock,powerClock,windows,initial,
    energyUpper,chargeMax,sellMax,exclusive,beforeCharge,cargoUpper,visitedEnergy,departOnce,noLoop,stationOnce,
    chargeWhenVisited,energyExact,cargoExact,prefixCharge,startTime,network,routeData,pathS,Fin.sum_univ_succ,Fin.forall_fin_succ,
    Fin.isValue,Fin.ext_iff]
  all_goals decide

theorem R14separation :
    (model network).accepts routeData ∧
    (∃ x,(model network).feasible routeData x) ∧
    ¬ (∃ x,(submitted network).feasible routeData x) := by
  refine ⟨legalS,⟨_,feasS⟩,?_⟩
  rintro ⟨⟨x,o⟩,h⟩
  obtain ⟨hx,ho⟩ := (EV.eqv routeData x o).mpr h
  have hn := (EV.characterize routeData x hx).mp ⟨o,ho⟩
  obtain ⟨arcs,_,dom,once,_,_,travel,_,win,_,_,_,_,_,_,_,_,_,nl,_⟩ := hx
  have leave (i : Fin 4) (hi : routeData.role i=2) (ht : routeData.travel i 1=2) :
      x.arc i 2 0+x.arc i 3 0=1 ∧ x.arc i i 0=0 := by
    have hz : x.arc i 0 0 = 0 := (arcs i 0 0).2 (fun e => e.2 rfl)
    have h1 : x.arc i 1 0 = 0 := by
      have u : routeData.role i ≠ 1 ∧ routeData.role 1 ≠ 0 := ⟨by rw [hi];norm_num,by norm_num[routeData]⟩
      rcases (arcs i 1 0).1 u with e|e
      · exact e
      · have tr := travel i 1 0 u
        rw [e,ht] at tr
        have w : x.arrival 1 0 ≤ 1 := (win 1 0).2
        have a : 0 ≤ x.arrival i 0 := (dom i 0).1
        have svc : routeData.svc i=0 := rfl
        rw [svc] at tr
        linarith
    have one := once i (by simpa using hi)
    have total : x.arc i 0 0+(x.arc i 1 0+(x.arc i 2 0+x.arc i 3 0))=1 := by
      simpa only [network,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] using one
    rw [hz,h1,zero_add,zero_add] at total
    exact ⟨total,nl i 0 (Or.inl (by simpa using hi))⟩
  have l := leave 2 (by norm_num [routeData]) (by norm_num [routeData])
  have r := leave 3 (by norm_num [routeData,show (3:Fin network.node).val=3 from rfl]) (by norm_num [routeData,show (3:Fin network.node).val=3 from rfl])
  apply hn 0 2
  exact Relation.TransGen.tail (b:=3) (Relation.TransGen.single (by linarith [l.1,l.2])) (by linarith [r.1,r.2])
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

