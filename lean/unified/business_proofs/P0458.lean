import Witness
set_option autoImplicit false
namespace Business0458
theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Strict.AllFeasible (WholeReference.model p) (submitted p) :=
  fun pairs => Strict34.separate (fun p => PlanGraph.Strict.allFeasible_iff.mp (pairs p))
end Business0458
#print axioms Business0458.rawMismatch

-- BUSINESS EXTENSION
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
noncomputable section
namespace Business0458
open WholeReference Probe
abbrev q : Parameter := ⟨2,0⟩
def d : Input q := ⟨fun _ => 1/2,fun _ _ => 1,fun _ _ => 1,0,0,fun _ => 1/2,[(0,0)]⟩
def m : Volumes q := ⟨fun _ => 0,fun _ => 0,fun _ => 1/2,fun _ _ => 0,fun _ _ => 0⟩
def changePolicy (x : Plan q) : Plan q := { x with policy := fun t h b =>
  ⟨fun j => if j = 0 then (x.policy t h b).first j else .accept, (x.policy t h b).second⟩ }
theorem positiveType :
    (gold q).accepts d ∧ 0 < d.typeProb 1 ∧
    ∃ y, (submitted q).feasible d y ∧
      (((submitted q).observe d y).policy 1 0 0).first 1 = .accept ∧
      ∀ x, (gold q).feasible d x →
        (((gold q).observe d x).policy 1 0 0).first 1 ≠ .accept := by
  have hd : (gold q).accepts d := by
    have ht : StrictMono (fun _ : Outcome q => (1 : ℝ)) := by
      intro i j hij
      have h : i = j := by
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact Fin.ext (by omega)
      exact (ne_of_lt hij h).elim
    norm_num [gold,model,q,d,Public,Outcome,Fin.forall_fin_succ,Fin.sum_univ_succ]
    all_goals exact ht
  have hs : supported d d.realized := by norm_num [supported,d]
  have hm : lp d d.resource d.probes d.arrivals m := by norm_num [lp,m,d]
  obtain ⟨x,hx,_,_⟩ := (planning hd m (score d m)).mpr ⟨hm,rfl⟩
  obtain ⟨h,b,z,hstep,_⟩ := fromGold hd hs x hx
  let v := (gold q).observe d x
  let a : Data q := (changePolicy v,x.solution,h,b,z)
  have ha : (submitted q).feasible d a := by
    apply (verbatim d a).mpr
    obtain ⟨l,s,o,f,g,c,u,r⟩ := (verbatim d _).mp hstep
    refine ⟨l,s,o,?_,?_,?_,?_,r⟩
    · intro i
      have e : i = ⟨0,by decide⟩ := Fin.ext (by have hi : i.val < 1 := i.isLt; change i.val = 0; omega)
      subst i
      exact f ⟨0,by decide⟩
    · intro i
      have e : i = ⟨0,by decide⟩ := Fin.ext (by have hi : i.val < 1 := i.isLt; change i.val = 0; omega)
      subst i
      exact g ⟨0,by decide⟩
    · intro i
      have e : i = ⟨0,by decide⟩ := Fin.ext (by have hi : i.val < 1 := i.isLt; change i.val = 0; omega)
      subst i
      exact c ⟨0,by decide⟩
    · change v.collected = some (total d (changePolicy v).policy d.realized h b)
      change v.collected = some (total d v.policy d.realized h b) at u
      rw [u]
      congr 1
  refine ⟨hd,by norm_num [d],a,ha,by rfl,?_⟩
  intro w hw ha1
  have k := ((full_iff d w).mp hw).2 1 0 0 le_rfl le_rfl le_rfl le_rfl
  have n := (money (p := q) (z := (1,0)) k.1 (k.2 (1,0)) le_rfl
    (by norm_num [d]) (by norm_num [d])).1 (Or.inl ha1)
  exact (lt_irrefl 0) n
end Business0458
end
#print axioms Business0458.positiveType
