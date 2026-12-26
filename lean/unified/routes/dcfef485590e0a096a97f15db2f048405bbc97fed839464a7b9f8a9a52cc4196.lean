import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Coincidence
def service (p : GParam) := gold p
def call (p : GParam) := CallFirst.paper p
open WholeReference
def waiting : Anchor par := ⟨1,∅,line⟩
theorem arrived (v : V par) : CallFirst.reduced d (act 1 2) v = waiting := by
  have h : v = 0 := Subsingleton.elim _ _
  subst v
  norm_num [CallFirst.reduced,d,issue,act,CallFirst.travel,waiting,line]
theorem requestFirst :
    (call par).feasible d (test 1 2) ∧ (call par).value d (test 1 2) = 23/4 := by
  constructor
  · simp only [call,CallFirst.paper,test,admissible,issue,arrived]
    norm_num [d,par,act,waiting,line,legal,update,Fin.forall_fin_succ]
  · change CallFirst.expected d (test 1 2) (CallFirst.reduced d (act 1 2)) = _
    simp only [CallFirst.expected,CallFirst.joint,test,issue,arrived]
    norm_num [CallFirst.mass,d,par,Fin.sum_univ_one,act,waiting,line,price,update,Finset.card_insert_of_not_mem]
theorem result (p : GParam) :
    Equivalent (call p) (CallFirst.original p) ∧
    Equivalent (CallFirst.regular p) (CallFirst.original p) ∧
    (service par).accepts d ∧
    (∃ x, (CallFirst.original par).feasible d x ∧ (CallFirst.original par).value d x = 23/4) ∧
    (∃ x, (submitted par).feasible d x ∧ (submitted par).value d x < 6) ∧
    ¬ (∃ x, (service par).feasible d x ∧ (service par).value d x < 6) := by
  obtain ⟨x,hx,_,hv⟩ := ((effective par).2 d valid (test 1 2) (23/4)).mp
    ⟨_,requestFirst.1,rfl,requestFirst.2⟩
  refine ⟨effective p,CallFirst.sameArchive p,valid,⟨x,hx,hv⟩,⟨witness,feasible,?_⟩,?_⟩
  · rw [better]
    norm_num
  · rintro ⟨x,hx,bad⟩
    change (gold par).value d x < 6 at bad
    linarith [lowerBound x hx]
end R15
end
#check R15.result
#print axioms R15.result
