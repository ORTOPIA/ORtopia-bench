import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

open WholeReference
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace TravelIndex

-- One vehicle has one original dropoff. The input allows travel time 1
-- at index 5 and zero elsewhere. Comparing the two encodings of the old
-- single-stop route (indices 1 and 5) then fails in the submitted model.
abbrev index : Parameter := ⟨1,3,1⟩
def origin : Point := (0,0)
def input : Input index where
  initial := fun _ => ⟨origin,{0},[⟨0,false,origin⟩]⟩
  clock := 0
  travel := fun _ _ i _ _ _ => if i=5 then 1 else 0
  service := fun _ _ _ _ _ => 0
  moving := fun _ _ _ a _ _ _ => a
  oldCost := fun _ => 0
  alpha := 1
  forecastInterval := 0
  observed := ⟨1,origin,origin⟩
  forecast := fun _ => ⟨2,origin,origin⟩
  count := fun _ => 1
def plan : Plan index := ⟨⟨0,1,2⟩,fun _ => ⟨0,1,2⟩⟩

theorem accepted : (model index).accepts input := by
  refine ⟨by decide,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · simp [Branch,input,index]
  · intro v
    refine ⟨?_,?_⟩
    · simp [legal,input,update]
    · intro l b
      simp [input,List.filter]
      split <;> simp
  · intro v z i pos s t
    simp [timing,input]
    split <;> simp
  · intro v w ne
    exact (ne (Subsingleton.elim (α:=Fin 1) v w)).elim
  · simp [fresh,input,Person,index]
  · intro h
    simp [fresh,input,Person,index]

theorem step (v : V index) : nextFleet false input plan.current v = ⟨origin,∅,[]⟩ := by
  have hv : v = 0 := Subsingleton.elim (α:=Fin 1) _ _
  subst v
  norm_num [nextFleet,issue,input,plan,advance,timing,update,Person,index]

theorem feasible : (model index).feasible input plan := by
  constructor
  · refine ⟨by decide,by decide,by decide,?_⟩
    intro v
    have hv : v = 0 := Subsingleton.elim (α:=Fin 1) _ _
    subst v
    norm_num [issue,input,plan,legal,update,Person,index]
  · intro h
    refine ⟨by exact le_rfl,by exact Nat.lt_succ_self 1,?_,?_⟩
    · rw [step]
      exact le_rfl
    · intro v
      have hv : v = 0 := Subsingleton.elim (α:=Fin 1) _ _
      subst v
      rw [step]
      unfold issue
      rw [step]
      norm_num [input,plan,legal,update,Person,index]

theorem rejected (x : (submitted index).Raw input) : ¬ (submitted index).feasible input x := by
  intro ok
  have mismatch := (ok.1 0).1
  have bad := congrArg (fun l : List (Stop index × ℝ) => l.map Prod.snd) mismatch
  change [((0 : ℝ) + 0)] = [(1 : ℝ) + 0] at bad
  norm_num at bad
end TravelIndex

open TravelIndex
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  obtain ⟨x,ok,_,_⟩ := ((h index).2 input accepted plan _).mp ⟨plan,feasible,rfl,rfl⟩
  exact rejected x ok
#print axioms verified
end
