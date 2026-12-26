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
set_option linter.unusedVariables false
abbrev p : Parameter := ⟨1,1,2,2,fun _ => 1⟩
def rest : Itinerary p := ⟨fun _ _ => 0,fun _ _ => 0⟩
def d : Input p where
  storage := fun _ => 1
  tripTime := fun _ => 1
  vehicleCapacity := 1
  work := 1
  day := 2
  demand := fun o _ => 1 + (o.val:ℝ)
  prob := fun _ => 1/2
  discount := 0
  deliveryReward := fun _ => ⟨1,[],0⟩
  holding := fun _ => ⟨0,[],0⟩
  shortage := fun _ => ⟨0,[],0⟩
  visitCost := fun _ => 1
  initial := fun _ => false
  policy := fun _ => rest
  simLength := fun _ => 1
  priorWeight := fun _ _ => 1
  prior := fun _ _ _ => 1/2
def x : Plan p := fun _ => ⟨fun _ _ _ => 1,fun _ => 1,fun _ => rest⟩
theorem lawful (s : State p) : allowed d s rest := by
  simp [allowed,d,p,rest,total,C,V,Fin.sum_univ_one,stock]
  all_goals intro c; split <;> norm_num
theorem ok : (model p).accepts d := by
  have hi : Function.Injective d.demand := by
    intro i j h
    have e := congrFun h (0 : C p)
    simp [d] at e
    exact Fin.ext e
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,hi,?_,?_,lawful⟩
  all_goals norm_num [d,p,ordered,O,A,Fin.sum_univ_two]
theorem g (s : State p) (a : Itinerary p) : gain d (fun _ => 1) s a = 1 - (a.visits 0 0:ℝ) := by
  simp [gain,count,immediate,tariff,interpolate,d,p,C,V,Fin.sum_univ_one]
theorem best (s : State p) : improvedOK d (fun _ => 1) s rest := by
  refine ⟨lawful s,?_⟩
  intro a ha
  rw [g,g]
  have hz : rest.visits 0 0 = 0 := rfl
  rw [hz]
  constructor
  · simp
  intro h
  left
  have hv : a.visits 0 0 = 0 := by simpa using h
  have hq := ha.2.1 0 0
  rw [hv,Nat.cast_zero,mul_zero] at hq
  have he : a.quantity 0 0 = 0 := le_antisymm hq.2 hq.1
  have ae : a = rest := by
    have av : a.visits = rest.visits := by
      funext c v
      rw [Subsingleton.elim c 0,Subsingleton.elim v 0]
      exact hv
    have aq : a.quantity = rest.quantity := by
      funext c v
      rw [Subsingleton.elim c 0,Subsingleton.elim v 0]
      exact he
    cases a
    simp_all only [rest,Itinerary.mk.injEq]
  rw [ae]
theorem legal : (model p).feasible d x := by
  intro u
  constructor
  · intro c s k
    constructor
    · intro n q hn
      simp [immediate,tariff,interpolate,d,x]
    · refine ⟨0,0,?_,?_⟩
      · simp [localOK,stock,d]
        split <;> norm_num
      · simp [immediate,tariff,interpolate,d,x]
  intro s
  refine ⟨?_,?_,best s⟩
  · intro a _
    simp [allocationValue,x,p,C,Fin.sum_univ_one]
  · refine ⟨fun c => ⟨0,by simp⟩,?_,?_⟩
    · simp [allocationOK,d,p]
    · simp [allocationValue,x,p,C,Fin.sum_univ_one]
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,_,_,hy⟩ := ((h p).2 d ok x _).mp ⟨x,legal,rfl,rfl⟩
  have bad := congrFun (congrFun hy (0 : U p)) d.initial
  change (0:ℝ) = gain d (fun _ => 1) d.initial rest at bad
  rw [g] at bad
  simp [rest] at bad
theorem separation : (model p).accepts d ∧
    (∃ a, (model p).feasible d a ∧ (model p).value d a 0 d.initial = 1) ∧
    (∀ y, (submitted p).value d y 0 d.initial = 0) := by
  refine ⟨ok,⟨x,legal,?_⟩,fun _ => rfl⟩
  change gain d (fun _ => 1) d.initial rest = 1
  rw [g]
  simp [rest]
#print axioms R14.separation
#check R14.separation
end R14
end
#print axioms R14.different
#check R14.different

