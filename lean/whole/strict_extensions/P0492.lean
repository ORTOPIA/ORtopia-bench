import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases


/- L4, first iteration. The value branch is the conjunction of componentwise
   inequalities, equivalent to the maximum test on a finite nonempty table.
   No assumption that either table was given in the manuscript is made. -/
namespace InitialValue
def stops {ι : Type} (limit : Nat) (samePolicy sameEstimates : Prop)
    (tol : ℝ) (previous updated : ι → ℝ) : Prop :=
  1 = limit ∨ samePolicy ∨ sameEstimates ∨ ∀ i, |updated i - previous i| ≤ tol

theorem initialTableMatters {ι : Type} [Nonempty ι] (updated : ι → ℝ)
    (tol : ℝ) (nonneg : 0 ≤ tol) (limit : Nat) (room : 1 < limit)
    (policy estimates : Prop) (policyChanged : ¬policy) (estimatesChanged : ¬estimates) :
    ∃ a b, stops limit policy estimates tol a updated ∧
      ¬stops limit policy estimates tol b updated := by
  refine ⟨updated, fun i => updated i + (tol + 1), ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (fun i => by simpa using nonneg)))
  · rintro (h | h | h | h)
    · exact (ne_of_lt room) h
    · exact policyChanged h
    · exact estimatesChanged h
    · obtain ⟨i⟩ := ‹Nonempty ι›
      have hi := (abs_le.mp (h i)).1
      change -tol ≤ updated i - (updated i + (tol + 1)) at hi
      linarith

/- Independent obstruction in the frozen manuscript, lines 188,194,195.
   One customer and one truck. Round trip takes one unit; two slots are
   available (work 2, day 3). A single visit delivering one unit is valid
   from empty storage of capacity one, including a full-day time window.
   In two slots the visit must occupy the first one by S2. S8 still binds
   the second departure while S8' forces that unused time to zero. -/
def physicalVisit (duration work day start delivered storage capacity : ℝ) : Prop :=
  0 < duration ∧ duration ≤ work ∧ work < day ∧ 0 ≤ start ∧
  start + duration ≤ day ∧ 0 ≤ delivered ∧ delivered ≤ storage ∧ delivered ≤ capacity

def projectedSlots (duration day z₁ z₂ u₁ u₂ : ℝ) : Prop :=
  (z₁ = 0 ∨ z₁ = 1) ∧ (z₂ = 0 ∨ z₂ = 1) ∧ z₂ ≤ z₁ ∧ z₁+z₂ = 1 ∧
  u₂ ≥ u₁ + duration*z₁ ∧ 0 ≤ u₁ ∧ u₁ ≤ day*z₁ ∧ 0 ≤ u₂ ∧ u₂ ≤ day*z₂

theorem excludesSingleTrip :
    physicalVisit 1 2 3 0 1 1 1 ∧
      ¬ ∃ z₁ z₂ u₁ u₂, projectedSlots 1 3 z₁ z₂ u₁ u₂ := by
  constructor
  · norm_num [physicalVisit]
  · rintro ⟨a,b,x,y,h⟩
    rcases h with ⟨ha,_,horder,hcount,htravel,hx,_,_,hy⟩
    rcases ha with hz|hu
    · linarith only [hz,horder,hcount]
    · linarith only [hu,hcount,htravel,hx,hy]

end InitialValue
#print axioms InitialValue.initialTableMatters
#print axioms InitialValue.excludesSingleTrip

noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace BrokenDeparture
open WholeReference
abbrev P : Parameter := ⟨1,1,2,1,fun _ => 2⟩
theorem excluded (d : GInput P) (freeArg1 : (ℝ)) (freeArg2 : ((Fin (WholeReference.Parameter.customers P)) → (Nat))) (freeArg3 : ((Fin (WholeReference.Parameter.customers P)) → (Nat))) (freeArg4 : ((Fin (WholeReference.Parameter.outcomes P)) → ((Fin (WholeReference.Parameter.customers P)) → (Nat)))) (freeArg5 : (Nat)) (freeArg6 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg7 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg8 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg9 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg10 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg11 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg12 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg13 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (y : (((Fin (WholeReference.Parameter.customers P)) → (Nat)) → ((Fin (WholeReference.Parameter.customers P)) → ((Nat) × (Nat))))) (v : (ℝ))
    (duration : d.tripTime 0 = 1) (count : (y (fun _ => 0) 0).1 = 1) :
  ¬ submittedPairs P d 2 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 y v := by
  rintro ⟨x,h,rfl,_⟩
  obtain ⟨big,z,q,u,s,t,_,_,truck,actions,_⟩ :=
    h.1 (fun _ => 0) (fun _ => Nat.zero_le _)
  have trips := (actions 0).1
  have first := (truck 0).2.2.2.2 (0 : Fin 2)
  have last := (truck 0).2.2.2.2 (1 : Fin 2)
  have step := last.2.1 0 rfl
  have lo := first.2.2.1
  have hi := last.2.2.2.1
  change (x.1 (fun _ => 0) 0).1 = 1 at count
  have hn := trips.symm.trans count
  simp only [P, Fin.sum_univ_two, Fin.sum_univ_one] at hn step hi
  rw [duration] at step
  split_ifs at hn step hi <;> norm_num at hn step hi
  linarith
def noneMade : Itinerary P := ⟨fun _ _ => 0,fun _ _ => 0⟩
def empty : Iteration P := ⟨fun _ _ _ => 0,fun _ => 0,fun _ => noneMade⟩
def D : Input P where
 storage := fun _ => 1
 tripTime := fun _ => 1
 vehicleCapacity := 1/2
 work := 2
 day := 3
 demand := fun o _ => 1+o.val
 prob := fun _ => 1/2
 discount := 0
 deliveryReward := fun _ => ⟨0,[],0⟩
 holding := fun _ => ⟨0,[],0⟩
 shortage := fun _ => ⟨0,[],0⟩
 visitCost := fun _ => 1
 initial := fun _ => false
 policy := fun _ => noneMade
 simLength := fun _ => 1
 priorWeight := fun _ _ => 1
 prior := fun _ _ _ => 1/3
theorem allowed0 (s : State P) : allowed D s noneMade := by
  simp [allowed,noneMade,D,stock,total]
  intro c; split <;> norm_num
theorem accept : (model P).accepts D := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,allowed0⟩
  all_goals try norm_num [P,D,O,ordered,A,Fin.sum_univ_succ]
  all_goals intro i j h
  all_goals have hh := congrFun h (0 : Fin 1)
  all_goals exact Fin.ext (by simpa using hh)
theorem bill (s : State P) (x : Itinerary P) :
 gain D empty.continuation s x = -(x.visits 0 0:ℝ) := by
  simp [gain,D,immediate,tariff,interpolate,count,P,C,V]
theorem full : (model P).feasible D (fun _ => empty) := by
  intro u
  refine ⟨?_,?_⟩
  · intro c s k
    refine ⟨fun n q _ => ?_,⟨0,0,?_,?_⟩⟩
    all_goals norm_num [empty,D,immediate,tariff,interpolate,localOK,stock]
    all_goals split <;> norm_num
  · intro s
    refine ⟨fun h _ => ?_,⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩,?_,?_⟩,allowed0 s,?_⟩
    · simp [allocationValue,empty]
    · norm_num [allocationOK,D,P]
    · simp [allocationValue,empty]
    · intro alt ha
      change gain D empty.continuation s alt ≤ gain D empty.continuation s noneMade ∧ _
      rw [bill,bill]
      constructor
      · simp [noneMade]
      · intro he
        left
        change -(alt.visits 0 0:ℝ) = gain D empty.continuation s noneMade at he
        rw [bill] at he
        have hz : alt.visits 0 0 = 0 := by simpa [noneMade] using he
        have hu := ha.2.1 0 0
        rw [hz,Nat.cast_zero,mul_zero] at hu
        have hq := le_antisymm hu.2 hu.1
        have : alt=noneMade := by
          cases alt with
          | mk visit qty =>
            simp only [noneMade,Itinerary.mk.injEq]
            exact ⟨by funext c v; rw [Subsingleton.elim c 0,Subsingleton.elim v 0]; exact hz,
                   by funext c v; rw [Subsingleton.elim c 0,Subsingleton.elim v 0]; exact hq⟩
        rw [this]
        rfl
theorem noBinding :
 (model P).accepts D ∧ (∃ y v, PlanGraph.Reachable (model P) D y v) ∧
 ¬ ∃ (freeArg0 : (Nat)) (freeArg1 : (ℝ)) (freeArg2 : ((Fin (WholeReference.Parameter.customers P)) → (Nat))) (freeArg3 : ((Fin (WholeReference.Parameter.customers P)) → (Nat))) (freeArg4 : ((Fin (WholeReference.Parameter.outcomes P)) → ((Fin (WholeReference.Parameter.customers P)) → (Nat)))) (freeArg5 : (Nat)) (freeArg6 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg7 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg8 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg9 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg10 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg11 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg12 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))) (freeArg13 : ((Fin (WholeReference.Parameter.customers P)) → (ℝ))),
 externalInputs P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 := by
  refine ⟨accept,⟨_,_,_,full,rfl,rfl⟩,?_⟩
  rintro ⟨freeArg0,freeArg1,freeArg2,freeArg3,freeArg4,freeArg5,freeArg6,freeArg7,freeArg8,freeArg9,freeArg10,freeArg11,freeArg12,freeArg13,h⟩
  have he := h.1.2.2.2.2.2.2.2.1
  have hi : 1 ≤ (freeArg5:ℝ) := by exact_mod_cast h.1.2.2.2.2.2.2.1
  rw [he] at hi
  norm_num [D] at hi
end BrokenDeparture
#print axioms BrokenDeparture.full
#print axioms BrokenDeparture.noBinding
#print axioms BrokenDeparture.excluded

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ x, (WholeReference.model p).feasible d x) ∧ ¬ (∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) :=
  by
    obtain ⟨ok,⟨_,_,x,h,_,_⟩,gap⟩ := BrokenDeparture.noBinding
    exact ⟨BrokenDeparture.P,BrokenDeparture.D,ok,⟨x,h⟩,gap⟩
#print axioms extensionWitness
