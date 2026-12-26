import Proof
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WholeReference Classical
open private WholeReference.transfer WholeReference.chain WholeReference.startSlot WholeReference.finish WholeReference.tripFeasible WholeReference.countTrips from WholeReference
namespace Audit94
abbrev q : GParam := ⟨1,2⟩
def d : GInput q := ⟨fun _ => 2,fun _ => 1,fun _ => 0,fun _ => 1,
  fun _ _ => 0,fun _ _ => 0,2,3,1,1,1,1⟩
def r : Trip q := ⟨[(0,0)],0,1,1,1⟩
def x : GPlan q := {r}
-- Original slotData: (P-1)L < T <= PL.
def rawCalendar {p : GParam} (u : GInput p) : Prop :=
  ((p.slots : ℝ)-1)*u.slotLength < u.horizon ∧ u.horizon ≤ (p.slots : ℝ)*u.slotLength
theorem hd : (WholeReference.model q).accepts d := by
  norm_num [WholeReference.model,WholeReference.startSlot,WholeReference.finish,d,q,U,I,Fin.forall_fin_succ]
theorem hx : (WholeReference.model q).feasible d x := by
  have count (P : Trip q → Prop) : WholeReference.countTrips x P ≤ 1 := by
    unfold WholeReference.countTrips
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (show x.card ≤ 1 by simp [x])
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    have z : a = r := Finset.mem_singleton.mp ha
    subst a
    norm_num [WholeReference.tripFeasible,WholeReference.chain,WholeReference.transfer,
      WholeReference.startSlot,WholeReference.finish,r,d,q,Option.elim]
  · intro i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    have lower (P : Trip q → Prop) (h : P r) : 1 ≤ WholeReference.countTrips x P := by
      unfold WholeReference.countTrips
      refine Nat.succ_le_of_lt (Finset.card_pos.mpr ?_)
      exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h⟩⟩
    refine le_antisymm (count _) (lower _ ?_)
    simp [r]
  · intro t _ _
    exact count _
  · intro u
    exact count _
theorem result :
    (WholeReference.model q).accepts d ∧ (submitted q).accepts d ∧
    (WholeReference.model q).feasible d x ∧ (submitted q).feasible d x ∧
    ¬ rawCalendar d :=
  ⟨hd,True.intro,hx,(same d hd x).mp hx,by norm_num [rawCalendar,d,q]⟩
end Audit94
end
#check Audit94.result
#print axioms Audit94.result
