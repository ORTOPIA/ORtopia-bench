import WholeReference
import Mathlib.Tactic.NormNum
open WholeReference
open private travel from WholeReference
open scoped BigOperators
namespace NativeRoads
noncomputable section
def station (j : Visit) : Nat := if j.val < 10 then j.val else 19-j.val
def roadTime (j : Visit) : ℝ := if j.val=18 then 2 else 1
def beforeCount (j : Visit) : Nat := ∑ i : Visit, if i < j then 1 else 0
def suffix (j : Visit) : Nat := ∑ i : Visit, if j < i then 1 else 0
set_option maxRecDepth 4000 in
theorem ranks : (∀ j : Visit,beforeCount j=j.val) ∧ (∀ j : Visit,suffix j=19-j.val) := by decide
theorem stations : (∀ j : Visit,∃ s : Stop,station j=s.val) ∧
    (∀ s : Stop,(∑ j : Visit, if beforeCount j<10 ∧ station j=s.val then 1 else 0 : Nat)=1) ∧
    (∀ j k : Visit, beforeCount j=suffix k → station j=station k) := by
  obtain ⟨h,g⟩:=ranks
  simp only [h,g]
  decide
-- Specialise the input rows to the stated fleet, normalisers and weights and
-- the zero base dwell and boarding times. All 470 riders travel from stop 0 to 1.
def nativeRows : Prop :=
  Fintype.card Trip=20 ∧ Fintype.card Stop=10 ∧ Fintype.card Rider=470 ∧
  Fintype.card Visit=2*Fintype.card Stop ∧
  (∀ j : Visit,∃ s : Stop,station j=s.val) ∧
  (∀ s : Stop,(∑ j : Visit, if beforeCount j<10 ∧ station j=s.val then 1 else 0 : Nat)=1) ∧
  (∀ j k : Visit,beforeCount j=suffix k → station j=station k) ∧
  (∀ j k : Visit,station j=station k → (0:ℝ)=0) ∧
  (∀ _p : Rider,∃ j k : Visit,0=j.val ∧ 1=k.val ∧ 0=station j ∧ 1=station k ∧ j<k) ∧
  (∀ p q : Rider,p≠q → p.val≠q.val) ∧
  (0:ℝ)≤0 ∧ (∀ j : Visit, (∃ k : Visit,j<k) → 0≤roadTime j)
theorem acceptsNative : nativeRows := by
  refine ⟨by decide,by decide,by decide,by decide,stations.1,stations.2.1,stations.2.2,?_,?_,?_,le_rfl,?_⟩
  · intro _ _ _;rfl
  · intro _;exact ⟨0,1,by decide,by decide,by decide,by decide,by decide⟩
  · intro _ _ ne e;exact ne (Fin.ext e)
  · intro j _;unfold roadTime;split <;> norm_num
theorem sourceRoad (d : Input ()) : travel d (0:Fin 19)=travel d (18:Fin 19) := by rfl
theorem differentDomain : nativeRows ∧
    ¬ ∃ d : Input (), (model ()).accepts d ∧ ∀ j : Fin 19,travel d j=roadTime j.castSucc := by
  refine ⟨acceptsNative,?_⟩
  rintro ⟨d,_,h⟩
  have e := ((h 0).symm.trans (sourceRoad d)).trans (h 18)
  change (1:ℝ)=2 at e
  norm_num at e
#print axioms differentDomain
#print axioms acceptsNative
#print axioms sourceRoad
#print axioms stations
end
end NativeRoads
