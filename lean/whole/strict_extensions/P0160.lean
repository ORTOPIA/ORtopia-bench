import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
namespace Cut
open WholeReference
noncomputable section
set_option maxHeartbeats 3000000
def p : Parameter := ⟨1,0,1⟩
def road (i j : Node p) := decide (i = 0 ∧ j = 1)
def d : Input p where
 customer := fun _ => false
 allowed := road
 chargeable := fun i => decide (i = 0)
 period := fun _ => ⟨0,by decide⟩
 travelTime := fun _ _ _ => 0
 travelDistance := fun _ _ _ => 0
 expectedEnergy := fun _ _ _ => 0
 demand := fun _ => 0
 service := fun _ => 0
 departure := fun _ => 19/20
 latestReturn := fun _ => 1
 chargeDeadline := fun _ => 1
 minBattery := fun _ => 0
 maxBattery := fun _ => 1
 initialBattery := fun _ => 1
 target := fun _ => 1
 payload := fun _ => 1
 onboardPower := fun _ => 1
 nodePower := fun i => if i = 0 then 1 else 0
 depotPower := 1
 setup := 0
def route : Route p where
 arc := road
 charge := fun _ => false
 energy := fun _ => 0
 spent := fun _ _ => 0
 time := fun _ => 19/20
 battery := fun _ => 1
 distance := fun _ => 0
 served := fun _ => 0
def ends (i : Fin (p.periods+1)) : ℝ := i.val
local instance : IsEmpty (Fin p.visits) := inferInstanceAs (IsEmpty (Fin 0))
theorem admitted : (model p).accepts d := by
  change legal d
  norm_num [legal, d, depot, terminal, road, Node,p,Fin.last,Fin.forall_fin_succ]
theorem extra : externalInputs p d 0 1 0 (fun _ => 0) (fun _ _ => 0) ends (1/10) 20 (fun _ => 0) := by
  norm_num [externalInputs,p,d,road,ends,Fin.forall_fin_succ,Fin.last]
theorem valid : (model p).feasible d (fun _ => route) := by
  refine ⟨?_,fun i h => by cases h⟩
  intro v
  change routeOk d v route
  have t : terminal p = 1 := rfl
  have o : depot p = 0 := rfl
  have empty : ∀ S : Finset (Node p), (0:Node p) ∉ S → (1:Node p) ∉ S → ∀ k ∈ S, False := by
    intro S h0 h1 k hk
    change Fin 2 at k
    fin_cases k
    · exact h0 hk
    · exact h1 hk
  unfold routeOk
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  all_goals try exact fun S h0 h1 k hk => False.elim (empty S h0 h1 k hk)
  all_goals norm_num [t,o,route,d,chargeTime,chargeOk,outflow,inflow,bit,road,Node,p,
      Fin.sum_univ_two,Fin.forall_fin_succ]
theorem separated : ¬samePairs p d 0 1 0 (fun _ => 0) (fun _ _ => 0) ends (1/10) 20 (fun _ => 0) := by
  intro eq
  obtain ⟨x,h,hx,_⟩ := ((eq admitted).2 (fun _ => route) _).mpr ⟨_,valid,rfl,rfl⟩
  change x.1 = (fun _ => route) at hx
  have a := h.2.2.2.2.2.2.2.2.2.2.1 ⟨0,by decide⟩ 0 1 rfl
  have b := (h.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0,by decide⟩ 0 1 rfl ⟨0,by decide⟩).2
  rw [hx] at a b
  have flag : ((x.2 ⟨0,by decide⟩ 0).2.2 1 ⟨0,by decide⟩) = true := by
    by_contra bad
    letI : Unique (Fin p.periods) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.sum_unique] at a
    change (if (x.2 ⟨0,by decide⟩ 0).2.2 1 ⟨0,by decide⟩ = true then (1:ℝ) else 0) = 1 at a
    norm_num at a
    exact bad a
  rw [if_pos flag] at b
  norm_num [route,ends,p] at b
end
end Cut
#print axioms Cut.admitted
#print axioms Cut.extra
#print axioms Cut.valid
#print axioms Cut.separated

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 :=
  ⟨Cut.p,Cut.d,Cut.admitted,_,_,_,_,_,_,_,_,_,Cut.extra,Cut.separated⟩
#print axioms extensionWitness
