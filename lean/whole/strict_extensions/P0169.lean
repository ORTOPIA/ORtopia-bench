import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Gas
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
def p : Parameter := ⟨0, fun _ => 0, 1, 0⟩
def d : Input p where
 peak := fun _ => 0
 dayPeriod := fun _ => 0
 daySegments := fun _ => ∅
 regulatedPrice := 0
 liquidity := 1
 demand := fun _ _ => 1
 spotPrice := fun _ _ => 0
 forwardPrice := fun _ _ _ => 0
 gasPrice := fun _ _ => 1
 profitFloor := fun _ => -1
 maxLoss := 1
 coalPrice := fun _ => 0
 nuclearPrice := fun _ => 0
 gas := Finset.univ
 coal := ∅
 nuclear := ∅
 minGeneration := fun _ => 1
 maxGeneration := fun _ => 1
 upTime := fun _ => 1
 downTime := fun _ => 1
 intercept := fun _ => 1
 slope := fun _ => 0
 scheduled := fun _ _ _ => true
 available := fun _ _ _ => true
 initialHolding := fun _ _ _ => 0
 initialGas := fun _ => 0
 initialCommit := fun _ _ => true
 tradeLimit := fun _ _ _ _ => 0
 holdingLimit := fun _ _ _ _ => 0
def x : Plan p where
 trade := fun _ _ _ _ => 0
 gasTrade := fun _ _ => 1
 spot := fun _ _ => 0
 power := fun _ _ _ => 1
 commit := fun _ _ _ => true
local instance : IsEmpty (Fin p.days) := inferInstanceAs (IsEmpty (Fin 0))
local instance : IsEmpty (Fin p.extraPeriods) := inferInstanceAs (IsEmpty (Fin 0))
local instance : Unique (Fin (Nat.succ p.extraPeriods)) := inferInstanceAs (Unique (Fin 1))
local instance (a : Period p) : Unique (Fin (Nat.succ (p.extraSegments a))) := inferInstanceAs (Unique (Fin 1))
theorem zeroSeg (a : Period p) : p.extraSegments a = 0 := rfl
theorem ok : (model p).accepts d ∧ externalInputs p d (fun _ _ => 0) (fun _ => 1)
 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => (0,0)) := by
  norm_num [model,legal,externalInputs,p,d]
theorem reference : (model p).feasible d x := by
  change feasible d x
  norm_num [feasible, d, x, p, holding, priorHolding, gasCost, fuelUse, bit,
     periodProfit,segmentProfit,electricityCost,Gen, Period, Segment, Fintype.sum_unique, Fin.forall_fin_succ,zeroSeg]
abbrev pairs := submittedPairs p d (fun _ _ => 0) (fun _ => 1)
 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => (0,0))
theorem empty : ¬ ∃ y v, pairs y v := by
  rintro ⟨y,v,u,h,_,_⟩
  have g0 := h.2.2.1 0 0
  have g1 := h.2.2.1 0 1
  have f0 := h.2.2.2.1 0 0
  have f1 := h.2.2.2.1 0 1
  have fuel := h.2.2.2.2.2.1 0 0 0
  have e0 := h.2.2.2.2.2.2.2.2.1 0 0
  have e1 := h.2.2.2.2.2.2.2.2.1 0 1
  have cost := h.2.2.2.2.2.2.2.2.2.1 0 0
  have s := h.2.2.2.2.2.2.2.2.2.2.1 0 0
  have a := h.2.2.2.2.2.2.2.2.2.2.2.1 0
  rw [Fintype.sum_unique] at f0 f1
  have af := a.1
  rw [Fintype.sum_unique] at af
  have af2 := a.2
  norm_num [d,p,zeroSeg,Fin.sum_univ_two,Fintype.sum_unique] at g0 g1 f0 f1 fuel e0 e1 cost s af af2
  linarith only [g0,g1,f0,f1,fuel,e0,e1,cost,s,af,af2]
theorem noObservationCanRestore :
    ¬ ( (∃ x, (model p).feasible d x) ↔ ∃ y v, pairs y v ) :=
  fun h => empty (h.mp ⟨_,reference⟩)
theorem noDecoder {Y : Type} {q : Y → ℝ → Prop} (miss : ¬∃ y v, q y v)
    (decode : Y → Plan p) :
    ¬ (∀ z : Plan p, ∀ v : ℝ,
      (∃ y, q y v ∧ decode y = z) ↔
      (∃ r, (model p).feasible d r ∧ (model p).observe d r = z ∧ (model p).value d r = v)) := by
  intro h
  obtain ⟨y,hq,_⟩ := (h x _).mpr ⟨x,reference,rfl,rfl⟩
  exact miss ⟨y,_,hq⟩
def allDecoders := @noDecoder _ pairs empty
end
end Gas
#print axioms Gas.ok
#print axioms Gas.reference
#print axioms Gas.empty
#print axioms Gas.noObservationCanRestore
#print axioms Gas.allDecoders

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ x, (WholeReference.model p).feasible d x) ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 ∧ ¬ ∃ y v, submittedPairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 y v :=
  ⟨Gas.p,Gas.d,Gas.ok.1,⟨_,Gas.reference⟩,_,_,_,_,_,_,_,_,_,Gas.ok.2,Gas.empty⟩
#print axioms extensionWitness
