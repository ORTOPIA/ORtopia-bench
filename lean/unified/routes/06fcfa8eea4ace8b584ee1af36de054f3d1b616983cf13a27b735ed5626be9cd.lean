import Proof
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open WholeReference
namespace Audit167
abbrev p : GParam := ⟨0,1,1,0,1,0,1,1⟩
def d (s : ℝ) : GInput p := {
  duration := s
  busGenerators := fun _ => ∅
  busWinds := fun _ => {0}
  busStores := fun _ => ∅
  busLoads := fun _ => {0}
  fromBus := fun _ => 0
  toBus := fun _ => 0
  referenceBus := 0
  costVertex := fun _ _ => 0
  powerVertex := fun _ _ => 0
  lostLoadCost := 1
  excessCost := 0
  upTime := fun _ => 1
  downTime := fun _ => 1
  minPower := fun _ => 0
  maxPower := fun _ => 0
  upRamp := fun _ => 0
  downRamp := fun _ => 0
  startRamp := fun _ => 0
  stopRamp := fun _ => 0
  initialCommit := fun _ => false
  initialPower := fun _ => 0
  historyStartup := fun _ _ => 0
  historyShutdown := fun _ _ => 0
  windAvailable := fun _ _ => 1
  demand := fun _ _ => 1
  chargeEfficiency := fun _ => 1
  dischargeEfficiency := fun _ => 1
  chargeLimit := fun _ => 0
  dischargeLimit := fun _ => 0
  minState := fun _ => 0
  maxState := fun _ => 0
  initialState := fun _ => 0
  susceptance := fun _ => 0
  flowLimit := fun _ => 0
}
def x (k : Period p) : GPlan p :=
 ⟨fun _ _ => false,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,
  fun _ t => if t = k then 0 else 1,fun _ t => if t = k then 1 else 0,
  fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ t => if t = k then 1 else 0,fun _ _ => 0⟩
def rawValue (z : GPlan p) : ℝ := 1*z.shed 0 0 + 2*z.shed 0 1
theorem result :
    (∀ s : ℝ, 0 < s → (WholeReference.model p).accepts (d s) ∧
      ∀ k, (submitted p).feasible (d s) (x k)) ∧
    ¬ ∃ s : ℝ, ∀ k, (submitted p).value (d s) (x k) = rawValue (x k) := by
  constructor
  · intro s hs
    refine ⟨by norm_num [WholeReference.model,legal,d,p,Gen,Store,hs,Fin.forall_fin_succ],?_⟩
    intro k
    apply (History.same (d s) (x k)).mp
    change WholeReference.feasible (d s) (x k)
    revert k
    norm_num [feasible,d,x,p,Period,Gen,Store,Line,Bus,Fin.forall_fin_succ, Fin.sum_univ_succ]
  · rintro ⟨s,h⟩
    have a : (WholeReference.model p).value (d s) (x 0) = rawValue (x 0) := h 0
    have b : (WholeReference.model p).value (d s) (x 1) = rawValue (x 1) := h 1
    have cost (k : Period p) : (WholeReference.model p).value (d s) (x k) = s := by
      change (∑ t : Fin 2, s * ((∑ g : Gen p, ∑ j : Fin 1, 0 * (x k).weight g j t) +
         ∑ b : Fin 1, (1 * (x k).shed b t + 0 * (x k).excess b t))) = s
      revert k
      norm_num [x,p,Period,Gen,Store,Line,Bus,Fin.forall_fin_succ,Fin.sum_univ_succ]
    rw [cost] at a b
    norm_num [rawValue,x,p,Period] at a b
    linarith
end Audit167
end
#check Audit167.result
#print axioms Audit167.result
