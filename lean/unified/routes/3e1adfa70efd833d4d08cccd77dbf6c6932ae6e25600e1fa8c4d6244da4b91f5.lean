import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Care CompleteCareAction
def candidate (p : GParam) (live : Bool) :=
  {submitted p with feasible := fun d x => raw d x ∧ (live = true → closure d x)}
def reference (p : GParam) (live : Bool) :=
  {gold p with feasible := fun d b => (gold p).feasible d b ∧
    (live = true → closure d (encode d b))}
theorem exactDomain {p : GParam} {d : Input p} {x : Data p} (h : raw d x) :
    closure d x ↔ closure d (encode d x.1) := by
  have eq : dom x = member d := funext fun z => propext ((links h).domain z)
  unfold Care.closure
  rw [eq]
  rfl
theorem result (p : GParam) (live : Bool) :
    Equivalent (reference p live) (candidate p live) ∧
    (∀ d (x : Data p), (candidate p true).feasible d x ↔
      (submitted p).feasible d x ∧ wellFormed d x) := by
  refine ⟨?_,fun d x => ?_⟩
  · apply equivalentOfTransfers
    · rfl
    · intro d hd b h
      have hx := complete hd h.1
      exact ⟨encode d b,⟨hx,fun e => (exactDomain hx).mpr (h.2 e)⟩,rfl,(Care.accepted hx).2⟩
    · intro d _ x h
      have hx := Care.accepted h.1
      exact ⟨x.1,⟨hx.1,fun e => (exactDomain h.1).mp (h.2 e)⟩,rfl,hx.2.symm⟩
  · rw [frozen]
    exact and_congr Iff.rfl ⟨fun f => f rfl,fun f _ => f⟩
end R15
end
#check R15.result
#print axioms R15.result
