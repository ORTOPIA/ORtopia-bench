import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace PricePath
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- The public feasible graph contains all bounded price paths. The submitted
   auxiliary stationary policy necessarily gives equal prices whenever the
   same reference price occurs twice. No optimality claim is needed. -/
abbrev p : Parameter := ()
def d : Input p := ⟨0,1,1/2,1/2,2,1,1,1/2⟩
def x : Plan p := fun n => if n = 0 then 0 else 1
theorem legal : (model p).accepts d := by norm_num [model,valid,d]
theorem good : (model p).feasible d x := by
  intro n
  by_cases hn : n = 0 <;> norm_num [x,d,hn]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x) : False := by
  change y.1 = x at he
  have h₀ := h.2.2.2.2.1 0
  have h₁ := h.2.2.2.2.1 1
  change y.1 0 = y.2.1 d.initial at h₀
  change y.1 1 = y.2.1 (d.memory*d.initial+(1-d.memory)*y.1 0) at h₁
  rw [he] at h₀ h₁
  norm_num [d,x] at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)
end
end PricePath

open PricePath
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
