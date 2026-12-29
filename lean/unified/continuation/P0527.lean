import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace DispatchOrigin
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- The first result applies to any actual arrival law. The fixed public
   interface also admits the deterministic trace below through its abstract
   law predicates. This is not a construction of a Poisson process. -/
theorem forced {q : Parameter} (a : Input q) (y : Plan q)
    (h : (submitted q).feasible a y) (w : q.World) :
    y.locX w 0 = 0 ∧ y.locY w 0 = 0 := h.1 w

abbrev p : Parameter := ⟨Unit⟩
def d : Input p where
  arrivalRate := 1
  meanService := 1
  area := 1
  arrival := fun _ n => n
  duration := fun _ _ => 1
  jobX := fun _ _ => 1
  jobY := fun _ _ => 0
  inside := fun a b => 1 ≤ a ∧ a ≤ 2 ∧ 0 ≤ b ∧ b ≤ 1
  expect := fun f => f ()
  almostSure := fun f => f ()
  unitSpeedOrWaiting := fun a b => ∀ t, a t = a 0 ∧ b t = b 0
  boundedConvexArea := fun region s => s = 1 ∧ region = (fun a b => 1 ≤ a ∧ a ≤ 2 ∧ 0 ≤ b ∧ b ≤ 1)
  poissonArrivals := fun r a => r = 1 ∧ ∀ i, a () i = (i:ℝ)
  uniformIndependent := fun region a b => ∀ i, region (a () i) (b () i)
  iidService := fun m a => ∀ i, a () i = m
  visibleReal := fun _ f => ∀ w, f w = f ()
  visibleEvent := fun _ f => ∀ w, f w ↔ f ()
  limitMean := fun f => f 0
  converges := fun f => ∀ i, f i = f 0
def x : Plan p := ⟨fun _ n => n, fun _ n => n, fun _ _ => 1, fun _ _ => 0⟩
theorem legal : (model p).accepts d := by
  norm_num [model,d,p]
theorem good : (model p).feasible d x := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,⟨fun i => ⟨i,rfl⟩,fun _ _ h => h⟩,?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  · refine ⟨fun _ => ⟨le_rfl,fun _ _ => ⟨rfl,rfl⟩⟩,?_⟩
    intro i
    simp [x,d]
  · intro t _
    refine ⟨by norm_num [x,d],?_⟩
    intro u _
    simpa [x] using sq_nonneg (u-t)
  · intro i
    simp [d,x]
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  exact one_ne_zero (forced d x h ()).1
end
end DispatchOrigin

open DispatchOrigin
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
