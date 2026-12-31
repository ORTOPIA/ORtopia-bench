import PlanGraph
import Submission
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Reflector
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {p : Parameter} {d : Input p}
abbrev Buffer (p : Parameter) := Fin p.nBuffer
def base (d : Input p) (i : Buffer p) :=
  if i = d.upstream then d.beta d.upstream else d.beta i - d.routing i * d.beta d.upstream
def box (d : Input p) (x : Plan p) := ∀ z : Buffer p → ℝ, (∀ j, 0 ≤ z j) →
  ∀ i, base d i - d.eta i ≤ x.action z i ∧ x.action z i ≤ base d i
def unregulated (d : Input p) (x : Plan p) (w : p.World) (i : Buffer p) (t : ℝ) :=
  d.initial i + d.noise w t i - d.integral t (fun s => x.action (d.stateOf x.action w s) i) -
  d.routing i * d.pushOf x.action w t d.upstream
def deficit (f : ℝ → ℝ) (t : ℝ) : Set ℝ := {b | ∃ s, 0 ≤ s ∧ s ≤ t ∧ max (-f s) 0 = b}
def Maximum (f y : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t → IsLUB (deficit f t) (y t)
/-- The reflection primitive is supplied by the input. Its running supremum
is evaluated on the pre-reflection path after upstream correction.
Local continuity and support belong to this primitive, not the policy. -/
structure Law (d : Input p) : Prop where
  mono : ∀ {A B : p.World → Prop}, d.almostSure A → (∀ w, A w → B w) → d.almostSure B
  causal : ∀ x : Plan p, d.measurablePolicy x.action → box d x →
    d.nonanticipating (d.stateOf x.action) ∧ d.nonanticipating (d.pushOf x.action)
  solver : ∀ x : Plan p, d.measurablePolicy x.action → box d x →
    d.almostSure (fun w => ∀ i, let f := unregulated d x w i
                                 let y := fun t => d.pushOf x.action w t i
                                 f 0 = d.initial i ∧ Maximum f y ∧ d.continuousPath y ∧
                                 (∀ t, 0 ≤ t → d.stateOf x.action w t i = f t + y t) ∧
                                 d.incrementMass y (fun t => 0 ≤ t ∧ f t + y t > 0) = 0)
theorem starts {f y : ℝ → ℝ} (e : 0 ≤ f 0) (m : Maximum f y) : y 0 = 0 := by
  apply le_antisymm
  · apply (m 0 le_rfl).2
    rintro b ⟨s,hs,hs',rfl⟩
    rw [le_antisymm hs' hs]
    exact max_le (neg_nonpos.mpr e) le_rfl
  · have h := (m 0 le_rfl).1 (show max (-f 0) 0 ∈ deficit f 0 from ⟨0,le_rfl,le_rfl,rfl⟩)
    exact (le_max_right _ _).trans h
theorem monotone {f y : ℝ → ℝ} (m : Maximum f y)
    (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : t ≤ u) : y t ≤ y u := by
  apply (m t ht).2
  rintro b ⟨s,hs,hs',rfl⟩
  exact (m u (ht.trans hu)).1 ⟨s,hs,hs'.trans hu,rfl⟩
theorem reflected {f y : ℝ → ℝ} (m : Maximum f y) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t + y t := by
  have h := (m t ht).1 (show max (-f t) 0 ∈ deficit f t from ⟨t,ht,le_rfl,rfl⟩)
  linarith [le_max_left (-f t) (0:ℝ)]
theorem baseEq (ok : (model p).accepts d) (i : Buffer p) :
    base d i = d.beta i - d.routing i * d.beta d.upstream := by
  unfold base
  by_cases e : i = d.upstream
  · subst i
    simp [ok.2.2.1.1]
  · exact if_neg e
theorem constraints (ok : (model p).accepts d) (law : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨policy,bound,_⟩
    refine ⟨policy,?_⟩
    change box d x
    simpa only [box,baseEq ok] using bound
  · rintro ⟨policy,bound⟩
    change box d x at bound
    have good := law.solver x policy bound
    refine ⟨policy,?_,law.causal x policy bound,law.mono good ?_,law.mono good ?_⟩
    · simpa only [box,baseEq ok] using bound
    · intro w hw i
      rcases hw i with ⟨initial,m,hc,formula,support⟩
      have hy := starts (initial.symm ▸ (ok.2.1 i).1) m
      refine ⟨?_,hy,hc,monotone m,?_⟩
      · have step := formula 0 le_rfl
        dsimp only at step
        rw [hy,add_zero,initial] at step
        exact step
      · refine Eq.trans ?_ support
        apply congrArg (d.incrementMass (fun t => d.pushOf x.action w t i))
        funext t
        by_cases ht : 0 ≤ t
        · rw [formula t ht]
        · simp [ht]
    · intro w hw t ht i
      rcases hw i with ⟨_,m,_,formula,_⟩
      rw [formula t ht]
      exact ⟨reflected m t ht,by unfold unregulated;ring⟩
theorem objective (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  dsimp only [model,submitted]
  simp only [zero_sub,neg_mul]
theorem full (d : Input p) (ok : (model p).accepts d) (v : Law d) (y : Plan p) (cost : Value p) :
    Reachable (model p) d y cost ↔ Reachable (submitted p) d y cost := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mp h,hy,(objective d x).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mpr h,hy,(objective d x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨Unit,1⟩
  let data : Input q := ⟨0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,1,1,1,fun _ _ => 1,fun _ => True,fun _ _ => True,fun _ _ _ => 0,
    fun _ _ _ _ => 1,fun _ _ _ _ => 0,fun _ => True,fun _ => True,fun _ => True,
    fun _ _ => 0,fun f => f (),fun f => f (),fun _ _ => 0,fun _ => 0⟩
  let x : Plan q := ⟨fun _ _ => 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,q,data,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [submitted]
    norm_num [q,data,x,Fin.forall_fin_succ]
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    exact one_ne_zero (hz.2.2.2.1 0).1
end
end Reflector
#print axioms Reflector.starts
#print axioms Reflector.monotone
#print axioms Reflector.reflected
#print axioms Reflector.baseEq
#print axioms Reflector.constraints
#print axioms Reflector.objective
#print axioms Reflector.full
#print axioms Reflector.separation
