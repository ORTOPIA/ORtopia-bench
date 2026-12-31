import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace ViaStops
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4200
abbrev p : Parameter := ⟨2,1⟩
def d : Input p :=
  ⟨fun u v => if u = .pickup 0 ∧ v = .drop 0 then 3 else 1,
   fun _ => 0, fun _ => 5, fun _ => 0, fun _ => 1, fun _ => 10,
   2,1,1, fun i => (i.val : ℝ) + 1,fun _ => 1⟩
def stops : List (Site p × ℝ) := [(.pickup 0,1),(.pickup 1,2),(.drop 0,3),(.drop 1,4)]
def route : Plan p := fun _ => some ⟨stops,5⟩
theorem positive (u v : Site p) : 0 < d.distance u v := by
  dsimp only [d]
  split <;> norm_num
theorem accepted : (model p).accepts d := by
  refine ⟨fun u v => (positive u v).le,fun _ => ⟨le_rfl,by norm_num [d]⟩,fun _ => zero_le_one,
    by norm_num [d],zero_le_one,fun _ => zero_lt_one,by norm_num [d],?_⟩
  intro i j h
  exact add_lt_add_right (Nat.cast_lt.mpr (show i.val < j.val from h)) (1:ℝ)
theorem feasible : (model p).feasible d route := by
  constructor
  · intro k r h
    change some _ = some r at h
    have e := Option.some.inj h
    subst r
    norm_num [legalRoute,stops,walk,link,d,distanceAt,p,Req,Site.pickup.injEq,Site.drop.injEq]
    decide
  · intro j
    unfold countAt
    norm_num [p,route,Fin.sum_univ_succ,Fin.sum_univ_zero]
    split <;> decide
theorem exclusion (x : (submitted p).Raw d)
    (hx : (submitted p).feasible d x) (hx' : (submitted p).observe d x = route) : False := by
  rcases x with ⟨plan,T,L,A,V⟩
  change plan = route at hx'
  subst plan
  rcases hx with ⟨met,recT,arc,_,_,_,_,_,accept,_,direct,_⟩
  have h1 : T 0 (.pickup 0) = 1 := by
    exact ((recT 0).2 (.pickup 0,1) (by simp [stops])).2.2.symm
  have h3 : T 0 (.drop 0) = 3 := by
    exact ((recT 0).2 (.drop 0,3) (by simp [stops])).2.2.symm
  have act : A 0 (.pickup 0) (.pickup 1) = 1 := by
    refine (arc 0 _ _).trans (if_pos ?_)
    exact ⟨by decide,by decide,by decide,[.source],[.drop 0,.drop 1,.sink],rfl⟩
  have nn (v : Site p) : 0 ≤ A 0 (.pickup 0) v := by
    have hv := arc 0 (.pickup 0) v
    dsimp only at hv
    rw [hv]
    split <;> norm_num
  let u := A 0 (.pickup 0) .sink + ∑ i : Fin p.requests,
    (A 0 (.pickup 0) (.pickup i) + A 0 (.pickup 0) (.drop i))
  have um : u = 0 ∨ u = 1 := by
    have h := accept 0
    simpa only [p,Fin.sum_univ_one] using h
  have ue : u = 1 := by
    rcases um with h|h
    · have a : (1:ℝ) ≤ ∑ i : Fin p.requests,
          (A 0 (.pickup 0) (.pickup i) + A 0 (.pickup 0) (.drop i)) := by
        apply le_trans (b := A 0 (.pickup 0) (.pickup 1) + A 0 (.pickup 0) (.drop 1))
        · exact act.ge.trans (le_add_of_nonneg_right (nn _))
        · exact Finset.single_le_sum (f := fun i : Fin p.requests =>
            A 0 (.pickup 0) (.pickup i) + A 0 (.pickup 0) (.drop i))
            (fun _ _ => add_nonneg (nn _) (nn _)) (Finset.mem_univ 1)
      have hu : 1 ≤ u := a.trans (le_add_of_nonneg_left (nn _))
      exact False.elim (one_ne_zero (le_antisymm (hu.trans h.le) zero_le_one))
    · exact h
  have step := direct 5 (by intro i; norm_num [d]) 0 0
  change T 0 (.drop 0) ≥ V (.pickup 0) (.drop 0) (T 0 (.pickup 0)+0) -
    V (.pickup 0) (.drop 0) 5 * (1-u) at step
  have eq := (met (.pickup 0) (.drop 0) ⟨by decide,by decide,by decide⟩ 1 zero_le_one).2
  norm_num [d] at eq
  rw [ue,h3,h1] at step
  norm_num [eq] at step
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d route accepted feasible ?_ (h p)
  rintro ⟨x,hx,hp,_⟩
  exact exclusion x hx hp
end
end ViaStops
#print axioms ViaStops.positive
#print axioms ViaStops.accepted
#print axioms ViaStops.feasible
#print axioms ViaStops.exclusion
#print axioms ViaStops.separation
