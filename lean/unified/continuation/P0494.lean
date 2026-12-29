import Submission
import WholeReference
import PlanGraph

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Counterexample0494

open WholeReference
open Classical
open scoped BigOperators

noncomputable section

private abbrev cfg : Parameter := ⟨1, 1, 1, 1⟩

-- One customer lives at the origin, and the empty split creates no delivery tasks.
private def dat : Input cfg where
  owner := fun _ => 0
  home := fun _ _ => 0
  radius := fun _ => 1
  serviceRadius := fun _ => 0
  window := fun _ => (0, 1)
  park := fun _ => Set.univ
  service := fun _ => 1
  split := fun _ _ => []
  quantity := fun _ => 1
  fleet := 1
  capacity := 1
  speed := 1
  fixedCost := fun _ => 1
  distance := fun _ _ => 0
  rate := fun _ _ => 1
  weights := fun _ => 1

private def sol : Plan cfg where
  locations := fun _ _ => 0
  routes := fun _ => none

private theorem legal : domain dat := by
  refine ⟨one_pos, zero_le_one, fun _ => zero_le_one,
    fun _ _ => ⟨le_rfl, zero_le_one⟩,
    fun _ => zero_le_one, fun _ => ⟨zero_le_one, le_rfl⟩,
    fun _ => zero_le_one, fun _ => rfl, ?_⟩
  intro a ha
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  intro c hc
  refine ⟨one_pos, ?_⟩
  intro w hw
  change w ∈ ([] : List Window) at hw
  cases hw

private theorem singleGroup (b : Allocation cfg) (j : Record cfg) :
    (Finset.univ.filter (fun k : Record cfg => b k = b j)) = {j} := by
  apply Finset.ext
  intro k
  have h : k = j := Subsingleton.elim _ _
  subst k
  exact iff_of_true
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (Finset.mem_singleton.mpr rfl)

private theorem centerEq (b : Allocation cfg) (j : Record cfg) (i : Fin cfg.dim) :
    (((Finset.univ.filter (fun k : Record cfg => b k = b j)).card : ℝ) * b j i =
      ∑ k ∈ Finset.univ.filter (fun k : Record cfg => b k = b j), dat.home k i) ↔
      b j i = dat.home j i := by
  rw [singleGroup b j, Finset.card_singleton, Nat.cast_one, one_mul,
    Finset.sum_singleton]

private theorem assigned : assignment dat sol.locations := by
  constructor
  · intro j
    constructor
    · change (∑ _i : Fin cfg.dim, ((0 : ℝ) - 0) ^ 2) ≤ (1 : ℝ) ^ 2
      simpa only [sub_self, zero_pow (by decide : (2 : Nat) ≠ 0),
        Finset.sum_const_zero, one_pow] using (zero_le_one : (0 : ℝ) ≤ 1)
    · intro c hc
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
      exact le_rfl
  · intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    intro g i
    exact (centerEq sol.locations j i).mpr rfl

private theorem optimal : selected dat sol.locations := by
  refine ⟨assigned, ?_⟩
  intro b hb
  have heq : b = sol.locations := by
    funext j i
    have hm : b j ∈ sites b :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    exact (centerEq b j i).mp (hb.2 (b j) hm i)
  subst b
  exact ⟨le_rfl, fun _ => le_rfl⟩

private theorem noTask (a : Allocation cfg) (u : WholeReference.Task cfg)
    (hu : u ∈ tasks dat a) : False := by
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨i, hi, _⟩ := Finset.mem_image.mp hc
  have hlt := Finset.mem_range.mp hi
  change i < 0 at hlt
  exact Nat.not_lt_zero i hlt

private theorem idle : runs dat sol := by
  refine ⟨?_, ?_, ?_⟩
  · change (∑ _k : Locker cfg, (0 : Nat)) ≤ 1
    simpa only [Finset.sum_const_zero] using (Nat.zero_le 1)
  · intro k r hr
    change (none : Option (Route cfg)) = some r at hr
    cases hr
  · intro u hu
    exact (noTask sol.locations u hu).elim

-- Every submitted lift requires a locker with service radius at least one.
private theorem impossible (x : (submitted cfg).Raw dat)
    (hx : (submitted cfg).feasible dat x) : False := by
  obtain ⟨k, _, _, _, hbad⟩ := (hx.1 (0 : Fin 1)).1
  change (1 : ℝ) ≤ 0 at hbad
  exact (not_le_of_gt one_pos) hbad

private theorem different :
    ¬ PlanGraph.Equivalent (WholeReference.model cfg) (submitted cfg) := by
  refine PlanGraph.refOnly (a := WholeReference.model cfg)
    (b := submitted cfg) dat sol legal ⟨optimal, idle⟩ ?_
  intro h
  obtain ⟨x, hx, _, _⟩ := h
  exact impossible x hx

end

end Counterexample0494

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact Counterexample0494.different (h Counterexample0494.cfg)

#print axioms verified
