"""Unit mass at the first demand for the conditional allocation interface.

The reference indexes demand k+1 by k. Both allocation conventions serve
a single customer in full. Prove that *no* convention has the same graph
if a submitted service constraint excludes this plan. In particular an
unknown result can never resolve either convention on its own.
"""


def applicable(compiled):
    return (compiled.get("observe") == "x"
            and compiled.get("raw_type") in {"(GPlan p)", "(AllocationVariants.Plan p)"}
            and "AllocationVariants.Input.mass" in compiled.get("feasible", ""))


def source(prefix):
    return """import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
""" + prefix + """
open AllocationVariants
open scoped BigOperators

private def mass0 (k : Nat) : ℝ := if k = 0 then 1 else 0

private theorem unitBound (n : Nat) : (∑ i : Fin n, mass0 i.val) ≤ 1 := by
  cases n with
  | zero => norm_num
  | succ n => rw [Fin.sum_univ_succ]; simp [mass0, Fin.succ]

private theorem unitSeries : series mass0 = 1 := by
  let f : Nat → ℝ := fun n => ∑ i : Fin n, mass0 i.val
  have hi : ∀ y ∈ Set.range f, y ≤ 1 := by
    rintro _ ⟨n,rfl⟩
    exact unitBound n
  have attained : (1:ℝ) ∈ Set.range f := ⟨1, by simp [f, mass0, Fin.sum_univ_succ]⟩
  exact le_antisymm (csSup_le ⟨1,attained⟩ hi) (le_csSup ⟨1,hi⟩ attained)

private def point : Input 1 := ⟨fun _ _ => 0, 1, 1, mass0, 1⟩
private def route : Plan 1 := {[0]}

private theorem legal : accepts point := by
  have mean (k : Nat) : mass0 k * ((k+1 : Nat):ℝ) = mass0 k := by
    by_cases h : k = 0 <;> simp [mass0, h]
  unfold point
  refine ⟨by decide, zero_le_one, zero_le_one, le_rfl, ?_, unitBound, unitSeries, ?_, ?_⟩
  · intro k
    by_cases h : k = 0 <;> simp [mass0, h]
  · simpa only [mean] using unitBound
  · simpa only [mean] using unitSeries

private theorem served (r : AllocationRule) : (model r 1).feasible point route := by
  have service : continuation r point 1 1 = 1 := by
    rw [continuation]
    have eq : (fun k => mass0 k * (min (1:ℝ) ((k+1 : Nat):ℝ) / ((k+1 : Nat):ℝ))) = mass0 := by
      funext k
      by_cases h : k = 0 <;> simp [mass0,h]
    exact (congrArg series eq).trans unitSeries
  constructor
  · intro s hs
    have heq : s = [0] := Finset.mem_singleton.mp hs
    subst s
    exact ⟨by simp, by simp, service.ge⟩
  · intro j
    have h : j = 0 := Subsingleton.elim _ _
    rw [Finset.filter_eq_self.mpr]
    · exact Finset.card_singleton _
    · intro s hs
      have heq : s = [0] := Finset.mem_singleton.mp hs
      simp [heq, h]

def finding : Pilot.Finding (∃ r : AllocationRule,
    ∀ p, PlanGraph.Equivalent (model r p) (submitted p)) := by
  first
  | ortopia_try 420000 =>
    apply Pilot.Finding.different
    rintro ⟨r,h⟩
    refine PlanGraph.refOnly (a := model r 1) (b := submitted 1)
      point route legal (served r) ?_ (h 1)
    rintro ⟨y, hy, hp, _⟩
    change y = route at hp
    subst y
    dsimp only [submitted] at hy
    first
    | have invalid := hy.2.1 [0] (Finset.mem_singleton_self _)
      norm_num [List.foldr, point, mass0] at invalid
    | have invalid := hy.1 [0] (Finset.mem_singleton_self _)
      norm_num [List.foldr, point, mass0] at invalid
    | have invalid := hy [0] (Finset.mem_singleton_self _)
      norm_num [List.foldr, point, mass0] at invalid
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
