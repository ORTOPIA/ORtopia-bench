import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

open WholeReference
open scoped BigOperators

noncomputable section

-- One bus and one generator, with base 2 and reactive limits both equal to 2.
private abbrev p439Size : Parameter :=
  ⟨1, 1, 0, 1, 0, 0, fun _ => 1⟩

private def p439Input : Input p439Size where
  base := 2
  reference := 0
  busNumber := fun _ => 1
  area := fun _ => 1
  voltageBase := fun _ => 1
  loV := fun _ _ => 0
  hiV := fun _ _ => 0
  branch := fun e => Fin.elim0 e
  gen := fun _ => ⟨0, "G", true, 0, 0, 2, 2, 0⟩
  outage := fun _ => Sum.inr 0
  load := fun j => Fin.elim0 j
  fixedShunt := fun j => Fin.elim0 j
  switched := fun _ => false
  blockCount := fun _ _ => 0
  blockSusceptance := fun _ _ => 0
  sampleMW := fun _ _ => 0
  sampleCost := fun _ _ => 0

private def p439State (k : C p439Size) : State p439Size where
  voltage := fun _ => 0
  angle := fun _ => 0
  shunt := fun _ => 0
  active := fun _ => 0
  reactive := fun _ => if k.isSome then 0 else 1
  busSlack := fun _ q plus _ =>
    if k.isSome then 0 else
      if q then (if plus then (1 : ℝ) / 3 else 0) else 0
  branchSlack := fun _ _ => 0

private def p439Run : Run p439Size where
  state := p439State
  delta := fun _ => 0
  weights := fun _ _ => 1

private theorem p439Valid :
    (model p439Size).accepts p439Input := by
  refine ⟨Nat.zero_lt_succ 0, ?_, fun _ _ _ => Subsingleton.elim _ _,
    ?_, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ => rfl, ?_⟩
  · change (0 : ℝ) < 2
    norm_num
  · intro i
    refine ⟨le_rfl, ?_, Nat.zero_lt_succ 0, zero_lt_one,
      fun _ => ⟨le_rfl, le_rfl⟩⟩
    change (1 : ℕ) ≤ 999997
    decide
  · intro g
    refine ⟨le_rfl, le_rfl, le_rfl, Nat.zero_lt_succ 0,
      fun _ _ _ => rfl, ?_⟩
    intro h j l hlt
    exact False.elim ((lt_irrefl (0 : ℝ)) hlt)

private theorem p439BalanceReduction
    (f : Fin 1 → ℝ) (l b : Fin 0 → ℝ) (a : ℝ)
    (u v : Fin 3 → ℝ)
    (h : f 0 = (∑ s, u s) - ∑ s, v s) :
    (∑ g, f g) - (∑ j, l j) / 2 + a * (0 : ℝ) ^ 2 -
      (∑ e, b e) = (∑ s, u s) - ∑ s, v s := by
  have hz (w : Fin 0 → ℝ) : (∑ j, w j) = 0 := by simp
  rw [Fin.sum_univ_one, hz l, hz b, h]
  ring

private theorem p439Feasible :
    (model p439Size).feasible p439Input p439Run := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k g
    have hg : g = (0 : G p439Size) := Subsingleton.elim _ _
    subst g
    intro hon
    change false = true at hon
    cases hon
  · intro g hg
    refine ⟨fun _ => zero_le_one, ?_, ?_⟩
    · change (∑ j : Fin 1, (1 : ℝ)) = 1
      rw [Fin.sum_univ_one]
    · change (∑ j : Fin 1, (0 : ℝ) / 2 * 1) = 0
      rw [Fin.sum_univ_one, zero_div, zero_mul]
  · intro k
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
      intro q plus s
      change 0 ≤ (p439State k).busSlack i q plus s ∧
        (s = 0 → (p439State k).busSlack i q plus s ≤ 2 / 2) ∧
        (s = 1 → (p439State k).busSlack i q plus s ≤ 50 / 2)
      cases k <;> cases q <;> cases plus <;> norm_num [p439State]
    · intro g
      have hg : g = (0 : G p439Size) := Subsingleton.elim _ _
      subst g
      cases k with
      | none =>
        change (0 : ℝ) / 2 ≤ 0 ∧ (0 : ℝ) ≤ 0 / 2 ∧
          (2 : ℝ) / 2 ≤ 1 ∧ (1 : ℝ) ≤ 2 / 2
        norm_num
      | some c =>
        change (0 : ℝ) = 0 ∧ (0 : ℝ) = 0
        exact ⟨rfl, rfl⟩
    · intro e
      exact Fin.elim0 e
    · intro e
      exact Fin.elim0 e
    · intro i q
      have hi : i = (0 : I p439Size) := Subsingleton.elim _ _
      subst i
      apply p439BalanceReduction
      cases k with
      | none =>
        cases q with
        | false =>
          change (0 : ℝ) = (∑ s : Fin 3, (0 : ℝ)) -
            ∑ s : Fin 3, (0 : ℝ)
          exact (sub_self _).symm
        | true =>
          change (1 : ℝ) = (∑ s : Fin 3, (1 : ℝ) / 3) -
            ∑ s : Fin 3, (0 : ℝ)
          norm_num [Fin.sum_univ_succ]
      | some c =>
        change (0 : ℝ) = (∑ s : Fin 3, (0 : ℝ)) -
          ∑ s : Fin 3, (0 : ℝ)
        exact (sub_self _).symm

end

-- The reference reports reactive power 1, whereas every submitted lift requires at least 2.
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine (PlanGraph.refOnly (a := model p439Size) (b := submitted p439Size)
    p439Input p439Run p439Valid p439Feasible ?_) (h p439Size)
  rintro ⟨y, hy, hp, _⟩
  have hlink := (hy.1 0).2
  have hbound := (hy.2.2.2.2.2.2.2.1 none 0).1
  have hmin := (hbound ⟨rfl, by
    rintro ⟨c, hc, _⟩
    cases hc⟩).2.2.1
  have hplan := congrArg (fun z : Plan p439Size => z.reactive 0) hp
  have hbad : (2 : ℝ) ≤ 1 :=
    le_trans hmin (le_of_eq (hlink.trans hplan))
  norm_num at hbad

#print axioms verified
