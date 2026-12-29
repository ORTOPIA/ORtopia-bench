import Submission
import WholeReference
import PlanGraph

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace ParcelProof

private def flag (b : Bool) : Nat := if b = true then 1 else 0

private theorem natFlag (b : Bool) [Decidable (b = true)] :
    (if b = true then (1 : Nat) else 0) = flag b := by
  by_cases h : b = true
  · simp only [flag, if_pos h]
  · simp only [flag, if_neg h]

private theorem realFlag (b : Bool) [Decidable (b = true)] :
    (if b = true then (1 : ℝ) else 0) = (flag b : ℝ) := by
  by_cases h : b = true
  · simp only [flag, if_pos h, Nat.cast_one]
  · simp only [flag, if_neg h, Nat.cast_zero]

private theorem eitherBit (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem flagLe (a b : Bool) :
    flag a ≤ flag b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

-- A positive sum of selected Boolean indicators supplies exactly the required witness.
private theorem coverage {n : Nat} (a : Bool) (b : Fin n → Bool)
    (R : Fin n → Prop) [DecidablePred R] :
    (flag a ≤ ∑ i, if R i then flag (b i) else 0) ↔
      (a = true → ∃ i, b i = true ∧ R i) := by
  constructor
  · intro h ha
    apply Classical.byContradiction
    intro hn
    have hz : (∑ i, if R i then flag (b i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hr : R i
      · have hb : b i ≠ true := fun e => hn ⟨i, e, hr⟩
        simp only [if_pos hr, flag, if_neg hb]
      · exact if_neg hr
    rw [ha, hz] at h
    exact (show ¬ (1 : Nat) ≤ 0 by decide) h
  · intro h
    by_cases ha : a = true
    · obtain ⟨i, hb, hr⟩ := h ha
      let f : Fin n → Nat := fun j => if R j then flag (b j) else 0
      have he : f i = flag a := by
        dsimp only [f]
        rw [if_pos hr, hb, ha]
      change flag a ≤ ∑ j, f j
      calc
        flag a = f i := he.symm
        _ ≤ f i + ∑ j in Finset.univ.erase i, f j := Nat.le_add_right _ _
        _ = ∑ j, f j := Finset.add_sum_erase _ _ (Finset.mem_univ i)
    · have hz : flag a = 0 := by
        unfold flag
        exact if_neg ha
      rw [hz]
      exact Nat.zero_le _

private def Padded {p : GParam} (d : GInput p) (x : GPlan p) : Prop :=
  ∀ k l s t,
    ¬ (d.board l s = true ∧ d.origin k s = true ∧
       d.alight l t = true ∧ d.destination k t = true) →
    x.units k l s t = 0

private theorem padding {p : GParam} (d : GInput p) (x : GPlan p)
    (hx : WholeReference.feasible d x) : Padded d x := by
  intro k l s t hn
  apply Classical.byContradiction
  intro hne
  exact hn (hx.1 k l s t (Nat.pos_of_ne_zero hne))

-- Zero padding removes every flow guard, and sum distributivity counts both endpoints.
private theorem dropGuard {p : GParam} {d : GInput p} {x : GPlan p}
    (hz : Padded d x) (k : Fin p.goods) (l : Fin p.lines)
    (s t : Fin p.stops)
    [Decidable (d.board l s = true ∧ d.origin k s = true ∧
       d.alight l t = true ∧ d.destination k t = true)] :
    (if d.board l s = true ∧ d.origin k s = true ∧
        d.alight l t = true ∧ d.destination k t = true
      then x.units k l s t else 0) = x.units k l s t := by
  split
  · rfl
  · rename_i hn
    exact (hz k l s t hn).symm

private theorem stationSplit {p : GParam} (x : GPlan p) (s : Fin p.stops) :
    (∑ k, ∑ l, ∑ t, (x.units k l s t + x.units k l t s)) =
      (∑ k, ∑ l, ∑ t, x.units k l s t) +
      (∑ k, ∑ l, ∑ t, x.units k l t s) := by
  simp only [Finset.sum_add_distrib]

open Classical
attribute [local instance] Classical.propDecidable

private theorem toSubmitted {p : GParam} (d : GInput p) (x : GPlan p)
    (hx : WholeReference.feasible d x) :
    (submitted p).feasible d x := by
  have hz : Padded d x := padding d x hx
  rcases hx with
    ⟨_, hbudget, hs, hl, hf, hlf, hvis, hends, hfl, hdemand, hline, hstation⟩
  simp only [submitted, dropGuard hz, natFlag, realFlag]
  refine ⟨fun _ _ _ _ => Nat.zero_le _, hz,
    ⟨fun s => eitherBit (x.stopOn s), fun l => eitherBit (x.lineOn l),
      fun f => eitherBit (x.fleetOn f)⟩,
    hbudget, hs, hl, hf, ?_, ?_, ?_, ?_, ?_, hdemand, hline, ?_⟩
  · intro l
    exact (flagLe (x.lineOn l) (x.fleetOn (d.fleetOf l))).mpr (hlf l)
  · intro s
    exact (coverage (x.stopOn s) x.lineOn
      (fun l => d.visits l s = true)).mpr (hvis s)
  · intro l
    exact (coverage (x.lineOn l) x.stopOn
      (fun s => d.board l s = true)).mpr (fun h => (hends l h).1)
  · intro l
    exact (coverage (x.lineOn l) x.stopOn
      (fun s => d.alight l s = true)).mpr (fun h => (hends l h).2)
  · intro f
    apply (coverage (x.fleetOn f) x.lineOn
      (fun l => d.fleetOf l = f)).mpr
    intro h
    obtain ⟨l, he, hon⟩ := hfl f h
    exact ⟨l, hon, he⟩
  · intro s
    have h := hstation s
    rw [stationSplit x s] at h
    exact h

private theorem toReference {p : GParam} (d : GInput p) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    WholeReference.feasible d x := by
  simp only [submitted] at hx
  have hz : Padded d x := hx.2.1
  simp only [dropGuard hz, natFlag, realFlag] at hx
  rcases hx with
    ⟨_, _, _, hbudget, hs, hl, hf, hlf, hvis, hboard, halight, hfl,
      hdemand, hline, hstation⟩
  refine ⟨?_, hbudget, hs, hl, hf, ?_, ?_, ?_, ?_, hdemand, hline, ?_⟩
  · intro k l s t hpos
    apply Classical.byContradiction
    intro hn
    exact (ne_of_gt hpos) (hz k l s t hn)
  · intro l
    exact (flagLe (x.lineOn l) (x.fleetOn (d.fleetOf l))).mp (hlf l)
  · intro s
    exact (coverage (x.stopOn s) x.lineOn
      (fun l => d.visits l s = true)).mp (hvis s)
  · intro l hon
    exact ⟨(coverage (x.lineOn l) x.stopOn
      (fun s => d.board l s = true)).mp (hboard l) hon,
      (coverage (x.lineOn l) x.stopOn
      (fun s => d.alight l s = true)).mp (halight l) hon⟩
  · intro f hon
    obtain ⟨l, hlon, he⟩ :=
      (coverage (x.fleetOn f) x.lineOn
        (fun l => d.fleetOf l = f)).mp (hfl f) hon
    exact ⟨l, he, hlon⟩
  · intro s
    rw [stationSplit x s]
    exact hstation s

private theorem valueEq {p : GParam} (d : GInput p) (x : GPlan p)
    (hz : Padded d x) :
    (submitted p).value d x = (WholeReference.model p).value d x := by
  simp only [submitted, WholeReference.model, dropGuard hz]

end ParcelProof

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    have h : WholeReference.feasible d x := hx
    exact ⟨x, ParcelProof.toSubmitted d x h, rfl,
      ParcelProof.valueEq d x (ParcelProof.padding d x h)⟩
  · intro d hd x hx
    have h : WholeReference.feasible d x := ParcelProof.toReference d x hx
    exact ⟨x, h, rfl,
      (ParcelProof.valueEq d x (ParcelProof.padding d x h)).symm⟩

#print axioms verified
