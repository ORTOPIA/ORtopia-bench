import Submission
import WholeReference
import PlanGraph

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open WholeReference

private theorem p0415_inactive (p : Parameter) (d : Input p)
    (s : Finset (Finset (Req p))) (f : Fin p.vehicles → List (Site p))
    (k : Fin p.vehicles) (hk : ¬ k.val < s.card) :
    (submitted p).observe d (s, f) k = none := by
  apply if_neg
  exact hk

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  -- With zero requests and two vehicles, both can legally take an empty route.
  let p : Parameter := ⟨0, 2⟩
  let d : Input p := {
    distance := fun _ _ => 0
    early := fun _ => 0
    late := fun _ => 0
    service := fun _ => 0
    quantity := fun _ => 0
    profit := fun _ => 0
    capacity := 0
    timeRate := 0
    fixedCost := 0
    changeTime := fun i => (↑(Nat.succ i.val) : ℝ)
    speed := fun _ => 1
  }
  let r : Route p := ⟨[], 0⟩
  let x : Plan p := fun _ => some r
  have hd : (model p).accepts d := by
    refine ⟨fun _ _ => le_rfl, fun _ => ⟨le_rfl, le_rfl⟩,
      fun _ => le_rfl, le_rfl, le_rfl, fun _ => zero_lt_one, ?_, ?_⟩
    · change (0 : ℝ) < ((1 : ℕ) : ℝ)
      rw [Nat.cast_one]
      exact zero_lt_one
    · intro i j hij
      change (↑(Nat.succ i.val) : ℝ) < ↑(Nat.succ j.val)
      exact Nat.cast_lt.mpr (Nat.succ_lt_succ (show i.val < j.val from hij))
  have hr : legalRoute d r := by
    have hz : -(0 : ℝ) = 0 := neg_zero
    refine ⟨le_of_eq hz.symm, le_of_eq hz, ?_⟩
    change (∅ : Finset (Req p)) = ∅ ∧ (0 : ℝ) = 0 ∧
      link d .source .sink 0 0
    refine ⟨rfl, rfl, ?_, le_rfl, ?_, le_rfl, le_rfl⟩
    · intro h
      cases h
    · exact le_of_eq (sub_self (distanceAt d 0)).symm
  have hx : (model p).feasible d x := by
    constructor
    · intro k t ht
      change some r = some t at ht
      have he : r = t := Option.some.inj ht
      exact he ▸ hr
    · intro j
      exact Fin.elim0 j
  refine PlanGraph.refOnly (a := model p) (b := submitted p)
    d x hd hx ?_ (hall p)
  -- There is only one request subset, so every submitted lift leaves vehicle 1 inactive.
  rintro ⟨⟨s, f⟩, _, ho, _⟩
  have hs : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Finset.ext
    intro j
    exact Fin.elim0 j
  let k : Fin p.vehicles := ⟨1, Nat.lt_succ_self 1⟩
  have hn : (submitted p).observe d (s, f) k = none :=
    p0415_inactive p d s f k (not_lt_of_ge hs)
  have hp : (submitted p).observe d (s, f) k = some r :=
    congrFun ho k
  have hbad : (none : Option (Route p)) = some r := hn.symm.trans hp
  cases hbad

#print axioms verified
