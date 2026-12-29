import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace P0183
open WholeReference
noncomputable section

-- One supplier makes two equal LTL deliveries, with one available class of each kind.
private abbrev cfg : Parameter where
  suppliers := 1
  extraHalfDays := 0
  frequencies := fun _ => 1
  zones := 1
  resources := 1
  ltlClasses := fun _ => 1
  emptyClasses := fun _ => 1
  cesClasses := fun _ => 1

private def instData : Input cfg where
  volume := fun _ => 1
  safety := fun _ => 1
  density := fun _ => 1
  emptyFactor := fun _ => 1
  emptyDensity := fun _ => 1
  frequency := fun _ _ => 2
  directCost := fun _ => 0
  dispatchCost := fun _ _ => 0
  returnRate := fun _ => 1
  inboundRate := fun _ => 0
  returnUnits := fun _ _ => 1
  inboundUnits := fun _ _ => 0
  minQuantity := fun _ _ => 0
  minLtlWeight := fun _ => 0
  gateCapacity := fun _ => 1
  workshopCapacity := fun _ => 1
  resourceUse := fun _ _ => 1
  resourceCapacity := fun _ _ => 1
  zone := fun _ => (0 : Fin 1)
  truckVolume := fun _ => 1
  emptyVolume := fun _ => 1
  regionalVolume := fun _ => 1
  truckWeight := fun _ => 1
  emptyWeightMax := fun _ => 1
  regionalWeight := fun _ => 1
  cesLimit := fun _ => 1
  ltlLow := fun _ _ => 0
  emptyLow := fun _ _ => 0
  ltlHigh := fun _ _ => 1
  emptyHigh := fun _ _ => 1
  ltlPrice := fun _ _ => 0
  emptyPrice := fun _ _ => 0
  cesLow := fun _ _ => 0
  cesHigh := fun _ _ => 0
  cesPrice := fun _ _ => 0

private def route : Plan cfg where
  mode := fun _ => ltl
  dispatch := fun _ _ m => if m = ltl then true else false
  quantity := fun _ _ m => if m = ltl then (1 : ℝ) / 2 else 0
  initial := fun _ => 0
  stock := fun _ _ => 1
  exceptional := fun _ => false
  delivery := fun _ _ => true
  frequency := fun _ => (0 : Fin 1)
  trucks := fun _ _ => 0
  emptyTrucks := fun _ _ => 0
  ltlTrucks := fun _ _ => 1
  freightClass := fun _ _ => (0 : Fin 1)
  emptyClass := fun _ _ => (0 : Fin 1)
  cesClass := fun _ _ => (0 : Fin 1)

private abbrev firstDay : Day cfg := (0 : Fin 2)
private abbrev lastDay : Day cfg := (1 : Fin 2)

private theorem accepted : (model cfg).accepts instData := by
  refine ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0, ?_, ?_⟩
  · intro z
    exact ⟨zero_lt_one, zero_lt_one⟩
  · intro i
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      Nat.zero_lt_succ 0, Nat.zero_lt_succ 0, Nat.zero_lt_succ 0,
      ?_, ?_, ?_, ?_⟩
    · exact ⟨(0 : Fin 1), rfl, rfl, rfl, rfl⟩
    · intro k
      exact ⟨le_rfl, le_rfl⟩
    · intro k
      exact ⟨le_rfl, zero_le_one⟩
    · intro k
      exact ⟨le_rfl, zero_le_one⟩

private theorem days_eq : days cfg = 2 := by
  norm_num [days, cfg]

private theorem ftl_ne_ltl : ftl ≠ ltl := by decide

private theorem ces_ne_ltl : ces ≠ ltl := by decide

private theorem mode_cases (m : Mode) :
    m = ftl ∨ m = ces ∨ m = ltl := by
  refine Fin.cases ?_ ?_ m
  · exact Or.inl rfl
  · intro t
    refine Fin.cases ?_ ?_ t
    · exact Or.inr (Or.inl rfl)
    · intro k
      have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst k
      exact Or.inr (Or.inr rfl)

private theorem day_cases (j : Fin 2) :
    j = firstDay ∨ j = lastDay := by
  refine Fin.cases ?_ ?_ j
  · exact Or.inl rfl
  · intro k
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    exact Or.inr rfl

private theorem sum_days (f : Day cfg → ℝ) :
    (∑ j, f j) = f firstDay + f lastDay :=
  Fin.sum_univ_two f

private theorem sum_modes (f : Mode → ℝ) :
    (∑ m, f m) = f ftl + (f ces + f ltl) :=
  (Fin.sum_univ_succ f).trans
    (congrArg (fun r : ℝ => f ftl + r)
      (Fin.sum_univ_two (fun k : Fin 2 => f k.succ)))

private theorem sum_suppliers (f : Supplier cfg → ℝ) :
    (∑ i, f i) = f (0 : Fin 1) := by
  apply Finset.sum_eq_single_of_mem
  · exact Finset.mem_univ _
  · intro b _ hb
    exact (hb (Subsingleton.elim _ _)).elim

private theorem sum_zones (f : Fin cfg.zones → ℝ) :
    (∑ z, f z) = f (0 : Fin 1) :=
  sum_suppliers f

private theorem daily_quantity (i : Supplier cfg) (j : Day cfg) :
    (∑ m, route.quantity i j m) = (1 : ℝ) / 2 := by
  rw [sum_modes]
  norm_num [route, ftl_ne_ltl, ces_ne_ltl]

private theorem daily_dispatch (i : Supplier cfg) (j : Day cfg) :
    (∑ m, bit (route.dispatch i j m)) = 1 := by
  rw [sum_modes]
  norm_num [route, bit, ftl_ne_ltl, ces_ne_ltl]

private theorem shipping_ok (i : Supplier cfg) (j : Day cfg) :
    shipping instData route i j := by
  refine ⟨(daily_dispatch i j).le, ?_, ?_⟩
  · intro m
    rcases mode_cases m with rfl | rfl | rfl <;>
      norm_num [route, instData, bit, days_eq, ftl_ne_ltl, ces_ne_ltl]
  · norm_num [weight, emptyWeight, route, instData, bit,
      ftl_ne_ltl, ces_ne_ltl]

private theorem supplier_ok (i : Supplier cfg) :
    supplierOk instData route i := by
  have h0 : firstDay.val = 0 := rfl
  have h1 : lastDay.val = 1 := rfl
  have h01 : firstDay ≤ lastDay := by decide
  have h10 : ¬ lastDay ≤ firstDay := by decide
  have hh : cfg.extraHalfDays = 0 := rfl
  simp only [supplierOk, sum_days, daily_quantity, daily_dispatch, days_eq]
  refine ⟨?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · intro j
    rcases day_cases j with rfl | rfl <;>
      norm_num [route, instData, bit, h0, h1, h01, h10]
  · intro j t m _
    simp [route, bit]
  · norm_num [route, bit]
  · norm_num [route, bit, h0, h1, hh]
  · norm_num [route, instData, bit]
  · norm_num [route, bit, h0, h1, hh]
  · norm_num [route, bit, h0, h1, hh]
  · norm_num [route, bit]

private theorem feasible_route : feasible instData route := by
  refine ⟨shipping_ok, supplier_ok, ?_, ?_, ?_⟩
  · intro j
    simp only [sum_suppliers, sum_zones]
    norm_num [route, instData, bit, ces_ne_ltl]
  · intro h j
    rw [sum_suppliers]
    norm_num [route, instData]
  · intro j z
    have hz : z = (0 : Fin 1) := Subsingleton.elim _ _
    subst z
    simp only [sum_suppliers]
    norm_num [route, instData, weight]

-- The reference charges two return units, while the submission charges zero empty trucks.
private theorem reference_cost :
    (model cfg).value instData route = (2 : ℝ) := by
  change objective instData route = (2 : ℝ)
  simp only [objective, sum_suppliers, sum_days, sum_modes, days_eq]
  norm_num [instData, route]

private theorem submitted_cost :
    (submitted cfg).value instData route = (0 : ℝ) := by
  simp [submitted, instData, route]

theorem failure : ¬ PlanGraph.Equivalent (model cfg) (submitted cfg) := by
  apply PlanGraph.refOnly (a := model cfg) (b := submitted cfg)
    instData route accepted feasible_route
  rintro ⟨x, _, hp, hv⟩
  change x = route at hp
  subst x
  have bad : (0 : ℝ) = 2 :=
    submitted_cost.symm.trans (hv.trans reference_cost)
  norm_num at bad

end
end P0183

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact P0183.failure (h _)

#print axioms verified
