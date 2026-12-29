import Predicates
import WholeReference
import PlanGraph
import Mathlib.Algebra.BigOperators.Fin

open WholeReference
open scoped BigOperators

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace PlanComparison

private theorem bool_off (b : Bool) : (¬ b = true) ↔ b = false := by
  cases b <;> simp

private theorem sum_same {n : Nat} :
    ∀ f g : Fin n → ℝ, (∀ i, f i = g i) →
      (∑ i, f i) = ∑ i, g i := by
  induction n with
  | zero =>
    intro f g h
    simp
  | succ n ih =>
    intro f g h
    simp only [Fin.sum_univ_castSucc]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => h i.castSucc), h (Fin.last n)]

-- Ineligible allocations vanish, so removing their guards preserves both sums.
private theorem service_iff (p : Parameter) (d : Input p) (x : Plan p)
    (hz : sub4 p d x) :
    serveOnce p d x ↔ sub1 p d x := by
  classical
  have hs (c : Fin p.customer) :
      (∑ i : Fin p.facility,
        if d.eligible i c = true then x.allocation i c else (0 : ℝ)) =
      ∑ i : Fin p.facility, x.allocation i c := by
    apply sum_same
    intro i
    by_cases he : d.eligible i c = true
    · rw [if_pos he]
    · rw [if_neg he, hz i c he]
  unfold serveOnce sub1
  simp only [hs]

private theorem capacity_iff (p : Parameter) (d : Input p) (x : Plan p)
    (hz : sub4 p d x) :
    facilityLimit p d x ↔ sub2 p d x := by
  classical
  have hs (i : Fin p.facility) :
      (∑ c : Fin p.customer,
        if d.eligible i c = true then d.demand c * x.allocation i c
        else (0 : ℝ)) =
      ∑ c : Fin p.customer, d.demand c * x.allocation i c := by
    apply sum_same
    intro c
    by_cases he : d.eligible i c = true
    · rw [if_pos he]
    · rw [if_neg he, hz i c he, mul_zero]
  unfold facilityLimit sub2
  simp only [hs]

private theorem fleet_iff (p : Parameter) (d : Input p) (x : Plan p)
    (hcap : 0 < d.vehicleCap) :
    minimumFleet p d x ↔ sub7 p d x := by
  classical
  have guard (c : Fin p.customer) :
      (¬ ∃ i : Fin p.facility, d.eligible i c = true) ↔
      (∀ i : Fin p.facility, d.eligible i c = false) := by
    constructor
    · intro h i
      exact (bool_off (d.eligible i c)).mp (fun e => h ⟨i, e⟩)
    · rintro h ⟨i, e⟩
      exact (bool_off (d.eligible i c)).mpr (h i) e
  have hs :
      (∑ c : Fin p.customer,
        if ¬ (∃ i : Fin p.facility, d.eligible i c = true)
        then d.demand c else (0 : ℝ)) =
      ∑ c : Fin p.customer,
        if (∀ i : Fin p.facility, d.eligible i c = false)
        then d.demand c else (0 : ℝ) := by
    apply sum_same
    intro c
    by_cases h : ¬ (∃ i : Fin p.facility, d.eligible i c = true)
    · rw [if_pos h, if_pos ((guard c).mp h)]
    · rw [if_neg h, if_neg (mt (guard c).mpr h)]
  unfold minimumFleet sub7
  rw [hs]
  exact (div_le_iff hcap).symm

private theorem feasible_iff (p : Parameter) (d : Input p) (x : Plan p)
    (hcap : 0 < d.vehicleCap) :
    (WholeReference.model p).feasible d x ↔ actual_constraint p d x := by
  change (serveOnce p d x ∧ facilityLimit p d x ∧
    allocationLink p d x ∧ routeLink p d x ∧ countFleet p d x ∧
    minimumFleet p d x ∧ domains p d x) ↔ actual_constraint p d x
  unfold domains actual_constraint
  constructor
  · rintro ⟨hs, hl, ha, hr, hf, hm, ho, ht, hu, hv, hz⟩
    have hz' : sub4 p d x := by
      intro i c h
      exact hz i c ((bool_off (d.eligible i c)).mp h)
    exact ⟨(service_iff p d x hz').mp hs,
      (capacity_iff p d x hz').mp hl,
      ha, hz', hr, fun i => (hf i).symm,
      (fleet_iff p d x hcap).mp hm, ho, ht, hu, hv⟩
  · rintro ⟨hs, hl, ha, hz, hr, hf, hm, ho, ht, hu, hv⟩
    exact ⟨(service_iff p d x hz).mpr hs,
      (capacity_iff p d x hz).mpr hl,
      ha, hr, fun i => (hf i).symm,
      (fleet_iff p d x hcap).mpr hm, ho, ht, hu, hv,
      fun i c h => hz i c ((bool_off (d.eligible i c)).mpr h)⟩

-- The direct assignment cost differs only in the order of finite summation.
private theorem swap_sum (n m : Nat) :
    ∀ f : Fin n → Fin m → ℝ,
      (∑ i : Fin n, ∑ j : Fin m, f i j) =
      ∑ j : Fin m, ∑ i : Fin n, f i j := by
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    intro f
    simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    exact congrArg (fun a : ℝ => a + ∑ j : Fin m, f (Fin.last n) j)
      (ih (fun i j => f i.castSucc j))

private theorem cost_eq (p : Parameter) (d : Input p) (x : Plan p) :
    sub0 p d x = totalCost p d x := by
  classical
  have hs :
      (∑ i : Fin p.facility, ∑ c : Fin p.customer,
        if d.eligible i c = true then d.directCost i c * x.allocation i c
        else (0 : ℝ)) =
      ∑ c : Fin p.customer, ∑ i : Fin p.facility,
        if d.eligible i c = true then d.directCost i c * x.allocation i c
        else (0 : ℝ) :=
    swap_sum p.facility p.customer (fun i c =>
      if d.eligible i c = true then d.directCost i c * x.allocation i c
      else (0 : ℝ))
  unfold sub0 totalCost
  rw [hs]

end PlanComparison

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (PlanComparison.feasible_iff p d x hd).mp hx,
      rfl, PlanComparison.cost_eq p d x⟩
  · intro d hd x hx
    exact ⟨x, (PlanComparison.feasible_iff p d x hd).mpr hx,
      rfl, (PlanComparison.cost_eq p d x).symm⟩

#print axioms verified
