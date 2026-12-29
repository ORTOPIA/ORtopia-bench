import Submission
import WholeReference
import PlanGraph

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace PlanComparison

noncomputable section

open WholeReference

variable {p : WholeReference.Parameter}

-- The same time window can be summed before or after the dependent index pairs.
section

open Classical
attribute [local instance] Classical.propDecidable

private def pick (b : Bool) : ℕ :=
  if b = true then 1 else 0

private def window {k : ℕ} (a t : Fin k) (f : Fin k → ℝ) : ℝ :=
  ∑ u : Fin k, if a.val ≤ u.val ∧ u.val ≤ t.val then f u else 0

private theorem sumWindows {k r : ℕ} (s : Fin r → ℕ)
    (a t : Fin k) (f : (i : Fin r) → Fin (s i) → Fin k → ℝ) :
    (∑ i, ∑ j, window a t (f i j)) =
      window a t (fun u => ∑ i, ∑ j, f i j u) := by
  unfold window
  calc
    _ = ∑ i : Fin r, ∑ u : Fin k, ∑ j : Fin (s i),
          if a.val ≤ u.val ∧ u.val ≤ t.val then f i j u else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact Finset.sum_comm
    _ = ∑ u : Fin k, ∑ i : Fin r, ∑ j : Fin (s i),
          if a.val ≤ u.val ∧ u.val ≤ t.val then f i j u else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro u _
      by_cases h : a.val ≤ u.val ∧ u.val ≤ t.val
      · simp only [if_pos h]
      · simp only [if_neg h, Finset.sum_const_zero]

end

private theorem scaleSum {k : ℕ} (c : ℝ) (s : Finset (Fin k))
    (f : Fin k → ℝ) :
    c * (∑ i in s, f i) = ∑ i in s, c * f i := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, mul_zero]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, mul_add, ih]

private theorem bitCast (b : Bool) :
    WholeReference.bit b = (pick b : ℝ) := by
  cases b <;> simp [WholeReference.bit, pick]

private theorem countCast {k : ℕ} (s : Finset (Fin k))
    (f : Fin k → Bool) :
    (∑ i in s, WholeReference.bit (f i)) =
      ((∑ i in s, pick (f i) : ℕ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Nat.cast_zero]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Nat.cast_add]
      rw [ih, bitCast]

private theorem selectionIff {k : ℕ} (f : Fin k → Bool) :
    (∑ i, WholeReference.bit (f i)) = 1 ↔
      (∑ i, pick (f i)) = 1 := by
  rw [countCast]
  have h :
      ((∑ i, pick (f i) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) ↔
        (∑ i, pick (f i)) = 1 :=
    Nat.cast_inj
  rw [Nat.cast_one] at h
  exact h

private theorem windowOfFin {k : ℕ} (a t : Fin k) (f : Fin k → ℝ) :
    (∑ u : Fin k, if a ≤ u ∧ u ≤ t then f u else 0) =
      window a t f := by
  unfold window
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases h : a ≤ u ∧ u ≤ t
  · have hv : a.val ≤ u.val ∧ u.val ≤ t.val := h
    simp only [if_pos h, if_pos hv]
  · have hv : ¬ (a.val ≤ u.val ∧ u.val ≤ t.val) := h
    simp only [if_neg h, if_neg hv]

private theorem windowScale {k : ℕ} (a t : Fin k) (c : ℝ)
    (f : Fin k → ℝ) :
    window a t (fun u => c * f u) = c * window a t f := by
  unfold window
  rw [scaleSum]
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases h : a.val ≤ u.val ∧ u.val ≤ t.val
  · simp only [if_pos h]
  · simp only [if_neg h, mul_zero]

private theorem arrivalsEq (d : Input p) (x : Plan p)
    (b : Fin p.ports) (l : Fin p.sizes) (n : Fin (p.products b l))
    (t : Fin p.periods)
    (w : (m : Fin p.mines) → Fin (p.schedules m) → Fin p.periods → ℝ) :
    WholeReference.arrivals d x b l n t w =
      window (d.earliest t) t
        (fun u => ∑ m, ∑ j, w m j u * x.route b l n m j t u) := by
  refine Eq.trans ?_
    (sumWindows p.schedules (d.earliest t) t
      (fun m j u => w m j u * x.route b l n m j t u))
  unfold WholeReference.arrivals
  refine Finset.sum_congr rfl ?_
  intro m _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine (windowOfFin (d.earliest t) t
    (fun u => x.route b l n m j t u * w m j u)).trans ?_
  exact congrArg (window (d.earliest t) t)
    (funext (fun u => mul_comm (x.route b l n m j t u) (w m j u)))

private theorem massEq (d : Input p) (x : Plan p)
    (b : Fin p.ports) (l : Fin p.sizes) (n : Fin (p.products b l))
    (t : Fin p.periods) :
    WholeReference.arrivals d x b l n t (fun _ _ _ => 1) =
      window (d.earliest t) t
        (fun u => ∑ m, ∑ j, x.route b l n m j t u) := by
  rw [arrivalsEq]
  simp only [one_mul]

private theorem capacityEq (d : Input p) (x : Plan p)
    (b : Fin p.ports) (t : Fin p.periods) :
    (∑ l, ∑ n,
      d.conversion * WholeReference.arrivals d x b l n t (fun _ _ _ => 1)) =
    d.conversion * window (d.earliest t) t
      (fun u => ∑ l, ∑ n, ∑ m, ∑ j, x.route b l n m j t u) := by
  refine Eq.trans ?_
    (congrArg (fun z : ℝ => d.conversion * z)
      (sumWindows (p.products b) (d.earliest t) t
        (fun l n u => ∑ m, ∑ j, x.route b l n m j t u)))
  simp only [massEq, scaleSum]

private theorem productionEq (d : Input p) (x : Plan p)
    (m : Fin p.mines) (j : Fin (p.schedules m))
    (l : Fin p.sizes) (u : Fin p.periods) :
    (∑ b, ∑ n, ∑ t, if u ≤ t ∧ t ≤ d.latest u then
      d.conversion * x.route b l n m j t u else 0) =
    d.conversion * window u (d.latest u)
      (fun t => ∑ b, ∑ n, x.route b l n m j t u) := by
  calc
    _ = ∑ b : Fin p.ports, ∑ n : Fin (p.products b l),
          window u (d.latest u)
            (fun t => d.conversion * x.route b l n m j t u) := by
      refine Finset.sum_congr rfl ?_
      intro b _
      refine Finset.sum_congr rfl ?_
      intro n _
      exact windowOfFin u (d.latest u)
        (fun t => d.conversion * x.route b l n m j t u)
    _ = window u (d.latest u)
          (fun t => ∑ b, ∑ n, d.conversion * x.route b l n m j t u) :=
      sumWindows (fun b => p.products b l) u (d.latest u)
        (fun b n t => d.conversion * x.route b l n m j t u)
    _ = _ := by
      rw [← windowScale]
      simp only [scaleSum]

private theorem invalidIff {k : ℕ} (a t u v : Fin k) :
    (¬ (u ≤ t ∧ (a ≤ u ∨ t ≤ v))) ↔
      (u.val > t.val ∨ (u.val < a.val ∧ t.val > v.val)) := by
  change (¬ (u.val ≤ t.val ∧ (a.val ≤ u.val ∨ t.val ≤ v.val))) ↔ _
  constructor
  · intro h
    by_cases hu : u.val ≤ t.val
    · exact Or.inr
        ⟨lt_of_not_ge (fun ha => h ⟨hu, Or.inl ha⟩),
         lt_of_not_ge (fun hv => h ⟨hu, Or.inr hv⟩)⟩
    · exact Or.inl (lt_of_not_ge hu)
  · intro h hvalid
    rcases h with ht | ⟨ha, hv⟩
    · exact (not_lt_of_ge hvalid.1) ht
    · rcases hvalid.2 with h₁ | h₂
      · exact (not_lt_of_ge h₁) ha
      · exact (not_lt_of_ge h₂) hv

private theorem feasibleIff (d : Input p) (x : Plan p) :
    WholeReference.feasible d x ↔ (submitted p).feasible d x := by
  unfold WholeReference.feasible
  simp only [selectionIff, capacityEq, productionEq, invalidIff]
  simp only [bitCast]
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩
  · intro h
    exact ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩

private def charge (d : Input p) (x : Plan p)
    (b : Fin p.ports) (l : Fin p.sizes) (n : Fin (p.products b l))
    (q : Fin p.attributes) (t : Fin p.periods) : ℝ :=
  let mass := window (d.earliest t) t
    (fun u => ∑ m, ∑ j, x.route b l n m j t u)
  let quantity := window (d.earliest t) t
    (fun u => ∑ m, ∑ j, d.composition m j l q u * x.route b l n m j t u)
  d.penalty q *
    (max (quantity - d.upper b l n q t * mass) 0 +
     max (d.lower b l n q t * mass - quantity) 0)

private theorem penaltyEq (d : Input p) (x : Plan p)
    (b : Fin p.ports) (l : Fin p.sizes) (n : Fin (p.products b l))
    (q : Fin p.attributes) (t : Fin p.periods) :
    WholeReference.penaltyCost d x b l n q t =
      d.conversion * charge d x b l n q t := by
  simp only [WholeReference.penaltyCost, charge, arrivalsEq, one_mul, mul_assoc]
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]

private theorem scheduleEq (b : Bool) (v : ℝ) :
    WholeReference.bit b * v = v * (pick b : ℝ) := by
  rw [bitCast, mul_comm]

private theorem valueEq (d : Input p) (x : Plan p) :
    WholeReference.objective d x = (submitted p).value d x := by
  calc
    _ = ∑ t : Fin p.periods,
          (d.qualityWeight * d.conversion *
            (∑ b, ∑ l, ∑ n, ∑ q, charge d x b l n q t) -
           d.scheduleWeight *
            (∑ m, ∑ j, d.scheduleValue m j * (pick (x.select m j) : ℝ))) := by
      simp only [WholeReference.objective, penaltyEq, scheduleEq, scaleSum, mul_assoc]
    _ = _ := by rfl

-- Both models expose the whole plan, so the identity map preserves each joint pair.
theorem equivalent (p : WholeReference.Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (feasibleIff d x).mp hx, rfl, (valueEq d x).symm⟩
  · intro d hd x hx
    exact ⟨x, (feasibleIff d x).mpr hx, rfl, valueEq d x⟩

end

end PlanComparison

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  exact PlanComparison.equivalent p

#print axioms verified
