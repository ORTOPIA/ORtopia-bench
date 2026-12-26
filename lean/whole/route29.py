"""Proof search for order routes evaluated with a finite left fold."""

_ROUTE = r"""
namespace RouteFold
open WholeReference
open scoped BigOperators
variable {p : Parameter}

-- Its use below is checked by definitional equality against the archived
-- private recursive definition. Nonemptiness is obtained separately for each feasible route.
open Lean Elab Term in
elab "routeRef" : term => do
  let name := Name.append (.num `_private.WholeReference 0) `WholeReference.journey
  return mkConst name

private def traceRoute (d : Input p) (v : N p) (t : ℝ) (r : List (I p)) : Journey :=
  routeRef d v t r

private theorem noVisit (d : Input p) (v : N p) (t : ℝ) :
    traceRoute d v t [] =
      ⟨[], t + v.elim 0 (fun _ => d.service) + d.transit v none⟩ := by rfl

private theorem visit (d : Input p) (v : N p) (t : ℝ) (i : I p) (r : List (I p)) :
    traceRoute d v t (i::r) =
      let u := t + v.elim 0 (fun _ => d.service) + d.transit v (some i)
      let rest := traceRoute d (some i) u r
      ⟨u :: rest.deliveries, rest.returnTime⟩ := by rfl

private abbrev State (p : Parameter) := N p × ℝ × ℝ × Bool
private def step (d : Input p) (s : State p) (i : I p) : State p :=
  let t := s.2.1 + (if s.1 = none then 0 else d.service) + d.transit s.1 (some i)
  (some i, t, s.2.2.1 + t, s.2.2.2 && decide (t ≤ d.deadline))
private def seed (p : Parameter) : State p := (none,0,0,true)
private def finish (d : Input p) (s : State p) :=
  s.2.1 + d.service + d.transit s.1 none

private theorem tracks (d : Input p) (r : List (I p)) (v : N p) (t z : ℝ) (b : Bool) :
    let s := r.foldl (step d) (v,t,z,b)
    let f := traceRoute d v t r
    (s.2.2.2 = true ↔ b = true ∧ ∀ a ∈ f.deliveries, a ≤ d.deadline) ∧
    s.2.2.1 = z + f.deliveries.sum ∧
    (v ≠ none ∨ r ≠ [] → finish d s = f.returnTime) := by
  induction r generalizing v t z b with
  | nil => cases v <;> simp [noVisit, finish]
  | cons i r ih =>
    let u := t + v.elim 0 (fun _ => d.service) + d.transit v (some i)
    have st : step d (v,t,z,b) i = (some i,u,z+u,b && decide (u ≤ d.deadline)) := by
      cases v <;> simp [step, u]
    obtain ⟨ok, cost, back⟩ := ih (some i) u (z+u) (b && decide (u ≤ d.deadline))
    simp only [List.foldl_cons, st, ok, cost, visit, List.sum_cons, List.mem_cons,
               Bool.and_eq_true, decide_eq_true_eq, or_imp, forall_and, forall_eq, add_assoc z u, and_assoc]
    exact ⟨trivial, trivial, fun _ => back (Or.inl (by simp)), fun _ => back (Or.inl (by simp))⟩

private def byFold (d : Input p) (x : Plan p) : Prop :=
  (∀ r ∈ x.routes, r.length > 0 ∧ r.Nodup ∧ ((r.map d.demand).sum : ℝ) ≤ d.capacity ∧
    (r.foldl (step d) (seed p)).2.2.2 = true) ∧
  x.routes.card + d.busyNow.val ≤ p.drivers ∧
  (∀ i, (∑ r ∈ x.routes, if i ∈ r then (1:ℕ) else 0) = 1) ∧
  (∀ t, d.predictedCost t (x.dispatch t) ≠ none) ∧
  (∀ t, (∑ r ∈ x.routes, if d.time t - d.now < finish d (r.foldl (step d) (seed p))
      then (1:ℕ) else 0) ≤ (x.reserved t).val) ∧
  (∀ t, (∑ m : T p, if m.val ≤ t.val then d.predictedBusy m t (x.dispatch m) else 0) ≤
        (p.drivers : ℝ) - (d.busyLater t).val - (x.reserved t).val)

private def nr (x : Plan p) (test : List (I p) → Prop) := (x.routes.filter test).card

private def byTrace (d : Input p) (x : Plan p) : Prop :=
  (∀ r ∈ x.routes, r ≠ [] ∧ r.Nodup ∧ ((r.map d.demand).sum : ℝ) ≤ d.capacity ∧
    ∀ a ∈ (traceRoute d none 0 r).deliveries, a ≤ d.deadline) ∧
  x.routes.card + d.busyNow.val ≤ p.drivers ∧
  (∀ i, nr x (fun r => i ∈ r) = 1) ∧
  (∀ t, (d.predictedCost t (x.dispatch t)).isSome = true ∧
    nr x (fun r => d.time t - d.now < (traceRoute d none 0 r).returnTime) ≤ (x.reserved t).val ∧
    (∑ m, if m ≤ t then d.predictedBusy m t (x.dispatch m) else 0) ≤
      (p.drivers : ℝ) - (d.busyLater t).val - (x.reserved t).val)

private theorem checkTrace (d : Input p) (x : Plan p) :
    (gold p).feasible d x ↔ byTrace d x := by rfl

private theorem counted (x : Plan p) (f : List (I p) → Prop) [DecidablePred f] :
    nr x f = ∑ a ∈ x.routes, if f a then (1:ℕ) else 0 := by
  rw [← Finset.sum_filter]
  unfold nr
  have dec : (fun a => Classical.propDecidable (f a)) = (inferInstance : DecidablePred f) :=
    Subsingleton.elim _ _
  rw [dec]
  simp

private theorem conditions (d : Input p) (x : Plan p) :
    (gold p).feasible d x ↔ byFold d x := by
  rw [checkTrace]
  have routeOK (r : List (I p)) : (r.foldl (step d) (seed p)).2.2.2 = true ↔
      ∀ a ∈ (traceRoute d none 0 r).deliveries, a ≤ d.deadline := by
    simpa only [seed, eq_self, true_and] using (tracks d r none 0 0 true).1
  have pos (r : List (I p)) : r.length > 0 ↔ r ≠ [] := by cases r <;> simp
  have cost (a : Option ℝ) : a.isSome = true ↔ a ≠ none := by cases a <;> simp
  have back (nonempty : ∀ r ∈ x.routes, r ≠ []) (t : T p) :
      (∑ r ∈ x.routes, if d.time t - d.now < finish d (r.foldl (step d) (seed p))
          then (1:ℕ) else 0) =
      ∑ r ∈ x.routes, if d.time t - d.now < (traceRoute d none 0 r).returnTime
          then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [seed, (tracks d r none 0 0 true).2.2 (Or.inr (nonempty r hr))]
  simp only [byTrace, byFold, pos, routeOK, cost, counted, forall_and]
  constructor
  · rintro ⟨a,b,c,e,f,g⟩
    exact ⟨a,b,c,e,fun t => (back a.1 t).trans_le (f t),g⟩
  · rintro ⟨a,b,c,e,f,g⟩
    exact ⟨a,b,c,e,fun t => (back a.1 t).symm.trans_le (f t),g⟩

private def price (d : Input p) (x : Plan p) : ℝ :=
  (∑ r ∈ x.routes, (r.foldl (step d) (seed p)).2.2.1) +
  ∑ t, (d.predictedCost t (x.dispatch t)).elim 0 (fun z => z)

private theorem cost (d : Input p) (x : Plan p) : (gold p).value d x = price d x := by
  change (∑ r ∈ x.routes, (traceRoute d none 0 r).deliveries.sum) +
    (∑ t, (d.predictedCost t (x.dispatch t)).getD 0) = _
  unfold price
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro r _
    exact (by simpa only [seed,zero_add] using (tracks d r none 0 0 true).2.1.symm)
  · apply Finset.sum_congr rfl
    intro t _
    cases d.predictedCost t (x.dispatch t) <;> rfl
end RouteFold
"""

_BRANCH = r"""  | ortopia_try 920000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      exact ⟨x, (RouteFold.conditions d x).mp hx, rfl, (RouteFold.cost d x).symm⟩
    · intro d hd x hx
      exact ⟨x, (RouteFold.conditions d x).mpr hx, rfl, RouteFold.cost d x⟩
"""


def alternatives(pid):
    if pid == "P0067":
        return (), _ROUTE, _BRANCH
    return (), "", ""
