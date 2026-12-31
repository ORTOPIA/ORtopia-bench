"""Compare delivery-time folds with recursive journeys and dispatch tables.

A nonempty admitted route starts with a nonnegative transit. This is
needed to justify the zero seed of the maximum, even when the instance
also admits the empty set of routes and a negative deadline.
"""
from whole import solver_trips


IMPORTS = solver_trips.IMPORTS


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x" and "List.foldl" in compiled.get("value", "")
            and all(token in rows for token in ("List.foldl", ".predictedBusy", ".reserved", ".routes"))
            and all(token in reference for token in
                    ("private def journey ", "private def countRoutes ", "predictedCost", "busyNow")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private journey countRoutes from WholeReference

private theorem deliverySum {p : GParam} (d : GInput p) (u : N p) (t c : ℝ)
    (l : List (I p)) :
    (l.foldl (fun (s : N p × ℝ × ℝ) i =>
      let b := s.2.1 + d.transit s.1 (some i)
      (some i,b + d.service,s.2.2 + b))
      (u,t + u.elim 0 (fun _ => d.service),c)).2.2 =
        c + (journey d u t l).deliveries.sum := by
  induction l generalizing u t c with
  | nil => simp [journey]
  | cons j l ih =>
    simp only [List.foldl_cons,journey,List.sum_cons]
    exact (ih (some j) (t + u.elim 0 (fun _ => d.service) + d.transit u (some j))
      (c + (t + u.elim 0 (fun _ => d.service) + d.transit u (some j)))).trans (add_assoc _ _ _)

private theorem depotReturn {p : GParam} (d : GInput p) (u : N p) (t : ℝ)
    (l : List (I p)) :
    (let s := l.foldl (fun (s : N p × ℝ) i =>
       (some i,s.2 + d.transit s.1 (some i) + d.service))
       (u,t + u.elim 0 (fun _ => d.service))
     s.2 + d.transit s.1 none) = (journey d u t l).returnTime := by
  induction l generalizing u t with
  | nil => rfl
  | cons j l ih =>
    dsimp only [List.foldl_cons,journey]
    exact ih (some j) _

private theorem deliveryMax {p : GParam} (d : GInput p) (u : N p) (t c a : ℝ)
    (l : List (I p)) :
    (l.foldl (fun (s : N p × ℝ × ℝ × ℝ) i =>
      let b := s.2.1 + d.transit s.1 (some i)
      (some i,b + d.service,s.2.2.1 + b,max s.2.2.2 b))
      (u,t + u.elim 0 (fun _ => d.service),c,a)).2.2.2 ≤ d.deadline ↔
    a ≤ d.deadline ∧ ∀ b ∈ (journey d u t l).deliveries, b ≤ d.deadline := by
  induction l generalizing u t c a with
  | nil => simp [journey]
  | cons j l ih =>
    dsimp only [List.foldl_cons,journey]
    refine (ih (some j) (t + u.elim 0 (fun _ => d.service) + d.transit u (some j)) _ _).trans ?_
    simp only [max_le_iff, List.forall_mem_cons, and_assoc]

private def tally {α : Type} (f : α → Prop) (s : Finset α) : Nat := by
  classical
  exact (s.filter f).card

private theorem tallyEq {α : Type} (f : α → Prop) [DecidablePred f] (s : Finset α) :
    (s.filter f).card = tally f s := by
  unfold tally
  congr 2


private theorem firstDelivery {p : GParam} (d : GInput p) (hd : (gold p).accepts d)
    (l : List (I p)) (hn : l ≠ []) (h : ∀ b ∈ (journey d none 0 l).deliveries, b ≤ d.deadline) :
    0 ≤ d.deadline := by
  cases l with
  | nil => exact (hn rfl).elim
  | cons i l =>
    have ok : 0 ≤ d.transit none (some i) := hd.2.2.2.2.2.1 none (some i) (by simp)
    simp only [journey,List.forall_mem_cons,Option.elim,zero_add] at h
    exact ok.trans h.1

private theorem options {α : Type} (f : α → Option ℝ) (i : α) :
    (∀ j, f j = none → i ≠ j) ↔ (f i).isSome = true := by
  constructor
  · intro h
    cases e : f i with
    | none => exact (h i e rfl).elim
    | some _ => rfl
  · rintro h j e rfl
    simp [e] at h

private theorem selectCost (a : Option ℝ) (r : ℝ) :
    a.elim 0 (fun x => x * r) = a.getD 0 * r := by
  cases a <;> simp

private theorem startCost {p : GParam} (d : GInput p) (l : List (I p)) :
    (l.foldl (fun (s : N p × ℝ × ℝ) i =>
      let b := s.2.1 + d.transit s.1 (some i)
      (some i,b + d.service,s.2.2 + b)) (none,0,0)).2.2 =
        (journey d none 0 l).deliveries.sum := by
  simpa only [Option.elim,zero_add] using deliverySum d none 0 0 l

private theorem startReturn {p : GParam} (d : GInput p) (l : List (I p)) :
    (let s := l.foldl (fun (s : N p × ℝ) i =>
       (some i,s.2 + d.transit s.1 (some i) + d.service)) (none,0)
     s.2 + d.transit s.1 none) = (journey d none 0 l).returnTime := by
  simpa only [Option.elim,zero_add] using depotReturn d none 0 l

private theorem startMax {p : GParam} (d : GInput p) (l : List (I p)) :
    (l.foldl (fun (s : N p × ℝ × ℝ × ℝ) i =>
      let b := s.2.1 + d.transit s.1 (some i)
      (some i,b + d.service,s.2.2.1 + b,max s.2.2.2 b)) (none,0,0,0)).2.2.2 ≤ d.deadline ↔
    0 ≤ d.deadline ∧ ∀ b ∈ (journey d none 0 l).deliveries, b ≤ d.deadline := by
  simpa only [Option.elim,zero_add] using deliveryMax d none 0 0 0 l

private theorem oneChoice {n : Nat} (a : Fin n) :
    (∑ i, if a = i then (1:Nat) else 0) = 1 := by simp

private theorem selected {n : Nat} (a : Fin n) (f : Fin n → ℝ) :
    (∑ i, f i * (if a = i then 1 else 0)) = f a := by simp [mul_ite]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).accepts d → ((gold p).feasible d x ↔ (submitted p).feasible d x))
        (same : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted]
      simp only [startCost,selectCost,selected]
    case rows =>
      intro d x hd
      have hb : d.busyNow.val ≤ p.drivers := Nat.le_of_lt_succ d.busyNow.isLt
      dsimp only [gold, WholeReference.model, submitted, countRoutes]
      simp only [startMax, startReturn, oneChoice, options, selected, ge_iff_le, gt_iff_lt]
      simp only [Finset.sum_boole, Nat.cast_id, tallyEq, Nat.le_sub_iff_add_le hb]
      constructor
      · rintro ⟨r,b,u,s⟩
        exact ⟨fun a ha => ⟨List.length_pos.mpr (r a ha).1,(r a ha).2.1⟩,
          fun a ha => (r a ha).2.2.1,
          fun a ha => ⟨firstDelivery d hd a (r a ha).1 (r a ha).2.2.2,(r a ha).2.2.2⟩,
          b,u,fun _ => trivial,fun t => (s t).1,fun _ => trivial,fun t => (s t).2.1,fun t => (s t).2.2⟩
      · rintro ⟨r,q,time,b,u,_,f,_,c,s⟩
        exact ⟨fun a ha => ⟨List.length_pos.mp (r a ha).1,(r a ha).2,q a ha,(time a ha).2⟩,
          b,u,fun t => ⟨f t,c t,s t⟩⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x hx => ⟨x,(rows d x hd).mp hx,rfl,(same d x).symm⟩
    · exact fun d hd x hx => ⟨x,(rows d x hd).mpr hx,rfl,same d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
