"""Relate exact partitions expressed as right folds to recursive routes.

The reverse transfer uses the projected multiset only after proving its
equality to the list of trips. Exact coverage implies nodup for *each*
route, even if this constraint was not written separately.
"""
import re


IMPORTS = ("Mathlib.Data.List.Nodup", "Mathlib.Data.List.Count")


def _functions(reference):
    edge = re.search(r"def (\w+) \{n : Parameter\} \(d : Input n\) \(u : Vertex n\) : Route n → Prop", reference)
    cost = re.search(r"def (\w+) \{n : Parameter\} \(d : Input n\) \(u : Vertex n\) : Route n → ℝ", reference)
    if edge and cost and "Multiset (Route n)" in reference and "def feasible" in reference:
        return edge[1], cost[1]


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)" and "Multiset.ofList" in rows
            and "List.foldr" in rows and "List.foldr" in compiled.get("value", "")
            and bool(_functions(reference)))


def source(reference, compiled):
    edge, cost = _functions(reference)
    return _SOURCE.replace("@edges@", edge).replace("@cost@", cost)


_SOURCE = """open WholeReference

private theorem rowHits {α : Type} [DecidableEq α] (i : α) (r : List α) :
    r.foldr (fun j n => n + if j = i then 1 else 0) (0 : Nat) = r.count i := by
  induction r with
  | nil => rfl
  | cons j t ih => simp only [List.foldr_cons, ih, List.count_cons, eq_comm (a := j) (b := i)]

private theorem hits {α : Type} [DecidableEq α] (i : α) (l : List (List α)) :
    l.foldr (fun r n => n + r.count i) (0 : Nat) = l.join.count i := by
  induction l with
  | nil => rfl
  | cons r t ih => simp only [List.foldr_cons, ih, List.join_cons, List.count_append, Nat.add_comm]

private theorem separateRows {α : Type} [DecidableEq α] (l : List (List α))
    (h : ∀ i, l.join.count i = 1) : ∀ r ∈ l, r.Nodup := by
  have hn : l.join.Nodup := List.nodup_iff_count_le_one.mpr fun i => le_of_eq (h i)
  clear h
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.join_cons,List.nodup_append] at hn
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · exact hr.symm ▸ hn.1
    · exact ih hn.2.1 r hr

private theorem foldCost {α : Type} (f : α → ℝ) (r : List α) :
    r.foldr (fun i s => s + f i) (0 : ℝ) = (r.map f).sum := by
  induction r with
  | nil => rfl
  | cons i t ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons, add_comm]

private theorem present (e : Option ℝ) : (e.isSome = true) ↔ e ≠ none := by
  cases e <;> simp

private theorem edges {p : GParam} (d : GInput p) (u : Vertex p) (r : Route p) :
    (let z := r.foldr (fun i (v : Vertex p × Prop) =>
        (some i,v.2 ∧ d.edge (some i) v.1 ≠ none)) (none, True)
     z.2 ∧ d.edge u z.1 ≠ none) ↔ @edges@ d u r := by
  induction r generalizing u with
  | nil => simp only [List.foldr_nil, true_and, @edges@, present]
  | cons i r ih =>
    dsimp only [List.foldr_cons, @edges@]
    rw [and_comm, ih, present]

private theorem edgeVal (e : Option ℝ) : e.elim 0 (fun v => v) = e.getD 0 := by
  cases e <;> rfl

private theorem routeVal {p : GParam} (d : GInput p) (u : Vertex p) (r : Route p) :
    (let z := r.foldr (fun i (v : ℝ × Vertex p) =>
        (v.1 + (d.edge (some i) v.2).elim 0 (fun a => a),some i)) (0,none)
     z.1 + (d.edge u z.2).elim 0 (fun a => a)) = @cost@ d u r := by
  induction r generalizing u with
  | nil => simp only [List.foldr_nil, @cost@, edgeVal, zero_add]
  | cons i r ih =>
    dsimp only [List.foldr_cons, @cost@]
    rw [ih, edgeVal, add_comm]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (a : GPlan p) (l : List (Route p)),
        (submitted p).feasible d (a,l) ↔ (Multiset.ofList l = a ∧ (gold p).feasible d l))
        (cost : ∀ d (a : GPlan p) (l : List (Route p)),
        (submitted p).value d (a,l) = (gold p).value d l) => ?_) ?rows ?cost
    case cost =>
      intro d a l
      dsimp only [gold, WholeReference.model, submitted]
      simp only [routeVal, foldCost]
    case rows =>
      intro d a l
      dsimp only [gold, WholeReference.model, submitted, feasible]
      simp only [rowHits, hits, foldCost, edges]
      constructor
      · rintro ⟨e,f,m,h,t,v⟩
        exact ⟨e,f,fun r hr => ⟨List.length_pos.mp (m r hr), separateRows l h r hr,
          v r hr,t r hr⟩,h⟩
      · rintro ⟨e,f,g,h⟩
        exact ⟨e,f,fun r hr => List.length_pos.mpr (g r hr).1,h,
          fun r hr => (g r hr).2.2.2,fun r hr => (g r hr).2.2.1⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ l h
      exact ⟨(Multiset.ofList l,l),(rows d _ l).mpr ⟨rfl,h⟩,rfl,cost d _ l⟩
    · rintro d _ ⟨a,l⟩ h
      exact ⟨l,((rows d a l).mp h).2,((rows d a l).mp h).1,(cost d a l).symm⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
