"""Match list-based route operations with filtered counts and a running total.

The accumulator lemma relates a left fold to a recursive path sum for any
starting vertex and initial cost. The graph transfer checks *both* cut
formulations using membership to recover the nonempty-set guard.
"""
import re


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.List.Nodup", "Mathlib.Tactic.Ring")


def _metric(reference):
    # The fold lemma refers only to the trusted distance field and its
    # recursive definition. No candidate expressions enter the proof.
    m = re.search(r"def (\w+) \{p : Parameter\} \(d : Input p\) \(last : Node p\) :"
                  r"\s*Node p → List \(Fin p\) → ℝ\s*\| a, \[\] => d\.(\w+) a last", reference)
    if m and "abbrev Node" in reference and "def operationCost" in reference:
        return m[1], m[2]


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x" and "List.foldl" in compiled.get("value", "")
            and "List.Nodup" in rows and "List.toFinset" in rows and bool(_metric(reference)))


def source(reference, compiled):
    name, metric = _metric(reference)
    return _SOURCE.replace("@path@", name).replace("@distance@", metric)


_SOURCE = """open WholeReference
open scoped BigOperators

private theorem routeFold {p : GParam} (d : GInput p) (v : ℝ) (z : Node p)
    (l : List (Fin p)) (a : Node p) (s : ℝ) :
    (let t := l.foldl (fun (t : Node p × ℝ) j =>
      (some j,t.2 + 3600 * d.@distance@ t.1 (some j) / v)) (a,s)
     t.2 + 3600*d.@distance@ t.1 z/v) = s + 3600*@path@ d z a l/v := by
  induction l generalizing a s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons,@path@]
    rw [ih]
    ring

private theorem count_pos {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    1 ≤ (s.filter P).card ↔ ∃ x ∈ s, P x :=
  Finset.card_pos.trans Finset.filter_nonempty_iff

private theorem eitherList {α : Type} (l r : List α) (v : Option α) :
    (∃ i ∈ l ++ r, some i = v) ↔ ∃ i, v = some i ∧ (i ∈ l ∨ i ∈ r) := by
  simp only [List.mem_append]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,e.symm,h⟩,fun ⟨i,e,h⟩ => ⟨i,h,e.symm⟩⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (same : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted]
      apply Finset.sum_congr rfl
      intro o _
      simp only [operationCost, routeFold, zero_add]
      rcases o with ⟨a,t,b,z⟩
      cases z <;> cases b <;> simp [mul_add, mul_comm, add_assoc]
    case rows =>
      intro d x
      dsimp only [gold, WholeReference.model, submitted, feasible, allowed, visits]
      simp only [List.nodup_append, List.disjoint_left, eitherList, List.mem_toFinset,
        Finset.sum_boole, Nat.cast_id, ge_iff_le, count_pos, and_assoc]
      constructor
      · rintro ⟨hdata,cover,upper,flow,hcut,home,active⟩
        refine ⟨hdata,cover,upper,flow,active,home,?_⟩
        intro s hs v hv
        split
        · rw [count_pos]
          exact hcut s hs.2 v hv (by assumption)
        · exact Nat.zero_le _
      · rintro ⟨hdata,cover,upper,flow,active,home,hcut⟩
        refine ⟨hdata,cover,upper,flow,?_,home,active⟩
        intro s hs v hv flag
        have h := hcut s ⟨ne_of_gt (Finset.card_pos.mpr ⟨v,hv⟩),hs⟩ v hv
        rw [if_pos flag,count_pos] at h
        exact h
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x hx => ⟨x,(rows d x).mp hx,rfl,(same d x).symm⟩
    · exact fun d _ x hx => ⟨x,(rows d x).mpr hx,rfl,same d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
