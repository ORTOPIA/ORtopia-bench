"""Reconstruct the recursive trip cost and timing constraints from folds.

The chain invariant tracks an arbitrary previous endpoint, its service
time, and the conjunction of conditions already tested. Tally equality
removes only the implementation of decidability for matching filters.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.List.Nodup", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x" and "List.foldl" in compiled.get("value", "")
            and "List.foldl" in compiled.get("feasible", "")
            and all("private def " + k + " " in reference for k in (
                "transfer", "chain", "startSlot", "finish", "tripFeasible", "tripDistance", "countTrips")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private transfer chain startSlot finish tripFeasible tripDistance countTrips from WholeReference

private theorem distAcc {p : GParam} (d : GInput p) (u : N p) (c : ℝ)
    (l : List (I p × ℝ)) :
    (let s := l.foldl (fun (s : N p × ℝ) v =>
       (some v.1,s.2 + d.distance s.1 (some v.1))) (u,c)
     s.2 + d.distance s.1 none) = c + tripDistance d u l := by
  induction l generalizing u c with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨j,t⟩
    simp only [List.foldl_cons,tripDistance]
    rw [ih, add_assoc]

private theorem qtyAcc {α : Type} (f : α → ℝ) (c : ℝ) (l : List α) :
    l.foldl (fun s v => s + f v) c = c + (l.map f).sum := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem visitsAcc {p : GParam} (d : GInput p) (u : N p) (c t : ℝ)
    (ok : Prop) (l : List (I p × ℝ)) :
    (let s := l.foldl (fun (s : N p × ℝ × Prop) v =>
       (some v.1,v.2 + d.service v.1, s.2.2 ∧ v.2 ≥ s.2.1 + d.driveTime s.1 (some v.1) ∧
         d.earliest v.1 ≤ v.2 ∧ v.2 ≤ d.latest v.1))
       (u,c + u.elim 0 d.service,ok)
     s.2.2 ∧ t = s.2.1 + d.driveTime s.1 none) ↔ ok ∧ chain d t u c l := by
  induction l generalizing u c ok with
  | nil => simp only [List.foldl_nil,chain,transfer,add_assoc]
  | cons a l ih =>
    rcases a with ⟨j,v⟩
    dsimp only [List.foldl_cons,chain]
    exact (ih (some j) v _).trans (by simp only [and_assoc,transfer,add_assoc,ge_iff_le])

private def tally {α : Type} (f : α → Prop) (s : Finset α) : Nat := by
  classical
  exact (s.filter f).card

private theorem tallyEq {α : Type} (f : α → Prop) [DecidablePred f] (s : Finset α) :
    (s.filter f).card = tally f s := by
  unfold tally
  congr 2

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
      simp only [distAcc, zero_add]
    case rows =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,tripFeasible,countTrips]
      simp only [qtyAcc, zero_add, Finset.sum_boole, Nat.cast_id, List.mem_toFinset,
        Nat.cast_succ, ge_iff_le, startSlot, finish, tallyEq]
      constructor
      · rintro ⟨r,count,fleet,slots⟩
        refine ⟨fun a ha => ⟨List.length_pos.mpr (r a ha).1,(r a ha).2.1⟩,
          fun a ha => (r a ha).2.2.2.1,?_,?_,count,fun t h => fleet t h.1 h.2,?_⟩
        · intro a ha
          have h := (visitsAcc d none a.depart a.returned True a.visits).mpr
            ⟨trivial,(r a ha).2.2.2.2.1⟩
          simpa only [Option.elim, add_zero] using h
        · intro a ha
          exact ⟨(r a ha).2.2.1,(r a ha).2.2.2.2.2⟩
        · exact slots
      · rintro ⟨visit,depart,walk,timing,count,fleet,slots⟩
        refine ⟨?_,count,fun t a b => fleet t ⟨a,b⟩,slots⟩
        intro a ha
        refine ⟨List.length_pos.mp (visit a ha).1,(visit a ha).2,(timing a ha).1,depart a ha,
          ?_,(timing a ha).2⟩
        exact ((visitsAcc d none a.depart a.returned True a.visits).mp
          (by simpa only [Option.elim, add_zero] using walk a ha)).2
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x hx => ⟨x,(rows d x).mp hx,rfl,(same d x).symm⟩
    · exact fun d _ x hx => ⟨x,(rows d x).mpr hx,rfl,same d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
