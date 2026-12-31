"""Compare a scaled binary formulation and dependent tuple coordinates.

A next entry exists exactly when an adjacent pair exists. The third
ordering inequality needs a second successor, including at lengths zero
and one. Prove both directions without dropping a boundary or requiring
a nonempty index set.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in ("private def scaled", "private def denom",
                    "private def bit", "structure Raw", "x.picked", "x.level", "x.st", "Piece"))
            and all(t in rows for t in ("Prod.snd", ".pieces", ".val+1", "False")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private scaled denom bit from WholeReference

private theorem flags (w u : ℝ) (b : Bool) (z : ℝ) :
    scaled w u b z ↔
      (z ≥ 0 ∧ z ≤ w ∧ z ≤ (if b then u else 0) ∧ z ≥ w - (if b then 0 else u)) := by
  cases b <;> simp [scaled,bit,ge_iff_le,and_assoc,and_comm,and_left_comm]

private def hasNext {n : Nat} (k : Fin n) :=
  if h : k.val+1 < n then (fun _ : Fin n => True) ⟨k.val+1,h⟩ else False
private def hasTwo {n : Nat} (k : Fin n) :=
  if h : k.val+1 < n then hasNext (n:=n) ⟨k.val+1,h⟩ else False
private def shifted {n : Nat} (y : Fin n → ℝ) (k : Fin n) :=
  if h : k.val+1 < n then y ⟨k.val+1,h⟩ else 0

private theorem adjacent {n : Nat} (y z : Fin n → ℝ) :
    (∀ k j : Fin n, j.val = k.val+1 → y j ≤ y k ∧ y k ≤ z k ∧ (j.val+1 < n → z j ≤ y k)) ↔
      (∀ k, hasNext k → shifted y k ≤ y k) ∧
      (∀ k, hasNext k → y k ≤ z k) ∧
      (∀ k, hasTwo k → shifted z k ≤ y k) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro k g
      by_cases e : k.val+1 < n
      · simpa [shifted,e] using (h k ⟨_,e⟩ rfl).1
      · simp [hasNext,e] at g
    · intro k g
      by_cases e : k.val+1 < n
      · exact (h k ⟨_,e⟩ rfl).2.1
      · simp [hasNext,e] at g
    · intro k g
      by_cases e : k.val+1 < n
      · simp [hasTwo,hasNext,e] at g
        simpa [shifted,e] using (h k ⟨_,e⟩ rfl).2.2 g
      · simp [hasTwo,e] at g
  · rintro ⟨a,b,c⟩ k j e
    have g : k.val+1 < n := e ▸ j.isLt
    have hn : hasNext k := by simp [hasNext,g]
    have ej : j = ⟨k.val+1,g⟩ := Fin.ext e
    subst j
    refine ⟨by simpa [shifted,g] using a k hn,b k hn,?_⟩
    intro h
    have ht : hasTwo k := by simp [hasTwo,hasNext,g]; exact h
    simpa [shifted,g] using c k ht

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : Raw p), (gold p).feasible d x ↔
      (submitted p).feasible d (x.picked,x.level,x.w,x.xt,x.yt,x.zt,x.st)) => ?_) ?rows
    case rows =>
      intro d x
      dsimp only [gold, WholeReference.model, submitted]
      simp only [flags]
      constructor
      · rintro ⟨lb,ub,scale,flow,seq,prod,cap,pick,level⟩
        exact ⟨pick,fun n k => (level n k).1,fun n k => (level n k).2,
          fun i n k => (prod i n k).2.2.2,⟨lb,ub⟩,scale,flow,
          fun n => ((adjacent (x.yt n) (x.zt n)).mp (seq n)).1,
          fun n => ((adjacent (x.yt n) (x.zt n)).mp (seq n)).2.1,
          fun n => ((adjacent (x.yt n) (x.zt n)).mp (seq n)).2.2,
          fun i n k => ⟨(prod i n k).1,(prod i n k).2.1,(prod i n k).2.2.1⟩, cap⟩
      · rintro ⟨pick,level,z,g,bd,scale,flow,h,i,j,prod,cap⟩
        exact ⟨bd.1,bd.2,scale,flow,
          fun n => (adjacent (x.yt n) (x.zt n)).mpr ⟨h n,i n,j n⟩,
          fun a n k => ⟨(prod a n k).1,(prod a n k).2.1,(prod a n k).2.2,g a n k⟩,
          cap,pick,fun n k => ⟨level n k,z n k⟩⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x h
      exact ⟨(x.picked,x.level,x.w,x.xt,x.yt,x.zt,x.st),(rows d x).mp h,rfl,rfl⟩
    · rintro d _ ⟨a,b,c,f,g,h,i⟩ good
      exact ⟨⟨a,b,c,f,g,h,i⟩,(rows d ⟨a,b,c,f,g,h,i⟩).mpr good,rfl,rfl⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
