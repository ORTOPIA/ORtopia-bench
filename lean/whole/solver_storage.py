"""Transfer storage schedules indexed by Nat to bounded decision tables.

Finite sums use the last index recurrence. Unfold the trusted totalization
only at indices justified by the horizon, including the final energy state.
"""
import re

from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def _namespace(reference):
    m = re.search(r"\b(\w+)\.Reference \(data d\) \(decision x\)", reference)
    if m and m[1] + ".reg (data d) (decision x)" in reference and "def extend " in reference:
        return m[1]


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x" and "Fin.succ" in rows and "Fin.castSucc" in rows
            and "Option.elim" in rows and "∑" in compiled.get("value", "") and bool(_namespace(reference)))


def source(reference, compiled):
    return TACTIC + _SOURCE.replace("@archive@", _namespace(reference))


_SOURCE = """open scoped BigOperators

private theorem prefixFin (n : Nat) (f : Nat → ℝ) :
    @archive@.ps f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [@archive@.ps]
  | succ n ih =>
    rw [@archive@.ps, Fin.sum_univ_castSucc, ih]
    rfl

private theorem finForall (n : Nat) (P : Nat → Prop) :
    (∀ t, t < n → P t) ↔ ∀ i : Fin n, P i.val :=
  ⟨fun h i => h i i.isLt, fun h t ht => h ⟨t,ht⟩⟩

private theorem notBoth (b c : Bool) :
    (Audit.bit b : ℝ) + Audit.bit c ≤ 1 ↔ ¬ (b = true ∧ c = true) := by
  cases b <;> cases c <;> norm_num [Audit.bit]

private theorem whenSet (t : Option ℝ) (a : ℝ) :
    (∀ v, t = some v → a = v) ↔ t.elim True (fun v => a = v) := by
  cases t <;> simp

private theorem idxBelow {n : Nat} (t : Fin n) : t.val < n + 1 :=
  Nat.lt_succ_of_lt t.isLt

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (same : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,@archive@.reg]
      ortopia_open x [data,decision,extend]
      simp only [prefixFin, dif_pos (Fin.isLt _), Finset.sum_sub_distrib]
    case rows =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,@archive@.Reference,@archive@.Boxes,
        @archive@.Modes,@archive@.Dynamics,@archive@.Initial,@archive@.RunBounds,
        @archive@.Nonneg]
      ortopia_open x [data,decision,extend]
      simp only [prefixFin, @archive@.delta, finForall, dif_pos (Fin.isLt _), dif_pos (idxBelow _),
        dif_pos (Nat.zero_lt_succ _), dif_pos (Nat.succ_lt_succ (Fin.isLt _)),
        notBoth, whenSet, Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc]
      constructor
      · rintro ⟨b,m,e,i,r,n,t⟩
        exact ⟨n,m,fun j => ⟨(b j).1,(b j).2.1⟩,fun j => (b j).2.2,e,
            fun j => (r j).1,fun j => (r j).2,i,t⟩
      · rintro ⟨n,m,b,c,e,l,u,i,t⟩
        exact ⟨fun j => ⟨(b j).1,(b j).2,c j⟩,m,e,i,fun j => ⟨l j,u j⟩,n,t⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x hx => ⟨x,(rows d x).mp hx,rfl,(same d x).symm⟩
    · exact fun d _ x hx => ⟨x,(rows d x).mpr hx,rfl,same d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
