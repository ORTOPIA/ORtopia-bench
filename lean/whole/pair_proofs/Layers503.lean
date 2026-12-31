import Parameterized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Published two-line layered specialization only. This is not a proof of equality
of arbitrary continuous network models or of the measure-theoretic reduction. -/
namespace Layers503
open WholeReference Classical
noncomputable section
attribute [local instance] Classical.propDecidable

theorem hit (e D : ℕ) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1/4) :
    (e : ℝ) + u ≤ D + (1/2 : ℝ) ↔ e ≤ D := by
  constructor
  · intro h
    by_contra hn
    have q : ((D+1 : ℕ) : ℝ) ≤ e := Nat.cast_le.mpr (Nat.lt_of_not_ge hn)
    push_cast at q
    linarith
  · intro h
    have q : (e : ℝ) ≤ D := Nat.cast_le.mpr h
    linarith

theorem ordered (u v : ℝ) (hu : u ≤ 1/8) (hv : 0 ≤ v) :
    1 + u < 2 + v := by linarith

structure Compressed (p : Parameter) where
  prob : ℕ → p.Station → ℕ → ℝ
  boardFirst : ℕ → p.Station → ℕ → Prop

variable {p : Parameter}

def encode (x : Compressed p) : Plan p :=
  ⟨x.prob, fun k j e => ¬ x.boardFirst k j e⟩

def decode (x : Plan p) : Compressed p :=
  ⟨x.table, fun k j e => ¬ x.takeSecond k j e⟩

theorem back (x : Compressed p) : decode (encode x) = x := by
  cases x
  simp [decode, encode]

theorem forth (x : Plan p) : encode (decode x) = x := by
  cases x
  simp [decode, encode]

def ride (d : Input p) (x : Compressed p) (k : ℕ) (j : p.Station) (e : ℕ)
    (line : Prop) (wait r0 r1 r2 r3 : ℕ) : ℝ :=
  let f := fun (s t : ℕ) => (d.weight k j line s : ℝ) *
    x.prob (k+1) (d.nextStation k j line) (e + (wait + t))
  (f 0 r0 + f 1 r1 + f 2 r2 + f 3 r3) / 32

def decision (b : Prop) (a c v : ℝ) : Prop :=
  if b then v = a ∧ c ≤ a else v = c ∧ a ≤ c

theorem localStep (b : Prop) (a c v : ℝ) :
    decision b a c v ↔ (v = max a c ∧ v = if ¬b then c else a) := by
  by_cases hb : b
  · simp only [decision, if_pos hb, if_neg (not_not.mpr hb)]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨(max_eq_left h).symm, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, (le_max_right v c).trans_eq h.symm⟩
  · simp only [decision, if_neg hb, if_pos hb]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨(max_eq_right h).symm, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, (le_max_left a v).trans_eq h.symm⟩

def reduced (d : Input p) (x : Compressed p) : Prop :=
  (∀ j e, x.prob d.layers j e = if e ≤ d.deadline then 1 else 0) ∧
  ∀ k, k < d.layers → ∀ j e, decision (x.boardFirst k j e)
    (ride d x k j e False 1 1 2 8 9) (ride d x k j e True 2 2 3 4 5)
    (x.prob k j e)

theorem feasible (d : Input p) (x : Compressed p) :
    reduced d x ↔ (model p).feasible d (encode x) := by
  unfold reduced
  simp [localStep, model, ride, encode]

theorem pairs (d : Input p) (y : Plan p) (v : ℝ) :
    (∃ x : Compressed p, reduced d x ∧ encode x = y ∧ x.prob 0 d.origin 0 = v) ↔
    (∃ x : Plan p, (model p).feasible d x ∧ (model p).observe d x = y ∧
      (model p).value d x = v) := by
  constructor
  · rintro ⟨x, h, rfl, hv⟩
    exact ⟨encode x, (feasible d x).mp h, rfl, hv⟩
  · rintro ⟨x, h, rfl, hv⟩
    exact ⟨decode x, (feasible d _).mpr (by rw [forth]; exact h), forth x, hv⟩

end
end Layers503

#print axioms Layers503.hit
#print axioms Layers503.ordered
#print axioms Layers503.back
#print axioms Layers503.forth
#print axioms Layers503.feasible
#print axioms Layers503.pairs
