"""Relate per-lane and aggregated FIFO constraints in release schedules.

The active lane is unique. A release on any other lane vanishes, and the
global bound of one release per item controls the remaining lane. This
lets the proof recover the cumulative FIFO inequalities in both directions
and justify the position bound for every lane. Both auxiliary values must
be nonnegative and leave the objective unchanged.
"""
import re

from whole import solver_inputs
from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = (
    "Mathlib.Data.Real.Basic",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Ring",
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
)


def _roles(reference, compiled):
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    raw = compiled.get("raw_type", "")
    if raw and re.sub(r"[\s()]", "", raw) != "GPlanp×ℝ×ℝ":
        return None
    src = re.sub(r"--[^\n]*", "", reference)
    axes = {axis + " p": count for axis, count in re.findall(
        r"^abbrev (\w+) \(p : Parameter\) := Fin \(p\.(\w+)\s*\+\s*1\)", src, re.M)}
    flags = {f.args: f.name[2:] for f in solver_inputs._fields(src, "Plan", "x") if f.result == "Bool"}
    for args, release in flags.items():
        if len(args) != 3 or args[0] != args[1] or args[0] not in axes or args[0] == args[2]:
            continue
        lane = flags.get(args[1:])
        placement = flags.get(args[:2])
        if lane and placement:
            return lane, release, placement, axes[args[0]]
    return None


def applicable(reference, compiled):
    return _roles(reference, compiled) is not None


def source(reference, compiled):
    roles = _roles(reference, compiled)
    if not roles:
        raise ValueError("expected a slot sequence with a lane and release relation")
    lane, release, placement, count = roles
    names = re.findall(r"^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M)
    opening = "ortopia_open hd [" + ", ".join(names) + "]" if names else "skip"
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    return ((TACTIC if names else "") + _BODY.replace("@defs@", defs)
            .replace("@open@", opening).replace("@lane@", lane).replace("@released@", release)
            .replace("@placement@", placement).replace("@count@", count))


_BODY = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private def BV (b : Bool) : ℝ := if b then 1 else 0
private theorem toBV (b : Bool) : (if b then (1 : ℝ) else 0) = BV b := rfl
private theorem bv0 (b : Bool) : 0 ≤ BV b := by cases b <;> simp [BV]
private theorem bv1 (b : Bool) : BV b ≤ 1 := by cases b <;> simp [BV]
private theorem bvEq (b : Bool) : BV b = 0 ↔ b = false := by cases b <;> simp [BV]
private theorem newEntry {n : ℕ} (t : Fin n) (f : Fin (n+1) → ℝ) :
    (∑ u : Fin (n+1), if u.val + 1 = t.val + 1 + 1 then f u else 0) = f t.succ := by
  have h : ∀ u : Fin (n+1), (u.val + 1 = t.val + 1 + 1) ↔ u = t.succ := by
    intro u
    rw [Fin.ext_iff]
    simp
  simp only [h, Fintype.sum_ite_eq']
private theorem earlier (i j : ℕ) : (i+1 < j+1) ↔ i < j := by omega
private theorem later (i j : ℕ) : (i+1 ≤ j+1) ↔ i ≤ j := by omega
private theorem firstSlot (i : ℕ) : (1 < i+1) ↔ 0 < i := by omega
private theorem bound1 (i j k : ℕ) : i+1+k ≤ j+1 ↔ i+k ≤ j := by omega
private theorem bound2 (i j k : ℕ) : i+1 ≤ j+1+k ↔ i ≤ j+k := by omega
private theorem intIte (q : Prop) [Decidable q] (a b : ℤ) :
    ((if q then a else b : ℤ) : ℝ) = if q then (a : ℝ) else (b : ℝ) := by split <;> rfl
private theorem postponeGuard {P : Prop} {I : Type} {Q : I → Prop} :
    (P → ∀ i, Q i) ↔ (∀ i, P → Q i) :=
  ⟨fun h i p => h p i, fun h p i => h i p⟩
private theorem absRow (a b c : ℝ) : |a-b| ≤ c ↔ a-b ≤ c ∧ b-a ≤ c := by
  rw [abs_sub_le_iff]
private theorem fifo (a b c d : ℝ) :
    (a+b+(c+d) ≤ 1+1+1) ↔ c+d+a+b ≤ 3 := by constructor <;> intro h <;> linarith
private theorem config (a b c : ℝ) :
    (a+b-1 ≤ c) ↔ a+b ≤ c+1 := sub_le_iff_le_add
private theorem shifted (a b : ℝ) :
    ((1-b)*a+1) = a+1-a*b := by ring
private theorem balance (q : Prop) [Decidable q] (a b : ℝ) :
    (if q then a-b else 0) = (if q then a else 0) - (if q then b else 0) := by
  by_cases h : q <;> simp [h]

private theorem laneConfig (a b : Bool) (c : ℝ) :
    (c+BV a-1 ≤ BV b) ↔ BV a+c-1 ≤ BV b := by rw [add_comm c]
private theorem lowerPos (a b c : ℝ) :
    (a+1-b ≤ c) ↔ 1+a-c ≤ b := by constructor <;> intro h <;> linarith
private theorem upperPos (a b c : ℝ) :
    (a-(b+1) ≤ c) ↔ a ≤ 1+b+c := by constructor <;> intro h <;> linarith
private theorem castIdx {n : ℕ} (i j : Fin n) : (i.val : ℝ) ≤ j.val ↔ i.val ≤ j.val := Nat.cast_le

section
variable {n m : ℕ} {L : Fin n → Fin m → Bool} {R : Fin n → Fin n → Fin m → Bool}
private def laneCore (L : Fin n → Fin m → Bool) (R : Fin n → Fin n → Fin m → Bool) : Prop :=
  (∀ v, (∑ l, BV (L v l)) = 1) ∧
  (∀ v, (∑ i, ∑ l, BV (R i v l)) ≤ 1) ∧
  (∀ i v l, i.val < v.val → R i v l = false)
private def gateTotal (L : Fin n → Fin m → Bool) (R : Fin n → Fin n → Fin m → Bool) : Prop :=
  ∀ v l, (∑ i, BV (R i v l)) ≤ BV (L v l)
private def gateEach (L : Fin n → Fin m → Bool) (R : Fin n → Fin n → Fin m → Bool) : Prop :=
  ∀ i v l, BV (R i v l) ≤ BV (L v l)
private theorem sumBV {k : ℕ} (f : Fin k → Bool) (j : Fin k) : BV (f j) ≤ ∑ s, BV (f s) :=
  Finset.single_le_sum (fun i _ => bv0 (f i)) (Finset.mem_univ _)
private theorem laneGate (h : laneCore L R) : gateTotal L R ↔ gateEach L R := by
  constructor
  · intro H i v l
    exact (sumBV (fun j => R j v l) i).trans (H v l)
  · intro H v l
    cases e : L v l with
    | false =>
      have hz : ∀ i, BV (R i v l) = 0 := fun i =>
        le_antisymm (by simpa [e, BV] using H i v l) (bv0 _)
      simp [hz,show BV false = 0 by rfl]
    | true =>
      change _ ≤ 1
      exact (Finset.sum_le_sum (fun i _ => sumBV (R i v) l)).trans (h.2.1 v)
private theorem laneMass (h : laneCore L R) (i v : Fin n) : (∑ l, BV (R i v l)) ≤ 1 :=
  (Finset.single_le_sum (f := fun a => ∑ l, BV (R a v l))
    (fun a _ => Finset.sum_nonneg (fun _ _ => bv0 _)) (Finset.mem_univ i)).trans (h.2.1 v)
private theorem laneExists (h : laneCore L R) (v : Fin n) : ∃ l, L v l = true := by
  by_contra! hn
  have hh := h.1 v
  simp [hn,BV] at hh
private theorem laneOnly (h : laneCore L R) (g : gateEach L R)
    (i v : Fin n) (l : Fin m) (e : L v l = true) : (∑ j, BV (R i v j)) = BV (R i v l) := by
  apply Fintype.sum_eq_single l
  intro j ne
  apply le_antisymm _ (bv0 _)
  refine (g i v j).trans ?_
  have ht := h.1 v
  have hpair : BV (L v j) + BV (L v l) ≤ ∑ a, BV (L v a) := by
    calc
      _ = ∑ a ∈ ({j, l} : Finset (Fin m)), BV (L v a) := by simp [ne]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bv0 _)
  rw [ht,e,show BV true = 1 by rfl] at hpair
  exact (add_le_iff_nonpos_left).mp hpair

private def laneA (L : Fin n → Fin m → Bool) (R : Fin n → Fin n → Fin m → Bool) : Prop :=
  ∀ k v i l, k.val < v.val → v.val ≤ i.val →
    BV (L k l) + BV (L v l) + (∑ j, BV (R i v j)) - 2 ≤
      ∑ a, if k.val ≤ a.val ∧ a.val < i.val then (∑ j, BV (R a k j)) else 0
private def laneB (L : Fin n → Fin m → Bool) (R : Fin n → Fin n → Fin m → Bool) : Prop :=
  ∀ i v k l, k.val < v.val → BV (R i v l) + BV (L k l) - 1 ≤
      ∑ a, if a.val < i.val then BV (R a k l) else 0
private theorem laneRows (h : laneCore L R) (g : gateEach L R) : laneA L R ↔ laneB L R := by
  have same (i k : Fin n) (l : Fin m) (hk : L k l = true) :
      (∑ a : Fin n, if k.val ≤ a.val ∧ a.val < i.val then (∑ j, BV (R a k j)) else 0) =
       ∑ a : Fin n, if a.val < i.val then BV (R a k l) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : k.val ≤ a.val
    · simp only [ha, true_and, laneOnly h g a k l hk]
    · simp [ha, h.2.2 a k l (lt_of_not_ge ha), BV]
  constructor
  · intro H i v k l hk
    have pos : 0 ≤ ∑ a : Fin n, if a.val < i.val then BV (R a k l) else 0 :=
      Finset.sum_nonneg fun a _ => by split <;> first | exact bv0 _ | exact le_rfl
    by_cases hi : v.val ≤ i.val
    · by_cases a : L k l = true
      · by_cases b : L v l = true
        · have hh := H k v i l hk hi
          rw [same i k l a, laneOnly h g i v l b, a, b,show BV true = 1 by rfl] at hh
          rw [a,show BV true = 1 by rfl]
          linarith only [hh]
        · have hh := g i v l
          simp [BV,b] at hh
          simp [BV] at pos ⊢
          linarith only [pos, hh, show (if L k l then (1:ℝ) else 0) ≤ 1 from bv1 _]
      · have z : BV (L k l) = 0 := by simp [BV,a]
        rw [z]
        linarith only [bv1 (R i v l),pos]
    · rw [h.2.2 i v l (lt_of_not_ge hi), show BV false = 0 by rfl]
      linarith only [bv1 (L k l),pos]
  · intro H k v i l hk hi
    have pos : 0 ≤ ∑ a : Fin n, if k.val ≤ a.val ∧ a.val < i.val then (∑ j, BV (R a k j)) else 0 :=
      Finset.sum_nonneg fun a _ => by split <;> first | exact Finset.sum_nonneg (fun _ _ => bv0 _) | exact le_rfl
    by_cases a : L k l = true
    · by_cases b : L v l = true
      · have hh := H i v k l hk
        rw [same i k l a, laneOnly h g i v l b, a,b,show BV true = 1 by rfl]
        rw [a,show BV true = 1 by rfl] at hh
        linarith only [hh]
      · have z : BV (L v l) = 0 := by simp [BV,b]
        rw [z]
        linarith only [pos, bv1 (L k l), laneMass h i v]
    · have z : BV (L k l) = 0 := by simp [BV,a]
      rw [z]
      linarith only [pos,bv1 (L v l),laneMass h i v]
private theorem laneOrder (h : laneCore L R) (g : gateEach L R)
    (pos : Fin n → ℝ) (N : ℝ) (hn : 0 ≤ N) :
    (∀ i v : Fin n, v.val < i.val → 1 - N*(1 - ∑ l, BV (R i v l)) ≤ pos i - pos v) ↔
    (∀ (i v : Fin n) (l : Fin m), v.val < i.val → 1 - N*(1-BV (R i v l)) ≤ pos i - pos v) := by
  constructor
  · intro H i v l hv
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (sumBV (R i v) l) 1) hn) 1) (H i v hv)
  · intro H i v hv
    obtain ⟨l,e⟩ := laneExists h v
    rw [laneOnly h g i v l e]
    exact H i v l hv

private theorem laneTransfer (L : Fin n → Fin m → Bool) (R : Fin n → Fin n → Fin m → Bool)
    (pos : Fin n → ℝ) (N : ℝ) (hn : 0 ≤ N) (h : laneCore L R) :
    (gateTotal L R ∧ laneA L R ∧
      ∀ i v : Fin n, v.val < i.val → 1 - N*(1 - ∑ l, BV (R i v l)) ≤ pos i - pos v) ↔
    (gateEach L R ∧ laneB L R ∧
      ∀ (i v : Fin n) (l : Fin m), v.val < i.val → 1 - N*(1-BV (R i v l)) ≤ pos i - pos v) := by
  rw [laneGate h]
  constructor
  · rintro ⟨g,a,b⟩
    exact ⟨g,(laneRows h g).mp a,(laneOrder h g pos N hn).mp b⟩
  · rintro ⟨g,a,b⟩
    exact ⟨g,(laneRows h g).mpr a,(laneOrder h g pos N hn).mpr b⟩
end

-- Construct all three derived constraints before matching the other
-- rows. A missing premise makes the proof search fail as a single step.
private theorem toEach {P Q C A B : Prop} (h : P) (step : C → (A ↔ B))
    (c : C) (row : A) (finish : P ∧ B → Q) : Q :=
  finish ⟨h, (step c).mp row⟩
private theorem toTotal {P Q C A B : Prop} (h : P) (step : C → (A ↔ B))
    (c : C) (row : B) (finish : P ∧ A → Q) : Q :=
  finish ⟨h, (step c).mpr row⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2200000 =>
    apply Pilot.Finding.equivalent
    intro p
    suffices cert : ∀ (d : GInput p) (x : GPlan p) (y z : ℝ),
      ((submitted p).feasible d (x,y,z) ↔ (gold p).feasible d x ∧ 0 ≤ y ∧ 0 ≤ z) ∧
      (submitted p).value d (x,y,z) = (gold p).value d x by
      apply PlanGraph.equivalentOfTransfers
      · rfl
      · intro d hd x hx
        exact ⟨(x,0,0), (cert d x 0 0).1.mpr ⟨hx, le_rfl, le_rfl⟩, rfl, (cert d x 0 0).2⟩
      · rintro d hd ⟨x,y,z⟩ hx
        exact ⟨x, ((cert d x y z).1.mp hx).1, rfl, (cert d x y z).2.symm⟩
    intro d x y z
    constructor
    swap
    · rfl
    have hd := True.intro
    dsimp only [@defs@]
    @open@
    try simp only [forall_and, gt_iff_lt, ge_iff_le, and_imp, newEntry, earlier, later,
      firstSlot, bound1, bound2, Fin.le_def, Fin.lt_def, absRow, postponeGuard]
    try simp only [← Int.cast_le (R := ℝ), ← Nat.cast_le (α := ℝ), ← Nat.cast_inj (R := ℝ),
      Nat.cast_sum, Nat.cast_one, Nat.cast_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ite, Int.cast_sum, Int.cast_sub, Int.cast_add, Int.cast_mul,
      intIte, Int.cast_one, Int.cast_zero, Int.cast_natCast, Int.cast_ofNat]
    try simp only [toBV, bv0, bv1, bvEq, true_and, and_true, forall_const, fifo, shifted,
      balance, Finset.sum_sub_distrib]
    try simp only [castIdx, laneConfig, lowerPos, upperPos]
    have step := laneTransfer x.@lane@ x.@released@
      (fun i => ∑ j, ((j.val : ℝ)+1) * BV (x.@placement@ i j))
      ((p.@count@ : ℝ)+1) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    unfold laneCore gateTotal laneA gateEach laneB at step
    constructor
    · intro hx
      apply toTotal hx step
      · ortopia_from hx
      · ortopia_from hx
      · intro facts
        ortopia_from facts
    · intro hx
      apply toEach hx step
      · ortopia_from hx
      · ortopia_from hx
      · intro facts
        ortopia_from facts
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
