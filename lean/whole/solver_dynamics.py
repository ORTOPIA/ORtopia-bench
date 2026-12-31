"""Identify convolution formulas for a scalar linear state and its integral.

Derive the state from controls by induction, including the initial sample.
Establish uniqueness for every feasible lift and transform the baseline at
zero input separately. Each submitted row, terminal condition, and objective
is checked by Lean against the resulting formulas.
"""
import re


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Ring")


def _shape(reference, compiled):
    rows = compiled.get("feasible", "")
    if (compiled.get("observe") != "x" or rows.count("List.foldr") < 2
            or "∑" not in rows or "^" not in rows or "∑" not in compiled.get("value", "")):
        return None
    if not all(word in reference for word in (
            "structure Decision", "def speedWithout", "def posWithout", "def inside",
            "x.control", "d.relaxation", "d.jam", "d.discharge", "x.position", "x.speed",
            "d.critical", "d.track", "d.inputWeight", "d.bottleneck", "d.limit", "d.reference")):
        return None
    dims = re.findall(r"abbrev (?:Period|Date) .*?:= Fin \(p\.([A-Za-z]\w*)\s*\+\s*(\d{1,3})\)", reference)
    if len(dims) != 2 or dims[0][0] != dims[1][0]:
        return None
    count = int(dims[0][1])
    if count < 1 or int(dims[1][1]) != count + 1:
        return None
    return dims[0][0], count


def applicable(reference, compiled):
    return _shape(reference, compiled) is not None


def source(reference, compiled):
    shape = _shape(reference, compiled)
    if shape is None:
        raise ValueError("expected a finite response with interval guards")
    axis, offset = shape
    return (_PROOF.replace("@axis@", axis).replace("@steps@", str(offset))
            .replace("@dates@", str(offset+1)))


# The uniqueness argument adapts the trajectory lemma in unified/supplement.
_PROOF = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

open WholeReference
open scoped BigOperators
namespace Response
variable {n : ℕ}
def prefixSum (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j, if j.val < k then f j else 0
theorem stepSum (f : Fin n → ℝ) (i : Fin n) :
    prefixSum f (i.val+1) = prefixSum f i.val + f i := by
  have single : f i = ∑ j : Fin n, if j.val = i.val then f j else 0 := by simp [Fin.val_inj]
  unfold prefixSum
  rw [single, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | omega | ring

def vel (a b v : ℝ) (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  a^k*v + b * prefixSum (fun j => a^(k-1-j.val)*u j) k
theorem accel (a b v : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    vel a b v u (i.val+1) = a * vel a b v u i.val + b * u i := by
  have h : prefixSum (fun j => a^(i.val-j.val)*u j) i.val =
      a * prefixSum (fun j => a^(i.val-1-j.val)*u j) i.val := by
    unfold prefixSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · dsimp only
      rw [show i.val-j.val = (i.val-1-j.val)+1 by omega,pow_succ]
      ring
    · simp
  unfold vel
  rw [stepSum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, h, pow_succ]
  ring
variable {p : Parameter} (d : Input p) (u : Plan p)
def v (k : ℕ) : ℝ := vel (1-2/d.relaxation) (2/d.relaxation) d.speed u k
def z (k : ℕ) : ℝ := d.position + 2*(∑ j ∈ Finset.range k, v d u j)
def lift : Decision p := ⟨u, fun i => v d u i.val, fun i => z d u i.val⟩
theorem origin : (lift d u).speed 0 = d.speed ∧ (lift d u).position 0 = d.position := by
  simp [lift,v,vel,prefixSum,z]
theorem evolve (t : Period p) :
    (lift d u).speed t.succ = (1-2/d.relaxation)*(lift d u).speed t.castSucc +
      (2/d.relaxation)*u t ∧
    (lift d u).position t.succ = (lift d u).position t.castSucc + 2*(lift d u).speed t.castSucc := by
  refine ⟨accel _ _ _ u t, ?_⟩
  change z d u (t.val+1) = z d u t.val + 2*v d u t.val
  simp only [z,Finset.sum_range_succ]
  ring

theorem tailSum (f : ℕ → ℝ) (t : Fin n) :
    ∑ j ∈ Finset.range (t.val+1), f j =
    f 0 + prefixSum (fun i : Fin n => f (i.val+1)) t.val := by
  have aux (k : ℕ) (hk : k < n) : ∑ j ∈ Finset.range (k+1), f j =
      f 0 + prefixSum (fun i : Fin n => f (i.val+1)) k := by
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), stepSum _ (⟨k,by omega⟩ : Fin n)]
      simp [add_assoc]
  exact aux _ t.isLt
theorem uniqueness (x : Decision p) (hx : (model p).feasible d x) :
    x = lift d x.control := by
  have e (n : ℕ) (hn : n < p.@axis@+@dates@) :
      x.speed ⟨n,hn⟩ = (lift d x.control).speed ⟨n,hn⟩ ∧
      x.position ⟨n,hn⟩ = (lift d x.control).position ⟨n,hn⟩ := by
    induction n with
    | zero => exact ⟨hx.1.trans (origin d x.control).1.symm,hx.2.1.trans (origin d x.control).2.symm⟩
    | succ n ih =>
      let t : Period p := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
      have h := hx.2.2.2.2.2.2 t
      have g := evolve d x.control t
      have prev : x.speed t.castSucc = (lift d x.control).speed t.castSucc ∧
          x.position t.castSucc = (lift d x.control).position t.castSucc :=
        ih (Nat.lt_of_succ_lt hn)
      exact ⟨h.1.trans (by rw [prev.1]; exact g.1.symm),
        h.2.1.trans (by rw [prev.1,prev.2]; exact g.2.symm)⟩
  have a : x.speed = (lift d x.control).speed := funext fun t => (e t.val t.isLt).1
  have b : x.position = (lift d x.control).position := funext fun t => (e t.val t.isLt).2
  exact congrArg₂ (Decision.mk x.control) a b


def after (t : Period p) : ℝ :=
  (1-2/d.relaxation)^(t.val+1) * d.speed + (2/d.relaxation) *
    ∑ i : Period p, if i.val ≤ t.val then (1-2/d.relaxation)^(t.val-i.val) * u i else 0
def accumulated (f : Period p → ℝ) (t : Period p) := d.position + 2*(d.speed + prefixSum f t.val)
def base (i : Period p) := (1-2/d.relaxation)^(i.val+1) * d.speed

theorem after_eq (t : Period p) : v d u (t.val+1) = after d u t := by
  simp only [v, vel, after, prefixSum, Nat.lt_succ_iff, Nat.add_sub_cancel]
theorem speed_eq (t : Period p) : (lift d u).speed t.succ = after d u t := after_eq d u t
theorem position_eq (t : Period p) :
    (lift d u).position t.succ = accumulated d (after d u) t := by
  change z d u (t.val+1) = _
  unfold z accumulated
  rw [tailSum _ t]
  have zero : v d u 0 = d.speed := (origin d u).1
  rw [zero, show (fun i : Period p => v d u (i.val+1)) = after d u from funext (after_eq d u)]
theorem base_eq (t : Period p) :
    posWithout d.speed d.position d.relaxation (t.val+1) = accumulated d (base d) t := by
  unfold posWithout accumulated
  rw [tailSum _ t]
  simp only [speedWithout, pow_zero, one_mul]
  rfl

def guards (l : List (ℝ × ℝ)) (x y c : ℝ) : Prop :=
  l.foldr (fun s rest => rest ∧ (s.1 < x ∧ x < s.2 → y = c)) True
theorem pieces (l : List (ℝ × ℝ)) (x y c : ℝ) :
    (inside x l → y = c) ↔ guards l x y c := by
  induction l with
  | nil => simp [inside,guards]
  | cons s l ih =>
    change _ ↔ guards l x y c ∧ _
    rw [← ih]
    constructor
    · intro h
      exact ⟨fun ⟨z,hz,he⟩ => h ⟨z,List.mem_cons_of_mem s hz,he⟩,fun he => h ⟨s, by simp,he⟩⟩
    · rintro ⟨h,h'⟩ ⟨z,hz,he⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h' he
      · exact h ⟨z,hz,he⟩

def listed : Prop :=
  (∀ t : Period p, t.val = 0 → 0 ≤ u t ∧ u t ≤ min d.limit d.bottleneck) ∧
  (∀ t : Period p, t.val = p.@axis@+@steps@-1 → after d u t = 0 ∧
    |d.reference t - accumulated d (after d u) t| < d.tolerance) ∧
  (∀ t i j, guards (d.jam t i j) (accumulated d (after d u) t) (after d u t) 0) ∧
  (∀ t i j, guards (d.discharge t i j) (accumulated d (after d u) t) (after d u t) (d.critical i))

theorem rows : (model p).feasible d (lift d u) ↔ listed d u := by
  constructor
  · rintro ⟨_,_,ht,hv,hl,hu,hf⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro t he
      have et : t = 0 := Fin.ext he
      subst t
      exact ⟨hl,hu⟩
    · intro t he
      have et : t = Fin.last _ := Fin.ext he
      subst t
      rw [← speed_eq, ← position_eq]
      exact ⟨hv,ht⟩
    · intro t i j
      rw [← speed_eq, ← position_eq, ← pieces]
      exact ((hf t).2.2 i j).1
    · intro t i j
      rw [← speed_eq, ← position_eq, ← pieces]
      exact ((hf t).2.2 i j).2
  · rintro ⟨hi,hf,hj,hk⟩
    have last := hf (Fin.last _) rfl
    rw [← speed_eq, ← position_eq] at last
    refine ⟨(origin d u).1, (origin d u).2, last.2, last.1, (hi 0 rfl).1, (hi 0 rfl).2, ?_⟩
    intro t
    refine ⟨(evolve d u t).1, (evolve d u t).2, ?_⟩
    intro i j
    rw [speed_eq, position_eq, pieces, pieces]
    exact ⟨hj t i j,hk t i j⟩

def total :=
  (∑ t : Period p, ((1:ℝ)/2) * (d.track t * (d.reference t - accumulated d (after d u) t)^2
    + d.inputWeight t * (u t)^2)) -
  (∑ t : Period p, ((1:ℝ)/2) * (d.track t * (d.reference t - accumulated d (base d) t)^2))

theorem value : (model p).value d (lift d u) = total d u := by
  dsimp only [model, total]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [base_eq, position_eq]
  change (d.inputWeight t * (u t)^2 + _) / 2 = _
  ring

end Response
open Response

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1300000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x hx
      have eq := uniqueness d x hx
      refine ⟨x.control, ?_, rfl, ?_⟩
      · change listed d x.control
        apply (rows d x.control).mp
        rw [← eq]
        exact hx
      · exact (value d x.control).symm.trans (congrArg ((gold p).value d) eq.symm)
    · intro d _ u hu
      exact ⟨lift d u, (rows d u).mpr hu, rfl, value d u⟩
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
