import PlanGraph
import Submission
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12000
open WholeReference PlanGraph
open scoped BigOperators
namespace ResourceColumns
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam}

def ok (d : GInput p) (t : T p) (s : State p) (a : Action p) : Prop :=
  (t.val ≠ 0 ∨ ∀ i, (s i).val = p.capacity i) ∧
  ∀ j, a j = true → ∀ i, d.use i j ≤ ((s i).val : Int)
def col (d : GInput p) (t : T p) (s : State p) (a : Action p) : Prop :=
  (t.val = 0 → ∀ i, (s i).val = p.capacity i) ∧
  ∀ i j, (if a j then d.use i j else 0) ≤ ((s i).val : Int)

theorem column (d : GInput p) (t : T p) (s : State p) (a : Action p) :
    col d t s a ↔ ok d t s a := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨or_iff_not_imp_left.mpr (fun e => h (not_not.mp e)), fun j e i => ?_⟩
    simpa only [e, if_true] using k i j
  · rintro ⟨h,k⟩
    refine ⟨fun e => h.resolve_left (not_not.mpr e), fun i j => ?_⟩
    split
    · exact k j (by assumption) i
    · omega

def income (d : GInput p) (t : T p) (a : Action p) :=
  ∑ j, d.chance t j * d.fare j * (if a j then 1 else 0)
def remStock (d : GInput p) (t : T p) (s : State p) (a : Action p) (i : I p) : ℝ :=
  ((s i).val:ℝ) - ∑ j, d.chance t j * (d.use i j:ℝ) * (if a j then 1 else 0)
def stock (x : Allocation p) (t : T p) (i : I p) :=
  ∑ s : State p, ∑ a : Action p, ((s i).val : ℝ) * x.mass t s a
def carry (d : GInput p) (x : Allocation p) (t : T p) (i : I p) :=
  ∑ s, ∑ a, remStock d t s a i * x.mass t s a
def init (x : Allocation p) (i : I p) :=
  ∑ t : T p, if t.val = 0 then (∑ s, ∑ a, (p.capacity i : ℝ) * x.mass t s a) else 0

theorem atZero {n : Nat} (f : Fin (n+1) → ℝ) :
    (∑ t, if t.val = 0 then f t else 0) = f 0 := by
  rw [Finset.sum_eq_single (0 : Fin (n+1))]
  · simp
  · exact fun t _ ne => if_neg (fun e => ne (Fin.ext e))
  · simp
theorem initial (d : GInput p) (x : Allocation p)
    (hz : ∀ t s a, ¬ ok d t s a → x.mass t s a = 0) (i : I p) :
    init x i = stock x 0 i := by
  unfold init stock
  rw [atZero]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ok d 0 s a
  · rw [h.1.resolve_left (by simp) i]
  · rw [hz 0 s a h,mul_zero,mul_zero]

theorem primal (d : GInput p) (x : Allocation p) :
    (model p).feasible d (.inl x) ↔ (submitted p).feasible d (.inl x) := by
  change (p.primal = true ∧
    (∀ t s a, 0 ≤ x.mass t s a ∧ (¬ col d t s a → x.mass t s a = 0)) ∧
    (∀ t, (∑ s, ∑ a, x.mass t s a) = 1) ∧
    (∀ i, stock x 0 i = (p.capacity i : ℝ)) ∧
    ∀ t u : T p, t.val+1 = u.val → ∀ i, stock x u i = carry d x t i) ↔
    (p.primal = true ∧ (∀ t s a, ¬ ok d t s a → x.mass t s a = 0) ∧
    (∀ t s a, 0 ≤ x.mass t s a) ∧ (∀ t, (∑ s, ∑ a, x.mass t s a) = 1) ∧
    (∀ i, init x i = (p.capacity i : ℝ)) ∧
    (∀ t : T p, ∀ i, t.val < p.lastIndex →
      (if h : t.val+1 < p.lastIndex+1 then stock x ⟨t.val+1,h⟩ i else 0) = carry d x t i) ∧ True)
  simp only [column]
  constructor
  · rintro ⟨h,hx,hu,hi,hf⟩
    have hz := fun t s a => (hx t s a).2
    refine ⟨h,hz,fun t s a => (hx t s a).1,hu,
      fun i => (initial d x hz i).trans (hi i),?_, trivial⟩
    intro t i ht
    rw [dif_pos (show t.val+1 < p.lastIndex+1 by omega)]
    exact hf t ⟨t.val+1, by omega⟩ rfl i
  · rintro ⟨h,hz,hx,hu,hi,hf,_⟩
    refine ⟨h,fun t s a => ⟨hx t s a,hz t s a⟩,hu,
      fun i => (initial d x hz i).symm.trans (hi i),?_⟩
    intro t u e i
    have := u.isLt
    have hh := hf t i (by omega)
    have lt : t.val+1 < p.lastIndex+1 := by omega
    rw [dif_pos lt,show (⟨t.val+1,lt⟩ : T p) = u from Fin.ext e] at hh
    exact hh

theorem future (t : T p) (z : Valuation p) (c : I p → ℝ) (r b : ℝ) :
    (r ≤ b - (∑ u : T p, if t.val+1 = u.val then z.offset u + (∑ i, z.bid u i*c i) else 0)) ↔
    (r + (if h : t.val+1 < p.lastIndex+1 then z.offset ⟨t.val+1,h⟩ else 0) +
      (∑ i, (if h : t.val+1 < p.lastIndex+1 then z.bid ⟨t.val+1,h⟩ i else 0)*c i) ≤ b) := by
  rw [le_sub_iff_add_le]
  by_cases h : t.val+1 < p.lastIndex+1
  · rw [Finset.sum_eq_single (⟨t.val+1,h⟩ : T p)]
    · simp only [if_true, dif_pos h, add_assoc]
    · exact fun j _ hn => if_neg (fun e => hn (Fin.ext e.symm))
    · simp
  · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun (e : t.val+1 = j.val) => h (lt_of_eq_of_lt e j.isLt)))]
    simp [h]

theorem dual (d : GInput p) (z : Valuation p) :
    (model p).feasible d (.inr z) ↔ (submitted p).feasible d (.inr z) := by
  change (p.primal = false ∧ ∀ t s a, col d t s a →
    income d t a ≤ z.offset t + (∑ i, z.bid t i * ((s i).val:ℝ)) -
      (∑ u : T p, if t.val+1 = u.val then z.offset u + (∑ i, z.bid u i * remStock d t s a i) else 0)) ↔ _
  simp only [submitted,Sum.elim_inr,true_and,column,future]
  rfl

theorem score (d : GInput p) (x : GPlan p) :
    (model p).value d x = (submitted p).value d x := by
  cases x with
  | inl a => rfl
  | inr z => exact (atZero (fun t : T p => z.offset t + ∑ i, z.bid t i * (p.capacity i:ℝ))).symm

theorem both (p : GParam) : Equivalent (model p) (submitted p) := by
  have hf (d : GInput p) (x : GPlan p) :
      (model p).feasible d x ↔ (submitted p).feasible d x := by
    cases x with
    | inl a => exact primal d a
    | inr z => exact dual d z
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · exact fun d _ x h => ⟨x,(hf d x).mp h,rfl,(score d x).symm⟩
  · exact fun d _ x h => ⟨x,(hf d x).mpr h,rfl,score d x⟩
end
end ResourceColumns
#print axioms ResourceColumns.initial
#print axioms ResourceColumns.future
#print axioms ResourceColumns.primal
#print axioms ResourceColumns.dual
#print axioms ResourceColumns.both
