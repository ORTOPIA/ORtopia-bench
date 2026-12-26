import Proof
open WholeReference PlanGraph
open scoped BigOperators
set_option autoImplicit false
namespace Exact111
variable {p : Parameter}
structure Features (p : Parameter) where
  computed : Fin p.drivers → Fin p.orders → Prop
  b0 : Fin p.drivers → ℝ
  b1 : Fin p.drivers → ℝ
  b2 : Fin p.drivers → ℝ
  b3 : Fin p.drivers → ℝ
  b4 : Fin p.drivers → ℝ
  kind : Fin p.orders → ℝ
  fare : Fin p.orders → ℝ
  time : Fin p.drivers → Fin p.orders → ℝ
  future : Fin p.orders → ℝ
noncomputable def utilityFromFeatures (f : Features p) (i : Fin p.drivers) (j : Fin p.orders) : ℝ :=
  f.b0 i + f.b1 i * f.kind j + f.b2 i * f.fare j - f.b3 i * f.time i j + f.b4 i * f.future j
open Classical in
noncomputable def pack (d : Input p) (f : Features p) : Input p :=
  {d with attractiveness := fun i j => if f.computed i j then utilityFromFeatures f i j else d.attractiveness i j}

theorem consistent (d : Input p) (f : Features p) :
    pack d f = d ↔ ∀ i j, f.computed i j → d.attractiveness i j =
    f.b0 i + f.b1 i * f.kind j + f.b2 i * f.fare j - f.b3 i * f.time i j + f.b4 i * f.future j := by
  constructor
  · intro e i j h
    have z := congrArg (fun y : Input p => y.attractiveness i j) e
    simpa [pack, h, utilityFromFeatures] using z.symm
  · intro h
    have he : (pack d f).attractiveness = d.attractiveness := by
      funext i j
      by_cases a : f.computed i j
      · simp [pack, a, utilityFromFeatures, h i j a]
      · simp [pack, a]
    change { d with attractiveness := (pack d f).attractiveness } = d
    rw [he]

private theorem bits (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1) := by
  split <;> simp
private theorem every (α : Sort _) : (∀ _ : α, True) ↔ True :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩
private theorem mulBit (v : ℝ) (P : Prop) [Decidable P] :
    v * (if P then (1 : ℝ) else 0) = if P then v else 0 := by
  split <;> simp

theorem result (d : Input p) (f : Features p)
    (hf : ∀ i j, f.computed i j → d.attractiveness i j = utilityFromFeatures f i j)
    (hD : ∀ i, 0 < d.decline i) (hA : ∀ i j, 0 ≤ d.attractiveness i j)
    (x : Plan p) :
    pack d f = d ∧
    ((model p).feasible d x ↔ (submitted p).feasible (pack d f) x) ∧
    (model p).value d x = (submitted p).value (pack d f) x := by
  have e : pack d f = d := (consistent d f).mpr hf
  refine ⟨e,?_⟩
  rw [e]
  constructor
  · change _ ↔ actual_constraint p d x
    rw [cover_constraint p d x]
    have norm : sub3 p d x := by
      intro i
      rw [← Finset.sum_div, ← add_div]
      refine div_self (ne_of_gt (add_pos_of_pos_of_nonneg (hD i) ?_))
      apply nativeSumNonnegative
      intro j
      exact mul_nonneg (hA i j) (by split <;> norm_num)
    simp only [norm, actual_constraint, sub0, sub1, sub2, gold6, gold7,
      bits, every, menuCountCast, and_true, true_and]
  · change _ = actual_objective p d x
    rw [cover_objective p d x]
    simp only [actual_objective, sub4, gold8, WholeReference.model, WholeReference.displayedUtility,
      WholeReference.selectionProbability, menuCountCast, Nat.cast_pos, true_and, and_true, and_self, mulBit]
end Exact111
#check Exact111.consistent
#print axioms Exact111.consistent
#check Exact111.result
#print axioms Exact111.result
