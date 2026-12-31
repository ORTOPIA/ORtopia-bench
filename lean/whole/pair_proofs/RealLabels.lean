import PlanGraph
import Submission
import Mathlib.Data.Real.Basic
set_option autoImplicit false
open Contract PlanGraph Pilot
namespace RuleLabels
noncomputable section

def realP (i j k : Nat) : Parameter :=
  ⟨⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance⟩, i, j, k,
    (fun _ _ => sub_nonpos), (fun _ _ => sub_nonneg)⟩

theorem repeatMul (k : Nat) (x : ℝ) :
    sum k (fun _ => (1 : ℝ)) * x = sum k (fun _ => x) := by
  induction k with
  | zero => simp [sum]
  | succ k ih => simp only [sum, add_mul, one_mul, ih]

theorem sumAdd (n : Nat) (a b : Fin n → ℝ) :
    sum n a + sum n b = sum n (fun i => a i + b i) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum]
    rw [add_add_add_comm, ih]

variable {i j k : Nat}
theorem rows (d : Data (realP i j k)) (x : Decision (realP i j k)) :
    (asModel _ (Reference.model _)).feasible d x ↔ (submitted _).feasible d x := by
  let p := realP i j k
  constructor
  · rintro ⟨hp,hn,hl,hm,hc,hs,hb,ha,hr,_⟩
    refine ⟨hc, fun n h u v => hp n u v h,
      fun n h => (p.subLeZero _ _).mp (hl n h),
      fun n h u => hn n u h, ?_, fun n h u => hs n u h, hr, hb, ha⟩
    intro n h
    exact le_trans ((p.zeroLeSub _ _).mp (hm n h)) (le_of_eq (repeatMul k (x.label n)))
  · rintro ⟨hc,hp,hl,hn,hm,hs,hr,hb,ha⟩
    refine ⟨fun n u v h => hp n h u v, fun n u h => hn n h u,
      fun n h => (p.subLeZero _ _).mpr (hl n h), ?_, hc,
      fun n u h => hs n h u, hb, ha, hr, trivial⟩
    intro n h
    exact (p.zeroLeSub _ _).mpr (le_trans (hm n h) (le_of_eq (repeatMul k (x.label n)).symm))

theorem score (d : Data (realP i j k)) (x : Decision (realP i j k)) :
    (asModel _ (Reference.model _)).value d x = (submitted _).value d x := by
  change sum i (fun n => if d.positive n = true then (d.weight n : ℝ) * x.label n else 0) +
    sum i (fun n => if d.positive n = false then (d.weight n : ℝ) * (1 - x.label n) else 0) =
    sum i (fun n => (d.weight n : ℝ) * (if d.positive n = true then x.label n else 1 - x.label n))
  rw [sumAdd]
  congr 1
  funext n
  cases h : d.positive n <;> simp [h]

theorem realGraph (i j k : Nat) :
    let p := realP i j k
    Equivalent (asModel p (Reference.model p)) (submitted p) := by
  intro p
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    exact ⟨x, (rows d x).mp hx, rfl, (score d x).symm⟩
  · intro d _ x hx
    exact ⟨x, (rows d x).mpr hx, rfl, score d x⟩

-- The subtraction laws place no restriction on multiplication.
abbrev capped : Parameter :=
  ⟨{Pilot.integers with mul := ⟨fun (a b : Int) => min 1 (a*b)⟩}, 1, 0, 2,
    (show ∀ a b : Int, a-b ≤ 0 ↔ a ≤ b from by intros; omega),
    (show ∀ a b : Int, 0 ≤ a-b ↔ b ≤ a from by intros; omega)⟩
def sample : Data capped := ⟨fun _ => 1, fun _ => false, fun _ _ => 0, 1⟩
def point : Decision capped := ⟨fun _ _ => 0, fun _ => 1, fun _ _ => 1⟩

theorem strictGraph :
    ¬ ∀ p : GParam, Equivalent (asModel p (Reference.model p)) (submitted p) := by
  intro all
  refine candOnly (a := asModel capped (Reference.model capped)) (b := submitted capped)
    sample point ?_ ?_ ?_ (all capped)
  · exact ⟨fun _ => (by decide : (0:Int) ≤ 1), fun _ _ => Or.inl rfl⟩
  · exact ⟨fun _ => (by decide : (0:Int) ≤ 1), fun _ h => Bool.noConfusion h,
      fun _ h => Bool.noConfusion h, fun _ _ _ => (by decide : (1:Int) ≤ 1 + 0),
      fun _ _ => (by decide : (0:Int)+1+1 ≤ 0+1+1),
      fun _ _ _ => (by decide : (1:Int)-0 ≤ 1),
      fun _ _ => Or.inl rfl, fun _ => Or.inr rfl, fun _ _ => Or.inr rfl⟩
  · rintro ⟨z,hz,_,_⟩
    change Decision capped at z
    have h0 := hz.2.1 0 0 rfl
    have h1 := hz.2.1 0 1 rfl
    have hn := hz.2.2.2.1 0 rfl
    change (1:Int) ≤ (z.hits 0 0 : Int) + 0 at h0
    change (1:Int) ≤ (z.hits 0 1 : Int) + 0 at h1
    change (0:Int) ≤ min 1 ((0+1+1)*(z.label 0 : Int)) - (0 + (z.hits 0 0 : Int) + (z.hits 0 1 : Int)) at hn
    have cap := min_le_left (1:Int) ((0+1+1)*(z.label 0 : Int))
    omega
end
end RuleLabels
#print axioms RuleLabels.strictGraph
#print axioms RuleLabels.realGraph
