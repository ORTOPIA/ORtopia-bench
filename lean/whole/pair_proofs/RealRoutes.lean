import PlanGraph
import Submission
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1800000
open Contract PlanGraph
namespace Cargo7
noncomputable section

-- The unrestricted pilot dictionary does not require the order to be
-- compatible with multiplication. Use the standard dual order on integers.
-- This is solely a contract counterexample, not a physical demand instance.
def dualP : Parameter :=
  ⟨⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
       (inferInstance : LE (OrderDual ℤ)), (inferInstance : LT (OrderDual ℤ))⟩, 1, 2, 1⟩

def sample : Data dualP :=
  ⟨fun _ => (-1 : ℤ), fun _ => 0, fun _ => 0, fun _ => (-1 : ℤ),
   fun _ _ => true, fun _ _ => true⟩

def witness : Decision dualP :=
  ⟨fun _ r => if r.val = 0 then 1 else 0, fun _ => 1⟩

theorem strictP0007 :
    ¬ ∀ p : GParam, Equivalent (asModel p (Reference.model p)) (submitted p) := by
  intro all
  refine refOnly (a := asModel dualP (Reference.model dualP))
    (b := submitted dualP) sample witness ?_ ?_ ?_ (all dualP)
  · exact ⟨fun _ => (by decide : (-1 : ℤ) < 0), fun _ => le_refl (0 : ℤ),
      fun _ => le_refl (0 : ℤ), fun _ => (by decide : (-1 : ℤ) ≤ 0)⟩
  · refine ⟨fun _ => rfl, ?_, fun _ => Or.inr rfl,
      fun _ _ => le_refl (1 : ℤ), ?_, trivial⟩
    · intro _
      change (-1 : ℤ) * 1 ≤ 0 + (0 + (-1) * 1 + (-1) * 0)
      decide
    · intro _ r _
      by_cases h : r.val = 0
      · exact Or.inr (if_pos h)
      · exact Or.inl (if_neg h)
  · rintro ⟨z,hz,hplan,_⟩
    change Plan dualP at z
    have hx : z.1 (0 : Fin 1) (1 : Fin 2) = (0 : ℤ) :=
      congrArg (fun a : Plan dualP => a.1 (0 : Fin 1) (1 : Fin 2)) hplan
    have scope : (1 : ℤ) ≤ z.1 (0 : Fin 1) (1 : Fin 2) :=
      hz.2.2.1 (0 : Fin 1) (1 : Fin 2)
    rw [hx] at scope
    exact (by decide : ¬ (1 : ℤ) ≤ 0) scope

def realP (n m a : ℕ) : Parameter :=
  ⟨⟨ℝ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance⟩,n,m,a⟩

private theorem moveReal (n : ℕ) (v : ℝ) (f : Fin n → ℝ) :
    v * Pilot.sum n f = Pilot.sum n (fun r => v * f r) := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih =>
    simp only [Pilot.sum, mul_add, ih]

theorem realP0007 (n m a : ℕ) :
    Equivalent (asModel (realP n m a) (Reference.model (realP n m a)))
      (submitted (realP n m a)) := by
  let p := realP n m a
  change Equivalent (asModel p (Reference.model p)) (submitted p)
  have left : ∀ x : p.num.R, 1*x=x := fun x : ℝ => one_mul x
  have vanish : ∀ x : p.num.R, 0*x=0 := fun x : ℝ => zero_mul x
  have right : ∀ x : p.num.R, x*0=0 := fun x : ℝ => mul_zero x
  have swap : ∀ x y z : p.num.R, x*y*z = x*(z*y) :=
    fun x y z : ℝ => (mul_assoc x y z).trans (congrArg (x * ·) (mul_comm y z))
  have move : ∀ (k : ℕ) (v : p.num.R) (f : Fin k → p.num.R),
      v * Pilot.sum k f = Pilot.sum k (fun r => v * f r) := moveReal
  have refl : ∀ x : p.num.R, x ≤ x := fun x : ℝ => le_refl x
  have zo : (0 : p.num.R) ≤ 1 := (zero_le_one : (0 : ℝ) ≤ 1)
  have nz : ¬ (1 : p.num.R) ≤ 0 := (not_le_of_gt zero_lt_one : ¬ (1 : ℝ) ≤ 0)
  have mask (b : Bool) (v : p.num.R) :
      (if b then (1 : p.num.R) else 0)*v = if b then v else 0 := by
    cases b <;> simp [left,vanish]
  let obs (d : Data p) (x : Decision p) : Plan p :=
    (fun i r => if d.allowed i r then x.take i r else 0, x.opened)
  have compare (d : Data p) (x : Decision p) :
      ((asModel p (Reference.model p)).feasible d x ↔
       (submitted p).feasible d (obs d x)) ∧
      (asModel p (Reference.model p)).value d x =
       (submitted p).value d (obs d x) := by
    have charge (i r) (c : p.num.R) :
        (if d.allowed i r then d.demand i * c * x.take i r else 0) =
          d.demand i * ((if d.allowed i r then x.take i r else 0)*c) := by
      cases d.allowed i r <;> simp [vanish,right,swap]
    have arc (i r j) :
        (if d.allowed i r then (if d.uses r j then x.take i r else 0) else 0) =
        (if d.uses r j then (if d.allowed i r then x.take i r else 0) else 0) := by
      cases d.allowed i r <;> cases d.uses r j <;> rfl
    have load (i r j) :
        (if d.allowed i r then (if d.uses r j then d.demand i * x.take i r else 0) else 0) =
        d.demand i * (if d.uses r j then (if d.allowed i r then x.take i r else 0) else 0) := by
      cases d.allowed i r <;> cases d.uses r j <;> simp [right]
    constructor
    · simp only [asModel,Reference.model,submitted,obs,mask,arc,load,move p.path,and_true]
      constructor
      · rintro ⟨hc,ha,hb,hl,hp⟩
        refine ⟨?_,hb,?_,hc,hl,ha⟩
        · intro i r
          cases h : d.allowed i r
          · exact Or.inl rfl
          · exact hp i r h
        · intro i r
          cases h : d.allowed i r
          · exact refl 0
          · rw [if_pos rfl, if_pos rfl]
            rcases hp i r h with h0|h1
            · rw [h0]; exact zo
            · rw [h1]; exact refl 1
      · rintro ⟨hp,hb,_,hc,hl,ha⟩
        refine ⟨hc,ha,hb,hl,?_⟩
        intro i r h
        simpa only [h, if_true] using hp i r
    · simp only [asModel,Reference.model,submitted,obs,mask,charge,move p.path]
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d _ x hx
    have h := compare d x
    exact ⟨obs d x,h.1.mp hx,rfl,h.2.symm⟩
  · intro d _ y hy
    change Plan p at y
    let x : Decision p := ⟨y.1,y.2⟩
    have ho : obs d x = y := by
      apply Prod.ext
      · funext i r
        change (if d.allowed i r then y.1 i r else 0) = y.1 i r
        cases h : d.allowed i r
        · have bound := hy.2.2.1 i r
          rw [if_neg (by simp [h])] at bound
          rcases hy.1 i r with h0|h1
          · exact h0.symm
          · rw [h1] at bound; exact (nz bound).elim
        · rfl
      · rfl
    have h := compare d x
    rw [ho] at h
    exact ⟨x,h.1.mpr hy,ho,h.2⟩

end
end Cargo7
#print axioms Cargo7.strictP0007
#print axioms Cargo7.realP0007
