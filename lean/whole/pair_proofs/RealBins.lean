import PlanGraph
import Submission
import Mathlib.Data.Real.Basic
set_option autoImplicit false

open Contract PlanGraph
namespace Bin29
noncomputable section

-- The public pilot accepts natural numbers, whose subtraction is truncated.
def natP : Parameter :=
  ⟨⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
       inferInstance, inferInstance, inferInstance⟩, 1, 1, 1⟩

def sample : Data natP :=
  ⟨fun _ _ => 1, fun _ => 1, fun _ => 1, fun _ _ => 1,
   fun _ => 1, fun _ _ => 1, 0, True⟩

def witness : (submitted natP).Raw sample :=
  ((fun _ => (2 : ℕ), fun _ _ => 1), fun _ _ => 1)

theorem strictP0029 :
    ¬ ∀ p : GParam, Equivalent (asModel p (Reference.model p)) (submitted p) := by
  intro all
  refine candOnly (a := asModel natP (Reference.model natP))
    (b := submitted natP) sample witness ?_ ?_ ?_ (all natP)
  · exact ⟨trivial, fun _ _ => Nat.zero_le _, fun _ => Nat.zero_le _,
      fun _ => Nat.zero_le _, rfl, Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨fun _ => rfl, fun _ _ => (by decide : 1 ≤ (2 : ℕ)),
      fun _ _ => Nat.le_refl 1, fun _ => Nat.le_refl 1,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨z,hz,hplan,_⟩
    have eq : z.opened (0 : Fin 1) = (2 : ℕ) :=
      congrArg (fun a : Plan natP => a.1 (0 : Fin 1)) hplan
    have bit := hz.2.2.2.2.1.1 (0 : Fin 1)
    rw [eq] at bit
    exact (by decide : ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 1)) bit

-- This is a domain issue. The graph coincides on every scalar system
-- where the polynomial test defines exactly the two binary values.
theorem bitLaw (p : GParam)
    (law : ∀ x : p.num.R, x * (1 - x) = 0 ↔ Pilot.binary x) :
    Equivalent (asModel p (Reference.model p)) (submitted p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d _ x hx
    change Decision p at x
    rcases hx with ⟨ha,hb,hc,hr,⟨ho,hi,hm⟩,_⟩
    exact ⟨((x.opened,x.assigned),x.marked),
      ⟨hb,ha,hc,hr,fun j => (law _).mpr (ho j),
        fun i j => (law _).mpr (hi i j),fun j w => (law _).mpr (hm j w)⟩,
      rfl,rfl⟩
  · intro d _ y hy
    rcases hy with ⟨hb,ha,hc,hr,ho,hi,hm⟩
    exact ⟨⟨y.1.1,y.1.2,y.2⟩,
      ⟨ha,hb,hc,hr,⟨fun j => (law _).mp (ho j),
        fun i j => (law _).mp (hi i j),fun j w => (law _).mp (hm j w)⟩,trivial⟩,
      rfl,rfl⟩

def realP (n b s : ℕ) : GParam :=
  ⟨⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
       inferInstance, inferInstance, inferInstance⟩, n, b, s⟩

theorem realP0029 (n b s : ℕ) :
    Equivalent (asModel (realP n b s) (Reference.model (realP n b s)))
      (submitted (realP n b s)) := by
  apply bitLaw
  have binaryReal : ∀ x : ℝ, x * (1 - x) = 0 ↔ x = 0 ∨ x = 1 := by
    intro x
    rw [mul_eq_zero,sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  exact binaryReal

end
end Bin29
#print axioms Bin29.strictP0029
#print axioms Bin29.bitLaw
#print axioms Bin29.realP0029
