import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
namespace UnitMarginals
noncomputable section
set_option maxHeartbeats 1800000
variable {p : Parameter}
def inUnit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def Law (d : Input p) : Prop :=
  (∀ A, d.borelUnit A → ∀ x, A x → inUnit x) ∨
  ∀ μ, d.borelProbabilitySquare μ → ∀ A B,
    (∀ x y, inUnit x → inUnit y → (A x y ↔ B x y)) → μ A = μ B

theorem square (μ : (ℝ → ℝ → Prop) → ℝ) :
    μ (fun x y => inUnit x ∧ inUnit y) = μ (fun x y => 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) := by
  simp only [inUnit,and_assoc]
theorem marginals (d : Input p) (law : Law d) (x : Plan p) (ok : d.borelProbabilitySquare x.mass)
    (A : ℝ → Prop) (ha : d.borelUnit A) :
    x.mass (fun u v => inUnit u ∧ inUnit v ∧ A u) = x.mass (fun u v => A u ∧ inUnit v) ∧
    x.mass (fun u v => inUnit u ∧ inUnit v ∧ A v) = x.mass (fun u v => 0 ≤ u ∧ u ≤ 1 ∧ A v) := by
  rcases law with h|h
  · constructor <;> apply congrArg x.mass <;> funext u v <;> apply propext
    · exact ⟨fun b => ⟨b.2.2,b.2.1⟩,fun b => ⟨h A ha _ b.1,b.2,b.1⟩⟩
    · exact ⟨fun b => ⟨b.1.1,b.1.2,b.2.2⟩,fun b => ⟨⟨b.1,b.2.1⟩,h A ha _ b.2.2,b.2.2⟩⟩
  · constructor <;> apply h _ ok <;> intro u v hu hv <;> simp only [hu,hv,hu.1,hu.2,true_and,and_true]
theorem objective (d : Input p) (x : Plan p) : (model p).value d x = (submitted p).value d x := by
  dsimp only [model,submitted]
  simp only [and_assoc,pow_two]
theorem constraints (d : Input p) (h : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨a,b,m⟩
    refine ⟨a,(square x.mass).symm.trans b,?_,?_⟩
    · intro A ha
      exact (marginals d h x a A ha).1.symm.trans (m A ha).1
    · intro A ha
      exact (marginals d h x a A ha).2.symm.trans (m A ha).2
  · rintro ⟨a,b,l,r⟩
    refine ⟨a,(square x.mass).trans b,?_⟩
    intro A ha
    exact ⟨(marginals d h x a A ha).1.trans (l A ha),(marginals d h x a A ha).2.trans (r A ha)⟩
theorem full (d : Input p) (_ok : (model p).accepts d) (h : Law d) (y : Plan p) (v : Value p) :
    Reachable (model p) d y v ↔ Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(constraints d h x).mp hx,hp,(objective d x).symm.trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(constraints d h x).mpr hx,hp,(objective d x).trans hv⟩
def data : Input () := ⟨fun A => A = (fun z => z = 2),fun _ => 0,fun _ => True,fun _ _ _ => 0⟩
def fake : Plan () := ⟨fun A => if A 0 0 ∨ A 2 0 then 1 else 0⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model ()) (b:=submitted ()) data fake trivial ?_ ?_ (h ())
  · dsimp only [model,data,fake]
    refine ⟨trivial,by norm_num,?_⟩
    rintro A rfl; norm_num
  · rintro ⟨x,hx,hp,_⟩
    change x=fake at hp
    subst x
    have a := hx.2.2.1 (fun z => z=2) rfl
    norm_num [fake,data] at a
end
end UnitMarginals
#print axioms UnitMarginals.square
#print axioms UnitMarginals.marginals
#print axioms UnitMarginals.objective
#print axioms UnitMarginals.constraints
#print axioms UnitMarginals.full
#print axioms UnitMarginals.separation
