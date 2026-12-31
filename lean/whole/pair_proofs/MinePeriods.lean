import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace MinePeriods
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
variable {p : Parameter}

/-- The manuscript indexes one shipment by production first, then shipment.
    The reference places shipment first, then production. Neither index is erased. -/
def swap (x : Plan p) : Plan p :=
  { x with route := fun b l n m j t u => x.route b l n m j u t }

theorem roundTrip (x : Plan p) : swap (swap x) = x := rfl
theorem retain (x : Plan p) : (swap x).select = x.select ∧
    ∀ b l n m j t u, (swap x).route b l n m j t u = x.route b l n m j u t :=
  ⟨rfl,fun _ _ _ _ _ _ _ => rfl⟩

theorem constraints (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ feasible d (swap x) := by
  simp only [submitted,feasible,swap,arrivals,div_one,bit,mul_one,Finset.mul_sum,
    mul_ite_zero,ge_iff_le]
  constructor
  · rintro ⟨sel,dom,cap,prod⟩
    refine ⟨sel,cap,?_,?_⟩
    · intro m j l u
      rw [prod m j l u]
      split <;> simp
    · intro b l n m j t u
      obtain ⟨nn,a⟩ := dom b l n m j u t
      exact ⟨nn,fun h => a.resolve_left h⟩
  · rintro ⟨sel,cap,prod,dom⟩
    refine ⟨sel,?_,cap,?_⟩
    · intro b l n m j u t
      obtain ⟨nn,a⟩ := dom b l n m j t u
      exact ⟨nn,or_iff_not_imp_left.mpr a⟩
    · intro m j l u
      rw [prod m j l u]
      split <;> simp

theorem cost (d : Input p) (x : Plan p) :
    (submitted p).value d x = objective d (swap x) := by
  simp only [submitted,objective,penaltyCost,swap,arrivals,bit,div_one,mul_one]
  refine Finset.sum_congr rfl fun t _ => congrArg₂ (· - ·) ?_ ?_
  · rw [mul_left_comm]
    congr 1
    simp only [Finset.mul_sum _ _ d.conversion]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [← mul_assoc, max_comm (0 : ℝ), mul_comm (d.composition _ _ _ _ _)]
  · congr 1
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { submitted p with observe := fun _ x => swap x }

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨swap x,(constraints d (swap x)).mpr hx,rfl,cost d (swap x)⟩
  · intro d ok x hx
    exact ⟨swap x,(constraints d x).mp hx,rfl,(cost d x).symm⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1,1,1,2,fun _ => 1,fun _ _ => 1⟩
  let d : Input p := ⟨fun _ => 0, fun _ => 1, 1,1,1, fun _ _ => 1, fun _ _ => 1,
    fun _ _ _ _ _ => 1, fun _ _ _ _ _ => 0, fun _ => 1, fun _ _ _ u => if u = 0 then 1 else 0,
    fun _ _ _ _ _ => 1⟩
  let x : Plan p := ⟨fun _ _ => true,fun _ _ _ _ _ u t => if u = 0 ∧ t = 1 then 1 else 0⟩
  refine candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · dsimp only [p,d,model,legal]
    decide
  · dsimp only [p,d,x,submitted]
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    dsimp only [model,submitted] at hp
    subst y
    have bad := (hy.2.2.2 0 0 0 0 0 0 1).2 (by decide)
    change (1:ℝ) = 0 at bad
    exact one_ne_zero bad
end
end MinePeriods
#print axioms MinePeriods.roundTrip
#print axioms MinePeriods.retain
#print axioms MinePeriods.constraints
#print axioms MinePeriods.cost
#print axioms MinePeriods.operational
#print axioms MinePeriods.separation
