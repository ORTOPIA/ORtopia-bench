import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace ZeroPeriod
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 3500
abbrev q : Parameter := ⟨3,2,1,fun _ _ _ => 0⟩
def datum : Input q :=
  ⟨fun _ => .demand,fun _ => .valve,fun _ => 0,fun e => e.succ,
    fun _ _ => 0,fun _ _ => 2,fun _ _ => 1,fun _ _ => 0,
    fun i t => if t.val=0 then 0 else if i.val=0 then 2 else -1,
    fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 0,
    fun _ _ => -1,fun _ _ => 1,fun _ _ s => if s then 0 else 1,
    fun _ => 1,fun _ => 1,fun _ => 1,fun _ => -1,fun _ => 2,
    fun _ _ => 1,fun _ _ => 1,fun _ => 1,0,0,fun t => t.val,fun _ => 1,fun _ _ _ t => t.val⟩
def ship : Plan q := ⟨fun _ _ => 1,fun _ t => if t.val=0 then 0 else 1,fun _ _ => true⟩
def candidate : (submitted q).Raw datum :=
  ⟨ship, fun _ t => ⟨((true,true),(false,false)),0,fun s =>
    (if s ∧ t.val≠0 then 1 else 0,0,fun _ => (0,false))⟩⟩
theorem legalData : (model q).accepts datum := by
  norm_num [model,datum,LinkKind.noConfusion,Bool.forall_bool]
theorem submittedPlan : (submitted q).feasible datum candidate := by
  dsimp only [submitted,datum,candidate,ship,q]
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.ext_iff]
  decide
theorem forced (y : Decision q) (h : y.toPlan = ship)
    (hy : (model q).feasible datum y) (e : Link q) : y.direction e 0 = true := by
  have t := ((hy.2.1 e 0).1 false).1
  cases a : y.direction e 0
  · norm_num [dirFlag,dirFlow,datum,h,a,bit,ship] at t
  · rfl
theorem impossible (y : Decision q) (h : y.toPlan = ship) (hy : (model q).feasible datum y) : False := by
  have t := (((hy.1 0).2.2 0).2.2 rfl)
  have w := t.2.2.2.2 t.1 (Or.inl ⟨by decide,by decide⟩)
  norm_num [datum,q,bit,Link,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff,Fin.val_succ,forced y h hy] at w
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model q) (b:=submitted q) datum candidate legalData submittedPlan ?_ (h q)
  rintro ⟨y,hy,hp,_⟩
  exact impossible y hp hy
end
end ZeroPeriod
#print axioms ZeroPeriod.legalData
#print axioms ZeroPeriod.submittedPlan
#print axioms ZeroPeriod.forced
#print axioms ZeroPeriod.impossible
#print axioms ZeroPeriod.separation
