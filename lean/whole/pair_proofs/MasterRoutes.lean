import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
open WholeReference PlanGraph Classical
open private bit canUse canInsert anyUse anyInsert canRemove from WholeReference
open scoped BigOperators
namespace MasterRoutes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}

-- The manuscript indexes R by the master set itself (c_route_cover).
-- A scenario-independent cost c_rs is represented by the same cost at each
-- scenario. The proof below even allows arbitrary linkCost in its conclusion.
def Full (d : Input p) : Prop := ∀ r, d.allRoute r = true

theorem binary (b : Bool) : Pilot.binary (if b then 1 else 0) := by
  cases b <;> simp [Pilot.binary]

theorem domain (b : Bool) (a : Prop) [Decidable a] :
    ((if b then 1 else 0 : Nat) ≤ (if a then 1 else 0)) ↔ (b = true → a) := by
  by_cases h : a <;> cases b <;> simp [h]

theorem removeDomain (d : Input p) (s : S p) (i : I p) (r : R p) :
    canRemove d s i r = true ↔ d.relevant s i = true ∧ d.belongs s i r = true ∧
      (∃ j, d.relevant s j = true ∧ d.insertable s j r = true) ∧
      ¬d.nonscheduled s r = true := by
  simp [canRemove,anyInsert,canInsert,canUse]
  tauto

theorem linkMask (d : Input p) (x : Plan p)
    (h : ∀ s r t, x.linked s r t = true → d.arc s r t = true)
    (s : S p) (u v w : R p) :
    (if d.arc s u v = true ∧ (∃ i, d.relevant s i = true ∧ d.belongs s i w = true)
       then bit (x.linked s u v) else 0) =
    if anyUse d s w then bit (x.linked s u v) else 0 := by
  by_cases e : d.arc s u v = true
  · simp [e,anyUse,canUse]
  · simp [e,bit,mt (h s u v) e]

theorem countLe (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem countEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem castIf (P : Prop) [Decidable P] (a b : Nat) :
    ((if P then a else b : Nat) : ℝ) = if P then (a:ℝ) else (b:ℝ) := by split <;> rfl

theorem toBit (b : Bool) : (if b then (1:ℝ) else 0) = bit b := rfl

theorem constraints (d : Input p) (hd : Full d) (x : Plan p) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  have anyI (s : S p) (r : R p) :
      (∃ i, d.relevant s i = true ∧ d.insertable s i r = true) ↔ anyInsert d s r = true := by
    simp [anyInsert,canInsert]
  have anyU (s : S p) (r : R p) :
      (∃ i, d.relevant s i = true ∧ d.belongs s i r = true) ↔ anyUse d s r = true := by
    simp [anyUse,canUse]
  simp only [submitted,binary,true_and,domain,implies_true,forall_const,← removeDomain]
  simp only [countLe,countEq,Nat.cast_sum,Nat.cast_add,castIf,Nat.cast_one,Nat.cast_zero,toBit]
  constructor
  · rintro ⟨limit,cover,di,ins,rem,link,ns,bal,out,inc,cap⟩
    have lk : ∀ s r t, x.linked s r t = true → d.arc s r t = true := fun s r t => link r t s
    refine ⟨fun s i r => ⟨fun h => Bool.and_eq_true _ _ |>.mpr (di i r s h),
      fun h => Bool.and_eq_true _ _ |>.mpr (ins i r s h),rem i r s⟩,
      lk,limit,fun r _ => cover r,ns,fun s r h ne => bal s r ⟨(anyI s r).mpr h,by simp [ne]⟩,
      ?_,cap⟩
    intro s r h
    have a := out s r ((anyU s r).mpr h)
    have b := inc s r ((anyU s r).mpr h)
    simp only [linkMask d x lk] at a b
    exact ⟨a,b⟩
  · rintro ⟨dom,lk,limit,cover,ns,bal,links,cap⟩
    refine ⟨limit,fun r => cover r (hd r),
      fun i r s h => Bool.and_eq_true _ _ |>.mp ((dom s i r).1 h),
      fun i r s h => Bool.and_eq_true _ _ |>.mp ((dom s i r).2.1 h),
      fun i r s => (dom s i r).2.2,fun r t s => lk s r t,ns,?_,?_,?_,cap⟩
    · rintro s r ⟨h,n⟩
      exact bal s r ((anyI s r).mp h) (by simpa using n)
    · intro s r h
      simp only [linkMask d x lk]
      exact (links s r ((anyU s r).mp h)).1
    · intro s r h
      simp only [linkMask d x lk]
      exact (links s r ((anyU s r).mp h)).2

theorem cost (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model,bit]
  congr 1
  refine Finset.sum_congr rfl fun s _ => congrArg (d.probability s * ·) ?_
  rw [show ∀ a b c e : ℝ, a+b+c-e = (a+b-e)+c by intros;ring]
  congr 1
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases h : d.nonscheduled s r = true <;> simp only [h,if_true,if_false] <;> ring

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ Full d}
abbrev candGraph (p : Parameter) := submitted p

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(constraints d ok.2 x).mpr hx,rfl,cost d x⟩
  · intro d ok x hx
    exact ⟨x,(constraints d ok.2 x).mp hx,rfl,(cost d x).symm⟩

theorem pointwise (d : Input p) (ok : (model p).accepts d) (full : Full d)
    (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,full⟩ x v

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1,1⟩
  let d : Input p := ⟨fun _ _ => false, fun _ _ _ => false,fun _ _ _ => false,
    fun _ _ => false,fun _ => false,fun _ _ _ => false,1,fun _ => 1,fun _ => 0,0,
    fun _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩
  let x : Plan p := ⟨fun _ => false,fun _ _ _ => false,fun _ _ _ => false,
    fun _ _ _ => false,fun _ _ _ => false⟩
  refine refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · norm_num [model,p,d,S,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [model,p,d,x]
    norm_num [bit,anyUse,canUse,anyInsert,canInsert]
  · rintro ⟨y,hy,_,_⟩
    have a := hy.2.2.1 0
    simp [d] at a
end
end MasterRoutes
#print axioms MasterRoutes.binary
#print axioms MasterRoutes.domain
#print axioms MasterRoutes.removeDomain
#print axioms MasterRoutes.linkMask
#print axioms MasterRoutes.constraints
#print axioms MasterRoutes.cost
#print axioms MasterRoutes.pointwise
#print axioms MasterRoutes.operational
#print axioms MasterRoutes.separation
