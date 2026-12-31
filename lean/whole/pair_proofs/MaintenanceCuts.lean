import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace MaintenanceCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
variable {p : Parameter}

-- Exact integer interpretation, including n = 0. This also certifies the
-- count + 1 ≤ n form without truncating the right hand side.
theorem forbidden {n : Nat} (f : Fin n → Prop) [DecidablePred f] :
    ((∑ i, if f i then 1 else 0 : Nat) + 1 ≤ n) ↔ ∃ i, ¬ f i := by
  have card : (∑ i, if f i then 1 else 0 : Nat) = (Finset.univ.filter f).card := by simp
  rw [card]
  constructor
  · intro h
    by_contra b
    push_neg at b
    have e : Finset.univ.filter f = Finset.univ := by ext i; simp [b]
    rw [e, Finset.card_univ, Fintype.card_fin] at h
    omega
  · rintro ⟨i,h⟩
    have lt : Finset.univ.filter f ⊂ Finset.univ := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro he
      exact h (Finset.mem_filter.mp (he (Finset.mem_univ i))).2
    exact (show (Finset.univ.filter f).card < n from by simpa using Finset.card_lt_card lt)

theorem signed (k n : Nat) : (k : Int) ≤ (n : Int) - 1 ↔ k+1 ≤ n := by omega

theorem counted {n : Nat} (hn : 0 < n) (f : Fin n → Prop) [DecidablePred f] :
    ((∑ i, if f i then 1 else 0 : Nat) ≤ n-1) ↔ ∃ i, ¬ f i := by
  rw [← forbidden]
  omega

theorem exclude (h : 0 < p.maintained) (x y : Schedule p) :
    ((∑ i, if x i = y i then 1 else 0 : Nat) ≤ p.maintained-1) ↔ x ≠ y := by
  rw [counted h (fun i => x i = y i)]
  constructor
  · rintro ⟨i,hi⟩ he
    exact hi (congrFun he i)
  · intro ne
    by_contra e
    exact ne (funext fun i => Classical.byContradiction fun hi => e ⟨i,hi⟩)

theorem cover (h : 0 < p.maintained) (x y : Schedule p) (b : Bool) :
    ((∑ i, if b then (if y i ≤ x i then 1 else 0) else (if x i = y i then 1 else 0) : Nat)
      ≤ p.maintained-1) ↔ ∃ i, if b then x i < y i else x i ≠ y i := by
  cases b
  · simpa using counted h (fun i => x i = y i)
  · simpa only [if_true,not_le] using counted h (fun i => y i ≤ x i)

theorem constraints (d : Input p) (h : 0 < p.maintained) (x : Plan p) :
    (submitted p).feasible d x ↔ feasible d x := by
  constructor
  · rintro ⟨_,lo,bad,cuts,cost⟩
    exact ⟨fun mem => (exclude h _ _).mp (bad _ mem) rfl,
      fun j => (cover h _ _ _).mp (cuts j),lo,cost⟩
  · rintro ⟨ok,cuts,lo,cost⟩
    refine ⟨?_,lo,?_,fun j => (cover h _ _ _).mpr (cuts j),cost⟩
    · intro i
      simp
    · intro y mem
      exact (exclude h x.schedule y).mpr fun eq => ok (eq.symm ▸ mem)

theorem cost (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := rfl

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ 0 < p.maintained}
abbrev candGraph (p : Parameter) := submitted p

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(constraints d ok.2 x).mpr hx,rfl,cost d x⟩
  · intro d ok x hx
    exact ⟨x,(constraints d ok.2 x).mp hx,rfl,(cost d x).symm⟩

theorem pointwise (h : 0 < p.maintained) : Equivalent (model p) (submitted p) := by
  exact ⟨rfl,fun d ok => (operational p).2 d ⟨ok,h⟩⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨0,0,0,1,0,0⟩
  let x : Plan p := ⟨fun i => Fin.elim0 i,fun _ => 0⟩
  let d : Input p := ⟨fun _ => 1,fun _ _ _ => 0,fun _ => 0,0,fun _ => false,
    fun _ _ => 0,fun _ _ => false,{x.schedule},fun i => Fin.elim0 i,fun _ => false,
    fun _ _ _ => 0,fun _ _ => 0,fun _ => 0⟩
  refine candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · dsimp only [model,legal,p,d]
    norm_num [reliability,Scenario,Component,UnitId,Schedule,Fin.sum_univ_succ,Fin.sum_univ_zero]
    all_goals intros; exact Subsingleton.elim _ _
  · dsimp only [submitted,p,d,x]
    norm_num [Component,Scenario,Schedule,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    exact hy.1 (Finset.mem_singleton_self _)
end
end MaintenanceCuts
#print axioms MaintenanceCuts.forbidden
#print axioms MaintenanceCuts.signed
#print axioms MaintenanceCuts.counted
#print axioms MaintenanceCuts.exclude
#print axioms MaintenanceCuts.cover
#print axioms MaintenanceCuts.constraints
#print axioms MaintenanceCuts.cost
#print axioms MaintenanceCuts.pointwise
#print axioms MaintenanceCuts.operational
#print axioms MaintenanceCuts.separation
