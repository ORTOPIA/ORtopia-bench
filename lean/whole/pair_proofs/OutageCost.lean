import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open private electrical nodal responseModes cost between bit from WholeReference
open scoped BigOperators
namespace OutageCost
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
abbrev p : Parameter := ⟨1,0,1,1⟩
def linear (a : ℝ) : Tariff := ⟨(a,0),[]⟩
def data : Input p := {
  reference := fun _ => 0
  fromBus := fun _ => 0
  toBus := fun _ => 0
  transformer := fun _ => false
  deviceOnline := fun _ _ => false
  generatorOnline := fun _ k => k.isNone
  generatorBus := fun _ => 0
  conductance := 0
  susceptance := 0
  shunt := 0
  tap := 1
  shift := 0
  rating := 1
  load := fun _ _ q => if q then 0 else 2
  minV := fun _ _ => 9/10
  maxV := fun _ _ => 11/10
  responseMinV := fun _ => 9/10
  responseMaxV := fun _ => 11/10
  minP := 0
  maxP := fun _ => 2
  minQ := fun _ => -1
  maxQ := 1
  factor := 1
  response := 0
  voltageM := 1
  reactiveM := fun _ => 3
  genTariff := fun _ => linear (3/2)
  busTariff := fun _ _ _ => linear 2
  deviceTariff := fun _ _ => linear 2 }
def plan (a : ℝ) : Plan p := {
  setP := fun _ => a
  setQ := 0
  active := fun _ k => if k.isNone then a else 0
  reactive := 0
  voltage := 1
  angle := 0
  flow := 0
  overload := 0
  imbalance := fun _ k q u => if q || u then 0 else 2-(if k.isNone then a else 0)
  mode := fun _ _ _ => false
  generationCost := fun _ => (3/2)*a
  deviationCost := fun _ k q => if q then 0 else 2*(2-(if k.isNone then a else 0))
  overloadCost := 0
  penalty := fun k => 2*(2-(if k.isNone then a else 0)) }
theorem accepted : (model p).accepts data := by
  norm_num [model,data,p,G,I,E,Fin.forall_fin_succ]
theorem publicPlan (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 2) : (model p).feasible data (plan a) := by
  unfold model
  dsimp only
  norm_num [electrical,nodal,responseModes,plan,data,p,between,cost,linear,State,I,E,G,K,
    Option.forall,Bool.forall_bool,Fin.forall_fin_succ,Fin.sum_univ_one,Fintype.sum_bool,
    ha,hu,sub_nonneg.mpr hu,sub_eq_add_neg]
def opposite {q : Parameter} (x : Plan q) := {x with
  imbalance := fun i s r b => x.imbalance i s r (!b) }
theorem inverse {q : Parameter} (x : Plan q) : opposite (opposite x) = x := by
  simp [opposite]
theorem submittedPlan (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 2) : (submitted p).feasible data (opposite (plan a)) := by
  unfold submitted
  dsimp only
  norm_num [opposite,plan,data,p,linear,State,I,E,G,K,Option.forall,Bool.forall_bool,Fin.forall_fin_succ,
     Fin.sum_univ_one,Fin.sum_univ_zero,ha,hu,sub_nonneg.mpr hu,sub_eq_add_neg]
theorem reversal :
    (model p).value data (plan 2) < (model p).value data (plan 1) ∧
    (submitted p).value data (opposite (plan 1)) < (submitted p).value data (opposite (plan 2)) := by
  unfold model submitted
  dsimp only
  norm_num [opposite,plan,p,G,K,Fin.sum_univ_one,Fintype.sum_option]
theorem separation : ¬ ∀ q, Equivalent (model q) (submitted q) := by
  intro h
  have same (a : ℝ) (l : 0 ≤ a) (u : a ≤ 2) :
      (submitted p).value data (plan a) = (model p).value data (plan a) := by
    obtain ⟨z,_,e,v⟩ := ((h p).2 data accepted (plan a) ((model p).value data (plan a))).mp
      ⟨plan a,publicPlan a l u,rfl,rfl⟩
    change z = plan a at e
    subst z
    exact v
  have r : (submitted p).value data (plan 1) < (submitted p).value data (plan 2) := reversal.2
  rw [same 1 (by norm_num) (by norm_num),same 2 (by norm_num) le_rfl] at r
  exact (not_lt_of_ge reversal.1.le) r
end
end OutageCost
#print axioms OutageCost.accepted
#print axioms OutageCost.inverse
#print axioms OutageCost.publicPlan
#print axioms OutageCost.submittedPlan
#print axioms OutageCost.reversal
#print axioms OutageCost.separation
