import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.NormNum
import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases


/- An adaptedness requirement alone does not determine the new-arrivals
   predictor. Constant examples address measurability only, not calibration. -/
namespace DispatchReplay
theorem forecastNotUnique {Ω : Type} [MeasurableSpace Ω] (s : Ω) :
    ∃ f g : Ω → ℝ, Measurable f ∧ Measurable g ∧ f s ≠ g s := by
  exact ⟨fun _ => 0,fun _ => 1,measurable_const,measurable_const,zero_ne_one⟩

theorem unitLosesCost (encode : ℝ → Unit) (readCost : Unit → ℝ) :
    ¬(readCost (encode 0) = 0 ∧ readCost (encode 1) = 1) := by
  rintro ⟨ha,hb⟩
  rw [Subsingleton.elim (encode 0) (encode 1)] at ha
  exact zero_ne_one (ha.symm.trans hb)
end DispatchReplay
#print axioms DispatchReplay.forecastNotUnique
#print axioms DispatchReplay.unitLosesCost

noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace ScalarLoss
open TransitReplay
abbrev P : Parameter := ⟨fun _ => 1⟩
def D : Input P where
 stations := []
 location := fun _ => ⟨0,false⟩
 trains := []
 cars := [(0,⟨0,false⟩)]
 requests := []
 history := []
 right := 1
 left := 1
 walk := 1
 seats := 1
 k := 1
 radius := 1
 gamma := 1
 beta := 1
 gap := 1
 warmup := 1
 home := fun _ => 0
 zoneRight := 1
 zoneLeft := 1
 flowCost := fun i j => if i=j then 0 else 1
 theta := 1
 waiting := 0
 reliability := 3/4
 intensity := fun _ _ => 1/2
 valid := by norm_num
 distinct := by simp
 operating := by norm_num
 roots := by
  intro z m
  have e : m.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ m.isLt)
  norm_num [e,Nat.factorial]
abbrev Data := (Bool → Bool → Bool) × ((j : Bool) → Fin (P.slots j) → ℝ) × (Bool → Bool → Nat) × (Bool → Bool)
def idle (i : Bool) : ℕ := if i then 0 else 1
def fare (i j : Bool) : ℝ := if i=j then 0 else 1
def policy (b : Bool) : Data :=
  ⟨fun _ j => decide (j=b),fun j _ => if j=b then 1 else 0,
   fun i j => if i=false ∧ j=b then 1 else 0,fun j => decide (j=b)⟩
theorem licensed :
  (model P).accepts D ∧ externalInputs P D (fun _ => 0) (fun _ => 1) 1 idle fare (fun _ => 0) 1 false := by
  norm_num [model,externalInputs,P,fare,Bool.forall_bool]
theorem feasibleBills (b : Bool) :
  submittedPairs P D (fun _ => 0) (fun _ => 1) 1 idle fare (fun _ => 0) 1 false (policy b) (if b then 1 else 0) := by
  refine ⟨policy b,?_,rfl,?_⟩
  · cases b <;> norm_num [feasibleRows,policy,idle,D,P,Fintype.sum_bool,Fin.forall_fin_succ,Bool.forall_bool] <;> decide
  · cases b <;> norm_num [modelValue,policy,fare,Fintype.sum_bool]
theorem incompatible (encode : ℝ → GValue P) (readCost : GValue P → ℝ) :
 ¬ ∀ x v, submittedPairs P D (fun _ => 0) (fun _ => 1) 1 idle fare (fun _ => 0) 1 false x v →
           readCost (encode v)=v := by
  intro h
  exact DispatchReplay.unitLosesCost encode readCost ⟨h _ _ (feasibleBills false),h _ _ (feasibleBills true)⟩
/-- A completed, event-free replay is a single public plan. -/
def quiet : Plan P := fun _ _ => []
theorem publicRun : PlanGraph.Reachable (model P) D quiet () := by
  refine ⟨quiet,?_,rfl,rfl⟩
  intro _ _
  exact Or.inr rfl
theorem publicUnique (v : GValue P) : v = () := Subsingleton.elim _ _
theorem onlyRun (x : Plan P) (h : (model P).feasible D x) : x = quiet := by
  funext a b
  have ha := h a b
  cases he : x a b with
  | nil => rfl
  | cons w tail =>
    rw [he] at ha
    have hn : nextEvent D (initial D) = none := rfl
    have ht := ha.1.2
    rw [hn] at ht
    contradiction
theorem notLossless (encode : Data → GPlan P)
 (h : ∀ x v, submittedPairs P D (fun _ => 0) (fun _ => 1) 1 idle fare (fun _ => 0) 1 false x v →
 (model P).feasible D (encode x)) :
  encode (policy false) = encode (policy true) ∧ policy false ≠ policy true := by
  refine ⟨(onlyRun _ (h _ _ (feasibleBills false))).trans (onlyRun _ (h _ _ (feasibleBills true))).symm,?_⟩
  intro eq
  have t := congrArg (fun f : Data => f.1 false true) eq
  simp [policy] at t
end ScalarLoss
#print axioms ScalarLoss.onlyRun
#print axioms ScalarLoss.notLossless
#print axioms ScalarLoss.publicRun
#print axioms ScalarLoss.publicUnique
#print axioms ScalarLoss.licensed
#print axioms ScalarLoss.feasibleBills
#print axioms ScalarLoss.incompatible

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 ∧ (∀ a b : GValue p, a = b) ∧ ∃ y z, submittedPairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 y 0 ∧ submittedPairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 z 1 :=
  by
    refine ⟨ScalarLoss.P,ScalarLoss.D,ScalarLoss.licensed.1,_,_,_,_,_,_,_,_,ScalarLoss.licensed.2,?_,
      _,_,ScalarLoss.feasibleBills false,ScalarLoss.feasibleBills true⟩
    exact fun a b => Subsingleton.elim _ _
#print axioms extensionWitness
