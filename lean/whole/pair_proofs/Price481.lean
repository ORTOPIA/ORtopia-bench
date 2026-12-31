import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Frozen draft line 224 versus both public problem statements, line 11.
   One registered user, one node, one scenario, 720 samples. Values compare
   the same response coordinates, before enforcing lower-level optimality. -/
namespace Price481
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500

abbrev P : Parameter := ⟨0,0,720,1,1⟩
abbrev n : Node P := ⟨0,by decide⟩
abbrev g : G P := ⟨0,by decide⟩
abbrev w : W P := ⟨0,by decide⟩
def D : Input P where
  frozen := ⟨fun _ => false, fun _ => false, fun _ _ => false⟩
  start := fun _ => 0
  finish := fun _ => 0
  duration := fun _ => 0
  deadhead := fun _ => 0
  outbound := fun _ => 0
  inbound := fun _ => 0
  serviceEnergy := fun _ => 0
  outEnergy := fun _ => 0
  inEnergy := fun _ => 0
  transferEnergy := fun _ _ => 0
  terminal := fun _ => n
  depot := n
  minute := fun t => 2 * (t.val : ℝ)
  rating := fun _ => 1
  bigM := 1440
  unitPrice := 1
  lowEnergy := 0
  highEnergy := 1
  period := 1440
  basePower := 1
  lowV := 0
  highV := 1
  sourceV := 1
  penalty := 0
  market := fun _ _ => 1
  probability := fun _ => 1
  demandP := fun _ _ => 1
  demandQ := fun _ _ => 0
  compensation := fun _ _ => 0
  energyCap := fun _ => 1
  powerCap := fun _ => 1
  unmetPrice := fun _ => 1
  pvCap := fun _ _ _ => 0
  resistance := fun _ => 1
  reactance := fun _ => 1
  registered := fun _ _ => true
  shared := false
  window := .cyclic
  voltage := .hard

def response (q : ℝ) : Response P :=
  ⟨fun _ _ => q, fun _ _ => 0, fun _ => 720*q⟩
def plan (q : ℝ) : Plan P where
  charge := fun _ _ => 0
  offer := fun _ _ _ => 2
  response := fun _ _ => response q
  solar := fun _ _ _ => 0
  capacitor := fun _ _ => 0
  voltage := fun _ _ _ => 1
  active := fun _ _ _ => 1-q
  reactive := fun _ _ _ => 0
  current := fun _ _ _ => 0
def decision (q : ℝ) : Decision P := ⟨plan q,fun _ => 0,fun _ => 0⟩

theorem accepted : (model P).accepts D := by
  refine ⟨by decide,zero_lt_one,?_,zero_lt_one,fun i => Fin.elim0 i,?_,
    fun _ => zero_le_one,?_,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
  · change (0 : ℝ) < 1440
    norm_num
  · intro t
    have ht : (t.val : ℝ) < 720 := by exact_mod_cast (show t.val < 720 from t.isLt)
    change 0 ≤ 2*(t.val:ℝ) ∧ 2*(t.val:ℝ) < 1440
    exact ⟨mul_nonneg (by norm_num) (Nat.cast_nonneg _),by linarith⟩
  · simp [D,W,P]
  · intro s _
    simp [procurement,Trip,P]

theorem limits (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    responseOK D g (response q) := by
  intro b
  norm_num [D,response,within,T,P,lo,hi,Finset.sum_const]

-- The primary plan and both public objective coordinates for the same
-- policy. Grid and charging feasibility are independent of the price issue.
theorem coordinates (q : ℝ) :
    (model P).observe D (decision q) = plan q ∧
    (model P).value D (decision q) = (0,720*(1-q+2*q)) := by
  refine ⟨rfl,?_⟩
  change (procurement D D.frozen,dispatchCost D (plan q)) = _
  norm_num [dispatchCost,activeNet,busLoad,procurement,D,plan,response,
    W,T,G,Node,Trip,P,Finset.sum_const,sub_eq_add_neg]

def draft (q : ℝ) : ℝ :=
  (∑ t : T P, (D.compensation n t - (plan q).offer g w t) * (response q).cut n t) +
    D.unmetPrice n * (response q).unmet n

def publicCost (q : ℝ) :=
  followerCost D ((plan q).offer g w) g (response q)

theorem costs (q : ℝ) :
    draft q = -720*q ∧ publicCost q = 516960*q := by
  norm_num [draft,publicCost,followerCost,D,bit,plan,response,Node,T,P,Finset.sum_const]
  all_goals constructor <;> linarith

theorem ranking :
    responseOK D g (response 1) ∧ responseOK D g (response 0) ∧
    draft 1 < draft 0 ∧ publicCost 0 < publicCost 1 := by
  refine ⟨limits 1 zero_le_one le_rfl,limits 0 le_rfl zero_le_one,?_⟩
  rw [(costs 1).1,(costs 0).1,(costs 0).2,(costs 1).2]
  norm_num

end
end Price481
#print axioms Price481.accepted
#print axioms Price481.limits
#print axioms Price481.coordinates
#print axioms Price481.costs
#print axioms Price481.ranking
