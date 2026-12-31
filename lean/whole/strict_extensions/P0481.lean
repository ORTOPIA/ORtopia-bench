import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Parameterized
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases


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

noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Pricing
open WholeReference Price481
def sitePrice (t : T P) : ℝ := if t.val = 0 then 0 else 1
def data : Input P := { D with compensation := fun _ _ => 1 }
def auction : Plan P := { plan 0 with offer := fun _ _ => sitePrice }
def dec : Decision P := ⟨auction,fun _ => 0,fun _ => 0⟩
theorem lawful : (model P).accepts data := accepted
theorem lower (h : G P) (x : Response P) (hx : responseOK data h x) :
   0 ≤ followerCost data sitePrice h x := by
  apply Finset.sum_nonneg
  intro t _
  apply Finset.sum_nonneg
  intro b _
  obtain ⟨hr,he,_,_,ht,_⟩ := hx b
  have hn := (ht t).1.1
  have hu : 0 ≤ x.unmet b := he.symm ▸ sub_nonneg.mpr hr
  change 0 ≤ (1:ℝ)*(x.cut b t * (1-sitePrice t)+1*x.unmet b)
  have hi : sitePrice t ≤ 1 := by unfold sitePrice; split <;> norm_num
  exact mul_nonneg zero_le_one (add_nonneg (mul_nonneg hn (sub_nonneg.mpr hi)) (mul_nonneg zero_le_one hu))
theorem valid : (model P).feasible data dec := by
  refine ⟨?_,?_,?_⟩
  · simp [charging,dec,data,D,Trip,P]
  · refine ⟨?_,?_,fun i => Fin.elim0 i⟩
    · norm_num [within,auction,dec,data,D,plan]
    · norm_num [activeNet,reactiveNet,busLoad,auction,dec,plan,response,data,D,Trip,P]
  · intro h u
    refine ⟨limits 0 le_rfl zero_le_one,?_⟩
    intro x hx
    have hh := lower h x hx
    change followerCost data sitePrice h (response 0) ≤ _
    have eq : followerCost data sitePrice h (response 0) = 0 := by simp [followerCost,response]
    rw [eq]
    exact hh

theorem flat (p : GParam) (d : GInput p) (freeArg0 : ((Fin (WholeReference.Parameter.trips p)) → (ℝ))) (freeArg1 : ((Fin (WholeReference.Parameter.trips p)) → ((Fin (WholeReference.Parameter.trips p)) → (ℝ)))) (freeArg2 : ((Fin (WholeReference.Parameter.trips p)) → ((Fin (WholeReference.Parameter.trips p)) → (ℝ)))) (freeArg3 : (ℝ)) (freeArg4 : (ℝ)) (freeArg5 : (ℝ)) (freeArg6 : ((Fin (WholeReference.Parameter.trips p)) → ((Fin (WholeReference.Parameter.trips p)) → (ℝ)))) (freeArg7 : ((Fin (WholeReference.Parameter.trips p)) → (ℝ))) (freeArg8 : ((Fin ((WholeReference.Parameter.lines p) + (1))) → (ℝ))) (freeArg9 : ((Fin ((WholeReference.Parameter.lines p) + (1))) → (ℝ))) (freeArg10 : (Nat)) (freeArg11 : ((Fin freeArg10) → (Fin ((WholeReference.Parameter.lines p) + (1))))) (freeArg12 : ((Fin (WholeReference.Parameter.aggregators p)) → ((Fin freeArg10) → (Bool)))) (freeArg13 : ((Fin freeArg10) → ((Fin (WholeReference.Parameter.timeSlots p)) → (ℝ)))) (freeArg14 : ((Fin freeArg10) → (ℝ))) (freeArg15 : ((Fin freeArg10) → (ℝ))) (freeArg16 : ((Fin freeArg10) → (ℝ))) (freeArg17 : ((Fin freeArg10) → (ℝ))) (freeArg18 : ((Fin freeArg10) → (ℝ))) (freeArg19 : ((Fin freeArg10) → (ℝ))) (freeArg20 : ((Fin ((WholeReference.Parameter.lines p) + (1))) → (ℝ))) (freeArg21 : ((Fin ((WholeReference.Parameter.lines p) + (1))) → ((Fin (WholeReference.Parameter.timeSlots p)) → (ℝ)))) (freeArg22 : ((Fin (WholeReference.Parameter.lines p)) → (Fin ((WholeReference.Parameter.lines p) + (1))))) (freeArg23 : ((Fin (WholeReference.Parameter.lines p)) → (Fin ((WholeReference.Parameter.lines p) + (1))))) (freeArg24 : (Bool)) (freeArg25 : (Bool)) (freeArg26 : (Bool)) (y : (((Fin (WholeReference.Parameter.trips p)) → ((Fin (WholeReference.Parameter.timeSlots p)) → (ℝ))) × (((Fin (WholeReference.Parameter.aggregators p)) → ((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.timeSlots p)) → (ℝ)))) × (((Fin (WholeReference.Parameter.aggregators p)) → ((Fin (WholeReference.Parameter.scenarios p)) → (WholeReference.Response p))) × ((((Fin ((WholeReference.Parameter.lines p) + (1))) → ((Fin (WholeReference.Parameter.timeSlots p)) → (ℝ))) × ((Fin (WholeReference.Parameter.aggregators p)) → (ℝ))) × (((Fin freeArg10) → ((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.timeSlots p)) → ((ℝ) × (ℝ))))) × (((Fin ((WholeReference.Parameter.lines p) + (1))) → ((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.timeSlots p)) → ((ℝ) × ((ℝ) × (ℝ)))))) × ((Fin (WholeReference.Parameter.lines p)) → ((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.timeSlots p)) → ((ℝ) × ((ℝ) × (ℝ))))))))))))) (v : ((ℝ) × (ℝ))) (h : submittedPairs p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 freeArg14 freeArg15 freeArg16 freeArg17 freeArg18 freeArg19 freeArg20 freeArg21 freeArg22 freeArg23 freeArg24 freeArg25 freeArg26 y v)
  (a : G p) (b : W p) (t s : T p) : y.2.1 a b t = y.2.1 a b s := by
  rcases h with ⟨x,_,rfl,_⟩
  rfl
theorem separated : ∃ x : (model P).Raw data,
   (model P).feasible data x ∧
   ¬ (∀ (a : G P) (b : W P) (t s : T P),
      ((model P).observe data x).offer a b t = ((model P).observe data x).offer a b s) := by
  refine ⟨dec,valid,?_⟩
  intro h
  have h0 := h g w ⟨0,by decide⟩ ⟨1,by decide⟩
  change (0:ℝ) = 1 at h0
  exact zero_ne_one h0
/-- Even allowing a new inventory of users and arbitrary legal bindings,
the submitted graph cannot realize this public offer. -/
theorem graphCounterexample :
  (model P).accepts data ∧
   PlanGraph.Reachable (model P) data auction ((model P).value data dec) ∧
   ¬ ∃ (freeArg0 : ((Fin (WholeReference.Parameter.trips P)) → (ℝ))) (freeArg1 : ((Fin (WholeReference.Parameter.trips P)) → ((Fin (WholeReference.Parameter.trips P)) → (ℝ)))) (freeArg2 : ((Fin (WholeReference.Parameter.trips P)) → ((Fin (WholeReference.Parameter.trips P)) → (ℝ)))) (freeArg3 : (ℝ)) (freeArg4 : (ℝ)) (freeArg5 : (ℝ)) (freeArg6 : ((Fin (WholeReference.Parameter.trips P)) → ((Fin (WholeReference.Parameter.trips P)) → (ℝ)))) (freeArg7 : ((Fin (WholeReference.Parameter.trips P)) → (ℝ))) (freeArg8 : ((Fin ((WholeReference.Parameter.lines P) + (1))) → (ℝ))) (freeArg9 : ((Fin ((WholeReference.Parameter.lines P) + (1))) → (ℝ))) (freeArg10 : (Nat)) (freeArg11 : ((Fin freeArg10) → (Fin ((WholeReference.Parameter.lines P) + (1))))) (freeArg12 : ((Fin (WholeReference.Parameter.aggregators P)) → ((Fin freeArg10) → (Bool)))) (freeArg13 : ((Fin freeArg10) → ((Fin (WholeReference.Parameter.timeSlots P)) → (ℝ)))) (freeArg14 : ((Fin freeArg10) → (ℝ))) (freeArg15 : ((Fin freeArg10) → (ℝ))) (freeArg16 : ((Fin freeArg10) → (ℝ))) (freeArg17 : ((Fin freeArg10) → (ℝ))) (freeArg18 : ((Fin freeArg10) → (ℝ))) (freeArg19 : ((Fin freeArg10) → (ℝ))) (freeArg20 : ((Fin ((WholeReference.Parameter.lines P) + (1))) → (ℝ))) (freeArg21 : ((Fin ((WholeReference.Parameter.lines P) + (1))) → ((Fin (WholeReference.Parameter.timeSlots P)) → (ℝ)))) (freeArg22 : ((Fin (WholeReference.Parameter.lines P)) → (Fin ((WholeReference.Parameter.lines P) + (1))))) (freeArg23 : ((Fin (WholeReference.Parameter.lines P)) → (Fin ((WholeReference.Parameter.lines P) + (1))))) (freeArg24 : (Bool)) (freeArg25 : (Bool)) (freeArg26 : (Bool)) (y : (((Fin (WholeReference.Parameter.trips P)) → ((Fin (WholeReference.Parameter.timeSlots P)) → (ℝ))) × (((Fin (WholeReference.Parameter.aggregators P)) → ((Fin (WholeReference.Parameter.scenarios P)) → ((Fin (WholeReference.Parameter.timeSlots P)) → (ℝ)))) × (((Fin (WholeReference.Parameter.aggregators P)) → ((Fin (WholeReference.Parameter.scenarios P)) → (WholeReference.Response P))) × ((((Fin ((WholeReference.Parameter.lines P) + (1))) → ((Fin (WholeReference.Parameter.timeSlots P)) → (ℝ))) × ((Fin (WholeReference.Parameter.aggregators P)) → (ℝ))) × (((Fin freeArg10) → ((Fin (WholeReference.Parameter.scenarios P)) → ((Fin (WholeReference.Parameter.timeSlots P)) → ((ℝ) × (ℝ))))) × (((Fin ((WholeReference.Parameter.lines P) + (1))) → ((Fin (WholeReference.Parameter.scenarios P)) → ((Fin (WholeReference.Parameter.timeSlots P)) → ((ℝ) × ((ℝ) × (ℝ)))))) × ((Fin (WholeReference.Parameter.lines P)) → ((Fin (WholeReference.Parameter.scenarios P)) → ((Fin (WholeReference.Parameter.timeSlots P)) → ((ℝ) × ((ℝ) × (ℝ))))))))))))) (v : ((ℝ) × (ℝ))),
       submittedPairs P data freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 freeArg14 freeArg15 freeArg16 freeArg17 freeArg18 freeArg19 freeArg20 freeArg21 freeArg22 freeArg23 freeArg24 freeArg25 freeArg26 y v ∧ y.2.1 = auction.offer := by
  refine ⟨lawful,⟨dec,valid,rfl,rfl⟩,?_⟩
  rintro ⟨freeArg0,freeArg1,freeArg2,freeArg3,freeArg4,freeArg5,freeArg6,freeArg7,freeArg8,freeArg9,freeArg10,freeArg11,freeArg12,freeArg13,freeArg14,freeArg15,freeArg16,freeArg17,freeArg18,freeArg19,freeArg20,freeArg21,freeArg22,freeArg23,freeArg24,freeArg25,freeArg26,y,v,h,offers⟩
  have a := flat P data freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 freeArg14 freeArg15 freeArg16 freeArg17 freeArg18 freeArg19 freeArg20 freeArg21 freeArg22 freeArg23 freeArg24 freeArg25 freeArg26 y v h g w ⟨0,by decide⟩ ⟨1,by decide⟩
  rw [offers] at a
  change (0:ℝ)=1 at a
  exact zero_ne_one a
end Pricing
#print axioms Pricing.graphCounterexample
#print axioms Pricing.lawful
#print axioms Pricing.lower
#print axioms Pricing.valid
#print axioms Pricing.flat
#print axioms Pricing.separated

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ z v, PlanGraph.Reachable (WholeReference.model p) d z v ∧ ¬ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 y w, submittedPairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 y w ∧ y.2.1 = z.offer) :=
  by
    obtain ⟨ok,achieved,gap⟩ := Pricing.graphCounterexample
    exact ⟨Price481.P,Pricing.data,ok,_,_,achieved,gap⟩
#print axioms extensionWitness
