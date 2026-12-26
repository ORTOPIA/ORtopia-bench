import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
namespace Grid
open WholeReference Finset
abbrev p : Parameter := ⟨1,32,720,1,0⟩
def frozen : Schedule p := ⟨fun _ => true,fun _ => true,fun _ _ => false⟩
def rating (b : Node p) : ℝ := if b.val=4 ∨ b.val=30 then 600 else if b.val=18 then 300 else if b.val=6 then 400 else 0
def load (b : Node p) : ℝ := if b.val=32 then 1/5 else 0
def R (e : Line p) : ℝ := if e.val=31 then 1 else 0
def d : Input p where
  frozen := frozen
  start := fun _ => 1
  finish := fun _ => 2
  duration := fun _ => 1
  deadhead := fun _ => 1
  outbound := fun _ => 0
  inbound := fun _ => 0
  serviceEnergy := fun _ => 0
  outEnergy := fun _ => 0
  inEnergy := fun _ => 0
  transferEnergy := fun _ _ => 0
  terminal := fun _ => ⟨4,by decide⟩
  depot := ⟨6,by decide⟩
  minute := fun t => 2*(t.val:ℝ)
  rating := rating
  bigM := 5
  unitPrice := 1
  lowEnergy := 60
  highEnergy := 270
  period := 1440
  basePower := 1
  lowV := 81/100
  highV := 441/400
  sourceV := 441/400
  penalty := 1
  market := fun _ _ => 1
  probability := fun _ => 1
  demandP := fun b _ => load b
  demandQ := fun _ _ => 0
  compensation := fun _ _ => 3/100
  energyCap := fun _ => 3/20
  powerCap := fun _ => 1/4
  unmetPrice := fun _ => 1/5
  pvCap := fun _ _ _ => 0
  resistance := R
  reactance := fun _ => 0
  registered := fun _ _ => false
  shared := true
  window := .cyclic
  voltage := .physicalPenalty
def plan : Plan p where
  charge := fun _ _ => 0
  offer := fun _ _ _ => 0
  response := fun _ _ => ⟨fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩
  solar := fun _ _ _ => 0
  capacitor := fun _ _ => 0
  voltage := fun b _ _ => if b.val=32 then 161/400 else 441/400
  active := fun b _ _ => if b.val=32 then 1/5 else 3/10
  reactive := fun _ _ _ => 0
  current := fun _ _ _ => 1/10
def witness : Decision p := ⟨plan,fun _ => 270,fun _ => 270⟩
theorem schedule : scheduleOK d frozen ∧ ∀ s,scheduleOK d s → procurement d frozen ≤ procurement d s := by
  have eq : ∀ i j : Trip p,i=j := fun _ _ => Subsingleton.elim _ _
  constructor
  · exact ⟨fun i => by simp [frozen,bit],fun i j h => (h (eq i j)).elim⟩
  intro s hs
  apply sum_le_sum
  intro i _
  have e : ∀ j,s.link j i=false := fun j => by rw [eq j i]; exact (hs.1 i).1
  have f := (hs.1 i).2.2
  simp only [e,bit,Bool.false_eq_true,if_false,sum_const_zero,add_zero] at f
  simp [frozen,bit,f]
theorem allowed : (gold p).accepts d := by
  refine ⟨by decide,by norm_num [d],by norm_num [d],by norm_num [d],fun i => by norm_num [d],
      ?_,fun _ => zero_le_one,?_,schedule.1,schedule.2⟩
  · intro t
    have ht : t.val < 720 := t.isLt
    have a : (t.val:ℝ) < 720 := by exact_mod_cast ht
    exact ⟨by change 0 ≤ 2*(t.val:ℝ);positivity,by change 2*(t.val:ℝ)<1440;linarith⟩
  · change (∑ _ : Fin 1,(1:ℝ))=1
    simp
theorem ratingNN (b : Node p) : 0 ≤ rating b := by
  unfold rating; split_ifs <;> norm_num
theorem charge : charging d witness := by
  refine ⟨fun i _ => ⟨le_rfl,fun _ => ratingNN (site d i),fun _ _ => rfl⟩,?_,?_,?_⟩
  · intro _ b t
    simpa [busLoad,witness,plan] using ratingNN b
  · intro i
    norm_num [witness,plan,within,d,frozen,energy]
  · intro i j h
    cases h
theorem grid : feeder d plan := by
  refine ⟨?_,?_,?_⟩
  · intro b w t
    simp only [d,plan,within]; split_ifs <;> norm_num
  · intro w t
    norm_num [d,plan,activeNet,reactiveNet,busLoad,load,p]
  · intro e w t
    have he : e.val<32 := e.isLt
    have h : e.val≠32 := by omega
    by_cases k : e.val=31
    · norm_num [d,plan,R,load,activeNet,reactiveNet,busLoad,k]
    · have b : e.val+1≠32 := by omega
      norm_num [d,plan,R,load,activeNet,reactiveNet,busLoad,h,k,b]
theorem physical : (gold p).feasible d witness :=
  ⟨charge,grid,fun g => Fin.elim0 g⟩
-- The candidate's "voltage" row is a hard bound. Only its two active
-- balance rows, passive net-demand lower bounds and final drop are needed.
abbrev last : Node p := Fin.last 32
abbrev edge : Line p := Fin.last 31
abbrev prev : Node p := edge.castSucc
theorem blocking (P Q I V V' : ℝ) (h : 0 ≤ I) (v : V ≤ 441/400)
    (w : 81/100 ≤ V') (q : 1/5 ≤ Q) (b : Q ≤ P-I)
    (e : V'=V-2*P-I) : False := by linarith
theorem nonnegNet (x : Plan p) (b : Node p) (w : W p) (t : T p)
    (solar : x.solar b w t ≤ 0) (c : ∀ i,0 ≤ x.charge i t) :
    load b ≤ activeNet d x b w t := by
  have bus : 0 ≤ busLoad d x b t := sum_nonneg fun i _ => by split; exact c i; exact le_rfl
  have empty : (univ : Finset (G p)) = ∅ := by ext i; exact Fin.elim0 i
  unfold activeNet
  rw [empty,sum_empty,add_zero]
  change load b ≤ load b - x.solar b w t + busLoad d x b t
  linarith
theorem noHard (x : Plan p) (w : W p) (t : T p) (chargeNN : ∀ i,0 ≤ x.charge i t)
    (pv : ∀ b,x.solar b w t ≤ 0) (upper : x.voltage prev w t ≤ 441/400)
    (lower : 81/100 ≤ x.voltage last w t) (current : 0 ≤ x.current edge w t)
    (terminal : x.active last w t=activeNet d x last w t)
    (flow : x.active prev w t=x.active last w t+x.current edge w t+activeNet d x prev w t)
    (drop : x.voltage last w t=x.voltage prev w t-2*x.active prev w t-x.current edge w t) : False := by
  have hh : 1/5 ≤ activeNet d x last w t := nonnegNet x last w t (pv _) chargeNN
  have nn : 0 ≤ activeNet d x prev w t := nonnegNet x prev w t (pv _) chargeNN
  exact blocking _ (x.active last w t) _ _ _ current upper lower (by linarith) (by linarith) drop
end Grid
open Grid
theorem effective : (gold p).accepts d ∧ (gold p).feasible d witness ∧
    ¬ ∃ x, (submitted p).feasible d x := by
  refine ⟨allowed,physical,?_⟩
  rintro ⟨x,h⟩
  -- Discard f1 and every domain tag. Use only operational conditions.
  obtain ⟨_,_,_,_,_,c,_,_,_,_,_,pv,terminal,flow,drop,cur,voltage⟩ := h
  let t : WholeReference.T p := ⟨0,by decide⟩
  let w : WholeReference.W p := ⟨0,by decide⟩
  apply noHard x.1 w t (fun i => (c i t).1) (fun b => (pv b w t).2)
    (voltage prev w t).2 (voltage last w t).1 (cur edge w t).1
  · have v : x.1.active last w t=WholeReference.activeNet d x.1 last w t/1 := (terminal w t).1
    rwa [div_one] at v
  · have v : x.1.active prev w t=x.1.active last w t+1*x.1.current edge w t+
        WholeReference.activeNet d x.1 prev w t/1 := (flow edge w t).1
    rwa [one_mul,div_one] at v
  · have v : x.1.voltage last w t=x.1.voltage prev w t-
        2*(1*x.1.active prev w t+0*x.1.reactive prev w t)-
        (1*1+0*0)*x.1.current edge w t := drop edge w t
    simpa only [one_mul,zero_mul,add_zero] using v
end
#print axioms Grid.schedule
#print axioms Grid.allowed
#print axioms Grid.grid
#print axioms Grid.physical
#print axioms Grid.blocking
#print axioms Grid.noHard
#print axioms effective


-- Require the full proposition on this run’s reference and submitted terms.
theorem R10CheckedClaim : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  refine PlanGraph.refOnly (a:=gold Grid.p) (b:=submitted Grid.p) Grid.d Grid.witness
    effective.1 effective.2.1 ?_ (h Grid.p)
  rintro ⟨x,hx,_,_⟩
  exact effective.2.2 ⟨x,hx⟩
#print axioms R10CheckedClaim
