import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
namespace RailWitness
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
abbrev p : Parameter := ⟨1,1,1,1,1,0,0,0⟩
def d : Input p where
  component _ := 0
  initial _ := 1
  position _ := 5
  renewed _ := 0
  natural _ := 1
  renewal _ _ := 0
  deterioration _ _ z := z+1
  reference _ := 0
  limit _ := 1
  renewalCost _ := 1
  slow _ := 1/2
  fast _ := 1/2
  eta := 1/2
  costScale := 1
  crew := 0
  boundary k := k.val
  traffic _ := 1
  minSlot := 1
  timeGap := 1
  setup := 0
  slotFee := 1
  slotWeight := 1
  trackMin := 0
  trackMax := 10
  minLength := 1
  maxLength := 10
  geometryGap := 1
  onSpeed := 1
  offSpeed := 1
  startTime := 0
  stopTime := 0
  reward := 1
  feedback := 1

theorem legal : (model p).accepts d ∧ (submitted p).accepts d := by
  norm_num [model,submitted,d,p,C,U,Tariff,Fin.forall_fin_one,Fin.exists_fin_one]

theorem unschedulable (h : Strategic p) :
    ¬ highOK d d.initial h ∧ ¬ Benchmark.feasibleDay d d.initial h := by
  cases e : h 0 with
  | none =>
    have no (m) : ¬healthy d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [RenewalMaintenance.cond,e,avg,d,p,U,Finset.sum_const,Fin.sum_univ_one] at h1
    have no' (m) : ¬Benchmark.safe d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [Benchmark.state,e,avg,d,p,U,Finset.sum_const,Fin.sum_univ_one] at h1
    have prodOne (f : C p → ℝ) : (∏ c : C p, f c) = f 0 := Fin.prod_univ_one _
    constructor
    · intro ok
      have hh := ok.2
      rw [prodOne,if_neg (no false),if_neg (no true)] at hh
      norm_num [d] at hh
    · intro ok
      have hh := ok.2
      rw [prodOne,if_neg (no' false),if_neg (no' true)] at hh
      norm_num [d] at hh
  | some t =>
    have hh : 0 < (Finset.univ.filter fun c => h c = some t).card :=
      Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    exact ⟨fun ok => (not_le_of_gt hh) (ok.1 t), fun ok => (not_le_of_gt hh) (ok.1 t)⟩

-- The special benchmark reports an empty output on failure. The manuscript
-- rejects it. Neither produces an actual first-day operation.
theorem terminationOnly :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (model p).feasible d [] ∧ (∀ x, (model p).feasible d x → x = []) ∧
    ¬ ∃ x, (submitted p).feasible d x := by
  refine ⟨legal.1,legal.2,?_,?_,?_⟩
  · change ¬ ∃ h, highOK d d.initial h
    exact fun ⟨h,hh⟩ => (unschedulable h).1 hh
  · intro x hx
    cases x with
    | nil => rfl
    | cons a xs =>
      change execute d 1 d.initial (a::xs) at hx
      rw [execute] at hx
      exact False.elim ((unschedulable a.high).1 hx.1)
  · rintro ⟨x,hx⟩
    cases x with
    | nil => exact hx
    | cons a xs =>
      change Benchmark.run d 1 d.initial (a::xs) at hx
      rw [Benchmark.run] at hx
      exact (unschedulable a.high).2 hx.1

theorem zeroDenominator (r : ℝ) (hr : 0 ≤ r) :
    ¬ (0 : ℝ) / 0 > r ∧ ¬ (0 : ℝ) < 0 := by simp [hr]
#print axioms terminationOnly
#print axioms zeroDenominator
end
end RailWitness

-- Start of r23 mathematical audit
namespace R23Rail
noncomputable section
open RenewalMaintenance
open scoped BigOperators
variable {p : RenewalMaintenance.Parameter}

lemma dynamics (d : Input p) (w : Severity p) (h : Strategic p) (c : C p) (b : Bool) (n : ℕ) :
    Benchmark.state d w h c b n = RenewalMaintenance.cond d w h c b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Benchmark.state,RenewalMaintenance.cond,ih]

theorem scenario_test (d : Input p) (w : Severity p) (h : Strategic p) :
    (Benchmark.feasibleDay d w h ↔ highOK d w h) ∧
    Benchmark.table d w h = highCost d w h := by
  constructor
  · have hs : Benchmark.safe d w h = healthy d w h := by
      funext c b
      simp only [Benchmark.safe,healthy,dynamics]
    unfold Benchmark.feasibleDay highOK
    rw [hs]
  · simp only [Benchmark.table,highCost,dynamics,Finset.sum_add_distrib,Finset.mul_sum]

theorem all_scores (d : Input p) (w : Severity p) (a : RenewalMaintenance.Plan p) :
    Benchmark.scores d w a = values d w a := by
  induction a generalizing w with
  | nil => rfl
  | cons day rest ih =>
    rw [Benchmark.scores,values]
    dsimp only
    rw [(scenario_test d w day.high).2,ih]

-- The input-output comparison here is for schedules with one day per planned date.
-- Positivity and the size of the initial greedy representation are checked at
-- the reached severities only. Neither side's optimality is assumed.
def wellSized (d : Input p) : Severity p → RenewalMaintenance.Plan p → Prop
  | _,[] => True
  | w,a::as =>
    let us := eligibleSet d a.high
    (us ≠ ∅ → (greedy d p.units us).length ≤ p.extraClusters + 1 ∧
      0 ≤ ∑ u ∈ us, w u) ∧ wellSized d (nextSeverity d w a) as

theorem run (d : Input p) (w : Severity p) (a : RenewalMaintenance.Plan p)
    (hs : wellSized d w a) : Benchmark.run d a.length w a ↔ execute d a.length w a := by
  induction a generalizing w with
  | nil => simp only [List.length_nil,Benchmark.run,execute,iff_self]
  | cons day rest ih =>
    have size := hs.1
    have tail := ih (nextSeverity d w day) hs.2
    have safe (h : Strategic p) := (scenario_test d w h).1
    have table (h : Strategic p) := (scenario_test d w h).2
    simp only [List.length_cons,Benchmark.run,execute,tail,safe,table]
    by_cases he : eligibleSet d day.high = ∅
    · simp [he]
    · obtain ⟨hg,hn⟩ := size he
      have equiv : (0 < ∑ u ∈ eligibleSet d day.high, w u) ↔
          (∑ u ∈ eligibleSet d day.high, w u) ≠ 0 :=
        ⟨ne_of_gt,fun h => lt_of_le_of_ne hn (Ne.symm h)⟩
      simp only [if_neg he,equiv,hg,true_and]

theorem full_schedule (d : Input p) (a : RenewalMaintenance.Plan p)
    (len : a.length = p.days) (ok : wellSized d d.initial a) :
    ((submitted p).feasible d a ↔ (RenewalMaintenance.model p).feasible d a) ∧
    (submitted p).value d a = (RenewalMaintenance.model p).value d a := by
  have he := run d d.initial a ok
  rw [len] at he
  exact ⟨he,all_scores _ _ _⟩
#print axioms dynamics
#print axioms scenario_test
#print axioms all_scores
#print axioms run
#print axioms full_schedule
end
end R23Rail

-- Start R24
namespace General.R24
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
variable {q : Spec} (d : Data q)
theorem highStage (w : Severity q.grid) (s : Strategy q) :
    (feasibleStage d w s ↔ feasible d w s) ∧ criterion d w s = expectation d w s := by
  constructor
  · have e (h : Scene q) :
        d.probability h * (if allowed d w s h then (1:ℝ) else 0) =
        if allowed d w s h then d.probability h else 0 := by split <;> simp
    simp only [feasibleStage,feasible,e,ge_iff_le]
  · simp only [criterion,expectation,scenarioCost,charge,penalties,Finset.sum_add_distrib]
    rfl

-- A feedback fraction is only evaluated on trials with work remaining.
def definedFeedback : ℕ → Severity q.grid → List (Stage q) → Prop
 | 0,_,_ => True
 | _+1,_,[] => True
 | n+1,w,x::xs =>
    (∀ a, let us := d.eligible a w (pending d x.schedule a)
          ∀ t ∈ x.trials a, remaining (d.work a) us t (q.grid.extraSlots+1) ≠ ∅ →
            0 < ∑ u ∈ us, w u) ∧
    definedFeedback n (next d w x (q.grid.days-(n+1))) xs

theorem allDays (n : ℕ) (w : Severity q.grid) (xs : List (Stage q)) :
    checkDays d n w xs ↔ executeDays d n w xs ∧ definedFeedback d n w xs := by
  induction n generalizing w xs with
  | zero => simp [checkDays,executeDays,definedFeedback]
  | succ n ih =>
    cases xs with
    | nil => simp [checkDays,executeDays,definedFeedback]
    | cons x xs =>
      have h (s : Strategy q) := (highStage d w s).1
      have e (s : Strategy q) := (highStage d w s).2
      simp only [checkDays,executeDays,definedFeedback,ih,h,e]
      tauto
theorem costs (w : Severity q.grid) (n : ℕ) (xs : List (Stage q)) :
    results d n w xs = report d n w xs := by
  induction xs generalizing w n with
  | nil => rfl
  | cons x xs ih =>
    rw [results,report,(highStage d w x.schedule).2,ih]
theorem full (xs : List (Stage q)) :
    ((General.submitted q).feasible d xs ↔ (General.model q).feasible d xs ∧
      definedFeedback d q.grid.days d.initial xs) ∧
    (General.submitted q).value d xs = (General.model q).value d xs :=
  ⟨allDays _ _ _ _,costs _ _ _ _⟩
#print axioms highStage
#print axioms allDays
#print axioms costs
#print axioms full
end
end General.R24

namespace General.R24
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
variable {q : Spec} (d : Data q)

-- Existence of a genuine fraction. Lean's arbitrary convention 0/0 = 0
-- cannot by itself specify a percentage.
def fraction (a b : ℝ) := ∃! f : ℝ, f*b = a
theorem nonzero (a b : ℝ) : fraction a b ↔ b ≠ 0 := by
  constructor
  · rintro ⟨f,h,u⟩ rfl
    have z : a = 0 := by simpa using h.symm
    have e := (u 0 (by simp [z])).trans (u 1 (by simp [z])).symm
    norm_num at e
  · intro hb
    exact ⟨a/b,div_mul_cancel₀ _ hb,fun f h => (eq_div_iff hb).mpr h⟩

-- Check the two divisions only on days and rounds where a remainder exists.
def ratioDefined (w : Severity q.grid) (x : Stage q) :=
  ∀ a, let us := d.eligible a w (pending d x.schedule a)
       ∀ t ∈ x.trials a,
       let rem := remaining (d.work a) us t (q.grid.extraSlots+1)
       rem ≠ ∅ → fraction (∑ u ∈ rem, w u) (∑ u ∈ us, w u) ∧
                 fraction rem.card us.card
def physical : ℕ → Severity q.grid → List (Stage q) → Prop
 | 0,_,ls => ls = []
 | _+1,_,[] => False
 | n+1,w,x::xs =>
    (∀ u, 0 ≤ w u) ∧ feasible d w x.schedule ∧
    (∀ s, feasible d w s → expectation d w x.schedule ≤ expectation d w s) ∧
    applyDay d w x ∧ ratioDefined d w x ∧
    physical n (next d w x (q.grid.days-(n+1))) xs

def validSeverity : ℕ → Severity q.grid → List (Stage q) → Prop
 | 0,_,_ => True
 | _+1,_,[] => True
 | n+1,w,x::xs => (∀ u, 0 ≤ w u) ∧ validSeverity n (next d w x (q.grid.days-(n+1))) xs

theorem physical_equiv (n : ℕ) (w : Severity q.grid) (xs : List (Stage q)) :
    physical d n w xs ↔ validSeverity d n w xs ∧ checkDays d n w xs := by
  induction n generalizing w xs with
  | zero => simp [physical,validSeverity,checkDays]
  | succ n ih =>
    cases xs with
    | nil => simp [physical,validSeverity,checkDays]
    | cons x xs =>
      have h (s : Strategy q) := (highStage d w s).1
      have e (s : Strategy q) := (highStage d w s).2
      simp only [physical,validSeverity,checkDays,ih,h,e]
      constructor
      · rintro ⟨hw,fs,op,ap,rat,hv,ch⟩
        refine ⟨⟨hw,hv⟩,fs,op,ap,?_,ch⟩
        intro a t ht hr
        have hn := (nonzero _ _).mp (rat a t ht hr).1
        exact lt_of_le_of_ne (Finset.sum_nonneg (fun u _ => hw u)) (Ne.symm hn)
      · rintro ⟨⟨hw,hv⟩,fs,op,ap,pos,ch⟩
        refine ⟨hw,fs,op,ap,?_,hv,ch⟩
        unfold ratioDefined
        dsimp only
        intro a t ht hr
        have hp := pos a t ht hr
        refine ⟨(nonzero _ _).mpr hp.ne',(nonzero _ _).mpr ?_⟩
        apply Nat.cast_ne_zero.mpr
        intro hz
        have eq := Finset.card_eq_zero.mp hz
        rw [eq,Finset.sum_empty] at hp
        exact lt_irrefl _ hp

theorem allSchedules :
    {z | ∃ x, physical d q.grid.days d.initial x ∧ (x,report d 0 d.initial x) = z} =
    {z | ∃ x, validSeverity d q.grid.days d.initial x ∧ checkDays d q.grid.days d.initial x ∧
        (x,results d 0 d.initial x) = z} := by
  simp only [physical_equiv,costs,and_assoc]
#print axioms nonzero
#print axioms physical_equiv
#print axioms allSchedules
end
end General.R24

namespace Trial24
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
variable {p : Parameter} (d : Input p)
def clamp (j : Tariff p) (t : ℝ) :=
  min (d.boundary j.succ) (max (d.boundary j.castSucc) t)
def tariff (x : Slots p) :=
  (∑ i, ∑ j : Tariff p, d.traffic j * (clamp d j (x i).hi - clamp d j (x i).lo)) +
  d.slotWeight*d.slotFee*(∑ i, if (x i).hi ≤ lineEnd d then (1:ℝ) else 0)
def merit (w : Severity p) (us : Finset (U p)) (a : Clusters p) :=
  (∑ i, ∑ u ∈ us, w u * (if (a i).lo ≤ d.position u ∧ d.position u ≤ (a i).hi
    then (1:ℝ) else 0)) +
  d.reward*(∑ i, (1 - (if (a i).hi ≤ d.trackMax then (1:ℝ) else 0)))
def slotOpt (need : ℝ) (x : Slots p) :=
  midOK d need x ∧ ∀ y, midOK d need y → tariff d x ≤ tariff d y
def zoneOpt (w : Severity p) (us : Finset (U p)) (t : Trial p) :=
  ∀ i, (t.slots i).hi ≤ lineEnd d →
    let T := (t.slots i).hi-(t.slots i).lo
    let I := unserved d us t i
    lowOK d T (t.clusters i) ∧ ∀ a, lowOK d T a → merit d w I a ≤ merit d w I (t.clusters i)

theorem tariffs (h : ∀ j : Tariff p, d.boundary j.castSucc < d.boundary j.succ)
    (x : Slots p) : tariff d x = midCost d x := by
  have eq (j : Tariff p) (t : ℝ) :
      max (min (d.boundary j.succ) t) (d.boundary j.castSucc) = clamp d j t := by
    unfold clamp
    rw [max_min_distrib_right,max_eq_left (h j).le,max_comm t]
  unfold midCost tariff
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  simp only [eq,clamp,mul_ite,mul_one,mul_zero]
  simp only [min_comm]

theorem scores (w : Severity p) (us : Finset (U p)) (a : Clusters p) :
    merit d w us a = lowValue d w us a := by
  unfold merit lowValue
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : (a i).lo ≤ d.position u ∧ d.position u ≤ (a i).hi <;> simp [covered,h]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : (a i).hi ≤ d.trackMax
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]

theorem argOpt (h : ∀ j : Tariff p, d.boundary j.castSucc < d.boundary j.succ)
    (w : Severity p) (us : Finset (U p)) (E : ℝ) (x : Trial p) :
    trialOK d w us E x ↔ slotOpt d E x.slots ∧ zoneOpt d w us x := by
  simp only [trialOK,slotOpt,zoneOpt,tariffs d h,scores,and_assoc]

theorem every_round (h : ∀ j : Tariff p, d.boundary j.castSucc < d.boundary j.succ)
    (w : Severity p) (us : Finset (U p)) (E : ℝ) (ts : List (Trial p)) (treated : Finset (U p))
    (ok : iterate d w us E ts treated) :
    ∀ x ∈ ts, (∃ need, slotOpt d need x.slots) ∧ zoneOpt d w us x := by
  induction ts generalizing E with
  | nil => simp
  | cons t ts ih =>
    rw [iterate] at ok
    obtain ⟨top,tail⟩ := ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hr
    · obtain ⟨a,b⟩ := (argOpt d h w us E x).mp top
      exact ⟨⟨E,a⟩,b⟩
    · split at tail
      · exact ih _ tail x hr
      · rw [tail.1] at hr
        contradiction
#print axioms tariffs
#print axioms scores
#print axioms argOpt
#print axioms every_round
end
end Trial24

namespace ComponentTiming
noncomputable section
-- One step, one scenario of mass one, one renewal slot per component,
-- equal unit sampling period and equal unit separation (one slot, (9)
-- vacuous). The first component can be renewed now, the second cannot.
-- Nearest-step rounding selects the earlier integer in a tie.
def renew (t : ℝ) : Prop := t ≤ 1/2
def condition (t : ℝ) : ℝ := if t ≤ 1/2 then 0 else 2
def spend (t : ℝ) : ℝ := if t ≤ 1/2 then 1 else 0
def loss (t : ℝ) := |condition t-0| + spend t
def chance (s t : ℝ) : ℝ := if condition s ≤ 3 ∧ condition t ≤ 3 then 1 else 0
def timing (a gap s : ℝ) := a ≤ s ∧ s ≤ 1+1*gap
def reference := {z : ℝ | ∃ s t, timing 0 1 s ∧ timing 1 1 t ∧
     1/2 ≤ chance s t ∧ loss s+loss t=z}
def manuscript (a gap : ℝ) := {z : ℝ | ∃ s t, timing a gap s ∧ timing a gap t ∧
     1/2 ≤ chance s t ∧ loss s+loss t=z}
theorem jointSafety (s t : ℝ) : 1/2 ≤ chance s t := by
  have b (u : ℝ) : condition u ≤ 3 := by unfold condition; split <;> norm_num
  rw [chance,if_pos ⟨b s,b t⟩]
  norm_num
theorem exactLoss (t : ℝ) : loss t=1 ∨ loss t=2 := by
  by_cases h : t ≤ 1/2 <;> norm_num [loss,condition,spend,h]
theorem componentOptimum : IsLeast reference 3 := by
  refine ⟨⟨0,1,by norm_num [timing],by norm_num [timing],jointSafety _ _,
    by norm_num [loss,condition,spend]⟩,?_⟩
  rintro _ ⟨s,t,_,ht,_,rfl⟩
  have late : ¬ t ≤ 1/2 := not_le.mpr (lt_of_lt_of_le (by norm_num) ht.1)
  have two : loss t=2 := by norm_num [loss,condition,spend,late]
  rcases exactLoss s with e|e <;> norm_num [two,e]
-- Any scalar lower bound and separation, even if chosen after seeing the
-- instance, gives the same menu of dates to both components. Repeating
-- the cheaper date is feasible and strictly improves every cost-3 plan.
theorem noScalar (a gap : ℝ) : ¬ IsLeast (manuscript a gap) 3 := by
  rintro ⟨⟨s,t,hs,ht,_,e⟩,low⟩
  have hi : (3:ℝ) ≤ loss s + loss s := low ⟨s,s,hs,hs,jointSafety _ _,rfl⟩
  have hj : (3:ℝ) ≤ loss t + loss t := low ⟨t,t,ht,ht,jointSafety _ _,rfl⟩
  rcases exactLoss s with u|u <;> rcases exactLoss t with v|v <;>
    norm_num [u,v] at e hi hj
theorem lostTiming : ∃ v, IsLeast reference v ∧ ∀ a gap, ¬IsLeast (manuscript a gap) v :=
  ⟨3,componentOptimum,noScalar⟩
#print axioms jointSafety
#print axioms exactLoss
#print axioms componentOptimum
#print axioms noScalar
#print axioms lostTiming
end
end ComponentTiming
