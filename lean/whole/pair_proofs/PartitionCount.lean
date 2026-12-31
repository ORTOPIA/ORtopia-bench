import Submission
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace PartitionCount
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}




-- extraPartitions counts partitions AFTER the first in the public schema.
-- The manuscript n counts all of them, including the first. Every field
-- except this representation of the count is copied unchanged.
def count (p : Parameter) : Parameter := ⟨p.years,p.extraPartitions+1⟩
def indexData (d : Input p) : Input (count p) :=
  ⟨d.utility,d.initial,d.arrival,d.untreated,d.treated,d.alpha,d.beta,d.treatmentShare,
   d.screeningCost,d.stateCost,d.wage,d.budget,d.applies,d.resource,d.perService,
   d.serviceProbability,d.serviceStandard,d.logLoss,d.monitoringWork,d.treatmentWork,d.bigM⟩
def indexPlan (x : Plan p) : Plan (count p) :=
  ⟨x.population,x.results,x.newCare,x.proxy,x.screening,x.staff⟩
def decode (x : Plan (count p)) : Plan p :=
  ⟨x.population,x.results,x.newCare,x.proxy,x.screening,x.staff⟩
theorem undo (x : Plan p) : decode (indexPlan x) = x := rfl
theorem back (x : Plan (count p)) : indexPlan (p:=p) (decode x) = x := rfl

theorem logarithm (a z : ℝ) (ha : 0 < a) (hb : a < 1) (hz : logCoefficient a z) :
    Real.log (1-a) = -z := by
  have m : Monotone (fun k : Nat => ∑ n ∈ Finset.range k, a^(n+1)/(n+1:ℝ)) := by
    intro i j h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; positivity)
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos ha] : |a| < 1)
  have he := tendsto_nhds_unique hs.tendsto_sum_nat (tendsto_atTop_isLUB m hz)
  linarith

abbrev Split (p : Parameter) := Risk → Health → Month p → Bucket p
theorem chooseBucket {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ)
    (h : ∑ i, w i = 1) (b : ∀ i, w i = 0 ∨ w i = 1) : ∃ c, ∀ i, w i = if c = i then 1 else 0 := by
  have nn (i : α) (_ : i ∈ Finset.univ) : 0 ≤ w i := by rcases b i with e|e <;> simp [e]
  have e : ∃ i, w i = 1 := by
    by_contra! f
    have z (i) := (b i).resolve_right (f i)
    simp [z] at h
  obtain ⟨c,hc⟩ := e
  refine ⟨c,fun i => ?_⟩
  split
  · rename_i eq; rwa [←eq]
  · rename_i ne
    have z : w c + w i ≤ ∑ j, w j := by
      have s : ∑ j ∈ ({c,i}: Finset α), w j = w c + w i := by simp [ne]
      rw [←s]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j hj _ => nn j hj)
    linarith [nn i (Finset.mem_univ i)]

def segments (d : Input p) (x : Plan p) (r : Risk) (i : Health) (t : Month p) :=
  ∃ w : Bucket p → ℝ, (∑ b, w b) = 1 ∧ ∀ b,
    let γ := d.alpha*d.beta
    let upper := popBound d r t.castSucc
    let a := b.val * upper / (p.extraPartitions+1 : ℝ)
    let c := (b.val+1 : ℝ) * upper / (p.extraPartitions+1 : ℝ)
    let flag := w b
    let relax := d.bigM*(1-flag)
    let u := x.population 0 r i t.castSucc
    let v := x.proxy r i t
    let s := x.screening r t
    (flag = 0 ∨ flag = 1) ∧ a*flag ≤ u ∧ u ≤ upper + (c-upper)*flag ∧ γ*a*s-relax ≤ v ∧
      v ≤ γ*c*s+relax ∧ γ*c*s + γ*u - γ*c-relax ≤ v ∧ v ≤ γ*a*s + γ*u - γ*a+relax
theorem partition (d : Input p) (x : Plan p) :
    (∀ r i t, segments d x r i t) ↔
      ∃ z : Split p, ∀ r t i b, envelope d ⟨x,z⟩ r i t b := by
  constructor
  · intro h
    choose w hsum all using h
    have a (r : Risk) (i : Health) (t : Month p) :=
      chooseBucket (w r i t) (hsum r i t) (fun b => (all r i t b).1)
    choose z exactFlag using a
    refine ⟨z,?_⟩
    intro r t i b
    have e := (all r i t b).2
    rw [exactFlag] at e
    exact e
  · rintro ⟨z,h⟩ r i t
    refine ⟨fun b => if z r i t = b then 1 else 0,by simp,fun b => ⟨?_,h r t i b⟩⟩
    dsimp only
    split <;> simp

theorem unscreened (i : Health) (a b : ℝ) :
    (if i.val < 7 then a*b else 0) = if i.val ≤ 6 then b*a else 0 := by
  split_ifs <;> first | omega | ring
theorem delay (i : Health) (a b c e u : ℝ) :
    a*u + (if i.val < 7 then b*u else 0) + (if i.val ≥ 7 then c*u else 0) - e*u =
    u*(a+(if i.val ≤ 6 then b else c)-e) := by
  split_ifs <;> first | omega | ring
theorem careStep (i : Health) (a b u v : ℝ) :
    (if i.val ≥ 1 then a*u else 0) - (if i.val ≥ 1 then b*v else 0) =
      if i.val = 0 then 0 else u*a-v*b := by
  split_ifs <;> first | omega | ring
theorem monitoring (i : Health) (a b c u v : ℝ) :
    (if i.val ≥ 1 then a*u else 0) - (if i.val ≥ 1 then b*c*v else 0) =
      if i.val = 0 then 0 else u*a-v*b*c := by
  split_ifs <;> first | omega | ring
theorem finalPop (i : Health) (a u : ℝ) :
    (if i.val ≥ 1 then a*u else 0) = if i.val = 0 then 0 else u*a := by
  split_ifs <;> first | omega | ring
theorem spend (i : Health) (s v u c : ℝ) :
    (if i.val < 7 then s*v else 0) + (if i.val ≥ 7 ∧ i.val < 13 then s*u else 0) +
      (if i.val < 13 then c else 0) =
      if i.val = 13 then 0 else s*(if i.val ≤ 6 then v else u)+c := by
  split_ifs <;> first | omega | ring
theorem clinic (i : Health) (v u : ℝ) :
    (if i.val < 7 then v else 0) + (if i.val ≥ 7 ∧ i.val < 13 then u else 0) =
      if i.val = 13 then 0 else if i.val ≤ 6 then v else u := by
  split_ifs <;> first | omega | simp
theorem live (i : Health) (v : ℝ) : (if i.val < 13 then v else 0) =
    if i.val = 13 then 0 else v := by split_ifs <;> first | omega | rfl
theorem year (t y : Nat) : (12*y ≤ t ∧ t < 12*(y+1)) ↔ t/12 = y := by omega

theorem cond (i : Health) (a b c e f : ℝ) :
    ((i.val < 7 → a ≤ c) ∧ (7 ≤ i.val ∧ i.val < 13 → a ≤ e) ∧
     (1 ≤ i.val ∧ i.val < 13 → b ≤ f) ∧ (i.val = 13 → a = 0) ∧ (i.val = 0 ∨ i.val = 13 → b = 0)) ↔
    (if i.val ≤ 6 then a ≤ c else if i.val < 13 then a ≤ e else a = 0) ∧
    (if i.val = 0 ∨ i.val = 13 then b = 0 else b ≤ f) := by
  by_cases ha : i.val = 0
  · simp [ha]
  by_cases hb : i.val = 13
  · simp [hb]
  have hc : i.val < 13 := by omega
  have hd : 1 ≤ i.val := by omega
  by_cases he : i.val < 7
  · have hf : i.val ≤ 6 := by omega
    simp [ha,hb,hc,hd,he,hf,not_le.mpr he]
  · have hf : ¬i.val ≤ 6 := by omega
    simp [ha,hb,hc,hd,he,hf,le_of_not_gt he]
theorem constraints (d : Input p) (x : Plan p) (ok : legal d) :
    (submitted (count p)).feasible (indexData d) (indexPlan x) ↔
      ∃ z : Split p, feasible d ⟨x,z⟩ := by
  have pop (r : Risk) : (∑ i, ∑ q, d.initial q r i) = ∑ q, ∑ i, d.initial q r i := Finset.sum_comm
  have wages : (∑ s, ∑ k, d.wage k * x.staff k s) = ∑ k, ∑ s, d.wage k * x.staff k s := Finset.sum_comm
  have log (s : Site) : Real.log (1 - d.serviceProbability s) = -d.logLoss s := by
    have a := ok.2.2.2.2.2.1 s
    exact logarithm _ _ a.1 a.2.1 a.2.2.2
  have fix (s : Site) (a : ℝ) :
      a + Real.log (1-d.serviceProbability s)/d.serviceStandard s =
        a - d.logLoss s/d.serviceStandard s := by rw [log,neg_div,sub_eq_add_neg]
  have w0 (t : Month p) : work d x 0 t = ∑ r, ∑ i : Health, if i.val = 13 then 0 else
      if i.val ≤ 6 then x.proxy r i t else x.population 0 r i t.castSucc := by simp [work]
  have w1 (t : Month p) : work d x 1 t = ∑ r, ∑ i : Health, if i.val = 13 then 0 else
      x.results r i t := by simp [work]
  have w2 (t : Month p) : work d x 2 t = ∑ r, ∑ i : Health, if i.val = 13 then 0 else
      d.monitoringWork i * x.population 3 r i t.castSucc + d.treatmentWork i * x.population 4 r i t.castSucc := by
    simp [work,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]
  dsimp only [submitted,indexData,indexPlan,count]
  simp only [pop,wages,Nat.cast_add,Nat.cast_one,year,fix]
  constructor
  · rintro ⟨init,bound,nn,pos,scr,staff,zero,lim,u,v,c,m,a,sel,budget,prim,lab,spec⟩
    simp only [unscreened] at u
    simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,delay] at v
    simp only [←Finset.sum_sub_distrib,careStep] at c
    simp only [←Finset.sum_sub_distrib,monitoring] at m
    simp only [finalPop] at a
    simp only [←Finset.sum_add_distrib,spend] at budget
    simp only [←Finset.sum_add_distrib,clinic] at prim
    simp only [live] at lab spec
    obtain ⟨z,bz⟩ := (partition d x).mp sel
    refine ⟨z,staff,init,bound,scr,?_,budget,?_⟩
    · intro r t i
      have n := nn r i t
      have w := pos r i t
      refine ⟨⟨u r i t,v r i t,c r i t,m r i t,a r i t,
        n.1,n.2.1,w.2,w.1,n.2.2,(cond i _ _ _ _ _).mp ?_⟩,bz r t i⟩
      have e := lim r i t
      refine ⟨e.1,e.2.1,e.2.2,?_,?_⟩
      · intro eq
        have hi : i = 13 := Fin.ext eq
        subst i; exact (zero r t).1
      · rintro (eq|eq)
        · have hi : i = 0 := Fin.ext eq
          subst i; exact (zero r t).2.1
        · have hi : i = 13 := Fin.ext eq
          subst i; exact (zero r t).2.2
    · intro k s t h
      change work d x s t ≤ _
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by
        have m : s.val < 3 := s.isLt
        rcases show s.val = 0 ∨ s.val = 1 ∨ s.val = 2 by omega with z|z|z
        · exact Or.inl (Fin.ext z)
        · exact Or.inr (Or.inl (Fin.ext z))
        · exact Or.inr (Or.inr (Fin.ext z))
      rcases hs with rfl|rfl|rfl
      · rw [w0]; exact prim t k h
      · rw [w1]; exact lab t k h
      · rw [w2]; exact spec t k h
  · rintro ⟨z,staff,init,bound,scr,step,budget,workload⟩
    have tr (r : Risk) (i : Health) (t : Month p) := (step r t i).1
    have nn (r : Risk) (i : Health) (t : Month p) := (tr r i t).2.2.2.2.2
    have lim (r : Risk) (i : Health) (t : Month p) :=
      (cond i _ _ _ _ _).mpr (nn r i t).2.2.2.2.2
    refine ⟨init,bound,?_,?_,scr,staff,?_,?_,?_,?_,?_,?_,?_,(partition d x).mpr
      ⟨z,fun r t i => (step r t i).2⟩,?_,?_,?_,?_⟩
    · exact fun r i t => ⟨(nn r i t).1,(nn r i t).2.1,(nn r i t).2.2.2.2.1⟩
    · exact fun r i t => ⟨(nn r i t).2.2.2.1,(nn r i t).2.2.1⟩
    · exact fun r t => ⟨(lim r 13 t).2.2.2.1 rfl,(lim r 0 t).2.2.2.2 (Or.inl rfl),
        (lim r 13 t).2.2.2.2 (Or.inr rfl)⟩
    · exact fun r i t => ⟨(lim r i t).1,(lim r i t).2.1,(lim r i t).2.2.1⟩
    · simp only [unscreened]; exact fun r i t => (tr r i t).1
    · simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,delay]; exact fun r i t => (tr r i t).2.1
    · simp only [←Finset.sum_sub_distrib,careStep]; exact fun r i t => (tr r i t).2.2.1
    · simp only [←Finset.sum_sub_distrib,monitoring]; exact fun r i t => (tr r i t).2.2.2.1
    · simp only [finalPop]; exact fun r i t => (tr r i t).2.2.2.2.1
    · simp only [←Finset.sum_add_distrib,spend]; exact budget
    · simp only [←Finset.sum_add_distrib,clinic]
      intro t k h
      rw [← w0]; exact workload k 0 t h
    · simp only [live]
      intro t k h
      rw [← w1]; exact workload k 1 t h
    · simp only [live]
      intro t k h
      rw [← w2]; exact workload k 2 t h
theorem cost (d : Input p) (x : Decision p) :
    (submitted (count p)).value (indexData d) (indexPlan x.toPlan) = (model p).value d x := by
  dsimp only [submitted,count,indexData,indexPlan,model]
  simp only [Finset.mul_sum]

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => (submitted (count p)).Raw (indexData d)
  accepts := fun d => (submitted (count p)).accepts (indexData d)
  feasible := fun d x => (submitted (count p)).feasible (indexData d) x
  observe := fun d x => decode ((submitted (count p)).observe (indexData d) x)
  value := fun d x => (submitted (count p)).value (indexData d) x
  sense := (submitted (count p)).sense
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨indexPlan x.toPlan,(constraints d _ ok).mpr ⟨x.partition,hx⟩,undo _,cost d x⟩
  · intro d ok x hx
    obtain ⟨z,hz⟩ := (constraints d (decode x) ok).mp hx
    exact ⟨⟨decode x,z⟩,hz,rfl,(cost d ⟨decode x,z⟩).symm⟩

-- The unconverted historical AST on the public input extraPartitions=0
-- quantifies over Fin 0. Reproduce the strict witness from auto32.
private abbrev point : GParam := ⟨1,0⟩

private def seq (k : Nat) : ℝ := ∑ n ∈ Finset.range k, (1/2:ℝ)^(n+1)/(n+1:ℝ)
private theorem bound (k : Nat) : seq k ≤ 1-(1/2:ℝ)^k := by
  induction k with
  | zero => simp [seq]
  | succ n ih =>
    have h : (1/2:ℝ)^(n+1)/(n+1:ℝ) ≤ (1/2:ℝ)^(n+1) :=
      div_le_self (by positivity) (by simp)
    unfold seq at *
    rw [Finset.sum_range_succ]
    rw [pow_succ] at h ⊢
    linarith
private theorem lub : logCoefficient (1/2) (sSup (Set.range seq)) := by
  apply isLUB_csSup (Set.range_nonempty seq)
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (bound n).trans (sub_le_self _ (by positivity))

private def stay : Risk → Health → Health → ℝ := fun _ i j => if j = i then 1 else 0
private theorem st : stochastic stay := by
  intro r i
  refine ⟨by simp [stay],?_,?_⟩
  · intro j
    unfold stay
    split <;> simp
  · rintro rfl
    simp [stay]
private def data : Input point where
  utility := fun _ => 0
  initial := fun _ _ _ => 0
  arrival := fun _ _ _ => 0
  untreated := stay
  treated := stay
  alpha := 1
  beta := 1
  treatmentShare := fun _ => 0
  screeningCost := fun _ => 0
  stateCost := fun _ _ => 0
  wage := fun _ => 0
  budget := fun _ => 0
  applies := fun _ _ => false
  resource := fun _ _ => 1
  perService := fun _ _ => 1
  serviceProbability := fun _ => 1/2
  serviceStandard := fun _ => 1
  logLoss := fun _ => sSup (Set.range seq)
  monitoringWork := fun _ => 0
  treatmentWork := fun _ => 0
  bigM := 1
private def plan : Decision point where
  population := fun _ _ _ _ => 0
  results := fun _ _ _ => 0
  newCare := fun _ _ _ => 0
  proxy := fun _ _ _ => 0
  screening := fun _ _ => 0
  staff := fun _ _ => 1
  partition := fun _ _ _ => 0
private theorem accepted : (model point).accepts data := by
  exact ⟨st,st,rfl,by norm_num [data],by norm_num [data],
    fun _ => ⟨by norm_num [data],by norm_num [data],zero_lt_one,lub⟩,
    fun _ _ _ => zero_lt_one,by simp [popBound,data]⟩
private theorem valid : (model point).feasible data plan := by
  change WholeReference.feasible data plan
  refine ⟨fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ _ => ⟨le_rfl,zero_le_one⟩,?_,?_,?_⟩
  · simp [plan,popBound,data]
  · intro r t i
    constructor
    · simp [transitions,plan,data]
    · intro b
      have e : b = 0 := by
        have hb : b.val < 1 := b.isLt
        apply Fin.ext
        change b.val = 0
        omega
      subst b
      simp [envelope,plan,popBound,data]
  · simp [careCost,plan,data]
  · simp [data]



theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a := model point) (b := submitted point) data plan accepted valid ?_ (h point)
  rintro ⟨y,hy,_,_⟩
  obtain ⟨w,s,_⟩ := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0
  change (∑ j : Fin 0, w j) = (1:ℝ) at s
  simp at s
end
end PartitionCount
#print axioms PartitionCount.undo
#print axioms PartitionCount.back
#print axioms PartitionCount.logarithm
#print axioms PartitionCount.chooseBucket
#print axioms PartitionCount.partition
#print axioms PartitionCount.constraints
#print axioms PartitionCount.cost
#print axioms PartitionCount.operational
#print axioms PartitionCount.separation
