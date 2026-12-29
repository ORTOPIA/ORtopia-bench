import Submission
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 5200
set_option maxHeartbeats 6000000
namespace StaffTransfer
variable {p : Parameter}
lemma logarithm {a b : ℝ} (h : 0 < a) (h' : a < 1) (hc : logCoefficient a b) :
    b = - Real.log (1-a) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x:=a) (by rwa [abs_of_pos h])
  exact hc.unique (isLUB_of_tendsto_atTop (monotone_nat_of_le_succ (by
    intro n
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (pow_nonneg h.le _) (by positivity)))) hs.tendsto_sum_nat)
abbrev Flags (p : Parameter) := Risk → Month p → Health → Bucket p → Bool
def lift (x : Decision p) : Flags p := fun r t i b => decide (x.partition r i t = b)
lemma uniqueChoice (f : Bucket p → Bool)
    (h : (∑ j, if f j then (1:ℝ) else 0) = 1) :
    ∃ a : Bucket p, ∀ j, f j = decide (a = j) := by
  have h' : (Finset.univ.filter fun j => f j = true).card = 1 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h'
  refine ⟨a,fun j => ?_⟩
  have hj : f j = true ↔ a = j := by
    have hm := congrArg (fun s : Finset (Bucket p) => j ∈ s) ha
    change (j ∈ Finset.univ.filter (fun j => f j = true)) = (j ∈ ({a} : Finset (Bucket p))) at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hm
    exact (Iff.of_eq hm).trans eq_comm
  cases z : f j
  · have hne : a ≠ j := fun eq => Bool.false_ne_true (z.symm.trans (hj.mpr eq))
    simp [hne]
  · simp [hj.mp z]
lemma upper (d : Input p) (r : Risk) (t : Boundary p) : popBound d r t =
    (∑ i,∑ q, d.initial q r i) + ∑ m : Month p, if m.val < t.val then ∑ i, d.arrival r i m else 0 := by
  unfold popBound
  rw [Finset.sum_comm]
lemma tran0 (d : Input p) (x : Plan p) (r : Risk) (t : Month p) (i : Health) :
(∑ j : Health, if j.val ≤ 6 then d.untreated r j i*(x.population 0 r j t.castSucc-x.proxy r j t) else 0) + d.arrival r i t + x.results r 0 t * d.untreated r 0 i = (((∑ v652 : (Fin (14)), (if ((Fin.val v652) ≤ (6)) then (((WholeReference.Input.untreated d) r v652 i) * (((WholeReference.Plan.population x) (0) r v652 (Fin.castSucc t)) - ((WholeReference.Plan.proxy x) r v652 t))) else ((0) : (ℝ)))) + ((WholeReference.Input.arrival d) r i t)) + (((WholeReference.Input.untreated d) r (0) i) * ((WholeReference.Plan.results x) r (0) t))) := by
  rw [mul_comm (x.results r 0 t)]
lemma tran1 (d : Input p) (x : Plan p) (r : Risk) (t : Month p) (i : Health) :
(∑ j : Health, d.untreated r j i * (x.population 1 r j t.castSucc + (if j.val ≤ 6 then x.proxy r j t else x.population 0 r j t.castSucc) - x.results r j t)) = ((((∑ v732 : (Fin (14)), (((WholeReference.Input.untreated d) r v732 i) * ((WholeReference.Plan.population x) (1) r v732 (Fin.castSucc t)))) + (∑ v751 : (Fin (14)), (if ((Fin.val v751) ≤ (6)) then (((WholeReference.Input.untreated d) r v751 i) * ((WholeReference.Plan.proxy x) r v751 t)) else ((0) : (ℝ))))) + (∑ v776 : (Fin (14)), (if ((Fin.val v776) ≥ (7)) then (((WholeReference.Input.untreated d) r v776 i) * ((WholeReference.Plan.population x) (0) r v776 (Fin.castSucc t))) else ((0) : (ℝ))))) - (∑ v803 : (Fin (14)), (((WholeReference.Input.untreated d) r v803 i) * ((WholeReference.Plan.results x) r v803 t)))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> first | rfl | omega | ring
lemma tran2 (d : Input p) (x : Plan p) (r : Risk) (t : Month p) (i : Health) :
(∑ j : Health, if j.val = 0 then 0 else d.untreated r j i*(x.results r j t+x.population 2 r j t.castSucc-(1-d.treatmentShare j)*x.newCare r j t)-d.treated r j i*(d.treatmentShare j*x.newCare r j t)) = ((∑ v843 : (Fin (14)), (if ((Fin.val v843) ≥ (1)) then (((WholeReference.Input.untreated d) r v843 i) * ((((WholeReference.Plan.results x) r v843 t) + ((WholeReference.Plan.population x) (2) r v843 (Fin.castSucc t))) - (((1) - ((WholeReference.Input.treatmentShare d) v843)) * ((WholeReference.Plan.newCare x) r v843 t)))) else ((0) : (ℝ)))) - (∑ v893 : (Fin (14)), (if ((Fin.val v893) ≥ (1)) then (((WholeReference.Input.treated d) r v893 i) * (((WholeReference.Input.treatmentShare d) v893) * ((WholeReference.Plan.newCare x) r v893 t))) else ((0) : (ℝ))))) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> first | rfl | omega | ring
lemma tran3 (d : Input p) (x : Plan p) (r : Risk) (t : Month p) (i : Health) :
(∑ j : Health, if j.val = 0 then 0 else d.untreated r j i*(x.population 3 r j t.castSucc+(1-d.treatmentShare j)*x.newCare r j t)-d.treated r j i*d.treatmentShare j*x.population 3 r j t.castSucc) = ((∑ v946 : (Fin (14)), (if ((Fin.val v946) ≥ (1)) then (((WholeReference.Input.untreated d) r v946 i) * (((WholeReference.Plan.population x) (3) r v946 (Fin.castSucc t)) + (((1) - ((WholeReference.Input.treatmentShare d) v946)) * ((WholeReference.Plan.newCare x) r v946 t)))) else ((0) : (ℝ)))) - (∑ v988 : (Fin (14)), (if ((Fin.val v988) ≥ (1)) then ((((WholeReference.Input.treated d) r v988 i) * ((WholeReference.Input.treatmentShare d) v988)) * ((WholeReference.Plan.population x) (3) r v988 (Fin.castSucc t))) else ((0) : (ℝ))))) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> first | rfl | omega | ring
lemma tran4 (d : Input p) (x : Plan p) (r : Risk) (t : Month p) (i : Health) :
(∑ j : Health, if j.val = 0 then 0 else d.treated r j i*(x.population 4 r j t.castSucc+d.treatmentShare j*x.population 3 r j t.castSucc+d.treatmentShare j*x.newCare r j t)) = (∑ v1042 : (Fin (14)), (if ((Fin.val v1042) ≥ (1)) then (((WholeReference.Input.treated d) r v1042 i) * ((((WholeReference.Plan.population x) (4) r v1042 (Fin.castSucc t)) + (((WholeReference.Input.treatmentShare d) v1042) * ((WholeReference.Plan.population x) (3) r v1042 (Fin.castSucc t)))) + (((WholeReference.Input.treatmentShare d) v1042) * ((WholeReference.Plan.newCare x) r v1042 t)))) else ((0) : (ℝ)))) := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> first | rfl | omega | ring
lemma cost (d : Input p) (x : Plan p) (t : Month p) : careCost d x t = (∑ v1488 : (Fin (2)), (((∑ v1493 : (Fin (14)), (if ((Fin.val v1493) ≤ (6)) then (((WholeReference.Input.screeningCost d) v1493) * ((WholeReference.Plan.proxy x) v1488 v1493 t)) else ((0) : (ℝ)))) + (∑ v1516 : (Fin (14)), (if (((Fin.val v1516) ≥ (7)) ∧ ((Fin.val v1516) ≤ (12))) then (((WholeReference.Input.screeningCost d) v1516) * ((WholeReference.Plan.population x) (0) v1488 v1516 (Fin.castSucc t))) else ((0) : (ℝ))))) + (∑ v1546 : (Fin (14)), (if ((Fin.val v1546) ≤ (12)) then (∑ v1554 : (Fin (5)), (((WholeReference.Input.stateCost d) v1554 v1546) * ((WholeReference.Plan.population x) v1554 v1488 v1546 (Fin.castSucc t)))) else ((0) : (ℝ)))))) := by
  unfold careCost
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> first | omega | simp
lemma workEq (d : Input p) (x : Plan p) (s : Site) (t : Month p) : work d x s t = (if ((Fin.val s) = (0)) then (∑ v1619 : (Fin (2)), ((∑ v1623 : (Fin (14)), (if ((Fin.val v1623) ≤ (6)) then ((WholeReference.Plan.proxy x) v1619 v1623 t) else ((0) : (ℝ)))) + (∑ v1641 : (Fin (14)), (if (((Fin.val v1641) ≥ (7)) ∧ ((Fin.val v1641) ≤ (12))) then ((WholeReference.Plan.population x) (0) v1619 v1641 (Fin.castSucc t)) else ((0) : (ℝ)))))) else (if ((Fin.val s) = (1)) then (∑ v1671 : (Fin (2)), (∑ v1674 : (Fin (14)), (if ((Fin.val v1674) ≤ (12)) then ((WholeReference.Plan.results x) v1671 v1674 t) else ((0) : (ℝ))))) else (∑ v1692 : (Fin (2)), (∑ v1695 : (Fin (14)), (if ((Fin.val v1695) ≤ (12)) then ((((WholeReference.Input.monitoringWork d) v1695) * ((WholeReference.Plan.population x) (3) v1692 v1695 (Fin.castSucc t))) + (((WholeReference.Input.treatmentWork d) v1695) * ((WholeReference.Plan.population x) (4) v1692 v1695 (Fin.castSucc t)))) else ((0) : (ℝ))))))) := by
  unfold work
  have h0 : s = 0 ↔ s.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => Fin.ext h⟩
  have h1 : s = 1 ↔ s.val = 1 := ⟨fun h => by rw [h]; rfl,fun h => Fin.ext h⟩
  simp only [h0,h1]
  by_cases hs : s.val = 0
  · simp only [if_pos hs]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> first | rfl | omega | simp
  simp only [if_neg hs]
  by_cases hs' : s.val = 1 <;> simp only [hs',ite_true,ite_false]
  all_goals
    refine Finset.sum_congr rfl (fun r _ => ?_)
    try rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> first | rfl | omega | simp
lemma year (t n : Nat) : t/12 = n ↔ 12*n ≤ t ∧ t < 12*(n+1) := by omega
lemma same (d : Input p) (hl : legal d) (x : Decision p) :
    (model p).feasible d x ↔ (submitted p).feasible d (x.toPlan,lift x) := by
  have logRule (s : Site) : d.logLoss s = -Real.log (1-d.serviceProbability s) := by
    obtain ⟨h,h',_,hc⟩ := hl.2.2.2.2.2.1 s
    exact logarithm h h' hc
  dsimp only [model,submitted,feasible,transitions,envelope]
  simp only [tran0,tran1,tran2,tran3,tran4,workEq,cost,upper,logRule,neg_div,sub_neg_eq_add,year,
    lift,decide_eq_true_eq, Nat.cast_add,Nat.cast_one,ge_iff_le]
  constructor
  · rintro ⟨staff,init,pop,screen,all,budget,cap⟩
    refine ⟨⟨staff,?_⟩,fun r t q i => pop q r i t,init,?_,?_,?_,?_,?_,?_,?_,?_,budget,fun t s k => cap k s t⟩
    · intro r t
      refine ⟨(screen r t).1,(screen r t).2,fun i => ?_⟩
      obtain ⟨_,_,_,_,_,hr,hc,hm,hd,hv,_⟩ := (all r t i).1
      exact ⟨hv,hr,hc,hd,hm⟩
    · intro r t
      have pair (i : Health) := (all r t i).1.2.2.2.2.2.2.2.2.2.2
      refine ⟨fun i => ⟨fun hi => ?_,fun hi => ?_,fun hi => ?_⟩,?_,?_,?_⟩
      · simpa only [if_pos hi] using (pair i).1
      · simpa only [if_neg (show ¬ i.val ≤ 6 by omega),if_pos (show i.val < 13 by omega)] using (pair i).1
      · simpa only [if_neg (show ¬ (i.val = 0 ∨ i.val = 13) by omega)] using (pair i).2
      · simpa using (pair 13).1
      · simpa using (pair 0).2
      · simpa using (pair 13).2
    · exact fun r t i => (all r t i).1.1
    · exact fun r t i => (all r t i).1.2.1
    · exact fun r t i => (all r t i).1.2.2.1
    · exact fun r t i => (all r t i).1.2.2.2.1
    · exact fun r t i => (all r t i).1.2.2.2.2.1
    · intro r t i
      exact ⟨by simp,fun b => ⟨((all r t i).2 b).1,((all r t i).2 b).2.1⟩⟩
    · exact fun r t i b => ((all r t i).2 b).2.2
  · rintro ⟨⟨staff,domains⟩,pop,init,limits,h0,h1,h2,h3,h4,part,env,budget,cap⟩
    refine ⟨staff,init,fun q r i t => pop r t q i,fun r t => ⟨(domains r t).1,(domains r t).2.1⟩,?_,budget,fun k s t => cap t s k⟩
    intro r t i
    obtain ⟨hv,hr,hc,hd,hm⟩ := (domains r t).2.2 i
    obtain ⟨lim,h13,z0,z13⟩ := limits r t
    refine ⟨⟨h0 r t i,h1 r t i,h2 r t i,h3 r t i,h4 r t i,hr,hc,hm,hd,hv,?_,?_⟩,
      fun b => ⟨((part r t i).2 b).1,((part r t i).2 b).2,env r t i b⟩⟩
    · split
      · exact (lim i).1 (by omega)
      split
      · exact (lim i).2.1 (by omega)
      have hi : i = 13 := Fin.ext (by change i.val = 13;omega)
      rw [hi]; exact h13
    · split
      · rename_i he
        rcases he with e|e
        · rw [show i = 0 from Fin.ext e];exact z0
        · rw [show i = 13 from Fin.ext e];exact z13
      exact (lim i).2.2 (by omega)
end StaffTransfer
end
open StaffTransfer
theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨(x.toPlan,lift x),(same d hd x).mp hx,rfl,rfl⟩
  · rintro d hd ⟨y,u⟩ hy
    have choice (r : Risk) (i : Health) (t : Month p) :
        ∃ a : Bucket p, ∀ j, u r t i j = decide (a = j) := by
      exact uniqueChoice (p:=p) (u r t i) ((hy.2.2.2.2.2.2.2.2.2.1 r t i).1)
    choose select hs using choice
    let x : Decision p := ⟨y,select⟩
    have eu : u = lift x := by
      funext r t i j
      exact hs r i t j
    rw [eu] at hy
    exact ⟨x,(same d hd x).mpr hy,rfl,rfl⟩
#print axioms verified
