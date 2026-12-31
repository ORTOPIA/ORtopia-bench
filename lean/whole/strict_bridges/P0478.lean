import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 4500000

namespace Tariff
open RenewalMaintenance ModelJudge
abbrev P : Parameter := ⟨1,1,1,1,1,0,0⟩
def D (ρ : ℝ) : Input P where
 component := fun _ => 0
 initial := fun _ => 1
 position := fun _ => 0
 renewed := fun _ => 0
 natural := fun _ => 2
 extra := fun _ => 0
 reference := fun _ => 0
 limit := fun _ => 1
 renewalCost := fun _ => 1
 slow := 1/2
 fast := 1/2
 eta := 1/2
 costScale := 1
 crew := 1
 boundary := fun t => 2 * t.val
 traffic := fun _ => ρ
 minSlot := 1
 timeGap := 1
 setup := 1
 slotFee := 1
 slotWeight := 1
 trackMin := 0
 trackMax := 2
 minLength := 1
 maxLength := 1
 geometryGap := 1
 onSpeed := 1
 offSpeed := 1
 startTime := 0
 stopTime := 0
 reward := 0
 feedback := 1
def renew : Strategic P := fun _ => some 0
def only : Finset (U P) := {0}
def block : Trial P := ⟨fun _ => ⟨0,2⟩, fun _ _ => ⟨0,1⟩⟩
def day : Daily P := ⟨renew,[block],only⟩
variable (ρ : ℝ)
theorem accept : (model P).accepts (D ρ) := by
  norm_num [model,D,P,C,U,Slot,Fin.forall_fin_succ]
theorem upper : highOK (D ρ) (D ρ).initial renew := by
  norm_num [highOK,healthy,renew,D,P,RenewalMaintenance.cond,C,Fin.forall_fin_succ,Finset.univ_unique]
theorem forced (h : Strategic P) (ok : highOK (D ρ) (D ρ).initial h) :
    h = renew := by
  funext c
  have hc : c=0 := Subsingleton.elim _ _
  rw [hc]
  cases eq : h 0 with
  | some t =>
    change some t = some 0
    rw [Subsingleton.elim t 0]
  | none =>
    have sev := ok.2
    norm_num [highOK,healthy,renew,D,P,RenewalMaintenance.cond,C,U,avg,Fin.forall_fin_succ,Finset.univ_unique,eq] at sev
theorem eligible : eligibleSet (D ρ) renew = only := by
  simp [eligibleSet,renew,D,only,U,P,Finset.univ_unique]
theorem counted : greedy (D ρ) P.units only = [⟨0,1⟩] := by
  norm_num [greedy,D,P,only]
theorem work : estimate (D ρ) only = 1 := by
  unfold estimate
  rw [counted]
  norm_num [duration,D,P,Cluster,Finset.univ_unique]
theorem middle : midOK (D ρ) 1 block.slots := by
  norm_num [midOK,block,D,P,lineEnd,Slot,Fin.forall_fin_succ,Finset.univ_unique]
theorem forcedMiddle (m : Slots P) (ok : midOK (D ρ) 1 m) : m = block.slots := by
  have workRow := ok.2.2.2.2
  have boundary := ok.1
  have uniq (g : Slot P → ℝ) : (∑ i, g i) = g 0 := Fin.sum_univ_one g
  rw [uniq] at workRow
  norm_num [D] at boundary
  have e : lineEnd (D ρ) = 2 := by norm_num [lineEnd,D,P]
  rw [e] at workRow
  split at workRow
  · next h =>
    have st : (D ρ).setup = 1 := rfl
    rw [st] at workRow
    have l : (m 0).lo = 0 := by linarith
    have r : (m 0).hi = 2 := by linarith
    funext j
    rw [show j=0 from @Subsingleton.elim (Fin 1) _ j 0]
    change m 0 = ⟨0,2⟩
    rw [←l,←r]
  · norm_num at workRow
theorem lower : lowOK (D ρ) 2 (block.clusters 0) := by
  norm_num [lowOK,duration,D,P,block,Cluster,Fin.forall_fin_succ,Finset.univ_unique]
theorem first : remaining (D ρ) only block 0 = only := by
  simp [remaining]
theorem done : remaining (D ρ) only block (P.extraSlots+1) = ∅ := by
  norm_num [remaining,only,D,P,block,Slot,Cluster,lineEnd,covered,Fin.exists_fin_succ]
theorem optimal (a : Clusters P) :
    lowValue (D ρ) (D ρ).initial only a ≤
    lowValue (D ρ) (D ρ).initial only (block.clusters 0) := by
  norm_num [lowValue,only,D,block,covered,Cluster,P,Finset.univ_unique]
  exact le_trans (Finset.card_filter_le _ _) (by norm_num)
theorem single : trialOK (D ρ) (D ρ).initial only 1 block := by
  refine ⟨middle ρ,?_,?_⟩
  · intro m ok
    rw [forcedMiddle ρ m ok]
  · intro s _
    rw [show s=0 from @Subsingleton.elim (Fin 1) _ s 0]
    simp only [Fin.val_zero,first]
    have two : (block.slots 0).hi - (block.slots 0).lo = 2 := sub_zero _
    rw [two]
    exact ⟨lower ρ,fun y _ => optimal ρ y⟩
theorem full : (model P).feasible (D ρ) [day] := by
  change execute (D ρ) 1 (D ρ).initial [day]
  rw [execute]
  dsimp only [day]
  rw [eligible]
  refine ⟨upper ρ,fun h hh => le_of_eq (by rw [forced ρ h hh]),?_,by rw [execute]⟩
  rw [if_neg (show only ≠ ∅ by simp [only]),counted,work]
  refine ⟨by decide,by norm_num [only,D],?_⟩
  rw [iterate]
  dsimp only
  rw [done]
  simp only [ne_eq,not_true_eq_false,false_and,if_false,Finset.sdiff_empty]
  exact ⟨single ρ,trivial,trivial⟩
end Tariff

namespace Manuscript
abbrev Models := ∀ p : GParam, ModelJudge.Model (GInput p) (GPlan p) (GValue p)
open Tariff

/-- The manuscript's global input table (L109) binds each tariff to the
    matching public interval. Preserve the compiled input row, allowing
    any values for all four private parameters, separately for each lift.
    No optimality, plan decoder or objective map is assumed here. -/
def Preserves (s : Models) : Prop :=
  ∀ (p : GParam) (d : GInput p) (x : (s p).Raw d), (s p).feasible d x →
    ∃ n work epsilon charge, externalInputs p d n work epsilon charge

theorem tariffDomain {s : Models} (h : Preserves s) {p : GParam} {d : GInput p}
    {x : (s p).Raw d} (hx : (s p).feasible d x)
    (i : Fin (p.extraSlots + 1)) : 0 ≤ d.traffic i := by
  obtain ⟨_,_,_,_,rows⟩ := h p d x hx
  exact (rows.2.2.2.2.2.2.2 i).2

theorem rejected : ¬ ∃ s : Models,
    (∀ p, PlanGraph.Equivalent (WholeReference.model p) (s p)) ∧ Preserves s := by
  rintro ⟨s,eqv,h⟩
  let gold := WholeReference.model P
  let d := D (-1)
  have r : PlanGraph.Reachable gold d (gold.observe d [day]) (gold.value d [day]) :=
    ⟨[day],full (-1),rfl,rfl⟩
  obtain ⟨x,hx,_,_⟩ := ((eqv P).2 d (accept (-1)) _ _).mp r
  have bad : (0:ℝ) ≤ -1 := tariffDomain h hx 0
  norm_num at bad
end Manuscript
#print axioms Manuscript.rejected
