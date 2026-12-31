import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit tick change lastStage timeAt inWindow from WholeReference
open scoped BigOperators
namespace FlightTicks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- Time origin is a coordinate convention. Only absolute times are shifted.
-- Window lengths, transit/turnaround durations, capacities and rates do not change.
def shift (d : Input p) : Input p :=
  {d with low := fun f j => d.low f j - 1
          high := fun f j => d.high f j - 1
          scheduledDeparture := fun f => d.scheduledDeparture f - 1
          scheduledArrival := fun f => d.scheduledArrival f - 1}
def undo (d : Input p) : Input p :=
  {d with low := fun f j => d.low f j + 1
          high := fun f j => d.high f j + 1
          scheduledDeparture := fun f => d.scheduledDeparture f + 1
          scheduledArrival := fun f => d.scheduledArrival f + 1}
def encode (w : Plan p) : Plan p := fun f j t => w f j (t+1)
def decode (w : Plan p) : Plan p := fun f j t => w f j (t-1)
theorem invert (d : Input p) : undo (shift d) = d ∧ shift (undo d) = d := by
  cases d; simp [shift,undo]
theorem unroll (w : Plan p) : decode (encode w) = w := by
  funext f j t; simp [decode,encode]
theorem reroll (w : Plan p) : encode (decode w) = w := by
  funext f j t; simp [decode,encode]
theorem binary (x y : Bool) : bit x ≤ bit y ↔ (x = true → y = true) := by
  cases x <;> cases y <;> norm_num [bit]
theorem position (u : Int) (lo : 1 ≤ u) (hi : u ≤ p.horizon) :
    ∃ t : Fin p.horizon, tick t = u := by
  have hu := Int.toNat_of_nonneg (show 0 ≤ u-1 by omega)
  refine ⟨⟨(u-1).toNat,by omega⟩,?_⟩
  simp only [tick]; omega

theorem globalMono (d : Input p) (w : Plan p) (hw : (model p).feasible d w)
    (f : F p) (j : Stage f) (t : Int) : w f j (t-1) = true → w f j t = true := by
  intro ht
  by_cases lo : t < d.low f j
  · rw [(hw.1 f j (t-1)).1 (by omega)] at ht
    contradiction
  by_cases hi : d.high f j ≤ t
  · exact (hw.1 f j t).2 hi
  exact (binary _ _).mp (hw.2.2.2.2.2.2 f j t ⟨not_lt.mp lo, (not_le.mp hi).le⟩) ht
theorem advance (d : Input p) (w : Plan p) (hw : (model p).feasible d w)
    (f : F p) (j : Stage f) (s t : Int) (h : s ≤ t) (hs : w f j s = true) :
    w f j t = true := by
  have step (k : Nat) : w f j (s + k) = true := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      apply globalMono d w hw
      simpa [←add_assoc] using ih
  have hk := Int.toNat_of_nonneg (show 0 ≤ t-s by omega)
  have e := step (t-s).toNat
  rwa [show s + ((t-s).toNat:Int) = t from by omega] at e
theorem globalConnection (d : Input p) (ok : (model p).accepts d) (w : Plan p)
    (hw : (model p).feasible d w) (f g : F p) (t : Int)
    (conn : d.connection f g = true) (hs : w g 0 t = true) :
    w f (lastStage f) (t - d.turnaround f) = true := by
  have lo : d.low g 0 ≤ t := by
    by_contra h
    rw [(hw.1 g 0 t).1 (not_le.mp h)] at hs
    contradiction
  by_cases hi : t ≤ d.high g 0
  · exact (binary _ _).mp (hw.2.2.2.2.2.1 f g t conn ⟨lo,hi⟩) hs
  · apply advance d w hw f _ (d.high g 0 - d.turnaround f) _ (by omega)
    exact (binary _ _).mp (hw.2.2.2.2.2.1 f g _ conn ⟨(ok.1 g 0).2.1,le_rfl⟩)
      ((hw.1 g 0 _).2 le_rfl)

theorem constraints (d : Input p) (ok : (model p).accepts d) (w : Plan p) :
    (submitted p).feasible (shift d) (encode w) ↔ (model p).feasible d w := by
  dsimp only [submitted,shift,encode]
  constructor
  · rintro ⟨lo,hi,mono,dep,arr,sec,leg,conn⟩
    refine ⟨?_,?_,?_,sec,?_,?_,?_⟩
    · intro f j t
      constructor
      · intro e; simpa using lo f j (t-1) (by omega)
      · intro e; simpa using hi f j (t-1) (by omega)
    · intro k t
      simpa only [change,tick,add_sub_cancel_right,sub_add_cancel,bit] using dep k t
    · intro k t
      simpa only [change,tick,add_sub_cancel_right,sub_add_cancel,bit,lastStage] using arr k t
    · intro f j t ht
      rcases ht with ⟨h1,h2⟩
      rw [binary]
      have e := leg f j (t-1) ⟨by omega,by omega⟩
      simpa only [show t-1+(d.transit f j:Int)+1 = t+d.transit f j by omega,sub_add_cancel] using e
    · intro f g t cn ht
      obtain ⟨s,rfl⟩ := position (p := p) t ((ok.1 g 0).1.trans ht.1) (ht.2.trans (ok.1 g 0).2.2)
      rw [binary]
      simpa only [tick,show (s.val:Int)-d.turnaround f+1 = (s.val:Int)+1-d.turnaround f by omega]
        using conn f g s cn
    · intro f j t ht
      obtain ⟨s,rfl⟩ := position (p := p) t ((ok.1 f j).1.trans ht.1) (ht.2.trans (ok.1 f j).2.2)
      rw [binary]
      simpa only [tick,add_sub_cancel_right,sub_add_cancel] using mono f j s
  · intro hw
    refine ⟨fun f j t h => (hw.1 f j (t+1)).1 (by omega),fun f j t h =>
      (hw.1 f j (t+1)).2 (by omega),?_,?_,?_,hw.2.2.2.1,?_,?_⟩
    · intro f j t
      simpa only [sub_add_cancel,add_sub_cancel_right] using globalMono d w hw f j ((t.val:Int)+1)
    · intro k t
      simpa only [change,tick,add_sub_cancel_right,sub_add_cancel,bit] using hw.2.1 k t
    · intro k t
      simpa only [change,tick,add_sub_cancel_right,sub_add_cancel,bit,lastStage] using hw.2.2.1 k t
    · rintro f j t ⟨h1,h2⟩
      have e := (binary _ _).mp (hw.2.2.2.2.1 f j (t+1) ⟨by omega,by omega⟩)
      simpa only [show t+(d.transit f j:Int)+1 = t+1+d.transit f j by omega] using e
    · intro f g t cn
      rw [show (t.val:Int)-d.turnaround f+1 = (t.val:Int)+1-d.turnaround f by omega]
      exact globalConnection d ok w hw f g _ cn

theorem fullChange (d : Input p) (ok : (model p).accepts d) (w : Plan p)
    (hw : (model p).feasible d w) (f : F p) (j : Stage f) :
    (∑ t : Fin p.horizon, change w f j (tick t)) = 1 := by
  let g := fun (n : Nat) => bit (w f j n)
  have e (t : Fin p.horizon) : change w f j (tick t) = g (t.val+1) - g t.val := by
    simp [change,tick,g]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun n => g (n+1)-g n), Finset.sum_range_sub]
  have lo := (hw.1 f j 0).1 (show (0:Int) < d.low f j from (ok.1 f j).1)
  have hi := (hw.1 f j p.horizon).2 (ok.1 f j).2.2
  simp [g,bit,lo,hi]

theorem shiftedTime (d : Input p) (ok : (model p).accepts d) (w : Plan p)
    (hw : (model p).feasible d w) (f : F p) (j : Stage f) :
    (∑ t : Fin p.horizon, if d.low f j - 1 ≤ t.val ∧ (t.val:Int) ≤ d.high f j - 1 then
      (t.val:Int) * (bit (w f j ((t.val:Int)+1)) - bit (w f j ((t.val:Int)-1+1))) else 0) =
        timeAt w f j - 1 := by
  unfold timeAt
  conv_rhs => rw [← fullChange d ok w hw f j, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have e : (t.val:Int)-1+1 = t.val := by omega
  split
  · simp only [change,tick,add_sub_cancel_right,e]; ring
  · rename_i h
    by_cases lo : (t.val:Int)+1 < d.low f j
    · simp only [change,tick,add_sub_cancel_right,(hw.1 f j _).1 lo,
        (hw.1 f j t.val).1 (by omega), sub_self, mul_zero]
    · simp only [change,tick,add_sub_cancel_right,(hw.1 f j ((t.val:Int)+1)).2 (by omega),
        (hw.1 f j t.val).2 (by omega), sub_self, mul_zero]

theorem cost (d : Input p) (ok : (model p).accepts d) (w : Plan p)
    (hw : (model p).feasible d w) : (submitted p).value (shift d) (encode w) = (model p).value d w := by
  dsimp only [submitted,shift,encode,model]
  apply Finset.sum_congr rfl
  intro f _
  have h := shiftedTime d ok w hw f
  unfold bit at h
  simp only [h,lastStage,show ∀ a b : Int, a - 1 - (b - 1) = a - b from by intros; omega]

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => (submitted p).Raw (shift d)
  accepts := fun d => (submitted p).accepts (shift d)
  feasible := fun d r => (submitted p).feasible (shift d) r
  observe := fun d r => decode ((submitted p).observe (shift d) r)
  value := fun d r => (submitted p).value (shift d) r
  sense := (submitted p).sense

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨encode x,(constraints d ok x).mpr hx,unroll x,cost d ok x hx⟩
  · intro d ok x hx
    have h : (model p).feasible d (decode x) := by
      apply (constraints d ok _).mp
      rw [reroll]
      exact hx
    refine ⟨decode x,h,rfl,?_⟩
    have e := cost d ok (decode x) h
    rw [reroll] at e
    exact e.symm

-- Original direct comparison without conversion applies capacities at the
-- wrong physical ticks and even discards the final tick.
abbrev sample : Parameter := ⟨1,2,0,1,fun _ => 0⟩
def sampleD : Input sample := ⟨fun _ => 0,fun _ => 1,fun _ i => Fin.elim0 i,
  fun _ _ => false, fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,
  fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1⟩
def sampleW : Plan sample := fun _ _ t => decide (1 ≤ t)
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model sample) (b := submitted sample) sampleD sampleW ?_ ?_ ?_ (h sample)
  · norm_num [model,sampleD,sample,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [submitted,sampleD,sample,sampleW]
    norm_num [sample,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    all_goals intros
    all_goals omega
  · rintro ⟨y,hy,hp,_⟩
    change y = sampleW at hp
    subst y
    dsimp only [model] at hy
    have row := hy.2.1 0 0
    norm_num [sampleW,sampleD,sample,change,tick,bit,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero] at row
end
end FlightTicks
#print axioms FlightTicks.invert
#print axioms FlightTicks.unroll
#print axioms FlightTicks.reroll
#print axioms FlightTicks.position
#print axioms FlightTicks.globalMono
#print axioms FlightTicks.advance
#print axioms FlightTicks.globalConnection
#print axioms FlightTicks.constraints
#print axioms FlightTicks.fullChange
#print axioms FlightTicks.shiftedTime
#print axioms FlightTicks.cost
#print axioms FlightTicks.operational
#print axioms FlightTicks.separation
