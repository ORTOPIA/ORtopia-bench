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
open WholeReference
namespace Storage13
abbrev p : GParam := ⟨1,1,1⟩
def data : GInput p where
  period := fun _ => 0
  parent := fun _ => none
  probability := fun _ => 1
  delta := 1
  aheadPrice := fun _ => 1
  realtimePrice := fun _ => 1
  wind := fun _ => 0
  startup := 0
  shutdown := 0
  chargeCost := 0
  dischargeCost := 0
  minUp := 1
  minDown := 1
  minOutput := 1
  maxOutput := 1
  runningRamp := 1
  switchingRamp := 0
  chargeEfficiency := 1
  dischargeEfficiency := 1
  maxCharge := 1
  maxDischarge := 1
  minStorage := -1
  maxStorage := 1
  terminalStorage := none
  initialOn := false
  initialOutput := 0
  powerBreak := fun i => if i.val = 0 then 0 else 1
  costBreak := fun _ => 0

def plan (q : ℝ) : GPlan p :=
  ⟨fun _ => 0, fun _ => q, fun _ => false, fun _ => false, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => q, fun _ => -q⟩

theorem admitted : (gold p).accepts data := by
  refine ⟨Nat.zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_,
      fun _ => ⟨iff_of_true rfl rfl, zero_le_one⟩, fun _ _ h => (by cases h), ?_,
      fun i hi => False.elim (hi (fun _ h => by cases h))⟩
  · intro m
    rw [show m = (0 : Fin 1) from Subsingleton.elim ..]
    exact zero_lt_one
  · simp [data,p,WholeReference.N,Fin.sum_univ_one]

theorem sell : (gold p).feasible data (plan 1) := by
  refine ⟨fun _ => le_rfl, fun i => ?_⟩
  refine ⟨fun k _ _ => ?_, fun k _ _ => ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨(0 : Fin 1), (0 : ℝ),le_rfl,zero_le_one,?_,?_⟩,
      zero_le_one, le_rfl, zero_le_one, zero_le_one, le_rfl,le_rfl,?_,
      (fun _ h => by cases h),le_rfl,le_rfl⟩
  · change (0 : ℝ)-0 ≤ 0; norm_num
  · change (0 : ℝ)-0 ≤ 1-0; norm_num
  · change (0 : ℝ)-0 ≤ 0; norm_num
  · change (0 : ℝ) ≤ 1-0; norm_num
  · change (1 : ℝ)*0 ≤ 0; norm_num
  · change (0 : ℝ) ≤ 1*0; norm_num
  · change (0 : ℝ)-0 ≤ 1*(1*0+0*(1-0)); norm_num
  · change (0 : ℝ)-0 ≤ 1*(1*0+0*(1-0)); norm_num
  · change -(1 : ℝ) = 0+1*(1*0-1/1); norm_num
  · change (0 : ℝ)+1 = 0+0-0+1; norm_num
  · change (0 : ℝ) = (1-0)*0+0*1; norm_num
  · change (0 : ℝ) = (1-0)*0+0*0; norm_num
  · change -(1 : ℝ) ≤ 1; norm_num

theorem cancel : (submitted p).feasible data (plan 0) := by
  simp only [submitted]
  norm_num [p,data,plan,Option.elim,Fin.forall_fin_succ,Fin.exists_fin_succ]

private theorem goldPay (x : GPlan p) : (gold p).value data x =
    x.ahead 0 + (x.realtime 0 - x.fuelCost 0) := by
  simp [gold,model,p,data,N,T,Fin.sum_univ_one]
private theorem subPay (x : GPlan p) : (submitted p).value data x =
    x.ahead 0 + (x.realtime 0 - x.fuelCost 0) := by
  simp [submitted,p,data,Fin.sum_univ_one]

theorem ceiling (x : GPlan p) (h : (gold p).feasible data x) : (gold p).value data x ≤ 1 := by
  rw [goldPay]
  have row := h.2 0
  have ramp := row.2.2.2.2.2.2.2.1
  change x.output 0 - 0 ≤ 1*(1*0+0*(1-0)) at ramp
  have bal := row.2.2.2.2.2.2.2.2.2.2.1
  change x.ahead 0 + x.realtime 0 = x.output 0 + 0 - x.charge 0 + x.discharge 0 at bal
  have charge : 0 ≤ x.charge 0 := row.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cap : x.discharge 0 ≤ 1 := row.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fuel : 0 ≤ x.fuelCost 0 := row.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  linarith only [ramp,bal,charge,cap,fuel]

theorem ceilingSub (x : GPlan p) (h : (submitted p).feasible data x) : (submitted p).value data x ≤ 0 := by
  rw [subPay]
  have ramp := h.2.2.2.2.2.1 0
  have bal := h.2.2.2.2.2.2.2.2.2.2.1 0
  have store := (h.2.2.2.2.2.2.2.2.1 0).1
  have nn := (h.1.2 0).2.2.2.2
  norm_num [data,Option.elim] at ramp bal store nn
  linarith only [ramp,bal,store,nn.1,nn.2]
end Storage13
open Storage13
theorem effective :
    (gold p).accepts data ∧ data.minStorage < 0 ∧
    (gold p).sense = .max ∧ (submitted p).sense = .max ∧
    (∃ x, (gold p).feasible data x ∧ (gold p).value data x = 1) ∧
    (∀ x, (gold p).feasible data x → (gold p).value data x ≤ 1) ∧
    (∃ x, (submitted p).feasible data x ∧ (submitted p).value data x = 0) ∧
    (∀ x, (submitted p).feasible data x → (submitted p).value data x ≤ 0) := by
  refine ⟨admitted,by norm_num [data],rfl,rfl,⟨plan 1,sell,?_⟩,ceiling,⟨plan 0,cancel,?_⟩,ceilingSub⟩
  · rw [goldPay]; norm_num [plan]
  · rw [subPay]; norm_num [plan]
open WholeReference
namespace CommonStorage
variable {p : GParam}
def up1 (d : GInput p) (j : N p) : N p := (d.parent j).elim j (fun i => i)
def climb (d : GInput p) (j : N p) (n : ℕ) : N p :=
  Nat.rec (motive := fun _ => N p) j (fun _ r => up1 d r) n

theorem climbSucc (d : GInput p) (j : N p) (n : ℕ) :
    climb d j (n+1) = climb d (up1 d j) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (up1 d) ih

theorem chain (d : GInput p) (hd : (gold p).accepts d)
    {R : N p → N p → Prop} (i j : N p)
    (hl : (d.period i).val ≤ (d.period j).val)
    (he : climb d j ((d.period j).val - (d.period i).val) = i)
    (self : ∀ a, R a a) (step : ∀ u a b, R u a → d.parent b = some a → R u b) : R i j := by
  have grow (a b : N p) (h : d.parent b = some a) : (d.period b).val = (d.period a).val + 1 :=
    hd.2.2.2.2.2.2.1 a b h
  generalize eq : (d.period j).val - (d.period i).val = n at he
  induction n generalizing j with
  | zero =>
    have h : j = i := he
    exact h.symm ▸ self i
  | succ n ih =>
    cases h : d.parent j with
    | none =>
      have q := (hd.2.2.2.2.2.1 j).1.mp h
      omega
    | some a =>
      have q := grow a j h
      rw [climbSucc,show up1 d j = a by simp [up1,h,Option.elim]] at he
      exact step _ _ _ (ih a (by omega) (by omega) he) h

def Bit (a : Bool) : ℝ := if a then 1 else 0
theorem numBit (a : Bool) : (((if a then 1 else 0) : ℕ) : ℝ) = Bit a := by
  cases a <;> norm_num [Bit]
theorem prevBit (i : Option (N p)) (b : Bool) (x : N p → Bool) :
    i.elim (Bit b) (fun j => Bit (x j)) = Bit (i.elim b x) := by
  cases i <;> rfl

theorem turn (a b c : Bool) (h : Bit b - Bit a ≤ Bit c ∧ Bit c ≤ Bit b ∧ Bit c ≤ 1-Bit a) :
    ((Bit c = 0) ∨ Bit b - Bit a = Bit c) ∧
    ((Bit a - Bit b + Bit c = 0) ∨ Bit c = 0) := by
  cases a <;> cases b <;> cases c <;> norm_num [Bit] at h ⊢
theorem positive (a : Bool) : 0 ≤ Bit a := by cases a <;> norm_num [Bit]
theorem bounded (a : Bool) : Bit a ≤ 1 := by cases a <;> norm_num [Bit]

theorem profit (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [submitted, gold, model, numBit, prevBit, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg (d.probability i * ·)
    rw [mul_add d.delta, ← mul_assoc d.delta d.chargeCost, ← mul_assoc d.delta d.dischargeCost]
    rw [← sub_add_eq_sub_sub]
    rfl

theorem forward (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d)
    (hs : 0 ≤ d.minStorage) (h : (gold p).feasible d x) : (submitted p).feasible d x := by
  simp only [submitted,numBit,prevBit]
  refine ⟨⟨h.1,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro i
    obtain ⟨tu,td,ia,ib,ic,ol,oh,ra,rb,eq,bal,pw,pr,pc,qc,pd,qd,ps,qs,ter,po,pf⟩ := h.2 i
  · exact ⟨pr,po,pc,pd,hs.trans ps,pf⟩
  · exact ⟨ia,ib,ic⟩
  · rintro j ⟨hle,ht,he⟩
    have ht' : (d.period j).val < (d.period i).val + d.minUp := by omega
    have ij := tu j (chain d hd i j hle he (fun _ => .self) (fun _ _ _ hr e => .step hr e)) ht'
    have hj := turn ((d.parent i).elim d.initialOn x.online) (x.online i) (x.start i) ⟨ia,ib,ic⟩
    rcases hj.1 with z|z
    · rw [z]; exact positive _
    · rw [← z]; exact ij
  · rintro j ⟨hle,ht,he⟩
    have ht' : (d.period j).val < (d.period i).val + d.minDown := by omega
    have ij := td j (chain d hd i j hle he (fun _ => .self) (fun _ _ _ hr e => .step hr e)) ht'
    have hj := turn ((d.parent i).elim d.initialOn x.online) (x.online i) (x.start i) ⟨ia,ib,ic⟩
    rcases hj.2 with z|z
    · rw [z,sub_zero]; exact bounded _
    · rw [z,add_zero]
      change Bit ((d.parent i).elim d.initialOn x.online) - Bit (x.online i) ≤ 1-Bit (x.online j) at ij
      exact le_sub_comm.mp ij
  · exact ⟨ol,oh⟩
  · exact ra
  · exact rb
  · exact ⟨⟨pc,qc⟩,pd,qd⟩
  · exact ⟨eq,ps,qs⟩
  · rintro w ⟨leaf,et⟩
    exact ter w et (fun j e => leaf ⟨j,e⟩)
  · exact bal
  · obtain ⟨m,a,h0,h1,u,v⟩ := pw
    exact ⟨m,a,⟨h0,h1⟩,u,v⟩
theorem backward (d : GInput p) (x : GPlan p) (hd : (gold p).accepts d)
    (h : (submitted p).feasible d x) : (gold p).feasible d x := by
  simp only [submitted,numBit,prevBit] at h
  obtain ⟨⟨d0,d1⟩,start,up,down,out,ramp1,ramp2,power,energy,term,bal,pw⟩ := h
  refine ⟨d0,fun i => ?_⟩
  obtain ⟨pr,po,pc,pd,ps,pf⟩ := d1 i
  obtain ⟨a,b,c⟩ := start i
  obtain ⟨m,t,⟨lo,hi⟩,hu,hv⟩ := pw i
  refine ⟨?_,?_,a,b,c,(out i).1,(out i).2,ramp1 i,ramp2 i,(energy i).1,bal i,
    ⟨m,t,lo,hi,hu,hv⟩,pr,pc,(power i).1.2,pd,(power i).2.2,
    (energy i).2.1,(energy i).2.2,?_,po,pf⟩
  case refine_3 =>
    intro v eq leaf
    exact term i v ⟨fun ⟨j,w⟩ => leaf j w,eq⟩
  all_goals
    intro j hj ht
    have hrel : (d.period i).val ≤ (d.period j).val ∧ climb d j ((d.period j).val - (d.period i).val) = i := by
      clear ht
      induction hj with
      | self => exact ⟨le_rfl,by rw [Nat.sub_self]; rfl⟩
      | @step m n _ link ih =>
        have step := hd.2.2.2.2.2.2.1 m n link
        have top : up1 d n = m := by simp [up1,link,Option.elim]
        have diff : (d.period n).val - (d.period i).val = (d.period m).val - (d.period i).val + 1 := by omega
        exact ⟨by omega,by rw [diff,climbSucc,top]; exact ih.2⟩
  · have hi := up i j ⟨hrel.1,by omega,hrel.2⟩
    exact le_trans a hi
  · have hi := down i j ⟨hrel.1,by omega,hrel.2⟩
    change Bit ((d.parent i).elim d.initialOn x.online) - Bit (x.online i) ≤ 1 - Bit (x.online j)
    linarith only [hi,positive (x.start i)]
end CommonStorage

theorem commonStorage (p : GParam) (d : GInput p)
    (hd : (gold p).accepts d) (hs : 0 ≤ d.minStorage) :
    ∀ x : GPlan p, ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
      (gold p).observe d x = (submitted p).observe d x ∧ (gold p).value d x = (submitted p).value d x :=
  fun x => ⟨⟨CommonStorage.forward d x hd hs,CommonStorage.backward d x hd⟩,rfl,CommonStorage.profit d x⟩
end
#print axioms effective
#print axioms commonStorage


#check commonStorage

#check effective
#check commonStorage
