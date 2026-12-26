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
open scoped BigOperators
variable {p : GParam}
set_option maxHeartbeats 9000000
def mask (d : GInput p) (x : GPlan p) : GPlan p :=
  {x with connectionTime := fun i j k => if d.link i j then x.connectionTime i j k else 0}
def realSites (d : GInput p) : Prop := ∀ c, d.depot c = true
def enough (d : GInput p) : Prop :=
  ∀ c i, d.mayStart c i = false → ∀ k l, d.upperSoc*d.battery l ≤ d.battery k - d.fromEnergy i c k + d.bigM
def business (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ realSites d ∧ enough d}
def effective (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := mask}
theorem bb (z : Bool) : (if z then (1:ℝ) else 0) = bit z := rfl
theorem nn (z : Bool) : 0 ≤ bit z := by cases z <;> norm_num [bit]
theorem zero (z : Bool) : bit z = 0 ↔ z = false := by cases z <;> norm_num [bit]
theorem enter (x : GPlan p) (i : Trip p) (k : Bus p) :
    (∑ j, bit (x.follow j i k)) + (∑ c,bit (x.first c i k)) = inbound x i k := add_comm _ _
theorem leave (x : GPlan p) (i : Trip p) (k : Bus p) :
    (∑ j, bit (x.follow i j k)) + (∑ c,bit (x.last i c k)) = outbound x i k := add_comm _ _
theorem init (d : GInput p) (x : GPlan p) (i : Trip p) :
    d.upperSoc * (∑ k,d.battery k * inbound x i k) = ∑ k,d.upperSoc * d.battery k * inbound x i k := by
  simp only [Finset.mul_sum,mul_assoc]
theorem home (x : GPlan p) (i : Trip p) (c : Site p) (h : (∑ k, outbound x i k) = 1) :
    (∑ k,bit (x.last i c k)) ≤ bit (x.charging i c) ↔ (∀ k,bit (x.last i c k) ≤ bit (x.charging i c)) := by
  constructor
  · intro a k
    exact (Finset.single_le_sum (fun l _ => nn (x.last i c l)) (Finset.mem_univ k)).trans a
  · intro a
    cases e : x.charging i c
    · simpa [bit,e] using (Finset.sum_le_sum (s := Finset.univ) (fun k _ => a k))
    · change (∑ k,bit (x.last i c k)) ≤ 1
      rw [← h]
      apply Finset.sum_le_sum
      intro k _
      exact (Finset.single_le_sum (fun t _ => nn (x.last i t k)) (Finset.mem_univ c)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => nn (x.follow i j k))))
theorem bound (a u v : ℝ) (b : Bool) :
    a ≤ min u v * bit b ↔ a ≤ u*bit b ∧ a ≤ v*bit b := by
  cases b <;> simp [bit,le_min_iff]
theorem leg (d : GInput p) (x : GPlan p) (i j : Trip p) (k : Bus p)
    (hr : x.follow i j k = true → d.link i j = true) :
    connection d (mask d x) i j k ↔
    ((d.link i j = true → 0 ≤ x.connectionTime i j k ∧ x.connectionTime i j k ≤ d.bigM*bit (x.follow i j k)) ∧
    (d.link i j = true → d.beginTrip i+d.duration i-d.beginTrip j + x.connectionTime i j k +
       (∑ c, (energy x i c / d.chargeRate k + d.setup*bit (x.charging i c))) ≤ d.bigM*(1-bit (x.follow i j k))) ∧
    (d.link i j = true → x.connectionTime i j k ≥
      (∑ c, (x.wait i c + (d.toSite i c + d.fromSite j c)*bit (x.charging i c))) -
       d.direct i j*((∑ c, bit (x.charging i c))-1)+d.bigM*(bit (x.follow i j k)-1)) ∧
    (d.link i j = true → x.soc i - d.tripEnergy i k - x.soc j +
      (∑ c, (energy x i c - (d.toEnergy i c k + d.fromEnergy j c k)*bit (x.charging i c))) -
      d.directEnergy i j k*(1-(∑ c, bit (x.charging i c))) ≥ d.bigM*(bit (x.follow i j k)-1))) := by
  by_cases e : d.link i j = true
  · simp only [connection,mask,e,if_true,true_implies,energy,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum]
    rw [and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr ?_ (and_congr ?_ ?_)
    all_goals constructor <;> intro h <;> linarith only [h]
  · have z := Bool.eq_false_iff.mpr (mt hr e)
    simp [connection,mask,e,z,bit]
theorem fixed (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) : mask d x = x := by
  have a : (mask d x).connectionTime = x.connectionTime := by
    funext i j k
    dsimp only [mask]
    split
    · rfl
    · next e =>
      have z := Bool.eq_false_iff.mpr (fun hx => e ((h.1.2.2.1 i j k hx).1))
      have b := (h.2.1 i j k).2.1
      simp [z,bit] at b
      exact le_antisymm (h.2.1 i j k).1 b
  simp only [mask] at a ⊢
  rw [a]
theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d (mask d x) = (submitted p).value d x := by
  dsimp only [gold,model,objective,mask,submitted]
  simp only [bb,leave,Finset.sum_add_distrib,add_assoc]
  have h : (∑ i, ∑ k, ∑ c, d.busCost k * bit (x.first c i k)) =
      (∑ c, ∑ i, ∑ k,d.busCost k * bit (x.first c i k)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c i => ∑ k,d.busCost k*bit (x.first c i k))]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [h]
  rfl
theorem same (d : GInput p) (sites : realSites d) (big : enough d) (x : GPlan p) :
    (submitted p).feasible d x ↔ (gold p).feasible d (mask d x) := by
  dsimp only [submitted]
  simp only [bb,enter,leave,init,bound,zero]
  constructor
  · rintro ⟨arc,first,last,cov,flow,bal,tb,tm,tr,so,res,ret,ev,dep,cha,cap,day,vol,start,
        single,q,hour,late,opn,number,con,before,span⟩
    refine ⟨⟨?_,?_,arc,cov,flow,fun k c => bal c k⟩,?_,?_,single,fun i n => (q i n).2,?_,?_⟩
    · rintro c i k (f|f)
      · exact ⟨sites c,(first i c k f).2⟩
      · exact ⟨sites c,(last i c k f).2⟩
    · exact fun c i k => ⟨fun h => (first i c k h).1,fun h => (last i c k h).1⟩
    · exact fun i j k => (leg d x i j k (fun e => (arc i j k e).1)).mpr
        ⟨tb i j k,tm i j k,tr i j k,ev i j k⟩
    · intro i
      refine ⟨(so i).1,(so i).2,fun k => ⟨?_,?_,fun c =>
        ⟨fun _ => ⟨?_,(home x i c (cov i).2).mp (cha i c) k⟩,cap i c k,day i c k⟩⟩⟩
      · have a := res i k
        rw [flow i k] at a
        exact a
      · have a := ret i k
        dsimp only [mask,energy]
        rw [Finset.sum_sub_distrib] at a
        linarith only [a]
      · by_cases e : d.mayStart c i = true
        · exact dep i c k e
        have z := Bool.eq_false_iff.mpr (fun f => e (first i c k f).1)
        dsimp only [mask]
        simp only [z,bit,Bool.false_eq_true,if_false,sub_zero,mul_one]
        refine (so i).2.trans ?_
        have a : (∑ l,d.upperSoc*d.battery l*inbound x i l) ≤
            ∑ l, (d.battery k - d.fromEnergy i c k + d.bigM)*inbound x i l :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (big c i (Bool.eq_false_iff.mpr e) k l)
            (add_nonneg (Finset.sum_nonneg (fun t _ => nn (x.first t i l)))
              (Finset.sum_nonneg (fun j _ => nn (x.follow j i l))))
        rwa [← Finset.mul_sum,(cov i).1,mul_one] at a
    · intro i c
      refine ⟨(hour i c).1.1,(hour i c).1.2,(vol i c).2,start i c,?_,?_,
        fun n => ⟨(q i n).1 c,late i n c,before i n c,fun k m => span i c k n m⟩⟩
      · simpa only [mask,chargingTime,ready,mul_comm] using (hour i c).2.1
      · simpa only [mask,chargingTime,ready,mul_comm] using (hour i c).2.2
    · exact fun c => ⟨opn c,(number c).1,(number c).2,con c⟩
  · rintro ⟨⟨a,b,arc,cov,flow,bal⟩,ln,so,sg,q,st,fac⟩
    have path i j k := (leg d x i j k (fun e => (arc i j k e).1)).mp (ln i j k)
    refine ⟨arc,fun i c k h => ⟨(b c i k).1 h,(a c i k (.inl h)).2⟩,
      fun i c k h => ⟨(b c i k).2 h,(a c i k (.inr h)).2⟩,cov,flow,fun c k => bal k c,
      fun i j k => (path i j k).1,fun i j k => (path i j k).2.1,fun i j k => (path i j k).2.2.1,
      fun i => ⟨(so i).1,(so i).2.1⟩,?_,?_,fun i j k => (path i j k).2.2.2,
      fun i c k _ => ((((so i).2.2 k).2.2 c).1 (sites c)).1,
      fun i c => (home x i c (cov i).2).mpr (fun k => ((((so i).2.2 k).2.2 c).1 (sites c)).2),
      fun i c k => (((so i).2.2 k).2.2 c).2.1,fun i c k => (((so i).2.2 k).2.2 c).2.2,
      fun i c => ⟨Finset.sum_nonneg (fun n _ => ((st i c).2.2.2.2.2.2 n).1),(st i c).2.2.1⟩,
      fun i c => (st i c).2.2.2.1,sg,fun i n => ⟨fun c => ((st i c).2.2.2.2.2.2 n).1,q i n⟩,?_,
      fun i n c => ((st i c).2.2.2.2.2.2 n).2.1,fun c => (fac c).1,
      fun c => ⟨(fac c).2.1,(fac c).2.2.1⟩,fun c => (fac c).2.2.2,
      fun i n c => ((st i c).2.2.2.2.2.2 n).2.2.1,
      fun i c k n m => ((st i c).2.2.2.2.2.2 n).2.2.2 k m⟩
    · intro i k
      have h := ((so i).2.2 k).1
      rw [← flow i k] at h
      exact h
    · intro i k
      have h := ((so i).2.2 k).2.1
      dsimp only [mask,energy] at h
      rw [Finset.sum_sub_distrib]
      linarith only [h]
    · intro i c
      refine ⟨⟨(st i c).1,(st i c).2.1⟩,?_,?_⟩
      · simpa only [mask,chargingTime,ready,mul_comm] using (st i c).2.2.2.2.1
      · simpa only [mask,chargingTime,ready,mul_comm] using (st i c).2.2.2.2.2.1
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (business p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have m := fixed d x h
    refine ⟨x,(same d hd.2.1 hd.2.2 x).mpr ?_,m,?_⟩
    · rw [m];exact h
    · have e := cost d x
      rw [m] at e
      exact e.symm
  · intro d hd x h
    exact ⟨mask d x,(same d hd.2.1 hd.2.2 x).mp h,rfl,cost d x⟩

-- Independently checkable energy envelope: maximum battery C and an upper
-- bound E on energy in excess of the battery for an unavailable departure.
def electricRange (d : GInput p) :=
  d.upperSoc ≤ 1 ∧ ∃ C E : ℝ, C + E ≤ d.bigM ∧
    (∀ k, 0 ≤ d.battery k ∧ d.battery k ≤ C) ∧
    ∀ c i k, d.mayStart c i = false → d.fromEnergy i c k ≤ d.battery k + E
theorem enoughFromCapacity (d : GInput p) (h : electricRange d) : enough d := by
  obtain ⟨h,C,E,m,b,e⟩ := h
  intro c i a k l
  have r := mul_le_of_le_one_left (b l).1 h
  linarith only [r,(b l).2,e c i k a,m]
def fleetRange (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ realSites d ∧ electricRange d}
theorem fleetEquivalent (p : GParam) : PlanGraph.Equivalent (fleetRange p) (effective p) := by
  refine ⟨rfl,?_⟩
  intro d hd
  exact (fullClaim p).2 d ⟨hd.1,hd.2.1,enoughFromCapacity d hd.2.2⟩

-- The statement says "for each depot-to-service connection". If L contains
-- precisely the allowed departure pairs, no additional relaxation is necessary.
def permittedCharge (d : GInput p) (x : GPlan p) (i : Trip p) : Prop :=
  0 ≤ x.soc i ∧ x.soc i ≤ (∑ k, d.upperSoc*d.battery k*inbound x i k) ∧
  ∀ k, let travel := ∑ c, d.toEnergy i c k * bit (x.charging i c)
       d.lowerSoc*d.battery k*outbound x i k ≤ x.soc i-d.tripEnergy i k-travel ∧
       d.bigM*((∑ c, bit (x.last i c k))-1) ≤ x.soc i-d.upperSoc*d.battery k-d.tripEnergy i k +
         (∑ c, energy x i c)-travel ∧
       ∀ c, (d.depot c = true → (d.mayStart c i = true → x.soc i ≤ d.battery k - d.fromEnergy i c k + d.bigM*(1-bit (x.first c i k))) ∧
         bit (x.last i c k) ≤ bit (x.charging i c)) ∧
         x.soc i-d.tripEnergy i k-d.toEnergy i c k + energy x i c ≤
           d.battery k + d.bigM*(2-inbound x i k-bit (x.charging i c)) ∧
         chargingTime d x i c + energy x i c / d.chargeRate k ≤ 1440 + d.bigM*(1-inbound x i k)
def permitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ realSites d, feasible := fun d x => network d x ∧ (∀ i j k, connection d x i j k) ∧ (∀ i, permittedCharge d x i) ∧ stationOk d x}
theorem permittedFixed (d : GInput p) (x : GPlan p) (h : (permitted p).feasible d x) : mask d x = x := by
  have a : (mask d x).connectionTime = x.connectionTime := by
    funext i j k
    dsimp only [mask]
    split
    · rfl
    · next e =>
      have z := Bool.eq_false_iff.mpr (fun hx => e ((h.1.2.2.1 i j k hx).1))
      have b := (h.2.1 i j k).2.1
      simp [z,bit] at b
      exact le_antisymm (h.2.1 i j k).1 b
  simp only [mask] at a ⊢
  rw [a]
theorem permittedSame (d : GInput p) (sites : realSites d) (x : GPlan p) :
    (submitted p).feasible d x ↔ (permitted p).feasible d (mask d x) := by
  dsimp only [submitted]
  simp only [bb,enter,leave,init,bound,zero]
  constructor
  · rintro ⟨arc,first,last,cov,flow,bal,tb,tm,tr,so,res,ret,ev,dep,cha,cap,day,vol,start,
        single,q,hour,late,opn,number,con,before,span⟩
    refine ⟨⟨?_,?_,arc,cov,flow,fun k c => bal c k⟩,?_,?_,single,fun i n => (q i n).2,?_,?_⟩
    · rintro c i k (f|f)
      · exact ⟨sites c,(first i c k f).2⟩
      · exact ⟨sites c,(last i c k f).2⟩
    · exact fun c i k => ⟨fun h => (first i c k h).1,fun h => (last i c k h).1⟩
    · exact fun i j k => (leg d x i j k (fun e => (arc i j k e).1)).mpr
        ⟨tb i j k,tm i j k,tr i j k,ev i j k⟩
    · intro i
      refine ⟨(so i).1,(so i).2,fun k => ⟨?_,?_,fun c =>
        ⟨fun _ => ⟨dep i c k,(home x i c (cov i).2).mp (cha i c) k⟩,cap i c k,day i c k⟩⟩⟩
      · have a := res i k
        rw [flow i k] at a
        exact a
      · have a := ret i k
        dsimp only [mask,energy]
        rw [Finset.sum_sub_distrib] at a
        linarith only [a]
    · intro i c
      refine ⟨(hour i c).1.1,(hour i c).1.2,(vol i c).2,start i c,?_,?_,
        fun n => ⟨(q i n).1 c,late i n c,before i n c,fun k m => span i c k n m⟩⟩
      · simpa only [mask,chargingTime,ready,mul_comm] using (hour i c).2.1
      · simpa only [mask,chargingTime,ready,mul_comm] using (hour i c).2.2
    · exact fun c => ⟨opn c,(number c).1,(number c).2,con c⟩
  · rintro ⟨⟨a,b,arc,cov,flow,bal⟩,ln,so,sg,q,st,fac⟩
    have path i j k := (leg d x i j k (fun e => (arc i j k e).1)).mp (ln i j k)
    refine ⟨arc,fun i c k h => ⟨(b c i k).1 h,(a c i k (.inl h)).2⟩,
      fun i c k h => ⟨(b c i k).2 h,(a c i k (.inr h)).2⟩,cov,flow,fun c k => bal k c,
      fun i j k => (path i j k).1,fun i j k => (path i j k).2.1,fun i j k => (path i j k).2.2.1,
      fun i => ⟨(so i).1,(so i).2.1⟩,?_,?_,fun i j k => (path i j k).2.2.2,
      fun i c k => ((((so i).2.2 k).2.2 c).1 (sites c)).1,
      fun i c => (home x i c (cov i).2).mpr (fun k => ((((so i).2.2 k).2.2 c).1 (sites c)).2),
      fun i c k => (((so i).2.2 k).2.2 c).2.1,fun i c k => (((so i).2.2 k).2.2 c).2.2,
      fun i c => ⟨Finset.sum_nonneg (fun n _ => ((st i c).2.2.2.2.2.2 n).1),(st i c).2.2.1⟩,
      fun i c => (st i c).2.2.2.1,sg,fun i n => ⟨fun c => ((st i c).2.2.2.2.2.2 n).1,q i n⟩,?_,
      fun i n c => ((st i c).2.2.2.2.2.2 n).2.1,fun c => (fac c).1,
      fun c => ⟨(fac c).2.1,(fac c).2.2.1⟩,fun c => (fac c).2.2.2,
      fun i n c => ((st i c).2.2.2.2.2.2 n).2.2.1,
      fun i c k n m => ((st i c).2.2.2.2.2.2 n).2.2.2 k m⟩
    · intro i k
      have h := ((so i).2.2 k).1
      rw [← flow i k] at h
      exact h
    · intro i k
      have h := ((so i).2.2 k).2.1
      dsimp only [mask,energy] at h
      rw [Finset.sum_sub_distrib]
      linarith only [h]
    · intro i c
      refine ⟨⟨(st i c).1,(st i c).2.1⟩,?_,?_⟩
      · simpa only [mask,chargingTime,ready,mul_comm] using (st i c).2.2.2.2.1
      · simpa only [mask,chargingTime,ready,mul_comm] using (st i c).2.2.2.2.2.1
theorem permittedClaim (p : GParam) : PlanGraph.Equivalent (permitted p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have m := permittedFixed d x h
    refine ⟨x,(permittedSame d hd.2 x).mpr ?_,m,?_⟩
    · rw [m];exact h
    · have e := cost d x
      rw [m] at e
      exact e.symm
  · intro d hd x h
    exact ⟨mask d x,(permittedSame d hd.2 x).mp h,rfl,cost d x⟩
end
#print axioms enoughFromCapacity
#print axioms fleetEquivalent
#print axioms permittedClaim
#print axioms home
#print axioms leg
#print axioms fixed
#print axioms cost
#print axioms same
#print axioms fullClaim




#check fullClaim

#check enoughFromCapacity
#check fleetEquivalent
#check permittedClaim
#check home
#check leg
#check fixed
#check cost
#check same
#check fullClaim
