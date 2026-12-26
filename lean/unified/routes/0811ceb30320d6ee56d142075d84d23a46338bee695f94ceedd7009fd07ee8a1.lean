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
set_option maxHeartbeats 14000000
variable {p : GParam}
abbrev C (p : GParam) := GPlan p × (Bus p → Trip p → ℝ) ×
   (Bus p → Fin p.trips → Node p → Node p → ℝ) × (Rider p → ℝ)
def post (d : GInput p) (z : C p) (k : Bus p) (i : Trip p) :=
  z.2.1 k i + d.rate * z.1.charge k i / d.battery
def res (d : GInput p) (z : C p) (k : Bus p) (i : Trip p) :=
  d.battery * (d.high-z.2.1 k i) / d.rate - z.1.charge k i
def encode (x : Decision p) : C p :=
  (x.toPlan,x.arrSOC,fun k i => x.load k i.succ,x.order)
def decode (d : GInput p) (z : C p) : Decision p where
  toPlan := z.1
  chargerFlag := fun k i => decide (0 ≤ res d z k i ∧ res d z k i ≤ 1 ∧ z.1.waitTime k i ≤ d.bigM)
  arrSOC := z.2.1
  depSOC := fun k => Fin.cases d.high (fun i => post d z k i.castSucc)
  terminal := fun k => post d z k (Fin.last p.trips)
  load := fun k => Fin.cases (fun _ _ => 0) (z.2.2.1 k)
  order := z.2.2.2
def business (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ 0 < p.trips ∧ 0 ≤ d.seats ∧
    ∀ q : Rider p, ∀ n, d.travel (.inr q) n ≤ d.bigM}
theorem bb (z : Bool) : (if z then (1:ℝ) else 0) = bit z := rfl
theorem nn (z : Bool) : 0 ≤ bit z := by cases z <;> norm_num [bit]
theorem bz (z : Bool) : bit z = 0 ↔ z = false := by cases z <;> norm_num [bit]
theorem flag {r t M : ℝ} (ht : 0 ≤ t) :
    ((0 ≤ r ∧ r ≤ 1 ∧ t ≤ M) ∨ (1 ≤ r ∧ r ≤ M ∧ t = 0)) ↔
    (let a := bit (decide (0 ≤ r ∧ r ≤ 1 ∧ t ≤ M))
     1-a ≤ r ∧ r ≤ a + M*(1-a) ∧ t ≤ a*M) := by
  by_cases h : 0 ≤ r ∧ r ≤ 1 ∧ t ≤ M
  · simp [h,bit,h.1,h.2.1,h.2.2]
  · have e : t = 0 ↔ t ≤ 0 := ⟨fun a => a.le,fun a => le_antisymm a ht⟩
    simp [bit,h]
    exact fun _ _ => e
theorem flagR {r t M : ℝ} {b : Bool} (ht : 0 ≤ t)
    (h : 1-bit b ≤ r ∧ r ≤ bit b + M*(1-bit b) ∧ t ≤ bit b*M) :
    (0 ≤ r ∧ r ≤ 1 ∧ t ≤ M) ∨ (1 ≤ r ∧ r ≤ M ∧ t = 0) := by
  cases b
  · simp [bit] at h
    exact .inr ⟨h.1,h.2.1,le_antisymm h.2.2 ht⟩
  · simp [bit] at h
    exact .inl h
theorem postEq (d : GInput p) (hb : 0 < d.battery) (z : C p) (k i) :
    post d z k i*d.battery = z.2.1 k i*d.battery + d.rate*z.1.charge k i := by
  rw [post,add_mul,div_mul_cancel₀ _ hb.ne']
theorem top (d : GInput p) (hb : 0 < d.battery) (hr : 0 < d.rate) (z : C p) (k i)
    (h : 0 ≤ res d z k i) : post d z k i ≤ d.high := by
  unfold res at h
  have a := (le_div_iff hr).mp (sub_nonneg.mp h)
  apply (mul_le_mul_iff_of_pos_right hb).mp
  rw [postEq d hb]
  linarith only [a]
theorem travelNN (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (k i) :
    0 ≤ duration d x k i := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hd.2.2.2.2.2 u v) (nn _)
theorem loc {a b : Depot p} {z : Bool} : bit z = (if a=b then (1:ℝ) else 0) ↔ (z=true ↔ b=a) := by
  cases z <;> by_cases h : a=b <;> simp [h,bit,eq_comm]
theorem emptyTime (d : GInput p) (x : Decision p) (h : (gold p).feasible d x) (k : Bus p) (q : Rider p) :
    x.time k 0 (.inr q) = 0 := by
  have a := (h.2.2.1 k 0).1
  have b := (a.2.2.2.2.2.1 q).1
  rw [(a.1 rfl).2.2.2.1 q] at b
  simp [bit] at b
  exact le_antisymm b (a.2.2.1 _).1
theorem cost (d : GInput p) (x : Decision p) (z : C p)
    (h : (gold p).feasible d x) (e : x.toPlan = z.1) :
    (gold p).value d x = (submitted p).value d z := by
  dsimp only [gold,model,submitted]
  rw [← e,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_succ]
  have a := (h.2.2.1 k 0).1.1 rfl
  simp only [a.1,a.2.1,a.2.2.2.1,a.2.2.2.2,emptyTime d x h k,duration,
    Finset.mul_sum,mul_assoc,bit,Bool.false_eq_true,if_false,mul_zero,Finset.sum_const_zero,
    sub_zero,abs_zero,zero_add,add_zero]
theorem back (d : GInput p) (hd : (business p).accepts d) (z : C p)
    (h : (submitted p).feasible d z) : (gold p).feasible d (decode d z) := by
  dsimp only [submitted] at h
  simp only [bb,bz,loc,Bool.not_eq_true] at h
  obtain ⟨start,init,none,allow,once,pick,time,join,gap,batt,avail,switch,ban,degree,
    ends,⟨nnord,ord⟩,first,mid,last,empty,load,people⟩ := h
  have high k : post d z k 0 = d.high := by
    simp [post,(start k).2.1,(start k).2.2]
  have first0 : Fin p.trips := ⟨0,hd.2.1⟩
  have highOk k : soc d d.high := by
    have a := avail k 0
    have b := (batt k ⟨0,hd.2.1⟩).1
    change d.low ≤ post d z k 0 at b
    rw [high k] at b
    rw [(start k).2.2] at a
    exact ⟨a.2.2.2.2.1,a.2.2.2.2.2,b,le_rfl⟩
  have socA k i : soc d (z.2.1 k i) := by
    induction i using Fin.cases with
    | zero => rw [(start k).2.2]; exact highOk k
    | succ j =>
      exact ⟨(avail k j.succ).2.2.2.2.1,(avail k j.succ).2.2.2.2.2,
        (batt k j).2.2.1,(batt k j).2.2.2.1⟩
  have socB k i : soc d (post d z k i) := by
    have r : 0 ≤ res d z k i := by
      rcases (switch k i).2 with a|a
      · exact a.1
      · exact zero_le_one.trans a.1
    refine ⟨(avail k i).2.2.1,(avail k i).2.2.2.1,?_,top d hd.1.1 hd.1.2.1 z k i r⟩
    exact (socA k i).2.2.1.trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hd.1.2.1.le (avail k i).1) hd.1.1.le))
  have moves k i (u v : Node p) := nn (z.1.arc k i u v)
  refine ⟨fun q => ⟨nnord q,?_⟩,fun k => socB k (Fin.last p.trips),?_,?_⟩
  · have ex k : (∑ i : Trip p, bit ((decode d z).assignment k i q)) =
        ∑ j : Fin p.trips,bit (z.1.assignment k j.succ q) := by
      rw [Fin.sum_univ_succ]
      simp [decode,((none k).2 q).1,bit]
    simp only [ex]
    exact once q
  · intro k i
    constructor
    · induction i using Fin.cases with
      | zero =>
        have ord0 q r := (ord k ⟨0,hd.2.1⟩ q r)
        have os (q r : Rider p) : z.2.2.2 q - z.2.2.2 r ≤ (p.riders:ℝ)+1 := by
          have n := mul_nonneg (show (0:ℝ) ≤ (p.riders:ℝ)+2 by positivity)
            (nn (z.1.arc k (Fin.succ ⟨0,hd.2.1⟩) (.inr q) (.inr r)))
          linarith only [ord0 q r,n]
        have tm (u : Node p) : z.1.time k 0 u = 0 := by
          cases u with
          | inl a => exact (init k a).2
          | inr q => exact ((none k).2 q).2
        have slack (q : Rider p) (v : Node p) : |-(d.travel (.inr q) v)| ≤ d.bigM := by
          rw [abs_neg,abs_of_nonneg (hd.1.2.2.2.2.2 _ _)]
          exact hd.2.2.2 q v
        simp only [route,decode,Fin.cases_zero,tm,(none k).1,fun q => ((none k).2 q).1,
           fun a => (init k a).1,(start k).2.1,(start k).1,Fin.val_zero,ne_eq,not_true_eq_false,
           false_implies,true_implies,bit,Bool.false_eq_true,if_false,mul_zero,add_zero,zero_add,
           one_mul,mul_one,sub_zero,zero_sub,Finset.sum_const_zero,le_refl,hd.2.2.1,os,slack,
           and_self,true_and,and_true,forall_const]
        simp
        intro a
        split <;> simp [hd.1.2.2.1]
      | succ j =>
        refine ⟨fun e => False.elim ((Nat.succ_ne_zero j.val) e),fun _ => ⟨(allow k j).2.1,(allow k j).1⟩,?_,(ban k j).2,
          fun a => ⟨(time k j a).2,empty k j a⟩,?_,(allow k j).2.2,load k j,people k j,
          fun q r => ⟨ord k j q r,mid k j q r⟩,fun q a => last k j a q⟩
        · intro u
          refine ⟨?_,(ban k j).1 u⟩
          cases u with
          | inl a => exact (time k j a).1
          | inr q => exact (pick k j q).2.1
        · intro q
          obtain ⟨a,b⟩ := degree k j q
          refine ⟨(pick k j q).2.2.1,fun _ => ⟨(pick k j q).1,(pick k j q).2.2.2,a,?_⟩,a.trans b.symm⟩
          exact fun u => ⟨(Finset.single_le_sum (fun v _ => moves k j.succ v (.inr q))
            (Finset.mem_univ u)).trans_eq a,(Finset.single_le_sum
            (fun v _ => moves k j.succ (.inr q) v) (Finset.mem_univ u)).trans_eq b⟩
    · refine ⟨(avail k i).1,(switch k i).1,fun a => ?_,?_,socA k i,?_,?_,?_,
        travelNN d hd.1 z.1 k i,?_,?_⟩
      · rw [mul_comm]; exact (avail k i).2.1 a
      · induction i using Fin.cases with
        | zero => exact highOk k
        | succ j => exact socB k j.castSucc
      · intro e
        have u : i = (⟨0,hd.2.1⟩ : Fin p.trips).succ := Fin.ext e
        subst i
        exact high k
      · intro _
        have r := (flag (switch k i).1).mp (switch k i).2
        rw [mul_comm (d.high-_)]
        exact r
      · induction i using Fin.cases with
        | zero =>
          simp [energy,decode,(none k).1,bit]
        | succ j => exact (batt k j).2.2.2.2.1
      · induction i using Fin.cases with
        | zero => simp [energy,decode,(none k).1,bit,(start k).2.2]
        | succ j =>
          have a := (batt k j).2.2.2.2.2
          rw [mul_comm d.battery,mul_comm d.battery] at a
          exact a
      · intro e
        have r : i = Fin.last p.trips := Fin.ext e
        subst i
        exact postEq d hd.1.1 z k _
  · intro k i j e
    let m : Fin p.trips := ⟨i.val,by omega⟩
    have eq1 : i = m.castSucc := rfl
    have eq2 : j = m.succ := Fin.ext e.symm
    rw [eq1,eq2]
    refine ⟨postEq d hd.1.1 z k m.castSucc,fun a b => ⟨?_,gap k m a b⟩,
      fun a => ⟨(ends k m a).1,(ends k m a).2,fun q => ?_⟩⟩
    · dsimp only [decode]
      rw [add_right_comm (z.1.time k m.castSucc _)]
      exact join k m a b
    · dsimp only [decode]
      rw [← sub_sub,← sub_sub]
      exact first k m a q
theorem forward (d : GInput p) (hd : (business p).accepts d) (x : Decision p)
    (h : (gold p).feasible d x) : (submitted p).feasible d (encode x) := by
  have rt k i := (h.2.2.1 k i).1
  have bt k i := (h.2.2.1 k i).2
  have pair k (i : Fin p.trips) := h.2.2.2 k i.castSucc i.succ rfl
  have initial k := (rt k 0).1 rfl
  have postDep k (i : Fin p.trips) :
      post d (encode x) k i.castSucc = x.depSOC k i.succ := by
    apply mul_right_cancel₀ hd.1.1.ne'
    exact (postEq d hd.1.1 (encode x) k i.castSucc).trans (pair k i).1.symm
  have postOk k (i : Trip p) : soc d (post d (encode x) k i) := by
    induction i using Fin.lastCases with
    | last =>
      have e : post d (encode x) k (Fin.last p.trips) = x.terminal k := by
        apply mul_right_cancel₀ hd.1.1.ne'
        exact (postEq d hd.1.1 (encode x) k _).trans
          ((bt k (Fin.last p.trips)).2.2.2.2.2.2.2.2.2.2 rfl).symm
      rw [e]
      exact h.2.1 k
    | cast j =>
      rw [postDep]
      exact (bt k j.succ).2.2.2.1
  have start k : x.arrSOC k 0 = d.high := by
    have a := postDep k ⟨0,hd.2.1⟩
    change post d (encode x) k 0 = _ at a
    rw [(bt k (⟨0,hd.2.1⟩ : Fin p.trips).succ).2.2.2.2.2.1 rfl] at a
    simpa [post,encode,(initial k).1] using a
  have w0 k : x.waitTime k 0 ≤ d.bigM := by
    let j := (⟨0,hd.2.1⟩ : Fin p.trips).succ
    let a := d.initial k
    have p0 := ((pair k ⟨0,hd.2.1⟩).2.1 a a).1
    change |x.time k 0 (.inl a) + x.charge k 0 + x.waitTime k 0 +
      duration d x.toPlan k j - x.time k j (.inl a)| ≤ d.bigM*(2-bit (x.ends k 0 a)-bit (x.ends k j a)) at p0
    have ea := ((initial k).2.2.1 a).1.mpr rfl
    rw [((initial k).2.2.1 a).2,(initial k).1,ea,
      show bit true = 1 from rfl] at p0
    have p1 := (le_abs_self _).trans p0
    have p2 := ((rt k j).2.2.2.2.1 a).1
    linarith only [p1,p2,travelNN d hd.1 x.toPlan k j]
  dsimp only [submitted,encode]
  simp only [bb,bz,loc,Bool.not_eq_true]
  refine ⟨fun k => ⟨(initial k).2.1,(initial k).1,start k⟩,
    fun k => (initial k).2.2.1,fun k => ⟨(initial k).2.2.2.2,
      fun q => ⟨(initial k).2.2.2.1 q, emptyTime d x h k q⟩⟩,
    ?_,?_,?_,?_,?_,fun k i a b => ((pair k i).2.1 a b).2,?_,?_,?_,
    fun k i => ⟨fun n => ((rt k i.succ).2.2.1 n).2,(rt k i.succ).2.2.2.1⟩,?_,
    fun k i a => ⟨((pair k i).2.2 a).1,((pair k i).2.2 a).2.1⟩,
    ⟨fun q => (h.1 q).1,fun k i q r => ((rt k i.succ).2.2.2.2.2.2.2.2.2.1 q r).1⟩,
    ?_,fun k i q r => ((rt k i.succ).2.2.2.2.2.2.2.2.2.1 q r).2,
    fun k i a q => (rt k i.succ).2.2.2.2.2.2.2.2.2.2 q a,
    fun k i a => ((rt k i.succ).2.2.2.2.1 a).2,
    fun k i => (rt k i.succ).2.2.2.2.2.2.2.1,
    fun k i => (rt k i.succ).2.2.2.2.2.2.2.2.1⟩
  · intro k i
    have a := (rt k i.succ).2.1 (Nat.succ_ne_zero _)
    exact ⟨a.2,a.1,(rt k i.succ).2.2.2.2.2.2.1⟩
  · intro q
    have ex k : (∑ i : Trip p, bit (x.assignment k i q)) =
        ∑ j : Fin p.trips,bit (x.assignment k j.succ q) := by
      rw [Fin.sum_univ_succ]
      simp [(initial k).2.2.2.1 q,bit]
    simpa only [ex] using (h.1 q).2
  · intro k i q
    have a := (rt k i.succ).2.2.2.2.2.1 q
    have b := a.2.1 (Nat.succ_ne_zero _)
    exact ⟨b.1,((rt k i.succ).2.2.1 _).1,a.1,b.2.1⟩
  · intro k i a
    exact ⟨((rt k i.succ).2.2.1 _).1,((rt k i.succ).2.2.2.2.1 a).1⟩
  · intro k i a b
    rw [add_right_comm (x.time k i.castSucc _)]
    exact ((pair k i).2.1 a b).1
  · intro k i
    have a := bt k i.succ
    have b : x.arrSOC k i.succ*d.battery = post d (encode x) k i.castSucc*d.battery-energy d x k i.succ := by
      rw [postDep]
      exact a.2.2.2.2.2.2.2.2.2.1
    rw [mul_comm _ d.battery,mul_comm _ d.battery] at b
    exact ⟨(postOk k i.castSucc).2.2.1,(postOk k i.castSucc).2.2.2,a.2.2.2.2.1.2.2.1,
      a.2.2.2.2.1.2.2.2,a.2.2.2.2.2.2.2.1,b⟩
  · intro k i
    have a := bt k i
    refine ⟨a.1,fun b => ?_,(postOk k i).1,(postOk k i).2.1,a.2.2.2.2.1.1,a.2.2.2.2.1.2.1⟩
    rw [mul_comm]
    exact a.2.2.1 b
  · intro k i
    have a := bt k i
    refine ⟨a.2.1,?_⟩
    by_cases e : i.val = 0
    · have r : i = 0 := Fin.ext e
      subst i
      left
      simp [start k,(initial k).1,w0 k]
    · rw [mul_comm d.battery]
      exact flagR a.2.1 (a.2.2.2.2.2.2.1 e)
  · intro k i q
    have a := (rt k i.succ).2.2.2.2.2.1 q
    have b := (a.2.1 (Nat.succ_ne_zero _)).2.2.1
    exact ⟨b,a.2.2.symm.trans b⟩
  · intro k i a q
    simpa only [← sub_sub] using ((pair k i).2.2 a).2.2 q
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (business p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨encode x,forward d hd x h,rfl,(cost d x (encode x) h rfl).symm⟩
  · intro d hd z h
    have a := back d hd z h
    exact ⟨decode d z,a,rfl,cost d (decode d z) z a rfl⟩

-- A request forces an actual slot and a vehicle in either model. The seat
-- count assumption follows from nonnegative passenger counts and capacity.
theorem witnessSlot (f : Bus p → Fin p.trips → ℝ) (h : ∑ k, ∑ i, f k i = 1) :
    ∃ k : Bus p, ∃ i : Fin p.trips, f k i ≠ 0 := by
  by_contra! he
  simp [he] at h
theorem baseNeeded (d : GInput p) (hd : (gold p).accepts d) (x : Decision p)
    (h : (gold p).feasible d x) (q : Rider p) : (business p).accepts d := by
  have once : (∑ k, ∑ i : Fin p.trips, bit (x.assignment k i.succ q)) = 1 := by
    rw [← (h.1 q).2]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_succ,((h.2.2.1 k 0).1.1 rfl).2.2.2.1 q]
    simp [bit]
  obtain ⟨k,i,_⟩ := witnessSlot _ once
  have a := (h.2.2.1 k 0).1
  refine ⟨hd,lt_of_le_of_lt (Nat.zero_le _) i.isLt,?_,?_⟩
  · exact (Finset.sum_nonneg fun r _ => mul_nonneg (hd.2.2.2.2.1 r) (nn _)).trans
      ((h.2.2.1 k i.succ).1.2.2.2.2.2.2.1)
  · intro r v
    have b := a.1 rfl
    have j : |x.time k 0 v - x.time k 0 (.inr r) - d.travel (.inr r) v| ≤
        d.bigM*(1-bit (x.arc k 0 (.inr r) v)) := by
      cases v with
      | inl c => exact a.2.2.2.2.2.2.2.2.2.2 r c
      | inr t => exact (a.2.2.2.2.2.2.2.2.2.1 r t).2
    have z : x.time k 0 v = 0 := by
      cases v with
      | inl c => exact (b.2.2.1 c).2
      | inr t => exact emptyTime d x h k t
    simp only [z,emptyTime d x h k,b.2.2.2.2,bit,Bool.false_eq_true,if_false,sub_zero,zero_sub,
      abs_neg,abs_of_nonneg (hd.2.2.2.2.2 _ _),mul_one] at j
    exact j

def validClock (d : GInput p) := ∀ q : Rider p, ∀ n, d.travel (.inr q) n ≤ d.bigM
theorem otherNeeded (d : GInput p) (hd : (gold p).accepts d) (z : C p)
    (h : (submitted p).feasible d z) (q : Rider p) (hv : validClock d) : (business p).accepts d := by
  have once := h.2.2.2.2.1 q
  obtain ⟨k,i,_⟩ := witnessSlot _ once
  have cap := (h.2.2.2.1 k i).2.2
  refine ⟨hd,lt_of_le_of_lt (Nat.zero_le _) i.isLt,?_,hv⟩
  exact (Finset.sum_nonneg (fun r _ => mul_nonneg (hd.2.2.2.2.1 r) (nn _))).trans cap
def requests (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ 0 < p.riders ∧ validClock d}
theorem withRequests (p : GParam) : PlanGraph.Equivalent (requests p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have hb := baseNeeded d hd.1 x h ⟨0,hd.2.1⟩
    exact ⟨encode x,forward d hb x h,rfl,(cost d x (encode x) h rfl).symm⟩
  · intro d hd z h
    have hb := otherNeeded d hd.1 z h ⟨0,hd.2.1⟩ hd.2.2
    have a := back d hb z h
    exact ⟨decode d z,a,rfl,cost d (decode d z) z a rfl⟩
end
#print axioms baseNeeded
#print axioms otherNeeded
#print axioms withRequests
#print axioms postEq
#print axioms cost
#print axioms back
#print axioms forward
#print axioms fullClaim




#check fullClaim

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
set_option maxRecDepth 8600
variable {p : GParam}
-- A zero-slot plan can record waiting at the virtual trip. There is no
-- subsequent departure, so canonicalizing this idle wait has no effect.
def idle (d : GInput p) (useBus : Bus p → Bool) : Decision p where
  vehicle := useBus
  dispatch := fun _ _ => false
  ends := fun k _ h => decide (h = d.initial k)
  assignment := fun _ _ _ => false
  arc := fun _ _ _ _ => false
  time := fun _ _ _ => 0
  charge := fun _ _ => 0
  waitTime := fun _ _ => 0
  chargerFlag := fun _ _ => false
  depSOC := fun _ _ => d.high
  arrSOC := fun _ _ => d.high
  terminal := fun _ => d.high
  load := fun _ _ _ _ => 0
  order := fun _ => 0

theorem idleGold (d : GInput p) (ad : (gold p).accepts d) (seats : 0 ≤ d.seats)
    (hh : soc d d.high) (ht : p.trips = 0) (hr : p.riders = 0) (b : Bus p → Bool) :
    (gold p).feasible d (idle d b) := by
  haveI : IsEmpty (Fin p.riders) := ⟨fun i => by have := i.isLt; omega⟩
  have me : 0 ≤ d.bigM := ad.2.2.1
  refine ⟨fun q => isEmptyElim q,fun _ => hh,?_,?_⟩
  · intro k i
    have hi : i.val = 0 := by have := i.isLt; omega
    have hm (h : Depot p) := mul_nonneg me (nn (decide (h = d.initial k)))
    have hc (h : Depot p) := mul_nonneg (nn (d.charger h)) me
    simp [idle,route,electricity,hi,ht,hh,duration,energy,seats,hm,hc,IsEmpty.forall_iff,
      show bit false = 0 by rfl]
  · intro k i j hj
    have := j.isLt
    omega

theorem idleSubmitted (d : GInput p) (ad : (gold p).accepts d)
    (hh : soc d d.high) (ht : p.trips = 0) (hr : p.riders = 0) (b : Bus p → Bool) :
    (submitted p).feasible d (encode (idle d b)) := by
  haveI : IsEmpty (Fin p.trips) := ⟨fun i => by have := i.isLt; omega⟩
  haveI : IsEmpty (Fin p.riders) := ⟨fun i => by have := i.isLt; omega⟩
  have me : 0 ≤ d.bigM := ad.2.2.1
  dsimp only [submitted]
  simp only [IsEmpty.forall_iff,bb,bz,loc,Bool.not_eq_true,encode,idle]
  simp [hh.1,hh.2.1,me]
  exact fun _ _ => mul_nonneg me (nn _)

theorem idleValue (d : GInput p) (ht : p.trips = 0) (z : C p) :
    (submitted p).value d z = ∑ k, d.cost 0 * bit (z.1.vehicle k) := by
  haveI : IsEmpty (Fin p.trips) := ⟨fun i => by have := i.isLt; omega⟩
  dsimp only [submitted]
  simp [bit]

-- Record the complete route when even one trip is available. If not,
-- keep each vehicle selection and canonicalize the unused virtual slot.
def actualView (d : GInput p) (x : Plan p) : Plan p :=
  if 0 < p.trips then x else (idle d x.vehicle).toPlan
theorem wider (d : GInput p) (ad : (gold p).accepts d) (seats : 0 ≤ d.seats)
    (hh : soc d d.high) (hv : validClock d) (w : Plan p) (v : ℝ) :
    (∃ x : Decision p, (gold p).feasible d x ∧ actualView d x.toPlan = w ∧
      (gold p).value d x = v) ↔
    (∃ z : C p, (submitted p).feasible d z ∧ actualView d z.1 = w ∧
      (submitted p).value d z = v) := by
  by_cases ht : 0 < p.trips
  · have hd : (business p).accepts d := ⟨ad,ht,seats,hv⟩
    constructor
    · rintro ⟨x,h,a,b⟩
      exact ⟨encode x,forward d hd x h,a,(cost d x (encode x) h rfl).symm.trans b⟩
    · rintro ⟨z,h,a,b⟩
      have h' := back d hd z h
      exact ⟨decode d z,h',a,(cost d (decode d z) z h' rfl).trans b⟩
  have he : p.trips = 0 := by omega
  constructor
  · rintro ⟨x,h,a,b⟩
    have hr : p.riders = 0 := Nat.eq_zero_of_not_pos fun hp =>
      ht (baseNeeded d ad x h ⟨0,hp⟩).2.1
    refine ⟨encode (idle d x.vehicle),idleSubmitted d ad hh he hr x.vehicle,?_,?_⟩
    · simpa only [actualView,if_neg ht,idle,encode] using a
    · rw [idleValue d he,← b,cost d x (encode x) h rfl,idleValue d he]
      rfl
  · rintro ⟨z,h,a,b⟩
    have hr : p.riders = 0 := Nat.eq_zero_of_not_pos fun hp =>
      ht (otherNeeded d ad z h ⟨0,hp⟩ hv).2.1
    have h' := idleGold d ad seats hh he hr z.1.vehicle
    refine ⟨idle d z.1.vehicle,h',?_,?_⟩
    · simpa only [actualView,if_neg ht,idle] using a
    · rw [← b,cost d _ (encode (idle d z.1.vehicle)) h' rfl,idleValue d he,idleValue d he]
      rfl
end
#print axioms idleGold
#print axioms idleSubmitted
#print axioms idleValue
#print axioms wider

#check wider

#check baseNeeded
#check otherNeeded
#check withRequests
#check postEq
#check cost
#check back
#check forward
#check fullClaim
#check idleGold
#check idleSubmitted
#check idleValue
#check wider
