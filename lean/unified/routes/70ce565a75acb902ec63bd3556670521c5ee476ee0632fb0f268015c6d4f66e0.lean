import Upgrade
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 题面第零趟只记录初始车场，不实际接送。原稿 slots、vehicle、location 区分实际趟位和初始状态，充电上下限明示有序。
set_option maxHeartbeats 14000000
set_option maxRecDepth 8600
variable {p : GParam}
def indexedRoute {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p) : Prop :=
  let ac := x.arc k i
  let y := x.ends k i
  let z := x.assignment k i
  let t := x.time k i
  let load := x.load k i
  let m := d.bigM
  (i.val = 0 → x.charge k i = 0 ∧ x.dispatch k i = false ∧ (∀ h, (y h = true ↔ h=d.initial k) ∧ t (.inl h) = 0) ∧
    (∀ q, z q = false) ∧ (∀ u v, ac u v = false)) ∧
  (i.val ≠ 0 → bit (x.dispatch k i) ≤ bit (x.vehicle k) ∧ (∑ h, bit (y h)) ≤ bit (x.dispatch k i)) ∧
  (∀ u, 0 ≤ t u ∧ ac u u = false) ∧ (∀ h h' : Depot p, ac (.inl h) (.inl h') = false) ∧
  (∀ h, t (.inl h) ≤ m*bit (y h) ∧ ∀ q, load (.inl h) (.inr q) = 0) ∧
  (∀ q, t (.inr q) ≤ m*bit (z q) ∧ (i.val ≠ 0 →
    bit (z q) ≤ bit (x.dispatch k i) ∧ |(∑ h, d.code h*bit (y h)) - d.code (d.destination q)| ≤ m*(1-bit (z q)) ∧
    (∑ n, bit (ac n (.inr q))) = bit (z q) ∧ (∀ n, bit (ac n (.inr q)) ≤ bit (z q) ∧ bit (ac (.inr q) n) ≤ bit (z q))) ∧
    (∑ n, bit (ac n (.inr q))) = ∑ n, bit (ac (.inr q) n)) ∧
  (∑ q, d.people q * bit (z q)) ≤ d.seats ∧
  (∀ u v, 0 ≤ load u v ∧ load u v ≤ m*bit (ac u v)) ∧
  (∀ q, (∑ u, load u (.inr q)) + d.people q*(∑ u, bit (ac u (.inr q))) = ∑ v, load (.inr q) v) ∧
  (∀ q r : Rider p, x.order q-x.order r+((p.riders:ℝ)+2)*bit (ac (.inr q) (.inr r)) ≤ (p.riders:ℝ)+1 ∧
    (i.val ≠ 0 → |t (.inr r)-t (.inr q)-d.travel (.inr q) (.inr r)| ≤ m*(1-bit (ac (.inr q) (.inr r))))) ∧
  ∀ q h, i.val ≠ 0 → |t (.inl h)-t (.inr q)-d.travel (.inr q) (.inl h)| ≤ m*(1-bit (ac (.inr q) (.inl h)))


def indexed (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.battery ∧ 0 < d.rate ∧ 0 ≤ d.bigM ∧ Function.Injective d.code ∧
    (∀ q, 0 ≤ d.people q) ∧ ∀ n m, 0 ≤ d.travel n m
  feasible := fun d x => (∀ q, 0 ≤ x.order q ∧ (∑ k, ∑ i, bit (x.assignment k i q))=1) ∧
    (∀ k, soc d (x.terminal k)) ∧ (∀ k i, indexedRoute d x k i ∧ electricity d x k i) ∧
    ∀ k i j, i.val+1=j.val → consecutive d x k i j
  observe := fun _ x => x.toPlan
  value := fun d x => (∑ k, d.cost 0*bit (x.vehicle k)) + ∑ k, ∑ i,
    (d.cost 1*bit (x.dispatch k i) + (∑ q, d.cost 2*d.people q*|x.time k i (.inr q)-d.due q*bit (x.assignment k i q)|) +
     d.cost 3*duration d x.toPlan k i + d.cost 4*x.charge k i)
  sense := .min


def schedule (p : GParam) :=
  { indexed p with accepts := fun d => (gold p).accepts d ∧ 0 < p.trips ∧ 0 ≤ d.seats }
theorem bridge_emptyTime (d : GInput p) (x : Decision p) (h : (indexed p).feasible d x) (k : Bus p) (q : Rider p) :
    x.time k 0 (.inr q) = 0 := by
  have a := (h.2.2.1 k 0).1
  have b := (a.2.2.2.2.2.1 q).1
  rw [(a.1 rfl).2.2.2.1 q] at b
  simp [bit] at b
  exact le_antisymm b (a.2.2.1 _).1
theorem bridge_cost (d : GInput p) (x : Decision p) (z : C p)
    (h : (indexed p).feasible d x) (e : x.toPlan = z.1) :
    (gold p).value d x = (submitted p).value d z := by
  dsimp only [gold,model,submitted]
  rw [← e,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.sum_univ_succ]
  have a := (h.2.2.1 k 0).1.1 rfl
  simp only [a.1,a.2.1,a.2.2.2.1,a.2.2.2.2,bridge_emptyTime d x h k,duration,
    Finset.mul_sum,mul_assoc,bit,Bool.false_eq_true,if_false,mul_zero,Finset.sum_const_zero,
    sub_zero,abs_zero,zero_add,add_zero]
theorem bridge_back (d : GInput p) (hd : (schedule p).accepts d) (z : C p)
    (h : (submitted p).feasible d z) : (indexed p).feasible d (decode d z) := by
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
        simp only [indexedRoute,decode,Fin.cases_zero,tm,(none k).1,fun q => ((none k).2 q).1,
           fun a => (init k a).1,(start k).2.1,(start k).1,Fin.val_zero,ne_eq,not_true_eq_false,
           false_implies,true_implies,bit,Bool.false_eq_true,if_false,mul_zero,add_zero,zero_add,
           one_mul,mul_one,sub_zero,zero_sub,Finset.sum_const_zero,le_refl,hd.2.2,os,
           and_self,true_and,and_true,forall_const]
        simp
        intro a
        split <;> simp [hd.1.2.2.1]
      | succ j =>
        refine ⟨fun e => False.elim ((Nat.succ_ne_zero j.val) e),fun _ => ⟨(allow k j).2.1,(allow k j).1⟩,?_,(ban k j).2,
          fun a => ⟨(time k j a).2,empty k j a⟩,?_,(allow k j).2.2,load k j,people k j,
          fun q r => ⟨ord k j q r,fun _ => mid k j q r⟩,fun q a _ => last k j a q⟩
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
theorem bridge_forward (d : GInput p) (hd : (schedule p).accepts d) (x : Decision p)
    (h : (indexed p).feasible d x) : (submitted p).feasible d (encode x) := by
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
      fun q => ⟨(initial k).2.2.2.1 q, bridge_emptyTime d x h k q⟩⟩,
    ?_,?_,?_,?_,?_,fun k i a b => ((pair k i).2.1 a b).2,?_,?_,?_,
    fun k i => ⟨fun n => ((rt k i.succ).2.2.1 n).2,(rt k i.succ).2.2.2.1⟩,?_,
    fun k i a => ⟨((pair k i).2.2 a).1,((pair k i).2.2 a).2.1⟩,
    ⟨fun q => (h.1 q).1,fun k i q r => ((rt k i.succ).2.2.2.2.2.2.2.2.2.1 q r).1⟩,
    ?_,fun k i q r => ((rt k i.succ).2.2.2.2.2.2.2.2.2.1 q r).2 (Nat.succ_ne_zero _),
    fun k i a q => (rt k i.succ).2.2.2.2.2.2.2.2.2.2 q a (Nat.succ_ne_zero _),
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
theorem bridge_baseNeeded (d : GInput p) (hd : (gold p).accepts d) (x : Decision p)
    (h : (indexed p).feasible d x) (q : Rider p) : (schedule p).accepts d := by
  have once : (∑ k, ∑ i : Fin p.trips, bit (x.assignment k i.succ q)) = 1 := by
    rw [← (h.1 q).2]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_succ,((h.2.2.1 k 0).1.1 rfl).2.2.2.1 q]
    simp [bit]
  obtain ⟨k,i,_⟩ := witnessSlot _ once
  have a := (h.2.2.1 k 0).1
  refine ⟨hd,lt_of_le_of_lt (Nat.zero_le _) i.isLt,?_⟩
  · exact (Finset.sum_nonneg fun r _ => mul_nonneg (hd.2.2.2.2.1 r) (nn _)).trans
      ((h.2.2.1 k i.succ).1.2.2.2.2.2.2.1)
theorem bridge_otherNeeded (d : GInput p) (hd : (gold p).accepts d) (z : C p)
    (h : (submitted p).feasible d z) (q : Rider p) : (schedule p).accepts d := by
  have once := h.2.2.2.2.1 q
  obtain ⟨k,i,_⟩ := witnessSlot _ once
  have cap := (h.2.2.2.1 k i).2.2
  refine ⟨hd,lt_of_le_of_lt (Nat.zero_le _) i.isLt,?_⟩
  exact (Finset.sum_nonneg (fun r _ => mul_nonneg (hd.2.2.2.2.1 r) (nn _))).trans cap
theorem bridge_idleGold (d : GInput p) (ad : (gold p).accepts d) (seats : 0 ≤ d.seats)
    (hh : soc d d.high) (ht : p.trips = 0) (hr : p.riders = 0) (b : Bus p → Bool) :
    (indexed p).feasible d (idle d b) := by
  haveI : IsEmpty (Fin p.riders) := ⟨fun i => by have := i.isLt; omega⟩
  have me : 0 ≤ d.bigM := ad.2.2.1
  refine ⟨fun q => isEmptyElim q,fun _ => hh,?_,?_⟩
  · intro k i
    have hi : i.val = 0 := by have := i.isLt; omega
    have hm (h : Depot p) := mul_nonneg me (nn (decide (h = d.initial k)))
    have hc (h : Depot p) := mul_nonneg (nn (d.charger h)) me
    simp [idle,indexedRoute,electricity,hi,ht,hh,duration,energy,seats,hm,hc,IsEmpty.forall_iff,
      show bit false = 0 by rfl]
  · intro k i j hj
    have := j.isLt
    omega

theorem wider (d : GInput p) (ad : (gold p).accepts d) (seats : 0 ≤ d.seats)
    (hh : soc d d.high) (w : Plan p) (v : ℝ) :
    (∃ x : Decision p, (indexed p).feasible d x ∧ actualView d x.toPlan = w ∧
      (gold p).value d x = v) ↔
    (∃ z : C p, (submitted p).feasible d z ∧ actualView d z.1 = w ∧
      (submitted p).value d z = v) := by
  by_cases ht : 0 < p.trips
  · have hd : (schedule p).accepts d := ⟨ad,ht,seats⟩
    constructor
    · rintro ⟨x,h,a,b⟩
      exact ⟨encode x,bridge_forward d hd x h,a,(bridge_cost d x (encode x) h rfl).symm.trans b⟩
    · rintro ⟨z,h,a,b⟩
      have h' := bridge_back d hd z h
      exact ⟨decode d z,h',a,(bridge_cost d (decode d z) z h' rfl).trans b⟩
  have he : p.trips = 0 := by omega
  constructor
  · rintro ⟨x,h,a,b⟩
    have hr : p.riders = 0 := Nat.eq_zero_of_not_pos fun hp =>
      ht (bridge_baseNeeded d ad x h ⟨0,hp⟩).2.1
    refine ⟨encode (idle d x.vehicle),idleSubmitted d ad hh he hr x.vehicle,?_,?_⟩
    · simpa only [actualView,if_neg ht,idle,encode] using a
    · rw [idleValue d he,← b,bridge_cost d x (encode x) h rfl,idleValue d he]
      rfl
  · rintro ⟨z,h,a,b⟩
    have hr : p.riders = 0 := Nat.eq_zero_of_not_pos fun hp =>
      ht (bridge_otherNeeded d ad z h ⟨0,hp⟩).2.1
    have h' := bridge_idleGold d ad seats hh he hr z.1.vehicle
    refine ⟨idle d z.1.vehicle,h',?_,?_⟩
    · simpa only [actualView,if_neg ht,idle] using a
    · rw [← b,bridge_cost d _ (encode (idle d z.1.vehicle)) h' rfl,idleValue d he,idleValue d he]
      rfl

def observedRef (p : GParam) :=
  { indexed p with
    accepts := fun d => (gold p).accepts d ∧ 0 ≤ d.seats ∧ soc d d.high
    observe := fun d x => actualView d x.toPlan }
def observedCand (p : GParam) :=
  { submitted p with observe := fun d z => actualView d z.1 }
theorem result (p : GParam) : PlanGraph.Equivalent (observedRef p) (observedCand p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact (wider d hd.1 hd.2.1 hd.2.2 _ _).mp ⟨x,h,rfl,rfl⟩
  · intro d hd z h
    exact (wider d hd.1 hd.2.1 hd.2.2 _ _).mpr ⟨z,h,rfl,rfl⟩

end R15
end
#check R15.result
#print axioms R15.result

