import Mathlib.Tactic.Ring
import Submission
import PlanGraph
namespace Care452
open CompleteCareAction
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000
attribute [local instance] Classical.propDecidable
variable {p : GParam} (d : GInput p)


def active (z : Pair p) := stockOK d z.1 ∧ actOK d z.1 z.2
def needed (s : State p) (a : Action p) (k : K p) (l : L p) :=
  (today s a k l : ℝ) - (a.divert k l : ℝ)
def controls (s : State p) (a : Action p) :=
  (∀ t k l j, s.caseload t k l j ≤ d.xbound t k l j ∧ (zeroRow d t k j → s.caseload t k l j = 0)) ∧
  (∀ k l, s.referrals k l ≤ d.ybound k l ∧
    a.reject k l + (∑ t : T p, if t.val+1 ≤ d.waitDays k then a.assign t k l else 0) =
      s.referrals k l ∧ a.reject k l ≤ s.referrals k l ∧
    (∀ t, (t.val+1 ≤ d.waitDays k → a.assign t k l ≤ s.referrals k l) ∧
      (t.val+1 > d.waitDays k → a.assign t k l = 0)) ∧ 0 ≤ needed s a k l) ∧
  (∀ l, 0 ≤ (∑ k, needed s a k l) ∧
    (∑ k, needed s a k l) ≤ d.bigM * bit (a.select l) ∧
    0 ≤ a.accumulated l ∧ d.drive none (some l) ≤ a.accumulated l ∧
    a.accumulated l + d.drive (some l) none ≤ a.travel+d.bigM*(1-bit (a.select l)) ∧
    ∀ i, l ≠ i → a.accumulated i+d.drive (some i) (some l) ≤
      a.accumulated l+d.bigM*(2+bit (a.precedes l i)-bit (a.select l)-bit (a.select i))) ∧
    0 ≤ a.travel ∧ 0 ≤ a.tour ∧ 0 ≤ a.overtime ∧ a.overtime ≤ d.maxOvertime ∧
    a.tour=a.travel+(∑ k, d.service k*(∑ l, needed s a k l)) ∧ a.tour ≤ d.maxShift+a.overtime

private theorem quantity {s : State p} {a : Action p} {k : K p} {l : L p} :
    0 ≤ needed s a k l ↔ a.divert k l ≤ today s a k l := by
  unfold needed
  rw [sub_nonneg,Nat.cast_le]

private theorem assigned (_s : State p) (a : Action p) (k : K p) (l : L p)
    (late : ∀ t : T p, d.waitDays k < t.val+1 → a.assign t k l = 0) :
    (∑ t : T p, if t.val+1 ≤ d.waitDays k then a.assign t k l else 0) = ∑ t, a.assign t k l := by
  apply Finset.sum_congr rfl
  intro t _
  split
  · rfl
  · next h => exact (late t (lt_of_not_ge h)).symm

theorem actions (z : Pair p) : controls d z.1 z.2 ↔ active d z := by
  rcases z with ⟨s,a⟩
  change controls d s a ↔ stockOK d s ∧ actOK d s a
  have parity : (∑ k, d.service k*(∑ l, needed s a k l)) =
      ∑ k, (∑ l, needed s a k l) * d.service k :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  constructor
  · rintro ⟨stock,counts,roads,tr,tu,ot,bo,time,lim⟩
    rw [parity] at time
    refine ⟨⟨stock,fun k l => (counts k l).1⟩,?_,?_,?_,tr,tu,ot,bo,time,lim⟩
    · intro k l
      obtain ⟨_,eq,_,restr,q⟩ := counts k l
      have late := fun t => (restr t).2
      rw [assigned d s a k l late] at eq
      exact ⟨eq,late,quantity.mp q⟩
    · intro l
      obtain ⟨_,cap,h,drive,back,_⟩ := roads l
      exact ⟨cap,drive,h,back⟩
    · exact fun i j => (roads i).2.2.2.2.2 j
  · rintro ⟨⟨stock,counts⟩,visit,roads,order,tr,tu,ot,bo,time,lim⟩
    refine ⟨stock,?_,?_,tr,tu,ot,bo,?_,lim⟩
    · intro k l
      obtain ⟨eq,late,q⟩ := visit k l
      have sumle : (∑ t, a.assign t k l) ≤ s.referrals k l :=
        (Nat.le_add_left _ _).trans_eq eq
      refine ⟨counts k l,?_,(Nat.le_add_right _ _).trans_eq eq,?_,quantity.mpr q⟩
      · rw [assigned d s a k l late,eq]
      · intro t
        exact ⟨fun _ => (Finset.single_le_sum (f:=fun b => a.assign b k l)
             (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans sumle,late t⟩
    · intro l
      obtain ⟨cap,drive,h,back⟩ := roads l
      exact ⟨Finset.sum_nonneg (fun k _ => quantity.mpr (visit k l).2.2),cap,h,drive,back,order l⟩
    · rw [parity]
      exact time

def fee (a : Action p) :=
  (∑ k, ∑ l, d.rejectWeight * (∑ j, ((j.val+1:Nat):ℝ)*d.visitMass k j) *
     d.service k * (a.reject k l : ℝ)) +
  (∑ k, ∑ l, d.divertWeight*d.service k*(a.divert k l:ℝ)) +
  d.overtimeWeight*a.overtime + d.travelWeight*a.travel

theorem feeEq (a : Action p) : fee d a = immediate d a := by
  unfold fee immediate
  simp only [Finset.sum_add_distrib]
  rw [add_right_comm]
  congr 3 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    apply Finset.sum_congr rfl <;> intro l _ <;> ring

def continuing (z : Pair p) (k : K p) (l : L p) (j : J p k) :=
  (((∑ u, if u.val+1 = j.val then z.1.caseload 0 k l u else 0) +
      (if j.val=1 then z.2.assign 0 k l else 0) : Nat) : ℝ) *
    (tail d k (j.val+1) / tail d k j.val)

def shifted (z : Pair p) (t : T p) (k : K p) (l : L p) (j : J p k) : ℝ :=
  ((∑ u, if u.val=t.val+1 then z.1.caseload u k l j +
     (if j.val=0 then z.2.assign u k l else 0) else 0 : Nat) : ℝ)

def limit (k : K p) (j : J p k) : Nat :=
  if j.val=0 then d.waitDays k else d.gap k

theorem structural (t : T p) (k : K p) (j : J p k) : zeroRow d t k j ↔
    (1 ≤ j.val ∧ d.gap k < t.val+1) ∨ (j.val=0 ∧ d.waitDays k ≤ t.val+1) := by
  unfold zeroRow
  split <;> omega

theorem mean (ok : (WholeReference.model p).accepts d)
    (z : Pair p) (t : T p) (k : K p) (l : L p) (j : J p k) (m : ℝ) :
    m = nextX d z.1 z.2 t k l j ↔
    (zeroRow d t k j → m = 0) ∧
    (1 ≤ j.val ∧ t.val+1 = d.gap k → m = continuing d z k l j) ∧
    (t.val+1 < limit d k j → m = shifted z t k l j) := by
  have info := ok.2.2.2.2.2.2.2.2 k
  have lim : limit d k j ≤ p.lastDay+1 := by
    unfold limit
    split
    · exact info.2.1
    · exact info.2.2.2.1
  by_cases hc : 1 ≤ j.val ∧ t.val+1 = d.gap k
  · have hn : ¬zeroRow d t k j := by rw [structural];omega
    have ht : ¬t.val+1 < limit d k j := by unfold limit;split <;> omega
    have htg : ¬ d.gap k < limit d k j := by omega
    simp only [hc,hn,ht,htg,false_implies,true_implies,true_and,and_true]
    unfold continuing nextX
    rw [if_pos (show j.val ≠ 0 ∧ t.val+1 = d.gap k by omega)]
    let u : J p k := ⟨j.val-1,by omega⟩
    rw [Finset.sum_eq_single u,if_pos (show u.val+1=j.val by dsimp [u];omega)]
    · simp only [mul_div_assoc]
    · intro v _ ne
      exact if_neg (fun h => ne (Fin.ext (by dsimp [u];omega)))
    · simp
  · by_cases hs : t.val+1 < limit d k j
    · have hn : ¬zeroRow d t k j := by rw [structural];unfold limit at hs;split at hs <;> omega
      simp only [hc,hn,hs,false_implies,true_implies,true_and]
      unfold nextX shifted
      have ix := hs.trans_le lim
      rw [if_neg (show ¬ (j.val ≠ 0 ∧ t.val+1 = d.gap k) by omega),dif_pos ix]
      let u : T p := ⟨t.val+1,ix⟩
      rw [Finset.sum_eq_single u,if_pos (show u.val=t.val+1 by rfl)]
      · by_cases hj : j.val=0
        · simp [limit,hj] at hs
          simp [hj,u,hs]
        · simp [limit,hj] at hs
          simp [hj,u,hs]
      · intro v _ ne
        exact if_neg (fun h => ne (Fin.ext h))
      · simp
    · have hz : zeroRow d t k j := by rw [structural];unfold limit at hs;split at hs <;> omega
      simp only [hc,hz,hs,false_implies,true_implies,and_true]
      unfold nextX
      rw [if_neg (show ¬ (j.val ≠ 0 ∧ t.val+1 = d.gap k) by omega)]
      by_cases hj : j.val=0
      · simp [limit,hj] at hs
        split <;> simp [hj,not_lt.mpr hs]
      · simp [limit,hj] at hs
        split <;> simp [hj,not_lt.mpr hs]
end
end Care452
#print axioms Care452.actions
#print axioms Care452.feeEq
#print axioms Care452.structural
#print axioms Care452.mean


namespace Care452
open CompleteCareAction
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000
attribute [local instance] Classical.propDecidable
variable {p : GParam} (d : GInput p)


def pack (r : Result p) : (submitted p).Raw d :=
    (r,(active d, fun z => immediate d z.2),(fun z => nextX d z.1 z.2),arrival d,
        fun t k _ j => zeroRow d t k j)
def mass (w : Weights p) :=
  (∀ z, 0 ≤ w z ∧ (¬active d z → w z = 0)) ∧ Summable w ∧
  Summable (fun z => immediate d z.2 * w z) ∧ (1-d.gamma)*(∑' z, w z)=1 ∧
  (∀ t k l j, Summable (fun z => dx d z t k l j * w z) ∧
    target d t k j ≤ ∑' z, dx d z t k l j * w z) ∧
  ∀ k l, Summable (fun z => dy d z k l * w z) ∧
    arrival d k l ≤ ∑' z, dy d z k l * w z

def cost (w : Weights p) := ∑' z, immediate d z.2 * w z
def allowable (v : Prices p) :=
  (∀ t k l j, 0 ≤ v.scheduled t k l j) ∧ (∀ k l, 0 ≤ v.referrals k l) ∧
  ∀ z, active d z → (1-d.gamma)*v.base +
    (∑ t, ∑ k, ∑ l, ∑ j, v.scheduled t k l j*dx d z t k l j)+
    (∑ k, ∑ l, v.referrals k l*dy d z k l) ≤ immediate d z.2
def valuation (v : Prices p) :=
  v.base + (∑ t, ∑ k, ∑ l, ∑ j, target d t k j*v.scheduled t k l j)
    + (∑ k, ∑ l, arrival d k l*v.referrals k l)

theorem massEq (w : Weights p) : mass d w ↔ weightsOK d w := by
  unfold mass weightsOK
  apply and_congr
  · apply forall_congr'
    intro z
    refine and_congr Iff.rfl ⟨fun h ne => ?_,fun h bad => ?_⟩
    · by_contra hn
      exact ne (h hn)
    · by_contra hn
      exact bad (h hn)
  · simp only [mul_comm]

theorem costEq (w : Weights p) : cost d w = calibration d w := by
  unfold cost calibration
  simp only [mul_comm]

theorem priceEq (v : Prices p) : allowable d v ↔ pricesOK d v := by
  unfold allowable pricesOK
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · intro h s a hs ha
    exact h (s,a) ⟨hs,ha⟩
  · intro h z hz
    exact h z.1 z.2 hz.1 hz.2

theorem valuationEq (v : Prices p) : valuation d v = dualScore d v := by
  unfold valuation dualScore
  simp only [mul_comm]

def threeStages (r : Result p) :=
  (mass d r.weights ∧ ∀ b, mass d b → cost d r.weights ≤ cost d b) ∧
  (allowable d r.prices ∧ ∀ v, allowable d v → valuation d v ≤ valuation d r.prices) ∧
  active d (d.observed,r.action) ∧ ∀ a, active d (d.observed,a) →
    score d r.prices r.action ≤ score d r.prices a

theorem stageEq (ok : (WholeReference.model p).accepts d) (r : Result p) :
    threeStages d r ↔ (WholeReference.model p).feasible d r := by
  unfold threeStages
  simp only [massEq,costEq,priceEq,valuationEq]
  constructor
  · rintro ⟨⟨weights,bestW⟩,⟨prices,bestP⟩,⟨_,legal⟩,bestA⟩
    exact ⟨weights,bestW,prices,bestP,legal,fun a h => bestA a ⟨ok.1,h⟩⟩
  · rintro ⟨weights,bestW,prices,bestP,legal,bestA⟩
    exact ⟨⟨weights,bestW⟩,⟨prices,bestP⟩,⟨ok.1,legal⟩,fun a h => bestA a h.2⟩

theorem values (r : Result p) :
    (submitted p).value d (pack d r) = (WholeReference.model p).value d r := by
  exact Prod.ext (costEq d r.weights) rfl

theorem canonical (ok : (WholeReference.model p).accepts d)
    (x : (submitted p).Raw d) (h : (submitted p).feasible d x) :
    x = pack d ((submitted p).observe d x) ∧
    (WholeReference.model p).feasible d ((submitted p).observe d x) := by
  rcases x with ⟨r,⟨active',cost'⟩,flow,arr,empty⟩
  rcases h with ⟨a,b,c,e,f,g,h,_,w,pv,daily,comp⟩
  have am : arr = arrival d := funext (fun k => funext (a k))
  have em : empty = (fun t k _ j => zeroRow d t k j) := by
    funext t k l j
    exact propext ((b t k l j).trans (structural d t k j).symm)
  subst empty
  have ac : active' = active d := by
    funext z
    exact propext ((show active' z ↔ controls d z.1 z.2 from c z).trans (actions d z))
  have cf : cost' = (fun z => immediate d z.2) := by
    funext z
    exact (show cost' z = fee d z.2 from e z).trans (feeEq d z.2)
  have fm : flow = (fun z => nextX d z.1 z.2) := by
    funext z t k l j
    exact (mean d ok z t k l j _).mpr ⟨f z t k l j,g z k l t j,h z k l t j⟩
  subst arr;subst active';subst cost';subst flow
  exact ⟨rfl,(stageEq d ok r).mp ⟨w,pv,daily,comp⟩⟩

end
end Care452
#print axioms Care452.massEq
#print axioms Care452.costEq
#print axioms Care452.priceEq
#print axioms Care452.valuationEq
#print axioms Care452.stageEq
#print axioms Care452.values
#print axioms Care452.canonical


namespace Care452
open CompleteCareAction
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000
attribute [local instance] Classical.propDecidable
variable {p : GParam} (d : GInput p)


private theorem kernelExists {A B : Type} (valid : A → Prop) (formula : A → B → ℝ) :
    ∃ mass : A → B → ℝ, ∀ a, valid a → ∀ b, mass a b = formula a b :=
  ⟨formula, fun _ _ _ => rfl⟩

theorem recover (ok : (WholeReference.model p).accepts d)
    (r : Result p) (hr : (WholeReference.model p).feasible d r) :
    (submitted p).feasible d (pack d r) := by
  obtain ⟨weightsPart,pricesPart,legal,best⟩ := (stageEq d ok r).mpr hr
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_,weightsPart,pricesPart,legal,best⟩
  · exact fun t k _ j => structural d t k j
  · exact fun z => (actions d z).symm
  · exact fun z => (feeEq d z.2).symm
  · intro z t k l j
    exact ((mean d ok z t k l j _).mp rfl).1
  · exact fun z k l t j => ((mean d ok z t k l j _).mp rfl).2.1
  · exact fun z k l t j => ((mean d ok z t k l j _).mp rfl).2.2
  · dsimp only
    apply kernelExists

theorem wholeCertificate (p : GParam) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=WholeReference.model p) (b:=submitted p) rfl
  · intro d ok x hx
    exact ⟨pack d x,recover d ok x hx,rfl,values d x⟩
  · intro d ok x hx
    obtain ⟨eq,accept⟩ := canonical d ok x hx
    refine ⟨(submitted p).observe d x,accept,rfl,?_⟩
    exact (values d ((submitted p).observe d x)).symm.trans
      (congrArg ((submitted p).value d) eq.symm)

end
end Care452
#print axioms Care452.recover
#print axioms Care452.wholeCertificate
