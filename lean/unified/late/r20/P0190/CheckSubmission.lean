import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PlanGraph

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
set_option maxHeartbeats 8800000
namespace Traffic
variable {p : GParam} (d : GInput p) (x : GPlan p) (v : Car p)
def nextLane (v : Car p) (a : Action) : ℤ := d.lane v + 1 - (a.val:ℤ)
theorem three : ∀ u : Action,u=0 ∨ u=1 ∨ u=2 := by decide
theorem lane (u : Action) : target (d.lane v) u = nextLane d v u := by
  have a := three u
  rcases a with rfl|rfl|rfl <;> norm_num [nextLane,target,show (2 : Action) ≠ 0 by decide,show (2 : Action) ≠ 1 by decide] <;> omega
def eligible (u : Action) := d.cav v=true ∧ u.val≠1 ∧ nextLane d v u ≥ 1 ∧ nextLane d v u ≤ d.lanes (d.road v)
def safe (u : Action) (r : ℝ) :=
    (∀ f,d.immediateAhead v (nextLane d v u) = some f →
      -r ≤ 1*(d.position f - d.position v)-d.length-d.minGap-
         max (1*(d.speed v*d.speed v-d.speed f*d.speed f)/(2*d.maxDecel)) (d.headway*d.speed v)) ∧
    (∀ f,d.immediateBehind v (nextLane d v u) = some f →
      -r ≤ (-1)*(d.position f - d.position v)-d.length-d.minGap-
         max ((-1)*(d.speed v*d.speed v-d.speed f*d.speed f)/(2*d.maxDecel)) (d.headway*d.speed v))
def needed (a : Action) := ∀ j ∈ d.targets v,if a.val=0 then j>d.lane v else j<d.lane v
def coherent :=
  (∀ i, 0 ≤ d.minGreen i) ∧
  (∀ v, (d.targets v).Nonempty ∧ ∀ j∈d.targets v,1 ≤ j ∧ j ≤ d.lanes (d.road v)) ∧
  (∀ v a,eligible d v a → ((d.preSafe v a=true ↔ safe d v a 0) ∧
    (d.preSpeed v a=true ↔ d.speed v ≥ d.changeSpeed))) ∧
  (∀ g v,v ∈ d.gapLeft g → d.road v=d.gapRoad g ∧ d.lane v=d.gapLane g+1 ∧ d.gapLane g ≠ d.lanes (d.gapRoad g)) ∧
  (∀ g v,v ∈ d.gapRight g → d.road v=d.gapRoad g ∧ d.lane v=d.gapLane g-1 ∧ d.gapLane g ≠ 1)
def move :=
  ((nextLane d v (x.action v) ≥ 1 ∧ nextLane d v (x.action v) ≤ d.lanes (d.road v)) ∧
    (d.prohibited v=true → (x.action v).val=1)) ∧
  (d.cav v=true → nextLane d v (x.action v) ∈ d.possible v) ∧
  (¬d.cav v=true → ((x.action v).val=0 ↔ d.lateralSpeed v>0 ∧ d.offset v≥1/5) ∧
                    ((x.action v).val=2 ↔ d.lateralSpeed v<0 ∧ d.offset v≤-1/5)) ∧
  (∀ u,eligible d v u → d.speed v ≥ d.changeSpeed-(if u≠x.action v then d.bigM else 0) ∧
    safe d v u (if u≠x.action v then d.bigM else 0)) ∧
  ∀ u,(eligible d v u ∧ needed d v u ∧ (¬d.prohibited v=true) ∧ d.preClear v u=true ∧
     (d.speed v ≥ d.changeSpeed - 0 ∧ safe d v u 0)) → x.action v=u
theorem safety (u : Action) (r : ℝ) :
    safe d v u r ↔
    (∀ f,d.immediateAhead v (nextLane d v u)=some f →
      max (((d.speed v)^2-(d.speed f)^2)/(2*d.maxDecel)+(d.length+d.minGap))
        (d.length+d.minGap+d.headway*d.speed v)-r ≤ d.position f-d.position v) ∧
    (∀ f,d.immediateBehind v (nextLane d v u)=some f →
      max (((d.speed f)^2-(d.speed v)^2)/(2*d.maxDecel)+(d.length+d.minGap))
        (d.length+d.minGap+d.headway*d.speed v)-r ≤ d.position v-d.position f) := by
  unfold safe
  have mx (a b c l m : ℝ) : -r ≤ c-l-m-max a b ↔ max (a+(l+m)) (l+m+b)-r ≤ c := by
    rw [sub_le_iff_le_add,max_le_iff,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,max_le_iff]
    constructor <;> intro z <;> constructor <;> linarith [z.1,z.2]
  simp only [pow_two,one_mul,neg_one_mul,neg_sub,mx]
theorem man (a : Action) (s t : ℝ) :
    (a = if 0<s ∧ 1/5≤t then 0 else if s<0 ∧ t≤ -1/5 then 2 else 1) ↔
    (a.val=0 ↔ 0<s ∧ 1/5≤t) ∧ (a.val=2 ↔ s<0 ∧ t≤ -1/5) := by
  have hh := three a
  by_cases l : 0<s ∧ 1/5≤t
  · have n : ¬(s<0 ∧ t≤ -1/5) := fun h => (not_lt_of_ge l.1.le) h.1
    simp only [l,n,if_true,iff_true,iff_false];rcases hh with rfl|rfl|rfl <;> decide
  by_cases r : s<0 ∧ t≤ -1/5
  · simp only [l,r,if_true,if_false,iff_true,iff_false];rcases hh with rfl|rfl|rfl <;> decide
  · simp only [l,r,if_false,iff_true,iff_false];rcases hh with rfl|rfl|rfl <;> decide
theorem go (h : coherent d) (hd : (gold p).accepts d) (a : Action) (u : a.val≠1)
    (c : d.cav v=true) (n : needed d v a) : eligible d v a := by
  obtain ⟨j,hj⟩ := (h.2.1 v).1
  have bounds := (h.2.1 v).2 j hj
  have b := (hd.2.2.2.2.2.2.2.2 v).2
  have e := n j hj
  refine ⟨c,u,?_⟩
  dsimp only [nextLane]; split at e <;> omega
theorem action (hd : (gold p).accepts d) (h : coherent d) :
    actionRules d x v ↔ move d x v := by
  dsimp only [actionRules]
  simp only [lane]
  have relaxed (a : Action) : (1-indicator x v a)*d.bigM = if a≠x.action v then d.bigM else 0 := by
    by_cases e : a=x.action v <;> simp [indicator,e,Ne.symm]
  simp only [relaxed]
  constructor
  · rintro ⟨b1,b2,ok,obs,no,l,r,rule⟩
    refine ⟨⟨⟨b1,b2⟩,fun e => congrArg Fin.val (no e)⟩,ok,
      fun e => (man (x.action v) _ _).mp (obs (by simpa using e)),?_,?_⟩
    · intro a e
      have t := rule a (fun h => e.2.1 (congrArg Fin.val h)) e.1 e.2.2.1 e.2.2.2
      exact ⟨t.1,(safety d v a _).mpr t.2⟩
    · rintro a ⟨e,n,g,q,w,s⟩
      have b := (h.2.2.1 v a e).1.mpr s
      have y := (h.2.2.1 v a e).2.mpr (by simpa using w)
      have neq := e.2.1
      have z : a=0 ∨ a=2 := (three a).imp_right (fun z => z.resolve_left (fun q => neq (congrArg Fin.val q)))
      rcases z with rfl|rfl
      · exact l (by simpa [needed] using n) ⟨e.1,by simpa using g,b,y,q⟩
      · exact r (by simpa [needed] using n) ⟨e.1,by simpa using g,b,y,q⟩
  · rintro ⟨⟨⟨b1,b2⟩,no⟩,ok,obs,rule,must⟩
    refine ⟨b1,b2,ok,fun e => (man _ _ _).mpr (obs (by simp [e])),fun e => Fin.ext (no e),?_,?_,?_⟩
    · rintro n ⟨c,g,b,y,q⟩
      have w : needed d v 0 := by simpa [needed] using n
      have e := go d v h hd 0 (by decide) c w
      exact must 0 ⟨e,w,by simp [g],q,by simpa using (h.2.2.1 v 0 e).2.mp y,(h.2.2.1 v 0 e).1.mp b⟩
    · rintro n ⟨c,g,b,y,q⟩
      have w : needed d v 2 := by simpa [needed] using n
      have e := go d v h hd 2 (by decide) c w
      exact must 2 ⟨e,w,by simp [g],q,by simpa using (h.2.2.1 v 2 e).2.mp y,(h.2.2.1 v 2 e).1.mp b⟩
    · intro a n c b l
      have e := rule a ⟨c,fun e => n (Fin.ext e),b,l⟩
      exact ⟨e.1,(safety d v a _).mp e.2⟩
abbrev gap (g : Gap p) (v : Car p) :=
  d.road v = d.gapRoad g ∧ nextLane d v (x.action v) = d.gapLane g ∧
    (((x.action v).val=2 ∧ v ∈ d.gapLeft g) ∨ ((x.action v).val=0 ∧ v ∈ d.gapRight g))
theorem sumGap (hd : coherent d) (g : Gap p) :
    (∑ v,if gap d x g v then (1:ℝ) else 0) =
    (if d.gapLane g = d.lanes (d.gapRoad g) then 0 else ∑ v ∈ d.gapLeft g, indicator x v 2) +
    (if d.gapLane g = 1 then 0 else ∑ v ∈ d.gapRight g, indicator x v 0) := by
  have point (v : Car p) : (if gap d x g v then (1:ℝ) else 0) =
      (if v ∈ d.gapLeft g then indicator x v 2 else 0) +
      (if v ∈ d.gapRight g then indicator x v 0 else 0) := by
    have l := hd.2.2.2.1 g v
    have r := hd.2.2.2.2 g v
    have ne : (2:Action) ≠ 0 := by decide
    have ne' : (1:Action) ≠ 2 := by decide
    rcases three (x.action v) with e|e|e
    · by_cases h : v ∈ d.gapRight g
      · norm_num [gap,indicator,nextLane,e,h,(r h).1,(r h).2.1,Ne.symm ne]
      · norm_num [gap,indicator,e,h,Ne.symm ne]
    · norm_num [gap,indicator,e,ne']
    · by_cases h : v ∈ d.gapLeft g
      · have y : nextLane d v (x.action v) = d.gapLane g := by
          norm_num [nextLane,e,(l h).2.1];omega
        norm_num [gap,indicator,e,h,(l h).1,y,ne,nextLane,(l h).2.1] <;> omega
      · norm_num [gap,indicator,e,h,ne]
  simp only [point,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have l : d.gapLane g = d.lanes (d.gapRoad g) → d.gapLeft g = ∅ :=
    fun h => Finset.eq_empty_of_forall_not_mem (fun i e => (hd.2.2.2.1 g i e).2.2 h)
  have r : d.gapLane g = 1 → d.gapRight g = ∅ :=
    fun h => Finset.eq_empty_of_forall_not_mem (fun i e => (hd.2.2.2.2 g i e).2.2 h)
  split_ifs with a b c <;> simp_all only [Finset.sum_empty]
def delta (i j : Phase) := if j≥i then j.val-i.val else j.val+4-i.val
theorem steps (hd : (gold p).accepts d) (i j : Phase) :
  (d.currentGreen j=d.currentGreen i ∧ j≠d.currentGreen i ∧
    delta (d.currentGreen i) j < delta (d.currentGreen i) i) ↔
  (j.val/4=i.val/4 ∧ 0 < (j.val+4-(d.currentGreen i).val%4)%4 ∧
   (j.val+4-(d.currentGreen i).val%4)%4 < (i.val+4-(d.currentGreen i).val%4)%4) := by
  have u := (hd.1 i).1
  have v := (hd.1 j).1
  have e : d.currentGreen j=d.currentGreen i ↔ j.val/4=i.val/4 := by
    exact ⟨fun q => by rw [q,u] at v;exact v.symm,fun q => (hd.1 j).2 i q.symm⟩
  rw [e]
  apply and_congr_right;intro h
  have mod : ∀ a b : Phase,a.val/4=b.val/4 →
        delta a b=(b.val+4-a.val%4)%4 ∧ (b≠a ↔ 0 < delta a b) := by decide
  have l := mod (d.currentGreen i) j (u.trans h.symm)
  rw [l.2,l.1,(mod _ _ u).1]
theorem remG (i : Phase) : remainingGreen d x i =
    if i=d.currentGreen i then x.duration i - d.elapsed i - d.loss i else 0 := by
  by_cases e : i=d.currentGreen i
  · simp [remainingGreen,green,bit,e.symm]
  · simp [remainingGreen,green,bit,e,Ne.symm e]
theorem remR (hd : (gold p).accepts d) (i : Phase) :
   remainingRed d x i = if ¬i=d.currentGreen i then
    remainingGreen d x (d.currentGreen i)+d.loss (d.currentGreen i)+
     ∑ j, if d.currentGreen j=d.currentGreen i ∧ j≠d.currentGreen i ∧
           delta (d.currentGreen i) j < delta (d.currentGreen i) i then x.duration j else 0 else 0 := by
  dsimp only [remainingRed]
  simp only [steps d hd]
  by_cases e : i=d.currentGreen i
  · have y : green d i=true := by simp [green,e.symm]
    simp only [y,bit,if_true,sub_self,zero_mul,if_neg (not_not.mpr e)]
  · have y : green d i=false := by simp [green,Ne.symm e]
    simp [y,bit,e]
theorem cycleEq :
  ((∑ i : Phase,if i.val≥0 ∧ i.val<4 then x.duration i else 0) =
     (∑ i : Phase,if i.val≥4 ∧ i.val<8 then x.duration i else 0) ∧
   (∑ i : Phase,if i.val≥0 ∧ i.val<2 then x.duration i else 0) =
     (∑ i : Phase,if i.val≥4 ∧ i.val<6 then x.duration i else 0) ∧
   (∑ i : Phase,if i.val≥2 ∧ i.val<4 then x.duration i else 0) =
     (∑ i : Phase,if i.val≥6 ∧ i.val<8 then x.duration i else 0)) ↔
  (cycle x = (∑ i : Phase,if 4≤i.val then x.duration i else 0) ∧
    ∀ b : Fin 2,(∑ i : Phase,if i.val/2=b.val then x.duration i else 0) =
      ∑ i : Phase,if i.val/2=b.val+2 then x.duration i else 0) := by
  have h (i : Phase) : i.val<8 := i.isLt
  have block (i : Phase) (k : Nat) : i.val/2=k ↔ i.val≥2*k ∧ i.val<2*k+2 := by omega
  simp only [cycle,Fin.forall_fin_two,block]
  norm_num [h]
def form (g r : Phase → ℝ) :=
   ∀ i,(x.duration i≥d.minGreen i ∧ x.duration i≤d.maxGreen i) ∧ g i≥0 ∧ r i≥0 ∧
    g i=(if i=d.currentGreen i then x.duration i - d.elapsed i - d.loss i else 0) ∧
    r i=if ¬i=d.currentGreen i then g (d.currentGreen i)+d.loss (d.currentGreen i)+
     ∑ j, if d.currentGreen j=d.currentGreen i ∧ j≠d.currentGreen i ∧
           delta (d.currentGreen i) j < delta (d.currentGreen i) i then x.duration j else 0 else 0
theorem times (hd : (gold p).accepts d) (g r : Phase → ℝ) (h : form d x g r) :
   g=remainingGreen d x ∧ r=remainingRed d x := by
  have gr : g=remainingGreen d x := funext fun i => ((h i).2.2.2.1.trans (remG d x i).symm)
  subst g
  exact ⟨rfl,funext fun i => (h i).2.2.2.2.trans (remR d x hd i).symm⟩
variable (z : Decision p)
def greenB (i : Phase) : ℝ := if i=d.currentGreen i then 1 else 0
theorem light (i : Phase) : bit (green d i) = greenB d i := by
  simp [greenB,green,bit,eq_comm]
theorem source (j : ℤ) (a : Action) :
    target j (⟨2-a.val,by omega⟩ : Action) = j + (a.val:ℤ)-1 := by
  rcases three a with rfl|rfl|rfl <;> norm_num [target,Fin.ext_iff] <;> omega
def delay (v : Car p) (j : ℤ) (i : Phase) :=
   d.dischargeHeadway * ∑ a : Action,∑ f,
    if f ∈ d.ahead v (j+(a.val:ℤ)-1) ∧ z.action f=a then
      (if i=d.currentGreen i then 1-bit (z.alpha f) else bit (z.beta f)) else 0
theorem queue (v : Car p) (j : ℤ) (i : Phase) : discharge d z v j i = delay d z v j i := by
  unfold discharge delay
  apply congrArg (fun t => d.dischargeHeadway * t)
  apply Finset.sum_congr rfl;intro a _
  rw [source]
  have all (s : Finset (Car p)) (f : Car p → ℝ) :
     (∑ j ∈ s, f j) = ∑ j, if j ∈ s then f j else 0 := by
    rw [← Finset.sum_filter];simp
  rw [all]
  apply Finset.sum_congr rfl;intro b _
  have h : green d i=true ↔ i=d.currentGreen i := by simp [green,eq_comm]
  by_cases e : z.action b=a <;> simp [indicator,e,h]
theorem nonQ (hd : (gold p).accepts d) (j : ℤ) (i : Phase) : 0 ≤ delay d z v j i := by
  apply mul_nonneg hd.2.2.2.2.2.2.2.1
  apply Finset.sum_nonneg;intro a _
  apply Finset.sum_nonneg;intro b _
  unfold bit;split_ifs <;> norm_num
def run (v : Car p) := if d.stopDistance v-d.accelDistance v-d.decelDistance v≥0 then
   (d.stopDistance v-d.accelDistance v-d.decelDistance v)/d.speedLimit +
     (d.speedLimit-d.speed v)/d.maxAccel + (d.speedLimit-d.passSpeed)/d.maxDecel
   else d.stopDistance v / (if d.cav v then d.avgCav else max d.avgOther (d.speed v))
theorem runTime :
    (if d.accelDistance v+d.decelDistance v≤d.stopDistance v then
     (d.stopDistance v-(d.accelDistance v+d.decelDistance v))/d.speedLimit +
     (d.speedLimit-d.speed v)/d.maxAccel + (d.speedLimit-d.passSpeed)/d.maxDecel
     else if d.cav v then d.stopDistance v / d.avgCav else d.stopDistance v/max (d.speed v) d.avgOther)
     = run d v := by
  unfold run
  simp only [← sub_add_eq_sub_sub,ge_iff_le,sub_nonneg,max_comm d.avgOther]
  split_ifs <;> rfl
def checks (v : Car p) :=
  let j := nextLane d v (z.action v)
  let i := d.phase (d.road v) j
  let h := greenB d i
  let a := bit (z.alpha v)
  let b := bit (z.beta v)
  let g := remainingGreen d z.toPlan i
  let r := remainingRed d z.toPlan i
  let t := z.arrival v
  let q := delay d z v j i
  let m := d.bigM
  let ge := (t-g)*h
  let ng := (g+d.loss i+cycle z.toPlan+q-z.duration i-t)*h
  let re := (r+z.duration i-t)*(1-h)
  (-m*a ≤ ge ∧ ge ≤ m*(1-a)) ∧ (-m*(1-a) ≤ ng ∧ ng ≤ m*a) ∧
  ((-m*(1-b) ≤ re ∧ re ≤ m*b) ∧ (1-h ≤ b ∧ b ≤ 1+h)) ∧
  (r+q)*(1-h) ≤ t ∧ run d v ≤ t ∧
  (∀ act : Action, ∀ f ∈ d.ahead v (j+(act.val:ℤ)-1), (if z.action f=act then z.arrival f+d.dischargeHeadway else 0) ≤ t) ∧
  (d.stopDistance v ≤ d.clearDistance ∧ d.enteredRed v=true → z.alpha v=true) ∧
  (0≤t ∧ 0≤t-d.stopDistance v/d.speedLimit)
theorem compare (hd : (gold p).accepts d) : arrival d z v ↔ checks d z v := by
  have e (f : Car p) (a : Action) : (z.arrival f+d.dischargeHeadway)*indicator z.toPlan f a =
      if z.action f=a then z.arrival f+d.dischargeHeadway else 0 := by
    by_cases h : z.action f=a <;> simp [indicator,h]
  dsimp only [arrival,checks]
  simp only [runTime,source,lane,light,queue,e,mul_comm,sub_add_eq_add_sub,← and_imp]
  constructor
  · rintro ⟨t,l,q,a,b,c,w,y,u,h,k,n,m,g,r⟩
    exact ⟨⟨a,b⟩,⟨c,w⟩,⟨⟨y,u⟩,h,k⟩,n,m,r,g,t,l⟩
  · rintro ⟨⟨a,b⟩,⟨c,w⟩,⟨⟨y,u⟩,h,k⟩,n,m,r,g,t,l⟩
    exact ⟨t,l,nonQ d v z hd _ _,a,b,c,w,y,u,h,k,n,m,g,r⟩
def problem (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with accepts := fun d => (gold p).accepts d ∧ coherent d }
-- The source formula uses vehicles arriving from the left for action 2.
-- Restore the direction-to-neighbor convention used by the public interface.
def sides (d : GInput p) : GInput p := {d with gapLeft := d.gapRight,gapRight := d.gapLeft}
def corrected (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with feasible := fun d x => (submitted p).feasible (sides d) x }
def pack (z : Decision p) (g r : Phase → ℝ) := (z.toPlan,z.alpha,z.beta,g,r)
theorem value (g r : Phase → ℝ) :
    (corrected p).value d (pack z g r) = (gold p).value d z := by
  dsimp only [corrected,submitted,gold,WholeReference.model,pack,indicator]
  apply Finset.sum_congr rfl;intro i _
  rcases three (z.action i) with e|e|e <;> norm_num [e,Fin.ext_iff]
theorem fullClaim : ∀ p,PlanGraph.Equivalent (problem p) (corrected p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd z h
    change (gold p).accepts d ∧ coherent d at hd
    change Decision p at z
    have s := h.1
    have c := (cycleEq z.toPlan).mpr ⟨s.2.1,s.2.2.1⟩
    let g := remainingGreen d z.toPlan
    let r := remainingRed d z.toPlan
    have f : form d z.toPlan g r := fun i =>
       ⟨⟨(s.2.2.2 i).2.1,(s.2.2.2 i).2.2.1⟩,(s.2.2.2 i).2.2.2.1,(s.2.2.2 i).2.2.2.2,
         remG d z.toPlan i,remR d z.toPlan hd.1 i⟩
    have a := fun v => (action d z.toPlan v hd.1 hd.2).mp (h.2.2 v).1
    have b := fun v => (compare d v z hd.1).mp (h.2.2 v).2
    refine ⟨pack z g r,?_,rfl,value d z g r⟩
    dsimp only [corrected,submitted,sides,pack]
    refine ⟨c,f,fun v => (a v).1,fun v => (a v).2.1,fun v => (a v).2.2.1,fun v => (a v).2.2.2.1,
      fun v j w => (a v).2.2.2.2 j ⟨⟨w.1,w.2.1⟩,w.2.2⟩,?_,fun v => (b v).1,?_,fun v => (b v).2.2.1,fun v => (b v).2.2.2.1,
      fun v => (b v).2.2.2.2.1,fun v => (b v).2.2.2.2.2.1,fun v => (b v).2.2.2.2.2.2.1,
      fun v => (b v).2.2.2.2.2.2.2⟩
    · intro u
      have e := h.2.1 u
      rw [← sumGap d z.toPlan hd.2 u] at e
      exact e
    · simp only [ge_iff_le,Nat.zero_le,true_and]
      exact fun v => (b v).2.1
  · rintro d hd ⟨x,a,b,g,r⟩ h
    change (gold p).accepts d ∧ coherent d at hd
    let z : Decision p := ⟨x,a,b⟩
    refine ⟨z,?_,rfl,(value d z g r).symm⟩
    dsimp only [corrected,submitted,sides] at h
    obtain ⟨c,f,l,w,m,u,e,t,i,j,k,y,o,q,A,B⟩ := h
    have fm : form d x g r := f
    obtain ⟨rfl,rfl⟩ := times d x hd.1 g r fm
    have cyc := (cycleEq x).mp c
    have nn (i : Phase) : 0 ≤ x.duration i := (hd.2.1 i).trans (fm i).1.1
    refine ⟨⟨?_,cyc.1,cyc.2,fun i => ⟨nn i,(fm i).1.1,(fm i).1.2,(fm i).2.1,(fm i).2.2.1⟩⟩,?_,?_⟩
    · apply Finset.sum_nonneg;intro i _;split
      · exact nn i
      · exact le_rfl
    · intro g;rw [← sumGap d x hd.2 g];exact t g
    · intro v
      simp only [ge_iff_le,Nat.zero_le,true_and] at j
      exact ⟨(action d x v hd.1 hd.2).mpr ⟨l v,w v,m v,u v,fun j h => e v j ⟨h.1.1,h.1.2,h.2⟩⟩,
        (compare d v z hd.1).mpr ⟨i v,j v,k v,y v,o v,q v,A v,B v⟩⟩
end Traffic
end
#print axioms Traffic.compare
#print axioms Traffic.action
#print axioms Traffic.times
#print axioms Traffic.sumGap
#print axioms Traffic.fullClaim

#check Traffic.compare
#check Traffic.action
#check Traffic.times
#check Traffic.sumGap
#check Traffic.fullClaim



noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Traffic
-- The two flags are calculated from the observed world, not independent inputs.
def prepare (d : GInput p) : GInput p := {d with
  targets := fun v => if d.cav v then d.targets v else {d.lane v}
  preSafe := fun v a => decide (safe d v a 0)
  preSpeed := fun v _ => decide (d.speed v ≥ d.changeSpeed)}
def valid (d : GInput p) : Prop :=
  (model p).accepts (prepare d) ∧ (∀ i, 0 ≤ d.minGreen i ∧ 0 ≤ d.maxGreen i) ∧
  (∀ v, d.cav v = true → ∀ j ∈ d.targets v, 1 ≤ j ∧ j ≤ d.lanes (d.road v)) ∧
  (∀ g v, v ∈ d.gapLeft g → d.road v = d.gapRoad g ∧ d.lane v = d.gapLane g + 1) ∧
  (∀ g v, v ∈ d.gapRight g → d.road v = d.gapRoad g ∧ d.lane v = d.gapLane g - 1)
lemma derived (d : GInput p) (h : valid d) : coherent (prepare d) := by
  have pos := h.1.2.2.2.2.2.2.2.2
  have lane (v : Car p) : 1 ≤ d.lane v ∧ d.lane v ≤ d.lanes (d.road v) := (pos v).2
  refine ⟨fun i => (h.2.1 i).1,?_,?_,?_,?_⟩
  · intro v
    refine ⟨(pos v).1,?_⟩
    intro j hj
    by_cases a : d.cav v = true
    · exact h.2.2.1 v a j (by simpa [prepare,a] using hj)
    · have eq : j = d.lane v := by simpa [prepare,a] using hj
      exact eq.symm ▸ lane v
  · intro v a _
    change (decide (safe d v a 0) = true ↔ safe d v a 0) ∧
      (decide (d.speed v ≥ d.changeSpeed) = true ↔ d.speed v ≥ d.changeSpeed)
    simp
  · intro g v hv
    obtain ⟨r,b⟩ := h.2.2.2.1 g v hv
    refine ⟨r,b,?_⟩
    change d.gapLane g ≠ d.lanes (d.gapRoad g)
    have q := (lane v).2
    rw [r] at q; omega
  · intro g v hv
    obtain ⟨r,b⟩ := h.2.2.2.2 g v hv
    refine ⟨r,b,?_⟩
    change d.gapLane g ≠ 1
    have q := (lane v).1
    omega
def baseline (p : GParam) := {model p with
  accepts := valid
  feasible := fun d x => (model p).feasible (prepare d) x
  value := fun d x => (model p).value (prepare d) x}
def entry (p : GParam) := {submitted p with
  feasible := fun d x => (submitted p).feasible (sides (prepare d)) x
  value := fun d x => (submitted p).value (sides (prepare d)) x}
theorem result (p : GParam) : PlanGraph.Equivalent (baseline p) (entry p) ∧
    ∀ d : GInput p, sides (sides d) = d := by
  refine ⟨⟨rfl,?_⟩,fun _ => rfl⟩
  intro d hd x v
  exact (Traffic.fullClaim p).2 (prepare d) ⟨hd.1,derived d hd⟩ x v
end R15
end
#check R15.result
#print axioms R15.result
