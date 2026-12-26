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
open private WholeReference.bit WholeReference.trucksUsing WholeReference.mountedCount WholeReference.launchCount WholeReference.arrivals from WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev b := WholeReference.bit
theorem bz (a : Bool) : (if a then (1:ℝ) else 0) = 0 ↔ a = false := by
  cases a <;> norm_num
theorem bf {a : Bool} : ¬a = true ↔ a = false := Bool.eq_false_iff.symm
theorem filterSeq (d : GInput p) (x : GPlan p)
    (inactive : ∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false)
    (i : I p) :
    (∑ j,if d.eligible j then (if x.sequence i j then (1:ℝ) else 0) else 0) =
      ∑ j,b (x.sequence i j) := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next h => rw [(inactive i j (bf.mp h)).2];rfl
theorem filterQty (d : GInput p) (x : GPlan p)
    (inactive : ∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false)
    (i : I p) :
    (∑ j,if d.eligible j then d.demand j*(if x.delivery i j then (1:ℝ) else 0) else 0) =
      ∑ j,d.demand j*b (x.delivery i j) := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next h => simp [(inactive i j (bf.mp h)).1,b,WholeReference.bit]

def absent (d : GInput p) (x : GPlan p) : Prop :=
  ∀ i j, d.arc (some i) j = false → x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j ≤
      d.mDrive i j * (1 - WholeReference.trucksUsing x (some i) j)

theorem same (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x ∧ absent d x := by
  dsimp only [gold,model,submitted]
  simp only [bz,bf]
  constructor
  · rintro ⟨ar,off,one,out,flow,energy,launch,bal,pair,seq,fan,load,cap,dep,drive,fly,link,dwell,clock,equip⟩
    simp only [filterSeq d x off,filterQty d x off]
    refine ⟨⟨?_,fun i j e => (off i j e).1,?_,one,fun k => (out k).1,fun v k => flow k v,energy,
      fun i k => launch k i,fun k => (out k).2,equip,bal,
      fun i j q => ((pair i j q.2).1 q.1).1,fun i j q => (pair i j q.2).2 q.1,
      fun l i j q => ((pair i j q.2).1 q.1).2.1 l,fun i j q => ((pair i j q.2).1 q.1).2.2,
      seq,fan,load,cap,dep,fun i j _ => drive i j,fun i j h => (fly i j h).1,
      fun l i j q => link l i j q.1 q.2,dwell,fun i j h => (fly i j h).2,clock⟩,
      fun i j _ => drive i j⟩
    · exact fun i j k e => bf.mp (fun t => bf.mpr e (ar k i j t))
    · intro i j e
      by_contra n
      exact bf.mpr (off i j (bf.mp n)).2 e
  · rintro ⟨⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩,extra⟩
    have inactive (i j : I p) (e : d.eligible j = false) :
        x.delivery i j = false ∧ x.sequence i j = false :=
      ⟨off i j e,bf.mp (fun w => bf.mpr e (eligible i j w))⟩
    simp only [filterSeq d x inactive,filterQty d x inactive] at seq fan load
    refine ⟨?_,inactive,one,fun k => ⟨out k,mounted k⟩,fun k v => flow v k,energy,fun k i => launch i k,bal,
       fun i j e => ⟨fun h => ⟨pa i j ⟨h,e⟩,fun l => pc l i j ⟨h,e⟩,pd i j ⟨h,e⟩⟩,
       fun h => pb i j ⟨h,e⟩⟩,seq,fan,load,cap,dep,?_,fun i j h => ⟨fly i j h,back i j h⟩,
       fun l i j u v => link l i j ⟨u,v⟩,dwell,clock,equip⟩
    · intro k i j e
      by_contra n
      exact bf.mpr (ar i j k (bf.mp n)) e
    · intro i j
      by_cases q : d.arc (some i) j = true
      · exact drive i j q
      · exact extra i j (bf.mp q)

theorem cost (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  apply congrArg₂ (·+·) _ rfl
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next n =>
    have e : WholeReference.trucksUsing x i j = 0 :=
        Finset.sum_eq_zero (fun k _ => (bz _).mpr (bf.mp (fun z => n (h.1 k i j z))))
    rw [e,mul_zero]

def certified (d : GInput p) : Prop :=
  ∀ i j,d.arc (some i) j = false →
    ∃ l,d.arc (some i) l = true ∧ 0 ≤ d.mDrive i l ∧
      d.deadline l + d.mDrive i l - d.truckTime (some i) l + d.truckTime (some i) j ≤ d.mDrive i j

theorem redundant (d : GInput p) (x : GPlan p) (cert : certified d)
    (h : (submitted p).feasible d x) : absent d x := by
  dsimp only [submitted] at h
  obtain ⟨ar,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,drive,_,_,_,_,clock⟩ := h
  intro i j e
  obtain ⟨l,a,m,bound⟩ := cert i j e
  have use0 : WholeReference.trucksUsing x (some i) j = 0 :=
    Finset.sum_eq_zero (fun k _ => ar _ _ k (bf.mpr e))
  rw [use0,sub_zero,mul_one]
  have q := drive i l a
  have use : 0 ≤ WholeReference.trucksUsing x (some i) l := by
    unfold WholeReference.trucksUsing
    apply Finset.sum_nonneg
    intro k _
    unfold WholeReference.bit
    split <;> norm_num
  have tight := mul_le_of_le_one_right m (sub_le_self (1:ℝ) use)
  have le := q.trans tight
  linarith only [bound,le,(clock j).1,(clock l).2]

def scope (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ certified d}

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (scope p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,((same d x).mp h).1,rfl,(cost d x h).symm⟩
  · intro d hd x h
    have q := (same d x).mpr ⟨h,redundant d x hd.2 h⟩
    exact ⟨x,q,rfl,cost d x q⟩

-- Wide-interface diagnostic. The only undersized coefficient is attached to
-- a road outside A. It is not evidence of a violation when valid relaxation
-- bounds over all node pairs are required.
namespace MissingRoad
abbrev p0 : GParam := ⟨2,1,1⟩
def edge : V p0 → V p0 → Bool
  | none, some i => decide (i = 0)
  | some i, none => decide (i = 1)
  | some i, some j => decide (i = 0 ∧ j = 1)
  | _,_ => false
def dat (m : ℝ) : GInput p0 where
  arc := edge
  eligible := fun _ => false
  energyOK := fun _ _ => false
  truckTime := fun i j => if i=j then 0 else 1
  flightTime := fun _ _ => 1
  truckService := fun _ => 2
  droneService := fun _ => 1
  prep := 1
  demand := fun _ => 1
  droneWeight := 1
  truckCap := 2
  mountCap := 1
  deadline := fun _ => 10
  mCount := 100
  mFanout := 100
  mLoad := fun _ => 100
  mDepart := fun _ => 100
  mDrive := fun i j => if i = 1 ∧ j = some 0 then m else 100
  mFlight := fun _ _ => 100
  mSequence := fun _ _ _ => 100
  mReturn := fun _ _ => 100
def route : GPlan p0 where
  drive := fun _ => edge
  mounted := fun _ _ => false
  launch := fun _ _ => false
  delivery := fun _ _ => false
  sequence := fun _ _ => false
  allocated := fun _ _ => 1
  time := fun i => i.elim 7 (fun j => if j=0 then 1 else 4)
  dwell := fun _ => 2

theorem optAll {f : Option (Fin 2) → Prop} :
    (∀ i,f i) ↔ f none ∧ f (some 0) ∧ f (some 1) := by
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨a,b,c⟩ (_|i)
    · exact a
    · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact b
      · exact c
theorem optSum (f : Option (Fin 2) → ℝ) :
    (∑ i, f i) = f none + (f (some 0)+f (some 1)) := by
  have u : (Finset.univ : Finset (Option (Fin 2))) = {none,some 0,some 1} := by decide
  rw [u,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]

theorem valid (m : ℝ) : (gold p0).accepts (dat m) := by
  change ∀ i : Option (Fin 2),edge i i = false
  rw [optAll]
  decide

theorem schedule (m : ℝ) : (submitted p0).feasible (dat m) route := by
  dsimp only [submitted,dat,route,p0,I,K,V,D]
  simp only [optAll,optSum,Fin.sum_univ_one,Fin.sum_univ_two]
  norm_num [optAll,optSum,Fin.sum_univ_two,Fin.sum_univ_one,Fin.forall_fin_two,
    Fin.forall_fin_succ,edge,Option.elim,p0]

theorem safe : (gold p0).feasible (dat 100) route := by
  apply (same _ _).mpr
  refine ⟨schedule _,?_⟩
  unfold absent WholeReference.trucksUsing
  norm_num [dat,route,p0,I,K,V,Fin.sum_univ_one,optAll,Fin.forall_fin_succ,edge,Option.elim,WholeReference.bit]

theorem noGold (x : GPlan p0) (h : (gold p0).feasible (dat 4) x) : False := by
  obtain ⟨roads,off,one,_,_,_,_,_,_,_,_,_,_,_,drive,_,_,stops,_⟩ := h
  have visit (i : I p0) : (∑ k,WholeReference.arrivals x k (some i)) = 1 := by
    have no : (∑ j,WholeReference.bit (x.delivery j i)) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [(off j i rfl).1];rfl)
    have q := one i
    rw [no,add_zero] at q
    exact q
  have dwell (i : I p0) := (stops i).2
  have low (i : I p0) : 2 ≤ x.dwell i := by
    have q := dwell i
    rw [visit,mul_one] at q
    exact q
  have no (i j : V p0) (e : edge i j = false) : x.drive 0 i j = false :=
    Bool.eq_false_iff.mpr (fun a => Bool.noConfusion (e.symm.trans (roads 0 i j a)))
  have via : WholeReference.trucksUsing x (some 0) (some 1) = 1 := by
    have q := visit 1
    simp only [WholeReference.arrivals,V,K,I,p0,optSum,Fin.sum_univ_one] at q
    rw [no none (some 1) rfl,no (some 1) (some 1) rfl] at q
    simp only [WholeReference.bit,Bool.false_eq_true,if_false,add_zero,zero_add] at q
    simp only [WholeReference.trucksUsing,K,p0,Fin.sum_univ_one]
    exact q
  have back : WholeReference.trucksUsing x (some 1) (some 0) = 0 := by
    simp only [WholeReference.trucksUsing,K,p0,Fin.sum_univ_one]
    rw [no (some 1) (some 0) rfl];rfl
  have go := drive 0 (some 1)
  have rev := drive 1 (some 0)
  rw [via] at go
  rw [back] at rev
  norm_num [dat] at go rev
  linarith only [low 0,low 1,go,rev]

theorem discrepancy : ¬ PlanGraph.Equivalent (gold p0) (submitted p0) := by
  apply PlanGraph.candOnly (a := gold p0) (b := submitted p0) (dat 4) route (valid 4) (schedule 4)
  rintro ⟨x,h,_⟩
  exact noGold x h
end MissingRoad

-- The plan records downtime even at a drone-only customer. An arbitrarily
-- large waiting slack at that customer is never needed at an optimum.
namespace Minimized
def bounds (d : GInput p) (H : I p → ℝ) :=
  ∀ i, d.deadline (some i) ≤ H i ∧ 0 ≤ d.truckService i ∧
    d.deadline (some i) + d.truckService i ≤ H i ∧
    (∀ j, d.eligible j = true →
      d.deadline (some j) + d.droneService j + d.flightTime j i ≤ H i ∧ 0 ≤ d.mReturn i j) ∧
    ∀ j, d.arc (some i) j = false → H i + d.truckTime (some i) j ≤ d.mDrive i j
def trim (x : GPlan p) (H : I p → ℝ) : GPlan p :=
  {x with dwell := fun i => min (x.dwell i) (H i - x.time (some i))}
theorem decrease (x : GPlan p) (H : I p → ℝ) (i : I p) : (trim x H).dwell i ≤ x.dwell i :=
  min_le_left _ _
theorem bridge (d : GInput p) (H : I p → ℝ) (hb : bounds d H) (x : GPlan p)
    (h : (submitted p).feasible d x) : (gold p).feasible d (trim x H) := by
  dsimp only [submitted] at h
  obtain ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩ := h
  apply (same d _).mpr
  constructor
  · refine ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,?_,fly,link,?_,?_,clock⟩
    · intro i j a
      apply le_trans _ (drive i j a)
      exact sub_le_sub_right (add_le_add_right (add_le_add_left (decrease x H i) _) _) _
    · intro i
      have hi := hb i
      have low := (clock (some i)).2
      have nn : 0 ≤ ∑ j, (if x.delivery j i then (1:ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro j _
        split <;> norm_num
      have sum : (∑ k, ∑ r, if x.drive k r (some i) then (1:ℝ) else 0) ≤ 1 := by
        linarith only [one i,nn]
      have mul := mul_le_of_le_one_right hi.2.1 sum
      exact ⟨le_min (dwell i).1 (sub_nonneg.mpr (low.trans hi.1)),
        le_min (dwell i).2 (mul.trans (by linarith only [low,hi.2.2.1]))⟩
    · intro i j a
      have r := (hb i).2.2.2.1 j a
      have nn := mul_nonneg r.2 (show 0 ≤ 1 - (if x.delivery i j then (1:ℝ) else 0) by split <;> norm_num)
      simp only [trim]
      rcases le_total (x.dwell i) (H i - x.time (some i)) with t|t
      · rw [min_eq_left t]; exact back i j a
      · rw [min_eq_right t]; linarith only [r.1,(clock (some j)).2,nn]
  · intro i j e
    have zz : WholeReference.trucksUsing (trim x H) (some i) j = 0 :=
      Finset.sum_eq_zero (fun k _ => ar _ _ k (bf.mpr e))
    rw [zz,sub_zero,mul_one]
    have ub : (trim x H).dwell i ≤ H i - x.time (some i) := min_le_right _ _
    change x.time (some i)+(trim x H).dwell i + d.truckTime (some i) j - x.time j ≤ _
    linarith only [(hb i).2.2.2.2 j e,ub,(clock j).1]

theorem improves (d : GInput p) (x : GPlan p) (H : I p → ℝ) :
    (submitted p).value d (trim x H) ≤ (submitted p).value d x := by
  dsimp only [submitted,trim]
  exact add_le_add_left (Finset.sum_le_sum (fun i _ => decrease x H i)) _
theorem forced (d : GInput p) (x : GPlan p) (H : I p → ℝ)
    (h : (submitted p).value d x ≤ (submitted p).value d (trim x H)) : trim x H = x := by
  have eq : (trim x H).dwell = x.dwell := by
    funext i
    by_contra ne
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => decrease x H j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (decrease x H i) ne⟩
    dsimp only [submitted,trim] at h
    exact lt.not_le (le_of_add_le_add_left h)
  exact congrArg (fun f => {x with dwell := f}) eq

def best (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) (d : GInput p) (z : m.Raw d) :=
  m.feasible d z ∧ ∀ y, m.feasible d y → m.value d z ≤ m.value d y
theorem optimum (d : GInput p) (H : I p → ℝ) (hb : bounds d H) (x : GPlan p) :
    best (gold p) d x ↔ best (submitted p) d x := by
  constructor
  · rintro ⟨a,lo⟩
    refine ⟨((same d x).mp a).1,?_⟩
    intro y h
    have f := bridge d H hb y h
    have u := lo (trim y H) f
    rw [cost d x a,cost d _ f] at u
    exact u.trans (improves d y H)
  · rintro ⟨a,lo⟩
    have f := bridge d H hb x a
    have eq := forced d x H (lo (trim x H) ((same d _).mp f).1)
    rw [eq] at f
    refine ⟨f,?_⟩
    intro y h
    rw [cost d x f,cost d y h]
    exact lo y ((same d y).mp h).1
theorem bestGraph (p : GParam) :
    PlanGraph.Equivalent
      {gold p with accepts := (fun d => (gold p).accepts d ∧ ∃ H, bounds d H), feasible := best (gold p)}
      {submitted p with feasible := best (submitted p)} := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d ⟨_,H,hb⟩ x h
    exact ⟨x,(optimum d H hb x).mp h,rfl,(cost d x h.1).symm⟩
  · rintro d ⟨_,H,hb⟩ x h
    have u := (optimum d H hb x).mpr h
    exact ⟨x,u,rfl,cost d x u.1⟩
-- For a fixed dispatch the vehicle service and all flight returns
-- (even unselected ones) give an exact set of lower bounds on dwell.
def need (d : GInput p) (x : GPlan p) (i : I p) : Set ℝ := {v | v=0 ∨
   v=d.truckService i*(∑ k,∑ r,if x.drive k r (some i) then (1:ℝ) else 0) ∨
   ∃ j,d.eligible j=true ∧ v=x.time (some j)+d.droneService j+d.flightTime j i-x.time (some i)-
        d.mReturn i j*(1-(if x.delivery i j then (1:ℝ) else 0))}
def dwellLimit (d : GInput p) (x : GPlan p) (i : I p) := sSup (need d x i)
def departure (d : GInput p) (x : GPlan p) (i : I p) := x.time (some i)+dwellLimit d x i
def allowance (d : GInput p) (x : GPlan p) := ∀ i j,d.arc (some i) j=false →
    ∀ v ∈ need d x i, x.time (some i) + v + d.truckTime (some i) j - x.time j ≤ d.mDrive i j
theorem least (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
   ∀ i, IsLUB (need d x i) (dwellLimit d x i) ∧ dwellLimit d x i ≤ x.dwell i := by
  dsimp only [submitted] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dv,bk,_⟩ := h
  intro i
  have e : x.dwell i ∈ upperBounds (need d x i) := by
    rintro y (rfl|rfl|⟨j,u,rfl⟩)
    · exact (dv i).1
    · exact (dv i).2
    · linarith only [bk i j u]
  have hn : (need d x i).Nonempty := ⟨0,Or.inl rfl⟩
  exact ⟨isLUB_csSup hn ⟨_,e⟩,csSup_le hn e⟩
theorem canTrim (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (gold p).feasible d (trim x (departure d x)) ↔ allowance d x := by
  have u := least d x h
  have e (i) : (trim x (departure d x)).dwell i = dwellLimit d x i := by
    simp [trim,departure,min_eq_right (u i).2]
  dsimp only [submitted] at h
  obtain ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩ := h
  have zz (i j) (g : d.arc (some i) j=false) : WholeReference.trucksUsing (trim x (departure d x)) (some i) j = 0 :=
      Finset.sum_eq_zero (fun k _ => ar _ _ k (bf.mpr g))
  rw [same]
  constructor
  · intro hx i j g v hv
    have l := hx.2 i j g
    rw [zz i j g,sub_zero,mul_one,e] at l
    dsimp only [trim] at l
    linarith only [l,(u i).1.1 hv]
  intro q
  constructor
  · refine ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,?_,fly,link,?_,?_,clock⟩
    · intro i j a
      apply le_trans _ (drive i j a)
      exact sub_le_sub_right (add_le_add_right (add_le_add_left (decrease x _ i) _) _) _
    · intro i;rw [e]
      exact ⟨(u i).1.1 (Or.inl rfl),(u i).1.1 (Or.inr (Or.inl rfl))⟩
    · intro i j a
      have q1 := (u i).1.1 (show x.time (some j)+d.droneService j+d.flightTime j i-x.time (some i)-
        d.mReturn i j*(1-(if x.delivery i j then (1:ℝ) else 0)) ∈ need d x i from Or.inr (Or.inr ⟨j,a,rfl⟩))
      rw [e];dsimp only [trim];linarith only [q1]
  · intro i j g
    rw [zz i j g,sub_zero,mul_one,e]
    have b : dwellLimit d x i ≤ d.mDrive i j+x.time j-d.truckTime (some i) j-x.time (some i) := by
      apply (u i).1.2
      intro v hv;linarith only [q i j g v hv]
    dsimp only [trim];linarith
def validSlack (d : GInput p) := ∀ x,(submitted p).feasible d x → allowance d x
theorem exactBounds (d : GInput p) (h : validSlack d) (x : GPlan p) :
    best (gold p) d x ↔ best (submitted p) d x := by
  have step := fun a w => (canTrim d a w).mpr (h a w)
  constructor
  · rintro ⟨a,lo⟩
    refine ⟨((same d x).mp a).1,?_⟩
    intro y b
    have f := step y b
    have u := lo _ f
    rw [cost d x a,cost d _ f] at u
    exact u.trans (improves d y _)
  · rintro ⟨a,lo⟩
    have f := step x a
    have eq := forced d x _ (lo _ ((same d _).mp f).1)
    rw [eq] at f
    refine ⟨f,?_⟩
    intro y g
    rw [cost d x f,cost d y g]
    exact lo y ((same d y).mp g).1
end Minimized


end
#print axioms MissingRoad.safe
#print axioms MissingRoad.valid
#print axioms MissingRoad.schedule
#print axioms MissingRoad.noGold
#print axioms MissingRoad.discrepancy
#print axioms same
#print axioms cost
#print axioms redundant
#print axioms Minimized.bridge
#print axioms Minimized.optimum
#print axioms Minimized.bestGraph
#print axioms fullClaim







#print axioms Minimized.canTrim
#print axioms Minimized.exactBounds

#check MissingRoad.safe
#check MissingRoad.valid
#check MissingRoad.schedule
#check MissingRoad.noGold
#check MissingRoad.discrepancy
#check same
#check cost
#check redundant
#check Minimized.bridge
#check Minimized.optimum
#check Minimized.bestGraph
#check fullClaim
#check Minimized.canTrim
#check Minimized.exactBounds
