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
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Electric
open WholeReference
open scoped BigOperators
variable {p : GParam}
def pick {p : Parameter} (r : R p) : N p := .inl (r,false)
def dropOff {p : Parameter} (r : R p) : N p := .inl (r,true)
def station {p : Parameter} (c : C p) : N p := .inr (.inl c)
def isPassenger {p : Parameter} : N p → Bool | .inl _ => true | _ => false
def isPickup {p : Parameter} : N p → Bool | .inl (_,b) => !b | _ => false
def isDrop {p : Parameter} : N p → Bool | .inl (_,b) => b | _ => false
def isStation {p : Parameter} : N p → Bool | .inr (.inl _) => true | _ => false
def isStart {p : Parameter} : N p → Bool | .inr (.inr (.inl _)) => true | _ => false
def isEnd {p : Parameter} : N p → Bool | .inr (.inr (.inr _)) => true | _ => false
def bit (b : Bool) : ℝ := if b then 1 else 0
def origin {p : Parameter} (d : Input p) (k : K p) : N p := .inr (.inr (.inl (d.fromDepot k)))
def dest {p : Parameter} (d : Input p) (k : K p) : N p := .inr (.inr (.inr (d.toDepot k)))
def flow {p : Parameter} (x : Plan p) (i j : N p) (k : K p) := bit (x.drive i j k)
def inbound {p : Parameter} (x : Plan p) (j : N p) (k : K p) (allow : N p → Bool) :=
  ∑ i : N p, if allow i then flow x i j k else 0
def outbound {p : Parameter} (x : Plan p) (i : N p) (k : K p) (allow : N p → Bool) :=
  ∑ j : N p, if allow j then flow x i j k else 0
def radius (x center m : ℝ) : Prop := center-m ≤ x ∧ x ≤ center+m
def routing {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, x.drive i i k = false) ∧
  (∀ i k, (isPassenger i || isStation i) = true → (∑ j, flow x i j k) = ∑ j, flow x j i k) ∧
  (∀ r, (∑ k, inbound x (pick r) k (fun i => !isEnd i)) = 1 ∧
        (∑ k, inbound x (dropOff r) k isPassenger) = 1) ∧
  (∀ c k, inbound x (station c) k (fun i => isDrop i || isStation i || isStart i) ≤ 1) ∧
  (∀ k, let ent := inbound x (dest d k) k (fun i => isDrop i || isStation i || decide (i = origin d k))
        let ext := outbound x (origin d k) k (fun j => isPickup j || isStation j || decide (j = dest d k))
        ent ≤ 1 ∧ ext ≤ 1 ∧ ent = ext) ∧
  (∀ r k, outbound x (pick r) k isPassenger = inbound x (dropOff r) k
     (fun i => isPassenger i && decide (i ≠ pick r ∧ i ≠ dropOff r))) ∧
  (∀ i j k, ((isStart j || isEnd j) = true ∧ j ≠ dest d k) ∨
    ((isStart i || isEnd i) = true ∧ i ≠ origin d k) → x.drive i j k = false) ∧
  (∀ c e k, d.physicalStation c = d.physicalStation e → x.drive (station c) (station e) k = false)
def timing {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, 0 ≤ x.time i k ∧ d.early i ≤ x.time i k ∧ x.time i k ≤ d.late i) ∧
  (∀ r, 0 ≤ x.excessRide r ∧ ∀ k, let a := pick r; let b := dropOff r
    x.time a k+d.service a+d.direct r ≤ x.time b k ∧
    x.time b k+d.service b-x.time a k-d.service a ≤ d.rideLimit r ∧
    x.time b k-x.time a k-d.service a-d.direct r ≤ x.excessRide r) ∧
  (∀ i j k, i ≠ j → x.time i k+d.transit i j+d.service i-d.bigM*(1-flow x i j k) ≤ x.time j k)
def charges {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ c k, let i := station c
         let start := x.charging c k false
         let finish := x.charging c k true
         x.time i k+d.service i ≤ start ∧ start ≤ finish ∧
         0 ≤ (∑ m, (x.contribution c k true m - x.contribution c k false m)) ∧
         (∀ j, i ≠ j → (isPickup j || isEnd j || isStation j) = true →
           finish ≤ x.time j k-d.transit i j+d.bigM*(1-flow x i j k)) ∧
         ∀ edge, let time := x.charging c k edge
                 0 ≤ time ∧ (∑ m, bit (x.period c k edge m)) = inbound x i k (fun j => !isEnd j) ∧
                 ∀ m, let activePeriod := bit (x.period c k edge m)
                      let slack := d.bigM*(1-activePeriod)
                      let lower := d.priceBoundary m.castSucc
                      let upper := d.priceBoundary m.succ
                      let fee := x.contribution c k edge m
                      lower-slack ≤ time ∧ time ≤ upper+slack ∧
                      radius fee (d.slope m*time+d.intercept m) slack ∧ radius fee 0 (d.bigM*activePeriod) ∧
                      0 ≤ fee ∧ fee ≤ d.slope m*upper + d.intercept m
def resources {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, 0 ≤ x.load i k ∧ x.load i k ≤ d.capacity ∧
    (isPassenger i = false → x.load i k = 0) ∧ 0 ≤ x.battery i k) ∧
  (∀ k, d.reserve k ≤ x.battery (dest d k) k ∧ x.battery (origin d k) k = d.initialBattery k) ∧
  (∀ i j k, i ≠ j → isStart j = false →
    let m := d.bigM*(1-flow x i j k)
    (isEnd i = false → radius (x.load j k) (x.load i k + d.loadChange i) m) ∧
    (isStation i = false → radius (x.battery j k) (x.battery i k-d.consumption i j) m)) ∧
  (∀ c k, let i := station c
          let charge := d.chargeRate*(x.charging c k true-x.charging c k false)
          x.battery i k + charge ≤ d.batteryCapacity ∧
          ∀ j, j ≠ i → isStart j = false → isDrop j = false →
            radius (x.battery j k) (x.battery i k - d.consumption i j + charge) (d.bigM*(1-flow x i j k)))


def P (i : N p) := ∃ r : R p, i = pick r
def D (i : N p) := ∃ r : R p, i = dropOff r
def A (i : N p) := ∃ a : Fin p.startDepots, Sum.inr (Sum.inr (Sum.inl a)) = i
def B (i : N p) := ∃ b : Fin p.endDepots, Sum.inr (Sum.inr (Sum.inr b)) = i
def S (i : N p) := ∃ c : C p, i = station c
def Pass (i : N p) := P i ∨ D i
theorem l0 (i : N p) : (isPassenger i || isStation i) = true ↔ ¬(A i ∨ B i) := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l1 (i : N p) : (!isEnd i) = true ↔ ¬ B i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l2 (i : N p) : isPassenger i = true ↔ Pass i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l3 (i : N p) : (isDrop i || isStation i || isStart i) = true ↔ ¬(B i ∨ P i) := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l4 (d : Input p) (k : K p) (i : N p) : (isDrop i || isStation i || decide (i = origin d k)) = true ↔ i = origin d k ∨ ¬ ((P i ∨ B i) ∨ A i) := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l5 (d : Input p) (k : K p) (i : N p) : (isPickup i || isStation i || decide (i = dest d k)) = true ↔ i = dest d k ∨ ¬ ((D i ∨ B i) ∨ A i) := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l6 (i : N p) : (isStart i || isEnd i) = true ↔ A i ∨ B i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l7 (i : N p) : (isPickup i || isEnd i || isStation i) = true ↔ ¬ A i ∧ ¬ D i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l8 (i : N p) : isPassenger i = false ↔ ¬ Pass i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l9 (i : N p) : isStart i = false ↔ ¬ A i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l10 (i : N p) : isEnd i = false ↔ ¬ B i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l11 (i : N p) : isStation i = false ↔ ¬ S i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]
theorem l12 (i : N p) : isDrop i = false ↔ ¬ D i := by
  rcases i with ⟨r,(_|_)⟩ | c | a | b <;>
    simp [isPassenger,isStation,isPickup,isDrop,isStart,isEnd,A,B,S,Pass,P,D,pick,dropOff,station,origin,dest]

theorem lin (a b m : ℝ) : radius a b m ↔ |a-b| ≤ m := by
  rw [radius,abs_le]
  constructor <;> rintro ⟨e,f⟩ <;> constructor <;> linarith
theorem zeroBit (a : Bool) : bit a = 0 ↔ a = false := by cases a <;> simp [bit]
theorem pair (x : Plan p) (diag : ∀ i k, x.drive i i k = false) (r : R p) (k : K p) :
    inbound x (dropOff r) k (fun i => isPassenger i && decide (i ≠ pick r ∧ i ≠ dropOff r)) =
      ∑ i : N p, if Pass i ∧ i ≠ pick r then flow x i (dropOff r) k else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = dropOff r
  · subst i
    simp [flow,diag,bit]
  · simp [he, l2]
theorem batteryShift (a b c : ℝ) : a-(b-c)=a-b+c := by ring

def gate (b : Prop) (t : ℝ) : ℝ := if b then t else 0
theorem canonicalIf (b : Prop) [Decidable b] (a : Bool) : (if b then (if a then (1:ℝ) else 0) else 0) = gate b (if a then 1 else 0) := by
  unfold gate
  by_cases h : b <;> simp [h]
theorem fw (d : Input p) (x : Plan p) (h : (gold p).feasible d x) : (submitted p).feasible d x := by
  change routing d x ∧ timing d x ∧ charges d x ∧ resources d x at h
  obtain ⟨⟨a,b,c,e,f,g,i,j⟩,⟨t,u,v⟩,w,⟨z,za,zb,zc⟩⟩ := h
  simp only [pair x a] at g
  simp only [inbound,outbound,l0,l1,l2,l3,l4,l5,l6] at b c e f g i
  simp only [charges,inbound,l1,l7] at w
  simp only [l8,l9,l10,l11,l12] at z zb zc
  simp only [flow,bit,canonicalIf] at c e f g w
  unfold submitted
  simp only [flow,bit,canonicalIf]
  refine ⟨fun k y => (zeroBit _).2 (a y k), fun k y h => (b y k h).symm,
    fun r => (c r).1,fun r => (c r).2,fun k y => e y k,fun k => ⟨(f k).2.2,(f k).2.1⟩,
    fun k r => g r k,fun k y l h => (zeroBit _).2 (i y l k (.inl h)),
    fun k y l h => (zeroBit _).2 (i y l k (.inr h)),fun k y l h => (zeroBit _).2 (j y l k h),
    fun k y => ⟨max_le (t y k).2.1 (t y k).1,(t y k).2.2⟩,?_,?_,
    fun k y => ⟨(w y k).1,(w y k).2.1⟩,fun k y q => ((w y k).2.2.2.2 q).2.1,?_,?_,
    fun k y => (w y k).2.2.1,?_,fun k y => ⟨⟨(z y k).1,(z y k).2.1⟩,(z y k).2.2.1⟩,
    fun k y l h => (w y k).2.2.2.1 l (Ne.symm h.1) h.2,?_,?_,fun k y => (zc y k).1,
    fun k => ⟨(za k).2,(za k).1⟩,fun k y q => ((w y k).2.2.2.2 q).1⟩
  · intro k r
    obtain ⟨h₁,h₂,h₃⟩ := (u r).2 k
    refine ⟨?_,?_,h₃,(u r).1⟩ <;> simp only [pick,dropOff] at h₁ h₂ <;> linarith only [h₁,h₂]
  · intro k y l h
    rw [add_right_comm]
    exact v y l k h
  · intro k y q m
    have ht := ((w y k).2.2.2.2 q).2.2 m
    exact ⟨ht.1,ht.2.1⟩
  · intro k y q m
    have ht := (((w y k).2.2.2.2 q).2.2 m).2.2
    exact ⟨(lin _ _ _).1 ht.1,⟨ht.2.2.1, by simpa only [zero_add] using ht.2.1.2⟩,ht.2.2.2⟩
  · intro k y l h
    rw [sub_sub]
    exact (lin _ _ _).1 ((zb y l k h.2.2 h.2.1).1 h.1)
  · intro k y l
    refine ⟨(z y k).2.2.2, fun h => ?_⟩
    rw [← batteryShift]
    exact (lin _ _ _).1 ((zb y l k h.2.2 h.2.1).2 h.1)
  · intro k y l h
    rw [← batteryShift,sub_sub]
    exact (lin _ _ _).1 ((zc y k).2 l h.1 h.2.1 h.2.2)

theorem bw (d : Input p) (x : Plan p) (h : (submitted p).feasible d x) : (gold p).feasible d x := by
  change routing d x ∧ timing d x ∧ charges d x ∧ resources d x
  unfold submitted at h
  simp only [canonicalIf] at h
  obtain ⟨a,b,c,e,f,g,i,j,l,m,n,o,q,r,s,t,u,v,w,y,z,za,zb,zc,zd,ze⟩ := h
  have diag : ∀ i k, x.drive i i k = false := fun i k => (zeroBit _).1 (a k i)
  simp only [routing,pair x diag]
  simp only [timing,charges,resources,inbound,outbound,l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12]
  simp only [flow,bit,canonicalIf]
  refine ⟨⟨diag, fun y k h => (b k y h).symm, fun h => ⟨c h,e h⟩, fun y k => f k y,
    fun k => ⟨(g k).1.trans_le (g k).2,(g k).2,(g k).1⟩,fun r k => i k r,?_,
    fun y z k h => (zeroBit _).1 (m k y z h)⟩,
    ⟨fun y k => ⟨(le_max_right _ _).trans (n k y).1,(le_max_left _ _).trans (n k y).1,(n k y).2⟩,?_,?_⟩,
    ?_,⟨fun l k => ⟨(y k l).1.1,(y k l).1.2,(y k l).2,(za k l l).1⟩,
    fun k => ⟨(zd k).2,(zd k).1⟩,?_,?_⟩⟩
  · rintro a b k (h|h)
    · exact (zeroBit _).1 (j k a b h)
    · exact (zeroBit _).1 (l k a b h)
  · intro r
    constructor
    · by_cases h : Nonempty (K p)
      · exact (o (Classical.choice h) r).2.2.2
      · haveI : IsEmpty (K p) := not_nonempty_iff.mp h
        have h0 := c r
        simp at h0
    · intro k
      obtain ⟨h₁,h₂,h₃,h₄⟩ := o k r
      refine ⟨?_,?_,h₃⟩ <;> simp only [pick,dropOff] <;> linarith only [h₁,h₂]
  · intro y l k h
    rw [add_right_comm]
    exact q k y l h
  · intro y k
    refine ⟨(r k y).1,(r k y).2,v k y,fun l h ht => z k y l ⟨h.symm,ht⟩,?_⟩
    intro b
    refine ⟨ze k y b,s k y b,?_⟩
    intro m
    have h := u k y b m
    refine ⟨(t k y b m).1,(t k y b m).2,(lin _ _ _).2 h.1,?_,h.2.1.1,h.2.2⟩
    have e := h.2.1
    unfold radius
    constructor <;> linarith only [e.1,e.2]
  · intro i j k h h'
    constructor
    · intro hx
      apply (lin _ _ _).2
      rw [← sub_sub]
      exact w k i j ⟨hx,h',h⟩
    · intro hx
      apply (lin _ _ _).2
      rw [batteryShift]
      exact (za k i j).2 ⟨hx,h',h⟩
  · intro c k
    refine ⟨zc k c,?_⟩
    intro j h h' h''
    apply (lin _ _ _).2
    rw [← sub_sub,batteryShift]
    exact zb k c j ⟨h,h',h''⟩
end Electric
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,Electric.fw d x hx,rfl,rfl⟩
  · exact fun d h x hx => ⟨x,Electric.bw d x hx,rfl,rfl⟩
end
#print axioms effective

theorem reviewedBoth (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := effective p
#print axioms reviewedBoth

#check reviewedBoth

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := reviewedBoth
#print axioms R13exact
#check R13exact
#check effective
#check reviewedBoth
