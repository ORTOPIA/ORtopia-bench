import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
noncomputable section
open Classical
set_option maxRecDepth 4500

namespace TrainScope
-- Two OD pairs, one common cargo type, two dedicated trains, each compatible
-- with one pair. All irrelevant distance/handling/time/cost slots are zero.
-- false = short path O0→M→D, true = long path O1→M→D.
structure Plan where
  qty : Bool → Bool → ℝ
  use : Bool → Bool → Bool
  dispatch : Bool → Bool
  depart : Bool → ℝ
  visit : Bool → Bool → Bool
  sequenceNo : Bool → Bool → ℕ
  fromOrigin : Bool → Bool → Bool → Bool
  loopArc : Bool → Bool → Bool
  toDest : Bool → Bool → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0
-- start, end, flow, sequence, stations. One middle node; zero-time,
-- zero-cost arcs O→D and unused role coordinates can be padded by zeros.
def path (x : Plan) (r k : Bool) :=
  (∀ i, x.fromOrigin r k i = decide (i=r)) ∧ x.toDest r k=true ∧
  bit (x.fromOrigin r k false) + bit (x.fromOrigin r k true) + bit (x.loopArc r k) =
    bit (x.visit r k) ∧
  bit (x.loopArc r k)+bit (x.toDest r k)=bit (x.visit r k) ∧
  0 < x.sequenceNo r k ∧ (1:ℝ) ≤ 10*(1-bit (x.loopArc r k))
-- specialDue, handling = 0, due = 7. The same departure is shared across ODs.
def due (x : Plan) (r k : Bool) :=
  x.depart k + bit (x.fromOrigin r k false) + 6*bit (x.fromOrigin r k true) +
  bit (x.toDest r k) ≤ 7
-- dispatch, amount, demand, match, specialService, trainLimit, stationLimit.
def domain (x : Plan) :=
  (∀ k, 0 ≤ x.depart k) ∧
  (∀ r k, 0 ≤ x.qty r k ∧ x.qty r k ≤ 10*bit (x.use r k) ∧
    (r≠k → x.qty r k=0 ∧ x.use r k=false) ∧
    bit (x.use r k) ≤ bit (x.dispatch k) ∧
    bit (x.use r k)*(5-x.depart k) ≤ 0) ∧
  (∀ r, x.qty r false + x.qty r true ≤ 1) ∧
  (∀ k, x.qty false k+x.qty true k ≤ 1) ∧
  x.qty false false+x.qty false true+x.qty true false+x.qty true true ≤ 2
-- linkLimit per arc = 2. No arc can carry more than the total volume.
def linkLimit (x : Plan) :=
  ∀ a b : Bool, x.qty false false * bit a + x.qty true true * bit b ≤ 2
def fits (allTrains : Bool) (x : Plan) :=
  domain x ∧ linkLimit x ∧ ∀ r k, (allTrains=true ∨ r=k) → path x r k ∧ due x r k
def profit (x : Plan) := x.qty false false+x.qty false true+x.qty true false+x.qty true true
def test (send : Bool) : Plan :=
  ⟨fun r k => if r || k then 0 else bit send,
   fun r k => !r && !k && send, fun k => !k && send,
   fun k => if k then 0 else 5*bit send, fun _ _ => true,
   fun _ _ => 1, fun r _ i => decide (i=r), fun _ _ => false, fun _ _ => true⟩
theorem attain : fits false (test true) ∧ profit (test true)=1 ∧
    fits true (test false) ∧ profit (test false)=0 := by
  norm_num [fits,test,profit,domain,linkLimit,path,due,bit,Bool.forall_bool]
theorem late (x : Plan) (r : Bool) (hs : domain x) (hh : path x true r ∧ due x true r) :
    x.qty r r=0 := by
  have hh' := hh.2
  unfold due at hh'
  rw [hh.1.1 false,hh.1.1 true,hh.1.2.1] at hh'
  norm_num [bit] at hh'
  obtain ⟨lo,up,_,_,ready⟩ := hs.2.1 r r
  cases h : x.use r r <;> norm_num [h,bit] at up ready <;> linarith
theorem gap :
    (∀ x, fits false x → profit x ≤ 1) ∧ (∀ x, fits true x → profit x=0) ∧
    fits false (test true) ∧ profit (test true)=1 ∧ fits true (test false) ∧ profit (test false)=0 := by
  refine ⟨?_,?_,attain⟩
  · intro x h
    have l := late x true h.1 (h.2.2 true true (Or.inr rfl))
    have m := ((h.1.2.1 true false).2.2.1 (by decide)).1
    unfold profit
    linarith [h.1.2.2.1 false]
  · intro x h
    have l := late x true h.1 (h.2.2 true true (Or.inr rfl))
    have k := late x false h.1 (h.2.2 true false (Or.inl rfl))
    have m := ((h.1.2.1 true false).2.2.1 (by decide)).1
    have n := ((h.1.2.1 false true).2.2.1 (by decide)).1
    unfold profit
    linarith
#print axioms gap
end TrainScope
end

namespace FreightRows
noncomputable section
open scoped BigOperators
open Classical
inductive Kind where | piggy | reserve | special
  deriving DecidableEq
inductive Role where | source | mid | dest
  deriving DecidableEq
structure Data (R J K N : Type) where
  od : J → R
  kind : K → Kind
  role : N → Role
  member : R → N → Bool
  compatible : R → K → Bool
  arrival : J → K → Bool
  M : ℝ
  handling : ℝ
  fee : ℝ
  waitRate : ℝ
  demand : J → ℝ
  price : J → ℝ
  reject : J → ℝ
  ready : J → ℝ
  due : J → ℝ
  plan : K → R → ℝ
  runTime : K → R → ℝ
  routeDist : K → R → ℝ
  rate : K → ℝ
  reserveFee : K → ℝ
  openFee : K → ℝ
  cap : K → ℝ
  carCap : K → ℝ
  stationCap : N → ℝ
  stop : K → N → ℝ
  speed : K → N → ℝ
  travel : N → N → ℝ
  distance : N → N → ℝ
  linkCap : N → N → ℝ
structure Selection (J K N : Type) where
  amount : J → K → ℝ
  service : J → K → Bool
  cars : K → ℕ
  launch : K → Bool
  depart : K → ℝ
  link : J → K → N → N → Bool
  visit : J → K → N → Bool
  pos : J → K → N → ℕ
variable {R J K N : Type} [Fintype J] [Fintype K] [Fintype N]
open TrainScope (bit)
def endpoints (d : Data R J K N) :=
  (∀ r i, d.member r i=true → d.role i≠.mid) ∧
  ∀ r, (∃! i, d.role i=.source ∧ d.member r i=true) ∧
       (∃! i, d.role i=.dest ∧ d.member r i=true)
def dataOK (d : Data R J K N) :=
  endpoints d ∧ 0≤d.M ∧ 0≤d.handling ∧ 0≤d.fee ∧ 0≤d.waitRate ∧
  (∀ j, 0≤d.price j ∧ 0≤d.reject j ∧ 0≤d.demand j) ∧
  (∀ i, 0≤d.stationCap i) ∧ (∀ k, 0≤d.cap k ∧ 0≤d.carCap k ∧ 0≤d.reserveFee k ∧
    0≤d.openFee k ∧ 0≤d.rate k) ∧ (∀ k i, 0≤d.stop k i ∧ 0≤d.speed k i) ∧
  (∀ k r, 0≤d.runTime k r ∧ 0≤d.routeDist k r) ∧
  ∀ i j, 0≤d.travel i j ∧ 0≤d.distance i j ∧ 0≤d.linkCap i j
def special (d : Data R J K N) (x : Selection J K N) (j : J) (k : K) :=
  (∀ i, d.role i=.source →
    (∑ l, if d.role l=.mid then bit (x.link j k i l) else 0)=bit (d.member (d.od j) i)) ∧
  (∀ i, d.role i=.dest →
    (∑ l, if d.role l=.mid then bit (x.link j k l i) else 0)=bit (d.member (d.od j) i)) ∧
  (∀ i, d.role i=.mid →
    (∑ l, if d.role l≠.dest then bit (x.link j k l i) else 0)=bit (x.visit j k i) ∧
    (∑ l, if d.role l≠.source then bit (x.link j k i l) else 0)=bit (x.visit j k i) ∧
    ∀ l, d.role l=.mid → (x.pos j k i:ℝ)+1-d.M*(1-bit (x.link j k i l))≤x.pos j k l) ∧
  x.depart k+(∑ i,∑ l, if d.role i≠.dest ∧ d.role l≠.source then
    d.travel i l*bit (x.link j k i l) else 0)+2*d.handling*x.amount j k≤d.due j
def common (d : Data R J K N) (x : Selection J K N) :=
  (∀ j, (∑ k, x.amount j k) ≤ d.demand j) ∧
  (∀ k, (if d.kind k=.reserve then 1≤x.cars k ∧ x.cars k≤3 else x.cars k=0) ∧
    0≤x.depart k ∧ (d.kind k≠.special → x.launch k=false ∧ x.depart k=0) ∧
    (∑ j, x.amount j k) ≤ if d.kind k=.reserve then x.cars k*d.carCap k else d.cap k) ∧
  (∀ j k, 0≤x.amount j k ∧ x.amount j k≤d.M*bit (x.service j k) ∧
    (d.compatible (d.od j) k=false → x.amount j k=0 ∧ x.service j k=false) ∧
    (d.kind k=.reserve → bit (x.service j k)≤x.cars k) ∧
    (d.kind k=.special → bit (x.service j k) ≤ bit (x.launch k) ∧
       bit (x.service j k)*(d.ready j-x.depart k) ≤ 0) ∧
    (d.kind k≠.special → (x.service j k=true → d.ready j ≤ d.plan k (d.od j)) ∧
       (d.arrival j k=false → x.amount j k=0 ∧ x.service j k=false) ∧
       (d.plan k (d.od j)+d.runTime k (d.od j)+2*d.handling*x.amount j k)*bit (d.arrival j k) ≤ d.due j) ∧
    (∀ i l, d.kind k≠.special → x.link j k i l=false) ∧
    ∀ i, if d.kind k=.special ∧ d.role i=.mid then 1≤x.pos j k i
         else x.pos j k i=0 ∧ x.visit j k i=false) ∧
  (∀ i, d.role i≠.mid → (∑ j, ∑ k, bit (d.member (d.od j) i)*x.amount j k) ≤ d.stationCap i ∧
    ∀ k, d.kind k≠.special → (∑ j, bit (d.member (d.od j) i)*x.amount j k)≤d.stop k i*d.speed k i) ∧
  ∀ i l, (∑ j,∑ k, if d.kind k=.special ∧ d.compatible (d.od j) k=true then
    x.amount j k*bit (x.link j k i l) else 0)≤d.linkCap i l
def rows (d : Data R J K N) (allPairs : Bool) (x : Selection J K N) :=
  common d x ∧ ∀ j k, d.kind k=.special → (allPairs=true ∨ d.compatible (d.od j) k=true) → special d x j k
def margin (d : Data R J K N) (x : Selection J K N) (j : J) (k : K) :=
  (d.price j-2*d.fee)*x.amount j k -
  (if d.kind k=.reserve then d.rate k*d.routeDist k (d.od j)*x.amount j k else
   if d.kind k=.special then ∑ i, ∑ l, d.rate k*d.distance i l*x.amount j k*bit (x.link j k i l) else 0) -
  d.waitRate*bit (x.service j k)*((if d.kind k=.special then x.depart k else d.plan k (d.od j))-d.ready j)
def value (d : Data R J K N) (x : Selection J K N) :=
  (∑ j, ((∑ k, margin d x j k)-d.reject j*(d.demand j-∑ k, x.amount j k))) -
  ∑ k, (d.reserveFee k*x.cars k + d.openFee k*bit (x.launch k))
theorem scopeLoss (d : Data R J K N) (x : Selection J K N) (h : rows d true x) :
    rows d false x ∧ (∀ j k, d.compatible (d.od j) k=false → margin d x j k=0) ∧
    (∑ j,∑ k, margin d x j k)=∑ j,∑ k, if d.compatible (d.od j) k then margin d x j k else 0 := by
  have zero (j k) (z : d.compatible (d.od j) k=false) : margin d x j k=0 := by
    obtain ⟨q,u⟩ := (h.1.2.2.1 j k).2.2.1 z
    simp [margin,q,u,bit]
  refine ⟨⟨h.1,fun j k e _ => h.2 j k e (Or.inl rfl)⟩,zero,?_⟩
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  cases e : d.compatible (d.od j) k
  · exact zero j k e
  · rfl
#print axioms scopeLoss
end
end FreightRows

namespace FreightRows.Demo
noncomputable section
open TrainScope (bit)
open Classical
set_option maxHeartbeats 1900000
abbrev N := Bool × Bool
abbrev P := Selection Bool Bool N
def d : Data Bool Bool Bool N where
  od := id
  kind := fun _ => .special
  role := fun i => if i.1 then (if i.2 then .dest else .mid) else .source
  member := fun j i => if i.1 then i.2 else decide (j=i.2)
  compatible := fun j k => decide (j=k)
  arrival := fun _ _ => false
  M := 10
  handling := 0
  fee := 0
  waitRate := 0
  demand := fun _ => 1
  price := fun _ => 1
  reject := fun _ => 0
  ready := fun _ => 5
  due := fun _ => 7
  plan := fun _ _ => 0
  runTime := fun _ _ => 0
  routeDist := fun _ _ => 0
  rate := fun _ => 0
  reserveFee := fun _ => 0
  openFee := fun _ => 0
  cap := fun _ => 1
  carCap := fun _ => 0
  stationCap := fun _ => 2
  stop := fun _ _ => 0
  speed := fun _ _ => 0
  travel := fun i l => if i=(true,false) ∧ l=(true,true) then 1
     else if i.1=false ∧ l=(true,false) then (if i.2 then 6 else 1) else 0
  distance := fun _ _ => 0
  linkCap := fun _ _ => 2
def x (send : Bool) : P where
  amount := (TrainScope.test send).qty
  service := (TrainScope.test send).use
  cars := fun _ => 0
  launch := (TrainScope.test send).dispatch
  depart := (TrainScope.test send).depart
  link := fun j _ a b => decide ((a=(false,j) ∧ b=(true,false)) ∨ (a=(true,false) ∧ b=(true,true)))
  visit := fun _ _ i => decide (i=(true,false))
  pos := fun _ _ i => if i=(true,false) then 1 else 0
theorem legal : dataOK d := by
  norm_num [dataOK,endpoints,ExistsUnique,d,Prod.forall,Prod.exists,Bool.forall_bool,Bool.exists_bool]
theorem obtainBoth : rows d false (x true) ∧ value d (x true)=1 ∧
    rows d true (x false) ∧ value d (x false)=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [rows,common,special,value,margin,x,d,TrainScope.test,bit,Prod.forall,Bool.forall_bool,
      Fintype.sum_prod_type,Fintype.sum_bool]
theorem late (p : P) (k : Bool) (hs : common d p) (h : special d p true k) :
    p.amount k k = 0 := by
  have e := h.1 (false,true) rfl
  have f := h.2.1 (true,true) rfl
  have g := h.2.2.2
  norm_num [d,Fintype.sum_prod_type,Fintype.sum_bool,bit] at e f g
  obtain ⟨lo,hi,_,_,hh,_⟩ := hs.2.2.1 k k
  have dep := (hh rfl).2
  cases u : p.link true k (false,false) (true,false) <;>
    cases a : p.service k k <;> norm_num [d,bit,a,e,f,u] at hi dep g <;> linarith
theorem completeConflict :
    dataOK d ∧
    IsGreatest {v | ∃ p, rows d false p ∧ value d p=v} 1 ∧
    IsGreatest {v | ∃ p, rows d true p ∧ value d p=v} 0 := by
  obtain ⟨a,b,c,e⟩ := obtainBoth
  refine ⟨legal,⟨⟨_,a,b⟩,?_⟩,⟨⟨_,c,e⟩,?_⟩⟩
  · rintro _ ⟨p,h,rfl⟩
    have l := late p true h.1 (h.2 true true rfl (Or.inr rfl))
    have z := ((h.1.2.2.1 true false).2.2.1 rfl).1
    have q := h.1.1 false
    norm_num [value,margin,d,Fintype.sum_bool,l,z] at q ⊢
    linarith
  · rintro _ ⟨p,h,rfl⟩
    have l := late p true h.1 (h.2 true true rfl (Or.inl rfl))
    have m := late p false h.1 (h.2 true false rfl (Or.inl rfl))
    have z := ((h.1.2.2.1 true false).2.2.1 rfl).1
    have y := ((h.1.2.2.1 false true).2.2.1 rfl).1
    norm_num [value,margin,d,Fintype.sum_bool,l,m,z,y]
#print axioms completeConflict
end
end FreightRows.Demo

