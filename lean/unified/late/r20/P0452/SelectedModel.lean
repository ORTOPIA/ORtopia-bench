import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace CompleteCareAction
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

structure Parameter where
  kinds : Nat
  regions : Nat
  lastDay : Nat
  lastVisit : Fin kinds → Nat
abbrev K (p : Parameter) := Fin p.kinds
abbrev L (p : Parameter) := Fin p.regions
abbrev T (p : Parameter) := Fin (p.lastDay+1)
abbrev J (p : Parameter) (k : K p) := Fin (p.lastVisit k+1)
abbrev XT (p : Parameter) (A : Type) := T p → (k : K p) → L p → J p k → A
abbrev YT (p : Parameter) (A : Type) := K p → L p → A
structure State (p : Parameter) where
  caseload : XT p Nat
  referrals : YT p Nat
structure Action (p : Parameter) where
  reject : YT p Nat
  divert : YT p Nat
  assign : T p → K p → L p → Nat
  precedes : L p → L p → Bool
  select : L p → Bool
  accumulated : L p → ℝ
  travel : ℝ
  tour : ℝ
  overtime : ℝ
structure Input (p : Parameter) where
  gap : K p → Nat
  waitDays : K p → Nat
  xbound : XT p Nat
  ybound : YT p Nat
  observed : State p
  service : K p → ℝ
  zeroMass : K p → ℝ
  visitMass : (k : K p) → J p k → ℝ
  referralMass : K p → L p → Nat → ℝ
  drive : Option (L p) → Option (L p) → ℝ
  maxShift : ℝ
  maxOvertime : ℝ
  bigM : ℝ
  rejectWeight : ℝ
  divertWeight : ℝ
  travelWeight : ℝ
  overtimeWeight : ℝ
  gamma : ℝ
  relevance : ℝ
def zeroRow {p : Parameter} (d : Input p) (t : T p) (k : K p) (j : J p k) :=
  if j.val=0 then d.waitDays k ≤ t.val+1 else d.gap k < t.val+1
def stockOK {p : Parameter} (d : Input p) (s : State p) :=
  (∀ t k l j, s.caseload t k l j ≤ d.xbound t k l j ∧ (zeroRow d t k j → s.caseload t k l j=0)) ∧
  ∀ k l, s.referrals k l ≤ d.ybound k l
def bit (b : Bool) : ℝ := if b then 1 else 0
def today {p : Parameter} (s : State p) (a : Action p) (k : K p) (l : L p) : Nat :=
  (∑ j, s.caseload 0 k l j) + a.assign 0 k l
def actOK {p : Parameter} (d : Input p) (s : State p) (a : Action p) : Prop :=
  (∀ k l, a.reject k l+(∑ t, a.assign t k l)=s.referrals k l ∧
    (∀ t, d.waitDays k<t.val+1 → a.assign t k l=0) ∧ a.divert k l ≤ today s a k l) ∧
  (∀ l, (∑ k, ((today s a k l:ℝ)-(a.divert k l:ℝ))) ≤ d.bigM*bit (a.select l) ∧
    d.drive none (some l) ≤ a.accumulated l ∧ 0 ≤ a.accumulated l ∧
    a.accumulated l+d.drive (some l) none ≤ a.travel+d.bigM*(1-bit (a.select l))) ∧
  (∀ i j, i ≠ j → a.accumulated j+d.drive (some j) (some i) ≤
    a.accumulated i+d.bigM*(2+bit (a.precedes i j)-bit (a.select i)-bit (a.select j))) ∧
  0 ≤ a.travel ∧ 0 ≤ a.tour ∧ 0 ≤ a.overtime ∧ a.overtime ≤ d.maxOvertime ∧
  a.tour=a.travel+(∑ k, (∑ l, ((today s a k l:ℝ)-(a.divert k l:ℝ)))*d.service k) ∧ a.tour ≤ d.maxShift+a.overtime
def lawOK {p : Parameter} (d : Input p) (k : K p) :=
  0 ≤ d.zeroMass k ∧ d.zeroMass k + (∑ j, d.visitMass k j) = 1 ∧ ∀ j, 0 ≤ d.visitMass k j
def tail {p : Parameter} (d : Input p) (k : K p) (n : Nat) :=
  (if n = 0 then d.zeroMass k else 0) + ∑ j, if n ≤ j.val+1 then d.visitMass k j else 0
def arrival {p : Parameter} (d : Input p) (k : K p) (l : L p) := ∑' n : Nat, (n:ℝ)*d.referralMass k l n
def nextX {p : Parameter} (d : Input p) (s : State p) (a : Action p) (t : T p) (k : K p) (l : L p) (j : J p k) : ℝ :=
  if j.val ≠ 0 ∧ t.val+1=d.gap k then
    let prev : J p k := ⟨j.val-1,by omega⟩
    let patients := s.caseload 0 k l prev + if j.val=1 then a.assign 0 k l else 0
    patients*tail d k (j.val+1)/tail d k j.val
  else if h : t.val+1<p.lastDay+1 then
    let u : T p := ⟨t.val+1,h⟩
    if j.val=0 then (if t.val+1<d.waitDays k then (s.caseload u k l j + a.assign u k l:Nat) else 0)
    else if t.val+1<d.gap k then s.caseload u k l j else 0
  else 0
def immediate {p : Parameter} (d : Input p) (a : Action p) :=
  (∑ k, ∑ l, ((a.reject k l:ℝ)*d.rejectWeight*d.service k*(∑ j, ((j.val+1:Nat):ℝ)*d.visitMass k j) +
    (a.divert k l:ℝ)*d.divertWeight*d.service k)) + d.travelWeight*a.travel+d.overtimeWeight*a.overtime
abbrev Pair (p : Parameter) := State p × Action p
abbrev Weights (p : Parameter) := Pair p → ℝ
structure Prices (p : Parameter) where
  base : ℝ
  scheduled : XT p ℝ
  referrals : YT p ℝ
def target {p : Parameter} (d : Input p) (t : T p) (k : K p) (j : J p k) := if zeroRow d t k j then 0 else d.relevance
def dx {p : Parameter} (d : Input p) (z : Pair p) (t : T p) (k : K p) (l : L p) (j : J p k) :=
  (z.1.caseload t k l j:ℝ)-d.gamma*nextX d z.1 z.2 t k l j
def dy {p : Parameter} (d : Input p) (z : Pair p) (k : K p) (l : L p) :=
  (z.1.referrals k l:ℝ)-d.gamma*arrival d k l
def calibration {p : Parameter} (d : Input p) (b : Weights p) := ∑' z : Pair p, b z*immediate d z.2
def weightsOK {p : Parameter} (d : Input p) (b : Weights p) : Prop :=
  (∀ z, 0 ≤ b z ∧ (b z ≠ 0 → stockOK d z.1 ∧ actOK d z.1 z.2)) ∧ Summable b ∧
  Summable (fun z => b z*immediate d z.2) ∧ (1-d.gamma)*(∑' z, b z)=1 ∧
  (∀ t k l j, Summable (fun z => b z*dx d z t k l j) ∧ target d t k j ≤ ∑' z, b z*dx d z t k l j) ∧
  ∀ k l, Summable (fun z => b z*dy d z k l) ∧ arrival d k l ≤ ∑' z, b z*dy d z k l
def dualScore {p : Parameter} (d : Input p) (v : Prices p) :=
  v.base+(∑ t, ∑ k, ∑ l, ∑ j, v.scheduled t k l j*target d t k j)+(∑ k, ∑ l, v.referrals k l*arrival d k l)
def pricesOK {p : Parameter} (d : Input p) (v : Prices p) :=
  (∀ t k l j, 0 ≤ v.scheduled t k l j) ∧ (∀ k l, 0 ≤ v.referrals k l) ∧
  ∀ s a, stockOK d s → actOK d s a → (1-d.gamma)*v.base+
    (∑ t, ∑ k, ∑ l, ∑ j, v.scheduled t k l j*dx d (s,a) t k l j)+
    (∑ k, ∑ l, v.referrals k l*dy d (s,a) k l) ≤ immediate d a
def score {p : Parameter} (d : Input p) (v : Prices p) (a : Action p) :=
  immediate d a+d.gamma*(v.base+(∑ t, ∑ k, ∑ l, ∑ j, v.scheduled t k l j*nextX d d.observed a t k l j)+
    (∑ k, ∑ l, v.referrals k l*arrival d k l))
structure Result (p : Parameter) where
  weights : Weights p
  prices : Prices p
  action : Action p
def model (p : Parameter) : ModelJudge.Model (Input p) (Result p) (ℝ × ℝ) where
  Raw := fun _ => Result p
  accepts := fun d => stockOK d d.observed ∧ 0<p.kinds ∧ 0<p.regions ∧ 0<d.bigM ∧
    0 ≤ d.maxShift ∧ 0 ≤ d.maxOvertime ∧ (∀ i j, 0 ≤ d.drive i j) ∧
    (∃ k, max (d.gap k) (d.waitDays k)=p.lastDay+1) ∧
    ∀ k, 0<d.waitDays k ∧ d.waitDays k ≤ p.lastDay+1 ∧ 0<d.gap k ∧ d.gap k ≤ p.lastDay+1 ∧
      0 ≤ d.service k ∧ lawOK d k ∧ (∀ j : J p k, j.val ≠ 0 → 0<tail d k j.val) ∧
      ∀ l, d.drive none (some l)+d.service k+d.drive (some l) none ≤ d.maxShift ∧
        (∀ n, 0 ≤ d.referralMass k l n) ∧ Summable (d.referralMass k l) ∧ (∑' n, d.referralMass k l n)=1 ∧
        Summable (fun n : Nat => (n:ℝ)*d.referralMass k l n)
  feasible := fun d x => weightsOK d x.weights ∧ (∀ b, weightsOK d b → calibration d x.weights ≤ calibration d b) ∧
    pricesOK d x.prices ∧ (∀ v, pricesOK d v → dualScore d v ≤ dualScore d x.prices) ∧
    actOK d d.observed x.action ∧ ∀ a, actOK d d.observed a → score d x.prices x.action ≤ score d x.prices a
  observe := fun _ x => x
  value := fun d x => (calibration d x.weights,score d x.prices x.action)
  sense := .min
theorem costUsesChosenTravel {p : Parameter} (d : Input p) (a : Action p) (v : ℝ) :
    immediate d {a with travel := v} = immediate d a+d.travelWeight*(v-a.travel) := by
  unfold immediate
  ring

end
end CompleteCareAction
