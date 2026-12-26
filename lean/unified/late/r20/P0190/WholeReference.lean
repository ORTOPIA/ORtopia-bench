import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev Phase := Fin 8
abbrev Action := Fin 3
structure Parameter where
  approaches : Nat
  vehicles : Nat
  gaps : Nat
abbrev Approach (p : Parameter) := Fin p.approaches
abbrev Car (p : Parameter) := Fin p.vehicles
abbrev Gap (p : Parameter) := Fin p.gaps
structure Input (p : Parameter) where
  road : Car p → Approach p
  lanes : Approach p → Int
  lane : Car p → Int
  phase : Approach p → Int → Phase
  currentGreen : Phase → Phase
  elapsed : Phase → ℝ
  loss : Phase → ℝ
  minGreen : Phase → ℝ
  maxGreen : Phase → ℝ
  cav : Car p → Bool
  prohibited : Car p → Bool
  enteredRed : Car p → Bool
  targets : Car p → Finset Int
  possible : Car p → Finset Int
  position : Car p → ℝ
  speed : Car p → ℝ
  stopDistance : Car p → ℝ
  lateralSpeed : Car p → ℝ
  offset : Car p → ℝ
  accelDistance : Car p → ℝ
  decelDistance : Car p → ℝ
  speedLimit : ℝ
  passSpeed : ℝ
  maxAccel : ℝ
  maxDecel : ℝ
  changeSpeed : ℝ
  avgCav : ℝ
  avgOther : ℝ
  length : ℝ
  minGap : ℝ
  headway : ℝ
  dischargeHeadway : ℝ
  clearDistance : ℝ
  bigM : ℝ
  ahead : Car p → Int → Finset (Car p)
  immediateAhead : Car p → Int → Option (Car p)
  immediateBehind : Car p → Int → Option (Car p)
  gapLeft : Gap p → Finset (Car p)
  gapRight : Gap p → Finset (Car p)
  gapRoad : Gap p → Approach p
  gapLane : Gap p → Int
  -- Input flags include the page-8 closest-to-stop-line tie resolution for a competing gap.
  preSafe : Car p → Action → Bool
  preSpeed : Car p → Action → Bool
  preClear : Car p → Action → Bool

structure Plan (p : Parameter) where
  duration : Phase → ℝ
  action : Car p → Action
  arrival : Car p → ℝ
structure Decision (p : Parameter) extends Plan p where
  alpha : Car p → Bool
  beta : Car p → Bool
abbrev Value (_ : Parameter) := ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def indicator {p : Parameter} (x : Plan p) (v : Car p) (a : Action) : ℝ := if x.action v = a then 1 else 0
def target (j : Int) (a : Action) := if a=0 then j+1 else if a=1 then j else j-1
def green {p : Parameter} (d : Input p) (i : Phase) := decide (d.currentGreen i = i)
def remainingGreen {p : Parameter} (d : Input p) (x : Plan p) (i : Phase) :=
  bit (green d i)*(x.duration i - d.elapsed i - d.loss i)
def cycle {p : Parameter} (x : Plan p) : ℝ := ∑ i : Phase, if i.val < 4 then x.duration i else 0
def remainingRed {p : Parameter} (d : Input p) (x : Plan p) (i : Phase) : ℝ :=
  let g := d.currentGreen i
  let steps := fun (j : Phase) => (j.val+4-g.val%4)%4
  (1-bit (green d i))*(remainingGreen d x g + d.loss g +
    ∑ j : Phase, if j.val/4=i.val/4 ∧ 0 < steps j ∧ steps j < steps i then x.duration j else 0)
def signal {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  0 ≤ cycle x ∧ cycle x = (∑ i : Phase, if 4 ≤ i.val then x.duration i else 0) ∧
  (∀ block : Fin 2, (∑ i : Phase, if i.val/2=block.val then x.duration i else 0) =
                     ∑ i : Phase, if i.val/2=block.val+2 then x.duration i else 0) ∧
  ∀ i, 0 ≤ x.duration i ∧ d.minGreen i ≤ x.duration i ∧ x.duration i ≤ d.maxGreen i ∧
    0 ≤ remainingGreen d x i ∧ 0 ≤ remainingRed d x i

def actionRules {p : Parameter} (d : Input p) (x : Plan p) (v : Car p) : Prop :=
  let j := d.lane v
  let a := x.action v
  let newLane := target j a
  let left := 0 < d.lateralSpeed v ∧ (1:ℝ)/5 ≤ d.offset v
  let right := d.lateralSpeed v < 0 ∧ d.offset v ≤ -(1:ℝ)/5
  let mustMove := fun u => d.cav v = true ∧ d.prohibited v = false ∧ d.preSafe v u = true ∧
                                            d.preSpeed v u = true ∧ d.preClear v u = true
  1 ≤ newLane ∧ newLane ≤ d.lanes (d.road v) ∧ (d.cav v = true → newLane ∈ d.possible v) ∧
  (d.cav v = false → a = if left then 0 else if right then 2 else 1) ∧
  (d.prohibited v = true → a=1) ∧
  ((∀ k ∈ d.targets v, j < k) → mustMove 0 → a=0) ∧
  ((∀ k ∈ d.targets v, k < j) → mustMove 2 → a=2) ∧
  ∀ u : Action, u ≠ 1 → d.cav v = true → 1 ≤ target j u → target j u ≤ d.lanes (d.road v) →
    let relax := (1 - indicator x v u)*d.bigM
    let spacing := d.length+d.minGap
    let desired := spacing+d.headway*d.speed v
    let gap := fun f b => max (((d.speed f)^2-(d.speed b)^2)/(2*d.maxDecel)+spacing) desired
    d.changeSpeed-relax ≤ d.speed v ∧
    (∀ f, d.immediateAhead v (target j u) = some f → gap v f-relax ≤ d.position f-d.position v) ∧
    (∀ b, d.immediateBehind v (target j u) = some b → gap b v-relax ≤ d.position v-d.position b)

def gapRules {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ g, (if d.gapLane g = d.lanes (d.gapRoad g) then 0 else ∑ v ∈ d.gapLeft g, indicator x v 2) +
       (if d.gapLane g = 1 then 0 else ∑ v ∈ d.gapRight g, indicator x v 0) ≤ 1

def discharge {p : Parameter} (d : Input p) (x : Decision p) (v : Car p) (j : Int) (i : Phase) : ℝ :=
  d.dischargeHeadway * ∑ a : Action, ∑ f ∈ d.ahead v (target j (⟨2-a.val, by omega⟩ : Action)),
    indicator x.toPlan f a * (if green d i then 1-bit (x.alpha f) else bit (x.beta f))
def arrival {p : Parameter} (d : Input p) (x : Decision p) (v : Car p) : Prop :=
  let j := target (d.lane v) (x.action v)
  let i := d.phase (d.road v) j
  let h := bit (green d i)
  let a := bit (x.alpha v)
  let b := bit (x.beta v)
  let g := remainingGreen d x.toPlan i
  let r := remainingRed d x.toPlan i
  let t := x.arrival v
  let q := discharge d x v j i
  let dist := d.stopDistance v
  let m := d.bigM
  let greenEnd := h*(t-g)
  let nextGreen := h*(g+d.loss i+cycle x.toPlan-x.duration i+q-t)
  let redEnd := (1-h)*(r+x.duration i-t)
  let acc := d.accelDistance v+d.decelDistance v
  0 ≤ t ∧ 0 ≤ t-dist/d.speedLimit ∧ 0 ≤ q ∧
  -m*a ≤ greenEnd ∧ greenEnd ≤ m*(1-a) ∧ -m*(1-a) ≤ nextGreen ∧ nextGreen ≤ m*a ∧
  -m*(1-b) ≤ redEnd ∧ redEnd ≤ m*b ∧ 1-h ≤ b ∧ b ≤ 1+h ∧ (1-h)*(r+q) ≤ t ∧
  (if acc ≤ dist then (dist-acc)/d.speedLimit + (d.speedLimit-d.speed v)/d.maxAccel + (d.speedLimit-d.passSpeed)/d.maxDecel
    else if d.cav v then dist/d.avgCav else dist/(max (d.speed v) d.avgOther)) ≤ t ∧
  (dist ≤ d.clearDistance → d.enteredRed v = true → x.alpha v = true) ∧
  ∀ act : Action, ∀ f ∈ d.ahead v (target j (⟨2-act.val, by omega⟩ : Action)),
    (x.arrival f+d.dischargeHeadway)*indicator x.toPlan f act ≤ t

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => (∀ i : Phase, (d.currentGreen i).val/4=i.val/4 ∧
    ∀ j : Phase, j.val/4=i.val/4 → d.currentGreen i = d.currentGreen j) ∧
    0 < d.speedLimit ∧ 0 < d.maxAccel ∧ 0 < d.maxDecel ∧ 0 < d.avgCav ∧ 0 < d.avgOther ∧
    0 ≤ d.bigM ∧ 0 ≤ d.dischargeHeadway ∧ ∀ v, (d.targets v).Nonempty ∧ 1 ≤ d.lane v ∧ d.lane v ≤ d.lanes (d.road v)
  feasible := fun d x => signal d x.toPlan ∧ gapRules d x.toPlan ∧ ∀ v, actionRules d x.toPlan v ∧ arrival d x v
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ v, (x.arrival v-d.stopDistance v/d.speedLimit + indicator x.toPlan v 0 + indicator x.toPlan v 2)
  sense := .min

end
end WholeReference
