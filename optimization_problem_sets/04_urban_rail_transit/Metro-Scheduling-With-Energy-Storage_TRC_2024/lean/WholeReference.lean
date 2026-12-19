import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
abbrev Station := Fin 10
abbrev SectionIdx := Fin 9
structure Parameter where
  extraTrains : Nat
  levels : SectionIdx → Nat
structure Input (p : Parameter) where
  running : SectionIdx → (Fin (p.extraTrains+1)) → ℝ
  plannedDwell : Station → (Fin (p.extraTrains+1)) → ℝ
  plannedDepart : Station → (Fin (p.extraTrains+1)) → ℝ
  runNoise : SectionIdx → (Fin (p.extraTrains+1)) → ℝ
  dwellNoise : Station → (Fin (p.extraTrains+1)) → ℝ
  rate : Station → (Fin (p.extraTrains+1)) → ℝ
  fraction : Station → (Fin (p.extraTrains+1)) → ℝ
  firstArrival : (Fin (p.extraTrains+1)) → ℝ
  preceding : Station → ℝ
  lower : (s : SectionIdx) → Fin (p.levels s) → ℝ
  tractionCoef : (s : SectionIdx) → Fin (p.levels s) → ℝ
  brakeCoef : (s : SectionIdx) → Fin (p.levels s) → ℝ
  acceleration : (s : SectionIdx) → Fin (p.levels s) → ℝ
  deceleration : (s : SectionIdx) → Fin (p.levels s) → ℝ
structure Plan (p : Parameter) where
  runControl : SectionIdx → (Fin (p.extraTrains+1)) → ℝ
  dwellControl : Station → (Fin (p.extraTrains+1)) → ℝ
  transfer : Station → (Fin (p.extraTrains+1)) → (Fin (p.extraTrains+1)) → ℝ
structure State (p : Parameter) extends Plan p where
  arrive : Station → (Fin (p.extraTrains+1)) → ℝ
  onboard : Station → (Fin (p.extraTrains+1)) → ℝ
  left : Station → (Fin (p.extraTrains+1)) → ℝ
  board : Station → (Fin (p.extraTrains+1)) → ℝ
  level : (s : SectionIdx) → (Fin (p.extraTrains+1)) → Fin (p.levels s)
  energyAfter : Station → (Fin (p.extraTrains+1)) → ℝ
abbrev Value (_ : Parameter) := ℝ
def opposite (s : Station) : Station := ⟨9-s.val, by omega⟩
def previousTrain {n : Nat} (f : Fin (n+1) → ℝ) (initial : ℝ) (j : Fin (n+1)) : ℝ :=
  Fin.cases initial (fun i => f i.castSucc) j
def previousStation (f : Station → ℝ) (s : Station) : ℝ :=
  Fin.cases 0 (fun i => f i.castSucc) s
variable {p : Parameter}
def run (d : Input p) (x : State p) (s : SectionIdx) (j : (Fin (p.extraTrains+1))) :=
  d.running s j + x.runControl s j + d.runNoise s j
def dwell (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  d.plannedDwell s j + x.dwellControl s j + d.dwellNoise s j
def depart (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  x.arrive s j + dwell d x s j
def gap (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  depart d x s j - previousTrain (depart d x s) (d.preceding s) j
def incoming (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) := previousStation (fun i => x.onboard i j) s
def alight (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) := d.fraction s j * incoming x s j
def waitingBefore (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  d.rate s j * gap d x s j + previousTrain (x.left s) 0 j
def mass (x : State p) (s : SectionIdx) (j : (Fin (p.extraTrains+1))) := 200 + 0.075 * x.onboard s.castSucc j
def outbound (f : SectionIdx → ℝ) (s : Station) := if h : s.val < 9 then f ⟨s.val,h⟩ else 0
def inbound (f : SectionIdx → ℝ) (s : Station) : ℝ := Fin.cases 0 f s
def traction (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  outbound (fun i => mass x i j * d.tractionCoef i (x.level i j)) s
def braking (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  inbound (fun i => mass x i j * d.brakeCoef i (x.level i j)) s
def overlap (d : Input p) (x : State p) (s : Station) (j k : (Fin (p.extraTrains+1))) :=
  let t := opposite s
  let a := outbound (fun i => d.acceleration i (x.level i k)) t
  let b := inbound (fun i => d.deceleration i (x.level i j)) s
  max 0 (min (x.arrive s j) (depart d x t k+a) - max (x.arrive s j-b) (depart d x t k))
def sent (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) := ∑ k, x.transfer s j k
def received (x : State p) (s : Station) (k : (Fin (p.extraTrains+1))) := ∑ j, x.transfer (opposite s) j k
def stored (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) := previousTrain (x.energyAfter s) 250 j
def saved (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  min (0.9 * max 0 (braking d x s j - sent x s j / 0.7)) (500 - stored x s j)
def taken (d : Input p) (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) :=
  min (0.9 * (stored x s j + saved d x s j)) (max 0 (traction d x s j - received x s j))
def auxiliary (x : State p) (s : Station) (j : (Fin (p.extraTrains+1))) : ℝ :=
  Fin.cases 0 (fun i => (50+0.11*x.onboard i.castSucc j) *
     (x.arrive i.succ j-x.arrive i.castSucc j)/3600) s
def timetable (d : Input p) (x : State p) : Prop :=
  (∀ j, x.arrive 0 j = d.firstArrival j) ∧
  (∀ s j, x.arrive (Fin.succ s) j = depart d x s.castSucc j + run d x s j ∧
    -30 ≤ x.runControl s j ∧ x.runControl s j ≤ 30 ∧
    d.lower s (x.level s j) ≤ run d x s j ∧
    ∀ a, d.lower s a ≤ run d x s j → a ≤ x.level s j) ∧
  (∀ j, 300 ≤ run d x 4 j ∧ run d x 4 j ≤ 600) ∧
  ∀ s j, -15 ≤ x.dwellControl s j ∧ x.dwellControl s j ≤ 15 ∧ 20 ≤ dwell d x s j ∧
    (if j.val = 0 then 0 else 270) ≤ gap d x s j
def passengers (d : Input p) (x : State p) : Prop :=
  ∀ s j, let q := alight d x s j
         let a := waitingBefore d x s j
         let n := incoming x s j
         x.board s j = min a (1200 - n + q) ∧ x.onboard s j = n+x.board s j-q ∧
         x.left s j = a-x.board s j ∧ 0 ≤ x.onboard s j ∧ x.onboard s j ≤ 1200 ∧
         0 ≤ x.board s j ∧ 0 ≤ q ∧ 0 ≤ a ∧ 0 ≤ x.left s j ∧
         3+0.03*(x.board s j+q) ≤ dwell d x s j
def energies (d : Input p) (x : State p) : Prop :=
  (∀ s j k, 0 ≤ x.transfer s j k ∧ x.transfer s j k ≤ (500/3600)*overlap d x s j k) ∧
  ∀ s j, let st := stored x s j
         let sav := saved d x s j
         let outflow := taken d x s j
         sent x s j ≤ 0.7*braking d x s j ∧ received x s j ≤ traction d x s j ∧
         x.energyAfter s j = st+sav-outflow/0.9 ∧ 0 ≤ x.energyAfter s j ∧
         x.energyAfter s j ≤ 500 ∧ 0 ≤ sav ∧ 0 ≤ outflow ∧ 0 ≤ st+sav ∧ st+sav ≤ 500 ∧
         0 ≤ auxiliary x s j
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => State p
  accepts := fun d =>
    (∀ s j, 0 ≤ d.rate s j ∧ 0 ≤ d.fraction s j ∧ d.fraction s j ≤ 1) ∧
    (∀ s, 0 < p.levels s ∧ StrictMono (d.lower s) ∧
      ∀ a, 0 ≤ d.tractionCoef s a ∧ 0 ≤ d.brakeCoef s a ∧
           0 ≤ d.acceleration s a ∧ 0 ≤ d.deceleration s a)
  feasible := fun d x => timetable d x ∧ passengers d x ∧ energies d x
  observe := fun _ x => x.toPlan
  value := fun d x => (∑ s, ∑ j, (0.8*(depart d x s j-d.plannedDepart s j)^2 +
    (if j.val = 0 then 0 else (gap d x s j-300)^2) +
    (1/2)*d.rate s j*(gap d x s j)^2 + 1.5*previousTrain (x.left s) 0 j*gap d x s j +
    10*(traction d x s j+auxiliary x s j-received x s j-taken d x s j) +
    0.5*(x.dwellControl s j)^2)) + 0.5*∑ s, ∑ j, (x.runControl s j)^2
  sense := .min
end
end WholeReference
