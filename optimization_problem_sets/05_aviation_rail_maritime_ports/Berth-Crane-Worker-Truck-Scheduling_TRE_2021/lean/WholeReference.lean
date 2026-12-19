import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  ships : Nat
  positions : Nat
  periods : Nat
  cranes : Nat
  workers : Nat

abbrev Ship (p : Parameter) := Fin p.ships
abbrev Pos (p : Parameter) := Fin p.positions
abbrev Period (p : Parameter) := Fin p.periods
abbrev Crane (p : Parameter) := Fin p.cranes
abbrev Worker (p : Parameter) := Fin p.workers
structure Input (p : Parameter) where
  length : Ship p → Nat
  release : Ship p → ℝ
  workload : (k : Ship p) → Fin (length k) → ℝ
  craneAvailable : Crane p → Period p → Bool
  workerAvailable : Worker p → Period p → Bool
  trucks : Period p → ℝ
  maxPerCrane : ℝ
  workerRate : Worker p → ℝ
  truckRate : ℝ
  bigM : ℝ

structure Plan (p : Parameter) where
  berthStart : Ship p → Pos p
  begin : Ship p → Period p
  finish : Ship p → Period p
  before : Ship p → Ship p → Bool
  left : Ship p → Ship p → Bool
  location : Crane p → Period p → Pos p
  operating : Crane p → Pos p → Period p → Bool
  worker : Worker p → Crane p → Period p → Bool
  trucks : Period p → Crane p → ℝ
  productivity : Period p → Crane p → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def present {p : Parameter} (d : Input p) (x : Plan p) (k : Ship p) (s : Pos p) (t : Period p) : Bool :=
  decide (x.berthStart k ≤ s ∧ s.val < (x.berthStart k).val+d.length k ∧ x.begin k ≤ t ∧ t ≤ x.finish k)
def required {p : Parameter} (d : Input p) (x : Plan p) (k : Ship p) (s : Pos p) : ℝ :=
  ∑ q : Fin (d.length k), if (x.berthStart k).val+q.val = s.val then d.workload k q else 0
def operation {p : Parameter} (x : Plan p) (g : Crane p) (s : Pos p) (t : Period p) : ℝ :=
  if x.operating g s t then x.productivity t g else 0
def siteWork {p : Parameter} (x : Plan p) (s : Pos p) (t : Period p) : ℝ := ∑ g, operation x g s t
def handled {p : Parameter} (d : Input p) (x : Plan p) (k : Ship p) (s : Pos p) (t : Period p) : ℝ :=
  if present d x k s t then siteWork x s t else 0
def backlog {p : Parameter} (d : Input p) (x : Plan p) (k : Ship p) (s : Pos p) (t : Period p) : ℝ :=
  required d x k s - ∑ r, if r < t then handled d x k s r else 0

def berthOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k, 0 < d.length k ∧ (x.berthStart k).val+1+d.length k ≤ p.positions ∧
    d.release k ≤ (x.begin k).val+1 ∧ x.begin k ≤ x.finish k ∧ x.before k k = false ∧ x.left k k = false) ∧
  (∀ k l, k ≠ l → 1 ≤ bit (x.before k l)+bit (x.before l k)+bit (x.left k l)+bit (x.left l k) ∧
    bit (x.before k l)+bit (x.before l k) ≤ 1 ∧ bit (x.left k l)+bit (x.left l k) ≤ 1 ∧
    (x.left k l = true → (x.berthStart k).val+d.length k ≤ (x.berthStart l).val) ∧
    (x.before k l = true → (x.finish k).val+1 < (x.begin l).val))

def resources {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ g h t, g < h → x.location g t < x.location h t) ∧
  (∀ g t, (∑ i, bit (x.worker i g t)) ≤ bit (d.craneAvailable g t) ∧
    (∀ i, bit (x.worker i g t) ≤ ∑ s, bit (x.operating g s t)) ∧
    (∑ s, bit (x.operating g s t)) ≤ x.trucks t g ∧ x.trucks t g ≤ d.maxPerCrane*(∑ s, bit (x.operating g s t)) ∧
    0 ≤ x.trucks t g ∧ 0 ≤ x.productivity t g ∧ x.productivity t g ≤ (∑ i, d.workerRate i * bit (x.worker i g t)) ∧
    x.productivity t g ≤ x.trucks t g * d.truckRate) ∧
  (∀ g s t, (x.operating g s t = true → x.location g t = s ∧ d.craneAvailable g t = true) ∧
    bit (x.operating g s t) ≤ (∑ i, bit (x.worker i g t)) ∧
    operation x g s t ≤ d.bigM * bit (x.operating g s t) ∧
    x.productivity t g - (1-bit (x.operating g s t))*d.bigM ≤ operation x g s t) ∧
  (∀ i t, (∑ g, bit (x.worker i g t)) ≤ bit (d.workerAvailable i t)) ∧
  (∀ t, (∑ g, x.trucks t g) ≤ d.trucks t)

def cargo {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k s, 0 ≤ required d x k s ∧ required d x k s ≤ ∑ t, handled d x k s t) ∧
  (∀ k s t, 0 ≤ backlog d x k s t ∧ handled d x k s t ≤ d.bigM*bit (present d x k s t) ∧
    siteWork x s t - (1-bit (present d x k s t))*d.bigM ≤ handled d x k s t) ∧
  (∀ s t, (∑ g, bit (x.operating g s t)) ≤ ∑ k, backlog d x k s t)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => berthOk d x ∧ resources d x ∧ cargo d x
  observe := fun _ x => x
  value := fun _ x => ∑ k, ((x.finish k).val+2 : ℝ)
  sense := .min

end
end WholeReference
