import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  extraSteps : Nat
  signals : Nat
  bins : Nat
abbrev Period (p : Parameter) := Fin (p.extraSteps+5)
abbrev Date (p : Parameter) := Fin (p.extraSteps+6)
abbrev Light (p : Parameter) := Fin p.signals
abbrev Bin (p : Parameter) := Fin p.bins
structure Input (p : Parameter) where
  issue : ℝ
  eta : ℝ
  relaxation : ℝ
  speed : ℝ
  position : ℝ
  limit : ℝ
  bottleneck : ℝ
  tolerance : ℝ
  reference : Period p → ℝ
  track : Period p → ℝ
  inputWeight : Period p → ℝ
  -- Final retained spatial intervals at the right-end sampling instants,
  -- including separate records for each signal and each retained level.
  jam : Period p → Light p → Bin p → List (ℝ × ℝ)
  discharge : Period p → Light p → Bin p → List (ℝ × ℝ)
  critical : Light p → ℝ
abbrev Plan (p : Parameter) := Period p → ℝ
structure Decision (p : Parameter) where
  control : Plan p
  speed : Date p → ℝ
  position : Date p → ℝ
abbrev Value (_ : Parameter) := ℝ

def speedWithout (dSpeed relax : ℝ) (n : Nat) := (1-2/relax)^n*dSpeed
def posWithout (dSpeed dPos relax : ℝ) (n : Nat) :=
  dPos + 2*(∑ j ∈ Finset.range n, speedWithout dSpeed relax j)
def inside (x : ℝ) (pieces : List (ℝ × ℝ)) : Prop := ∃ span ∈ pieces, span.1 < x ∧ x < span.2

-- Equation (33) drops exactly the input-independent part of (27). Subtracting
-- its value at the zero input retains the printed objective for every plan.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => ((p.extraSteps+5 : Nat):ℝ)=max 5 ((d.eta-d.issue)/2) ∧
    (5:ℝ)/4 ≤ d.relaxation ∧ d.relaxation ≤ (5:ℝ)/2 ∧ 0 < d.tolerance ∧
    ∀ t, 0 < d.track t ∧ 0 < d.inputWeight t
  feasible := fun d x => x.speed 0=d.speed ∧ x.position 0=d.position ∧
    |d.reference (Fin.last _) - x.position (Fin.last _)| < d.tolerance ∧ x.speed (Fin.last _)=0 ∧
    -- Equation (34) bounds only the current input. Equations (37)–(38) range over every step.
    0 ≤ x.control 0 ∧ x.control 0 ≤ min d.limit d.bottleneck ∧
    ∀ t, x.speed t.succ = (1-2/d.relaxation)*x.speed t.castSucc+(2/d.relaxation)*x.control t ∧
      x.position t.succ = x.position t.castSucc+2*x.speed t.castSucc ∧
      ∀ l b, (inside (x.position t.succ) (d.jam t l b) → x.speed t.succ=0) ∧
        (inside (x.position t.succ) (d.discharge t l b) → x.speed t.succ=d.critical l)
  observe := fun _ x => x.control
  value := fun d x => (∑ t, (d.inputWeight t*(x.control t)^2 + d.track t*
    ((d.reference t-x.position t.succ)^2 - (d.reference t-posWithout d.speed d.position d.relaxation (t.val+1))^2)))/2
  sense := .min

end
end WholeReference
