import Predicates
open WholeReference ModelJudge
namespace FromAST
noncomputable section
structure Choice (p : Parameter) where
  «p10» : ℝ
  «p20» : ℝ
  «p30» : ℝ
  «p11» : ℝ
  «p21» : ℝ
  «p31» : ℝ
  «delta1» : ℝ
  «sigma1» : ℝ
def expose (p : Parameter) (x : Choice p) : Dispatch where
  base₁ := x.«p10»
  base₂ := x.«p20»
  base₃ := x.«p30»
  outage₁ := x.«p11»
  outage₂ := x.«p21»
  outage₃ := x.«p31»
  adjustment := x.«delta1»
  shortage := x.«sigma1»
def recover (p : Parameter) (x : Dispatch) : Choice p where
  «p10» := x.base₁
  «p20» := x.base₂
  «p30» := x.base₃
  «p11» := x.outage₁
  «p21» := x.outage₂
  «p31» := x.outage₃
  «delta1» := x.adjustment
  «sigma1» := x.shortage
theorem decisionTwoWays (p : Parameter) :
    (∀ x, recover p (expose p x) = x) ∧
    (∀ y, expose p (recover p y) = y) := ⟨fun _ => rfl, fun _ => rfl⟩
def raw (p : Parameter) : Model (Input p) (Plan p) (ℝ) where
  Raw := fun _ => Choice p
  accepts := fun d => True
  feasible := fun d x =>
    (((x.«p10») ≥ (0 : ℝ)) ∧ ((x.«p10») ≤ (1 : ℝ))) ∧
    (((x.«p20») ≥ (0 : ℝ)) ∧ ((x.«p20») ≤ (1 : ℝ))) ∧
    (((x.«p30») ≥ (0 : ℝ)) ∧ ((x.«p30») ≤ ((1 : ℝ) / 4))) ∧
    ((((x.«p10») + (x.«p20»)) + (x.«p30»)) = (1 : ℝ)) ∧
    ((x.«p11») = (0 : ℝ)) ∧
    ((x.«p21») = (x.«p20»)) ∧
    ((x.«p31») = ((x.«p30») + (x.«delta1»))) ∧
    (((x.«p31») ≥ (0 : ℝ)) ∧ ((x.«p31») ≤ ((1 : ℝ) / 4))) ∧
    ((x.«sigma1») ≥ (0 : ℝ)) ∧
    ((((x.«p11») + (x.«p21»)) + ((x.«p31») + (x.«sigma1»))) = (1 : ℝ))
  observe := fun _ x => expose p x
  value := fun d x => (((((x.«p10») * (x.«p10»)) + ((x.«p20») * (x.«p20»))) + (((x.«p30») * (x.«p30»)) + (((2 : ℝ) / 1) * (x.«p30»)))) + ((((10 : ℝ) / 1) * ((x.«sigma1») * (x.«sigma1»))) + (((3 : ℝ) / 1) * (x.«sigma1»))))
  sense := .min
theorem typedRows (p : Parameter) (d : Input p) (x : Choice p) :
    (raw p).feasible d x ↔ (submitted p).feasible d (expose p x) := Iff.rfl
theorem typedValue (p : Parameter) (d : Input p) (x : Choice p) :
    (raw p).value d x = (submitted p).value d (expose p x) := rfl
theorem typedSense (p : Parameter) : (raw p).sense = (submitted p).sense := rfl
theorem typedPlan (p : Parameter) (d : Input p) (x : Choice p) :
    (raw p).observe d x = (submitted p).observe d (expose p x) := rfl

theorem sameDomain (p : Parameter) (d : Input p) :
    (raw p).accepts d ↔ (WholeReference.model p).accepts d := Iff.rfl
theorem sameRows (p : Parameter) (d : Input p) (x : Choice p) :
    (raw p).feasible d x ↔ (WholeReference.model p).feasible d (expose p x) := by
  simp only [raw, WholeReference.model, WholeReference.feasible, expose, add_assoc, ge_iff_le]
theorem sameValue (p : Parameter) (d : Input p) (x : Choice p) :
    (raw p).value d x = (WholeReference.model p).value d (expose p x) := by
  dsimp [raw, WholeReference.model, WholeReference.cost, expose]
  ring
theorem effective (p : Parameter) : Equivalent (WholeReference.model p) (raw p) := by
  refine equivalentOfTransfers rfl (fun d => (sameDomain p d).symm) ?_ ?_
  · intro d _ y hy
    exact ⟨recover p y, (sameRows p d _).mpr hy, rfl, sameValue p d _⟩
  · intro d _ x hx
    exact ⟨expose p x, (sameRows p d _).mp hx, rfl, (sameValue p d _).symm⟩
#print axioms decisionTwoWays
#print axioms typedRows
#print axioms typedValue
#print axioms typedSense
#print axioms typedPlan
#print axioms sameDomain
#print axioms sameRows
#print axioms sameValue
#print axioms effective
end
end FromAST
