import Necessary
import SourceInput
import Finite
import PlanGraph

/- The manuscript has two separate outputs. Do not turn def_Vinst into a
   constraint on, or an additive term in, the continuous regret. -/
namespace Pricing522
open WholeReference TwoCurvePricing
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

abbrev Main (p : Parameter) := ModelJudge.Model (Input p) (Plan p) (Value p)

/-- Reattach the compiled input formulas. PlanGraph uses only gold.accepts. -/
def main (p : Parameter) : Main p :=
  { submitted p with accepts := sourceInput p }

/-- The finite problem remains a separate minimization of the submitted
    tree's worst relative regret. -/
def finite : ModelJudge.Model Instance Tree ℝ where
  Raw := fun _ => Tree
  accepts := allowed
  feasible := fun i t => valid i i.lengths i.inventory t
  observe := fun _ t => t
  value := TwoCurvePricing.value
  sense := .min

def rateProb (i : Instance) (c : Bool) (dt price : ℝ) :=
  demand i c price * dt / batch i dt

theorem ordinaryAgreement (i : Instance) (c a : Bool) (dt : ℝ) :
    rateProb i c dt (i.ordinary a) = probability i c dt a := rfl

/-- Input-side links of the two branches. The original finite instance
    retains x, T and M. Its supplied benchmark vector stays curve-indexed. -/
def links {p : Parameter} (d : Input p) (i : Instance) : Prop :=
  i.inventory = d.inventory ∧ i.horizon = d.horizon ∧ i.cap = d.maxRate ∧
  ∀ c dt, dt ∈ i.lengths → ∀ q : ℝ, d.low ≤ q ∧ q ≤ d.high →
    0 ≤ rateProb i c dt q ∧ rateProb i c dt q ≤ 1

def inputPair {p : Parameter} (d : Input p) (i : Instance) :=
  (main p).accepts d ∧ finite.accepts i ∧ links d i

def mainInf {p : Parameter} (d : Input p) : ℝ :=
  sInf {v | ∃ x, (main p).feasible d x ∧ (main p).value d x = v}

/-- A reporting convention, never inserted into policy feasibility. -/
def boundReport {p : Parameter} (d : Input p) (lo hi : ℝ) : Prop :=
  lo ≤ mainInf d ∧ mainInf d ≤ hi ∧
  (∀ x, (main p).feasible d x → lo ≤ (main p).value d x) ∧
  ∃ x, (main p).feasible d x ∧ (main p).value d x ≤ hi

theorem finiteInf (i : Instance) :
    TwoCurvePricing.optimum i =
    sInf {v | ∃ t, finite.feasible i t ∧ finite.value i t = v} := rfl

/-- Two independent policy coordinates, not a lexicographic objective. -/
abbrev Solution (p : Parameter) := Plan p × Tree

def feasible {p : Parameter} (d : Input p) (i : Instance) (z : Solution p) :=
  (main p).feasible d z.1 ∧ finite.feasible i z.2

def reports {p : Parameter} (d : Input p) (i : Instance) (z : Solution p) : ℝ × ℝ :=
  ((main p).value d z.1,finite.value i z.2)

theorem objectiveCoordinates {p : Parameter} (d : Input p) (i : Instance) (z : Solution p) :
    reports d i z =
    ((model p).value d z.1, max (1 - revenue i false i.lengths i.inventory z.2 /
      i.benchmark false) (1 - revenue i true i.lengths i.inventory z.2 /
      i.benchmark true)) ∧
    (main p).sense = .min ∧ finite.sense = .min :=
  ⟨rfl,rfl,rfl⟩

/-- The complete relation keeps both observed objects and both values. -/
def joint {p : Parameter} (d : Input p) (i : Instance)
    (x : Plan p) (t : Tree) (v r : ℝ) :=
  ∃ z : Solution p, feasible d i z ∧ z.1 = x ∧ z.2 = t ∧ reports d i z = (v,r)

theorem jointIff {p : Parameter} (d : Input p) (i : Instance)
    (x : Plan p) (t : Tree) (v r : ℝ) :
    joint d i x t v r ↔ PlanGraph.Reachable (submitted p) d x v ∧
      PlanGraph.Reachable finite i t r := by
  constructor
  · rintro ⟨⟨y,u⟩,⟨hy,hu⟩,rfl,rfl,he⟩
    exact ⟨⟨y,hy,rfl,congrArg Prod.fst he⟩,⟨u,hu,rfl,congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨y,hy,rfl,rfl⟩,⟨u,hu,rfl,rfl⟩⟩
    exact ⟨(y,u),⟨hy,hu⟩,rfl,rfl,rfl⟩

/-- The bound reference has no fields for a finite instance, tree or its
    regret. Quantify over every way of supplying that side data, keeping
    precisely the official observed plan and value. -/
def projection (p : Parameter) (side : Input p → Instance) : Main p where
  Raw := fun _ => Solution p
  accepts := fun d => inputPair d (side d)
  feasible := fun d z => feasible d (side d) z
  observe := fun d z => (main p).observe d z.1
  value := fun d z => (reports d (side d) z).1
  sense := (main p).sense

theorem exactProjection {p : Parameter} (side : Input p → Instance) (d : Input p)
    (x : Plan p) (v : ℝ) :
    PlanGraph.Reachable (projection p side) d x v ↔
      ∃ t r, joint d (side d) x t v r := by
  constructor
  · rintro ⟨z,hz,ho,hv⟩
    exact ⟨z.2,(reports d (side d) z).2,z,hz,ho,rfl,Prod.ext hv rfl⟩
  · rintro ⟨t,r,z,hz,ho,_,he⟩
    exact ⟨z,hz,ho,congrArg Prod.fst he⟩

theorem noLossOnAllowedTrees {p : Parameter} (side : Input p → Instance) (d : Input p)
    (hi : allowed (side d)) (x : Plan p) (v : ℝ) :
    PlanGraph.Reachable (projection p side) d x v ↔
    PlanGraph.Reachable (submitted p) d x v := by
  constructor
  · rintro ⟨z,hz,hx,hv⟩
    exact ⟨z.1,hz.1,hx,hv⟩
  · rintro ⟨y,hy,hx,hv⟩
    exact ⟨(y,off (side d).lengths),⟨hy,off_valid _ _ _ hi.1⟩,hx,hv⟩

/-- A condition on any alternative encoding of the extra outputs. Only
    P_info for the public posted prices is used, regardless of all other
    restrictions, the private representation and the objective. -/
def keepsInfo {p : Parameter} (m : Main p) : Prop :=
  ∀ d (z : m.Raw d), m.feasible d z → necessaryInfo p d (m.observe d z)

theorem projectionKeeps {p : Parameter} (side : Input p → Instance) :
    keepsInfo (projection p side) := by
  intro d z hz
  exact actualNecessity hz.1

theorem mainKeeps (p : Parameter) : keepsInfo (submitted p) :=
  fun _ _ hz => actualNecessity hz

end
end Pricing522
#print axioms Pricing522.ordinaryAgreement
#print axioms Pricing522.finiteInf
#print axioms Pricing522.objectiveCoordinates
#print axioms Pricing522.jointIff
#print axioms Pricing522.exactProjection
#print axioms Pricing522.noLossOnAllowedTrees
#print axioms Pricing522.projectionKeeps
#print axioms Pricing522.mainKeeps
