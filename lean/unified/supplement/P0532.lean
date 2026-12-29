import Submission
import PlanGraph
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace Support
open WholeReference MeasureTheory Set
open scoped Classical
noncomputable section

def unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def square (x y : ℝ) := unit x ∧ unit y

/-- The intended normalization and restriction law, missing from accepts. -/
def Supported {p : Parameter} (d : Input p) :=
  ∀ x : Plan p, d.borelProbabilitySquare x.mass →
    x.mass square = 1 ∧ ∀ e : ℝ → ℝ → Prop,
    x.mass (fun a b => unit a ∧ unit b ∧ e a b) = x.mass e

theorem underSupport (p : Parameter) (d : Input p) (h : Supported d) (x : Plan p) :
    ((model p).feasible d x ↔ (submitted p).feasible d x) ∧
    ((model p).feasible d x → (model p).value d x = (submitted p).value d x) := by
  constructor
  · constructor
    · rintro ⟨hb,_,hm⟩
      refine ⟨hb,?_,?_⟩
      · intro e he
        exact ((h x hb).2 (fun a _ => e a)).symm.trans (hm e he).1
      · intro e he
        exact ((h x hb).2 (fun _ b => e b)).symm.trans (hm e he).2
    · rintro ⟨hb,hu,hv⟩
      refine ⟨hb,(h x hb).1,?_⟩
      intro e he
      exact ⟨((h x hb).2 (fun a _ => e a)).trans (hu e he),
        ((h x hb).2 (fun _ b => e b)).trans (hv e he)⟩
  · intro hx
    apply congrArg (d.integral 0 2)
    funext t
    have e := (h x hx.1).2 (fun a b => a + b > t)
    unfold unit at e
    dsimp only at e ⊢
    rw [e]

/- Strict interface witness. A genuine diagonal uniform law is used on
   events inside the unit square. The interface does not constrain what
   the same function returns on predicates outside this event domain.
   This witness does not contradict the supported-law theorem above. -/
def uniform (f : ℝ → Prop) : ℝ :=
  (volume {a : ℝ | unit a ∧ f a}).toReal

def data : Input () where
  borelUnit := fun e => MeasurableSet {a | e a}
  uniformMass := uniform
  borelProbabilitySquare := fun m => ∀ e : ℝ → ℝ → Prop,
    (∀ a b, e a b → square a b) → m e = uniform (fun a => e a a)
  integral := fun l r f => ∫ a in Icc l r, f a

def plan : Plan () :=
  ⟨fun e => if e 2 2 then 0 else uniform (fun a => e a a)⟩

theorem one : uniform (fun _ => True) = 1 := by
  have e : {a : ℝ | unit a ∧ True} = Icc (0:ℝ) 1 := by ext; simp [unit]
  unfold uniform
  rw [e,Real.volume_Icc]
  norm_num

theorem legal : (model ()).feasible data plan := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    have h : ¬ e 2 2 := by
      intro h
      have hh := (he 2 2 h).1.2
      norm_num at hh
    exact if_neg h
  · change plan.mass square = 1
    have h : ¬ square 2 2 := by norm_num [square,unit]
    change (if square 2 2 then (0:ℝ) else uniform (fun a => square a a)) = 1
    rw [if_neg h,← one]
    unfold uniform square
    simp [and_self]
  · intro e _
    have h : ¬ unit 2 := by norm_num [unit]
    simp [plan,data,uniform,← and_assoc,show ¬(0 ≤ (2:ℝ) ∧ (2:ℝ) ≤ 1) from h]
    apply congrArg ENNReal.toReal
    apply congrArg (volume : Set ℝ → ENNReal)
    ext a
    simp only [Set.mem_setOf_eq,unit]
    tauto

theorem fails : ¬ (submitted ()).feasible data plan := by
  intro h
  have e := h.2.1 (fun _ => True) (by simp [data])
  simp [plan,data,one] at e
end
end Support

open Support
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨x,hx,he,_⟩ := ((h ()).2 data True.intro plan ((WholeReference.model ()).value data plan)).mp
    ⟨plan,legal,rfl,rfl⟩
  change x = plan at he
  subst x
  exact fails hx
#print axioms Support.underSupport
#print axioms verified
