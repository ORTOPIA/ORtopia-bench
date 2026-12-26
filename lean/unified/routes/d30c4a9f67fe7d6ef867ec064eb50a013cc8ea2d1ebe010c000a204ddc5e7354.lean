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
open WholeReference MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1600000
namespace Trace82
variable {p : GParam}

def trunc (t : T p) (w : Path p) : Path p :=
  fun s i => if s ≤ t then w s i else 0

/-- The source supplies coefficients as functions of the observed history.
    Interpret every coefficient lookup in the AST at precisely that history. -/
def historyData (d : GInput p) : GInput p :=
  { d with cost := fun t w => d.cost t (trunc t w)
           stateMatrix := fun t w => d.stateMatrix t (trunc t w)
           previousMatrix := fun t s w => d.previousMatrix t s (trunc t w)
           rhs := fun t w => d.rhs t (trunc t w)
           resourceMatrix := fun t w => d.resourceMatrix t (trunc t w)
           minimum := fun t w => d.minimum t (trunc t w) }

def Level (d : GInput p) (t : T p) (f : Path p → ℝ) : Prop :=
  ∀ g : (Path p → Prop) → Prop,
    (g (fun w => w ∈ d.support) ∧
      (∀ e, g e → g (fun w => w ∈ d.support ∧ ¬ e w)) ∧
      (∀ a : Nat → Path p → Prop, (∀ n, g (a n)) → g (fun w => ∃ n, a n w)) ∧
      ∀ s : T p, s.val ≤ t.val → ∀ (j : Fin (p.info s)) (b : ℝ),
        g (fun w => w ∈ d.support ∧ w s j ≤ b)) →
      ∀ b : ℝ, g (fun w => w ∈ d.support ∧ f w ≤ b)

def scalar (t : T p) (f : Path p → ℝ) : Prop :=
  (∀ w, f w = f (trunc t w)) ∧ Measurable (fun w => f (trunc t w))

def adapted (x : GPlan p) : Prop :=
  ∀ t, (∀ w, x.action t w = x.action t (trunc t w)) ∧
    ∀ i, Measurable (fun w => x.action t (trunc t w) i)

def matchesOn (d : GInput p) (x y : GPlan p) : Prop :=
  ∀ w, w ∈ d.support → ∀ t, x.action t w = y.action t w

/-- Probability and scalar coordinate extension laws only. In particular
    no property here mentions feasible decisions, costs or optimization. -/
structure Laws (d : GInput p) : Prop where
  supported : ∀ᵐ w ∂d.law, w ∈ d.support
  indicator : ∀ (e : Path p → Prop) (f : Path p → ℝ),
      (∀ w, e w → f w = 1) → (∀ w, ¬e w → f w = 0) →
      (((∫ w, f w ∂d.law) = 1) ↔ ∀ᵐ w ∂d.law, e w)
  restrict : ∀ t f, scalar t f → Level d t f
  extend : ∀ t f, Level d t f →
    (∀ w, w ∈ d.support → ∀ u, u ∈ d.support → trunc t w = trunc t u → f w = f u) →
    ∃ v, scalar t v ∧ ∀ w, w ∈ d.support → v w = f w

def row (d : GInput p) (w : Path p) (a : (s : T p) → D p s) : Prop :=
  ∀ t : T p,
  (∀ i : Fin (p.decision t), i.val < p.integers t → ∃ z : Int, a t i = (z : ℝ)) ∧
  (∀ r : Fin (p.rows t), d.minimum t (trunc t w) r ≤ ∑ i, d.resourceMatrix t (trunc t w) r i * a t i) ∧
  ∀ r, (∑ i, d.stateMatrix t (trunc t w) r i * a t i) +
    (∑ s : T p, if s.val+1 = t.val then (∑ i, d.previousMatrix t s (trunc t w) r i * a s i) else 0) =
      d.rhs t (trunc t w) r
def cost (d : GInput p) (w : Path p) (a : (s : T p) → D p s) :=
  ∑ t, ∑ i, d.cost t (trunc t w) i * a t i
def direct (x : GPlan p) (w : Path p) := fun t => x.action t w
def usePast (x : GPlan p) (w : Path p) := fun t => x.action t (trunc t w)
def traced (d : GInput p) (x : GPlan p) (w : Path p) :=
  w ∈ d.support ∧ row d w (direct x w)
def agrees (d : GInput p) (x : GPlan p) : Prop :=
  ∀ t w, w ∈ d.support → ∀ u, u ∈ d.support → trunc t w = trunc t u → x.action t w = x.action t u

theorem trunc_eq (t : T p) (u v : Path p) :
    trunc t u = trunc t v ↔ ∀ s : T p, s.val ≤ t.val → ∀ i, u s i = v s i := by
  constructor
  · intro h s hs i
    have e : s ≤ t := hs
    simpa only [trunc,if_pos e] using congrFun (congrFun h s) i
  · intro h
    funext s i
    unfold trunc
    split
    · exact h s (by assumption) i
    · rfl

theorem extendPolicy (d : GInput p) (L : Laws d) (x : GPlan p)
    (h : (submitted p).feasible (historyData d) x) :
    ∃ y, adapted y ∧ matchesOn d y x := by
  have aux (t : T p) (i : Fin (p.decision t)) :=
    L.extend t (fun w => x.action t w i)
      (fun g hg b => h.2.1 t g hg i b)
      (fun w hw u hu eq => h.1 t w hw u ⟨hu,(trunc_eq t w u).mp eq⟩ i)
  let f (t : T p) (i : Fin (p.decision t)) := Classical.choose (aux t i)
  have v (t : T p) (i : Fin (p.decision t)) := Classical.choose_spec (aux t i)
  exact ⟨⟨fun t w i => f t i w⟩,
    fun t => ⟨fun w => funext (fun i => (v t i).1.1 w),fun i => (v t i).1.2⟩,
    fun w hw t => funext (fun i => (v t i).2 w hw)⟩

theorem reverse (d : GInput p) (L : Laws d) (x y : GPlan p)
    (hx : (submitted p).feasible (historyData d) x)
    (hy : adapted y) (hm : matchesOn d y x) : (gold p).feasible d y := by
  have a : ∀ᵐ w ∂d.law, traced d x w := by
    refine (L.indicator (traced d x) _ ?_ ?_).mp hx.2.2.1
    · exact fun w h => if_pos h
    · exact fun w h => if_neg h
  refine ⟨hy,?_⟩
  filter_upwards [a] with w hw
  have he : usePast y w = direct x w :=
    funext (fun t => ((hy t).1 w).symm.trans (hm w hw.1 t))
  have h : row d w (usePast y w) := he.symm ▸ hw.2
  exact fun t => ⟨⟨(h t).1,(h t).2.1⟩,(h t).2.2⟩
theorem positive (d : GInput p) (hd : (gold p).accepts d) (L : Laws d) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (∫ w, (if w ∈ d.support then 1 + |cost d w (direct x w)| else 0) ∂d.law) > 0 := by
  letI : IsProbabilityMeasure d.law := hd.1
  let f := fun w => cost d w (usePast x w)
  have hi : Integrable f d.law := hd.2.2.2.2.2.2.2.2 x hx
  have ae :
      (fun w => if w ∈ d.support then 1 + |cost d w (direct x w)| else 0)
        =ᵐ[d.law] (fun w => (1:ℝ) + |f w|) := by
    filter_upwards [L.supported] with w hw
    have e : direct x w = usePast x w := funext fun t => (hx.1 t).1 w
    change (if w ∈ d.support then 1 + |cost d w (direct x w)| else 0) = _
    rw [if_pos hw,e]
  rw [integral_congr_ae ae,integral_add (integrable_const _) hi.abs]
  have hz : (0 : ℝ) ≤ ∫ w, |f w| ∂d.law := integral_nonneg (fun _ => abs_nonneg _)
  have ho : (∫ _w, (1:ℝ) ∂d.law) = 1 := by simp
  rw [ho]
  exact add_pos_of_pos_of_nonneg zero_lt_one hz

theorem forward (d : GInput p) (hd : (gold p).accepts d) (L : Laws d) (x : GPlan p)
    (hx : (gold p).feasible d x) : (submitted p).feasible (historyData d) x := by
  refine ⟨?_,?_,?_,positive d hd L x hx⟩
  · intro t w _ u h i
    have e := (trunc_eq t w u).mpr h.2
    exact congrFun (((hx.1 t).1 w).trans ((congrArg (x.action t) e).trans ((hx.1 t).1 u).symm)) i
  · intro t g hg i b
    exact L.restrict t (fun w => x.action t w i)
      ⟨fun w => congrFun ((hx.1 t).1 w) i, (hx.1 t).2 i⟩ g hg b
  · refine (L.indicator (traced d x) _ ?_ ?_).mpr ?_
    · exact fun w h => if_pos h
    · exact fun w h => if_neg h
    filter_upwards [L.supported,hx.2] with w hw hr
    refine ⟨hw,?_⟩
    have e : direct x w = usePast x w := funext fun t => (hx.1 t).1 w
    rw [e]
    exact fun t => ⟨(hr t).1.1,(hr t).1.2,(hr t).2⟩

theorem value (d : GInput p) (L : Laws d) (x y : GPlan p) (hy : adapted y)
    (hm : matchesOn d y x) :
    (gold p).value d y = (submitted p).value (historyData d) x := by
  change (∫ w, cost d w (usePast y w) ∂d.law) =
    ∫ w, (if w ∈ d.support then cost d w (direct x w) else 0) ∂d.law
  apply integral_congr_ae
  filter_upwards [L.supported] with w hw
  have e : usePast y w = direct x w :=
    funext (fun t => ((hy t).1 w).symm.trans (hm w hw t))
  simp only [if_pos hw,e]

/-- Decode unseen histories only. If a full adapted representative was
    supplied already, preserve it verbatim. -/
def decode (d : GInput p) (x : GPlan p) : GPlan p :=
  if adapted x then x else
    if h : ∃ y, adapted y ∧ matchesOn d y x then Classical.choose h else x

theorem spec (d : GInput p) (L : Laws d) (x : GPlan p)
    (h : (submitted p).feasible (historyData d) x) :
    adapted (decode d x) ∧ matchesOn d (decode d x) x := by
  unfold decode
  by_cases a : adapted x
  · rw [if_pos a]
    exact ⟨a,fun _ _ _ => rfl⟩
  · have h' := extendPolicy d L x h
    rw [if_neg a,dif_pos h']
    exact Classical.choose_spec h'

def output (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with
    accepts := fun d => (submitted p).accepts (historyData d)
    feasible := fun d x => (submitted p).feasible (historyData d) x
    observe := fun d x => decode d x
    value := fun d x => (submitted p).value (historyData d) x}
end Trace82

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Trace82.Laws d}
    (Trace82.output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    have h : Trace82.adapted x := hx.1
    have dec : Trace82.decode d x = x := if_pos h
    exact ⟨x,Trace82.forward d hd.1 hd.2 x hx,dec,
      (Trace82.value d hd.2 x x h (fun _ _ _ => rfl)).symm⟩
  · intro d hd x hx
    obtain ⟨a,b⟩ := Trace82.spec d hd.2 x hx
    exact ⟨Trace82.decode d x, Trace82.reverse d hd.2 x _ hx a b,rfl,Trace82.value d hd.2 x _ a b⟩
end
#print axioms effective


#check effective

#check effective
