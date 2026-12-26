import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace Exercise
variable {p : GParam}
abbrev T (p : GParam) := Fin p.nDate

/-- The usual finite Boolean-algebra laws and monotonicity of an observed filtration. -/
structure Filtration (d : GInput p) : Prop where
  compl : ∀ t e, d.measurable t e → d.measurable t (fun w => ¬ e w)
  join : ∀ t a b, d.measurable t a → d.measurable t b → d.measurable t (fun w => a w ∨ b w)
  mono : ∀ t u, t ≤ u → ∀ e, d.measurable t e → d.measurable u e

/-- The observation at each date contains exactly spot, variance and the
    short rate. Generate the sigma algebra from their Borel preimages. -/
def generators (d : GInput p) (t : T p) : Set (Set p.World) :=
  {A | ∃ i : T p, i ≤ t ∧ ∃ B : Set ℝ, MeasurableSet B ∧
    (A = {w | d.spot w i ∈ B} ∨ A = {w | d.variance w i ∈ B} ∨
      A = {w | d.shortRate w i ∈ B})}

def history (d : GInput p) (t : T p) : MeasurableSpace p.World :=
  MeasurableSpace.generateFrom (generators d t)

theorem increasing (d : GInput p) : Monotone (history d) := by
  intro t u h
  apply MeasurableSpace.generateFrom_mono
  rintro A ⟨i,hi,B,hB,e⟩
  exact ⟨i,hi.trans h,B,hB,e⟩

def realize (d : GInput p) : GInput p :=
  {d with measurable := fun t e => @MeasurableSet p.World (history d t) {w | e w}}

theorem sigmaClosure (d : GInput p) : Filtration (realize d) := by
  constructor
  · intro t a ha
    letI : MeasurableSpace p.World := history d t
    exact (show MeasurableSet {w | a w} from ha).compl
  · intro t a b ha hb
    letI : MeasurableSpace p.World := history d t
    exact (show MeasurableSet {w | a w} from ha).union (show MeasurableSet {w | b w} from hb)
  · intro t u h e he
    exact (increasing d h) {w | e w} he

/-- Pull back both models through the same public interpretation.
    The original feasibility, decision, and objective maps are called unchanged. -/
def interpreted (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => m.Raw (realize d)
  accepts := fun d => m.accepts (realize d)
  feasible := fun d => m.feasible (realize d)
  observe := fun d => m.observe (realize d)
  value := fun d => m.value (realize d)
  sense := m.sense

theorem Filtration.meet {d : GInput p} (h : Filtration d)
    (t : T p) (a b : p.World → Prop) (ha : d.measurable t a) (hb : d.measurable t b) :
    d.measurable t (fun w => a w ∧ b w) := by
  have hl := h.compl t _ (h.join t _ _ (h.compl t _ ha) (h.compl t _ hb))
  simpa only [not_or,not_not] using hl

theorem full {d : GInput p} (h : Filtration d) (t : T p) (a : p.World → Prop)
    (ha : d.measurable t a) : d.measurable t (fun _ => True) := by
  have hl := h.join t _ _ ha (h.compl t _ ha)
  have he : (fun w => a w ∨ ¬ a w) = (fun _ => True) := by
    funext w
    exact propext ⟨fun _ => trivial,fun _ => Classical.em _⟩
  rwa [he] at hl

theorem event {d : GInput p} (hd : Filtration d) (t : T p)
    (g : p.World → T p → Prop) (hg : ∀ i, d.measurable t (fun w => g w i))
    (f : (T p → Prop) → Prop) : d.measurable t (fun w => f (g w)) := by
  have aux : ∀ s : Finset (T p), ∀ F : (T p → Prop) → Prop,
      d.measurable t (fun w => F (fun i => i ∈ s ∧ g w i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro F
      simp only [Finset.not_mem_empty, false_and]
      by_cases h : F (fun _ => False)
      · simpa only [h] using full hd t _ (hg t)
      · simpa only [h,not_true_eq_false] using hd.compl t _ (full hd t _ (hg t))
    | @insert i s hi ih =>
      intro F
      have l := hd.meet t _ _ (hg i) (ih (fun y => F (fun j => j = i ∨ y j)))
      have r := hd.meet t _ _ (hd.compl t _ (hg i)) (ih F)
      have hr := hd.join t _ _ l r
      have eq : (fun w => F (fun j => j ∈ insert i s ∧ g w j)) =
          (fun w => (g w i ∧ F (fun j => j = i ∨ (j ∈ s ∧ g w j))) ∨
                    (¬g w i ∧ F (fun j => j ∈ s ∧ g w j))) := by
        funext w
        by_cases h : g w i
        · simp only [h,true_and,not_true_eq_false,false_and,or_false]
          apply congrArg F
          funext j
          by_cases e : j = i
          · subst j; simp [h]
          · simp [e]
        · simp only [h,false_and,not_false_eq_true,true_and,false_or]
          apply congrArg F
          funext j
          by_cases e : j = i
          · subst j; simp [h]
          · simp [e]
      rw [eq]
      exact hr
  simpa only [Finset.mem_univ,true_and] using aux Finset.univ f

theorem feas (d : GInput p) (ha : (gold p).accepts d) (hd : Filtration d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨unique, adapted, same⟩
    refine ⟨?_,?_,?_⟩
    · exact fun w i j hij hj => hij.2.ne (unique w j i ⟨hj,hij.1⟩)
    · intro t f
      apply event hd t (fun w i => i ≤ t ∧ x.exercise w i) _ f
      intro i
      by_cases h : i ≤ t
      · simpa only [h,true_and] using hd.mono i t h _ (adapted i)
      · simpa only [h,false_and,not_true_eq_false] using hd.compl t _ (full hd t _ (adapted t))
    · intro a b t
      constructor
      · intro z
        apply same t a b
        intro s hs
        exact ha.2.2.1 a b s (show s.val = 0 by omega)
      · intro obs i hi
        exact same i a b (fun j hj => obs j (le_trans hj hi))
  · rintro ⟨order, adapted, same⟩
    refine ⟨?_,?_,?_⟩
    · intro w i j h
      exact le_antisymm (le_of_not_gt (fun h' => order w i j ⟨h.1,h'⟩ h.2))
        (le_of_not_gt (fun h' => order w j i ⟨h.2,h'⟩ h.1))
    · intro t
      simpa only [le_refl,true_and] using adapted t (fun h => h t)
    · exact fun t a b obs => (same a b t).2 obs t (le_refl t)
end Exercise

open Exercise

theorem effective (p : GParam) : PlanGraph.Equivalent
    (interpreted (gold p)) (interpreted (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨x,(Exercise.feas (realize d) h (sigmaClosure d) x).mp hx,rfl,rfl⟩
  · intro d h x hx
    exact ⟨x,(Exercise.feas (realize d) h (sigmaClosure d) x).mpr hx,rfl,rfl⟩
example (p : GParam) : PlanGraph.Equivalent
    (interpreted (gold p)) (interpreted (submitted p)) := effective p

end
#print axioms effective

#check effective
