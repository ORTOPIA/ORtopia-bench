import InputContract
import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Data.Finset.Powerset
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

set_option maxHeartbeats 3000000
def sourceInput (p : GParam) (d : GInput p) : Prop :=
  ((((WholeReference.Parameter.nDate p) ≥ (2)) ∧ ((WholeReference.Input.step d) > (0))) ∧ (∀ v11 : (WholeReference.Parameter.World p), (∀ v14 : (Fin (WholeReference.Parameter.nDate p)), (((WholeReference.Input.variance d) v11 v14) ≥ (0)))) ∧ ((WholeReference.Input.observedFiltration d) (WholeReference.Input.spot d) (WholeReference.Input.variance d) (WholeReference.Input.shortRate d) (WholeReference.Input.measurable d)) ∧ ((WholeReference.Input.riskNeutralLaw d) (WholeReference.Input.spot d) (WholeReference.Input.variance d) (WholeReference.Input.shortRate d) (WholeReference.Input.expectation d)) ∧ (∀ v47 : (Fin (WholeReference.Parameter.nDate p)), (∀ v51 : (WholeReference.Parameter.World p), (∀ v54 : (WholeReference.Parameter.World p), (((Fin.val v47) = (0)) → ((((WholeReference.Input.spot d) v51 v47) = ((WholeReference.Input.spot d) v54 v47)) ∧ (((WholeReference.Input.variance d) v51 v47) = ((WholeReference.Input.variance d) v54 v47)) ∧ (((WholeReference.Input.shortRate d) v51 v47) = ((WholeReference.Input.shortRate d) v54 v47))))))))
end

open WholeReference
set_option maxHeartbeats 1300000
-- Uniqueness is the absence of a strictly later exercise after any exercise.
-- First compare the full path payments, then apply the same expectation.
theorem matchFeas (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨u,m,a⟩
    refine ⟨?_,m,fun w z t => a t w z⟩
    intro w i j h g
    have he := u w i j ⟨h.1,g⟩
    exact (ne_of_lt (show i < j from h.2)) he
  · rintro ⟨u,m,a⟩
    refine ⟨?_,m,fun t w z => a w z t⟩
    intro w i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (u w i j ⟨h.1,lt⟩ h.2)
    · exact eq
    · exact False.elim (u w j i ⟨h.2,gt⟩ h.1)

theorem matchValue (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  apply congrArg d.expectation
  funext w
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun j : Fin p.nDate => if j.val < i.val then d.shortRate w j else 0) =
      (fun j : Fin p.nDate => if j < i then d.shortRate w j else 0) from rfl]
  split <;> ring

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨x, (matchFeas p d x).mp h, rfl, (matchValue p d x).symm⟩
  · intro d _ x h
    exact ⟨x, (matchFeas p d x).mpr h, rfl, matchValue p d x⟩
theorem publicDomains (p : Parameter) (d : Input p) :
    sourceInput p d ↔ (model p).accepts d := by
  constructor
  · rintro ⟨h,v,f,r,e⟩
    exact ⟨h,v,fun w u t => e t w u,f,r⟩
  · rintro ⟨h,v,e,f,r⟩
    exact ⟨h,v,f,r,fun t w u => e w u t⟩

noncomputable section
open Classical
variable {p : Parameter}
abbrev DDate (p : Parameter) := Fin p.nDate
-- The set of exercise indices at or before t is a bijective encoding
-- of the binary action prefix, with no assumption on its cardinality.
def beforeAction (x : Plan p) (t : DDate p) (w : p.World) : Finset (DDate p) :=
  Finset.univ.filter (fun i => i ≤ t ∧ x.exercise w i)
theorem before_mem (x : Plan p) (t i : DDate p) (w : p.World) :
    i ∈ beforeAction x t w ↔ i ≤ t ∧ x.exercise w i := by
  simp [beforeAction]
def typedEvents (d : Input p) (F : DDate p → MeasurableSpace p.World) : Prop :=
    ∀ t A, d.measurable t A ↔ @MeasurableSet p.World (F t) {w | A w}
def allPrefixes (d : Input p) (x : Plan p) : Prop :=
    ∀ t (R : Finset (DDate p) → Prop), d.measurable t (fun w => R (beforeAction x t w))
theorem prefixMeas (d : Input p) (F : DDate p → MeasurableSpace p.World)
    (hf : Monotone F) (hE : typedEvents d F) (x : Plan p) :
    allPrefixes d x ↔ ∀ t, d.measurable t (fun w => x.exercise w t) := by
  constructor
  · intro h t
    have ht := h t (fun a => t ∈ a)
    simpa only [before_mem, le_refl, true_and] using ht
  · intro h t R
    apply (hE _ _).mpr
    have one : ∀ A : Finset (DDate p),
        @MeasurableSet p.World (F t) {w | beforeAction x t w = A} := by
      intro A
      have ev : {w | beforeAction x t w = A} =
          ⋂ i : DDate p, {w | (i ∈ beforeAction x t w ↔ i ∈ A)} := by
        ext w
        simp only [Set.mem_setOf_eq,Set.mem_iInter]
        exact Finset.ext_iff
      rw [ev]
      apply MeasurableSet.iInter
      intro i
      by_cases hit : i ≤ t
      · have he : @MeasurableSet p.World (F t) {w | x.exercise w i} :=
          (hf hit) _ ((hE _ _).mp (h i))
        by_cases hi : i ∈ A
        · simpa only [before_mem,hit,hi,true_and,iff_true] using he
        · simpa only [before_mem,hit,hi,true_and,iff_false] using he.compl
      · by_cases hi : i ∈ A <;> simp [before_mem,hit,hi]
    have ev : {w | R (beforeAction x t w)} =
        ⋃ a : {z : Finset (DDate p) // R z}, {w | beforeAction x t w = a.1} := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      constructor
      · exact fun hw => ⟨⟨_,hw⟩,rfl⟩
      · rintro ⟨a,e⟩
        exact e.symm ▸ a.2
    rw [ev]
    exact MeasurableSet.iUnion fun a => one a.1

theorem prefixPointwise (d : Input p) (x : Plan p) :
    (∀ t u v, (∀ i, i ≤ t → d.spot u i = d.spot v i ∧
        d.variance u i = d.variance v i ∧ d.shortRate u i = d.shortRate v i) →
        beforeAction x t u = beforeAction x t v) ↔
    (∀ t u v, (∀ i, i ≤ t → d.spot u i = d.spot v i ∧
        d.variance u i = d.variance v i ∧ d.shortRate u i = d.shortRate v i) →
        (x.exercise u t ↔ x.exercise v t)) := by
  constructor
  · intro h t u v hh
    have e : t ∈ beforeAction x t u ↔ t ∈ beforeAction x t v := by rw [h t u v hh]
    simpa only [before_mem, le_refl, true_and] using e
  · intro h t u v hh
    apply Finset.ext
    intro i
    rw [before_mem,before_mem]
    by_cases hi : i ≤ t
    · exact and_congr_right fun _ => h i u v (fun j hj => hh j (le_trans hj hi))
    · simp [hi]

def once (x : Plan p) : Prop :=
  ∀ w : p.World, (Finset.univ.filter (x.exercise w)).card ≤ 1
theorem onceIff (x : Plan p) : once x ↔
    ∀ w i j, x.exercise w i ∧ x.exercise w j → i = j := by
  constructor
  · intro h w i j hij
    exact Finset.card_le_one.mp (h w) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hij.1⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij.2⟩)
  · intro h w
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact h w i j ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
def originalActions (d : Input p) (x : Plan p) : Prop :=
    once x ∧ allPrefixes d x ∧
    ∀ t u v, (∀ i, i ≤ t → d.spot u i = d.spot v i ∧
        d.variance u i = d.variance v i ∧ d.shortRate u i = d.shortRate v i) →
        beforeAction x t u = beforeAction x t v
theorem actionsIff (d : Input p) (F : DDate p → MeasurableSpace p.World)
    (hf : Monotone F) (hE : typedEvents d F) (x : Plan p) :
    originalActions d x ↔ (submitted p).feasible d x := by
  rw [← matchFeas]
  exact and_congr (onceIff x) (and_congr (prefixMeas d F hf hE x) (prefixPointwise d x))

-- For any external data fiber, whether empty or not, compare the graph
-- of all original outcomes to the public graph. Independent data tests
-- stay attached to the data and never become action restrictions.
theorem fullFiber (d : Input p) (F : DDate p → MeasurableSpace p.World)
    (hf : Monotone F) (hE : typedEvents d F) (Extra : Type) (valid : Extra → Prop)
    (x : Plan p) (y : Value p) :
    (∃ aux, valid aux ∧ originalActions d x ∧ (submitted p).value d x = y) ↔
    (∃ aux, valid aux) ∧ PlanGraph.Reachable (model p) d x y := by
  constructor
  · rintro ⟨a,ha,hx,hy⟩
    exact ⟨⟨a,ha⟩,⟨x,(matchFeas p d x).mpr ((actionsIff d F hf hE x).mp hx),rfl,
        (matchValue p d x).trans hy⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨z,hz,he,hv⟩⟩
    change z = x at he
    subst z
    exact ⟨a,ha,(actionsIff d F hf hE x).mpr ((matchFeas p d x).mp hz),
      (matchValue p d x).symm.trans hv⟩
end
noncomputable section
variable {p : Parameter}
-- In a fixed market the Bellman statement f_V_primal constrains an
-- independently quantified supremum, not the selected policy. No
-- assertion that the Bellman recursion itself holds is needed here.
theorem allGridReturns (d : Input p) (F : DDate p → MeasurableSpace p.World)
    (hf : Monotone F) (hE : typedEvents d F) :
    {y : Value p | ∃ x, originalActions d x ∧ (submitted p).value d x = y} =
    {y : Value p | ∃ x, (model p).feasible d x ∧ (model p).value d x = y} := by
  ext y
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,(matchFeas p d x).mpr ((actionsIff d F hf hE x).mp hx),
      (matchValue p d x).trans hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,(actionsIff d F hf hE x).mpr ((matchFeas p d x).mp hx),
      (matchValue p d x).symm.trans hy⟩

-- Any operator applied to all feasible returns sees exactly the same
-- set. In particular this covers a supremum wherever it is defined.
theorem samePrimal (d : Input p) (F : DDate p → MeasurableSpace p.World)
    (hf : Monotone F) (hE : typedEvents d F)
    {V : Type} (op : Set (Value p) → V) :
    op {y : Value p | ∃ x, originalActions d x ∧ (submitted p).value d x = y} =
    op {y : Value p | ∃ x, (model p).feasible d x ∧ (model p).value d x = y} :=
  congrArg op (allGridReturns d F hf hE)

-- This equivalence is per original completed input, not a postulate
-- that each arbitrary abstract public input admits such a completion.
theorem everyOriginalInput (d : Input p) (F : DDate p → MeasurableSpace p.World)
    (hf : Monotone F) (hE : typedEvents d F) (Extra : Type) (valid : Extra → Prop)
    (market : {a // valid a}) (x : Plan p) (y : Value p) :
    (valid market.1 ∧ originalActions d x ∧ (submitted p).value d x = y) ↔
      PlanGraph.Reachable (model p) d x y := by
  constructor
  · rintro ⟨_,hx,hy⟩
    exact ⟨x,(matchFeas p d x).mpr ((actionsIff d F hf hE x).mp hx),rfl,
       (matchValue p d x).trans hy⟩
  · rintro ⟨z,hz,he,hv⟩
    change z = x at he
    subst z
    exact ⟨market.2,(actionsIff d F hf hE x).mpr ((matchFeas p d x).mp hz),
        (matchValue p d x).symm.trans hv⟩

-- Empty sample space: a structural domain witness only, never a market.
-- The public abstract predicates do not enforce nonempty probability spaces.
def ghost : Parameter := ⟨2, Empty, Unit⟩
def noPaths : Input ghost where
  step := 1
  strike := 0
  spot := fun _ _ => 0
  variance := fun _ _ => 0
  shortRate := fun _ _ => 0
  measurable := fun _ _ => True
  expectation := fun _ => ()
  observedFiltration := fun _ _ _ _ => True
  riskNeutralLaw := fun _ _ _ _ => True
theorem strictBoundary : (model ghost).accepts noPaths ∧ ¬ Nonempty ghost.World := by
  refine ⟨?_,?_⟩
  · exact ⟨⟨le_refl 2,zero_lt_one⟩,fun w => Empty.elim w,fun w => Empty.elim w,
        trivial,trivial⟩
  · rintro ⟨x⟩
    exact Empty.elim x
end
#print axioms publicDomains
#print axioms prefixMeas
#print axioms prefixPointwise
#print axioms onceIff
#print axioms actionsIff
#print axioms fullFiber
#print axioms allGridReturns
#print axioms samePrimal
#print axioms everyOriginalInput
#print axioms strictBoundary

#print axioms verified
