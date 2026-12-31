import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
namespace ClockDomain
open WholeReference MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
variable {p : Parameter} {d : Input p}
theorem unbounded (ok : (model p).accepts d) (s : Source p) :
    Function.Surjective (fun w => d.counts s w 1) := by
  intro m
  let t : Fin 2 → ℝ := fun i => i.val
  have MON : Monotone t := by
    intro i j hij
    exact Nat.cast_le.mpr (show i.val ≤ j.val from hij)
  have reg := ok.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e := ok.2.2.2.2.2.2.2.2.2.2.2.2.2 s 1 t (fun _ => m) (by norm_num [t]) MON
  by_contra h
  have empty : {ω : p.Sample | ∀ k : Fin 1, d.counts s ω (t k.succ) =
      d.counts s ω (t k.castSucc) + m} = ∅ := by
    ext w
    refine ⟨fun hw => False.elim (h ⟨w,?_⟩),fun hw => False.elim hw⟩
    have y := hw 0
    norm_num [t,(reg s w).1] at y
    exact y
  rw [empty,measure_empty] at e
  norm_num [t,Fintype.prod_unique] at e
  have f : (0:ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have r := Real.exp_pos (-1)
  exact (ne_of_gt (div_pos r f)) e.symm

theorem noFinite (ok : (model p).accepts d) (j : J p) : ¬Finite p.Sample := by
  intro H
  haveI := Finite.of_surjective _ (unbounded ok (.inr j))
  exact not_finite ℕ

theorem noFiniteParameters
    (a : J p → ℕ → p.Sample → ℝ) (b : J p → ℝ → ℝ)
    (c : Measure p.Sample → (p.Sample → ℝ → Nat) → Prop)
    (e : Measure p.Sample → (Nat → p.Sample → ℝ) → Prop)
    (f : Measure p.Sample → (Primitive p → (p.Sample → ℝ) → Prop) → Prop)
    (g : ((p.Sample → ℝ) → Prop) → (p.Sample → Prop) → Prop)
    (ok : (model p).accepts d) (ext : externalInputs p d a b c e f g) :
    ¬Finite p.Sample := noFinite ok ⟨0,ext.1.2.1⟩
end
end ClockDomain
#print axioms ClockDomain.unbounded
#print axioms ClockDomain.noFinite
#print axioms ClockDomain.noFiniteParameters
namespace EmptyMarket
open WholeReference MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
def p : Parameter := ⟨0,0,Unit,⊤⟩
def w : p.Sample := ()
def d : Input p where
  law := Measure.dirac w
  counts := fun _ _ _ => 0
  initial := fun _ _ => 0
  patience := fun _ _ _ _ => 0
  independentSeed := fun _ => 0
  horizon := 1
  driverRate := fun _ _ => 0
  exitRate := fun _ _ => 0
  riderRate := fun _ _ => 0
  boundary := fun n => n
  travel := fun _ _ _ => 0
  weight := fun _ _ => 0
def z : Run p where
  policy := ⟨fun _ _ _ => none⟩
  pool := fun _ _ _ => 0
  matched := fun _ _ _ _ => 0
  poolBefore := fun _ _ _ => 0
  matchedBefore := fun _ _ _ _ => 0
theorem indep (A : Finset (Primitive p)) (events : Primitive p → Set p.Sample) :
    d.law {u | ∀ s ∈ A, u ∈ events s} = ∏ s ∈ A, d.law (events s) := by
  have calcDirac (S : Set p.Sample) : d.law S = if w ∈ S then 1 else 0 := by
    change Measure.dirac w S = _
    rw [Measure.dirac_apply' w (show MeasurableSet S from trivial)]
    simp only [Set.indicator]
    split <;> rfl
  rw [calcDirac]
  simp only [Set.mem_setOf_eq]
  by_cases h : ∀ s ∈ A, w ∈ events s
  · rw [if_pos h]
    exact (Finset.prod_eq_one (fun s hs => (calcDirac _).trans (if_pos (h s hs)))).symm
  · rw [if_neg h]
    push_neg at h
    obtain ⟨a,ha,he⟩ := h
    exact (Finset.prod_eq_zero ha ((calcDirac _).trans (if_neg he))).symm
theorem admitted : (model p).accepts d := by
  refine ⟨zero_lt_one,by norm_num [d],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    exact Nat.cast_lt.mpr hij
  · intro t
    exact exists_nat_gt t
  · intro i;exact Fin.elim0 i
  · intro j;exact Fin.elim0 j
  · intro i;exact Fin.elim0 i
  · intro j;exact Fin.elim0 j
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac w))
  · exact fun _ => le_top
  · exact fun A e _ => indep A e
  · intro j;exact Fin.elim0 j
  · rintro (⟨i,_⟩|j)
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  · rintro (⟨i,_⟩|j)
    · exact Fin.elim0 i
    · exact Fin.elim0 j
theorem realized : (model p).feasible d z := by
  exact ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun j => Fin.elim0 j⟩
theorem noBoundParameters : ¬∃ a b c e f g, externalInputs p d a b c e f g := by
  rintro ⟨_,_,_,_,_,_,h⟩
  exact (Nat.lt_irrefl 0) h.1.1
theorem strictDomainGap :
    ∃ (q : GParam) (v : GInput q), (model q).accepts v ∧
      (∃ x, (model q).feasible v x) ∧ ¬∃ a b c e f g, externalInputs q v a b c e f g :=
  ⟨p,d,admitted,⟨z,realized⟩,noBoundParameters⟩
theorem strictPairGap :
    ∃ (q : GParam) (v : GInput q) (y : GPlan q) (r : GValue q), (model q).accepts v ∧
      (∃ x, (model q).feasible v x ∧ (model q).observe v x = y ∧ (model q).value v x = r) ∧
      ¬∃ a b c e f g, externalInputs q v a b c e f g ∧ submittedPairs q v a b c e f g y r := by
  refine ⟨p,d,_,_,admitted,⟨z,realized,rfl,rfl⟩,?_⟩
  rintro ⟨a,b,c,e,f,g,h,_⟩
  exact noBoundParameters ⟨a,b,c,e,f,g,h⟩
end
end EmptyMarket
#print axioms EmptyMarket.strictPairGap
#print axioms EmptyMarket.admitted
#print axioms EmptyMarket.realized
#print axioms EmptyMarket.noBoundParameters
#print axioms EmptyMarket.strictDomainGap

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ x, (WholeReference.model p).feasible d x) ∧ ¬ (∃ aux0 aux1 aux2 aux3 aux4 aux5, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5) :=
  EmptyMarket.strictDomainGap
#print axioms extensionWitness
