import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace NegativeFare
open AdaptedBookingScopes MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open scoped Classical
abbrev p : Parameter := ⟨1,1,1,1⟩
def zeroFare : Path p := fun _ _ => 0
def d : Input p := ⟨Measure.dirac zeroFare,fun _ _ => 1,fun _ => 1⟩
def x : Rule p := ⟨fun _ _ => some 0⟩
def outside : Path p := fun _ _ => -4

theorem cdf_one (t : K p) (j : J p) (z : ℝ) (hz : 0 ≤ z) :
    (d.law {w | w t j ≤ z}).toReal = 1 := by
  simp [d,Measure.dirac_apply,Set.indicator,zeroFare,hz]
theorem legal : (WholeReference.model p).accepts d := by
  refine ⟨⟨⟨le_rfl,?_,fun _ => zero_le_one,fun _ => ⟨1,fun _ => Or.inr rfl⟩,
    ?_,?_⟩,⟨Nat.zero_lt_one,fun _ => ⟨1,Nat.cast_one.symm⟩,?_⟩,True.intro⟩,
    Nat.zero_lt_one,Nat.zero_lt_one⟩
  · change IsProbabilityMeasure (Measure.dirac zeroFare)
    infer_instance
  · intro t
    constructor
    · simp [d,ae_dirac_eq,zeroFare]
    · intro j
      refine ⟨?_,?_⟩
      · apply (integrable_const (μ := Measure.dirac zeroFare) (0:ℝ)).congr
        simp [Filter.EventuallyEq,ae_dirac_eq,zeroFare]
      · refine (continuousOn_const (c := (1:ℝ))).congr ?_
        intro z hz
        exact cdf_one t j z (le_of_lt hz)
  · intro H _
    have sm (i : K p) : i = 0 := Subsingleton.elim _ _
    have eq : {w : Path p | ∀ t, w t ∈ H t} = {w : Path p | w 0 ∈ H 0} := by
      ext w
      exact ⟨fun h => h 0,fun h t => (sm t).symm ▸ h⟩
    rw [eq]
    exact (Fintype.prod_unique (f := fun t : K p => d.law {w | w t ∈ H t})).symm
  · intro t j
    refine ⟨1,zero_lt_one,?_⟩
    intro z hz
    change (d.law {w | w t j ≤ z}).toReal = (d.law {w | w t j ≤ 0}).toReal +
      (1 - (d.law {w | w t j ≤ 0}).toReal) * min 1 (z/1)
    rw [cdf_one t j z hz,cdf_one t j 0 le_rfl]
    simp
theorem good : (WholeReference.model p).feasible d x := by
  refine ⟨fun _ => measurable_const,?_⟩
  apply Filter.eventually_of_forall
  intro w i
  have s (t : T p) : (if t.val < t.val then (1:ℝ) else 0) = 0 := by simp
  constructor
  · rw [Fintype.sum_unique]
    change ((1:ℕ):ℝ) ≤ 1
    simp
  · intro t
    rw [Fintype.sum_unique]
    have h : t = (default : T p) := Subsingleton.elim _ _
    subst t
    change ((1:ℕ):ℝ) ≤ 1 - (if (default : T p).val < (default : T p).val then ((1:ℕ):ℝ) else 0)
    simp

theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x) : False := by
  change y.1.1 = x at he
  have hh := h.2.2.1 0 outside
  split at hh
  · rename_i hpos
    have pos := hpos.1 0
    norm_num [outside,p,Fin.sum_univ_one] at pos
  · obtain ⟨n,z,⟨⟨hc,hz⟩,e⟩,_⟩ := (hh 0).mp (by rw [he];rfl)
    have en := congrFun e 0
    have h1 : (n 0:ℝ) ≤ 1 := hc 0
    have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hz.1 0))
    norm_num [outside,p,Fin.sum_univ_one] at en
    linarith
end
end NegativeFare

open NegativeFare
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
