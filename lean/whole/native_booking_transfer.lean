import WholeReference
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
open MeasureTheory
open scoped BigOperators Classical
open AdaptedBookingScopes
namespace NativeBooking
set_option maxHeartbeats 1000000
noncomputable section
abbrev par : Parameter := ⟨1,1,1,1⟩
def emptyPath : Path par := fun _ _ => 0
def data : Input par := ⟨Measure.dirac emptyPath, fun _ _ => 1, fun _ => 1⟩
def alwaysBook : Rule par := ⟨fun _ _ => some 0⟩
def obsCDF (t : K par) (j : J par) (z : ℝ) : ℝ :=
  (data.law {w | w t j ≤ z}).toReal

theorem cdfNonneg (t : K par) (j : J par) (z : ℝ) (hz : 0≤z) : obsCDF t j z = 1 := by
  have hm : MeasurableSet {w : Path par | w t j ≤ z} :=
    measurableSet_le ((measurable_pi_apply j).comp (measurable_pi_apply t)) measurable_const
  simp [obsCDF, data, Measure.dirac_apply' _ hm, Set.indicator, emptyPath, hz]

theorem admitted : (WholeReference.model par).accepts data := by
  refine ⟨⟨⟨by decide, inferInstanceAs (IsProbabilityMeasure (Measure.dirac emptyPath)),
    fun _ => by norm_num [data], fun _=>⟨1,fun _=>Or.inr rfl⟩,?_,?_⟩,?_,True.intro⟩,
    by decide,by decide⟩
  · intro t
    constructor
    · simp [data,ae_dirac_eq,Filter.eventually_pure,emptyPath]
    · intro j
      constructor
      · change Integrable (fun w : Path par => w t j) (Measure.dirac emptyPath)
        apply (integrable_const (0:ℝ)).congr
        rw [Filter.EventuallyEq,ae_dirac_eq]
        exact Filter.eventually_pure.mpr rfl
      · change ContinuousOn (obsCDF t j) (Set.Ioi 0)
        exact continuousOn_const.congr (fun z hz => cdfNonneg t j z (le_of_lt hz))
  · intro h _hm
    change data.law {w | ∀ t : Fin 1, w t ∈ h t} = ∏ t : Fin 1, data.law {w | w t ∈ h t}
    simp only [Fin.prod_univ_one]
    congr 1
    ext w
    simp [Fin.forall_fin_one]
  · refine ⟨by decide,fun _=>⟨1,by norm_num [data]⟩,?_⟩
    intro t j
    refine ⟨1,by norm_num,?_⟩
    intro z hz
    change obsCDF t j z = obsCDF t j 0 + (1-obsCDF t j 0)*min 1 (z/1)
    simp [cdfNonneg _ _ z hz, cdfNonneg _ _ 0 (le_refl _)]

private def seats (d : Input par) (i : I par) : Action par → Nat
  | none => 0
  | some j => d.useSeats i j

theorem referencePlan : (WholeReference.model par).feasible data alwaysBook := by
  constructor
  · intro t
    exact measurable_const
  · filter_upwards [] with w
    intro i
    constructor
    · change (∑ u : T par, (seats data i (alwaysBook.accept u w) : ℝ)) ≤ data.capacity i
      simp [seats,alwaysBook,data,T,par,Fin.sum_univ_one]
    · intro t
      change (seats data i (alwaysBook.accept t w) : ℝ) ≤ data.capacity i -
        ∑ u : T par, if t.val < u.val then (seats data i (alwaysBook.accept u w) : ℝ) else 0
      fin_cases t; simp [seats,alwaysBook,data,T,par,Fin.sum_univ_one]

-- At the realized zero-fare request the frozen threshold row always gives
-- zero; the observed reference policy books the itinerary on that same path.
theorem zeroThreshold (fit : Bool) (cut : ℝ) :
    (if fit then (if (0:ℝ)>0 ∧ 0≥cut then (1:ℝ) else 0) else 0) = 0 := by
  cases fit <;> simp

theorem differentOnSupport : (WholeReference.model par).accepts data ∧
    (WholeReference.model par).feasible data alwaysBook ∧
    data.law {emptyPath} = 1 ∧
    (WholeReference.model par).observe data alwaysBook = alwaysBook ∧
    alwaysBook.accept 0 emptyPath = some 0 ∧ ∀ (fit : Bool) (cut : ℝ),
      (if fit then (if (0:ℝ)>0 ∧ 0≥cut then (1:ℝ) else 0) else 0) ≠ 1 := by
  refine ⟨admitted,referencePlan,?_,rfl,rfl,fun fit cut => ?_⟩
  · simp [data]
  · rw [zeroThreshold]; norm_num


def decline : Rule par := ⟨fun _ _ => none⟩
theorem declineFeasible (d : Input par) (hd : ∀ i, 0 ≤ d.capacity i) :
    (WholeReference.model par).feasible d decline := by
  constructor
  · intro _; exact measurable_const
  · filter_upwards [] with w
    intro i
    constructor
    · change (∑ t : T par, (seats d i (decline.accept t w) : ℝ)) ≤ d.capacity i
      simpa [seats,decline] using hd i
    · intro t
      change (seats d i (decline.accept t w) : ℝ) ≤ d.capacity i -
        ∑ u : T par, if t.val < u.val then (seats d i (decline.accept u w) : ℝ) else 0
      simpa [seats,decline] using hd i

-- In the only sales period the sum over earlier periods is empty.
theorem positiveFareChoice (d : Input par) (hd : ∀ i, 0 ≤ d.capacity i)
    (w : Path par) (positive : 0 < w 0 0) (cut : ℝ) (low : 0≤cut) (high : cut≤0) :
    (WholeReference.model par).feasible d decline ∧ decline.accept 0 w = none ∧
    (if 0 < w 0 0 ∧ cut ≤ w 0 0 then (1:ℝ) else 0) = 1 := by
  refine ⟨declineFeasible d hd,rfl,?_⟩
  have e := le_antisymm high low
  simp [e,positive,positive.le]

#print axioms positiveFareChoice
#print axioms differentOnSupport
#print axioms admitted
#print axioms referencePlan
#print axioms zeroThreshold
end
end NativeBooking
