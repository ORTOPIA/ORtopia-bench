/- Identify the extra feasibility conjunct in the unmodified interface.
   For genuine paths the speed integral and full variation agree. We do
   not infer existence of a driving limit from the service objective. -/
namespace Scope39
open Repairman
theorem valid (p : GParam) [MeasurableSpace p.World] :
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ (a : Physical p), (WholeReference.model p).accepts (decode a) →
      ∀ (x : GPlan p),
       ((submitted p).feasible (decode a) x ↔
          (WholeReference.model p).feasible (decode a) x ∧ travel (decode a) x) ∧
       (WholeReference.model p).value (decode a) x = (submitted p).value (decode a) x ∧
       ((WholeReference.model p).feasible (decode a) x ∧ driving distance a x ↔
          (submitted p).feasible (decode a) x ∧ driving driveTime a x) := by
  refine ⟨rfl,?_⟩
  intro a ha x
  refine ⟨(feas _ (laws a) x).symm,rfl,?_⟩
  constructor
  · rintro ⟨hx,drive⟩
    have byGrid : driving road a x := by
      unfold driving
      rw [← sameMileage a ha x hx]
      exact drive
    have bySpeed : driving driveTime a x := by
      unfold driving
      rw [← sameTime a ha x hx]
      exact drive
    exact ⟨(feas _ (laws a) x).mp ⟨hx,convergesRoad a x byGrid⟩,bySpeed⟩
  · rintro ⟨hx,drive⟩
    have h := ((feas _ (laws a) x).mpr hx).1
    refine ⟨h,?_⟩
    unfold driving
    rw [sameTime a ha x h]
    exact drive
end Scope39
#print axioms Scope39.valid

/- The travel limit is explicitly required by the mathematical model.
   Instantiate both convergence tests by finite limits on a single
   probability space. The submission needs no additional condition. -/
noncomputable section
namespace Travel39
open Repairman Filter
open scoped Topology ENNReal
variable {p : GParam} [MeasurableSpace p.World]
def finiteDecode (a : Physical p) : GInput p :=
  { decode a with converges := fun v => ∃ l : ℝ≥0∞,
      l ≠ ∞ ∧ Tendsto (fun j => unpack (v j)) atTop (𝓝 l) }

theorem interpret (a : Physical p) : Laws (finiteDecode a) :=
  ⟨(laws a).mono,(laws a).meet,(laws a).unions,(laws a).complete⟩

theorem actual (a : Physical p) (x : GPlan p) :
    travel (finiteDecode a) x ↔ driving road a x := by
  change (∃ l : ℝ≥0∞, l ≠ ∞ ∧
    Tendsto (fun j => unpack (pack (mileage road a x j))) atTop (𝓝 l)) ↔ _
  simp only [roundTrip,driving]

theorem preserve (a : Physical p) (x : GPlan p)
    (hx : (gold p).feasible (finiteDecode a) x) : (gold p).feasible (decode a) x := by
  obtain ⟨f,g,i,j,k,l,_,h⟩ := hx
  exact ⟨f,g,i,j,k,l,h⟩

theorem complete (a : Physical p) (ha : (gold p).accepts (finiteDecode a)) (x : GPlan p) :
    ((WholeReference.model p).feasible (finiteDecode a) x ∧ driving distance a x ↔
      (submitted p).feasible (finiteDecode a) x) ∧
    (WholeReference.model p).value (finiteDecode a) x = (submitted p).value (finiteDecode a) x ∧
    ((submitted p).feasible (finiteDecode a) x → driving driveTime a x) := by
  have eq := feas _ (interpret a) x
  refine ⟨?_,rfl,?_⟩
  · rw [← eq,actual]
    apply and_congr_right
    intro hx
    unfold driving
    rw [sameMileage a ha x (preserve a x hx)]
  · intro hx
    obtain ⟨ok,h⟩ := eq.mpr hx
    have roadLimit := (actual a x).mp h
    unfold driving at roadLimit ⊢
    rw [← sameTime a ha x (preserve a x ok),sameMileage a ha x (preserve a x ok)]
    exact roadLimit
end Travel39
end
#print axioms Travel39.interpret
#print axioms Travel39.actual
#print axioms Travel39.preserve
#print axioms Travel39.complete
