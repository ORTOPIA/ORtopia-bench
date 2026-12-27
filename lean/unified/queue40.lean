set_option linter.unreachableTactic false
namespace Queue40
open Physical MeasureTheory
variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
variable (family : Market I J Ω → Rule I J Ω → Prop)

-- Compare actual assignments on each sample path. The same proof applies to
-- the unrestricted causal problem and to any common class of routing rules.
theorem localPolicy (d : Market I J Ω) (hd : validInput d) (x : Rule I J Ω) :
    ((paper I J Ω family).feasible d x ↔ (submitted40 I J Ω family).feasible d x) ∧
    ((paper I J Ω family).feasible d x →
      (paper I J Ω family).value d x = (submitted40 I J Ω family).value d x) := by
  constructor
  · constructor
    · rintro ⟨g,h,s,b⟩
      refine ⟨g,h.1,h.2,?_,?_⟩
      · first | exact (limits hd h).mp s | exact s
      · first | exact (utilization hd h).mp b | exact b
    · rintro ⟨g,c,l,s,b⟩
      have h : physical d x := ⟨c,l⟩
      refine ⟨g,h,?_,?_⟩
      · first | exact (limits hd h).mpr s | exact s
      · first | exact (utilization hd h).mpr b | exact b
  · rintro ⟨_,h,_,_⟩
    first | exact finiteRate hd h | rfl

theorem equivalent :
    PlanGraph.Equivalent (paper I J Ω family) (submitted40 I J Ω family) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    have H := localPolicy family d hd x
    exact ⟨x,H.1.mp hx,rfl,(H.2 hx).symm⟩
  · intro d hd x hx
    have H := localPolicy family d hd x
    exact ⟨x,H.1.mpr hx,rfl,H.2 (H.1.mpr hx)⟩

-- The same family of sample-path decisions must be implementable
-- using the visible history, uniformly across hidden reward parameters.
theorem uniform {Θ H : Type} (world : Θ → Market I J Ω)
    (inputs : ∀ θ, validInput (world θ)) (obs : Θ → Ω → ℝ → H)
    (π : Θ → Rule I J Ω) (targets : Θ → ℝ) :
    (Visible40.policy obs π ∧
     ∀ θ, (paper I J Ω family).feasible (world θ) (π θ) ∧
      targets θ ≤ (paper I J Ω family).value (world θ) (π θ)) ↔
    (implementation40 obs π ∧
     ∀ θ, (submitted40 I J Ω family).feasible (world θ) (π θ) ∧
      targets θ ≤ (submitted40 I J Ω family).value (world θ) (π θ)) := by
  apply and_congr
  · first | exact Visible40.factor obs π | rfl
  apply forall_congr'
  intro θ
  have Hθ := localPolicy family _ (inputs θ) (π θ)
  rw [← Hθ.1]
  exact and_congr_right fun h => by rw [Hθ.2 h]
end Queue40
#print axioms Visible40.factor
#print axioms Physical.count
#print axioms Physical.integrable
#print axioms Physical.limits
#print axioms Physical.utilization
#print axioms Physical.finiteRate
#print axioms Queue40.equivalent
#print axioms Queue40.uniform
