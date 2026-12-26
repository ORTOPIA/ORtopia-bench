import Upgrade

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Loop BeyondCopies MeasureTheory Set
/-- The public input is evaluated by ordinary integrals. No arbitrary finiteLine
    or integral oracle survives in either model. -/
def physical (d : GInput ()) : GInput () :=
  { d with
    integral := fun a b f => ∫ t in a..b, f t
    finiteLine := fun b f => Integrable f (volume.restrict (Ico 0 b)) }
def balance (d : GInput ()) :=
  ∀ cw, A d (P d cw) = A d (Q d cw) ∧ 0 ≤ A d (P d cw)
theorem genuine (d : GInput ()) (h : (gold ()).accepts (physical d))
    (b : balance (physical d)) : measured (physical d) := by
  refine ⟨?_,fun _ => Iff.rfl,b⟩
  intro f
  change (∫ u in (0:ℝ)..d.circumference, f u) =
    ∫ u in Ico (0:ℝ) d.circumference, f u
  rw [intervalIntegral.integral_of_le (show 0 ≤ d.circumference from h.1.1.le),← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ico]

def read (m : ModelJudge.Model (GInput ()) (GPlan ()) (GValue ())) :
    ModelJudge.Model (GInput ()) (GPlan ()) (GValue ()) where
  Raw d := m.Raw (physical d)
  accepts d := (gold ()).accepts (physical d) ∧ balance (physical d)
  feasible d := m.feasible (physical d)
  observe d := m.observe (physical d)
  value d := m.value (physical d)
  sense := m.sense
theorem result (p : GParam) : PlanGraph.Equivalent (read (sevenDomain p)) (read (submitted p)) := by
  cases p
  refine ⟨rfl,?_⟩
  rintro d ⟨h,b⟩ x v
  exact (fullClaim ()).2 (physical d) ⟨h,genuine d h b⟩ x v
end R15
end
#print axioms R15.result
#check R15.result
