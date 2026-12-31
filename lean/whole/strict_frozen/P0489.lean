import Submission
import PlanGraph
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.NormNum
open WholeReference MeasureTheory Set Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
def zeroData : Data :=
  ⟨Measure.dirac 0,Measure.dirac 0,0,1,0,0,0,0,fun _ => 0,0,0⟩
def zeroPolicy : Policy :=
  ⟨fun _ h => if h = 0 then (true,0) else (true,-1)⟩
theorem zeroValid : valid zeroData := by
  have prod (t : Finset Nat) (E : Nat → Set ℝ) :
      Measure.dirac (0 : WholeReference.Path) {w | ∀ j ∈ t, w j ∈ E j} =
      ∏ j ∈ t, Measure.dirac (0:ℝ) (E j) := by
    by_cases hv : ∀ j ∈ t, (0 : ℝ) ∈ E j
    · rw [Measure.dirac_apply_of_mem (show (0 : WholeReference.Path) ∈ {w | ∀ j ∈ t, w j ∈ E j} from hv)]
      symm
      exact Finset.prod_eq_one fun j hj => Measure.dirac_apply_of_mem (hv j hj)
    · have hp : ∃ j ∈ t, (0:ℝ) ∉ E j := by push_neg at hv; exact hv
      obtain ⟨j,hj,hn⟩ := hp
      rw [Measure.dirac_apply,indicator_of_not_mem (show (0:WholeReference.Path) ∉ {w | ∀ i ∈ t, w i ∈ E i} from hv)]
      symm
      exact Finset.prod_eq_zero hj (by simp [Measure.dirac_apply,hn])
  simp [valid,zeroData,prod,MonotoneOn]
theorem good : (model ()).feasible zeroData zeroPolicy := by
  constructor
  · intro n
    exact Measurable.ite (measurableSet_singleton (0 : Fin n → ℝ)) measurable_const measurable_const
  · intro n
    rw [show zeroData.paths = Measure.dirac 0 from rfl,ae_iff,Measure.dirac_apply,indicator_of_not_mem]
    · simp only [mem_setOf_eq,not_not]
      have hz (m : ℕ) : act zeroPolicy 0 m = (true,0) := by
        unfold act zeroPolicy
        exact if_pos rfl
      cases n <;> norm_num [stock,hz,zeroData]
theorem strictDifferent : ¬ ∀ p, PlanGraph.Equivalent (model p) (submitted p) := by
  intro h
  obtain ⟨x,hx,hp,_⟩ := ((h ()).2 zeroData zeroValid zeroPolicy _).mp ⟨zeroPolicy,good,rfl,rfl⟩
  change x = zeroPolicy at hp
  subst x
  have bad := (hx (fun _ => 1) 1).1
  have hn : (fun _ : Fin 1 => (1:ℝ)) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  norm_num [zeroPolicy,hn] at bad
#print axioms strictDifferent
