import Proof
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 5800000
noncomputable section
open AdaptedBookingScopes MeasureTheory
namespace Strict34

-- With a point mass on the all-zero path, taking one seat on a positive
-- offer satisfies capacity almost surely, but not on every valid path.
abbrev p : Parameter := ⟨1,1,1,1⟩
def w0 : Path p := fun _ _ => 0
def w1 : Path p := fun _ _ => 1
def d : Input p := ⟨Measure.dirac w0,fun _ _ => 1,fun _ => 0⟩
def x : Rule p := ⟨fun _ w => if 0 < w 0 0 then some 0 else none⟩

theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hc (t : K p) (j : J p) (z : ℝ) (hz : 0 ≤ z) :
      (d.law {w | w t j ≤ z}).toReal = 1 := by
    change ((Measure.dirac w0) _).toReal = 1
    rw [Measure.dirac_apply_of_mem (show w0 ∈ {w : Path p | w t j ≤ z} from hz)]
    simp
  have hd : (WholeReference.model p).accepts d := by
    refine ⟨⟨⟨le_rfl,?_,fun _ => le_rfl,fun _ => ⟨1,fun _ => Or.inr rfl⟩,?_,?_⟩,
      ⟨by decide,fun _ => ⟨0,Nat.cast_zero.symm⟩,?_⟩,trivial⟩,by decide,by decide⟩
    · change IsProbabilityMeasure (Measure.dirac w0)
      infer_instance
    · intro t
      constructor
      · rw [show d.law = Measure.dirac w0 from rfl,ae_dirac_eq,Filter.eventually_pure]
        exact ⟨fun _ => le_rfl,fun i j _ _ => Subsingleton.elim i j⟩
      · intro j
        constructor
        · change Integrable _ (Measure.dirac w0)
          apply (integrable_const (0:ℝ)).congr
          rw [ae_dirac_eq]
          exact show (0:ℝ) = w0 t j from rfl
        · exact (continuousOn_const (c := (1:ℝ))).congr (fun z hz => hc t j z (le_of_lt hz))
    · intro h _
      simp [K,p,Fin.forall_fin_succ,Fin.prod_univ_succ]
    · intro t j
      refine ⟨1,one_pos,?_⟩
      intro z hz
      change (d.law {w | w t j ≤ z}).toReal = (d.law {w | w t j ≤ 0}).toReal +
        (1-(d.law {w | w t j ≤ 0}).toReal) * min 1 (z/1)
      rw [hc t j z hz,hc t j 0 le_rfl]
      simp
  have hx : (WholeReference.model p).feasible d x := by
    constructor
    · intro t s _
      have m : @Measurable (Path p) (Action p) _ ⊤ (x.accept t) := by
        exact Measurable.ite (measurableSet_lt measurable_const
          ((measurable_pi_apply 0).comp (measurable_pi_apply 0))) measurable_const measurable_const
      have mask : Booking.Mask t = id := by
        funext w k j
        exact if_pos ⟨by have h : t.val = 0 := by rw [Subsingleton.elim t 0]; rfl
                         exact h ▸ Nat.zero_le _,k.isLt⟩
      refine ⟨x.accept t ⁻¹' s, m (show @MeasurableSet _ ⊤ s by trivial),?_⟩
      change Booking.Mask t ⁻¹' _ = _
      rw [mask]
      rfl
    · rw [show d.law = Measure.dirac w0 from rfl,ae_dirac_eq,Filter.eventually_pure]
      intro i
      change (∑ t : T p, Booking.Seats d i (x.accept t w0)) ≤ d.capacity i ∧
        ∀ t : T p, Booking.Seats d i (x.accept t w0) ≤ d.capacity i -
          ∑ u : T p, if t.val < u.val then Booking.Seats d i (x.accept u w0) else 0
      simp [x,w0,Booking.free,d]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  have bad := hy.2.2 w1 0 (fun _ => ⟨fun _ => zero_le_one,fun i j _ => Subsingleton.elim i j⟩)
  norm_num [x,w1,d,p,Fin.sum_univ_succ] at bad

end Strict34
end
#print axioms Strict34.separate
