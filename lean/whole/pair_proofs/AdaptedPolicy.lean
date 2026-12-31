import Submission
import PlanGraph
open MeasureTheory AdaptedBookingScopes PlanGraph
open scoped BigOperators
namespace AdaptedPolicy
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {p : Parameter}

-- A finite valued rule is measurable for the observed sigma-algebra
-- exactly when it has measurable fibres and factors through the observation.
theorem discrete {X Y : Type} [MeasurableSpace X] [Countable Y]
    (see : X → X) (hs : Measurable see) (idem : ∀ x, see (see x) = see x)
    (f : X → Y) :
    @Measurable X Y (MeasurableSpace.comap see inferInstance) ⊤ f ↔
    (∀ y, MeasurableSet {x | f x = y}) ∧ (∀ x z, see x = see z → f x = f z) := by
  constructor
  · intro h
    have pull (y : Y) : ∃ s : Set X, MeasurableSet s ∧ see ⁻¹' s = {x | f x = y} :=
      @h {y} trivial
    constructor
    · intro y
      obtain ⟨s,hm,e⟩ := pull y
      rw [← e]
      exact hm.preimage hs
    · intro x z hx
      obtain ⟨s,_,e⟩ := pull (f z)
      change x ∈ {u | f u = f z}
      rw [← e,Set.mem_preimage,hx]
      change z ∈ see ⁻¹' s
      rw [e]
      rfl
  · rintro ⟨meas,fac⟩
    apply @measurable_to_countable Y X ⊤ _ (MeasurableSpace.comap see inferInstance) f
    intro z
    refine ⟨{x | f x = f z},meas (f z),?_⟩
    ext x
    change f (see x) = f z ↔ f x = f z
    rw [fac (see x) x (idem x)]

def mask (t : T p) (w : Path p) : Path p :=
  fun k j => if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0

theorem seen (t : T p) (f : Path p → Action p) :
    @Measurable _ _ (MeasurableSpace.comap (mask t) inferInstance) ⊤ f ↔
    (∀ y, MeasurableSet {w | f w = y}) ∧
    ∀ w v, (∀ k : K p, t.val ≤ k.val → w k = v k) → f w = f v := by
  have hm : Measurable (mask t) := by
    apply measurable_pi_lambda
    intro k
    apply measurable_pi_lambda
    intro j
    by_cases h : t.val ≤ k.val
    · simpa [mask,h,k.isLt] using
        (show Measurable (fun w : Path p => w k j) from
          (measurable_pi_apply j).comp (measurable_pi_apply k))
    · simp [mask,h,measurable_const]
  have hi (w : Path p) : mask t (mask t w) = mask t w := by
    funext k j
    unfold mask
    split <;> simp_all only [if_true,if_false]
  have he (w v : Path p) : mask t w = mask t v ↔
      ∀ k : K p, t.val ≤ k.val → w k = v k := by
    constructor
    · intro h k hk
      funext j
      simpa [mask,hk,k.isLt] using congrFun (congrFun h k) j
    · intro h
      funext k j
      by_cases hk : t.val ≤ k.val
      · simp [mask,hk,h k hk]
      · simp [mask,hk]
  simp only [discrete (mask t) hm hi f,he]

def taken (d : Input p) (i : I p) (a : Action p) : ℝ :=
  ∑ j, (d.useSeats i j : ℝ) * (if a = some j then 1 else 0)
def used (d : Input p) (i : I p) : Action p → Nat
  | none => 0
  | some j => d.useSeats i j

theorem amount (d : Input p) (i : I p) (a : Action p) :
    taken d i a = (used d i a : ℝ) := by
  cases a <;> simp [taken,used,mul_ite]

theorem residual (f : T p → ℝ) (h : ∀ t, 0 ≤ f t) (b : ℝ)
    (cap : (∑ u, f u) ≤ b) (t : T p) :
    f t ≤ b - ∑ u : T p, if t.val < u.val then f u else 0 := by
  apply le_sub_iff_add_le.mpr
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t)] at cap
  rw [← Finset.add_sum_erase Finset.univ
    (fun u : T p => if t.val < u.val then f u else 0) (Finset.mem_univ t)]
  simp only [lt_self_iff_false,if_false,zero_add]
  apply le_trans _ cap
  exact add_le_add le_rfl (Finset.sum_le_sum (fun u _ => by split <;> [exact le_rfl; exact h u]))

theorem feasible (d : Input p) (x : Rule p) :
    (WholeReference.model p).feasible d x ↔ (submitted p).feasible d x := by
  change ((∀ t : T p, @Measurable _ _ (MeasurableSpace.comap (mask t) inferInstance) ⊤ (x.accept t)) ∧
    ∀ᵐ w ∂d.law, ∀ i, (∑ t, (used d i (x.accept t w) : ℝ)) ≤ d.capacity i ∧
      ∀ t : T p, (used d i (x.accept t w) : ℝ) ≤ d.capacity i -
        ∑ u : T p, if t.val < u.val then (used d i (x.accept u w) : ℝ) else 0) ↔
    ((∀ t a, MeasurableSet {w | x.accept t w = a}) ∧
    (∀ t : T p, ∀ w v, (∀ k : K p, t.val ≤ k.val → w k = v k) → x.accept t w = x.accept t v) ∧
    (∀ i, d.law {w | (∑ t, taken d i (x.accept t w)) > d.capacity i} = 0))
  simp only [seen,amount,ae_all_iff]
  simp only [ae_iff,not_and,not_le]
  constructor
  · rintro ⟨h,c⟩
    refine ⟨fun t => (h t).1,fun t => (h t).2,fun i => ?_⟩
    apply measure_mono_null _ (c i)
    intro w hw
    simp only [Set.mem_setOf_eq,gt_iff_lt] at hw ⊢
    exact fun h => False.elim ((not_le.mpr hw) h)
  · rintro ⟨hm,hs,hc⟩
    refine ⟨fun t => ⟨hm t,hs t⟩,fun i => ?_⟩
    apply measure_mono_null _ (hc i)
    intro w hw
    simp only [Set.mem_setOf_eq,gt_iff_lt] at hw ⊢
    apply lt_of_not_ge
    intro h
    exact hw h (residual (fun u => (used d i (x.accept u w) : ℝ)) (fun u => Nat.cast_nonneg _) _ h)

def price (w : Path p) (t : Nat) (j : J p) :=
  if h : t < p.knownPeriods then w ⟨t,h⟩ j else 0
theorem quote (w : Path p) (t : Nat) (j : J p) :
    (∑ k : K p, if k.val = t then w k j else 0) = price w t j := by
  unfold price
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨t,h⟩ : K p)]
    · simp
    · exact fun k _ hk => if_neg (fun e => hk (Fin.ext e))
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun k _ => if_neg (fun (e : k.val = t) => h (e ▸ k.isLt))

theorem value (d : Input p) (x : Rule p) :
    (WholeReference.model p).value d x = (submitted p).value d x := by
  unfold WholeReference.model AdaptedBookingScopes.model submitted
  dsimp only
  apply congrArg (fun f : Path p → ℝ => ∫ w, f w ∂d.law)
  funext w
  apply Finset.sum_congr rfl
  intro t _
  cases x.accept t w <;> simp [mul_ite,quote]
  rfl

theorem allPolicies (p : Parameter) : Equivalent (WholeReference.model p) (submitted p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · exact fun d _ x h => ⟨x,(feasible d x).mp h,rfl,(value d x).symm⟩
  · exact fun d _ x h => ⟨x,(feasible d x).mpr h,rfl,value d x⟩
end
end AdaptedPolicy
#print axioms AdaptedPolicy.discrete
#print axioms AdaptedPolicy.residual
#print axioms AdaptedPolicy.feasible
#print axioms AdaptedPolicy.value
#print axioms AdaptedPolicy.allPolicies
