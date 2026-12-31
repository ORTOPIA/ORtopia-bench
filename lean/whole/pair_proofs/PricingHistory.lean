import PlanGraph
import Submission
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum
namespace PricingHistory
open WholeReference PlanGraph Classical MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Parameter}
abbrev Time (p : Parameter) := Fin p.nPeriod
def Valid (d : Input p) : Prop :=
  ∀ x : Plan p, ∀ w,
    let h := d.history x.post x.target w
    let s := d.inventory x.post x.target w
    h 0 = d.firstInfo ∧ s 0 = d.initial ∧ ∀ t : Time p,
      let price := x.post (h t)
      let q := x.target (h t)
      let sales := min (d.curve price + d.shock w t) q
      h (t.val+1) = d.advance (h t) price q sales ∧ s (t.val+1) = q - sales
def profit (d : Input p) (x : Plan p) (t : Time p) (w : p.Omega) : ℝ :=
  let h := d.history x.post x.target w
  let price := x.post (h t)
  let q := x.target (h t)
  let demand := d.curve price + d.shock w t
  price * min demand q - d.penalty * max (demand-q) 0 - d.holding * max (q-demand) 0
structure Law [MeasurableSpace p.Omega] (d : Input p) (x : Plan p) where
  mu : Measure p.Omega
  realizes : ∀ f, d.expect x.post x.target f = ∫ w, f w ∂mu
  finite : ∀ i, Integrable (profit d x i) mu
theorem sales (a b : ℝ) : a - min b a = max (a - b) 0 := by
  rcases le_total a b with h|h
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
theorem constraints (d : Input p) (v : Valid d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [model,submitted]
  apply iff_of_eq
  apply congrArg (d.almostSure x.post x.target)
  funext w
  apply propext
  constructor
  · rintro ⟨_,_,h⟩ t
    exact ⟨(h t).1,(h t).2.1,(h t).2.2.1⟩
  · intro h
    obtain ⟨first,initial,updates⟩ := v x w
    refine ⟨initial,first,?_⟩
    intro t
    exact ⟨(h t).1,(h t).2.1,(h t).2.2,
      (updates t).2.trans (sales _ _),(updates t).1⟩
theorem objective [MeasurableSpace p.Omega] (d : Input p) (x : Plan p) (law : Law d x) :
    (model p).value d x = (submitted p).value d x := by
  change (∑ i, d.expect x.post x.target (profit d x i)) =
    d.expect x.post x.target (fun w => ∑ i, profit d x i w)
  simp only [law.realizes]
  exact (integral_finset_sum _ (fun i _ => law.finite i)).symm
theorem full [MeasurableSpace p.Omega] (d : Input p) (v : Valid d)
    (E : ∀ x : Plan p, (model p).feasible d x → Nonempty (Law d x))
    (y : Plan p) (cost : Value p) :
    Reachable (model p) d y cost ↔ Reachable (submitted p) d y cost := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    obtain ⟨law⟩ := E x h
    exact ⟨x,(constraints d v x).mp h,hy,(objective d x law).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    have hx := (constraints d v x).mpr h
    obtain ⟨law⟩ := E x hx
    exact ⟨x,hx,hy,(objective d x law).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,Bool,Unit⟩
  let d : Input q := ⟨0,1,0,1,1,fun _ => 0,fun _ _ => 0,false,fun _ _ _ _ => true,
    fun _ _ _ _ => 0,fun _ _ _ _ => true,fun _ _ f => f (),fun _ _ f => f ()⟩
  let x : Plan q := ⟨fun _ => 0,fun _ => 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) d x ?_ ?_ ?_ (h q)
  · norm_num [model,q,d]
  · dsimp only [submitted]
    norm_num [q,d,x]
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    exact Bool.false_ne_true hz.2.1.symm
end
end PricingHistory
#print axioms PricingHistory.sales
#print axioms PricingHistory.constraints
#print axioms PricingHistory.objective
#print axioms PricingHistory.full
#print axioms PricingHistory.separation

namespace PricingHistory
open WholeReference PlanGraph Classical MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {p : Parameter} [MeasurableSpace p.Omega]
/-- A finite observation law with a real-valued cumulative expectation.
The policy's stock target is not bounded above. -/
structure Season (d : Input p) (x : Plan p) where
  mu : Measure p.Omega
  prob : IsProbabilityMeasure mu
  realizes : ∀ f, d.expect x.post x.target f = ∫ w, f w ∂mu
  strict : ∀ A, d.almostSure x.post x.target A → ∀ᵐ w ∂mu, A w
  measured : ∀ i, AEStronglyMeasurable (profit d x i) mu
  aggregate : Integrable (fun w => ∑ i, profit d x i w) mu
  cap : ℝ
  nonneg : 0 ≤ cap
  support : ∀ᵐ w ∂mu, ∀ i t, d.low ≤ t → t ≤ d.high → d.curve t + d.shock w i ≤ cap
  penalty : 0 ≤ d.penalty
  holding : 0 ≤ d.holding
theorem upper (d : Input p) (x : Plan p) (s : Season d x) (ok : (model p).accepts d)
    (hx : (model p).feasible d x) :
    ∀ᵐ w ∂s.mu, ∀ i, profit d x i w ≤ d.high * s.cap := by
  have hx' := s.strict _ hx
  filter_upwards [hx',s.support] with w hw supp
  intro i
  let h := d.history x.post x.target w i
  let price := x.post h
  let q := x.target h
  let a := d.curve price + d.shock w i
  have lo : d.low ≤ price := (hw.2.2 i).1
  have hi : price ≤ d.high := (hw.2.2 i).2.1
  have bound : min a q ≤ s.cap := (min_le_left _ _).trans (supp i price lo hi)
  have rev := (mul_le_mul_of_nonneg_left bound (ok.2.1.trans lo)).trans
     (mul_le_mul_of_nonneg_right hi s.nonneg)
  exact (sub_le_self _ (mul_nonneg s.holding (le_max_right _ _))).trans
    ((sub_le_self _ (mul_nonneg s.penalty (le_max_right _ _))).trans rev)
theorem splitRevenue (d : Input p) (x : Plan p) (s : Season d x) (ok : (model p).accepts d)
    (hx : (model p).feasible d x) (i : Time p) : Integrable (profit d x i) s.mu := by
  letI := s.prob
  let K := d.high * s.cap
  have bound := upper d x s ok hx
  have totalGap : Integrable (fun w => ∑ j, (K - profit d x j w)) s.mu := by
    simp only [Finset.sum_sub_distrib]
    exact (integrable_const _).sub s.aggregate
  have gap : Integrable (fun w => K - profit d x i w) s.mu := by
    apply totalGap.mono' (aestronglyMeasurable_const.sub (s.measured i))
    filter_upwards [bound] with w hw
    change ‖K - profit d x i w‖ ≤ ∑ j, (K - profit d x j w)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hw i))]
    exact Finset.single_le_sum (f := fun j => K - profit d x j w)
      (fun j _ => sub_nonneg.mpr (hw j)) (Finset.mem_univ i)
  convert (integrable_const K).sub gap using 1
  funext w
  simp
theorem realSeason (d : Input p) (ok : (model p).accepts d) (v : Valid d)
    (E : ∀ x : Plan p, (model p).feasible d x → Nonempty (Season d x))
    (y : Plan p) (cost : Value p) :
    Reachable (model p) d y cost ↔ Reachable (submitted p) d y cost := by
  refine full d v ?_ y cost
  intro x hx
  obtain ⟨s⟩ := E x hx
  exact ⟨⟨s.mu,s.realizes,splitRevenue d x s ok hx⟩⟩
end
end PricingHistory
#print axioms PricingHistory.upper
#print axioms PricingHistory.splitRevenue
#print axioms PricingHistory.realSeason
