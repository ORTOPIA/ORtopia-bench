import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
open WholeReference PlanGraph MeasureTheory Set
open scoped ENNReal
namespace DemandDomain
noncomputable section
set_option autoImplicit false
variable {a : Parameter} {d : Input a}
def A1 (d : Input a) := ∀ z ∈ d.netDomain, ∀ᵐ e ∂d.noise, 0 ≤ d.nominal z + e

theorem zeroRevenue (h : A1 d) {r p : ℝ} (hz : p-r ∈ d.netDomain) :
    profit d r p 0 = 0 := by
  have hj : sales d r p 0 = 0 := by
    unfold sales
    calc
      _ = ∫ _e : ℝ, (0:ℝ) ∂d.noise := integral_congr_ae (by
        filter_upwards [h _ hz] with e he using min_eq_left he)
      _ = 0 := by simp
  simp [profit,hj]

theorem negativePrice (ok : primitive d) (h : A1 d) {r p q : ℝ}
    (hz : p-r ∈ d.netDomain) (hp : p < 0) (hq : 0 ≤ q) :
    profit d r p q ≤ 0 := by
  have hs : 0 ≤ sales d r p q := by
    apply integral_nonneg_of_ae
    filter_upwards [h _ hz] with e he using le_min hq he
  exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hp.le hs) (mul_nonneg ok.1 hq))

theorem best (ok : primitive d) (h : A1 d) (x : Plan a) (hr : 0 ≤ x.subsidy) :
    (∀ p q, admissible d x.subsidy p q → profit d x.subsidy p q ≤ profit d x.subsidy x.price x.units) ↔
    (∀ p q, p-x.subsidy ∈ d.netDomain ∧ 0 ≤ q → profit d x.subsidy p q ≤ profit d x.subsidy x.price x.units) := by
  constructor
  · intro opt p q hz
    by_cases hp : 0 ≤ p
    · exact opt p q ⟨hp,hz.2,hz.1,h _ hz.1⟩
    · have z : d.cost+x.subsidy-x.subsidy ∈ d.netDomain := by simpa using ok.2.1
      have vz := opt (d.cost+x.subsidy) 0 ⟨add_nonneg ok.1 hr,le_rfl,z,h _ z⟩
      rw [zeroRevenue h z] at vz
      exact le_trans (negativePrice ok h hz.1 (lt_of_not_ge hp) hz.2) vz
  · exact fun opt p q hv => opt p q ⟨hv.2.2.1,hv.2.1⟩

theorem constraints (ok : primitive d) (h : A1 d) (x : Plan a) :
    (model a).feasible d x ↔ (submitted a).feasible d x := by
  constructor
  · rintro ⟨hr,⟨hp,hq,hz,_⟩,ht,ho⟩
    exact ⟨hr,⟨hp,hz⟩,hq,ht,(best ok h x hr).mp ho⟩
  · rintro ⟨hr,⟨hp,hz⟩,hq,ht,ho⟩
    exact ⟨hr,⟨hp,hq,hz,h _ hz⟩,ht,(best ok h x hr).mpr ho⟩

theorem full (d : Input a) (ok : (model a).accepts d) (h : A1 d) (y : Plan a) (v : Value a) :
    Reachable (model a) d y v ↔ Reachable (submitted a) d y v := by
  constructor
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok h x).mp hx,hy,hv⟩
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok h x).mpr hx,hy,hv⟩
end
end DemandDomain
#print axioms DemandDomain.zeroRevenue
#print axioms DemandDomain.negativePrice
#print axioms DemandDomain.best
#print axioms DemandDomain.constraints
#print axioms DemandDomain.full


namespace SubsidyFloor
noncomputable section
set_option maxHeartbeats 8000000
def coin : Measure ℝ := (2:ℝ≥0∞)⁻¹ • Measure.dirac ((-7/4):ℝ) + (2:ℝ≥0∞)⁻¹ • Measure.dirac ((7/4):ℝ)
def datum : Input () := ⟨Icc 0 1, fun z => 2-z,coin,1,11/8⟩
def sale : Plan () := ⟨2,9/4,7/2⟩
theorem single {a : ℝ} {f : ℝ → ℝ} : Integrable f (Measure.dirac a) := by
  apply (integrable_const (f a)).congr
  simp [Filter.EventuallyEq,ae_dirac_eq]
theorem split (f : ℝ → ℝ) :
    (∫ e, f e ∂coin) = (f (-7/4)+f (7/4))/2 := by
  unfold coin
  rw [integral_add_measure ((single).smul_measure (by simp))
      ((single).smul_measure (by simp))]
  simp [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring
theorem atom (P : ℝ → Prop) : (∀ᵐ e ∂coin, P e) ↔ P (-7/4) ∧ P (7/4) := by
  simp [coin,ae_add_measure_iff,ae_iff,Measure.smul_apply,Measure.dirac_apply']
theorem legal : primitive datum := by
  refine ⟨by norm_num [datum],by norm_num [datum],by norm_num [datum],?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz; change z ∈ Icc (0:ℝ) 1 at hz; change 0 < 2-z; linarith [hz.2]
  · intro u _ v _ h; change 2-v < 2-u; linarith
  · exact (differentiable_const _ |>.sub differentiable_id).differentiableOn
  · refine (differentiableOn_const (-1)).congr ?_
    intro z hz
    have h := ((hasDerivAt_const z (2:ℝ)).sub (hasDerivAt_id z))
    simpa [datum] using h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) z hz)
  · constructor
    simp [datum,coin,Measure.add_apply,Measure.smul_apply, ENNReal.inv_two_add_inv_two]
  · change Integrable (fun e : ℝ => e) coin
    unfold coin
    exact (single.smul_measure (by simp)).add_measure (single.smul_measure (by simp))
  · change (∫ e : ℝ, e ∂coin) = 0
    rw [split]; norm_num
theorem expected (p q : ℝ) : sales datum 2 p q = (min q (9/4-p)+min q (23/4-p))/2 := by
  unfold sales
  rw [show datum.noise = coin by rfl, split]
  dsimp [datum]
  ring_nf
theorem chosen : (model ()).feasible datum sale := by
  have hh : sales datum 2 (9/4) (7/2) = 7/4 := by rw [expected]; norm_num
  refine ⟨by norm_num [sale],?_,?_,?_⟩
  · refine ⟨by norm_num [sale],by norm_num [sale],by norm_num [sale,datum],?_⟩
    rw [show datum.noise = coin by rfl,atom]
    norm_num [sale,datum]
  · change 11/8 ≤ sales datum 2 (9/4) (7/2)
    rw [hh]; norm_num
  · intro p q hp
    change profit datum 2 p q ≤ profit datum 2 (9/4) (7/2)
    have hl : (2:ℝ) ≤ p := by
      have a : p-2 ∈ Icc (0:ℝ) 1 := hp.2.2.1
      linarith [a.1]
    have hu : p ≤ (9:ℝ)/4 := by
      have a := hp.2.2.2
      rw [show datum.noise = coin by rfl,atom] at a
      have e := a.1
      dsimp [datum,sale] at e
      linarith
    unfold profit
    rw [hh, expected]
    change p * ((min q (9/4-p)+min q (23/4-p))/2) - 1*q ≤ 9/4*(7/4) - 1*(7/2)
    have hq := min_le_left q (23/4-p)
    have h1 := mul_le_mul_of_nonneg_left (min_le_right q (9/4-p)) hp.1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right q (23/4-p)) (sub_nonneg.mpr hl)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu)]
theorem rejected : ¬ (submitted ()).feasible datum sale := by
  intro h
  have h1 := h.2.2.2.2 (5/2) (13/4) (by norm_num [datum,sale])
  change profit datum 2 (5/2) (13/4) ≤ profit datum 2 (9/4) (7/2) at h1
  unfold profit at h1
  rw [expected,expected] at h1
  norm_num [datum] at h1
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model ()) (b:=submitted ()) datum sale legal chosen ?_ (h ())
  rintro ⟨y,hy,hp,_⟩
  change y = sale at hp
  subst y
  exact rejected hy
def clipped (p q : ℝ) := ∫ e, min q (max (datum.nominal (p-2)+e) 0) ∂coin
theorem clipValue (p q : ℝ) :
    clipped p q = (min q (max (9/4-p) 0)+min q (max (23/4-p) 0))/2 := by
  unfold clipped
  rw [split]
  dsimp [datum]
  ring_nf
theorem clipPlan : clipped 3 (11/4) = 11/8 ∧
    (∀ p q : ℝ, p-2 ∈ datum.netDomain → 0 ≤ q →
      p * clipped p q - q ≤ 3 * clipped 3 (11/4) - 11/4) ∧
    ¬admissible datum 2 3 (11/4) ∧ sales datum 2 3 (11/4) < datum.target := by
  have s : clipped 3 (11/4) = 11/8 := by rw [clipValue]; norm_num
  refine ⟨s,?_,?_,?_⟩
  · intro p q hr hq
    change p-2 ∈ Icc (0:ℝ) 1 at hr
    have hl : (2:ℝ) ≤ p := by linarith [hr.1]
    have hu : p ≤ (3:ℝ) := by linarith [hr.2]
    rw [s,clipValue,max_eq_left (by linarith : (0:ℝ) ≤ 23/4-p)]
    have q0 := min_le_left q (23/4-p)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right q (23/4-p)) (sub_nonneg.mpr hl)
    by_cases e : p ≤ 9/4
    · rw [max_eq_left (sub_nonneg.mpr e)]
      have h1 := mul_le_mul_of_nonneg_left (min_le_right q (9/4-p)) (by linarith : 0 ≤ p)
      nlinarith [sq_nonneg (p-5/2)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge e)),min_eq_right hq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu)]
  · intro h
    have a := h.2.2.2
    rw [show datum.noise = coin by rfl,atom] at a
    norm_num [datum] at a
  · rw [expected]; norm_num [datum]
end
end SubsidyFloor
#print axioms SubsidyFloor.split
#print axioms SubsidyFloor.atom
#print axioms SubsidyFloor.legal
#print axioms SubsidyFloor.expected
#print axioms SubsidyFloor.chosen
#print axioms SubsidyFloor.rejected
#print axioms SubsidyFloor.separation
#print axioms SubsidyFloor.clipValue
#print axioms SubsidyFloor.clipPlan
