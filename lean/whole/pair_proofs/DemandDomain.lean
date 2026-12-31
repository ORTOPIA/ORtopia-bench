import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph MeasureTheory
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
