import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Tauto
open MeasureTheory Set
open scoped ENNReal
namespace P0528
noncomputable section
structure Data where
  L : ℝ
  W : ℝ
  Ht : ℝ
  Hmin : ℝ
  Hmax : ℝ
  K : ℝ
  speed : ℝ
  cruise : ℝ
  theta : ℝ
  ts : ℝ
  ta : ℝ
  tb : ℝ
  ft : ℝ
  tf : ℝ
  ps : ℝ
  pv : ℝ
  pm : ℝ
  lp : ℝ → ℝ → ℝ
  ld : ℝ → ℝ → ℝ
structure Design where
  S : ℝ → ℝ
  hp : ℝ → ℝ
  hd : ℝ → ℝ
  B : ℝ → ℝ → ℝ

def X (d : Data) := Icc (0:ℝ) d.L
def Y (d : Data) := Icc (0:ℝ) d.W
def line (d : Data) (f : ℝ → ℝ≥0∞) := ∫⁻ x in X d, f x
def area (d : Data) (f : ℝ → ℝ → ℝ) := line d (fun x => ∫⁻ y in Y d, ENNReal.ofReal (f x y))
def flow (d : Data) (f : ℝ → ℝ → ℝ) (x y : ℝ) := ∫ z in Icc y d.W, f x z
def phys (d : Data) (u : Design) : Prop :=
  (∀ x ∈ X d, 0 < u.S x ∧ 0 < u.hp x ∧ 0 < u.hd x) ∧
  (∀ x ∈ X d, ∀ y ∈ Y d, 0 < u.B x y) ∧
  IntegrableOn u.S (X d) ∧ IntegrableOn u.hp (X d) ∧ IntegrableOn u.hd (X d) ∧
  IntegrableOn (fun xy : ℝ × ℝ => u.B xy.1 xy.2) ((X d) ×ˢ (Y d)) ∧
  ∀ x ∈ X d, flow d d.lp x 0 * u.S x * u.hp x ≤ d.K ∧
    flow d d.ld x 0 * u.S x * u.hd x ≤ d.K ∧ d.Hmin ≤ u.hp x ∧ u.hp x ≤ d.Hmax ∧
    max d.Hmin d.Ht ≤ u.hd x ∧ u.hd x ≤ d.Hmax

def freq (u : Design) (x : ℝ) := (u.hp x)⁻¹ + (u.hd x)⁻¹
def stop (d : Data) (u : Design) := area d fun x y => (u.S x * u.B x y)⁻¹
def km (d : Data) (u : Design) := line d fun x => ENNReal.ofReal ((d.W+x) / u.S x * freq u x)
def paxFixed (d : Data) (u : Design) := area d fun x y => (flow d d.lp x y + flow d d.ld x y) / u.B x y
def fleetCruise (d : Data) (u : Design) :=
  line d fun x => ENNReal.ofReal ((d.W+x) / (u.S x * d.cruise) * freq u x)
def fleetStop (d : Data) (u : Design) :=
  area d fun x y => d.ts / (u.S x * u.B x y) * freq u x
def fleetPax (d : Data) :=
  ENNReal.ofReal (d.ta + d.tb) * (area d d.lp + area d d.ld)
def access (d : Data) (u : Design) :=
  area d fun x y => (u.S x + u.B x y) / (4*d.speed) * (d.lp x y + d.ld x y)
def waitP (d : Data) (u : Design) :=
  area d fun x y => (u.hp x / 2 + d.ta * u.S x * u.hp x * flow d d.lp x 0 / 2 +
    d.ft + d.Ht/2) * d.lp x y
def waitD (d : Data) (u : Design) :=
  area d fun x y => (d.tf + u.hd x / 2 + d.tb * u.S x * d.Ht * flow d d.ld x 0 / 2) * d.ld x y
def paxCruise (d : Data) :=
  area d fun x y => (x+y) / d.cruise * (d.lp x y + d.ld x y)
def service (d : Data) (u : Design) :=
  area d fun x y => d.tb * u.S x * u.hp x * d.lp x y * flow d d.lp x y +
    d.ta * u.S x * u.hd x * d.ld x y * flow d d.ld x y

def ProductDomain (c : ℝ) (v : ℝ≥0∞) : Prop := 0 < c ∨ v < ⊤
def product (c : ℝ) (v : ℝ≥0∞) : Option ℝ≥0∞ :=
  by classical exact if ProductDomain c v then some (ENNReal.ofReal c * v) else none

def refCost (d : Data) (u : Design) : Option ℝ≥0∞ := do
  let cs ← product (d.ps/d.theta) (stop d u)
  let vk ← product (d.pv/d.theta) (km d u)
  let vh ← product (d.pm/d.theta) (fleetCruise d u + fleetStop d u + fleetPax d)
  let fixed ← product d.ts (paxFixed d u)
  return cs + vk + vh + access d u + (waitP d u + waitD d u) + (paxCruise d + fixed + service d u)

def guarded (d : Data) (u : Design) (fleet1 v : ℝ≥0∞) : Prop :=
  let fleet := fleet1 + fleetStop d u + fleetPax d
  ProductDomain d.ps (stop d u) ∧ ProductDomain d.pv (km d u) ∧
    ProductDomain d.pm fleet ∧ ProductDomain d.ts (paxFixed d u) ∧
      v = ENNReal.ofReal (d.ps/d.theta) * stop d u + ENNReal.ofReal (d.pv/d.theta) * km d u +
      ENNReal.ofReal (d.pm/d.theta) * fleet + access d u + waitP d u + waitD d u + paxCruise d +
      ENNReal.ofReal d.ts * paxFixed d u + service d u

theorem cruiseEquivalent (d : Data) (u : Design) (speed : 0 < d.cruise) :
    fleetCruise d u = ENNReal.ofReal (d.cruise⁻¹) * km d u := by
  unfold fleetCruise km line
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr speed.le)]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem grouped (d : Data) (u : Design) (theta : 0 < d.theta) (v : ℝ≥0∞) :
    refCost d u = some v ↔ guarded d u (fleetCruise d u) v := by
  have divpos : ∀ z : ℝ, 0 < z / d.theta ↔ 0 < z := by intro z; rw [lt_div_iff theta]; simp
  unfold refCost guarded product ProductDomain
  simp only [divpos]
  by_cases a : 0 < d.ps ∨ stop d u < ⊤ <;> by_cases b : 0 < d.pv ∨ km d u < ⊤ <;>
    by_cases c : 0 < d.pm ∨ fleetCruise d u + fleetStop d u + fleetPax d < ⊤ <;>
    by_cases e : 0 < d.ts ∨ paxFixed d u < ⊤ <;> simp only [a,b,c,e,if_true,if_false] <;> simp [add_assoc,eq_comm]

theorem gptDirect (d : Data) (u : Design) (ht : 0 < d.theta) (v : ℝ≥0∞) :
    (phys d u ∧ guarded d u (fleetCruise d u) v) ↔ (phys d u ∧ refCost d u = some v) := by
  rw [grouped d u ht v]

theorem codex (d : Data) (u : Design) (ht : 0 < d.theta) (hs : 0 < d.cruise) (v : ℝ≥0∞) :
    (phys d u ∧ guarded d u (ENNReal.ofReal (d.cruise⁻¹) * km d u) v) ↔
    (phys d u ∧ refCost d u = some v) := by rw [← cruiseEquivalent d u hs,grouped d u ht v]

/-- Gemini uses grouped individual partial costs, including the four explicit
undefined branches; the remaining reference grouping is unchanged. -/
def geminiRelation (d : Data) (u : Design) (v : ℝ≥0∞) : Prop :=
  phys d u ∧ ∃ cs vk vh fixed,
    product (d.ps/d.theta) (stop d u) = some cs ∧
    product (d.pv/d.theta) (km d u) = some vk ∧
    product (d.pm/d.theta) (fleetCruise d u + fleetStop d u + fleetPax d) = some vh ∧
    product d.ts (paxFixed d u) = some fixed ∧
    cs + vk + vh + access d u + (waitP d u + waitD d u) + (paxCruise d + fixed + service d u) = v

theorem gemini (d : Data) (u : Design) (v : ℝ≥0∞) :
    geminiRelation d u v ↔ (phys d u ∧ refCost d u = some v) := by
  unfold geminiRelation refCost
  cases product (d.ps/d.theta) (stop d u) <;> cases product (d.pv/d.theta) (km d u) <;>
    cases product (d.pm/d.theta) (fleetCruise d u + fleetStop d u + fleetPax d) <;>
    cases product d.ts (paxFixed d u) <;> simp [eq_comm] <;> tauto
#print axioms codex
#print axioms gptDirect
#print axioms gemini
end
end P0528

open Set MeasureTheory
open scoped ENNReal
namespace P0528Witness
noncomputable section
def B (y : ℝ) : ℝ := if y = 0 then 1 else y
def unitI := Ioc (0:ℝ) 1
def unitMeasure := volume.restrict unitI

theorem positive (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0 < B y := by
  by_cases hz : y = 0 <;> simp [B,hz]; exact lt_of_le_of_ne hy.1 (Ne.symm hz)

theorem aeId : B =ᵐ[unitMeasure] id := by
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact ae_of_all _ (fun y hy => by simp [B,ne_of_gt hy.1])

theorem areaSpacingFinite : Integrable B unitMeasure := by
  have h : IntegrableOn (fun t : ℝ => t) unitI :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (continuous_id.intervalIntegrable 0 1)
  exact h.congr aeId.symm

theorem reciprocalDiverges : (∫⁻ y, ENNReal.ofReal ((B y)⁻¹) ∂unitMeasure) = ⊤ := by
  by_contra hfin
  have hm : Measurable B := by
    exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have pos : 0 ≤ᵐ[unitMeasure] fun y => (B y)⁻¹ := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ (fun y hy => (inv_nonneg.mpr (positive _ ⟨hy.1.le,hy.2⟩).le))
  have hi : Integrable (fun y => (B y)⁻¹) unitMeasure :=
    ⟨hm.inv.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal pos).mpr (lt_top_iff_ne_top.mpr hfin)⟩
  have eq : (fun y => (B y)⁻¹) =ᵐ[unitMeasure] (fun y : ℝ => y⁻¹) := by
    filter_upwards [aeId] with y hy
    exact congrArg (fun z : ℝ => z⁻¹) hy
  have hr0 : Integrable (fun t : ℝ => t⁻¹) unitMeasure := Integrable.congr hi eq
  have hr : IntegrableOn (fun t : ℝ => t⁻¹) unitI volume := by
    change Integrable (fun t : ℝ => t⁻¹) unitMeasure
    exact hr0
  have hit : IntervalIntegrable (fun z : ℝ => z⁻¹) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ 1 by norm_num)).mpr hr
  have hf := intervalIntegrable_inv_iff.mp hit
  simpa using hf

theorem regionDiverges :
    (∫⁻ _x in unitI, (∫⁻ y, ENNReal.ofReal ((B y)⁻¹) ∂unitMeasure)) = ⊤ := by
  rw [reciprocalDiverges,lintegral_const]
  simp [unitI, Real.volume_Ioc, ENNReal.top_mul]

/-- Zero stop cost rate and a divergent reciprocal stop integral make the
user-defined outside product undefined. The two manuscripts have no such
symbol in the codomain of their claimed GC. This alone establishes a change
of graph; it does not establish a different optimal finite-cost design. -/
theorem cannotAssignCost (candidate : ℝ≥0∞) :
    (if (0:ℝ) > 0 ∨ (∫⁻ y, ENNReal.ofReal ((B y)⁻¹) ∂unitMeasure) < ⊤
      then some (0:ℝ≥0∞) else none) ≠ some candidate := by
  simp [reciprocalDiverges]
#print axioms cannotAssignCost
#print axioms regionDiverges
#print axioms areaSpacingFinite
end
end P0528Witness
