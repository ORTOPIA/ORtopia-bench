import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.SetIntegral

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum
namespace Audit528
noncomputable section
open Set MeasureTheory
open scoped ENNReal
inductive Rates
  | fixed (time km : ℝ)
  | coefficients (a b c e f : ℝ)
structure Data where
  L : ℝ
  W : ℝ
  ht : ℝ
  vw : ℝ
  vi : ℝ
  theta : ℝ
  K : ℝ
  lo : ℝ
  hi : ℝ
  dwell : ℝ
  off : ℝ
  board : ℝ
  ft : ℝ
  tf : ℝ
  site : ℝ
  rates : Rates
  pickup : ℝ → ℝ → ℝ
  drop : ℝ → ℝ → ℝ
def prices (d : Data) : ℝ × ℝ :=
  match d.rates with
  | .fixed m v => (m,v)
  | .coefficients a b c e f => (a+b*d.K+c*d.theta,e+f*d.K)
structure Design where
  s : ℝ → ℝ
  hp : ℝ → ℝ
  hd : ℝ → ℝ
  b : ℝ → ℝ → ℝ
def flow (d : Data) (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  ∫ z in Icc y d.W, f x z
def perLine (d : Data) (f : ℝ → ℝ) :=
  ∫⁻ x in Icc (0:ℝ) d.L, ENNReal.ofReal (f x)
def area (d : Data) (f : ℝ → ℝ → ℝ) :=
  ∫⁻ x in Icc (0:ℝ) d.L, ∫⁻ y in Icc (0:ℝ) d.W, ENNReal.ofReal (f x y)
def total (d : Data) (f : ℝ → ℝ → ℝ) :=
  ∫ x in Icc (0:ℝ) d.L, flow d f x 0
def feasible (d : Data) (z : Design) :=
  (∀ x ∈ Icc (0:ℝ) d.L, 0 < z.s x ∧ 0 < z.hp x ∧ 0 < z.hd x ∧
    (∀ y ∈ Icc (0:ℝ) d.W, 0 < z.b x y) ∧
    flow d d.pickup x 0 * z.s x * z.hp x ≤ d.K ∧
    flow d d.drop x 0 * z.s x * z.hd x ≤ d.K ∧
    z.hp x ∈ Icc d.lo d.hi ∧ z.hd x ∈ Icc (max d.lo d.ht) d.hi) ∧
  Measurable z.s ∧ Measurable z.hp ∧ Measurable z.hd ∧ Measurable (Function.uncurry z.b) ∧
  perLine d (fun x => z.s x+z.hp x+z.hd x) + area d z.b < ⊤
def freq (z : Design) (x : ℝ) := 1/z.hp x + 1/z.hd x
def walk (d : Data) (z : Design) :=
  area d fun x y => (z.s x + z.b x y)/(4*d.vw)*(d.pickup x y+d.drop x y)
def waitCost (d : Data) (z : Design) :=
  (area d fun x y => (z.hp x/2+d.off*z.s x*z.hp x*flow d d.pickup x 0/2+d.ft+d.ht/2)*d.pickup x y) +
  (area d fun x y => (d.tf+z.hd x/2+d.board*z.s x*d.ht*flow d d.drop x 0/2)*d.drop x y)
def cruise (d : Data) :=
  area d fun x y => (x+y)/d.vi*(d.pickup x y+d.drop x y)
def dwellBase (d : Data) (z : Design) :=
  area d fun x y => (flow d d.pickup x y+flow d d.drop x y)/z.b x y
def onboard (d : Data) (z : Design) :=
  area d fun x y => z.s x*(d.board*z.hp x*d.pickup x y*flow d d.pickup x y+
    d.off*z.hd x*d.drop x y*flow d d.drop x y)
def stops (d : Data) (z : Design) := area d fun x y => 1/(z.s x*z.b x y)
def km (d : Data) (z : Design) := perLine d fun x => (d.W+x)/z.s x*freq z x
def fleet (d : Data) (z : Design) :=
  (perLine d fun x => (d.W+x)/(z.s x*d.vi)*freq z x) +
  (area d fun x y => d.dwell/(z.s x*z.b x y)*freq z x) +
  ENNReal.ofReal ((d.off+d.board)*(total d d.pickup + total d d.drop))
def scale (a : ℝ) (x : ℝ≥0∞) : Option ℝ≥0∞ :=
  if a = 0 ∧ x = ⊤ then none else some (ENNReal.ofReal a * x)
def cost (d : Data) (z : Design) : Option ℝ≥0∞ := do
  let cs ← scale (d.site/d.theta) (stops d z)
  let cv ← scale ((prices d).2/d.theta) (km d z)
  let ch ← scale ((prices d).1/d.theta) (fleet d z)
  let ct ← scale d.dwell (dwellBase d z)
  return cs+cv+ch+walk d z+waitCost d z+(cruise d+ct+onboard d z)
def value (d : Data) :=
  sInf {v | ∃ z, feasible d z ∧ cost d z = some v}
theorem zeroDivergent (d : Data) (z : Design)
    (h : d.site = 0) (hd : stops d z = ⊤) : cost d z = none := by
  simp [cost,scale,h,hd]
theorem defined (d : Data) (z : Design) :
    (∃ v, cost d z = some v) ↔
    ¬ (d.site/d.theta = 0 ∧ stops d z = ⊤) ∧
    ¬ ((prices d).2/d.theta = 0 ∧ km d z = ⊤) ∧
    ¬ ((prices d).1/d.theta = 0 ∧ fleet d z = ⊤) ∧
    ¬ (d.dwell = 0 ∧ dwellBase d z = ⊤) := by
  unfold cost scale
  split_ifs <;> simp_all
#print axioms zeroDivergent
#print axioms defined
end
end Audit528

namespace Audit528
noncomputable section
open Set MeasureTheory
open scoped ENNReal

def permitted (d : Data) (z : Design) :=
  feasible d z ∧
  ¬ (d.site/d.theta = 0 ∧ stops d z = ⊤) ∧
  ¬ ((prices d).2/d.theta = 0 ∧ km d z = ⊤) ∧
  ¬ ((prices d).1/d.theta = 0 ∧ fleet d z = ⊤) ∧
  ¬ (d.dwell = 0 ∧ dwellBase d z = ⊤)
def invoice (d : Data) (z : Design) : ℝ≥0∞ :=
  (walk d z + waitCost d z + cruise d + ENNReal.ofReal d.dwell * dwellBase d z + onboard d z)
  + (ENNReal.ofReal (d.site/d.theta) * stops d z + ENNReal.ofReal ((prices d).2/d.theta) *
    km d z + ENNReal.ofReal ((prices d).1/d.theta) * fleet d z)

theorem graph (d : Data) (z : Design) (v : ℝ≥0∞) :
    feasible d z ∧ cost d z = some v ↔ permitted d z ∧ invoice d z = v := by
  have he (h : permitted d z) : cost d z = some (invoice d z) := by
    obtain ⟨_,hs,hk,hf,ht⟩ := h
    simp only [cost,scale,if_neg hs,if_neg hk,if_neg hf,if_neg ht]
    unfold invoice
    apply congrArg some
    ac_rfl
  constructor
  · rintro ⟨hf,hc⟩
    have h : permitted d z := ⟨hf,(defined d z).mp ⟨_,hc⟩⟩
    exact ⟨h,Option.some.inj ((he h).symm.trans hc)⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨hp.1,he hp⟩

theorem minimumCost (d : Data) :
    value d = sInf (invoice d '' {z | permitted d z}) := by
  unfold value
  congr 1
  ext v
  exact exists_congr fun z => graph d z v

theorem edge (d : Data) (f : ℝ → ℝ → ℝ) (x : ℝ) : flow d f x d.W = 0 := by
  simp [flow]

-- The domain is closed. Formulas may not read an arbitrary extension
-- outside the interval or the rectangle.
def agree (d : Data) (z y : Design) :=
  ∀ x ∈ Icc (0:ℝ) d.L, z.s x = y.s x ∧ z.hp x = y.hp x ∧ z.hd x = y.hd x ∧
    ∀ u ∈ Icc (0:ℝ) d.W, z.b x u = y.b x u
theorem lineEq (d : Data) (f g : ℝ → ℝ) (h : ∀ x ∈ Icc (0:ℝ) d.L, f x = g x) :
    perLine d f = perLine d g :=
  lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
    congrArg ENNReal.ofReal (h x hx))
theorem areaEq (d : Data) (f g : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ Icc (0:ℝ) d.L, ∀ u ∈ Icc (0:ℝ) d.W, f x u = g x u) :
    area d f = area d g :=
  lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
    lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun u hu =>
      congrArg ENNReal.ofReal (h x hx u hu)))

theorem outside (d : Data) (z y : Design) (h : agree d z y) :
    cost d z = cost d y := by
  have e1 : stops d z = stops d y := by
    apply areaEq; intro x hx u hu; rw [(h x hx).1,(h x hx).2.2.2 u hu]
  have e2 : km d z = km d y := by
    apply lineEq; intro x hx; simp only [freq,(h x hx).1,(h x hx).2.1,(h x hx).2.2.1]
  have e3 : fleet d z = fleet d y := by
    unfold fleet
    congr 2
    · apply lineEq; intro x hx; simp only [freq,(h x hx).1,(h x hx).2.1,(h x hx).2.2.1]
    · apply areaEq; intro x hx u hu
      simp only [freq,(h x hx).1,(h x hx).2.1,(h x hx).2.2.1,(h x hx).2.2.2 u hu]
  have e4 : dwellBase d z = dwellBase d y := by
    apply areaEq; intro x hx u hu; rw [(h x hx).2.2.2 u hu]
  have e5 : walk d z = walk d y := by
    apply areaEq; intro x hx u hu; rw [(h x hx).1,(h x hx).2.2.2 u hu]
  have e6 : waitCost d z = waitCost d y := by
    unfold waitCost
    congr 1 <;> apply areaEq <;> intro x hx u hu <;>
      simp only [(h x hx).1,(h x hx).2.1,(h x hx).2.2.1]
  have e7 : onboard d z = onboard d y := by
    apply areaEq; intro x hx u hu; simp only [(h x hx).1,(h x hx).2.1,(h x hx).2.2.1]
  simp only [cost,e1,e2,e3,e4,e5,e6,e7]
#print axioms graph
#print axioms minimumCost
#print axioms edge
#print axioms outside
end
end Audit528
namespace Audit528
noncomputable section
open Set MeasureTheory
open scoped ENNReal
def goodRates (d : Data) := 0 < d.theta ∧ 0 ≤ d.site ∧
  0 ≤ (prices d).1 ∧ 0 ≤ (prices d).2

theorem twoTariffs (d : Data) (a b c e f : ℝ)
    (ht : d.rates = Rates.coefficients a b c e f) :
    let y := {d with rates := Rates.fixed (a+b*d.K+c*d.theta) (e+f*d.K)}
    (goodRates d ↔ goodRates y) ∧
      (∀ z, feasible d z ↔ feasible y z) ∧
      (∀ z, cost d z = cost y z) ∧ value d = value y := by
  intro y
  have eq : prices d = prices y := by simp [prices,ht,y]
  have cc (z : Design) : cost d z = cost y z := by unfold cost; rw [eq]; rfl
  refine ⟨by unfold goodRates; rw [eq],fun z => Iff.rfl,cc,?_⟩
  unfold value
  simp_rw [cc]
  rfl

def axis (d : Data) := Icc (0:ℝ) d.L
def crossAxis (d : Data) := Icc (0:ℝ) d.W
def rectMeasure (d : Data) :=
  (volume.restrict (axis d)).prod (volume.restrict (crossAxis d))
def spatial (d : Data) (z : Design) :=
  (∀ x ∈ axis d, 0 < z.s x ∧ 0 < z.hp x ∧ 0 < z.hd x ∧
    (∀ y ∈ crossAxis d, 0 < z.b x y) ∧
    flow d d.pickup x 0 * z.s x * z.hp x ≤ d.K ∧
    flow d d.drop x 0 * z.s x * z.hd x ≤ d.K ∧
    z.hp x ∈ Icc d.lo d.hi ∧ z.hd x ∈ Icc (max d.lo d.ht) d.hi)
def localDesign (d : Data) (z : Design) :=
  spatial d z ∧ IntegrableOn z.s (axis d) ∧ IntegrableOn z.hp (axis d) ∧
  IntegrableOn z.hd (axis d) ∧ Integrable (Function.uncurry z.b) (rectMeasure d)

theorem extendsSame (d : Data) (z y : Design) (h : agree d z y) (hz : localDesign d z) :
    localDesign d y ∧ cost d z = cost d y := by
  obtain ⟨hs,hi,hp,hd,hb⟩ := hz
  have hx : ∀ᵐ x ∂(volume.restrict (axis d)), x ∈ axis d := ae_restrict_mem measurableSet_Icc
  have ha : ∀ᵐ v ∂rectMeasure d, v.1 ∈ axis d ∧ v.2 ∈ crossAxis d := by
    unfold rectMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  refine ⟨⟨?_,Integrable.congr hi (hx.mono fun x hx => (h x hx).1),
    Integrable.congr hp (hx.mono fun x hx => (h x hx).2.1),
    Integrable.congr hd (hx.mono fun x hx => (h x hx).2.2.1),?_⟩,outside d z y h⟩
  · intro x hx
    obtain ⟨e1,e2,e3,e4⟩ := h x hx
    obtain ⟨s,p,g,b,t⟩ := hs x hx
    rw [←e1,←e2,←e3]
    exact ⟨s,p,g,fun u hu => by rw [←e4 u hu];exact b u hu,t⟩
  · exact hb.congr (ha.mono fun v hv => (h _ hv.1).2.2.2 _ hv.2)

theorem completeDesignGraph (d : Data) :
    {v | ∃ z, localDesign d z ∧ cost d z = some v} =
    {v | ∃ z, localDesign d z ∧ (∃ w, cost d z = some w) ∧ invoice d z = v} := by
  ext v
  simp only [mem_setOf_eq]
  apply exists_congr
  intro z
  have hd (h : ∃ w, cost d z = some w) : cost d z = some (invoice d z) := by
    obtain ⟨hs,hk,hf,ht⟩ := (defined d z).mp h
    simp only [cost,scale,if_neg hs,if_neg hk,if_neg hf,if_neg ht]
    unfold invoice
    apply congrArg some
    ac_rfl
  constructor
  · rintro ⟨hl,hv⟩
    exact ⟨hl,⟨_,hv⟩,Option.some.inj ((hd ⟨_,hv⟩).symm.trans hv)⟩
  · rintro ⟨hl,h,rfl⟩
    exact ⟨hl,hd h⟩
#print axioms twoTariffs
#print axioms extendsSame
#print axioms completeDesignGraph
end
end Audit528