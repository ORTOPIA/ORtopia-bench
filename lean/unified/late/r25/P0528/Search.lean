
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Ring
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
namespace Audit528
noncomputable section
open MeasureTheory Set
open scoped ENNReal
def eq15 (d : Data) (z : Design) :=
  IntegrableOn z.s (axis d) ∧ IntegrableOn z.hp (axis d) ∧
  IntegrableOn z.hd (axis d) ∧ Integrable (Function.uncurry z.b) (rectMeasure d) ∧
  (∀ x ∈ axis d, 0 < z.s x ∧ 0 < z.hp x ∧ 0 < z.hd x) ∧
  (∀ x ∈ axis d, ∀ y ∈ crossAxis d, 0 < z.b x y) ∧
  (∀ x ∈ axis d, flow d d.pickup x 0 * z.s x * z.hp x ≤ d.K) ∧
  (∀ x ∈ axis d, flow d d.drop x 0 * z.s x * z.hd x ≤ d.K) ∧
  (∀ x ∈ axis d, d.lo ≤ z.hp x ∧ z.hp x ≤ d.hi) ∧
  (∀ x ∈ axis d, max d.lo d.ht ≤ z.hd x ∧ z.hd x ≤ d.hi)
theorem exactCapacity (d : Data) (z : Design) : eq15 d z ↔ localDesign d z := by
  constructor
  · rintro ⟨s,h,g,b,f,a,c,e,u,v⟩
    refine ⟨fun x hx => ?_,s,h,g,b⟩
    obtain ⟨i,j,k⟩ := f x hx
    exact ⟨i,j,k,a x hx,c x hx,e x hx,u x hx,v x hx⟩
  · rintro ⟨f,s,h,g,b⟩
    exact ⟨s,h,g,b,fun x hx => ⟨(f x hx).1,(f x hx).2.1,(f x hx).2.2.1⟩,
      fun x hx => (f x hx).2.2.2.1,fun x hx => (f x hx).2.2.2.2.1,
      fun x hx => (f x hx).2.2.2.2.2.1,fun x hx => (f x hx).2.2.2.2.2.2.1,
      fun x hx => (f x hx).2.2.2.2.2.2.2⟩
def waitingEq (d : Data) (z : Design) :=
  (area d fun x y => (z.hp x/2+d.off/2*z.s x*z.hp x*flow d d.pickup x 0+d.ft+d.ht/2)*d.pickup x y) +
  (area d fun x y => (d.tf+z.hd x/2+d.board/2*z.s x*d.ht*flow d d.drop x 0)*d.drop x y)
def ridingEq (d : Data) (z : Design) :=
  area d fun x y => d.board*z.s x*z.hp x*d.pickup x y*flow d d.pickup x y+
    d.off*z.s x*z.hd x*d.drop x y*flow d d.drop x y
def GC (d : Data) (z : Design) :=
  ENNReal.ofReal (d.site/d.theta) * stops d z + ENNReal.ofReal ((prices d).2/d.theta) * km d z +
  ENNReal.ofReal ((prices d).1/d.theta) * fleet d z + walk d z + waitingEq d z +
  (cruise d + ENNReal.ofReal d.dwell * dwellBase d z + ridingEq d z)
theorem actualGC (d : Data) (z : Design) : GC d z = invoice d z := by
  have hw : waitingEq d z = waitCost d z := by
    unfold waitingEq waitCost
    congr 1 <;> apply areaEq <;> intro x hx y hy <;> ring
  have ht : ridingEq d z = onboard d z := by
    apply areaEq;intro x hx y hy;ring
  unfold GC invoice
  rw [hw,ht]
  ac_rfl

def singular (d : Data) (z : Design) :=
  d.site/d.theta = 0 ∧ stops d z = ⊤ ∨
  (prices d).2/d.theta = 0 ∧ km d z = ⊤ ∨
  (prices d).1/d.theta = 0 ∧ fleet d z = ⊤ ∨
  d.dwell = 0 ∧ dwellBase d z = ⊤
theorem exactGraph (d : Data) (z : Design) (c : ℝ≥0∞) :
    (localDesign d z ∧ cost d z = some c) ↔ eq15 d z ∧ ¬singular d z ∧ GC d z = c := by
  have dom : ¬singular d z ↔ ∃ v, cost d z = some v := by
    simp only [singular,not_or,defined]
  rw [exactCapacity,dom,actualGC]
  by_cases hh : ∃ v, cost d z = some v
  · obtain ⟨x,hx⟩ := hh
    have he : cost d z = some (invoice d z) := by
      obtain ⟨hs,hk,hf,ht⟩ := (defined d z).mp ⟨x,hx⟩
      simp only [cost,scale,if_neg hs,if_neg hk,if_neg hf,if_neg ht]
      unfold invoice; apply congrArg some; ac_rfl
    simp [he]
  · simp [hh,show cost d z ≠ some c from fun h => hh ⟨c,h⟩]

def submittedValues (d : Data) := {c | ∃ z, localDesign d z ∧ cost d z = some c}
def extraValues (d : Data) := {c | ∃ z, eq15 d z ∧ singular d z ∧ GC d z = c}
theorem splitGraph (d : Data) :
    GC d '' {z | eq15 d z} = submittedValues d ∪ extraValues d := by
  ext c
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases h : singular d z
    · exact Or.inr ⟨z,hz,h,rfl⟩
    · exact Or.inl ⟨z,(exactGraph d z _).mpr ⟨hz,h,rfl⟩⟩
  · rintro (⟨z,h⟩|⟨z,h,_,rfl⟩)
    · obtain ⟨h,_,e⟩ := (exactGraph d z c).mp h
      exact ⟨z,h,e⟩
    · exact ⟨z,h,rfl⟩
theorem valueGap (d : Data) :
    sInf (GC d '' {z | eq15 d z}) < sInf (submittedValues d) ↔
    ∃ z, eq15 d z ∧ singular d z ∧ GC d z < sInf (submittedValues d) := by
  rw [splitGraph]
  constructor
  · intro h
    by_contra! hn
    apply h.not_le
    apply le_sInf
    rintro c (h|⟨z,hz,hs,rfl⟩)
    · exact sInf_le h
    · exact hn z hz hs
  · rintro ⟨z,hz,hs,he⟩
    exact lt_of_le_of_lt (sInf_le (Or.inr ⟨z,hz,hs,rfl⟩)) he
theorem positiveTariffs (d : Data) (hs : 0 < d.site) (ht : 0 < d.theta)
    (hp : 0 < (prices d).1) (hv : 0 < (prices d).2) (hw : 0 < d.dwell) :
    GC d '' {z | eq15 d z} = submittedValues d := by
  have e : extraValues d = ∅ := by
    ext c
    simp [extraValues,singular, (div_pos hs ht).ne', (div_pos hv ht).ne',
      (div_pos hp ht).ne',hw.ne']
  rw [splitGraph,e,Set.union_empty]
#print axioms exactCapacity
#print axioms actualGC
#print axioms exactGraph
#print axioms splitGraph
#print axioms valueGap
#print axioms positiveTariffs
end
end Audit528
namespace Audit528
noncomputable section
open Set MeasureTheory
open scoped ENNReal
def freeLine : Data :=
  ⟨1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,.fixed 0 0,fun _ _ => 0,fun _ _ => 0⟩
def spacing (x : ℝ) := if x = 0 then 1 else x^2
def needle : Design := ⟨spacing,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
theorem needleLegal : eq15 freeLine needle := by
  apply (exactCapacity _ _).mpr
  have h : IntegrableOn spacing (Icc (0:ℝ) 1) := by
    have t : IntegrableOn (fun x : ℝ => x^2) (Icc (0:ℝ) 1) :=
      (continuous_id.pow 2).integrableOn_Icc
    apply Integrable.congr t
    have u : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    exact (ae_restrict_of_ae u).mono fun x hx => by simp [spacing,hx]
  refine ⟨?_,h,?_,?_,?_⟩
  · intro x hx
    have hp : 0 < spacing x := by
      unfold spacing
      split
      · norm_num
      · exact sq_pos_of_ne_zero (by assumption)
    norm_num [needle,freeLine,flow,hp,crossAxis]
  · exact continuous_const.integrableOn_Icc
  · exact continuous_const.integrableOn_Icc
  · change Integrable (fun _ : ℝ × ℝ => (1:ℝ))
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))
    exact integrable_const _
theorem freeBill (z : Design) : GC freeLine z = 0 := by
  simp [GC,prices,walk,waitingEq,cruise,ridingEq,area,freeLine]
theorem infiniteStops : stops freeLine needle = ⊤ := by
  let f := fun x : ℝ => ENNReal.ofReal (1 / spacing x)
  have he : stops freeLine needle = ∫⁻ x in Icc (0:ℝ) 1, f x := by
    simp [stops,area,needle,freeLine,f,Real.volume_Icc]
  rw [he]
  by_contra hn
  let c := ∫⁻ x in Icc (0:ℝ) 1, f x
  let a := c.toReal + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hu : (Ioc (0:ℝ) a⁻¹) ⊆ Icc 0 1 := fun _ h =>
    ⟨h.1.le,h.2.trans (by rw [← one_div,div_le_iff hp,one_mul]; exact ha)⟩
  have hle : ENNReal.ofReal a ≤ c := by
    calc
      _ = ENNReal.ofReal (a^2) * volume (Ioc (0:ℝ) a⁻¹) := by
        rw [Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (sq_nonneg a)]
        congr 1
        field_simp
        ring
      _ = ∫⁻ _ in Ioc (0:ℝ) a⁻¹, ENNReal.ofReal (a^2) := by simp
      _ ≤ ∫⁻ x in Ioc (0:ℝ) a⁻¹, f x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        apply ENNReal.ofReal_le_ofReal
        rw [spacing,if_neg hx.1.ne',one_div]
        calc
          a^2 = ((a⁻¹)^2)⁻¹ := by rw [inv_pow,inv_inv]
          _ ≤ _ := by
            rw [← one_div ((a⁻¹)^2),← one_div (x^2)]
            apply one_div_le_one_div_of_le (sq_pos_of_pos hx.1)
            rw [sq,sq]
            exact mul_self_le_mul_self hx.1.le hx.2
      _ ≤ c := lintegral_mono_set hu
  have bad : a ≤ c.toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using ENNReal.toReal_mono hn hle
  exact (lt_add_one c.toReal).not_le bad
theorem lostOptimum :
    eq15 freeLine needle ∧ (∀ z, eq15 freeLine z → GC freeLine needle ≤ GC freeLine z) ∧
    cost freeLine needle = none := by
  exact ⟨needleLegal,fun z _ => by rw [freeBill,freeBill], zeroDivergent _ _ rfl infiniteStops⟩
#print axioms needleLegal
#print axioms freeBill
#print axioms infiniteStops
#print axioms lostOptimum
end
end Audit528

namespace Audit528
noncomputable section
open Set MeasureTheory
open scoped ENNReal
def flat : Design := ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
theorem flatLegal : eq15 freeLine flat := by
  apply (exactCapacity _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx; norm_num [flat,freeLine,flow,crossAxis]
  · exact continuous_const.integrableOn_Icc
  · exact continuous_const.integrableOn_Icc
  · exact continuous_const.integrableOn_Icc
  · change Integrable (fun _ : ℝ × ℝ => (1:ℝ))
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))
    exact integrable_const _
theorem flatBill : cost freeLine flat = some 0 := by
  have hk : km freeLine flat ≤ ENNReal.ofReal 4 := by
    calc
      _ ≤ ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal 4 := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        apply ENNReal.ofReal_le_ofReal
        simp [freq,flat,freeLine]
        have h1 : x ≤ 1 := hx.2
        linarith [h1]
      _ = _ := by simp [Real.volume_Icc]
  have hfk : fleet freeLine flat = km freeLine flat := by
    simp [fleet,km,area,freeLine,total,flow,flat]
  have hkt : km freeLine flat ≠ ⊤ := (lt_of_le_of_lt hk ENNReal.ofReal_lt_top).ne
  have hn : ¬singular freeLine flat := by
    rw [singular,hfk]
    simp only [hkt,and_false,or_false]
    simp [stops,dwellBase,flow,area,freeLine,flat,Real.volume_Icc]
  exact ((exactGraph _ _ _).mpr ⟨flatLegal,hn,freeBill flat⟩).2
theorem sameInfimum :
    IsLeast (submittedValues freeLine) 0 ∧
    IsLeast (GC freeLine '' {z | eq15 freeLine z}) 0 ∧
    ¬∃ c, cost freeLine needle = some c := by
  exact ⟨⟨⟨flat,(exactCapacity _ _).mp flatLegal,flatBill⟩,fun _ _ => bot_le⟩,
    ⟨⟨needle,needleLegal,freeBill _⟩,fun _ _ => bot_le⟩,by simp [lostOptimum.2.2]⟩
#print axioms flatLegal
#print axioms flatBill
#print axioms sameInfimum
end
end Audit528

namespace Audit528.R25
open Set MeasureTheory
open scoped ENNReal
noncomputable section
-- All data on the unit square, with zero demand. Charge only for vehicle mileage.
def d : Data := {freeLine with rates := .fixed 0 1}
def family (s : ℝ) : Design := {flat with s := fun _ => s}
theorem eligible (s : ℝ) (h : 0 < s) : eq15 d (family s) := by
  apply (exactCapacity _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx; norm_num [family,flat,d,freeLine,flow,crossAxis,h]
  · exact continuous_const.integrableOn_Icc
  · exact continuous_const.integrableOn_Icc
  · exact continuous_const.integrableOn_Icc
  · change Integrable (fun _ : ℝ × ℝ => (1:ℝ))
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))
    exact integrable_const _

theorem bill (z : Design) : GC d z = km d z := by
  simp [GC,d,prices,walk,waitingEq,cruise,ridingEq,area,freeLine]
theorem neverZero (z : Design) (hz : eq15 d z) : GC d z ≠ 0 := by
  let m := volume.restrict (Icc (0:ℝ) 1)
  let f := fun x => ENNReal.ofReal ((1+x)/z.s x*freq z x)
  have hs : AEMeasurable z.s m := hz.1.aemeasurable
  have hp : AEMeasurable z.hp m := hz.2.1.aemeasurable
  have hd : AEMeasurable z.hd m := hz.2.2.1.aemeasurable
  have ha : AEMeasurable f m := by
    have h1 : AEMeasurable (fun x : ℝ => (1:ℝ) + x) m :=
      (measurable_const.add measurable_id).aemeasurable
    have hb : AEMeasurable (fun _ : ℝ => (1:ℝ)) m := aemeasurable_const
    exact (((h1.div hs).mul ((hb.div hp).add (hb.div hd)))).ennreal_ofReal
  rw [bill]
  change (∫⁻ x, f x ∂m) ≠ 0
  intro h0
  have hh := (lintegral_eq_zero_iff' ha).mp h0
  have hx : ∀ᵐ x ∂m, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hn : ∀ᵐ _x ∂m, False := by
    filter_upwards [hh,hx] with x he hi
    obtain ⟨a,b,c⟩ := hz.2.2.2.2.1 x hi
    have pos : 0 < f x :=
      ENNReal.ofReal_pos.mpr <| mul_pos (div_pos (add_pos_of_pos_of_nonneg zero_lt_one hi.1) a)
        (add_pos (div_pos one_pos b) (div_pos one_pos c))
    exact pos.ne' he
  rw [ae_iff] at hn
  simpa [m,Real.volume_Icc] using hn

theorem approximate (ε : ℝ) (h : 0 < ε) :
    ∃ c ∈ submittedValues d, c ≤ ENNReal.ofReal ε := by
  let s : ℝ := 4 / ε
  have hp : 0 < s := div_pos (by norm_num) h
  have hk : km d (family s) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal ε := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        apply ENNReal.ofReal_le_ofReal
        have hi : x ≤ 1 := hx.2
        change (1+x)/s*(1/(1:ℝ)+1/1) ≤ ε
        rw [div_mul_eq_mul_div,div_le_iff hp]
        have he : ε*s = 4 := by
          change ε * (4 / ε) = (4:ℝ)
          rw [mul_comm,div_mul_cancel₀ _ h.ne']
        rw [he]
        linarith
      _ = _ := by simp [Real.volume_Icc]
  have hfk : fleet d (family s) = km d (family s) := by
    simp [fleet,km,area,d,freeLine,total,flow]
  have ht : km d (family s) ≠ ⊤ := (lt_of_le_of_lt hk ENNReal.ofReal_lt_top).ne
  have hn : ¬ singular d (family s) := by
    rw [singular,hfk]
    simp only [ht,and_false,or_false]
    simp [stops,dwellBase,flow,area,d,freeLine,family,flat,Real.volume_Icc]
  exact ⟨_,⟨_,(exactGraph d _ _).mpr ⟨eligible s hp,hn,bill _⟩⟩,hk⟩
theorem noMinimum :
    sInf (submittedValues d) = 0 ∧ ¬∃ v, IsLeast (GC d '' {z | eq15 d z}) v := by
  have eq : sInf (submittedValues d) = 0 := by
    by_contra hn
    obtain ⟨ε,_,h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hn)
    obtain ⟨c,hc,hle⟩ := approximate ε (ENNReal.ofReal_pos.mp h1)
    exact h2.not_le ((sInf_le hc).trans hle)
  refine ⟨eq,?_⟩
  rintro ⟨v,⟨z,hz,rfl⟩,hm⟩
  have hle : GC d z ≤ sInf (submittedValues d) := by
    apply le_sInf
    rintro c ⟨y,hy⟩
    obtain ⟨he,_,e⟩ := (exactGraph d y c).mp hy
    exact hm ⟨y,he,e⟩
  rw [eq] at hle
  exact neverZero z hz (le_antisymm hle bot_le)
#print axioms eligible
#print axioms bill
#print axioms neverZero
#print axioms approximate
#print axioms noMinimum
end
end Audit528.R25
