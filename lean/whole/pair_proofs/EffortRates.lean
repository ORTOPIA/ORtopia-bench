import PlanGraph
import Submission
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace EffortRates
open WholeReference PlanGraph Classical MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter} {d : Input p}
structure Law (d : Input p) : Prop where
  transform : ∀ (f : ℝ → ℝ), Measurable f → ∀ a, d.predictable a → d.predictable (fun t => f (a t))
  regular : ∀ L, d.adapted L → d.decomposes L → d.predictable (d.flow L) ∧ d.adapted (d.impulse L)
  balance : ∀ L, d.decomposes L → ∀ h,
    ∃ (T : ℝ) (trace : ℝ → p.Hist),
    L h = (∫ t in Set.Icc 0 T, d.flow L (trace t)) +
      ∑' t : ℝ, if t ∈ Set.Icc 0 T then d.impulse L (trace t) else 0
theorem liability (v : Law d) {L : p.Hist → ℝ} (hd : d.decomposes L)
    (hn : ∀ t, 0 ≤ d.impulse L t ∧ 0 ≤ d.flow L t) (t : p.Hist) : 0 ≤ L t := by
  obtain ⟨T,trace,h⟩ := v.balance L hd t
  rw [h]
  refine add_nonneg (integral_nonneg fun u => (hn (trace u)).2) (tsum_nonneg ?_)
  intro u
  split
  · exact (hn (trace u)).1
  · exact le_rfl
def encode (d : Input p) (a : p.Hist → ℝ) := fun h => d.baseRate + (d.fullRate - d.baseRate) * a h
def decode (d : Input p) (l : p.Hist → ℝ) := fun h => if l h = d.fullRate then (1:ℝ) else 0
def binary (a : p.Hist → ℝ) := ∀ h, a h = 0 ∨ a h = 1
def allowed (d : Input p) (l : p.Hist → ℝ) := ∀ h, l h = d.baseRate ∨ l h = d.fullRate
theorem high (ok : (model p).accepts d) : decode d d.full = fun _ => 1 := by
  funext h
  exact if_pos (ok.2.2.2.2.2.2 h)
theorem intensities (ok : (model p).accepts d) (v : Law d) (a : p.Hist → ℝ)
    (pred : d.predictable a) (ha : binary (p := p) a) :
    d.predictable (encode d a) ∧ allowed d (encode d a) ∧ decode d (encode d a) = a := by
  have hn : d.baseRate ≠ d.fullRate := ne_of_lt ok.2.1
  refine ⟨v.transform (fun u => d.baseRate + (d.fullRate - d.baseRate)*u)
    (measurable_const.add (measurable_const.mul measurable_id)) a pred,?_,?_⟩
  · intro h
    rcases ha h with h0|h1
    · exact Or.inl (by simp [encode,h0])
    · exact Or.inr (by simp [encode,h1])
  · funext h
    rcases ha h with h0|h1
    · simp [decode,encode,h0,hn]
    · simp [decode,encode,h1]
theorem strategies (v : Law d) (l : p.Hist → ℝ) (pred : d.predictable l) (hl : allowed d l) :
    d.predictable (decode d l) ∧ binary (p := p) (decode d l) ∧ encode d (decode d l) = l := by
  have measurable : Measurable (fun u : ℝ => if u = d.fullRate then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton d.fullRate) measurable_const measurable_const
  refine ⟨v.transform _ measurable l pred,?_,?_⟩
  · intro h
    unfold decode
    split <;> simp
  · funext h
    by_cases he : l h = d.fullRate
    · simp [encode,decode,he]
    · have e := (hl h).resolve_right he
      simp [encode,decode,he,e,show d.baseRate ≠ d.fullRate from e ▸ he]
def payoff (d : Input p) (x : Plan p) (l a : p.Hist → ℝ) :=
  d.expect l (fun w => d.discountedPayments d.rho (x.termination w) x.paid w -
             d.effortCost * d.discountedWork d.rho (x.termination w) a w)
theorem incentives (ok : (model p).accepts d) (v : Law d) (x : Plan p) :
    (∀ l, (d.predictable l ∧ allowed d l) →
      payoff d x l (decode d l) ≤ payoff d x d.full (decode d d.full)) ↔
    (∀ a, d.predictable a → binary (p := p) a →
      payoff d x d.full (fun _ => 1) ≥ payoff d x (encode d a) a) := by
  rw [high ok]
  constructor
  · intro h a hp ha
    obtain ⟨pr,range,back⟩ := intensities ok v a hp ha
    have e := h (encode d a) ⟨pr,range⟩
    rw [back] at e
    exact e
  · rintro h l ⟨hp,hl⟩
    obtain ⟨pr,range,back⟩ := strategies v l hp hl
    have e := h (decode d l) pr range
    rw [back] at e
    exact e
theorem constraints (ok : (model p).accepts d) (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨ad,dec,stop,hn,ic⟩
    obtain ⟨pr,ha⟩ := v.regular _ ad dec
    exact ⟨liability v dec hn,fun h => (hn h).2,fun h => (hn h).1,ad,dec,pr,ha,stop,
      (incentives ok v x).mp ic⟩
  · rintro ⟨_,flow,imp,ad,dec,_,_,stop,ic⟩
    exact ⟨ad,dec,stop,fun t => ⟨imp t,flow t⟩,(incentives ok v x).mpr ic⟩
theorem objective (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  dsimp only [model,submitted]
  apply congrArg (d.expect d.full)
  funext w
  ring
theorem full (d : Input p) (ok : (model p).accepts d) (v : Law d) (y : Plan p) (value : Value p) :
    Reachable (model p) d y value ↔ Reachable (submitted p) d y value := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mp h,hy,(objective d x).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mpr h,hy,(objective d x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨Unit,Unit,Unit⟩
  let data : Input q := ⟨0,1,1,1,1,0,fun _ => 1,fun _ => True,fun _ => True,fun _ => True,
    fun _ => True,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ => 0⟩
  let x : Plan q := ⟨fun _ => -1,fun _ => ()⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,data,q]
  · exact ⟨trivial,trivial,trivial,fun _ => ⟨le_rfl,le_rfl⟩,fun _ _ => le_rfl⟩
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    have bad : (0:ℝ) ≤ -1 := hz.1 ()
    norm_num at bad
end
end EffortRates
#print axioms EffortRates.liability
#print axioms EffortRates.high
#print axioms EffortRates.intensities
#print axioms EffortRates.strategies
#print axioms EffortRates.incentives
#print axioms EffortRates.constraints
#print axioms EffortRates.objective
#print axioms EffortRates.full
#print axioms EffortRates.separation
