import PlanGraph
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner
namespace ChargingTime
open WholeReference PlanGraph Classical MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {p : Parameter} {d : Input p}
-- Finite path segments have finitely many arrival instants. Off those instants
-- each arrival sum minus a continuous cumulative integral equals its left limit.
structure Law (d : Input p) : Prop where
  sum0 : ∀ f, d.arrivalSumTo d.start f = 0
  int0 : ∀ g, d.timeIntegralTo d.start g = 0
  segment : ∀ h, ∃ (trace : ℝ → p.History) (μ : Measure ℝ) (J : Finset ℝ),
    NoAtoms μ ∧ (∀ f, d.timeIntegralTo h f = ∫ t, f (trace t) ∂μ) ∧
    ∀ f g, (∀ u, 0 ≤ g u ∧ g u ≤ 1) → ∀ t ∉ J,
      d.pre (fun u => d.arrivalSumTo u f - d.timeIntegralTo u g) (trace t) =
        d.arrivalSumTo (trace t) f - d.timeIntegralTo (trace t) g
def busy (w : p.History → ℝ) := fun u => if w u > 0 then (1 : ℝ) else 0
theorem unitBound (w : p.History → ℝ) (u : p.History) :
    0 ≤ busy (p := p) w u ∧ busy (p := p) w u ≤ 1 := by
  unfold busy
  split <;> norm_num
theorem integral (v : Law d) (w f g : p.History → ℝ) (hg : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (dyn : ∀ h, w h = d.arrivalSumTo h f - d.timeIntegralTo h g) (h : p.History) :
    d.timeIntegralTo h (busy (p := p) (d.pre w)) = d.timeIntegralTo h (busy (p := p) w) := by
  obtain ⟨trace,μ,J,hn,repr,pre⟩ := v.segment h
  rw [repr,repr]
  apply integral_congr_ae
  have hJ : ∀ᵐ t ∂μ, t ∉ J := by
    rw [ae_iff]
    simpa using (J.finite_toSet.measure_zero μ)
  filter_upwards [hJ] with t ht
  have e : d.pre w (trace t) = w (trace t) := by
    have hw : w = (fun u => d.arrivalSumTo u f - d.timeIntegralTo u g) := funext dyn
    rw [hw]
    exact pre f g hg t ht
  simp [busy,e]
def tariff (d : Input p) (price : ℝ) :=
  if price < d.marginal d.cap then d.cap else d.inverse price
def charge (d : Input p) (price : ℝ) :=
  if price ≤ d.marginal d.cap then d.cap else if price < d.marginal 0 then d.inverse price else 0
def schedule (d : Input p) :=
  d.inverse (d.marginal d.cap) = d.cap ∧ d.inverse (d.marginal 0) = 0
theorem endpoints (ok : (model p).accepts d) : schedule d := by
  have hc := ok.1.2.1.le
  exact ⟨(ok.2.1 _ ⟨hc,le_rfl⟩).2.2.2,(ok.2.1 _ ⟨le_rfl,hc⟩).2.2.2⟩
theorem duration (s : schedule d) (price : ℝ) (h : price ≤ d.marginal 0) :
    tariff d price = charge d price := by
  unfold tariff charge
  rcases lt_trichotomy price (d.marginal d.cap) with a|a|a
  · simp [a,a.le]
  · subst price
    simp [s.1]
  · rw [if_neg (not_lt_of_ge a.le),if_neg (not_le_of_gt a)]
    rcases h.eq_or_lt with e|e
    · rw [e]
      simp [s.2]
    · rw [if_pos e]
def durationR (d : Input p) (x : Plan p) (u : p.History) :=
  if d.usage (tariff d (x.price u)) - x.price u * tariff d (x.price u) - d.waitCost (d.pre x.work u) ≥ 0
  then tariff d (x.price u) else 0
def durationC (d : Input p) (x : Plan p) (u : p.History) :=
  charge d (x.price u) * (if d.usage (charge d (x.price u)) - x.price u * charge d (x.price u)
    ≥ d.waitCost (d.pre x.work u) then (1 : ℝ) else 0)
def quotes (d : Input p) (x : Plan p) := ∀ u, 0 ≤ x.price u ∧ x.price u ≤ d.marginal 0
theorem same (s : schedule d) {x : Plan p} (hq : quotes d x) : durationR d x = durationC d x := by
  funext u
  unfold durationR durationC
  simp only [duration s _ (hq u).2,ge_iff_le,sub_nonneg,mul_ite,mul_zero,mul_one]
theorem constraints (s : schedule d) (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨pr,ad,pre⟩,bounds,dyn⟩
    have hq : quotes d x := fun u => ⟨(bounds u).1,(bounds u).2.1⟩
    change ∀ h, x.work h = d.arrivalSumTo h (durationR d x) -
        d.timeIntegralTo h (busy (p := p) (d.pre x.work)) at dyn
    have at0 := dyn d.start
    rw [v.sum0,v.int0,sub_zero] at at0
    refine ⟨pr,ad,hq,at0,pre,fun u => (bounds u).2.2,?_⟩
    change ∀ h, x.work h = d.arrivalSumTo h (durationC d x) - d.timeIntegralTo h (busy (p := p) x.work)
    intro h
    exact (dyn h).trans (congrArg₂ (· - ·) (congrArg (d.arrivalSumTo h) (same s hq))
      (integral v x.work _ _ (unitBound (p := p) _) dyn h))
  · rintro ⟨pr,ad,hq,_,pre,nonneg,dyn⟩
    change ∀ h, x.work h = d.arrivalSumTo h (durationC d x) -
        d.timeIntegralTo h (busy (p := p) x.work) at dyn
    refine ⟨⟨pr,ad,pre⟩,fun u => ⟨(hq u).1,(hq u).2,nonneg u⟩,?_⟩
    intro h
    change x.work h = d.arrivalSumTo h (durationR d x) - d.timeIntegralTo h (busy (p := p) (d.pre x.work))
    rw [same s (x := x) hq,integral v x.work _ _ (unitBound (p := p) _) dyn h]
    exact dyn h
theorem objective (s : schedule d) (x : Plan p) (hq : quotes d x) :
    (model p).value d x = (submitted p).value d x := by
  let rate := fun duration : p.History → ℝ => d.limitInferior (fun t =>
    d.expect d.rate (fun ω => d.arrivalSumTo (d.point ω t) (fun u => x.price u * duration u)) / t)
  exact congrArg rate (same s hq)
theorem allRates (d : Input p) (s : schedule d) (v : Law d) (y : Plan p) (value : Value p) :
    Reachable (model p) d y value ↔ Reachable (submitted p) d y value := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    have hq : quotes d x := fun u => ⟨(h.2.1 u).1,(h.2.1 u).2.1⟩
    exact ⟨x,(constraints s v x).mp h,hy,(objective s x hq).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints s v x).mpr h,hy,(objective s x h.2.2.1).trans hv⟩
theorem full (d : Input p) (ok : (model p).accepts d) (v : Law d) (y : Plan p) (value : Value p) :
    Reachable (model p) d y value ↔ Reachable (submitted p) d y value :=
  allRates d (endpoints ok) v y value
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨Unit,Unit⟩
  let data : Input q := ⟨1,1,fun _ => 0,fun t => 1-t,fun t => 1-t,fun _ => 0,
    (),fun _ _ => (),fun _ _ => 0,fun _ => True,fun _ => True,fun _ _ => 1,
    fun _ _ => 0,fun _ f => f (),fun f => f 1⟩
  let x : Plan q := ⟨fun _ => 0,fun _ => 1⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,q,data]
    all_goals intros; constructor <;> linarith
  · refine ⟨⟨trivial,trivial,rfl⟩,?_,?_⟩
    · intro _u
      change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1-0 ∧ (1:ℝ) ≥ 0
      norm_num
    · intro _u
      change (1:ℝ) = 1-0
      norm_num
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    exact one_ne_zero hz.2.2.2.1
end
end ChargingTime
#print axioms ChargingTime.unitBound
#print axioms ChargingTime.integral
#print axioms ChargingTime.endpoints
#print axioms ChargingTime.duration
#print axioms ChargingTime.same
#print axioms ChargingTime.constraints
#print axioms ChargingTime.objective
#print axioms ChargingTime.allRates
#print axioms ChargingTime.full
#print axioms ChargingTime.separation
