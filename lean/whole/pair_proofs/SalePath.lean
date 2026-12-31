import Submission
import PlanGraph
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open MeasureTheory Set BoundedPricing PlanGraph Classical
open scoped ENNReal
namespace SalePath
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
def measurable (g : ℝ → ℝ) := Measurable (fun x => if 0 ≤ x then g x else 0)
def bounded (g : ℝ → ℝ) := ∀ u : ℝ, 0 ≤ u → 0 ≤ g u ∧ g u ≤ 1
def origin (f g : ℝ → ℝ) := ∀ u : ℝ, 0 ≤ u → f u = f 0 + ∫ x in Icc 0 u, g x

theorem onSegment {g : ℝ → ℝ} (m : measurable g) (b : bounded g) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) : IntervalIntegrable g volume u v := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hv).mpr
  have h1 : IntegrableOn (fun _ => (1:ℝ)) (Icc u v) := by
    rw [integrableOn_const,Real.volume_Icc]
    exact Or.inr ENNReal.ofReal_lt_top
  have eq : g =ᵐ[volume.restrict (Icc u v)] (fun x => if 0 ≤ x then g x else 0) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=u) (b:=v))] with x hx
    exact (if_pos (hu.trans hx.1)).symm
  apply Integrable.mono' h1 (m.aestronglyMeasurable.congr eq.symm)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=u) (b:=v))] with x hx
  obtain ⟨l,r⟩ := b x (hu.trans hx.1)
  rwa [Real.norm_eq_abs,abs_of_nonneg l]

theorem path (t : ℝ) (f g : ℝ → ℝ) :
    pathOK t ⟨f,g⟩ ↔ f t=0 ∧ measurable g ∧ bounded g ∧ origin f g := by
  constructor
  · rintro ⟨e,m,b,h⟩
    exact ⟨e,m,b,fun u hu => by have q:=h 0 u le_rfl hu; dsimp at q; linarith⟩
  · rintro ⟨e,m,b,h⟩
    refine ⟨e,m,b,?_⟩
    intro u v hu hv
    dsimp
    have add := intervalIntegral.integral_add_adjacent_intervals
      (onSegment m b le_rfl hu) (onSegment m b hu hv)
    rw [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hv,
        intervalIntegral.integral_of_le (hu.trans hv)] at add
    rw [h v (hu.trans hv),h u hu,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc]
    linarith

def earned (d : Input) (f g v : ℝ → ℝ) (t : ℝ) :=
  ∫ s in Icc 0 t, if g s = 0 then 0 else
    (d.inverse (1-g s)+v s)*d.rate*g s*Real.exp (d.rate*f s)

theorem income (d : Input) (f g v w : ℝ → ℝ) (t : ℝ)
    (h : ∀ u, 0 ≤ u → v u = w u) :
    earned d f g v t = BoundedPricing.integral d w t ⟨f,g⟩ := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=t))] with s hs
  rw [h s hs.1]
  by_cases z : g s = 0
  · simp [z]
  rw [if_neg z]
  ring

def levels (d : Input) (v : ℕ → ℝ → ℝ) :=
  (∀ t, 0 ≤ t → v 0 t = 0) ∧ (∀ n, v (n+1) 0 = 0) ∧
  ∀ n t, 0 ≤ t → v (n+1) t = sSup {b : ℝ | ∃ f g : ℝ → ℝ,
    measurable g ∧ (∀ u : ℝ, 0 ≤ u → 0 ≤ g u ∧ g u ≤ 1 ∧ f u = f 0 + ∫ x in Icc 0 u, g x)
    ∧ f t = 0 ∧ b = earned d f g (v n) t}

theorem written (d : Input) (n : ℕ) (f g : ℝ → ℝ) (v : ℕ → ℝ → ℝ) :
    (submitted n).feasible d (f,g,v) ↔ (measurable g ∧ bounded g) ∧ origin f g ∧
    f d.duration=0 ∧ levels d v := Iff.rfl

theorem step (d : Input) (v : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ)
    (h : ∀ s, 0 ≤ s → v n s = optimum d n s) :
    optimum d (n+1) t = sSup {b : ℝ | ∃ f g : ℝ → ℝ,
    measurable g ∧ (∀ u : ℝ, 0 ≤ u → 0 ≤ g u ∧ g u ≤ 1 ∧ f u = f 0 + ∫ x in Icc 0 u, g x)
    ∧ f t = 0 ∧ b = earned d f g (v n) t} := by
  rw [optimum]
  congr 1
  ext b
  constructor
  · rintro ⟨⟨f,g⟩,ha,rfl⟩
    obtain ⟨e,m,l,r⟩ := (path t f g).mp ha
    exact ⟨f,g,m,fun u hu => ⟨(l u hu).1,(l u hu).2,r u hu⟩,e,(income d f g _ _ t h).symm⟩
  · rintro ⟨f,g,m,l,e,rfl⟩
    exact ⟨⟨f,g⟩,(path t f g).mpr ⟨e,m,fun u hu => ⟨(l u hu).1,(l u hu).2.1⟩,
      fun u hu => (l u hu).2.2⟩,income d f g _ _ t h⟩

theorem unique (d : Input) (v : ℕ → ℝ → ℝ) (hv : levels d v) (n : ℕ) :
    ∀ t, 0 ≤ t → v n t = optimum d n t := by
  induction n with
  | zero => exact hv.1
  | succ n ih =>
    intro t ht
    exact (hv.2.2 n t ht).trans (step d v n t ih).symm

theorem canonical (d : Input) : levels d (optimum d) := by
  refine ⟨fun _ _ => rfl,?_,fun n t _ => step d _ n t (fun _ _ => rfl)⟩
  intro n
  rw [optimum]
  have e : {v : ℝ | ∃ a, pathOK 0 a ∧ v=BoundedPricing.integral d (optimum d n) 0 a} = {0} := by
    ext b
    constructor
    · rintro ⟨a,_,rfl⟩
      exact zeroDuration d _ _
    · intro h
      refine ⟨⟨fun _ => 0,fun _ => 0⟩,?_,?_⟩
      · simp [pathOK,measurable_const]
      · rw [zeroDuration]
        exact h
  rw [e,csSup_singleton]

abbrev refGraph (n : ℕ) := WholeReference.model n
def candGraph (n : ℕ) : ModelJudge.Model Input (ℝ → ℝ) ℝ :=
  {submitted (n+1) with observe := fun _ x s => if 0 ≤ s then x.1 s else 0}
theorem retain (n : ℕ) (d : Input) (x : (candGraph n).Raw d) (s : ℝ) (hs : 0 ≤ s) :
    (candGraph n).observe d x s = x.1 s := if_pos hs

theorem operational (n : ℕ) : Equivalent (refGraph n) (candGraph n) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · rintro d _ ⟨f,g⟩ hx
    obtain ⟨e,m,b,o⟩ := (path _ f g).mp hx
    refine ⟨(f,g,optimum d),(written d (n+1) f g _).mpr ⟨⟨m,b⟩,o,e,canonical d⟩,rfl,?_⟩
    exact income d f g (optimum d n) (optimum d n) d.duration (fun _ _ => rfl)
  · rintro d _ ⟨f,g,v⟩ hx
    obtain ⟨⟨m,b⟩,o,e,l⟩ := (written d (n+1) f g v).mp hx
    exact ⟨⟨f,g⟩,(path d.duration f g).mpr ⟨e,m,b,o⟩,rfl,(income d f g _ _ _ (unique d v l n)).symm⟩

def unitInput : Input := ⟨1,0,1,fun _ => 1,fun x => x,0⟩
theorem unitLaw : boundedLaw unitInput := by
  have e (x : ℝ) (hx : 0 ≤ x) : cdf unitInput x = x := by
    simp [cdf,unitInput,setIntegral_const,Real.volume_Icc,ENNReal.toReal_ofReal hx]
  refine ⟨zero_lt_one,le_rfl,zero_lt_one,le_rfl,measurable_const,?_,
    fun _ _ => zero_lt_one,e 1 zero_le_one,?_⟩
  · dsimp only [unitInput]
    rw [integrableOn_const,Real.volume_Icc]
    exact Or.inr ENNReal.ofReal_lt_top
  · intro a h
    exact ⟨h,e a h.1,fun u hu he => (e u hu.1).symm.trans he⟩

theorem separation : ¬∀ p, Equivalent (WholeReference.model p) (submitted p) := by
  intro h
  let f : ℝ → ℝ := fun s => if s < 0 then 1 else 0
  let g : ℝ → ℝ := fun _ => 0
  refine candOnly (a:=WholeReference.model 1) (b:=submitted 1) unitInput
      (f,g,optimum unitInput) unitLaw ?_ ?_ (h 1)
  · apply (written _ _ _ _ _).mpr
    refine ⟨⟨?_,?_⟩,?_,?_,canonical unitInput⟩
    · simp [measurable,g,measurable_const]
    · simp [bounded,g]
    · intro u hu
      simp [f,g,not_lt.mpr hu]
    · simp [unitInput,f]
  · rintro ⟨a,_,e,_⟩
    have bad := congrFun e (-1)
    change (if (0:ℝ) ≤ -1 then a.cumulative (-1) else 0) = f (-1) at bad
    norm_num [f] at bad
end
end SalePath
#print axioms SalePath.onSegment
#print axioms SalePath.path
#print axioms SalePath.income
#print axioms SalePath.written
#print axioms SalePath.step
#print axioms SalePath.unique
#print axioms SalePath.canonical
#print axioms SalePath.retain
#print axioms SalePath.operational
#print axioms SalePath.unitLaw
#print axioms SalePath.separation
