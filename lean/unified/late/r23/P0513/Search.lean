import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search513
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- observations: N counts (0,t]. Path space represented by its event times.
abbrev Ω := Set ℝ
def regular (w : Ω) := w ⊆ Ioi 0 ∧ ∀ t : ℝ, (w ∩ Ioc 0 t).Finite
def N (w : Ω) (t : ℝ) : ℕ := (w ∩ Ioc 0 t).ncard
def F (t : ℝ) : MeasurableSpace Ω := MeasurableSpace.generateFrom
  {A | ∃ s : ℝ, s ∈ Icc 0 t ∧ ∃ k : ℕ, A = {w | N w s = k}}
def pred : MeasurableSpace (ℝ × Ω) := MeasurableSpace.generateFrom
  {A | (∃ B, MeasurableSet[F 0] B ∧ A = ({0} : Set ℝ) ×ˢ B) ∨
       (∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ ∃ B, MeasurableSet[F s] B ∧ A = Ioc s t ×ˢ B)}
abbrev Effort := ℝ → Ω → ℝ
def admissible (low high : ℝ) (a : Effort) :=
  Measurable[pred] (fun x => a x.1 x.2) ∧
  ∀ t : ℝ, 0 ≤ t → ∀ w, a t w = low ∨ a t w = high

-- arrivalLaw: integrate the conditional no-jump probability over each past event.
def survive (a : Effort) (t h : ℝ) (w : Ω) :=
  Real.exp (-(∫ s in Ioc t (t+h), a s (w ∩ Ioc 0 t)))
def quiet (t h : ℝ) := {w : Ω | N w (t+h) = N w t}
def hazard (P : Measure Ω) (a : Effort) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, regular w) ∧
  ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → ∀ B, MeasurableSet[F t] B →
    (P (B ∩ quiet t h)).toReal = ∫ w in B, survive a t h w ∂P

def fixed (q : ℝ) : Effort := fun _ _ => q
theorem firstUnit (P : Measure Ω) (q : ℝ) (ha : hazard P (fixed q)) :
    (P (quiet 0 1)).toReal = Real.exp (-q) := by
  letI := ha.1
  have h := ha.2.2 0 1 le_rfl zero_le_one univ MeasurableSet.univ
  simp [survive,fixed,Real.volume_Ioc] at h
  exact h

theorem distinct (P Q : Measure Ω) (l h : ℝ) (hl : l < h)
    (ha : hazard P (fixed l)) (hb : hazard Q (fixed h)) :
    (Q (quiet 0 1)).toReal < (P (quiet 0 1)).toReal ∧ Q ≠ P := by
  have hh : (Q (quiet 0 1)).toReal < (P (quiet 0 1)).toReal := by
    rw [firstUnit _ _ ha,firstUnit _ _ hb]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hl)
  exact ⟨hh,fun hq => by rw [hq] at hh; exact lt_irrefl _ hh⟩

-- Stopping and payments. none = permanent relationship, endpoints included.
structure Contract where
  stop : Ω → Option ℝ
  atom : Ω → ℝ → ℝ
  flow : Ω → ℝ → ℝ
def live (c : Contract) (w : Ω) : Set ℝ :=
  match c.stop w with
  | none => Ici 0
  | some u => Icc 0 u
def stopping (c : Contract) :=
  ∀ t : ℝ, 0 ≤ t → MeasurableSet[F t] {w | ∃ s ∈ Icc 0 t, c.stop w = some s}
def payment (c : Contract) (r : ℝ) (w : Ω) :=
  (∑' t : live c w, Real.exp (-r*t.val) * c.atom w t.val) +
  ∫ t in live c w, Real.exp (-r*t) * c.flow w t
def expense (c : Contract) (ρ h k : ℝ) (a : Effort) (w : Ω) :=
  ∫ t in live c w, Real.exp (-ρ*t) * (if a t w = h then k else 0)
def receipts (c : Contract) (r R l : ℝ) (w : Ω) :=
  R*(∑' t : ↥(live c w ∩ w), Real.exp (-r*t.val)) +
  match c.stop w with
  | none => 0
  | some u => Real.exp (-r*u) * (l*R/r)
def agentValue (law : Effort → Measure Ω) (c : Contract) (ρ h k : ℝ) (a : Effort) :=
  ∫ w, payment c ρ w - expense c ρ h k a w ∂law a
def incentives (law : Effort → Measure Ω) (c : Contract) (ρ h k l : ℝ) :=
  ∀ a, admissible l h a → hazard (law a) a ∧
    agentValue law c ρ h k a ≤ agentValue law c ρ h k (fixed h)
def profit (law : Effort → Measure Ω) (c : Contract) (r R l h : ℝ) :=
  ∫ w, receipts c r R l w - payment c r w ∂law (fixed h)

-- Same discount, same actual effort. Transfers cancel only under that same law.
theorem aggregate (law : Effort → Measure Ω) (c : Contract) (r R l h k : ℝ)
    (hi : Integrable (receipts c r R l) (law (fixed h)))
    (hp : Integrable (payment c r) (law (fixed h)))
    (he : Integrable (expense c r h k (fixed h)) (law (fixed h))) :
    profit law c r R l h + agentValue law c r h k (fixed h) =
      ∫ w, receipts c r R l w - expense c r h k (fixed h) w ∂law (fixed h) := by
  unfold profit agentValue
  rw [integral_sub hi hp,integral_sub hp he,integral_sub hi he]
  ring
#print axioms firstUnit
#print axioms distinct
#print axioms aggregate
end Search513
end

noncomputable section
namespace Search513
open MeasureTheory Set Filter
attribute [local instance] Classical.propDecidable
structure Data where
  low : ℝ
  high : ℝ
  R : ℝ
  c : ℝ
  r : ℝ
  ρ : ℝ
  ok : 0 ≤ low ∧ low < high ∧ 0 ≤ R ∧ 0 ≤ c ∧ c ≤ (high-low)*R ∧ 0 < r ∧ r ≤ ρ
def beta (d : Data) := d.c/(d.high-d.low)
def v0 (d : Data) := d.low*d.R/d.r
theorem benchmark (d : Data) : beta d ∈ Icc 0 d.R := by
  obtain ⟨_,h,_,hc,hc',_⟩ := d.ok
  unfold beta
  exact ⟨div_nonneg hc (sub_nonneg.mpr h.le),
    (div_le_iff (sub_pos.mpr h)).mpr (by rwa [mul_comm])⟩

-- Public stopping time 0 and a nonnegative lump transfer at that same instant.
def cash (x : ℝ) : Contract := ⟨fun _ => some 0,fun _ t => if t = 0 then x else 0,
  fun _ _ => 0⟩
def progress (c : Contract) := ∀ t : ℝ, 0 ≤ t →
  Measurable[(inferInstance : MeasurableSpace (Icc (0:ℝ) t)).prod (F t)]
    (fun u : Icc (0:ℝ) t × Ω => (c.atom u.2 u.1,c.flow u.2 u.1))
theorem cashPublic (x : ℝ) : stopping (cash x) ∧ progress (cash x) := by
  constructor
  · intro t ht
    have he : {w | ∃ s ∈ Icc 0 t, (cash x).stop w = some s} = Set.univ := by
      ext w
      exact ⟨fun _ => trivial,fun _ => ⟨0,⟨le_rfl,ht⟩,rfl⟩⟩
    rw [he]
    exact MeasurableSet.univ
  intro t ht
  letI : MeasurableSpace Ω := F t
  have h : Measurable (fun u : Icc (0:ℝ) t × Ω => (u.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hz : MeasurableSet {u : Icc (0:ℝ) t × Ω | (u.1:ℝ) = 0} :=
    h (measurableSet_singleton _)
  exact (Measurable.ite hz (measurable_const (a:=x)) (measurable_const (a:=(0:ℝ)))).prod_mk
    measurable_const

theorem cashPaid (x r : ℝ) (w : Ω) : payment (cash x) r w = x := by
  let z : live (cash x) w := ⟨0,show (0:ℝ) ∈ Icc (0:ℝ) 0 from ⟨le_rfl,le_rfl⟩⟩
  unfold payment
  rw [tsum_eq_single z]
  · simp [cash,z]
  intro y h
  have hy : y.val ∈ Icc (0:ℝ) 0 := y.property
  exact False.elim (h (Subtype.ext (le_antisymm hy.2 hy.1)))

theorem cashAgent (law : Effort → Measure Ω) (d : Data) (a : Effort)
    (ha : hazard (law a) a) (x : ℝ) :
    agentValue law (cash x) d.ρ d.high d.c a = x := by
  letI := ha.1
  have he : ∀ w, expense (cash x) d.ρ d.high d.c a w = 0 := by
    intro w
    simp [expense,live,cash]
  simp only [agentValue,cashPaid,he,sub_zero]
  simp

theorem cashMain (law : Effort → Measure Ω) (d : Data)
    (hl : ∀ a, admissible d.low d.high a → hazard (law a) a) (x : ℝ) :
    incentives law (cash x) d.ρ d.high d.c d.low ∧
    profit law (cash x) d.r d.R d.low d.high = v0 d - x := by
  have hh := hl (fixed d.high) ⟨measurable_const,fun _ _ _ => Or.inr rfl⟩
  constructor
  · intro a ha
    exact ⟨hl _ ha,by rw [cashAgent law d a (hl _ ha),cashAgent law d _ hh]⟩
  letI := hh.1
  have he : ∀ᵐ w ∂law (fixed d.high), receipts (cash x) d.r d.R d.low w = v0 d := by
    filter_upwards [hh.2.1] with w hw
    have hz : live (cash x) w ∩ w = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      rintro t ⟨ht,ht'⟩
      have h : t ∈ Icc (0:ℝ) 0 := ht
      exact (not_lt_of_ge h.2) (hw.1 ht')
    unfold receipts
    rw [hz]
    simp [cash,v0]
  unfold profit
  have hc : (∫ _w, v0 d-x ∂law (fixed d.high)) = v0 d-x := by simp
  refine Eq.trans (integral_congr_ae ?_) hc
  filter_upwards [he] with w hw
  rw [hw,cashPaid]
#print axioms benchmark
#print axioms cashPublic
#print axioms cashPaid
#print axioms cashAgent
#print axioms cashMain
end Search513
end

