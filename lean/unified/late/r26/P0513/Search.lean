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


noncomputable section
namespace Search513.General
open Search513 MeasureTheory Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable
-- Nonnegative receipts and disbursements are stored separately, so an
-- unbounded transfer is never replaced by the default Bochner integral.
def discount (r t : ℝ) := ENNReal.ofReal (Real.exp (-r*t))
def weight (c : Contract) (w : Ω) (s : ℝ) := ENNReal.ofReal (c.flow w (max s 0))
-- Extend the density by its time-zero value only outside the model clock.
theorem flowMeasurable (c : Contract) (hc : progress c) (w : Ω) :
    Measurable (weight c w) := by
  have hn (n : ℕ) : Measurable (fun s : ℝ => ENNReal.ofReal
      (c.flow w (min (max s 0) n))) := by
    letI : MeasurableSpace Ω := F n
    let clip : ℝ → Icc (0:ℝ) n := fun s =>
      ⟨min (max s 0) n,le_min (le_max_right _ _) (Nat.cast_nonneg _),min_le_right _ _⟩
    have hclip : Measurable clip := by
      apply Measurable.subtype_mk
      exact (measurable_id.max measurable_const).min measurable_const
    exact (((hc n (Nat.cast_nonneg n)).comp
      (hclip.prod_mk (measurable_const (a:=w)))).snd).ennreal_ofReal
  intro B hB
  have he : (weight c w) ⁻¹' B = ⋃ n : ℕ, Iic (n:ℝ) ∩
      (fun s : ℝ => ENNReal.ofReal (c.flow w (min (max s 0) n))) ⁻¹' B := by
    ext s
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_Iic]
    constructor
    · intro h
      obtain ⟨n,hn'⟩ := exists_nat_gt s
      exact ⟨n,hn'.le,by rw [min_eq_left (max_le hn'.le (Nat.cast_nonneg n))]; exact h⟩
    rintro ⟨n,hn',h⟩
    rw [min_eq_left (max_le hn' (Nat.cast_nonneg n))] at h
    exact h
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_Iic.inter (hn n hB)
def atoms (c : Contract) (w : Ω) :=
  Measure.sum (fun t : live c w => ENNReal.ofReal (c.atom w t.val) • Measure.dirac t.val)
def paidMeasure (c : Contract) (w : Ω) :=
  atoms c w + (volume.restrict (live c w)).withDensity (weight c w)
def series (c : Contract) (r : ℝ) (w : Ω) :=
  (∑' t : live c w, ENNReal.ofReal (c.atom w t.val) * discount r t.val) +
  ∫⁻ s in live c w, weight c w s * discount r s
def stieltjes (c : Contract) (r : ℝ) (w : Ω) :=
  ∫⁻ s, discount r s ∂paidMeasure c w

theorem expand (c : Contract) (r : ℝ) (w : Ω) (hw : Measurable (weight c w)) :
    stieltjes c r w = series c r w := by
  have hm : Measurable (discount r) :=
    ((measurable_const.mul measurable_id).exp).ennreal_ofReal
  unfold stieltjes paidMeasure atoms series
  rw [lintegral_add_measure,lintegral_sum_measure,
    lintegral_withDensity_eq_lintegral_mul _ hw]
  congr 1
  apply tsum_congr
  intro t
  rw [lintegral_smul_measure,lintegral_dirac]
  exact hm

def L (c : Contract) (w : Ω) (t : ℝ) :=
  (∑' s : Icc (0:ℝ) t, ENNReal.ofReal (c.atom w s.val)) +
    ∫⁻ s in Icc 0 t, weight c w s
def payRules (c : Contract) :=
  stopping c ∧ progress c ∧
  (∀ w t, 0 ≤ t → 0 ≤ c.atom w t ∧ 0 ≤ c.flow w t ∧
    (t ∉ live c w → c.atom w t = 0 ∧ c.flow w t = 0) ∧ L c w t < ⊤) ∧
  ∀ t : ℝ, 0 ≤ t → Measurable[F t] (fun w => L c w t)
def draw (d : Data) (c : Contract) (a : Effort) (w : Ω) :=
  ∫⁻ t in live c w, discount d.ρ t * (if a t w = d.high then ENNReal.ofReal d.c else 0)
def gross (d : Data) (c : Contract) (w : Ω) :=
  ENNReal.ofReal d.R * (∑' t : ↥(live c w ∩ w), discount d.r t.val) +
  match c.stop w with
  | none => 0
  | some t => discount d.r t * ENNReal.ofReal (v0 d)

abbrev Charges := Contract → ℝ → Ω → ℝ≥0∞
variable (law : Effort → Measure Ω) (d : Data)
def utility (pay : Charges) (c : Contract) (a : Effort) :=
  ((∫⁻ w, pay c d.ρ w ∂law a), ∫⁻ w, draw d c a w ∂law a)
def dominates (x y : ℝ≥0∞ × ℝ≥0∞) := y.1 + x.2 ≤ x.1 + y.2
def eligible (pay : Charges) (c : Contract) :=
  payRules c ∧ ∀ a, admissible d.low d.high a →
    dominates (utility law d pay c (fixed d.high)) (utility law d pay c a)
def signedProfit (pay : Charges) (c : Contract) :=
  ((∫⁻ w, gross d c w ∂law (fixed d.high)),∫⁻ w, pay c d.r w ∂law (fixed d.high))
def achievable (pay : Charges) :=
  {v | ∃ c, eligible law d pay c ∧ signedProfit law d pay c = v}

theorem paymentLaw (c : Contract) (hc : payRules c) : stieltjes c = series c := by
  funext r w
  exact expand c r w (flowMeasurable c hc.2.1 w)
theorem allDeviations (c : Contract) :
    eligible law d stieltjes c ↔ eligible law d series c := by
  unfold eligible
  apply and_congr_right
  intro hc
  simp only [utility,paymentLaw c hc]
theorem cashSets :
    achievable law d stieltjes = achievable law d series := by
  ext v
  simp only [achievable,Set.mem_setOf_eq,allDeviations]
  apply exists_congr
  intro c
  apply and_congr_right
  intro he
  simp only [signedProfit,paymentLaw c he.1]
#print axioms flowMeasurable
#print axioms expand
#print axioms paymentLaw
#print axioms allDeviations
#print axioms cashSets
end Search513.General
end



noncomputable section
namespace Search513.Representation
open Search513 Search513.General Set MeasureTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable
-- The decision in (6) is the cumulative measure and stopping time.
-- A pointwise counterexample to adaptedness of one density must not be
-- turned into a counterexample to implementation of that decision.
def spike : Contract := {cash 0 with
  flow := fun w t => if t = 0 ∧ (1:ℝ) ∈ w then 1 else 0}
def twin (a b : Ω) : MeasurableSpace Ω where
  MeasurableSet' A := a ∈ A ↔ b ∈ A
  measurableSet_empty := Iff.rfl
  measurableSet_compl := fun _ h => not_congr h
  measurableSet_iUnion := by
    intro A h
    simp only [mem_iUnion]
    exact exists_congr h
theorem atZero (a b : Ω) : F 0 ≤ twin a b := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,hs,k,rfl⟩
  have e := le_antisymm hs.2 hs.1
  change N a s = k ↔ N b s = k
  simp [e,N]
theorem noProgress : ¬progress spike := by
  intro h
  letI : MeasurableSpace Ω := F 0
  let t : Icc (0:ℝ) 0 := ⟨0,le_rfl,le_rfl⟩
  have hm : Measurable (fun w => spike.flow w 0) :=
    ((h 0 le_rfl).comp ((measurable_const (a:=t)).prod_mk measurable_id)).snd
  have e : spike.flow ∅ 0 = 1 ↔ spike.flow {(1:ℝ)} 0 = 1 :=
    atZero _ _ _ (hm (measurableSet_singleton (1:ℝ)))
  simp [spike] at e
theorem zeroFlow (w : Ω) : ∀ᵐ t ∂volume, weight spike w t = weight (cash 0) w t ∨ t < 0 := by
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with t ht
  rcases lt_or_ge t 0 with he|he
  · exact Or.inr he
  exact Or.inl (by simp [weight,spike,cash,max_eq_left he,ht])
theorem sameBook (w : Ω) (t : ℝ) : L spike w t = L (cash 0) w t := by
  unfold L
  have eq : (∫⁻ s in Icc 0 t, weight spike w s) = ∫⁻ s in Icc 0 t, weight (cash 0) w s := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (zeroFlow w),ae_restrict_mem measurableSet_Icc] with s h hs
    exact h.resolve_right (not_lt.mpr hs.1)
  rw [eq]
  rfl
theorem canonical : payRules (cash 0) := by
  obtain ⟨h,g⟩ := cashPublic 0
  refine ⟨h,g,?_,?_⟩
  · intro w t _
    simp [cash,L,weight]
  intro t _
  simp [L,cash,weight]
theorem paymentMeasure (w : Ω) : paidMeasure spike w = paidMeasure (cash 0) w := by
  have h : volume.restrict (live spike w) = 0 := by
    change volume.restrict (Icc (0:ℝ) 0) = 0
    simp
  have h' : volume.restrict (live (cash 0) w) = 0 := h
  rw [paidMeasure,paidMeasure,h,h']
  have e (f : ℝ → ℝ≥0∞) : (0 : Measure ℝ).withDensity f = 0 := by
    ext s hs
    rw [withDensity_apply _ hs]
    simp
  rw [e,e]
  rfl
theorem sameEconomics (law : Effort → Measure Ω) (d : Data) :
    (∀ a, utility law d stieltjes spike a = utility law d series (cash 0) a) ∧
    signedProfit law d stieltjes spike = signedProfit law d series (cash 0) := by
  have e : stieltjes spike = series (cash 0) := by
    rw [← paymentLaw _ canonical]
    funext r w
    rw [stieltjes,stieltjes,paymentMeasure]
  unfold utility signedProfit
  rw [e]
  exact ⟨fun _ => rfl,rfl⟩
#print axioms atZero
#print axioms noProgress
#print axioms zeroFlow
#print axioms sameBook
#print axioms canonical
#print axioms paymentMeasure
#print axioms sameEconomics
end Search513.Representation
end

noncomputable section
namespace Search513.Whole
open Search513 Search513.General Set MeasureTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable
-- Lines 16-21 quantify over Gamma=(L,tau) and require nonnegative
-- transfers for t >= 0. The manuscript also forces zero after stopping.
-- With the complete L as the decision this changes the admissible set;
-- if only the stopped process is identified there is no such distinction.
def late : Contract := {cash 0 with atom := fun _ s => if s = 1 then 1 else 0}
theorem ledger (w : Ω) (t : ℝ) :
    L late w t = if 1 ≤ t then 1 else 0 := by
  have h : (∫⁻ s in Icc 0 t, weight late w s) = 0 := by simp [weight,late,cash]
  rw [L,h,add_zero]
  split
  next ht =>
    let z : Icc (0:ℝ) t := ⟨1,zero_le_one,ht⟩
    rw [tsum_eq_single z]
    · simp [late,z]
    intro y hy
    have he : y.val ≠ 1 := fun g => hy (Subtype.ext g)
    simp [late,he]
  next ht =>
    have he (y : Icc (0:ℝ) t) : late.atom w y.val = 0 := by
      have hn : y.val ≠ 1 := by
        intro g
        have hu := y.property.2
        exact ht (by rw [← g];exact hu)
      simp [late,hn]
    simp [he]
theorem transfer (r : ℝ) (w : Ω) :
    payment late r w = payment (cash 0) r w := by
  have a (s : live late w) : late.atom w s.val = (cash 0).atom w s.val := by
    have h : s.val ∈ Icc (0:ℝ) 0 := s.property
    have e := le_antisymm h.2 h.1
    simp [late,e,cash]
  unfold payment
  have e : (∑' s : live late w, Real.exp (-r*s.val) * late.atom w s.val) =
      (∑' s : live (cash 0) w, Real.exp (-r*s.val) * (cash 0).atom w s.val) :=
    tsum_congr (fun s => by rw [a s])
  rw [e]
  rfl
variable (law : Effort → Measure Ω) (d : Data)
def reference (c : Contract) :=
  (∀ t, 0 ≤ t → ∀ w, 0 ≤ c.atom w t ∧ 0 ≤ c.flow w t ∧ L c w t < ⊤) ∧
  (∀ t : ℝ, 0 ≤ t → Measurable[F t] (fun w => L c w t)) ∧ stopping c ∧
  incentives law c d.ρ d.high d.c d.low
theorem feasible (hl : ∀ a, admissible d.low d.high a → hazard (law a) a) :
    reference law d late ∧
    profit law late d.r d.R d.low d.high = profit law (cash 0) d.r d.R d.low d.high := by
  have he (a : Effort) : agentValue law late d.ρ d.high d.c a =
      agentValue law (cash 0) d.ρ d.high d.c a := by
    simp only [agentValue,transfer]
    rfl
  refine ⟨⟨?_,?_,(cashPublic 0).1,?_⟩,?_⟩
  · intro t _ w
    rw [ledger]
    simp only [late,cash]
    split_ifs <;> simp
  · intro t _
    simp only [ledger]
    exact measurable_const
  · simp only [incentives,he]
    exact (cashMain law d hl 0).1
  · simp only [profit,transfer]
    rfl
theorem frozen (c : Contract) (hc : payRules c) (w : Ω) (hs : c.stop w = some 0)
    (t : ℝ) (ht : 0 ≤ t) : L c w t = ENNReal.ofReal (c.atom w 0) := by
  have hz (s : ℝ) (hp : 0 < s) : c.atom w s = 0 ∧ c.flow w s = 0 :=
    (hc.2.2.1 w s hp.le).2.2.1 (by simp [live,hs,hp.not_le,hp.ne'])
  have he : (∫⁻ s in Icc 0 t, weight c w s) = 0 := by
    have h : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by simp [ae_iff]
    have e : (∫⁻ s in Icc 0 t, weight c w s) = ∫⁻ _s in Icc (0:ℝ) t, (0:ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Icc] with s hn hi
      have hp := lt_of_le_of_ne hi.1 (Ne.symm hn)
      simp [weight,max_eq_left hi.1,(hz s hp).2]
    simpa using e
  let z : Icc (0:ℝ) t := ⟨0,le_rfl,ht⟩
  rw [L,he,add_zero,tsum_eq_single z]
  intro y hy
  have hn : y.val ≠ 0 := fun g => hy (Subtype.ext g)
  have hp := lt_of_le_of_ne y.property.1 (Ne.symm hn)
  simp [(hz y.val hp).1]
theorem excludes :
    ¬ ∃ c, payRules c ∧ c.stop = late.stop ∧ L c = L late := by
  rintro ⟨c,hc,hs,he⟩
  have hs' : c.stop ∅ = some 0 := congrFun hs ∅
  have e := (frozen c hc ∅ hs' 0 le_rfl).trans (frozen c hc ∅ hs' 1 zero_le_one).symm
  rw [he,ledger,ledger] at e
  norm_num at e
theorem separated (hl : ∀ a, admissible d.low d.high a → hazard (law a) a) :
    reference law d late ∧
    (¬ ∃ c, payRules c ∧ c.stop = late.stop ∧ L c = L late) ∧
    profit law late d.r d.R d.low d.high = v0 d := by
  refine ⟨(feasible law d hl).1,excludes,?_⟩
  rw [(feasible law d hl).2,(cashMain law d hl 0).2,sub_zero]
#print axioms ledger
#print axioms transfer
#print axioms feasible
#print axioms frozen
#print axioms excludes
#print axioms separated
end Search513.Whole
end
