import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Real.Sqrt
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Search505
variable {Ω : Type} [MeasurableSpace Ω]

-- time_change, balance, availability. Bool indexes both classes and servers.
structure Input (Ω : Type) where
  A : Ω → Bool → ℝ → ℕ
  S : Ω → Bool → Bool → ℝ → ℕ
  Y : Ω → ℕ → ℝ
  init : ∀ w i, A w i 0 = 0
  clock : ∀ w i j, S w i j 0 = 0
  h : Bool → ℝ
  n : ℕ
  γ : ℝ

abbrev Policy (Ω : Type) := Ω → Bool → Bool → ℝ → ℝ
variable (d : Input Ω) (T : Policy Ω)
def departures (w : Ω) (i j : Bool) (s : ℝ) := d.S w i j (T w i j s)
def possible (w : Ω) (t : ℝ) := ∀ i,
  departures d T w i true t + departures d T w i false t ≤ d.A w i t

-- Complete observable history, including auxiliary sequence and all actual departures.
def same (w v : Ω) (t : ℝ) := d.Y w = d.Y v ∧ ∀ s, 0 ≤ s → s ≤ t →
  ∀ i, d.A w i s = d.A v i s ∧ ∀ j, departures d T w i j s = departures d T v i j s
def causal := ∀ w v t, 0 ≤ t → same d T w v t → ∀ i j, T w i j t = T v i j t

-- No null violation can hide in an observable history of positive probability.
theorem positive_histories (P : Measure Ω)
    (h : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → possible d T w t)
    (w : Ω) (t : ℝ) (ht : 0 ≤ t) (hbad : ¬ possible d T w t) :
    P {v | same d T w v t} = 0 := by
  have hz : P {v | ¬ (∀ t, 0 ≤ t → possible d T v t)} = 0 := h
  apply measure_mono_null _ hz
  intro v hv hgood
  change same d T w v t at hv
  apply hbad
  intro i
  obtain ⟨ha,hs⟩ := hv.2 t ht le_rfl i
  rw [hs true,hs false,ha]
  exact hgood t ht i

-- A null branch recognizable from the initial auxiliary sequence can be idled.
variable (good : Set Ω)
open Classical in
def safe : Policy Ω := fun w => if w ∈ good then T w else fun _ _ _ => 0

theorem safe_paths (h : ∀ w ∈ good, ∀ t, 0 ≤ t → possible d T w t) :
    ∀ w t, 0 ≤ t → possible d (safe T good) w t := by
  intro w t ht
  by_cases hw : w ∈ good
  · simpa only [possible,departures,safe,if_pos hw] using h w hw t ht
  · simp [possible,departures,safe,hw,d.clock]

theorem safe_causal (hc : causal d T)
    (hy : ∀ w v, d.Y w = d.Y v → (w ∈ good ↔ v ∈ good)) :
    causal d (safe T good) := by
  intro w v t ht h i j
  have e := hy w v h.1
  by_cases hw : w ∈ good
  · have hv := e.mp hw
    have h' : same d T w v t := by
      simpa only [same,departures,safe,if_pos hw,if_pos hv] using h
    simpa only [safe,if_pos hw,if_pos hv] using hc w v t ht h' i j
  · have hv := mt e.mpr hw
    simp [safe,hw,hv]

def stock (w : Ω) (i : Bool) (t : ℝ) : ℝ :=
  (d.A w i t : ℝ) - departures d T w i true t - departures d T w i false t
def cost (P : Measure Ω) :=
  ∫⁻ w, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-d.γ*t) *
    (d.h true*(stock d T w true t/Real.sqrt d.n) +
     d.h false*(stock d T w false t/Real.sqrt d.n))) ∂volume ∂P

theorem same_cost (P : Measure Ω) (h : ∀ᵐ w ∂P, w ∈ good) :
    cost d (safe T good) P = cost d T P := by
  apply lintegral_congr_ae
  filter_upwards [h] with w hw
  simp only [stock,departures,safe,if_pos hw]

#print axioms positive_histories
#print axioms safe_paths
#print axioms safe_causal
#print axioms same_cost
end Search505

namespace Search505
variable {Ω : Type} [MeasurableSpace Ω] (d : Input Ω) (T : Policy Ω)

-- Pull back the product sigma algebra, including every time up to t.
abbrev Record (t : ℝ) :=
  (ℕ → ℝ) × (Icc (0:ℝ) t → Bool → ℕ × (Bool → ℕ))
def recordAt (t : ℝ) (w : Ω) : Record t :=
  (d.Y w, fun s i => (d.A w i s, fun j => departures d T w i j s))
def observation (t : ℝ) := MeasurableSpace.comap (recordAt d T t) inferInstance
def adapted := ∀ t : ℝ, 0 ≤ t → ∀ i j,
  Measurable[observation d T t] fun w => T w i j t

-- The new filtration is itself induced by the repaired action.
theorem adaptedSafe (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) (h : adapted d T) :
    adapted d (safe T (d.Y ⁻¹' B)) := by
  classical
  intro t ht i j U hU
  obtain ⟨C,hC,hpre⟩ := h t ht i j hU
  let G : Set (Record t) := Prod.fst ⁻¹' B
  have hG : MeasurableSet G := measurable_fst hB
  refine ⟨(C ∩ G) ∪ (if (0:ℝ) ∈ U then Gᶜ else ∅),?_,?_⟩
  · apply (hC.inter hG).union
    split
    · exact hG.compl
    · exact MeasurableSet.empty
  ext w
  have hw : recordAt d T t w ∈ C ↔ T w i j t ∈ U :=
    Set.ext_iff.mp hpre w
  by_cases hw' : w ∈ d.Y ⁻¹' B
  · have hy : d.Y w ∈ B := hw'
    have he : recordAt d (safe T (d.Y ⁻¹' B)) t w = recordAt d T t w := by
      simp only [recordAt,departures,safe,if_pos hw']
    by_cases hz : (0:ℝ) ∈ U <;>
      simp [he,hz,G,safe,hy,recordAt,departures] at hw ⊢ <;> exact hw
  · have hy : d.Y w ∉ B := hw'
    by_cases hz : (0:ℝ) ∈ U <;> simp [G,safe,hy,recordAt,hz]

def capacity (w : Ω) := ∀ j, (∀ i, T w i j 0 = 0 ∧
    ContinuousOn (T w i j) (Ici 0) ∧ MonotoneOn (T w i j) (Ici 0)) ∧
  ∀ s t, 0 ≤ s → s ≤ t →
    (T w true j t - T w true j s) + (T w false j t - T w false j s) ≤ t-s
def idle (w : Ω) (j : Bool) (t : ℝ) := t - (T w true j t + T w false j t)
theorem idleMonotone (w : Ω) (h : capacity T w) (j : Bool) :
    MonotoneOn (idle T w j) (Ici 0) := by
  intro s hs t ht hst
  unfold idle
  linarith [(h j).2 s t hs hst]

theorem capacitySafe (G : Set Ω) (h : ∀ w ∈ G, capacity T w) :
    ∀ w, capacity (safe T G) w := by
  intro w
  by_cases hw : w ∈ G
  · simpa only [capacity,safe,if_pos hw] using h w hw
  intro j
  constructor
  · intro i
    simp only [safe,if_neg hw]
    exact ⟨trivial,continuousOn_const,fun _ _ _ _ _ => le_rfl⟩
  intro s t hs hst
  simp only [safe,if_neg hw,sub_zero,add_zero]
  exact sub_nonneg.mpr hst

def admissible := adapted d T ∧ ∀ w, capacity T w ∧ ∀ t, 0 ≤ t → possible d T w t
def value (P : Measure Ω) := sInf {z | ∃ a, admissible d a ∧ cost d a P = z}

-- Under seed-observable exceptions no finite-n value is changed by imposing
-- availability and capacity at every sample, including null ones.
def seedAdmissible (P : Measure Ω) := adapted d T ∧ ∃ B : Set (ℕ → ℝ),
  MeasurableSet B ∧ (∀ᵐ w ∂P, d.Y w ∈ B) ∧
    ∀ w, d.Y w ∈ B → capacity T w ∧ ∀ t, 0 ≤ t → possible d T w t

theorem seedValue (P : Measure Ω) :
    value d P = sInf {z | ∃ a, seedAdmissible d a P ∧ cost d a P = z} := by
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨a,⟨ha,hw⟩,rfl⟩
    exact ⟨a,⟨ha,Set.univ,MeasurableSet.univ,Filter.eventually_of_forall
      (fun _ => Set.mem_univ _),fun w _ => hw w⟩,rfl⟩
  rintro ⟨a,⟨ha,B,hB,hp,hw⟩,rfl⟩
  let G := d.Y ⁻¹' B
  refine ⟨safe a G,⟨adaptedSafe d a B hB ha,?_⟩,same_cost d a G P hp⟩
  intro w
  exact ⟨capacitySafe a G (fun v hv => (hw v hv).1) w,
    safe_paths d a G (fun v hv => (hw v hv).2) w⟩

#print axioms adaptedSafe
#print axioms idleMonotone
#print axioms capacitySafe
#print axioms seedValue
end Search505

