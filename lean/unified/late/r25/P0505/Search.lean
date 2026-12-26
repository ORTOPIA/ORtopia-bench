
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

-- Start R24
namespace Search505
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω] (d : Input Ω) (T : Policy Ω)

-- Restrict the sample space itself. The controller receives no test of membership in G.
def subInput (G : Set Ω) : Input G where
  A := fun w => d.A w
  S := fun w => d.S w
  Y := fun w => d.Y w
  init := fun w => d.init w
  clock := fun w => d.clock w
  h := d.h
  n := d.n
  γ := d.γ
def subPolicy (G : Set Ω) : Policy G := fun w => T w
def validPaths := {w | capacity T w ∧ ∀ t, 0 ≤ t → possible d T w t}
theorem restrictAdapted (G : Set Ω) (ha : adapted d T) :
    adapted (subInput d G) (subPolicy T G) := by
  intro t ht i j U hU
  obtain ⟨C,hC,hpre⟩ := ha t ht i j hU
  refine ⟨C,hC,?_⟩
  exact congrArg (fun B : Set Ω => (fun w : G => w.val) ⁻¹' B) hpre
theorem restrictFeasible (ha : adapted d T) :
    admissible (subInput d (validPaths d T)) (subPolicy T (validPaths d T)) :=
  ⟨restrictAdapted d T _ ha,fun w => w.property⟩

-- Evaluation by extension by zero off the restricted space, not a policy which
-- tests G at the initial time. All cylinder event probabilities are unchanged.
open Classical in
def onSpace (G : Set Ω) (P : Measure Ω) :=
  ∫⁻ w, if h : w ∈ G then
    ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-d.γ*t) *
      (d.h true*(stock (subInput d G) (subPolicy T G) ⟨w,h⟩ true t/Real.sqrt d.n) +
       d.h false*(stock (subInput d G) (subPolicy T G) ⟨w,h⟩ false t/Real.sqrt d.n))) ∂volume
    else 0 ∂P

theorem remove_arbitrary_null (P : Measure Ω) (ha : adapted d T)
    (hg : ∀ᵐ w ∂P, w ∈ validPaths d T) :
    admissible (subInput d (validPaths d T)) (subPolicy T (validPaths d T)) ∧
    onSpace d T (validPaths d T) P = cost d T P ∧
    ∀ B : Set Ω, P (B ∩ validPaths d T) = P B := by
  refine ⟨restrictFeasible d T ha,?_,?_⟩
  · apply lintegral_congr_ae
    filter_upwards [hg] with w hw
    rw [dif_pos hw]
    rfl
  · intro B
    apply measure_congr
    filter_upwards [hg] with w hw
    exact propext (and_iff_left hw)
#print axioms restrictAdapted
#print axioms restrictFeasible
#print axioms remove_arbitrary_null
end Search505

namespace Common24
open Search505 Set MeasureTheory
noncomputable section
variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable (P : Measure Ω) (Y : Ω → ℕ → E) (d : Input Ω) (T : Policy Ω)
-- Only the supplied sequence and observed counts, with an arbitrary common seed space.
def observed (t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w => (Y w,(recordAt d T t w).2)) inferInstance
def thresholds := ∀ t : ℝ, 0 ≤ t → ∀ i j a,
  MeasurableSet[observed Y d T t] {w | a < T w i j t}
def feedback := ∀ t : ℝ, 0 ≤ t → ∀ i j,
  Measurable[observed Y d T t] (fun w => T w i j t)
theorem threshold_iff : thresholds Y d T ↔ feedback Y d T := by
  constructor
  · exact fun h t ht i j => @measurable_of_Ioi ℝ Ω _ _ _ (observed Y d T t) _ _ _ (fun w => T w i j t) (fun a => h t ht i j a)
  · exact fun h t ht i j a => h t ht i j measurableSet_Ioi

theorem cannotDistinguish (h : feedback Y d T) (w v : Ω) (t : ℝ) (ht : 0 ≤ t)
    (hy : Y w = Y v) (hist : ∀ s, 0 ≤ s → s ≤ t → ∀ i, d.A w i s = d.A v i s ∧
      ∀ j, departures d T w i j s = departures d T v i j s) :
    ∀ i j, T w i j t = T v i j t := by
  have eq : (Y w,(recordAt d T t w).2) = (Y v,(recordAt d T t v).2) := by
    refine Prod.ext hy ?_
    funext s i
    have hv := hist s s.property.1 s.property.2 i
    exact Prod.ext hv.1 (funext hv.2)
  intro i j
  obtain ⟨C,_,he⟩ := h t ht i j (measurableSet_singleton (T v i j t))
  change w ∈ (fun z => T z i j t) ⁻¹' {T v i j t}
  rw [← he]
  change (Y w,(recordAt d T t w).2) ∈ C
  rw [eq]
  exact (show v ∈ _ from (congrArg (fun U : Set Ω => v ∈ U) he).mpr rfl)

-- The same full-probability set works for an entire sequence of systems,
-- without completing any of the controllers' observation sigma algebras.
theorem common_event (D : ℕ → Input Ω) (x : ℕ → Policy Ω) :
    ((∀ n, thresholds Y (D n) (x n)) ∧
       (∀ n, ∀ᵐ w ∂P, w ∈ validPaths (D n) (x n))) ↔
    ((∀ n, feedback Y (D n) (x n)) ∧
       (∀ᵐ w ∂P, ∀ n, w ∈ validPaths (D n) (x n))) := by
  simp only [threshold_iff,ae_all_iff]

theorem allocations :
    {z | ∃ x, thresholds Y d x ∧ (∀ᵐ w ∂P, w ∈ validPaths d x) ∧
      (x,cost d x P) = z} =
    {z | ∃ x, feedback Y d x ∧ (∀ᵐ w ∂P, w ∈ validPaths d x) ∧
      (x,cost d x P) = z} := by
  simp only [threshold_iff]
#print axioms threshold_iff
#print axioms cannotDistinguish
#print axioms common_event
#print axioms allocations
end
end Common24

namespace Null505
open Search505 Common24 Set MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (d : Input Ω) (b : ℝ)
-- Lift all the original samples together, without giving the controller a new signal.
def keep : Ω → Ω × Bool := fun w => (w,false)
def liftLaw := P.map keep
theorem keepEvents (B : Set (Ω × Bool)) (hm : MeasurableSet B) :
    liftLaw P B = P {w | (w,false) ∈ B} := by
  exact Measure.map_apply (measurable_id.prod_mk measurable_const) hm
-- The added branch inserts one first service at time b, then renews.
-- All original service intervals follow the new first interval on this branch.
def extend (hp : 0 < b) : Input (Ω × Bool) where
  A := fun w => d.A w.1
  S := fun w i j s =>
    if w.2 = true ∧ i = true ∧ j = true then
      if b ≤ s then 1 + d.S w.1 i j (s-b) else 0
    else d.S w.1 i j s
  Y := fun w => d.Y w.1
  init := fun w => d.init w.1
  clock := by intro w i j; simp [hp.not_le,d.clock]
  h := d.h
  n := d.n
  γ := d.γ

def advance : Policy (Ω × Bool) :=
  fun _ i j t => if i = true ∧ j = true then min t b else 0
theorem canAdvance (hp : 0 < b)
    (hs : ∀ w s, 0 ≤ s → s ≤ b → d.S w true true s = 0) :
    thresholds (extend d b hp).Y (extend d b hp) (@advance Ω b) ∧
    (∀ᵐ w ∂liftLaw P, w ∈ validPaths (extend d b hp) (@advance Ω b)) := by
  constructor
  · apply (threshold_iff _ _ _).mpr
    exact fun _ _ _ _ => measurable_const
  have ha : ∀ᵐ w ∂liftLaw P, w.2 = false := by
    rw [ae_iff,keepEvents]
    · simp
    · exact (measurable_snd (measurableSet_singleton false)).compl
  filter_upwards [ha] with w hw
  constructor
  · intro j
    constructor
    · intro i
      unfold advance
      split
      · exact ⟨min_eq_left hp.le,(continuous_id.min continuous_const).continuousOn,
          fun _ _ _ _ h => min_le_min_right _ h⟩
      · exact ⟨rfl,continuousOn_const,fun _ _ _ _ _ => le_rfl⟩
    intro s t h0 hl
    cases j <;> simp [advance]
    · exact hl
    · rcases le_total s b with k|k
      · left; rw [min_eq_left k];linarith
      · right; rw [min_eq_right k];linarith
  · intro t ht i
    have hc := hs w.1 (min t b) (le_min ht hp.le) (min_le_right _ _)
    cases i <;> simp [departures,extend,advance,hw,d.clock,hc]

theorem noRestoration (hp : 0 < b)
    (ha : ∀ w i s, 0 ≤ s → s ≤ b → d.A w i s = 0)
    (R : Policy (Ω × Bool))
    (hR : thresholds (extend d b hp).Y (extend d b hp) R)
    (hv : ∀ w, w ∈ validPaths (extend d b hp) R) :
    ∀ w : Ω, R (w,false) true true b < (@advance Ω b) (w,false) true true b := by
  let D := extend d b hp
  have hz (w : Ω × Bool) (s : ℝ) (h : 0 ≤ s) (ht : s ≤ b) (i j : Bool) :
      departures D R w i j s = 0 := by
    have e : departures D R w i true s + departures D R w i false s ≤ 0 :=
      ((hv w).2 s h i).trans (ha w.1 i s h ht).le
    cases j <;> omega
  intro w
  have he : R (w,false) true true b = R (w,true) true true b := by
    exact cannotDistinguish D.Y D R ((threshold_iff _ _ _).mp hR)
      (w,false) (w,true) b hp.le rfl (fun s h ht i =>
        ⟨rfl,fun j => (hz _ s h ht i j).trans (hz _ s h ht i j).symm⟩) true true
  rw [he]
  simp only [advance, and_self, if_true, min_self]
  by_contra! hge
  have bad := hz (w,true) b hp.le le_rfl true true
  simp [departures,D,extend,hge] at bad

theorem cannotRepairAE [IsProbabilityMeasure P] (hp : 0 < b)
    (ha : ∀ w i s, 0 ≤ s → s ≤ b → d.A w i s = 0)
    (hs : ∀ w s, 0 ≤ s → s ≤ b → d.S w true true s = 0) :
    (thresholds (extend d b hp).Y (extend d b hp) (@advance Ω b) ∧
    (∀ᵐ w ∂liftLaw P, w ∈ validPaths (extend d b hp) (@advance Ω b))) ∧
    ¬∃ R, thresholds (extend d b hp).Y (extend d b hp) R ∧
      (∀ w, w ∈ validPaths (extend d b hp) R) ∧
      (∀ᵐ w ∂P, R (w,false) true true b = (@advance Ω b) (w,false) true true b) := by
  refine ⟨canAdvance P d b hp hs,?_⟩
  rintro ⟨R,hR,hv,eq⟩
  obtain ⟨w,he⟩ := eq.exists
  exact (noRestoration d b hp ha R hR hv w).ne he
#print axioms keepEvents
#print axioms canAdvance
#print axioms noRestoration
#print axioms cannotRepairAE
end
end Null505

namespace Ref25Switch
-- In the two-mode case L has higher drift and lower variance.
variable {Mode : Type} (lo hi : Mode)
def diffusion (z w : ℝ) := if w ≤ z then lo else hi
def submitted (z w : ℝ) := if w < z then lo else hi
def queueAtSample (scaled z : ℝ) := if scaled < z then lo else hi

theorem boundary (b : Mode → ℝ) (hb : b hi < b lo)
    (z : ℝ) (hz : 0 < z) :
    (∀ w : ℝ, 0 ≤ w → (diffusion lo hi z w ≠ submitted lo hi z w ↔ w = z)) ∧
    queueAtSample lo hi z z = submitted lo hi z z := by
  have ne : lo ≠ hi := fun e => hb.ne (congrArg b e.symm)
  constructor
  · intro w _
    rcases lt_trichotomy w z with h|h|h
    · simp [diffusion,submitted,h,h.le,h.ne]
    · subst w; simp [diffusion,submitted,ne]
    · simp [diffusion,submitted,h.not_le,h.not_lt,h.ne']
  · rfl

-- Even a different numerical threshold cannot implement a closed lower interval
-- on the entire nonnegative real workload domain with an open lower interval.
theorem cannotShift (b : Mode → ℝ) (hb : b hi < b lo)
    (z : ℝ) (hz : 0 < z) (t : ℝ) :
    ∃ w : ℝ, 0 ≤ w ∧ diffusion lo hi z w ≠ submitted lo hi t w := by
  have ne : lo ≠ hi := fun e => hb.ne (congrArg b e.symm)
  by_cases h : t ≤ z
  · exact ⟨z,hz.le,by simp [diffusion,submitted,not_lt.mpr h,ne]⟩
  · have h1 : z < (z+t)/2 := by linarith
    have h2 : (z+t)/2 < t := by linarith
    exact ⟨_,(hz.trans h1).le,by simp [diffusion,submitted,h1.not_le,h2,Ne.symm ne]⟩
#print axioms boundary
#print axioms cannotShift
end Ref25Switch
