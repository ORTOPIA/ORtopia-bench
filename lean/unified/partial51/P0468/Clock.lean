import Conditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open MeasureTheory Filter
open LearningQueues.JointInput
open scoped BigOperators ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Joint468
variable {Ω : Type} [MeasurableSpace Ω] (x : Process q468_data Ω)

abbrev Mark := LearningQueues.I q468_network

def mass (t : ℝ) (k : ℕ) := Real.exp (-t) * t ^ k / (k.factorial : ℝ)

/-- No additional hypothesis on the mean count. It follows from the
    single-window distribution already demanded by Process. -/
theorem countMass (i : Mark) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    (x.law.map (x.count i t)) {k} = ENNReal.ofReal (mass t k) := by
  let a : Window q468_network := ⟨i,0,t,k,le_rfl,ht⟩
  have h := x.increments 1 (fun _ => a)
    (fun j l hjl => False.elim (hjl (Subsingleton.elim _ _)))
  rw [Measure.map_apply (x.countMeas i t) (measurableSet_singleton _)]
  rw [← show ENNReal.ofReal (∏ _ : Fin 1, poissonMass q468_data a) =
      ENNReal.ofReal (mass t k) by simp [poissonMass,q468_data,a,mass],← h]
  apply measure_congr
  filter_upwards [x.paths] with w hw
  change (x.count i t w = k) = (∀ _ : Fin 1, x.count i t w - x.count i 0 w = k)
  simp [(hw i).1]

theorem massRec (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    ENNReal.ofReal ((k+1:ℕ):ℝ) * ENNReal.ofReal (mass t (k+1)) =
    ENNReal.ofReal t * ENNReal.ofReal (mass t k) := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ht]
  congr 1
  unfold mass
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hn : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hn,hf]
  ring

theorem arrivalMoment (i : Mark) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun w => (x.count i t w : ℝ)) x.law ∧
      (∫ w, (x.count i t w : ℝ) ∂x.law) = t := by
  letI := x.probability
  let μ := x.law.map (x.count i t)
  have hm : (∑' n : ℕ, μ {n}) = 1 := by
    have hu : μ Set.univ = 1 := by
      dsimp only [μ]
      rw [Measure.map_apply (x.countMeas i t) MeasurableSet.univ]
      simp
    have hh := lintegral_countable' (μ:=μ) (fun _ => (1:ℝ≥0∞))
    simpa [hu] using hh.symm
  have hi : (∫⁻ w, ENNReal.ofReal (x.count i t w : ℝ) ∂x.law) = ENNReal.ofReal t := by
    rw [← lintegral_map (f:=fun k : ℕ => ENNReal.ofReal (k:ℝ))
      (measurable_from_top) (x.countMeas i t)]
    rw [lintegral_countable',tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_zero,ENNReal.ofReal_zero,zero_mul,zero_add]
    calc
      _ = ∑' n : ℕ, ENNReal.ofReal t * μ {n} := by
        apply tsum_congr
        intro n
        dsimp only [μ]
        rw [countMass x i t ht,countMass x i t ht]
        exact massRec t ht n
      _ = _ := by rw [ENNReal.tsum_mul_left,hm,mul_one]
  have hm' : AEStronglyMeasurable (fun w => (x.count i t w : ℝ)) x.law :=
    ((show Measurable (fun n : ℕ => (n:ℝ)) from measurable_from_top).comp (x.countMeas i t)).aestronglyMeasurable
  have hn : 0 ≤ᶠ[ae x.law] (fun w => (x.count i t w : ℝ)) :=
    eventually_of_forall fun w => Nat.cast_nonneg _
  refine ⟨⟨hm',(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩,?_⟩
  · rw [hi]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn hm',hi,ENNReal.toReal_ofReal ht]

def emptyEvent (t : ℝ) : Set Ω := {w | ∀ i, x.count i t w = 0}

theorem emptyProb (t : ℝ) (ht : 0 ≤ t) :
    x.law (emptyEvent x t) = ENNReal.ofReal (Real.exp (-(2*t))) := by
  let a : Fin 2 → Window q468_network := fun i => ⟨i,0,t,0,le_rfl,ht⟩
  have h := x.increments 2 a (fun i j hij => Or.inl hij)
  have he : (∏ i : Fin 2, poissonMass q468_data (a i)) = Real.exp (-(2*t)) := by
    simp only [Fin.prod_univ_two,poissonMass,q468_data,a]
    norm_num
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he,← h]
  apply measure_congr
  filter_upwards [x.paths] with w hw
  apply propext
  change (∀ i, x.count i t w = 0) ↔ ∀ i, x.count i t w - x.count i 0 w = 0
  exact forall_congr' fun i => by rw [(hw i).1, Nat.sub_zero]

/-- Pick the latest arrival from the finite set of arrivals up to t. -/
theorem latest (t : ℝ) (ht : 0 ≤ t) :
    (q468_last x (0:Fin 2) t ∪ q468_last x (1:Fin 2) t : Set Ω) =ᶠ[ae x.law] (emptyEvent x t)ᶜ := by
  filter_upwards [x.paths] with w hw
  apply propext
  have existsMark : (w ∈ q468_last x (0:Fin 2) t ∪ q468_last x (1:Fin 2) t) ↔
      ∃ i, w ∈ q468_last x i t := by
    constructor
    · rintro (h|h)
      · exact ⟨(0:Fin 2),h⟩
      · exact ⟨(1:Fin 2),h⟩
    · rintro ⟨i,h⟩
      change Fin 2 at i
      fin_cases i
      · exact Or.inl h
      · exact Or.inr h
  change w ∈ (q468_last x (0:Fin 2) t ∪ q468_last x (1:Fin 2) t) ↔ _
  rw [existsMark]
  have path (i : Mark) (k : ℕ) : k < x.count i t w ↔ x.arrival i k w ≤ t :=
    (hw i).2.2.2 t ht k
  change _ ↔ ¬ (∀ i, x.count i t w = 0)
  constructor
  · rintro ⟨i,n,he,_⟩ h
    have hk := (path i n).mpr he
    rw [h i] at hk
    exact Nat.not_lt_zero _ hk
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    let S := Finset.univ.filter (fun i : Mark => 0 < x.count i t w)
    have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hi⟩⟩
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image S
      (fun l => x.arrival l (x.count l t w - 1) w) hS
    have hj0 := (Finset.mem_filter.mp hj).2
    refine ⟨j,x.count j t w - 1,(path _ _).mp (by omega),?_⟩
    intro a n
    by_cases ha : x.arrival a n w ≤ t
    · have hn := (path a n).mpr ha
      have hh : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      have hs : StrictMono (fun m => x.arrival a m w) :=
        strictMono_nat_of_lt_succ (fun m => ((hw a).2.1 m).2)
      exact Or.inl ((hs.monotone (show n ≤ x.count a t w - 1 by omega)).trans (hm _ hh))
    · exact Or.inr (lt_of_not_ge ha)

/-- The reduced stochastic hypotheses concern paths and label symmetry.
    No moment and no numerical last-mark mass are assumed. -/
structure Marked (x : Process q468_data Ω) : Prop where
  nextEvent : ∀ᵐ w ∂x.law, ∀ i n,
    IsLeast {s : ℝ | x.arrival i n w < s ∧ ∃ j k, x.arrival j k w = s}
      (x.arrival i n w + x.duration i n w)
  distinct : ∀ᵐ w ∂x.law, ∀ n m, x.arrival (0:Fin 2) n w ≠ x.arrival (1:Fin 2) m w
  symmetry : ∀ t : ℝ, 0 ≤ t → x.law (q468_last x (0:Fin 2) t) = x.law (q468_last x (1:Fin 2) t)

theorem clock (h : Marked x) : Q468Clock x := by
  letI := x.probability
  refine ⟨h.nextEvent,arrivalMoment x,?_⟩
  intro i t ht
  have hd : AEDisjoint x.law (q468_last x (0:Fin 2) t) (q468_last x (1:Fin 2) t) := by
    change x.law (q468_last x (0:Fin 2) t ∩ q468_last x (1:Fin 2) t) = 0
    have hneg : ∀ᵐ w ∂x.law, w ∉ q468_last x (0:Fin 2) t ∩ q468_last x (1:Fin 2) t := by
      filter_upwards [h.distinct] with w hw
      rintro ⟨⟨n,hn,hn'⟩,m,hm,hm'⟩
      exact hw n m (le_antisymm ((hm' _ n).resolve_right (not_lt.mpr hn))
        ((hn' _ m).resolve_right (not_lt.mpr hm)))
    rw [ae_iff] at hneg
    simpa using hneg
  have hm : MeasurableSet (emptyEvent x t) := by
    have e : emptyEvent x t = ⋂ j, {w | x.count j t w = 0} := by
      ext; simp [emptyEvent]
    rw [e]
    exact MeasurableSet.iInter fun j => (x.countMeas j t) (measurableSet_singleton _)
  have hu := measure_congr (latest x t ht)
  rw [measure_union₀ (q468_last_measurable _ _ _).nullMeasurableSet hd,
    measure_compl hm (measure_ne_top _ _),h.symmetry t ht] at hu
  have hh := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
    measure_univ,show (1:ℝ≥0∞).toReal = 1 by simp,emptyProb x t ht,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
  have he : (x.law (q468_last x (1:Fin 2) t)).toReal = q468_busy_mass t := by
    unfold q468_busy_mass
    linarith
  change Fin 2 at i
  fin_cases i
  · exact (congrArg ENNReal.toReal (h.symmetry t ht)).trans he
  · exact he

end Joint468
end
#print axioms Joint468.countMass
#print axioms Joint468.arrivalMoment
#print axioms Joint468.emptyProb
#print axioms Joint468.latest
#print axioms Joint468.clock
