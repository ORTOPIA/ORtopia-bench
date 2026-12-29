import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Continuity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter
open WorkloadDiffusionScopes
open MeasureTheory

-- The submitted variance identity at time one contradicts positive diffusion variance.
theorem submitted_infeasible (p : WholeReference.Parameter)
    (d : WholeReference.Input p)
    (hd : (WholeReference.model p).accepts d)
    (x : (submitted p).Raw d) :
    ¬ (submitted p).feasible d x := by
  intro hx
  have hc : 0 < p.classes := hd.1.1
  have hp : ∀ i : Fin p.classes,
      0 ≤ d.lead i ∧ 0 < d.service i ∧ 0 ≤ d.variation i ∧
      0 ≤ d.expedite i ∧ 0 < d.unrestricted i ∧ 0 < d.fullCapacity i :=
    hd.1.2.2.1
  let _ : Nonempty (Fin p.classes) := ⟨⟨0, hc⟩⟩
  have hm : 0 < ∑ i : Fin p.classes, d.unrestricted i := by
    exact Finset.sum_pos
      (fun i _ => (hp i).2.2.2.2.1) Finset.univ_nonempty
  have hv : 0 < ∑ i : Fin p.classes,
      (((∑ j : Fin p.classes, d.unrestricted j) / d.service i) ^ 2 *
        (d.fullCapacity i / (∑ j : Fin p.classes, d.unrestricted j))) *
        (1 + d.variation i) := by
    refine Finset.sum_pos ?_ Finset.univ_nonempty
    intro i _
    exact mul_pos
      (mul_pos (pow_pos (div_pos hm (hp i).2.1) 2)
        (div_pos (hp i).2.2.2.2.2 hm))
      (add_pos_of_pos_of_nonneg one_pos (hp i).2.2.1)
  unfold submitted at hx
  simp only [and_assoc] at hx
  have hz : (0 : ℝ) = (∑ i : Fin p.classes,
      (((∑ j : Fin p.classes, d.unrestricted j) / d.service i) ^ 2 *
        (d.fullCapacity i / (∑ j : Fin p.classes, d.unrestricted j))) *
        (1 + d.variation i)) * 1 :=
    hx.2.2.2.2.1 1 zero_le_one
  rw [mul_one] at hz
  exact (ne_of_gt hv) hz.symm

private theorem submitted_unreachable (p : WholeReference.Parameter)
    (d : WholeReference.Input p)
    (hd : (WholeReference.model p).accepts d)
    (q : WholeReference.Plan p) (v : WholeReference.Value p) :
    ¬ PlanGraph.Reachable (submitted p) d q v := by
  rintro ⟨x, hx, _, _⟩
  exact submitted_infeasible p d hd x hx

private theorem equivalence_iff_reference_empty (p : WholeReference.Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) ↔
      ∀ d, (WholeReference.model p).accepts d →
        ∀ x : (WholeReference.model p).Raw d,
          ¬ (WholeReference.model p).feasible d x := by
  constructor
  · intro he d hd x hx
    exact submitted_unreachable p d hd
      ((WholeReference.model p).observe d x)
      ((WholeReference.model p).value d x)
      ((he.2 d hd _ _).mp ⟨x, hx, rfl, rfl⟩)
  · intro h
    refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
    · intro d hd x hx
      exact False.elim (h d hd x hx)
    · intro d hd x hx
      exact False.elim (submitted_infeasible p d hd x hx)

theorem refutation_iff_reference_run :
    (¬ (∀ p : _root_.WholeReference.Parameter,
      _root_.PlanGraph.Equivalent
        (_root_.WholeReference.model p) (_root_.submitted p))) ↔
    ∃ (p : WholeReference.Parameter) (d : WholeReference.Input p)
      (x : (WholeReference.model p).Raw d),
      (WholeReference.model p).accepts d ∧
      (WholeReference.model p).feasible d x := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro p
    apply (equivalence_iff_reference_empty p).mpr
    intro d hd x hx
    exact hn ⟨p, d, x, hd, hx⟩
  · rintro ⟨p, d, x, hd, hx⟩ h
    exact (equivalence_iff_reference_empty p).mp (h p) d hd x hx

#print axioms refutation_iff_reference_run
#print axioms submitted_infeasible

namespace WorkloadWitness

private abbrev V := Fin 1 → ℝ

private def box : Set V :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 2}

private def linearDemand (x : V) : V :=
  fun i => 2 - x i

private def nominal : V :=
  fun _ => 1

private def rev (x : V) : ℝ :=
  ∑ i : Fin 1, x i * linearDemand x i

private def total : ℝ :=
  ∑ i : Fin 1, nominal i

private def center : V :=
  fun i => nominal i / total

private def bump (x : V) (i : Fin 1) (t : ℝ) : V :=
  fun j => x j + if j = i then t else 0

private def scaled (x : V) : ℝ :=
  rev (fun i => total * x i) / total

private def second (i j : Fin 1) (s : ℝ) : ℝ :=
  deriv (fun t => scaled (bump (bump center i s) j t)) 0

private def curvature (i j : Fin 1) : ℝ :=
  -1 / 2 * deriv (second i j) 0

private theorem total_eq : total = 1 := by
  simp only [total, Fin.sum_univ_one, nominal]

private theorem rev_eq (x : V) :
    rev x = x 0 * (2 - x 0) := by
  simp only [rev, Fin.sum_univ_one, linearDemand]

private theorem rev_square (x : V) :
    rev x = 1 - (x 0 - 1) ^ 2 := by
  rw [rev_eq]
  ring

private theorem demand_involution (x : V) :
    linearDemand (linearDemand x) = x := by
  funext i
  change (2 : ℝ) - (2 - x i) = x i
  ring

private theorem demand_box {x : V} (hx : x ∈ box) :
    linearDemand x ∈ box := by
  intro i
  change 0 ≤ 2 - x i ∧ 2 - x i ≤ 2
  constructor
  · exact sub_nonneg.mpr (hx i).2
  · exact sub_le_self _ (hx i).1

private theorem image_box (x : V) :
    x ∈ linearDemand '' box ↔ x ∈ box := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact demand_box hy
  · intro hx
    exact ⟨linearDemand x, demand_box hx, demand_involution x⟩

private theorem nominal_mem : nominal ∈ linearDemand '' box := by
  apply (image_box nominal).mpr
  intro i
  change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2
  norm_num

private theorem nominal_optimal (x : V) :
    rev x ≤ rev nominal := by
  rw [rev_square, rev_square]
  change 1 - (x 0 - 1) ^ 2 ≤ 1 - ((1 : ℝ) - 1) ^ 2
  nlinarith [sq_nonneg (x 0 - 1)]

private theorem revenue_smooth :
    ContDiffOn ℝ 2 rev (linearDemand '' box) := by
  have he : ContDiff ℝ 2 (fun x : V => x 0) := by
    exact (contDiff_pi.mp
      (show ContDiff ℝ 2 (fun x : V => x) from contDiff_id)) 0
  have hr : rev = fun x : V => x 0 * (2 - x 0) :=
    funext rev_eq
  rw [hr]
  exact (he.mul (contDiff_const.sub he)).contDiffOn

private theorem mixing (x : V) (hx : x ∈ linearDemand '' box)
    (y : V) (hy : y ∈ linearDemand '' box)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (fun i => a * x i + (1 - a) * y i) ∈ linearDemand '' box ∧
    (x ≠ y → 0 < a → a < 1 →
      a * rev x + (1 - a) * rev y <
        rev (fun i => a * x i + (1 - a) * y i)) := by
  have hxb := (image_box x).mp hx
  have hyb := (image_box y).mp hy
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  constructor
  · apply (image_box _).mpr
    intro i
    change 0 ≤ a * x i + (1 - a) * y i ∧
      a * x i + (1 - a) * y i ≤ 2
    constructor
    · exact add_nonneg (mul_nonneg ha.1 (hxb i).1)
        (mul_nonneg hb (hyb i).1)
    · calc
        a * x i + (1 - a) * y i ≤ a * 2 + (1 - a) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hxb i).2 ha.1)
            (mul_le_mul_of_nonneg_left (hyb i).2 hb)
        _ = 2 := by ring
  · intro hne hpos hlt
    have hxy : x 0 ≠ y 0 := by
      intro h
      apply hne
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact h
    have hsq : 0 < (x 0 - y 0) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hgap :
        rev (fun i => a * x i + (1 - a) * y i) -
          (a * rev x + (1 - a) * rev y) =
          a * (1 - a) * (x 0 - y 0) ^ 2 := by
      simp only [rev_eq]
      ring
    apply sub_pos.mp
    rw [hgap]
    exact mul_pos (mul_pos hpos (sub_pos.mpr hlt)) hsq

private theorem own_price (v : V) (hv : v ∈ box) (i : Fin 1) :
    let own := {z : ℝ | Function.update v i z ∈ box}
    StrictAntiOn (fun z => linearDemand (Function.update v i z) i) own ∧
      ∃ nullPrice ∈ closure own,
        Filter.Tendsto (fun z => linearDemand (Function.update v i z) i)
          (nhdsWithin nullPrice own) (nhds 0) := by
  let own := {z : ℝ | Function.update v i z ∈ box}
  have hfun :
      (fun z => linearDemand (Function.update v i z) i) =
        (fun z : ℝ => 2 - z) := by
    funext z
    simp only [linearDemand, Function.update_self]
  have htwo : (2 : ℝ) ∈ own := by
    intro j
    have hj : j = i := Subsingleton.elim _ _
    subst j
    simp only [Function.update_self]
    norm_num
  change StrictAntiOn (fun z => linearDemand (Function.update v i z) i) own ∧
    ∃ nullPrice ∈ closure own,
      Filter.Tendsto (fun z => linearDemand (Function.update v i z) i)
        (nhdsWithin nullPrice own) (nhds 0)
  rw [hfun]
  constructor
  · intro a _ b _ hab
    exact sub_lt_sub_left hab 2
  · refine ⟨2, subset_closure htwo, ?_⟩
    have hc : Continuous (fun z : ℝ => 2 - z) :=
      continuous_const.sub continuous_id
    have ht : Filter.Tendsto (fun z : ℝ => 2 - z)
        (nhdsWithin 2 own) (nhds ((2 : ℝ) - 2)) :=
      hc.continuousAt.continuousWithinAt
    simpa only [sub_self] using ht

private theorem derivative_product (a : ℝ) :
    HasDerivAt
      (fun t : ℝ => (1 + a + t) * (2 - (1 + a + t)))
      (-2 * a) 0 := by
  have h : HasDerivAt (fun t : ℝ => 1 + a + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (1 + a)
  have hg : HasDerivAt (fun t : ℝ => 2 - (1 + a + t)) (-1) 0 := by
    exact HasDerivAt.const_sub 2 h
  convert h.mul hg using 1
  ring

private theorem first_derivative (i : Fin 1) :
    HasDerivAt (fun t => scaled (bump center i t)) 0 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have he :
      (fun t => scaled (bump center 0 t)) =
        (fun t : ℝ => (1 + t) * (2 - (1 + t))) := by
    funext t
    simp only [scaled, rev_eq, total_eq, center, nominal, bump,
      ite_true, div_one, one_mul]
  rw [he]
  simpa only [add_zero, mul_zero] using derivative_product 0

private theorem second_eq (i j : Fin 1) :
    second i j = fun s : ℝ => -2 * s := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  funext s
  have he :
      (fun t => scaled (bump (bump center 0 s) 0 t)) =
        (fun t : ℝ => (1 + s + t) * (2 - (1 + s + t))) := by
    funext t
    simp only [scaled, rev_eq, total_eq, center, nominal, bump,
      ite_true, div_one, one_mul]
  unfold second
  rw [he]
  exact (derivative_product s).deriv

private theorem second_derivative (i j : Fin 1) :
    HasDerivAt (second i j) (-2) 0 := by
  rw [second_eq]
  simpa only [mul_one, id_eq] using!
    (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)

private theorem curvature_eq (i j : Fin 1) :
    curvature i j = 1 := by
  unfold curvature
  rw [(second_derivative i j).deriv]
  norm_num

private abbrev oneClass (Ω : Type) [m : MeasurableSpace Ω] :
    WorkloadDiffusionScopes.Parameter :=
  ⟨1, Ω, m⟩

private def instanceData {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ) :
    WorkloadDiffusionScopes.Input (oneClass Ω) where
  prices := box
  demand := linearDemand
  inverse := linearDemand
  good := fun _ => 0
  lead := nominal
  service := nominal
  variation := fun _ => 0
  expedite := fun _ => 0
  unrestricted := nominal
  fullCapacity := nominal
  inverseA := fun _ _ => 1
  limit := 0
  law := μ
  noise := B

def standardDriver {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ t : ℝ, 0 ≤ t → Measurable (fun w => B w t)) ∧
  (∀ᵐ w ∂μ, B w 0 = 0 ∧ ContinuousOn (B w) (Set.Ici 0)) ∧
  ∀ n : ℕ, ∀ t : Fin (n + 1) → ℝ, 0 ≤ t 0 → Monotone t →
    ∀ a : Fin n → ℝ,
      let x := fun w => ∑ k : Fin n,
        a k * (B w (t k.succ) - B w (t k.castSucc))
      let v := ∑ k : Fin n, (a k) ^ 2 * (t k.succ - t k.castSucc)
      (∫ w, Real.cos (x w) ∂μ) = Real.exp (-(1 : ℝ) * v / 2) ∧
      (∫ w, Real.sin (x w) ∂μ) = 0

private theorem instance_accepted {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ)
    (hB : standardDriver μ B) :
    (WholeReference.model (oneClass Ω)).accepts (instanceData μ B) := by
  refine ⟨?_, hB⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.zero_lt_succ 0
  · exact le_rfl
  · intro i
    change (0 : ℝ) ≤ 1 ∧ 0 < (1 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 0 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)
    exact ⟨zero_le_one, one_pos, le_rfl, le_rfl, one_pos, one_pos⟩
  · intro i j hij
    exact le_rfl
  · change ContDiffOn ℝ 1 (fun x : V => (fun _ => (2 : ℝ)) - x) box
    exact (contDiff_const.sub contDiff_id).contDiffOn
  · exact revenue_smooth
  · change ∀ i : Fin 1, BddAbove ((fun v : V => linearDemand v i) '' box)
    intro i
    refine ⟨2, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    exact (demand_box hv i).2
  · change BddAbove (rev '' (linearDemand '' box))
    refine ⟨rev nominal, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact nominal_optimal x
  · change BddBelow (rev '' (linearDemand '' box))
    refine ⟨0, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have h := (image_box x).mp hx
    rw [rev_eq]
    exact mul_nonneg (h 0).1 (sub_nonneg.mpr (h 0).2)
  · intro v hv i j hij hlt
    exact False.elim ((lt_irrefl (1 : ℝ)) hlt)
  · exact own_price
  · intro v hv
    exact demand_involution v
  · change ∀ x ∈ linearDemand '' box,
      (∀ i, 0 ≤ x i) ∧ linearDemand (linearDemand x) = x
    intro x hx
    exact ⟨fun i => ((image_box x).mp hx i).1, demand_involution x⟩
  · exact mixing
  · exact nominal_mem
  · intro x hx
    exact nominal_optimal x
  · exact nominal_mem
  · change (∑ i : Fin 1, nominal i / nominal i) = 1
    simp only [Fin.sum_univ_one, nominal, div_one]
  · intro x hx hcap
    exact nominal_optimal x
  · exact first_derivative
  · change ∀ i j : Fin 1,
      DifferentiableAt ℝ (second i j) 0 ∧
      (∑ k : Fin 1, curvature i k * 1) = (if i = j then 1 else 0) ∧
      (∑ k : Fin 1, 1 * curvature k j) = (if i = j then 1 else 0)
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    refine ⟨(second_derivative i j).differentiableAt, ?_, ?_⟩
    · simp only [Fin.sum_univ_one, curvature_eq, mul_one, ite_eq_left hij]
    · simp only [Fin.sum_univ_one, curvature_eq, one_mul, ite_eq_left hij]
  · change 0 < (1 : ℝ) /
      (∑ _i : Fin 1, (total / 1) *
        (∑ _j : Fin 1, (1 : ℝ) * (total / 1)))
    simp only [Fin.sum_univ_one, total_eq, div_one, one_mul]
    exact one_pos

private def zeroDriftRun {Ω : Type} [MeasurableSpace Ω]
    (W L U : Ω → ℝ → ℝ) :
    WorkloadDiffusionScopes.Run (oneClass Ω) where
  policy := ⟨fun _ => 0⟩
  work := W
  lower := L
  upper := U

private def adaptedTo {Ω : Type}
    (B X : Ω → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    @Measurable Ω ℝ
      (MeasurableSpace.comap
        (fun w (s : ℝ) => B w (min t (max 0 s))) inferInstance)
      inferInstance (fun w => X w t)

private def reflected {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B W L U : Ω → ℝ → ℝ) : Prop :=
  adaptedTo B W ∧ adaptedTo B L ∧ adaptedTo B U ∧
  Measurable (fun z : Ω × ℝ => W z.1 (max 0 z.2)) ∧
  ∀ᵐ w ∂μ,
    W w 0 = 0 ∧ L w 0 = 0 ∧ U w 0 = 0 ∧
    ContinuousOn (W w) (Set.Ici 0) ∧
    ContinuousOn (L w) (Set.Ici 0) ∧
    ContinuousOn (U w) (Set.Ici 0) ∧
    MonotoneOn (L w) (Set.Ici 0) ∧
    MonotoneOn (U w) (Set.Ici 0) ∧
    (∀ t, 0 ≤ t →
      0 ≤ W w t ∧ W w t ≤ 1 ∧
      W w t = B w t + L w t - U w t) ∧
    ∀ a b, 0 ≤ a → a ≤ b →
      ((∀ s ∈ Set.Icc a b, 0 < W w s) → L w a = L w b) ∧
      ((∀ s ∈ Set.Icc a b, W w s < 1) → U w a = U w b)

private def unitCapacity : ℝ :=
  ∑ i : Fin 1,
    (total / nominal i) * (nominal i / total) *
      nominal i * Real.sqrt total

private def unitVariance : ℝ :=
  ∑ i : Fin 1,
    (1 + (0 : ℝ)) * (total / nominal i) ^ 2 *
      (nominal i / total)

private theorem capacity_eq : unitCapacity = 1 := by
  simp only [unitCapacity, Fin.sum_univ_one, total_eq, nominal,
    div_one, one_mul, Real.sqrt_one]

private theorem variance_eq : unitVariance = 1 := by
  simp only [unitVariance, Fin.sum_univ_one, total_eq, nominal,
    div_one, add_zero, one_pow, one_mul]

private theorem instance_feasible {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B W L U : Ω → ℝ → ℝ)
    (hr : reflected μ B W L U) :
    (WholeReference.model (oneClass Ω)).feasible
      (instanceData μ B) (zeroDriftRun W L U) := by
  rcases hr with ⟨ha, hl, hu, hm, hp⟩
  refine ⟨measurable_const, ?_, ha, hl, hu, hm, ?_⟩
  · intro v hv
    change -(0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0
    exact ⟨neg_zero.le, le_rfl⟩
  · apply Filter.Eventually.mono hp
    intro w hw
    rcases hw with ⟨hw0, hl0, hu0, hcw, hcl, hcu, hml, hmu, he, hb⟩
    refine ⟨hw0, hl0, hu0, hcw, hcl, hcu, hml, hmu, ?_, ?_⟩
    · intro t ht
      obtain ⟨h0, h1, hEq⟩ := he t ht
      change 0 ≤ W w t ∧ W w t ≤ unitCapacity ∧
        W w t =
          -(∫ _s in Set.Ioc (0 : ℝ) t, (0 : ℝ)
            ∂StieltjesFunction.id.measure) +
          Real.sqrt unitVariance * B w t + L w t - U w t
      rw [capacity_eq, variance_eq, Real.sqrt_one, one_mul,
        integral_zero, neg_zero, zero_add]
      exact ⟨h0, h1, hEq⟩
    · intro a b ha0 hab
      change ((∀ s ∈ Set.Icc a b, 0 < W w s) → L w a = L w b) ∧
        ((∀ s ∈ Set.Icc a b, W w s < unitCapacity) → U w a = U w b)
      rw [capacity_eq]
      exact hb a b ha0 hab

theorem refutation_of_reflected_driver
    {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B W L U : Ω → ℝ → ℝ)
    (hB : standardDriver μ B)
    (hr : reflected μ B W L U) :
    ¬ (∀ p : _root_.WholeReference.Parameter,
      _root_.PlanGraph.Equivalent
        (_root_.WholeReference.model p) (_root_.submitted p)) := by
  apply refutation_iff_reference_run.mpr
  exact ⟨oneClass Ω, instanceData μ B, zeroDriftRun W L U,
    instance_accepted μ B hB, instance_feasible μ B W L U hr⟩

#print axioms refutation_of_reflected_driver

private def peak (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  max 0 (sSup (f '' Set.Icc 0 (max 0 t)))

private theorem peak_attained {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    ∃ s ∈ Set.Icc 0 (max 0 t),
      peak f t = max 0 (f s) ∧
      ∀ r ∈ Set.Icc 0 (max 0 t), f r ≤ f s := by
  obtain ⟨s, hs, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (le_max_left (0 : ℝ) t))
      hf.continuousOn
  have hg : IsGreatest (f '' Set.Icc 0 (max 0 t)) (f s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact hmax hr
  refine ⟨s, hs, ?_, fun r hr => hmax hr⟩
  unfold peak
  rw [hg.csSup_eq]

private theorem peak_nonneg (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ peak f t :=
  le_max_left _ _

private theorem le_peak {f : ℝ → ℝ} (hf : Continuous f)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ max 0 t) :
    f s ≤ peak f t := by
  obtain ⟨r, hr, he, hm⟩ := peak_attained hf t
  rw [he]
  exact le_trans (hm s ⟨hs, hst⟩) (le_max_right _ _)

private theorem peak_le {f : ℝ → ℝ} (hf : Continuous f)
    {t y : ℝ} (hy : 0 ≤ y)
    (h : ∀ s ∈ Set.Icc 0 (max 0 t), f s ≤ y) :
    peak f t ≤ y := by
  obtain ⟨s, hs, he, _⟩ := peak_attained hf t
  rw [he]
  exact max_le hy (h s hs)

private theorem peak_monotone {f : ℝ → ℝ} (hf : Continuous f) :
    Monotone (peak f) := by
  intro a b hab
  apply peak_le hf (peak_nonneg f b)
  intro s hs
  exact le_peak hf hs.1 (le_trans hs.2 (max_le_max le_rfl hab))

private theorem peak_congr {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ)
    (h : ∀ s ∈ Set.Icc 0 (max 0 t), f s = g s) :
    peak f t = peak g t := by
  apply le_antisymm
  · apply peak_le hf (peak_nonneg g t)
    intro s hs
    rw [h s hs]
    exact le_peak hg hs.1 hs.2
  · apply peak_le hg (peak_nonneg f t)
    intro s hs
    rw [← h s hs]
    exact le_peak hf hs.1 hs.2

private theorem rational_neighborhood {A : Set ℝ} {x : ℝ}
    (ho : IsOpen A) (hx : x ∈ A) :
    ∃ l u : ℚ,
      x ∈ Set.Ioo (l : ℝ) (u : ℝ) ∧
      Set.Ioo (l : ℝ) (u : ℝ) ⊆ A := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨l, hl, hlx⟩ :=
    exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨u, hxu, hu⟩ :=
    exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨l, u, ⟨hlx, hxu⟩, ?_⟩
  intro z hz
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2]

private theorem peak_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (peak f) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨s, hs, he, _⟩ := peak_attained hf a
    have hc : Continuous (fun t : ℝ =>
        max 0 (f (min s (max 0 t)))) :=
      continuous_const.max
        (hf.comp (continuous_const.min (continuous_const.max continuous_id)))
    have hy' : y < max 0 (f (min s (max 0 a))) := by
      rw [min_eq_left hs.2, ← he]
      exact hy
    have hn :
        {t : ℝ | y < max 0 (f (min s (max 0 t)))} ∈ 𝓝 a :=
      (isOpen_lt continuous_const hc).mem_nhds hy'
    filter_upwards [hn] with t ht
    exact lt_of_lt_of_le ht (max_le (peak_nonneg f t)
      (le_peak hf (le_min hs.1 (le_max_left _ _)) (min_le_right _ _)))
  · intro y hy
    have hf0 : f (max 0 a) < y :=
      lt_of_le_of_lt (le_peak hf (le_max_left _ _) le_rfl) hy
    have ho : IsOpen {r : ℝ | f r < y} :=
      isOpen_lt hf continuous_const
    obtain ⟨l, u, hau, hsub⟩ := rational_neighborhood ho hf0
    have hn : {t : ℝ | max 0 t < (u : ℝ)} ∈ 𝓝 a :=
      (isOpen_lt (continuous_const.max continuous_id)
        continuous_const).mem_nhds hau.2
    filter_upwards [hn] with t ht
    obtain ⟨s, hs, he, _⟩ := peak_attained hf t
    rw [he]
    apply max_lt (lt_of_le_of_lt (peak_nonneg f a) hy)
    by_cases hsa : s ≤ max 0 a
    · exact lt_of_le_of_lt (le_peak hf hs.1 hsa) hy
    · exact hsub ⟨lt_trans hau.1 (lt_of_not_ge hsa),
        lt_of_le_of_lt hs.2 ht⟩

private theorem peak_measurable {Ω : Type} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (t : ℝ)
    (hc : ∀ w, Continuous (F w))
    (hm : ∀ s ∈ Set.Icc 0 (max 0 t), Measurable (fun w => F w s)) :
    Measurable (fun w => peak (F w) t) := by
  let c : ℝ → ℝ := fun r => min (max 0 r) (max 0 t)
  have hcc : Continuous c :=
    (continuous_const.max continuous_id).min continuous_const
  have hcr : ∀ r, c r ∈ Set.Icc 0 (max 0 t) := by
    intro r
    exact ⟨le_min (le_max_left _ _) (le_max_left _ _), min_le_right _ _⟩
  apply measurable_of_Ioi
  intro y
  have he :
      (fun w => peak (F w) t) ⁻¹' Set.Ioi y =
        ⋃ q : ℚ, {w | y < max 0 (F w (c q))} := by
    ext w
    constructor
    · intro hy
      change y < peak (F w) t at hy
      obtain ⟨s, hs, he, _⟩ := peak_attained (hc w) t
      have hcs : c s = s := by
        dsimp only [c]
        rw [max_eq_right hs.1, min_eq_left hs.2]
      have ho : IsOpen {r : ℝ | y < max 0 (F w (c r))} :=
        isOpen_lt continuous_const
          (continuous_const.max ((hc w).comp hcc))
      have hmem : s ∈ {r : ℝ | y < max 0 (F w (c r))} := by
        change y < max 0 (F w (c s))
        rw [hcs, ← he]
        exact hy
      obtain ⟨l, u, hsu, hsub⟩ := rational_neighborhood ho hmem
      obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (lt_trans hsu.1 hsu.2)
      exact Set.mem_iUnion.mpr ⟨q, hsub ⟨hql, hqu⟩⟩
    · intro hw
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hw
      change y < max 0 (F w (c q)) at hq
      change y < peak (F w) t
      exact lt_of_lt_of_le hq (max_le (peak_nonneg _ _)
        (le_peak (hc w) (hcr q).1 (hcr q).2))
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const
      (measurable_const.max (hm (c q) (hcr q)))

private def gap (f : ℝ → ℝ) : Bool → ℝ → ℝ
  | true => f
  | false => fun t => 1 - f t

private theorem gap_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (b : Bool) : Continuous (gap f b) := by
  cases b
  · exact continuous_const.sub hf
  · exact hf

private def stage (f : ℝ → ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, _ => fun _ => 0
  | n + 1, b => peak (fun s => stage f n (!b) s - gap f b s)

private theorem stage_zero (f : ℝ → ℝ) (b : Bool) (t : ℝ) :
    stage f 0 b t = 0 := rfl

private theorem stage_succ (f : ℝ → ℝ) (n : ℕ) (b : Bool) :
    stage f (n + 1) b =
      peak (fun s => stage f n (!b) s - gap f b s) := rfl

private theorem stage_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (n : ℕ) (b : Bool) : Continuous (stage f n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    rw [stage_succ]
    exact peak_continuous ((ih (!b)).sub (gap_continuous hf b))

private theorem stage_nonneg (f : ℝ → ℝ) (n : ℕ) (b : Bool) (t : ℝ) :
    0 ≤ stage f n b t := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [stage_succ]
    exact peak_nonneg _ _

private theorem stage_time_mono {f : ℝ → ℝ} (hf : Continuous f)
    (n : ℕ) (b : Bool) : Monotone (stage f n b) := by
  cases n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n =>
    rw [stage_succ]
    exact peak_monotone
      ((stage_continuous hf n (!b)).sub (gap_continuous hf b))

private theorem stage_increasing {f : ℝ → ℝ} (hf : Continuous f)
    (n : ℕ) (b : Bool) (t : ℝ) :
    stage f n b t ≤ stage f (n + 1) b t := by
  induction n generalizing b t with
  | zero => exact stage_nonneg f 1 b t
  | succ n ih =>
    rw [stage_succ f n b, stage_succ f (n + 1) b]
    apply peak_le
      ((stage_continuous hf n (!b)).sub (gap_continuous hf b))
      (peak_nonneg _ _)
    intro s hs
    exact le_trans (sub_le_sub_right (ih (!b) s) _)
      (le_peak
        ((stage_continuous hf (n + 1) (!b)).sub (gap_continuous hf b))
        hs.1 hs.2)

private theorem stage_at_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : f 0 = 0) (n : ℕ) (b : Bool) :
    stage f n b 0 = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [stage_succ]
    apply le_antisymm
    · apply peak_le
        ((stage_continuous hf n (!b)).sub (gap_continuous hf b)) le_rfl
      intro s hs
      have hs0 : s = 0 := le_antisymm
        (by simpa only [max_self] using hs.2) hs.1
      subst s
      change stage f n (!b) 0 - gap f b 0 ≤ 0
      rw [ih]
      cases b <;> norm_num [gap, h0]
    · exact peak_nonneg _ _

private theorem stage_back {f : ℝ → ℝ} (hf : Continuous f)
    (n : ℕ) (b : Bool) (t : ℝ) (ht : 0 ≤ t)
    (h : stage f (n + 1) b t < stage f (n + 2) b t) :
    ∃ s ∈ Set.Icc 0 t,
      stage f (n + 2) b t = stage f (n + 1) (!b) s - gap f b s ∧
      stage f n (!b) s < stage f (n + 1) (!b) s := by
  have hc := (stage_continuous hf (n + 1) (!b)).sub
    (gap_continuous hf b)
  obtain ⟨s, hs, he, _⟩ := peak_attained hc t
  have he' : stage f (n + 2) b t =
      max 0 (stage f (n + 1) (!b) s - gap f b s) := he
  have hpos := lt_of_le_of_lt (stage_nonneg f (n + 1) b t) h
  have hright : 0 < stage f (n + 1) (!b) s - gap f b s := by
    rw [he'] at hpos
    exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
  rw [max_eq_right hright.le] at he'
  have hprev :
      stage f n (!b) s - gap f b s ≤ stage f (n + 1) b t := by
    rw [stage_succ]
    exact le_peak
      ((stage_continuous hf n (!b)).sub (gap_continuous hf b))
      hs.1 hs.2
  rw [max_eq_right ht] at hs
  refine ⟨s, hs, he', ?_⟩
  linarith only [h, he', hprev]

private theorem stage_stabilizes {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ b : Bool, ∀ t ∈ Set.Icc 0 T,
        stage f n b t = stage f N b t := by
  have hu : UniformContinuousOn f (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hosc⟩ :=
    Metric.uniformContinuousOn_iff.mp hu 1 one_pos
  have hstable : ∀ k : ℕ, ∀ b : Bool, ∀ t ∈ Set.Icc 0 T,
      t ≤ (k : ℝ) * δ →
      stage f (2 * k) b t = stage f (2 * k + 1) b t := by
    intro k
    induction k with
    | zero =>
      intro b t ht hbound
      have ht0 : t = 0 := by
        simp only [Nat.cast_zero, zero_mul] at hbound
        exact le_antisymm hbound ht.1
      subst t
      rw [stage_at_zero hf h0, stage_at_zero hf h0]
    | succ k ih =>
      intro b t ht hbound
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      apply le_antisymm (stage_increasing hf (2 * k + 2) b t)
      apply le_of_not_gt
      intro hlt
      obtain ⟨s, hs, hes, hls⟩ :=
        stage_back hf (2 * k + 1) b t ht.1 hlt
      obtain ⟨r, hr, her, hlr⟩ :=
        stage_back hf (2 * k) (!b) s hs.1 hls
      simp only [Bool.not_not] at her hlr
      have hrt : r ≤ t := le_trans hr.2 hs.2
      have hrT : r ∈ Set.Icc 0 T :=
        ⟨hr.1, le_trans hrt ht.2⟩
      have hsT : s ∈ Set.Icc 0 T :=
        ⟨hs.1, le_trans hs.2 ht.2⟩
      have hprev :
          stage f (2 * k + 1) b r ≤ stage f (2 * k + 2) b t :=
        le_trans (stage_time_mono hf (2 * k + 1) b hrt)
          (stage_increasing hf (2 * k + 1) b t)
      have hsep : δ ≤ s - r := by
        apply le_of_not_gt
        intro hsmall
        have hd : dist s r < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
          exact hsmall
        have hdist : dist (f s) (f r) < 1 := hosc s hsT r hrT hd
        rw [Real.dist_eq, abs_lt] at hdist
        have hgap : 0 ≤ gap f (!b) r + gap f b s := by
          cases b
          · change 0 ≤ f r + (1 - f s)
            linarith [hdist.2]
          · change 0 ≤ (1 - f r) + f s
            linarith [hdist.1]
        linarith only [hprev, hgap, hes, her, hlt]
      have hrbound : r ≤ (k : ℝ) * δ := by
        rw [Nat.cast_succ, add_mul, one_mul] at hbound
        linarith [hs.2]
      exact (ne_of_lt hlr) (ih b r hrT hrbound)
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  let N := 2 * k
  have hfix : ∀ b : Bool, ∀ t ∈ Set.Icc 0 T,
      stage f (N + 1) b t = stage f N b t := by
    intro b t ht
    exact (hstable k b t ht
      (le_trans ht.2 ((div_lt_iff₀ hδ).mp hk).le)).symm
  have hiter : ∀ m : ℕ, ∀ b : Bool, ∀ t ∈ Set.Icc 0 T,
      stage f (N + m) b t = stage f N b t := by
    intro m
    induction m with
    | zero =>
      intro b t ht
      rfl
    | succ m ih =>
      intro b t ht
      rw [Nat.add_succ, stage_succ]
      calc
        peak (fun s => stage f (N + m) (!b) s - gap f b s) t =
            peak (fun s => stage f N (!b) s - gap f b s) t := by
          apply peak_congr
            ((stage_continuous hf (N + m) (!b)).sub (gap_continuous hf b))
            ((stage_continuous hf N (!b)).sub (gap_continuous hf b))
          intro s hs
          have hsT : s ∈ Set.Icc 0 T := by
            rw [max_eq_right ht.1] at hs
            exact ⟨hs.1, le_trans hs.2 ht.2⟩
          exact congrArg (fun u => u - gap f b s) (ih (!b) s hsT)
        _ = stage f N b t := hfix b t ht
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hiter m

private def regulator (f : ℝ → ℝ) (b : Bool) (t : ℝ) : ℝ :=
  sSup (Set.range (fun n : ℕ => stage f n b (max 0 t)))

private theorem regulator_eq_stage {f : ℝ → ℝ} (hf : Continuous f)
    (T : ℝ) (N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → ∀ b : Bool, ∀ t ∈ Set.Icc 0 T,
      stage f n b t = stage f N b t)
    (b : Bool) (t : ℝ) (ht : max 0 t ≤ T) :
    regulator f b t = stage f N b (max 0 t) := by
  have hmono : Monotone (fun n : ℕ => stage f n b (max 0 t)) :=
    monotone_nat_of_le_succ fun n =>
      stage_increasing hf n b (max 0 t)
  have hg : IsGreatest
      (Set.range (fun n : ℕ => stage f n b (max 0 t)))
      (stage f N b (max 0 t)) := by
    refine ⟨⟨N, rfl⟩, ?_⟩
    rintro y ⟨n, rfl⟩
    rcases le_total n N with hn | hn
    · exact hmono hn
    · exact (hN n hn b (max 0 t) ⟨le_max_left _ _, ht⟩).le
  exact hg.csSup_eq

private theorem regulator_continuous {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) (b : Bool) :
    Continuous (regulator f b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := max 0 t + 1
  have hT : 0 ≤ T := add_nonneg (le_max_left _ _) zero_le_one
  obtain ⟨N, hN⟩ := stage_stabilizes hf h0 T hT
  have hn : {s : ℝ | max 0 s < T} ∈ 𝓝 t := by
    apply (isOpen_lt (continuous_const.max continuous_id)
      continuous_const).mem_nhds
    exact lt_add_one (max 0 t)
  have he :
      (fun s => stage f N b (max 0 s)) =ᶠ[𝓝 t] regulator f b := by
    filter_upwards [hn] with s hs
    exact (regulator_eq_stage hf T N hN b s (le_of_lt hs)).symm
  exact ((stage_continuous hf N b).comp
    (continuous_const.max continuous_id)).continuousAt.congr he

private theorem regulator_at_zero {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) (b : Bool) :
    regulator f b 0 = 0 := by
  obtain ⟨N, hN⟩ := stage_stabilizes hf h0 0 le_rfl
  rw [regulator_eq_stage hf 0 N hN b 0 (max_le le_rfl le_rfl),
    max_self, stage_at_zero hf h0]

private theorem regulator_peak {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0)
    (b : Bool) (t : ℝ) (ht : 0 ≤ t) :
    regulator f b t =
      peak (fun s => regulator f (!b) s - gap f b s) t := by
  obtain ⟨N, hN⟩ := stage_stabilizes hf h0 t ht
  have he := regulator_eq_stage hf t N hN b t (max_le ht le_rfl)
  rw [max_eq_right ht] at he
  rw [he, ← hN (N + 1) (Nat.le_succ N) b t ⟨ht, le_rfl⟩,
    stage_succ]
  apply peak_congr
    ((stage_continuous hf N (!b)).sub (gap_continuous hf b))
    ((regulator_continuous hf h0 (!b)).sub (gap_continuous hf b))
  intro s hs
  rw [max_eq_right ht] at hs
  have he' := regulator_eq_stage hf t N hN (!b) s
    (max_le ht hs.2)
  rw [max_eq_right hs.1] at he'
  exact congrArg (fun u => u - gap f b s) he'.symm

private theorem regulator_mono {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) (b : Bool) :
    MonotoneOn (regulator f b) (Set.Ici 0) := by
  intro a ha t ht hat
  rw [regulator_peak hf h0 b a ha, regulator_peak hf h0 b t ht]
  exact peak_monotone
    ((regulator_continuous hf h0 (!b)).sub (gap_continuous hf b)) hat

private theorem regulator_bound {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0)
    (b : Bool) (t : ℝ) (ht : 0 ≤ t) :
    regulator f (!b) t - gap f b t ≤ regulator f b t := by
  rw [regulator_peak hf h0 b t ht]
  exact le_peak
    ((regulator_continuous hf h0 (!b)).sub (gap_continuous hf b))
    ht (le_max_right _ _)

private theorem regulator_flat {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0)
    (b : Bool) (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t)
    (hgap : ∀ s ∈ Set.Icc a t,
      regulator f (!b) s - gap f b s < regulator f b s) :
    regulator f b a = regulator f b t := by
  have ht := le_trans ha hat
  have hm := regulator_mono hf h0 b
  have hle : regulator f b a ≤ regulator f b t := hm ha ht hat
  apply le_antisymm hle
  apply le_of_not_gt
  intro hlt
  have hc := (regulator_continuous hf h0 (!b)).sub
    (gap_continuous hf b)
  obtain ⟨s, hs, he, _⟩ := peak_attained hc t
  rw [max_eq_right ht] at hs
  have he' : regulator f b t =
      max 0 (regulator f (!b) s - gap f b s) :=
    (regulator_peak hf h0 b t ht).trans he
  have hna : 0 ≤ regulator f b a := by
    rw [regulator_peak hf h0 b a ha]
    exact peak_nonneg _ _
  have hp := lt_of_le_of_lt hna hlt
  have hr : 0 < regulator f (!b) s - gap f b s := by
    rw [he'] at hp
    exact (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
  rw [max_eq_right hr.le] at he'
  by_cases hsa : s ≤ a
  · have hsa' := regulator_bound hf h0 b s hs.1
    have hma := hm hs.1 ha hsa
    linarith only [hlt, he', hsa', hma]
  · have hag := hgap s ⟨(lt_of_not_ge hsa).le, hs.2⟩
    have hmt := hm hs.1 ht hs.2
    linarith only [he', hag, hmt]

private theorem stage_measurable {Ω : Type} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (hc : ∀ w, Continuous (F w))
    (n : ℕ) (b : Bool) (t : ℝ) (ht : 0 ≤ t)
    (hm : ∀ s ∈ Set.Icc 0 t, Measurable (fun w => F w s)) :
    Measurable (fun w => stage (F w) n b t) := by
  induction n generalizing b t with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [stage_succ]
    apply peak_measurable
      (fun w s => stage (F w) n (!b) s - gap (F w) b s) t
    · intro w
      exact (stage_continuous (hc w) n (!b)).sub
        (gap_continuous (hc w) b)
    · intro s hs
      rw [max_eq_right ht] at hs
      have hleft : Measurable (fun w => stage (F w) n (!b) s) := by
        apply ih (!b) s hs.1
        intro r hr
        exact hm r ⟨hr.1, le_trans hr.2 hs.2⟩
      have hright : Measurable (fun w => gap (F w) b s) := by
        cases b
        · exact measurable_const.sub (hm s hs)
        · exact hm s hs
      exact hleft.sub hright

private theorem regulator_measurable {Ω : Type} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ)
    (hc : ∀ w, Continuous (F w)) (h0 : ∀ w, F w 0 = 0)
    (b : Bool) (t : ℝ) (ht : 0 ≤ t)
    (hm : ∀ s ∈ Set.Icc 0 t, Measurable (fun w => F w s)) :
    Measurable (fun w => regulator (F w) b t) := by
  apply measurable_of_Ioi
  intro y
  have he :
      (fun w => regulator (F w) b t) ⁻¹' Set.Ioi y =
        ⋃ n : ℕ, {w | y < stage (F w) n b t} := by
    ext w
    obtain ⟨N, hN⟩ := stage_stabilizes (hc w) (h0 w) t ht
    have heq := regulator_eq_stage (hc w) t N hN b t
      (max_le ht le_rfl)
    rw [max_eq_right ht] at heq
    constructor
    · intro hw
      change y < regulator (F w) b t at hw
      rw [heq] at hw
      exact Set.mem_iUnion.mpr ⟨N, hw⟩
    · intro hw
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
      change y < stage (F w) n b t at hn
      change y < regulator (F w) b t
      rw [heq]
      rcases le_total n N with h | h
      · have hmono : Monotone (fun m : ℕ => stage (F w) m b t) :=
          monotone_nat_of_le_succ fun m =>
            stage_increasing (hc w) m b t
        exact lt_of_lt_of_le hn (hmono h)
      · rw [hN n h b t ⟨ht, le_rfl⟩] at hn
        exact hn
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const
      (stage_measurable F hc n b t ht hm)

private theorem joint_measurable {Ω : Type} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (hc : ∀ w, Continuous (F w))
    (hm : ∀ s, Measurable (fun w => F w s)) :
    Measurable (fun z : Ω × ℝ => F z.1 z.2) := by
  apply measurable_of_Ioi
  intro y
  let E : ℚ → ℚ → {q : ℚ // y < (q : ℝ)} → Set (Ω × ℝ) :=
    fun l u b =>
      (Prod.snd ⁻¹' Set.Ioo (l : ℝ) (u : ℝ)) ∩
        ⋂ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (l : ℝ) (u : ℝ)},
          {z | (b.val : ℝ) ≤ F z.1 q.val}
  have hE : ∀ l u b, MeasurableSet (E l u b) := by
    intro l u b
    apply MeasurableSet.inter (measurableSet_Ioo.preimage measurable_snd)
    exact MeasurableSet.iInter fun q =>
      measurableSet_le measurable_const ((hm q.val).comp measurable_fst)
  have he : (fun z : Ω × ℝ => F z.1 z.2) ⁻¹' Set.Ioi y =
      ⋃ l : ℚ, ⋃ u : ℚ, ⋃ b : {q : ℚ // y < (q : ℝ)}, E l u b := by
    ext z
    constructor
    · intro hz
      change y < F z.1 z.2 at hz
      obtain ⟨b, hyb, hb⟩ := exists_rat_btwn hz
      have ho : IsOpen {s : ℝ | (b : ℝ) < F z.1 s} :=
        isOpen_lt continuous_const (hc z.1)
      obtain ⟨l, u, hlu, hsub⟩ := rational_neighborhood ho hb
      refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr
        ⟨u, Set.mem_iUnion.mpr ⟨⟨b, hyb⟩, ?_⟩⟩⟩
      refine ⟨hlu, Set.mem_iInter.mpr ?_⟩
      intro q
      have hlt : (b : ℝ) < F z.1 q.val := hsub q.property
      exact hlt.le
    · intro hz
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hl
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hu
      change y < F z.1 z.2
      apply lt_of_lt_of_le b.property
      apply le_of_not_gt
      intro hlt
      have ho : IsOpen
          (Set.Ioo (l : ℝ) (u : ℝ) ∩ {s : ℝ | F z.1 s < (b.val : ℝ)}) :=
        isOpen_Ioo.inter (isOpen_lt (hc z.1) continuous_const)
      have hmem : z.2 ∈
          Set.Ioo (l : ℝ) (u : ℝ) ∩ {s : ℝ | F z.1 s < (b.val : ℝ)} :=
        ⟨hb.1, hlt⟩
      obtain ⟨l', u', hlu, hsub⟩ := rational_neighborhood ho hmem
      obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (lt_trans hlu.1 hlu.2)
      have hq := hsub ⟨hql, hqu⟩
      have hbound : (b.val : ℝ) ≤ F z.1 q :=
        Set.mem_iInter.mp hb.2 ⟨q, hq.1⟩
      exact (not_lt_of_ge hbound) hq.2
  rw [he]
  exact MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun u =>
      MeasurableSet.iUnion fun b => hE l u b

private theorem adapted_regulator {Ω : Type}
    (B : Ω → ℝ → ℝ) (hc : ∀ w, Continuous (B w))
    (h0 : ∀ w, B w 0 = 0) (b : Bool) :
    adaptedTo B (fun w => regulator (B w) b) := by
  intro t ht
  let H : Ω → ℝ → ℝ := fun w s => B w (min t (max 0 s))
  let _ : MeasurableSpace Ω := MeasurableSpace.comap H inferInstance
  have hH : Measurable H := by
    intro A hA
    exact ⟨A, hA, rfl⟩
  apply regulator_measurable B hc h0 b t ht
  intro s hs
  have h := (measurable_pi_apply s).comp hH
  simpa only [Function.comp_def, H, max_eq_right hs.1,
    min_eq_right hs.2] using h

private theorem adapted_coordinate {Ω : Type} (B : Ω → ℝ → ℝ) :
    adaptedTo B B := by
  intro t ht
  let H : Ω → ℝ → ℝ := fun w s => B w (min t (max 0 s))
  let _ : MeasurableSpace Ω := MeasurableSpace.comap H inferInstance
  have hH : Measurable H := by
    intro A hA
    exact ⟨A, hA, rfl⟩
  have h := (measurable_pi_apply t).comp hH
  simpa only [Function.comp_def, H, max_eq_right ht, min_self] using h

private theorem reflected_exists {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ)
    (hc : ∀ w, Continuous (B w))
    (h0 : ∀ w, B w 0 = 0)
    (hm : ∀ s : ℝ, 0 ≤ s → Measurable (fun w => B w s)) :
    ∃ W L U : Ω → ℝ → ℝ, reflected μ B W L U := by
  let L : Ω → ℝ → ℝ := fun w => regulator (B w) true
  let U : Ω → ℝ → ℝ := fun w => regulator (B w) false
  let W : Ω → ℝ → ℝ := fun w t => B w t + L w t - U w t
  have hL : adaptedTo B L := adapted_regulator B hc h0 true
  have hU : adaptedTo B U := adapted_regulator B hc h0 false
  have hW : adaptedTo B W := by
    intro t ht
    exact ((adapted_coordinate B t ht).add (hL t ht)).sub (hU t ht)
  have hcL : ∀ w, Continuous (L w) :=
    fun w => regulator_continuous (hc w) (h0 w) true
  have hcU : ∀ w, Continuous (U w) :=
    fun w => regulator_continuous (hc w) (h0 w) false
  have hcW : ∀ w, Continuous (W w) :=
    fun w => ((hc w).add (hcL w)).sub (hcU w)
  have hmL : ∀ t, 0 ≤ t → Measurable (fun w => L w t) := by
    intro t ht
    exact regulator_measurable B hc h0 true t ht
      (fun s hs => hm s hs.1)
  have hmU : ∀ t, 0 ≤ t → Measurable (fun w => U w t) := by
    intro t ht
    exact regulator_measurable B hc h0 false t ht
      (fun s hs => hm s hs.1)
  have hmW : ∀ t, 0 ≤ t → Measurable (fun w => W w t) := by
    intro t ht
    exact ((hm t ht).add (hmL t ht)).sub (hmU t ht)
  have hj : Measurable (fun z : Ω × ℝ => W z.1 (max 0 z.2)) := by
    apply joint_measurable (fun w t => W w (max 0 t))
    · intro w
      exact (hcW w).comp (continuous_const.max continuous_id)
    · intro s
      exact hmW (max 0 s) (le_max_left _ _)
  refine ⟨W, L, U, hW, hL, hU, hj, ?_⟩
  apply Filter.Eventually.of_forall
  intro w
  have hl0 : L w 0 = 0 := regulator_at_zero (hc w) (h0 w) true
  have hu0 : U w 0 = 0 := regulator_at_zero (hc w) (h0 w) false
  have hw0 : W w 0 = 0 := by
    change B w 0 + L w 0 - U w 0 = 0
    rw [h0 w, hl0, hu0, add_zero, sub_zero]
  refine ⟨hw0, hl0, hu0, (hcW w).continuousOn,
    (hcL w).continuousOn, (hcU w).continuousOn,
    regulator_mono (hc w) (h0 w) true,
    regulator_mono (hc w) (h0 w) false, ?_, ?_⟩
  · intro t ht
    have hl : U w t - B w t ≤ L w t :=
      regulator_bound (hc w) (h0 w) true t ht
    have hu : L w t - (1 - B w t) ≤ U w t :=
      regulator_bound (hc w) (h0 w) false t ht
    change 0 ≤ B w t + L w t - U w t ∧
      B w t + L w t - U w t ≤ 1 ∧
      B w t + L w t - U w t = B w t + L w t - U w t
    exact ⟨by linarith, by linarith, rfl⟩
  · intro a t ha hat
    constructor
    · intro hpos
      apply regulator_flat (hc w) (h0 w) true a t ha hat
      intro s hs
      have h := hpos s hs
      change 0 < B w s + L w s - U w s at h
      change U w s - B w s < L w s
      linarith
    · intro hlt
      apply regulator_flat (hc w) (h0 w) false a t ha hat
      intro s hs
      have h := hlt s hs
      change B w s + L w s - U w s < 1 at h
      change L w s - (1 - B w s) < U w s
      linarith

private theorem continuous_modification {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ) (hB : standardDriver μ B) :
    ∃ C : Ω → ℝ → ℝ,
      standardDriver μ C ∧
      (∀ w, Continuous (C w)) ∧
      (∀ w, C w 0 = 0) := by
  classical
  let A := {w | ¬ (B w 0 = 0 ∧ ContinuousOn (B w) (Set.Ici 0))}
  let Z := toMeasurable μ A
  have hA : μ A = 0 := ae_iff.mp hB.2.2.1
  have hZ : μ Z = 0 :=
    (measure_toMeasurable (μ := μ) A).trans hA
  have hmZ : MeasurableSet Z := measurableSet_toMeasurable μ A
  have hae : ∀ᵐ w ∂μ, w ∉ Z := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hZ
  have hgood : ∀ w, w ∉ Z →
      B w 0 = 0 ∧ ContinuousOn (B w) (Set.Ici 0) := by
    intro w hw
    by_contra h
    exact hw (subset_toMeasurable μ A h)
  let C : Ω → ℝ → ℝ :=
    fun w t => if w ∈ Z then 0 else B w (max 0 t)
  have hc : ∀ w, Continuous (C w) := by
    intro w
    by_cases hw : w ∈ Z
    · have he : C w = fun _ => 0 := by
        funext t
        exact ite_eq_left hw
      rw [he]
      exact continuous_const
    · have he : C w = fun t => B w (max 0 t) := by
        funext t
        exact ite_eq_right hw
      rw [he]
      have hmax : Continuous (fun t : ℝ => max 0 t) :=
        continuous_const.max continuous_id
      exact (hgood w hw).2.comp_continuous hmax (fun t => (show 0 ≤ max (0:ℝ) t from le_max_left _ _))
  have hzero : ∀ w, C w 0 = 0 := by
    intro w
    by_cases hw : w ∈ Z
    · exact ite_eq_left hw
    · simp only [C, ite_eq_right hw, max_self, (hgood w hw).1]
  have hm : ∀ t : ℝ, 0 ≤ t → Measurable (fun w => C w t) := by
    intro t ht
    exact Measurable.ite hmZ measurable_const
      (hB.2.1 (max 0 t) (le_max_left _ _))
  refine ⟨C, ?_, hc, hzero⟩
  refine ⟨hB.1, hm,
    Filter.Eventually.of_forall
      (fun w => ⟨hzero w, (hc w).continuousOn⟩), ?_⟩
  intro n t ht hmono a
  have hchar := hB.2.2.2 n t ht hmono a
  have hnonneg : ∀ i, 0 ≤ t i :=
    fun i => le_trans ht (hmono (Fin.zero_le i))
  have he : ∀ᵐ w ∂μ,
      (∑ k : Fin n, a k * (C w (t k.succ) - C w (t k.castSucc))) =
      (∑ k : Fin n, a k * (B w (t k.succ) - B w (t k.castSucc))) := by
    filter_upwards [hae] with w hw
    apply Finset.sum_congr rfl
    intro k hk
    simp only [C, ite_eq_right hw, max_eq_right (hnonneg k.succ),
      max_eq_right (hnonneg k.castSucc)]
  constructor
  · refine Eq.trans ?_ hchar.1
    apply integral_congr_ae
    filter_upwards [he] with w hw
    exact congrArg Real.cos hw
  · refine Eq.trans ?_ hchar.2
    apply integral_congr_ae
    filter_upwards [he] with w hw
    exact congrArg Real.sin hw

theorem refutation_of_standard_driver
    {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ)
    (hB : standardDriver μ B) :
    ¬ (∀ p : _root_.WholeReference.Parameter,
      _root_.PlanGraph.Equivalent
        (_root_.WholeReference.model p) (_root_.submitted p)) := by
  obtain ⟨C, hC, hc, h0⟩ := continuous_modification μ B hB
  obtain ⟨W, L, U, hr⟩ := reflected_exists μ C hc h0 hC.2.1
  exact refutation_of_reflected_driver μ C W L U hC hr

end WorkloadWitness

theorem refutation_iff_standard_driver :
    (¬ (∀ p : _root_.WholeReference.Parameter,
      _root_.PlanGraph.Equivalent
        (_root_.WholeReference.model p) (_root_.submitted p))) ↔
    ∃ (p : WholeReference.Parameter)
      (μ : Measure p.Sample) (B : WorkloadDiffusionScopes.Process p),
      WorkloadWitness.standardDriver μ B := by
  constructor
  · intro h
    obtain ⟨p, d, x, hd, hx⟩ := refutation_iff_reference_run.mp h
    exact ⟨p, d.law, d.noise, hd.2⟩
  · rintro ⟨p, μ, B, hB⟩
    exact WorkloadWitness.refutation_of_standard_driver μ B hB

#print axioms refutation_iff_standard_driver

end

