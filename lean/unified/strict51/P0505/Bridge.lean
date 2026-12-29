import Bound
import Fragment
import Mathlib.MeasureTheory.Function.Floor

open Workload505 MeasureTheory Filter
open scoped ENNReal BigOperators Topology Classical

noncomputable section
namespace Strict505

/-- Interleave the binary digits of one uniform draw, with one arrival
    stream per class and one potential service stream per pair. -/
def frame (x : ℝ) (k : ℕ) : ℕ := ⌊(2 : ℝ)^k * x⌋₊

def stream (x : ℝ) (k : ℕ) : ℕ := frame x (k+1) % 2

def six (x : ℝ) : Paths505 :=
  (fun i n => stream x (6*n+i.val),
   fun i j n => stream x (6*n+2+2*i.val+j.val))

def U : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure U where
  measure_univ := by simp [U, Real.volume_Ico]

theorem streamMeas (n : ℕ) : Measurable (fun x => stream x n) := by
  have h : Measurable (fun x : ℝ => frame x (n+1)) :=
    (measurable_const.mul measurable_id').nat_floor
  exact (measurable_of_countable (fun m : ℕ => m % 2)).comp h

theorem sixMeas : Measurable six := by
  apply Measurable.prod_mk
  · exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun n => streamMeas _))
  · exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
      measurable_pi_lambda _ (fun n => streamMeas _)))

def law : Measure Paths505 := Measure.map six U

instance : IsProbabilityMeasure law where
  measure_univ := by rw [law, Measure.map_apply sixMeas MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- f42, projected onto a chosen policy, with the shared processes of
    f25–f31 and shared integral operators. Family index n has scale n+1. -/
def rawCost {q : FiniteReference.Parameter} (d : FiniteReference.Input q)
    (π : FiniteReference.Plan q) : ℝ :=
  d.expect fun ω => d.integral fun t =>
    Real.exp (-(d.discount * t)) * ∑ i : Fin q.nClass,
      d.holding i * (((d.arrivals i ω t -
        ∑ j : Fin q.nServer, d.potential i j ω (π.allocation i j ω t) : ℤ) : ℝ) /
        Real.sqrt d.scale)

theorem cost_eq {q : FiniteReference.Parameter} (f : Family q) (n : ℕ)
    (π : FiniteReference.Plan q) : rawCost (f.queue n) π = scaledCost f n π := by
  simp only [rawCost, scaledCost, FiniteReference.model, neg_mul, mul_div_assoc]

/-- Remaining private variables, selected policies, and private real costs. -/
structure Lift (p : WholeReference.Parameter) (X : Type) where
  other : X
  π : ℕ → FiniteReference.Plan p.queue
  J : ℕ → ℝ
  V : ℝ

abbrev Contract (p : WholeReference.Parameter) (X D : Type) :=
  SourceKernel.Contract (WholeReference.Input p) (Lift p X)
    (WholeReference.Plan p) (WholeReference.Value p) D

variable {p : WholeReference.Parameter} {X D : Type}

/-- The residual contract retains all other conjuncts, including the rest
    of f42, all domain obligations and the objective. On the policy branch,
    the indicated components of f42 and f60 have their non-optional meanings. -/
def mapped (k : Contract p X D) : Contract p X D := { k with
  observe := fun i x => match i.request with
    | .asymptotic _ => ⟨.policies x.π⟩
    | _ => k.observe i x
  definitionHolds := fun i x j a =>
    k.definitionHolds i x j a ∧
      (j = 41 → ∀ f : Family p.queue, i = ⟨.asymptotic f⟩ →
        ∀ n, x.J n = rawCost (f.queue n) (x.π n))
  holds := fun i x j a =>
    k.holds i x j a ∧
      (j = 59 → ∀ f : Family p.queue, i = ⟨.asymptotic f⟩ →
        0 ≤ x.V ∧ Tendsto x.J atTop (𝓝 x.V))
}

def candidate (k : Contract p X D) := SourceKernel.source (mapped k) namedSheet

theorem row42 : (41, SourceKernel.Role.definition, c41) ∈ indexedSheet.rows :=
  List.get_mem indexedSheet.rows 41 (by decide)

theorem row60 : (59, SourceKernel.Role.constraint, c59) ∈ indexedSheet.rows :=
  List.get_mem indexedSheet.rows 59 (by decide)

theorem derived (k : Contract p X D) : fragment4260505 p (candidate k) := by
  unfold candidate
  rw [← SourceKernel.equivalentModel, checkedSlots]
  intro f x hx
  have h42 := (hx.2.1 _ row42 rfl).2 rfl f rfl
  have h60 := (hx.2.2 _ row60 rfl).2 rfl f rfl
  refine ⟨x.π, x.J, x.V, rfl, ?_, h60⟩
  intro n
  exact (h42 n).trans (cost_eq f n _)

end Strict505

theorem asymptoticResult :
    ∀ (o : Workload505.StochasticOps) (r : Workload505.PolicyRules Queue505)
      (w : Workload505.Basis) {X D : Type}
      (k : Strict505.Contract (parameter505 o r w) X D),
    ¬ PlanGraph.Strict.AllFeasible
      (WholeReference.model (parameter505 o r w)) (Strict505.candidate k) := by
  intro o r w X D k
  exact PlanGraph.Strict.refuted_iff.mpr
    ((verified Strict505.law o r w).2 _ (Strict505.derived k))
#print axioms asymptoticResult
end
open Workload505 MeasureTheory Filter
open scoped ENNReal BigOperators Topology Classical

noncomputable section
namespace Strict505

/-- Every dyadic cell of a given resolution has precisely the uniform mass. -/
theorem cell (k m : ℕ) (hm : m < 2^k) :
    U {x | frame x k = m} = ENNReal.ofReal (1 / (2:ℝ)^k) := by
  have hpos : (0:ℝ) < 2 ^ k := by positivity
  have hm' : (m : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hm
  have hmeas : Measurable (fun x => frame x k) :=
    (measurable_const.mul measurable_id').nat_floor
  have hset : {x | frame x k = m} ∩ Set.Ico (0:ℝ) 1 =
      Set.Ico ((m:ℝ) / 2^k) (((m:ℝ)+1) / 2^k) := by
    ext x
    change (⌊(2 : ℝ)^k * x⌋₊ = m ∧ 0 ≤ x ∧ x < 1) ↔
      (m:ℝ) / 2^k ≤ x ∧ x < ((m:ℝ)+1) / 2^k
    rw [div_le_iff hpos, lt_div_iff hpos, mul_comm x]
    constructor
    · rintro ⟨h, hx, _⟩
      exact (Nat.floor_eq_iff (mul_nonneg hpos.le hx)).mp h
    · rintro ⟨h, h'⟩
      have hx : 0 ≤ x := nonneg_of_mul_nonneg_right
        (le_trans (Nat.cast_nonneg _) h) hpos
      exact ⟨(Nat.floor_eq_iff (mul_nonneg hpos.le hx)).mpr ⟨h, h'⟩, hx,
        (mul_lt_mul_left hpos).mp (by rw [mul_one]; exact h'.trans_le hm')⟩
  have hp : MeasurableSet {x | frame x k = m} := hmeas (measurableSet_singleton m)
  rw [U, Measure.restrict_apply hp, hset, Real.volume_Ico]
  rw [← sub_div, add_sub_cancel_left]

def code (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b k + 2 * code b k

theorem step (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    frame x (k+1) / 2 = frame x k := by
  have a : 0 ≤ (2:ℝ)^k * x := by positivity
  have b : 0 ≤ (2:ℝ)^(k+1) * x := by positivity
  have hd := (Nat.floor_eq_iff a (n := frame x k)).mp rfl
  have he := (Nat.floor_eq_iff b (n := frame x (k+1))).mp rfl
  rw [pow_succ] at he
  have hl : 2 * frame x k < frame x (k+1) + 1 := by
    have e : 2 * (frame x k : ℝ) < frame x (k+1) + 1 := by linarith
    exact_mod_cast e
  have hu : frame x (k+1) < 2 * (frame x k + 1) := by
    have e : (frame x (k+1) : ℝ) < 2 * (frame x k + 1) := by linarith
    exact_mod_cast e
  omega

theorem prefix_bits (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) (k : ℕ) :
    code (stream x) k = frame x k := by
  induction k with
  | zero =>
    rw [code, frame, pow_zero, one_mul]
    exact ((Nat.floor_eq_iff hx.1).mpr (by simpa using hx)).symm
  | succ k ih =>
    rw [code, ih, ← step x hx.1 k]
    exact Nat.mod_add_div _ _

def extract (ω : Paths505) (n : ℕ) : ℕ :=
  match n%6 with
  | 0 => ω.1 0 (n/6)
  | 1 => ω.1 1 (n/6)
  | 2 => ω.2 0 0 (n/6)
  | 3 => ω.2 0 1 (n/6)
  | 4 => ω.2 1 0 (n/6)
  | _ => ω.2 1 1 (n/6)

theorem extract_six (x : ℝ) : extract (six x) = stream x := by
  funext n
  unfold extract six
  have hlo := Nat.mod_lt n (show 0 < 6 by decide)
  have hdiv := Nat.mod_add_div n 6
  have hr : n%6 = 0 ∨ n%6 = 1 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 ∨ n%6 = 5 := by omega
  rcases hr with h|h|h|h|h|h <;> rw [h] <;> simp <;> congr 1 <;> omega
theorem extractMeas (n : ℕ) : Measurable (fun ω => extract ω n) := by
  unfold extract
  have ha (i : Fin 2) : Measurable (fun ω : Paths505 => ω.1 i (n/6)) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hs (i j : Fin 2) : Measurable (fun ω : Paths505 => ω.2 i j (n/6)) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp measurable_snd))
  split <;> first | apply ha | apply hs

theorem codeMeas (k : ℕ) : Measurable (fun ω => code (extract ω) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (extractMeas k).add (measurable_const.mul ih)

/-- The six interleaved streams have the exact uniform distribution
    on every finite prefix of the serialized binary stream. -/
theorem law_prefix (k m : ℕ) (hm : m < 2 ^ k) :
    law {ω | code (extract ω) k = m} = ENNReal.ofReal (1 / (2:ℝ)^k) := by
  have h : MeasurableSet {ω | code (extract ω) k = m} :=
    codeMeas k (measurableSet_singleton m)
  rw [law, Measure.map_apply sixMeas h, ← cell k m hm]
  apply measure_congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico
    (s := Set.Ico (0:ℝ) 1)] with x hx
  change (code (extract (six x)) k = m) = (frame x k = m)
  rw [extract_six, prefix_bits x hx]

theorem code_lt (b : ℕ → ℕ) (hb : ∀ n, b n < 2) (k : ℕ) : code b k < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [pow_succ, code]
    have := hb k
    omega

theorem code_index (a b : ℕ → ℕ) (ha : ∀ n, a n < 2) (hb : ∀ n, b n < 2)
    (k : ℕ) : code a k = code b k ↔ ∀ i < k, a i = b i := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code, code]
    have ha' := ha k
    have hb' := hb k
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
      · omega
      · exact ih.mp (by omega) i h'
    · intro h
      rw [h k (Nat.lt_succ_self k),
        ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- Every prescribed finite word has probability 2^(-k). -/
theorem fair (b : ℕ → ℕ) (hb : ∀ n, b n < 2) (k : ℕ) :
    law {ω | ∀ i < k, extract ω i = b i} = ENNReal.ofReal (1 / (2:ℝ)^k) := by
  rw [← law_prefix k (code b k) (code_lt b hb k)]
  apply measure_congr
  have bits : ∀ᵐ ω ∂law, ∀ n, extract ω n < 2 := by
    have h : MeasurableSet {ω | ¬ ∀ n, extract ω n < 2} := by
      apply MeasurableSet.compl
      change MeasurableSet {ω | ∀ n, extract ω n < 2}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter (fun n => (extractMeas n) measurableSet_Iio)
    have he : six ⁻¹' {ω | ¬ ∀ n, extract ω n < 2} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      apply hx
      intro n
      rw [extract_six]
      exact Nat.mod_lt _ (by decide : 0 < 2)
    rw [ae_iff, law, Measure.map_apply sixMeas h, he, measure_empty]
  filter_upwards [bits] with ω hω
  exact propext (code_index (extract ω) b hω hb k).symm

#print axioms fair

end Strict505
end

noncomputable section
set_option autoImplicit false
namespace Fixed505

/-- The fixed queue does not use external dispatch predicates, a diffusion
    basis, or an asymptotic limit. Use every supplied parameter unchanged. -/
def par (o : StochasticOps) (r : PolicyRules Queue505) (w : Basis) :
    WholeReference.Parameter := ⟨Queue505, o, r, w⟩

/-- Modify only the first arrival stream of scale 2 to deterministic
    inter-arrivals of length 1. Other streams and all operators are unchanged. -/
def datum : FiniteReference.Input Queue505 := { input505 Strict505.law 1 with
  arrivals := fun i ω t => if i = 0 then (⌊t⌋₊ : ℤ)
    else (input505 Strict505.law 1).arrivals i ω t
}

theorem accepted : (FiniteReference.model Queue505).accepts datum := by
  refine ⟨⟨Nat.succ_pos _, one_pos, rfl, rfl⟩, ?_⟩
  intro i
  refine ⟨one_pos, ?_⟩
  intro ω
  simp [datum, input505, countZero505]

theorem idle : (FiniteReference.model Queue505).feasible datum idle505 := by
  obtain ⟨a, b, c, _, _⟩ := (eligibleIdle505 Strict505.law 1).2
  refine ⟨a, b, c, ?_, ?_⟩
  · intro ω i
    constructor
    · simp [datum, idle505, input505, countZero505]
    · intro t _
      simp only [datum, idle505, input505, mul_zero, countZero505,
        Nat.cast_zero, Finset.sum_const_zero, sub_zero]
      split <;> exact Int.ofNat_nonneg _
  · intro t _ i k
    exact measurable_const

theorem attained (o : StochasticOps) (r : PolicyRules Queue505) (w : Basis) :
    ModelJudge.Attains (WholeReference.model (par o r w))
      ⟨.fixed datum⟩ ⟨.allocation idle505⟩
      (((FiniteReference.model Queue505).value datum idle505 : ℝ) : EReal) :=
  ⟨accepted, ⟨.allocation idle505⟩, idle, rfl, rfl⟩

/-- Projection of the primitive data onto one arrival stream. Ω can be a
    refinement of the reference sample space, path its arbitrary projection.
    The manuscript's first inter-arrival (label 1) has array index 0. -/
structure Primitive (Ω : Type) [MeasurableSpace Ω] where
  P : Measure Ω
  path : Ω → Paths505
  wait : Ω → ℕ → ℝ
  speed : ℝ
  count : Ω → ℝ → ℕ

variable {Ω : Type} [MeasurableSpace Ω]

def f03 (b : Primitive Ω) : Prop :=
  IsProbabilityMeasure b.P ∧ (∀ ω i, 0 < b.wait ω i) ∧
  (∫ ω, b.wait ω 0 ∂b.P) = 1 ∧ 0 < ∫ ω, (b.wait ω 0 - 1)^2 ∂b.P

def f04 (b : Primitive Ω) : Prop :=
  ∀ ω t, 0 ≤ t → IsGreatest {m : ℕ |
    (∑ i in Finset.range m, b.wait ω i) ≤ t} (b.count ω t)

def f09 (b : Primitive Ω) (a : FiniteReference.Input Queue505) : Prop :=
  ∀ ω t, 0 ≤ t → a.arrivals 0 (b.path ω) t = (b.count ω (b.speed * t) : ℤ)

/-- A deterministic first jump forces the first gap of the underlying
    unscaled renewal stream to be the fixed rate on every path. -/
theorem forced (b : Primitive Ω) (h₃ : f03 b) (h₄ : f04 b)
    (h₇ : 0 < b.speed) (h₉ : f09 b datum) (ω : Ω) :
    b.wait ω 0 = b.speed := by
  have ha (t : ℝ) (ht : 0 ≤ t) : b.count ω (b.speed * t) = ⌊t⌋₊ := by
    have he := h₉ ω t ht
    simp [datum] at he
    exact he.symm
  have hc : b.count ω b.speed = 1 := by simpa using ha 1 zero_le_one
  have hg := h₄ ω b.speed h₇.le
  rw [hc] at hg
  have h₁ : (∑ i in Finset.range 1, b.wait ω i) ≤ b.speed := hg.1
  apply le_antisymm (by simpa using h₁)
  by_contra! h
  have hw := h₃.2.1 ω 0
  have hd : 0 ≤ b.wait ω 0 / b.speed := div_nonneg hw.le h₇.le
  have he : b.count ω (b.wait ω 0) = 0 := by
    have hfloor := (Nat.floor_eq_iff hd (n := 0)).mpr (by
      simpa using And.intro hd ((div_lt_one h₇).mpr h))
    simpa [mul_div_cancel₀ _ h₇.ne', hfloor] using ha (b.wait ω 0 / b.speed) hd
  have gt := h₄ ω (b.wait ω 0) hw.le
  rw [he] at gt
  have hmem : 1 ∈ {m : ℕ | (∑ i in Finset.range m, b.wait ω i) ≤ b.wait ω 0} := by simp
  have hbad : 1 ≤ (0 : ℕ) := gt.2 hmem
  exact (by decide : ¬ 1 ≤ (0 : ℕ)) hbad

theorem impossible (b : Primitive Ω) (h₃ : f03 b) (h₄ : f04 b)
    (h₇ : 0 < b.speed) (h₉ : f09 b datum) : False := by
  haveI : IsProbabilityMeasure b.P := h₃.1
  have det := forced b h₃ h₄ h₇ h₉
  have hmean := h₃.2.2.1
  have hvar := h₃.2.2.2
  simp [det] at hmean
  simp [det, hmean] at hvar

variable {o : StochasticOps} {r : PolicyRules Queue505} {w : Basis} {X D : Type}

/-- The residual contract is arbitrary, including every private policy,
    objective calculation and remaining interpretation of these same rows.
    Only primitive facts on the first stream of a fixed request are exposed. -/
def bindRows (b : Primitive Ω) (k : Strict505.Contract (par o r w) X D) :
    Strict505.Contract (par o r w) X D := { k with
  valid := fun d j v => k.valid d j v ∧ (∀ a, d.request = .fixed a →
    (j = 2 → f03 b) ∧ (j = 6 → 0 < b.speed))
  definitionHolds := fun d x j v => k.definitionHolds d x j v ∧
    (∀ a, d.request = .fixed a → (j = 3 → f04 b) ∧ (j = 8 → f09 b a))
}

def source (b : Primitive Ω) (k : Strict505.Contract (par o r w) X D) :=
  SourceKernel.source (bindRows b k) namedSheet

theorem row03 : (2, SourceKernel.Role.domain, t2) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 2 (by decide)
theorem row04 : (3, SourceKernel.Role.definition, t3) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 3 (by decide)
theorem row07 : (6, SourceKernel.Role.domain, t6) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 6 (by decide)
theorem row09 : (8, SourceKernel.Role.definition, t8) ∈ namedSheet.rows :=
  List.get_mem namedSheet.rows 8 (by decide)

theorem noLift (b : Primitive Ω) (k : Strict505.Contract (par o r w) X D)
    (hd : (source b k).accepts ⟨.fixed datum⟩)
    (x : (source b k).Raw ⟨.fixed datum⟩)
    (hx : (source b k).feasible ⟨.fixed datum⟩ x) : False := by
  have h₃ := ((hd.2 _ row03 rfl).2 datum rfl).1 rfl
  have h₄ := ((hx.2.1 _ row04 rfl).2 datum rfl).1 rfl
  have h₇ := ((hd.2 _ row07 rfl).2 datum rfl).2 rfl
  have h₉ := ((hx.2.1 _ row09 rfl).2 datum rfl).2 rfl
  exact impossible b h₃ h₄ h₇ h₉

/-- Image of the actual manuscript under the business-input projection.
    The hidden data as well as the policy may vary between all lifts.
    A policy standing for an invalid primitive datum is not such a lift. -/
def literal (k : Primitive Ω → Strict505.Contract (par o r w) X D) :
    ModelJudge.Model (WholeReference.Input (par o r w))
      (WholeReference.Plan (par o r w)) (WholeReference.Value (par o r w)) where
  Raw := fun d => Σ b : {b : Primitive Ω // (source b (k b)).accepts d},
    (source b.val (k b.val)).Raw d
  accepts := fun d => ∃ b, (source b (k b)).accepts d
  feasible := fun d y => (source y.1.val (k y.1.val)).feasible d y.2
  observe := fun d y => (source y.1.val (k y.1.val)).observe d y.2
  value := fun d y => (source y.1.val (k y.1.val)).value d y.2
  sense := namedSheet.sense

end Fixed505

theorem strictResult : ∀ (o : Workload505.StochasticOps) (r : Workload505.PolicyRules Queue505)
      (w : Workload505.Basis) {Ω X D : Type} [MeasurableSpace Ω]
      (k : Fixed505.Primitive Ω → Strict505.Contract (Fixed505.par o r w) X D),
    ¬ PlanGraph.Strict.AllFeasible
      (WholeReference.model (Fixed505.par o r w)) (Fixed505.literal k) := by
  intro o r w Ω X D hΩ k he
  have h := Fixed505.attained o r w
  obtain ⟨y, hy, _, _⟩ :=
    ((PlanGraph.Strict.allFeasible_iff.mp he).2 _ h.1 _ _).mp h.2
  exact Fixed505.noLift y.1.val (k y.1.val) y.1.property y.2 hy

#print axioms Fixed505.noLift
#print axioms Fixed505.attained
#print axioms strictResult
end
