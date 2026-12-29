import Bridge
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/- P0455: distinguish the full set of producer decisions from the additional
   conditional claims about best responses and optimality. The finite result
   treats all leaves at once, using a single unconditional budget. -/
namespace Domain455
open WholeReference MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- The original procurement data are complete even with nontrivial initial
    information. On this input every conditionally zero claim vanishes. -/
theorem completeRetailCounterexample :
    validInput p455Data ∧ Market455.f31 p455Data ∧
    Market455.complete p455Data ∧
    (∀ x v, PlanGraph.Reachable (model p455Parameter) p455Data x v ↔
      PlanGraph.Reachable (Market455.transport id (legalProducer p455Parameter))
         p455Data x v) ∧
    PlanGraph.Reachable (model p455Parameter) p455Data p455Menu (fun _ => 0) ∧
    p455Binding p455Data p455Menu ∧
    ¬p455RetailBranch p455Data p455Menu :=
  ⟨p455Valid, Market455.jointMarket, Market455.commonExample,
   sharedLegalGraph p455Data p455Valid Market455.jointMarket,
   ⟨p455Menu,p455Feasible,rfl,p455Value⟩,p455Active,p455Impossible⟩

/-- The scope of f23 is exactly the producer problem on valid, complete inputs.
    The equivalence is for *all* feasible prices, common multipliers and values. -/
def completeReference (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { model p with accepts := fun d => validInput d ∧ Market455.f31 d }

theorem completePricing (p : Parameter) :
    PlanGraph.Strict.AllFeasible (completeReference p)
      (Market455.transport id (legalProducer p)) := by
  apply PlanGraph.Strict.allFeasible_iff.mpr
  refine ⟨rfl, ?_⟩
  intro d hd x v
  exact sharedLegalGraph d hd.1 hd.2 x v

/-- A threshold passing f56 must exceed 4 on the original four-state economy.
    Reuse the two initial-event tests, without assuming optimality. -/
def cap (s : ℝ) (w : P455State) : ℝ :=
  max ((p455Base w ^ 2 - s ^ 2) / 8) 0
def clears (s : ℝ) : Prop :=
  1 ≤ s ∧ ∀ a : Set P455State, @MeasurableSet _ (history p455Data 0) a →
    (∫ w in a, cap s w ∂p455Law) ≤ ∫ _w in a, (1 : ℝ) ∂p455Law

theorem clearsLarge {s : ℝ} (hs : clears s) : 28 ≤ s^2 := by
  have h := hs.2 (p455Base ⁻¹' {(6 : ℝ)})
    (p455BaseInfo 0 le_rfl (measurableSet_singleton (6 : ℝ)))
  rw [p455Integral, p455Integral] at h
  norm_num [Set.indicator,p455Base,cap] at h
  linarith [le_max_left (((36 : ℝ)-s^2)/8) 0]

theorem minimumExists : IsLeast {s : ℝ | clears s} (Real.sqrt 28) := by
  have e : (Real.sqrt 28)^2 = 28 := Real.sq_sqrt (by norm_num)
  have n := Real.sqrt_nonneg (28 : ℝ)
  constructor
  · refine ⟨by nlinarith, ?_⟩
    intro a _
    refine integral_mono (p455Integrable (p455Law.restrict a) _)
        (p455Integrable (p455Law.restrict a) _) ?_
    intro w
    cases w <;> norm_num [cap,p455Base,e,max_def]
  · intro s hs
    change clears s at hs
    change Real.sqrt 28 ≤ s
    nlinarith [clearsLarge hs, hs.1]

/-- The low-price deviation is defined directly. The high branch orders
    zero. Only the initial low atom is needed to refute an upper bound. -/
def lowQuote : Plan p455Parameter :=
  ⟨fun w => if p455Base w = 4 then 7/2 else 6, 0⟩

theorem lowFeasible : (model p455Parameter).feasible p455Data lowQuote := by
  refine ⟨le_rfl, ?_, ?_, p455Integrable p455Law _,
     p455Integrable p455Law _, ?_⟩
  · intro w
    cases w <;> norm_num [lowQuote,p455Base]
  · exact Measurable.ite (p455BaseInfo 1 zero_le_one (measurableSet_singleton (4:ℝ)))
      measurable_const measurable_const
  · intro a _
    refine integral_mono (p455Integrable (p455Law.restrict a) _)
       (p455Integrable (p455Law.restrict a) _) ?_
    intro w
    cases w <;> norm_num [payment,ordered,p455Data,lowQuote,p455Base,max_def]

def f59 (s : ℝ) (w : P455State) : ℝ :=
  (p455Base w + s - 2) * max (p455Base w - s) 0 / 8

theorem completeThresholdCounterexample :
    validInput p455Data ∧ Market455.f31 p455Data ∧
    IsLeast {s : ℝ | clears s} (Real.sqrt 28) ∧
    (model p455Parameter).feasible p455Data lowQuote ∧
    ∃ A : Set P455State, @MeasurableSet _ (history p455Data 0) A ∧
      (model p455Parameter).value p455Data lowQuote A = (5:ℝ)/16 ∧
      ∀ s, clears s → (∫ w in A, f59 s w ∂p455Law) = 0 := by
  have hA := p455BaseInfo 0 le_rfl (measurableSet_singleton (4:ℝ))
  refine ⟨p455Valid,Market455.jointMarket,minimumExists,lowFeasible,
          p455Base ⁻¹' {(4:ℝ)}, hA, ?_, ?_⟩
  · simp only [model,if_pos hA]
    change (∫ w in p455Base ⁻¹' {(4:ℝ)}, profit p455Data lowQuote w ∂p455Law) = _
    rw [p455Integral]
    norm_num [Set.indicator,profit,ordered,p455Data,lowQuote,p455Base,max_def]
  · intro s h
    have hz : max (4-s) 0 = 0 := max_eq_right (by nlinarith [clearsLarge h,h.1])
    rw [p455Integral]
    norm_num [Set.indicator,f59,p455Base,hz]

section Finite
variable {n : ℕ}

def optimum (b d : ℝ) := max (b/(2*d)) 0

theorem quadraticBound {b d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) :
    (b-d*q)*q ≤ (b-d*optimum b d)*optimum b d := by
  have hp : 0 < 2*d := by linarith
  by_cases h : b ≤ 0
  · have hz : optimum b d = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg h hp.le)
    rw [hz, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans (mul_nonneg hd.le hq))) hq
  · have hr : 2*d*optimum b d = b := by
      unfold optimum
      rw [max_eq_left (div_nonneg (le_of_not_ge h) hp.le), mul_div_cancel₀ _ hp.ne']
    nlinarith only [congrArg (fun z : ℝ => z*(q-optimum b d)) hr,
       mul_nonneg hd.le (sq_nonneg (q-optimum b d))]

def qty (a w l d : ℝ) := optimum (a-(1+l)*w) d
def price (a c s : ℝ) := (a+s*c)/2
def weighted (p x : Fin n → ℝ) := ∑ i, p i * x i
def test (p a : Fin n → ℝ) (c d s : ℝ) :=
  weighted p fun i => max ((a i^2-(s*c)^2)/(8*d)) 0

theorem thresholdQ (a c d s : ℝ) :
    qty a (price a c s) 0 d = optimum (a-s*c) (2*d) := by
  unfold qty optimum price
  congr 1
  ring

theorem thresholdPay {a c d s : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (hs : 1 ≤ s) :
    price a c s * qty a (price a c s) 0 d = max ((a^2-(s*c)^2)/(8*d)) 0 := by
  rw [thresholdQ]
  unfold optimum price
  have ep : 0 < 2*(2*d) := by linarith
  have hp : 0 < 8*d := by linarith
  have hn : 0 ≤ s*c := mul_nonneg (by linarith) hc
  rcases le_total a (s*c) with h|h
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ep.le),
       max_eq_right (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hp.le), mul_zero]
  · rw [max_eq_left (div_nonneg (sub_nonneg.mpr h) ep.le),
       max_eq_left (div_nonneg (by nlinarith) hp.le)]
    ring

/-- The producer's dual inequality, including nonzero submitted multipliers. -/
theorem oneLeaf {a w l c d s : ℝ} (hw : 0 ≤ w) (hl : 0 ≤ l) (hd : 0 < d) :
    s*((w-c)*qty a w l d) - (s-1)*(w*qty a w l d) ≤
    s*((price a c s-c)*qty a (price a c s) 0 d) -
      (s-1)*(price a c s*qty a (price a c s) 0 d) := by
  have hp : 0 < 2*d := by linarith
  have eq (r b : ℝ) :
      (a-(1+b)*r)*qty a r b d = 2*d*(qty a r b d)^2 := by
    unfold qty optimum
    rcases le_total ((a-(1+b)*r)/(2*d)) 0 with h|h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; field_simp; ring
  have hq : 0 ≤ qty a w l d := le_max_right _ _
  have hb := quadraticBound (b:=a-s*c) hp hq
  rw [← thresholdQ a c d s] at hb
  nlinarith only [hb,eq w l,eq (price a c s) 0,mul_nonneg (mul_nonneg hl hw) hq]

theorem testCont (p a : Fin n → ℝ) (c d : ℝ) : Continuous (test p a c d) := by
  unfold test weighted
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (((continuous_const.sub
    ((continuous_id.mul continuous_const).pow 2)).div_const _).max continuous_const)

theorem minimalTight {p a : Fin n → ℝ} {c d B s : ℝ}
    (h : IsLeast {t | 1 ≤ t ∧ test p a c d t ≤ B} s) :
    s = 1 ∨ test p a c d s = B := by
  have hs : 1 ≤ s ∧ test p a c d s ≤ B := h.1
  by_cases h1 : s = 1
  · exact Or.inl h1
  right
  by_contra h2
  have hg : 1 < s := lt_of_le_of_ne hs.1 (Ne.symm h1)
  have ht : test p a c d s < B := lt_of_le_of_ne hs.2 h2
  have hbad : B < test p a c d 1 := by
    by_contra hle
    exact hg.not_le (h.2 (show (1:ℝ) ∈ {t | 1 ≤ t ∧ test p a c d t ≤ B}
      from ⟨le_rfl,le_of_not_gt hle⟩))
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hs.1
    (testCont p a c d).continuousOn (show B ∈ Set.Icc (test p a c d s) (test p a c d 1)
      from ⟨hs.2,hbad.le⟩)
  have hsr : s ≤ r := h.2 (show r ∈ {t | 1 ≤ t ∧ test p a c d t ≤ B}
      from ⟨hr.1,he.le⟩)
  rw [le_antisymm hr.2 hsr] at he
  exact h2 he

def spend (p a w : Fin n → ℝ) (l d : ℝ) :=
  weighted p fun i => w i * qty (a i) (w i) l d

def value (p a w : Fin n → ℝ) (l c d : ℝ) :=
  weighted p fun i => (w i-c) * qty (a i) (w i) l d

theorem sumDual {p u v x y : Fin n → ℝ} {s t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, s * u i - t * x i ≤ s * v i - t * y i) :
    s * weighted p u - t * weighted p x ≤ s * weighted p v - t * weighted p y := by
  unfold weighted
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (h i) (hp i)]

/-- Finite complete-history specialisation with trivial initial information.
    For a minimum in f56, the menu in f58 is feasible and maximises f23.
    The proof compares all nonnegative multipliers satisfying f22. -/
theorem finiteProducer {p a : Fin n → ℝ} {c d B s : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (hc : 0 ≤ c) (hd : 0 < d)
    (h : IsLeast {t | 1 ≤ t ∧ test p a c d t ≤ B} s) :
    let z := fun i => price (a i) c s
    (∀ i, 0 ≤ z i) ∧ spend p a z 0 d ≤ B ∧
    (∀ w : Fin n → ℝ, ∀ l, (∀ i, 0 ≤ w i) → 0 ≤ l → spend p a w l d ≤ B →
      value p a w l c d ≤ value p a z 0 c d) := by
  let z := fun i => price (a i) c s
  have hs : 1 ≤ s ∧ test p a c d s ≤ B := h.1
  have eq : spend p a z 0 d = test p a c d s := by
    unfold spend test
    apply congrArg (weighted p)
    funext i
    exact thresholdPay (ha i) hc hd hs.1
  refine ⟨fun i => div_nonneg (add_nonneg (ha i) (mul_nonneg (zero_le_one.trans hs.1) hc))
    (by norm_num), eq.le.trans hs.2, ?_⟩
  intro w l hw hl hwB
  have hb : s * value p a w l c d - (s-1) * spend p a w l d ≤
        s * value p a z 0 c d - (s-1) * spend p a z 0 d := by
    unfold value spend
    apply sumDual hp
    intro i
    exact oneLeaf (hw i) hl hd
  have ht : (s-1)*spend p a w l d ≤ (s-1)*spend p a z 0 d := by
    rcases minimalTight h with he|he
    · simp [he]
    · rw [eq,he]
      exact mul_le_mul_of_nonneg_left hwB (sub_nonneg.mpr hs.1)
  apply le_of_mul_le_mul_left _ (show 0 < s by linarith [hs.1])
  linarith only [hb,ht]

theorem spendCont (p a w : Fin n → ℝ) (d : ℝ) : Continuous (fun l => spend p a w l d) := by
  unfold spend weighted qty optimum
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (continuous_const.mul (((continuous_const.sub
    ((continuous_const.add continuous_id).mul continuous_const)).div_const _).max continuous_const))

/-- Existence of a common positive retail multiplier in f37 when the leaf
    budget is unconditional. Zero menu prices and zero budgets are allowed. -/
theorem finiteRetail {p a w : Fin n → ℝ} {B d : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) (hd : 0 < d) (hB : 0 ≤ B)
    (hb : B < spend p a w 0 d) :
    ∃ l : ℝ, 0 < l ∧ spend p a w l d = B := by
  let L := ∑ i, a i / w i
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ a i / w i :=
    fun i _ => div_nonneg (ha i) (hw i)
  have hL : 0 ≤ L := Finset.sum_nonneg hnn
  have hc : spend p a w L d = 0 := by
    unfold spend weighted
    apply Finset.sum_eq_zero
    intro i hi
    change p i * (w i * qty (a i) (w i) L d) = 0
    rcases eq_or_lt_of_le (hw i) with he|he
    · rw [← he,zero_mul,mul_zero]
    have hk : a i / w i ≤ L := Finset.single_le_sum hnn hi
    have hk' := (div_le_iff he).mp hk
    have hq : qty (a i) (w i) L d = 0 := max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [hq,mul_zero,mul_zero]
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc' hL (spendCont p a w d).continuousOn
    (show B ∈ Set.Icc (spend p a w L d) (spend p a w 0 d) from ⟨hc.le.trans hB, hb.le⟩)
  refine ⟨l,lt_of_le_of_ne hl.1 ?_,he⟩
  intro he'
  subst l
  exact hb.ne he.symm

def retail (p a w q : Fin n → ℝ) (d : ℝ) :=
  weighted p fun i => (a i - d*q i - w i)*q i
def bill (p w q : Fin n → ℝ) := weighted p fun i => w i * q i

/-- The scalar in f37 gives a global optimum for the retailer in the
    reduced expected-budget problem. A claim of zero mean finances the plan. -/
theorem fundedBestResponse {p a w : Fin n → ℝ} {B d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) (hd : 0 < d) (hB : 0 ≤ B)
    (hb : B < spend p a w 0 d) :
    ∃ l : ℝ, 0 < l ∧
      let r := fun i => qty (a i) (w i) l d
      (∀ i, 0 ≤ r i) ∧ bill p w r = B ∧
      weighted p (fun i => w i*r i - B) = 0 ∧
      (∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) → bill p w q ≤ B →
        retail p a w q d ≤ retail p a w r d) := by
  obtain ⟨l,hl,he⟩ := finiteRetail ha hw hd hB hb
  let r := fun i => qty (a i) (w i) l d
  have he' : bill p w r = B := he
  refine ⟨l,hl,fun i => le_max_right _ _,he',?_,?_⟩
  · change weighted p (fun i => w i*r i - B) = 0
    unfold bill weighted at he'
    unfold weighted
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul]
    exact sub_eq_zero.mpr he'
  intro q hq hqB
  have hi : 1 * retail p a w q d - l * bill p w q ≤
      1 * retail p a w r d - l * bill p w r := by
    unfold retail bill
    apply sumDual hp
    intro i
    have h := quadraticBound (b := a i - (1+l)*w i) hd (hq i)
    change (_ - _ * q i) * q i ≤ (a i - (1+l)*w i - d*r i)*r i at h
    linarith only [h]
  have ho := mul_le_mul_of_nonneg_left (hqB.trans he'.ge) hl.le
  change retail p a w q d ≤ retail p a w r d
  linarith only [hi,ho]

/-- The f59 expressions agree leaf by leaf with operating gains at the
    optimal quote from f58. -/
theorem formula59 {a c d s : ℝ} (hd : 0 < d) :
    let w := price a c s
    let q := qty a w 0 d
    q = max (a-s*c) 0 / (4*d) ∧
    (w-c)*q = (a+s*c-2*c)*max (a-s*c) 0 / (8*d) ∧
    (a-d*q-w)*q = (max (a-s*c) 0)^2 / (16*d) := by
  dsimp only
  rw [thresholdQ]
  unfold price optimum
  have hp : 0 < 2 * (2*d) := by linarith
  rcases le_total (a-s*c) 0 with h | h
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hp.le),max_eq_right h]
    simp
  · rw [max_eq_left (div_nonneg h hp.le),max_eq_left h]
    refine ⟨by ring,by ring,?_⟩
    field_simp
    ring

theorem retailAtZero {p a w : Fin n → ℝ} {d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hd : 0 < d)
    (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    retail p a w q d ≤ retail p a w (fun i => qty (a i) (w i) 0 d) d := by
  unfold retail weighted
  refine Finset.sum_le_sum ?_
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp i)
  have h := quadraticBound (b := a i - w i) hd (hq i)
  simp only [qty,add_zero,one_mul]
  linarith only [h]

end Finite
end
end Domain455

#print axioms Domain455.completePricing
#print axioms Domain455.completeRetailCounterexample
#print axioms Domain455.completeThresholdCounterexample
#print axioms Domain455.finiteProducer
#print axioms Domain455.finiteRetail
#print axioms Domain455.fundedBestResponse
#print axioms Domain455.formula59
#print axioms Domain455.retailAtZero
