import Business
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace Resolution0522
open WholeReference Regret39 Pricing40 MeasureTheory PlanGraph Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6400
open Classical
attribute [local instance] Classical.propDecidable
variable {p : Parameter}

-- Stockout convention used in the proof of Proposition 2 and Algorithm 4.
-- The last unit earns the prevailing price. Further sales are disabled.
-- T = x = 1, regular prices [1,2], shutoff 3, M = K_min = K_max = m = 1.
-- No randomness is added to the policy. The seller always offers 1 while
-- there is stock, then 3. This is not the single-process strict reading.
namespace Stockout
def L (q : ℝ) := max (2-q) 0
def inv (l : ℝ) := 2-l

-- All regular curves have these necessary inequalities. The slope lower
-- bound follows by applying the inverse Lipschitz condition to two prices.
def cover (f : ℝ → ℝ) :=
  (∀ q ∈ Icc (1:ℝ) 2, f q ∈ Icc (0:ℝ) 1) ∧
  ∀ q ∈ Icc (1:ℝ) 2, ∀ r ∈ Icc (1:ℝ) 2, q ≤ r → r-q ≤ f q - f r

theorem allCurves {f : ℝ → ℝ} (h : cover f) {q : ℝ} (hq : q ∈ Icc (1:ℝ) 2) :
    f q = 2-q := by
  have lo : (1:ℝ) ∈ Icc (1:ℝ) 2 := by norm_num
  have hi : (2:ℝ) ∈ Icc (1:ℝ) 2 := by norm_num
  linarith [(h.1 _ lo).2,(h.1 _ hi).1,h.2 _ lo _ hq hq.1,h.2 _ hq _ hi hq.2]

theorem regularDemand :
    cover L ∧ (∀ q, 0 ≤ L q) ∧ Antitone L ∧ L 3 = 0 ∧
    (∀ q ∈ Icc (1:ℝ) 2, inv (L q) = q) ∧
    (∀ q ∈ Icc (1:ℝ) 2, ∀ r ∈ Icc (1:ℝ) 2, |L q - L r| ≤ |q-r|) ∧
    (∀ l ∈ Icc (0:ℝ) 2, 0 ≤ inv l ∧ L (inv l) = l) ∧
    (∀ l j, |inv l - inv j| ≤ |l-j|) ∧
    (∀ a b t, t ∈ Icc (0:ℝ) 1 →
      t*(a*inv a)+(1-t)*(b*inv b) ≤ (t*a+(1-t)*b)*inv (t*a+(1-t)*b)) ∧
    (1:ℝ) * L 1 = 1 := by
  have e (q : ℝ) (hq : q ∈ Icc (1:ℝ) 2) : L q = 2-q :=
    max_eq_left (sub_nonneg.mpr hq.2)
  refine ⟨⟨?_,?_⟩,fun _ => le_max_right _ _,?_,by norm_num [L],?_,?_,?_,?_,?_,by norm_num [L]⟩
  · intro q hq
    rw [e q hq]
    exact ⟨sub_nonneg.mpr hq.2,by linarith [hq.1]⟩
  · intro q hq r hr _
    rw [e q hq,e r hr]
    linarith
  · intro a b h
    exact max_le_max (sub_le_sub_left h _) le_rfl
  · intro q hq
    rw [e q hq]
    unfold inv
    ring
  · intro q hq r hr
    rw [e q hq,e r hr,show (2-q)-(2-r) = -(q-r) by ring,abs_neg]
  · intro l hl
    refine ⟨sub_nonneg.mpr hl.2,?_⟩
    simp only [inv,L,sub_sub_cancel,max_eq_left hl.1]
  · intro l j
    rw [show inv l - inv j = -(l-j) by unfold inv;ring,abs_neg]
  · rintro a b t ⟨ht,ht'⟩
    unfold inv
    nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (a-b))]

def used (f : ℝ → ℝ) (a : ℝ) := if a = 3 then 0 else f a
def det (f : ℝ → ℝ) (q : ℝ → ℝ) :=
  timeMeas 1 q ∧ (∀ t ∈ Icc (0:ℝ) 1, q t ∈ Icc (1:ℝ) 2 ∨ q t = 3) ∧
  (∫ t in (0:ℝ)..1, used f (q t)) ≤ 1
def benchmark (f : ℝ → ℝ) := sSup {r : ℝ | ∃ q, det f q ∧
    r = ∫ t in (0:ℝ)..1, q t * used f (q t)}

theorem benchmarkOne {f : ℝ → ℝ} (h : cover f) : benchmark f = 1 := by
  have one : used f 1 = 1 := by
    norm_num [used,allCurves h (show (1:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun _ => 1,⟨measurable_const,fun _ _ => Or.inl (by norm_num),?_⟩,?_⟩ <;>
      norm_num [one]
  · rintro r ⟨q,hq,rfl⟩
    let g := fun t => q t * used f (q t)
    change (∫ t in (0:ℝ)..1, g t) ≤ 1
    by_cases hi : IntervalIntegrable g volume 0 1
    · have bd : (∫ t in (0:ℝ)..1, g t) ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
        intro t ht
        dsimp only [g,used]
        split
        · norm_num
        · rename_i reg
          rw [allCurves h ((hq.2.1 t ht).resolve_right reg)]
          nlinarith [sq_nonneg (q t - 1)]
      simpa using bd
    · rw [intervalIntegral.integral_undef hi]
      exact zero_le_one

-- A complete path of the offered unit-rate Poisson process contributes
-- min(N(1),1) accepted unit-price sales, including the stockout sale.
def action (stock : ℕ) : ℝ := if stock = 0 then 3 else 1
def units (n : ℕ) := min n 1
def receipts (n : ℕ) := (units n : ℝ) * action 1

theorem feedback {f : ℝ → ℝ} (h : cover f) (n : ℕ) :
    action 1 = 1 ∧ action 0 = 3 ∧ used f (action 1) = 1 ∧ used f (action 0) = 0 ∧
    units n ≤ 1 ∧ receipts n = (if n = 0 then (0:ℝ) else 1) := by
  refine ⟨rfl,rfl,?_,by norm_num [action,used],min_le_right _ _,?_⟩
  · norm_num [action,used,allCurves h (show (1:ℝ) ∈ Icc (1:ℝ) 2 by norm_num)]
  · cases n <;> simp [receipts,action,units]

-- Only one marginal of the genuine unit Poisson process is needed.
-- The full time law can be arbitrary subject to it. No deterministic
-- non-Poisson trajectory is used to separate the two graphs.
def poissonOne (k : ℕ) : ℝ := Real.exp (-1) * (1:ℝ)^k / k.factorial
variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (N : Ω → ℕ)
def law := Measurable N ∧ ∀ k, (ν {w | N w = k}).toReal = poissonOne k

theorem expected (h : law ν N) :
    (∫ w, receipts (N w) ∂ν) = 1 - Real.exp (-1) := by
  let A := {w | N w = 0}
  have hm : MeasurableSet A := h.1 (measurableSet_singleton (0:ℕ))
  have ch : (fun w => receipts (N w)) =
      fun w => (1:ℝ) - A.indicator (fun _ => (1:ℝ)) w := by
    funext w
    rw [(feedback regularDemand.1 (N w)).2.2.2.2.2]
    by_cases hw : N w = 0
    · simp [A,hw]
    · simp [A,hw]
  change (∫ w, (fun z => receipts (N z)) w ∂ν) = _
  rw [ch,integral_sub (integrable_const (1:ℝ)) ((integrable_const _).indicator hm),
      integral_indicator_const _ hm,integral_const,smul_eq_mul,smul_eq_mul]
  have h0 : (ν A).toReal = Real.exp (-1) := by simpa [A,poissonOne] using h.2 0
  simp [h0]
-- Compute the pushforward of Pois(1) by n ↦ min(n,1). This finite
-- two-outcome calculation removes even the choice of a sample space.
def income : ℝ := poissonOne 0 * receipts 0 + (1 - poissonOne 0) * receipts 1
theorem incomeClosed : income = 1 - Real.exp (-1) := by
  norm_num [income,poissonOne,receipts,units,action]
theorem positive : 0 < income := by
  rw [incomeClosed]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

-- Taking the supremum over the entire demand class. Only the existence
-- of one valid curve and the common necessary bounds are used; the class
-- is not replaced with a singleton or a finite scenario approximation.
def value (C : Set (ℝ → ℝ)) (J : ℝ) := sSup {r : ℝ | ∃ f ∈ C, r = 1 - J / benchmark f}
theorem actual (C : Set (ℝ → ℝ)) (nonempty : C.Nonempty)
    (cov : ∀ f ∈ C, cover f) : value C income = Real.exp (-1) := by
  have eq (f : ℝ → ℝ) (hf : f ∈ C) :
      1 - income / benchmark f = Real.exp (-1) := by
    rw [benchmarkOne (cov f hf),incomeClosed]
    ring
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨f,hf⟩ := nonempty
    exact ⟨f,hf,(eq f hf).symm⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (eq f hf).le

-- A property of the actual submitted code, for every submitted input.
-- Raising an already feasible bound to one never changes the price rule.
theorem upward (a : Input p) (y : Plan p) (v : ℝ)
    (h : Reachable (submitted p) a y v) :
    Reachable (submitted p) a y 1 := by
  obtain ⟨⟨x,r⟩,hx,he,_⟩ := h
  refine ⟨(x,1),⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,?_⟩,he,rfl⟩
  intro c
  have hc := hx.2.2.2.2 c
  exact ⟨hc.1,⟨zero_le_one,le_rfl⟩,le_trans hc.2.2 hc.2.1.2⟩

-- Links may be any representation of the fixed business decision. A
-- decoder may not examine the numerical objective to discard a plan.
-- If no plan represents the policy at its true regret, the forward
-- obligation already fails. Otherwise the same plan also attains one.
theorem separate (a : Input p) (links : Plan p → Prop) (r : ℝ) (hr : r < 1) :
    ¬ ∀ v, r = v ↔ ∃ y, links y ∧ Reachable (submitted p) a y v := by
  intro he
  obtain ⟨y,hlink,hv⟩ := (he r).mp rfl
  exact hr.ne ((he 1).mpr ⟨y,hlink,upward a y r hv⟩)

theorem noPairs (a : Input p) (links : Plan p → Prop)
    (C : Set (ℝ → ℝ)) (ne : C.Nonempty) (cov : ∀ f ∈ C, cover f) :
    ¬ ∀ v, value C income = v ↔ ∃ y, links y ∧ Reachable (submitted p) a y v :=
  separate a links _ (by rw [actual C ne cov]; exact Real.exp_lt_one_iff.mpr (by norm_num))

theorem noPairsPoisson (h : law ν N) (a : Input p) (links : Plan p → Prop)
    (C : Set (ℝ → ℝ)) (ne : C.Nonempty) (cov : ∀ f ∈ C, cover f) :
    ¬ ∀ v, value C (∫ w, receipts (N w) ∂ν) = v ↔
      ∃ y, links y ∧ Reachable (submitted p) a y v := by
  rw [expected ν N h,← incomeClosed]
  exact noPairs a links C ne cov
-- Translate the stated inverse Lipschitz bound K_min = 1 into the
-- slope test, without assuming a singleton demand class.
def priceLaw (f : ℝ → ℝ) : Prop :=
  (∀ q ∈ Icc (1:ℝ) 2, f q ∈ Icc (0:ℝ) 1) ∧ Antitone f ∧
  ∃ g : ℝ → ℝ, (∀ q ∈ Icc (1:ℝ) 2, g (f q) = q) ∧
    ∀ l ∈ Icc (f 2) (f 1), ∀ j ∈ Icc (f 2) (f 1), |g l - g j| ≤ |l - j|

theorem coverOfClass {f : ℝ → ℝ} (h : priceLaw f) : cover f := by
  obtain ⟨bd,mono,g,left,lip⟩ := h
  refine ⟨bd,?_⟩
  intro q hq r hr qr
  have h := lip (f r) ⟨mono hr.2,mono hr.1⟩ (f q) ⟨mono hq.2,mono hq.1⟩
  rw [left r hr,left q hq,abs_of_nonneg (sub_nonneg.mpr qr),
    abs_of_nonpos (sub_nonpos.mpr (mono qr)),neg_sub] at h
  exact h

theorem stockoutGap (a : Input p) (links : Plan p → Prop)
    (C : Set (ℝ → ℝ)) (incl : L ∈ C) (legal : ∀ f ∈ C, priceLaw f) :
    value C income = Real.exp (-1) ∧ value C income < 1 ∧
    ¬ ∀ v, value C income = v ↔ ∃ y, links y ∧ Reachable (submitted p) a y v := by
  have ne : C.Nonempty := ⟨L,incl⟩
  have cov : ∀ f ∈ C, cover f := fun f hf => coverOfClass (legal f hf)
  refine ⟨actual C ne cov,?_,noPairs a links C ne cov⟩
  rw [actual C ne cov]
  exact Real.exp_lt_one_iff.mpr (by norm_num)
end Stockout
end Resolution0522
end
#print axioms Resolution0522.Stockout.regularDemand
#print axioms Resolution0522.Stockout.allCurves
#print axioms Resolution0522.Stockout.benchmarkOne
#print axioms Resolution0522.Stockout.feedback
#print axioms Resolution0522.Stockout.expected
#print axioms Resolution0522.Stockout.positive
#print axioms Resolution0522.Stockout.actual
#print axioms Resolution0522.Stockout.upward
#print axioms Resolution0522.Stockout.noPairs
#print axioms Resolution0522.Stockout.noPairsPoisson

#print axioms Resolution0522.Stockout.coverOfClass
#print axioms Resolution0522.Stockout.stockoutGap
