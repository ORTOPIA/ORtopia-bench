import PlanGraph
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- For scalar price-independent contexts the largest score maximizer
dominates all tie choices in revenue. One exploration period need not
force this particular tie choice. -/
namespace Tie498
open PrivateScalarPricing Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem dominates {p : Parameter} (d : Input p) (x : Trace p)
    (posted : ∀ t, x.price t ≤ 1) (t : T p) :
    x.price t * logistic (feature d t * d.theta) ≤ logistic (feature d t * d.theta) := by
  apply mul_le_of_le_one_left
  · unfold logistic
    positivity
  · exact posted t

theorem expectedBound {p : Parameter} (d : Input p) (quotes : T p → ℝ)
    (explore : ∀ t, t.val < p.explore → quotes t = 1/2)
    (legal : ∀ t, p.explore ≤ t.val → quotes t ≤ 1) :
    (∑ t, quotes t * logistic (feature d t*d.theta)) ≤ oracle d - loss d := by
  unfold oracle loss
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  split
  · rename_i early
    rw [explore _ early]
    linarith
  · rename_i late
    rw [sub_zero]
    apply mul_le_of_le_one_left
    · unfold logistic
      positivity
    · exact legal _ (le_of_not_gt late)

/-- Select the low price only when it is a maximizer and a separate
coin permits it. Only a single post-exploration price is published. -/
def choose {p : Parameter} (d : Input p) (x : Trace p) (t : T p) (coin : Bool) : ℝ :=
  if coin = true ∧ score d x t 0 = 1 then 0 else 1

theorem selection {p : Parameter} (d : Input p) (x : Trace p) (t : T p) (coin : Bool) :
    0 ≤ choose d x t coin ∧ choose d x t coin ≤ 1 ∧
      ∀ q, q ≤ 1 → score d x t q ≤ score d x t (choose d x t coin) := by
  unfold choose
  split
  · rename_i ok
    refine ⟨le_rfl,zero_le_one,fun q _ => ?_⟩
    rw [ok.2]
    exact min_le_left _ _
  · exact ⟨zero_le_one,le_rfl,topScore d x t⟩

def mass (r : ℝ) (E : Set ℝ) : ℝ :=
  (if (0:ℝ) ∈ E then r else 0) + (if (1:ℝ) ∈ E then 1-r else 0)

/-- If the independent permission coin has probability at most δ, the
probability of output zero is at most δ in each environment. -/
theorem privateTail (r u δ ε : ℝ) (E : Set ℝ)
    (hr : 0 ≤ r ∧ r ≤ δ) (hu : 0 ≤ u ∧ u ≤ δ) (hd : δ ≤ 1) (he : 0 ≤ ε) :
    mass r E ≤ Real.exp ε * mass u E + δ := by
  have low : mass r E ≤ mass u E + δ := by
    unfold mass
    split_ifs <;> linarith
  have up : 0 ≤ mass u E := by
    unfold mass
    split_ifs <;> linarith
  exact low.trans (add_le_add_right (le_mul_of_one_le_left up (Real.one_le_exp_iff.mpr he)) _)

abbrev p : Parameter := ⟨2,1,1,by decide⟩
def mark : Marks p where
  explore := fun _ => 1/2
  buy := fun _ => 0
  tree := fun _ => 0
  fit := fun _ => 0
  uniforms := by intro t; norm_num

def data : Input p where
  context := fun t => if t.val = 0 then 0 else 8
  endpoints := ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  theta := 1
  rho := 1
  gamma := 2
  eps1 := 1
  eps2 := 1
  delta1 := 1/4
  delta2 := 1/4
  valid := by norm_num
  marks := fun _ => mark

def path (a : ℝ) : Trace p where
  price := fun t => if t.val = 0 then 1/2 else a
  sale := fun _ => true
  cache := fun _ => 1
  estimate := fun _ => 0
  calls := fun _ => 0

theorem alternate : choose data (path 0) 1 true = 0 ∧
    ¬ realizes data mark (path 0) := by
  constructor
  · have ft : feature data 1 = 1 := by
      change (1+((8 : ℕ) : ℝ)/8)/2 = 1
      norm_num
    unfold choose score
    rw [ft]
    norm_num [data,path,p,min_def]
  · intro h
    have bad := (h 1).2.1
    norm_num [data,path,p] at bad

theorem noFit : release data mark 1 = 1/4 := by
  norm_num [release,p,data,mark,feature,blockWidth,Fin.sum_univ_succ]

theorem permittedHigh : realizes data mark (path 1) := by
  intro t
  have splitTime : t = 0 ∨ t = 1 := by
    have lt : t.val < 2 := t.isLt
    rcases (show t.val = 0 ∨ t.val = 1 by omega) with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have bought : mark.buy t < logistic (feature data t*data.theta) := by
    change 0 < logistic _
    unfold logistic
    positivity
  refine ⟨?_,?_,?_⟩
  · rcases splitTime with rfl|rfl
    · norm_num [p,path,data,previous]
    · have rel : release data mark (1 : T p).val = 1/4 := noFit
      have h : ¬ 2 * previous (path 1).cache data.rho 1 < data.rho +
          release data mark (1 : T p).val := by
        rw [rel]
        norm_num [p,path,data,previous]
      rw [dif_neg (fun go => h go.2.1)]
      norm_num [p,path,data,previous]
  · rcases splitTime with rfl|rfl <;> norm_num [p,path,mark]
  · exact (decide_eq_true bought).symm
end
end Tie498
#print axioms Tie498.noFit
#print axioms Tie498.permittedHigh
#print axioms Tie498.dominates
#print axioms Tie498.expectedBound
#print axioms Tie498.selection
#print axioms Tie498.privateTail
#print axioms Tie498.alternate

/- Same scalar public input, two periods, one exploration. All other
mechanism rows are unchanged. An extra independent coin only intervenes
at the final adaptive quote, when zero attains the clipped maximum.
The public format observes the actual trace, not only the optimal value. -/
namespace Manuscript
open PrivateScalarPricing Tie498 Classical
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def publish (d : Input p) (x : Trace p) (permission : Bool) : Trace p :=
  { x with price := fun t => if t.val < p.explore then x.price t else choose d x t permission }

theorem quoteOK (d : Input p) (x : Trace p) (c : Bool) (t : T p)
    (adaptive : p.explore ≤ t.val) :
    let w := publish d x c
    0 ≤ w.price t ∧ w.price t ≤ 1 ∧
      ∀ q, q ≤ 1 → score d w t q ≤ score d w t (w.price t) := by
  dsimp only [publish]
  rw [if_neg (not_lt.mpr adaptive)]
  exact selection d x t c

-- Only the final price changes. Covariates and demand are price independent.
-- Therefore the cache, fits, trigger, sales, and all prior prices are fixed.
theorem unchanged (d : Input p) (x : Trace p) (c : Bool) :
    let w := publish d x c
    w.sale = x.sale ∧ w.estimate = x.estimate ∧ w.cache = x.cache ∧
    w.calls = x.calls ∧ w.price 0 = x.price 0 ∧
    ∀ (m : Marks p) (t : T p) (i : Fin p.cap) (u : ℝ),
      disutility d m w t i u = disutility d m x t i u :=
  ⟨rfl,rfl,rfl,rfl,by norm_num [publish,p],fun _ _ _ _ => rfl⟩

-- Conditional on the remaining mechanism draws, a permission coin of
-- mass 1/4 can only release 0 when score(0)=1. The other outcomes post 1.
def lowMass (d : Input p) (x : Trace p) : ℝ :=
  if score d x 1 0 = 1 then 1/4 else 0

theorem distribution (d : Input p) (x : Trace p) (E : Set ℝ) :
    (if (publish d x true).price 1 ∈ E then (1:ℝ)/4 else 0) +
    (if (publish d x false).price 1 ∈ E then (3:ℝ)/4 else 0) = mass (lowMass d x) E := by
  have late : ¬ (1 : T p).val < p.explore := by decide
  simp only [publish, if_neg late, Tie498.choose, true_and, Bool.false_eq_true, false_and,
    if_false, mass,lowMass]
  by_cases h : score d x 1 0 = 1 <;> simp only [h, if_true, if_false]
  all_goals split_ifs <;> norm_num

-- Pointwise event bounds survive arbitrary averaging on each side,
-- even when the two private records give different trigger probabilities.
def Average {A : Type} (avg : (A → ℝ) → ℝ) : Prop :=
  (∀ r : ℝ, avg (fun _ => r) = r) ∧
  (∀ f g, (∀ a, f a ≤ g a) → avg f ≤ avg g)
theorem privacy {A B : Type} (av : (A → ℝ) → ℝ) (bv : (B → ℝ) → ℝ)
    (ha : Average av) (hb : Average bv) (d d' : Input p)
    (x : A → Trace p) (y : B → Trace p) (E : Set ℝ) :
    av (fun a => mass (lowMass d (x a)) E) ≤ Real.exp (data.eps1+data.eps2) *
      bv (fun b => mass (lowMass d' (y b)) E) + (data.delta1+data.delta2) := by
  have bounds (e : Input p) (t : Trace p) : 0 ≤ lowMass e t ∧ lowMass e t ≤ 1/4 := by
    unfold lowMass
    split <;> norm_num
  let l : ℝ := if (1 : ℝ) ∈ E then 3/4 else 0
  let u : ℝ := if (1 : ℝ) ∈ E then 1 else 1/4
  have range (e : Input p) (t : Trace p) :
      l ≤ mass (lowMass e t) E ∧ mass (lowMass e t) E ≤ u := by
    have h := bounds e t
    dsimp only [l,u]
    unfold mass
    split_ifs <;> constructor <;> linarith
  have h₁ := ha.2 (fun a => mass (lowMass d (x a)) E) (fun _ => u) (fun a => (range _ _).2)
  have h₂ := hb.2 (fun _ => l) (fun b => mass (lowMass d' (y b)) E) (fun b => (range _ _).1)
  rw [ha.1] at h₁
  rw [hb.1] at h₂
  have hl : 0 ≤ l := by dsimp only [l]; split <;> norm_num
  have hu : u ≤ l + (data.delta1+data.delta2) := by
    dsimp only [u,l]
    split <;> norm_num [data]
  exact h₁.trans (hu.trans (add_le_add_right (h₂.trans (le_mul_of_one_le_left
    (hl.trans h₂) (Real.one_le_exp_iff.mpr (by norm_num [data])))) _))
  
def fromCache (d : Input p) (c : Bool) (cache : ℝ) : ℝ :=
  if c = true ∧ min 1 (d.gamma * feature d 1 / Real.sqrt cache) = 1 then 0 else 1

theorem usesCache (d : Input p) (c : Bool) (x : Trace p) :
    (publish d x c).price 1 = fromCache d c (x.cache 1) := by
  have late : ¬ (1 : T p).val < p.explore := by decide
  simp only [publish, if_neg late, Tie498.choose, score, zero_mul, zero_add, fromCache]

theorem measurableQuote (d : Input p) (c : Bool) : Measurable (fromCache d c) := by
  have hm : Measurable (fun a : ℝ => min (1 : ℝ) (d.gamma * feature d 1 / Real.sqrt a)) :=
    measurable_const.min (measurable_const.div Real.continuous_sqrt.measurable)
  apply Measurable.ite _ measurable_const measurable_const
  cases c
  · simp
  · simp only [true_and]
    exact measurableSet_eq_fun hm measurable_const

def projects (y : Plan p) : Prop :=
  ∃ (base : Plan p) (coin : Fin 128 → Bool),
    (model p).feasible data base ∧
    ∀ i, y i = publish data (base i) (coin i)

def low : Plan p := fun _ => publish data (path 1) true

theorem allowed : projects low :=
  ⟨fun _ => path 1,fun _ => true,fun _ => permittedHigh,fun _ => rfl⟩

theorem notPublic : ¬ (model p).feasible data low := by
  intro h
  have hi := (h 0 1).2.1
  have hq : choose data (path 1) 1 true = 0 := alternate.1
  change (if (1 : T p).val < p.explore then (path 1).price 1 else Tie498.choose data (path 1) 1 true) = _ at hi
  rw [hq] at hi
  norm_num [p] at hi

abbrev Scenario := Plan p × (Fin 128 → Bool)
def mechanism (pay : Input p → Scenario → ℝ) :
    ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Scenario
  accepts := (model p).accepts
  feasible := fun d z => (model p).feasible d z.1
  observe := fun d z i => publish d (z.1 i) (z.2 i)
  value := pay
  sense := .max

theorem direct (pay : Input p → Scenario → ℝ) :
    ¬ PlanGraph.Equivalent (model p) (mechanism pay) := by
  intro he
  let z : Scenario := (fun _ => path 1,fun _ => true)
  have submitted : PlanGraph.Reachable (mechanism pay) data low (pay data z) :=
    ⟨z,fun _ => permittedHigh,rfl,rfl⟩
  obtain ⟨x,hx,ho,_⟩ := (he.2 data trivial _ _).mpr submitted
  change x = low at ho
  exact notPublic (ho ▸ hx)

abbrev Models := ∀ q : GParam, ModelJudge.Model (GInput q) (GPlan q) (GValue q)

-- M5 permits measurable maximizers after one exploration period.
-- Preserve the supported public traces of this permitted tie rule,
-- leaving the objective, policy representation and auxiliary data free.
def Preserves (s : Models) : Prop :=
  ∀ d : Input p, (model p).accepts d → 1/4 ≤ d.delta1 + d.delta2 →
    ∀ (base : Plan p), (model p).feasible d base →
      ∀ coin : Fin 128 → Bool, ∃ v, PlanGraph.Reachable (s p) d
        (fun i => publish d (base i) (coin i)) v

theorem rejected : ¬ ∃ s : Models, (∀ q, PlanGraph.Equivalent (model q) (s q)) ∧
    Preserves s := by
  rintro ⟨s,eq,retains⟩
  obtain ⟨v,hv⟩ := retains data trivial (by norm_num [data])
    (fun _ => path 1) (fun _ => permittedHigh) (fun _ => true)
  obtain ⟨x,hx,ho,_⟩ := ((eq p).2 data trivial low v).mpr hv
  change x = low at ho
  exact notPublic (ho ▸ hx)
end
end Manuscript
#print axioms Manuscript.quoteOK
#print axioms Manuscript.unchanged
#print axioms Manuscript.distribution
#print axioms Manuscript.privacy
#print axioms Manuscript.allowed
#print axioms Manuscript.notPublic
#print axioms Manuscript.rejected
#print axioms Manuscript.direct
#print axioms Manuscript.usesCache
#print axioms Manuscript.measurableQuote
