import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search518
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- features, environments and response. A policy sees the chronological
-- vector of contexts and past reports, never the true coefficients.
variable {n d : ℕ}
abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Context (n d : ℕ) := Fin n → Vec d
abbrev Report (n : ℕ) := Vec n × Fin n × Bool
abbrev Rule (n d : ℕ) := List (Context n d) → List (Report n) → Measure (Vec n)
structure Market (n d : ℕ) where
  intercept : Vec n
  slope : Fin n → Vec d
  beta : Vec n
  link : ℝ → ℝ
  q : Vec n
  positive : ∀ i, 0 < q i
  mass : ∑ i, q i = 1
  lo : ℝ
  hi : ℝ
  bounds : 0 ≤ lo ∧ lo < hi
  F : Measure (ℕ → Context n d)
  exogenous : IsProbabilityMeasure F

def response (m : Market n d) (z : Context n d) (p : Vec n) (j : Fin n) :=
  m.link (m.intercept j + (∑ k, m.slope j k * z j k) + m.beta j * p j)

def posted (m : Market n d) (π : Rule n d) :=
  ∀ z h, z.length = h.length + 1 →
    IsProbabilityMeasure (π z h) ∧
    ∀ᵐ p ∂π z h, ∀ i, p i ∈ Icc m.lo m.hi

-- trajectory: integrate the current Bernoulli mark *after* the search.
-- mean=true uses r_t=p_t u_t; false uses the cash receipt p_t Y_t.
-- In both cases the actual mark remains part of the next history.
def stage (mean : Bool) (p u yes no : ℝ) :=
  if mean then u*(p*u+yes)+(1-u)*(p*u+no)
  else u*(p+yes)+(1-u)*no

def run (m : Market n d) (π : Rule n d) (z : ℕ → Context n d) (mean : Bool) :
    ℕ → List (Report n) → ℝ
  | 0, _ => 0
  | k+1, h =>
    let ctx := (List.range (h.length+1)).map z
    ∫ p, (∑ j, m.q j * stage mean (p j) (response m (z h.length) p j)
      (run m π z mean k (h ++ [(p,j,true)]))
      (run m π z mean k (h ++ [(p,j,false)]))) ∂π ctx h

def revenue (m : Market n d) (π : Rule n d) (T : ℕ) (mean : Bool) :=
  ∫ z, run m π z mean T [] ∂m.F

theorem stageBoth (p u y n : ℝ) :
    stage true p u y n = stage false p u y n := by
  simp only [stage,if_true,Bool.false_eq_true,if_false]
  ring

theorem adaptive (m : Market n d) (π : Rule n d) (z : ℕ → Context n d) (T : ℕ) :
    ∀ h, run m π z true T h = run m π z false T h := by
  induction T with
  | zero => intro h; rfl
  | succ k ih =>
    intro h
    simp only [run,ih,stageBoth]

theorem realized (m : Market n d) (π : Rule n d) (T : ℕ) :
    revenue m π T true = revenue m π T false := by
  simp only [revenue,adaptive]

-- Future prices may react to a first purchase. Replacing its observed
-- outcome by its mean or dropping one feedback branch is not part of (3).
theorem feedback : stage true 1 (1/2) 2 0 = 3/2 ∧
    stage true 1 (1/2) 2 0 ≠ stage true 1 (1/2) 0 0 ∧
    stage true 1 (1/2) 2 0 ≠ stage true 1 (1/2) 2 2 := by
  norm_num [stage]
#print axioms adaptive
#print axioms realized
#print axioms feedback
end Search518
end

noncomputable section
namespace Search518
open MeasureTheory Set
open scoped BigOperators
variable {n d : ℕ}
abbrev Past (n d t : ℕ) := (Fin (t+1) → Context n d) × (Fin t → Report n)
def kernelMeasurable (π : Rule n d) :=
  ∀ t : ℕ, ∀ A : Set (Vec n), MeasurableSet A →
    Measurable (fun H : Past n d t => π (List.ofFn H.1) (List.ofFn H.2) A)
def record (J : ℕ → Fin n) (i : Fin n) (t : ℕ) :=
  {s | s < t ∧ J s = i}
theorem partition (J : ℕ → Fin n) (s t : ℕ) (hs : s < t) :
    ∃! i, s ∈ record J i t :=
  ⟨J s,⟨hs,rfl⟩,fun _ hi => hi.2.symm⟩

variable (m : Market n d) (π : Rule n d) (z : ℕ → Context n d)
def nextLaw (h : List (Report n)) := π ((List.range (h.length+1)).map z) h
-- A trajectory test integral. The terminal functional is evaluated once
-- on the complete report history, with both Bernoulli branches retained.
def trajectory (f : List (Report n) → ℝ) : ℕ → List (Report n) → ℝ
  | 0, h => f h
  | k+1, h =>
    ∫ p, (∑ j, m.q j *
      (response m (z h.length) p j * trajectory f k (h ++ [(p,j,true)]) +
      (1-response m (z h.length) p j) * trajectory f k (h ++ [(p,j,false)]))) ∂nextLaw π z h
def cash : List (Report n) → ℝ
  | [] => 0
  | (p,j,y)::h => (if y then p j else 0) + cash h
theorem addCash (h : List (Report n)) (p : Vec n) (j : Fin n) (y : Bool) :
    cash (h ++ [(p,j,y)]) = cash h + (if y then p j else 0) := by
  induction h with
  | nil => simp [cash]
  | cons a h ih =>
    obtain ⟨q,i,x⟩ := a
    simp [cash,ih,add_assoc]
def stepTest (k : ℕ) (h : List (Report n)) (p : Vec n) :=
  ∑ j, m.q j * stage false (p j) (response m (z h.length) p j)
     (run m π z false k (h ++ [(p,j,true)])) (run m π z false k (h ++ [(p,j,false)]))
def finiteSteps (T : ℕ) :=
  ∀ k < T, ∀ h, Integrable (stepTest m π z k h) (nextLaw π z h)
theorem fullPath (hp : posted m π) (T : ℕ) (hi : finiteSteps m π z T) :
    ∀ h, trajectory m π z cash T h = cash h + run m π z false T h := by
  induction T with
  | zero => intro h; simp [trajectory,run]
  | succ k ih =>
    intro h
    have smaller : finiteSteps m π z k := fun i hi' => hi i (by omega)
    have hl : IsProbabilityMeasure (nextLaw π z h) :=
      (hp _ h (by simp : ((List.range (h.length+1)).map z).length = h.length + 1)).1
    letI := hl
    have step (p : Vec n) :
        (∑ j, m.q j * (response m (z h.length) p j *
        trajectory m π z cash k (h ++ [(p,j,true)]) +
        (1-response m (z h.length) p j) *
        trajectory m π z cash k (h ++ [(p,j,false)]))) =
        cash h + stepTest m π z k h p := by
      calc
        _ = ∑ j, (m.q j * cash h + m.q j * stage false (p j) (response m (z h.length) p j)
           (run m π z false k (h ++ [(p,j,true)])) (run m π z false k (h ++ [(p,j,false)]))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [ih smaller, ih smaller,addCash,addCash]
          simp only [stage,if_true,Bool.false_eq_true,if_false]
          ring
        _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_mul,m.mass,one_mul]; rfl
    rw [trajectory]
    simp only [step]
    have hc : (∫ _p, cash h ∂nextLaw π z h) = cash h := by simp
    rw [integral_add (integrable_const _) (hi k (by omega) h),hc,run]
    rfl

theorem expectedTotal (hp : posted m π) (T : ℕ)
    (hi : ∀ᵐ path ∂m.F, finiteSteps m π path T) :
    (∫ path, trajectory m π path cash T [] ∂m.F) = revenue m π T true := by
  rw [realized]
  apply integral_congr_ae
  filter_upwards [hi] with path h
  simp only [fullPath m π path hp T h,cash,zero_add]
#print axioms partition
#print axioms addCash
#print axioms fullPath
#print axioms expectedTotal
end Search518
end


noncomputable section
namespace Search518
open MeasureTheory Set
variable {n d : ℕ} {E : Type}
-- Families indexed by all fixed environments. At any common feasible
-- history the distribution must agree, not just the mean posted price.
def shared (π : E → Rule n d) :=
  ∀ e f (z : List (Context n d)) (h : List (Report n)), z.length = h.length + 1 → π e z h = π f z h

theorem lawExt (m : Market n d) (π ρ : Rule n d)
    (h : ∀ (z : List (Context n d)) (v : List (Report n)), z.length = v.length + 1 → π z v = ρ z v)
    (z : ℕ → Context n d) (T : ℕ) :
    ∀ v, run m π z true T v = run m ρ z true T v := by
  induction T with
  | zero => intro; rfl
  | succ T ih =>
    intro v
    have he := h ((List.range (v.length+1)).map z) v (by simp)
    simp only [run,ih,he]

theorem sameRevenue (m : Market n d) (π ρ : Rule n d)
    (h : ∀ (z : List (Context n d)) (v : List (Report n)), z.length = v.length + 1 → π z v = ρ z v) (T : ℕ) :
    revenue m π T true = revenue m ρ T false := by
  rw [← realized]
  unfold revenue
  simp only [lawExt m π ρ h]

def paper (m : E → Market n d) (T : ℕ) :=
  {v : E → ℝ | ∃ a : Rule n d, kernelMeasurable a ∧
    ∀ e, posted (m e) a ∧ revenue (m e) a T false = v e}
def manuscript (m : E → Market n d) (T : ℕ) :=
  {v : E → ℝ | ∃ a : E → Rule n d, shared a ∧
    ∀ e, kernelMeasurable (a e) ∧ posted (m e) (a e) ∧ revenue (m e) (a e) T true = v e}

theorem environments (m : E → Market n d) (T : ℕ) (base : E) :
    paper m T = manuscript m T := by
  ext v
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨fun _ => a,fun _ _ _ _ _ => rfl,fun e =>
      ⟨ha,(h e).1,(realized (m e) a T).trans (h e).2⟩⟩
  rintro ⟨a,hs,h⟩
  refine ⟨a base,(h base).1,?_⟩
  intro e
  constructor
  · intro z v hz
    rw [← hs e base z v hz]
    exact (h e).2.1 _ _ hz
  exact (sameRevenue (m e) _ _ (hs e base) T).symm.trans (h e).2.2

theorem fixedEnvironment (m : E → Market n d) (T : ℕ) (e : E) :
    sSup ((fun v => v e) '' paper m T) = sSup ((fun v => v e) '' manuscript m T) := by
  rw [environments m T e]
#print axioms lawExt
#print axioms sameRevenue
#print axioms environments
#print axioms fixedEnvironment
end Search518
end



namespace Search518
open Set MeasureTheory
variable {n d : ℕ} {E V : Type}
-- The true classes are nonempty, and the class labels may be recovered
-- without furnishing them to a policy. The distance may be the Euclidean
-- distance on full parameter vectors, including willingness to pay.
def clustered (v : Fin n → V) (D : V → V → ℝ) (γ : ℝ) :=
  ∃ C : Set (Set (Fin n)), (∀ s ∈ C, s.Nonempty) ∧
    (∀ j, ∃! s, s ∈ C ∧ j ∈ s) ∧
    (∀ s ∈ C, ∀ i ∈ s, ∀ j ∈ s, v i = v j) ∧
    ∀ s ∈ C, ∀ t ∈ C, s ≠ t → ∀ i ∈ s, ∀ j ∈ t, γ ≤ D (v i) (v j)
theorem recoverClusters (v : Fin n → V) (D : V → V → ℝ) (γ : ℝ) :
    clustered v D γ ↔ ∀ i j, v i = v j ∨ γ ≤ D (v i) (v j) := by
  constructor
  · rintro ⟨C,_,hu,hs,hd⟩ i j
    obtain ⟨s,⟨hc,hi⟩,_⟩ := hu i
    obtain ⟨t,⟨ht,hj⟩,_⟩ := hu j
    by_cases he : s = t
    · subst t; exact Or.inl (hs s hc i hi j hj)
    exact Or.inr (hd s hc t ht he i hi j hj)
  intro h
  let c := fun i => {j | v j = v i}
  refine ⟨range c,?_,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,rfl⟩
  · intro i
    refine ⟨c i,⟨⟨i,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨⟨k,rfl⟩,hk⟩
    change v i = v k at hk
    simp only [c,hk]
  · rintro _ ⟨k,rfl⟩ i hi j hj
    exact Eq.trans hi (Eq.symm hj)
  rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ he i hi j hj
  rcases h i j with h'|h'
  · have e : v k = v l := Eq.trans (Eq.symm hi) (h'.trans hj)
    exact (he (by simp only [c,e])).elim
  exact h'
-- Retain the input family, and do not reveal the latent partition by
-- selecting different, environment-specific price distributions.
theorem clusterOptimization (m : E → Market n d) (T : ℕ) (e : E)
    (v : E → Fin n → V) (D : V → V → ℝ) (γ : ℝ) :
    {r | (∀ f, clustered (v f) D γ) ∧ r ∈ (fun u => u e) '' paper m T} =
    {r | (∀ f i j, v f i = v f j ∨ γ ≤ D (v f i) (v f j)) ∧
      r ∈ (fun u => u e) '' manuscript m T} := by
  simp only [recoverClusters,environments m T e]
#print axioms recoverClusters
#print axioms clusterOptimization
end Search518
