import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/- General policy only. Complete 2 x 2 bipartite network, two independent
Poisson arrival streams of rate 1, service rates 2, capacity margin 1.
All reward laws Bernoulli(1/2). Server i serves only type i, FCFS.
Every customer must wait one deterministic time unit before selection.
The eligible queue is exactly the ordinary M/M/1 queue shifted by one.
Arrivals and potential service ticks have combined rate 3. At each tick
an arrival occurs with probability 1/3, a potential service with 2/3.
The update of tail probabilities is valid even for an empty queue. -/
namespace WaitingTimer
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def tail : ℕ → ℕ → ℝ
 | 0,k => if k=0 then 1 else 0
 | _+1,0 => 1
 | n+1,k+1 => (tail n k + 2 * tail n (k+2))/3

theorem bounds (n k : ℕ) : 0 ≤ tail n k ∧ tail n k ≤ (1/2 : ℝ)^k := by
  induction n generalizing k with
  | zero =>
    cases k
    · norm_num [tail]
    · simp [tail]
  | succ n ih =>
    cases k with
    | zero => norm_num [tail]
    | succ k =>
      rw [tail]
      obtain ⟨a,b⟩ := ih k
      obtain ⟨c,d⟩ := ih (k+2)
      rw [pow_add] at d
      rw [pow_succ]
      constructor <;> linarith

theorem increasing (n k : ℕ) : tail n k ≤ tail (n+1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      rw [tail,if_neg (Nat.succ_ne_zero k)]
      exact (bounds _ _).1
  | succ n ih =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      change (tail n k + 2*tail n (k+2))/3 ≤ (tail (n+1) k + 2*tail (n+1) (k+2))/3
      linarith [ih k,ih (k+2)]

/-- Conditional mean number in system given n ticks. -/
def mean (n : ℕ) := ∑ k ∈ range n, tail n (k+1)

theorem meanBounds (n : ℕ) : 0 ≤ mean n ∧ mean n ≤ 1 := by
  constructor
  · exact sum_nonneg (fun k _ => (bounds n (k+1)).1)
  · have geo : (∑ k ∈ range n, (1/2:ℝ)^(k+1)) = 1 - (1/2:ℝ)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih,pow_succ]
        ring
    calc
      mean n ≤ ∑ k ∈ range n, (1/2:ℝ)^(k+1) :=
        sum_le_sum (fun k _ => (bounds n (k+1)).2)
      _ ≤ 1 := by rw [geo]; exact sub_le_self _ (by positivity)

theorem meanMono : Monotone mean := by
  apply monotone_nat_of_le_succ
  intro n
  unfold mean
  rw [sum_range_succ]
  exact le_trans (sum_le_sum (fun k _ => increasing n (k+1)))
    (le_add_of_nonneg_right (bounds (n+1) (n+1)).1)

/- No stationarity or convergence assumption is made on the queue.
This proof applies in particular to the rate-three Poisson clock. -/
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (N : ℝ → Ω → ℕ)

def backlog (t : ℝ) : ℝ :=
  min t 1 + ∫ ω, mean (N (max 0 (t-1)) ω) ∂P

theorem regular (meas : ∀ t, Measurable (N t)) (t : ℝ) :
    Integrable (fun ω => mean (N t ω)) P := by
  have hm : Measurable mean := measurable_of_countable _
  refine (integrable_const (1:ℝ)).mono' ((hm.comp (meas t)).aestronglyMeasurable) ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (meanBounds _).1]
  exact (meanBounds _).2

theorem stable (meas : ∀ t, Measurable (N t)) (ticks : ∀ ω, Monotone (fun t => N t ω)) :
    ∃ L : ℝ, L ≤ 2 ∧ Tendsto (backlog P N) atTop (𝓝 L) := by
  have mono : Monotone (backlog P N) := by
    intro t s h
    refine add_le_add (min_le_min h le_rfl)
      (integral_mono (regular P N meas _) (regular P N meas _) ?_)
    exact fun ω => meanMono (ticks ω (max_le_max le_rfl (sub_le_sub_right h 1)))
  have bound : ∀ t, backlog P N t ≤ 2 := by
    intro t
    have hi := integral_mono (regular P N meas (max 0 (t-1))) (integrable_const (1:ℝ))
      (fun ω => (meanBounds _).2)
    simp at hi
    unfold backlog
    linarith [min_le_right t (1:ℝ)]
  exact ⟨_,ciSup_le bound,tendsto_atTop_ciSup mono
    ⟨2,by rintro _ ⟨t,rfl⟩; exact bound t⟩⟩

theorem capacity (t : ℝ) (ht : 0 ≤ t) :
    t - backlog P N t ≤ t * (2-1) := by
  have h : 0 ≤ backlog P N t := add_nonneg (le_min ht zero_le_one)
    (integral_nonneg (fun _ => (meanBounds _).1))
  linarith

/-- Both streams together have rate two. With positive probability
there is exactly one arrival in (0,1] and none in (1,2]. -/
theorem witnessMass : 0 < poissonPMFReal 2 1 * poissonPMFReal 2 0 :=
  mul_pos (poissonPMFReal_pos (by norm_num)) (poissonPMFReal_pos (by norm_num))

/-- If the only arrival is at a and no service has begun earlier,
there can be no completion by its start a+1. No simultaneous event
or previous-state convention enters this contradiction. -/
theorem notAnEvent (a : ℝ) (ha : 0 < a) (hb : a ≤ 1)
    (arrived completed : ℝ → Prop)
    (single : ∀ t, 0 < t → t ≤ 2 → arrived t → t = a)
    (positiveService : ∀ t, completed t → a+1 < t) :
    ¬ (arrived (a+1) ∨ completed (a+1)) := by
  rintro (h|h)
  · linarith [single (a+1) (by linarith) (by linarith) h]
  · exact (lt_irrefl _ (positiveService _ h))

end
end WaitingTimer
#print axioms WaitingTimer.stable
#print axioms WaitingTimer.capacity
#print axioms WaitingTimer.witnessMass
#print axioms WaitingTimer.notAnEvent

noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace TimedPolicy
open WaitingTimer
def hit (gap : ℝ → ℕ → ℕ → ℝ) (w : ℝ) (i j : ℕ) :=
  ∑ k ∈ Finset.range (j+1), gap w i k
theorem excluded (p : GParam) (d : GInput p) (freeArg0 : (Nat)) (freeArg1 : (ℝ)) (freeArg2 : ((Fin freeArg0) → (ℝ))) (freeArg3 : ((Fin (LearningQueues.Parameter.order p)) → ((Fin freeArg0) → (ℝ)))) (freeArg4 : (Set ((Nat) → (ℝ)))) (freeArg5 : ((Fin (LearningQueues.Parameter.order p)) → ((Fin freeArg0) → ((Nat) → (ℝ))))) (freeArg6 : ((ℝ) → ((Nat) → ((Nat) → (ℝ))))) (freeArg7 : ((ℝ) → ((Nat) → ((Nat) → ((Nat) → (Nat)))))) (freeArg8 : ((ℝ) → (ℝ))) (freeArg9 : (Bool)) (freeArg10 : (Bool)) (freeArg11 : (Bool)) (freeArg12 : (Bool)) (freeArg13 : (Bool)) (y : (((ℝ) → ((Nat) → ((Nat) → ((ℝ) × ((Nat) × (Nat)))))) × ((ℝ) → (((Nat) → ((Nat) → ((Nat) → (ℝ)))) → ((Nat) → ((Nat) × (Nat))))))) (v : (ℝ))
 (w a : ℝ) (hw : 0 ≤ w ∧ w < 1) (ha : 0 < a) (hb : a ≤ 1)
 (i j : ℕ) (hi : i < freeArg0) (timer : (y.1 w i j).1 = a+1)
 (single : ∀ r < p.order, ∀ k, hit freeArg6 w r k ≠ a+1)
 (completion : ∀ r < freeArg0, ∀ k, 0 < (y.1 w r k).1 →
     (y.1 w r k).1 + freeArg6 w (p.order + r) k ≠ a+1) :
 ¬ submittedPairs p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 y v := by
  rintro ⟨x,h,rfl,_⟩
  have hj := (h.2.1 w hw i hi j).2
  have hpos : 0 < (x.1 w i j).1 := by
    change (x.1 w i j).1 = a+1 at timer
    linarith
  change (x.1 w i j).1 = a+1 at timer
  rcases (hj hpos).2.2.2.2 with ⟨r,k,hr,he⟩ | ⟨r,k,hr,hs,he⟩
  · exact single r hr k (he.trans timer)
  · exact completion r hr k hs (he.trans timer)
abbrev Raw := (ℝ → ℕ → ℕ → ℝ × ℕ × ℕ) × (ℝ → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ × ℕ)
def zeroAction (x : Raw) (b : ℕ) : Raw :=
  (x.1,fun t => if t=0 then fun _ _ => (b,0) else x.2 t)
variable (p : GParam) (d : GInput p) (freeArg0 : (Nat)) (freeArg1 : (ℝ)) (freeArg2 : ((Fin freeArg0) → (ℝ))) (freeArg3 : ((Fin (LearningQueues.Parameter.order p)) → ((Fin freeArg0) → (ℝ)))) (freeArg4 : (Set ((Nat) → (ℝ)))) (freeArg5 : ((Fin (LearningQueues.Parameter.order p)) → ((Fin freeArg0) → ((Nat) → (ℝ))))) (freeArg6 : ((ℝ) → ((Nat) → ((Nat) → (ℝ))))) (freeArg7 : ((ℝ) → ((Nat) → ((Nat) → ((Nat) → (Nat)))))) (freeArg8 : ((ℝ) → (ℝ))) (freeArg9 : (Bool)) (freeArg10 : (Bool)) (freeArg11 : (Bool)) (freeArg12 : (Bool)) (freeArg13 : (Bool))
theorem retain (x : Raw) (b : ℕ) (h : feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x) :
  feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 (zeroAction x b) := by
  refine ⟨⟨h.1.1,?_⟩,h.2.1,?_,h.2.2.2⟩
  · exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const h.1.2
  · intro _ _ _ _ w t hs
    have hn := ne_of_gt hs.2.2.1
    simp only [zeroAction,if_neg hn]
    exact h.2.2.1 w t hs
theorem notInjective
 (x : Raw) (h : feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x)
 (toFlow : Raw → GPlan p)
 (preserve : ∀ y, feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 y → (WholeReference.model p).feasible d (toFlow y)) :
 ¬ Set.InjOn toFlow {y | feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 y} := by
  intro hinj
  have h0 := retain p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x 0 h
  have h1 := retain p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x 1 h
  have eq := hinj h0 h1 (LearningQueues.physicalLimitUnique (preserve _ h0) (preserve _ h1))
  have clash := congrArg (fun u : Raw => (u.2 0 (fun _ _ _ => 0) 0).1) eq
  simp [zeroAction] at clash
/-- If a comparison preserves the complete typed observations on feasible
outputs, the two plan sets agree iff they are both empty. -/
theorem emptyCriterion :
 (∃ f : Raw → GPlan p, Set.InjOn f {x | feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x} ∧
    ∀ y, (WholeReference.model p).feasible d y ↔
      ∃ x, feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x ∧ f x = y) ↔
 ((¬ ∃ x, feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x) ∧
  (¬ ∃ y, (WholeReference.model p).feasible d y)) := by
  constructor
  · rintro ⟨f,inj,heq⟩
    have no : ¬ ∃ x, feasibleRows p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x := by
      rintro ⟨x,hx⟩
      exact notInjective p d freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x hx f
        (fun y hy => (heq _).mpr ⟨_,hy,rfl⟩) inj
    refine ⟨no,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,h,_⟩ := (heq y).mp hy
    exact no ⟨x,h⟩
  · rintro ⟨a,b⟩
    refine ⟨fun _ _ _ => 0,?_,?_⟩
    · intro x hx
      exact False.elim (a ⟨x,hx⟩)
    · intro y
      exact ⟨fun h => False.elim (b ⟨y,h⟩),fun ⟨x,h,_⟩ => False.elim (a ⟨x,h⟩)⟩

abbrev History := ℕ → ℕ → ℕ → ℝ
def fromMatrix (x : GPlan p) : History :=
  fun i j _ => if hi : i < p.order then if hj : j < p.order then
    x ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
def toMatrix (p : GParam) (h : History) : GPlan p := fun i j => h i.val j.val 0
theorem restore (x : GPlan p) : toMatrix p (fromMatrix p x) = x := by
  funext i j; simp [fromMatrix,toMatrix]

/-- The type-level API cannot encode every raw strategy into a finite
rate matrix with a left inverse. This does not assert nonempty feasibility. -/
theorem noCompleteEncoding (encode : Raw → GPlan p) (decode : GPlan p → Raw) :
  ¬ Function.LeftInverse decode encode := by
  intro h
  let z : Raw := (fun _ _ _ => (0,0,0),fun _ u _ =>
      ((decode (toMatrix p u) |>.2 0 u 0 |>.1)+1,0))
  have he := congrArg (fun x : Raw => (x.2 0 (fromMatrix p (encode z)) 0).1) (h z)
  change (decode (encode z) |>.2 0 (fromMatrix p (encode z)) 0 |>.1) =
    (decode (toMatrix p (fromMatrix p (encode z))) |>.2 0 (fromMatrix p (encode z)) 0 |>.1)+1 at he
  rw [restore] at he
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) he
end TimedPolicy
#print axioms TimedPolicy.emptyCriterion
#print axioms TimedPolicy.noCompleteEncoding
#print axioms TimedPolicy.retain
#print axioms TimedPolicy.notInjective
#print axioms TimedPolicy.excluded

theorem extensionWitness :
  ∀ p : GParam, ∀ encode : ((ℝ → ℕ → ℕ → ℝ × ℕ × ℕ) × (ℝ → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ × ℕ)) → GPlan p, ∀ decode : GPlan p → ((ℝ → ℕ → ℕ → ℝ × ℕ × ℕ) × (ℝ → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ × ℕ)), ¬ Function.LeftInverse decode encode :=
  TimedPolicy.noCompleteEncoding
#print axioms extensionWitness
