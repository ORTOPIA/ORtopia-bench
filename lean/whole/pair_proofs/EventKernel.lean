import PlanGraph
import Submission
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Data.Real.Cardinality
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
open WholeReference PlanGraph MeasureTheory
open scoped BigOperators
namespace Clocks59
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- One type, positive arrival and abandonment rates. Zero rewards isolate the
-- feasibility issue. At every chronological absolute time this policy idles.
-- It is still a probability distribution on actions at every other argument.
def P : Parameter := ⟨1⟩
def D : Input P := ⟨fun _ => 1,fun _ => 1,fun _ _ => 0⟩
def idle : Action P := fun _ _ => 0
def two : Action P := fun _ _ => 2

def act (n : ℕ) (h : Fin n → Step P) (e : Event P) : Action P :=
  if ∀ i, (h i).1.1 < e.1 then idle else two

def pi : Plan P :=
  ⟨fun n h e a => if a = act n h e then 1 else 0⟩

theorem normalized (n : ℕ) (h : Fin n → Step P) (e : Event P) :
    (∑' a, pi.probability n h e a) = 1 := by
  simp [pi]

def append (n : ℕ) (h : Fin n → Step P) (e : Event P) (a : Action P) :
    Fin (n+1) → Step P :=
  Fin.snoc h (e,a)

def beforeTime (n : ℕ) (h : Fin n → Step P) (t : ℝ) : Prop :=
  ∀ i, (h i).1.1 ≤ t

theorem appendBefore (n : ℕ) (h : Fin n → Step P) (e : Event P) (a : Action P)
    (he : ∀ i, (h i).1.1 < e.1) : beforeTime (n+1) (append n h e a) e.1 := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [append]
  · simpa [append] using (he j).le

-- Conditional zero rewards, with the only invariant needed for chronological
-- extension. The candidate requires forward closure for all feasible actions.
def X : (submitted P).Raw D :=
  (pi, append, fun n h t _ => (beforeTime n h t, fun _ _ => 0))

theorem submittedFeasible : (submitted P).feasible D X := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n h e a
    simp [X,append]
  · exact fun i => Fin.elim0 i
  · intro used n h t z history u i b event
    let e : Event P := (u,i,b)
    have early : ∀ j, (h j).1.1 < e.1 := fun j => lt_of_le_of_lt (history j) event.1
    have ha : act n h e = idle := if_pos early
    refine ⟨normalized n h e,?_⟩
    intro a
    refine ⟨?_,?_,fun _ => appendBefore n h e a early⟩
    · change 0 ≤ pi.probability n h e a
      simp only [pi]
      split <;> simp
    · intro bad
      change pi.probability n h e a = 0
      unfold pi
      simp only [ha]
      by_cases h0 : a = idle
      · subst a
        exfalso
        apply bad
        simp [used,idle]
      · exact if_neg h0
  · simp [X,D]

-- In the reference the path records *holding times*, as in its cumulative
-- epoch definition. The first two events can be arrivals after delays 2,1.
-- The two observed event coordinates then decrease despite the physical
-- epochs 2,3 increasing. A raw identity map asks this policy for two pairs
-- out of just two people, which no reference run can permit.
def path : Path P := fun j => ((if j = 0 then 2 else 1, (0 : Fin 1), true), idle)

theorem noRun (r : Run P) (h : (model P).feasible D r) (same : r.policy = pi) : False := by
  have row := (h.2.2.1 1 path).1 two
  have late : ¬ ∀ i : Fin 1, (path i.val).1.1 < (path 1).1.1 := by
    intro all
    have lt : (2 : ℝ) < 1 := all 0
    have h12 : (1 : ℝ) ≤ 1 + 1 := le_add_of_nonneg_right zero_le_one
    rw [one_add_one_eq_two] at h12
    exact (not_lt.mpr h12) lt
  have pos : 0 < r.policy.probability 1 (fun i => path i.val) (path 1).1 two := by
    rw [same]
    have ha : act 1 (fun i => path i.val) (path 1).1 = two := if_neg late
    simp only [pi,ha,if_true,zero_lt_one]
  have bound := (row.2 pos).1 (0 : Fin 1)
  have impossible : 2 * 2 ≤ 2 :=
    le_trans (le_trans (Nat.le_add_right (2*2) _) (Nat.le_add_right _ _))
      (le_trans bound (Nat.succ_le_succ (Nat.sub_le 1 _)))
  exact (by decide : ¬ 2 * 2 ≤ 2) impossible

theorem separation :
    ¬ ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro all
  refine candOnly (a := model P) (b := submitted P) D X ?_ submittedFeasible ?_ (all P)
  · exact ⟨Nat.zero_lt_succ _,fun _ => ⟨zero_lt_one,zero_lt_one⟩,fun _ _ => rfl⟩
  · rintro ⟨r,hr,hp,_⟩
    exact noRun r hr hp

end
end Clocks59
#print axioms Clocks59.normalized
#print axioms Clocks59.submittedFeasible
#print axioms Clocks59.noRun
#print axioms Clocks59.separation



set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800
open WholeReference PlanGraph MeasureTheory Cardinal
open scoped BigOperators Cardinal
namespace ClockAligned
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- A history has n completed events. Prefix k uses its first k entries.
variable {p : Parameter} {n : ℕ}

def lastTime (h : Fin n → Step p) : ℕ → ℝ
  | 0 => 0
  | k+1 => if b : k < n then (h ⟨k,b⟩).1.1 else 0

theorem atTime (h : Fin n → Step p) (k : ℕ) (a : k < n) :
    lastTime h (k+1) = (h ⟨k,a⟩).1.1 := by
  exact dif_pos a

def elapsed (h : Fin n → Step p) : ℕ → ℝ
  | 0 => 0
  | k+1 => elapsed h k + lastTime h (k+1)

def cumulative (h : Fin n → Step p) (i : Fin n) : Step p :=
  ((elapsed h (i.val+1), (h i).1.2), (h i).2)

def differences (h : Fin n → Step p) (i : Fin n) : Step p :=
  (((h i).1.1 - lastTime h i.val, (h i).1.2), (h i).2)

theorem endCumulative (h : Fin n → Step p) (k : ℕ) (bound : k ≤ n) :
    lastTime (cumulative h) k = elapsed h k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [atTime (cumulative h) k bound]
    rfl

theorem elapsedDifferences (h : Fin n → Step p) (k : ℕ) (bound : k ≤ n) :
    elapsed (differences h) k = lastTime h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : k < n := bound
    rw [elapsed, ih a.le, atTime (differences h) k a, atTime h k a]
    exact add_sub_cancel _ _

theorem dc (h : Fin n → Step p) : differences (cumulative h) = h := by
  funext i
  simp only [differences, cumulative, endCumulative h i.val i.isLt.le, elapsed,
    atTime h i.val i.isLt, add_sub_cancel_left]

theorem cd (h : Fin n → Step p) : cumulative (differences h) = h := by
  funext i
  simp only [cumulative, differences, elapsedDifferences h (i.val+1) i.isLt,
    atTime h i.val i.isLt]

-- Only the first component of each event changes. Neither action labels
-- nor the observed tag, decision probabilities or objective are edited.
def toHolding (a : Plan p) : Plan p :=
  ⟨fun n h e => a.probability n (cumulative h) (elapsed h n + e.1,e.2)⟩

def toAbsolute (a : Plan p) : Plan p :=
  ⟨fun n h e => a.probability n (differences h) (e.1 - lastTime h n,e.2)⟩

theorem invertHolding (a : Plan p) : toAbsolute (toHolding a) = a := by
  cases a with
  | mk f =>
    apply congrArg Plan.mk
    funext n h e
    simp only [toAbsolute,toHolding,cd,elapsedDifferences h n le_rfl,add_sub_cancel]

theorem invertAbsolute (a : Plan p) : toHolding (toAbsolute a) = a := by
  cases a with
  | mk f =>
    apply congrArg Plan.mk
    funext n h e
    simp only [toAbsolute,toHolding,dc,endCumulative h n le_rfl,add_sub_cancel_left]

def aligned (p : GParam) :=
  { submitted p with observe := fun d x => toHolding ((submitted p).observe d x) }

-- A countably generated real Borel space has at most continuum many
-- measurable sets. Its full powerset strictly exceeds that bound.
theorem missingBorel : ∃ A : Set ℝ, ¬MeasurableSet A := by
  obtain ⟨b,hb,eq⟩ :=
    MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := ℝ)
  haveI : Countable b := hb.to_subtype
  have bound := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := b) (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
  rw [← eq] at bound
  by_contra none
  have all : {A : Set ℝ | MeasurableSet A} = Set.univ := by
    exact Set.eq_univ_of_forall (fun A => Classical.byContradiction (fun h => none ⟨A,h⟩))
  rw [all,Cardinal.mk_univ,Cardinal.mk_set,Cardinal.mk_real] at bound
  exact (not_le.mpr (Cardinal.cantor _)) bound


-- On the one-type, unit-rate, zero-reward instance, waiting and making
-- one pair are both possible at the second consecutive arrival, after
-- electing to wait at the first. The policy idles in all other cases.
abbrev P : Parameter := ⟨1⟩
def D : Input P := ⟨fun _ => 1, fun _ => 1, fun _ _ => 0⟩
def idle : Action P := fun _ _ => 0
def matchOne : Action P := fun _ _ => 1

def priorArrival {m : ℕ} (h : Fin m → Step P) : Prop :=
  ∃ i : Fin m, m = 1 ∧ (h i).1.2.2 = true ∧ (h i).2 = idle

def valid {m : ℕ} (h : Fin m → Step P) (z : Count P) : Prop :=
  priorArrival h → ∀ i, 0 < z i

def append (m : ℕ) (h : Fin m → Step P) (e : Event P) (a : Action P) :
    Fin (m+1) → Step P := Fin.snoc h (e,a)

def choose (A : Set ℝ) (m : ℕ) (h : Fin m → Step P) (e : Event P) : Action P :=
  if priorArrival h ∧ e.2.2 = true ∧ Real.log (e.1 - lastTime h m) ∈ A
    then matchOne else idle

def policy (A : Set ℝ) : Plan P :=
  ⟨fun m h e a => if a = choose A m h e then 1 else 0⟩

theorem normalized (A : Set ℝ) (m : ℕ) (h : Fin m → Step P) (e : Event P) :
    (∑' a, (policy A).probability m h e a) = 1 := by simp [policy]

-- The conditional expectations vanish because every reward is zero.
def X (A : Set ℝ) : (submitted P).Raw D :=
  (policy A, append, fun _ h _ z => (valid h z, fun _ _ => 0))

theorem feasible (A : Set ℝ) : (submitted P).feasible D (X A) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m h e a
    simp [X,append]
  · rintro ⟨i,_⟩
    exact Fin.elim0 i
  · intro used m h t z history u i b _event
    let e : Event P := (u,i,b)
    refine ⟨normalized A m h e,?_⟩
    intro a
    refine ⟨?_,?_,?_⟩
    · change 0 ≤ (policy A).probability m h e a
      simp only [policy]
      split <;> simp
    · intro bad
      change (policy A).probability m h e a = 0
      by_cases hx : a = choose A m h e
      · subst a
        exfalso
        apply bad
        have eq (k l : I P) : k = l := Subsingleton.elim k l
        by_cases yes : priorArrival h ∧ e.2.2 = true ∧ Real.log (e.1 - lastTime h m) ∈ A
        · have action : choose A m h e = matchOne := if_pos yes
          have hb : b = true := yes.2.1
          have hz : 0 < z i := history yes.1 i
          rw [action]
          constructor
          · intro k l hkl
            exact False.elim ((lt_irrefl k) ((eq l k) ▸ hkl))
          · intro k
            rw [eq k i]
            have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
            simp [used,matchOne,hb,P,hi]
            rw [hi] at hz
            omega
        · have action : choose A m h e = idle := if_neg yes
          rw [action]
          simp [idle,used]
      · exact if_neg hx
    · intro _ok
      rintro ⟨j,hm,hb,ha⟩ k
      have h0 : m = 0 := Nat.succ.inj hm
      subst m
      have hj : j = Fin.last 0 := Subsingleton.elim _ _
      change (append 0 h (u,i,b) a j).1.2.2 = true at hb
      change (append 0 h (u,i,b) a j).2 = idle at ha
      rw [hj, append, Fin.snoc_last] at hb ha
      change b = true at hb
      change a = idle at ha
      subst b
      subst a
      have hk : k = i := Subsingleton.elim _ _
      rw [hk]
      simp [used,idle]
  · simp [X,D]


-- Actual two-arrival histories, parametrized by a positive first arrival
-- time t and a positive second holding time u. The first action is idle.
def arrival (u : ℝ) : Event P := (u, (0 : Fin 1), true)
def first (t : ℝ) : Fin 1 → Step P := fun _ => (arrival t, idle)
def second (q : Plan P) (t u : ℝ) : ℝ :=
  q.probability 1 (first t) (arrival u) matchOne

theorem firstWaits (A : Set ℝ) (h : Fin 0 → Step P) (t : ℝ) :
    (toHolding (policy A)).probability 0 h (arrival t) idle = 1 := by
  have h0 : ¬priorArrival (cumulative h) := by
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  simp [toHolding,policy,choose,h0]

theorem encodedSecond (A : Set ℝ) (t x : ℝ) :
    second (toHolding (policy A)) t (Real.exp x) = if x ∈ A then 1 else 0 := by
  have ok : priorArrival (cumulative (first t)) :=
    ⟨(0 : Fin 1), rfl, rfl, rfl⟩
  have ne : matchOne ≠ idle := by
    intro h
    have eq : (1 : ℕ) = 0 := congrArg (fun a : Action P => a (0 : Fin 1) (0 : Fin 1)) h
    exact Nat.one_ne_zero eq
  simp only [second,toHolding,policy,choose,ok,endCumulative (first t) 1 le_rfl,
    add_sub_cancel_left,Real.log_exp, true_and]
  by_cases h : x ∈ A <;> simp [arrival,h,ne]

-- Any admissible reference law has a Borel action kernel. Pull back just
-- the decision for these two arrivals. Agreement at every positive delay
-- would already make A Borel, independently of payoffs or any later action.
theorem noAgreement (A : Set ℝ) (hA : ¬MeasurableSet A)
    (r : Run P) (hr : (model P).feasible D r) (t : ℝ) :
    ¬ ∀ u : ℝ, 0 < u →
        second r.policy t u = second (toHolding (policy A)) t u := by
  intro agreement
  have maps : Measurable (fun x : ℝ => (first t, arrival (Real.exp x))) :=
    measurable_const.prod_mk (Real.measurable_exp.prod_mk measurable_const)
  have kernel : Measurable (fun x : ℝ => second r.policy t (Real.exp x)) :=
    (hr.2.1 1 matchOne).comp maps
  have equal : (fun x : ℝ => second r.policy t (Real.exp x)) ⁻¹' {1} = A := by
    ext x
    rw [Set.mem_preimage,Set.mem_singleton_iff]
    rw [agreement (Real.exp x) (Real.exp_pos x),encodedSecond]
    by_cases h : x ∈ A <;> simp [h]
  apply hA
  rw [← equal]
  exact kernel (measurableSet_singleton 1)

theorem accepted : (model P).accepts D :=
  ⟨Nat.zero_lt_succ _,fun _ => ⟨zero_lt_one,zero_lt_one⟩,fun _ _ => rfl⟩

theorem physicalGap :
    ∃ y : (aligned P).Raw D, (aligned P).feasible D y ∧
      (∀ (h : Fin 0 → Step P) (t : ℝ), 0 < t →
        ((aligned P).observe D y).probability 0 h (arrival t) idle = 1) ∧
      ∀ r : Run P, (model P).feasible D r → ∀ t : ℝ, 0 < t →
        ¬ ∀ u : ℝ, 0 < u →
          second r.policy t u = second ((aligned P).observe D y) t u := by
  obtain ⟨A,hA⟩ := missingBorel
  exact ⟨X A, feasible A, fun h t _ => firstWaits A h t,
    fun r hr t _ => noAgreement A hA r hr t⟩

theorem separation : ¬ ∀ p : GParam,
    PlanGraph.Equivalent (WholeReference.model p) (aligned p) := by
  intro all
  obtain ⟨y,hy,_,gap⟩ := physicalGap
  refine candOnly (a := model P) (b := aligned P) D y accepted hy ?_ (all P)
  rintro ⟨r,hr,hp,_⟩
  change r.policy = (aligned P).observe D y at hp
  apply gap r hr 1 zero_lt_one
  intro u _
  rw [hp]

end
end ClockAligned
#print axioms ClockAligned.invertHolding
#print axioms ClockAligned.invertAbsolute
#print axioms ClockAligned.missingBorel
#print axioms ClockAligned.normalized
#print axioms ClockAligned.feasible
#print axioms ClockAligned.firstWaits
#print axioms ClockAligned.encodedSecond
#print axioms ClockAligned.noAgreement
#print axioms ClockAligned.accepted
#print axioms ClockAligned.physicalGap
#print axioms ClockAligned.separation



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ClockLaw
noncomputable section
open WholeReference PlanGraph MeasureTheory ClockAligned

-- The countable action kernel needs a measurable coordinate for each action.
-- This is the measurability clause of the original probability-law contract.
def Kernel {p : Parameter} (q : Plan p) : Prop :=
  ∀ n a, Measurable (fun z : (Fin n → Step p) × Event p => q.probability n z.1 z.2 a)

variable {p : Parameter} {n : ℕ}
abbrev Hist (p : Parameter) (n : ℕ) := Fin n → Step p

theorem measurableLast (k : ℕ) :
    Measurable (fun h : Hist p n => lastTime h k) := by
  cases k with
  | zero => exact measurable_const
  | succ j =>
    by_cases hj : j < n
    · simp only [fun h : Hist p n => atTime h j hj]
      exact (measurable_pi_apply (⟨j,hj⟩ : Fin n)).fst.fst
    · have zero (h : Hist p n) : lastTime h (j+1) = 0 := dif_neg hj
      simp only [zero]
      exact measurable_const

theorem measurableSum (k : ℕ) :
    Measurable (fun h : Hist p n => elapsed h k) := by
  induction k with
  | zero => exact measurable_const
  | succ j ih => exact ih.add (measurableLast (j+1))

theorem measurableCumulative :
    Measurable (cumulative : Hist p n → Hist p n) := by
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun a : Hist p n => a i) := measurable_pi_apply i
  exact ((measurableSum (i.val+1)).prod_mk h.fst.snd).prod_mk h.snd

theorem measurableDifferences :
    Measurable (differences : Hist p n → Hist p n) := by
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun a : Hist p n => a i) := measurable_pi_apply i
  exact ((h.fst.fst.sub (measurableLast i.val)).prod_mk h.fst.snd).prod_mk h.snd

theorem toHoldingKernel (q : Plan p) (h : Kernel q) : Kernel (toHolding q) := by
  intro n a
  have e : Measurable (fun z : Hist p n × Event p => z.2) := measurable_snd
  exact (h n a).comp ((measurableCumulative.comp measurable_fst).prod_mk
    ((((measurableSum n).comp measurable_fst).add e.fst).prod_mk e.snd))

theorem toAbsoluteKernel (q : Plan p) (h : Kernel q) : Kernel (toAbsolute q) := by
  intro n a
  have e : Measurable (fun z : Hist p n × Event p => z.2) := measurable_snd
  exact (h n a).comp ((measurableDifferences.comp measurable_fst).prod_mk
    ((e.fst.sub ((measurableLast n).comp measurable_fst)).prod_mk e.snd))

theorem invariant (q : Plan p) : Kernel (toHolding q) ↔ Kernel q := by
  refine ⟨fun h => ?_, toHoldingKernel q⟩
  simpa only [invertHolding] using toAbsoluteKernel _ h

theorem mandatory (d : Input p) (r : Run p) (hr : (model p).feasible d r) :
    Kernel r.policy := hr.2.1

-- Restrict only the feasible set. Every value, observed policy and
-- admissible input predicate remain exactly as they were after reindexing.
def corrected (p : GParam) :=
  { aligned p with feasible := fun d x =>
     (submitted p).feasible d x ∧ Kernel ((submitted p).observe d x) }

-- This restriction never removes any plan–value pair that a reference run
-- can match. No converse claim of full equality of the two models is made.
theorem keepsCommon (d : Input p) (q : Plan p) (v : ℝ)
    (ref : Reachable (model p) d q v) :
    Reachable (corrected p) d q v ↔ Reachable (aligned p) d q v := by
  constructor
  · rintro ⟨x,h,hp,hv⟩
    exact ⟨x,h.1,hp,hv⟩
  · rintro ⟨x,h,hp,hv⟩
    obtain ⟨r,hr,hq,_⟩ := ref
    refine ⟨x,⟨h,?_⟩,hp,hv⟩
    apply (invariant _).mp
    change Kernel ((aligned p).observe d x)
    rw [hp,← hq]
    exact mandatory d r hr

theorem criterion (A : Set ℝ) (h : Kernel (policy A)) : MeasurableSet A := by
  have k := toHoldingKernel _ h
  have maps : Measurable (fun x : ℝ => (first 1, arrival (Real.exp x))) :=
    measurable_const.prod_mk (Real.measurable_exp.prod_mk measurable_const)
  have kernel : Measurable (fun x : ℝ => second (toHolding (policy A)) 1 (Real.exp x)) :=
    (k 1 matchOne).comp maps
  have eq : (fun x : ℝ => second (toHolding (policy A)) 1 (Real.exp x)) ⁻¹' {1} = A := by
    ext x
    rw [Set.mem_preimage,Set.mem_singleton_iff,encodedSecond]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [← eq]
  exact kernel (measurableSet_singleton 1)

theorem removed (A : Set ℝ) (h : ¬MeasurableSet A) :
    (aligned P).feasible D (X A) ∧ ¬(corrected P).feasible D (X A) :=
  ⟨feasible A, fun ok => h (criterion A ok.2)⟩

end
end ClockLaw

#print axioms ClockLaw.invariant
#print axioms ClockLaw.mandatory
#print axioms ClockLaw.keepsCommon
#print axioms ClockLaw.criterion
#print axioms ClockLaw.removed
