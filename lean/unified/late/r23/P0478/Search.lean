import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
namespace RailWitness
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
abbrev p : Parameter := ⟨1,1,1,1,1,0,0,0⟩
def d : Input p where
  component _ := 0
  initial _ := 1
  position _ := 5
  renewed _ := 0
  natural _ := 1
  renewal _ _ := 0
  deterioration _ _ z := z+1
  reference _ := 0
  limit _ := 1
  renewalCost _ := 1
  slow _ := 1/2
  fast _ := 1/2
  eta := 1/2
  costScale := 1
  crew := 0
  boundary k := k.val
  traffic _ := 1
  minSlot := 1
  timeGap := 1
  setup := 0
  slotFee := 1
  slotWeight := 1
  trackMin := 0
  trackMax := 10
  minLength := 1
  maxLength := 10
  geometryGap := 1
  onSpeed := 1
  offSpeed := 1
  startTime := 0
  stopTime := 0
  reward := 1
  feedback := 1

theorem legal : (model p).accepts d ∧ (submitted p).accepts d := by
  norm_num [model,submitted,d,p,C,U,Tariff,Fin.forall_fin_one,Fin.exists_fin_one]

theorem unschedulable (h : Strategic p) :
    ¬ highOK d d.initial h ∧ ¬ Benchmark.feasibleDay d d.initial h := by
  cases e : h 0 with
  | none =>
    have no (m) : ¬healthy d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [RenewalMaintenance.cond,e,avg,d,p,U,Finset.sum_const,Fin.sum_univ_one] at h1
    have no' (m) : ¬Benchmark.safe d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [Benchmark.state,e,avg,d,p,U,Finset.sum_const,Fin.sum_univ_one] at h1
    have prodOne (f : C p → ℝ) : (∏ c : C p, f c) = f 0 := Fin.prod_univ_one _
    constructor
    · intro ok
      have hh := ok.2
      rw [prodOne,if_neg (no false),if_neg (no true)] at hh
      norm_num [d] at hh
    · intro ok
      have hh := ok.2
      rw [prodOne,if_neg (no' false),if_neg (no' true)] at hh
      norm_num [d] at hh
  | some t =>
    have hh : 0 < (Finset.univ.filter fun c => h c = some t).card :=
      Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    exact ⟨fun ok => (not_le_of_gt hh) (ok.1 t), fun ok => (not_le_of_gt hh) (ok.1 t)⟩

-- The special benchmark reports an empty output on failure. The manuscript
-- rejects it. Neither produces an actual first-day operation.
theorem terminationOnly :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (model p).feasible d [] ∧ (∀ x, (model p).feasible d x → x = []) ∧
    ¬ ∃ x, (submitted p).feasible d x := by
  refine ⟨legal.1,legal.2,?_,?_,?_⟩
  · change ¬ ∃ h, highOK d d.initial h
    exact fun ⟨h,hh⟩ => (unschedulable h).1 hh
  · intro x hx
    cases x with
    | nil => rfl
    | cons a xs =>
      change execute d 1 d.initial (a::xs) at hx
      rw [execute] at hx
      exact False.elim ((unschedulable a.high).1 hx.1)
  · rintro ⟨x,hx⟩
    cases x with
    | nil => exact hx
    | cons a xs =>
      change Benchmark.run d 1 d.initial (a::xs) at hx
      rw [Benchmark.run] at hx
      exact (unschedulable a.high).2 hx.1

theorem zeroDenominator (r : ℝ) (hr : 0 ≤ r) :
    ¬ (0 : ℝ) / 0 > r ∧ ¬ (0 : ℝ) < 0 := by simp [hr]
#print axioms terminationOnly
#print axioms zeroDenominator
end
end RailWitness

-- Start of r23 mathematical audit
namespace R23Rail
noncomputable section
open RenewalMaintenance
open scoped BigOperators
variable {p : RenewalMaintenance.Parameter}

lemma dynamics (d : Input p) (w : Severity p) (h : Strategic p) (c : C p) (b : Bool) (n : ℕ) :
    Benchmark.state d w h c b n = RenewalMaintenance.cond d w h c b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Benchmark.state,RenewalMaintenance.cond,ih]

theorem scenario_test (d : Input p) (w : Severity p) (h : Strategic p) :
    (Benchmark.feasibleDay d w h ↔ highOK d w h) ∧
    Benchmark.table d w h = highCost d w h := by
  constructor
  · have hs : Benchmark.safe d w h = healthy d w h := by
      funext c b
      simp only [Benchmark.safe,healthy,dynamics]
    unfold Benchmark.feasibleDay highOK
    rw [hs]
  · simp only [Benchmark.table,highCost,dynamics,Finset.sum_add_distrib,Finset.mul_sum]

theorem all_scores (d : Input p) (w : Severity p) (a : RenewalMaintenance.Plan p) :
    Benchmark.scores d w a = values d w a := by
  induction a generalizing w with
  | nil => rfl
  | cons day rest ih =>
    rw [Benchmark.scores,values]
    dsimp only
    rw [(scenario_test d w day.high).2,ih]

-- The input-output comparison here is for schedules with one day per planned date.
-- Positivity and the size of the initial greedy representation are checked at
-- the reached severities only. Neither side's optimality is assumed.
def wellSized (d : Input p) : Severity p → RenewalMaintenance.Plan p → Prop
  | _,[] => True
  | w,a::as =>
    let us := eligibleSet d a.high
    (us ≠ ∅ → (greedy d p.units us).length ≤ p.extraClusters + 1 ∧
      0 ≤ ∑ u ∈ us, w u) ∧ wellSized d (nextSeverity d w a) as

theorem run (d : Input p) (w : Severity p) (a : RenewalMaintenance.Plan p)
    (hs : wellSized d w a) : Benchmark.run d a.length w a ↔ execute d a.length w a := by
  induction a generalizing w with
  | nil => simp only [List.length_nil,Benchmark.run,execute,iff_self]
  | cons day rest ih =>
    have size := hs.1
    have tail := ih (nextSeverity d w day) hs.2
    have safe (h : Strategic p) := (scenario_test d w h).1
    have table (h : Strategic p) := (scenario_test d w h).2
    simp only [List.length_cons,Benchmark.run,execute,tail,safe,table]
    by_cases he : eligibleSet d day.high = ∅
    · simp [he]
    · obtain ⟨hg,hn⟩ := size he
      have equiv : (0 < ∑ u ∈ eligibleSet d day.high, w u) ↔
          (∑ u ∈ eligibleSet d day.high, w u) ≠ 0 :=
        ⟨ne_of_gt,fun h => lt_of_le_of_ne hn (Ne.symm h)⟩
      simp only [if_neg he,equiv,hg,true_and]

theorem full_schedule (d : Input p) (a : RenewalMaintenance.Plan p)
    (len : a.length = p.days) (ok : wellSized d d.initial a) :
    ((submitted p).feasible d a ↔ (RenewalMaintenance.model p).feasible d a) ∧
    (submitted p).value d a = (RenewalMaintenance.model p).value d a := by
  have he := run d d.initial a ok
  rw [len] at he
  exact ⟨he,all_scores _ _ _⟩
#print axioms dynamics
#print axioms scenario_test
#print axioms all_scores
#print axioms run
#print axioms full_schedule
end
end R23Rail
