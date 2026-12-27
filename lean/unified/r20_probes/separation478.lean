-- Two positive-severity units are farther apart than the maximum cluster
-- length. A single-slot, one-cluster maintenance plan is chosen optimally.
-- Its submitted initial estimate silently drops a required second cluster.
-- The standard model enforces that the greedy cover fits before scheduling.
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
namespace FullRail39
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
abbrev p : Parameter := ⟨1,1,2,1,1,0,0,0⟩

def d : Input p where
  component _ := 0
  initial _ := 1
  position i := if i.val = 0 then 0 else 3
  renewed _ := 0
  natural _ := 1
  renewal _ _ := 0
  deterioration _ _ _ := 2
  reference _ := 0
  limit _ := 1
  renewalCost _ := 1
  slow _ := 1/2
  fast _ := 1/2
  eta := 1/2
  costScale := 1
  crew := 1
  boundary k := k.val
  traffic _ := 1
  minSlot := 1
  timeGap := 1
  setup := 0
  slotFee := 1
  slotWeight := 1
  trackMin := 0
  trackMax := 4
  minLength := 1
  maxLength := 1
  geometryGap := 1
  onSpeed := 1
  offSpeed := 1
  startTime := 0
  stopTime := 0
  reward := 1/2
  feedback := 1

def renew : Strategic p := fun _ => some 0
def trial : Trial p := ⟨fun _ => ⟨0,1⟩,fun _ _ => ⟨0,1⟩⟩
def day : Daily p := ⟨renew,[trial],{0}⟩

theorem accepted : (model p).accepts d := by
  norm_num [model,d,p,C,U,Tariff,Fin.forall_fin_one,Fin.exists_fin_one,Fin.forall_fin_succ,Fin.exists_fin_succ]

theorem elig : eligibleSet d renew = Finset.univ := by
  ext u
  simp [eligibleSet,renew]

theorem high : highOK d d.initial renew := by
  have ok (c : C p) (b : Bool) : healthy d d.initial renew c b := by
    intro t
    have e : t.val = 0 := by exact congrArg Fin.val (Fin.eq_zero t)
    norm_num [healthy,RenewalMaintenance.cond,e,renew,d]
  have prodOne (f : C p → ℝ) : (∏ c : C p, f c) = f 0 := Fin.prod_univ_one _
  unfold highOK
  rw [prodOne,if_pos (ok _ false),if_pos (ok _ true)]
  norm_num [renew,p,d,C,Fin.forall_fin_one]

theorem forced (h : Strategic p) (hh : highOK d d.initial h) : h = renew := by
  cases e : h 0 with
  | none =>
    have no (m) : ¬healthy d d.initial h 0 m := by
      intro ok
      have h1 := ok 0
      norm_num [RenewalMaintenance.cond,e,d] at h1
    have prodOne (f : C p → ℝ) : (∏ c : C p, f c) = f 0 := Fin.prod_univ_one _
    have hi := hh.2
    rw [prodOne,if_neg (no false),if_neg (no true)] at hi
    norm_num [d] at hi
  | some t =>
    funext c
    rw [show c = 0 from Fin.eq_zero c,e,show t = 0 from Fin.eq_zero t]
    rfl

theorem excess : greedy d p.units Finset.univ = [⟨0,1⟩,⟨3,4⟩] := by
  have all : (Finset.univ : Finset (U p)) = {0,1} := by decide
  rw [all]
  change greedy d 2 _ = _
  norm_num [greedy,d,Finset.filter_insert,Finset.filter_singleton,Set.image_pair,csInf_pair,csSup_pair, p, U]

theorem standardImpossible : ¬ ∃ x, (model p).feasible d x := by
  rintro ⟨a,ha⟩
  cases a with
  | nil => exact ha ⟨renew,high⟩
  | cons day rest =>
    change execute d 1 d.initial (day::rest) at ha
    rw [execute] at ha
    have e := ha.2.2.1
    simp only [forced _ ha.1,elig,Finset.univ_nonempty.ne_empty,if_false,excess] at e
    have cap : (greedy d p.units Finset.univ).length ≤ 1 := e.1
    rw [excess] at cap
    exact absurd cap (by decide)

theorem needed : estimate d (Finset.univ : Finset (U p)) = 1 := by
  unfold estimate
  rw [excess]
  norm_num [duration,p,Cluster,Fin.sum_univ_one,d]

theorem noEarlier (s : Slot p) : unserved d Finset.univ trial s = Finset.univ := by
  ext u
  norm_num [unserved,earlier,trial,p,Slot,Fin.exists_fin_one,Fin.eq_zero s]

theorem trialWorks : trialOK d d.initial Finset.univ 1 trial := by
  refine ⟨?_,?_,?_⟩
  · norm_num [midOK,d,trial,p,lineEnd,Slot,Fin.forall_fin_one,Fin.sum_univ_one]
  · intro m hm
    have sc (f : Slot p → ℝ) : (∑ c, f c) = f 0 := Fin.sum_univ_one f
    have h := hm.2.2.2.2
    norm_num [sc,d,lineEnd] at h
    have h0 : 0 ≤ (m 0).lo := by simpa [d] using hm.1
    have h1 : (m 0).hi ≤ 1 := by split at h <;> linarith
    have h2 : 1 ≤ (m 0).hi - (m 0).lo := (hm.2.2.1 0).1
    have lo : (m 0).lo = 0 := by linarith
    have hi : (m 0).hi = 1 := by linarith
    norm_num [midCost,d,trial,sc,lo,hi,lineEnd]
  · intro s _
    rw [noEarlier]
    refine ⟨?_,?_⟩
    · norm_num [lowOK,d,trial,p,Cluster,duration,Fin.forall_fin_one,Fin.sum_univ_one]
    · intro a ha
      have sc (f : Cluster p → ℝ) : (∑ c, f c) = f 0 := Fin.sum_univ_one f
      have su (f : U p → ℝ) : (∑ u, f u) = f 0 + f 1 := Fin.sum_univ_two f
      norm_num [lowValue,d,trial,sc,su,covered]
      have bound : (a 0).hi - (a 0).lo ≤ 1 := (ha.2.2.1 0).2.1
      split_ifs <;> linarith

theorem remainingOne : remaining d Finset.univ trial (p.extraSlots+1) = {1} := by
  ext u
  fin_cases u <;> norm_num [remaining,lineEnd,d,trial,p,Slot,Cluster,Fin.exists_fin_one,covered]

theorem first : iterate d d.initial Finset.univ (estimate d Finset.univ) [trial] {0} := by
  rw [needed,iterate,remainingOne]
  refine ⟨trialWorks,?_⟩
  simp only
  have e : (Finset.univ : Finset (U p)) \ {1} = {0} := by decide
  have su (f : U p → ℝ) : (∑ u, f u) = f 0 + f 1 := Fin.sum_univ_two f
  norm_num [su,e,d,U,p,Finset.filter_singleton]

theorem conditions (h : Strategic p) :
    Benchmark.feasibleDay d d.initial h ↔ highOK d d.initial h := by
  have eq : Benchmark.safe d d.initial h = healthy d d.initial h := by
    funext c b
    have equal (i : Fin p.prediction) :
        Benchmark.state d d.initial h c b (i.val+1) =
        RenewalMaintenance.cond d d.initial h c b (i.val+1) := by
      rw [show i.val = 0 from congrArg Fin.val (Fin.eq_zero i)]
      rfl
    simp only [Benchmark.safe,healthy,equal]
  unfold Benchmark.feasibleDay highOK
  rw [eq]

theorem live : (submitted p).feasible d [day] := by
  change Benchmark.run d 1 d.initial [day]
  rw [Benchmark.run]
  refine ⟨(conditions _).mpr high,?_,?_,rfl⟩
  · intro h hh
    rw [forced h ((conditions h).mp hh)]
    exact le_rfl
  · change (if eligibleSet d renew = ∅ then _ else
              0 < ∑ u ∈ eligibleSet d renew, d.initial u ∧
              iterate d d.initial (eligibleSet d renew) (estimate d (eligibleSet d renew)) [trial] {0})
    rw [elig,if_neg Finset.univ_nonempty.ne_empty]
    refine ⟨?_,first⟩
    have su (f : U p → ℝ) : (∑ u, f u) = f 0 + f 1 := Fin.sum_univ_two f
    norm_num [su,d]

theorem separation :
    (WholeReference.model p).accepts d ∧
    (∃ x, (submitted p).feasible d x ∧ x.length = p.days ∧ x ≠ []) ∧
    ¬ (∃ x, (WholeReference.model p).feasible d x) :=
  ⟨accepted,⟨[day],live,rfl,by simp⟩,standardImpossible⟩
end
end FullRail39
#print axioms FullRail39.excess
#print axioms FullRail39.live
#print axioms FullRail39.separation

namespace R20Probe
open FullRail39
theorem checked :
    (WholeReference.model p).accepts d ∧
    (∃ x, (submitted p).feasible d x) ∧
    ¬ (∃ x, (WholeReference.model p).feasible d x) :=
  ⟨separation.1, ⟨[day],live⟩, separation.2.2⟩
#print axioms checked
end R20Probe
