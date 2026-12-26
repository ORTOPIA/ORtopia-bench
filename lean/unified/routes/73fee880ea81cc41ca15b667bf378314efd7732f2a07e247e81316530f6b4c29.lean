import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
namespace Reload
open WholeReference
open scoped BigOperators
variable {p : GParam} {d : GInput p} {a : Allocation p}
def radius (d : GInput p) (a : Allocation p) (j : Customer p) :=
  Real.sqrt (squared (d.home j) (a j)) ≤ d.radius j ∧ d.radius j ≤ d.siteRadius (a j)
def centres (d : GInput p) (a : Allocation p) := ∀ j,
  radius d a j ∧ (∀ i, squared (d.home j) (a j) ≤ squared (d.home j) (a i)) ∧
  (∑ i, if a i = a j then (d.home i).1-(a j).1 else 0) = 0 ∧
  (∑ i, if a i = a j then (d.home i).2-(a j).2 else 0) = 0

theorem mean {C : Type} [Fintype C] (b : C → Point) (c : Point) (v : C → ℝ) (u : ℝ) :
    (∑ i, if b i=c then v i-u else 0) = 0 ↔
      ((Finset.univ.filter (fun i => b i=c)).card:ℝ)*u = ∑ i ∈ Finset.univ.filter (fun i => b i=c), v i := by
  rw [← Finset.sum_filter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_eq_zero,eq_comm]
theorem member (a : Allocation p) (c : Point) : c ∈ sites a ↔ ∃ i, a i = c := by simp [sites]
theorem locate (hd : (gold p).accepts d) : centres d a ↔ assignment d a := by
  constructor
  · intro h
    constructor
    · intro j
      refine ⟨(Real.sqrt_le_iff.mp (h j).1.1).2,(h j).1.2,?_⟩
      intro c hc
      obtain ⟨i,rfl⟩ := (member a c).mp hc
      exact (h j).2.1 i
    · intro c hc
      obtain ⟨i,rfl⟩ := (member a c).mp hc
      exact ⟨(mean a _ _ _).mp (h i).2.2.1,(mean a _ _ _).mp (h i).2.2.2⟩
  · intro h j
    have counts := h.2 (a j) ((member a _).mpr ⟨j,rfl⟩)
    exact ⟨⟨Real.sqrt_le_iff.mpr ⟨hd.2.2.1 j,(h.1 j).1⟩,(h.1 j).2.1⟩,
      fun i => (h.1 j).2.2 _ ((member a _).mpr ⟨i,rfl⟩),
      (mean a _ _ _).mpr counts.1,(mean a _ _ _).mpr counts.2⟩
def best (d : GInput p) (a : Allocation p) :=
  centres d a ∧ ∀ b, centres d b → (sites a).card ≤ (sites b).card ∧
    ((sites a).card=(sites b).card → scatter d a ≤ scatter d b)
theorem sameSites (hd : (gold p).accepts d) : best d a ↔ selected d a := by
  simp only [best,selected,locate hd]

abbrev Stops := List (Place × ℝ)
/-- Evaluate a complete trip load only at its closing depot.
    The ready clock includes service at the previous visit. -/
def journey (d : GInput p) (S : Finset Point) (finish : ℝ) :
    Place → ℝ → ℝ → Stops → Prop
  | prev,ready,load,[] => 0 ≤ finish ∧ prev.isSome ∧
      ready+d.distance prev none/d.speed ≤ finish ∧ load ≤ d.capacity
  | prev,ready,load,(dest,t)::rest =>
    0 ≤ t ∧ ready+d.distance prev dest/d.speed ≤ t ∧
      match dest with
      | none => prev.isSome ∧ load ≤ d.capacity ∧ journey d S finish none t 0 rest
      | some c => c ∈ S ∧ journey d S finish (some c) (t+d.service c) (load+d.quantity c) rest
def calls : Stops → Nat
  | [] => 0
  | (none,_)::rest => calls rest
  | (some _,_)::rest => calls rest + 1
variable {S : Finset Point} {finish : ℝ} {v : Place} {r b : ℝ} {L : Stops}
theorem bounded (h : ∀ c ∈ S, 0 ≤ d.quantity c)
    (g : journey d S finish v r b L) : b ≤ d.capacity := by
  induction L generalizing v r b with
  | nil => exact g.2.2.2
  | cons z rest ih =>
    rcases z with ⟨_|c,t⟩
    · exact g.2.2.2.1
    · exact le_trans (le_add_of_nonneg_right (h c g.2.2.1)) (ih g.2.2.2)

theorem walkEq (hd : (gold p).accepts d) (data : ∀ c ∈ S, 0 < d.service c ∧ 0 ≤ d.quantity c)
    (hr : 0 ≤ r) (hb : b ≤ d.capacity) :
    journey d S finish v r b L ↔ walk d S finish v r b L := by
  have trip : ∀ u z,0 ≤ d.distance u z /d.speed :=
    fun u z => div_nonneg (hd.2.2.2.1 u z) hd.1.le
  induction L generalizing v r b with
  | nil =>
    exact ⟨fun h => ⟨h.2.1,h.2.2.1⟩,fun h => ⟨(add_nonneg hr (trip _ _)).trans h.2,h.1,h.2,hb⟩⟩
  | cons z rest ih =>
    rcases z with ⟨_|c,t⟩
    · constructor
      · intro h
        exact ⟨h.2.1,h.2.2.1,(ih h.1 hd.2.1).mp h.2.2.2.2⟩
      · intro h
        have ht := (add_nonneg hr (trip _ _)).trans h.1
        exact ⟨ht,h.1,h.2.1,hb,(ih ht hd.2.1).mpr h.2.2⟩
    · constructor
      · intro h
        have next := bounded (fun u a => (data u a).2) h.2.2.2
        exact ⟨h.2.1,h.2.2.1,next,(ih (add_nonneg h.1 (data c h.2.2.1).1.le) next).mp h.2.2.2⟩
      · intro h
        have ht := (add_nonneg hr (trip _ _)).trans h.1
        exact ⟨ht,h.1,h.2.1,(ih (add_nonneg ht (data c h.2.1).1.le) h.2.2.1).mpr h.2.2.2⟩

theorem lengthBound (g : journey d S finish v r b L) :
    L.length + 1 ≤ 2*calls L + (if v.isSome then 1 else 0) := by
  induction L generalizing v r b with
  | nil => simp [g.2.1,calls]
  | cons z rest ih =>
    rcases z with ⟨_|c,t⟩
    · have h := ih g.2.2.2.2
      simp [g.2.2.1,calls] at *
      omega
    · have h := ih g.2.2.2
      simp [calls] at h ⊢
      omega

def count (c : Point) (L : Stops) := (L.filter (fun z => decide (z.1 = some c))).length
theorem total (g : journey d S finish v r b L) :
    calls L = ∑ c ∈ S, count c L := by
  induction L generalizing v r b with
  | nil => simp [calls,count]
  | cons z rest ih =>
    rcases z with ⟨_|u,t⟩
    · simpa [calls,count] using ih g.2.2.2.2
    · have e : ∀ c, count c ((some u,t)::rest) = count c rest + if u=c then 1 else 0 := by
        intro c
        by_cases h : u=c <;> simp [count,h]
      simp only [calls,e,Finset.sum_add_distrib,ih g.2.2.2]
      simp [g.2.2.1]
theorem jobData (hd : (gold p).accepts d) (ha : selected d a) :
    ∀ c ∈ sites a, 0 < d.service c ∧ 0 ≤ d.quantity c := by
  intro c hc
  obtain ⟨j,rfl⟩ := (member a _).mp hc
  exact (hd.2.2.2.2 a ha j).2.2.2

variable {x : GPlan p}
theorem segmentBounds (once : ∀ c ∈ sites x.locations, ∑ k, visitCount c (x.routes k) = 1)
    (k : Locker p) (R : Route) (hk : x.routes k = some R)
    (g : journey d (sites x.locations) R.finish none 0 0 R.visits) :
    2 ≤ R.visits.length + 1 ∧ R.visits.length + 1 ≤ 2*(sites x.locations).card := by
  have lo : R.visits ≠ [] := by
    intro e
    rw [e] at g
    exact Bool.false_ne_true g.2.1
  have hi := lengthBound g
  have each : ∀ c ∈ sites x.locations, count c R.visits ≤ 1 := by
    intro c hc
    have maxOne := Finset.single_le_sum (f:=fun j => visitCount c (x.routes j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    dsimp only at maxOne
    rw [once c hc,hk] at maxOne
    exact maxOne
  have all : calls R.visits ≤ (sites x.locations).card := by
    rw [total g]
    simpa using Finset.sum_le_sum each
  simp at hi
  have := List.length_pos.mpr lo
  omega

def itinerary (d : GInput p) (x : GPlan p) := best d x.locations ∧
  (∑ k, if (x.routes k).isSome then 1 else 0) ≤ d.fleet ∧
  (∀ k (R : Route), x.routes k = some R →
    (2 ≤ R.visits.length+1 ∧ R.visits.length+1 ≤ 2*(sites x.locations).card) ∧
    journey d (sites x.locations) R.finish none 0 0 R.visits) ∧
  ∀ c ∈ sites x.locations, ∑ k, visitCount c (x.routes k) = 1

theorem itineraryEq (hd : (gold p).accepts d) :
    itinerary d x ↔ (gold p).feasible d x := by
  constructor
  · rintro ⟨chosen,fleet,tours,once⟩
    have ha := (sameSites hd).mp chosen
    refine ⟨ha,fleet,?_,once⟩
    intro k R hk
    exact (walkEq hd (jobData hd ha) le_rfl hd.2.1).mp (tours k R hk).2
  · rintro ⟨chosen,fleet,tours,once⟩
    refine ⟨(sameSites hd).mpr chosen,fleet,?_,once⟩
    intro k R hk
    have run := (walkEq hd (jobData hd chosen) le_rfl hd.2.1).mpr (tours k R hk)
    exact ⟨segmentBounds once k R hk run,run⟩

/-- The closing leg is charged, including each intermediate reload.
    Idle trucks have neither a trip nor a fixed charge. -/
def legs (d : GInput p) (z : Place) : Stops → List ℝ
  | [] => [d.distance z none*d.rate z none]
  | (u,t)::tail => (d.distance z u*d.rate z u)::legs d u tail
def penalties (d : GInput p) : Stops → List ℝ
  | [] => []
  | (none,_)::tail => penalties d tail
  | (some c,t)::tail =>
       (max ((d.park c).1-t) 0+max (t-(d.park c).2) 0)::penalties d tail
theorem charges (d : GInput p) (L : Stops) (z : Place) :
    (legs d z L).sum = travel d z L ∧ (penalties d L).sum = deviation d L := by
  induction L generalizing z with
  | nil => simp [legs,travel,penalties,deviation]
  | cons v rest ih =>
    rcases v with ⟨_|c,t⟩ <;> simp [legs,travel,penalties,deviation,ih,(ih none).2]
def bill (d : GInput p) (x : GPlan p) :=
  d.weights 0 * (∑ k, if (x.routes k).isSome then d.fixedCost k else 0) +
  d.weights 1 * (∑ k, (x.routes k).elim 0 fun r => (legs d none r.visits).sum) +
  d.weights 2 * (∑ k, (x.routes k).elim 0 fun r => (penalties d r.visits).sum)
theorem invoice (d : GInput p) (x : GPlan p) : bill d x = (gold p).value d x := by
  simp only [gold,WholeReference.model,bill,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  cases h : x.routes k with
  | none => simp [Option.elim]
  | some r => simp [Option.elim,(charges d r.visits none).1,(charges d r.visits none).2]

def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  accepts := fun d => (gold p).accepts d
  Raw := fun _ => GPlan p
  feasible := itinerary
  observe := fun _ x => x
  value := bill
  sense := .min
end Reload
open Reload WholeReference
theorem associated (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(itineraryEq hd).mpr hx,rfl,invoice d x⟩
  · exact fun d hd x hx => ⟨x,(itineraryEq hd).mp hx,rfl,(invoice d x).symm⟩

namespace Reload
variable {p : GParam} {d : GInput p}
/-- Read the last quantifier in the submitted location formula literally. -/
def rawRadius (r : Locker p → ℝ) (d : GInput p) (a : Allocation p) (j : Customer p) :=
  Real.sqrt (squared (d.home j) (a j)) ≤ d.radius j ∧ ∀ k, d.radius j ≤ r k
def rawCentres (r : Locker p → ℝ) (d : GInput p) (a : Allocation p) := ∀ j,
  rawRadius r d a j ∧ (∀ i, squared (d.home j) (a j) ≤ squared (d.home j) (a i)) ∧
  (∑ i, if a i = a j then (d.home i).1-(a j).1 else 0) = 0 ∧
  (∑ i, if a i = a j then (d.home i).2-(a j).2 else 0) = 0

def rawBest (r : Locker p → ℝ) (d : GInput p) (a : Allocation p) :=
  rawCentres r d a ∧ ∀ b, rawCentres r d b → (sites a).card ≤ (sites b).card ∧
    ((sites a).card=(sites b).card → scatter d a ≤ scatter d b)
def rawItinerary (r : Locker p → ℝ) (d : GInput p) (x : GPlan p) := rawBest r d x.locations ∧
  (∑ k, if (x.routes k).isSome then 1 else 0) ≤ d.fleet ∧
  (∀ k (R : Route), x.routes k = some R →
    (2 ≤ R.visits.length+1 ∧ R.visits.length+1 ≤ 2*(sites x.locations).card) ∧
    journey d (sites x.locations) R.finish none 0 0 R.visits) ∧
  ∀ c ∈ sites x.locations, ∑ k, visitCount c (x.routes k) = 1


def clientModel (r : Locker p → ℝ) := {original p with feasible := rawItinerary r}

theorem billsAndRoutes {r : Locker p → ℝ} (hd : (gold p).accepts d)
    (h : ∀ (j : Customer p) (c : Point), d.radius j ≤ d.siteRadius c ↔ ∀ k, d.radius j ≤ r k)
    (x : GPlan p) : rawItinerary r d x ↔ (gold p).feasible d x := by
  rw [← itineraryEq hd]
  simp only [rawItinerary,itinerary,best,rawBest,centres,rawCentres,radius,rawRadius,h]

/-- A more general criterion with unrestricted customer radii. -/
theorem minCase {r : Locker p → ℝ} {k₀ : Locker p} (hd : (gold p).accepts d)
    (minR : ∀ k, r k₀ ≤ r k) (cap : ∀ c, d.siteRadius c = r k₀) (x : GPlan p) :
    rawItinerary r d x ↔ (gold p).feasible d x := by
  apply billsAndRoutes hd _ x
  intro j c
  rw [cap]
  exact ⟨fun h k => le_trans h (minR k),fun h => h k₀⟩

/-- If an unrelated locker cap is violated, the submitted formula rules out
    all allocations, even if every associated site is adequate. -/
theorem splitCase {r : Locker p → ℝ} {j : Customer p} {k : Locker p}
    (small : r k < d.radius j) (a : Allocation p) : ¬ rawCentres r d a :=
  fun h => (not_le.mpr small) ((h j).1.2 k)

/-- The published benchmark family fixes both radii at one (model, lines 21–24).
    No collinearity, separation or uniqueness of the centres is used. -/
def common (p : GParam) (R : ℝ) := {gold p with accepts := fun d => (gold p).accepts d ∧ (∀ j, d.radius j ≤ R) ∧ ∀ c, d.siteRadius c = R}

theorem commonCase (p : GParam) (R : ℝ) :
    PlanGraph.Equivalent (common p R) (clientModel (p:=p) (fun _ => R)) := by
  have bridge (d : GInput p) (hd : (common p R).accepts d) (x : GPlan p) :
      rawItinerary (fun _ => R) d x ↔ (gold p).feasible d x := by
    apply billsAndRoutes hd.1 _ x
    intro j c
    rw [hd.2.2]
    exact ⟨fun _ _ => hd.2.1 j, fun _ => hd.2.1 j⟩
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(bridge d hd x).mpr hx,rfl,invoice d x⟩
  · exact fun d hd x hx => ⟨x,(bridge d hd x).mp hx,rfl,(invoice d x).symm⟩
end Reload

theorem effective (p : GParam) :
    PlanGraph.Equivalent (common p 1) (clientModel (p:=p) (fun _ => 1)) := commonCase p 1
end
#print axioms associated
#print axioms Reload.billsAndRoutes
#print axioms Reload.splitCase
#print axioms Reload.minCase
#print axioms Reload.commonCase
#print axioms Reload.sameSites
#print axioms Reload.walkEq
#print axioms Reload.lengthBound
#print axioms Reload.total
#print axioms Reload.segmentBounds
#print axioms Reload.itineraryEq
#print axioms Reload.invoice
#print axioms effective

#check associated
#check Reload.billsAndRoutes
#check Reload.splitCase
#check Reload.minCase
#check Reload.commonCase
#check Reload.sameSites
#check Reload.walkEq
#check Reload.lengthBound
#check Reload.total
#check Reload.segmentBounds
#check Reload.itineraryEq
#check Reload.invoice
#check effective
