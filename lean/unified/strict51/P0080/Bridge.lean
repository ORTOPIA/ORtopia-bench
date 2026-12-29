import Source
import Fragment
import PlanGraph

/- One aircraft, one scenario, a single flight copy, two slots and two
   bases. Route 0 is the idle route and route 1 flies the single copy.
   Among collocated bases the first is the aircraft's initial base.
   Every original constraint and cost is retained in the candidate. -/
namespace Strict080
open WholeReference FiniteP0080
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

def single : Finset ℤ := {0}
def pair : Finset ℤ := {0,1}
def shape : Axes := ⟨single,single,single,pair,pair,pair⟩
abbrev OneId := ↥single
abbrev TwoId := ↥pair
def point : OneId := ⟨0,by simp [single]⟩
def left : TwoId := ⟨0,by simp [pair]⟩
def right : TwoId := ⟨1,by simp [pair]⟩
def idx (x : TwoId) : Fin 2 := if x.val = 0 then 0 else 1
def label (i : Fin 2) : TwoId := if i.val = 0 then left else right

theorem right_ne_left : right ≠ left := by
  intro h
  have hh := congrArg Subtype.val h
  change (1 : ℤ) = 0 at hh
  norm_num at hh

theorem oneSum (f : OneId → ℝ) : (∑ i, f i) = f point := by
  have h : (Finset.univ : Finset OneId) = {point} := by
    ext i
    have e : i = point := Subtype.ext (by simpa [single,point] using i.property)
    simp [e]
  rw [h, Finset.sum_singleton]

theorem twoSum (f : TwoId → ℝ) : (∑ i, f i) = f left + f right := by
  have h : (Finset.univ : Finset TwoId) = {left,right} := by
    ext i
    have e : i = left ∨ i = right := by
      have h' : i.val = 0 ∨ i.val = 1 := by simpa [pair] using i.property
      exact h'.imp (fun hh => Subtype.ext hh) (fun hh => Subtype.ext hh)
    simpa using e
  rw [h, Finset.sum_insert, Finset.sum_singleton]
  exact fun h1 => right_ne_left (Finset.mem_singleton.mp h1).symm

abbrev RefData := Input p80Parameter
abbrev RefPlan := Plan p80Parameter
abbrev Record := Decision shape

def ending (d : RefData) (r : TwoId) : E p80Parameter :=
  if r = left then d.startAirport 0 0 else d.dest 0

def routeOK (d : RefData) (r : TwoId) : Prop :=
  if r = left then d.ready 0 0 ≤ d.horizon 0
  else d.compatible 0 0 0 = true ∧ d.origin 0 = d.startAirport 0 0 ∧
    d.ready 0 0 ≤ d.departure 0 0 ∧ d.arrival 0 0 ≤ d.horizon 0

def belongs (d : RefData) (b r : TwoId) : Prop :=
  d.baseAirport (idx b) = ending d r ∧
    (b = left ∨ d.baseAirport 0 ≠ ending d r)

def encode (d : RefData) : Data shape where
  v0 := fun _ => d.probability 0
  v1 := fun _ => d.advanceCost 0
  v2 := fun _ _ => d.liveCost 0 0
  v3 := fun _ _ r => decide (routeOK d r)
  v4 := fun _ r => decide (r = right)
  v5 := fun o r => if r = left then 0 else
    (if d.departureInSlot 0 (idx o) 0 then 1 else 0) +
    (if d.arrivalInSlot 0 (idx o) 0 then 1 else 0)
  v6 := fun b r => decide (belongs d b r)
  v7 := fun _ r => if r = right then d.delayCost 0 0 else 0
  v8 := fun _ _ => d.swapCost 0 0
  v9 := fun _ r => if r = right then d.delayCost 0 0 + d.swapCost 0 0 else 0
  v10 := fun _ _ => true
  v11 := fun o _ => (d.capacity 0 (idx o)).toNat
  v12 := fun b => d.required (idx b)
  v13 := fun b => d.shortageCost (idx b)

def project (x : Record) : RefPlan where
  advanceCancel := fun _ => x.v14 point
  liveCancel := fun _ _ => x.v15 point point
  route := fun _ _ =>
    if x.v16 point point left then some []
    else if x.v16 point point right then some [0] else none
  shortage := fun _ b => x.v17 (label b) point

def candidate : ModelJudge.Model RefData RefPlan ℝ where
  Raw := fun _ => Record
  accepts := fun d => (realModel shape).accepts (encode d)
  feasible := fun d x => (realModel shape).feasible (encode d) x
  observe := fun _ => project
  value := fun d x => (realModel shape).value (encode d) x
  sense := (realModel shape).sense

theorem noSecond (r : TwoId) : (encode p80Input).v6 right r = false := by
  simp [encode, belongs, right_ne_left, p80Input]

theorem valid : candidate.accepts p80Input := by
  change inputs (encode p80Input) ∧ defined (encode p80Input)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · intro s
    exact zero_lt_one
  · simp only [row001, shape, oneSum, encode, p80Input]
  · intro _ _
    change (2 : ℝ) > 1
    norm_num
  · intro _
    exact zero_le_one
  · intro _ r
    split <;> norm_num
  · intro r
    change (∑ b : TwoId, if (encode p80Input).v6 b r = true then (1 : ℝ) else 0) ≤ 1
    rw [twoSum, noSecond]
    simp only [Bool.false_eq_true, if_false, add_zero]
    split <;> norm_num
  · intro _ _
    simp [encode, p80Input]
  · intro _ _ _ _ _
    simp [encode]
  · intro _ _
    simp [encode]

theorem shortage (x : Record) (h : candidate.feasible p80Input x) :
    1 ≤ ((project x).shortage 0 1 : ℝ) := by
  change FiniteP0080.feasible (encode p80Input) x at h
  have hb := h.2.2.2.2 right point
  change (∑ a : OneId, ∑ r : TwoId,
      (if (encode p80Input).v6 right r = true then (1 : ℝ) else 0) *
      (if x.v16 a point r = true then (1 : ℝ) else 0)) +
      (x.v17 right point : ℝ) ≥ ((1 : ℕ) : ℝ) at hb
  change 1 ≤ (x.v17 right point : ℝ)
  simpa [noSecond] using hb

theorem excluded :
    ¬ PlanGraph.Reachable candidate p80Input p80Plan 1 := by
  rintro ⟨x,hx,hplan,_⟩
  have h := shortage x hx
  change project x = p80Plan at hplan
  rw [hplan] at h
  norm_num [p80Plan] at h

end
end Strict080

theorem strictResult :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p80Parameter) Strict080.candidate := by
  intro h
  exact Strict080.excluded (((PlanGraph.Strict.allFeasible_iff.mp h).2
      p80Input p80Accepted p80Plan 1).mp p80Reachable)

#print axioms Strict080.valid
#print axioms Strict080.excluded
#print axioms strictResult
