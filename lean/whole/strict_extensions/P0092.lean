import Parameterized
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Range
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace RailScope92
open WholeReference
noncomputable section
set_option autoImplicit false
section
variable {p : GParam} {d : GInput p}
variable {lim : Bool → Nat}
variable {times : Bool → Nat → Fin 16 → ℝ}
variable {reference : Bool → Fin 16 → Fin 16 → ℝ → ℝ}
variable {initial : Bool → Fin 16 → Fin 16 → ℝ}
variable {stationary : Bool → Nat → Fin 32 → Bool}


-- The supplied, independent rows must agree on availability and clocks.
-- In particular, we do not assign either side of those equalities a value.
theorem reindexedExternalIff
    (ok : (WholeReference.model p).accepts d) :
    externalInputs p d lim times reference initial stationary ↔
    (∀ r : Bool, ∀ i : Fin (d.earliest (!r)).length,
         d.available (d.disruptedCar (!r) i.val) = (d.earliest (!r)).get i) ∧
    (∀ r : Bool, ∀ i : Fin (d.referenceEta (!r)).length, ∀ j : Fin 16,
         j.val = (if r then 9 else 10) → times r i.val j = (d.referenceEta (!r)).get i) := by
  constructor
  · intro src
    exact ⟨fun r i => (src.1 r i).2, fun r => (src.2 r).2⟩
  · rintro ⟨ready, eta⟩
    constructor
    · intro r i
      refine ⟨?_,ready r i⟩
      have loc := ok.2.2.2.2.2.2.2.2.1 (!r) i.val i.isLt
      cases r <;> exact loc
    · intro r
      refine ⟨?_,eta r⟩
      cases r
      · exact ok.2.2.2.2.1
      · exact ok.2.2.2.1

end
-- A synthetic input to check the corrected domain. This makes no
-- claim of a feasible schedule or equivalence of running directions.

private def times (n : Nat) : List ℝ :=
  (List.range n).map (fun i : Nat => 500 + 600 * (i:ℝ))

private theorem orderedTimes (n : Nat) : (times n).Pairwise (· < ·) := by
  unfold times
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range n).imp ?_
  intro i j h
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num : (0:ℝ) < 600)) 500

private def input : GInput () where
  interruption := 100
  duration := 100
  earliest := fun _ => []
  disruptedCar := fun _ _ => 0
  initialLocation := fun k => if k.val = 0 then 0 else 15
  available := fun _ => 0
  running := fun _ _ => 1
  preparation := fun _ => 5
  referenceEta := fun r => times (if r then 180 else 171)
  minutes := 1
  normalOD := fun _ _ _ _ => 0
  capacity := 50
  energy := fun _ => 1
  distance := fun _ => 1
  trainMass := 1
  passengerMass := 1
  energyPrice := 1
  distanceCost := 1
  timeCost := 1
  waitingCost := 1
  shortCost := 1

theorem sampleAdmitted : (WholeReference.model ()).accepts input := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [input]
  · norm_num [input]
  · norm_num [input]
  · simp only [input,times,List.length_map,List.length_range, Bool.false_eq_true, if_false]
  · simp only [input,times,List.length_map,List.length_range, if_true]
  · intro r
    exact ⟨orderedTimes _, by norm_num [input]⟩
  · intro i
    norm_num [input]
  · intro k
    simp [input]
    split <;> decide
  · simp [input]
  · simp [input]
  · simp [input]
  · simp [input]

private def stations (r : Bool) (q : Nat) (j : Fin 16) : ℝ :=
  if h : q < (input.referenceEta (!r)).length then
    (input.referenceEta (!r)).get ⟨q,h⟩ +
      (if r then (j.val : ℝ) - 9 else 10 - (j.val : ℝ)) * 26
  else 0

theorem sampleBoth :
    (WholeReference.model ()).accepts input ∧
    externalInputs () input (fun _ => 100) stations (fun _ _ _ _ => 0)
      (fun _ _ _ => 0) (fun side _ _ => side) := by
  refine ⟨sampleAdmitted,(reindexedExternalIff sampleAdmitted).mpr ?_⟩
  constructor
  · intro r i
    exact Fin.elim0 i
  · intro r i j hj
    unfold stations
    rw [dif_pos i.isLt]
    cases r <;> simp at hj <;> norm_num [hj]

-- One blocked train on the lower control side, indexed by public false.
-- Only this train's scalar availability changes. In the manuscript,
-- initial_returns binds it to the corresponding earliest entry.
def oneReturn (a : ℝ) : GInput () :=
  { input with earliest := fun r => if r then [] else [150]
               initialLocation := fun k => if k.val = 0 then 9 else 15
               available := fun k => if k.val = 0 then a else 0 }

theorem admitsOneReturn (a : ℝ) :
    (WholeReference.model ()).accepts (oneReturn a) := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,_,_,_,a11,a12⟩ := sampleAdmitted
  refine ⟨a1,a2,a3,a4,a5,a6,a7,?_,?_,?_,a11,a12⟩
  · intro k
    simp only [oneReturn]
    split <;> decide
  · intro r j hj
    cases r <;> simp [oneReturn,input] at hj ⊢
  · intro r j t k hj hk _
    cases r <;> cases t <;> simp [oneReturn] at hj hk ⊢
    omega

theorem compatibleExactly (a : ℝ) :
    (∃ lim ref queues initial stationary,
       externalInputs () (oneReturn a) lim ref queues initial stationary) ↔ a = 150 := by
  constructor
  · rintro ⟨_,_,_,_,_,src⟩
    have ready := ((reindexedExternalIff (admitsOneReturn a)).mp src).1 true ⟨0, by simp [oneReturn]⟩
    exact ready
  · rintro rfl
    refine ⟨(fun _ => 100),stations,(fun _ _ _ _ => 0),(fun _ _ _ => 0),
       (fun side _ _ => side),(reindexedExternalIff (admitsOneReturn 150)).mpr ?_⟩
    refine ⟨?_,((reindexedExternalIff sampleAdmitted).mp sampleBoth.2).2⟩
    intro r i
    cases r
    · exact Fin.elim0 i
    · have h0 : i = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      cases h0
      rfl

theorem inputGap :
    (WholeReference.model ()).accepts (oneReturn 151) ∧
    ¬ ∃ lim ref queues initial stationary,
       externalInputs () (oneReturn 151) lim ref queues initial stationary := by
  refine ⟨admitsOneReturn 151, ?_⟩
  rw [compatibleExactly]
  norm_num

-- Precisely characterize the projection onto the official input domain.
-- The arbitrary times away from the control stations in this existential
-- proof are NOT used in any run, score or equivalence check.
theorem publicDomainProjection {p : GParam} {d : GInput p}
    (ok : (WholeReference.model p).accepts d) :
    (∃ lim ref queues initial stationary,
       externalInputs p d lim ref queues initial stationary) ↔
    ∀ r : Bool, ∀ i : Fin (d.earliest r).length,
      d.available (d.disruptedCar r i.val) = (d.earliest r).get i := by
  constructor
  · rintro ⟨_,_,_,_,_,src⟩ r
    have ready := ((reindexedExternalIff ok).mp src).1
    cases r
    · exact ready true
    · exact ready false
  · intro ready
    let t : Bool → Nat → Fin 16 → ℝ := fun r n _ =>
      if h : n < (d.referenceEta (!r)).length then (d.referenceEta (!r)).get ⟨n,h⟩ else 0
    refine ⟨(fun _ => 100), t, (fun _ _ _ _ => 0), (fun _ _ _ => 0),
      (fun side _ _ => side), (reindexedExternalIff ok).mpr ⟨fun r => ready (!r), ?_⟩⟩
    intro r i j _
    exact dif_pos i.isLt
end
end RailScope92
#print axioms RailScope92.sampleAdmitted
#print axioms RailScope92.sampleBoth
#print axioms RailScope92.reindexedExternalIff
#print axioms RailScope92.admitsOneReturn
#print axioms RailScope92.compatibleExactly
#print axioms RailScope92.inputGap
#print axioms RailScope92.publicDomainProjection

-- Shared input and a candidate-side exclusion. Public replay remains a separate obligation.
namespace Service92
open WholeReference RailScope92
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

def trip (r : Bool) : Service := ⟨.regular,500,500,if r then 1 else 0⟩
def plan : Plan () := ⟨fun r => [trip r]⟩
def data : Input () :=
  {oneReturn 150 with earliest := fun _ => []
                      initialLocation := fun c => if c.val = 0 then 15 else 0
                      available := fun _ => 0}

theorem commonInput : (model ()).accepts data ∧
    ∃ lim ref queues initial stationary,
       externalInputs () data lim ref queues initial stationary := by
  have ok : (model ()).accepts data := by
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,_,_,_,a11,a12⟩ := admitsOneReturn 150
    refine ⟨a1,a2,a3,a4,a5,a6,a7,?_,?_,?_,a11,a12⟩
    · intro c
      simp only [data]
      split <;> decide
    · simp [data]
    · simp [data]
  exact ⟨ok,(publicDomainProjection ok).mpr (fun _ i => Fin.elim0 i)⟩

theorem cannotMatch (lim ref queues initial stationary value) :
    ¬ submittedPairs () data lim ref queues initial stationary plan value := by
  rintro ⟨x,rows,obs,_⟩
  change x.1.1.1.1 = plan at obs
  rcases rows with ⟨_,_,_,_,_,site,_,_,history,assignment,_⟩
  rw [obs] at site history assignment
  have loc := (site true ⟨0,by decide⟩ 0 (Nat.zero_le _)).1
  have chosen := (assignment true ⟨0,by decide⟩ 0).1 rfl
  have car := history true ⟨0,by decide⟩ 0
  have atZero : (x.1.1.2.2.2 true 0 0).val = 0 := by
    have ti : data.interruption = 100 := rfl
    have du : data.duration = 100 := rfl
    simp [plan,trip,ti,du] at loc
    norm_num at loc
    exact loc
  rcases car with idle | prev
  · have atDepot : (x.2.2.2.2.2 true 0 0).val = 15 := idle.2.2
    have eq : x.2.2.2.2.2 true 0 0 = x.1.1.2.2.2 true 0 0 := chosen.1
    rw [eq,atZero] at atDepot
    contradiction
  · obtain ⟨r,i,h,_⟩ := prev.1
    have hi : i = ⟨0,by simp [plan]⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    cases hi
    cases r <;> simp [plan,trip] at h
end
end Service92
#print axioms Service92.commonInput
#print axioms Service92.cannotMatch

namespace Service92
open WholeReference RailScope92
open scoped BigOperators
open private trains job path control events site leg travel time direction refTable
             recent inflow waiting carried replay initialQueues rules finish vehicle terminal
             samePlatform from WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000


def noRiders : Trace := ⟨fun _ _ => 0,fun _ _ => 0⟩
def vacant (_ : Bool) (_ _ : Station) : ℝ := 0
def order (t : Train) : Nat := if t.1 then 0 else 1
def run : Run () := ⟨plan,order,noRiders,noRiders⟩

theorem flowZero (normal weight r : Bool) (o v : Station) (a b : ℝ) :
    inflow data normal weight r o v a b = 0 := by
  have zero : ∀ t u i j, data.normalOD t u i j = 0 := fun _ _ _ _ => rfl
  simp [inflow,zero]

private theorem emptyLookup {α : Type} (a : Option α) :
    (a.map (fun _ => (0:ℝ))).getD 0 = 0 := by cases a <;> rfl

theorem zeroStart : initialQueues data noRiders = vacant := by
  funext r o v
  simp only [initialQueues,noRiders,flowZero,emptyLookup,add_zero,vacant]

theorem zeroWaiting (s : Table) (start : ℝ) (normal : Bool) (e : Event) (v : Station) :
    waiting data s noRiders start vacant normal false e v = 0 := by
  simp [waiting,noRiders,vacant,flowZero,emptyLookup]

theorem replayEmpty (s : Table) (start : ℝ) (normal : Bool) :
    replay data s noRiders start vacant normal := by
  intro e _ _
  have aboardZero : ∀ v, carried data s noRiders start e v = 0 :=
    fun v => by simp [carried,noRiders]
  have cap : data.capacity = 50 := rfl
  simp only [zeroWaiting,aboardZero,ite_self,Finset.sum_const_zero,lt_self_iff_false,
      if_false,mul_zero,add_zero,sub_zero]
  norm_num [noRiders,cap]

theorem reduced :
    (model ()).feasible data run ↔
    rules data plan.timetable ∧ vehicle data plan.timetable order ∧
      terminal data plan.timetable noRiders noRiders := by
  have full := replayEmpty (refTable data) 0 true
  have normal := replayEmpty plan.timetable data.interruption false
  change replay data (refTable data) noRiders 0 (fun _ _ _ => 0) true at full
  simp only [WholeReference.model,run,zeroStart,full,normal,true_and]

theorem trainIndex (r : Bool) (n : Nat) : (r,n) ∈ trains plan.timetable ↔ n=0 := by
  cases r <;> simp [trains,plan]

theorem jobEq (r : Bool) : job plan.timetable (r,0) = trip r := rfl

theorem lengthEq (r : Bool) : (path plan.timetable (r,0)).length = 16 := by
  cases r <;> rfl

theorem siteEq (r : Bool) (i : Nat) (h : i < 16) :
    site plan.timetable (r,0) i = if r then i else 15-i := by
  have checked : ∀ b : Bool, ∀ j : Fin 16,
      site plan.timetable (b,0) j.val = if b then j.val else 15-j.val := by decide
  exact checked r ⟨i,h⟩

theorem eventBounds (r : Bool) (n i : Nat) :
    ((r,n),i) ∈ events plan.timetable ↔ n=0 ∧ i<16 := by
  simp only [events,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨t,h,j,lt,rfl,rfl⟩
    have h0 := (trainIndex r n).mp h
    rw [h0,lengthEq] at lt
    exact ⟨h0,lt⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(r,0),(trainIndex r 0).mpr rfl,i,by rw [lengthEq]; exact h,rfl,rfl⟩

theorem arcCost (r : Bool) (i : Nat) (h : i < 15) :
    travel data plan.timetable (r,0) i = 26 := by
  have run1 : ∀ a w, data.running a w = 1 := fun _ _ => rfl
  have ne : site plan.timetable (r,0) i ≠ site plan.timetable (r,0) (i+1) := by
    rw [siteEq _ _ (by omega),siteEq _ _ (by omega)]
    split <;> omega
  simp only [travel,if_neg ne,run1]
  norm_num

theorem clockEq (r : Bool) (i : Nat) (h : i < 16) :
    time data plan.timetable ((r,0),i) =
      (if r then (240:ℝ) else 344) + i*26 := by
  have dist : ∀ n : Nat, n < 16 →
      (∑ l ∈ Finset.range n, travel data plan.timetable (r,0) l) = n*26 := by
    intro n hn
    rw [Finset.sum_congr rfl (g:=fun _ => (26:ℝ))
       (fun l hl => arcCost r l (by have := Finset.mem_range.mp hl; omega))]
    simp
  have bound : control plan.timetable (r,0) < 16 := by cases r <;> decide
  unfold time
  rw [dist i h,dist _ bound,jobEq]
  have ctrl : control plan.timetable (r,0) = if r then 10 else 6 := by cases r <;> rfl
  rw [ctrl]
  cases r <;> norm_num [trip]
end
end Service92
#print axioms Service92.flowZero
#print axioms Service92.zeroStart
#print axioms Service92.zeroWaiting
#print axioms Service92.replayEmpty
#print axioms Service92.reduced
#print axioms Service92.trainIndex
#print axioms Service92.siteEq
#print axioms Service92.eventBounds
#print axioms Service92.arcCost
#print axioms Service92.clockEq

namespace Service92
open WholeReference RailScope92
open scoped BigOperators
open private trains job path control events site leg travel time direction refTable
             recent inflow waiting carried replay initialQueues rules finish vehicle terminal
             samePlatform from WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000


theorem timed : rules data plan.timetable := by
  have t0 : data.interruption = 100 := rfl
  have duration : data.duration = 100 := rfl
  have empty : ∀ r, data.earliest r=[] := fun _ => rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [empty,plan]
  · rintro ⟨r,n⟩ h
    obtain rfl := (trainIndex r n).mp h
    dsimp only
    refine ⟨?_,⟨⟨8,by decide⟩,?_⟩,?_⟩ <;> norm_num [jobEq,trip,t0,duration,empty]
  · rintro ⟨r,n⟩ ht ⟨q,m⟩ hu _ lt
    have a := (trainIndex r n).mp ht
    have b := (trainIndex q m).mp hu
    change n<m at lt
    omega
  · rintro ⟨⟨r,n⟩,i⟩ he
    obtain ⟨rfl,hi⟩ := (eventBounds r n i).mp he
    have bound : (200:ℝ) ≤ time data plan.timetable ((r,0),i) := by
      rw [clockEq r i hi]
      split <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
    refine ⟨?_,fun _ _ _ => ?_⟩ <;> rw [t0] <;> linarith [duration]
  · rintro ⟨⟨r,n⟩,i⟩ he ⟨⟨q,m⟩,j⟩ hf ne same
    obtain ⟨rfl,hi⟩ := (eventBounds r n i).mp he
    obtain ⟨rfl,hj⟩ := (eventBounds q m j).mp hf
    have eq : r=q := by simpa [direction,jobEq,trip] using same.1
    subst q
    have si := same.2
    change site plan.timetable (r,0) i = site plan.timetable (r,0) j at si
    rw [siteEq r i hi,siteEq r j hj] at si
    have e : i=j := by split at si <;> omega
    subst j
    contradiction

theorem restored : terminal data plan.timetable noRiders noRiders := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro r
  refine ⟨rfl,0,?_,?_,?_⟩
  · cases r <;> decide
  · cases r <;> change (500:ℝ) = 500 + 600 * ((0:Nat):ℝ) <;> norm_num
  · intro _ _
    simp [noRiders]

theorem chosenOption {A : Type} (test:A→Prop) (measure:A→ℝ) (v:A→ℝ)
    (h:∀ a,test a→0≤v a) : 0 ≤ ((recent test measure).map v).getD 0 := by
  unfold recent
  split
  · next h' => exact h _ (Classical.choose_spec h').1
  · exact le_rfl

theorem serviceEnd (u : Train) (hu : u ∈ trains plan.timetable) :
    0 ≤ time data plan.timetable (finish plan.timetable u) +
          data.preparation (decide (0 < site plan.timetable u (finish plan.timetable u).2)) := by
  rcases u with ⟨r,n⟩
  obtain rfl := (trainIndex r n).mp hu
  have prep : ∀ b, data.preparation b = 5 := fun _ => rfl
  have ef : finish plan.timetable (r,0) = ((r,0),15) := by unfold finish; rw [lengthEq]
  rw [prep,ef,clockEq r 15 (by decide)]
  cases r <;> norm_num

theorem prior (r : Bool) :
    recent (fun u => u ∈ trains plan.timetable ∧ order u < order (r,0) ∧
       (job plan.timetable u).car=(job plan.timetable (r,0)).car)
       (fun u => (order u:ℝ)) = none := by
  unfold recent
  apply dif_neg
  rintro ⟨⟨q,n⟩,⟨hu,hlt,hcar⟩,_⟩
  obtain rfl := (trainIndex q n).mp hu
  cases q <;> cases r <;> simp [order,jobEq,trip] at hlt hcar

theorem cars : vehicle data plan.timetable order := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨r,n⟩ ht ⟨q,m⟩ hu ne
    obtain rfl := (trainIndex r n).mp ht
    obtain rfl := (trainIndex q m).mp hu
    cases r <;> cases q <;> simp [order] at ne ⊢
  · rintro ⟨r,n⟩ ht ⟨q,m⟩ hu lt
    obtain rfl := (trainIndex r n).mp ht
    obtain rfl := (trainIndex q m).mp hu
    rw [clockEq r 0 (by decide),clockEq q 0 (by decide)] at lt
    cases r <;> cases q <;> norm_num [order] at lt ⊢
  · rintro ⟨r,n⟩ ht
    obtain rfl := (trainIndex r n).mp ht
    have av : ∀ c, data.available c = 0 := fun _ => rfl
    dsimp only
    rw [prior r]
    refine ⟨?_,?_,?_⟩
    · cases r <;> rfl
    · rw [clockEq r 0 (by decide)]
      cases r <;> norm_num [av]
    · intro _ c _
      simp only [av,Option.map_none,Option.getD_none]
      apply chosenOption
      intro u hu
      exact serviceEnd u hu.1

theorem publicFeasible : (model ()).feasible data run :=
  reduced.mpr ⟨timed,cars,restored⟩

/-- Separation of the currently reindexed service table, for every possible
fill of all five extra input tables. No assertion about alternative encodings. -/
theorem separated : (model ()).accepts data ∧
    (∃ lim ref queues initial stationary,
       externalInputs () data lim ref queues initial stationary) ∧
    ∀ lim ref queues initial stationary, ¬samePairs () data lim ref queues initial stationary := by
  refine ⟨commonInput.1,commonInput.2,?_⟩
  intro lim ref queues initial stationary eq
  exact cannotMatch lim ref queues initial stationary _
    (((eq commonInput.1).2 plan ((model ()).value data run)).mpr ⟨run,publicFeasible,rfl,rfl⟩)
end
end Service92
#print axioms Service92.timed
#print axioms Service92.restored
#print axioms Service92.chosenOption
#print axioms Service92.serviceEnd
#print axioms Service92.prior
#print axioms Service92.cars
#print axioms Service92.publicFeasible
#print axioms Service92.separated

namespace Service92
open WholeReference RailScope92
open scoped BigOperators
open private trains job path control events site leg travel time direction refTable
             recent inflow waiting carried replay initialQueues rules finish vehicle terminal
             samePlatform from WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000


/-- A necessary ETA identity for the *actual* submitted rows, independently
of car assignments, the objective and the hidden station time tables. -/
theorem lastClock {p : GParam} {d : GInput p} {plan' : GPlan p} {value : GValue p}
    {lim ref queues initial stationary}
    (ok : externalInputs p d lim ref queues initial stationary)
    (sol : submittedPairs p d lim ref queues initial stationary plan' value)
    (r : Bool) (t : Fin (plan'.timetable (!r)).length)
    (last : t.val.succ = (plan'.timetable (!r)).length) :
    ((plan'.timetable (!r)).get t).eta ∈ d.referenceEta (!r) := by
  obtain ⟨x,rows,obs,_⟩ := sol
  change x.1.1.1.1 = plan' at obs
  subst plan'
  obtain ⟨n,_,_,_,mask,geo,_,_,_,_,_,_,_,_,_,_,_,_,terminal⟩ := rows
  have bound := (terminal r t 0 ⟨last,Nat.zero_le _⟩).1
  have steps := (mask r t).2
  rw [if_neg bound] at steps
  let i : Fin 32 := if r then 9 else 5
  have active : i.val ≤ x.1.1.2.2.1 r t.val := by
    rw [steps]
    dsimp only [i]
    cases r <;> decide
  have shape := geo r t i active
  have loc := shape.1
  rw [if_neg bound] at loc
  have atControl : (x.1.1.2.2.2 r t.val i).val =
      if r then (9 : Fin 15).val else (9 : Fin 15).val.succ := by
    rw [loc]
    dsimp only [i]
    cases r <;> rfl
  have depart := shape.2.2.1
  rw [if_neg bound] at depart
  have eq := depart atControl
  have finishTime := (terminal r t i ⟨last,active⟩).2.1
  have idx := (n r).2.2.2
  have refEq := (ok.2 r).2 ⟨_,idx⟩ _ atControl
  have key := eq.symm.trans (finishTime.trans refEq)
  rw [key]
  exact List.get_mem _ _ idx

theorem physicalClock (r : Bool) :
    time data plan.timetable ((r,0),if r then 9 else 5) = 474 := by
  rw [clockEq r _ (by cases r <;> decide)]
  cases r <;> norm_num

theorem physicalStation (r : Bool) :
    site plan.timetable (r,0) (if r then 9 else 5) = (if r then 9 else 10) := by
  cases r <;> rfl

theorem earliestReference : ∀ r : Bool, ∀ a ∈ data.referenceEta r, (500:ℝ) ≤ a := by
  intro r a h
  change a ∈ (List.range (if r then 180 else 171)).map
      (fun i : Nat => (500:ℝ) + 600 * (i:ℝ)) at h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem impossibleRetiming {plan' : GPlan ()} {value : GValue ()}
    {lim ref queues initial stationary}
    (ok : externalInputs () data lim ref queues initial stationary)
    (sol : submittedPairs () data lim ref queues initial stationary plan' value)
    (r : Bool) (t : Fin (plan'.timetable (!r)).length)
    (last : t.val.succ = (plan'.timetable (!r)).length) :
    ((plan'.timetable (!r)).get t).eta ≠
      time data plan.timetable ((r,0),if r then 9 else 5) := by
  have h := earliestReference _ _ (lastClock ok sol r t last)
  rw [physicalClock]
  linarith
end
end Service92
#print axioms Service92.lastClock
#print axioms Service92.physicalClock
#print axioms Service92.physicalStation
#print axioms Service92.earliestReference
#print axioms Service92.impossibleRetiming

theorem checkedInputProjection :
    (∃ d : GInput (), (WholeReference.model ()).accepts d ∧
      ∃ a b c e f, externalInputs () d a b c e f) ∧
    (∃ d : GInput (), (WholeReference.model ()).accepts d ∧
      ¬ ∃ a b c e f, externalInputs () d a b c e f) ∧
    (∀ p : GParam, ∀ d : GInput p, (WholeReference.model p).accepts d →
      ((∃ a b c e f, externalInputs p d a b c e f) ↔
       ∀ r : Bool, ∀ i : Fin (d.earliest r).length,
        d.available (d.disruptedCar r i.val) = (d.earliest r).get i)) :=
  ⟨⟨_, RailScope92.sampleBoth.1, _, _, _, _, _, RailScope92.sampleBoth.2⟩,
    ⟨_, RailScope92.inputGap⟩, fun _ _ h => RailScope92.publicDomainProjection h⟩
#print axioms checkedInputProjection

theorem checkedFamilySeparation :
    ∃ d : GInput (), (WholeReference.model ()).accepts d ∧
      (∃ a b c e f, externalInputs () d a b c e f) ∧
      ∀ a b c e f, ¬ samePairs () d a b c e f :=
  ⟨Service92.data, Service92.separated⟩
#print axioms checkedFamilySeparation

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4, externalInputs p d aux0 aux1 aux2 aux3 aux4 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 :=
  by
    obtain ⟨d,h,⟨a,b,c,e,f,ok⟩,ne⟩ := checkedFamilySeparation
    exact ⟨(),d,h,a,b,c,e,f,ok,ne a b c e f⟩
#print axioms extensionWitness
