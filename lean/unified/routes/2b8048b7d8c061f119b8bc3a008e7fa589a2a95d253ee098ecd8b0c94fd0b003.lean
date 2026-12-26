import Repair
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Orig492
open WholeReference
set_option linter.unusedVariables false
abbrev p : Parameter := ⟨1,1,2,1,fun _ => 1⟩
def rest : Itinerary p := ⟨fun _ _ => 0,fun _ _ => 0⟩
def d : Input p where
  storage := fun _ => 1
  tripTime := fun _ => 1/2
  vehicleCapacity := 1
  work := 1/2
  day := 1
  demand := fun o _ => 1 + (o.val:ℝ)
  prob := fun _ => 1/2
  discount := 0
  deliveryReward := fun _ => ⟨1,[],0⟩
  holding := fun _ => ⟨0,[],0⟩
  shortage := fun _ => ⟨0,[],0⟩
  visitCost := fun _ => 1
  initial := fun _ => false
  policy := fun _ => rest
  simLength := fun _ => 1
  priorWeight := fun _ _ => 1
  prior := fun _ _ _ => 1/2
def x : Plan p := fun _ => ⟨fun _ _ _ => 1,fun _ => 1,fun _ => rest⟩
theorem lawful (s : State p) : allowed d s rest := by
  norm_num [allowed,d,p,rest,total,C,V,Fin.sum_univ_one,stock]
  all_goals intro c; split <;> norm_num
theorem ok : (model p).accepts d := by
  have hi : Function.Injective d.demand := by
    intro i j h
    have e := congrFun h (0 : C p)
    simp [d] at e
    exact Fin.ext e
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,hi,?_,?_,lawful⟩
  all_goals norm_num [d,p,ordered,O,A,Fin.sum_univ_two]
theorem g (s : State p) (a : Itinerary p) : gain d (fun _ => 1) s a = 1 - (a.visits 0 0:ℝ) := by
  simp [gain,count,immediate,tariff,interpolate,d,p,C,V,Fin.sum_univ_one]
theorem best (s : State p) : improvedOK d (fun _ => 1) s rest := by
  refine ⟨lawful s,?_⟩
  intro a ha
  rw [g,g]
  have hz : rest.visits 0 0 = 0 := rfl
  rw [hz]
  constructor
  · simp
  intro h
  left
  have hv : a.visits 0 0 = 0 := by simpa using h
  have hq := ha.2.1 0 0
  rw [hv,Nat.cast_zero,mul_zero] at hq
  have he : a.quantity 0 0 = 0 := le_antisymm hq.2 hq.1
  have ae : a = rest := by
    have av : a.visits = rest.visits := by
      funext c v
      rw [Subsingleton.elim c 0,Subsingleton.elim v 0]
      exact hv
    have aq : a.quantity = rest.quantity := by
      funext c v
      rw [Subsingleton.elim c 0,Subsingleton.elim v 0]
      exact he
    cases a
    simp_all only [rest,Itinerary.mk.injEq]
  rw [ae]
theorem legal : (model p).feasible d x := by
  intro u
  constructor
  · intro c s k
    constructor
    · intro n q hn
      simp [immediate,tariff,interpolate,d,x]
    · refine ⟨0,0,?_,?_⟩
      · simp [localOK,stock,d]
        split <;> norm_num
      · simp [immediate,tariff,interpolate,d,x]
  intro s
  refine ⟨?_,?_,best s⟩
  · intro a _
    simp [allocationValue,x,p,C,Fin.sum_univ_one]
  · refine ⟨fun c => ⟨0,by simp⟩,?_,?_⟩
    · simp [allocationOK,d,p]
    · simp [allocationValue,x,p,C,Fin.sum_univ_one]
-- Audit the last-round feasibility filter only. Keep the same LP, allocation,
-- allowable trip, and lexicographic tie conditions as the submitted formulas.
-- Use a single update. This makes the earlier-round requirement vacuous.
def beforeMax (d : Input p) (y : Plan p) := ∀ u,
  Visits.lp d (Visits.priorPolicy d y u) u (y u).customer ∧
  (∀ s, (∀ a, allocationOK d a → allocationValue (y u).customer s a ≤ (y u).continuation s) ∧
    ∃ a, allocationOK d a ∧ allocationValue (y u).customer s a = (y u).continuation s) ∧
  (∀ s, allowed d s ((y u).improved s)) ∧
  (∀ s a, allowed d s a → gain d (y u).continuation s a =
      gain d (y u).continuation s ((y u).improved s) →
      lexKey ((y u).improved s) = lexKey a ∨
      List.Lex (· < ·) (lexKey ((y u).improved s)) (lexKey a)) ∧
  (u.val+1 < p.updates → ∀ s, improvedOK d (y u).continuation s ((y u).improved s))
def trip : Itinerary p := ⟨fun _ _ => 1,fun _ _ => 0⟩
def y : Plan p := fun _ => ⟨fun _ _ _ => 1,fun _ => 1,fun _ => trip⟩
theorem allowedTrip (s : State p) : allowed d s trip := by
  norm_num [allowed,d,p,trip,total,C,V,Fin.sum_univ_one,stock]
  all_goals intro c; split <;> norm_num
theorem keys (a : Itinerary p) :
    lexKey a = [(a.visits 0 0:ℝ), a.quantity 0 0] := by rfl
theorem before : beforeMax d y := by
  intro u
  have prev := (Visits.same (d:=d) (x:=x) ok).mpr legal u
  refine ⟨?_,prev.2.1,allowedTrip,?_,?_⟩
  · have old := prev.1
    have zero : u.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.isLt)
    simp only [Visits.priorPolicy,zero,if_true,x,y] at old ⊢
    exact old
  · intro s a ha he
    change gain d (fun _ => 1) s a = gain d (fun _ => 1) s trip at he
    rw [g,g] at he
    have h : (a.visits 0 0:ℝ) = (trip.visits 0 0:ℝ) := by linarith
    change lexKey trip = lexKey a ∨ List.Lex (· < ·) (lexKey trip) (lexKey a)
    rw [keys,keys,h]
    rcases eq_or_lt_of_le (ha.2.1 0 0).1 with e|l
    · left; rw [← e]; rfl
    · exact Or.inr (List.Lex.cons (List.Lex.rel l))
  · intro h; change u.val + 1 < 1 at h; omega

theorem rejected : ¬ (Visits.original p).feasible d y := by
  intro h
  have h' := ((Visits.same (d:=d) (x:=y) ok).mp h 0).2 d.initial
  have bad := (h'.2.2.2 rest (lawful _)).1
  change gain d (fun _ => 1) d.initial rest ≤ gain d (fun _ => 1) d.initial trip at bad
  rw [g,g] at bad
  norm_num [rest,trip] at bad

theorem extra_filter : (model p).accepts d ∧ beforeMax d y ∧
    ¬ (Visits.original p).feasible d y := ⟨ok,before,rejected⟩
#print axioms Orig492.extra_filter
#check Orig492.extra_filter
end Orig492
end

noncomputable section
namespace Exact492
open WholeReference PlanGraph Orig492
open scoped BigOperators

def literal : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (model p).accepts
  feasible := beforeMax
  observe := fun _ z => z
  value := fun a z => ∑ s, gain a (z 0).continuation s ((z 0).improved s)
  sense := .max

theorem separated :
    (model p).accepts d ∧ literal.feasible d y ∧ ¬ (model p).feasible d y := by
  refine ⟨ok,before,?_⟩
  intro h
  exact rejected ((Visits.same (d:=d) (x:=y) ok).mpr h)

theorem result :
    ¬ Equivalent (R15.finalOnly (model p) 0) literal := by
  intro h
  have raw : Reachable literal d y (literal.value d y) := ⟨y,before,rfl,rfl⟩
  obtain ⟨z,hz,eq,_⟩ := (h.2 d ok _ _).mpr raw
  change z = y at eq
  exact separated.2.2 (eq ▸ (show (model p).feasible d z from hz))
end Exact492
end
#print axioms Exact492.separated
#check Exact492.separated
#print axioms Exact492.result
#check Exact492.result
