import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 4500000

namespace BrokenDeparture
open WholeReference
abbrev P : Parameter := ⟨1,1,2,1,fun _ => 2⟩
def noneMade : Itinerary P := ⟨fun _ _ => 0,fun _ _ => 0⟩
def empty : Iteration P := ⟨fun _ _ _ => 0,fun _ => 0,fun _ => noneMade⟩
def D : Input P where
 storage := fun _ => 1
 tripTime := fun _ => 1
 vehicleCapacity := 1/2
 work := 2
 day := 3
 demand := fun o _ => 1+o.val
 prob := fun _ => 1/2
 discount := 0
 deliveryReward := fun _ => ⟨0,[],0⟩
 holding := fun _ => ⟨0,[],0⟩
 shortage := fun _ => ⟨0,[],0⟩
 visitCost := fun _ => 1
 initial := fun _ => false
 policy := fun _ => noneMade
 simLength := fun _ => 1
 priorWeight := fun _ _ => 1
 prior := fun _ _ _ => 1/3
theorem allowed0 (s : State P) : allowed D s noneMade := by
  simp [allowed,noneMade,D,stock,total]
  intro c; split <;> norm_num
theorem accept : (model P).accepts D := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,allowed0⟩
  all_goals try norm_num [P,D,O,ordered,A,Fin.sum_univ_succ]
  all_goals intro i j h
  all_goals have hh := congrFun h (0 : Fin 1)
  all_goals exact Fin.ext (by simpa using hh)
theorem bill (s : State P) (x : Itinerary P) :
 gain D empty.continuation s x = -(x.visits 0 0:ℝ) := by
  simp [gain,D,immediate,tariff,interpolate,count,P,C,V]
theorem full : (model P).feasible D (fun _ => empty) := by
  intro u
  refine ⟨?_,?_⟩
  · intro c s k
    refine ⟨fun n q _ => ?_,⟨0,0,?_,?_⟩⟩
    all_goals norm_num [empty,D,immediate,tariff,interpolate,localOK,stock]
    all_goals split <;> norm_num
  · intro s
    refine ⟨fun h _ => ?_,⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩,?_,?_⟩,allowed0 s,?_⟩
    · simp [allocationValue,empty]
    · norm_num [allocationOK,D,P]
    · simp [allocationValue,empty]
    · intro alt ha
      change gain D empty.continuation s alt ≤ gain D empty.continuation s noneMade ∧ _
      rw [bill,bill]
      constructor
      · simp [noneMade]
      · intro he
        left
        change -(alt.visits 0 0:ℝ) = gain D empty.continuation s noneMade at he
        rw [bill] at he
        have hz : alt.visits 0 0 = 0 := by simpa [noneMade] using he
        have hu := ha.2.1 0 0
        rw [hz,Nat.cast_zero,mul_zero] at hu
        have hq := le_antisymm hu.2 hu.1
        have : alt=noneMade := by
          cases alt with
          | mk visit qty =>
            simp only [noneMade,Itinerary.mk.injEq]
            exact ⟨by funext c v; rw [Subsingleton.elim c 0,Subsingleton.elim v 0]; exact hz,
                   by funext c v; rw [Subsingleton.elim c 0,Subsingleton.elim v 0]; exact hq⟩
        rw [this]
        rfl
end BrokenDeparture

namespace SharedCapacity
open WholeReference BrokenDeparture ModelJudge
def prior (s : State P) : Itinerary P :=
  ⟨fun _ _ => if s 0 then 2 else 1,fun _ _ => if s 0 then 0 else 1⟩
def J : Input P := { D with vehicleCapacity:=1, policy:=prior }
theorem allowedNone (s : State P) : allowed J s noneMade := by
  simp [allowed,noneMade,J,D,stock,total]
  intro c; split <;> norm_num
theorem lawful (s : State P) : allowed J s (prior s) := by
  by_cases h : s 0 = true
  · norm_num [allowed,J,D,stock,total,prior,P,C,V,Fin.forall_fin_succ,h]
  · norm_num [allowed,J,D,stock,total,prior,P,C,V,Fin.forall_fin_succ,h]
theorem accepted : (model P).accepts J := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lawful⟩
  all_goals try norm_num [P,J,D,O,ordered,A,Fin.sum_univ_succ]
  all_goals intro i j h
  all_goals have hh := congrFun h (0 : Fin 1)
  all_goals exact Fin.ext (by simpa using hh)
theorem bill (s : State P) (x : Itinerary P) :
 gain J empty.continuation s x = -(x.visits 0 0:ℝ) := by
  simp [gain,J,D,immediate,tariff,interpolate,count,P,C,V]
theorem full : (model P).feasible J (fun _ => empty) := by
  intro u
  refine ⟨?_,?_⟩
  · intro c s k
    refine ⟨fun n q _ => ?_,⟨0,0,?_,?_⟩⟩
    all_goals norm_num [empty,J,D,immediate,tariff,interpolate,localOK,stock]
    all_goals split <;> norm_num
  · intro s
    refine ⟨fun h _ => ?_,⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩,?_,?_⟩,allowedNone s,?_⟩
    · simp [allocationValue,empty]
    · norm_num [allocationOK,J,D,P]
    · simp [allocationValue,empty]
    · intro alt ha
      change gain J empty.continuation s alt ≤ gain J empty.continuation s noneMade ∧ _
      rw [bill,bill]
      constructor
      · simp [noneMade]
      · intro he
        left
        change -(alt.visits 0 0:ℝ) = gain J empty.continuation s noneMade at he
        rw [bill] at he
        have hz : alt.visits 0 0 = 0 := by simpa [noneMade] using he
        have hu := ha.2.1 0 0
        rw [hz,Nat.cast_zero,mul_zero] at hu
        have hq := le_antisymm hu.2 hu.1
        have : alt=noneMade := by
          cases alt with
          | mk visit qty =>
            simp only [noneMade,Itinerary.mk.injEq]
            exact ⟨by funext c v; rw [Subsingleton.elim c 0,Subsingleton.elim v 0]; exact hz,
                   by funext c v; rw [Subsingleton.elim c 0,Subsingleton.elim v 0]; exact hq⟩
        rw [this]
        rfl

end SharedCapacity

namespace Manuscript
abbrev Models := ∀ p : GParam, ModelJudge.Model (GInput p) (GPlan p) (GValue p)
open WholeReference BrokenDeparture

/-- The header is the compiled parameterized AST, including L70 and L71.
    In particular the number of slots is shared across all states. -/
def Header (p : GParam) (d : GInput p) (n : ℕ) : Prop :=
  ∃ budget init storage demand cap go back stop earliest latest reward hold shortage,
    externalInputs p d n budget init storage demand cap go back stop earliest latest reward hold shortage

/-- A projection of just S1, S2, S3 (visit count), S8, S8' from the
    manuscript (L187–189 and L194–195). The omitted constraints can only
    reduce the set of actions. A zero delivery does not erase a visit. -/
def Schedule {p : GParam} (d : GInput p) (n : ℕ) (visits : C p → ℕ) : Prop :=
  ∃ (z : V p → Fin n → C p → Bool) (u : V p → Fin n → ℝ),
    (∀ v t, (∑ c, if z v t c then (1:ℕ) else 0) ≤ 1 ∧
      (∀ r : Fin n, t.val = r.val + 1 →
        (∑ c, if z v t c then (1:ℕ) else 0) ≤ (∑ c, if z v r c then (1:ℕ) else 0) ∧
        u v r + (∑ c, d.tripTime c * ↑(if z v r c then (1:ℕ) else 0)) ≤ u v t) ∧
      0 ≤ u v t ∧ u v t ≤ d.day * ↑(∑ c, if z v t c then (1:ℕ) else 0)) ∧
    ∀ c, visits c = ∑ v, ∑ t, if z v t c then (1:ℕ) else 0

/-- Check the row projection against the compiled AST on every inventory
    vector. The original policy is only required to be feasible, so the
    Bellman row is not imposed on the given initial policy. -/
theorem projects {p : GParam} {d : GInput p} {n : ℕ} {budget init storage demand cap
    go back stop earliest latest reward hold shortage x}
    (h : feasibleRows p d n budget init storage demand cap go back stop earliest latest
      reward hold shortage x) (state : C p → ℕ) (ok : ∀ i, state i ≤ storage i) :
    Schedule d n (fun i => (x.1 state i).1) := by
  obtain ⟨_,z,_,u,_,_,_,_,truck,customer,_⟩ := h.1 state ok
  refine ⟨z,u,?_,fun c => (customer c).1⟩
  intro v t
  have a := (truck v).2.2.2.2 t
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩

/-- L112, L151: the given policy must supply a feasible action in every
    state. Only the visits are retained, allowing all private schedules.
    The header and the initial policy refer to the same instance. -/
def Preserves (s : Models) : Prop :=
  ∀ (p : GParam) (d : GInput p) (x : (s p).Raw d), (s p).feasible d x →
    ∃ n : ℕ, Header p d n ∧ ∀ state, Schedule d n (count (d.policy state))

/-- An independent domain obstruction computed directly from the compiled
    capacity row. The main proof below uses integral capacity instead. -/
theorem fractional {s : Models} (h : Preserves s) :
    ¬ PlanGraph.Equivalent (model P) (s P) := by
  intro eqv
  have r : ∃ y v, PlanGraph.Reachable (model P) D y v := ⟨_,_,_,full,rfl,rfl⟩
  obtain ⟨y,v,r⟩ := r
  obtain ⟨x,hx,_,_⟩ := (eqv.2 D accept y v).mp r
  obtain ⟨_,⟨_,_,_,_,cap,_,_,_,_,_,_,_,_,rows⟩,_⟩ := h P D x hx
  have he := rows.1.2.2.2.2.2.2.2.1
  have hi : 1 ≤ (cap:ℝ) := by exact_mod_cast rows.1.2.2.2.2.2.2.1
  rw [he] at hi
  norm_num [D] at hi

open SharedCapacity

/-- With one customer and one vehicle, positive trip time forbids a used
    slot followed by an unused slot. S2 forbids the opposite transition.
    This is a derived consequence for any number of slots, including 0. -/
theorem constantSlots {n : ℕ} {z : Fin n → ℕ} {u : Fin n → ℝ}
    (box : ∀ t, z t ≤ 1 ∧ 0 ≤ u t ∧ u t ≤ 3 * z t)
    (step : ∀ r t : Fin n, t.val = r.val+1 → z t ≤ z r ∧ u r + z r ≤ u t) :
    (∑ t, z t) = 0 ∨ (∑ t, z t) = n := by
  cases n with
  | zero => left; simp
  | succ n =>
    have same (t : Fin (n+1)) : z t = z 0 := by
      obtain ⟨i,hi⟩ := t
      induction i with
      | zero => rfl
      | succ i ih =>
        have li : i < n+1 := by omega
        let r : Fin (n+1) := ⟨i,li⟩
        let t : Fin (n+1) := ⟨i+1,hi⟩
        have prev : z r = z 0 := ih li
        obtain ⟨ord,travel⟩ := step r t rfl
        obtain ⟨bound,before,_⟩ := box r
        have after := (box t).2.2
        change z t = z 0
        by_cases hz : z t = 0
        · rw [hz,Nat.cast_zero,mul_zero] at after
          have v : (z r:ℝ) ≤ 0 := by linarith
          have v' : z r ≤ 0 := by exact_mod_cast v
          omega
        · omega
    rw [Finset.sum_congr (s₂:=Finset.univ) (g:=fun _ => z 0) rfl (fun i _ => same i)]
    have hz := (box 0).1
    have : z 0 = 0 ∨ z 0 = 1 := by omega
    rcases this with h | h <;> simp [h]

theorem allOrNone {n : ℕ} {k : C P → ℕ} (h : Schedule J n k) :
    k 0 = 0 ∨ k 0 = n := by
  obtain ⟨z,u,truck,customer⟩ := h
  have total := customer 0
  simp only [P, Fin.sum_univ_one] at total
  rw [total]
  apply constantSlots (u := u 0)
  · intro t
    have a := truck 0 t
    exact ⟨by simpa only [P,Fin.sum_univ_one] using a.1,a.2.2.1,by simpa only [J,D,P,Fin.sum_univ_one,one_mul] using a.2.2.2⟩
  · intro r t eq
    have uniq {M : Type} [AddCommMonoid M] (g : C P → M) :
        (∑ c, g c) = g 0 := Fin.sum_univ_one g
    have step := (truck 0 t).2.1 r eq
    rw [uniq,uniq,uniq] at step
    simpa only [J,D,one_mul] using step

theorem rejected : ¬ ∃ s : Models,
    (∀ p, PlanGraph.Equivalent (WholeReference.model p) (s p)) ∧ Preserves s := by
  rintro ⟨s,eqv,h⟩
  have r : ∃ y v, PlanGraph.Reachable (model P) J y v :=
    ⟨_,_,_,SharedCapacity.full,rfl,rfl⟩
  obtain ⟨y,v,r⟩ := r
  obtain ⟨x,hx,_,_⟩ := ((eqv P).2 J accepted y v).mp r
  obtain ⟨n,_,schedules⟩ := h P J x hx
  have a := allOrNone (schedules (fun _ => false))
  have b := allOrNone (schedules (fun _ => true))
  norm_num [J,SharedCapacity.prior,count,P,V] at a b
  omega
end Manuscript
#print axioms Manuscript.projects
#print axioms Manuscript.fractional
#print axioms Manuscript.rejected
