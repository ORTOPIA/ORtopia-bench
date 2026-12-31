import PlanGraph
import Submission

/- Operational time is counted from one in the submitted formulas and
from zero in the public instance. Reindex data and decisions together.
A policy may give arbitrary answers on public histories of zero mass.
Complete only inadmissible answers, using legal empty self-transport.
The comparisons below keep every admissible action, including actions
off the support, and reprove the full undiscounted reward. -/
namespace FleetAligned
open FleetArrivalScopes PlanGraph
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5800

-- Use the imported rolling-window operations, including the recurrences.
open private admissible next reward everyHistory expected from SelectedModel

variable {p : Parameter}

theorem refFeasible (d : Input p) (a : Plan p) :
    (WholeReference.model p).feasible d a ↔ everyHistory .rolling d a p.periods 0 d.initial :=
  Iff.rfl

theorem refValue (d : Input p) (a : Plan p) :
    (WholeReference.model p).value d a = expected .rolling d a p.periods 0 d.initial :=
  rfl

def oneBased (d : Input p) : Input p := {d with
  mass := fun t => d.mass (t-1)
  emptyCost := fun t => d.emptyCost (t-1)
  profit := fun t => d.profit (t-1)}

def shift (a : Plan p) : Plan p := ⟨fun t => a.choose (t+1)⟩
def encode (a : Plan p) : Plan p := ⟨fun t => a.choose (t-1)⟩

theorem inverse (a : Plan p) : shift (encode a) = a := by
  cases a
  rfl

def safe (s : State p) : Action p :=
  ⟨fun i j k => if i = j then (if h : 0 < p.window then s i k ⟨0,h⟩ else 0) else 0,
   fun _ _ _ _ => 0⟩

theorem safeOK (s : State p) (v : Demand p) : admissible s v (safe s) := by
  simp [admissible,safe]

def complete (a : Plan p) : Plan p :=
  ⟨fun t s v => if admissible s v (a.choose t s v) then a.choose t s v else safe s⟩

theorem intact (a : Plan p) (t : Nat) (s : State p) (v : Demand p)
    (h : admissible s v (a.choose t s v)) : (complete a).choose t s v = a.choose t s v := by
  exact if_pos h

theorem total (a : Plan p) (t : Nat) (s : State p) (v : Demand p) :
    admissible s v ((complete a).choose t s v) := by
  by_cases ok : admissible s v (a.choose t s v)
  · rw [intact _ _ _ _ ok]
    exact ok
  · change admissible s v (if admissible s v (a.choose t s v) then _ else _)
    rw [if_neg ok]
    exact safeOK s v

theorem stable (a : Plan p) : complete (complete a) = complete a := by
  apply congrArg Plan.mk
  funext t s v
  exact intact _ _ _ _ (total a t s v)

theorem periods (d : Input p) (a : Plan p) (w : 0 < p.window) :
    (submitted p).feasible (oneBased d) a ↔
      ∀ t : Nat, t < p.periods → ∀ s v, admissible s v ((shift a).choose t s v) := by
  constructor
  · rintro ⟨z,hz,h⟩ t ht s v
    have ez : z = ⟨0,w⟩ := Fin.ext hz
    subst z
    have hs := h (t+1) ⟨by omega, by omega⟩ s v
    simpa only [admissible,shift,dif_pos w,Finset.sum_add_distrib] using hs
  · intro h
    refine ⟨⟨0,w⟩,rfl,?_⟩
    intro t ht s v
    have hs := h (t-1) (by omega) s v
    simpa only [admissible,shift,dif_pos w,Finset.sum_add_distrib,
      show t-1+1=t by omega] using hs

theorem onSupport (d : Input p) (b : Plan p)
    (good : ∀ t : Nat, t < p.periods → ∀ s v, admissible s v (b.choose t s v))
    (n t : Nat) (s : State p) (ht : n+t=p.periods) :
    everyHistory .rolling d b n t s := by
  induction n generalizing t s with
  | zero => trivial
  | succ n ih =>
    rw [everyHistory]
    intro v _
    exact ⟨good t (by omega) s v,ih (t+1) _ (by omega)⟩

theorem preserve (d : Input p) (a : Plan p)
    (mass : ∀ t, t < p.periods → ∀ v, 0 ≤ d.mass t v)
    (n t : Nat) (s : State p) (ht : n+t=p.periods)
    (h : everyHistory .rolling d a n t s) :
    expected .rolling d (complete a) n t s = expected .rolling d a n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [expected,expected]
    apply tsum_congr
    intro v
    rcases (mass t (by omega) v).eq_or_lt with zero|pos
    · simp only [← zero,zero_mul]
    · rw [everyHistory] at h
      obtain ⟨ok,tail⟩ := h v pos
      dsimp only
      rw [intact a t s v ok,ih (t+1) _ (by omega) tail]

def pay (d : Input p) (t : Nat) (x : Action p) : ℝ :=
  (∑ i, ∑ j, ∑ k, (0-d.emptyCost t i j k) * (x.empty i j k : ℝ)) +
  ∑ i, ∑ j, ∑ k, ∑ c, d.profit t i j k c * (x.loaded i j k c : ℝ)

def backwards (d : Input p) (a : Plan p) : Nat → State p → ℝ :=
  Nat.rec (motive := fun _ => State p → ℝ) (fun _ => 0)
    (fun n cont s => ∑' v : Demand p,
      let u := p.periods - n
      let x := a.choose u s v
      d.mass u v * (pay d u x + cont (next .rolling d s u x)))

theorem subValue (d : Input p) (a : Plan p) :
    (submitted p).value d a = backwards d a p.periods d.initial := rfl

theorem indexReward (d : Input p) (a : Plan p) (n t : Nat) (s : State p)
    (ht : n+t=p.periods) :
    backwards (oneBased d) a n s = expected .rolling d (shift a) n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [expected]
    change (∑' v : Demand p, (oneBased d).mass (p.periods-n) v *
      (pay (oneBased d) (p.periods-n) (a.choose (p.periods-n) s v) +
        backwards (oneBased d) a n (next .rolling (oneBased d) s (p.periods-n)
          (a.choose (p.periods-n) s v)))) = _
    apply tsum_congr
    intro v
    rw [show p.periods-n=t+1 by omega, ih (t+1) _ (by omega)]
    simp only [oneBased, shift, Nat.add_sub_cancel, pay, reward,
      Finset.sum_add_distrib, zero_sub]
    rfl

theorem objective (d : Input p) (a : Plan p) :
    (submitted p).value (oneBased d) a = (WholeReference.model p).value d (shift a) := by
  rw [subValue,refValue]
  exact indexReward d a _ _ _ rfl

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  { WholeReference.model p with observe := fun _ x => complete x }
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := (WholeReference.model p).accepts
  feasible := fun d x => (submitted p).feasible (oneBased d) x
  observe := fun _ x => complete (shift x)
  value := fun d x => (submitted p).value (oneBased d) x
  sense := (submitted p).sense

-- No selected action of a feasible submitted policy is forgotten, even
-- at an in-horizon state or demand having probability zero.
theorem retains (d : Input p) (a : Plan p)
    (hd : (WholeReference.model p).accepts d)
    (ha : (submitted p).feasible (oneBased d) a)
    (t : Nat) (ht : t < p.periods) (s : State p) (v : Demand p) :
    ((candGraph p).observe d a).choose t s v = a.choose (t+1) s v :=
  intact (shift a) t s v ((periods d a hd.1.2.1).mp ha t ht s v)

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d hd x hx
    change (WholeReference.model p).accepts d at hd
    change Plan p at x
    change (WholeReference.model p).feasible d x at hx
    refine ⟨encode (complete x), (periods d _ hd.1.2.1).mpr ?_, ?_, ?_⟩
    · rw [inverse]
      exact fun t _ => total x t
    · change complete (shift (encode (complete x))) = complete x
      rw [inverse,stable]
    · change (submitted p).value (oneBased d) (encode (complete x)) =
        (WholeReference.model p).value d x
      rw [objective, inverse, refValue, refValue]
      exact preserve d x (fun t h => (hd.1.2.2.2.2.2 t h).1) _ _ _ rfl
        ((refFeasible d x).mp hx)
  · intro d hd y hy
    change (WholeReference.model p).accepts d at hd
    change Plan p at y
    refine ⟨shift y, ?_, rfl, (objective d y).symm⟩
    exact (refFeasible d _).mpr (onSupport d _ ((periods d _ hd.1.2.1).mp hy) _ _ _ rfl)

end
end FleetAligned
#print axioms FleetAligned.refFeasible
#print axioms FleetAligned.refValue
#print axioms FleetAligned.intact
#print axioms FleetAligned.total
#print axioms FleetAligned.periods
#print axioms FleetAligned.onSupport
#print axioms FleetAligned.preserve
#print axioms FleetAligned.objective
#print axioms FleetAligned.retains
#print axioms FleetAligned.operational

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

namespace FleetRaw
open FleetArrivalScopes
open scoped BigOperators
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- One decision date and one location, vehicle type, customer and arrival slot.
abbrev P : Parameter := ⟨1,1,1,1,1⟩
def zeroDemand : Demand P := fun _ _ _ => 0
def zeroFleet : State P := fun _ _ _ => 0
def mass (v : Demand P) : ℝ := if v = zeroDemand then 1 else 0

def D : Input P :=
  ⟨fun _ _ => 1,zeroFleet,fun _ => mass, fun _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩

-- All observed date-zero vehicles are left in place. The off-horizon date
-- one asks for a single empty movement, including from an empty system.
def X : Plan P := ⟨fun t s _ =>
  ⟨fun i _ k => if t = 0 then s i k (0 : Fin 1) else 1,fun _ _ _ _ => 0⟩⟩

private theorem support (v : Demand P) (h : 0 < mass v) : v = zeroDemand := by
  by_contra hn
  simp [mass,hn] at h

theorem accepted : (WholeReference.model P).accepts D := by
  have hs : Summable mass := by
    apply summable_of_ne_finset_zero (s := {zeroDemand})
    intro v hv
    simp only [Finset.mem_singleton] at hv
    exact if_neg hv
  have hm : (∑' v, mass v) = 1 := by simp [mass]
  refine ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, fun _ _ => ⟨Nat.zero_lt_succ _,le_rfl⟩,
    ⟨(0 : Fin 1),(0 : Fin 1),rfl⟩, fun _ _ _ _ => rfl, ?_⟩,
    Nat.zero_lt_succ _,Nat.zero_lt_succ _,Nat.zero_lt_succ _,?_,?_⟩
  · intro _ _
    refine ⟨?_,hs,hm⟩
    intro v
    change 0 ≤ mass v
    unfold mass
    split <;> simp
  · intro _ _ _ h
    exact False.elim ((Nat.lt_irrefl 0) h)
  · intro _ _
    refine ⟨(Set.finite_singleton zeroDemand).subset (fun v hv => support v hv),?_⟩
    intro v hv
    refine ⟨1,1,Nat.zero_lt_succ _,Nat.zero_lt_succ _,?_⟩
    change mass v = (↑(1 : ℕ) : ℝ) / ↑(1 : ℕ)
    simp [mass,support v hv]

theorem feasible : (WholeReference.model P).feasible D X := by
  change ∀ v : Demand P, 0 < mass v →
    ((∀ (i : I P) (k : K P),
      (∑ j : I P, ((X.choose 0 zeroFleet v).empty i j k +
        ∑ c : C P, (X.choose 0 zeroFleet v).loaded i j k c)) = zeroFleet i k (0 : Fin 1)) ∧
     ∀ (i j : I P) (c : C P),
       (∑ k : K P, (X.choose 0 zeroFleet v).loaded i j k c) ≤ v i j c) ∧ True
  intro v _
  simp [X,zeroFleet]

theorem offByOne : ¬ (submitted P).feasible D X := by
  rintro ⟨slot,_,legal⟩
  have eq := (legal 1 ⟨le_rfl,le_rfl⟩ zeroFleet zeroDemand).1 (0 : Fin 1) (0 : Fin 1)
  change (∑ _j : Fin 1, (1 : ℕ)) +
    (∑ _j : Fin 1, ∑ _c : Fin 1, (0 : ℕ)) = 0 at eq
  simp at eq

-- Identity of raw policy functions compares different dates. This statement
-- does not address equivalence after changing the policy's date coordinate.
theorem separation : ¬ ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro all
  refine PlanGraph.refOnly (a := WholeReference.model P) (b := submitted P)
    D X accepted feasible ?_ (all P)
  rintro ⟨y,hy,hplan,_⟩
  change y = X at hplan
  exact offByOne (hplan ▸ hy)

end
end FleetRaw
#print axioms FleetRaw.accepted
#print axioms FleetRaw.feasible
#print axioms FleetRaw.offByOne
#print axioms FleetRaw.separation
