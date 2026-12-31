import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 5500000

namespace FleetHorizon
/- The published input contract has no lower bound on fleet size.
   At an empty fleet the requested maximum needs an attaining vehicle. -/
abbrev q : Parameter := ⟨0,2,0,0,0⟩
def datum : Input q := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
  Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
  Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => 1, fun _ => 1,
  fun _ _ => 1, 1⟩
def plan : Plan q := Fin.elim0
theorem legal : (model q).accepts datum :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => zero_lt_one,fun i => Fin.elim0 i⟩
theorem feasible : (model q).feasible datum plan := by
  refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun n t => ?_⟩
  exact Nat.le_trans (le_of_eq (Fin.sum_univ_zero _)) (Nat.zero_le _)
theorem impossible (x : (submitted q).Raw datum) : ¬ (submitted q).feasible datum x := by
  intro h
  obtain ⟨v,_⟩ := h.1.2
  exact Fin.elim0 v
theorem separate : ¬ ∀ p : Parameter, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model q) (b:=submitted q) datum plan legal feasible ?_ (h q)
  rintro ⟨x,hx,_,_⟩
  exact impossible x hx
end FleetHorizon
namespace DelayEpigraph
/- The issue persists for nonempty fleets. A late fee is a free upper
   bound in the submitted model; the reference charges its exact value. -/
variable {p : Parameter} {d : Input p}
def raiseDelay (x : (submitted p).Raw d) : (submitted p).Raw d :=
  ⟨x.1,x.2.1,fun i => ((x.2.2.1 i).1,(x.2.2.1 i).2+1),x.2.2.2⟩
theorem remains (x : (submitted p).Raw d) (hx : (submitted p).feasible d x) :
    (submitted p).feasible d (raiseDelay x) := by
  refine ⟨hx.1,
    hx.2.1,
    hx.2.2.1,
    hx.2.2.2.1,
    hx.2.2.2.2.1,
    hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_,hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  intro g
  have h := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g
  have step : (x.2.2.1 g).2 ≤ (x.2.2.1 g).2 + 1 := le_add_of_nonneg_right zero_le_one
  exact ⟨h.1,le_trans h.2.1 step,le_trans h.2.2 step⟩
theorem more (x : (submitted p).Raw d) :
    (submitted p).value d (raiseDelay x) = (submitted p).value d x + ∑ g, d.penalty g := by
  dsimp only [submitted,raiseDelay]
  simp only [mul_add, mul_one, Finset.sum_add_distrib, add_assoc]
theorem noEquality (ha : (model p).accepts d) (y : Plan p)
    (hy : (model p).feasible d y) (hp : 0 < ∑ g, d.penalty g) :
    ¬ Equivalent (model p) (submitted p) := by
  intro h
  obtain ⟨x,hx,obs,cost⟩ := (h.2 d ha y ((model p).value d y)).mp ⟨y,hy,rfl,rfl⟩
  obtain ⟨z,_,hz,hc⟩ := (h.2 d ha y ((model p).value d y + ∑ g, d.penalty g)).mpr
    ⟨raiseDelay x,remains x hx,obs,(more x).trans (congrArg (· + ∑ g, d.penalty g) cost)⟩
  change z = y at hz
  subst z
  exact (ne_of_lt (lt_add_of_pos_right _ hp)) hc
end DelayEpigraph
namespace RoundTrip
abbrev q : Parameter := ⟨1,2,1,1,2⟩
def pair (r : Road q) : Node q × Node q :=
  if r.val=0 then (0,1) else (1,0)
def datum : Input q :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 2, fun _ => 3, fun _ => 3,
    fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 1, pair, fun _ => 1,
    fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ => 1, 1⟩
def trip (k : Fin 2) : Trip q :=
  ⟨0,fun _ => k, fun i => if i.val=0 then (pair k).1 else (pair k).2,
    if k.val=0 then some 0 else none,fun _ => k.val,
    fun _ => if k.val=0 then 3 else 2, fun _ => k.val,fun _ => k.val⟩
def plan : Plan q := fun _ => ⟨1,trip⟩
theorem legal : (model q).accepts datum := by
  refine ⟨fun _ => ?_,fun g => ⟨zero_le_one,0,Subsingleton.elim _ _⟩,fun _ => zero_lt_one,
    fun _ => ⟨Nat.zero_lt_one,zero_le_one,zero_le_one⟩⟩
  norm_num [datum]
theorem feasible : (model q).feasible datum plan := by
  refine ⟨?_,?_,?_⟩
  · dsimp only [routeOk,plan,trip,tripOk,datum,q,origin,destination,remaining,follows,finish]
    norm_num [Truck,Road,Node,Cargo,Leg,pair,Function.Injective,Fin.last,Fin.forall_fin_succ,
      Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.ext_iff,q]
  · dsimp only [plan,trip,q]
    norm_num [plan,trip,q,Cargo,Truck,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Fin.forall_fin_succ,Fin.val_succ,Fin.ext_iff]
    decide
  · intro n t
    dsimp only [charging,plan,trip,datum,q]
    by_cases ht : t = 0 <;> norm_num [ht,charging,plan,trip,datum,q,Truck,Leg,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
theorem separate : ¬ Equivalent (model q) (submitted q) := by
  exact DelayEpigraph.noEquality legal plan feasible (by norm_num [q,datum,Fin.sum_univ_succ,Fin.sum_univ_zero])
end RoundTrip
end
#print axioms FleetHorizon.legal
#print axioms FleetHorizon.feasible
#print axioms FleetHorizon.impossible
#print axioms FleetHorizon.separate
#print axioms DelayEpigraph.remains
#print axioms DelayEpigraph.more
#print axioms DelayEpigraph.noEquality
#print axioms RoundTrip.legal
#print axioms RoundTrip.feasible
#print axioms RoundTrip.separate
