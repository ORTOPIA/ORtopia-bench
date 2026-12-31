"""Check the last waiting coordinate in a paired truck and drone route.

The shared trip assigns a negative wait to the return terminal only.
Every hidden schedule in the reference must have nonnegative waits
at all stops. The witness must satisfy the complete submitted model
with its own auxiliary payload, timing and window variables.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(s in reference for s in (
                "structure Decision", "def serviceTime", "def endDay", "def timing",
                "def terminal", "def fliesIn", "def routing", "0 ≤ x.waiting s k i"))
            and all(s in rows for s in (
                ".waiting", ".together", ".truck", ".drone", ".servedByDrone", ".customers")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a paired route with a public waiting-time function")
    return _PROOF


_PROOF = """
open WholeReference
private abbrev point : GParam := ⟨1,1,0⟩
private def day : Input point where
  eligible := ∅
  road := fun i j => if i = j then 0 else 1
  flight := fun _ _ => 0
  speed := fun _ _ _ => 1
  airSpeed := 1
  battery := 1
  truckCap := 1
  droneCap := 1
  bigM := 4
  demand := fun i => if i.val = 1 then 1 else 0
  service := fun _ => 0
  airService := fun _ => 0
  low := fun _ => 0
  high := fun _ => 2
  launch := 0
  retrieve := 0
  latest := 2
  roadCost := 1
  airCost := 1
  fixedCost := 1
  earlyCost := 1
  lateCost := 2
  returnCost := fun _ => 3

private def trip : Plan point where
  together := fun _ i j => decide (i.val+1 = j.val)
  truck := fun _ _ _ => false
  drone := fun _ _ _ => false
  servedByDrone := fun _ _ => false
  deploy := fun _ => true
  waiting := fun _ _ i => if i.val = 2 then -1 else 0

private theorem admitted : (gold point).accepts day := by
  norm_num [gold,WholeReference.model,day]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 3300000 =>
    apply Pilot.Finding.different
    intro h
    let a := fun (_ : Pair point) (_ : Node point) => (0:ℝ)
    let b := fun (_ : Scenario point) (_ : Pair point) (i : Node point) => (i.val:ℝ)
    let t := fun (_ : Scenario point) (i : Node point) => (i.val:ℝ)
    let c := fun (_ : Scenario point) (_ : Node point) => (0:ℝ)
    let f := fun (_ : Scenario point) (_ : Node point) => false
    let x : (submitted point).Raw day :=
      (trip,fun _ _ => (1:Nat),a,a,b,b,t,b,c,c,f,f,fun _ _ _ => false,fun _ _ => (0:ℝ))
    refine PlanGraph.candOnly (a := gold point) (b := submitted point) day x admitted ?_ ?_ (h point)
    · dsimp only [submitted,x,a,b,c,f,t,point]
      norm_num [day,trip,point,Pair,Node,Scenario,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff]
      all_goals try decide
    · rintro ⟨v,hv,hp,_⟩
      change v.toPlan = trip at hp
      have q := (hv.2.2.2.1 0 2).2.2 0
      have hn : 0 ≤ v.toPlan.waiting 0 0 2 := q.2.2.2.1
      rw [hp] at hn
      norm_num [trip] at hn
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
