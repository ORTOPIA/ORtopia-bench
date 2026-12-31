"""Probe order variables indexed by the disjoint union of road and air nodes.

A two-arc truck path and a single sortie visit three road nodes and a
customer. The public truck order is above the bound at the customer only.
The candidate must prove every row of its actual model on this path.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("structure Route", "def routeOk", "def served",
                                              "def airArc", "Sum (Road p) (Customer p)",
                                              "truckOrder : Node p", "droneOrder : Drone p"))
            and all(t in compiled.get("feasible", "") for t in (
                ".truckOrder", ".droneOrder", ".roadArc", ".launch", ".land", "Sum.inl", "Sum.inr")))


def source(reference, compiled):
    return _PROOF


_PROOF = """
open WholeReference
private abbrev point : GParam := ⟨1,1,1,1⟩
private def d0 : Input point where
  roadArc := fun i j => decide (i.val < j.val)
  launch := fun i _ => decide (i.val = 0)
  land := fun _ j => decide (j.val = 2)
  roadTime := fun _ _ => 0
  airTime := fun _ _ => 0
  activationCost := 1
  drivingCost := 1
  flyingCost := 1
  waitingCost := 1
  demand := fun _ => 1
  capacity := 1
  due := fun _ => 0
  bigM := 1
private def route : Route point where
  truck := fun i j => decide (i.val+1 = j.val)
  drone := fun _ i j => match i,j with
    | .inl a,.inr _ => decide (a.val = 0)
    | .inr _,.inl b => decide (b.val = 2)
    | _,_ => false
  active := true
  clock := fun _ => 0
  truckOrder := Sum.elim Fin.val (fun _ => 4)
  droneOrder := fun _ => Sum.elim Fin.val (fun _ => 1)
  late := fun _ => 0
  early := fun _ => 0
private theorem legalData : (gold point).accepts d0 := by
  norm_num [gold, WholeReference.model, legal, d0, depot, terminal, Customer, Road, point, Fin.forall_fin_succ]
  all_goals decide

private theorem sumAll {A B : Type} {P : A ⊕ B → Prop} :
    (∀ i, P i) ↔ (∀ a, P (.inl a)) ∧ (∀ b, P (.inr b)) := by
  constructor
  · exact fun h => ⟨fun _ => h _,fun _ => h _⟩
  · rintro ⟨h,k⟩ (a|b)
    · exact h a
    · exact k b

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold point) (b := submitted point) d0
      (fun _ => route) legalData ?_ ?_ (h point)
    · dsimp only [submitted, point]
      norm_num [point,d0,route,Node,Road,Customer,WholeReference.Group,Drone,sumAll,
                Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff,Fin.val_last]
      all_goals decide
    · rintro ⟨y,hy,hp,_⟩
      change y = (fun _ => route) at hp
      subst y
      have bound := ((hy.1 0).2.2.2.2.2.2.2.2.1 (.inr 0)).2.1
      norm_num [route,point] at bound
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
