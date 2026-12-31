"""Probe the distinction between declared depots and assigned depots.

A vehicle at rest has two possible starting depots. It uses only the
first depot, and the public plan places one unit of load at the other.
The reference requires a zero load at every nonpassenger node. A
submitted restriction over the image of the depot map may miss this
node. There is no energy use, travel or fare in the witness.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and all(t in reference for t in (
                "startDepots", "endDepots", "fromDepot", "toDepot", "private def resources",
                "isPassenger i = false → x.load i k = 0", "physicalStation", "batteryCapacity"))
            and all(t in rows for t in (".load", ".fromDepot", ".toDepot", "Sum.inr", "∃")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected public vehicle loads and a map of vehicles to depots")
    return _PROOF


_PROOF = """
open WholeReference

private abbrev point : GParam := ⟨0,1,0,2,1,1⟩
private def data : Input point where
  fromDepot := fun _ => 0
  toDepot := fun _ => 0
  physicalStation := fun _ => 0
  distance := fun _ _ => 0
  transit := fun _ _ => 0
  consumption := fun _ _ => 0
  loadChange := fun _ => 0
  early := fun _ => 0
  late := fun _ => 1
  service := fun _ => 0
  rideLimit := fun _ => 0
  priceBoundary := fun _ => 0
  slope := fun _ => 0
  intercept := fun _ => 0
  distanceRate := 1
  rideRate := 1
  chargeRate := 1
  capacity := 1
  batteryCapacity := 1
  initialBattery := 0
  reserve := 0
  bigM := 1

private def idle : Plan point where
  drive := fun _ _ _ => false
  time := fun _ _ => 0
  load := fun i _ => if i = .inr (.inr (.inl 1)) then 1 else 0
  battery := fun _ _ => 0
  excessRide := fun _ => 0
  charging := fun _ _ _ => 0
  period := fun _ _ _ _ => false
  contribution := fun _ _ _ _ => 0

private theorem accepted : (gold point).accepts data := by
  norm_num [gold, WholeReference.model, data]

private theorem sumAll {A B : Type} {P : A ⊕ B → Prop} :
    (∀ i, P i) ↔ (∀ a, P (.inl a)) ∧ (∀ b, P (.inr b)) := by
  constructor
  · exact fun h => ⟨fun _ => h _,fun _ => h _⟩
  · rintro ⟨h,k⟩ (a|b)
    · exact h a
    · exact k b
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1450000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold point) (b := submitted point) data idle accepted ?_ ?_ (h point)
    · dsimp only [submitted,point]
      norm_num [idle,data,N,R,K,C,point,sumAll,Fin.forall_fin_succ,Fin.exists_fin_succ]
      all_goals decide
    · rintro ⟨y,hy,hp,_⟩
      change y = idle at hp
      subst y
      have q := (hy.2.2.2.1 (.inr (.inr (.inl 1))) 0).2.2.1 rfl
      norm_num [idle] at q
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
