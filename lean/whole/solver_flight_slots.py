"""Probe observable charge fields in unused tail slots.

A round trip fits in two periods with one unused slot. Equivalence would
transfer the reference plan to the candidate. If none of its conditions
read charge in the unused slot, the modified plan also transfers back,
contradicting the reference rule that an empty slot has zero charge.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.FinCases", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and all(t in reference for t in ("def slotOk", "def ticketOk", "def parked", "def airborne",
                                             "def carries", "x.ticket g = some", "def previous"))
            and all(t in rows for t in (".charge", ".inputSlots", ".horizon", ".minFlight", ".turnaround")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a slot guard on aircraft charging")
    return _PROOF


_PROOF = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators

private abbrev point : GParam := ⟨1,2,1,3,2⟩

private def data : Input point where
  base := fun _ => 0
  flightTime := fun _ _ => 1
  minFlight := 1
  turnaround := 0
  energy := fun _ _ => 1
  cost := fun _ _ => 1
  charger := fun _ => false
  minBattery := 0
  maxBattery := 2
  chargeRate := 1
  seats := 1
  parkingCapacity := fun _ => 1
  flightCapacity := fun _ _ => 1
  origin := fun _ => 0
  destination := fun _ => 1
  requestTime := fun _ => 0
  latest := fun _ => 1
  maxWait := 1
  passengers := fun _ => 1
  allowTransfer := fun _ => false
  fare := fun _ => 1
  rejection := fun _ => 1

private def plan : Plan point where
  flight := fun _ m => if m.val = 0 then some ⟨0,1,0⟩ else if m.val = 1 then some ⟨1,0,1⟩ else none
  arrival := fun _ m => min (m.val+1) 2
  remaining := fun _ m => if m.val = 0 then 1 else 0
  charge := fun _ _ => 0
  ticket := fun _ => none

private theorem accepted : (gold point).accepts data :=
  ⟨by decide, fun _ _ _ => le_rfl, 0, 1, by decide, rfl⟩

private theorem parking (n : Plane point) (i : Node point) (t : Time point) :
    0 ≤ parked data plan n i t ∧ parked data plan n i t ≤ 1 := by
  change Fin 2 at i
  change Fin 3 at t
  fin_cases i <;> fin_cases t <;>
    norm_num [parked,plan,data,point,Slot,Fin.sum_univ_succ]

private theorem legal : (gold point).feasible data plan := by
  refine ⟨fun _ => ⟨0,rfl,rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m
    change Fin 3 at m
    fin_cases m
    · norm_num [slotOk,previous,plan,data,point]
      exact ⟨1,rfl,rfl⟩
    · norm_num [slotOk,previous,plan,data,point]
    · norm_num [slotOk,previous,plan,data,point]
  · intro g z h
    cases h
  · intro n m
    norm_num [carries,plan,data]
  · intro i j t
    change Fin 3 at t
    fin_cases t <;> norm_num [airborne,plan,data,point,Plane,Slot,Fin.sum_univ_succ] <;>
      split <;> decide
  · exact parking
  · intro i t
    simpa [point,Plane,Fin.sum_univ_succ,data] using (parking 0 i t).2

private def changed : Plan point :=
  {plan with charge := fun _ m => if m.val = 2 then 1 else 0}

private theorem rejected : ¬ (gold point).feasible data changed := by
  intro feasible
  have row := feasible.2.1 0 2
  norm_num [slotOk,previous,plan,changed,data,point] at row

-- Transfer conjunctions in any order. Lean checks the untouched rows by
-- definitional equality and only opens slot guards where that fails.
private theorem both {a b c d : Prop} (f : a → c) (g : b → d) : a ∧ b → c ∧ d :=
  fun h => ⟨f h.1, g h.2⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 760000 =>
    apply Pilot.Finding.different
    intro h
    have transfer := (h point).2 data accepted
    obtain ⟨y,hy,hp,_⟩ := (transfer _ _).mp ⟨plan, legal, rfl, rfl⟩
    change y = plan at hp
    subst y
    refine PlanGraph.candOnly (a := gold point) (b := submitted point) data changed accepted ?_ ?_ (h point)
    · revert hy
      repeat' first | exact id | apply both
      all_goals
        intro row
        try dsimp only [submitted]
        intro n m hm
        change Fin 3 at m
        change m.val < 2 at hm
        fin_cases m
        · exact row n 0 hm
        · exact row n 1 hm
        · exact (lt_irrefl 2 hm).elim
    · rintro ⟨x,hx,hp,_⟩
      change x = changed at hp
      subst x
      exact rejected hx
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
