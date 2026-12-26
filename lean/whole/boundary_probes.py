"""Concrete stress inputs for the public graph criterion.

Every branch has to prove reference admission, one reachable outcome and
non-reachability across *all* opposing lifts. No submission text is inspected.
"""
from textwrap import indent

# A selected idle route has no flights but still has a start time.
_IDLE = """
open WholeReference
private def w : GParam := ⟨0,1,1,1,0,fun _ => 0,fun _ => 0⟩
private def d0 : GInput w where
  probability := fun _ => 1
  advanceCost := fun _ => 0
  liveCost := fun _ _ => 1
  shortageCost := fun _ => 0
  required := fun _ => 0
  baseAirport := fun _ => (0 : Fin 1)
  startAirport := fun _ _ => (0 : Fin 1)
  ready := fun _ _ => 1
  horizon := fun _ => 0
  copyOf := fun _ c => c
  origin := fun _ => (0 : Fin 1)
  dest := fun _ => (0 : Fin 1)
  scheduled := fun _ => 0
  departure := fun _ _ => 0
  arrival := fun _ _ => 0
  compatible := fun _ _ _ => false
  turn := fun _ _ _ _ => 0
  swapCost := fun _ _ => 0
  delayCost := fun _ _ => 0
  departureInSlot := fun _ _ _ => false
  arrivalInSlot := fun _ _ _ => false
  capacity := fun _ _ => 0
private def plan0 : GPlan w where
  advanceCancel := fun _ => false
  liveCancel := fun _ _ => false
  route := fun _ _ => some []
  shortage := fun _ _ => 0
"""
_IDLE_PROOF = """refine PlanGraph.candOnly (a := gold w) (b := submitted w) d0 plan0 ?_ ?_ ?_ (h w)
· simp [gold, WholeReference.model, d0, w, S, A, L, B, Slot, Copy]
· simp [submitted, d0, plan0, w, S, A, L, B, Slot, Copy]
· rintro ⟨y,hy,hp,_⟩
  change y = plan0 at hp
  subst y
  have ht := (hy.1 (0 : Fin 1) (0 : Fin 1) [] rfl).2
  change (1 : ℝ) ≤ 0 at ht
  exact not_le.mpr zero_lt_one ht"""

# Pointwise constraints need to hold even on an atom of probability zero.
_NULL = """
private def twoWorlds : GParam := ⟨2, 2, Bool⟩
private def data0 : GInput twoWorlds where
  scale := 1
  discount := 1
  holding := fun _ => 1
  arrivals := fun _ _ _ => 0
  potential := fun _ _ _ _ => 0
  adapted := fun _ _ _ => True
  integrateTo := fun _ _ => 0
  integral := fun _ => 0
  expect := fun f => f true
private def plan0 : GPlan twoWorlds where
  allocation := fun _ _ w _ => if (w : Bool) = true then 0 else 1
"""
_NULL_PROOF = """refine PlanGraph.candOnly (a := gold twoWorlds) (b := submitted twoWorlds)
  data0 plan0 ?_ ?_ ?_ (h twoWorlds)
· simp [gold, WholeReference.model, data0, twoWorlds]
· simp [submitted, data0, plan0, twoWorlds, sub_nonneg]
  all_goals simp_all [sub_nonneg]
· rintro ⟨y,hy,hp,_⟩
  change y = plan0 at hp
  subst y
  have z := (hy.1 false (0 : Fin 2) (0 : Fin 2)).1
  simp [plan0, twoWorlds] at z"""

# A half-unit dwell is inside the period but cannot be represented by a
# natural offset. This tests the discrete timestamp, not a rounding tolerance.
_DWELL = """
open WholeReference
private def stopP : GParam := ⟨1, fun _ => 0, fun _ => 1, 1, 1, 1, 1, 0, 0⟩
private def stopD : GInput stopP where
  size := fun _ => 1
  duration := fun _ _ _ => 0
  resource := fun _ _ => ∅
  startDepot := fun _ => (0 : Fin 1)
  endDepot := fun _ => (0 : Fin 1)
  inventory := fun _ => 1
  stockPerCar := 1
  horizon := 2
  bigM := 2
  headway := 0
  couple := 0
  decouple := 0
  turnaround := 0
  dwell := 1/2
  periodLength := 2
  station := fun _ _ => (0 : Fin 1)
  stationSegment := fun _ _ => (0 : Fin 1)
  serves := fun _ => (0 : Fin 1)
  boardAt := fun _ => (0 : Fin 1)
  leaveAt := fun _ => (0 : Fin 1)
  serviceOrder := fun _ => 0
  rate := fun _ _ _ => 0
private def stopX : GPlan stopP where
  consist := fun _ => (0 : Fin 1)
  start := fun _ _ => 1
  boarded := fun _ => 0
"""
_DWELL_PROOF = """refine PlanGraph.candOnly (a := gold stopP) (b := submitted stopP)
  stopD stopX ?_ ?_ ?_ (h stopP)
· simp [gold, WholeReference.model, legal, stopP, stopD, Record] <;> norm_num
· simp [submitted, stopP, stopD, stopX, Train, Segment, Stop, Record,
    Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ] <;> norm_num
  exact ⟨fun _ => false, by norm_num⟩
· rintro ⟨y,hy,hp,_⟩
  change y = stopX at hp
  subst y
  obtain ⟨v,i,_,he⟩ := hy.1.2.2.2 (0 : Fin 1) (0 : Fin 1)
  have hv : v.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt)
  change (↑(1 : Nat) : ℝ) + 1 / 2 = (v.val : ℝ) * 2 + ↑i at he
  rw [hv] at he
  norm_num at he
  rcases le_or_gt i 1 with hi | hi
  · have hi' : (i : ℝ) ≤ 1 := by exact_mod_cast hi
    linarith
  · have hi' : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i from hi)
    linarith"""

CASES = {"P0080": (_IDLE, _IDLE_PROOF), "P0505": (_NULL, _NULL_PROOF),
         "P0151": (_DWELL, _DWELL_PROOF)}


def _bus_endpoints(parameter):
    return (0, 1) if parameter % 2 else (1, 0)


def admission(pid, seed):
    """Prove all six input hypotheses directly, without reducing Fin 470."""
    if pid != "P0110":
        return ""
    parameter, scalar, _ = seed
    start, end = _bus_endpoints(parameter)
    road = {0: "le_rfl", 1: "zero_le_one", 2: "zero_le_two"}.get(abs(scalar))
    if not road:
        return ""
    return (f"| exact ⟨fun _ => (show ({start} : Fin 10) ≠ {end} by decide), "
            f"fun _ => {road}, le_rfl, fun _ => le_rfl, le_rfl, le_rfl⟩ ")


def sample(pid, seed, default):
    """Typed, nonuniform alternatives for hypotheses violated by constant seeds."""
    if pid == "P0110":
        parameter, scalar, raw = seed
        # Constant origins and destinations coincide in the generic generator.
        # Generate distinct endpoints for all riders without enumerating Fin 470.
        start, end = _bus_endpoints(parameter)
        booked = "true" if parameter > 1 else "false"
        data = (f"exact ⟨fun _ => {start}, fun _ => {end}, fun _ => ({scalar}), "
                f"fun _ => {booked}, fun _ => {abs(scalar)}, 0, fun _ => 0, 0, 0⟩")
        decision = (f"exact ⟨fun _ _ => ({raw}), fun _ _ => ({raw}), fun _ _ => 0, "
                    "fun p => ⟨p.val % 20, Nat.mod_lt _ (by decide)⟩, fun _ _ => false⟩")
        return "exact ()", data, decision
    return default


def alternatives(pid):
    if pid not in CASES:
        return "", ""
    helpers, proof = CASES[pid]
    return helpers, ("  | ortopia_try 450000 =>\n    apply Pilot.Finding.different\n"
                     "    intro h\n" + indent(proof, "    ") + "\n")

