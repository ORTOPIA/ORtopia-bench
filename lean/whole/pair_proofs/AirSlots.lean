import Submission
import Mathlib.Tactic.FinCases
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace AirSlots
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}




def slots (d : Input p) := min p.inputSlots (p.horizon/(d.turnaround+d.minFlight))
def domain (d : Input p) : Prop := (model p).accepts d ∧ ∀ g, d.requestTime g ≤ p.horizon

def f0 (d : Input p) (x : Plan p) : Prop := (let v3 : (Nat) := (min (WholeReference.Parameter.inputSlots p) ((WholeReference.Parameter.horizon p) / ((WholeReference.Input.turnaround d) + (WholeReference.Input.minFlight d)))); ((∀ v17 : (Fin (WholeReference.Parameter.aircraft p)), ((∃ v22 : (Fin (WholeReference.Parameter.inputSlots p)), (((Fin.val v22) = (0)) ∧ ((Fin.val v22) < v3) ∧ (((WholeReference.Plan.flight x) v17 v22) ≠ (Option.none)))) ∧ (∀ v42 : (Fin (WholeReference.Parameter.inputSlots p)), (((Fin.val v42) ≥ v3) → (((WholeReference.Plan.flight x) v17 v42) = (Option.none)))))) ∧ (∀ v58 : (Fin (WholeReference.Parameter.requests p)), (Option.elim ((WholeReference.Plan.ticket x) v58) (True) (fun v68 : (WholeReference.Ticket p) => ((Fin.val (WholeReference.Ticket.first v68)) < v3))))))
def f1 (d : Input p) (x : Plan p) : Prop := (∀ v76 : (Fin (WholeReference.Parameter.aircraft p)), (let v80 : (Fin (WholeReference.Parameter.nodes p)) := ((WholeReference.Input.base d) v76); (∀ v88 : (Fin (WholeReference.Parameter.inputSlots p)), (Option.elim ((WholeReference.Plan.flight x) v76 v88) (True) (fun v99 : (WholeReference.Flight p) => (((WholeReference.Flight.fromNode v99) ≠ (WholeReference.Flight.toNode v99)) ∧ ((((Nat.succ (Fin.val v88)) * (WholeReference.Input.turnaround d)) + ((Fin.val v88) * (WholeReference.Input.minFlight d))) ≤ (Fin.val (WholeReference.Flight.depart v99))) ∧ (((Fin.val (WholeReference.Flight.depart v99)) + ((WholeReference.Input.flightTime d) (WholeReference.Flight.fromNode v99) (WholeReference.Flight.toNode v99))) ≤ (WholeReference.Parameter.horizon p)) ∧ (((Fin.val v88) = (0)) → ((WholeReference.Flight.fromNode v99) = v80)) ∧ (((WholeReference.Flight.fromNode v99) = v80) → (∀ v152 : ((Fin (WholeReference.Parameter.nodes p)) → (Nat)), ((((v152 v80) = (0)) ∧ (∀ v165 : (Fin (WholeReference.Parameter.nodes p)), (∀ v169 : (Fin (WholeReference.Parameter.nodes p)), ((v165 ≠ v169) → ((v152 v165) ≤ (((WholeReference.Input.flightTime d) v165 v169) + (v152 v169))))))) → ((((Fin.val (WholeReference.Flight.depart v99)) + ((WholeReference.Input.flightTime d) (WholeReference.Flight.fromNode v99) (WholeReference.Flight.toNode v99))) + (v152 (WholeReference.Flight.toNode v99))) ≤ (WholeReference.Parameter.horizon p)))))))))))
def f2 (d : Input p) (x : Plan p) : Prop := (let v209 : (Nat) := (min (WholeReference.Parameter.inputSlots p) ((WholeReference.Parameter.horizon p) / ((WholeReference.Input.turnaround d) + (WholeReference.Input.minFlight d)))); (∀ v222 : (Fin (WholeReference.Parameter.aircraft p)), (let v226 : (Fin (WholeReference.Parameter.nodes p)) := ((WholeReference.Input.base d) v222); (let v234 : ((Fin (WholeReference.Parameter.inputSlots p)) → ((Fin (WholeReference.Parameter.nodes p)) → ((Fin (WholeReference.Parameter.nodes p)) → (ℝ)))) := (fun v248 : (Fin (WholeReference.Parameter.inputSlots p)) => (fun v252 : (Fin (WholeReference.Parameter.nodes p)) => (fun v256 : (Fin (WholeReference.Parameter.nodes p)) => (∑ v260 : (Fin (Nat.succ (WholeReference.Parameter.horizon p))), (Option.elim ((WholeReference.Plan.flight x) v222 v248) ((0) : (ℝ)) (fun v274 : (WholeReference.Flight p) => (if (((WholeReference.Flight.fromNode v274) = v252) ∧ ((WholeReference.Flight.toNode v274) = v256) ∧ ((WholeReference.Flight.depart v274) = v260)) then ((1) : (ℝ)) else (0)))))))); (let v295 : ((Fin (WholeReference.Parameter.inputSlots p)) → (ℝ)) := (fun v301 : (Fin (WholeReference.Parameter.inputSlots p)) => (∑ v305 : (Fin (WholeReference.Parameter.nodes p)), (∑ v309 : (Fin (WholeReference.Parameter.nodes p)), (v234 v301 v305 v309)))); ((∀ v319 : (Fin (WholeReference.Parameter.inputSlots p)), (((Fin.val v319) < v209) → (((v295 v319) ≤ (1)) ∧ (((Fin.val v319) = (0)) → ((v295 v319) = (1))) ∧ (∀ v344 : (Fin (WholeReference.Parameter.inputSlots p)), ((((Fin.val v344) = (Nat.succ (Fin.val v319))) ∧ ((Fin.val v344) < v209)) → (((v295 v344) ≤ (v295 v319)) ∧ (∀ v368 : (Fin (WholeReference.Parameter.nodes p)), ((∑ v373 : (Fin (WholeReference.Parameter.nodes p)), (v234 v319 v373 v368)) ≥ (∑ v382 : (Fin (WholeReference.Parameter.nodes p)), (v234 v344 v368 v382))))))) ∧ ((∑ v392 : (Fin (WholeReference.Parameter.nodes p)), (v234 v319 v392 v226)) ≥ ((v295 v319) - (∑ v405 : (Fin (WholeReference.Parameter.inputSlots p)), (if (((Fin.val v405) = (Nat.succ (Fin.val v319))) ∧ ((Fin.val v405) < v209)) then (v295 v405) else (0)))))))) ∧ ((∑ v426 : (Fin (WholeReference.Parameter.inputSlots p)), (∑ v430 : (Fin (WholeReference.Parameter.nodes p)), (v234 v426 v226 v430))) = (∑ v439 : (Fin (WholeReference.Parameter.inputSlots p)), (∑ v443 : (Fin (WholeReference.Parameter.nodes p)), (v234 v439 v443 v226))))))))))
def f3 (d : Input p) (x : Plan p) : Prop := (let v452 : (Nat) := (min (WholeReference.Parameter.inputSlots p) ((WholeReference.Parameter.horizon p) / ((WholeReference.Input.turnaround d) + (WholeReference.Input.minFlight d)))); (∀ v465 : (Fin (WholeReference.Parameter.aircraft p)), (∀ v469 : (Fin (WholeReference.Parameter.inputSlots p)), (((Fin.val v469) < v452) → (let v478 : (ℝ) := (↑(((WholeReference.Plan.arrival x) v465 v469)) : (ℝ)); (let v487 : (ℝ) := (∑ v489 : (Fin (WholeReference.Parameter.inputSlots p)), (if ((Nat.succ (Fin.val v489)) = (Fin.val v469)) then (↑(((WholeReference.Plan.arrival x) v465 v489)) : (ℝ)) else (0))); (let v508 : (ℝ) := (if (((WholeReference.Plan.flight x) v465 v469) = (Option.none)) then (0) else (1)); (let v520 : (ℝ) := (Option.elim ((WholeReference.Plan.flight x) v465 v469) ((0) : (ℝ)) (fun v531 : (WholeReference.Flight p) => (↑(((WholeReference.Input.flightTime d) (WholeReference.Flight.fromNode v531) (WholeReference.Flight.toNode v531))) : (ℝ)))); (let v543 : (ℝ) := (Option.elim ((WholeReference.Plan.flight x) v465 v469) ((0) : (ℝ)) (fun v554 : (WholeReference.Flight p) => ((↑((Fin.val (WholeReference.Flight.depart v554))) : (ℝ)) + v520))); (let v564 : (ℝ) := (v478 - v520); (let v569 : (ℝ) := ((WholeReference.Plan.remaining x) v465 v469); (let v576 : (ℝ) := (if ((Fin.val v469) = (0)) then (WholeReference.Input.maxBattery d) else (∑ v585 : (Fin (WholeReference.Parameter.inputSlots p)), (if ((Nat.succ (Fin.val v585)) = (Fin.val v469)) then ((WholeReference.Plan.remaining x) v465 v585) else (0)))); (let v602 : (ℝ) := ((WholeReference.Plan.charge x) v465 v469); ((v478 ≥ (0)) ∧ (v478 ≤ (↑((WholeReference.Parameter.horizon p)) : (ℝ))) ∧ (v564 ≥ (0)) ∧ (v564 ≤ (↑((WholeReference.Parameter.horizon p)) : (ℝ))) ∧ (v478 ≤ (v543 + ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * ((1) - v508)))) ∧ (v478 ≥ (v543 - ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * ((1) - v508)))) ∧ (v478 ≤ (v487 + ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * v508))) ∧ (v478 ≥ ((v487 + ((↑((WholeReference.Input.turnaround d)) : (ℝ)) * v508)) + v520)) ∧ (v569 ≥ (WholeReference.Input.minBattery d)) ∧ (v569 ≤ (WholeReference.Input.maxBattery d)) ∧ (v602 ≥ (0)) ∧ (v569 = ((v576 + v602) - (Option.elim ((WholeReference.Plan.flight x) v465 v469) ((0) : (ℝ)) (fun v700 : (WholeReference.Flight p) => ((WholeReference.Input.energy d) (WholeReference.Flight.fromNode v700) (WholeReference.Flight.toNode v700)))))) ∧ ((v576 + v602) ≤ (WholeReference.Input.maxBattery d)) ∧ (v602 ≤ ((WholeReference.Input.maxBattery d) * v508)) ∧ (((Fin.val v469) = (0)) → (v602 = (0))) ∧ (((Fin.val v469) ≥ (1)) → ((v602 ≤ ((WholeReference.Input.maxBattery d) * (Option.elim ((WholeReference.Plan.flight x) v465 v469) ((0) : (ℝ)) (fun v750 : (WholeReference.Flight p) => (if (((WholeReference.Input.charger d) (WholeReference.Flight.fromNode v750)) = (true)) then ((1) : (ℝ)) else (0)))))) ∧ (v602 ≤ ((((1 : ℝ) / 10) * (WholeReference.Input.chargeRate d)) * (v564 - v487)))))))))))))))))))
def f4 (d : Input p) (x : Plan p) : Prop := (let v775 : (Nat) := (min (WholeReference.Parameter.inputSlots p) ((WholeReference.Parameter.horizon p) / ((WholeReference.Input.turnaround d) + (WholeReference.Input.minFlight d)))); (∀ v788 : (Fin (WholeReference.Parameter.requests p)), (let v792 : (Fin (WholeReference.Parameter.nodes p)) := ((WholeReference.Input.origin d) v788); (let v800 : (Fin (WholeReference.Parameter.nodes p)) := ((WholeReference.Input.destination d) v788); (Option.elim ((WholeReference.Plan.ticket x) v788) (True) (fun v814 : (WholeReference.Ticket p) => (let v817 : (Fin (WholeReference.Parameter.aircraft p)) := (WholeReference.Ticket.plane v814); (let v823 : (Fin (WholeReference.Parameter.inputSlots p)) := (WholeReference.Ticket.first v814); (Option.elim ((WholeReference.Plan.flight x) v817 v823) (False) (fun v836 : (WholeReference.Flight p) => (((WholeReference.Flight.fromNode v836) = v792) ∧ (if ((WholeReference.Ticket.twoLeg v814) = (true)) then (let v849 : (Fin (WholeReference.Parameter.nodes p)) := (WholeReference.Flight.toNode v836); ((((WholeReference.Input.allowTransfer d) v788) = (true)) ∧ (v849 ≠ v792) ∧ (v849 ≠ v800) ∧ ((Nat.succ (Fin.val v823)) < v775) ∧ (∃ v873 : (Fin (WholeReference.Parameter.inputSlots p)), (((Fin.val v873) = (Nat.succ (Fin.val v823))) ∧ (Option.elim ((WholeReference.Plan.flight x) v817 v873) (False) (fun v891 : (WholeReference.Flight p) => (((WholeReference.Flight.fromNode v891) = v849) ∧ ((WholeReference.Flight.toNode v891) = v800)))))))) else ((WholeReference.Flight.toNode v836) = v800)))))))))))))
def f5 (d : Input p) (x : Plan p) : Prop := (let v907 : (Nat) := (min (WholeReference.Parameter.inputSlots p) ((WholeReference.Parameter.horizon p) / ((WholeReference.Input.turnaround d) + (WholeReference.Input.minFlight d)))); (∀ v920 : (Fin (WholeReference.Parameter.requests p)), (let v924 : (ℝ) := (↑((min ((WholeReference.Input.latest d) v920) (((WholeReference.Input.requestTime d) v920) + (WholeReference.Input.maxWait d)))) : (ℝ)); (∀ v940 : (Fin (WholeReference.Parameter.aircraft p)), (∀ v944 : (Fin (WholeReference.Parameter.inputSlots p)), (((Fin.val v944) < v907) → (let v953 : (ℝ) := (Option.elim ((WholeReference.Plan.ticket x) v920) ((0) : (ℝ)) (fun v963 : (WholeReference.Ticket p) => (if (((WholeReference.Ticket.plane v963) = v940) ∧ ((WholeReference.Ticket.first v963) = v944) ∧ ((WholeReference.Ticket.twoLeg v963) = (false))) then ((1) : (ℝ)) else (0)))); (let v984 : (ℝ) := (∑ v986 : (Fin (WholeReference.Parameter.inputSlots p)), (if ((Nat.succ (Fin.val v986)) = (Fin.val v944)) then (↑(((WholeReference.Plan.arrival x) v940 v986)) : (ℝ)) else (0))); (let v1005 : (ℝ) := ((↑(((WholeReference.Plan.arrival x) v940 v944)) : (ℝ)) - (Option.elim ((WholeReference.Plan.flight x) v940 v944) ((0) : (ℝ)) (fun v1024 : (WholeReference.Flight p) => (↑(((WholeReference.Input.flightTime d) (WholeReference.Flight.fromNode v1024) (WholeReference.Flight.toNode v1024))) : (ℝ))))); ((v984 ≤ ((↑(((WholeReference.Input.requestTime d) v920)) : (ℝ)) + ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * ((1) - v953)))) ∧ (v1005 ≥ ((↑(((WholeReference.Input.requestTime d) v920)) : (ℝ)) - ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * ((1) - v953)))) ∧ (v1005 ≤ (v924 + ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * ((1) - v953))))))))))))))
def f6 (d : Input p) (x : Plan p) : Prop := (let v1083 : (Nat) := (min (WholeReference.Parameter.inputSlots p) ((WholeReference.Parameter.horizon p) / ((WholeReference.Input.turnaround d) + (WholeReference.Input.minFlight d)))); (∀ v1096 : (Fin (WholeReference.Parameter.requests p)), (∀ v1100 : (Fin (WholeReference.Parameter.aircraft p)), (let v1104 : ((Fin (WholeReference.Parameter.inputSlots p)) → (ℝ)) := (fun v1110 : (Fin (WholeReference.Parameter.inputSlots p)) => ((↑(((WholeReference.Plan.arrival x) v1100 v1110)) : (ℝ)) - (Option.elim ((WholeReference.Plan.flight x) v1100 v1110) ((0) : (ℝ)) (fun v1131 : (WholeReference.Flight p) => (↑(((WholeReference.Input.flightTime d) (WholeReference.Flight.fromNode v1131) (WholeReference.Flight.toNode v1131))) : (ℝ)))))); (∀ v1143 : (Fin (WholeReference.Parameter.inputSlots p)), (∀ v1147 : (Fin (WholeReference.Parameter.inputSlots p)), (∀ v1151 : (Fin (WholeReference.Parameter.nodes p)), (((((WholeReference.Input.allowTransfer d) v1096) = (true)) ∧ (v1151 ≠ ((WholeReference.Input.origin d) v1096)) ∧ (v1151 ≠ ((WholeReference.Input.destination d) v1096)) ∧ ((Fin.val v1147) = (Nat.succ (Fin.val v1143))) ∧ ((Fin.val v1147) < v1083)) → (let v1185 : (ℝ) := (Option.elim ((WholeReference.Plan.ticket x) v1096) ((0) : (ℝ)) (fun v1195 : (WholeReference.Ticket p) => (if (((WholeReference.Ticket.plane v1195) = v1100) ∧ ((WholeReference.Ticket.first v1195) = v1143) ∧ ((WholeReference.Ticket.twoLeg v1195) = (true)) ∧ (Option.elim ((WholeReference.Plan.flight x) v1100 v1143) (False) (fun v1219 : (WholeReference.Flight p) => ((WholeReference.Flight.toNode v1219) = v1151)))) then ((1) : (ℝ)) else (0)))); (let v1230 : (ℝ) := ((↑((WholeReference.Parameter.horizon p)) : (ℝ)) * ((1) - v1185)); (let v1240 : (ℝ) := (∑ v1242 : (Fin (WholeReference.Parameter.inputSlots p)), (if ((Nat.succ (Fin.val v1242)) = (Fin.val v1143)) then (↑(((WholeReference.Plan.arrival x) v1100 v1242)) : (ℝ)) else (0))); ((v1240 ≤ ((↑(((WholeReference.Input.requestTime d) v1096)) : (ℝ)) + v1230)) ∧ ((v1104 v1143) ≥ ((↑(((WholeReference.Input.requestTime d) v1096)) : (ℝ)) - v1230)) ∧ ((v1104 v1143) ≤ ((↑((min ((WholeReference.Input.latest d) v1096) (((WholeReference.Input.requestTime d) v1096) + (WholeReference.Input.maxWait d)))) : (ℝ)) + v1230)) ∧ (((v1104 v1147) - (↑(((WholeReference.Plan.arrival x) v1100 v1143)) : (ℝ))) ≥ ((↑((WholeReference.Input.turnaround d)) : (ℝ)) - v1230)) ∧ (((v1104 v1147) - (↑(((WholeReference.Plan.arrival x) v1100 v1143)) : (ℝ))) ≤ ((↑((WholeReference.Input.turnaround d)) : (ℝ)) + v1230))))))))))))))
def f7 (d : Input p) (x : Plan p) : Prop := (∀ v1340 : (Fin (WholeReference.Parameter.aircraft p)), (∀ v1344 : (Fin (WholeReference.Parameter.inputSlots p)), (let v1348 : ((Fin (WholeReference.Parameter.requests p)) → (Nat)) := (fun v1354 : (Fin (WholeReference.Parameter.requests p)) => (Option.elim ((WholeReference.Plan.ticket x) v1354) ((0) : (Nat)) (fun v1366 : (WholeReference.Ticket p) => (if (((WholeReference.Ticket.plane v1366) = v1340) ∧ (((WholeReference.Ticket.first v1366) = v1344) ∨ (((WholeReference.Ticket.twoLeg v1366) = (true)) ∧ ((Nat.succ (Fin.val (WholeReference.Ticket.first v1366))) = (Fin.val v1344))))) then ((1) : (Nat)) else (0))))); (((∑ v1398 : (Fin (WholeReference.Parameter.requests p)), (v1348 v1398)) ≤ (2)) ∧ ((∑ v1407 : (Fin (WholeReference.Parameter.requests p)), (((WholeReference.Input.passengers d) v1407) * (v1348 v1407))) ≤ (WholeReference.Input.seats d))))))
def f8 (d : Input p) (x : Plan p) : Prop := (∀ v1421 : (Fin (WholeReference.Parameter.nodes p)), (∀ v1425 : (Fin (WholeReference.Parameter.nodes p)), (∀ v1429 : (Fin (Nat.succ (WholeReference.Parameter.horizon p))), (((v1421 ≠ v1425) ∧ ((Fin.val v1429) ≥ (1))) → ((∑ v1444 : (Fin (WholeReference.Parameter.aircraft p)), (∑ v1448 : (Fin (WholeReference.Parameter.inputSlots p)), (∑ v1452 : (Fin (Nat.succ (WholeReference.Parameter.horizon p))), (if (((Fin.val v1452) < (Fin.val v1429)) ∧ ((Fin.val v1429) ≤ ((Fin.val v1452) + ((WholeReference.Input.flightTime d) v1421 v1425)))) then (Option.elim ((WholeReference.Plan.flight x) v1444 v1448) ((0) : (Nat)) (fun v1484 : (WholeReference.Flight p) => (if (((WholeReference.Flight.fromNode v1484) = v1421) ∧ ((WholeReference.Flight.toNode v1484) = v1425) ∧ ((WholeReference.Flight.depart v1484) = v1452)) then ((1) : (Nat)) else (0)))) else (0))))) ≤ ((WholeReference.Input.flightCapacity d) v1421 v1425))))))
def f9 (d : Input p) (x : Plan p) : Prop := (∀ v1511 : (Fin (WholeReference.Parameter.nodes p)), (∀ v1515 : (Fin (Nat.succ (WholeReference.Parameter.horizon p))), (let v1520 : ((Fin (WholeReference.Parameter.aircraft p)) → (ℝ)) := (fun v1526 : (Fin (WholeReference.Parameter.aircraft p)) => (((if (((WholeReference.Input.base d) v1526) = v1511) then ((1) : (ℝ)) else (0)) + (∑ v1543 : (Fin (WholeReference.Parameter.inputSlots p)), (∑ v1547 : (Fin (WholeReference.Parameter.nodes p)), (∑ v1551 : (Fin (Nat.succ (WholeReference.Parameter.horizon p))), (if (((Fin.val v1551) + ((WholeReference.Input.flightTime d) v1547 v1511)) < (Fin.val v1515)) then (Option.elim ((WholeReference.Plan.flight x) v1526 v1543) ((0) : (ℝ)) (fun v1577 : (WholeReference.Flight p) => (if (((WholeReference.Flight.fromNode v1577) = v1547) ∧ ((WholeReference.Flight.toNode v1577) = v1511) ∧ ((WholeReference.Flight.depart v1577) = v1551)) then ((1) : (ℝ)) else (0)))) else (0)))))) - (∑ v1599 : (Fin (WholeReference.Parameter.inputSlots p)), (∑ v1603 : (Fin (WholeReference.Parameter.nodes p)), (∑ v1607 : (Fin (Nat.succ (WholeReference.Parameter.horizon p))), (if ((Fin.val v1607) < (Fin.val v1515)) then (Option.elim ((WholeReference.Plan.flight x) v1526 v1599) ((0) : (ℝ)) (fun v1627 : (WholeReference.Flight p) => (if (((WholeReference.Flight.fromNode v1627) = v1511) ∧ ((WholeReference.Flight.toNode v1627) = v1603) ∧ ((WholeReference.Flight.depart v1627) = v1607)) then ((1) : (ℝ)) else (0)))) else (0))))))); ((∀ v1650 : (Fin (WholeReference.Parameter.aircraft p)), (((v1520 v1650) ≥ (0)) ∧ ((v1520 v1650) ≤ (1)))) ∧ ((∑ v1666 : (Fin (WholeReference.Parameter.aircraft p)), (v1520 v1666)) ≤ (↑(((WholeReference.Input.parkingCapacity d) v1511)) : (ℝ)))))))

theorem decompose (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ f0 d x ∧ f1 d x ∧ f2 d x ∧ f3 d x ∧ f4 d x ∧
    f5 d x ∧ f6 d x ∧ f7 d x ∧ f8 d x ∧ f9 d x := Iff.rfl


def move (f : Option (Flight p)) (i j : Node p) : ℝ :=
  ∑ t : Time p, f.elim 0 fun a => if a.fromNode=i ∧ a.toNode=j ∧ a.depart=t then 1 else 0
def used (f : Option (Flight p)) : ℝ := if f=none then 0 else 1
def out (f : Option (Flight p)) (i : Node p) : ℝ :=
  f.elim 0 fun a => if a.fromNode=i then 1 else 0
def into (f : Option (Flight p)) (i : Node p) : ℝ :=
  f.elim 0 fun a => if a.toNode=i then 1 else 0
theorem moveEq (a : Flight p) (i j : Node p) :
    move (some a) i j = if a.fromNode=i ∧ a.toNode=j then 1 else 0 := by
  by_cases h : a.fromNode=i <;> by_cases g : a.toNode=j <;> simp [move,Option.elim,h,g]
theorem sumOut (f : Option (Flight p)) (i : Node p) : (∑ j, move f i j) = out f i := by
  cases f with
  | none => simp [move,Option.elim,out]
  | some a => by_cases h : a.fromNode=i <;> simp [moveEq,out,Option.elim,h]
theorem sumIn (f : Option (Flight p)) (j : Node p) : (∑ i, move f i j) = into f j := by
  cases f with
  | none => simp [move,Option.elim,into]
  | some a => by_cases h : a.toNode=j <;> simp [moveEq,into,Option.elim,h]
theorem sumUsed (f : Option (Flight p)) : (∑ i, out f i) = used f := by
  cases f <;> simp [out,used,Option.elim]
theorem cost (d : Input p) (x : Plan p) : (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  congr 1
  · apply Finset.sum_congr rfl
    intro g _
    cases x.ticket g <;> simp
  · apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    cases x.flight n m with
    | none => simp [Option.elim]
    | some f =>
      have e (i : Node p) :
          (∑ j, d.cost i j * (if f.fromNode=i ∧ f.toNode=j then 1 else 0)) =
          if f.fromNode=i then d.cost i f.toNode else 0 := by
        by_cases h : f.fromNode=i <;> simp [h,mul_ite]
      simp only [Option.elim,e]
      simp

def flightPath (d : Input p) (x : Plan p) (n : Plane p) : Prop :=
  (∀ m : Slot p, m.val < slots d →
    used (x.flight n m) ≤ 1 ∧ (m.val=0 → used (x.flight n m) = 1) ∧
    (∀ j : Slot p, j.val=m.val+1 ∧ j.val < slots d →
      used (x.flight n j) ≤ used (x.flight n m) ∧
      ∀ i, into (x.flight n m) i ≥ out (x.flight n j) i) ∧
    into (x.flight n m) (d.base n) ≥ used (x.flight n m) -
      (∑ j : Slot p, if j.val=m.val+1 ∧ j.val < slots d then used (x.flight n j) else 0)) ∧
  (∑ m, out (x.flight n m) (d.base n)) = ∑ m, into (x.flight n m) (d.base n)
theorem pathEq (d : Input p) (x : Plan p) : f2 d x ↔ ∀ n, flightPath d x n := by
  unfold f2
  change (∀ n, (∀ m : Slot p, m.val < slots d →
    (∑ i, ∑ j, move (x.flight n m) i j) ≤ 1 ∧ (m.val=0 → (∑ i, ∑ j, move (x.flight n m) i j) = 1) ∧
    (∀ j : Slot p, j.val=m.val+1 ∧ j.val < slots d →
      (∑ a, ∑ b, move (x.flight n j) a b) ≤ (∑ a, ∑ b, move (x.flight n m) a b) ∧
      ∀ i, (∑ a, move (x.flight n m) a i) ≥ ∑ a, move (x.flight n j) i a) ∧
    (∑ a, move (x.flight n m) a (d.base n)) ≥ (∑ a, ∑ b, move (x.flight n m) a b) -
      (∑ j : Slot p, if j.val=m.val+1 ∧ j.val < slots d then (∑ a, ∑ b, move (x.flight n j) a b) else 0)) ∧
     (∑ m, ∑ j, move (x.flight n m) (d.base n) j) = ∑ m, ∑ i, move (x.flight n m) i (d.base n)) ↔ _
  simp only [sumOut,sumIn,sumUsed,flightPath]

theorem prevEq {α : Type} (u : Slot p → α) (a : α) (m j : Slot p) (e : j.val+1=m.val) :
    previous u a m = u j := by
  unfold previous
  rw [if_neg (by omega)]
  congr 1; apply Fin.ext; simp; omega
theorem prior (u : Slot p → ℝ) (m : Slot p) :
    (∑ j : Slot p, if j.val+1=m.val then u j else 0) = previous u 0 m := by
  by_cases z : m.val=0
  · simp [previous,z]
  · let j : Slot p := ⟨m.val-1,by have := m.isLt; omega⟩
    have e : j.val+1=m.val := by dsimp [j]; omega
    rw [Finset.sum_eq_single j,prevEq u 0 m j e,if_pos e]
    · intro i _ ne
      exact if_neg (fun a => ne (Fin.ext (by omega)))
    · simp
theorem priorTime (x : Plan p) (n : Plane p) (m : Slot p) :
    (∑ j : Slot p, if j.val+1=m.val then (x.arrival n j:ℝ) else 0) =
      ((previous (x.arrival n) 0 m : ℕ) : ℝ) := by
  rw [prior (fun j => (x.arrival n j:ℝ)) m]
  unfold previous; split <;> simp
theorem priorBattery (x : Plan p) (d : Input p) (n : Plane p) (m : Slot p) :
    (if m.val=0 then d.maxBattery else ∑ j : Slot p, if j.val+1=m.val then x.remaining n j else 0) =
      previous (x.remaining n) d.maxBattery m := by
  rw [prior]
  by_cases z : m.val=0 <;> simp [previous,z]


variable {x : Plan p} {d : Input p} {n : Plane p} {m : Slot p} {f : Flight p}
def rangeOk (d : Input p) (x : Plan p) : Prop :=
  (∀ n, ∃ m : Slot p, m.val = 0 ∧ (x.flight n m).isSome = true) ∧
  (∀ n m f, x.flight n m = some f → m.val < slots d) ∧
  (∀ n m, m.val < slots d → slotOk d x n m)

theorem fullRange (h : feasible d x) : rangeOk d x := by
  refine ⟨h.1,?_,fun n m _ => h.2.1 n m⟩
  intro n m f ef
  have c := (h.2.1 n m).2.2.2.2.2
  rw [ef] at c
  exact lt_min m.isLt c.2.1

theorem before (h : f0 d x) (h2 : flightPath d x n) (inRange : m.val < slots d)
    (pos : m.val ≠ 0) (ef : x.flight n m = some f) :
    ∃ a : Flight p, previous (x.flight n) none m = some a ∧ a.toNode=f.fromNode := by
  let i : Slot p := ⟨m.val-1,by have := m.isLt; omega⟩
  have e : i.val+1=m.val := by simp [i]; omega
  have b := ((h2.1 i (by omega)).2.2.1 m ⟨e.symm,inRange⟩).2 f.fromNode
  rw [prevEq (x.flight n) none m i e]
  cases a : x.flight n i with
  | none => norm_num [a,ef,into,out,Option.elim] at b
  | some j =>
    refine ⟨j,rfl,?_⟩
    by_contra bad
    norm_num [a,ef,into,out,Option.elim,bad] at b

theorem following (h2 : flightPath d x n) (inRange : m.val < slots d)
    (ef : x.flight n m = some f) (ne : f.toNode ≠ d.base n) :
    ∃ j : Slot p, j.val=m.val+1 ∧ (x.flight n j).isSome = true := by
  by_contra no
  have z : (∑ j : Slot p, if j.val=m.val+1 ∧ j.val < slots d then used (x.flight n j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i a
      cases e : x.flight n j
      · simp [used]
      · exact False.elim (no ⟨j,a.1,by simp [e]⟩)
    · rfl
  have b := (h2.1 m inRange).2.2.2
  rw [z,ef] at b
  norm_num [used,ne,into,Option.elim] at b

theorem buildRange (h0 : f0 d x) (h1 : f1 d x) (h2 : f2 d x) (h3 : f3 d x) : rangeOk d x := by
  refine ⟨?_,?_,?_⟩
  · intro n
    obtain ⟨m,z,_,ne⟩ := (h0.1 n).1
    refine ⟨m,z,?_⟩
    cases a : x.flight n m
    · contradiction
    · rfl
  · intro n m f e
    by_contra hn
    have no := (h0.1 n).2 m (le_of_not_gt hn)
    rw [e] at no; contradiction
  · intro n m hm
    have w := h3 n m hm
    have hp := (pathEq d x).mp h2 n
    have a := h1 n m
    dsimp only at w a
    rw [priorTime,priorBattery] at w
    obtain ⟨_,ub,_,_,tu,tl,c1,c2,lo,hi,pos,bal,full,max,init,rate⟩ := w
    refine ⟨lo,hi,pos,full,by exact_mod_cast ub,?_⟩
    cases ef : x.flight n m with
    | none =>
      rw [ef] at c1 c2 bal max
      simp only [Option.elim,if_true,mul_zero,add_zero,sub_zero] at c1 c2 bal max
      have z := le_antisymm max pos
      rw [z,add_zero] at bal
      have time := le_antisymm c1 c2
      refine ⟨z,bal,by exact_mod_cast time,?_⟩
      intro zz
      have bad := (hp.1 m hm).2.1 zz
      norm_num [ef,used] at bad
    | some f =>
      rw [ef] at a tu tl c2 bal max rate
      simp only [Option.elim,if_false, if_neg (show (some f:Option (Flight p)) ≠ none from by simp),sub_self,mul_zero,add_zero,sub_zero,mul_one] at a tu tl c2 bal max
      have time := le_antisymm tu tl
      have eq : x.arrival n m = f.depart.val + d.flightTime f.fromNode f.toNode := by exact_mod_cast time
      have tb : previous (x.arrival n) 0 m + d.turnaround ≤ f.depart.val := by
        rw [time] at c2
        exact_mod_cast (le_of_add_le_add_right c2)
      refine ⟨a.1,(lt_min_iff.mp hm).2,a.2.1,eq,tb,bal,max,?_,following hp hm ef⟩
      split
      · rename_i e; exact ⟨a.2.2.2.1 e,init e⟩
      · rename_i ne
        refine ⟨before h0 hp hm ne ef,?_,?_⟩
        · have t := (rate (by omega)).2
          simp only [Option.elim,time,add_sub_cancel_right] at t
          rw [mul_comm d.chargeRate]; exact t
        · intro off
          have t := (rate (by omega)).1
          simp [off,Option.elim] at t
          exact le_antisymm t pos


theorem active (h : rangeOk d x) (ef : x.flight n m=some f) :
    f.fromNode ≠ f.toNode ∧
    (m.val+1)*d.turnaround + m.val*d.minFlight ≤ f.depart.val ∧
    x.arrival n m = f.depart.val + d.flightTime f.fromNode f.toNode ∧
    previous (x.arrival n) 0 m + d.turnaround ≤ f.depart.val ∧
    (m.val=0 → f.fromNode=d.base n) ∧
    (m.val≠0 → ∃ a, previous (x.flight n) none m=some a ∧ a.toNode=f.fromNode) ∧
    (f.toNode≠d.base n → ∃ j : Slot p, j.val=m.val+1 ∧ (x.flight n j).isSome=true) := by
  have q := (h.2.2 n m (h.2.1 n m f ef)).2.2.2.2.2
  rw [ef] at q
  have r := q.2.2.2.2.2.2.2.1
  refine ⟨q.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,?_,?_,q.2.2.2.2.2.2.2.2⟩
  · intro e; rw [if_pos e] at r; exact r.1
  · intro e; rw [if_neg e] at r; exact r.1
theorem link (h : rangeOk d x) {j : Slot p} (e : j.val=m.val+1)
    (ef : x.flight n j=some f) : ∃ a, x.flight n m = some a ∧ a.toNode=f.fromNode := by
  have q := (active h ef).2.2.2.2.2.1 (by omega)
  rw [prevEq _ _ j m e.symm] at q
  exact q
theorem ends (h : rangeOk d x) (ef : x.flight n m=some f)
    (no : ∀ j : Slot p, j.val=m.val+1 → x.flight n j=none) : f.toNode=d.base n := by
  by_contra ne
  obtain ⟨j,e,a⟩ := (active h ef).2.2.2.2.2.2 ne
  rw [no j e] at a; contradiction
theorem reserve (h : rangeOk d x) (n : Plane p) (s : Node p → ℕ)
    (b : s (d.base n)=0) (short : ∀ i j, i ≠ j → s i ≤ d.flightTime i j + s j)
    (k : ℕ) (m : Slot p) (lt : p.inputSlots ≤ m.val+k)
    (f : Flight p) (ef : x.flight n m=some f) : x.arrival n m + s f.toNode ≤ p.horizon := by
  induction k generalizing m f with
  | zero => have := m.isLt; omega
  | succ k ih =>
    by_cases same : f.toNode = d.base n
    · rw [same,b,add_zero]
      exact (h.2.2 n m (h.2.1 n m f ef)).2.2.2.2.1
    obtain ⟨j,e,jobs⟩ := (active h ef).2.2.2.2.2.2 same
    cases ej : x.flight n j with
    | none => rw [ej] at jobs; contradiction
    | some g =>
      obtain ⟨a,q,eq⟩ := link h e ej
      rw [ef] at q; cases q
      have aa := active h ej
      have a1 := short _ _ aa.1
      have a2 := aa.2.2.1
      have a3 := aa.2.2.2.1
      rw [prevEq _ _ j m e.symm] at a3
      have last := ih j (by omega) g ej
      rw [eq]; omega

theorem validFlight (h : rangeOk d x) : f1 d x := by
  dsimp only [f1]
  intro n m
  cases ef : x.flight n m with
  | none => exact True.intro
  | some f =>
    have a := active h ef
    refine ⟨a.1,a.2.1,?_,a.2.2.2.2.1,?_⟩
    · rw [← a.2.2.1]
      exact (h.2.2 n m (h.2.1 n m f ef)).2.2.2.2.1
    · intro _ s b
      rw [← a.2.2.1]
      exact reserve h n s b.1 b.2 p.inputSlots m (by omega) f ef

theorem missingNext (h : rangeOk d x)
    (no : ∀ j : Slot p, j.val=m.val+1 → x.flight n j=none) :
    into (x.flight n m) (d.base n) - used (x.flight n m) = 0 := by
  cases e : x.flight n m with
  | none => simp [into,used,Option.elim]
  | some f => simp [into,used,Option.elim,ends h e no]
theorem shift (h : rangeOk d x) (n : Plane p) (m : Slot p) :
    out (x.flight n m) (d.base n) - used (x.flight n m) =
      ∑ j : Slot p, if j.val+1=m.val then into (x.flight n j) (d.base n)-used (x.flight n j) else 0 := by
  by_cases z : m.val=0
  · cases e : x.flight n m with
    | none => simp [out,used,Option.elim,z]
    | some f => simp [out,used,Option.elim,z,(active h e).2.2.2.2.1 z]
  · let j : Slot p := ⟨m.val-1,by have := m.isLt; omega⟩
    have e : j.val+1=m.val := by dsimp [j]; omega
    rw [Finset.sum_eq_single j,if_pos e]
    · cases ef : x.flight n m with
      | none =>
        rw [missingNext h (n:=n) (m:=j) (by intro i a; rw [show i=m from Fin.ext (by omega),ef])]
        simp [out,used,Option.elim]
      | some f =>
        obtain ⟨a,b,c⟩ := link h e.symm ef
        simp [b,out,into,used,Option.elim,c]
    · intro i _ ne
      exact if_neg (fun a => ne (Fin.ext (by omega)))
    · simp
theorem balance (h : rangeOk d x) (n : Plane p) :
    (∑ m, out (x.flight n m) (d.base n)) = ∑ m, into (x.flight n m) (d.base n) := by
  suffices e : (∑ m, out (x.flight n m) (d.base n)) - (∑ m,used (x.flight n m)) =
        (∑ m, into (x.flight n m) (d.base n)) - (∑ m,used (x.flight n m)) by linarith
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [shift h n]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases b : j.val+1 < p.inputSlots
  · let m : Slot p := ⟨j.val+1,b⟩
    rw [Finset.sum_eq_single m,if_pos (show j.val+1=m.val from rfl)]
    · intro i _ ne
      exact if_neg (fun q => ne (Fin.ext q.symm))
    · simp
  · have z := missingNext h (n:=n) (m:=j) (by intro i a; have := i.isLt; omega)
    simp [z]


theorem validSequence (h : rangeOk d x) : f2 d x := by
  apply (pathEq d x).mpr
  intro n
  refine ⟨?_,balance h n⟩
  intro m hm
  refine ⟨?_,?_,?_,?_⟩
  · unfold used; split <;> norm_num
  · intro z
    obtain ⟨r,e,k⟩ := h.1 n
    have eq : m=r := Fin.ext (z.trans e.symm)
    rw [eq]; cases s : x.flight n r
    · rw [s] at k; contradiction
    · simp [used]
  · intro j e
    cases a : x.flight n j with
    | none =>
      constructor
      · simp [used]; split <;> norm_num
      · intro i
        cases b : x.flight n m <;> simp [into,out,Option.elim] ; split <;> norm_num
    | some f =>
      obtain ⟨g,b,c⟩ := link h e.1 a
      simp [b,c,into,out,Option.elim,used]
  · have nn (j : Slot p) :
        0 ≤ if j.val=m.val+1 ∧ j.val<slots d then used (x.flight n j) else 0 := by
      unfold used; split_ifs <;> norm_num
    have z := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => nn j)
    cases a : x.flight n m with
    | none =>
      simp only [into,used,Option.elim,if_true] at *
      linarith
    | some f =>
      by_cases eq : f.toNode = d.base n
      · simp only [into,used,Option.elim,eq,if_true] at *
        simp
        linarith
      · obtain ⟨j,e,live⟩ := (active h a).2.2.2.2.2.2 eq
        have l := Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ j)
        cases b : x.flight n j with
        | none => rw [b] at live; contradiction
        | some g =>
          rw [if_pos ⟨e,h.2.1 n j g b⟩,b] at l
          simp only [into,Option.elim,if_neg eq,used] at l ⊢
          simp at l ⊢
          linarith

theorem validTiming (h : rangeOk d x) : f3 d x := by
  dsimp only [f3]
  intro n m hm
  rw [priorTime,priorBattery]
  obtain ⟨lo,hi,pos,full,ub,w⟩ := h.2.2 n m hm
  have upper : (x.arrival n m:ℝ) ≤ p.horizon := by exact_mod_cast ub
  have beforePos : (0:ℝ) ≤ (previous (x.arrival n) 0 m:ℕ) := Nat.cast_nonneg _
  cases e : x.flight n m with
  | none =>
    rw [e] at w
    obtain ⟨z,q,t,off⟩ := w
    simp only [Option.elim,z,q,t,if_true,mul_zero,add_zero,sub_zero,sub_self,zero_sub,mul_one] at *
    have b := Nat.cast_nonneg (α:=ℝ) p.horizon
    constructor
    · exact beforePos
    all_goals repeat' first | constructor | intro
    all_goals first | assumption | rfl | linarith
  | some f =>
    rw [e] at w
    obtain ⟨_,_,_,a,b,q,c,rate,_⟩ := w
    have t : (x.arrival n m:ℝ) = f.depart.val + (d.flightTime f.fromNode f.toNode:ℝ) := by exact_mod_cast a
    have r : ((previous (x.arrival n) 0 m:ℕ):ℝ) + d.turnaround ≤ (f.depart.val:ℝ) := by exact_mod_cast b
    have g : f.depart.val ≤ p.horizon := by have := f.depart.isLt; omega
    have ge : (f.depart.val:ℝ) ≤ p.horizon := by exact_mod_cast g
    simp only [Option.elim,if_false,if_neg (show some f ≠ (none:Option (Flight p)) by simp),
      sub_self,mul_zero,mul_one,sub_zero,add_zero,t,add_sub_cancel_right]
    refine ⟨add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),by linarith,Nat.cast_nonneg _,ge,le_rfl,le_rfl,by linarith,
      by linarith,lo,hi,pos,q,full,c,?_,?_⟩
    · intro z; rw [if_pos z] at rate; exact rate.2
    · intro z
      rw [if_neg (show m.val ≠ 0 by omega)] at rate
      refine ⟨?_,?_⟩
      · cases b : d.charger f.fromNode
        · simp [rate.2.2 b]
        · simpa using c
      · rw [mul_comm (1/10:ℝ)]; exact rate.2.1


def depart (d : Input p) (x : Plan p) (n : Plane p) (m : Slot p) : ℝ :=
  (x.arrival n m:ℝ) - (x.flight n m).elim 0 (fun f => (d.flightTime f.fromNode f.toNode:ℝ))
theorem departEq (h : rangeOk d x) (ef : x.flight n m=some f) :
    depart d x n m = (f.depart.val : ℝ) := by
  simp [depart,ef,Option.elim,(active h ef).2.2.1]
theorem within (h : rangeOk d x) (n : Plane p) (m : Slot p) (hm : m.val < slots d) :
    0 ≤ depart d x n m ∧ depart d x n m ≤ p.horizon ∧ previous (x.arrival n) 0 m ≤ p.horizon := by
  refine ⟨?_,?_,?_⟩
  · cases e : x.flight n m with
    | none => simp [depart,e,Option.elim]
    | some f => rw [departEq h e]; exact Nat.cast_nonneg _
  · cases e : x.flight n m with
    | none => simpa [depart,e,Option.elim] using (h.2.2 n m hm).2.2.2.2.1
    | some f => rw [departEq h e]; exact_mod_cast (show f.depart.val ≤ p.horizon from Nat.le_of_lt_succ f.depart.isLt)
  · unfold previous
    split
    · exact Nat.zero_le _
    · exact (h.2.2 n _ (by simp; omega)).2.2.2.2.1
def deadline (d : Input p) (g : WholeReference.Group p) :=
  min (d.latest g) (d.requestTime g + d.maxWait)
def slack (d : Input p) (x : Plan p) (g : WholeReference.Group p)
    (n : Plane p) (m : Slot p) (u : ℝ) : Prop :=
  ((previous (x.arrival n) 0 m:ℕ):ℝ) ≤ d.requestTime g + u ∧
    depart d x n m ≥ (d.requestTime g:ℝ) - u ∧ depart d x n m ≤ deadline d g + u
theorem freeSlack (ok : domain d) (h : rangeOk d x) (g : WholeReference.Group p)
    (n : Plane p) (m : Slot p) (hm : m.val < slots d) : slack d x g n m p.horizon := by
  have a := within h n m hm
  have b : ((previous (x.arrival n) 0 m:ℕ):ℝ) ≤ p.horizon := by exact_mod_cast a.2.2
  have c : (d.requestTime g:ℝ) ≤ p.horizon := by exact_mod_cast ok.2 g
  have u := Nat.cast_nonneg (α:=ℝ) (d.requestTime g)
  have w := Nat.cast_nonneg (α:=ℝ) (deadline d g)
  exact ⟨by linarith,by linarith [a.1],by linarith [a.2.1]⟩
theorem closedSlack (h : rangeOk d x) (g : WholeReference.Group p) (ef : x.flight n m=some f) :
    slack d x g n m 0 ↔
    previous (x.arrival n) 0 m ≤ d.requestTime g ∧ d.requestTime g ≤ f.depart.val ∧
    f.depart.val ≤ deadline d g := by
  unfold slack
  rw [departEq h ef]
  simp [ge_iff_le]

def flyTicket (d : Input p) (x : Plan p) :=
  ∀ g z, x.ticket g=some z → ticketOk d x g z
theorem service (h : rangeOk d x) (q : f4 d x) (t : f5 d x) (w : f6 d x) : flyTicket d x := by
  intro g z et
  have a := q g
  dsimp only at a
  rw [et] at a
  simp only [Option.elim] at a
  cases ef : x.flight z.plane z.first with
  | none => rw [ef] at a; contradiction
  | some f =>
    rw [ef] at a
    simp only [Option.elim] at a
    have hm := h.2.1 _ _ _ ef
    refine ⟨f,ef,a.1,?_⟩
    cases two : z.twoLeg with
    | false =>
      have e := t g z.plane z.first hm
      simp only [et,Option.elim,two,if_true,and_self,sub_self,mul_zero,priorTime] at e
      have b := (closedSlack h g ef).mp e
      simp only [two,Bool.false_eq_true,if_false] at a
      exact ⟨b.1,b.2.1,b.2.2,a.2⟩
    | true =>
      simp only [two,if_true] at a
      obtain ⟨_,a,b,c,_,j,ej,r⟩ := a
      cases ef2 : x.flight z.plane j with
      | none => rw [ef2] at r; contradiction
      | some f2 =>
        rw [ef2] at r
        have e := w g z.plane z.first j f.toNode ⟨a,b,c,ej,h.2.1 _ _ _ ef2⟩
        simp only [et,Option.elim,two,ef,if_true,and_self,sub_self,mul_zero,priorTime] at e
        have eq : slack d x g z.plane z.first 0 := by
          unfold slack depart
          rw [ef]
          exact ⟨e.1,e.2.1,e.2.2.1⟩
        have s := (closedSlack h g ef).mp eq
        refine ⟨s.1,s.2.1,s.2.2,a,b,c,j,f2,ej,ef2,r.1,r.2,?_⟩
        have diff : depart d x z.plane j - x.arrival z.plane z.first =
            (d.turnaround:ℝ) := by
          simp only [add_zero,sub_zero] at e
          exact le_antisymm e.2.2.2.2 e.2.2.2.1
        rw [departEq h ef2] at diff
        have eq := (sub_eq_iff_eq_add.mp diff).trans (add_comm _ _)
        exact_mod_cast eq


theorem bounds (h : rangeOk d x) (n : Plane p) : d.turnaround ≤ p.horizon := by
  obtain ⟨m,z,w⟩ := h.1 n
  cases e : x.flight n m with
  | none => rw [e] at w; contradiction
  | some f =>
    have b := (active h e).2.2.2.1
    have := f.depart.isLt
    omega

theorem idleTransfer (h : rangeOk d x) {j : Slot p} (e : j.val=m.val+1) (hj : j.val<slots d) (n : Plane p) :
    depart d x n j - x.arrival n m ≥ (d.turnaround:ℝ) - p.horizon ∧
    depart d x n j - x.arrival n m ≤ (d.turnaround:ℝ) + p.horizon := by
  have t : depart d x n j ≥ (x.arrival n m:ℝ) := by
    have a := (h.2.2 n j hj).2.2.2.2.2
    cases b : x.flight n j with
    | none =>
      rw [b] at a
      have eq := a.2.2.1
      rw [prevEq _ _ j m e.symm] at eq
      simp [depart,b,eq,Option.elim]
    | some f =>
      rw [departEq h b]
      have q := (active h b).2.2.2.1
      rw [prevEq _ _ j m e.symm] at q
      exact_mod_cast (show x.arrival n m ≤ f.depart.val by omega)
  have u : (d.turnaround:ℝ) ≤ p.horizon := by exact_mod_cast bounds h n
  have r := (within h n j hj).2.1
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d.turnaround,Nat.cast_nonneg (α:=ℝ) (x.arrival n m)]
theorem validFirst (h : rangeOk d x) (a : flyTicket d x) : f0 d x := by
  constructor
  · intro n
    constructor
    · obtain ⟨m,z,w⟩ := h.1 n
      cases e : x.flight n m with
      | none => rw [e] at w; contradiction
      | some f => exact ⟨m,z,h.2.1 _ _ _ e,by simp [e]⟩
    · intro m hm
      cases e : x.flight n m with
      | none => rfl
      | some f => exact False.elim (not_le.mpr (h.2.1 _ _ _ e) hm)
  · intro g
    cases e : x.ticket g with
    | none => exact True.intro
    | some z =>
      obtain ⟨f,b,_⟩ := a g z e
      exact h.2.1 _ _ _ b

theorem validTicket (h : rangeOk d x) (a : flyTicket d x) : f4 d x := by
  dsimp only [f4]
  intro g
  cases e : x.ticket g with
  | none => exact True.intro
  | some z =>
    obtain ⟨f,b,c,_,_,_,w⟩ := a g z e
    simp only [Option.elim,b]
    refine ⟨c,?_⟩
    split
    · rename_i t
      rw [if_pos t] at w
      obtain ⟨i,j,k,l,q,le,t,u,v,_⟩ := w
      have hq := h.2.1 _ _ _ t
      rw [le] at hq
      exact ⟨i,j,k,hq,l,le,by rw [t];exact ⟨u,v⟩⟩
    · rename_i t
      rw [if_neg t] at w; exact w
theorem validDirect (ok : domain d) (h : rangeOk d x) (a : flyTicket d x) : f5 d x := by
  dsimp only [f5]
  intro g n m hm
  rw [priorTime]
  have b := freeSlack ok h g n m hm
  cases e : x.ticket g with
  | none =>
    simp only [Option.elim,sub_zero,mul_one]; exact b
  | some z =>
    simp only [Option.elim]
    split
    · rename_i u
      obtain ⟨f,r,_,p,q,s,_⟩ := a g z e
      rw [u.1,u.2.1] at r p
      simp only [sub_self,mul_zero]
      exact (closedSlack h g r).mpr ⟨p,q,s⟩
    · simp only [sub_zero,mul_one]; exact b
theorem validConnection (ok : domain d) (h : rangeOk d x) (a : flyTicket d x) : f6 d x := by
  dsimp only [f6]
  intro g n m j i v
  have e := v.2.2.2.1
  have hj : j.val < slots d := v.2.2.2.2
  have hm : m.val < slots d := by omega
  rw [priorTime]
  have b := freeSlack ok h g n m hm
  have w := idleTransfer h e hj n
  cases et : x.ticket g with
  | none =>
    simp only [Option.elim,sub_zero,mul_one]
    exact ⟨b.1,b.2.1,b.2.2,w⟩
  | some z =>
    change let y : ℝ := (if z.plane=n ∧ z.first=m ∧ z.twoLeg=true ∧
        (x.flight n m).elim False (fun f => f.toNode=i) then 1 else 0)
      let l := (p.horizon:ℝ)*(1-y)
      ((previous (x.arrival n) 0 m:ℕ):ℝ) ≤ d.requestTime g + l ∧
      depart d x n m ≥ (d.requestTime g:ℝ)-l ∧ depart d x n m ≤ deadline d g+l ∧
      depart d x n j - x.arrival n m ≥ (d.turnaround:ℝ)-l ∧
      depart d x n j - x.arrival n m ≤ (d.turnaround:ℝ)+l
    dsimp only
    split
    · rename_i u
      obtain ⟨f,r,_,p1,q,s,t⟩ := a g z et
      rw [if_pos u.2.2.1] at t
      obtain ⟨_,_,_,k,f2,kj,second,_,_,time⟩ := t
      rw [u.2.1] at kj
      have jk : k=j := Fin.ext (by omega)
      rw [u.1,u.2.1] at r p1
      rw [u.1,jk] at second
      rw [u.1,u.2.1] at time
      have e1 := (closedSlack h g r).mpr ⟨p1,q,s⟩
      have e2 : depart d x n j = (x.arrival n m:ℝ) + d.turnaround := by
        rw [departEq h second]; exact_mod_cast time
      simp only [sub_self,mul_zero]
      refine ⟨e1.1,e1.2.1,e1.2.2,?_,?_⟩ <;> linarith
    · simp only [sub_zero,mul_one]
      exact ⟨b.1,b.2.1,b.2.2,w⟩


def cap (d : Input p) (x : Plan p) : Prop :=
  ∀ n m, (∑ g, if carries x n m g then 1 else 0 : Nat) ≤ 2 ∧
    (∑ g, if carries x n m g then d.passengers g else 0) ≤ d.seats
theorem capEq (d : Input p) (x : Plan p) : f7 d x ↔ cap d x := by
  have i (n : Plane p) (m : Slot p) (g : WholeReference.Group p) :
      ((x.ticket g).elim (0:ℕ) (fun z => if z.plane=n ∧ (z.first=m ∨ z.twoLeg=true ∧ z.first.val+1=m.val)
        then 1 else 0)) = if carries x n m g then 1 else 0 := by
    unfold carries
    cases x.ticket g with
    | none => simp [Option.elim]
    | some z =>
      simp [Option.elim]
      simp only [show (z.first=m) ↔ (m=z.first) from eq_comm, show (z.first.val+1=m.val) ↔ (m.val=z.first.val+1) from eq_comm]
  simp only [f7,cap,i,mul_ite,mul_one,mul_zero]

def air (d : Input p) (x : Plan p) : Prop :=
  ∀ i j t, (∑ n, ∑ m, airborne x n m i j t) ≤ d.flightCapacity i j
theorem airEq (h : rangeOk d x) : f8 d x ↔ air d x := by
  have q (n : Plane p) (m : Slot p) (i j : Node p) (t : Time p) :
      (∑ s : Time p, if s.val<t.val ∧ t.val ≤ s.val+d.flightTime i j then
        (x.flight n m).elim (0:ℕ) (fun f => if f.fromNode=i ∧ f.toNode=j ∧ f.depart=s then 1 else 0)
        else 0) = airborne x n m i j t := by
    unfold airborne
    cases ef : x.flight n m with
    | none => simp [Option.elim]
    | some f =>
      rw [Finset.sum_eq_single f.depart]
      · by_cases a : f.fromNode=i <;> by_cases b : f.toNode=j <;>
          simp [a,b,Option.elim,(active h ef).2.2.1]
      · intro s _ ne
        simp [Option.elim,Ne.symm ne]
      · simp
  simp only [f8,q,air]
  constructor
  · intro a i j t
    by_cases b : i≠j ∧ t.val≥1
    · exact a i j t b
    · have z (n : Plane p) (m : Slot p) : airborne x n m i j t=0 := by
        unfold airborne
        cases ef : x.flight n m with
        | none => rfl
        | some f =>
          simp only
          split
          · rename_i e
            exact False.elim (b ⟨by rw [← e.1,← e.2.1];exact (active h ef).1,by have := e.2.2.1;omega⟩)
          · rfl
      simp [z]
  · exact fun a i j t _ => a i j t

def park (d : Input p) (x : Plan p) : Prop :=
  (∀ n i t, 0 ≤ parked d x n i t ∧ parked d x n i t ≤ 1) ∧
  (∀ i t, (∑ n, parked d x n i t) ≤ (d.parkingCapacity i:ℤ))
theorem groundEq (h : rangeOk d x) : f9 d x ↔ park d x := by
  have a (i : Node p) (t : Time p) (n : Plane p) :
      (if d.base n=i then (1:ℝ) else 0) +
      (∑ m, ∑ j, ∑ s : Time p, if s.val + d.flightTime j i<t.val then
        (x.flight n m).elim (0:ℝ) (fun f => if f.fromNode=j ∧ f.toNode=i ∧ f.depart=s then 1 else 0)
        else 0) -
      (∑ m, ∑ j, ∑ s : Time p, if s.val<t.val then
        (x.flight n m).elim (0:ℝ) (fun f => if f.fromNode=i ∧ f.toNode=j ∧ f.depart=s then 1 else 0)
        else 0) = (parked d x n i t:ℝ) := by
    unfold parked
    rw [add_sub_assoc,← Finset.sum_sub_distrib,Int.cast_add,Int.cast_sum]
    congr 1
    · split <;> norm_num
    apply Finset.sum_congr rfl
    intro m _
    cases ef : x.flight n m with
    | none => simp [Option.elim]
    | some f =>
      simp only [Option.elim]
      rw [Finset.sum_eq_single f.fromNode,Finset.sum_eq_single f.toNode]
      · rw [Finset.sum_eq_single f.depart,Finset.sum_eq_single f.depart]
        · simp only [(active h ef).2.2.1,Int.cast_sub, true_and, and_true]
          by_cases g : f.fromNode=i <;> by_cases a : f.toNode=i <;> simp [g,a]
        · intro s _ ne; simp [Ne.symm ne]
        · simp
        · intro s _ ne; simp [Ne.symm ne]
        · simp
      · intro s _ ne; simp [Ne.symm ne]
      · simp
      · intro s _ ne; simp [Ne.symm ne]
      · simp
  simp only [f9,a,park]
  constructor
  · intro b
    exact ⟨fun n i t => by exact_mod_cast (b i t).1 n, fun i t => by exact_mod_cast (b i t).2⟩
  · rintro ⟨b,c⟩ i t
    exact ⟨fun n => by exact_mod_cast b n i t,by exact_mod_cast c i t⟩


def clamp (d : Input p) (m : Slot p) : Slot p :=
  ⟨min m.val (slots d-1),lt_of_le_of_lt (min_le_left _ _) m.isLt⟩
def clean (d : Input p) (x : Plan p) : Plan p :=
  {x with
    arrival := fun n m => x.arrival n (clamp d m)
    remaining := fun n m => x.remaining n (clamp d m)
    charge := fun n m => if m.val < slots d then x.charge n m else 0}
theorem undo (d : Input p) (x : Plan p) : clean d (clean d x) = clean d x := by
  have twice (m : Slot p) : clamp d (clamp d m) = clamp d m := by
    apply Fin.ext; simp [clamp,min_assoc]
  have same (a : Prop) [Decidable a] (b : ℝ) :
      (if a then if a then b else 0 else 0)=if a then b else 0 := by split <;> simp_all
  simp [clean,twice,same]
theorem withinClamp (hm : m.val < slots d) : clamp d m = m := by
  apply Fin.ext
  simp [clamp]; omega
theorem cleanPrev {α : Type} (u : Slot p → α) (z : α) (hm : m.val<slots d) :
    previous (fun q => u (clamp d q)) z m = previous u z m := by
  unfold previous; split
  · rfl
  · dsimp only
    apply congrArg u
    apply withinClamp
    simp;omega
theorem unused (h : rangeOk d x) (n : Plane p) (hm : ¬ m.val<slots d) : x.flight n m=none := by
  cases e : x.flight n m with
  | none => rfl
  | some f => exact (hm (h.2.1 n m f e)).elim
theorem cleanSlot (h : rangeOk d x) (n : Plane p) (m : Slot p) : slotOk d (clean d x) n m := by
  by_cases hm : m.val < slots d
  · simp only [slotOk,clean,if_pos hm,cleanPrev (d:=d) _ _ hm,withinClamp hm]
    exact h.2.2 n m hm
  · obtain ⟨r,_,a⟩ := h.1 n
    have pos : 0 < slots d := by
      cases e : x.flight n r with
      | none => rw [e] at a; contradiction
      | some f => exact lt_of_le_of_lt (Nat.zero_le _) (h.2.1 _ _ _ e)
    have ne : m.val ≠ 0 := by omega
    have lt : (clamp d m).val < slots d := by simp [clamp]; omega
    have eq : clamp d ⟨m.val-1,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ = clamp d m := by
      apply Fin.ext; simp [clamp]; omega
    have v := h.2.2 n (clamp d m) lt
    simp only [slotOk,clean,if_neg hm,previous,if_neg ne,unused h n hm,eq,add_zero]
    exact ⟨v.1,v.2.1,le_rfl,v.2.1,v.2.2.2.2.1,True.intro,True.intro,True.intro,ne⟩
theorem cleanTicket (h : rangeOk d x) (a : flyTicket d x) : flyTicket d (clean d x) := by
  intro g z e
  obtain ⟨f,ef,b,c,w,l,k⟩ := a g z e
  have hm := h.2.1 _ _ _ ef
  simp only [ticketOk,clean,cleanPrev (d:=d) _ _ hm,withinClamp hm]
  exact ⟨f,ef,b,c,w,l,k⟩
theorem cleanAir (h : rangeOk d x) (a : air d x) : air d (clean d x) := by
  intro i j t
  have e (n : Plane p) (m : Slot p) : airborne (clean d x) n m i j t = airborne x n m i j t := by
    by_cases hm : m.val < slots d
    · simp only [airborne,clean,withinClamp hm]
    · simp [airborne,clean,unused h n hm]
  simp only [e]
  exact a i j t
theorem cleanPark (h : rangeOk d x) (a : park d x) : park d (clean d x) := by
  have e (n : Plane p) (i : Node p) (t : Time p) :
      parked d (clean d x) n i t = parked d x n i t := by
    unfold parked
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.val < slots d
    · simp only [clean,withinClamp hm]
    · simp [clean,unused h n hm]
  simp only [park,e]
  exact a

theorem forward (d : Input p) (x : Plan p) (h : (submitted p).feasible d x) :
    (model p).feasible d (clean d x) := by
  obtain ⟨a,b,c,e,f,g,j,k,l,m⟩ := (decompose d x).mp h
  have r := buildRange a b c e
  have parkOk := cleanPark r ((groundEq r).mp m)
  exact ⟨r.1,cleanSlot r,cleanTicket r (service r f g j),
    (capEq d x).mp k,cleanAir r ((airEq r).mp l),parkOk.1,parkOk.2⟩
theorem backward (d : Input p) (ok : domain d) (x : Plan p) (h : (model p).feasible d x) :
    (submitted p).feasible d x := by
  have r := fullRange h
  obtain ⟨_,_,a,b,c,e,f⟩ := h
  exact (decompose d x).mpr ⟨validFirst r a,validFlight r,validSequence r,validTiming r,
    validTicket r a,validDirect ok r a,validConnection ok r a,
    (capEq d x).mpr b,(airEq r).mpr c,(groundEq r).mpr ⟨e,f⟩⟩
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with observe := clean, accepts := domain}
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := clean, accepts := domain}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x h
    exact ⟨x,backward d ok x h,rfl,cost d x⟩
  · intro d ok x h
    exact ⟨clean d x,forward d x h,undo d x,(cost d x).symm⟩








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

private theorem accepted : (model point).accepts data :=
  ⟨by decide, fun _ _ _ => le_rfl, 0, 1, by decide, rfl⟩

private theorem parking (n : Plane point) (i : Node point) (t : Time point) :
    0 ≤ parked data plan n i t ∧ parked data plan n i t ≤ 1 := by
  change Fin 2 at i
  change Fin 3 at t
  fin_cases i <;> fin_cases t <;>
    norm_num [parked,plan,data,point,Slot,Fin.sum_univ_succ]

private theorem feasibleSample : (model point).feasible data plan := by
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


-- The extended machine input allows requestTime > horizon. That is outside
-- the draft's 0..H clock. It can make the relaxed unchosen service binding,
-- independently of any padding for positions beyond the horizon.
private def lateInput : Input point :=
  {data with requestTime := fun _ => 4,latest := fun _ => 5}
theorem outside : (model point).accepts lateInput ∧
    (model point).feasible lateInput plan ∧
    ∀ y : Plan point, clean lateInput y = clean lateInput plan →
      ¬ (submitted point).feasible lateInput y := by
  refine ⟨accepted,?_,?_⟩
  · obtain ⟨a,b,_,c,d,e,f⟩ := feasibleSample
    exact ⟨a,b,fun g z h => (by cases h),c,d,e,f⟩
  · intro y same h
    have tt := (decompose _ _).mp h
    have q := tt.2.2.2.2.2.1 0 0 0 (by decide)
    have a := congrArg (fun x : Plan point => x.arrival 0 0) same
    have b := congrArg (fun x : Plan point => x.flight 0 0) same
    have c := congrArg (fun x : Plan point => x.ticket 0) same
    change y.arrival 0 0 = 1 at a
    change y.flight 0 0 = some ⟨0,1,0⟩ at b
    change y.ticket 0 = none at c
    have bad := q.2.1
    norm_num [a,b,c,lateInput,data,point,Option.elim] at bad

private def changed : Plan point :=
  {plan with charge := fun _ m => if m.val = 2 then 1 else 0}

private theorem rejected : ¬ (model point).feasible data changed := by
  intro feasible
  have row := feasible.2.1 0 2
  norm_num [slotOk,previous,plan,changed,data,point] at row

-- Transfer conjunctions in any order. Lean checks the untouched rows by
-- definitional equality and only opens slot guards where that fails.
private theorem both {a b c d : Prop} (f : a → c) (g : b → d) : a ∧ b → c ∧ d :=
  fun h => ⟨f h.1, g h.2⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
    intro h
    have transfer := (h point).2 data accepted
    obtain ⟨y,hy,hp,_⟩ := (transfer _ _).mp ⟨plan, feasibleSample, rfl, rfl⟩
    change y = plan at hp
    subst y
    refine PlanGraph.candOnly (a := model point) (b := submitted point) data changed accepted ?_ ?_ (h point)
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

end
end AirSlots
#print axioms AirSlots.decompose
#print axioms AirSlots.cost
#print axioms AirSlots.pathEq
#print axioms AirSlots.buildRange
#print axioms AirSlots.reserve
#print axioms AirSlots.balance
#print axioms AirSlots.validSequence
#print axioms AirSlots.validTiming
#print axioms AirSlots.service
#print axioms AirSlots.validTicket
#print axioms AirSlots.validDirect
#print axioms AirSlots.validConnection
#print axioms AirSlots.capEq
#print axioms AirSlots.airEq
#print axioms AirSlots.groundEq
#print axioms AirSlots.undo
#print axioms AirSlots.cleanSlot
#print axioms AirSlots.forward
#print axioms AirSlots.backward
#print axioms AirSlots.operational
#print axioms AirSlots.outside
#print axioms AirSlots.separation
