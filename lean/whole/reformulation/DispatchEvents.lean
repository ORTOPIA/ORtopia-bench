/- The archive records the initial state as the first entry.
   An edge consumes exactly one pending event. No participant term is
   evaluated as Lean code. The library supplies dispatch, physical motion,
   and the relocation subproblem for the finite network. -/
namespace RecordedDispatch
open TransitReplay
variable {p : Parameter}
def event (d : Input p) (sign positive : Bool) (old after : World p) : Prop :=
  old.halt.isNone ∧ match nextEvent d old with
  | none => False
  | some (t, source) =>
    let current := moveTo d old t
    match source with
    | .car i => ∃ car, current.cars.get? i = some car ∧ after = physical d current car
    | .queued i => ∃ msg, current.queue.get? i = some msg ∧
        let remaining := current.queue.take i ++ current.queue.drop (i+1)
        let state := {current with queue := remaining}
        match msg.kind with
        | .enter request => relocate d positive (assignRequest d sign state request false) after
        | .exit request => relocate d positive (assignRequest d sign state request true) after
        | .walkFinish rider => after = {state with completions := state.completions ++ [(rider,t)]}

def trace (d : Input p) (sgn positive : Bool) (before : World p) : List (World p) → Prop
  | [] => before.halt.isSome ∨ nextEvent d before = none
  | x :: xs => trace d sgn positive x xs ∧ event d sgn positive before x

def valid (d : Input p) (x : Plan p) : Prop :=
  ∀ s b, ∃ rest, x s b = initial d :: rest ∧ trace d s b (initial d) rest

def output (x : Plan p) : Plan p := fun s b => (x s b).tail
end RecordedDispatch
