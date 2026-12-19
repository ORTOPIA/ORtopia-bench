import Init

namespace RowCheck
set_option autoImplicit false

variable {X : Type}

/-- The public coordinates and the scope predicate are fixed for this row. -/
def Equivalent (domain standard candidate : X → Prop) : Prop :=
  ∀ x, domain x → (standard x ↔ candidate x)

structure Difference (domain standard candidate : X → Prop) where
  point : X
  legal : domain point
  mismatch : ¬ (standard point ↔ candidate point)

theorem Difference.refutes {d s c : X → Prop} (w : Difference d s c) :
    ¬ Equivalent d s c :=
  fun h => w.mismatch (h w.point w.legal)

inductive Verdict (domain standard candidate : X → Prop) where
  | equivalent (proof : Equivalent domain standard candidate)
  | different (witness : Difference domain standard candidate)
  | unknown

inductive Outcome (X : Type) where
  | equivalent
  | different (point : X)
  | unknown

def Verdict.outcome {d s c : X → Prop} : Verdict d s c → Outcome X
  | .equivalent _ => .equivalent
  | .different w => .different w.point
  | .unknown => .unknown

def Verdict.report {d s c : X → Prop} [Repr X] : Verdict d s c → String
  | .equivalent _ => "row-equivalent"
  | .different w => "row-different " ++ reprStr w.point
  | .unknown => "unknown"

end RowCheck
