import PlanGraph

/-!
Comparison of a typed submission that needs extra data with its reference.
The reference alone supplies the public domain and the optimization direction.
Extending the input type may expose more data.  Proving a positive result
requires coverage and agreement for every admitted choice, never a favourable
choice of that data.  A counterexample must inhabit both domains.
-/
namespace StrictExtension
open ModelJudge
set_option autoImplicit false
variable {I P V : Type} {g : Model I P V}

structure Family (g : Model I P V) where
  Data : I → Type
  legal : ∀ d, Data d → Prop
  sense : Sense
  pairs : ∀ d, Data d → P → V → Prop

def Agrees (f : Family g) (d : I) (a : f.Data d) : Prop :=
  f.sense = g.sense ∧ ∀ y v, f.pairs d a y v ↔ PlanGraph.Reachable g d y v

def Covers (f : Family g) : Prop :=
  ∀ d, g.accepts d → ∃ a, f.legal d a

def Strict (f : Family g) : Prop :=
  f.sense = g.sense ∧ Covers f ∧ ∀ d, g.accepts d → ∀ a, f.legal d a → Agrees f d a

theorem refOnly {f : Family g} {d : I} {a : f.Data d} {y : P} {v : V}
    (ok : g.accepts d) (ha : f.legal d a)
    (yes : PlanGraph.Reachable g d y v) (no : ¬ f.pairs d a y v) :
    ¬ Strict f :=
  fun h => no (((h.2.2 d ok a ha).2 y v).mpr yes)

theorem subOnly {f : Family g} {d : I} {a : f.Data d} {y : P} {v : V}
    (ok : g.accepts d) (ha : f.legal d a)
    (yes : f.pairs d a y v) (no : ¬ PlanGraph.Reachable g d y v) :
    ¬ Strict f :=
  fun h => no (((h.2.2 d ok a ha).2 y v).mp yes)

def unitFamily (g s : Model I P V) : Family g where
  Data := fun _ => Unit
  legal := fun _ _ => True
  sense := s.sense
  pairs := fun d _ => PlanGraph.Reachable s d

theorem unitIff (g s : Model I P V) :
    Strict (unitFamily g s) ↔ PlanGraph.Equivalent g s := by
  constructor
  · rintro ⟨he,_,h⟩
    exact ⟨he.symm,fun d ok y v => ((h d ok () trivial).2 y v).symm⟩
  · rintro ⟨he,h⟩
    exact ⟨he.symm,fun _ _ => ⟨(),trivial⟩,fun d ok _ _ =>
      ⟨he.symm,fun y v => (h d ok y v).symm⟩⟩

/-- A certified obstruction from a full feasible reference witness and
a necessary condition on *every* candidate lift of that very pair. -/
theorem excludeLifts {s : Model I P V} {d : I} {y : P} {v : V} {C : Prop}
    (ok : g.accepts d) (yes : PlanGraph.Reachable g d y v)
    (necessary : ∀ x : s.Raw d, s.feasible d x → s.observe d x = y → s.value d x = v → C)
    (inconsistent : ¬ C) : ¬ PlanGraph.Equivalent g s := by
  intro h
  obtain ⟨x,hf,ho,hv⟩ := (h.2 d ok y v).mp yes
  exact inconsistent (necessary x hf ho hv)

end StrictExtension
#print axioms StrictExtension.refOnly
#print axioms StrictExtension.subOnly
#print axioms StrictExtension.unitIff
#print axioms StrictExtension.excludeLifts
