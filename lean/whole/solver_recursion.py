"""Prove that two function-valued Nat folds differ only by argument order.

The source is constant. Detection only selects proof search, never a verdict.
"""

IMPORTS = ()


def applicable(reference, compiled):
    return "Nat.rec" in reference and "Nat.rec" in compiled.get("value", "")


def source(reference, compiled):
    # Mathlib flags the fallback branch whenever the first attempt succeeds.
    # Lean core does not register this linter.
    option = ("set_option linter.unreachableTactic false in\n"
              if "import Mathlib" in reference else "")
    return """private theorem ortopia_rec_swap {A B C : Type}
    {z : A → B → C} {w : B → A → C}
    {step : Nat → (A → B → C) → A → B → C}
    {step' : Nat → (B → A → C) → B → A → C}
    (base : ∀ a b, z a b = w b a)
    (next : ∀ n f a b, step n f a b = step' n (fun y x => f x y) b a)
    (n : Nat) (a : A) (b : B) :
    Nat.rec (motive := fun _ => A → B → C) z step n a b =
      Nat.rec (motive := fun _ => B → A → C) w step' n b a := by
  induction n generalizing a b with
  | zero => exact base a b
  | succ n ih =>
    have flip : (fun y x => Nat.rec (motive := fun _ => A → B → C) z step n x y) =
        Nat.rec (motive := fun _ => B → A → C) w step' n :=
      funext fun y => funext fun x => ih x y
    exact (next n (Nat.rec (motive := fun _ => A → B → C) z step n) a b).trans
      (congrArg (fun g => step' n g b a) flip)

""" + option + """def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 150000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, hx, rfl, ?_⟩
      dsimp only [gold, submitted, WholeReference.model]
      repeat
        first
        | apply ortopia_rec_swap <;> intros <;> rfl
        | apply congrArg
        | funext y
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
