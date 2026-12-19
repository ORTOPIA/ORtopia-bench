import Init
import Lean.Elab.Tactic.Omega

namespace ReformulationCheck

/- Integer weights sum to 32. In a layer with l legs left the success
probability is represented by its numerator over 32^l. The two actions have
the same denominator, so max and tight upper rows can be compared exactly. -/
structure Network (Station : Type) where
  layers : Nat
  deadline : Nat
  origin : Station
  next : Nat → Station → Bool → Station
  weight : Nat → Station → Bool → Fin 4 → Nat
  normalized : ∀ k j a, weight k j a 0 + weight k j a 1 +
    weight k j a 2 + weight k j a 3 = 32

abbrev Table (Station : Type) := Nat → Station → Nat → Nat

def actionNumerator {Station : Type} (g : Network Station) (V : Table Station)
    (k : Nat) (j : Station) (elapsed : Nat) (second : Bool) : Nat :=
  let term := fun (outcome : Fin 4) (minutes : Nat) =>
    g.weight k j second outcome * V (k+1) (g.next k j second) (elapsed + minutes)
  if second then term 0 4 + term 1 5 + term 2 6 + term 3 7
  else term 0 2 + term 1 3 + term 2 9 + term 3 10

def boundary {Station : Type} (g : Network Station) (V : Table Station) : Prop :=
  ∀ j e, V g.layers j e = if e ≤ g.deadline then 1 else 0

theorem tightRows (a b v : Nat) :
    v = max a b ↔ a ≤ v ∧ b ≤ v ∧ (v = a ∨ v = b) := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.max_eq_right h]; omega
  | inr h => rw [Nat.max_eq_left h]; omega

/-- Every Bellman table has a deterministic action attaining its two upper
rows, and every such certificate recovers the maximizing Bellman table. The
origin numerator is preserved; its common positive denominator is 32^layers. -/
theorem tableEquivalent {Station : Type} (g : Network Station) (V : Table Station) (v : Nat) :
    (boundary g V ∧ (∀ k, k < g.layers → ∀ j e, V k j e =
      max (actionNumerator g V k j e false) (actionNumerator g V k j e true)) ∧
      V 0 g.origin 0 = v) ↔
    ∃ policy : Nat → Station → Nat → Bool, boundary g V ∧
      (∀ k, k < g.layers → ∀ j e,
        actionNumerator g V k j e false ≤ V k j e ∧
        actionNumerator g V k j e true ≤ V k j e ∧
        V k j e = actionNumerator g V k j e (policy k j e)) ∧ V 0 g.origin 0 = v := by
  constructor
  · rintro ⟨hb, h, ho⟩
    refine ⟨fun k j e => decide (actionNumerator g V k j e false ≤ actionNumerator g V k j e true), hb, ?_, ho⟩
    intro k hk j e
    have ht := (tightRows _ _ _).mp (h k hk j e)
    refine ⟨ht.1, ht.2.1, ?_⟩
    by_cases hd : actionNumerator g V k j e false ≤ actionNumerator g V k j e true
    · simpa [hd, Nat.max_eq_right hd] using h k hk j e
    · have hd' := Nat.le_of_lt (Nat.lt_of_not_ge hd)
      simpa [hd, Nat.max_eq_left hd'] using h k hk j e
  · rintro ⟨p, hb, h, ho⟩
    refine ⟨hb, ?_, ho⟩
    intro k hk j e
    obtain ⟨hl, hr, hv⟩ := h k hk j e
    apply (tightRows _ _ _).mpr
    refine ⟨hl, hr, ?_⟩
    cases hchoice : p k j e with
    | false => exact Or.inl (by simpa [hchoice] using hv)
    | true => exact Or.inr (by simpa [hchoice] using hv)

abbrev Policy (Station : Type) := Nat → Station → Nat → Bool

def bellmanWithAction {Station : Type} (g : Network Station) (V : Table Station)
    (p : Policy Station) (v : Nat) : Prop :=
  boundary g V ∧ (∀ k, k < g.layers → ∀ j e,
    let best := max (actionNumerator g V k j e false) (actionNumerator g V k j e true)
    V k j e = best ∧ actionNumerator g V k j e (p k j e) = best) ∧ V 0 g.origin 0 = v

def tightWithAction {Station : Type} (g : Network Station) (V : Table Station)
    (p : Policy Station) (v : Nat) : Prop :=
  boundary g V ∧ (∀ k, k < g.layers → ∀ j e,
    actionNumerator g V k j e false ≤ V k j e ∧
    actionNumerator g V k j e true ≤ V k j e ∧
    V k j e = actionNumerator g V k j e (p k j e)) ∧ V 0 g.origin 0 = v

/-- Retaining the particular optimal action (also on ties) gives the same
joint feasible set of policies, value tables and origin numerators. -/
theorem equivalent {Station : Type} (g : Network Station) (V : Table Station)
    (p : Policy Station) (v : Nat) :
    bellmanWithAction g V p v ↔ tightWithAction g V p v := by
  constructor
  · rintro ⟨hb, h, ho⟩
    refine ⟨hb, ?_, ho⟩
    intro k hk j e
    obtain ⟨hv, ha⟩ := h k hk j e
    obtain ⟨hl,hr,_⟩ := (tightRows _ _ _).mp hv
    exact ⟨hl, hr, hv.trans ha.symm⟩
  · rintro ⟨hb, h, ho⟩
    have table := (tableEquivalent g V v).mpr ⟨p,hb,h,ho⟩
    refine ⟨hb, ?_, ho⟩
    intro k hk j e
    have hv := table.2.1 k hk j e
    exact ⟨hv, (h k hk j e).2.2.symm.trans hv⟩

end ReformulationCheck

