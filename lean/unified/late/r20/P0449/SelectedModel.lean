import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin

namespace FleetContinuationScopes
open scoped BigOperators Classical
noncomputable section
/- Full fixed-approximation policy (10)–(18). The first convention supplies
terminal slopes as extra data. The second explicitly sets them to zero.
The zero boundary for cumulative realized cost (5) holds under both. -/
inductive Terminal | supplied | zero
structure Parameter where
  periods : Nat
  locations : Nat
  loadedModes : Nat
  fleet : Nat
abbrev I (p : Parameter) := Fin p.locations
abbrev L (p : Parameter) := Fin p.loadedModes
abbrev Mode (p : Parameter) := Option (L p)
abbrev Q (p : Parameter) := Fin p.fleet
abbrev State (p : Parameter) := I p → Nat
abbrev Demand (p : Parameter) := I p → I p → L p → Nat
structure Input (p : Parameter) where
  initial : State p
  allowed : L p → Bool
  cost : Nat → I p → I p → Mode p → ℝ
  slope : Nat → I p → Q p → ℝ
  mass : Nat → State p → Demand p → ℝ
structure Decision (p : Parameter) where
  send : I p → I p → Mode p → Nat
  nextState : State p
  segment : I p → Q p → Bool

private def moves {p : Parameter} (_d : Input p) (s : State p) (v : Demand p) (x : Decision p) : Prop :=
  (∀ i, (∑ j, ∑ l, x.send i j l)=s i) ∧
  (∀ j, (∑ i, ∑ l, x.send i j l)=x.nextState j ∧
         x.nextState j = ∑ q, if x.segment j q then 1 else 0) ∧
  ∀ i j l, x.send i j (some l) ≤ v i j l
private def immediate {p : Parameter} (d : Input p) (t : Nat) (x : Decision p) : ℝ :=
  ∑ i, ∑ j, ∑ l, d.cost t i j l*(x.send i j l : ℝ)
private def coefficient {p : Parameter} (terminal : Terminal) (d : Input p) (t : Nat) (j : I p) (q : Q p) : ℝ :=
  match terminal with
  | .supplied => d.slope (t+1) j q
  | .zero => if t+1=p.periods then 0 else d.slope (t+1) j q
-- Under the explicit 0·∞=0 convention, a positive incompatible movement
-- costs +∞. It remains physically feasible. Empty repositioning always
-- supplies a finite alternative. Hence the realized cost of an optimal
-- dispatch equals its real sum of compatible movement costs.
private def score {p : Parameter} (terminal : Terminal) (d : Input p) (t : Nat) (x : Decision p) : WithTop ℝ :=
  if ∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l) then ⊤ else
    ((immediate d t x + ∑ j, ∑ q, if x.segment j q then coefficient terminal d t j q else 0 : ℝ) : WithTop ℝ)
private def best {p : Parameter} (terminal : Terminal) (d : Input p) (t : Nat)
    (s : State p) (v : Demand p) (x : Decision p) : Prop :=
  moves d s v x ∧ ∀ y, moves d s v y → score terminal d t x ≤ score terminal d t y
theorem positiveIncompatibleDispatchCostsInfinity {p : Parameter} (terminal : Terminal)
    (d : Input p) (t : Nat) (x : Decision p)
    (h : ∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l)) :
    score terminal d t x = ⊤ := by simp [score,h]
theorem noIncompatibleDispatchHasFiniteCost {p : Parameter} (terminal : Terminal)
    (d : Input p) (t : Nat) (x : Decision p)
    (h : ¬∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l)) :
    score terminal d t x < ⊤ := by
  unfold score
  rw [if_neg h]
  exact WithTop.coe_lt_top _
private def baseData {p : Parameter} (terminal : Terminal) (d : Input p) : Prop :=
  0 < p.periods ∧ 0 < p.locations ∧ (∑ i, d.initial i)=p.fleet ∧
  (∀ t, t<p.periods → ∀ j, Monotone (coefficient terminal d t j)) ∧
  ∀ t, t<p.periods → ∀ s : State p, (∑ i, s i)=p.fleet →
    (∀ v, 0≤d.mass t s v) ∧ Summable (d.mass t s) ∧ (∑' v, d.mass t s v)=1 ∧
    ∀ v, 0<d.mass t s v → ∀ x y, best terminal d t s v x → best terminal d t s v y →
      x.send=y.send

structure StageInput (p : Parameter) where
  data : Input p
  period : Nat
  state : State p
  demand : Demand p
-- Stage authorization and the actual cost of every feasible choice (11).
def stageModel (terminal : Terminal) (p : Parameter) :
    ModelJudge.Model (StageInput p) (Decision p) (WithTop ℝ) where
  Raw := fun _ => Decision p
  accepts := fun d => baseData terminal d.data ∧ d.period<p.periods ∧
    (∑ i, d.state i)=p.fleet ∧ 0<d.data.mass d.period d.state d.demand
  feasible := fun d x => moves d.data d.state d.demand x
  observe := fun _ x => x
  value := fun d x => score terminal d.data d.period x
  sense := .min

structure Rule (p : Parameter) where
  act : Nat → State p → Demand p → Decision p
private def consistency {p : Parameter} (terminal : Terminal) (d : Input p) (a : Rule p) :
    Nat → Nat → State p → Prop
  | 0, _, _ => True
  | n+1, t, s => ∀ v, 0<d.mass t s v →
      let x := a.act t s v
      best terminal d t s v x ∧ consistency terminal d a n (t+1) x.nextState
private def realizedCost {p : Parameter} (d : Input p) (a : Rule p) :
    Nat → Nat → State p → ℝ
  | 0, _, _ => 0
  | n+1, t, s => ∑' v : Demand p,
      let x := a.act t s v
      d.mass t s v*(immediate d t x + realizedCost d a n (t+1) x.nextState)

-- The approximation is fixed. Only the physical cost enters the reported
-- policy performance; the continuation coefficient is used to select its
-- actions, not again as a realized cost.
def model (terminal : Terminal) (p : Parameter) :
    ModelJudge.Model (Input p) (Nat → State p → Demand p → I p → I p → Mode p → Nat) ℝ where
  Raw := fun _ => Rule p
  accepts := baseData terminal
  feasible := fun d a => consistency terminal d a p.periods 0 d.initial
  observe := fun _ a t s v => (a.act t s v).send
  value := fun d a => realizedCost d a p.periods 0 d.initial
  sense := .min
end
end FleetContinuationScopes
