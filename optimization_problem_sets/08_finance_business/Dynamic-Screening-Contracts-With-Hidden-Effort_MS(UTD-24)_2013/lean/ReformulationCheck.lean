import Init

namespace ReformulationCheck

/-- Each row of a menu records one actual wage/effort contract, inclusive of
its enforceability conditions under the Brownian output law. -/
structure Data (C S : Type) where
  goodContract : C → Prop
  badContract : C → Prop
  goodFrom : C → S
  badFrom : C → S
  trueGoodProfit : C → S
  trueBadProfit : C → S
  reserve : S
  pg : S
  pb : S

variable {C S : Type}

def eligibleOnly [LE S] (d : Data C S) (g : C) : Prop :=
  d.goodContract g ∧ d.reserve ≤ d.goodFrom g ∧ d.badFrom g ≤ d.reserve

def eligibleBoth [LE S] (d : Data C S) (g b : C) : Prop :=
  d.goodContract g ∧ d.badContract b ∧ d.reserve ≤ d.goodFrom g ∧ d.reserve ≤ d.badFrom b ∧
  d.badFrom g ≤ d.badFrom b ∧ d.goodFrom b ≤ d.goodFrom g

/-- A menu names the good-type offer and makes the bad-type offer optional.
The good-only payoff is conditional on hiring the good type; the two-contract
payoff is the prior-weighted sum. -/
def menuRows [LE S] (d : Data C S) (g : C) (b : Option C) : Prop :=
  d.goodContract g ∧
    match b with
    | none => d.badFrom g ≤ d.reserve ∧ d.reserve ≤ d.goodFrom g
    | some c => d.badContract c ∧ d.reserve ≤ d.goodFrom g ∧ d.goodFrom c ≤ d.goodFrom g ∧
        d.badFrom g ≤ d.badFrom c ∧ d.reserve ≤ d.badFrom c

def menuProfit [Add S] [Mul S] (d : Data C S) (g : C) (b : Option C) : S :=
  match b with
  | none => d.trueGoodProfit g
  | some c => d.pg * d.trueGoodProfit g + d.pb * d.trueBadProfit c

def sourceOutcomes [LE S] [Add S] [Mul S] (d : Data C S)
    (g : C) (offer : Option C) (z : S) : Prop :=
  (menuRows d g offer ∧ menuProfit d g offer = z)

def rebuiltOutcomes [LE S] [Add S] [Mul S] (d : Data C S)
    (g : C) (offer : Option C) (z : S) : Prop :=
  ((offer = none ∧ eligibleOnly d g ∧ d.trueGoodProfit g = z) ∨
     ∃ b, offer = some b ∧ eligibleBoth d g b ∧
       d.pg * d.trueGoodProfit g + d.pb * d.trueBadProfit b = z)

/-- For every offered good contract, optional bad contract and reported
profit, the unified menu model and the two separate regime models have the
same attainable outcomes, including the weak participation boundaries. -/
theorem equivalent [LE S] [Add S] [Mul S] (d : Data C S)
    (g : C) (offer : Option C) (z : S) :
    sourceOutcomes d g offer z ↔ rebuiltOutcomes d g offer z := by
  unfold sourceOutcomes rebuiltOutcomes
  cases offer with
  | none =>
    simp [menuRows, menuProfit, eligibleOnly, and_assoc, and_comm, and_left_comm]
  | some b =>
    simp [menuRows, menuProfit, eligibleBoth, and_assoc, and_comm, and_left_comm]

end ReformulationCheck
