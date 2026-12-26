import WholeReference
open FleetContinuationScopes
open scoped BigOperators
open Classical
noncomputable section
variable {p : Parameter}
def candidatePhysical (s : State p) (b : Demand p) (x : Decision p) : Prop :=
  (∀ i, (∑ j, ∑ l, x.send i j l) = s i) ∧
  (∀ j, x.nextState j = ∑ i, ∑ l, x.send i j l) ∧
  (∀ i j l, x.send i j (some l) ≤ b i j l) ∧
  (∀ j, x.nextState j = ∑ q, if x.segment j q then 1 else 0)
def candidateScore (d : Input p) (t : Nat) (x : Decision p) : WithTop ℝ :=
  if ∃ l, d.allowed l = false ∧ ∃ i j, x.send i j (some l) ≠ 0 then ⊤
  else ↑((∑ i, ∑ j, ∑ l, d.cost t i j l * (x.send i j l : ℝ)) +
    ∑ j, ∑ q, d.slope (t+1) j q * if x.segment j q then (1:ℝ) else 0)
def bestDispatch (d : Input p) (t : Nat) (s : State p) (v : Demand p) (x : Decision p) : Prop :=
  candidatePhysical s v x ∧
  ∀ y, candidatePhysical s v y → candidateScore d t x ≤ candidateScore d t y
def follows (d : Input p) (π : Rule p) : Nat → Nat → State p → Prop
  | 0, _, _ => True
  | n+1, t, s => ∀ v, 0 < d.mass t s v →
    bestDispatch d t s v (π.act t s v) ∧ follows d π n (t+1) (π.act t s v).nextState
def costToGo (d : Input p) (π : Rule p) : Nat → Nat → State p → ℝ
  | 0, _, _ => 0
  | n+1, t, s => ∑' v : Demand p, d.mass t s v *
    ((∑ i, ∑ j, ∑ l, d.cost t i j l * ((π.act t s v).send i j l : ℝ)) +
      costToGo d π n (t+1) (π.act t s v).nextState)
def submitted (p : Parameter) : ModelJudge.Model (WholeReference.Input p)
    (WholeReference.Plan p) (WholeReference.Value p) where
  Raw := fun d => match d with
    | .inl _ => Decision p
    | .inr _ => Rule p
  accepts := fun _ => True
  feasible := fun d => match d with
    | .inl z => candidatePhysical z.state z.demand
    | .inr z => fun π => follows z π p.periods 0 z.initial
  observe := fun d => match d with
    | .inl _ => fun x => .inl x
    | .inr _ => fun π => .inr (fun t s v => (π.act t s v).send)
  value := fun d => match d with
    | .inl z => candidateScore z.data z.period
    | .inr z => fun π => ↑(costToGo z π p.periods 0 z.initial)
  sense := .min
end
