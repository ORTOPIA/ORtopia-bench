namespace MineExpanded

structure Raw (p : Parameter) where
  plan : Plan p
  upperGap : Quality p
  lowerGap : Quality p
  upperDeviation : Quality p
  lowerDeviation : Quality p

def upperExpr {p : Parameter} (d : Input p) (x : Plan p) : Quality p := fun b l n q t =>
  arrivals d x b l n t (fun m j u => d.composition m j l q u) -
  d.upper b l n q t * arrivals d x b l n t (fun _ _ _ => 1)

def lowerExpr {p : Parameter} (d : Input p) (x : Plan p) : Quality p := fun b l n q t =>
  d.lower b l n q t * arrivals d x b l n t (fun _ _ _ => 1) -
  arrivals d x b l n t (fun m j u => d.composition m j l q u)

def lift {p : Parameter} (d : Input p) (x : Plan p) : Raw p :=
  ⟨x, upperExpr d x, lowerExpr d x, fun b l n q t => max 0 (upperExpr d x b l n q t),
    fun b l n q t => max 0 (lowerExpr d x b l n q t)⟩

def form {p : Parameter} (d : Input p) (y : Raw p) : Prop :=
  WholeReference.feasible d y.plan ∧
  (∀ b l n q t, y.upperGap b l n q t = upperExpr d y.plan b l n q t) ∧
  (∀ b l n q t, y.lowerGap b l n q t = lowerExpr d y.plan b l n q t) ∧
  (∀ b l n q t, y.upperDeviation b l n q t = max 0 (y.upperGap b l n q t)) ∧
  (∀ b l n q t, y.lowerDeviation b l n q t = max 0 (y.lowerGap b l n q t)) ∧
  (∀ b l n q t, 0 ≤ y.upperDeviation b l n q t) ∧
  (∀ b l n q t, 0 ≤ y.lowerDeviation b l n q t)

def expandedValue {p : Parameter} (d : Input p) (y : Raw p) : ℝ :=
  ∑ t, (d.qualityWeight * (∑ b, ∑ l, ∑ n, ∑ q,
    d.conversion * d.penalty q * (y.upperDeviation b l n q t + y.lowerDeviation b l n q t)) -
    d.scheduleWeight * ∑ m, ∑ j, WholeReference.bit (y.plan.select m j) * d.scheduleValue m j)

def expanded (p : Parameter) : Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := (WholeReference.model p).accepts
  feasible := form
  observe := fun _ y => y.plan
  value := expandedValue
  sense := .min

theorem bridge (p : Parameter) : Reformulation.Obligations (WholeReference.model p) (expanded p) := by
  refine ⟨rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro d _ x hx
    refine ⟨lift d x, ?_, rfl, rfl⟩
    exact ⟨hx, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => le_max_left _ _, fun _ _ _ _ _ => le_max_left _ _⟩
  · intro d _ y hy
    obtain ⟨base,gp,gm,dp,dm,_,_⟩ := hy
    refine ⟨y.plan, base, rfl, ?_⟩
    change WholeReference.objective d y.plan = expandedValue d y
    simp only [expandedValue,dp,dm,gp,gm,WholeReference.objective,WholeReference.penaltyCost,upperExpr,lowerExpr]

end MineExpanded
