namespace SoldOut
open WholeReference ProbabilityTheory MeasureTheory
open scoped ENNReal
noncomputable section
inductive Ledger | demand | fulfilled
variable {p : Parameter}
def quantity (mode : Ledger) (d : Input p) (x : Plan p) (c : p.Curve) (w : p.Omega) (t : ℝ) :=
  let n := d.poisson w (d.integral t (fun s => if x.post c w s = 0 then 0 else d.demand c (x.post c w s)))
  match mode with
  | .demand => n
  | .fulfilled => min n d.inventory

-- Use the same observed process for information, capacity and receipts.
def withLedger (mode : Ledger) (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { model p with
    feasible := fun d x =>
      (∀ c w, d.cadlag d.horizon (x.post c w) ∧
         ∀ t, 0 ≤ t ∧ t ≤ d.horizon →
          (d.low ≤ x.post c w t ∧ x.post c w t ≤ d.high) ∨ x.post c w t = 0) ∧
      (∀ c w k z t, (0 ≤ t ∧ t ≤ d.horizon) ∧
          (∀ u, 0 ≤ u ∧ u < t → quantity mode d x c w u = quantity mode d x k z u) →
          x.post c w t = x.post k z t) ∧
      (∀ c, d.almostSure fun w => quantity mode d x c w d.horizon ≤ d.inventory)
    value := fun d x => sSup (Set.range (fun c =>
      1 - d.expect (fun w => d.stieltjes d.horizon (x.post c w) (quantity mode d x c w)) / d.benchmark c)) }

theorem restore (p : Parameter) : withLedger .demand p = model p := rfl
theorem recovers (d : Input p) (x : Plan p)
    (h : ∀ c w t, quantity .demand d x c w t ≤ d.inventory) :
    (withLedger .fulfilled p).feasible d x = (model p).feasible d x ∧
    (withLedger .fulfilled p).value d x = (model p).value d x := by
  have eq : quantity .fulfilled d x = quantity .demand d x :=
    funext fun c => funext fun w => funext fun t => min_eq_left (h c w t)
  change (withLedger .fulfilled p).feasible d x = (withLedger .demand p).feasible d x ∧
    (withLedger .fulfilled p).value d x = (withLedger .demand p).value d x
  dsimp only [withLedger]
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem permits (d : Input p) (low : d.low ≤ 1) (high : 1 ≤ d.high)
    (cad : d.cadlag d.horizon (fun _ => 1))
    (truth : ∀ e, (∀ w, e w) → d.almostSure e) :
    (withLedger .fulfilled p).feasible d (constant p) := by
  exact ⟨fun _ _ => ⟨cad,fun _ _ => Or.inl ⟨low,high⟩⟩,
    fun _ _ _ _ _ _ => rfl,fun _ => truth _ (fun _ => min_le_right _ _)⟩
end
end SoldOut
#print axioms SoldOut.restore
#print axioms SoldOut.recovers
#print axioms SoldOut.permits
