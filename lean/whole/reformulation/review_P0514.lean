namespace CensoredSales
variable {p : GParam}
abbrev Order (p : GParam) := p.Hist → Fin p.nStore → ℝ

/-- The observed history is generated for every demand path. This kernel
    has no sign or capacity checks and accepts arbitrary real shipments. -/
def trace (d : GInput p) (s : Order p) (w : p.Omega) : Nat → p.Hist
  | 0 => d.initial
  | n+1 =>
    if h : n < p.nPeriod then
      let u := trace d s w n
      d.advance u (s u) (fun i => min (d.opening u i + s u i) (d.demand w ⟨n,h⟩ i))
    else d.initial

structure Generated (d : GInput p) : Prop where
  histories : ∀ s w n, n ≤ p.nPeriod → d.history s w n = trace d s w n
  balance : ∀ u a sold i,
    d.opening (d.advance u a sold) i = d.opening u i + a i - sold i
  mono : ∀ s e f, d.almostSure s e → (∀ w, e w → f w) → d.almostSure s f

theorem start (d : GInput p) (L : Generated d) (s : Order p) (w : p.Omega) :
    d.history s w 0 = d.initial := L.histories s w 0 (Nat.zero_le _)

theorem step (d : GInput p) (L : Generated d) (s : Order p) (w : p.Omega)
    (t : Fin p.nPeriod) :
    d.history s w (t.val + 1) = d.advance (d.history s w t.val) (s (d.history s w t.val))
      (fun i => min (d.opening (d.history s w t.val) i + s (d.history s w t.val) i)
        (d.demand w t i)) := by
  rw [L.histories _ _ _ t.isLt, L.histories _ _ _ (Nat.le_of_lt t.isLt)]
  simp only [trace, dif_pos t.isLt]

theorem sold (d : GInput p) (L : Generated d) (s : Order p) (w : p.Omega)
    (t : Fin p.nPeriod) (i : Fin p.nStore) :
    d.opening (d.history s w (t.val + 1)) i =
      max (d.opening (d.history s w t.val) i + s (d.history s w t.val) i - d.demand w t i) 0 := by
  rw [step d L s w t, L.balance]
  generalize d.opening (d.history s w t.val) i + s (d.history s w t.val) i = a
  rcases le_total a (d.demand w t i) with h|h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem feas (d : GInput p) (L : Generated d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted]
  constructor
  · intro h
    refine ⟨start d L x.ship, step d L x.ship, sold d L x.ship, L.mono _ _ _ h ?_⟩
    exact fun w hw => ⟨fun t i => (((hw.2.2 t).2 i).1), hw.2.1⟩
  · rintro ⟨init, update, sales, cap⟩
    refine L.mono _ _ _ cap ?_
    exact fun w hw => ⟨init w,hw.2,fun t => ⟨update w t,fun i => ⟨hw.1 t i,sales w t i⟩⟩⟩
theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold, WholeReference.model, submitted]
  exact add_comm _ _
end CensoredSales

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ CensoredSales.Generated d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (CensoredSales.feas d h.2 x).mp hx, rfl, (CensoredSales.cost d x).symm⟩
  · exact fun d h x hx => ⟨x, (CensoredSales.feas d h.2 x).mpr hx, rfl, (CensoredSales.cost d x)⟩
end
#print axioms effective
