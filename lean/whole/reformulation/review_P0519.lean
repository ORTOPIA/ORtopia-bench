namespace ShipmentPaths
variable {p : GParam}
/-- Arbitrary nonnegative order stream; no target condition enters here. -/
abbrev Orders (p : GParam) := ℝ → p.Omega → Nat → {u : ℝ // 0 ≤ u}
def receive (d : GInput p) (orders : Orders p) (z : ℝ) (w : p.Omega) (n : Nat) :=
  if n < d.lead then (0:ℝ) else (orders z w (n-d.lead)).val
def inventory (d : GInput p) (orders : Orders p) (z : ℝ) (w : p.Omega) : Nat → ℝ
  | 0 => 0
  | n+1 => max (inventory d orders z w n - d.demand w n) 0 + receive d orders z w (n+1)

/-- A physical input realizes a delayed order stream and the resulting
    inventory. Neither a decision rule nor any support restriction is assumed. -/
structure Generated (d : GInput p) : Prop where
  paths : ∃ orders : Orders p, ∀ z, 0 ≤ z → ∀ w n,
    d.arrival z w n = receive d orders z w n ∧ d.stock z w n = inventory d orders z w n
  mono : ∀ e f, d.almostSure e → (∀ w, e w → f w) → d.almostSure f
  countable : ∀ e : Nat → p.Omega → Prop, (∀ n, d.almostSure (e n)) →
    d.almostSure (fun w => ∀ n, e n w)

theorem arrival_nonneg (d : GInput p) (o : Orders p) (z : ℝ) (w : p.Omega) (n : Nat) :
    0 ≤ receive d o z w n := by
  unfold receive
  split
  · exact le_rfl
  · exact (o _ _ _).property
theorem stock_nonneg (d : GInput p) (o : Orders p) (z : ℝ) (w : p.Omega) (n : Nat) :
    0 ≤ inventory d o z w n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact add_nonneg (le_max_right _ _) (arrival_nonneg _ _ _ _ _)

theorem prefixCost (d : GInput p) (hd : (gold p).accepts d) (f : Nat → ℝ) (n : Nat) :
    d.prefixSum n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simpa using (hd.2.2.2.2.2 f).1
  | succ n ih =>
    rw [(hd.2.2.2.2.2 f).2 n,ih,Fin.sum_univ_castSucc]
    <;> rfl

theorem cost (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,prefixCost d hd]
  <;> rfl

theorem pipeline (n t : Nat) : (n+1)+t = n+t.succ := by omega

theorem feas (d : GInput p) (L : Generated d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,submitted,pipeline]
  constructor
  · rintro ⟨h,E⟩
    obtain ⟨o,ho⟩ := L.paths
    have path := ho x.target h
    refine ⟨h,?_,?_,?_⟩
    · intro w
      refine ⟨(path w 0).2,?_⟩
      intro t
      rw [(path w _).1,receive,if_pos t.isLt]
    · intro w n
      rw [(path w _).2, (path w n).2, (path w _).1, (path w n).1]
      exact ⟨rfl,stock_nonneg _ _ _ _ _,arrival_nonneg _ _ _ _ _⟩
    · exact fun n => L.mono _ _ E (fun w hw => (hw.2 n).2.2.2.2)
  · rintro ⟨h,start,step,rec⟩
    refine ⟨h,L.mono _ _ (L.countable _ rec) ?_⟩
    intro w hw
    refine ⟨(start w).1,?_⟩
    intro n
    exact ⟨fun hn => (start w).2 ⟨n,hn⟩,(step w n).2.1,(step w n).2.2,(step w n).1,hw n⟩
end ShipmentPaths

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ ShipmentPaths.Generated d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (ShipmentPaths.feas d h.2 x).mp hx, rfl, (ShipmentPaths.cost d h.1 x).symm⟩
  · exact fun d h x hx => ⟨x, (ShipmentPaths.feas d h.2 x).mpr hx, rfl, (ShipmentPaths.cost d h.1 x)⟩
end
#print axioms effective
