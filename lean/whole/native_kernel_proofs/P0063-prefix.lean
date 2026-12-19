
structure NativePlan (p : Parameter) where
  assign : Fin p.nodes → Fin p.hubs → ℝ
  service : Fin p.hubs → Fin p.hubs → Fin p.services → ℝ
  flow : Fin p.nodes → Fin p.hubs → Fin p.hubs → Fin p.services → ℝ

def toRaw {p : Parameter} (x : Plan p) : NativePlan p :=
  ⟨fun i k => Audit.bit (x.assignment i k), fun k l t => Audit.bit (x.service k l t), x.flow⟩
def toBusiness {p : Parameter} (y : NativePlan p) : Plan p :=
  ⟨fun i k => decide (y.assign i k = 1), fun k l t => decide (y.service k l t = 1), y.flow⟩

theorem bitDomain (v : Bool) : (Audit.bit v : ℝ) = 0 ∨ (Audit.bit v : ℝ) = 1 := by
  cases v <;> simp [Audit.bit]

theorem bitAsBool (v : Bool) : decide ((Audit.bit v : ℝ) = 1) = v := by
  cases v <;> norm_num [Audit.bit]

theorem businessRoundtrip {p : Parameter} (x : Plan p) : toBusiness (toRaw x) = x := by
  cases x
  simp [toRaw,toBusiness,bitAsBool]

theorem hubLabels {n : Nat} (a b : Fin n) :
    ((a.val : ℝ) = (b.val : ℝ)) ↔ a = b := by
  rw [Nat.cast_inj,Fin.val_inj]

theorem bitReadback (v : ℝ) (h : v = 0 ∨ v = 1) : Audit.bit (decide (v=1)) = v := by
  rcases h with rfl | rfl <;> norm_num [Audit.bit]

theorem finiteTotal (n : Nat) (f : Fin n → ℝ) : Audit.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit.total]
  | succ n ih => rw [Audit.total, ih, Fin.sum_univ_castSucc]

def realSumLaws : Audit.SumLaws ℝ := ⟨zero_add, add_zero, add_assoc, add_comm⟩
