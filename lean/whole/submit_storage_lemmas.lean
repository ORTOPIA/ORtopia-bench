namespace StorageScore
noncomputable def extend {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Nat) : α :=
  if h : i < n then f ⟨i,h⟩ else default
def data {n : Nat} (d : Input n) : P0062.Data ℝ :=
  ⟨n, extend d.revenue, extend d.fee, d.minP, d.maxP, d.minG, d.maxG, d.low, d.high,
    d.chargeFactor, d.generationFactor, d.target⟩
def plan {n : Nat} (x : Plan n) : P0062.Decision ℝ :=
  ⟨extend x.charge, extend x.generate, extend x.energy, extend x.chargeMode, extend x.generationMode⟩
theorem paperFeasible {n : Nat} (d : Input n) (x : Plan n) :
    (WholeReference.model n).feasible d x ↔ P0062.Reference (data d) (plan x) := Iff.rfl
theorem paperValue {n : Nat} (d : Input n) (x : Plan n) :
    (WholeReference.model n).value d x = P0062.reg (data d) (plan x) := rfl
theorem allPeriod (n : Nat) (f : Nat → Prop) :
    (∀ t, t < n → f t) ↔ ∀ t : Fin n, f t.val :=
  ⟨fun h t => h _ t.isLt, fun h t ht => h ⟨t,ht⟩⟩
theorem prefixFin (n : Nat) (f : Nat → ℝ) : P0062.ps f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [P0062.ps]
  | succ n ih =>
    rw [P0062.ps, ih, Fin.sum_univ_castSucc]
    rfl
theorem optRule (s : Option ℝ) (a : ℝ) :
    (∀ v, s = some v → a = v) ↔ (s.isSome = true → a = s.getD 0) := by
  cases s <;> simp
theorem extNow {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    extend f i.val = f i := by simp [extend, i.isLt]
theorem extPrevious {n : Nat} (f : Fin (n+1) → ℝ) (t : Fin n) :
    extend f t.val = f t.castSucc := by
  simp [extend, Nat.lt_succ_of_lt t.isLt]
  rfl
theorem extNext {n : Nat} (f : Fin (n+1) → ℝ) (t : Fin n) :
    extend f (t.val+1) = f t.succ := by simp [extend, Nat.succ_lt_succ t.isLt, Fin.succ]
theorem extStart {n : Nat} (f : Fin (n+1) → ℝ) : extend f 0 = f 0 := by simp [extend]
theorem firstTime {n : Nat} (f : Fin (n+1) → ℝ) :
    (∑ h : Fin (n+1), if (h.val : ℝ) = 0 then f h else 0) = f 0 := by
  have test (h : Fin (n+1)) : ((h.val : ℝ) = 0) ↔ h = 0 := by
    constructor
    · intro x; apply Fin.ext; exact Nat.cast_eq_zero.mp x
    · rintro rfl; simp
  simp only [test, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem before {n : Nat} (f : Fin (n+1) → ℝ) (t : Fin n) :
    (∑ h : Fin (n+1), if (h.val : ℝ) = (t.val : ℝ) then f h else 0) = f t.castSucc := by
  have test (h : Fin (n+1)) : ((h.val : ℝ) = (t.val : ℝ)) ↔ h = t.castSucc := by
    constructor
    · intro x; apply Fin.ext; exact Nat.cast_injective x
    · rintro rfl; rfl
  simp only [test, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem afterTime {n : Nat} (f : Fin (n+1) → ℝ) (t : Fin n) :
    (∑ h : Fin (n+1), if (h.val : ℝ) = (t.val : ℝ)+1 then f h else 0) = f t.succ := by
  have test (h : Fin (n+1)) : ((h.val : ℝ) = (t.val : ℝ)+1) ↔ h = t.succ := by
    constructor
    · intro x; apply Fin.ext; change h.val = t.val+1; exact_mod_cast x
    · rintro rfl; simp
  simp only [test, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end StorageScore
