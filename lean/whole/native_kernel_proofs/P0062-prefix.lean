
structure NativePlan (p : Nat) where
  charge : Fin p → ℝ
  generate : Fin p → ℝ
  chargeMode : Fin p → ℝ
  generationMode : Fin p → ℝ
  initial : ℝ
  endEnergy : Fin p → ℝ

def toRaw {p} (x : Plan p) : NativePlan p :=
  ⟨x.charge,x.generate,fun t => Audit.bit (x.chargeMode t),
    fun t => Audit.bit (x.generationMode t), x.energy 0, fun t => x.energy t.succ⟩
def toBusiness {p} (y : NativePlan p) : Plan p :=
  ⟨y.charge,y.generate,Fin.cases y.initial y.endEnergy,
    fun t => decide (y.chargeMode t = 1),fun t => decide (y.generationMode t = 1)⟩

theorem bitDomain (v : Bool) : (Audit.bit v : ℝ) = 0 ∨ (Audit.bit v : ℝ) = 1 := by
  cases v <;> simp [Audit.bit]
theorem bitAsBool (v : Bool) : decide ((Audit.bit v : ℝ) = 1) = v := by
  cases v <;> norm_num [Audit.bit]
theorem bitReadback (v : ℝ) (h : v = 0 ∨ v = 1) : Audit.bit (decide (v=1)) = v := by
  rcases h with rfl | rfl <;> norm_num [Audit.bit]

theorem joinEnergy {p} (f : Fin (p+1) → ℝ) : Fin.cases (f 0) (fun t => f t.succ) = f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem roundTrip {p} (x : Plan p) : toBusiness (toRaw x) = x := by
  cases x
  simp [toBusiness,toRaw,bitAsBool,joinEnergy]

theorem predecessor {p : Nat} (f : Fin (p+1) → ℝ) (t : Fin p) :
    (if ∃ j : Fin p, (j.val : ℝ)+1 = (t.val : ℝ)
     then ∑ j : Fin p, if (j.val : ℝ)+1 = (t.val : ℝ) then f j.succ else 0
     else f 0) = f t.castSucc := by
  by_cases h : t.val = 0
  · have never (j : Fin p) : ¬ (j.val : ℝ)+1 = (t.val : ℝ) := by
      rw [h]; exact_mod_cast (Nat.succ_ne_zero j.val)
    have zeroIdx : t.castSucc = 0 := Fin.ext h
    simp [never,zeroIdx]
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    let k : Fin p := ⟨m,by omega⟩
    have choice (j : Fin p) : ((j.val : ℝ)+1 = (t.val : ℝ)) ↔ j=k := by
      rw [hm,Nat.cast_succ]
      constructor
      · intro hj; apply Fin.ext; exact Nat.cast_injective (add_right_cancel hj : (j.val : ℝ)=(m : ℝ))
      · rintro rfl; rfl
    have hk : k.succ = t.castSucc := Fin.ext hm.symm
    simp only [choice,exists_eq,if_true,Finset.sum_ite_eq',Finset.mem_univ,hk]
