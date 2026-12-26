"""Lean reductions for the two directions of a route and its objective.
Inserted inside Priority after the definitions of the public coordinates.
"""

HELPERS = r"""
open scoped BigOperators

theorem physSum (d : Data) (j : Visit) :
    (∑ b : Stop, if b.val = j.val ∨ b.val + j.val = 19 then d.baseDwell b else 0) =
      d.baseDwell (phys j) := by
  have selectStop (b : Stop) :
      (b.val = j.val ∨ b.val + j.val = 19) ↔ b = phys j := by
    unfold phys
    split <;> simp only [Fin.ext_iff] <;> omega
  simp only [selectStop]
  simp

theorem travelSum (d : Data) (j : Fin 19) :
    (if j.castSucc.val = 9 then d.turnTime else
      ∑ r : Fin 9, if r.val = j.castSucc.val ∨ r.val + j.castSucc.val = 18 then d.road r else 0)
      = travel d j := by
  simp only [Fin.coe_castSucc, travel]
  by_cases h : j.val < 9
  · have selectOut (r : Fin 9) :
        (r.val = j.val ∨ r.val + j.val = 18) ↔ r = ⟨j.val,h⟩ := by simp only [Fin.ext_iff]; omega
    simp only [if_neg (show j.val ≠ 9 by omega), dif_pos h, selectOut]
    simp
  rw [dif_neg h]
  by_cases t : j.val = 9
  · rw [if_pos t, dif_pos t]
  · have selectBack (r : Fin 9) :
        (r.val = j.val ∨ r.val + j.val = 18) ↔ r = ⟨18-j.val,by omega⟩ := by simp only [Fin.ext_iff]; omega
    simp only [if_neg t, dif_neg t, selectBack]
    simp

theorem nextPair (P : Fin 20 → Fin 20 → Prop) :
    (∀ i k : Fin 20, k.val = i.val+1 → P i k) ↔ ∀ i : Fin 19, P i.castSucc i.succ := by
  constructor
  · exact fun h i => h _ _ rfl
  · intro h i k hsucc
    let t : Fin 19 := ⟨i.val,by omega⟩
    have hi : t.castSucc = i := Fin.ext rfl
    have hk : t.succ = k := Fin.ext hsucc.symm
    rw [← hi, ← hk]
    exact h t

theorem motion (d : Data) (x : Schedule) :
    (∀ (i : Trip) (j l : Visit), l.val = j.val + 1 → x.arrival i l = x.departure i j +
      (if j.val = 9 then d.turnTime else
        ∑ r : Fin 9, if r.val = j.val ∨ r.val + j.val = 18 then d.road r else 0)) ↔
    (∀ i (j : Fin 19), x.arrival i j.succ = x.departure i j.castSucc + travel d j) := by
  simp only [nextPair, travelSum]

theorem headway (x : Schedule) :
    (∀ (i k : Trip) (j : Visit), k.val = i.val + 1 → x.arrival k j - x.departure i j ≥ 6) ↔
    (∀ (i : Fin 19) j, 6 ≤ x.arrival i.succ j - x.departure i.castSucc j) := by
  constructor
  · exact fun h i j => h i.castSucc i.succ j rfl
  · intro h i k j
    exact (nextPair (fun a b => 6 ≤ x.arrival b j - x.departure a j)).mpr (fun t => h t j) i k

theorem bitReal (b : Bool) : (if b = true then (1 : ℝ) else 0) = (bit b : ℝ) := by
  cases b <;> simp [bit]

theorem bitSum (f : Trip → Bool) :
    (∑ k, if f k = true then (1 : ℝ) else 0) = ((∑ k, bit (f k) : ℕ) : ℝ) := by
  simp only [bitReal, Nat.cast_sum]

theorem bitSum₂ (f : Trip → Trip → Bool) :
    (∑ i, ∑ k, if f i k = true then (1 : ℝ) else 0) =
      ((∑ i, ∑ k, bit (f i k) : ℕ) : ℝ) := by
  simp only [bitReal, Nat.cast_sum]

theorem bitLimit (f : Trip → Bool) :
    (∑ k, if f k = true then (1 : ℝ) else 0) ≤ 1 ↔ (∑ k, bit (f k)) ≤ 1 := by
  rw [bitSum]
  exact_mod_cast Iff.rfl

theorem fleetBound (f : Trip → Trip → Bool) :
    (20:ℝ) - (∑ i, ∑ k, if f i k = true then (1 : ℝ) else 0) ≤ 8 ↔
    20 ≤ 8 + (∑ i, ∑ k, bit (f i k)) := by
  rw [bitSum₂, sub_le_iff_le_add]
  exact_mod_cast Iff.rfl

private theorem pickupCode (d : Data) (p : Rider) (j : Visit) :
    ((if (d.origin p).val < (d.destination p).val then (d.origin p).val
      else 19 - (d.origin p).val) = j.val) ↔ originVisit d p = j := by
  unfold originVisit directionVisit
  by_cases h : d.origin p < d.destination p
  · have hv : (d.origin p).val < (d.destination p).val := h
    simp only [if_pos h, if_pos hv, Fin.ext_iff]
  · have hv : ¬(d.origin p).val < (d.destination p).val := h
    simp only [if_neg h, if_neg hv, Fin.ext_iff]

private theorem reorderWait (f : Trip → Visit → Rider → ℝ) :
    (∑ i, ∑ j, ∑ p, f i j p) = ∑ p, ∑ i, ∑ j, f i j p := by
  rw [Finset.sum_comm (f := fun p i => ∑ j, f i j p)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

private theorem selectWait (a : Trip) (b : Visit) (f : Trip → Visit → ℝ) :
    (∑ i, ∑ j, if a = i ∧ b = j then f i j else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem waitSum (d : Data) (x : Schedule) :
    (∑ i : Trip, ∑ j : Visit, ∑ p : Rider, if x.boardsOn p = i ∧
       (if (d.origin p).val < (d.destination p).val then (d.origin p).val
        else 19 - (d.origin p).val) = j.val then x.departure i j - d.riderArrival p else 0) =
    ∑ p, (x.departure (x.boardsOn p) (originVisit d p) - d.riderArrival p) := by
  simp only [pickupCode]
  rw [reorderWait]
  apply Finset.sum_congr rfl
  intro p _
  exact selectWait (x.boardsOn p) (originVisit d p) (fun i j => x.departure i j - d.riderArrival p)

theorem nextTime (f : Trip → Trip → ℝ) :
    (∑ i : Trip, ∑ k : Trip, if k.val = i.val+1 then f i k else 0) =
      ∑ i : Fin 19, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have lastOff : (∑ k : Trip, if k.val = (Fin.last 19).val+1 then f (Fin.last 19) k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (show k.val ≠ 19+1 by omega)
  rw [lastOff, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i.succ]
  · exact if_pos rfl
  · intro k _ h
    exact if_neg (fun he => h (Fin.ext he))
  · simp

theorem cost (d : Data) (x : Schedule) :
    (gold ()).value d x =
    (∑ i : Trip, ∑ j : Visit, ∑ p : Rider, if x.boardsOn p = i ∧
       (if (d.origin p).val < (d.destination p).val then (d.origin p).val
        else 19 - (d.origin p).val) = j.val then x.departure i j - d.riderArrival p else 0) / 2820 +
    (3 * (∑ i : Trip, ∑ k : Trip, if k.val = i.val+1 then
      |x.departure k 0 - x.departure i 0 - 6| else 0)) / 1140 -
    (∑ i, ∑ k, if x.successor i k = true then (1:ℝ) else 0) / 95 := by
  rw [waitSum, nextTime]
  simp only [bitReal]
  change
    (1/2 : ℝ) * (∑ p, (x.departure (x.boardsOn p) (originVisit d p) - d.riderArrival p)) / 1410 +
    (3/10 : ℝ) * (∑ i : Fin 19, |x.departure i.succ 0 - x.departure i.castSucc 0 - 6|) / 114 -
    (1/5 : ℝ) * (∑ i, ∑ k, ((bit (x.successor i k) : Nat) : ℝ)) / 19 = _
  ring
"""
