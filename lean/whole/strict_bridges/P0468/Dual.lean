import Base
open scoped BigOperators Classical
open LearningQueues
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
namespace Exact468

lemma cardSingle (q : C → Prop) [DecidablePred q] :
    (Finset.univ.filter q).card =
      (if q 0 then 1 else 0) + (if q 1 then 1 else 0) := by
  simpa only [C,Fin.sum_univ_two,Nat.cast_id] using
    (Finset.sum_boole (α:=ℕ) q Finset.univ).symm

lemma cardPair (q : C × C → Prop) [DecidablePred q] :
    (Finset.univ.filter q).card =
      ((if q (0,0) then 1 else 0) + (if q (0,1) then 1 else 0)) +
      ((if q (1,0) then 1 else 0) + (if q (1,1) then 1 else 0)) := by
  simpa only [C,Fintype.sum_prod_type,Fin.sum_univ_two,Nat.cast_id] using
    (Finset.sum_boole (α:=ℕ) q Finset.univ).symm

lemma cardTwo (a b : Prop) [Decidable a] [Decidable b] (h : a ∨ b) :
    ((if a then 1 else 0) + (if b then 1 else 0) : ℕ) =
    1 + (if a ∧ b then 1 else 0) := by
  by_cases ha : a
  · by_cases hb : b <;> simp [ha,hb]
  · simp [ha,h.resolve_left ha]

theorem dual : dualOK d := by
  change ∀ u v : C → ℝ, (∀ j, 0 ≤ v j) → (∀ i j, q468_theta i j ≤ u i + v j) →
    (∀ u' v' : C → ℝ, (∀ i j, u i+v j=q468_theta i j → u' i+v' j=q468_theta i j) →
      (∀ j, v j=0 → v' j=0) → u'=u ∧ v'=v) →
    (Finset.univ.filter (fun ij : C × C => u ij.1+v ij.2=q468_theta ij.1 ij.2)).card+
      (Finset.univ.filter (fun j : C => v j=0)).card=2*2
  intro u v _hv _hge hu
  let A (i j : C) := u i + v j = q468_theta i j
  let B (i : C) := A i 0 ∧ A i 1
  have row (i : C) : A i 0 ∨ A i 1 := by
    by_contra hn
    have he := (hu (fun k => if k = i then u k + 1 else u k) v (by
      intro k j hj
      by_cases h : k = i
      · subst k
        exfalso
        fin_cases j
        · exact hn (Or.inl hj)
        · exact hn (Or.inr hj)
      · simpa only [if_neg h] using hj) (fun _ e => e)).1
    have hh := congrFun he i
    simp at hh
  have zero : v 0 = 0 ∨ v 1 = 0 := by
    by_contra hn
    have he := (hu (fun k => u k + 1) (fun k => v k - 1) (by
      intro i j hj
      change u i+1+(v j-1) = _
      linarith) (by
      intro j hj
      exfalso
      fin_cases j
      · exact hn (Or.inl hj)
      · exact hn (Or.inr hj))).1
    have hh := congrFun he 0
    linarith
  have clash : ¬ (B 0 ∧ B 1) := by
    intro h
    norm_num [B,A,q468_theta] at h
    linarith
  have both0 : v 0 = 0 ∧ v 1 = 0 → ¬ (B 0 ∨ B 1) := by
    rintro h (h'|h') <;> norm_num [B,A,q468_theta] at h' <;> linarith
  have need : ¬ (v 0 = 0 ∧ v 1 = 0) → B 0 ∨ B 1 := by
    intro hn
    by_contra h
    have single (i : C) : ¬ B i := by
      fin_cases i
      · exact fun he => h (Or.inl he)
      · exact fun he => h (Or.inr he)
    have he := (hu (fun i => if A i 0 then u i+v 0 else u i+v 1)
      (fun _ => 0) (by
        intro i j hj
        fin_cases j
        · change A i 0 at hj
          simpa only [if_pos hj,add_zero] using (show u i+v 0 = q468_theta i (0:C) from hj)
        · have hh : ¬ A i 0 := fun hk => single i ⟨hk,hj⟩
          simpa only [if_neg hh,add_zero] using hj) (by intros; rfl)).2
    exact hn ⟨(congrFun he 0).symm,(congrFun he 1).symm⟩
  rw [cardPair,cardSingle]
  change ((if A 0 0 then 1 else 0) + (if A 0 1 then 1 else 0)) +
    ((if A 1 0 then 1 else 0) + (if A 1 1 then 1 else 0)) +
    ((if v 0 = 0 then 1 else 0) + (if v 1 = 0 then 1 else 0)) = 2*2
  rw [cardTwo _ _ (row 0),cardTwo _ _ (row 1),cardTwo _ _ zero]
  by_cases h : v 0 = 0 ∧ v 1 = 0
  · have nh := both0 h
    rw [if_pos h,if_neg (show ¬B 0 from fun h0 => nh (Or.inl h0)),
         if_neg (show ¬B 1 from fun h0 => nh (Or.inr h0))]
  · rw [if_neg h]
    rcases need h with g|g
    · rw [if_pos g, if_neg (show ¬B 1 from fun h1 => clash ⟨g,h1⟩)]
    · rw [if_neg (show ¬B 0 from fun h0 => clash ⟨h0,g⟩), if_pos g]
end Exact468
#print axioms Exact468.dual
