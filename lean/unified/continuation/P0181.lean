import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option autoImplicit false

open scoped BigOperators

namespace SurgeryGraph
open WholeReference

noncomputable section

section
open Classical
attribute [local instance] Classical.propDecidable

private def bnum (b : Bool) : ℝ :=
  if b = true then 1 else 0

private def pick {m : Nat} (a b : Fin m) : ℝ :=
  if a = b then 1 else 0

end

private theorem bnum_eq (b : Bool) : bnum b = bit b := by
  cases b <;> simp [bnum, bit]

private theorem bnum_binary (b : Bool) :
    bnum b = 0 ∨ bnum b = 1 := by
  cases b <;> simp [bnum]

private theorem bnum_zero (b : Bool) :
    bnum b = 0 ↔ b = false := by
  cases b <;> simp [bnum]

private theorem bnum_one (b : Bool) :
    bnum b = 1 ↔ b = true := by
  cases b <;> simp [bnum]

private theorem bnum_le (b c : Bool) :
    bnum b ≤ bnum c ↔ (b = true → c = true) := by
  cases b <;> cases c <;> norm_num [bnum]

private theorem bnum_asym (b c : Bool) :
    bnum b + bnum c ≤ 1 ↔ (b = true → c = false) := by
  cases b <;> cases c <;> norm_num [bnum]

private theorem pick_binary {m : Nat} (a b : Fin m) :
    pick a b = 0 ∨ pick a b = 1 := by
  by_cases h : a = b <;> simp [pick, h]

private theorem pick_one {m : Nat} (a b : Fin m) :
    pick a b = 1 ↔ a = b := by
  by_cases h : a = b <;> simp [pick, h]

private theorem pick_compl {m : Nat} (a b : Fin m) :
    1 - pick a b = (if a = b then (0 : ℝ) else 1) := by
  by_cases h : a = b <;> simp [pick, h]

private theorem pick_sum {m : Nat} (a : Fin m) :
    (∑ b : Fin m, pick a b) = 1 := by
  rw [Finset.sum_eq_single a]
  · exact (pick_one a a).mpr rfl
  · intro b hb hba
    simp [pick, Ne.symm hba]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private theorem pick_le {m : Nat} (a b : Fin m) (c : Bool) :
    pick a b ≤ bnum c ↔ (a = b → c = true) := by
  by_cases h : a = b <;> cases c <;> norm_num [pick, bnum, h]

private theorem pick_available {m : Nat} (a b : Fin m) (c e : Bool) :
    pick a b ≤ bnum c + bnum e ↔
      (a = b → c = true ∨ e = true) := by
  by_cases h : a = b <;> cases c <;> cases e <;>
    norm_num [pick, bnum, h]

-- A resource flag records global precedence exactly when both operations use it.
private def resourceFlag {n m : Nat}
    (f : Fin n → Fin m) (u : Fin n → Fin n → Bool)
    (i j : Fin n) (a : Fin m) : Bool :=
  if f i = a ∧ f j = a then u i j else false

private theorem flag_diag {n m : Nat}
    (f : Fin n → Fin m) (u : Fin n → Fin n → Bool)
    (i : Fin n) (a : Fin m) (h : u i i = false) :
    bnum (resourceFlag f u i i a) = 0 := by
  simp [resourceFlag, h, bnum]

private theorem flag_le {n m : Nat}
    (f : Fin n → Fin m) (u : Fin n → Fin n → Bool)
    (i j : Fin n) (a : Fin m) :
    bnum (resourceFlag f u i j a) ≤ bnum (u i j) := by
  unfold resourceFlag
  split
  · exact le_rfl
  · refine (bnum_le false (u i j)).mpr ?_
    intro h
    cases h

private theorem total_bits (b c : Bool)
    (ha : b = true → c = false)
    (hc : b = true ∨ c = true) :
    bnum b + bnum c = 1 := by
  cases b <;> cases c <;> simp [bnum] at ha hc ⊢

private theorem flag_sum {n m : Nat}
    (f : Fin n → Fin m) (u : Fin n → Fin n → Bool)
    (i j : Fin n) (a : Fin m)
    (ha : u i j = true → u j i = false)
    (hc : f i = f j → u i j = true ∨ u j i = true) :
    bnum (resourceFlag f u i j a) +
      bnum (resourceFlag f u j i a) -
      pick (f i) a * pick (f j) a = 0 := by
  by_cases hi : f i = a
  · by_cases hj : f j = a
    · have hs : bnum (u i j) + bnum (u j i) = 1 :=
        total_bits (u i j) (u j i) ha (hc (hi.trans hj.symm))
      simp [resourceFlag, pick, hi, hj, hs]
    · simp [resourceFlag, pick, hj, bnum]
  · simp [resourceFlag, pick, hi, bnum]

private theorem sync_flags {n m k : Nat}
    (f : Fin n → Fin m) (g : Fin n → Fin k)
    (u : Fin n → Fin n → Bool)
    (i j : Fin n) (a : Fin m) (b : Fin k) :
    (pick (f i) a = 1 ∧ pick (f j) a = 1 ∧
      bnum (resourceFlag g u i j b) = 1) →
    bnum (resourceFlag f u i j a) = 1 := by
  intro h
  have hi : f i = a := (pick_one _ _).mp h.1
  have hj : f j = a := (pick_one _ _).mp h.2.1
  have ht : resourceFlag g u i j b = true :=
    (bnum_one _).mp h.2.2
  have hu : u i j = true :=
    (bnum_le _ _).mp (flag_le g u i j b) ht
  have hh : f i = a ∧ f j = a := ⟨hi, hj⟩
  rw [resourceFlag, if_pos hh]
  exact (bnum_one _).mpr hu

-- A shared resource forces one direction even for an arbitrary submitted lift.
private theorem forced_order {m : Nat} {a b : Fin m}
    (s t u v : Bool) (he : a = b)
    (hs : bnum s + bnum t - pick a a * pick b a = 0)
    (h₁ : bnum s ≤ bnum u) (h₂ : bnum t ≤ bnum v) :
    u = true ∨ v = true := by
  have h : s = true ∨ t = true := by
    cases s
    · cases t
      · norm_num [bnum, pick, he] at hs
      · exact Or.inr rfl
    · exact Or.inl rfl
  exact h.imp ((bnum_le s u).mp h₁) ((bnum_le t v).mp h₂)

private theorem cost_eq {p : Parameter} (d : Input p) (x : Plan p)
    (s : Op p → Op p → Staff p → Bool)
    (t : Op p → Op p → Room p → Bool) :
    (submitted p).value d (x, s, t) = (model p).value d x := by
  change
    (∑ r, d.roomOpenCost r * bnum (x.openRoom r)) +
      ((∑ a, d.callCost a * bnum (x.call a)) +
        (∑ n : Sample p,
          ((∑ a, d.staffOvertimeCost a * x.staffOvertime n a) +
           (∑ r, d.roomOvertimeCost r * x.roomOvertime n r))) /
        (↑(p.extraSamples + 1) : ℝ)) =
    (model p).value d x
  simp only [model, bnum_eq, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem lift_plan {p : Parameter} (d : Input p) (x : Plan p)
    (hx : feasible d x) :
    PlanGraph.Reachable (submitted p) d x ((model p).value d x) := by
  unfold feasible at hx
  rcases hx with
    ⟨hbase, hcall, hshift, hdiag, hasym, htrans, hshare,
      hseq, hstart, hso, hro, hstaff, hroom⟩
  simp only [← pick_compl, ← bnum_eq] at hshift hseq hstaff hroom
  let s := resourceFlag x.assignedStaff x.precedes
  let t := resourceFlag x.assignedRoom x.precedes
  refine ⟨(x, s, t), ?_, rfl, cost_eq d x s t⟩
  dsimp only [submitted]
  refine ⟨
    (fun i a => pick_binary (x.assignedStaff i) a),
    (fun i r => pick_binary (x.assignedRoom i) r),
    (fun a => bnum_binary (x.call a)),
    (fun r => bnum_binary (x.openRoom r)),
    (fun i j => bnum_binary (x.precedes i j)),
    (fun i j a => bnum_binary (s i j a)),
    (fun i j r => bnum_binary (t i j r)),
    (fun i => (hbase i).1),
    (fun i n => le_trans (hbase i).1 (hstart n i)),
    (fun a n => hso n a),
    (fun r n => hro n r),
    (fun i => pick_sum (x.assignedStaff i)),
    (fun i => pick_sum (x.assignedRoom i)),
    ?_, ?_, ?_, ?_, ?_,
    hshift,
    (fun i => (bnum_zero (x.precedes i i)).mpr (hdiag i)),
    (fun i a => flag_diag x.assignedStaff x.precedes i a (hdiag i)),
    (fun i r => flag_diag x.assignedRoom x.precedes i r (hdiag i)),
    (fun i j =>
      (bnum_asym (x.precedes i j) (x.precedes j i)).mpr (hasym i j)),
    ?_, ?_, ?_,
    (fun i j a => flag_le x.assignedStaff x.precedes i j a),
    (fun i j r => flag_le x.assignedRoom x.precedes i j r),
    ?_, ?_, ?_,
    (fun i n => hstart n i),
    (fun i a n => hstaff n i a),
    (fun i r n => hroom n i r),
    True.intro⟩
  · intro i r
    refine (pick_le (x.assignedRoom i) r (x.openRoom r)).mpr ?_
    intro he
    subst r
    exact (hbase i).2.2.2.1
  · intro i a
    refine (pick_available (x.assignedStaff i) a
      (d.regular a) (x.call a)).mpr ?_
    intro he
    subst a
    exact (hbase i).2.2.2.2
  · intro a
    exact (bnum_le (x.call a) (d.onCall a)).mpr (hcall a)
  · intro i a
    refine (pick_le (x.assignedStaff i) a (d.staffEligible i a)).mpr ?_
    intro he
    subst a
    exact (hbase i).2.1
  · intro i r
    refine (pick_le (x.assignedRoom i) r (d.roomEligible i r)).mpr ?_
    intro he
    subst r
    exact (hbase i).2.2.1
  · intro i j k h
    rcases h with ⟨hij, hjk, hik, h₁, h₂⟩
    exact (bnum_one (x.precedes i k)).mpr
      (htrans i j k hij hik hjk
        ((bnum_one (x.precedes i j)).mp h₁)
        ((bnum_one (x.precedes j k)).mp h₂))
  · intro i j a
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr
        (flag_sum x.assignedStaff x.precedes i j a (hasym i j)
          (fun he => hshare i j hij (Or.inl he)))
  · intro i j r
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr
        (flag_sum x.assignedRoom x.precedes i j r (hasym i j)
          (fun he => hshare i j hij (Or.inr he)))
  · intro i j r a
    exact Or.inr
      (sync_flags x.assignedStaff x.assignedRoom x.precedes i j a r)
  · intro i j r a
    exact Or.inr
      (sync_flags x.assignedRoom x.assignedStaff x.precedes i j r a)
  · intro i j n
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (hseq n i j hij)

private theorem lower_plan {p : Parameter} (d : Input p)
    (y : Plan p ×
      (Op p → Op p → Staff p → Bool) ×
      (Op p → Op p → Room p → Bool))
    (hy : (submitted p).feasible d y) :
    PlanGraph.Reachable (model p) d y.1 ((submitted p).value d y) := by
  rcases y with ⟨x, s, t⟩
  refine ⟨x, ?_, rfl, (cost_eq d x s t).symm⟩
  change feasible d x
  dsimp only [submitted] at hy
  rcases hy with
    ⟨_, _, _, _, _, _, _,
      hsched, _, hso, hro, _, _,
      hopen, havail, hcall, heligS, heligR, hshift,
      hdiag, _, _, hasym, htrans,
      hpairS, hpairR, hboundS, hboundR, _, _,
      hseq, hstart, hstaff, hroom, _⟩
  unfold feasible
  simp only [← pick_compl, ← bnum_eq]
  refine ⟨?_, ?_, hshift, ?_, ?_, ?_, ?_, ?_,
    (fun n i => hstart i n),
    (fun n a => hso a n),
    (fun n r => hro r n),
    (fun n i a => hstaff i a n),
    (fun n i r => hroom i r n)⟩
  · intro i
    let a := x.assignedStaff i
    let r := x.assignedRoom i
    exact ⟨hsched i,
      (pick_le a a (d.staffEligible i a)).mp (heligS i a) rfl,
      (pick_le r r (d.roomEligible i r)).mp (heligR i r) rfl,
      (pick_le r r (x.openRoom r)).mp (hopen i r) rfl,
      (pick_available a a (d.regular a) (x.call a)).mp
        (havail i a) rfl⟩
  · intro a
    exact (bnum_le (x.call a) (d.onCall a)).mp (hcall a)
  · intro i
    exact (bnum_zero (x.precedes i i)).mp (hdiag i)
  · intro i j
    exact (bnum_asym (x.precedes i j) (x.precedes j i)).mp
      (hasym i j)
  · intro i j k hij hik hjk h₁ h₂
    exact (bnum_one (x.precedes i k)).mp
      (htrans i j k
        ⟨hij, hjk, hik,
          (bnum_one (x.precedes i j)).mpr h₁,
          (bnum_one (x.precedes j k)).mpr h₂⟩)
  · intro i j hij hshared
    rcases hshared with he | he
    · let a := x.assignedStaff i
      exact forced_order (s i j a) (s j i a)
        (x.precedes i j) (x.precedes j i) he
        ((hpairS i j a).resolve_left hij)
        (hboundS i j a) (hboundS j i a)
    · let r := x.assignedRoom i
      exact forced_order (t i j r) (t j i r)
        (x.precedes i j) (x.precedes j i) he
        ((hpairR i j r).resolve_left hij)
        (hboundR i j r) (hboundR j i r)
  · intro n i j hij
    exact (hseq i j n).resolve_left hij

end
end SurgeryGraph

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent
      (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact SurgeryGraph.lift_plan d x hx
  · intro d hd y hy
    exact SurgeryGraph.lower_plan d y hy

#print axioms verified
