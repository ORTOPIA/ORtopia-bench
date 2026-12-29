import Submission
import WholeReference
import PlanGraph

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators

namespace IntervalTransfer

open WholeReference

variable {p : Parameter}

private def incident (d : Input p) (i : Job p) : Prop :=
  (∃ j : Job p, j ≠ i ∧
    (d.bilinear i j = true ∨ d.bilinear j i = true)) ∨
  d.quadratic i = true

private theorem incident_iff (d : Input p) (hd : accepts p d) (i : Job p) :
    incident d i ↔ active d i := by
  have hlt := hd.2.2.2.1
  constructor
  · rintro (⟨j, _, h⟩ | h)
    · exact Or.inr ⟨j, h⟩
    · exact Or.inl h
  · rintro (h | ⟨j, h⟩)
    · exact Or.inr h
    · refine Or.inl ⟨j, ?_, h⟩
      rcases h with h | h
      · exact (ne_of_lt (hlt i j h)).symm
      · exact ne_of_lt (hlt j i h)

-- The incident-segment sum has one term at each endpoint and two in the interior.
private theorem adjacent_zero (x : Raw p) (i : Job p) :
    adjacent x i 0 = flag x i 0 := by
  unfold adjacent
  rw [Finset.sum_eq_single (0 : Segment p)]
  · exact if_pos (Or.inl rfl)
  · intro s _ hs
    refine if_neg ?_
    rintro (e | e)
    · exact hs (Fin.ext e)
    · exact Nat.succ_ne_zero s.val e
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem adjacent_last (x : Raw p) (i : Job p) :
    adjacent x i (Fin.last (p.d + 1)) = flag x i (Fin.last p.d) := by
  unfold adjacent
  rw [Finset.sum_eq_single (Fin.last p.d)]
  · exact if_pos (Or.inr rfl)
  · intro s _ hs
    refine if_neg ?_
    rintro (e | e)
    · exact (Nat.ne_of_lt s.isLt) e
    · exact hs (Fin.ext (Nat.succ.inj e))
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem flag_single (x : Raw p) (i : Job p) (a : Segment p) :
    (∑ s : Segment p, if s = a then flag x i s else 0) = flag x i a := by
  rw [Finset.sum_eq_single a]
  · exact if_pos rfl
  · intro s _ hs
    exact if_neg hs
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem adjacent_inner (x : Raw p) (i : Job p) (k : Fin p.d) :
    adjacent x i k.succ.castSucc =
      flag x i k.castSucc + flag x i k.succ := by
  unfold adjacent
  rw [← flag_single x i k.castSucc, ← flag_single x i k.succ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro s _
  change (if s.val = k.val + 1 ∨ s.val + 1 = k.val + 1
    then flag x i s else 0) =
    (if s = k.castSucc then flag x i s else 0) +
    (if s = k.succ then flag x i s else 0)
  by_cases ha : s = k.castSucc
  · have hv : s.val = k.val := congrArg Fin.val ha
    have hb : s ≠ k.succ := by
      intro h
      have he : s.val = k.val + 1 := congrArg Fin.val h
      exact (Nat.ne_of_lt (Nat.lt_succ_self k.val)) (hv.symm.trans he)
    have he : s.val = k.val + 1 ∨ s.val + 1 = k.val + 1 :=
      Or.inr (congrArg Nat.succ hv)
    rw [if_pos he, if_pos ha, if_neg hb, add_zero]
  · by_cases hb : s = k.succ
    · have he : s.val = k.val + 1 ∨ s.val + 1 = k.val + 1 :=
        Or.inl (congrArg Fin.val hb)
      rw [if_pos he, if_neg ha, if_pos hb, zero_add]
    · have he : ¬ (s.val = k.val + 1 ∨ s.val + 1 = k.val + 1) := by
        rintro (e | e)
        · exact hb (Fin.ext e)
        · exact ha (Fin.ext (Nat.succ.inj e))
      rw [if_neg he, if_neg ha, if_neg hb, zero_add]

private def bounds (x : Raw p) (i : Job p) (w : Point p → ℝ) : Prop :=
  w 0 ≤ flag x i 0 ∧
  w (Fin.last (p.d + 1)) ≤ flag x i (Fin.last p.d) ∧
  ∀ k : Fin p.d,
    w k.succ.castSucc ≤ flag x i k.castSucc + flag x i k.succ

private theorem bounds_iff (x : Raw p) (i : Job p) (w : Point p → ℝ) :
    (∀ t, w t ≤ adjacent x i t) ↔ bounds x i w := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← adjacent_zero x i]
      exact h 0
    · rw [← adjacent_last x i]
      exact h (Fin.last (p.d + 1))
    · intro k
      rw [← adjacent_inner x i k]
      exact h k.succ.castSucc
  · rintro ⟨h0, hl, hm⟩ t
    refine Fin.cases
      (motive := fun z : Point p => w z ≤ adjacent x i z)
      ?_ (fun s => ?_) t
    · change w 0 ≤ adjacent x i 0
      rw [adjacent_zero x i]
      exact h0
    · refine Fin.lastCases
        (motive := fun a : Segment p => w a.succ ≤ adjacent x i a.succ)
        ?_ (fun k => ?_) s
      · change w (Fin.last (p.d + 1)) ≤ adjacent x i (Fin.last (p.d + 1))
        rw [adjacent_last]
        exact hl
      · change w k.succ.castSucc ≤ adjacent x i k.succ.castSucc
        rw [adjacent_inner]
        exact hm k

private theorem same_ite (c : Prop) (D E : Decidable c) (a b : ℝ) :
    @ite ℝ c D a b = @ite ℝ c E a b := by
  have h : D = E := Subsingleton.elim D E
  cases h
  rfl

private def bit (b : Bool) : ℝ :=
  if b = true then 1 else 0

private theorem bit_eq (b : Bool) (D : Decidable (b = true)) :
    @ite ℝ (b = true) D 1 0 = bit b := by
  unfold bit
  exact same_ite (b = true) D _ 1 0

private def upperTerm {n : Nat} (i j : Fin n) (v : ℝ) : ℝ :=
  if i < j then v else 0

private theorem upperTerm_eq {n : Nat} (i j : Fin n)
    (D : Decidable (i < j)) (v : ℝ) :
    @ite ℝ (i < j) D v 0 = upperTerm i j v := by
  unfold upperTerm
  exact same_ite (i < j) D _ v 0

private def pack (d : Input p) (x : Raw p) : (submitted p).Raw d :=
  (x.toPlan, x.pairWeight, x.singleWeight)

private theorem pack_value (d : Input p) (x : Raw p) :
    (submitted p).value d (pack d x) = charge d.r0 d.q0 x := by
  simp only [submitted, pack, charge, upperTerm_eq]

-- Zeroing unused private weights preserves every reference row, plan and charge.
private def clean (d : Input p) (x : Raw p) : Raw p where
  toPlan := x.toPlan
  pairWeight := fun i j =>
    if d.bilinear i j = true then x.pairWeight i j else fun _ _ => 0
  singleWeight := fun i =>
    if d.quadratic i = true then x.singleWeight i else fun _ => 0

private theorem clean_feasible (d : Input p) (x : Raw p) (hx : feasible d x) :
    feasible d (clean d x) := by
  rcases hx with ⟨hl, hs, hc, hp, hq, ha, hn⟩
  refine ⟨hl, hs, hc, ?_, ?_, ha, hn⟩
  · intro i j h
    have hw : (clean d x).pairWeight i j = x.pairWeight i j := by
      simp only [clean, if_pos h]
    unfold pairRows
    rw [hw]
    exact hp i j h
  · intro i h
    have hw : (clean d x).singleWeight i = x.singleWeight i := by
      simp only [clean, if_pos h]
    unfold squareRows
    rw [hw]
    exact hq i h

private theorem pack_feasible (d : Input p) (hd : accepts p d)
    (x : Raw p) (hx : feasible d x)
    (zp : ∀ i j, d.bilinear i j = false → ∀ k l, x.pairWeight i j k l = 0)
    (zq : ∀ i, d.quadratic i = false → ∀ t, x.singleWeight i t = 0) :
    (submitted p).feasible d (pack d x) := by
  rcases hx with ⟨hl, hs, hc, hp, hq, ha, hn⟩
  simp only [submitted, pack, bit_eq, upperTerm_eq]
  refine ⟨hl, fun i j _ => hs j i, ?_, ?_, ?_, zp, ?_, ?_,
    ?_, ?_, ?_, zq, ?_, ?_, ?_, hc⟩
  · intro i h
    exact ha i ((incident_iff d hd i).mp h)
  · intro i h
    exact hn i (fun h' => h ((incident_iff d hd i).mpr h'))
  · intro i j h
    obtain ⟨hw, _, _, _, hsum, _, _⟩ := hp i j h
    exact ⟨hw, hsum⟩
  · intro i j h
    obtain ⟨_, hi, hj, _, _, _, _⟩ := hp i j h
    exact ⟨hi, hj⟩
  · intro i j h
    obtain ⟨_, _, _, hij, _, _, _⟩ := hp i j h
    exact hij
  · intro i j h
    obtain ⟨_, _, _, _, _, hi, _⟩ := hp i j h
    exact (bounds_iff x i (fun l => ∑ k, x.pairWeight i j k l)).mp hi
  · intro i j h
    obtain ⟨_, _, _, _, _, _, hj⟩ := hp i j h
    exact (bounds_iff x j (fun k => ∑ l, x.pairWeight i j k l)).mp hj
  · intro i h
    obtain ⟨hw, hsum, _, _, _, _, _, _⟩ := hq i h
    exact ⟨hw, hsum⟩
  · intro i h
    obtain ⟨_, _, he, _, _, hlo, hhi, _⟩ := hq i h
    exact ⟨he, hlo, hhi⟩
  · intro i h
    obtain ⟨_, _, _, hlo, hhi, _, _, _⟩ := hq i h
    exact ⟨hlo, hhi⟩
  · intro i h
    obtain ⟨_, _, _, _, _, _, _, hw⟩ := hq i h
    exact (bounds_iff x i (x.singleWeight i)).mp hw

private theorem unpack_feasible (d : Input p) (hd : accepts p d)
    (x : Raw p) (hx : (submitted p).feasible d (pack d x)) :
    feasible d x := by
  simp only [submitted, pack, bit_eq, upperTerm_eq] at hx
  rcases hx with ⟨hl, hs, ha, hn, hp, _, he, hv, hi, hj,
    hq, _, hqe, hqv, hqw, hc⟩
  refine ⟨hl, ?_, hc, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hs i j h).symm
    · subst j
      rfl
    · exact hs j i h
  · intro i j h
    refine ⟨(hp i j h).1, (he i j h).1, (he i j h).2,
      hv i j h, (hp i j h).2, ?_, ?_⟩
    · exact (bounds_iff x i (fun l => ∑ k, x.pairWeight i j k l)).mpr
        (hi i j h)
    · exact (bounds_iff x j (fun k => ∑ l, x.pairWeight i j k l)).mpr
        (hj i j h)
  · intro i h
    exact ⟨(hq i h).1, (hq i h).2, (hqe i h).1,
      (hqv i h).1, (hqv i h).2, (hqe i h).2.1, (hqe i h).2.2,
      (bounds_iff x i (x.singleWeight i)).mpr (hqw i h)⟩
  · intro i h
    exact ha i ((incident_iff d hd i).mpr h)
  · intro i h
    exact hn i (fun h' => h ((incident_iff d hd i).mp h'))

private theorem forward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (model p) (submitted p) := by
  intro d hd x hx
  change Raw p at x
  let y := clean d x
  refine ⟨pack d y, ?_, rfl, pack_value d y⟩
  refine pack_feasible d hd y (clean_feasible d x hx) ?_ ?_
  · intro i j h k l
    simp [y, clean, h]
  · intro i h t
    simp [y, clean, h]

private theorem backward (p : Parameter) :
    PlanGraph.TransfersOn (model p).accepts (submitted p) (model p) := by
  rintro d hd ⟨a, w, u⟩ hx
  let x : Raw p := ⟨a, w, u⟩
  exact ⟨x, unpack_feasible d hd x hx, rfl, (pack_value d x).symm⟩

end IntervalTransfer

end

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  exact PlanGraph.equivalentOfTransfers rfl
    (IntervalTransfer.forward p) (IntervalTransfer.backward p)

#print axioms verified
