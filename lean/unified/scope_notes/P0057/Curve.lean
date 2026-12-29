import Source
import Mathlib.Order.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Curve57
open WholeReference
open scoped BigOperators Classical
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {n : ℕ} (w f : Fin (n+1) → ℝ)

def line (i : Fin n) (x : ℝ) :=
  f i.castSucc + ((f i.succ - f i.castSucc) / (w i.succ - w i.castSucc)) *
     (x - w i.castSucc)

abbrev active (i : Fin n) (x : ℝ) :=
  (w i.castSucc ≤ x ∧ x ≤ w i.succ) ∧ (x < w i.succ ∨ i.val.succ = n)

def curve (x : ℝ) :=
  ∑ i : Fin n, if active w i x then line w f i x else 0

def ray (x v : ℝ) : Prop :=
  ∃ i : Fin n, ∃ u : ℝ, (i.val = 0 ∨ 0 ≤ u) ∧ (i.val + 1 = n ∨ u ≤ 1) ∧
    x = (1-u)*w i.castSucc + u*w i.succ ∧
    v = (1-u)*f i.castSucc + u*f i.succ

theorem exists_active (hn : 0 < n) (x : ℝ) (hx : w 0 ≤ x) (hx' : x ≤ w (Fin.last n)) :
    ∃ i, active w i x := by
  let s := Finset.univ.filter (fun i : Fin n => w i.castSucc ≤ x)
  have hmem : (⟨0,hn⟩ : Fin n) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s Fin.val ⟨_,hmem⟩
  have lo := (Finset.mem_filter.mp hi).2
  by_cases hl : i.val.succ = n
  · have e : i.succ = Fin.last n := Fin.ext hl
    exact ⟨i,⟨lo,e.symm ▸ hx'⟩,Or.inr hl⟩
  · have hlt : x < w i.succ := by
      by_contra h
      let j : Fin n := ⟨i.val.succ,by omega⟩
      have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt h⟩
      exact (Nat.not_succ_le_self _) (hmax j hj)
    exact ⟨i,⟨lo,hlt.le⟩,Or.inl hlt⟩

theorem active_before (hm : StrictMono w) {i j : Fin n} {x : ℝ}
    (ha : active w i x) (h : i < j) : x < w j.castSucc := by
  have hle : i.succ ≤ j.castSucc := Nat.succ_le_of_lt h
  have hlt : x < w i.succ := by
    rcases ha.2 with hx|he
    · exact hx
    · have hn : i.val < j.val := h
      omega
  exact hlt.trans_le (hm.monotone hle)

theorem selected (hm : StrictMono w) {i : Fin n} {x : ℝ} (ha : active w i x) :
    curve w f x = line w f i x := by
  unfold curve
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),if_pos ha]
  intro j _ hji
  apply if_neg
  intro hb
  rcases lt_or_gt_of_ne hji with h|h
  · exact (not_lt.mpr ha.1.1) (active_before w hm hb h)
  · exact (not_lt.mpr hb.1.1) (active_before w hm ha h)

theorem coord (hm : StrictMono w) (i : Fin n) (x : ℝ) :
    let u := (x - w i.castSucc)/(w i.succ - w i.castSucc)
    x = (1-u)*w i.castSucc + u*w i.succ ∧
    line w f i x = (1-u)*f i.castSucc + u*f i.succ := by
  have hp : 0 < w i.succ - w i.castSucc := sub_pos.mpr (hm i.castSucc_lt_succ)
  dsimp [line]
  constructor <;> field_simp [hp.ne'] <;> ring

theorem from_segment (hm : StrictMono w) (i : Fin n) (x : ℝ)
    (hx : w i.castSucc ≤ x ∧ x ≤ w i.succ) : curve w f x = line w f i x := by
  by_cases ha : x < w i.succ ∨ i.val.succ = n
  · exact selected w f hm ⟨hx,ha⟩
  have he : x = w i.succ := le_antisymm hx.2 (le_of_not_gt (fun ht => ha (Or.inl ht)))
  have hi : i.val.succ < n := by
    have hn : i.val.succ ≠ n := fun hn => ha (Or.inr hn)
    omega
  let j : Fin n := ⟨i.val.succ,hi⟩
  have he' : x = w j.castSucc := he
  have hj : x < w j.succ := he' ▸ hm j.castSucc_lt_succ
  rw [selected w f hm (i:=j) ⟨⟨he'.symm.le,hj.le⟩, Or.inl hj⟩]
  have hp : 0 < w i.succ - w i.castSucc := sub_pos.mpr (hm i.castSucc_lt_succ)
  have h0 : line w f j x = f j.castSucc := by simp [line,he']
  rw [h0,he]
  change f i.succ = _
  unfold line
  rw [div_mul_cancel₀ _ hp.ne']
  ring

theorem law (hm : StrictMono w) (hf : ∀ k, 0 ≤ f k)
    (i : Fin n) (x : ℝ) (hx : w i.castSucc ≤ x ∧ x ≤ w i.succ) :
    curve w f x = line w f i x ∧ 0 ≤ curve w f x := by
  have he := from_segment w f hm i x hx
  refine ⟨he,?_⟩
  rw [he,(coord w f hm i x).2]
  have hp : 0 < w i.succ - w i.castSucc := sub_pos.mpr (hm i.castSucc_lt_succ)
  have h1 : (x - w i.castSucc)/(w i.succ - w i.castSucc) ≤ 1 :=
    (div_le_iff hp).mpr (by linarith [hx.2])
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hf _))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hp.le) (hf _))

theorem curveData {p : Parameter} {d : Input p} (hd : sourceData p d) :
    sourceInput p d := by
  refine ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2,?_⟩
  intro coef t i x hx
  have hn := hd.2.2.2.2 t
  exact law (d.breakMW t) (d.breakCost t) (Fin.strictMono_iff_lt_succ.mpr hn.2)
    (fun k => (hn.1 k).2.1) i x hx

theorem liftCurve (hm : StrictMono w) (hf : ∀ k, 0 ≤ f k) (hn : 0 < n) {x : ℝ}
    (lo : w 0 ≤ x) (hi : x ≤ w (Fin.last n)) :
    0 ≤ curve w f x ∧ ray w f x (curve w f x) := by
  obtain ⟨i,ha⟩ := exists_active w hn x lo hi
  have h := law w f hm hf i x ha.1
  have hp : 0 < w i.succ - w i.castSucc := sub_pos.mpr (hm i.castSucc_lt_succ)
  have hc := coord w f hm i x
  exact ⟨h.2,i,_,Or.inr (div_nonneg (sub_nonneg.mpr ha.1.1) hp.le),
    Or.inr ((div_le_iff hp).mpr (by linarith [ha.1.2])),hc.1,h.1.trans hc.2⟩

theorem forcedCurve (hm : StrictMono w) {x v : ℝ}
    (lo : w 0 ≤ x) (hi : x ≤ w (Fin.last n)) (hv : ray w f x v) :
    v = curve w f x := by
  obtain ⟨i,u,hl,hr,he,hv⟩ := hv
  have hp : w i.castSucc < w i.succ := hm i.castSucc_lt_succ
  have hx : w i.castSucc ≤ x ∧ x ≤ w i.succ := by
    constructor
    · rcases hl with hi|hu
      · have h : i.castSucc = (0:Fin (n+1)) := Fin.ext hi
        rw [h]
        exact lo
      · linarith only [he,mul_nonneg hu (sub_nonneg.mpr hp.le)]
    · rcases hr with hk|hu
      · have h : i.succ = Fin.last n := Fin.ext hk
        rw [h]
        exact hi
      · linarith only [he,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hp.le)]
  rw [from_segment w f hm i x hx,hv,he]
  have hne := (sub_pos.mpr hp).ne'
  unfold line
  field_simp [hne]
  ring

end
end Curve57
#print axioms Curve57.curveData
#print axioms Curve57.liftCurve
#print axioms Curve57.forcedCurve
