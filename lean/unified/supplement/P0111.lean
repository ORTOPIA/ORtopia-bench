import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
open scoped BigOperators
noncomputable section

def bitR (b : Bool) : ℝ := if b then 1 else 0

theorem countLimit {n : Nat} (x : Fin n → Bool) (k : Nat) :
    ((∑ i, if x i then 1 else 0 : Nat) ≤ min k n) ↔
    (∑ i, bitR (x i)) ≤ (k:ℝ) := by
  have bound : (∑ i, if x i then 1 else 0 : Nat) ≤ n := by
    calc
      _ ≤ ∑ _ : Fin n, (1:Nat) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> simp
      _ = n := by simp
  rw [le_min_iff, and_iff_left bound, ← Nat.cast_le (α := ℝ)]
  simp [Nat.cast_sum,bitR]

variable {p : Parameter} (d : Input p) (x : Plan p)
def denom (i : Fin p.drivers) := d.decline i + ∑ j, displayedUtility d x i j
theorem disp (i : Fin p.drivers) (j : Fin p.orders) :
    displayedUtility d x i j = d.attractiveness i j * bitR (x i j) := by
  simp [displayedUtility,bitR,mul_ite]
theorem denomEq (i : Fin p.drivers) :
    denom d x i = d.decline i + ∑ j, d.attractiveness i j * bitR (x i j) := by
  simp only [denom,disp]
theorem pos (h : (model p).accepts d) (i : Fin p.drivers) : 0 < denom d x i := by
  apply add_pos_of_pos_of_nonneg (h.2.2.2.2.1 i)
  apply Finset.sum_nonneg
  intro j _
  unfold displayedUtility
  split
  · exact h.2.2.2.2.2 i j
  · exact le_rfl

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    have nz (i : Fin p.drivers) := (pos d x hd i).ne'
    refine ⟨⟨x,denom d x,selectionProbability d x,
        fun i => d.decline i / denom d x i,
        fun j => 1 - ∏ i, (1 - selectionProbability d x i j)⟩,
      ⟨?_,?_,?_,denomEq d x,pos d x hd,?_,?_,fun _ => rfl,?_,?_,?_⟩,rfl,rfl⟩
    · intro i j
      change bitR (x i j) = 0 ∨ bitR (x i j) = 1
      simp [bitR]
    · intro j
      exact (countLimit (fun i => x i j) d.maxExposure).mp (h.1 j)
    · intro i
      exact (countLimit (x i) d.maxMenu).mp (h.2 i)
    · intro i j
      exact (div_mul_cancel₀ (displayedUtility d x i j) (nz i)).trans (disp d x i j)
    · intro i
      exact div_mul_cancel₀ (d.decline i) (nz i)
    · intro i
      change d.decline i / denom d x i + (∑ j, displayedUtility d x i j / denom d x i) = 1
      rw [← Finset.sum_div, ← add_div]
      exact div_self (nz i)
    · intro i j h0
      change bitR (x i j) = 0 at h0
      change displayedUtility d x i j / denom d x i = 0
      rw [disp,h0,mul_zero,zero_div]
    · intro i h0
      change (∑ j, bitR (x i j)) = 0 at h0
      have zs := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
        (f:=fun j => bitR (x i j)) (by intro j _; cases hb : x i j <;> simp [bitR,hb])).mp h0
      change d.decline i / denom d x i = 1
      have ez : denom d x i = d.decline i := by
        rw [denomEq,Finset.sum_eq_zero,add_zero]
        intro j hj
        rw [zs j hj,mul_zero]
      rw [ez,div_self (hd.2.2.2.2.1 i).ne']
  · intro d hd y h
    rcases y with ⟨x,s,q,t,u⟩
    rcases h with ⟨_,exp,menu,hs,ps,hq,_,hu,_⟩
    have qs : q = selectionProbability d x := by
      funext i j
      have he : s i = denom d x i := (hs i).trans (denomEq d x i).symm
      change q i j = displayedUtility d x i j / denom d x i
      rw [← he,eq_div_iff (show s i ≠ 0 from (show 0 < s i from ps i).ne'),disp]
      exact hq i j
    refine ⟨x,⟨fun j => (countLimit (fun i => x i j) d.maxExposure).mpr (exp j),
      fun i => (countLimit (x i) d.maxMenu).mpr (menu i)⟩,rfl,?_⟩
    change (∑ j, (1 - ∏ i, (1 - selectionProbability d x i j))) = ∑ j, u j
    rw [← qs]
    exact Finset.sum_congr rfl (fun j _ => (hu j).symm)

#print axioms verified
