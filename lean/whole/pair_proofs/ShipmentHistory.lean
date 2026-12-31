import PlanGraph
import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace ShipmentHistory
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
variable {p : Parameter}
abbrev Time (p : Parameter) := Fin p.nPeriod
abbrev Site (p : Parameter) := Fin p.nStore
def Valid (d : Input p) : Prop :=
  ∀ x : Plan p, ∀ w,
    let h := d.history x.ship w
    h 0 = d.initial ∧ ∀ t : Time p,
      let q := x.ship (h t)
      let sales := fun i => min (d.opening (h t) i + q i) (d.demand w t i)
      h (t.val+1) = d.advance (h t) q sales ∧
      ∀ i, d.opening (h (t.val+1)) i = d.opening (h t) i + q i - sales i
theorem prefixBound {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (t : Fin n) :
    s t + (∑ j : Fin n, if j < t then s j else 0) ≤ ∑ j, s j := by
  have one : s t = ∑ j, if j = t then s j else 0 := by simp
  conv_lhs => lhs; rw [one]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j _
  split_ifs with h e
  · exact False.elim (ne_of_lt e h)
  · simp
  · simp
  · simpa using hs j
theorem total {n : ℕ} (s : Fin n → ℝ) (hn : 0 < n) (c : ℝ)
    (bound : ∀ t, s t ≤ c - (∑ j : Fin n, if j < t then s j else 0)) :
    ∑ j, s j ≤ c := by
  let t : Fin n := ⟨n-1,by omega⟩
  have e := le_sub_iff_add_le.mp (bound t)
  have one : s t = ∑ j, if j = t then s j else 0 := by simp
  rw [one,← Finset.sum_add_distrib] at e
  refine le_trans (le_of_eq ?_) e
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j = t
  · simp [h]
  · have a : j < t := by
      change j.val < n-1
      have ne : j.val ≠ n-1 := fun eq => h (Fin.ext eq)
      omega
    simp [h,a]
theorem sales (a b : ℝ) : a - min a b = max (a - b) 0 := by
  rcases le_total a b with e|e
  · rw [min_eq_left e,max_eq_right (sub_nonpos.mpr e),sub_self]
  · rw [min_eq_right e,max_eq_left (sub_nonneg.mpr e)]
theorem constraints (d : Input p) (ok : (model p).accepts d) (v : Valid d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [model,submitted]
  suffices ∀ w : p.Omega,
    let h := d.history x.ship w
    let s := fun t : Time p => ∑ i, x.ship (h t) i
    (h 0 = d.initial ∧ (∑ j, s j) ≤ d.warehouse ∧
      ∀ t : Time p, h (t.val+1) = d.advance (h t) (x.ship (h t))
          (fun i => min (d.opening (h t) i + x.ship (h t) i) (d.demand w t i)) ∧
        ∀ i, x.ship (h t) i ≥ 0 ∧ d.opening (h (t.val+1)) i =
          max (d.opening (h t) i + x.ship (h t) i - d.demand w t i) 0) ↔
    ∀ t : Time p, (∀ i, x.ship (h t) i ≥ 0) ∧ s t ≤ d.warehouse -
      ∑ j : Time p, if j < t then s j else 0 by
    exact iff_of_eq (congrArg (d.almostSure x.ship) (funext fun w => propext (this w)))
  intro w h s
  constructor
  · rintro ⟨_,bound,nn⟩ t
    have s0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg (fun j _ => ((nn i).2 j).1)
    exact ⟨fun i => ((nn t).2 i).1, le_sub_iff_add_le.mpr ((prefixBound s s0 t).trans bound)⟩
  · intro hh
    refine ⟨(v x w).1,total s ok.1 _ (fun t => (hh t).2),fun t => ⟨((v x w).2 t).1,?_⟩⟩
    intro i
    exact ⟨(hh t).1 i, (((v x w).2 t).2 i).trans (sales _ _)⟩
theorem objective (d : Input p) (x : Plan p) : (model p).value d x = (submitted p).value d x := rfl
theorem full (d : Input p) (ok : (model p).accepts d) (v : Valid d) (y : Plan p) (cost : Value p) :
    Reachable (model p) d y cost ↔ Reachable (submitted p) d y cost := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints d ok v x).mp h,hy,hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints d ok v x).mpr h,hy,hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,1,Bool,Unit⟩
  let d : Input q := ⟨1,0,fun _ => 1,fun _ => 1,fun _ => 0,false,fun _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ => true,fun _ _ _ => true,fun _ f => f (),fun _ f => f ()⟩
  let x : Plan q := ⟨fun _ _ => 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) d x ?_ ?_ ?_ (h q)
  · norm_num [model,q,d]
  · dsimp only [submitted]
    norm_num [q,d,x,Fin.sum_univ_one,Fin.forall_fin_succ]
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    exact Bool.false_ne_true hz.1.symm
end
end ShipmentHistory
#print axioms ShipmentHistory.prefixBound
#print axioms ShipmentHistory.total
#print axioms ShipmentHistory.sales
#print axioms ShipmentHistory.constraints
#print axioms ShipmentHistory.objective
#print axioms ShipmentHistory.full
#print axioms ShipmentHistory.separation
