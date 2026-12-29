import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace Hankel
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

theorem select {n : ℕ} (g : Fin n → ℝ) (k : ℕ) :
    (∑ t, if t.val = k then g t else 0) = if h : k < n then g ⟨k,h⟩ else 0 := by
  split
  next h =>
    have e : ∀ t : Fin n, (t.val = k) ↔ t = ⟨k,h⟩ := fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [e]
  next h =>
    exact Finset.sum_eq_zero fun t _ => if_neg (fun ht : t.val = k => h (ht ▸ t.isLt))
variable {p : Parameter} (d : Input p) (x : Plan p)
theorem feq : (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,div_one,select]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i => congrFun (a i).1.symm,fun i => (a i).2.1,
      fun i hi t => ((a i).2.2 t).1 hi,?_,fun i t => ((a i).2.2 t).2.2.1.symm,
      ?_,fun i t => ((a i).2.2 t).2.2.2.2.2,fun i t =>
        ⟨((a i).2.2 t).2.2.2.1,((a i).2.2 t).2.2.2.2.1⟩⟩
    · intro i t
      rw [dif_pos (by omega)]
      exact ((a i).2.2 t).2.1.symm
    · intro i j hij t
      rw [dif_pos (by omega)]
      exact b i j hij.symm t
  · rintro ⟨a,b,c,e,f,g,h,j⟩
    constructor
    · intro i
      refine ⟨(funext (a i)).symm,b i,?_⟩
      intro t
      refine ⟨fun hi => c i hi t,?_,(f i t).symm,(j i t).1,(j i t).2,h i t⟩
      have he := e i t
      rw [dif_pos (by omega)] at he
      exact he.symm
    · intro i j hij t
      have hg := g i j hij.symm t
      rw [dif_pos (by omega)] at hg
      exact hg
theorem veq (h : (model p).feasible d x) : (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted,div_one,select]
  apply Finset.sum_congr rfl
  intro i _
  conv => lhs; whnf
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ (by rfl)
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ (by rfl)
  apply Finset.sum_congr rfl
  intro t _
  rw [((h.1 i).2.2 t).2.2.1]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ (by rfl)
  apply Finset.sum_congr rfl
  intro y _
  have he : y.val = p.followers i + 1 ↔ y = Fin.last (p.followers i + 1) := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [he]
  rfl
end
end Hankel
open Hankel
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd x v
  constructor
  · rintro ⟨y,hy,hx,hv⟩
    exact ⟨y,(feq d y).mp hy,hx,(veq d y hy).symm.trans hv⟩
  · rintro ⟨y,hy,hx,hv⟩
    have ok := (feq d y).mpr hy
    exact ⟨y,ok,hx,(veq d y ok).trans hv⟩
#print axioms verified
