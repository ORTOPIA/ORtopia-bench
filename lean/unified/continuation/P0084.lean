import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

elab "expandHidden " n:ident : tactic => do
  let nm := Lean.Name.num `_private.WholeReference 0 ++ n.getId
  Lean.Elab.Tactic.deltaTarget #[nm]

private abbrev p : Parameter := ⟨1,1,1⟩
private def d : Input p := ⟨fun _ => 0,1,0,0,fun _ _ => 0,fun _ => 0⟩
private def x : Plan p := ⟨fun _ => true,fun _ _ => true,fun _ => 0,fun _ _ => 0,fun _ _ => 0⟩
private def first : Arc p := .inl 0
private def last : Arc p := .inr (.inr (0,0))
private lemma arcs (f : Arc p → ℝ) : (∑ a, f a) = f first + f last := by
  have h : (Finset.univ : Finset (Arc p)) = {first,last} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by norm_num [model,d,p]
  have hx : (model p).feasible d x := by
    have onlyD (f : D p → ℝ) : (∑ l, f l) = f 0 := Fin.sum_univ_one f
    have onlyT (f : T p → ℝ) : (∑ l, f l) = f 0 := Fin.sum_univ_one f
    have small (s : Finset (I p)) : ¬2 ≤ s.card := by
      have hb := Finset.card_le_univ s
      have hh : Fintype.card (I p) = 1 := by decide
      omega
    simp only [model]
    expandHidden WholeReference.outgoing
    expandHidden WholeReference.incoming
    expandHidden WholeReference.count
    expandHidden WholeReference.bit
    simp only [onlyD,onlyT,arcs]
    expandHidden WholeReference.origin
    expandHidden WholeReference.dest
    have one (i : I p) : i = 0 := Subsingleton.elim _ _
    have oneD (l : D p) : l = 0 := Subsingleton.elim _ _
    simp [first,last,d,x,small]
    exact ⟨fun i => (one i).symm, by intro l; rw [oneD l]; simp⟩
  obtain ⟨⟨y,k,t⟩,hy,_,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  have ht : t 0 = (2 * (0 - (k 0 : ℝ)) - 1) * (1 + |t 0|) := (hy.1.1 0).2
  nlinarith [neg_le_abs (t 0), Nat.cast_nonneg (α:=ℝ) (k 0),abs_nonneg (t 0)]
#print axioms verified
end
