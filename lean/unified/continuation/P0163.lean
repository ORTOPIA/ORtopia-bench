import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,2,0,0,2⟩
private def d : Input p := ⟨fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 2,fun _ => 1,fun _ => 1,
 fun c => c,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun r => if r = 0 then (0,1) else (1,0),
 fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ _ => 0,0⟩
private def trip (i : Fin 2) : Trip p := ⟨0,fun _ => i,fun j => if i=0 then j else if j=0 then 1 else 0,
 none,fun _ => i.val,fun _ => 1,fun _ => i.val,fun _ => i.val⟩
private def x : Plan p := fun _ => ⟨1,trip⟩
private lemma all2 (f : Fin 2 → Prop) : (∀ i, f i) ↔ f 0 ∧ f 1 := by
  refine ⟨fun h => ⟨h 0,h 1⟩,fun h i => ?_⟩
  fin_cases i
  exact h.1
  exact h.2
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    norm_num [model,d,p,Cargo]
  have hx : (model p).feasible d x := by
    refine ⟨fun v => ?_, fun c => Fin.elim0 c, ?_⟩
    · rw [show v = 0 from Subsingleton.elim _ _]
      refine ⟨by decide,?_,?_,?_⟩
      · intro k
        change Fin 2 at k
        fin_cases k <;> refine ⟨by decide,by decide,?_,fun c => Fin.elim0 c,?_,?_⟩
        all_goals first
          | (intro i j hk; change Fin 1 at i j; rw [show i = j from Subsingleton.elim _ _] at hk; omega)
          | exact (by intro i j; change Fin 2 at i j; fin_cases i <;> fin_cases j <;> decide)
          | exact (by intro i; change Fin 1 at i; fin_cases i; refine ⟨by decide,by decide,zero_le_one,le_rfl,by change (0:ℝ) ≤ 1-0; norm_num,by change (1:ℝ)-0 ≤ 1; norm_num⟩)
      · intro k hk
        change Fin 2 at k
        fin_cases k
        · exact ⟨le_rfl,rfl,rfl,rfl⟩
        · cases hk
      · intro i j hq
        change Fin 2 at i j
        fin_cases i <;> fin_cases j <;> try cases hq
        exact ⟨le_rfl,le_rfl,le_rfl,by change (1:ℝ) = (1-0)+1*(↑(1:ℕ)-↑(1:ℕ)); norm_num⟩
    · intro n t
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro v _
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro j _
      apply if_neg
      exact fun H => (not_lt_of_ge H.2.1) H.2.2
  obtain ⟨⟨y,z⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at eq
  subst y
  have bad := (hy.2.2.2.2.2.2.2.2.2.1 0 (0:Fin 2) (0:Fin 1)).2
  exact (by decide : ¬ ((0:ℕ) ≥ (0 + 1 - 1) + 1)) bad
#print axioms verified
end
