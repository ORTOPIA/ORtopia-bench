import Dual
open scoped BigOperators Classical
open LearningQueues
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
namespace Exact468

lemma countSupport (x : F) (m : ℝ) :
    nondegenerate d x m ↔
    (((if 0 < x 0 0 then 1 else 0) + (if 0 < x 0 1 then 1 else 0)) +
      ((if 0 < x 1 0 then 1 else 0) + (if 0 < x 1 1 then 1 else 0))) +
    ((if x 0 0+x 1 0 < 2-m then 1 else 0) +
     (if x 0 1+x 1 1 < 2-m then 1 else 0)) = (4:ℕ) := by
  change ((Finset.univ.filter (fun ij : C × C => 0<x ij.1 ij.2)).card+
    (Finset.univ.filter (fun j : C => (∑ i : C, x i j)<2-m)).card=2*2) ↔ _
  rw [cardPair,cardSingle]
  simp only [C,Fin.sum_univ_two]

lemma nondeg (a : Fin 6) : nondegenerate d (cat a) d.epsilon := by
  rw [countSupport]
  fin_cases a <;> norm_num [cat,d,q468_data,q468_catalogue,q468_route]

lemma fits :
    ∃ x a, vertex d 0 x ∧ nondegenerate d x 0 ∧ sameBasis d x (d.basic a) := by
  refine ⟨route 1 0, (0:Fin 6), ?_, ?_, ?_⟩
  · exact extreme (by apply polygon <;> norm_num) (Or.inl ⟨Or.inr rfl,Or.inl rfl⟩)
  · rw [countSupport]
    norm_num [route,q468_route]
  · refine ⟨fun i j => Iff.rfl,?_⟩
    change ∀ j : Fin 2, (∑ i : Fin 2, route 1 0 i j) < 2 ↔
      (∑ i : Fin 2, route 1 0 i j) < 2 - 1/2
    intro j
    simp only [Fin.sum_univ_two]
    fin_cases j <;> norm_num [route,q468_route]

lemma inj : Function.Injective d.basic := by
  intro i j h
  have ha := congrFun (congrFun h (0:C)) (0:C)
  have hb := congrFun (congrFun h (1:C)) (0:C)
  change Fin 6 at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d,q468_data,q468_catalogue,q468_route] at ha hb ⊢

lemma best : ∃ a, ∀ b, b ≠ a → rewardRate d (d.basic b) < rewardRate d (d.basic a) := by
  refine ⟨(1:Fin 6),?_⟩
  intro b hb
  change rewardRate q468_data (cat b) < rewardRate q468_data (cat (1:Fin 6))
  rw [gapFormula _ (catalogueValid b),gapFormula _ (catalogueValid (1:Fin 6))]
  change Fin 6 at b
  fin_cases b <;>
    norm_num [cat,d,q468_data,q468_catalogue,q468_route] at hb ⊢

lemma full (hl : ∀ x : F, (∃ a : Fin 6, cat a=x) ↔ vertex d d.epsilon x) :
    (WholeReference.model q468_network).accepts d := by
  change dataOK d
  refine ⟨by decide,by decide,by norm_num [d,q468_data],?_,?_,?_,inj,hl,nondeg,
    fits,dual,best,?_,tuned⟩
  · intro i
    norm_num [d,q468_data]
  · intro i j
    change 0 ≤ q468_theta i j ∧ q468_theta i j ≤ 1
    unfold q468_theta
    split <;> split <;> norm_num
  · intro i j k l _
    change q468_theta k l < 1
    unfold q468_theta
    split <;> split <;> norm_num
  · intro k l s hs
    simp only [d,q468_data,dif_pos hs]
    exact Finset.min'_mem _ _

end Exact468
#print axioms Exact468.full
