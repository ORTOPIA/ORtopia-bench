import Bound
import Fragment
open WholeReference
set_option autoImplicit false
noncomputable section
-- MAP: 保留任意合法深度和任意隐藏树。参考的单节点、单人、单车输入可达费用2。以同一输入的有效概率树为原稿数据提升，计划和目标照原投影。
-- ROWS: tree,prob,depth,levels
-- CAVEAT: prob 末项按明文全局量词也包括叶节点。如果改成仅非叶节点，结论不适用。输入域差异单独核验。
abbrev P484Model := ModelJudge.Model (Input p484Par) (Plan p484Par) (Value p484Par)
structure OriginalTree484 where
  m : ℕ
  last : ℕ
  root : Fin (m+1)
  depth : Fin (m+1) → ℕ
  children : Fin (m+1) → Finset (Fin (m+1))
  mass : Fin (m+1) → ℝ
  base : depth root = 0
  step : ∀ n c, c ∈ children n → depth c = depth n + 1
  stop : ∀ n, depth n = last → children n = ∅
  probRoot : mass root = 1
  probAll : ∀ n, (∑ c in children n, mass c) = mass n

theorem noTree484 (t : OriginalTree484) : False :=
  p484ProbabilityImpossible t.last
    ⟨t.m,t.root,t.depth,t.children,t.mass,t.base,t.step,t.stop,t.probRoot,t.probAll⟩

def p484Candidate (m : P484Model) : P484Model where
  Raw := fun d => OriginalTree484 × m.Raw d
  accepts := fun d => Nonempty OriginalTree484 ∧ m.accepts d
  feasible := fun d x => m.feasible d x.2
  observe := fun d x => m.observe d x.2
  value := fun d x => m.value d x.2
  sense := indexedSheet.sense

theorem differentDomain484 (m : P484Model) :
    (WholeReference.model p484Par).accepts (p484Data 1) ∧
    ¬ (p484Candidate m).accepts (p484Data 1) :=
  ⟨p484Accepted 1, fun h => h.1.elim noTree484⟩

theorem strictResult : ∀ m : P484Model, ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p484Par)
    (p484Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  intro h
  obtain ⟨x, _⟩ := (h.2 _ (p484Accepted 1) _ _).mp p484ReachTwo
  exact noTree484 x.1
end
#print axioms differentDomain484
#print axioms strictResult
