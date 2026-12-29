import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,1,fun _ => 1⟩
def inst : Input P := ⟨fun _ => 1,fun _ => 2,fun _ => 0,fun _ => 2,fun _ => 0,
  fun _ _ => 1, fun _ _ => 1,fun _ _ _ _ => 1,1,1,
  fun _ _ _ => 1,fun _ _ _ => 1,1⟩
def X : Plan P := ⟨fun _ _ _ => 1,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,0,fun i _ => if i = 0 then 1 else 0⟩
def trial (v : ℝ) : (submitted P).Raw inst := ⟨X,v⟩
theorem usable (v : ℝ) (h : 0 ≤ v) (hs : 1 ≤ v*v) :
    (submitted P).feasible inst (trial v) := by
  unfold trial submitted
  norm_num [P,X,inst,h,hs]
  have h2 : (2:Fin 6) ≠ 0 := by decide
  have h3 : (3:Fin 6) ≠ 0 := by decide
  have h4 : (4:Fin 6) ≠ 0 := by decide
  have h5 : (5:Fin 6) ≠ 0 := by decide
  have paths (i : Fin P.odPairs) : P.paths i = 1 := rfl
  norm_num [paths,h2,h3,h4,h5,P]

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  have val (v : ℝ) (h : 0 ≤ v) (hs : 1 ≤ v*v) : (model P).value inst X = 1+v := by
    have hr : PlanGraph.Reachable (submitted P) inst X (1+v) :=
      ⟨trial v,usable v h hs,rfl,by unfold trial submitted; norm_num [X,P,inst]⟩
    have hd : (model P).accepts inst := by norm_num [model,inst]
    obtain ⟨y,_,hx,hv⟩ := ((he P).2 inst hd X (1+v)).mpr hr
    change y = X at hx
    subst y
    exact hv
  have hn := (val 1 (by norm_num) (by norm_num)).symm.trans (val 2 (by norm_num) (by norm_num))
  norm_num at hn

#print axioms verified
