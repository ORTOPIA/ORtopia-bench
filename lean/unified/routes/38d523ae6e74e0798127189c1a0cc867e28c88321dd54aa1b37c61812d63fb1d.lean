-- counter
-- 参考取截断历史，冻结的提交表达式取整条路径。确定性单路径、第二期坐标 1、首期约束读取该坐标。只分离公开输入下不同的读数约定。 并证可行集非空性分离。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open MeasureTheory
open private WholeReference.past WholeReference.localSet WholeReference.stage WholeReference.policy
  WholeReference.feasiblePolicy WholeReference.total WholeReference.measurableData from WholeReference
namespace Small
abbrev p : GParam := ⟨1,fun _=>1,fun _=>0,fun _=>0,fun _=>0,fun _=>1⟩
def w : Path p := fun _ _=>1
def d : Input p := ⟨Measure.dirac w,{w},fun _ _ _=>0,fun _ _ _=>0,
  fun t o _ => if t=0 then o 1 0 else 0,fun _ _ _ _=>0,fun _ _ _ _ _=>0,fun _ _ _ _=>0⟩
def x : Plan p := ⟨fun _ _ _=>0⟩
lemma mini (t : T p) (o : Path p) (r : Fin (p.rows t)) :
    d.minimum t (WholeReference.past t o) r = 0 := by
  by_cases a:t=0
  · subst t
    simp [d,WholeReference.past, show ¬ ((1:T p) ≤ 0) by decide]
  simp [d,a]
lemma localAll (t : T p) (o : Path p) : WholeReference.localSet d t o = Set.univ := by
  ext q
  simp [WholeReference.localSet,mini]
lemma stg (t : T p) (o : Path p) (y : (s:T p)→D p s) (v:D p t) : WholeReference.stage d o y t v := by
  simp [WholeReference.stage,localAll]
lemma hd : (model p).accepts d := by
  refine ⟨by dsimp [d]; infer_instance, rfl, fun _=> le_rfl, ?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun _ _ i=>Fin.elim0 i,
      fun r=>⟨by simp_rw [mini]; exact measurable_const,fun i=>Fin.elim0 i⟩⟩
  · intro o
    change o ∈ ({w}:Set (Path p)) ↔ _
    constructor
    · rintro (rfl: o = w) U ho hw
      simp [d,Measure.dirac_apply' _ ho.measurableSet,hw]
    · contrapose!
      intro ne
      refine ⟨{w}ᶜ,isClosed_singleton.isOpen_compl,ne,?_⟩
      simp [d,Measure.dirac_apply]
  · intro o ho i
    change o = w at ho
    rw [ho]; rfl
  · intro t
    simp_rw [localAll]
    have h : IsCompact (Set.univ : Set (D p t)) := Set.Subsingleton.isCompact (fun _ _ _ _ => Subsingleton.elim _ _)
    exact ⟨Filter.eventually_of_forall fun _=>h,by dsimp [d]; exact integrable_const _⟩
  · exact fun o _ t y _=>⟨fun _=>0,stg t o y _⟩
  · intro u hu
    have z : WholeReference.total d u = fun _=> (0:ℝ) := by funext o; simp [WholeReference.total,d,p]
    rw [z]; dsimp [d]; exact integrable_const _
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · exact hd
  · refine ⟨fun t=>⟨fun o=>rfl,fun i=>Fin.elim0 i⟩, Filter.eventually_of_forall ?_⟩
    exact fun o t=>stg t o _ _
  · rintro ⟨y,h,e,v⟩
    have h1 := h.2.2.1
    change (∫ o, _ ∂(Measure.dirac w)) = (1:ℝ) at h1
    rw [integral_dirac] at h1
    split at h1
    · rename_i H
      have a := (H.2 0).2.1 0
      norm_num [d,w,p] at a
    · norm_num at h1
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · exact hd
  · refine ⟨fun t=>⟨fun o=>rfl,fun i=>Fin.elim0 i⟩, Filter.eventually_of_forall ?_⟩
    exact fun o t=>stg t o _ _
  · rintro ⟨y,h⟩
    have h1 := h.2.2.1
    change (∫ o, _ ∂(Measure.dirac w)) = (1:ℝ) at h1
    rw [integral_dirac] at h1
    split at h1
    · rename_i H
      have a := (H.2 0).2.1 0
      norm_num [d,w,p] at a
    · norm_num at h1

end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
