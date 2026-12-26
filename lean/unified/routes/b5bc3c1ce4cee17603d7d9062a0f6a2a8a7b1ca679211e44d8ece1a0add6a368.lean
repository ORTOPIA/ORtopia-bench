import Proof
-- counter 独立零需求的真实概率下，首日需求等于 2 的零测路径报价超容量。参考只要求几乎处处，提交要求全部非负路径，计划逐点图有差异。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open MeasureTheory Set WholeReference
open scoped BigOperators
namespace WaterGap
def w : Path := fun _ => 0
def d : Data := ⟨Measure.dirac w,Measure.dirac 0,1,2,1,1,1,0,fun _ => 0,0,0⟩
def x : Policy := ⟨fun n z => (true,if h : 0 < n then z ⟨0,h⟩ else 0)⟩
theorem accepted : valid d := by
  refine ⟨by simp [d],by simp [d],by simp [d,Measure.dirac_apply],?_,by decide,by decide,
    le_rfl,zero_le_one,zero_le_one,zero_le_one,zero_le_one,le_rfl,zero_lt_one,
    fun _ _ => le_rfl,fun _ _ _ _ _ => le_rfl⟩
  intro t E hm
  by_cases h : ∀ j ∈ t, (0:ℝ) ∈ E j
  · have e : w ∈ {a : Path | ∀ j ∈ t, a j ∈ E j} := h
    simp only [d,Measure.dirac_apply,indicator_of_mem e,Pi.one_apply]
    exact (Finset.prod_eq_one (fun i hi => by simp [h i hi])).symm
  · have e : w ∉ {a : Path | ∀ j ∈ t, a j ∈ E j} := h
    push_neg at h
    obtain ⟨j,hj,z⟩ := h
    simp only [d,Measure.dirac_apply,indicator_of_not_mem e]
    exact (Finset.prod_eq_zero hj (by simp [z])).symm
theorem action (i : Nat) : act x w i = (true,0) := by
  simp [act,x,w]
theorem stocks (i : Nat) : stock d x w i = (0,if i=0 then 0 else 1) := by
  cases i <;> simp [stock,d,action,w,act,x]
theorem feasible : (gold ()).feasible d x := by
  constructor
  · intro n
    by_cases h : 0<n
    · simpa only [x,dif_pos h] using
        (measurable_const (a:=true)).prod_mk (measurable_pi_apply (⟨0,h⟩ : Fin n))
    · simp only [x,dif_neg h];exact measurable_const
  · intro n
    rw [show d.paths = Measure.dirac w from rfl, ae_iff, Measure.dirac_apply]
    apply Set.indicator_of_not_mem
    exact fun nh => nh (by
      rw [stocks,action]
      simp [d]
      split <;> decide)
end WaterGap
open WaterGap
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,eq,_⟩ := ((h ()).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y.1 = x at eq
  have bound := (hy.2.2.2.2.1 (fun _ => 2) (fun _ => by norm_num) 1).2.1
  rw [eq] at bound
  norm_num [x,d] at bound
end
#print axioms R14result
#check R14result
