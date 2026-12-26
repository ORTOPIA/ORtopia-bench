import Proof
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Data.Real.Cardinality
-- counter 原接口要求控制联合可测。退化布朗噪声、零状态使漂移与成本均为零，提交的逐时可测控制可非联合可测。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open BrownianQueue
namespace NonJoint
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators Cardinal

theorem notBorel : ∃ s : Set ℝ≥0, ¬MeasurableSet s := by
  by_contra! h
  obtain ⟨s,hs,gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α:=ℝ≥0)
  have le : Cardinal.mk s ≤ 𝔠 := by
    exact (Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype).trans Cardinal.aleph0_le_continuum
  have a := MeasurableSpace.cardinal_measurableSet_le_continuum le
  have b : Cardinal.mk ℝ≥0 = 𝔠 := by
    exact Cardinal.mk_Ici_real 0
  have e : @MeasurableSet ℝ≥0 (MeasurableSpace.generateFrom s) = @MeasurableSet ℝ≥0 inferInstance :=
    congrArg (fun σ => @MeasurableSet ℝ≥0 σ) gen.symm
  rw [e] at a
  have c : {t : Set ℝ≥0 | MeasurableSet t} = univ := eq_univ_of_forall h
  rw [c,Cardinal.mk_univ,Cardinal.mk_set,b] at a
  exact (Cardinal.cantor 𝔠).not_le a

abbrev q : GParam := ⟨2,1,Unit,⊤⟩
def d : Input q := ⟨Measure.dirac (),fun _ _ _ => 0,fun _ => 0,fun _ => 1,
  fun _ _ => 0,fun _ _ => 1,fun _ _ => 1,fun _ _ => 2,fun _ _ => 2,
  fun _ _ => 0,fun _ _ => 0,fun n _ _ => (n:ℝ)+1,
  fun _ _ _ => 2,fun _ _ _ => 2,1/2,1,2⟩
theorem coeff : coefficients d := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k;norm_num [d,q,K]
  · norm_num [d,q,K]
  · intro k l
    have e : k=l := Subsingleton.elim _ _
    subst l
    refine ⟨fun _ => le_rfl,Relation.ReflTransGen.refl,?_,?_⟩ <;>
      norm_num [d,q,K]
  · norm_num [load,avg,d,q,I,K,Fin.sum_univ_two]
  · norm_num [d]
  intro i k
  refine ⟨zero_lt_one,by norm_num [d],by norm_num [d],?_,?_,tendsto_const_nhds,
    tendsto_const_nhds,?_,?_⟩
  · intro n;norm_num [d];positivity
  · have e : (fun n : Nat => d.arrN n i k / ((n:ℝ)+1)) = (fun _ => d.arr i k) := by
      funext n; exact div_self (by change (n:ℝ)+1≠0;positivity)
    rw [e];exact tendsto_const_nhds
  · simp only [d,mul_one,sub_self,mul_zero]
    exact tendsto_const_nhds
  · simp only [d,sub_self,mul_zero]
    exact tendsto_const_nhds
theorem noCov (i j : I q) : cov d i j = 0 := by
  norm_num [cov,theta,d,q,K]
theorem prob : brownian d := by
  refine ⟨?_,?_,fun t => measurable_const,?_,fun i j => (noCov i j).trans (noCov j i).symm,
    ?_,?_,?_⟩
  · simp [d]
  · intro e h;exact True.intro
  · exact ae_of_all _ (fun w => ⟨rfl,continuous_const⟩)
  · intro a;simp [noCov]
  · intro s t h e he v hv
    dsimp only [d]
    by_cases a : (fun _ : I q => (0:ℝ)) ∈ v
    · simp [a]
    · simp [a]
  intro s t h a
  simp only [noCov,mul_zero,zero_mul,Finset.sum_const_zero,Real.toNNReal_zero,
    gaussianReal_zero_var]
  simp [d,Measure.map_const]
theorem ok : (gold q).accepts d := ⟨by decide,by decide,zero_lt_one,
    by norm_num [d],coeff,prob⟩
def control (s : Set ℝ≥0) : Process q := fun t _ i =>
  if i = 0 then (if t ∈ s then 1 else 0) else (if t ∈ s then 0 else 1)
theorem notJoint (s : Set ℝ≥0) (hs : ¬MeasurableSet s) :
    ¬Measurable (Function.uncurry (control s)) := by
  intro h
  have g : Measurable (fun t : ℝ≥0 => control s t () 0) :=
    (measurable_pi_apply (π:=fun _ : I q => ℝ) (0:I q)).comp (h.comp (measurable_id.prod_mk (measurable_const (a:=()))))
  have e : s = (fun t : ℝ≥0 => control s t () 0) ⁻¹' {1} := by
    ext t;by_cases he : t ∈ s <;> simp [control,he]
  apply hs
  rw [e]
  exact g (measurableSet_singleton _)

def z : Process q := fun _ _ _ => 0
theorem feasible (s : Set ℝ≥0) : (submitted q).feasible d (control s,z) := by
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · intro t
    refine ⟨fun i => ⟨measurable_const,?_⟩,?_⟩
    · intro w;dsimp only [control];split <;> split <;> norm_num
    · intro w
      change (∑ i : Fin 2, control s t.toNNReal w i) = 1
      rw [Fin.sum_univ_two]
      by_cases e : t.toNNReal ∈ s <;> norm_num [control,e]
  · intro t u A a h
    change (d.law {w | A w ∧ ∀ i, d.noise u.toNNReal w i - d.noise t.toNNReal w i ≤ a i}).toReal =
      (d.law {w | A w}).toReal * (d.law {w | ∀ i, d.noise u.toNNReal w i - d.noise t.toNNReal w i ≤ a i}).toReal
    by_cases e : ∀ i, 0 ≤ a i <;> simp [d,e]
  · intro t i r ht B h
    by_cases h0 : 0 ≤ r
    · simpa [z,h0] using h.1.1
    · simpa [z,h0] using h.1.2.1 (fun _ => True) h.1.1
  · dsimp only [d,z]
    simp [continuous_const]
  · intro t ht
    constructor
    · dsimp only [d,z]
      norm_num
    · dsimp only [d,z]
      norm_num
end NonJoint
open NonJoint
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨s,hs⟩ := notBorel
  obtain ⟨a,ha,he,_⟩ := ((h q).2 d ok _ _).mpr ⟨_,feasible s,rfl,rfl⟩
  have hu := ha.2.1
  change a.u = NonJoint.control s at he
  rw [he] at hu
  exact notJoint s hs hu
end
#print axioms NonJoint.notBorel
#check NonJoint.notBorel
#print axioms NonJoint.ok
#check NonJoint.ok
#print axioms R14result
#check R14result
