import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FrozenSimplex
open BrownianQueue PlanGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5300

/- One class, one mode. At alpha=1/2 the centered drift has zero covariance.
   There are two measurable outcomes with the law concentrated at true. -/
abbrev q : Parameter := ⟨1,1,Bool,inferInstance⟩
def data : Input q where
  law := Measure.dirac true
  noise := fun _ _ _ => 0
  initial := fun _ => 0
  pi := fun _ => 1
  gen := fun _ _ => 0
  inverse := fun _ _ => 1
  arr := fun _ _ => 1
  srv := fun _ _ => 1
  abd := fun _ _ => 1
  hatArr := fun _ _ => 0
  hatSrv := fun _ _ => 0
  arrN := fun n _ _ => (n:ℝ)+1
  srvN := fun _ _ _ => 1
  abdN := fun _ _ _ => 1
  alpha := 1/2
  charge := 1
  power := 1

theorem rates : coefficients data := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [data]
  · norm_num [data,K,q]
  · intro i j
    have h : i=j := Subsingleton.elim _ _
    subst j
    refine ⟨fun _ => le_rfl,Relation.ReflTransGen.refl,?_,?_⟩ <;> norm_num [data,q,K]
  · norm_num [load,avg,data,q,I,K]
  · norm_num [data]
  · intro i k
    have pos (n : Nat) : 0 < (n:ℝ)+1 := by positivity
    simp [data,fun n => (pos n).le,fun n => (pos n).ne',tendsto_const_nhds]

theorem zeroCov (i j : I q) : cov data i j = 0 := by
  norm_num [cov,theta,load,avg,data,q,I,K]

theorem noise : brownian data := by
  refine ⟨by simp [data],?_,fun _ => measurable_const,?_,?_,?_,?_,?_⟩
  · intro e _
    exact Set.to_countable e |>.measurableSet
  · exact Filter.eventually_of_forall (fun _ => ⟨rfl,continuous_const⟩)
  · simp [zeroCov]
  · simp [zeroCov]
  · intro s t _ e _ v _
    by_cases h : (0 : V q) ∈ v
    · simp [data,show (fun _ : I q => (0:ℝ)) = (0:V q) from rfl,h,Set.indicator]
      split
      · rename_i g
        exact (if_pos g.1).symm
      · rename_i g
        exact (if_neg (fun h => g ⟨h,Or.inr rfl⟩)).symm
    · simp [data,show (fun _ : I q => (0:ℝ)) = (0:V q) from rfl,h]
  · intro s t _ a
    simp only [zeroCov,mul_zero,Finset.sum_const_zero,Real.toNNReal_zero,gaussianReal_zero_var]
    simp [data,Measure.map_dirac]

theorem admissible : (WholeReference.model q).accepts data :=
  ⟨by decide,by decide,by norm_num [data],le_rfl,rates,noise⟩

def control : Process q := fun _ w _ => if w then 1 else 0
def witness : (submitted q).Raw data := ⟨control,fun _ _ _ => 0⟩

theorem candidate : (submitted q).feasible data witness := by
  dsimp only [submitted,data,witness,control,q]
  refine ⟨?_,?_,?_,⟨measurable_const,?_⟩,?_⟩
  · intro _
    norm_num [lintegral_dirac]
  · exact (measurable_of_countable (fun w : Bool => fun _ : Fin 1 => if w then (1:ℝ) else 0)).comp measurable_snd
  · intro s t _ a n ts _ r u
    simp
  · norm_num [lintegral_dirac,continuous_const]
  · intro _ t
    norm_num [lintegral_dirac,integrable_zero]

theorem separate : ¬ Equivalent (WholeReference.model q) (submitted q) := by
  apply candOnly (a:=WholeReference.model q) (b:=submitted q) data witness admissible candidate
  rintro ⟨y,hy,hp,_⟩
  change y.u = control at hp
  have g := (hy.2.2.1 0 false).2
  rw [hp] at g
  norm_num [control] at g
end
end FrozenSimplex
#print axioms FrozenSimplex.rates
#print axioms FrozenSimplex.zeroCov
#print axioms FrozenSimplex.noise
#print axioms FrozenSimplex.admissible
#print axioms FrozenSimplex.candidate
#print axioms FrozenSimplex.separate

theorem FrozenSimplex.notEquivalent : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => FrozenSimplex.separate (h _)
#print axioms FrozenSimplex.notEquivalent
