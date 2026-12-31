import Submission
import PlanGraph
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph MeasureTheory Classical
open scoped BigOperators
namespace IdleRoute
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
abbrev q : Parameter := ⟨1,3,0⟩
def d : Input q :=
  ⟨{2},∅,{0,1},fun _ t => if t.val=0 then {0} else {1},fun _ _ => {1},
   fun _ _ _ => true,fun _ => {1},fun _ => {∅},fun _ => 1,fun _ => 1,fun _ _ => 0,
   fun i j => if i=j then 0 else 1,fun _ i j => if i=j then 0 else 1,fun _ => 0,fun _ => 0,fun _ => 10,fun _ => 1,
   fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,
   fun _ _ _ => 0,1,Measure.dirac (fun _ _ => 0),Measure.dirac 0,inferInstance⟩
def x : Plan q :=
  ⟨fun _ _ _ _ => false,fun _ _ _ => false,fun _ _ => false,fun _ => ∅,fun _ _ => none,
    fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0,0,0⟩
theorem legalData : (model q).accepts d := by
  have it : Integrable (fun z : ℝ => z) (Measure.dirac (0:ℝ)) := by
    apply (integrable_const (0:ℝ)).congr
    simp [Filter.EventuallyEq,ae_dirac_eq]
  have marg (i : Node q) (t : Day q) :
      Measure.map (fun ξ : Errors q => ξ i t) (Measure.dirac (fun _ _ => (0:ℝ))) = Measure.dirac 0 :=
    Measure.map_dirac ((measurable_pi_apply t).comp (measurable_pi_apply i)) _
  change domain d
  refine ⟨by decide,⟨0,by decide⟩,by decide,by decide,fun _ _ => rfl,?_,by norm_num [d],
    le_rfl,?_,?_,it,?_,fun i _ t => marg i t,?_⟩
  · intro i _
    refine ⟨by norm_num [d],?_⟩
    intro z hz
    simp only [d,Finset.mem_singleton] at hz
    subst z; norm_num [d]
  · simp [d]
  · simp [d]
  · simp [d]
  · intro k t
    have a : t = 0 := by change (t : Fin 1) = 0; exact @Subsingleton.elim (Fin 1) (by infer_instance) _ _
    subst t
    have hk : k = 0 := by change (k : Fin 1) = 0; exact @Subsingleton.elim (Fin 1) (by infer_instance) _ _
    subst k
    refine ⟨by decide,by decide,by decide,⟨1,by decide⟩,?_⟩
    norm_num [d]
theorem allowed : (model q).feasible d x := by
  refine ⟨le_rfl,le_rfl,?_,?_⟩
  · intro i _
    dsimp only [stock,level,x,d,q]
    norm_num [bit,Truck,Day,Clock,Fin.forall_fin_succ,Fin.sum_univ_one]
  · intro k
    refine ⟨by simp [x],by simp [x],?_⟩
    intro t
    have ht : t = 0 := by change (t : Fin 1) = 0; exact @Subsingleton.elim (Fin 1) (by infer_instance) _ _
    subst t
    dsimp only [route,hours,outgoing,incoming,bit,d,x]
    simp
theorem impossible (y : (submitted q).Raw d) (hy : (submitted q).feasible d y)
    (h : (submitted q).observe d y = x) : False := by
  have b := (hy.2.2.1 0 0).1
  change y.1 = x at h
  rw [h] at b
  simp [d,x] at b
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model q) (b:=submitted q) d x legalData allowed ?_ (h q)
  rintro ⟨y,hy,hp,_⟩
  exact impossible y hy hp
end
end IdleRoute
#print axioms IdleRoute.legalData
#print axioms IdleRoute.allowed
#print axioms IdleRoute.impossible
#print axioms IdleRoute.separation
