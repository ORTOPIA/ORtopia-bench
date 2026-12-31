import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Batteries.Tactic.OpenPrivate

namespace ArcFlow
open WholeReference PlanGraph Classical
open private bit inDomain pre from WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4300
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
variable {p : Parameter}

def clear (d : Input p) (x : Plan p) : Plan p :=
  {x with flow := fun i j k => if d.arc i j then x.flow i j k else 0}

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => clear d x}

theorem retains (d : Input p) (x : Plan p) :
    (clear d x).food = x.food ∧ (clear d x).score = x.score ∧
    (clear d x).activation = x.activation ∧ (clear d x).preactivation = x.preactivation ∧
    (clear d x).active = x.active ∧
    ∀ i j, d.arc i j = true → (clear d x).flow i j = x.flow i j :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun i j e => by simp [clear,e]⟩

theorem cost (d : Input p) (x : Plan p) :
    (model p).value d (clear d x) = (submitted p).value d x := by
  dsimp only [model,submitted,clear]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases h : d.arc i j <;> simp [h]

theorem project (d : Input p) (x : Plan p) (h : (submitted p).feasible d x) :
    (model p).feasible d (clear d x) := by
  rcases h with ⟨nf,nx,salt,sugar,lim,g,nu,hub,de,cap,tr,start,layers,_,_,_,a,b,c,e,score,thr⟩
  refine ⟨?_,hub,?_,cap,?_,nu,salt,sugar,⟨fun k => ⟨nf k,lim k⟩,g⟩,thr,start,
    fun l r => ⟨layers l r,b l r,a l r,c l r,e l r⟩,score⟩
  · intro i j k
    cases eq : d.arc i j
    · simp [clear,eq]
    · simpa [clear,eq] using nx i j eq k
  · intro i k
    rw [← Finset.mul_sum]
    exact de i k
  · intro i j eq
    simpa only [(retains d x).2.2.2.2.2 i j eq] using tr i j eq

theorem recover (d : Input p) (x : Plan p) (ok : (model p).accepts d)
    (h : (model p).feasible d x) :
    (submitted p).feasible d x ∧ clear d x = x := by
  rcases h with ⟨nx,hub,de,cap,tr,nu,salt,sugar,dom,thr,start,layer,score⟩
  have same (i : From p) (j : To p) (k : K p) :
      (if d.arc i j then x.flow i j k else 0) = x.flow i j k := by
    cases e : d.arc i j
    · exact (nx i j k).2 e |>.symm
    · rfl
  have relu (l : H p) (r : UnitAt p l.succ) :
      x.activation l.succ r = max 0 (x.preactivation l r) := by
    obtain ⟨_,a,b,c,e⟩ := layer l r
    apply le_antisymm _ (max_le b a)
    cases eq : x.active l r
    · simp only [bit,eq,Bool.false_eq_true,if_false,mul_zero] at e
      exact le_trans e (le_max_left _ _)
    · simp only [bit,eq,if_true,sub_self,mul_zero,sub_zero] at c
      exact le_trans c (le_max_right _ _)
  have bounds := ok.2.2 x.activation (by rw [show x.activation 0 = x.food from funext start];exact dom)
    (fun l r => by rw [relu, (layer l r).1,max_comm])
  refine ⟨⟨fun k => (dom.1 k).1,fun i j _ k => (nx i j k).1,salt,sugar,fun k => (dom.1 k).2,
    dom.2,nu,?_,?_,?_,tr,start,fun l r => (layer l r).1,?_,relu,?_,
    fun l r => (layer l r).2.2.1,fun l r => (layer l r).2.1,fun l r => (layer l r).2.2.2.1,
    fun l r => (layer l r).2.2.2.2,score,thr⟩,?_⟩
  · simpa only [same] using hub
  · intro i k
    simpa only [Finset.mul_sum,same] using de i k
  · simpa only [same] using cap
  · intro l r
    rw [(layer l r).1]
    exact bounds l r
  · intro l r
    cases h : x.active l r <;> simp [h]
  · simp only [clear,same]

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x h
    obtain ⟨a,b⟩ := recover d x ok h
    have c := cost d x
    rw [b] at c
    exact ⟨x,a,b,c.symm⟩
  · intro d _ x h
    exact ⟨clear d x,project d x h,rfl,cost d x⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : GParam := ⟨1, 1, 1, 1, 1, 1, fun _ => 2⟩
  let d : GInput p := ⟨fun _ _ => false, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, 1, fun _ => 0, 1, fun _ _ => 0, fun _ => 0, 0, 1, fun _ => 20, fun _ _ => false, fun _ => 0, fun _ => 0, 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, 0⟩
  let x : (submitted p).Raw d := ⟨fun k => (if k.val = 0 then 5 else 20), fun _ _ _ => 1, 0, fun l k => if l.val = 0 then (if k.val = 0 then 5 else 20) else 0, fun _ _ => 0, fun _ _ => false⟩
  refine PlanGraph.candOnly (a := model p) (b := submitted p) d x
    ?_ ?_ ?_ (h p)
  · dsimp only [p, d, model]
    norm_num [pre,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    all_goals decide
  · dsimp only [p, d, x, submitted]
    all_goals try simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ]
    all_goals decide
  · rintro ⟨y, hy, hp, _⟩
    dsimp only [WholeReference.model, submitted] at hp
    subst y
    dsimp only [WholeReference.model] at hy
    have bad : (1 : ℝ) = 0 := (hy.1 (.inl 0) (.inr 0) 0).2 rfl
    exact one_ne_zero bad
end
end ArcFlow
#print axioms ArcFlow.retains
#print axioms ArcFlow.cost
#print axioms ArcFlow.project
#print axioms ArcFlow.recover
#print axioms ArcFlow.operational
#print axioms ArcFlow.separation
