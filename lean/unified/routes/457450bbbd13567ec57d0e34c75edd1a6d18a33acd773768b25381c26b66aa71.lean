import Proof
-- counter 公开参考允许终点等待时间为正，无出弧不收费；提交固定为零。该差异只说明逐点图不同。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open WholeReference
namespace LastStop
abbrev q : GParam := ⟨0,1,0⟩
def d : Input q := ⟨∅,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 1,1,1,1,1,0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,
  0,0,0,0,0,0,0,1,fun _ => 2⟩
def a : Plan q := ⟨fun _ i j => decide (i = depot ∧ j = terminal),
  fun _ _ _ => false,fun _ _ _ => false,fun _ _ => false,fun _ => false,
  fun _ _ i => if i = terminal then 1 else 0⟩
def x : Decision q := ⟨a,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
  fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => false,fun _ _ => false,fun _ _ _ => false⟩
theorem none (i : Node q) : ¬cust i := by
  intro c
  have z : (0:ℕ) < i.val := Nat.pos_of_ne_zero (fun h => c.1 (Fin.ext h))
  have j : i.val ≠ 1 := fun h => c.2 (Fin.ext h)
  have b : i.val < 2 := i.isLt
  omega
theorem accepted : (gold q).accepts d := by
  norm_num [gold,model,d]
theorem sum2 (f : Node q → ℝ) : (∑ i, f i) = f depot + f terminal :=
  Fin.sum_univ_two f
theorem routes : routing d a := by
  refine ⟨?_,fun _ _ _ => rfl,?_,fun i hi => (none i hi).elim⟩
  · intro k i j n
    refine ⟨?_,rfl,rfl⟩
    have h : ¬(i = depot ∧ j = terminal) := by
      rintro ⟨rfl,rfl⟩
      exact n ⟨by decide,by decide,by decide⟩
    simp [a]; exact fun x y => h ⟨x,y⟩
  intro k
  refine ⟨?_,?_,?_⟩
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> refine ⟨?_,?_,fun i hi => (none i hi).elim⟩ <;>
      simp only [outFlow,inFlow,sum2] <;> norm_num [a,q,bit,depot,terminal,Fin.ext_iff]
  · norm_num [q,a,d,bit,sum2,depot,terminal,Fin.ext_iff]
  · norm_num [d]
theorem feasible : (gold q).feasible d x := by
  refine ⟨routes,?_,?_,?_,?_⟩
  · intro k
    simp [resources,box,d,x,fliesOut,outFlow,a,bit]
  · intro s k i j hij
    simp [timing,d,x,a,hij.1,within]
  · intro s i
    simp [serviceTime,x,none i,d,a]
    split <;> norm_num
  · intro s k
    simp [endDay,x,d]
end LastStop
open LastStop
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,eq,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y.1 = a at eq
  have bad := ((hy.1 (0 : Pair q) terminal).2.2 0).1
  rw [eq] at bad
  norm_num [a,terminal] at bad
end
#print axioms R14result
#check R14result
