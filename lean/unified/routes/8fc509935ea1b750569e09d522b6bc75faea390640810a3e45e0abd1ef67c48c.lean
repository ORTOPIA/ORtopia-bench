import Proof
-- status: counter
-- scope: 一天一个病种、一区域。新转诊量为零或二各半，均值一，状态上界一。参考按均值校准可行，冻结提交额外逐支持点限制，排除该实例。若题目要求状态上界覆盖全部到达则属于输入边界差异。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open CompleteCareAction
open scoped BigOperators
noncomputable section
open Care Classical
attribute [local instance] Classical.propDecidable
abbrev par : Parameter := ⟨1,1,0,fun _=>0⟩
def mass (n : ℕ) : ℝ := (if n=0 then 1/2 else 0)+(if n=2 then 1/2 else 0)
def state : State par := ⟨fun _ _ _ _=>0,fun _ _=>1⟩
def act : Action par := ⟨fun _ _=>1,fun _ _=>0,fun _ _ _=>0,fun _ _=>false,fun _=>false,fun _=>0,0,0,0⟩
def dX : Input par := ⟨fun _=>1,fun _=>1,fun _ _ _ _=>0,fun _ _=>1,state,fun _=>1,fun _ _=>1,
    fun _ _=>mass,fun _ _=>0,1,0,4,0,0,0,0,0,0⟩
def vals : Prices par := ⟨0,fun _ _ _ _=>0,fun _ _=>0⟩
def weight (z : Pair par) : ℝ := if z=(state,act) then 1 else 0
def result : Result par := ⟨weight,vals,act⟩
theorem mid : HasSum mass 1 := by
  convert (hasSum_ite_eq (0:ℕ) ((1:ℝ)/2)).add (hasSum_ite_eq (2:ℕ) ((1:ℝ)/2)) using 1
  norm_num
theorem means : HasSum (fun n : ℕ => (n:ℝ)*mass n) 1 := by
  convert hasSum_ite_eq (2:ℕ) (1:ℝ) using 1
  funext n
  by_cases h : n=0
  · subst n; norm_num [mass]
  · by_cases e : n=2
    · subst n;norm_num [mass]
    · simp [mass,e,h]
theorem stock : stockOK dX state := by simp [stockOK,state,dX]
theorem action : actOK dX state act := by
  norm_num [actOK,dX,state,act,today,bit]
theorem accepted : (gold par).accepts dX := by
  refine ⟨stock,by decide,by decide,by norm_num[dX],by norm_num[dX],le_rfl,
    fun _ _ => le_rfl,⟨0,rfl⟩,fun k => ⟨Nat.zero_lt_one,le_rfl,Nat.zero_lt_one,le_rfl,zero_le_one,?_,?_,?_⟩⟩
  · change (∑ _ : Fin 1, (1:ℝ))=1
    simp
  · intro j
    exact ⟨zero_le_one,fun e => False.elim (e (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)))⟩
  · intro l
    refine ⟨by norm_num[dX],?_,mid.summable,mid.tsum_eq,means.summable⟩
    intro n;change 0≤mass n
    unfold mass;split_ifs <;> norm_num
theorem atomSum (f : Pair par → ℝ) : HasSum (fun z => weight z * f z) (f (state,act)) := by
  convert hasSum_ite_eq (state,act) (f (state,act)) using 1
  funext z;by_cases e : z=(state,act) <;> simp [weight,e]
theorem weights : weightsOK dX weight := by
  have h : HasSum weight 1 := hasSum_ite_eq _ _
  refine ⟨?_,h.summable,(atomSum _).summable,?_,?_,?_⟩
  · intro z
    by_cases e : z=(state,act)
    · subst z;exact ⟨by simp [weight],fun _=>⟨stock,action⟩⟩
    · simp [weight,e]
  · norm_num [h.tsum_eq,dX]
  · intro t k l j
    have q := atomSum (fun z=>dx dX z t k l j)
    refine ⟨q.summable,?_⟩
    rw [q.tsum_eq];simp [target,dx,state,dX]
  · intro k l
    have q := atomSum (fun z=>dy dX z k l)
    refine ⟨q.summable,?_⟩
    rw [q.tsum_eq]
    have a : arrival dX k l=1 := means.tsum_eq
    rw [a]
    simp [dy,state,dX]
theorem price : pricesOK dX vals := by simp [pricesOK,dX,vals,immediate]
theorem yes : (gold par).feasible dX result := by
  have eq : calibration dX weight = dualScore dX vals := by simp [calibration,immediate,dX,dualScore,vals]
  refine ⟨weights,fun b h => eq.le.trans (weak h price),price,
    fun v h => (weak weights h).trans eq.le,action,?_⟩
  intro a _
  simp [score,result,immediate,dX]
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro e
  obtain ⟨x,hx,_,_⟩ := ((e par).2 dX accepted result _).mp ⟨_,yes,rfl,rfl⟩
  have c := ((verbatim dX x).1.mp hx).2.2.2.2.1.1 0 0 2 (by norm_num [dX,mass])
  norm_num [dX] at c
theorem R14separation :
    (WholeReference.model par).accepts dX ∧
    (∃ y, (WholeReference.model par).feasible dX y) ∧
    ¬ (∃ x, (submitted par).feasible dX x) := by
  refine ⟨accepted,⟨result,yes⟩,?_⟩
  rintro ⟨x,hx⟩
  have c := ((verbatim dX x).1.mp hx).2.2.2.2.1.1 0 0 2 (by norm_num [dX,mass])
  norm_num [dX] at c
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

