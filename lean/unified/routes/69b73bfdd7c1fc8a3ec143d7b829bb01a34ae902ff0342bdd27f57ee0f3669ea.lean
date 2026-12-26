import Proof
-- status: counter
-- scope: 参考接口允许最小绿灯为负。无车情况下最后相位负时长使提交周期为负，参考不允许。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Traffic
abbrev par : Parameter := ⟨1,0,0⟩
def dataX : Input par :=
  ⟨fun _ => 0,fun _ => 2,fun _ => 1,fun _ _ => 0,fun i => if i.val<4 then 0 else 4,
   fun _ => 0,fun _ => 0,-1,1,fun _ => false,fun _ => false,fun _ => false,
   fun _ => ∅,fun _ => ∅,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
   1,1,1,1,1,1,1,1,1,1,1,1,1,
   fun _ _ => ∅,fun _ _ => none,fun _ _ => none,fun _ => ∅,fun _ => ∅,fun _ => 0,fun _ => 1,
   fun _ _ => false,fun _ _ => false,fun _ _ => false⟩
def plan : Plan par := ⟨fun i => if i.val=3 ∨ i.val=7 then -1 else 0,fun _ => 1,fun _ => 0⟩
def z : Decision par := ⟨plan,fun _ => false,fun _ => false⟩
theorem validX : (model par).accepts dataX := by
  refine ⟨?_,by norm_num[dataX],by norm_num[dataX],by norm_num[dataX],by norm_num[dataX],by norm_num[dataX],
    by norm_num[dataX],by norm_num[dataX],fun v => Fin.elim0 v⟩
  change ∀ i : Fin 8, ((if i.val<4 then (0 : Phase) else 4).val/4=i.val/4) ∧
    ∀ j : Fin 8, j.val/4=i.val/4 → (if i.val<4 then (0 : Phase) else 4)=(if j.val<4 then (0 : Phase) else 4)
  decide
theorem yes : (submitted par).feasible dataX (pack z (fun _ => 0) (fun _ => 0)) := by
  dsimp only [submitted,pack]
  refine ⟨?_,?_,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,
    fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,?_,fun v => Fin.elim0 v,
    fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v⟩
  · norm_num [z,plan,Fin.sum_univ_succ,Fin.isValue]
  · change form dataX plan (fun _ => 0) (fun _ => 0)
    have aux : ∀ i j : Phase,dataX.currentGreen j=dataX.currentGreen i ∧ j≠dataX.currentGreen i ∧
             delta (dataX.currentGreen i) j < delta (dataX.currentGreen i) i → ¬ (j.val=3 ∨ j.val=7) := by
      change ∀ i j : Fin 8, dataX.currentGreen j=dataX.currentGreen i ∧ j≠dataX.currentGreen i ∧
             delta (dataX.currentGreen i) j < delta (dataX.currentGreen i) i → ¬ (j.val=3 ∨ j.val=7)
      decide
    intro i
    refine ⟨?_,le_rfl,le_rfl,?_,?_⟩
    · dsimp [plan,dataX]; split_ifs <;> norm_num
    · split_ifs with h
      · have he : ¬ (i.val=3 ∨ i.val=7) := by
          have he := congrArg Fin.val h
          dsimp only [dataX] at he
          split_ifs at he <;> simp only [show (4:Fin 8).val=4 from rfl,Fin.val_zero] at he <;> omega
        simp [dataX,plan,he]
      · rfl
    · split_ifs
      · rfl
      · have hz (j : Phase) :
           (if dataX.currentGreen j=dataX.currentGreen i ∧ j≠dataX.currentGreen i ∧
             delta (dataX.currentGreen i) j < delta (dataX.currentGreen i) i then plan.duration j else 0) = 0 := by
          split_ifs with h
          · exact if_neg (aux i j h)
          · rfl
        simp only [hz,Finset.sum_const_zero,show ∀ i,dataX.loss i=0 from fun i => rfl,add_zero]
  · simp only [ge_iff_le,Nat.zero_le,true_and]
    exact fun v => Fin.elim0 v
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro eq
  obtain ⟨x,h,hp,_⟩ := ((eq par).2 dataX validX plan _).mpr ⟨_,yes,rfl,rfl⟩
  change x.toPlan=plan at hp
  have n := h.1.1
  rw [hp] at n
  norm_num [cycle,plan,Phase,Fin.sum_univ_succ,Fin.isValue] at n
def allNeg : Input par := {dataX with elapsed := fun _ => -9, maxGreen := -1}
def badPlan : Plan par := {plan with duration := fun _ => -1}
def badZ : Decision par := ⟨badPlan,fun _ => false,fun _ => false⟩
def greenTime (i : Phase) : ℝ := if i=allNeg.currentGreen i then 8 else 0
def partTime (i j : Phase) : ℝ :=
  if allNeg.currentGreen j=allNeg.currentGreen i ∧ j ≠ allNeg.currentGreen i ∧
     delta (allNeg.currentGreen i) j < delta (allNeg.currentGreen i) i then -1 else 0
def redTime (i : Phase) : ℝ := if ¬i=allNeg.currentGreen i then
  greenTime (allNeg.currentGreen i)+allNeg.loss (allNeg.currentGreen i)+∑ j,partTime i j else 0
theorem yesNeg : (submitted par).feasible allNeg (pack badZ greenTime redTime) := by
  dsimp only [submitted,pack]
  refine ⟨?_,?_,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,
    fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,?_,fun v => Fin.elim0 v,
    fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v,fun v => Fin.elim0 v⟩
  · norm_num [badZ,badPlan,Fin.sum_univ_succ,Fin.isValue]
  · change form allNeg badPlan greenTime redTime
    intro i
    refine ⟨⟨le_rfl,le_rfl⟩,?_,?_,?_,rfl⟩
    · unfold greenTime; split_ifs <;> norm_num
    · have g : greenTime (allNeg.currentGreen i)=8 := by
        apply if_pos
        have e := (validX.1 i).1
        exact (validX.1 i).2 _ e
      have b : ∑ _j : Phase, (-1:ℝ) ≤ ∑ j,partTime i j := by
        apply Finset.sum_le_sum
        intro j _
        unfold partTime
        split_ifs <;> norm_num
      norm_num [Phase] at b
      unfold redTime
      rw [g, show allNeg.loss (allNeg.currentGreen i)=0 from rfl]
      split_ifs <;> linarith
    · unfold greenTime; split_ifs <;> norm_num[badPlan,allNeg,dataX]
  · simp only [ge_iff_le,Nat.zero_le,true_and]
    exact fun v => Fin.elim0 v
theorem R14separation :
    (model par).accepts allNeg ∧
    (∃ x,(submitted par).feasible allNeg x) ∧
    ¬(∃ x,(model par).feasible allNeg x) := by
  refine ⟨validX,⟨_,yesNeg⟩,?_⟩
  rintro ⟨x,h⟩
  have g := h.1.2.2.2 0
  have b : (0:ℝ) ≤ -1 := g.1.trans g.2.2.1
  norm_num at b
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

