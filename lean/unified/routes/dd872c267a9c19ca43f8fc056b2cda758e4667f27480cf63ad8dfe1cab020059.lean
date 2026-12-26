import Proof
-- status: counter
-- scope: 接口反例。输入允许首区间运行时长为负，提交漏掉辅助能耗非负，原业务时长非负时不受影响。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Rail
variable {p : GParam}
def weak (d : Input p) (x : State p) : Prop :=
  (∀ s j k, 0 ≤ x.transfer s j k ∧ x.transfer s j k ≤ (500/3600)*overlap d x s j k) ∧
  ∀ s j, let st := stored x s j
         let sav := saved d x s j
         let outflow := taken d x s j
         sent x s j ≤ 0.7*braking d x s j ∧ received x s j ≤ traction d x s j ∧
         x.energyAfter s j = st+sav-outflow/0.9 ∧ 0 ≤ x.energyAfter s j ∧
         x.energyAfter s j ≤ 500 ∧ 0 ≤ sav ∧ 0 ≤ outflow ∧ 0 ≤ st+sav ∧ st+sav ≤ 500 ∧
         True
theorem packWeak (d : GInput p) (x : State p) (w : M p)
    (bd : x.board = boarding d x) (gg : gears d x) :
    (timetable d x ∧ passengers d x ∧ weak d x) ∧ w=taken d x →
    (submitted p).feasible d (pack d x w) := by
  dsimp only [submitted,pack]
  have pi (s : Station) (j : Train p) : (∑ i : Station, if i.val + 1 = s.val then x.onboard i j else 0) = incoming x s j :=
    ps (n:=9) (fun i => x.onboard i j) s
  have mb (s : Station) (j : Train p) : max (braking d x s j - (∑ k,x.transfer s j k) / 0.7) 0 =
     max 0 (braking d x s j - sent x s j / 0.7) := max_comm _ _
  have mt (s : Station) (j : Train p) : max (traction d x s j - received x s j) 0 =
     max 0 (traction d x s j - received x s j) := max_comm _ _
  simp only [abs_le,pi,ps,pt,recd,show (7:ℝ)/10=0.7 by norm_num,show (3:ℝ)/100=0.03 by norm_num,
     show (9:ℝ)/10=0.9 by norm_num,show (75:ℝ)/1000=0.075 by norm_num,mb,mt]
  · rintro ⟨⟨t,q,o,en⟩,rfl⟩
    refine ⟨fun i j => ⟨(t.2.1 i j).2.1,(t.2.1 i j).2.2.1⟩,
      fun i j => ⟨(t.2.2.2 i j).1,(t.2.2.2 i j).2.1⟩,?_,t.1,fun i j => (t.2.1 i j).1,
      fun i j => (t.2.2.2 i j).2.2.2,?_,?_,?_,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
    · intro i j e
      have h : i=4 := Fin.ext e
      subst i;exact t.2.2.1 j
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h;exact ⟨h.2.1,h.2.2.1⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      obtain ⟨_,_,_,a,b,c,e,f,g,_⟩ := h
      exact ⟨⟨a,b⟩,e,f,c,g⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      exact max_le (t.2.2.2 i j).2.2.1 h.2.2.2.2.2.2.2.2.2
    · intro i j
      refine ⟨x.level i j,gg i j,?_,rfl,?_,rfl⟩
      · unfold traction outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
      · unfold gain outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
    · intro i v j k e
      have he := same i v e;subst v
      have h := o i j k;rw [← overlapEq] at h;exact h
    · intro i j
      exact ⟨⟨Finset.sum_nonneg (fun k _ => (o i j k).1),(en i j).1⟩,
        Finset.sum_nonneg (fun k _ => (o (opposite i) k j).1),(en i j).2.1⟩
    · intro i j;exact ⟨rfl,(en i j).2.2.1⟩
    · intro i j
      have z := energy d x (fun s k => ⟨(en s k).2.2.2.1,(en s k).2.2.2.2.1⟩) i j
      obtain ⟨_,_,_,a,b,_,_,c,e,_⟩ := en i j
      exact ⟨z.1,⟨c,e⟩,a,b⟩
abbrev par : Parameter := ⟨0,fun _ => 1⟩
def arr (s : Station) : ℝ := 999 + 320*(s.val:ℝ) + if s.val=0 then 341 else 0
def dur (s : SectionIdx) : ℝ := arr s.succ - (arr s.castSucc + 20)
def data : Input par :=
  ⟨fun i _ => dur i,fun _ _ => 20,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
   fun _ _ => 0,fun _ => arr 0,fun _ => 0,fun i _ => dur i,fun _ _ => 0,
   fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
def train : State par :=
  ⟨⟨fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩,fun s _ => arr s,fun _ _ => 0,
    fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 250⟩
theorem good : (model par).accepts data := by
  refine ⟨fun _ _ => by norm_num [data], fun s => ⟨by exact Nat.zero_lt_one,?_,fun _ => by norm_num [data]⟩⟩
  intro i j h
  exact False.elim (ne_of_lt h (Subsingleton.elim i j))
theorem sched : timetable data train := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · intro s j
    refine ⟨?_,by norm_num [train],by norm_num [train],?_,fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩
    · simp [run,depart,dwell,dur,data,train]
    · simp [data,train,run]
  · norm_num [run,data,train,dur,arr,Fin.isValue,show (4:Fin 9).val=4 from rfl]
  · intro s j
    have e : j=0 := Fin.ext (by have h : j.val < 1 := j.isLt; simp)
    rw [e]
    have a : 0 ≤ arr s := by unfold arr;split <;> positivity
    norm_num [gap,previousTrain,dwell,depart,data,train]
    linarith
theorem flow : passengers data train := by
  intro i j
  rw [show j=0 from Fin.ext (by have h : j.val < 1 := j.isLt; simp)]
  induction i using Fin.cases <;>
    norm_num [dwell,alight,waitingBefore,incoming,previousTrain,previousStation,train,data]
theorem power : weak data train := by
  constructor
  · intro i j k
    exact ⟨le_rfl,mul_nonneg (by norm_num) (le_max_left _ _)⟩
  intro i j
  rw [show j=0 from Fin.ext (by have h : j.val < 1 := j.isLt; simp)]
  have t : traction data train i 0 = 0 := by
    unfold traction outbound
    split <;> simp [data]
  have b : braking data train i 0 = 0 := by
    induction i using Fin.cases <;> simp [braking,inbound,data]
  dsimp only
  unfold taken saved
  rw [b,t]
  norm_num [stored,sent,received,train,previousTrain]
theorem yes : (submitted par).feasible data (pack data train (taken data train)) := by
  apply packWeak
  · exact funext fun i => funext fun j => (flow i j).1
  · exact fun i j => (sched.2.1 i j).2.2.2
  · exact ⟨⟨sched,flow,power⟩,rfl⟩
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro e
  obtain ⟨x,h,hp,_⟩ := ((e par).2 data good train.toPlan _).mpr ⟨_,yes,rfl,rfl⟩
  change x.toPlan = train.toPlan at hp
  have h0 := h.1.1 0
  have h1 := (h.1.2.1 0 0).1
  have h2 : 0 ≤ auxiliary x (Fin.succ 0) 0 := (h.2.2.2 (Fin.succ 0) 0).2.2.2.2.2.2.2.2.2
  have h3 : 0 ≤ x.onboard (Fin.castSucc 0) 0 := (h.2.1 _ _).2.2.2.1
  change 0 ≤ (50+0.11*x.onboard 0 0)*(x.arrive 1 0 - x.arrive 0 0)/3600 at h2
  norm_num [depart,run,dwell,hp,data,train,dur,arr,auxiliary,Fin.isValue] at h0 h1 h2 h3
  rw [h0] at h1
  rw [h1,h0] at h2
  linarith
def arrStrong (s : Station) : ℝ := 999 + 320*(s.val:ℝ) + if s.val=0 then 421 else 0
def durStrong (s : SectionIdx) : ℝ := arrStrong s.succ - (arrStrong s.castSucc + 20)
def dataStrong : Input par :=
  ⟨fun i _ => durStrong i,fun _ _ => 20,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
   fun _ _ => 0,fun _ => arrStrong 0,fun _ => 0,fun i _ => durStrong i,fun _ _ => 0,
   fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
def trainStrong : State par :=
  ⟨⟨fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩,fun s _ => arrStrong s,fun _ _ => 0,
    fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 250⟩
theorem goodStrong : (model par).accepts dataStrong := by
  refine ⟨fun _ _ => by norm_num [dataStrong], fun s => ⟨by exact Nat.zero_lt_one,?_,fun _ => by norm_num [dataStrong]⟩⟩
  intro i j h
  exact False.elim (ne_of_lt h (Subsingleton.elim i j))
theorem schedStrong : timetable dataStrong trainStrong := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · intro s j
    refine ⟨?_,by norm_num [trainStrong],by norm_num [trainStrong],?_,fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩
    · simp [run,depart,dwell,durStrong,dataStrong,trainStrong]
    · simp [dataStrong,trainStrong,run]
  · norm_num [run,dataStrong,trainStrong,durStrong,arrStrong,Fin.isValue,show (4:Fin 9).val=4 from rfl]
  · intro s j
    have e : j=0 := Fin.ext (by have h : j.val < 1 := j.isLt; simp)
    rw [e]
    have a : 0 ≤ arrStrong s := by unfold arrStrong;split <;> positivity
    norm_num [gap,previousTrain,dwell,depart,dataStrong,trainStrong]
    linarith
theorem flowStrong : passengers dataStrong trainStrong := by
  intro i j
  rw [show j=0 from Fin.ext (by have h : j.val < 1 := j.isLt; simp)]
  induction i using Fin.cases <;>
    norm_num [dwell,alight,waitingBefore,incoming,previousTrain,previousStation,trainStrong,dataStrong]
theorem powerStrong : weak dataStrong trainStrong := by
  constructor
  · intro i j k
    exact ⟨le_rfl,mul_nonneg (by norm_num) (le_max_left _ _)⟩
  intro i j
  rw [show j=0 from Fin.ext (by have h : j.val < 1 := j.isLt; simp)]
  have t : traction dataStrong trainStrong i 0 = 0 := by
    unfold traction outbound
    split <;> simp [dataStrong]
  have b : braking dataStrong trainStrong i 0 = 0 := by
    induction i using Fin.cases <;> simp [braking,inbound,dataStrong]
  dsimp only
  unfold taken saved
  rw [b,t]
  norm_num [stored,sent,received,trainStrong,previousTrain]
theorem yesStrong : (submitted par).feasible dataStrong (pack dataStrong trainStrong (taken dataStrong trainStrong)) := by
  apply packWeak
  · exact funext fun i => funext fun j => (flowStrong i j).1
  · exact fun i j => (schedStrong.2.1 i j).2.2.2
  · exact ⟨⟨schedStrong,flowStrong,powerStrong⟩,rfl⟩

theorem R14separation :
    (model par).accepts dataStrong ∧
    (∃ x,(submitted par).feasible dataStrong x) ∧
    ¬ (∃ x,(model par).feasible dataStrong x) := by
  refine ⟨goodStrong,⟨_,yesStrong⟩,?_⟩
  rintro ⟨x,h⟩
  have h1 := (h.1.2.1 0 0).1
  have h2 : 0 ≤ auxiliary x (Fin.succ 0) 0 := (h.2.2.2 (Fin.succ 0) 0).2.2.2.2.2.2.2.2.2
  have h3 : 0 ≤ x.onboard (Fin.castSucc 0) 0 := (h.2.1 _ _).2.2.2.1
  have h4 := (h.1.2.1 0 0).2.2.1
  have h5 := (h.1.2.2.2 0 0).2.1
  change 0 ≤ (50+0.11*x.onboard 0 0)*(x.arrive 1 0 - x.arrive 0 0)/3600 at h2
  norm_num [depart,run,dwell,dataStrong,durStrong,arrStrong,auxiliary,Fin.isValue] at h1 h2 h3
  have lt : x.arrive 1 0 - x.arrive 0 0 < 0 := by linarith
  have pos : (0:ℝ)<50+11/100*x.onboard 0 0 := by linarith
  exact (not_lt.mpr h2) (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pos lt) (by norm_num))
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

