import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
variable {p : GParam}
theorem prev {α : Type} (f : α → ℝ) (x : Period p → α) (a : α) (t : Period p) :
    f (prior x a t) = if t.val = 0 then f a else
       ∑ i : Period p, if i.val.succ = t.val then f (x i) else 0 := by
  unfold prior
  by_cases z : t.val = 0
  · simp [z]
  · rw [if_neg z,if_neg z]
    let j : Period p := ⟨t.val - 1, by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [if_pos (by show j.val.succ = t.val; dsimp [j]; omega)]
    · intro i _ ne
      apply if_neg
      intro he
      apply ne
      apply Fin.ext
      dsimp only [j]
      omega
    · intro he
      exact False.elim (he (Finset.mem_univ _))

theorem prevPower (x : Period p → ℝ) (a : ℝ) (t : Period p) :
    prior x a t = if t.val = 0 then a else
       ∑ i : Period p, if i.val.succ = t.val then x i else 0 := prev id x a t
theorem atNode (x : Period p → ℝ) (t : Period p) (s : Fin t.val.succ) :
    (∑ i : Period p, if i.val = s.val then x i else 0) =
      x ⟨s.val,lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) t.isLt⟩ := by
  rw [Finset.sum_eq_single (⟨s.val,lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) t.isLt⟩ : Period p)]
  · exact if_pos rfl
  · exact fun i _ ne => if_neg (fun h => ne (Fin.ext h))
  · exact fun no => (no (Finset.mem_univ _)).elim

theorem block {N : ℕ} (t : Fin N) (u : ℕ) (f : Fin N → ℝ) (z : Bool)
    (q : ∀ i,0 ≤ f i ∧ f i ≤ 1) (le : t.val+u ≤ N) :
    ((∑ i : Fin N, if i.val ≥ t.val ∧ i.val < t.val+u then f i else 0) ≥ (u:ℝ)*bit z) ↔
      (∀ i : Fin N,t ≤ i → i.val < t.val+u → z = true → f i = 1) := by
  let A := Finset.univ.filter (fun i : Fin N => i.val ≥ t.val ∧ i.val < t.val+u)
  have tot : ∑ _i ∈ A,(1:ℝ) = (u:ℝ) := by
    have h : (∑ _i ∈ A,(1:ℝ)) = ∑ _j : Fin u,(1:ℝ) := by
      refine Finset.sum_bij (fun i hi => (⟨i.val-t.val,by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin u))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i hi j hj e
        have a := (Finset.mem_filter.mp hi).2
        have b := (Finset.mem_filter.mp hj).2
        have c := congrArg Fin.val e
        dsimp only at c
        apply Fin.ext
        omega
      · intro j _
        refine ⟨⟨t.val+j.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · dsimp only; constructor <;> omega
        · apply Fin.ext; dsimp only; omega
    simpa using h
  rw [← Finset.sum_filter]
  cases z with
  | false =>
    simp only [bit,Bool.false_eq_true,if_false,mul_zero,false_implies,forall_const,iff_true]
    exact ⟨fun _ _ _ _ => trivial,fun _ => Finset.sum_nonneg (fun i _ => (q i).1)⟩
  | true =>
    simp only [bit,if_true,mul_one]
    have le' (i : Fin N) (_ : i ∈ A) := (q i).2
    constructor
    · intro h i a b _
      have e : ∑ j ∈ A, f j = ∑ _j ∈ A,(1:ℝ) :=
        le_antisymm (Finset.sum_le_sum le') (tot.trans_le h)
      exact (Finset.sum_eq_sum_iff_of_le le').mp e i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
    · intro h
      rw [← tot]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
      exact (h i a b trivial).symm.le

theorem windows {N : ℕ} (t : Fin N) (u : ℕ) (f : Fin N → ℝ) (z : Bool)
    (q : ∀ i,0 ≤ f i ∧ f i ≤ 1) :
    (∀ i : Fin N,t ≤ i → i.val < t.val+u → z = true → f i = 1) ↔
    (t.val+u ≤ N → (∑ i : Fin N, if i.val ≥ t.val ∧ i.val < t.val+u then f i else 0) ≥ (u:ℝ)*bit z) ∧
    (t.val+u ≥ N → (∑ i : Fin N, if i.val ≥ t.val then f i else 0) ≥ ((N-t.val:ℕ):ℝ)*bit z) := by
  have term (h : t.val+u ≥ N) :
      ((∑ i : Fin N, if i.val ≥ t.val then f i else 0) ≥ ((N-t.val:ℕ):ℝ)*bit z) ↔
      (∀ i : Fin N,t ≤ i → i.val < t.val+u → z = true → f i = 1) := by
    have a := block t (N-t.val) f z q (by omega)
    have e : t.val + (N-t.val) = N := by omega
    have lt (i : Fin N) : i.val < t.val+u := by omega
    simpa only [e,Fin.isLt,lt,and_true,true_implies] using a
  exact ⟨fun e => ⟨fun a => (block t u f z q a).mpr e,fun b => (term b).mpr e⟩,
    fun e => (le_total (t.val+u) N).elim (fun a => (block t u f z q a).mp (e.1 a)) (fun a => (term a).mp (e.2 a))⟩

theorem onoff (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> norm_num [bit]
theorem off (b : Bool) : 0 ≤ 1 - bit b ∧ 1 - bit b ≤ 1 := by cases b <;> norm_num [bit]
theorem isOn (b : Bool) : b = true ↔ bit b = 1 := by cases b <;> norm_num [bit]
theorem isOff (b : Bool) : b = false ↔ 1-bit b = 1 := by cases b <;> norm_num [bit]

theorem flowEq (d : GInput p) (x : GPlan p) (r : Vertex p) (l : Fin p.lines) (t : Period p) :
    flow d x r l t = ∑ b,d.shiftFactor l b *
      ((∑ i,d.genIncidence b i * dispatch d x r i t) - ∑ j,d.demandIncidence b j * d.vertex r j t) := by
  simp only [flow,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem ramp (a b c z : ℝ) : -a*b-c ≤ z ↔ -z ≤ a*b+c := by constructor <;> intro h <;> linarith
theorem same (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,model,feasible,commitmentOk,submitted]
  simp only [prev bit,prevPower,flowEq,abs_le]
  simp only [dispatch,atNode]
  constructor
  · rintro ⟨c,price,bal,flow',gen⟩
    have us (i : Gen p) (t : Period p) := (windows t (d.upTime i) (fun s => bit (x.commit i s))
      (x.start i t) (fun _ => onoff _)).mp (fun s a b z => (isOn _).mp ((c i t).2.1 s a b z))
    have ds (i : Gen p) (t : Period p) := (windows t (d.downTime i) (fun s => 1 - bit (x.commit i s))
      (x.stop i t) (fun _ => off _)).mp (fun s a b z => (isOff _).mp ((c i t).2.2 s a b z))
    refine ⟨fun i t => (c i t).1,fun i t => (us i t).1,fun i t => (us i t).2,
      fun i t => (ds i t).1,fun i t => (ds i t).2,
      fun r i t => ⟨(gen r i t).1,(gen r i t).2.1⟩,?_,fun r i t => (gen r i t).2.2.2,bal,flow',?_⟩
    · intro r i t
      simpa only [bit,neg_sub] using (ramp _ _ _ _).mp (gen r i t).2.2.1
    · intro r
      rw [Finset.sum_comm]
      exact price r
  · rintro ⟨tr,u,v,e,f,gen,lo,hi,bal,flow',price⟩
    refine ⟨?_,?_,bal,flow',fun r i t => ⟨(gen r i t).1,(gen r i t).2,?_,hi r i t⟩⟩
    · intro i t
      have us := (windows t (d.upTime i) (fun s => bit (x.commit i s)) (x.start i t) (fun _ => onoff _)).mpr ⟨u i t,v i t⟩
      have ds := (windows t (d.downTime i) (fun s => 1-bit (x.commit i s)) (x.stop i t) (fun _ => off _)).mpr ⟨e i t,f i t⟩
      exact ⟨tr i t,fun s a b z => (isOn _).mpr (us s a b z),fun s a b z => (isOff _).mpr (ds s a b z)⟩
    · intro r
      rw [Finset.sum_comm]
      exact price r
    · apply (ramp _ _ _ _).mpr
      rw [neg_sub]
      exact lo r i t

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  rw [Finset.sum_comm]
  rfl
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(same d x).mp h,rfl,(cost d x).symm⟩
  · intro d _ x h
    exact ⟨x,(same d x).mpr h,rfl,cost d x⟩
end
#print axioms windows
#print axioms flowEq
#print axioms same
#print axioms fullClaim


#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check windows
#check flowEq
#check same
#check fullClaim
