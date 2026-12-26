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
def validDelay (d : GInput p) : Prop :=
  ∀ i t,d.prescribed i = some t → t ≥ 0

def mask (d : GInput p) (x : GPlan p) : GPlan p :=
  {x with swap := fun i j => if j ∈ d.partners i then x.swap i j else false}
def rawSwap (d : GInput p) (x : GPlan p) (i : Flight p) : ℝ :=
  ∑ j, if j ∈ d.partners i ∧ x.swap i j then 1 else 0

theorem sumSel {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j ∈ s then f j else 0) = ∑ j ∈ s, f j := by
  rw [← Finset.sum_filter,show Finset.univ.filter (fun j => j ∈ s) = s by ext; simp]

theorem sumMask {n : ℕ} (s : Finset (Fin n)) (g : Fin n → Bool) (f : Fin n → ℝ) :
    (∑ j ∈ s, if (if j ∈ s then g j else false) then f j else 0) =
       ∑ j, if j ∈ s ∧ g j then f j else 0 := by
  rw [← sumSel]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ s <;> simp [h]

theorem swapCount (d : GInput p) (x : GPlan p) (i : Flight p) :
    swaps d (mask d x) i = rawSwap d x i := sumMask (d.partners i) (x.swap i) (fun _ => 1)
theorem sel (P : Prop) [Decidable P] : ((if P then (1:ℝ) else 0) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d x ↔ validDelay d ∧ (gold p).feasible d (mask d x) := by
  dsimp only [submitted,gold,model,feasible]
  simp only [swapCount,rawSwap,sumSel,sel,incrementalFuel,fuel,pow_two,pow_succ,pow_zero,
    one_mul,one_div,mul_assoc]
  constructor
  · rintro ⟨first,given,op,pass,carbon,out,paths,sym,stay,pair,start,other⟩
    refine ⟨given,?_,carbon,?_,other,fun k => ⟨paths k,first k⟩,fun i => ⟨out i,pass i⟩,stay,?_⟩
    · intro i f
      obtain ⟨a,b,c,e,g,h,j,k⟩ := op i f
      exact ⟨c,a,h,k,j,b,e,g⟩
    · intro i j q
      exact start i j (q.imp_left Eq.symm)
    · intro i j
      have rev : j ∈ d.partners i ↔ i ∈ d.partners j := ⟨hd.2.1 i j,hd.2.1 j i⟩
      by_cases e : j ∈ d.partners i
      · simp only [mask,if_pos e,if_pos (rev.mp e)]
        exact ⟨sym i j e,fun h => ⟨e,pair i j ⟨e,h⟩⟩⟩
      · simp [mask,e,mt rev.mpr e]
  · rintro ⟨given,op,carbon,start,other,paths,out,stay,pair⟩
    refine ⟨fun k => (paths k).2,given,?_,fun i => (out i).2,carbon,fun i => (out i).1,
      fun k => (paths k).1,?_,stay,?_,?_,other⟩
    · intro i f
      obtain ⟨a,b,c,e,g,h,j,k⟩ := op i f
      exact ⟨b,h,a,j,k,c,g,e⟩
    · intro i j e
      simpa only [mask,if_pos e,if_pos (hd.2.1 i j e)] using (pair i j).1
    · rintro i j ⟨e,h⟩
      exact ((pair i j).2 (by simp [mask,e,h])).2
    · intro i j q
      exact start i j (q.imp_left Eq.symm)

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d (mask d x) = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  have fee (i : Flight p) :
      (∑ j ∈ d.partners i, if (mask d x).swap i j then d.swapCost i j else 0) =
       ∑ j, if j ∈ d.partners i ∧ x.swap i j then d.swapCost i j else 0 :=
    sumMask (d.partners i) (x.swap i) (d.swapCost i)
  simp only [fee]
  simp only [sel,incrementalFuel,fuel,pow_two,pow_succ,pow_zero,one_mul,one_div,mul_assoc,
    arrivalDelay,flag,Finset.sum_add_distrib,max_comm,mask]
  ring!

theorem legal (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    mask d x = x := by
  have eq : (fun i j => if j ∈ d.partners i then x.swap i j else false) = x.swap := by
    funext i j
    split
    · rfl
    · next e => exact (Bool.eq_false_iff.mpr (fun t => e (((h.2.2.2.2.2.2.2 i j).2 t).1))).symm
  unfold mask
  rw [eq]

def effective (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := mask}
def delayScope (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ validDelay d}

theorem unadapted (p : GParam) : PlanGraph.Equivalent (delayScope p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have eq := legal d x h
    refine ⟨x,(same d hd.1 x).mpr ⟨hd.2,?_⟩,eq,?_⟩
    · rw [eq]; exact h
    · have f := cost d x
      rw [eq] at f
      exact f.symm
  · intro d hd x h
    exact ⟨mask d x,((same d hd.1 x).mp h).2,rfl,cost d x⟩

-- The data preprocessor retains a signed offset for the independent scalar.
-- The raw plan contains only the type-indexed delay. No such variable is changed.
def encode (d : GInput p) : GInput p :=
  {d with prescribed := fun i => (d.prescribed i).map (fun t => max 0 t)}
def restore (d : GInput p) (i : Flight p) (t : ℝ) : ℝ :=
  t + min 0 ((d.prescribed i).getD 0)
theorem restored (d : GInput p) (i : Flight p) :
    ((encode d).prescribed i).map (restore d i) = d.prescribed i := by
  cases e : d.prescribed i with
  | none => simp [encode,e]
  | some t =>
    simp only [encode,e,restore,Option.map_some,Option.getD_some,Option.some.injEq]
    rcases le_total 0 t with h|h
    · simp [restore,e,h]
    · simp [restore,e,h]

theorem encoded (d : GInput p) : validDelay (encode d) := by
  intro i t h
  cases e : d.prescribed i with
  | none => simp [encode,e] at h
  | some a =>
    simp only [encode,e,Option.map_some,Option.some.injEq] at h
    have k : max 0 a = t := Option.some.inj h
    exact (le_max_left 0 a).trans k.le

theorem unchanged (d : GInput p) (x : GPlan p) :
    ((gold p).feasible (encode d) x ↔ (gold p).feasible d x) ∧
      (gold p).value (encode d) x = (gold p).value d x ∧
      mask (encode d) x = mask d x := ⟨Iff.rfl,rfl,rfl⟩

def adapted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {effective p with
    feasible := fun d x => (submitted p).feasible (encode d) x
    value := fun d x => (submitted p).value (encode d) x}

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (adapted p) ∧
    ∀ d : GInput p, ∀ i, ((encode d).prescribed i).map (restore d i) = d.prescribed i := by
  refine ⟨⟨rfl,?_⟩,restored⟩
  intro d hd x v
  exact (unadapted p).2 (encode d) ⟨hd,encoded d⟩ x v
end
#print axioms unadapted
#print axioms restored
#print axioms unchanged
#print axioms same
#print axioms cost
#print axioms legal
#print axioms fullClaim




#check fullClaim

#check unadapted
#check restored
#check unchanged
#check same
#check cost
#check legal
#check fullClaim
